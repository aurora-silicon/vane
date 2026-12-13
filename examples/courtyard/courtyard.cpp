// SPDX-License-Identifier: MIT
#include "vulkan.hpp"
#include "emitters.hpp"
#include "ane_accel.h"

#include <algorithm>
#include <bit>
#include <chrono>
#include <cmath>
#include <fcntl.h>
#include <future>
#include <iostream>
#include <memory>
#include <optional>
#include <poll.h>
#include <string_view>
#include <system_error>
#include <thread>
#include <tuple>
#include <unordered_set>

#include <sys/ioctl.h>
#include <sys/mman.h>
#include <unistd.h>
#include <linux/sync_file.h>

using Clock = std::chrono::steady_clock;
using namespace std::chrono_literals;
constexpr unsigned width = 768, height = 480, probes = 4096;
constexpr unsigned period = 32, lookahead = 12, fixture_banks = 3;
constexpr size_t page_bytes = rows * probes * sizeof(_Float16), image_bytes = width * height * 4;

auto micros(Clock::duration duration)
{
    return std::chrono::duration_cast<std::chrono::microseconds>(duration).count();
}

template<class T>
T load_array(const fs::path& path)
{
    T result;
    const auto bytes = read_bytes(path);
    if (bytes.size() != sizeof(result))
        throw std::runtime_error("unexpected fixture size for " + path.string());
    std::memcpy(&result, bytes.data(), bytes.size());
    return result;
}

struct Mapping {
    void* address{MAP_FAILED};
    size_t size{};

    ~Mapping()
    {
        if (address != MAP_FAILED)
            munmap(address, size);
    }
};

void ane_ioctl(int fd, unsigned long request, void* argument)
{
    int status;
    do {
        status = ioctl(fd, request, argument);
    } while (status < 0 && errno == EINTR);
    if (status < 0)
        throw std::system_error(errno, std::generic_category(), "ANE ioctl");
}

void check_ane_abi(int fd, bool fenced)
{
    drm_ane_get_caps caps{};
    caps.size = sizeof(caps);
    ane_ioctl(fd, DRM_IOCTL_ANE_GET_CAPS, &caps);
    drm_version version{};
    ane_ioctl(fd, DRM_IOCTL_VERSION, &version);
    std::cerr << "ANE ABI " << version.version_major << '.' << version.version_minor
              << ", H" << caps.chip_family << '\n';
    if (caps.abi_version != DRM_ANE_ABI_V3 || caps.chip_family != DRM_ANE_CHIP_H17)
        throw std::runtime_error("verified program requires the H17 ABI");
    if (fenced && (version.version_major != 3 || version.version_minor < 2))
        throw std::runtime_error("fenced mode requires accel/ane ABI 3.2");
}

uint32_t read_le32(const std::vector<char>& buf, size_t off)
{
    uint32_t v{};
    std::memcpy(&v, buf.data() + off, sizeof(v));
    return v;
}

uint64_t read_le64(const std::vector<char>& buf, size_t off)
{
    uint64_t v{};
    std::memcpy(&v, buf.data() + off, sizeof(v));
    return v;
}

void write_le32(std::vector<char>& buf, size_t off, uint32_t v)
{
    std::memcpy(buf.data() + off, &v, sizeof(v));
}

void write_le64(std::vector<char>& buf, size_t off, uint64_t v)
{
    std::memcpy(buf.data() + off, &v, sizeof(v));
}

std::string_view read_fixed_ascii(const std::vector<char>& buf, size_t off, size_t len)
{
    size_t n = 0;
    while (n < len && buf[off + n] != '\0')
        ++n;
    return {buf.data() + off, n};
}

// Derive the four host-built H16/H17 LOAD sections from HWX bytes, matching
// internal/ane.BuildSectionsFromHWX in vane-runner.
std::array<std::vector<char>, 4> build_sections_from_hwx(const std::vector<char>& hwx)
{
    constexpr uint32_t max_surfaces = 4;
    constexpr uint32_t resource_kernel = 1007;
    constexpr size_t prologue_bytes = 16;
    constexpr size_t task_align = 16;

    if (hwx.size() < 32)
        throw std::runtime_error("HWX too small");
    const uint32_t magic = read_le32(hwx, 0x00);
    const uint32_t cpu_type = read_le32(hwx, 0x04);
    const uint32_t cpu_subtype = read_le32(hwx, 0x08);
    const uint32_t file_type = read_le32(hwx, 0x0c);
    const uint32_t ncmds = read_le32(hwx, 0x10);
    const uint32_t sizeofcmds = read_le32(hwx, 0x14);
    const uint32_t flags = read_le32(hwx, 0x18);
    const uint32_t reserved = read_le32(hwx, 0x1c);
    if (magic != 0xbeeffaceu || cpu_type != 0x80u || file_type != 2u || flags != 0x200000u || reserved != 0u)
        throw std::runtime_error("invalid HWX file header");
    if (cpu_subtype != 7u && cpu_subtype != 9u)
        throw std::runtime_error("unsupported HWX CPU subtype");
    const size_t cmd_end = 32 + static_cast<size_t>(sizeofcmds);
    if (cmd_end > hwx.size())
        throw std::runtime_error("HWX load commands exceed file length");

    struct TextSec { uint64_t size; uint32_t offset; };
    struct ScratchSec { uint64_t addr; uint64_t size; };
    struct SurfaceSec { uint32_t direction; uint64_t addr; uint64_t vmsize; };

    std::optional<TextSec> text_sec;
    std::optional<uint64_t> kernel_addr;
    std::optional<ScratchSec> scratch;
    std::vector<SurfaceSec> surfaces;
    size_t prog_desc_off = 0, prog_desc_len = 0;

    size_t cursor = 32;
    for (uint32_t ci = 0; ci < ncmds; ++ci) {
        if (cursor + 8 > cmd_end)
            throw std::runtime_error("truncated HWX load command");
        const uint32_t cmd = read_le32(hwx, cursor);
        const size_t cmdsize = read_le32(hwx, cursor + 4);
        if (cmdsize < 8 || cursor + cmdsize > cmd_end)
            throw std::runtime_error("invalid HWX cmdsize");
        if (cmd == 0x19u) {
            if (cmdsize < 72)
                throw std::runtime_error("LC_SEGMENT_64 too small");
            const auto segname = read_fixed_ascii(hwx, cursor + 8, 16);
            const uint64_t vmsize = read_le64(hwx, cursor + 0x20);
            const uint32_t initprot = read_le32(hwx, cursor + 0x3c);
            const uint32_t nsects = read_le32(hwx, cursor + 0x40);
            if (cmdsize != 72 + static_cast<size_t>(nsects) * 80)
                throw std::runtime_error("segment cmdsize mismatch");
            for (uint32_t si = 0; si < nsects; ++si) {
                const size_t soff = cursor + 72 + static_cast<size_t>(si) * 80;
                const auto sectname = read_fixed_ascii(hwx, soff, 16);
                const uint64_t saddr = read_le64(hwx, soff + 0x20);
                const uint64_t ssize = read_le64(hwx, soff + 0x28);
                const uint32_t sfileoff = read_le32(hwx, soff + 0x30);
                if (segname == "__TEXT" && sectname == "__text")
                    text_sec = TextSec{ssize, sfileoff};
                else if (segname == "__KERN_0" && sectname == "__kern_0")
                    kernel_addr = saddr;
                else if (segname == "__DATA" && sectname == "__bss")
                    scratch = ScratchSec{saddr, ssize};
                else if (segname == "__FVMLIB")
                    surfaces.push_back({initprot, saddr, vmsize});
            }
        } else if (cmd == 4u) {
            if (cmdsize < 12)
                throw std::runtime_error("descriptor command too small");
            if (read_le32(hwx, cursor + 8) == 4u) {
                prog_desc_off = cursor;
                prog_desc_len = cmdsize;
            }
        }
        cursor += cmdsize;
    }

    if (!text_sec || prog_desc_len == 0)
        throw std::runtime_error("HWX missing __TEXT,__text or program descriptor");
    const size_t text_off = text_sec->offset;
    const size_t text_len = static_cast<size_t>(text_sec->size);
    if (text_off > hwx.size() || text_len > hwx.size() - text_off)
        throw std::runtime_error("__TEXT,__text extends past end of file");

    size_t stream_off = prologue_bytes;
    uint32_t task_count = 0;
    std::unordered_set<uint32_t> bar_seen;
    std::vector<uint32_t> bar_slots;
    while (stream_off < text_len) {
        if (stream_off + task_align > text_len)
            throw std::runtime_error("truncated task stream");
        const uint32_t w0 = read_le32(hwx, text_off + stream_off);
        const size_t words = (w0 >> 16) & 0x7ffu;
        if (words == 0) {
            stream_off += task_align;
            continue;
        }
        const size_t task_end = stream_off + 4 * words;
        if (task_end > text_len)
            throw std::runtime_error("task extends past __text");
        const uint32_t w8 = read_le32(hwx, text_off + stream_off + 32);
        const size_t hdr_words = ((w8 & 3u) == 3u) ? 10 : 9;
        size_t rec = stream_off + 4 * hdr_words;
        while (rec < task_end) {
            const uint32_t h = read_le32(hwx, text_off + rec);
            rec += 4;
            size_t count = 0;
            if (((h >> 31) & 1u) == 1u) {
                const auto mask = static_cast<uint16_t>((h >> 15) & 0xffffu);
                count = 1u + static_cast<size_t>(std::popcount(mask));
            } else {
                count = static_cast<size_t>((h >> 15) & 0x3fu) + 1u;
                if (((h >> 29) & 1u) == 1u) {
                    const uint32_t slot = (h >> 23) & 0x3fu;
                    if (bar_seen.insert(slot).second)
                        bar_slots.push_back(slot);
                }
            }
            rec += 4 * count;
        }
        ++task_count;
        stream_off = task_end < text_len ? ((task_end + task_align - 1) & ~(task_align - 1)) : task_end;
    }

    if (surfaces.size() < 2 || surfaces.size() > max_surfaces)
        throw std::runtime_error("ABI v3 requires 2..4 surfaces");
    uint32_t in_count = 0, out_count = 0;
    for (const auto& s : surfaces) {
        if (s.direction == 1u)
            ++in_count;
        else if (s.direction == 2u)
            ++out_count;
        else
            throw std::runtime_error("invalid surface direction");
    }
    if (in_count < 1 || out_count != 1)
        throw std::runtime_error("ABI v3 requires >=1 input and 1 output surface");

    uint32_t next_in = 5;
    std::vector<uint32_t> surf_ids(surfaces.size());
    for (size_t i = 0; i < surfaces.size(); ++i)
        surf_ids[i] = surfaces[i].direction == 2u ? 4u : next_in++;
    uint32_t scratch_id = 0;
    if (scratch) {
        scratch_id = next_in;
        if (scratch_id > 0x3cu)
            throw std::runtime_error("scratch buffer ID out of range");
    }
    for (uint32_t id : surf_ids)
        if (id > 0x3cu)
            throw std::runtime_error("surface buffer ID out of range");

    const size_t entries = surfaces.size() + (scratch ? 1u : 0u);
    std::vector<char> gen(0x208 + entries * 0x30, 0);
    write_le32(gen, 0x000, 1);
    write_le32(gen, 0x004, 0x10);
    write_le32(gen, 0x204, static_cast<uint32_t>(entries));
    for (size_t i = 0; i < surfaces.size(); ++i) {
        const size_t base = 0x208 + i * 0x30;
        write_le32(gen, base + 0x00, 1);
        write_le32(gen, base + 0x04, surf_ids[i]);
        write_le32(gen, base + 0x08, surfaces[i].direction - 1);
        write_le32(gen, base + 0x10, surfaces[i].direction);
        write_le64(gen, base + 0x20, surfaces[i].vmsize);
        write_le32(gen, base + 0x28, 0xffffu);
    }
    if (scratch) {
        const size_t base = 0x208 + surfaces.size() * 0x30;
        write_le32(gen, base + 0x00, 1);
        write_le32(gen, base + 0x04, scratch_id);
        write_le32(gen, base + 0x08, 0);
        write_le32(gen, base + 0x10, 1);
        write_le64(gen, base + 0x20, scratch->size);
        write_le32(gen, base + 0x28, 0xffffu);
    }

    std::vector<std::pair<uint32_t, uint32_t>> bindings;
    bool has_kernel_binding = false;
    for (uint32_t slot : bar_slots) {
        const size_t off = 0x10 * static_cast<size_t>(slot + 1);
        if (off + 8 > prog_desc_len)
            throw std::runtime_error("BAR slot out of program descriptor range");
        const uint64_t vm_base = read_le64(hwx, prog_desc_off + off);
        if (vm_base == 0)
            continue;
        std::optional<uint32_t> tag;
        for (size_t i = 0; i < surfaces.size(); ++i) {
            if (surfaces[i].addr == vm_base) {
                tag = surf_ids[i];
                break;
            }
        }
        if (!tag && scratch && scratch->addr == vm_base)
            tag = scratch_id;
        if (!tag && kernel_addr && *kernel_addr == vm_base) {
            tag = resource_kernel;
            has_kernel_binding = true;
        }
        if (!tag)
            throw std::runtime_error("BAR slot VM base does not match any resource");
        bindings.emplace_back(slot, *tag);
    }
    if (bindings.empty())
        throw std::runtime_error("task stream references no non-zero BAR slots");
    if (kernel_addr && !has_kernel_binding)
        throw std::runtime_error("HWX has __KERN_0 but no kernel BAR binding");
    std::sort(bindings.begin(), bindings.end());

    std::vector<char> op(0x410, 0);
    write_le32(op, 0x00, 1);
    write_le32(op, 0x0c, static_cast<uint32_t>(bindings.size()));
    for (size_t j = 0; j < bindings.size(); ++j) {
        write_le32(op, 0x10 + 8 * j, bindings[j].first);
        write_le32(op, 0x14 + 8 * j, bindings[j].second);
    }

    std::vector<char> proc(0x38, 0);
    write_le32(proc, 0x00, 1);
    write_le32(proc, 0x04, 0);
    write_le64(proc, 0x08, 0x18);
    write_le64(proc, 0x10, 0x20);
    constexpr std::array<uint32_t, 8> proc_words{1, 3, 0, 0, 1, 0, 0xffffffffu, 4};
    for (size_t i = 0; i < proc_words.size(); ++i)
        write_le32(proc, 0x18 + 4 * i, proc_words[i]);

    std::vector<char> tprop(0x28, 0);
    write_le32(tprop, 0x00, 1);
    write_le32(tprop, 0x0c, task_count);
    write_le64(tprop, 0x20, text_sec->size);

    return {std::move(gen), std::move(op), std::move(proc), std::move(tprop)};
}

class NeuralSolver {
    Fd file;
    std::array<Mapping, 3> mappings;

public:
    NeuralSolver(const fs::path& program, const std::vector<char>& weights, bool fenced = false)
        : file{open("/dev/accel/accel0", O_RDWR | O_CLOEXEC)}
    {
        if (file.value < 0)
            throw std::system_error(errno, std::generic_category(), "open ANE");
        check_ane_abi(file.value, fenced);

        const auto hwx = read_bytes(program / "program.hwx");
        const std::array<uint32_t, 4> kinds{DRM_ANE_H16_SECTION_GENERIC, DRM_ANE_H16_SECTION_OPERATION,
                                           DRM_ANE_H16_SECTION_PROCEDURE,
                                           DRM_ANE_H16_SECTION_TEXT_PROPERTIES};
        const auto data = build_sections_from_hwx(hwx);
        std::array<drm_ane_h16_section, 4> sections{};
        for (unsigned i = 0; i < sections.size(); ++i) {
            sections[i] = {kinds[i], static_cast<uint32_t>(data[i].size()),
                           reinterpret_cast<uintptr_t>(data[i].data())};
        }
        drm_ane_h16_load load{};
        load.hwx_ptr = reinterpret_cast<uintptr_t>(hwx.data());
        load.hwx_size = hwx.size();
        load.sections_ptr = reinterpret_cast<uintptr_t>(sections.data());
        load.section_count = sections.size();
        ane_ioctl(file.value, DRM_IOCTL_ANE_H16_LOAD, &load);

        const std::array sizes{sizeof(Compact), weights.size(), page_bytes};
        const std::array directions{1u, 1u, 2u};
        if (load.surface_count != mappings.size())
            throw std::runtime_error("unexpected number of ANE surfaces");
        for (unsigned i = 0; i < mappings.size(); ++i) {
            if (load.surface_size[i] != sizes[i] || load.surface_direction[i] != directions[i])
                throw std::runtime_error("invalid ANE surface layout");
            if (fenced && i == 2)
                continue;
            auto& mapping = mappings[i];
            mapping.size = sizes[i];
            mapping.address = mmap(nullptr, mapping.size, i == 2 ? PROT_READ : PROT_READ | PROT_WRITE,
                                   MAP_SHARED, file.value, DRM_ANE_H16_MMAP_OFFSET(i));
            if (mapping.address == MAP_FAILED)
                throw std::system_error(errno, std::generic_category(), "mmap ANE surface");
        }
        std::memcpy(mappings[1].address, weights.data(), weights.size());
    }

    auto run(const Compact& light, Buffer& output)
    {
        std::memcpy(mappings[0].address, light.data(), sizeof(light));
        drm_ane_h16_exec exec{0, 3, DRM_ANE_H16_EXEC_IN_PLACE};
        const auto start = Clock::now();
        ane_ioctl(file.value, DRM_IOCTL_ANE_H16_EXEC, &exec);
        const auto done = Clock::now();
        output.write(mappings[2].address, page_bytes);
        return std::pair(micros(done - start), micros(Clock::now() - done));
    }

#ifdef DRM_IOCTL_ANE_H16_EXEC_SYNC
    Fd export_output()
    {
        drm_ane_h16_export_dmabuf export_dmabuf{2, DRM_CLOEXEC, -1, 0};
        ane_ioctl(file.value, DRM_IOCTL_ANE_H16_EXPORT_DMABUF, &export_dmabuf);
        if (export_dmabuf.fd < 0)
            throw std::runtime_error("no exported output fd");
        return Fd(export_dmabuf.fd);
    }

    Fd run_fenced(const Compact& light, int64_t& submit_us, int64_t& wait_us)
    {
        std::memcpy(mappings[0].address, light.data(), sizeof(light));
        // The render queue has already retired its release of this slot.
        drm_ane_h16_exec_sync exec{0, 3, DRM_ANE_H16_EXEC_IN_PLACE | DRM_ANE_H16_EXEC_SYNC_OUT_FENCE,
                                   -1, -1};
        const auto start = Clock::now();
        ane_ioctl(file.value, DRM_IOCTL_ANE_H16_EXEC_SYNC, &exec);
        const auto submitted = Clock::now();
        submit_us = micros(submitted - start);
        Fd completion(exec.out_fence_fd);
        if (completion.value < 0)
            throw std::runtime_error("no ANE completion fence");
        pollfd wait{completion.value, POLLIN, 0};
        int status;
        do {
            status = poll(&wait, 1, 3000);
        } while (status < 0 && errno == EINTR);
        if (status != 1 || !(wait.revents & POLLIN))
            throw std::runtime_error("ANE completion fence did not signal");
        sync_file_info info{};
        ane_ioctl(completion.value, SYNC_IOC_FILE_INFO, &info);
        if (info.status != 1)
            throw std::runtime_error("ANE completion fence reported failure");
        wait_us = micros(Clock::now() - submitted);
        return completion;
    }
#endif
};

struct Timings {
    int64_t queued{}, projection{}, solve{}, publication{}, total{};
    int64_t ane_submit{}, ane_wait{};
    Signal signal{};
    Fd completion;
};

class GpuSolver {
    struct Layout { unsigned terms; float scale; };

    Compute shader;
    Buffer light, transport;
    Layout layout;

public:
    GpuSolver(Vulkan& gpu, const fs::path& shader_path, const std::vector<char>& weights, bool compact)
        : shader(gpu, shader_path, 3, sizeof(Layout)),
          light(gpu, compact ? sizeof(Compact) : sizeof(Light)),
          transport(gpu, weights.size()),
          layout{compact ? compact_terms : dense_terms, compact ? 1.f / 32.f : 1.f}
    {
        if (weights.size() != layout.terms * probes * sizeof(_Float16))
            throw std::runtime_error("wrong GPU transport size");
        transport.write(weights);
    }

    Signal run(Queue& queue, const void* input, Buffer& output)
    {
        light.write(input, light.size);
        return shader.run(queue, {&light, &transport, &output}, &layout, probes / 64);
    }
};

struct FramePush { unsigned number, lit, verify, epoch; };

enum class Mode { dense_gpu, compact_gpu, compact_paired, ane, ane_fenced, emulated };

Mode parse_mode(std::string_view mode)
{
    if (mode == "dense-gpu") return Mode::dense_gpu;
    if (mode == "compact-gpu") return Mode::compact_gpu;
    if (mode == "compact-paired") return Mode::compact_paired;
    if (mode == "ane") return Mode::ane;
#ifdef DRM_IOCTL_ANE_H16_EXEC_SYNC
    if (mode == "ane-fenced") return Mode::ane_fenced;
#endif
    if (mode == "emulated") return Mode::emulated;
    throw std::runtime_error("unknown solver");
}

int main(int argc, char** argv) try
{
    if (argc == 2 && std::string_view(argv[1]) == "--probe-fenced") {
        Fd file(open("/dev/accel/accel0", O_RDWR | O_CLOEXEC));
        if (file.value < 0)
            throw std::system_error(errno, std::generic_category(), "open ANE");
        check_ane_abi(file.value, true);
        Vulkan gpu(false, true);
        std::cerr << gpu.properties.deviceName << " / " << gpu.driver.driverName
                  << ", DMA-BUF storage and sync-file imports available\n";
        return 0;
    }
    if (argc != 8)
        throw std::runtime_error("usage: courtyard KIT MODE FRAMES RATE SOFTWARE CHECK_PIXELS FORCE_LATE");
    const fs::path kit = argv[1], dense = kit / "k512", compact = kit / "k96";
    std::string_view solver(argv[2]);
    constexpr std::string_view emitter_suffix = "-emitters";
    const bool emitter_input = solver.ends_with(emitter_suffix);
    if (emitter_input)
        solver.remove_suffix(emitter_suffix.size());
    const auto mode = parse_mode(solver);
    const bool direct = mode == Mode::ane_fenced;
    const unsigned frames = std::stoul(argv[3]);
    const unsigned rate = std::stoul(argv[4]);
    const bool software = std::string_view(argv[5]) == "1";
    const bool check_pixels = std::string_view(argv[6]) == "1";
    const bool force_late = std::string_view(argv[7]) == "1";
    if (frames < 96 || frames > 30000 || rate > 240 || (software && (mode == Mode::ane || direct)) ||
        (!software && mode == Mode::emulated) || (emitter_input && mode == Mode::dense_gpu))
        throw std::runtime_error("invalid run configuration");

    std::array<Light, fixture_banks> lights;
    std::array<Compact, fixture_banks> packed;
    std::array<std::vector<char>, fixture_banks> expected, modeled;
    const Projection project;
    for (unsigned i = 0; i < fixture_banks; ++i) {
        const auto name = std::to_string(i) + ".bin";
        lights[i] = load_array<Light>(dense / ("lights-" + name));
        packed[i] = load_array<Compact>(compact / ((emitter_input ? "emitters-" : "lights-") + name));
        expected[i] = read_bytes(dense / ("reference-" + name));
        modeled[i] = read_bytes(compact / ((emitter_input ? "modeled-emitters-" : "modeled-") + name));
        if (expected[i].size() != page_bytes || modeled[i].size() != page_bytes)
            throw std::runtime_error("wrong reference size");
    }

    Vulkan gpu(software, direct);
    std::cerr << gpu.properties.deviceName << " driver=" << gpu.driver.driverName
              << " driver_id=" << gpu.driver.driverID << " compute_queues=" << gpu.queue_count << '\n';
    const auto dense_weights = read_bytes(dense / "transport.bin");
    const auto compact_weights = read_bytes(compact / "transport.bin");
    Compute draw(gpu, kit / "courtyard.spv", 4, sizeof(FramePush));
    GpuSolver rescue(gpu, kit / "solve.spv", dense_weights, false);
    std::unique_ptr<GpuSolver> background;
    std::array<std::unique_ptr<NeuralSolver>, 2> ane;
    const bool paired = mode == Mode::compact_paired;
    const bool compact_gpu = mode == Mode::compact_gpu || paired;
    if (mode == Mode::dense_gpu || compact_gpu)
        background = std::make_unique<GpuSolver>(gpu, kit / (paired ? "solve-paired.spv" : "solve.spv"),
            compact_gpu ? compact_weights : dense_weights, compact_gpu);
    if (mode == Mode::ane || direct)
        ane[0] = std::make_unique<NeuralSolver>(compact / "program", compact_weights, direct);

    // The render queue retires each frame before its probe bank can be reused.
    std::array<std::unique_ptr<Buffer>, 2> pages;
    std::unique_ptr<ExternalSemaphore> wait_ane;
#ifdef DRM_IOCTL_ANE_H16_EXEC_SYNC
    if (direct) {
        ane[1] = std::make_unique<NeuralSolver>(compact / "program", compact_weights, true);
        wait_ane = std::make_unique<ExternalSemaphore>(gpu.device);
        for (unsigned i = 0; i < pages.size(); ++i) {
            auto export_fd = ane[i]->export_output();
            pages[i] = std::make_unique<Buffer>(gpu, page_bytes, &export_fd);
        }
    }
#endif
    if (!direct)
        for (auto& page : pages)
            page = std::make_unique<Buffer>(gpu, page_bytes);
    Buffer fallback(gpu, page_bytes), reference(gpu, page_bytes);
    Buffer image(gpu, image_bytes), checks(gpu, 8);
    std::vector<uint8_t> pixels(check_pixels ? image_bytes : 0);

    const auto solve = [&](unsigned epoch, unsigned slot, Clock::time_point queued) {
        Timings timing{};
        const auto start = Clock::now();
        timing.queued = micros(start - queued);
        const unsigned fixture = epoch % fixture_banks;
        const auto& light = lights[fixture];
        auto& output = *pages[slot];
        if (mode == Mode::dense_gpu) {
            timing.signal = background->run(gpu.update_queue(), light.data(), output);
            timing.solve = micros(Clock::now() - start);
        } else {
            const Compact coefficients = emitter_input
                ? project(courtyard_emitters(fixture), courtyard_ambient) : project(light);
            const auto projected = Clock::now();
            timing.projection = micros(projected - start);
            if (compact_gpu) {
                timing.signal = background->run(gpu.update_queue(), coefficients.data(), output);
                timing.solve = micros(Clock::now() - projected);
            } else if (mode == Mode::ane) {
                std::tie(timing.solve, timing.publication) = ane[0]->run(coefficients, output);
#ifdef DRM_IOCTL_ANE_H16_EXEC_SYNC
            } else if (direct) {
                timing.completion = ane[slot]->run_fenced(coefficients, timing.ane_submit, timing.ane_wait);
                timing.solve = micros(Clock::now() - projected);
#endif
            } else {
                for (size_t i = 0; i < coefficients.size(); ++i)
                    if (std::abs(float(coefficients[i]) - float(packed[fixture][i])) > 0.00001f)
                        throw std::runtime_error("runtime projection differs from reference");
                output.write(modeled[fixture]);
                timing.publication = micros(Clock::now() - projected);
            }
        }
        timing.total = micros(Clock::now() - queued);
        return timing;
    };

    auto print_bank = [direct](unsigned epoch, const Timings& timing) {
        std::cout << "bank," << epoch << ',' << timing.queued << ',' << timing.projection << ','
                  << timing.solve << ',' << timing.publication << ',' << timing.total << '\n';
        if (direct)
            std::cout << "fence," << epoch << ',' << timing.ane_submit << ',' << timing.ane_wait
                      << ',' << timing.publication << '\n';
    };

    unsigned active = 0, queued_epoch = 0;
    auto first = solve(0, active, Clock::now());
    auto publication = [&](Timings& ready) {
        if (!direct)
            return ready.signal;
        const auto start = Clock::now();
        const Signal fence = wait_ane->wait_for(ready.completion);
        ready.publication = micros(Clock::now() - start);
        ready.total += ready.publication;
        return fence;
    };
    Signal signal = publication(first);
    Buffer* current = pages[active].get();
    print_bank(0, first);
    std::cout << "publish,0,0\n";
    std::future<Timings> pending;
    unsigned rescues = 0, worst_channel = 0;
    uint64_t pixels_outside = 0, retired = 0, pixel_hash = 14695981039346656037ull;
    const auto origin = Clock::now();
    auto previous = origin;
    for (unsigned frame = 0; frame < frames; ++frame) {
        const auto due = origin + (rate ? std::chrono::nanoseconds(uint64_t(frame) * 1'000'000'000 / rate) : 0ns);
        if (rate)
            std::this_thread::sleep_until(due);
        const auto start = Clock::now();
        const unsigned epoch = frame / period;
        if (frame % period == period - lookahead && (frame / period + 1) * period < frames) {
            if (pending.valid()) {
                if (pending.wait_for(0us) == std::future_status::ready)
                    print_bank(queued_epoch, pending.get());
            }
            if (!pending.valid()) {
                queued_epoch = epoch + 1;
                pending = std::async(std::launch::async, solve, queued_epoch, active ^ 1u, Clock::now());
            }
        }
        if (frame % period == 0) {
            reference.write(expected[epoch % fixture_banks]);
            if (epoch > 0) {
                const bool ready = pending.valid() && queued_epoch == epoch &&
                                   pending.wait_for(0us) == std::future_status::ready;
                if (ready && !force_late) {
                    Timings timing = pending.get();
                    active ^= 1u;
                    signal = publication(timing);
                    print_bank(epoch, timing);
                    current = pages[active].get();
                    std::cout << "publish," << epoch << ',' << active << '\n';
                } else {
                    const auto rescue_start = Clock::now();
                    signal = rescue.run(gpu.render, lights[epoch % fixture_banks].data(), fallback);
                    current = &fallback;
                    ++rescues;
                    std::cout << "rescue," << epoch << ',' << micros(Clock::now() - rescue_start) << '\n';
                }
            }
        }

        const FramePush push{frame, 1, frame % period == 0, epoch};
        const std::array<uint32_t, 2> reset{};
        if (push.verify)
            checks.write(reset.data(), sizeof(reset));
        const bool external_bank = direct && current != &fallback;
        const bool acquire = external_bank && push.verify;
        const bool release = frame % period == period - 1 || frame + 1 == frames;
        const auto draw_start = Clock::now();
        draw.run(gpu.render, {current, &reference, &image, &checks}, &push, width / 16, height / 8,
                 signal, acquire ? current : nullptr,
                 external_bank && release ? current : nullptr);
        if (direct)
            signal = {};
        const auto finish = Clock::now();
        if (external_bank && (acquire || release))
            std::cout << "ownership," << frame << ',' << active << ',' << acquire << ',' << release
                      << ',' << micros(finish - draw_start) << '\n';
        if (push.verify) {
            const auto* verified = static_cast<const uint32_t*>(checks.map);
            if (verified[0] != rows * probes / 2 || verified[1])
                throw std::runtime_error("GPU probe coefficient parity failed at epoch " + std::to_string(epoch));
        }
        if (check_pixels) {
            std::memcpy(pixels.data(), image.map, pixels.size());
            for (uint8_t value : pixels)
                pixel_hash = (pixel_hash ^ value) * 1099511628211ull;
            const FramePush ref_push{frame, 1, 0, epoch};
            draw.run(gpu.render, {&reference, &reference, &image, &checks}, &ref_push, width / 16, height / 8);
            const auto* truth = static_cast<const uint8_t*>(image.map);
            for (size_t i = 0; i < pixels.size(); i += 4) {
                unsigned error = 0;
                for (unsigned channel = 0; channel < 4; ++channel)
                    error = std::max(error, unsigned(std::abs(int(pixels[i + channel]) - truth[i + channel])));
                worst_channel = std::max(worst_channel, error);
                pixels_outside += error > 1;
            }
        }
        std::cout << "frame," << frame << ',' << micros(finish - start) << ',' << micros(finish - previous)
                  << ',' << micros(finish - due) << '\n';
        previous = finish;
        ++retired;
    }
    if (pending.valid())
        print_bank(queued_epoch, pending.get());
    if (check_pixels)
        std::cout << "pixels," << pixel_hash << '\n';
    std::cout << "result," << retired << ',' << rescues << ',' << pixels_outside << ',' << worst_channel << '\n';
    return pixels_outside ? 1 : 0;
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 1;
}
