// SPDX-License-Identifier: MIT
#include "vulkan.hpp"
#include "drm.h"

#include <fcntl.h>
#include <iostream>
#include <memory>
#include <sys/ioctl.h>

constexpr size_t page_size = 98304;
constexpr unsigned slots = 2;

Fd completed_sync_file(int render_fd)
{
    drm_syncobj_create create{};
    create.flags = DRM_SYNCOBJ_CREATE_SIGNALED;
    if (ioctl(render_fd, DRM_IOCTL_SYNCOBJ_CREATE, &create) < 0)
        throw std::runtime_error("cannot create a signaled DRM syncobj");
    drm_syncobj_handle export_sync{};
    export_sync.handle = create.handle;
    export_sync.flags = DRM_SYNCOBJ_HANDLE_TO_FD_FLAGS_EXPORT_SYNC_FILE;
    export_sync.fd = -1;
    const int status = ioctl(render_fd, DRM_IOCTL_SYNCOBJ_HANDLE_TO_FD, &export_sync);
    drm_syncobj_destroy destroy{create.handle, 0};
    ioctl(render_fd, DRM_IOCTL_SYNCOBJ_DESTROY, &destroy);
    if (status < 0 || export_sync.fd < 0)
        throw std::runtime_error("cannot export the completed DRM fence");
    return Fd(export_sync.fd);
}

struct Producer {
    Vulkan& gpu;
    VkDeviceMemory memory{};
    void* mapping{};
    std::unique_ptr<Buffer> buffer;

    explicit Producer(Vulkan& gpu) : gpu(gpu)
    {
        constexpr auto type = VK_EXTERNAL_MEMORY_HANDLE_TYPE_DMA_BUF_BIT_EXT;
        VkPhysicalDeviceExternalBufferInfo info{VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_EXTERNAL_BUFFER_INFO};
        info.usage = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT;
        info.handleType = type;
        VkExternalBufferProperties external{VK_STRUCTURE_TYPE_EXTERNAL_BUFFER_PROPERTIES};
        vkGetPhysicalDeviceExternalBufferProperties(gpu.physical, &info, &external);
        if (!(external.externalMemoryProperties.externalMemoryFeatures & VK_EXTERNAL_MEMORY_FEATURE_EXPORTABLE_BIT))
            throw std::runtime_error("test Vulkan driver cannot export a DMA-BUF storage buffer");

        const VkExternalMemoryBufferCreateInfo external_buffer{VK_STRUCTURE_TYPE_EXTERNAL_MEMORY_BUFFER_CREATE_INFO,
            nullptr, type};
        VkBufferCreateInfo buffer_info{VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO, &external_buffer};
        buffer_info.size = page_size;
        buffer_info.usage = info.usage;
        VkBuffer backing;
        vk(vkCreateBuffer(gpu.device, &buffer_info, nullptr, &backing));
        VkMemoryRequirements req;
        vkGetBufferMemoryRequirements(gpu.device, backing, &req);
        uint32_t index = 0;
        constexpr auto flags = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
        for (; index < gpu.memory.memoryTypeCount; ++index)
            if ((req.memoryTypeBits & (1u << index)) &&
                (gpu.memory.memoryTypes[index].propertyFlags & flags) == flags)
                break;
        if (index == gpu.memory.memoryTypeCount)
            throw std::runtime_error("no coherent producer memory type");
        const VkExportMemoryAllocateInfo export_info{VK_STRUCTURE_TYPE_EXPORT_MEMORY_ALLOCATE_INFO, nullptr, type};
        const VkMemoryAllocateInfo allocation{VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO,
            &export_info, req.size, index};
        vk(vkAllocateMemory(gpu.device, &allocation, nullptr, &memory));
        vkDestroyBuffer(gpu.device, backing, nullptr);
        vk(vkMapMemory(gpu.device, memory, 0, page_size, 0, &mapping));
        const auto get_fd = reinterpret_cast<PFN_vkGetMemoryFdKHR>(
            vkGetDeviceProcAddr(gpu.device, "vkGetMemoryFdKHR"));
        if (!get_fd)
            throw std::runtime_error("cannot export memory fd");
        const VkMemoryGetFdInfoKHR fd_info{VK_STRUCTURE_TYPE_MEMORY_GET_FD_INFO_KHR, nullptr, memory, type};
        Fd original;
        vk(get_fd(gpu.device, &fd_info, &original.value));
        buffer = std::make_unique<Buffer>(gpu, page_size, &original);
        if (original.value != -1 || buffer->map)
            throw std::runtime_error("DMA-BUF import ownership mismatch");
    }

    ~Producer()
    {
        buffer.reset();
        vkUnmapMemory(gpu.device, memory);
        vkFreeMemory(gpu.device, memory, nullptr);
    }
};

int main(int argc, char** argv) try
{
    if (argc != 3)
        throw std::runtime_error("usage: offline-dmabuf FIXTURE AMD_RENDER_NODE");
    Vulkan gpu(false, true, VK_DRIVER_ID_MESA_RADV);
    std::cerr << gpu.properties.deviceName << " / " << gpu.driver.driverName << '\n';
    const fs::path fixture = argv[1];
    Fd render_fd(open(argv[2], O_RDWR | O_CLOEXEC));
    if (render_fd.value < 0)
        throw std::runtime_error("cannot open DRM render node");
    std::array<std::unique_ptr<Producer>, slots> producer;
    for (auto& page : producer)
        page = std::make_unique<Producer>(gpu);

    Buffer reference(gpu, page_size), image(gpu, 768 * 480 * 4), checks(gpu, 8);
    Compute draw(gpu, fixture / "courtyard.spv", 4, 16);
    ExternalSemaphore acquire(gpu.device);
    for (uint64_t bank = 0; bank < 8; ++bank) {
        const auto file = std::to_string(bank % 3) + ".bin";
        const auto model = read_bytes(fixture / "k96" / ("modeled-" + file));
        reference.write(read_bytes(fixture / "k512" / ("reference-" + file)));
        auto& page = *producer[bank % slots];

        std::memcpy(page.mapping, model.data(), model.size());
        auto sync = completed_sync_file(render_fd.value);
        const Signal wait = acquire.wait_for(sync);

        const std::array<uint32_t, 2> zero{};
        checks.write(zero.data(), sizeof(zero));
        const std::array<uint32_t, 4> push{static_cast<uint32_t>(bank * 32), 1, 1, static_cast<uint32_t>(bank)};
        draw.run(gpu.render, {page.buffer.get(), &reference, &image, &checks},
                 push.data(), 48, 60, wait, page.buffer.get(), page.buffer.get());
        const auto* parity = static_cast<const uint32_t*>(checks.map);
        if (parity[0] != 24576 || parity[1])
            throw std::runtime_error("GPU readback failed");
        std::cout << "bank " << bank << " slot " << bank % slots << " checked " << parity[0] * 2 << " coefficients\n";
    }
    return 0;
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 1;
}
