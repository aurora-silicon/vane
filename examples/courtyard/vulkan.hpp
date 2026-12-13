// SPDX-License-Identifier: MIT
#pragma once

#include <vulkan/vulkan.h>

#include <array>
#include <algorithm>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <mutex>
#include <stdexcept>
#include <string_view>
#include <vector>
#include <unistd.h>

namespace fs = std::filesystem;

inline void vk(VkResult result)
{
    if (result != VK_SUCCESS)
        throw std::runtime_error("Vulkan error " + std::to_string(result));
}

inline std::vector<char> read_bytes(const fs::path& path)
{
    std::ifstream file(path, std::ios::binary);
    file.exceptions(std::ios::badbit);
    if (!file)
        throw std::runtime_error("cannot open " + path.string());
    return {std::istreambuf_iterator<char>(file), {}};
}

struct Queue {
    VkQueue handle{};
    std::mutex submit;
};

struct Fd {
    int value{-1};
    Fd() = default;
    explicit Fd(int value) : value(value) {}
    Fd(const Fd&) = delete;
    Fd& operator=(const Fd&) = delete;
    Fd(Fd&& other) noexcept : value(other.value) { other.value = -1; }
    Fd& operator=(Fd&& other) noexcept
    {
        if (this != &other) {
            if (value >= 0)
                close(value);
            value = other.value;
            other.value = -1;
        }
        return *this;
    }
    ~Fd() { if (value >= 0) close(value); }
};

inline bool matches_backend(const VkPhysicalDeviceDriverProperties& driver, bool software)
{
    if (software)
        return driver.driverID == VK_DRIVER_ID_MESA_LLVMPIPE;
    return std::string_view(driver.driverName) == "Borealis" ||
           driver.driverID == VK_DRIVER_ID_MESA_HONEYKRISP;
}

struct Vulkan {
    VkInstance instance{};
    VkPhysicalDevice physical{};
    VkPhysicalDeviceProperties properties{};
    VkPhysicalDeviceDriverProperties driver{VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_DRIVER_PROPERTIES};
    VkPhysicalDeviceMemoryProperties memory{};
    VkDevice device{};
    uint32_t family{}, queue_count{};
    Queue render, update;

    explicit Vulkan(bool software, bool external = false, VkDriverId test_driver = {})
    {
        const VkApplicationInfo app{VK_STRUCTURE_TYPE_APPLICATION_INFO, nullptr, "courtyard", 0,
                                    nullptr, 0, VK_API_VERSION_1_2};
        VkInstanceCreateInfo info{VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO};
        info.pApplicationInfo = &app;
        vk(vkCreateInstance(&info, nullptr, &instance));

        uint32_t total = 0;
        vk(vkEnumeratePhysicalDevices(instance, &total, nullptr));
        std::vector<VkPhysicalDevice> candidates(total);
        vk(vkEnumeratePhysicalDevices(instance, &total, candidates.data()));
        for (auto candidate : candidates) {
            VkPhysicalDeviceProperties2 info{VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2, &driver};
            vkGetPhysicalDeviceProperties2(candidate, &info);
            if (test_driver ? driver.driverID == test_driver : matches_backend(driver, software)) {
                properties = info.properties;
                physical = candidate;
                break;
            }
        }
        if (!physical)
            throw std::runtime_error("requested Vulkan driver unavailable");
        vkGetPhysicalDeviceMemoryProperties(physical, &memory);
        vkGetPhysicalDeviceQueueFamilyProperties(physical, &total, nullptr);
        std::vector<VkQueueFamilyProperties> families(total);
        vkGetPhysicalDeviceQueueFamilyProperties(physical, &total, families.data());
        for (; family < total; ++family)
            if (families[family].queueFlags & VK_QUEUE_COMPUTE_BIT)
                break;
        if (family == total)
            throw std::runtime_error("no Vulkan compute queue");
        queue_count = families[family].queueCount;
        if (queue_count < 2 && !software && !test_driver)
            throw std::runtime_error("a fair hardware comparison requires two compute queues");

        const float priorities[] = {1.0f, 0.25f};
        VkDeviceQueueCreateInfo queues{VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO};
        queues.queueFamilyIndex = family;
        queues.queueCount = queue_count >= 2 ? 2 : 1;
        queues.pQueuePriorities = priorities;
        VkPhysicalDeviceTimelineSemaphoreFeatures features{
            VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_TIMELINE_SEMAPHORE_FEATURES, nullptr, VK_TRUE};
        VkDeviceCreateInfo device_info{VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO};
        device_info.pNext = &features;
        device_info.queueCreateInfoCount = 1;
        device_info.pQueueCreateInfos = &queues;
        const std::array extensions{VK_KHR_EXTERNAL_MEMORY_FD_EXTENSION_NAME,
                                    VK_EXT_EXTERNAL_MEMORY_DMA_BUF_EXTENSION_NAME,
                                    VK_EXT_QUEUE_FAMILY_FOREIGN_EXTENSION_NAME,
                                    VK_KHR_EXTERNAL_SEMAPHORE_FD_EXTENSION_NAME};
        if (external) {
            uint32_t count = 0;
            vk(vkEnumerateDeviceExtensionProperties(physical, nullptr, &count, nullptr));
            std::vector<VkExtensionProperties> supported(count);
            vk(vkEnumerateDeviceExtensionProperties(physical, nullptr, &count, supported.data()));
            for (const auto* extension : extensions) {
                if (std::ranges::none_of(supported, [&](const auto& p) {
                    return std::string_view(p.extensionName) == extension;
                }))
                    throw std::runtime_error(std::string("missing Vulkan extension ") + extension);
            }
            device_info.enabledExtensionCount = extensions.size();
            device_info.ppEnabledExtensionNames = extensions.data();
            constexpr auto handle = VK_EXTERNAL_MEMORY_HANDLE_TYPE_DMA_BUF_BIT_EXT;
            constexpr auto usage = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT;
            const VkPhysicalDeviceExternalBufferInfo check_info{
                VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_EXTERNAL_BUFFER_INFO, nullptr, 0, usage, handle};
            VkExternalBufferProperties properties_info{VK_STRUCTURE_TYPE_EXTERNAL_BUFFER_PROPERTIES};
            vkGetPhysicalDeviceExternalBufferProperties(physical, &check_info, &properties_info);
            if (!(properties_info.externalMemoryProperties.externalMemoryFeatures &
                  VK_EXTERNAL_MEMORY_FEATURE_IMPORTABLE_BIT))
                throw std::runtime_error("DMA-BUF import unsupported for a storage buffer");
            const VkPhysicalDeviceExternalSemaphoreInfo sync_info{
                VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_EXTERNAL_SEMAPHORE_INFO, nullptr,
                VK_EXTERNAL_SEMAPHORE_HANDLE_TYPE_SYNC_FD_BIT};
            VkExternalSemaphoreProperties sync_properties{VK_STRUCTURE_TYPE_EXTERNAL_SEMAPHORE_PROPERTIES};
            vkGetPhysicalDeviceExternalSemaphoreProperties(physical, &sync_info, &sync_properties);
            if (!(sync_properties.externalSemaphoreFeatures & VK_EXTERNAL_SEMAPHORE_FEATURE_IMPORTABLE_BIT))
                throw std::runtime_error("sync-file semaphore import unsupported");
        }
        vk(vkCreateDevice(physical, &device_info, nullptr, &device));
        vkGetDeviceQueue(device, family, 0, &render.handle);
        if (queue_count >= 2)
            vkGetDeviceQueue(device, family, 1, &update.handle);
    }

    Vulkan(const Vulkan&) = delete;
    Vulkan& operator=(const Vulkan&) = delete;

    ~Vulkan()
    {
        vkDestroyDevice(device, nullptr);
        vkDestroyInstance(instance, nullptr);
    }

    Queue& update_queue() { return update.handle ? update : render; }
};

struct Buffer {
    Vulkan& gpu;
    VkDeviceSize size;
    VkBuffer handle{};
    VkDeviceMemory memory{};
    void* map{};

    Buffer(Vulkan& gpu, VkDeviceSize size, Fd* source = nullptr) : gpu(gpu), size(size)
    {
        VkBufferCreateInfo info{VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO};
        info.size = size;
        info.usage = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT;
        constexpr auto dmabuf = VK_EXTERNAL_MEMORY_HANDLE_TYPE_DMA_BUF_BIT_EXT;
        const VkExternalMemoryBufferCreateInfo external{VK_STRUCTURE_TYPE_EXTERNAL_MEMORY_BUFFER_CREATE_INFO,
            nullptr, dmabuf};
        if (source)
            info.pNext = &external;
        vk(vkCreateBuffer(gpu.device, &info, nullptr, &handle));

        VkMemoryRequirements req;
        vkGetBufferMemoryRequirements(gpu.device, handle, &req);
        const VkMemoryDedicatedAllocateInfo dedicated{VK_STRUCTURE_TYPE_MEMORY_DEDICATED_ALLOCATE_INFO,
            nullptr, VK_NULL_HANDLE, handle};
        VkImportMemoryFdInfoKHR import{VK_STRUCTURE_TYPE_IMPORT_MEMORY_FD_INFO_KHR, &dedicated, dmabuf, -1};
        VkDeviceSize allocation_size = req.size;
        if (source) {
            const auto get_properties = reinterpret_cast<PFN_vkGetMemoryFdPropertiesKHR>(
                vkGetDeviceProcAddr(gpu.device, "vkGetMemoryFdPropertiesKHR"));
            if (!get_properties || source->value < 0)
                throw std::runtime_error("invalid exported DMA-BUF");
            const auto bytes = lseek(source->value, 0, SEEK_END);
            if (bytes < 0 || static_cast<VkDeviceSize>(bytes) < req.size)
                throw std::runtime_error("DMA-BUF is smaller than the storage buffer's allocation");
            allocation_size = bytes;
            VkMemoryFdPropertiesKHR properties{VK_STRUCTURE_TYPE_MEMORY_FD_PROPERTIES_KHR};
            vk(get_properties(gpu.device, dmabuf, source->value, &properties));
            req.memoryTypeBits &= properties.memoryTypeBits;
            import.fd = source->value;
        }
        const auto flags = source ? 0u : VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
        uint32_t type = 0;
        for (; type < gpu.memory.memoryTypeCount; ++type)
            if ((req.memoryTypeBits & (1u << type)) &&
                (gpu.memory.memoryTypes[type].propertyFlags & flags) == flags)
                break;
        if (type == gpu.memory.memoryTypeCount)
            throw std::runtime_error("no compatible Vulkan storage-buffer memory");
        const VkMemoryAllocateInfo alloc{VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO,
            source ? &import : nullptr, allocation_size, type};
        vk(vkAllocateMemory(gpu.device, &alloc, nullptr, &memory));
        if (source)
            source->value = -1; // The implementation owns a successfully imported fd.
        vk(vkBindBufferMemory(gpu.device, handle, memory, 0));
        if (!source)
            vk(vkMapMemory(gpu.device, memory, 0, size, 0, &map));
    }

    Buffer(const Buffer&) = delete;
    Buffer& operator=(const Buffer&) = delete;

    ~Buffer()
    {
        if (map)
            vkUnmapMemory(gpu.device, memory);
        vkDestroyBuffer(gpu.device, handle, nullptr);
        vkFreeMemory(gpu.device, memory, nullptr);
    }

    void write(const void* source, size_t length)
    {
        if (!map || length > size)
            throw std::runtime_error("invalid storage-buffer write");
        std::memcpy(map, source, length);
    }

    void write(const std::vector<char>& data) { write(data.data(), data.size()); }
};

struct Signal {
    VkSemaphore semaphore{};
    uint64_t value{};
};

class ExternalSemaphore {
    VkDevice device;
    VkSemaphore handle{};
    PFN_vkImportSemaphoreFdKHR import{};

public:
    explicit ExternalSemaphore(VkDevice device) : device(device)
    {
        import = reinterpret_cast<PFN_vkImportSemaphoreFdKHR>(
            vkGetDeviceProcAddr(device, "vkImportSemaphoreFdKHR"));
        if (!import)
            throw std::runtime_error("cannot load Vulkan sync-file import");
        const VkSemaphoreCreateInfo info{VK_STRUCTURE_TYPE_SEMAPHORE_CREATE_INFO, nullptr, 0};
        vk(vkCreateSemaphore(device, &info, nullptr, &handle));
    }

    ExternalSemaphore(const ExternalSemaphore&) = delete;
    ExternalSemaphore& operator=(const ExternalSemaphore&) = delete;
    ~ExternalSemaphore() { vkDestroySemaphore(device, handle, nullptr); }

    Signal wait_for(Fd& file)
    {
        if (file.value < 0)
            throw std::runtime_error("missing ANE completion fence");
        const VkImportSemaphoreFdInfoKHR info{VK_STRUCTURE_TYPE_IMPORT_SEMAPHORE_FD_INFO_KHR, nullptr,
            handle, VK_SEMAPHORE_IMPORT_TEMPORARY_BIT, VK_EXTERNAL_SEMAPHORE_HANDLE_TYPE_SYNC_FD_BIT,
            file.value};
        vk(import(device, &info));
        file.value = -1;
        return {handle, 0};
    }
};

class Compute {
    Vulkan& gpu;
    VkDescriptorSetLayout descriptors{};
    VkDescriptorPool pool{};
    VkDescriptorSet set{};
    VkPipelineLayout layout{};
    VkPipeline pipeline{};
    VkCommandPool commands{};
    VkCommandBuffer cmd{};
    VkFence fence{};
    VkSemaphore timeline{};
    uint64_t value{};
    unsigned binding_count;
    uint32_t push_size;

    void transfer(const Buffer& buffer, bool acquire)
    {
        constexpr VkAccessFlags read = VK_ACCESS_SHADER_READ_BIT;
        const VkBufferMemoryBarrier ownership{VK_STRUCTURE_TYPE_BUFFER_MEMORY_BARRIER, nullptr,
            acquire ? 0u : read, acquire ? read : 0u,
            acquire ? VK_QUEUE_FAMILY_FOREIGN_EXT : gpu.family,
            acquire ? gpu.family : VK_QUEUE_FAMILY_FOREIGN_EXT, buffer.handle, 0, VK_WHOLE_SIZE};
        vkCmdPipelineBarrier(cmd,
            acquire ? VK_PIPELINE_STAGE_TOP_OF_PIPE_BIT : VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
            acquire ? VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT : VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT,
            0, 0, nullptr, 1, &ownership, 0, nullptr);
    }

public:
    Compute(Vulkan& gpu, const fs::path& shader_path, unsigned bindings, uint32_t push_bytes)
        : gpu(gpu), binding_count(bindings), push_size(push_bytes)
    {
        std::array<VkDescriptorSetLayoutBinding, 4> bindings_info{};
        for (unsigned i = 0; i < bindings; ++i)
            bindings_info[i] = {i, VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 1, VK_SHADER_STAGE_COMPUTE_BIT, nullptr};
        const VkDescriptorSetLayoutCreateInfo set_info{VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO,
            nullptr, 0, bindings, bindings_info.data()};
        vk(vkCreateDescriptorSetLayout(gpu.device, &set_info, nullptr, &descriptors));

        const VkDescriptorPoolSize size{VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, bindings};
        const VkDescriptorPoolCreateInfo pool_info{VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO,
            nullptr, 0, 1, 1, &size};
        vk(vkCreateDescriptorPool(gpu.device, &pool_info, nullptr, &pool));
        const VkDescriptorSetAllocateInfo allocate{VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO,
            nullptr, pool, 1, &descriptors};
        vk(vkAllocateDescriptorSets(gpu.device, &allocate, &set));

        const VkPushConstantRange range{VK_SHADER_STAGE_COMPUTE_BIT, 0, push_bytes};
        const VkPipelineLayoutCreateInfo layout_info{VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO,
            nullptr, 0, 1, &descriptors, push_bytes ? 1u : 0u, push_bytes ? &range : nullptr};
        vk(vkCreatePipelineLayout(gpu.device, &layout_info, nullptr, &layout));

        const auto bytecode = read_bytes(shader_path);
        if (bytecode.empty() || bytecode.size() % sizeof(uint32_t))
            throw std::runtime_error("invalid SPIR-V");
        std::vector<uint32_t> words(bytecode.size() / sizeof(uint32_t));
        std::memcpy(words.data(), bytecode.data(), bytecode.size());
        const VkShaderModuleCreateInfo shader_info{VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO,
            nullptr, 0, bytecode.size(), words.data()};
        VkShaderModule shader;
        vk(vkCreateShaderModule(gpu.device, &shader_info, nullptr, &shader));
        VkComputePipelineCreateInfo pipeline_info{VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO};
        pipeline_info.stage = {VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO, nullptr, 0,
                               VK_SHADER_STAGE_COMPUTE_BIT, shader, "main", nullptr};
        pipeline_info.layout = layout;
        const VkResult result = vkCreateComputePipelines(gpu.device, VK_NULL_HANDLE, 1, &pipeline_info,
                                                         nullptr, &pipeline);
        vkDestroyShaderModule(gpu.device, shader, nullptr);
        vk(result);

        const VkCommandPoolCreateInfo command_pool{VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO,
            nullptr, VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT, gpu.family};
        vk(vkCreateCommandPool(gpu.device, &command_pool, nullptr, &commands));
        const VkCommandBufferAllocateInfo command_buffer{VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO,
            nullptr, commands, VK_COMMAND_BUFFER_LEVEL_PRIMARY, 1};
        vk(vkAllocateCommandBuffers(gpu.device, &command_buffer, &cmd));
        const VkFenceCreateInfo fence_info{VK_STRUCTURE_TYPE_FENCE_CREATE_INFO, nullptr, 0};
        vk(vkCreateFence(gpu.device, &fence_info, nullptr, &fence));
        const VkSemaphoreTypeCreateInfo timeline_type{VK_STRUCTURE_TYPE_SEMAPHORE_TYPE_CREATE_INFO,
            nullptr, VK_SEMAPHORE_TYPE_TIMELINE, 0};
        const VkSemaphoreCreateInfo timeline_info{VK_STRUCTURE_TYPE_SEMAPHORE_CREATE_INFO, &timeline_type, 0};
        vk(vkCreateSemaphore(gpu.device, &timeline_info, nullptr, &timeline));
    }

    Compute(const Compute&) = delete;
    Compute& operator=(const Compute&) = delete;

    ~Compute()
    {
        vkDestroySemaphore(gpu.device, timeline, nullptr);
        vkDestroyFence(gpu.device, fence, nullptr);
        vkDestroyCommandPool(gpu.device, commands, nullptr);
        vkDestroyPipeline(gpu.device, pipeline, nullptr);
        vkDestroyPipelineLayout(gpu.device, layout, nullptr);
        vkDestroyDescriptorPool(gpu.device, pool, nullptr);
        vkDestroyDescriptorSetLayout(gpu.device, descriptors, nullptr);
    }

    Signal run(Queue& queue, std::initializer_list<const Buffer*> buffers, const void* push,
               unsigned group_x, unsigned group_y = 1, Signal wait = {},
               const Buffer* acquire = nullptr, const Buffer* release = nullptr)
    {
        if (buffers.size() != binding_count)
            throw std::runtime_error("invalid shader binding count");
        std::array<VkDescriptorBufferInfo, 4> infos{};
        std::array<VkWriteDescriptorSet, 4> writes{};
        unsigned index = 0;
        for (const auto* buffer : buffers) {
            infos[index] = {buffer->handle, 0, buffer->size};
            writes[index] = {VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, nullptr, set, index, 0, 1,
                             VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, nullptr, &infos[index], nullptr};
            ++index;
        }
        vkUpdateDescriptorSets(gpu.device, binding_count, writes.data(), 0, nullptr);

        vk(vkResetFences(gpu.device, 1, &fence));
        vk(vkResetCommandBuffer(cmd, 0));
        const VkCommandBufferBeginInfo begin{VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO,
            nullptr, VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT, nullptr};
        vk(vkBeginCommandBuffer(cmd, &begin));
        if (acquire)
            transfer(*acquire, true);
        vkCmdBindPipeline(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, pipeline);
        vkCmdBindDescriptorSets(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, layout, 0, 1, &set, 0, nullptr);
        if (push_size)
            vkCmdPushConstants(cmd, layout, VK_SHADER_STAGE_COMPUTE_BIT, 0, push_size, push);
        vkCmdDispatch(cmd, group_x, group_y, 1);
        if (release)
            transfer(*release, false);
        const VkMemoryBarrier barrier{VK_STRUCTURE_TYPE_MEMORY_BARRIER, nullptr,
                                      VK_ACCESS_SHADER_WRITE_BIT, VK_ACCESS_HOST_READ_BIT};
        vkCmdPipelineBarrier(cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_PIPELINE_STAGE_HOST_BIT,
                             0, 1, &barrier, 0, nullptr, 0, nullptr);
        vk(vkEndCommandBuffer(cmd));

        ++value;
        const uint32_t waits = wait.semaphore ? 1 : 0;
        const VkTimelineSemaphoreSubmitInfo counts{VK_STRUCTURE_TYPE_TIMELINE_SEMAPHORE_SUBMIT_INFO,
            nullptr, waits, waits ? &wait.value : nullptr, 1, &value};
        const VkPipelineStageFlags stage = wait.value ? VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT
                                                      : VK_PIPELINE_STAGE_ALL_COMMANDS_BIT;
        const VkSubmitInfo submit{VK_STRUCTURE_TYPE_SUBMIT_INFO, &counts, waits,
            waits ? &wait.semaphore : nullptr, waits ? &stage : nullptr, 1, &cmd, 1, &timeline};
        {
            const std::lock_guard lock(queue.submit);
            vk(vkQueueSubmit(queue.handle, 1, &submit, fence));
        }
        vk(vkWaitForFences(gpu.device, 1, &fence, VK_TRUE, 5'000'000'000));
        return {timeline, value};
    }
};
