// SPDX-License-Identifier: MIT
#include <algorithm>
#include <array>
#include <cmath>
#include <filesystem>
#include <fstream>
#include <stdexcept>
#include <vector>

#include "geometry.h"

struct Blocker { float x, y, radius, height; };
constexpr Blocker pillars[] = {{.26f,.28f,.075f,.37f}, {.60f,.15f,.09f,.41f},
                               {.51f,.61f,.075f,.54f}, {.84f,.64f,.065f,.49f}};

static float transfer(float px, float py, float lx, float ly)
{
    float dx = lx - px, dy = ly - py;
    float radius2 = dx * dx + dy * dy;
    for (auto [cx, cy, radius, height] : pillars) {
        float t = radius2 > 0.f
            ? std::clamp(((cx - px) * dx + (cy - py) * dy) / radius2, 0.f, height) : 0.f;
        float ax = px + t * dx - cx, ay = py + t * dy - cy;
        if (ax * ax + ay * ay < radius * radius)
            return 0.f;
    }
    float distance = 1.f + radius2;
    return 1.f / (LIGHT_COUNT * distance * std::sqrt(distance));
}

static void write(const std::filesystem::path& path, const std::vector<_Float16>& values)
{
    std::ofstream f(path, std::ios::binary);
    f.exceptions(std::ios::failbit | std::ios::badbit);
    f.write(reinterpret_cast<const char*>(values.data()), values.size() * sizeof(values.front()));
}

int main(int argc, char** argv)
{
    if (argc != 2)
        throw std::runtime_error("usage: fixture BUNDLE");
    std::filesystem::path out(argv[1]);
    std::vector<_Float16> matrix(LIGHT_COUNT * PROBE_COUNT);
    for (int light = 0; light < LIGHT_COUNT; ++light) {
        float lx = (light % 32 + .5f) / 32, ly = (light / 32 + .5f) / 16;
        for (int i = 0; i < PROBE_COUNT; ++i) {
            float px = (i % PROBE_SIDE + .5f) / PROBE_SIDE, py = (i / PROBE_SIDE + .5f) / PROBE_SIDE;
            matrix[light * PROBE_COUNT + i] = static_cast<_Float16>(transfer(px, py, lx, ly));
        }
    }
    write(out / "transport.bin", matrix);
    for (int epoch = 0; epoch < EPOCHS; ++epoch) {
        std::vector<_Float16> lights(LIGHT_ROWS * LIGHT_COUNT), truth(LIGHT_ROWS * PROBE_COUNT);
        for (int row = 0; row < LIGHT_ROWS; ++row) {
            float t = float(row / 3) / (KEY_COUNT - 1);
            int c = row % 3;
            for (int light = 0; light < LIGHT_COUNT; ++light) {
                float x = (light % 32 + .5f) / 32, y = (light / 32 + .5f) / 16;
                float pulse = .2f + .7f * t;
                float dx = x - (epoch == 1 ? 1.f - pulse : pulse), dy = y - .34f;
                float warm = std::exp(-12.f * (dx * dx + dy * dy));
                float ex = x - .67f, ey = y - .73f;
                float cool = std::exp(-16.f * (ex * ex + ey * ey));
                constexpr std::array<float, 3> tungsten{1.f, .44f, .19f};
                constexpr std::array<float, 3> moon{.16f, .38f, 1.f};
                float gain = epoch == 1 ? .35f : .86f;
                lights[row * LIGHT_COUNT + light] = static_cast<_Float16>(
                    .075f + 1.9f * gain * tungsten[c] * warm + (1.1f - gain) * moon[c] * cool);
            }
            for (int probe = 0; probe < PROBE_COUNT; ++probe) {
                float sum = 0;
                for (int light = 0; light < LIGHT_COUNT; ++light)
                    sum += float(lights[row * LIGHT_COUNT + light]) * float(matrix[light * PROBE_COUNT + probe]);
                truth[row * PROBE_COUNT + probe] = static_cast<_Float16>(sum);
            }
        }
        write(out / ("lights-" + std::to_string(epoch) + ".bin"), lights);
        write(out / ("reference-" + std::to_string(epoch) + ".bin"), truth);
    }
}
