// SPDX-License-Identifier: MIT
#pragma once

#include <algorithm>
#include <array>
#include <cmath>
#include <numbers>
#include <tuple>
#include <utility>
#include <vector>

inline constexpr unsigned rows = 12, dense_terms = 512, compact_terms = 96;
inline constexpr unsigned channels = 3, keyframes = rows / channels;
using Light = std::array<_Float16, rows * dense_terms>;
using Compact = std::array<_Float16, rows * compact_terms>;

struct GaussianEmitter {
    float x, y, falloff;
    std::array<float, channels> gain;
};

template<size_t Count>
using EmitterBank = std::array<std::array<GaussianEmitter, Count>, keyframes>;

class Projection {
    std::array<std::pair<unsigned, unsigned>, compact_terms> frequency;
    std::array<std::array<double, 32>, 32> horizontal;
    std::array<std::array<double, 16>, 16> vertical;
    unsigned horizontal_terms{};
    unsigned vertical_terms{};

    template<size_t Samples>
    static auto gaussian_axis(float center, float falloff, unsigned count,
                              const std::array<std::array<double, Samples>, Samples>& basis)
    {
        std::array<double, Samples> samples;
        for (size_t i = 0; i < Samples; ++i) {
            const double offset = (i + 0.5) / Samples - center;
            samples[i] = std::exp(-double(falloff) * offset * offset);
        }
        std::array<double, Samples> projection{};
        for (unsigned f = 0; f < count; ++f) {
            double sum = 0;
            for (size_t i = 0; i < Samples; ++i)
                sum += basis[f][i] * samples[i];
            projection[f] = sum;
        }
        return projection;
    }

public:
    Projection()
    {
        std::vector<std::pair<unsigned, unsigned>> sorted;
        for (unsigned u = 0; u < 32; ++u)
            for (unsigned v = 0; v < 16; ++v)
                sorted.emplace_back(u, v);
        const auto key = [](auto xy) {
            const auto [u, v] = xy;
            return std::tuple(u * u + v * v, u + v, u, v);
        };
        std::ranges::sort(sorted, {}, key);
        std::copy_n(sorted.begin(), compact_terms, frequency.begin());
        for (const auto& [u, v] : frequency) {
            horizontal_terms = std::max(horizontal_terms, u + 1);
            vertical_terms = std::max(vertical_terms, v + 1);
        }
        for (unsigned u = 0; u < 32; ++u)
            for (unsigned x = 0; x < 32; ++x)
                horizontal[u][x] = std::cos(std::numbers::pi * u * (x + 0.5) / 32) / std::sqrt(u ? 16.0 : 32.0);
        for (unsigned v = 0; v < 16; ++v)
            for (unsigned y = 0; y < 16; ++y)
                vertical[v][y] = std::cos(std::numbers::pi * v * (y + 0.5) / 16) / std::sqrt(v ? 8.0 : 16.0);
    }

    Compact operator()(const Light& light) const
    {
        Compact output;
        for (unsigned row = 0; row < rows; ++row) {
            std::array<std::array<double, 32>, 16> expanded;
            for (unsigned y = 0; y < 16; ++y)
                for (unsigned x = 0; x < 32; ++x)
                    expanded[y][x] = static_cast<double>(light[row * dense_terms + y * 32 + x]);
            std::array<std::array<double, 16>, 32> scratch;
            for (unsigned u = 0; u < horizontal_terms; ++u) {
                for (unsigned y = 0; y < 16; ++y) {
                    double sum = 0;
                    for (unsigned x = 0; x < 32; ++x)
                        sum += expanded[y][x] * horizontal[u][x];
                    scratch[u][y] = sum;
                }
            }
            for (unsigned term = 0; term < compact_terms; ++term) {
                const auto [u, v] = frequency[term];
                double sum = 0;
                for (unsigned y = 0; y < 16; ++y)
                    sum += scratch[u][y] * vertical[v][y];
                output[row * compact_terms + term] = static_cast<_Float16>(sum);
            }
        }
        return output;
    }

    template<size_t Count>
    Compact operator()(const EmitterBank<Count>& bank, float ambient) const
    {
        Compact output;
        for (unsigned key = 0; key < keyframes; ++key) {
            std::array<std::array<double, compact_terms>, channels> coefficients{};
            for (auto& channel : coefficients)
                channel[0] = double(ambient) * std::sqrt(double(dense_terms));
            for (const auto& emitter : bank[key]) {
                const auto px = gaussian_axis(emitter.x, emitter.falloff, horizontal_terms, horizontal);
                const auto py = gaussian_axis(emitter.y, emitter.falloff, vertical_terms, vertical);
                for (unsigned term = 0; term < compact_terms; ++term) {
                    const auto [u, v] = frequency[term];
                    const double shape = px[u] * py[v];
                    for (unsigned c = 0; c < channels; ++c)
                        coefficients[c][term] += emitter.gain[c] * shape;
                }
            }
            for (unsigned c = 0; c < channels; ++c)
                for (unsigned term = 0; term < compact_terms; ++term)
                    output[(key * channels + c) * compact_terms + term] =
                        static_cast<_Float16>(coefficients[c][term]);
        }
        return output;
    }
};
