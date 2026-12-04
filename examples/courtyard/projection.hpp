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
using Light = std::array<_Float16, rows * dense_terms>;
using Compact = std::array<_Float16, rows * compact_terms>;

class Projection {
    std::array<std::pair<unsigned, unsigned>, compact_terms> frequency;
    std::array<std::array<double, 32>, 32> horizontal;
    std::array<std::array<double, 16>, 16> vertical;
    unsigned horizontal_terms{};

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
        for (const auto& [u, v] : frequency)
            horizontal_terms = std::max(horizontal_terms, u + 1);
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
};
