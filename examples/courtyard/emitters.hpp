// SPDX-License-Identifier: MIT
#pragma once

#include "projection.hpp"

inline constexpr float courtyard_ambient = .075f;

inline EmitterBank<2> courtyard_emitters(unsigned bank)
{
    constexpr std::array<float, channels> tungsten{1.f, .44f, .19f};
    constexpr std::array<float, channels> moon{.16f, .38f, 1.f};
    const float gain = bank == 1 ? .35f : .86f;
    EmitterBank<2> result;
    for (unsigned key = 0; key < keyframes; ++key) {
        const float t = float(key) / (keyframes - 1);
        const float pulse = .2f + .7f * t;
        auto& [warm, cool] = result[key];
        warm = {bank == 1 ? 1.f - pulse : pulse, .34f, 12.f, {}};
        cool = {.67f, .73f, 16.f, {}};
        for (unsigned c = 0; c < channels; ++c) {
            warm.gain[c] = 1.9f * gain * tungsten[c];
            cool.gain[c] = (1.1f - gain) * moon[c];
        }
    }
    return result;
}
