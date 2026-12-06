# Courtyard ANE and Vulkan relighting

The example renders a moving view of a courtyard with a 64 × 64 grid of lighting probes. Its lighting bank holds four RGB keyframes. Smooth emitters are projected into 96 cosine components, and the baked transport maps those components to the grid. This reduces each bank's matrix multiply from 25.2 to 4.7 million MACs while preserving the 96 KiB output format.

The same Vulkan shader renders every arm. A second compute queue runs the dense and compact GPU controls. The paired compact control reuses each packed light word for two terms, preserving FP32 FMA order. The H17 arms publish the in-place result via a CPU copy or import the ANE output directly as a DMA-BUF. A late bank falls back to a dense solve on the render queue. The compact fixture covers smooth lighting. Sharp point emitters require the dense transport.

The grid projector accepts sampled light fields. The direct emitter projector evaluates the horizontal and vertical cosine coefficients of each Gaussian, multiplies them to get a spatial response, then applies the RGB gains. This shares the spatial calculation across all three channels and avoids materializing the FP16 light grid on the compact path.

## Build

Use a C++20 compiler with binary16 support, Python with NumPy, Vulkan headers and loader, `glslangValidator`, `spirv-val`, and a Linux DRM UAPI directory containing `ane_accel.h`, `drm.h` and `drm_mode.h`. The fenced mode requires the header from [Linux #3585](https://github.com/aurora-silicon/linux/pull/3585) or later.

From the Vane checkout:

```sh
lake build vane
examples/courtyard/build.sh /tmp/courtyard .lake/build/bin/vane /path/to/linux/include/uapi/drm
```

The build generates and verifies the H17 program, compiles the shaders and writes `SHA256SUMS`. For an AArch64 cross-build, set `CXX` to the target compiler and `VULKAN_LOADER` to the target loader's shared library. The fixture generator uses `HOST_CXX`. Set `VULKAN_HEADERS` for headers outside the compiler's default include path and `PYTHON` for a NumPy-enabled virtual environment.

## Correctness smoke

With Lavapipe, run the software smoke. The H17 arm uses the signed fixed-point model's output and the shader still checks every rendered frame. The original and paired compact GPU arms must produce the same full-frame checksum.

```sh
cd /tmp/courtyard
sha256sum --strict -c SHA256SUMS
python3 -B smoke.py . ./software --mode software
python3 -B smoke.py . ./software-emitters --mode software --emitters
```

On an H17 system, `./courtyard --probe-fenced` checks for accel/ane ABI 3.2, DMA-BUF storage buffer import, foreign ownership and sync-file semaphore support. Use the installed Borealis ICD and the exact running kernel release.

```sh
python3 -B smoke.py . ./device --mode fenced --expected-kernel "$(uname -r)"
```

The fenced smoke compares both H17 paths over 160 frames and checks that they produce identical rendered checksums. Both imported banks must be reused with acquire and release recorded. A forced-late run must perform four exact GPU rescues. The `stock` mode runs the userspace-copy path on older H17 kernels that support in-place execution. Add `--emitters` to exercise the direct projector. Both projectors use the dense reference for the coefficient and image gates.

## Timing

Run `measure.py ./courtyard . ./timing --expected-kernel "$(uname -r)"` for the stock matrix and add `--fenced` on ABI 3.2. The harness records headless frame intervals, 120 Hz deadlines, worker projection and solve timing, semaphore import, and first and last draw timing with ownership transfers. The summary preserves missed bank deadlines and distinguishes temperature-matched pairs. The timings cover this renderer and fixture.

Add `--emitters` for a matrix comparing the two projectors on paired compact GPU and in-place ANE. With `--fenced`, the same projector comparison also runs on fenced ANE.

Before the paired GPU control was added, stock Neo measured compact ANE p99 frame spacing of 305.5 µs versus 337.0 µs for the original compact GPU path across six stress blocks. Both passed image parity and every 120 Hz deadline. Those blocks fell below the planned thermal band. The paired GPU and actual H17 fenced arms still need on-device comparisons.
