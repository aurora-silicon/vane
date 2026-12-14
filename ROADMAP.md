# Roadmap

`vane` is built in small vertical slices. Each milestone adds a self-contained capability backed by unit tests, static safety checks, and Linux on-device tests running through `accel/ane` on the default kernel command line.

## Milestone 0 — Project skeleton and device test harness
- Lean 4 / Lake build and Nix flake checks.
- Minimal program container emitter and Linux `accel/ane` test runner (`ioctls`, buffer setup, multi-run repeatability check, reference comparison).
- Independent float64 / PyTorch reference harness for verifying numerical outputs.

## Milestone 1 — Single-task fp16 1×1 convolution
- Explicit machine register schema and bitfield encoder (no implicit omission shortcuts).
- Single-task fp16 pointwise convolution (with optional bias and ReLU) and legal tile chooser.
- Static field-width and basic task-legality checks.
- Hardware verification across representative `(H, W, Cin, Cout)` shapes on H17 (T8140) and H16 (T8132), plus `(16, 32, 64, 64)` with bias and ReLU on H16 (T6040 / J614s).

## Milestone 2 — Dense and depthwise 3×3 convolution
- Spatial kernel layout, padding, stride, and channel/tile constraints for dense and depthwise 3×3 convolutions.
- Independent legal tiling chooser respecting hardware work-unit, output-group, and L2 footprint bounds.
- Hardware verification across shapes, boundary dimensions, and multi-run determinism checks.
- H16 (T6040 / J614s) hardware verification for dense 3×3 at `(16, 32, 64, 64)` with stride 1, same padding, bias, and SiLU.

## Milestone 3 — Planar Engine (PE) elementwise ops and activations
- Two-source elementwise ops (`add`, `sub`, `mul`, `max`, `min`, broadcast forms) and one-source linear/scale/bias chains.
- Hardware-verified LUT activation tables and fused activations.
- Hardware verification including edge/special fp16 values.
- H16 (T6040 / J614s) hardware verification for PE add with `4×8×16 + 4×1×1` broadcast and LUT tanh at `8×16×32` (CHW).

## Milestone 4 — Multi-task graphs, L2 chaining, and static safety verifier
- Multi-task scheduling with explicit L2/DRAM surface allocation, staging geometry, and synchronization (wait bits, dependency ordering, rings).
- Static safety checker verifying L2 footprint bounds, memory-hazard freedom, and cross-engine ordering on every emitted program.
- Hardware verification on multi-layer chains and residual blocks (including stress/repeatability runs).
- H16 (T6040 / J614s) hardware verification for a four-task convolution/PE/LUT chain and a three-task residual graph, both with `16×8×16` (CHW) input.

## Milestone 5 — End-to-end workloads, formal verification, and broader operator coverage
- **Shipped (end-to-end verified `compile-onnx`, v3):**
  - Single unbroken Lean 4 end-to-end soundness theorem (`Vane.Proofs.E2E.compileOnnxBytes_e2e_sound` over `Vane/Spec/OnnxGraphSem.lean` and `Vane/Spec/FrozenE2E.lean`) compiling self-contained static-shape FP16 `.onnx` bytes to sealed `VerifiedUnifiedChain` `.hwx` bundles, backed by 66 SHA-256 pins (`spec-pins.sha256`), single-closure-hash `.olean` auditing (`Test/Audit.lean`), and ONNX Runtime differential testing (`tests/ort_diff_test.py` / `ort-diff`).
  - 15 end-to-end verified ONNX operators: `Relu`, `Clip`, `Sigmoid`, `HardSigmoid`, `HardSwish`, `Sub`, `Add`, `Mul`, `Concat` (`axis=1`), `Conv` (1×1 / 3×3 / depthwise / stride-2 SOK + bit-exact `Conv+Act` fusion), `GlobalAveragePool` (incl. wide-channel `C > 384` split), `Flatten`, `Gemm` (static matvec & 2D dynamic `M×K @ K×N` incl. multi-slice `M > 16`), `MaxPool`, and `AveragePool` (incl. `ceil_mode`).
  - Verified `0 ULP` vs. `vane sim-hwx` on live M5 Air (H17) silicon across 6 pinned CI fixtures (`tests/models/`), 7 pretrained ImageNet-1K CNNs (MobileNetV2-1.0, ResNet-18, ResNet-50, MobileNetV3-Small/Large, GoogLeNet, SqueezeNet 1.1), and `examples/courtyard` 2D dynamic `Gemm` (`[12, 96] @ [96, 4096]`), plus M4 Air (H16) verification for `relu_fp16` and `dncnn20_fp16`. See [VerifyRoadmap.md](VerifyRoadmap.md) for the v3 milestone breakdown.
  - Spatial H-strip and W-strip splitting (incl. `StripMode.auto` 2 MiB rolling L2 strips), SOK channel splitting (`Cout > 512` and stride-2 3×3), `--partition` DAG chaining, `--spatial-tile` 2D windowed tiling, and multi-output packed surfaces; buffer donation is formally verified (`runProgramConcurrentDonated`) and its donation-synchronized HWX binaries ran byte-identically on distinct Linux ABI v3 surfaces (Linux ABI v3 does not yet expose physical input/output BO aliasing).
- **Shipped in verified `CoreIR ↔ HWX` backend (verified byte-identically on M4 Air H16 & M5 Air H17; queued for future E2E `compile-onnx` milestones):**
  - Native quantized & palettized NE convolutions across all 9 hardware formats (`int8`, `uint8`, `int4`, `uint4`, `pal1`, `pal2`, `pal4`, `pal6`, `pal8`) with optional ReLU or fused 128-byte NE LUTs, all 25 standalone and fused NE activation ops (`copy`, `relu`, and 23 LUTs), PE/NE reductions, `Softmax`, `LayerNorm`, `RMSNorm`, general 2D/3D/4D `reshape`/`transpose`/`slice`/`concat` views, batched 3D/4D `matmul`, multi-head SDPA, and full Transformer blocks.
- **Upcoming:**
  - Wiring verified backend primitives (`Softmax`, `LayerNorm`, `RMSNorm`, quantized weights, general views, multi-head SDPA / Transformer blocks) into `OnnxGraphSem.lean` and `vane compile-onnx` via Lane A → Lane B milestones.
  - Camera-denoise end-to-end compilation and on-device benchmarking (1080p / 720p / VGA on the default kernel command line).
  - Extended SoC coverage (newer generations as Linux `accel/ane` driver support lands).
