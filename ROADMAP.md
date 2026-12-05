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
- Hardware verification across representative `(H, W, Cin, Cout)` shapes on H17 (T8140) and H16 (T8132).

## Milestone 2 — Dense and depthwise 3×3 convolution
- Spatial kernel layout, padding, stride, and channel/tile constraints for dense and depthwise 3×3 convolutions.
- Independent legal tiling chooser respecting hardware work-unit, output-group, and L2 footprint bounds.
- Hardware verification across shapes, boundary dimensions, and multi-run determinism checks.

## Milestone 3 — Planar Engine (PE) elementwise ops and activations
- Two-source elementwise ops (`add`, `sub`, `mul`, `max`, `min`, broadcast forms) and one-source linear/scale/bias chains.
- Hardware-verified LUT activation tables and fused activations.
- Hardware verification including edge/special fp16 values.

## Milestone 4 — Multi-task graphs, L2 chaining, and static safety verifier
- Multi-task scheduling with explicit L2/DRAM surface allocation, staging geometry, and synchronization (wait bits, dependency ordering, rings).
- Static safety checker verifying L2 footprint bounds, memory-hazard freedom, and cross-engine ordering on every emitted program.
- Hardware verification on multi-layer chains and residual blocks (including stress/repeatability runs).

## Milestone 5 — End-to-end workloads, formal verification, and broader operator coverage
- **Shipped (verified byte-identically on M4 Air H16 & M5 Air H17):**
  - Multi-layer IR (`HighOp` → `CoreOp` → `AneProgram` → HWX) with Lean 4 ONNX/SafeTensors compilation and fail-closed `--strict-verified` translation validation against `Vane/Spec/Machine.lean`.
  - Spatial H-strip and W-strip splitting (incl. `StripMode.auto` 2 MiB rolling L2 strips), SOK channel splitting (`Cout > 512`), and multi-output packed surfaces; buffer donation is formally verified (`runProgramConcurrentDonated`) and its donation-synchronized HWX binaries ran byte-identically on distinct Linux ABI v3 surfaces (Linux ABI v3 does not yet expose physical input/output BO aliasing).
  - Bit-exact verified `kh×kw` dense & depthwise convolutions (incl. DnCNN-20, ResNet, MobileNet, U-Net blocks), all 25 standalone and fused NE activation ops (`copy`, `relu`, and 23 LUTs), PE/NE pooling, PE/NE reductions, softmax, LayerNorm, RMSNorm, 4D `reshape`/`transpose` and C-axis `slice`/`concat`, batched/head-stacked `matmul`, multi-head SDPA, and full Transformer blocks.
- **Upcoming:**
  - Camera-denoise end-to-end compilation and on-device benchmarking (1080p / 720p / VGA on the default kernel command line).
  - Quantized-op (`int8`/`int4`/palette) formal verification and expanded ONNX operator coverage under `--strict-verified`.
  - Extended SoC coverage (newer generations as Linux `accel/ane` driver support lands).
