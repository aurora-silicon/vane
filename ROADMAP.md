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
- **Shipped (end-to-end verified `compile-onnx`, v3 Milestones 1–13):**
  - Single unbroken Lean 4 end-to-end soundness theorem (`Vane.Proofs.E2E.compileOnnxBytes_e2e_sound` over `Vane/Spec/OnnxGraphSem.lean` and `Vane/Spec/FrozenE2E.lean`) compiling self-contained static-shape FP16 & quantized/palettized `.onnx` bytes to sealed `VerifiedUnifiedChain` `.hwx` bundles, backed by `4,238/4,348` axiom-clean theorems (`vane-audit`), `1,118/1,118` Lean tests, 66 SHA-256 pins (`spec-pins.sha256`), single-closure-hash `.olean` auditing (`Test/Audit.lean`), and `231/231` ONNX Runtime FP16 differential tests (`tests/ort_diff_test.py` / `ort-diff`).
  - **34 end-to-end verified ONNX operators** (with static FP16, `INT64`, and quantized `UINT8`/`INT8`/`UINT4`/`INT4` initializers, opset threading, bundled `constants.bin`, and lifted `> 3` runtime inputs via `from:packed` stage packing): `Relu`, `Clip`, `Sigmoid`, `HardSigmoid`, `HardSwish`, `Gelu` (opset ≥ 20), `Reciprocal`, `Sqrt`, `Neg` (opset ≥ 6), `Sub`, `Add`, `Mul`, `Div` (dynamic & const-operand), `Conv` (native 1D `[1, C, W]` & 2D `[1, C, H, W]`, 1×1 / 3×3 / depthwise / stride-2 SOK + native quantized/palettized weights + bit-exact `Conv+Act` fusion), `GlobalAveragePool` (incl. wide-channel `C > 384` split), `ReduceMean` (opset `< 18` & `≥ 18`), `Softmax` (opset ≥ 13), `LayerNormalization` (opset ≥ 17), `RMSNormalization` (opset ≥ 23), `Flatten`, `Gemm` (static FP16/quantized/palettized matvec & 2D dynamic `M×K @ K×N` incl. multi-slice `M > 16`), `MaxPool`, `AveragePool` (incl. `ceil_mode`), `Reshape` (4D/3D/2D + row↔channel bridges), `Transpose` (incl. proved chunked `H > 128`), `Slice` (opset ≥ 10), multi-output `Split`, `Unsqueeze`, `Squeeze`, general `Concat` (with static-const operands), dynamic batched `MatMul` (2D/3D/4D + `GraphBitExactMatmul4D`-guarded `trA`/`trB` fusion), `DequantizeLinear` (`INT8`/`UINT8`/`INT4`/`UINT4`, per-tensor & per-channel `axis = 0`, optional ZP, subnormal `scalePexp`), static `Cast` (`UINT8`/`UINT4 → INT64`), and palettized `Gather` (`pal1`/`pal2`/`pal4`/`pal6`/`pal8`) — covering **all 9 native quantized/palettized ANE hardware weight formats**.
  - Verified `0 ULP` vs. `vane sim-hwx` on live H17 silicon across 6 pinned CI fixtures (`tests/models/`), 7 pretrained ImageNet-1K CNNs (MobileNetV2-1.0, ResNet-18, ResNet-50, MobileNetV3-Small/Large, GoogLeNet, SqueezeNet 1.1), `examples/courtyard` 2D dynamic `Gemm` (`[12, 96] @ [96, 4096]`), real pretrained single-input **DeiT-Tiny** (`deit_tiny_patch16_224`, `[1, 3, 224, 224] -> [1, 1000]`, 12 Transformer blocks, 7 stages / 1,015 H17 tasks, exported via `scripts/export_deit_tiny.py`) across **FP16 (`11.57 MiB` HWX, `3.53–3.64 ms`), `int8` (`6.34 MiB`, 1.83× smaller, `3.55–3.73 ms`), `int4` (`3.80 MiB`, 3.05× smaller, `3.55–3.57 ms`), `pal4` (`3.78 MiB`, 3.06× smaller, `3.54–3.55 ms`), and `pal8` (`6.99 MiB`, 1.65× smaller, `3.51–3.53 ms`)** plus standalone 0-ULP H17 probes for `uint8`, `uint4`, `pal1`, `pal2`, `pal6` (all 9 formats live-verified on M5 Air H17), **1-block quantized (`INT4` + `PAL4`) LLM decoder** (M9, Prefill `0.176 ms` & Decode `0.124 ms`), full 30-layer pretrained **`SmolLM2-135M-Instruct`** (M10, `scripts/export_llm_decoder.py` + zero-dependency pure-Go `cmd/vane-llm` & `internal/tokenizer`, 37 chains / 51 stages / 7,283 H17 tasks, `234.58 MiB` `int8` HWX, **`0/685,568 B` diffs [0 ULP]** across real-weight `decode/chunk_00`, `prefill/chunk_00`, `final_norm`, and `lm_head/chunk_00`, **`1,161.2 tok/s` 32-token prefill [`27.56 ms`]** and **`48.08–50.96 tok/s` greedy decode [`19.62–20.80 ms/tok`]** on live **MacBook Neo H17**), full 24-layer pretrained **`Qwen2.5-0.5B-Instruct`** (M11 full-`int8` aperture-streamed & **M12 100% resident mixed-precision**: `360.38 MiB` resident decode+norm+lm_head HWX, **`0/3,621,888 B` diffs [0 ULP]**, **0 `lm_head` swaps/tok**, **`23.59–26.59 tok/s` end-to-end greedy wall decode**, `864.5–879.4 tok/s` prefill, step-0 `cos = 0.986201`), full-FP16 pretrained **`openai/whisper-tiny`** (`13 chains / 17 stages / 1,677 H17 tasks`, `72.17 MiB` HWX, `0/12,614,656 B` diffs [0 ULP], `111.8 ms` 30s encoder, `53.2 tok/s` decode, **`26.5–32.7×` realtime**, `cos = 0.999931–0.999964`) and **`openai/whisper-base`** (`16 chains / 22 stages / 2,476 H17 tasks`, `138.85 MiB` HWX, `0/22,622,208 B` diffs [0 ULP], `237.6 ms` 30s encoder, `27.8 tok/s` decode, **`14.9–20.5×` realtime**, `cos = 0.999997–0.999999`, 100% verbatim transcription vs. FP32) via zero-dependency pure-Go `cmd/vane-whisper` on live **MacBook Neo H17** with 0 ANE kernel warnings, and M4 Air (H16) verification for `relu_fp16` and `dncnn20_fp16`. See [VerifyRoadmap.md](VerifyRoadmap.md) for the full v3 Milestone 0–13 breakdown.
  - Spatial H-strip and W-strip splitting (incl. `StripMode.auto` 2 MiB rolling L2 strips), SOK channel splitting (`Cout > 512` and stride-2 3×3), `--partition` DAG chaining (with bundled `constants.bin`, `input_packed`, and Linux `accel/ane` `ane_hx_dma_tile` broadcast-DMA compliance), `--spatial-tile` 2D windowed tiling, and multi-output packed surfaces; buffer donation is formally verified (`runProgramConcurrentDonated`) and its donation-synchronized HWX binaries ran byte-identically on distinct Linux ABI v3 surfaces (Linux ABI v3 does not yet expose physical input/output BO aliasing).
- **Shipped in verified `CoreIR ↔ HWX` backend (verified byte-identically on M4 Air H16 & M5 Air H17; queued for future E2E `compile-onnx` milestones):**
  - Remaining standalone/fused NE activation LUTs (`silu`, `tanh`, `erf`, `exp`, `log2`, `rsqrt`, …) and NE phase-conv (`hx, vy ∈ {1, 2}`) + edge-replicate padding.
- **Upcoming:**
  - ANE ASR expansion: **M14 Moonshine** (variable-length RoPE ASR), **M15 Whisper-Large-v3-Turbo** (`int8`/`int4` quantized 128-mel 809M ASR), and **M16 Parakeet-TDT** (FastConformer + TDT ASR).
  - Milestone 7.5: raw tokens-first `timm` ViT/DeiT ONNX export layout-lifting (without channels-first export rewriting).
  - Camera-denoise end-to-end compilation and on-device benchmarking (1080p / 720p / VGA on the default kernel command line).
  - Extended SoC coverage (newer generations as Linux `accel/ane` driver support lands).
