<div align="center">
  <img src="docs/assets/logo.png" alt="vane compiler" width="180" />

  <h1>vane</h1>

  <p>
    <strong>No silent miscompiles. No wedged silicon. No ceiling on hardware utilization.</strong><br />
    A formally verified Lean 4 compiler and zero-dependency Linux runner for Apple Neural Engine (M4 / M5).
  </p>

  <p>
    <a href="#why-vane">Why Vane</a> ·
    <a href="#architecture--verification">Architecture</a> ·
    <a href="#quick-start">Quick Start</a> ·
    <a href="#how-to-tell-this-is-real">How to Verify</a> ·
    <a href="#supported-operators--models">Operators &amp; Models</a> ·
    <a href="#cli-reference">CLI</a> ·
    <a href="VerifyRoadmap.md">v3 Roadmap</a> ·
    <a href="ROADMAP.md">Roadmap</a>
  </p>
</div>

## Why Vane

In the age of AI slop, it is easy to ship a compiler that *looks* fast on one demo and quietly rots the moment you change a shape — silent numerical drift, wedged DMA queues, or unverified fallback paths hiding behind a flag.

**`vane` proves you don't have to pick between speed, reliability, and cutting-edge hardware:**

- **No bad results** — every op, bit-exact fusion, tiling, and schedule passes a single unbroken Lean 4 end-to-end proof (`compileOnnxBytes_e2e_sound`, zero `sorry`, standard axioms only) from raw static-shape FP16 &amp; quantized/palettized `.onnx` bytes to sealed `.hwx` bundles, tied byte-for-byte (`0 ULP`) to real M4 (`h16`) &amp; M5 (`h17`) silicon. If it cannot be proved, it fails closed at compile time.
- **No hangs** — `Vane.Verify` plus a frozen 5-module static safety verifier TCB (`Binary`, `TaskStream`, `Hwx`, `Register`, `Reach`) checks every bitfield, tile geometry, 2 MiB L2 SRAM footprint, DMA extent, and S1–S5 multi-task hazard before a single task ever touches `accel/ane`.
- **No ceiling on hardware utilization** — direct bare-metal HWX emission with bit-exact L1 `Conv+Act` fusion, rolling 2 MiB L2 strips, 2D spatial tiling, SOK channel splits (including stride-2 3×3), and a minimal zero-dependency Go Linux ABI v3 runner. No opaque runtime tax, no unverified fallback paths.

## Architecture &amp; Verification

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/assets/pipeline-dark.svg" />
  <source media="(prefers-color-scheme: light)" srcset="docs/assets/pipeline-light.svg" />
  <img alt="01 — Vane closed verified pipeline: untrusted search, trusted seal" src="docs/assets/pipeline-light.svg" width="100%" />
</picture>

<br />
<br />

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/assets/gates-dark.svg" />
  <source media="(prefers-color-scheme: light)" srcset="docs/assets/gates-light.svg" />
  <img alt="02 — Hardened Against AI Slop — Review Intent, Merge Without Fear" src="docs/assets/gates-light.svg" width="100%" />
</picture>

## Quick Start

### Build &amp; Verify (Nix)

```bash
nix flake check                            # Lean tests, proof/axiom audit, leanchecker, TCB/pins/evidence/cli-gate, lake-shake, Go lint & tests, ORT diff
nix build .#vane .#vane-runner-arm64       # Lean compiler + static Linux arm64 device runner
```

### Compile, Simulate &amp; Validate

```bash
# Compile a self-contained static-shape FP16 ONNX model directly in Lean 4
vane compile-onnx --target h17 --model tests/models/dncnn20_fp16.onnx --out-dir out/

# Simulate bit-exactly against Vane/Spec/Machine.lean
vane sim-hwx --hwx out/program.hwx --input input0.bin --out sim_out.bin

# Re-verify HWX container, LOAD sections, and whole-program S1–S5 safety
vane validate --hwx out/program.hwx --check-tasks
```

### Run on Linux `accel/ane`

```bash
vane-runner probe --json
vane-runner run-chain --chain out/chain.json --input input0.bin --output-out actual.bin --runs 4
```

## How to Tell This Is Real

You don't need to trust the compiler, the optimizer, or this README. Every guarantee is auditable in a handful of small, pinned files — or replayed from scratch with `nix flake check`:

| Skeptical Question | Where to Look |
| --- | --- |
| **Are the theorem statements real, not tautologies?** | Read the frozen top-level end-to-end contract in [`Vane/Spec/FrozenE2E.lean`](Vane/Spec/FrozenE2E.lean) (`S_compileOnnxBytes_e2e_sound`), whole-graph FP16 ONNX semantics in [`Vane/Spec/OnnxGraphSem.lean`](Vane/Spec/OnnxGraphSem.lean) (`evalOnnxBytes`), and the unbroken proof in [`Vane/Proofs/E2E.lean`](Vane/Proofs/E2E.lean) (`compileOnnxBytes_e2e_sound`), layered over [`Vane/Spec/FrozenUnifiedChain.lean`](Vane/Spec/FrozenUnifiedChain.lean). |
| **Could a PR silently weaken a spec or theorem?** | 64 spec, TCB, CLI, governance, Go runner, ORT-diff, and ONNX fixture files are SHA-256 pinned in [`spec-pins.sha256`](spec-pins.sha256), and [`Test/Audit.lean`](Test/Audit.lean) pins the single transitive closure SHA-256 digest of `Vane.Proofs.E2E.compileOnnxBytes_e2e_sound` (stopping only at `compileOnnxBytes`). [`tests/ort_diff_test.py`](tests/ort_diff_test.py) (`ort-diff`) differentially tests `evalOnnxBytes` / `sim-hwx` against ONNX Runtime. |
| **Are there hidden `sorry`s, axioms, or `native_decide`?** | [`Test/Audit.lean`](Test/Audit.lean) (`vane-audit`) checks every `Vane.*` + `Main` `.olean` constant against standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), rejects `axiom`, `opaque`/`partial`, `unsafe`, `@[implemented_by]`, `@[extern]`, `@[csimp]`, syntax/macro/elab/`bv_decide`, and unauthorized `import all` / `Lean.Loop.forIn`, while [`flake.nix`](flake.nix) replays every declaration through the independent Lean kernel (`leanchecker Vane Vane.Proofs Main`). |
| **Could the CLI bypass verification when writing `.hwx`?** | [`Vane/Cli/Emit.lean`](Vane/Cli/Emit.lean) is the sole compiler disk writer and exports only `writeVerifiedUnifiedChain`, accepting sealed `VerifiedUnifiedChain` tokens (`private mk`, carrying proof `stageHwxEq` that `unifiedChainKindSlotHwx? kind i = some stageHwx[i].hwx`); [`Test/Audit.lean`](Test/Audit.lean) pins its exact public API and rejects any other disk write or subprocess spawn in `Vane.*` + `Main` (except `sim-hwx`'s raw output write in [`Vane/Cli/Inspect.lean`](Vane/Cli/Inspect.lean)). |
| **How big is the static safety TCB?** | Inspect [`Vane/Verify.lean`](Vane/Verify.lean) — [`Test/Audit.lean`](Test/Audit.lean) (`vane-audit --tcb-and-pins`) pins its real `.olean` transitive import closure to `Init.*` plus `Vane.Verify` and the frozen 5-module verifier TCB (`Binary`, `TaskStream`, `Hwx`, `Register`, `Reach`), and `sha256sum -c spec-pins.sha256` cross-checks all 64 pins. |
| **Does `Machine.lean` actually match real M4/M5 silicon?** | Check [`Vane/Spec/Machine.lean`](Vane/Spec/Machine.lean) + [`Vane/Spec/ConcurrentMachine.lean`](Vane/Spec/ConcurrentMachine.lean) against [`Vane/Spec/EVIDENCE.md`](Vane/Spec/EVIDENCE.md) (byte-identical `sim-hwx` vs. Linux `accel/ane` runs on M4 `h16` &amp; M5 `h17`, pinned to `Machine.lean`'s SHA-256), or run `vane sim-hwx` + `vane-runner run-chain` on your own hardware. |

<details>
<summary><strong>Semantic boundaries &amp; bit-exact fusion</strong></summary>

- **Single unbroken E2E pipeline:** `vane compile-onnx` compiles self-contained static-shape FP16 &amp; quantized/palettized `.onnx` bytes via `compileOnnxBytes`, running only passes composed into `compileOnnxBytes_e2e_sound`: `layoutLiftCore` → `fuseConvActBitExactCore` → `dce` → `viewSimplify` → `fuseMatmulTransposeBitExactLoop` → `lowerCoreToAne` → `VerifiedUnifiedChain`.
- **Explicit FP16 / ANE `neNorm` domain:** `compileOnnxBytes_e2e_sound` makes `InputsNonNaN` and `InputsNeNorm` (no `NaN` / no `-0.0`) explicit conditional preconditions keyed on `requires_non_nan_inputs` and `requires_ne_norm_inputs` in `chain.json`. `vane-runner` enforces those flags on runtime inputs and requires `verification == "semantic"`.
- **Bit-exact fusion &amp; selective layout lifting:** `layoutLiftCore` selectively lifts static-weight 3D `MatMul([1, S, D], const [D, F])` into channels-first `1×1 Conv` over `[1, D, 1, S]` while tracking channels-first twins across commuting elementwise/view ops so intermediate transposes cancel automatically via `dce`; `fuseConvActBitExactCore` fuses `Conv + Act` only when `isBitExactConvAct` holds (`Conv + Relu`/`Clip`/`Sigmoid`/`Tanh`/`HardSigmoid(alpha ≥ 0.2, 0.5)`), and `fuseMatmulTransposeBitExactLoop` fuses 4D `MatMul + Transpose([0,1,3,2])` into `trA`/`trB` only when `GraphBitExactMatmul4D` holds, preserving `0 ULP` equivalence end-to-end; non-bit-exact pairs (such as `Conv + HardSigmoid(1/6, 0.5)` inside `HardSwish`) stay unfused at `0 ULP`.
- **Offline preprocessing boundary:** Lossy or host-`Float64` preprocessing (`FP32 → FP16` weight casting, `BatchNorm` folding into `Conv`, post-training quantization/palettization) lives outside `vane` before the verified ONNX boundary, and [`tests/ort_diff_test.py`](tests/ort_diff_test.py) (`ort-diff`, `393/393` tests) validates `evalOnnxBytes` and `sim-hwx` against ONNX Runtime.

</details>

## Supported Operators &amp; Models

### End-to-End Verified `compile-onnx` Operators (56 ONNX Ops, 9 Native Quant/Pal Formats)

All 56 operators below are specified in [`Vane/Spec/OnnxGraphSem.lean`](Vane/Spec/OnnxGraphSem.lean), lowered in [`Vane/Frontend/Lower.lean`](Vane/Frontend/Lower.lean), differentially tested against ONNX Runtime in [`tests/ort_diff_test.py`](tests/ort_diff_test.py) (`393/393` PASS), and proved unbroken in `Vane.Proofs.E2E.compileOnnxBytes_e2e_sound` (`4,695/4,797` axiom-clean theorems, `1,174/1,174` Lean tests, `103` silicon evidence rows, `64/64` pins):

| Category | End-to-End Verified in `vane compile-onnx` |
| --- | --- |
| **Activations &amp; Unary LUT** | `Relu`, `Clip` (ReLU6 `[0, 6]` &amp; general finite FP16 bounds), `Sigmoid` (4D/3D/2D), `Tanh` (opset ≥ 6, 4D/3D/2D, incl. `Conv+Tanh`), `HardSigmoid` (`alpha > 0`, `beta = 0.5`), `HardSwish`, `Gelu` (opset ≥ 20), `Erf` (opset ≥ 9, 4D/3D/2D, incl. `Erf`-GELU), `LeakyRelu` (opset ≥ 6, 4D/3D/2D), `Elu` (opset ≥ 6, finite `alpha > 0`, 4D/3D/2D), `Swish` (opset ≥ 24, `alpha = 1.0`, 4D/3D/2D), `Abs` (opset ≥ 6, 4D/3D/2D), `Exp` (opset ≥ 6, 4D/3D/2D), `Sin`, `Cos` (opset ≥ 7, 4D/3D/2D, exact quadrant-reduced `LutSpec.sinHalfPi`, incl. `Snake1d`), `PRelu` (opset ≥ 9, unidirectional NumPy broadcast, 4D/3D/2D), `Pow` (exponents `2, 1, 0.5, -0.5, -1, 3`), `Reciprocal`, `Sqrt`, `Neg` (opset ≥ 6) |
| **Elementwise (PE)** | `Sub`, `Add`, `Mul`, `Div` (same-shape, NumPy right-aligned broadcasting, and static FP16 constant operands via scalar PE fast path or bundled `constants.bin`) |
| **Convolutions &amp; Matrix** | `Conv` (native 1D `[1, C, W]` with `1 ≤ K ≤ 16`, arbitrary stride `S ≥ 1` incl. `k=7,s=3` / `k=3,s=2`, and dilated `dilations = [d]` `d ≥ 1` incl. blocked-32 fast path &amp; `9 ≤ K ≤ 16`; 2D `[1, C, H, W]`, 1×1 / 3×3 / general `k` dense &amp; depthwise, power-of-two patchify `4×4 s=4` / `8×8 s=8` / `16×16 s=16`, optional bias, `NOTSET`/`VALID`/`SAME_UPPER`/`SAME_LOWER` padding, stride 1/2 incl. stride-2 SOK channel splits, native quantized/palettized weights, plus bit-exact `Conv+Act` fusion), `ConvTranspose` (2D &amp; 1D polyphase `CoreOp.phaseConv` with automatic SOK splitting, `s=1`/`s=2` dense &amp; depthwise, asymmetric pads/`output_padding`/`output_shape`/`SAME_UPPER`/`SAME_LOWER`, 1D H-transposed `9 ≤ kF ≤ 16`, scalable dense `s > 2` incl. blocked-32 `emitFlattenHWScalable`, chunked `trBackNd`, &amp; `s=32` direct-reshape), `Gemm` (static FP16/quantized/palettized matvec `transB=1` with optional bias &amp; 2D dynamic `M×K @ K×N` with `transB=0`, exact finite non-zero FP16 `alpha`, incl. multi-slice `M > 16`), dynamic batched `MatMul` (2D/3D/4D with activation and/or FP16 initializer operands, selective 0-ULP channels-first lifting to `1×1 Conv`, &amp; `GraphBitExactMatmul4D`-guarded `trA`/`trB` fusion) |
| **Quantized &amp; Palettized Weights** | `DequantizeLinear` (`INT8`, `UINT8`, `INT4`, `UINT4`; opset ≥ 19 / ≥ 21 for 4-bit; per-tensor &amp; per-channel `axis = 0`, optional ZP, subnormal `scalePexp`), static `Cast` (`UINT8`/`UINT4 → INT64`), and palettized `Gather` (`pal1`, `pal2`, `pal4`, `pal6`, `pal8` 1D finite FP16 codebooks; direct `INT64` or `Cast` indices) — all **9 native ANE hardware weight formats** lowering directly into quantized NE `Conv` / static `Gemm` with SOK splits and bit-exact `Conv+Act` fusion |
| **Reductions &amp; Normalization** | `GlobalAveragePool` (incl. wide-channel `C > 384` split), `ReduceMean` (opset `< 18` attr &amp; `≥ 18` input axes), `Softmax` (opset ≥ 13), `LayerNormalization` (opset ≥ 17), `GroupNormalization` (opset ≥ 21, 3D/4D, `G=1` &amp; `G>1`), `InstanceNormalization` (opset ≥ 6, 4D/3D with affine `scale`/`B`), `RMSNormalization` (opset ≥ 23), `BatchNormalization` (opset ≥ 9, 4D/3D inference mode, exact zero-`Float` fused scale) |
| **Pooling, Resampling &amp; Views** | `MaxPool`, `AveragePool` (incl. `ceil_mode ∈ {0, 1}` &amp; `count_include_pad`), `Resize` (opset ≥ 11, 4D/3D `"nearest"` exact bit-preserving view replication at `0 ULP` across all finite FP16 magnitudes incl. `|x| > 32768` &amp; subnormals for power-of-two scales/`sizes`, and `"linear"` `2×` edge-padded dyadic Q15.16 phase-conv across `half_pixel`/`pytorch_half_pixel`/`asymmetric`, spec-ignored `cubic_coeff_a`/`extrapolation_value` &amp; empty `[0]` `roi`), `Flatten` (`[1, C, 1, 1] → [1, C]`), `Reshape` (opset ≥ 5, 4D/3D/2D + non-32-aligned W flatten + row↔channel bridges), `Transpose` (incl. proved chunked 3D/4D `> 128` + 5D QKV view-chain collapsing), `Slice` (opset ≥ 10), `Split` (multi-output, equal &amp; explicit `split` sizes, rank-5 view collapsing), `Unsqueeze`, `Squeeze`, `Concat` (general normalized axis + 3D `H=1` + static-const operands), `Expand` (runtime FP16 broadcast &amp; static `INT64`), activation `Gather` (scalar CLS &amp; 1D indices, disjoint from palettized `Gather`), `Pad` (opset ≥ 11, `"constant"` &amp; `"reflect"` modes at `0 ULP` across all finite normal &amp; subnormal FP16 values, 4D/3D, zero-task all-zero alias &amp; DMA-aligned W/H/C) |
| **Compile-Time Shape &amp; Const Graph** | `Constant` (FP16, `INT64`, `FLOAT32`), `Shape` (incl. opset ≥ 15 `start`/`end`), `Identity` (runtime, const, `INT64`, `FLOAT32`, 5D views), extended `Cast` (`FLOAT32 → FP16`, `FP16 → FP16`, `INT64 → INT64`), `ConstantOfShape` (explicit &amp; default `FLOAT32 0.0f`), static `INT64` shape-graph ops (`Gather`, `Slice`, `Unsqueeze`, `Squeeze`, `Reshape`, `Concat`, `Add`, `Sub`, `Mul`, `Div`, `Expand`), and zero-`Float` compile-time FP16 constant folding |
| **Large-Graph Scaling** | `--placement auto\|l2\|dram`, `--strip-height off\|auto\|N` (2 MiB rolling L2 H-strips), `--allow-w-strip` (W-strips), `--partition off\|auto\|N` (DAG chaining with bundled `constants.bin`, lifted `> 3` runtime inputs via `input_packed` packing, multi-output packing, and `ane_hx_dma_tile` broadcast-DMA compliance), `--spatial-tile off\|GyxGx` (2D windowed tiling), and automatic SOK channel splits |

### Verified End-to-End ONNX Models &amp; Examples

- **Pretrained Neural TTS Showcase (`Kokoro-82M-v1.0`, Apache-2.0, M19, [`scripts/export_kokoro.py`](scripts/export_kokoro.py)):**
  - Full ANE-eligible backbone of **`onnx-community/Kokoro-82M-v1.0-ONNX`** (`rev 1939ad2a8e41`, `69.78M` pretrained FP16 parameters / >99% of MACs exported to **57 modular opset-20 FP16 chains**, `133.72 MiB` ONNX at `T_tok=64, T_aln=96` = `1.20s` / `28,800` samples at 24 kHz: 7 front-end/acoustic chains [`albert_bert`, `text_encoder_cnn`, `F0`/`N` `AdaINResBlk1d`, `decoder_core`] + 50 ISTFTNet vocoder chains covering 100% of Kokoro's `19.67M`-param generator with 48× `Snake1d` `Sin`, 16× dilated 1D `Conv` `k=3,7,11; d=3,5`, `Pad(reflect, [1,0])`, and scalable `ConvTranspose1D` `s=10, s=6`) compiled via `vane compile-onnx --target h17 --partition auto` in `48.93s` wall (24 workers) to **274 stages / 25,206 H17 tasks** (`267.45 MiB` HWX + `10.75 MiB` `constants.bin`, 274/274 `vane validate --check-tasks` PASS; plus 7/7 representative chains across 24 stages compile+validate PASS on `--target h16`).
  - Verified live on **MacBook Neo (`h17`, ABI v3)** across all **57/57 chains / 73/73 outputs (`0/65,287,040 B` / `62.26 MiB` surface byte diffs, `0/32,489,558` active FP16 element diffs, literal `0 ULP` vs. `vane sim-hwx`, `57/57` `vane-runner --max-ulp 0` PASS, `copy == --in-place` 0 byte diffs, `2,280/2,280` repeatable runs, 0 ANE kernel warnings in `dmesg`)**: front-end `12.48 ms` med (`96.1×` RT), acoustic `25.08 ms` med (`47.8×` RT), ISTFTNet Stage 0 (`W=960`) `280.10 ms` med (`4.28×` RT), full 50-chain ISTFTNet vocoder `1,409.09 ms` med (`0.85×` RT) / `1,180.43 ms` min (`1.02×` RT) (`53.08 MiB` HWX), full 57-chain pipeline `1,446.66 ms` med (`0.83×` RT) / `1,207.40 ms` min (`0.99×` RT); live chained H17 24 kHz audio waveform (`"Hi there."`, `af_heart`, 20-pt Hann iSTFT) matches original Kokoro-82M FP32 ONNX to **`cos = 0.999865`, `SNR = 35.43 dB`** (50-chain vocoder) and **`cos = 0.999821`, `SNR = 34.21 dB`** (full 55-chain acoustic + vocoder). All 57 chains are also byte-identical vs. `vane sim-hwx` on **M5 Max (`T6050 / J714c`)**, with `171.78 ms` for the 50 vocoder chains (sum of chain medians, `--in-place`, `#213`).

- **Pretrained Dense-Prediction Vision &amp; Face Tracking Showcases (M18, [`scripts/export_selfie_segmentation.py`](scripts/export_selfie_segmentation.py) &amp; [`scripts/export_face_landmarker.py`](scripts/export_face_landmarker.py)):**
  - **MediaPipe Selfie Segmentation 256×256 UNet (`onnx-community/mediapipe_selfie_segmentation`, Apache-2.0):** `[1, 3, 256, 256] → [1, 1, 256, 256]` real-time portrait segmentation UNet (`249,968 B` opset-20 FP16 ONNX, 145 nodes, exercising **3× bilinear `2×` `Resize`** [`half_pixel`, `cubic_coeff_a=-0.75`] + **1× `ConvTranspose` `2×2 s=2`** + 3× skip `Concat` + `HardSwish`/`Sigmoid`) compiled directly with ZERO graph rewrites in `0.38s` to **1 stage / 115 H17 tasks** (`319.8 KiB` HWX, `0 B` scratch / 100% L2 resident, 1/1 `vane validate --check-tasks` PASS; H16 also 1 stage / 115 tasks PASS) and verified live on **MacBook Neo (`h17`, ABI v3)** at **0 / 131,072 byte diffs (`0 / 65,536` ULP)** vs. `vane sim-hwx` (120/120 repeatable runs, `copy == --in-place`, 0 ANE kernel warnings): `portrait.jpg` **`IoU = 0.999854` / `Dice = 0.999927` / `cos = 0.999999`** vs. FP32 (peak **`0.4846 ms` / `2,064 FPS`**, mean `1.40 ms` `--in-place`), `business_person.png` **`IoU = 0.999972` / `Dice = 0.999986` / `cos = 1.000000`** vs. FP32 (peak **`0.4954 ms` / `2,019 FPS`**, median **`0.699 ms` / `1,431 FPS`** `--in-place`).
  - **MediaPipe 478-Point 3D Face Landmarker (`t9749/mediapipe-face-landmarker-onnx`, Apache-2.0):** `[1, 256, 256, 3] → [1, 1, 1, 1434], [1, 1, 1, 1], [1, 1]` 478-landmark 3D face tracker (`2.41 MiB` opset-20 FP16 ONNX, 223 nodes, exercising **69× `PRelu`** + 106× `Conv` + 34× `Add` + 6× `MaxPool` + 3× `Pad` + 3× `Reshape`) compiled directly with ZERO graph rewrites in `7.22s` to **9 stages / 501 H17 tasks** (`2.85 MiB` HWX + `565,568 B` `constants.bin`, 9/9 `vane validate --check-tasks` PASS; H16 also 9 stages / 495 tasks PASS) and verified live on **MacBook Neo (`h17`, ABI v3)** at **0 / 3,008 surface byte diffs (`0 / 1,436` active FP16 ULP across all 3 outputs)** vs. `vane sim-hwx` (120/120 repeatable runs, `copy == --in-place`, 0 ANE kernel warnings): **`cos = 1.000000`** vs. both ORT FP16 &amp; FP32, **`mean_2d = 0.037–0.059 px` (`NME_IOD = 0.049–0.054%`)** vs. FP32 across both portraits, **`5.07–5.31 ms` median (`188–197 FPS`) / `2.29–2.35 ms` peak (`425–436 FPS`)** `--in-place`.

- **Pretrained Multilingual FastConformer-TDT ASR (`Parakeet-TDT-0.6B-v3` 618M Full-FP16 100% Resident, M16, [`scripts/export_parakeet.py`](scripts/export_parakeet.py)):**
  - Full-FP16 **`nvidia/parakeet-tdt-0.6b-v3`** (`618M`, 24-layer FastConformer + 2-layer LSTM TDT transducer, `D=1024, F=4096, H=8, d_h=128, k_conv=9, predH=640×2, jointH=640, V=8,192+1+5=8,198`, `durations=[0..4]`, `t_mel=1280` / `T_enc=160` [`12.8s`], `ln_prescale=2^-8`, direct unblocked flat `H=51,200` H-axis `rel_shift`, exported &amp; compiled in `79.9s` [`37.2s` parallel compile] into **27 chains / 27 stages / 5,139 H17 tasks**, `1,140.11 MiB` HWX incl. `23.43 MiB` 2-stage TDT decoder, `1,187.08 MiB` bundle, 27/27 `verification=semantic` and `vane validate --check-tasks` PASS).
  - Executed **100% resident** (`phase_swap_ms = 0.00 ms`, all 27 chains simultaneously loaded, zero language prompt, zero Python on device) live on **MacBook Neo (`h17`, ABI v3)** with a zero-dependency pure-Go runtime (migrated to downstream apps built on `pkg/ane` + `pkg/fp16`; NeMo 128-Mel Slaney frontend `max_abs = 0.000e+00` vs. Python/NumPy): **5/5 real-weight full-`T=160` chains (`9/9` outputs, `0/1,589,632 B` / `1.52 MiB` diffs, literal `0 ULP`, `25/25` + `40/40` stress = `65/65` deterministic runs)** byte-identical vs. `vane sim-hwx` across `enc_stem`, `encoder/chunk_00` (`210` tasks, 20/20 stress 0-ULP), `encoder/chunk_23` (`212` tasks, 20/20 stress 0-ULP), `pred_step` (5-in/5-out LSTM), and `joint_step`; live auto-detected multilingual transcription at **`268.3–318.4 tok/s` (`17.25–21.21×` realtime / `20.73–25.74×` 12.8s bucket)** with **`205/205` (100%) exact token match vs. FP32** across English (`jfk.wav` **38/38 exact**, `21.21×`; `beckett.wav` **26/26 exact**, `20.04×`), French (`mls_french.wav` **61/61 exact**, `17.80×`), German (`mls_german.wav` **40/40 exact**, `17.25×` / pass 1 `21.22×`), and Spanish (`mls_spanish.wav` **40/40 exact**, `20.02×`), and **0 ANE kernel warnings/errors** in `dmesg`.

- **Pretrained Multilingual Speech-to-Text ASR (`Whisper-Large-v3-Turbo` 809M Full-FP16, M15, [`scripts/export_whisper.py`](scripts/export_whisper.py)):**
  - Full-FP16 **`openai/whisper-large-v3-turbo`** (`809M`, `D=1280, H=20, encL=32, decL=4, F=5120, mel=128×3000, V=51,866`, `ln_prescale=0.0625`, `decoder_ln_prescale=1.0`, compiled in `317.9s` into **41 chains / 169 stages / 10,859 H17 tasks**, `1,553.25 MiB` HWX incl. `302.47 MiB` 7-stage decoder phase, `1,702.05 MiB` bundle, 41/41 `verification=semantic` and `vane validate --check-tasks` PASS).
  - Executed live on **MacBook Neo (`h17`, ABI v3)** with a zero-dependency pure-Go runtime (migrated to downstream apps built on `pkg/ane` + `pkg/fp16`; 128-mel Slaney log-Mel, automatic `ENOSPC` `stream_encode=true` across 32 × 5-stage encoder chunks + **100% resident 7-stage 4-layer decoder with 0 per-token swaps**, zero Python on device): **8/8 real-weight chains (`17/17` outputs, `0/40,617,792 B` / `38.74 MiB` diffs, literal `0 ULP`, `40/40` deterministic runs)** byte-identical vs. `vane sim-hwx` across `encoder_stem` (`S=1500`), `encoder/chunk_00/stage_0` (`S=1500`), `enc_block0_s64` &amp; `enc_block31_ln_s64`, `cross_kv` (`S=1500`, 8 outputs = `29.34 MiB`), `decoder/chunk_00` (`ctx=448`), `final_norm`, and `lm_head/chunk_00` (`25,933×1,280`); live multilingual transcription at **`9.57–9.91 tok/s` (`1.73–2.08×` realtime 30s)** with exact token-for-token parity vs. FP32 on English (`jfk.wav` **26/26 exact**, `cos=0.999900`; `beckett.wav` **18/18 exact**, `cos=0.999777`), French (`french.wav` transcribe 17/17 prefix exact, `cos=0.998164`; translate **14/14 exact**, `cos=0.996319`; `french_quote.wav` **17/17 exact**, `cos=0.999741`), and Japanese (`japanese.wav` **41/41 exact**, `cos=0.997772`), and **0 ANE kernel warnings/errors** in `dmesg`.

- **Pretrained Speech-to-Text ASR (`Moonshine-Tiny` &amp; `Moonshine-Base` Full-FP16 100% Resident, M14, [`scripts/export_moonshine.py`](scripts/export_moonshine.py)):**
  - Full-FP16 **`UsefulSensors/moonshine-tiny`** (`13 chains / 13 stages / 1,761 H17 tasks`, `53.09 MiB` HWX, `74.14 MiB` bundle, compiled in `5.4s`) and **`UsefulSensors/moonshine-base`** (`16 chains / 16 stages / 2,365 H17 tasks`, `119.40 MiB` HWX, `149.16 MiB` bundle, compiled in `9.1s`), 100% `verification=semantic` and `vane validate --check-tasks` PASS using framed raw-audio 1D `Conv` (`k=1,7,3`, `s=1,3,2`), `Tanh`, `GroupNormalization(G=1)`, partial half-split RoPE, SwiGLU decoder MLPs, and weight-only `LayerNormalization`.
  - Executed **100% resident** (`phase_swap_ms = 0.00 ms`) live on **MacBook Neo (`h17`, ABI v3)** with a zero-dependency pure-Go runtime (migrated to downstream apps built on `pkg/ane` + `pkg/fp16`) + pure-Go SentencePiece BPE (`internal/tokenizer`, exact match vs. HF Rust `tokenizers`, zero Python on device): **12/12 real-weight chains (`46/46` outputs, `0/15,620,096 B` diffs, literal `0 ULP`, `60/60` deterministic runs)** byte-identical vs. `vane sim-hwx` across all 6 topologies (`encoder_stem`, `encoder/chunk_00`, `cross_kv`, `decoder/chunk_00`, `final_norm`, `lm_head/chunk_00`) for both models; **`Moonshine-Tiny`**: `beckett.wav` (`9.963s`) → `275.5 ms` (**`36.2×` realtime**, `RTF 0.0277`, `78.9 tok/s`), `jfk.wav` (`10.0s`) → `367.7 ms` (**`27.2×` realtime**, `75.1 tok/s`, 22/22 prefix tokens exact vs. FP32), `beckett_4s.wav` (`4.0s`, `valid_enc=165/415`) → `8/8` tokens exact vs. unpadded FP32; **`Moonshine-Base`**: `beckett.wav` (`9.963s`) → `589.0 ms` (**`16.9×` realtime**, `RTF 0.0591`, `35.2 tok/s`, **14/14 tokens exact** vs. FP32), `jfk.wav` (`10.0s`) → `874.3 ms` (**`11.4×` realtime**, `33.7 tok/s`, **21/21 tokens exact** vs. FP32), `beckett_4s.wav` (`4.0s`) → **8/8 tokens exact** vs. unpadded FP32, and **0 ANE kernel warnings/errors** in `dmesg`.

- **Pretrained Speech-to-Text ASR (`Whisper-Tiny` &amp; `Whisper-Base` Full-FP16, M13, [`scripts/export_whisper.py`](scripts/export_whisper.py)):**
  - Full-FP16 **`openai/whisper-tiny`** (`13 chains / 17 stages / 1,677 H17 tasks`, `72.17 MiB` HWX, `115.38 MiB` bundle, compiled in `5.6s`) and **`openai/whisper-base`** (`16 chains / 22 stages / 2,476 H17 tasks`, `138.85 MiB` HWX, `196.35 MiB` bundle, compiled in `9.8s`), 100% `verification=semantic` and `vane validate --check-tasks` PASS using native 1D `Conv`, multi-output `Split`, `Unsqueeze`, and `Squeeze`.
  - Executed live on **MacBook Neo (`h17`, ABI v3)** with a zero-dependency pure-Go runtime (migrated to downstream apps built on `pkg/ane` + `pkg/fp16`; WAV → pure-Go 400-pt FFT Slaney log-Mel `max_abs = 1.192e-7` vs. official OpenAI `mel_filters.npz` → persistent `ane.PreparedChain` with automatic `ENOSPC`-aware phase-swapped encode/decode + streaming-encode fallback → BPE streaming transcription, zero Python on device): **10/10 real-weight chains (`36/36` outputs, `0/35,236,864 B` diffs, literal `0 ULP`)** byte-identical vs. `vane sim-hwx` across `encoder_stem`, `encoder/chunk_00` (`S=1500` attention), `cross_kv`, `decoder/chunk_00`, and `lm_head/chunk_00` for both models; **`Whisper-Tiny`**: `encoder = 111.8 ms` (full 30s audio), `decode = 53.2 tok/s` (`18.8 ms/tok`), total `1.13s` (`jfk.wav` = **`26.5×` realtime** 30s) / `0.92s` (`libri_test.wav` = **`32.7×` realtime** 30s), step-0 `51,865`-vocab logits `cos = 0.999931–0.999964` vs. FP32; **`Whisper-Base`**: `encoder = 237.6 ms` (full 30s audio), `decode = 27.8 tok/s` (`35.9 ms/tok`), total `2.01s` (`jfk.wav` = **`14.9×` realtime** 30s, 25/25 tokens verbatim vs. FP32) / `1.46s` (`libri_test.wav` = **`20.5×` realtime** 30s, 8/8 tokens verbatim vs. FP32), step-0 logits `cos = 0.999997–0.999999` vs. FP32, and **0 ANE kernel warnings/errors** in `dmesg`.

- **Pretrained Autoregressive LLMs (`Qwen3-0.6B/1.7B`, `Qwen2.5-0.5B-Instruct` M11–M12 &amp; `SmolLM2-135M-Instruct` M10, [`scripts/export_llm_decoder.py`](scripts/export_llm_decoder.py) + [`cmd/vane-llm/`](cmd/vane-llm/)):**
  - **`Qwen3-0.6B` &amp; `Qwen3-1.7B` (PR #201):** Dense `qwen3` exporter (`q_norm`/`k_norm` per-head RMSNorm, exact power-of-two `--qk-norm-prescale` and `--ffn-down-prescale` avoiding NE quantized-MAC `|x| >= 4096` saturation, `--mask-value -10000`) and `cmd/vane-llm` Qwen3 chat template with `--think` control, verified on J713 M4 Air (`h16`, `int8`, `ctx=512`, `W=32` prefill) at `cos >= 0.998` vs. HF FP32 (`7.21–8.81 tok/s` on 0.6B, `5.34–6.04 tok/s` on 1.7B), and on **Mac Studio M5 Max (`T6050 / J775c`, `h17`, ABI v3)** for **`Qwen3-1.7B` `int8`** (`62 chains / 10,795 tasks / 2,994.09 MiB` HWX 100% resident with `external_surfaces=true` and 0 swaps: `0 ULP` vs. `vane sim-hwx` across 4/4 real-weight chains, **`17.53–18.29 tok/s`** greedy decode, `66.15–69.18 ms` 32-token prefill, coherent `--think=false` &amp; `--think=true` output, 0 kernel warnings).
  - **`Qwen2.5-0.5B-Instruct` 100% Resident Mixed-Precision (M12):** Full 24-layer mixed-precision Qwen2.5 LLM (`attn=int8`, `ffn_gate_up/ffn_down=int4(mse)`, 16 protected full-`int8` layers `0,2-3,5,9,12-17,19-23`, `lm_head=int4(mse)` chunked at `32,768`, `ctx_len=512, prefill_len=32`) compiled in `74.9s` via `vane compile-onnx --target h17 --partition auto` into **54 chains / 54 stages / 7,516 H17 tasks** with **`360.38 MiB` resident decode+norm+lm_head HWX** (`654.90 MiB` total HWX, `928.32 MiB` bundle, 54/54 `verification=semantic` and `vane validate --check-tasks` PASS) running **100% resident** on **MacBook Neo (`h17`, ABI v3)** with **ZERO `lm_head` swaps per token (`lm_head_swap_ms = 0.00 ms`)**: **0 ULP byte-exact** vs. `vane sim-hwx` across 5 real-weight chains (`0/3,621,888 B` diffs across `decode/chunk_04`, `prefill/chunk_04`, `lm_head/chunk_00`, `lm_head/chunk_04`, `decode/chunk_00`), **`23.59–26.59 tok/s` (`37.61–42.38 ms/tok`) end-to-end greedy wall decode** (**11.6–12.1× faster** than M11's `2.04–2.20 tok/s`; 95-step Python `is_prime` breakdown: `31.58 ms` decode + `0.26 ms` norm + `4.98 ms` `lm_head` + `0.00 ms` swap + `1.06 ms` host = `37.88 ms/tok` / `26.40 tok/s`), **`864.5 tok/s` (`74.03 ms`) pure 64-tok** &amp; **`879.4 tok/s` (`109.16 ms`) pure 96-tok** ANE prefill, step-0 `151,936`-vocab logits **`cos = 0.986201`, exact 4/5 Top-5 order match** vs. FP32 reference, coherent English/Python/Chinese generation and fluent French with live pure-Go NFC normalization (minor INT4 factual drift vs. M11 full-`int8`, answering `"L'Île de France"` instead of `"Paris"`), and **0 ANE kernel warnings/errors** in `dmesg`. Also verified on **M5 Max (`T6050 / J714c` &amp; `J775c`, `h17`, ABI v3, `#213`)** at **`0 ULP`** across real-weight chains (copy &amp; `--in-place`), **`41.2–44.6 tok/s`** (median **`43.6 tok/s`**, `22.5 ms` 32-token prefill) on M12 and **`38.7–40.0 tok/s`** resident (`23.3 ms` 32-token prefill, 0 swaps) on full-`int8`.
  - **`Qwen2.5-0.5B-Instruct` Full-`int8` Aperture-Streamed (M11):** Full 24-layer uniform `int8` Qwen2.5 LLM (`D=896, H_q=14, H_kv=2, d_h=64, MLP=4864, vocab=151,936, ctx_len=512, prefill_len=32, layers_per_chunk=1, rope_theta=1e6`, QKV bias, 7:1 GQA, per-channel symmetric `int8` decoder + `int8` `lm_head`, scale-invariant FP16 RMSNorm pre-scale `2^-5`, `mask_value=-10000.0`) compiled in `81.5s` into **54 chains / 54 stages / 7,548 H17 tasks** (`818.98 MiB` HWX, `1,092.41 MiB` total bundle, 54/54 `verification=semantic` and `vane validate --check-tasks` PASS) and executed live on **MacBook Neo (`h17`, ABI v3)** with zero-dependency pure-Go `cmd/vane-llm` + `internal/tokenizer` (pure-Go Unicode NFC + Qwen2.5 BPE, automatic `ENOSPC`-aware phase-swapped prefill &amp; ping-pong `lm_head` streaming, zero Python on device): **0 ULP byte-exact** vs. `vane sim-hwx` across 5 real-weight chains (`0/2,343,936 B` diffs), **`947.7 tok/s` pure 64-token (`2×32`) ANE prefill (`67.54 ms`)** &amp; **`798.4 tok/s` pure 96-token (`3×32`) prefill (`120.24 ms`)**, **`21.85 tok/s` pure ANE decode compute (`45.76 ms/tok`)** and **`2.04–2.20 tok/s` (`453.8–489.8 ms/tok`) end-to-end wall decode** (incl. `415.7 ms/tok` ping-pong `lm_head` swap), step-0 `151,936`-vocab logits **`cos = 0.999558`, `rmse = 0.1337`, exact 5/5 Top-5** vs. FP32 reference, and **0 ANE kernel warnings/errors** in `dmesg`.
  - **`SmolLM2-135M-Instruct` (M10):** Full 30-layer quantized Llama-family LLM (`D=576, H_q=9, H_kv=3, d_h=64, MLP=1536, vocab=49,152, ctx_len=256, prefill_len=32, layers_per_chunk=2`, per-channel symmetric `int8` decoder + `int8` `lm_head`, scale-invariant FP16 RMSNorm pre-scaling) compiled via `vane compile-onnx --target h17 --partition auto` into **37 chains / 51 stages / 7,283 H17 tasks** (`234.58 MiB` HWX, 37/37 `verification=semantic` and `vane validate --check-tasks` PASS) and executed live on **MacBook Neo (`h17`, ABI v3)** with all 37 chains resident simultaneously: **0 ULP byte-exact** vs. `vane sim-hwx` across 4 real-weight chains (`0/685,568 B` diffs), **`1,161.2 tok/s` pure 32-token prefill (`27.56 ms`)**, **`48.08–50.96 tok/s` greedy decode (`19.62–20.80 ms/tok`)**, coherent autoregressive English/code generation (step-0 logits `cos = 0.9835` vs. FP32 reference, exact Top-1/Top-2), and **0 ANE kernel warnings/errors** in `dmesg`.
- **Quantized 1-Block LLM Decoder (`INT4` + `PAL4`, Prefill &amp; Decode, M9):** Channels-first opset-23 LLM decoder block (`D=128, H_q=4, H_kv=2, d_h=32, MLP=128`, `RMSNormalization` + RoPE `Neg` + KV-cache `Concat` + 2:1 GQA + 4D batched `MatMul` + additive causal mask + `Softmax` + `INT4`/`PAL4` SwiGLU FFN, 6 runtime inputs via `from:packed` + 3 outputs `[y, k_new, v_new]`) verified live on MacBook Neo (`h17`, ABI v3) at **0 ULP byte-exact** vs. `vane sim-hwx` and 0 ANE kernel warnings across both **Prefill (`W=16, P=16`, 93 tasks, `0.176 ms`, `0/16,384 B` diffs)** and **Decode (`W=1, P=15, ctx=16`, 4D `M=1` `MatMul`, 89 tasks, `0.124 ms`, `0/12,288 B` diffs)**.
- **Pretrained Vision Transformer (`DeiT-Tiny` Raw Tokens-First M17B + Channels-First FP16/Quantized M7–M8, [`scripts/export_deit_tiny.py`](scripts/export_deit_tiny.py)):**
  - **Raw Tokens-First (`--layout raw-tokens-first`, M17B / M7.5):** Unmodified `[1, 197, 192]` opset-20 `timm` `deit_tiny_patch16_224` graph with **ZERO channels-first export rewriting** (raw `Conv 16×16 s=16`, `Shape`-driven flatten + chunked `Transpose`, `Expand` CLS token, 12 raw `LayerNormalization(axis=-1)` + `MatMul` + 5D QKV unpack + dynamic attention + `Erf`-GELU MLP blocks, activation `Gather(axis=1, idx=0)`, and `Gemm` head; `10.93 MiB` ONNX, 375 nodes, 160 initializers) compiled directly via `vane compile-onnx --target h17 --partition auto` in `24.70s` into **13 stages / 1,730 H17 tasks** (`11.84 MiB` HWX + `708,096 B` `constants.bin`, 13/13 `vane validate --check-tasks` PASS, `conv=78` (72 SOK-split tasks + 4 patchify + 2 head, lifting 100% of static linear projections + patchify + head), `ne_matmul=312` strictly dynamic attention) and verified live on **M5 Air (`h17`, Linux `7.3.0-air-m5-0ab3df3b8686`, ABI v3)** at **0 / 2,000 logit diff bytes (0 / 1,000 ULP)** and **0 / 64,000 full surface diff bytes** vs. `vane sim-hwx` (80/80 measured runs, `copy` vs. `--in-place` 0 diffs, 0 ANE kernel warnings): `imagenet_dog.jpg` Top-1 `258 Samoyed` (**`cos = 0.999979`** vs. ORT FP16 / **`0.999976`** vs. PT FP32, `6.08 ms` `--in-place`); `imagenet_tabby.jpg` Top-1 `285 Egyptian cat` with exact 5/5 Top-5 (**`cos = 0.999971`** vs. ORT FP16 / **`0.999975`** vs. PT FP32, `6.02 ms` `--in-place`).
  - **Channels-First (`--layout channels-first`, M7–M8):** 1:1 weight-mapped `[1, D, 1, S]` layout compiled to 7 stages / 1,015 H17 tasks + `712,704 B` `constants.bin` (7/7 `vane validate --check-tasks` PASS) and verified live on M5 Air (`h17`, ABI v3) at **0 / 2,000 logit diff bytes (0 / 1,000 ULP)** vs. `vane sim-hwx` across **FP16** (`11.57 MiB` HWX, `3.53–3.64 ms`), **`int8`** (`6.34 MiB` HWX / **1.83× smaller**, `3.55–3.73 ms`), **`int4`** (`3.80 MiB` HWX / **3.05× smaller**, `3.55–3.57 ms`), **`pal4`** (`3.78 MiB` HWX / **3.06× smaller**, `3.54–3.55 ms`), and **`pal8`** (`6.99 MiB` HWX / **1.65× smaller**, `3.51–3.53 ms`), alongside standalone 0-ULP H17 probes covering `uint8`, `uint4`, `pal1`, `pal2`, and `pal6` (all 9 hardware weight formats live-verified on H17).
- **Pinned CI fixtures ([`tests/models/`](tests/models/)):** `relu_fp16.onnx`, `dncnn20_fp16.onnx`, `mobilenetv2_compact_fp16.onnx`, `resnet18_compact_fp16.onnx`, `mobilenet_v3_compact_fp16.onnx`, and `inception_compact_fp16.onnx` — verified `0 ULP` across `evalOnnxBytes`, `sim-hwx`, `ort-diff`, live M5 Air (`h17`), and live M5 Max (`T6050 / J714c` &amp; `J775c`, `h17`, `0.13–0.22 ms` median, `#213`) silicon (`relu_fp16` and `dncnn20_fp16` also verified on M4 Air `h16`).
- **Pretrained ImageNet-1K CNNs (out-of-git, BN-folded FP16):** MobileNetV2-1.0, ResNet-18, ResNet-50, MobileNetV3-Small, MobileNetV3-Large, GoogLeNet, and SqueezeNet 1.1 — all 7/7 verified `0 ULP` (`0/1,000` active FP16 diffs, `0/64,000` byte diffs vs. `vane sim-hwx`, clean `journalctl -k`) on live M5 Air (`h17`) in [`Vane/Spec/EVIDENCE.md`](Vane/Spec/EVIDENCE.md).
- **2D Dynamic `Gemm` workload ([`examples/courtyard`](examples/courtyard/README.md)):** `[12, 96] @ [96, 4096]` (`alpha = 0.03125`) compiled via `vane compile-onnx` and verified `0 ULP` on live M5 Air (`h17`).

> **Additional backend primitives (queued for future E2E milestones):** The underlying verified `CoreIR ↔ HWX` backend, `Vane/Spec/Machine.lean`, and 5-module verifier TCB also implement and silicon-verify remaining NE LUT activations (`log2`, `rsqrt`, …). Upcoming milestones in [`VerifyRoadmap.md`](VerifyRoadmap.md) include optional quantized (`int8`/`int4`) `Whisper-Large-v3-Turbo` &amp; `Parakeet-TDT-0.6B` variants and larger/faster quantized LLM and vision workloads.

## CLI Reference

<details>
<summary><strong>Full <code>vane</code> &amp; <code>vane-runner</code> commands, plus non-Nix build</strong></summary>

### `vane` (Lean 4 Compiler, Verifier &amp; Simulator)

```bash
# Compile a self-contained static-shape FP16 ONNX model to a sealed chain bundle
vane compile-onnx --target <h16|h17> --model <path> [--placement auto|l2|dram] \
                  [--strip-height <off|auto|N>] [--partition <off|auto|N>] \
                  [--spatial-tile <off|GyxGx>] [--allow-w-strip] --out-dir <dir>

# Re-verify HWX container, LOAD sections, and whole-program S1–S5 safety
vane validate --hwx <path> [--check-tasks]

# Simulate a compiled HWX program bit-exactly against Vane/Spec/Machine.lean
vane sim-hwx --hwx <program.hwx> --input <input.bin> [--input <input2.bin>] --out <out.bin>
```

### Reuse a verified projection schedule in Lean

Compile a representative layer once with `Vane.Frontend.Lower.compileOnnxBytes`.
For another layer with the same graph and target, pass the new in-memory weights
to `Template.bind`. This reuses the channel splits, tiling, buffer placements,
task stream and synchronization from the seed. Each call packs the replacement
kernels and seals a new `VerifiedUnifiedChain` against the updated unsplit graph.

```lean
import Vane.WeightTemplate

open Vane.WeightTemplate Vane.UnifiedChain

def prepareLayer (seed : VerifiedUnifiedChain) : Except String Template :=
  prepare seed

def bindLayer (t : Template)
    (load : Slot → Except String (ByteArray × Array UInt16)) :
    Except String VerifiedUnifiedChain := do
  let bindings ← t.slots.mapM fun slot => do
    let (codes, scales) ← load slot
    pure ({ node := slot.node, codes, storedScales := scales } : Binding)
  t.bind bindings
```

- Use a single-stage, unstripped DAG. Every convolution must be a bias-free
  dense 1×1 projection with signed INT8 or INT4 weights, per-channel scales and
  no explicit zero points. Slices with a single output channel use a register
  scale and are unsupported. Fixed activations, including fused LUTs, stay intact.
- Each slot describes one projection **before** splitting. Supply exactly
  `slot.cout * slot.cin` bytes in output-major order, one byte per code. For
  INT4 use low nibbles or sign-extended bytes. Supply `slot.cout` positive finite
  FP16 words encoding `scale * 2^slot.scalePexp`. Use the slot's node index to
  distinguish same-shaped projections.
- Keep the template in memory across layers. The seed and earlier results remain
  unchanged on success or failure. Use the returned chain's sealed `stageHwx`
  or `Vane.Cli.writeVerifiedUnifiedChain` as usual. A different graph, target or
  register configuration needs a new seed.
- `Vane.Proofs.bind_sound` relates the sealed result to `Template.instantiate`
  and establishes the safety and graph hypotheses for the unified concurrent
  semantics theorem. The binding contract starts at ANE IR. The caller supplies
  the mapping from model tensors to slots.

### `vane-runner` (Minimal Go Linux `accel/ane` ABI v3 Device Runner)

```bash
# Probe Linux accel/ane ABI v3 devices
vane-runner probe [--abi N] [--device PATH] [--json]

# Execute a semantically verified chain.json (v2) on Linux accel/ane ABI v3
# (--in-place uses 16 KiB aligned mmap; --alt-input checks multi-input determinism)
vane-runner run-chain --chain out/chain.json --input input0.bin [--alt-input input0_alt.bin] \
                      [--output-out actual.bin] [--expected sim_out.bin] [--runs 4] [--warmup 1] \
                      [--in-place] [--pipeline] [--atol 1e-3] [--rtol 1e-3] [--max-ulp 0] \
                      [--device PATH] [--json] [--json-out report.json]

# Compare strided FP16 surface outputs against a reference surface using manifest.json
vane-runner compare-surface --manifest out/manifest.json --actual actual.bin --expected sim_out.bin \
                            [--atol 1e-3] [--rtol 1e-3] [--max-ulp 0] [--json]
```

### Building Without Nix (Lean 4 + Go 1.22+ + Python `onnxruntime`/`numpy`)

```bash
lake build && lake exe vane-test
LEAN_PATH=.lake/build/lib/lean lake exe vane-audit --selftest
LEAN_PATH=.lake/build/lib/lean lake exe vane-audit --root .
LEAN_PATH=.lake/build/lib/lean lake exe vane-audit --tcb-and-pins --root .
sha256sum -c spec-pins.sha256
LEAN_PATH=.lake/build/lib/lean leanchecker Vane Vane.Proofs Main
lake shake Vane Vane.Proofs Main && lake shake Test.Main && lake shake Test.Audit
go test -race -v ./...
python3 tests/ort_diff_test.py --vane .lake/build/bin/vane --repo-root .
CGO_ENABLED=0 GOOS=linux GOARCH=arm64 go build -o vane-runner ./cmd/vane-runner
```

</details>

## Examples

- [Courtyard relighting](examples/courtyard/README.md) compares Vulkan and H17 producers for a shared lighting workload compiled via `vane compile-onnx` (2D dynamic `Gemm` `[12, 96] @ [96, 4096]`).

## Repository Map

| Path | Role |
| --- | --- |
| [`Vane/Spec/`](Vane/Spec/) | Frozen bit-exact machine semantics (`Machine.lean`, `ConcurrentMachine.lean`), whole-graph FP16 ONNX semantics (`OnnxGraphSem.lean`), frozen top-level theorem (`FrozenE2E.lean`), and hardware [`EVIDENCE.md`](Vane/Spec/EVIDENCE.md) |
| [`Vane/Verify.lean`](Vane/Verify.lean) | Independent static safety verifier (`Vane.Verify` + frozen 5-module TCB: `Binary`, `TaskStream`, `Hwx`, `Register`, `Reach`) for S1–S5 bounds, tiling, and hazard freedom |
| [`Vane/Frontend/`](Vane/Frontend/) | Self-contained Lean 4 ONNX protobuf parser (`Onnx.lean`) and E2E-verified lowering (`Lower.lean`) |
| [`Vane/Proofs/`](Vane/Proofs/) | Kernel-checked soundness proofs including unbroken `compileOnnxBytes_e2e_sound` (`E2E.lean`), 0 `sorry`, standard axioms only |
| [`Vane/Cli/Emit.lean`](Vane/Cli/Emit.lean) | Sole authorized disk writer for sealed `VerifiedUnifiedChain` bundles (checked by `vane-audit`) |
| [`cmd/vane-runner/`](cmd/vane-runner/) | Minimal zero-dependency Go Linux `accel/ane` ABI v3 device runner (`probe`, `run-chain`, `compare-surface`) |
| [`pkg/ane/`](pkg/ane/) &amp; [`pkg/fp16/`](pkg/fp16/) | Public zero-dependency Go runtime SDK for Linux `accel/ane` ABI v3 (`PreparedChain`, tiled execution, external dma-buf) and IEEE-754 FP16 conversion (used by downstream apps such as STT runtimes) |
| [`cmd/vane-llm/`](cmd/vane-llm/) &amp; [`internal/tokenizer/`](internal/tokenizer/) | Zero-dependency pure-Go autoregressive LLM runtime (persistent `PreparedChain` KV-cache engine, ChatML, BPE tokenizer) and offline exporter [`scripts/export_llm_decoder.py`](scripts/export_llm_decoder.py) |
| [`scripts/`](scripts/) | Offline verified ONNX exporters ([`export_kokoro.py`](scripts/export_kokoro.py), [`export_selfie_segmentation.py`](scripts/export_selfie_segmentation.py), [`export_face_landmarker.py`](scripts/export_face_landmarker.py), [`export_parakeet.py`](scripts/export_parakeet.py), [`export_whisper.py`](scripts/export_whisper.py), [`export_moonshine.py`](scripts/export_moonshine.py), [`export_llm_decoder.py`](scripts/export_llm_decoder.py), [`export_deit_tiny.py`](scripts/export_deit_tiny.py)); STT userspace runtimes live in downstream apps built on `pkg/ane` + `pkg/fp16` |
| [`tests/models/`](tests/models/) &amp; [`tests/ort_diff_test.py`](tests/ort_diff_test.py) | 6 pinned FP16 ONNX fixtures and ONNX Runtime differential test suite (`ort-diff`) |
| [`spec-pins.sha256`](spec-pins.sha256) | SHA-256 pin table locking 64 spec, TCB, CLI, governance, runner, ORT-diff, and model fixture files |
| [`Test/Audit.lean`](Test/Audit.lean) | Compiled `.olean` auditor (`vane-audit`): single `compileOnnxBytes_e2e_sound` closure hash, boundary/TCB/ONNX-seal/CLI-emit/loop guards, `spec-pins.sha256` + `EVIDENCE.md`, and dead-code check |

See [VerifyRoadmap.md](VerifyRoadmap.md) for the v3 end-to-end verification architecture and completed milestones, [ROADMAP.md](ROADMAP.md) for broader project history and upcoming work, and [AGENTS.md](AGENTS.md) for contributor &amp; CI guidelines. Licensed under [MIT](LICENSE).
