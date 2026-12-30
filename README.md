<div align="center">
  <img src="docs/assets/logo.png" alt="vane compiler" width="180" />

  <h1>vane</h1>

  <p>
    <strong>No silent miscompiles. No wedged silicon. No ceiling on hardware utilization.</strong><br />
    A formally verified Lean 4 compiler for Apple Neural Engine (M4 / M5) producing sealed <code>.hwx</code> bundles and static AArch64 Linux ELF64 executables.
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

In the age of AI slop, it is easy to ship a compiler that *looks* fast on one demo and quietly rots the moment you change a shape — silent numerical drift, wedged DMA queues, or unverified runtime glue hiding behind a flag.

**`vane` proves you don't have to pick between speed, reliability, and bare-metal hardware:**

- **No bad results** — every op, bit-exact fusion, tiling, schedule, and emitted static AArch64 Linux ELF64 server binary is proved end-to-end in Lean 4 (6 pinned monomorphic closure theorems, zero `sorry`, standard axioms only): `compileOnnxBytes_e2e_sound` from raw FP16 &amp; quantized/palettized `.onnx` bytes to sealed `.hwx` chains, and `compileOnnxToServerElf_e2e_sound` / `compileLlmToServerElf_e2e_sound` down to static ELF64 machine bytes over `arm64-semantics` (`Arm64` + `AsmCore`), tied byte-for-byte (`0 ULP`) to real M4 (`h16`) &amp; M5 (`h17`) silicon. If it cannot be proved, it fails closed at compile time.
- **No hangs** — `Vane.Verify` plus a frozen 5-module static safety verifier TCB (`Binary`, `TaskStream`, `Hwx`, `Register`, `Reach`) checks every bitfield, tile geometry, 2 MiB L2 SRAM footprint, DMA extent, and S1–S5 multi-task hazard before any task touches `/dev/accel/accel0`; emitted `VaneServer` and `LlmServer` executables are proved Apple Silicon 16 KiB page-safe (`Elf16KPageSafe`), fail-closed on device faults, responsive under partial `read`/`write` + `-EINTR`, and guarded against NaN/`-0.0` inputs.
- **No ceiling on hardware utilization** — direct bare-metal HWX emission with bit-exact L1 `Conv+Act` fusion, rolling 2 MiB L2 strips, 2D spatial tiling (including verified on-CPU crop/stitch in `VaneServer`), SOK channel splits, and standalone zero-dependency static AArch64 ELF64 servers (`VaneServer` for single/multi-stage/spatial-tiled ONNX graphs, `LlmServer` for multi-slot autoregressive LLM prefill/decode + KV-cache + exact Top-K) talking directly to `/dev/accel/accel0` via Linux syscalls, `SHM_SLOT` (`fd 3`), and external weights (`fd 4`), paired with thin zero-dependency Go host packages ([`pkg/vaneserver/`](pkg/vaneserver/) and [`pkg/fp16/`](pkg/fp16/)).

## Architecture &amp; Verification

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/assets/pipeline-dark.svg" />
  <source media="(prefers-color-scheme: light)" srcset="docs/assets/pipeline-light.svg" />
  <img alt="01 — End-to-End Verified Pipeline: ONNX and LLMs to Static AArch64 ELF64" src="docs/assets/pipeline-light.svg" width="100%" />
</picture>

<br />
<br />

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/assets/gates-dark.svg" />
  <source media="(prefers-color-scheme: light)" srcset="docs/assets/gates-light.svg" />
  <img alt="02 — Verification and Audit Gates: Kernel-Checked, Pinned, Fail-Closed" src="docs/assets/gates-light.svg" width="100%" />
</picture>

## Quick Start

### Build &amp; Verify (Nix)

```bash
nix flake check                            # Lean tests, vane-audit (4 gates), leanchecker, lake-shake, Go lint & tests, ORT diff, export tests
nix build .#vane                           # Lean compiler, verifier, simulator & ELF64 server emitter
```

### Compile Verified Static AArch64 ELF64 Servers

```bash
# Compile a static-shape ONNX model (single-stage, --partition DAG, or --spatial-tile)
# to a standalone verified static AArch64 Linux ELF64 VaneServer binary
vane compile-server-elf --target h17 --model tests/models/dncnn20_fp16.onnx --out out/dncnn20-server

# Compile a multi-slot autoregressive LLM (manifest + ONNX chunks) to a verified
# static AArch64 ELF64 LlmServer binary + 16 KiB-aligned external weights bundle
vane compile-llm-server --manifest llm/onnx_manifest.json \
                        --out-elf out/llm-server --out-bundle out/llm-weights.bin \
                        --max-slots 4 --top-k 64 --jobs 4
```

Both servers run directly on Apple Silicon Linux talking to `/dev/accel/accel0` via Linux syscalls, inherited `SHM_SLOT` (`fd 3`), optional external weights (`fd 4` for `LlmServer`), and a 16-byte framed binary protocol over `stdin`/`stdout`. Drive them and probe Linux `accel/ane` devices from Go with zero external dependencies using [`pkg/vaneserver/`](pkg/vaneserver/) (`Open` / `StartLlm` / `ProbeDevice` / `ProbeDevices`) and [`pkg/fp16/`](pkg/fp16/).

### Compile, Simulate, Validate &amp; Compare `.hwx` Bundles

```bash
# Compile a self-contained static-shape FP16 ONNX model directly in Lean 4
vane compile-onnx --target h17 --model tests/models/dncnn20_fp16.onnx --out-dir out/

# Simulate bit-exactly against Vane/Spec/Machine.lean
vane sim-hwx --hwx out/program.hwx --input input0.bin --out sim_out.bin

# Re-verify HWX container, LOAD sections, and whole-program S1–S5 safety
vane validate --hwx out/program.hwx --check-tasks

# Compare strided FP16 surface outputs against a reference surface using manifest.json
vane compare-surface --manifest out/manifest.json --actual actual.bin --expected sim_out.bin --max-ulp 0 --json
```

## How to Tell This Is Real

You don't need to trust the compiler, the optimizer, or this README. Every guarantee is auditable in a small set of pinned files — or replayed from scratch with `nix flake check`:

| Skeptical Question | Where to Look |
| --- | --- |
| **Are the theorem statements real, not tautologies?** | Read the frozen ONNX → HWX contract in [`Vane/Spec/FrozenE2E.lean`](Vane/Spec/FrozenE2E.lean) (`S_compileOnnxBytes_e2e_sound`), whole-graph FP16 ONNX semantics in [`Vane/Spec/OnnxGraphSem.lean`](Vane/Spec/OnnxGraphSem.lean) (`evalOnnxBytes`) and [`Vane/Spec/CoreFp16Sem.lean`](Vane/Spec/CoreFp16Sem.lean), and the unbroken HWX proof in [`Vane/Proofs/E2E.lean`](Vane/Proofs/E2E.lean) (`compileOnnxBytes_e2e_sound`). For static AArch64 ELF64 executables, read the Linux syscall / ANE driver / server specs in [`Vane/Spec/VaneMachine.lean`](Vane/Spec/VaneMachine.lean), [`Vane/Spec/Drivers/AneH17.lean`](Vane/Spec/Drivers/AneH17.lean), [`Vane/Spec/VaneServer.lean`](Vane/Spec/VaneServer.lean), and [`Vane/Spec/LlmServer.lean`](Vane/Spec/LlmServer.lean) (built over `arm64-semantics` `Arm64` + `AsmCore.Process.Responsive`), and the whole-process proofs in [`Vane/Proofs/Elf/ServerE2E.lean`](Vane/Proofs/Elf/ServerE2E.lean) (`compileOnnxToServerElf_e2e_sound`, covering single-stage, multi-stage DAG, and 2D spatial-tiled crop/stitch) and [`Vane/Proofs/Elf/LlmServerE2E.lean`](Vane/Proofs/Elf/LlmServerE2E.lean) (`compileLlmToServerElf_e2e_sound`, covering prefill/decode, KV-cache, exact Top-K, per-slot NaN auto-reset, and `BatchNonInterference`). |
| **Could a PR silently weaken a spec or theorem?** | **55** spec, TCB, ELF, CLI, governance, ORT-diff, and ONNX fixture files are SHA-256 pinned in [`spec-pins.sha256`](spec-pins.sha256), and [`Test/Audit.lean`](Test/Audit.lean) pins all **6** monomorphic transitive-closure SHA-256 digests (`compileOnnxBytes_e2e_sound`, `compileOnnxToServerElf_e2e_sound`, `compileOnnxToVerifiedServerElf_eq_compileOnnxToServerElf`, `compileLlmToServerElf_e2e_sound`, `compileLlmToVerifiedServerElf_eq_compileLlmToServerElf`, and `assembleVerifiedLlmServerElf_eq_compileLlmToServerElf`), stopping only at the 6 compiler entrypoints under proof. [`tests/ort_diff_test.py`](tests/ort_diff_test.py) (`ort-diff`) differentially tests `evalOnnxBytes` / `sim-hwx` against ONNX Runtime. |
| **Are there hidden `sorry`s, axioms, or untrusted tactics?** | [`Test/Audit.lean`](Test/Audit.lean) (`vane-audit`, zero `Vane.*` compile-time imports) runs 4 gates (`proof-audit`, `boundary-audit`, `repo-pins`, `dead-code`) across every `Vane.*` + `Main` `.olean`: standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), zero `axiom`/`opaque`/`partial`/`unsafe`/`@[implemented_by]`/`@[extern]`/`@[csimp]`, zero syntax/macro/elab/`bv_decide`, strict `Vane.Proofs` isolation, untrusted `ProofLib` solver cores restricted strictly to private imports inside `Vane.Proofs.*` submodules, and compile-cone `Lean.Loop.forIn` restricted to the TCB + `Vane.Float16`. [`flake.nix`](flake.nix) replays every declaration through the independent Lean kernel (`leanchecker Vane Vane.Proofs Main Arm64`). |
| **Could the CLI bypass verification when writing `.hwx` or ELF64?** | [`Vane/Cli/Emit.lean`](Vane/Cli/Emit.lean) is the sole authorized compiler disk writer and exports **only** `writeVerifiedUnifiedChain`, `writeVerifiedElf`, and `writeVerifiedLlmServer`, accepting sealed private-`mk` tokens (`VerifiedUnifiedChain`, `VerifiedElf`, `VerifiedLlmServerElf`); [`Test/Audit.lean`](Test/Audit.lean) pins those exact 3 public signatures and rejects any other disk write or subprocess spawn in `Vane.*` + `Main` (except `sim-hwx`'s raw output write in [`Vane/Cli/Inspect.lean`](Vane/Cli/Inspect.lean)). |
| **How big is the static safety TCB?** | Inspect [`Vane/Verify.lean`](Vane/Verify.lean) — [`Test/Audit.lean`](Test/Audit.lean) (`vane-audit --tcb-and-pins`) pins its real `.olean` transitive import closure strictly to `Init.*` plus `Vane.Verify` and the frozen 5-module verifier TCB (`Binary`, `TaskStream`, `Hwx`, `Register`, `Reach`), and `sha256sum -c spec-pins.sha256` cross-checks all 55 pins. |
| **Does `Machine.lean` actually match real M4/M5 silicon?** | Check [`Vane/Spec/Machine.lean`](Vane/Spec/Machine.lean) + [`Vane/Spec/ConcurrentMachine.lean`](Vane/Spec/ConcurrentMachine.lean) against [`Vane/Spec/EVIDENCE.md`](Vane/Spec/EVIDENCE.md) (**105** hardware evidence rows across M4 `h16` &amp; M5 `h17`, pinned to `Machine.lean`'s SHA-256), or run `vane sim-hwx` alongside `VaneServer` and `vane compare-surface` on your own hardware. |

<details>
<summary><strong>Semantic boundaries, ELF64 server proofs &amp; bit-exact fusion</strong></summary>

- **Unbroken ONNX → HWX pipeline:** `vane compile-onnx` compiles self-contained static-shape FP16 &amp; quantized/palettized `.onnx` bytes via `compileOnnxBytes`, running only passes composed into `compileOnnxBytes_e2e_sound`: `layoutLiftCore` → `fuseConvActBitExactCore` → `dce` → `viewSimplify` → `fuseMatmulTransposeBitExactLoop` → `lowerCoreToAne` → `VerifiedUnifiedChain`.
- **Unbroken ONNX → Static AArch64 ELF64 (`VaneServer`):** `vane compile-server-elf` emits a 2-segment static `aarch64-linux` ELF64 (`ET_EXEC`, `EM_AARCH64`, `p_align = 0x10000`) directly from `VerifiedUnifiedChain` — supporting single-stage graphs, multi-stage `--partition` DAGs, and 2D `--spatial-tile` graphs with verified on-CPU crop/stitch and canonical zero-padded row strides. `compileOnnxToServerElf_e2e_sound` proves `Elf16KPageSafe`, load-once startup via `/dev/accel/accel0` (`IOCTL_ANE_H16_LOAD_EXT`), fail-closed `deviceFault` exit, per-request `AsmCore.Process.Responsive` streaming under arbitrary short `read`/`write` splits and `-EINTR`, runtime `ERR_FP16_NAN` / `ERR_FP16_NENORM` guards keeping the server alive via in-band `TAG_ERR`, ping-pong `SHM_SLOT` (`fd 3`) disjoint slot preservation, clean `EOF` shutdown (`exit 0`, all ANE/dmabuf/sync fds closed), and truncated-frame shutdown (`exit 1`, zero spurious execs).
- **Unbroken LLM → Static AArch64 ELF64 (`LlmServer`):** `vane compile-llm-server` compiles prefill chunks (optional), decode chunks, optional `final_norm`, and vocab-sharded `lm_head` chunks plus compile-time clean embed/RoPE/mask tables into a compact static AArch64 ELF64 + 16 KiB-aligned external weights bundle (`fd 4`, `WEIGHTS_FD`). `compileLlmToServerElf_e2e_sound` proves `Elf16KPageSafe`, all 6 reactive server clauses over `vaneServerMachine .h17`, `-0.0 → +0.0` canonicalization, per-slot FP16 NaN detection &amp; auto-reset, exact IEEE-754 binary16 total-order Top-K selection into `SHM_SLOT` (`fd 3`), and full multi-slot `BatchNonInterference` (KV-cache + `SHM_SLOT` isolation and singleton-batch equivalence). Both sequential (`compileLlmToVerifiedServerElf`) and parallel (`assembleVerifiedLlmServerElf`) CLI paths are locked by pinned sealing-equivalence theorems to `compileLlmToServerElf`.
- **Explicit FP16 / ANE `neNorm` domain:** `compileOnnxBytes_e2e_sound` makes `InputsNonNaN` and `InputsNeNorm` (no `NaN` / no `-0.0`) explicit conditional preconditions keyed on `requires_non_nan_inputs` and `requires_ne_norm_inputs`. `VaneServer` ELFs enforce those flags directly in verified AArch64 assembly before ANE dispatch (returning in-band `ERR_FP16_NAN` / `ERR_FP16_NENORM`), and [`pkg/fp16/`](pkg/fp16/) provides IEEE-754 binary16 canonicalization helpers on the Go host side.
- **Bit-exact fusion &amp; selective layout lifting:** `layoutLiftCore` selectively lifts static-weight 3D `MatMul([1, S, D], const [D, F])` into channels-first `1×1 Conv` over `[1, D, 1, S]` while tracking channels-first twins across commuting elementwise/view ops so intermediate transposes cancel automatically via `dce`; `fuseConvActBitExactCore` fuses `Conv + Act` only when `isBitExactConvAct` holds (`Conv + Relu`/`Clip`/`Sigmoid`/`Tanh`/`HardSigmoid(alpha ≥ 0.2, 0.5)`), and `fuseMatmulTransposeBitExactLoop` fuses 4D `MatMul + Transpose([0,1,3,2])` into `trA`/`trB` only when `GraphBitExactMatmul4D` holds, preserving `0 ULP` equivalence end-to-end; non-bit-exact pairs (such as `Conv + HardSigmoid(1/6, 0.5)` inside `HardSwish`) stay unfused at `0 ULP`.
- **Offline preprocessing boundary:** Lossy or host-`Float64` preprocessing (`FP32 → FP16` weight casting, `BatchNorm` folding into `Conv`, post-training quantization/palettization) lives outside `vane` before the verified ONNX boundary, and [`tests/ort_diff_test.py`](tests/ort_diff_test.py) (`ort-diff`) differentially validates `evalOnnxBytes` and `sim-hwx` against ONNX Runtime.

</details>

## Supported Operators &amp; Models

### End-to-End Verified Operators (56 ONNX Ops, 9 Native Quant/Pal Formats)

All 56 operators below are specified in [`Vane/Spec/OnnxGraphSem.lean`](Vane/Spec/OnnxGraphSem.lean), lowered in [`Vane/Frontend/Lower.lean`](Vane/Frontend/Lower.lean), differentially tested against ONNX Runtime in [`tests/ort_diff_test.py`](tests/ort_diff_test.py), and proved unbroken in `Vane.Proofs.E2E.compileOnnxBytes_e2e_sound` and through static AArch64 ELF64 emission in `Vane.Proofs.Elf.ServerE2E.compileOnnxToServerElf_e2e_sound` (backed by 6 pinned closure theorems, 105 silicon evidence rows in [`Vane/Spec/EVIDENCE.md`](Vane/Spec/EVIDENCE.md), and 55 pins in [`spec-pins.sha256`](spec-pins.sha256)):

| Category | End-to-End Verified in `compile-onnx`, `compile-server-elf` &amp; `compile-llm-server` |
| --- | --- |
| **Activations &amp; Unary LUT** | `Relu`, `Clip` (ReLU6 `[0, 6]` &amp; general finite FP16 bounds), `Sigmoid` (4D/3D/2D), `Tanh` (opset ≥ 6, 4D/3D/2D, incl. `Conv+Tanh`), `HardSigmoid` (`alpha > 0`, `beta = 0.5`), `HardSwish`, `Gelu` (opset ≥ 20), `Erf` (opset ≥ 9, 4D/3D/2D, incl. `Erf`-GELU), `LeakyRelu` (opset ≥ 6, 4D/3D/2D), `Elu` (opset ≥ 6, finite `alpha > 0`, 4D/3D/2D), `Swish` (opset ≥ 24, `alpha = 1.0`, 4D/3D/2D), `Abs` (opset ≥ 6, 4D/3D/2D), `Exp` (opset ≥ 6, 4D/3D/2D), `Sin`, `Cos` (opset ≥ 7, 4D/3D/2D, exact quadrant-reduced `LutSpec.sinHalfPi`, incl. `Snake1d`), `PRelu` (opset ≥ 9, unidirectional NumPy broadcast, 4D/3D/2D), `Pow` (exponents `2, 1, 0.5, -0.5, -1, 3`), `Reciprocal`, `Sqrt`, `Neg` (opset ≥ 6) |
| **Elementwise (PE)** | `Sub`, `Add`, `Mul`, `Div` (same-shape, NumPy right-aligned broadcasting, and static FP16 constant operands via scalar PE fast path or bundled `constants.bin`) |
| **Convolutions &amp; Matrix** | `Conv` (native 1D `[1, C, W]` with `1 ≤ K ≤ 16`, arbitrary stride `S ≥ 1` incl. `k=7,s=3` / `k=3,s=2`, and dilated `dilations = [d]` `d ≥ 1` incl. blocked-32 fast path &amp; `9 ≤ K ≤ 16`; 2D `[1, C, H, W]`, 1×1 / 3×3 / general `k` dense &amp; depthwise, power-of-two patchify `4×4 s=4` / `8×8 s=8` / `16×16 s=16`, optional bias, `NOTSET`/`VALID`/`SAME_UPPER`/`SAME_LOWER` padding, stride 1/2 incl. stride-2 SOK channel splits, native quantized/palettized weights, plus bit-exact `Conv+Act` fusion), `ConvTranspose` (2D &amp; 1D polyphase `CoreOp.phaseConv` with automatic SOK splitting, `s=1`/`s=2` dense &amp; depthwise, asymmetric pads/`output_padding`/`output_shape`/`SAME_UPPER`/`SAME_LOWER`, 1D H-transposed `9 ≤ kF ≤ 16`, scalable dense `s > 2` incl. blocked-32 `emitFlattenHWScalable`, chunked `trBackNd`, &amp; `s=32` direct-reshape), `Gemm` (static FP16/quantized/palettized matvec `transB=1` with optional bias &amp; 2D dynamic `M×K @ K×N` with `transB=0`, exact finite non-zero FP16 `alpha`, incl. multi-slice `M > 16`), dynamic batched `MatMul` (2D/3D/4D with activation and/or FP16 initializer operands, selective 0-ULP channels-first lifting to `1×1 Conv`, &amp; `GraphBitExactMatmul4D`-guarded `trA`/`trB` fusion) |
| **Quantized &amp; Palettized Weights** | `DequantizeLinear` (`INT8`, `UINT8`, `INT4`, `UINT4`; opset ≥ 19 / ≥ 21 for 4-bit; per-tensor &amp; per-channel `axis = 0`, optional ZP, subnormal `scalePexp`), static `Cast` (`UINT8`/`UINT4 → INT64`), and palettized `Gather` (`pal1`, `pal2`, `pal4`, `pal6`, `pal8` 1D finite FP16 codebooks; direct `INT64` or `Cast` indices) — all **9 native ANE hardware weight formats** lowering directly into quantized NE `Conv` / static `Gemm` with SOK splits and bit-exact `Conv+Act` fusion |
| **Reductions &amp; Normalization** | `GlobalAveragePool` (incl. wide-channel `C > 384` split), `ReduceMean` (opset `< 18` attr &amp; `≥ 18` input axes), `Softmax` (opset ≥ 13), `LayerNormalization` (opset ≥ 17), `GroupNormalization` (opset ≥ 21, 3D/4D, `G=1` &amp; `G>1`), `InstanceNormalization` (opset ≥ 6, 4D/3D with affine `scale`/`B`), `RMSNormalization` (opset ≥ 23), `BatchNormalization` (opset ≥ 9, 4D/3D inference mode, exact zero-`Float` fused scale) |
| **Pooling, Resampling &amp; Views** | `MaxPool`, `AveragePool` (incl. `ceil_mode ∈ {0, 1}` &amp; `count_include_pad`), `Resize` (opset ≥ 11, 4D/3D `"nearest"` exact bit-preserving view replication at `0 ULP` across all finite FP16 magnitudes incl. `|x| > 32768` &amp; subnormals for power-of-two scales/`sizes`, and `"linear"` `2×` edge-padded dyadic Q15.16 phase-conv across `half_pixel`/`pytorch_half_pixel`/`asymmetric`, spec-ignored `cubic_coeff_a`/`extrapolation_value` &amp; empty `[0]` `roi`), `Flatten` (`[1, C, 1, 1] → [1, C]`), `Reshape` (opset ≥ 5, 4D/3D/2D + non-32-aligned W flatten + row↔channel bridges), `Transpose` (incl. proved chunked 3D/4D `> 128` + 5D QKV view-chain collapsing), `Slice` (opset ≥ 10), `Split` (multi-output, equal &amp; explicit `split` sizes, rank-5 view collapsing), `Unsqueeze`, `Squeeze`, `Concat` (general normalized axis + 3D `H=1` + static-const operands), `Expand` (runtime FP16 broadcast &amp; static `INT64`), activation `Gather` (scalar CLS &amp; 1D indices, disjoint from palettized `Gather`), `Pad` (opset ≥ 11, `"constant"` &amp; `"reflect"` modes at `0 ULP` across all finite normal &amp; subnormal FP16 values, 4D/3D, zero-task all-zero alias &amp; DMA-aligned W/H/C) |
| **Compile-Time Shape &amp; Const Graph** | `Constant` (FP16, `INT64`, `FLOAT32`), `Shape` (incl. opset ≥ 15 `start`/`end`), `Identity` (runtime, const, `INT64`, `FLOAT32`, 5D views), extended `Cast` (`FLOAT32 → FP16`, `FP16 → FP16`, `INT64 → INT64`), `ConstantOfShape` (explicit &amp; default `FLOAT32 0.0f`), static `INT64` shape-graph ops (`Gather`, `Slice`, `Unsqueeze`, `Squeeze`, `Reshape`, `Concat`, `Add`, `Sub`, `Mul`, `Div`, `Expand`), and zero-`Float` compile-time FP16 constant folding |
| **Large-Graph Scaling &amp; Servers** | `--placement auto\|l2\|dram`, `--strip-height off\|auto\|N` (2 MiB rolling L2 H-strips), `--allow-w-strip` (W-strips), `--partition off\|auto\|N` (DAG chaining with bundled `constants.bin`, lifted `> 3` runtime inputs via `input_packed` packing, multi-output packing, and `ane_hx_dma_tile` broadcast-DMA compliance), `--spatial-tile off\|GyxGx` (2D windowed tiling, including verified crop/stitch in `compile-server-elf`), automatic SOK channel splits, plus `compile-server-elf` (`VaneServer`) &amp; `compile-llm-server` (`LlmServer`) static AArch64 ELF64 executables |

### Verified End-to-End ONNX Models &amp; Examples

- **Pretrained Autoregressive LLMs (`Qwen3-0.6B/1.7B`, `Qwen2.5-0.5B-Instruct`, `SmolLM2-135M-Instruct`, [`scripts/export_llm_decoder.py`](scripts/export_llm_decoder.py) with `--server-elf`):**
  - Exported directly to verified static AArch64 `LlmServer` ELF64 + 16 KiB-aligned weights bundles via `vane compile-llm-server` and driven by [`pkg/vaneserver/`](pkg/vaneserver/) (`StartLlm` + Top-K sampler).
  - **`Qwen3-0.6B` &amp; `Qwen3-1.7B`:** Dense `qwen3` exporter (`q_norm`/`k_norm` per-head RMSNorm, power-of-two `--qk-norm-prescale` and `--ffn-down-prescale`, `--mask-value -10000`), verified on M4 Air (`h16`, `int8`, `ctx=512`, `W=32` prefill) at `cos >= 0.998` vs. HF FP32 (`7.21–8.81 tok/s` on 0.6B, `5.34–6.04 tok/s` on 1.7B), and on **Mac Studio M5 Max (`T6050 / J775c`, `h17`, ABI v3)** for **`Qwen3-1.7B` `int8`** (`62 chains / 10,795 tasks / 2,994.09 MiB` HWX 100% resident with 0 swaps: `0 ULP` vs. `vane sim-hwx` across 4/4 real-weight chains, **`17.53–18.29 tok/s`** greedy decode, `66.15–69.18 ms` 32-token prefill, 0 kernel warnings).
  - **`Qwen2.5-0.5B-Instruct` (Mixed-Precision `int8`/`int4` &amp; Full-`int8`):** Full 24-layer Qwen2.5 (`D=896, H_q=14, H_kv=2, d_h=64, MLP=4864, vocab=151,936, ctx_len=512, prefill_len=32`): 100%-resident mixed-precision (`360.38 MiB` resident decode+norm+lm_head HWX, `54 chains / 7,516 H17 tasks`) runs at **`23.59–26.59 tok/s`** decode and **`864.5–879.4 tok/s`** pure ANE prefill on **MacBook Neo (`h17`)** (`0 ULP` vs. `vane sim-hwx`, `0` kernel warnings), and **`41.2–44.6 tok/s`** (median **`43.6 tok/s`**, `22.5 ms` 32-token prefill) on **M5 Max (`T6050`, `h17`)**; full-`int8` (`818.98 MiB` HWX, `cos = 0.999558`, exact 5/5 Top-5 vs. FP32) runs 100% resident at **`38.7–40.0 tok/s`** (`23.3 ms` 32-token prefill) on **M5 Max**.
  - **`SmolLM2-135M-Instruct`:** Full 30-layer `int8` Llama-family LLM (`37 chains / 51 stages / 7,283 H17 tasks`, `234.58 MiB` HWX, 100% resident on **MacBook Neo `h17`**): `0 ULP` vs. `vane sim-hwx`, **`1,161.2 tok/s`** 32-token prefill (`27.56 ms`), **`48.08–50.96 tok/s`** greedy decode, 0 kernel warnings.

- **Pretrained Neural TTS (`Kokoro-82M-v1.0`, Apache-2.0, [`scripts/export_kokoro.py`](scripts/export_kokoro.py)):**
  - Full ANE-eligible backbone of **`onnx-community/Kokoro-82M-v1.0-ONNX`** (`69.78M` pretrained FP16 parameters / >99% of MACs across **57 opset-20 FP16 chains**, 274 stages / 25,206 H17 tasks, `267.45 MiB` HWX + `10.75 MiB` `constants.bin`, 274/274 `vane validate --check-tasks` PASS; 7/7 representative chains also PASS on `h16`).
  - Verified live on **MacBook Neo (`h17`, ABI v3)** across all **57/57 chains / 73/73 outputs (`0/65,287,040 B` diffs, literal `0 ULP` vs. `vane sim-hwx`, `2,280/2,280` repeatable runs, 0 kernel warnings)**: 24 kHz waveform matches FP32 ONNX to **`cos = 0.999865`, `SNR = 35.43 dB`** (50-chain vocoder) and **`cos = 0.999821`, `SNR = 34.21 dB`** (full 55-chain acoustic + vocoder). Also `0 ULP` across all 57 chains on **M5 Max (`T6050 / J714c`)** (`171.78 ms` sum of 50 vocoder chain medians for `1.20 s` audio).

- **Pretrained Multilingual Speech-to-Text ASR (`Parakeet-TDT-0.6B-v3`, `Whisper-Large-v3-Turbo`, `Whisper-Tiny`/`Base`, `Moonshine-Tiny`/`Base`, [`scripts/export_parakeet.py`](scripts/export_parakeet.py), [`scripts/export_whisper.py`](scripts/export_whisper.py), [`scripts/export_moonshine.py`](scripts/export_moonshine.py) — all supporting `--server-elf`):**
  - **`Parakeet-TDT-0.6B-v3` (`618M`, Full-FP16 100% Resident):** 24-layer FastConformer + 2-layer LSTM TDT transducer (`27 chains / 27 stages / 5,139 H17 tasks`, `1,140.11 MiB` HWX), `0 ULP` vs. `vane sim-hwx` across 5/5 real-weight full-`T=160` chains (`0/1,589,632 B` diffs, 65/65 deterministic runs) on **MacBook Neo (`h17`)**, transcribing English/French/German/Spanish at **`268.3–318.4 tok/s` (`17.25–21.21×` realtime)** with **`205/205` (100%) exact token match vs. FP32** and 0 kernel warnings.
  - **`Whisper-Large-v3-Turbo` (`809M`, Full-FP16):** `41 chains / 169 stages / 10,859 H17 tasks`, `1,553.25 MiB` HWX; `0 ULP` across 8/8 real-weight chains (`0/40,617,792 B` diffs, 40/40 runs) on **MacBook Neo (`h17`)**, live English/French/Japanese transcription at **`9.57–9.91 tok/s` (`1.73–2.08×` realtime 30s)** with exact token parity vs. FP32.
  - **`Moonshine-Tiny` &amp; `Moonshine-Base` (Full-FP16 100% Resident):** `13 chains / 1,761 H17 tasks` (`53.09 MiB` HWX) &amp; `16 chains / 2,365 H17 tasks` (`119.40 MiB` HWX); `0 ULP` across 12/12 real-weight chains (`0/15,620,096 B` diffs, 60/60 runs) on **MacBook Neo (`h17`)**, **`27.2–36.2×` realtime** (Tiny) and **`11.4–16.9×` realtime** (Base).
  - **`Whisper-Tiny` &amp; `Whisper-Base` (Full-FP16):** `13 chains / 1,677 H17 tasks` &amp; `16 chains / 2,476 H17 tasks`; `0 ULP` across 10/10 real-weight chains (`0/35,236,864 B` diffs) on **MacBook Neo (`h17`)**, **`26.5–32.7×` realtime** (Tiny) and **`14.9–20.5×` realtime** (Base, verbatim token match vs. FP32).

- **Pretrained Vision, Segmentation &amp; Face Tracking (`DeiT-Tiny`, `MediaPipe Selfie Segmentation`, `MediaPipe 478-Point 3D Face Landmarker`, [`scripts/export_deit_tiny.py`](scripts/export_deit_tiny.py), [`scripts/export_selfie_segmentation.py`](scripts/export_selfie_segmentation.py), [`scripts/export_face_landmarker.py`](scripts/export_face_landmarker.py)):**
  - **MediaPipe Selfie Segmentation 256×256 UNet:** Compiled directly with zero graph rewrites to **1 stage / 115 H17 tasks** (`319.8 KiB` HWX, 100% L2 resident; H16 also PASS); live on **MacBook Neo (`h17`)** at `0/131,072 B` diffs vs. `vane sim-hwx`, **`IoU = 0.999854–0.999972`**, peak **`0.485 ms` (`2,064 FPS`)**.
  - **MediaPipe 478-Point 3D Face Landmarker:** Compiled directly with zero graph rewrites to **9 stages / 501 H17 tasks** (`2.85 MiB` HWX; H16 also PASS); live on **MacBook Neo (`h17`)** at `0/3,008 B` diffs vs. `vane sim-hwx`, **`cos = 1.000000`**, `mean_2d = 0.037–0.059 px`, **`5.07–5.31 ms` median (`188–197 FPS`)**.
  - **DeiT-Tiny (`deit_tiny_patch16_224`):** Verified both in raw unmodified tokens-first layout (`13 stages / 1,730 H17 tasks`, `0 ULP`, `cos = 0.999975`, `6.02–6.08 ms` on **M5 Air `h17`**) and channels-first layout across **FP16, `int8`, `int4`, `pal4`, `pal8`** (`0 ULP`, `3.51–3.73 ms` on M5 Air; `2.93 ms` FP16 on **M5 Max**), alongside standalone 0-ULP H17 probes covering `uint8`, `uint4`, `pal1`, `pal2`, and `pal6` (all 9 hardware weight formats live-verified).
  - **Pretrained ImageNet-1K CNNs (BN-folded FP16):** MobileNetV2-1.0, ResNet-18, ResNet-50, MobileNetV3-Small, MobileNetV3-Large, GoogLeNet, and SqueezeNet 1.1 — all 7/7 verified `0 ULP` vs. `vane sim-hwx` on live M5 Air (`h17`) in [`Vane/Spec/EVIDENCE.md`](Vane/Spec/EVIDENCE.md).

- **Pinned CI fixtures ([`tests/models/`](tests/models/)) &amp; 2D Dynamic `Gemm` ([`examples/courtyard`](examples/courtyard/README.md)):**
  - `relu_fp16.onnx`, `dncnn20_fp16.onnx`, `mobilenetv2_compact_fp16.onnx`, `resnet18_compact_fp16.onnx`, `mobilenet_v3_compact_fp16.onnx`, and `inception_compact_fp16.onnx` — verified `0 ULP` across `evalOnnxBytes`, `sim-hwx`, `ort-diff`, live M5 Air (`h17`), and live M5 Max (`T6050`, `0.13–0.22 ms` median) silicon (`relu_fp16` and `dncnn20_fp16` also verified on M4 Air `h16`).
  - [`examples/courtyard`](examples/courtyard/README.md): `[12, 96] @ [96, 4096]` (`alpha = 0.03125`) dynamic `Gemm` compiled via `vane compile-onnx` and verified `0 ULP` on live M5 Air (`h17`).

## CLI Reference

<details>
<summary><strong>Full <code>vane</code> CLI commands, Lean projection-hint API, Go packages &amp; non-Nix build</strong></summary>

### `vane` (Lean 4 Compiler, ELF64 Emitter, Verifier &amp; Simulator)

```bash
# Compile a self-contained static-shape FP16/quantized ONNX model to a sealed .hwx chain bundle
vane compile-onnx --target <h16|h17> --model <path> [--placement auto|l2|dram] \
                  [--strip-height <off|auto|N>] [--partition <off|auto|N>] \
                  [--spatial-tile <off|GyxGx>] [--allow-w-strip] \
                  [--emit-sections] --out-dir <dir>

# Compile an ONNX model (single-stage, --partition DAG, or --spatial-tile) to a verified
# standalone static AArch64 Linux ELF64 VaneServer executable
vane compile-server-elf [<model.onnx> | --model <path>] (--out|-o) <binary> [--target <h17|h16>] \
                        [--placement auto|l2|dram] [--strip-height <off|auto|N>] \
                        [--partition <off|auto|N>] [--spatial-tile <off|GyxGx>] \
                        [--allow-w-strip] [--json]

# Compile an autoregressive LLM manifest + ONNX chunks to a verified static AArch64 Linux ELF64
# LlmServer executable + 16 KiB-aligned external weights bundle
vane compile-llm-server --manifest <onnx_manifest.json> --out-elf <path> --out-bundle <path> \
                        [--max-slots 4] [--top-k 64] [--max-prefill-tokens N] [--jobs 4] [--json]

# Re-verify HWX container, LOAD sections, and whole-program S1–S5 safety
vane validate --hwx <path> [--check-tasks]

# Simulate a compiled HWX program bit-exactly against Vane/Spec/Machine.lean
vane sim-hwx --hwx <program.hwx> --input <input.bin> [--input <input2.bin>] --out <out.bin>

# Compare strided FP16 actual vs. expected output surfaces described by manifest.json
vane compare-surface --manifest <path> --actual <path> --expected <path> \
                     [--atol 1e-3] [--rtol 1e-3] [--max-ulp N] [--json]
```

### Reuse a Verified Projection Schedule in Lean

Keep an ONNX model in memory and update its named initializers for each layer.
Use ordinary ONNX tensors, including packed INT4 data and unshifted FP16
scales. The frontend resolves names, applies graph rewrites and normalizes
scales on every call. It parses protobuf only when loading a serialized model.

```lean
import Vane.Frontend.Lower

open Vane.Frontend.Onnx Vane.Frontend.Lower Vane.UnifiedChain

def compileLayers (seed : OnnxModel) (layers : Array OnnxModel)
    (opts : Vane.Spec.CompileOnnxOpts) : Except String (Array VerifiedUnifiedChain) := do
  let first ← compileOnnxModel seed opts
  let hint := Vane.WeightTemplate.prepare? first
  layers.mapM fun model => compileOnnxModel model opts hint
```

A compatible hint reuses the task stream, tiling and buffer placements of a
single-stage DAG. Each convolution must be a bias-free dense 1×1 projection
with signed INT8 or INT4 per-channel weights and no explicit zero points.
Only codes and scale values can change. A different target, topology or scale
exponent, a register-scale tail, or a failed patch or seal selects ordinary
compilation. Unsupported seeds yield `none`. Invalid models still fail.

`Vane.Proofs.E2E.compileOnnxModel_e2e_sound` relates the returned chain to the
current ONNX graph for every hint. The serialized entrypoint uses the same
theorem after parsing. Both paths check the emitted bytes against the current
program, including task safety and donation constraints.

### Go Packages (`pkg/vaneserver` &amp; `pkg/fp16`)

Zero-dependency (`CGO_ENABLED=0`) Go packages for probing Linux `accel/ane` ABI v3 devices (`vaneserver.ProbeDevice`, `vaneserver.ProbeDevices`), driving verified static `VaneServer` and `LlmServer` ELF64 workers (`vaneserver.Open`, `vaneserver.OpenWithMetaFile`, `vaneserver.OpenWithWeights`, `vaneserver.StartLlm`, plus Top-K sampling via `vaneserver.Greedy` / `vaneserver.Sample`), and converting/canonicalizing IEEE-754 binary16 tensors (`pkg/fp16`).

### Building Inside `nix develop` (or with Prebuilt `arm64-semantics`)

`nix develop` provides Lean 4 wired with prebuilt `arm64-semantics` (`AsmCore` + `Arm64`) and `ProofLib` solver cores plus Go. Run individual checks directly:

```bash
lake build && lake exe vane-test
LEAN_PATH=.lake/build/lib/lean lake exe vane-audit --selftest
LEAN_PATH=.lake/build/lib/lean lake exe vane-audit --root .
LEAN_PATH=.lake/build/lib/lean lake exe vane-audit --tcb-and-pins --root .
sha256sum -c spec-pins.sha256
LEAN_PATH=.lake/build/lib/lean leanchecker Vane Vane.Proofs Main Arm64
lake shake Vane Vane.Proofs Main && lake shake Test.Main && lake shake Test.Audit
VANE_BIN=.lake/build/bin/vane go test -race -v ./...
python3 tests/ort_diff_test.py --vane .lake/build/bin/vane --repo-root .
```

</details>

## Examples

- [Courtyard relighting](examples/courtyard/README.md) compares Vulkan and H17 producers for a shared lighting workload compiled via `vane compile-onnx` (2D dynamic `Gemm` `[12, 96] @ [96, 4096]`).

## Repository Map

| Path | Role |
| --- | --- |
| [`Vane/Spec/`](Vane/Spec/) | Frozen bit-exact ANE machine semantics (`Machine.lean`, `ConcurrentMachine.lean`), whole-graph FP16 ONNX semantics (`OnnxGraphSem.lean`, `CoreFp16Sem.lean`), Linux `accel/ane` &amp; `arm64-semantics` process/server specs (`Drivers/AneH17.lean`, `VaneMachine.lean`, `VaneServer.lean`, `LlmServer.lean`), frozen top-level contract (`FrozenE2E.lean`), and silicon [`EVIDENCE.md`](Vane/Spec/EVIDENCE.md) (105 rows) |
| [`Vane/Verify.lean`](Vane/Verify.lean) | Independent static safety verifier (`Vane.Verify` + frozen 5-module TCB: `Binary`, `TaskStream`, `Hwx`, `Register`, `Reach`) for S1–S5 bounds, tiling, and hazard freedom |
| [`Vane/Frontend/`](Vane/Frontend/) | Self-contained Lean 4 ONNX protobuf parser (`Onnx.lean`) and E2E-verified lowering (`Lower.lean`) |
| [`Vane/Elf/`](Vane/Elf/) | Pure-Lean static `aarch64-linux` ELF64 emitters (`AArch64Emit.lean`, `Elf64Emit.lean`, `ServerEmit.lean`, `SpatialServerEmit.lean`, `LlmBundle.lean`, `LlmServerAsm.lean`, `LlmServerEmit.lean`) for verified `VaneServer` (`vane compile-server-elf`) and `LlmServer` (`vane compile-llm-server`) binaries |
| [`Vane/Proofs/`](Vane/Proofs/) | Kernel-checked soundness proofs: ONNX → HWX (`E2E.lean`) and whole-process static AArch64 ELF64 proofs (`Elf/ServerE2E.lean`, `Elf/SpatialServerE2E.lean`, `Elf/LlmServerE2E.lean`), 0 `sorry`, standard axioms only |
| [`Vane/Cli/Emit.lean`](Vane/Cli/Emit.lean) | Sole authorized disk writer exporting exactly 3 sealed writers (`writeVerifiedUnifiedChain`, `writeVerifiedElf`, `writeVerifiedLlmServer`) over private-`mk` tokens (checked by `vane-audit`) |
| [`Vane/Cli/Inspect.lean`](Vane/Cli/Inspect.lean) | Pure-Lean HWX validation, bit-exact simulation, and strided FP16 surface comparison (`vane validate`, `vane sim-hwx`, `vane compare-surface`) |
| [`pkg/vaneserver/`](pkg/vaneserver/) &amp; [`pkg/fp16/`](pkg/fp16/) | Public zero-dependency (`CGO_ENABLED=0`) Go host client for verified static `VaneServer` / `LlmServer` ELF64 workers (`Open`, `StartLlm`, `SHM_SLOT` fd 3, external weights fd 4, Top-K sampler), Linux `accel/ane` device probing (`ProbeDevice`, `ProbeDevices`), and IEEE-754 FP16 conversion |
| [`scripts/`](scripts/) | Offline verified ONNX and `--server-elf` exporters ([`export_llm_decoder.py`](scripts/export_llm_decoder.py), [`export_kokoro.py`](scripts/export_kokoro.py), [`export_parakeet.py`](scripts/export_parakeet.py), [`export_whisper.py`](scripts/export_whisper.py), [`export_moonshine.py`](scripts/export_moonshine.py), [`export_deit_tiny.py`](scripts/export_deit_tiny.py), [`export_selfie_segmentation.py`](scripts/export_selfie_segmentation.py), [`export_face_landmarker.py`](scripts/export_face_landmarker.py)) |
| [`tests/models/`](tests/models/) &amp; [`tests/ort_diff_test.py`](tests/ort_diff_test.py) | 6 pinned FP16 ONNX fixtures and ONNX Runtime differential test suite (`ort-diff`) |
| [`spec-pins.sha256`](spec-pins.sha256) | SHA-256 pin table locking 55 spec, TCB, ELF, CLI, governance, ORT-diff, and model fixture files |
| [`Test/Audit.lean`](Test/Audit.lean) | Compiled `.olean` auditor (`vane-audit`): 4 gates (`proof-audit`, `boundary-audit`, `repo-pins`, `dead-code`), 6 pinned E2E/sealing closure hashes, TCB/ProofLib/ONNX-seal/CLI-emit/loop guards, and `spec-pins.sha256` + `EVIDENCE.md` verification |

See [VerifyRoadmap.md](VerifyRoadmap.md) for the v3 end-to-end verification architecture and completed milestones, [ROADMAP.md](ROADMAP.md) for broader project history and upcoming work, and [AGENTS.md](AGENTS.md) for contributor &amp; CI guidelines. Licensed under [MIT](LICENSE).
