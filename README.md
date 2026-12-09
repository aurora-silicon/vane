# vane

A Lean 4 compiler, static safety verifier, and formally verified translation-validation stack targeting Neural Engine (ANE) hardware on Linux via the `accel/ane` kernel driver, paired with a zero-dependency Go device runner and reference harness.

## Goals

- **Hardware-verified compilation:** Emit ANE task descriptors and HWX program containers from an explicit, width-checked machine register model verified directly on Linux hardware (default kernel command line, no extra kernel parameters).
- **Safety by construction:** Statically verify bitfield bounds, tiling legality, 2 MiB L2 SRAM footprints, PE anti-hang channel strides, `[DL]` PE direct-write rules, 128-byte LUT table invariants, kernel chunk-slot limits and carry-over clearing, alignment, DMA surface/scratch extents, and whole-program multi-task hazard freedom (S1–S5) before emitting binaries.
- **Bit-exact formal verification:** Prove end-to-end equivalence from CoreIR graphs through lowering, multi-task synchronization, spatial H/W-strip splitting, and buffer donation to concurrent HWX execution against a bit-exact machine semantics (`Vane/Spec/Machine.lean`), audited with zero `sorry`/custom axioms.
- **Reproducible on-device testing:** Every supported operator ships with independent float64, Q15.16, RNA16, and 128-byte LUT reference models, a Lean bit-exact simulator (`vane sim-hwx`), and a static Linux `arm64` device runner (`vane-runner`).

## Formal Verification & Silicon Evidence

`vane` uses a two-layer verification architecture:

1. **Frozen Static Safety Verifier (TCB):** `Vane/Verify.lean` is an independent static safety verifier whose import closure is pinned by `lean-guard tcb` to five low-level modules (`Vane.Binary`, `Vane.TaskStream`, `Vane.Hwx`, `Vane.Register`, `Vane.Reach`). Every emitted HWX binary is verified before output for register/tiling legality, L2/DRAM bounds, and multi-task synchronization hazard freedom.
2. **Bit-Exact Machine Semantics & Unconditional Verified Translation Validation:** `Vane/Spec/Machine.lean` defines a bit-exact zero-`Float` machine model covering fp16 PE ops (including `elemUnary .scalarDiv`, composite `elemUnary .log` / `.softplus`, runtime & constant-operand 2D/3D/4D `elemBinary` including `div`, and `const_anchor` + arbitrary-width materialized 4D constants including `W > 128` via W-chunking), Q15.16 `kh×kw` NE convolutions (4D dense & depthwise, plus 2D `[1, Cin] → [1, Cout]` `1×1` dense `Linear`/`Gemm`), **native quantized & palettized NE convolutions** across all 9 hardware formats (`int8`, `uint8`, `int4`, `uint4`, `pal1`, `pal2`, `pal4`, `pal6`, `pal8`; `1×1` and `3×3` dense stride-1, 2D linear, per-tensor & per-channel scales with `scalePexp`, signed & unsigned zero points, exact zero-`Float` `biasShift` bias folding including SOK channel-split global `biasShift` pinning, optional ReLU or fused 128-byte NE LUT — any unshifted LUT including pre-scaled `exp`/`scaled_tanh` for `pal1..pal8`, and any unscaled unshifted LUT such as `gelu`/`silu`/`sigmoid`/`tanh`/`relu6` for `int8`/`uint8`/`int4`/`uint4` — H-strip & W-strip splitting, and `compile-onnx --quantize <fmt>`), general 128-byte NE LUTs (with pre-scaling and input shift), 4D PE/NE pooling, PE/NE reductions (4D, 3D axis 2, and 2D axis 1), general 2D/3D/4D NE views (cross-rank `reshape` including zero-copy physical no-op elision whenever `outDims == inDims` such as `[1, C] ↔ [1, C, 1, 1]` and `[H, M, K] ↔ [1, H*M, 1, K]`, identity `transpose` on 2D/3D/4D, 3D `transpose [0, 2, 1]` for `H = 1` and `H > 1`, 4D `transpose` including oversized `planTransposeScratch` + trailing `neAct .copy` output materialization when reached via physical no-op views — a direct graph-output oversized transpose still fails closed in `LayoutSelect`, full-span no-op `slice`, 2D/3D/4D `slice` with strided C/H, 3D axis 0 head slice, 32-element / 64B-aligned W start, and W step = 1, and 2D/3D/4D `concat` including 2D axis 1 and 3D/4D W-concat with prefix widths multiples of 32 and unrestricted trailing width; `slice4D` and `hwConcat` nodes are excluded from H/W-strip lowering), and native 3D `[H, M, K]` plus batched/head-stacked 4D NE matmul. Every compilation path (`compile-onnx`, `compile-graph`, and all single-op `compile-*` commands) is unconditionally fail-closed verified through `lowerCoreToAne` + `compileAneProgram`. Every spec file under `Vane/Spec/`, `Vane/Lut.lean`, and `Vane/IR/{Graph,Semantics,Validate}.lean` is SHA-256 pinned in `spec-pins.sha256` (`lean-guard pins`), and `vane-audit` + `leanchecker` + `lean-guard` verify that all proofs in `Vane.Proofs` replay cleanly through the Lean kernel using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with 51 pinned transitive closure digests (`requiredClosureHashes`, including the `evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs` extension bridge theorem).
   - **Verified lowering scope & hardware division / transcendental / quantization semantics:**
     - *Unconditional fail-closed verification:* Every compilation path runs fail-closed translation validation (`validateCoreToAne` + `finalizeAneCompile`), rejecting any graph outside the formally verified fp16 DAG subset. When raw graph inputs feed views (`reshape`, `transpose`, `slice4D`, `hwConcat`) or `cSlice`/`cConcat`/`pack_out`, soundness holds bit-exactly under `EnvNeNorm` / `MultiDagInputsNeNorm` (all fp16 values except `-0.0` and NaN), with zero precondition weakening for graphs whose views consume already-normalized values.
     - *Quantized ONNX boundary (`compile-onnx --quantize <int8|int4|pal4|pal2>`):* For `compile-onnx --quantize <int8|int4|pal4|pal2>`, the formal 0-ULP bit-exact guarantee is relative to the **post-quantization CoreIR graph** (`evalCoreFp16Outputs`): `Float` weight quantization, k-means palette fitting, and hardware `(scalePexp, storedScales)` materialization occur in the frontend before the verified CoreIR-to-HWX boundary.
     - *Division semantics:* For `CoreOp.elemBinary .div` (runtime `a / b`, `c / x`, and constant `x / c`), "0-ULP bit-exact" is with respect to Vane's hardware inverse-LUT semantics `peF16Binary .mul a (invLut b)` in `Vane/Spec/CoreFp16Sem.lean` (which differs from IEEE-754 fp16 division on `1 / (-0.0)`, `0 / 0`, `Inf / Inf`, and up to 3 ULP in the reciprocal vs exact fp16), whereas `CoreOp.elemUnary (.scalarDiv c)` uses `PeOp.scalarDiv`'s exact fp16 reciprocal.
     - *Composite `log` / `softplus` semantics:* `CoreOp.elemUnary .log` and `.softplus` are verified bit-exact against the ANE LUT+PE lowering (`log2(x) * ln2` and `log2(exp(x) + 1) * ln2` with `ln2 = 0x398c`); note that `exp` saturates for `x >= ~11.25` (yielding `45440` / `0x798c` after `log2 * ln2`) and `log` yields `±45440` on `<= 0`, `±Inf`, or `NaN` rather than IEEE `-Inf` / `NaN`.
   - **Two-tier verified fusion guarantee (`Vane/Spec/FrozenFusion.lean`):**
     - *Post-fusion `coreFp16Sem → HWX` (0-ULP bit-exact for ALL compiled graphs):* Every compiled graph (whether fused — including 3D `Transpose [0, 2, 1] + MatMul` graphs folded by `fuseMatmulTransposeLoop` — or compiled with `--no-fuse`) is formally verified 0-ULP bit-identical from its post-fusion CoreIR graph to concurrent HWX execution (`e2e_strict_verified_concurrent_sound` / `S_e2e_strict_verified_core_direct_concurrent`).
     - *Pre-fusion `coreFp16Sem → HWX` (0-ULP bit-exact for bit-exact L1 fusions):* For the modelled pass chain `fuseConvActCore → fuseMatmulTransposeLoop → dce → viewSimplify` (not the full `runStandardPipeline` / `highFuse` / `coreFuse` pipeline), `Conv + Act` with `isBitExactConvAct` (ReLU, all 8 PWL LUTs, and unshifted general LUTs with `preScale = 1.0` or finite normalized `|preScale| ≥ 1.0`) and bounded true-4D `MatMul + Transpose [0, 1, 3, 2]` (`GraphBitExactMatmul4D`) compose directly into the end-to-end pre-fusion concurrent HWX theorem (`S_e2e_strict_verified_fused_concurrent`). `fuseMatmulTransposeLoop`'s 3D `[0, 2, 1]` fold is covered by the post-fusion strict theorem (`e2e_strict_verified_concurrent_sound`) rather than `GraphBitExactMatmul4D`, because folding a 3D RHS transpose into `trB = true` introduces `neNorm` on NaN inputs.
     - *Value-changing / NaN-sensitive L1 fusions:* `Conv + BatchNorm` (f64 affine folding), `Conv + Add(channel bias)`, `x * Sigmoid(x) → SiLU`, `MatMul + scalar Mul/Div`, shifted-LUT `Conv + Act`, and 3D `MatMul + Transpose [0, 2, 1]` (whose `trB = true` fold adds `neNorm` on NaN inputs) unconditionally preserve `WellFormed` while intentionally altering intermediate fp16 rounding or NaN normalization vs unfused fp16; `Conv + Add(channel bias)`, `x * Sigmoid(x) → SiLU`, `MatMul + Transpose`, and `Conv + Gelu` satisfy exact rational (`Rat`) algebraic soundness unconditionally, while `MatMul + scalar Mul/Div` and `Conv + BatchNorm` satisfy exact rational (`Rat`) algebraic soundness under exact-rational parameter hypotheses (`GraphExactMatmulScales` / `GraphExactBnFolds`, e.g. when `var + eps` is a rational square and folded fp16 scale / Float64 affine parameters are exact rationals, backed by concrete kernel-checked firing witnesses in `S_fusion_concrete_firing_witnesses`). Pass `--no-fuse` to disable all L1 fusions.
3. **Hardware Evidence:** `Vane/Spec/EVIDENCE.md` (pinned to the SHA-256 of `Vane/Spec/Machine.lean` via `lean-guard evidence`) records byte-identical comparisons between `vane sim-hwx` and real Linux `accel/ane` hardware runs on Apple M4 Air (H16) and M5 Air (H17) across PE, NE activation/LUT, `kh×kw` convolution, pooling, reductions, views, matmul, SDPA, Transformer blocks, H/W-strips, SOK channel splits, and multi-output DAGs.

## Examples

- [Courtyard relighting](examples/courtyard/README.md) compares Vulkan and H17 producers for a shared lighting workload.

## Building & Testing

### Lean 4 Compiler, Verifier & Proof Audit

```bash
lake build
lake exe vane-test
LEAN_PATH=.lake/build/lib/lean lake exe vane-audit
LEAN_PATH=.lake/build/lib/lean leanchecker Vane Vane.Proofs
go run ./cmd/lean-guard selftest && go run ./cmd/lean-guard forbidden . && \
  go run ./cmd/lean-guard tcb . && go run ./cmd/lean-guard pins . && go run ./cmd/lean-guard evidence .
```

### Go Device Runner & Reference Harness

```bash
go test -race -v ./...
CGO_ENABLED=0 GOOS=linux GOARCH=arm64 go build -o vane-runner ./cmd/vane-runner
```

### Nix Flake

```bash
nix build .#vane
nix build .#vane-runner
nix build .#vane-runner-arm64
nix flake check   # Lean tests, proof/axiom audit, leanchecker, verifier TCB/pins/evidence gates, gofmt/vet, go test -race
```

## CLI Quick Reference

### `vane` (Lean 4 Compiler, Static Verifier & Simulator)

```bash
# Compile a single-task fp16/quantized 1x1 convolution with optional ReLU or fused 128-byte LUT activation
vane compile-conv1x1 \
  --target h17 \
  --h 16 --w 32 --cin 64 --cout 64 \
  --weights weights.bin \
  --bias bias.bin \
  --act gelu \
  --out-dir out1x1/

# Compile a single-task fp16/quantized dense or depthwise 3x3 convolution (stride 1 or 2, same or valid)
vane compile-conv3x3 \
  --target h17 \
  --mode dense \
  --h 16 --w 32 --cin 64 --cout 64 \
  --stride 1 --pad same \
  --weights weights.bin \
  --bias bias.bin \
  --act silu \
  --out-dir out3x3/

# Compile a single-task linear projection (with optional fp16/int8/int4/pal weight formats)
vane compile-linear \
  --target h17 \
  --m 16 --k 64 --n 64 \
  --weights weights.bin \
  --bias bias.bin \
  --out-dir out_linear/

# Compile a Planar Engine (PE) 1-source unary/scalar/chain or 2-source broadcasted binary op
vane compile-pe \
  --target h17 \
  --op add \
  --h 8 --w 16 --c 4 \
  --z-h 1 --z-w 1 --z-c 4 \
  --out-dir out_pe/

# Compile a standalone Neural Engine activation (relu, copy, or any of 23 mathematically generated LUTs)
vane compile-lut \
  --target h17 \
  --act tanh \
  --h 16 --w 32 --c 8 \
  --out-dir out_lut/

# Compile a pooling op (max or avg)
vane compile-pool \
  --target h17 \
  --op max --h 16 --w 16 --c 8 \
  --kh 2 --kw 2 --sh 2 --sw 2 --pad valid \
  --out-dir out_pool/

# Compile a reduction op (sum, mean, max, min, l1, sum_square, l2, inv_sum, rsqrt_sum_square, rsqrt_mean_square)
vane compile-reduce \
  --target h17 \
  --op sum --h 8 --w 16 --c 4 --axes w \
  --out-dir out_reduce/

# Compile a view op (transpose, slice, concat, split, reshape)
vane compile-view \
  --target h17 \
  --op transpose --h 8 --w 16 --c 4 --perm 0,1,3,2 \
  --out-dir out_view/

# Compile a batched fp16 matmul (with optional --transpose-a, --transpose-b, --scale)
vane compile-matmul \
  --target h17 \
  --b 2 --m 16 --k 32 --n 16 \
  --out-dir out_matmul/

# Compile a multi-task graph DAG (unconditionally fail-closed verified)
vane compile-graph \
  --spec vec_graph/graph_resolved.json \
  --out-dir out_graph/

# Compile an ONNX model directly in Lean 4 (with optional SafeTensors weights and optional --quantize int8/int4/pal4/pal2)
vane compile-onnx \
  --target h17 \
  --model model.onnx \
  --out-dir out_onnx/

# Simulate an HWX program bit-exactly against Vane/Spec/Machine.lean
vane sim-hwx --hwx out_graph/program.hwx --input vec_graph/input0.bin --out sim_out.bin

# Validate an HWX container, LOAD sections, and whole-program S1-S5 multi-task safety
vane validate --hwx out_graph/program.hwx --sections out_graph/ --check-tasks

# Derive the 4 host-built LOAD sections from an HWX container
vane sections --hwx out3x3/program.hwx --out-dir sections/
```

### `vane-runner` (Go Device Runner & Reference Harness)

```bash
# Probe available Linux accel/ane ABI v3 devices
vane-runner probe --json

# Generate deterministic fp16 1x1 or 3x3 conv test vectors (with optional --relu or --act)
vane-runner gen-conv1x1 --h 16 --w 32 --cin 64 --cout 64 --bias --act gelu --seed 1 --out-dir vec1x1/
vane-runner gen-conv3x3 \
  --mode dense --h 16 --w 32 --cin 64 --cout 64 \
  --stride 1 --pad same --bias --act silu --seed 1 --out-dir vec3x3/

# Generate deterministic PE test vectors (1-source or 2-source with optional broadcast / --edge-values)
vane-runner gen-pe --op add --h 8 --w 16 --c 4 --z-h 1 --z-w 1 --z-c 4 --seed 1 --out-dir vec_pe/

# Generate deterministic or exhaustive (--all-fp16) standalone LUT test vectors
vane-runner gen-lut --act tanh --h 16 --w 32 --c 8 --lut-bin out_lut/lut.bin --seed 1 --out-dir vec_lut/

# Generate seeded inputs, weights/biases, graph_resolved.json, and Q15.16 + float64 expected outputs for a graph DAG
vane-runner gen-graph --spec graph.json --seed 1 --out-dir vec_graph/ --json

# Execute an HWX program on Linux accel/ane (copy mode or 16 KiB --in-place mmap mode)
# Optional repeatable --alt-input alternates a second input set on odd runs to verify multi-input determinism
vane-runner run \
  --hwx out_graph/program.hwx \
  --sections-dir out_graph/ \
  --input vec_graph/input0.bin \
  --alt-input vec_graph_alt/input0.bin \
  --output-out actual.bin \
  --runs 4

# Compare strided fp16 outputs using manifest.json geometry (works on conv, PE, LUT, and graph manifests)
vane-runner compare-surface \
  --manifest out_graph/manifest.json \
  --actual actual.bin \
  --expected vec_graph/expected_q1516.bin \
  --atol 1e-2 --rtol 1e-2 --json
```

## Status

Active Milestone 5 (`wip/v2`): multi-layer IR (`HighOp` → `CoreOp` → `AneProgram` → HWX) with direct Lean 4 ONNX/SafeTensors compilation (`compile-onnx`, `inspect-safetensors`), unconditional fail-closed translation validation across all compilation paths, spatial H-strip and W-strip splitting, SOK channel splitting, multi-output packed surfaces, and bit-exact verified lowering for native 2D `[1, C]`, 3D `[H, M, K]`, and 4D `[1, C, H, W]` logical shapes across `kh×kw` dense/depthwise convolutions (plus 2D `1×1` dense `Linear`/`Gemm`), PE ops (including `scalarDiv`, composite `.log` / `.softplus`, runtime & constant-operand 2D/3D/4D binary ops with `div`, and `const_anchor` + arbitrary-width materialized 4D constants including `W > 128`), all 25 standalone/fused NE activation ops (`copy`, `relu`, and 23 LUTs), 4D PE/NE pooling, 2D/3D/4D PE/NE reductions, softmax/LayerNorm/RMSNorm, general 2D/3D/4D views (cross-rank `reshape` with zero-copy physical no-op elision whenever `outDims == inDims`, identity `transpose` on 2D/3D/4D, 3D `transpose [0, 2, 1]`, 4D `transpose` with oversized-scratch output copy when reached via physical no-op views, full-span no-op `slice`, 2D/3D/4D `slice` with strided C/H, 3D axis 0 head slice, 32-element / 64B-aligned W start, and W step = 1, and 2D/3D/4D `concat` including 2D axis 1 and 3D/4D W-concat with prefix widths multiples of 32 and unrestricted trailing width; `slice4D` and `hwConcat` excluded from H/W-strip lowering), native 3D + batched/head-stacked 4D matmul, multi-head SDPA, and Transformer blocks — the lowered 4D ANE task classes are backed by `Vane/Spec/EVIDENCE.md` on M4 Air (H16) & M5 Air (H17), and native 2D/3D ONNX graphs were additionally smoke-tested byte-identically against `sim-hwx` on M4 Air (H16) & M5 Air (H17). Buffer donation is formally verified (`runProgramConcurrentDonated`) and its donation-synchronized HWX binaries ran byte-identically on distinct Linux ABI v3 surfaces (Linux ABI v3 does not yet expose physical input/output BO aliasing). See [ROADMAP.md](ROADMAP.md) for upcoming work.
