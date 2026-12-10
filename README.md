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
    <a href="#supported-operators">Operators</a> ·
    <a href="#cli-reference">CLI</a> ·
    <a href="ROADMAP.md">Roadmap</a>
  </p>
</div>

## Why Vane

In the age of AI slop, it is easy to ship a compiler that *looks* fast on one demo and quietly rots the moment you change a shape — silent numerical drift, wedged DMA queues, or unverified fallback paths hiding behind a flag.

**`vane` proves you don't have to pick between speed, reliability, and cutting-edge hardware:**

- **No bad results** — every op, fusion, tiling, and schedule passes a closed Lean 4 proof chain (zero `sorry`, standard axioms only) tied byte-for-byte (`0 ULP`) to real M4 (`h16`) &amp; M5 (`h17`) silicon. If it cannot be proved, it fails closed at compile time.
- **No hangs** — a frozen 5-module static safety verifier checks every bitfield, tile geometry, 2 MiB L2 SRAM footprint, DMA extent, and S1–S5 multi-task hazard before a single task ever touches `accel/ane`.
- **No ceiling on hardware utilization** — direct bare-metal HWX emission with L1 fusion, rolling 2 MiB L2 strips, 2D spatial tiling, SOK channel splits, native `int8`/`int4`/`pal1`–`pal8` quantization, and a zero-dependency Go Linux runner. No opaque runtime tax, no watered-down subset.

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

### Build & Verify (Nix)

```bash
nix flake check                            # Lean tests, proof/axiom audit, leanchecker, TCB/pins/evidence/frontend/cli-gate, Go lint & tests
nix build .#vane .#vane-runner-arm64       # Lean compiler + static Linux arm64 device runner
```

### Compile, Simulate & Validate

```bash
# Compile an ONNX model directly in Lean 4 (with optional SafeTensors weights / --quantize)
vane compile-onnx --target h17 --model model.onnx --out-dir out/

# Simulate bit-exactly against Vane/Spec/Machine.lean
vane sim-hwx --hwx out/program.hwx --input input0.bin --out sim_out.bin

# Re-verify HWX container, LOAD sections, and whole-program S1–S5 safety
vane validate --hwx out/program.hwx --sections out/ --check-tasks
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
| **Are the theorem statements real, not tautologies?** | Read the frozen top-level contracts in [`Vane/Spec/FrozenUnifiedChain.lean`](Vane/Spec/FrozenUnifiedChain.lean), [`Vane/Spec/FrozenCoreToHwx.lean`](Vane/Spec/FrozenCoreToHwx.lean), [`Vane/Spec/FrozenFusion.lean`](Vane/Spec/FrozenFusion.lean), and [`Vane/Frontend/VerifiedOp.lean`](Vane/Frontend/VerifiedOp.lean). |
| **Could a PR silently weaken a spec or theorem?** | Every spec &amp; semantic file is SHA-256 pinned in [`spec-pins.sha256`](spec-pins.sha256), and every required theorem's transitive dependency closure is SHA-256 pinned in [`Test/Audit.lean`](Test/Audit.lean). |
| **Are there hidden `sorry`s, axioms, or `native_decide`?** | [`Test/Audit.lean`](Test/Audit.lean) (`vane-audit`) checks every `Vane.*` + `Main` `.olean` constant against standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) and rejects forbidden syntax/macro/elab/`bv_decide`/`import all` escapes, while [`flake.nix`](flake.nix) replays every declaration through the independent Lean kernel (`leanchecker Vane Vane.Proofs Main`). |
| **Could the CLI bypass verification when writing `.hwx`?** | [`Vane/Cli/Emit.lean`](Vane/Cli/Emit.lean) is the sole disk writer and only accepts sealed `VerifiedUnifiedChain` / `HwxSealedChain` / `VerifiedHwx` tokens (private `mk`); [`Test/Audit.lean`](Test/Audit.lean) (`vane-audit`) pins its exact public API and rejects any other disk write or subprocess spawn in `Vane.*` + `Main`. |
| **How big is the static safety TCB?** | Inspect [`Vane/Verify.lean`](Vane/Verify.lean) — [`Test/Audit.lean`](Test/Audit.lean) (`vane-audit --tcb-and-pins`) pins its real `.olean` transitive import closure to `Init.*` plus just 5 low-level modules (`Binary`, `TaskStream`, `Hwx`, `Register`, `Reach`), and `sha256sum -c spec-pins.sha256` cross-checks all spec pins. |
| **Does `Machine.lean` actually match real M4/M5 silicon?** | Check [`Vane/Spec/Machine.lean`](Vane/Spec/Machine.lean) + [`Vane/Spec/ConcurrentMachine.lean`](Vane/Spec/ConcurrentMachine.lean) against [`Vane/Spec/EVIDENCE.md`](Vane/Spec/EVIDENCE.md) (byte-identical `sim-hwx` vs. Linux `accel/ane` runs on M4 `h16` &amp; M5 `h17`, pinned to `Machine.lean`'s SHA-256), or run `vane sim-hwx` + `vane-runner run-chain` on your own hardware. |

<details>
<summary><strong>Semantic boundaries &amp; fusion tiers</strong></summary>

- **Fail-closed verification:** Every compilation path (`compile-onnx`, `compile-graph`, and single-op `compile-*`) runs unconditional translation validation (`validateCoreToAne` + `finalizeAneCompile`). When raw graph inputs feed views (`reshape`, `transpose`, `slice4D`, `hwConcat`) or `cSlice`/`cConcat`/`pack_out`, soundness holds bit-exactly under `EnvNeNorm` / `MultiDagInputsNeNorm` (all fp16 values except `-0.0` and `NaN`).
- **Quantized ONNX boundary (`--quantize <int8|int4|pal4|pal2>`):** The 0-ULP formal guarantee is relative to the post-quantization CoreIR graph (`evalCoreFp16Outputs`); float weight quantization and k-means palette fitting happen in the frontend before the verified boundary.
- **Hardware division &amp; transcendentals:** Runtime/constant `CoreOp.elemBinary .div` is verified 0-ULP against Vane's inverse-LUT model `peF16Binary .mul a (invLut b)` in `Vane/Spec/CoreFp16Sem.lean` (vs. exact fp16 reciprocal for `elemUnary (.scalarDiv c)`). Composite `log` (`log2(x) * ln2`) and `softplus` (`log2(exp(x) + 1) * ln2`) match ANE LUT saturation behavior (`±45440` on non-positive/overflow inputs).
- **L1 fusion tiers:** Bit-exact L1 fusions (`Conv + Act` with `isBitExactConvAct`, bounded 4D `MatMul + Transpose [0, 1, 3, 2]`) compose end-to-end pre-fusion (`S_e2e_strict_verified_fused_concurrent`). Value-changing/NaN-sensitive L1 fusions (`Conv + BatchNorm`, `Conv + Add(bias)`, `SiLU`, `MatMul + scalar Mul/Div`, shifted-LUT `Conv + Act`, 3D `MatMul + Transpose [0, 2, 1]`) preserve `WellFormed` and satisfy exact rational (`Rat`) algebraic soundness (backed by kernel-checked firing witnesses). Pass `--no-fuse` to disable all L1 fusions.
- **Buffer donation:** Formally verified (`runProgramConcurrentDonated`) and validated byte-identically on distinct Linux ABI v3 surfaces (ABI v3 does not yet expose physical input/output BO aliasing).

</details>

## Supported Operators

| Category | Supported on M4 (`h16`) &amp; M5 (`h17`) |
| --- | --- |
| **Convolutions &amp; Linear** | `kh×kw` dense &amp; depthwise fp16 conv (stride 1/2, same/valid), 2D `Linear`/`Gemm`, all 9 native quantized &amp; palettized formats (`int8`, `uint8`, `int4`, `uint4`, `pal1`–`pal8`) with per-tensor/per-channel scales, zero points, exact `biasShift`, and fused ReLU or 128-byte LUT |
| **Elementwise (PE)** | 1-source unary/scalar/chain ops (`abs`, `square`, `linear`, `sadd`–`sdiv`, composite `log`/`softplus`), 2-source 2D/3D/4D broadcasted binary ops (`add`, `sub`, `rsub`, `mul`, `max`, `min`, `div`), materialized 4D constants (including `W > 128`) |
| **Activations (NE LUT)** | All 25 standalone &amp; fused NE activations: `copy`, `relu`, and 23 mathematically generated 128-byte LUTs (`gelu`, `silu`, `sigmoid`, `tanh`, `scaled_tanh`, `erf`, `elu`, `exp`, `exp2`, `log2`, `sqrt`, `rsqrt`, `inverse`, `relu6`, `clip`, …) |
| **Pooling, Reduction &amp; Norm** | 4D PE/NE `max`/`avg` pooling, 2D/3D/4D PE/NE reductions (`sum`, `mean`, `max`, `min`, `l1`, `sum_square`, `l2`, `inv_sum`, `rsqrt_sum_square`, `rsqrt_mean_square`), `Softmax`, `LayerNorm`, `RMSNorm` |
| **Views &amp; Attention** | 2D/3D/4D `reshape` (zero-copy no-op elision), `transpose`, `slice`, `concat`, `split`, native 3D `[H, M, K]` &amp; batched 4D `matmul`, multi-head SDPA, full Transformer blocks |
| **Large-Graph Scaling** | Spatial H-strip &amp; W-strip splitting (2 MiB rolling L2), SOK channel splitting (`Cout > 512`), multi-output packed surfaces, `--partition` DAG chaining, `--spatial-tile` 2D windowed tiling |

## CLI Reference

<details>
<summary><strong>Full <code>vane</code> &amp; <code>vane-runner</code> commands, plus non-Nix build</strong></summary>

### `vane` (Lean 4 Compiler, Verifier &amp; Simulator)

```bash
# Single-op compilers (fp16 or --weight-format int8|uint8|int4|uint4|pal1..pal8)
vane compile-conv1x1 --target h17 --h 16 --w 32 --cin 64 --cout 64 --weights w.bin --bias b.bin --act gelu --out-dir out/
vane compile-conv3x3 --target h17 --mode dense --h 16 --w 32 --cin 64 --cout 64 --stride 1 --pad same --weights w.bin --bias b.bin --act silu --out-dir out/
vane compile-linear  --target h17 --m 16 --k 64 --n 64 --weights w.bin --bias b.bin --out-dir out/
vane compile-pe      --target h17 --op add --h 8 --w 16 --c 4 --z-h 1 --z-w 1 --z-c 4 --out-dir out/
vane compile-lut     --target h17 --act tanh --h 16 --w 32 --c 8 --out-dir out/
vane compile-pool    --target h17 --op max --h 16 --w 16 --c 8 --kh 2 --kw 2 --sh 2 --sw 2 --pad valid --out-dir out/
vane compile-reduce  --target h17 --op sum --h 8 --w 16 --c 4 --axes w --out-dir out/
vane compile-view    --target h17 --op transpose --h 8 --w 16 --c 4 --perm 0,1,3,2 --out-dir out/
vane compile-matmul  --target h17 --b 2 --m 16 --k 32 --n 16 --out-dir out/

# Graph & ONNX compilation (unconditionally fail-closed verified)
vane compile-graph --spec vec_graph/graph_resolved.json --out-dir out_graph/
vane compile-onnx  --target h17 --model model.onnx [--safetensors weights.safetensors] [--quantize int8|int4|pal4|pal2] [--partition auto] [--spatial-tile 2x2] --out-dir out_onnx/

# Inspect, simulate, validate & extract sections
vane inspect-safetensors --file weights.safetensors --json
vane sim-hwx  --hwx out_graph/program.hwx --input vec_graph/input0.bin --out sim_out.bin
vane validate --hwx out_graph/program.hwx --sections out_graph/ --check-tasks
vane sections --hwx out_graph/program.hwx --out-dir sections/
```

### `vane-runner` (Go Device Runner &amp; Reference Harness)

```bash
# Probe Linux accel/ane ABI v3 devices
vane-runner probe --json

# Generate deterministic test vectors & Q15.16 / float64 references
vane-runner gen-conv1x1 --h 16 --w 32 --cin 64 --cout 64 --bias --act gelu --seed 1 --out-dir vec1x1/
vane-runner gen-conv3x3 --mode dense --h 16 --w 32 --cin 64 --cout 64 --stride 1 --pad same --bias --act silu --seed 1 --out-dir vec3x3/
vane-runner gen-pe      --op add --h 8 --w 16 --c 4 --z-h 1 --z-w 1 --z-c 4 --seed 1 --out-dir vec_pe/
vane-runner gen-lut     --act tanh --h 16 --w 32 --c 8 --lut-bin out_lut/lut.bin --seed 1 --out-dir vec_lut/
vane-runner gen-graph   --spec graph.json --seed 1 --out-dir vec_graph/ --json

# Execute unified chains or single HWX programs (copy or 16 KiB --in-place mmap; --alt-input checks multi-input determinism)
vane-runner run-chain --chain out_onnx/chain.json --input input0.bin --output-out actual.bin --runs 4
vane-runner run --hwx out_graph/program.hwx --sections-dir out_graph/ --input vec_graph/input0.bin --alt-input vec_graph_alt/input0.bin --output-out actual.bin --runs 4

# Compare strided fp16 outputs against reference
vane-runner compare-surface --manifest out_graph/manifest.json --actual actual.bin --expected vec_graph/expected_q1516.bin --atol 1e-2 --rtol 1e-2 --json
```

### Building Without Nix (Lean 4 + Go 1.22+)

```bash
lake build && lake exe vane-test
LEAN_PATH=.lake/build/lib/lean lake exe vane-audit --selftest
LEAN_PATH=.lake/build/lib/lean lake exe vane-audit --root .
LEAN_PATH=.lake/build/lib/lean lake exe vane-audit --tcb-and-pins --root .
sha256sum -c spec-pins.sha256
LEAN_PATH=.lake/build/lib/lean leanchecker Vane Vane.Proofs Main
lake shake Vane Vane.Proofs Main && lake shake Test.Main && lake shake Test.Audit
go test -race -v ./...
CGO_ENABLED=0 GOOS=linux GOARCH=arm64 go build -o vane-runner ./cmd/vane-runner
```

</details>

## Repository Map

| Path | Role |
| --- | --- |
| [`Vane/Spec/`](Vane/Spec/) | Frozen bit-exact machine semantics (`Machine.lean`, `ConcurrentMachine.lean`), frozen theorem statements, and hardware [`EVIDENCE.md`](Vane/Spec/EVIDENCE.md) |
| [`Vane/Verify.lean`](Vane/Verify.lean) | Independent 5-module static safety verifier (TCB) for S1–S5 bounds, tiling, and hazard freedom |
| [`Vane/Frontend/`](Vane/Frontend/) | Lean 4 ONNX/SafeTensors frontend and proof-gated `VerifiedOp` lowering |
| [`Vane/Proofs/`](Vane/Proofs/) | Kernel-checked soundness proofs (0 `sorry`, standard axioms only, SHA-256 closure-audited) |
| [`Vane/Cli/Emit.lean`](Vane/Cli/Emit.lean) | Sole authorized disk writer for sealed `VerifiedChain` / `VerifiedHwx` bundles (`cli-gate`) |
| [`cmd/vane-runner/`](cmd/vane-runner/) | Zero-dependency Go Linux `accel/ane` device runner and independent reference harness |
| [`Test/Audit.lean`](Test/Audit.lean) | Compiled `.olean` proof, closure-hash, TCB, ONNX-seal, CLI-emit, dead-code, and `spec-pins.sha256` / `EVIDENCE.md` auditor (`vane-audit`) |

See [ROADMAP.md](ROADMAP.md) for milestone history and upcoming work, and [AGENTS.md](AGENTS.md) for contributor & CI guidelines. Licensed under [MIT](LICENSE).
