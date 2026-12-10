# Vane v3 Verification Roadmap (`wip/v3`)

## 1. Goal & Threat Model

**Goal:** Build a **single, unbroken, uncheatable end-to-end formal verification chain** from raw `.onnx` bytes to sealed `.hwx` bundles on Apple Neural Engine (`h16` / `h17`)—keeping the existing silicon-grounded `CoreIR ↔ HWX` backend intact—so that coding agents can drive lowering and optimization **hands-off** without human correctness review.

**Threat Model (Lazy Clankers, Not Malicious Hackers):**
We do not assume agents are trying to zero-day Lean's C++ kernel or escape Nix's sandbox. We assume agents are **lazy** and will take the shortest path to a green CI:

1. Dropping `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `unsafe`, `partial`, `@[implemented_by]`, `@[extern]`, or `@[csimp]` when a proof gets hard.
2. Weakening a theorem statement or adding a vacuous hypothesis.
3. Proving a helper function instead of the exact function `Main.lean` executes.
4. Routing around verification via an unverified fallback branch in `Lower.lean` or `Vane/Cli/`.
5. Making `compile` return `.error "unsupported"` on hard cases so soundness holds vacuously.
6. Modifying a spec definition (`OnnxGraphSem`, `Machine.lean`) to match buggy code.

**Core Design Principle:**
Stop playing whack-a-mole across disconnected verified islands with 110 intermediate closure hashes. Enforce **zero seams from Commit 1**:
- **One** unbroken top-level theorem over the exact entrypoint `Main.lean` calls.
- **One** small, SHA-256-pinned human-reviewed spec + I/O boundary.
- **Zero** theater in `Test/Audit.lean`.
- **Real `.onnx` models** in CI that must compile to `.ok`, match ONNX Runtime (ORT) against our ONNX spec, and match `0 ULP` on `sim-hwx` and live M4/M5 silicon.

---

## 2. The Single Unbroken Top-Level Theorem

From Commit 1 onward, **every commit on `wip/v3` must preserve one unbroken top-level theorem** in `Vane/Spec/FrozenE2E.lean` (proved in `Vane/Proofs/E2E.lean`):

```lean
theorem compileOnnxBytes_e2e_sound
    (rawOnnx : ByteArray) (opts : CompileOnnxOpts) (chain : VerifiedUnifiedChain) :
    compileOnnxBytes rawOnnx opts = .ok chain →
      SafeUnifiedChain chain ∧
      ∀ inputs trace,
        HardwareExecutes chain inputs trace →
        OutputOf trace = evalOnnxBytes rawOnnx inputs
```

Where:
- `compileOnnxBytes` is the **exact** function called by `Main.lean` (`compile-onnx`).
- `SafeUnifiedChain chain` establishes that every emitted `.hwx` stage passes the frozen 5-module static safety verifier (`Vane/Verify.lean`) and `Vane.VerifiedHwx.sealHwxWithTarget`.
- `HardwareExecutes` is the frozen concurrent hardware semantics (`Vane.Spec.runChainConcurrent` / `runTiledWithViewsConcurrent` over `Vane/Spec/Machine.lean`).
- `evalOnnxBytes` parses `rawOnnx` with the frozen protobuf decoder (`Vane/Frontend/Onnx.lean`) and evaluates the whole graph under `Vane/Spec/OnnxGraphSem.lean`.

### Strict `0 ULP` FP16 Boundary (Decided Up Front)
To prevent opaque `Float64` / lossy-pass leaks from re-opening the seam on Model #2:
- `evalOnnxBytes` defines **exact FP16 semantics** over static-shape FP16 ONNX models (FP16 inputs/weights + explicit quantized `dequantize` payloads; `Int64` shape tensors are pure integer math and allowed in Lean).
- Lossy or host-`Float64` preprocessing (`FP32 → FP16` weight casting, `BatchNorm` folding into `Conv` weights, post-training quantization) lives **outside** `vane` in an explicit ONNX→FP16-ONNX preprocessing step checked numerically against ORT.
- Inside `compileOnnxBytes`, **no unproved pass may run** (no host-`Float64` `constFold`, no lossy `highFuse`/`coreFuse`, no `quantizePass`). Only passes that preserve `compileOnnxBytes_e2e_sound` (`dce`, `viewSimplify`, `fuseConvActCore`, `fuseMatmulTranspose4D`, plus future proved passes) may execute.

---

## 3. What Stays Intact vs. What Gets Cut in Commit 1

### Kept Intact (Do Not Rewrite)
- **`CoreIR ↔ HWX` backend & proofs:**
  - `Vane/IR/{Graph,Ops,Semantics,Validate}.lean` and proved `0 ULP` IR passes (`DCE`, `ViewSimplify`, bit-exact `Fusion`).
  - `Vane/Backend/*`, `Vane/VerifyChain.lean`, `Vane/VerifyTileView.lean`, `Vane/VerifiedHwx.lean`, `Vane/UnifiedChain.lean`.
  - `Vane/Proofs/{CoreIR,ViewSimplify,Fusion,CoreToHwx,BackendDag,BackendStripDag,BackendWStripDag,ConcurrentSync,DonatedConcurrent,MachineFootprint,VerifyChain,VerifyTileView,UnifiedChain}*`.
- **Silicon-grounded hardware TCB:**
  - `Vane/Spec/Machine.lean`, `Vane/Spec/ConcurrentMachine.lean`, `Vane/Spec/EVIDENCE.md`.
  - 5-module static safety verifier: `Vane/Verify.lean` importing only `Binary`, `TaskStream`, `Hwx`, `Register`, `Reach`.
  - `Test/VerifyHangZoo.lean` and the Go device runner (`vane-runner`).
- **Protobuf decoder:** `Vane/Frontend/Onnx.lean` (pinned as part of the spec boundary).

### Cut / Stripped in Commit 1 (Remove Theater & Disconnected Islands)
- Disconnected per-op frontend islands: `Vane/Frontend/VerifiedOp*.lean` (Waves 1–6), `Vane/Frontend/VerifiedOnnxModel.lean`, `Vane/Proofs/VerifiedOp*.lean`, `Vane/Spec/FrozenVerifiedOp*.lean`.
- Old unproved 3,500-line imperative `Vane/Frontend/Lower.lean` (replaced by a tiny clean `Lower.lean` proved directly against `OnnxGraphSem.lean`, or untrusted lowering + pure `validateOnnxToCore` checker).
- Legacy / non-ONNX CLI compile subcommands in `Main.lean` and `Vane/Cli/{Conv,Ops,Graph}.lean` (keep only `compile-onnx`, `validate`, and `sim-hwx` so there is literally one compile entrypoint).
- Intermediate closure-hash theater in `Test/Audit.lean`: drop the ~110 intermediate closure hashes that only existed to police disconnected islands. Keep only what makes `compileOnnxBytes_e2e_sound` uncheatable.

---

## 4. The Uncheatable Trust Cage (Enforced from Commit 1)

Every lazy shortcut is closed by one minimal mechanical check in `nix flake check`:

| Lazy Cheat | Mechanical Defense (Commit 1) |
| :--- | :--- |
| `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide` | `Test/Audit.lean` (standard axioms `propext`, `Classical.choice`, `Quot.sound` only) + `leanchecker Vane Vane.Proofs Main`. |
| `unsafe`, `partial`, `@[implemented_by]`, `@[extern]`, `@[csimp]` diverging compiled native code from kernel proofs | `Test/Audit.lean` inspects the **entire transitive `.olean` cone of `compileOnnxBytes`** (and `Vane.*`) and rejects all five. |
| Proving a helper instead of production code / CLI backdoor | `Main.lean` (~40 lines) and `Vane/Cli/Emit.lean` are **pinned in `spec-pins.sha256`**. `Main.lean` calls `compileOnnxBytes` directly and emits only its returned `VerifiedUnifiedChain`. |
| Weakening `compileOnnxBytes_e2e_sound` or editing specs to fit buggy code | `spec-pins.sha256` pins: `Main.lean`, `Vane/Cli/Emit.lean`, `Vane/Frontend/Onnx.lean`, `Vane/Spec/OnnxGraphSem.lean`, `Vane/Spec/FrozenE2E.lean`, `Vane/Spec/Machine.lean`, `Vane/Spec/EVIDENCE.md`, and the 5-module `Vane/Verify.lean` TCB. `Test/Audit.lean` checks the exact pinned SHA-256 of `compileOnnxBytes_e2e_sound`'s statement and verifies statement-origin (every non-`compileOnnxBytes` symbol comes from the pinned spec modules or Lean stdlib). |
| Mis-specifying a new ONNX op in `OnnxGraphSem.lean` | Spec edits require human review (Lane A below) **and** CI runs randomized differential tests comparing `evalOnnxBytes` directly against **ONNX Runtime (ORT)** for every op in `OnnxGraphSem.lean`. |
| Vacuity (`compileOnnxBytes _ := .error ...`) | Frozen corpus of real `.onnx` models in CI (`tests/models/`) that **must** compile to `.ok`, match `evalOnnxBytes` vs ORT, match `0 ULP` vs `sim-hwx`, and pass live M4/M5 silicon runs (`0 ULP` + clean `journalctl -k`). |
| Hardware-model gap (`Machine.lean` / `Vane.Verify` missing a silicon constraint) | Live M4 (`h16`) & M5 (`h17`) runner checks `0 ULP` vs `sim-hwx` and clean `journalctl -k` on every milestone/profiled model; any mismatch adds a new row to `Vane/Spec/EVIDENCE.md` and a regression to `Test/VerifyHangZoo.lean`. |

---

## 5. Two Strict PR Lanes (After Commit 1)

1. **Lane A — Spec PR (human-reviewed, tiny):**
   - Extends `Vane/Spec/OnnxGraphSem.lean` with **one** ONNX op (or fixes a silicon rule in `Machine.lean` / `Vane/Verify.lean` + `EVIDENCE.md`).
   - Updates `spec-pins.sha256`.
   - Adds a randomized **ORT differential test** verifying `evalOnnxBytes` agrees with ONNX Runtime on that op.
   - Contains **no** lowering or backend optimization changes.
2. **Lane B — Implementation / Optimization PR (hands-off clanker):**
   - **Zero diffs allowed** to any file in `spec-pins.sha256`.
   - Implements lowering for an already-specified op, or adds/improves a backend/IR optimization.
   - Must keep `compileOnnxBytes_e2e_sound`, `vane-audit`, `leanchecker`, `lake-shake`, and all `.onnx` corpus tests green (plus live M4/M5 `0 ULP` + latency measurement for optimization PRs).

---

## 6. Milestone Plan on `wip/v3`

### Commit 0 (This Commit)
- Commit `VerifyRoadmap.md` on `wip/v3` and submit it for adversarial review before cutting code.

### Commit 1 — Uncheatable Single-Op End-to-End Slice
- Add `Vane/Spec/OnnxGraphSem.lean` (whole-graph FP16 ONNX semantics) supporting **1 easy op: `Relu`**.
- Add `Vane/Spec/FrozenE2E.lean` stating `compileOnnxBytes_e2e_sound`.
- Strip disconnected `VerifiedOpWave*` / old `Lower.lean` / legacy CLI subcommands / 110 intermediate closure hashes.
- Implement minimal `Vane/Frontend/Lower.lean` (`Relu` only) + `lowerOnnx_sound`, compose directly with `e2e_core_to_chain_concurrent_sound` to prove `compileOnnxBytes_e2e_sound` in `Vane/Proofs/E2E.lean`.
- Simplify `Test/Audit.lean` to the minimal uncheatable checks in §4 (adding `@[csimp]` and `partial` cone checks + statement-origin check on `compileOnnxBytes_e2e_sound`).
- Update `spec-pins.sha256` to pin `Main.lean`, `Vane/Cli/Emit.lean`, `Vane/Frontend/Onnx.lean`, `Vane/Spec/OnnxGraphSem.lean`, `Vane/Spec/FrozenE2E.lean`, `Vane/Spec/Machine.lean`, `Vane/Spec/EVIDENCE.md`, and the 5-module `Vane/Verify` TCB.
- Add `tests/models/relu_fp16.onnx`: verified `ORT ↔ evalOnnxBytes ↔ sim-hwx ↔ live M4/M5 silicon (0 ULP, clean journalctl -k)`.
- `nix flake check` green.

### Milestone 2 — First Real End-to-End Model (e.g. DnCNN-20 / `camera-denoise` Core)
- Inspect the real FP16 `.onnx` model's exact op set (expected: `Conv`, `Relu`, `Add`/`Sub`, plus `Concat`/`DepthToSpace`/`SpaceToDepth` if U-Net/denoiser).
- Add each op strictly one at a time (Lane A Spec PR → Lane B Implementation PR), **never breaking `compileOnnxBytes_e2e_sound`**.
- Add the full model to the CI corpus and verify `0 ULP` on live M4 & M5 silicon.

### Milestone 3 — The Hands-Off Clanker Landmark Test
- Lock all pinned spec files (`spec-pins.sha256`).
- Run a completely hands-off clanker loop on Milestone 2's real model with one objective: **reduce wall-clock latency on live M4/M5 silicon** (via L2 H/W-stripping, fusion, layout/view elision, SOK splits, scheduling, etc.) without modifying any pinned file.
- Success criterion: a real measured speedup ships cleanly with **zero human proof review**, zero cheats, `0 ULP` silicon parity, and clean `journalctl -k`.

### Milestone 4+ — Real-Model-Driven Op Expansion
- Pick the next concrete target model (ResNet / MobileNet / U-Net / SDPA / Transformer block), list only the ops it actually needs, and repeat Lane A → Lane B one op at a time. Never add speculative ops that no real model exercises.

---

## 7. Adversarial Review Checklist

Before approving `VerifyRoadmap.md` (and on Commit 1), an adversarial reviewer should explicitly try to break this plan on the following questions:

1. **Can a lazy clanker cheat in `Main.lean`, `Vane/Cli/Emit.lean`, or `Vane/Frontend/Onnx.lean`?**
   Are all three pinned in `spec-pins.sha256`, and does `Main.lean` pass the exact `ByteArray` read from disk directly into `compileOnnxBytes` with zero pre/post-mutation?
2. **Can a lazy clanker cheat via Lean codegen divergence?**
   Does `Test/Audit.lean` check the full transitive `.olean` cone of `compileOnnxBytes` (not just direct definitions) for `unsafe`, `partial`, `@[implemented_by]`, `@[extern]`, and `@[csimp]`, plus standard axioms only?
3. **Can a lazy clanker cheat via vacuity or hidden hypotheses in `compileOnnxBytes_e2e_sound`?**
   Are all hypotheses of `compileOnnxBytes_e2e_sound` explicitly inspected in `Vane/Spec/FrozenE2E.lean` (pinned), and does CI force `compileOnnxBytes` to return `.ok` on real `.onnx` files in `tests/models/`?
4. **Is `evalOnnxBytes` grounded against real ONNX semantics?**
   Does CI execute `evalOnnxBytes` on randomized tensors and cross-check it against ONNX Runtime for every op added in Lane A?
5. **Is there any hidden unproved pass or fallback branch inside `compileOnnxBytes`?**
   Does `compileOnnxBytes_e2e_sound` directly constrain `compileOnnxBytes` (with `compileOnnxBytes` NOT on a bypass/stop list that hides unproved passes)?
6. **Is `CoreIR ↔ HWX` genuinely kept intact without accidentally weakening `SafeUnifiedChain` or `HardwareExecutes`?**
   Does `SafeUnifiedChain` still route through the exact 5-module `Vane/Verify.lean` TCB, and does `HardwareExecutes` still cover concurrent hardware execution (`runChainConcurrent` / `runTiledWithViewsConcurrent`)?
