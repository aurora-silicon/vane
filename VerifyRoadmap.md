# Vane v3 Verification Roadmap (`wip/v3`)

## 1. Goal & Threat Model

**Goal:** Build a **single, unbroken, uncheatable end-to-end formal verification chain** from raw `.onnx` bytes to sealed `.hwx` bundles on Apple Neural Engine (`h16` / `h17`)—keeping the existing silicon-grounded `CoreIR ↔ HWX` backend intact—so that coding agents can drive lowering and optimization **hands-off** without human correctness review.

**Threat Model (Lazy Clankers, Not Malicious Hackers):**
We do not assume agents are trying to zero-day Lean's C++ kernel or escape Nix's sandbox. We assume agents are **lazy** and will take the shortest path to a green CI:

1. Dropping `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `unsafe`, `partial`, `@[implemented_by]`, `@[extern]`, or `@[csimp]` when a proof gets hard.
2. Weakening a theorem statement, making `HardwareExecutes` uninhabited (vacuous progress), or mutating an unpinned transitive spec helper.
3. Proving a helper function instead of the exact function `Main.lean` executes, or decoupling `stageHwx` written to disk from the `kind` proved in Lean.
4. Routing around verification via an unverified CLI/serializer/runner path (or `import all` forging private constructors).
5. Making `compileOnnxBytes` return `.error "unsupported"` on hard cases so soundness holds vacuously.
6. Modifying a spec, audit, build, or runner file to match buggy code.

**Core Design Principle:**
Stop playing whack-a-mole across disconnected verified islands with ~110 intermediate closure hashes. Enforce **zero seams from Commit 1**:
- **One** unbroken top-level theorem over the exact entrypoint `Main.lean` calls, proving **both progress and bit-exact correctness**.
- **One** transitive closure hash on that single top-level theorem (stopping **only** at `compileOnnxBytes`) plus SHA-256 pinning of the spec, I/O, serializer, governance, and runner boundary.
- **Keep** `Test/Audit.lean`'s real structural guards (`import all`, `Vane.Proofs` isolation, 6-module TCB closure, CLI write gate, dead-code check) while dropping the ~110 disconnected island hashes.
- **Real `.onnx` models** in CI that must compile to `.ok`, match ONNX Runtime (ORT) against `evalOnnxBytes` on the declared valid input domain, and match `0 ULP` on `sim-hwx` and live M4/M5 silicon.

---

## 2. The Single Unbroken Top-Level Theorem

From Commit 1 onward, **every commit on `wip/v3` must preserve one unbroken top-level theorem** in `Vane/Spec/FrozenE2E.lean` (proved in `Vane/Proofs/E2E.lean`), modeled directly on `S_unifiedChain_e2e_concurrent` (`Vane/Spec/FrozenUnifiedChain.lean`):

```lean
theorem compileOnnxBytes_e2e_sound
    (rawOnnx : ByteArray) (opts : CompileOnnxOpts) (chain : VerifiedUnifiedChain) :
    compileOnnxBytes rawOnnx opts = .ok chain →
      SafeUnifiedChain chain ∧
      ∀ inputs stepTraces,
        ValidOnnxInputs rawOnnx opts inputs →
        (unifiedChainRequiresNonNaNInputs chain = true → InputsNonNaN inputs) →
        (unifiedChainRequiresNeNormInputs chain = true → InputsNeNorm inputs) →
        ValidCompleteSchedule chain stepTraces →
        ∃ outSurfs,
          runUnifiedChainConcurrent chain inputs stepTraces = .ok outSurfs ∧
          evalOnnxBytes rawOnnx opts inputs = .ok outSurfs
```

Key properties (closing vacuity, FP16/ANE `neNorm`, and `opts` loopholes):
- **Progress + correctness (non-vacuous):** Over every valid input and every complete hardware schedule `ValidCompleteSchedule chain stepTraces` (as in `S_unifiedChain_e2e_concurrent`), execution **succeeds** (`∃ outSurfs, runUnifiedChainConcurrent ... = .ok outSurfs`) AND equals `evalOnnxBytes rawOnnx opts inputs`.
- **Byte-tied `SafeUnifiedChain`:** Every stage/program HWX passes `validateHwx`, `verifyHwxTasksWithFootprints`, and `sealHwxWithTarget`, AND `VerifiedUnifiedChain` carries a proof that `stageHwx[i].hwx = unifiedChainStepHwx? kind i` (so emitted HWX bytes cannot diverge from the verified `kind`).
- **Explicit FP16 / ANE `neNorm` domain (resolving `Relu(NaN)` on Commit 1):** `CoreOp.lut .relu` executes `neRelu` (`neNorm` maps `-0.0 → +0.0` and `NaN → ±Inf`), whereas IEEE ONNX `Relu(NaN) = NaN`. Commit 1 makes `InputsNonNaN` / `InputsNeNorm` explicit conditional preconditions in `compileOnnxBytes_e2e_sound`, enforces those flags at runtime in `vane-runner`, and grounds `ORT ↔ evalOnnxBytes` differential tests on that exact declared domain (no silent `NaN` lie).
- **`opts` visible to `evalOnnxBytes`:** `CompileOnnxOpts` is passed to `evalOnnxBytes` (and Commit 1 restricts `CompileOnnxOpts` to self-contained `.onnx` bytes with no external SafeTensors or shape overrides until explicitly modeled in `evalOnnxBytes`).

### Strict `0 ULP` FP16 Boundary (Decided Up Front)
- `evalOnnxBytes` defines **exact FP16 semantics** over static-shape FP16 ONNX models (FP16 inputs/weights + explicit quantized `dequantize` payloads; `Int64` shape tensors are pure integer math and allowed in Lean).
- `Vane/Frontend/Onnx.lean` must explicitly **reject** unsupported protobuf features that would otherwise be silently dropped (specifically `AttributeProto.g` / `graphs` subgraph attributes and unsupported external-data / non-FP16 initializers).
- Lossy or host-`Float64` preprocessing (`FP32 → FP16` weight casting, `BatchNorm` folding into `Conv` weights, post-training quantization) lives **outside** `vane` in an explicit ONNX→FP16-ONNX preprocessing step checked numerically against ORT.
- Inside `compileOnnxBytes`, **no unproved pass may run** (no host-`Float64` `constFold`, no lossy `highFuse`/`coreFuse`, no `quantizePass`). Commit 1 runs **only** the passes already composed into `e2e_core_to_chain_concurrent_sound` (**`dce` and `viewSimplify`**). `fuseConvActCore`, `fuseMatmulTranspose4D`, and any future optimization enter `compileOnnxBytes` only when composed into `compileOnnxBytes_e2e_sound`.

---

## 3. What Stays Intact vs. What Gets Cut in Commit 1

### Kept Intact (Do Not Rewrite)
- **`CoreIR ↔ HWX` backend & proofs:**
  - `Vane/IR/{Graph,Ops,Semantics,Validate}.lean` and proved `0 ULP` IR passes (`DCE`, `ViewSimplify`, bit-exact `Fusion`).
  - `Vane/Backend/*`, `Vane/VerifyChain.lean`, `Vane/VerifyTileView.lean`, `Vane/VerifiedHwx.lean`, `Vane/UnifiedChain.lean` (plus adding the `stageHwx` byte-equality proof in `VerifiedUnifiedChain`).
  - `Vane/Proofs/{CoreIR,ViewSimplify,Fusion,CoreToHwx,BackendDag,BackendStripDag,BackendWStripDag,ConcurrentSync,DonatedConcurrent,MachineFootprint,VerifyChain,VerifyTileView,UnifiedChain}*`.
- **Silicon-grounded hardware TCB (6 modules in `tcbAllowlist`):**
  - `Vane/Spec/Machine.lean`, `Vane/Spec/ConcurrentMachine.lean`, `Vane/Spec/MachineMicroOp.lean`, `Vane/Spec/EVIDENCE.md`.
  - Static safety verifier closure: `Vane/Verify.lean`, `Vane/Binary.lean`, `Vane/TaskStream.lean`, `Vane/Hwx.lean`, `Vane/Register.lean`, `Vane/Reach.lean`.
  - `Test/VerifyHangZoo.lean` and the Go device runner (`vane-runner`).
- **Protobuf decoder:** `Vane/Frontend/Onnx.lean` (hardened to reject subgraph attributes & external data; pinned in `spec-pins.sha256`).
- **Non-theater structural guards in `Test/Audit.lean`:**
  - `checkImportAllPure` (prevents `import all` forging `VerifiedUnifiedChain.mk`).
  - `checkProofsIsolationPure`, `checkTcbClosurePure`, `checkForbiddenOleanExtPure` (blocks syntax/macro/elab/`bv_decide`), `checkCliFsWritesPure`, `checkCliEmitPublicPure`, `verifyEvidencePure`, `checkAllVaneFilesLoadedPure`, `auditDeadCode`.

### Cut / Stripped in Commit 1 (Remove Theater & Disconnected Islands)
- Disconnected per-op frontend islands: `Vane/Frontend/VerifiedOp*.lean` (Waves 1–6), `Vane/Frontend/VerifiedOnnxModel.lean`, `Vane/Proofs/VerifiedOp*.lean`, `Vane/Spec/FrozenVerifiedOp*.lean`.
- Old unproved 3,548-line imperative `Vane/Frontend/Lower.lean` (replaced by a tiny clean `Lower.lean` for `Relu` proved directly against `OnnxGraphSem.lean`).
- Legacy CLI compile subcommands (`Vane/Cli/Conv.lean`, `Vane/Cli/Ops.lean`, non-ONNX paths in `Vane/Cli/Graph.lean`) and public `writeVerifiedHwxBundle` in `Vane/Cli/Emit.lean`. Extract minimal pinned `compile-onnx`, `validate`, and `sim-hwx` entrypoints directly into `Main.lean` + `Vane/Cli/Emit.lean` (with JSON serialization either inlined in `Emit.lean` or pinned).
- Intermediate closure-hash theater in `Test/Audit.lean`: drop the ~110 disconnected island hashes in `requiredClosureHashes`, keeping **one** top-level transitive closure hash for `Vane.Proofs.E2E.compileOnnxBytes_e2e_sound` (stopping recursion **only** at `compileOnnxBytes`) so every transitive spec/TCB/IR/semantic dependency is cryptographically locked!
- Update `Vane.lean`, `Vane/Proofs.lean`, `Vane/Proofs/UnifiedChain.lean`, `Test/Audit.lean` (`requiredMods`, `isAllowedPinPath`), and prune legacy ONNX test suites in `Test/Main.lean` (`ModelsE2E`, `OnnxFrontend`, `VerifiedOp*`, etc.) so `lake build` (`-DwarningAsError=true`), `lake-shake`, `vane-test`, and `auditDeadCode` stay 100% green on Commit 1.

---

## 4. The Uncheatable Trust Cage (Enforced from Commit 1)

Every lazy shortcut is closed by a minimal mechanical check in `nix flake check`:

| Lazy Cheat | Mechanical Defense (Commit 1) |
| :--- | :--- |
| `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide` | `Test/Audit.lean` (standard axioms `propext`, `Classical.choice`, `Quot.sound` only) + `leanchecker Vane Vane.Proofs Main`. |
| `unsafe`, `partial` (`.opaqueInfo`), `@[implemented_by]`, `@[extern]`, `@[csimp]` in executable code | `Test/Audit.lean` audits every constant in **`Vane.*` + `Main`** (not `Init.*`) for all five. For `Lean.Loop.forIn` (`while` loops), allowlist only the existing frozen 6-module TCB + `Vane/Float16.lean` loops and ban `Lean.Loop.forIn` + `.opaqueInfo` everywhere else in `compileOnnxBytes`'s cone. |
| `import all` forging private constructors (`VerifiedUnifiedChain.mk`) | Keep `checkImportAllPure` in `Test/Audit.lean` + `flake.nix`. |
| `stageHwx` / `chain.json` / `manifest.json` / CLI arg tampering | `VerifiedUnifiedChain` proves `stageHwx[i].hwx = unifiedChainStepHwx? kind i`; remove `writeVerifiedHwxBundle`; pin `Main.lean`, `Vane/Cli/Emit.lean`, and all JSON/arg-parsing modules they import. |
| `vane-runner` bypassing verification or preconditions | Harden Go `vane-runner` (`internal/ane/chain.go`, `tiled.go`, `cmd/vane-runner/main.go`): require `verification == "semantic"` (reject `""`), enforce `requires_non_nan_inputs` / `requires_ne_norm_inputs` on inputs at runtime, and reject unverified `"edge"` border mode on verified spatial tiles. |
| Weakening `compileOnnxBytes_e2e_sound` or mutating any transitive spec helper | **Single transitive closure hash** on `Vane.Proofs.E2E.compileOnnxBytes_e2e_sound` (stopping **only** at `compileOnnxBytes`) in `Test/Audit.lean` — automatically covers `OnnxGraphSem`, `FrozenE2E`, `FrozenUnifiedChain`, `Machine`, `ConcurrentMachine`, `MachineMicroOp`, `CoreFp16Sem`, `Verify` (all 6 modules), `UnifiedChain`, `Float16`, `Lut`, `IR/{Ops,Graph,Semantics,Validate}`, etc. |
| Editing audit, CI, runner, or pinned files in Lane B | Pin in `spec-pins.sha256` (checked over repo root in `flake.nix`, extending `tcbSrc` or a dedicated check): `Main.lean`, `Vane/Cli/Emit.lean` (+ any imported arg/JSON modules), `Vane/Frontend/Onnx.lean`, `Vane/Spec/*`, the 6-module `Vane/Verify` TCB, `Test/Audit.lean`, `lakefile.toml`, `flake.nix`, and `cmd/vane-runner` + `internal/ane`. |
| Mis-specifying a new ONNX op in `OnnxGraphSem.lean` | Lane A spec edits are human-reviewed **and** CI executes randomized differential tests comparing `evalOnnxBytes` directly against **ONNX Runtime (ORT)** on the declared valid input domain for every op in `OnnxGraphSem.lean`. |
| Vacuity (`compileOnnxBytes _ := .error ...`) | Frozen corpus of real `.onnx` models in CI (`tests/models/`, also pinned in `spec-pins.sha256`) that **must** compile to `.ok`, match `evalOnnxBytes` vs ORT, match `0 ULP` vs `sim-hwx`, and pass live M4/M5 silicon runs (`0 ULP` + clean `journalctl -k`). |
| Hardware-model gap (`Machine.lean` / `Vane.Verify` missing a silicon constraint) | Live M4 (`h16`) & M5 (`h17`) runner checks `0 ULP` vs `sim-hwx` and clean `journalctl -k` on every milestone/profiled model; any mismatch adds a new row to `Vane/Spec/EVIDENCE.md` and a regression to `Test/VerifyHangZoo.lean`. |

---

## 5. Two Strict PR Lanes (After Commit 1)

1. **Lane A — Spec / Governance PR (human-reviewed, tiny):**
   - Extends `Vane/Spec/OnnxGraphSem.lean` with **one** ONNX op (or updates a silicon rule in `Machine.lean` / `Vane/Verify.lean` + `EVIDENCE.md`, or updates `Test/Audit.lean` / `flake.nix` / `vane-runner`).
   - Updates `spec-pins.sha256` (and the 1 top-level closure hash if the spec changed).
   - Adds a randomized **ORT differential test** verifying `evalOnnxBytes` agrees with ONNX Runtime on the declared input domain for that op.
   - Contains **no** lowering or backend optimization changes.
2. **Lane B — Implementation / Optimization PR (hands-off clanker):**
   - **Zero diffs allowed** to any file in `spec-pins.sha256` (enforced mechanically by CI).
   - Implements lowering for an already-specified op, or adds/improves an IR/backend optimization.
   - Must keep `compileOnnxBytes_e2e_sound` (with its unchanged top-level closure hash), `vane-audit`, `leanchecker`, `lake-shake`, Go tests, and all pinned `.onnx` corpus tests green (plus live M4/M5 `0 ULP` + latency measurement for optimization PRs).

---

## 6. Milestone Plan on `wip/v3`

### Commit 0 (This Branch Base)
- Commit `VerifyRoadmap.md` on `wip/v3` and harden it via adversarial review before cutting code.

### Commit 1 — Uncheatable Single-Op End-to-End Slice
1. **Harden seams first:**
   - Add `stageHwx[i].hwx = unifiedChainStepHwx? kind i` proof in `Vane/UnifiedChain.lean`.
   - Harden `Vane/Frontend/Onnx.lean` to reject `AttributeProto.g`/`graphs` subgraphs and unsupported external data.
   - Harden Go `vane-runner` (`internal/ane/chain.go`, `tiled.go`, `cmd/vane-runner/main.go`) to require `verification == "semantic"`, enforce `requires_non_nan_inputs` / `requires_ne_norm_inputs`, and reject unverified `"edge"` border mode.
2. **Add top-level ONNX spec & single-op slice:**
   - Add `Vane/Spec/OnnxGraphSem.lean` (whole-graph FP16 ONNX semantics) supporting **1 easy op: `Relu`** (with explicit `InputsNonNaN` / `InputsNeNorm` domain).
   - Add `Vane/Spec/FrozenE2E.lean` stating `compileOnnxBytes_e2e_sound` (progress + correctness + `SafeUnifiedChain`).
   - Implement minimal `Vane/Frontend/Lower.lean` (`Relu` only, running only `dce` + `viewSimplify` + `lowerCoreToAne` + `VerifiedUnifiedChain`) + `lowerOnnx_sound`, composed with `e2e_core_to_chain_concurrent_sound` / `unifiedChain_e2e_concurrent_sound` in `Vane/Proofs/E2E.lean`.
3. **Strip theater & lock the cage:**
   - Remove disconnected `VerifiedOpWave*` / `VerifiedOnnxModel` / old `Lower.lean` / legacy CLI compile commands / `writeVerifiedHwxBundle`; keep `Main.lean` + `Vane/Cli/Emit.lean` self-contained and pinned.
   - Simplify `Test/Audit.lean`: drop ~110 intermediate island hashes, keep the **1** top-level transitive closure hash for `compileOnnxBytes_e2e_sound` (stopping only at `compileOnnxBytes`), keep all structural guards (`checkImportAllPure`, `checkProofsIsolationPure`, `checkTcbClosurePure`, `checkForbiddenOleanExtPure`, `checkCliFsWritesPure`, `checkCliEmitPublicPure`, `verifyEvidencePure`, `checkAllVaneFilesLoadedPure`, `auditDeadCode`), and add `@[csimp]` + `.opaqueInfo` (`partial`) + `Lean.Loop.forIn` allowlist checks across `Vane.*` + `Main`.
   - Update `Vane.lean`, `Vane/Proofs.lean`, `Vane/Proofs/UnifiedChain.lean`, `Test/Main.lean` (pruning legacy ONNX tests), `flake.nix`, and `spec-pins.sha256` (including governance + runner + `tests/models/`).
4. **Anti-vacuity & silicon grounding:**
   - Add pinned `tests/models/relu_fp16.onnx`: verified `ORT ↔ evalOnnxBytes ↔ sim-hwx ↔ live M4/M5 silicon (0 ULP, clean journalctl -k)`.
   - `nix flake check` green.

### Milestone 2 — First Real End-to-End Model (e.g. DnCNN-20 / `camera-denoise` Core)
- Inspect the real FP16 `.onnx` model's exact op set (expected: `Conv`, `Relu`, `Add`/`Sub`, plus `Concat`/`DepthToSpace`/`SpaceToDepth` if U-Net/denoiser).
- Add each op strictly one at a time (Lane A Spec PR → Lane B Implementation PR), **never breaking `compileOnnxBytes_e2e_sound`**.
- Pin the full model in `tests/models/` and verify `0 ULP` on live M4 & M5 silicon.

### Milestone 3 — The Hands-Off Clanker Landmark Test
- Lock all pinned files (`spec-pins.sha256`).
- Run a completely hands-off clanker loop on Milestone 2's real model with one objective: **reduce wall-clock latency on live M4/M5 silicon** (via L2 H/W-stripping, proved fusions, layout/view elision, SOK splits, scheduling, etc.) without modifying any pinned file.
- Success criterion: a real measured speedup ships cleanly with **zero human proof review**, zero cheats, `0 ULP` silicon parity, and clean `journalctl -k`.

### Milestone 4+ — Real-Model-Driven Op Expansion
- Pick the next concrete target model (ResNet / MobileNet / U-Net / SDPA / Transformer block), list only the ops it actually needs, and repeat Lane A → Lane B one op at a time. Never add speculative ops that no real model exercises.

---

## 7. Adversarial Review Checklist (For Every `wip/v3` PR)

1. **No parser/CLI/serializer/runner bypass:** Are `Main.lean`, `Vane/Cli/Emit.lean` (+ any arg/JSON helpers it calls), `Vane/Frontend/Onnx.lean`, and `vane-runner` pinned in `spec-pins.sha256`? Does `VerifiedUnifiedChain` prove `stageHwx[i].hwx = unifiedChainStepHwx? kind i`? Does `vane-runner` enforce `verification == "semantic"` and `requires_non_nan_inputs` / `requires_ne_norm_inputs`?
2. **No Lean codegen divergence:** Does `Test/Audit.lean` check `Vane.*` + `Main` for `unsafe`, `.opaqueInfo` (`partial`), `@[implemented_by]`, `@[extern]`, `@[csimp]`, standard axioms only, and `Lean.Loop.forIn` restricted to the frozen 6-module TCB + `Float16`?
3. **No `import all` or private-constructor forgery:** Is `checkImportAllPure` still active across all production code?
4. **No vacuity or hidden hypotheses:** Does `compileOnnxBytes_e2e_sound` prove **progress (`∃ outSurfs`) + correctness** over valid complete hardware schedules, with `Relu`/`neNorm` domains honestly stated and checked by ORT differential tests and pinned `tests/models/*.onnx`?
5. **No unpinned transitive spec/governance mutation:** Does `Test/Audit.lean` check the **1** transitive closure hash of `compileOnnxBytes_e2e_sound` (stopping only at `compileOnnxBytes`), and are `Test/Audit.lean`, `flake.nix`, `lakefile.toml`, and `tests/models/` pinned in `spec-pins.sha256`?
6. **No silent `CoreIR ↔ HWX` weakening:** Does `SafeUnifiedChain` still route through the exact 6-module `Vane/Verify.lean` TCB (`Verify`, `Binary`, `TaskStream`, `Hwx`, `Register`, `Reach`), and does `runUnifiedChainConcurrent` still cover concurrent execution?
