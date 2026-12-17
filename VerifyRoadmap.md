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
          runUnifiedChainConcurrentOnnx chain inputs stepTraces = .ok outSurfs ∧
          evalOnnxBytes rawOnnx opts inputs = .ok outSurfs
```

Key properties (closing vacuity, FP16/ANE `neNorm`, and `opts` loopholes):
- **Progress + correctness (non-vacuous):** Over every valid input and every complete hardware schedule `ValidCompleteSchedule chain stepTraces` (as in `S_unifiedChain_e2e_concurrent`), execution **succeeds** (`∃ outSurfs, runUnifiedChainConcurrentOnnx ... = .ok outSurfs`) AND equals `evalOnnxBytes rawOnnx opts inputs`.
- **Byte-tied `SafeUnifiedChain`:** Every stage/program HWX passes `validateHwx`, `verifyHwxTasksWithFootprints`, and `sealHwxWithTarget`, AND `VerifiedUnifiedChain` carries a proof (`stageHwxEq`) that `unifiedChainKindSlotHwx? kind i = some stageHwx[i].hwx` (so emitted HWX bytes cannot diverge from the verified `kind`).
- **Explicit FP16 / ANE `neNorm` domain (resolving `Relu(NaN)` on Commit 1):** `CoreOp.lut .relu` executes `neRelu` (`neNorm` maps `-0.0 → +0.0` and `NaN → ±Inf`), whereas IEEE ONNX `Relu(NaN) = NaN`. Commit 1 makes `InputsNonNaN` / `InputsNeNorm` explicit conditional preconditions in `compileOnnxBytes_e2e_sound`, enforces those flags at runtime in `vane-runner`, and grounds `ORT ↔ evalOnnxBytes` differential tests on that exact declared domain (no silent `NaN` lie).
- **`opts` visible to `evalOnnxBytes`:** `CompileOnnxOpts` is passed to `evalOnnxBytes` (and Commit 1 restricts `CompileOnnxOpts` to self-contained `.onnx` bytes with no external SafeTensors or shape overrides until explicitly modeled in `evalOnnxBytes`).

### Strict `0 ULP` FP16 Boundary (Decided Up Front)
- `evalOnnxBytes` defines **exact FP16 semantics** over static-shape FP16 ONNX models (FP16 inputs/weights + explicit quantized `dequantize` payloads; `Int64` shape tensors are pure integer math and allowed in Lean).
- `Vane/Frontend/Onnx.lean` must explicitly **reject** unsupported protobuf features that would otherwise be silently dropped (specifically `AttributeProto.g` / `graphs` subgraph attributes and unsupported external-data / non-FP16 initializers).
- Lossy or host-`Float64` preprocessing (`FP32 → FP16` weight casting, `BatchNorm` folding into `Conv` weights, post-training quantization) lives **outside** `vane` in an explicit ONNX→FP16-ONNX preprocessing step checked numerically against ORT.
- Inside `compileOnnxBytes`, **no unproved pass may run** (no host-`Float64` `constFold`, no lossy `highFuse`/`coreFuse`, no `quantizePass`). Commit 1 ran only `dce` and `viewSimplify`; Milestones 3, 6, and 7 composed bit-exact `fuseConvActBitExactCore` and `fuseMatmulTransposeBitExactLoop` into `compileOnnxBytes_e2e_sound`. Any future optimization enters `compileOnnxBytes` only when composed into `compileOnnxBytes_e2e_sound`.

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
| `stageHwx` / `chain.json` / `manifest.json` / CLI arg tampering | `VerifiedUnifiedChain` proves `unifiedChainKindSlotHwx? kind i = some stageHwx[i].hwx` (`stageHwxEq`); remove `writeVerifiedHwxBundle`; pin `Main.lean`, `Vane/Cli/Emit.lean`, and all JSON/arg-parsing modules they import. |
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

## 6. Milestone Status on `wip/v3`

### Milestone 0 — Roadmap & Adversarial Review — **Completed** (`aef7c8b`)
- Committed `VerifyRoadmap.md` on `wip/v3` and hardened the trust-cage design via adversarial review before cutting code.

### Milestone 1 — Uncheatable Single-Op End-to-End Slice (`Relu`) — **Completed** (`d72ccc3`)
- Added `unifiedChainKindSlotHwx? kind i = some stageHwx[i].hwx` (`stageHwxEq`) byte-equality proof in `Vane/UnifiedChain.lean`, hardened `Vane/Frontend/Onnx.lean` against unsupported protobuf features, and stripped `vane-runner` to a minimal ABI v3 runner (`probe`, `run-chain`, `compare-surface`) enforcing `verification == "semantic"` and FP16 input precondition flags.
- Added `Vane/Spec/OnnxGraphSem.lean`, `Vane/Spec/FrozenE2E.lean`, `Vane/Frontend/Lower.lean`, and `Vane/Proofs/E2E.lean` proving `compileOnnxBytes_e2e_sound` for `Relu`.
- Removed disconnected `VerifiedOp*` islands, legacy CLI compile commands, and `writeVerifiedHwxBundle`; simplified `Test/Audit.lean` to the single transitive closure hash on `compileOnnxBytes_e2e_sound` plus all structural, `@[csimp]`, `.opaqueInfo`, and `Lean.Loop.forIn` guards.
- Pinned `tests/models/relu_fp16.onnx` and verified `0 ULP` across `evalOnnxBytes`, `sim-hwx`, live M4 (`h16`), and live M5 (`h17`).

### Milestone 2 — First Real End-to-End Model (`DnCNN-20`) — **Completed** (`a7b5958`)
- Extended `OnnxGraphSem.lean` and `Lower.lean` with FP16 initializers, `Sub` (elementwise & NumPy right-aligned broadcasting), and `Conv` (dense/depthwise, optional bias, `NOTSET`/`VALID`/`SAME_UPPER`/`SAME_LOWER` padding, strides) unbroken into `compileOnnxBytes_e2e_sound`.
- Pinned `tests/models/dncnn20_fp16.onnx` (20× `Conv 3×3` + 19× `Relu` + `Sub`, 40 tasks) and verified `0 ULP` parity across `sim-hwx`, live M4 (`h16`), and live M5 (`h17`) with clean `journalctl -k`.
- Added randomized ONNX Runtime differential test suite (`tests/ort_diff_test.py`) wired into `flake.nix` (`checks.ort-diff`) and pinned in `spec-pins.sha256`.

### Milestone 3 — Hands-Off Lane B Optimization (`Conv + Relu` Fusion) — **Completed** (`64c7b10`)
- Pure Lane B commit (**0 diffs** to any file in `spec-pins.sha256`) composing verified `Conv+Relu` fusion into `compileOnnxBytes` and threading its soundness proof through `compileOnnxBytes_e2e_sound` with an unchanged closure SHA-256.
- Collapsed `tests/models/dncnn20_fp16.onnx` from 40 ANE tasks to 21 tasks (20 fused NE `conv+relu` + 1 PE `sub`), verified `0 ULP` on live M4 (`h16`) and M5 (`h17`) with clean `dmesg`.

### Milestone 4 — MobileNetV2 Ops & Pretrained ImageNet Verification — **Completed** (`1779da7`)
- Added `Add` (elementwise & broadcast), `Clip` (ReLU6 `[0, 6]` & general finite bounds with fused `Conv+ReLU6`), `GlobalAveragePool` (single-pass and wide-channel `C > 384` slice/reduce/concat split), `Flatten`, and static `Gemm` (`transB=1`, optional bias).
- Pinned `tests/models/mobilenetv2_compact_fp16.onnx` (`C = 400` wide-channel GAP) and verified `0 ULP` vs. `sim-hwx` on live M5 Air (`h17`) alongside pretrained ImageNet-1K MobileNetV2-1.0 FP16 (median 0.64 ms, `0/1,000` active diffs after `peRedMul24` calibration in `Vane/Spec/Machine.lean`).

### Milestone 5 — ResNet-18 / ResNet-50 Ops (`MaxPool`, `AveragePool`, Stride-2 SOK) — **Completed** (`3fa1980`..`40a7c38`)
- Modularized `Vane/Proofs/E2E/` (`Surface`, `Supported`, `ValidateBridge`, `SimHelpers`, `Sim`, `E2E.lean`) and `Vane/Frontend/Lower.lean`, enabled 3×3 stride-2 SOK conv splitting, and added `MaxPool` & `AveragePool` E2E.
- Pinned `tests/models/resnet18_compact_fp16.onnx` and verified `0 ULP` on live M5 Air (`h17`) across the compact fixture (median 0.145 ms), pretrained ImageNet-1K ResNet-18 (median 1.40 ms, `0/1,000` diffs), and pretrained ResNet-50 (median 4.93–4.97 ms, `0/1,000` diffs after `peRedMul24`).

### Milestone 6 — MobileNetV3 / GoogLeNet / SqueezeNet Ops & Bit-Exact `Conv+Act` Fusion — **Completed** (`cc2dbc2`..`962d4f9`)
- Added `Mul` (elementwise & broadcast), `Sigmoid`, `HardSigmoid`, `HardSwish`, `Concat` (`axis ∈ {1, -3}`), `MaxPool`/`AveragePool` `ceil_mode ∈ {0, 1}`, and generalized bit-exact `Conv+Act` fusion (`fuseConvActBitExactCore`), bringing `compile-onnx` to 15 E2E-verified ONNX ops.
- Pinned `tests/models/mobilenet_v3_compact_fp16.onnx` and `tests/models/inception_compact_fp16.onnx` and extended `tests/ort_diff_test.py`.
- Verified `0 ULP` (`0/1,000` active FP16 diffs, `0/64,000` byte diffs vs. `sim-hwx`, clean `journalctl -k`) on live M5 Air (`h17`) across both compact fixtures and all 7 pretrained ImageNet-1K CNNs (`MobileNetV2-1.0`, `ResNet-18`, `ResNet-50`, `MobileNetV3-Small`, `MobileNetV3-Large`, `GoogLeNet`, `SqueezeNet 1.1`; 15/15 runs in `Vane/Spec/EVIDENCE.md`).

### General 2D Dynamic `Gemm` & `examples/courtyard` Migration — **Completed** (`819c4bf`..`defe447`)
- Added 2D matrix surface lifting and general 2D dynamic `Gemm` (`[M, K] @ [K, N]`, `transA=0, transB=0`, exact finite non-zero FP16 `alpha`, including multi-slice `M > 16`) lowered to `CoreOp.matmul` with unbroken E2E proof.
- Migrated `examples/courtyard` (`[12, 96] @ [96, 4096]`, `alpha = 0.03125`) onto `vane compile-onnx` with zero regression; added ORT differential tests and verified 10/10 probes (297,888 FP16 elements / 595,776 bytes) at `0 ULP` on live M5 Air (`h17`).

### Milestone 7 — Vision Transformer Backbone & Pretrained DeiT-Tiny Showcase — **Completed** (`2b67045`..`278cd21`)
- **M7.0 (`2b67045`):** Replaced the 2,381-LOC `Supported.lean` whitelist with `OnnxCoreSem.lean` + a generic `ValidateBridge.lean` covering all 13 `CoreOp`s.
- **M7.1 (`5d031ed`, `5016ea0`, `2e2acde`):** Added 3D `H=1` `Concat`/`Slice`, bundled `constants.bin` (`StageInputRef.staticConst`), and symmetric runtime `input_packed` packing (`> 3` logical stage inputs across `.off`/`.stages`/`.auto` + Go runner `copy` and `--in-place` execution).
- **M7.2 (`1decc79`, `e097e33`):** Added ONNX spec, lowering, and `0 ULP` E2E proofs for `INT64` initializers, opset threading, `Reshape` (4D/3D/2D + row↔channel bridges), `Transpose` (including proved chunked `H > 128`), `Slice` (opset ≥ 10), general `Concat` (with static-const operands), dynamic batched `MatMul` (2D/3D/4D + `GraphBitExactMatmul4D`-guarded `trA`/`trB` fusion), const-operand `Add`/`Sub`/`Mul`/`Div`, and dynamic `Div`.
- **M7.3 (`dcf7a33`, `f5d2739`):** Added ONNX spec, lowering, and `0 ULP` E2E proofs for `Gelu` (opset ≥ 20), `Reciprocal`, `Sqrt` (`LutSpec.sqrt`), `ReduceMean` (opset `< 18` attr & `≥ 18` input axes), `Softmax` (opset ≥ 13), and `LayerNormalization` (opset ≥ 17), bringing `compile-onnx` to **26 E2E-verified ONNX ops**.
- **M7.4a (`0ba0e71`):** Enforced Linux `accel/ane` `ane_hx_dma_tile` broadcast-DMA compliance in `SyncAndEmit.lean` (omit unused `dim==1` PE source strides for `totalTasks > 1`) and `MemoryPlan.lean` (exact `ane_hx_dma_tile` allocation headroom across `input_const`, `input_packed`, standalone inputs, and BAR 3 scratch).
- **M7.4b (DeiT-Tiny Showcase, ORT Diff & Evidence):** Added `scripts/export_deit_tiny.py`, extended `tests/ort_diff_test.py` across all M7.2/M7.3 ops and a compact 1-block ViT (`150/150` PASS vs ORT FP16), and recorded live **M5 Air (H17, Linux `7.3.0-air-m5-2d03b38ae1d9 aarch64`, `accel/ane` ABI v3)** showcase results on pretrained single-input **DeiT-Tiny** (`deit_tiny_patch16_224`, `[1, 3, 224, 224] -> [1, 1000]`, 12 Transformer blocks `D=192, H=3, d_h=64, MLP=768, S=197, eps=1e-6`, opset 20, `11.02 MiB` ONNX, 513 nodes, 227 initializers):
  - **Compilation (`--target h17 --partition auto`):** `16.28s`, **7 stages / 1,015 tasks** (`[133, 144, 237, 1, 250, 248, 2]`), `12,129,669 B` (`11.57 MiB`) HWX + `712,704 B` `constants.bin`, **7/7 `vane validate --check-tasks` PASS**, `semantic` verification mode.
  - **Live H17 bit-exactness & kernel cleanliness:** **0 / 2,000 logit diff bytes (0 / 1,000 ULP)** vs `vane sim-hwx` and **0 / 64,000 output diff bytes** between `copy` and `--in-place` on both `imagenet_dog.jpg` and `imagenet_tabby.jpg`, with **0 ANE kernel warnings or errors** across 84 load/create/unload events in `dmesg`.
  - **Accuracy & Latency (`--warmup 3 --runs 20`):**
    - `imagenet_dog.jpg`: Top-1 `258 Samoyed` (`9.1250` vs `9.1328` ORT FP16 / `9.1284` PyTorch FP32; vs ORT FP16 `cos = 0.9987, rmse = 0.0525, max_abs = 0.2422`; vs PT FP32 `cos = 0.9987, rmse = 0.0527, max_abs = 0.2442`); median `3.6409 ms` `--in-place` (min `3.3734`, p95 `3.7934`, mean `3.6066`) / `3.6855 ms` `copy` (min `3.5905`, p95 `3.9034`, mean `3.7181`).
    - `imagenet_tabby.jpg`: Top-1 `281 tabby` (`8.0234` vs `8.0078` ORT FP16 / `8.0048` PyTorch FP32; exact 5/5 Top-5 `[281, 285, 282, 287, 700]` matching both ORT FP16 & PT FP32; vs ORT FP16 `cos = 0.9995, rmse = 0.0335, max_abs = 0.1230`; vs PT FP32 `cos = 0.9995, rmse = 0.0330, max_abs = 0.1243`); median `3.5313 ms` `--in-place` (min `3.4147`, p95 `3.6462`, mean `3.5378`) / `3.6965 ms` `copy` (min `3.5299`, p95 `3.8882`, mean `3.7052`).
  - **Verification totals:** `4,093/4,201` axiom-clean theorems (`vane-audit`), `1,087/1,087` Lean tests, `66/66` spec pins, `150/150` ORT FP16 differential tests.
  - **Scope note:** `scripts/export_deit_tiny.py` maps pretrained `timm` weights 1:1 into channels-first `[1, D, 1, S]` layout (single standard `[1, 3, 224, 224]` NCHW input); raw tokens-first `timm` export layout-lifting is planned as follow-on Milestone 7.5.

### Milestone 8 — Quantized & Palettized Weights End-to-End (All 9 Hardware Formats) — **Completed** (`c9b3870`..`42e911b`)
- **M8.1a (`c9b3870`) & M8.1b (`60fe0b1`):** Added static quantized ONNX initializers (`UINT8`, `INT8`, `UINT4`, `INT4`, both `raw_data` LSB-first 4-bit packing and packed `int32_data`), `DequantizeLinear` (opset ≥ 19 for `INT8`/`UINT8` FP16 scale/output, opset ≥ 21 for `INT4`/`UINT4`, per-tensor & per-channel `axis = 0`, optional signed/unsigned ZP, subnormal FP16 scale normalization `scalePexp > 0`), and native quantized `Conv` (`1×1` / `3×3` + SOK `Cout > 512` + bit-exact `Conv+Act` fusion) & static `Gemm` (`transB = 1`) lowering + unbroken E2E soundness proofs (`Vane/Proofs/E2E/SimQuant.lean`) and `Test/OnnxQuant.lean`.
- **M8.2a (`191bbb5`) & M8.2b (`5d033ed`):** Added static `Cast` (`UINT8`/`UINT4 → INT64`, `to = 7`, optional `saturate ∈ {0, 1}`, opset ≥ 21 for `UINT4`) and palettized `Gather` (`pal1`, `pal2`, `pal4`, `pal6`, `pal8` 1D finite FP16 codebooks, direct `INT64` or static `Cast` index tensors, `1×1`/`3×3` `Conv`, static `Gemm`, fused `Conv+Act` incl. 1-op fused `pal4 Conv + HardSigmoid(0.25)`, SOK `Cout = 768 > 512`, and weight sharing) with unbroken E2E soundness proofs into `compileOnnxBytes_e2e_sound`, bringing `compile-onnx` to **29 E2E-verified ONNX ops** across **all 9 native quantized/palettized ANE hardware formats**.
- **M8.3 (`42e911b` — ORT Diff Suite, Quantized DeiT-Tiny Exporter & Live H17 Silicon Verification):**
  - Extended `tests/ort_diff_test.py` with 40 randomized tests across all 9 hardware formats (`INT8`, `UINT8`, `INT4`, `UINT4`, `pal1`, `pal2`, `pal4`, `pal6`, `pal8`, incl. subnormal `scalePexp`, SOK `Cout = 768`, fused/non-fused `Conv+Act`, and compact 1-block quantized ViT in `INT8`/`INT4`/`PAL4`), reaching **`190/190` PASS** vs ORT 1.27.1 FP16.
  - Added `--quant {none,int8,int4,pal4,pal8}` to `scripts/export_deit_tiny.py` (quantizing all 48 Transformer linear modules / 72 `1×1 Conv` ops + `head` `Gemm` = ~96.2% of DeiT-Tiny's 5.7M params while keeping `patch_embed` FP16; `--quant none` preserves FP16 identically).
  - Verified live on **M5 Air (H17, Linux `7.3.0-air-m5-2d03b38ae1d9 aarch64`, `accel/ane` ABI v3)** across all 4 quantized DeiT-Tiny variants (7 stages / 1,015 H17 tasks, `712,704 B` `constants.bin`, 7/7 `vane validate --check-tasks` PASS, `--warmup 3 --runs 20` in `copy` & `--in-place` on `imagenet_dog.jpg` & `imagenet_tabby.jpg`) plus standalone probes for the remaining 5 formats (`uint8`, `uint4`, `pal1`, `pal2`, `pal6`) — **all 9 hardware formats at literal 0 ULP vs `vane sim-hwx`**, `0/64,000` `copy` vs `--in-place` diff bytes, and **0 ANE kernel warnings/errors** across 357 events in `journalctl -k`:

  | DeiT-Tiny Variant | ONNX Size | H17 HWX Size (vs FP16) | `sim-hwx` Diff (`dog` / `tabby`) | `dog` Top-1 (`cos` vs ORT16 / PT32) | `tabby` Top-1 (`cos` vs ORT16 / PT32) | H17 Median `--in-place` (`dog` / `tabby`) |
  | :--- | ---: | ---: | :---: | :--- | :--- | ---: |
  | **FP16 (`none`)** | 11.02 MiB | 11.57 MiB (1.00×) | `0/2,000 B` (0 ULP) | `258 Samoyed` (`0.9987` / `0.9987`) | `281 tabby` (`0.9995` / `0.9995`) | `3.641` / `3.531 ms` |
  | **`int8`** | 5.82 MiB | 6.34 MiB (**1.83×**) | `0/2,000 B` (0 ULP) | `258 Samoyed` (`0.9987` / `0.9985`) | `281 tabby` (`0.9995` / `0.9990`) | `3.548` / `3.733 ms` |
  | **`int4`** | 3.20 MiB | 3.80 MiB (**3.05×**) | `0/2,000 B` (0 ULP) | `258 Samoyed` (`0.9991` / `0.8973`) | `281 tabby` (`0.9995` / `0.8702`) | `3.571` / `3.550 ms` |
  | **`pal4`** | 3.17 MiB | 3.78 MiB (**3.06×**) | `0/2,000 B` (0 ULP) | `258 Samoyed` (`0.9993` / `0.8371`) | `281 tabby` (`0.9997` / `0.8581`) | `3.542` / `3.554 ms` |
  | **`pal8`** | 5.82 MiB | 6.99 MiB (**1.65×**) | `0/2,000 B` (0 ULP) | `258 Samoyed` (`0.9987` / `0.9911`) | `285 Egyptian cat` (`0.9996` / `0.9892`) | `3.509` / `3.533 ms` |

  - **Verification totals:** `4,139/4,249` axiom-clean theorems (`vane-audit`), `1,100/1,100` Lean tests, `66/66` spec pins, `190/190` ORT FP16 differential tests.

### Milestone 9 — LLM Decoder Foundations (`Neg`, `RMSNormalization`, `> 3` Inputs, 1-Block Quantized Decoder) — **Completed** (`f39d104`, `788cef8`, M9.2)
- **M9.1a (`f39d104`, pure Lane A):** Lifted the `> 3` runtime input cap in `Vane/Spec/OnnxGraphSem.lean` (`extractOnnxInputSpecs` accepts any `≥ 1` static-shape FP16 runtime inputs), added `evalOnnxNeg` (opset ≥ 6, 4D/3D/2D) and `evalOnnxRmsNorm` (opset ≥ 23, 2 inputs `[X, Scale]`, `axis`, `epsilon`, `stash_type = 1`) via the exact 6-step ANE CoreIR composition, wired `evalOnnxGraphLlm` into `evalOnnxBytes`, and refreshed the single closure hash in `Test/Audit.lean`.
- **M9.1b (`788cef8`, pure Lane B):** Added `lowerNeg` and `lowerRmsNorm` in `Vane/Frontend/Lower.lean`, proved `lowerNeg_sim` and `lowerRmsNorm_sim` unbroken into `compileOnnxBytes_e2e_sound` (`0 sorry`, standard axioms only), bringing `compile-onnx` to **31 E2E-verified ONNX ops**, and added `Test/OnnxLlm.lean` covering `Neg`, `RMSNormalization`, 6-input/3-output packed & partitioned chains, and compact 1-block quantized LLM decoders in both prefill (`W > 1`) and decode (`W = 1`, 4D `M = 1` batched `MatMul`) modes.
- **M9.2 (ORT Diff Tests, Live H17 Silicon Verification & Evidence):**
  - Extended `tests/ort_diff_test.py` with multi-output / `from:packed` support and 19 new tests (`Neg` 4D/3D/2D + edge FP16 values at 0 ULP, opset-23 `RMSNormalization` 11/11 tests directly vs ORT 1.27.1 FP16 at `max_ulp <= 2`, 6-input/3-output packed & 2-stage partitioned graphs, and compact 1-block quantized LLM decoder Prefill `W=8, P=4` & Decode `W=1, P=8`), reaching **`209/209` PASS** across `h16` and `h17`.
  - Verified live on **MacBook Neo (H17, Linux `7.3.0-neo-aurora-wip-audio-dcp-s2r-integ-fresh`, `/dev/accel/accel0`, `accel/ane` ABI v3)** with `vane-runner run-chain --in-place --warmup 5 --runs 20 --max-ulp 0` across both 1-block quantized (`INT4` + `PAL4`) LLM decoder bundles (`D=128, H_q=4, H_kv=2, d_h=32, MLP=128`, 6 runtime inputs via `from:packed` + `512 B` `constants.bin`, 3 outputs `[y, k_new, v_new]`, `verification=semantic`, `vane validate --check-tasks` PASS, **0 ANE kernel warnings/errors** in `dmesg`):
    - **Prefill (`W=16, P=16, T=32`):** 1 stage / **93 H17 tasks**, `137,383 B` HWX, median **`0.176 ms`** (`min 0.103`, `p95 0.300`), **`0 / 16,384 B` diffs (`0 ULP`)** vs `vane sim-hwx` across `[y, k_new, v_new]` (`max_abs <= 0.000977` vs ORT FP16).
    - **Decode (`W=1, P=15, ctx=16`, 4D `M=1` batched `MatMul`):** 1 stage / **89 H17 tasks**, `137,383 B` HWX, median **`0.124 ms`** (`min 0.101`, `p95 0.226`), **`0 / 12,288 B` diffs (`0 ULP`)** vs `vane sim-hwx` across `[y, k_new, v_new]` (`max_abs <= 0.000977` vs ORT FP16).
  - **Verification totals:** `4,203/4,313` axiom-clean theorems (`vane-audit`), `1,110/1,110` Lean tests, `66/66` spec pins, `209/209` ORT FP16 differential tests.

### Milestone 10 — End-to-End `SmolLM2-135M-Instruct` on Live H17 Silicon — **Completed** (`945ece9`, `7dbe3b2`, M10.2)
- **M10.1 (`945ece9`, `7dbe3b2`):** Added persistent `ane.PreparedChain` multi-step lifecycle API in `internal/ane/`, zero-dependency pure-Go Byte-Level BPE tokenizer in `internal/tokenizer/` (compatible with SmolLM2, Qwen2.5, Llama-3, and GPT-2 `tokenizer.json`, including `Digits` + `ByteLevel` pre-tokenizers and streaming UTF-8 decoding), and pure-Go autoregressive inference CLI `cmd/vane-llm/` (`model.json` manifest loader, host KV-cache slot writes, RoPE + causal mask packing, chunked prefill + single-token decode, and greedy/top-k/top-p sampling).
- **M10.2 (Offline Verified Exporter, Tokenizer Cross-Check & Live MacBook Neo H17 Verification):**
  - Added `scripts/export_llm_decoder.py` (NumPy + stdlib only, pure-Python single/sharded safetensors reader supporting `BF16`/`F16`/`F32`, Llama/SmolLM2 + Qwen2.5-ready optional QKV bias, opset-23 `RMSNormalization(axis=1)` for `W=1` decode & `final_norm`, transpose-free channels-first `ReduceMean(axes=[1])` RMSNorm for `W>1` prefill, DMA-aligned chunked KV transpose for `prefill_len=32`, exact scale-invariant FP16 RMSNorm pre-scaling `alpha = 2^-7` for layers `>= 1` & `final_norm` to prevent `x^2` overflow on BF16-trained outlier activations up to `|x| ~ 26,000`, parallel `vane compile-onnx --partition auto`, and mandatory `verification == "semantic"` + `vane validate --check-tasks`).
  - Cross-checked `internal/tokenizer` against HuggingFace `tokenizers` on the real `SmolLM2-135M-Instruct` `tokenizer.json` across 25 diverse prompts (plain English, ChatML template, digits, prices, contractions, Rust/Python code, whitespace/CRLF, UTF-8/Japanese/emoji, special tokens): **25/25 exact match** on token IDs, `Decode`, and `StreamDecoder`.
  - Compiled full 30-layer **`HuggingFaceTB/SmolLM2-135M-Instruct`** (`D=576, H_q=9, H_kv=3, d_h=64, MLP=1536, vocab=49,152, ctx_len=256, prefill_len=32, layers_per_chunk=2`, per-channel symmetric `int8` decoder + `int8` `lm_head`, 6×8192 vocab chunks) in `43.4s` into **37 chains / 51 stages / 7,283 H17 tasks** (`234.58 MiB` HWX, `296.53 MiB` total bundle, 37/37 `vane validate --check-tasks` PASS, `verification=semantic`).
  - Verified live on **MacBook Neo (H17, Linux `7.3.0-neo-aurora-wip-audio-dcp-s2r-integ-fresh`, `/dev/accel/accel0`, `accel/ane` ABI v3)** with **0 ANE kernel warnings/errors** in `dmesg`:
    - **Real-weight 0-ULP silicon verification (`vane-runner run-chain --in-place --warmup 2 --runs 5 --max-ulp 0` vs `vane sim-hwx`):** **4/4 chains, 12/12 output tensors, `685,568/685,568` bytes (`342,784/342,784` FP16 elements) exact (0 ULP)**: `decode/chunk_00` (1 stage / 219 tasks, `0/38,400 B` diffs, median `1.745 ms`), `prefill/chunk_00` (1 stage / 255 tasks, `0/86,016 B` diffs, median `1.122 ms`), `final_norm` (1 stage / 7 tasks, `0/36,864 B` diffs, median `0.106 ms`), and `lm_head/chunk_00` (1 stage / 16 tasks, `0/524,288 B` diffs, median `0.467 ms`).
    - **Live pure-Go `cmd/vane-llm` autoregressive text generation (`--in-place`, zero Python on device):** pure 32-token prefill **`27.56 ms` (`1,161.2 tok/s`)**; greedy decode **`48.08–50.96 tok/s` (`19.62–20.80 ms/tok`)** across real ChatML prompts (`"What is the capital of France?"` → `"The capital of France is indeed Paris."`, step-0 logits vs FP32 ref `cos = 0.9835` with exact Top-1/Top-2 `[504 'The', 38634 'Paris']`; ANE explanation prompt → coherent 36-token explanation at `48.08 tok/s`; Python prime prompt → `50.12 tok/s`; sampled `temp=0.7, seed=7` story → `35.52 tok/s`).
  - **Verification totals:** `4,203/4,313` axiom-clean theorems (`vane-audit`, 93 evidence rows), `1,110/1,110` Lean tests, `66/66` spec pins, `209/209` ORT FP16 differential tests.

### Milestone 11 — End-to-End `Qwen2.5-0.5B-Instruct` on Live H17 Silicon — **Completed** (`9f99d54`, M11.2)
- **M11.1 (`9f99d54`):** Added zero-dependency pure-Go Unicode NFC normalizer (UAX #15 canonical decomposition, CCC reordering, Hangul Jamo composition, composition exclusions, preserving invalid UTF-8) in `internal/tokenizer/` for Qwen2.5's `tokenizer.json` (`NFC` normalizer + single-digit pre-tokenizer + `151,936`-token vocab), and exposed `--mask-value` (`-10000.0`) in `scripts/export_llm_decoder.py` (emitting `mask_value` into `model.json` consumed by `cmd/vane-llm/`).
- **M11.2 (Full 24-Layer Export, Aperture-Aware `cmd/vane-llm`, Live MacBook Neo H17 0-ULP & Generation Verification):**
  - Hardened `internal/tokenizer/bpe_test.go` (`TestNormalizeNFC`) with true same-CCC blocking, Hangul combining-mark blocking, Devanagari composition exclusion, equal-CCC ordering stability, and non-starter-before-starter UAX #15 edge cases.
  - Added automatic `ENOSPC`-aware phase-swapped prefill/decode and ping-pong on-demand `lm_head` streaming (plus per-component timing breakdown and `TestENOSPCPhaseSwapAndStreamLMHead`) to `cmd/vane-llm/engine.go` so models exceeding H17's ~`384 MiB` simultaneous loaded-program aperture run out-of-the-box without losing full `int8` precision or regressing smaller resident models.
  - Compiled full 24-layer **`Qwen/Qwen2.5-0.5B-Instruct`** (`D=896, H_q=14, H_kv=2, d_h=64, MLP=4864, vocab=151,936, ctx_len=512, prefill_len=32, layers_per_chunk=1, rope_theta=1e6`, QKV bias, 7:1 GQA, `rms_prescale=0.03125` [`2^-5`], `mask_value=-10000.0`, per-channel symmetric `int8` decoder + `int8` `lm_head` chunked at `32,768`) in `81.5s` into **54 chains / 54 stages / 7,548 H17 tasks** (`818.98 MiB` HWX, `259.66 MiB` `embed.bin`, `1,092.41 MiB` total bundle, 54/54 `vane validate --check-tasks` PASS, `verification=semantic`).
  - Verified live on **MacBook Neo (H17, Linux `7.3.0-neo-aurora-wip-audio-dcp-s2r-integ-fresh`, `/dev/accel/accel0`, `accel/ane` ABI v3)** with **0 ANE kernel warnings/errors** in `dmesg`:
    - **Real-weight 0-ULP silicon verification (`vane-runner run-chain --in-place --warmup 2 --runs 5 --max-ulp 0` vs `vane sim-hwx`):** **5/5 chains, 11/11 output tensors, `2,343,936/2,343,936` bytes (`1,171,968/1,171,968` FP16 elements) exact (0 ULP)**: `decode/chunk_00` (`L0`, 1 stage / 140 tasks, `0/57,856 B` diffs, median `1.355 ms`), `decode/chunk_01` (`L1` prescaled `1/32`, 1 stage / 142 tasks, `0/57,856 B` diffs, median `1.107 ms`), `prefill/chunk_00` (`L0`, `W=32, P=480`, 1 stage / 158 tasks, `0/73,728 B` diffs, median `1.297 ms`), `final_norm` (`1/32` prescaled, 1 stage / 7 tasks, `0/57,344 B` diffs, median `0.111 ms`), and `lm_head/chunk_00` (`vocab 0..32767`, 1 stage / 64 tasks, `0/2,097,152 B` diffs, median `1.347 ms`).
    - **Live pure-Go `cmd/vane-llm` autoregressive text generation (`--in-place`, zero Python on device):** multi-chunk pure ANE prefill (`W_p=32`) **64-token `67.54 ms` (`947.7 tok/s`)** & **96-token `120.24 ms` (`798.4 tok/s`)**; pure ANE decode compute **`45.76 ms/tok` (`21.85 tok/s`)** (`39.69 ms/tok` 24 decode chunks + `0.24 ms/tok` `final_norm` + `5.82 ms/tok` 5 `lm_head` chunks), end-to-end wall decode **`2.04–2.20 tok/s` (`453.8–489.8 ms/tok`)** incl. `415.7 ms/tok` ping-pong `lm_head` swap; step-0 full `151,936`-vocab logits vs FP32 ref **`cos = 0.999558`, `rmse = 0.1337`, exact 5/5 Top-5** `[785 'The', 59604 'Paris', 2121 'As', 39572 'London', 40 'I']`; coherent responses across English Q&A (`"The capital of France is Paris."` [eos]), Python `is_prime`, compiler explanation, NFD-accented French (`"Re\u0301ponds"` → live pure-Go NFC → `"Paris est la capitale de la France."` [eos]), Chinese (`"编译器是将高级语言源代码转换为机器可执行代码的程序。"` [eos]), and sampled Mars cat story (`temp=0.7, seed=7` [eos]).
  - **Verification totals:** `4,203/4,313` axiom-clean theorems (`vane-audit`, 94 evidence rows), `1,110/1,110` Lean tests, `66/66` spec pins, `209/209` ORT FP16 differential tests.

### Milestone 12 — 100% Resident Mixed-Precision `Qwen2.5-0.5B-Instruct` on Live H17 Silicon — **Completed** (`bdbdc13`, M12.2)
- **M12.1 (`bdbdc13`):** Added backwards-compatible mixed-precision projection/layer flags (`--attn-quant`, `--ffn-gate-up-quant`, `--ffn-down-quant`, `--int8-layers`) and deterministic vectorized per-channel INT4 MSE scale clipping (`--int4-clip mse`, searching `alpha ∈ [0.70, 1.00]` minimizing `||w - s*q||_2^2` with normal FP16 scales `>= 2^-14`) to `scripts/export_llm_decoder.py`, keeping `model.json` and the compiler/TCB completely unchanged.
- **M12.2 (Full 24-Layer Resident Export, Live MacBook Neo H17 0-ULP & 12× Wall-Decode Speedup Verification):**
  - Compiled full 24-layer mixed-precision **`Qwen/Qwen2.5-0.5B-Instruct`** (`attn=int8`, `ffn_gate_up=int4(mse)`, `ffn_down=int4(mse)`, 16 protected full-`int8` layers `0,2-3,5,9,12-17,19-23`, `lm_head=int4(mse)` chunked at `32,768`, `ctx_len=512, prefill_len=32, rms_prescale=0.03125, mask_value=-10000.0`) in `74.9s` into **54 chains / 54 stages / 7,516 H17 tasks** with **`377,881,580 B` (`360.38 MiB`) resident decode+norm+lm_head HWX** (`654.90 MiB` total HWX incl. `294.53 MiB` prefill, `259.66 MiB` `embed.bin`, `928.32 MiB` total bundle, 54/54 `vane validate --check-tasks` PASS, `verification=semantic`), fitting **100% resident inside H17's ~`384 MiB` simultaneous loaded-program aperture**.
  - Verified live on **MacBook Neo (H17, Linux `7.3.0-neo-aurora-wip-audio-dcp-s2r-integ-fresh`, `/dev/accel/accel0`, `accel/ane` ABI v3)** with **0 ANE kernel warnings/errors** (`0` new `dmesg` lines):
    - **Real-weight 0-ULP silicon verification (`vane-runner run-chain --in-place --warmup 2 --runs 5 --max-ulp 0` vs `vane sim-hwx`):** **5/5 chains, 11/11 output tensors, `3,621,888/3,621,888` bytes (`1,810,944/1,810,944` FP16 elements) exact (0 ULP)**: `decode/chunk_04` (`L4`, `attn=int8, ffn=int4(mse)`, 1 stage / 140 tasks, `8.13 MiB`, `0/57,856 B` diffs, median `1.510 ms`), `prefill/chunk_04` (`L4`, `W=32, P=480`, 1 stage / 158 tasks, `8.13 MiB`, `0/73,728 B` diffs, median `1.388 ms`), `lm_head/chunk_00` (`vocab 0..32767`, `int4(mse)`, 1 stage / 64 tasks, `14.19 MiB`, `0/2,097,152 B` diffs, median `0.962 ms`), `lm_head/chunk_04` (`vocab 131072..151935`, `int4(mse)`, 1 stage / 41 tasks, `9.06 MiB`, `0/1,335,296 B` diffs, median `0.704 ms`), and `decode/chunk_00` (`L0`, protected `int8`, 1 stage / 140 tasks, `14.34 MiB`, `0/57,856 B` diffs, median `1.282 ms`).
    - **Live resident pure-Go `cmd/vane-llm` autoregressive generation (`--in-place`, zero Python on device):** **ZERO `lm_head` swaps per token (`lm_head_swap_ms = 0.00 ms`)** across all runs; greedy end-to-end wall decode **`23.59–26.59 tok/s` (`37.61–42.38 ms/tok`)** — **11.6–12.1× faster** than M11.2's `2.04–2.20 tok/s` (95-step Python `is_prime` breakdown: **`26.40 tok/s` / `37.88 ms/tok`** = `31.58 ms` 24 decode chunks + `0.26 ms` `final_norm` + `4.98 ms` 5 `lm_head` chunks + `0.00 ms` swap + `1.06 ms` host); multi-chunk pure ANE prefill (`W_p=32`) **64-token `74.03 ms` (`864.5 tok/s`, phase swap `2,229.53 ms`)** & **96-token `109.16 ms` (`879.4 tok/s`, phase swap `2,225.85 ms`)**; step-0 full `151,936`-vocab logits vs FP32 ref **`cos = 0.986201`, `rmse = 0.7717`, `max_abs = 3.8778`, exact 4/5 Top-5 order match** `[785 'The', 59604 'Paris', 2121 'As', 39572 'London']` (#5 `49000 'France'`); outputs across English Q&A (`"The capital of France is Paris."` [eos, `26.34 tok/s`]), Python `is_prime` (`26.40 tok/s`), compiler explanation (`23.59 tok/s` [eos]), French NFD (`"Re\u0301ponds"` → live pure-Go NFC token `50123` → `"L'Île de France est la capitale de la France."` [eos, `24.32 tok/s`; fluent French with minor INT4 factual drift vs M11 full-`int8`'s `"Paris est la capitale de la France."`, naming the region instead of the city]), Chinese (`"编译器是将高级语言源代码转换为机器语言的目标代码的程序。"` [eos, `26.59 tok/s`]), and sampled Mars cat story (`temp=0.7, seed=7`, `14.52 tok/s` [eos]).
  - **Verification totals:** `4,203/4,313` axiom-clean theorems (`vane-audit`, 95 evidence rows), `1,110/1,110` Lean tests, `66/66` spec pins, `209/209` ORT FP16 differential tests.

### Milestone 13 — End-to-End Full-FP16 `Whisper-Tiny` & `Whisper-Base` Speech-to-Text on Live H17 Silicon — **Completed** (`6184563`, `01eaed5`, `ce52753`, M13.3)
- **M13.1a (`6184563`, pure Lane A):** Extended `Vane/Spec/OnnxGraphSem.lean` with native 1D `Conv` (`[1, C, W]` with `kernel_shape=[k]`, `strides=[s]`, `pads=[pL, pR]`, dense/depthwise & quantized/palettized weights), multi-output `Split` (equal `num_outputs` and explicit `split` sizes), `Unsqueeze`, and `Squeeze`, bringing `compile-onnx` to **34 E2E-verified ONNX ops** (+ native 1D `Conv`), and refreshed the single closure hash in `Test/Audit.lean`.
- **M13.1b (`01eaed5`, pure Lane B):** Lowered and proved native 1D `Conv`, multi-output `Split`, `Unsqueeze`, and `Squeeze` unbroken into `compileOnnxBytes_e2e_sound` (`0 sorry`, standard axioms only), reaching `4,238` theorems in `Vane.Proofs` (`4,348` total across `Vane.*`) and `1,118/1,118` Lean tests.
- **M13.2 (`ce52753`):** Extended `tests/ort_diff_test.py` with 22 randomized tests covering 1D `Conv` (dense/depthwise/stride-2/quantized), `Split`, `Unsqueeze`, `Squeeze`, and a compact end-to-end Whisper encoder+cross-attention decoder block (`231/231` PASS vs ORT FP16), and added offline verified exporter `scripts/export_whisper.py` (NumPy + stdlib only, emitting `encoder_stem`, `encoder/chunk_XX`, `cross_kv`, `decoder/chunk_XX`, `final_norm`, `lm_head/chunk_XX`, `embed.bin`, `enc_pos_embed.bin`, `dec_pos_embed.bin`, `whisper.json`).
- **M13.3 (Pure-Go `cmd/vane-whisper`, Live MacBook Neo H17 0-ULP & Real Speech Transcription Verification):**
  - Cross-checked `internal/tokenizer` against HuggingFace `tokenizers` on `openai/whisper-tiny`'s `tokenizer.json` across 22 cases (Whisper special tokens, timestamps, English, punctuation, contractions, numbers, multilingual UTF-8, emojis): **22/22 exact match** on `Encode`, `Decode`, and `StreamDecoder`.
  - Implemented zero-dependency pure-Go `cmd/vane-whisper/` (`manifest.go`, `mel.go`/`mel_test.go` with RIFF/WAVE PCM reader + 400-point mixed-radix FFT + Slaney Mel filterbank supporting `n_mels ∈ {80, 128}` matching official OpenAI `mel_filters.npz` to **`max_abs = 1.192e-7`** on real speech, `engine.go`/`main.go`/`engine_test.go` with persistent `ane.PreparedChain`, automatic `ENOSPC`-aware phase-swapped encode/decode + streaming-encode fallback for H17's 13-slot program limit, `generation_config.json` `suppress_tokens`/`begin_suppress_tokens`, and streaming BPE output).
  - Compiled full-FP16 **`openai/whisper-tiny`** (`5.6s`, **13 chains / 17 stages / 1,677 H17 tasks**, `72.17 MiB` HWX, `115.38 MiB` bundle) and **`openai/whisper-base`** (`9.8s`, **16 chains / 22 stages / 2,476 H17 tasks**, `138.85 MiB` HWX, `196.35 MiB` bundle), 100% `verification=semantic` and `vane validate --check-tasks` PASS.
  - Verified live on **MacBook Neo (H17, Linux `7.3.0-neo-aurora-wip-audio-dcp-s2r-integ-fresh`, `/dev/accel/accel0`, `accel/ane` ABI v3)** with **0 ANE kernel warnings/errors** in `dmesg`:
    - **10-chain real-weight 0-ULP silicon verification (`vane-runner run-chain --in-place --warmup 2 --runs 5 --max-ulp 0` vs `vane sim-hwx` on real JFK speech audio):** **10/10 chains, 36/36 output tensors, `35,236,864/35,236,864` bytes (`17,618,432/17,618,432` FP16 elements) exact (`0 ULP`)**:
      - `Whisper-Tiny` (`0/12,614,656 B` diffs): `encoder_stem` (`1.080 ms`), `encoder/chunk_00` (`S=1500` attention, `20.741 ms`), `cross_kv` (8 outputs, `2.856 ms`), `decoder/chunk_00` (5 outputs, `1.765 ms`), `lm_head/chunk_00` (`0.376 ms`).
      - `Whisper-Base` (`0/22,622,208 B` diffs): `encoder_stem` (`0.753 ms`), `encoder/chunk_00` (`S=1500` attention, `34.187 ms`), `cross_kv` (12 outputs, `5.683 ms`), `decoder/chunk_00` (5 outputs, `1.359 ms`), `lm_head/chunk_00` (`3.439 ms`).
    - **Live end-to-end real speech transcription (`cmd/vane-whisper --in-place`, zero Python on device):**
      - **`Whisper-Tiny`:** `jfk.wav` (`11.0s`) → `" And so my fellow Americans ask not what your country can do for you, ask what you can do for your country."` (`cos = 0.999931`, `encoder = 111.80 ms`, `decode = 53.22 tok/s`, total `1,131 ms` = **`26.52×` realtime** 30s / `9.73×` clip); `libri_test.wav` (`2.87s`) → `" The child almost hurt the small dog."` (`8/8` tokens exact vs FP32, `cos = 0.999964`, total `917 ms` = **`32.71×` realtime** 30s / `3.13×` clip).
      - **`Whisper-Base`:** `jfk.wav` (`11.0s`) → `" And so my fellow Americans, ask not what your country can do for you, ask what you can do for your country."` (`25/25` tokens exact vs FP32, `cos = 0.999997`, `encoder = 237.60 ms`, `decode = 27.83 tok/s`, total `2,014 ms` = **`14.90×` realtime** 30s / `5.46×` clip); `libri_test.wav` (`2.87s`) → `" The child almost hurt the small dog."` (`8/8` tokens exact vs FP32, `cos = 0.999999`, total `1,460 ms` = **`20.54×` realtime** 30s / `1.97×` clip).
  - **Verification totals:** `4,238/4,348` axiom-clean theorems (`vane-audit`, 96 evidence rows), `1,118/1,118` Lean tests, `66/66` spec pins, `231/231` ORT FP16 differential tests.

### Milestone 14 — End-to-End 100% Resident Full-FP16 `Moonshine-Tiny` & `Moonshine-Base` ASR on Live H17 Silicon — **Completed** (`39bb837`, `b2be505`, `20e7494`, M14.3)
- **M14.1a (`39bb837`, pure Lane A):** Extended `Vane/Spec/OnnxGraphSem.lean` with `Tanh` (opset ≥ 6, 4D/3D/2D), `GroupNormalization` (opset ≥ 21, 3D/4D, `G=1` & `G>1`), rank-polymorphic `Sigmoid` (4D/3D/2D), and generalized FP16 1D `Conv` (`1 ≤ K ≤ 16`, arbitrary stride `S ≥ 1`, `group ∈ {1, Cin}`), bringing `compile-onnx` to **36 E2E-verified ONNX ops**, and refreshed the single closure hash in `Test/Audit.lean`.
- **M14.1b (`b2be505`, pure Lane B):** Lowered and proved `Tanh` (incl. `Conv+Tanh`), `GroupNormalization`, rank-polymorphic `Sigmoid`, and extended 1D `Conv` (incl. H-axis `k=7, s=3` with chunked HW transpose for `hout > 128`) unbroken into `compileOnnxBytes_e2e_sound` (`0 sorry`, standard axioms only).
- **M14.2 (`20e7494`):** Extended `tests/ort_diff_test.py` with 20 randomized tests (`251/251` PASS across `h16` and `h17`) and added offline verified exporter `scripts/export_moonshine.py` (NumPy + stdlib only, emitting framed 1D `Conv` stem + `Tanh` + `GroupNormalization(G=1)` + offline interleaved→half-split partial RoPE weight permutation + precomputed `cross_kv` + W=1 SwiGLU decoder + `final_norm` + single-chunk 32,768-vocab tied `lm_head`).
- **M14.3 (Pure-Go SentencePiece BPE, Pure-Go `cmd/vane-moonshine`, Live MacBook Neo H17 0-ULP & 100% Resident Speech Transcription):**
  - Extended `internal/tokenizer` with zero-dependency pure-Go SentencePiece BPE (`Prepend`/`Replace` normalizers, `null`/`Metaspace` pre-tokenizers, `byte_fallback` `<0x00>`–`<0xFF>` + `fuse_unk`, `Replace`/`ByteFallback`/`Fuse`/`Strip`/`Metaspace` decoders with incremental UTF-8 `StreamDecoder` assembly, keeping 100% backward compatibility with ByteLevel tokenizers and strict fail-closed validation), matching HuggingFace Rust `tokenizers` identically on `/tmp/m14_moonshine_hf/{tiny,base}/tokenizer.json`.
  - Implemented zero-dependency pure-Go `cmd/vane-moonshine/` (`manifest.go`, `pcm.go`/`pcm_test.go`, `lifecycle.go`, `engine.go`/`engine_test.go`, `main.go`) with 32-bit-safe WAV PCM parsing, zero-arithmetic 127-sample overlapping `conv1` framing, valid-length `enc_mask`/`cross_mask` masking, precomputed partial-RoPE surfaces, persistent `ane.PreparedChain` execution with `ENOSPC` phase-swap & streaming-encode fallback, and verified zero FD/mmap leaks.
  - Compiled full-FP16 **`UsefulSensors/moonshine-tiny`** (`5.4s`, **13 chains / 13 stages / 1,761 H17 tasks**, `53.09 MiB` HWX, `74.14 MiB` bundle) and **`UsefulSensors/moonshine-base`** (`9.1s`, **16 chains / 16 stages / 2,365 H17 tasks**, `119.40 MiB` HWX, `149.16 MiB` bundle), 100% `verification=semantic` and `vane validate --check-tasks` PASS.
  - Verified live on **MacBook Neo (H17, Linux `7.3.0-neo-aurora-wip-audio-dcp-s2r-integ-fresh`, `/dev/accel/accel0`, `accel/ane` ABI v3)** with **0 ANE kernel warnings/errors** in `dmesg`:
    - **12-chain real-weight 0-ULP silicon verification (`vane-runner run-chain --in-place --warmup 2 --runs 5 --max-ulp 0` vs `vane sim-hwx` across all 6 distinct graph topologies per model):** **12/12 chains, 46/46 outputs, `15,620,096/15,620,096` bytes (`7,810,048/7,810,048` FP16 elements) exact (`0 ULP`, 60/60 deterministic runs)**:
      - `Moonshine-Tiny` (`0/6,604,800 B` diffs): `encoder_stem` (`125.743 ms`), `encoder/chunk_00` (`2.896 ms`), `cross_kv` (12 outputs, `1.807 ms`), `decoder/chunk_00` (5 outputs, `0.804 ms`), `final_norm` (`0.096 ms`), `lm_head/chunk_00` (`0.457 ms`).
      - `Moonshine-Base` (`0/9,015,296 B` diffs): `encoder_stem` (`252.815 ms`), `encoder/chunk_00` (`2.756 ms`), `cross_kv` (16 outputs, `2.797 ms`), `decoder/chunk_00` (5 outputs, `1.039 ms`), `final_norm` (`0.091 ms`), `lm_head/chunk_00` (`0.599 ms`).
    - **Live 100% resident end-to-end speech transcription (`cmd/vane-moonshine --in-place`, `phase_swap_ms = 0.00 ms`, zero Python on device):**
      - **`Moonshine-Tiny`:** `jfk.wav` (`10.0s`) → `"And so my fellow Americans ask not what your country can do for you, ask what you can do for your."` (22/22 prefix tokens exact vs FP32 + trailing `.`, `75.08 tok/s`, total `367.74 ms` = **`27.19×` realtime**); `beckett.wav` (`9.963s`) → `"Ever tried ever failed, no matter, try again, fail again, fail better."` (all words exact vs FP32 + 1 comma, warm `78.93 tok/s`, total `275.50 ms` = **`36.16×` realtime**); `beckett_4s.wav` (`4.0s`, `valid_enc=165/415`) → `"Ever tried ever failed, no matter."` (**8/8 tokens exact** vs unpadded FP32, `306.28 ms` = `13.06×` realtime).
      - **`Moonshine-Base`:** `jfk.wav` (`10.0s`) → `"And so my fellow Americans ask not what your country can do for you ask what you can do for your"` (**21/21 tokens exact** vs FP32, `33.69 tok/s`, total `874.32 ms` = **`11.44×` realtime**); `beckett.wav` (`9.963s`) → `"Ever tried ever failed, no matter try again fail again fail better."` (**14/14 tokens exact** vs FP32, warm `35.21 tok/s`, total `588.96 ms` = **`16.92×` realtime**); `beckett_4s.wav` (`4.0s`, `valid_enc=165/415`) → `"Ever tried ever failed, no matter."` (**8/8 tokens exact** vs unpadded FP32, `499.62 ms` = `8.01×` realtime).
  - **Verification totals:** `4,096/4,193` axiom-clean theorems (`vane-audit`, 97 evidence rows), `62/62` spec pins, `251/251` ORT FP16 differential tests.

### Future Milestones — Real-Model-Driven Expansion (Upcoming)
- **Milestone 15 (`Whisper-Large-v3-Turbo`):** Quantized (`int8`/`int4`) 128-mel 809M Whisper ASR on ANE.
- **Milestone 16 (`Parakeet-TDT-0.6B`):** FastConformer + Token-and-Duration Transducer (TDT) ASR on ANE.
- **Milestone 7.5:** Raw tokens-first `timm` ViT/DeiT ONNX export layout-lifting without requiring channels-first `[1, D, 1, S]` graph rewriting at export time.
- Repeat Lane A → Lane B only for ops concretely needed by each target model, without breaking `compileOnnxBytes_e2e_sound` or adding speculative ops.

---

## 7. Adversarial Review Checklist (For Every `wip/v3` PR)

1. **No parser/CLI/serializer/runner bypass:** Are `Main.lean`, `Vane/Cli/Emit.lean` (+ any arg/JSON helpers it calls), `Vane/Frontend/Onnx.lean`, and `vane-runner` pinned in `spec-pins.sha256`? Does `VerifiedUnifiedChain` prove `unifiedChainKindSlotHwx? kind i = some stageHwx[i].hwx` (`stageHwxEq`)? Does `vane-runner` enforce `verification == "semantic"` and `requires_non_nan_inputs` / `requires_ne_norm_inputs`?
2. **No Lean codegen divergence:** Does `Test/Audit.lean` check `Vane.*` + `Main` for `unsafe`, `.opaqueInfo` (`partial`), `@[implemented_by]`, `@[extern]`, `@[csimp]`, standard axioms only, and `Lean.Loop.forIn` restricted to the frozen 6-module TCB + `Float16`?
3. **No `import all` or private-constructor forgery:** Is `checkImportAllPure` still active across all production code?
4. **No vacuity or hidden hypotheses:** Does `compileOnnxBytes_e2e_sound` prove **progress (`∃ outSurfs`) + correctness** over valid complete hardware schedules, with `Relu`/`neNorm` domains honestly stated and checked by ORT differential tests and pinned `tests/models/*.onnx`?
5. **No unpinned transitive spec/governance mutation:** Does `Test/Audit.lean` check the **1** transitive closure hash of `compileOnnxBytes_e2e_sound` (stopping only at `compileOnnxBytes`), and are `Test/Audit.lean`, `flake.nix`, `lakefile.toml`, and `tests/models/` pinned in `spec-pins.sha256`?
6. **No silent `CoreIR ↔ HWX` weakening:** Does `SafeUnifiedChain` still route through the exact 6-module `Vane/Verify.lean` TCB (`Verify`, `Binary`, `TaskStream`, `Hwx`, `Register`, `Reach`), and does `runUnifiedChainConcurrent` still cover concurrent execution?
