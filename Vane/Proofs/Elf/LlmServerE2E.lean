module

public import Vane.Elf.LlmServerEmit

import all Vane.Elf.LlmBundle
import all Vane.Elf.LlmServerEmit
import Vane.Proofs.Elf.LlmSpecProps
import Vane.Proofs.Elf.LlmStartupShutdown
import Vane.Proofs.Elf.LlmRequest
import Vane.Proofs.Elf.ServerStepComb
import Vane.Proofs.Elf.LlmPlanAssemble
import Vane.Proofs.Elf.LlmRequestDispatch

public section

/-!
# Whole-Process LLM → Persistent `VaneServer` ELF64 Soundness Theorem (`Vane.Proofs.Elf.LlmServerE2E`)

Assembles the permanent top-level soundness theorem:
```lean
theorem compileLlmToServerElf_e2e_sound :
    Vane.Spec.S_compileLlmToServerElf_e2e_sound @Vane.Elf.compileLlmToServerElf
```
combining:
1. Compile-time metadata, `spec.Valid`, `LlmModelChunksTotal spec`, 16 KiB-aligned external weights
   bundle, canonical `SHM_SLOT` layout, valid `LlmExecPlanCounts`, and `1 ≤ numProgs ≤ 1019`
   (`LlmSpecProps.compileLlmToServerElf_chunksTotal`).
2. Full compiled plan witness (`LlmPlan.compileLlmToServerElf_plan`).
3. Universal 16 KiB ELF page safety (`LlmLayout.compileLlmToServerElf_elf16KPageSafe`).
4. Non-vacuity via `.freeSlot 0 0` on `initLlmServerState spec` and `LlmLoader.exists_llmSrvInitValid`.
5. All 6 clauses of `S_vaneServer_e2e_sound (target := .h17)`:
   - Clause (0): host-environment closure (`LlmInv.llmServerInv_clause0`)
   - Clause (1): load-once healthy startup (`LlmStartupShutdown.llm_startup_ok`)
   - Clause (2): fail-closed startup on `deviceFault` (`LlmStartupShutdown.llm_startup_fault`)
   - Clause (3): per-request `Responsive` streaming (`LlmRequest.llm_responsive`)
   - Clause (4): clean `EOF` shutdown (`LlmRequest.llm_shutdown_eof`)
   - Clause (5): truncated framing shutdown (`LlmRequest.llm_shutdown_trunc`)
6. Full multi-slot `BatchNonInterference` (`LlmSpecProps.llmDecodeBatch_batchNonInterference`).
-/

namespace Vane.Proofs.Elf.LlmServerE2E

open Vane.Spec
open Vane.Spec.VaneMachine
open Vane.Elf
open Vane.Proofs.Elf.LlmSpecProps
open Vane.Proofs.Elf.LlmLayout
open Vane.Proofs.Elf.LlmLoader
open Vane.Proofs.Elf.LlmPlan
open Vane.Proofs.Elf.LlmInv
open Vane.Proofs.Elf.LlmStartupShutdown
open Vane.Proofs.Elf.LlmRequest

/-- Permanent top-level end-to-end soundness theorem for `Vane.Elf.compileLlmToServerElf`. -/
theorem compileLlmToServerElf_e2e_sound :
    Vane.Spec.S_compileLlmToServerElf_e2e_sound @Vane.Elf.compileLlmToServerElf := by
  intro spec srv hCompile
  obtain ⟨hSpecValid, hChunksTotal, hBunPos, hBun16K, hShmWf, hShmEq, hMaxSlotsEq, hTopKEq,
      hExecValid, hNumProgsEq, hNumProgsPos, hNumProgsLe⟩ :=
    compileLlmToServerElf_chunksTotal hCompile
  obtain ⟨buf, ⟨P⟩⟩ := compileLlmToServerElf_plan hCompile
  have hPageSafe : Elf16KPageSafe srv.elfBytes := compileLlmToServerElf_elf16KPageSafe hCompile
  have hMaxSlotsPos : 0 < spec.maxSlots := by have := hSpecValid.2.2.2.2.2.2.2.2.2.1; omega
  have hNonVacReq :
      ∃ req σ' resp n,
        validLlmServerReq spec (initLlmServerState spec) req ∧
        llmServerSpecStep spec srv.execCounts (initLlmServerState spec) req = .ok σ' resp n := by
    refine ⟨.freeSlot 0 0, (initLlmServerState spec).setSlot 0 (initLlmKvSlotState spec), .freeOk 0 0, 0, trivial, ?_⟩
    unfold llmServerSpecStep; dsimp only
    have h0 : (0 : UInt32).toNat = 0 := rfl
    have hGet : ((initLlmServerState spec).getSlot? 0).isNone = false := by
      unfold LlmServerState.getSlot? initLlmServerState
      rw [Array.getElem?_eq_getElem (by simp; omega)]; rfl
    simp [h0, show ¬(spec.maxSlots ≤ 0) by omega, hGet]
  have hNonVacInit := exists_llmSrvInitValid srv
  have hClause0 := llmServerInv_clause0 P
  have hShmLayoutEq : P.L.bundle.shmLayout = srv.shmSlotLayout := P.L.shmLayout_eq.symm
  have hNumProgsL : P.L.bundle.numProgs = srv.numProgs := P.L.numProgs_eq.symm
  refine ⟨hSpecValid, hChunksTotal, hBunPos, hBun16K, hShmWf, hShmEq, hMaxSlotsEq, hTopKEq,
    hExecValid, hNumProgsEq, hNumProgsPos, hNumProgsLe, ?_,
    llmDecodeBatch_batchNonInterference spec srv.execCounts⟩
  refine ⟨hPageSafe, hNonVacReq, hNonVacInit, LlmServerInv P,
    hClause0.1, hClause0.2.1, hClause0.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · -- Clause (1): Load-once startup on healthy device
    intro img inputs srvInit hParse hInputs hSrvInit hHealthy
    rcases hSrvInit with ⟨⟨shm, hShm, hShmMatch⟩, ⟨wt, hWt, hWtFd, hWtSz, hWtBytes, hWtUnmapped, _⟩⟩
    have hOk := llm_startup_ok P hParse hInputs hShm hShmMatch hWt hWtFd hWtSz hWtBytes hWtUnmapped hHealthy
    simpa [hNumProgsL] using hOk
  · -- Clause (2): Fail-closed startup on device fault
    intro img inputs srvInit hParse hInputs hSrvInit hFault
    rcases hSrvInit with ⟨⟨shm, hShm, hShmMatch⟩, ⟨wt, hWt, hWtFd, hWtSz, hWtBytes, hWtUnmapped, _⟩⟩
    exact llm_startup_fault P hParse hInputs hShm hShmMatch hWt hWtFd hWtSz hWtBytes hWtUnmapped hFault
  · -- Clause (3): Per-request `Responsive` streaming
    intro σ s tr
    rintro ⟨req, trailing⟩ h
    exact Vane.Proofs.Elf.ServerStepComb.srv_reaches_mono
      (llm_responsive P σ s tr (req, trailing) h)
      fun s1 tr1 ⟨h1, h2, h3, h4, h5⟩ => by
        refine ⟨h1, h2, h3, h4, ?_⟩
        cases hm : llmServerSpecStep spec srv.execCounts σ req <;> (rw [hm] at h5; simpa [hShmLayoutEq] using h5)
  · -- Clause (4): Clean EOF shutdown
    intro σ s tr hInv hRun hEof
    exact llm_shutdown_eof P hInv hRun hEof
  · -- Clause (5): Truncated framing shutdown
    intro σ s tr hInv hRun hTrunc
    exact llm_shutdown_trunc P hInv hRun hTrunc

/-- Sealing equivalence locking the CLI entrypoint `Vane.Elf.compileLlmToVerifiedServerElf`
    to the proved compiler entrypoint `Vane.Elf.compileLlmToServerElf`: every sealed
    `VerifiedLlmServerElf` carries the exact ELF64 bytes, 16 KiB-padded weights bundle,
    `SHM_SLOT` geometry, multi-slot/Top-K limits, resident program count, and execution plan
    counts proved sound by `compileLlmToServerElf_e2e_sound`. -/
theorem compileLlmToVerifiedServerElf_eq_compileLlmToServerElf
    (spec : Vane.Spec.LlmModelSpec)
    (vse : Vane.Elf.VerifiedLlmServerElf)
    (h : Vane.Elf.compileLlmToVerifiedServerElf spec = .ok vse) :
    ∃ srv : Vane.Spec.CompiledLlmServer,
      Vane.Elf.compileLlmToServerElf spec = .ok srv ∧
      srv.elfBytes = vse.elfBytes.data.toList.map (fun b => BitVec.ofNat 8 b.toNat) ∧
      vse.compiled = srv ∧
      vse.compiled.bundleBytes = srv.bundleBytes ∧
      vse.compiled.shmSlotLayout = srv.shmSlotLayout ∧
      vse.compiled.maxSlots = srv.maxSlots ∧
      vse.compiled.topK = srv.topK ∧
      vse.compiled.numProgs = srv.numProgs ∧
      vse.compiled.execCounts = srv.execCounts := by
  unfold compileLlmToVerifiedServerElf at h
  cases hComp : compileLlmToServerElf spec with
  | error e => simp [hComp, bind, Except.bind] at h
  | ok srv =>
    simp only [hComp, bind, Except.bind, Except.ok.injEq] at h
    subst h
    refine ⟨srv, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    unfold Vane.Spec.Drivers.AneH17.bytesToByteArray
    simp only [List.map_map]
    symm
    refine List.map_id'' (fun b => ?_) srv.elfBytes
    apply BitVec.eq_of_toNat_eq
    have hb : b.toNat < 256 := b.isLt
    change (b.toNat.toUInt8.toNat) % 256 = b.toNat
    simp only [Nat.toUInt8, UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]
    omega

private theorem e2e_except_bind_ok {α β : Type} {x : Except String α}
    {f : α → Except String β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem e2e_compileOnnxOptsEq_eq {a b : CompileOnnxOpts}
    (h : compileOnnxOptsEq a b = true) : a = b := by
  cases a; cases b
  unfold compileOnnxOptsEq at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; rfl

private theorem e2e_checkExpectedDimsAux_eq {lbl : String}
    {xs ys : List (Nat × Nat × Nat)} {idx : Nat}
    (h : checkExpectedDimsAux lbl xs ys idx = .ok ()) : xs = ys := by
  induction xs generalizing ys idx with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp [checkExpectedDimsAux] at h
  | cons a ar ih =>
    cases ys with
    | nil => simp [checkExpectedDimsAux] at h
    | cons e er =>
      unfold checkExpectedDimsAux at h
      split at h
      · cases h
      · rename_i hne
        simp only [bne_iff_ne, Decidable.not_not] at hne
        rw [hne, ih h]

private theorem e2e_checkExpectedDimsAux_of_eq (lbl : String)
    (xs : List (Nat × Nat × Nat)) (idx : Nat) :
    checkExpectedDimsAux lbl xs xs idx = .ok () := by
  induction xs generalizing idx with
  | nil => rfl
  | cons a ar ih =>
    simp only [checkExpectedDimsAux, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact ih (idx + 1)

private theorem e2e_compileOneLlmChunk_of_provenance
    {rawOnnx : ByteArray} {opts : CompileOnnxOpts}
    {expIn expOut : Array (Nat × Nat × Nat)} {p : CompiledChunkPlan}
    (hRaw : p.rawOnnx = rawOnnx)
    (hOpts : p.compileOpts = opts)
    (hIn : p.inputDims = expIn)
    (hOut : p.outputDims = expOut) :
    compileOneLlmChunk rawOnnx opts expIn expOut = .ok p := by
  rcases p with ⟨pRaw, pOpts, stages, constBlob, inDims, inBytes, outDims, outRefs, reqNN, reqNE, prov⟩
  dsimp only at hRaw hOpts hIn hOut
  subst hRaw; subst hOpts; subst hIn; subst hOut
  unfold compileOneLlmChunk
  split
  · rename_i e hEq
    rw [hEq] at prov
    cases prov
  · rename_i d hEq
    rw [hEq] at prov
    cases prov
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      e2e_checkExpectedDimsAux_of_eq]

private theorem e2e_validateChunkPlan_step
    {label : String} {p : CompiledChunkPlan} {pr : List CompiledChunkPlan}
    {expOnnx : ByteArray} {expOpts : CompileOnnxOpts}
    {expIn expOut : Array (Nat × Nat × Nat)}
    {er : List (ByteArray × CompileOnnxOpts × Array (Nat × Nat × Nat) × Array (Nat × Nat × Nat))}
    {idx : Nat}
    (h : validateChunkPlanListAux label (p :: pr) ((expOnnx, expOpts, expIn, expOut) :: er) idx = .ok ()) :
    compileOneLlmChunk expOnnx expOpts expIn expOut = .ok p ∧
    validateChunkPlanListAux label pr er (idx + 1) = .ok () := by
  unfold validateChunkPlanListAux at h
  split at h
  · cases h
  · rename_i hRawNe
    split at h
    · cases h
    · rename_i hOptsNe
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · obtain ⟨⟨⟩, hInChk, h1⟩ := e2e_except_bind_ok h
            obtain ⟨⟨⟩, hOutChk, hRest⟩ := e2e_except_bind_ok h1
            have hRawEq : p.rawOnnx = expOnnx := by
              simp only [bne_iff_ne, Decidable.not_not] at hRawNe
              exact ByteArray.ext hRawNe
            have hOptsEq : p.compileOpts = expOpts := by
              simp only [Bool.not_eq_true'] at hOptsNe
              exact e2e_compileOnnxOptsEq_eq (by cases hq : compileOnnxOptsEq p.compileOpts expOpts <;> simp [hq] at hOptsNe ⊢)
            have hInEq : p.inputDims = expIn := Array.ext' (e2e_checkExpectedDimsAux_eq hInChk)
            have hOutEq : p.outputDims = expOut := Array.ext' (e2e_checkExpectedDimsAux_eq hOutChk)
            exact ⟨e2e_compileOneLlmChunk_of_provenance hRawEq hOptsEq hInEq hOutEq, hRest⟩

private theorem e2e_compileLayerChunksAux_of_validate
    {spec : LlmModelSpec} {wLen : Nat} {label : String}
    {plans : List CompiledChunkPlan} {chunks : List LlmLayerChunkSpec}
    {idx : Nat} {acc : List CompiledChunkPlan}
    (h : validateChunkPlanListAux label plans
      (chunks.map fun c =>
        (c.rawOnnx, spec.compileOpts,
         llmLayerChunkExpectedInDims spec wLen c.layerCount,
         llmLayerChunkExpectedOutDims spec wLen c.layerCount)) idx = .ok ()) :
    compileLayerChunksAux spec wLen chunks acc = .ok (acc.reverse ++ plans).toArray := by
  induction chunks generalizing plans idx acc with
  | nil =>
    cases plans with
    | nil => simp [compileLayerChunksAux]
    | cons _ _ => simp [validateChunkPlanListAux] at h
  | cons c rest ih =>
    cases plans with
    | nil => simp [validateChunkPlanListAux] at h
    | cons p pr =>
      simp only [List.map_cons] at h
      obtain ⟨hOne, hRest⟩ := e2e_validateChunkPlan_step h
      unfold compileLayerChunksAux
      simp only [hOne, bind, Except.bind]
      rw [ih hRest]
      simp [List.reverse_cons, List.append_assoc]

private theorem e2e_compileLmHeadChunksAux_of_validate
    {spec : LlmModelSpec} {label : String}
    {plans : List CompiledChunkPlan} {chunks : List LlmLmHeadChunkSpec}
    {idx : Nat} {acc : List CompiledChunkPlan}
    (h : validateChunkPlanListAux label plans
      (chunks.map fun c =>
        (c.rawOnnx, spec.compileOpts,
         llmLmHeadChunkExpectedInDims spec,
         llmLmHeadChunkExpectedOutDims c.vocabCount)) idx = .ok ()) :
    compileLmHeadChunksAux spec chunks acc = .ok (acc.reverse ++ plans).toArray := by
  induction chunks generalizing plans idx acc with
  | nil =>
    cases plans with
    | nil => simp [compileLmHeadChunksAux]
    | cons _ _ => simp [validateChunkPlanListAux] at h
  | cons c rest ih =>
    cases plans with
    | nil => simp [validateChunkPlanListAux] at h
    | cons p pr =>
      simp only [List.map_cons] at h
      obtain ⟨hOne, hRest⟩ := e2e_validateChunkPlan_step h
      unfold compileLmHeadChunksAux
      simp only [hOne, bind, Except.bind]
      rw [ih hRest]
      simp [List.reverse_cons, List.append_assoc]

private theorem e2e_ite_err_ok {α : Type} {c : Bool} {e : String} {k : Except String α} {v : α}
    (h : (if c = true then .error e else k) = .ok v) : c = false ∧ k = .ok v := by
  cases hc : c with
  | true => simp [hc] at h
  | false => simp [hc] at h; exact ⟨rfl, h⟩

private theorem e2e_ite_prop_jp_ok {α : Type} {P : Prop} [Decidable P] {e : String}
    {k : Unit → Except String α} {v : α}
    (h : (if P then (Except.error e >>= k) else k ()) = .ok v) : ¬ P ∧ k () = .ok v := by
  by_cases hp : P
  · simp [hp, bind, Except.bind] at h
  · simp [hp] at h; exact ⟨hp, h⟩

private theorem e2e_assembleLlmServerRaw_elfBytes
    {spec : LlmModelSpec} {prePlans decPlans : Array CompiledChunkPlan}
    {fnPlan : Option CompiledChunkPlan} {lmPlans : Array CompiledChunkPlan}
    {buf : ByteArray} {srv : CompiledLlmServer}
    (h : assembleLlmServerRaw spec prePlans decPlans fnPlan lmPlans = .ok (buf, srv)) :
    (∃ bundle, assembleLlmBundle spec prePlans decPlans fnPlan lmPlans = .ok bundle) ∧
    srv.elfBytes = buf.data.toList.map (fun b => BitVec.ofNat 8 b.toNat) := by
  unfold assembleLlmServerRaw at h
  obtain ⟨bundle, hBun, h1⟩ := e2e_except_bind_ok h
  obtain ⟨_, h1⟩ := e2e_ite_err_ok h1
  obtain ⟨startInsns, _, h2⟩ := e2e_except_bind_ok h1
  obtain ⟨_, h2⟩ := e2e_ite_prop_jp_ok h2
  obtain ⟨_, h2⟩ := e2e_ite_prop_jp_ok h2
  obtain ⟨_, h2⟩ := e2e_ite_err_ok h2
  have hPair := Prod.mk.inj (Except.ok.inj h2)
  rw [← hPair.1, ← hPair.2]
  exact ⟨⟨bundle, hBun⟩, rfl⟩

/-- Unconditional sealing equivalence locking the parallel CLI assembly entrypoint
    `Vane.Elf.assembleVerifiedLlmServerElf` to the proved compiler entrypoint
    `Vane.Elf.compileLlmToServerElf`: for ANY `spec` and ANY precompiled `CompiledChunkPlan`
    arrays accepted by `assembleVerifiedLlmServerElf`, `compileLlmToServerElf spec` succeeds
    with the exact same ELF64 bytes, 16 KiB-padded weights bundle, `SHM_SLOT` geometry,
    multi-slot/Top-K limits, resident program count, and execution plan counts proved sound by
    `compileLlmToServerElf_e2e_sound`. -/
theorem assembleVerifiedLlmServerElf_eq_compileLlmToServerElf
    (spec : Vane.Spec.LlmModelSpec)
    (prePlans decPlans : Array Vane.Elf.CompiledChunkPlan)
    (fnPlan : Option Vane.Elf.CompiledChunkPlan)
    (lmPlans : Array Vane.Elf.CompiledChunkPlan)
    (vse : Vane.Elf.VerifiedLlmServerElf)
    (h : Vane.Elf.assembleVerifiedLlmServerElf spec prePlans decPlans fnPlan lmPlans = .ok vse) :
    ∃ srv : Vane.Spec.CompiledLlmServer,
      Vane.Elf.compileLlmToServerElf spec = .ok srv ∧
      srv.elfBytes = vse.elfBytes.data.toList.map (fun b => BitVec.ofNat 8 b.toNat) ∧
      vse.compiled = srv ∧
      vse.compiled.bundleBytes = srv.bundleBytes ∧
      vse.compiled.shmSlotLayout = srv.shmSlotLayout ∧
      vse.compiled.maxSlots = srv.maxSlots ∧
      vse.compiled.topK = srv.topK ∧
      vse.compiled.numProgs = srv.numProgs ∧
      vse.compiled.execCounts = srv.execCounts := by
  unfold assembleVerifiedLlmServerElf at h
  obtain ⟨⟨elfBytes, srv⟩, hRaw, hOk⟩ := e2e_except_bind_ok h
  cases hOk
  obtain ⟨⟨bundle, hBun⟩, hElfEq⟩ := e2e_assembleLlmServerRaw_elfBytes hRaw
  unfold assembleLlmBundle at hBun
  obtain ⟨⟨⟩, hSpecOk, hb1⟩ := e2e_except_bind_ok hBun
  obtain ⟨⟨⟩, hPreV, hb2⟩ := e2e_except_bind_ok hb1
  obtain ⟨⟨⟩, hDecV, hb3⟩ := e2e_except_bind_ok hb2
  obtain ⟨⟨⟩, hLmV, hb4⟩ := e2e_except_bind_ok hb3
  have hPreComp : compileLayerChunksAux spec spec.prefillLen spec.prefillChunks.toList [] = .ok prePlans := by
    have hEq := e2e_compileLayerChunksAux_of_validate (acc := []) hPreV
    simpa [List.reverse_nil, List.nil_append] using hEq
  have hDecComp : compileLayerChunksAux spec 1 spec.decodeChunks.toList [] = .ok decPlans := by
    have hEq := e2e_compileLayerChunksAux_of_validate (acc := []) hDecV
    simpa [List.reverse_nil, List.nil_append] using hEq
  have hLmComp : compileLmHeadChunksAux spec spec.lmHeadChunks.toList [] = .ok lmPlans := by
    have hEq := e2e_compileLmHeadChunksAux_of_validate (acc := []) hLmV
    simpa [List.reverse_nil, List.nil_append] using hEq
  refine ⟨srv, ?_, hElfEq, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold compileLlmToServerElf
  simp only [hSpecOk, hPreComp, hDecComp, hLmComp, bind, Except.bind]
  cases hs : spec.finalNorm with
  | none =>
    cases hf : fnPlan with
    | none =>
      rw [hf] at hRaw
      simp only [hRaw]
    | some _ => rw [hs, hf] at hb4; simp [bind, Except.bind] at hb4
  | some fnOnnx =>
    cases hf : fnPlan with
    | none => rw [hs, hf] at hb4; simp [bind, Except.bind] at hb4
    | some fp =>
      rw [hs, hf] at hb4
      obtain ⟨⟨⟩, hFnV, _⟩ := e2e_except_bind_ok hb4
      obtain ⟨hOne, _⟩ := e2e_validateChunkPlan_step hFnV
      rw [hf] at hRaw
      simp only [hOne, hRaw]

end Vane.Proofs.Elf.LlmServerE2E
