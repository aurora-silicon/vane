module

public import Vane.Elf.ServerEmit
public import Vane.Elf.Elf64Emit

import Vane.Proofs.Elf.Server.Target
import Vane.Proofs.Elf.Server.Resp
import Vane.Proofs.Elf.Server.Request
import Vane.Proofs.Elf.SpatialServerE2E
import Vane.Proofs.Elf.Spatial.Layout
import Vane.Proofs.Elf.OutputPadding
import Vane.Proofs.E2E
import Vane.Proofs.VerifyChain
import Vane.Proofs.ConcurrentSync.Core
import all Vane.Proofs.Elf.Core.Plan
import all Vane.Elf.ServerEmit
import all Vane.Elf.Elf64Emit
import all Vane.UnifiedChain

public section

/-!
# Whole-Process ONNX → Persistent `VaneServer` ELF64 Soundness Theorem (`Vane.Proofs.Elf.ServerE2E`)

Assembles the permanent top-level soundness theorem:
```lean
theorem compileOnnxToServerElf_e2e_sound :
    Vane.Spec.S_compileOnnxToServerElf_e2e_sound @Vane.Elf.compileOnnxToServerElf
```
combining:
1. Target preservation (`ServerTarget.compileOnnxBytes_dag_target`) for `opts.target`.
2. Per-frame execution witness (`srvBuildFrameExecWitness`) and pure-data output byte length
   (`srvWitness_outBytes_eq`), bridging to `Vane.Proofs.E2E.compileOnnxBytes_e2e_sound`.
3. Universal non-vacuity via an all-zero valid input frame `frame0` and `srvInitValid` inhabitation.
4. All 6 clauses of `S_vaneServer_e2e_sound`:
   - `Elf16KPageSafe srv.elfBytes` (`ServerLayout.compileChainToServerElfRaw_elf16KPageSafe`)
   - Clause (0): host-environment closure (`ServerStartupShutdown`)
   - Clause (1): load-once healthy startup (`ServerStartupShutdown.srv_startup_ok`)
   - Clause (2): fail-closed startup on `deviceFault` (`ServerStartupShutdown.srv_startup_fault`)
   - Clause (3): per-request `Responsive` streaming (`ServerRequest.srv_responsive`)
   - Clause (4): clean EOF shutdown (`ServerStartupShutdown.srv_shutdown_eof`)
   - Clause (5): truncated framing shutdown (`ServerStartupShutdown.srv_shutdown_trunc`)
-/

namespace Vane.Proofs.Elf.ServerE2E

open AsmCore
open AsmCore.Process
open Arm64
open Vane.Pe
open Vane.Ane
open Vane.Hwx
open Vane.Verify
open Vane.Backend.Partition
open Vane.VerifyChain
open Vane.UnifiedChain
open Vane.Frontend.Lower
open Vane.Elf
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Proofs
open Vane.Proofs.E2E
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.Padding
open Vane.Proofs.Elf.OutputPadding
open Vane.Proofs.Elf.ServerTarget
open Vane.Proofs.Elf.ServerLayout
open Vane.Proofs.Elf.ServerShmGuard
open Vane.Proofs.Elf.ServerExecLoops
open Vane.Proofs.Elf.ServerStartupShutdown
open Vane.Proofs.Elf.ServerResp
open Vane.Proofs.Elf.ServerRequest
open Vane.Proofs.Elf.ServerExecBridge

-- ============================================================================
-- 1. Per-Frame Execution Witness & Pure-Data Output Byte Length
-- ============================================================================

private theorem srvBuildFrameExecWitness
    {rawOnnx : ByteArray} {opts : CompileOnnxOpts}
    {chain : VerifiedUnifiedChain} {buf : ByteArray} {srv : CompiledOnnxServer}
    (hComp : compileOnnxBytes rawOnnx opts = .ok chain)
    (P : CompiledServerPlan chain buf srv)
    {frame : Array (Surface UInt16)}
    (hValid : ValidOnnxInputs rawOnnx opts frame)
    (hPre : FramePreconditionsOk P.L.reqNonNaN P.L.reqNeNorm frame) :
    ∃ outSurfs,
      evalOnnxBytes rawOnnx opts frame = .ok outSurfs ∧
      Nonempty (SrvFrameExecWitness P frame outSurfs) ∧
      ∃ hSz : frame.size = P.vc.part.inputs.size,
        ∀ gi (hgi : gi < P.vc.part.inputs.size),
          (frame[gi]'(hSz.symm ▸ hgi)).size * 2 = (P.vc.part.inputs[gi]'hgi).bytes := by
  obtain ⟨fullDesc, hFullExt, xs, hFrameEq, hLiftNN, hLiftNorm, hFrameSz, hFrameBytes⟩ :=
    compileOnnxBytes_dag_input_bridge hComp P.kind_eq hValid
  have hPre' : FramePreconditionsOk (unifiedChainRequiresNonNaNInputs chain)
      (unifiedChainRequiresNeNormInputs chain) frame := P.reqNonNaN_eq ▸ P.reqNeNorm_eq ▸ hPre
  have hWsNN : chainHasWStrip P.vc.part = true →
      ∀ (ii : Fin fullDesc.runtimeInputs.size) (ch : Fin (fullDesc.runtimeInputs[ii.val]'ii.isLt).dims.c)
        (r : Fin (fullDesc.runtimeInputs[ii.val]'ii.isLt).dims.h) (col : Fin (fullDesc.runtimeInputs[ii.val]'ii.isLt).dims.w),
        isF16NaN (xs ii ch r col) = false := fun hws =>
    hLiftNN (hPre'.1 (by unfold unifiedChainRequiresNonNaNInputs; rw [P.kind_eq]; simp only [hws, Bool.true_or]))
  have hNeedNorm : chainNeedsInputNeNorm P.vc.part = true →
      ∀ (ii : Fin fullDesc.runtimeInputs.size) (ch : Fin (fullDesc.runtimeInputs[ii.val]'ii.isLt).dims.c)
        (r : Fin (fullDesc.runtimeInputs[ii.val]'ii.isLt).dims.h) (col : Fin (fullDesc.runtimeInputs[ii.val]'ii.isLt).dims.w),
        neNorm (xs ii ch r col) = xs ii ch r col := fun hnn =>
    hLiftNorm (hPre'.2 (by unfold unifiedChainRequiresNeNormInputs; rw [P.kind_eq]; exact hnn))
  obtain ⟨stageSummaries, stageFps, stageInSurfs, stageYHwx, finalStageOuts, targetOutSurfs,
    hOutsSz, hCollect, hRunChain, hStageOk⟩ :=
    verifiedChain_stages_exec_plan P.vc fullDesc hFullExt xs hWsNN hNeedNorm
  have hExSched : ∀ s : Fin P.vc.part.stages.size,
      ∃ (tr : List MicroOp) (stEnd : ConcState),
        ConcTrace (stageFps s) initConcState tr stEnd ∧ allDone (stageFps s).size stEnd := by
    intro s
    have hVer := (hStageOk s).2.2.1
    exact exists_complete_concTrace (verifyHwxTasksWithFootprints_props _ _ _ _ hVer).2.1
  let stageTraces : Array (List MicroOp) := Array.ofFn fun s => Classical.choose (hExSched s)
  have hStepCnt : unifiedChainStepCount chain = P.vc.part.stages.size := by
    unfold unifiedChainStepCount; rw [P.kind_eq]
  have hValidSched : ValidCompleteSchedule chain stageTraces := by
    refine ⟨by simp [stageTraces, hStepCnt], fun s => ?_⟩
    have hs : s.val < P.vc.part.stages.size := hStepCnt ▸ s.isLt
    let sFin : Fin P.vc.part.stages.size := ⟨s.val, hs⟩
    let st := P.vc.part.stages[s.val]'hs
    have hOk := hStageOk sFin
    obtain ⟨stEnd, hTr, hDone⟩ := Classical.choose_spec (hExSched sFin)
    refine ⟨st.compiled.hwx, st.compiled.info, stageSummaries sFin, stageFps sFin, stEnd,
      ?_, hOk.2.1, hOk.2.2.1, ?_, hDone⟩
    · unfold unifiedChainStepHwx?; rw [P.kind_eq]; simp [hs, st]
    · simpa [stageTraces, sFin] using hTr
  obtain ⟨outSurfs, hRunUc, hEvalOk⟩ :=
    (compileOnnxBytes_e2e_sound rawOnnx opts chain hComp).2 frame stageTraces hValid
      (P.reqNonNaN_eq ▸ hPre.1) (P.reqNeNorm_eq ▸ hPre.2) hValidSched
  have hUcProg : unifiedChainProg chain = P.vc.prog := by
    unfold unifiedChainProg; rw [P.kind_eq]
  have hRunChainEq : runChainConcurrent P.vc.part (fullDesc.inputSurfaces xs) stageTraces = .ok outSurfs := by
    unfold runUnifiedChainConcurrentOnnx at hRunUc
    rw [hUcProg, hFullExt] at hRunUc
    unfold runUnifiedChainConcurrent at hRunUc
    rw [P.kind_eq, hFrameEq] at hRunUc
    exact hRunUc
  have hRunTarget : runChainConcurrent P.vc.part (fullDesc.inputSurfaces xs) stageTraces = .ok targetOutSurfs :=
    hRunChain stageTraces (by simp [stageTraces]) (fun s => by
      obtain ⟨stEnd, hTr, hDone⟩ := Classical.choose_spec (hExSched s)
      exact ⟨stEnd, by simpa [stageTraces] using hTr, hDone⟩)
  rw [hRunTarget, Except.ok.injEq] at hRunChainEq
  subst hRunChainEq
  let castFin : Fin P.L.numSlots → Fin P.vc.part.stages.size := fun i => ⟨i.val, P.stages_size.symm ▸ i.isLt⟩
  have hW : SrvFrameExecWitness P frame targetOutSurfs := {
    frameSz := hFrameSz
    stageSummaries := fun i => stageSummaries (castFin i)
    stageFps := fun i => stageFps (castFin i)
    stageInSurfs := fun i => stageInSurfs (castFin i)
    stageYHwx := fun i => stageYHwx (castFin i)
    finalStageOuts := finalStageOuts
    outsSz := hOutsSz.trans P.stages_size
    collectOk := hCollect
    stageOk := fun i => by
      have hiSt : i.val < P.vc.part.stages.size := P.stages_size.symm ▸ i.isLt
      have hOk := hStageOk (castFin i)
      obtain ⟨hValSt, stDesc, hStDesc, hOutSz, hDims, hOff⟩ :=
        verifiedChain_stage_validated P.vc fullDesc hFullExt i.val hiSt
      have hClean := OutputPadding.stage_output_clean_padding hOk.2.1 hValSt hStDesc hOk.2.2.2.2.2.2.1
      refine ⟨hOk.1, hOk.2.1, hOk.2.2.1, hOk.2.2.2.1, hOk.2.2.2.2.1,
        by rw [hFrameEq]; exact hOk.2.2.2.2.2.1,
        hOk.2.2.2.2.2.2.1, hOk.2.2.2.2.2.2.2, fun oi hoi ch r xb hch hr hlo hhi hev => ?_⟩
      have hoiD : oi < stDesc.outputs.size := hOutSz ▸ hoi
      have hdEq := hDims oi hoiD
      have hoffEq := hOff oi
      rw [hdEq, hoffEq]
      exact hClean oi hoiD ch r xb (hdEq ▸ hch) (hdEq ▸ hr) (hdEq ▸ hlo) (hdEq ▸ hhi) hev
  }
  exact ⟨targetOutSurfs, hEvalOk, ⟨hW⟩, hFrameSz, hFrameBytes⟩

private theorem surfSpan_even (d : TensorDims) : surfSpan d % 2 = 0 := by
  unfold surfSpan surfPlane surfRow Vane.Binary.alignUp
  simp only [show (64 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  have hRow : (let rem := 2 * d.w % 64
      if (rem == 0) = true then 2 * d.w else 2 * d.w + (64 - rem)) % 2 = 0 := by
    dsimp only; split <;> omega
  rw [Nat.mul_mod, Nat.mul_mod d.h, hRow]; simp

private theorem srvWitness_stageOut_bytes {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {frame outSurfs : Array (Surface UInt16)} (W : SrvFrameExecWitness P frame outSurfs)
    {sIdx oIdx : Nat} (hs : sIdx < P.vc.part.stages.size)
    (ho : oIdx < (P.vc.part.stages[sIdx]'hs).outputs.size)
    {s0 : Surface UInt16}
    (hLu : W.finalStageOuts[sIdx]?.bind (·[oIdx]?) = some s0) :
    (surfaceToBytes s0).length = alignedSurfaceBytes4D ((P.vc.part.stages[sIdx]'hs).outputs[oIdx]'ho).shape := by
  have hiSlot : sIdx < P.L.numSlots := P.stages_size ▸ hs
  have hsF : sIdx < W.finalStageOuts.size := by rw [W.outsSz]; exact hiSlot
  have hOk := W.stageOk ⟨sIdx, hiSlot⟩
  have hUnp : W.finalStageOuts[sIdx]'hsF =
      unpackStageOutputs (P.vc.part.stages[sIdx]'hs) (W.stageYHwx ⟨sIdx, hiSlot⟩) := hOk.1
  have hSzOut : (W.finalStageOuts[sIdx]'hsF).size = (P.vc.part.stages[sIdx]'hs).outputs.size := by
    rw [hUnp]; unfold unpackStageOutputs; simp
  have hoF : oIdx < (W.finalStageOuts[sIdx]'hsF).size := hSzOut.symm ▸ ho
  simp only [Array.getElem?_eq_getElem hsF, Option.bind_some, Array.getElem?_eq_getElem hoF,
    Option.some.injEq] at hLu
  have hcongr : ∀ {a b : Array (Surface UInt16)} (heq : a = b) (j : Nat) (hj1 : j < a.size) (hj2 : j < b.size),
      a[j]'hj1 = b[j]'hj2 := by intro a b heq; subst heq; intros; rfl
  have hs0Eq : s0 = unpackOutputSurface
      (shape4DToDims ((P.vc.part.stages[sIdx]'hs).outputs[oIdx]'ho).shape)
      (stagePackedOutOffset (P.vc.part.stages[sIdx]'hs).outputs oIdx)
      (W.stageYHwx ⟨sIdx, hiSlot⟩) := by
    rw [← hLu]
    exact (hcongr hUnp oIdx hoF (by unfold unpackStageOutputs; simp; exact ho)).trans
      (by unfold unpackStageOutputs; rw [Array.getElem_ofFn]; rfl)
  rw [hs0Eq, surfaceToBytes_length]
  simp only [unpackOutputSurface, Array.size_ofFn]
  have hEv := surfSpan_even (shape4DToDims ((P.vc.part.stages[sIdx]'hs).outputs[oIdx]'ho).shape)
  have hN1 : ((P.vc.part.stages[sIdx]'hs).outputs[oIdx]'ho).shape.n = 1 := hOk.2.2.2.2.1 oIdx ho
  have hAl := Vane.Proofs.Elf.ServerExecBridge.alignedSurfaceBytes4D_eq_surfSpan hN1
  omega

private theorem srvWitness_outBytes_eq {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {frame outSurfs : Array (Surface UInt16)} (W : SrvFrameExecWitness P frame outSurfs) :
    (surfacesToBytes outSurfs).length = P.L.totalOutputBytes := by
  cases P.out_plan with
  | single o hOuts _ hs _ ho _ _ _ _ _ hTot _ =>
    have hSz1 : P.vc.part.outputs.size = 1 := by have := congrArg List.length hOuts; simpa using this
    have hO0 : P.vc.part.outputs[0]'(by omega) = o := by
      have := congrArg (·[0]?) hOuts
      simpa [Array.getElem?_eq_getElem (by omega : 0 < P.vc.part.outputs.size)] using this
    have hCol := W.collectOk
    unfold collectChainOutputs at hCol; rw [collectChainOutputs.go.eq_def] at hCol
    simp only [show 0 < P.vc.part.outputs.size by omega, ↓reduceDIte, hO0] at hCol
    cases hLu : W.finalStageOuts[o.stageIdx]?.bind (·[o.outputIdx]?) with
    | none => simp [hLu] at hCol
    | some s0 =>
      simp only [hLu] at hCol; rw [collectChainOutputs.go.eq_def] at hCol
      simp only [show ¬ 1 < P.vc.part.outputs.size by omega, ↓reduceDIte, Except.ok.injEq] at hCol
      subst hCol
      have hSurfEq : surfacesToBytes ((Array.mkEmpty P.vc.part.outputs.size).push s0) = surfaceToBytes s0 := by
        simp [surfacesToBytes]
      rw [hSurfEq, hTot]
      exact srvWitness_stageOut_bytes W hs ho hLu
  | gather _ _ hMatch =>
    have hGo : ∀ (j accBytes : Nat) (acc : Array (Surface UInt16)) (remCps : List ElfCopyOp),
        GatherOutputsMatched P.vc.part.stages P.stageOutBss P.L.outBaseBssOff accBytes
          (P.vc.part.outputs.toList.drop j) remCps P.L.totalOutputBytes →
        collectChainOutputs.go W.finalStageOuts P.vc.part.outputs j acc = .ok outSurfs →
        ((outSurfs.toList.drop acc.size).flatMap surfaceToBytes).length = P.L.totalOutputBytes - accBytes := by
      intro j
      induction hrem : P.vc.part.outputs.size - j generalizing j with
      | zero =>
        intro accBytes acc remCps hm hgo
        rw [collectChainOutputs.go.eq_def] at hgo
        simp only [show ¬ j < P.vc.part.outputs.size by omega, ↓reduceDIte, Except.ok.injEq] at hgo
        subst hgo
        have hDropNil : P.vc.part.outputs.toList.drop j = [] := by
          simp [List.drop_eq_nil_iff, show P.vc.part.outputs.size ≤ j by omega]
        rw [hDropNil] at hm
        cases remCps with
        | cons _ _ => exact False.elim hm
        | nil =>
          have hEq : accBytes = P.L.totalOutputBytes := hm
          have hDropAcc : acc.toList.drop acc.size = [] := by simp [List.drop_eq_nil_iff]
          rw [hEq, hDropAcc]; simp
      | succ r ih =>
        intro accBytes acc remCps hm hgo
        have hjLt : j < P.vc.part.outputs.size := by omega
        let o := P.vc.part.outputs[j]'hjLt
        have hDropCons : P.vc.part.outputs.toList.drop j = o :: P.vc.part.outputs.toList.drop (j + 1) := by
          rw [List.drop_eq_getElem_cons (by simp [hjLt]), Array.getElem_toList]
        rw [hDropCons] at hm
        cases remCps with
        | nil => exact False.elim hm
        | cons cp restCps =>
          rcases hm with ⟨hs, _, ho, _, _, _, _, _, hRec⟩
          rw [collectChainOutputs.go.eq_def] at hgo; simp only [hjLt, ↓reduceDIte] at hgo
          change (match W.finalStageOuts[o.stageIdx]?.bind (·[o.outputIdx]?) with | some _ => _ | none => _) = _ at hgo
          cases hLu : W.finalStageOuts[o.stageIdx]?.bind (·[o.outputIdx]?) with
          | none => simp [hLu] at hgo
          | some sJ =>
            simp only [hLu] at hgo
            have hSubTot : accBytes + alignedSurfaceBytes4D ((P.vc.part.stages[o.stageIdx]'hs).outputs[o.outputIdx]'ho).shape ≤
                P.L.totalOutputBytes := gatherOutputs_acc_le hRec
            have hNext := ih (j + 1) (by omega)
              (accBytes + alignedSurfaceBytes4D ((P.vc.part.stages[o.stageIdx]'hs).outputs[o.outputIdx]'ho).shape)
              (acc.push sJ) restCps hRec hgo
            have hOutAt : outSurfs.toList.drop acc.size = sJ :: outSurfs.toList.drop (acc.size + 1) := by
              have hPushPres : ∀ (k : Nat) (a : Array (Surface UInt16)),
                  collectChainOutputs.go W.finalStageOuts P.vc.part.outputs k a = .ok outSurfs →
                  ∃ hle : a.size ≤ outSurfs.size, ∀ p (hp : p < a.size), outSurfs[p]'(by omega) = a[p]'hp := by
                intro k
                induction hrm : P.vc.part.outputs.size - k generalizing k with
                | zero =>
                  intro a hga; rw [collectChainOutputs.go.eq_def] at hga
                  simp only [show ¬ k < P.vc.part.outputs.size by omega, ↓reduceDIte, Except.ok.injEq] at hga
                  subst hga; exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
                | succ r' ihr =>
                  intro a hga; rw [collectChainOutputs.go.eq_def] at hga
                  have hk' : k < P.vc.part.outputs.size := by omega
                  simp only [hk', ↓reduceDIte] at hga
                  cases hq : W.finalStageOuts[(P.vc.part.outputs[k]'hk').stageIdx]?.bind
                      (·[(P.vc.part.outputs[k]'hk').outputIdx]?) <;> simp [hq] at hga
                  rcases ihr (k + 1) (by omega) _ hga with ⟨hle, hat⟩
                  exact ⟨by simp at hle; omega, fun p hp => (hat p (by simp; omega)).trans (Array.getElem_push_lt hp)⟩
              rcases hPushPres (j + 1) (acc.push sJ) hgo with ⟨hle, hat⟩
              have hLt : acc.size < outSurfs.size := by simp at hle; omega
              rw [List.drop_eq_getElem_cons (by simp [hLt]), Array.getElem_toList]
              congr 1; simpa [Array.getElem_push_eq] using hat acc.size (by simp)
            rw [hOutAt, List.flatMap_cons, List.length_append, srvWitness_stageOut_bytes W hs ho hLu]
            simp only [Array.size_push] at hNext
            rw [hNext]; omega
    simpa [surfacesToBytes] using hGo 0 0 (Array.mkEmpty P.vc.part.outputs.size) P.L.outCopies
      (by simpa using hMatch) W.collectOk

-- ============================================================================
-- 2. Non-Vacuity Concrete All-Zero Frame
-- ============================================================================

private theorem surfaceOf_zero_nonNaN_neNorm (d : TensorDims) :
    let sf := surfaceOf d (fun _ _ _ => (0 : UInt16))
    (∀ j (hj : j < sf.size) u, sf[j]'hj = some u → isF16NaN u = false) ∧
    (∀ j (hj : j < sf.size) u, sf[j]'hj = some u → neNorm u = u) := by
  dsimp only; constructor <;> (
    intro j hj u hju
    unfold surfaceOf at hju
    simp only [Array.getElem_ofFn] at hju
    split at hju
    · cases hju; decide
    · cases hju)

-- ============================================================================
-- 3. Top-Level Theorem (`compileOnnxToServerElf_e2e_sound`)
-- ============================================================================

/-- Permanent top-level whole-process ONNX → persistent `VaneServer` ELF64 soundness theorem:
    every server ELF emitted by `Vane.Elf.compileOnnxToServerElf` satisfies Apple Silicon 16 KiB
    page safety (`Elf16KPageSafe`), non-vacuity, `srvInitValid` inhabitation, and all 6 clauses of
    `Vane.Spec.S_vaneServer_e2e_sound` over `vaneServerMachine opts.target`. -/
theorem compileOnnxToServerElf_e2e_sound :
    Vane.Spec.S_compileOnnxToServerElf_e2e_sound @Vane.Elf.compileOnnxToServerElf := by
  intro rawOnnx opts srv hCompile
  unfold compileOnnxToServerElf at hCompile
  obtain ⟨chain, hComp, h1⟩ := Layout.except_bind_ok hCompile
  obtain ⟨⟨buf, srv'⟩, hRaw, h2⟩ := Layout.except_bind_ok h1
  cases h2
  cases hKind : chain.kind with
  | spatialTile vt =>
    unfold compileChainToServerElfRaw at hRaw
    rw [hKind] at hRaw
    exact Vane.Proofs.Elf.SpatialServerE2E.compileSpatialTiled_server_e2e_sound hComp hKind hRaw
  | dag vc =>
  have P : CompiledServerPlan chain buf srv := Classical.choice (compileChainToServerElfRaw_plan hKind hRaw)
  have hTarget := compileOnnxBytes_dag_target hComp P.kind_eq
  have hShmF := srvShmLayout_fields P
  have hReqNN : srv.reqNonNaN = P.L.reqNonNaN := P.L.reqNonNaN_srv
  have hReqNE : srv.reqNeNorm = P.L.reqNeNorm := P.L.reqNeNorm_srv
  have hShmEq : srv.shmSlotLayout = P.L.shmLayout := P.L.shmLayout_eq
  have hWitness : ∀ frame,
      ValidOnnxInputs rawOnnx opts frame →
      FramePreconditionsOk P.L.reqNonNaN P.L.reqNeNorm frame →
      ∃ outSurfs,
        evalOnnxBytes rawOnnx opts frame = .ok outSurfs ∧
        Nonempty (SrvFrameExecWitness P frame outSurfs) ∧
        ∃ hSz : frame.size = P.vc.part.inputs.size,
          ∀ gi (hgi : gi < P.vc.part.inputs.size),
            (frame[gi]'(hSz.symm ▸ hgi)).size * 2 = (P.vc.part.inputs[gi]'hgi).bytes :=
    fun frame hV hP => srvBuildFrameExecWitness hComp P hV hP
  refine ⟨hShmEq ▸ P.L.shmLayout_wf, ?_, P.L.numSlots, P.L.numSlots, P.L.numSlots_pos, P.L.numSlots_pos, ?_⟩
  · intro frame hV hP
    obtain ⟨outSurfs, hEv, ⟨W⟩, hSz, hBy⟩ := hWitness frame hV (hReqNN ▸ hReqNE ▸ hP)
    exact ⟨outSurfs, hEv,
      by rw [hShmEq, hShmF.2.2.1]; exact (srv_inLayout_frame_props P hSz hBy).1,
      by rw [hShmEq, hShmF.2.2.2]; exact srvWitness_outBytes_eq W⟩
  · refine ⟨compileChainToServerElfRaw_elf16KPageSafe hKind hRaw, ?_, ?_, ServerInv P, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- Non-vacuity: concrete all-zero valid frame `frame0` accepted on slot 0
    · obtain ⟨model, inSpecs, _, hParse, hInSpecs, _, _, _⟩ := compileOnnxBytes_dag_desc_inputs hComp P.kind_eq
      let frame0 : Array (Surface UInt16) :=
        Array.ofFn fun (i : Fin inSpecs.size) => surfaceOf (inSpecs[i.val]'i.isLt).dims (fun _ _ _ => (0 : UInt16))
      have hVal0 : ValidOnnxInputs rawOnnx opts frame0 :=
        ⟨model, inSpecs, hParse, hInSpecs, by simp [frame0], fun i => ⟨fun _ _ _ => 0, by simp [frame0]⟩⟩
      obtain ⟨_, _, _, _, _, _, hSz0, hBy0⟩ := compileOnnxBytes_dag_input_bridge hComp P.kind_eq hVal0
      have hLen0 : (surfacesToBytes frame0).length = srv.shmSlotLayout.inBytes := by
        rw [hShmEq, hShmF.2.2.1]; exact (srv_inLayout_frame_props P hSz0 hBy0).1
      have hNN0 : inputsNonNaNBool frame0 = true := (inputsNonNaNBool_iff_inputsNonNaN frame0).mpr fun i j u hju => by
        have hAt : frame0[i.val]'i.isLt = surfaceOf (inSpecs[i.val]'(by simpa [frame0] using i.isLt)).dims (fun _ _ _ => 0) := by
          simp [frame0]
        exact (surfaceOf_zero_nonNaN_neNorm _).1 j.val (by rw [← hAt]; exact j.isLt) u (by simpa [hAt] using hju)
      have hNE0 : inputsNeNormBool frame0 = true := (inputsNeNormBool_iff_inputsNeNorm frame0).mpr fun i j u hju => by
        have hAt : frame0[i.val]'i.isLt = surfaceOf (inSpecs[i.val]'(by simpa [frame0] using i.isLt)).dims (fun _ _ _ => 0) := by
          simp [frame0]
        exact (surfaceOf_zero_nonNaN_neNorm _).2 j.val (by rw [← hAt]; exact j.isLt) u (by simpa [hAt] using hju)
      refine ⟨.runSlot 0 0 frame0, (), .slotDone 0 0, P.L.numSlots, ?_, ?_⟩
      · refine ⟨by rw [hShmEq, hShmF.1]; decide, hVal0, hLen0⟩
      · simp [onnxServerSpecStep, hNN0, hNE0]
    -- `srvInitValid` inhabitation
    · let shm0 : ShmSlotState := {
        fd := 3#64
        totalSize := srv.shmSlotLayout.totalSize
        numSlots := srv.shmSlotLayout.numSlots
        slotStride := srv.shmSlotLayout.slotStride
        mappedBase := none
        mappedLen := 0
        bytes := List.replicate srv.shmSlotLayout.totalSize 0#8
      }
      exact ⟨{ weights := none, shm := some shm0, deviceFault := none, eintrBudget := 0 },
        ⟨rfl, shm0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.length_replicate⟩, rfl⟩
    -- Clause (0a): `hostAppendStdin`
    · exact fun σ s tr extra hInv => serverInv_hostAppendStdin extra hInv
    -- Clause (0b): `hostSetEintrBudget`
    · exact fun σ s tr budget hInv => serverInv_hostSetEintrBudget budget hInv
    -- Clause (0c): `hostWriteShmRegion`
    · exact fun σ s tr s' hInv ⟨off, data, hWr⟩ => serverInv_hostWriteShmRegion hInv hWr
    -- Clause (1): load-once healthy startup
    · intro img inputs srvInit hParse hVal ⟨hWt, shm, hShm, hShmMatch⟩ hHealthy
      exact srv_startup_ok P hTarget hParse hVal hWt hShm hShmMatch hHealthy
    -- Clause (2): fail-closed startup on `deviceFault`
    · intro img inputs srvInit hParse hVal ⟨hWt, shm, hShm, hShmMatch⟩ hFault
      exact srv_startup_fault P hParse hVal hWt hShm hShmMatch hFault
    -- Clause (3): per-request `Responsive`
    · intro σ s tr
      rintro ⟨req, trailing⟩ hReady
      rw [hReqNN, hReqNE, hShmEq]
      rw [hShmEq] at hReady
      have hR := srv_responsive (target := opts.target) P hWitness σ s tr (req, trailing) hReady
      dsimp only at hR ⊢
      cases hSt : onnxServerSpecStep P.L.reqNonNaN P.L.reqNeNorm P.L.numSlots σ req <;>
        · rw [hSt] at hR; exact hR
    -- Clause (4): clean EOF shutdown
    · intro σ s tr hInv hRun hEof
      exact srv_shutdown_eof P hInv hRun hEof
    -- Clause (5): truncated framing shutdown
    · intro σ s tr hInv hRun hTrunc
      rw [hShmEq] at hTrunc
      exact srv_shutdown_trunc P hInv hRun hTrunc

/-- Sealing equivalence locking the CLI entrypoint `Vane.Elf.compileOnnxToVerifiedServerElf`
    to the proved compiler entrypoint `Vane.Elf.compileOnnxToServerElf`: every sealed
    `VerifiedServerElf` carries the exact ELF64 bytes, FP16 guard flags, and ping-pong
    `SHM_SLOT` geometry proved sound by `compileOnnxToServerElf_e2e_sound`. -/
theorem compileOnnxToVerifiedServerElf_eq_compileOnnxToServerElf
    (rawOnnx : ByteArray) (opts : Vane.Spec.CompileOnnxOpts)
    (vse : Vane.Elf.VerifiedServerElf)
    (h : Vane.Elf.compileOnnxToVerifiedServerElf rawOnnx opts = .ok vse) :
    ∃ srv : Vane.Spec.CompiledOnnxServer,
      Vane.Elf.compileOnnxToServerElf rawOnnx opts = .ok srv ∧
      srv.elfBytes = vse.elf.bytes.data.toList.map (fun b => BitVec.ofNat 8 b.toNat) ∧
      vse.reqNonNaN = srv.reqNonNaN ∧
      vse.reqNeNorm = srv.reqNeNorm ∧
      vse.shmNumSlots = srv.shmSlotLayout.numSlots ∧
      vse.slotStride = srv.shmSlotLayout.slotStride ∧
      vse.inOffset = srv.shmSlotLayout.inOffset ∧
      vse.inBytes = srv.shmSlotLayout.inBytes ∧
      vse.outOffset = srv.shmSlotLayout.outOffset ∧
      vse.outBytes = srv.shmSlotLayout.outBytes ∧
      vse.totalSize = srv.shmSlotLayout.totalSize := by
  unfold compileOnnxToVerifiedServerElf compileChainToVerifiedServerElf at h
  cases hComp : compileOnnxBytes rawOnnx opts with
  | error e => simp [hComp, bind, Except.bind] at h
  | ok chain =>
    simp only [hComp, bind, Except.bind] at h
    cases hRaw : compileChainToServerElfRaw chain with
    | error e => simp [hRaw] at h
    | ok pair =>
      rcases pair with ⟨buf, srv⟩
      simp only [hRaw] at h
      cases hMeta : extractDagIoMeta chain srv.shmSlotLayout.outBytes with
      | error e => simp [hMeta] at h
      | ok ioMeta =>
        rcases ioMeta with ⟨inputs, outputs⟩
        simp only [hMeta, pure, Except.pure, Except.ok.injEq] at h
        subst h
        have hElfBytes : srv.elfBytes = buf.data.toList.map (fun b => BitVec.ofNat 8 b.toNat) := by
          cases hKind : chain.kind with
          | dag vc =>
            obtain ⟨P⟩ := compileChainToServerElfRaw_plan hKind hRaw
            exact P.L.elfBytes_eq
          | spatialTile vt =>
            unfold compileChainToServerElfRaw at hRaw
            rw [hKind] at hRaw
            obtain ⟨P⟩ := Vane.Proofs.Elf.SpatialServerLayout.compileSpatialTiledToServerElfRaw_plan hRaw
            exact P.L.elfBytes_eq
        refine ⟨srv, ?_, hElfBytes, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · unfold compileOnnxToServerElf
          simp only [hComp, hRaw, bind, Except.bind, pure, Except.pure]

end Vane.Proofs.Elf.ServerE2E
