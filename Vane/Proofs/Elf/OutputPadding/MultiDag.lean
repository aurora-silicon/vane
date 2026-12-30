module

public import Vane.Proofs.Elf.OutputPadding.Core
import all Vane.Backend.ValidateDag
import Vane.Proofs.Elf.OutputPadding.Pres
import Vane.Proofs.Elf.OutputPadding.Ops
import Vane.Proofs.Elf.OutputPadding.Tasks
import Vane.Proofs.Elf.OutputPadding.Dag
import Vane.Proofs.Elf.OutputPadding.MultiDagHelpers
import Vane.Proofs.ProofHelpers
import Vane.Proofs.BackendDag.Core.NeNorm

public section

/-!
# HWX Output Row-Padding Cleanliness — `validateMultiDagHwx` (`Vane.Proofs.Elf.OutputPaddingMultiDag`)

Proves `validateMultiDagHwx_cleanPad`: any HWX program passing `validateMultiDagHwx` with
`strict = true` produces clean (`none`) row padding on every logical output slot
`oi < desc.outputs.size`.
-/

namespace Vane.Proofs.Elf.OutputPadding

open Vane.Binary
open Vane.Hwx
open Vane.Register
open Vane.TaskStream
open Vane.Verify
open Vane.Pe
open Vane.IR
open Vane.Ane
open Vane.Spec
open Vane.Spec.Machine
open Vane.Backend.ValidatePe
open Vane.Backend.ValidateDag
open Vane.Proofs.ProofHelpers


private theorem except_ite_err_ok {β : Type} {c : Bool} {e : String} {k : Unit → Except String β} {r : β}
    (h : (if c = true then (Except.error e : Except String Unit) >>= k else k ()) = .ok r) :
    c = false ∧ k () = .ok r := by
  cases c with
  | false => exact ⟨rfl, h⟩
  | true => cases h

private theorem validateDagStep_cleanPad {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {tot nodeIdx tid : Nat} {lastUse : ValueId → Nat} {nd : DagAneNode} {task : DecodedTask}
    {loc loc' : LiveLocMap} {forbid : Bool} {st st' : ProgState}
    (hStep : stepTask hwx info tot tid task st = .ok st')
    (hVal : validateDagStep hwx info out0 tot lastUse nodeIdx tid nd task loc forbid = .ok loc')
    (hLive : LiveCleanPad out0 loc st) :
    LiveCleanPad out0 loc' st' := by
  unfold validateDagStep at hVal
  (try dsimp only [] at hVal); have ⟨_hNd, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨p, hp, hVal⟩ := except_bind_ok hVal; rcases p with ⟨dst, stages⟩
  have hVal' : (do
      checkDisjointAll dst nd.outDims tid loc
      checkStageDisjointAll stages tid loc
      let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
      pure ((nd.outId, dst, nd.outDims, true) :: pruned)) = .ok loc' := by
    cases forbid
    · exact hVal
    · (try dsimp only [] at hVal); have ⟨_hNo, hVal⟩ := ex_guard_ok hVal; exact hVal
  (try dsimp only [] at hVal'); have ⟨_u1, hDisj, hVal'⟩ := except_bind_ok hVal'; (try dsimp only [] at hVal'); have ⟨_, _, hVal'⟩ := except_bind_ok hVal'; cases hVal'
  exact liveCleanPad_after_step (outId := nd.outId) (p := fun k => decide (lastUse k > nodeIdx)) (norm := true)
    hLive (stepTask_validateDagNodeTask hStep hp) hDisj

private theorem liveCleanPad_cons_prune {out0 : ValidatedSurface} {loc : LiveLocMap}
    {outId : ValueId} {reg : MemRegion} {d : TensorDims} {norm : Bool} {p : ValueId → Bool} {st : ProgState}
    (hLive : LiveCleanPad out0 loc st)
    (hRv : RegionValid reg d) (hCl : CleanRowPadding out0 reg d st) :
    LiveCleanPad out0 ((outId, reg, d, norm) :: loc.filter fun e => p e.1) st := by
  refine ⟨hLive.1, fun v r dr n hm => ?_⟩
  rcases List.mem_cons.mp hm with hEq | hTail
  · rcases Prod.mk.inj hEq with ⟨_, h1⟩
    rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, _⟩
    exact ⟨hRv, hCl⟩
  · exact hLive.2 v r dr n (List.mem_filter.mp hTail).1

private theorem validateDagStepsWithCont_cleanPad {α : Type} {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α} {r : α} {P : Prop} {forbid : Bool} :
    ∀ {nds : List DagAneNode} {env envEnd : List (ValueId × TensorDims)}
      {nodeIdx tid : Nat} {tasks : List DecodedTask} {loc : LiveLocMap} {st stEnd : ProgState},
      DagNodesValid env nds envEnd →
      validateDagStepsWithCont hwx info out0 tot lastUse finish nodeIdx tid nds tasks loc forbid = .ok r →
      runTasksFrom hwx info tot tid tasks st = .ok stEnd →
      LiveCleanPad out0 loc st →
      (∀ tid' rem' loc' st', finish tid' rem' loc' = .ok r →
        runTasksFrom hwx info tot tid' rem' st' = .ok stEnd → LiveCleanPad out0 loc' st' → P) →
      P
  | [], _, _, _, tid, tasks, loc, st, stEnd, _, hVal, hRun, hLive, hFin => by
    unfold validateDagStepsWithCont at hVal
    exact hFin tid tasks loc st hVal hRun hLive
  | nd :: restNds, env, envEnd, nodeIdx, tid, tasks, loc, st, stEnd, hNV, hVal, hRun, hLive, hFin => by
    rcases hNV with ⟨hNdV, hRestV⟩
    unfold validateDagStepsWithCont at hVal
    cases nd with
    | cSlice inId outId inDims outDims cStart =>
      dsimp only [DagAneNode.Valid] at hNdV
      rcases hNdV with ⟨hOc, hOh, hOw, _, _, _, _, _, hEqH, hEqW, hCSum⟩
      dsimp only at hVal
      split at hVal
      · rename_i r' hMat; cases hVal
        (try dsimp only [] at hMat); have ⟨_, _, hMat⟩ := except_bind_ok hMat; (try dsimp only [] at hMat); have ⟨_hN, hMat⟩ := ex_guard_ok hMat
        cases tasks with
        | nil => cases hMat
        | cons task restTasks =>
          dsimp only at hMat
          (try dsimp only [] at hMat); have ⟨p, hp, hMat⟩ := except_bind_ok hMat; rcases p with ⟨dst, stages⟩
          have hMat' : (do
              checkDisjointAll dst outDims tid loc
              checkStageDisjointAll stages tid loc
              let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
              validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) (tid + 1) restNds restTasks
                ((outId, dst, outDims, true) :: pruned) forbid) = .ok r := by
            cases forbid
            · exact hMat
            · (try dsimp only [] at hMat); have ⟨_hNo, hMat⟩ := ex_guard_ok hMat; exact hMat
          (try dsimp only [] at hMat'); have ⟨_u1, hDisj, hMat'⟩ := except_bind_ok hMat'; (try dsimp only [] at hMat'); have ⟨_, _, hMat'⟩ := except_bind_ok hMat'
          rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
          have hLive1 := liveCleanPad_after_step (outId := outId) (p := fun k => decide (lastUse k > nodeIdx)) (norm := true)
            hLive (stepTask_validateDagViewCopy hSt1 hp) hDisj
          exact validateDagStepsWithCont_cleanPad hRestV hMat' hRun1 hLive1 hFin
      · (try dsimp only [] at hVal); have ⟨pSub, hSub, hVal⟩ := except_bind_ok hVal; rcases pSub with ⟨subReg, srcNorm⟩
        unfold validateDagCSliceSubview at hSub
        (try dsimp only [] at hSub); have ⟨pSrc, hLook, hSub⟩ := ex_reqSome_ok hSub; rcases pSrc with ⟨srcReg, srcD, sN⟩
        (try dsimp only [] at hSub); have ⟨hdEq, hSub⟩ := ex_guard_ok hSub; (try dsimp only [] at hSub); have ⟨_hLay, hSub⟩ := ex_guard_ok hSub; (try dsimp only [] at hSub); have ⟨_hL2, hSub⟩ := ex_guard_ok hSub; (try dsimp only [] at hSub); have ⟨hCanon, hSub⟩ := ex_guard_ok hSub; cases hSub
        have hDEq : srcD = inDims := of_decide_eq_true hdEq; subst hDEq
        rcases hLive.2 inId srcReg srcD srcNorm (lookupLoc_mem hLook) with ⟨hSrcRv, hSrcCl⟩
        have hSubBase64 : (srcReg.port.base + cStart * surfPlane srcD) % 64 = 0 := by
          have h1 := (regionValid_base64 hSrcRv)
          have h2 : (cStart * surfPlane srcD) % 64 = 0 := by rw [Nat.mul_mod, surfPlane_dvd64]; simp
          omega
        have hPlaneEq : surfPlane srcD = surfPlane outDims := by simp [surfPlane, surfRow, hEqH, hEqW]
        have hRowEq : surfRow srcD = surfRow outDims := by simp [surfRow, hEqW]
        have hSubRv : RegionValid { target := srcReg.target, port := { layout := .chw, base := srcReg.port.base + cStart * surfPlane srcD, chanStride := surfPlane srcD, rowStride := surfRow srcD } } outDims := by
          have hC := regionValid_canonChw srcReg.target (srcReg.port.base + cStart * surfPlane srcD) outDims hSubBase64 hOc hOh hOw
          simpa [hPlaneEq, hRowEq] using hC
        have hSubCl := cleanRowPadding_cSlice hSrcCl hCanon hEqH hEqW hCSum
        exact validateDagStepsWithCont_cleanPad hRestV hVal hRun
          (liveCleanPad_cons_prune (p := fun k => decide (lastUse k > nodeIdx)) hLive hSubRv hSubCl) hFin
    | cConcat inIds outId inDims outDims =>
      dsimp only [DagAneNode.Valid] at hNdV
      rcases hNdV with ⟨hOc, hOh, hOw, _, _, hLenEq, hZip, hSumC⟩
      have hDsProps : ∀ d ∈ inDims, 0 < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w := by
        intro d hd
        rcases List.mem_iff_getElem.mp hd with ⟨i, hi, rfl⟩
        have hiIn : i < inIds.length := by omega
        have hMemZ : (inIds[i]'hiIn, inDims[i]'hi) ∈ inIds.zip inDims := by
          rw [List.mem_iff_getElem]
          exact ⟨i, by rw [List.length_zip]; omega, by rw [List.getElem_zip]⟩
        exact (hZip _ hMemZ).2
      dsimp only at hVal
      split at hVal
      · rename_i r' hZc; cases hVal
        (try dsimp only [] at hZc); have ⟨pPar, hPar, hZc⟩ := except_bind_ok hZc; rcases pPar with ⟨parentReg, allNorm⟩
        unfold validateDagZeroCopyCConcat at hPar
        cases inIds with
        | nil => cases hPar
        | cons v0 vs =>
          cases inDims with
          | nil => cases hPar
          | cons d0 ds =>
            dsimp only at hPar
            (try dsimp only [] at hPar); have ⟨p0, hLook0, hPar⟩ := ex_reqSome_ok hPar; rcases p0 with ⟨reg0, d0', n0⟩
            (try dsimp only [] at hPar); have ⟨_hd0, hPar⟩ := ex_guard_ok hPar; (try dsimp only [] at hPar); have ⟨_hLay, hPar⟩ := ex_guard_ok hPar; (try dsimp only [] at hPar); have ⟨_hL2, hPar⟩ := ex_guard_ok hPar
            (try dsimp only [] at hPar); have ⟨allN, hSlices, hPar⟩ := except_bind_ok hPar; cases hPar
            have hBase64 := regionValid_base64 (hLive.2 v0 reg0 d0' n0 (lookupLoc_mem hLook0)).1
            have hParRv := regionValid_canonChw reg0.target reg0.port.base outDims hBase64 hOc hOh hOw
            have hParCl : CleanRowPadding out0 { target := reg0.target, port := { layout := .chw, base := reg0.port.base, chanStride := surfPlane outDims, rowStride := surfRow outDims } } outDims st := by
              intro sp ht _ y hy ch r xb hch hr hxbLo hxbHi hxbEv
              exact checkZeroCopyCConcatSlices_cleanPad hLive hDsProps hSlices sp ht y hy ch r xb
                (Nat.zero_le ch) (by simpa [hSumC] using hch) hr hxbLo hxbHi hxbEv
            exact validateDagStepsWithCont_cleanPad hRestV hZc hRun
              (liveCleanPad_cons_prune (p := fun k => decide (lastUse k > nodeIdx)) hLive hParRv hParCl) hFin
      · (try dsimp only [] at hVal); have ⟨tr, hMat, hVal⟩ := except_bind_ok hVal; rcases tr with ⟨parentReg, nextTid, restTasks⟩
        have hVal' : validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) nextTid restNds restTasks
            ((outId, parentReg, outDims, true) :: loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx)
            forbid = .ok r := by
          cases forbid
          · exact hVal
          · (try dsimp only [] at hVal); have ⟨_hNo, hVal⟩ := ex_guard_ok hVal; exact hVal
        unfold validateDagMatCConcat at hMat
        cases inIds with
        | nil => cases hMat
        | cons v0 vs =>
          cases inDims with
          | nil => cases hMat
          | cons d0 ds =>
            cases tasks with
            | nil => cases hMat
            | cons task0 tasks0 =>
              dsimp only at hMat
              (try dsimp only [] at hMat); have ⟨_, _, hMat⟩ := except_bind_ok hMat; (try dsimp only [] at hMat); have ⟨_hD0, hMat⟩ := ex_guard_ok hMat; (try dsimp only [] at hMat); have ⟨_hN0, hMat⟩ := ex_guard_ok hMat
              (try dsimp only [] at hMat); have ⟨p0, hp0, hMat⟩ := except_bind_ok hMat; rcases p0 with ⟨dst0, stages0⟩
              (try dsimp only [] at hMat); have ⟨_hLay, hMat⟩ := ex_guard_ok hMat; (try dsimp only [] at hMat); have ⟨_hL2, hMat⟩ := ex_guard_ok hMat; (try dsimp only [] at hMat); have ⟨hEq0, hMat⟩ := ex_guard_ok hMat
              (try dsimp only [] at hMat); have ⟨_u1, hDisj0, hMat⟩ := except_bind_ok hMat; (try dsimp only [] at hMat); have ⟨_, _, hMat⟩ := except_bind_ok hMat; (try dsimp only [] at hMat); have ⟨pr, hRest, hMat⟩ := except_bind_ok hMat; rcases pr with ⟨nt, rt⟩; cases hMat
              rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
              have hStep0 := stepTask_validateDagViewCopy hSt1 hp0
              have hLive1 : LiveCleanPad out0 loc st1 := by
                refine ⟨outSingle_of_outWriteStep hStep0 hLive.1, fun v' reg' dr' n' hm => ?_⟩
                rcases hLive.2 v' reg' dr' n' hm with ⟨hRv, hCl⟩
                exact ⟨hRv, cleanRowPadding_of_outWriteStep_disjoint hStep0 hLive.1 hRv hCl
                  (checkDisjointAll_elim hDisj0 v' reg' dr' n' hm)⟩
              rcases hDsProps d0 List.mem_cons_self with ⟨_, hd0H, hd0W⟩
              have hPrev1 := cleanRowPadding_cPrefix_step (cOff := 0) hLive.1 hStep0
                (by simpa using hEq0) hd0H hd0W (fun _ _ _ _ _ _ _ hlt => by omega)
              simp only [Nat.zero_add] at hPrev1
              simp only [cConcatSumC] at hSumC
              rcases validateDagMatCConcatRest_cleanPad
                (fun x hx => hDsProps x (List.mem_cons_of_mem _ hx)) hSumC hRest hRun1 hLive1 hPrev1 with
                ⟨st2, hRun2, hLive2, hParCl⟩
              have hParRv := regionValid_canonChw dst0.target dst0.port.base outDims (regionValid_base64 hStep0.1) hOc hOh hOw
              exact validateDagStepsWithCont_cleanPad hRestV hVal' hRun2
                (liveCleanPad_cons_prune (p := fun k => decide (lastUse k > nodeIdx)) hLive2 hParRv hParCl) hFin
    | hwConcat inIds outId inDims outDims axis =>
      dsimp only [DagAneNode.Valid] at hNdV
      rcases hNdV with ⟨hOc, hOh, hOw, _, hAx23, hInGe2, hLenEq, hZip, hSumAx, hWAl⟩
      have hDsProps : ∀ d ∈ inDims, 0 < d.c ∧ 0 < d.h ∧ 0 < d.w ∧ d.c = outDims.c ∧
          (axis = 2 → d.w = outDims.w) ∧ (axis = 3 → d.h = outDims.h) := by
        intro d hd
        rcases List.mem_iff_getElem.mp hd with ⟨i, hi, rfl⟩
        have hiIn : i < inIds.length := by omega
        have hMemZ : (inIds[i]'hiIn, inDims[i]'hi) ∈ inIds.zip inDims := by
          rw [List.mem_iff_getElem]; exact ⟨i, by rw [List.length_zip]; omega, by rw [List.getElem_zip]⟩
        exact (hZip _ hMemZ).2
      dsimp only at hVal
      have hMatHw : ∀ (hMV : (do
          let (parentReg, nextTaskId, restTasks) ←
            validateDagMatHwConcat info out0 loc inIds inDims outDims axis tid tasks
          if forbid then
            guardOk (match parentReg.target with | .outputSurf _ _ => false | _ => true)
              s!"DAG validator (task {tid}): hwConcat output surface destination forbidden in this context"
          let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
          validateDagStepsWithCont hwx info out0 tot lastUse finish
            (nodeIdx + 1) nextTaskId restNds restTasks ((outId, parentReg, outDims, true) :: pruned) forbid) = .ok r), P := by
        intro hMV
        (try dsimp only [] at hMV); have ⟨tr, hMat, hMV⟩ := except_bind_ok hMV; rcases tr with ⟨parentReg, nextTid, restTasks⟩
        have hMV' : validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) nextTid restNds restTasks
            ((outId, parentReg, outDims, true) :: loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx)
            forbid = .ok r := by
          cases forbid
          · exact hMV
          · (try dsimp only [] at hMV); have ⟨_hNo, hMV⟩ := ex_guard_ok hMV; exact hMV
        unfold validateDagMatHwConcat at hMat
        cases inIds with
        | nil => cases hMat
        | cons v0 vs =>
          cases inDims with
          | nil => cases hMat
          | cons d0 ds =>
            cases tasks with
            | nil => cases hMat
            | cons task0 tasks0 =>
              dsimp only at hMat
              (try dsimp only [] at hMat); have ⟨_, _, hMat⟩ := except_bind_ok hMat; (try dsimp only [] at hMat); have ⟨_hD0, hMat⟩ := ex_guard_ok hMat; (try dsimp only [] at hMat); have ⟨_hN0, hMat⟩ := ex_guard_ok hMat; (try dsimp only [] at hMat); have ⟨_hNd0, hMat⟩ := ex_guard_ok hMat; (try dsimp only [] at hMat); have ⟨hCls0, hMat⟩ := ex_guard_ok hMat
              (try dsimp only [] at hMat); have ⟨p0, hp0, hMat⟩ := except_bind_ok hMat; rcases p0 with ⟨dst0, stages0⟩
              (try dsimp only [] at hMat); have ⟨_hLay, hMat⟩ := ex_guard_ok hMat; (try dsimp only [] at hMat); have ⟨_hL2, hMat⟩ := ex_guard_ok hMat; (try dsimp only [] at hMat); have ⟨hEq0, hMat⟩ := ex_guard_ok hMat
              (try dsimp only [] at hMat); have ⟨_, _, hMat⟩ := except_bind_ok hMat; (try dsimp only [] at hMat); have ⟨_u1, hDisj0, hMat⟩ := except_bind_ok hMat; (try dsimp only [] at hMat); have ⟨_, _, hMat⟩ := except_bind_ok hMat; (try dsimp only [] at hMat); have ⟨pr, hRest, hMat⟩ := except_bind_ok hMat; rcases pr with ⟨nt, rt⟩; cases hMat
              rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
              unfold stepTask at hSt1; (try dsimp only [] at hSt1); have ⟨_, hSt1⟩ := except_ite_throw_ok hSt1; rw [taskKind_eq_of_beq hCls0] at hSt1
              have hStep0 := stepNeViewCopy_outWriteStep hSt1 hp0
              have hLive1 : LiveCleanPad out0 loc st1 := by
                refine ⟨outSingle_of_outWriteStep hStep0 hLive.1, fun v' reg' dr' n' hm => ?_⟩
                rcases hLive.2 v' reg' dr' n' hm with ⟨hRv, hCl⟩
                exact ⟨hRv, cleanRowPadding_of_outWriteStep_disjoint hStep0 hLive.1 hRv hCl
                  (checkDisjointAll_elim hDisj0 v' reg' dr' n' hm)⟩
              have hParRv := regionValid_canonChw dst0.target dst0.port.base outDims (regionValid_base64 hStep0.1) hOc hOh hOw
              rcases hAx23 with rfl | rfl
              · simp only [beq_self_eq_true, ↓reduceIte] at hRest
                change d0.h + hwConcatSumAxis 2 ds = outDims.h at hSumAx
                rcases hDsProps d0 List.mem_cons_self with ⟨_, _, _, hd0C, hd0W, _⟩
                have hPrev1 := cleanRowPadding_hPrefix_step (hOff := 0) hLive.1 hStep0
                  (by simpa using hEq0) hd0C (hd0W rfl) (by omega) (fun _ _ _ _ _ _ _ _ hlt => by omega)
                simp only [Nat.zero_add] at hPrev1
                rcases validateDagMatHwConcatRest_h_cleanPad
                  (fun x hx => by rcases hDsProps x (List.mem_cons_of_mem _ hx) with ⟨_, hh, _, hc, hw, _⟩; exact ⟨hh, hc, hw rfl⟩)
                  hSumAx hRest hRun1 hLive1 hPrev1 with ⟨st2, hRun2, hLive2, hParCl⟩
                exact validateDagStepsWithCont_cleanPad hRestV hMV' hRun2
                  (liveCleanPad_cons_prune (p := fun k => decide (lastUse k > nodeIdx)) hLive2 hParRv hParCl) hFin
              · simp only [show (3 == 2) = false by decide, Bool.false_eq_true, ↓reduceIte] at hRest
                change d0.w + hwConcatSumAxis 3 ds = outDims.w at hSumAx
                have hAl3 := hWAl rfl
                simp only [wConcatPrefixAligned, Bool.and_eq_true, Nat.zero_add] at hAl3
                have hdsNe : ds ≠ [] := by intro h; rw [h] at hLenEq; simp only [List.length_cons, List.length_nil] at hLenEq hInGe2; omega
                rcases validateDagMatHwConcatRest_w_cleanPad (regionValid_base64 hStep0.1) hdsNe
                  (fun x hx => by rcases hDsProps x (List.mem_cons_of_mem _ hx) with ⟨_, _, hw, hc, _, hh⟩; exact ⟨hw, hc, hh rfl⟩)
                  hAl3.2 hSumAx hRest hRun1 hLive1 with ⟨st2, hRun2, hLive2, hParCl⟩
                exact validateDagStepsWithCont_cleanPad hRestV hMV' hRun2
                  (liveCleanPad_cons_prune (p := fun k => decide (lastUse k > nodeIdx)) hLive2 hParRv hParCl) hFin
      by_cases hAx3 : axis == 3
      · simp only [hAx3, ↓reduceIte] at hVal
        split at hVal
        · rename_i r' hZc; cases hVal
          (try dsimp only [] at hZc); have ⟨pPar, hPar, hZc⟩ := except_bind_ok hZc; rcases pPar with ⟨parentReg, allNorm⟩
          have hAxEq3 : axis = 3 := beq_iff_eq.mp hAx3; subst hAxEq3
          unfold validateDagZeroCopyWConcat at hPar
          cases inIds with
          | nil => cases hPar
          | cons v0 vs =>
            cases inDims with
            | nil => cases hPar
            | cons d0 ds =>
              dsimp only at hPar
              (try dsimp only [] at hPar); have ⟨p0, hLook0, hPar⟩ := ex_reqSome_ok hPar; rcases p0 with ⟨reg0, d0', n0⟩
              (try dsimp only [] at hPar); have ⟨_hd0, hPar⟩ := ex_guard_ok hPar; (try dsimp only [] at hPar); have ⟨_hLay, hPar⟩ := ex_guard_ok hPar; (try dsimp only [] at hPar); have ⟨_hL2, hPar⟩ := ex_guard_ok hPar
              (try dsimp only [] at hPar); have ⟨allN, hSlices, hPar⟩ := except_bind_ok hPar; cases hPar
              have hBase64 := regionValid_base64 (hLive.2 v0 reg0 d0' n0 (lookupLoc_mem hLook0)).1
              have hParRv := regionValid_canonChw reg0.target reg0.port.base outDims hBase64 hOc hOh hOw
              have hParCl := checkZeroCopyWConcatSlices_lastClean hLive hBase64 (by simp)
                (fun x hx => by rcases hDsProps x hx with ⟨_, _, hw, hc, _, hh⟩; exact ⟨hw, hc, hh rfl⟩)
                (hWAl rfl) (by simpa using hSumAx) hSlices
              exact validateDagStepsWithCont_cleanPad hRestV hZc hRun
                (liveCleanPad_cons_prune (p := fun k => decide (lastUse k > nodeIdx)) hLive hParRv hParCl) hFin
        · exact hMatHw hVal
      · simp only [hAx3, Bool.false_eq_true, ↓reduceIte] at hVal
        exact hMatHw hVal
    | reshape inId outId inDims outDims applyNorm =>
      dsimp only [DagAneNode.Valid] at hNdV
      rcases hNdV with ⟨hOc, hOh, hOw, _, _, _, hInHPos, _, _⟩
      dsimp only at hVal
      split at hVal
      · rename_i r' hZc; cases hVal
        (try dsimp only [] at hZc); have ⟨pOut, hOut, hZc⟩ := except_bind_ok hZc; rcases pOut with ⟨outReg, srcNorm⟩
        unfold validateDagZeroCopyReshape at hOut
        (try dsimp only [] at hOut); have ⟨pSrc, hLook, hOut⟩ := ex_reqSome_ok hOut; rcases pSrc with ⟨srcReg, srcD, sN⟩
        (try dsimp only [] at hOut); have ⟨hdEq, hOut⟩ := ex_guard_ok hOut; (try dsimp only [] at hOut); have ⟨_hAN, hOut⟩ := ex_guard_ok hOut; (try dsimp only [] at hOut); have ⟨_hLay, hOut⟩ := ex_guard_ok hOut; (try dsimp only [] at hOut); have ⟨_hL2, hOut⟩ := ex_guard_ok hOut
        (try dsimp only [] at hOut); have ⟨hWCH, hOut⟩ := ex_guard_ok hOut; (try dsimp only [] at hOut); have ⟨hCanon, hOut⟩ := ex_guard_ok hOut; cases hOut
        have hDEq : srcD = inDims := of_decide_eq_true hdEq
        rw [hDEq] at hLook
        simp only [Bool.and_eq_true, beq_iff_eq] at hWCH
        rcases hLive.2 inId srcReg inDims srcNorm (lookupLoc_mem hLook) with ⟨hSrcRv, hSrcCl⟩
        have hOutRv := regionValid_canonChw srcReg.target srcReg.port.base outDims (regionValid_base64 hSrcRv) hOc hOh hOw
        have hOutCl := cleanRowPadding_zeroCopyReshape hSrcCl hCanon hInHPos hWCH.1 hWCH.2
        exact validateDagStepsWithCont_cleanPad hRestV hZc hRun
          (liveCleanPad_cons_prune (p := fun k => decide (lastUse k > nodeIdx)) hLive hOutRv hOutCl) hFin
      · cases tasks with
        | nil => cases hVal
        | cons task restTasks =>
          (try dsimp only [] at hVal); have ⟨loc', hStepVal, hVal⟩ := except_bind_ok hVal
          rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
          exact validateDagStepsWithCont_cleanPad hRestV hVal hRun1 (validateDagStep_cleanPad hSt1 hStepVal hLive) hFin
    | transpose inId outId inDims outDims perm =>
      dsimp only at hVal
      cases tasks with
      | nil => cases hVal
      | cons task restTasks =>
        (try dsimp only [] at hVal); have ⟨_hNd, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hD, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hN, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hCls, hVal⟩ := ex_guard_ok hVal
        (try dsimp only [] at hVal); have ⟨p, hp, hVal⟩ := except_bind_ok hVal; rcases p with ⟨dst, stages⟩
        have hVal' : (do
            checkStridedDisjointAll dst outDims tid loc
            checkStageDisjointAll stages tid loc
            let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
            validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) (tid + 1) restNds restTasks
              ((outId, dst, outDims, true) :: pruned) forbid) = .ok r := by
          cases forbid
          · exact hVal
          · (try dsimp only [] at hVal); have ⟨_hNo, hVal⟩ := ex_guard_ok hVal; exact hVal
        (try dsimp only [] at hVal'); have ⟨_u1, hDisj, hVal'⟩ := except_bind_ok hVal'; (try dsimp only [] at hVal'); have ⟨_, _, hVal'⟩ := except_bind_ok hVal'
        rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
        unfold stepTask at hSt1; (try dsimp only [] at hSt1); have ⟨_, hSt1⟩ := except_ite_throw_ok hSt1; rw [taskKind_eq_of_beq hCls] at hSt1
        exact validateDagStepsWithCont_cleanPad hRestV hVal' hRun1
          (liveCleanPad_after_stridedStep (p := fun k => decide (lastUse k > nodeIdx)) (outId := outId) (norm := true)
            hLive (stepTranspose_outWriteStep hSt1 hp) hDisj) hFin
    | slice4D inId outId inDims outDims c0 h0 w0 cStep hStep' =>
      dsimp only [DagAneNode.Valid] at hNdV
      rcases hNdV with ⟨hOc, hOh, hOw, _, _, _, _, _, _, _, _, _, _, _, hHLt, _⟩
      dsimp only at hVal
      split at hVal
      · rename_i r' hZc; cases hVal
        (try dsimp only [] at hZc); have ⟨pSub, hSub, hZc⟩ := except_bind_ok hZc; rcases pSub with ⟨subReg, srcNorm⟩
        unfold validateDagHSliceSubview at hSub
        (try dsimp only [] at hSub); have ⟨pSrc, hLook, hSub⟩ := ex_reqSome_ok hSub; rcases pSrc with ⟨srcReg, srcD, sN⟩
        (try dsimp only [] at hSub); have ⟨hdEq, hSub⟩ := ex_guard_ok hSub; (try dsimp only [] at hSub); have ⟨hHCond, hSub⟩ := ex_guard_ok hSub; (try dsimp only [] at hSub); have ⟨_hLay, hSub⟩ := ex_guard_ok hSub; (try dsimp only [] at hSub); have ⟨_hL2, hSub⟩ := ex_guard_ok hSub; (try dsimp only [] at hSub); have ⟨hCanon, hSub⟩ := ex_guard_ok hSub; cases hSub
        have hDEq : srcD = inDims := of_decide_eq_true hdEq; subst hDEq
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hHCond
        rcases hHCond with ⟨⟨⟨⟨⟨⟨hInC1, hOutC1⟩, _⟩, _⟩, hW⟩, hHStep1⟩, _⟩
        rcases hLive.2 inId srcReg srcD srcNorm (lookupLoc_mem hLook) with ⟨hSrcRv, hSrcCl⟩
        have hSubBase64 : (srcReg.port.base + h0 * surfRow srcD) % 64 = 0 := by
          have h1 := (regionValid_base64 hSrcRv)
          have h2 : (h0 * surfRow srcD) % 64 = 0 := by rw [Nat.mul_mod, surfRow_dvd64]; simp
          omega
        have hSubRv := regionValid_canonChw srcReg.target (srcReg.port.base + h0 * surfRow srcD) outDims hSubBase64 hOc hOh hOw
        have hHLe : h0 + outDims.h ≤ srcD.h := by rw [hHStep1, Nat.mul_one] at hHLt; omega
        have hSubCl := cleanRowPadding_hSlice hSrcCl hCanon hInC1 hOutC1 hW hHLe
        exact validateDagStepsWithCont_cleanPad hRestV hZc hRun
          (liveCleanPad_cons_prune (p := fun k => decide (lastUse k > nodeIdx)) hLive hSubRv hSubCl) hFin
      · cases tasks with
        | nil => cases hVal
        | cons task restTasks =>
          (try dsimp only [] at hVal); have ⟨loc', hStepVal, hVal⟩ := except_bind_ok hVal
          rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
          exact validateDagStepsWithCont_cleanPad hRestV hVal hRun1 (validateDagStep_cleanPad hSt1 hStepVal hLive) hFin
    | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
      dsimp only [DagAneNode.Valid] at hNdV
      have hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w := ⟨hNdV.1, hNdV.2.1, hNdV.2.2.1⟩
      dsimp only at hVal
      by_cases hDense : isDw = false ∧ hx = 1 ∧ vy = 1 ∧ edgePad = false
      · rcases hDense with ⟨rfl, rfl, rfl, rfl⟩
        cases tasks with
        | nil => cases hVal
        | cons task0 rest0 =>
          dsimp only at hVal
          (try dsimp only [] at hVal); have ⟨_hCls, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨cd, _hCd, hVal⟩ := except_bind_ok hVal; rcases cd with ⟨_, _, _, dc0, _, _⟩
          by_cases hdc : dc0 == outDims.c
          · simp only [hdc, ↓reduceIte] at hVal
            (try dsimp only [] at hVal); have ⟨loc', hStepVal, hVal⟩ := except_bind_ok hVal
            rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
            exact validateDagStepsWithCont_cleanPad hRestV hVal hRun1 (validateDagStep_cleanPad hSt1 hStepVal hLive) hFin
          · simp only [hdc, Bool.false_eq_true, ↓reduceIte] at hVal
            (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hD, hVal⟩ := ex_guard_ok hVal
            (try dsimp only [] at hVal); have ⟨cs, hSok, hVal⟩ := except_bind_ok hVal; rcases cs with ⟨slices, afterConvId, afterConvTasks⟩
            rcases collectSokConvSlices_chain (acc := []) (sliceLoc := []) rfl (fun _ h => by cases h)
              hSok hRun hLive with ⟨st1, sliceLoc', hRun1, hLive1, hChain, hSlIn⟩
            have hBaseLive1 : LiveCleanPad out0 (loc.filter fun e => lastUse e.1 > nodeIdx) st1 :=
              ⟨hLive1.1, fun v rg dr n hm => hLive1.2 v rg dr n (List.mem_append_right _ (List.mem_filter.mp hm).1)⟩
            split at hVal
            · rename_i r' h1A; cases hVal
              (try dsimp only [] at h1A); have ⟨parentReg, hZc, h1A⟩ := except_bind_ok h1A
              have hSlLive1 : LiveCleanPad out0 sliceLoc' st1 :=
                ⟨hLive1.1, fun v rg dr n hm => hLive1.2 v rg dr n (List.mem_append_left _ hm)⟩
              rcases checkSokZeroCopy_cleanPad hOutPos hSlLive1
                (fun sl hsl => by rcases sokSliceChain_hw hChain sl hsl with ⟨hh, hw⟩; exact ⟨hh, hw, hSlIn sl hsl⟩)
                (fun ch hch => sokSliceChain_cov hChain ch (Nat.zero_le _) hch) hZc with ⟨hParRv, hParCl⟩
              exact validateDagStepsWithCont_cleanPad hRestV h1A hRun1
                ⟨hLive1.1, fun v rg dr n hm => by
                  rcases List.mem_cons.mp hm with hEq | hTail
                  · rcases Prod.mk.inj hEq with ⟨_, h1⟩; rcases Prod.mk.inj h1 with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, _⟩
                    exact ⟨hParRv, hParCl⟩
                  · exact hBaseLive1.2 v rg dr n hTail⟩ hFin
            · (try dsimp only [] at hVal); have ⟨mj, hMat, hVal⟩ := except_bind_ok hVal; rcases mj with ⟨parentReg, afterJoinId, afterJoinTasks⟩
              unfold validateSokMatCopies at hMat
              cases slices with
              | nil => cases hMat
              | cons sl0 restSl =>
                rcases sl0 with ⟨srcReg0, d0, c0⟩
                cases afterConvTasks with
                | nil => cases hMat
                | cons t0 rt0 =>
                  dsimp only at hMat
                  rcases hChain with ⟨rfl, hd0H, hd0W, hRestCh⟩
                  (try dsimp only [] at hMat); have ⟨_hc0, hMat⟩ := ex_guard_ok hMat; (try dsimp only [] at hMat); have ⟨p0, hp0, hMat⟩ := except_bind_ok hMat; rcases p0 with ⟨dst0, stages0⟩
                  have hMat' : (do
                      guardOk (dst0.port.layout == MemLayout.chw) s!"DAG validator (task {afterConvId}): SOK materialized copy destination must have CHW layout"
                      guardOk (match dst0.target with | .l2 => false | _ => true) s!"DAG validator (task {afterConvId}): SOK materialized copy destination cannot be L2-resident"
                      let parentReg : MemRegion := { target := dst0.target, port := { layout := .chw, base := dst0.port.base, chanStride := surfPlane outDims, rowStride := surfRow outDims } }
                      guardOk (memRegionEquiv d0 dst0 parentReg) s!"DAG validator (task {afterConvId}): SOK materialized copy 0 destination mismatch"
                      let unreadLoc : LiveLocMap := restSl.map fun (p : MemRegion × TensorDims × Nat) => (0, p.1, p.2.1, true)
                      let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
                      checkDisjointAll dst0 d0 afterConvId (unreadLoc ++ pruned)
                      checkStageDisjointAll stages0 afterConvId (unreadLoc ++ pruned)
                      let (nextTaskId, remTasks) ← validateSokMatCopiesRest info out0 pruned outDims dst0.target dst0.port.base (afterConvId + 1) restSl rt0 forbid
                      pure (parentReg, nextTaskId, remTasks)) = .ok (parentReg, afterJoinId, afterJoinTasks) := by
                    cases forbid
                    · exact hMat
                    · (try dsimp only [] at hMat); have ⟨_hNo, hMat⟩ := ex_guard_ok hMat; exact hMat
                  (try dsimp only [] at hMat'); have ⟨_hL, hMat'⟩ := ex_guard_ok hMat'; (try dsimp only [] at hMat'); have ⟨_hL2, hMat'⟩ := ex_guard_ok hMat'; (try dsimp only [] at hMat'); have ⟨hEq0, hMat'⟩ := ex_guard_ok hMat'
                  (try dsimp only [] at hMat'); have ⟨_u1, hDisj0, hMat'⟩ := except_bind_ok hMat'; (try dsimp only [] at hMat'); have ⟨_, _, hMat'⟩ := except_bind_ok hMat'; (try dsimp only [] at hMat'); have ⟨pr, hRest, hMat'⟩ := except_bind_ok hMat'; rcases pr with ⟨nt, rt⟩; cases hMat'
                  rcases ex_stepTask_split hRun1 with ⟨st2, hSt2, hRun2⟩
                  have hStep0 := stepTask_validateDagViewCopy hSt2 hp0
                  have hBaseLive2 : LiveCleanPad out0 (loc.filter fun e => lastUse e.1 > nodeIdx) st2 := by
                    refine ⟨outSingle_of_outWriteStep hStep0 hBaseLive1.1, fun v' rg' dr' n' hm => ?_⟩
                    rcases hBaseLive1.2 v' rg' dr' n' hm with ⟨hRv, hCl⟩
                    exact ⟨hRv, cleanRowPadding_of_outWriteStep_disjoint hStep0 hBaseLive1.1 hRv hCl
                      (checkDisjointAll_elim hDisj0 v' rg' dr' n' (List.mem_append_right _ hm))⟩
                  have hPrev1 := cleanRowPadding_cPrefix_step (cOff := 0) hBaseLive1.1 hStep0
                    (by simpa using hEq0) hd0H hd0W (fun _ _ _ _ _ _ _ hlt => by omega)
                  simp only [Nat.zero_add] at hPrev1
                  rcases validateSokMatCopiesRest_cleanPad (by simpa using hRestCh) hRest hRun2 hBaseLive2 hPrev1 with
                    ⟨st3, hRun3, hBaseLive3, hParCl⟩
                  have hParRv := regionValid_canonChw dst0.target dst0.port.base outDims (regionValid_base64 hStep0.1) hOutPos.1 hOutPos.2.1 hOutPos.2.2
                  exact validateDagStepsWithCont_cleanPad hRestV hVal hRun3
                    ⟨hBaseLive3.1, fun v rg dr n hm => by
                      rcases List.mem_cons.mp hm with hEq | hTail
                      · rcases Prod.mk.inj hEq with ⟨_, h1⟩; rcases Prod.mk.inj h1 with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, _⟩
                        exact ⟨hParRv, hParCl⟩
                      · exact hBaseLive3.2 v rg dr n hTail⟩ hFin
      · have hWild : ∀ (hW : (match tasks with
            | task :: restTasks => do
              let loc' ← validateDagStep hwx info out0 tot lastUse nodeIdx tid
                (.neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad) task loc forbid
              validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) (tid + 1) restNds restTasks loc' forbid
            | [] => .error s!"DAG validator (task {tid}): ran out of decoded tasks at node {nodeIdx}") = .ok r), P := by
          intro hW
          cases tasks with
          | nil => cases hW
          | cons task restTasks =>
            (try dsimp only [] at hW); have ⟨loc', hStepVal, hW⟩ := except_bind_ok hW
            rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
            exact validateDagStepsWithCont_cleanPad hRestV hW hRun1 (validateDagStep_cleanPad hSt1 hStepVal hLive) hFin
        cases isDw with
        | true => exact hWild hVal
        | false =>
          cases hx with
          | zero => exact hWild hVal
          | succ hx' =>
            cases hx' with
            | succ _ => exact hWild hVal
            | zero =>
              cases vy with
              | zero => exact hWild hVal
              | succ vy' =>
                cases vy' with
                | succ _ => exact hWild hVal
                | zero =>
                  cases edgePad with
                  | true => exact hWild hVal
                  | false => exact absurd ⟨rfl, rfl, rfl, rfl⟩ hDense
    | neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act =>
      dsimp only [DagAneNode.Valid] at hNdV
      have hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w := ⟨hNdV.1, hNdV.2.1, hNdV.2.2.1⟩
      dsimp only at hVal
      cases tasks with
      | nil => cases hVal
      | cons task0 rest0 =>
        dsimp only at hVal
        (try dsimp only [] at hVal); have ⟨_hCls, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨cd, _hCd, hVal⟩ := except_bind_ok hVal; rcases cd with ⟨_, _, _, dc0, _, _⟩
        by_cases hdc : dc0 == outDims.c
        · simp only [hdc, ↓reduceIte] at hVal
          (try dsimp only [] at hVal); have ⟨loc', hStepVal, hVal⟩ := except_bind_ok hVal
          rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
          exact validateDagStepsWithCont_cleanPad hRestV hVal hRun1 (validateDagStep_cleanPad hSt1 hStepVal hLive) hFin
        · simp only [hdc, Bool.false_eq_true, ↓reduceIte] at hVal
          (try dsimp only [] at hVal); have ⟨pSrc, _hSrc, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hD, hVal⟩ := ex_guard_ok hVal
          have hSokTail : ∀ (forcedBShift? : Option Nat),
              (do
                let (slices, afterConvId, afterConvTasks) ←
                  collectSokQuantConvSlices hwx info out0 tot inDims outDims kh kw pt pl
                    qWeights bias? forcedBShift? act pSrc.1 loc 0 tid (task0 :: rest0) [] [] forbid
                let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
                let pat1ARes : Except String α := do
                  let parentReg ← checkSokZeroCopy outDims tid slices
                  validateDagStepsWithCont hwx info out0 tot lastUse finish
                    (nodeIdx + 1) afterConvId restNds afterConvTasks ((outId, parentReg, outDims, true) :: pruned) forbid
                match pat1ARes with
                | .ok r => .ok r
                | .error _ => do
                  let (parentReg, afterJoinId, afterJoinTasks) ←
                    validateSokMatCopies info out0 pruned outDims slices afterConvId afterConvTasks forbid
                  validateDagStepsWithCont hwx info out0 tot lastUse finish
                    (nodeIdx + 1) afterJoinId restNds afterJoinTasks ((outId, parentReg, outDims, true) :: pruned) forbid) = .ok r → P := by
            intro fbs hV
            (try dsimp only [] at hV); have ⟨cs, hSok, hV⟩ := except_bind_ok hV; rcases cs with ⟨slices, afterConvId, afterConvTasks⟩
            rcases collectSokQuantConvSlices_chain (acc := []) (sliceLoc := []) rfl (fun _ h => by cases h)
              hSok hRun hLive with ⟨st1, sliceLoc', hRun1, hLive1, hChain, hSlIn⟩
            have hBaseLive1 : LiveCleanPad out0 (loc.filter fun e => lastUse e.1 > nodeIdx) st1 :=
              ⟨hLive1.1, fun v rg dr n hm => hLive1.2 v rg dr n (List.mem_append_right _ (List.mem_filter.mp hm).1)⟩
            split at hV
            · rename_i r' h1A; cases hV
              (try dsimp only [] at h1A); have ⟨parentReg, hZc, h1A⟩ := except_bind_ok h1A
              have hSlLive1 : LiveCleanPad out0 sliceLoc' st1 :=
                ⟨hLive1.1, fun v rg dr n hm => hLive1.2 v rg dr n (List.mem_append_left _ hm)⟩
              rcases checkSokZeroCopy_cleanPad hOutPos hSlLive1
                (fun sl hsl => by rcases sokSliceChain_hw hChain sl hsl with ⟨hh, hw⟩; exact ⟨hh, hw, hSlIn sl hsl⟩)
                (fun ch hch => sokSliceChain_cov hChain ch (Nat.zero_le _) hch) hZc with ⟨hParRv, hParCl⟩
              exact validateDagStepsWithCont_cleanPad hRestV h1A hRun1
                ⟨hLive1.1, fun v rg dr n hm => by
                  rcases List.mem_cons.mp hm with hEq | hTail
                  · rcases Prod.mk.inj hEq with ⟨_, h1⟩; rcases Prod.mk.inj h1 with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, _⟩
                    exact ⟨hParRv, hParCl⟩
                  · exact hBaseLive1.2 v rg dr n hTail⟩ hFin
            · (try dsimp only [] at hV); have ⟨mj, hMat, hV⟩ := except_bind_ok hV; rcases mj with ⟨parentReg, afterJoinId, afterJoinTasks⟩
              unfold validateSokMatCopies at hMat
              cases slices with
              | nil => cases hMat
              | cons sl0 restSl =>
                rcases sl0 with ⟨srcReg0, d0, c0⟩
                cases afterConvTasks with
                | nil => cases hMat
                | cons t0 rt0 =>
                  dsimp only at hMat
                  rcases hChain with ⟨rfl, hd0H, hd0W, hRestCh⟩
                  (try dsimp only [] at hMat); have ⟨_hc0, hMat⟩ := ex_guard_ok hMat; (try dsimp only [] at hMat); have ⟨p0, hp0, hMat⟩ := except_bind_ok hMat; rcases p0 with ⟨dst0, stages0⟩
                  have hMat' : (do
                      guardOk (dst0.port.layout == MemLayout.chw) s!"DAG validator (task {afterConvId}): SOK materialized copy destination must have CHW layout"
                      guardOk (match dst0.target with | .l2 => false | _ => true) s!"DAG validator (task {afterConvId}): SOK materialized copy destination cannot be L2-resident"
                      let parentReg : MemRegion := { target := dst0.target, port := { layout := .chw, base := dst0.port.base, chanStride := surfPlane outDims, rowStride := surfRow outDims } }
                      guardOk (memRegionEquiv d0 dst0 parentReg) s!"DAG validator (task {afterConvId}): SOK materialized copy 0 destination mismatch"
                      let unreadLoc : LiveLocMap := restSl.map fun (p : MemRegion × TensorDims × Nat) => (0, p.1, p.2.1, true)
                      let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
                      checkDisjointAll dst0 d0 afterConvId (unreadLoc ++ pruned)
                      checkStageDisjointAll stages0 afterConvId (unreadLoc ++ pruned)
                      let (nextTaskId, remTasks) ← validateSokMatCopiesRest info out0 pruned outDims dst0.target dst0.port.base (afterConvId + 1) restSl rt0 forbid
                      pure (parentReg, nextTaskId, remTasks)) = .ok (parentReg, afterJoinId, afterJoinTasks) := by
                    cases forbid
                    · exact hMat
                    · (try dsimp only [] at hMat); have ⟨_hNo, hMat⟩ := ex_guard_ok hMat; exact hMat
                  (try dsimp only [] at hMat'); have ⟨_hL, hMat'⟩ := ex_guard_ok hMat'; (try dsimp only [] at hMat'); have ⟨_hL2, hMat'⟩ := ex_guard_ok hMat'; (try dsimp only [] at hMat'); have ⟨hEq0, hMat'⟩ := ex_guard_ok hMat'
                  (try dsimp only [] at hMat'); have ⟨_u1, hDisj0, hMat'⟩ := except_bind_ok hMat'; (try dsimp only [] at hMat'); have ⟨_, _, hMat'⟩ := except_bind_ok hMat'; (try dsimp only [] at hMat'); have ⟨pr, hRest, hMat'⟩ := except_bind_ok hMat'; rcases pr with ⟨nt, rt⟩; cases hMat'
                  rcases ex_stepTask_split hRun1 with ⟨st2, hSt2, hRun2⟩
                  have hStep0 := stepTask_validateDagViewCopy hSt2 hp0
                  have hBaseLive2 : LiveCleanPad out0 (loc.filter fun e => lastUse e.1 > nodeIdx) st2 := by
                    refine ⟨outSingle_of_outWriteStep hStep0 hBaseLive1.1, fun v' rg' dr' n' hm => ?_⟩
                    rcases hBaseLive1.2 v' rg' dr' n' hm with ⟨hRv, hCl⟩
                    exact ⟨hRv, cleanRowPadding_of_outWriteStep_disjoint hStep0 hBaseLive1.1 hRv hCl
                      (checkDisjointAll_elim hDisj0 v' rg' dr' n' (List.mem_append_right _ hm))⟩
                  have hPrev1 := cleanRowPadding_cPrefix_step (cOff := 0) hBaseLive1.1 hStep0
                    (by simpa using hEq0) hd0H hd0W (fun _ _ _ _ _ _ _ hlt => by omega)
                  simp only [Nat.zero_add] at hPrev1
                  rcases validateSokMatCopiesRest_cleanPad (by simpa using hRestCh) hRest hRun2 hBaseLive2 hPrev1 with
                    ⟨st3, hRun3, hBaseLive3, hParCl⟩
                  have hParRv := regionValid_canonChw dst0.target dst0.port.base outDims (regionValid_base64 hStep0.1) hOutPos.1 hOutPos.2.1 hOutPos.2.2
                  exact validateDagStepsWithCont_cleanPad hRestV hV hRun3
                    ⟨hBaseLive3.1, fun v rg dr n hm => by
                      rcases List.mem_cons.mp hm with hEq | hTail
                      · rcases Prod.mk.inj hEq with ⟨_, h1⟩; rcases Prod.mk.inj h1 with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, _⟩
                        exact ⟨hParRv, hParCl⟩
                      · exact hBaseLive3.2 v rg dr n hTail⟩ hFin
          cases qWeights with
          | pal _ _ _ => dsimp only at hVal; (try dsimp only [] at hVal); have ⟨fbs, _hFbs, hVal⟩ := except_bind_ok hVal; exact hSokTail fbs hVal
          | int _ _ _ _ _ _ =>
            cases bias? with
            | none => dsimp only at hVal; (try dsimp only [] at hVal); have ⟨fbs, _hFbs, hVal⟩ := except_bind_ok hVal; exact hSokTail fbs hVal
            | some _ => dsimp only at hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨fbs, _hFbs, hVal⟩ := except_bind_ok hVal; exact hSokTail fbs hVal
    | neMatmul aId bId outId heads m k n m0 totalM scaleBits =>
      have hNdVOrig := hNdV
      dsimp only [DagAneNode.Valid] at hNdV
      rcases hNdV with ⟨hHPos, _, _, _, hNPos, hm0Le, _⟩
      have hTotMPos : 0 < totalM := by omega
      dsimp only at hVal
      by_cases hSgl : (m == totalM && m0 == 0) = true
      · simp only [hSgl, ↓reduceIte] at hVal
        cases tasks with
        | nil => cases hVal
        | cons task restTasks =>
          (try dsimp only [] at hVal); have ⟨loc', hStepVal, hVal⟩ := except_bind_ok hVal
          rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
          exact validateDagStepsWithCont_cleanPad hRestV hVal hRun1 (validateDagStep_cleanPad hSt1 hStepVal hLive) hFin
      · simp only [hSgl, Bool.false_eq_true, ↓reduceIte] at hVal
        cases hSplit : splitMatmulSliceGroup aId bId heads k n totalM scaleBits 0 []
            (.neMatmul aId bId outId heads m k n m0 totalM scaleBits :: restNds) with
        | none => rw [hSplit] at hVal; cases hVal
        | some grp =>
          rcases grp with ⟨slices, joinOutId, remNds⟩
          rw [hSplit] at hVal; dsimp only at hVal
          have _hlt : remNds.length < (DagAneNode.neMatmul aId bId outId heads m k n m0 totalM scaleBits :: restNds).length :=
            splitMatmulSliceGroup_lt aId bId heads k n totalM scaleBits hSplit
          rcases splitMatmulSliceGroup_props (fun _ h => by cases h) (fun _ h => by omega) hSplit with
            ⟨hSlBnd, hSlCov, hRemVFn⟩
          rcases hRemVFn env envEnd ⟨hNdVOrig, hRestV⟩ with ⟨env', hRemV⟩
          (try dsimp only [] at hVal); have ⟨_hEsc, hVal⟩ := ex_guard_ok hVal
          (try dsimp only [] at hVal); have ⟨pa, _hLA, hVal⟩ := ex_reqSome_ok hVal; rcases pa with ⟨aReg, _aD, _aN⟩
          (try dsimp only [] at hVal); have ⟨pb, _hLB, hVal⟩ := ex_reqSome_ok hVal; rcases pb with ⟨bReg, _bD, _bN⟩
          (try dsimp only [] at hVal); have ⟨_hInD, hVal⟩ := ex_guard_ok hVal
          (try dsimp only [] at hVal); have ⟨ms, hMs, hVal⟩ := except_bind_ok hVal; rcases ms with ⟨parentReg, nextTid, remTasks⟩
          unfold validateMatmulSlices at hMs
          cases slices with
          | nil => cases hMs
          | cons sl0 restSl =>
            rcases sl0 with ⟨s0Id, sm0, smi⟩
            cases tasks with
            | nil => cases hMs
            | cons task0 restTasks =>
              dsimp only at hMs
              (try dsimp only [] at hMs); have ⟨hm00, hMs⟩ := ex_guard_ok hMs; (try dsimp only [] at hMs); have ⟨_hNd, hMs⟩ := ex_guard_ok hMs; (try dsimp only [] at hMs); have ⟨hCls, hMs⟩ := ex_guard_ok hMs
              (try dsimp only [] at hMs); have ⟨p0, hp0, hMs⟩ := except_bind_ok hMs; rcases p0 with ⟨dst0, stages0⟩
              (try dsimp only [] at hMs); have ⟨hDma0, hMs⟩ := ex_guard_ok hMs
              have hMs' : (do
                  let outDims : TensorDims := { c := heads * totalM, h := 1, w := n }
                  let rowBN := surfRow outDims
                  guardOk ((smi == 1 || dst0.mStride == rowBN) && (heads == 1 || dst0.nStride == totalM * rowBN))
                    s!"DAG validator (task {tid}): multi-slice neMatmul slice 0 destination stride mismatch"
                  let parentReg : MemRegion := { target := dst0.target, port := { layout := .chw, base := dst0.base, chanStride := rowBN, rowStride := rowBN } }
                  checkDisjointAll parentReg outDims tid loc
                  checkStageDisjointAll stages0 tid loc
                  let (nextTaskId, remTasks) ← validateMatmulSlicesRest info out0 tot heads k n totalM scaleBits aReg bReg loc dst0.target dst0.base rowBN (tid + 1) restSl restTasks
                  pure (parentReg, nextTaskId, remTasks)) = .ok (parentReg, nextTid, remTasks) := by
                cases forbid
                · exact hMs
                · (try dsimp only [] at hMs); have ⟨_hNo, hMs⟩ := ex_guard_ok hMs; exact hMs
              (try dsimp only [] at hMs'); have ⟨hSt0, hMs'⟩ := ex_guard_ok hMs'; (try dsimp only [] at hMs'); have ⟨_u1, hDisjP, hMs'⟩ := except_bind_ok hMs'; (try dsimp only [] at hMs'); have ⟨_, _, hMs'⟩ := except_bind_ok hMs'
              (try dsimp only [] at hMs'); have ⟨pr, hRest, hMs'⟩ := except_bind_ok hMs'; rcases pr with ⟨nt, rt⟩; cases hMs'
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm00 hDma0 hSt0
              rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
              unfold stepTask at hSt1; (try dsimp only [] at hSt1); have ⟨_, hSt1⟩ := except_ite_throw_ok hSt1; rw [taskKind_eq_of_beq hCls] at hSt1
              have hBase64 := validateDagNeMatmulRaw_base64 hp0
              have hBnd0 : 0 + smi ≤ totalM := by rw [← hm00]; exact hSlBnd (s0Id, sm0, smi) List.mem_cons_self
              rcases stepNeMatmul_slice_clean hSt1 hp0 hBnd0 hDma0.1 rfl (by simp) hBase64 hSt0.1 hSt0.2 with
                ⟨_, _, _, hNoOut0, hOut0⟩
              have hSing1 : OutSingle out0 st1 := by
                by_cases hPt : ∃ sp', dst0.target = .outputSurf out0.sect.addr sp'
                · rcases hPt with ⟨sp', hPt'⟩; rcases hLive.1 with ⟨y, hy⟩
                  rcases hOut0 sp' hPt' y hy with ⟨y', hy', _, _⟩; exact ⟨y', hy'⟩
                · rcases hLive.1 with ⟨y, hy⟩; exact ⟨y, (hNoOut0 (fun sp' h => hPt ⟨sp', h⟩)).trans hy⟩
              have hLive1 : LiveCleanPad out0 loc st1 := by
                refine ⟨hSing1, fun v' reg' dr' n' hm => ?_⟩
                rcases hLive.2 v' reg' dr' n' hm with ⟨hRv, hCl⟩
                exact ⟨hRv, matmulSlice_preserves_disjoint_cleanPad hLive.1 hRv hCl
                  (checkDisjointAll_elim hDisjP v' reg' dr' n' hm) hNoOut0
                  (fun sp ht y hy => by rcases hOut0 sp ht y hy with ⟨y', hy', _, hP⟩; exact ⟨y', hy', hP⟩)
                  hBnd0⟩
              have hPrev1 : ∀ sp, dst0.target = .outputSurf out0.sect.addr sp → ∀ y', st1.outputs = #[(out0, y')] →
                  ∀ bi m' xb, bi < heads → m' < totalM → m' < smi → 2 * n ≤ xb → xb < alignUp (2 * n) 64 → xb % 2 = 0 →
                    y'.getD ((dst0.base + (bi * totalM + m') * alignUp (2 * n) 64 + xb) / 2) none = none := by
                intro sp ht y' hy' bi m' xb hbi _ hm' hxbLo hxbHi hxbEv
                rcases hLive.1 with ⟨y, hy⟩
                rcases hOut0 sp ht y hy with ⟨y'', hy'', hCl0, _⟩
                rw [hy''] at hy'; have hY := singleton_out_snd_eq hy'; subst hY
                simpa using hCl0 bi m' xb hbi hm' hxbLo hxbHi hxbEv
              rcases validateMatmulSlicesRest_cleanPad (covered := fun m' => m' < smi) hBase64 hDisjP
                (fun s hs => hSlBnd s (List.mem_cons_of_mem _ hs))
                (fun m' hm' => by
                  rcases hSlCov m' hm' with ⟨s, hs, h1, h2⟩
                  rcases List.mem_cons.mp hs with rfl | hs'
                  · exact Or.inl (by dsimp only at h2; omega)
                  · exact Or.inr ⟨s, hs', h1, h2⟩)
                hRest hRun1 hLive1 hPrev1 with ⟨st2, hRun2, hLive2, hParCl⟩
              have hParRv : RegionValid { target := dst0.target, port := { layout := .chw, base := dst0.base, chanStride := alignUp (2 * n) 64, rowStride := alignUp (2 * n) 64 } } { c := heads * totalM, h := 1, w := n } := by
                have hC := regionValid_canonChw dst0.target dst0.base { c := heads * totalM, h := 1, w := n } hBase64 (Nat.mul_pos hHPos hTotMPos) Nat.zero_lt_one hNPos
                simpa [surfPlane, surfRow] using hC
              exact validateDagStepsWithCont_cleanPad hRemV hVal hRun2
                (liveCleanPad_cons_prune (p := fun k => decide (lastUse k > nodeIdx + ((s0Id, sm0, smi) :: restSl).length)) hLive2 hParRv hParCl) hFin
    | matmulJoin _ _ _ _ _ _ => cases hVal
    | _ =>
      cases tasks with
      | nil => cases hVal
      | cons task restTasks =>
        (try dsimp only [] at hVal); have ⟨loc', hStepVal, hVal⟩ := except_bind_ok hVal
        rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
        exact validateDagStepsWithCont_cleanPad hRestV hVal hRun1 (validateDagStep_cleanPad hSt1 hStepVal hLive) hFin
termination_by nds => nds.length

private theorem validatePackedOutputs_cleanPad {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot : Nat} {allOuts : Array DagAneOutput} :
    ∀ {oi tid : Nat} {remOuts : List DagAneOutput} {tasks : List DecodedTask}
      {loc : LiveLocMap} {packedSlots : List (MemRegion × TensorDims)} {st stEnd : ProgState},
      remOuts = allOuts.toList.drop oi →
      validatePackedOutputs info out0 allOuts oi remOuts tid tasks loc packedSlots = .ok () →
      runTasksFrom hwx info tot tid tasks st = .ok stEnd →
      LiveCleanPad out0 loc st →
      (∀ p ∈ packedSlots, RegionValid p.1 p.2 ∧ CleanRowPadding out0 p.1 p.2 st) →
      (∀ j (_hj : j < oi) (hLt : j < allOuts.size),
        (outputSurfRegionAt out0 (allOuts[j]'hLt).dims (packedOutOffset allOuts j), (allOuts[j]'hLt).dims) ∈ packedSlots) →
      AllSlotsCleanPad out0 allOuts stEnd
  | oi, tid, [], tasks, loc, packedSlots, st, stEnd, hDrop, hVal, hRun, hLive, hPackCl, hPackMem => by
    unfold validatePackedOutputs at hVal
    have hEmpty : tasks.isEmpty = true := by unfold guardOk at hVal; cases ht : tasks.isEmpty <;> simp [ht] at hVal; rfl
    cases tasks with
    | cons _ _ => simp at hEmpty
    | nil =>
      cases hRun
      have hOiGe : allOuts.size ≤ oi := by
        have hlen := congrArg List.length hDrop
        simp only [List.length_nil, List.length_drop, Array.length_toList] at hlen; omega
      refine ⟨hLive.1, fun j hj => ?_⟩
      exact (hPackCl _ (hPackMem j (by omega) hj)).2
  | oi, tid, outSpec :: restOuts, tasks, loc, packedSlots, st, stEnd, hDrop, hVal, hRun, hLive, hPackCl, hPackMem => by
    have hOiLt : oi < allOuts.size := by
      have hlen := congrArg List.length hDrop
      simp only [List.length_cons, List.length_drop, Array.length_toList] at hlen; omega
    have hSpecEq : outSpec = allOuts[oi]'hOiLt := by
      have h0 := congrArg (·[0]?) hDrop
      simp only [List.getElem?_cons_zero, List.getElem?_drop, Nat.add_zero, Array.getElem?_toList,
        Array.getElem?_eq_getElem hOiLt, Option.some.injEq] at h0
      exact h0
    have hRestDrop : restOuts = allOuts.toList.drop (oi + 1) := by
      have htl := congrArg List.tail hDrop
      simpa [List.tail_drop] using htl
    unfold validatePackedOutputs at hVal
    (try dsimp only [] at hVal); have ⟨pCur, hLook, hVal⟩ := ex_reqSome_ok hVal; rcases pCur with ⟨curReg, curDims, curNorm⟩
    (try dsimp only [] at hVal); have ⟨hdEq, hVal⟩ := ex_guard_ok hVal
    have hDEq : curDims = outSpec.dims := of_decide_eq_true hdEq
    let expReg := outputSurfRegionAt out0 outSpec.dims (packedOutOffset allOuts oi)
    rcases hLive.2 outSpec.id curReg curDims curNorm (lookupLoc_mem hLook) with ⟨hCurRv, hCurCl⟩
    rw [hDEq] at hCurRv hCurCl
    have hExpRv : RegionValid expReg outSpec.dims :=
      regionValid_canonChw (.outputSurf out0.sect.addr out0.span.toNat) (packedOutOffset allOuts oi)
        outSpec.dims (packedOutOffset_dvd64 allOuts oi) hCurRv.1 hCurRv.2.1 hCurRv.2.2.1
    by_cases hEqv : memRegionEquiv outSpec.dims curReg expReg = true
    · simp only [expReg, hEqv, ↓reduceIte] at hVal
      (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal
      have hExpCl : CleanRowPadding out0 expReg outSpec.dims st :=
        cleanRowPadding_of_memRegionEquiv hEqv hCurCl
      have hLive' : LiveCleanPad out0 (if restOuts.any (·.id == outSpec.id) then loc else loc.filter fun e => e.1 != outSpec.id) st := by
        split
        · exact hLive
        · exact ⟨hLive.1, fun v r d n hm => hLive.2 v r d n (List.mem_filter.mp hm).1⟩
      exact validatePackedOutputs_cleanPad hRestDrop hVal hRun hLive'
        (fun p hp => by rcases List.mem_cons.mp hp with rfl | h'; exact ⟨hExpRv, hExpCl⟩; exact hPackCl p h')
        (fun j hj hLt => by
          by_cases hje : j = oi
          · subst hje; rw [← hSpecEq]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hPackMem j (by omega) hLt))
    · simp only [expReg, hEqv, Bool.false_eq_true, ↓reduceIte] at hVal
      (try dsimp only [] at hVal); have ⟨_hN, hVal⟩ := ex_guard_ok hVal
      cases tasks with
      | nil => cases hVal
      | cons task restTasks =>
        dsimp only at hVal
        (try dsimp only [] at hVal); have ⟨pDst, hCopy, hVal⟩ := except_bind_ok hVal; rcases pDst with ⟨dst, stages⟩
        (try dsimp only [] at hVal); have ⟨hDstEq, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_u1, hDisj, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal
        rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
        have hStep := stepTask_validateDagViewCopy hSt1 hCopy
        have hExpCl1 := cleanRowPadding_of_memRegionEquiv hDstEq (cleanRowPadding_of_outWriteStep_self hStep hLive.1)
        have hLive1 : LiveCleanPad out0 (if restOuts.any (·.id == outSpec.id) then loc else loc.filter fun e => e.1 != outSpec.id) st1 := by
          refine ⟨outSingle_of_outWriteStep hStep hLive.1, fun v r d n hm => ?_⟩
          have hInLoc : (v, r, d, n) ∈ loc := by
            split at hm
            · exact hm
            · exact (List.mem_filter.mp hm).1
          rcases hLive.2 v r d n hInLoc with ⟨hRv, hCl⟩
          exact ⟨hRv, cleanRowPadding_of_outWriteStep_disjoint hStep hLive.1 hRv hCl
            (checkDisjointAll_elim hDisj v r d n (List.mem_append_right _ hInLoc))⟩
        have hPackCl1 : ∀ p ∈ (expReg, outSpec.dims) :: packedSlots, RegionValid p.1 p.2 ∧ CleanRowPadding out0 p.1 p.2 st1 := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hIn
          · exact ⟨hExpRv, hExpCl1⟩
          · rcases hPackCl p hIn with ⟨hRv, hCl⟩
            have hInP : (0, p.1, p.2, true) ∈ packedSlots.map (fun (r, pd) => (0, r, pd, true)) :=
              List.mem_map.mpr ⟨p, hIn, rfl⟩
            exact ⟨hRv, cleanRowPadding_of_outWriteStep_disjoint hStep hLive.1 hRv hCl
              (checkDisjointAll_elim hDisj 0 p.1 p.2 true (List.mem_append_left _ hInP))⟩
        exact validatePackedOutputs_cleanPad hRestDrop hVal hRun1 hLive1 hPackCl1
          (fun j hj hLt => by
            by_cases hje : j = oi
            · subst hje; rw [← hSpecEq]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hPackMem j (by omega) hLt))

theorem runProgram_extract {hwx : ByteArray} {info : HwxInfo}
    {inputs : Array (Surface UInt16)} {yHwx : Surface UInt16}
    (hRun : Machine.runProgram hwx info inputs = .ok #[yHwx]) :
    ∃ text tasks stFinal,
      Vane.Binary.readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat = .ok text ∧
      decodeTaskStream info.target text = .ok tasks ∧
      runTasksFrom hwx info tasks.size 0 tasks.toList
        { inputs := (info.surfaces.filter (·.direction == .input)).zip inputs
          outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
          l2 := #[], scratch := #[] } = .ok stFinal ∧
      stFinal.outputs.map Prod.snd = #[yHwx] := by
  unfold Machine.runProgram at hRun
  (try dsimp only [] at hRun); have ⟨text, hText, hRun⟩ := except_bind_ok hRun; (try dsimp only [] at hRun); have ⟨tasks, hTasks, hRun⟩ := except_bind_ok hRun
  by_cases h0 : tasks.size < 1
  · simp only [h0, ↓reduceIte, bind, Except.bind] at hRun; cases hRun
  · simp only [h0, ↓reduceIte] at hRun
    have ⟨_, hRun⟩ := except_ite_err_ok hRun
    have ⟨_, hRun⟩ := except_ite_err_ok hRun
    have ⟨_, hRun⟩ := except_ite_err_ok hRun
    have ⟨_, hRun⟩ := except_ite_err_ok hRun
    (try dsimp only [] at hRun); have ⟨stFinal, hRunTasks, hRun⟩ := except_bind_ok hRun
    have hMap : stFinal.outputs.map Prod.snd = #[yHwx] := by
      simpa [pure, Except.pure] using hRun
    exact ⟨text, tasks, stFinal, hText, hTasks, hRunTasks, hMap⟩

theorem validateMultiDagHwx_cleanPad {prog : AneProgram} {desc : MultiDagAneDesc}
    {hwx : ByteArray} {info : HwxInfo} {inputs : Array (Surface UInt16)} {yHwx : Surface UInt16}
    (hExt : extractMultiDagAne? prog = some desc)
    (hVal : validateMultiDagHwx prog hwx info true = .ok ())
    (hRun : Machine.runProgram hwx info inputs = .ok #[yHwx]) :
    let outs := info.surfaces.filter (·.direction == .output)
    ∃ out0, outs = #[out0] ∧
      AllSlotsCleanPad out0 desc.outputs { inputs := #[], outputs := #[(out0, yHwx)], l2 := #[], scratch := #[] } := by
  have hDescV := extractMultiDagAne_valid hExt
  rcases hDescV with ⟨_, _, _, _, _, hInPos, envFinal, hNdsV, _⟩
  unfold validateMultiDagHwx at hVal
  rw [hExt] at hVal; dsimp only at hVal
  rcases runProgram_extract hRun with ⟨text, tasks, stFinal, hText, hTasks, hRunTasks, hOutMap⟩
  (try dsimp only [] at hVal); have ⟨text', hText', hVal⟩ := except_bind_ok hVal; rw [hText] at hText'; cases hText'
  (try dsimp only [] at hVal); have ⟨tasks', hTasks', hVal⟩ := except_bind_ok hVal; rw [hTasks] at hTasks'; cases hTasks'
  (try dsimp only [] at hVal); have ⟨_hTsz, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hInSz, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hOutSz, hVal⟩ := ex_guard_ok hVal
  (try dsimp only [] at hVal); have ⟨_hInNd, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hOutNd, hVal⟩ := ex_guard_ok hVal
  (try dsimp only [] at hVal); have ⟨out0, hOut0, hVal⟩ := ex_reqSome_ok hVal
  have hOutsArr : info.surfaces.filter (·.direction == .output) = #[out0] := by
    have hSz1 : (info.surfaces.filter (·.direction == .output)).size = 1 := beq_iff_eq.mp hOutSz
    have h0 : (info.surfaces.filter (·.direction == .output))[0]'(by omega) = out0 := by
      rw [Array.getElem?_eq_getElem (by omega)] at hOut0; cases hOut0; rfl
    apply Array.ext
    · simp [hSz1]
    · intro i hi1 hi2
      have hi0 : i = 0 := by simp at hi2; omega
      subst hi0; simpa using h0
  have hSt0Out : (info.surfaces.filter (·.direction == .output)).map
      (fun s => (s, Array.replicate (s.span.toNat / 2) (none : Option UInt16))) =
      #[(out0, Array.replicate (out0.span.toNat / 2) none)] := by
    rw [hOutsArr]; simp
  have hVal' : (do
      let plan := packRuntimeInputPlan desc.inputs.toList desc.nodes.toList
      let loc0 ← initDagLoc desc.needsInputNeNorm (info.surfaces.filter (fun (s : ValidatedSurface) => s.direction == SurfaceDirection.input)).toList desc.inputs.toList desc.nodes.toList
      let (startTid, remTasks0, loc1) ← validateUnpackInputs info out0 plan.unpackedInputIds 0 tasks.toList loc0
      let lastUse := lastUseOfMulti desc.nodes.toList desc.outputs desc.nodes.size
      validateDagStepsWithCont hwx info out0 tasks.size lastUse
        (fun tid remTasks locF => validatePackedOutputs info out0 desc.outputs 0 desc.outputs.toList tid remTasks locF [])
        0 startTid desc.nodes.toList remTasks0 loc1) = .ok () := by
    split at hVal
    · (try dsimp only [] at hVal); have ⟨_hSp, hVal⟩ := ex_guard_ok hVal; exact hVal
    · (try dsimp only [] at hVal); have ⟨_hSp, hVal⟩ := ex_guard_ok hVal; exact hVal
  (try dsimp only [] at hVal'); have ⟨loc0, hLoc0, hVal'⟩ := except_bind_ok hVal'
  (try dsimp only [] at hVal'); have ⟨uRes, hUnpack, hVal'⟩ := except_bind_ok hVal'; rcases uRes with ⟨startTid, remTasks0, loc1⟩
  let st0 : ProgState := {
    inputs := (info.surfaces.filter (·.direction == .input)).zip inputs
    outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
    l2 := #[], scratch := #[]
  }
  have hLive0 : LiveCleanPad out0 loc0 st0 := initDagLoc_liveCleanPad ⟨_, hSt0Out⟩ hInPos hLoc0
  rcases validateUnpackInputs_cleanPad hUnpack hRunTasks hLive0 with ⟨st1, hRun1, hLive1⟩
  have hAllFinal : AllSlotsCleanPad out0 desc.outputs stFinal :=
    validateDagStepsWithCont_cleanPad hNdsV hVal' hRun1 hLive1
      (fun tid' rem' loc' st' hFin hRun' hLive' =>
        validatePackedOutputs_cleanPad (by simp) hFin hRun' hLive'
          (fun _ h => by cases h) (fun _ hj => by omega))
  rcases hAllFinal.1 with ⟨yEnd, hyEnd⟩
  have hyEq : yEnd = yHwx := by
    have hMap : (stFinal.outputs.map Prod.snd) = #[yEnd] := by rw [hyEnd]; simp
    have hEq := hMap.symm.trans (by assumption : stFinal.outputs.map Prod.snd = #[yHwx])
    have h0 := congrArg (·[0]?) hEq
    simpa using h0
  subst hyEq
  exact ⟨out0, hOutsArr, ⟨⟨yEnd, rfl⟩, fun oi hoi sp ht hlay y' hy' => by
    have hY := singleton_out_snd_eq hy'; subst hY
    exact hAllFinal.2 oi hoi sp ht hlay yEnd hyEnd⟩⟩

end Vane.Proofs.Elf.OutputPadding
