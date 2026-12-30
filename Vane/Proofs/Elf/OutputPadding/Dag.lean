module

public import Vane.Backend.ValidateDag
import all Vane.Backend.ValidateDag
import Vane.Proofs.Elf.OutputPadding.Ops
import Vane.Proofs.Elf.OutputPadding.Tasks
import Vane.Proofs.ProofHelpers
import Vane.Proofs.BackendDag.Core.NeNorm
import Vane.Proofs.MachinePortHelpers.NeMatmul

public section

/-!
# HWX Output Row-Padding Cleanliness — `forbidOutputSurf` & DAG Helpers (`Vane.Proofs.Elf.OutputPaddingDag`)

Proves `validateDagStepsWithCont_forbidOutputSurf` (when `forbidOutputSurf = true`, executing the
validated tasks leaves `st.outputs` completely unchanged, used by W-strip) along with shared
`Vane.Backend.ValidateDag` step-splitting and helper lemmas used by `OutputPaddingMultiDagHelpers`
and `OutputPaddingMultiDag`.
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
open Vane.Proofs.MachinePortHelpers
open Vane.Proofs.ProofHelpers


theorem memTarget_eq_of_beq {a b : MemTarget} (h : (a == b) = true) : a = b := by
  cases a <;> cases b
  all_goals first
    | (change false = true at h; cases h)
    | rfl
    | (change (_ == _ && _ == _) = true at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, rfl⟩; rfl)
    | (change ((_ : Nat) == (_ : Nat)) = true at h; rw [beq_iff_eq.mp h])

theorem noOut_of_guard {t : MemTarget}
    (h : (match t with | .outputSurf _ _ => false | _ => true) = true) :
    ∀ addr sp, t ≠ .outputSurf addr sp := by
  intro addr sp ht; rw [ht] at h; cases h

theorem lookupLoc_mem {loc : LiveLocMap} {v : ValueId} {reg : MemRegion} {d : TensorDims} {n : Bool}
    (h : lookupLoc loc v = some (reg, d, n)) : (v, reg, d, n) ∈ loc := by
  induction loc with
  | nil => simp [lookupLoc] at h
  | cons hd tl ih =>
    rcases hd with ⟨v0, r0, d0, n0⟩
    unfold lookupLoc at h
    by_cases heq : v0 = v
    · subst heq; simp at h; rcases h with ⟨rfl, rfl, rfl⟩; exact List.mem_cons_self
    · have hne : (v0 == v) = false := beq_false_of_ne heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem requireSome_ok {α : Type} {o : Option α} {msg : String} {a : α}
    (h : requireSome o msg = .ok a) : o = some a := by
  unfold requireSome at h
  cases o with
  | none => cases h
  | some x => cases h; rfl

theorem ex_reqSome_ok {α β : Type} {o : Option α} {msg : String} {k : α → Except String β} {r : β}
    (h : (requireSome o msg >>= k) = .ok r) : ∃ a, o = some a ∧ k a = .ok r := by
  rcases except_bind_ok h with ⟨a, ha, hk⟩
  exact ⟨a, requireSome_ok ha, hk⟩


theorem ex_stepTask_split {hwx : ByteArray} {info : HwxInfo} {tot tid : Nat}
    {task : DecodedTask} {rest : List DecodedTask} {st stEnd : ProgState}
    (hRun : runTasksFrom hwx info tot tid (task :: rest) st = .ok stEnd) :
    ∃ st1, stepTask hwx info tot tid task st = .ok st1 ∧
      runTasksFrom hwx info tot (tid + 1) rest st1 = .ok stEnd := by
  unfold runTasksFrom at hRun
  exact except_bind_ok hRun

-- ============================================================================
-- 1. `forbidOutputSurf = true` Output-Surface Preservation
-- ============================================================================

private theorem validateDagStep_forbidOut {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {tot nodeIdx tid : Nat} {lastUse : ValueId → Nat} {nd : DagAneNode} {task : DecodedTask}
    {loc loc' : LiveLocMap} {st st' : ProgState}
    (hStep : stepTask hwx info tot tid task st = .ok st')
    (hVal : validateDagStep hwx info out0 tot lastUse nodeIdx tid nd task loc true = .ok loc') :
    st'.outputs = st.outputs := by
  unfold validateDagStep at hVal
  (try dsimp only [] at hVal); have ⟨_hNd, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨p, hp, hVal⟩ := except_bind_ok hVal; rcases p with ⟨dst, stages⟩
  simp only [↓reduceIte] at hVal
  (try dsimp only [] at hVal); have ⟨hNoOut, hVal⟩ := ex_guard_ok hVal
  exact (stepTask_validateDagNodeTask hStep hp).2.1 (fun sp => noOut_of_guard hNoOut out0.sect.addr sp)

private theorem validateDagMatCConcatRest_forbidOut {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot : Nat} {loc : LiveLocMap} {outDims : TensorDims}
    {dstTgt : MemTarget} {dstBase : Nat}
    (hNoOut : ∀ sp, dstTgt ≠ .outputSurf out0.sect.addr sp) :
    ∀ {tid cOff tid' : Nat} {vs : List ValueId} {ds : List TensorDims}
      {tasks rem : List DecodedTask} {st stEnd : ProgState},
      validateDagMatCConcatRest info out0 loc outDims dstTgt dstBase tid cOff vs ds tasks = .ok (tid', rem) →
      runTasksFrom hwx info tot tid tasks st = .ok stEnd →
      ∃ st', runTasksFrom hwx info tot tid' rem st' = .ok stEnd ∧ st'.outputs = st.outputs
  | tid, cOff, tid', [], [], tasks, rem, st, stEnd, hVal, hRun => by
    simp only [validateDagMatCConcatRest, Except.ok.injEq, Prod.mk.injEq] at hVal
    rcases hVal with ⟨rfl, rfl⟩; exact ⟨st, hRun, rfl⟩
  | tid, cOff, tid', v :: vs, d :: ds, task :: tasks, rem, st, stEnd, hVal, hRun => by
    unfold validateDagMatCConcatRest at hVal
    (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hD, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hN, hVal⟩ := ex_guard_ok hVal
    (try dsimp only [] at hVal); have ⟨p, hp, hVal⟩ := except_bind_ok hVal; rcases p with ⟨dst, stages⟩
    (try dsimp only [] at hVal); have ⟨hEq, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal
    rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
    have hOut := stepTask_validateDagViewCopy hSt1 hp
    have hTgt := (memRegionEquiv_elim hEq).1
    have hOutEq : st1.outputs = st.outputs := hOut.2.1 (fun sp => hTgt ▸ hNoOut sp)
    rcases validateDagMatCConcatRest_forbidOut hNoOut hVal hRun1 with ⟨st', hRun', hEq'⟩
    exact ⟨st', hRun', hEq'.trans hOutEq⟩
  | _, _, _, _ :: _, [], _, _, _, _, hVal, _ => by cases hVal
  | _, _, _, [], _ :: _, _, _, _, _, hVal, _ => by cases hVal
  | _, _, _, _ :: _, _ :: _, [], _, _, _, hVal, _ => by cases hVal

private theorem validateDagMatHwConcatRest_forbidOut {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot : Nat} {loc : LiveLocMap} {outDims : TensorDims}
    {axis : Nat} {dstTgt : MemTarget} {dstBase : Nat}
    (hNoOut : ∀ sp, dstTgt ≠ .outputSurf out0.sect.addr sp) :
    ∀ {tid axOff tid' : Nat} {vs : List ValueId} {ds : List TensorDims}
      {tasks rem : List DecodedTask} {st stEnd : ProgState},
      validateDagMatHwConcatRest info out0 loc outDims axis dstTgt dstBase tid axOff vs ds tasks = .ok (tid', rem) →
      runTasksFrom hwx info tot tid tasks st = .ok stEnd →
      ∃ st', runTasksFrom hwx info tot tid' rem st' = .ok stEnd ∧ st'.outputs = st.outputs
  | tid, axOff, tid', [], [], tasks, rem, st, stEnd, hVal, hRun => by
    simp only [validateDagMatHwConcatRest, Except.ok.injEq, Prod.mk.injEq] at hVal
    rcases hVal with ⟨rfl, rfl⟩; exact ⟨st, hRun, rfl⟩
  | tid, axOff, tid', v :: vs, d :: ds, task :: tasks, rem, st, stEnd, hVal, hRun => by
    unfold validateDagMatHwConcatRest at hVal
    (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hD, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hN, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hNd, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hCls, hVal⟩ := ex_guard_ok hVal
    (try dsimp only [] at hVal); have ⟨p, hp, hVal⟩ := except_bind_ok hVal; rcases p with ⟨dst, stages⟩
    (try dsimp only [] at hVal); have ⟨hEq, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal
    rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
    unfold stepTask at hSt1; (try dsimp only [] at hSt1); have ⟨_, hSt1⟩ := except_ite_throw_ok hSt1; rw [taskKind_eq_of_beq hCls] at hSt1
    have hOut := stepNeViewCopy_outWriteStep hSt1 hp
    have hTgt := (memRegionEquiv_elim hEq).1
    have hOutEq : st1.outputs = st.outputs := hOut.2.1 (fun sp => hTgt ▸ hNoOut sp)
    rcases validateDagMatHwConcatRest_forbidOut hNoOut hVal hRun1 with ⟨st', hRun', hEq'⟩
    exact ⟨st', hRun', hEq'.trans hOutEq⟩
  | _, _, _, _ :: _, [], _, _, _, _, hVal, _ => by cases hVal
  | _, _, _, [], _ :: _, _, _, _, _, hVal, _ => by cases hVal
  | _, _, _, _ :: _, _ :: _, [], _, _, _, hVal, _ => by cases hVal

private theorem collectSokConvSlices_forbidOut {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot : Nat} {inDims outDims : TensorDims}
    {kh kw sy sx pt pl : Nat} {weights : Array UInt16} {bias? : Option (Array UInt16)}
    {act : ConvActDesc} {srcReg : MemRegion} {baseLoc : LiveLocMap} :
    ∀ {tasks : List DecodedTask} {cOff tid tid' : Nat}
      {acc slices : List (MemRegion × TensorDims × Nat)} {sliceLoc : LiveLocMap}
      {rem : List DecodedTask} {st stEnd : ProgState},
      collectSokConvSlices hwx info out0 tot inDims outDims kh kw sy sx pt pl weights bias? act
        srcReg baseLoc cOff tid tasks acc sliceLoc true = .ok (slices, tid', rem) →
      runTasksFrom hwx info tot tid tasks st = .ok stEnd →
      ∃ st', runTasksFrom hwx info tot tid' rem st' = .ok stEnd ∧ st'.outputs = st.outputs
  | tasks, cOff, tid, tid', acc, slices, sliceLoc, rem, st, stEnd, hVal, hRun => by
    unfold collectSokConvSlices at hVal
    by_cases hge : cOff ≥ outDims.c
    · simp only [hge, ↓reduceIte] at hVal
      split at hVal
      · cases hVal; exact ⟨st, hRun, rfl⟩
      · cases hVal
    · simp only [hge, ↓reduceIte] at hVal
      cases tasks with
      | nil => cases hVal
      | cons task rest =>
        dsimp only at hVal
        (try dsimp only [] at hVal); have ⟨_hNd, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hCls, hVal⟩ := ex_guard_ok hVal
        (try dsimp only [] at hVal); have ⟨dims, _hDims, hVal⟩ := except_bind_ok hVal; rcases dims with ⟨_, _, _, dc, _, _⟩
        (try dsimp only [] at hVal); have ⟨_hDc, hVal⟩ := ex_guard_ok hVal
        (try dsimp only [] at hVal); have ⟨p, hp, hVal⟩ := except_bind_ok hVal; rcases p with ⟨dst, stages⟩
        (try dsimp only [] at hVal); have ⟨hNoOut, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal
        rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
        unfold stepTask at hSt1; (try dsimp only [] at hSt1); have ⟨_, hSt1⟩ := except_ite_throw_ok hSt1; rw [taskKind_eq_of_beq hCls] at hSt1
        have hOutEq : st1.outputs = st.outputs :=
          (stepNeConv_outWriteStep hSt1 hp).2.1 (fun sp => noOut_of_guard hNoOut out0.sect.addr sp)
        rcases collectSokConvSlices_forbidOut hVal hRun1 with ⟨st', hRun', hEq'⟩
        exact ⟨st', hRun', hEq'.trans hOutEq⟩
termination_by tasks => tasks.length

private theorem collectSokQuantConvSlices_forbidOut {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot : Nat} {inDims outDims : TensorDims}
    {kh kw pt pl : Nat} {qWeights : QuantConvWeights} {bias? : Option (Array UInt16)}
    {forcedBShift? : Option Nat} {act : ConvActDesc} {srcReg : MemRegion} {baseLoc : LiveLocMap} :
    ∀ {tasks : List DecodedTask} {cOff tid tid' : Nat}
      {acc slices : List (MemRegion × TensorDims × Nat)} {sliceLoc : LiveLocMap}
      {rem : List DecodedTask} {st stEnd : ProgState},
      collectSokQuantConvSlices hwx info out0 tot inDims outDims kh kw pt pl qWeights bias? forcedBShift? act
        srcReg baseLoc cOff tid tasks acc sliceLoc true = .ok (slices, tid', rem) →
      runTasksFrom hwx info tot tid tasks st = .ok stEnd →
      ∃ st', runTasksFrom hwx info tot tid' rem st' = .ok stEnd ∧ st'.outputs = st.outputs
  | tasks, cOff, tid, tid', acc, slices, sliceLoc, rem, st, stEnd, hVal, hRun => by
    unfold collectSokQuantConvSlices at hVal
    by_cases hge : cOff ≥ outDims.c
    · simp only [hge, ↓reduceIte] at hVal
      split at hVal
      · cases hVal; exact ⟨st, hRun, rfl⟩
      · cases hVal
    · simp only [hge, ↓reduceIte] at hVal
      cases tasks with
      | nil => cases hVal
      | cons task rest =>
        dsimp only at hVal
        (try dsimp only [] at hVal); have ⟨_hNd, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hCls, hVal⟩ := ex_guard_ok hVal
        (try dsimp only [] at hVal); have ⟨dims, _hDims, hVal⟩ := except_bind_ok hVal; rcases dims with ⟨_, _, _, dc, _, _⟩
        (try dsimp only [] at hVal); have ⟨_hDc, hVal⟩ := ex_guard_ok hVal
        (try dsimp only [] at hVal); have ⟨p, hp, hVal⟩ := except_bind_ok hVal; rcases p with ⟨dst, stages⟩
        (try dsimp only [] at hVal); have ⟨hNoOut, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal
        rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
        unfold stepTask at hSt1; (try dsimp only [] at hSt1); have ⟨_, hSt1⟩ := except_ite_throw_ok hSt1; rw [taskKind_eq_of_beq hCls] at hSt1
        have hOutEq : st1.outputs = st.outputs :=
          (stepNeConvQuant_outWriteStep hSt1 hp).2.1 (fun sp => noOut_of_guard hNoOut out0.sect.addr sp)
        rcases collectSokQuantConvSlices_forbidOut hVal hRun1 with ⟨st', hRun', hEq'⟩
        exact ⟨st', hRun', hEq'.trans hOutEq⟩
termination_by tasks => tasks.length

private theorem validateSokMatCopiesRest_forbidOut {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot : Nat} {baseLoc : LiveLocMap} {outDims : TensorDims}
    {parentTgt : MemTarget} {parentBase : Nat} :
    ∀ {tid tid' : Nat} {slices : List (MemRegion × TensorDims × Nat)}
      {tasks rem : List DecodedTask} {st stEnd : ProgState},
      validateSokMatCopiesRest info out0 baseLoc outDims parentTgt parentBase tid slices tasks true = .ok (tid', rem) →
      runTasksFrom hwx info tot tid tasks st = .ok stEnd →
      ∃ st', runTasksFrom hwx info tot tid' rem st' = .ok stEnd ∧ st'.outputs = st.outputs
  | tid, tid', [], tasks, rem, st, stEnd, hVal, hRun => by
    simp only [validateSokMatCopiesRest, Except.ok.injEq, Prod.mk.injEq] at hVal
    rcases hVal with ⟨rfl, rfl⟩; exact ⟨st, hRun, rfl⟩
  | tid, tid', (srcReg, d, c0) :: restSlices, task :: restTasks, rem, st, stEnd, hVal, hRun => by
    unfold validateSokMatCopiesRest at hVal
    (try dsimp only [] at hVal); have ⟨p, hp, hVal⟩ := except_bind_ok hVal; rcases p with ⟨dst, stages⟩
    simp only [↓reduceIte] at hVal
    (try dsimp only [] at hVal); have ⟨hNoOut, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hEq, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal
    rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
    have hOutEq : st1.outputs = st.outputs :=
      (stepTask_validateDagViewCopy hSt1 hp).2.1 (fun sp => noOut_of_guard hNoOut out0.sect.addr sp)
    rcases validateSokMatCopiesRest_forbidOut hVal hRun1 with ⟨st', hRun', hEq'⟩
    exact ⟨st', hRun', hEq'.trans hOutEq⟩
  | _, _, _ :: _, [], _, _, _, hVal, _ => by cases hVal

theorem validateDagNeMatmulRaw_base64 {info : HwxInfo} {out0 : ValidatedSurface}
    {tot tid heads mi k n m0 totalM : Nat} {ws : Array DecodedWrite} {scaleBits : UInt16}
    {aReg bReg : MemRegion} {dst : NeMatmulDstPort} {stages : List L2Range}
    (hVal : validateDagNeMatmulRaw info out0 tot tid ws heads mi k n m0 totalM scaleBits aReg bReg = .ok (dst, stages)) :
    dst.base % 64 = 0 := by
  unfold validateDagNeMatmulRaw at hVal
  (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hD, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hSc, hVal⟩ := ex_guard_ok hVal
  (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨src, _hSrc, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨dstV, hDst, hVal⟩ := except_bind_ok hVal
  (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal
  cases hL2 : src.isL2 <;> simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hVal
  · (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; cases hVal
    exact (decodeNeMatmulDstPort_props hDst).1.1
  · (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; cases hVal
    exact (decodeNeMatmulDstPort_props hDst).1.1

private theorem validateMatmulSlicesRest_forbidOut {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot heads k n totalM : Nat} {scaleBits : UInt16}
    {aReg bReg : MemRegion} {loc : LiveLocMap} {parentTgt : MemTarget} {parentBase : Nat}
    (hBase64 : parentBase % 64 = 0)
    (hNoOut : ∀ sp, parentTgt ≠ .outputSurf out0.sect.addr sp) :
    ∀ {tid tid' : Nat} {slices : List (ValueId × Nat × Nat)}
      {tasks rem : List DecodedTask} {st stEnd : ProgState},
      (∀ s ∈ slices, s.2.1 + s.2.2 ≤ totalM) →
      validateMatmulSlicesRest info out0 tot heads k n totalM scaleBits aReg bReg loc parentTgt
        parentBase (alignUp (2 * n) 64) tid slices tasks = .ok (tid', rem) →
      runTasksFrom hwx info tot tid tasks st = .ok stEnd →
      ∃ st', runTasksFrom hwx info tot tid' rem st' = .ok stEnd ∧ st'.outputs = st.outputs
  | tid, tid', [], tasks, rem, st, stEnd, _, hVal, hRun => by
    simp only [validateMatmulSlicesRest, Except.ok.injEq, Prod.mk.injEq] at hVal
    rcases hVal with ⟨rfl, rfl⟩; exact ⟨st, hRun, rfl⟩
  | tid, tid', (sid, m0, mi) :: restSlices, task :: restTasks, rem, st, stEnd, hBnd, hVal, hRun => by
    unfold validateMatmulSlicesRest at hVal
    (try dsimp only [] at hVal); have ⟨_hNd, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hCls, hVal⟩ := ex_guard_ok hVal
    (try dsimp only [] at hVal); have ⟨p, hp, hVal⟩ := except_bind_ok hVal; rcases p with ⟨dst, stages⟩
    (try dsimp only [] at hVal); have ⟨hG, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hG
    rcases hG with ⟨⟨⟨⟨hDma, hTgt⟩, hBase⟩, hmSt⟩, hnSt⟩
    rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
    unfold stepTask at hSt1; (try dsimp only [] at hSt1); have ⟨_, hSt1⟩ := except_ite_throw_ok hSt1; rw [taskKind_eq_of_beq hCls] at hSt1
    have hSl := stepNeMatmul_slice_clean hSt1 hp (hBnd (sid, m0, mi) List.mem_cons_self)
      hDma (memTarget_eq_of_beq hTgt) hBase hBase64 hmSt hnSt
    have hOutEq : st1.outputs = st.outputs := hSl.2.2.2.1 hNoOut
    rcases validateMatmulSlicesRest_forbidOut hBase64 hNoOut (fun s hs => hBnd s (List.mem_cons_of_mem _ hs))
      hVal hRun1 with ⟨st', hRun', hEq'⟩
    exact ⟨st', hRun', hEq'.trans hOutEq⟩
  | _, _, _ :: _, [], _, _, _, _, hVal, _ => by cases hVal

theorem splitMatmulSliceGroup_props {aId bId : ValueId} {heads k n totalM : Nat} {scaleBits : UInt16} :
    ∀ {expM0 : Nat} {acc : List (ValueId × Nat × Nat)} {nds remNds : List DagAneNode}
      {slices : List (ValueId × Nat × Nat)} {joinOutId : ValueId},
      (∀ s ∈ acc, s.2.1 + s.2.2 ≤ totalM) →
      (∀ x, x < expM0 → ∃ s ∈ acc, s.2.1 ≤ x ∧ x < s.2.1 + s.2.2) →
      splitMatmulSliceGroup aId bId heads k n totalM scaleBits expM0 acc nds = some (slices, joinOutId, remNds) →
      (∀ s ∈ slices, s.2.1 + s.2.2 ≤ totalM) ∧
      (∀ m, m < totalM → ∃ s ∈ slices, s.2.1 ≤ m ∧ m < s.2.1 + s.2.2) ∧
      (∀ env envEnd, DagNodesValid env nds envEnd → ∃ env', DagNodesValid env' remNds envEnd) := by
  intro expM0 acc nds remNds slices joinOutId hAccBnd hAccCov hSplit
  induction nds generalizing expM0 acc with
  | nil => simp [splitMatmulSliceGroup] at hSplit
  | cons nd rest ih =>
    cases nd with
    | neMatmul aId' bId' sOutId heads' mi k' n' m0' totalM' sc' =>
      unfold splitMatmulSliceGroup at hSplit
      split at hSplit
      · rename_i hCond
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
        have hm0Eq : m0' = expM0 := hCond.1.1.1.2
        have hLe : expM0 + mi ≤ totalM := hCond.2
        rw [hm0Eq] at hSplit
        rcases ih
          (fun s hs => by rcases List.mem_cons.mp hs with rfl | h'; exact hLe; exact hAccBnd s h')
          (fun x hx => by
            by_cases hlt : x < expM0
            · rcases hAccCov x hlt with ⟨s, hs, h1, h2⟩
              exact ⟨s, List.mem_cons_of_mem _ hs, h1, h2⟩
            · exact ⟨(sOutId, expM0, mi), List.mem_cons_self, by dsimp only; omega, by dsimp only; omega⟩)
          hSplit with ⟨hB, hC, hV⟩
        exact ⟨hB, hC, fun env envEnd hNV => hV _ envEnd hNV.2⟩
      · cases hSplit
    | matmulJoin jInIds jOutId jHeads jTotalM jN jSliceMs =>
      unfold splitMatmulSliceGroup at hSplit
      dsimp only at hSplit
      split at hSplit
      · rename_i hCond
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
        rcases hCond with ⟨⟨⟨⟨⟨⟨hEnd, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
        cases hSplit
        exact ⟨fun s hs => hAccBnd s (List.mem_reverse.mp hs),
          fun m hm => by
            rcases hAccCov m (hEnd.symm ▸ hm) with ⟨s, hs, h1, h2⟩
            exact ⟨s, List.mem_reverse.mpr hs, h1, h2⟩,
          fun env envEnd hNV => ⟨_, hNV.2⟩⟩
      · cases hSplit
    | _ => simp [splitMatmulSliceGroup] at hSplit

theorem validateDagStepsWithCont_forbidOutputSurf {α : Type} {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α} {r : α} {P : Prop} :
    ∀ {nds : List DagAneNode} {nodeIdx tid : Nat} {tasks : List DecodedTask} {loc : LiveLocMap}
      {st stEnd : ProgState},
      validateDagStepsWithCont hwx info out0 tot lastUse finish nodeIdx tid nds tasks loc true = .ok r →
      runTasksFrom hwx info tot tid tasks st = .ok stEnd →
      (∀ tid' rem' loc' st', finish tid' rem' loc' = .ok r →
        runTasksFrom hwx info tot tid' rem' st' = .ok stEnd → st'.outputs = st.outputs → P) →
      P
  | [], nodeIdx, tid, tasks, loc, st, stEnd, hVal, hRun, hFin => by
    unfold validateDagStepsWithCont at hVal
    exact hFin tid tasks loc st hVal hRun rfl
  | nd :: restNds, nodeIdx, tid, tasks, loc, st, stEnd, hVal, hRun, hFin => by
    unfold validateDagStepsWithCont at hVal
    cases nd with
    | cSlice inId outId inDims outDims cStart =>
      dsimp only at hVal
      split at hVal
      · rename_i r' hMat
        cases hVal
        (try dsimp only [] at hMat); have ⟨_, _, hMat⟩ := except_bind_ok hMat; (try dsimp only [] at hMat); have ⟨_hN, hMat⟩ := ex_guard_ok hMat
        cases tasks with
        | nil => cases hMat
        | cons task restTasks =>
          dsimp only at hMat
          (try dsimp only [] at hMat); have ⟨p, hp, hMat⟩ := except_bind_ok hMat; rcases p with ⟨dst, stages⟩
          simp only [↓reduceIte] at hMat
          (try dsimp only [] at hMat); have ⟨hNoOut, hMat⟩ := ex_guard_ok hMat; (try dsimp only [] at hMat); have ⟨_, _, hMat⟩ := except_bind_ok hMat; (try dsimp only [] at hMat); have ⟨_, _, hMat⟩ := except_bind_ok hMat
          rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
          have hEq1 : st1.outputs = st.outputs :=
            (stepTask_validateDagViewCopy hSt1 hp).2.1 (fun sp => noOut_of_guard hNoOut out0.sect.addr sp)
          exact validateDagStepsWithCont_forbidOutputSurf hMat hRun1
            (fun tid' rem' loc' st' hf hr hEq => hFin tid' rem' loc' st' hf hr (hEq.trans hEq1))
      · (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal
        exact validateDagStepsWithCont_forbidOutputSurf hVal hRun hFin
    | cConcat inIds outId inDims outDims =>
      dsimp only at hVal
      split at hVal
      · rename_i r' hZc
        cases hVal; (try dsimp only [] at hZc); have ⟨_, _, hZc⟩ := except_bind_ok hZc
        exact validateDagStepsWithCont_forbidOutputSurf hZc hRun hFin
      · (try dsimp only [] at hVal); have ⟨tr, hMat, hVal⟩ := except_bind_ok hVal; rcases tr with ⟨parentReg, nextTid, restTasks⟩
        simp only [↓reduceIte] at hVal
        (try dsimp only [] at hVal); have ⟨hNoOut, hVal⟩ := ex_guard_ok hVal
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
              (try dsimp only [] at hMat); have ⟨_hLay, hMat⟩ := ex_guard_ok hMat; (try dsimp only [] at hMat); have ⟨_hL2, hMat⟩ := ex_guard_ok hMat; (try dsimp only [] at hMat); have ⟨_hEq0, hMat⟩ := ex_guard_ok hMat
              (try dsimp only [] at hMat); have ⟨_, _, hMat⟩ := except_bind_ok hMat; (try dsimp only [] at hMat); have ⟨_, _, hMat⟩ := except_bind_ok hMat; (try dsimp only [] at hMat); have ⟨pr, hRest, hMat⟩ := except_bind_ok hMat; rcases pr with ⟨nt, rt⟩; cases hMat
              rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
              have hNoOut' : ∀ sp, dst0.target ≠ .outputSurf out0.sect.addr sp :=
                fun sp => noOut_of_guard hNoOut out0.sect.addr sp
              have hEq1 : st1.outputs = st.outputs :=
                (stepTask_validateDagViewCopy hSt1 hp0).2.1 hNoOut'
              rcases validateDagMatCConcatRest_forbidOut hNoOut' hRest hRun1 with ⟨st2, hRun2, hEq2⟩
              exact validateDagStepsWithCont_forbidOutputSurf hVal hRun2
                (fun tid' rem' loc' st' hf hr hEq => hFin tid' rem' loc' st' hf hr (hEq.trans (hEq2.trans hEq1)))
    | hwConcat inIds outId inDims outDims axis =>
      dsimp only at hVal
      have hMatHw : ∀ (hMatVal : (do
          let (parentReg, nextTaskId, restTasks) ←
            validateDagMatHwConcat info out0 loc inIds inDims outDims axis tid tasks
          if true then
            guardOk (match parentReg.target with | .outputSurf _ _ => false | _ => true)
              s!"DAG validator (task {tid}): hwConcat output surface destination forbidden in this context"
          let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
          validateDagStepsWithCont hwx info out0 tot lastUse finish
            (nodeIdx + 1) nextTaskId restNds restTasks ((outId, parentReg, outDims, true) :: pruned) true) = .ok r), P := by
        intro hMV
        (try dsimp only [] at hMV); have ⟨tr, hMat, hMV⟩ := except_bind_ok hMV; rcases tr with ⟨parentReg, nextTid, restTasks⟩
        simp only [↓reduceIte] at hMV; (try dsimp only [] at hMV); have ⟨hNoOut, hMV⟩ := ex_guard_ok hMV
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
              (try dsimp only [] at hMat); have ⟨_hLay, hMat⟩ := ex_guard_ok hMat; (try dsimp only [] at hMat); have ⟨_hL2, hMat⟩ := ex_guard_ok hMat; (try dsimp only [] at hMat); have ⟨_hEq0, hMat⟩ := ex_guard_ok hMat
              (try dsimp only [] at hMat); have ⟨_, _, hMat⟩ := except_bind_ok hMat; (try dsimp only [] at hMat); have ⟨_, _, hMat⟩ := except_bind_ok hMat; (try dsimp only [] at hMat); have ⟨_, _, hMat⟩ := except_bind_ok hMat; (try dsimp only [] at hMat); have ⟨pr, hRest, hMat⟩ := except_bind_ok hMat; rcases pr with ⟨nt, rt⟩; cases hMat
              rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
              unfold stepTask at hSt1; (try dsimp only [] at hSt1); have ⟨_, hSt1⟩ := except_ite_throw_ok hSt1; rw [taskKind_eq_of_beq hCls0] at hSt1
              have hNoOut' : ∀ sp, dst0.target ≠ .outputSurf out0.sect.addr sp :=
                fun sp => noOut_of_guard hNoOut out0.sect.addr sp
              have hEq1 : st1.outputs = st.outputs :=
                (stepNeViewCopy_outWriteStep hSt1 hp0).2.1 hNoOut'
              rcases validateDagMatHwConcatRest_forbidOut hNoOut' hRest hRun1 with ⟨st2, hRun2, hEq2⟩
              exact validateDagStepsWithCont_forbidOutputSurf hMV hRun2
                (fun tid' rem' loc' st' hf hr hEq => hFin tid' rem' loc' st' hf hr (hEq.trans (hEq2.trans hEq1)))
      by_cases hAx3 : axis == 3
      · simp only [hAx3, ↓reduceIte] at hVal
        split at hVal
        · rename_i r' hZc; cases hVal; (try dsimp only [] at hZc); have ⟨_, _, hZc⟩ := except_bind_ok hZc
          exact validateDagStepsWithCont_forbidOutputSurf hZc hRun hFin
        · exact hMatHw hVal
      · simp only [hAx3, Bool.false_eq_true, ↓reduceIte] at hVal
        exact hMatHw hVal
    | reshape inId outId inDims outDims applyNorm =>
      dsimp only at hVal
      split at hVal
      · rename_i r' hZc; cases hVal; (try dsimp only [] at hZc); have ⟨_, _, hZc⟩ := except_bind_ok hZc
        exact validateDagStepsWithCont_forbidOutputSurf hZc hRun hFin
      · cases tasks with
        | nil => cases hVal
        | cons task restTasks =>
          (try dsimp only [] at hVal); have ⟨loc', hStepVal, hVal⟩ := except_bind_ok hVal
          rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
          have hEq1 := validateDagStep_forbidOut hSt1 hStepVal
          exact validateDagStepsWithCont_forbidOutputSurf hVal hRun1
            (fun tid' rem' loc' st' hf hr hEq => hFin tid' rem' loc' st' hf hr (hEq.trans hEq1))
    | transpose inId outId inDims outDims perm =>
      dsimp only at hVal
      cases tasks with
      | nil => cases hVal
      | cons task restTasks =>
        (try dsimp only [] at hVal); have ⟨_hNd, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hD, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hN, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hCls, hVal⟩ := ex_guard_ok hVal
        (try dsimp only [] at hVal); have ⟨p, hp, hVal⟩ := except_bind_ok hVal; rcases p with ⟨dst, stages⟩
        simp only [↓reduceIte] at hVal
        (try dsimp only [] at hVal); have ⟨hNoOut, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal
        rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
        unfold stepTask at hSt1; (try dsimp only [] at hSt1); have ⟨_, hSt1⟩ := except_ite_throw_ok hSt1; rw [taskKind_eq_of_beq hCls] at hSt1
        have hEq1 : st1.outputs = st.outputs :=
          (stepTranspose_outWriteStep hSt1 hp).2.1 (fun sp => noOut_of_guard hNoOut out0.sect.addr sp)
        exact validateDagStepsWithCont_forbidOutputSurf hVal hRun1
          (fun tid' rem' loc' st' hf hr hEq => hFin tid' rem' loc' st' hf hr (hEq.trans hEq1))
    | slice4D inId outId inDims outDims c0 h0 w0 cStep hStep' =>
      dsimp only at hVal
      split at hVal
      · rename_i r' hZc; cases hVal; (try dsimp only [] at hZc); have ⟨_, _, hZc⟩ := except_bind_ok hZc
        exact validateDagStepsWithCont_forbidOutputSurf hZc hRun hFin
      · cases tasks with
        | nil => cases hVal
        | cons task restTasks =>
          (try dsimp only [] at hVal); have ⟨loc', hStepVal, hVal⟩ := except_bind_ok hVal
          rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
          have hEq1 := validateDagStep_forbidOut hSt1 hStepVal
          exact validateDagStepsWithCont_forbidOutputSurf hVal hRun1
            (fun tid' rem' loc' st' hf hr hEq => hFin tid' rem' loc' st' hf hr (hEq.trans hEq1))
    | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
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
            have hEq1 := validateDagStep_forbidOut hSt1 hStepVal
            exact validateDagStepsWithCont_forbidOutputSurf hVal hRun1
              (fun tid' rem' loc' st' hf hr hEq => hFin tid' rem' loc' st' hf hr (hEq.trans hEq1))
          · simp only [hdc, Bool.false_eq_true, ↓reduceIte] at hVal
            (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hD, hVal⟩ := ex_guard_ok hVal
            (try dsimp only [] at hVal); have ⟨cs, hSok, hVal⟩ := except_bind_ok hVal; rcases cs with ⟨slices, afterConvId, afterConvTasks⟩
            rcases collectSokConvSlices_forbidOut hSok hRun with ⟨st1, hRun1, hEq1⟩
            split at hVal
            · rename_i r' h1A; cases hVal; (try dsimp only [] at h1A); have ⟨_, _, h1A⟩ := except_bind_ok h1A
              exact validateDagStepsWithCont_forbidOutputSurf h1A hRun1
                (fun tid' rem' loc' st' hf hr hEq => hFin tid' rem' loc' st' hf hr (hEq.trans hEq1))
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
                  (try dsimp only [] at hMat); have ⟨_hc0, hMat⟩ := ex_guard_ok hMat; (try dsimp only [] at hMat); have ⟨p0, hp0, hMat⟩ := except_bind_ok hMat; rcases p0 with ⟨dst0, stages0⟩
                  simp only [↓reduceIte] at hMat
                  (try dsimp only [] at hMat); have ⟨hNoOut0, hMat⟩ := ex_guard_ok hMat; (try dsimp only [] at hMat); have ⟨_hL, hMat⟩ := ex_guard_ok hMat; (try dsimp only [] at hMat); have ⟨_hL2, hMat⟩ := ex_guard_ok hMat; (try dsimp only [] at hMat); have ⟨_hEq0, hMat⟩ := ex_guard_ok hMat
                  (try dsimp only [] at hMat); have ⟨_, _, hMat⟩ := except_bind_ok hMat; (try dsimp only [] at hMat); have ⟨_, _, hMat⟩ := except_bind_ok hMat; (try dsimp only [] at hMat); have ⟨pr, hRest, hMat⟩ := except_bind_ok hMat; rcases pr with ⟨nt, rt⟩; cases hMat
                  rcases ex_stepTask_split hRun1 with ⟨st2, hSt2, hRun2⟩
                  have hEq2 : st2.outputs = st1.outputs :=
                    (stepTask_validateDagViewCopy hSt2 hp0).2.1 (fun sp => noOut_of_guard hNoOut0 out0.sect.addr sp)
                  rcases validateSokMatCopiesRest_forbidOut hRest hRun2 with ⟨st3, hRun3, hEq3⟩
                  exact validateDagStepsWithCont_forbidOutputSurf hVal hRun3
                    (fun tid' rem' loc' st' hf hr hEq => hFin tid' rem' loc' st' hf hr (hEq.trans (hEq3.trans (hEq2.trans hEq1))))
      · have hWild : ∀ (hW : (match tasks with
            | task :: restTasks => do
              let loc' ← validateDagStep hwx info out0 tot lastUse nodeIdx tid
                (.neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad) task loc true
              validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) (tid + 1) restNds restTasks loc' true
            | [] => .error s!"DAG validator (task {tid}): ran out of decoded tasks at node {nodeIdx}") = .ok r), P := by
          intro hW
          cases tasks with
          | nil => cases hW
          | cons task restTasks =>
            (try dsimp only [] at hW); have ⟨loc', hStepVal, hW⟩ := except_bind_ok hW
            rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
            have hEq1 := validateDagStep_forbidOut hSt1 hStepVal
            exact validateDagStepsWithCont_forbidOutputSurf hW hRun1
              (fun tid' rem' loc' st' hf hr hEq => hFin tid' rem' loc' st' hf hr (hEq.trans hEq1))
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
          have hEq1 := validateDagStep_forbidOut hSt1 hStepVal
          exact validateDagStepsWithCont_forbidOutputSurf hVal hRun1
            (fun tid' rem' loc' st' hf hr hEq => hFin tid' rem' loc' st' hf hr (hEq.trans hEq1))
        · simp only [hdc, Bool.false_eq_true, ↓reduceIte] at hVal
          (try dsimp only [] at hVal); have ⟨pSrc, _hSrc, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hD, hVal⟩ := ex_guard_ok hVal
          have hSokTail : ∀ (forcedBShift? : Option Nat),
              (do
                let (slices, afterConvId, afterConvTasks) ←
                  collectSokQuantConvSlices hwx info out0 tot inDims outDims kh kw pt pl
                    qWeights bias? forcedBShift? act pSrc.1 loc 0 tid (task0 :: rest0) [] [] true
                let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
                let pat1ARes : Except String α := do
                  let parentReg ← checkSokZeroCopy outDims tid slices
                  validateDagStepsWithCont hwx info out0 tot lastUse finish
                    (nodeIdx + 1) afterConvId restNds afterConvTasks ((outId, parentReg, outDims, true) :: pruned) true
                match pat1ARes with
                | .ok r => .ok r
                | .error _ => do
                  let (parentReg, afterJoinId, afterJoinTasks) ←
                    validateSokMatCopies info out0 pruned outDims slices afterConvId afterConvTasks true
                  validateDagStepsWithCont hwx info out0 tot lastUse finish
                    (nodeIdx + 1) afterJoinId restNds afterJoinTasks ((outId, parentReg, outDims, true) :: pruned) true) = .ok r → P := by
            intro fbs hV
            (try dsimp only [] at hV); have ⟨cs, hSok, hV⟩ := except_bind_ok hV; rcases cs with ⟨slices, afterConvId, afterConvTasks⟩
            rcases collectSokQuantConvSlices_forbidOut hSok hRun with ⟨st1, hRun1, hEq1⟩
            split at hV
            · rename_i r' h1A; cases hV; (try dsimp only [] at h1A); have ⟨_, _, h1A⟩ := except_bind_ok h1A
              exact validateDagStepsWithCont_forbidOutputSurf h1A hRun1
                (fun tid' rem' loc' st' hf hr hEq => hFin tid' rem' loc' st' hf hr (hEq.trans hEq1))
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
                  (try dsimp only [] at hMat); have ⟨_hc0, hMat⟩ := ex_guard_ok hMat; (try dsimp only [] at hMat); have ⟨p0, hp0, hMat⟩ := except_bind_ok hMat; rcases p0 with ⟨dst0, stages0⟩
                  simp only [↓reduceIte] at hMat
                  (try dsimp only [] at hMat); have ⟨hNoOut0, hMat⟩ := ex_guard_ok hMat; (try dsimp only [] at hMat); have ⟨_hL, hMat⟩ := ex_guard_ok hMat; (try dsimp only [] at hMat); have ⟨_hL2, hMat⟩ := ex_guard_ok hMat; (try dsimp only [] at hMat); have ⟨_hEq0, hMat⟩ := ex_guard_ok hMat
                  (try dsimp only [] at hMat); have ⟨_, _, hMat⟩ := except_bind_ok hMat; (try dsimp only [] at hMat); have ⟨_, _, hMat⟩ := except_bind_ok hMat; (try dsimp only [] at hMat); have ⟨pr, hRest, hMat⟩ := except_bind_ok hMat; rcases pr with ⟨nt, rt⟩; cases hMat
                  rcases ex_stepTask_split hRun1 with ⟨st2, hSt2, hRun2⟩
                  have hEq2 : st2.outputs = st1.outputs :=
                    (stepTask_validateDagViewCopy hSt2 hp0).2.1 (fun sp => noOut_of_guard hNoOut0 out0.sect.addr sp)
                  rcases validateSokMatCopiesRest_forbidOut hRest hRun2 with ⟨st3, hRun3, hEq3⟩
                  exact validateDagStepsWithCont_forbidOutputSurf hV hRun3
                    (fun tid' rem' loc' st' hf hr hEq => hFin tid' rem' loc' st' hf hr (hEq.trans (hEq3.trans (hEq2.trans hEq1))))
          cases qWeights with
          | pal _ _ _ => dsimp only at hVal; (try dsimp only [] at hVal); have ⟨fbs, _hFbs, hVal⟩ := except_bind_ok hVal; exact hSokTail fbs hVal
          | int _ _ _ _ _ _ =>
            cases bias? with
            | none => dsimp only at hVal; (try dsimp only [] at hVal); have ⟨fbs, _hFbs, hVal⟩ := except_bind_ok hVal; exact hSokTail fbs hVal
            | some _ => dsimp only at hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨fbs, _hFbs, hVal⟩ := except_bind_ok hVal; exact hSokTail fbs hVal
    | neMatmul aId bId outId heads m k n m0 totalM scaleBits =>
      dsimp only at hVal
      by_cases hSgl : (m == totalM && m0 == 0) = true
      · simp only [hSgl, ↓reduceIte] at hVal
        cases tasks with
        | nil => cases hVal
        | cons task restTasks =>
          (try dsimp only [] at hVal); have ⟨loc', hStepVal, hVal⟩ := except_bind_ok hVal
          rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
          have hEq1 := validateDagStep_forbidOut hSt1 hStepVal
          exact validateDagStepsWithCont_forbidOutputSurf hVal hRun1
            (fun tid' rem' loc' st' hf hr hEq => hFin tid' rem' loc' st' hf hr (hEq.trans hEq1))
      · simp only [hSgl, Bool.false_eq_true, ↓reduceIte] at hVal
        cases hSplit : splitMatmulSliceGroup aId bId heads k n totalM scaleBits 0 []
            (.neMatmul aId bId outId heads m k n m0 totalM scaleBits :: restNds) with
        | none => rw [hSplit] at hVal; cases hVal
        | some grp =>
          rcases grp with ⟨slices, joinOutId, remNds⟩
          rw [hSplit] at hVal; dsimp only at hVal
          have _hlt : remNds.length < (DagAneNode.neMatmul aId bId outId heads m k n m0 totalM scaleBits :: restNds).length :=
            splitMatmulSliceGroup_lt aId bId heads k n totalM scaleBits hSplit
          (try dsimp only [] at hVal); have ⟨_hEsc, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hInD, hVal⟩ := ex_guard_ok hVal
          (try dsimp only [] at hVal); have ⟨ms, hMs, hVal⟩ := except_bind_ok hVal; rcases ms with ⟨parentReg, nextTid, remTasks⟩
          have hSlBnd : ∀ s ∈ slices, s.2.1 + s.2.2 ≤ totalM :=
            (splitMatmulSliceGroup_props (fun _ h => by cases h) (fun _ h => by omega) hSplit).1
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
              (try dsimp only [] at hMs); have ⟨hDma0, hMs⟩ := ex_guard_ok hMs; simp only [↓reduceIte] at hMs; (try dsimp only [] at hMs); have ⟨hNoOut0, hMs⟩ := ex_guard_ok hMs
              (try dsimp only [] at hMs); have ⟨hSt0, hMs⟩ := ex_guard_ok hMs; (try dsimp only [] at hMs); have ⟨_, _, hMs⟩ := except_bind_ok hMs; (try dsimp only [] at hMs); have ⟨_, _, hMs⟩ := except_bind_ok hMs
              (try dsimp only [] at hMs); have ⟨pr, hRest, hMs⟩ := except_bind_ok hMs; rcases pr with ⟨nt, rt⟩; cases hMs
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm00 hDma0 hSt0
              rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
              unfold stepTask at hSt1; (try dsimp only [] at hSt1); have ⟨_, hSt1⟩ := except_ite_throw_ok hSt1; rw [taskKind_eq_of_beq hCls] at hSt1
              have hBase64 := validateDagNeMatmulRaw_base64 hp0
              have hNoOut' : ∀ sp, dst0.target ≠ .outputSurf out0.sect.addr sp :=
                fun sp => noOut_of_guard hNoOut0 out0.sect.addr sp
              have hSl0 := stepNeMatmul_slice_clean hSt1 hp0 (by rw [← hm00]; exact hSlBnd (s0Id, sm0, smi) List.mem_cons_self)
                hDma0.1 rfl (by simp) hBase64 hSt0.1 hSt0.2
              have hEq1 : st1.outputs = st.outputs := hSl0.2.2.2.1 hNoOut'
              rcases validateMatmulSlicesRest_forbidOut hBase64 hNoOut'
                (fun s hs => hSlBnd s (List.mem_cons_of_mem _ hs)) hRest hRun1 with ⟨st2, hRun2, hEq2⟩
              exact validateDagStepsWithCont_forbidOutputSurf hVal hRun2
                (fun tid' rem' loc' st' hf hr hEq => hFin tid' rem' loc' st' hf hr (hEq.trans (hEq2.trans hEq1)))
    | matmulJoin _ _ _ _ _ _ => cases hVal
    | _ =>
      cases tasks with
      | nil => cases hVal
      | cons task restTasks =>
        (try dsimp only [] at hVal); have ⟨loc', hStepVal, hVal⟩ := except_bind_ok hVal
        rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
        have hEq1 := validateDagStep_forbidOut hSt1 hStepVal
        exact validateDagStepsWithCont_forbidOutputSurf hVal hRun1
          (fun tid' rem' loc' st' hf hr hEq => hFin tid' rem' loc' st' hf hr (hEq.trans hEq1))
termination_by nds => nds.length

end Vane.Proofs.Elf.OutputPadding
