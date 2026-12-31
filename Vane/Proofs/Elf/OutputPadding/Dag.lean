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
-- 0. CPS Combinators & Single-Unfold `stepTask` Helpers
-- ============================================================================

private theorem ebind_cps {α β : Type} {P : Prop} {m : Except String α} {f : α → Except String β} {r : β}
    (k : ∀ a, m = .ok a → f a = .ok r → P) : (m >>= f) = .ok r → P := by
  intro h; cases hm : m with
  | error _ => rw [hm] at h; cases h
  | ok a => rw [hm] at h; exact k a hm h

private theorem ebind_drop {α β : Type} {P : Prop} {m : Except String α} {f : α → Except String β} {r : β}
    (k : ∀ a, f a = .ok r → P) : (m >>= f) = .ok r → P :=
  ebind_cps fun a _ h => k a h

private theorem ebind2_drop {α β γ : Type} {P : Prop} {m1 : Except String α}
    {m2 : α → Except String β} {f : α → β → Except String γ} {r : γ}
    (k : ∀ a b, f a b = .ok r → P) : (m1 >>= fun a => m2 a >>= fun b => f a b) = .ok r → P :=
  ebind_drop fun a => ebind_drop fun b => k a b

private theorem ebind3_drop {α β γ δ : Type} {P : Prop} {m1 : Except String α}
    {m2 : α → Except String β} {m3 : α → β → Except String γ} {f : α → β → γ → Except String δ} {r : δ}
    (k : ∀ a b c, f a b c = .ok r → P) :
    (m1 >>= fun a => m2 a >>= fun b => m3 a b >>= fun c => f a b c) = .ok r → P :=
  ebind_drop fun a => ebind2_drop fun b c => k a b c

private theorem ebind4_drop {α β γ δ ε : Type} {P : Prop} {m1 : Except String α}
    {m2 : α → Except String β} {m3 : α → β → Except String γ}
    {m4 : α → β → γ → Except String δ} {f : α → β → γ → δ → Except String ε} {r : ε}
    (k : ∀ a b c d, f a b c d = .ok r → P) :
    (m1 >>= fun a => m2 a >>= fun b => m3 a b >>= fun c => m4 a b c >>= fun d => f a b c d) = .ok r → P :=
  ebind_drop fun a => ebind3_drop fun b c d => k a b c d

private theorem eguard_cps {β : Type} {P : Prop} {c : Bool} {msg : String} {k : Unit → Except String β} {r : β}
    (cont : c = true → k () = .ok r → P) : (guardOk c msg >>= k) = .ok r → P :=
  ebind_cps fun _ hc hr => cont (guardOk_ok_dag hc) hr

private theorem ematch_ok_or {α : Type} {P : Prop} {m1 m2 : Except String α} {r : α}
    (k1 : m1 = .ok r → P) (k2 : m2 = .ok r → P) :
    (match m1 with | Except.ok x => Except.ok x | Except.error _ => m2) = .ok r → P := by
  intro h; cases hm : m1 with
  | ok x => rw [hm] at h; cases h; exact k1 hm
  | error _ => rw [hm] at h; exact k2 h

private theorem eite_true_cps {β : Type} {P : Prop} {c : Bool} {t e : Except String β} {r : β}
    (hc : c = true) (k : t = .ok r → P) : (if c = true then t else e) = .ok r → P := by
  rw [hc]; exact k

private theorem eite_false_cps {β : Type} {P : Prop} {c : Bool} {t e : Except String β} {r : β}
    (hc : c = false) (k : e = .ok r → P) : (if c = true then t else e) = .ok r → P := by
  rw [hc]; exact k

private theorem eite_prop_true_cps {β : Type} {P : Prop} {p : Prop} [Decidable p] {t e : Except String β} {r : β}
    (hp : p) (k : t = .ok r → P) : (if p then t else e) = .ok r → P := by
  rw [ite_eq_left hp]; exact k

private theorem eite_prop_false_cps {β : Type} {P : Prop} {p : Prop} [Decidable p] {t e : Except String β} {r : β}
    (hp : ¬p) (k : e = .ok r → P) : (if p then t else e) = .ok r → P := by
  rw [ite_eq_right hp]; exact k

private theorem eite_ok_err {β : Type} {c : Bool} {a r : β} {e : String}
    (h : (if c = true then Except.ok a else Except.error e) = .ok r) : a = r := by
  cases c with
  | true => cases h; rfl
  | false => cases h

private theorem stepTask_neConv {hwx : ByteArray} {info : HwxInfo} {tot tid : Nat}
    {task : DecodedTask} {st st' : ProgState}
    (hStep : stepTask hwx info tot tid task st = .ok st')
    (hCls : (classifyTask task == .neConv) = true) :
    stepNeConv hwx info tot tid task.writes st = .ok st' := by
  unfold stepTask at hStep; have ⟨_, hStep⟩ := except_ite_throw_ok hStep; rwa [taskKind_eq_of_beq hCls] at hStep

private theorem stepTask_neView {hwx : ByteArray} {info : HwxInfo} {tot tid : Nat}
    {task : DecodedTask} {st st' : ProgState}
    (hStep : stepTask hwx info tot tid task st = .ok st')
    (hCls : (classifyTask task == .neView) = true) :
    stepNeView info task.writes st = .ok st' := by
  unfold stepTask at hStep; have ⟨_, hStep⟩ := except_ite_throw_ok hStep; rwa [taskKind_eq_of_beq hCls] at hStep

private theorem stepTask_neMatmul {hwx : ByteArray} {info : HwxInfo} {tot tid : Nat}
    {task : DecodedTask} {st st' : ProgState}
    (hStep : stepTask hwx info tot tid task st = .ok st')
    (hCls : (classifyTask task == .neMatmul) = true) :
    stepNeMatmul info tot tid task.writes st = .ok st' := by
  unfold stepTask at hStep; have ⟨_, hStep⟩ := except_ite_throw_ok hStep; rwa [taskKind_eq_of_beq hCls] at hStep

-- ============================================================================
-- 1. `forbidOutputSurf = true` Output-Surface Preservation
-- ============================================================================

private theorem validateDagStep_forbidOut {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {tot nodeIdx tid : Nat} {lastUse : ValueId → Nat} {nd : DagAneNode} {task : DecodedTask}
    {loc loc' : LiveLocMap} {st st' : ProgState}
    (hStep : stepTask hwx info tot tid task st = .ok st')
    (hVal : validateDagStep hwx info out0 tot lastUse nodeIdx tid nd task loc true = .ok loc') :
    st'.outputs = st.outputs := by
  unfold validateDagStep at hVal; revert hVal
  refine ebind_drop fun _ => ebind_cps fun ⟨dst, stages⟩ hp =>
    eite_true_cps rfl (eguard_cps fun hNoOut _ =>
      (stepTask_validateDagNodeTask hStep hp).2.1 (fun sp => noOut_of_guard hNoOut out0.sect.addr sp))

private theorem validateDagMatCConcatRest_forbidOut {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot : Nat} {loc : LiveLocMap} {outDims : TensorDims}
    {dstTgt : MemTarget} {dstBase : Nat}
    (hNoOut : ∀ sp, dstTgt ≠ .outputSurf out0.sect.addr sp) :
    ∀ {vs : List ValueId} {ds : List TensorDims} {tasks rem : List DecodedTask}
      {tid cOff tid' : Nat} {st stEnd : ProgState},
      validateDagMatCConcatRest info out0 loc outDims dstTgt dstBase tid cOff vs ds tasks = .ok (tid', rem) →
      runTasksFrom hwx info tot tid tasks st = .ok stEnd →
      ∃ st', runTasksFrom hwx info tot tid' rem st' = .ok stEnd ∧ st'.outputs = st.outputs := by
  intro vs; induction vs with
  | nil =>
    intro ds tasks rem tid cOff tid' st stEnd hVal hRun
    cases ds with
    | cons _ _ => unfold validateDagMatCConcatRest at hVal; cases hVal
    | nil =>
      simp only [validateDagMatCConcatRest, Except.ok.injEq, Prod.mk.injEq] at hVal
      rcases hVal with ⟨rfl, rfl⟩; exact ⟨st, hRun, rfl⟩
  | cons v vs ih =>
    intro ds tasks rem tid cOff tid' st stEnd hVal hRun
    cases ds with
    | nil => unfold validateDagMatCConcatRest at hVal; cases hVal
    | cons d ds =>
      cases tasks with
      | nil => unfold validateDagMatCConcatRest at hVal; cases hVal
      | cons task tasks =>
        unfold validateDagMatCConcatRest at hVal; revert hVal
        refine ebind3_drop fun _ _ _ => ebind_cps fun ⟨dst, stages⟩ hp =>
          eguard_cps fun hEq => ebind2_drop fun _ _ hNext => ?_
        rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
        have hOutEq : st1.outputs = st.outputs :=
          (stepTask_validateDagViewCopy hSt1 hp).2.1 (fun sp => (memRegionEquiv_elim hEq).1 ▸ hNoOut sp)
        rcases ih hNext hRun1 with ⟨st', hRun', hEq'⟩
        exact ⟨st', hRun', hEq'.trans hOutEq⟩

private theorem validateDagMatCConcat_forbidOut {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot tid nextTid : Nat} {loc : LiveLocMap}
    {inIds : List ValueId} {inDims : List TensorDims} {outDims : TensorDims}
    {tasks restTasks : List DecodedTask} {parentReg : MemRegion} {st stEnd : ProgState}
    (hNoOut : ∀ sp, parentReg.target ≠ .outputSurf out0.sect.addr sp)
    (hMat : validateDagMatCConcat info out0 loc inIds inDims outDims tid tasks = .ok (parentReg, nextTid, restTasks))
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd) :
    ∃ st', runTasksFrom hwx info tot nextTid restTasks st' = .ok stEnd ∧ st'.outputs = st.outputs := by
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
        dsimp only at hMat; revert hMat
        refine ebind3_drop fun _ _ _ => ebind_cps fun ⟨dst0, stages0⟩ hp0 =>
          ebind4_drop fun _ _ _ _ => ebind_drop fun _ =>
          ebind_cps fun ⟨nt, rt⟩ hRest hPure => ?_
        cases hPure
        rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
        have hEq1 : st1.outputs = st.outputs := (stepTask_validateDagViewCopy hSt1 hp0).2.1 hNoOut
        rcases validateDagMatCConcatRest_forbidOut hNoOut hRest hRun1 with ⟨st2, hRun2, hEq2⟩
        exact ⟨st2, hRun2, hEq2.trans hEq1⟩

private theorem validateDagMatHwConcatRest_forbidOut {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot : Nat} {loc : LiveLocMap} {outDims : TensorDims}
    {axis : Nat} {dstTgt : MemTarget} {dstBase : Nat}
    (hNoOut : ∀ sp, dstTgt ≠ .outputSurf out0.sect.addr sp) :
    ∀ {vs : List ValueId} {ds : List TensorDims} {tasks rem : List DecodedTask}
      {tid axOff tid' : Nat} {st stEnd : ProgState},
      validateDagMatHwConcatRest info out0 loc outDims axis dstTgt dstBase tid axOff vs ds tasks = .ok (tid', rem) →
      runTasksFrom hwx info tot tid tasks st = .ok stEnd →
      ∃ st', runTasksFrom hwx info tot tid' rem st' = .ok stEnd ∧ st'.outputs = st.outputs := by
  intro vs; induction vs with
  | nil =>
    intro ds tasks rem tid axOff tid' st stEnd hVal hRun
    cases ds with
    | cons _ _ => unfold validateDagMatHwConcatRest at hVal; cases hVal
    | nil =>
      simp only [validateDagMatHwConcatRest, Except.ok.injEq, Prod.mk.injEq] at hVal
      rcases hVal with ⟨rfl, rfl⟩; exact ⟨st, hRun, rfl⟩
  | cons v vs ih =>
    intro ds tasks rem tid axOff tid' st stEnd hVal hRun
    cases ds with
    | nil => unfold validateDagMatHwConcatRest at hVal; cases hVal
    | cons d ds =>
      cases tasks with
      | nil => unfold validateDagMatHwConcatRest at hVal; cases hVal
      | cons task tasks =>
        unfold validateDagMatHwConcatRest at hVal; revert hVal
        refine ebind4_drop fun _ _ _ _ => eguard_cps fun hCls =>
          ebind_cps fun ⟨dst, stages⟩ hp => eguard_cps fun hEq =>
          ebind2_drop fun _ _ hNext => ?_
        rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
        have hOutEq : st1.outputs = st.outputs :=
          (stepNeViewCopy_outWriteStep (stepTask_neView hSt1 hCls) hp).2.1
            (fun sp => (memRegionEquiv_elim hEq).1 ▸ hNoOut sp)
        rcases ih hNext hRun1 with ⟨st', hRun', hEq'⟩
        exact ⟨st', hRun', hEq'.trans hOutEq⟩

private theorem validateDagMatHwConcat_forbidOut {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot tid nextTid axis : Nat} {loc : LiveLocMap}
    {inIds : List ValueId} {inDims : List TensorDims} {outDims : TensorDims}
    {tasks restTasks : List DecodedTask} {parentReg : MemRegion} {st stEnd : ProgState}
    (hNoOut : ∀ sp, parentReg.target ≠ .outputSurf out0.sect.addr sp)
    (hMat : validateDagMatHwConcat info out0 loc inIds inDims outDims axis tid tasks = .ok (parentReg, nextTid, restTasks))
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd) :
    ∃ st', runTasksFrom hwx info tot nextTid restTasks st' = .ok stEnd ∧ st'.outputs = st.outputs := by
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
        dsimp only at hMat; revert hMat
        refine ebind4_drop fun _ _ _ _ => eguard_cps fun hCls0 =>
          ebind_cps fun ⟨dst0, stages0⟩ hp0 => ebind4_drop fun _ _ _ _ =>
          ebind2_drop fun _ _ => ebind_cps fun ⟨nt, rt⟩ hRest hPure => ?_
        cases hPure
        rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
        have hEq1 : st1.outputs = st.outputs :=
          (stepNeViewCopy_outWriteStep (stepTask_neView hSt1 hCls0) hp0).2.1 hNoOut
        rcases validateDagMatHwConcatRest_forbidOut hNoOut hRest hRun1 with ⟨st2, hRun2, hEq2⟩
        exact ⟨st2, hRun2, hEq2.trans hEq1⟩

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
      ∃ st', runTasksFrom hwx info tot tid' rem st' = .ok stEnd ∧ st'.outputs = st.outputs := by
  intro tasks; induction tasks with
  | nil =>
    intro cOff tid tid' acc slices sliceLoc rem st stEnd hVal hRun
    unfold collectSokConvSlices at hVal
    by_cases hge : cOff ≥ outDims.c
    · revert hVal; refine eite_prop_true_cps hge fun hVal => ?_
      cases eite_ok_err hVal; exact ⟨st, hRun, rfl⟩
    · revert hVal; refine eite_prop_false_cps hge fun hVal => ?_; cases hVal
  | cons task rest ih =>
    intro cOff tid tid' acc slices sliceLoc rem st stEnd hVal hRun
    unfold collectSokConvSlices at hVal
    by_cases hge : cOff ≥ outDims.c
    · revert hVal; refine eite_prop_true_cps hge fun hVal => ?_
      cases eite_ok_err hVal; exact ⟨st, hRun, rfl⟩
    · revert hVal; refine eite_prop_false_cps hge ?_
      dsimp only
      refine ebind_drop fun _ => eguard_cps fun hCls =>
        ebind2_drop fun _ _ => ebind_cps fun ⟨dst, stages⟩ hp =>
        eguard_cps fun hNoOut => ebind2_drop fun _ _ hNext => ?_
      rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
      have hOutEq : st1.outputs = st.outputs :=
        (stepNeConv_outWriteStep (stepTask_neConv hSt1 hCls) hp).2.1
          (fun sp => noOut_of_guard hNoOut out0.sect.addr sp)
      rcases ih hNext hRun1 with ⟨st', hRun', hEq'⟩
      exact ⟨st', hRun', hEq'.trans hOutEq⟩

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
      ∃ st', runTasksFrom hwx info tot tid' rem st' = .ok stEnd ∧ st'.outputs = st.outputs := by
  intro tasks; induction tasks with
  | nil =>
    intro cOff tid tid' acc slices sliceLoc rem st stEnd hVal hRun
    unfold collectSokQuantConvSlices at hVal
    by_cases hge : cOff ≥ outDims.c
    · revert hVal; refine eite_prop_true_cps hge fun hVal => ?_
      cases eite_ok_err hVal; exact ⟨st, hRun, rfl⟩
    · revert hVal; refine eite_prop_false_cps hge fun hVal => ?_; cases hVal
  | cons task rest ih =>
    intro cOff tid tid' acc slices sliceLoc rem st stEnd hVal hRun
    unfold collectSokQuantConvSlices at hVal
    by_cases hge : cOff ≥ outDims.c
    · revert hVal; refine eite_prop_true_cps hge fun hVal => ?_
      cases eite_ok_err hVal; exact ⟨st, hRun, rfl⟩
    · revert hVal; refine eite_prop_false_cps hge ?_
      dsimp only
      refine ebind_drop fun _ => eguard_cps fun hCls =>
        ebind2_drop fun _ _ => ebind_cps fun ⟨dst, stages⟩ hp =>
        eguard_cps fun hNoOut => ebind2_drop fun _ _ hNext => ?_
      rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
      have hOutEq : st1.outputs = st.outputs :=
        (stepNeConvQuant_outWriteStep (stepTask_neConv hSt1 hCls) hp).2.1
          (fun sp => noOut_of_guard hNoOut out0.sect.addr sp)
      rcases ih hNext hRun1 with ⟨st', hRun', hEq'⟩
      exact ⟨st', hRun', hEq'.trans hOutEq⟩

private theorem validateSokMatCopiesRest_forbidOut {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot : Nat} {baseLoc : LiveLocMap} {outDims : TensorDims}
    {parentTgt : MemTarget} {parentBase : Nat} :
    ∀ {slices : List (MemRegion × TensorDims × Nat)} {tasks rem : List DecodedTask}
      {tid tid' : Nat} {st stEnd : ProgState},
      validateSokMatCopiesRest info out0 baseLoc outDims parentTgt parentBase tid slices tasks true = .ok (tid', rem) →
      runTasksFrom hwx info tot tid tasks st = .ok stEnd →
      ∃ st', runTasksFrom hwx info tot tid' rem st' = .ok stEnd ∧ st'.outputs = st.outputs := by
  intro slices; induction slices with
  | nil =>
    intro tasks rem tid tid' st stEnd hVal hRun
    simp only [validateSokMatCopiesRest, Except.ok.injEq, Prod.mk.injEq] at hVal
    rcases hVal with ⟨rfl, rfl⟩; exact ⟨st, hRun, rfl⟩
  | cons sl restSlices ih =>
    rcases sl with ⟨srcReg, d, c0⟩
    intro tasks rem tid tid' st stEnd hVal hRun
    cases tasks with
    | nil => unfold validateSokMatCopiesRest at hVal; cases hVal
    | cons task restTasks =>
      unfold validateSokMatCopiesRest at hVal; revert hVal
      refine ebind_cps fun ⟨dst, stages⟩ hp => eite_true_cps rfl
        (eguard_cps fun hNoOut => ebind3_drop fun _ _ _ hNext => ?_)
      rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
      have hOutEq : st1.outputs = st.outputs :=
        (stepTask_validateDagViewCopy hSt1 hp).2.1 (fun sp => noOut_of_guard hNoOut out0.sect.addr sp)
      rcases ih hNext hRun1 with ⟨st', hRun', hEq'⟩
      exact ⟨st', hRun', hEq'.trans hOutEq⟩

private theorem validateSokMatCopies_forbidOut {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot tid afterJoinId : Nat} {baseLoc : LiveLocMap} {outDims : TensorDims}
    {slices : List (MemRegion × TensorDims × Nat)} {tasks afterJoinTasks : List DecodedTask}
    {parentReg : MemRegion} {st stEnd : ProgState}
    (hMat : validateSokMatCopies info out0 baseLoc outDims slices tid tasks true = .ok (parentReg, afterJoinId, afterJoinTasks))
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd) :
    ∃ st', runTasksFrom hwx info tot afterJoinId afterJoinTasks st' = .ok stEnd ∧ st'.outputs = st.outputs := by
  unfold validateSokMatCopies at hMat
  cases slices with
  | nil => cases hMat
  | cons sl0 restSl =>
    rcases sl0 with ⟨srcReg0, d0, c0⟩
    cases tasks with
    | nil => cases hMat
    | cons t0 rt0 =>
      dsimp only at hMat; revert hMat
      refine ebind_drop fun _ => ebind_cps fun ⟨dst0, stages0⟩ hp0 =>
        eite_true_cps rfl (eguard_cps fun hNoOut0 => ebind4_drop fun _ _ _ _ =>
        ebind_drop fun _ => ebind_cps fun ⟨nt, rt⟩ hRest hPure => ?_)
      cases hPure
      rcases ex_stepTask_split hRun with ⟨st2, hSt2, hRun2⟩
      have hEq2 : st2.outputs = st.outputs :=
        (stepTask_validateDagViewCopy hSt2 hp0).2.1 (fun sp => noOut_of_guard hNoOut0 out0.sect.addr sp)
      rcases validateSokMatCopiesRest_forbidOut hRest hRun2 with ⟨st3, hRun3, hEq3⟩
      exact ⟨st3, hRun3, hEq3.trans hEq2⟩

theorem validateDagNeMatmulRaw_base64 {info : HwxInfo} {out0 : ValidatedSurface}
    {tot tid heads mi k n m0 totalM : Nat} {ws : Array DecodedWrite} {scaleBits : UInt16}
    {aReg bReg : MemRegion} {dst : NeMatmulDstPort} {stages : List L2Range}
    (hVal : validateDagNeMatmulRaw info out0 tot tid ws heads mi k n m0 totalM scaleBits aReg bReg = .ok (dst, stages)) :
    dst.base % 64 = 0 := by
  unfold validateDagNeMatmulRaw at hVal; revert hVal
  refine ebind4_drop fun _ _ _ _ => ebind4_drop fun _ _ _ _ =>
    ebind_drop fun src => ebind_cps fun dstV hDst =>
    ebind3_drop fun _ _ _ hTail => ?_
  cases hL2 : src.isL2
  · revert hTail; refine eite_false_cps hL2 (ebind4_drop fun _ _ _ _ => ebind4_drop fun _ _ _ _ hPure => ?_)
    cases hPure; exact (decodeNeMatmulDstPort_props hDst).1.1
  · revert hTail; refine eite_true_cps hL2 (ebind4_drop fun _ _ _ _ => ebind2_drop fun _ _ hPure => ?_)
    cases hPure; exact (decodeNeMatmulDstPort_props hDst).1.1

private theorem validateMatmulSlicesRest_forbidOut {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot heads k n totalM : Nat} {scaleBits : UInt16}
    {aReg bReg : MemRegion} {loc : LiveLocMap} {parentTgt : MemTarget} {parentBase : Nat}
    (hBase64 : parentBase % 64 = 0)
    (hNoOut : ∀ sp, parentTgt ≠ .outputSurf out0.sect.addr sp) :
    ∀ {slices : List (ValueId × Nat × Nat)} {tasks rem : List DecodedTask}
      {tid tid' : Nat} {st stEnd : ProgState},
      (∀ s ∈ slices, s.2.1 + s.2.2 ≤ totalM) →
      validateMatmulSlicesRest info out0 tot heads k n totalM scaleBits aReg bReg loc parentTgt
        parentBase (alignUp (2 * n) 64) tid slices tasks = .ok (tid', rem) →
      runTasksFrom hwx info tot tid tasks st = .ok stEnd →
      ∃ st', runTasksFrom hwx info tot tid' rem st' = .ok stEnd ∧ st'.outputs = st.outputs := by
  intro slices; induction slices with
  | nil =>
    intro tasks rem tid tid' st stEnd _ hVal hRun
    simp only [validateMatmulSlicesRest, Except.ok.injEq, Prod.mk.injEq] at hVal
    rcases hVal with ⟨rfl, rfl⟩; exact ⟨st, hRun, rfl⟩
  | cons sl restSlices ih =>
    rcases sl with ⟨sid, m0, mi⟩
    intro tasks rem tid tid' st stEnd hBnd hVal hRun
    cases tasks with
    | nil => unfold validateMatmulSlicesRest at hVal; cases hVal
    | cons task restTasks =>
      unfold validateMatmulSlicesRest at hVal; revert hVal
      refine ebind_drop fun _ => eguard_cps fun hCls =>
        ebind_cps fun ⟨dst, stages⟩ hp => eguard_cps fun hG =>
        ebind_drop fun _ hNext => ?_
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hG
      rcases hG with ⟨⟨⟨⟨hDma, hTgt⟩, hBase⟩, hmSt⟩, hnSt⟩
      rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
      have hSl := stepNeMatmul_slice_clean (stepTask_neMatmul hSt1 hCls) hp
        (hBnd (sid, m0, mi) List.mem_cons_self)
        hDma (memTarget_eq_of_beq hTgt) hBase hBase64 hmSt hnSt
      have hOutEq : st1.outputs = st.outputs := hSl.2.2.2.1 hNoOut
      rcases ih (fun s hs => hBnd s (List.mem_cons_of_mem _ hs)) hNext hRun1 with ⟨st', hRun', hEq'⟩
      exact ⟨st', hRun', hEq'.trans hOutEq⟩

private theorem validateMatmulSlices_forbidOut {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot heads k n totalM tid nextTid : Nat} {scaleBits : UInt16}
    {aReg bReg : MemRegion} {loc : LiveLocMap}
    {slices : List (ValueId × Nat × Nat)} {tasks remTasks : List DecodedTask}
    {parentReg : MemRegion} {st stEnd : ProgState}
    (hSlBnd : ∀ s ∈ slices, s.2.1 + s.2.2 ≤ totalM)
    (hMs : validateMatmulSlices info out0 tot heads k n totalM scaleBits aReg bReg loc tid slices tasks true =
      .ok (parentReg, nextTid, remTasks))
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd) :
    ∃ st', runTasksFrom hwx info tot nextTid remTasks st' = .ok stEnd ∧ st'.outputs = st.outputs := by
  unfold validateMatmulSlices at hMs
  cases slices with
  | nil => cases hMs
  | cons sl0 restSl =>
    rcases sl0 with ⟨s0Id, sm0, smi⟩
    cases tasks with
    | nil => cases hMs
    | cons task0 restTasks =>
      dsimp only at hMs; revert hMs
      refine eguard_cps fun hm00 => ebind_drop fun _ => eguard_cps fun hCls =>
        ebind_cps fun ⟨dst0, stages0⟩ hp0 => eguard_cps fun hDma0 =>
        eite_true_cps rfl (eguard_cps fun hNoOut0 => eguard_cps fun hSt0 =>
        ebind2_drop fun _ _ => ebind_cps fun ⟨nt, rt⟩ hRest hPure => ?_)
      cases hPure
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm00 hDma0 hSt0
      rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
      have hBase64 := validateDagNeMatmulRaw_base64 hp0
      have hNoOut' : ∀ sp, dst0.target ≠ .outputSurf out0.sect.addr sp :=
        fun sp => noOut_of_guard hNoOut0 out0.sect.addr sp
      have hSl0 := stepNeMatmul_slice_clean (stepTask_neMatmul hSt1 hCls) hp0
        (by rw [← hm00]; exact hSlBnd (s0Id, sm0, smi) List.mem_cons_self)
        hDma0.1 rfl (by simp) hBase64 hSt0.1 hSt0.2
      have hEq1 : st1.outputs = st.outputs := hSl0.2.2.2.1 hNoOut'
      rcases validateMatmulSlicesRest_forbidOut hBase64 hNoOut'
        (fun s hs => hSlBnd s (List.mem_cons_of_mem _ hs)) hRest hRun1 with ⟨st2, hRun2, hEq2⟩
      exact ⟨st2, hRun2, hEq2.trans hEq1⟩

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
            · exact ⟨(sOutId, expM0, mi), List.mem_cons_self, Nat.le_of_not_lt hlt, hx⟩)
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

-- ============================================================================
-- 2. Per-Branch Helpers for `validateDagStepsWithCont_forbidOutputSurf`
-- ============================================================================

private theorem step_forbidOut {α : Type} {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot nodeIdx tid : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α} {r : α} {P : Prop}
    {nd : DagAneNode} {restNds : List DagAneNode} {tasks : List DecodedTask}
    {loc : LiveLocMap} {st stEnd : ProgState} {errMsg : String}
    (hVal : (match tasks with
      | task :: restTasks => do
        let loc' ← validateDagStep hwx info out0 tot lastUse nodeIdx tid nd task loc true
        validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) (tid + 1) restNds restTasks loc' true
      | [] => .error errMsg) = .ok r)
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd)
    (hRec : ∀ loc' restTasks st1,
      validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) (tid + 1) restNds restTasks loc' true = .ok r →
      runTasksFrom hwx info tot (tid + 1) restTasks st1 = .ok stEnd →
      st1.outputs = st.outputs → P) : P := by
  cases tasks with
  | nil => cases hVal
  | cons task restTasks =>
    revert hVal; refine ebind_cps fun loc' hStepVal hNext => ?_
    rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
    exact hRec loc' restTasks st1 hNext hRun1 (validateDagStep_forbidOut hSt1 hStepVal)

private theorem sokFinish_forbidOut {α : Type} {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot nodeIdx tid afterConvId : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α} {r : α} {P : Prop}
    {outId : ValueId} {outDims : TensorDims} {restNds : List DagAneNode}
    {slices : List (MemRegion × TensorDims × Nat)} {afterConvTasks : List DecodedTask}
    {loc : LiveLocMap} {st st1 stEnd : ProgState}
    (hVal : (match (do
        let parentReg ← checkSokZeroCopy outDims tid slices
        validateDagStepsWithCont hwx info out0 tot lastUse finish
          (nodeIdx + 1) afterConvId restNds afterConvTasks
          ((outId, parentReg, outDims, true) :: loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx) true) with
      | Except.ok r => Except.ok r
      | Except.error _ => do
        let (parentReg, afterJoinId, afterJoinTasks) ←
          validateSokMatCopies info out0 (loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx)
            outDims slices afterConvId afterConvTasks true
        validateDagStepsWithCont hwx info out0 tot lastUse finish
          (nodeIdx + 1) afterJoinId restNds afterJoinTasks
          ((outId, parentReg, outDims, true) :: loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx) true) = .ok r)
    (hRun1 : runTasksFrom hwx info tot afterConvId afterConvTasks st1 = .ok stEnd)
    (hEq1 : st1.outputs = st.outputs)
    (hRec : ∀ nextTid remTasks loc' st',
      validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) nextTid restNds remTasks loc' true = .ok r →
      runTasksFrom hwx info tot nextTid remTasks st' = .ok stEnd →
      st'.outputs = st.outputs → P) : P := by
  revert hVal; refine ematch_ok_or (ebind_drop fun parentReg hNext =>
    hRec afterConvId afterConvTasks _ st1 hNext hRun1 hEq1)
    (ebind_cps fun ⟨parentReg, afterJoinId, afterJoinTasks⟩ hMat hNext => ?_)
  rcases validateSokMatCopies_forbidOut hMat hRun1 with ⟨st3, hRun3, hEq3⟩
  exact hRec afterJoinId afterJoinTasks _ st3 hNext hRun3 (hEq3.trans hEq1)

private theorem matHw_forbidOut {α : Type} {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot nodeIdx tid axis : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α} {r : α} {P : Prop}
    {inIds : List ValueId} {outId : ValueId} {inDims : List TensorDims} {outDims : TensorDims}
    {restNds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st stEnd : ProgState}
    (hMV : (do
      let (parentReg, nextTaskId, restTasks) ←
        validateDagMatHwConcat info out0 loc inIds inDims outDims axis tid tasks
      if true then
        guardOk (match parentReg.target with | .outputSurf _ _ => false | _ => true)
          s!"DAG validator (task {tid}): hwConcat output surface destination forbidden in this context"
      let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
      validateDagStepsWithCont hwx info out0 tot lastUse finish
        (nodeIdx + 1) nextTaskId restNds restTasks ((outId, parentReg, outDims, true) :: pruned) true) = .ok r)
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd)
    (hRec : ∀ nextTid remTasks loc' st',
      validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) nextTid restNds remTasks loc' true = .ok r →
      runTasksFrom hwx info tot nextTid remTasks st' = .ok stEnd →
      st'.outputs = st.outputs → P) : P := by
  revert hMV; refine ebind_cps fun ⟨parentReg, nextTid, restTasks⟩ hMat =>
    eite_true_cps rfl (eguard_cps fun hNoOut hNext => ?_)
  rcases validateDagMatHwConcat_forbidOut (fun sp => noOut_of_guard hNoOut out0.sect.addr sp) hMat hRun with
    ⟨st2, hRun2, hEq2⟩
  exact hRec nextTid restTasks _ st2 hNext hRun2 hEq2

private theorem branch_cSlice_forbidOut {α : Type} {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot nodeIdx tid cStart : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α} {r : α} {P : Prop}
    {inId outId : ValueId} {inDims outDims : TensorDims}
    {restNds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st stEnd : ProgState}
    (hVal : validateDagStepsWithCont hwx info out0 tot lastUse finish nodeIdx tid
      (.cSlice inId outId inDims outDims cStart :: restNds) tasks loc true = .ok r)
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd)
    (hRec : ∀ nextTid remTasks loc' st',
      validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) nextTid restNds remTasks loc' true = .ok r →
      runTasksFrom hwx info tot nextTid remTasks st' = .ok stEnd →
      st'.outputs = st.outputs → P) : P := by
  unfold validateDagStepsWithCont at hVal; dsimp only at hVal; revert hVal
  refine ematch_ok_or (ebind2_drop fun _ _ hMat => ?_)
    (ebind_drop fun _ hNext => hRec tid tasks _ st hNext hRun rfl)
  cases tasks with
  | nil => cases hMat
  | cons task restTasks =>
    revert hMat; refine ebind_cps fun ⟨dst, stages⟩ hp =>
      eite_true_cps rfl (eguard_cps fun hNoOut => ebind2_drop fun _ _ hNext => ?_)
    rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
    exact hRec (tid + 1) restTasks _ st1 hNext hRun1
      ((stepTask_validateDagViewCopy hSt1 hp).2.1 (fun sp => noOut_of_guard hNoOut out0.sect.addr sp))

private theorem branch_cConcat_forbidOut {α : Type} {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot nodeIdx tid : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α} {r : α} {P : Prop}
    {inIds : List ValueId} {outId : ValueId} {inDims : List TensorDims} {outDims : TensorDims}
    {restNds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st stEnd : ProgState}
    (hVal : validateDagStepsWithCont hwx info out0 tot lastUse finish nodeIdx tid
      (.cConcat inIds outId inDims outDims :: restNds) tasks loc true = .ok r)
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd)
    (hRec : ∀ nextTid remTasks loc' st',
      validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) nextTid restNds remTasks loc' true = .ok r →
      runTasksFrom hwx info tot nextTid remTasks st' = .ok stEnd →
      st'.outputs = st.outputs → P) : P := by
  unfold validateDagStepsWithCont at hVal; dsimp only at hVal; revert hVal
  refine ematch_ok_or (ebind_drop fun _ hNext => hRec tid tasks _ st hNext hRun rfl)
    (ebind_cps fun ⟨parentReg, nextTid, restTasks⟩ hMat =>
      eite_true_cps rfl (eguard_cps fun hNoOut hNext => ?_))
  rcases validateDagMatCConcat_forbidOut (fun sp => noOut_of_guard hNoOut out0.sect.addr sp) hMat hRun with
    ⟨st2, hRun2, hEq2⟩
  exact hRec nextTid restTasks _ st2 hNext hRun2 hEq2

private theorem branch_hwConcat_forbidOut {α : Type} {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot nodeIdx tid axis : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α} {r : α} {P : Prop}
    {inIds : List ValueId} {outId : ValueId} {inDims : List TensorDims} {outDims : TensorDims}
    {restNds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st stEnd : ProgState}
    (hVal : validateDagStepsWithCont hwx info out0 tot lastUse finish nodeIdx tid
      (.hwConcat inIds outId inDims outDims axis :: restNds) tasks loc true = .ok r)
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd)
    (hRec : ∀ nextTid remTasks loc' st',
      validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) nextTid restNds remTasks loc' true = .ok r →
      runTasksFrom hwx info tot nextTid remTasks st' = .ok stEnd →
      st'.outputs = st.outputs → P) : P := by
  unfold validateDagStepsWithCont at hVal; dsimp only at hVal
  cases hAx3 : (axis == 3)
  · revert hVal; exact eite_false_cps hAx3 fun hMV => matHw_forbidOut hMV hRun hRec
  · revert hVal; exact eite_true_cps hAx3 (ematch_ok_or
      (ebind_drop fun _ hNext => hRec tid tasks _ st hNext hRun rfl)
      (fun hMV => matHw_forbidOut hMV hRun hRec))

private theorem branch_transpose_forbidOut {α : Type} {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot nodeIdx tid : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α} {r : α} {P : Prop}
    {inId outId : ValueId} {inDims outDims : TensorDims} {perm : Array Nat}
    {restNds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st stEnd : ProgState}
    (hVal : validateDagStepsWithCont hwx info out0 tot lastUse finish nodeIdx tid
      (.transpose inId outId inDims outDims perm :: restNds) tasks loc true = .ok r)
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd)
    (hRec : ∀ nextTid remTasks loc' st',
      validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) nextTid restNds remTasks loc' true = .ok r →
      runTasksFrom hwx info tot nextTid remTasks st' = .ok stEnd →
      st'.outputs = st.outputs → P) : P := by
  unfold validateDagStepsWithCont at hVal; dsimp only at hVal
  cases tasks with
  | nil => cases hVal
  | cons task restTasks =>
    revert hVal; refine ebind4_drop fun _ _ _ _ => eguard_cps fun hCls =>
      ebind_cps fun ⟨dst, stages⟩ hp => eite_true_cps rfl
      (eguard_cps fun hNoOut => ebind2_drop fun _ _ hNext => ?_)
    rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
    exact hRec (tid + 1) restTasks _ st1 hNext hRun1
      ((stepTranspose_outWriteStep (stepTask_neView hSt1 hCls) hp).2.1
        (fun sp => noOut_of_guard hNoOut out0.sect.addr sp))

private theorem branch_neConv_dense_forbidOut {α : Type} {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot nodeIdx tid kh kw sy sx pt pl : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α} {r : α} {P : Prop}
    {inId outId : ValueId} {inDims outDims : TensorDims}
    {weights : Array UInt16} {bias? : Option (Array UInt16)} {act : ConvActDesc}
    {restNds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st stEnd : ProgState}
    (hVal : validateDagStepsWithCont hwx info out0 tot lastUse finish nodeIdx tid
      (.neConv inId outId inDims outDims kh kw sy sx pt pl false weights bias? act 1 1 false :: restNds) tasks loc true = .ok r)
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd)
    (hRec : ∀ nextTid remTasks loc' st',
      validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) nextTid restNds remTasks loc' true = .ok r →
      runTasksFrom hwx info tot nextTid remTasks st' = .ok stEnd →
      st'.outputs = st.outputs → P) : P := by
  unfold validateDagStepsWithCont at hVal; dsimp only at hVal
  cases tasks with
  | nil => cases hVal
  | cons task0 rest0 =>
    dsimp only at hVal; revert hVal
    refine ebind_drop fun _ => ebind_drop fun ⟨_, _, _, dc0, _, _⟩ hBranch => ?_
    cases hdc : (dc0 == outDims.c)
    · revert hBranch; refine eite_false_cps hdc (ebind2_drop fun _ _ =>
        ebind_cps fun ⟨slices, afterConvId, afterConvTasks⟩ hSok hTail => ?_)
      dsimp only at hTail
      rcases collectSokConvSlices_forbidOut hSok hRun with ⟨st1, hRun1, hEq1⟩
      exact sokFinish_forbidOut hTail hRun1 hEq1 hRec
    · revert hBranch; refine eite_true_cps hdc (ebind_cps fun loc' hStepVal hNext => ?_)
      rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
      exact hRec (tid + 1) rest0 loc' st1 hNext hRun1 (validateDagStep_forbidOut hSt1 hStepVal)

private theorem sokQuantTail_forbidOut {α : Type} {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot nodeIdx tid kh kw pt pl : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α} {r : α} {P : Prop}
    {outId : ValueId} {inDims outDims : TensorDims}
    {qWeights : QuantConvWeights} {bias? : Option (Array UInt16)} {forcedBShift? : Option Nat}
    {act : ConvActDesc} {srcReg : MemRegion}
    {restNds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st stEnd : ProgState}
    (hVal : (do
      let cs ←
        collectSokQuantConvSlices hwx info out0 tot inDims outDims kh kw pt pl
          qWeights bias? forcedBShift? act srcReg loc 0 tid tasks [] [] true
      match (do
          let parentReg ← checkSokZeroCopy outDims tid cs.1
          validateDagStepsWithCont hwx info out0 tot lastUse finish
            (nodeIdx + 1) cs.2.1 restNds cs.2.2
            ((outId, parentReg, outDims, true) :: loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx) true) with
      | Except.ok r => Except.ok r
      | Except.error _ => do
        let mj ←
          validateSokMatCopies info out0 (loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx)
            outDims cs.1 cs.2.1 cs.2.2 true
        validateDagStepsWithCont hwx info out0 tot lastUse finish
          (nodeIdx + 1) mj.2.1 restNds mj.2.2
          ((outId, mj.1, outDims, true) :: loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx) true) = .ok r)
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd)
    (hRec : ∀ nextTid remTasks loc' st',
      validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) nextTid restNds remTasks loc' true = .ok r →
      runTasksFrom hwx info tot nextTid remTasks st' = .ok stEnd →
      st'.outputs = st.outputs → P) : P := by
  revert hVal; refine ebind_cps fun ⟨slices, afterConvId, afterConvTasks⟩ hSok hTail => ?_
  dsimp only at hTail
  rcases collectSokQuantConvSlices_forbidOut hSok hRun with ⟨st1, hRun1, hEq1⟩
  exact sokFinish_forbidOut hTail hRun1 hEq1 hRec

private theorem branch_neConvQuant_forbidOut {α : Type} {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot nodeIdx tid kh kw pt pl : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α} {r : α} {P : Prop}
    {inId outId : ValueId} {inDims outDims : TensorDims}
    {qWeights : QuantConvWeights} {bias? : Option (Array UInt16)} {act : ConvActDesc}
    {restNds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st stEnd : ProgState}
    (hVal : validateDagStepsWithCont hwx info out0 tot lastUse finish nodeIdx tid
      (.neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act :: restNds) tasks loc true = .ok r)
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd)
    (hRec : ∀ nextTid remTasks loc' st',
      validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) nextTid restNds remTasks loc' true = .ok r →
      runTasksFrom hwx info tot nextTid remTasks st' = .ok stEnd →
      st'.outputs = st.outputs → P) : P := by
  unfold validateDagStepsWithCont at hVal; dsimp only at hVal
  cases tasks with
  | nil => cases hVal
  | cons task0 rest0 =>
    dsimp only at hVal; revert hVal
    refine ebind_drop fun _ => ebind_drop fun ⟨_, _, _, dc0, _, _⟩ hBranch => ?_
    cases hdc : (dc0 == outDims.c)
    · revert hBranch; refine eite_false_cps hdc (ebind2_drop fun pSrc _ hQ => ?_)
      cases qWeights with
      | pal _ _ _ => dsimp only at hQ; exact ebind_drop (fun _ hT => sokQuantTail_forbidOut hT hRun hRec) hQ
      | int _ _ _ _ _ _ =>
        cases bias? with
        | none => dsimp only at hQ; exact ebind_drop (fun _ hT => sokQuantTail_forbidOut hT hRun hRec) hQ
        | some _ => dsimp only at hQ; exact ebind2_drop (fun _ _ hT => sokQuantTail_forbidOut hT hRun hRec) hQ
    · revert hBranch; refine eite_true_cps hdc (ebind_cps fun loc' hStepVal hNext => ?_)
      rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
      exact hRec (tid + 1) rest0 loc' st1 hNext hRun1 (validateDagStep_forbidOut hSt1 hStepVal)

private theorem branch_neMatmul_forbidOut {α : Type} {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot nodeIdx tid heads m k n m0 totalM : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α} {r : α} {P : Prop}
    {aId bId outId : ValueId} {scaleBits : UInt16}
    {restNds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st stEnd : ProgState}
    (hVal : validateDagStepsWithCont hwx info out0 tot lastUse finish nodeIdx tid
      (.neMatmul aId bId outId heads m k n m0 totalM scaleBits :: restNds) tasks loc true = .ok r)
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd)
    (hRec : ∀ nextNodeIdx nextTid remNds remTasks loc' st',
      remNds.length < (DagAneNode.neMatmul aId bId outId heads m k n m0 totalM scaleBits :: restNds).length →
      validateDagStepsWithCont hwx info out0 tot lastUse finish nextNodeIdx nextTid remNds remTasks loc' true = .ok r →
      runTasksFrom hwx info tot nextTid remTasks st' = .ok stEnd →
      st'.outputs = st.outputs → P) : P := by
  unfold validateDagStepsWithCont at hVal; dsimp only at hVal
  cases hSgl : (m == totalM && m0 == 0)
  · revert hVal; refine eite_false_cps hSgl fun hVal => ?_
    cases hSplit : splitMatmulSliceGroup aId bId heads k n totalM scaleBits 0 []
        (.neMatmul aId bId outId heads m k n m0 totalM scaleBits :: restNds) with
    | none => rw [hSplit] at hVal; cases hVal
    | some grp =>
      rcases grp with ⟨slices, joinOutId, remNds⟩
      rw [hSplit] at hVal; dsimp only at hVal
      have hlt : remNds.length < (DagAneNode.neMatmul aId bId outId heads m k n m0 totalM scaleBits :: restNds).length :=
        splitMatmulSliceGroup_lt aId bId heads k n totalM scaleBits hSplit
      revert hVal; refine ebind4_drop fun _ _ _ _ =>
        ebind_cps fun ⟨parentReg, nextTid, remTasks⟩ hMs hNext => ?_
      have hSlBnd : ∀ s ∈ slices, s.2.1 + s.2.2 ≤ totalM :=
        (splitMatmulSliceGroup_props (fun _ h => by cases h) (fun _ h => by omega) hSplit).1
      rcases validateMatmulSlices_forbidOut hSlBnd hMs hRun with ⟨st2, hRun2, hEq2⟩
      exact hRec (nodeIdx + slices.length + 1) nextTid remNds remTasks _ st2 hlt hNext hRun2 hEq2
  · revert hVal; refine eite_true_cps hSgl fun hVal => ?_
    exact step_forbidOut hVal hRun fun loc' restTasks st1 hNext hRun1 hEq1 =>
      hRec (nodeIdx + 1) (tid + 1) restNds restTasks loc' st1 (Nat.lt_succ_self _) hNext hRun1 hEq1

private theorem branch_reshape_forbidOut {α : Type} {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot nodeIdx tid : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α} {r : α} {P : Prop}
    {inId outId : ValueId} {inDims outDims : TensorDims} {applyNorm : Bool}
    {restNds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st stEnd : ProgState}
    (hVal : validateDagStepsWithCont hwx info out0 tot lastUse finish nodeIdx tid
      (.reshape inId outId inDims outDims applyNorm :: restNds) tasks loc true = .ok r)
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd)
    (hRec : ∀ nextTid remTasks loc' st',
      validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) nextTid restNds remTasks loc' true = .ok r →
      runTasksFrom hwx info tot nextTid remTasks st' = .ok stEnd →
      st'.outputs = st.outputs → P) : P := by
  unfold validateDagStepsWithCont at hVal; dsimp only at hVal; revert hVal
  exact ematch_ok_or (ebind_drop fun _ hNext => hRec tid tasks _ st hNext hRun rfl)
    (fun hSt => step_forbidOut hSt hRun fun loc' rt st1 hN hR hE => hRec (tid + 1) rt loc' st1 hN hR hE)

private theorem branch_slice4D_forbidOut {α : Type} {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot nodeIdx tid c0 h0 w0 cStep hStep' : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α} {r : α} {P : Prop}
    {inId outId : ValueId} {inDims outDims : TensorDims}
    {restNds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st stEnd : ProgState}
    (hVal : validateDagStepsWithCont hwx info out0 tot lastUse finish nodeIdx tid
      (.slice4D inId outId inDims outDims c0 h0 w0 cStep hStep' :: restNds) tasks loc true = .ok r)
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd)
    (hRec : ∀ nextTid remTasks loc' st',
      validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) nextTid restNds remTasks loc' true = .ok r →
      runTasksFrom hwx info tot nextTid remTasks st' = .ok stEnd →
      st'.outputs = st.outputs → P) : P := by
  unfold validateDagStepsWithCont at hVal; dsimp only at hVal; revert hVal
  exact ematch_ok_or (ebind_drop fun _ hNext => hRec tid tasks _ st hNext hRun rfl)
    (fun hSt => step_forbidOut hSt hRun fun loc' rt st1 hN hR hE => hRec (tid + 1) rt loc' st1 hN hR hE)

theorem validateDagStepsWithCont_forbidOutputSurf {α : Type} {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α} {r : α} {P : Prop} :
    ∀ {nds : List DagAneNode} {nodeIdx tid : Nat} {tasks : List DecodedTask} {loc : LiveLocMap}
      {st stEnd : ProgState},
      validateDagStepsWithCont hwx info out0 tot lastUse finish nodeIdx tid nds tasks loc true = .ok r →
      runTasksFrom hwx info tot tid tasks st = .ok stEnd →
      (∀ tid' rem' loc' st', finish tid' rem' loc' = .ok r →
        runTasksFrom hwx info tot tid' rem' st' = .ok stEnd → st'.outputs = st.outputs → P) →
      P := by
  intro nds
  induction hLen : nds.length using Nat.strongRecOn generalizing nds with
  | _ n ih =>
  intro nodeIdx tid tasks loc st stEnd hVal hRun hFin
  cases nds with
  | nil =>
    unfold validateDagStepsWithCont at hVal
    exact hFin tid tasks loc st hVal hRun rfl
  | cons nd restNds =>
    have hRec1 : ∀ nextTid remTasks loc' st',
        validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) nextTid restNds remTasks loc' true = .ok r →
        runTasksFrom hwx info tot nextTid remTasks st' = .ok stEnd →
        st'.outputs = st.outputs → P :=
      fun _ _ _ _ hNext hRun' hEq =>
        ih restNds.length (hLen ▸ Nat.lt_succ_self _) rfl hNext hRun'
          (fun tid' rem' loc' st' hf hr hEq' => hFin tid' rem' loc' st' hf hr (hEq'.trans hEq))
    match nd, hVal with
    | .cSlice .., hVal => exact branch_cSlice_forbidOut hVal hRun hRec1
    | .cConcat .., hVal => exact branch_cConcat_forbidOut hVal hRun hRec1
    | .hwConcat .., hVal => exact branch_hwConcat_forbidOut hVal hRun hRec1
    | .reshape .., hVal => exact branch_reshape_forbidOut hVal hRun hRec1
    | .transpose .., hVal => exact branch_transpose_forbidOut hVal hRun hRec1
    | .slice4D .., hVal => exact branch_slice4D_forbidOut hVal hRun hRec1
    | .neConv _ _ _ _ _ _ _ _ _ _ false _ _ _ 1 1 false, hVal =>
      exact branch_neConv_dense_forbidOut hVal hRun hRec1
    | .neConvQuant .., hVal => exact branch_neConvQuant_forbidOut hVal hRun hRec1
    | .neMatmul .., hVal =>
      exact branch_neMatmul_forbidOut hVal hRun fun _ _ remNds _ _ _ hlt hNext hRun' hEq =>
        ih remNds.length (hLen ▸ hlt) rfl hNext hRun'
          (fun tid' rem' loc' st' hf hr hEq' => hFin tid' rem' loc' st' hf hr (hEq'.trans hEq))
    | .matmulJoin .., hVal => unfold validateDagStepsWithCont at hVal; cases hVal
    | .unary .., hVal
    | .binary .., hVal
    | .pePool .., hVal
    | .nePool .., hVal
    | .peReduce .., hVal
    | .neChannelReduce .., hVal
    | .matmulTr .., hVal
    | .constAnchor .., hVal
    | .neConv _ _ _ _ _ _ _ _ _ _ true _ _ _ _ _ _, hVal
    | .neConv _ _ _ _ _ _ _ _ _ _ false _ _ _ 0 _ _, hVal
    | .neConv _ _ _ _ _ _ _ _ _ _ false _ _ _ (_ + 2) _ _, hVal
    | .neConv _ _ _ _ _ _ _ _ _ _ false _ _ _ 1 0 _, hVal
    | .neConv _ _ _ _ _ _ _ _ _ _ false _ _ _ 1 (_ + 2) _, hVal
    | .neConv _ _ _ _ _ _ _ _ _ _ false _ _ _ 1 1 true, hVal =>
      unfold validateDagStepsWithCont at hVal; dsimp only at hVal
      exact step_forbidOut hVal hRun fun loc' rt st1 hN hR hE => hRec1 (tid + 1) rt loc' st1 hN hR hE

end Vane.Proofs.Elf.OutputPadding
