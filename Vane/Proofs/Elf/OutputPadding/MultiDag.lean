module

public import Vane.Proofs.Elf.OutputPadding.Core
import all Vane.Backend.ValidateDag
import Vane.Proofs.Elf.OutputPadding.Pres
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

private theorem ereq_cps {α β : Type} {P : Prop} {o : Option α} {msg : String}
    {k : α → Except String β} {r : β}
    (cont : ∀ a, o = some a → k a = .ok r → P) : (requireSome o msg >>= k) = .ok r → P :=
  ebind_cps fun a ha hr => cont a (requireSome_ok ha) hr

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

private theorem eite_forbid_drop {β : Type} {P : Prop} {forbid : Bool}
    {g : Except String Unit} {k : Unit → Except String β} {r : β}
    (cont : k () = .ok r → P) :
    (if forbid = true then g >>= k else k ()) = .ok r → P := by
  intro h; cases forbid with
  | false => exact cont h
  | true => exact ebind_drop (fun u hu => by cases u; exact cont hu) h

private theorem eite_err_cps {β : Type} {P : Prop} {c : Bool} {e : String}
    {k : Unit → Except String β} {r : β}
    (cont : k () = .ok r → P) :
    (if c = true then (Except.error e : Except String Unit) >>= k else k ()) = .ok r → P := by
  intro h; cases c with
  | false => exact cont h
  | true => cases h

private theorem eite_prop_err_cps {β : Type} {P : Prop} {p : Prop} [Decidable p] {e : String}
    {k : Unit → Except String β} {r : β}
    (cont : k () = .ok r → P) :
    (if p then (Except.error e : Except String Unit) >>= k else k ()) = .ok r → P := by
  intro h; by_cases hp : p
  · rw [ite_eq_left hp] at h; cases h
  · rw [ite_eq_right hp] at h; exact cont h

private theorem stepTask_neView_m {hwx : ByteArray} {info : HwxInfo} {tot tid : Nat}
    {task : DecodedTask} {st st' : ProgState}
    (hStep : stepTask hwx info tot tid task st = .ok st')
    (hCls : (classifyTask task == .neView) = true) :
    stepNeView info task.writes st = .ok st' := by
  unfold stepTask at hStep; have ⟨_, hStep⟩ := except_ite_throw_ok hStep; rwa [taskKind_eq_of_beq hCls] at hStep

private theorem stepTask_neMatmul_m {hwx : ByteArray} {info : HwxInfo} {tot tid : Nat}
    {task : DecodedTask} {st st' : ProgState}
    (hStep : stepTask hwx info tot tid task st = .ok st')
    (hCls : (classifyTask task == .neMatmul) = true) :
    stepNeMatmul info tot tid task.writes st = .ok st' := by
  unfold stepTask at hStep; have ⟨_, hStep⟩ := except_ite_throw_ok hStep; rwa [taskKind_eq_of_beq hCls] at hStep

-- ============================================================================
-- 1. Core `LiveCleanPad` Helpers & Sub-Validator Lemmas
-- ============================================================================

private theorem validateDagStep_cleanPad {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {tot nodeIdx tid : Nat} {lastUse : ValueId → Nat} {nd : DagAneNode} {task : DecodedTask}
    {loc loc' : LiveLocMap} {forbid : Bool} {st st' : ProgState}
    (hStep : stepTask hwx info tot tid task st = .ok st')
    (hVal : validateDagStep hwx info out0 tot lastUse nodeIdx tid nd task loc forbid = .ok loc')
    (hLive : LiveCleanPad out0 loc st) :
    LiveCleanPad out0 loc' st' := by
  unfold validateDagStep at hVal; revert hVal
  refine ebind_drop fun _ => ebind_cps fun ⟨dst, stages⟩ hp =>
    eite_forbid_drop (ebind_cps fun _ hDisj => ebind_drop fun _ hPure => ?_)
  cases hPure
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

private theorem liveCleanPad_cons {out0 : ValidatedSurface} {loc : LiveLocMap}
    {outId : ValueId} {reg : MemRegion} {d : TensorDims} {norm : Bool} {st : ProgState}
    (hLive : LiveCleanPad out0 loc st)
    (hRv : RegionValid reg d) (hCl : CleanRowPadding out0 reg d st) :
    LiveCleanPad out0 ((outId, reg, d, norm) :: loc) st := by
  refine ⟨hLive.1, fun v r dr n hm => ?_⟩
  rcases List.mem_cons.mp hm with hEq | hTail
  · rcases Prod.mk.inj hEq with ⟨_, h1⟩
    rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, _⟩
    exact ⟨hRv, hCl⟩
  · exact hLive.2 v r dr n hTail

private theorem validateDagCSliceSubview_cleanPad {out0 : ValidatedSurface} {loc : LiveLocMap}
    {inId : ValueId} {inDims outDims : TensorDims} {cStart tid : Nat}
    {subReg : MemRegion} {srcNorm : Bool} {st : ProgState}
    (hOc : 0 < outDims.c) (hOh : 0 < outDims.h) (hOw : 0 < outDims.w)
    (hEqH : outDims.h = inDims.h) (hEqW : outDims.w = inDims.w) (hCSum : cStart + outDims.c ≤ inDims.c)
    (hLive : LiveCleanPad out0 loc st)
    (hSub : validateDagCSliceSubview loc inId inDims outDims cStart tid = .ok (subReg, srcNorm)) :
    RegionValid subReg outDims ∧ CleanRowPadding out0 subReg outDims st := by
  unfold validateDagCSliceSubview at hSub; revert hSub
  refine ereq_cps fun ⟨srcReg, srcD, sN⟩ hLook => eguard_cps fun hdEq =>
    ebind2_drop fun _ _ => eguard_cps fun hCanon hPure => ?_
  cases hPure
  have hDEq : srcD = inDims := of_decide_eq_true hdEq; subst hDEq
  rcases hLive.2 inId srcReg srcD srcNorm (lookupLoc_mem hLook) with ⟨hSrcRv, hSrcCl⟩
  have hSubBase64 : (srcReg.port.base + cStart * surfPlane srcD) % 64 = 0 := by
    have h1 := regionValid_base64 hSrcRv
    have h2 : (cStart * surfPlane srcD) % 64 = 0 := by rw [Nat.mul_mod, surfPlane_dvd64]; simp
    omega
  have hPlaneEq : surfPlane srcD = surfPlane outDims := by simp [surfPlane, surfRow, hEqH, hEqW]
  have hRowEq : surfRow srcD = surfRow outDims := by simp [surfRow, hEqW]
  have hSubRv : RegionValid { target := srcReg.target, port := { layout := .chw, base := srcReg.port.base + cStart * surfPlane srcD, chanStride := surfPlane srcD, rowStride := surfRow srcD } } outDims := by
    have hC := regionValid_canonChw srcReg.target (srcReg.port.base + cStart * surfPlane srcD) outDims hSubBase64 hOc hOh hOw
    simpa [hPlaneEq, hRowEq] using hC
  exact ⟨hSubRv, cleanRowPadding_cSlice hSrcCl hCanon hEqH hEqW hCSum⟩

private theorem validateDagZeroCopyCConcat_cleanPad {out0 : ValidatedSurface} {loc : LiveLocMap}
    {inIds : List ValueId} {inDims : List TensorDims} {outDims : TensorDims} {tid : Nat}
    {parentReg : MemRegion} {allNorm : Bool} {st : ProgState}
    (hOc : 0 < outDims.c) (hOh : 0 < outDims.h) (hOw : 0 < outDims.w)
    (hDsProps : ∀ d ∈ inDims, 0 < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w)
    (hSumC : cConcatSumC inDims = outDims.c)
    (hLive : LiveCleanPad out0 loc st)
    (hPar : validateDagZeroCopyCConcat loc inIds inDims outDims tid = .ok (parentReg, allNorm)) :
    RegionValid parentReg outDims ∧ CleanRowPadding out0 parentReg outDims st := by
  unfold validateDagZeroCopyCConcat at hPar
  cases inIds with
  | nil => cases hPar
  | cons v0 vs =>
    cases inDims with
    | nil => cases hPar
    | cons d0 ds =>
      dsimp only at hPar; revert hPar
      refine ereq_cps fun ⟨reg0, d0', n0⟩ hLook0 => ebind3_drop fun _ _ _ =>
        ebind_cps fun _ hSlices hPure => ?_
      cases hPure
      have hBase64 := regionValid_base64 (hLive.2 v0 reg0 d0' n0 (lookupLoc_mem hLook0)).1
      refine ⟨regionValid_canonChw reg0.target reg0.port.base outDims hBase64 hOc hOh hOw, ?_⟩
      intro sp ht _ y hy ch r xb hch hr hxbLo hxbHi hxbEv
      exact checkZeroCopyCConcatSlices_cleanPad hLive hDsProps hSlices sp ht y hy ch r xb
        (Nat.zero_le ch) (by simpa [hSumC] using hch) hr hxbLo hxbHi hxbEv

private theorem validateDagMatCConcat_cleanPad {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot tid nextTid : Nat} {loc : LiveLocMap}
    {inIds : List ValueId} {inDims : List TensorDims} {outDims : TensorDims}
    {tasks restTasks : List DecodedTask} {parentReg : MemRegion} {st stEnd : ProgState}
    (hOc : 0 < outDims.c) (hOh : 0 < outDims.h) (hOw : 0 < outDims.w)
    (hDsProps : ∀ d ∈ inDims, 0 < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w)
    (hSumC : cConcatSumC inDims = outDims.c)
    (hMat : validateDagMatCConcat info out0 loc inIds inDims outDims tid tasks = .ok (parentReg, nextTid, restTasks))
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd)
    (hLive : LiveCleanPad out0 loc st) :
    ∃ st2, runTasksFrom hwx info tot nextTid restTasks st2 = .ok stEnd ∧
      LiveCleanPad out0 loc st2 ∧ RegionValid parentReg outDims ∧ CleanRowPadding out0 parentReg outDims st2 := by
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
          ebind2_drop fun _ _ => eguard_cps fun hEq0 =>
          ebind_cps fun _ hDisj0 => ebind_drop fun _ =>
          ebind_cps fun ⟨nt, rt⟩ hRest hPure => ?_
        cases hPure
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
        exact ⟨st2, hRun2, hLive2, hParRv, hParCl⟩

private theorem validateDagZeroCopyWConcat_cleanPad {out0 : ValidatedSurface} {loc : LiveLocMap}
    {inIds : List ValueId} {inDims : List TensorDims} {outDims : TensorDims} {tid : Nat}
    {parentReg : MemRegion} {allNorm : Bool} {st : ProgState}
    (hOc : 0 < outDims.c) (hOh : 0 < outDims.h) (hOw : 0 < outDims.w)
    (hDsProps : ∀ d ∈ inDims, 0 < d.c ∧ 0 < d.h ∧ 0 < d.w ∧ d.c = outDims.c ∧ d.h = outDims.h)
    (hWAl : wConcatPrefixAligned 0 inDims = true)
    (hSumAx : hwConcatSumAxis 3 inDims = outDims.w)
    (hLive : LiveCleanPad out0 loc st)
    (hPar : validateDagZeroCopyWConcat loc inIds inDims outDims tid = .ok (parentReg, allNorm)) :
    RegionValid parentReg outDims ∧ CleanRowPadding out0 parentReg outDims st := by
  unfold validateDagZeroCopyWConcat at hPar
  cases inIds with
  | nil => cases hPar
  | cons v0 vs =>
    cases inDims with
    | nil => cases hPar
    | cons d0 ds =>
      dsimp only at hPar; revert hPar
      refine ereq_cps fun ⟨reg0, d0', n0⟩ hLook0 => ebind3_drop fun _ _ _ =>
        ebind_cps fun _ hSlices hPure => ?_
      cases hPure
      have hBase64 := regionValid_base64 (hLive.2 v0 reg0 d0' n0 (lookupLoc_mem hLook0)).1
      exact ⟨regionValid_canonChw reg0.target reg0.port.base outDims hBase64 hOc hOh hOw,
        checkZeroCopyWConcatSlices_lastClean hLive hBase64 (by simp)
          (fun x hx => by rcases hDsProps x hx with ⟨_, _, hw, hc, hh⟩; exact ⟨hw, hc, hh⟩)
          hWAl (by simpa using hSumAx) hSlices⟩

private theorem validateDagMatHwConcat_cleanPad {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot tid nextTid axis : Nat} {loc : LiveLocMap}
    {inIds : List ValueId} {inDims : List TensorDims} {outDims : TensorDims}
    {tasks restTasks : List DecodedTask} {parentReg : MemRegion} {st stEnd : ProgState}
    (hOc : 0 < outDims.c) (hOh : 0 < outDims.h) (hOw : 0 < outDims.w)
    (hAx23 : axis = 2 ∨ axis = 3) (hInGe2 : 2 ≤ inIds.length) (hLenEq : inIds.length = inDims.length)
    (hDsProps : ∀ d ∈ inDims, 0 < d.c ∧ 0 < d.h ∧ 0 < d.w ∧ d.c = outDims.c ∧
      (axis = 2 → d.w = outDims.w) ∧ (axis = 3 → d.h = outDims.h))
    (hSumAx : hwConcatSumAxis axis inDims = if axis = 2 then outDims.h else outDims.w)
    (hWAl : axis = 3 → wConcatPrefixAligned 0 inDims = true)
    (hMat : validateDagMatHwConcat info out0 loc inIds inDims outDims axis tid tasks = .ok (parentReg, nextTid, restTasks))
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd)
    (hLive : LiveCleanPad out0 loc st) :
    ∃ st2, runTasksFrom hwx info tot nextTid restTasks st2 = .ok stEnd ∧
      LiveCleanPad out0 loc st2 ∧ RegionValid parentReg outDims ∧ CleanRowPadding out0 parentReg outDims st2 := by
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
          ebind_cps fun ⟨dst0, stages0⟩ hp0 => ebind2_drop fun _ _ =>
          eguard_cps fun hEq0 => ebind_drop fun _ =>
          ebind_cps fun _ hDisj0 => ebind_drop fun _ =>
          ebind_cps fun ⟨nt, rt⟩ hRest hPure => ?_
        cases hPure
        rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
        have hStep0 := stepNeViewCopy_outWriteStep (stepTask_neView_m hSt1 hCls0) hp0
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
          exact ⟨st2, hRun2, hLive2, hParRv, hParCl⟩
        · simp only [show (3 == 2) = false by decide, Bool.false_eq_true, ↓reduceIte] at hRest
          change d0.w + hwConcatSumAxis 3 ds = outDims.w at hSumAx
          have hAl3 := hWAl rfl
          simp only [wConcatPrefixAligned, Bool.and_eq_true, Nat.zero_add] at hAl3
          have hdsNe : ds ≠ [] := by intro h; rw [h] at hLenEq; simp only [List.length_cons, List.length_nil] at hLenEq hInGe2; omega
          rcases validateDagMatHwConcatRest_w_cleanPad (regionValid_base64 hStep0.1) hdsNe
            (fun x hx => by rcases hDsProps x (List.mem_cons_of_mem _ hx) with ⟨_, _, hw, hc, _, hh⟩; exact ⟨hw, hc, hh rfl⟩)
            hAl3.2 hSumAx hRest hRun1 hLive1 with ⟨st2, hRun2, hLive2, hParCl⟩
          exact ⟨st2, hRun2, hLive2, hParRv, hParCl⟩

private theorem validateDagZeroCopyReshape_cleanPad {out0 : ValidatedSurface} {loc : LiveLocMap}
    {inId : ValueId} {inDims outDims : TensorDims} {applyNorm : Bool} {tid : Nat}
    {outReg : MemRegion} {srcNorm : Bool} {st : ProgState}
    (hOc : 0 < outDims.c) (hOh : 0 < outDims.h) (hOw : 0 < outDims.w) (hInHPos : 0 < inDims.h)
    (hLive : LiveCleanPad out0 loc st)
    (hOut : validateDagZeroCopyReshape loc inId inDims outDims applyNorm tid = .ok (outReg, srcNorm)) :
    RegionValid outReg outDims ∧ CleanRowPadding out0 outReg outDims st := by
  unfold validateDagZeroCopyReshape at hOut; revert hOut
  refine ereq_cps fun ⟨srcReg, srcD, sN⟩ hLook => eguard_cps fun hdEq =>
    ebind3_drop fun _ _ _ => eguard_cps fun hWCH => eguard_cps fun hCanon hPure => ?_
  cases hPure
  have hDEq : srcD = inDims := of_decide_eq_true hdEq
  rw [hDEq] at hLook
  simp only [Bool.and_eq_true, beq_iff_eq] at hWCH
  rcases hLive.2 inId srcReg inDims srcNorm (lookupLoc_mem hLook) with ⟨hSrcRv, hSrcCl⟩
  exact ⟨regionValid_canonChw srcReg.target srcReg.port.base outDims (regionValid_base64 hSrcRv) hOc hOh hOw,
    cleanRowPadding_zeroCopyReshape hSrcCl hCanon hInHPos hWCH.1 hWCH.2⟩

private theorem validateDagHSliceSubview_cleanPad {out0 : ValidatedSurface} {loc : LiveLocMap}
    {inId : ValueId} {inDims outDims : TensorDims} {c0 h0 w0 cStep hStep' tid : Nat}
    {subReg : MemRegion} {srcNorm : Bool} {st : ProgState}
    (hOc : 0 < outDims.c) (hOh : 0 < outDims.h) (hOw : 0 < outDims.w)
    (hHLt : h0 + (outDims.h - 1) * hStep' < inDims.h)
    (hLive : LiveCleanPad out0 loc st)
    (hSub : validateDagHSliceSubview loc inId inDims outDims c0 h0 w0 cStep hStep' tid = .ok (subReg, srcNorm)) :
    RegionValid subReg outDims ∧ CleanRowPadding out0 subReg outDims st := by
  unfold validateDagHSliceSubview at hSub; revert hSub
  refine ereq_cps fun ⟨srcReg, srcD, sN⟩ hLook => eguard_cps fun hdEq =>
    eguard_cps fun hHCond => ebind2_drop fun _ _ => eguard_cps fun hCanon hPure => ?_
  cases hPure
  have hDEq : srcD = inDims := of_decide_eq_true hdEq; subst hDEq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hHCond
  rcases hHCond with ⟨⟨⟨⟨⟨⟨hInC1, hOutC1⟩, _⟩, _⟩, hW⟩, hHStep1⟩, _⟩
  rcases hLive.2 inId srcReg srcD srcNorm (lookupLoc_mem hLook) with ⟨hSrcRv, hSrcCl⟩
  have hSubBase64 : (srcReg.port.base + h0 * surfRow srcD) % 64 = 0 := by
    have h1 := regionValid_base64 hSrcRv
    have h2 : (h0 * surfRow srcD) % 64 = 0 := by rw [Nat.mul_mod, surfRow_dvd64]; simp
    omega
  have hHLe : h0 + outDims.h ≤ srcD.h := by rw [hHStep1, Nat.mul_one] at hHLt; omega
  exact ⟨regionValid_canonChw srcReg.target (srcReg.port.base + h0 * surfRow srcD) outDims hSubBase64 hOc hOh hOw,
    cleanRowPadding_hSlice hSrcCl hCanon hInC1 hOutC1 hW hHLe⟩

private theorem validateSokMatCopies_cleanPad {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot tid afterJoinId : Nat} {baseLoc : LiveLocMap} {outDims : TensorDims}
    {slices : List (MemRegion × TensorDims × Nat)} {tasks afterJoinTasks : List DecodedTask}
    {parentReg : MemRegion} {forbid : Bool} {st1 stEnd : ProgState}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hChain : SokSliceChain outDims 0 outDims.c slices)
    (hMat : validateSokMatCopies info out0 baseLoc outDims slices tid tasks forbid =
      .ok (parentReg, afterJoinId, afterJoinTasks))
    (hRun1 : runTasksFrom hwx info tot tid tasks st1 = .ok stEnd)
    (hBaseLive1 : LiveCleanPad out0 baseLoc st1) :
    ∃ st3, runTasksFrom hwx info tot afterJoinId afterJoinTasks st3 = .ok stEnd ∧
      LiveCleanPad out0 baseLoc st3 ∧ RegionValid parentReg outDims ∧ CleanRowPadding out0 parentReg outDims st3 := by
  unfold validateSokMatCopies at hMat
  cases slices with
  | nil => cases hMat
  | cons sl0 restSl =>
    rcases sl0 with ⟨srcReg0, d0, c0⟩
    cases tasks with
    | nil => cases hMat
    | cons t0 rt0 =>
      dsimp only at hMat
      rcases hChain with ⟨rfl, hd0H, hd0W, hRestCh⟩
      revert hMat
      refine ebind_drop fun _ => ebind_cps fun ⟨dst0, stages0⟩ hp0 =>
        eite_forbid_drop (ebind2_drop fun _ _ => eguard_cps fun hEq0 =>
        ebind_cps fun _ hDisj0 => ebind_drop fun _ =>
        ebind_cps fun ⟨nt, rt⟩ hRest hPure => ?_)
      cases hPure
      rcases ex_stepTask_split hRun1 with ⟨st2, hSt2, hRun2⟩
      have hStep0 := stepTask_validateDagViewCopy hSt2 hp0
      have hBaseLive2 : LiveCleanPad out0 baseLoc st2 := by
        refine ⟨outSingle_of_outWriteStep hStep0 hBaseLive1.1, fun v' rg' dr' n' hm => ?_⟩
        rcases hBaseLive1.2 v' rg' dr' n' hm with ⟨hRv, hCl⟩
        exact ⟨hRv, cleanRowPadding_of_outWriteStep_disjoint hStep0 hBaseLive1.1 hRv hCl
          (checkDisjointAll_elim hDisj0 v' rg' dr' n' (List.mem_append_right _ hm))⟩
      have hPrev1 := cleanRowPadding_cPrefix_step (cOff := 0) hBaseLive1.1 hStep0
        (by simpa using hEq0) hd0H hd0W (fun _ _ _ _ _ _ _ hlt => by omega)
      simp only [Nat.zero_add] at hPrev1
      rcases validateSokMatCopiesRest_cleanPad (by simpa using hRestCh) hRest hRun2 hBaseLive2 hPrev1 with
        ⟨st3, hRun3, hBaseLive3, hParCl⟩
      have hParRv := regionValid_canonChw dst0.target dst0.port.base outDims (regionValid_base64 hStep0.1)
        hOutPos.1 hOutPos.2.1 hOutPos.2.2
      exact ⟨st3, hRun3, hBaseLive3, hParRv, hParCl⟩

private theorem validateMatmulSlices_cleanPad {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot heads k n totalM tid nextTid : Nat} {scaleBits : UInt16}
    {aReg bReg : MemRegion} {loc : LiveLocMap}
    {slices : List (ValueId × Nat × Nat)} {tasks remTasks : List DecodedTask}
    {parentReg : MemRegion} {forbid : Bool} {st stEnd : ProgState}
    (hHPos : 0 < heads) (hTotMPos : 0 < totalM) (hNPos : 0 < n)
    (hSlBnd : ∀ s ∈ slices, s.2.1 + s.2.2 ≤ totalM)
    (hSlCov : ∀ m, m < totalM → ∃ s ∈ slices, s.2.1 ≤ m ∧ m < s.2.1 + s.2.2)
    (hMs : validateMatmulSlices info out0 tot heads k n totalM scaleBits aReg bReg loc tid slices tasks forbid =
      .ok (parentReg, nextTid, remTasks))
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd)
    (hLive : LiveCleanPad out0 loc st) :
    ∃ st2, runTasksFrom hwx info tot nextTid remTasks st2 = .ok stEnd ∧
      LiveCleanPad out0 loc st2 ∧
      RegionValid parentReg { c := heads * totalM, h := 1, w := n } ∧
      CleanRowPadding out0 parentReg { c := heads * totalM, h := 1, w := n } st2 := by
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
        eite_forbid_drop (eguard_cps fun hSt0 => ebind_cps fun _ hDisjP =>
        ebind_drop fun _ => ebind_cps fun ⟨nt, rt⟩ hRest hPure => ?_)
      cases hPure
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm00 hDma0 hSt0
      rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
      have hBase64 := validateDagNeMatmulRaw_base64 hp0
      have hBnd0 : 0 + smi ≤ totalM := by rw [← hm00]; exact hSlBnd (s0Id, sm0, smi) List.mem_cons_self
      rcases stepNeMatmul_slice_clean (stepTask_neMatmul_m hSt1 hCls) hp0 hBnd0 hDma0.1 rfl (by simp)
        hBase64 hSt0.1 hSt0.2 with ⟨_, _, _, hNoOut0, hOut0⟩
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
      exact ⟨st2, hRun2, hLive2, hParRv, hParCl⟩

-- ============================================================================
-- 2. Per-Branch Helpers for `validateDagStepsWithCont_cleanPad`
-- ============================================================================

private theorem step_cleanPad {α : Type} {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot nodeIdx tid : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α} {r : α} {P : Prop} {forbid : Bool}
    {nd : DagAneNode} {restNds : List DagAneNode} {tasks : List DecodedTask}
    {loc : LiveLocMap} {st stEnd : ProgState} {errMsg : String}
    (hVal : (match tasks with
      | task :: restTasks => do
        let loc' ← validateDagStep hwx info out0 tot lastUse nodeIdx tid nd task loc forbid
        validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) (tid + 1) restNds restTasks loc' forbid
      | [] => .error errMsg) = .ok r)
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd)
    (hLive : LiveCleanPad out0 loc st)
    (hRec : ∀ loc' restTasks st1,
      validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) (tid + 1) restNds restTasks loc' forbid = .ok r →
      runTasksFrom hwx info tot (tid + 1) restTasks st1 = .ok stEnd →
      LiveCleanPad out0 loc' st1 → P) : P := by
  cases tasks with
  | nil => cases hVal
  | cons task restTasks =>
    revert hVal; refine ebind_cps fun loc' hStepVal hNext => ?_
    rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
    exact hRec loc' restTasks st1 hNext hRun1 (validateDagStep_cleanPad hSt1 hStepVal hLive)

private theorem sokFinish_cleanPad {α : Type} {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot nodeIdx tid afterConvId : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α} {r : α} {P : Prop} {forbid : Bool}
    {outId : ValueId} {outDims : TensorDims} {restNds : List DagAneNode}
    {slices : List (MemRegion × TensorDims × Nat)} {afterConvTasks : List DecodedTask}
    {loc sliceLoc' : LiveLocMap} {st1 stEnd : ProgState}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hLive1 : LiveCleanPad out0 (sliceLoc' ++ loc) st1)
    (hChain : SokSliceChain outDims 0 outDims.c slices)
    (hSlIn : ∀ sl ∈ slices, ∃ n, (0, sl.1, sl.2.1, n) ∈ sliceLoc')
    (hVal : (match (do
        let parentReg ← checkSokZeroCopy outDims tid slices
        validateDagStepsWithCont hwx info out0 tot lastUse finish
          (nodeIdx + 1) afterConvId restNds afterConvTasks
          ((outId, parentReg, outDims, true) :: loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx) forbid) with
      | Except.ok r => Except.ok r
      | Except.error _ => do
        let (parentReg, afterJoinId, afterJoinTasks) ←
          validateSokMatCopies info out0 (loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx)
            outDims slices afterConvId afterConvTasks forbid
        validateDagStepsWithCont hwx info out0 tot lastUse finish
          (nodeIdx + 1) afterJoinId restNds afterJoinTasks
          ((outId, parentReg, outDims, true) :: loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx) forbid) = .ok r)
    (hRun1 : runTasksFrom hwx info tot afterConvId afterConvTasks st1 = .ok stEnd)
    (hRec : ∀ nextTid remTasks loc' st',
      validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) nextTid restNds remTasks loc' forbid = .ok r →
      runTasksFrom hwx info tot nextTid remTasks st' = .ok stEnd →
      LiveCleanPad out0 loc' st' → P) : P := by
  have hBaseLive1 : LiveCleanPad out0 (loc.filter fun e => lastUse e.1 > nodeIdx) st1 :=
    ⟨hLive1.1, fun v rg dr n hm => hLive1.2 v rg dr n (List.mem_append_right _ (List.mem_filter.mp hm).1)⟩
  revert hVal; refine ematch_ok_or (ebind_cps fun parentReg hZc hNext => ?_)
    (ebind_cps fun ⟨parentReg, afterJoinId, afterJoinTasks⟩ hMat hNext => ?_)
  · have hSlLive1 : LiveCleanPad out0 sliceLoc' st1 :=
      ⟨hLive1.1, fun v rg dr n hm => hLive1.2 v rg dr n (List.mem_append_left _ hm)⟩
    rcases checkSokZeroCopy_cleanPad hOutPos hSlLive1
      (fun sl hsl => by rcases sokSliceChain_hw hChain sl hsl with ⟨hh, hw⟩; exact ⟨hh, hw, hSlIn sl hsl⟩)
      (fun ch hch => sokSliceChain_cov hChain ch (Nat.zero_le _) hch) hZc with ⟨hParRv, hParCl⟩
    exact hRec afterConvId afterConvTasks _ st1 hNext hRun1 (liveCleanPad_cons hBaseLive1 hParRv hParCl)
  · rcases validateSokMatCopies_cleanPad hOutPos hChain hMat hRun1 hBaseLive1 with
      ⟨st3, hRun3, hBaseLive3, hParRv, hParCl⟩
    exact hRec afterJoinId afterJoinTasks _ st3 hNext hRun3 (liveCleanPad_cons hBaseLive3 hParRv hParCl)

private theorem matHw_cleanPad {α : Type} {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot nodeIdx tid axis : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α} {r : α} {P : Prop} {forbid : Bool}
    {inIds : List ValueId} {outId : ValueId} {inDims : List TensorDims} {outDims : TensorDims}
    {restNds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st stEnd : ProgState}
    (hOc : 0 < outDims.c) (hOh : 0 < outDims.h) (hOw : 0 < outDims.w)
    (hAx23 : axis = 2 ∨ axis = 3) (hInGe2 : 2 ≤ inIds.length) (hLenEq : inIds.length = inDims.length)
    (hDsProps : ∀ d ∈ inDims, 0 < d.c ∧ 0 < d.h ∧ 0 < d.w ∧ d.c = outDims.c ∧
      (axis = 2 → d.w = outDims.w) ∧ (axis = 3 → d.h = outDims.h))
    (hSumAx : hwConcatSumAxis axis inDims = if axis = 2 then outDims.h else outDims.w)
    (hWAl : axis = 3 → wConcatPrefixAligned 0 inDims = true)
    (hMV : (do
      let (parentReg, nextTaskId, restTasks) ←
        validateDagMatHwConcat info out0 loc inIds inDims outDims axis tid tasks
      if forbid then
        guardOk (match parentReg.target with | .outputSurf _ _ => false | _ => true)
          s!"DAG validator (task {tid}): hwConcat output surface destination forbidden in this context"
      let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
      validateDagStepsWithCont hwx info out0 tot lastUse finish
        (nodeIdx + 1) nextTaskId restNds restTasks ((outId, parentReg, outDims, true) :: pruned) forbid) = .ok r)
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd)
    (hLive : LiveCleanPad out0 loc st)
    (hRec : ∀ nextTid remTasks loc' st',
      validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) nextTid restNds remTasks loc' forbid = .ok r →
      runTasksFrom hwx info tot nextTid remTasks st' = .ok stEnd →
      LiveCleanPad out0 loc' st' → P) : P := by
  revert hMV; refine ebind_cps fun ⟨parentReg, nextTid, restTasks⟩ hMat =>
    eite_forbid_drop fun hNext => ?_
  rcases validateDagMatHwConcat_cleanPad hOc hOh hOw hAx23 hInGe2 hLenEq hDsProps hSumAx hWAl hMat hRun hLive with
    ⟨st2, hRun2, hLive2, hParRv, hParCl⟩
  exact hRec nextTid restTasks _ st2 hNext hRun2
    (liveCleanPad_cons_prune (p := fun k => decide (lastUse k > nodeIdx)) hLive2 hParRv hParCl)

private theorem branch_cSlice_cleanPad {α : Type} {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot nodeIdx tid cStart : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α} {r : α} {P : Prop} {forbid : Bool}
    {env : List (ValueId × TensorDims)} {inId outId : ValueId} {inDims outDims : TensorDims}
    {restNds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st stEnd : ProgState}
    (hNdV : (DagAneNode.cSlice inId outId inDims outDims cStart).Valid env)
    (hVal : validateDagStepsWithCont hwx info out0 tot lastUse finish nodeIdx tid
      (.cSlice inId outId inDims outDims cStart :: restNds) tasks loc forbid = .ok r)
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd)
    (hLive : LiveCleanPad out0 loc st)
    (hRec : ∀ nextTid remTasks loc' st',
      validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) nextTid restNds remTasks loc' forbid = .ok r →
      runTasksFrom hwx info tot nextTid remTasks st' = .ok stEnd →
      LiveCleanPad out0 loc' st' → P) : P := by
  dsimp only [DagAneNode.Valid] at hNdV
  rcases hNdV with ⟨hOc, hOh, hOw, _, _, _, _, _, hEqH, hEqW, hCSum⟩
  unfold validateDagStepsWithCont at hVal; dsimp only at hVal; revert hVal
  refine ematch_ok_or (ebind2_drop fun _ _ hMat => ?_)
    (ebind_cps fun ⟨subReg, srcNorm⟩ hSub hNext => ?_)
  · cases tasks with
    | nil => cases hMat
    | cons task restTasks =>
      revert hMat; refine ebind_cps fun ⟨dst, stages⟩ hp =>
        eite_forbid_drop (ebind_cps fun _ hDisj => ebind_drop fun _ hNext => ?_)
      rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
      exact hRec (tid + 1) restTasks _ st1 hNext hRun1
        (liveCleanPad_after_step (outId := outId) (p := fun k => decide (lastUse k > nodeIdx)) (norm := true)
          hLive (stepTask_validateDagViewCopy hSt1 hp) hDisj)
  · rcases validateDagCSliceSubview_cleanPad hOc hOh hOw hEqH hEqW hCSum hLive hSub with ⟨hSubRv, hSubCl⟩
    exact hRec tid tasks _ st hNext hRun
      (liveCleanPad_cons_prune (p := fun k => decide (lastUse k > nodeIdx)) hLive hSubRv hSubCl)

private theorem branch_cConcat_cleanPad {α : Type} {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot nodeIdx tid : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α} {r : α} {P : Prop} {forbid : Bool}
    {env : List (ValueId × TensorDims)} {inIds : List ValueId} {outId : ValueId}
    {inDims : List TensorDims} {outDims : TensorDims}
    {restNds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st stEnd : ProgState}
    (hNdV : (DagAneNode.cConcat inIds outId inDims outDims).Valid env)
    (hVal : validateDagStepsWithCont hwx info out0 tot lastUse finish nodeIdx tid
      (.cConcat inIds outId inDims outDims :: restNds) tasks loc forbid = .ok r)
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd)
    (hLive : LiveCleanPad out0 loc st)
    (hRec : ∀ nextTid remTasks loc' st',
      validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) nextTid restNds remTasks loc' forbid = .ok r →
      runTasksFrom hwx info tot nextTid remTasks st' = .ok stEnd →
      LiveCleanPad out0 loc' st' → P) : P := by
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
  unfold validateDagStepsWithCont at hVal; dsimp only at hVal; revert hVal
  refine ematch_ok_or (ebind_cps fun ⟨parentReg, allNorm⟩ hPar hNext => ?_)
    (ebind_cps fun ⟨parentReg, nextTid, restTasks⟩ hMat => eite_forbid_drop fun hNext => ?_)
  · rcases validateDagZeroCopyCConcat_cleanPad hOc hOh hOw hDsProps hSumC hLive hPar with ⟨hParRv, hParCl⟩
    exact hRec tid tasks _ st hNext hRun
      (liveCleanPad_cons_prune (p := fun k => decide (lastUse k > nodeIdx)) hLive hParRv hParCl)
  · rcases validateDagMatCConcat_cleanPad hOc hOh hOw hDsProps hSumC hMat hRun hLive with
      ⟨st2, hRun2, hLive2, hParRv, hParCl⟩
    exact hRec nextTid restTasks _ st2 hNext hRun2
      (liveCleanPad_cons_prune (p := fun k => decide (lastUse k > nodeIdx)) hLive2 hParRv hParCl)

private theorem branch_hwConcat_cleanPad {α : Type} {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot nodeIdx tid axis : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α} {r : α} {P : Prop} {forbid : Bool}
    {env : List (ValueId × TensorDims)} {inIds : List ValueId} {outId : ValueId}
    {inDims : List TensorDims} {outDims : TensorDims}
    {restNds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st stEnd : ProgState}
    (hNdV : (DagAneNode.hwConcat inIds outId inDims outDims axis).Valid env)
    (hVal : validateDagStepsWithCont hwx info out0 tot lastUse finish nodeIdx tid
      (.hwConcat inIds outId inDims outDims axis :: restNds) tasks loc forbid = .ok r)
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd)
    (hLive : LiveCleanPad out0 loc st)
    (hRec : ∀ nextTid remTasks loc' st',
      validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) nextTid restNds remTasks loc' forbid = .ok r →
      runTasksFrom hwx info tot nextTid remTasks st' = .ok stEnd →
      LiveCleanPad out0 loc' st' → P) : P := by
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
  unfold validateDagStepsWithCont at hVal; dsimp only at hVal
  cases hAx3 : (axis == 3)
  · revert hVal; exact eite_false_cps hAx3 fun hMV =>
      matHw_cleanPad hOc hOh hOw hAx23 hInGe2 hLenEq hDsProps hSumAx hWAl hMV hRun hLive hRec
  · revert hVal; refine eite_true_cps hAx3 (ematch_ok_or
      (ebind_cps fun ⟨parentReg, allNorm⟩ hPar hNext => ?_)
      (fun hMV => matHw_cleanPad hOc hOh hOw hAx23 hInGe2 hLenEq hDsProps hSumAx hWAl hMV hRun hLive hRec))
    have hAxEq3 : axis = 3 := beq_iff_eq.mp hAx3; subst hAxEq3
    rcases validateDagZeroCopyWConcat_cleanPad hOc hOh hOw
      (fun d hd => by rcases hDsProps d hd with ⟨hc, hh, hw, hcd, _, hhd⟩; exact ⟨hc, hh, hw, hcd, hhd rfl⟩)
      (hWAl rfl) (by simpa using hSumAx) hLive hPar with ⟨hParRv, hParCl⟩
    exact hRec tid tasks _ st hNext hRun
      (liveCleanPad_cons_prune (p := fun k => decide (lastUse k > nodeIdx)) hLive hParRv hParCl)

private theorem branch_reshape_cleanPad {α : Type} {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot nodeIdx tid : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α} {r : α} {P : Prop} {forbid : Bool}
    {env : List (ValueId × TensorDims)} {inId outId : ValueId}
    {inDims outDims : TensorDims} {applyNorm : Bool}
    {restNds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st stEnd : ProgState}
    (hNdV : (DagAneNode.reshape inId outId inDims outDims applyNorm).Valid env)
    (hVal : validateDagStepsWithCont hwx info out0 tot lastUse finish nodeIdx tid
      (.reshape inId outId inDims outDims applyNorm :: restNds) tasks loc forbid = .ok r)
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd)
    (hLive : LiveCleanPad out0 loc st)
    (hRec : ∀ nextTid remTasks loc' st',
      validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) nextTid restNds remTasks loc' forbid = .ok r →
      runTasksFrom hwx info tot nextTid remTasks st' = .ok stEnd →
      LiveCleanPad out0 loc' st' → P) : P := by
  dsimp only [DagAneNode.Valid] at hNdV
  rcases hNdV with ⟨hOc, hOh, hOw, _, _, _, hInHPos, _, _⟩
  unfold validateDagStepsWithCont at hVal; dsimp only at hVal; revert hVal
  refine ematch_ok_or (ebind_cps fun ⟨outReg, srcNorm⟩ hOut hNext => ?_)
    (fun hSt => step_cleanPad hSt hRun hLive fun loc' rt st1 hN hR hL => hRec (tid + 1) rt loc' st1 hN hR hL)
  rcases validateDagZeroCopyReshape_cleanPad hOc hOh hOw hInHPos hLive hOut with ⟨hOutRv, hOutCl⟩
  exact hRec tid tasks _ st hNext hRun
    (liveCleanPad_cons_prune (p := fun k => decide (lastUse k > nodeIdx)) hLive hOutRv hOutCl)

private theorem branch_transpose_cleanPad {α : Type} {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot nodeIdx tid : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α} {r : α} {P : Prop} {forbid : Bool}
    {inId outId : ValueId} {inDims outDims : TensorDims} {perm : Array Nat}
    {restNds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st stEnd : ProgState}
    (hVal : validateDagStepsWithCont hwx info out0 tot lastUse finish nodeIdx tid
      (.transpose inId outId inDims outDims perm :: restNds) tasks loc forbid = .ok r)
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd)
    (hLive : LiveCleanPad out0 loc st)
    (hRec : ∀ nextTid remTasks loc' st',
      validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) nextTid restNds remTasks loc' forbid = .ok r →
      runTasksFrom hwx info tot nextTid remTasks st' = .ok stEnd →
      LiveCleanPad out0 loc' st' → P) : P := by
  unfold validateDagStepsWithCont at hVal; dsimp only at hVal
  cases tasks with
  | nil => cases hVal
  | cons task restTasks =>
    revert hVal; refine ebind4_drop fun _ _ _ _ => eguard_cps fun hCls =>
      ebind_cps fun ⟨dst, stages⟩ hp => eite_forbid_drop
      (ebind_cps fun _ hDisj => ebind_drop fun _ hNext => ?_)
    rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
    exact hRec (tid + 1) restTasks _ st1 hNext hRun1
      (liveCleanPad_after_stridedStep (p := fun k => decide (lastUse k > nodeIdx)) (outId := outId) (norm := true)
        hLive (stepTranspose_outWriteStep (stepTask_neView_m hSt1 hCls) hp) hDisj)

private theorem branch_slice4D_cleanPad {α : Type} {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot nodeIdx tid c0 h0 w0 cStep hStep' : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α} {r : α} {P : Prop} {forbid : Bool}
    {env : List (ValueId × TensorDims)} {inId outId : ValueId} {inDims outDims : TensorDims}
    {restNds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st stEnd : ProgState}
    (hNdV : (DagAneNode.slice4D inId outId inDims outDims c0 h0 w0 cStep hStep').Valid env)
    (hVal : validateDagStepsWithCont hwx info out0 tot lastUse finish nodeIdx tid
      (.slice4D inId outId inDims outDims c0 h0 w0 cStep hStep' :: restNds) tasks loc forbid = .ok r)
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd)
    (hLive : LiveCleanPad out0 loc st)
    (hRec : ∀ nextTid remTasks loc' st',
      validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) nextTid restNds remTasks loc' forbid = .ok r →
      runTasksFrom hwx info tot nextTid remTasks st' = .ok stEnd →
      LiveCleanPad out0 loc' st' → P) : P := by
  dsimp only [DagAneNode.Valid] at hNdV
  rcases hNdV with ⟨hOc, hOh, hOw, _, _, _, _, _, _, _, _, _, _, _, hHLt, _⟩
  unfold validateDagStepsWithCont at hVal; dsimp only at hVal; revert hVal
  refine ematch_ok_or (ebind_cps fun ⟨subReg, srcNorm⟩ hSub hNext => ?_)
    (fun hSt => step_cleanPad hSt hRun hLive fun loc' rt st1 hN hR hL => hRec (tid + 1) rt loc' st1 hN hR hL)
  rcases validateDagHSliceSubview_cleanPad hOc hOh hOw hHLt hLive hSub with ⟨hSubRv, hSubCl⟩
  exact hRec tid tasks _ st hNext hRun
    (liveCleanPad_cons_prune (p := fun k => decide (lastUse k > nodeIdx)) hLive hSubRv hSubCl)

private theorem branch_neConv_dense_cleanPad {α : Type} {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot nodeIdx tid kh kw sy sx pt pl : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α} {r : α} {P : Prop} {forbid : Bool}
    {env : List (ValueId × TensorDims)} {inId outId : ValueId} {inDims outDims : TensorDims}
    {weights : Array UInt16} {bias? : Option (Array UInt16)} {act : ConvActDesc}
    {restNds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st stEnd : ProgState}
    (hNdV : (DagAneNode.neConv inId outId inDims outDims kh kw sy sx pt pl false weights bias? act 1 1 false).Valid env)
    (hVal : validateDagStepsWithCont hwx info out0 tot lastUse finish nodeIdx tid
      (.neConv inId outId inDims outDims kh kw sy sx pt pl false weights bias? act 1 1 false :: restNds) tasks loc forbid = .ok r)
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd)
    (hLive : LiveCleanPad out0 loc st)
    (hRec : ∀ nextTid remTasks loc' st',
      validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) nextTid restNds remTasks loc' forbid = .ok r →
      runTasksFrom hwx info tot nextTid remTasks st' = .ok stEnd →
      LiveCleanPad out0 loc' st' → P) : P := by
  dsimp only [DagAneNode.Valid] at hNdV
  have hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w := ⟨hNdV.1, hNdV.2.1, hNdV.2.2.1⟩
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
      rcases collectSokConvSlices_chain (acc := []) (sliceLoc := []) rfl (fun _ h => by cases h)
        hSok hRun hLive with ⟨st1, sliceLoc', hRun1, hLive1, hChain, hSlIn⟩
      exact sokFinish_cleanPad hOutPos hLive1 hChain hSlIn hTail hRun1 hRec
    · revert hBranch; refine eite_true_cps hdc (ebind_cps fun loc' hStepVal hNext => ?_)
      rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
      exact hRec (tid + 1) rest0 loc' st1 hNext hRun1 (validateDagStep_cleanPad hSt1 hStepVal hLive)

private theorem sokQuantTail_cleanPad {α : Type} {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot nodeIdx tid kh kw pt pl : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α} {r : α} {P : Prop} {forbid : Bool}
    {outId : ValueId} {inDims outDims : TensorDims}
    {qWeights : QuantConvWeights} {bias? : Option (Array UInt16)} {forcedBShift? : Option Nat}
    {act : ConvActDesc} {srcReg : MemRegion}
    {restNds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st stEnd : ProgState}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hVal : (do
      let cs ←
        collectSokQuantConvSlices hwx info out0 tot inDims outDims kh kw pt pl
          qWeights bias? forcedBShift? act srcReg loc 0 tid tasks [] [] forbid
      match (do
          let parentReg ← checkSokZeroCopy outDims tid cs.1
          validateDagStepsWithCont hwx info out0 tot lastUse finish
            (nodeIdx + 1) cs.2.1 restNds cs.2.2
            ((outId, parentReg, outDims, true) :: loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx) forbid) with
      | Except.ok r => Except.ok r
      | Except.error _ => do
        let mj ←
          validateSokMatCopies info out0 (loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx)
            outDims cs.1 cs.2.1 cs.2.2 forbid
        validateDagStepsWithCont hwx info out0 tot lastUse finish
          (nodeIdx + 1) mj.2.1 restNds mj.2.2
          ((outId, mj.1, outDims, true) :: loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx) forbid) = .ok r)
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd)
    (hLive : LiveCleanPad out0 loc st)
    (hRec : ∀ nextTid remTasks loc' st',
      validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) nextTid restNds remTasks loc' forbid = .ok r →
      runTasksFrom hwx info tot nextTid remTasks st' = .ok stEnd →
      LiveCleanPad out0 loc' st' → P) : P := by
  revert hVal; refine ebind_cps fun ⟨slices, afterConvId, afterConvTasks⟩ hSok hTail => ?_
  dsimp only at hTail
  rcases collectSokQuantConvSlices_chain (acc := []) (sliceLoc := []) rfl (fun _ h => by cases h)
    hSok hRun hLive with ⟨st1, sliceLoc', hRun1, hLive1, hChain, hSlIn⟩
  exact sokFinish_cleanPad hOutPos hLive1 hChain hSlIn hTail hRun1 hRec

private theorem branch_neConvQuant_cleanPad {α : Type} {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot nodeIdx tid kh kw pt pl : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α} {r : α} {P : Prop} {forbid : Bool}
    {env : List (ValueId × TensorDims)} {inId outId : ValueId} {inDims outDims : TensorDims}
    {qWeights : QuantConvWeights} {bias? : Option (Array UInt16)} {act : ConvActDesc}
    {restNds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st stEnd : ProgState}
    (hNdV : (DagAneNode.neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act).Valid env)
    (hVal : validateDagStepsWithCont hwx info out0 tot lastUse finish nodeIdx tid
      (.neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act :: restNds) tasks loc forbid = .ok r)
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd)
    (hLive : LiveCleanPad out0 loc st)
    (hRec : ∀ nextTid remTasks loc' st',
      validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) nextTid restNds remTasks loc' forbid = .ok r →
      runTasksFrom hwx info tot nextTid remTasks st' = .ok stEnd →
      LiveCleanPad out0 loc' st' → P) : P := by
  dsimp only [DagAneNode.Valid] at hNdV
  have hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w := ⟨hNdV.1, hNdV.2.1, hNdV.2.2.1⟩
  unfold validateDagStepsWithCont at hVal; dsimp only at hVal
  cases tasks with
  | nil => cases hVal
  | cons task0 rest0 =>
    dsimp only at hVal; revert hVal
    refine ebind_drop fun _ => ebind_drop fun ⟨_, _, _, dc0, _, _⟩ hBranch => ?_
    cases hdc : (dc0 == outDims.c)
    · revert hBranch; refine eite_false_cps hdc (ebind2_drop fun pSrc _ hQ => ?_)
      cases qWeights with
      | pal _ _ _ => dsimp only at hQ; exact ebind_drop (fun _ hT => sokQuantTail_cleanPad hOutPos hT hRun hLive hRec) hQ
      | int _ _ _ _ _ _ =>
        cases bias? with
        | none => dsimp only at hQ; exact ebind_drop (fun _ hT => sokQuantTail_cleanPad hOutPos hT hRun hLive hRec) hQ
        | some _ => dsimp only at hQ; exact ebind2_drop (fun _ _ hT => sokQuantTail_cleanPad hOutPos hT hRun hLive hRec) hQ
    · revert hBranch; refine eite_true_cps hdc (ebind_cps fun loc' hStepVal hNext => ?_)
      rcases ex_stepTask_split hRun with ⟨st1, hSt1, hRun1⟩
      exact hRec (tid + 1) rest0 loc' st1 hNext hRun1 (validateDagStep_cleanPad hSt1 hStepVal hLive)

private theorem branch_neMatmul_cleanPad {α : Type} {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot nodeIdx tid heads m k n m0 totalM : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α} {r : α} {P : Prop} {forbid : Bool}
    {env envEnd : List (ValueId × TensorDims)} {aId bId outId : ValueId} {scaleBits : UInt16}
    {restNds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st stEnd : ProgState}
    (hNV : DagNodesValid env (.neMatmul aId bId outId heads m k n m0 totalM scaleBits :: restNds) envEnd)
    (hVal : validateDagStepsWithCont hwx info out0 tot lastUse finish nodeIdx tid
      (.neMatmul aId bId outId heads m k n m0 totalM scaleBits :: restNds) tasks loc forbid = .ok r)
    (hRun : runTasksFrom hwx info tot tid tasks st = .ok stEnd)
    (hLive : LiveCleanPad out0 loc st)
    (hRec : ∀ env' nextNodeIdx nextTid remNds remTasks loc' st',
      remNds.length < (DagAneNode.neMatmul aId bId outId heads m k n m0 totalM scaleBits :: restNds).length →
      DagNodesValid env' remNds envEnd →
      validateDagStepsWithCont hwx info out0 tot lastUse finish nextNodeIdx nextTid remNds remTasks loc' forbid = .ok r →
      runTasksFrom hwx info tot nextTid remTasks st' = .ok stEnd →
      LiveCleanPad out0 loc' st' → P) : P := by
  have hNdV := hNV.1
  dsimp only [DagAneNode.Valid] at hNdV
  rcases hNdV with ⟨hHPos, _, _, _, hNPos, hm0Le, _⟩
  have hTotMPos : 0 < totalM := by omega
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
      rcases splitMatmulSliceGroup_props (fun _ h => by cases h) (fun _ h => by omega) hSplit with
        ⟨hSlBnd, hSlCov, hRemVFn⟩
      rcases hRemVFn env envEnd hNV with ⟨env', hRemV⟩
      revert hVal; refine ebind_drop fun _ => ebind_drop fun pa => ebind_drop fun pb =>
        ebind_drop fun _ => ebind_cps fun ⟨parentReg, nextTid, remTasks⟩ hMs hNext => ?_
      rcases validateMatmulSlices_cleanPad hHPos hTotMPos hNPos hSlBnd hSlCov hMs hRun hLive with
        ⟨st2, hRun2, hLive2, hParRv, hParCl⟩
      exact hRec env' (nodeIdx + slices.length + 1) nextTid remNds remTasks _ st2 hlt hRemV hNext hRun2
        (liveCleanPad_cons_prune (p := fun k => decide (lastUse k > nodeIdx + slices.length)) hLive2 hParRv hParCl)
  · revert hVal; refine eite_true_cps hSgl fun hVal => ?_
    exact step_cleanPad hVal hRun hLive fun loc' restTasks st1 hNext hRun1 hLive1 =>
      hRec _ (nodeIdx + 1) (tid + 1) restNds restTasks loc' st1 (Nat.lt_succ_self _) hNV.2 hNext hRun1 hLive1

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
      P := by
  intro nds
  induction hLen : nds.length using Nat.strongRecOn generalizing nds with
  | _ n ih =>
  intro env envEnd nodeIdx tid tasks loc st stEnd hNV hVal hRun hLive hFin
  cases nds with
  | nil =>
    unfold validateDagStepsWithCont at hVal
    exact hFin tid tasks loc st hVal hRun hLive
  | cons nd restNds =>
    have hRec1 : ∀ nextTid remTasks loc' st',
        validateDagStepsWithCont hwx info out0 tot lastUse finish (nodeIdx + 1) nextTid restNds remTasks loc' forbid = .ok r →
        runTasksFrom hwx info tot nextTid remTasks st' = .ok stEnd →
        LiveCleanPad out0 loc' st' → P :=
      fun _ _ _ _ hNext hRun' hLive' =>
        ih restNds.length (hLen ▸ Nat.lt_succ_self _) rfl hNV.2 hNext hRun' hLive' hFin
    match nd, hNV, hVal with
    | .cSlice .., hNV, hVal => exact branch_cSlice_cleanPad hNV.1 hVal hRun hLive hRec1
    | .cConcat .., hNV, hVal => exact branch_cConcat_cleanPad hNV.1 hVal hRun hLive hRec1
    | .hwConcat .., hNV, hVal => exact branch_hwConcat_cleanPad hNV.1 hVal hRun hLive hRec1
    | .reshape .., hNV, hVal => exact branch_reshape_cleanPad hNV.1 hVal hRun hLive hRec1
    | .transpose .., _, hVal => exact branch_transpose_cleanPad hVal hRun hLive hRec1
    | .slice4D .., hNV, hVal => exact branch_slice4D_cleanPad hNV.1 hVal hRun hLive hRec1
    | .neConv _ _ _ _ _ _ _ _ _ _ false _ _ _ 1 1 false, hNV, hVal =>
      exact branch_neConv_dense_cleanPad hNV.1 hVal hRun hLive hRec1
    | .neConvQuant .., hNV, hVal => exact branch_neConvQuant_cleanPad hNV.1 hVal hRun hLive hRec1
    | .neMatmul .., hNV, hVal =>
      exact branch_neMatmul_cleanPad hNV hVal hRun hLive fun _ _ _ remNds _ _ _ hlt hRemV hNext hRun' hLive' =>
        ih remNds.length (hLen ▸ hlt) rfl hRemV hNext hRun' hLive' hFin
    | .matmulJoin .., _, hVal => unfold validateDagStepsWithCont at hVal; cases hVal
    | .unary .., _, hVal
    | .binary .., _, hVal
    | .pePool .., _, hVal
    | .nePool .., _, hVal
    | .peReduce .., _, hVal
    | .neChannelReduce .., _, hVal
    | .matmulTr .., _, hVal
    | .constAnchor .., _, hVal
    | .neConv _ _ _ _ _ _ _ _ _ _ true _ _ _ _ _ _, _, hVal
    | .neConv _ _ _ _ _ _ _ _ _ _ false _ _ _ 0 _ _, _, hVal
    | .neConv _ _ _ _ _ _ _ _ _ _ false _ _ _ (_ + 2) _ _, _, hVal
    | .neConv _ _ _ _ _ _ _ _ _ _ false _ _ _ 1 0 _, _, hVal
    | .neConv _ _ _ _ _ _ _ _ _ _ false _ _ _ 1 (_ + 2) _, _, hVal
    | .neConv _ _ _ _ _ _ _ _ _ _ false _ _ _ 1 1 true, _, hVal =>
      unfold validateDagStepsWithCont at hVal; dsimp only at hVal
      exact step_cleanPad hVal hRun hLive fun loc' rt st1 hN hR hL => hRec1 (tid + 1) rt loc' st1 hN hR hL

-- ============================================================================
-- 3. Packed Outputs & Top-Level `validateMultiDagHwx_cleanPad`
-- ============================================================================

private theorem validatePackedOutputs_cleanPad {hwx : ByteArray} {info : HwxInfo}
    {out0 : ValidatedSurface} {tot : Nat} {allOuts : Array DagAneOutput} :
    ∀ {remOuts : List DagAneOutput} {oi tid : Nat} {tasks : List DecodedTask}
      {loc : LiveLocMap} {packedSlots : List (MemRegion × TensorDims)} {st stEnd : ProgState},
      remOuts = allOuts.toList.drop oi →
      validatePackedOutputs info out0 allOuts oi remOuts tid tasks loc packedSlots = .ok () →
      runTasksFrom hwx info tot tid tasks st = .ok stEnd →
      LiveCleanPad out0 loc st →
      (∀ p ∈ packedSlots, RegionValid p.1 p.2 ∧ CleanRowPadding out0 p.1 p.2 st) →
      (∀ j (_hj : j < oi) (hLt : j < allOuts.size),
        (outputSurfRegionAt out0 (allOuts[j]'hLt).dims (packedOutOffset allOuts j), (allOuts[j]'hLt).dims) ∈ packedSlots) →
      AllSlotsCleanPad out0 allOuts stEnd := by
  intro remOuts; induction remOuts with
  | nil =>
    intro oi tid tasks loc packedSlots st stEnd hDrop hVal hRun hLive hPackCl hPackMem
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
  | cons outSpec restOuts ih =>
    intro oi tid tasks loc packedSlots st stEnd hDrop hVal hRun hLive hPackCl hPackMem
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
    unfold validatePackedOutputs at hVal; revert hVal
    refine ereq_cps fun ⟨curReg, curDims, curNorm⟩ hLook => eguard_cps fun hdEq hVal => ?_
    have hDEq : curDims = outSpec.dims := of_decide_eq_true hdEq
    let expReg := outputSurfRegionAt out0 outSpec.dims (packedOutOffset allOuts oi)
    rcases hLive.2 outSpec.id curReg curDims curNorm (lookupLoc_mem hLook) with ⟨hCurRv, hCurCl⟩
    rw [hDEq] at hCurRv hCurCl
    have hExpRv : RegionValid expReg outSpec.dims :=
      regionValid_canonChw (.outputSurf out0.sect.addr out0.span.toNat) (packedOutOffset allOuts oi)
        outSpec.dims (packedOutOffset_dvd64 allOuts oi) hCurRv.1 hCurRv.2.1 hCurRv.2.2.1
    cases hEqv : memRegionEquiv outSpec.dims curReg expReg
    · revert hVal; refine eite_false_cps hEqv (ebind_drop fun _ hVal => ?_)
      cases tasks with
      | nil => cases hVal
      | cons task restTasks =>
        dsimp only at hVal; revert hVal
        refine ebind_cps fun ⟨dst, stages⟩ hCopy => eguard_cps fun hDstEq =>
          ebind_cps fun _ hDisj => ebind_drop fun _ hNext => ?_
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
        exact ih hRestDrop hNext hRun1 hLive1 hPackCl1
          (fun j hj hLt => by
            by_cases hje : j = oi
            · subst hje; rw [← hSpecEq]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hPackMem j (by omega) hLt))
    · revert hVal; refine eite_true_cps hEqv (ebind_drop fun _ hNext => ?_)
      have hExpCl : CleanRowPadding out0 expReg outSpec.dims st :=
        cleanRowPadding_of_memRegionEquiv hEqv hCurCl
      have hLive' : LiveCleanPad out0 (if restOuts.any (·.id == outSpec.id) then loc else loc.filter fun e => e.1 != outSpec.id) st := by
        split
        · exact hLive
        · exact ⟨hLive.1, fun v r d n hm => hLive.2 v r d n (List.mem_filter.mp hm).1⟩
      exact ih hRestDrop hNext hRun hLive'
        (fun p hp => by rcases List.mem_cons.mp hp with rfl | h'; exact ⟨hExpRv, hExpCl⟩; exact hPackCl p h')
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
  unfold Machine.runProgram at hRun; revert hRun
  refine ebind_cps fun text hText => ebind_cps fun tasks hTasks =>
    eite_prop_err_cps (eite_err_cps (eite_err_cps (eite_err_cps (eite_err_cps
      (ebind_cps fun stFinal hRunTasks hPure => ?_)))))
  have hMap : stFinal.outputs.map Prod.snd = #[yHwx] := by
    simpa [pure, Except.pure] using hPure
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
  revert hVal
  refine ebind_cps fun text' hText' => ebind_cps fun tasks' hTasks' =>
    ebind2_drop fun _ _ => eguard_cps fun hOutSz => ebind2_drop fun _ _ =>
    ereq_cps fun out0 hOut0 hAfterOut => ?_
  rw [hText] at hText'; cases hText'
  rw [hTasks] at hTasks'; cases hTasks'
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
    split at hAfterOut
    · exact ebind_drop (fun _ h => h) hAfterOut
    · exact ebind_drop (fun _ h => h) hAfterOut
  revert hVal'
  refine ebind_cps fun loc0 hLoc0 => ebind_cps fun ⟨startTid, remTasks0, loc1⟩ hUnpack hSteps => ?_
  let st0 : ProgState := {
    inputs := (info.surfaces.filter (·.direction == .input)).zip inputs
    outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
    l2 := #[], scratch := #[]
  }
  have hLive0 : LiveCleanPad out0 loc0 st0 := initDagLoc_liveCleanPad ⟨_, hSt0Out⟩ hInPos hLoc0
  rcases validateUnpackInputs_cleanPad hUnpack hRunTasks hLive0 with ⟨st1, hRun1, hLive1⟩
  have hAllFinal : AllSlotsCleanPad out0 desc.outputs stFinal :=
    validateDagStepsWithCont_cleanPad hNdsV hSteps hRun1 hLive1
      (fun tid' rem' loc' st' hFin hRun' hLive' =>
        validatePackedOutputs_cleanPad (by simp) hFin hRun' hLive'
          (fun _ h => by cases h) (fun _ hj => by omega))
  rcases hAllFinal.1 with ⟨yEnd, hyEnd⟩
  have hyEq : yEnd = yHwx := by
    have hMap : (stFinal.outputs.map Prod.snd) = #[yEnd] := by rw [hyEnd]; simp
    have hEq := hMap.symm.trans hOutMap
    have h0 := congrArg (·[0]?) hEq
    simpa using h0
  subst hyEq
  exact ⟨out0, hOutsArr, ⟨⟨yEnd, rfl⟩, fun oi hoi sp ht hlay y' hy' => by
    have hY := singleton_out_snd_eq hy'; subst hY
    exact hAllFinal.2 oi hoi sp ht hlay yEnd hyEnd⟩⟩

end Vane.Proofs.Elf.OutputPadding
