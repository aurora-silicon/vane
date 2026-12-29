module
import Vane.Proofs.BackendDag.Core
public import Vane.Proofs.BackendDag.Core.MemPort
public import Vane.Backend.ValidateDag

import Vane.Proofs.ProofHelpers

public section

/-!
# BackendDag View — Monadic Inversion & `stepNeView` Helpers
-/

namespace Vane.Proofs

open Vane.Binary Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify Vane.Pe Vane.IR
open Vane.Backend.ValidatePe Vane.Backend.ValidateDag Vane.Spec Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 0. Compact Monadic Inversion, Arithmetic & `stepNeView` Helpers
-- ============================================================================

abbrev canonChwPort (base : Nat) (d : TensorDims) : MemPort :=
  MemPort.mk .chw base (surfPlane d) (surfRow d)

abbrev stridedChwPort (base : Nat) (d : TensorDims) (rowSt : Nat) : MemPort :=
  MemPort.mk .chw base (d.h * rowSt) rowSt

theorem except_bind_elim {ε α β : Type} {P : Prop} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) (cont : ∀ a, x = .ok a → f a = .ok b → P) : P := by
  cases hx : x with | error _ => rw [hx] at h; cases h | ok a => rw [hx] at h; exact cont a hx h
theorem except_bind_2_elim {ε α₁ α₂ β : Type} {P : Prop} {m₁ : Except ε α₁} {m₂ : α₁ → Except ε α₂}
    {k : α₁ → α₂ → Except ε β} {b : β} (h : (do let x₁ ← m₁; let x₂ ← m₂ x₁; k x₁ x₂) = .ok b)
    (cont : ∀ x₁ x₂, m₁ = .ok x₁ → m₂ x₁ = .ok x₂ → k x₁ x₂ = .ok b → P) : P :=
  except_bind_elim h fun x₁ h1 h => except_bind_elim h fun x₂ h2 h => cont x₁ x₂ h1 h2 h
private theorem except_bind_4_elim {ε α₁ α₂ α₃ α₄ β : Type} {P : Prop} {m₁ : Except ε α₁} {m₂ : α₁ → Except ε α₂}
    {m₃ : α₁ → α₂ → Except ε α₃} {m₄ : α₁ → α₂ → α₃ → Except ε α₄} {k : α₁ → α₂ → α₃ → α₄ → Except ε β} {b : β}
    (h : (do let x₁ ← m₁; let x₂ ← m₂ x₁; let x₃ ← m₃ x₁ x₂; let x₄ ← m₄ x₁ x₂ x₃; k x₁ x₂ x₃ x₄) = .ok b)
    (cont : ∀ x₁ x₂ x₃ x₄, m₁ = .ok x₁ → m₂ x₁ = .ok x₂ → m₃ x₁ x₂ = .ok x₃ → m₄ x₁ x₂ x₃ = .ok x₄ → k x₁ x₂ x₃ x₄ = .ok b → P) : P :=
  except_bind_2_elim h fun x₁ x₂ h1 h2 h => except_bind_2_elim h fun x₃ x₄ h3 h4 h => cont x₁ x₂ x₃ x₄ h1 h2 h3 h4 h
theorem except_bind_6_elim {ε α₁ α₂ α₃ α₄ α₅ α₆ β : Type} {P : Prop} {m₁ : Except ε α₁} {m₂ : α₁ → Except ε α₂}
    {m₃ : α₁ → α₂ → Except ε α₃} {m₄ : α₁ → α₂ → α₃ → Except ε α₄} {m₅ : α₁ → α₂ → α₃ → α₄ → Except ε α₅}
    {m₆ : α₁ → α₂ → α₃ → α₄ → α₅ → Except ε α₆} {k : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → Except ε β} {b : β}
    (h : (do let x₁ ← m₁; let x₂ ← m₂ x₁; let x₃ ← m₃ x₁ x₂; let x₄ ← m₄ x₁ x₂ x₃;
             let x₅ ← m₅ x₁ x₂ x₃ x₄; let x₆ ← m₆ x₁ x₂ x₃ x₄ x₅; k x₁ x₂ x₃ x₄ x₅ x₆) = .ok b)
    (cont : ∀ x₁ x₂ x₃ x₄ x₅ x₆, m₁ = .ok x₁ → m₂ x₁ = .ok x₂ → m₃ x₁ x₂ = .ok x₃ → m₄ x₁ x₂ x₃ = .ok x₄ →
      m₅ x₁ x₂ x₃ x₄ = .ok x₅ → m₆ x₁ x₂ x₃ x₄ x₅ = .ok x₆ → k x₁ x₂ x₃ x₄ x₅ x₆ = .ok b → P) : P :=
  except_bind_2_elim h fun x₁ x₂ h1 h2 h => except_bind_4_elim h fun x₃ x₄ x₅ x₆ h3 h4 h5 h6 h =>
    cont x₁ x₂ x₃ x₄ x₅ x₆ h1 h2 h3 h4 h5 h6 h
theorem requireNone_elim {α β : Type} {P : Prop} {o : Option α} {msg : α → String} {k : Unit → Except String β} {r : β}
    (h : (requireNone o msg >>= k) = .ok r) (cont : o = none → k () = .ok r → P) : P := by
  unfold requireNone at h; cases o with | some _ => cases h | none => exact cont rfl h
theorem guardOk_elim {β : Type} {P : Prop} {c : Bool} {msg : String} {k : Unit → Except String β} {r : β}
    (h : (guardOk c msg >>= k) = .ok r) (cont : c = true → k () = .ok r → P) : P := by
  unfold guardOk at h; cases c with | false => cases h | true => exact cont rfl h
theorem guardOk_4_elim {β : Type} {P : Prop} {c1 c2 c3 c4 : Bool} {m1 m2 m3 m4 : String}
    {k : Unit → Except String β} {r : β}
    (h : (guardOk c1 m1 >>= fun _ => guardOk c2 m2 >>= fun _ => guardOk c3 m3 >>= fun _ => guardOk c4 m4 >>= k) = .ok r)
    (cont : c1 = true → c2 = true → c3 = true → c4 = true → k () = .ok r → P) : P :=
  guardOk_elim h fun h1 h => guardOk_elim h fun h2 h => guardOk_elim h fun h3 h => guardOk_elim h (cont h1 h2 h3)
theorem guardOk_5_elim {β : Type} {P : Prop} {c1 c2 c3 c4 c5 : Bool} {m1 m2 m3 m4 m5 : String}
    {k : Unit → Except String β} {r : β}
    (h : (guardOk c1 m1 >>= fun _ => guardOk c2 m2 >>= fun _ => guardOk c3 m3 >>= fun _ =>
          guardOk c4 m4 >>= fun _ => guardOk c5 m5 >>= k) = .ok r)
    (cont : c1 = true → c2 = true → c3 = true → c4 = true → c5 = true → k () = .ok r → P) : P :=
  guardOk_elim h fun h1 h => guardOk_4_elim h (cont h1)
private theorem except_bne_eq_ok {α β : Type} [BEq α] [LawfulBEq α] {a b : α}
    {err : Except String Unit} {k : Except String β} {r : β} (h : a = b) (hk : k = .ok r) :
    (if (a != b) = true then err >>= fun _ => k else k) = .ok r := by
  rw [h, bne_self_eq_false, ite_eq_right Bool.false_ne_true]; exact hk
private theorem except_not_eq_ok {β : Type} {c : Bool}
    {err : Except String Unit} {k : Except String β} {r : β} (h : c = true) (hk : k = .ok r) :
    (if (!c) = true then err >>= fun _ => k else k) = .ok r := by
  rw [h, Bool.not_true, ite_eq_right Bool.false_ne_true]; exact hk

theorem ite_pair_eq {α β : Type} (b : Bool) (a₁ a₂ : α) (b₁ b₂ : β) :
    (if b = true then (a₁, b₁) else (a₂, b₂)) = (if b = true then a₁ else a₂, if b = true then b₁ else b₂) := by
  cases b <;> rfl

theorem isSome_of_map_eq_some {α β : Type} {f : α → β} {o : Option α} {b : β}
    (h : o.map f = some b) : o.isSome = true := by
  cases o with | none => cases h | some _ => rfl

theorem canonSrc_read {st : ProgState} {srcReg : MemRegion} {inDims : TensorDims}
    {t : Tensor UInt16 inDims} {src : NeViewSrcPort} {chanSt rowSt : Nat}
    (hSrcM : RegionMatches st srcReg inDims t)
    (hCanonEq : memRegionEquiv inDims srcReg (MemRegion.mk srcReg.target (MemPort.mk .chw srcReg.port.base chanSt rowSt)) = true)
    (hSrcTB : (src.target == srcReg.target && src.base == srcReg.port.base) = true) :
    src.base = srcReg.port.base ∧ ∃ srcBuf, st.readBuf src.target = .ok srcBuf ∧
      ∀ (ic : Fin inDims.c) (iy : Fin inDims.h) (ix : Fin inDims.w),
        srcBuf.getD ((src.base + ic.val * chanSt + iy.val * rowSt + 2 * ix.val) / 2) none = some (t ic iy ix) := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hSrcTB
  rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hCanonEq) hSrcM with ⟨srcBuf, hRead, hElem⟩
  exact ⟨hSrcTB.2, srcBuf, memTarget_eq_of_beq hSrcTB.1 ▸ hRead, fun ic iy ix => hSrcTB.2 ▸ hElem ic iy ix⟩

theorem neView_tail_elim {P : Prop} {info : HwxInfo} {ws : Array DecodedWrite}
    {src : NeViewSrcPort} {dst : NeViewDstPort} {batchN c h w outC outW th : Nat} {ctrl : NeViewCtrl}
    {dstRegExpr dstReg : MemRegion} {stages : List L2Range}
    (hTail : (do
      Machine.checkNeViewSrcDstDisjoint src batchN c h w dst outC outW
      let srcStage? ← Machine.decodeNeViewSrcStage ws src c w th ctrl
      let dstStage? ← Machine.decodeNeViewDstStage info.target ws dst c w th ctrl
      Machine.checkIntraTaskL2 (Machine.neViewL2Accesses src dst batchN c h w outC outW srcStage? dstStage?)
      pure (dstRegExpr, srcStage?.toList ++ dstStage?.toList)) = .ok (dstReg, stages))
    (cont : ∀ srcStage? dstStage?,
      Machine.checkNeViewSrcDstDisjoint src batchN c h w dst outC outW = .ok () →
      Machine.decodeNeViewSrcStage ws src c w th ctrl = .ok srcStage? →
      Machine.decodeNeViewDstStage info.target ws dst c w th ctrl = .ok dstStage? →
      Machine.checkIntraTaskL2 (Machine.neViewL2Accesses src dst batchN c h w outC outW srcStage? dstStage?) = .ok () →
      dstReg = dstRegExpr → stages = srcStage?.toList ++ dstStage?.toList → P) : P := by
  apply except_bind_4_elim hTail; intro _ ss ds _ hDisj hSS hDS hL2 hPure
  cases hPure; exact cont ss ds hDisj hSS hDS hL2 rfl rfl

theorem mul2_lt_mul2 {a b : Nat} (h : a < b) : 2 * a < 2 * b :=
  Nat.mul_lt_mul_of_pos_left h Nat.two_pos

theorem stepNeView_eq_ok {info : HwxInfo} {ws : Array DecodedWrite} {st st' : ProgState}
    {batchN c h w th : Nat} {ctrl : NeViewCtrl} {src : NeViewSrcPort} {dst : NeViewDstPort}
    {srcStage? dstStage? : Option L2Range} {srcBuf : Surface UInt16}
    (hKnown : ws.find? (fun w => !neViewRegs.contains w.byteAddr) = none)
    (hDims : decodeNeViewDims ws = .ok (batchN, c, h, w)) (hTh : decodeTh ws h = .ok th)
    (hCtrl : decodeNeViewCtrl info.target ws c w = .ok ctrl) (hSrc2 : checkDisabledSrc2 ws = .ok ())
    (hDecSrc : decodeNeViewSrcPort info ws batchN c h w = .ok src)
    (hDecDst : decodeNeViewDstPort info ws batchN c h w ctrl.transposeCW = .ok dst)
    (hSrcDstDisj : checkNeViewSrcDstDisjoint src batchN c h w dst (if ctrl.transposeCW then w else c) (if ctrl.transposeCW then c else w) = .ok ())
    (hDecSrcSt : decodeNeViewSrcStage ws src c w th ctrl = .ok srcStage?)
    (hDecDstSt : decodeNeViewDstStage info.target ws dst c w th ctrl = .ok dstStage?)
    (hL2Ok : checkIntraTaskL2 (neViewL2Accesses src dst batchN c h w (if ctrl.transposeCW then w else c) (if ctrl.transposeCW then c else w) srcStage? dstStage?) = .ok ())
    (hReadSrc : st.readBuf src.target = .ok srcBuf)
    (hAllRead : ∀ ni < batchN, ∀ ch < c, ∀ y < h, ∀ x < w, (srcBuf.getD (src.offset ni ch y x / 2) none).isSome = true)
    (hWb : st.writeNeViewBuf dst batchN (if ctrl.transposeCW then w else c) h (if ctrl.transposeCW then c else w)
      (fun ni oc y ox => let (ic, ix) := if ctrl.transposeCW then (ox, oc) else (oc, ox)
        (srcBuf.getD (src.offset ni ic y ix / 2) none).map neNorm) = .ok st') :
    Machine.stepNeView info ws st = .ok { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) } := by
  have hAllB : ((List.range batchN).all fun ni => (List.range c).all fun ch => (List.range h).all fun y =>
      (List.range w).all fun x => (srcBuf.getD (src.offset ni ch y x / 2) none).isSome) = true := by
    simp only [List.all_eq_true, List.mem_range]; exact hAllRead
  unfold Machine.stepNeView
  rw [hKnown]; dsimp only
  apply except_bind_eq_ok hDims; dsimp only
  apply except_bind_eq_ok hTh; apply except_bind_eq_ok hCtrl
  cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) <;> (
    try (dsimp only; apply except_bne_eq_ok (checkDisabledSrc2_elim hSrc2 _ hs2))
    rw [ite_pair_eq ctrl.transposeCW w c c w]; dsimp only
    exact except_bind_eq_ok hDecSrc <| except_bind_eq_ok hDecDst <| except_bind_eq_ok hSrcDstDisj <|
      except_bind_eq_ok hDecSrcSt <| except_bind_eq_ok hDecDstSt <| except_bind_eq_ok hL2Ok <|
      except_bind_eq_ok hReadSrc <| except_not_eq_ok hAllB <| except_bind_eq_ok hWb rfl)


end Vane.Proofs
