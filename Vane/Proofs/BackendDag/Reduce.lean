module

import all Vane.Pool
import all Vane.Backend.ValidateDag
import Vane.Proofs.MachinePortHelpers
import Vane.Proofs.ProofHelpers
public import Vane.Proofs.BackendDag.Core.NeNorm
import Vane.Proofs.BackendDag.Core

public section

/-!
# Soundness of Verified Reduction Validators (`validateDagPeReduce_sound`, `validateDagNeChannelReduce_sound`)

Proves single-task soundness of `validateDagPeReduce` and `validateDagNeChannelReduce` against
`Vane.Spec.Machine.stepPeReduce` and `Vane.Spec.Machine.stepNeChannelReduce`, together with
`PeRedDstPort` geometry/disjointness and reduction cell congruence helpers.
-/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify Vane.Lut Vane.Pe Vane.Pool Vane.IR Vane.Ane
open Vane.Backend.ValidatePe Vane.Backend.ValidateNeAct Vane.Backend.ValidateDag Vane.Spec Vane.Spec.Machine
open Vane.Proofs.MachinePortHelpers Vane.Proofs.ProofHelpers

private theorem peReduceKind_eq_of_beq {a b : PeReduceKind} (h : (a == b) = true) : a = b := by
  cases a; cases b; change instBEqPeReduceKind.beq _ _ = true at h; unfold instBEqPeReduceKind.beq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl

private theorem neChannelReduceKind_eq_of_beq {a b : NeChannelReduceKind} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> simp only [BEq.beq, instBEqNeChannelReduceKind.beq] at h <;>
    first | rfl | cases h | exact congrArg _ (decide_eq_true_eq.mp h)

private theorem ebind {α β : Type} {P : Prop} {m : Except String α} {f : α → Except String β} {r : β}
    (h : (m >>= f) = .ok r) (k : ∀ a, m = .ok a → f a = .ok r → P) : P := by
  cases hm : m with | error _ => rw [hm] at h; cases h | ok a => rw [hm] at h; exact k a hm h

private theorem ebind3 {α β γ δ : Type} {P : Prop} {m1 : Except String α} {m2 : α → Except String β}
    {m3 : α → β → Except String γ} {f : α → β → γ → Except String δ} {r : δ}
    (h : (m1 >>= fun a => m2 a >>= fun b => m3 a b >>= fun c => f a b c) = .ok r)
    (k : ∀ a b c, m1 = .ok a → m2 a = .ok b → m3 a b = .ok c → f a b c = .ok r → P) : P :=
  ebind h fun a h1 h => ebind h fun b h2 h => ebind h fun c h3 h => k a b c h1 h2 h3 h

private theorem ebind4 {α β γ δ ε : Type} {P : Prop} {m1 : Except String α} {m2 : α → Except String β}
    {m3 : α → β → Except String γ} {m4 : α → β → γ → Except String δ} {f : α → β → γ → δ → Except String ε} {r : ε}
    (h : (m1 >>= fun a => m2 a >>= fun b => m3 a b >>= fun c => m4 a b c >>= fun d => f a b c d) = .ok r)
    (k : ∀ a b c d, m1 = .ok a → m2 a = .ok b → m3 a b = .ok c → m4 a b c = .ok d → f a b c d = .ok r → P) : P :=
  ebind h fun a h1 h => ebind3 h fun b c d h2 h3 h4 h => k a b c d h1 h2 h3 h4 h

private theorem ebind5 {α β γ δ ε ζ : Type} {P : Prop} {m1 : Except String α} {m2 : α → Except String β}
    {m3 : α → β → Except String γ} {m4 : α → β → γ → Except String δ} {m5 : α → β → γ → δ → Except String ε}
    {f : α → β → γ → δ → ε → Except String ζ} {r : ζ}
    (h : (m1 >>= fun a => m2 a >>= fun b => m3 a b >>= fun c => m4 a b c >>= fun d => m5 a b c d >>= fun e => f a b c d e) = .ok r)
    (k : ∀ a b c d e, m1 = .ok a → m2 a = .ok b → m3 a b = .ok c → m4 a b c = .ok d → m5 a b c d = .ok e → f a b c d e = .ok r → P) : P :=
  ebind h fun a h1 h => ebind4 h fun b c d e h2 h3 h4 h5 h => k a b c d e h1 h2 h3 h4 h5 h

private theorem ebind6 {α β γ δ ε ζ η : Type} {P : Prop} {m1 : Except String α} {m2 : α → Except String β}
    {m3 : α → β → Except String γ} {m4 : α → β → γ → Except String δ} {m5 : α → β → γ → δ → Except String ε}
    {m6 : α → β → γ → δ → ε → Except String ζ} {f : α → β → γ → δ → ε → ζ → Except String η} {r : η}
    (h : (m1 >>= fun a => m2 a >>= fun b => m3 a b >>= fun c => m4 a b c >>= fun d => m5 a b c d >>= fun e => m6 a b c d e >>= fun g => f a b c d e g) = .ok r)
    (k : ∀ a b c d e g, m1 = .ok a → m2 a = .ok b → m3 a b = .ok c → m4 a b c = .ok d → m5 a b c d = .ok e → m6 a b c d e = .ok g → f a b c d e g = .ok r → P) : P :=
  ebind3 h fun a b c h1 h2 h3 h => ebind3 h fun d e g h4 h5 h6 h => k a b c d e g h1 h2 h3 h4 h5 h6 h

private theorem except_bne_eq_ok {α β : Type} [BEq α] [LawfulBEq α] {a b : α}
    {err : Except String Unit} {k : Except String β} {r : β} (h : a = b) (hk : k = .ok r) :
    (if (a != b) = true then err >>= fun _ => k else k) = .ok r := by
  rw [h, bne_self_eq_false, ite_eq_right Bool.false_ne_true]; exact hk

private theorem except_not_eq_ok {β : Type} {c : Bool}
    {err : Except String Unit} {k : Except String β} {r : β} (h : c = true) (hk : k = .ok r) :
    (if (!c) = true then err >>= fun _ => k else k) = .ok r := by
  rw [h, Bool.not_true, ite_eq_right Bool.false_ne_true]; exact hk

private def peRedAxisVal (cS rS : Nat) : PeRedLogAxis → Nat | .logC => cS | .logH => rS | .none => 0
private def peRedLogCoord (c h : Nat) (rc rh : Bool) (ch r hh d : Nat) : Nat × Nat :=
  match rc, rh with
  | false, false => (ch, r) | false, true => (ch, hh)
  | true, false => (hh, r) | true, true => if c > h then (hh, d) else (d, hh)
private def peRedOutToHW (c _h : Nat) (rc rh : Bool) (ch r : Nat) : Nat × Nat :=
  match rc, rh with
  | false, false => if c == 1 then (0, r) else (r, ch) | false, true => (0, ch) | true, false => (0, r) | true, true => (0, 0)
private def peRedHwToIn (c h : Nat) (rc rh : Bool) (n ch h' d : Nat) : Nat × Nat :=
  match rc, rh with
  | false, false => if c == 1 then (0, ch) else (ch, n) | false, true => (ch, h')
  | true, false => (h', ch) | true, true => if c > h then (h', d) else (d, h')

private def PeRedL2Strides (p : PeRedDstPort) (sN sC : Nat) : Prop :=
  (sC > 1 → p.cStride = 16) ∧ (sC ≤ 1 → p.cStride = 0) ∧
  (sN > 1 → p.nStride = sC * 16) ∧ (sN ≤ 1 → p.nStride = 0)

private def PeRedDmaStrides (p : PeRedDstPort) (sN sC : Nat) : Prop :=
  (sC > 1 → 64 ≤ p.cStride) ∧ (sC ≤ 1 → p.cStride = 0) ∧
  (sN > 1 → 64 ≤ p.nStride) ∧ (sN ≤ 1 → p.nStride = 0) ∧
  (sC > 1 → sN > 1 → p.cStride ≥ sN * p.nStride ∨ p.nStride ≥ sC * p.cStride)

private theorem decodePeRedDstPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {sN sC : Nat} {dst : PeRedDstPort}
    (hOk : decodePeRedDstPort info ws sN sC = .ok dst) :
    dst.base % 64 = 0 ∧
    (dst.isL2 = true → dst.target = .l2 ∧ PeRedL2Strides dst sN sC) ∧
    (dst.isL2 = false → (∀ a sp, dst.target ≠ .inputSurf a sp) ∧ PeRedDmaStrides dst sN sC) := by
  obtain ⟨⟨hBase, hRest⟩, hNotIn, hOvl⟩ := decodePeRedDstPort_props_full hOk
  refine ⟨hBase, fun hL2 => ?_, fun hDma => ?_⟩
  · simp only [hL2, ↓reduceIte] at hRest; exact hRest
  · simp only [hDma, Bool.false_eq_true, ↓reduceIte] at hRest
    rcases hRest with ⟨_, hc1, hc0, hn1, hn0⟩
    exact ⟨hNotIn, fun h => (hc1 h).1, hc0, fun h => (hn1 h).1, hn0, hOvl hDma⟩

private theorem stride2_div_mod {x y dimX strX strY : Nat}
    (hx : x < dimX) (hPos : 0 < strX) (hMaj : dimX * strX ≤ strY) :
    (y * strY + x * strX) / strY = y ∧
    (y * strY + x * strX) % strY / strX = x ∧
    (y * strY + x * strX) % strY % strX = 0 := by
  have hxLt : x * strX < strY :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx hPos) hMaj
  exact ⟨mul_add_div hxLt,
    by rw [mul_add_mod hxLt, Nat.mul_div_cancel _ hPos],
    by rw [mul_add_mod hxLt, Nat.mul_mod_left]⟩

private theorem gt_one_of_lt_ne_one {x d : Nat} (hx : x < d) (hne : d ≠ 1) : d > 1 :=
  Nat.lt_of_le_of_ne (Nat.lt_of_le_of_lt (Nat.zero_le _) hx) (Ne.symm hne)

private theorem peRedDstPort_coordOf_offset {p : PeRedDstPort} {sN sC n c : Nat}
    (hL2 : p.isL2 = true → PeRedL2Strides p sN sC)
    (hDma : p.isL2 = false → PeRedDmaStrides p sN sC)
    (hn : n < sN) (hc : c < sC) :
    p.coordOf sN sC (p.offset n c) = some (n, c) := by
  have hcsPos : sC > 1 → 0 < p.cStride := fun h => by
    cases hli : p.isL2
    · exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) ((hDma hli).1 h)
    · rw [(hL2 hli).1 h]; exact Nat.zero_lt_succ _
  have hnsPos : sN > 1 → 0 < p.nStride := fun h => by
    cases hli : p.isL2
    · exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) ((hDma hli).2.2.1 h)
    · rw [(hL2 hli).2.2.1 h]; exact Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hc) (Nat.zero_lt_succ _)
  unfold PeRedDstPort.coordOf PeRedDstPort.offset
  have hNotLt : ¬(p.base + n * p.nStride + c * p.cStride < p.base) :=
    Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hSub : p.base + n * p.nStride + c * p.cStride - p.base = n * p.nStride + c * p.cStride := by
    rw [Nat.add_assoc, Nat.add_sub_cancel_left]
  simp only [hNotLt, ↓reduceIte, hSub]
  by_cases hn1 : sN = 1
  · have hn0 : n = 0 := Nat.lt_one_iff.mp (hn1 ▸ hn); subst hn1 hn0
    by_cases hc1 : sC = 1
    · have hc0 : c = 0 := Nat.lt_one_iff.mp (hc1 ▸ hc); subst hc1 hc0
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
    · simp only [beq_self_eq_true, beq_false_of_ne hc1, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
      rw [Nat.mul_div_cancel _ (hcsPos (gt_one_of_lt_ne_one hc hc1)), Nat.mul_mod_left]
      simp only [hc, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  · by_cases hc1 : sC = 1
    · have hc0 : c = 0 := Nat.lt_one_iff.mp (hc1 ▸ hc); subst hc1 hc0
      simp only [beq_false_of_ne hn1, beq_self_eq_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
      rw [Nat.mul_div_cancel _ (hnsPos (gt_one_of_lt_ne_one hn hn1)), Nat.mul_mod_left]
      simp only [hn, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    · have hsNgt := gt_one_of_lt_ne_one hn hn1; have hsCgt := gt_one_of_lt_ne_one hc hc1
      simp only [beq_false_of_ne hn1, beq_false_of_ne hc1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      by_cases hMajor : p.cStride ≥ sN * p.nStride
      · simp only [hMajor, ↓reduceIte]
        rcases stride2_div_mod (y := c) hn (hnsPos hsNgt) hMajor with ⟨hd1, hd2, hm2⟩
        rw [Nat.add_comm (n * p.nStride), hd1, hd2, hm2]
        simp only [hn, hc, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      · simp only [hMajor, ↓reduceIte]
        have hOther : p.nStride ≥ sC * p.cStride := by
          cases hli : p.isL2
          · exact ((hDma hli).2.2.2.2 hsCgt hsNgt).resolve_left hMajor
          · rw [(hL2 hli).1 hsCgt, (hL2 hli).2.2.1 hsNgt]; exact Nat.le_refl _
        rcases stride2_div_mod (y := n) hc (hcsPos hsCgt) hOther with ⟨hd1, hd2, hm2⟩
        rw [hd1, hd2, hm2]; simp only [hn, hc, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte]

private theorem mul_eq_of_gt_one {i dim s1 s2 : Nat}
    (hi : i < dim) (h : dim > 1 → s1 = s2) : i * s1 = i * s2 := by
  by_cases h1 : dim > 1
  · rw [h h1]
  · rw [Nat.lt_one_iff.mp (Nat.lt_of_lt_of_le hi (Nat.le_of_not_gt h1)), Nat.zero_mul, Nat.zero_mul]

private theorem grid_extent_64 {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    (a - 1) * (b * 64) + (b - 1) * 64 + 64 = a * b * 64 := by
  rw [Nat.add_assoc, pred_mul_add hb, pred_mul_add ha, Nat.mul_assoc]

private theorem alignUp64_add_two (k : Nat) : alignUp (2 + k * 64) 64 = (k + 1) * 64 := by
  unfold alignUp
  have hmod : (2 + k * 64) % 64 = 2 := by rw [Nat.add_mul_mod_self_right]
  rw [show (64 == 0) = false from rfl, hmod]
  simp only [Bool.false_eq_true, show (2 == 0) = false from rfl, ↓reduceIte]
  rw [Nat.add_comm 2, Nat.add_assoc, show 2 + (64 - 2) = 64 from rfl, Nat.add_mul, Nat.one_mul]

private theorem read_writePeRedDstRegion_disjoint (buf : Surface UInt16) {p : PeRedDstPort} {sN sC b : Nat}
    (hsN : 0 < sN) (hsC : 0 < sC)
    (hL2 : p.isL2 = true → PeRedL2Strides p sN sC)
    (hbEv : b % 2 = 0) (hDisj : b < p.base ∨ p.base + p.extent sN sC ≤ b)
    (val : Nat → Nat → Option UInt16) :
    (writePeRedDstRegion buf p sN sC (p.extent sN sC) val).getD (b / 2) none = buf.getD (b / 2) none :=
  writePeRedDstRegion_getD_outside buf hsN hsC
    (fun h => let s := hL2 h; ⟨s.1, s.2.2.1⟩) (by rwa [two_mul_div_two hbEv]) val

private theorem peRed_outChw_disjoint_of_inWrittenRow_false {base oc oh b : Nat}
    (hRow : (MemPort.mk .chw base (oh * 64) 64).inWrittenRow oc oh 1 (oc * oh * 64) b = false) :
    b < base ∨ base + oc * oh * 64 ≤ b := by
  by_cases h1 : b < base
  · exact Or.inl h1
  · right; refine Nat.le_of_not_lt fun h2 => ?_
    unfold MemPort.inWrittenRow at hRow
    have hGe := Nat.le_of_not_lt h1
    have hNotOut : (b < base || b ≥ base + oc * oh * 64) = false :=
      Bool.or_eq_false_iff.mpr ⟨decide_eq_false h1, decide_eq_false (Nat.not_le.mpr h2)⟩
    have hOhPos : 0 < oh := Nat.pos_of_ne_zero fun h0 =>
      Nat.not_lt.mpr (by rw [h0, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]; exact hGe) h2
    have hSubLt : b - base < oc * (oh * 64) := by
      rw [← Nat.mul_assoc]; exact Nat.sub_lt_left_of_lt_add hGe (Nat.add_comm _ _ ▸ h2)
    have hCh : (b - base) / (oh * 64) < oc :=
      Nat.div_lt_of_lt_mul (Nat.mul_comm oc (oh * 64) ▸ hSubLt)
    have hY : (b - base) % (oh * 64) / 64 < oh :=
      Nat.div_lt_of_lt_mul (Nat.mul_comm oh 64 ▸ Nat.mod_lt _ (Nat.mul_pos hOhPos (Nat.zero_lt_succ _)))
    simp only [hNotOut, Bool.false_eq_true, ↓reduceIte, hCh, hY, decide_true, Bool.true_and,
      show alignUp (2 * 1) 64 = 64 from rfl] at hRow
    exact absurd (decide_eq_true (Nat.mod_lt _ (Nat.zero_lt_succ 63))) (by rw [hRow]; exact Bool.false_ne_true)

private theorem peRed_dstExtent_eq {inDims outDims : TensorDims} {rc rh : Bool}
    {sN sC : Nat} {dst : PeRedDstPort} {dstReg : MemRegion}
    (hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hsN : sN = (peReduceAxes inDims.c inDims.h rc rh).sN)
    (hsC : sC = (peReduceAxes inDims.c inDims.h rc rh).sC)
    (hOutC : outDims.c = (peReduceAxes inDims.c inDims.h rc rh).outC)
    (hOutH : outDims.h = (peReduceAxes inDims.c inDims.h rc rh).outH)
    (hOutW : outDims.w = 1)
    (hSurfRow1 : surfRow outDims = 64)
    (hSurfPlane1 : surfPlane outDims = outDims.h * 64)
    (hChwExt : alignUp (2 * 1 + (outDims.h - 1) * 64 + (outDims.c - 1) * (outDims.h * 64)) 64 =
      outDims.c * outDims.h * 64)
    (hDstRegL2 : dst.isL2 = true →
      dstReg = { target := .l2, port := { layout := .hcw, base := dst.base, chanStride := 16, rowStride := outDims.c * 16 } })
    (hDstRegDma : dst.isL2 = false →
      (sC = 1 ∨ dst.cStride = peRedOutDmaStride outDims (peReduceAxes inDims.c inDims.h rc rh).axC) ∧
      (sN = 1 ∨ dst.nStride = peRedOutDmaStride outDims (peReduceAxes inDims.c inDims.h rc rh).axN) ∧
      dstReg = { target := dst.target, port := { layout := .chw, base := dst.base, chanStride := surfPlane outDims, rowStride := surfRow outDims } }) :
    dst.extent sN sC = dstReg.port.extent outDims.c outDims.h outDims.w := by
  cases hli : dst.isL2
  · rcases hDstRegDma hli with ⟨hCStr, hNStr, hRegEq⟩
    rw [hRegEq]; unfold PeRedDstPort.extent MemPort.extent
    simp only [hli, Bool.false_eq_true, ↓reduceIte, hOutW, hSurfRow1, hSurfPlane1, hChwExt]
    rw [pred_mul_eq_of_eq_one_or_eq hCStr, pred_mul_eq_of_eq_one_or_eq hNStr, hsN, hsC, hOutC, hOutH]
    cases rc <;> cases rh <;> simp only [peReduceAxes, peRedOutDmaStride, hSurfRow1, hSurfPlane1]
    · by_cases hc1 : inDims.c = 1
      · simp only [hc1, beq_self_eq_true, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.one_mul]; exact pred_mul_add hInPos.2.1
      · simp only [beq_false_of_ne hc1, Bool.false_eq_true, ↓reduceIte]
        rw [hOutH]; simp only [peReduceAxes, beq_false_of_ne hc1, Bool.false_eq_true, ↓reduceIte]; exact grid_extent_64 hInPos.1 hInPos.2.1
    · simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.mul_one, hOutH, peReduceAxes, Nat.one_mul]; exact pred_mul_add hInPos.1
    · simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.one_mul]; exact pred_mul_add hInPos.2.1
    · by_cases hgt : inDims.c > inDims.h <;> simp only [hgt, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.one_mul]
  · rw [hDstRegL2 hli]; unfold PeRedDstPort.extent MemPort.extent; simp only [hli, ↓reduceIte]
    have hProd : sN * sC = outDims.h * outDims.c := by
      rw [hsN, hsC, hOutC, hOutH]; unfold peReduceAxes
      cases rc <;> cases rh
      · by_cases hc1 : inDims.c = 1
        · simp only [hc1, beq_self_eq_true, ↓reduceIte, Nat.one_mul, Nat.mul_one]
        · simp only [beq_false_of_ne hc1, Bool.false_eq_true, ↓reduceIte]
      · rfl
      · dsimp only; exact Nat.mul_comm 1 _
      · by_cases hgt : inDims.c > inDims.h <;> simp only [hgt, ↓reduceIte]
    rw [← Nat.mul_assoc, hProd, Nat.mul_assoc]

private theorem peRed_srcOffset_match {inDims : TensorDims} {rc rh : Bool}
    {sN sC sH sD : Nat} {src : PeRedSrcPort} {srcReg : MemRegion}
    (hsN : sN = (peReduceAxes inDims.c inDims.h rc rh).sN) (hsC : sC = (peReduceAxes inDims.c inDims.h rc rh).sC)
    (hsH : sH = (peReduceAxes inDims.c inDims.h rc rh).sH) (hsD : sD = (peReduceAxes inDims.c inDims.h rc rh).sD)
    (hSrcBase : src.base = srcReg.port.base)
    (hSrcN : sN = 1 ∨ src.nStride = peRedAxisStride srcReg.port (peReduceAxes inDims.c inDims.h rc rh).axN)
    (hSrcC : sC = 1 ∨ src.cStride = peRedAxisStride srcReg.port (peReduceAxes inDims.c inDims.h rc rh).axC)
    (hSrcH : sH = 1 ∨ src.hStride = peRedAxisStride srcReg.port (peReduceAxes inDims.c inDims.h rc rh).axH)
    (hSrcD : sD = 1 ∨ src.dStride = peRedAxisStride srcReg.port (peReduceAxes inDims.c inDims.h rc rh).axD) :
    ∀ n < sN, ∀ c < sC, ∀ h < sH, ∀ d < sD, ∀ x < inDims.w,
      let (lC, lH) := peRedHwToIn inDims.c inDims.h rc rh n c h d
      lC < inDims.c ∧ lH < inDims.h ∧ src.offset n c h d x = srcReg.port.offset lC lH x := by
  intro n hn c hc h hh d hd x _
  have hPortOff : ∀ lC lH, srcReg.port.offset lC lH x = srcReg.port.base + lC * srcReg.port.chanStride + lH * srcReg.port.rowStride + 2 * x := fun _ _ => rfl
  dsimp only [PeRedSrcPort.offset]
  rw [hSrcBase, mul_eq_of_eq_one_or_eq hn hSrcN, mul_eq_of_eq_one_or_eq hc hSrcC, mul_eq_of_eq_one_or_eq hh hSrcH, mul_eq_of_eq_one_or_eq hd hSrcD]
  rw [hsN] at hn; rw [hsC] at hc; rw [hsH] at hh; rw [hsD] at hd
  cases rc <;> cases rh <;> simp only [peReduceAxes, peRedHwToIn, peRedAxisStride] at hn hc hh hd ⊢
  · by_cases hc1 : inDims.c = 1
    · simp only [hc1, beq_self_eq_true, ↓reduceIte] at hn hc hh hd ⊢; rw [hPortOff]
      exact ⟨hc1 ▸ Nat.zero_lt_one, hc, by simp only [Nat.lt_one_iff.mp hn, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]⟩
    · simp only [beq_false_of_ne hc1, Bool.false_eq_true, ↓reduceIte] at hn hc hh hd ⊢
      rw [hPortOff]; simp only [Nat.mul_zero, Nat.add_zero]; exact ⟨hc, hn, by rw [Nat.add_right_comm srcReg.port.base]⟩
  · rw [hPortOff]; simp only [Nat.mul_zero, Nat.add_zero]; exact ⟨hc, hh, trivial⟩
  · rw [hPortOff]; simp only [Nat.mul_zero, Nat.add_zero]; exact ⟨hh, hc, by rw [Nat.add_right_comm srcReg.port.base]⟩
  · by_cases hgt : inDims.c > inDims.h <;> simp only [hgt, ↓reduceIte] at hn hc hh hd ⊢
    · rw [hPortOff]; simp only [Nat.mul_zero, Nat.add_zero]; exact ⟨hh, hd, trivial⟩
    · rw [hPortOff]; simp only [Nat.mul_zero, Nat.add_zero]; exact ⟨hd, hh, by rw [Nat.add_right_comm srcReg.port.base]⟩

private theorem peRed_outMap {inDims outDims : TensorDims} {rc rh : Bool}
    {sN sC sH sD : Nat} {dst : PeRedDstPort} {dstReg : MemRegion}
    (hsN : sN = (peReduceAxes inDims.c inDims.h rc rh).sN)
    (hsC : sC = (peReduceAxes inDims.c inDims.h rc rh).sC)
    (hOutC : outDims.c = (peReduceAxes inDims.c inDims.h rc rh).outC)
    (hOutH : outDims.h = (peReduceAxes inDims.c inDims.h rc rh).outH)
    (hOutW : outDims.w = 1)
    (hSurfRow1 : surfRow outDims = 64)
    (hSurfPlane1 : surfPlane outDims = outDims.h * 64)
    (hDstL2P : dst.isL2 = true → dst.target = .l2 ∧ PeRedL2Strides dst sN sC)
    (hDstRegL2 : dst.isL2 = true →
      dstReg = { target := .l2, port := { layout := .hcw, base := dst.base, chanStride := 16, rowStride := outDims.c * 16 } })
    (hDstRegDma : dst.isL2 = false →
      (sC = 1 ∨ dst.cStride = peRedOutDmaStride outDims (peReduceAxes inDims.c inDims.h rc rh).axC) ∧
      (sN = 1 ∨ dst.nStride = peRedOutDmaStride outDims (peReduceAxes inDims.c inDims.h rc rh).axN) ∧
      dstReg = { target := dst.target, port := { layout := .chw, base := dst.base, chanStride := surfPlane outDims, rowStride := surfRow outDims } }) :
    ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      let (n, c) := peRedOutToHW inDims.c inDims.h rc rh ch.val r.val
      n < sN ∧ c < sC ∧ dstReg.port.offset ch.val r.val col.val = dst.offset n c ∧
      (∀ h < sH, ∀ d < sD,
        peRedHwToIn inDims.c inDims.h rc rh n c h d = peRedLogCoord inDims.c inDims.h rc rh ch.val r.val h d) := by
  intro ch r col
  have hcol0 : col.val = 0 := Nat.lt_one_iff.mp (hOutW ▸ col.isLt)
  have hchLt : ch.val < (peReduceAxes inDims.c inDims.h rc rh).outC := hOutC ▸ ch.isLt
  have hrLt : r.val < (peReduceAxes inDims.c inDims.h rc rh).outH := hOutH ▸ r.isLt
  have hnLt : (peRedOutToHW inDims.c inDims.h rc rh ch.val r.val).1 < sN := by
    rw [hsN]; cases rc <;> cases rh <;> simp only [peReduceAxes, peRedOutToHW] at hchLt hrLt ⊢
    · by_cases hc1 : inDims.c = 1
      · simp only [hc1, beq_self_eq_true, ↓reduceIte]; exact Nat.zero_lt_one
      · simp only [beq_false_of_ne hc1, Bool.false_eq_true, ↓reduceIte] at hrLt ⊢; exact hrLt
    · exact Nat.zero_lt_one
    · exact Nat.zero_lt_one
    · by_cases hgt : inDims.c > inDims.h <;> simp only [hgt, ↓reduceIte, Nat.zero_lt_one]
  have hcLt : (peRedOutToHW inDims.c inDims.h rc rh ch.val r.val).2 < sC := by
    rw [hsC]; cases rc <;> cases rh <;> simp only [peReduceAxes, peRedOutToHW] at hchLt hrLt ⊢
    · by_cases hc1 : inDims.c = 1
      · simp only [hc1, beq_self_eq_true, ↓reduceIte] at hrLt ⊢; exact hrLt
      · simp only [beq_false_of_ne hc1, Bool.false_eq_true, ↓reduceIte] at hchLt ⊢; exact hchLt
    · exact hchLt
    · exact hrLt
    · by_cases hgt : inDims.c > inDims.h <;> simp only [hgt, ↓reduceIte, Nat.zero_lt_one]
  have hLinear : ∀ (cS rS : Nat),
      dst.base + ch.val * cS + r.val * rS =
        dst.base + (peRedOutToHW inDims.c inDims.h rc rh ch.val r.val).1 *
            peRedAxisVal cS rS (peReduceAxes inDims.c inDims.h rc rh).axN +
          (peRedOutToHW inDims.c inDims.h rc rh ch.val r.val).2 *
            peRedAxisVal cS rS (peReduceAxes inDims.c inDims.h rc rh).axC := by
    intro cS rS
    cases rc <;> cases rh <;> simp only [peRedOutToHW, peReduceAxes, peRedAxisVal] at hchLt hrLt ⊢
    · by_cases hc1 : inDims.c = 1
      · simp only [hc1, beq_self_eq_true, ↓reduceIte] at hchLt hrLt ⊢
        simp only [Nat.lt_one_iff.mp hchLt, Nat.zero_mul, Nat.add_zero]
      · simp only [beq_false_of_ne hc1, Bool.false_eq_true, ↓reduceIte] at hchLt hrLt ⊢
        rw [Nat.add_right_comm dst.base]
    · simp only [Nat.lt_one_iff.mp hrLt, Nat.zero_mul, Nat.add_zero]
    · simp only [Nat.lt_one_iff.mp hchLt, Nat.zero_mul, Nat.add_zero]
    · by_cases hgt : inDims.c > inDims.h <;>
        simp only [hgt, ↓reduceIte] at hchLt hrLt ⊢ <;>
        simp only [Nat.lt_one_iff.mp hchLt, Nat.lt_one_iff.mp hrLt, Nat.zero_mul, Nat.add_zero]
  have hOffEq : dstReg.port.offset ch.val r.val col.val =
      dst.offset (peRedOutToHW inDims.c inDims.h rc rh ch.val r.val).1
        (peRedOutToHW inDims.c inDims.h rc rh ch.val r.val).2 := by
    cases hli : dst.isL2
    · rcases hDstRegDma hli with ⟨hCStr, hNStr, hRegEq⟩
      rw [hRegEq]
      simp only [MemPort.offset, PeRedDstPort.offset, hcol0, Nat.mul_zero, Nat.add_zero,
        hSurfRow1, hSurfPlane1]
      rw [mul_eq_of_eq_one_or_eq hcLt hCStr, mul_eq_of_eq_one_or_eq hnLt hNStr]
      have hAxisEq : ∀ a, peRedOutDmaStride outDims a = peRedAxisVal (outDims.h * 64) 64 a := fun a => by
        cases a <;> simp only [peRedOutDmaStride, peRedAxisVal, hSurfRow1, hSurfPlane1]
      rw [hAxisEq, hAxisEq]
      exact hLinear (outDims.h * 64) 64
    · rcases hDstL2P hli with ⟨_, hC1, _, hN1, _⟩
      rw [hDstRegL2 hli]
      simp only [MemPort.offset, PeRedDstPort.offset, hcol0, Nat.mul_zero, Nat.add_zero]
      rw [mul_eq_of_gt_one hcLt hC1, mul_eq_of_gt_one hnLt hN1, hsC,
        show outDims.c * 16 = (peReduceAxes inDims.c inDims.h rc rh).outC * 16 by rw [hOutC]]
      refine (hLinear 16 ((peReduceAxes inDims.c inDims.h rc rh).outC * 16)).trans ?_
      cases rc <;> cases rh <;> simp only [peRedOutToHW, peReduceAxes, peRedAxisVal] at hchLt hrLt ⊢
      · by_cases hc1 : inDims.c = 1
        · simp only [hc1, beq_self_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
        · simp only [beq_false_of_ne hc1, Bool.false_eq_true, ↓reduceIte]
      · simp only [Nat.zero_mul, Nat.add_zero]
      · simp only [Nat.zero_mul, Nat.add_zero]
      · by_cases hgt : inDims.c > inDims.h <;>
          simp only [hgt, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
  refine ⟨hnLt, hcLt, hOffEq, fun h _ d _ => ?_⟩
  cases rc <;> cases rh <;> simp only [peRedHwToIn, peRedLogCoord, peReduceAxes] at hchLt hrLt ⊢
  by_cases hc1 : inDims.c = 1
  · simp only [hc1, beq_self_eq_true, ↓reduceIte] at hchLt ⊢
    rw [Nat.lt_one_iff.mp hchLt]
  · simp only [beq_false_of_ne hc1, Bool.false_eq_true, ↓reduceIte]

private theorem peRed_singleton_out_snd_eq {out0 : ValidatedSurface} {y1 y2 : Surface UInt16}
    (h : (#[(out0, y1)] : Array (ValidatedSurface × Surface UInt16)) = #[(out0, y2)]) : y1 = y2 :=
  (Prod.mk.inj (List.cons.inj (Array.mk.inj h)).1).2
private theorem peRed_singleton_out_any (out0 : ValidatedSurface) (y : Surface UInt16) :
    (#[(out0, y)] : Array (ValidatedSurface × Surface UInt16)).any (fun p => p.1.sect.addr == out0.sect.addr) = true := by
  rw [← Array.any_toList]; exact List.any_eq_true.mpr ⟨(out0, y), List.mem_singleton_self _, beq_self_eq_true _⟩
private theorem peRed_readBuf_outputSurf {st : ProgState} {out0 : ValidatedSurface} {y : Surface UInt16} {sp : Nat}
    (h : st.outputs = #[(out0, y)]) : st.readBuf (.outputSurf out0.sect.addr sp) = .ok y := by
  simp only [ProgState.readBuf, h, Array.find?_singleton, beq_self_eq_true, ↓reduceIte]

private theorem peRed_writeStep
    {out0 : ValidatedSurface} {outDims : TensorDims} {sN sC : Nat} {dst : PeRedDstPort} {dstReg : MemRegion}
    {st : ProgState} {valFn : Nat → Nat → Option UInt16} {outT : Tensor UInt16 outDims}
    (hsN : 0 < sN) (hsC : 0 < sC) (hOutW : outDims.w = 1)
    (hSurfRow1 : surfRow outDims = 64) (hSurfPlane1 : surfPlane outDims = outDims.h * 64)
    (hChwExt : alignUp (2 * 1 + (outDims.h - 1) * 64 + (outDims.c - 1) * (outDims.h * 64)) 64 = outDims.c * outDims.h * 64)
    (hExtEq : dst.extent sN sC = dstReg.port.extent outDims.c outDims.h outDims.w)
    (hDstTgtEq : dstReg.target = dst.target)
    (hDstRegDma : dst.isL2 = false →
      dstReg = { target := dst.target, port := { layout := .chw, base := dst.base, chanStride := surfPlane outDims, rowStride := surfRow outDims } })
    (hDstL2Tgt : dst.isL2 = true → dst.target = .l2)
    (hDstDmaNoIn : dst.isL2 = false → ∀ a sp, dst.target ≠ .inputSurf a sp)
    (hDstL2Str : dst.isL2 = true → PeRedL2Strides dst sN sC)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hOutMatch : (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true) = true)
    (hReadSame : ∀ (buf : Surface UInt16) (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      (writePeRedDstRegion buf dst sN sC (dst.extent sN sC) valFn).getD
        (dstReg.port.offset ch.val r.val col.val / 2) none = some (outT ch r col))
    (hPresDisj : ∀ (buf : Surface UInt16) (liveReg : MemRegion) (liveD : TensorDims) (liveT : Tensor UInt16 liveD),
      RegionValid liveReg liveD →
      (dstReg.port.base + dstReg.port.extent outDims.c outDims.h outDims.w ≤ liveReg.port.base ∨
        liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w ≤ dstReg.port.base) →
      (∀ (ch : Fin liveD.c) (r : Fin liveD.h) (col : Fin liveD.w),
        buf.getD (liveReg.port.offset ch.val r.val col.val / 2) none = some (liveT ch r col)) →
      ∀ (ch : Fin liveD.c) (r : Fin liveD.h) (col : Fin liveD.w),
        (writePeRedDstRegion buf dst sN sC (dst.extent sN sC) valFn).getD
          (liveReg.port.offset ch.val r.val col.val / 2) none = some (liveT ch r col)) :
    ∃ st', st.writePeRedBuf dst sN sC valFn = .ok st' ∧ (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dstReg outDims outT ∧ OutputsPreservedOutside out0 dstReg outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dstReg outDims liveReg liveD = true → RegionMatches st' liveReg liveD liveT) := by
  have hNonOutPres : ∀ (st' : ProgState), st'.inputs = st.inputs → st'.outputs = st.outputs →
      OutputsPreservedOutside out0 dstReg outDims st st' := fun _ hi ho =>
    ⟨hi, fun _ => ho, fun _ _ hy1 hy2 _ _ _ _ => by rw [ho] at hy2; cases hy1.symm.trans hy2; rfl⟩
  have hFrameOf : ∀ {st' : ProgState},
      (∀ liveTgt buf, st.readBuf liveTgt = .ok buf → st'.readBuf liveTgt = .ok buf ∨
        (targetsAlias dstReg.target liveTgt = true ∧ st'.readBuf liveTgt = .ok (writePeRedDstRegion buf dst sN sC (dst.extent sN sC) valFn))) →
      ∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dstReg outDims liveReg liveD = true → RegionMatches st' liveReg liveD liveT := by
    intro st' hRf liveReg liveD liveT hLiveV ⟨buf, hRead, hMatch⟩ hDisj
    rcases hRf liveReg.target buf hRead with hSameRd | ⟨hAlias, hWrit⟩
    · exact ⟨buf, hSameRd, hMatch⟩
    · unfold regionDisjointFromWrite at hDisj
      simp only [hAlias, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hDisj
      exact ⟨_, hWrit, hPresDisj buf liveReg liveD liveT hLiveV hDisj hMatch⟩
  rcases hOuts with ⟨y0, hy0⟩
  cases ht : dst.target with
  | inputSurf a sp =>
    cases hli : dst.isL2
    · exact absurd ht (hDstDmaNoIn hli a sp)
    · cases (hDstL2Tgt hli).symm.trans ht
  | outputSurf addr sp =>
    simp only [ht, beq_iff_eq] at hOutMatch; subst hOutMatch
    have hIsL2F : dst.isL2 = false := by cases hli : dst.isL2 with | false => rfl | true => cases (hDstL2Tgt hli).symm.trans ht
    let y' := writePeRedDstRegion y0 dst sN sC (dst.extent sN sC) valFn
    let st' : ProgState := { st with outputs := #[(out0, y')] }
    have hTgtEq : dstReg.target = .outputSurf out0.sect.addr sp := hDstTgtEq.trans ht
    refine ⟨st', by
        unfold ProgState.writePeRedBuf; rw [ht, hy0]; dsimp only
        rw [peRed_singleton_out_any out0 y0]; simp only [↓reduceIte, Array.map_singleton, beq_self_eq_true, st', y'],
      ⟨y', rfl⟩, ⟨y', hTgtEq.symm ▸ peRed_readBuf_outputSurf (st := st') rfl, hReadSame y0⟩,
      ⟨rfl, fun hne => absurd hTgtEq (hne _ _), fun y1 y2 hy1 hy2 b hbEv _ hRow => by
        rw [← peRed_singleton_out_snd_eq (hy0.symm.trans hy1), ← peRed_singleton_out_snd_eq hy2]
        have hRegEq := hDstRegDma hIsL2F
        rw [hRegEq, hSurfRow1, hSurfPlane1, hOutW, show (MemPort.mk .chw dst.base (outDims.h * 64) 64).extent outDims.c outDims.h 1 = outDims.c * outDims.h * 64 from hChwExt] at hRow
        have hDisjB := peRed_outChw_disjoint_of_inWrittenRow_false hRow
        rw [← (by rw [hExtEq, hRegEq, hSurfRow1, hSurfPlane1, hOutW]; exact hChwExt : dst.extent sN sC = outDims.c * outDims.h * 64)] at hDisjB
        exact read_writePeRedDstRegion_disjoint y0 hsN hsC hDstL2Str hbEv hDisjB valFn⟩,
      hFrameOf fun liveTgt buf hRead => ?_⟩
    cases liveTgt with
    | inputSurf _ _ | l2 | scratch _ => exact Or.inl hRead
    | outputSurf a2 _ =>
      by_cases ha : a2 = out0.sect.addr
      · subst ha; rw [← ok_eq_of_eq_ok (peRed_readBuf_outputSurf hy0) hRead]
        exact Or.inr ⟨by rw [hTgtEq]; exact beq_self_eq_true _, peRed_readBuf_outputSurf (st := st') rfl⟩
      · simp only [ProgState.readBuf, hy0, Array.find?_singleton, beq_eq_false_iff_ne.mpr (Ne.symm ha)] at hRead; cases hRead
  | l2 =>
    let st' : ProgState := { st with l2 := writePeRedDstRegion st.l2 dst sN sC (dst.extent sN sC) valFn }
    have hTgtEq : dstReg.target = .l2 := hDstTgtEq.trans ht
    refine ⟨st', by unfold ProgState.writePeRedBuf; rw [ht], ⟨y0, hy0⟩, ⟨st'.l2, hTgtEq.symm ▸ rfl, hReadSame st.l2⟩,
      hNonOutPres st' rfl rfl, hFrameOf fun liveTgt buf hRead => by
        cases liveTgt with | l2 => cases hRead; exact Or.inr ⟨hTgtEq.symm ▸ rfl, rfl⟩ | _ => exact Or.inl hRead⟩
  | scratch sz =>
    let st' : ProgState := { st with scratch := writePeRedDstRegion st.scratch dst sN sC (dst.extent sN sC) valFn }
    have hTgtEq : dstReg.target = .scratch sz := hDstTgtEq.trans ht
    refine ⟨st', by unfold ProgState.writePeRedBuf; rw [ht], ⟨y0, hy0⟩, ⟨st'.scratch, hTgtEq.symm ▸ rfl, hReadSame st.scratch⟩,
      hNonOutPres st' rfl rfl, hFrameOf fun liveTgt buf hRead => by
        cases liveTgt with | scratch _ => cases hRead; exact Or.inr ⟨hTgtEq.symm ▸ rfl, rfl⟩ | _ => exact Or.inl hRead⟩

private theorem peRed_ovl_step {α : Type} {c1 c2 : Bool} {e k : Except String α}
    (hGuard : (!c1 || c2) = true) :
    (if c1 = true then if (!c2) = true then e else k else k) = k := by
  cases c1 with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_or] at hGuard
    simp only [hGuard, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

theorem validateDagPeReduce_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {taskId : Nat} {ws : Array DecodedWrite}
    {inDims outDims : TensorDims} {rc rh : Bool} {kind : PeReduceKind}
    {srcReg dstReg : MemRegion} {stages : List L2Range}
    {st : ProgState} {t : Tensor UInt16 inDims}
    (hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg inDims t)
    (hVal : validateDagPeReduce info out0 taskId ws inDims outDims rc rh kind srcReg =
      .ok (dstReg, stages)) :
    let outT := peReduceEvalTensor inDims outDims rc rh kind t
    RegionValid dstReg outDims ∧
    ∃ st', Machine.stepPeReduce info ws st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dstReg outDims outT ∧
      OutputsPreservedOutside out0 dstReg outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dstReg outDims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  intro outT
  unfold validateDagPeReduce at hVal
  refine ebind3 hVal fun _ dTuple _ hKnown hDims hDimsEq hVal1 => ?_; clear hVal
  have hKnown := requireNone_ok_dag hKnown
  rcases dTuple with ⟨sN, sC, sH, sD, w⟩; dsimp only at hDimsEq hVal1
  have hDimsEq := guardOk_ok_dag hDimsEq; simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq
  rcases hDimsEq with ⟨⟨⟨⟨⟨⟨⟨hsN, hsC⟩, hsH⟩, hsD⟩, rfl⟩, hOutC⟩, hOutH⟩, hOutW⟩
  refine ebind6 hVal1 fun tgtCfg _ peComW mode _ th hTgtReg hTgt0 hPeComReg hModeDec hModeEq hTh hVal2 => ?_; clear hVal1
  have hTgt0 := beq_iff_eq.mp (guardOk_ok_dag hTgt0); have hModeEq := beq_iff_eq.mp (guardOk_ok_dag hModeEq)
  refine ebind4 hVal2 fun peK _ dKind _ hPeTile hSrc2 hKindDec hKindEq hVal3 => ?_; clear hVal2
  have hKindEq : dKind = kind := peReduceKind_eq_of_beq (guardOk_ok_dag hKindEq); subst dKind
  refine ebind6 hVal3 fun src _ dst _ dstReg0 _ hDecSrc hSrcMatch hDecDst hOutMatch hDstRegMake hOvlGuard hVal4 => ?_; clear hVal3
  have hSrcMatch := guardOk_ok_dag hSrcMatch
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hSrcMatch
  rcases hSrcMatch with ⟨⟨⟨⟨⟨⟨hSrcTgt, hSrcBase⟩, _⟩, hSrcN⟩, hSrcC⟩, hSrcH⟩, hSrcD⟩
  have hSrcTgtEq : src.target = srcReg.target := memTarget_eq_of_beq hSrcTgt
  have hOutMatch := guardOk_ok_dag hOutMatch; have hOvlGuard := guardOk_ok_dag hOvlGuard
  refine ebind3 hVal4 fun srcStage? dstStage? uL2 hDecSrcSt hDecDstSt hL2Ok hPure => ?_; clear hVal4
  cases uL2; rcases Prod.mk.inj (except_pure_ok hPure) with ⟨hDstRegEq, rfl⟩; subst dstReg0; clear hPure
  obtain ⟨hBase64, hDstL2P, hDstDmaP⟩ := decodePeRedDstPort_props hDecDst
  have hDstRegInfo :
      dstReg.target = dst.target ∧ dstReg.port.base = dst.base ∧
      (dst.isL2 = true → dstReg = { target := .l2, port := { layout := .hcw, base := dst.base, chanStride := 16, rowStride := outDims.c * 16 } }) ∧
      (dst.isL2 = false →
        (sC = 1 ∨ dst.cStride = peRedOutDmaStride outDims (peReduceAxes inDims.c inDims.h rc rh).axC) ∧
        (sN = 1 ∨ dst.nStride = peRedOutDmaStride outDims (peReduceAxes inDims.c inDims.h rc rh).axN) ∧
        dstReg = { target := dst.target, port := { layout := .chw, base := dst.base, chanStride := surfPlane outDims, rowStride := surfRow outDims } }) := by
    unfold validatePeRedDstReg at hDstRegMake
    cases hli : dst.isL2 with
    | false =>
      simp only [hli, Bool.false_eq_true, ↓reduceIte] at hDstRegMake
      exact ebind hDstRegMake fun _ hStrG hPureD => by
        have hStrG := guardOk_ok_dag hStrG
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hStrG
        cases except_pure_ok hPureD
        exact ⟨rfl, rfl, (fun hc => by cases hc), fun _ => ⟨hStrG.1, hStrG.2, rfl⟩⟩
    | true =>
      simp only [hli, ↓reduceIte] at hDstRegMake; cases except_pure_ok hDstRegMake
      exact ⟨(hDstL2P hli).1.symm, rfl, (fun _ => rfl), fun hc => by cases hc⟩
  clear hDstRegMake
  have hsPos : 0 < sN ∧ 0 < sC ∧ 0 < sH ∧ 0 < sD := by
    generalize hrc : rc = rc'; generalize hrh : rh = rh'
    rw [hrc, hrh] at hsN hsC hsH hsD
    rw [hsN, hsC, hsH, hsD]; unfold peReduceAxes
    cases rc' <;> cases rh' <;> dsimp only
    · by_cases hc1 : inDims.c = 1
      · simp only [hc1, beq_self_eq_true, ↓reduceIte]; exact ⟨Nat.zero_lt_one, hInPos.2.1, Nat.zero_lt_one, Nat.zero_lt_one⟩
      · simp only [beq_false_of_ne hc1, Bool.false_eq_true, ↓reduceIte]; exact ⟨hInPos.2.1, hInPos.1, Nat.zero_lt_one, Nat.zero_lt_one⟩
    · exact ⟨Nat.zero_lt_one, hInPos.1, hInPos.2.1, Nat.zero_lt_one⟩
    · exact ⟨Nat.zero_lt_one, hInPos.2.1, hInPos.1, Nat.zero_lt_one⟩
    · by_cases hgt : inDims.c > inDims.h <;> simp only [hgt, ↓reduceIte]
      · exact ⟨Nat.zero_lt_one, Nat.zero_lt_one, hInPos.1, hInPos.2.1⟩
      · exact ⟨Nat.zero_lt_one, Nat.zero_lt_one, hInPos.2.1, hInPos.1⟩
  have hSurfRow1 : surfRow outDims = 64 := by unfold surfRow; rw [hOutW]; rfl
  have hSurfPlane1 : surfPlane outDims = outDims.h * 64 := by unfold surfPlane; rw [hSurfRow1]
  have hDstV : RegionValid dstReg outDims := by
    refine ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, ?_⟩
    cases hli : dst.isL2
    · rw [(hDstRegInfo.2.2.2 hli).2.2]; unfold memPortStridesOk; dsimp only; rw [hSurfRow1, hSurfPlane1, hOutW]
      exact ⟨hBase64, rfl, mul_mod_zero_of_right rfl, Nat.le_of_ble_eq_true rfl, Nat.le_refl _⟩
    · rw [hDstRegInfo.2.2.1 hli]; unfold memPortStridesOk; dsimp only; rw [hOutW]
      exact ⟨hBase64, rfl, mul_mod_zero_of_right rfl, Nat.le_of_ble_eq_true rfl, Nat.le_refl _⟩
  have hChwExt : alignUp (2 * 1 + (outDims.h - 1) * 64 + (outDims.c - 1) * (outDims.h * 64)) 64 = outDims.c * outDims.h * 64 := by
    rw [show 2 * 1 + (outDims.h - 1) * 64 + (outDims.c - 1) * (outDims.h * 64) = 2 + ((outDims.h - 1) + (outDims.c - 1) * outDims.h) * 64 by
        rw [Nat.mul_one, Nat.add_assoc, Nat.add_mul, Nat.mul_assoc],
      alignUp64_add_two, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_assoc, Nat.add_comm ((outDims.h - 1) * 64), Nat.add_assoc]
    exact grid_extent_64 hOutPos.1 hOutPos.2.1
  have hExtEq : dst.extent sN sC = dstReg.port.extent outDims.c outDims.h outDims.w :=
    peRed_dstExtent_eq hInPos hsN hsC hOutC hOutH hOutW hSurfRow1 hSurfPlane1 hChwExt hDstRegInfo.2.2.1 hDstRegInfo.2.2.2
  rcases hSrcM with ⟨srcBuf, hReadSrc0, hSrcElem0⟩
  have hReadSrc : st.readBuf src.target = .ok srcBuf := hSrcTgtEq ▸ hReadSrc0
  have hSrcOffset := peRed_srcOffset_match hsN hsC hsH hsD hSrcBase hSrcN hSrcC hSrcH hSrcD
  have hAllRead : (List.range sN).all (fun n => (List.range sC).all fun c =>
      (List.range sH).all fun h => (List.range sD).all fun d =>
      (List.range inDims.w).all fun x => (srcBuf.getD (src.offset n c h d x / 2) none).isSome) = true := by
    simp only [List.all_eq_true, List.mem_range]; intro n hn c hc h hh d hd x hx
    rcases hSrcOffset n hn c hc h hh d hd x hx with ⟨hlC, hlH, hOff⟩
    rw [hOff, hSrcElem0 ⟨_, hlC⟩ ⟨_, hlH⟩ ⟨x, hx⟩]; rfl
  have hOutMap := peRed_outMap (sH := sH) (sD := sD) hsN hsC hOutC hOutH hOutW hSurfRow1 hSurfPlane1
    hDstL2P hDstRegInfo.2.2.1 hDstRegInfo.2.2.2
  let valFn (n c : Nat) : Option UInt16 :=
    some (evalPeReduceCell sH sD inDims.w kind fun h d x => (srcBuf.getD (src.offset n c h d x / 2) none).getD 0x0000)
  have hReadSame : ∀ (buf : Surface UInt16) (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      (writePeRedDstRegion buf dst sN sC (dst.extent sN sC) valFn).getD
        (dstReg.port.offset ch.val r.val col.val / 2) none = some (outT ch r col) := by
    intro buf ch r col; rcases hOutMap ch r col with ⟨hn, hc, hOff, hCoordEq⟩
    have hEv := memPort_offset_even hDstV.2.2.2 ch.val r.val col.val
    have hBe := memPort_base_ext_even hDstV.2.2.2
    rcases memPort_offset_bounds hDstV.2.2.2 ch.isLt r.isLt col.isLt with ⟨_, hLt⟩
    have hIdxLt : dstReg.port.offset ch.val r.val col.val / 2 < max buf.size ((dst.base + dst.extent sN sC) / 2) := by
      rw [hExtEq, ← hDstRegInfo.2.1]
      exact Nat.lt_of_lt_of_le (div2_lt_of_lt_even hBe (Nat.lt_of_succ_lt hLt)) (Nat.le_max_right _ _)
    rw [Array.getD_eq_getD_getElem?, writePeRedDstRegion, Array.getElem?_ofFn, dite_eq_left_of_eq_true (eq_true hIdxLt)]
    simp only [Option.getD_some]
    rw [two_mul_div_two hEv, hOff, peRedDstPort_coordOf_offset (fun h => (hDstL2P h).2) (fun h => (hDstDmaP h).2) hn hc]
    dsimp only [valFn, outT, peReduceEvalTensor]
    rw [hsH, hsD]; apply congrArg some; apply evalPeReduceCell_read_congr
    intro h hh d hd x hx
    rcases hSrcOffset _ hn _ hc h (hsH ▸ hh) d (hsD ▸ hd) x hx with ⟨hlC, hlH, hOff2⟩
    rw [hOff2, hSrcElem0 ⟨_, hlC⟩ ⟨_, hlH⟩ ⟨x, hx⟩, Option.getD_some]
    have hCEq := hCoordEq h (hsH ▸ hh) d (hsD ▸ hd)
    have hL1 := congrArg Prod.fst hCEq; have hL2 := congrArg Prod.snd hCEq
    clear hCEq hCoordEq hOutMap hSrcOffset hAllRead hReadSrc hReadSrc0 hExtEq hChwExt hDstV
      hSurfPlane1 hSurfRow1 hsPos hDstRegInfo hBase64 hDstL2P hDstDmaP hL2Ok hDecDstSt hDecSrcSt
      hOvlGuard hOutMatch hSrcTgtEq hSrcBase hSrcN hSrcC hSrcH hSrcD hDecDst hDecSrc hKindDec
      hSrc2 hPeTile hTh hModeEq hModeDec hPeComReg hTgt0 hTgtReg hDims hKnown hOuts hOutPos hInPos
      hsN hsC hOutC hOutH hOutW hOff hOff2 hEv hBe hLt hIdxLt
    cases rc <;> cases rh <;> dsimp only [peRedOutToHW, peRedLogCoord] at hL1 hL2 hlC hlH ⊢
    · rw [dite_eq_left_of_eq_true (eq_true ⟨hL1 ▸ hlC, hL2 ▸ hlH, hx⟩)]
      congr 1 <;> (apply Fin.ext; first | exact hL1 | exact hL2 | rfl)
    · rw [dite_eq_left_of_eq_true (eq_true ⟨hL1 ▸ hlC, hL2 ▸ hlH, hx⟩)]
    · rw [dite_eq_left_of_eq_true (eq_true ⟨hL1 ▸ hlC, hL2 ▸ hlH, hx⟩)]
    · by_cases hgt : inDims.c > inDims.h <;> simp only [hgt, ↓reduceIte] at hL1 hL2 ⊢ <;>
        rw [dite_eq_left_of_eq_true (eq_true ⟨hL1 ▸ hlC, hL2 ▸ hlH, hx⟩)]
  have hPresDisj : ∀ (buf : Surface UInt16) (liveReg : MemRegion) (liveD : TensorDims) (liveT : Tensor UInt16 liveD),
      RegionValid liveReg liveD →
      (dstReg.port.base + dstReg.port.extent outDims.c outDims.h outDims.w ≤ liveReg.port.base ∨
        liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w ≤ dstReg.port.base) →
      (∀ (ch : Fin liveD.c) (r : Fin liveD.h) (col : Fin liveD.w),
        buf.getD (liveReg.port.offset ch.val r.val col.val / 2) none = some (liveT ch r col)) →
      ∀ (ch : Fin liveD.c) (r : Fin liveD.h) (col : Fin liveD.w),
        (writePeRedDstRegion buf dst sN sC (dst.extent sN sC) valFn).getD
          (liveReg.port.offset ch.val r.val col.val / 2) none = some (liveT ch r col) := by
    intro buf liveReg liveD liveT hLiveV hRange hM ch r col
    rcases memPort_offset_bounds hLiveV.2.2.2 ch.isLt r.isLt col.isLt with ⟨hbLo, hbHi⟩
    have hDisjB : liveReg.port.offset ch.val r.val col.val < dst.base ∨ dst.base + dst.extent sN sC ≤ liveReg.port.offset ch.val r.val col.val := by
      rw [hExtEq, ← hDstRegInfo.2.1]
      exact hRange.elim (fun h => Or.inr (Nat.le_trans h hbLo)) (fun h => Or.inl (Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hbHi) h))
    rw [read_writePeRedDstRegion_disjoint buf hsPos.1 hsPos.2.1 (fun h => (hDstL2P h).2) (memPort_offset_even hLiveV.2.2.2 _ _ _) hDisjB valFn]
    exact hM ch r col
  obtain ⟨st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ :=
    peRed_writeStep hsPos.1 hsPos.2.1 hOutW hSurfRow1 hSurfPlane1 hChwExt hExtEq
      hDstRegInfo.1 (fun h => (hDstRegInfo.2.2.2 h).2.2) (fun h => (hDstL2P h).1)
      (fun h => (hDstDmaP h).1) (fun h => (hDstL2P h).2) hOuts hOutMatch hReadSame hPresDisj
  have hDstStageDisj : dstReg.target = .l2 →
      ∀ r ∈ srcStage?.toList ++ dstStage?.toList,
        r.disjoint { lo := dstReg.port.base, hi := dstReg.port.base + dstReg.port.extent outDims.c outDims.h outDims.w } = true := by
    intro hL2 r hr
    have hDstTgtL2 : dst.target = .l2 := hDstRegInfo.1.symm.trans hL2
    have hDstNone : dstStage? = none := by
      unfold decodePeRedDstStage at hDecDstSt; rw [hDstTgtL2] at hDecDstSt; exact (except_pure_ok hDecDstSt).symm
    subst hDstNone; simp only [Option.toList_none, List.append_nil] at hr
    cases hss : srcStage? with
    | none => rw [hss] at hr; cases hr
    | some s =>
      simp only [hss, Option.toList_some, List.mem_singleton] at hr; subst hr
      rw [hDstRegInfo.2.1, ← hExtEq]
      simp only [hss, hDstTgtL2, Option.map_some, Option.map_none,
        Option.toList_some, Option.toList_none, List.append_nil] at hL2Ok
      exact checkIntraTaskL2_append hL2Ok (List.mem_append_right _ (List.mem_singleton_self _))
        (List.mem_singleton_self _) (Or.inl rfl)
  refine ⟨hDstV, { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) }, ?_, hOuts',
    regionMatches_poisonL2 hDstV hDstM hDstStageDisj, hOutPres,
    fun liveReg liveD liveT hLiveV hLiveM hDisj hStDisj =>
      regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj⟩
  · clear hReadSame hPresDisj hFrame hOutMap hSrcOffset hDstRegInfo hChwExt hDstStageDisj
      hOutPres hDstM hDstV hOuts' hSrcElem0 hReadSrc0 hBase64 hDstL2P hDstDmaP hExtEq hSurfRow1
      hSurfPlane1 hsPos hSrcTgtEq hSrcBase hSrcN hSrcC hSrcH hSrcD hsN hsC hsH hsD hOutC hOutH hOutW
      hInPos hOutPos hOuts hOutMatch
    unfold Machine.stepPeReduce; dsimp only [valFn] at hWb
    rw [Bool.or_assoc] at hOvlGuard
    have hL2Step : checkIntraTaskL2
        ((match src.target with
          | .l2 => [{ range := { lo := src.base, hi := src.base + src.extent sN sC sH sD inDims.w }, isWrite := false }]
          | _ => []) ++
         (srcStage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
         (match dst.target with
          | .l2 => [{ range := { lo := dst.base, hi := dst.base + dst.extent sN sC }, isWrite := true }]
          | _ => []) ++
         (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList) = .ok () := by
      cases hst : src.target <;> cases hdt : dst.target <;> (simp only [hst, hdt] at hL2Ok; exact hL2Ok)
    rw [hKnown]; dsimp only
    apply except_bind_eq_ok hDims; dsimp only
    apply except_bind_eq_ok hTgtReg; apply except_bne_eq_ok hTgt0
    apply except_bind_eq_ok hPeComReg; apply except_bind_eq_ok hModeDec; apply except_bne_eq_ok hModeEq
    apply except_bind_eq_ok hTh; apply except_bind_eq_ok hPeTile
    cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) <;> (
      try (dsimp only; apply except_bne_eq_ok (checkDisabledSrc2_elim hSrc2 _ hs2))
      apply except_bind_eq_ok hKindDec; apply except_bind_eq_ok hDecSrc; apply except_bind_eq_ok hDecDst
      rw [peRed_ovl_step hOvlGuard]
      apply except_bind_eq_ok hDecSrcSt
      unfold decodePeRedDstStage at hDecDstSt
      cases hdt : dst.target with
      | l2 =>
        rw [hdt] at hDecDstSt hL2Step
        have hNone : dstStage? = none := (except_pure_ok hDecDstSt).symm
        subst hNone; dsimp only
        exact except_bind_eq_ok (rfl : (pure none : Except String (Option L2Range)) = .ok none) <|
          except_bind_eq_ok hL2Step <| except_bind_eq_ok hReadSrc <|
          except_not_eq_ok hAllRead <| except_bind_eq_ok hWb rfl
      | inputSurf _ | outputSurf _ | scratch =>
        rw [hdt] at hDecDstSt hL2Step
        exact ebind hDecDstSt fun resW hResReg hResSt =>
          except_bind_eq_ok hResReg <| except_bind_eq_ok hResSt <|
            except_bind_eq_ok hL2Step <| except_bind_eq_ok hReadSrc <|
            except_not_eq_ok hAllRead <| except_bind_eq_ok hWb rfl)

theorem validateDagNeChannelReduce_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {taskId : Nat} {ws : Array DecodedWrite}
    {inDims outDims : TensorDims} {kind : NeChannelReduceKind}
    {srcReg dst : MemRegion} {stages : List L2Range}
    {st : ProgState} {t : Tensor UInt16 inDims}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg inDims t)
    (hVal : validateDagNeChannelReduce info out0 taskId ws inDims outDims kind srcReg =
      .ok (dst, stages)) :
    let readIn (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let outT : Tensor UInt16 outDims := fun _ r col =>
      evalNeChannelReducePixel inDims.c kind readIn r.val col.val
    RegionValid dst outDims ∧
    ∃ st', Machine.stepNeChannelReduce info ws st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst outDims outT ∧
      OutputsPreservedOutside out0 dst outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst outDims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  intro readIn outT
  unfold validateDagNeChannelReduce at hVal
  refine ebind3 hVal fun _ dTuple _ hKnown hDims hDimsEq hVal1 => ?_; clear hVal
  have hKnown := requireNone_ok_dag hKnown
  rcases dTuple with ⟨cin, h, w⟩; dsimp only at hDimsEq hVal1
  have hDimsEq := guardOk_ok_dag hDimsEq; simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq
  rcases hDimsEq with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hOutC⟩, hOutH⟩, hOutW⟩
  refine ebind5 hVal1 fun tgtCfg _ dwW chanCount _ hTgtReg hTgtEq hDwReg hChanDec hChanEq hVal2 => ?_; clear hVal1
  have hTgtEq := beq_iff_eq.mp (guardOk_ok_dag hTgtEq); have hChanEq := beq_iff_eq.mp (guardOk_ok_dag hChanEq)
  refine ebind4 hVal2 fun neComW nKind wide3x3 _ hNeComReg hKindDec hWideDec hNcOk hVal3 => ?_; clear hVal2
  have hNcOk := guardOk_ok_dag hNcOk; simp only [Bool.and_eq_true, beq_iff_eq] at hNcOk
  rcases hNcOk with ⟨rfl, rfl⟩
  refine ebind5 hVal3 fun neTileW ocg _ th _ hNeTileReg hOcgDec hOcg3 hTh hSrc2 hVal4 => ?_; clear hVal3
  have hOcg3 := beq_iff_eq.mp (guardOk_ok_dag hOcg3)
  refine ebind6 hVal4 fun dKind _ src _ dst' _ hKindDec2 hKindEq hDecSrc hSrcEq hDecDst hOutMatch hVal5 => ?_; clear hVal4
  have hKindEq : dKind = kind := neChannelReduceKind_eq_of_beq (guardOk_ok_dag hKindEq); subst dKind
  have hSrcEq := guardOk_ok_dag hSrcEq; have hOutMatch := guardOk_ok_dag hOutMatch
  refine ebind4 hVal5 fun _ srcStage? dstStage? _ hSrcDstDisj hDecSrcSt hDecDstSt hL2Ok hPure => ?_; clear hVal5
  cases except_pure_ok hPure; clear hPure
  rcases decodeResMemPort_props_dag hDecDst with ⟨hDstStr, hNotIn⟩
  have hDstV : RegionValid dst outDims := ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, by rw [hOutC, hOutH, hOutW]; exact hDstStr⟩
  rcases hSrcM with ⟨srcBuf, hReadSrc0, hSrcElem0⟩
  have hReadSrc : st.readBuf src.target = .ok srcBuf := (memRegionEquiv_elim hSrcEq).1 ▸ hReadSrc0
  have hSrcElem : ∀ (ch : Nat) (hch : ch < inDims.c) (y : Nat) (hy : y < inDims.h) (x : Nat) (hx : x < inDims.w),
      srcBuf.getD (src.port.offset ch y x / 2) none = some (t ⟨ch, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩) := fun ch hch y hy x hx => by
    rw [memRegionEquiv_offset (d := inDims) hSrcEq hch hy]; exact hSrcElem0 ⟨ch, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩
  have hAllRead : Machine.allCoords inDims.c inDims.h inDims.w
      (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).isSome) = true :=
    allCoords_true_dag _ _ _ _ fun ch hch y hy x hx => by rw [hSrcElem ch hch y hy x hx]; rfl
  let valFn (_ oy ox : Nat) : Option UInt16 :=
    some (evalNeChannelReducePixel inDims.c kind
      (fun c y x => (srcBuf.getD (src.port.offset c y x / 2) none).getD 0x0000) oy ox)
  have hPixelEq : ∀ (ch : Fin outDims.c) (oy : Fin outDims.h) (ox : Fin outDims.w),
      valFn ch.val oy.val ox.val = some (outT ch oy ox) := fun ch oy ox => by
    dsimp only [valFn]; congr 1; apply evalNeChannelReducePixel_read_congr; intro c hc
    have hyIn : oy.val < inDims.h := hOutH ▸ oy.isLt; have hxIn : ox.val < inDims.w := hOutW ▸ ox.isLt
    rw [hSrcElem c hc oy.val hyIn ox.val hxIn]
    simp only [Option.getD_some, readIn, hc, hyIn, hxIn, and_self, ↓reduceDIte]
  obtain ⟨st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ :=
    writeBuf_step hOuts hDstV hNotIn hOutMatch outT valFn hPixelEq
  have hWb' : st.writeBuf dst.target dst.port 1 inDims.h inDims.w valFn = .ok st' := by
    rw [← hOutC, ← hOutH, ← hOutW]; exact hWb
  have hDstStageDisj : dst.target = .l2 → ∀ r ∈ srcStage?.toList ++ dstStage?.toList,
      r.disjoint { lo := dst.port.base, hi := dst.port.base + dst.port.extent outDims.c outDims.h outDims.w } = true := by
    intro hL2 r hr
    have hDstNone := decodeResStage_none_of_l2 hDecDstSt hL2; subst hDstNone
    simp only [Option.toList_none, List.append_nil] at hr
    cases hss : srcStage? with
    | none => rw [hss] at hr; cases hr
    | some s =>
      simp only [hss, Option.toList_some, List.mem_singleton] at hr; subst hr
      rw [hss, show poolL2Accesses src inDims.c inDims.h inDims.w dst 1 inDims.h inDims.w (some r) none =
          ((l2AccessOfRegion src inDims.c inDims.h inDims.w false).toList ++ [L2Access.mk r true]) ++
          (l2AccessOfRegion dst 1 inDims.h inDims.w true).toList by
        simp only [poolL2Accesses, Option.map_some, Option.map_none, Option.toList_some, Option.toList_none, List.append_nil]] at hL2Ok
      rw [hOutC, hOutH, hOutW]
      exact checkIntraTaskL2_append hL2Ok (List.mem_append_right _ (List.mem_singleton_self _))
        (b := L2Access.mk (L2Range.mk dst.port.base (dst.port.base + dst.port.extent 1 inDims.h inDims.w)) true)
        (by simp only [l2AccessOfRegion, hL2, Option.toList_some, List.mem_singleton]) (Or.inl rfl)
  refine ⟨hDstV, { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) }, ?_, hOuts',
    regionMatches_poisonL2 hDstV hDstM hDstStageDisj, hOutPres,
    fun liveReg liveD liveT hLiveV hLiveM hDisj hStDisj =>
      regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj⟩
  · clear hPixelEq hFrame hDstStageDisj hOutPres hDstM hDstV hOuts' hSrcElem hSrcElem0 hReadSrc0
      hDstStr hNotIn hSrcEq hOutMatch hOutC hOutH hOutW hOutPos hOuts hWb
    unfold Machine.stepNeChannelReduce; dsimp only [valFn] at hWb'
    rw [hKnown]; dsimp only
    apply except_bind_eq_ok hDims; dsimp only
    apply except_bind_eq_ok hTgtReg; apply except_bne_eq_ok hTgtEq
    apply except_bind_eq_ok hDwReg; apply except_bind_eq_ok hChanDec; apply except_bne_eq_ok hChanEq
    apply except_bind_eq_ok hNeComReg; apply except_bind_eq_ok hKindDec; apply except_bind_eq_ok hWideDec
    rw [bne_self_eq_false, Bool.or_self, ite_eq_right Bool.false_ne_true]
    apply except_bind_eq_ok hNeTileReg; apply except_bind_eq_ok hOcgDec; apply except_bne_eq_ok hOcg3
    apply except_bind_eq_ok hTh
    cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) <;> (
      try (dsimp only; apply except_bne_eq_ok (checkDisabledSrc2_elim hSrc2 _ hs2))
      exact except_bind_eq_ok hKindDec2 <| except_bind_eq_ok hDecSrc <| except_bind_eq_ok hDecDst <|
        except_bind_eq_ok hSrcDstDisj <| except_bind_eq_ok hDecSrcSt <| except_bind_eq_ok hDecDstSt <|
        except_bind_eq_ok hL2Ok <| except_bind_eq_ok hReadSrc <|
        except_not_eq_ok hAllRead <| except_bind_eq_ok hWb' rfl)

end Vane.Proofs
