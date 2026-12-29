module

import all Vane.Backend.ValidateDag
import Vane.Proofs.MachinePortHelpers
import Vane.Proofs.ProofHelpers
public import Vane.Proofs.BackendDag.Core.NeNorm
import Vane.Proofs.BackendDag.Core

public section

/-!
# Soundness of Verified NE MatMul Validators (`validateDagNeMatmulRaw`, `validateDagNeMatmulSingle`, `validateMatmulSlices`)

Proves soundness of both single-slice and multi-slice `.neMatmul` + `.matmulJoin` validation
against `Vane.Spec.Machine.stepNeMatmul`:
- `neNorm_evalNeMatmulCell`
- `validateDagNeMatmulRaw_sound`
- `validateDagNeMatmulSingle_sound`
- `validateMatmulSlices_sound`
-/

namespace Vane.Proofs

open Vane.Binary Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify Vane.Pe Vane.IR
open Vane.Proofs.MachinePortHelpers Vane.Proofs.ProofHelpers
open Vane.Backend.ValidatePe Vane.Backend.ValidateDag Vane.Spec Vane.Spec.Machine

-- ============================================================================
-- 1. `evalNeMatmulCell` Normalization, Congruence & Arithmetic/Monad Helpers
-- ============================================================================

theorem neNorm_evalNeMatmulCell (k : Nat) (scaleBits : UInt16)
    (readA readB : Nat → UInt16) :
    neNorm (evalNeMatmulCell k scaleBits readA readB) = evalNeMatmulCell k scaleBits readA readB :=
  neNorm_nePoolScaleMul _ _

private theorem two_mul_add_one_lt_of_le {x n m : Nat} (hx : x < n) (hm : 2 * n ≤ m) : 2 * x + 1 < m :=
  Nat.lt_of_lt_of_le (two_mul_add_one_lt hx) hm
private theorem div_lt_of_lt_mul_comm {x a b : Nat} (h : x < a * b) : x / b < a :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm a b ▸ h)
private theorem chw_flat_offset (base bi m mi row x : Nat) :
    base + (bi * m + mi) * row + x = base + bi * (m * row) + mi * row + x := by
  rw [Nat.add_mul, Nat.mul_assoc, ← Nat.add_assoc]
private theorem chw_row_shift_offset (base m0 bi totalM mi row x : Nat) :
    base + m0 * row + bi * (totalM * row) + mi * row + x = base + (bi * totalM + (m0 + mi)) * row + x := by
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.add_left_comm (bi * (totalM * row)) (m0 * row)]; simp only [Nat.add_assoc]
private theorem canonChw_h1_extent {base c w : Nat} (hc : 0 < c) :
    (MemPort.mk .chw base (alignUp (2 * w) 64) (alignUp (2 * w) 64)).extent c 1 w = c * alignUp (2 * w) 64 := by
  unfold MemPort.extent; dsimp only; simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero]
  rw [Nat.add_comm (2 * w), alignUp64_add_left (mul_mod_zero_of_right (alignUp64_dvd _)), Nat.add_comm, add_pred_mul hc]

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
private theorem ebind_guard {α : Type} {P : Prop} {c : Bool} {msg : String} {k : Unit → Except String α} {r : α}
    (h : (guardOk c msg >>= k) = .ok r) (cont : c = true → k () = .ok r → P) : P :=
  ebind h fun _ hc hr => cont (guardOk_ok_dag hc) hr
private theorem ebind_reqNone {α β : Type} {P : Prop} {o : Option α} {msg : α → String} {k : Unit → Except String β} {r : β}
    (h : (requireNone o msg >>= k) = .ok r) (cont : o = none → k () = .ok r → P) : P :=
  ebind h fun _ ho hr => cont (requireNone_ok_dag ho) hr
private theorem ex_ite_1_3_elim {β : Type} {P : Prop} {c : Bool} {a b1 b2 b3 : Except String Unit} {k : Unit → Except String β} {r : β}
    (h : (if c = true then a >>= k else b1 >>= fun _ => b2 >>= fun _ => b3 >>= k) = .ok r)
    (cont : ((c = true ∧ a = .ok ()) ∨ (c = false ∧ b1 = .ok () ∧ b2 = .ok () ∧ b3 = .ok ())) → k () = .ok r → P) : P := by
  cases c with
  | true => exact ebind h fun u ha hk => by cases u; exact cont (Or.inl ⟨rfl, ha⟩) hk
  | false => exact ebind3 h fun u1 u2 u3 h1 h2 h3 hk => by cases u1; cases u2; cases u3; exact cont (Or.inr ⟨rfl, h1, h2, h3⟩) hk
private theorem except_bne_eq_ok {α β : Type} [BEq α] [LawfulBEq α] {a b : α}
    {err : Except String Unit} {k : Except String β} {r : β} (h : a = b) (hk : k = .ok r) :
    (if (a != b) = true then err >>= fun _ => k else k) = .ok r := by
  rw [h, bne_self_eq_false, ite_eq_right Bool.false_ne_true]; exact hk
private theorem except_not_eq_ok {β : Type} {c : Bool}
    {err : Except String Unit} {k : Except String β} {r : β} (h : c = true) (hk : k = .ok r) :
    (if (!c) = true then err >>= fun _ => k else k) = .ok r := by
  rw [h, Bool.not_true, ite_eq_right Bool.false_ne_true]; exact hk

-- ============================================================================
-- 2. `NeMatmulDstPort` Decoding, Coord-Inverse, Disjointness & Write Lemmas
-- ============================================================================

/-- Invariant guaranteed by `decodeNeMatmulDstPort info ws b m n = .ok dst`. -/
def NeMatmulDstPortValid (dst : NeMatmulDstPort) (_b m n : Nat) : Prop :=
  dst.base % 64 = 0 ∧
  (∀ a sp, dst.target ≠ .inputSurf a sp) ∧
  if dst.isL2 then
    dst.target = .l2 ∧
    dst.mStride = 2 * alignUp n 8 ∧
    dst.nStride = m * dst.mStride
  else
    dst.target ≠ .l2 ∧
    alignUp (2 * n) 64 ≤ dst.mStride ∧ dst.mStride % 64 = 0 ∧
    m * dst.mStride ≤ dst.nStride ∧ dst.nStride % 64 = 0

private theorem decodeNeMatmulDstPort_valid {info : HwxInfo} {ws : Array DecodedWrite}
    {b m n : Nat} {dst : NeMatmulDstPort}
    (hOk : decodeNeMatmulDstPort info ws b m n = .ok dst) :
    NeMatmulDstPortValid dst b m n := by
  rcases decodeNeMatmulDstPort_props hOk with ⟨⟨hB, hM⟩, hNI⟩
  exact ⟨hB, hNI, hM⟩

private theorem decodeNeMatmulSrcPort_l2 {info : HwxInfo} {ws : Array DecodedWrite}
    {b k n : Nat} {src : NeMatmulSrcPort}
    (hOk : decodeNeMatmulSrcPort info ws b k n = .ok src) (hL2 : src.isL2 = true) :
    src.target = .l2 ∧ src.nStride = k * src.kStride := by
  rcases decodeNeMatmulSrcPort_props hOk with ⟨⟨_, hMode⟩, _⟩
  simp only [hL2, ↓reduceIte] at hMode
  exact ⟨hMode.1, hMode.2.2⟩

private theorem neMatmulDstPort_even_and_bounds {dst : NeMatmulDstPort} {b m n bi mi ni : Nat}
    (hV : NeMatmulDstPortValid dst b m n)
    (hbi : bi < b) (hmi : mi < m) (hni : ni < n) :
    dst.offset bi mi ni % 2 = 0 ∧
    (dst.base + dst.extent b m n) % 2 = 0 ∧
    dst.offset bi mi ni + 1 < dst.base + dst.extent b m n ∧
    dst.coordOf b m n (dst.offset bi mi ni) = some (bi, mi, ni) := by
  rcases hV with ⟨hBase64, _, hMode⟩
  have hBase2 : dst.base % 2 = 0 := mod2_of_mod64 hBase64
  obtain ⟨hm2, hn2, hmGe, hnGe, hExt2, hOffLt⟩ : dst.mStride % 2 = 0 ∧ dst.nStride % 2 = 0 ∧
      2 * n ≤ dst.mStride ∧ m * dst.mStride ≤ dst.nStride ∧
      dst.extent b m n % 2 = 0 ∧
      bi * dst.nStride + mi * dst.mStride + 2 * ni + 1 < dst.extent b m n := by
    cases hL2 : dst.isL2 with
    | true =>
      simp only [hL2, ↓reduceIte] at hMode
      rcases hMode with ⟨_, hmSt, hnSt⟩
      have hm2 : dst.mStride % 2 = 0 := hmSt ▸ Nat.mul_mod_right 2 _
      have hmGe : 2 * n ≤ dst.mStride := hmSt ▸ Nat.mul_le_mul_left 2 (alignUp8_ge_dag n)
      have h2 := mul_add_lt_mul hbi (mul_add_lt_mul hmi (two_mul_add_one_lt_of_le hni hmGe))
      refine ⟨hm2, hnSt ▸ mul_mod_zero_of_right hm2, hmGe, hnSt ▸ Nat.le_refl _,
        by unfold NeMatmulDstPort.extent; simp only [hL2, ↓reduceIte]; exact mod2_of_mod64 (alignUp64_dvd _),
        by unfold NeMatmulDstPort.extent; simp only [hL2, ↓reduceIte]
           rw [hnSt, ← hmSt, Nat.add_assoc, Nat.add_assoc]; exact Nat.lt_of_lt_of_le h2 (alignUp64_ge _)⟩
    | false =>
      simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hMode
      rcases hMode with ⟨_, hmGe64, hm64, hnGe, hn64⟩
      have hm2 : dst.mStride % 2 = 0 := mod2_of_mod64 hm64
      have hn2 : dst.nStride % 2 = 0 := mod2_of_mod64 hn64
      refine ⟨hm2, hn2, Nat.le_trans (alignUp64_ge _) hmGe64, hnGe,
        by unfold NeMatmulDstPort.extent; simp only [hL2, Bool.false_eq_true, ↓reduceIte]
           exact add_mod_zero_of_both
             (add_mod_zero_of_both (mul_mod_zero_of_right hn2) (mul_mod_zero_of_right hm2))
             (mod2_of_mod64 (alignUp64_dvd _)),
        by unfold NeMatmulDstPort.extent; simp only [hL2, Bool.false_eq_true, ↓reduceIte]
           rw [Nat.add_assoc]
           exact Nat.add_lt_add_of_le_of_lt
             (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hbi))
               (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hmi)))
             (two_mul_add_one_lt_of_le hni (alignUp64_ge _))⟩
  have h2niLt : 2 * ni < dst.mStride := Nat.lt_of_succ_lt (two_mul_add_one_lt_of_le hni hmGe)
  have hRem1Lt : mi * dst.mStride + 2 * ni < dst.nStride :=
    Nat.lt_of_lt_of_le (mul_add_lt_mul hmi h2niLt) hnGe
  refine ⟨by unfold NeMatmulDstPort.offset
             exact add_mod_zero_of_both (add_mod_zero_of_both (add_mod_zero_of_both hBase2
               (mul_mod_zero_of_right hn2)) (mul_mod_zero_of_right hm2)) (Nat.mul_mod_right 2 ni),
    add_mod_zero_of_both hBase2 hExt2,
    by unfold NeMatmulDstPort.offset; simp only [Nat.add_assoc]
       exact Nat.add_lt_add_left (by simpa only [Nat.add_assoc] using hOffLt) _,
    by unfold NeMatmulDstPort.coordOf NeMatmulDstPort.offset
       have hNotLt : ¬(dst.base + bi * dst.nStride + mi * dst.mStride + 2 * ni < dst.base) :=
         Nat.not_lt.mpr (by simp only [Nat.add_assoc]; exact Nat.le_add_right _ _)
       have hSub : dst.base + bi * dst.nStride + mi * dst.mStride + 2 * ni - dst.base =
           bi * dst.nStride + (mi * dst.mStride + 2 * ni) := by
         simp only [Nat.add_assoc, Nat.add_sub_cancel_left]
       simp only [hNotLt, ↓reduceIte, hSub, mul_add_div hRem1Lt, mul_add_mod hRem1Lt,
         mul_add_div h2niLt, mul_add_mod h2niLt, hbi, hmi, hni,
         Nat.mul_mod_right, Nat.mul_div_cancel_left _ Nat.two_pos, and_self]⟩

private theorem neMatmulDstPort_dma_outside_of_not_in_row {dst : NeMatmulDstPort} {b m n byteOff : Nat}
    (hDma : dst.isL2 = false) (hNotLt : ¬(byteOff < dst.base))
    (hNo : ¬((byteOff - dst.base) / dst.nStride < b ∧
      (byteOff - dst.base) % dst.nStride / dst.mStride < m ∧
      (byteOff - dst.base) % dst.nStride % dst.mStride < alignUp (2 * n) 64)) :
    dst.coordOf b m n byteOff = none ∧ dst.inWrittenRow b m n byteOff = false := by
  refine ⟨?_, ?_⟩
  · unfold NeMatmulDstPort.coordOf; simp only [hNotLt, ↓reduceIte]
    exact ite_eq_right fun hc =>
      hNo ⟨hc.1, hc.2.1, Nat.lt_of_lt_of_le (lt_two_mul_of_div2_lt hc.2.2.2) (alignUp64_ge _)⟩
  · unfold NeMatmulDstPort.inWrittenRow
    simp only [hNotLt, hDma, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases h1 : (byteOff - dst.base) / dst.nStride < b
    · by_cases h2 : (byteOff - dst.base) % dst.nStride / dst.mStride < m
      · exact Or.inr (fun h3 => hNo ⟨h1, h2, h3⟩)
      · exact Or.inl (Or.inr h2)
    · exact Or.inl (Or.inl h1)

private theorem read_writeNeMatmulDstRegion_same (buf : Surface UInt16) {dst : NeMatmulDstPort}
    {b m n bi mi ni : Nat} (hV : NeMatmulDstPortValid dst b m n)
    (hbi : bi < b) (hmi : mi < m) (hni : ni < n) (val : Nat → Nat → Nat → Option UInt16) :
    (writeNeMatmulDstRegion buf dst b m n (dst.extent b m n) val).getD (dst.offset bi mi ni / 2) none =
      val bi mi ni := by
  rcases neMatmulDstPort_even_and_bounds hV hbi hmi hni with ⟨hEv, hExtEv, hLt, hCo⟩
  have hIdxLt : dst.offset bi mi ni / 2 < max buf.size ((dst.base + dst.extent b m n) / 2) :=
    Nat.lt_of_lt_of_le (div2_lt_of_lt_even hExtEv (Nat.lt_of_succ_lt hLt)) (Nat.le_max_right _ _)
  rw [Array.getD_eq_getD_getElem?]
  simp only [writeNeMatmulDstRegion, Array.getElem?_ofFn, hIdxLt, ↓reduceDIte, Option.getD_some,
    two_mul_div_two hEv, hCo]

private theorem read_writeNeMatmulDstRegion_outside_cell (buf : Surface UInt16)
    {dst : NeMatmulDstPort} {b m n byteOff : Nat} (hbEv : byteOff % 2 = 0)
    (hCo : dst.coordOf b m n byteOff = none) (hRow : dst.inWrittenRow b m n byteOff = false)
    (val : Nat → Nat → Nat → Option UInt16) :
    (writeNeMatmulDstRegion buf dst b m n (dst.extent b m n) val).getD (byteOff / 2) none =
      buf.getD (byteOff / 2) none :=
  ofFn_getD_outside buf _ (byteOff / 2) _ fun _ => by
    simp only [two_mul_div_two hbEv, hCo, hRow, Bool.false_eq_true, ↓reduceIte]

private theorem read_writeNeMatmulDstRegion_disjoint (buf : Surface UInt16)
    {dst : NeMatmulDstPort} {b m n byteOff : Nat}
    (hV : NeMatmulDstPortValid dst b m n) (hbEv : byteOff % 2 = 0)
    (hDisj : byteOff < dst.base ∨ dst.base + dst.extent b m n ≤ byteOff)
    (val : Nat → Nat → Nat → Option UInt16) :
    (writeNeMatmulDstRegion buf dst b m n (dst.extent b m n) val).getD (byteOff / 2) none =
      buf.getD (byteOff / 2) none :=
  have hStr : neMatmulDstStridesOk dst b m n := ⟨hV.1, hV.2.2⟩
  writeNeMatmulDstRegion_getD_outside buf hStr (fun hT => by
    rcases neMatmulDst_touches_in_extent hStr hT with ⟨h1, h2⟩
    rw [two_mul_div_two hbEv] at h1 h2
    exact hDisj.elim (Nat.not_lt.mpr h1)
      (Nat.not_le.mpr (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right Nat.two_pos) h2))) val

/-- Key inter-slice preservation lemma: a DMA matmul slice writing rows `[m0, m0 + m)` of every
    head into `parentBase` preserves any earlier row `row' < m0` of ANY head `bi' < heads`,
    even when `heads ≥ 2` and `byteOff` falls inside `[dst.base, dst.base + dst.extent)`. -/
private theorem neMatmulDstPort_disjoint_earlier_row {dst : NeMatmulDstPort}
    {heads m n m0 totalM parentBase bi' row' col' : Nat}
    (hDma : dst.isL2 = false) (hBase : dst.base = parentBase + m0 * alignUp (2 * n) 64)
    (hMSt : m = 1 ∨ dst.mStride = alignUp (2 * n) 64)
    (hNSt : heads = 1 ∨ dst.nStride = totalM * alignUp (2 * n) 64)
    (hmPos : 0 < m) (hBound : m0 + m ≤ totalM)
    (hbi' : bi' < heads) (hrow' : row' < m0) (hcol' : col' < n) :
    let rowBN := alignUp (2 * n) 64
    let byteOff := parentBase + (bi' * totalM + row') * rowBN + 2 * col'
    dst.coordOf heads m n byteOff = none ∧ dst.inWrittenRow heads m n byteOff = false := by
  intro rowBN byteOff
  have hRowGe : 2 * n ≤ rowBN := alignUp64_ge _
  have h2colLt : 2 * col' < rowBN := Nat.lt_of_succ_lt (two_mul_add_one_lt_of_le hcol' hRowGe)
  by_cases hbi0 : bi' = 0
  · have hlt : byteOff < dst.base := by
      dsimp only [byteOff, rowBN]; rw [hbi0, Nat.zero_mul, Nat.zero_add, hBase, Nat.add_assoc]
      exact Nat.add_lt_add_left (mul_add_lt_mul hrow' h2colLt) _
    simp only [NeMatmulDstPort.coordOf, NeMatmulDstPort.inWrittenRow, hlt, ↓reduceIte, and_self]
  · have hNStEq : dst.nStride = totalM * rowBN :=
      hNSt.resolve_left fun h1 => hbi0 (Nat.lt_one_iff.mp (h1 ▸ hbi'))
    have hm0Le : m0 ≤ totalM := Nat.le_trans (Nat.le_add_right m0 m) hBound
    have hIdxEq : bi' * totalM + row' = m0 + ((bi' - 1) * totalM + (totalM - m0 + row')) := by
      symm
      rw [Nat.add_left_comm m0, ← Nat.add_assoc m0, Nat.add_sub_of_le hm0Le,
        ← Nat.add_assoc, pred_mul_add (Nat.pos_of_ne_zero hbi0)]
    have hByteEq : byteOff =
        dst.base + ((bi' - 1) * (totalM * rowBN) + ((totalM - m0 + row') * rowBN + 2 * col')) := by
      dsimp only [byteOff, rowBN]
      rw [hIdxEq, Nat.add_mul, Nat.add_mul, ← Nat.mul_assoc, hBase]; simp only [Nat.add_assoc]
    have hNotLt : ¬(byteOff < dst.base) := Nat.not_lt.mpr (hByteEq ▸ Nat.le_add_right _ _)
    have hRowRemLt : totalM - m0 + row' < totalM :=
      calc totalM - m0 + row' < totalM - m0 + m0 := Nat.add_lt_add_left hrow' _
        _ = totalM := Nat.sub_add_cancel hm0Le
    have hModN : (byteOff - dst.base) % dst.nStride = (totalM - m0 + row') * rowBN + 2 * col' := by
      rw [hNStEq, hByteEq, Nat.add_sub_cancel_left, mul_add_mod (mul_add_lt_mul hRowRemLt h2colLt)]
    refine neMatmulDstPort_dma_outside_of_not_in_row hDma hNotLt fun ⟨_, h2, h3⟩ => ?_
    rw [hModN] at h2 h3
    have hMLeRem : m ≤ totalM - m0 + row' :=
      Nat.le_trans (Nat.le_sub_of_add_le' hBound) (Nat.le_add_right _ _)
    rcases hMSt with rfl | hMEq
    · have hdm := Nat.div_add_mod ((totalM - m0 + row') * rowBN + 2 * col') dst.mStride
      rw [Nat.lt_one_iff.mp h2, Nat.mul_zero, Nat.zero_add] at hdm; rw [hdm] at h3
      exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_mul_of_pos_left rowBN (Nat.lt_of_lt_of_le hmPos hMLeRem))
          (Nat.le_add_right _ _)) h3)
    · rw [hMEq, mul_add_div h2colLt] at h2
      exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hMLeRem h2)

private theorem matmul_singleton_out_snd_eq {out0 : ValidatedSurface} {y1 y2 : Surface UInt16}
    (h : (#[(out0, y1)] : Array (ValidatedSurface × Surface UInt16)) = #[(out0, y2)]) : y1 = y2 :=
  (Prod.mk.inj (List.cons.inj (Array.mk.inj h)).1).2
private theorem matmul_singleton_out_any (out0 : ValidatedSurface) (y : Surface UInt16) :
    (#[(out0, y)] : Array (ValidatedSurface × Surface UInt16)).any (fun p => p.1.sect.addr == out0.sect.addr) = true := by
  rw [← Array.any_toList]; exact List.any_eq_true.mpr ⟨(out0, y), List.mem_singleton_self _, beq_self_eq_true _⟩
private theorem matmul_readBuf_outputSurf {st : ProgState} {out0 : ValidatedSurface} {y : Surface UInt16} {sp : Nat}
    (h : st.outputs = #[(out0, y)]) : st.readBuf (.outputSurf out0.sect.addr sp) = .ok y := by
  simp only [ProgState.readBuf, h, Array.find?_singleton, beq_self_eq_true, ↓reduceIte]
private theorem neMatmulDstPort_coordOf_bounds {dst : NeMatmulDstPort} {b m n byteOff bi mi ni : Nat}
    (hCo : dst.coordOf b m n byteOff = some (bi, mi, ni)) : bi < b ∧ mi < m ∧ ni < n := by
  unfold NeMatmulDstPort.coordOf at hCo
  by_cases hlt : byteOff < dst.base
  · simp only [hlt, ↓reduceIte] at hCo; cases hCo
  · simp only [hlt, ↓reduceIte] at hCo
    by_cases hc : (byteOff - dst.base) / dst.nStride < b ∧ (byteOff - dst.base) % dst.nStride / dst.mStride < m ∧
        (byteOff - dst.base) % dst.nStride % dst.mStride % 2 = 0 ∧ (byteOff - dst.base) % dst.nStride % dst.mStride / 2 < n
    · simp only [hc] at hCo; cases hCo; exact ⟨hc.1, hc.2.1, hc.2.2.2⟩
    · simp only [hc, ↓reduceIte] at hCo; cases hCo

/-- Shared buffer-write, output-preservation, and live-region frame lemma for any
    `ProgState.writeNeMatmulBuf` step followed by L2 stage poisoning. -/
private theorem writeNeMatmulBuf_effects
    {st stRaw : ProgState} {out0 : ValidatedSurface}
    {dst : NeMatmulDstPort} {heads m n : Nat}
    {val : Nat → Nat → Nat → Option UInt16} {stages : List L2Range}
    {boundReg : MemRegion} {boundD : TensorDims}
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hDstV : NeMatmulDstPortValid dst heads m n)
    (hOutMatch : (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true) = true)
    (hTgt : dst.target = boundReg.target)
    (hRange : boundReg.port.base ≤ dst.base ∧
      dst.base + dst.extent heads m n ≤ boundReg.port.base + boundReg.port.extent boundD.c boundD.h boundD.w)
    (hWb : st.writeNeMatmulBuf dst heads m n val = .ok stRaw) :
    let st1 : ProgState := { stRaw with l2 := poisonRanges stRaw.l2 stages }
    (∃ y1, st1.outputs = #[(out0, y1)]) ∧
    st1.inputs = st.inputs ∧
    ((∀ a sp, dst.target ≠ .outputSurf a sp) → st1.outputs = st.outputs) ∧
    (∀ y0, st.outputs = #[(out0, y0)] →
      ((∀ a sp, dst.target ≠ .outputSurf a sp) ∧ st1.outputs = #[(out0, y0)]) ∨
      (∃ sp, dst.target = .outputSurf out0.sect.addr sp ∧
        st1.outputs = #[(out0, writeNeMatmulDstRegion y0 dst heads m n (dst.extent heads m n) val)])) ∧
    (∃ buf0, st.readBuf dst.target = .ok buf0 ∧
      stRaw.readBuf dst.target = .ok (writeNeMatmulDstRegion buf0 dst heads m n (dst.extent heads m n) val)) ∧
    (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
      regionDisjointFromWrite boundReg boundD liveReg liveD = true →
      (liveReg.target = .l2 →
        ∀ r ∈ stages,
          r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
      RegionMatches st1 liveReg liveD liveT) := by
  intro st1
  rcases hOuts with ⟨y0, hy0⟩
  have hFrameOf :
      (∀ liveTgt buf, st.readBuf liveTgt = .ok buf →
        stRaw.readBuf liveTgt = .ok buf ∨
        (targetsAlias dst.target liveTgt = true ∧
          stRaw.readBuf liveTgt = .ok (writeNeMatmulDstRegion buf dst heads m n (dst.extent heads m n) val))) →
      ∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite boundReg boundD liveReg liveD = true →
        (liveReg.target = .l2 → ∀ r ∈ stages,
          r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st1 liveReg liveD liveT := by
    intro hReadFrame liveReg liveD liveT hLiveV ⟨buf, hRead, hElem⟩ hDisj hStDisj
    apply regionMatches_poisonL2 hLiveV _ hStDisj
    rcases hReadFrame liveReg.target buf hRead with hSame | ⟨hAlias, hWrit⟩
    · exact ⟨buf, hSame, hElem⟩
    · unfold regionDisjointFromWrite at hDisj; rw [← hTgt] at hDisj
      simp only [hAlias, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hDisj
      refine ⟨_, hWrit, fun ch r col => ?_⟩
      have hbEv := memPort_offset_even hLiveV.2.2.2 ch.val r.val col.val
      rcases memPort_offset_bounds hLiveV.2.2.2 ch.isLt r.isLt col.isLt with ⟨hbLo, hbHi⟩
      have hDisjB := hDisj.elim
        (fun h => Or.inr (Nat.le_trans hRange.2 (Nat.le_trans h hbLo)))
        (fun h => Or.inl (Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hbHi) (Nat.le_trans h hRange.1)))
      rw [read_writeNeMatmulDstRegion_disjoint buf hDstV hbEv hDisjB]
      exact hElem ch r col
  cases ht : dst.target with
  | inputSurf a sp => exact absurd ht (hDstV.2.1 a sp)
  | l2 =>
    unfold ProgState.writeNeMatmulBuf at hWb; rw [ht] at hWb; cases hWb
    refine ⟨⟨y0, hy0⟩, rfl, fun _ => rfl, fun y' hy' => Or.inl ⟨(fun _ _ h => by cases h), hy'⟩, ⟨st.l2, rfl, rfl⟩,
      hFrameOf fun liveTgt buf hRead => by cases liveTgt with | l2 => cases hRead; exact Or.inr ⟨by rw [ht]; rfl, rfl⟩ | _ => exact Or.inl hRead⟩
  | scratch _ =>
    unfold ProgState.writeNeMatmulBuf at hWb; rw [ht] at hWb; cases hWb
    refine ⟨⟨y0, hy0⟩, rfl, fun _ => rfl, fun y' hy' => Or.inl ⟨(fun _ _ h => by cases h), hy'⟩, ⟨st.scratch, rfl, rfl⟩,
      hFrameOf fun liveTgt buf hRead => by cases liveTgt with | scratch _ => cases hRead; exact Or.inr ⟨by rw [ht]; rfl, rfl⟩ | _ => exact Or.inl hRead⟩
  | outputSurf addr sp =>
    simp only [ht, beq_iff_eq] at hOutMatch; subst hOutMatch
    unfold ProgState.writeNeMatmulBuf at hWb
    rw [ht, hy0] at hWb; dsimp only at hWb; rw [matmul_singleton_out_any out0 y0] at hWb
    simp only [↓reduceIte, Array.map_singleton, beq_self_eq_true, Except.ok.injEq] at hWb; subst hWb
    refine ⟨⟨_, rfl⟩, rfl, fun hne => absurd rfl (hne _ _),
      fun y' hy' => Or.inr ⟨sp, rfl, by rw [← matmul_singleton_out_snd_eq (hy0.symm.trans hy')]⟩,
      ⟨y0, matmul_readBuf_outputSurf hy0, matmul_readBuf_outputSurf rfl⟩, hFrameOf fun liveTgt buf hRead => ?_⟩
    cases liveTgt with
    | inputSurf _ _ | l2 | scratch _ => exact Or.inl hRead
    | outputSurf a2 _ =>
      by_cases ha : a2 = out0.sect.addr
      · subst ha; rw [← ok_eq_of_eq_ok (matmul_readBuf_outputSurf hy0) hRead]
        exact Or.inr ⟨by rw [ht]; exact beq_self_eq_true _, matmul_readBuf_outputSurf rfl⟩
      · simp only [ProgState.readBuf, hy0, Array.find?_singleton, beq_eq_false_iff_ne.mpr (Ne.symm ha)] at hRead; cases hRead

-- ============================================================================
-- 3. `validateDagNeMatmulRaw_sound`
-- ============================================================================

theorem validateDagNeMatmulRaw_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks taskId : Nat}
    {ws : Array DecodedWrite}
    {heads m k n m0 totalM : Nat} {scaleBits : UInt16}
    {aReg bReg : MemRegion} {dst : NeMatmulDstPort} {stages : List L2Range}
    {st : ProgState}
    {ta : Tensor UInt16 { c := heads * totalM, h := 1, w := k }}
    {tb : Tensor UInt16 { c := heads * k, h := 1, w := n }}
    (hPos : 0 < heads ∧ 0 < m ∧ 0 < k ∧ 0 < n ∧ m0 + m ≤ totalM)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hAM : RegionMatches st aReg { c := heads * totalM, h := 1, w := k } ta)
    (hBM : RegionMatches st bReg { c := heads * k, h := 1, w := n } tb)
    (hVal : validateDagNeMatmulRaw info out0 totalTasks taskId ws heads m k n m0 totalM scaleBits
      aReg bReg = .ok (dst, stages)) :
    let cellVal (bi mi ni : Nat) : UInt16 :=
      if h : bi < heads ∧ mi < m ∧ ni < n then
        have hACh : bi * totalM + (m0 + mi) < heads * totalM :=
          calc bi * totalM + (m0 + mi) < bi * totalM + totalM :=
              Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left h.2.1 m0) hPos.2.2.2.2) _
            _ = (bi + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ heads * totalM := Nat.mul_le_mul_right totalM h.1
        evalNeMatmulCell k scaleBits
          (fun ki => if hki : ki < k then ta ⟨bi * totalM + (m0 + mi), hACh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
          (fun ki => if hki : ki < k then
            have hBCh : bi * k + ki < heads * k :=
              calc bi * k + ki < bi * k + k := Nat.add_lt_add_left hki _
                _ = (bi + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
                _ ≤ heads * k := Nat.mul_le_mul_right k h.1
            tb ⟨bi * k + ki, hBCh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ni, h.2.2⟩
          else 0x0000)
      else 0x0000
    NeMatmulDstPortValid dst heads m n ∧
    (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true) = true ∧
    (dst.target = .l2 → ∀ r ∈ stages,
      r.disjoint { lo := dst.base, hi := dst.base + dst.extent heads m n } = true) ∧
    ∃ stRaw,
      st.writeNeMatmulBuf dst heads m n (fun bi mi ni => some (cellVal bi mi ni)) = .ok stRaw ∧
      Machine.stepNeMatmul info totalTasks taskId ws st =
        .ok { stRaw with l2 := poisonRanges stRaw.l2 stages } := by
  intro cellVal
  rcases hPos with ⟨_, _, _, _, hM0B⟩
  unfold validateDagNeMatmulRaw at hVal
  refine ebind_reqNone hVal fun hKnown hVal1 => ?_; clear hVal
  refine ebind_reqNone hVal1 fun hReloc hVal2 => ?_; clear hVal1
  refine ebind hVal2 fun dTup hDims hVal3 => ?_; clear hVal2
  rcases dTup with ⟨db, dm, dk, dn⟩; dsimp only at hVal3
  refine ebind_guard hVal3 fun hDimsEq hVal4 => ?_; clear hVal3
  simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq
  rcases hDimsEq with ⟨⟨⟨hdb, hdm⟩, hdk⟩, hdn⟩; subst db dm dk dn
  refine ebind hVal4 fun ctrl hCtrl hVal5 => ?_; clear hVal4
  refine ebind_guard hVal5 fun hScEqB hVal6 => ?_; clear hVal5
  have hScEq : ctrl.scaleBits = scaleBits := beq_iff_eq.mp hScEqB
  refine ebind4 hVal6 fun _ kern src dst' hSrc2 hDecKern hDecSrc hDecDst hVal7 => ?_; clear hVal6
  refine ebind_guard hVal7 fun _ hVal8 => ?_; clear hVal7
  refine ebind_guard hVal8 fun hCanonA hVal9 => ?_; clear hVal8
  refine ebind_guard hVal9 fun hKernMatch hVal10 => ?_; clear hVal9
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hKernMatch
  have hKernTgt : kern.target = aReg.target := memTarget_eq_of_beq hKernMatch.1.1.1
  refine ex_ite_1_3_elim hVal10 fun hSrcCond hTail => ?_; clear hVal10
  refine ebind_guard hTail fun hOutMatch hTail1 => ?_; clear hTail
  refine ebind4 hTail1 fun _ srcStage? dstStage? uL2 hDisj hDecSrcSt hDecDstSt hL2Ok hPure => ?_; clear hTail1
  cases uL2; cases hPure
  obtain ⟨bBuf, hReadB, hElemB⟩ :
      ∃ bBuf, st.readBuf src.target = .ok bBuf ∧
        ∀ (bi : Fin heads) (ki : Fin k) (ni : Fin n),
          bBuf.getD (src.offset bi.val ki.val ni.val / 2) none =
            some (tb ⟨bi.val * k + ki.val, mul_add_lt_mul bi.isLt ki.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ni) := by
    rcases hSrcCond with ⟨hSrcL2, hL2Match⟩ | ⟨_, _, hCanonB, hSrcMatch⟩
    · have hL2Match := guardOk_ok_dag hL2Match
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hL2Match
      have hbTgt : bReg.target = .l2 := memTarget_eq_of_beq hL2Match.1.1.1
      rcases decodeNeMatmulSrcPort_l2 hDecSrc hSrcL2 with ⟨hSrcTgt, hSrcNSt⟩
      rcases hBM with ⟨bBuf, hReadB0, hElemB0⟩
      refine ⟨bBuf, by rw [hSrcTgt, ← hbTgt]; exact hReadB0, fun bi ki ni => ?_⟩
      have hOff : src.offset bi.val ki.val ni.val = bReg.port.offset (bi.val * k + ki.val) 0 ni.val := by
        unfold NeMatmulSrcPort.offset MemPort.offset
        rw [hL2Match.1.2, hSrcNSt, mul_eq_of_eq_one_or_eq (mul_add_lt_mul bi.isLt ki.isLt) hL2Match.2,
          Nat.zero_mul, Nat.add_zero, chw_flat_offset]
      rw [hOff]; exact hElemB0 ⟨bi.val * k + ki.val, _⟩ ⟨0, Nat.zero_lt_one⟩ ni
    · have hSrcMatch := guardOk_ok_dag hSrcMatch
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hSrcMatch
      have hSrcTgt : src.target = bReg.target := memTarget_eq_of_beq hSrcMatch.1.1.1
      rcases memRegionEquiv_regionMatches (memRegionEquiv_symm (guardOk_ok_dag hCanonB)) hBM with ⟨bBuf, hReadB0, hElemB0⟩
      refine ⟨bBuf, hSrcTgt ▸ hReadB0, fun bi ki ni => ?_⟩
      have hOff : src.offset bi.val ki.val ni.val =
          ({ layout := .chw, base := bReg.port.base,
             chanStride := surfRow { c := heads * k, h := 1, w := n },
             rowStride := surfRow { c := heads * k, h := 1, w := n } } : MemPort).offset
            (bi.val * k + ki.val) 0 ni.val := by
        unfold NeMatmulSrcPort.offset MemPort.offset; dsimp only
        rw [hSrcMatch.1.1.2, mul_eq_of_eq_one_or_eq bi.isLt hSrcMatch.2,
          mul_eq_of_eq_one_or_eq ki.isLt hSrcMatch.1.2, Nat.zero_mul, Nat.add_zero, chw_flat_offset]
      rw [hOff]; exact hElemB0 ⟨bi.val * k + ki.val, _⟩ ⟨0, Nat.zero_lt_one⟩ ni
  have hDstV := decodeNeMatmulDstPort_valid hDecDst
  rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hCanonA) hAM with ⟨aBuf, hReadA0, hElemA0⟩
  have hReadA : st.readBuf kern.target = .ok aBuf := hKernTgt ▸ hReadA0
  have hElemA : ∀ (bi : Fin heads) (mi : Fin m) (ki : Fin k),
      aBuf.getD (kern.offset bi.val mi.val ki.val / 2) none =
        some (ta ⟨bi.val * totalM + (m0 + mi.val),
          mul_add_lt_mul bi.isLt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left mi.isLt m0) hM0B)⟩
          ⟨0, Nat.zero_lt_one⟩ ki) := fun bi mi ki => by
    have hOff : kern.offset bi.val mi.val ki.val =
        ({ layout := .chw, base := aReg.port.base,
           chanStride := surfRow { c := heads * totalM, h := 1, w := k },
           rowStride := surfRow { c := heads * totalM, h := 1, w := k } } : MemPort).offset
          (bi.val * totalM + (m0 + mi.val)) 0 ki.val := by
      unfold NeMatmulKernPort.offset MemPort.offset; dsimp only
      rw [hKernMatch.1.1.2, hKernMatch.1.2, mul_eq_of_eq_one_or_eq bi.isLt hKernMatch.2,
        Nat.zero_mul, Nat.add_zero, chw_row_shift_offset]
    rw [hOff]; exact hElemA0 ⟨bi.val * totalM + (m0 + mi.val), _⟩ ⟨0, Nat.zero_lt_one⟩ ki
  have hAllA : allCoords heads m k (fun bi mi ki => (aBuf.getD (kern.offset bi mi ki / 2) none).isSome) = true :=
    allCoords_true_dag heads m k _ fun bi hbi mi hmi ki hki => by rw [hElemA ⟨bi, hbi⟩ ⟨mi, hmi⟩ ⟨ki, hki⟩]; rfl
  have hAllB : allCoords heads k n (fun bi ki ni => (bBuf.getD (src.offset bi ki ni / 2) none).isSome) = true :=
    allCoords_true_dag heads k n _ fun bi hbi ki hki ni hni => by rw [hElemB ⟨bi, hbi⟩ ⟨ki, hki⟩ ⟨ni, hni⟩]; rfl
  have hWbEq :
      st.writeNeMatmulBuf dst heads m n (fun bi mi ni =>
        some (evalNeMatmulCell k ctrl.scaleBits
          (fun ki => (aBuf.getD (kern.offset bi mi ki / 2) none).getD 0x0000)
          (fun ki => (bBuf.getD (src.offset bi ki ni / 2) none).getD 0x0000))) =
      st.writeNeMatmulBuf dst heads m n (fun bi mi ni => some (cellVal bi mi ni)) := by
    have hRegEq : ∀ buf,
        writeNeMatmulDstRegion buf dst heads m n (dst.extent heads m n) (fun bi mi ni =>
          some (evalNeMatmulCell k ctrl.scaleBits
            (fun ki => (aBuf.getD (kern.offset bi mi ki / 2) none).getD 0x0000)
            (fun ki => (bBuf.getD (src.offset bi ki ni / 2) none).getD 0x0000))) =
        writeNeMatmulDstRegion buf dst heads m n (dst.extent heads m n)
          (fun bi mi ni => some (cellVal bi mi ni)) := fun buf => by
      unfold writeNeMatmulDstRegion; apply congrArg (Array.ofFn (n := _)); funext i
      cases hCo : dst.coordOf heads m n (2 * i.val) with
      | none => rfl
      | some triple =>
        rcases triple with ⟨bi, mi, ni⟩
        have hBounds := neMatmulDstPort_coordOf_bounds hCo
        dsimp only [cellVal]; rw [dite_eq_left_of_eq_true (eq_true hBounds), hScEq]
        exact congrArg some (evalNeMatmulCell_read_congr
          (fun ki hki => by rw [hElemA ⟨bi, hBounds.1⟩ ⟨mi, hBounds.2.1⟩ ⟨ki, hki⟩]; simp only [Option.getD_some, hki, ↓reduceDIte])
          (fun ki hki => by rw [hElemB ⟨bi, hBounds.1⟩ ⟨ki, hki⟩ ⟨ni, hBounds.2.2⟩]; simp only [Option.getD_some, hki, ↓reduceDIte]))
    unfold ProgState.writeNeMatmulBuf
    cases dst.target with | inputSurf _ _ => rfl | outputSurf _ _ | l2 | scratch _ => simp only [hRegEq]
  obtain ⟨stRaw, hWb⟩ : ∃ stRaw, st.writeNeMatmulBuf dst heads m n (fun bi mi ni => some (cellVal bi mi ni)) = .ok stRaw := by
    rcases hOuts with ⟨y0, hy0⟩
    cases ht : dst.target with
    | inputSurf a sp => exact absurd ht (hDstV.2.1 a sp)
    | outputSurf addr sp =>
      simp only [ht, beq_iff_eq] at hOutMatch; subst hOutMatch
      exact ⟨_, by unfold ProgState.writeNeMatmulBuf; rw [ht, hy0]; dsimp only; rw [matmul_singleton_out_any out0 y0]; rfl⟩
    | l2 | scratch _ => exact ⟨_, by unfold ProgState.writeNeMatmulBuf; rw [ht]⟩
  have hDstStageDisj : dst.target = .l2 → ∀ r ∈ srcStage?.toList ++ dstStage?.toList,
      r.disjoint { lo := dst.base, hi := dst.base + dst.extent heads m n } = true := by
    intro hL2 r hr
    have hDstNone : dstStage? = none := by unfold decodeNeMatmulDstStage at hDecDstSt; rw [hL2] at hDecDstSt; cases hDecDstSt; rfl
    clear hKnown hReloc hDims hCtrl hScEqB hScEq hSrc2 hDecKern hDecSrc hDecDst hCanonA hKernMatch
      hKernTgt hSrcCond hOutMatch hDisj hDecSrcSt hReadB hElemB hDstV hReadA0 hElemA0 hReadA
      hElemA hAllA hAllB hWbEq hWb hOuts hAM hBM
    subst hDstNone; simp only [Option.toList_none, List.append_nil] at hr
    cases hss : srcStage? with
    | none => rw [hss] at hr; cases hr
    | some s =>
      simp only [hss, Option.toList_some, List.mem_singleton] at hr; subst hr
      rw [hss] at hL2Ok
      simp only [neMatmulL2Accesses, hL2, Option.map_some, Option.map_none,
        Option.toList_some, Option.toList_none, List.append_nil] at hL2Ok
      exact checkIntraTaskL2_append hL2Ok (List.mem_append_right _ (List.mem_singleton_self _))
        (List.mem_singleton_self _) (Or.inl rfl)
  refine ⟨hDstV, hOutMatch, hDstStageDisj, stRaw, hWb, ?_⟩
  clear hDstStageDisj hDstV hOutMatch hElemA hElemA0 hReadA0 hElemB hKernTgt hKernMatch hCanonA
    hSrcCond hScEq hScEqB hOuts hAM hBM
  unfold Machine.stepNeMatmul
  rw [hKnown]; dsimp only; rw [hReloc]; dsimp only
  apply except_bind_eq_ok hDims; dsimp only
  apply except_bind_eq_ok hCtrl
  cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) <;> (
    try (dsimp only; apply except_bne_eq_ok (checkDisabledSrc2_elim hSrc2 _ hs2))
    exact except_bind_eq_ok hDecKern <| except_bind_eq_ok hDecSrc <| except_bind_eq_ok hDecDst <|
      except_bind_eq_ok hDisj <| except_bind_eq_ok hDecSrcSt <| except_bind_eq_ok hDecDstSt <|
      except_bind_eq_ok hL2Ok <| except_bind_eq_ok hReadA <| except_not_eq_ok hAllA <|
      except_bind_eq_ok hReadB <| except_not_eq_ok hAllB (by rw [hWbEq]; exact except_bind_eq_ok hWb rfl))

-- ============================================================================
-- 4. `validateDagNeMatmulSingle_sound`
-- ============================================================================

private theorem canonChw_h1_inWrittenRow_false_imp_disjoint {base c w b : Nat}
    (hcPos : 0 < c) (hwPos : 0 < w)
    (hRowF : (MemPort.mk .chw base (alignUp (2 * w) 64) (alignUp (2 * w) 64)).inWrittenRow
      c 1 w ((MemPort.mk .chw base (alignUp (2 * w) 64) (alignUp (2 * w) 64)).extent c 1 w) b = false) :
    b < base ∨ base + (MemPort.mk .chw base (alignUp (2 * w) 64) (alignUp (2 * w) 64)).extent c 1 w ≤ b := by
  by_cases hlt : b < base
  · exact Or.inl hlt
  · right
    by_cases hGe : base + (MemPort.mk .chw base (alignUp (2 * w) 64) (alignUp (2 * w) 64)).extent c 1 w ≤ b
    · exact hGe
    · exfalso
      have hRowPos : 0 < alignUp (2 * w) 64 :=
        Nat.lt_of_lt_of_le (Nat.mul_pos Nat.two_pos hwPos) (alignUp64_ge _)
      have hchLt : (b - base) / alignUp (2 * w) 64 < c :=
        div_lt_of_lt_mul_comm (canonChw_h1_extent hcPos ▸ Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt) (Nat.lt_of_not_le hGe))
      have hremLt : (b - base) % alignUp (2 * w) 64 < alignUp (2 * w) 64 := Nat.mod_lt _ hRowPos
      unfold MemPort.inWrittenRow at hRowF
      simp only [hlt, hGe, hchLt, Nat.div_eq_of_lt hremLt, Nat.mod_eq_of_lt hremLt,
        Nat.zero_lt_one, hremLt, decide_true, Bool.and_self] at hRowF
      cases hRowF

theorem validateDagNeMatmulSingle_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks taskId : Nat}
    {ws : Array DecodedWrite}
    {heads m k n : Nat} {scaleBits : UInt16}
    {aReg bReg dstReg : MemRegion} {stages : List L2Range}
    {st : ProgState}
    {ta : Tensor UInt16 { c := heads * m, h := 1, w := k }}
    {tb : Tensor UInt16 { c := heads * k, h := 1, w := n }}
    (hPos : 0 < heads ∧ 0 < m ∧ 0 < k ∧ 0 < n)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hAM : RegionMatches st aReg { c := heads * m, h := 1, w := k } ta)
    (hBM : RegionMatches st bReg { c := heads * k, h := 1, w := n } tb)
    (hVal : validateDagNeMatmulSingle info out0 totalTasks taskId ws heads m k n scaleBits aReg bReg =
      .ok (dstReg, stages)) :
    let outDims : TensorDims := { c := heads * m, h := 1, w := n }
    let outT : Tensor UInt16 outDims := fun outCh _ ni =>
      let bi := outCh.val / m
      let mi := outCh.val % m
      have hbi : bi < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact outCh.isLt)
      have hmi : mi < m := Nat.mod_lt _ hPos.2.1
      have hACh : bi * m + mi < heads * m :=
        calc bi * m + mi < bi * m + m := Nat.add_lt_add_left hmi _
          _ = (bi + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ heads * m := Nat.mul_le_mul_right m hbi
      evalNeMatmulCell k scaleBits
        (fun ki => if hki : ki < k then ta ⟨bi * m + mi, hACh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
        (fun ki => if hki : ki < k then
          have hBCh : bi * k + ki < heads * k :=
            calc bi * k + ki < bi * k + k := Nat.add_lt_add_left hki _
              _ = (bi + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ heads * k := Nat.mul_le_mul_right k hbi
          tb ⟨bi * k + ki, hBCh⟩ ⟨0, Nat.zero_lt_one⟩ ni
        else 0x0000)
    RegionValid dstReg outDims ∧
    TensorNormed outDims outT ∧
    ∃ st', Machine.stepNeMatmul info totalTasks taskId ws st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dstReg outDims outT ∧
      OutputsPreservedOutside out0 dstReg outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dstReg outDims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  intro outDims outT
  rcases hPos with ⟨hHPos, hMPos, hKPos, hNPos⟩
  unfold validateDagNeMatmulSingle at hVal
  obtain ⟨⟨dst, stages'⟩, hRaw, hAfter⟩ := except_bind_ok hVal; dsimp only at hAfter
  obtain ⟨hDstPortV, hOutMatch, hDstStageDisj, stRaw, hWb, hStepRaw⟩ :=
    validateDagNeMatmulRaw_sound ⟨hHPos, hMPos, hKPos, hNPos, by rw [Nat.zero_add]; exact Nat.le_refl m⟩
      hOuts hAM hBM hRaw
  have hOutCPos : 0 < outDims.c := Nat.mul_pos hHPos hMPos
  obtain ⟨hDstV, hTgtEq, hBaseEq, hExtEq, hOffEq, hOutPresDisj, hStEq⟩ :
      RegionValid dstReg outDims ∧ dst.target = dstReg.target ∧ dstReg.port.base = dst.base ∧
      dst.extent heads m n = dstReg.port.extent outDims.c outDims.h outDims.w ∧
      (∀ (outCh : Fin outDims.c) (r : Fin outDims.h) (ni : Fin outDims.w),
        dstReg.port.offset outCh.val r.val ni.val = dst.offset (outCh.val / m) (outCh.val % m) ni.val) ∧
      (∀ b, dst.target ≠ .l2 → dstReg.port.inWrittenRow outDims.c outDims.h outDims.w
        (dstReg.port.extent outDims.c outDims.h outDims.w) b = false →
        b < dst.base ∨ dst.base + dst.extent heads m n ≤ b) ∧
      stages' = stages := by
    cases hL2 : dst.isL2 with
    | true =>
      simp only [hL2, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hAfter; rcases hAfter with ⟨rfl, rfl⟩
      rcases hDstPortV with ⟨hBase64, _, hMode⟩; simp only [hL2, ↓reduceIte] at hMode; rcases hMode with ⟨hTgtL2, hmSt, hnSt⟩
      have hm16 : dst.mStride % 16 = 0 := by rw [hmSt, show (16 : Nat) = 2 * 8 from rfl, Nat.mul_mod_mul_left, alignUp8_dvd_dag]
      refine ⟨⟨hOutCPos, Nat.zero_lt_one, hNPos, ⟨hBase64, hm16, mul_mod_zero_of_right hm16, hmSt ▸ Nat.mul_le_mul_left 2 (alignUp8_ge_dag n), Nat.le_refl _⟩⟩,
        hTgtL2, rfl, by unfold NeMatmulDstPort.extent MemPort.extent; simp only [hL2, ↓reduceIte, outDims, hmSt, Nat.one_mul, Nat.mul_assoc],
        fun outCh r ni => by unfold MemPort.offset NeMatmulDstPort.offset; simp only [Nat.lt_one_iff.mp r.isLt, Nat.zero_mul, Nat.add_zero, hnSt]; rw [← chw_flat_offset, div_mul_add_mod],
        fun _ hNe => absurd hTgtL2 hNe, rfl⟩
    | false =>
      simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hAfter
      refine ebind_guard hAfter fun hStOk hPure => ?_; clear hAfter
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hStOk
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure; rcases hPure with ⟨rfl, rfl⟩
      have hExt : dst.extent heads m n = (MemPort.mk .chw dst.base (surfRow outDims) (surfRow outDims)).extent outDims.c outDims.h outDims.w := by
        dsimp only [outDims, surfRow] at hStOk ⊢; rw [canonChw_h1_extent hOutCPos]
        unfold NeMatmulDstPort.extent; simp only [hL2, Bool.false_eq_true, ↓reduceIte]
        rw [pred_mul_eq_of_eq_one_or_eq hStOk.1, pred_mul_eq_of_eq_one_or_eq hStOk.2,
          Nat.add_assoc, pred_mul_add hMPos, ← Nat.mul_assoc, ← Nat.add_mul, pred_mul_add hHPos]
      refine ⟨⟨hOutCPos, Nat.zero_lt_one, hNPos, ⟨hDstPortV.1, alignUp64_dvd _, alignUp64_dvd _, alignUp64_ge _, Nat.one_mul _ ▸ Nat.le_refl _⟩⟩,
        rfl, rfl, hExt,
        fun outCh r ni => by
          unfold MemPort.offset NeMatmulDstPort.offset; simp only [Nat.lt_one_iff.mp r.isLt, Nat.zero_mul, Nat.add_zero]
          rw [mul_eq_of_eq_one_or_eq (div_lt_of_lt_mul_comm outCh.isLt) hStOk.2, mul_eq_of_eq_one_or_eq (Nat.mod_lt outCh.val hMPos) hStOk.1, ← chw_flat_offset, div_mul_add_mod],
        fun b _ hRowF => by dsimp only [outDims, surfRow] at hRowF hExt; rw [hExt]; exact canonChw_h1_inWrittenRow_false_imp_disjoint hOutCPos hNPos hRowF, rfl⟩
  subst hStEq
  obtain ⟨hOuts1, hIn1, hNoOut1, hOutShape, ⟨buf0, _, hReadRaw⟩, hFrame⟩ :=
    writeNeMatmulBuf_effects hOuts hDstPortV hOutMatch hTgtEq
      (by rw [hBaseEq, ← hExtEq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩) hWb
  have hDstMRaw : RegionMatches stRaw dstReg outDims outT := by
    refine ⟨_, hTgtEq ▸ hReadRaw, fun outCh r ni => ?_⟩
    have hbi := div_lt_of_lt_mul_comm outCh.isLt
    have hmi := Nat.mod_lt outCh.val hMPos
    have hni : ni.val < n := ni.isLt
    rw [hOffEq outCh r ni, read_writeNeMatmulDstRegion_same buf0 hDstPortV hbi hmi hni]
    apply congrArg some
    dsimp only [outT]; rw [dite_eq_left_of_eq_true (eq_true ⟨hbi, hmi, hni⟩)]
    exact evalNeMatmulCell_read_congr
      (fun ki hki => by simp only [hki, ↓reduceDIte, Nat.zero_add])
      (fun ki hki => by simp only [hki, ↓reduceDIte, Fin.eta])
  refine ⟨hDstV, fun _ _ _ => neNorm_evalNeMatmulCell _ _ _ _, _, hStepRaw, hOuts1,
    regionMatches_poisonL2 hDstV hDstMRaw (fun hL2 r hr => by
      rw [hBaseEq, ← hExtEq]; exact hDstStageDisj (hTgtEq.trans hL2) r hr),
    ⟨hIn1, fun hne => hNoOut1 (fun a sp heq => hne a sp (hTgtEq.symm.trans heq)),
      fun y1 y2 hy1 hy2 b hbEv _ hRowF => by
        rcases hOutShape y1 hy1 with ⟨_, hy2'⟩ | ⟨sp, hOutEq, hy2'⟩
        · rw [matmul_singleton_out_snd_eq (hy2'.symm.trans hy2)]
        · rw [← matmul_singleton_out_snd_eq (hy2'.symm.trans hy2)]
          exact read_writeNeMatmulDstRegion_disjoint y1 hDstPortV hbEv
            (hOutPresDisj b (fun hc => by rw [hOutEq] at hc; cases hc) hRowF) _⟩,
    hFrame⟩

-- ============================================================================
-- 5. Multi-Slice MatMul (`splitMatmulSliceGroup` + `validateMatmulSlices_sound`)
-- ============================================================================

/-- Partition invariant for a list of matmul row-slices `(sliceOutId, m0, mi)` covering `[curM0, totalM)`. -/
@[expose] def MatmulSlicePartition (curM0 totalM : Nat) : List (ValueId × Nat × Nat) → Prop
  | [] => curM0 = totalM
  | (_, m0, mi) :: rest =>
    m0 = curM0 ∧ 1 ≤ mi ∧ mi ≤ 16 ∧ curM0 + mi ≤ totalM ∧ MatmulSlicePartition (curM0 + mi) totalM rest

private theorem matmulSlicePartition_snoc {curM0 mEnd : Nat}
    {xs : List (ValueId × Nat × Nat)} {s : ValueId × Nat × Nat}
    (hPart : MatmulSlicePartition curM0 mEnd xs)
    (hm0 : s.2.1 = mEnd) (hmi1 : 1 ≤ s.2.2) (hmi16 : s.2.2 ≤ 16) :
    MatmulSlicePartition curM0 (mEnd + s.2.2) (xs ++ [s]) := by
  induction xs generalizing curM0 with
  | nil => rcases s with ⟨_, m0, mi⟩; subst hPart; exact ⟨hm0, hmi1, hmi16, Nat.le_refl _, rfl⟩
  | cons x rest ih =>
    rcases x with ⟨_, m0, mi⟩; rcases hPart with ⟨rfl, h1, h16, hB, hR⟩
    exact ⟨rfl, h1, h16, Nat.le_trans hB (Nat.le_add_right _ _), ih hR⟩

/-- Pure structural/semantic specification of `splitMatmulSliceGroup`. -/
theorem splitMatmulSliceGroup_props
    {aId bId : ValueId} {heads k n totalM : Nat} {scaleBits : UInt16} :
    ∀ {expM0 : Nat} {acc : List (ValueId × Nat × Nat)} {nds remNds : List DagAneNode}
      {slices : List (ValueId × Nat × Nat)} {joinOutId : ValueId},
      MatmulSlicePartition 0 expM0 acc.reverse →
      splitMatmulSliceGroup aId bId heads k n totalM scaleBits expM0 acc nds =
        some (slices, joinOutId, remNds) →
      ∃ preSlices : List (ValueId × Nat × Nat),
        slices = acc.reverse ++ preSlices ∧
        slices.length ≥ 2 ∧
        MatmulSlicePartition 0 totalM slices ∧
        nds = (preSlices.map fun s =>
          DagAneNode.neMatmul aId bId s.1 heads s.2.2 k n s.2.1 totalM scaleBits) ++
          (.matmulJoin (slices.map (·.1)) joinOutId heads totalM n (slices.map (·.2.2)) :: remNds) := by
  intro expM0 acc nds
  induction nds generalizing expM0 acc with
  | nil => intro _ _ _ _ h; cases h
  | cons nd rest ih =>
    intro remNds slices joinOutId hAccPart h
    cases nd with
    | neMatmul aId' bId' sOutId heads' mi k' n' m0' totalM' sc' =>
      unfold splitMatmulSliceGroup at h
      rcases option_ite_some_none h with ⟨hc, hRec⟩
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha', hb'⟩, hh'⟩, hk'⟩, hn'⟩, ht'⟩, hs'⟩, hm0'⟩, hmi1⟩, hmi16⟩, _⟩
      subst aId' bId' heads' k' n' totalM' sc' m0'
      have hAccPart' : MatmulSlicePartition 0 (expM0 + mi) ((sOutId, expM0, mi) :: acc).reverse := by
        rw [List.reverse_cons]; exact matmulSlicePartition_snoc (s := (sOutId, expM0, mi)) hAccPart rfl hmi1 hmi16
      obtain ⟨preRest, hSlEq, hLen, hPart, hRestEq⟩ := ih hAccPart' hRec
      exact ⟨(sOutId, expM0, mi) :: preRest, by rw [hSlEq, List.reverse_cons, List.append_assoc]; rfl,
        hLen, hPart, by rw [hRestEq]; rfl⟩
    | matmulJoin jInIds jOutId jHeads jTotalM jN jSliceMs =>
      unfold splitMatmulSliceGroup at h; dsimp only at h
      rcases option_ite_some_none h with ⟨hc, hSome⟩
      cases hSome
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨hEnd, hLen⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      exact ⟨[], (List.append_nil _).symm, hLen, hEnd ▸ hAccPart, rfl⟩
    | _ => cases h

private theorem dagNodesValid_append_split {l1 l2 : List DagAneNode}
    {se0 se2 : List (ValueId × TensorDims)} (h : DagNodesValid se0 (l1 ++ l2) se2) :
    ∃ se1, DagNodesValid se0 l1 se1 ∧ DagNodesValid se1 l2 se2 := by
  induction l1 generalizing se0 with
  | nil => exact ⟨se0, rfl, h⟩
  | cons x xs ih =>
    rcases ih h.2 with ⟨se1, h1, h2⟩
    exact ⟨se1, ⟨h.1, h1⟩, h2⟩

private theorem evalDagNodes_append {l1 l2 : List DagAneNode} {ve0 ve1 : DagEnv}
    (h : evalDagNodes ve0 l1 = some ve1) :
    evalDagNodes ve0 (l1 ++ l2) = evalDagNodes ve1 l2 := by
  induction l1 generalizing ve0 with
  | nil => cases h; rfl
  | cons x xs ih =>
    unfold evalDagNodes at h
    cases hx : evalDagNode ve0 x with
    | none => rw [hx] at h; cases h
    | some ve' =>
      rw [hx] at h; rw [List.cons_append]
      change (match evalDagNode ve0 x with | none => none | some env' => evalDagNodes env' (xs ++ l2)) = _
      rw [hx]; exact ih h

private theorem dagNodesValid_neMatmul_not_mem {aId bId v : ValueId}
    {heads k n totalM : Nat} {scaleBits : UInt16} {l : List (ValueId × Nat × Nat)}
    {se se' : List (ValueId × TensorDims)}
    (hV : DagNodesValid se (l.map fun s => DagAneNode.neMatmul aId bId s.1 heads s.2.2 k n s.2.1 totalM scaleBits) se')
    (hSome : (lookupShape se v).isSome = true) :
    ∀ s' ∈ l, s'.1 ≠ v := by
  induction l generalizing se with
  | nil => intro _ hm; cases hm
  | cons x xs ih =>
    rcases hV with ⟨hxV, hxsV⟩
    have hxNe : x.1 ≠ v := fun hEq => by subst hEq; rw [hxV.2.2.2.2.2.2.2.1] at hSome; cases hSome
    intro s' hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hxNe
    · exact ih hxsV
        (by simp only [lookupShape, DagAneNode.outId, beq_eq_false_iff_ne.mpr hxNe,
              Bool.false_eq_true, ↓reduceIte, hSome]) s' hm'

private abbrev matmulCell {heads totalM k n : Nat} (scaleBits : UInt16)
    (ta : Tensor UInt16 { c := heads * totalM, h := 1, w := k })
    (tb : Tensor UInt16 { c := heads * k, h := 1, w := n })
    (bi : Fin heads) (row : Nat) (hrow : row < totalM) (ni : Fin n) : UInt16 :=
  evalNeMatmulCell k scaleBits
    (fun ki => if hki : ki < k then ta ⟨bi.val * totalM + row, mul_add_lt_mul bi.isLt hrow⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
    (fun ki => if hki : ki < k then tb ⟨bi.val * k + ki, mul_add_lt_mul bi.isLt hki⟩ ⟨0, Nat.zero_lt_one⟩ ni else 0x0000)

private abbrev MatmulBufPrefix {heads totalM k n : Nat} (scaleBits : UInt16)
    (ta : Tensor UInt16 { c := heads * totalM, h := 1, w := k })
    (tb : Tensor UInt16 { c := heads * k, h := 1, w := n })
    (parentBase curM0 : Nat) (buf : Surface UInt16) : Prop :=
  let rowBN := alignUp (2 * n) 64
  ∀ (bi : Fin heads) (row : Nat), row < curM0 → (hrowTot : row < totalM) → ∀ (ni : Fin n),
    buf.getD ((MemPort.mk .chw parentBase rowBN rowBN).offset (bi.val * totalM + row) 0 ni.val / 2) none =
      some (matmulCell scaleBits ta tb bi row hrowTot ni)

/-- Pure mathematical evaluation of the slice-run + `.matmulJoin` produces the exact full
    `heads × totalM × n` matmul tensor. -/
theorem evalDagNodes_matmulSliceGroup
    {aId bId joinOutId : ValueId} {heads k n totalM : Nat} {scaleBits : UInt16}
    {ta : Tensor UInt16 { c := heads * totalM, h := 1, w := k }}
    {tb : Tensor UInt16 { c := heads * k, h := 1, w := n }}
    (hPos : 0 < heads ∧ 0 < totalM ∧ 0 < k ∧ 0 < n) :
    ∀ {sEnv sEnvAfter : List (ValueId × TensorDims)} {vEnv : DagEnv}
      {slices : List (ValueId × Nat × Nat)},
      let sliceNodes := slices.map fun s =>
        DagAneNode.neMatmul aId bId s.1 heads s.2.2 k n s.2.1 totalM scaleBits
      let joinNode := DagAneNode.matmulJoin (slices.map (·.1)) joinOutId heads totalM n (slices.map (·.2.2))
      DagNodesValid sEnv (sliceNodes ++ [joinNode]) sEnvAfter →
      (∀ v, (lookupDagVal vEnv v).isSome = (lookupShape sEnv v).isSome) →
      lookupDagVal vEnv aId = some ⟨{ c := heads * totalM, h := 1, w := k }, ta⟩ →
      lookupDagVal vEnv bId = some ⟨{ c := heads * k, h := 1, w := n }, tb⟩ →
      MatmulSlicePartition 0 totalM slices →
      ∃ vEnvMid,
        let outDims : TensorDims := { c := heads * totalM, h := 1, w := n }
        let fullOutT : Tensor UInt16 outDims := fun outCh _ ni =>
          let bi := outCh.val / totalM
          let row := outCh.val % totalM
          have hbi : bi < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact outCh.isLt)
          have hrow : row < totalM := Nat.mod_lt _ hPos.2.1
          have hACh : bi * totalM + row < heads * totalM :=
            calc bi * totalM + row < bi * totalM + totalM := Nat.add_lt_add_left hrow _
              _ = (bi + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ heads * totalM := Nat.mul_le_mul_right totalM hbi
          evalNeMatmulCell k scaleBits
            (fun ki => if hki : ki < k then ta ⟨bi * totalM + row, hACh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
            (fun ki => if hki : ki < k then
              have hBCh : bi * k + ki < heads * k :=
                calc bi * k + ki < bi * k + k := Nat.add_lt_add_left hki _
                  _ = (bi + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
                  _ ≤ heads * k := Nat.mul_le_mul_right k hbi
              tb ⟨bi * k + ki, hBCh⟩ ⟨0, Nat.zero_lt_one⟩ ni
            else 0x0000)
        evalDagNodes vEnv (sliceNodes ++ [joinNode]) = some ((joinOutId, ⟨outDims, fullOutT⟩) :: vEnvMid) ∧
        (∀ v, (lookupDagVal ((joinOutId, ⟨outDims, fullOutT⟩) :: vEnvMid) v).isSome =
          (lookupShape sEnvAfter v).isSome) ∧
        (∀ v, (∀ s ∈ slices, s.1 ≠ v) → joinOutId ≠ v →
          lookupDagVal ((joinOutId, ⟨outDims, fullOutT⟩) :: vEnvMid) v = lookupDagVal vEnv v) := by
  intro sEnv sEnvAfter vEnv slices sliceNodes joinNode hValid hDom hLuA hLuB hPart
  let outDims : TensorDims := { c := heads * totalM, h := 1, w := n }
  let fullOutT : Tensor UInt16 outDims := fun outCh _ ni =>
    matmulCell scaleBits ta tb ⟨outCh.val / totalM, div_lt_of_lt_mul_comm outCh.isLt⟩
      (outCh.val % totalM) (Nat.mod_lt outCh.val hPos.2.1) ni
  have hEvalSlices :
      ∀ {curM0 : Nat} {sl : List (ValueId × Nat × Nat)}
        {se0 se1 : List (ValueId × TensorDims)} {ve0 : DagEnv},
        DagNodesValid se0 (sl.map fun s => DagAneNode.neMatmul aId bId s.1 heads s.2.2 k n s.2.1 totalM scaleBits) se1 →
        (∀ v, (lookupDagVal ve0 v).isSome = (lookupShape se0 v).isSome) →
        lookupDagVal ve0 aId = some ⟨{ c := heads * totalM, h := 1, w := k }, ta⟩ →
        lookupDagVal ve0 bId = some ⟨{ c := heads * k, h := 1, w := n }, tb⟩ →
        MatmulSlicePartition curM0 totalM sl →
        ∃ ve1 ts,
          evalDagNodes ve0 (sl.map fun s => DagAneNode.neMatmul aId bId s.1 heads s.2.2 k n s.2.1 totalM scaleBits) = some ve1 ∧
          (∀ v, (lookupDagVal ve1 v).isSome = (lookupShape se1 v).isSome) ∧
          (∀ v, (∀ s ∈ sl, s.1 ≠ v) → lookupDagVal ve1 v = lookupDagVal ve0 v) ∧
          lookupDagMatmulJoinInputs ve1 heads n (sl.map (·.1)) (sl.map (·.2.2)) = some ts ∧
          (∀ (bi : Fin heads) (remM : Nat) (hrem : curM0 + remM < totalM) (ni : Fin n),
            evalMatmulJoinPixel heads n ts bi.val remM ni =
              fullOutT ⟨bi.val * totalM + (curM0 + remM), mul_add_lt_mul bi.isLt hrem⟩ ⟨0, Nat.zero_lt_one⟩ ni) := by
    intro curM0 sl
    induction sl generalizing curM0 with
    | nil =>
      intro se0 se1 ve0 hV hD _ _ hP
      dsimp only [List.map, DagNodesValid] at hV; dsimp only [MatmulSlicePartition] at hP; subst hV
      exact ⟨ve0, [], rfl, hD, fun _ _ => rfl, rfl,
        fun _ _ hrem => absurd (Nat.lt_of_le_of_lt (hP ▸ Nat.le_add_right _ _) hrem) (Nat.lt_irrefl _)⟩
    | cons s rest ih =>
      rcases s with ⟨sOutId, m0, mi⟩
      intro se0 se1 ve0 ⟨hNdV, hRestV⟩ hD hA hB ⟨hm0Eq, hmi1, _, hBound, hPRest⟩
      subst m0
      have hFreshV : lookupDagVal ve0 sOutId = none := lookupDagVal_none_of_shape_none hD hNdV.2.2.2.2.2.2.2.1
      have hNeA : sOutId ≠ aId := fun hEq => by subst hEq; rw [hFreshV] at hA; cases hA
      have hNeB : sOutId ≠ bId := fun hEq => by subst hEq; rw [hFreshV] at hB; cases hB
      let sliceT : Tensor UInt16 { c := heads * mi, h := 1, w := n } := fun outCh _ ni =>
        matmulCell scaleBits ta tb ⟨outCh.val / mi, div_lt_of_lt_mul_comm outCh.isLt⟩
          (curM0 + outCh.val % mi)
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt outCh.val hmi1) curM0) hBound) ni
      have hEv1 : evalDagNode ve0 (.neMatmul aId bId sOutId heads mi k n curM0 totalM scaleBits) =
          some ((sOutId, ⟨{ c := heads * mi, h := 1, w := n }, sliceT⟩) :: ve0) := by
        have hc : ({ c := heads * totalM, h := 1, w := k } : TensorDims) = { c := heads * totalM, h := 1, w := k } ∧
            ({ c := heads * k, h := 1, w := n } : TensorDims) = { c := heads * k, h := 1, w := n } ∧
            0 < heads ∧ 0 < mi ∧ curM0 + mi ≤ totalM := ⟨rfl, rfl, hPos.1, hmi1, hBound⟩
        dsimp only [evalDagNode]; rw [hA, hB]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hc)]
      obtain ⟨ve1, tsRest, hEvRest, hD1', hPresRest, hLuRest, hPixRest⟩ :=
        ih (ve0 := (sOutId, ⟨{ c := heads * mi, h := 1, w := n }, sliceT⟩) :: ve0) hRestV
          (fun v => by
            unfold lookupDagVal lookupShape; dsimp only [DagAneNode.outId]
            by_cases hv : sOutId == v
            · simp only [hv, ↓reduceIte, Option.isSome_some]
            · simp only [hv, Bool.false_eq_true, ↓reduceIte, hD v])
          (by simp only [lookupDagVal, beq_eq_false_iff_ne.mpr hNeA, Bool.false_eq_true, ↓reduceIte, hA])
          (by simp only [lookupDagVal, beq_eq_false_iff_ne.mpr hNeB, Bool.false_eq_true, ↓reduceIte, hB]) hPRest
      have hLuS0 : lookupDagVal ve1 sOutId = some ⟨{ c := heads * mi, h := 1, w := n }, sliceT⟩ := by
        rw [hPresRest sOutId (dagNodesValid_neMatmul_not_mem hRestV
          (by simp only [lookupShape, DagAneNode.outId, beq_self_eq_true, ↓reduceIte, Option.isSome_some]))]
        simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte]
      refine ⟨ve1, ⟨mi, sliceT⟩ :: tsRest,
        by rw [List.map_cons]
           change (match evalDagNode ve0 (.neMatmul aId bId sOutId heads mi k n curM0 totalM scaleBits) with
             | none => none | some env' => evalDagNodes env' _) = some ve1
           rw [hEv1]; exact hEvRest,
        hD1',
        fun v hAllNe => by
          rw [hPresRest v (fun s' hs' => hAllNe s' (List.mem_cons_of_mem _ hs'))]
          change (if (sOutId == v) = true then _ else lookupDagVal ve0 v) = lookupDagVal ve0 v
          simp only [beq_eq_false_iff_ne.mpr (hAllNe (sOutId, curM0, mi) (List.mem_cons_self ..)),
            Bool.false_eq_true, ↓reduceIte],
        by simp only [List.map, lookupDagMatmulJoinInputs, hLuS0, hLuRest, ↓reduceDIte],
        fun bi remM hrem ni => by
          unfold evalMatmulJoinPixel
          by_cases hlt : remM < mi
          · rw [dite_eq_left_of_eq_true (eq_true ⟨hlt, bi.isLt⟩)]
            simp only [sliceT, fullOutT, mul_add_div hlt, mul_add_mod hlt, mul_add_div hrem, mul_add_mod hrem]
          · rw [dite_eq_right_of_eq_false (eq_false fun h => hlt h.1)]
            have hEq : (curM0 + mi) + (remM - mi) = curM0 + remM := by
              rw [Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_not_lt hlt)]
            simpa only [hEq] using hPixRest bi (remM - mi) (hEq.symm ▸ hrem) ni⟩
  obtain ⟨sEnvMid, hSlValid, ⟨_, hAfterEq⟩⟩ := dagNodesValid_append_split hValid
  dsimp only [DagNodesValid] at hAfterEq
  obtain ⟨vEnvMid, ts, hEvSl, hDomMid, hPresSl, hLuJoin, hPixJoin⟩ :=
    hEvalSlices hSlValid hDom hLuA hLuB hPart
  have hEvJoin : evalDagNode vEnvMid joinNode = some ((joinOutId, ⟨outDims, fullOutT⟩) :: vEnvMid) := by
    dsimp only [joinNode, evalDagNode]; rw [hLuJoin]; simp only [hPos.2.1, ↓reduceDIte]
    have hFunEq : (fun (outCh : Fin outDims.c) (_ : Fin outDims.h) (ni : Fin outDims.w) =>
        evalMatmulJoinPixel heads n ts (outCh.val / totalM) (outCh.val % totalM) ni) = fullOutT := by
      funext outCh r ni
      have hbi := div_lt_of_lt_mul_comm outCh.isLt
      have hrow0 : 0 + outCh.val % totalM < totalM := Nat.zero_add _ ▸ Nat.mod_lt outCh.val hPos.2.1
      have hChEq : (⟨outCh.val / totalM * totalM + (0 + outCh.val % totalM),
          mul_add_lt_mul hbi hrow0⟩ : Fin outDims.c) = outCh :=
        Fin.ext (by dsimp only; rw [Nat.zero_add, div_mul_add_mod])
      have hrEq : (⟨0, Nat.zero_lt_one⟩ : Fin outDims.h) = r := Fin.ext (Nat.lt_one_iff.mp r.isLt).symm
      rw [hPixJoin ⟨outCh.val / totalM, hbi⟩ (outCh.val % totalM) hrow0 ni, hChEq, hrEq]
    rw [hFunEq]
  refine ⟨vEnvMid,
    by rw [evalDagNodes_append hEvSl]; simp only [evalDagNodes, hEvJoin]; rfl,
    fun v => by
      rw [hAfterEq]; unfold lookupDagVal lookupShape; dsimp only [joinNode, DagAneNode.outId]
      by_cases hv : joinOutId == v
      · simp only [hv, ↓reduceIte, Option.isSome_some]
      · simp only [hv, Bool.false_eq_true, ↓reduceIte, hDomMid v],
    fun v hNotSl hNeJoin => by
      change (if (joinOutId == v) = true then some ⟨outDims, fullOutT⟩ else lookupDagVal vEnvMid v) = lookupDagVal vEnv v
      simp only [beq_eq_false_iff_ne.mpr hNeJoin, Bool.false_eq_true, ↓reduceIte]
      exact hPresSl v hNotSl⟩

private theorem dmaSlice_range_in_parent {dst : NeMatmulDstPort}
    {heads mi n curM0 totalM parentBase : Nat}
    (hPos : 0 < heads ∧ 0 < totalM ∧ 0 < n) (hmiPos : 0 < mi) (hBound : curM0 + mi ≤ totalM)
    (hDstDma : dst.isL2 = false) (hDstBase : dst.base = parentBase + curM0 * alignUp (2 * n) 64)
    (hDstMSt : mi = 1 ∨ dst.mStride = alignUp (2 * n) 64)
    (hDstNSt : heads = 1 ∨ dst.nStride = totalM * alignUp (2 * n) 64) :
    let rowBN := alignUp (2 * n) 64
    let parentPort : MemPort := { layout := .chw, base := parentBase, chanStride := rowBN, rowStride := rowBN }
    parentBase ≤ dst.base ∧
    dst.base + dst.extent heads mi n ≤ parentBase + parentPort.extent (heads * totalM) 1 n := by
  intro rowBN parentPort
  have hExtSlice : dst.extent heads mi n = (heads - 1) * (totalM * rowBN) + mi * rowBN := by
    unfold NeMatmulDstPort.extent; simp only [hDstDma, Bool.false_eq_true, ↓reduceIte, rowBN]
    rw [pred_mul_eq_of_eq_one_or_eq hDstNSt, pred_mul_eq_of_eq_one_or_eq hDstMSt,
      Nat.add_assoc, pred_mul_add hmiPos]
  rw [hDstBase, canonChw_h1_extent (Nat.mul_pos hPos.1 hPos.2.1), hExtSlice]
  refine ⟨Nat.le_add_right _ _, by
    rw [Nat.add_assoc parentBase]; apply Nat.add_le_add_left
    calc curM0 * rowBN + ((heads - 1) * (totalM * rowBN) + mi * rowBN)
        = (heads - 1) * (totalM * rowBN) + (curM0 + mi) * rowBN := by rw [Nat.add_left_comm, ← Nat.add_mul]
      _ ≤ (heads - 1) * (totalM * rowBN) + totalM * rowBN := Nat.add_le_add_left (Nat.mul_le_mul_right rowBN hBound) _
      _ = heads * totalM * rowBN := by rw [← Nat.mul_assoc, ← Nat.add_mul, pred_mul_add hPos.1]⟩

private theorem frame_of_mem_loc {st st1 : ProgState}
    {boundReg reg : MemRegion} {boundD d : TensorDims} {t : Tensor UInt16 d}
    {loc : LiveLocMap} {tid1 tid2 : Nat} {stages : List L2Range}
    (hDisj : checkDisjointAll boundReg boundD tid1 loc = .ok ())
    (hStage : checkStageDisjointAll stages tid2 loc = .ok ())
    (hMem : (reg, d) ∈ loc.map (fun e => (e.2.1, e.2.2.1)))
    (hV : RegionValid reg d) (hM : RegionMatches st reg d t)
    (hFrame : ∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
      regionDisjointFromWrite boundReg boundD liveReg liveD = true →
      (liveReg.target = .l2 →
        ∀ r ∈ stages,
          r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
      RegionMatches st1 liveReg liveD liveT) :
    RegionMatches st1 reg d t := by
  rw [List.mem_map] at hMem
  rcases hMem with ⟨⟨v, r, d', n⟩, hm, heq⟩
  simp only [Prod.mk.injEq] at heq; rcases heq with ⟨hr, hd⟩; subst r d'
  exact hFrame reg d t hV hM (checkDisjointAll_elim hDisj v reg d n hm)
    (checkStageDisjointAll_elim hStage v reg d n hm)

/-- Single DMA matmul slice step used by both slice 0 (`validateMatmulSlices_sound`) and
    subsequent slices (`validateMatmulSlicesRest_sound`). -/
private theorem neMatmul_dmaSlice_step
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks taskId0 taskId : Nat}
    {vEnv : DagEnv} {loc : LiveLocMap}
    {heads k n curM0 mi totalM : Nat} {scaleBits : UInt16}
    {aReg bReg : MemRegion} {parentTgt : MemTarget} {parentBase : Nat}
    {task : DecodedTask} {dst : NeMatmulDstPort} {stages : List L2Range}
    {st : ProgState}
    {ta : Tensor UInt16 { c := heads * totalM, h := 1, w := k }}
    {tb : Tensor UInt16 { c := heads * k, h := 1, w := n }}
    (hPos : 0 < heads ∧ 0 < totalM ∧ 0 < k ∧ 0 < n) (hmiPos : 0 < mi) (hBound : curM0 + mi ≤ totalM)
    (hNotL2 : parentTgt ≠ .l2) (hInv : LiveStateMatch out0 vEnv loc st)
    (hAM : RegionMatches st aReg { c := heads * totalM, h := 1, w := k } ta)
    (hBM : RegionMatches st bReg { c := heads * k, h := 1, w := n } tb)
    (hAV : RegionValid aReg { c := heads * totalM, h := 1, w := k })
    (hBV : RegionValid bReg { c := heads * k, h := 1, w := n })
    (hAMem : (aReg, { c := heads * totalM, h := 1, w := k }) ∈ loc.map (fun e => (e.2.1, e.2.2.1)))
    (hBMem : (bReg, { c := heads * k, h := 1, w := n }) ∈ loc.map (fun e => (e.2.1, e.2.2.1)))
    (hNodupB : decide (task.writes.map (·.byteAddr)).toList.Nodup = true)
    (hCls : classifyTask task = .neMatmul)
    (hRaw : validateDagNeMatmulRaw info out0 totalTasks taskId task.writes heads mi k n curM0 totalM
      scaleBits aReg bReg = .ok (dst, stages))
    (hDstDma : dst.isL2 = false) (hDstTgt : dst.target = parentTgt)
    (hDstBase : dst.base = parentBase + curM0 * alignUp (2 * n) 64)
    (hDstMSt : mi = 1 ∨ dst.mStride = alignUp (2 * n) 64)
    (hDstNSt : heads = 1 ∨ dst.nStride = totalM * alignUp (2 * n) 64)
    (hParentDisj : checkDisjointAll
      (MemRegion.mk parentTgt (MemPort.mk .chw parentBase (alignUp (2 * n) 64) (alignUp (2 * n) 64)))
      { c := heads * totalM, h := 1, w := n } taskId0 loc = .ok ())
    (hStageAll : checkStageDisjointAll stages taskId loc = .ok ())
    (hPrev : ∀ buf0, st.readBuf parentTgt = .ok buf0 → MatmulBufPrefix scaleBits ta tb parentBase curM0 buf0) :
    dst.base % 64 = 0 ∧
    ∃ st1 buf1,
      Machine.stepTask hwx info totalTasks taskId task st = .ok st1 ∧
      LiveStateMatch out0 vEnv loc st1 ∧
      RegionMatches st1 aReg { c := heads * totalM, h := 1, w := k } ta ∧
      RegionMatches st1 bReg { c := heads * k, h := 1, w := n } tb ∧
      st1.readBuf parentTgt = .ok buf1 ∧
      MatmulBufPrefix scaleBits ta tb parentBase (curM0 + mi) buf1 ∧
      st1.inputs = st.inputs ∧
      ((∀ a sp, parentTgt ≠ .outputSurf a sp) → st1.outputs = st.outputs) := by
  let rowBN := alignUp (2 * n) 64
  let parentPort : MemPort := { layout := .chw, base := parentBase, chanStride := rowBN, rowStride := rowBN }
  obtain ⟨hDstPortV, hOutMatch, _, stRaw, hWb, hStepRaw⟩ :=
    validateDagNeMatmulRaw_sound ⟨hPos.1, hmiPos, hPos.2.2.1, hPos.2.2.2, hBound⟩ hInv.1 hAM hBM hRaw
  let st1 : ProgState := { stRaw with l2 := poisonRanges stRaw.l2 stages }
  have hStep1 : Machine.stepTask hwx info totalTasks taskId task st = .ok st1 := by
    unfold Machine.stepTask; simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hStepRaw
  obtain ⟨hOuts1, hIn1, hOut1, _, ⟨buf0, hRead0, hReadRaw⟩, hFrame1⟩ :=
    writeNeMatmulBuf_effects (boundReg := { target := parentTgt, port := parentPort })
      (boundD := { c := heads * totalM, h := 1, w := n }) hInv.1 hDstPortV hOutMatch hDstTgt
      (dmaSlice_range_in_parent ⟨hPos.1, hPos.2.1, hPos.2.2.2⟩ hmiPos hBound hDstDma hDstBase hDstMSt hDstNSt) hWb
  have hInv1 : LiveStateMatch out0 vEnv loc st1 :=
    ⟨hOuts1, fun vk rk dk nk hmk => by
      rcases hInv.2 vk rk dk nk hmk with ⟨hrv, tk, htk, hrm, hrn⟩
      exact ⟨hrv, tk, htk, hFrame1 rk dk tk hrv hrm (checkDisjointAll_elim hParentDisj vk rk dk nk hmk)
        (checkStageDisjointAll_elim hStageAll vk rk dk nk hmk), hrn⟩⟩
  refine ⟨hDstPortV.1, st1, _, hStep1, hInv1,
    frame_of_mem_loc hParentDisj hStageAll hAMem hAV hAM hFrame1,
    frame_of_mem_loc hParentDisj hStageAll hBMem hBV hBM hFrame1,
    by rw [show st1.readBuf parentTgt = stRaw.readBuf parentTgt by
          cases parentTgt with | l2 => exact absurd rfl hNotL2 | inputSurf _ _ | outputSurf _ _ | scratch _ => rfl,
        ← hDstTgt]; exact hReadRaw,
    fun bi row hrow hrowTot ni => ?_, hIn1,
    fun hne => hOut1 (fun a sp heq => hne a sp (hDstTgt.symm.trans heq))⟩
  by_cases hEarly : row < curM0
  · have hDisjEarly := neMatmulDstPort_disjoint_earlier_row hDstDma hDstBase hDstMSt hDstNSt hmiPos hBound bi.isLt hEarly ni.isLt
    have hBase64 : parentBase % 64 = 0 := by
      have h1 := hDstBase ▸ hDstPortV.1; rwa [Nat.add_mod, mul_mod_zero_of_right (alignUp64_dvd _), Nat.add_zero, Nat.mod_mod] at h1
    have hbEv : (parentBase + (bi.val * totalM + row) * rowBN + 2 * ni.val) % 2 = 0 :=
      add_mod_zero_of_both (add_mod_zero_of_both (mod2_of_mod64 hBase64) (mul_mod_zero_of_right (mod2_of_mod64 (alignUp64_dvd _)))) (Nat.mul_mod_right 2 _)
    have hOffEq : parentPort.offset (bi.val * totalM + row) 0 ni.val = parentBase + (bi.val * totalM + row) * rowBN + 2 * ni.val := by
      simp only [parentPort, MemPort.offset, Nat.zero_mul, Nat.add_zero]
    rw [hOffEq, read_writeNeMatmulDstRegion_outside_cell buf0 hbEv hDisjEarly.1 hDisjEarly.2, ← hOffEq]
    exact hPrev buf0 (hDstTgt ▸ hRead0) bi row hEarly hrowTot ni
  · have hRowSplit : curM0 + (row - curM0) = row := Nat.add_sub_of_le (Nat.le_of_not_lt hEarly)
    have hmi' : row - curM0 < mi := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hEarly) hrow
    have hOffEq : parentPort.offset (bi.val * totalM + row) 0 ni.val = dst.offset bi.val (row - curM0) ni.val := by
      unfold MemPort.offset NeMatmulDstPort.offset; simp only [parentPort, Nat.zero_mul, Nat.add_zero, hDstBase]
      rw [mul_eq_of_eq_one_or_eq bi.isLt hDstNSt, mul_eq_of_eq_one_or_eq hmi' hDstMSt, chw_row_shift_offset, hRowSplit]
    rw [hOffEq, read_writeNeMatmulDstRegion_same buf0 hDstPortV bi.isLt hmi' ni.isLt]
    simp only [bi.isLt, hmi', ni.isLt, and_self, ↓reduceDIte, hRowSplit]

private theorem validateMatmulSlicesRest_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks taskId0 : Nat}
    {vEnv : DagEnv} {loc : LiveLocMap}
    {heads k n totalM : Nat} {scaleBits : UInt16}
    {aReg bReg : MemRegion} {parentTgt : MemTarget} {parentBase : Nat}
    {ta : Tensor UInt16 { c := heads * totalM, h := 1, w := k }}
    {tb : Tensor UInt16 { c := heads * k, h := 1, w := n }}
    (hPos : 0 < heads ∧ 0 < totalM ∧ 0 < k ∧ 0 < n) (hNotL2 : parentTgt ≠ .l2)
    (hParentDisj : checkDisjointAll
      (MemRegion.mk parentTgt (MemPort.mk .chw parentBase (alignUp (2 * n) 64) (alignUp (2 * n) 64)))
      { c := heads * totalM, h := 1, w := n } taskId0 loc = .ok ()) :
    let outDims : TensorDims := { c := heads * totalM, h := 1, w := n }
    let rowBN := alignUp (2 * n) 64
    let parentPort : MemPort := { layout := .chw, base := parentBase, chanStride := rowBN, rowStride := rowBN }
    ∀ {curM0 taskId nextTaskId : Nat}
      {slices : List (ValueId × Nat × Nat)} {tasks remTasks : List DecodedTask}
      {st : ProgState} {buf0 : Surface UInt16},
      LiveStateMatch out0 vEnv loc st →
      RegionMatches st aReg { c := heads * totalM, h := 1, w := k } ta →
      RegionMatches st bReg { c := heads * k, h := 1, w := n } tb →
      RegionValid aReg { c := heads * totalM, h := 1, w := k } →
      RegionValid bReg { c := heads * k, h := 1, w := n } →
      (aReg, { c := heads * totalM, h := 1, w := k }) ∈ loc.map (fun e => (e.2.1, e.2.2.1)) →
      (bReg, { c := heads * k, h := 1, w := n }) ∈ loc.map (fun e => (e.2.1, e.2.2.1)) →
      MatmulSlicePartition curM0 totalM slices →
      st.readBuf parentTgt = .ok buf0 →
      MatmulBufPrefix scaleBits ta tb parentBase curM0 buf0 →
      validateMatmulSlicesRest info out0 totalTasks heads k n totalM scaleBits aReg bReg
        loc parentTgt parentBase rowBN taskId slices tasks = .ok (nextTaskId, remTasks) →
      ∃ tsConsumed stFinal bufF,
        tasks = tsConsumed ++ remTasks ∧
        nextTaskId = taskId + tsConsumed.length ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        LiveStateMatch out0 vEnv loc stFinal ∧
        stFinal.readBuf parentTgt = .ok bufF ∧
        (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (ni : Fin outDims.w),
          bufF.getD (parentPort.offset ch.val r.val ni.val / 2) none =
            some (matmulCell scaleBits ta tb ⟨ch.val / totalM, div_lt_of_lt_mul_comm ch.isLt⟩
              (ch.val % totalM) (Nat.mod_lt ch.val hPos.2.1) ni)) ∧
        stFinal.inputs = st.inputs ∧
        ((∀ a sp, parentTgt ≠ .outputSurf a sp) → stFinal.outputs = st.outputs) := by
  intro outDims rowBN parentPort curM0 taskId nextTaskId slices
  induction slices generalizing curM0 taskId with
  | nil =>
    intro tasks remTasks st buf0 hInv _ _ _ _ _ _ hPart hRead0 hPrev hVal
    cases hVal; dsimp only [MatmulSlicePartition] at hPart
    refine ⟨[], st, buf0, rfl, rfl, rfl, hInv, hRead0, fun ch r ni => ?_, rfl, fun _ => rfl⟩
    have hrow := Nat.mod_lt ch.val hPos.2.1
    simpa only [Nat.lt_one_iff.mp r.isLt, div_mul_add_mod] using
      hPrev ⟨ch.val / totalM, div_lt_of_lt_mul_comm ch.isLt⟩ (ch.val % totalM) (hPart.symm ▸ hrow) hrow ni
  | cons s restSlices ih =>
    rcases s with ⟨_, m0, mi⟩
    intro tasks remTasks st buf0 hInv hAM hBM hAV hBV hAMem hBMem hPart hRead0 hPrev hVal
    cases tasks with
    | nil => cases hVal
    | cons task restTasks =>
      rcases hPart with ⟨rfl, hmi1, _, hBound, hPartRest⟩
      unfold validateMatmulSlicesRest at hVal
      refine ebind_guard hVal fun hNodupB hVal1 => ?_; clear hVal
      refine ebind_guard hVal1 fun hClsRaw hVal2 => ?_; clear hVal1
      refine ebind hVal2 fun p hRaw hVal3 => ?_; clear hVal2
      rcases p with ⟨dst, stages⟩; dsimp only at hVal3
      refine ebind_guard hVal3 fun hDstMatch hVal4 => ?_; clear hVal3
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hDstMatch
      refine ebind hVal4 fun _ hStageAll hRestVal => ?_; clear hVal4
      obtain ⟨_, st1, buf1, hStep1, hInv1, hAM1, hBM1, hRead1, hPrev1, hIn1, hOut1⟩ :=
        neMatmul_dmaSlice_step (hwx := hwx) (taskId0 := taskId0) hPos hmi1 hBound hNotL2
          hInv hAM hBM hAV hBV hAMem hBMem hNodupB (taskKind_eq_of_beq hClsRaw) hRaw
          hDstMatch.1.1.1.1 (memTarget_eq_of_beq hDstMatch.1.1.1.2)
          hDstMatch.1.1.2 hDstMatch.1.2 hDstMatch.2 hParentDisj hStageAll
          (fun buf' hR' => ok_eq_of_eq_ok hRead0 hR' ▸ hPrev)
      obtain ⟨tsRest, stFinal, bufF, hTasksRest, hNextId, hRunRest, hInvF, hReadF, hElemF, hInF, hOutF⟩ :=
        ih hInv1 hAM1 hBM1 hAV hBV hAMem hBMem hPartRest hRead1 hPrev1 hRestVal
      exact ⟨task :: tsRest, stFinal, bufF, by rw [hTasksRest]; rfl,
        by rw [hNextId, List.length_cons, Nat.add_right_comm, Nat.add_assoc],
        by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
        hInvF, hReadF, hElemF, hInF.trans hIn1, fun hne => (hOutF hne).trans (hOut1 hne)⟩

theorem validateMatmulSlices_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks : Nat}
    {vEnv : DagEnv} {loc : LiveLocMap}
    {heads k n totalM : Nat} {scaleBits : UInt16}
    {aReg bReg parentReg : MemRegion} {taskId nextTaskId : Nat}
    {slices : List (ValueId × Nat × Nat)} {tasks remTasks : List DecodedTask}
    {st : ProgState} {forbidOutputSurf : Bool}
    {ta : Tensor UInt16 { c := heads * totalM, h := 1, w := k }}
    {tb : Tensor UInt16 { c := heads * k, h := 1, w := n }}
    (hPos : 0 < heads ∧ 0 < totalM ∧ 0 < k ∧ 0 < n)
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hAM : RegionMatches st aReg { c := heads * totalM, h := 1, w := k } ta)
    (hBM : RegionMatches st bReg { c := heads * k, h := 1, w := n } tb)
    (hAV : RegionValid aReg { c := heads * totalM, h := 1, w := k })
    (hBV : RegionValid bReg { c := heads * k, h := 1, w := n })
    (hAMem : (aReg, { c := heads * totalM, h := 1, w := k }) ∈ loc.map (fun e => (e.2.1, e.2.2.1)))
    (hBMem : (bReg, { c := heads * k, h := 1, w := n }) ∈ loc.map (fun e => (e.2.1, e.2.2.1)))
    (hPart : MatmulSlicePartition 0 totalM slices)
    (hVal : validateMatmulSlices info out0 totalTasks heads k n totalM scaleBits aReg bReg
      loc taskId slices tasks forbidOutputSurf = .ok (parentReg, nextTaskId, remTasks)) :
    let outDims : TensorDims := { c := heads * totalM, h := 1, w := n }
    let fullOutT : Tensor UInt16 outDims := fun outCh _ ni =>
      let bi := outCh.val / totalM
      let row := outCh.val % totalM
      have hbi : bi < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact outCh.isLt)
      have hrow : row < totalM := Nat.mod_lt _ hPos.2.1
      have hACh : bi * totalM + row < heads * totalM :=
        calc bi * totalM + row < bi * totalM + totalM := Nat.add_lt_add_left hrow _
          _ = (bi + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ heads * totalM := Nat.mul_le_mul_right totalM hbi
      evalNeMatmulCell k scaleBits
        (fun ki => if hki : ki < k then ta ⟨bi * totalM + row, hACh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
        (fun ki => if hki : ki < k then
          have hBCh : bi * k + ki < heads * k :=
            calc bi * k + ki < bi * k + k := Nat.add_lt_add_left hki _
              _ = (bi + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ heads * k := Nat.mul_le_mul_right k hbi
          tb ⟨bi * k + ki, hBCh⟩ ⟨0, Nat.zero_lt_one⟩ ni
        else 0x0000)
    RegionValid parentReg outDims ∧
    TensorNormed outDims fullOutT ∧
    ∃ tsConsumed stFinal,
      tasks = tsConsumed ++ remTasks ∧
      nextTaskId = taskId + tsConsumed.length ∧
      Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
      LiveStateMatch out0 vEnv loc stFinal ∧
      RegionMatches stFinal parentReg outDims fullOutT ∧
      stFinal.inputs = st.inputs ∧
      (forbidOutputSurf = true → stFinal.outputs = st.outputs) := by
  intro outDims fullOutT
  unfold validateMatmulSlices at hVal
  cases slices with
  | nil => cases hVal
  | cons s0 restSlices =>
    rcases s0 with ⟨_, m0, mi0⟩
    cases tasks with
    | nil => cases hVal
    | cons task0 restTasks =>
      rcases hPart with ⟨rfl, hmi1, _, hBound, hPartRest⟩
      refine ebind_guard hVal fun _ hVal1 => ?_; clear hVal
      refine ebind_guard hVal1 fun hNodupB hVal2 => ?_; clear hVal1
      refine ebind_guard hVal2 fun hClsRaw hVal3 => ?_; clear hVal2
      refine ebind hVal3 fun p0 hRaw0 hVal4 => ?_; clear hVal3
      rcases p0 with ⟨dst0, stages0⟩; dsimp only at hVal4
      refine ebind_guard hVal4 fun hDmaB hVal5 => ?_; clear hVal4
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hDmaB
      have hDst0NotL2 : dst0.target ≠ .l2 := fun hEq => by have := hDmaB.2; rw [hEq] at this; cases this
      obtain ⟨hNoOutF, hVal6⟩ := guardForbidOutputSurf_ok
        (dst := { target := dst0.target, port := { layout := .chw, base := dst0.base, chanStride := 0, rowStride := 0 } }) hVal5; clear hVal5
      refine ebind_guard hVal6 fun hSt0 hVal7 => ?_; clear hVal6
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hSt0
      refine ebind3 hVal7 fun _ _ pRes hDisjAll hStage0 hRestVal hPure => ?_; clear hVal7
      rcases pRes with ⟨nextTaskId', remTasks'⟩; dsimp only at hPure
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
      rcases hPure with ⟨hParentEq, rfl, rfl⟩
      obtain ⟨hBase64, st1, buf1, hStep0, hInv1, hAM1, hBM1, hRead1, hPrev1, hIn1, hOut1⟩ :=
        neMatmul_dmaSlice_step (hwx := hwx) (taskId0 := taskId) hPos hmi1 hBound hDst0NotL2
          hInv hAM hBM hAV hBV hAMem hBMem hNodupB (taskKind_eq_of_beq hClsRaw) hRaw0 hDmaB.1 rfl
          (by simp only [Nat.zero_mul, Nat.add_zero]) hSt0.1 hSt0.2 hDisjAll hStage0 (fun _ _ _ _ h => absurd h (Nat.not_lt_zero _))
      obtain ⟨tsRest, stFinal, bufF, hTasksRest, hNextId, hRunRest, hInvF, hReadF, hElemF, hInF, hOutF⟩ :=
        validateMatmulSlicesRest_sound (hwx := hwx) (taskId0 := taskId) hPos hDst0NotL2
          hDisjAll hInv1 hAM1 hBM1 hAV hBV hAMem hBMem (by simpa only [Nat.zero_add] using hPartRest) hRead1 hPrev1 hRestVal
      rw [← hParentEq]
      exact ⟨⟨Nat.mul_pos hPos.1 hPos.2.1, Nat.zero_lt_one, hPos.2.2.2,
          ⟨hBase64, alignUp64_dvd _, alignUp64_dvd _, alignUp64_ge _, Nat.one_mul _ ▸ Nat.le_refl _⟩⟩,
        fun _ _ _ => neNorm_evalNeMatmulCell _ _ _ _, task0 :: tsRest, stFinal,
        by rw [hTasksRest]; rfl, by rw [hNextId, List.length_cons, Nat.add_right_comm, Nat.add_assoc],
        by simp only [Machine.runTasksFrom, hStep0, bind, Except.bind]; exact hRunRest,
        hInvF, ⟨bufF, hReadF, hElemF⟩, hInF.trans hIn1, fun hF => (hOutF (hNoOutF hF)).trans (hOut1 (hNoOutF hF))⟩

end Vane.Proofs
