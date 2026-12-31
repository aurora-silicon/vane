module

public import Vane.Spec.Machine
import Vane.Proofs.BackendDag.Core
import Vane.Proofs.MachinePortHelpers.NeMatmul
import Vane.Proofs.MachinePortHelpers.Arith
import Vane.Proofs.ProofHelpers

public section

/-!
# Helper Lemmas for NE MatMul Validation (`Vane.Proofs.BackendDag.MatmulHelpers`)

Port-validity, coordinate-inverse, disjointness, and buffer-write frame lemmas
supporting `Vane.Proofs.BackendDag.Matmul`.
-/

namespace Vane.Proofs

open Vane.Binary Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify Vane.Pe Vane.IR
open Vane.Proofs.MachinePortHelpers Vane.Proofs.ProofHelpers
open Vane.Backend.ValidatePe Vane.Backend.ValidateDag Vane.Spec Vane.Spec.Machine

private theorem two_mul_add_one_lt_of_le {x n m : Nat} (hx : x < n) (hm : 2 * n ≤ m) : 2 * x + 1 < m :=
  Nat.lt_of_lt_of_le (two_mul_add_one_lt hx) hm

/-- Invariant guaranteed by `decodeNeMatmulDstPort info ws b m n = .ok dst`. -/
@[expose] def NeMatmulDstPortValid (dst : NeMatmulDstPort) (_b m n : Nat) : Prop :=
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

theorem decodeNeMatmulDstPort_valid {info : HwxInfo} {ws : Array DecodedWrite}
    {b m n : Nat} {dst : NeMatmulDstPort}
    (hOk : decodeNeMatmulDstPort info ws b m n = .ok dst) :
    NeMatmulDstPortValid dst b m n := by
  rcases decodeNeMatmulDstPort_props hOk with ⟨⟨hB, hM⟩, hNI⟩
  exact ⟨hB, hNI, hM⟩

theorem decodeNeMatmulSrcPort_l2 {info : HwxInfo} {ws : Array DecodedWrite}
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

theorem read_writeNeMatmulDstRegion_same (buf : Surface UInt16) {dst : NeMatmulDstPort}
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

theorem read_writeNeMatmulDstRegion_outside_cell (buf : Surface UInt16)
    {dst : NeMatmulDstPort} {b m n byteOff : Nat} (hbEv : byteOff % 2 = 0)
    (hCo : dst.coordOf b m n byteOff = none) (hRow : dst.inWrittenRow b m n byteOff = false)
    (val : Nat → Nat → Nat → Option UInt16) :
    (writeNeMatmulDstRegion buf dst b m n (dst.extent b m n) val).getD (byteOff / 2) none =
      buf.getD (byteOff / 2) none :=
  ofFn_getD_outside buf _ (byteOff / 2) _ fun _ => by
    simp only [two_mul_div_two hbEv, hCo, hRow, Bool.false_eq_true, ↓reduceIte]

theorem read_writeNeMatmulDstRegion_disjoint (buf : Surface UInt16)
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
theorem neMatmulDstPort_disjoint_earlier_row {dst : NeMatmulDstPort}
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

theorem neMatmulDstPort_coordOf_bounds {dst : NeMatmulDstPort} {b m n byteOff bi mi ni : Nat}
    (hCo : dst.coordOf b m n byteOff = some (bi, mi, ni)) : bi < b ∧ mi < m ∧ ni < n := by
  unfold NeMatmulDstPort.coordOf at hCo
  by_cases hlt : byteOff < dst.base
  · simp only [hlt, ↓reduceIte] at hCo; cases hCo
  · simp only [hlt, ↓reduceIte] at hCo
    by_cases hc : (byteOff - dst.base) / dst.nStride < b ∧ (byteOff - dst.base) % dst.nStride / dst.mStride < m ∧
        (byteOff - dst.base) % dst.nStride % dst.mStride % 2 = 0 ∧ (byteOff - dst.base) % dst.nStride % dst.mStride / 2 < n
    · simp only [hc] at hCo; cases hCo; exact ⟨hc.1, hc.2.1, hc.2.2.2⟩
    · simp only [hc, ↓reduceIte] at hCo; cases hCo

end Vane.Proofs
