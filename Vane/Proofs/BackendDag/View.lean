module
import Vane.Proofs.BackendDag.Core
public import Vane.Proofs.BackendDag.View.Helpers
public import Vane.Proofs.BackendDag.View.Dma

import Vane.Proofs.ProofHelpers
import Vane.Proofs.WordLayout
import all Vane.Backend.ValidateDag

public section

/-!
# Soundness of Verified View Validators (`validateDagReshape`, `validateDagTranspose`, `validateDagMatmulTr`)

Proves single-task soundness of the three new `.neView` translation validators against
`Vane.Spec.Machine.stepNeView`:
- `validateDagReshape_sound` (both `applyNorm = false` requiring `srcNorm = true` and `applyNorm = true`)
- `validateDagTranspose_sound` (all 4D batch-1 permutations, both plain mode and T-mode including
  `planTransposeScratch`)
- `validateDagMatmulTr_sound` (batched `[heads, rows, cols] -> [heads, cols, rows]` in head-stacked CHW)
-/

namespace Vane.Proofs

open Vane.Binary Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify Vane.Pe Vane.IR
open Vane.Backend.ValidatePe Vane.Backend.ValidateDag Vane.Spec Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 2. `validateDagReshape_sound`
-- ============================================================================

private theorem flat_lt_inDims {inDims outDims : TensorDims}
    (hCount : inDims.c * inDims.h * inDims.w = outDims.c * outDims.h * outDims.w)
    (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) :
    (ch.val * outDims.h + r.val) * outDims.w + col.val < inDims.c * (inDims.h * inDims.w) := by
  rw [← Nat.mul_assoc, hCount]
  exact mul_add_lt_mul (mul_add_lt_mul ch.isLt r.isLt) col.isLt

private theorem reshape_offset_match {base : Nat} {inDims outDims : TensorDims} {src : NeViewSrcPort}
    (hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hCount : inDims.c * inDims.h * inDims.w = outDims.c * outDims.h * outDims.w) (hBase : src.base = base)
    (hLayout :
      ((outDims.w = inDims.w ∧ (outDims.h = 1 ∨ src.hStride = surfRow inDims)) ∧
        (outDims.c = 1 ∨ src.cStride = outDims.h * surfRow inDims)) ∨
      (((inDims.w % 32 = 0 ∨ (inDims.c = 1 ∧ inDims.h = 1)) ∧
        (outDims.h = 1 ∨ src.hStride = 2 * outDims.w)) ∧ (outDims.c = 1 ∨ src.cStride = 2 * outDims.h * outDims.w)))
    (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) :
    let flat := (ch.val * outDims.h + r.val) * outDims.w + col.val
    let inHw := inDims.h * inDims.w
    src.offset 0 ch.val r.val col.val =
      (canonChwPort base inDims).offset (flat / inHw) ((flat % inHw) / inDims.w) ((flat % inHw) % inDims.w) := by
  intro flat inHw
  have hFlatLt : flat < inDims.c * inHw := flat_lt_inDims hCount ch r col
  rcases hLayout with ⟨⟨hwEq, hhSt⟩, hcSt⟩ | ⟨⟨hDense, hhSt⟩, hcSt⟩
  · let row := ch.val * outDims.h + r.val; let q := row / inDims.h; let s := row % inDims.h
    have hs : s < inDims.h := Nat.mod_lt _ hInPos.2.1; have hCol : col.val < inDims.w := hwEq ▸ col.isLt
    have hRowEq : q * inDims.h + s = row := by rw [Nat.mul_comm, Nat.div_add_mod]
    have hFlatEq : flat = q * inHw + (s * inDims.w + col.val) := by
      dsimp only [inHw]; rw [show flat = row * inDims.w + col.val by simp only [flat, row, hwEq], ← hRowEq, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    rcases div_mod_linear (a := q) (mul_add_lt_mul hs hCol) with ⟨hd1, hm1⟩
    rcases div_mod_linear (a := s) hCol with ⟨hd2, hm2⟩
    unfold NeViewSrcPort.offset canonChwPort MemPort.offset
    rw [hBase, mul_eq_of_eq_one_or_eq ch.isLt hcSt, mul_eq_of_eq_one_or_eq r.isLt hhSt, hFlatEq, hd1, hm1, hd2, hm2]
    simp only [Nat.zero_mul, Nat.add_zero, surfPlane]
    rw [Nat.add_assoc base, ← Nat.mul_assoc ch.val, ← Nat.add_mul, Nat.add_assoc base (q * _), ← Nat.mul_assoc q, ← Nat.add_mul, hRowEq]
  · have hLhs : src.offset 0 ch.val r.val col.val = base + 2 * flat := by
      unfold NeViewSrcPort.offset; rw [hBase, mul_eq_of_eq_one_or_eq ch.isLt hcSt, mul_eq_of_eq_one_or_eq r.isLt hhSt]
      simp only [Nat.zero_mul, Nat.add_zero, flat]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add,
        show ch.val * (2 * outDims.h * outDims.w) = 2 * (ch.val * outDims.h * outDims.w) by rw [Nat.mul_assoc 2, Nat.mul_left_comm, ← Nat.mul_assoc ch.val],
        Nat.mul_left_comm r.val 2, Nat.add_assoc base, Nat.add_assoc base]
    rw [hLhs]; unfold canonChwPort MemPort.offset
    rcases hDense with hw32 | ⟨hc1, hh1⟩
    · have hRowEq : surfRow inDims = 2 * inDims.w :=
        alignUp_of_dvd (by rw [show (64 : Nat) = 2 * 32 from rfl, Nat.mul_mod_mul_left, hw32, Nat.mul_zero])
      have hPlaneEq : surfPlane inDims = 2 * inHw := by unfold surfPlane; rw [hRowEq]; exact Nat.mul_left_comm inDims.h 2 inDims.w
      rw [hRowEq, hPlaneEq]; dsimp only
      have hRecomb : (flat / inHw) * inHw + ((flat % inHw) / inDims.w) * inDims.w + (flat % inHw) % inDims.w = flat := by
        rw [Nat.add_assoc, Nat.mul_comm ((flat % inHw) / inDims.w), Nat.div_add_mod, Nat.mul_comm (flat / inHw), Nat.div_add_mod]
      rw [Nat.add_assoc base, Nat.add_assoc base, Nat.mul_left_comm (flat / inHw) 2, Nat.mul_left_comm ((flat % inHw) / inDims.w) 2, ← Nat.mul_add, ← Nat.mul_add, hRecomb]
    · have hLtHw : flat < inHw := by rw [hc1, Nat.one_mul] at hFlatLt; exact hFlatLt
      have hLtW : flat < inDims.w := by simpa only [inHw, hh1, Nat.one_mul] using hLtHw
      rw [Nat.div_eq_of_lt hLtHw, Nat.mod_eq_of_lt hLtHw, Nat.div_eq_of_lt hLtW, Nat.mod_eq_of_lt hLtW]; simp only [Nat.zero_mul, Nat.add_zero]

private theorem writeNeViewBuf_batch1_ignore_ni {st : ProgState} {dst : NeViewDstPort} {c h w : Nat}
    (val : Nat → Nat → Nat → Nat → Option UInt16)
    (hCoord : ∀ b, dst.coordOf 1 c h w b = ((dst.toMemRegion3D c h w).port.coordOf c h w b).map fun p => (0, p.1, p.2.1, p.2.2)) :
    st.writeNeViewBuf dst 1 c h w val = st.writeNeViewBuf dst 1 c h w (fun _ => val 0) := by
  have hReg : ∀ buf, writeNeViewDstRegion buf dst 1 c h w (dst.extent 1 c h w) val =
      writeNeViewDstRegion buf dst 1 c h w (dst.extent 1 c h w) (fun _ => val 0) := fun buf => by
    unfold writeNeViewDstRegion; congr 1; funext i; rw [hCoord (2 * i.val)]
    cases (dst.toMemRegion3D c h w).port.coordOf c h w (2 * i.val) <;> rfl
  unfold ProgState.writeNeViewBuf; cases dst.target <;> simp only [hReg]

private theorem neView_l2_stage_disjoint {target : Target} {ws : Array DecodedWrite}
    {src : NeViewSrcPort} {dst : NeViewDstPort} {outDims : TensorDims} {th : Nat}
    {ctrl : NeViewCtrl} {srcStage? dstStage? : Option L2Range}
    (hDstTgt : (dst.toMemRegion3D outDims.c outDims.h outDims.w).target = dst.target)
    (hDstExt : dst.extent 1 outDims.c outDims.h outDims.w = (dst.toMemRegion3D outDims.c outDims.h outDims.w).port.extent outDims.c outDims.h outDims.w)
    (hDecDstSt : decodeNeViewDstStage target ws dst outDims.c outDims.w th ctrl = .ok dstStage?)
    (hL2Ok : checkIntraTaskL2 (neViewL2Accesses src dst 1 outDims.c outDims.h outDims.w outDims.c outDims.w srcStage? dstStage?) = .ok ()) :
    (dst.toMemRegion3D outDims.c outDims.h outDims.w).target = .l2 →
    ∀ r ∈ srcStage?.toList ++ dstStage?.toList,
      r.disjoint (L2Range.mk (dst.toMemRegion3D outDims.c outDims.h outDims.w).port.base
        ((dst.toMemRegion3D outDims.c outDims.h outDims.w).port.base +
          (dst.toMemRegion3D outDims.c outDims.h outDims.w).port.extent outDims.c outDims.h outDims.w)) = true := by
  intro hL23 r hr; have hL2 : dst.target = .l2 := hDstTgt ▸ hL23
  have hDstNone := decodeNeViewDstStage_none_of_l2 hDecDstSt hL2; subst hDstNone
  cases hss : srcStage? with
  | none => simp only [hss, Option.toList_none, List.append_nil, List.not_mem_nil] at hr
  | some s =>
    simp only [hss, Option.toList_some, Option.toList_none, List.append_nil, List.mem_singleton] at hr; subst hr
    have hBase3 : (dst.toMemRegion3D outDims.c outDims.h outDims.w).port.base = dst.base := by
      unfold NeViewDstPort.toMemRegion3D; cases dst.isL2 <;> rfl
    rw [hss] at hL2Ok
    simp only [neViewL2Accesses, hL2, Option.map_some, Option.map_none, Option.toList_some, Option.toList_none, List.append_nil] at hL2Ok
    rw [hBase3, ← hDstExt]
    exact checkIntraTaskL2_append hL2Ok (List.mem_append_right _ (List.mem_singleton_self _)) (List.mem_singleton_self _) (Or.inl rfl)

theorem validateDagReshape_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {ws : Array DecodedWrite}
    {inDims outDims : TensorDims} {applyNorm : Bool}
    {srcReg dstReg : MemRegion} {stages : List L2Range} {taskId : Nat}
    {st : ProgState} {t : Tensor UInt16 inDims}
    (hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hCount : inDims.c * inDims.h * inDims.w = outDims.c * outDims.h * outDims.w)
    (hNormReq : applyNorm = false → TensorNormed inDims t)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg inDims t)
    (hVal : validateDagReshape info out0 ws inDims outDims srcReg taskId = .ok (dstReg, stages)) :
    let outT : Tensor UInt16 outDims := fun ch r col =>
      let flat := (ch.val * outDims.h + r.val) * outDims.w + col.val
      let inHw := inDims.h * inDims.w
      have hInHwPos : 0 < inHw := Nat.mul_pos hInPos.2.1 hInPos.2.2
      have hFlatLt : flat < inDims.c * inHw := by
        have hA : ch.val * outDims.h + r.val < outDims.c * outDims.h :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt _)
            (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ch.isLt)
        have hB : (ch.val * outDims.h + r.val) * outDims.w + col.val < outDims.c * outDims.h * outDims.w :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left col.isLt _)
            (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hA)
        rw [← Nat.mul_assoc, hCount]; exact hB
      let v := t ⟨flat / inHw, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
        ⟨(flat % inHw) / inDims.w, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ hInHwPos)⟩
        ⟨(flat % inHw) % inDims.w, Nat.mod_lt _ hInPos.2.2⟩
      if applyNorm then neNorm v else v
    RegionValid dstReg outDims ∧
    TensorNormed outDims outT ∧
    ∃ st', Machine.stepNeView info ws st = .ok st' ∧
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
  unfold validateDagReshape at hVal
  apply requireNone_elim hVal; clear hVal; intro hKnown hVal
  apply except_bind_6_elim hVal; clear hVal; intro dTup _ th ctrl _ _ hDims hDimsEq hTh hCtrl hNotT hSrc2 hVal
  rcases dTup with ⟨batchN, c, h, w⟩; dsimp only at hDimsEq hTh hCtrl hVal
  apply except_bind_elim hVal; clear hVal; intro src hDecSrc hVal
  apply guardOk_5_elim hVal; clear hVal; intro _ hCanonEq hSrcTB _ hLayB hVal
  apply except_bind_elim hVal; clear hVal; intro dst hDecDst hVal
  apply guardOk_elim hVal; clear hVal; intro hOrd hVal
  apply guardOk_elim hVal; clear hVal; intro hOutMatch hTail
  apply neView_tail_elim hTail; clear hTail
  intro srcStage? dstStage? hSrcDstDisj hDecSrcSt hDecDstSt hL2Ok hDstRegEq hStagesEq
  have hDimsEq' := guardOk_ok_dag hDimsEq; clear hDimsEq
  have hNotT' : ctrl.transposeCW = false := by simpa only [Bool.not_eq_true'] using guardOk_ok_dag hNotT
  clear hNotT
  simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq'
  rcases hDimsEq' with ⟨⟨⟨hBEq, hCEq⟩, hHEq⟩, hWEq⟩; subst batchN c h w hDstRegEq hStagesEq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hLayB
  rcases decodeNeViewDstPort_toMemRegion3D_props hOutPos hDecDst hOrd with ⟨hDstStr, hDstTgt, hNotIn, hDstExt, hDstCoord, hDstInRow⟩
  have hDstV : RegionValid (dst.toMemRegion3D outDims.c outDims.h outDims.w) outDims := ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, hDstStr⟩
  have hOutNorm : TensorNormed outDims outT := fun ch r col => by
    dsimp only [outT]; cases hAN : applyNorm with
    | true => simp only [↓reduceIte]; exact neNorm_neNorm _
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hNormReq hAN _ _ _
  obtain ⟨hSrcBase, srcBuf, hReadSrc, hSrcElem0⟩ := canonSrc_read hSrcM hCanonEq hSrcTB
  clear hCanonEq hSrcTB
  have hSrcElem : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      (srcBuf.getD (src.offset 0 ch.val r.val col.val / 2) none).map neNorm = some (outT ch r col) := fun ch r col => by
    have hOff := reshape_offset_match hInPos hCount hSrcBase hLayB ch r col; dsimp only at hOff
    let flat := (ch.val * outDims.h + r.val) * outDims.w + col.val; let inHw := inDims.h * inDims.w
    have hInHwPos : 0 < inHw := Nat.mul_pos hInPos.2.1 hInPos.2.2
    have hFlatLt : flat < inDims.c * inHw := flat_lt_inDims hCount ch r col
    have hEl := hSrcElem0 ⟨flat / inHw, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      ⟨(flat % inHw) / inDims.w, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ hInHwPos)⟩
      ⟨(flat % inHw) % inDims.w, Nat.mod_lt _ hInPos.2.2⟩
    rw [hOff]; dsimp only [canonChwPort, MemPort.offset]; rw [← hSrcBase, hEl]
    dsimp only [outT, flat, inHw, Option.map]
    cases hAN : applyNorm with
    | true => rfl
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]; exact hNormReq hAN _ _ _
  have hAllRead : ∀ ni < 1, ∀ ch < outDims.c, ∀ y < outDims.h, ∀ x < outDims.w,
      (srcBuf.getD (src.offset ni ch y x / 2) none).isSome = true := fun ni hni ch hch y hy x hx => by
    cases Nat.lt_one_iff.mp hni; exact isSome_of_map_eq_some (hSrcElem ⟨ch, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩)
  obtain ⟨st', hWb3, hOuts', hDstM, hOutPres, hFrame⟩ :=
    writeBuf_step hOuts hDstV (hDstTgt ▸ hNotIn) hOutMatch outT (fun ch y x => (srcBuf.getD (src.offset 0 ch y x / 2) none).map neNorm) hSrcElem
  have hWb : st.writeNeViewBuf dst 1 outDims.c outDims.h outDims.w
      (fun ni oc y ox => (srcBuf.getD (src.offset ni oc y ox / 2) none).map neNorm) = .ok st' := by
    rw [writeNeViewBuf_batch1_ignore_ni _ hDstCoord, writeNeViewBuf_eq_writeBuf hDstTgt hDstExt hDstCoord hDstInRow]; exact hWb3
  refine ⟨hDstV, hOutNorm, { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) },
    stepNeView_eq_ok hKnown hDims hTh hCtrl hSrc2 hDecSrc (by rw [hNotT']; exact hDecDst)
      (by simp only [hNotT', Bool.false_eq_true, ↓reduceIte]; exact hSrcDstDisj) hDecSrcSt hDecDstSt
      (by simp only [hNotT', Bool.false_eq_true, ↓reduceIte]; exact hL2Ok) hReadSrc hAllRead
      (by simp only [hNotT', Bool.false_eq_true, ↓reduceIte]; exact hWb),
    hOuts', regionMatches_poisonL2 hDstV hDstM (neView_l2_stage_disjoint hDstTgt hDstExt hDecDstSt hL2Ok), hOutPres,
    fun liveReg liveD liveT hLiveV hLiveM hDisj hStDisj =>
      regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj⟩

-- ============================================================================
-- 3. `validateDagTranspose_sound`
-- ============================================================================

private theorem elem_cons_false {a b : Nat} {xs : List Nat}
    (h : List.elem a (b :: xs) = false) : a ≠ b ∧ List.elem a xs = false := by
  unfold List.elem at h
  cases hab : (a == b) with
  | true => simp only [hab] at h; cases h
  | false => simp only [hab] at h; exact ⟨beq_eq_false_iff_ne.mp hab, h⟩

private theorem nat_lt4_ne0 {n : Nat} (hlt : n < 4) (hne : 0 ≠ n) : n = 1 ∨ n = 2 ∨ n = 3 := by
  match n with
  | 0 => exact absurd rfl hne
  | 1 => exact Or.inl rfl
  | 2 => exact Or.inr (Or.inl rfl)
  | 3 => exact Or.inr (Or.inr rfl)
  | _ + 4 => exact absurd hlt (Nat.not_lt_of_ge (Nat.le_add_left 4 _))

theorem validPerm4_cases {perm : Array Nat}
    (hSz : perm.size = 4) (h0 : perm[0]! = 0) (hV : isValidPerm perm = true) :
    perm = #[0, 1, 2, 3] ∨ perm = #[0, 1, 3, 2] ∨ perm = #[0, 2, 1, 3] ∨
    perm = #[0, 2, 3, 1] ∨ perm = #[0, 3, 1, 2] ∨ perm = #[0, 3, 2, 1] := by
  obtain ⟨b, c, d, hEq⟩ : ∃ b c d, perm = #[0, b, c, d] := by
    rcases perm with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩⟩ <;> try cases hSz
    exact ⟨b, c, d, congrArg (fun x => #[x, b, c, d]) h0⟩
  subst hEq; unfold isValidPerm at hV
  simp only [Bool.and_eq_true, Array.all_eq_true, decide_eq_true_eq, listNodupB, Bool.not_eq_true'] at hV
  have hsz4 : (#[0, b, c, d] : Array Nat).size = 4 := rfl
  have hb : b < 4 := hV.1 1 (hsz4 ▸ Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl))
  have hc : c < 4 := hV.1 2 (hsz4 ▸ Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl))
  have hd : d < 4 := hV.1 3 (hsz4 ▸ Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl))
  rcases elem_cons_false hV.2.1 with ⟨hb0, h1⟩
  rcases elem_cons_false h1 with ⟨hc0, h2⟩
  rcases elem_cons_false h2 with ⟨hd0, _⟩
  rcases elem_cons_false hV.2.2.1 with ⟨hbc, h3⟩
  rcases elem_cons_false h3 with ⟨hbd, _⟩
  rcases elem_cons_false hV.2.2.2.1 with ⟨hcd, _⟩
  clear hV hSz h0 hsz4
  rcases nat_lt4_ne0 hb hb0 with rfl | rfl | rfl <;>
    rcases nat_lt4_ne0 hc hc0 with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hbc
    | (rcases nat_lt4_ne0 hd hd0 with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hbd | exact absurd rfl hcd
        | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

private abbrev TransposeOutT (inDims outDims : TensorDims) (perm : Array Nat)
    (t : Tensor UInt16 inDims) : Tensor UInt16 outDims := fun ch r col =>
  let inC := transposeReadCoord perm ch.val r.val col.val 1
  let inH := transposeReadCoord perm ch.val r.val col.val 2
  let inW := transposeReadCoord perm ch.val r.val col.val 3
  if hc : inC < inDims.c ∧ inH < inDims.h ∧ inW < inDims.w then
    t ⟨inC, hc.1⟩ ⟨inH, hc.2.1⟩ ⟨inW, hc.2.2⟩
  else 0x0000

private abbrev tmodePos (perm : Array Nat) (ax : Nat) : Nat :=
  if perm[1]! == ax then 1 else if perm[2]! == ax then 2 else if perm[3]! == ax then 3 else 0

private abbrev TModeChecks (inDims outDims : TensorDims) (perm : Array Nat)
    (batchN c h w oc outRowSt : Nat) (src : NeViewSrcPort) (dst : NeViewDstPort) : Prop :=
  let aC := perm[3]!; let aOther := 3 - aC
  let (aN, aH) := if dimAt inDims aOther > 1 && tmodePos perm aOther < tmodePos perm 3 then (aOther, 0) else (0, aOther)
  (batchN == dimAt inDims aN && c == dimAt inDims aC && h == dimAt inDims aH && w == inDims.w) = true ∧
  ((batchN == 1 || src.nStride == dims4DStride inDims aN) &&
   (c == 1 || src.cStride == dims4DStride inDims aC) &&
   (h == 1 || src.hStride == dims4DStride inDims aH)) = true ∧
  ((batchN == 1 || dst.nStride == dims4DStrideWithRow outDims outRowSt (tmodePos perm aN)) &&
   (oc == 1 || dst.cStride == dims4DStrideWithRow outDims outRowSt (tmodePos perm 3)) &&
   (h == 1 || dst.hStride == dims4DStrideWithRow outDims outRowSt (tmodePos perm aH))) = true

private theorem transposeOut_eq {inDims outDims : TensorDims} {perm : Array Nat}
    {t : Tensor UInt16 inDims} {ch : Fin outDims.c} {r : Fin outDims.h} {col : Fin outDims.w} {ic iy ix : Nat}
    (hic : ic < inDims.c) (hiy : iy < inDims.h) (hix : ix < inDims.w)
    (h1 : transposeReadCoord perm ch.val r.val col.val 1 = ic)
    (h2 : transposeReadCoord perm ch.val r.val col.val 2 = iy)
    (h3 : transposeReadCoord perm ch.val r.val col.val 3 = ix) :
    TransposeOutT inDims outDims perm t ch r col = t ⟨ic, hic⟩ ⟨iy, hiy⟩ ⟨ix, hix⟩ := by
  dsimp only [TransposeOutT]; subst h1 h2 h3; simp only [hic, hiy, hix, and_self, ↓reduceDIte]

private theorem norm_some_eq {inDims : TensorDims} {t : Tensor UInt16 inDims}
    (hNorm : TensorNormed inDims t) {buf : Surface UInt16} {idx : Nat}
    {ic : Fin inDims.c} {iy : Fin inDims.h} {ix : Fin inDims.w} {v : UInt16}
    (hRead : buf.getD idx none = some (t ic iy ix)) (hv : v = t ic iy ix) :
    (buf.getD idx none).map neNorm = some v := by
  rw [hRead, hv]; exact congrArg some (hNorm ic iy ix)

private theorem dst_1ch_stridedChw {dst : NeViewDstPort} {outDims : TensorDims} {outRowSt : Nat} (hDma : dst.isL2 = false)
    (hCSt : outDims.c = 1 ∨ dst.cStride = outDims.h * outRowSt) (hHSt : outDims.h = 1 ∨ dst.hStride = outRowSt) :
    dst.extent 1 outDims.c outDims.h outDims.w = (stridedChwPort dst.base outDims outRowSt).extent outDims.c outDims.h outDims.w ∧
    (∀ ni < 1, ∀ oc < outDims.c, ∀ y < outDims.h,
      ∃ ch < outDims.c, ∃ r < outDims.h,
        ni * dst.nStride + oc * dst.cStride + y * dst.hStride = ch * (outDims.h * outRowSt) + r * outRowSt) ∧
    ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      dst.offset 0 ch.val r.val col.val = (stridedChwPort dst.base outDims outRowSt).offset ch.val r.val col.val := by
  refine ⟨?_, fun ni hni oc hoc y hy => ?_, fun ch r col => ?_⟩
  · unfold NeViewDstPort.extent stridedChwPort MemPort.extent
    simp only [hDma, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    rw [pred_mul_eq_of_eq_one_or_eq hCSt, pred_mul_eq_of_eq_one_or_eq hHSt]
  · cases Nat.lt_one_iff.mp hni
    refine ⟨oc, hoc, y, hy, ?_⟩
    simp only [Nat.zero_mul, Nat.zero_add]
    rw [mul_eq_of_eq_one_or_eq hoc hCSt, mul_eq_of_eq_one_or_eq hy hHSt]
  · unfold NeViewDstPort.offset stridedChwPort MemPort.offset; simp only [Nat.zero_mul, Nat.add_zero]
    rw [mul_eq_of_eq_one_or_eq ch.isLt hCSt, mul_eq_of_eq_one_or_eq r.isLt hHSt]

private theorem dst_nch_stridedChw {dst : NeViewDstPort} {outDims : TensorDims} {outRowSt : Nat} (hDma : dst.isL2 = false)
    (hNSt : outDims.c = 1 ∨ dst.nStride = outDims.h * outRowSt) (hCSt : outDims.h = 1 ∨ dst.cStride = outRowSt) :
    dst.extent outDims.c outDims.h 1 outDims.w = (stridedChwPort dst.base outDims outRowSt).extent outDims.c outDims.h outDims.w ∧
    (∀ ni < outDims.c, ∀ oc < outDims.h, ∀ y < 1,
      ∃ ch < outDims.c, ∃ r < outDims.h,
        ni * dst.nStride + oc * dst.cStride + y * dst.hStride = ch * (outDims.h * outRowSt) + r * outRowSt) ∧
    ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      dst.offset ch.val r.val 0 col.val = (stridedChwPort dst.base outDims outRowSt).offset ch.val r.val col.val := by
  refine ⟨?_, fun ni hni oc hoc y hy => ?_, fun ch r col => ?_⟩
  · unfold NeViewDstPort.extent stridedChwPort MemPort.extent
    simp only [hDma, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    rw [pred_mul_eq_of_eq_one_or_eq hNSt, pred_mul_eq_of_eq_one_or_eq hCSt]
  · cases Nat.lt_one_iff.mp hy
    refine ⟨ni, hni, oc, hoc, ?_⟩
    simp only [Nat.zero_mul, Nat.add_zero]
    rw [mul_eq_of_eq_one_or_eq hni hNSt, mul_eq_of_eq_one_or_eq hoc hCSt]
  · unfold NeViewDstPort.offset stridedChwPort MemPort.offset; simp only [Nat.zero_mul, Nat.add_zero]
    rw [mul_eq_of_eq_one_or_eq ch.isLt hNSt, mul_eq_of_eq_one_or_eq r.isLt hCSt]

private theorem transpose_plain_branch
    {inDims outDims : TensorDims} {perm : Array Nat} {src : NeViewSrcPort} {dst : NeViewDstPort}
    {srcBuf : Surface UInt16} {t : Tensor UInt16 inDims} {batchN c h w : Nat}
    (hNorm : TensorNormed inDims t) (hDstDma : dst.isL2 = false)
    (hPermCases : perm = #[0, 1, 2, 3] ∨ perm = #[0, 1, 3, 2] ∨ perm = #[0, 2, 1, 3] ∨
      perm = #[0, 2, 3, 1] ∨ perm = #[0, 3, 1, 2] ∨ perm = #[0, 3, 2, 1])
    (hOutC : outDims.c = dimAt inDims perm[1]!) (hOutH : outDims.h = dimAt inDims perm[2]!)
    (hOutW : outDims.w = dimAt inDims perm[3]!)
    (hCanonRead : ∀ (ic : Fin inDims.c) (iy : Fin inDims.h) (ix : Fin inDims.w),
      srcBuf.getD ((src.base + ic.val * surfPlane inDims + iy.val * surfRow inDims + 2 * ix.val) / 2) none = some (t ic iy ix))
    (hWPres : perm[3]! = 3 ∨ (inDims.w = 1 ∧ outDims.w = 1))
    (hDimsP : ((batchN = 1 ∧ c = outDims.c) ∧ h = outDims.h) ∧ w = outDims.w)
    (hSrcSt : (c = 1 ∨ src.cStride = dims4DStride inDims perm[1]!) ∧ (h = 1 ∨ src.hStride = dims4DStride inDims perm[2]!))
    (hDstSt : (c = 1 ∨ dst.cStride = surfPlane outDims) ∧ (h = 1 ∨ dst.hStride = surfRow outDims)) :
    dst.extent batchN c h w = (stridedChwPort dst.base outDims (surfRow outDims)).extent outDims.c outDims.h outDims.w ∧
    (∀ ni < batchN, ∀ oc < c, ∀ y < h,
      ∃ ch < outDims.c, ∃ r < outDims.h,
        ni * dst.nStride + oc * dst.cStride + y * dst.hStride = ch * (outDims.h * surfRow outDims) + r * surfRow outDims) ∧
    (∀ ni < batchN, ∀ ch' < c, ∀ y < h, ∀ x < w, (srcBuf.getD (src.offset ni ch' y x / 2) none).isSome = true) ∧
    (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ ni oc y ox, ni < batchN ∧ oc < c ∧ y < h ∧ ox < w ∧
        dst.offset ni oc y ox = (stridedChwPort dst.base outDims (surfRow outDims)).offset ch.val r.val col.val ∧
        (srcBuf.getD (src.offset ni oc y ox / 2) none).map neNorm = some (TransposeOutT inDims outDims perm t ch r col)) := by
  rcases hDimsP with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  rcases dst_1ch_stridedChw (outRowSt := surfRow outDims) hDstDma hDstSt.1 hDstSt.2 with ⟨hExtEq, hCMap, hDstOff⟩
  have hMap : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ (ic : Fin inDims.c) (iy : Fin inDims.h) (ix : Fin inDims.w),
        src.offset 0 ch.val r.val col.val = src.base + ic.val * surfPlane inDims + iy.val * surfRow inDims + 2 * ix.val ∧
        TransposeOutT inDims outDims perm t ch r col = t ic iy ix := fun ch r col => by
    unfold NeViewSrcPort.offset; simp only [Nat.zero_mul, Nat.add_zero]
    rw [mul_eq_of_eq_one_or_eq ch.isLt hSrcSt.1, mul_eq_of_eq_one_or_eq r.isLt hSrcSt.2]
    clear hSrcSt hDstSt hExtEq hCMap hDstOff hCanonRead hNorm hDstDma
    have hZ : ∀ {k n : Nat}, k < n → n = 1 → k = 0 := fun hk hn => Nat.lt_one_iff.mp (hn ▸ hk)
    have hL : ∀ {k a b : Nat}, k < a → a = b → k < b := fun hk h => h ▸ hk
    rcases hPermCases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨ch.val, hL ch.isLt hOutC⟩, ⟨r.val, hL r.isLt hOutH⟩, ⟨col.val, hL col.isLt hOutW⟩, rfl, transposeOut_eq _ _ _ rfl rfl rfl⟩
    · rcases hWPres.resolve_left (fun h => by cases h) with ⟨hInW1, hOutW1⟩
      exact ⟨⟨ch.val, hL ch.isLt hOutC⟩, ⟨col.val, hL col.isLt hOutW⟩, ⟨r.val, hL r.isLt hOutH⟩,
        by change src.base + ch.val * surfPlane inDims + r.val * 2 + 2 * col.val = _
           rw [hZ col.isLt hOutW1, hZ r.isLt (hOutH.trans hInW1)]; simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero],
        transposeOut_eq _ _ _ rfl rfl rfl⟩
    · exact ⟨⟨r.val, hL r.isLt hOutH⟩, ⟨ch.val, hL ch.isLt hOutC⟩, ⟨col.val, hL col.isLt hOutW⟩,
        by change src.base + ch.val * surfRow inDims + r.val * surfPlane inDims + 2 * col.val = _; rw [Nat.add_right_comm src.base],
        transposeOut_eq _ _ _ rfl rfl rfl⟩
    · rcases hWPres.resolve_left (fun h => by cases h) with ⟨hInW1, hOutW1⟩
      exact ⟨⟨col.val, hL col.isLt hOutW⟩, ⟨ch.val, hL ch.isLt hOutC⟩, ⟨r.val, hL r.isLt hOutH⟩,
        by change src.base + ch.val * surfRow inDims + r.val * 2 + 2 * col.val = _
           rw [hZ col.isLt hOutW1, hZ r.isLt (hOutH.trans hInW1)]; simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero],
        transposeOut_eq _ _ _ rfl rfl rfl⟩
    · rcases hWPres.resolve_left (fun h => by cases h) with ⟨hInW1, hOutW1⟩
      exact ⟨⟨r.val, hL r.isLt hOutH⟩, ⟨col.val, hL col.isLt hOutW⟩, ⟨ch.val, hL ch.isLt hOutC⟩,
        by change src.base + ch.val * 2 + r.val * surfPlane inDims + 2 * col.val = _
           rw [hZ col.isLt hOutW1, hZ ch.isLt (hOutC.trans hInW1)]; simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero],
        transposeOut_eq _ _ _ rfl rfl rfl⟩
    · rcases hWPres.resolve_left (fun h => by cases h) with ⟨hInW1, hOutW1⟩
      exact ⟨⟨col.val, hL col.isLt hOutW⟩, ⟨r.val, hL r.isLt hOutH⟩, ⟨ch.val, hL ch.isLt hOutC⟩,
        by change src.base + ch.val * 2 + r.val * surfRow inDims + 2 * col.val = _
           rw [hZ col.isLt hOutW1, hZ ch.isLt (hOutC.trans hInW1)]; simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero],
        transposeOut_eq _ _ _ rfl rfl rfl⟩
  refine ⟨hExtEq, hCMap, fun ni hni ch' hch' y hy x hx => ?_, fun ch r col => ?_⟩
  · cases Nat.lt_one_iff.mp hni
    obtain ⟨ic, iy, ix, hOff, _⟩ := hMap ⟨ch', hch'⟩ ⟨y, hy⟩ ⟨x, hx⟩; rw [hOff, hCanonRead ic iy ix]; rfl
  · obtain ⟨ic, iy, ix, hOff, hOutEq⟩ := hMap ch r col
    exact ⟨0, ch.val, r.val, col.val, Nat.zero_lt_one, ch.isLt, r.isLt, col.isLt,
      hDstOff ch r col, norm_some_eq hNorm (hOff ▸ hCanonRead ic iy ix) hOutEq⟩

private theorem src_off_nch {src : NeViewSrcPort} {d1 d2 s1 s2 a b x : Nat}
    (ha : a < d1) (hb : b < d2) (h1 : d1 = 1 ∨ src.nStride = s1) (h2 : d2 = 1 ∨ src.cStride = s2) :
    src.offset a b 0 x = src.base + a * s1 + b * s2 + 2 * x := by
  unfold NeViewSrcPort.offset; simp only [Nat.zero_mul, Nat.add_zero]
  rw [mul_eq_of_eq_one_or_eq ha h1, mul_eq_of_eq_one_or_eq hb h2]

private theorem src_off_1ch {src : NeViewSrcPort} {d1 d2 s1 s2 a b x : Nat}
    (ha : a < d1) (hb : b < d2) (h1 : d1 = 1 ∨ src.cStride = s1) (h2 : d2 = 1 ∨ src.hStride = s2) :
    src.offset 0 a b x = src.base + a * s1 + b * s2 + 2 * x := by
  unfold NeViewSrcPort.offset; simp only [Nat.zero_mul, Nat.add_zero]
  rw [mul_eq_of_eq_one_or_eq ha h1, mul_eq_of_eq_one_or_eq hb h2]

private theorem tmode_nch_branch {inDims outDims : TensorDims} {perm : Array Nat}
    {src : NeViewSrcPort} {dst : NeViewDstPort} {srcBuf : Surface UInt16} {t : Tensor UInt16 inDims}
    {batchN c h w outRowSt : Nat} (sN sC : Nat)
    (hPosC : 0 < outDims.c) (hNorm : TensorNormed inDims t) (hDstDma : dst.isL2 = false) (hOutH : outDims.h = inDims.w)
    (hT : TModeChecks inDims outDims perm batchN c h w w outRowSt src dst)
    (hD : dimAt inDims (3 - perm[3]!) = outDims.c) (hDC : dimAt inDims perm[3]! = outDims.w)
    (hSN : dims4DStride inDims (3 - perm[3]!) = sN) (hSC : dims4DStride inDims perm[3]! = sC)
    (hP1 : tmodePos perm (3 - perm[3]!) = 1) (hP2 : tmodePos perm 3 = 2)
    (hCanonRead : ∀ (ic : Fin inDims.c) (iy : Fin inDims.h) (ix : Fin inDims.w),
      srcBuf.getD ((src.base + ic.val * surfPlane inDims + iy.val * surfRow inDims + 2 * ix.val) / 2) none = some (t ic iy ix))
    (hMap : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ (ic : Fin inDims.c) (iy : Fin inDims.h) (ix : Fin inDims.w),
        src.base + ch.val * sN + col.val * sC + 2 * r.val =
          src.base + ic.val * surfPlane inDims + iy.val * surfRow inDims + 2 * ix.val ∧
        TransposeOutT inDims outDims perm t ch r col = t ic iy ix) :
    c = outDims.w ∧
    dst.extent batchN w h c = (stridedChwPort dst.base outDims outRowSt).extent outDims.c outDims.h outDims.w ∧
    (∀ ni < batchN, ∀ oc < w, ∀ y < h,
      ∃ ch < outDims.c, ∃ r < outDims.h,
        ni * dst.nStride + oc * dst.cStride + y * dst.hStride = ch * (outDims.h * outRowSt) + r * outRowSt) ∧
    (∀ ni < batchN, ∀ ch' < c, ∀ y < h, ∀ x < w, (srcBuf.getD (src.offset ni ch' y x / 2) none).isSome = true) ∧
    (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ ni oc y ox, ni < batchN ∧ oc < w ∧ y < h ∧ ox < c ∧
        dst.offset ni oc y ox = (stridedChwPort dst.base outDims outRowSt).offset ch.val r.val col.val ∧
        (srcBuf.getD (src.offset ni ox y oc / 2) none).map neNorm = some (TransposeOutT inDims outDims perm t ch r col)) := by
  have hUnp : batchN = outDims.c ∧ c = outDims.w ∧ h = 1 ∧ w = inDims.w ∧
      (outDims.c = 1 ∨ src.nStride = sN) ∧ (outDims.w = 1 ∨ src.cStride = sC) ∧
      (outDims.c = 1 ∨ dst.nStride = outDims.h * outRowSt) ∧ (inDims.w = 1 ∨ dst.cStride = outRowSt) := by
    dsimp only [TModeChecks] at hT
    have hc : (decide (dimAt inDims (3 - perm[3]!) > 1) && decide (tmodePos perm (3 - perm[3]!) < tmodePos perm 3)) = decide (outDims.c > 1) := by
      rw [hD, hP1, hP2]; simp only [show decide (1 < 2) = true from rfl, Bool.and_true]
    rw [hc] at hT
    by_cases hgt : outDims.c > 1
    · simp only [hgt, decide_true, ↓reduceIte] at hT; rw [hD, hDC, hSN, hSC, hP1, hP2] at hT
      simp only [dimAt, dims4DStride, dims4DStrideWithRow, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hT
      rcases hT with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, ⟨⟨h1, h2⟩, _⟩, ⟨⟨h3, h4⟩, _⟩⟩; exact ⟨rfl, rfl, rfl, rfl, h1, h2, h3, h4⟩
    · have hd1 : outDims.c = 1 := Nat.le_antisymm (Nat.not_lt.mp hgt) hPosC
      simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte] at hT; rw [hD, hDC, hSC, hP2] at hT
      simp only [dimAt, dims4DStride, dims4DStrideWithRow, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hT
      rcases hT with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, ⟨⟨_, h2⟩, _⟩, ⟨⟨_, h4⟩, _⟩⟩; exact ⟨hd1.symm, rfl, hd1, rfl, Or.inl hd1, h2, Or.inl hd1, h4⟩
  clear hT; rcases hUnp with ⟨rfl, rfl, rfl, rfl, hSN', hSC', hDN', hDC'⟩
  rcases dst_nch_stridedChw (outRowSt := outRowSt) hDstDma hDN' (hOutH.symm ▸ hDC') with ⟨hExtEq, hCMap, hDstOff⟩
  have hElem : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      (srcBuf.getD (src.offset ch.val col.val 0 r.val / 2) none).map neNorm =
        some (TransposeOutT inDims outDims perm t ch r col) := fun ch r col => by
    obtain ⟨ic, iy, ix, hOff, hOutEq⟩ := hMap ch r col
    exact norm_some_eq hNorm ((src_off_nch ch.isLt col.isLt hSN' hSC').trans hOff ▸ hCanonRead ic iy ix) hOutEq
  exact ⟨rfl, by rw [← hOutH]; exact hExtEq,
    fun ni hni oc hoc y hy => hCMap ni hni oc (hOutH.symm ▸ hoc) y hy,
    fun ni hni ch' hch' y hy x hx => by
      cases Nat.lt_one_iff.mp hy; exact isSome_of_map_eq_some (hElem ⟨ni, hni⟩ ⟨x, hOutH.symm ▸ hx⟩ ⟨ch', hch'⟩),
    fun ch r col => ⟨ch.val, r.val, 0, col.val, ch.isLt, hOutH ▸ r.isLt, Nat.zero_lt_one, col.isLt, hDstOff ch r col, hElem ch r col⟩⟩

private theorem tmode_1ch_branch {inDims outDims : TensorDims} {perm : Array Nat}
    {src : NeViewSrcPort} {dst : NeViewDstPort} {srcBuf : Surface UInt16} {t : Tensor UInt16 inDims}
    {batchN c h w outRowSt : Nat} (sC sH : Nat)
    (hNorm : TensorNormed inDims t) (hDstDma : dst.isL2 = false) (hOutC : outDims.c = inDims.w)
    (hT : TModeChecks inDims outDims perm batchN c h w w outRowSt src dst)
    (hDC : dimAt inDims perm[3]! = outDims.w) (hDH : dimAt inDims (3 - perm[3]!) = outDims.h)
    (hSC : dims4DStride inDims perm[3]! = sC) (hSH : dims4DStride inDims (3 - perm[3]!) = sH)
    (hP1 : tmodePos perm (3 - perm[3]!) = 2) (hP2 : tmodePos perm 3 = 1)
    (hCanonRead : ∀ (ic : Fin inDims.c) (iy : Fin inDims.h) (ix : Fin inDims.w),
      srcBuf.getD ((src.base + ic.val * surfPlane inDims + iy.val * surfRow inDims + 2 * ix.val) / 2) none = some (t ic iy ix))
    (hMap : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ (ic : Fin inDims.c) (iy : Fin inDims.h) (ix : Fin inDims.w),
        src.base + col.val * sC + r.val * sH + 2 * ch.val =
          src.base + ic.val * surfPlane inDims + iy.val * surfRow inDims + 2 * ix.val ∧
        TransposeOutT inDims outDims perm t ch r col = t ic iy ix) :
    c = outDims.w ∧
    dst.extent batchN w h c = (stridedChwPort dst.base outDims outRowSt).extent outDims.c outDims.h outDims.w ∧
    (∀ ni < batchN, ∀ oc < w, ∀ y < h,
      ∃ ch < outDims.c, ∃ r < outDims.h,
        ni * dst.nStride + oc * dst.cStride + y * dst.hStride = ch * (outDims.h * outRowSt) + r * outRowSt) ∧
    (∀ ni < batchN, ∀ ch' < c, ∀ y < h, ∀ x < w, (srcBuf.getD (src.offset ni ch' y x / 2) none).isSome = true) ∧
    (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ ni oc y ox, ni < batchN ∧ oc < w ∧ y < h ∧ ox < c ∧
        dst.offset ni oc y ox = (stridedChwPort dst.base outDims outRowSt).offset ch.val r.val col.val ∧
        (srcBuf.getD (src.offset ni ox y oc / 2) none).map neNorm = some (TransposeOutT inDims outDims perm t ch r col)) := by
  dsimp only [TModeChecks] at hT
  have hc : (decide (dimAt inDims (3 - perm[3]!) > 1) && decide (tmodePos perm (3 - perm[3]!) < tmodePos perm 3)) = false := by
    rw [hP1, hP2]; exact Bool.and_false _
  rw [hc] at hT; simp only [Bool.false_eq_true, ↓reduceIte] at hT; rw [hDC, hDH, hSC, hSH, hP1, hP2] at hT
  simp only [dimAt, dims4DStride, dims4DStrideWithRow, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hT
  rcases hT with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, ⟨⟨_, hSC'⟩, hSH'⟩, ⟨⟨_, hDC'⟩, hDH'⟩⟩
  rcases dst_1ch_stridedChw (outRowSt := outRowSt) hDstDma (hOutC.symm ▸ hDC') hDH' with ⟨hExtEq, hCMap, hDstOff⟩
  have hElem : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      (srcBuf.getD (src.offset 0 col.val r.val ch.val / 2) none).map neNorm =
        some (TransposeOutT inDims outDims perm t ch r col) := fun ch r col => by
    obtain ⟨ic, iy, ix, hOff, hOutEq⟩ := hMap ch r col
    exact norm_some_eq hNorm ((src_off_1ch col.isLt r.isLt hSC' hSH').trans hOff ▸ hCanonRead ic iy ix) hOutEq
  exact ⟨rfl, by rw [← hOutC]; exact hExtEq,
    fun ni hni oc hoc y hy => hCMap ni hni oc (hOutC.symm ▸ hoc) y hy,
    fun ni hni ch' hch' y hy x hx => by
      cases Nat.lt_one_iff.mp hni; exact isSome_of_map_eq_some (hElem ⟨x, hOutC.symm ▸ hx⟩ ⟨y, hy⟩ ⟨ch', hch'⟩),
    fun ch r col => ⟨0, ch.val, r.val, col.val, Nat.zero_lt_one, hOutC ▸ ch.isLt, r.isLt, col.isLt, hDstOff ch r col, hElem ch r col⟩⟩

private theorem transpose_tmode_branch
    {inDims outDims : TensorDims} {perm : Array Nat} {src : NeViewSrcPort} {dst : NeViewDstPort}
    {srcBuf : Surface UInt16} {t : Tensor UInt16 inDims} {batchN c h w outRowSt : Nat}
    (hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hNorm : TensorNormed inDims t) (hDstDma : dst.isL2 = false)
    (hPermCases : perm = #[0, 1, 2, 3] ∨ perm = #[0, 1, 3, 2] ∨ perm = #[0, 2, 1, 3] ∨
      perm = #[0, 2, 3, 1] ∨ perm = #[0, 3, 1, 2] ∨ perm = #[0, 3, 2, 1])
    (hOutC : outDims.c = dimAt inDims perm[1]!) (hOutH : outDims.h = dimAt inDims perm[2]!)
    (hOutW : outDims.w = dimAt inDims perm[3]!)
    (hCanonRead : ∀ (ic : Fin inDims.c) (iy : Fin inDims.h) (ix : Fin inDims.w),
      srcBuf.getD ((src.base + ic.val * surfPlane inDims + iy.val * surfRow inDims + 2 * ix.val) / 2) none = some (t ic iy ix))
    (hTGuard : perm[3]! ≠ 3)
    (hTChecks : TModeChecks inDims outDims perm batchN c h w w outRowSt src dst) :
    c = outDims.w ∧
    dst.extent batchN w h c = (stridedChwPort dst.base outDims outRowSt).extent outDims.c outDims.h outDims.w ∧
    (∀ ni < batchN, ∀ oc < w, ∀ y < h,
      ∃ ch < outDims.c, ∃ r < outDims.h,
        ni * dst.nStride + oc * dst.cStride + y * dst.hStride = ch * (outDims.h * outRowSt) + r * outRowSt) ∧
    (∀ ni < batchN, ∀ ch' < c, ∀ y < h, ∀ x < w, (srcBuf.getD (src.offset ni ch' y x / 2) none).isSome = true) ∧
    (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ ni oc y ox, ni < batchN ∧ oc < w ∧ y < h ∧ ox < c ∧
        dst.offset ni oc y ox = (stridedChwPort dst.base outDims outRowSt).offset ch.val r.val col.val ∧
        (srcBuf.getD (src.offset ni ox y oc / 2) none).map neNorm = some (TransposeOutT inDims outDims perm t ch r col)) := by
  have hL : ∀ {k a b : Nat}, k < a → a = b → k < b := fun hk h => h ▸ hk
  rcases hPermCases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hTGuard
  · exact tmode_nch_branch (surfPlane inDims) (surfRow inDims) (hOutC.symm ▸ hInPos.1) hNorm hDstDma hOutH
      hTChecks hOutC.symm hOutW.symm rfl rfl rfl rfl hCanonRead fun ch r col =>
      ⟨⟨ch.val, hL ch.isLt hOutC⟩, ⟨col.val, hL col.isLt hOutW⟩, ⟨r.val, hL r.isLt hOutH⟩, rfl, transposeOut_eq _ _ _ rfl rfl rfl⟩
  · exact absurd rfl hTGuard
  · exact tmode_nch_branch (surfRow inDims) (surfPlane inDims) (hOutC.symm ▸ hInPos.2.1) hNorm hDstDma hOutH
      hTChecks hOutC.symm hOutW.symm rfl rfl rfl rfl hCanonRead fun ch r col =>
      ⟨⟨col.val, hL col.isLt hOutW⟩, ⟨ch.val, hL ch.isLt hOutC⟩, ⟨r.val, hL r.isLt hOutH⟩,
        by rw [Nat.add_right_comm src.base], transposeOut_eq _ _ _ rfl rfl rfl⟩
  · exact tmode_1ch_branch (surfRow inDims) (surfPlane inDims) hNorm hDstDma hOutC
      hTChecks hOutW.symm hOutH.symm rfl rfl rfl rfl hCanonRead fun ch r col =>
      ⟨⟨r.val, hL r.isLt hOutH⟩, ⟨col.val, hL col.isLt hOutW⟩, ⟨ch.val, hL ch.isLt hOutC⟩,
        by rw [Nat.add_right_comm src.base], transposeOut_eq _ _ _ rfl rfl rfl⟩
  · exact tmode_1ch_branch (surfPlane inDims) (surfRow inDims) hNorm hDstDma hOutC
      hTChecks hOutW.symm hOutH.symm rfl rfl rfl rfl hCanonRead fun ch r col =>
      ⟨⟨col.val, hL col.isLt hOutW⟩, ⟨r.val, hL r.isLt hOutH⟩, ⟨ch.val, hL ch.isLt hOutC⟩, rfl, transposeOut_eq _ _ _ rfl rfl rfl⟩

theorem validateDagTranspose_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {ws : Array DecodedWrite}
    {inDims outDims : TensorDims} {perm : Array Nat}
    {srcReg dstReg : MemRegion} {stages : List L2Range} {taskId : Nat}
    {st : ProgState} {t : Tensor UInt16 inDims}
    (hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hNorm : TensorNormed inDims t)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg inDims t)
    (hVal : validateDagTranspose info out0 ws inDims outDims perm srcReg taskId = .ok (dstReg, stages)) :
    let outT : Tensor UInt16 outDims := fun ch r col =>
      let inC := transposeReadCoord perm ch.val r.val col.val 1
      let inH := transposeReadCoord perm ch.val r.val col.val 2
      let inW := transposeReadCoord perm ch.val r.val col.val 3
      if hc : inC < inDims.c ∧ inH < inDims.h ∧ inW < inDims.w then
        t ⟨inC, hc.1⟩ ⟨inH, hc.2.1⟩ ⟨inW, hc.2.2⟩
      else 0x0000
    RegionValid dstReg outDims ∧
    TensorNormed outDims outT ∧
    ∃ st', Machine.stepNeView info ws st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dstReg outDims outT ∧
      OutputsPreservedOutside out0 dstReg outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromStridedWrite dstReg outDims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  intro outT
  unfold validateDagTranspose at hVal
  apply requireNone_elim hVal; clear hVal; intro hKnown hVal
  apply guardOk_elim hVal; clear hVal; intro hPermOk hVal
  apply guardOk_elim hVal; clear hVal; intro hOutD hVal
  apply except_bind_6_elim hVal; clear hVal; intro dTup th ctrl _ src dst hDims hTh hCtrl hSrc2 hDecSrc hDecDst hVal
  rcases dTup with ⟨batchN, c, h, w⟩; dsimp only at hTh hCtrl hDecSrc hDecDst hVal
  apply guardOk_4_elim hVal; clear hVal; intro hDmaB hCanonEq hSrcTB hOutMatch hVal
  simp only [Bool.and_eq_true, beq_iff_eq] at hPermOk hOutD
  rcases hPermOk with ⟨⟨hPermSz, hPerm0⟩, hPermV⟩
  rcases hOutD with ⟨⟨hOutC, hOutH⟩, hOutW⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hDmaB
  have hDstDma : dst.isL2 = false := hDmaB.1.1.2
  obtain ⟨_, srcBuf, hReadSrc, hCanonRead⟩ := canonSrc_read hSrcM hCanonEq hSrcTB
  have hOutNorm : TensorNormed outDims outT := fun ch r col => by
    dsimp only [outT]
    by_cases hc : transposeReadCoord perm ch.val r.val col.val 1 < inDims.c ∧
        transposeReadCoord perm ch.val r.val col.val 2 < inDims.h ∧
        transposeReadCoord perm ch.val r.val col.val 3 < inDims.w
    · rw [dite_eq_left_of_eq_true (eq_true hc)]; exact hNorm _ _ _
    · rw [dite_eq_right_of_eq_false (eq_false hc)]; rfl
  have hPermCases := validPerm4_cases hPermSz hPerm0 hPermV
  clear hDmaB hCanonEq hSrcTB hPermSz hPerm0 hPermV hSrcM
  revert hDecDst hVal
  cases hT : ctrl.transposeCW with
  | false =>
    intro hDecDst hVal
    simp only [Bool.not_false, ↓reduceIte] at hVal
    apply guardOk_4_elim hVal; clear hVal; intro hWPres hDimsP hSrcSt hDstSt hTail
    apply except_bind_elim hTail; clear hTail; intro outRowSt hPureRow hTail
    cases hPureRow
    apply neView_tail_elim hTail; clear hTail
    intro ss ds hDisj hSS hDS hL2 hDstEq hStEq; subst hDstEq hStEq
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hWPres hDimsP hSrcSt hDstSt
    rcases transpose_plain_branch hNorm hDstDma hPermCases hOutC hOutH hOutW hCanonRead hWPres hDimsP hSrcSt hDstSt with ⟨hExt, hCMap, hAll, hMatch⟩
    exact neView_dma_step_strided_sound hOuts hOutPos hOutNorm hKnown hDims hTh hCtrl hSrc2 hDecSrc (by rw [hT]; exact hDecDst) hDstDma hOutMatch
      (by simp only [hT, Bool.false_eq_true, ↓reduceIte]; exact hDisj) hSS hDS
      (by simp only [hT, Bool.false_eq_true, ↓reduceIte]; exact hL2) hReadSrc
      (by simp only [hT, Bool.false_eq_true, ↓reduceIte]; exact hDimsP.2) (Nat.le_refl _) (alignUp64_dvd _)
      (by simp only [hT, Bool.false_eq_true, ↓reduceIte]; exact hExt)
      (by simp only [hT, Bool.false_eq_true, ↓reduceIte]; exact hCMap) hAll (by simp only [hT, Bool.false_eq_true, ↓reduceIte]; exact hMatch)
  | true =>
    intro hDecDst hVal
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hVal
    apply guardOk_5_elim hVal; clear hVal; intro hTGuard hDimsT hSrcSt hRowOk hDstSt hTail
    apply except_bind_elim hTail; clear hTail; intro outRowSt hPureRow hTail
    have hRowEq : outRowSt = _ := (Except.ok.inj hPureRow).symm
    subst hRowEq
    apply neView_tail_elim hTail; clear hTail
    intro ss ds hDisj hSS hDS hL2 hDstEq hStEq; subst hDstEq hStEq
    simp only [Bool.and_eq_true, bne_iff_ne] at hTGuard
    rcases (Bool.and_eq_true _ _).mp hRowOk with ⟨hRowGeB, hRow64B⟩
    have hRowGe := of_decide_eq_true hRowGeB
    have hRow64 := beq_iff_eq.mp hRow64B
    rcases transpose_tmode_branch hInPos hNorm hDstDma hPermCases hOutC hOutH hOutW hCanonRead hTGuard.1 ⟨hDimsT, hSrcSt, hDstSt⟩ with ⟨hCW, hExt, hCMap, hAll, hMatch⟩
    exact neView_dma_step_strided_sound hOuts hOutPos hOutNorm hKnown hDims hTh hCtrl hSrc2 hDecSrc (by rw [hT]; exact hDecDst) hDstDma hOutMatch
      (by simp only [hT, ↓reduceIte]; exact hDisj) hSS hDS (by simp only [hT, ↓reduceIte]; exact hL2) hReadSrc
      (by simp only [hT, ↓reduceIte]; exact hCW) hRowGe hRow64
      (by simp only [hT, ↓reduceIte]; exact hExt)
      (by simp only [hT, ↓reduceIte]; exact hCMap) hAll (by simp only [hT, ↓reduceIte]; exact hMatch)

-- ============================================================================
-- 4. `validateDagMatmulTr_sound`
-- ============================================================================

theorem validateDagMatmulTr_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {ws : Array DecodedWrite}
    {heads rows cols : Nat}
    {srcReg dstReg : MemRegion} {stages : List L2Range} {taskId : Nat}
    {st : ProgState} {t : Tensor UInt16 { c := heads * rows, h := 1, w := cols }}
    (hPos : 0 < heads ∧ 0 < rows ∧ 0 < cols)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg { c := heads * rows, h := 1, w := cols } t)
    (hVal : validateDagMatmulTr info out0 ws heads rows cols srcReg taskId = .ok (dstReg, stages)) :
    let outDims : TensorDims := { c := heads * cols, h := 1, w := rows }
    let outT : Tensor UInt16 outDims := fun outCh _ outW =>
      let bi := outCh.val / cols
      let ci := outCh.val % cols
      let ri := outW.val
      have hbi : bi < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact outCh.isLt)
      have hci : ci < cols := Nat.mod_lt _ hPos.2.2
      have hri : ri < rows := outW.isLt
      have hInCh : bi * rows + ri < heads * rows :=
        calc bi * rows + ri < bi * rows + rows := Nat.add_lt_add_left hri _
          _ = (bi + 1) * rows := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ heads * rows := Nat.mul_le_mul_right rows hbi
      neNorm (t ⟨bi * rows + ri, hInCh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ci, hci⟩)
    RegionValid dstReg outDims ∧
    TensorNormed outDims outT ∧
    ∃ st', Machine.stepNeView info ws st = .ok st' ∧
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
  have hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w := ⟨Nat.mul_pos hPos.1 hPos.2.2, Nat.zero_lt_one, hPos.2.1⟩
  unfold validateDagMatmulTr at hVal
  apply requireNone_elim hVal; clear hVal; intro hKnown hVal
  apply except_bind_6_elim hVal; clear hVal; intro dTup _ th ctrl _ _ hDims hDimsEq hTh hCtrl hTMode hSrc2 hVal
  rcases dTup with ⟨batchN, c, h, w⟩; dsimp only at hDimsEq hTh hCtrl hVal
  apply except_bind_2_elim hVal; clear hVal; intro src dst hDecSrc hDecDst hVal
  apply guardOk_elim hVal; clear hVal; intro hDmaB hVal
  apply guardOk_5_elim hVal; clear hVal; intro hCanonEq hSrcTB hSrcSt hDstSt hOutMatch hTail
  apply neView_tail_elim hTail; clear hTail
  intro srcStage? dstStage? hSrcDstDisj hDecSrcSt hDecDstSt hL2Ok hDstRegEq hStagesEq
  have hDimsEq' := guardOk_ok_dag hDimsEq; have hTMode' := guardOk_ok_dag hTMode
  clear hDimsEq hTMode
  simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq'
  rcases hDimsEq' with ⟨⟨⟨hBEq, hCEq⟩, hHEq⟩, hWEq⟩; subst batchN c h w hDstRegEq hStagesEq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hTMode' hSrcSt hDstSt
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hDmaB
  have hDstDma : dst.isL2 = false := hDmaB.1.1.2
  have hOutCW : (if ctrl.transposeCW = true then cols else rows) = cols ∧
      (if ctrl.transposeCW = true then rows else cols) = rows := by
    clear hKnown hDims hTh hCtrl hSrc2 hDecSrc hDecDst hDmaB hCanonEq hSrcTB hSrcSt hDstSt hOutMatch
      hSrcDstDisj hDecSrcSt hDecDstSt hL2Ok hDstDma hOuts hSrcM hOutPos
    rcases hTMode' with hT | ⟨rfl, rfl⟩
    · simp only [hT, ↓reduceIte, and_self]
    · cases ctrl.transposeCW <;> exact ⟨rfl, rfl⟩
  obtain ⟨_, srcBuf, hReadSrc, hSrcElem0⟩ := canonSrc_read hSrcM hCanonEq hSrcTB
  have hOutPlane : surfPlane outDims = surfRow outDims := Nat.one_mul _
  clear hDmaB hCanonEq hSrcTB
  have hSrcRead : ∀ (ni : Fin heads) (ri : Fin rows) (ci : Fin cols),
      srcBuf.getD (src.offset ni.val ri.val 0 ci.val / 2) none =
        some (t ⟨ni.val * rows + ri.val, mul_add_lt_mul ni.isLt ri.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ci) := fun ni ri ci => by
    have hOff := src_off_nch (x := ci.val) ni.isLt ri.isLt hSrcSt.2 hSrcSt.1
    rw [hOff, show src.base + ni.val * (rows * surfRow { c := heads * rows, h := 1, w := cols }) +
          ri.val * surfRow { c := heads * rows, h := 1, w := cols } + 2 * ci.val =
        src.base + (ni.val * rows + ri.val) * surfRow { c := heads * rows, h := 1, w := cols } +
          0 * surfRow { c := heads * rows, h := 1, w := cols } + 2 * ci.val by
      simp only [Nat.zero_mul, Nat.add_zero, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]]
    exact hSrcElem0 ⟨ni.val * rows + ri.val, _⟩ ⟨0, Nat.zero_lt_one⟩ ci
  have hAllRead : ∀ ni < heads, ∀ ch < rows, ∀ y < 1, ∀ x < cols, (srcBuf.getD (src.offset ni ch y x / 2) none).isSome = true :=
    fun ni hni ch hch y hy x hx => by cases Nat.lt_one_iff.mp hy; rw [hSrcRead ⟨ni, hni⟩ ⟨ch, hch⟩ ⟨x, hx⟩]; rfl
  have hExtEq : dst.extent heads (if ctrl.transposeCW = true then cols else rows) 1 (if ctrl.transposeCW = true then rows else cols) =
      (canonChwPort dst.base outDims).extent outDims.c outDims.h outDims.w := by
    rw [hOutCW.1, hOutCW.2]; unfold NeViewDstPort.extent canonChwPort MemPort.extent
    simp only [hDstDma, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.add_zero, hOutPlane, outDims]
    have hSub : cols - 1 + (heads - 1) * cols = heads * cols - 1 := by
      clear hKnown hDims hTh hCtrl hSrc2 hDecSrc hDecDst hSrcSt hDstSt hOutMatch hSrcDstDisj hDecSrcSt
        hDecDstSt hL2Ok hDstDma hOuts hSrcM hOutPos hTMode' hOutCW hReadSrc hSrcElem0 hOutPlane hSrcRead hAllRead
      cases heads with
      | zero => exact absurd hPos.1 (Nat.lt_irrefl 0)
      | succ a =>
        cases cols with
        | zero => exact absurd hPos.2.2 (Nat.lt_irrefl 0)
        | succ b => simp only [Nat.add_sub_cancel, Nat.succ_mul]; rw [Nat.add_comm b (a * (b + 1)), ← Nat.add_assoc, Nat.add_sub_cancel]
    rw [pred_mul_eq_of_eq_one_or_eq hDstSt.1, pred_mul_eq_of_eq_one_or_eq hDstSt.2,
      Nat.add_assoc (2 * rows), ← Nat.mul_assoc (heads - 1), ← Nat.add_mul, hSub]
  have hMatchProp : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ ni oc y ox, ni < heads ∧ oc < (if ctrl.transposeCW = true then cols else rows) ∧
        y < 1 ∧ ox < (if ctrl.transposeCW = true then rows else cols) ∧
        dst.offset ni oc y ox = (canonChwPort dst.base outDims).offset ch.val r.val col.val ∧
        (let (ic, ix) := if ctrl.transposeCW = true then (ox, oc) else (oc, ox)
         (srcBuf.getD (src.offset ni ic y ix / 2) none).map neNorm = some (outT ch r col)) := fun ch r col => by
    let bi := ch.val / cols; let ci := ch.val % cols
    have hbi : bi < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ch.isLt)
    have hci : ci < cols := Nat.mod_lt _ hPos.2.2
    refine ⟨bi, ci, 0, col.val, hbi, hOutCW.1.symm ▸ hci, Nat.zero_lt_one, hOutCW.2.symm ▸ col.isLt, ?_, ?_⟩
    · unfold NeViewDstPort.offset canonChwPort MemPort.offset
      simp only [Nat.lt_one_iff.mp r.isLt, Nat.zero_mul, Nat.add_zero, hOutPlane]
      rw [mul_eq_of_eq_one_or_eq hbi hDstSt.2, mul_eq_of_eq_one_or_eq hci hDstSt.1,
        ← show bi * cols + ci = ch.val by simp only [bi, ci]; rw [Nat.mul_comm, Nat.div_add_mod],
        Nat.add_mul, Nat.mul_assoc, Nat.add_assoc dst.base]
    · dsimp only [outT]; rcases hTMode' with hT | ⟨hR1, hC1⟩
      · simp only [hT, ↓reduceIte]; rw [hSrcRead ⟨bi, hbi⟩ col ⟨ci, hci⟩]; rfl
      · have hci0 : ci = 0 := Nat.lt_one_iff.mp (hC1 ▸ hci)
        have hcol0 : col.val = 0 := Nat.lt_one_iff.mp (hR1 ▸ col.isLt)
        have hSwapEq : (if ctrl.transposeCW = true then (col.val, ci) else (ci, col.val)) = (col.val, ci) := by
          clear hKnown hDims hTh hCtrl hSrc2 hDecSrc hDecDst hSrcSt hDstSt hOutMatch hSrcDstDisj hDecSrcSt
            hDecDstSt hL2Ok hDstDma hOuts hSrcM hOutPos hOutCW hReadSrc hSrcElem0 hOutPlane hSrcRead hAllRead hExtEq
          cases ctrl.transposeCW <;> simp only [hci0, hcol0, ↓reduceIte, Bool.false_eq_true]
        rw [hSwapEq, hSrcRead ⟨bi, hbi⟩ col ⟨ci, hci⟩]; rfl
  rw [show MemRegion.mk dst.target (MemPort.mk .chw dst.base (surfRow outDims) (surfRow outDims)) =
      MemRegion.mk dst.target (canonChwPort dst.base outDims) by simp only [canonChwPort, hOutPlane]]
  exact neView_dma_step_sound hOuts hOutPos (fun _ _ _ => neNorm_neNorm _) hKnown hDims hTh hCtrl
    hSrc2 hDecSrc hDecDst hDstDma hOutMatch (by revert hSrcDstDisj; cases ctrl.transposeCW <;> exact id)
    hDecSrcSt hDecDstSt (by revert hL2Ok; cases ctrl.transposeCW <;> exact id) hReadSrc hExtEq hAllRead hMatchProp

end Vane.Proofs
