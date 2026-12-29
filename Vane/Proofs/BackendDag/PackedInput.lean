module

import all Vane.Backend.ValidateDag
import Vane.Proofs.ProofHelpers
import Vane.Proofs.BackendDag.InitState
import Vane.Proofs.BackendDag.Shared
public import Vane.Backend.ValidateDag
public import Vane.Proofs.BackendDag.Core.MemPort

public section

/-!
# BackendDag `PackedInput`

Packed runtime input surface and `initDagLoc` lemmas: dedicated/packed candidates, `packRuntimeInputPlan_*`, and `initDedicatedRuntimeDagLoc_props` / `initPackedRuntimeDagLoc_props`.
-/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify
open Vane.Lut Vane.Pe Vane.Pool Vane.IR Vane.Ane Vane.Spec Vane.Spec.Machine
open Vane.Backend.ValidatePe Vane.Backend.ValidateNeAct Vane.Backend.ValidateDag
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 4a'. Packed Runtime Input Surface & `initDagLoc` Lemmas
-- ============================================================================

private theorem writeSurfaceSlice_size (dst : Machine.Surface UInt16) (wOff : Nat)
    (src : Machine.Surface UInt16) :
    (writeSurfaceSlice dst wOff src).size = dst.size := by
  unfold writeSurfaceSlice; exact Array.size_ofFn

private theorem writeSurfaceSlice_getD_in {dst : Machine.Surface UInt16} {wOff : Nat}
    {src : Machine.Surface UInt16} {k : Nat}
    (hLo : wOff ≤ k) (hHi : k < wOff + src.size) (hDst : k < dst.size) :
    (writeSurfaceSlice dst wOff src).getD k none = src.getD (k - wOff) none := by
  rw [Array.getD_eq_getD_getElem?, writeSurfaceSlice, Array.getElem?_ofFn]
  simp only [hDst, ↓reduceDIte, Option.getD_some, hLo, hHi, and_self, ↓reduceIte]

private theorem writeSurfaceSlice_getD_out {dst : Machine.Surface UInt16} {wOff : Nat}
    {src : Machine.Surface UInt16} {k : Nat}
    (hOut : k < wOff ∨ wOff + src.size ≤ k) :
    (writeSurfaceSlice dst wOff src).getD k none = dst.getD k none := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, writeSurfaceSlice, Array.getElem?_ofFn]
  by_cases hk : k < dst.size
  · have hNot : ¬(wOff ≤ k ∧ k < wOff + src.size) := by omega
    rw [Array.getElem?_eq_getElem hk]
    simp only [hk, ↓reduceDIte, Option.getD_some, hNot, ↓reduceIte]
    rfl
  · simp only [hk, ↓reduceDIte, Array.getElem?_eq_none (Nat.le_of_not_lt hk)]

theorem blitSurfaceSlots_size (dst : Machine.Surface UInt16) :
    ∀ (slots : List (Nat × Machine.Surface UInt16)),
      (blitSurfaceSlots dst slots).size = dst.size
  | [] => rfl
  | (bOff, src) :: rest => by
    unfold blitSurfaceSlots
    rw [blitSurfaceSlots_size _ rest, writeSurfaceSlice_size]

private theorem blitSurfaceSlots_getD_of_lt {k : Nat} :
    ∀ {dst : Machine.Surface UInt16} {slots : List (Nat × Machine.Surface UInt16)},
      (∀ p ∈ slots, k < p.1 / 2) →
      (blitSurfaceSlots dst slots).getD k none = dst.getD k none
  | _, [], _ => rfl
  | dst, (bOff, src) :: rest, hLt => by
    unfold blitSurfaceSlots
    rw [blitSurfaceSlots_getD_of_lt (fun p hp => hLt p (List.mem_cons_of_mem _ hp))]
    exact writeSurfaceSlice_getD_out (Or.inl (hLt (bOff, src) (List.mem_cons_self ..)))

theorem mem_insertDedicatedCand {x : Nat × DagAneInput × Nat} :
    ∀ {l : List (Nat × DagAneInput × Nat)} {y : Nat × DagAneInput × Nat},
      y ∈ insertDedicatedCand x l ↔ y = x ∨ y ∈ l
  | [], y => by simp [insertDedicatedCand]
  | z :: zs, y => by
    rcases x with ⟨xi, xinp, xt⟩
    rcases z with ⟨zi, zinp, zt⟩
    unfold insertDedicatedCand; dsimp only
    split
    · simp only [List.mem_cons]
    · simp only [List.mem_cons, mem_insertDedicatedCand]
      constructor
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

theorem mem_sortDedicatedCands :
    ∀ {l : List (Nat × DagAneInput × Nat)} {y : Nat × DagAneInput × Nat},
      y ∈ sortDedicatedCands l ↔ y ∈ l
  | [], _ => by simp [sortDedicatedCands]
  | x :: xs, y => by
    unfold sortDedicatedCands
    rw [mem_insertDedicatedCand, mem_sortDedicatedCands, List.mem_cons]

private theorem length_insertDedicatedCand (x : Nat × DagAneInput × Nat) :
    ∀ (l : List (Nat × DagAneInput × Nat)),
      (insertDedicatedCand x l).length = l.length + 1
  | [] => rfl
  | z :: zs => by
    rcases x with ⟨xi, xinp, xt⟩
    rcases z with ⟨zi, zinp, zt⟩
    unfold insertDedicatedCand; dsimp only
    split
    · simp only [List.length_cons]
    · simp only [List.length_cons, length_insertDedicatedCand]

private theorem length_sortDedicatedCands :
    ∀ (l : List (Nat × DagAneInput × Nat)), (sortDedicatedCands l).length = l.length
  | [] => rfl
  | x :: xs => by
    unfold sortDedicatedCands
    rw [length_insertDedicatedCand, length_sortDedicatedCands, List.length_cons]

private theorem length_insertNatAsc (x : Nat) :
    ∀ (l : List Nat), (insertNatAsc x l).length = l.length + 1
  | [] => rfl
  | y :: ys => by
    unfold insertNatAsc
    split
    · simp only [List.length_cons]
    · simp only [List.length_cons, length_insertNatAsc]

private theorem length_sortNatAsc :
    ∀ (l : List Nat), (sortNatAsc l).length = l.length
  | [] => rfl
  | x :: xs => by
    unfold sortNatAsc
    rw [length_insertNatAsc, length_sortNatAsc, List.length_cons]

theorem mem_insertPackedCand {x : Nat × DagAneInput × Bool} :
    ∀ {l : List (Nat × DagAneInput × Bool)} {y : Nat × DagAneInput × Bool},
      y ∈ insertPackedCand x l ↔ y = x ∨ y ∈ l
  | [], y => by simp [insertPackedCand]
  | z :: zs, y => by
    rcases x with ⟨xi, xinp, xnu⟩
    rcases z with ⟨zi, zinp, znu⟩
    unfold insertPackedCand; dsimp only
    split
    · simp only [List.mem_cons]
    · simp only [List.mem_cons, mem_insertPackedCand]
      constructor
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

theorem mem_sortPackedCands :
    ∀ {l : List (Nat × DagAneInput × Bool)} {y : Nat × DagAneInput × Bool},
      y ∈ sortPackedCands l ↔ y ∈ l
  | [], _ => by simp [sortPackedCands]
  | x :: xs, y => by
    unfold sortPackedCands
    rw [mem_insertPackedCand, mem_sortPackedCands, List.mem_cons]

private theorem alignUp_ge_any (n a : Nat) : n ≤ alignUp n a := by
  unfold alignUp
  split
  · exact Nat.le_refl n
  · change n ≤ if (n % a == 0) = true then n else n + (a - n % a)
    split
    · exact Nat.le_refl n
    · have hPos : 0 < a := by
        rename_i hNot _
        simp only [beq_iff_eq] at hNot
        omega
      have hLt : n % a < a := Nat.mod_lt n hPos
      omega

private theorem layoutPackedRuntimeSlotsAux_ge_curOff :
    ∀ (curOff : Nat) (cands : List (Nat × DagAneInput × Bool)),
      ∀ sl ∈ (layoutPackedRuntimeSlotsAux curOff cands).1, curOff ≤ sl.byteOff
  | _, [], _, h => by cases h
  | curOff, (rtIdx, inp, nu) :: rest, sl, hMem => by
    unfold layoutPackedRuntimeSlotsAux at hMem
    dsimp only at hMem
    have hGe : curOff ≤ alignUp curOff (staticSlotAlign inp.dims) := alignUp_ge_any _ _
    rcases List.mem_cons.mp hMem with rfl | hRest
    · exact hGe
    · have hRestGe := layoutPackedRuntimeSlotsAux_ge_curOff
        (alignUp curOff (staticSlotAlign inp.dims) + surfSpan inp.dims) rest sl hRest
      omega

private theorem layoutPackedRuntimeSlotsAux_mem_cands :
    ∀ (curOff : Nat) (cands : List (Nat × DagAneInput × Bool)) (sl : PackedRuntimeSlot),
      sl ∈ (layoutPackedRuntimeSlotsAux curOff cands).1 →
      (sl.rtIdx, sl.inp, sl.needsUnpack) ∈ cands
  | _, [], _, h => by cases h
  | curOff, (rtIdx, inp, nu) :: rest, sl, hMem => by
    unfold layoutPackedRuntimeSlotsAux at hMem
    dsimp only at hMem
    rcases List.mem_cons.mp hMem with rfl | hRest
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (layoutPackedRuntimeSlotsAux_mem_cands _ rest sl hRest)

/-- Monotonic non-overlapping invariant for a list of `PackedRuntimeSlot`s:
    every slot strictly precedes every later slot (`sl.byteOff + surfSpan sl.inp.dims ≤ sl'.byteOff`). -/
private def SlotsMono : List PackedRuntimeSlot → Prop
  | [] => True
  | sl :: rest =>
    (∀ sl' ∈ rest, sl.byteOff + surfSpan sl.inp.dims ≤ sl'.byteOff) ∧ SlotsMono rest

private theorem layoutPackedRuntimeSlotsAux_mono :
    ∀ (curOff : Nat) (cands : List (Nat × DagAneInput × Bool)),
      SlotsMono (layoutPackedRuntimeSlotsAux curOff cands).1
  | _, [] => trivial
  | curOff, (rtIdx, inp, nu) :: rest => by
    unfold layoutPackedRuntimeSlotsAux; dsimp only
    exact ⟨fun sl' hMem => layoutPackedRuntimeSlotsAux_ge_curOff _ rest sl' hMem,
      layoutPackedRuntimeSlotsAux_mono _ rest⟩

private theorem mem_zipIdx_getElem {α : Type} :
    ∀ (l : List α) (k : Nat) {x : α} {idx : Nat},
      (x, idx) ∈ List.zipIdx l k →
      ∃ h : idx - k < l.length, k ≤ idx ∧ l[idx - k]'h = x
  | [], _, _, _, h => by simp at h
  | a :: as, k, x, idx, h => by
    simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | hRest
    · exact ⟨by simp, Nat.le_refl _, by simp⟩
    · obtain ⟨hLt, hLe, hEq⟩ := mem_zipIdx_getElem as (k + 1) hRest
      have hSub : idx - k = (idx - (k + 1)) + 1 := by omega
      refine ⟨by rw [List.length_cons]; omega, by omega, ?_⟩
      simp only [hSub, List.getElem_cons_succ, hEq]

theorem packRuntimeInputPlan_slot_rtIdx
    {inps : List DagAneInput} {nodes : List DagAneNode}
    {sl : PackedRuntimeSlot}
    (hMem : sl ∈ (packRuntimeInputPlan inps nodes).packedSlots) :
    ∃ hLt : sl.rtIdx < (inps.filter (!·.isStatic)).length,
      (inps.filter (!·.isStatic))[sl.rtIdx]'hLt = sl.inp := by
  unfold packRuntimeInputPlan packRuntimeInputPlanList at hMem
  dsimp only at hMem
  by_cases hLe : (inps.filter (!·.isStatic)).length ≤
      if (!(inps.filter (·.isStatic)).isEmpty) = true then 2 else 3
  · simp only [hLe, ↓reduceIte] at hMem
    cases hMem
  · simp only [hLe, ↓reduceIte] at hMem
    have hInSort := layoutPackedRuntimeSlotsAux_mem_cands _ _ sl hMem
    have hInPack := mem_sortPackedCands.mp hInSort
    rcases List.mem_map.mp hInPack with ⟨⟨idx, inp, tier⟩, hDrop, hEq⟩
    have hIdxEq : idx = sl.rtIdx := congrArg Prod.fst hEq
    have hInpEq : inp = sl.inp := congrArg (fun p => p.2.1) hEq
    subst hIdxEq; subst hInpEq
    have hInRank := List.mem_of_mem_drop hDrop
    have hInIdx := mem_sortDedicatedCands.mp hInRank
    rcases List.mem_map.mp hInIdx with ⟨⟨inp', idx'⟩, hZip, hEq'⟩
    have hIdxEq' : idx' = sl.rtIdx := congrArg Prod.fst hEq'
    have hInpEq' : inp' = sl.inp := congrArg (fun p => p.2.1) hEq'
    subst hIdxEq'; subst hInpEq'
    obtain ⟨hLt, _, hGet⟩ := mem_zipIdx_getElem (inps.filter (!·.isStatic)) 0 hZip
    exact ⟨by simpa using hLt, by simpa using hGet⟩

private theorem packRuntimeInputPlan_slots_mono
    (inps : List DagAneInput) (nodes : List DagAneNode) :
    SlotsMono (packRuntimeInputPlan inps nodes).packedSlots := by
  unfold packRuntimeInputPlan packRuntimeInputPlanList
  dsimp only
  by_cases hLe : (inps.filter (!·.isStatic)).length ≤
      if (!(inps.filter (·.isStatic)).isEmpty) = true then 2 else 3
  · simp only [hLe, ↓reduceIte]; trivial
  · simp only [hLe, ↓reduceIte]; exact layoutPackedRuntimeSlotsAux_mono _ _

theorem array_toList_isEmpty {α : Type} (a : Array α) :
    a.toList.isEmpty = a.isEmpty := by
  cases hL : a.toList with
  | nil =>
    have hSz0 : a.size = 0 := by rw [← Array.length_toList, hL]; rfl
    simp [Array.isEmpty, hSz0]
  | cons _ _ =>
    have hSzPos : a.size ≠ 0 := by
      have : a.size = a.toList.length := rfl
      rw [this, hL]; simp
    simp [Array.isEmpty, hSzPos]

theorem packRuntimeInputPlan_not_packed_of_raw_le_3
    (inps : List DagAneInput) (nodes : List DagAneNode)
    (hRaw : rawPhysicalInputCount inps.toArray ≤ 3) :
    (packRuntimeInputPlan inps nodes).isPacked = false ∧
    (packRuntimeInputPlan inps nodes).unpackedInputIds = [] := by
  unfold rawPhysicalInputCount at hRaw
  have hRtLen : (inps.filter (!·.isStatic)).length = (runtimeDagInputs inps.toArray).size := by
    rw [runtimeDagInputs, ← Array.length_toList, Array.toList_filter, List.toList_toArray]
  have hStEmpty : (inps.filter (·.isStatic)).isEmpty = (staticDagInputs inps.toArray).isEmpty := by
    simpa only [staticDagInputs, Array.toList_filter, List.toList_toArray] using
      array_toList_isEmpty (staticDagInputs inps.toArray)
  unfold packRuntimeInputPlan packRuntimeInputPlanList
  dsimp only
  rw [hRtLen, hStEmpty]
  cases hSt : (staticDagInputs inps.toArray).isEmpty <;> rw [hSt] at hRaw
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hRaw ⊢
    have hLe : (runtimeDagInputs inps.toArray).size ≤ 2 := by omega
    simp [hLe]
  · simp only [Bool.not_true, ↓reduceIte] at hRaw ⊢
    have hLe : (runtimeDagInputs inps.toArray).size ≤ 3 := by omega
    simp [hLe]

theorem packRuntimeInputPlan_physCount
    (inputs : Array DagAneInput) (nodes : List DagAneNode) :
    let plan := packRuntimeInputPlan inputs.toList nodes
    let stEmpty := (staticDagInputs inputs).isEmpty
    (plan.isPacked = false →
      physicalInputCount inputs = (runtimeDagInputs inputs).size + (if stEmpty then 0 else 1)) ∧
    (plan.isPacked = true →
      physicalInputCount inputs = plan.dedicatedRtIdxs.length + 1 + (if stEmpty then 0 else 1)) := by
  have hRtLen : (inputs.toList.filter (!·.isStatic)).length = (runtimeDagInputs inputs).size := by
    rw [runtimeDagInputs, ← Array.length_toList, Array.toList_filter]
  have hStEmpty : (inputs.toList.filter (·.isStatic)).isEmpty = (staticDagInputs inputs).isEmpty := by
    simpa only [staticDagInputs, Array.toList_filter] using array_toList_isEmpty (staticDagInputs inputs)
  dsimp only
  unfold packRuntimeInputPlan packRuntimeInputPlanList physicalInputCount
  dsimp only
  rw [hRtLen, hStEmpty]
  by_cases hLe : (runtimeDagInputs inputs).size ≤ if (!(staticDagInputs inputs).isEmpty) = true then 2 else 3
  · simp only [hLe, ↓reduceIte]
    refine ⟨fun _ => ?_, (fun h => by cases h)⟩
    cases hSt : (staticDagInputs inputs).isEmpty <;> (
      rw [hSt] at hLe
      simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte] at hLe ⊢
      by_cases hRt0 : (runtimeDagInputs inputs).size = 0 <;> simp [hRt0] <;> omega)
  · simp only [hLe, ↓reduceIte]
    refine ⟨(fun h => by cases h), fun _ => ?_⟩
    rw [length_sortNatAsc, List.length_map, List.length_take, length_sortDedicatedCands,
      List.length_map, List.length_zipIdx, hRtLen]
    cases hSt : (staticDagInputs inputs).isEmpty <;> (
      rw [hSt] at hLe
      simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte] at hLe ⊢
      by_cases hRt0 : (runtimeDagInputs inputs).size = 0 <;> simp [hRt0] <;> omega)

private theorem blitSurfaceSlots_packed_getD_slot
    {rtSurfs : Array (Machine.Surface UInt16)}
    {slots : List PackedRuntimeSlot} {dst : Machine.Surface UInt16}
    {sl : PackedRuntimeSlot} {t : Tensor UInt16 sl.inp.dims}
    (hMono : SlotsMono slots)
    (hMem : sl ∈ slots)
    (hOff64 : sl.byteOff % 64 = 0)
    (hBound : sl.byteOff + surfSpan sl.inp.dims ≤ 2 * dst.size)
    (hRtSurf : rtSurfs.getD sl.rtIdx #[] = surfaceOf sl.inp.dims t)
    (ch : Fin sl.inp.dims.c) (r : Fin sl.inp.dims.h) (col : Fin sl.inp.dims.w) :
    (blitSurfaceSlots dst (slots.map fun s => (s.byteOff, rtSurfs.getD s.rtIdx #[]))).getD
      (({ layout := .chw, base := sl.byteOff, chanStride := surfPlane sl.inp.dims,
          rowStride := surfRow sl.inp.dims } : MemPort).offset ch.val r.val col.val / 2) none =
      some (t ch r col) := by
  induction slots generalizing dst with
  | nil => cases hMem
  | cons hd tl ih =>
    rcases hMono with ⟨hHdLt, hTlMono⟩
    simp only [List.map_cons, blitSurfaceSlots]
    rcases List.mem_cons.mp hMem with rfl | hInTl
    · have hcol : 2 * col.val < surfRow sl.inp.dims :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left col.isLt Nat.two_pos) (alignUp64_ge _)
      have hrc : r.val * surfRow sl.inp.dims + 2 * col.val < surfPlane sl.inp.dims :=
        mul_add_lt_mul r.isLt hcol
      have hAssoc : surfOffset sl.inp.dims ch.val r.val col.val =
          ch.val * surfPlane sl.inp.dims + (r.val * surfRow sl.inp.dims + 2 * col.val) :=
        Nat.add_assoc _ _ _
      have hlt : surfOffset sl.inp.dims ch.val r.val col.val < surfSpan sl.inp.dims :=
        hAssoc ▸ mul_add_lt_mul ch.isLt hrc
      let pSlot : MemPort := { layout := .chw, base := sl.byteOff, chanStride := surfPlane sl.inp.dims, rowStride := surfRow sl.inp.dims }
      have hOffEq : pSlot.offset ch.val r.val col.val =
          sl.byteOff + surfOffset sl.inp.dims ch.val r.val col.val := by
        simp only [pSlot, MemPort.offset, surfOffset, Nat.add_assoc]
      have hEvO : surfOffset sl.inp.dims ch.val r.val col.val % 2 = 0 :=
        surfOffset_even sl.inp.dims ch.val r.val col.val
      have hSpEv : surfSpan sl.inp.dims % 2 = 0 := mul_mod_zero_of_right (surfPlane_dvd_2 _)
      have hWOff : (sl.byteOff + surfOffset sl.inp.dims ch.val r.val col.val) / 2 =
          sl.byteOff / 2 + surfOffset sl.inp.dims ch.val r.val col.val / 2 := by omega
      have hKeep : ∀ p ∈ tl.map (fun s => (s.byteOff, rtSurfs.getD s.rtIdx #[])),
          (sl.byteOff + surfOffset sl.inp.dims ch.val r.val col.val) / 2 < p.1 / 2 := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨sl', hsl', rfl⟩
        have hLe := hHdLt sl' hsl'
        omega
      rw [hOffEq, blitSurfaceSlots_getD_of_lt hKeep, hRtSurf]
      have hSzSrc : (surfaceOf sl.inp.dims t).size = surfSpan sl.inp.dims / 2 := by
        unfold surfaceOf; exact Array.size_ofFn
      rw [writeSurfaceSlice_getD_in (by omega) (by rw [hSzSrc]; omega) (by omega)]
      have hSub : (sl.byteOff + surfOffset sl.inp.dims ch.val r.val col.val) / 2 - sl.byteOff / 2 =
          surfOffset sl.inp.dims ch.val r.val col.val / 2 := by omega
      rw [hSub]
      have hSurf := surfaceOf_getD_inputPort sl.inp.dims t ch r col
      simpa only [MemPort.offset, surfOffset, Nat.zero_add] using hSurf
    · exact ih hTlMono hInTl (by rw [writeSurfaceSlice_size]; exact hBound)

theorem packRuntimeInputSurface_getD_slot
    {inps : List DagAneInput} {nodes : List DagAneNode}
    {rtSurfs : Array (Machine.Surface UInt16)}
    {sl : PackedRuntimeSlot} {t : Tensor UInt16 sl.inp.dims}
    (hMem : sl ∈ (packRuntimeInputPlan inps nodes).packedSlots)
    (hOff64 : sl.byteOff % 64 = 0)
    (hBound : sl.byteOff + surfSpan sl.inp.dims ≤ surfSpan (packRuntimeInputPlan inps nodes).packedSurfDims)
    (hRtSurf : rtSurfs.getD sl.rtIdx #[] = surfaceOf sl.inp.dims t)
    (ch : Fin sl.inp.dims.c) (r : Fin sl.inp.dims.h) (col : Fin sl.inp.dims.w) :
    (packRuntimeInputSurface (packRuntimeInputPlan inps nodes) rtSurfs).getD
      (({ layout := .chw, base := sl.byteOff, chanStride := surfPlane sl.inp.dims,
          rowStride := surfRow sl.inp.dims } : MemPort).offset ch.val r.val col.val / 2) none =
      some (t ch r col) := by
  unfold packRuntimeInputSurface
  have hSzZero : (zeroSurface (surfSpan (packRuntimeInputPlan inps nodes).packedSurfDims)).size =
      surfSpan (packRuntimeInputPlan inps nodes).packedSurfDims / 2 := Array.size_replicate
  have hSpEv : surfSpan (packRuntimeInputPlan inps nodes).packedSurfDims % 2 = 0 :=
    mul_mod_zero_of_right (surfPlane_dvd_2 _)
  exact blitSurfaceSlots_packed_getD_slot
    (packRuntimeInputPlan_slots_mono inps nodes) hMem hOff64
    (by rw [hSzZero]; omega) hRtSurf ch r col

theorem initDedicatedRuntimeDagLoc_props {inputsNormed : Bool} {rtArr : Array DagAneInput} :
    ∀ {ss : List ValidatedSurface} {idxs : List Nat} {loc : LiveLocMap},
      initDedicatedRuntimeDagLoc inputsNormed rtArr ss idxs = .ok loc →
      ∃ hLen : ss.length = idxs.length,
        (∀ (k : Nat) (hk : k < idxs.length),
          ∃ (hrt : idxs[k] < rtArr.size),
            (ss[k]'(hLen.symm ▸ hk)).span.toNat = surfSpan rtArr[idxs[k]].dims) ∧
        (∀ v reg d normed, (v, reg, d, normed) ∈ loc →
          ∃ (k : Nat) (hk : k < idxs.length) (hrt : idxs[k] < rtArr.size),
            rtArr[idxs[k]].id = v ∧ rtArr[idxs[k]].dims = d ∧
            reg = inputSurfRegion (ss[k]'(hLen.symm ▸ hk)) d ∧ normed = inputsNormed) := by
  intro ss
  induction ss with
  | nil =>
    intro idxs loc h
    cases idxs with
    | cons _ _ => cases h
    | nil => cases h; exact ⟨rfl, fun _ hk => (by cases hk), fun _ _ _ _ hm => (by cases hm)⟩
  | cons s ss ih =>
    intro idxs loc h
    cases idxs with
    | nil => cases h
    | cons rtIdx idxs =>
      unfold initDedicatedRuntimeDagLoc at h
      refine ereqSome h fun inp hGet h1 => eguardBeq h1 fun hSpan h2 =>
        bd_ebind h2 fun rest hRest hPure => ?_
      cases hPure; clear h h1 h2
      have hRtLt : rtIdx < rtArr.size := by
        cases Nat.lt_or_ge rtIdx rtArr.size with
        | inl hlt => exact hlt
        | inr hge => rw [Array.getElem?_eq_none hge] at hGet; cases hGet
      have hInpEq : rtArr[rtIdx]'hRtLt = inp := by
        rw [Array.getElem?_eq_getElem hRtLt, Option.some.injEq] at hGet; exact hGet
      rcases ih hRest with ⟨hLen, hSpRest, hLocRest⟩
      refine ⟨by simp only [List.length_cons, hLen], fun k hk => ?_, fun v reg d normed hm => ?_⟩
      · cases k with
        | zero => exact ⟨hRtLt, by simpa only [List.getElem_cons_zero, hInpEq] using hSpan⟩
        | succ k' =>
          obtain ⟨hrt', hsp'⟩ := hSpRest k' (Nat.lt_of_succ_lt_succ hk)
          exact ⟨hrt', hsp'⟩
      · rcases List.mem_cons.mp hm with heq | hm'
        · cases heq
          exact ⟨0, Nat.zero_lt_succ _, hRtLt, congrArg DagAneInput.id hInpEq,
            congrArg DagAneInput.dims hInpEq, rfl, rfl⟩
        · obtain ⟨k', hk', hrt', hid', hd', hreg', hnorm'⟩ := hLocRest v reg d normed hm'
          exact ⟨k' + 1, Nat.succ_lt_succ hk', hrt', hid', hd', hreg', hnorm'⟩

theorem initPackedRuntimeDagLoc_props {inputsNormed : Bool} {packedSurf : ValidatedSurface} :
    ∀ {slots : List PackedRuntimeSlot} {loc : LiveLocMap},
      initPackedRuntimeDagLoc inputsNormed packedSurf slots = .ok loc →
      ∀ v reg d normed, (v, reg, d, normed) ∈ loc →
        ∃ sl ∈ slots,
          sl.inp.id = v ∧ sl.inp.dims = d ∧
          sl.byteOff % 64 = 0 ∧ sl.byteOff + surfSpan d ≤ packedSurf.span.toNat ∧
          reg = inputSurfRegionAt packedSurf d sl.byteOff ∧ normed = inputsNormed := by
  intro slots
  induction slots with
  | nil => intro _ h; cases h; intro _ _ _ _ hm; cases hm
  | cons sl rest ih =>
    intro loc h
    unfold initPackedRuntimeDagLoc at h
    refine eguard h fun hSlotOk h1 => bd_ebind h1 fun restLoc hRest hPure => ?_
    cases hPure; clear h h1
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hSlotOk
    intro v reg d normed hm
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq
      exact ⟨sl, List.mem_cons_self .., rfl, rfl, hSlotOk.1.1, hSlotOk.2, rfl, rfl⟩
    · obtain ⟨sl', hm', hid', hd', h64', hbnd', hreg', hnorm'⟩ := ih hRest v reg d normed hm'
      exact ⟨sl', List.mem_cons_of_mem _ hm', hid', hd', h64', hbnd', hreg', hnorm'⟩

theorem mem_zip_ofFn_find {n : Nat} (ss : List ValidatedSurface)
    (f : Fin n → DagAneInput) (g : (i : Fin n) → Tensor UInt16 (f i).dims) (hlen : ss.length = n) :
    ∀ {s : ValidatedSurface} {v : ValueId} {d : TensorDims},
      (s, { id := v, dims := d : DagAneInput }) ∈ ss.zip (List.ofFn f) →
      ∃ (i : Fin n), (f i).dims = d ∧ (f i).id = v ∧
        (s, surfaceOf (f i).dims (g i)) ∈ ss.zip (List.ofFn fun j : Fin n => surfaceOf (f j).dims (g j)) ∧
        ((f i).id, (⟨(f i).dims, g i⟩ : DagVal)) ∈
          List.ofFn (fun j : Fin n => ((f j).id, (⟨(f j).dims, g j⟩ : DagVal))) := by
  induction n generalizing ss with
  | zero => intro _ _ _ hm; rw [List.ofFn_zero, List.zip_nil_right] at hm; cases hm
  | succ k ih =>
    cases ss with
    | nil => cases hlen
    | cons s0 srest =>
      intro s v d hm; rw [List.ofFn_succ] at hm
      rcases List.mem_cons.mp hm with heq | hmRest
      · obtain ⟨hs, hf⟩ := Prod.mk.inj heq; subst hs
        exact ⟨0, congrArg DagAneInput.dims hf.symm, congrArg DagAneInput.id hf.symm,
          by rw [List.ofFn_succ]; exact List.mem_cons_self ..,
          by rw [List.ofFn_succ]; exact List.mem_cons_self ..⟩
      · obtain ⟨i, hd, hid, hSurf, hEnv⟩ :=
          ih srest (fun j => f j.succ) (fun j => g j.succ) (Nat.succ.inj hlen) hmRest
        exact ⟨i.succ, hd, hid,
          by rw [List.ofFn_succ]; exact List.mem_cons_of_mem _ hSurf,
          by rw [List.ofFn_succ]; exact List.mem_cons_of_mem _ hEnv⟩

theorem lookupDagVal_of_mem_nodup :
    ∀ {env : DagEnv} {v : ValueId} {val : DagVal},
      (env.map Prod.fst).Nodup → (v, val) ∈ env → lookupDagVal env v = some val := by
  intro env
  induction env with
  | nil => intro _ _ _ hm; cases hm
  | cons hd rest ih =>
    rcases hd with ⟨k, _⟩
    intro v val hnd hm
    rcases List.nodup_cons.mp hnd with ⟨hNotMem, hndRest⟩
    rcases List.mem_cons.mp hm with heq | hmRest
    · cases heq; simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte]
    · have hne : k ≠ v := fun hEq => by subst hEq; exact hNotMem (List.mem_map.mpr ⟨(k, val), hmRest, rfl⟩)
      simp only [lookupDagVal, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
      exact ih hndRest hmRest

theorem bd_array_toList_eq_ofFn {α : Type} (a : Array α) :
    a.toList = List.ofFn (fun i : Fin a.size => a[i.val]'i.isLt) :=
  List.ext_getElem (by rw [Array.length_toList, List.length_ofFn])
    (fun i h1 h2 => by rw [Array.getElem_toList, List.getElem_ofFn])

private theorem initEnv_dom_aux {n : Nat} (f : Fin n → DagAneInput)
    (g : (i : Fin n) → Tensor UInt16 (f i).dims) (k : ValueId) :
    (lookupDagVal (List.ofFn fun i : Fin n => ((f i).id, (⟨(f i).dims, g i⟩ : DagVal))) k).isSome =
    (lookupShape (dagInputShapeEnv (List.ofFn f)) k).isSome := by
  induction n with
  | zero => rfl
  | succ _ ih =>
    rw [List.ofFn_succ, List.ofFn_succ, dagInputShapeEnv, lookupDagVal, lookupShape]
    cases hEq : ((f 0).id == k) with
    | true => rfl
    | false => exact ih (fun i => f i.succ) (fun i => g i.succ)

theorem initMultiDagEnv_dom (desc : MultiDagAneDesc) (xs : desc.Inputs) (k : ValueId) :
    (lookupDagVal (initMultiDagEnv desc xs) k).isSome =
    (lookupShape (dagInputShapeEnv desc.inputs.toList) k).isSome := by
  rw [bd_array_toList_eq_ofFn]
  exact initEnv_dom_aux (fun i => desc.inputs[i.val]'i.isLt) (fun i => dagInputTensor desc.inputs xs i) k

theorem initMultiDagEnv_shapesMatch (desc : MultiDagAneDesc) (xs : desc.Inputs) :
    EnvShapesMatch (dagInputShapeEnv desc.inputs.toList) (initMultiDagEnv desc xs) := by
  have hAux : ∀ {n : Nat} (f : Fin n → DagAneInput) (g : (i : Fin n) → Tensor UInt16 (f i).dims)
      (v : ValueId) (d : TensorDims),
      lookupShape (dagInputShapeEnv (List.ofFn f)) v = some d →
      ∃ t : Tensor UInt16 d,
        lookupDagVal (List.ofFn fun i : Fin n => ((f i).id, (⟨(f i).dims, g i⟩ : DagVal))) v = some ⟨d, t⟩ := by
    intro n; induction n with
    | zero => intro _ _ _ _ hl; rw [List.ofFn_zero] at hl; cases hl
    | succ _ ih =>
      intro f g v d hl
      rw [List.ofFn_succ, dagInputShapeEnv, lookupShape] at hl; rw [List.ofFn_succ, lookupDagVal]
      cases hEq : ((f 0).id == v) with
      | true => rw [hEq] at hl; cases hl; exact ⟨g 0, rfl⟩
      | false => rw [hEq] at hl; exact ih (fun i => f i.succ) (fun i => g i.succ) v d hl
  intro v d hl
  rw [bd_array_toList_eq_ofFn] at hl
  exact hAux (fun i => desc.inputs[i.val]'i.isLt) (fun i => dagInputTensor desc.inputs xs i) v d hl

theorem all_inputSurf_size_eq
    {info : HwxInfo} {inputs : Array DagAneInput}
    {xs : (i : Fin inputs.size) → Tensor UInt16 inputs[i].dims}
    (hInSz : (info.surfaces.filter (·.direction == .input)).size = inputs.size)
    (hSpans : ∀ s inp, (s, inp) ∈ (info.surfaces.filter (·.direction == .input)).toList.zip inputs.toList →
      s.span.toNat = surfSpan inp.dims) :
    ((info.surfaces.filter (·.direction == .input)).zip
      (Array.ofFn fun i : Fin inputs.size => surfaceOf inputs[i].dims (xs i))).all
      (fun p => p.2.size == p.1.span.toNat / 2) = true := by
  rw [Array.all_eq_true]; intro idx hidx
  have hidxIn : idx < (info.surfaces.filter (·.direction == .input)).size := by
    rw [Array.size_zip, Array.size_ofFn, hInSz, Nat.min_self] at hidx; exact hInSz.symm ▸ hidx
  have hidxI : idx < inputs.size := hInSz ▸ hidxIn
  have hlenZ : idx < ((info.surfaces.filter (·.direction == .input)).toList.zip inputs.toList).length := by
    rw [List.length_zip, Array.length_toList, Array.length_toList, hInSz, Nat.min_self]; exact hidxI
  have hMem : ((info.surfaces.filter (·.direction == .input))[idx]'hidxIn, inputs[idx]'hidxI) ∈
      (info.surfaces.filter (·.direction == .input)).toList.zip inputs.toList := by
    simpa only [List.getElem_zip, Array.getElem_toList] using List.getElem_mem hlenZ
  simp only [Array.getElem_zip, Array.getElem_ofFn, surfaceOf, Array.size_ofFn, hSpans _ _ hMem, Fin.getElem_fin, beq_self_eq_true]

theorem init_inputSurf_lookup
    {info : HwxInfo} {inputs : Array DagAneInput}
    {xs : (i : Fin inputs.size) → Tensor UInt16 inputs[i].dims}
    {outs0 : Array (ValidatedSurface × Machine.Surface UInt16)}
    {s : ValidatedSurface} {v : ValueId} {d : TensorDims}
    (hInSz : (info.surfaces.filter (·.direction == .input)).size = inputs.size)
    (hInNdList : ((info.surfaces.filter (·.direction == .input)).toList.map (·.sect.addr)).Nodup)
    (hIdNd : (inputs.toList.map (·.id)).Nodup)
    (hsMem : (s, { id := v, dims := d : DagAneInput }) ∈
      (info.surfaces.filter (·.direction == .input)).toList.zip inputs.toList) :
    ∃ i : Fin inputs.size,
      inputs[i].dims = d ∧
      inputs[i].id = v ∧
      lookupDagVal
        (List.ofFn fun j : Fin inputs.size => (inputs[j].id, (⟨inputs[j].dims, xs j⟩ : DagVal)))
        inputs[i].id = some ⟨inputs[i].dims, xs i⟩ ∧
      ProgState.readBuf
        { inputs := (info.surfaces.filter (·.direction == .input)).zip
            (Array.ofFn fun j : Fin inputs.size => surfaceOf inputs[j].dims (xs j))
          outputs := outs0, l2 := #[], scratch := #[] }
        (.inputSurf s.sect.addr s.span.toNat) = .ok (surfaceOf inputs[i].dims (xs i)) := by
  let f : Fin inputs.size → DagAneInput := fun j => inputs[j.val]'j.isLt
  rw [bd_array_toList_eq_ofFn inputs] at hsMem
  obtain ⟨i, hd, hid, hSurfMem, hEnvMem⟩ :=
    mem_zip_ofFn_find (info.surfaces.filter (·.direction == .input)).toList f xs
      (by rw [Array.length_toList]; exact hInSz) hsMem
  have hEnvNd : ((List.ofFn fun j : Fin inputs.size => ((f j).id, (⟨(f j).dims, xs j⟩ : DagVal))).map Prod.fst).Nodup := by
    rw [bd_array_toList_eq_ofFn inputs, List.map_ofFn] at hIdNd
    simpa only [List.map_ofFn, Function.comp_def] using hIdNd
  have hReadBuf : ProgState.readBuf
      { inputs := (info.surfaces.filter (·.direction == .input)).zip
          (Array.ofFn fun j : Fin inputs.size => surfaceOf (f j).dims (xs j))
        outputs := outs0, l2 := #[], scratch := #[] }
      (.inputSurf s.sect.addr s.span.toNat) = .ok (surfaceOf (f i).dims (xs i)) := by
    dsimp only [ProgState.readBuf]
    rw [← Array.find?_toList, Array.toList_zip, Array.toList_ofFn,
      find_zip_nodup (f := fun s : ValidatedSurface => s.sect.addr) hInNdList hSurfMem]
  exact ⟨i, hd, hid, lookupDagVal_of_mem_nodup hEnvNd hEnvMem, hReadBuf⟩

private theorem list_filter_of_all_true {α : Type} {p : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = true) → l.filter p = l
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filter_cons, h x (List.mem_cons_self ..), ↓reduceIte]
    exact congrArg (x :: ·) (list_filter_of_all_true fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem list_take_append_of_le {α : Type} :
    ∀ {n : Nat} {l1 l2 : List α}, n ≤ l1.length → (l1 ++ l2).take n = l1.take n
  | 0, _, _, _ => rfl
  | _ + 1, [], _, h => by simp at h
  | n + 1, x :: xs, l2, h => by
    simp only [List.cons_append, List.take_succ_cons]
    exact congrArg (x :: ·) (list_take_append_of_le (Nat.le_of_succ_le_succ h))

theorem dagInputTensor_runtime_eq
    {inputs : Array DagAneInput}
    (xs : (i : Fin (runtimeDagInputs inputs).size) → Tensor UInt16 (runtimeDagInputs inputs)[i].dims)
    (hOrd : runtimeBeforeStatic inputs.toList = true)
    (j : Fin (runtimeDagInputs inputs).size) :
    ∃ (hjLt : j.val < inputs.size),
      inputs[j.val]'hjLt = (runtimeDagInputs inputs)[j] ∧
      (⟨(inputs[j.val]'hjLt).dims, dagInputTensor inputs xs ⟨j.val, hjLt⟩⟩ : DagVal) =
        ⟨(runtimeDagInputs inputs)[j].dims, xs j⟩ := by
  have hSplit := runtimeBeforeStatic_split hOrd
  have hRtList : (runtimeDagInputs inputs).toList = inputs.toList.filter (!·.isStatic) := by
    simp only [runtimeDagInputs, Array.toList_filter]
  have hRtLen : (runtimeDagInputs inputs).size = (inputs.toList.filter (!·.isStatic)).length := by
    rw [← Array.length_toList, hRtList]
  have hjIn : j.val < inputs.size := by
    have hLenEq : inputs.toList.length = (inputs.toList.filter (!·.isStatic)).length +
        (inputs.toList.filter (·.isStatic)).length := by
      rw [← List.length_append, ← hSplit]
    rw [Array.length_toList] at hLenEq; omega
  have hElemEq : inputs[j.val]'hjIn = (runtimeDagInputs inputs)[j] := by
    have h1 : inputs[j.val]'hjIn = inputs.toList[j.val]'hjIn := rfl
    have h2 : (runtimeDagInputs inputs)[j] = (inputs.toList.filter (!·.isStatic))[j.val]'(hRtLen ▸ j.isLt) := by
      have : (runtimeDagInputs inputs)[j] = (runtimeDagInputs inputs).toList[j.val]'j.isLt := rfl
      rw [this]; simp only [hRtList]
    rw [h1, h2]
    have h3 : inputs.toList[j.val]'hjIn =
        (inputs.toList.filter (!·.isStatic) ++ inputs.toList.filter (·.isStatic))[j.val]'(hSplit ▸ hjIn) := by
      simp only [← hSplit]
    rw [h3, List.getElem_append_left (hRtLen ▸ j.isLt)]
  have hNotSt : (inputs[j.val]'hjIn).staticData? = none := by
    have hMem : (inputs[j.val]'hjIn) ∈ inputs.toList.filter (!·.isStatic) := by
      rw [hElemEq, ← hRtList]; exact Array.getElem_mem_toList j.isLt
    have hF := (List.mem_filter.mp hMem).2
    simp only [DagAneInput.isStatic, Bool.not_eq_true'] at hF
    cases hsd : (inputs[j.val]'hjIn).staticData? with
    | none => rfl
    | some _ => rw [hsd] at hF; cases hF
  have hTakeLen : ((inputs.toList.take j.val).filter (!·.isStatic)).length = j.val := by
    have hLe : j.val ≤ (inputs.toList.filter (!·.isStatic)).length := Nat.le_of_lt (hRtLen ▸ j.isLt)
    have hTake : inputs.toList.take j.val = (inputs.toList.filter (!·.isStatic)).take j.val :=
      (congrArg (List.take j.val) hSplit).trans (list_take_append_of_le hLe)
    rw [hTake, list_filter_of_all_true]
    · rw [List.length_take, Nat.min_eq_left hLe]
    · intro x hx
      exact (List.mem_filter.mp (List.mem_of_mem_take hx)).2
  refine ⟨hjIn, hElemEq, ?_⟩
  unfold dagInputTensor
  split
  · rename_i ws hWs
    have hWs' : (inputs[j.val]'hjIn).staticData? = some ws := hWs
    rw [hNotSt] at hWs'; cases hWs'
  · rename_i hNone
    dsimp only
    have hCast : ∀ {a b : DagAneInput} (h : a = b) (x : Tensor UInt16 a.dims),
        (⟨b.dims, h ▸ x⟩ : DagVal) = ⟨a.dims, x⟩ := fun h _ => by subst h; rfl
    change (⟨(inputs[j.val]'hjIn).dims, _⟩ : DagVal) = _
    rw [hCast _ _]
    have hFinEq : (⟨((inputs.toList.take j.val).filter (!·.isStatic)).length,
        (by rw [hTakeLen]; exact j.isLt)⟩ : Fin (runtimeDagInputs inputs).size) = j := Fin.ext hTakeLen
    exact congrArg (fun k : Fin (runtimeDagInputs inputs).size => (⟨(runtimeDagInputs inputs)[k].dims, xs k⟩ : DagVal)) hFinEq

theorem dagInputTensor_at_runtime
    {inps : Array DagAneInput}
    (hRbs : runtimeBeforeStatic inps.toList = true)
    (xs : (i : Fin (runtimeDagInputs inps).size) → Tensor UInt16 ((runtimeDagInputs inps)[i]'i.isLt).dims)
    (gi : Fin (runtimeDagInputs inps).size) :
    ∃ (hgiIn : gi.val < inps.size) (hEq : (runtimeDagInputs inps)[gi]'gi.isLt = inps[gi.val]'hgiIn),
      dagInputTensor inps xs ⟨gi.val, hgiIn⟩ = congrArg DagAneInput.dims hEq ▸ xs gi := by
  obtain ⟨hgiIn, hEq, hSig⟩ := dagInputTensor_runtime_eq xs hRbs gi
  have hAux : ∀ {a b : DagAneInput} (h : a = b) (t1 : Tensor UInt16 a.dims) (t2 : Tensor UInt16 b.dims),
      (⟨a.dims, t1⟩ : DagVal) = ⟨b.dims, t2⟩ → t1 = congrArg DagAneInput.dims h.symm ▸ t2 :=
    fun h _ _ hS => by subst h; cases hS; rfl
  exact ⟨hgiIn, hEq.symm, hAux hEq _ _ hSig⟩

private theorem dagInputTensor_static_eq
    {inputs : Array DagAneInput}
    (xs : (i : Fin (runtimeDagInputs inputs).size) → Tensor UInt16 (runtimeDagInputs inputs)[i].dims)
    (i : Fin inputs.size) {ws : Array UInt16}
    (hSt : inputs[i].staticData? = some ws) :
    dagInputTensor inputs xs i = wordsToTensor inputs[i].dims ws := by
  unfold dagInputTensor
  split
  · rename_i ws' hWs'; rw [hSt] at hWs'; cases hWs'; rfl
  · rename_i hNone; rw [hSt] at hNone; cases hNone

private theorem lookupDagVal_ofFn_static
    {inputs : Array DagAneInput}
    (xs : (i : Fin (runtimeDagInputs inputs).size) → Tensor UInt16 (runtimeDagInputs inputs)[i].dims)
    (hIdNd : (inputs.toList.map (·.id)).Nodup)
    {i : Nat} (hiArr : i < inputs.size) {inp : DagAneInput} {ws : Array UInt16}
    (hEqI : inputs[i]'hiArr = inp) (hWs : inp.staticData? = some ws) :
    lookupDagVal
      (List.ofFn fun k : Fin inputs.size => (inputs[k].id, (⟨inputs[k].dims, dagInputTensor inputs xs k⟩ : DagVal)))
      inp.id = some ⟨inp.dims, wordsToTensor inp.dims ws⟩ := by
  have hEnvNd : ((List.ofFn fun k : Fin inputs.size =>
      (inputs[k].id, (⟨inputs[k].dims, dagInputTensor inputs xs k⟩ : DagVal))).map Prod.fst).Nodup := by
    rw [bd_array_toList_eq_ofFn inputs, List.map_ofFn] at hIdNd
    simpa only [List.map_ofFn, Function.comp_def, Fin.getElem_fin] using hIdNd
  let idx : Fin inputs.size := ⟨i, hiArr⟩
  have hEqIdx : inputs[idx] = inp := hEqI
  have hStI : inputs[idx].staticData? = some ws := hEqIdx ▸ hWs
  have hDT := dagInputTensor_static_eq xs idx hStI
  have hMemEnv : (inputs[idx].id, (⟨inputs[idx].dims, dagInputTensor inputs xs idx⟩ : DagVal)) ∈
      List.ofFn fun k : Fin inputs.size => (inputs[k].id, (⟨inputs[k].dims, dagInputTensor inputs xs k⟩ : DagVal)) :=
    List.mem_ofFn.mpr ⟨idx, rfl⟩
  rw [hDT] at hMemEnv
  have hPairEq : (inputs[idx].id, (⟨inputs[idx].dims, wordsToTensor inputs[idx].dims ws⟩ : DagVal)) =
      (inp.id, (⟨inp.dims, wordsToTensor inp.dims ws⟩ : DagVal)) := by
    rw [hEqIdx]
  rw [hPairEq] at hMemEnv
  exact lookupDagVal_of_mem_nodup hEnvNd hMemEnv

theorem lookupDagVal_ofFn_runtime
    {inputs : Array DagAneInput}
    (xs : (i : Fin (runtimeDagInputs inputs).size) → Tensor UInt16 (runtimeDagInputs inputs)[i].dims)
    (hIdNd : (inputs.toList.map (·.id)).Nodup)
    (hOrd : runtimeBeforeStatic inputs.toList = true)
    (j : Fin (runtimeDagInputs inputs).size) :
    lookupDagVal
      (List.ofFn fun k : Fin inputs.size => (inputs[k].id, (⟨inputs[k].dims, dagInputTensor inputs xs k⟩ : DagVal)))
      (runtimeDagInputs inputs)[j].id = some ⟨(runtimeDagInputs inputs)[j].dims, xs j⟩ := by
  have hEnvNd : ((List.ofFn fun k : Fin inputs.size =>
      (inputs[k].id, (⟨inputs[k].dims, dagInputTensor inputs xs k⟩ : DagVal))).map Prod.fst).Nodup := by
    rw [bd_array_toList_eq_ofFn inputs, List.map_ofFn] at hIdNd
    simpa only [List.map_ofFn, Function.comp_def, Fin.getElem_fin] using hIdNd
  obtain ⟨hjLt, hInEq, hSigEq⟩ := dagInputTensor_runtime_eq xs hOrd j
  let idx : Fin inputs.size := ⟨j.val, hjLt⟩
  have hMemEnv : (inputs[idx].id, (⟨inputs[idx].dims, dagInputTensor inputs xs idx⟩ : DagVal)) ∈
      List.ofFn fun k : Fin inputs.size => (inputs[k].id, (⟨inputs[k].dims, dagInputTensor inputs xs k⟩ : DagVal)) :=
    List.mem_ofFn.mpr ⟨idx, rfl⟩
  have hPairEq : (inputs[idx].id, (⟨inputs[idx].dims, dagInputTensor inputs xs idx⟩ : DagVal)) =
      ((runtimeDagInputs inputs)[j].id, (⟨(runtimeDagInputs inputs)[j].dims, xs j⟩ : DagVal)) := by
    have hId : inputs[idx].id = (runtimeDagInputs inputs)[j].id := congrArg DagAneInput.id hInEq
    exact Prod.ext hId hSigEq
  rw [hPairEq] at hMemEnv
  exact lookupDagVal_of_mem_nodup hEnvNd hMemEnv

theorem array_eq_push_getElem_lt {α : Type} {s a : Array α} {x : α}
    (hEq : s = a.push x) {k : Nat} (hk : k < a.size) (hks : k < s.size) :
    s[k]'hks = a[k]'hk := by
  subst hEq; exact Array.getElem_push_lt hk

theorem array_eq_push_getElem_end {α : Type} {s a : Array α} {x : α}
    (hEq : s = a.push x) {k : Nat} (hk : k = a.size) (hks : k < s.size) :
    s[k]'hks = x := by
  subst hEq; subst hk; exact Array.getElem_push_eq (xs := a)

theorem packStaticConstSurface_size (l : List DagAneInput) :
    (packStaticConstSurface l).size =
      surfSpan (packedConstSurfDims (layoutStaticSlots l).2) / 2 := by
  unfold packStaticConstSurface decodeBytesToSurface encodeStaticConstSurfaceBytes
  simp only [ByteArray.size, Array.size_ofFn]

theorem array_getElem_of_toList_getElem? {α : Type} {a : Array α} {k : Nat} {x : α}
    (hk : k < a.size) (h : a.toList[k]? = some x) : a[k]'hk = x := by
  have hLt : k < a.toList.length := by rw [Array.length_toList]; exact hk
  rw [List.getElem?_eq_getElem hLt, Option.some.injEq] at h
  exact h

theorem readBuf_inputSurf_of_mem {inSurfs : Array ValidatedSurface}
    {surfs : Array (Surface UInt16)} {outs : Array (ValidatedSurface × Surface UInt16)}
    {s : ValidatedSurface} {v : Surface UInt16}
    (hNd : (inSurfs.toList.map (·.sect.addr)).Nodup)
    (hMem : (s, v) ∈ inSurfs.toList.zip surfs.toList) :
    ProgState.readBuf { inputs := inSurfs.zip surfs, outputs := outs, l2 := #[], scratch := #[] }
      (.inputSurf s.sect.addr s.span.toNat) = .ok v := by
  dsimp only [ProgState.readBuf]
  rw [← Array.find?_toList, Array.toList_zip,
    find_zip_nodup (f := fun s : ValidatedSurface => s.sect.addr) hNd hMem]

theorem liveStateMatch_staticSlots
    {inputs : Array DagAneInput} {constSurf : ValidatedSurface}
    {stLoc : LiveLocMap} {st0 : ProgState}
    (xs : (i : Fin (runtimeDagInputs inputs).size) → Tensor UInt16 (runtimeDagInputs inputs)[i].dims)
    (hIdNd : (inputs.toList.map (·.id)).Nodup)
    (hInPos : ∀ inp ∈ inputs.toList, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w)
    (hConstSpan : constSurf.span.toNat =
      surfSpan (packedConstSurfDims (layoutStaticSlots (inputs.toList.filter (·.isStatic))).2))
    (hStLoc : initStaticDagLoc constSurf
      (layoutStaticSlots (inputs.toList.filter (·.isStatic))).1
      (inputs.toList.filter (·.isStatic)) = .ok stLoc)
    (hReadConst : ProgState.readBuf st0 (.inputSurf constSurf.sect.addr constSurf.span.toNat) =
      .ok (packStaticConstSurface (staticDagInputs inputs).toList)) :
    ∀ v reg d normed, (v, reg, d, normed) ∈ stLoc →
      RegionValid reg d ∧ ∃ t : Tensor UInt16 d,
        lookupDagVal
          (List.ofFn fun i : Fin inputs.size => (inputs[i].id, (⟨inputs[i].dims, dagInputTensor inputs xs i⟩ : DagVal)))
          v = some ⟨d, t⟩ ∧
        RegionMatches st0 reg d t ∧
        (normed = true → TensorNormed d t) := by
  have hStList : (staticDagInputs inputs).toList = inputs.toList.filter (·.isStatic) := by
    simp only [staticDagInputs, Array.toList_filter]
  have hLocSt := initStaticDagLoc_props hStLoc
  intro v reg d normed hmSt
  obtain ⟨inp, ws, inp', off, hInpSt, hid, hd, hWs, hFind, hOff64, hBound, rfl, rfl⟩ :=
    hLocSt v reg d normed hmSt
  have hInpMem : inp ∈ inputs.toList := (List.mem_filter.mp hInpSt).1
  obtain ⟨i, hiLt, hInpEq⟩ := List.mem_iff_getElem.mp hInpMem
  have hPosI := hInPos inp hInpMem
  have hStNd : ((inputs.toList.filter (·.isStatic)).map (·.id)).Nodup :=
    hIdNd.sublist (List.filter_sublist.map _)
  have hSlotsNd : (((layoutStaticSlots (inputs.toList.filter (·.isStatic))).1.map Prod.fst).map (·.id)).Nodup := by
    unfold layoutStaticSlots
    rw [layoutStaticSlotsAux_map_fst]
    exact nodup_map_id_sortStaticByAlign hStNd
  have hFindSome := List.find?_some hFind
  dsimp only at hFindSome
  have hSlotFindMem : (inp', off) ∈ (layoutStaticSlots (inputs.toList.filter (·.isStatic))).1 ∧
      (inp'.id == inp.id) = true := ⟨List.mem_of_find?_eq_some hFind, hFindSome⟩
  have hInp'Eq : inp' = inp := by
    have hMemSort : inp ∈ sortStaticByAlign (inputs.toList.filter (·.isStatic)) :=
      mem_sortStaticByAlign.mpr hInpSt
    have hMemFst : inp ∈ (layoutStaticSlots (inputs.toList.filter (·.isStatic))).1.map Prod.fst := by
      unfold layoutStaticSlots; rw [layoutStaticSlotsAux_map_fst]; exact hMemSort
    have hMemFst' : inp' ∈ (layoutStaticSlots (inputs.toList.filter (·.isStatic))).1.map Prod.fst :=
      List.mem_map.mpr ⟨(inp', off), hSlotFindMem.1, rfl⟩
    have hIdEq : inp'.id = inp.id := beq_iff_eq.mp hSlotFindMem.2
    have hUniq : ∀ {l : List DagAneInput} {a b : DagAneInput},
        (l.map (·.id)).Nodup → a ∈ l → b ∈ l → a.id = b.id → a = b := by
      intro l; induction l with
      | nil => intro _ _ _ ha; cases ha
      | cons x xs ih =>
        intro a b hnd ha hb heq
        rcases List.nodup_cons.mp hnd with ⟨hxNot, hxsNd⟩
        rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exact absurd (List.mem_map.mpr ⟨b, hb', heq.symm⟩) hxNot
        · exact absurd (List.mem_map.mpr ⟨a, ha', heq⟩) hxNot
        · exact ih hxsNd ha' hb' heq
    exact hUniq hSlotsNd hMemFst' hMemFst hIdEq
  have hSlotMem : (inp, off) ∈ (layoutStaticSlots (staticDagInputs inputs).toList).1 := by
    rw [hStList, ← hInp'Eq]; exact hSlotFindMem.1
  have hiArr : i < inputs.size := by rwa [← Array.length_toList]
  have hValLu := lookupDagVal_ofFn_static xs hIdNd hiArr hInpEq hWs
  subst hid; subst hd
  refine ⟨regionValid_canonChw hPosI hOff64, wordsToTensor inp.dims ws, hValLu,
    ⟨packStaticConstSurface (staticDagInputs inputs).toList, hReadConst, fun ch r col => ?_⟩,
    fun hc => tensorNormed_wordsToTensor hc⟩
  have hBound' : off + surfSpan inp.dims ≤
      surfSpan (packedConstSurfDims (layoutStaticSlots (staticDagInputs inputs).toList).2) := by
    rw [hStList, ← hConstSpan]; exact hBound
  exact packStaticConstSurface_getD_slot hSlotMem hWs hOff64 hBound' ch r col

end Vane.Proofs
