module

import all Vane.Backend.ValidateDag
import Vane.Proofs.ProofHelpers
import Vane.Proofs.BackendDag.Shared
public import Vane.Backend.ValidateDag
public import Vane.Proofs.BackendDag.Core.MemPort

public section

/-!
# BackendDag `InitState`

Initial input state: static/packed slot layout, `initRuntimeDagLoc_props`, `initStaticDagLoc_props`, `initMultiDagEnv_*`, and `dagInputTensor_*` lemmas.
-/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify
open Vane.Lut Vane.Pe Vane.Pool Vane.IR Vane.Ane Vane.Spec Vane.Spec.Machine
open Vane.Backend.ValidatePe Vane.Backend.ValidateNeAct Vane.Backend.ValidateDag
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 4. Initial Input State and End-to-End Multi-Output DAG Soundness
-- ============================================================================

theorem inputSurfRegion_stridesOk (s : ValidatedSurface) (d : TensorDims) :
    memPortStridesOk (inputSurfRegion s d).port d.c d.h d.w :=
  ⟨rfl, surfRow_dvd_64 d, surfPlane_dvd_64 d, alignUp64_ge _, Nat.le_refl _⟩

theorem surfaceOf_getD_inputPort (d : TensorDims) (t : Tensor UInt16 d)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    (surfaceOf d t).getD
      (({ layout := .chw, base := 0, chanStride := surfPlane d, rowStride := surfRow d } : MemPort).offset
        ch.val r.val col.val / 2) none = some (t ch r col) := by
  have hcol : 2 * col.val < surfRow d :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left col.isLt Nat.two_pos) (alignUp64_ge _)
  have hspEv : surfSpan d % 2 = 0 := mul_mod_zero_of_right (surfPlane_dvd_2 d)
  have hrc : r.val * surfRow d + 2 * col.val < surfPlane d := mul_add_lt_mul r.isLt hcol
  have hAssoc : surfOffset d ch.val r.val col.val = ch.val * surfPlane d + (r.val * surfRow d + 2 * col.val) :=
    Nat.add_assoc _ _ _
  have hlt : surfOffset d ch.val r.val col.val < surfSpan d := hAssoc ▸ mul_add_lt_mul ch.isLt hrc
  have hOffEq : ({ layout := .chw, base := 0, chanStride := surfPlane d, rowStride := surfRow d } : MemPort).offset
      ch.val r.val col.val = surfOffset d ch.val r.val col.val := by
    simp only [MemPort.offset, surfOffset, Nat.zero_add]
  rcases div_mod_linear (a := ch.val) hrc with ⟨hdP, hmP⟩
  rcases div_mod_linear (a := r.val) hcol with ⟨hdR, hmR⟩
  have hdivP : surfOffset d ch.val r.val col.val / surfPlane d = ch.val := hAssoc ▸ hdP
  have hmodP : surfOffset d ch.val r.val col.val % surfPlane d = r.val * surfRow d + 2 * col.val := hAssoc ▸ hmP
  rw [hOffEq, Array.getD_eq_getD_getElem?]
  simp only [surfaceOf, Array.getElem?_ofFn, div2_lt_div2_of_even hspEv hlt, ↓reduceDIte, Option.getD_some,
    two_mul_div_two (surfOffset_even d ch.val r.val col.val), hdivP, hmodP, hdR, hmR,
    ch.isLt, r.isLt, Nat.mul_div_cancel_left col.val Nat.two_pos, col.isLt, and_self]

theorem find_zip_nodup {α β : Type} {f : α → UInt64} :
    ∀ {xs : List α} {ys : List β} {a : α} {b : β},
      (xs.map f).Nodup → (a, b) ∈ xs.zip ys →
      (xs.zip ys).find? (fun p => f p.1 == f a) = some (a, b) := by
  intro xs
  induction xs with
  | nil => intro ys _ _ _ hm; cases hm
  | cons x xs ih =>
    intro ys a b hnd hm
    cases ys with
    | nil => cases hm
    | cons y ys =>
      rcases List.nodup_cons.mp hnd with ⟨hNotMem, hndRest⟩
      rcases List.mem_cons.mp hm with heq | hmRest
      · cases heq; simp only [List.zip_cons_cons, List.find?_cons, beq_self_eq_true]
      · have hne : f x ≠ f a := fun hEq => hNotMem (List.mem_map.mpr ⟨a, (List.of_mem_zip hmRest).1, hEq.symm⟩)
        simp only [List.zip_cons_cons, List.find?_cons, beq_eq_false_iff_ne.mpr hne]
        exact ih hndRest hmRest

private theorem u16_reconstruct_le (w : UInt16) :
    (w &&& 0xff).toUInt8.toUInt16 ||| (((w >>> 8) &&& 0xff).toUInt8.toUInt16 <<< 8) = w := by
  apply UInt16.toNat_inj.mp
  rw [UInt16.toNat_or, UInt16.toNat_shiftLeft]
  have h0 : (w &&& 0xff).toUInt8.toUInt16.toNat = w.toNat % 2 ^ 8 := by
    rw [UInt8.toNat_toUInt16, UInt16.toNat_toUInt8, UInt16.toNat_and]
    change (w.toNat &&& (2 ^ 8 - 1)) % 2 ^ 8 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  have hhiLt : w.toNat >>> 8 < 2 ^ 8 := by
    rw [Nat.shiftRight_eq_div_pow]; have := w.toNat_lt; omega
  have h1 : ((w >>> 8) &&& 0xff).toUInt8.toUInt16.toNat = w.toNat >>> 8 := by
    rw [UInt8.toNat_toUInt16, UInt16.toNat_toUInt8, UInt16.toNat_and, UInt16.toNat_shiftRight]
    change ((w.toNat >>> 8) &&& (2 ^ 8 - 1)) % 2 ^ 8 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod, Nat.mod_eq_of_lt hhiLt]
  have h8 : (8 : UInt16).toNat % 16 = 8 := rfl
  have hShlLt : (w.toNat >>> 8) <<< 8 < 2 ^ 16 := by
    rw [Nat.shiftLeft_eq]; omega
  rw [h0, h1, h8, Nat.mod_eq_of_lt hShlLt]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hi : i < 8
  · have hge : ¬ (8 ≤ i) := by omega
    simp only [hi, decide_true, Bool.true_and, hge, decide_false, Bool.false_and, Bool.or_false]
  · have hge : 8 ≤ i := by omega
    have hadd : 8 + (i - 8) = i := by omega
    simp only [hi, decide_false, Bool.false_and, hge, decide_true, Bool.true_and, Bool.false_or, hadd]

private theorem le_alignUp (n align : Nat) : n ≤ alignUp n align := by
  unfold alignUp
  split
  · exact Nat.le_refl n
  · dsimp only; split
    · exact Nat.le_refl n
    · omega

private theorem runtimeBeforeStatic_all_static :
    ∀ {l : List DagAneInput}, l.all (·.isStatic) = true →
      l.filter (!·.isStatic) = [] ∧ l.filter (·.isStatic) = l
  | [], _ => ⟨rfl, rfl⟩
  | x :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases runtimeBeforeStatic_all_static h.2 with ⟨hf, ht⟩
    rw [List.filter_cons_of_neg (by simp [h.1]), List.filter_cons_of_pos h.1, hf, ht]
    exact ⟨rfl, rfl⟩

private theorem runtimeBeforeStaticAux_true_all_static :
    ∀ {l : List DagAneInput}, runtimeBeforeStaticAux true l = true → l.all (·.isStatic) = true
  | [], _ => rfl
  | x :: xs, h => by
    unfold runtimeBeforeStaticAux at h
    cases hx : x.isStatic with
    | true =>
      simp only [hx, ↓reduceIte] at h
      simp only [List.all_cons, hx, Bool.true_and]
      exact runtimeBeforeStaticAux_true_all_static h
    | false =>
      simp only [hx, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_and] at h

theorem runtimeBeforeStatic_split :
    ∀ {l : List DagAneInput}, runtimeBeforeStatic l = true →
      l = l.filter (!·.isStatic) ++ l.filter (·.isStatic)
  | [], _ => rfl
  | x :: xs, h => by
    unfold runtimeBeforeStatic runtimeBeforeStaticAux at h
    cases hx : x.isStatic with
    | false =>
      have h' : runtimeBeforeStatic xs = true := by
        unfold runtimeBeforeStatic
        simpa only [hx, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and] using h
      rw [List.filter_cons_of_pos (by simp [hx]), List.filter_cons_of_neg (by simp [hx]), List.cons_append]
      exact congrArg (x :: ·) (runtimeBeforeStatic_split h')
    | true =>
      have h' : xs.all (·.isStatic) = true :=
        runtimeBeforeStaticAux_true_all_static (by simpa only [hx, ↓reduceIte] using h)
      rcases runtimeBeforeStatic_all_static h' with ⟨hf, ht⟩
      rw [List.filter_cons_of_neg (by simp [hx]), List.filter_cons_of_pos hx, hf, ht, List.nil_append]

private theorem mem_insertStaticByAlign {x y : DagAneInput} :
    ∀ {ys : List DagAneInput}, y ∈ insertStaticByAlign x ys ↔ y = x ∨ y ∈ ys
  | [] => by simp [insertStaticByAlign]
  | z :: zs => by
    unfold insertStaticByAlign
    split
    · simp only [List.mem_cons]
    · simp only [List.mem_cons, mem_insertStaticByAlign]
      exact ⟨fun h => by rcases h with rfl | rfl | h' <;> simp [*],
             fun h => by rcases h with rfl | rfl | h' <;> simp [*]⟩

theorem mem_sortStaticByAlign {y : DagAneInput} :
    ∀ {xs : List DagAneInput}, y ∈ sortStaticByAlign xs ↔ y ∈ xs
  | [] => by simp [sortStaticByAlign]
  | x :: xs => by
    simp only [sortStaticByAlign, mem_insertStaticByAlign, List.mem_cons, mem_sortStaticByAlign]

private theorem nodup_map_id_insertStaticByAlign {x : DagAneInput} :
    ∀ {ys : List DagAneInput},
      x.id ∉ ys.map (·.id) → (ys.map (·.id)).Nodup →
      ((insertStaticByAlign x ys).map (·.id)).Nodup
  | [], _, _ => List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | z :: zs, hNotMem, hNd => by
    unfold insertStaticByAlign
    split
    · exact List.nodup_cons.mpr ⟨hNotMem, hNd⟩
    · simp only [List.map_cons, List.mem_cons, not_or] at hNotMem
      rcases List.nodup_cons.mp hNd with ⟨hzNot, hzsNd⟩
      refine List.nodup_cons.mpr ⟨fun hMem => ?_, nodup_map_id_insertStaticByAlign hNotMem.2 hzsNd⟩
      rcases List.mem_map.mp hMem with ⟨w, hwMem, hwId⟩
      rcases mem_insertStaticByAlign.mp hwMem with rfl | hwZs
      · exact hNotMem.1 hwId
      · exact hzNot (List.mem_map.mpr ⟨w, hwZs, hwId⟩)

theorem nodup_map_id_sortStaticByAlign :
    ∀ {xs : List DagAneInput}, (xs.map (·.id)).Nodup → ((sortStaticByAlign xs).map (·.id)).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hNd => by
    rcases List.nodup_cons.mp hNd with ⟨hxNot, hxsNd⟩
    refine nodup_map_id_insertStaticByAlign (fun hMem => ?_) (nodup_map_id_sortStaticByAlign hxsNd)
    rcases List.mem_map.mp hMem with ⟨w, hwMem, hwId⟩
    exact hxNot (List.mem_map.mpr ⟨w, mem_sortStaticByAlign.mp hwMem, hwId⟩)

theorem layoutStaticSlotsAux_map_fst (curOff : Nat) :
    ∀ (xs : List DagAneInput), (layoutStaticSlotsAux curOff xs).1.map Prod.fst = xs
  | [] => rfl
  | x :: xs => by
    simp only [layoutStaticSlotsAux, List.map_cons]
    exact congrArg (x :: ·) (layoutStaticSlotsAux_map_fst _ xs)

private theorem layoutStaticSlotsAux_mem_ge :
    ∀ {curOff : Nat} {xs : List DagAneInput} {inp : DagAneInput} {off : Nat},
      (inp, off) ∈ (layoutStaticSlotsAux curOff xs).1 → curOff ≤ off
  | _, [], _, _, hm => by cases hm
  | curOff, x :: xs, inp, off, hm => by
    simp only [layoutStaticSlotsAux, List.mem_cons] at hm
    have hGeX : curOff ≤ alignUp curOff (staticSlotAlign x.dims) := le_alignUp _ _
    rcases hm with heq | hmRest
    · cases heq; exact hGeX
    · have hGeRest := layoutStaticSlotsAux_mem_ge hmRest
      omega

private theorem staticSlotWordAt_none_of_lt {inp : DagAneInput} {slotOff byteOff : Nat}
    (h : slotOff + surfSpan inp.dims ≤ byteOff) :
    staticSlotWordAt inp slotOff byteOff = none := by
  unfold staticSlotWordAt
  cases inp.staticData? with
  | none => rfl
  | some ws =>
    have hF : (slotOff <= byteOff && byteOff < slotOff + surfSpan inp.dims) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hF, Bool.false_eq_true, ↓reduceIte]

private theorem staticSlotsWordAt_of_mem_aux :
    ∀ {curOff : Nat} {xs : List DagAneInput} {inp : DagAneInput} {off byteOff : Nat} {w : UInt16},
      (inp, off) ∈ (layoutStaticSlotsAux curOff xs).1 →
      staticSlotWordAt inp off byteOff = some w →
      staticSlotsWordAt (layoutStaticSlotsAux curOff xs).1 byteOff = w
  | _, [], _, _, _, _, hm, _ => by cases hm
  | curOff, x :: xs, inp, off, byteOff, w, hm, hw => by
    unfold layoutStaticSlotsAux at hm ⊢
    dsimp only at hm ⊢
    simp only [staticSlotsWordAt]
    rcases List.mem_cons.mp hm with heq | hmRest
    · cases heq; rw [hw]
    · have hOffGe : alignUp curOff (staticSlotAlign x.dims) + surfSpan x.dims ≤ off :=
        layoutStaticSlotsAux_mem_ge hmRest
      have hByteGeOff : off ≤ byteOff := by
        unfold staticSlotWordAt at hw
        cases hsd : inp.staticData? with
        | none => rw [hsd] at hw; cases hw
        | some ws =>
          rw [hsd] at hw; dsimp only at hw
          by_cases hB : (off <= byteOff && byteOff < off + surfSpan inp.dims) = true
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hB; exact hB.1
          · simp only [hB] at hw; cases hw
      rw [staticSlotWordAt_none_of_lt (Nat.le_trans hOffGe hByteGeOff)]
      exact staticSlotsWordAt_of_mem_aux hmRest hw

private theorem staticSlotWordAt_surfOffset
    {inp : DagAneInput} {ws : Array UInt16} {slotOff : Nat}
    (hSt : inp.staticData? = some ws)
    (ch : Fin inp.dims.c) (r : Fin inp.dims.h) (col : Fin inp.dims.w) :
    staticSlotWordAt inp slotOff (slotOff + surfOffset inp.dims ch.val r.val col.val) =
      some (wordsToTensor inp.dims ws ch r col) := by
  have hcol : 2 * col.val < surfRow inp.dims :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left col.isLt Nat.two_pos) (alignUp64_ge _)
  have hrc : r.val * surfRow inp.dims + 2 * col.val < surfPlane inp.dims := mul_add_lt_mul r.isLt hcol
  have hAssoc : surfOffset inp.dims ch.val r.val col.val =
      ch.val * surfPlane inp.dims + (r.val * surfRow inp.dims + 2 * col.val) := Nat.add_assoc _ _ _
  have hlt : surfOffset inp.dims ch.val r.val col.val < surfSpan inp.dims :=
    hAssoc ▸ mul_add_lt_mul ch.isLt hrc
  rcases div_mod_linear (a := ch.val) hrc with ⟨hdP, hmP⟩
  rcases div_mod_linear (a := r.val) hcol with ⟨hdR, hmR⟩
  have hdivP : surfOffset inp.dims ch.val r.val col.val / surfPlane inp.dims = ch.val := hAssoc ▸ hdP
  have hmodP : surfOffset inp.dims ch.val r.val col.val % surfPlane inp.dims =
      r.val * surfRow inp.dims + 2 * col.val := hAssoc ▸ hmP
  unfold staticSlotWordAt wordsToTensor
  rw [hSt]
  have hCond : (slotOff <= slotOff + surfOffset inp.dims ch.val r.val col.val &&
      slotOff + surfOffset inp.dims ch.val r.val col.val < slotOff + surfSpan inp.dims) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hCond, ↓reduceIte, Nat.add_sub_cancel_left, hdivP, hmodP, hdR, hmR,
    Nat.mul_div_cancel_left col.val Nat.two_pos, ch.isLt, r.isLt, col.isLt, decide_true, Bool.and_self]

theorem packStaticConstSurface_getD_slot
    {stInps : List DagAneInput} {inp : DagAneInput} {ws : Array UInt16} {slotOff : Nat}
    (hSlotMem : (inp, slotOff) ∈ (layoutStaticSlots stInps).1)
    (hSt : inp.staticData? = some ws)
    (hOff64 : slotOff % 64 = 0)
    (hBound : slotOff + surfSpan inp.dims ≤ surfSpan (packedConstSurfDims (layoutStaticSlots stInps).2))
    (ch : Fin inp.dims.c) (r : Fin inp.dims.h) (col : Fin inp.dims.w) :
    (packStaticConstSurface stInps).getD
      (({ layout := .chw, base := slotOff, chanStride := surfPlane inp.dims, rowStride := surfRow inp.dims } : MemPort).offset
        ch.val r.val col.val / 2) none = some (wordsToTensor inp.dims ws ch r col) := by
  have hcol : 2 * col.val < surfRow inp.dims :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left col.isLt Nat.two_pos) (alignUp64_ge _)
  have hrc : r.val * surfRow inp.dims + 2 * col.val < surfPlane inp.dims := mul_add_lt_mul r.isLt hcol
  have hAssoc : surfOffset inp.dims ch.val r.val col.val =
      ch.val * surfPlane inp.dims + (r.val * surfRow inp.dims + 2 * col.val) := Nat.add_assoc _ _ _
  have hlt : surfOffset inp.dims ch.val r.val col.val < surfSpan inp.dims :=
    hAssoc ▸ mul_add_lt_mul ch.isLt hrc
  have hOffEq : ({ layout := .chw, base := slotOff, chanStride := surfPlane inp.dims, rowStride := surfRow inp.dims } : MemPort).offset
      ch.val r.val col.val = slotOff + surfOffset inp.dims ch.val r.val col.val := by
    simp only [MemPort.offset, surfOffset, Nat.add_assoc]
  have hByteLt : slotOff + surfOffset inp.dims ch.val r.val col.val <
      surfSpan (packedConstSurfDims (layoutStaticSlots stInps).2) := by omega
  have hByteEv : (slotOff + surfOffset inp.dims ch.val r.val col.val) % 2 = 0 := by
    have h1 := surfOffset_even inp.dims ch.val r.val col.val; omega
  have hSpEv : surfSpan (packedConstSurfDims (layoutStaticSlots stInps).2) % 2 = 0 :=
    mul_mod_zero_of_right (surfPlane_dvd_2 _)
  have hIdxLt : (slotOff + surfOffset inp.dims ch.val r.val col.val) / 2 <
      surfSpan (packedConstSurfDims (layoutStaticSlots stInps).2) / 2 :=
    div2_lt_div2_of_even hSpEv hByteLt
  have hWordEq : staticSlotsWordAt (layoutStaticSlots stInps).1
      (slotOff + surfOffset inp.dims ch.val r.val col.val) =
      wordsToTensor inp.dims ws ch r col :=
    staticSlotsWordAt_of_mem_aux hSlotMem (staticSlotWordAt_surfOffset hSt ch r col)
  rw [hOffEq, Array.getD_eq_getD_getElem?]
  unfold packStaticConstSurface decodeBytesToSurface encodeStaticConstSurfaceBytes
  simp only [ByteArray.size, Array.size_ofFn, Array.getElem?_ofFn, hIdxLt, ↓reduceDIte,
    Option.getD_some]
  have hLoLt : 2 * ((slotOff + surfOffset inp.dims ch.val r.val col.val) / 2) <
      (Array.ofFn (n := surfSpan (packedConstSurfDims (layoutStaticSlots stInps).2)) fun i =>
        let w := staticSlotsWordAt (layoutStaticSlots stInps).1 ((i.val / 2) * 2)
        if i.val % 2 == 0 then (w &&& 0xff).toUInt8 else ((w >>> 8) &&& 0xff).toUInt8).size := by
    rw [Array.size_ofFn]; omega
  have hHiLt : 2 * ((slotOff + surfOffset inp.dims ch.val r.val col.val) / 2) + 1 <
      (Array.ofFn (n := surfSpan (packedConstSurfDims (layoutStaticSlots stInps).2)) fun i =>
        let w := staticSlotsWordAt (layoutStaticSlots stInps).1 ((i.val / 2) * 2)
        if i.val % 2 == 0 then (w &&& 0xff).toUInt8 else ((w >>> 8) &&& 0xff).toUInt8).size := by
    rw [Array.size_ofFn]; omega
  change some (((Array.ofFn (n := surfSpan (packedConstSurfDims (layoutStaticSlots stInps).2)) fun i =>
      let w := staticSlotsWordAt (layoutStaticSlots stInps).1 ((i.val / 2) * 2)
      if i.val % 2 == 0 then (w &&& 0xff).toUInt8 else ((w >>> 8) &&& 0xff).toUInt8)[2 * ((slotOff + surfOffset inp.dims ch.val r.val col.val) / 2)]'hLoLt).toUInt16 |||
    (((Array.ofFn (n := surfSpan (packedConstSurfDims (layoutStaticSlots stInps).2)) fun i =>
      let w := staticSlotsWordAt (layoutStaticSlots stInps).1 ((i.val / 2) * 2)
      if i.val % 2 == 0 then (w &&& 0xff).toUInt8 else ((w >>> 8) &&& 0xff).toUInt8)[2 * ((slotOff + surfOffset inp.dims ch.val r.val col.val) / 2) + 1]'hHiLt).toUInt16 <<< 8)) =
    some (wordsToTensor inp.dims ws ch r col)
  simp only [Array.getElem_ofFn]
  have hDiv0 : (2 * ((slotOff + surfOffset inp.dims ch.val r.val col.val) / 2)) / 2 * 2 =
      slotOff + surfOffset inp.dims ch.val r.val col.val := by omega
  have hDiv1 : (2 * ((slotOff + surfOffset inp.dims ch.val r.val col.val) / 2) + 1) / 2 * 2 =
      slotOff + surfOffset inp.dims ch.val r.val col.val := by omega
  have hMod0 : (2 * ((slotOff + surfOffset inp.dims ch.val r.val col.val) / 2)) % 2 = 0 := by omega
  have hMod1 : (2 * ((slotOff + surfOffset inp.dims ch.val r.val col.val) / 2) + 1) % 2 = 1 := by omega
  simp only [hDiv0, hDiv1, hMod0, hMod1, beq_self_eq_true, ↓reduceIte,
    show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true]
  rw [u16_reconstruct_le, hWordEq]

theorem tensorNormed_wordsToTensor {d : TensorDims} {ws : Array UInt16}
    (hNorm : staticWordsNeNorm (some ws) = true) :
    TensorNormed d (wordsToTensor d ws) := by
  intro ch r col
  unfold wordsToTensor
  simp only [staticWordsNeNorm, Array.all_eq_true, beq_iff_eq] at hNorm
  rw [Array.getD_eq_getD_getElem?]
  cases h : ws[ch.val * (d.h * d.w) + r.val * d.w + col.val]? with
  | none => rfl
  | some w =>
    simp only [Option.getD_some]
    have hLt : ch.val * (d.h * d.w) + r.val * d.w + col.val < ws.size := by
      cases Nat.lt_or_ge (ch.val * (d.h * d.w) + r.val * d.w + col.val) ws.size with
      | inl hlt => exact hlt
      | inr hge => rw [Array.getElem?_eq_none hge] at h; cases h
    have hw := hNorm _ hLt
    rw [Array.getElem?_eq_getElem hLt, Option.some.injEq] at h
    exact h ▸ hw

theorem initRuntimeDagLoc_props {inputsNormed : Bool} :
    ∀ {ss : List ValidatedSurface} {inps : List DagAneInput} {loc0 : LiveLocMap},
      initRuntimeDagLoc inputsNormed ss inps = .ok loc0 →
      ss.length = inps.length ∧
      (∀ (s : ValidatedSurface) (inp : DagAneInput), (s, inp) ∈ ss.zip inps →
        s.span.toNat = surfSpan inp.dims ∧ inp.staticData? = none) ∧
      (∀ v reg d normed, (v, reg, d, normed) ∈ loc0 →
        ∃ s, (s, { id := v, dims := d, staticData? := none : DagAneInput }) ∈ ss.zip inps ∧
          reg = inputSurfRegion s d ∧ normed = inputsNormed) := by
  intro ss
  induction ss with
  | nil =>
    intro inps loc0 h
    cases inps with
    | cons _ _ => cases h
    | nil => cases h; exact ⟨rfl, fun _ _ hm => (by cases hm), fun _ _ _ _ hm => (by cases hm)⟩
  | cons s ss ih =>
    intro inps loc0 h
    cases inps with
    | nil => cases h
    | cons inp inps =>
      unfold initRuntimeDagLoc at h
      refine eguard h fun hNoneB h1 => eguardBeq h1 fun hSpan h2 => bd_ebind h2 fun rest hRest hPure => ?_
      cases hPure; clear h h1 h2
      have hNone : inp.staticData? = none := Option.isNone_iff_eq_none.mp hNoneB
      rcases ih hRest with ⟨hLenRest, hSpRest, hLocRest⟩
      refine ⟨by simp only [List.length_cons, hLenRest], fun s' inp' hm => ?_, fun v reg d normed hm => ?_⟩
      · rcases List.mem_cons.mp hm with heq | hm'
        · cases heq; exact ⟨hSpan, hNone⟩
        · exact hSpRest s' inp' hm'
      · rcases List.mem_cons.mp hm with heq | hm'
        · cases heq
          have hInpEq : inp = { id := inp.id, dims := inp.dims, staticData? := none : DagAneInput } := by
            cases inp; simp only at hNone; subst hNone; rfl
          exact ⟨s, hInpEq ▸ List.mem_cons_self .., rfl, rfl⟩
        · obtain ⟨s', hm', hr', hn'⟩ := hLocRest v reg d normed hm'
          exact ⟨s', List.mem_cons_of_mem _ hm', hr', hn'⟩

theorem initStaticDagLoc_props {constSurf : ValidatedSurface} {slots : List (DagAneInput × Nat)} :
    ∀ {inps : List DagAneInput} {loc0 : LiveLocMap},
      initStaticDagLoc constSurf slots inps = .ok loc0 →
      ∀ v reg d normed, (v, reg, d, normed) ∈ loc0 →
        ∃ inp ws inp' off,
          inp ∈ inps ∧ inp.id = v ∧ inp.dims = d ∧ inp.staticData? = some ws ∧
          slots.find? (fun p => p.1.id == inp.id) = some (inp', off) ∧
          off % 64 = 0 ∧ off + surfSpan d ≤ constSurf.span.toNat ∧
          reg = inputSurfRegionAt constSurf d off ∧ normed = staticWordsNeNorm (some ws) := by
  intro inps
  induction inps with
  | nil => intro _ h; cases h; intro _ _ _ _ hm; cases hm
  | cons inp inps ih =>
    intro loc0 h
    unfold initStaticDagLoc at h
    refine eguard h fun hSomeB h1 => ereqSome h1 fun pair hFind h2 => ?_
    rcases pair with ⟨inp', off⟩
    refine eguard h2 fun hSlotOk h3 => bd_ebind h3 fun rest hRest hPure => ?_
    cases hPure; clear h h1 h2 h3
    obtain ⟨ws, hWs⟩ := Option.isSome_iff_exists.mp hSomeB
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hSlotOk
    intro v reg d normed hm
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq
      exact ⟨inp, ws, inp', off, List.mem_cons_self .., rfl, rfl, hWs, hFind,
        hSlotOk.1.1, hSlotOk.2, rfl, by rw [hWs]⟩
    · obtain ⟨inp0, ws0, inp0', off0, hm0, hid0, hd0, hws0, hf0, h64, hbnd, hreg, hnorm⟩ :=
        ih hRest v reg d normed hm'
      exact ⟨inp0, ws0, inp0', off0, List.mem_cons_of_mem _ hm0, hid0, hd0, hws0, hf0, h64, hbnd, hreg, hnorm⟩

end Vane.Proofs
