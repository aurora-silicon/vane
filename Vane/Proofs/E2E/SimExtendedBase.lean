module

public import Vane.Frontend.Lower
import Vane.Proofs.E2E.SimHelpers
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers

public section

/-!
# Extended ONNX → CoreIR Simulation Base Lemmas (`Vane.Proofs.E2E.SimExtendedBase`)

1. FP16 byte/word round-trip (`f16WordsToBytes_size`, `f16BytesToWords_f16WordsToBytes`)
   and init-spec filter lemmas (`lookupOnnxInitSpec_filter_name`, `lookupOnnxInitSpec_append`).
2. `evalOnnxGraph_of_extended`: proves that whenever `evalOnnxGraphExtended` succeeds,
   `evalOnnxGraph` returns the exact same output surfaces.
3. `restrictOnnxValEnv` and `evalOnnxNode_env_lift`: lifts any single-node `evalOnnxNode`
   result evaluated on a restricted `env` and filtered `fp16Inits` directly to the full
   `OnnxEvalState`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Proofs.ProofHelpers

theorem except_ite_throw_any {ε α β : Type} {c : Bool} {e : ε}
    {k1 : α → Except ε β} {k2 : Except ε β} {r : β}
    (h : (if c = true then (throw e >>= k1) else k2) = .ok r) :
    c = false ∧ k2 = .ok r := by
  cases c with | true => cases h | false => exact ⟨rfl, h⟩

theorem except_ite_prop_throw_any {ε α β : Type} {p : Prop} [Decidable p] {e : ε}
    {k1 : α → Except ε β} {k2 : Except ε β} {r : β}
    (h : (if p then (throw e >>= k1) else k2) = .ok r) :
    ¬ p ∧ k2 = .ok r := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h; cases h
  · simp only [hp, ↓reduceIte] at h; exact ⟨hp, h⟩

theorem except_ite_throw_err_any {ε β : Type} {c : Bool} {e : ε}
    {k2 : Except ε β} {r : β}
    (h : (if c = true then throw e else k2) = .ok r) :
    c = false ∧ k2 = .ok r := by
  cases c with | true => cases h | false => exact ⟨rfl, h⟩

theorem except_ite_prop_throw_err_any {ε β : Type} {p : Prop} [Decidable p] {e : ε}
    {k2 : Except ε β} {r : β}
    (h : (if p then throw e else k2) = .ok r) :
    ¬ p ∧ k2 = .ok r := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h; cases h
  · simp only [hp, ↓reduceIte] at h; exact ⟨hp, h⟩

theorem except_ite_cases {α : Type} {c : Bool} {t e : Except String α} {r : α}
    (h : (if c = true then t else e) = .ok r) :
    (c = true ∧ t = .ok r) ∨ (c = false ∧ e = .ok r) := by
  cases hc : c
  · right; exact ⟨rfl, by simpa [hc] using h⟩
  · left; exact ⟨rfl, by simpa [hc] using h⟩

theorem except_bind_pure {ε α β : Type} (x : α) (f : α → Except ε β) :
    (pure x >>= f) = f x := rfl

@[simp] theorem except_bind_ok_eq {ε α β : Type} (x : α) (f : α → Except ε β) :
    (Except.ok x >>= f) = f x := rfl

private theorem split_slice_args_eq (l : List Nat) (ax val : Nat) :
    l.toArray.set! ax val = (l.set ax val).toArray := by
  apply Array.ext
  · simp [Array.set!_eq_setIfInBounds]
  · intro i hi1 hi2
    simp only [Array.set!_eq_setIfInBounds, List.getElem_toArray, List.getElem_set]
    by_cases hEq : ax = i
    · subst hEq; simp
    · simp [hEq]

-- ============================================================================
-- 1. FP16 byte/word round-trip & init-spec filter lemmas
-- ============================================================================

private theorem u16_lo_hi_reconstruct (w : UInt16) :
    ((w &&& 0xff).toUInt8.toUInt16 ||| (((w >>> 8) &&& 0xff).toUInt8.toUInt16 <<< 8)) = w := by
  have hMask8 : ∀ k : Fin 8, (255#8)[k.val] = true := by decide
  have hMask16 : ∀ k : Fin 8, (255#16)[k.val] = true := by decide
  apply UInt16.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft, UInt8.toBitVec_toUInt16,
    UInt16.toBitVec_toUInt8, UInt16.toBitVec_and, UInt16.toBitVec_shiftRight,
    BitVec.getElem_or, BitVec.getElem_setWidth, UInt16.toBitVec_ofNat]
  by_cases hLt8 : i < 8
  · have hm := hMask8 ⟨i, hLt8⟩
    simp [hLt8, hm]
    exact BitVec.getLsbD_eq_getElem hi
  · have hSub : i - 8 < 8 := by omega
    have hAdd : 8 + (i - 8) = i := by omega
    have hm := hMask16 ⟨i - 8, hSub⟩
    simp [hLt8, hSub, hm, hAdd]
    exact BitVec.getLsbD_eq_getElem hi

private theorem f16WordsToBytesAux_size (words : Array UInt16) (idx rem : Nat) (acc : ByteArray) :
    (f16WordsToBytesAux words idx rem acc).size = acc.size + 2 * rem := by
  induction rem generalizing idx acc with
  | zero => simp [f16WordsToBytesAux]
  | succ k ih =>
    unfold f16WordsToBytesAux
    rw [ih]
    simp [ByteArray.size_push]
    omega

theorem f16WordsToBytes_size (words : Array UInt16) :
    (f16WordsToBytes words).size = 2 * words.size := by
  unfold f16WordsToBytes
  rw [f16WordsToBytesAux_size]
  simp

private theorem byteArray_getElem_push_lt (bs : ByteArray) (b : UInt8) {i : Nat}
    (hi : i < bs.size) :
    (bs.push b)[i]'(by simp [ByteArray.size_push]; omega) = bs[i]'hi := by
  cases bs with
  | mk data =>
    exact Array.getElem_push_lt hi

private theorem byteArray_getElem_push_eq (bs : ByteArray) (b : UInt8) :
    (bs.push b)[bs.size]'(by simp [ByteArray.size_push]) = b := by
  cases bs with
  | mk data =>
    exact Array.getElem_push_eq

private theorem f16WordsToBytesAux_get_lo_hi (words : Array UInt16) (idx rem : Nat) (acc : ByteArray) :
    (∀ (k : Nat) (hk : k < acc.size),
      (f16WordsToBytesAux words idx rem acc)[k]'(by rw [f16WordsToBytesAux_size]; omega) = acc[k]'hk) ∧
    (∀ (j : Nat) (hj : j < rem),
      (f16WordsToBytesAux words idx rem acc)[acc.size + 2 * j]'(by rw [f16WordsToBytesAux_size]; omega) =
        ((words.getD (idx + j) 0) &&& 0xff).toUInt8 ∧
      (f16WordsToBytesAux words idx rem acc)[acc.size + 2 * j + 1]'(by rw [f16WordsToBytesAux_size]; omega) =
        (((words.getD (idx + j) 0) >>> 8) &&& 0xff).toUInt8) := by
  induction rem generalizing idx acc with
  | zero =>
    exact ⟨fun _ _ => rfl, fun _ hj => by cases hj⟩
  | succ r ih =>
    let w := words.getD idx 0
    let lo : UInt8 := (w &&& 0xff).toUInt8
    let hi : UInt8 := ((w >>> 8) &&& 0xff).toUInt8
    let acc1 := (acc.push lo).push hi
    have hSz1 : acc1.size = acc.size + 2 := by simp [acc1, ByteArray.size_push]
    obtain ⟨hPres, hRest⟩ := ih (idx + 1) acc1
    have hUnf : f16WordsToBytesAux words idx (r + 1) acc =
        f16WordsToBytesAux words (idx + 1) r acc1 := rfl
    constructor
    · intro k hk
      have hk1 : k < acc1.size := by omega
      have hStep : (f16WordsToBytesAux words idx (r + 1) acc)[k]'(by rw [f16WordsToBytesAux_size]; omega) =
          (f16WordsToBytesAux words (idx + 1) r acc1)[k]'(by rw [f16WordsToBytesAux_size]; omega) := rfl
      rw [hStep, hPres k hk1]
      have hStep1 : acc1[k]'hk1 = (acc.push lo)[k]'(by simp [ByteArray.size_push]; omega) :=
        byteArray_getElem_push_lt (acc.push lo) hi (by simp [ByteArray.size_push]; omega)
      rw [hStep1]
      exact byteArray_getElem_push_lt acc lo hk
    · intro j hj
      cases j with
      | zero =>
        have hK0 : acc.size + 2 * 0 < acc1.size := by omega
        have hK1 : acc.size + 2 * 0 + 1 < acc1.size := by omega
        constructor
        · have hStep : (f16WordsToBytesAux words idx (r + 1) acc)[acc.size + 2 * 0]'(by rw [f16WordsToBytesAux_size]; omega) =
              (f16WordsToBytesAux words (idx + 1) r acc1)[acc.size + 2 * 0]'(by rw [f16WordsToBytesAux_size]; omega) := rfl
          rw [hStep, hPres _ hK0]
          have hS1 : acc1[acc.size + 2 * 0]'hK0 =
              (acc.push lo)[acc.size]'(by simp [ByteArray.size_push]) := by
            simpa [Nat.mul_zero, Nat.add_zero] using
              byteArray_getElem_push_lt (acc.push lo) hi (by simp [ByteArray.size_push])
          rw [hS1, byteArray_getElem_push_eq]
          simp [lo, w]
        · have hStep : (f16WordsToBytesAux words idx (r + 1) acc)[acc.size + 2 * 0 + 1]'(by rw [f16WordsToBytesAux_size]; omega) =
              (f16WordsToBytesAux words (idx + 1) r acc1)[acc.size + 2 * 0 + 1]'(by rw [f16WordsToBytesAux_size]; omega) := rfl
          rw [hStep, hPres _ hK1]
          have hIdx : acc.size + 2 * 0 + 1 = (acc.push lo).size := by simp [ByteArray.size_push]
          have hS2 : acc1[acc.size + 2 * 0 + 1]'hK1 = hi := by
            simp only [acc1, hIdx]
            exact byteArray_getElem_push_eq (acc.push lo) hi
          rw [hS2]
          simp [hi, w]
      | succ j' =>
        have hj' : j' < r := Nat.lt_of_succ_lt_succ hj
        obtain ⟨hL, hH⟩ := hRest j' hj'
        have hEq0 : acc.size + 2 * (j' + 1) = acc1.size + 2 * j' := by omega
        have hEq1 : acc.size + 2 * (j' + 1) + 1 = acc1.size + 2 * j' + 1 := by omega
        have hIdx : idx + 1 + j' = idx + (j' + 1) := by omega
        constructor
        · have hS : (f16WordsToBytesAux words idx (r + 1) acc)[acc.size + 2 * (j' + 1)]'(by rw [f16WordsToBytesAux_size]; omega) =
              (f16WordsToBytesAux words (idx + 1) r acc1)[acc1.size + 2 * j']'(by rw [f16WordsToBytesAux_size]; omega) := by
            have hA : (f16WordsToBytesAux words idx (r + 1) acc)[acc.size + 2 * (j' + 1)]'(by rw [f16WordsToBytesAux_size]; omega) =
                (f16WordsToBytesAux words (idx + 1) r acc1)[acc.size + 2 * (j' + 1)]'(by rw [f16WordsToBytesAux_size]; omega) := rfl
            rw [hA]; congr 1
          rw [hS, hL, hIdx]
        · have hS : (f16WordsToBytesAux words idx (r + 1) acc)[acc.size + 2 * (j' + 1) + 1]'(by rw [f16WordsToBytesAux_size]; omega) =
              (f16WordsToBytesAux words (idx + 1) r acc1)[acc1.size + 2 * j' + 1]'(by rw [f16WordsToBytesAux_size]; omega) := by
            have hA : (f16WordsToBytesAux words idx (r + 1) acc)[acc.size + 2 * (j' + 1) + 1]'(by rw [f16WordsToBytesAux_size]; omega) =
                (f16WordsToBytesAux words (idx + 1) r acc1)[acc.size + 2 * (j' + 1) + 1]'(by rw [f16WordsToBytesAux_size]; omega) := rfl
            rw [hA]; congr 1
          rw [hS, hH, hIdx]

theorem f16BytesToWords_f16WordsToBytes (words : Array UInt16) :
    f16BytesToWords (f16WordsToBytes words) = words := by
  apply Array.ext
  · simp [f16BytesToWords, f16WordsToBytes_size]
  · intro i hi1 hi2
    have hi : i < words.size := hi2
    have hSz : (f16WordsToBytes words).size = 2 * words.size := f16WordsToBytes_size words
    simp only [f16BytesToWords, Array.getElem_ofFn]
    have hGet := (f16WordsToBytesAux_get_lo_hi words 0 words.size ByteArray.empty).2 i hi
    simp only [ByteArray.size_empty, Nat.zero_add] at hGet
    have hD : words.getD i 0 = words[i]'hi := by simp [Array.getD, hi]
    have hLo : (f16WordsToBytes words)[2 * i]'(by omega) = (words[i]'hi &&& 0xff).toUInt8 := by
      simpa [f16WordsToBytes, hD] using hGet.1
    have hHi : (f16WordsToBytes words)[2 * i + 1]'(by omega) = ((words[i]'hi >>> 8) &&& 0xff).toUInt8 := by
      simpa [f16WordsToBytes, hD] using hGet.2
    rw [hLo, hHi]
    exact u16_lo_hi_reconstruct (words[i]'hi)

theorem lookupOnnxInitSpec_filter_name (inits : List OnnxInitSpec) (p : String → Bool) (nm : String) :
    lookupOnnxInitSpec (inits.filter (fun s => p s.name)) nm =
      if p nm then lookupOnnxInitSpec inits nm else none := by
  induction inits with
  | nil => simp [lookupOnnxInitSpec]
  | cons s rest ih =>
    by_cases hp : p s.name = true
    · simp only [List.filter_cons, hp, ↓reduceIte, lookupOnnxInitSpec]
      by_cases hEq : (s.name == nm) = true
      · have hNm : s.name = nm := beq_iff_eq.mp hEq
        subst hNm
        simp [hp]
      · have hNe : (s.name == nm) = false := Bool.eq_false_iff.mpr hEq
        simp [hNe, ih]
    · have hpF : p s.name = false := Bool.eq_false_iff.mpr hp
      simp only [List.filter_cons, hpF, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases hEq : (s.name == nm) = true
      · have hNm : s.name = nm := beq_iff_eq.mp hEq
        subst hNm
        simp [hpF]
      · have hNe : (s.name == nm) = false := Bool.eq_false_iff.mpr hEq
        simp [lookupOnnxInitSpec, hNe]

theorem lookupOnnxInitSpec_append (a b : List OnnxInitSpec) (nm : String) :
    lookupOnnxInitSpec (a ++ b) nm =
      match lookupOnnxInitSpec a nm with
      | some sp => some sp
      | none => lookupOnnxInitSpec b nm := by
  induction a with
  | nil => rfl
  | cons s rest ih =>
    by_cases h : (s.name == nm) = true
    · simp only [List.cons_append, lookupOnnxInitSpec, h, ↓reduceIte]
    · simp only [List.cons_append, lookupOnnxInitSpec, Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]
      exact ih

-- ============================================================================
-- 2. Initializer extraction properties & `evalOnnxGraph_of_extended`
-- ============================================================================

private theorem extractOnnxAllInitSpecsWithF32Aux_props
    (ts : List OnnxTensor) (seen : List String)
    {fp16 : List OnnxInitSpec} {i64 : OnnxInt64InitMap}
    {q : OnnxQuantInitMap} {f32 : OnnxF32InitMap}
    (hOk : extractOnnxAllInitSpecsWithF32Aux ts seen = .ok (fp16, i64, q, f32)) :
    (fp16.map (·.name)).Nodup ∧
    (∀ nm, nm ∈ seen → nm ∉ fp16.map (·.name) ∧ nm ∉ i64.map (·.1) ∧
      nm ∉ q.map (·.1) ∧ nm ∉ f32.map (·.1)) ∧
    (∀ nm, nm ∈ fp16.map (·.name) → nm ∉ i64.map (·.1)) := by
  induction ts generalizing seen fp16 i64 q f32 with
  | nil =>
    cases hOk
    exact ⟨List.nodup_nil, fun _ _ => ⟨by simp, by simp, by simp, by simp⟩, fun _ h => by cases h⟩
  | cons t rest ih =>
    unfold extractOnnxAllInitSpecsWithF32Aux at hOk
    by_cases h16 : (t.dataType == onnxFloat16) = true
    · simp only [h16, ↓reduceIte] at hOk
      ((try dsimp only at hOk); obtain ⟨spec, _, h1⟩ := except_bind_ok hOk)
      ((try dsimp only at h1); obtain ⟨hNotSeen, h2⟩ := except_ite_throw_any h1)
      obtain ⟨⟨fp16T, i64T, qT, f32T⟩, hRec, hPure⟩ := except_bind_ok h2
      cases hPure
      obtain ⟨hNodupT, hSeenT, hDisjT⟩ := ih (spec.name :: seen) hRec
      have hSpecNotIn : spec.name ∉ fp16T.map (·.name) ∧ spec.name ∉ i64T.map (·.1) :=
        ⟨(hSeenT spec.name (by simp)).1, (hSeenT spec.name (by simp)).2.1⟩
      refine ⟨List.nodup_cons.mpr ⟨hSpecNotIn.1, hNodupT⟩, ?_, ?_⟩
      · intro nm hNm
        have hNe : nm ≠ spec.name := by
          intro hEq
          have hC : seen.contains spec.name = true := List.contains_iff_mem.mpr (hEq ▸ hNm)
          rw [hC] at hNotSeen; cases hNotSeen
        have hT := hSeenT nm (List.mem_cons_of_mem _ hNm)
        exact ⟨by simp [hNe, hT.1], hT.2.1, hT.2.2.1, hT.2.2.2⟩
      · intro nm hNm
        rcases List.mem_cons.mp hNm with rfl | hTl
        · exact hSpecNotIn.2
        · exact hDisjT nm hTl
    · simp only [Bool.eq_false_iff.mpr h16, Bool.false_eq_true, ↓reduceIte] at hOk
      by_cases hI64 : (t.dataType == onnxInt64) = true
      · simp only [hI64, ↓reduceIte] at hOk
        ((try dsimp only at hOk); obtain ⟨spec, _, h1⟩ := except_bind_ok hOk)
        ((try dsimp only at h1); obtain ⟨hNotSeen, h2⟩ := except_ite_throw_any h1)
        obtain ⟨⟨fp16T, i64T, qT, f32T⟩, hRec, hPure⟩ := except_bind_ok h2
        cases hPure
        obtain ⟨hNodupT, hSeenT, hDisjT⟩ := ih (spec.name :: seen) hRec
        refine ⟨hNodupT, ?_, ?_⟩
        · intro nm hNm
          have hNe : nm ≠ spec.name := by
            intro hEq
            have hC : seen.contains spec.name = true := List.contains_iff_mem.mpr (hEq ▸ hNm)
            rw [hC] at hNotSeen; cases hNotSeen
          have hT := hSeenT nm (List.mem_cons_of_mem _ hNm)
          exact ⟨hT.1, by simp [hNe, hT.2.1], hT.2.2.1, hT.2.2.2⟩
        · intro nm hNm
          have hNe : nm ≠ spec.name := by
            intro hEq; exact (hSeenT spec.name (by simp)).1 (hEq ▸ hNm)
          simp [hNe, hDisjT nm hNm]
      · simp only [Bool.eq_false_iff.mpr hI64, Bool.false_eq_true, ↓reduceIte] at hOk
        by_cases hQ : isOnnxQuantDataType t.dataType = true
        · simp only [hQ, ↓reduceIte] at hOk
          ((try dsimp only at hOk); obtain ⟨spec, _, h1⟩ := except_bind_ok hOk)
          ((try dsimp only at h1); obtain ⟨hNotSeen, h2⟩ := except_ite_throw_any h1)
          obtain ⟨⟨fp16T, i64T, qT, f32T⟩, hRec, hPure⟩ := except_bind_ok h2
          cases hPure
          obtain ⟨hNodupT, hSeenT, hDisjT⟩ := ih (spec.name :: seen) hRec
          refine ⟨hNodupT, ?_, hDisjT⟩
          intro nm hNm
          have hNe : nm ≠ spec.name := by
            intro hEq
            have hC : seen.contains spec.name = true := List.contains_iff_mem.mpr (hEq ▸ hNm)
            rw [hC] at hNotSeen; cases hNotSeen
          have hT := hSeenT nm (List.mem_cons_of_mem _ hNm)
          exact ⟨hT.1, hT.2.1, by simp [hNe, hT.2.2.1], hT.2.2.2⟩
        · simp only [Bool.eq_false_iff.mpr hQ, Bool.false_eq_true, ↓reduceIte] at hOk
          by_cases hF32 : (t.dataType == onnxFloat32) = true
          · simp only [hF32, ↓reduceIte] at hOk
            ((try dsimp only at hOk); obtain ⟨spec, _, h1⟩ := except_bind_ok hOk)
            ((try dsimp only at h1); obtain ⟨hNotSeen, h2⟩ := except_ite_throw_any h1)
            obtain ⟨⟨fp16T, i64T, qT, f32T⟩, hRec, hPure⟩ := except_bind_ok h2
            cases hPure
            obtain ⟨hNodupT, hSeenT, hDisjT⟩ := ih (spec.name :: seen) hRec
            refine ⟨hNodupT, ?_, hDisjT⟩
            intro nm hNm
            have hNe : nm ≠ spec.name := by
              intro hEq
              have hC : seen.contains spec.name = true := List.contains_iff_mem.mpr (hEq ▸ hNm)
              rw [hC] at hNotSeen; cases hNotSeen
            have hT := hSeenT nm (List.mem_cons_of_mem _ hNm)
            exact ⟨hT.1, hT.2.1, hT.2.2.1, by simp [hNe, hT.2.2.2]⟩
          · simp [Bool.eq_false_iff.mpr hF32] at hOk

theorem extractOnnxAllInitSpecsWithF32_nodup {g : OnnxGraph}
    {fp16 : Array OnnxInitSpec} {i64 : OnnxInt64InitMap}
    {q : OnnxQuantInitMap} {f32 : OnnxF32InitMap}
    (hOk : extractOnnxAllInitSpecsWithF32 g = .ok (fp16, i64, q, f32)) :
    (fp16.toList.map (·.name)).Nodup := by
  unfold extractOnnxAllInitSpecsWithF32 at hOk
  obtain ⟨⟨fp16L, i64L, qL, f32L⟩, hAux, hPure⟩ := except_bind_ok hOk
  cases hPure
  exact (extractOnnxAllInitSpecsWithF32Aux_props g.initializers.toList [] hAux).1

private theorem extractOnnxAllInitSpecsWithQuantAux_implies_f32
    (ts : List OnnxTensor) (seen : List String)
    {fp16 : List OnnxInitSpec} {i64 : OnnxInt64InitMap} {q : OnnxQuantInitMap}
    (hOk : extractOnnxAllInitSpecsWithQuantAux ts seen = .ok (fp16, i64, q)) :
    extractOnnxAllInitSpecsWithF32Aux ts seen = .ok (fp16, i64, q, []) := by
  induction ts generalizing seen fp16 i64 q with
  | nil => cases hOk; rfl
  | cons t rest ih =>
    unfold extractOnnxAllInitSpecsWithQuantAux at hOk
    unfold extractOnnxAllInitSpecsWithF32Aux
    by_cases h16 : (t.dataType == onnxFloat16) = true
    · simp only [h16, ↓reduceIte] at hOk ⊢
      ((try dsimp only at hOk); obtain ⟨spec, hP, h1⟩ := except_bind_ok hOk)
      ((try dsimp only at h1); obtain ⟨hNotSeen, h2⟩ := except_ite_throw_any h1)
      obtain ⟨⟨fp16T, i64T, qT⟩, hRec, hPure⟩ := except_bind_ok h2
      cases hPure
      simp only [bind, Except.bind, pure, Except.pure, hP, hNotSeen, Bool.false_eq_true, ↓reduceIte,
        ih (spec.name :: seen) hRec]
    · simp only [Bool.eq_false_iff.mpr h16, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
      by_cases hI64 : (t.dataType == onnxInt64) = true
      · simp only [hI64, ↓reduceIte] at hOk ⊢
        ((try dsimp only at hOk); obtain ⟨spec, hP, h1⟩ := except_bind_ok hOk)
        ((try dsimp only at h1); obtain ⟨hNotSeen, h2⟩ := except_ite_throw_any h1)
        obtain ⟨⟨fp16T, i64T, qT⟩, hRec, hPure⟩ := except_bind_ok h2
        cases hPure
        simp only [bind, Except.bind, pure, Except.pure, hP, hNotSeen, Bool.false_eq_true, ↓reduceIte,
          ih (spec.name :: seen) hRec]
      · simp only [Bool.eq_false_iff.mpr hI64, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
        by_cases hQ : isOnnxQuantDataType t.dataType = true
        · simp only [hQ, ↓reduceIte] at hOk ⊢
          ((try dsimp only at hOk); obtain ⟨spec, hP, h1⟩ := except_bind_ok hOk)
          ((try dsimp only at h1); obtain ⟨hNotSeen, h2⟩ := except_ite_throw_any h1)
          obtain ⟨⟨fp16T, i64T, qT⟩, hRec, hPure⟩ := except_bind_ok h2
          cases hPure
          simp only [bind, Except.bind, pure, Except.pure, hP, hNotSeen, Bool.false_eq_true, ↓reduceIte,
            ih (spec.name :: seen) hRec]
        · simp [Bool.eq_false_iff.mpr hQ] at hOk

theorem extractOnnxAllInitSpecsWithQuant_implies_f32 {g : OnnxGraph}
    {fp16 : Array OnnxInitSpec} {i64 : OnnxInt64InitMap} {q : OnnxQuantInitMap}
    (hOk : extractOnnxAllInitSpecsWithQuant g = .ok (fp16, i64, q)) :
    extractOnnxAllInitSpecsWithF32 g = .ok (fp16, i64, q, []) := by
  unfold extractOnnxAllInitSpecsWithQuant at hOk
  obtain ⟨⟨fp16L, i64L, qL⟩, hAux, hPure⟩ := except_bind_ok hOk
  cases hPure
  unfold extractOnnxAllInitSpecsWithF32
  simp only [bind, Except.bind, pure, Except.pure, extractOnnxAllInitSpecsWithQuantAux_implies_f32 _ _ hAux]

private theorem extractOnnxInputSpecsAux_disjoint
    (vis : List OnnxValueInfo) (seen : List String) {specs : List OnnxInputSpec}
    (hOk : extractOnnxInputSpecsAux vis seen = .ok specs) :
    ∀ nm, nm ∈ seen → nm ∉ specs.map (·.name) := by
  induction vis generalizing seen specs with
  | nil => cases hOk; intro _ _ h; cases h
  | cons vi rest ih =>
    unfold extractOnnxInputSpecsAux at hOk
    ((try dsimp only at hOk); obtain ⟨spec, _, h1⟩ := except_bind_ok hOk)
    ((try dsimp only at h1); obtain ⟨hNotSeen, h2⟩ := except_ite_throw_any h1)
    ((try dsimp only at h2); obtain ⟨tail, hRec, hPure⟩ := except_bind_ok h2)
    cases hPure
    intro nm hNm
    have hNe : nm ≠ spec.name := by
      intro hEq
      have hC : seen.contains spec.name = true := List.contains_iff_mem.mpr (hEq ▸ hNm)
      rw [hC] at hNotSeen; cases hNotSeen
    have hTl := ih (spec.name :: seen) hRec nm (List.mem_cons_of_mem _ hNm)
    simp [hNe, hTl]

private theorem onnxValEnvLookup_buildOnnxInputEnv_none
    (specs : List OnnxInputSpec) (surfs : List (Machine.Surface UInt16)) (env : OnnxValEnv)
    {env' : OnnxValEnv} (hOk : buildOnnxInputEnv specs surfs env = .ok env')
    {nm : String} (hNotInEnv : onnxValEnvLookup env nm = none)
    (hNotInSpecs : nm ∉ specs.map (·.name)) :
    onnxValEnvLookup env' nm = none := by
  induction specs generalizing surfs env env' with
  | nil =>
    cases surfs with
    | nil => cases hOk; exact hNotInEnv
    | cons _ _ => cases hOk
  | cons sp rest ih =>
    cases surfs with
    | nil => cases hOk
    | cons s sRest =>
      unfold buildOnnxInputEnv at hOk
      by_cases hPres : surfaceAllActivePresent sp.dims s = true
      · simp only [hPres, ↓reduceIte] at hOk
        have hNe : (sp.name == nm) = false := by
          apply beq_false_of_ne
          intro hEq; apply hNotInSpecs; simp [hEq]
        apply ih sRest ((sp.name, _) :: env) hOk
        · simp [onnxValEnvLookup, hNe, hNotInEnv]
        · intro hMem; apply hNotInSpecs; simp [hMem]
      · simp [Bool.eq_false_iff.mpr hPres] at hOk

private theorem onnxValEnvLookup_buildOnnxInitEnv_none
    (inits : List OnnxInitSpec) (env : OnnxValEnv) {nm : String}
    (hNotInEnv : onnxValEnvLookup env nm = none)
    (hNotInInits : nm ∉ inits.map (·.name)) :
    onnxValEnvLookup (buildOnnxInitEnv inits env) nm = none := by
  induction inits generalizing env with
  | nil => exact hNotInEnv
  | cons sp rest ih =>
    unfold buildOnnxInitEnv
    have hNe : (sp.name == nm) = false := by
      apply beq_false_of_ne
      intro hEq; apply hNotInInits; simp [hEq]
    apply ih ((sp.name, _) :: env)
    · simp [onnxValEnvLookup, hNe, hNotInEnv]
    · intro hMem; apply hNotInInits; simp [hMem]

private theorem onnxValEnvLookup_buildOnnxInitEnv_isSome_of_mem
    (inits : List OnnxInitSpec) (env : OnnxValEnv) (nm : String)
    (hMem : (onnxFp16InitLookup inits nm).isSome = true) :
    (onnxValEnvLookup (buildOnnxInitEnv inits env) nm).isSome = true := by
  induction inits generalizing env with
  | nil => simp [onnxFp16InitLookup] at hMem
  | cons sp rest ih =>
    unfold onnxFp16InitLookup at hMem
    unfold buildOnnxInitEnv
    let tvSp : TensorVal UInt16 := {
      shape := sp.shape
      data := fun idx => (f16BytesToWords sp.fp16Bytes).getD idx.val 0x0000
    }
    by_cases hEq : (sp.name == nm) = true
    · have hHead : (onnxValEnvLookup ((sp.name, tvSp) :: env) nm).isSome = true := by
        simp [onnxValEnvLookup, hEq]
      have hMono : ∀ (ls : List OnnxInitSpec) (e : OnnxValEnv),
          (onnxValEnvLookup e nm).isSome = true →
          (onnxValEnvLookup (buildOnnxInitEnv ls e) nm).isSome = true := by
        intro ls; induction ls with
        | nil => intro _ h; exact h
        | cons s r ihr =>
          intro e h
          unfold buildOnnxInitEnv
          apply ihr
          by_cases hS : (s.name == nm) = true
          · simp [onnxValEnvLookup, hS]
          · simp [onnxValEnvLookup, Bool.eq_false_iff.mpr hS, h]
      exact hMono rest ((sp.name, tvSp) :: env) hHead
    · simp only [Bool.eq_false_iff.mpr hEq, Bool.false_eq_true, ↓reduceIte] at hMem
      exact ih ((sp.name, tvSp) :: env) hMem

private theorem onnxInt64EnvLookup_isSome_mem (i64 : OnnxInt64InitMap) (nm : String) :
    (onnxInt64EnvLookup i64 nm).isSome = true → nm ∈ i64.map (·.1) := by
  induction i64 with
  | nil => simp [onnxInt64EnvLookup]
  | cons p rest ih =>
    unfold onnxInt64EnvLookup
    by_cases h : (p.1 == nm) = true
    · intro _; have hEq := beq_iff_eq.mp h; simp [hEq]
    · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]
      intro hRec; exact List.mem_cons_of_mem _ (ih hRec)

private theorem checkOutputsFreshInState_singleton {st : OnnxEvalState} {outName : String}
    (hNe : outName.isEmpty = false)
    (hEnv : (onnxValEnvLookup st.env outName).isSome = false)
    (hI64 : (onnxInt64EnvLookup st.int64Inits outName).isSome = false)
    (hQ : (onnxQuantInitLookup st.quantInits outName).isSome = false)
    (hF32 : (onnxF32EnvLookup st.f32Inits outName).isSome = false)
    (hDeq : (onnxDeqWeightLookup st.deqEnv outName).isSome = false) :
    checkOutputsFreshInState st [] [outName] = .ok () := by
  simp [checkOutputsFreshInState, isNameBoundInState, hNe, hEnv, hI64, hQ, hF32, hDeq]

private theorem checkOutputsDisjointFromInt64_mem {i64 : OnnxInt64InitMap} {outs : List String}
    (hOk : checkOutputsDisjointFromInt64 i64 outs = .ok ()) :
    ∀ nm ∈ outs, nm.isEmpty = false → (onnxInt64EnvLookup i64 nm).isSome = false := by
  induction outs with
  | nil => intro _ h; cases h
  | cons o rest ih =>
    unfold checkOutputsDisjointFromInt64 at hOk
    by_cases hBad : (!o.isEmpty && (onnxInt64EnvLookup i64 o).isSome) = true
    · simp [hBad] at hOk
    · have hBadF := Bool.eq_false_iff.mpr hBad
      simp only [hBadF, Bool.false_eq_true, ↓reduceIte] at hOk
      intro nm hMem hNe
      rcases List.mem_cons.mp hMem with rfl | hTl
      · simp only [hNe, Bool.not_false, Bool.true_and] at hBadF; exact hBadF
      · exact ih hOk nm hTl hNe

private theorem checkOutputsDisjointFromQuant_mem {q : OnnxQuantInitMap} {outs : List String}
    (hOk : checkOutputsDisjointFromQuant q outs = .ok ()) :
    ∀ nm ∈ outs, nm.isEmpty = false → (onnxQuantInitLookup q nm).isSome = false := by
  induction outs with
  | nil => intro _ h; cases h
  | cons o rest ih =>
    unfold checkOutputsDisjointFromQuant at hOk
    by_cases hBad : (!o.isEmpty && (onnxQuantInitLookup q o).isSome) = true
    · simp [hBad] at hOk
    · have hBadF := Bool.eq_false_iff.mpr hBad
      simp only [hBadF, Bool.false_eq_true, ↓reduceIte] at hOk
      intro nm hMem hNe
      rcases List.mem_cons.mp hMem with rfl | hTl
      · simp only [hNe, Bool.not_false, Bool.true_and] at hBadF; exact hBadF
      · exact ih hOk nm hTl hNe

private theorem checkOutputsDisjointFromDeq_mem {d : OnnxDeqWeightMap} {outs : List String}
    (hOk : checkOutputsDisjointFromDeq d outs = .ok ()) :
    ∀ nm ∈ outs, nm.isEmpty = false → (onnxDeqWeightLookup d nm).isSome = false := by
  induction outs with
  | nil => intro _ h; cases h
  | cons o rest ih =>
    unfold checkOutputsDisjointFromDeq at hOk
    by_cases hBad : (!o.isEmpty && (onnxDeqWeightLookup d o).isSome) = true
    · simp [hBad] at hOk
    · have hBadF := Bool.eq_false_iff.mpr hBad
      simp only [hBadF, Bool.false_eq_true, ↓reduceIte] at hOk
      intro nm hMem hNe
      rcases List.mem_cons.mp hMem with rfl | hTl
      · simp only [hNe, Bool.not_false, Bool.true_and] at hBadF; exact hBadF
      · exact ih hOk nm hTl hNe

private theorem checkSplitOutputsFresh_implies_state
    {fp16 : List OnnxInitSpec} {q : OnnxQuantInitMap}
    {i64 : OnnxInt64InitMap} {deq : OnnxDeqWeightMap} {env : OnnxValEnv}
    (seen outs : List String)
    (hOk : checkSplitOutputsFresh i64 q deq env seen outs = .ok ()) :
    checkOutputsFreshInState
      ({ fp16Inits := fp16, quantInits := q, int64Inits := i64,
         f32Inits := [], deqEnv := deq, env := env } : OnnxEvalState)
      seen outs = .ok () ∧
    (∀ nm ∈ outs, nm.isEmpty = false ∧ (onnxInt64EnvLookup i64 nm).isSome = false) := by
  induction outs generalizing seen with
  | nil => exact ⟨rfl, fun _ h => by cases h⟩
  | cons o rest ih =>
    unfold checkSplitOutputsFresh at hOk
    by_cases hE : o.isEmpty = true
    · simp [hE] at hOk
    · have hEF := Bool.eq_false_iff.mpr hE
      simp only [hEF, Bool.false_eq_true, ↓reduceIte] at hOk
      by_cases hB : (seen.contains o || (onnxValEnvLookup env o).isSome ||
          (onnxInt64EnvLookup i64 o).isSome || (onnxQuantInitLookup q o).isSome ||
          (onnxDeqWeightLookup deq o).isSome) = true
      · simp only [hB, ↓reduceIte] at hOk; cases hOk
      · have hBF := Bool.eq_false_iff.mpr hB
        simp only [hBF, Bool.false_eq_true, ↓reduceIte] at hOk
        obtain ⟨hRecFr, hRecMem⟩ := ih (o :: seen) hOk
        simp only [Bool.or_eq_false_iff] at hBF
        obtain ⟨⟨⟨⟨hS, hEv⟩, hI⟩, hQ⟩, hD⟩ := hBF
        refine ⟨?_, ?_⟩
        · unfold checkOutputsFreshInState
          simp only [isNameBoundInState, hEF, hS, hEv, hI, hQ, onnxF32EnvLookup, hD,
            Option.isSome_none, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hRecFr]
        · intro nm hMem
          rcases List.mem_cons.mp hMem with rfl | hTl
          · exact ⟨hEF, hI⟩
          · exact hRecMem nm hTl

private theorem evalOnnxSplitOutputsAux_eq_extended
    (x : TensorVal UInt16) (ax offset : Nat) (env : OnnxValEnv)
    (names : List String) (sizes : List Nat) {env' : OnnxValEnv}
    (hOk : evalOnnxSplitOutputsAux x ax offset env names sizes = .ok env') :
    evalOnnxSplitOutputsExtendedAux x ax offset env names sizes = .ok env' ∧
    (∀ nm, (onnxValEnvLookup env' nm).isSome = true →
      (onnxValEnvLookup env nm).isSome = true ∨ nm ∈ names) ∧
    (∀ nm, (onnxValEnvLookup env nm).isSome = true → (onnxValEnvLookup env' nm).isSome = true) := by
  induction names generalizing offset env sizes env' with
  | nil =>
    cases sizes with
    | nil => cases hOk; exact ⟨rfl, fun _ h => Or.inl h, fun _ h => h⟩
    | cons _ _ => cases hOk
  | cons outName rest ih =>
    cases sizes with
    | nil => cases hOk
    | cons sz restSz =>
      unfold evalOnnxSplitOutputsAux at hOk
      dsimp only at hOk
      cases hSl : evalSlice ((Array.replicate x.shape.length 0).set! ax offset)
          (x.shape.toArray.set! ax (offset + sz)) (Array.replicate x.shape.length 1) x with
      | none => rw [hSl] at hOk; cases hOk
      | some y =>
        rw [hSl] at hOk; dsimp only at hOk
        ((try dsimp only at hOk); obtain ⟨_, h1⟩ := except_ite_throw_any hOk)
        obtain ⟨hExtR, hDomR, hMonoR⟩ := ih (offset + sz) ((outName, y) :: env) restSz h1
        refine ⟨?_, ?_, ?_⟩
        · unfold evalOnnxSplitOutputsExtendedAux
          have hSl' : evalSlice ((Array.replicate x.shape.length 0).setIfInBounds ax offset)
              (x.shape.set ax (offset + sz)).toArray (Array.replicate x.shape.length 1) x = some y := by
            simpa [Array.set!_eq_setIfInBounds, split_slice_args_eq] using hSl
          simp [hSl', hExtR]
        · intro nm hLook
          rcases hDomR nm hLook with hE | hTl
          · by_cases hEq : (outName == nm) = true
            · exact Or.inr (List.mem_cons.mpr (Or.inl (beq_iff_eq.mp hEq).symm))
            · simp [onnxValEnvLookup, Bool.eq_false_iff.mpr hEq] at hE
              exact Or.inl hE
          · exact Or.inr (List.mem_cons_of_mem _ hTl)
        · intro nm hLook
          apply hMonoR
          by_cases hEq : (outName == nm) = true
          · simp [onnxValEnvLookup, hEq]
          · simp [onnxValEnvLookup, Bool.eq_false_iff.mpr hEq, hLook]

theorem array_toList_singleton {α : Type} [Inhabited α] {a : Array α} (h : a.size = 1) :
    a.toList = [a[0]!] := by
  cases a with
  | mk l =>
    cases l with
    | nil => simp at h
    | cons x r =>
      cases r with
      | nil => simp
      | cons _ _ => simp at h

private theorem extractOnnxSingleOut_common
    {nd : OnnxNode} {env env' : OnnxValEnv}
    (hOutSz : nd.outputs.size = 1)
    (hNe : nd.outputs[0]!.isEmpty = false)
    (hNotDup : (onnxValEnvLookup env nd.outputs[0]!).isSome = false)
    (hForm : ∃ y, env' = (nd.outputs[0]!, y) :: env)
    {fp16 : List OnnxInitSpec} {q : OnnxQuantInitMap}
    {i64 : OnnxInt64InitMap} {deq : OnnxDeqWeightMap}
    (hI64Out : ∀ nm ∈ nd.outputs.toList, nm.isEmpty = false → (onnxInt64EnvLookup i64 nm).isSome = false)
    (hQOut : ∀ nm ∈ nd.outputs.toList, nm.isEmpty = false → (onnxQuantInitLookup q nm).isSome = false)
    (hDeqOut : ∀ nm ∈ nd.outputs.toList, nm.isEmpty = false → (onnxDeqWeightLookup deq nm).isSome = false)
    (hDisj : ∀ nm, (onnxValEnvLookup env nm).isSome = true → (onnxInt64EnvLookup i64 nm).isSome = false)
    (hFp16InEnv : ∀ nm, (onnxFp16InitLookup fp16 nm).isSome = true → (onnxValEnvLookup env nm).isSome = true) :
    checkOutputsFreshInState
      ({ fp16Inits := fp16, quantInits := q, int64Inits := i64,
         f32Inits := [], deqEnv := deq, env := env } : OnnxEvalState)
      [] nd.outputs.toList = .ok () ∧
    (∀ nm, (onnxValEnvLookup env' nm).isSome = true → (onnxInt64EnvLookup i64 nm).isSome = false) ∧
    (∀ nm, (onnxFp16InitLookup fp16 nm).isSome = true → (onnxValEnvLookup env' nm).isSome = true) := by
  have hList : nd.outputs.toList = [nd.outputs[0]!] := array_toList_singleton hOutSz
  have hMem : nd.outputs[0]! ∈ nd.outputs.toList := by rw [hList]; simp
  obtain ⟨y, rfl⟩ := hForm
  refine ⟨?_, ?_, ?_⟩
  · rw [hList]
    exact checkOutputsFreshInState_singleton hNe hNotDup
      (hI64Out _ hMem hNe) (hQOut _ hMem hNe) (by simp [onnxF32EnvLookup]) (hDeqOut _ hMem hNe)
  · intro nm hL
    by_cases hEq : (nd.outputs[0]! == nm) = true
    · rw [← beq_iff_eq.mp hEq]; exact hI64Out _ hMem hNe
    · simp [onnxValEnvLookup, Bool.eq_false_iff.mpr hEq] at hL
      exact hDisj nm hL
  · intro nm hF
    by_cases hEq : (nd.outputs[0]! == nm) = true
    · simp [onnxValEnvLookup, hEq]
    · simp [onnxValEnvLookup, Bool.eq_false_iff.mpr hEq, hFp16InEnv nm hF]

-- Extract `(outSz, outNonEmpty, outFreshInEnv, ∃ y, env' = (out, y) :: env)` for standard ops
private theorem evalOnnxPeBinary_out {opName : String} {op : ElemBinaryOp}
    {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxPeBinary opName op env nd = .ok env') :
    nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
    (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
    (onnxValEnvLookup env nd.inputs[0]!).isSome = true ∧
    ∃ y, env' = (nd.outputs[0]!, y) :: env := by
  unfold evalOnnxPeBinary at h
  ((try dsimp only at h); obtain ⟨hIO, h1⟩ := except_ite_throw_any h)
  ((try dsimp only at h1); obtain ⟨_, h2⟩ := except_ite_throw_any h1)
  ((try dsimp only at h2); obtain ⟨hNe, h3⟩ := except_ite_throw_any h2)
  ((try dsimp only at h3); obtain ⟨hND, h4⟩ := except_ite_throw_any h3)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h4 | some x =>
  simp only [hX] at h4
  cases hY : onnxValEnvLookup env nd.inputs[1]! with | none => simp [hY] at h4 | some y =>
  simp only [hY] at h4
  cases hB : onnxBroadcastShape? x.shape y.shape with | none => simp [hB] at h4 | some bs =>
  simp only [hB] at h4
  split at h4
  · rename_i z _; cases h4; exact ⟨hOut, hNe, hND, by simp, z, rfl⟩
  · split at h4
    · rename_i z _; cases h4; exact ⟨hOut, hNe, hND, by simp, z, rfl⟩
    · cases h4

private theorem evalOnnxConv2D_out {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxConv2D env nd = .ok env') :
    nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
    (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
    ∃ y, env' = (nd.outputs[0]!, y) :: env := by
  unfold evalOnnxConv2D at h
  ((try dsimp only at h); obtain ⟨hIO, h1⟩ := except_ite_throw_any h)
  ((try dsimp only at h1); obtain ⟨hNe, h2⟩ := except_ite_throw_any h1)
  ((try dsimp only at h2); obtain ⟨hND, h3⟩ := except_ite_throw_any h2)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h3 | some x =>
  simp only [hX] at h3
  cases hW : onnxValEnvLookup env nd.inputs[1]! with | none => simp [hW] at h3 | some w =>
  simp only [hW] at h3
  split at h3
  · simp only [bind, Except.bind, pure, Except.pure] at h3
    ((try dsimp only at h3); obtain ⟨_, _, h4⟩ := except_bind_ok h3); ((try dsimp only at h4); obtain ⟨_, _, h5⟩ := except_bind_ok h4)
    split at h5
    · rename_i y _; cases h5; exact ⟨hOut, hNe, hND, y, rfl⟩
    · cases h5
  · split at h3
    · simp only [bind, Except.bind, pure, Except.pure] at h3
      ((try dsimp only at h3); obtain ⟨_, _, h4⟩ := except_bind_ok h3); ((try dsimp only at h4); obtain ⟨_, _, h5⟩ := except_bind_ok h4)
      split at h5
      · rename_i y _; cases h5; exact ⟨hOut, hNe, hND, y, rfl⟩
      · cases h5
    · simp only [throw, MonadExcept.throw, bind, Except.bind] at h3; cases h3

private theorem evalOnnxConv1DExtended_out {attrs : OnnxConv1DAttrs} {cin win cout cinW : Nat}
    {x w : TensorVal UInt16} {b? : Option (TensorVal UInt16)} {outName : String}
    {env env' : OnnxValEnv}
    (h : evalOnnxConv1DExtended attrs cin win cout cinW x w b? outName env = .ok env') :
    ∃ y, env' = (outName, y) :: env := by
  unfold evalOnnxConv1DExtended at h
  ((try dsimp only at h); obtain ⟨_, _, h1⟩ := except_bind_ok h)
  split at h1
  · split at h1
    · split at h1
      · split at h1
        · split at h1
          · simp only [except_bind_pure] at h1
            split at h1
            · split at h1
              · rename_i y _; cases h1; exact ⟨y, rfl⟩
              · cases h1
            · cases h1
          · simp only [throw, MonadExcept.throw, bind, Except.bind] at h1; cases h1
        · split at h1
          · split at h1
            · simp only [except_bind_pure] at h1
              split at h1
              · split at h1
                · rename_i y _; cases h1; exact ⟨y, rfl⟩
                · cases h1
              · cases h1
            · simp only [throw, MonadExcept.throw, bind, Except.bind] at h1; cases h1
          · simp only [throw, MonadExcept.throw, bind, Except.bind] at h1; cases h1
      · cases h1
    · cases h1
  · cases h1

private theorem evalOnnxConv1D_out {fp16 : List OnnxInitSpec} {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxConv1D fp16 env nd = .ok env') :
    nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
    (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
    ∃ y, env' = (nd.outputs[0]!, y) :: env := by
  unfold evalOnnxConv1D at h
  ((try dsimp only at h); obtain ⟨hIO, h1⟩ := except_ite_throw_any h)
  ((try dsimp only at h1); obtain ⟨hNe, h2⟩ := except_ite_throw_any h1)
  ((try dsimp only at h2); obtain ⟨hND, h3⟩ := except_ite_throw_any h2)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h3 | some x =>
  simp only [hX] at h3
  ((try dsimp only at h3); obtain ⟨_, h3b⟩ := except_ite_throw_any h3)
  cases hW : onnxValEnvLookup env nd.inputs[1]! with | none => simp [hW] at h3b | some w =>
  simp only [hW] at h3b
  split at h3b
  · simp only [except_bind_pure] at h3b
    ((try dsimp only at h3b); obtain ⟨_, _, h4⟩ := except_bind_ok h3b)
    split at h4
    · split at h4
      · split at h4
        · split at h4
          · rename_i y _; cases h4; exact ⟨hOut, hNe, hND, y, rfl⟩
          · cases h4
        · cases h4
      · split at h4
        · exact ⟨hOut, hNe, hND, evalOnnxConv1DExtended_out h4⟩
        · cases h4
    · cases h4
  · ((try dsimp only at h3b); obtain ⟨_, h3c⟩ := except_ite_throw_any h3b)
    split at h3c
    · simp only [except_bind_pure] at h3c
      ((try dsimp only at h3c); obtain ⟨_, _, h4⟩ := except_bind_ok h3c)
      split at h4
      · split at h4
        · split at h4
          · split at h4
            · rename_i y _; cases h4; exact ⟨hOut, hNe, hND, y, rfl⟩
            · cases h4
          · cases h4
        · split at h4
          · exact ⟨hOut, hNe, hND, evalOnnxConv1DExtended_out h4⟩
          · cases h4
      · cases h4
    · simp only [throw, MonadExcept.throw, bind, Except.bind] at h3c; cases h3c

private theorem evalOnnxConvQuant_out {fp16 : List OnnxInitSpec} {env env' : OnnxValEnv}
    {deq : OnnxDeqWeightMap} {nd : OnnxNode}
    (h : evalOnnxConvQuant fp16 env deq nd = .ok env') :
    nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
    (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
    ∃ y, env' = (nd.outputs[0]!, y) :: env := by
  unfold evalOnnxConvQuant at h
  ((try dsimp only at h); obtain ⟨hIO, h1⟩ := except_ite_throw_any h)
  ((try dsimp only at h1); obtain ⟨hNe, h2⟩ := except_ite_throw_any h1)
  ((try dsimp only at h2); obtain ⟨hND, h3⟩ := except_ite_throw_any h2)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hND' : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
    simp only [Bool.or_eq_false_iff] at hND; exact hND.1
  cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h3 | some x =>
  simp only [hX] at h3
  cases hW : onnxDeqWeightLookup deq nd.inputs[1]! with | none => simp [hW] at h3 | some wEntry =>
  simp only [hW] at h3
  split at h3
  · ((try dsimp only at h3); obtain ⟨_, h4⟩ := except_ite_throw_any h3)
    split at h4
    · simp only [except_bind_pure] at h4
      ((try dsimp only at h4); obtain ⟨_, _, h5⟩ := except_bind_ok h4); ((try dsimp only at h5); obtain ⟨_, _, h6⟩ := except_bind_ok h5)
      ((try dsimp only at h6); obtain ⟨_, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨_, h9⟩ := except_ite_throw_any h8)
      split at h9
      · split at h9
        · split at h9
          · rename_i y _; cases h9; exact ⟨hOut, hNe, hND', y, rfl⟩
          · cases h9
        · cases h9
      · cases h9
    · split at h4
      · split at h4
        · simp only [except_bind_pure] at h4
          ((try dsimp only at h4); obtain ⟨_, _, h5⟩ := except_bind_ok h4); ((try dsimp only at h5); obtain ⟨_, _, h6⟩ := except_bind_ok h5)
          ((try dsimp only at h6); obtain ⟨_, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨_, h9⟩ := except_ite_throw_any h8)
          split at h9
          · split at h9
            · split at h9
              · rename_i y _; cases h9; exact ⟨hOut, hNe, hND', y, rfl⟩
              · cases h9
            · cases h9
          · cases h9
        · simp only [throw, MonadExcept.throw, bind, Except.bind] at h4; cases h4
      · simp only [throw, MonadExcept.throw, bind, Except.bind] at h4; cases h4
  · cases h3

private theorem evalOnnxConvQuant1D_out {fp16 : List OnnxInitSpec} {env env' : OnnxValEnv}
    {deq : OnnxDeqWeightMap} {nd : OnnxNode}
    (h : evalOnnxConvQuant1D fp16 env deq nd = .ok env') :
    nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
    (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
    ∃ y, env' = (nd.outputs[0]!, y) :: env := by
  unfold evalOnnxConvQuant1D at h
  ((try dsimp only at h); obtain ⟨hIO, h1⟩ := except_ite_throw_any h)
  ((try dsimp only at h1); obtain ⟨hNe, h2⟩ := except_ite_throw_any h1)
  ((try dsimp only at h2); obtain ⟨hND, h3⟩ := except_ite_throw_any h2)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hND' : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
    simp only [Bool.or_eq_false_iff] at hND; exact hND.1
  cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h3 | some x =>
  simp only [hX] at h3
  cases hW : onnxDeqWeightLookup deq nd.inputs[1]! with | none => simp [hW] at h3 | some wEntry =>
  simp only [hW] at h3
  split at h3
  · ((try dsimp only at h3); obtain ⟨_, h4⟩ := except_ite_throw_any h3)
    split at h4
    · simp only [except_bind_pure] at h4
      ((try dsimp only at h4); obtain ⟨_, _, h5⟩ := except_bind_ok h4); ((try dsimp only at h5); obtain ⟨_, _, h6⟩ := except_bind_ok h5)
      ((try dsimp only at h6); obtain ⟨_, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨_, h9⟩ := except_ite_throw_any h8)
      ((try dsimp only at h9); obtain ⟨_, h10⟩ := except_ite_throw_any h9)
      split at h10
      · split at h10
        · split at h10
          · split at h10
            · rename_i y _; cases h10; exact ⟨hOut, hNe, hND', y, rfl⟩
            · cases h10
          · cases h10
        · cases h10
      · cases h10
    · split at h4
      · split at h4
        · simp only [except_bind_pure] at h4
          ((try dsimp only at h4); obtain ⟨_, _, h5⟩ := except_bind_ok h4); ((try dsimp only at h5); obtain ⟨_, _, h6⟩ := except_bind_ok h5)
          ((try dsimp only at h6); obtain ⟨_, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨_, h9⟩ := except_ite_throw_any h8)
          ((try dsimp only at h9); obtain ⟨_, h10⟩ := except_ite_throw_any h9)
          split at h10
          · split at h10
            · split at h10
              · split at h10
                · rename_i y _; cases h10; exact ⟨hOut, hNe, hND', y, rfl⟩
                · cases h10
              · cases h10
            · cases h10
          · cases h10
        · simp only [throw, MonadExcept.throw, bind, Except.bind] at h4; cases h4
      · simp only [throw, MonadExcept.throw, bind, Except.bind] at h4; cases h4
  · cases h3

private theorem evalOnnxGemmQuant_out {fp16 : List OnnxInitSpec} {env env' : OnnxValEnv}
    {deq : OnnxDeqWeightMap} {nd : OnnxNode}
    (h : evalOnnxGemmQuant fp16 env deq nd = .ok env') :
    nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
    (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
    ∃ y, env' = (nd.outputs[0]!, y) :: env := by
  unfold evalOnnxGemmQuant at h
  ((try dsimp only at h); obtain ⟨hIO, h1⟩ := except_ite_throw_any h)
  ((try dsimp only at h1); obtain ⟨_, _, h2⟩ := except_bind_ok h1)
  ((try dsimp only at h2); obtain ⟨hNe, h3⟩ := except_ite_throw_any h2)
  ((try dsimp only at h3); obtain ⟨hND, h4⟩ := except_ite_throw_any h3)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hND' : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
    simp only [Bool.or_eq_false_iff] at hND; exact hND.1
  cases hA : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hA] at h4 | some a =>
  simp only [hA] at h4
  cases hB : onnxDeqWeightLookup deq nd.inputs[1]! with | none => simp [hB] at h4 | some wEntry =>
  simp only [hB] at h4
  split at h4
  · simp only [except_bind_pure] at h4
    split at h4
    · ((try dsimp only at h4); obtain ⟨_, h5⟩ := except_ite_throw_any h4); ((try dsimp only at h5); obtain ⟨_, h6⟩ := except_ite_throw_any h5)
      ((try dsimp only at h6); obtain ⟨_, h7⟩ := except_ite_throw_any h6)
      split at h7
      · split at h7
        · split at h7
          · rename_i y _; cases h7; exact ⟨hOut, hNe, hND', y, rfl⟩
          · cases h7
        · cases h7
      · cases h7
    · cases h4
  · split at h4
    · split at h4
      · simp only [except_bind_pure] at h4
        split at h4
        · ((try dsimp only at h4); obtain ⟨_, h5⟩ := except_ite_throw_any h4); ((try dsimp only at h5); obtain ⟨_, h6⟩ := except_ite_throw_any h5)
          ((try dsimp only at h6); obtain ⟨_, h6b⟩ := except_ite_throw_any h6)
          ((try dsimp only at h6b); obtain ⟨_, h7⟩ := except_ite_throw_any h6b)
          split at h7
          · split at h7
            · split at h7
              · rename_i y _; cases h7; exact ⟨hOut, hNe, hND', y, rfl⟩
              · cases h7
            · cases h7
          · cases h7
        · cases h4
      · simp only [throw, MonadExcept.throw, bind, Except.bind] at h4; cases h4
    · simp only [throw, MonadExcept.throw, bind, Except.bind] at h4; cases h4

private theorem evalOnnxGemm_out {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxGemm env nd = .ok env') :
    nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
    (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
    ∃ y, env' = (nd.outputs[0]!, y) :: env := by
  unfold evalOnnxGemm at h
  ((try dsimp only at h); obtain ⟨hIO, h1⟩ := except_ite_throw_any h)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  cases hP : parseOnnxGemmAttrs nd.attributes.toList with
  | ok _ =>
    simp only [hP] at h1
    ((try dsimp only at h1); obtain ⟨hNe, h2⟩ := except_ite_throw_any h1)
    ((try dsimp only at h2); obtain ⟨hND, h3⟩ := except_ite_throw_any h2)
    cases hA : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hA] at h3 | some a =>
    simp only [hA] at h3
    cases hB : onnxValEnvLookup env nd.inputs[1]! with | none => simp [hB] at h3 | some b =>
    simp only [hB] at h3
    split at h3
    · simp only [except_bind_pure] at h3
      split at h3
      · split at h3
        · cases h3
        · ((try dsimp only at h3); obtain ⟨_, h5⟩ := except_ite_throw_any h3)
          split at h5
          · rename_i y _; cases h5; exact ⟨hOut, hNe, hND, y, rfl⟩
          · cases h5
      · cases h3
    · split at h3
      · simp only [except_bind_pure] at h3
        split at h3
        · split at h3
          · cases h3
          · ((try dsimp only at h3); obtain ⟨_, h5⟩ := except_ite_throw_any h3)
            ((try dsimp only at h5); obtain ⟨_, h5b⟩ := except_ite_throw_any h5)
            split at h5b
            · rename_i y _; cases h5b; exact ⟨hOut, hNe, hND, y, rfl⟩
            · cases h5b
        · cases h3
      · simp only [throw, MonadExcept.throw, bind, Except.bind] at h3; cases h3
  | error _ =>
    simp only [hP] at h1
    cases hM : parseOnnxGemmMode nd.attributes.toList with
    | error _ => simp [hM] at h1
    | ok mode =>
      simp only [hM] at h1
      cases mode with
      | staticMatVec => simp at h1
      | dynamicMatMul _ =>
        ((try dsimp only at h1); obtain ⟨_, h2⟩ := except_ite_throw_any h1)
        ((try dsimp only at h2); obtain ⟨hNe, h3⟩ := except_ite_throw_any h2)
        ((try dsimp only at h3); obtain ⟨hND, h4⟩ := except_ite_throw_any h3)
        cases hA : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hA] at h4 | some _ =>
        simp only [hA] at h4
        cases hB : onnxValEnvLookup env nd.inputs[1]! with | none => simp [hB] at h4 | some _ =>
        simp only [hB] at h4
        split at h4
        · split at h4
          · split at h4
            · split at h4
              · cases h4; exact ⟨hOut, hNe, hND, _, rfl⟩
              · cases h4
            · cases h4
          · cases h4
        · cases h4

private theorem evalOnnxMatMul_out {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxMatMul env nd = .ok env') :
    nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
    (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
    ∃ y, env' = (nd.outputs[0]!, y) :: env := by
  unfold evalOnnxMatMul at h
  ((try dsimp only at h); obtain ⟨hIO, h1⟩ := except_ite_throw_any h)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  ((try dsimp only at h1); obtain ⟨_, h2⟩ := except_ite_throw_any h1)
  ((try dsimp only at h2); obtain ⟨hNe, h3⟩ := except_ite_throw_any h2)
  ((try dsimp only at h3); obtain ⟨hND, h4⟩ := except_ite_throw_any h3)
  cases hA : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hA] at h4 | some _ =>
  simp only [hA] at h4
  cases hB : onnxValEnvLookup env nd.inputs[1]! with | none => simp [hB] at h4 | some _ =>
  simp only [hB] at h4
  split at h4
  · split at h4
    · split at h4
      · split at h4
        · cases h4; exact ⟨hOut, hNe, hND, _, rfl⟩
        · cases h4
      · cases h4
    · cases h4
  · ((try dsimp only at h4); obtain ⟨_, h5⟩ := except_ite_throw_any h4)
    split at h5
    · rename_i y _; cases h5; exact ⟨hOut, hNe, hND, y, rfl⟩
    · cases h5
  · ((try dsimp only at h4); obtain ⟨_, h5⟩ := except_ite_throw_any h4)
    split at h5
    · split at h5
      · rename_i y _; cases h5; exact ⟨hOut, hNe, hND, y, rfl⟩
      · cases h5
    · cases h5
  · ((try dsimp only at h4); obtain ⟨_, h5⟩ := except_ite_throw_any h4)
    split at h5
    · rename_i y _; cases h5; exact ⟨hOut, hNe, hND, y, rfl⟩
    · cases h5
  · ((try dsimp only at h4); obtain ⟨_, h5⟩ := except_ite_throw_any h4)
    split at h5
    · split at h5
      · rename_i y _; cases h5; exact ⟨hOut, hNe, hND, y, rfl⟩
      · cases h5
    · cases h5
  · cases h4

private theorem evalOnnxReduceMean_out {opset : Int} {i64 : OnnxInt64InitMap}
    {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxReduceMean opset i64 env nd = .ok env') :
    nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
    (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
    ∃ y, env' = (nd.outputs[0]!, y) :: env := by
  unfold evalOnnxReduceMean at h
  ((try dsimp only at h); obtain ⟨_, h1⟩ := except_ite_prop_throw_any h); ((try dsimp only at h1); obtain ⟨hOut, h2⟩ := except_ite_throw_any h1)
  have hOut1 : nd.outputs.size = 1 := by simpa [bne_eq_false_iff_eq] using hOut
  by_cases h18 : opset < 18
  · simp only [h18, ↓reduceIte] at h2
    ((try dsimp only at h2); obtain ⟨_, h2b⟩ := except_ite_throw_any h2)
    ((try dsimp only at h2b); obtain ⟨_, _, h3⟩ := except_bind_ok h2b); ((try dsimp only at h3); obtain ⟨hNe, h4⟩ := except_ite_throw_any h3); ((try dsimp only at h4); obtain ⟨hND, h5⟩ := except_ite_throw_any h4)
    have hND' : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
      simp only [Bool.or_eq_false_iff] at hND; exact hND.1
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h5 | some x =>
    simp only [hX, except_bind_pure] at h5
    split at h5
    · cases h5; exact ⟨hOut1, hNe, hND', x, rfl⟩
    · split at h5
      · (try simp only [except_bind_pure] at h5)
        ((try dsimp only at h5); obtain ⟨_, hSa1⟩ := except_ite_throw_any h5)
        split at hSa1
        · split at hSa1
          · (try simp only [except_bind_pure] at hSa1)
            split at hSa1
            · cases hSa1; exact ⟨hOut1, hNe, hND', x, rfl⟩
            · (try dsimp only at hSa1); split at hSa1
              · cases hSa1; exact ⟨hOut1, hNe, hND', _, rfl⟩
              · cases hSa1
          · ((try dsimp only at hSa1); obtain ⟨yKeep, _, hYK⟩ := except_bind_ok hSa1)
            split at hYK
            · cases hYK; exact ⟨hOut1, hNe, hND', yKeep, rfl⟩
            · (try dsimp only at hYK); split at hYK
              · cases hYK; exact ⟨hOut1, hNe, hND', _, rfl⟩
              · cases hYK
        · split at hSa1
          · (try simp only [except_bind_pure] at hSa1)
            split at hSa1
            · cases hSa1; exact ⟨hOut1, hNe, hND', x, rfl⟩
            · (try dsimp only at hSa1); split at hSa1
              · cases hSa1; exact ⟨hOut1, hNe, hND', _, rfl⟩
              · cases hSa1
          · ((try dsimp only at hSa1); obtain ⟨yKeep, _, hYK⟩ := except_bind_ok hSa1)
            split at hYK
            · cases hYK; exact ⟨hOut1, hNe, hND', yKeep, rfl⟩
            · (try dsimp only at hYK); split at hYK
              · cases hYK; exact ⟨hOut1, hNe, hND', _, rfl⟩
              · cases hYK
      · ((try dsimp only at h5); obtain ⟨_, _, hSa0⟩ := except_bind_ok h5)
        ((try dsimp only at hSa0); obtain ⟨_, hSa1⟩ := except_ite_throw_any hSa0)
        split at hSa1
        · split at hSa1
          · (try simp only [except_bind_pure] at hSa1)
            split at hSa1
            · cases hSa1; exact ⟨hOut1, hNe, hND', x, rfl⟩
            · (try dsimp only at hSa1); split at hSa1
              · cases hSa1; exact ⟨hOut1, hNe, hND', _, rfl⟩
              · cases hSa1
          · ((try dsimp only at hSa1); obtain ⟨yKeep, _, hYK⟩ := except_bind_ok hSa1)
            split at hYK
            · cases hYK; exact ⟨hOut1, hNe, hND', yKeep, rfl⟩
            · (try dsimp only at hYK); split at hYK
              · cases hYK; exact ⟨hOut1, hNe, hND', _, rfl⟩
              · cases hYK
        · split at hSa1
          · (try simp only [except_bind_pure] at hSa1)
            split at hSa1
            · cases hSa1; exact ⟨hOut1, hNe, hND', x, rfl⟩
            · (try dsimp only at hSa1); split at hSa1
              · cases hSa1; exact ⟨hOut1, hNe, hND', _, rfl⟩
              · cases hSa1
          · ((try dsimp only at hSa1); obtain ⟨yKeep, _, hYK⟩ := except_bind_ok hSa1)
            split at hYK
            · cases hYK; exact ⟨hOut1, hNe, hND', yKeep, rfl⟩
            · (try dsimp only at hYK); split at hYK
              · cases hYK; exact ⟨hOut1, hNe, hND', _, rfl⟩
              · cases hYK
  · simp only [h18, ↓reduceIte] at h2
    ((try dsimp only at h2); obtain ⟨_, h2b⟩ := except_ite_throw_any h2)
    ((try dsimp only at h2b); obtain ⟨_, _, h3⟩ := except_bind_ok h2b); ((try dsimp only at h3); obtain ⟨hNe, h4⟩ := except_ite_throw_any h3); ((try dsimp only at h4); obtain ⟨hND, h5⟩ := except_ite_throw_any h4)
    have hND' : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
      simp only [Bool.or_eq_false_iff] at hND; exact hND.1
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h5 | some x =>
    simp only [hX] at h5
    by_cases hA2 : (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = true
    · simp only [hA2, ↓reduceIte] at h5
      cases hAx : onnxInt64EnvLookup i64 nd.inputs[1]! with
      | none => simp [hAx, throw, MonadExcept.throw, bind, Except.bind] at h5
      | some axSp =>
        simp only [hAx] at h5
        ((try dsimp only at h5); obtain ⟨_, h5b⟩ := except_ite_throw_any h5); simp only [except_bind_pure] at h5b
        split at h5b
        · cases h5b; exact ⟨hOut1, hNe, hND', x, rfl⟩
        · split at h5b
          · (try simp only [except_bind_pure] at h5b)
            ((try dsimp only at h5b); obtain ⟨_, hSa1⟩ := except_ite_throw_any h5b)
            split at hSa1
            · split at hSa1
              · (try simp only [except_bind_pure] at hSa1)
                split at hSa1
                · cases hSa1; exact ⟨hOut1, hNe, hND', x, rfl⟩
                · (try dsimp only at hSa1); split at hSa1
                  · cases hSa1; exact ⟨hOut1, hNe, hND', _, rfl⟩
                  · cases hSa1
              · ((try dsimp only at hSa1); obtain ⟨yKeep, _, hYK⟩ := except_bind_ok hSa1)
                split at hYK
                · cases hYK; exact ⟨hOut1, hNe, hND', yKeep, rfl⟩
                · (try dsimp only at hYK); split at hYK
                  · cases hYK; exact ⟨hOut1, hNe, hND', _, rfl⟩
                  · cases hYK
            · split at hSa1
              · (try simp only [except_bind_pure] at hSa1)
                split at hSa1
                · cases hSa1; exact ⟨hOut1, hNe, hND', x, rfl⟩
                · (try dsimp only at hSa1); split at hSa1
                  · cases hSa1; exact ⟨hOut1, hNe, hND', _, rfl⟩
                  · cases hSa1
              · ((try dsimp only at hSa1); obtain ⟨yKeep, _, hYK⟩ := except_bind_ok hSa1)
                split at hYK
                · cases hYK; exact ⟨hOut1, hNe, hND', yKeep, rfl⟩
                · (try dsimp only at hYK); split at hYK
                  · cases hYK; exact ⟨hOut1, hNe, hND', _, rfl⟩
                  · cases hYK
          · ((try dsimp only at h5b); obtain ⟨_, _, hSa0⟩ := except_bind_ok h5b)
            ((try dsimp only at hSa0); obtain ⟨_, hSa1⟩ := except_ite_throw_any hSa0)
            split at hSa1
            · split at hSa1
              · (try simp only [except_bind_pure] at hSa1)
                split at hSa1
                · cases hSa1; exact ⟨hOut1, hNe, hND', x, rfl⟩
                · (try dsimp only at hSa1); split at hSa1
                  · cases hSa1; exact ⟨hOut1, hNe, hND', _, rfl⟩
                  · cases hSa1
              · ((try dsimp only at hSa1); obtain ⟨yKeep, _, hYK⟩ := except_bind_ok hSa1)
                split at hYK
                · cases hYK; exact ⟨hOut1, hNe, hND', yKeep, rfl⟩
                · (try dsimp only at hYK); split at hYK
                  · cases hYK; exact ⟨hOut1, hNe, hND', _, rfl⟩
                  · cases hYK
            · split at hSa1
              · (try simp only [except_bind_pure] at hSa1)
                split at hSa1
                · cases hSa1; exact ⟨hOut1, hNe, hND', x, rfl⟩
                · (try dsimp only at hSa1); split at hSa1
                  · cases hSa1; exact ⟨hOut1, hNe, hND', _, rfl⟩
                  · cases hSa1
              · ((try dsimp only at hSa1); obtain ⟨yKeep, _, hYK⟩ := except_bind_ok hSa1)
                split at hYK
                · cases hYK; exact ⟨hOut1, hNe, hND', yKeep, rfl⟩
                · (try dsimp only at hYK); split at hYK
                  · cases hYK; exact ⟨hOut1, hNe, hND', _, rfl⟩
                  · cases hYK
    · have hA2F : (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = false := Bool.eq_false_iff.mpr hA2
      simp only [hA2F, Bool.false_eq_true, ↓reduceIte] at h5
      try simp only [except_bind_pure] at h5
      split at h5
      · cases h5; exact ⟨hOut1, hNe, hND', x, rfl⟩
      · split at h5
        · (try simp only [except_bind_pure] at h5)
          ((try dsimp only at h5); obtain ⟨_, hSa1⟩ := except_ite_throw_any h5)
          split at hSa1
          · split at hSa1
            · (try simp only [except_bind_pure] at hSa1)
              split at hSa1
              · cases hSa1; exact ⟨hOut1, hNe, hND', x, rfl⟩
              · (try dsimp only at hSa1); split at hSa1
                · cases hSa1; exact ⟨hOut1, hNe, hND', _, rfl⟩
                · cases hSa1
            · ((try dsimp only at hSa1); obtain ⟨yKeep, _, hYK⟩ := except_bind_ok hSa1)
              split at hYK
              · cases hYK; exact ⟨hOut1, hNe, hND', yKeep, rfl⟩
              · (try dsimp only at hYK); split at hYK
                · cases hYK; exact ⟨hOut1, hNe, hND', _, rfl⟩
                · cases hYK
          · split at hSa1
            · (try simp only [except_bind_pure] at hSa1)
              split at hSa1
              · cases hSa1; exact ⟨hOut1, hNe, hND', x, rfl⟩
              · (try dsimp only at hSa1); split at hSa1
                · cases hSa1; exact ⟨hOut1, hNe, hND', _, rfl⟩
                · cases hSa1
            · ((try dsimp only at hSa1); obtain ⟨yKeep, _, hYK⟩ := except_bind_ok hSa1)
              split at hYK
              · cases hYK; exact ⟨hOut1, hNe, hND', yKeep, rfl⟩
              · (try dsimp only at hYK); split at hYK
                · cases hYK; exact ⟨hOut1, hNe, hND', _, rfl⟩
                · cases hYK
        · ((try dsimp only at h5); obtain ⟨_, _, hSa0⟩ := except_bind_ok h5)
          ((try dsimp only at hSa0); obtain ⟨_, hSa1⟩ := except_ite_throw_any hSa0)
          split at hSa1
          · split at hSa1
            · (try simp only [except_bind_pure] at hSa1)
              split at hSa1
              · cases hSa1; exact ⟨hOut1, hNe, hND', x, rfl⟩
              · (try dsimp only at hSa1); split at hSa1
                · cases hSa1; exact ⟨hOut1, hNe, hND', _, rfl⟩
                · cases hSa1
            · ((try dsimp only at hSa1); obtain ⟨yKeep, _, hYK⟩ := except_bind_ok hSa1)
              split at hYK
              · cases hYK; exact ⟨hOut1, hNe, hND', yKeep, rfl⟩
              · (try dsimp only at hYK); split at hYK
                · cases hYK; exact ⟨hOut1, hNe, hND', _, rfl⟩
                · cases hYK
          · split at hSa1
            · (try simp only [except_bind_pure] at hSa1)
              split at hSa1
              · cases hSa1; exact ⟨hOut1, hNe, hND', x, rfl⟩
              · (try dsimp only at hSa1); split at hSa1
                · cases hSa1; exact ⟨hOut1, hNe, hND', _, rfl⟩
                · cases hSa1
            · ((try dsimp only at hSa1); obtain ⟨yKeep, _, hYK⟩ := except_bind_ok hSa1)
              split at hYK
              · cases hYK; exact ⟨hOut1, hNe, hND', yKeep, rfl⟩
              · (try dsimp only at hYK); split at hYK
                · cases hYK; exact ⟨hOut1, hNe, hND', _, rfl⟩
                · cases hYK

private theorem evalOnnxGroupNorm_out {opset : Int} {fp16 : List OnnxInitSpec}
    {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxGroupNorm opset fp16 env nd = .ok env') :
    nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
    (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
    ∃ y, env' = (nd.outputs[0]!, y) :: env := by
  unfold evalOnnxGroupNorm at h
  ((try dsimp only at h); obtain ⟨_, h1⟩ := except_ite_prop_throw_any h); ((try dsimp only at h1); obtain ⟨hIO, h2⟩ := except_ite_throw_any h1)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  ((try dsimp only at h2); obtain ⟨at1, _, h3⟩ := except_bind_ok h2); ((try dsimp only at h3); obtain ⟨hNe, h4⟩ := except_ite_throw_any h3); ((try dsimp only at h4); obtain ⟨hND, h5⟩ := except_ite_throw_any h4)
  cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h5 | some x =>
  simp only [hX] at h5
  ((try dsimp only at h5); obtain ⟨_, h5b⟩ := except_ite_throw_any h5)
  cases hS : onnxValEnvLookup env nd.inputs[1]! with | none => simp [hS] at h5b | some s =>
  simp only [hS] at h5b
  ((try dsimp only at h5b); obtain ⟨_, h5c⟩ := except_ite_throw_any h5b)
  cases hB : onnxValEnvLookup env nd.inputs[2]! with | none => simp [hB] at h5c | some b =>
  simp only [hB] at h5c
  rcases x with ⟨xSh, xData⟩; dsimp only at h5c
  split at h5c
  · ((try dsimp only at h5c); obtain ⟨_, h6⟩ := except_ite_throw_any h5c); simp only [except_bind_pure] at h6
    ((try dsimp only at h6); obtain ⟨_, hGn1⟩ := except_ite_throw_any h6); ((try dsimp only at hGn1); obtain ⟨_, hGn2⟩ := except_ite_throw_any hGn1); ((try dsimp only at hGn2); obtain ⟨_, hGn3⟩ := except_ite_throw_any hGn2); ((try dsimp only at hGn3); obtain ⟨_, hGn4⟩ := except_ite_throw_any hGn3)
    split at hGn4
    · ((try dsimp only at hGn4); obtain ⟨_, _, ha⟩ := except_bind_ok hGn4); ((try dsimp only at ha); obtain ⟨_, _, hb⟩ := except_bind_ok ha); ((try dsimp only at hb); obtain ⟨_, _, hc⟩ := except_bind_ok hb)
      ((try dsimp only at hc); obtain ⟨_, _, hd⟩ := except_bind_ok hc); ((try dsimp only at hd); obtain ⟨_, _, he⟩ := except_bind_ok hd); ((try dsimp only at he); obtain ⟨_, _, hf⟩ := except_bind_ok he)
      ((try dsimp only at hf); obtain ⟨_, _, hg⟩ := except_bind_ok hf)
      (try dsimp only at hg)
      first
      | (simp only [↓reduceIte] at hg; split at hg
         · (try simp only [except_bind_pure] at hg)
           (try dsimp only at hg)
           split at hg
           · split at hg
             · ((try dsimp only at hg); obtain ⟨_, _, hGnS⟩ := except_bind_ok hg); ((try dsimp only at hGnS); obtain ⟨y, _, hGnP⟩ := except_map_ok hGnS)
               exact ⟨hOut, hNe, hND, y, hGnP.symm⟩
             · cases hg
           · cases hg
         · simp only [throw, MonadExcept.throw, bind, Except.bind] at hg; cases hg)
      | ((try simp only [Bool.false_eq_true, ↓reduceIte] at hg); (try simp only [except_bind_pure] at hg);
         (try dsimp only at hg)
         split at hg
         · split at hg
           · ((try dsimp only at hg); obtain ⟨_, _, hGnS⟩ := except_bind_ok hg); ((try dsimp only at hGnS); obtain ⟨y, _, hGnP⟩ := except_map_ok hGnS)
             exact ⟨hOut, hNe, hND, y, hGnP.symm⟩
           · cases hg
         · cases hg)
    · ((try dsimp only at hGn4); obtain ⟨_, h4b⟩ := except_ite_prop_throw_any hGn4); ((try dsimp only at h4b); obtain ⟨_, h4c⟩ := except_ite_throw_any h4b)
      split at h4c
      · ((try dsimp only at h4c); obtain ⟨_, _, ha⟩ := except_bind_ok h4c); ((try dsimp only at ha); obtain ⟨_, _, hb⟩ := except_bind_ok ha); ((try dsimp only at hb); obtain ⟨_, _, hc⟩ := except_bind_ok hb)
        ((try dsimp only at hc); obtain ⟨_, _, hd⟩ := except_bind_ok hc); ((try dsimp only at hd); obtain ⟨_, _, he⟩ := except_bind_ok hd); ((try dsimp only at he); obtain ⟨_, _, hf⟩ := except_bind_ok he)
        ((try dsimp only at hf); obtain ⟨_, _, hg⟩ := except_bind_ok hf)
        split at hg
        · (try simp only [except_bind_pure] at hg)
          (try dsimp only at hg)
          split at hg
          · split at hg
            · ((try dsimp only at hg); obtain ⟨_, _, hGnS⟩ := except_bind_ok hg); ((try dsimp only at hGnS); obtain ⟨y, _, hGnP⟩ := except_map_ok hGnS)
              exact ⟨hOut, hNe, hND, y, hGnP.symm⟩
            · cases hg
          · cases hg
        · simp only [throw, MonadExcept.throw, bind, Except.bind] at hg; cases hg
      · simp only [throw, MonadExcept.throw, bind, Except.bind] at h4c; cases h4c
  · ((try dsimp only at h5c); obtain ⟨_, h6⟩ := except_ite_throw_any h5c)
    split at h6
    · simp only [except_bind_pure] at h6
      ((try dsimp only at h6); obtain ⟨_, hGn1⟩ := except_ite_throw_any h6); ((try dsimp only at hGn1); obtain ⟨_, hGn2⟩ := except_ite_throw_any hGn1); ((try dsimp only at hGn2); obtain ⟨_, hGn3⟩ := except_ite_throw_any hGn2); ((try dsimp only at hGn3); obtain ⟨_, hGn4⟩ := except_ite_throw_any hGn3)
      split at hGn4
      · ((try dsimp only at hGn4); obtain ⟨_, _, ha⟩ := except_bind_ok hGn4); ((try dsimp only at ha); obtain ⟨_, _, hb⟩ := except_bind_ok ha); ((try dsimp only at hb); obtain ⟨_, _, hc⟩ := except_bind_ok hb)
        ((try dsimp only at hc); obtain ⟨_, _, hd⟩ := except_bind_ok hc); ((try dsimp only at hd); obtain ⟨_, _, he⟩ := except_bind_ok hd); ((try dsimp only at he); obtain ⟨_, _, hf⟩ := except_bind_ok he)
        ((try dsimp only at hf); obtain ⟨_, _, hg⟩ := except_bind_ok hf)
        (try dsimp only at hg)
        first
        | (simp only [↓reduceIte] at hg; split at hg
           · (try simp only [except_bind_pure] at hg)
             (try dsimp only at hg)
             split at hg
             · split at hg
               · ((try dsimp only at hg); obtain ⟨_, _, hGnS⟩ := except_bind_ok hg); ((try dsimp only at hGnS); obtain ⟨y, _, hGnP⟩ := except_map_ok hGnS)
                 exact ⟨hOut, hNe, hND, y, hGnP.symm⟩
               · cases hg
             · cases hg
           · simp only [throw, MonadExcept.throw, bind, Except.bind] at hg; cases hg)
        | ((try simp only [Bool.false_eq_true, ↓reduceIte] at hg); (try simp only [except_bind_pure] at hg);
           (try dsimp only at hg)
           split at hg
           · split at hg
             · ((try dsimp only at hg); obtain ⟨_, _, hGnS⟩ := except_bind_ok hg); ((try dsimp only at hGnS); obtain ⟨y, _, hGnP⟩ := except_map_ok hGnS)
               exact ⟨hOut, hNe, hND, y, hGnP.symm⟩
             · cases hg
           · cases hg)
      · ((try dsimp only at hGn4); obtain ⟨_, h4b⟩ := except_ite_prop_throw_any hGn4); ((try dsimp only at h4b); obtain ⟨_, h4c⟩ := except_ite_throw_any h4b)
        split at h4c
        · ((try dsimp only at h4c); obtain ⟨_, _, ha⟩ := except_bind_ok h4c); ((try dsimp only at ha); obtain ⟨_, _, hb⟩ := except_bind_ok ha); ((try dsimp only at hb); obtain ⟨_, _, hc⟩ := except_bind_ok hb)
          ((try dsimp only at hc); obtain ⟨_, _, hd⟩ := except_bind_ok hc); ((try dsimp only at hd); obtain ⟨_, _, he⟩ := except_bind_ok hd); ((try dsimp only at he); obtain ⟨_, _, hf⟩ := except_bind_ok he)
          ((try dsimp only at hf); obtain ⟨_, _, hg⟩ := except_bind_ok hf)
          split at hg
          · (try simp only [except_bind_pure] at hg)
            (try dsimp only at hg)
            split at hg
            · split at hg
              · ((try dsimp only at hg); obtain ⟨_, _, hGnS⟩ := except_bind_ok hg); ((try dsimp only at hGnS); obtain ⟨y, _, hGnP⟩ := except_map_ok hGnS)
                exact ⟨hOut, hNe, hND, y, hGnP.symm⟩
              · cases hg
            · cases hg
          · simp only [throw, MonadExcept.throw, bind, Except.bind] at hg; cases hg
        · simp only [throw, MonadExcept.throw, bind, Except.bind] at h4c; cases h4c
    · simp only [throw, MonadExcept.throw, bind, Except.bind] at h6; cases h6
  · simp only [throw, MonadExcept.throw, bind, Except.bind] at h5c; cases h5c

private theorem evalOnnxBatchNorm_out {opset : Int} {fp16 : List OnnxInitSpec}
    {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxBatchNorm opset fp16 env nd = .ok env') :
    nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
    (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
    ∃ y, env' = (nd.outputs[0]!, y) :: env := by
  unfold evalOnnxBatchNorm at h
  ((try dsimp only at h); obtain ⟨_, h1⟩ := except_ite_prop_throw_any h); ((try dsimp only at h1); obtain ⟨hIO, h2⟩ := except_ite_throw_any h1)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  ((try dsimp only at h2); obtain ⟨_, _, h3⟩ := except_bind_ok h2); ((try dsimp only at h3); obtain ⟨hNe, h4⟩ := except_ite_throw_any h3); ((try dsimp only at h4); obtain ⟨hND, h5⟩ := except_ite_throw_any h4)
  cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h5 | some _ =>
  simp only [hX] at h5
  ((try dsimp only at h5); obtain ⟨_, h5b⟩ := except_ite_throw_any h5)
  cases hS : onnxValEnvLookup env nd.inputs[1]! with | none => simp [hS] at h5b | some _ =>
  simp only [hS] at h5b
  ((try dsimp only at h5b); obtain ⟨_, h5c⟩ := except_ite_throw_any h5b)
  cases hB : onnxValEnvLookup env nd.inputs[2]! with | none => simp [hB] at h5c | some _ =>
  simp only [hB] at h5c
  ((try dsimp only at h5c); obtain ⟨_, h5d⟩ := except_ite_throw_any h5c)
  cases hM : onnxValEnvLookup env nd.inputs[3]! with | none => simp [hM] at h5d | some _ =>
  simp only [hM] at h5d
  ((try dsimp only at h5d); obtain ⟨_, h5e⟩ := except_ite_throw_any h5d)
  cases hV : onnxValEnvLookup env nd.inputs[4]! with | none => simp [hV] at h5e | some _ =>
  simp only [hV] at h5e
  split at h5e
  · ((try dsimp only at h5e); obtain ⟨_, h6⟩ := except_ite_throw_any h5e); simp only [except_bind_pure] at h6
    ((try dsimp only at h6); obtain ⟨_, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨_, h9⟩ := except_ite_throw_any h8); ((try dsimp only at h9); obtain ⟨_, h10⟩ := except_ite_throw_any h9)
    split at h10
    · split at h10
      · split at h10
        · split at h10
          · ((try dsimp only at h10); obtain ⟨_, _, h11⟩ := except_bind_ok h10); ((try dsimp only at h11); obtain ⟨_, _, h12⟩ := except_bind_ok h11); ((try dsimp only at h12); obtain ⟨_, _, h13⟩ := except_bind_ok h12)
            ((try dsimp only at h13); obtain ⟨_, _, h14⟩ := except_bind_ok h13); ((try dsimp only at h14); obtain ⟨_, _, h15⟩ := except_bind_ok h14); ((try dsimp only at h15); obtain ⟨y, _, hP⟩ := except_map_ok h15)
            exact ⟨hOut, hNe, hND, y, hP.symm⟩
          · cases h10
        · cases h10
      · cases h10
    · cases h10
  · ((try dsimp only at h5e); obtain ⟨_, h6⟩ := except_ite_throw_any h5e); simp only [except_bind_pure] at h6
    ((try dsimp only at h6); obtain ⟨_, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨_, h9⟩ := except_ite_throw_any h8); ((try dsimp only at h9); obtain ⟨_, h10⟩ := except_ite_throw_any h9)
    split at h10
    · split at h10
      · split at h10
        · split at h10
          · ((try dsimp only at h10); obtain ⟨_, _, h11⟩ := except_bind_ok h10); ((try dsimp only at h11); obtain ⟨_, _, h12⟩ := except_bind_ok h11); ((try dsimp only at h12); obtain ⟨_, _, h13⟩ := except_bind_ok h12)
            ((try dsimp only at h13); obtain ⟨_, _, h14⟩ := except_bind_ok h13); ((try dsimp only at h14); obtain ⟨_, _, h15⟩ := except_bind_ok h14); ((try dsimp only at h15); obtain ⟨y, _, hP⟩ := except_map_ok h15)
            exact ⟨hOut, hNe, hND, y, hP.symm⟩
          · cases h10
        · cases h10
      · cases h10
    · cases h10
  · simp only [throw, MonadExcept.throw, bind, Except.bind] at h5e; cases h5e

private theorem pad_step_y_lift (outName : String) (is3D : Bool) (cOut wOut : Nat)
    (curW : TensorVal UInt16) (env1 env2 env1' : OnnxValEnv)
    (h : (if is3D = true then
            match evalReshape #[1, cOut, wOut] curW with
            | some y3 => pure y3 >>= fun y => pure ((outName, y) :: env1)
            | none => throw s!"evalOnnxNode: Pad 3D unlift failed for {curW.shape} -> [1, {cOut}, {wOut}]" >>= fun y => pure ((outName, y) :: env1)
          else
            pure curW >>= fun y => pure ((outName, y) :: env1)) = Except.ok env1') :
    ∃ y, env1' = (outName, y) :: env1 ∧
      (if is3D = true then
         match evalReshape #[1, cOut, wOut] curW with
         | some y3 => pure y3 >>= fun y => pure ((outName, y) :: env2)
         | none => throw s!"evalOnnxNode: Pad 3D unlift failed for {curW.shape} -> [1, {cOut}, {wOut}]" >>= fun y => pure ((outName, y) :: env2)
       else
         pure curW >>= fun y => pure ((outName, y) :: env2)) = Except.ok ((outName, y) :: env2) := by
  cases is3D
  · simp only [Bool.false_eq_true, ↓reduceIte, except_bind_pure] at h ⊢; cases h; exact ⟨curW, rfl, rfl⟩
  · simp only [↓reduceIte] at h ⊢
    cases hR : evalReshape #[1, cOut, wOut] curW with
    | none => simp [hR, throw, MonadExcept.throw, bind, Except.bind] at h
    | some y3 => simp only [hR, except_bind_pure] at h ⊢; cases h; exact ⟨y3, rfl, rfl⟩

private theorem pad_opt_concat_lift (axis : Nat) (cond : Bool)
    (chunks : List (TensorVal UInt16)) (fallback : TensorVal UInt16) (err : String)
    (k1 k2 : TensorVal UInt16 → Except String OnnxValEnv) (outName : String) (env1 env2 env1' : OnnxValEnv)
    (hk : ∀ t, k1 t = .ok env1' → ∃ y, env1' = (outName, y) :: env1 ∧ k2 t = .ok ((outName, y) :: env2))
    (h : (if cond = true then
            match evalConcat axis chunks with
            | some next => pure next >>= k1
            | none => throw err >>= k1
          else
            pure fallback >>= k1) = .ok env1') :
    ∃ y, env1' = (outName, y) :: env1 ∧
      (if cond = true then
         match evalConcat axis chunks with
         | some next => pure next >>= k2
         | none => throw err >>= k2
       else
         pure fallback >>= k2) = .ok ((outName, y) :: env2) := by
  cases cond
  · simp only [Bool.false_eq_true, ↓reduceIte, except_bind_pure] at h ⊢; exact hk fallback h
  · simp only [↓reduceIte] at h ⊢
    cases hC : evalConcat axis chunks with
    | none => simp [hC, throw, MonadExcept.throw, bind, Except.bind] at h
    | some next => simp only [hC, except_bind_pure] at h ⊢; exact hk next h

private theorem pad_after_fill_lift (outName : String) (x : TensorVal UInt16)
    (is3D : Bool) (c h w pC0 pH0 pW0 pC1 pH1 pW1 : Nat) (fillWord : UInt16)
    (env1 env2 env1' : OnnxValEnv)
    (hBody :
      (do
        let cOut := c + pC0 + pC1
        let hOut := h + pH0 + pH1
        let wOut := w + pW0 + pW1
        if cOut == 0 || hOut == 0 || wOut == 0 || cOut > 65535 || hOut > 65535 || wOut > 65535 then
          throw s!"evalOnnxNode: Pad output dims out of range [1, {cOut}, {hOut}, {wOut}]"
        if pW0 > 0 && pW0 % 32 != 0 then
          throw s!"evalOnnxNode: Pad W-axis left pad {pW0} must be a multiple of 32 (64-byte DMA alignment)"
        if pW1 > 0 && (pW0 + w) % 32 != 0 then
          throw s!"evalOnnxNode: Pad W-axis right pad start offset {pW0 + w} must be a multiple of 32 (64-byte DMA alignment)"
        if pC0 == 0 && pH0 == 0 && pW0 == 0 && pC1 == 0 && pH1 == 0 && pW1 == 0 then
          pure ((outName, x) :: env1)
        else
          let x4 ←
            if is3D then
              match evalReshape #[1, c, 1, w] x with
              | some t4 => pure t4
              | none => throw s!"evalOnnxNode: Pad 3D lift failed for {x.shape} -> [1, {c}, 1, {w}]"
            else pure x
          let curC ←
            if pC0 > 0 || pC1 > 0 then
              let cChunks := (if pC0 > 0 then [mkConstFp16TensorVal [1, pC0, h, w] fillWord] else []) ++ [x4] ++ (if pC1 > 0 then [mkConstFp16TensorVal [1, pC1, h, w] fillWord] else [])
              match evalConcat 1 cChunks with
              | some next => pure next
              | none => throw s!"evalOnnxNode: Pad C-axis concat failed for shape {x4.shape} pads=[{pC0}, {pC1}]"
            else pure x4
          let curH ←
            if pH0 > 0 || pH1 > 0 then
              let hChunks := (if pH0 > 0 then [mkConstFp16TensorVal [1, cOut, pH0, w] fillWord] else []) ++ [curC] ++ (if pH1 > 0 then [mkConstFp16TensorVal [1, cOut, pH1, w] fillWord] else [])
              match evalConcat 2 hChunks with
              | some next => pure next
              | none => throw s!"evalOnnxNode: Pad H-axis concat failed for shape {curC.shape} pads=[{pH0}, {pH1}]"
            else pure curC
          let curW ←
            if pW0 > 0 || pW1 > 0 then
              let wChunks := (if pW0 > 0 then [mkConstFp16TensorVal [1, cOut, hOut, pW0] fillWord] else []) ++ [curH] ++ (if pW1 > 0 then [mkConstFp16TensorVal [1, cOut, hOut, pW1] fillWord] else [])
              match evalConcat 3 wChunks with
              | some next => pure next
              | none => throw s!"evalOnnxNode: Pad W-axis concat failed for shape {curH.shape} pads=[{pW0}, {pW1}]"
            else pure curH
          let y ←
            if is3D then
              match evalReshape #[1, cOut, wOut] curW with
              | some y3 => pure y3
              | none => throw s!"evalOnnxNode: Pad 3D unlift failed for {curW.shape} -> [1, {cOut}, {wOut}]"
            else pure curW
          pure ((outName, y) :: env1)) = Except.ok env1') :
    ∃ y, env1' = (outName, y) :: env1 ∧
      (do
        let cOut := c + pC0 + pC1
        let hOut := h + pH0 + pH1
        let wOut := w + pW0 + pW1
        if cOut == 0 || hOut == 0 || wOut == 0 || cOut > 65535 || hOut > 65535 || wOut > 65535 then
          throw s!"evalOnnxNode: Pad output dims out of range [1, {cOut}, {hOut}, {wOut}]"
        if pW0 > 0 && pW0 % 32 != 0 then
          throw s!"evalOnnxNode: Pad W-axis left pad {pW0} must be a multiple of 32 (64-byte DMA alignment)"
        if pW1 > 0 && (pW0 + w) % 32 != 0 then
          throw s!"evalOnnxNode: Pad W-axis right pad start offset {pW0 + w} must be a multiple of 32 (64-byte DMA alignment)"
        if pC0 == 0 && pH0 == 0 && pW0 == 0 && pC1 == 0 && pH1 == 0 && pW1 == 0 then
          pure ((outName, x) :: env2)
        else
          let x4 ←
            if is3D then
              match evalReshape #[1, c, 1, w] x with
              | some t4 => pure t4
              | none => throw s!"evalOnnxNode: Pad 3D lift failed for {x.shape} -> [1, {c}, 1, {w}]"
            else pure x
          let curC ←
            if pC0 > 0 || pC1 > 0 then
              let cChunks := (if pC0 > 0 then [mkConstFp16TensorVal [1, pC0, h, w] fillWord] else []) ++ [x4] ++ (if pC1 > 0 then [mkConstFp16TensorVal [1, pC1, h, w] fillWord] else [])
              match evalConcat 1 cChunks with
              | some next => pure next
              | none => throw s!"evalOnnxNode: Pad C-axis concat failed for shape {x4.shape} pads=[{pC0}, {pC1}]"
            else pure x4
          let curH ←
            if pH0 > 0 || pH1 > 0 then
              let hChunks := (if pH0 > 0 then [mkConstFp16TensorVal [1, cOut, pH0, w] fillWord] else []) ++ [curC] ++ (if pH1 > 0 then [mkConstFp16TensorVal [1, cOut, pH1, w] fillWord] else [])
              match evalConcat 2 hChunks with
              | some next => pure next
              | none => throw s!"evalOnnxNode: Pad H-axis concat failed for shape {curC.shape} pads=[{pH0}, {pH1}]"
            else pure curC
          let curW ←
            if pW0 > 0 || pW1 > 0 then
              let wChunks := (if pW0 > 0 then [mkConstFp16TensorVal [1, cOut, hOut, pW0] fillWord] else []) ++ [curH] ++ (if pW1 > 0 then [mkConstFp16TensorVal [1, cOut, hOut, pW1] fillWord] else [])
              match evalConcat 3 wChunks with
              | some next => pure next
              | none => throw s!"evalOnnxNode: Pad W-axis concat failed for shape {curH.shape} pads=[{pW0}, {pW1}]"
            else pure curH
          let y ←
            if is3D then
              match evalReshape #[1, cOut, wOut] curW with
              | some y3 => pure y3
              | none => throw s!"evalOnnxNode: Pad 3D unlift failed for {curW.shape} -> [1, {cOut}, {wOut}]"
            else pure curW
          pure ((outName, y) :: env2)) = Except.ok ((outName, y) :: env2) := by
  dsimp only at hBody ⊢
  ((try dsimp only at hBody); obtain ⟨hO1, hb1⟩ := except_ite_throw_any hBody); ((try dsimp only at hb1); obtain ⟨hO2, hb2⟩ := except_ite_throw_any hb1); ((try dsimp only at hb2); obtain ⟨hO3, hb3⟩ := except_ite_throw_any hb2)
  simp only [hO1, hO2, hO3, Bool.false_eq_true, ↓reduceIte]
  by_cases hZ : (pC0 == 0 && pH0 == 0 && pW0 == 0 && pC1 == 0 && pH1 == 0 && pW1 == 0) = true
  · simp only [hZ, ↓reduceIte] at hb3 ⊢; cases hb3; exact ⟨x, rfl, rfl⟩
  · have hZF := Bool.eq_false_iff.mpr hZ
    simp only [hZF, Bool.false_eq_true, ↓reduceIte] at hb3 ⊢
    have hAfterX4 : ∀ x4,
        (do
          let curC ←
            if pC0 > 0 || pC1 > 0 then
              let cChunks := (if pC0 > 0 then [mkConstFp16TensorVal [1, pC0, h, w] fillWord] else []) ++ [x4] ++ (if pC1 > 0 then [mkConstFp16TensorVal [1, pC1, h, w] fillWord] else [])
              match evalConcat 1 cChunks with
              | some next => pure next
              | none => throw s!"evalOnnxNode: Pad C-axis concat failed for shape {x4.shape} pads=[{pC0}, {pC1}]"
            else pure x4
          let curH ←
            if pH0 > 0 || pH1 > 0 then
              let hChunks := (if pH0 > 0 then [mkConstFp16TensorVal [1, c + pC0 + pC1, pH0, w] fillWord] else []) ++ [curC] ++ (if pH1 > 0 then [mkConstFp16TensorVal [1, c + pC0 + pC1, pH1, w] fillWord] else [])
              match evalConcat 2 hChunks with
              | some next => pure next
              | none => throw s!"evalOnnxNode: Pad H-axis concat failed for shape {curC.shape} pads=[{pH0}, {pH1}]"
            else pure curC
          let curW ←
            if pW0 > 0 || pW1 > 0 then
              let wChunks := (if pW0 > 0 then [mkConstFp16TensorVal [1, c + pC0 + pC1, h + pH0 + pH1, pW0] fillWord] else []) ++ [curH] ++ (if pW1 > 0 then [mkConstFp16TensorVal [1, c + pC0 + pC1, h + pH0 + pH1, pW1] fillWord] else [])
              match evalConcat 3 wChunks with
              | some next => pure next
              | none => throw s!"evalOnnxNode: Pad W-axis concat failed for shape {curH.shape} pads=[{pW0}, {pW1}]"
            else pure curH
          let y ←
            if is3D then
              match evalReshape #[1, c + pC0 + pC1, w + pW0 + pW1] curW with
              | some y3 => pure y3
              | none => throw s!"evalOnnxNode: Pad 3D unlift failed for {curW.shape} -> [1, {c + pC0 + pC1}, {w + pW0 + pW1}]"
            else pure curW
          pure ((outName, y) :: env1)) = Except.ok env1' →
        ∃ y, env1' = (outName, y) :: env1 ∧
        (do
          let curC ←
            if pC0 > 0 || pC1 > 0 then
              let cChunks := (if pC0 > 0 then [mkConstFp16TensorVal [1, pC0, h, w] fillWord] else []) ++ [x4] ++ (if pC1 > 0 then [mkConstFp16TensorVal [1, pC1, h, w] fillWord] else [])
              match evalConcat 1 cChunks with
              | some next => pure next
              | none => throw s!"evalOnnxNode: Pad C-axis concat failed for shape {x4.shape} pads=[{pC0}, {pC1}]"
            else pure x4
          let curH ←
            if pH0 > 0 || pH1 > 0 then
              let hChunks := (if pH0 > 0 then [mkConstFp16TensorVal [1, c + pC0 + pC1, pH0, w] fillWord] else []) ++ [curC] ++ (if pH1 > 0 then [mkConstFp16TensorVal [1, c + pC0 + pC1, pH1, w] fillWord] else [])
              match evalConcat 2 hChunks with
              | some next => pure next
              | none => throw s!"evalOnnxNode: Pad H-axis concat failed for shape {curC.shape} pads=[{pH0}, {pH1}]"
            else pure curC
          let curW ←
            if pW0 > 0 || pW1 > 0 then
              let wChunks := (if pW0 > 0 then [mkConstFp16TensorVal [1, c + pC0 + pC1, h + pH0 + pH1, pW0] fillWord] else []) ++ [curH] ++ (if pW1 > 0 then [mkConstFp16TensorVal [1, c + pC0 + pC1, h + pH0 + pH1, pW1] fillWord] else [])
              match evalConcat 3 wChunks with
              | some next => pure next
              | none => throw s!"evalOnnxNode: Pad W-axis concat failed for shape {curH.shape} pads=[{pW0}, {pW1}]"
            else pure curH
          let y ←
            if is3D then
              match evalReshape #[1, c + pC0 + pC1, w + pW0 + pW1] curW with
              | some y3 => pure y3
              | none => throw s!"evalOnnxNode: Pad 3D unlift failed for {curW.shape} -> [1, {c + pC0 + pC1}, {w + pW0 + pW1}]"
            else pure curW
          pure ((outName, y) :: env2)) = Except.ok ((outName, y) :: env2) := by
      intro x4 hC
      refine pad_opt_concat_lift 1 _ _ _ _ _ _ outName env1 env2 env1' (fun curC hH => ?_) hC
      refine pad_opt_concat_lift 2 _ _ _ _ _ _ outName env1 env2 env1' (fun curH hW => ?_) hH
      refine pad_opt_concat_lift 3 _ _ _ _ _ _ outName env1 env2 env1' (fun curW hY => ?_) hW
      exact pad_step_y_lift outName is3D (c + pC0 + pC1) (w + pW0 + pW1) curW env1 env2 env1' hY
    cases is3D
    · simp only [Bool.false_eq_true, ↓reduceIte, except_bind_pure] at hb3 ⊢
      exact hAfterX4 x hb3
    · simp only [↓reduceIte] at hb3 ⊢
      cases hR : evalReshape #[1, c, 1, w] x with
      | none => simp [hR, throw, MonadExcept.throw, bind, Except.bind] at hb3
      | some t4 => simp only [hR, except_bind_pure] at hb3 ⊢; exact hAfterX4 t4 hb3

private theorem except_bind_eq_of_ok_b {α β : Type} {x : Except String α} {a : α}
    {f : α → Except String β} {r : Except String β} (hx : x = .ok a) (hf : f a = r) :
    (x >>= f) = r := by rw [hx]; exact hf

private theorem ite_prop_false_eq_b {α : Type} {p : Prop} [Decidable p] {a b r : α}
    (hp : ¬p) (hb : b = r) : (if p then a else b) = r := by simp [hp, hb]

private theorem ite_bool_false_eq_b {α : Type} {c : Bool} {a b r : α}
    (hc : c = false) (hb : b = r) : (if c = true then a else b) = r := by simp [hc, hb]

private theorem ite_bool_true_eq_b {α : Type} {c : Bool} {a b r : α}
    (hc : c = true) (ha : a = r) : (if c = true then a else b) = r := by simp [hc, ha]

set_option maxHeartbeats 800000 in
private theorem evalOnnxPad_lift {opset : Int} {fp16Sub fp16Full : List OnnxInitSpec}
    {i64 : OnnxInt64InitMap} {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hFp : ∀ nm sp, onnxFp16InitLookup fp16Sub nm = some sp → onnxFp16InitLookup fp16Full nm = some sp)
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hPd : evalOnnxPad opset fp16Sub i64 envSub nd = .ok envSub') :
    ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxPad opset fp16Full i64 envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  have hUnf := hPd
  unfold evalOnnxPad at hUnf
  ((try dsimp only at hUnf); obtain ⟨hOp11, h5⟩ := except_ite_prop_throw_any hUnf); ((try dsimp only at h5); obtain ⟨hIO, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨at1, hAt, h7⟩ := except_bind_ok h6)
  ((try dsimp only at h7); obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨hND, h9⟩ := except_ite_throw_any h8)
  have hI64ND : (onnxInt64EnvLookup i64 nd.outputs[0]!).isSome = false := by
    simp only [Bool.or_eq_false_iff] at hND; exact hND.2
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false :=
    hFrOut _ (by rw [array_toList_singleton hOut]; simp)
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h9 | some x =>
  simp only [hX] at h9
  cases hPs : onnxInt64EnvLookup i64 nd.inputs[1]! with | none => simp [hPs] at h9 | some ps =>
  simp only [hPs] at h9
  ((try dsimp only at h9); obtain ⟨h1D, h10⟩ := except_ite_throw_any h9)
  have hNDf : ((onnxValEnvLookup envFull nd.outputs[0]!).isSome || (onnxInt64EnvLookup i64 nd.outputs[0]!).isSome) = false := by
    simp [hFr0, hI64ND]
  have hAfterPads : ∀ (is3D : Bool) (c h w pC0 pH0 pW0 pC1 pH1 pW1 : Nat),
      (do
        let fillWord : UInt16 ←
          match (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) with
          | none => pure 0x0000
          | some cvName =>
            if (onnxFp16InitLookup fp16Sub cvName).isNone then
              throw s!"evalOnnxNode: Pad constant_value '{cvName}' must be a static FP16 initializer"
            let some cv := onnxValEnvLookup envSub cvName
              | throw s!"evalOnnxNode: unknown Pad constant_value tensor '{cvName}'"
            match hCv : cv.shape with
            | [] =>
              let raw := cv.data ⟨0, by simp [hCv, shapeProd]⟩
              if isF16NaN raw then throw s!"evalOnnxNode: Pad constant_value '{cvName}' must not be NaN"
              pure (canonicalZeroF16 raw)
            | [1] =>
              let raw := cv.data ⟨0, by simp [hCv, shapeProd]⟩
              if isF16NaN raw then throw s!"evalOnnxNode: Pad constant_value '{cvName}' must not be NaN"
              pure (canonicalZeroF16 raw)
            | other => throw s!"evalOnnxNode: Pad constant_value must be scalar ([] or [1]), got shape {other}"
        let cOut := c + pC0 + pC1
        let hOut := h + pH0 + pH1
        let wOut := w + pW0 + pW1
        if cOut == 0 || hOut == 0 || wOut == 0 || cOut > 65535 || hOut > 65535 || wOut > 65535 then
          throw s!"evalOnnxNode: Pad output dims out of range [1, {cOut}, {hOut}, {wOut}]"
        if pW0 > 0 && pW0 % 32 != 0 then
          throw s!"evalOnnxNode: Pad W-axis left pad {pW0} must be a multiple of 32 (64-byte DMA alignment)"
        if pW1 > 0 && (pW0 + w) % 32 != 0 then
          throw s!"evalOnnxNode: Pad W-axis right pad start offset {pW0 + w} must be a multiple of 32 (64-byte DMA alignment)"
        if pC0 == 0 && pH0 == 0 && pW0 == 0 && pC1 == 0 && pH1 == 0 && pW1 == 0 then
          pure ((nd.outputs[0]!, x) :: envSub)
        else
          let x4 ← if is3D then match evalReshape #[1, c, 1, w] x with | some t4 => pure t4 | none => throw s!"evalOnnxNode: Pad 3D lift failed for {x.shape} -> [1, {c}, 1, {w}]" else pure x
          let curC ← if pC0 > 0 || pC1 > 0 then match evalConcat 1 ((if pC0 > 0 then [mkConstFp16TensorVal [1, pC0, h, w] fillWord] else []) ++ [x4] ++ (if pC1 > 0 then [mkConstFp16TensorVal [1, pC1, h, w] fillWord] else [])) with | some next => pure next | none => throw s!"evalOnnxNode: Pad C-axis concat failed for shape {x4.shape} pads=[{pC0}, {pC1}]" else pure x4
          let curH ← if pH0 > 0 || pH1 > 0 then match evalConcat 2 ((if pH0 > 0 then [mkConstFp16TensorVal [1, cOut, pH0, w] fillWord] else []) ++ [curC] ++ (if pH1 > 0 then [mkConstFp16TensorVal [1, cOut, pH1, w] fillWord] else [])) with | some next => pure next | none => throw s!"evalOnnxNode: Pad H-axis concat failed for shape {curC.shape} pads=[{pH0}, {pH1}]" else pure curC
          let curW ← if pW0 > 0 || pW1 > 0 then match evalConcat 3 ((if pW0 > 0 then [mkConstFp16TensorVal [1, cOut, hOut, pW0] fillWord] else []) ++ [curH] ++ (if pW1 > 0 then [mkConstFp16TensorVal [1, cOut, hOut, pW1] fillWord] else [])) with | some next => pure next | none => throw s!"evalOnnxNode: Pad W-axis concat failed for shape {curH.shape} pads=[{pW0}, {pW1}]" else pure curH
          let y ← if is3D then match evalReshape #[1, cOut, wOut] curW with | some y3 => pure y3 | none => throw s!"evalOnnxNode: Pad 3D unlift failed for {curW.shape} -> [1, {cOut}, {wOut}]" else pure curW
          pure ((nd.outputs[0]!, y) :: envSub)) = Except.ok envSub' →
      ∃ y, envSub' = (nd.outputs[0]!, y) :: envSub ∧
      (do
        let fillWord : UInt16 ←
          match (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) with
          | none => pure 0x0000
          | some cvName =>
            if (onnxFp16InitLookup fp16Full cvName).isNone then
              throw s!"evalOnnxNode: Pad constant_value '{cvName}' must be a static FP16 initializer"
            let some cv := onnxValEnvLookup envFull cvName
              | throw s!"evalOnnxNode: unknown Pad constant_value tensor '{cvName}'"
            match hCv : cv.shape with
            | [] =>
              let raw := cv.data ⟨0, by simp [hCv, shapeProd]⟩
              if isF16NaN raw then throw s!"evalOnnxNode: Pad constant_value '{cvName}' must not be NaN"
              pure (canonicalZeroF16 raw)
            | [1] =>
              let raw := cv.data ⟨0, by simp [hCv, shapeProd]⟩
              if isF16NaN raw then throw s!"evalOnnxNode: Pad constant_value '{cvName}' must not be NaN"
              pure (canonicalZeroF16 raw)
            | other => throw s!"evalOnnxNode: Pad constant_value must be scalar ([] or [1]), got shape {other}"
        let cOut := c + pC0 + pC1
        let hOut := h + pH0 + pH1
        let wOut := w + pW0 + pW1
        if cOut == 0 || hOut == 0 || wOut == 0 || cOut > 65535 || hOut > 65535 || wOut > 65535 then
          throw s!"evalOnnxNode: Pad output dims out of range [1, {cOut}, {hOut}, {wOut}]"
        if pW0 > 0 && pW0 % 32 != 0 then
          throw s!"evalOnnxNode: Pad W-axis left pad {pW0} must be a multiple of 32 (64-byte DMA alignment)"
        if pW1 > 0 && (pW0 + w) % 32 != 0 then
          throw s!"evalOnnxNode: Pad W-axis right pad start offset {pW0 + w} must be a multiple of 32 (64-byte DMA alignment)"
        if pC0 == 0 && pH0 == 0 && pW0 == 0 && pC1 == 0 && pH1 == 0 && pW1 == 0 then
          pure ((nd.outputs[0]!, x) :: envFull)
        else
          let x4 ← if is3D then match evalReshape #[1, c, 1, w] x with | some t4 => pure t4 | none => throw s!"evalOnnxNode: Pad 3D lift failed for {x.shape} -> [1, {c}, 1, {w}]" else pure x
          let curC ← if pC0 > 0 || pC1 > 0 then match evalConcat 1 ((if pC0 > 0 then [mkConstFp16TensorVal [1, pC0, h, w] fillWord] else []) ++ [x4] ++ (if pC1 > 0 then [mkConstFp16TensorVal [1, pC1, h, w] fillWord] else [])) with | some next => pure next | none => throw s!"evalOnnxNode: Pad C-axis concat failed for shape {x4.shape} pads=[{pC0}, {pC1}]" else pure x4
          let curH ← if pH0 > 0 || pH1 > 0 then match evalConcat 2 ((if pH0 > 0 then [mkConstFp16TensorVal [1, cOut, pH0, w] fillWord] else []) ++ [curC] ++ (if pH1 > 0 then [mkConstFp16TensorVal [1, cOut, pH1, w] fillWord] else [])) with | some next => pure next | none => throw s!"evalOnnxNode: Pad H-axis concat failed for shape {curC.shape} pads=[{pH0}, {pH1}]" else pure curC
          let curW ← if pW0 > 0 || pW1 > 0 then match evalConcat 3 ((if pW0 > 0 then [mkConstFp16TensorVal [1, cOut, hOut, pW0] fillWord] else []) ++ [curH] ++ (if pW1 > 0 then [mkConstFp16TensorVal [1, cOut, hOut, pW1] fillWord] else [])) with | some next => pure next | none => throw s!"evalOnnxNode: Pad W-axis concat failed for shape {curH.shape} pads=[{pW0}, {pW1}]" else pure curH
          let y ← if is3D then match evalReshape #[1, cOut, wOut] curW with | some y3 => pure y3 | none => throw s!"evalOnnxNode: Pad 3D unlift failed for {curW.shape} -> [1, {cOut}, {wOut}]" else pure curW
          pure ((nd.outputs[0]!, y) :: envFull)) = Except.ok ((nd.outputs[0]!, y) :: envFull) := by
    intro is3D c h w pC0 pH0 pW0 pC1 pH1 pW1 hF
    cases hCOpt : (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) with
    | none =>
      simp only [hCOpt, except_bind_pure] at hF ⊢
      exact pad_after_fill_lift nd.outputs[0]! x is3D c h w pC0 pH0 pW0 pC1 pH1 pW1 0x0000 envSub envFull envSub' hF
    | some cvName =>
      simp only [hCOpt] at hF ⊢
      ((try dsimp only at hF); obtain ⟨hFi, hFb⟩ := except_ite_throw_any hF)
      have hFiF : (onnxFp16InitLookup fp16Full cvName).isNone = false := by
        cases h0 : onnxFp16InitLookup fp16Sub cvName with | none => simp [h0] at hFi | some _ => simp [hFp _ _ h0]
      simp only [hFiF, Bool.false_eq_true, ↓reduceIte]
      cases hCv : onnxValEnvLookup envSub cvName with
      | none => simp [hCv, throw, MonadExcept.throw, bind, Except.bind] at hFb
      | some cv =>
        simp only [hCv] at hFb; simp only [hEnv _ _ hCv]
        rcases cv with ⟨cvSh, cvData⟩; dsimp only at hFb ⊢
        split at hFb
        · ((try dsimp only at hFb); obtain ⟨hN, hFc⟩ := except_ite_throw_any hFb); simp only [hN, Bool.false_eq_true, ↓reduceIte, except_bind_pure] at hFc ⊢
          exact pad_after_fill_lift nd.outputs[0]! x is3D c h w pC0 pH0 pW0 pC1 pH1 pW1 _ envSub envFull envSub' hFc
        · ((try dsimp only at hFb); obtain ⟨hN, hFc⟩ := except_ite_throw_any hFb); simp only [hN, Bool.false_eq_true, ↓reduceIte, except_bind_pure] at hFc ⊢
          exact pad_after_fill_lift nd.outputs[0]! x is3D c h w pC0 pH0 pW0 pC1 pH1 pW1 _ envSub envFull envSub' hFc
        · simp only [throw, MonadExcept.throw, bind, Except.bind] at hFb; cases hFb
  have hXFull := hEnv _ _ hX
  rcases x with ⟨xSh, xData⟩; dsimp only at h10 hXFull ⊢
  split at h10
  · ((try dsimp only at h10); obtain ⟨hR, h10b⟩ := except_ite_throw_any h10); rw [except_bind_pure] at h10b
    ((try dsimp only at h10b); obtain ⟨pNat, hPN, h11⟩ := except_bind_ok h10b); simp only [Bool.false_eq_true, ↓reduceIte] at h11
    split at h11
    · ((try dsimp only at h11); obtain ⟨hB0, h12⟩ := except_ite_throw_any h11); rw [except_bind_pure] at h12
      obtain ⟨y, hy, hFullBody⟩ := hAfterPads false _ _ _ _ _ _ _ _ _ h12
      refine ⟨y, hy, ?_⟩
      unfold evalOnnxPad
      refine ite_prop_false_eq_b hOp11 ?_
      refine ite_bool_false_eq_b hIO ?_
      refine except_bind_eq_of_ok_b hAt ?_
      refine ite_bool_false_eq_b hNe ?_
      refine ite_bool_false_eq_b hNDf ?_
      rw [hXFull, hPs]
      refine ite_bool_false_eq_b h1D ?_
      refine ite_bool_false_eq_b hR ?_
      refine except_bind_eq_of_ok_b rfl ?_
      refine except_bind_eq_of_ok_b hPN ?_
      refine ite_bool_false_eq_b rfl ?_
      refine ite_bool_false_eq_b hB0 ?_
      refine except_bind_eq_of_ok_b rfl ?_
      exact hFullBody
    · simp only [throw, MonadExcept.throw, bind, Except.bind] at h11; cases h11
  · ((try dsimp only at h10); obtain ⟨hR, h10b⟩ := except_ite_throw_any h10); rw [except_bind_pure] at h10b
    ((try dsimp only at h10b); obtain ⟨pNat, hPN, h11⟩ := except_bind_ok h10b); simp only [↓reduceIte] at h11
    split at h11
    · ((try dsimp only at h11); obtain ⟨hB0, h12⟩ := except_ite_throw_any h11); rw [except_bind_pure] at h12
      obtain ⟨y, hy, hFullBody⟩ := hAfterPads true _ 1 _ _ 0 _ _ 0 _ h12
      refine ⟨y, hy, ?_⟩
      unfold evalOnnxPad
      refine ite_prop_false_eq_b hOp11 ?_
      refine ite_bool_false_eq_b hIO ?_
      refine except_bind_eq_of_ok_b hAt ?_
      refine ite_bool_false_eq_b hNe ?_
      refine ite_bool_false_eq_b hNDf ?_
      rw [hXFull, hPs]
      refine ite_bool_false_eq_b h1D ?_
      refine ite_bool_false_eq_b hR ?_
      refine except_bind_eq_of_ok_b rfl ?_
      refine except_bind_eq_of_ok_b hPN ?_
      refine ite_bool_true_eq_b rfl ?_
      refine ite_bool_false_eq_b hB0 ?_
      refine except_bind_eq_of_ok_b rfl ?_
      exact hFullBody
    · simp only [throw, MonadExcept.throw, bind, Except.bind] at h11; cases h11
  · simp only [throw, MonadExcept.throw, bind, Except.bind] at h10; cases h10

private theorem evalOnnxPad_out {opset : Int} {fp16 : List OnnxInitSpec} {i64 : OnnxInt64InitMap}
    {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxPad opset fp16 i64 env nd = .ok env') :
    nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
    (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
    ∃ y, env' = (nd.outputs[0]!, y) :: env := by
  have hUnf := h
  unfold evalOnnxPad at hUnf
  ((try dsimp only at hUnf); obtain ⟨_, h1⟩ := except_ite_prop_throw_any hUnf); ((try dsimp only at h1); obtain ⟨hIO, h2⟩ := except_ite_throw_any h1)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  ((try dsimp only at h2); obtain ⟨_, _, h3⟩ := except_bind_ok h2); ((try dsimp only at h3); obtain ⟨hNe, h4⟩ := except_ite_throw_any h3); ((try dsimp only at h4); obtain ⟨hND, h5⟩ := except_ite_throw_any h4)
  have hND' : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
    simp only [Bool.or_eq_false_iff] at hND; exact hND.1
  have hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup env nm).isSome = false := by
    intro nm hM; rw [array_toList_singleton hOut, List.mem_singleton] at hM; subst hM; exact hND'
  obtain ⟨y, hy, _⟩ := evalOnnxPad_lift (fun _ _ h => h) (fun _ _ h => h) hFrOut h
  exact ⟨hOut, hNe, hND', y, hy⟩

private theorem evalOnnxSingleEnvOp_out_aux
    (opset : Int) (fp16 : List OnnxInitSpec) (i64 : OnnxInt64InitMap)
    {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxReduceMean opset i64 env nd = .ok env' ∨
         evalOnnxSoftmax opset env nd = .ok env' ∨
         evalOnnxLayerNorm opset env nd = .ok env' ∨
         evalOnnxRmsNorm opset env nd = .ok env' ∨
         evalOnnxGroupNorm opset fp16 env nd = .ok env' ∨
         evalOnnxBatchNorm opset fp16 env nd = .ok env' ∨
         evalOnnxPool "MaxPool" .max env nd = .ok env' ∨
         evalOnnxPool "AveragePool" .avg env nd = .ok env' ∨
         evalOnnxTranspose env nd = .ok env' ∨
         evalOnnxPad opset fp16 i64 env nd = .ok env' ∨
         evalOnnxMatMul env nd = .ok env') :
    nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
    (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
    ∃ y, env' = (nd.outputs[0]!, y) :: env := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  · exact evalOnnxReduceMean_out h
  · unfold evalOnnxSoftmax at h
    ((try dsimp only at h); obtain ⟨_, h1⟩ := except_ite_prop_throw_any h); ((try dsimp only at h1); obtain ⟨hIO, h2⟩ := except_ite_throw_any h1)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    ((try dsimp only at h2); obtain ⟨_, _, h3⟩ := except_bind_ok h2); ((try dsimp only at h3); obtain ⟨hNe, h4⟩ := except_ite_throw_any h3); ((try dsimp only at h4); obtain ⟨hND, h5⟩ := except_ite_throw_any h4)
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h5 | some _ =>
    simp only [hX] at h5
    ((try dsimp only at h5); obtain ⟨_, h6⟩ := except_ite_throw_any h5)
    ((try dsimp only at h6); obtain ⟨_, _, h7⟩ := except_bind_ok h6); ((try dsimp only at h7); obtain ⟨_, _, h8⟩ := except_bind_ok h7); ((try dsimp only at h8); obtain ⟨_, _, h9⟩ := except_bind_ok h8)
    ((try dsimp only at h9); obtain ⟨_, _, h10⟩ := except_bind_ok h9); ((try dsimp only at h10); obtain ⟨y, _, hP⟩ := except_map_ok h10)
    exact ⟨hOut, hNe, hND, y, hP.symm⟩
  · unfold evalOnnxLayerNorm at h
    ((try dsimp only at h); obtain ⟨_, h1⟩ := except_ite_prop_throw_any h); ((try dsimp only at h1); obtain ⟨hIO, h2⟩ := except_ite_throw_any h1)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    ((try dsimp only at h2); obtain ⟨_, _, h3⟩ := except_bind_ok h2); ((try dsimp only at h3); obtain ⟨_, h3b⟩ := except_ite_throw_any h3); ((try dsimp only at h3b); obtain ⟨_, h3c⟩ := except_ite_throw_any h3b)
    ((try dsimp only at h3c); obtain ⟨hNe, h4⟩ := except_ite_throw_any h3c); ((try dsimp only at h4); obtain ⟨hND, h5⟩ := except_ite_throw_any h4)
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h5 | some x =>
    simp only [hX] at h5
    cases hS : onnxValEnvLookup env nd.inputs[1]! with | none => simp [hS] at h5 | some s =>
    simp only [hS] at h5
    split at h5
    · simp only [except_bind_pure] at h5
      ((try dsimp only at h5); obtain ⟨_, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨_, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7)
      ((try dsimp only at h8); obtain ⟨_, _, h9⟩ := except_bind_ok h8); ((try dsimp only at h9); obtain ⟨_, _, h10⟩ := except_bind_ok h9); ((try dsimp only at h10); obtain ⟨_, _, h11⟩ := except_bind_ok h10)
      ((try dsimp only at h11); obtain ⟨_, _, h12⟩ := except_bind_ok h11); ((try dsimp only at h12); obtain ⟨_, _, h13⟩ := except_bind_ok h12); ((try dsimp only at h13); obtain ⟨_, _, h14⟩ := except_bind_ok h13)
      ((try dsimp only at h14); obtain ⟨_, _, h15⟩ := except_bind_ok h14); ((try dsimp only at h15); obtain ⟨y, _, hP⟩ := except_map_ok h15)
      exact ⟨hOut, hNe, hND, y, hP.symm⟩
    · split at h5
      · simp only [except_bind_pure] at h5
        ((try dsimp only at h5); obtain ⟨_, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨_, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h7b⟩ := except_ite_throw_any h7); ((try dsimp only at h7b); obtain ⟨_, h8⟩ := except_ite_throw_any h7b)
        ((try dsimp only at h8); obtain ⟨_, _, h9⟩ := except_bind_ok h8); ((try dsimp only at h9); obtain ⟨_, _, h10⟩ := except_bind_ok h9); ((try dsimp only at h10); obtain ⟨_, _, h11⟩ := except_bind_ok h10)
        ((try dsimp only at h11); obtain ⟨_, _, h12⟩ := except_bind_ok h11); ((try dsimp only at h12); obtain ⟨_, _, h13⟩ := except_bind_ok h12); ((try dsimp only at h13); obtain ⟨_, _, h14⟩ := except_bind_ok h13)
        ((try dsimp only at h14); obtain ⟨_, _, h15⟩ := except_bind_ok h14); ((try dsimp only at h15); obtain ⟨_, _, h16⟩ := except_bind_ok h15); ((try dsimp only at h16); obtain ⟨y, _, hP⟩ := except_map_ok h16)
        exact ⟨hOut, hNe, hND, y, hP.symm⟩
      · simp only [throw, MonadExcept.throw, bind, Except.bind] at h5; cases h5
  · unfold evalOnnxRmsNorm at h
    ((try dsimp only at h); obtain ⟨_, h1⟩ := except_ite_prop_throw_any h); ((try dsimp only at h1); obtain ⟨hIO, h2⟩ := except_ite_throw_any h1)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    ((try dsimp only at h2); obtain ⟨_, _, h3⟩ := except_bind_ok h2); ((try dsimp only at h3); obtain ⟨_, h3b⟩ := except_ite_throw_any h3); ((try dsimp only at h3b); obtain ⟨_, h3c⟩ := except_ite_throw_any h3b)
    ((try dsimp only at h3c); obtain ⟨hNe, h4⟩ := except_ite_throw_any h3c); ((try dsimp only at h4); obtain ⟨hND, h5⟩ := except_ite_throw_any h4)
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h5 | some _ =>
    simp only [hX] at h5
    cases hS : onnxValEnvLookup env nd.inputs[1]! with | none => simp [hS] at h5 | some _ =>
    simp only [hS] at h5
    ((try dsimp only at h5); obtain ⟨_, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨_, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7)
    ((try dsimp only at h8); obtain ⟨_, _, h9⟩ := except_bind_ok h8); ((try dsimp only at h9); obtain ⟨_, _, h10⟩ := except_bind_ok h9); ((try dsimp only at h10); obtain ⟨_, _, h11⟩ := except_bind_ok h10)
    ((try dsimp only at h11); obtain ⟨_, _, h12⟩ := except_bind_ok h11); ((try dsimp only at h12); obtain ⟨_, _, h13⟩ := except_bind_ok h12); ((try dsimp only at h13); obtain ⟨y, _, hP⟩ := except_map_ok h13)
    exact ⟨hOut, hNe, hND, y, hP.symm⟩
  · exact evalOnnxGroupNorm_out h
  · exact evalOnnxBatchNorm_out h
  · unfold evalOnnxPool at h
    ((try dsimp only at h); obtain ⟨hIO, h1⟩ := except_ite_throw_any h)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    ((try dsimp only at h1); obtain ⟨hNe, h2⟩ := except_ite_throw_any h1); ((try dsimp only at h2); obtain ⟨hND, h3⟩ := except_ite_throw_any h2)
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h3 | some _ =>
    simp only [hX] at h3
    ((try dsimp only at h3); obtain ⟨_, _, h4⟩ := except_bind_ok h3); ((try dsimp only at h4); obtain ⟨_, _, h5⟩ := except_bind_ok h4)
    split at h5
    · rename_i y _; cases h5; exact ⟨hOut, hNe, hND, y, rfl⟩
    · cases h5
  · unfold evalOnnxPool at h
    ((try dsimp only at h); obtain ⟨hIO, h1⟩ := except_ite_throw_any h)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    ((try dsimp only at h1); obtain ⟨hNe, h2⟩ := except_ite_throw_any h1); ((try dsimp only at h2); obtain ⟨hND, h3⟩ := except_ite_throw_any h2)
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h3 | some _ =>
    simp only [hX] at h3
    ((try dsimp only at h3); obtain ⟨_, _, h4⟩ := except_bind_ok h3); ((try dsimp only at h4); obtain ⟨_, _, h5⟩ := except_bind_ok h4)
    split at h5
    · rename_i y _; cases h5; exact ⟨hOut, hNe, hND, y, rfl⟩
    · cases h5
  · unfold evalOnnxTranspose at h
    ((try dsimp only at h); obtain ⟨hIO, h1⟩ := except_ite_throw_any h)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    ((try dsimp only at h1); obtain ⟨_, _, h2⟩ := except_bind_ok h1); ((try dsimp only at h2); obtain ⟨hNe, h3⟩ := except_ite_throw_any h2); ((try dsimp only at h3); obtain ⟨hND, h4⟩ := except_ite_throw_any h3)
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h4 | some _ =>
    simp only [hX] at h4
    ((try dsimp only at h4); obtain ⟨_, _, h5⟩ := except_bind_ok h4)
    split at h5
    · rename_i y _; cases h5; exact ⟨hOut, hNe, hND, y, rfl⟩
    · cases h5
  · exact evalOnnxPad_out h
  · exact evalOnnxMatMul_out h

private theorem evalOnnxUnary_out_aux (opset : Int) {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxSigmoid env nd = .ok env' ∨
         evalOnnxTanh opset env nd = .ok env' ∨
         evalOnnxHardSigmoid env nd = .ok env' ∨
         evalOnnxHardSwish env nd = .ok env' ∨
         evalOnnxGelu opset env nd = .ok env' ∨
         evalOnnxReciprocal env nd = .ok env' ∨
         evalOnnxSqrt env nd = .ok env' ∨
         evalOnnxNeg opset env nd = .ok env') :
    nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
    (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
    ∃ y, env' = (nd.outputs[0]!, y) :: env := by
  rcases h with hU | hU | hU | hU | hU | hU | hU | hU
  · unfold evalOnnxSigmoid at hU
    ((try dsimp only at hU); obtain ⟨hIO, h5⟩ := except_ite_throw_any hU); ((try dsimp only at h5); obtain ⟨_, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨hND, h8⟩ := except_ite_throw_any h7)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h8 | some _ =>
    simp only [hX, except_bind_pure] at h8
    split at h8
    · split at h8
      · rename_i y _; cases h8; exact ⟨hOut, hNe, hND, y, rfl⟩
      · cases h8
    · ((try dsimp only at h8); obtain ⟨y, _, hP⟩ := except_map_ok h8); exact ⟨hOut, hNe, hND, y, hP.symm⟩
  · unfold evalOnnxTanh at hU
    ((try dsimp only at hU); obtain ⟨_, h4b⟩ := except_ite_prop_throw_any hU); ((try dsimp only at h4b); obtain ⟨hIO, h5⟩ := except_ite_throw_any h4b); ((try dsimp only at h5); obtain ⟨_, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨hND, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h8 | some _ =>
    simp only [hX] at h8; ((try dsimp only at h8); obtain ⟨y, _, hP⟩ := except_map_ok h8)
    exact ⟨by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2, hNe, hND, y, hP.symm⟩
  · unfold evalOnnxHardSigmoid at hU
    ((try dsimp only at hU); obtain ⟨hIO, h5⟩ := except_ite_throw_any hU); ((try dsimp only at h5); obtain ⟨_, _, h6⟩ := except_bind_ok h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨hND, h8⟩ := except_ite_throw_any h7)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h8 | some _ =>
    simp only [hX] at h8
    ((try dsimp only at h8); obtain ⟨_, _, h8b⟩ := except_bind_ok h8)
    split at h8b
    · rename_i y _; cases h8b; exact ⟨hOut, hNe, hND, y, rfl⟩
    · cases h8b
  · unfold evalOnnxHardSwish at hU
    ((try dsimp only at hU); obtain ⟨hIO, h5⟩ := except_ite_throw_any hU); ((try dsimp only at h5); obtain ⟨_, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨hND, h8⟩ := except_ite_throw_any h7)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h8 | some _ =>
    simp only [hX] at h8
    ((try dsimp only at h8); obtain ⟨_, _, h8b⟩ := except_bind_ok h8)
    split at h8b
    · split at h8b
      · rename_i y _; cases h8b; exact ⟨hOut, hNe, hND, y, rfl⟩
      · cases h8b
    · cases h8b
  · unfold evalOnnxGelu at hU
    ((try dsimp only at hU); obtain ⟨_, h4b⟩ := except_ite_prop_throw_any hU); ((try dsimp only at h4b); obtain ⟨hIO, h5⟩ := except_ite_throw_any h4b); ((try dsimp only at h5); obtain ⟨_, _, h6⟩ := except_bind_ok h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨hND, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h8 | some _ =>
    simp only [hX] at h8; ((try dsimp only at h8); obtain ⟨y, _, hP⟩ := except_map_ok h8)
    exact ⟨by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2, hNe, hND, y, hP.symm⟩
  · unfold evalOnnxReciprocal at hU
    ((try dsimp only at hU); obtain ⟨hIO, h5⟩ := except_ite_throw_any hU); ((try dsimp only at h5); obtain ⟨_, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨hND, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h8 | some _ =>
    simp only [hX] at h8; ((try dsimp only at h8); obtain ⟨y, _, hP⟩ := except_map_ok h8)
    exact ⟨by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2, hNe, hND, y, hP.symm⟩
  · unfold evalOnnxSqrt at hU
    ((try dsimp only at hU); obtain ⟨hIO, h5⟩ := except_ite_throw_any hU); ((try dsimp only at h5); obtain ⟨_, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨hND, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h8 | some _ =>
    simp only [hX] at h8; ((try dsimp only at h8); obtain ⟨y, _, hP⟩ := except_map_ok h8)
    exact ⟨by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2, hNe, hND, y, hP.symm⟩
  · unfold evalOnnxNeg at hU
    ((try dsimp only at hU); obtain ⟨_, h4b⟩ := except_ite_prop_throw_any hU); ((try dsimp only at h4b); obtain ⟨hIO, h5⟩ := except_ite_throw_any h4b); ((try dsimp only at h5); obtain ⟨_, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨hND, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h8 | some _ =>
    simp only [hX] at h8; ((try dsimp only at h8); obtain ⟨y, _, hP⟩ := except_map_ok h8)
    exact ⟨by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2, hNe, hND, y, hP.symm⟩

theorem onnxShapeToDims?_all_pos {sh : List Nat} {d : TensorDims}
    (h : onnxShapeToDims? sh = some d) : sh.all (· > 0) = true := by
  unfold onnxShapeToDims? at h
  split at h
  · rename_i d0 hL; exact logicalToDims?_all_pos hL
  · have hPosCore := logicalToDims?_all_pos h
    unfold onnxShapeToCoreShape at hPosCore
    cases sh with
    | nil => simp
    | cons a r =>
      cases r with
      | nil => simp at hPosCore ⊢; omega
      | cons b r2 =>
        cases r2 with
        | nil =>
          by_cases h2 : 2 ≤ a ∧ 1 ≤ b
          · simp [h2] at hPosCore ⊢; omega
          · simp [h2] at hPosCore ⊢; exact hPosCore
        | cons c r3 =>
          cases r3 with
          | nil => simpa using hPosCore
          | cons _ _ => exact hPosCore

private theorem evalOnnxNode_implies_extended
    {opset : Int} {fp16 : List OnnxInitSpec} {q : OnnxQuantInitMap}
    {i64 i64' : OnnxInt64InitMap} {deq deq' : OnnxDeqWeightMap}
    {env env' : OnnxValEnv} {nd : OnnxNode}
    (hOpset : opset ≥ 7)
    (hDisj : ∀ nm, (onnxValEnvLookup env nm).isSome = true → (onnxInt64EnvLookup i64 nm).isSome = false)
    (hFp16InEnv : ∀ nm, (onnxFp16InitLookup fp16 nm).isSome = true → (onnxValEnvLookup env nm).isSome = true)
    (hOk : evalOnnxNode opset fp16 q i64 deq env nd = .ok (env', i64', deq')) :
    evalOnnxNodeExtended opset
      ({ fp16Inits := fp16, quantInits := q, int64Inits := i64,
         f32Inits := [], deqEnv := deq, env := env } : OnnxEvalState) nd =
      .ok ({ fp16Inits := fp16, quantInits := q, int64Inits := i64',
             f32Inits := [], deqEnv := deq', env := env' } : OnnxEvalState) ∧
    (∀ nm, (onnxValEnvLookup env' nm).isSome = true → (onnxInt64EnvLookup i64' nm).isSome = false) ∧
    (∀ nm, (onnxFp16InitLookup fp16 nm).isSome = true → (onnxValEnvLookup env' nm).isSome = true) := by
  let st : OnnxEvalState := {
    fp16Inits := fp16, quantInits := q, int64Inits := i64,
    f32Inits := [], deqEnv := deq, env := env
  }
  have hUnf := hOk
  unfold evalOnnxNode at hUnf
  ((try dsimp only at hUnf); obtain ⟨hDom, h1⟩ := except_ite_throw_any hUnf)
  ((try dsimp only at h1); obtain ⟨_, hDI64, h2⟩ := except_bind_ok h1)
  ((try dsimp only at h2); obtain ⟨_, hDQ, h3⟩ := except_bind_ok h2)
  ((try dsimp only at h3); obtain ⟨_, hDDeq, h4⟩ := except_bind_ok h3)
  have hI64Out := checkOutputsDisjointFromInt64_mem hDI64
  have hQOut := checkOutputsDisjointFromQuant_mem hDQ
  have hDeqOut := checkOutputsDisjointFromDeq_mem hDDeq
  have hWild : ∀ (hFr : checkOutputsFreshInState st [] nd.outputs.toList = .ok ()),
      nd.opType ≠ "Constant" ∧ nd.opType ≠ "Shape" ∧ nd.opType ≠ "Identity" ∧
      nd.opType ≠ "Cast" ∧ nd.opType ≠ "ConstantOfShape" ∧ nd.opType ≠ "Expand" ∧
      nd.opType ≠ "Erf" ∧ nd.opType ≠ "Pow" ∧ nd.opType ≠ "Gather" ∧
      nd.opType ≠ "Add" ∧ nd.opType ≠ "Sub" ∧ nd.opType ≠ "Mul" ∧ nd.opType ≠ "Div" ∧
      nd.opType ≠ "Concat" ∧ nd.opType ≠ "Reshape" ∧ nd.opType ≠ "Slice" ∧
      nd.opType ≠ "Unsqueeze" ∧ nd.opType ≠ "Squeeze" ∧ nd.opType ≠ "Split" ∧
      nd.opType ≠ "Conv" ∧ nd.opType ≠ "Pad" ∧
      nd.opType ≠ "LeakyRelu" ∧ nd.opType ≠ "Elu" ∧ nd.opType ≠ "Swish" ∧
      nd.opType ≠ "Abs" ∧ nd.opType ≠ "Exp" ∧ nd.opType ≠ "Sin" ∧ nd.opType ≠ "Cos" ∧
      nd.opType ≠ "PRelu" ∧ nd.opType ≠ "InstanceNormalization" ∧ nd.opType ≠ "Resize" ∧
      nd.opType ≠ "ConvTranspose" →
      evalOnnxNodeExtended opset st nd =
        .ok { st with env := env', int64Inits := i64', deqEnv := deq' } := by
    intro hFr hOps
    rcases hOps with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
      h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩
    unfold evalOnnxNodeExtended
    rw [hDom]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hFr]; simp only [bind, Except.bind, pure, Except.pure, st, hOk]
  generalize hOp : nd.opType = opStr at h4
  split at h4
  -- Relu
  ·
    ((try dsimp only at h4); obtain ⟨hIO, h5⟩ := except_ite_throw_any h4); ((try dsimp only at h5); obtain ⟨_, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨hND, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h8 | some _ =>
    simp only [hX, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h8
    rcases h8 with ⟨rfl, rfl, rfl⟩
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND ⟨_, rfl⟩ hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- Clip
  ·
    ((try dsimp only at h4); obtain ⟨hIO, h5⟩ := except_ite_throw_any h4); ((try dsimp only at h5); obtain ⟨_, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨hND, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h8 | some _ =>
    simp only [hX] at h8
    cases hMn : onnxValEnvLookup env nd.inputs[1]! with | none => simp [hMn] at h8 | some _ =>
    simp only [hMn] at h8
    cases hMx : onnxValEnvLookup env nd.inputs[2]! with | none => simp [hMx] at h8 | some _ =>
    simp only [hMx] at h8
    split at h8
    · ((try dsimp only at h8); obtain ⟨_, _, hP⟩ := except_bind_ok h8); cases hP
      have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
      obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND ⟨_, rfl⟩ hI64Out hQOut hDeqOut hDisj hFp16InEnv
      exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
    · cases h8
  -- Sub
  ·
    ((try dsimp only at h4); obtain ⟨env1, hBin, hPure⟩ := except_bind_ok h4); cases hPure
    obtain ⟨hOut, hNe, hND, hX0, hForm⟩ := evalOnnxPeBinary_out hBin
    have hNotI64 : (onnxInt64EnvLookup i64 nd.inputs[0]!).isSome = false := hDisj _ hX0
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    refine ⟨?_, hD', hF'⟩
    unfold evalOnnxNodeExtended
    simp [bind, Except.bind, pure, Except.pure, hDom, hFr, hOp, hNotI64, hBin]
  -- Add
  ·
    ((try dsimp only at h4); obtain ⟨env1, hBin, hPure⟩ := except_bind_ok h4); cases hPure
    obtain ⟨hOut, hNe, hND, hX0, hForm⟩ := evalOnnxPeBinary_out hBin
    have hNotI64 : (onnxInt64EnvLookup i64 nd.inputs[0]!).isSome = false := hDisj _ hX0
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    refine ⟨?_, hD', hF'⟩
    unfold evalOnnxNodeExtended
    simp [bind, Except.bind, pure, Except.pure, hDom, hFr, hOp, hNotI64, hBin]
  -- Mul
  ·
    ((try dsimp only at h4); obtain ⟨env1, hBin, hPure⟩ := except_bind_ok h4); cases hPure
    obtain ⟨hOut, hNe, hND, hX0, hForm⟩ := evalOnnxPeBinary_out hBin
    have hNotI64 : (onnxInt64EnvLookup i64 nd.inputs[0]!).isSome = false := hDisj _ hX0
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    refine ⟨?_, hD', hF'⟩
    unfold evalOnnxNodeExtended
    simp [bind, Except.bind, pure, Except.pure, hDom, hFr, hOp, hNotI64, hBin]
  -- Div
  ·
    ((try dsimp only at h4); obtain ⟨env1, hBin, hPure⟩ := except_bind_ok h4); cases hPure
    obtain ⟨hOut, hNe, hND, hX0, hForm⟩ := evalOnnxPeBinary_out hBin
    have hNotI64 : (onnxInt64EnvLookup i64 nd.inputs[0]!).isSome = false := hDisj _ hX0
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    refine ⟨?_, hD', hF'⟩
    unfold evalOnnxNodeExtended
    simp [bind, Except.bind, pure, Except.pure, hDom, hFr, hOp, hNotI64, hBin]
  -- Sigmoid
  · ((try dsimp only at h4); obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxUnary_out_aux opset (Or.inl hU)
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- Tanh
  · ((try dsimp only at h4); obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxUnary_out_aux opset (Or.inr (Or.inl hU))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- HardSigmoid
  · ((try dsimp only at h4); obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxUnary_out_aux opset (Or.inr (Or.inr (Or.inl hU)))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- HardSwish
  · ((try dsimp only at h4); obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxUnary_out_aux opset (Or.inr (Or.inr (Or.inr (Or.inl hU))))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- Gelu
  · ((try dsimp only at h4); obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxUnary_out_aux opset (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hU)))))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- Reciprocal
  · ((try dsimp only at h4); obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxUnary_out_aux opset (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hU))))))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- Sqrt
  · ((try dsimp only at h4); obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxUnary_out_aux opset (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hU)))))))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- Neg
  · ((try dsimp only at h4); obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxUnary_out_aux opset (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hU)))))))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- DequantizeLinear
  ·
    ((try dsimp only at h4); obtain ⟨deq1, hDq, hPure⟩ := except_bind_ok h4); cases hPure
    unfold evalOnnxDequantizeLinear at hDq
    ((try dsimp only at hDq); obtain ⟨_, h5⟩ := except_ite_prop_throw_any hDq); ((try dsimp only at h5); obtain ⟨hIO, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨_, _, h6b⟩ := except_bind_ok h6)
    ((try dsimp only at h6b); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6b); ((try dsimp only at h7); obtain ⟨hNotDup, h8Dummy⟩ := except_ite_throw_any h7)
    have hNotEnv : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
      simp only [Bool.or_eq_false_iff] at hNotDup; exact hNotDup.1.1
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    have hList := array_toList_singleton hOut
    have hMem : nd.outputs[0]! ∈ nd.outputs.toList := by rw [hList]; simp
    have hFr : checkOutputsFreshInState st [] nd.outputs.toList = .ok () := by
      rw [hList]
      exact checkOutputsFreshInState_singleton hNe hNotEnv (hI64Out _ hMem hNe) (hQOut _ hMem hNe)
        (by simp [st, onnxF32EnvLookup]) (hDeqOut _ hMem hNe)
    exact ⟨hWild hFr (by simp [hOp]), hDisj, hFp16InEnv⟩
  -- Cast
  ·
    ((try dsimp only at h4); obtain ⟨i641, hCast, hPure⟩ := except_bind_ok h4); cases hPure
    have hCastUnf := hCast; unfold evalOnnxCastQuantToInt64 at hCastUnf
    ((try dsimp only at hCastUnf); obtain ⟨hIO, h6⟩ := except_ite_throw_any hCastUnf)
    ((try dsimp only at h6); obtain ⟨_, hTo, h7⟩ := except_bind_ok h6); ((try dsimp only at h7); obtain ⟨hNe, h8⟩ := except_ite_throw_any h7)
    ((try dsimp only at h8); obtain ⟨hNotDup, h9⟩ := except_ite_throw_any h8)
    have hNotEnv : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
      simp only [Bool.or_eq_false_iff] at hNotDup; exact hNotDup.1.1.1
    cases hQIn : onnxQuantInitLookup q nd.inputs[0]! with | none => simp [hQIn] at h9 | some qInit =>
    simp only [hQIn] at h9
    ((try dsimp only at h9); obtain ⟨_, h10⟩ := except_ite_throw_any h9); ((try dsimp only at h10); obtain ⟨_, h11⟩ := except_ite_throw_any h10)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    have hList := array_toList_singleton hOut
    have hMem : nd.outputs[0]! ∈ nd.outputs.toList := by rw [hList]; simp
    have hFr : checkOutputsFreshInState st [] nd.outputs.toList = .ok () := by
      rw [hList]
      exact checkOutputsFreshInState_singleton hNe hNotEnv (hI64Out _ hMem hNe) (hQOut _ hMem hNe)
        (by simp [st, onnxF32EnvLookup]) (hDeqOut _ hMem hNe)
    have hParseCast : parseOnnxCastTargetAttrAux opset none false nd.attributes.toList = .ok (onnxInt64 : Int) := by
      have hAux : ∀ (as : List OnnxAttribute) (seen : Bool) (sat : Bool),
          parseOnnxCastAttrsAux opset seen sat as = .ok () →
          parseOnnxCastTargetAttrAux opset (if seen then some (onnxInt64 : Int) else none) sat as = .ok (onnxInt64 : Int) := by
        intro as; induction as with
        | nil => intro seen sat hP; cases seen <;> simp [parseOnnxCastAttrsAux, parseOnnxCastTargetAttrAux] at hP ⊢
        | cons a rest ih =>
          intro seen sat hP
          unfold parseOnnxCastAttrsAux at hP; unfold parseOnnxCastTargetAttrAux
          generalize hNm : a.name = aNm at hP ⊢
          split at hP
          · cases seen with
            | true => simp at hP
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_none] at hP ⊢
              split at hP
              · cases hP
              · split at hP
                · cases hP
                · rename_i hTy hVal
                  have hTyF := Bool.eq_false_iff.mpr hTy
                  have hI : a.i = (onnxInt64 : Int) := by
                    have hVF := Bool.eq_false_iff.mpr hVal
                    simpa [bne_eq_false_iff_eq] using hVF
                  simp only [hTyF, Bool.false_eq_true, ↓reduceIte, hI]
                  exact ih true sat hP
          · split at hP
            · cases hP
            · rename_i hOp19
              cases sat with
              | true => simp at hP
              | false =>
                simp only [hOp19, Bool.false_eq_true, ↓reduceIte] at hP ⊢
                split at hP
                · cases hP
                · split at hP
                  · cases hP
                  · rename_i hTy hVal
                    have hTyF := Bool.eq_false_iff.mpr hTy
                    have hValF := Bool.eq_false_iff.mpr hVal
                    simp only [hTyF, hValF, Bool.false_eq_true, ↓reduceIte]
                    exact ih seen true hP
          · cases hP
      unfold parseOnnxCastAttrs at hTo
      exact hAux nd.attributes.toList false false hTo
    have hI64Form : ∃ sp, i64' = (nd.outputs[0]!, sp) :: i64 := by
      cases h11; exact ⟨_, rfl⟩
    obtain ⟨sp, hI64Eq⟩ := hI64Form
    have hNotLt6 : ¬ (opset < 6) := by omega
    refine ⟨?_, ?_, hFp16InEnv⟩
    · unfold evalOnnxNodeExtended evalOnnxCastExtended
      dsimp only [st] at hFr
      simp [bind, Except.bind, pure, Except.pure, hDom, hFr, hOp, hNotLt6, hIO, hParseCast, hQIn, hCast]
    · intro nm hL
      rw [hI64Eq]
      have hNeOut : (nd.outputs[0]! == nm) = false := by
        apply beq_false_of_ne; intro hEq; subst hEq; rw [hNotEnv] at hL; cases hL
      simp [onnxInt64EnvLookup, hNeOut, hDisj nm hL]
  -- Gather
  ·
    ((try dsimp only at h4); obtain ⟨deq1, hG, hPure⟩ := except_bind_ok h4); cases hPure
    have hGUnf := hG; unfold evalOnnxGatherPal at hGUnf
    ((try dsimp only at hGUnf); obtain ⟨hIO, h5⟩ := except_ite_throw_any hGUnf); ((try dsimp only at h5); obtain ⟨_, _, h6⟩ := except_bind_ok h5)
    ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨hNotDup, h8⟩ := except_ite_throw_any h7)
    have hNotEnv : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
      simp only [Bool.or_eq_false_iff] at hNotDup; exact hNotDup.1.1.1
    cases hLut : onnxFp16InitLookup fp16 nd.inputs[0]! with | none => simp [hLut] at h8 | some lutSpec =>
    simp only [hLut] at h8
    split at h8
    · split at h8
      · simp only [except_bind_pure] at h8
        ((try dsimp only at h8); obtain ⟨_, h8b⟩ := except_ite_throw_any h8); ((try dsimp only at h8b); obtain ⟨_, h8c⟩ := except_ite_throw_any h8b)
        cases hIdx : onnxInt64EnvLookup i64 nd.inputs[1]! with | none => simp [hIdx] at h8c | some idxSpec =>
        simp only [hIdx] at h8c
        have hIdxRank : (idxSpec.shape.length <= 1) = false := by
          cases hS : idxSpec.shape with
          | nil => simp [hS, throw, MonadExcept.throw, bind, Except.bind] at h8c
          | cons d0 r0 =>
            cases r0 with
            | nil => simp [hS, throw, MonadExcept.throw, bind, Except.bind] at h8c
            | cons d1 r1 => simp
        have hDataNotI64 : (onnxInt64EnvLookup i64 nd.inputs[0]!).isSome = false :=
          hDisj _ (hFp16InEnv _ (by simp [hLut]))
        have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
        have hList := array_toList_singleton hOut
        have hMem : nd.outputs[0]! ∈ nd.outputs.toList := by rw [hList]; simp
        have hFr : checkOutputsFreshInState st [] nd.outputs.toList = .ok () := by
          rw [hList]
          exact checkOutputsFreshInState_singleton hNe hNotEnv (hI64Out _ hMem hNe) (hQOut _ hMem hNe)
            (by simp [st, onnxF32EnvLookup]) (hDeqOut _ hMem hNe)
        refine ⟨?_, hDisj, hFp16InEnv⟩
        unfold evalOnnxNodeExtended evalOnnxGatherExtended
        dsimp only [st] at hFr
        simp [bind, Except.bind, pure, Except.pure, hDom, hFr, hOp, hIO, hDataNotI64, hIdx, hIdxRank, hG]
      · simp only [throw, MonadExcept.throw, bind, Except.bind] at h8; cases h8
    · simp only [throw, MonadExcept.throw, bind, Except.bind] at h8; cases h8
  -- Conv
  ·
    have hConv3D : ∀ (hG1 : nd.inputs.size ≥ 1) (x0 : TensorVal UInt16)
        (hX0 : onnxValEnvLookup env nd.inputs[0]! = some x0) (hL3 : (x0.shape.length == 3) = true),
        (if (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome) = true then
          evalOnnxConvQuant1D fp16 env deq nd >>= fun env' => pure (env', i64, deq)
         else evalOnnxConv1D fp16 env nd >>= fun env' => pure (env', i64, deq)) = Except.ok (env', i64', deq') →
        evalOnnxNodeExtended opset st nd = .ok { st with env := env', int64Inits := i64', deqEnv := deq' } ∧
        (∀ nm, (onnxValEnvLookup env' nm).isSome = true → (onnxInt64EnvLookup i64' nm).isSome = false) ∧
        (∀ nm, (onnxFp16InitLookup fp16 nm).isSome = true → (onnxValEnvLookup env' nm).isSome = true) := by
      intro hG1 x0 hX0 hL3 hC3
      rcases except_ite_cases hC3 with ⟨_, hC3⟩ | ⟨_, hC3⟩
      · ((try dsimp only at hC3); obtain ⟨env1, hC, hPure⟩ := except_bind_ok hC3); cases hPure
        obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxConvQuant1D_out hC
        obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
        refine ⟨?_, hD', hF'⟩
        unfold evalOnnxNodeExtended
        simp only [bind, Except.bind, pure, Except.pure, st, hDom, Bool.false_eq_true, ↓reduceIte, hFr, hOp, hOk,
          hG1, hX0, hL3, Bool.true_or]
      · ((try dsimp only at hC3); obtain ⟨env1, hC, hPure⟩ := except_bind_ok hC3); cases hPure
        obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxConv1D_out hC
        obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
        refine ⟨?_, hD', hF'⟩
        unfold evalOnnxNodeExtended
        simp only [bind, Except.bind, pure, Except.pure, st, hDom, Bool.false_eq_true, ↓reduceIte, hFr, hOp, hOk,
          hG1, hX0, hL3, Bool.true_or]
    have hConv2D : ∀ (hNot3D : (¬ nd.inputs.size ≥ 1) ∨ onnxValEnvLookup env nd.inputs[0]! = none ∨
        ∃ x0, onnxValEnvLookup env nd.inputs[0]! = some x0 ∧ (x0.shape.length == 3) = false),
        (if (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome) = true then
          evalOnnxConvQuant fp16 env deq nd >>= fun env' => pure (env', i64, deq)
         else evalOnnxConv2D env nd >>= fun env' => pure (env', i64, deq)) = Except.ok (env', i64', deq') →
        evalOnnxNodeExtended opset st nd = .ok { st with env := env', int64Inits := i64', deqEnv := deq' } ∧
        (∀ nm, (onnxValEnvLookup env' nm).isSome = true → (onnxInt64EnvLookup i64' nm).isSome = false) ∧
        (∀ nm, (onnxFp16InitLookup fp16 nm).isSome = true → (onnxValEnvLookup env' nm).isSome = true) := by
      intro hNot3D hC2
      rcases except_ite_cases hC2 with ⟨hDeqW, hC2⟩ | ⟨hDeqF, hC2⟩
      · ((try dsimp only at hC2); obtain ⟨env1, hC, hPure⟩ := except_bind_ok hC2); cases hPure
        obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxConvQuant_out hC
        obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
        refine ⟨?_, hD', hF'⟩
        unfold evalOnnxNodeExtended
        simp only [bind, Except.bind, pure, Except.pure, st, hDom, Bool.false_eq_true, ↓reduceIte, hFr, hOp, hOk,
          hDeqW, Bool.or_true]
      · ((try dsimp only at hC2); obtain ⟨env1, hC, hPure⟩ := except_bind_ok hC2); cases hPure
        obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxConv2D_out hC
        obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
        refine ⟨?_, hD', hF'⟩
        unfold evalOnnxNodeExtended
        rcases hNot3D with hNG1 | hNone | ⟨x0, hX0, hL3F⟩
        · simp only [bind, Except.bind, pure, Except.pure, st, hDom, Bool.false_eq_true, ↓reduceIte, hFr, hOp, hC,
            hNG1, hDeqF, Bool.or_false]
        · by_cases hG1 : nd.inputs.size ≥ 1 <;>
            simp only [bind, Except.bind, pure, Except.pure, st, hDom, Bool.false_eq_true, ↓reduceIte, hFr, hOp, hC,
              hG1, hNone, hDeqF, Bool.or_false]
        · by_cases hG1 : nd.inputs.size ≥ 1 <;>
            simp only [bind, Except.bind, pure, Except.pure, st, hDom, Bool.false_eq_true, ↓reduceIte, hFr, hOp, hC,
              hG1, hX0, hL3F, hDeqF, Bool.or_false]
    by_cases hG1 : nd.inputs.size ≥ 1
    · cases hX0 : onnxValEnvLookup env nd.inputs[0]! with
      | none =>
        simp only [hG1, ↓reduceIte, hX0, Bool.false_eq_true] at h4
        exact hConv2D (Or.inr (Or.inl hX0)) h4
      | some x0 =>
        cases hL3 : (x0.shape.length == 3) with
        | true =>
          simp only [hG1, ↓reduceIte, hX0, hL3] at h4
          exact hConv3D hG1 x0 hX0 hL3 h4
        | false =>
          simp only [hG1, ↓reduceIte, hX0, hL3, Bool.false_eq_true] at h4
          exact hConv2D (Or.inr (Or.inr ⟨x0, hX0, hL3⟩)) h4
    · simp only [hG1, ↓reduceIte, Bool.false_eq_true] at h4
      exact hConv2D (Or.inl hG1) h4
  -- Gemm
  ·
    split at h4
    · ((try dsimp only at h4); obtain ⟨env1, hG, hPure⟩ := except_bind_ok h4); cases hPure
      obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxGemmQuant_out hG
      obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
      exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
    · ((try dsimp only at h4); obtain ⟨env1, hG, hPure⟩ := except_bind_ok h4); cases hPure
      obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxGemm_out hG
      obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
      exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- GlobalAveragePool
  ·
    ((try dsimp only at h4); obtain ⟨hIO, h5⟩ := except_ite_throw_any h4); ((try dsimp only at h5); obtain ⟨_, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨hND, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h8 | some _ =>
    simp only [hX] at h8
    split at h8
    · ((try dsimp only at h8); obtain ⟨_, h9⟩ := except_ite_throw_any h8)
      split at h9
      · rename_i y _; cases h9
        have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
        obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND ⟨y, rfl⟩ hI64Out hQOut hDeqOut hDisj hFp16InEnv
        exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
      · cases h9
    · cases h8
  -- ReduceMean
  · ((try dsimp only at h4); obtain ⟨env1, hEv, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxSingleEnvOp_out_aux opset fp16 i64 (Or.inl hEv)
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- Softmax
  · ((try dsimp only at h4); obtain ⟨env1, hEv, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxSingleEnvOp_out_aux opset fp16 i64 (Or.inr (Or.inl hEv))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- LayerNormalization
  · ((try dsimp only at h4); obtain ⟨env1, hEv, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxSingleEnvOp_out_aux opset fp16 i64 (Or.inr (Or.inr (Or.inl hEv)))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- RMSNormalization
  · ((try dsimp only at h4); obtain ⟨env1, hEv, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxSingleEnvOp_out_aux opset fp16 i64 (Or.inr (Or.inr (Or.inr (Or.inl hEv))))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- GroupNormalization
  · ((try dsimp only at h4); obtain ⟨env1, hEv, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxSingleEnvOp_out_aux opset fp16 i64 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEv)))))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- BatchNormalization
  · ((try dsimp only at h4); obtain ⟨env1, hEv, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxSingleEnvOp_out_aux opset fp16 i64 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEv))))))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- MaxPool
  · ((try dsimp only at h4); obtain ⟨env1, hEv, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxSingleEnvOp_out_aux opset fp16 i64 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEv)))))))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- AveragePool
  · ((try dsimp only at h4); obtain ⟨env1, hEv, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxSingleEnvOp_out_aux opset fp16 i64 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEv))))))))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- Flatten
  ·
    ((try dsimp only at h4); obtain ⟨hIO, h5⟩ := except_ite_throw_any h4); ((try dsimp only at h5); obtain ⟨_, _, h6⟩ := except_bind_ok h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨hND, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h8 | some _ =>
    simp only [hX] at h8
    split at h8
    · ((try dsimp only at h8); obtain ⟨_, h9⟩ := except_ite_throw_any h8); ((try dsimp only at h9); obtain ⟨_, h10⟩ := except_ite_throw_any h9)
      split at h10
      · rename_i y _; cases h10
        have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
        obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND ⟨y, rfl⟩ hI64Out hQOut hDeqOut hDisj hFp16InEnv
        exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
      · cases h10
    · cases h8
  -- Concat
  ·
    ((try dsimp only at h4); obtain ⟨env1, hC, hPure⟩ := except_bind_ok h4); cases hPure
    have hCUnf := hC; unfold evalOnnxConcat at hCUnf
    ((try dsimp only at hCUnf); obtain ⟨hIO, h5⟩ := except_ite_throw_any hCUnf); ((try dsimp only at h5); obtain ⟨_, _, h6⟩ := except_bind_ok h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨hND, h8⟩ := except_ite_throw_any h7)
    ((try dsimp only at h8); obtain ⟨ts, hLu, h9⟩ := except_bind_ok h8)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    have hNotI64 : (onnxInt64EnvLookup i64 nd.inputs[0]!).isSome = false := by
      cases hL : nd.inputs.toList with
      | nil =>
        have hEmp : nd.inputs.isEmpty = true := by
          cases hA : nd.inputs with | mk l => simp [hA] at hL; subst hL; rfl
        simp [hEmp] at hIO
      | cons nm0 restIn =>
        rw [hL] at hLu; unfold lookupOnnxInputs at hLu
        cases hX0 : onnxValEnvLookup env nm0 with
        | none => simp [hX0] at hLu
        | some _ =>
          have hEq0 : nd.inputs[0]! = nm0 := by
            cases hA : nd.inputs with | mk l => simp [hA] at hL; subst hL; rfl
          rw [hEq0]; exact hDisj nm0 (by simp [hX0])
    have hForm : ∃ y, env' = (nd.outputs[0]!, y) :: env := by
      cases ts with
      | nil => cases h9
      | cons t0 restTs =>
        dsimp only at h9
        ((try dsimp only at h9); obtain ⟨_, h10⟩ := except_ite_throw_any h9); ((try dsimp only at h10); obtain ⟨_, h11⟩ := except_ite_throw_any h10)
        split at h11
        · rename_i y _; cases h11; exact ⟨y, rfl⟩
        · cases h11
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    refine ⟨?_, hD', hF'⟩
    unfold evalOnnxNodeExtended
    simp [bind, Except.bind, pure, Except.pure, hDom, hFr, hOp, hNotI64, hC]
  -- Reshape
  ·
    ((try dsimp only at h4); obtain ⟨env1, hR, hPure⟩ := except_bind_ok h4); cases hPure
    have hRUnf := hR; unfold evalOnnxReshape at hRUnf
    ((try dsimp only at hRUnf); obtain ⟨_, h5⟩ := except_ite_prop_throw_any hRUnf); ((try dsimp only at h5); obtain ⟨hIO, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨_, _, h7⟩ := except_bind_ok h6)
    ((try dsimp only at h7); obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨hND, h9⟩ := except_ite_throw_any h8)
    have hND' : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
      simp only [Bool.or_eq_false_iff] at hND; exact hND.1
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h9 | some _ =>
    simp only [hX] at h9
    cases hS : onnxInt64EnvLookup i64 nd.inputs[1]! with | none => simp [hS] at h9 | some _ =>
    simp only [hS] at h9
    ((try dsimp only at h9); obtain ⟨_, h10⟩ := except_ite_throw_any h9); ((try dsimp only at h10); obtain ⟨_, _, h11⟩ := except_bind_ok h10)
    have hForm : ∃ y, env' = (nd.outputs[0]!, y) :: env := by
      split at h11
      · rename_i y _; cases h11; exact ⟨y, rfl⟩
      · cases h11
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    have hNotI64 : (onnxInt64EnvLookup i64 nd.inputs[0]!).isSome = false := hDisj _ (by simp [hX])
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND' hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    refine ⟨?_, hD', hF'⟩
    unfold evalOnnxNodeExtended
    simp [bind, Except.bind, pure, Except.pure, hDom, hFr, hOp, hNotI64, hR]
  -- Transpose
  · ((try dsimp only at h4); obtain ⟨env1, hEv, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxSingleEnvOp_out_aux opset fp16 i64 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEv)))))))))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- Slice
  ·
    ((try dsimp only at h4); obtain ⟨env1, hSl, hPure⟩ := except_bind_ok h4); cases hPure
    have hSlUnf := hSl; unfold evalOnnxSlice at hSlUnf
    ((try dsimp only at hSlUnf); obtain ⟨_, h5⟩ := except_ite_prop_throw_any hSlUnf); ((try dsimp only at h5); obtain ⟨hIO, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨_, h7⟩ := except_ite_throw_any h6)
    ((try dsimp only at h7); obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨hND, h9⟩ := except_ite_throw_any h8)
    have hND' : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
      simp only [Bool.or_eq_false_iff] at hND; exact hND.1
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h9 | some x =>
    simp only [hX] at h9
    ((try dsimp only at h9); obtain ⟨starts, _, h9b⟩ := except_bind_ok h9); ((try dsimp only at h9b); obtain ⟨ends, _, h9c⟩ := except_bind_ok h9b)
    ((try dsimp only at h9c); obtain ⟨_, h10⟩ := except_ite_throw_any h9c); ((try dsimp only at h10); obtain ⟨_, h11⟩ := except_ite_prop_throw_any h10)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    have hForm : ∃ y, env' = (nd.outputs[0]!, y) :: env := by
      split at h11
      · ((try dsimp only at h11); obtain ⟨_, _, ha⟩ := except_bind_ok h11); ((try dsimp only at ha); obtain ⟨_, ha2⟩ := except_ite_throw_any ha); try simp only [except_bind_pure] at ha2
        split at ha2
        · ((try dsimp only at ha2); obtain ⟨_, _, hs⟩ := except_bind_ok ha2); ((try dsimp only at hs); obtain ⟨_, hs2⟩ := except_ite_throw_any hs); try simp only [except_bind_pure] at hs2
          ((try dsimp only at hs2); obtain ⟨_, _, h12⟩ := except_bind_ok hs2); split at h12
          · rename_i y _; cases h12; exact ⟨y, rfl⟩
          · cases h12
        · try simp only [except_bind_pure] at ha2
          ((try dsimp only at ha2); obtain ⟨_, _, h12⟩ := except_bind_ok ha2); split at h12
          · rename_i y _; cases h12; exact ⟨y, rfl⟩
          · cases h12
      · try simp only [except_bind_pure] at h11
        split at h11
        · ((try dsimp only at h11); obtain ⟨_, _, hs⟩ := except_bind_ok h11); ((try dsimp only at hs); obtain ⟨_, hs2⟩ := except_ite_throw_any hs); try simp only [except_bind_pure] at hs2
          ((try dsimp only at hs2); obtain ⟨_, _, h12⟩ := except_bind_ok hs2); split at h12
          · rename_i y _; cases h12; exact ⟨y, rfl⟩
          · cases h12
        · try simp only [except_bind_pure] at h11
          ((try dsimp only at h11); obtain ⟨_, _, h12⟩ := except_bind_ok h11); split at h12
          · rename_i y _; cases h12; exact ⟨y, rfl⟩
          · cases h12
    have hNotI64 : (onnxInt64EnvLookup i64 nd.inputs[0]!).isSome = false := hDisj _ (by simp [hX])
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND' hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    refine ⟨?_, hD', hF'⟩
    unfold evalOnnxNodeExtended
    simp [bind, Except.bind, pure, Except.pure, hDom, hFr, hOp, hNotI64, hSl]
  -- Split
  ·
    ((try dsimp only at h4); obtain ⟨env1, hSp, hPure⟩ := except_bind_ok h4); cases hPure
    unfold evalOnnxSplit at hSp
    ((try dsimp only at hSp); obtain ⟨hOp13, h5⟩ := except_ite_prop_throw_any hSp); ((try dsimp only at h5); obtain ⟨hInSz, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hOutNe, h7⟩ := except_ite_throw_any h6)
    ((try dsimp only at h7); obtain ⟨attrs, hAttrs, h8⟩ := except_bind_ok h7); ((try dsimp only at h8); obtain ⟨_, hSpFr, h8b⟩ := except_bind_ok h8)
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h8b | some x =>
    simp only [hX] at h8b
    ((try dsimp only at h8b); obtain ⟨hRank, h9⟩ := except_ite_throw_any h8b); ((try dsimp only at h9); obtain ⟨hAxRng, h10⟩ := except_ite_throw_any h9); ((try dsimp only at h10); obtain ⟨_, h10b⟩ := except_ite_throw_any h10)
    obtain ⟨hFr, hMemOut⟩ := checkSplitOutputsFresh_implies_state (fp16 := fp16) [] nd.outputs.toList hSpFr
    have hRankOk : (x.shape.length == 0 || !x.shape.all (· > 0)) = false := by
      cases hD : onnxShapeToDims? x.shape with
      | none => simp [hD] at hRank
      | some d =>
        have hPos := onnxShapeToDims?_all_pos hD
        cases hS : x.shape with
        | nil => simp [hS, onnxShapeToDims?, logicalToDims?, onnxShapeToCoreShape] at hD
        | cons _ _ => rw [hS] at hPos; simp [hPos]
    split at h10b
    · rename_i hHasSp
      cases hSpI : onnxInt64EnvLookup i64 nd.inputs[1]! with
      | none => simp [hSpI, throw, MonadExcept.throw, bind, Except.bind] at h10b
      | some spSpec =>
        simp only [hSpI] at h10b
        ((try dsimp only at h10b); obtain ⟨hSp1D, h10c⟩ := except_ite_throw_any h10b); simp only [except_bind_pure] at h10c
        ((try dsimp only at h10c); obtain ⟨sizes, hSizes, h12⟩ := except_bind_ok h10c)
        obtain ⟨hExtOut, hDomOut, hMonoOut⟩ := evalOnnxSplitOutputsAux_eq_extended _ _ _ _ _ _ h12
        refine ⟨?_, ?_, ?_⟩
        · unfold evalOnnxNodeExtended evalOnnxSplitExtended
          simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte, hFr, hOp, hOp13, hInSz, hOutNe, hAttrs, hX, hRankOk, hAxRng, hHasSp, hSpI, hSp1D]
          rw [hSizes]; simp only [hExtOut]
        · intro nm hL
          rcases hDomOut nm hL with hE | hIn
          · exact hDisj nm hE
          · exact (hMemOut nm hIn).2
        · intro nm hF; exact hMonoOut nm (hFp16InEnv nm hF)
    · rename_i hNoSp
      simp only [except_bind_pure] at h10b
      ((try dsimp only at h10b); obtain ⟨sizes, hSizes, h12⟩ := except_bind_ok h10b)
      obtain ⟨hExtOut, hDomOut, hMonoOut⟩ := evalOnnxSplitOutputsAux_eq_extended _ _ _ _ _ _ h12
      refine ⟨?_, ?_, ?_⟩
      · unfold evalOnnxNodeExtended evalOnnxSplitExtended
        simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte, hFr, hOp, hOp13, hInSz, hOutNe, hAttrs, hX, hRankOk, hAxRng, hNoSp]
        rw [hSizes]; simp only [hExtOut]
      · intro nm hL
        rcases hDomOut nm hL with hE | hIn
        · exact hDisj nm hE
        · exact (hMemOut nm hIn).2
      · intro nm hF; exact hMonoOut nm (hFp16InEnv nm hF)
  -- Unsqueeze
  ·
    ((try dsimp only at h4); obtain ⟨env1, hU, hPure⟩ := except_bind_ok h4); cases hPure
    unfold evalOnnxUnsqueeze at hU
    ((try dsimp only at hU); obtain ⟨hOp13, h5⟩ := except_ite_prop_throw_any hU); ((try dsimp only at h5); obtain ⟨hIO, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hAttr0, h7⟩ := except_ite_throw_any h6)
    ((try dsimp only at h7); obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨hND, h9⟩ := except_ite_throw_any h8)
    have hND' : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
      simp only [Bool.or_eq_false_iff] at hND; exact hND.1
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h9 | some x =>
    simp only [hX] at h9
    cases hAx : onnxInt64EnvLookup i64 nd.inputs[1]! with | none => simp [hAx] at h9 | some axSpec =>
    simp only [hAx] at h9
    ((try dsimp only at h9); obtain ⟨hAx1D, h10⟩ := except_ite_throw_any h9); ((try dsimp only at h10); obtain ⟨outSh, hResSh, h11⟩ := except_bind_ok h10)
    unfold resolveOnnxUnsqueezeShape at hResSh
    ((try dsimp only at hResSh); obtain ⟨_, hR1⟩ := except_ite_throw_any hResSh); ((try dsimp only at hR1); obtain ⟨hAxNe, hR2⟩ := except_ite_throw_any hR1); ((try dsimp only at hR2); obtain ⟨_, hR3⟩ := except_ite_throw_any hR2)
    ((try dsimp only at hR3); obtain ⟨sorted, hSort, hR4⟩ := except_bind_ok hR3); ((try dsimp only at hR4); obtain ⟨_, hR5⟩ := except_ite_throw_any hR4); cases hR5
    cases hEr : evalReshape (insertUnitAxesAux 0 sorted (x.shape.length + axSpec.values.size) x.shape).toArray x with
    | none => simp [hEr] at h11
    | some y =>
      simp only [hEr, pure, Except.pure, Except.ok.injEq] at h11; subst h11
      have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
      have hNotI64 : (onnxInt64EnvLookup i64 nd.inputs[0]!).isSome = false := hDisj _ (by simp [hX])
      obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND' ⟨y, rfl⟩ hI64Out hQOut hDeqOut hDisj hFp16InEnv
      have hExtAx : extractOnnxUnsqueezeAxes opset i64 nd = .ok axSpec.values := by
        unfold extractOnnxUnsqueezeAxes
        have hGe13 : opset ≥ 13 := by omega
        simp [hGe13, hIO, hAttr0, hAx, hAx1D]; rfl
      refine ⟨?_, hD', hF'⟩
      unfold evalOnnxNodeExtended evalOnnxUnsqueezeExtended
      simp [bind, Except.bind, pure, Except.pure, hDom, hFr, hOp, hNotI64, hExtAx, hAxNe, hX, hSort, hEr]
  -- Squeeze
  ·
    ((try dsimp only at h4); obtain ⟨env1, hSq, hPure⟩ := except_bind_ok h4); cases hPure
    unfold evalOnnxSqueeze at hSq
    ((try dsimp only at hSq); obtain ⟨hOp13, h5⟩ := except_ite_prop_throw_any hSq); ((try dsimp only at h5); obtain ⟨hIO, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hAttr0, h7⟩ := except_ite_throw_any h6)
    ((try dsimp only at h7); obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨hND, h9⟩ := except_ite_throw_any h8)
    have hND' : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
      simp only [Bool.or_eq_false_iff] at hND; exact hND.1
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h9 | some x =>
    simp only [hX] at h9
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    have hNotI64 : (onnxInt64EnvLookup i64 nd.inputs[0]!).isSome = false := hDisj _ (by simp [hX])
    have hGe13 : opset ≥ 13 := by omega
    split at h9
    · rename_i hHasAx
      cases hAx : onnxInt64EnvLookup i64 nd.inputs[1]! with
      | none => simp [hAx, throw, MonadExcept.throw, bind, Except.bind] at h9
      | some axSpec =>
        simp only [hAx] at h9
        ((try dsimp only at h9); obtain ⟨hAx1D, h9b⟩ := except_ite_throw_any h9); simp only [except_bind_pure] at h9b
        ((try dsimp only at h9b); obtain ⟨outSh, hResSh, h11⟩ := except_bind_ok h9b)
        unfold resolveOnnxSqueezeShape at hResSh
        ((try dsimp only at hResSh); obtain ⟨_, hR1⟩ := except_ite_throw_any hResSh); ((try dsimp only at hR1); obtain ⟨hAxNe, hR2⟩ := except_ite_throw_any hR1); ((try dsimp only at hR2); obtain ⟨sorted, hSort, hR3⟩ := except_bind_ok hR2)
        ((try dsimp only at hR3); obtain ⟨hAll1, hR4⟩ := except_ite_throw_any hR3); simp only [except_bind_pure] at hR4
        ((try dsimp only at hR4); obtain ⟨_, hR5⟩ := except_ite_throw_any hR4); ((try dsimp only at hR5); obtain ⟨_, hR6⟩ := except_ite_throw_any hR5); cases hR6
        cases hEr : evalReshape (dropAxesFromShapeAux 0 sorted x.shape).toArray x with
        | none => simp [hEr] at h11
        | some y =>
          simp only [hEr, pure, Except.pure, Except.ok.injEq] at h11; subst h11
          obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND' ⟨y, rfl⟩ hI64Out hQOut hDeqOut hDisj hFp16InEnv
          have hExtAx : extractOnnxSqueezeAxes opset i64 nd = .ok (some axSpec.values) := by
            unfold extractOnnxSqueezeAxes
            simp [hGe13, hIO, hAttr0, hHasAx, hAx, hAx1D]; rfl
          refine ⟨?_, hD', hF'⟩
          unfold evalOnnxNodeExtended evalOnnxSqueezeExtended
          simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, Bool.and_false, ↓reduceIte, hFr, hOp, hNotI64, hExtAx, hAxNe, hX, hSort, hAll1, hEr]
    · rename_i hNoAx
      simp only [except_bind_pure] at h9
      ((try dsimp only at h9); obtain ⟨outSh, hResSh, h11⟩ := except_bind_ok h9)
      unfold resolveOnnxSqueezeShape at hResSh
      ((try dsimp only at hResSh); obtain ⟨_, hR1⟩ := except_ite_throw_any hResSh); simp only [except_bind_pure] at hR1
      ((try dsimp only at hR1); obtain ⟨_, hR2⟩ := except_ite_throw_any hR1); ((try dsimp only at hR2); obtain ⟨_, hR3⟩ := except_ite_throw_any hR2); cases hR3
      cases hEr : evalReshape (x.shape.filter (· != 1)).toArray x with
      | none => simp [hEr] at h11
      | some y =>
        simp only [hEr, pure, Except.pure, Except.ok.injEq] at h11; subst h11
        obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND' ⟨y, rfl⟩ hI64Out hQOut hDeqOut hDisj hFp16InEnv
        have hExtAx : extractOnnxSqueezeAxes opset i64 nd = .ok none := by
          unfold extractOnnxSqueezeAxes
          simp [hGe13, hIO, hAttr0, hNoAx]; rfl
        refine ⟨?_, hD', hF'⟩
        unfold evalOnnxNodeExtended evalOnnxSqueezeExtended
        simp [bind, Except.bind, pure, Except.pure, hDom, hFr, hOp, hNotI64, hExtAx, hX, hEr]
  -- Pad
  · ((try dsimp only at h4); obtain ⟨env1, hEv, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxSingleEnvOp_out_aux opset fp16 i64 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEv))))))))))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    refine ⟨?_, hD', hF'⟩
    unfold evalOnnxNodeExtended
    simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte, hFr, hOp, hOk]
  -- MatMul
  · ((try dsimp only at h4); obtain ⟨env1, hEv, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxSingleEnvOp_out_aux opset fp16 i64 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hEv))))))))))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- wildcard
  · cases h4

private theorem evalOnnxNodes_implies_extended
    (opset : Int) (fp16 : List OnnxInitSpec) (q : OnnxQuantInitMap)
    (i64 : OnnxInt64InitMap) (deq : OnnxDeqWeightMap) (env : OnnxValEnv)
    (nodes : List OnnxNode)
    {envF : OnnxValEnv} {i64F : OnnxInt64InitMap} {deqF : OnnxDeqWeightMap}
    (hOpset : opset ≥ 7)
    (hDisj : ∀ nm, (onnxValEnvLookup env nm).isSome = true → (onnxInt64EnvLookup i64 nm).isSome = false)
    (hFp16InEnv : ∀ nm, (onnxFp16InitLookup fp16 nm).isSome = true → (onnxValEnvLookup env nm).isSome = true)
    (hOk : evalOnnxNodes opset fp16 q i64 deq env nodes = .ok (envF, i64F, deqF)) :
    evalOnnxNodesExtended opset
      ({ fp16Inits := fp16, quantInits := q, int64Inits := i64,
         f32Inits := [], deqEnv := deq, env := env } : OnnxEvalState) nodes =
      .ok ({ fp16Inits := fp16, quantInits := q, int64Inits := i64F,
             f32Inits := [], deqEnv := deqF, env := envF } : OnnxEvalState) := by
  induction nodes generalizing i64 deq env with
  | nil => cases hOk; rfl
  | cons nd rest ih =>
    unfold evalOnnxNodes at hOk
    obtain ⟨⟨env1, i64_1, deq1⟩, hStep, hRest⟩ := except_bind_ok hOk
    obtain ⟨hExtStep, hDisj1, hFp16_1⟩ := evalOnnxNode_implies_extended hOpset hDisj hFp16InEnv hStep
    unfold evalOnnxNodesExtended
    simp only [bind, Except.bind, hExtStep]
    exact ih i64_1 deq1 env1 hDisj1 hFp16_1 hRest

/-- Any successful extended evaluation `evalOnnxGraphExtended` guarantees identical results
    from the top-level `evalOnnxGraph` entry point (for any valid ONNX opset `≥ 7`). -/
theorem evalOnnxGraph_of_extended {opset : Int} {g : OnnxGraph}
    {inputs outs : Array (Machine.Surface UInt16)}
    (hOpset : opset ≥ 7)
    (hExt : evalOnnxGraphExtended opset g inputs = .ok outs) :
    evalOnnxGraph opset g inputs = .ok outs := by
  unfold evalOnnxGraph
  cases hQ : extractOnnxAllInitSpecsWithQuant g with
  | error _ => exact hExt
  | ok triple =>
    rcases triple with ⟨fp16Inits, int64Inits, quantInits⟩
    have hF32 : extractOnnxAllInitSpecsWithF32 g = .ok (fp16Inits, int64Inits, quantInits, []) :=
      extractOnnxAllInitSpecsWithQuant_implies_f32 hQ
    have hExtUnf := hExt
    unfold evalOnnxGraphExtended at hExtUnf
    obtain ⟨⟨fp16', i64', q', f32'⟩, hF32', hE0⟩ := except_bind_ok hExtUnf
    rw [hF32] at hF32'; cases hF32'
    ((try dsimp only at hE0); obtain ⟨inSpecs, hInSpecs, hE1⟩ := except_bind_ok hE0)
    ((try dsimp only at hE1); obtain ⟨hOutsNe, hE2⟩ := except_ite_throw_any hE1)
    ((try dsimp only at hE2); obtain ⟨envIn, hBuildIn, hE3⟩ := except_bind_ok hE2)
    ((try dsimp only at hE3); obtain ⟨stF, hNodesExt, hE4⟩ := except_bind_ok hE3)
    ((try dsimp only at hE4); obtain ⟨outList, hCollect, hPure⟩ := except_bind_ok hE4)
    cases hPure
    simp only [bind, Except.bind, hInSpecs, hOutsNe, Bool.false_eq_true, ↓reduceIte, hBuildIn]
    cases hStd : evalOnnxNodes opset fp16Inits.toList quantInits int64Inits []
        (buildOnnxInitEnv fp16Inits.toList envIn) g.nodes.toList with
    | error _ => exact hExt
    | ok resStd =>
      rcases resStd with ⟨envStd, i64Std, deqStd⟩
      have hDisj0 : ∀ nm, (onnxValEnvLookup (buildOnnxInitEnv fp16Inits.toList envIn) nm).isSome = true →
          (onnxInt64EnvLookup int64Inits nm).isSome = false := by
        intro nm hL
        cases hI : onnxInt64EnvLookup int64Inits nm with
        | none => rfl
        | some sp =>
          have hMemI64 : nm ∈ int64Inits.map (·.1) := onnxInt64EnvLookup_isSome_mem int64Inits nm (by simp [hI])
          have hF32Copy := hF32
          unfold extractOnnxAllInitSpecsWithF32 at hF32Copy
          obtain ⟨⟨fp16L, i64L, qL, f32L⟩, hAux, hP⟩ := except_bind_ok hF32Copy
          cases hP
          have hNotFp16 : nm ∉ fp16L.map (·.name) := by
            intro hM; exact (extractOnnxAllInitSpecsWithF32Aux_props _ _ hAux).2.2 nm hM hMemI64
          unfold extractOnnxInputSpecs at hInSpecs
          rw [hF32] at hInSpecs
          dsimp only at hInSpecs
          ((try dsimp only at hInSpecs); obtain ⟨_, hIn1⟩ := except_ite_throw_any hInSpecs)
          ((try dsimp only at hIn1); obtain ⟨inL, hInAux, hInP⟩ := except_bind_ok hIn1)
          cases hInP
          have hNotInSpecs : nm ∉ inL.map (·.name) :=
            extractOnnxInputSpecsAux_disjoint _ _ hInAux nm (by simp [hMemI64])
          have hNoneIn : onnxValEnvLookup envIn nm = none :=
            onnxValEnvLookup_buildOnnxInputEnv_none _ _ _ hBuildIn rfl hNotInSpecs
          have hNone0 : onnxValEnvLookup (buildOnnxInitEnv fp16L envIn) nm = none :=
            onnxValEnvLookup_buildOnnxInitEnv_none _ _ hNoneIn hNotFp16
          simp [hNone0] at hL
      have hFp16_0 : ∀ nm, (onnxFp16InitLookup fp16Inits.toList nm).isSome = true →
          (onnxValEnvLookup (buildOnnxInitEnv fp16Inits.toList envIn) nm).isSome = true :=
        fun nm hM => onnxValEnvLookup_buildOnnxInitEnv_isSome_of_mem fp16Inits.toList envIn nm hM
      have hNodesEq := evalOnnxNodes_implies_extended opset fp16Inits.toList quantInits int64Inits []
        (buildOnnxInitEnv fp16Inits.toList envIn) g.nodes.toList hOpset hDisj0 hFp16_0 hStd
      rw [hNodesEq] at hNodesExt
      cases hNodesExt
      simp [hCollect, pure, Except.pure]

-- ============================================================================
-- 3. Environment restriction & `evalOnnxNode` lifting
-- ============================================================================

/-- Restrict `env` to only those bindings whose names appear in `mp`. -/
def restrictOnnxValEnv (mp : OnnxLowerMap) (env : OnnxValEnv) : OnnxValEnv :=
  env.filter fun p => (lookupLowerMap mp p.1).isSome

theorem onnxValEnvLookup_restrictOnnxValEnv (mp : OnnxLowerMap) (env : OnnxValEnv) (nm : String) :
    onnxValEnvLookup (restrictOnnxValEnv mp env) nm =
      if (lookupLowerMap mp nm).isSome then onnxValEnvLookup env nm else none := by
  induction env with
  | nil => simp [restrictOnnxValEnv, onnxValEnvLookup]
  | cons p rest ih =>
    unfold restrictOnnxValEnv
    by_cases hp : (lookupLowerMap mp p.1).isSome = true
    · simp only [List.filter_cons, hp, ↓reduceIte, onnxValEnvLookup]
      by_cases hEq : (p.1 == nm) = true
      · have hNm := beq_iff_eq.mp hEq; subst hNm; simp [hp]
      · simp only [Bool.eq_false_iff.mpr hEq, Bool.false_eq_true, ↓reduceIte]
        exact ih
    · have hpF := Bool.eq_false_iff.mpr hp
      simp only [List.filter_cons, hpF, Bool.false_eq_true, ↓reduceIte]
      change onnxValEnvLookup (restrictOnnxValEnv mp rest) nm = _
      rw [ih]
      by_cases hEq : (p.1 == nm) = true
      · have hNm := beq_iff_eq.mp hEq; subst hNm; simp [hpF]
      · simp [onnxValEnvLookup, Bool.eq_false_iff.mpr hEq]

/-- Agreement predicate for lifting a successful `evalOnnxNode` step from a restricted
    `(fp16Sub, envSub)` to the full `(fp16Full, envFull)`. -/
def OnnxNodeEnvExtends (fp16Sub fp16Full : List OnnxInitSpec) (envSub envFull : OnnxValEnv)
    (outs : List String) : Prop :=
  (∀ nm sp, onnxFp16InitLookup fp16Sub nm = some sp → onnxFp16InitLookup fp16Full nm = some sp) ∧
  (∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv) ∧
  (∀ nm ∈ outs, (onnxValEnvLookup envFull nm).isSome = false)

private theorem lookupOnnxInputs_lift {opName : String} {envSub envFull : OnnxValEnv}
    (hSub : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (names : List String) {ts : List (TensorVal UInt16)}
    (hOk : lookupOnnxInputs opName envSub names = .ok ts) :
    lookupOnnxInputs opName envFull names = .ok ts := by
  induction names generalizing ts with
  | nil => cases hOk; rfl
  | cons nm rest ih =>
    unfold lookupOnnxInputs at hOk ⊢
    cases hL : onnxValEnvLookup envSub nm with
    | none => simp [hL] at hOk
    | some tv =>
      simp only [hL] at hOk
      rw [hSub nm tv hL]
      ((try dsimp only at hOk); obtain ⟨tl, hRec, hPure⟩ := except_bind_ok hOk)
      cases hPure
      simp [bind, Except.bind, pure, Except.pure, ih hRec]

private theorem checkSplitOutputsFresh_lift
    {i64 : OnnxInt64InitMap} {q : OnnxQuantInitMap} {deq : OnnxDeqWeightMap}
    {envSub envFull : OnnxValEnv} (seen names : List String)
    (hFr : ∀ nm ∈ names, (onnxValEnvLookup envFull nm).isSome = false)
    (hOk : checkSplitOutputsFresh i64 q deq envSub seen names = .ok ()) :
    checkSplitOutputsFresh i64 q deq envFull seen names = .ok () := by
  induction names generalizing seen with
  | nil => rfl
  | cons o rest ih =>
    unfold checkSplitOutputsFresh at hOk ⊢
    by_cases hE : o.isEmpty = true
    · simp [hE] at hOk
    · have hEF := Bool.eq_false_iff.mpr hE
      simp only [hEF, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
      by_cases hB : (seen.contains o || (onnxValEnvLookup envSub o).isSome ||
          (onnxInt64EnvLookup i64 o).isSome || (onnxQuantInitLookup q o).isSome ||
          (onnxDeqWeightLookup deq o).isSome) = true
      · simp only [hB, ↓reduceIte] at hOk; cases hOk
      · have hBF := Bool.eq_false_iff.mpr hB
        simp only [hBF, Bool.false_eq_true, ↓reduceIte] at hOk
        simp only [Bool.or_eq_false_iff] at hBF
        obtain ⟨⟨⟨⟨hS, _⟩, hI⟩, hQ⟩, hD⟩ := hBF
        have hEnvO : (onnxValEnvLookup envFull o).isSome = false := hFr o (by simp)
        simp only [hS, hEnvO, hI, hQ, hD, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        exact ih (o :: seen) (fun nm hM => hFr nm (List.mem_cons_of_mem _ hM)) hOk

private theorem evalOnnxSplitOutputsAux_lift (x : TensorVal UInt16) (ax offset : Nat)
    (envSub envFull : OnnxValEnv) (names : List String) (sizes : List Nat)
    {envSub' : OnnxValEnv}
    (hOk : evalOnnxSplitOutputsAux x ax offset envSub names sizes = .ok envSub') :
    ∃ added : OnnxValEnv,
      envSub' = added ++ envSub ∧
      (∀ p ∈ added, p.1 ∈ names) ∧
      evalOnnxSplitOutputsAux x ax offset envFull names sizes = .ok (added ++ envFull) := by
  induction names generalizing offset envSub envFull sizes envSub' with
  | nil =>
    cases sizes with
    | nil => cases hOk; exact ⟨[], rfl, (fun _ hm => by cases hm), rfl⟩
    | cons _ _ => cases hOk
  | cons o rest ih =>
    cases sizes with
    | nil => cases hOk
    | cons sz restSz =>
      unfold evalOnnxSplitOutputsAux at hOk
      dsimp only at hOk
      cases hSl : evalSlice ((Array.replicate x.shape.length 0).set! ax offset)
          (x.shape.toArray.set! ax (offset + sz)) (Array.replicate x.shape.length 1) x with
      | none => rw [hSl] at hOk; cases hOk
      | some y =>
        rw [hSl] at hOk; dsimp only at hOk
        ((try dsimp only at hOk); obtain ⟨hDims, h1⟩ := except_ite_throw_any hOk)
        obtain ⟨added, hEqSub, hMem, hFullRec⟩ := ih (offset + sz) ((o, y) :: envSub) ((o, y) :: envFull) restSz h1
        refine ⟨added ++ [(o, y)], by simpa [List.append_assoc] using hEqSub, fun p hp => ?_, ?_⟩
        · rcases List.mem_append.mp hp with hp1 | hp2
          · exact List.mem_cons_of_mem _ (hMem p hp1)
          · simp only [List.mem_singleton] at hp2; subst hp2; exact List.mem_cons_self
        · unfold evalOnnxSplitOutputsAux
          have hSl' : evalSlice ((Array.replicate x.shape.length 0).setIfInBounds ax offset)
              (x.shape.set ax (offset + sz)).toArray (Array.replicate x.shape.length 1) x = some y := by
            simpa [Array.set!_eq_setIfInBounds, split_slice_args_eq] using hSl
          simpa [hSl', hDims, List.append_assoc] using hFullRec

private theorem evalOnnxPeBinary_lift {opName : String} {op : ElemBinaryOp}
    {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hBin : evalOnnxPeBinary opName op envSub nd = .ok envSub') :
    ∃ y, envSub' = (nd.outputs[0]!, y) :: envSub ∧
      evalOnnxPeBinary opName op envFull nd = .ok ((nd.outputs[0]!, y) :: envFull) := by
  unfold evalOnnxPeBinary at hBin ⊢
  ((try dsimp only at hBin); obtain ⟨hIO, h5⟩ := except_ite_throw_any hBin); ((try dsimp only at h5); obtain ⟨hAt, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7)
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h8 | some x =>
  simp only [hX] at h8
  cases hY : onnxValEnvLookup envSub nd.inputs[1]! with | none => simp [hY] at h8 | some y =>
  simp only [hY] at h8
  cases hB : onnxBroadcastShape? x.shape y.shape with | none => simp [hB] at h8 | some bs =>
  simp only [hB] at h8
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false := by
    have hList := array_toList_singleton hOut
    exact hFrOut _ (by rw [hList]; simp)
  cases hEv : evalCoreBinaryVal op x y { shape := bs.toArray, dtype := .fp16 } with
  | some ys =>
    cases ys with
    | cons z zs =>
      cases zs with
      | nil =>
        simp only [hEv, pure, Except.pure, Except.ok.injEq] at h8
        exact ⟨z, h8.symm, by simp [hIO, hAt, hNe, hFr0, hEnv _ _ hX, hEnv _ _ hY, hB, hEv]; rfl⟩
      | cons _ _ =>
        simp only [hEv] at h8
        cases hFb : evalOnnxPeBinary2DFallback op x y bs with
        | none => simp [hFb] at h8
        | some z =>
          simp only [hFb, pure, Except.pure, Except.ok.injEq] at h8
          exact ⟨z, h8.symm, by simp [hIO, hAt, hNe, hFr0, hEnv _ _ hX, hEnv _ _ hY, hB, hEv, hFb]; rfl⟩
    | nil =>
      simp only [hEv] at h8
      cases hFb : evalOnnxPeBinary2DFallback op x y bs with
      | none => simp [hFb] at h8
      | some z =>
        simp only [hFb, pure, Except.pure, Except.ok.injEq] at h8
        exact ⟨z, h8.symm, by simp [hIO, hAt, hNe, hFr0, hEnv _ _ hX, hEnv _ _ hY, hB, hEv, hFb]; rfl⟩
  | none =>
    simp only [hEv] at h8
    cases hFb : evalOnnxPeBinary2DFallback op x y bs with
    | none => simp [hFb] at h8
    | some z =>
      simp only [hFb, pure, Except.pure, Except.ok.injEq] at h8
      exact ⟨z, h8.symm, by simp [hIO, hAt, hNe, hFr0, hEnv _ _ hX, hEnv _ _ hY, hB, hEv, hFb]; rfl⟩

private theorem evalOnnxConv1DExtended_lift {attrs : OnnxConv1DAttrs} {cin win cout cinW : Nat}
    {x w : TensorVal UInt16} {b? : Option (TensorVal UInt16)} {outName : String}
    {envSub envSub' envFull : OnnxValEnv}
    (h : evalOnnxConv1DExtended attrs cin win cout cinW x w b? outName envSub = .ok envSub') :
    ∃ y, envSub' = [(outName, y)] ++ envSub ∧
      evalOnnxConv1DExtended attrs cin win cout cinW x w b? outName envFull = .ok ([(outName, y)] ++ envFull) := by
  unfold evalOnnxConv1DExtended at h ⊢
  ((try dsimp only at h); obtain ⟨rc, hRc, h1⟩ := except_bind_ok h)
  rw [hRc]; simp only [except_bind_ok_eq]
  cases hx4 : evalReshape #[1, cin, 1, win] x with | none => simp [hx4] at h1 | some x4 =>
  simp only [hx4] at h1 ⊢
  cases hxT : evalTranspose #[0, 1, 3, 2] x4 with | none => simp [hxT] at h1 | some xT =>
  simp only [hxT] at h1 ⊢
  cases hw4 : evalReshape #[cout, cinW, rc.k, 1] w with | none => simp [hw4] at h1 | some w4 =>
  simp only [hw4] at h1 ⊢
  by_cases hSt : (rc.stride == 1 || rc.stride == 2) = true
  · simp only [hSt, ↓reduceIte] at h1 ⊢
    cases hEv : evalCoreConvVal rc.k 1 rc.stride 1 #[rc.pl, 0, rc.pr, 0] rc.groups .none xT w4 b? { shape := #[1, cout, rc.hout, 1], dtype := .fp16 } with
    | none => simp [hEv, throw, MonadExcept.throw, bind, Except.bind] at h1
    | some ys =>
      cases ys with
      | nil => simp [hEv, throw, MonadExcept.throw, bind, Except.bind] at h1
      | cons yT rest =>
        cases rest with
        | nil =>
          simp only [hEv, except_bind_pure] at h1 ⊢
          cases hy4 : evalTranspose #[0, 1, 3, 2] yT with | none => simp [hy4] at h1 | some y4 =>
          simp only [hy4] at h1 ⊢
          cases hy : evalReshape #[1, cout, rc.hout] y4 with | none => simp [hy] at h1 | some y =>
          simp only [hy, pure, Except.pure, Except.ok.injEq] at h1 ⊢; exact ⟨y, h1.symm, rfl⟩
        | cons _ _ => simp [hEv, throw, MonadExcept.throw, bind, Except.bind] at h1
  · simp only [hSt, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    cases hEv : evalCoreConvVal rc.k 1 1 1 #[rc.pl, 0, rc.pr, 0] rc.groups .none xT w4 b? { shape := #[1, cout, rc.hfull, 1], dtype := .fp16 } with
    | none => simp [hEv, throw, MonadExcept.throw, bind, Except.bind] at h1
    | some ys =>
      cases ys with
      | nil => simp [hEv, throw, MonadExcept.throw, bind, Except.bind] at h1
      | cons yFull rest =>
        cases rest with
        | nil =>
          simp only [hEv] at h1 ⊢
          cases hSl : evalSlice #[0, 0, 0, 0] #[1, cout, (rc.hout - 1) * rc.stride + 1, 1] #[1, 1, rc.stride, 1] yFull with
          | none => simp [hSl, throw, MonadExcept.throw, bind, Except.bind] at h1
          | some yT =>
            simp only [hSl, except_bind_pure] at h1 ⊢
            cases hy4 : evalTranspose #[0, 1, 3, 2] yT with | none => simp [hy4] at h1 | some y4 =>
            simp only [hy4] at h1 ⊢
            cases hy : evalReshape #[1, cout, rc.hout] y4 with | none => simp [hy] at h1 | some y =>
            simp only [hy, pure, Except.pure, Except.ok.injEq] at h1 ⊢; exact ⟨y, h1.symm, rfl⟩
        | cons _ _ => simp [hEv, throw, MonadExcept.throw, bind, Except.bind] at h1

private theorem evalOnnxConvQuant1D_lift {fp16Sub fp16Full : List OnnxInitSpec}
    {envSub envSub' envFull : OnnxValEnv} {deq : OnnxDeqWeightMap} {nd : OnnxNode}
    (hFp : ∀ nm sp, onnxFp16InitLookup fp16Sub nm = some sp → onnxFp16InitLookup fp16Full nm = some sp)
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hC : evalOnnxConvQuant1D fp16Sub envSub deq nd = .ok envSub') :
    ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxConvQuant1D fp16Full envFull deq nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxConvQuant1D at hC ⊢
  ((try dsimp only at hC); obtain ⟨hIO, h5⟩ := except_ite_throw_any hC); ((try dsimp only at h5); obtain ⟨hNe, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hND, h7⟩ := except_ite_throw_any h6)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false :=
    hFrOut _ (by rw [array_toList_singleton hOut]; simp)
  have hNDf : ((onnxValEnvLookup envFull nd.outputs[0]!).isSome || (onnxDeqWeightLookup deq nd.outputs[0]!).isSome) = false := by
    simp only [Bool.or_eq_false_iff] at hND ⊢; exact ⟨hFr0, hND.2⟩
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h7 | some x =>
  simp only [hX] at h7
  cases hW : onnxDeqWeightLookup deq nd.inputs[1]! with | none => simp [hW] at h7 | some w =>
  simp only [hW] at h7
  simp only [hIO, hNe, hNDf, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hX, hW]
  rcases x with ⟨xSh, xData⟩; rcases w with ⟨wSh, wQ, wW⟩; dsimp only at h7 ⊢
  split at h7
  · ((try dsimp only at h7); obtain ⟨hK, h8⟩ := except_ite_throw_any h7); simp only [hK, Bool.false_eq_true, ↓reduceIte]
    cases hBOpt : (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) with
    | none =>
      simp only [hBOpt, except_bind_pure] at h8 ⊢
      ((try dsimp only at h8); obtain ⟨a, hA, h9⟩ := except_bind_ok h8); ((try dsimp only at h9); obtain ⟨rc, hRc, h10⟩ := except_bind_ok h9)
      ((try dsimp only at h10); obtain ⟨h1, h11⟩ := except_ite_throw_any h10); ((try dsimp only at h11); obtain ⟨h2, h12⟩ := except_ite_throw_any h11); ((try dsimp only at h12); obtain ⟨h3, h13⟩ := except_ite_throw_any h12); ((try dsimp only at h13); obtain ⟨h4b, h14⟩ := except_ite_throw_any h13)
      rw [hA]; simp only [except_bind_ok_eq]
      rw [hRc]; simp only [except_bind_ok_eq, h1, h2, h3, h4b, Bool.false_eq_true, ↓reduceIte]
      split at h14
      · split at h14
        · split at h14
          · split at h14
            · rename_i y _; cases h14; exact ⟨y, rfl, rfl⟩
            · cases h14
          · cases h14
        · cases h14
      · cases h14
    | some bn =>
      simp only [hBOpt] at h8 ⊢
      cases hBs : onnxFp16InitLookup fp16Sub bn with
      | none => simp [hBs, throw, MonadExcept.throw, bind, Except.bind] at h8
      | some bSp =>
        simp only [hBs] at h8
        cases hBv : onnxValEnvLookup envSub bn with
        | none => simp [hBv, throw, MonadExcept.throw, bind, Except.bind] at h8
        | some b =>
          simp only [hBv, except_bind_pure] at h8
          simp only [hFp _ _ hBs, hEnv _ _ hBv, except_bind_pure]
          ((try dsimp only at h8); obtain ⟨a, hA, h9⟩ := except_bind_ok h8); ((try dsimp only at h9); obtain ⟨rc, hRc, h10⟩ := except_bind_ok h9)
          ((try dsimp only at h10); obtain ⟨h1, h11⟩ := except_ite_throw_any h10); ((try dsimp only at h11); obtain ⟨h2, h12⟩ := except_ite_throw_any h11); ((try dsimp only at h12); obtain ⟨h3, h13⟩ := except_ite_throw_any h12); ((try dsimp only at h13); obtain ⟨h4b, h14⟩ := except_ite_throw_any h13)
          rw [hA]; simp only [except_bind_ok_eq]
          rw [hRc]; simp only [except_bind_ok_eq, h1, h2, h3, h4b, Bool.false_eq_true, ↓reduceIte]
          split at h14
          · split at h14
            · split at h14
              · split at h14
                · rename_i y _; cases h14; exact ⟨y, rfl, rfl⟩
                · cases h14
              · cases h14
            · cases h14
          · cases h14
  · cases h7

private theorem except_ite_else_throw {ε β : Type} {c : Bool} {e : ε}
    {k : Except ε β} {r : β}
    (h : (if c = true then k else throw e) = .ok r) :
    c = true ∧ k = .ok r := by
  cases c with | true => exact ⟨rfl, h⟩ | false => cases h

private theorem evalOnnxConv1D_lift {fp16Sub fp16Full : List OnnxInitSpec}
    {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hFp : ∀ nm sp, onnxFp16InitLookup fp16Sub nm = some sp → onnxFp16InitLookup fp16Full nm = some sp)
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hC : evalOnnxConv1D fp16Sub envSub nd = .ok envSub') :
    ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxConv1D fp16Full envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxConv1D at hC ⊢
  ((try dsimp only at hC); obtain ⟨hIO, h5⟩ := except_ite_throw_any hC); ((try dsimp only at h5); obtain ⟨hNe, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨_, h7⟩ := except_ite_throw_any h6)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false :=
    hFrOut _ (by rw [array_toList_singleton hOut]; simp)
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h7 | some x =>
  simp only [hX] at h7
  ((try dsimp only at h7); obtain ⟨hWF, h7b⟩ := except_ite_throw_any h7)
  have hWFf : (onnxFp16InitLookup fp16Full nd.inputs[1]!).isNone = false := by
    cases hW0 : onnxFp16InitLookup fp16Sub nd.inputs[1]! with
    | none => simp [hW0] at hWF
    | some sp => simp [hFp _ _ hW0]
  cases hW : onnxValEnvLookup envSub nd.inputs[1]! with | none => simp [hW] at h7b | some w =>
  simp only [hW] at h7b
  simp only [hIO, hNe, hFr0, hWFf, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hX, hEnv _ _ hW]
  rcases x with ⟨xSh, xData⟩; rcases w with ⟨wSh, wData⟩; dsimp only at h7b ⊢
  cases hBOpt : (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) with
  | none =>
    simp only [hBOpt, except_bind_pure] at h7b ⊢
    ((try dsimp only at h7b); obtain ⟨a, hA, h8⟩ := except_bind_ok h7b); rw [hA]; simp only [except_bind_ok_eq]
    split at h8
    · split at h8
      · split at h8
        · split at h8
          · cases h8; exact ⟨_, rfl, rfl⟩
          · cases h8
        · cases h8
      · obtain ⟨hExt, h8b⟩ := except_ite_else_throw h8
        simp only [hExt, ↓reduceIte]
        exact evalOnnxConv1DExtended_lift h8b
    · cases h8
  | some bn =>
    simp only [hBOpt] at h7b ⊢
    ((try dsimp only at h7b); obtain ⟨hBF, h7c⟩ := except_ite_throw_any h7b)
    have hBFf : (onnxFp16InitLookup fp16Full bn).isNone = false := by
      cases hB0 : onnxFp16InitLookup fp16Sub bn with
      | none => simp [hB0] at hBF
      | some sp => simp [hFp _ _ hB0]
    cases hBv : onnxValEnvLookup envSub bn with
    | none => simp [hBv, throw, MonadExcept.throw, bind, Except.bind] at h7c
    | some b =>
      simp only [hBv, except_bind_pure] at h7c
      simp only [hBFf, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hBv, except_bind_pure]
      ((try dsimp only at h7c); obtain ⟨a, hA, h8⟩ := except_bind_ok h7c); rw [hA]; simp only [except_bind_ok_eq]
      split at h8
      · split at h8
        · split at h8
          · split at h8
            · cases h8; exact ⟨_, rfl, rfl⟩
            · cases h8
          · cases h8
        · obtain ⟨hExt, h8b⟩ := except_ite_else_throw h8
          simp only [hExt, ↓reduceIte]
          exact evalOnnxConv1DExtended_lift h8b
      · cases h8

private theorem evalOnnxConvQuant_lift {fp16Sub fp16Full : List OnnxInitSpec}
    {envSub envSub' envFull : OnnxValEnv} {deq : OnnxDeqWeightMap} {nd : OnnxNode}
    (hFp : ∀ nm sp, onnxFp16InitLookup fp16Sub nm = some sp → onnxFp16InitLookup fp16Full nm = some sp)
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hC : evalOnnxConvQuant fp16Sub envSub deq nd = .ok envSub') :
    ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxConvQuant fp16Full envFull deq nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxConvQuant at hC ⊢
  ((try dsimp only at hC); obtain ⟨hIO, h5⟩ := except_ite_throw_any hC); ((try dsimp only at h5); obtain ⟨hNe, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hND, h7⟩ := except_ite_throw_any h6)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false :=
    hFrOut _ (by rw [array_toList_singleton hOut]; simp)
  have hNDf : ((onnxValEnvLookup envFull nd.outputs[0]!).isSome || (onnxDeqWeightLookup deq nd.outputs[0]!).isSome) = false := by
    simp only [Bool.or_eq_false_iff] at hND ⊢; exact ⟨hFr0, hND.2⟩
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h7 | some x =>
  simp only [hX] at h7
  cases hW : onnxDeqWeightLookup deq nd.inputs[1]! with | none => simp [hW] at h7 | some w =>
  simp only [hW] at h7
  simp only [hIO, hNe, hNDf, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hX, hW]
  split at h7
  · rename_i cout cinW kh kw hWSh; simp only [hWSh]
    ((try dsimp only at h7); obtain ⟨hK, h8⟩ := except_ite_throw_any h7); simp only [hK, Bool.false_eq_true, ↓reduceIte]
    cases hBOpt : (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) with
    | none =>
      simp only [hBOpt, except_bind_pure] at h8 ⊢
      ((try dsimp only at h8); obtain ⟨a, hA, h9⟩ := except_bind_ok h8); ((try dsimp only at h9); obtain ⟨rc, hRc, h10⟩ := except_bind_ok h9)
      ((try dsimp only at h10); obtain ⟨h1, h11⟩ := except_ite_throw_any h10); ((try dsimp only at h11); obtain ⟨h2, h12⟩ := except_ite_throw_any h11); ((try dsimp only at h12); obtain ⟨h3, h13⟩ := except_ite_throw_any h12)
      rw [hA]; simp only [except_bind_ok_eq]
      rw [hWSh] at hRc; rw [hRc]; simp only [except_bind_ok_eq, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
      cases hWd : deqEntryToCoreTensorVal cout cinW kh kw w with | none => simp [hWd] at h13 | some wd =>
      simp only [hWd] at h13 ⊢
      cases hEv : evalCoreConvQuantVal rc.kh rc.kw 1 1 rc.pads 1 .none x wd none { shape := rc.outShape.toArray, dtype := .fp16 } with
      | none => simp [hEv] at h13
      | some ys =>
        cases ys with
        | nil => simp [hEv] at h13
        | cons yQ rest =>
          cases rest with
          | nil =>
            simp only [hEv] at h13 ⊢
            cases hU : unliftFp16Tensor? yQ with | none => simp [hU] at h13 | some y =>
            simp only [hU, pure, Except.pure, Except.ok.injEq] at h13 ⊢; exact ⟨y, h13.symm, rfl⟩
          | cons _ _ => simp [hEv] at h13
    | some bn =>
      simp only [hBOpt] at h8 ⊢
      cases hBs : onnxFp16InitLookup fp16Sub bn with
      | none => simp [hBs, throw, MonadExcept.throw, bind, Except.bind] at h8
      | some bSp =>
        simp only [hBs] at h8
        cases hBv : onnxValEnvLookup envSub bn with
        | none => simp [hBv, throw, MonadExcept.throw, bind, Except.bind] at h8
        | some b =>
          simp only [hBv, except_bind_pure] at h8
          simp only [hFp _ _ hBs, hEnv _ _ hBv, except_bind_pure]
          ((try dsimp only at h8); obtain ⟨a, hA, h9⟩ := except_bind_ok h8); ((try dsimp only at h9); obtain ⟨rc, hRc, h10⟩ := except_bind_ok h9)
          ((try dsimp only at h10); obtain ⟨h1, h11⟩ := except_ite_throw_any h10); ((try dsimp only at h11); obtain ⟨h2, h12⟩ := except_ite_throw_any h11); ((try dsimp only at h12); obtain ⟨h3, h13⟩ := except_ite_throw_any h12)
          rw [hA]; simp only [except_bind_ok_eq]
          rw [hWSh] at hRc; rw [hRc]; simp only [except_bind_ok_eq, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
          cases hWd : deqEntryToCoreTensorVal cout cinW kh kw w with | none => simp [hWd] at h13 | some wd =>
          simp only [hWd] at h13 ⊢
          cases hEv : evalCoreConvQuantVal rc.kh rc.kw 1 1 rc.pads 1 .none x wd (some b) { shape := rc.outShape.toArray, dtype := .fp16 } with
          | none => simp [hEv] at h13
          | some ys =>
            cases ys with
            | nil => simp [hEv] at h13
            | cons yQ rest =>
              cases rest with
              | nil =>
                simp only [hEv] at h13 ⊢
                cases hU : unliftFp16Tensor? yQ with | none => simp [hU] at h13 | some y =>
                simp only [hU, pure, Except.pure, Except.ok.injEq] at h13 ⊢; exact ⟨y, h13.symm, rfl⟩
              | cons _ _ => simp [hEv] at h13
  · cases h7

private theorem evalOnnxConv2D_lift {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hC : evalOnnxConv2D envSub nd = .ok envSub') :
    ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxConv2D envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxConv2D at hC ⊢
  ((try dsimp only at hC); obtain ⟨hIO, h5⟩ := except_ite_throw_any hC); ((try dsimp only at h5); obtain ⟨hNe, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨_, h7⟩ := except_ite_throw_any h6)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false :=
    hFrOut _ (by rw [array_toList_singleton hOut]; simp)
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h7 | some x =>
  simp only [hX] at h7
  cases hW : onnxValEnvLookup envSub nd.inputs[1]! with | none => simp [hW] at h7 | some w =>
  simp only [hW] at h7
  simp only [hIO, hNe, hFr0, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hX, hEnv _ _ hW]
  cases hBOpt : (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) with
  | none =>
    simp only [hBOpt, except_bind_pure] at h7 ⊢
    ((try dsimp only at h7); obtain ⟨a, hA, h8⟩ := except_bind_ok h7); ((try dsimp only at h8); obtain ⟨rc, hRc, h9⟩ := except_bind_ok h8)
    rw [hA]; simp only [except_bind_ok_eq]
    rw [hRc]; simp only [except_bind_ok_eq]
    cases hEv : evalCoreConvVal rc.kh rc.kw rc.sy rc.sx rc.pads rc.groups .none x w none { shape := rc.outShape.toArray, dtype := .fp16 } with
    | none => simp [hEv] at h9
    | some ys =>
      cases ys with
      | nil => simp [hEv] at h9
      | cons y rest =>
        cases rest with
        | nil => simp only [hEv, pure, Except.pure, Except.ok.injEq] at h9; exact ⟨y, h9.symm, rfl⟩
        | cons _ _ => simp [hEv] at h9
  | some bn =>
    simp only [hBOpt] at h7 ⊢
    cases hBv : onnxValEnvLookup envSub bn with
    | none => simp [hBv, throw, MonadExcept.throw, bind, Except.bind] at h7
    | some b =>
      simp only [hBv, except_bind_pure] at h7
      simp only [hEnv _ _ hBv, except_bind_pure]
      ((try dsimp only at h7); obtain ⟨a, hA, h8⟩ := except_bind_ok h7); ((try dsimp only at h8); obtain ⟨rc, hRc, h9⟩ := except_bind_ok h8)
      rw [hA]; simp only [except_bind_ok_eq]
      rw [hRc]; simp only [except_bind_ok_eq]
      cases hEv : evalCoreConvVal rc.kh rc.kw rc.sy rc.sx rc.pads rc.groups .none x w (some b) { shape := rc.outShape.toArray, dtype := .fp16 } with
      | none => simp [hEv] at h9
      | some ys =>
        cases ys with
        | nil => simp [hEv] at h9
        | cons y rest =>
          cases rest with
          | nil => simp only [hEv, pure, Except.pure, Except.ok.injEq] at h9; exact ⟨y, h9.symm, rfl⟩
          | cons _ _ => simp [hEv] at h9

private theorem evalOnnxGemmQuant_lift {fp16Sub fp16Full : List OnnxInitSpec}
    {envSub envSub' envFull : OnnxValEnv} {deq : OnnxDeqWeightMap} {nd : OnnxNode}
    (hFp : ∀ nm sp, onnxFp16InitLookup fp16Sub nm = some sp → onnxFp16InitLookup fp16Full nm = some sp)
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hG : evalOnnxGemmQuant fp16Sub envSub deq nd = .ok envSub') :
    ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxGemmQuant fp16Full envFull deq nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxGemmQuant at hG ⊢
  ((try dsimp only at hG); obtain ⟨hIO, h5⟩ := except_ite_throw_any hG); ((try dsimp only at h5); obtain ⟨_, hAt, h6⟩ := except_bind_ok h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨hND, h8⟩ := except_ite_throw_any h7)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false :=
    hFrOut _ (by rw [array_toList_singleton hOut]; simp)
  have hNDf : ((onnxValEnvLookup envFull nd.outputs[0]!).isSome || (onnxDeqWeightLookup deq nd.outputs[0]!).isSome) = false := by
    simp only [Bool.or_eq_false_iff] at hND ⊢; exact ⟨hFr0, hND.2⟩
  cases hA : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hA] at h8 | some a =>
  simp only [hA] at h8
  cases hB : onnxDeqWeightLookup deq nd.inputs[1]! with | none => simp [hB] at h8 | some b =>
  simp only [hB] at h8
  simp only [hIO, hAt, hNe, hNDf, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hA, hB, bind, Except.bind, pure, Except.pure]
  rcases a with ⟨aSh, aData⟩; rcases b with ⟨bSh, bQ, bW⟩; dsimp only at h8 ⊢
  cases hBOpt : (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) with
  | none =>
    simp only [hBOpt, except_bind_pure] at h8 ⊢
    split at h8
    · ((try dsimp only at h8); obtain ⟨h1, h9⟩ := except_ite_throw_any h8); ((try dsimp only at h9); obtain ⟨h2, h10⟩ := except_ite_throw_any h9); ((try dsimp only at h10); obtain ⟨h3, h11⟩ := except_ite_throw_any h10)
      simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
      split at h11
      · split at h11
        · split at h11
          · rename_i y _; cases h11; exact ⟨y, rfl, rfl⟩
          · cases h11
        · cases h11
      · cases h11
    · cases h8
  | some cn =>
    simp only [hBOpt] at h8 ⊢
    cases hCs : onnxFp16InitLookup fp16Sub cn with
    | none => simp [hCs, throw, MonadExcept.throw, bind, Except.bind] at h8
    | some cSp =>
      simp only [hCs] at h8
      cases hCv : onnxValEnvLookup envSub cn with
      | none => simp [hCv, throw, MonadExcept.throw, bind, Except.bind] at h8
      | some c =>
        simp only [hCv, except_bind_pure] at h8
        simp only [hFp _ _ hCs, hEnv _ _ hCv]
        split at h8
        · ((try dsimp only at h8); obtain ⟨h1, h9⟩ := except_ite_throw_any h8); ((try dsimp only at h9); obtain ⟨h2, h10⟩ := except_ite_throw_any h9); ((try dsimp only at h10); obtain ⟨h3b, h10b⟩ := except_ite_throw_any h10)
          ((try dsimp only at h10b); obtain ⟨h3, h11⟩ := except_ite_throw_any h10b); simp only [h1, h2, h3b, h3, Bool.false_eq_true, ↓reduceIte]
          split at h11
          · split at h11
            · split at h11
              · rename_i y _; cases h11; exact ⟨y, rfl, rfl⟩
              · cases h11
            · cases h11
          · cases h11
        · cases h8

private theorem evalOnnxGemm_lift {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hG : evalOnnxGemm envSub nd = .ok envSub') :
    ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxGemm envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxGemm at hG ⊢
  ((try dsimp only at hG); obtain ⟨hIO, h5⟩ := except_ite_throw_any hG)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false :=
    hFrOut _ (by rw [array_toList_singleton hOut]; simp)
  simp only [hIO, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
  cases hGA : parseOnnxGemmAttrs nd.attributes.toList with
  | ok _ =>
    simp only [hGA] at h5 ⊢
    ((try dsimp only at h5); obtain ⟨hNe, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨_, h7⟩ := except_ite_throw_any h6)
    cases hA : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hA] at h7 | some a =>
    simp only [hA] at h7
    cases hB : onnxValEnvLookup envSub nd.inputs[1]! with | none => simp [hB] at h7 | some b =>
    simp only [hB] at h7
    simp only [hNe, hFr0, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hA, hEnv _ _ hB]
    rcases a with ⟨aSh, aData⟩; rcases b with ⟨bSh, bData⟩; dsimp only at h7 ⊢
    cases hBOpt : (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) with
    | none =>
      simp only [hBOpt, except_bind_pure] at h7 ⊢
      split at h7
      · split at h7
        · cases h7
        · rename_i hCin; simp only [hCin]
          ((try dsimp only at h7); obtain ⟨hC2, h8⟩ := except_ite_throw_any h7); simp only [hC2, Bool.false_eq_true, ↓reduceIte]
          split at h8
          · rename_i y hEv; cases h8; exact ⟨y, rfl, by simp [hEv]⟩
          · cases h8
      · cases h7
    | some cn =>
      simp only [hBOpt] at h7 ⊢
      cases hCv : onnxValEnvLookup envSub cn with
      | none => simp [hCv, throw, MonadExcept.throw, bind, Except.bind] at h7
      | some c =>
        simp only [hCv, except_bind_pure] at h7
        simp only [hEnv _ _ hCv]
        split at h7
        · split at h7
          · cases h7
          · rename_i hCin; simp only [hCin]
            ((try dsimp only at h7); obtain ⟨hC2, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨hC3, h9⟩ := except_ite_throw_any h8)
            simp only [hC2, hC3, Bool.false_eq_true, ↓reduceIte]
            split at h9
            · rename_i y hEv; cases h9; exact ⟨y, rfl, by simp [hEv]⟩
            · cases h9
        · cases h7
  | error _ =>
    simp only [hGA] at h5 ⊢
    cases hGM : parseOnnxGemmMode nd.attributes.toList with
    | error _ => simp [hGM] at h5
    | ok mode =>
      simp only [hGM] at h5 ⊢
      cases mode with
      | staticMatVec => simp at h5
      | dynamicMatMul sc =>
        ((try dsimp only at h5); obtain ⟨hNoC, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7)
        cases hA : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hA] at h8 | some a =>
        simp only [hA] at h8
        cases hB : onnxValEnvLookup envSub nd.inputs[1]! with | none => simp [hB] at h8 | some b =>
        simp only [hB] at h8
        simp only [hNoC, hNe, hFr0, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hA, hEnv _ _ hB]
        rcases a with ⟨aSh, aData⟩; rcases b with ⟨bSh, bData⟩; dsimp only at h8 ⊢
        split at h8
        · split at h8
          · rename_i hGuard; simp only [hGuard, ↓reduceDIte]
            split at h8
            · rename_i y3 hEv; rw [hEv]; dsimp only
              split at h8
              · rename_i hYSh; cases h8
                exact ⟨_, rfl, by simp [hYSh]⟩
              · cases h8
            · cases h8
          · cases h8
        · cases h8

private theorem evalOnnxReduceMean_lift {opset : Int} {i64 : OnnxInt64InitMap}
    {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hR : evalOnnxReduceMean opset i64 envSub nd = .ok envSub') :
    ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxReduceMean opset i64 envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxReduceMean at hR ⊢
  ((try dsimp only at hR); obtain ⟨hOp7, h5⟩ := except_ite_prop_throw_any hR); ((try dsimp only at h5); obtain ⟨hOutB, h6⟩ := except_ite_throw_any h5)
  have hOut : nd.outputs.size = 1 := by simpa [bne_eq_false_iff_eq] using hOutB
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false :=
    hFrOut _ (by rw [array_toList_singleton hOut]; simp)
  simp only [hOp7, hOutB, Bool.false_eq_true, ↓reduceIte]
  by_cases h18 : opset < 18
  · simp only [h18, ↓reduceIte] at h6 ⊢
    ((try dsimp only at h6); obtain ⟨hIn, h6b⟩ := except_ite_throw_any h6); ((try dsimp only at h6b); obtain ⟨at1, hAt, h7⟩ := except_bind_ok h6b)
    ((try dsimp only at h7); obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨hND, h9⟩ := except_ite_throw_any h8)
    have hNDf : ((onnxValEnvLookup envFull nd.outputs[0]!).isSome || (onnxInt64EnvLookup i64 nd.outputs[0]!).isSome) = false := by
      simp only [Bool.or_eq_false_iff] at hND ⊢; exact ⟨hFr0, hND.2⟩
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h9 | some x =>
    simp only [hX, except_bind_pure] at h9
    simp only [hIn, Bool.false_eq_true, ↓reduceIte]
    rw [hAt]; simp only [except_bind_ok_eq, hNe, hNDf, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hX, except_bind_pure]
    rcases except_ite_cases h9 with ⟨hNoop, h'⟩ | ⟨hNoop, h'⟩
    · simp only [hNoop, ↓reduceIte]; cases h'; exact ⟨x, rfl, rfl⟩
    · simp only [hNoop, Bool.false_eq_true, ↓reduceIte]
      rcases except_ite_cases h' with ⟨hEmp, h''⟩ | ⟨hEmp, h''⟩
      · simp only [hEmp, ↓reduceIte]
        (try simp only [except_bind_pure] at h'' ⊢)
        ((try dsimp only at h''); obtain ⟨hSE, h1⟩ := except_ite_throw_any h''); simp only [hSE, Bool.false_eq_true, ↓reduceIte]
        rcases except_ite_cases h1 with ⟨hCb, h1'⟩ | ⟨hCb, h1'⟩
        · simp only [hCb, ↓reduceIte]; (try simp only [except_bind_pure] at h1' ⊢)
          rcases except_ite_cases h1' with ⟨hKd, h2'⟩ | ⟨hKd, h2'⟩
          · simp only [hKd, ↓reduceIte]; cases h2'; exact ⟨x, rfl, rfl⟩
          · simp only [hKd, Bool.false_eq_true, ↓reduceIte]
            (try dsimp only at h2' ⊢)
            revert h2'; split
            · rename_i y hEv; intro h2'; (try simp only [hEv]); cases h2'; exact ⟨y, rfl, rfl⟩
            · intro h2'; cases h2'
        · simp only [hCb, Bool.false_eq_true, ↓reduceIte]
          ((try dsimp only at h1'); obtain ⟨yKeep, hYK, h2⟩ := except_bind_ok h1'); rw [hYK]; simp only [except_bind_ok_eq]
          rcases except_ite_cases h2 with ⟨hKd, h2'⟩ | ⟨hKd, h2'⟩
          · simp only [hKd, ↓reduceIte]; cases h2'; exact ⟨yKeep, rfl, rfl⟩
          · simp only [hKd, Bool.false_eq_true, ↓reduceIte]
            (try dsimp only at h2' ⊢)
            revert h2'; split
            · rename_i y hEv; intro h2'; (try simp only [hEv]); cases h2'; exact ⟨y, rfl, rfl⟩
            · intro h2'; cases h2'
      · simp only [hEmp, Bool.false_eq_true, ↓reduceIte]
        ((try dsimp only at h''); obtain ⟨sa, hSa, hsa⟩ := except_bind_ok h''); rw [hSa]; simp only [except_bind_ok_eq]
        ((try dsimp only at hsa); obtain ⟨hSE, h1⟩ := except_ite_throw_any hsa); simp only [hSE, Bool.false_eq_true, ↓reduceIte]
        rcases except_ite_cases h1 with ⟨hCb, h1'⟩ | ⟨hCb, h1'⟩
        · simp only [hCb, ↓reduceIte]; (try simp only [except_bind_pure] at h1' ⊢)
          rcases except_ite_cases h1' with ⟨hKd, h2'⟩ | ⟨hKd, h2'⟩
          · simp only [hKd, ↓reduceIte]; cases h2'; exact ⟨x, rfl, rfl⟩
          · simp only [hKd, Bool.false_eq_true, ↓reduceIte]
            (try dsimp only at h2' ⊢)
            revert h2'; split
            · rename_i y hEv; intro h2'; (try simp only [hEv]); cases h2'; exact ⟨y, rfl, rfl⟩
            · intro h2'; cases h2'
        · simp only [hCb, Bool.false_eq_true, ↓reduceIte]
          ((try dsimp only at h1'); obtain ⟨yKeep, hYK, h2⟩ := except_bind_ok h1'); rw [hYK]; simp only [except_bind_ok_eq]
          rcases except_ite_cases h2 with ⟨hKd, h2'⟩ | ⟨hKd, h2'⟩
          · simp only [hKd, ↓reduceIte]; cases h2'; exact ⟨yKeep, rfl, rfl⟩
          · simp only [hKd, Bool.false_eq_true, ↓reduceIte]
            (try dsimp only at h2' ⊢)
            revert h2'; split
            · rename_i y hEv; intro h2'; (try simp only [hEv]); cases h2'; exact ⟨y, rfl, rfl⟩
            · intro h2'; cases h2'
  · simp only [h18, ↓reduceIte] at h6 ⊢
    ((try dsimp only at h6); obtain ⟨hIn, h6b⟩ := except_ite_throw_any h6); ((try dsimp only at h6b); obtain ⟨at1, hAt, h7⟩ := except_bind_ok h6b)
    ((try dsimp only at h7); obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨hND, h9⟩ := except_ite_throw_any h8)
    have hNDf : ((onnxValEnvLookup envFull nd.outputs[0]!).isSome || (onnxInt64EnvLookup i64 nd.outputs[0]!).isSome) = false := by
      simp only [Bool.or_eq_false_iff] at hND ⊢; exact ⟨hFr0, hND.2⟩
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h9 | some x =>
    simp only [hX] at h9
    simp only [hIn, Bool.false_eq_true, ↓reduceIte]
    rw [hAt]; simp only [except_bind_ok_eq, hNe, hNDf, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hX]
    by_cases hA2 : (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = true
    · simp only [hA2, ↓reduceIte] at h9 ⊢
      cases hAx : onnxInt64EnvLookup i64 nd.inputs[1]! with
      | none => simp [hAx, throw, MonadExcept.throw, bind, Except.bind] at h9
      | some axSp =>
        simp only [hAx] at h9 ⊢
        ((try dsimp only at h9); obtain ⟨h1D, h9b⟩ := except_ite_throw_any h9); simp only [h1D, Bool.false_eq_true, ↓reduceIte, except_bind_pure] at h9b ⊢
        rcases except_ite_cases h9b with ⟨hNoop, h'⟩ | ⟨hNoop, h'⟩
        · simp only [hNoop, ↓reduceIte]; cases h'; exact ⟨x, rfl, rfl⟩
        · simp only [hNoop, Bool.false_eq_true, ↓reduceIte]
          rcases except_ite_cases h' with ⟨hEmp, h''⟩ | ⟨hEmp, h''⟩
          · simp only [hEmp, ↓reduceIte]
            (try simp only [except_bind_pure] at h'' ⊢)
            ((try dsimp only at h''); obtain ⟨hSE, h1⟩ := except_ite_throw_any h''); simp only [hSE, Bool.false_eq_true, ↓reduceIte]
            rcases except_ite_cases h1 with ⟨hCb, h1'⟩ | ⟨hCb, h1'⟩
            · simp only [hCb, ↓reduceIte]; (try simp only [except_bind_pure] at h1' ⊢)
              rcases except_ite_cases h1' with ⟨hKd, h2'⟩ | ⟨hKd, h2'⟩
              · simp only [hKd, ↓reduceIte]; cases h2'; exact ⟨x, rfl, rfl⟩
              · simp only [hKd, Bool.false_eq_true, ↓reduceIte]
                (try dsimp only at h2' ⊢)
                revert h2'; split
                · rename_i y hEv; intro h2'; (try simp only [hEv]); cases h2'; exact ⟨y, rfl, rfl⟩
                · intro h2'; cases h2'
            · simp only [hCb, Bool.false_eq_true, ↓reduceIte]
              ((try dsimp only at h1'); obtain ⟨yKeep, hYK, h2⟩ := except_bind_ok h1'); rw [hYK]; simp only [except_bind_ok_eq]
              rcases except_ite_cases h2 with ⟨hKd, h2'⟩ | ⟨hKd, h2'⟩
              · simp only [hKd, ↓reduceIte]; cases h2'; exact ⟨yKeep, rfl, rfl⟩
              · simp only [hKd, Bool.false_eq_true, ↓reduceIte]
                (try dsimp only at h2' ⊢)
                revert h2'; split
                · rename_i y hEv; intro h2'; (try simp only [hEv]); cases h2'; exact ⟨y, rfl, rfl⟩
                · intro h2'; cases h2'
          · simp only [hEmp, Bool.false_eq_true, ↓reduceIte]
            ((try dsimp only at h''); obtain ⟨sa, hSa, hsa⟩ := except_bind_ok h''); rw [hSa]; simp only [except_bind_ok_eq]
            ((try dsimp only at hsa); obtain ⟨hSE, h1⟩ := except_ite_throw_any hsa); simp only [hSE, Bool.false_eq_true, ↓reduceIte]
            rcases except_ite_cases h1 with ⟨hCb, h1'⟩ | ⟨hCb, h1'⟩
            · simp only [hCb, ↓reduceIte]; (try simp only [except_bind_pure] at h1' ⊢)
              rcases except_ite_cases h1' with ⟨hKd, h2'⟩ | ⟨hKd, h2'⟩
              · simp only [hKd, ↓reduceIte]; cases h2'; exact ⟨x, rfl, rfl⟩
              · simp only [hKd, Bool.false_eq_true, ↓reduceIte]
                (try dsimp only at h2' ⊢)
                revert h2'; split
                · rename_i y hEv; intro h2'; (try simp only [hEv]); cases h2'; exact ⟨y, rfl, rfl⟩
                · intro h2'; cases h2'
            · simp only [hCb, Bool.false_eq_true, ↓reduceIte]
              ((try dsimp only at h1'); obtain ⟨yKeep, hYK, h2⟩ := except_bind_ok h1'); rw [hYK]; simp only [except_bind_ok_eq]
              rcases except_ite_cases h2 with ⟨hKd, h2'⟩ | ⟨hKd, h2'⟩
              · simp only [hKd, ↓reduceIte]; cases h2'; exact ⟨yKeep, rfl, rfl⟩
              · simp only [hKd, Bool.false_eq_true, ↓reduceIte]
                (try dsimp only at h2' ⊢)
                revert h2'; split
                · rename_i y hEv; intro h2'; (try simp only [hEv]); cases h2'; exact ⟨y, rfl, rfl⟩
                · intro h2'; cases h2'
    · have hA2F : (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = false := Bool.eq_false_iff.mpr hA2
      simp only [hA2F, Bool.false_eq_true, ↓reduceIte] at h9 ⊢
      try simp only [except_bind_pure] at h9 ⊢
      rcases except_ite_cases h9 with ⟨hNoop, h'⟩ | ⟨hNoop, h'⟩
      · simp only [hNoop, ↓reduceIte]; cases h'; exact ⟨x, rfl, rfl⟩
      · simp only [hNoop, Bool.false_eq_true, ↓reduceIte]
        rcases except_ite_cases h' with ⟨hEmp, h''⟩ | ⟨hEmp, h''⟩
        · simp only [hEmp, ↓reduceIte]
          (try simp only [except_bind_pure] at h'' ⊢)
          ((try dsimp only at h''); obtain ⟨hSE, h1⟩ := except_ite_throw_any h''); simp only [hSE, Bool.false_eq_true, ↓reduceIte]
          rcases except_ite_cases h1 with ⟨hCb, h1'⟩ | ⟨hCb, h1'⟩
          · simp only [hCb, ↓reduceIte]; (try simp only [except_bind_pure] at h1' ⊢)
            rcases except_ite_cases h1' with ⟨hKd, h2'⟩ | ⟨hKd, h2'⟩
            · simp only [hKd, ↓reduceIte]; cases h2'; exact ⟨x, rfl, rfl⟩
            · simp only [hKd, Bool.false_eq_true, ↓reduceIte]
              (try dsimp only at h2' ⊢)
              revert h2'; split
              · rename_i y hEv; intro h2'; (try simp only [hEv]); cases h2'; exact ⟨y, rfl, rfl⟩
              · intro h2'; cases h2'
          · simp only [hCb, Bool.false_eq_true, ↓reduceIte]
            ((try dsimp only at h1'); obtain ⟨yKeep, hYK, h2⟩ := except_bind_ok h1'); rw [hYK]; simp only [except_bind_ok_eq]
            rcases except_ite_cases h2 with ⟨hKd, h2'⟩ | ⟨hKd, h2'⟩
            · simp only [hKd, ↓reduceIte]; cases h2'; exact ⟨yKeep, rfl, rfl⟩
            · simp only [hKd, Bool.false_eq_true, ↓reduceIte]
              (try dsimp only at h2' ⊢)
              revert h2'; split
              · rename_i y hEv; intro h2'; (try simp only [hEv]); cases h2'; exact ⟨y, rfl, rfl⟩
              · intro h2'; cases h2'
        · simp only [hEmp, Bool.false_eq_true, ↓reduceIte]
          ((try dsimp only at h''); obtain ⟨sa, hSa, hsa⟩ := except_bind_ok h''); rw [hSa]; simp only [except_bind_ok_eq]
          ((try dsimp only at hsa); obtain ⟨hSE, h1⟩ := except_ite_throw_any hsa); simp only [hSE, Bool.false_eq_true, ↓reduceIte]
          rcases except_ite_cases h1 with ⟨hCb, h1'⟩ | ⟨hCb, h1'⟩
          · simp only [hCb, ↓reduceIte]; (try simp only [except_bind_pure] at h1' ⊢)
            rcases except_ite_cases h1' with ⟨hKd, h2'⟩ | ⟨hKd, h2'⟩
            · simp only [hKd, ↓reduceIte]; cases h2'; exact ⟨x, rfl, rfl⟩
            · simp only [hKd, Bool.false_eq_true, ↓reduceIte]
              (try dsimp only at h2' ⊢)
              revert h2'; split
              · rename_i y hEv; intro h2'; (try simp only [hEv]); cases h2'; exact ⟨y, rfl, rfl⟩
              · intro h2'; cases h2'
          · simp only [hCb, Bool.false_eq_true, ↓reduceIte]
            ((try dsimp only at h1'); obtain ⟨yKeep, hYK, h2⟩ := except_bind_ok h1'); rw [hYK]; simp only [except_bind_ok_eq]
            rcases except_ite_cases h2 with ⟨hKd, h2'⟩ | ⟨hKd, h2'⟩
            · simp only [hKd, ↓reduceIte]; cases h2'; exact ⟨yKeep, rfl, rfl⟩
            · simp only [hKd, Bool.false_eq_true, ↓reduceIte]
              (try dsimp only at h2' ⊢)
              revert h2'; split
              · rename_i y hEv; intro h2'; (try simp only [hEv]); cases h2'; exact ⟨y, rfl, rfl⟩
              · intro h2'; cases h2'

private theorem evalOnnxLayerNorm_lift {opset : Int}
    {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hR : evalOnnxLayerNorm opset envSub nd = .ok envSub') :
    ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxLayerNorm opset envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxLayerNorm at hR ⊢
  ((try dsimp only at hR); obtain ⟨hOp17, h5⟩ := except_ite_prop_throw_any hR); ((try dsimp only at h5); obtain ⟨hIO, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨at1, hAt, h6b⟩ := except_bind_ok h6)
  ((try dsimp only at h6b); obtain ⟨hE1, h6c⟩ := except_ite_throw_any h6b); ((try dsimp only at h6c); obtain ⟨hE2, h7⟩ := except_ite_throw_any h6c)
  ((try dsimp only at h7); obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨_, h9⟩ := except_ite_throw_any h8)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false :=
    hFrOut _ (by rw [array_toList_singleton hOut]; simp)
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h9 | some x =>
  simp only [hX] at h9
  cases hS : onnxValEnvLookup envSub nd.inputs[1]! with | none => simp [hS] at h9 | some s =>
  simp only [hS] at h9
  simp only [hOp17, hIO, Bool.false_eq_true, ↓reduceIte]
  rw [hAt]; simp only [except_bind_ok_eq, hE1, hE2, hNe, hFr0, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hX, hEnv _ _ hS]
  cases hBOpt : (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) with
  | none =>
    simp only [hBOpt, except_bind_pure] at h9 ⊢
    ((try dsimp only at h9); obtain ⟨h1, h10⟩ := except_ite_throw_any h9); ((try dsimp only at h10); obtain ⟨h2, h11⟩ := except_ite_throw_any h10); ((try dsimp only at h11); obtain ⟨h3, h12⟩ := except_ite_throw_any h11)
    ((try dsimp only at h12); obtain ⟨_, h4b, h13⟩ := except_bind_ok h12); ((try dsimp only at h13); obtain ⟨_, h5b, h14⟩ := except_bind_ok h13); ((try dsimp only at h14); obtain ⟨_, h6d, h15⟩ := except_bind_ok h14)
    ((try dsimp only at h15); obtain ⟨_, h7b, h16⟩ := except_bind_ok h15); ((try dsimp only at h16); obtain ⟨_, h8b, h17⟩ := except_bind_ok h16); ((try dsimp only at h17); obtain ⟨_, h9b, h18⟩ := except_bind_ok h17)
    ((try dsimp only at h18); obtain ⟨_, h10b, h19⟩ := except_bind_ok h18); ((try dsimp only at h19); obtain ⟨y, hEv, hP2⟩ := except_bind_ok h19)
    simp only [pure, Except.pure, Except.ok.injEq] at hP2; subst hP2
    simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
    rw [h4b]; simp only [except_bind_ok_eq]
    rw [h5b]; simp only [except_bind_ok_eq]
    rw [h6d]; simp only [except_bind_ok_eq]
    rw [h7b]; simp only [except_bind_ok_eq]
    rw [h8b]; simp only [except_bind_ok_eq]
    rw [h9b]; simp only [except_bind_ok_eq]
    rw [h10b]; simp only [except_bind_ok_eq]
    rw [hEv]; exact ⟨y, rfl, rfl⟩
  | some bn =>
    simp only [hBOpt] at h9 ⊢
    cases hBi : onnxValEnvLookup envSub bn with
    | none => simp [hBi, throw, MonadExcept.throw, bind, Except.bind] at h9
    | some b =>
      simp only [hBi, except_bind_pure] at h9
      simp only [hEnv _ _ hBi, except_bind_pure]
      ((try dsimp only at h9); obtain ⟨h1, h10⟩ := except_ite_throw_any h9); ((try dsimp only at h10); obtain ⟨h2, h11⟩ := except_ite_throw_any h10); ((try dsimp only at h11); obtain ⟨h2b, h11b⟩ := except_ite_throw_any h11); ((try dsimp only at h11b); obtain ⟨h3, h12⟩ := except_ite_throw_any h11b)
      ((try dsimp only at h12); obtain ⟨_, h4b, h13⟩ := except_bind_ok h12); ((try dsimp only at h13); obtain ⟨_, h5b, h14⟩ := except_bind_ok h13); ((try dsimp only at h14); obtain ⟨_, h6d, h15⟩ := except_bind_ok h14)
      ((try dsimp only at h15); obtain ⟨_, h7b, h16⟩ := except_bind_ok h15); ((try dsimp only at h16); obtain ⟨_, h8b, h17⟩ := except_bind_ok h16); ((try dsimp only at h17); obtain ⟨_, h9b, h18⟩ := except_bind_ok h17)
      ((try dsimp only at h18); obtain ⟨_, h10b, h19⟩ := except_bind_ok h18); ((try dsimp only at h19); obtain ⟨_, h11c, h20⟩ := except_bind_ok h19); ((try dsimp only at h20); obtain ⟨y, hEv, hP2⟩ := except_map_ok h20); subst hP2
      simp only [h1, h2, h2b, h3, Bool.false_eq_true, ↓reduceIte]
      rw [h4b]; simp only [except_bind_ok_eq]
      rw [h5b]; simp only [except_bind_ok_eq]
      rw [h6d]; simp only [except_bind_ok_eq]
      rw [h7b]; simp only [except_bind_ok_eq]
      rw [h8b]; simp only [except_bind_ok_eq]
      rw [h9b]; simp only [except_bind_ok_eq]
      rw [h10b]; simp only [except_bind_ok_eq]
      rw [h11c]; simp only [except_bind_ok_eq]
      rw [hEv]; exact ⟨y, rfl, rfl⟩

set_option maxHeartbeats 800000 in
private theorem evalOnnxGroupNorm_lift {opset : Int} {fp16Sub fp16Full : List OnnxInitSpec}
    {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hFp : ∀ nm sp, onnxFp16InitLookup fp16Sub nm = some sp → onnxFp16InitLookup fp16Full nm = some sp)
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hR : evalOnnxGroupNorm opset fp16Sub envSub nd = .ok envSub') :
    ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxGroupNorm opset fp16Full envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxGroupNorm at hR ⊢
  ((try dsimp only at hR); obtain ⟨hOp21, h5⟩ := except_ite_prop_throw_any hR); ((try dsimp only at h5); obtain ⟨hIO, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨at1, hAt, h7⟩ := except_bind_ok h6)
  ((try dsimp only at h7); obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨_, h9⟩ := except_ite_throw_any h8)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false :=
    hFrOut _ (by rw [array_toList_singleton hOut]; simp)
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h9 | some x =>
  simp only [hX] at h9
  ((try dsimp only at h9); obtain ⟨hSF, h9b⟩ := except_ite_throw_any h9)
  have hSFf : (onnxFp16InitLookup fp16Full nd.inputs[1]!).isNone = false := by
    cases hS0 : onnxFp16InitLookup fp16Sub nd.inputs[1]! with | none => simp [hS0] at hSF | some _ => simp [hFp _ _ hS0]
  cases hS : onnxValEnvLookup envSub nd.inputs[1]! with | none => simp [hS] at h9b | some s =>
  simp only [hS] at h9b
  ((try dsimp only at h9b); obtain ⟨hBF, h9c⟩ := except_ite_throw_any h9b)
  have hBFf : (onnxFp16InitLookup fp16Full nd.inputs[2]!).isNone = false := by
    cases hB0 : onnxFp16InitLookup fp16Sub nd.inputs[2]! with | none => simp [hB0] at hBF | some _ => simp [hFp _ _ hB0]
  cases hB : onnxValEnvLookup envSub nd.inputs[2]! with | none => simp [hB] at h9c | some b =>
  simp only [hB] at h9c
  simp only [hOp21, hIO, Bool.false_eq_true, ↓reduceIte]
  rw [hAt]; simp only [except_bind_ok_eq, hNe, hFr0, hSFf, hBFf, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hX, hEnv _ _ hS, hEnv _ _ hB]
  rcases x with ⟨xSh, xData⟩; dsimp only at h9c ⊢
  split at h9c
  · ((try dsimp only at h9c); obtain ⟨h1, h10⟩ := except_ite_throw_any h9c); simp only [h1, Bool.false_eq_true, ↓reduceIte, except_bind_pure] at h10 ⊢
    ((try dsimp only at h10); obtain ⟨h1, h11⟩ := except_ite_throw_any h10); ((try dsimp only at h11); obtain ⟨h2, h12⟩ := except_ite_throw_any h11); ((try dsimp only at h12); obtain ⟨h3, h13⟩ := except_ite_throw_any h12); ((try dsimp only at h13); obtain ⟨h4b, h14⟩ := except_ite_throw_any h13)
    simp only [h1, h2, h3, h4b, Bool.false_eq_true, ↓reduceIte]
    rcases except_ite_cases h14 with ⟨hg1, h14'⟩ | ⟨hg1, h14'⟩
    · simp only [hg1, ↓reduceIte]
      ((try dsimp only at h14'); obtain ⟨_, ha, h15⟩ := except_bind_ok h14'); ((try dsimp only at h15); obtain ⟨_, hb, h16⟩ := except_bind_ok h15); ((try dsimp only at h16); obtain ⟨_, hc, h17⟩ := except_bind_ok h16)
      ((try dsimp only at h17); obtain ⟨_, hd, h18⟩ := except_bind_ok h17); ((try dsimp only at h18); obtain ⟨_, he, h19⟩ := except_bind_ok h18); ((try dsimp only at h19); obtain ⟨_, hf, h20⟩ := except_bind_ok h19)
      ((try dsimp only at h20); obtain ⟨_, hg, h21⟩ := except_bind_ok h20)
      rw [ha]; simp only [except_bind_ok_eq]; rw [hb]; simp only [except_bind_ok_eq]
      rw [hc]; simp only [except_bind_ok_eq]; rw [hd]; simp only [except_bind_ok_eq]
      rw [he]; simp only [except_bind_ok_eq]; rw [hf]; simp only [except_bind_ok_eq]
      rw [hg]; simp only [except_bind_ok_eq]
      (try dsimp only at h21 ⊢)
      first
      | (simp only [↓reduceIte] at h21 ⊢; revert h21; split
         · rename_i _ hN3; intro h21; (try simp only [hN3]); (try simp only [except_bind_pure] at h21 ⊢)
           (try dsimp only at h21 ⊢)
           revert h21; split
           · rename_i _ hSc; intro h21; (try simp only [↓reduceIte, Bool.false_eq_true] at hSc); (try simp only [hSc])
             revert h21; split
             · rename_i _ hBc; intro h21; (try simp only [↓reduceIte, Bool.false_eq_true] at hBc); (try simp only [hBc])
               ((try dsimp only at h21); obtain ⟨_, hSl, h16⟩ := except_bind_ok h21); ((try dsimp only at h16); obtain ⟨y, hEv, hP2⟩ := except_map_ok h16); subst hP2
               rw [hSl]; simp only [except_bind_ok_eq]; rw [hEv]; exact ⟨y, rfl, rfl⟩
             · intro h21; cases h21
           · intro h21; cases h21
         · intro h21; simp only [throw, MonadExcept.throw, bind, Except.bind] at h21; cases h21)
      | ((try simp only [Bool.false_eq_true, ↓reduceIte, except_bind_pure] at h21 ⊢);
         (try dsimp only at h21 ⊢)
         revert h21; split
         · rename_i _ hSc; intro h21; (try simp only [↓reduceIte, Bool.false_eq_true] at hSc); (try simp only [hSc])
           revert h21; split
           · rename_i _ hBc; intro h21; (try simp only [↓reduceIte, Bool.false_eq_true] at hBc); (try simp only [hBc])
             ((try dsimp only at h21); obtain ⟨_, hSl, h16⟩ := except_bind_ok h21); ((try dsimp only at h16); obtain ⟨y, hEv, hP2⟩ := except_map_ok h16); subst hP2
             rw [hSl]; simp only [except_bind_ok_eq]; rw [hEv]; exact ⟨y, rfl, rfl⟩
           · intro h21; cases h21
         · intro h21; cases h21)
    · simp only [hg1, Bool.false_eq_true, ↓reduceIte]
      ((try dsimp only at h14'); obtain ⟨hga, h14b⟩ := except_ite_prop_throw_any h14'); ((try dsimp only at h14b); obtain ⟨hgb, h14c⟩ := except_ite_throw_any h14b)
      simp only [hga, hgb, Bool.false_eq_true, ↓reduceIte]
      revert h14c; split
      · rename_i _ hXg; intro h14c; (try simp only [hXg])
        ((try dsimp only at h14c); obtain ⟨_, ha, h15⟩ := except_bind_ok h14c); ((try dsimp only at h15); obtain ⟨_, hb, h16⟩ := except_bind_ok h15); ((try dsimp only at h16); obtain ⟨_, hc, h17⟩ := except_bind_ok h16)
        ((try dsimp only at h17); obtain ⟨_, hd, h18⟩ := except_bind_ok h17); ((try dsimp only at h18); obtain ⟨_, he, h19⟩ := except_bind_ok h18); ((try dsimp only at h19); obtain ⟨_, hf, h20⟩ := except_bind_ok h19)
        ((try dsimp only at h20); obtain ⟨_, hg, h21⟩ := except_bind_ok h20)
        rw [ha]; simp only [except_bind_ok_eq]; rw [hb]; simp only [except_bind_ok_eq]
        rw [hc]; simp only [except_bind_ok_eq]; rw [hd]; simp only [except_bind_ok_eq]
        rw [he]; simp only [except_bind_ok_eq]; rw [hf]; simp only [except_bind_ok_eq]
        rw [hg]; simp only [except_bind_ok_eq]
        revert h21; split
        · rename_i _ hUng; intro h21; (try simp only [hUng]); (try simp only [except_bind_pure] at h21 ⊢)
          (try dsimp only at h21 ⊢)
          revert h21; split
          · rename_i _ hSc; intro h21; (try simp only [↓reduceIte, Bool.false_eq_true] at hSc); (try simp only [hSc])
            revert h21; split
            · rename_i _ hBc; intro h21; (try simp only [↓reduceIte, Bool.false_eq_true] at hBc); (try simp only [hBc])
              ((try dsimp only at h21); obtain ⟨_, hSl, h16⟩ := except_bind_ok h21); ((try dsimp only at h16); obtain ⟨y, hEv, hP2⟩ := except_map_ok h16); subst hP2
              rw [hSl]; simp only [except_bind_ok_eq]; rw [hEv]; exact ⟨y, rfl, rfl⟩
            · intro h21; cases h21
          · intro h21; cases h21
        · intro h21; simp only [throw, MonadExcept.throw, bind, Except.bind] at h21; cases h21
      · intro h14c; simp only [throw, MonadExcept.throw, bind, Except.bind] at h14c; cases h14c
  · ((try dsimp only at h9c); obtain ⟨h1, h10⟩ := except_ite_throw_any h9c); simp only [h1, Bool.false_eq_true, ↓reduceIte]
    split at h10
    · rename_i _ hX4; (try simp only [hX4])
      (try simp only [except_bind_pure] at h10 ⊢)
      ((try dsimp only at h10); obtain ⟨h1, h11⟩ := except_ite_throw_any h10); ((try dsimp only at h11); obtain ⟨h2, h12⟩ := except_ite_throw_any h11); ((try dsimp only at h12); obtain ⟨h3, h13⟩ := except_ite_throw_any h12); ((try dsimp only at h13); obtain ⟨h4b, h14⟩ := except_ite_throw_any h13)
      simp only [h1, h2, h3, h4b, Bool.false_eq_true, ↓reduceIte]
      rcases except_ite_cases h14 with ⟨hg1, h14'⟩ | ⟨hg1, h14'⟩
      · simp only [hg1, ↓reduceIte]
        ((try dsimp only at h14'); obtain ⟨_, ha, h15⟩ := except_bind_ok h14'); ((try dsimp only at h15); obtain ⟨_, hb, h16⟩ := except_bind_ok h15); ((try dsimp only at h16); obtain ⟨_, hc, h17⟩ := except_bind_ok h16)
        ((try dsimp only at h17); obtain ⟨_, hd, h18⟩ := except_bind_ok h17); ((try dsimp only at h18); obtain ⟨_, he, h19⟩ := except_bind_ok h18); ((try dsimp only at h19); obtain ⟨_, hf, h20⟩ := except_bind_ok h19)
        ((try dsimp only at h20); obtain ⟨_, hg, h21⟩ := except_bind_ok h20)
        rw [ha]; simp only [except_bind_ok_eq]; rw [hb]; simp only [except_bind_ok_eq]
        rw [hc]; simp only [except_bind_ok_eq]; rw [hd]; simp only [except_bind_ok_eq]
        rw [he]; simp only [except_bind_ok_eq]; rw [hf]; simp only [except_bind_ok_eq]
        rw [hg]; simp only [except_bind_ok_eq]
        (try dsimp only at h21 ⊢)
        first
        | (simp only [↓reduceIte] at h21 ⊢; revert h21; split
           · rename_i _ hN3; intro h21; (try simp only [hN3]); (try simp only [except_bind_pure] at h21 ⊢)
             (try dsimp only at h21 ⊢)
             revert h21; split
             · rename_i _ hSc; intro h21; (try simp only [↓reduceIte, Bool.false_eq_true] at hSc); (try simp only [hSc])
               revert h21; split
               · rename_i _ hBc; intro h21; (try simp only [↓reduceIte, Bool.false_eq_true] at hBc); (try simp only [hBc])
                 ((try dsimp only at h21); obtain ⟨_, hSl, h16⟩ := except_bind_ok h21); ((try dsimp only at h16); obtain ⟨y, hEv, hP2⟩ := except_map_ok h16); subst hP2
                 rw [hSl]; simp only [except_bind_ok_eq]; rw [hEv]; exact ⟨y, rfl, rfl⟩
               · intro h21; cases h21
             · intro h21; cases h21
           · intro h21; simp only [throw, MonadExcept.throw, bind, Except.bind] at h21; cases h21)
        | ((try simp only [Bool.false_eq_true, ↓reduceIte, except_bind_pure] at h21 ⊢);
           (try dsimp only at h21 ⊢)
           revert h21; split
           · rename_i _ hSc; intro h21; (try simp only [↓reduceIte, Bool.false_eq_true] at hSc); (try simp only [hSc])
             revert h21; split
             · rename_i _ hBc; intro h21; (try simp only [↓reduceIte, Bool.false_eq_true] at hBc); (try simp only [hBc])
               ((try dsimp only at h21); obtain ⟨_, hSl, h16⟩ := except_bind_ok h21); ((try dsimp only at h16); obtain ⟨y, hEv, hP2⟩ := except_map_ok h16); subst hP2
               rw [hSl]; simp only [except_bind_ok_eq]; rw [hEv]; exact ⟨y, rfl, rfl⟩
             · intro h21; cases h21
           · intro h21; cases h21)
      · simp only [hg1, Bool.false_eq_true, ↓reduceIte]
        ((try dsimp only at h14'); obtain ⟨hga, h14b⟩ := except_ite_prop_throw_any h14'); ((try dsimp only at h14b); obtain ⟨hgb, h14c⟩ := except_ite_throw_any h14b)
        simp only [hga, hgb, Bool.false_eq_true, ↓reduceIte]
        revert h14c; split
        · rename_i _ hXg; intro h14c; (try simp only [hXg])
          ((try dsimp only at h14c); obtain ⟨_, ha, h15⟩ := except_bind_ok h14c); ((try dsimp only at h15); obtain ⟨_, hb, h16⟩ := except_bind_ok h15); ((try dsimp only at h16); obtain ⟨_, hc, h17⟩ := except_bind_ok h16)
          ((try dsimp only at h17); obtain ⟨_, hd, h18⟩ := except_bind_ok h17); ((try dsimp only at h18); obtain ⟨_, he, h19⟩ := except_bind_ok h18); ((try dsimp only at h19); obtain ⟨_, hf, h20⟩ := except_bind_ok h19)
          ((try dsimp only at h20); obtain ⟨_, hg, h21⟩ := except_bind_ok h20)
          rw [ha]; simp only [except_bind_ok_eq]; rw [hb]; simp only [except_bind_ok_eq]
          rw [hc]; simp only [except_bind_ok_eq]; rw [hd]; simp only [except_bind_ok_eq]
          rw [he]; simp only [except_bind_ok_eq]; rw [hf]; simp only [except_bind_ok_eq]
          rw [hg]; simp only [except_bind_ok_eq]
          revert h21; split
          · rename_i _ hUng; intro h21; (try simp only [hUng]); (try simp only [except_bind_pure] at h21 ⊢)
            (try dsimp only at h21 ⊢)
            revert h21; split
            · rename_i _ hSc; intro h21; (try simp only [↓reduceIte] at hSc); (try simp only [hSc])
              revert h21; split
              · rename_i _ hBc; intro h21; (try simp only [↓reduceIte] at hBc); (try simp only [hBc])
                ((try dsimp only at h21); obtain ⟨_, hSl, h16⟩ := except_bind_ok h21); ((try dsimp only at h16); obtain ⟨y, hEv, hP2⟩ := except_map_ok h16); subst hP2
                rw [hSl]; simp only [except_bind_ok_eq]; rw [hEv]; exact ⟨y, rfl, rfl⟩
              · intro h21; cases h21
            · intro h21; cases h21
          · intro h21; simp only [throw, MonadExcept.throw, bind, Except.bind] at h21; cases h21
        · intro h14c; simp only [throw, MonadExcept.throw, bind, Except.bind] at h14c; cases h14c
    · simp only [throw, MonadExcept.throw, bind, Except.bind] at h10; cases h10
  · simp only [throw, MonadExcept.throw, bind, Except.bind] at h9c; cases h9c

private theorem evalOnnxBatchNorm_lift {opset : Int} {fp16Sub fp16Full : List OnnxInitSpec}
    {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hFp : ∀ nm sp, onnxFp16InitLookup fp16Sub nm = some sp → onnxFp16InitLookup fp16Full nm = some sp)
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hR : evalOnnxBatchNorm opset fp16Sub envSub nd = .ok envSub') :
    ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxBatchNorm opset fp16Full envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxBatchNorm at hR ⊢
  ((try dsimp only at hR); obtain ⟨hOp9, h5⟩ := except_ite_prop_throw_any hR); ((try dsimp only at h5); obtain ⟨hIO, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨at1, hAt, h7⟩ := except_bind_ok h6)
  ((try dsimp only at h7); obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨_, h9⟩ := except_ite_throw_any h8)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false :=
    hFrOut _ (by rw [array_toList_singleton hOut]; simp)
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h9 | some x =>
  simp only [hX] at h9
  ((try dsimp only at h9); obtain ⟨hSF, h9b⟩ := except_ite_throw_any h9)
  have hSFf : (onnxFp16InitLookup fp16Full nd.inputs[1]!).isNone = false := by
    cases h0 : onnxFp16InitLookup fp16Sub nd.inputs[1]! with | none => simp [h0] at hSF | some _ => simp [hFp _ _ h0]
  cases hS : onnxValEnvLookup envSub nd.inputs[1]! with | none => simp [hS] at h9b | some s =>
  simp only [hS] at h9b
  ((try dsimp only at h9b); obtain ⟨hBF, h9c⟩ := except_ite_throw_any h9b)
  have hBFf : (onnxFp16InitLookup fp16Full nd.inputs[2]!).isNone = false := by
    cases h0 : onnxFp16InitLookup fp16Sub nd.inputs[2]! with | none => simp [h0] at hBF | some _ => simp [hFp _ _ h0]
  cases hB : onnxValEnvLookup envSub nd.inputs[2]! with | none => simp [hB] at h9c | some b =>
  simp only [hB] at h9c
  ((try dsimp only at h9c); obtain ⟨hMF, h9d⟩ := except_ite_throw_any h9c)
  have hMFf : (onnxFp16InitLookup fp16Full nd.inputs[3]!).isNone = false := by
    cases h0 : onnxFp16InitLookup fp16Sub nd.inputs[3]! with | none => simp [h0] at hMF | some _ => simp [hFp _ _ h0]
  cases hM : onnxValEnvLookup envSub nd.inputs[3]! with | none => simp [hM] at h9d | some m =>
  simp only [hM] at h9d
  ((try dsimp only at h9d); obtain ⟨hVF, h9e⟩ := except_ite_throw_any h9d)
  have hVFf : (onnxFp16InitLookup fp16Full nd.inputs[4]!).isNone = false := by
    cases h0 : onnxFp16InitLookup fp16Sub nd.inputs[4]! with | none => simp [h0] at hVF | some _ => simp [hFp _ _ h0]
  cases hV : onnxValEnvLookup envSub nd.inputs[4]! with | none => simp [hV] at h9e | some v =>
  simp only [hV] at h9e
  simp only [hOp9, hIO, Bool.false_eq_true, ↓reduceIte]
  rw [hAt]; simp only [except_bind_ok_eq, hNe, hFr0, hSFf, hBFf, hMFf, hVFf, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hX, hEnv _ _ hS, hEnv _ _ hB, hEnv _ _ hM, hEnv _ _ hV]
  rcases x with ⟨xSh, xData⟩; dsimp only at h9e ⊢
  split at h9e
  · ((try dsimp only at h9e); obtain ⟨h1, h10⟩ := except_ite_throw_any h9e); simp only [h1, Bool.false_eq_true, ↓reduceIte, except_bind_pure] at h10 ⊢
    ((try dsimp only at h10); obtain ⟨h2, h11⟩ := except_ite_throw_any h10); ((try dsimp only at h11); obtain ⟨h3, h12⟩ := except_ite_throw_any h11); ((try dsimp only at h12); obtain ⟨h4b, h13⟩ := except_ite_throw_any h12); ((try dsimp only at h13); obtain ⟨h5b, h14⟩ := except_ite_throw_any h13)
    simp only [h2, h3, h4b, h5b, Bool.false_eq_true, ↓reduceIte]
    (try dsimp only at h14 ⊢)
    split at h14
    · split at h14
      · split at h14
        · split at h14
          · ((try dsimp only at h14); obtain ⟨_, hv1, h15⟩ := except_bind_ok h14); ((try dsimp only at h15); obtain ⟨_, hv2, h16⟩ := except_bind_ok h15); ((try dsimp only at h16); obtain ⟨_, hv3, h17⟩ := except_bind_ok h16)
            ((try dsimp only at h17); obtain ⟨_, hv4, h18⟩ := except_bind_ok h17); ((try dsimp only at h18); obtain ⟨_, hv5, h19⟩ := except_bind_ok h18); ((try dsimp only at h19); obtain ⟨y, hEv, hP2⟩ := except_map_ok h19); subst hP2
            rw [hv1]; simp only [except_bind_ok_eq]; rw [hv2]; simp only [except_bind_ok_eq]
            rw [hv3]; simp only [except_bind_ok_eq]; rw [hv4]; simp only [except_bind_ok_eq]
            rw [hv5]; simp only [except_bind_ok_eq]; rw [hEv]; exact ⟨y, rfl, rfl⟩
          · cases h14
        · cases h14
      · cases h14
    · cases h14
  · ((try dsimp only at h9e); obtain ⟨h1, h10⟩ := except_ite_throw_any h9e); simp only [h1, Bool.false_eq_true, ↓reduceIte, except_bind_pure] at h10 ⊢
    ((try dsimp only at h10); obtain ⟨h2, h11⟩ := except_ite_throw_any h10); ((try dsimp only at h11); obtain ⟨h3, h12⟩ := except_ite_throw_any h11); ((try dsimp only at h12); obtain ⟨h4b, h13⟩ := except_ite_throw_any h12); ((try dsimp only at h13); obtain ⟨h5b, h14⟩ := except_ite_throw_any h13)
    simp only [h2, h3, h4b, h5b, Bool.false_eq_true, ↓reduceIte]
    (try dsimp only at h14 ⊢)
    split at h14
    · split at h14
      · split at h14
        · split at h14
          · ((try dsimp only at h14); obtain ⟨_, hv1, h15⟩ := except_bind_ok h14); ((try dsimp only at h15); obtain ⟨_, hv2, h16⟩ := except_bind_ok h15); ((try dsimp only at h16); obtain ⟨_, hv3, h17⟩ := except_bind_ok h16)
            ((try dsimp only at h17); obtain ⟨_, hv4, h18⟩ := except_bind_ok h17); ((try dsimp only at h18); obtain ⟨_, hv5, h19⟩ := except_bind_ok h18); ((try dsimp only at h19); obtain ⟨y, hEv, hP2⟩ := except_map_ok h19); subst hP2
            rw [hv1]; simp only [except_bind_ok_eq]; rw [hv2]; simp only [except_bind_ok_eq]
            rw [hv3]; simp only [except_bind_ok_eq]; rw [hv4]; simp only [except_bind_ok_eq]
            rw [hv5]; simp only [except_bind_ok_eq]; rw [hEv]; exact ⟨y, rfl, rfl⟩
          · cases h14
        · cases h14
      · cases h14
    · cases h14
  · simp only [throw, MonadExcept.throw, bind, Except.bind] at h9e; cases h9e

private theorem evalOnnxSlice_lift {opset : Int} {i64 : OnnxInt64InitMap}
    {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hSl : evalOnnxSlice opset i64 envSub nd = .ok envSub') :
    ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxSlice opset i64 envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxSlice at hSl ⊢
  ((try dsimp only at hSl); obtain ⟨hOp10, h5⟩ := except_ite_prop_throw_any hSl); ((try dsimp only at h5); obtain ⟨hIO, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hAt, h7⟩ := except_ite_throw_any h6)
  ((try dsimp only at h7); obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨hND, h9⟩ := except_ite_throw_any h8)
  have hI64ND : (onnxInt64EnvLookup i64 nd.outputs[0]!).isSome = false := by
    simp only [Bool.or_eq_false_iff] at hND; exact hND.2
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false :=
    hFrOut _ (by rw [array_toList_singleton hOut]; simp)
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h9 | some x =>
  simp only [hX] at h9
  ((try dsimp only at h9); obtain ⟨st1, hSt, h9b⟩ := except_bind_ok h9); ((try dsimp only at h9b); obtain ⟨en1, hEn, h9c⟩ := except_bind_ok h9b)
  ((try dsimp only at h9c); obtain ⟨hSz, h10⟩ := except_ite_throw_any h9c); ((try dsimp only at h10); obtain ⟨hRk, h11⟩ := except_ite_prop_throw_any h10)
  simp only [hOp10, hIO, hAt, hNe, hFr0, hI64ND, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hX]
  rw [hSt]; simp only [except_bind_ok_eq]
  rw [hEn]; simp only [except_bind_ok_eq, hSz, hRk, Bool.false_eq_true, ↓reduceIte]
  rcases except_ite_cases h11 with ⟨hHasAx, h11'⟩ | ⟨hHasAx, h11'⟩
  · simp only [hHasAx, ↓reduceIte]
    ((try dsimp only at h11'); obtain ⟨a, hA, h11b⟩ := except_bind_ok h11'); ((try dsimp only at h11b); obtain ⟨h1, h11c⟩ := except_ite_throw_any h11b)
    rw [hA]; simp only [except_bind_ok_eq, h1, Bool.false_eq_true, ↓reduceIte]
    try simp only [except_bind_pure] at h11c ⊢
    rcases except_ite_cases h11c with ⟨hStp, hax'⟩ | ⟨hStp, hax'⟩
    · simp only [hStp, ↓reduceIte]
      ((try dsimp only at hax'); obtain ⟨s, hS, h11d⟩ := except_bind_ok hax'); ((try dsimp only at h11d); obtain ⟨h2, h11e⟩ := except_ite_throw_any h11d)
      rw [hS]; simp only [except_bind_ok_eq, h2, Bool.false_eq_true, ↓reduceIte]
      (try simp only [except_bind_pure] at h11e ⊢)
      ((try dsimp only at h11e); obtain ⟨p, hP, h12⟩ := except_bind_ok h11e); rw [hP]; simp only [except_bind_ok_eq]
      revert h12; split
      · rename_i y hEv; intro h12; cases h12; exact ⟨y, rfl, by (try simp only [hEv]); rfl⟩
      · intro h12; cases h12
    · simp only [hStp, Bool.false_eq_true, ↓reduceIte]
      (try simp only [except_bind_pure] at hax' ⊢)
      ((try dsimp only at hax'); obtain ⟨p, hP, h12⟩ := except_bind_ok hax'); rw [hP]; simp only [except_bind_ok_eq]
      revert h12; split
      · rename_i y hEv; intro h12; cases h12; exact ⟨y, rfl, by (try simp only [hEv]); rfl⟩
      · intro h12; cases h12
  · simp only [hHasAx, Bool.false_eq_true, ↓reduceIte]
    try simp only [except_bind_pure] at h11' ⊢
    rcases except_ite_cases h11' with ⟨hStp, hax'⟩ | ⟨hStp, hax'⟩
    · simp only [hStp, ↓reduceIte]
      ((try dsimp only at hax'); obtain ⟨s, hS, h11d⟩ := except_bind_ok hax'); ((try dsimp only at h11d); obtain ⟨h2, h11e⟩ := except_ite_throw_any h11d)
      rw [hS]; simp only [except_bind_ok_eq, h2, Bool.false_eq_true, ↓reduceIte]
      (try simp only [except_bind_pure] at h11e ⊢)
      ((try dsimp only at h11e); obtain ⟨p, hP, h12⟩ := except_bind_ok h11e); rw [hP]; simp only [except_bind_ok_eq]
      revert h12; split
      · rename_i y hEv; intro h12; cases h12; exact ⟨y, rfl, by (try simp only [hEv]); rfl⟩
      · intro h12; cases h12
    · simp only [hStp, Bool.false_eq_true, ↓reduceIte]
      (try simp only [except_bind_pure] at hax' ⊢)
      ((try dsimp only at hax'); obtain ⟨p, hP, h12⟩ := except_bind_ok hax'); rw [hP]; simp only [except_bind_ok_eq]
      revert h12; split
      · rename_i y hEv; intro h12; cases h12; exact ⟨y, rfl, by (try simp only [hEv]); rfl⟩
      · intro h12; cases h12

private theorem evalOnnxMatMul_lift {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hM : evalOnnxMatMul envSub nd = .ok envSub') :
    ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxMatMul envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxMatMul at hM ⊢
  ((try dsimp only at hM); obtain ⟨hIO, h5⟩ := except_ite_throw_any hM); ((try dsimp only at h5); obtain ⟨hAt, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7)
  cases hA : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hA] at h8 | some a =>
  simp only [hA] at h8
  cases hB : onnxValEnvLookup envSub nd.inputs[1]! with | none => simp [hB] at h8 | some b =>
  simp only [hB] at h8
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false :=
    hFrOut _ (by rw [array_toList_singleton hOut]; simp)
  simp only [hIO, hAt, hNe, hFr0, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hA, hEnv _ _ hB]
  rcases a with ⟨aSh, aData⟩; rcases b with ⟨bSh, bData⟩; dsimp only at h8 ⊢
  split at h8
  · split at h8
    · rename_i hKeq; simp only [hKeq, ↓reduceDIte]
      split at h8
      · rename_i y3 hEv; simp only [hEv]
        split at h8
        · rename_i hYSh; cases h8; exact ⟨_, rfl, by simp only [hYSh, ↓reduceDIte]; rfl⟩
        · cases h8
      · cases h8
    · cases h8
  · ((try dsimp only at h8); obtain ⟨hC, h9⟩ := except_ite_throw_any h8); simp only [hC, Bool.false_eq_true, ↓reduceIte]
    split at h9
    · rename_i y _; cases h9; exact ⟨y, rfl, rfl⟩
    · cases h9
  · ((try dsimp only at h8); obtain ⟨hC, h9⟩ := except_ite_throw_any h8); simp only [hC, Bool.false_eq_true, ↓reduceIte]
    split at h9
    · rename_i hPos; simp only [hPos, ↓reduceDIte]
      split at h9
      · rename_i y hEv; cases h9; exact ⟨y, rfl, by simp only [hEv]; rfl⟩
      · cases h9
    · cases h9
  · ((try dsimp only at h8); obtain ⟨hC, h9⟩ := except_ite_throw_any h8); simp only [hC, Bool.false_eq_true, ↓reduceIte]
    split at h9
    · rename_i y _; cases h9; exact ⟨y, rfl, rfl⟩
    · cases h9
  · ((try dsimp only at h8); obtain ⟨hC, h9⟩ := except_ite_throw_any h8); simp only [hC, Bool.false_eq_true, ↓reduceIte]
    split at h9
    · rename_i hPos; simp only [hPos, ↓reduceDIte]
      split at h9
      · rename_i y hEv; cases h9; exact ⟨y, rfl, by simp only [hEv]; rfl⟩
      · cases h9
    · cases h9
  · cases h8

set_option maxHeartbeats 800000 in
/-- Lift any successful `evalOnnxNode` step from `(fp16Sub, envSub)` to `(fp16Full, envFull)`
    preserving the exact newly prepended bindings (`addedEnv`), `i64'`, and `deq'`. -/
theorem evalOnnxNode_env_lift
    {opset : Int} {fp16Sub fp16Full : List OnnxInitSpec}
    {q : OnnxQuantInitMap} {i64 i64' : OnnxInt64InitMap}
    {deq deq' : OnnxDeqWeightMap} {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hExt : OnnxNodeEnvExtends fp16Sub fp16Full envSub envFull nd.outputs.toList)
    (hOk : evalOnnxNode opset fp16Sub q i64 deq envSub nd = .ok (envSub', i64', deq')) :
    ∃ added : OnnxValEnv,
      envSub' = added ++ envSub ∧
      (∀ p ∈ added, p.1 ∈ nd.outputs.toList) ∧
      evalOnnxNode opset fp16Full q i64 deq envFull nd = .ok (added ++ envFull, i64', deq') := by
  obtain ⟨hFp, hEnv, hFrOut⟩ := hExt
  have hUnf := hOk
  unfold evalOnnxNode at hUnf
  ((try dsimp only at hUnf); obtain ⟨hDom, h1⟩ := except_ite_throw_any hUnf)
  ((try dsimp only at h1); obtain ⟨_, hDI64, h2⟩ := except_bind_ok h1)
  ((try dsimp only at h2); obtain ⟨_, hDQ, h3⟩ := except_bind_ok h2)
  ((try dsimp only at h3); obtain ⟨_, hDDeq, h4⟩ := except_bind_ok h3)
  have hFr0 : nd.outputs.size = 1 → (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false := by
    intro hSz; exact hFrOut _ (by rw [array_toList_singleton hSz]; simp)
  have hMem1 : ∀ (y : TensorVal UInt16), nd.outputs.size = 1 →
      ∀ p ∈ ([(nd.outputs[0]!, y)] : OnnxValEnv), p.1 ∈ nd.outputs.toList := by
    intro y hSz p hp
    simp only [List.mem_singleton] at hp; subst hp
    rw [array_toList_singleton hSz]; simp
  unfold evalOnnxNode
  simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte, hDI64, hDQ, hDDeq]
  generalize hOp : nd.opType = opStr at h4 ⊢
  split at h4
  -- Relu
  · ((try dsimp only at h4); obtain ⟨hIO, h5⟩ := except_ite_throw_any h4); ((try dsimp only at h5); obtain ⟨hAt, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h8 | some x =>
    simp only [hX, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h8
    rcases h8 with ⟨rfl, rfl, rfl⟩
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    exact ⟨[(nd.outputs[0]!, _)], rfl, hMem1 _ hOut, by simp [hIO, hAt, hNe, hFr0 hOut, hEnv _ _ hX]⟩
  -- Clip
  · ((try dsimp only at h4); obtain ⟨hIO, h5⟩ := except_ite_throw_any h4); ((try dsimp only at h5); obtain ⟨hAt, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h8 | some x =>
    simp only [hX] at h8
    cases hMn : onnxValEnvLookup envSub nd.inputs[1]! with | none => simp [hMn] at h8 | some mn =>
    simp only [hMn] at h8
    cases hMx : onnxValEnvLookup envSub nd.inputs[2]! with | none => simp [hMx] at h8 | some mx =>
    simp only [hMx] at h8
    split at h8
    · rename_i hMnSh hMxSh
      ((try dsimp only at h8); obtain ⟨tri, hRes, hP⟩ := except_bind_ok h8); rcases tri with ⟨spec, lo, hi⟩; cases hP
      have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
      exact ⟨[(nd.outputs[0]!, _)], rfl, hMem1 _ hOut, by
        simp [hIO, hAt, hNe, hFr0 hOut, hEnv _ _ hX, hEnv _ _ hMn, hEnv _ _ hMx, hMnSh, hMxSh, hRes]
        split <;> simp_all⟩
    · cases h8
  -- Sub
  · ((try dsimp only at h4); obtain ⟨env1, hBin, hP⟩ := except_bind_ok h4); cases hP
    have hOut : nd.outputs.size = 1 := by
      have hU := hBin; unfold evalOnnxPeBinary at hU; ((try dsimp only at hU); obtain ⟨hIO, _⟩ := except_ite_throw_any hU)
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    obtain ⟨z, rfl, hFull⟩ := evalOnnxPeBinary_lift hEnv hFrOut hBin
    exact ⟨[(nd.outputs[0]!, z)], rfl, hMem1 z hOut, by simp [hFull]⟩
  -- Add
  · ((try dsimp only at h4); obtain ⟨env1, hBin, hP⟩ := except_bind_ok h4); cases hP
    have hOut : nd.outputs.size = 1 := by
      have hU := hBin; unfold evalOnnxPeBinary at hU; ((try dsimp only at hU); obtain ⟨hIO, _⟩ := except_ite_throw_any hU)
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    obtain ⟨z, rfl, hFull⟩ := evalOnnxPeBinary_lift hEnv hFrOut hBin
    exact ⟨[(nd.outputs[0]!, z)], rfl, hMem1 z hOut, by simp [hFull]⟩
  -- Mul
  · ((try dsimp only at h4); obtain ⟨env1, hBin, hP⟩ := except_bind_ok h4); cases hP
    have hOut : nd.outputs.size = 1 := by
      have hU := hBin; unfold evalOnnxPeBinary at hU; ((try dsimp only at hU); obtain ⟨hIO, _⟩ := except_ite_throw_any hU)
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    obtain ⟨z, rfl, hFull⟩ := evalOnnxPeBinary_lift hEnv hFrOut hBin
    exact ⟨[(nd.outputs[0]!, z)], rfl, hMem1 z hOut, by simp [hFull]⟩
  -- Div
  · ((try dsimp only at h4); obtain ⟨env1, hBin, hP⟩ := except_bind_ok h4); cases hP
    have hOut : nd.outputs.size = 1 := by
      have hU := hBin; unfold evalOnnxPeBinary at hU; ((try dsimp only at hU); obtain ⟨hIO, _⟩ := except_ite_throw_any hU)
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    obtain ⟨z, rfl, hFull⟩ := evalOnnxPeBinary_lift hEnv hFrOut hBin
    exact ⟨[(nd.outputs[0]!, z)], rfl, hMem1 z hOut, by simp [hFull]⟩
  -- Sigmoid
  · ((try dsimp only at h4); obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxSigmoid at hU
    ((try dsimp only at hU); obtain ⟨hIO, h5⟩ := except_ite_throw_any hU); ((try dsimp only at h5); obtain ⟨hAt, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h8 | some x =>
    simp only [hX, except_bind_pure] at h8
    split at h8
    · rename_i hV
      split at h8
      · rename_i y hEv; cases h8
        exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [evalOnnxSigmoid, hIO, hAt, hNe, hFr0 hOut, hEnv _ _ hX, hV, hEv]; rfl⟩
      · cases h8
    · rename_i hV
      ((try dsimp only at h8); obtain ⟨y, hY, hP2⟩ := except_map_ok h8); subst hP2
      exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [evalOnnxSigmoid, hIO, hAt, hNe, hFr0 hOut, hEnv _ _ hX, hV, hY]; rfl⟩
  -- Tanh
  · ((try dsimp only at h4); obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxTanh at hU
    ((try dsimp only at hU); obtain ⟨hOp6, h4b⟩ := except_ite_prop_throw_any hU); ((try dsimp only at h4b); obtain ⟨hIO, h5⟩ := except_ite_throw_any h4b); ((try dsimp only at h5); obtain ⟨hAt, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h8 | some x =>
    simp only [hX] at h8; ((try dsimp only at h8); obtain ⟨y, hY, hP2⟩ := except_map_ok h8); subst hP2
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [evalOnnxTanh, hOp6, hIO, hAt, hNe, hFr0 hOut, hEnv _ _ hX, hY]; rfl⟩
  -- HardSigmoid
  · ((try dsimp only at h4); obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxHardSigmoid at hU
    ((try dsimp only at hU); obtain ⟨hIO, h5⟩ := except_ite_throw_any hU); ((try dsimp only at h5); obtain ⟨ab, hAt, h6⟩ := except_bind_ok h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h8 | some x =>
    simp only [hX] at h8; ((try dsimp only at h8); obtain ⟨_, hV, h8b⟩ := except_bind_ok h8)
    split at h8b
    · rename_i y hEv; cases h8b
      exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [evalOnnxHardSigmoid, hIO, hAt, hNe, hFr0 hOut, hEnv _ _ hX, hV, hEv, bind, Except.bind, pure, Except.pure]⟩
    · cases h8b
  -- HardSwish
  · ((try dsimp only at h4); obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxHardSwish at hU
    ((try dsimp only at hU); obtain ⟨hIO, h5⟩ := except_ite_throw_any hU); ((try dsimp only at h5); obtain ⟨hAt, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h8 | some x =>
    simp only [hX] at h8; ((try dsimp only at h8); obtain ⟨_, hV, h8b⟩ := except_bind_ok h8)
    split at h8b
    · rename_i h1 hEv1
      split at h8b
      · rename_i y hEv2; cases h8b
        exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [evalOnnxHardSwish, hIO, hAt, hNe, hFr0 hOut, hEnv _ _ hX, hV, hEv1, hEv2, bind, Except.bind, pure, Except.pure]⟩
      · cases h8b
    · cases h8b
  -- Gelu
  · ((try dsimp only at h4); obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxGelu at hU
    ((try dsimp only at hU); obtain ⟨hOp20, h4b⟩ := except_ite_prop_throw_any hU); ((try dsimp only at h4b); obtain ⟨hIO, h5⟩ := except_ite_throw_any h4b); ((try dsimp only at h5); obtain ⟨app, hAt, h6⟩ := except_bind_ok h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h8 | some x =>
    simp only [hX] at h8; ((try dsimp only at h8); obtain ⟨y, hY, hP2⟩ := except_map_ok h8); subst hP2
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [evalOnnxGelu, hOp20, hIO, hAt, hNe, hFr0 hOut, hEnv _ _ hX, hY]; rfl⟩
  -- Reciprocal
  · ((try dsimp only at h4); obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxReciprocal at hU
    ((try dsimp only at hU); obtain ⟨hIO, h5⟩ := except_ite_throw_any hU); ((try dsimp only at h5); obtain ⟨hAt, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h8 | some x =>
    simp only [hX] at h8; ((try dsimp only at h8); obtain ⟨y, hY, hP2⟩ := except_map_ok h8); subst hP2
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [evalOnnxReciprocal, hIO, hAt, hNe, hFr0 hOut, hEnv _ _ hX, hY]; rfl⟩
  -- Sqrt
  · ((try dsimp only at h4); obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxSqrt at hU
    ((try dsimp only at hU); obtain ⟨hIO, h5⟩ := except_ite_throw_any hU); ((try dsimp only at h5); obtain ⟨hAt, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h8 | some x =>
    simp only [hX] at h8; ((try dsimp only at h8); obtain ⟨y, hY, hP2⟩ := except_map_ok h8); subst hP2
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [evalOnnxSqrt, hIO, hAt, hNe, hFr0 hOut, hEnv _ _ hX, hY]; rfl⟩
  -- Neg
  · ((try dsimp only at h4); obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxNeg at hU
    ((try dsimp only at hU); obtain ⟨hOp6, h4b⟩ := except_ite_prop_throw_any hU); ((try dsimp only at h4b); obtain ⟨hIO, h5⟩ := except_ite_throw_any h4b); ((try dsimp only at h5); obtain ⟨hAt, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h8 | some x =>
    simp only [hX] at h8; ((try dsimp only at h8); obtain ⟨y, hY, hP2⟩ := except_map_ok h8); subst hP2
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [evalOnnxNeg, hOp6, hIO, hAt, hNe, hFr0 hOut, hEnv _ _ hX, hY]; rfl⟩
  -- DequantizeLinear
  · ((try dsimp only at h4); obtain ⟨deq1, hDq, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxDequantizeLinear at hDq
    ((try dsimp only at hDq); obtain ⟨hOp19, h5⟩ := except_ite_prop_throw_any hDq); ((try dsimp only at h5); obtain ⟨hIO, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨attrs, hAt, h6b⟩ := except_bind_ok h6)
    ((try dsimp only at h6b); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6b); ((try dsimp only at h7); obtain ⟨hNotDup, h8⟩ := except_ite_throw_any h7)
    cases hQIn : onnxQuantInitLookup q nd.inputs[0]! with | none => simp [hQIn] at h8 | some qSpec =>
    simp only [hQIn] at h8
    ((try dsimp only at h8); obtain ⟨hFmt21, h8b⟩ := except_ite_throw_any h8)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    have hNDf : ((onnxValEnvLookup envFull nd.outputs[0]!).isSome || (onnxQuantInitLookup q nd.outputs[0]!).isSome ||
        (onnxDeqWeightLookup deq nd.outputs[0]!).isSome) = false := by
      simp only [Bool.or_eq_false_iff] at hNotDup ⊢; exact ⟨⟨hFr0 hOut, hNotDup.1.2⟩, hNotDup.2⟩
    refine ⟨[], rfl, (fun _ hm => by cases hm), ?_⟩
    simp only [evalOnnxDequantizeLinear, bind, Except.bind, pure, Except.pure,
      hOp19, hIO, hAt, hNe, hNDf, hFmt21, Bool.false_eq_true, ↓reduceIte, hQIn]
    rcases qSpec with ⟨qNm, qFmt, qSh, qCodes, qSz⟩; dsimp only at h8b ⊢
    split at h8b
    · rcases except_ite_cases h8b with ⟨hK13, h8b'⟩ | ⟨_, h8b'⟩
      · simp only [hK13, ↓reduceIte, except_bind_pure] at h8b' ⊢
        ((try dsimp only at h8b'); obtain ⟨hAxR, h8c⟩ := except_ite_throw_any h8b')
        cases hSc : onnxFp16InitLookup fp16Sub nd.inputs[1]! with | none => simp [hSc, throw, MonadExcept.throw] at h8c | some scSpec =>
        simp only [hSc] at h8c
        simp only [hAxR, Bool.false_eq_true, ↓reduceIte, hFp _ _ hSc]
        simpa [bind, Except.bind, pure, Except.pure] using congrArg (· >>= fun d => Except.ok (envFull, i64, d)) h8c
      · simp only [throw, MonadExcept.throw, bind, Except.bind] at h8b'; cases h8b'
    · rcases except_ite_cases h8b with ⟨hK1, h8b'⟩ | ⟨_, h8b'⟩
      · simp only [hK1, ↓reduceIte, except_bind_pure] at h8b' ⊢
        ((try dsimp only at h8b'); obtain ⟨hAxR, h8c⟩ := except_ite_throw_any h8b')
        cases hSc : onnxFp16InitLookup fp16Sub nd.inputs[1]! with | none => simp [hSc, throw, MonadExcept.throw] at h8c | some scSpec =>
        simp only [hSc] at h8c
        simp only [hAxR, Bool.false_eq_true, ↓reduceIte, hFp _ _ hSc]
        simpa [bind, Except.bind, pure, Except.pure] using congrArg (· >>= fun d => Except.ok (envFull, i64, d)) h8c
      · simp only [throw, MonadExcept.throw, bind, Except.bind] at h8b'; cases h8b'
    · simp only [except_bind_pure] at h8b ⊢
      ((try dsimp only at h8b); obtain ⟨hAxR, h8c⟩ := except_ite_throw_any h8b)
      cases hSc : onnxFp16InitLookup fp16Sub nd.inputs[1]! with | none => simp [hSc, throw, MonadExcept.throw] at h8c | some scSpec =>
      simp only [hSc] at h8c
      simp only [hAxR, Bool.false_eq_true, ↓reduceIte, hFp _ _ hSc]
      simpa [bind, Except.bind, pure, Except.pure] using congrArg (· >>= fun d => Except.ok (envFull, i64, d)) h8c
    · simp only [throw, MonadExcept.throw, bind, Except.bind] at h8b; cases h8b
  -- Cast
  · ((try dsimp only at h4); obtain ⟨i64_1, hCast, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxCastQuantToInt64 at hCast
    ((try dsimp only at hCast); obtain ⟨hIO, h6⟩ := except_ite_throw_any hCast); ((try dsimp only at h6); obtain ⟨_, hTo, h7⟩ := except_bind_ok h6)
    ((try dsimp only at h7); obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨hNotDup, h9⟩ := except_ite_throw_any h8)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    have hNDf : ((onnxValEnvLookup envFull nd.outputs[0]!).isSome || (onnxInt64EnvLookup i64 nd.outputs[0]!).isSome ||
        (onnxQuantInitLookup q nd.outputs[0]!).isSome || (onnxDeqWeightLookup deq nd.outputs[0]!).isSome) = false := by
      simp only [Bool.or_eq_false_iff] at hNotDup ⊢; exact ⟨⟨⟨hFr0 hOut, hNotDup.1.1.2⟩, hNotDup.1.2⟩, hNotDup.2⟩
    refine ⟨[], rfl, (fun _ hm => by cases hm), ?_⟩
    simp only [evalOnnxCastQuantToInt64, bind, Except.bind, pure, Except.pure,
      hIO, hTo, hNe, hNDf, Bool.false_eq_true, ↓reduceIte]
    simpa [bind, Except.bind, pure, Except.pure] using congrArg (· >>= fun x => Except.ok (envFull, x, deq)) h9
  -- Gather
  · ((try dsimp only at h4); obtain ⟨deq1, hG, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxGatherPal at hG
    ((try dsimp only at hG); obtain ⟨hIO, h5⟩ := except_ite_throw_any hG); ((try dsimp only at h5); obtain ⟨_, hAx, h6⟩ := except_bind_ok h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6)
    ((try dsimp only at h7); obtain ⟨hNotDup, h8⟩ := except_ite_throw_any h7)
    cases hLut : onnxFp16InitLookup fp16Sub nd.inputs[0]! with | none => simp [hLut] at h8 | some lutSpec =>
    simp only [hLut] at h8
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    have hNDf : ((onnxValEnvLookup envFull nd.outputs[0]!).isSome || (onnxInt64EnvLookup i64 nd.outputs[0]!).isSome ||
        (onnxQuantInitLookup q nd.outputs[0]!).isSome || (onnxDeqWeightLookup deq nd.outputs[0]!).isSome) = false := by
      simp only [Bool.or_eq_false_iff] at hNotDup ⊢; exact ⟨⟨⟨hFr0 hOut, hNotDup.1.1.2⟩, hNotDup.1.2⟩, hNotDup.2⟩
    refine ⟨[], rfl, (fun _ hm => by cases hm), ?_⟩
    simp only [evalOnnxGatherPal, bind, Except.bind, pure, Except.pure,
      hIO, hAx, hNe, hNDf, Bool.false_eq_true, ↓reduceIte, hFp _ _ hLut]
    simpa [bind, Except.bind, pure, Except.pure] using congrArg (· >>= fun d => Except.ok (envFull, i64, d)) h8
  -- Conv
  · have hC3 : ∀ (hEq3F : (if nd.inputs.size ≥ 1 then match onnxValEnvLookup envFull nd.inputs[0]! with | some x => x.shape.length == 3 | none => false else false) = true),
        (if (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome) = true then
          evalOnnxConvQuant1D fp16Sub envSub deq nd >>= fun env' => pure (env', i64, deq)
         else evalOnnxConv1D fp16Sub envSub nd >>= fun env' => pure (env', i64, deq)) = Except.ok (envSub', i64', deq') →
        ∃ added, envSub' = added ++ envSub ∧
          (∀ p ∈ added, p.1 ∈ nd.outputs.toList) ∧
          (if (if nd.inputs.size ≥ 1 then match onnxValEnvLookup envFull nd.inputs[0]! with | some x => x.shape.length == 3 | none => false else false) = true then
            if (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome) = true then
              evalOnnxConvQuant1D fp16Full envFull deq nd >>= fun env' => pure (env', i64, deq)
            else evalOnnxConv1D fp16Full envFull nd >>= fun env' => pure (env', i64, deq)
          else
            if (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome) = true then
              evalOnnxConvQuant fp16Full envFull deq nd >>= fun env' => pure (env', i64, deq)
            else evalOnnxConv2D envFull nd >>= fun env' => pure (env', i64, deq)) = Except.ok (added ++ envFull, i64', deq') := by
      intro hEq3F hSub
      split at hSub
      · rename_i hDW; ((try dsimp only at hSub); obtain ⟨e1, hC, hP⟩ := except_bind_ok hSub); cases hP
        have hOut : nd.outputs.size = 1 := by
          have hU := hC; unfold evalOnnxConvQuant1D at hU; ((try dsimp only at hU); obtain ⟨hIO, _⟩ := except_ite_throw_any hU)
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
        obtain ⟨y, rfl, hF⟩ := evalOnnxConvQuant1D_lift hFp hEnv hFrOut hC
        exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp only [hEq3F, hDW, ↓reduceIte, hF, except_bind_ok_eq]; rfl⟩
      · rename_i hDW; ((try dsimp only at hSub); obtain ⟨e1, hC, hP⟩ := except_bind_ok hSub); cases hP
        have hOut : nd.outputs.size = 1 := by
          have hU := hC; unfold evalOnnxConv1D at hU; ((try dsimp only at hU); obtain ⟨hIO, _⟩ := except_ite_throw_any hU)
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
        obtain ⟨y, rfl, hF⟩ := evalOnnxConv1D_lift hFp hEnv hFrOut hC
        exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp only [hEq3F, hDW, ↓reduceIte, hF, except_bind_ok_eq]; rfl⟩
    have hC2 : (if nd.inputs.size ≥ 1 then match onnxValEnvLookup envSub nd.inputs[0]! with | some x => x.shape.length == 3 | none => false else false) = false →
        (if (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome) = true then
          evalOnnxConvQuant fp16Sub envSub deq nd >>= fun env' => pure (env', i64, deq)
         else evalOnnxConv2D envSub nd >>= fun env' => pure (env', i64, deq)) = Except.ok (envSub', i64', deq') →
        ∃ added, envSub' = added ++ envSub ∧
          (∀ p ∈ added, p.1 ∈ nd.outputs.toList) ∧
          (if (if nd.inputs.size ≥ 1 then match onnxValEnvLookup envFull nd.inputs[0]! with | some x => x.shape.length == 3 | none => false else false) = true then
            if (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome) = true then
              evalOnnxConvQuant1D fp16Full envFull deq nd >>= fun env' => pure (env', i64, deq)
            else evalOnnxConv1D fp16Full envFull nd >>= fun env' => pure (env', i64, deq)
          else
            if (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome) = true then
              evalOnnxConvQuant fp16Full envFull deq nd >>= fun env' => pure (env', i64, deq)
            else evalOnnxConv2D envFull nd >>= fun env' => pure (env', i64, deq)) = Except.ok (added ++ envFull, i64', deq') := by
      intro hIs3D hSub
      split at hSub
      · rename_i hDW; ((try dsimp only at hSub); obtain ⟨e1, hC, hP⟩ := except_bind_ok hSub); cases hP
        have hOut : nd.outputs.size = 1 := by
          have hU := hC; unfold evalOnnxConvQuant at hU; ((try dsimp only at hU); obtain ⟨hIO, _⟩ := except_ite_throw_any hU)
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
        have hIn1 : nd.inputs.size ≥ 1 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hDW; omega
        have hX0Some : ∃ x0, onnxValEnvLookup envSub nd.inputs[0]! = some x0 := by
          have hU := hC; unfold evalOnnxConvQuant at hU
          ((try dsimp only at hU); obtain ⟨_, h5⟩ := except_ite_throw_any hU); ((try dsimp only at h5); obtain ⟨_, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨_, h7⟩ := except_ite_throw_any h6)
          cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h7 | some x0 => exact ⟨x0, rfl⟩
        obtain ⟨x0, hX0⟩ := hX0Some
        have hEq3F : (if nd.inputs.size ≥ 1 then match onnxValEnvLookup envFull nd.inputs[0]! with | some x => x.shape.length == 3 | none => false else false) = false := by
          simp only [hIn1, ↓reduceIte, hEnv _ _ hX0]; simpa [hIn1, hX0] using hIs3D
        obtain ⟨y, rfl, hF⟩ := evalOnnxConvQuant_lift hFp hEnv hFrOut hC
        exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp only [hEq3F, hDW, Bool.false_eq_true, ↓reduceIte, hF, except_bind_ok_eq]; rfl⟩
      · rename_i hDW; ((try dsimp only at hSub); obtain ⟨e1, hC, hP⟩ := except_bind_ok hSub); cases hP
        have hOut : nd.outputs.size = 1 := by
          have hU := hC; unfold evalOnnxConv2D at hU; ((try dsimp only at hU); obtain ⟨hIO, _⟩ := except_ite_throw_any hU)
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
        have hX0Some : nd.inputs.size ≥ 1 ∧ ∃ x0, onnxValEnvLookup envSub nd.inputs[0]! = some x0 := by
          have hU := hC; unfold evalOnnxConv2D at hU
          ((try dsimp only at hU); obtain ⟨hIO, h5⟩ := except_ite_throw_any hU); ((try dsimp only at h5); obtain ⟨_, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨_, h7⟩ := except_ite_throw_any h6)
          have hIn1 : nd.inputs.size ≥ 1 := by
            simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hIO; omega
          cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h7 | some x0 => exact ⟨hIn1, x0, rfl⟩
        obtain ⟨hIn1, x0, hX0⟩ := hX0Some
        have hEq3F : (if nd.inputs.size ≥ 1 then match onnxValEnvLookup envFull nd.inputs[0]! with | some x => x.shape.length == 3 | none => false else false) = false := by
          simp only [hIn1, ↓reduceIte, hEnv _ _ hX0]; simpa [hIn1, hX0] using hIs3D
        obtain ⟨y, rfl, hF⟩ := evalOnnxConv2D_lift hEnv hFrOut hC
        exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp only [hEq3F, hDW, Bool.false_eq_true, ↓reduceIte, hF, except_bind_ok_eq]; rfl⟩
    by_cases hG1 : nd.inputs.size ≥ 1
    · cases hX0 : onnxValEnvLookup envSub nd.inputs[0]! with
      | none =>
        have hF : (if nd.inputs.size ≥ 1 then match onnxValEnvLookup envSub nd.inputs[0]! with | some x => x.shape.length == 3 | none => false else false) = false := by
          simp [hG1, hX0]
        simp only [hG1, ↓reduceIte, hX0, Bool.false_eq_true] at h4
        exact hC2 hF h4
      | some x0 =>
        cases hL3 : (x0.shape.length == 3) with
        | true =>
          have hT : (if nd.inputs.size ≥ 1 then match onnxValEnvLookup envFull nd.inputs[0]! with | some x => x.shape.length == 3 | none => false else false) = true := by
            simp [hG1, hEnv _ _ hX0, hL3]
          simp only [hG1, ↓reduceIte, hX0, hL3] at h4
          exact hC3 hT h4
        | false =>
          have hF : (if nd.inputs.size ≥ 1 then match onnxValEnvLookup envSub nd.inputs[0]! with | some x => x.shape.length == 3 | none => false else false) = false := by
            simp [hG1, hX0, hL3]
          simp only [hG1, ↓reduceIte, hX0, hL3, Bool.false_eq_true] at h4
          exact hC2 hF h4
    · have hF : (if nd.inputs.size ≥ 1 then match onnxValEnvLookup envSub nd.inputs[0]! with | some x => x.shape.length == 3 | none => false else false) = false := by
        simp [hG1]
      simp only [hG1, ↓reduceIte, Bool.false_eq_true] at h4
      exact hC2 hF h4
  -- Gemm
  · split at h4
    · rename_i hDW; ((try dsimp only at h4); obtain ⟨env1, hG, hP⟩ := except_bind_ok h4); cases hP
      have hOut : nd.outputs.size = 1 := by
        have hU := hG; unfold evalOnnxGemmQuant at hU; ((try dsimp only at hU); obtain ⟨hIO, _⟩ := except_ite_throw_any hU)
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
      obtain ⟨y, rfl, hF⟩ := evalOnnxGemmQuant_lift hFp hEnv hFrOut hG
      exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [hDW, hF]⟩
    · rename_i hDW; ((try dsimp only at h4); obtain ⟨env1, hG, hP⟩ := except_bind_ok h4); cases hP
      have hOut : nd.outputs.size = 1 := by
        have hU := hG; unfold evalOnnxGemm at hU; ((try dsimp only at hU); obtain ⟨hIO, _⟩ := except_ite_throw_any hU)
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
      obtain ⟨y, rfl, hF⟩ := evalOnnxGemm_lift hEnv hFrOut hG
      exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [hDW, hF]⟩
  -- GlobalAveragePool
  · ((try dsimp only at h4); obtain ⟨hIO, h5⟩ := except_ite_throw_any h4); ((try dsimp only at h5); obtain ⟨hAt, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h8 | some x =>
    simp only [hX] at h8
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    split at h8
    · rename_i hXSh
      ((try dsimp only at h8); obtain ⟨hRng, h9⟩ := except_ite_throw_any h8)
      split at h9
      · rename_i y hEv; cases h9
        exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [hIO, hAt, hNe, hFr0 hOut, hEnv _ _ hX, hXSh, hRng, hEv]⟩
      · cases h9
    · cases h8
  -- ReduceMean
  · ((try dsimp only at h4); obtain ⟨env1, hR, hP⟩ := except_bind_ok h4); cases hP
    have hOut : nd.outputs.size = 1 := by
      have hU := hR; unfold evalOnnxReduceMean at hU; ((try dsimp only at hU); obtain ⟨_, h5⟩ := except_ite_prop_throw_any hU); ((try dsimp only at h5); obtain ⟨hO, _⟩ := except_ite_throw_any h5)
      simpa [bne_eq_false_iff_eq] using hO
    obtain ⟨y, rfl, hF⟩ := evalOnnxReduceMean_lift hEnv hFrOut hR
    exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [hF]⟩
  -- Softmax
  · ((try dsimp only at h4); obtain ⟨env1, hR, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxSoftmax at hR
    ((try dsimp only at hR); obtain ⟨hOp1, h5⟩ := except_ite_prop_throw_any hR); ((try dsimp only at h5); obtain ⟨hIO, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨ax1, hAt, h7⟩ := except_bind_ok h6)
    ((try dsimp only at h7); obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨_, h9⟩ := except_ite_throw_any h8)
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h9 | some x =>
    simp only [hX] at h9
    ((try dsimp only at h9); obtain ⟨hRk, h10⟩ := except_ite_throw_any h9)
    ((try dsimp only at h10); obtain ⟨v1, hs1, h11⟩ := except_bind_ok h10); ((try dsimp only at h11); obtain ⟨v2, hs2, h12⟩ := except_bind_ok h11); ((try dsimp only at h12); obtain ⟨v3, hs3, h13⟩ := except_bind_ok h12)
    ((try dsimp only at h13); obtain ⟨v4, hs4, h14⟩ := except_bind_ok h13); ((try dsimp only at h14); obtain ⟨y, hEv, hP2⟩ := except_map_ok h14); subst hP2
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    refine ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, ?_⟩
    unfold evalOnnxSoftmax
    simp only [hOp1, hIO, Bool.false_eq_true, ↓reduceIte]
    rw [hAt]; simp only [except_bind_ok_eq, hNe, hFr0 hOut, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hX]
    rw [hRk]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hs1]; simp only [except_bind_ok_eq]; rw [hs2]; simp only [except_bind_ok_eq]
    rw [hs3]; simp only [except_bind_ok_eq]; rw [hs4]; simp only [except_bind_ok_eq]
    rw [hEv]; rfl
  -- LayerNormalization
  · ((try dsimp only at h4); obtain ⟨env1, hR, hP⟩ := except_bind_ok h4); cases hP
    have hOut : nd.outputs.size = 1 := by
      have hU := hR; unfold evalOnnxLayerNorm at hU; ((try dsimp only at hU); obtain ⟨_, h5⟩ := except_ite_prop_throw_any hU); ((try dsimp only at h5); obtain ⟨hIO, _⟩ := except_ite_throw_any h5)
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    obtain ⟨y, rfl, hF⟩ := evalOnnxLayerNorm_lift hEnv hFrOut hR
    exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [hF]⟩
  -- RMSNormalization
  · ((try dsimp only at h4); obtain ⟨env1, hR, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxRmsNorm at hR
    ((try dsimp only at hR); obtain ⟨hOp23, h5⟩ := except_ite_prop_throw_any hR); ((try dsimp only at h5); obtain ⟨hIO, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨at1, hAt, h6b⟩ := except_bind_ok h6)
    ((try dsimp only at h6b); obtain ⟨hE1, h6c⟩ := except_ite_throw_any h6b); ((try dsimp only at h6c); obtain ⟨hE2, h7⟩ := except_ite_throw_any h6c)
    ((try dsimp only at h7); obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨_, h9⟩ := except_ite_throw_any h8)
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h9 | some x =>
    simp only [hX] at h9
    cases hS : onnxValEnvLookup envSub nd.inputs[1]! with | none => simp [hS] at h9 | some s =>
    simp only [hS] at h9
    ((try dsimp only at h9); obtain ⟨hr1, h10⟩ := except_ite_throw_any h9); ((try dsimp only at h10); obtain ⟨hr2, h11⟩ := except_ite_throw_any h10); ((try dsimp only at h11); obtain ⟨hr3, h12⟩ := except_ite_throw_any h11)
    ((try dsimp only at h12); obtain ⟨_, hr4, h13⟩ := except_bind_ok h12); ((try dsimp only at h13); obtain ⟨_, hr5, h14⟩ := except_bind_ok h13); ((try dsimp only at h14); obtain ⟨_, hr6, h15⟩ := except_bind_ok h14)
    ((try dsimp only at h15); obtain ⟨_, hr7, h16⟩ := except_bind_ok h15); ((try dsimp only at h16); obtain ⟨_, hr8, h17⟩ := except_bind_ok h16); ((try dsimp only at h17); obtain ⟨y, hEv, hP2⟩ := except_map_ok h17); subst hP2
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    refine ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, ?_⟩
    unfold evalOnnxRmsNorm
    simp only [hOp23, hIO, Bool.false_eq_true, ↓reduceIte]
    rw [hAt]; simp only [except_bind_ok_eq, hE1, hE2, hNe, hFr0 hOut, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hX, hEnv _ _ hS]
    rw [hr1]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hr2]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hr3]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hr4]; simp only [except_bind_ok_eq]; rw [hr5]; simp only [except_bind_ok_eq]
    rw [hr6]; simp only [except_bind_ok_eq]; rw [hr7]; simp only [except_bind_ok_eq]
    rw [hr8]; simp only [except_bind_ok_eq]; rw [hEv]; rfl
  -- GroupNormalization
  · ((try dsimp only at h4); obtain ⟨env1, hR, hP⟩ := except_bind_ok h4); cases hP
    have hOut : nd.outputs.size = 1 := by
      have hU := hR; unfold evalOnnxGroupNorm at hU; ((try dsimp only at hU); obtain ⟨_, h5⟩ := except_ite_prop_throw_any hU); ((try dsimp only at h5); obtain ⟨hIO, _⟩ := except_ite_throw_any h5)
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    obtain ⟨y, rfl, hF⟩ := evalOnnxGroupNorm_lift hFp hEnv hFrOut hR
    exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [hF]⟩
  -- BatchNormalization
  · ((try dsimp only at h4); obtain ⟨env1, hR, hP⟩ := except_bind_ok h4); cases hP
    have hOut : nd.outputs.size = 1 := by
      have hU := hR; unfold evalOnnxBatchNorm at hU; ((try dsimp only at hU); obtain ⟨_, h5⟩ := except_ite_prop_throw_any hU); ((try dsimp only at h5); obtain ⟨hIO, _⟩ := except_ite_throw_any h5)
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    obtain ⟨y, rfl, hF⟩ := evalOnnxBatchNorm_lift hFp hEnv hFrOut hR
    exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [hF]⟩
  -- MaxPool
  · ((try dsimp only at h4); obtain ⟨env1, hR, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxPool at hR
    ((try dsimp only at hR); obtain ⟨hIO, h5⟩ := except_ite_throw_any hR); ((try dsimp only at h5); obtain ⟨hNe, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨_, h7⟩ := except_ite_throw_any h6)
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h7 | some x =>
    simp only [hX] at h7; ((try dsimp only at h7); obtain ⟨at1, hAt, h8⟩ := except_bind_ok h7); ((try dsimp only at h8); obtain ⟨rp, hRp, h9⟩ := except_bind_ok h8)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    split at h9
    · rename_i y hEv; cases h9
      exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [evalOnnxPool, hIO, hNe, hFr0 hOut, hEnv _ _ hX, hAt, hRp, hEv]; rfl⟩
    · cases h9
  -- AveragePool
  · ((try dsimp only at h4); obtain ⟨env1, hR, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxPool at hR
    ((try dsimp only at hR); obtain ⟨hIO, h5⟩ := except_ite_throw_any hR); ((try dsimp only at h5); obtain ⟨hNe, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨_, h7⟩ := except_ite_throw_any h6)
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h7 | some x =>
    simp only [hX] at h7; ((try dsimp only at h7); obtain ⟨at1, hAt, h8⟩ := except_bind_ok h7); ((try dsimp only at h8); obtain ⟨rp, hRp, h9⟩ := except_bind_ok h8)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    split at h9
    · rename_i y hEv; cases h9
      exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [evalOnnxPool, hIO, hNe, hFr0 hOut, hEnv _ _ hX, hAt, hRp, hEv]; rfl⟩
    · cases h9
  -- Flatten
  · ((try dsimp only at h4); obtain ⟨hIO, h5⟩ := except_ite_throw_any h4); ((try dsimp only at h5); obtain ⟨ax, hAt, h6⟩ := except_bind_ok h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h8 | some x =>
    simp only [hX] at h8
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    split at h8
    · rename_i hXSh
      ((try dsimp only at h8); obtain ⟨hC, h9⟩ := except_ite_throw_any h8); ((try dsimp only at h9); obtain ⟨hAx, h10⟩ := except_ite_throw_any h9)
      split at h10
      · rename_i y hEv; cases h10
        exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [hIO, hAt, hNe, hFr0 hOut, hEnv _ _ hX, hXSh, hC, hAx, hEv]⟩
      · cases h10
    · cases h8
  -- Concat
  · ((try dsimp only at h4); obtain ⟨env1, hC, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxConcat at hC
    ((try dsimp only at hC); obtain ⟨hIO, h5⟩ := except_ite_throw_any hC); ((try dsimp only at h5); obtain ⟨ax, hAt, h6⟩ := except_bind_ok h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7)
    ((try dsimp only at h8); obtain ⟨ts, hLu, h9⟩ := except_bind_ok h8)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    cases ts with
    | nil => cases h9
    | cons t0 restTs =>
      dsimp only at h9
      ((try dsimp only at h9); obtain ⟨hRk, h10⟩ := except_ite_throw_any h9); ((try dsimp only at h10); obtain ⟨hAx, h11⟩ := except_ite_throw_any h10)
      split at h11
      · rename_i y hEv; cases h11
        refine ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, ?_⟩
        unfold evalOnnxConcat
        simp only [hIO, Bool.false_eq_true, ↓reduceIte]
        rw [hAt]; simp only [except_bind_ok_eq, hNe, hFr0 hOut, Bool.false_eq_true, ↓reduceIte]
        rw [lookupOnnxInputs_lift hEnv _ hLu]; simp only [except_bind_ok_eq, hRk, hAx, Bool.false_eq_true, ↓reduceIte, hEv]; rfl
      · cases h11
  -- Reshape
  · ((try dsimp only at h4); obtain ⟨env1, hR, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxReshape at hR
    ((try dsimp only at hR); obtain ⟨hOp5, h5⟩ := except_ite_prop_throw_any hR); ((try dsimp only at h5); obtain ⟨hIO, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨az, hAt, h7⟩ := except_bind_ok h6)
    ((try dsimp only at h7); obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨hND, h9⟩ := except_ite_throw_any h8)
    have hI64ND : (onnxInt64EnvLookup i64 nd.outputs[0]!).isSome = false := by
      simp only [Bool.or_eq_false_iff] at hND; exact hND.2
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h9 | some x =>
    simp only [hX] at h9
    cases hS : onnxInt64EnvLookup i64 nd.inputs[1]! with | none => simp [hS] at h9 | some sp =>
    simp only [hS] at h9
    ((try dsimp only at h9); obtain ⟨h1D, h10⟩ := except_ite_throw_any h9); ((try dsimp only at h10); obtain ⟨oSh, hRes, h11⟩ := except_bind_ok h10)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    split at h11
    · rename_i y hEv; cases h11
      exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [evalOnnxReshape, hOp5, hIO, hAt, hNe, hFr0 hOut, hI64ND, hEnv _ _ hX, hS, h1D, hRes, hEv]; rfl⟩
    · cases h11
  -- Transpose
  · ((try dsimp only at h4); obtain ⟨env1, hR, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxTranspose at hR
    ((try dsimp only at hR); obtain ⟨hIO, h5⟩ := except_ite_throw_any hR); ((try dsimp only at h5); obtain ⟨pm?, hAt, h6⟩ := except_bind_ok h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h8 | some x =>
    simp only [hX] at h8; ((try dsimp only at h8); obtain ⟨pm, hPm, h9⟩ := except_bind_ok h8)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    split at h9
    · rename_i y hEv; cases h9
      exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [evalOnnxTranspose, hIO, hAt, hNe, hFr0 hOut, hEnv _ _ hX, hPm, hEv]; rfl⟩
    · cases h9
  -- Slice
  · ((try dsimp only at h4); obtain ⟨env1, hSl, hP⟩ := except_bind_ok h4); cases hP
    have hOut : nd.outputs.size = 1 := by
      have hU := hSl; unfold evalOnnxSlice at hU; ((try dsimp only at hU); obtain ⟨_, h5⟩ := except_ite_prop_throw_any hU); ((try dsimp only at h5); obtain ⟨hIO, _⟩ := except_ite_throw_any h5)
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    obtain ⟨y, rfl, hF⟩ := evalOnnxSlice_lift hEnv hFrOut hSl
    exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [hF]⟩
  -- Split
  · ((try dsimp only at h4); obtain ⟨env1, hSp, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxSplit at hSp
    ((try dsimp only at hSp); obtain ⟨hOp13, h5⟩ := except_ite_prop_throw_any hSp); ((try dsimp only at h5); obtain ⟨hInSz, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hOutNe, h7⟩ := except_ite_throw_any h6)
    ((try dsimp only at h7); obtain ⟨attrs, hAt, h8⟩ := except_bind_ok h7); ((try dsimp only at h8); obtain ⟨_, hSpFr, h8b⟩ := except_bind_ok h8)
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h8b | some x =>
    simp only [hX] at h8b
    ((try dsimp only at h8b); obtain ⟨hRk, h9⟩ := except_ite_throw_any h8b); ((try dsimp only at h9); obtain ⟨hAx, h10⟩ := except_ite_throw_any h9); ((try dsimp only at h10); obtain ⟨hB4, h10b⟩ := except_ite_throw_any h10)
    have hSpFrFull := checkSplitOutputsFresh_lift [] nd.outputs.toList hFrOut hSpFr
    simp only [evalOnnxSplit, hOp13, hInSz, hOutNe, hAt, hSpFrFull, hEnv _ _ hX, hRk, hAx, hB4, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
    split at h10b
    · rename_i hHasSp; simp only [hHasSp, ↓reduceIte] at h10b ⊢
      cases hSpI : onnxInt64EnvLookup i64 nd.inputs[1]! with
      | none => simp [hSpI, throw, MonadExcept.throw, bind, Except.bind] at h10b
      | some spSp =>
        simp only [hSpI] at h10b ⊢
        ((try dsimp only at h10b); obtain ⟨hSp1D, h10c⟩ := except_ite_throw_any h10b); simp only [hSp1D, Bool.false_eq_true, ↓reduceIte, except_bind_pure] at h10c ⊢
        ((try dsimp only at h10c); obtain ⟨szs, hSzs, h12⟩ := except_bind_ok h10c)
        obtain ⟨added, hAddEq, hMem, hFullAux⟩ := evalOnnxSplitOutputsAux_lift x _ 0 envSub envFull nd.outputs.toList szs h12
        exact ⟨added, hAddEq, hMem, by rw [hSzs]; simp only [hFullAux]⟩
    · rename_i hNoSp; have hNoSpF := Bool.eq_false_iff.mpr hNoSp
      simp only [hNoSpF, Bool.false_eq_true, ↓reduceIte, except_bind_pure] at h10b ⊢
      ((try dsimp only at h10b); obtain ⟨szs, hSzs, h12⟩ := except_bind_ok h10b)
      obtain ⟨added, hAddEq, hMem, hFullAux⟩ := evalOnnxSplitOutputsAux_lift x _ 0 envSub envFull nd.outputs.toList szs h12
      exact ⟨added, hAddEq, hMem, by rw [hSzs]; simp only [hFullAux]⟩
  -- Unsqueeze
  · ((try dsimp only at h4); obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxUnsqueeze at hU
    ((try dsimp only at hU); obtain ⟨hOp13, h5⟩ := except_ite_prop_throw_any hU); ((try dsimp only at h5); obtain ⟨hIO, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hAt, h7⟩ := except_ite_throw_any h6)
    ((try dsimp only at h7); obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨hND, h9⟩ := except_ite_throw_any h8)
    have hI64ND : (onnxInt64EnvLookup i64 nd.outputs[0]!).isSome = false := by
      simp only [Bool.or_eq_false_iff] at hND; exact hND.2
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h9 | some x =>
    simp only [hX] at h9
    cases hAx : onnxInt64EnvLookup i64 nd.inputs[1]! with | none => simp [hAx] at h9 | some axSp =>
    simp only [hAx] at h9
    ((try dsimp only at h9); obtain ⟨h1D, h10⟩ := except_ite_throw_any h9); ((try dsimp only at h10); obtain ⟨oSh, hRes, h11⟩ := except_bind_ok h10)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    split at h11
    · rename_i y hEv; cases h11
      exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [evalOnnxUnsqueeze, hOp13, hIO, hAt, hNe, hFr0 hOut, hI64ND, hEnv _ _ hX, hAx, h1D, hRes, hEv]; rfl⟩
    · cases h11
  -- Squeeze
  · ((try dsimp only at h4); obtain ⟨env1, hSq, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxSqueeze at hSq
    ((try dsimp only at hSq); obtain ⟨hOp13, h5⟩ := except_ite_prop_throw_any hSq); ((try dsimp only at h5); obtain ⟨hIO, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hAt, h7⟩ := except_ite_throw_any h6)
    ((try dsimp only at h7); obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨hND, h9⟩ := except_ite_throw_any h8)
    have hI64ND : (onnxInt64EnvLookup i64 nd.outputs[0]!).isSome = false := by
      simp only [Bool.or_eq_false_iff] at hND; exact hND.2
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h9 | some x =>
    simp only [hX] at h9
    simp only [evalOnnxSqueeze, hOp13, hIO, hAt, hNe, hFr0 hOut, hI64ND, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hX, bind, Except.bind, pure, Except.pure]
    split at h9
    · rename_i hHasAx; simp only [hHasAx, ↓reduceIte] at h9 ⊢
      cases hAx : onnxInt64EnvLookup i64 nd.inputs[1]! with
      | none => simp [hAx, throw, MonadExcept.throw, bind, Except.bind] at h9
      | some axSp =>
        simp only [hAx] at h9 ⊢
        ((try dsimp only at h9); obtain ⟨h1D, h9b⟩ := except_ite_throw_any h9); simp only [h1D, Bool.false_eq_true, ↓reduceIte, except_bind_pure] at h9b ⊢
        ((try dsimp only at h9b); obtain ⟨oSh, hRes, h11⟩ := except_bind_ok h9b); simp only [hRes]
        split at h11
        · rename_i y _; cases h11; exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, rfl⟩
        · cases h11
    · rename_i hNoAx; have hNoAxF := Bool.eq_false_iff.mpr hNoAx
      simp only [hNoAxF, Bool.false_eq_true, ↓reduceIte, except_bind_pure] at h9 ⊢
      ((try dsimp only at h9); obtain ⟨oSh, hRes, h11⟩ := except_bind_ok h9); simp only [hRes]
      split at h11
      · rename_i y _; cases h11; exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, rfl⟩
      · cases h11
  -- Pad
  · ((try dsimp only at h4); obtain ⟨env1, hPd, hP⟩ := except_bind_ok h4); cases hP
    have hOut : nd.outputs.size = 1 := by
      have hU := hPd; unfold evalOnnxPad at hU; ((try dsimp only at hU); obtain ⟨_, h5⟩ := except_ite_prop_throw_any hU); ((try dsimp only at h5); obtain ⟨hIO, _⟩ := except_ite_throw_any h5)
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    obtain ⟨y, rfl, hF⟩ := evalOnnxPad_lift hFp hEnv hFrOut hPd
    exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [hF]⟩
  -- MatMul
  · ((try dsimp only at h4); obtain ⟨env1, hM, hP⟩ := except_bind_ok h4); cases hP
    have hOut : nd.outputs.size = 1 := by
      have hU := hM; unfold evalOnnxMatMul at hU; ((try dsimp only at hU); obtain ⟨hIO, _⟩ := except_ite_throw_any hU)
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    obtain ⟨y, rfl, hF⟩ := evalOnnxMatMul_lift hEnv hFrOut hM
    exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [hF]⟩
  -- wildcard
  · cases h4

end Vane.Proofs.E2E
