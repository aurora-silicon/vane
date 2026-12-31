module

public import Vane.Frontend.Lower.Helpers
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimHelpers

public section

/-!
# Extended ONNX → CoreIR Simulation Base Lemmas (`Vane.Proofs.E2E.SimExtendedBase`)

1. Generic `Except`/`ite` helper lemmas (`except_ite_throw_any`, `except_bind_pure`, …).
2. FP16 byte/word round-trip (`f16WordsToBytes_size`, `f16BytesToWords_f16WordsToBytes`)
   and init-spec filter lemmas (`lookupOnnxInitSpec_filter_name`, `lookupOnnxInitSpec_append`).

The remaining base lemmas live in the split submodules `SimExtendedBaseInit`,
`SimExtendedBaseOut`, `SimExtendedBaseOutNorm`, `SimExtendedBaseImplies`,
`SimExtendedBaseLift`, `SimExtendedBaseLiftConv`, `SimExtendedBaseLiftNorm`, and
`SimExtendedBaseLiftFinal`.
-/


namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec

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

abbrev LiftEq (outName : String) (env1 env1' env2 : OnnxValEnv)
    (rhs : Except String OnnxValEnv) : Prop :=
  ∃ y, env1' = (outName, y) :: env1 ∧ rhs = .ok ((outName, y) :: env2)

theorem liftEq_ite_throw {α : Type} {outName : String} {env1 env1' env2 : OnnxValEnv}
    {c : Bool} {e : String} {k1 k2 : α → Except String OnnxValEnv} {r1 r2 : Except String OnnxValEnv}
    (h : (if c = true then throw e >>= k1 else r1) = .ok env1')
    (hk : r1 = .ok env1' → LiftEq outName env1 env1' env2 r2) :
    LiftEq outName env1 env1' env2 (if c = true then throw e >>= k2 else r2) := by
  cases c with
  | true => cases h
  | false => exact hk h

theorem liftEq_ite_prop_throw {α : Type} {p : Prop} [Decidable p]
    {outName : String} {env1 env1' env2 : OnnxValEnv}
    {e : String} {k1 k2 : α → Except String OnnxValEnv} {r1 r2 : Except String OnnxValEnv}
    (h : (if p then throw e >>= k1 else r1) = .ok env1')
    (hk : r1 = .ok env1' → LiftEq outName env1 env1' env2 r2) :
    LiftEq outName env1 env1' env2 (if p then throw e >>= k2 else r2) := by
  by_cases hp : p
  · rw [ite_eq_left hp] at h; cases h
  · rw [ite_eq_right hp] at h ⊢; exact hk h

theorem liftEq_ite_branch {outName : String} {env1 env1' env2 : OnnxValEnv}
    {c : Bool} {t1 e1 t2 e2 : Except String OnnxValEnv}
    (h : (if c = true then t1 else e1) = .ok env1')
    (ht : t1 = .ok env1' → LiftEq outName env1 env1' env2 t2)
    (he : e1 = .ok env1' → LiftEq outName env1 env1' env2 e2) :
    LiftEq outName env1 env1' env2 (if c = true then t2 else e2) := by
  cases c with
  | true => exact ht h
  | false => exact he h

theorem liftEq_bind {α : Type} {outName : String} {env1 env1' env2 : OnnxValEnv}
    {m : Except String α} {k1 k2 : α → Except String OnnxValEnv}
    (h : (m >>= k1) = .ok env1')
    (hk : ∀ a, k1 a = .ok env1' → LiftEq outName env1 env1' env2 (k2 a)) :
    LiftEq outName env1 env1' env2 (m >>= k2) := by
  obtain ⟨a, hm, h1⟩ := ProofHelpers.except_bind_ok h
  obtain ⟨y, hy, h2⟩ := hk a h1
  exact ⟨y, hy, ProofHelpers.except_bind_eq_ok hm h2⟩

theorem liftEq_pure_cons {outName : String} {env1 env1' env2 : OnnxValEnv}
    {y : TensorVal UInt16}
    (h : (pure ((outName, y) :: env1) : Except String OnnxValEnv) = .ok env1') :
    LiftEq outName env1 env1' env2 (pure ((outName, y) :: env2)) := by
  cases h; exact ⟨y, rfl, rfl⟩

theorem liftEq_map_cons {outName : String} {env1 env1' env2 : OnnxValEnv}
    {m : Except String (TensorVal UInt16)}
    (h : ((fun y => (outName, y) :: env1) <$> m) = .ok env1') :
    LiftEq outName env1 env1' env2 ((fun y => (outName, y) :: env2) <$> m) := by
  obtain ⟨y, hm, hEq⟩ := ProofHelpers.except_map_ok h
  exact ⟨y, hEq.symm, by rw [hm]; rfl⟩

theorem liftEq_ite_bool_false {outName : String} {env1 env1' env2 : OnnxValEnv}
    {c : Bool} {a b : Except String OnnxValEnv}
    (hc : c = false) (hb : LiftEq outName env1 env1' env2 b) :
    LiftEq outName env1 env1' env2 (if c = true then a else b) := by
  rw [hc]; exact hb

theorem split_slice_args_eq (l : List Nat) (ax val : Nat) :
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

end Vane.Proofs.E2E
