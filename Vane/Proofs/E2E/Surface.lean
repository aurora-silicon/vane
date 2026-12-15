module

import all Vane.Proofs.VerifyChain
import all Vane.Proofs.VerifyTileView
import all Vane.VerifyChain
import all Vane.VerifyTileView
import Vane.Proofs.ProofHelpers
import Vane.Proofs.BackendDag.Core
import Vane.Proofs.BackendNeAct
public import Vane.Spec.FrozenVerifyChain
public import Vane.Spec.FrozenVerifyTile
public import Vane.Spec.OnnxGraphSem

public section

/-!
# FP16 Scalar Normalization & Canonical Surface Padding Lemmas (`Vane.Proofs.E2E.Surface`)
-/

namespace Vane.Proofs.E2E

open Vane.Hwx
open Vane.Pe
open Vane.IR
open Vane.Ane
open Vane.Backend.Partition
open Vane.Backend.SpatialTile
open Vane.VerifyChain
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. Scalar FP16 `onnxFp16Relu` ↔ ANE `neRelu` Equivalence on Non-NaN Inputs
-- ============================================================================

theorem uint16_mask_fc00_of_low10_zero (u : UInt16)
    (h : (u &&& 0x03ff) = 0) : u &&& 0xfc00 = u := by
  have hNat : (u.toNat &&& 0x03ff) = 0 := by
    simpa [UInt16.toNat_and] using congrArg UInt16.toNat h
  apply UInt16.toNat_inj.mp
  rw [UInt16.toNat_and]
  have hLt : u.toNat < 65536 := u.toNat_lt
  change u.toNat &&& 64512 = u.toNat
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 10
  · have hLo : (u.toNat &&& 0x03ff).testBit i = false := by rw [hNat]; simp
    rw [Nat.testBit_and] at hLo
    have hMaskLo : (0x03ff : Nat).testBit i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hMaskLo, Bool.and_true] at hLo
    rw [hLo, Bool.false_and]
  · by_cases hi16 : i < 16
    · have hMaskHi : (64512 : Nat).testBit i = true := by
        have : i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hMaskHi, Bool.and_true]
    · have hZero : u.toNat.testBit i = false := by
        have hGe16 : 16 ≤ i := by omega
        have hPow16 : (65536 : Nat) ≤ 2 ^ i := by
          have : (65536 : Nat) = 2 ^ 16 := by decide
          rw [this]
          exact Nat.pow_le_pow_right (by omega) hGe16
        have hPow : u.toNat < 2 ^ i := Nat.lt_of_lt_of_le hLt hPow16
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hPow]
      rw [hZero, Bool.false_and]

theorem onnxFp16Relu_eq_neRelu (u : UInt16) (h : isF16NaN u = false) :
    onnxFp16Relu u = neRelu u := by
  unfold onnxFp16Relu neRelu neNorm
  rw [h]; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hz : (u == 0x8000) = true
  · have hu : u = 0x8000 := beq_iff_eq.mp hz
    subst hu; decide
  · have hzf : (u == 0x8000) = false := Bool.eq_false_iff.mpr hz
    rw [hzf]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hexp : ((u &&& 0x7c00) == 0x7c00) = true
    · rw [hexp]; simp only [↓reduceIte]
      unfold isF16NaN at h
      rw [hexp] at h
      simp only [Bool.true_and, bne_eq_false_iff_eq] at h
      rw [uint16_mask_fc00_of_low10_zero u h]
    · have hexpf : ((u &&& 0x7c00) == 0x7c00) = false := Bool.eq_false_iff.mpr hexp
      rw [hexpf]; simp

theorem isF16NaN_onnxFp16Relu (u : UInt16) (h : isF16NaN u = false) :
    isF16NaN (onnxFp16Relu u) = false := by
  unfold onnxFp16Relu
  rw [h]; simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · decide
  · exact h

theorem isF16NaN_false_of_neNorm {u : UInt16} (hu : neNorm u = u) :
    isF16NaN u = false := by
  unfold neNorm at hu
  by_cases hz : (u == 0x8000) = true
  · have h := beq_iff_eq.mp hz; subst h; decide
  · have hzf : (u == 0x8000) = false := Bool.eq_false_iff.mpr hz
    rw [hzf] at hu; simp only [Bool.false_eq_true, ↓reduceIte] at hu
    by_cases hexp : ((u &&& 0x7c00) == 0x7c00) = true
    · rw [hexp] at hu; simp only [↓reduceIte] at hu
      unfold isF16NaN
      rw [hexp, Bool.true_and, bne_eq_false_iff_eq]
      have hMask : ((u &&& 0xfc00) &&& 0x03ff) = 0 := by
        apply UInt16.toNat_inj.mp
        rw [UInt16.toNat_and, UInt16.toNat_and]
        have hEq : (u.toNat &&& (0xfc00 : UInt16).toNat) &&& (0x03ff : UInt16).toNat =
            u.toNat &&& ((0xfc00 : UInt16).toNat &&& (0x03ff : UInt16).toNat) :=
          Nat.and_assoc ..
        rw [hEq]
        have hZero : (0xfc00 : UInt16).toNat &&& (0x03ff : UInt16).toNat = 0 := by decide
        rw [hZero, Nat.and_zero]; rfl
      rw [← hu]
      exact hMask
    · unfold isF16NaN
      rw [Bool.eq_false_iff.mpr hexp]; rfl

theorem isF16NaN_neNorm (u : UInt16) : isF16NaN (neNorm u) = false := by
  unfold neNorm
  split
  · decide
  · split
    · unfold isF16NaN
      have hMask : ((u &&& 0xfc00) &&& 0x03ff) = 0 := by
        apply UInt16.toNat_inj.mp
        rw [UInt16.toNat_and, UInt16.toNat_and, Nat.and_assoc]
        have hZero : (0xfc00 : UInt16).toNat &&& (0x03ff : UInt16).toNat = 0 := by decide
        rw [hZero, Nat.and_zero]; rfl
      simp [hMask]
    · rename_i _ hexp
      unfold isF16NaN
      rw [Bool.eq_false_iff.mpr hexp]; rfl

theorem isF16NaN_onnxFp16Clip (lo hi u : UInt16)
    (hLo : isFiniteNormF16 lo = true) (hHi : isFiniteNormF16 hi = true)
    (hU : isF16NaN u = false) :
    isF16NaN (onnxFp16Clip lo hi u) = false := by
  unfold onnxFp16Clip f16Clamp
  rw [hU]; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold isFiniteNormF16 at hLo hHi
  simp only [Bool.and_eq_true, beq_iff_eq] at hLo hHi
  split
  · exact isF16NaN_false_of_neNorm hLo.2
  · split
    · exact isF16NaN_false_of_neNorm hHi.2
    · exact isF16NaN_neNorm u

theorem isF16NaN_peF16Binary (op : Machine.BinaryOp) (a b : UInt16) :
    isF16NaN (peF16Binary op a b) = false :=
  isF16NaN_false_of_neNorm (neNorm_peF16Binary op a b)

theorem isF16NaN_q15ToFp16 (a : MacAcc) :
    isF16NaN (q15ToFp16 a) = false :=
  isF16NaN_false_of_neNorm (neNorm_q15ToFp16 a)

theorem isF16NaN_evalPeReduceCell (sH sD w : Nat) (kind : PeReduceKind)
    (readIn : Nat → Nat → Nat → UInt16) :
    isF16NaN (evalPeReduceCell sH sD w kind readIn) = false :=
  isF16NaN_false_of_neNorm (neNorm_evalPeReduceCell sH sD w kind readIn)

theorem isF16NaN_evalPePoolPixel (hin win kh kw sy sx pt pl : Nat) (kind : PePoolKind)
    (readIn : Nat → Nat → Nat → UInt16) (ch oy ox : Nat) :
    isF16NaN (evalPePoolPixel hin win kh kw sy sx pt pl kind readIn ch oy ox) = false :=
  isF16NaN_false_of_neNorm (Vane.Proofs.neNorm_evalPePoolPixel hin win kh kw sy sx pt pl kind readIn ch oy ox)

theorem isF16NaN_evalNePoolPixel (hin win kh kw sy sx pt pl : Nat) (kind : NePoolKind)
    (readIn : Nat → Nat → Nat → UInt16) (ch oy ox : Nat) :
    isF16NaN (evalNePoolPixel hin win kh kw sy sx pt pl kind readIn ch oy ox) = false :=
  isF16NaN_false_of_neNorm (Vane.Proofs.neNorm_evalNePoolPixel hin win kh kw sy sx pt pl kind readIn ch oy ox)

theorem isF16NaN_lutTable_eval (t : LutTable) (preScale : UInt16)
    (inputShift? : Option UInt16) (u : UInt16) (fromConv : Bool := false) :
    isF16NaN (t.eval preScale inputShift? u fromConv) = false :=
  isF16NaN_false_of_neNorm (Vane.Proofs.neNorm_lutTable_eval t preScale inputShift? u fromConv)

-- ============================================================================
-- 2. Surface Indexing, `surfaceOf`, and Canonical Padding Lemmas
-- ============================================================================

theorem surfRow_ge (d : TensorDims) : 2 * d.w ≤ surfRow d := by
  unfold surfRow Vane.Binary.alignUp
  dsimp only
  split
  · exact Nat.le_refl _
  · split <;> omega

theorem surfRow_pos (d : TensorDims) (hw : 0 < d.w) : 0 < surfRow d := by
  have := surfRow_ge d; omega

theorem surfRow_even (d : TensorDims) : surfRow d % 2 = 0 := by
  unfold surfRow Vane.Binary.alignUp
  dsimp only
  split
  · omega
  · split <;> omega

theorem surfPlane_pos (d : TensorDims) (hh : 0 < d.h) (hw : 0 < d.w) :
    0 < surfPlane d :=
  Nat.mul_pos hh (surfRow_pos d hw)

theorem surfPlane_even (d : TensorDims) : surfPlane d % 2 = 0 := by
  unfold surfPlane
  rw [Nat.mul_mod, surfRow_even]; simp

theorem surfOffset_even (d : TensorDims) (ch r col : Nat) :
    surfOffset d ch r col % 2 = 0 := by
  unfold surfOffset
  have h1 : (ch * surfPlane d) % 2 = 0 := by rw [Nat.mul_mod, surfPlane_even]; simp
  have h2 : (r * surfRow d) % 2 = 0 := by rw [Nat.mul_mod, surfRow_even]; simp
  omega

theorem surfOffset_lt_surfSpan (d : TensorDims)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    surfOffset d ch.val r.val col.val < surfSpan d := by
  unfold surfOffset surfSpan surfPlane
  have hr : 2 * col.val < surfRow d := by have := surfRow_ge d; omega
  have h1 : r.val * surfRow d + 2 * col.val < d.h * surfRow d := by
    have hle : (r.val + 1) * surfRow d ≤ d.h * surfRow d := Nat.mul_le_mul_right _ r.isLt
    rw [Nat.add_mul, Nat.one_mul] at hle; omega
  have h2 : ch.val * (d.h * surfRow d) + (r.val * surfRow d + 2 * col.val) <
      d.c * (d.h * surfRow d) := by
    have hle : (ch.val + 1) * (d.h * surfRow d) ≤ d.c * (d.h * surfRow d) :=
      Nat.mul_le_mul_right _ ch.isLt
    rw [Nat.add_mul, Nat.one_mul] at hle; omega
  omega

theorem surfOffset_div2_lt (d : TensorDims)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    surfOffset d ch.val r.val col.val / 2 < surfSpan d / 2 := by
  have hlt := surfOffset_lt_surfSpan d ch r col
  have hev := surfOffset_even d ch.val r.val col.val
  have hsp : surfSpan d % 2 = 0 := by
    unfold surfSpan; rw [Nat.mul_mod, surfPlane_even]; simp
  omega

theorem surfOffset_decode (d : TensorDims)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    let b := surfOffset d ch.val r.val col.val
    b / surfPlane d = ch.val ∧
    b % surfPlane d / surfRow d = r.val ∧
    b % surfPlane d % surfRow d / 2 = col.val := by
  dsimp only [surfOffset]
  have hWPos : 0 < d.w := Nat.lt_of_le_of_lt (Nat.zero_le _) col.isLt
  have hHPos : 0 < d.h := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  have hRPos : 0 < surfRow d := surfRow_pos d hWPos
  have hPPos : 0 < surfPlane d := surfPlane_pos d hHPos hWPos
  have hcol : 2 * col.val < surfRow d := by have := surfRow_ge d; omega
  have hrw : r.val * surfRow d + 2 * col.val < surfPlane d := by
    unfold surfPlane
    have hle : (r.val + 1) * surfRow d ≤ d.h * surfRow d := Nat.mul_le_mul_right _ r.isLt
    rw [Nat.add_mul, Nat.one_mul] at hle; omega
  have hAssoc : ch.val * surfPlane d + r.val * surfRow d + 2 * col.val =
      ch.val * surfPlane d + (r.val * surfRow d + 2 * col.val) := Nat.add_assoc ..
  have hDiv1 : (ch.val * surfPlane d + r.val * surfRow d + 2 * col.val) / surfPlane d = ch.val := by
    rw [hAssoc, Nat.mul_comm ch.val (surfPlane d), Nat.mul_add_div hPPos,
      Nat.div_eq_of_lt hrw, Nat.add_zero]
  have hMod1 : (ch.val * surfPlane d + r.val * surfRow d + 2 * col.val) % surfPlane d =
      r.val * surfRow d + 2 * col.val := by
    rw [hAssoc, Nat.mul_comm ch.val (surfPlane d), Nat.mul_add_mod, Nat.mod_eq_of_lt hrw]
  have hDiv2 : (r.val * surfRow d + 2 * col.val) / surfRow d = r.val := by
    rw [Nat.mul_comm r.val (surfRow d), Nat.mul_add_div hRPos,
      Nat.div_eq_of_lt hcol, Nat.add_zero]
  have hMod2 : (r.val * surfRow d + 2 * col.val) % surfRow d = 2 * col.val := by
    rw [Nat.mul_comm r.val (surfRow d), Nat.mul_add_mod, Nat.mod_eq_of_lt hcol]
  refine ⟨hDiv1, by rw [hMod1]; exact hDiv2, by rw [hMod1, hMod2]; omega⟩

theorem elem_surfaceOf_e2e (d : TensorDims) (t : Tensor UInt16 d)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    elem d (surfaceOf d t) ch r col = some (t ch r col) := by
  unfold elem surfaceOf
  have hlt := surfOffset_div2_lt d ch r col
  have hev := surfOffset_even d ch.val r.val col.val
  have h2 : 2 * (surfOffset d ch.val r.val col.val / 2) = surfOffset d ch.val r.val col.val := by omega
  have hsz : surfOffset d ch.val r.val col.val / 2 < (Array.ofFn (n := surfSpan d / 2) fun i =>
      if h : 2 * i.val / surfPlane d < d.c ∧ 2 * i.val % surfPlane d / surfRow d < d.h ∧
          2 * i.val % surfPlane d % surfRow d / 2 < d.w then
        some (t ⟨2 * i.val / surfPlane d, h.1⟩ ⟨2 * i.val % surfPlane d / surfRow d, h.2.1⟩
          ⟨2 * i.val % surfPlane d % surfRow d / 2, h.2.2⟩)
      else none).size := by
    simpa [Array.size_ofFn] using hlt
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz, Option.getD_some, Array.getElem_ofFn]
  simp only [h2]
  obtain ⟨h1, h2', h3⟩ := surfOffset_decode d ch r col
  simp only [h1, h2', h3, ch.isLt, r.isLt, col.isLt, and_self, ↓reduceDIte]

theorem surfaceAllActivePresent_surfaceOf (d : TensorDims) (t : Tensor UInt16 d) :
    surfaceAllActivePresent d (surfaceOf d t) = true := by
  unfold surfaceAllActivePresent
  simp only [List.all_eq_true, List.mem_range]
  intro ch hch r hr col hcol
  have h := elem_surfaceOf_e2e d t ⟨ch, hch⟩ ⟨r, hr⟩ ⟨col, hcol⟩
  unfold elem at h
  rw [h]; rfl

theorem surfaceReadTensor_surfaceOf (d : TensorDims) (t : Tensor UInt16 d) :
    surfaceReadTensor d (surfaceOf d t) = t := by
  funext ch r col
  unfold surfaceReadTensor
  rw [elem_surfaceOf_e2e]; rfl

theorem surfaceOf_getElem_some_prop (P : UInt16 → Prop) (d : TensorDims) (t : Tensor UInt16 d)
    (hSurf : ∀ (j : Fin (surfaceOf d t).size) (u : UInt16),
      (surfaceOf d t)[j]'j.isLt = some u → P u)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    P (t ch r col) := by
  have hlt : surfOffset d ch.val r.val col.val / 2 < (surfaceOf d t).size := by
    simp only [surfaceOf, Array.size_ofFn]
    exact surfOffset_div2_lt d ch r col
  have he := elem_surfaceOf_e2e d t ch r col
  unfold elem at he
  simp only [Array.getD, hlt, ↓reduceDIte] at he
  exact hSurf ⟨surfOffset d ch.val r.val col.val / 2, hlt⟩ (t ch r col) he

theorem tensorToTensorValLogical_tensorValToTensorLogical
    (logSh : List Nat) (d : TensorDims) (hsh : logicalToDims? logSh = some d)
    (t : TensorVal UInt16) (ht : t.shape = logSh) :
    tensorToTensorValLogical logSh d hsh (tensorValToTensorLogical d t (ht ▸ hsh)) = t := by
  cases t with
  | mk sh data =>
    dsimp only at ht
    subst ht
    dsimp only [tensorToTensorValLogical, tensorValToTensorLogical]
    congr 1
    funext idx
    dsimp only [flatIdx4D]
    congr 1
    apply Fin.ext
    have hIdx : idx.val < d.c * (d.h * d.w) := shapeProd_of_logicalToDims hsh ▸ idx.isLt
    have hHwPos : 0 < d.h * d.w := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hIdx
    have hWPos : 0 < d.w := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hHwPos
    have h1 : idx.val / (d.h * d.w) * (d.h * d.w) + idx.val % (d.h * d.w) = idx.val := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod idx.val (d.h * d.w)
    have h2 : (idx.val % (d.h * d.w)) / d.w * d.w + (idx.val % (d.h * d.w)) % d.w =
        idx.val % (d.h * d.w) := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod (idx.val % (d.h * d.w)) d.w
    dsimp only
    omega

/-- Canonical 64B-row-stride padding invariant matching `surfaceOf d`. -/
@[expose] def SurfaceHasCanonicalPadding (d : TensorDims) (s : Machine.Surface UInt16) : Prop :=
  s.size = surfSpan d / 2 ∧
  ∀ (i : Nat) (hi : i < s.size),
    let b := 2 * i
    let ch := b / surfPlane d
    let r := b % surfPlane d / surfRow d
    let xb := b % surfPlane d % surfRow d
    ¬ (ch < d.c ∧ r < d.h ∧ xb / 2 < d.w) → s[i]'hi = none

theorem surface_eq_surfaceOf_of_canonical (d : TensorDims)
    (s : Machine.Surface UInt16) (t : Tensor UInt16 d)
    (hPad : SurfaceHasCanonicalPadding d s)
    (hElem : ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w), elem d s ch r col = some (t ch r col)) :
    s = surfaceOf d t := by
  apply Array.ext
  · simp [surfaceOf, hPad.1]
  · intro i hi1 hi2
    simp only [surfaceOf, Array.getElem_ofFn]
    by_cases hIn :
        (2 * i) / surfPlane d < d.c ∧
        (2 * i) % surfPlane d / surfRow d < d.h ∧
        (2 * i) % surfPlane d % surfRow d / 2 < d.w
    · simp only [hIn]
      let ch : Fin d.c := ⟨(2 * i) / surfPlane d, hIn.1⟩
      let r : Fin d.h := ⟨(2 * i) % surfPlane d / surfRow d, hIn.2.1⟩
      let col : Fin d.w := ⟨(2 * i) % surfPlane d % surfRow d / 2, hIn.2.2⟩
      have hXbEv : ((2 * i) % surfPlane d % surfRow d) % 2 = 0 := by
        have h1 : (2 * i) % surfPlane d % 2 = 0 := by
          have hm := Nat.div_add_mod (2 * i) (surfPlane d)
          have hPev : (surfPlane d * ((2 * i) / surfPlane d)) % 2 = 0 := by
            rw [Nat.mul_mod, surfPlane_even]; simp
          omega
        have hm2 := Nat.div_add_mod ((2 * i) % surfPlane d) (surfRow d)
        have hRev : (surfRow d * ((2 * i) % surfPlane d / surfRow d)) % 2 = 0 := by
          rw [Nat.mul_mod, surfRow_even]; simp
        omega
      have hOff : surfOffset d ch.val r.val col.val = 2 * i := by
        unfold surfOffset
        dsimp only [ch, r, col]
        have h1 := Nat.div_add_mod (2 * i) (surfPlane d)
        have h2 := Nat.div_add_mod ((2 * i) % surfPlane d) (surfRow d)
        rw [Nat.mul_comm (_ / surfPlane d), Nat.mul_comm (_ / surfRow d)]
        omega
      have he := hElem ch r col
      unfold elem at he
      rw [hOff] at he
      have hDiv2 : 2 * i / 2 = i := by omega
      rw [hDiv2, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi1, Option.getD_some] at he
      exact he
    · rw [dite_eq_right (fun h => absurd h hIn)]
      exact hPad.2 i hi1 hIn

theorem replicate_none_canonicalPadding (d : TensorDims) :
    SurfaceHasCanonicalPadding d (Array.replicate (surfSpan d / 2) none) := by
  refine ⟨by simp, fun i hi _ => by simp⟩

theorem scatterTileOutput_canonicalPadding (fullOutD tileOutD : TensorDims)
    (tileByteOff : Nat) (t : TilePlacement) (yTile acc : Machine.Surface UInt16)
    (hAcc : SurfaceHasCanonicalPadding fullOutD acc) :
    SurfaceHasCanonicalPadding fullOutD (scatterTileOutput fullOutD tileOutD tileByteOff t yTile acc) := by
  refine ⟨by simp [scatterTileOutput], fun i hi hNot => ?_⟩
  simp only [scatterTileOutput, Array.getElem_ofFn]
  have hAccNone : acc.getD i none = none := by
    simp only [Array.getD]
    split
    · rename_i hlt; exact hAcc.2 i hlt hNot
    · rfl
  cases hC : MemPort.coordOf
      { layout := .chw, base := 0, chanStride := surfPlane fullOutD, rowStride := surfRow fullOutD }
      fullOutD.c fullOutD.h fullOutD.w (2 * i) with
  | none => exact hAccNone
  | some coord =>
    exfalso
    rcases coord with ⟨ch, y, x⟩
    unfold MemPort.coordOf at hC
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hC
    split at hC
    · rename_i hc
      cases hC
      exact hNot ⟨hc.1, hc.2.1, hc.2.2.2⟩
    · cases hC

theorem runTiledConcurrentStep_canonicalPadding
    (fullInD : TensorDims) (outSpecs : Array DagAneOutput) (tiled : SpatialTiledProgram)
    (fullInSurf : Machine.Surface UInt16) (tileTraces : Fin tiled.tiles.size → List MicroOp)
    (ti : Nat) (acc outSurfs : Array (Machine.Surface UInt16))
    (hAccSz : acc.size = outSpecs.size)
    (hAccPad : ∀ (oi : Fin outSpecs.size),
      SurfaceHasCanonicalPadding (outSpecs[oi]'oi.isLt).dims (acc[oi.val]'(hAccSz.symm ▸ oi.isLt)))
    (hRun : runTiledConcurrentStep fullInD outSpecs tiled fullInSurf tileTraces ti acc = .ok outSurfs) :
    ∃ hSz : outSurfs.size = outSpecs.size,
      ∀ (oi : Fin outSpecs.size),
        SurfaceHasCanonicalPadding (outSpecs[oi]'oi.isLt).dims (outSurfs[oi.val]'(hSz.symm ▸ oi.isLt)) := by
  unfold runTiledConcurrentStep at hRun
  split at hRun
  · rename_i hti
    dsimp only at hRun
    cases hP : tiled.programs[(tiled.tiles[ti]'hti).programIdx]? with
    | none => rw [hP] at hRun; cases hRun
    | some p =>
      rw [hP] at hRun; dsimp only [pure, Except.pure, bind, Except.bind] at hRun
      obtain ⟨parsedInfo, _, hRun2⟩ := except_bind_ok hRun
      obtain ⟨hwOuts, _, hRun3⟩ := except_bind_ok hRun2
      cases hOut0 : hwOuts[0]? with
      | none => rw [hOut0] at hRun3; cases hRun3
      | some yTile =>
        rw [hOut0] at hRun3; dsimp only [pure, Except.pure, bind, Except.bind] at hRun3
        refine runTiledConcurrentStep_canonicalPadding fullInD outSpecs tiled fullInSurf
          tileTraces (ti + 1) _ outSurfs (by simp) (fun oi => ?_) hRun3
        simp only [Array.getElem_ofFn]
        have hGet : acc.getD oi.val #[] = acc[oi.val]'(hAccSz.symm ▸ oi.isLt) := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (hAccSz.symm ▸ oi.isLt), Option.getD_some]
        rw [hGet]
        exact scatterTileOutput_canonicalPadding _ _ _ _ _ _ (hAccPad oi)
  · cases hRun
    exact ⟨hAccSz, hAccPad⟩
termination_by tiled.tiles.size - ti

theorem runTiledConcurrent_canonicalPadding
    (fullInD : TensorDims) (outSpecs : Array DagAneOutput) (tiled : SpatialTiledProgram)
    (fullInSurf : Machine.Surface UInt16) (tileTraces : Fin tiled.tiles.size → List MicroOp)
    (outSurfs : Array (Machine.Surface UInt16))
    (hRun : runTiledConcurrent fullInD outSpecs tiled fullInSurf tileTraces = .ok outSurfs) :
    ∃ hSz : outSurfs.size = outSpecs.size,
      ∀ (oi : Fin outSpecs.size),
        SurfaceHasCanonicalPadding (outSpecs[oi]'oi.isLt).dims (outSurfs[oi.val]'(hSz.symm ▸ oi.isLt)) := by
  unfold runTiledConcurrent at hRun
  exact runTiledConcurrentStep_canonicalPadding fullInD outSpecs tiled fullInSurf tileTraces 0
    _ outSurfs (by simp) (fun oi => by
      simp only [Array.getElem_ofFn]
      exact replicate_none_canonicalPadding _) hRun

theorem unpackOutputSurface_canonicalPadding (d : TensorDims) (byteOff : Nat)
    (yHwx : Machine.Surface UInt16) :
    SurfaceHasCanonicalPadding d (unpackOutputSurface d byteOff yHwx) := by
  refine ⟨by simp [unpackOutputSurface], fun i hi hNot => ?_⟩
  simp only [unpackOutputSurface, Array.getElem_ofFn, hNot, ↓reduceIte]

theorem runChainStagesConcurrent_canonicalPadding
    (constantsBlob : ByteArray)
    (stages : Array CompiledStage)
    (graphInputs : Array (Machine.Surface UInt16))
    (stageTraces : Array (List MicroOp))
    (i : Nat) (hLe : i ≤ stages.size)
    (prevStageOuts allStageOuts : Array (Array (Machine.Surface UInt16)))
    (hPrevSz : prevStageOuts.size = i)
    (hPrevInv : ∀ (si : Nat) (hsi : si < prevStageOuts.size) (hs : si < stages.size),
      ∃ hOutSz : prevStageOuts[si].size = stages[si].outputs.size,
        ∀ (oi : Nat) (hoi : oi < stages[si].outputs.size),
          SurfaceHasCanonicalPadding (shape4DToDims stages[si].outputs[oi].shape)
            (prevStageOuts[si][oi]'(hOutSz.symm ▸ hoi)))
    (hRun : runChainStagesConcurrent constantsBlob stages graphInputs stageTraces i prevStageOuts = .ok allStageOuts) :
    ∃ hSz : allStageOuts.size = stages.size,
      ∀ (si : Nat) (hsi : si < stages.size),
        ∃ hOutSz : (allStageOuts[si]'(hSz.symm ▸ hsi)).size = stages[si].outputs.size,
          ∀ (oi : Nat) (hoi : oi < stages[si].outputs.size),
            SurfaceHasCanonicalPadding (shape4DToDims stages[si].outputs[oi].shape)
              ((allStageOuts[si]'(hSz.symm ▸ hsi))[oi]'(hOutSz.symm ▸ hoi)) := by
  unfold runChainStagesConcurrent at hRun
  split at hRun
  · rename_i hi
    dsimp only at hRun
    cases hTr : stageTraces[i]? with
    | none => rw [hTr] at hRun; cases hRun
    | some tr =>
      rw [hTr] at hRun; dsimp only at hRun
      cases hIn : resolveStageInputs constantsBlob graphInputs prevStageOuts stages[i].inputRefs with
      | error e => rw [hIn] at hRun; cases hRun
      | ok stageInSurfs =>
        rw [hIn] at hRun; dsimp only at hRun
        cases hVal : validateHwx stages[i].compiled.hwx with
        | error e => rw [hVal] at hRun; cases hRun
        | ok info =>
          rw [hVal] at hRun; dsimp only at hRun
          cases hConc : runProgramConcurrent stages[i].compiled.hwx info stageInSurfs tr with
          | error e => rw [hConc] at hRun; cases hRun
          | ok hwOuts =>
            rw [hConc] at hRun; dsimp only at hRun
            cases hList : hwOuts.toList with
            | nil => rw [hList] at hRun; cases hRun
            | cons yHwx rest =>
              cases rest with
              | cons _ _ => rw [hList] at hRun; cases hRun
              | nil =>
                rw [hList] at hRun; dsimp only at hRun
                refine runChainStagesConcurrent_canonicalPadding constantsBlob stages graphInputs stageTraces
                  (i + 1) (by omega) _ allStageOuts (by simp [hPrevSz]) (fun si hsi hs => ?_) hRun
                rw [Array.size_push] at hsi
                by_cases hLast : si = prevStageOuts.size
                · subst hLast
                  have hSiEq : prevStageOuts.size = i := hPrevSz
                  simp only [Array.getElem_push_eq]
                  refine ⟨by simp [unpackStageOutputs, hSiEq], fun oi hoi => ?_⟩
                  subst hSiEq
                  simp only [unpackStageOutputs, Array.getElem_ofFn]
                  exact unpackOutputSurface_canonicalPadding _ _ _
                · have hsi' : si < prevStageOuts.size := by omega
                  simp only [Array.getElem_push_lt hsi']
                  exact hPrevInv si hsi' hs
  · rename_i hNotLt
    cases hRun
    have hEq : prevStageOuts.size = stages.size := by omega
    exact ⟨hEq, fun si hsi => hPrevInv si (hEq.symm ▸ hsi) hsi⟩
termination_by stages.size - i

theorem collectChainOutputs_go_canonical
    (stages : Array CompiledStage)
    (allStageOuts : Array (Array (Machine.Surface UInt16)))
    (outRefs : Array ChainOutputRef)
    (hAllSz : allStageOuts.size = stages.size)
    (hStagePad : ∀ (si : Nat) (hsi : si < stages.size),
      ∃ hOutSz : (allStageOuts[si]'(hAllSz.symm ▸ hsi)).size = stages[si].outputs.size,
        ∀ (oi : Nat) (hoi : oi < stages[si].outputs.size),
          SurfaceHasCanonicalPadding (shape4DToDims stages[si].outputs[oi].shape)
            ((allStageOuts[si]'(hAllSz.symm ▸ hsi))[oi]'(hOutSz.symm ▸ hoi)))
    (j : Nat) (hLe : j ≤ outRefs.size)
    (acc outSurfs : Array (Machine.Surface UInt16))
    (hAccSz : acc.size = j)
    (hAccInv : ∀ (k : Nat) (hk : k < acc.size) (hkr : k < outRefs.size),
      let o := outRefs[k]'hkr
      ∃ (hs : o.stageIdx < stages.size) (ho : o.outputIdx < stages[o.stageIdx].outputs.size),
        SurfaceHasCanonicalPadding (shape4DToDims stages[o.stageIdx].outputs[o.outputIdx].shape)
          (acc[k]'hk))
    (hGo : collectChainOutputs.go allStageOuts outRefs j acc = .ok outSurfs) :
    ∃ hSz : outSurfs.size = outRefs.size,
      ∀ (k : Nat) (hk : k < outRefs.size),
        let o := outRefs[k]'hk
        ∃ (hs : o.stageIdx < stages.size) (ho : o.outputIdx < stages[o.stageIdx].outputs.size),
          SurfaceHasCanonicalPadding (shape4DToDims stages[o.stageIdx].outputs[o.outputIdx].shape)
            (outSurfs[k]'(hSz.symm ▸ hk)) := by
  unfold collectChainOutputs.go at hGo
  split at hGo
  · rename_i hj
    dsimp only at hGo
    cases hBind : (allStageOuts[(outRefs[j]'hj).stageIdx]?.bind (·[(outRefs[j]'hj).outputIdx]?)) with
    | none => rw [hBind] at hGo; cases hGo
    | some surf =>
      rw [hBind] at hGo
      have hStageLtAll : (outRefs[j]'hj).stageIdx < allStageOuts.size := by
        cases hS : allStageOuts[(outRefs[j]'hj).stageIdx]? with
        | none => simp [hS] at hBind
        | some _ => exact (Array.getElem?_eq_some_iff.mp hS).1
      have hStageLt : (outRefs[j]'hj).stageIdx < stages.size := hAllSz ▸ hStageLtAll
      obtain ⟨hOutSz, hPadAt⟩ := hStagePad (outRefs[j]'hj).stageIdx hStageLt
      have hSGet : allStageOuts[(outRefs[j]'hj).stageIdx]? =
          some (allStageOuts[(outRefs[j]'hj).stageIdx]'hStageLtAll) :=
        Array.getElem?_eq_getElem hStageLtAll
      rw [hSGet, Option.bind_some] at hBind
      obtain ⟨hOutLtArr, hSurfEq⟩ := Array.getElem?_eq_some_iff.mp hBind
      have hOutLt : (outRefs[j]'hj).outputIdx < stages[(outRefs[j]'hj).stageIdx].outputs.size :=
        hOutSz ▸ hOutLtArr
      refine collectChainOutputs_go_canonical stages allStageOuts outRefs hAllSz hStagePad
        (j + 1) (by omega) _ outSurfs (by simp [hAccSz]) (fun k hk hkr => ?_) hGo
      rw [Array.size_push] at hk
      by_cases hLast : k = acc.size
      · subst hLast
        have hkEq : acc.size = j := hAccSz
        simp only [Array.getElem_push_eq]
        subst hkEq
        refine ⟨hStageLt, hOutLt, ?_⟩
        rw [← hSurfEq]
        exact hPadAt (outRefs[acc.size]'hj).outputIdx hOutLt
      · have hk' : k < acc.size := by omega
        simp only [Array.getElem_push_lt hk']
        exact hAccInv k hk' hkr
  · rename_i hNotLt
    cases hGo
    have hEq : acc.size = outRefs.size := by omega
    exact ⟨hEq, fun k hk => hAccInv k (hEq.symm ▸ hk) hk⟩
termination_by outRefs.size - j

theorem extractMultiDagAne_eq_some_desc {prog : AneProgram} (hDag : MultiDagAneProgram prog) :
    extractMultiDagAne? prog = some (multiDagAneDesc prog hDag) := by
  unfold multiDagAneDesc
  exact (Option.some_get hDag).symm

theorem extractMultiCoreDag_eq_some_desc {g : SSAGraph CoreOp} (hCore : MultiCoreDagGraph g) :
    extractMultiCoreDag? g = some (multiCoreDagDesc g hCore) := by
  unfold multiCoreDagDesc
  exact (Option.some_get hCore).symm

/-- For any `vc : VerifiedChain` and `hDag : MultiDagAneProgram vc.prog`, if `runChainConcurrent`
    succeeds with `outSurfs`, then every `outSurfs[goi]` has canonical 64B-row-stride padding
    for `(multiDagAneOuts vc.prog hDag)[goi].dims`. -/
theorem runChainConcurrent_canonicalPadding_verified
    (vc : VerifiedChain) (hDag : MultiDagAneProgram vc.prog)
    (graphInputs : Array (Machine.Surface UInt16))
    (stageTraces : Array (List MicroOp))
    (outSurfs : Array (Machine.Surface UInt16))
    (hRun : runChainConcurrent vc.part graphInputs stageTraces = .ok outSurfs) :
    ∃ hOutSz : outSurfs.size = (multiDagAneOuts vc.prog hDag).size,
      ∀ (goi : Fin (multiDagAneOuts vc.prog hDag).size),
        SurfaceHasCanonicalPadding ((multiDagAneOuts vc.prog hDag)[goi]'goi.isLt).dims
          (outSurfs[goi.val]'(hOutSz.symm ▸ goi.isLt)) := by
  have hFullExt : extractMultiDagAne? vc.prog = some (multiDagAneDesc vc.prog hDag) :=
    extractMultiDagAne_eq_some_desc hDag
  have hFacts := validatePartitionedChain_elim vc.valid hFullExt
  unfold runChainConcurrent at hRun
  obtain ⟨_, hRun1⟩ := except_ite_throw_ok hRun
  obtain ⟨allStageOuts, hSt, hCollect⟩ := except_bind_ok hRun1
  obtain ⟨hAllSz, hStagePad⟩ :=
    runChainStagesConcurrent_canonicalPadding vc.part.constantsBlob vc.part.stages graphInputs stageTraces 0
      (Nat.zero_le _) #[] allStageOuts rfl (fun si hsi => by simp at hsi) hSt
  obtain ⟨hOutRefsSz, hOutPad⟩ :=
    collectChainOutputs_go_canonical vc.part.stages allStageOuts vc.part.outputs hAllSz
      hStagePad 0 (Nat.zero_le _) (Array.mkEmpty vc.part.outputs.size) outSurfs
      (by simp) (fun k hk => by simp at hk) hCollect
  obtain ⟨fullInps, fullDNodes, fullSEnvFinal, fullOuts, hFullInps, hFullNds, hFullOuts,
    hFullInpsArr, hFullNdsArr, hFullOutsArr⟩ := extractMultiDagAne_components hFullExt
  obtain ⟨hFullOutLen, hFullOutAt⟩ := extractDagOutputs_getElem hFullOuts
  have hFullOutsSz : (multiDagAneOuts vc.prog hDag).size = vc.prog.graph.outputs.size := by
    unfold multiDagAneOuts
    rw [hFullOutsArr, List.size_toArray, hFullOutLen, Array.length_toList]
  have hPartEqFull : vc.part.outputs.size = (multiDagAneOuts vc.prog hDag).size :=
    hFacts.outSizeEq.trans hFullOutsSz.symm
  refine ⟨hOutRefsSz.trans hPartEqFull, fun goi => ?_⟩
  have hGoiP : goi.val < vc.part.outputs.size := hPartEqFull.symm ▸ goi.isLt
  have hGoiRaw : goi.val < vc.prog.graph.outputs.size := hFullOutsSz ▸ goi.isLt
  obtain ⟨hs, ho, hPad⟩ := hOutPad goi.val hGoiP
  obtain ⟨_, _, hVidEq⟩ := hFacts.chainOutsOk goi.val hGoiRaw hGoiP
  let o := vc.part.outputs[goi.val]'hGoiP
  let st := vc.part.stages[o.stageIdx]'hs
  have hStFacts := hFacts.stagesOk o.stageIdx hs
  have hFindO := validateStageOutputsAux_elim hStFacts.outsOk o.outputIdx ho
  obtain ⟨ni, hNiLt, _, _, oty, hMemOty, hShOty⟩ := findNodeOutputShape_elim hFindO
  have hNiRaw : ni < vc.prog.graph.nodes.toList.length := by simpa using hNiLt
  obtain ⟨hFullNdLen, hFullNdAt⟩ := extractDagNodes_getElem hFullNds
  obtain ⟨outId, outTy, outDims, hNdOuts, hParse, hFullId, hFullDim⟩ := hFullNdAt ni hNiRaw
  rw [Array.getElem_toList] at hNdOuts
  rw [hNdOuts, List.mem_singleton, Prod.mk.injEq] at hMemOty
  rcases hMemOty with ⟨hVidM, hTyM⟩
  subst hTyM
  have hShMatch : shape4DToDims (st.outputs[o.outputIdx]'ho).shape = outDims :=
    shape4DToDims_eq_of_parseDims4D hShOty hParse
  obtain ⟨_, _, _, _, _, _, fullEnvF', hFullNodesV, hFullOutProps⟩ :=
    extractMultiDagAne_valid hFullExt
  have hOutAt := hFullOutAt goi.val (by simpa using hGoiRaw)
  have hFullOutEq : (multiDagAneOuts vc.prog hDag)[goi]'goi.isLt =
      fullOuts[goi.val]'(by rw [hFullOutLen]; simpa using hGoiRaw) := by
    unfold multiDagAneOuts; simp only [hFullOutsArr]; rfl
  have hOutIdEq : ((multiDagAneOuts vc.prog hDag)[goi]'goi.isLt).id = outId := by
    rw [hFullOutEq, hOutAt, Array.getElem_toList]
    exact hVidEq.symm.trans hVidM
  have hNiD : ni < (multiDagAneDesc vc.prog hDag).nodes.toList.length := by
    rw [hFullNdsArr, Array.length_toList, List.size_toArray, hFullNdLen]; exact hNiRaw
  have hFullNdEq : (multiDagAneDesc vc.prog hDag).nodes.toList[ni]'hNiD =
      fullDNodes[ni]'(hFullNdLen ▸ hNiRaw) := by
    simp only [hFullNdsArr]
  have hLookupFull : lookupShape fullEnvF' outId = some outDims := by
    have hLu := dagNodesValid_lookup_at hFullNodesV hNiD
    rw [hFullNdEq, hFullId, hFullDim] at hLu
    exact hLu
  have hOutSpec := (hFullOutProps ((multiDagAneOuts vc.prog hDag)[goi]'goi.isLt)
    (by unfold multiDagAneOuts; exact Array.getElem_mem_toList goi.isLt)).2
  rw [hOutIdEq, hLookupFull, Option.some.injEq] at hOutSpec
  simpa [o, st, hShMatch, hOutSpec] using hPad


end Vane.Proofs.E2E
