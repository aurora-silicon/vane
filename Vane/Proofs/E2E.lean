module

public import Vane.Spec.FrozenE2E
import Vane.Proofs.CoreIR
import Vane.Proofs.CoreFuse
import Vane.Proofs.Fusion
import Vane.Proofs.BackendDag.Core
import Vane.Proofs.UnifiedChain
import all Vane.Proofs.VerifyChain
import all Vane.Proofs.VerifyTileView
import all Vane.Proofs.CoreToHwx
import all Vane.Frontend.Lower
import all Vane.UnifiedChain
import all Vane.VerifyChain
import all Vane.VerifyTileView
import Vane.Proofs.Emit
import Vane.Proofs.ProofHelpers

public section

/-!
# Top-Level End-to-End ONNX → HWX Soundness Proof (`Vane.Proofs.E2E`)

Proves `Vane.Proofs.E2E.compileOnnxBytes_e2e_sound : Vane.Spec.S_compileOnnxBytes_e2e_sound`
by composing:
1. `lowerOnnxNodes_sim` + `validateCoreToAne_noNeNorm_outputs`: ONNX graph semantics
   (`evalOnnxGraph`) agrees with CoreIR semantics (`evalCoreFp16Outputs`) on every valid input
   (using `InputsNonNaN` whenever `aneProgHasNeNormOp aneProg = true`, and exact `Sub`-only
   correspondence through `validateCoreToAne` whenever `aneProgHasNeNormOp aneProg = false`).
2. `e2e_core_to_chain_concurrent_sound` (for `.dag` single-HWX & `--partition` chains) and
   `e2e_core_to_tiledWithViews_concurrent_sound` (for `.spatialTile` chains) +
   `unifiedChain_e2e_concurrent_sound` (for `SafeUnifiedChain` and step verification).
3. Canonical 64B-row-stride padding preservation for `unpackOutputSurface` and `scatterTileOutput`,
   upgrading coordinate-wise `elem` equality to exact `Array (Machine.Surface UInt16)` equality
   with `evalOnnxBytes rawOnnx opts inputs`.
-/

namespace Vane.Proofs.E2E

open Vane.TaskStream
open Vane.Hwx
open Vane.Verify
open Vane.VerifiedHwx
open Vane.Pe
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.ValidateCoreToAne
open Vane.Backend.SyncAndEmit
open Vane.Backend.Partition
open Vane.Backend.SpatialTile
open Vane.VerifyChain
open Vane.VerifyTile
open Vane.VerifyTileView
open Vane.UnifiedChain
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. Scalar FP16 `onnxFp16Relu` ↔ ANE `neRelu` Equivalence on Non-NaN Inputs
-- ============================================================================

private theorem uint16_mask_fc00_of_low10_zero (u : UInt16)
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

private theorem onnxFp16Relu_eq_neRelu (u : UInt16) (h : isF16NaN u = false) :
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

private theorem isF16NaN_onnxFp16Relu (u : UInt16) (h : isF16NaN u = false) :
    isF16NaN (onnxFp16Relu u) = false := by
  unfold onnxFp16Relu
  rw [h]; simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · decide
  · exact h

private theorem isF16NaN_false_of_neNorm {u : UInt16} (hu : neNorm u = u) :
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

private theorem isF16NaN_neNorm (u : UInt16) : isF16NaN (neNorm u) = false := by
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

private theorem isF16NaN_onnxFp16Clip (lo hi u : UInt16)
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

private theorem isF16NaN_peF16Binary (op : Machine.BinaryOp) (a b : UInt16) :
    isF16NaN (peF16Binary op a b) = false :=
  isF16NaN_false_of_neNorm (neNorm_peF16Binary op a b)

private theorem isF16NaN_q15ToFp16 (a : MacAcc) :
    isF16NaN (q15ToFp16 a) = false :=
  isF16NaN_false_of_neNorm (neNorm_q15ToFp16 a)

private theorem isF16NaN_evalPeReduceCell (sH sD w : Nat) (kind : PeReduceKind)
    (readIn : Nat → Nat → Nat → UInt16) :
    isF16NaN (evalPeReduceCell sH sD w kind readIn) = false :=
  isF16NaN_false_of_neNorm (neNorm_evalPeReduceCell sH sD w kind readIn)

-- ============================================================================
-- 2. Surface Indexing, `surfaceOf`, and Canonical Padding Lemmas
-- ============================================================================

private theorem surfRow_ge (d : TensorDims) : 2 * d.w ≤ surfRow d := by
  unfold surfRow Vane.Binary.alignUp
  dsimp only
  split
  · exact Nat.le_refl _
  · split <;> omega

private theorem surfRow_pos (d : TensorDims) (hw : 0 < d.w) : 0 < surfRow d := by
  have := surfRow_ge d; omega

private theorem surfRow_even (d : TensorDims) : surfRow d % 2 = 0 := by
  unfold surfRow Vane.Binary.alignUp
  dsimp only
  split
  · omega
  · split <;> omega

private theorem surfPlane_pos (d : TensorDims) (hh : 0 < d.h) (hw : 0 < d.w) :
    0 < surfPlane d :=
  Nat.mul_pos hh (surfRow_pos d hw)

private theorem surfPlane_even (d : TensorDims) : surfPlane d % 2 = 0 := by
  unfold surfPlane
  rw [Nat.mul_mod, surfRow_even]; simp

private theorem surfOffset_even (d : TensorDims) (ch r col : Nat) :
    surfOffset d ch r col % 2 = 0 := by
  unfold surfOffset
  have h1 : (ch * surfPlane d) % 2 = 0 := by rw [Nat.mul_mod, surfPlane_even]; simp
  have h2 : (r * surfRow d) % 2 = 0 := by rw [Nat.mul_mod, surfRow_even]; simp
  omega

private theorem surfOffset_lt_surfSpan (d : TensorDims)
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

private theorem surfOffset_div2_lt (d : TensorDims)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    surfOffset d ch.val r.val col.val / 2 < surfSpan d / 2 := by
  have hlt := surfOffset_lt_surfSpan d ch r col
  have hev := surfOffset_even d ch.val r.val col.val
  have hsp : surfSpan d % 2 = 0 := by
    unfold surfSpan; rw [Nat.mul_mod, surfPlane_even]; simp
  omega

private theorem surfOffset_decode (d : TensorDims)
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

private theorem elem_surfaceOf_e2e (d : TensorDims) (t : Tensor UInt16 d)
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

private theorem surfaceAllActivePresent_surfaceOf (d : TensorDims) (t : Tensor UInt16 d) :
    surfaceAllActivePresent d (surfaceOf d t) = true := by
  unfold surfaceAllActivePresent
  simp only [List.all_eq_true, List.mem_range]
  intro ch hch r hr col hcol
  have h := elem_surfaceOf_e2e d t ⟨ch, hch⟩ ⟨r, hr⟩ ⟨col, hcol⟩
  unfold elem at h
  rw [h]; rfl

private theorem surfaceReadTensor_surfaceOf (d : TensorDims) (t : Tensor UInt16 d) :
    surfaceReadTensor d (surfaceOf d t) = t := by
  funext ch r col
  unfold surfaceReadTensor
  rw [elem_surfaceOf_e2e]; rfl

private theorem surfaceOf_getElem_some_isF16NaN (d : TensorDims) (t : Tensor UInt16 d)
    (hSurf : ∀ (j : Fin (surfaceOf d t).size) (u : UInt16),
      (surfaceOf d t)[j]'j.isLt = some u → isF16NaN u = false)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    isF16NaN (t ch r col) = false := by
  have hlt : surfOffset d ch.val r.val col.val / 2 < (surfaceOf d t).size := by
    simp only [surfaceOf, Array.size_ofFn]
    exact surfOffset_div2_lt d ch r col
  have he := elem_surfaceOf_e2e d t ch r col
  unfold elem at he
  simp only [Array.getD, hlt, ↓reduceDIte] at he
  exact hSurf ⟨surfOffset d ch.val r.val col.val / 2, hlt⟩ (t ch r col) he

private theorem surfaceOf_getElem_some_neNorm (d : TensorDims) (t : Tensor UInt16 d)
    (hSurf : ∀ (j : Fin (surfaceOf d t).size) (u : UInt16),
      (surfaceOf d t)[j]'j.isLt = some u → neNorm u = u)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    neNorm (t ch r col) = t ch r col := by
  have hlt : surfOffset d ch.val r.val col.val / 2 < (surfaceOf d t).size := by
    simp only [surfaceOf, Array.size_ofFn]
    exact surfOffset_div2_lt d ch r col
  have he := elem_surfaceOf_e2e d t ch r col
  unfold elem at he
  simp only [Array.getD, hlt, ↓reduceDIte] at he
  exact hSurf ⟨surfOffset d ch.val r.val col.val / 2, hlt⟩ (t ch r col) he

private theorem tensorToTensorValLogical_tensorValToTensorLogical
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
private def SurfaceHasCanonicalPadding (d : TensorDims) (s : Machine.Surface UInt16) : Prop :=
  s.size = surfSpan d / 2 ∧
  ∀ (i : Nat) (hi : i < s.size),
    let b := 2 * i
    let ch := b / surfPlane d
    let r := b % surfPlane d / surfRow d
    let xb := b % surfPlane d % surfRow d
    ¬ (ch < d.c ∧ r < d.h ∧ xb / 2 < d.w) → s[i]'hi = none

private theorem surface_eq_surfaceOf_of_canonical (d : TensorDims)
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

private theorem replicate_none_canonicalPadding (d : TensorDims) :
    SurfaceHasCanonicalPadding d (Array.replicate (surfSpan d / 2) none) := by
  refine ⟨by simp, fun i hi _ => by simp⟩

private theorem scatterTileOutput_canonicalPadding (fullOutD tileOutD : TensorDims)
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

private theorem runTiledConcurrentStep_canonicalPadding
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

private theorem runTiledConcurrent_canonicalPadding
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

private theorem unpackOutputSurface_canonicalPadding (d : TensorDims) (byteOff : Nat)
    (yHwx : Machine.Surface UInt16) :
    SurfaceHasCanonicalPadding d (unpackOutputSurface d byteOff yHwx) := by
  refine ⟨by simp [unpackOutputSurface], fun i hi hNot => ?_⟩
  simp only [unpackOutputSurface, Array.getElem_ofFn, hNot, ↓reduceIte]

private theorem runChainStagesConcurrent_canonicalPadding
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
    (hRun : runChainStagesConcurrent stages graphInputs stageTraces i prevStageOuts = .ok allStageOuts) :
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
      cases hIn : resolveStageInputs graphInputs prevStageOuts stages[i].inputRefs with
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
                refine runChainStagesConcurrent_canonicalPadding stages graphInputs stageTraces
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

private theorem collectChainOutputs_go_canonical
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

private theorem extractMultiDagAne_eq_some_desc {prog : AneProgram} (hDag : MultiDagAneProgram prog) :
    extractMultiDagAne? prog = some (multiDagAneDesc prog hDag) := by
  unfold multiDagAneDesc
  exact (Option.some_get hDag).symm

private theorem extractMultiCoreDag_eq_some_desc {g : SSAGraph CoreOp} (hCore : MultiCoreDagGraph g) :
    extractMultiCoreDag? g = some (multiCoreDagDesc g hCore) := by
  unfold multiCoreDagDesc
  exact (Option.some_get hCore).symm

/-- For any `vc : VerifiedChain` and `hDag : MultiDagAneProgram vc.prog`, if `runChainConcurrent`
    succeeds with `outSurfs`, then every `outSurfs[goi]` has canonical 64B-row-stride padding
    for `(multiDagAneOuts vc.prog hDag)[goi].dims`. -/
private theorem runChainConcurrent_canonicalPadding_verified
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
    runChainStagesConcurrent_canonicalPadding vc.part.stages graphInputs stageTraces 0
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

-- ============================================================================
-- 3. Supported CoreIR Invariant (`Const`/`Relu`/`Clip`/`Add`/`Sub`/`Conv`) & Validator Bridge
-- ============================================================================

private def IsSupportedPeBin (bop : ElemBinaryOp) : Prop :=
  bop = .sub ∨ bop = .add

private def IsSupportedNeAct (neAct : Lut.NeActSpec) : Prop :=
  (neAct = .relu) ∨
  (∃ lspec desc, neAct = .lut lspec ∧ extractNeActOp? (.lut lspec) = some desc ∧
    (desc = .relu6 ∨ ∃ lo hi, desc = .clip lo hi))

private def IsSupportedConvAct (act : Conv.ConvActivation) : Prop :=
  act = .none ∨ act = .relu ∨
  (∃ lspec desc, act = .lut lspec ∧ extractNeActOp? (.lut lspec) = some desc ∧
    (desc = .relu6 ∨ ∃ lo hi, desc = .clip lo hi))

private theorem resolveOnnxClip_props {loWord hiWord : UInt16}
    {actSpec : Lut.NeActSpec} {lo hi : UInt16}
    (h : resolveOnnxClip loWord hiWord = .ok (actSpec, lo, hi)) :
    IsSupportedNeAct actSpec ∧
    isFiniteNormF16 lo = true ∧
    isFiniteNormF16 hi = true ∧
    ∃ desc, extractNeActOp? actSpec = some desc ∧
      ∀ u, isF16NaN u = false → onnxFp16Clip lo hi u = desc.eval u := by
  unfold resolveOnnxClip at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨hNormOk, h2⟩ := except_ite_throw_ok h1
  obtain ⟨_, h3⟩ := except_ite_throw_ok h2
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hNormOk
  obtain ⟨hLoN, hHiN⟩ := hNormOk
  by_cases hR6 : (neNorm loWord == 0x0000 && neNorm hiWord == 0x4600) = true
  · simp only [hR6, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3
    rcases h3 with ⟨rfl, rfl, rfl⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hR6
    refine ⟨Or.inr ⟨.relu6, .relu6, rfl, rfl, Or.inl rfl⟩, hLoN, hHiN, .relu6, rfl, fun u hU => ?_⟩
    unfold onnxFp16Clip NeActOpDesc.eval
    rw [hU, hR6.1, hR6.2]; rfl
  · have hR6F : (neNorm loWord == 0x0000 && neNorm hiWord == 0x4600) = false :=
      Bool.eq_false_iff.mpr hR6
    simp only [hR6F, Bool.false_eq_true, ↓reduceIte] at h3
    cases hEx : extractNeActOp? (.lut (.clip (Float16.f16ToFloat (neNorm loWord)) (Float16.f16ToFloat (neNorm hiWord)))) with
    | none => simp [hEx] at h3
    | some desc =>
      rw [hEx] at h3
      cases desc with
      | clip lo' hi' =>
        dsimp only at h3
        by_cases hEq : (lo' == neNorm loWord && hi' == neNorm hiWord) = true
        · simp only [hEq, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3
          rcases h3 with ⟨rfl, rfl, rfl⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hEq
          rw [hEq.1, hEq.2] at hEx
          refine ⟨Or.inr ⟨.clip (Float16.f16ToFloat (neNorm loWord)) (Float16.f16ToFloat (neNorm hiWord)),
            .clip (neNorm loWord) (neNorm hiWord),
            rfl, hEx, Or.inr ⟨neNorm loWord, neNorm hiWord, rfl⟩⟩,
            hLoN, hHiN, .clip (neNorm loWord) (neNorm hiWord), hEx, fun u hU => ?_⟩
          unfold onnxFp16Clip NeActOpDesc.eval
          rw [hU]; rfl
        · have hEqF : (lo' == neNorm loWord && hi' == neNorm hiWord) = false :=
            Bool.eq_false_iff.mpr hEq
          simp only [hEqF, Bool.false_eq_true, ↓reduceIte] at h3
          cases h3
      | copy | relu | relu6 | abs | sign | threshold _ | thresholdedRelu _
      | clampMax _ | clampMin _ | generalLut _ _ _ =>
        cases h3

private def IsPurePeCoreOp (op : CoreOp) : Prop :=
  (∃ bop, IsSupportedPeBin bop ∧ op = CoreOp.elemBinary bop) ∨
  op = CoreOp.reduce .mean #[2, 3] true 0 ∨
  (∃ c, op = CoreOp.reshape #[1, c])

private def SupportedCoreNode (isConstVid : ValueId → Prop) (nd : IRNode CoreOp) : Prop :=
  (∃ neAct, IsSupportedNeAct neAct ∧ nd.op = CoreOp.lut neAct) ∨
  (∃ bop, IsSupportedPeBin bop ∧ nd.op = CoreOp.elemBinary bop ∧
    ∀ x z, nd.inputs = #[x, z] → ¬ isConstVid x ∧ ¬ isConstVid z) ∨
  (∃ bytes, nd.op = CoreOp.const (.fp16 bytes) ∧
    ∀ outId outTy, nd.outputs = #[(outId, outTy)] → isConstVid outId) ∨
  (∃ kh kw sh sw pads groups hasBias act,
    IsSupportedConvAct act ∧
    nd.op = CoreOp.conv kh kw sh sw pads groups hasBias act) ∨
  nd.op = CoreOp.reduce .mean #[2, 3] true 0 ∨
  (∃ c, nd.op = CoreOp.reshape #[1, c]) ∨
  (∃ c0 c1 h w, c0 < c1 ∧ nd.op = CoreOp.slice #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1]) ∨
  nd.op = CoreOp.concat 1

private def SupportedCoreNodes (isConstVid : ValueId → Prop) (nodes : List (IRNode CoreOp)) : Prop :=
  ∀ nd ∈ nodes, SupportedCoreNode isConstVid nd

private def ReshapePreserves (P : ValueId → Prop) (gNodes : List (IRNode CoreOp)) : Prop :=
  ∀ nd ∈ gNodes, ∀ c, nd.op = .reshape #[1, c] →
    ∀ x out outTy, nd.inputs = #[x] → nd.outputs = #[(out, outTy)] →
    P x → P out

private def AliasForwardOf (gNodes : List (IRNode CoreOp)) (aEnv : CoreAliasEnv) : Prop :=
  ∀ v (P : ValueId → Prop), ReshapePreserves P gNodes → P (resolveAlias aEnv v) → P v

private def ReshapeInputsExact4D (g : SSAGraph CoreOp) : Prop :=
  (∀ nd ∈ g.nodes.toList, ∀ c, nd.op = .reshape #[1, c] →
    (∀ outId outTy, nd.outputs = #[(outId, outTy)] → outTy.shape.toList = [1, c]) ∧
    (∀ inId, nd.inputs = #[inId] →
      (∀ inp ∈ g.inputs.toList, inp.1 = inId → inp.2.2.shape.toList = [1, c, 1, 1]) ∧
      (∀ pnd ∈ g.nodes.toList, ∀ outTy, (inId, outTy) ∈ pnd.outputs.toList → outTy.shape.toList = [1, c, 1, 1]))) ∧
  (∀ nd ∈ g.nodes.toList, ∀ c0 c1 h w, nd.op = .slice #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1] →
    ∀ inId, nd.inputs = #[inId] →
      (∀ inp ∈ g.inputs.toList, inp.1 = inId → ∃ cIn, inp.2.2.shape.toList = [1, cIn, h, w] ∧ (c0 ≠ 0 ∨ c1 ≠ cIn)) ∧
      (∀ pnd ∈ g.nodes.toList, ∀ outTy, (inId, outTy) ∈ pnd.outputs.toList → ∃ cIn, outTy.shape.toList = [1, cIn, h, w] ∧ (c0 ≠ 0 ∨ c1 ≠ cIn)))

private def EnvMatchesGraph (g : SSAGraph CoreOp) (env : CoreShapeEnv) : Prop :=
  ∀ v logSh d, lookupLogicalShape env v = some (logSh, d) →
    logicalToDims? logSh = some d ∧
    ((∃ inp ∈ g.inputs.toList, inp.1 = v ∧ inp.2.2.shape.toList = logSh) ∨
     (∃ nd ∈ g.nodes.toList, ∃ outTy, (v, outTy) ∈ nd.outputs.toList ∧ outTy.shape.toList = logSh))

private def AliasEnvInv (env : CoreShapeEnv) (aEnv : CoreAliasEnv) : Prop :=
  (∀ v, resolveAlias aEnv v ≠ v → (lookupLogicalShape env v).isSome = true) ∧
  (∀ v, (lookupLogicalShape env v).isSome = true →
    (lookupLogicalShape env (resolveAlias aEnv v)).isSome = true) ∧
  (∀ v, resolveAlias aEnv (resolveAlias aEnv v) = resolveAlias aEnv v)

private def SupportedDagNode (gNodes : List (IRNode CoreOp)) (dNd : DagAneNode) : Prop :=
  (∃ inId outId d act, dNd = DagAneNode.unary inId outId d (.neAct act)) ∨
  (∃ inId outId inD outD kh kw sy sx pt pl isDw w b? act hx vy ep,
    dNd = DagAneNode.neConv inId outId inD outD kh kw sy sx pt pl isDw w b? act hx vy ep) ∨
  (∃ rX rZ origX origZ outId xD zD outD bop peOp,
    IsSupportedPeBin bop ∧ coreBinaryToPeBinOp? bop = some peOp ∧
    dNd = DagAneNode.binary rX rZ outId xD zD outD peOp false ∧
    (∀ P, ReshapePreserves P gNodes → (P rX → P origX) ∧ (P rZ → P origZ)) ∧
    ∃ nd ∈ gNodes, nd.op = .elemBinary bop ∧ nd.inputs = #[origX, origZ] ∧
      ∃ outTy, nd.outputs = #[(outId, outTy)]) ∨
  (∃ rIn origIn outId inD outD rKind,
    dNd = DagAneNode.peReduce rIn outId inD outD false true rKind ∧
    (∀ P, ReshapePreserves P gNodes → (P rIn → P origIn)) ∧
    ∃ nd ∈ gNodes, nd.op = .reduce .mean #[2, 3] true 0 ∧ nd.inputs = #[origIn] ∧
      ∃ outTy, nd.outputs = #[(outId, outTy)]) ∨
  (∃ inId outId inD outD cStart,
    dNd = DagAneNode.cSlice inId outId inD outD cStart ∧ (cStart ≠ 0 ∨ outD ≠ inD)) ∨
  (∃ inIds outId inDs outD,
    dNd = DagAneNode.cConcat inIds outId inDs outD)

private def MapConstInv (isConstVid : ValueId → Prop) (mp : OnnxLowerMap) : Prop :=
  ∀ nm vid sh isC, lookupLowerMap mp nm = some (vid, sh, isC) → (isC = true ↔ isConstVid vid)

private def isConstVidOfNodes (nodes : List (IRNode CoreOp)) (v : ValueId) : Prop :=
  ∃ cnd ∈ nodes, (∃ bytes, cnd.op = CoreOp.const (.fp16 bytes)) ∧
    ∃ outTy, cnd.outputs = #[(v, outTy)]

private def LowerSupInv (acc : List (IRNode CoreOp)) (nextVid : Nat) (mp : OnnxLowerMap) : Prop :=
  SupportedCoreNodes (isConstVidOfNodes acc) acc ∧
  (∀ nm vid sh isC, lookupLowerMap mp nm = some (vid, sh, isC) →
    vid < nextVid ∧ (isC = false → ¬ isConstVidOfNodes acc vid)) ∧
  (∀ nd ∈ acc, ∀ bop x z, nd.op = CoreOp.elemBinary bop → nd.inputs = #[x, z] →
    x < nextVid ∧ z < nextVid) ∧
  (∀ nd ∈ acc, ∀ v outTy, nd.outputs = #[(v, outTy)] → v < nextVid)

private theorem isConstVidOfNodes_cons_nonConst {acc : List (IRNode CoreOp)} {nd : IRNode CoreOp}
    (hNonC : ∀ bytes, nd.op ≠ CoreOp.const (.fp16 bytes)) (v : ValueId) :
    isConstVidOfNodes (nd :: acc) v ↔ isConstVidOfNodes acc v := by
  constructor
  · rintro ⟨cnd, hMem, ⟨b, hOp⟩, hOut⟩
    rcases List.mem_cons.mp hMem with rfl | hOld
    · exact absurd hOp (hNonC b)
    · exact ⟨cnd, hOld, ⟨b, hOp⟩, hOut⟩
  · rintro ⟨cnd, hMem, hOp, hOut⟩
    exact ⟨cnd, List.mem_cons_of_mem _ hMem, hOp, hOut⟩

private theorem supportedCoreNode_iff_const {P Q : ValueId → Prop} {nd : IRNode CoreOp}
    (hIff : ∀ v, P v ↔ Q v) (h : SupportedCoreNode P nd) : SupportedCoreNode Q nd := by
  rcases h with hLut | ⟨bop, hBop, hOp, hIns⟩ | ⟨b, hOp, hOut⟩ | hConv | hRed | hResh | hSl | hCc
  · exact Or.inl hLut
  · exact Or.inr (Or.inl ⟨bop, hBop, hOp, fun x z hI =>
      ⟨fun hQ => (hIns x z hI).1 ((hIff x).mpr hQ), fun hQ => (hIns x z hI).2 ((hIff z).mpr hQ)⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨b, hOp, fun o t hO => (hIff o).mp (hOut o t hO)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hConv)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hRed))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hResh)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hSl))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hCc))))))

private theorem buildGapSplitChunks_props
    (baseName : String) (inVid : ValueId) (c h w c0 nextVid : Nat)
    (_hC0Le : c0 ≤ c) (hCBig : maxMultiPassPeReduceChannels < c) :
    let res := buildGapSplitChunks baseName inVid c h w c0 nextVid
    nextVid ≤ res.1 ∧
    (∀ nd ∈ res.2.1,
      (∀ bytes, nd.op ≠ CoreOp.const (.fp16 bytes)) ∧
      (∀ bop, nd.op ≠ CoreOp.elemBinary bop) ∧
      (∀ c', nd.op ≠ CoreOp.reshape #[1, c']) ∧
      ((∃ sc0 sc1, sc0 < sc1 ∧ (sc0 ≠ 0 ∨ sc1 ≠ c) ∧
          nd.op = CoreOp.slice #[0, sc0, 0, 0] #[1, sc1, h, w] #[1, 1, 1, 1] ∧
          nd.inputs = #[inVid]) ∨
        nd.op = CoreOp.reduce .mean #[2, 3] true 0) ∧
      (∀ v outTy, (v, outTy) ∈ nd.outputs.toList → nextVid ≤ v ∧ v < res.1)) := by
  unfold buildGapSplitChunks
  by_cases hLt : c0 < c
  · simp only [hLt, ↓reduceIte]
    let dc := min maxMultiPassPeReduceChannels (c - c0)
    let c1 := c0 + dc
    have hDcPos : 0 < dc := by
      simp only [dc, maxMultiPassPeReduceChannels]; omega
    have hDcLeMax : dc ≤ maxMultiPassPeReduceChannels := Nat.min_le_left _ _
    have hC1Le : c1 ≤ c := by
      simp only [c1, dc]; omega
    have hSub : c - c1 < c - c0 := by omega
    have ih := buildGapSplitChunks_props baseName inVid c h w c1 (nextVid + 2) hC1Le hCBig
    obtain ⟨hLeRest, hRestProps⟩ := ih
    refine ⟨Nat.le_trans (Nat.le_add_right _ 2) hLeRest, fun nd hMem => ?_⟩
    rcases List.mem_cons.mp hMem with rfl | hMem1
    · refine ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
        Or.inl ⟨c0, c1, by omega, by omega, rfl, rfl⟩, fun v outTy hOut => ?_⟩
      simp only [List.mem_singleton, Prod.mk.injEq] at hOut
      rcases hOut with ⟨rfl, _⟩
      exact ⟨Nat.le_refl _, Nat.lt_of_lt_of_le (by omega) hLeRest⟩
    · rcases List.mem_cons.mp hMem1 with rfl | hRestMem
      · refine ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
          Or.inr rfl, fun v outTy hOut => ?_⟩
        simp only [List.mem_singleton, Prod.mk.injEq] at hOut
        rcases hOut with ⟨rfl, _⟩
        exact ⟨Nat.le_succ _, Nat.lt_of_lt_of_le (by omega) hLeRest⟩
      · obtain ⟨hNC, hNB, hNR, hOp, hOut⟩ := hRestProps nd hRestMem
        exact ⟨hNC, hNB, hNR, hOp, fun v outTy hO => by
          obtain ⟨hLo, hHi⟩ := hOut v outTy hO
          exact ⟨by omega, hHi⟩⟩
  · simp only [hLt, ↓reduceIte]
    exact ⟨Nat.le_refl _, fun _ hm => by cases hm⟩
termination_by c - c0
decreasing_by
  exact hSub

private theorem lowerSupInv_step_nonConst
    {acc : List (IRNode CoreOp)} {nextVid : Nat} {mp : OnnxLowerMap}
    {outName : String} {outShape : List Nat} {coreNd : IRNode CoreOp}
    (hInv : LowerSupInv acc nextVid mp)
    (hNonC : ∀ bytes, coreNd.op ≠ CoreOp.const (.fp16 bytes))
    (hOut : coreNd.outputs = #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })])
    (hSupNd : SupportedCoreNode (isConstVidOfNodes acc) coreNd)
    (hBinIn : ∀ bop x z, coreNd.op = CoreOp.elemBinary bop → coreNd.inputs = #[x, z] →
      x < nextVid ∧ z < nextVid) :
    LowerSupInv (coreNd :: acc) (nextVid + 1) ((outName, nextVid, outShape, false) :: mp) := by
  have hIff := @isConstVidOfNodes_cons_nonConst acc coreNd hNonC
  refine ⟨fun x hx => ?_, fun nm vid sh isC hLu => ?_, fun n hn bop x z hOp hIns => ?_, fun n hn v oTy hO => ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hOld
    · exact supportedCoreNode_iff_const (fun v => (hIff v).symm) hSupNd
    · exact supportedCoreNode_iff_const (fun v => (hIff v).symm) (hInv.1 x hOld)
  · unfold lookupLowerMap at hLu
    by_cases hEq : (outName == nm) = true
    · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
      rcases hLu with ⟨rfl, rfl, rfl⟩
      refine ⟨Nat.lt_succ_self _, fun _ hC => ?_⟩
      obtain ⟨cnd, hMem, _, outTy, hO⟩ := (hIff nextVid).mp hC
      exact absurd (hInv.2.2.2 cnd hMem nextVid outTy hO) (Nat.lt_irrefl _)
    · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
      rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
      obtain ⟨hLt, hNC⟩ := hInv.2.1 nm vid sh isC hLu
      exact ⟨Nat.lt_succ_of_lt hLt, fun hFalse hC => hNC hFalse ((hIff vid).mp hC)⟩
  · rcases List.mem_cons.mp hn with rfl | hOld
    · obtain ⟨hx, hz⟩ := hBinIn bop x z hOp hIns
      exact ⟨Nat.lt_succ_of_lt hx, Nat.lt_succ_of_lt hz⟩
    · obtain ⟨hx, hz⟩ := hInv.2.2.1 n hOld bop x z hOp hIns
      exact ⟨Nat.lt_succ_of_lt hx, Nat.lt_succ_of_lt hz⟩
  · rcases List.mem_cons.mp hn with rfl | hOld
    · rw [hOut] at hO
      have hL := congrArg Array.toList hO
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hL
      rw [← hL.1]; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hInv.2.2.2 n hOld v oTy hO)

private theorem lowerOnnxPeBinary_supported {acc : List (IRNode CoreOp)}
    {opName : String} {bop : ElemBinaryOp} {nextVid nextVid' : Nat}
    {mp mp' : OnnxLowerMap} {nd : OnnxNode} {coreNd : IRNode CoreOp}
    (hBop : IsSupportedPeBin bop)
    (hInv : LowerSupInv acc nextVid mp)
    (h : lowerOnnxPeBinary opName bop nextVid mp nd = .ok (nextVid', mp', coreNd)) :
    LowerSupInv (coreNd :: acc) nextVid' mp' := by
  unfold lowerOnnxPeBinary at h
  obtain ⟨_, h2⟩ := except_ite_throw_ok h
  obtain ⟨_, h3⟩ := except_ite_throw_ok h2
  obtain ⟨_, h4⟩ := except_ite_throw_ok h3
  obtain ⟨_, h5⟩ := except_ite_throw_ok h4
  cases hLuL : lookupLowerMap mp nd.inputs[0]! with
  | none => simp [hLuL] at h5
  | some pL =>
    rcases pL with ⟨lhsVid, lhsShape, lhsIsC⟩
    simp only [hLuL] at h5
    cases hLuR : lookupLowerMap mp nd.inputs[1]! with
    | none => simp [hLuR] at h5
    | some pR =>
      rcases pR with ⟨rhsVid, rhsShape, rhsIsC⟩
      simp only [hLuR] at h5
      obtain ⟨hNotConst, h6⟩ := except_ite_throw_ok h5
      simp only [Bool.or_eq_false_iff] at hNotConst
      cases hB : onnxBroadcastShape? lhsShape rhsShape with
      | none => simp [hB] at h6
      | some outSh =>
        simp only [hB] at h6
        cases hOD : logicalToDims? outSh with
        | none => simp [hOD] at h6
        | some outD =>
          simp only [hOD] at h6
          cases hLD : alignToLogical? lhsShape outSh with
          | none => simp [hLD] at h6
          | some lhsD =>
            simp only [hLD] at h6
            cases hRD : alignToLogical? rhsShape outSh with
            | none => simp [hRD] at h6
            | some rhsD =>
              simp only [hRD] at h6
              obtain ⟨_, h7⟩ := except_ite_throw_ok h6
              cases h7
              obtain ⟨hLtL, hNCL⟩ := hInv.2.1 _ _ _ _ hLuL
              obtain ⟨hLtR, hNCR⟩ := hInv.2.1 _ _ _ _ hLuR
              apply lowerSupInv_step_nonConst hInv (fun _ hC => by cases hC) rfl
              · refine Or.inr (Or.inl ⟨bop, hBop, rfl, fun x z hIns => ?_⟩)
                have hInList := congrArg Array.toList hIns
                simp only [List.cons.injEq, and_true] at hInList
                rcases hInList with ⟨rfl, rfl⟩
                exact ⟨hNCL hNotConst.1, hNCR hNotConst.2⟩
              · intro _ x z _ hIns
                have hInList := congrArg Array.toList hIns
                simp only [List.cons.injEq, and_true] at hInList
                rcases hInList with ⟨rfl, rfl⟩
                exact ⟨hLtL, hLtR⟩

private theorem lowerOnnxNode_supported {acc : List (IRNode CoreOp)}
    {inits : List OnnxInitSpec} {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nd : OnnxNode} {coreNds : List (IRNode CoreOp)}
    (hInv : LowerSupInv acc nextVid mp)
    (h : lowerOnnxNode inits nextVid mp nd = .ok (nextVid', mp', coreNds)) :
    LowerSupInv (coreNds.reverse ++ acc) nextVid' mp' := by
  unfold lowerOnnxNode at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  cases hOp : nd.opType with
  | _ =>
    rw [hOp] at h1
    split at h1
    · obtain ⟨_, h2⟩ := except_ite_throw_ok h1
      obtain ⟨_, h3⟩ := except_ite_throw_ok h2
      obtain ⟨_, h4⟩ := except_ite_throw_ok h3
      obtain ⟨_, h5⟩ := except_ite_throw_ok h4
      cases hLu : lookupLowerMap mp nd.inputs[0]! with
      | none => simp [hLu] at h5
      | some p =>
        rcases p with ⟨inVid, inShape, inIsC⟩
        simp only [hLu] at h5
        obtain ⟨_, h6⟩ := except_ite_throw_ok h5
        cases h6
        exact lowerSupInv_step_nonConst hInv (fun _ hC => by cases hC) rfl
          (Or.inl ⟨.relu, Or.inl rfl, rfl⟩) (fun _ _ _ hO => by cases hO)
    · obtain ⟨_, h2⟩ := except_ite_throw_ok h1
      obtain ⟨_, h3⟩ := except_ite_throw_ok h2
      obtain ⟨_, h4⟩ := except_ite_throw_ok h3
      obtain ⟨_, h5⟩ := except_ite_throw_ok h4
      cases hLu : lookupLowerMap mp nd.inputs[0]! with
      | none => simp [hLu] at h5
      | some p =>
        rcases p with ⟨inVid, inShape, inIsC⟩
        simp only [hLu] at h5
        obtain ⟨_, h6⟩ := except_ite_throw_ok h5
        cases hMin : lookupOnnxInitSpec inits nd.inputs[1]! with
        | none => simp [hMin] at h6
        | some minSpec =>
          simp only [hMin] at h6
          cases hMax : lookupOnnxInitSpec inits nd.inputs[2]! with
          | none => simp [hMax] at h6
          | some maxSpec =>
            simp only [hMax] at h6
            obtain ⟨_, h7⟩ := except_ite_throw_ok h6
            obtain ⟨⟨actSpec, lo, hi⟩, hClip, h8⟩ := except_bind_ok h7
            cases h8
            obtain ⟨hSupAct, _⟩ := resolveOnnxClip_props hClip
            exact lowerSupInv_step_nonConst hInv (fun _ hC => by cases hC) rfl
              (Or.inl ⟨actSpec, hSupAct, rfl⟩) (fun _ _ _ hO => by cases hO)
    · obtain ⟨⟨nv1, mp1, coreNd⟩, hBin, hPure⟩ := except_bind_ok h1
      cases hPure
      exact lowerOnnxPeBinary_supported (Or.inl rfl) hInv hBin
    · obtain ⟨⟨nv1, mp1, coreNd⟩, hBin, hPure⟩ := except_bind_ok h1
      cases hPure
      exact lowerOnnxPeBinary_supported (Or.inr rfl) hInv hBin
    · obtain ⟨_, h2⟩ := except_ite_throw_ok h1
      obtain ⟨_, h3⟩ := except_ite_throw_ok h2
      obtain ⟨_, h4⟩ := except_ite_throw_ok h3
      cases hLuX : lookupLowerMap mp nd.inputs[0]! with
      | none => simp [hLuX] at h4
      | some pX =>
        rcases pX with ⟨xVid, xShape, xIsC⟩
        simp only [hLuX] at h4
        obtain ⟨_, h5⟩ := except_ite_throw_ok h4
        cases hLuW : lookupLowerMap mp nd.inputs[1]! with
        | none => simp [hLuW] at h5
        | some pW =>
          rcases pW with ⟨wVid, wShape, wIsC⟩
          simp only [hLuW] at h5
          obtain ⟨_, h6⟩ := except_ite_throw_ok h5
          have hFinish : ∀ (bInfo? : Option (ValueId × List Nat)),
              (do
                let attrs ← parseOnnxConvAttrs nd.attributes.toList
                let rc ← resolveOnnxConv attrs xShape wShape (bInfo?.map Prod.snd)
                let outVid := nextVid
                let outTy : TensorType := { shape := rc.outShape.toArray, dtype := .fp16 }
                let coreNode : IRNode CoreOp := {
                  name := if nd.name.isEmpty then nd.outputs[0]! else nd.name
                  op := .conv rc.kh rc.kw rc.sy rc.sx rc.pads rc.groups bInfo?.isSome .none
                  inputs := match bInfo? with
                    | none => #[xVid, wVid]
                    | some (bVid, _) => #[xVid, wVid, bVid]
                  outputs := #[(outVid, outTy)]
                }
                pure (nextVid + 1, (nd.outputs[0]!, outVid, rc.outShape, false) :: mp, [coreNode]) :
                Except String (Nat × OnnxLowerMap × List (IRNode CoreOp))) =
                .ok (nextVid', mp', coreNds) →
              LowerSupInv (coreNds.reverse ++ acc) nextVid' mp' := by
            intro bInfo? hTail
            obtain ⟨attrs, _, h8⟩ := except_bind_ok hTail
            obtain ⟨rc, _, h9⟩ := except_bind_ok h8
            cases h9
            exact lowerSupInv_step_nonConst hInv (fun _ hC => by cases hC) rfl
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨rc.kh, rc.kw, rc.sy, rc.sx, rc.pads, rc.groups, bInfo?.isSome, .none, Or.inl rfl, rfl⟩))))
              (fun _ _ _ hO => by cases hO)
          cases hBN : (if (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true then some nd.inputs[2]! else none) with
          | none =>
            rw [hBN] at h6; dsimp only at h6
            exact hFinish none (by simpa [bind, Except.bind, pure, Except.pure] using h6)
          | some bn =>
            rw [hBN] at h6; dsimp only at h6
            cases hLuB : lookupLowerMap mp bn with
            | none => simp [hLuB, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h6
            | some pB =>
              rcases pB with ⟨bVid, bShape, bIsC⟩
              rw [hLuB] at h6; dsimp only at h6
              cases hBC : (!bIsC) with
              | true => simp [hBC, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h6
              | false =>
                rw [hBC] at h6
                exact hFinish (some (bVid, bShape))
                  (by simpa [Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] using h6)
    · obtain ⟨_, h2⟩ := except_ite_throw_ok h1
      obtain ⟨_, h3⟩ := except_ite_throw_ok h2
      obtain ⟨_, h4⟩ := except_ite_throw_ok h3
      obtain ⟨_, h5⟩ := except_ite_throw_ok h4
      cases hLu : lookupLowerMap mp nd.inputs[0]! with
      | none => simp [hLu] at h5
      | some p =>
        rcases p with ⟨inVid, inShape, inIsC⟩
        simp only [hLu] at h5
        obtain ⟨_, h6⟩ := except_ite_throw_ok h5
        cases inShape with
        | nil => simp at h6
        | cons b rs1 =>
          cases b with
          | zero => simp at h6
          | succ b' =>
            cases b' with
            | succ _ => simp at h6
            | zero =>
              cases rs1 with
              | nil => simp at h6
              | cons c rs2 =>
                cases rs2 with
                | nil => simp at h6
                | cons h' rs3 =>
                  cases rs3 with
                  | nil => simp at h6
                  | cons w' rs4 =>
                    cases rs4 with
                    | cons _ _ => simp at h6
                    | nil =>
                      obtain ⟨_, h7⟩ := except_ite_throw_ok h6
                      by_cases hSplit : (c > maxMultiPassPeReduceChannels && (h' > 1 || w' > 512)) = true
                      · simp only [hSplit, ↓reduceIte] at h7
                        cases h7
                        have hCBig : maxMultiPassPeReduceChannels < c := by
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hSplit
                          exact hSplit.1
                        let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
                        let res := buildGapSplitChunks baseName inVid c h' w' 0 nextVid
                        obtain ⟨hNvLe, hChunkProps⟩ := buildGapSplitChunks_props baseName inVid c h' w' 0 nextVid (Nat.zero_le c) hCBig
                        have hResEq : res.1 = (buildGapSplitChunks baseName inVid c h' w' 0 nextVid).1 := rfl
                        have hNvLe' : nextVid ≤ res.1 := hNvLe
                        let concatNode : IRNode CoreOp := {
                          name := baseName
                          op := .concat 1
                          inputs := res.2.2.toArray
                          outputs := #[(res.1, { shape := #[1, c, 1, 1], dtype := .fp16 })]
                        }
                        have hNewNonC : ∀ n ∈ (res.2.1 ++ [concatNode]).reverse, ∀ bytes, n.op ≠ CoreOp.const (.fp16 bytes) := by
                          intro n hn bytes
                          have hn' : n ∈ res.2.1 ++ [concatNode] := List.mem_reverse.mp hn
                          rcases List.mem_append.mp hn' with hInC | hInCc
                          · exact (hChunkProps n hInC).1 bytes
                          · simp only [List.mem_singleton] at hInCc; subst hInCc; intro hC; cases hC
                        have hIffConst : ∀ v, isConstVidOfNodes ((res.2.1 ++ [concatNode]).reverse ++ acc) v ↔ isConstVidOfNodes acc v := by
                          intro v
                          constructor
                          · rintro ⟨cnd, hMem, ⟨b, hOpC⟩, hOutC⟩
                            rcases List.mem_append.mp hMem with hInNew | hOld
                            · exact absurd hOpC (hNewNonC cnd hInNew b)
                            · exact ⟨cnd, hOld, ⟨b, hOpC⟩, hOutC⟩
                          · rintro ⟨cnd, hMem, hOpC, hOutC⟩
                            exact ⟨cnd, List.mem_append_right _ hMem, hOpC, hOutC⟩
                        refine ⟨fun n hn => ?_, fun nm vid sh isC hLu' => ?_, fun n hn bop x z hOpB hIns => ?_, fun n hn v oTy hO => ?_⟩
                        · rcases List.mem_append.mp hn with hInNew | hOld
                          · have hn' : n ∈ res.2.1 ++ [concatNode] := List.mem_reverse.mp hInNew
                            rcases List.mem_append.mp hn' with hInC | hInCc
                            · rcases (hChunkProps n hInC).2.2.2.1 with ⟨sc0, sc1, hLt, _, hSl, _⟩ | hRd
                              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sc0, sc1, h', w', hLt, hSl⟩))))))
                              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hRd))))
                            · simp only [List.mem_singleton] at hInCc; subst hInCc
                              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
                          · exact supportedCoreNode_iff_const (fun v => (hIffConst v).symm) (hInv.1 n hOld)
                        · unfold lookupLowerMap at hLu'
                          by_cases hEq : (nd.outputs[0]! == nm) = true
                          · rw [hEq] at hLu'; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu'
                            rcases hLu' with ⟨rfl, rfl, rfl⟩
                            refine ⟨Nat.lt_succ_self _, fun _ hC => ?_⟩
                            obtain ⟨cnd, hMem, _, outTy, hO⟩ := (hIffConst res.1).mp hC
                            have hLtOld := hInv.2.2.2 cnd hMem res.1 outTy hO
                            exact absurd hLtOld (Nat.not_lt.mpr hNvLe')
                          · have hF : (nd.outputs[0]! == nm) = false := Bool.eq_false_iff.mpr hEq
                            rw [hF] at hLu'; simp only [Bool.false_eq_true, ↓reduceIte] at hLu'
                            obtain ⟨hLt, hNC⟩ := hInv.2.1 nm vid sh isC hLu'
                            exact ⟨Nat.lt_of_lt_of_le hLt (Nat.le_succ_of_le hNvLe'), fun hFalse hC => hNC hFalse ((hIffConst vid).mp hC)⟩
                        · rcases List.mem_append.mp hn with hInNew | hOld
                          · have hn' : n ∈ res.2.1 ++ [concatNode] := List.mem_reverse.mp hInNew
                            rcases List.mem_append.mp hn' with hInC | hInCc
                            · exact absurd hOpB ((hChunkProps n hInC).2.1 bop)
                            · simp only [List.mem_singleton] at hInCc; subst hInCc; cases hOpB
                          · obtain ⟨hx, hz⟩ := hInv.2.2.1 n hOld bop x z hOpB hIns
                            exact ⟨Nat.lt_of_lt_of_le hx (Nat.le_succ_of_le hNvLe'), Nat.lt_of_lt_of_le hz (Nat.le_succ_of_le hNvLe')⟩
                        · rcases List.mem_append.mp hn with hInNew | hOld
                          · have hn' : n ∈ res.2.1 ++ [concatNode] := List.mem_reverse.mp hInNew
                            rcases List.mem_append.mp hn' with hInC | hInCc
                            · have hOMem : (v, oTy) ∈ n.outputs.toList := by simp [hO]
                              exact Nat.lt_succ_of_lt ((hChunkProps n hInC).2.2.2.2 v oTy hOMem).2
                            · simp only [List.mem_singleton] at hInCc; subst hInCc
                              have hL := congrArg Array.toList hO
                              simp only [concatNode, List.cons.injEq, Prod.mk.injEq, and_true] at hL
                              rw [← hL.1]; exact Nat.lt_succ_self _
                          · exact Nat.lt_of_lt_of_le (hInv.2.2.2 n hOld v oTy hO) (Nat.le_succ_of_le hNvLe')
                      · have hSplitF : (c > maxMultiPassPeReduceChannels && (h' > 1 || w' > 512)) = false :=
                          Bool.eq_false_iff.mpr hSplit
                        simp only [hSplitF, Bool.false_eq_true, ↓reduceIte] at h7
                        cases h7
                        exact lowerSupInv_step_nonConst hInv (fun _ hC => by cases hC) rfl
                          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
                          (fun _ _ _ hO => by cases hO)
    · obtain ⟨_, h2⟩ := except_ite_throw_ok h1
      obtain ⟨axis, _, h3⟩ := except_bind_ok h2
      obtain ⟨_, h4⟩ := except_ite_throw_ok h3
      obtain ⟨_, h5⟩ := except_ite_throw_ok h4
      cases hLu : lookupLowerMap mp nd.inputs[0]! with
      | none => simp [hLu] at h5
      | some p =>
        rcases p with ⟨inVid, inShape, inIsC⟩
        simp only [hLu] at h5
        obtain ⟨_, h6⟩ := except_ite_throw_ok h5
        cases inShape with
        | nil => simp at h6
        | cons b rs1 =>
          cases b with
          | zero => simp at h6
          | succ b' =>
            cases b' with
            | succ _ => simp at h6
            | zero =>
              cases rs1 with
              | nil => simp at h6
              | cons c rs2 =>
                cases rs2 with
                | nil => simp at h6
                | cons h' rs3 =>
                  cases h' with
                  | zero => simp at h6
                  | succ h'' =>
                    cases h'' with
                    | succ _ => simp at h6
                    | zero =>
                      cases rs3 with
                      | nil => simp at h6
                      | cons w' rs4 =>
                        cases w' with
                        | zero => simp at h6
                        | succ w'' =>
                          cases w'' with
                          | succ _ => simp at h6
                          | zero =>
                            cases rs4 with
                            | cons _ _ => simp at h6
                            | nil =>
                              obtain ⟨_, h7⟩ := except_ite_throw_ok h6
                              obtain ⟨_, h8⟩ := except_ite_throw_ok h7
                              cases h8
                              exact lowerSupInv_step_nonConst hInv (fun _ hC => by cases hC) rfl
                                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl⟩))))))
                                (fun _ _ _ hO => by cases hO)
    · -- `"Gemm"`
      obtain ⟨_, h2⟩ := except_ite_throw_ok h1
      obtain ⟨⟨⟩, _, h3⟩ := except_bind_ok h2
      obtain ⟨_, h4⟩ := except_ite_throw_ok h3
      obtain ⟨_, h5⟩ := except_ite_throw_ok h4
      cases hLuA : lookupLowerMap mp nd.inputs[0]! with
      | none => simp [hLuA] at h5
      | some pA =>
        rcases pA with ⟨aVid, aShape, aIsC⟩
        simp only [hLuA] at h5
        obtain ⟨_, h6⟩ := except_ite_throw_ok h5
        cases hInitB : lookupOnnxInitSpec inits nd.inputs[1]! with
        | none => simp [hInitB] at h6
        | some bSpec =>
          simp only [hInitB] at h6
          obtain ⟨cInfo?, _, hTail⟩ := except_bind_ok h6
          cases aShape with
          | nil => cases hTail
          | cons a0 as1 =>
            cases a0 with
            | zero => cases hTail
            | succ a0' =>
              cases a0' with
              | succ _ => cases hTail
              | zero =>
                cases as1 with
                | nil => cases hTail
                | cons cin as2 =>
                  cases as2 with
                  | cons _ _ => cases hTail
                  | nil =>
                    cases hBSh : bSpec.shape with
                    | nil => rw [hBSh] at hTail; cases hTail
                    | cons cout bs1 =>
                      cases bs1 with
                      | nil => rw [hBSh] at hTail; cases hTail
                      | cons cinB bs2 =>
                        cases bs2 with
                        | cons _ _ => rw [hBSh] at hTail; cases hTail
                        | nil =>
                          rw [hBSh] at hTail
                          obtain ⟨_, hT1⟩ := except_ite_throw_ok hTail
                          obtain ⟨_, hT2⟩ := except_ite_throw_ok hT1
                          obtain ⟨⟨⟩, _, hT3⟩ := except_bind_ok hT2
                          cases hT3
                          simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
                            List.cons_append]
                          let w4DNode : IRNode CoreOp := {
                            name := if nd.name.isEmpty then s!"{nd.outputs[0]!}_w4d" else s!"{nd.name}_w4d"
                            op := .const (.fp16 bSpec.fp16Bytes)
                            inputs := #[]
                            outputs := #[(nextVid, { shape := #[cout, cin, 1, 1], dtype := .fp16 })]
                          }
                          have hConstMem : ∀ (cnd0 : IRNode CoreOp) v, v < nextVid →
                              (∀ b, cnd0.op ≠ .const b) →
                              isConstVidOfNodes (cnd0 :: w4DNode :: acc) v → isConstVidOfNodes acc v := by
                            intro cnd0 v hv hNotC ⟨cnd, hMem, ⟨b, hOpC⟩, oTy, hO⟩
                            rcases List.mem_cons.mp hMem with rfl | hMem1
                            · exact absurd hOpC (hNotC (.fp16 b))
                            · rcases List.mem_cons.mp hMem1 with rfl | hOld
                              · have hVid : nextVid = v := (Prod.mk.inj (List.cons.inj (congrArg Array.toList hO)).1).1
                                exact absurd (hVid ▸ hv) (Nat.lt_irrefl _)
                              · exact ⟨cnd, hOld, ⟨b, hOpC⟩, oTy, hO⟩
                          refine ⟨fun n hn => ?_, fun nm vid sh isC hLu => ?_,
                            fun n hn bop x z hOpB hIns => ?_, fun n hn v oTy hO => ?_⟩
                          · rcases List.mem_cons.mp hn with rfl | hMem1
                            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 1, 1, 1, #[0, 0, 0, 0], 1, cInfo?.isSome, .none, Or.inl rfl, rfl⟩)))
                            · rcases List.mem_cons.mp hMem1 with rfl | hOld
                              · refine Or.inr (Or.inr (Or.inl ⟨bSpec.fp16Bytes, rfl, fun oId oTy hO => ?_⟩))
                                exact ⟨w4DNode, List.mem_cons_of_mem _ List.mem_cons_self, ⟨bSpec.fp16Bytes, rfl⟩, oTy, hO⟩
                              · rcases hInv.1 n hOld with hLut | ⟨bop, hBop, hOpB, hIns⟩ | ⟨b, hOpC, hOutC⟩ | hConv | hRed | hResh | hSl | hCc
                                · exact Or.inl hLut
                                · refine Or.inr (Or.inl ⟨bop, hBop, hOpB, fun x z hI => ?_⟩)
                                  obtain ⟨hxLt, hzLt⟩ := hInv.2.2.1 n hOld bop x z hOpB hI
                                  exact ⟨fun hC => (hIns x z hI).1 (hConstMem _ x hxLt (fun _ h => by cases h) hC),
                                         fun hC => (hIns x z hI).2 (hConstMem _ z hzLt (fun _ h => by cases h) hC)⟩
                                · refine Or.inr (Or.inr (Or.inl ⟨b, hOpC, fun oId oTy hO => ?_⟩))
                                  obtain ⟨cnd, hM, hOp', hO'⟩ := hOutC oId oTy hO
                                  exact ⟨cnd, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hM), hOp', hO'⟩
                                · exact Or.inr (Or.inr (Or.inr (Or.inl hConv)))
                                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hRed))))
                                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hResh)))))
                                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hSl))))))
                                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hCc))))))
                          · unfold lookupLowerMap at hLu
                            by_cases hEq : (nd.outputs[0]! == nm) = true
                            · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
                              rcases hLu with ⟨rfl, rfl, rfl⟩
                              refine ⟨Nat.lt_succ_self _, fun _ ⟨cnd, hMem, ⟨b, hOpC⟩, oTy, hO⟩ => ?_⟩
                              rcases List.mem_cons.mp hMem with rfl | hMem1
                              · cases hOpC
                              · rcases List.mem_cons.mp hMem1 with rfl | hOld
                                · have hVid : nextVid = nextVid + 1 := (Prod.mk.inj (List.cons.inj (congrArg Array.toList hO)).1).1
                                  exact absurd hVid.symm (Nat.succ_ne_self nextVid)
                                · exact absurd (hInv.2.2.2 cnd hOld (nextVid + 1) oTy hO) (Nat.not_lt.mpr (Nat.le_succ _))
                            · have hF : (nd.outputs[0]! == nm) = false := Bool.eq_false_iff.mpr hEq
                              rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
                              obtain ⟨hLt, hNC⟩ := hInv.2.1 nm vid sh isC hLu
                              exact ⟨Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hLt), fun hFalse hC => hNC hFalse (hConstMem _ vid hLt (fun _ h => by cases h) hC)⟩
                          · rcases List.mem_cons.mp hn with rfl | hMem1
                            · cases hOpB
                            · rcases List.mem_cons.mp hMem1 with rfl | hOld
                              · cases hOpB
                              · obtain ⟨hx, hz⟩ := hInv.2.2.1 n hOld bop x z hOpB hIns
                                exact ⟨Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hx), Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hz)⟩
                          · rcases List.mem_cons.mp hn with rfl | hMem1
                            · have hVid : nextVid + 1 = v := (Prod.mk.inj (List.cons.inj (congrArg Array.toList hO)).1).1
                              rw [← hVid]; exact Nat.lt_succ_self _
                            · rcases List.mem_cons.mp hMem1 with rfl | hOld
                              · have hVid : nextVid = v := (Prod.mk.inj (List.cons.inj (congrArg Array.toList hO)).1).1
                                rw [← hVid]; exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)
                              · exact Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (hInv.2.2.2 n hOld v oTy hO))
    · cases h1

private theorem lowerOnnxNodes_supported
    {inits : List OnnxInitSpec} {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nodes : List OnnxNode} {acc coreNodes : List (IRNode CoreOp)}
    (hInv : LowerSupInv acc nextVid mp)
    (h : lowerOnnxNodes inits nextVid mp nodes acc = .ok (nextVid', mp', coreNodes)) :
    SupportedCoreNodes (isConstVidOfNodes coreNodes) coreNodes := by
  induction nodes generalizing nextVid mp acc with
  | nil =>
    unfold lowerOnnxNodes at h
    cases h
    intro nd hMem
    have hIff : ∀ v, isConstVidOfNodes acc v ↔ isConstVidOfNodes acc.reverse v := fun v => by
      constructor
      · rintro ⟨cnd, hM, hO, hOut⟩; exact ⟨cnd, List.mem_reverse.mpr hM, hO, hOut⟩
      · rintro ⟨cnd, hM, hO, hOut⟩; exact ⟨cnd, List.mem_reverse.mp hM, hO, hOut⟩
    exact supportedCoreNode_iff_const hIff (hInv.1 nd (List.mem_reverse.mp hMem))
  | cons nd rest ih =>
    unfold lowerOnnxNodes at h
    obtain ⟨⟨nv1, mp1, coreNds⟩, hStep, hTail⟩ := except_bind_ok h
    exact ih (lowerOnnxNode_supported hInv hStep) hTail

private def MapShapeMatchesGraph (inputs : List (ValueId × String × TensorType))
    (nodes : List (IRNode CoreOp)) (nextVid : Nat) (mp : OnnxLowerMap) : Prop :=
  (∀ nm vid sh isC, lookupLowerMap mp nm = some (vid, sh, isC) →
    vid < nextVid ∧
    (∀ inp ∈ inputs, inp.1 = vid → inp.2.2.shape.toList = sh) ∧
    (∀ nd ∈ nodes, ∀ outTy, (vid, outTy) ∈ nd.outputs.toList → outTy.shape.toList = sh)) ∧
  (∀ inp ∈ inputs, inp.1 < nextVid) ∧
  (∀ nd ∈ nodes, ∀ v outTy, (v, outTy) ∈ nd.outputs.toList → v < nextVid)

private def ReshapeInputsFromMap (inputs : List (ValueId × String × TensorType))
    (nodes : List (IRNode CoreOp)) (nextVid : Nat) : Prop :=
  (∀ nd ∈ nodes, ∀ c, nd.op = .reshape #[1, c] →
    (∀ outId outTy, nd.outputs = #[(outId, outTy)] → outTy.shape.toList = [1, c]) ∧
    (∀ inId, nd.inputs = #[inId] →
      inId < nextVid ∧
      (∀ inp ∈ inputs, inp.1 = inId → inp.2.2.shape.toList = [1, c, 1, 1]) ∧
      (∀ pnd ∈ nodes, ∀ outTy, (inId, outTy) ∈ pnd.outputs.toList → outTy.shape.toList = [1, c, 1, 1]))) ∧
  (∀ nd ∈ nodes, ∀ c0 c1 h w, nd.op = .slice #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1] →
    ∀ inId, nd.inputs = #[inId] →
      inId < nextVid ∧
      (∀ inp ∈ inputs, inp.1 = inId → ∃ cIn, inp.2.2.shape.toList = [1, cIn, h, w] ∧ (c0 ≠ 0 ∨ c1 ≠ cIn)) ∧
      (∀ pnd ∈ nodes, ∀ outTy, (inId, outTy) ∈ pnd.outputs.toList → ∃ cIn, outTy.shape.toList = [1, cIn, h, w] ∧ (c0 ≠ 0 ∨ c1 ≠ cIn)))

private theorem registerOnnxInputs_shapeMatches
    (specs : List OnnxInputSpec) (nextVid : Nat) (mp : OnnxLowerMap)
    (acc : List (ValueId × String × TensorType))
    (hInv : MapShapeMatchesGraph acc [] nextVid mp) :
    let res := registerOnnxInputs specs nextVid mp acc
    MapShapeMatchesGraph res.2.2 [] res.1 res.2.1 := by
  induction specs generalizing nextVid mp acc with
  | nil =>
    simpa [registerOnnxInputs, MapShapeMatchesGraph, List.mem_reverse] using hInv
  | cons sp rest ih =>
    let newInp : ValueId × String × TensorType := (nextVid, sp.name, { shape := sp.shape.toArray, dtype := .fp16 })
    have hInv1 : MapShapeMatchesGraph (newInp :: acc) [] (nextVid + 1) ((sp.name, nextVid, sp.shape, false) :: mp) := by
      refine ⟨fun nm vid sh isC hLu => ?_, fun inp hInp => ?_, fun _ hm => by cases hm⟩
      · unfold lookupLowerMap at hLu
        by_cases hEq : (sp.name == nm) = true
        · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
          rcases hLu with ⟨rfl, rfl, rfl⟩
          refine ⟨Nat.lt_succ_self _, fun inp hInp hV => ?_, fun _ hm => by cases hm⟩
          rcases List.mem_cons.mp hInp with rfl | hOld
          · simp [newInp]
          · exact absurd (hV ▸ hInv.2.1 inp hOld) (Nat.lt_irrefl _)
        · have hF : (sp.name == nm) = false := Bool.eq_false_iff.mpr hEq
          rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
          obtain ⟨hLt, hInEq, _⟩ := hInv.1 nm vid sh isC hLu
          refine ⟨Nat.lt_succ_of_lt hLt, fun inp hInp hV => ?_, fun _ hm => by cases hm⟩
          rcases List.mem_cons.mp hInp with rfl | hOld
          · exact absurd hV (Nat.ne_of_gt hLt)
          · exact hInEq inp hOld hV
      · rcases List.mem_cons.mp hInp with rfl | hOld
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (hInv.2.1 inp hOld)
    simpa [registerOnnxInputs] using ih (nextVid + 1) ((sp.name, nextVid, sp.shape, false) :: mp) (newInp :: acc) hInv1

private theorem registerOnnxInitializers_shapeMatches
    (inits : List OnnxInitSpec) (inputs : List (ValueId × String × TensorType))
    (nextVid : Nat) (mp : OnnxLowerMap) (acc : List (IRNode CoreOp))
    (hInv : MapShapeMatchesGraph inputs acc nextVid mp)
    (hNoResh : ∀ nd ∈ acc, (∀ c, nd.op ≠ .reshape #[1, c]) ∧ (∀ c0 c1 h w, nd.op ≠ .slice #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1])) :
    let res := registerOnnxInitializers inits nextVid mp acc
    MapShapeMatchesGraph inputs res.2.2 res.1 res.2.1 ∧
    (∀ nd ∈ res.2.2, (∀ c, nd.op ≠ .reshape #[1, c]) ∧ (∀ c0 c1 h w, nd.op ≠ .slice #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1])) := by
  induction inits generalizing nextVid mp acc with
  | nil => exact ⟨hInv, hNoResh⟩
  | cons sp rest ih =>
    let coreNd : IRNode CoreOp := {
      name := sp.name
      op := .const (.fp16 sp.fp16Bytes)
      inputs := #[]
      outputs := #[(nextVid, { shape := sp.shape.toArray, dtype := .fp16 })]
    }
    have hInv1 : MapShapeMatchesGraph inputs (coreNd :: acc) (nextVid + 1) ((sp.name, nextVid, sp.shape, true) :: mp) := by
      refine ⟨fun nm vid sh isC hLu => ?_, fun inp hInp => Nat.lt_succ_of_lt (hInv.2.1 inp hInp), fun nd hNd v outTy hOut => ?_⟩
      · unfold lookupLowerMap at hLu
        by_cases hEq : (sp.name == nm) = true
        · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
          rcases hLu with ⟨rfl, rfl, rfl⟩
          refine ⟨Nat.lt_succ_self _, fun inp hInp hV => absurd (hV ▸ hInv.2.1 inp hInp) (Nat.lt_irrefl _),
            fun nd hNd outTy hOut => ?_⟩
          rcases List.mem_cons.mp hNd with rfl | hOld
          · simp only [coreNd, List.mem_singleton, Prod.mk.injEq] at hOut
            rcases hOut with ⟨_, rfl⟩; simp
          · exact absurd (hInv.2.2 nd hOld nextVid outTy hOut) (Nat.lt_irrefl _)
        · have hF : (sp.name == nm) = false := Bool.eq_false_iff.mpr hEq
          rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
          obtain ⟨hLt, hInEq, hNdEq⟩ := hInv.1 nm vid sh isC hLu
          refine ⟨Nat.lt_succ_of_lt hLt, hInEq, fun nd hNd outTy hOut => ?_⟩
          rcases List.mem_cons.mp hNd with rfl | hOld
          · simp only [coreNd, List.mem_singleton, Prod.mk.injEq] at hOut
            exact absurd hOut.1 (Nat.ne_of_lt hLt)
          · exact hNdEq nd hOld outTy hOut
      · rcases List.mem_cons.mp hNd with rfl | hOld
        · simp only [coreNd, List.mem_singleton, Prod.mk.injEq] at hOut
          rw [← hOut.1]; exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (hInv.2.2 nd hOld v outTy hOut)
    have hNoResh1 : ∀ nd ∈ coreNd :: acc, (∀ c, nd.op ≠ .reshape #[1, c]) ∧ (∀ c0 c1 h w, nd.op ≠ .slice #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1]) := by
      intro nd hNd
      rcases List.mem_cons.mp hNd with rfl | hOld
      · exact ⟨(fun _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
      · exact hNoResh nd hOld
    simpa [registerOnnxInitializers] using ih (nextVid + 1) ((sp.name, nextVid, sp.shape, true) :: mp) (coreNd :: acc) hInv1 hNoResh1

private theorem lowerOnnxNode_shapeMatches
    {inits : List OnnxInitSpec} {inputs : List (ValueId × String × TensorType)}
    {acc : List (IRNode CoreOp)} {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nd : OnnxNode} {coreNds : List (IRNode CoreOp)}
    (hInv : MapShapeMatchesGraph inputs acc nextVid mp)
    (hReshAcc : ReshapeInputsFromMap inputs acc nextVid)
    (h : lowerOnnxNode inits nextVid mp nd = .ok (nextVid', mp', coreNds)) :
    MapShapeMatchesGraph inputs (coreNds.reverse ++ acc) nextVid' mp' ∧
    ReshapeInputsFromMap inputs (coreNds.reverse ++ acc) nextVid' := by
  have hStep : ∀ (outName : String) (outShape : List Nat) (op : CoreOp) (ins : Array ValueId),
      nextVid' = nextVid + 1 →
      mp' = (outName, nextVid, outShape, false) :: mp →
      coreNds = [{ name := if nd.name.isEmpty then outName else nd.name
                   op := op, inputs := ins
                   outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })] }] →
      (∀ c, op = .reshape #[1, c] →
        outShape = [1, c] ∧
        ∀ inId, ins = #[inId] →
          inId < nextVid ∧
          (∀ inp ∈ inputs, inp.1 = inId → inp.2.2.shape.toList = [1, c, 1, 1]) ∧
          (∀ pnd ∈ acc, ∀ outTy, (inId, outTy) ∈ pnd.outputs.toList → outTy.shape.toList = [1, c, 1, 1])) →
      (∀ c0 c1 h w, op ≠ .slice #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1]) →
      MapShapeMatchesGraph inputs (coreNds.reverse ++ acc) nextVid' mp' ∧
      ReshapeInputsFromMap inputs (coreNds.reverse ++ acc) nextVid' := by
    intro outName outShape op ins hNv hMp hNd hOpResh hNotSl
    subst hNv; subst hMp; subst hNd
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
    refine ⟨⟨fun nm vid sh isC hLu => ?_, fun inp hInp => Nat.lt_succ_of_lt (hInv.2.1 inp hInp), fun n hN v outTy hOut => ?_⟩, ?_, ?_⟩
    · unfold lookupLowerMap at hLu
      by_cases hEq : (outName == nm) = true
      · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
        rcases hLu with ⟨rfl, rfl, rfl⟩
        refine ⟨Nat.lt_succ_self _, fun inp hInp hV => absurd (hV ▸ hInv.2.1 inp hInp) (Nat.lt_irrefl _),
          fun n hN outTy hOut => ?_⟩
        rcases List.mem_cons.mp hN with rfl | hOld
        · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
          rcases hOut with ⟨_, rfl⟩; simp
        · exact absurd (hInv.2.2 n hOld nextVid outTy hOut) (Nat.lt_irrefl _)
      · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
        rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
        obtain ⟨hLt, hInEq, hNdEq⟩ := hInv.1 nm vid sh isC hLu
        refine ⟨Nat.lt_succ_of_lt hLt, hInEq, fun n hN outTy hOut => ?_⟩
        rcases List.mem_cons.mp hN with rfl | hOld
        · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
          exact absurd hOut.1 (Nat.ne_of_lt hLt)
        · exact hNdEq n hOld outTy hOut
    · rcases List.mem_cons.mp hN with rfl | hOld
      · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
        rw [← hOut.1]; exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hInv.2.2 n hOld v outTy hOut)
    · intro n hN c hOpC
      rcases List.mem_cons.mp hN with rfl | hOld
      · obtain ⟨hOutSh, hInProps⟩ := hOpResh c hOpC
        refine ⟨fun outId outTy hOuts => ?_, fun inId hIns => ?_⟩
        · have hL := congrArg Array.toList hOuts
          simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hL
          rw [← hL.2]; simp [hOutSh]
        · obtain ⟨hInLt, hInInp, hInAcc⟩ := hInProps inId hIns
          refine ⟨Nat.lt_succ_of_lt hInLt, hInInp, fun pnd hPnd outTy hOut => ?_⟩
          rcases List.mem_cons.mp hPnd with rfl | hPndOld
          · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
            exact absurd hOut.1 (Nat.ne_of_lt hInLt)
          · exact hInAcc pnd hPndOld outTy hOut
      · obtain ⟨hO, hI⟩ := hReshAcc.1 n hOld c hOpC
        refine ⟨hO, fun inId hIns => ?_⟩
        obtain ⟨hInLt, hInInp, hInAcc⟩ := hI inId hIns
        refine ⟨Nat.lt_succ_of_lt hInLt, hInInp, fun pnd hPnd outTy hOut => ?_⟩
        rcases List.mem_cons.mp hPnd with rfl | hPndOld
        · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
          exact absurd hOut.1 (Nat.ne_of_lt hInLt)
        · exact hInAcc pnd hPndOld outTy hOut
    · intro n hN c0 c1 h w hOpS inId hIns
      rcases List.mem_cons.mp hN with rfl | hOld
      · exact absurd hOpS (hNotSl c0 c1 h w)
      · obtain ⟨hInLt, hInInp, hInAcc⟩ := hReshAcc.2 n hOld c0 c1 h w hOpS inId hIns
        refine ⟨Nat.lt_succ_of_lt hInLt, hInInp, fun pnd hPnd outTy hOut => ?_⟩
        rcases List.mem_cons.mp hPnd with rfl | hPndOld
        · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
          exact absurd hOut.1 (Nat.ne_of_lt hInLt)
        · exact hInAcc pnd hPndOld outTy hOut
  have hBinStep : ∀ (opName : String) (bop : ElemBinaryOp) (coreNd : IRNode CoreOp),
      coreNds = [coreNd] →
      lowerOnnxPeBinary opName bop nextVid mp nd = .ok (nextVid', mp', coreNd) →
      MapShapeMatchesGraph inputs (coreNds.reverse ++ acc) nextVid' mp' ∧
      ReshapeInputsFromMap inputs (coreNds.reverse ++ acc) nextVid' := by
    intro opName bop coreNd hEqNds hB
    unfold lowerOnnxPeBinary at hB
    obtain ⟨_, h2⟩ := except_ite_throw_ok hB
    obtain ⟨_, h3⟩ := except_ite_throw_ok h2
    obtain ⟨_, h4⟩ := except_ite_throw_ok h3
    obtain ⟨_, h5⟩ := except_ite_throw_ok h4
    cases hLuL : lookupLowerMap mp nd.inputs[0]! with
    | none => simp [hLuL] at h5
    | some pL =>
      rcases pL with ⟨lhsVid, lhsShape, lhsIsC⟩
      simp only [hLuL] at h5
      cases hLuR : lookupLowerMap mp nd.inputs[1]! with
      | none => simp [hLuR] at h5
      | some pR =>
        rcases pR with ⟨rhsVid, rhsShape, rhsIsC⟩
        simp only [hLuR] at h5
        obtain ⟨_, h6⟩ := except_ite_throw_ok h5
        cases hBc : onnxBroadcastShape? lhsShape rhsShape with
        | none => simp [hBc] at h6
        | some outSh =>
          simp only [hBc] at h6
          cases hOD : logicalToDims? outSh with
          | none => simp [hOD] at h6
          | some outD =>
            simp only [hOD] at h6
            cases hLD : alignToLogical? lhsShape outSh with
            | none => simp [hLD] at h6
            | some lhsD =>
              simp only [hLD] at h6
              cases hRD : alignToLogical? rhsShape outSh with
              | none => simp [hRD] at h6
              | some rhsD =>
                simp only [hRD] at h6
                obtain ⟨_, h7⟩ := except_ite_throw_ok h6
                cases h7
                exact hStep nd.outputs[0]! outSh (.elemBinary bop) #[lhsVid, rhsVid] rfl rfl hEqNds
                  (fun _ hC => by cases hC) (fun _ _ _ _ hC => by cases hC)
  unfold lowerOnnxNode at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  cases hOp : nd.opType with
  | _ =>
    rw [hOp] at h1
    split at h1
    · obtain ⟨_, h2⟩ := except_ite_throw_ok h1
      obtain ⟨_, h3⟩ := except_ite_throw_ok h2
      obtain ⟨_, h4⟩ := except_ite_throw_ok h3
      obtain ⟨_, h5⟩ := except_ite_throw_ok h4
      cases hLu : lookupLowerMap mp nd.inputs[0]! with
      | none => simp [hLu] at h5
      | some p =>
        rcases p with ⟨inVid, inShape, inIsC⟩
        simp only [hLu] at h5
        obtain ⟨_, h6⟩ := except_ite_throw_ok h5
        cases h6
        exact hStep nd.outputs[0]! inShape (.lut .relu) #[inVid] rfl rfl rfl
          (fun _ hC => by cases hC) (fun _ _ _ _ hC => by cases hC)
    · obtain ⟨_, h2⟩ := except_ite_throw_ok h1
      obtain ⟨_, h3⟩ := except_ite_throw_ok h2
      obtain ⟨_, h4⟩ := except_ite_throw_ok h3
      obtain ⟨_, h5⟩ := except_ite_throw_ok h4
      cases hLu : lookupLowerMap mp nd.inputs[0]! with
      | none => simp [hLu] at h5
      | some p =>
        rcases p with ⟨inVid, inShape, inIsC⟩
        simp only [hLu] at h5
        obtain ⟨_, h6⟩ := except_ite_throw_ok h5
        cases hMin : lookupOnnxInitSpec inits nd.inputs[1]! with
        | none => simp [hMin] at h6
        | some minSpec =>
          simp only [hMin] at h6
          cases hMax : lookupOnnxInitSpec inits nd.inputs[2]! with
          | none => simp [hMax] at h6
          | some maxSpec =>
            simp only [hMax] at h6
            obtain ⟨_, h7⟩ := except_ite_throw_ok h6
            obtain ⟨⟨actSpec, lo, hi⟩, _, h8⟩ := except_bind_ok h7
            cases h8
            exact hStep nd.outputs[0]! inShape (.lut actSpec) #[inVid] rfl rfl rfl
              (fun _ hC => by cases hC) (fun _ _ _ _ hC => by cases hC)
    · obtain ⟨⟨nv1, mp1, coreNd⟩, hBin, hPure⟩ := except_bind_ok h1
      cases hPure
      exact hBinStep "Sub" .sub coreNd rfl hBin
    · obtain ⟨⟨nv1, mp1, coreNd⟩, hBin, hPure⟩ := except_bind_ok h1
      cases hPure
      exact hBinStep "Add" .add coreNd rfl hBin
    · obtain ⟨_, h2⟩ := except_ite_throw_ok h1
      obtain ⟨_, h3⟩ := except_ite_throw_ok h2
      obtain ⟨_, h4⟩ := except_ite_throw_ok h3
      cases hLuX : lookupLowerMap mp nd.inputs[0]! with
      | none => simp [hLuX] at h4
      | some pX =>
        rcases pX with ⟨xVid, xShape, xIsC⟩
        simp only [hLuX] at h4
        obtain ⟨_, h5⟩ := except_ite_throw_ok h4
        cases hLuW : lookupLowerMap mp nd.inputs[1]! with
        | none => simp [hLuW] at h5
        | some pW =>
          rcases pW with ⟨wVid, wShape, wIsC⟩
          simp only [hLuW] at h5
          obtain ⟨_, h6⟩ := except_ite_throw_ok h5
          have hConvFinish : ∀ (bInfo? : Option (ValueId × List Nat)),
              (do
                let attrs ← parseOnnxConvAttrs nd.attributes.toList
                let rc ← resolveOnnxConv attrs xShape wShape (bInfo?.map Prod.snd)
                let outVid := nextVid
                let outTy : TensorType := { shape := rc.outShape.toArray, dtype := .fp16 }
                let coreNode : IRNode CoreOp := {
                  name := if nd.name.isEmpty then nd.outputs[0]! else nd.name
                  op := .conv rc.kh rc.kw rc.sy rc.sx rc.pads rc.groups bInfo?.isSome .none
                  inputs := match bInfo? with
                    | none => #[xVid, wVid]
                    | some (bVid, _) => #[xVid, wVid, bVid]
                  outputs := #[(outVid, outTy)]
                }
                pure (nextVid + 1, (nd.outputs[0]!, outVid, rc.outShape, false) :: mp, [coreNode]) :
                Except String (Nat × OnnxLowerMap × List (IRNode CoreOp))) =
                .ok (nextVid', mp', coreNds) →
              MapShapeMatchesGraph inputs (coreNds.reverse ++ acc) nextVid' mp' ∧
              ReshapeInputsFromMap inputs (coreNds.reverse ++ acc) nextVid' := by
            intro bInfo? hTail
            obtain ⟨attrs, _, h8⟩ := except_bind_ok hTail
            obtain ⟨rc, _, h9⟩ := except_bind_ok h8
            cases h9
            exact hStep nd.outputs[0]! rc.outShape
              (.conv rc.kh rc.kw rc.sy rc.sx rc.pads rc.groups bInfo?.isSome .none)
              (match bInfo? with | none => #[xVid, wVid] | some (bVid, _) => #[xVid, wVid, bVid])
              rfl rfl (by cases bInfo? <;> rfl) (fun _ hC => by cases hC) (fun _ _ _ _ hC => by cases hC)
          cases hBN : (if (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true then some nd.inputs[2]! else none) with
          | none =>
            rw [hBN] at h6; dsimp only at h6
            exact hConvFinish none (by simpa [bind, Except.bind, pure, Except.pure] using h6)
          | some bn =>
            rw [hBN] at h6; dsimp only at h6
            cases hLuB : lookupLowerMap mp bn with
            | none => simp [hLuB, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h6
            | some pB =>
              rcases pB with ⟨bVid, bShape, bIsC⟩
              rw [hLuB] at h6; dsimp only at h6
              cases hBC : (!bIsC) with
              | true => simp [hBC, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h6
              | false =>
                rw [hBC] at h6
                exact hConvFinish (some (bVid, bShape))
                  (by simpa [Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] using h6)
    · obtain ⟨_, h2⟩ := except_ite_throw_ok h1
      obtain ⟨_, h3⟩ := except_ite_throw_ok h2
      obtain ⟨_, h4⟩ := except_ite_throw_ok h3
      obtain ⟨_, h5⟩ := except_ite_throw_ok h4
      cases hLu : lookupLowerMap mp nd.inputs[0]! with
      | none => simp [hLu] at h5
      | some p =>
        rcases p with ⟨inVid, inShape, inIsC⟩
        simp only [hLu] at h5
        obtain ⟨_, h6⟩ := except_ite_throw_ok h5
        cases hSh : inShape with
        | nil => simp [hSh] at h6
        | cons b rs1 =>
          cases b with
          | zero => simp [hSh] at h6
          | succ b' =>
            cases b' with
            | succ _ => simp [hSh] at h6
            | zero =>
              cases rs1 with
              | nil => simp [hSh] at h6
              | cons c rs2 =>
                cases rs2 with
                | nil => simp [hSh] at h6
                | cons h' rs3 =>
                  cases rs3 with
                  | nil => simp [hSh] at h6
                  | cons w' rs4 =>
                    cases rs4 with
                    | cons _ _ => simp [hSh] at h6
                    | nil =>
                      simp only [hSh] at h6
                      obtain ⟨_, h7⟩ := except_ite_throw_ok h6
                      by_cases hSplit : (c > maxMultiPassPeReduceChannels && (h' > 1 || w' > 512)) = true
                      · simp only [hSplit, ↓reduceIte] at h7
                        cases h7
                        have hCBig : maxMultiPassPeReduceChannels < c := by
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hSplit
                          exact hSplit.1
                        let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
                        let res := buildGapSplitChunks baseName inVid c h' w' 0 nextVid
                        obtain ⟨hNvLe, hChunkProps⟩ := buildGapSplitChunks_props baseName inVid c h' w' 0 nextVid (Nat.zero_le c) hCBig
                        have hResEq : res.1 = (buildGapSplitChunks baseName inVid c h' w' 0 nextVid).1 := rfl
                        have hNvLe' : nextVid ≤ res.1 := hNvLe
                        let concatNode : IRNode CoreOp := {
                          name := baseName
                          op := .concat 1
                          inputs := res.2.2.toArray
                          outputs := #[(res.1, { shape := #[1, c, 1, 1], dtype := .fp16 })]
                        }
                        have hNewOutGe : ∀ n ∈ (res.2.1 ++ [concatNode]).reverse, ∀ v outTy,
                            (v, outTy) ∈ n.outputs.toList → nextVid ≤ v ∧ v < res.1 + 1 := by
                          intro n hn v outTy hOut
                          have hn' : n ∈ res.2.1 ++ [concatNode] := List.mem_reverse.mp hn
                          rcases List.mem_append.mp hn' with hInC | hInCc
                          · obtain ⟨hLo, hHi⟩ := (hChunkProps n hInC).2.2.2.2 v outTy hOut
                            exact ⟨hLo, Nat.lt_succ_of_lt hHi⟩
                          · simp only [List.mem_singleton] at hInCc; subst hInCc
                            simp only [concatNode, List.mem_singleton, Prod.mk.injEq] at hOut
                            rcases hOut with ⟨rfl, _⟩
                            exact ⟨hNvLe', Nat.lt_succ_self _⟩
                        have hLu' : lookupLowerMap mp nd.inputs[0]! = some (inVid, [1, c, h', w'], inIsC) :=
                          hSh ▸ hLu
                        obtain ⟨hInLt, hInInp, hInAcc⟩ := hInv.1 _ _ _ _ hLu'
                        refine ⟨⟨fun nm vid sh isC hLu1 => ?_, fun inp hInp => Nat.lt_of_lt_of_le (hInv.2.1 inp hInp) (Nat.le_succ_of_le hNvLe'), fun n hN v outTy hOut => ?_⟩, ?_, ?_⟩
                        · unfold lookupLowerMap at hLu1
                          by_cases hEq : (nd.outputs[0]! == nm) = true
                          · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
                            rcases hLu1 with ⟨rfl, rfl, rfl⟩
                            refine ⟨Nat.lt_succ_self _, fun inp hInp hV => absurd (hV ▸ hInv.2.1 inp hInp) (Nat.not_lt.mpr hNvLe'),
                              fun n hN outTy hOut => ?_⟩
                            rcases List.mem_append.mp hN with hInNew | hOld
                            · have hn' : n ∈ res.2.1 ++ [concatNode] := List.mem_reverse.mp hInNew
                              rcases List.mem_append.mp hn' with hInC | hInCc
                              · have hHi := ((hChunkProps n hInC).2.2.2.2 res.1 outTy hOut).2
                                exact absurd hHi (Nat.lt_irrefl _)
                              · simp only [List.mem_singleton] at hInCc; subst hInCc
                                simp only [concatNode, List.mem_singleton, Prod.mk.injEq] at hOut
                                rcases hOut with ⟨_, rfl⟩; simp
                            · have hOldLt := hInv.2.2 n hOld res.1 outTy hOut
                              exact absurd hOldLt (Nat.not_lt.mpr hNvLe')
                          · have hF : (nd.outputs[0]! == nm) = false := Bool.eq_false_iff.mpr hEq
                            rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
                            obtain ⟨hLt, hInEq, hNdEq⟩ := hInv.1 nm vid sh isC hLu1
                            refine ⟨Nat.lt_of_lt_of_le hLt (Nat.le_succ_of_le hNvLe'), hInEq, fun n hN outTy hOut => ?_⟩
                            rcases List.mem_append.mp hN with hInNew | hOld
                            · have hLo := (hNewOutGe n hInNew vid outTy hOut).1
                              exact absurd hLt (Nat.not_lt.mpr hLo)
                            · exact hNdEq n hOld outTy hOut
                        · rcases List.mem_append.mp hN with hInNew | hOld
                          · exact (hNewOutGe n hInNew v outTy hOut).2
                          · exact Nat.lt_of_lt_of_le (hInv.2.2 n hOld v outTy hOut) (Nat.le_succ_of_le hNvLe')
                        · intro n hN c' hOpR
                          rcases List.mem_append.mp hN with hInNew | hOld
                          · have hn' : n ∈ res.2.1 ++ [concatNode] := List.mem_reverse.mp hInNew
                            rcases List.mem_append.mp hn' with hInC | hInCc
                            · exact absurd hOpR ((hChunkProps n hInC).2.2.1 c')
                            · simp only [List.mem_singleton] at hInCc; subst hInCc; cases hOpR
                          · obtain ⟨hO, hI⟩ := hReshAcc.1 n hOld c' hOpR
                            refine ⟨hO, fun inId hIns => ?_⟩
                            obtain ⟨hLtI, hInpI, hAccI⟩ := hI inId hIns
                            refine ⟨Nat.lt_of_lt_of_le hLtI (Nat.le_succ_of_le hNvLe'), hInpI, fun pnd hPnd outTy hOut => ?_⟩
                            rcases List.mem_append.mp hPnd with hInNew | hPndOld
                            · have hLo := (hNewOutGe pnd hInNew inId outTy hOut).1
                              exact absurd hLtI (Nat.not_lt.mpr hLo)
                            · exact hAccI pnd hPndOld outTy hOut
                        · intro n hN sc0 sc1 sh sw hOpS inId hIns
                          rcases List.mem_append.mp hN with hInNew | hOld
                          · have hn' : n ∈ res.2.1 ++ [concatNode] := List.mem_reverse.mp hInNew
                            rcases List.mem_append.mp hn' with hInC | hInCc
                            · rcases (hChunkProps n hInC).2.2.2.1 with ⟨c0', c1', _, hStrict, hSlEq, hInEq⟩ | hRd
                              · rw [hSlEq] at hOpS
                                injection hOpS with hBegEq hEndEq _
                                have hBL := congrArg Array.toList hBegEq
                                have hEL := congrArg Array.toList hEndEq
                                simp only [List.cons.injEq, and_true, true_and] at hBL hEL
                                rcases hBL with rfl
                                rcases hEL with ⟨rfl, rfl, rfl⟩
                                rw [hInEq] at hIns
                                have hIL := congrArg Array.toList hIns
                                simp only [List.cons.injEq, and_true] at hIL
                                subst hIL
                                refine ⟨Nat.lt_of_lt_of_le hInLt (Nat.le_succ_of_le hNvLe'), fun inp hInp hV => ⟨c, hInInp inp hInp hV, hStrict⟩, fun pnd hPnd outTy hOut => ?_⟩
                                rcases List.mem_append.mp hPnd with hPndNew | hPndOld
                                · have hLo := (hNewOutGe pnd hPndNew inVid outTy hOut).1
                                  exact absurd hInLt (Nat.not_lt.mpr hLo)
                                · exact ⟨c, hInAcc pnd hPndOld outTy hOut, hStrict⟩
                              · rw [hRd] at hOpS; cases hOpS
                            · simp only [List.mem_singleton] at hInCc; subst hInCc; cases hOpS
                          · obtain ⟨hLtI, hInpI, hAccI⟩ := hReshAcc.2 n hOld sc0 sc1 sh sw hOpS inId hIns
                            refine ⟨Nat.lt_of_lt_of_le hLtI (Nat.le_succ_of_le hNvLe'), hInpI, fun pnd hPnd outTy hOut => ?_⟩
                            rcases List.mem_append.mp hPnd with hInNew | hPndOld
                            · have hLo := (hNewOutGe pnd hInNew inId outTy hOut).1
                              exact absurd hLtI (Nat.not_lt.mpr hLo)
                            · exact hAccI pnd hPndOld outTy hOut
                      · have hSplitF : (c > maxMultiPassPeReduceChannels && (h' > 1 || w' > 512)) = false :=
                          Bool.eq_false_iff.mpr hSplit
                        simp only [hSplitF, Bool.false_eq_true, ↓reduceIte] at h7
                        cases h7
                        exact hStep nd.outputs[0]! [1, c, 1, 1] (.reduce .mean #[2, 3] true 0) #[inVid] rfl rfl rfl
                          (fun _ hC => by cases hC) (fun _ _ _ _ hC => by cases hC)
    · obtain ⟨_, h2⟩ := except_ite_throw_ok h1
      obtain ⟨axis, _, h3⟩ := except_bind_ok h2
      obtain ⟨_, h4⟩ := except_ite_throw_ok h3
      obtain ⟨_, h5⟩ := except_ite_throw_ok h4
      cases hLu : lookupLowerMap mp nd.inputs[0]! with
      | none => simp [hLu] at h5
      | some p =>
        rcases p with ⟨inVid, inShape, inIsC⟩
        simp only [hLu] at h5
        obtain ⟨_, h6⟩ := except_ite_throw_ok h5
        cases hSh : inShape with
        | nil => simp [hSh] at h6
        | cons b rs1 =>
          cases b with
          | zero => simp [hSh] at h6
          | succ b' =>
            cases b' with
            | succ _ => simp [hSh] at h6
            | zero =>
              cases rs1 with
              | nil => simp [hSh] at h6
              | cons c rs2 =>
                cases rs2 with
                | nil => simp [hSh] at h6
                | cons h' rs3 =>
                  cases h' with
                  | zero => simp [hSh] at h6
                  | succ h'' =>
                    cases h'' with
                    | succ _ => simp [hSh] at h6
                    | zero =>
                      cases rs3 with
                      | nil => simp [hSh] at h6
                      | cons w' rs4 =>
                        cases w' with
                        | zero => simp [hSh] at h6
                        | succ w'' =>
                          cases w'' with
                          | succ _ => simp [hSh] at h6
                          | zero =>
                            cases rs4 with
                            | cons _ _ => simp [hSh] at h6
                            | nil =>
                              simp only [hSh] at h6
                              obtain ⟨_, h7⟩ := except_ite_throw_ok h6
                              obtain ⟨_, h8⟩ := except_ite_throw_ok h7
                              cases h8
                              have hLu' : lookupLowerMap mp nd.inputs[0]! = some (inVid, [1, c, 1, 1], inIsC) :=
                                hSh ▸ hLu
                              obtain ⟨hInLt, hInInp, hInAcc⟩ := hInv.1 _ _ _ _ hLu'
                              apply hStep nd.outputs[0]! [1, c] (.reshape #[1, c]) #[inVid] rfl rfl rfl
                              · intro c' hEqR
                                have hArrEq : (#[1, c] : Array Nat) = #[1, c'] := by cases hEqR; rfl
                                have hL := congrArg Array.toList hArrEq
                                simp only [List.cons.injEq, and_true, true_and] at hL
                                subst hL
                                refine ⟨rfl, fun inId hIns => ?_⟩
                                have hInL := congrArg Array.toList hIns
                                simp only [List.cons.injEq, and_true] at hInL
                                subst hInL
                                exact ⟨hInLt, hInInp, hInAcc⟩
                              · intro _ _ _ _ hC; cases hC
    · -- `"Gemm"`
      obtain ⟨_, h2⟩ := except_ite_throw_ok h1
      obtain ⟨⟨⟩, _, h3⟩ := except_bind_ok h2
      obtain ⟨_, h4⟩ := except_ite_throw_ok h3
      obtain ⟨_, h5⟩ := except_ite_throw_ok h4
      cases hLuA : lookupLowerMap mp nd.inputs[0]! with
      | none => simp [hLuA] at h5
      | some pA =>
        rcases pA with ⟨aVid, aShape, aIsC⟩
        simp only [hLuA] at h5
        obtain ⟨_, h6⟩ := except_ite_throw_ok h5
        cases hInitB : lookupOnnxInitSpec inits nd.inputs[1]! with
        | none => simp [hInitB] at h6
        | some bSpec =>
          simp only [hInitB] at h6
          obtain ⟨cInfo?, _, hTail⟩ := except_bind_ok h6
          cases aShape with
          | nil => cases hTail
          | cons a0 as1 =>
            cases a0 with
            | zero => cases hTail
            | succ a0' =>
              cases a0' with
              | succ _ => cases hTail
              | zero =>
                cases as1 with
                | nil => cases hTail
                | cons cin as2 =>
                  cases as2 with
                  | cons _ _ => cases hTail
                  | nil =>
                    cases hBSh : bSpec.shape with
                    | nil => rw [hBSh] at hTail; cases hTail
                    | cons cout bs1 =>
                      cases bs1 with
                      | nil => rw [hBSh] at hTail; cases hTail
                      | cons cinB bs2 =>
                        cases bs2 with
                        | cons _ _ => rw [hBSh] at hTail; cases hTail
                        | nil =>
                          rw [hBSh] at hTail
                          obtain ⟨_, hT1⟩ := except_ite_throw_ok hTail
                          obtain ⟨_, hT2⟩ := except_ite_throw_ok hT1
                          obtain ⟨⟨⟩, _, hT3⟩ := except_bind_ok hT2
                          cases hT3
                          simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
                            List.cons_append]
                          refine ⟨⟨fun nm vid sh isC hLu => ?_,
                            fun inp hInp => Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (hInv.2.1 inp hInp)),
                            fun n hN v outTy hOut => ?_⟩, ?_, ?_⟩
                          · unfold lookupLowerMap at hLu
                            by_cases hEq : (nd.outputs[0]! == nm) = true
                            · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
                              rcases hLu with ⟨rfl, rfl, rfl⟩
                              refine ⟨Nat.lt_succ_self _, fun inp hInp hV => absurd (hV ▸ hInv.2.1 inp hInp) (Nat.not_lt.mpr (Nat.le_succ _)),
                                fun n hN outTy hOut => ?_⟩
                              rcases List.mem_cons.mp hN with rfl | hN1
                              · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
                                rcases hOut with ⟨_, rfl⟩; simp
                              · rcases List.mem_cons.mp hN1 with rfl | hOld
                                · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
                                  exact absurd hOut.1 (Nat.succ_ne_self nextVid)
                                · exact absurd (hInv.2.2 n hOld (nextVid + 1) outTy hOut) (Nat.not_lt.mpr (Nat.le_succ _))
                            · have hF : (nd.outputs[0]! == nm) = false := Bool.eq_false_iff.mpr hEq
                              rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
                              obtain ⟨hLt, hInEq, hNdEq⟩ := hInv.1 nm vid sh isC hLu
                              refine ⟨Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hLt), hInEq, fun n hN outTy hOut => ?_⟩
                              rcases List.mem_cons.mp hN with rfl | hN1
                              · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
                                exact absurd hOut.1 (Nat.ne_of_lt (Nat.lt_succ_of_lt hLt))
                              · rcases List.mem_cons.mp hN1 with rfl | hOld
                                · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
                                  exact absurd hOut.1 (Nat.ne_of_lt hLt)
                                · exact hNdEq n hOld outTy hOut
                          · rcases List.mem_cons.mp hN with rfl | hN1
                            · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
                              rw [hOut.1]; exact Nat.lt_succ_self _
                            · rcases List.mem_cons.mp hN1 with rfl | hOld
                              · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
                                rw [hOut.1]; exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)
                              · exact Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (hInv.2.2 n hOld v outTy hOut))
                          · intro n hN c hOpC
                            rcases List.mem_cons.mp hN with rfl | hN1
                            · cases hOpC
                            · rcases List.mem_cons.mp hN1 with rfl | hOld
                              · cases hOpC
                              · obtain ⟨hO, hI⟩ := hReshAcc.1 n hOld c hOpC
                                refine ⟨hO, fun inId hIns => ?_⟩
                                obtain ⟨hInLt, hInInp, hInAcc⟩ := hI inId hIns
                                refine ⟨Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hInLt), hInInp, fun pnd hPnd outTy hOut => ?_⟩
                                rcases List.mem_cons.mp hPnd with rfl | hPnd1
                                · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
                                  exact absurd hOut.1 (Nat.ne_of_lt (Nat.lt_succ_of_lt hInLt))
                                · rcases List.mem_cons.mp hPnd1 with rfl | hPndOld
                                  · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
                                    exact absurd hOut.1 (Nat.ne_of_lt hInLt)
                                  · exact hInAcc pnd hPndOld outTy hOut
                          · intro n hN sc0 sc1 sh sw hOpS inId hIns
                            rcases List.mem_cons.mp hN with rfl | hN1
                            · cases hOpS
                            · rcases List.mem_cons.mp hN1 with rfl | hOld
                              · cases hOpS
                              · obtain ⟨hInLt, hInInp, hInAcc⟩ := hReshAcc.2 n hOld sc0 sc1 sh sw hOpS inId hIns
                                refine ⟨Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hInLt), hInInp, fun pnd hPnd outTy hOut => ?_⟩
                                rcases List.mem_cons.mp hPnd with rfl | hPnd1
                                · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
                                  exact absurd hOut.1 (Nat.ne_of_lt (Nat.lt_succ_of_lt hInLt))
                                · rcases List.mem_cons.mp hPnd1 with rfl | hPndOld
                                  · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
                                    exact absurd hOut.1 (Nat.ne_of_lt hInLt)
                                  · exact hInAcc pnd hPndOld outTy hOut
    · cases h1

private theorem lowerOnnxNodes_shapeMatches
    {inits : List OnnxInitSpec} {inputs : List (ValueId × String × TensorType)}
    {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nodes : List OnnxNode} {acc coreNodes : List (IRNode CoreOp)}
    (hInv : MapShapeMatchesGraph inputs acc nextVid mp)
    (hReshAcc : ReshapeInputsFromMap inputs acc nextVid)
    (h : lowerOnnxNodes inits nextVid mp nodes acc = .ok (nextVid', mp', coreNodes)) :
    ReshapeInputsFromMap inputs coreNodes nextVid' := by
  induction nodes generalizing nextVid mp acc with
  | nil =>
    unfold lowerOnnxNodes at h
    cases h
    refine ⟨fun nd hMem c hOp => ?_, fun nd hMem sc0 sc1 sh sw hOp inId hIns => ?_⟩
    · obtain ⟨hO, hI⟩ := hReshAcc.1 nd (List.mem_reverse.mp hMem) c hOp
      refine ⟨hO, fun inId hIns => ?_⟩
      obtain ⟨hLt, hInInp, hInAcc⟩ := hI inId hIns
      exact ⟨hLt, hInInp, fun pnd hPnd outTy hOut => hInAcc pnd (List.mem_reverse.mp hPnd) outTy hOut⟩
    · obtain ⟨hLt, hInInp, hInAcc⟩ := hReshAcc.2 nd (List.mem_reverse.mp hMem) sc0 sc1 sh sw hOp inId hIns
      exact ⟨hLt, hInInp, fun pnd hPnd outTy hOut => hInAcc pnd (List.mem_reverse.mp hPnd) outTy hOut⟩
  | cons nd rest ih =>
    unfold lowerOnnxNodes at h
    obtain ⟨⟨nv1, mp1, coreNds⟩, hStep, hTail⟩ := except_bind_ok h
    obtain ⟨hInv1, hResh1⟩ := lowerOnnxNode_shapeMatches hInv hReshAcc hStep
    exact ih hInv1 hResh1 hTail

private theorem dceNodes_sublist {Op : Type} (nodes : List (IRNode Op)) (needed : List ValueId) :
    ∀ nd ∈ (dceNodes nodes needed).1, nd ∈ nodes := by
  induction nodes generalizing needed with
  | nil => intro nd h; simp [dceNodes] at h
  | cons nd rest ih =>
    intro x hx
    unfold dceNodes at hx
    dsimp only at hx
    split at hx
    · rcases List.mem_cons.mp hx with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih needed x hmem)
    · exact List.mem_cons_of_mem _ (ih needed x hx)

private theorem findFirstNodeMatch_none_of_all {Op β : Type}
    (f : Nat → IRNode Op → Option β) (idx : Nat) (nodes : List (IRNode Op))
    (hNone : ∀ i nd, nd ∈ nodes → f i nd = none) :
    findFirstNodeMatch f idx nodes = none := by
  induction nodes generalizing idx with
  | nil => rfl
  | cons nd rest ih =>
    unfold findFirstNodeMatch
    rw [hNone idx nd List.mem_cons_self]
    exact ih (idx + 1) (fun i x hx => hNone i x (List.mem_cons_of_mem _ hx))

private theorem applyFirstRule_none_of_all {Op : Type} (rules : List (RewriteRule Op))
    (g : SSAGraph Op) (hNone : ∀ r ∈ rules, r.apply g = none) :
    applyFirstRule rules g = none := by
  induction rules with
  | nil => rfl
  | cons r rest ih =>
    unfold applyFirstRule
    rw [hNone r List.mem_cons_self]
    exact ih (fun r' hr' => hNone r' (List.mem_cons_of_mem _ hr'))

private theorem valueType_mem {Op : Type} (g : SSAGraph Op) (v : ValueId) (ty : TensorType)
    (h : g.valueType? v = some ty) :
    (∃ inp ∈ g.inputs.toList, inp.1 = v ∧ inp.2.2 = ty) ∨
    (∃ nd ∈ g.nodes.toList, (v, ty) ∈ nd.outputs.toList) := by
  unfold SSAGraph.valueType? at h
  cases hIn : g.inputs.find? (fun e => e.1 == v) with
  | some inp =>
    rw [hIn] at h; cases h
    have hMem := Array.mem_of_find?_eq_some hIn
    have hPred := Array.find?_some hIn
    exact Or.inl ⟨inp, Array.mem_toList_iff.mpr hMem, beq_iff_eq.mp hPred, rfl⟩
  | none =>
    rw [hIn] at h
    obtain ⟨nd, hNdMem, hSome⟩ := Array.exists_of_findSome?_eq_some h
    cases hOut : nd.outputs.find? (fun o => o.1 == v) with
    | none => rw [hOut] at hSome; cases hSome
    | some o =>
      rw [hOut] at hSome; simp only [Option.map_some, Option.some.injEq] at hSome
      have hOMem := Array.mem_of_find?_eq_some hOut
      have hOPred := Array.find?_some hOut
      rcases o with ⟨vid, outTy⟩
      dsimp only at hSome hOPred
      subst hSome
      have hVid : vid = v := beq_iff_eq.mp hOPred
      subst hVid
      exact Or.inr ⟨nd, Array.mem_toList_iff.mpr hNdMem, Array.mem_toList_iff.mpr hOMem⟩

private theorem viewSimplify_eq_dce_of_supported {isConstVid : ValueId → Prop}
    (g : SSAGraph CoreOp) (fuel : Nat)
    (hSup : SupportedCoreNodes isConstVid g.nodes.toList)
    (hReshape4D : ReshapeInputsExact4D g) :
    viewSimplify g fuel = dce g := by
  have hNoRule : ∀ r ∈ viewSimplifyRules (Op := CoreOp), r.apply g = none := by
    intro r hr
    simp only [viewSimplifyRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · unfold ruleTransposeId; dsimp only
      exact findFirstNodeMatch_none_of_all _ 0 g.nodes.toList fun _ nd hmem => by
        rcases hSup nd hmem with ⟨_, _, hEq⟩ | ⟨_, _, hEq, _⟩ | ⟨_, hEq, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hEq⟩ | hEq | ⟨_, hEq⟩ | ⟨_, _, _, _, _, hEq⟩ | hEq <;> rw [hEq] <;> rfl
    · unfold ruleTransposeCompose; dsimp only
      exact findFirstNodeMatch_none_of_all _ 0 g.nodes.toList fun _ nd hmem => by
        rcases hSup nd hmem with ⟨_, _, hEq⟩ | ⟨_, _, hEq, _⟩ | ⟨_, hEq, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hEq⟩ | hEq | ⟨_, hEq⟩ | ⟨_, _, _, _, _, hEq⟩ | hEq <;> rw [hEq] <;> rfl
    · unfold ruleReshapeId; dsimp only
      exact findFirstNodeMatch_none_of_all _ 0 g.nodes.toList fun _ nd hmem => by
        rcases hSup nd hmem with ⟨_, _, hEq⟩ | ⟨_, _, hEq, _⟩ | ⟨_, hEq, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hEq⟩ | hEq | ⟨c, hEq⟩ | ⟨_, _, _, _, _, hEq⟩ | hEq
        · rw [hEq]; rfl
        · rw [hEq]; rfl
        · rw [hEq]; rfl
        · rw [hEq]; rfl
        · rw [hEq]; rfl
        · rw [hEq]; dsimp only [HasCoreOps.asCore?]
          cases hIn : nd.inputs.toList with
          | nil => rfl
          | cons inId ins =>
            cases ins with
            | cons _ _ => rfl
            | nil =>
              cases hOut : nd.outputs.toList with
              | nil => rfl
              | cons o outs =>
                cases outs with
                | cons _ _ => rfl
                | nil =>
                  rcases o with ⟨outId, outTy⟩
                  dsimp only
                  cases hVt : g.valueType? inId with
                  | none => rfl
                  | some inTy =>
                    have hInArr : nd.inputs = #[inId] := by
                      have := congrArg List.toArray hIn; simpa using this
                    have hInSh : inTy.shape.toList = [1, c, 1, 1] := by
                      obtain ⟨_, hI⟩ := hReshape4D.1 nd hmem c hEq
                      obtain ⟨hInp, hNd⟩ := hI inId hInArr
                      rcases valueType_mem g inId inTy hVt with ⟨inp, hM, hId, hTy⟩ | ⟨pnd, hM, hO⟩
                      · rw [← hTy]; exact hInp inp hM hId
                      · exact hNd pnd hM inTy hO
                    have hNe : ((#[1, c] : Array Nat) == inTy.shape) = false := by
                      cases hB : ((#[1, c] : Array Nat) == inTy.shape) with
                      | false => rfl
                      | true =>
                        have hArr : (#[1, c] : Array Nat) = inTy.shape := beq_iff_eq.mp hB
                        have hList := congrArg Array.toList hArr
                        rw [hInSh] at hList
                        simp at hList
                    simp [hNe]
        · rw [hEq]; rfl
        · rw [hEq]; rfl
    · unfold ruleReshapeCompose; dsimp only
      exact findFirstNodeMatch_none_of_all _ 0 g.nodes.toList fun idx nd hmem => by
        rcases hSup nd hmem with ⟨_, _, hEq⟩ | ⟨_, _, hEq, _⟩ | ⟨_, hEq, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hEq⟩ | hEq | ⟨c, hEq⟩ | ⟨_, _, _, _, _, hEq⟩ | hEq
        · rw [hEq]; rfl
        · rw [hEq]; rfl
        · rw [hEq]; rfl
        · rw [hEq]; rfl
        · rw [hEq]; rfl
        · rw [hEq]; dsimp only [HasCoreOps.asCore?]
          cases hIn : nd.inputs.toList with
          | nil => rfl
          | cons midId ins =>
            cases ins with
            | cons _ _ => rfl
            | nil =>
              cases hOut : nd.outputs.toList with
              | nil => rfl
              | cons o outs =>
                cases outs with
                | cons _ _ => rfl
                | nil =>
                  rcases o with ⟨outId, outTy⟩
                  dsimp only
                  cases hProd : findSoleProducerBefore g.nodes.toList idx midId with
                  | none => rfl
                  | some pnd =>
                    dsimp only
                    unfold findSoleProducerBefore at hProd
                    have hPndMem : pnd ∈ g.nodes.toList :=
                      List.mem_of_mem_take (List.mem_of_find?_eq_some hProd)
                    have hPndPred := List.find?_some hProd
                    rcases hSup pnd hPndMem with ⟨_, _, hPEq⟩ | ⟨_, _, hPEq, _⟩ | ⟨_, hPEq, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hPEq⟩ | hPEq | ⟨c1, hPEq⟩ | ⟨_, _, _, _, _, hPEq⟩ | hPEq
                    · rw [hPEq]
                    · rw [hPEq]
                    · rw [hPEq]
                    · rw [hPEq]
                    · rw [hPEq]
                    · cases hPO : pnd.outputs.toList with
                      | nil => rw [hPO] at hPndPred; cases hPndPred
                      | cons po pos =>
                        cases pos with
                        | cons _ _ => rw [hPO] at hPndPred; cases hPndPred
                        | nil =>
                          rcases po with ⟨vid, pOutTy⟩
                          rw [hPO] at hPndPred
                          have hVid : vid = midId := beq_iff_eq.mp hPndPred
                          subst vid
                          have hPArr : pnd.outputs = #[(midId, pOutTy)] := by
                            have := congrArg List.toArray hPO; simpa using this
                          have hInArr : nd.inputs = #[midId] := by
                            have := congrArg List.toArray hIn; simpa using this
                          have hSh2 : pOutTy.shape.toList = [1, c1] :=
                            (hReshape4D.1 pnd hPndMem c1 hPEq).1 midId pOutTy hPArr
                          have hSh4 : pOutTy.shape.toList = [1, c, 1, 1] :=
                            (hReshape4D.1 nd hmem c hEq).2 midId hInArr |>.2 pnd hPndMem pOutTy
                              (by simp [hPArr])
                          rw [hSh2] at hSh4
                          simp at hSh4
                    · rw [hPEq]
                    · rw [hPEq]
        · rw [hEq]; rfl
        · rw [hEq]; rfl
    · unfold ruleSliceId; dsimp only
      exact findFirstNodeMatch_none_of_all _ 0 g.nodes.toList fun _ nd hmem => by
        rcases hSup nd hmem with ⟨_, _, hEq⟩ | ⟨_, _, hEq, _⟩ | ⟨_, hEq, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hEq⟩ | hEq | ⟨_, hEq⟩ | ⟨c0, c1, h, w, _, hEq⟩ | hEq
        · rw [hEq]; rfl
        · rw [hEq]; rfl
        · rw [hEq]; rfl
        · rw [hEq]; rfl
        · rw [hEq]; rfl
        · rw [hEq]; rfl
        · rw [hEq]; dsimp only [HasCoreOps.asCore?]
          cases hIn : nd.inputs.toList with
          | nil => rfl
          | cons inId ins =>
            cases ins with
            | cons _ _ => rfl
            | nil =>
              cases hOut : nd.outputs.toList with
              | nil => rfl
              | cons o outs =>
                cases outs with
                | cons _ _ => rfl
                | nil =>
                  rcases o with ⟨outId, outTy⟩
                  dsimp only
                  cases hVt : g.valueType? inId with
                  | none => rfl
                  | some inTy =>
                    have hInArr : nd.inputs = #[inId] := by
                      have := congrArg List.toArray hIn; simpa using this
                    obtain ⟨cIn, hInSh, hStrict⟩ : ∃ cIn, inTy.shape.toList = [1, cIn, h, w] ∧ (c0 ≠ 0 ∨ c1 ≠ cIn) := by
                      obtain ⟨hInp, hNd⟩ := hReshape4D.2 nd hmem c0 c1 h w hEq inId hInArr
                      rcases valueType_mem g inId inTy hVt with ⟨inp, hM, hId, hTy⟩ | ⟨pnd, hM, hO⟩
                      · rw [← hTy]; exact hInp inp hM hId
                      · exact hNd pnd hM inTy hO
                    have hSz : inTy.shape.size = 4 := by
                      have := congrArg List.length hInSh; simpa using this
                    have hCondFalse :
                        ((#[0, c0, 0, 0] : Array Nat) == Array.replicate inTy.shape.size 0 &&
                         (#[1, c1, h, w] : Array Nat) == inTy.shape &&
                         (#[1, 1, 1, 1] : Array Nat) == Array.replicate inTy.shape.size 1) = false := by
                      cases hB : ((#[0, c0, 0, 0] : Array Nat) == Array.replicate inTy.shape.size 0 &&
                          (#[1, c1, h, w] : Array Nat) == inTy.shape &&
                          (#[1, 1, 1, 1] : Array Nat) == Array.replicate inTy.shape.size 1) with
                      | false => rfl
                      | true =>
                        simp only [Bool.and_eq_true, beq_iff_eq, hSz] at hB
                        have hBL := congrArg Array.toList hB.1.1
                        have hEL := congrArg Array.toList hB.1.2
                        rw [hInSh] at hEL
                        simp only [Array.toList_replicate, List.replicate_succ, List.replicate_zero,
                          List.cons.injEq, and_true, true_and] at hBL hEL
                        rcases hStrict with hC0 | hC1
                        · exact absurd hBL hC0
                        · exact absurd hEL hC1
                    simp [hCondFalse]
        · rw [hEq]; rfl
  have hStepNone : applyFirstRule viewSimplifyRules g = none :=
    applyFirstRule_none_of_all viewSimplifyRules g hNoRule
  have hApp : ∀ k, applyRewrites k viewSimplifyRules g = g := fun k => by
    cases k with
    | zero => rfl
    | succ k' => unfold applyRewrites; rw [hStepNone]
  unfold viewSimplify
  dsimp only
  rw [hApp]

private theorem ruleFuseConvAct_preserves_sup_sub {isConstVid : ValueId → Prop}
    {g0Nodes : List (IRNode CoreOp)} {g g' : SSAGraph CoreOp}
    (hSup : SupportedCoreNodes isConstVid g.nodes.toList)
    (hSub : ∀ nd ∈ g.nodes.toList, IsPurePeCoreOp nd.op → nd ∈ g0Nodes)
    (hResh4D : ReshapeInputsExact4D g)
    (happ : ruleFuseConvAct.apply g = some g') :
    SupportedCoreNodes isConstVid g'.nodes.toList ∧
    (∀ nd ∈ g'.nodes.toList, IsPurePeCoreOp nd.op → nd ∈ g0Nodes) ∧
    ReshapeInputsExact4D g' ∧
    g'.inputs = g.inputs ∧ g'.outputs = g.outputs := by
  exact ruleFuseConvAct_apply_some happ fun idx hidx j _ hjSz neAct convAct _ _ _
      kh kw sh sw pads groups hasBias _ hIOp _ _ hna _ _ _ hg' => by
    subst hg'
    have hActSup : IsSupportedConvAct convAct := by
      have hMemI : g.nodes[idx] ∈ g.nodes.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hidx)
      rcases hSup _ hMemI with ⟨neAct', hNeSup, hLut⟩ | ⟨_, _, hS, _⟩ | ⟨_, hC, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hCv⟩ | hRd | ⟨_, hRs⟩ | ⟨_, _, _, _, _, hSl⟩ | hCc
      · rw [hLut] at hIOp; cases hIOp
        rcases hNeSup with rfl | ⟨lspec, desc, rfl, hEx, hDesc⟩
        · exact Or.inr (Or.inl (Option.some.inj (hna.symm.trans neActToConvAct_relu)))
        · have hConvEq : convAct = .lut lspec := Option.some.inj (hna.symm.trans (neActToConvAct_lut lspec))
          exact Or.inr (Or.inr ⟨lspec, desc, hConvEq, hEx, hDesc⟩)
      · rw [hS] at hIOp; cases hIOp
      · rw [hC] at hIOp; cases hIOp
      · rw [hCv] at hIOp; cases hIOp
      · rw [hRd] at hIOp; cases hIOp
      · rw [hRs] at hIOp; cases hIOp
      · rw [hSl] at hIOp; cases hIOp
      · rw [hCc] at hIOp; cases hIOp
    have hMemNode : ∀ nd ∈ (rewriteNodeInPlace g idx
        (.conv kh kw sh sw pads groups hasBias convAct) (g.nodes[j]'hjSz).inputs (some (g.nodes[j]'hjSz).name)).nodes.toList,
        (nd ∈ g.nodes.toList ∨ nd.op = .conv kh kw sh sw pads groups hasBias convAct) ∧
        ∃ orig ∈ g.nodes.toList, orig.outputs = nd.outputs := by
      intro nd hMem
      obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hMem)
      have hkG : k < g.nodes.size := by simpa [rewriteNodeInPlace] using hk
      have hGet : (rewriteNodeInPlace g idx (.conv kh kw sh sw pads groups hasBias convAct)
          (g.nodes[j]'hjSz).inputs (some (g.nodes[j]'hjSz).name)).nodes[k]'hk =
          if idx = k then
            { g.nodes[k]'hkG with
              name := (some (g.nodes[j]'hjSz).name).getD (g.nodes[k]'hkG).name
              op := .conv kh kw sh sw pads groups hasBias convAct
              inputs := (g.nodes[j]'hjSz).inputs }
          else g.nodes[k]'hkG := by
        simp [rewriteNodeInPlace, Array.getElem_modify]
      by_cases hEq : idx = k
      · refine ⟨Or.inr ?_, g.nodes[k]'hkG, Array.mem_toList_iff.mpr (Array.getElem_mem hkG), ?_⟩
        · rw [hGet, ite_eq_left hEq]
        · rw [hGet, ite_eq_left hEq]
      · refine ⟨Or.inl ?_, g.nodes[k]'hkG, Array.mem_toList_iff.mpr (Array.getElem_mem hkG), ?_⟩
        · rw [hGet, ite_eq_right hEq]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hkG)
        · rw [hGet, ite_eq_right hEq]
    refine ⟨fun nd hMem => ?_, fun nd hMem hPeOp => ?_, ?_, rfl, rfl⟩
    · rcases (hMemNode nd hMem).1 with hOld | hNew
      · exact hSup nd hOld
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨kh, kw, sh, sw, pads, groups, hasBias, convAct, hActSup, hNew⟩)))
    · rcases (hMemNode nd hMem).1 with hOld | hNew
      · exact hSub nd hOld hPeOp
      · rcases hPeOp with ⟨_, _, hOp⟩ | hOp | ⟨_, hOp⟩ <;> (rw [hNew] at hOp; cases hOp)
    · refine ⟨fun nd hMem c hOpR => ?_, fun nd hMem c0 c1 h w hOpS inId hIns => ?_⟩
      · have hNdOld : nd ∈ g.nodes.toList := by
          rcases (hMemNode nd hMem).1 with hOld | hNew
          · exact hOld
          · rw [hNew] at hOpR; cases hOpR
        obtain ⟨hO, hI⟩ := hResh4D.1 nd hNdOld c hOpR
        refine ⟨hO, fun inId hIns => ?_⟩
        obtain ⟨hInp, hNd⟩ := hI inId hIns
        refine ⟨hInp, fun pnd hPnd outTy hOut => ?_⟩
        obtain ⟨orig, hOrigMem, hOrigOut⟩ := (hMemNode pnd hPnd).2
        exact hNd orig hOrigMem outTy (by rw [hOrigOut]; exact hOut)
      · have hNdOld : nd ∈ g.nodes.toList := by
          rcases (hMemNode nd hMem).1 with hOld | hNew
          · exact hOld
          · rw [hNew] at hOpS; cases hOpS
        obtain ⟨hInp, hNd⟩ := hResh4D.2 nd hNdOld c0 c1 h w hOpS inId hIns
        refine ⟨hInp, fun pnd hPnd outTy hOut => ?_⟩
        obtain ⟨orig, hOrigMem, hOrigOut⟩ := (hMemNode pnd hPnd).2
        exact hNd orig hOrigMem outTy (by rw [hOrigOut]; exact hOut)

private theorem applyRewrites_fuseConvAct_preserves_sup_sub {isConstVid : ValueId → Prop}
    {g0Nodes : List (IRNode CoreOp)} (fuel : Nat) (g : SSAGraph CoreOp)
    (hSup : SupportedCoreNodes isConstVid g.nodes.toList)
    (hSub : ∀ nd ∈ g.nodes.toList, IsPurePeCoreOp nd.op → nd ∈ g0Nodes)
    (hResh4D : ReshapeInputsExact4D g) :
    let g' := applyRewrites fuel [ruleFuseConvAct] g
    SupportedCoreNodes isConstVid g'.nodes.toList ∧
    (∀ nd ∈ g'.nodes.toList, IsPurePeCoreOp nd.op → nd ∈ g0Nodes) ∧
    ReshapeInputsExact4D g' ∧
    g'.inputs = g.inputs ∧ g'.outputs = g.outputs := by
  induction fuel generalizing g with
  | zero => exact ⟨hSup, hSub, hResh4D, rfl, rfl⟩
  | succ k ih =>
    unfold applyRewrites applyFirstRule
    cases hApp : ruleFuseConvAct.apply g with
    | none => exact ⟨hSup, hSub, hResh4D, rfl, rfl⟩
    | some g1 =>
      obtain ⟨hSup1, hSub1, hR1, hIn1, hOut1⟩ := ruleFuseConvAct_preserves_sup_sub hSup hSub hResh4D hApp
      obtain ⟨hSup2, hSub2, hR2, hIn2, hOut2⟩ := ih g1 hSup1 hSub1 hR1
      exact ⟨hSup2, hSub2, hR2, hIn2.trans hIn1, hOut2.trans hOut1⟩

private theorem fuseConvActCore_preserves_sup_sub {isConstVid : ValueId → Prop}
    (g : SSAGraph CoreOp)
    (hSup : SupportedCoreNodes isConstVid g.nodes.toList)
    (hResh4D : ReshapeInputsExact4D g) :
    let g1 := (fuseConvActCore g).1
    SupportedCoreNodes isConstVid g1.nodes.toList ∧
    (∀ nd ∈ g1.nodes.toList, IsPurePeCoreOp nd.op → nd ∈ g.nodes.toList) ∧
    ReshapeInputsExact4D g1 ∧
    g1.inputs = g.inputs ∧ g1.outputs = g.outputs := by
  dsimp only
  rw [fuseConvActCore_fst g]
  obtain ⟨hSupR, hSubR, hReshR, hInR, hOutR⟩ :=
    applyRewrites_fuseConvAct_preserves_sup_sub (g0Nodes := g.nodes.toList)
      (g.nodes.size + 1) g hSup (fun _ h _ => h) hResh4D
  have hDceSub : ∀ nd ∈ (dce (applyRewrites (g.nodes.size + 1) [ruleFuseConvAct] g)).nodes.toList,
      nd ∈ (applyRewrites (g.nodes.size + 1) [ruleFuseConvAct] g).nodes.toList := fun nd hMem =>
    dceNodes_sublist _ _ nd (by simpa [dce] using hMem)
  refine ⟨fun nd hMem => hSupR nd (hDceSub nd hMem),
    fun nd hMem hPeOp => hSubR nd (hDceSub nd hMem) hPeOp, ⟨?_, ?_⟩, hInR, hOutR⟩
  · intro nd hMem c hOpR
    obtain ⟨hO, hI⟩ := hReshR.1 nd (hDceSub nd hMem) c hOpR
    refine ⟨hO, fun inId hIns => ?_⟩
    obtain ⟨hInp, hNd⟩ := hI inId hIns
    exact ⟨hInp, fun pnd hPnd outTy hOut => hNd pnd (hDceSub pnd hPnd) outTy hOut⟩
  · intro nd hMem c0 c1 h w hOpS inId hIns
    obtain ⟨hInp, hNd⟩ := hReshR.2 nd (hDceSub nd hMem) c0 c1 h w hOpS inId hIns
    exact ⟨hInp, fun pnd hPnd outTy hOut => hNd pnd (hDceSub pnd hPnd) outTy hOut⟩

private def CEnvConstInv (isConstVid : ValueId → Prop) (cEnv : CoreConstEnv) : Prop :=
  ∀ v p, lookupCoreConst cEnv v = some p → isConstVid v

private theorem lookupCoreConst_none_of_not_const {isConstVid : ValueId → Prop}
    {cEnv : CoreConstEnv} {v : ValueId}
    (hInv : CEnvConstInv isConstVid cEnv) (hNot : ¬ isConstVid v) :
    lookupCoreConst cEnv v = none := by
  cases h : lookupCoreConst cEnv v with
  | none => rfl
  | some p => exact absurd (hInv v p h) hNot

private theorem parseCoreReduceAxesLogical_hw {rank : Nat} {rc rh rw : Bool}
    (h : parseCoreReduceAxesLogical? rank #[2, 3] = some (rc, rh, rw)) :
    rc = false ∧ rh = true ∧ rw = true := by
  unfold parseCoreReduceAxesLogical? at h
  have hNe : (#[2, 3] : Array Nat).isEmpty = false := rfl
  rw [hNe] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases h4 : (rank == 4) = true
  · rw [h4] at h; simp only [↓reduceIte] at h
    have hP : parseCoreReduceAxes? #[2, 3] = some (false, true, true) := by decide
    rw [hP] at h; cases h; exact ⟨rfl, rfl, rfl⟩
  · have h4F : (rank == 4) = false := Bool.eq_false_iff.mpr h4
    rw [h4F] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases h3 : (rank == 3) = true
    · rw [h3] at h
      have hA3 : (#[2, 3] : Array Nat).all (· == 2) = false :=
        Bool.eq_false_iff.mpr fun hall => by
          have := (Array.all_eq_true.mp hall) 1 (by decide)
          simp at this
      simp only [↓reduceIte, hA3, Bool.false_eq_true] at h
      cases h
    · have h3F : (rank == 3) = false := Bool.eq_false_iff.mpr h3
      rw [h3F] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : (rank == 2) = true
      · rw [h2] at h
        have hA2 : (#[2, 3] : Array Nat).all (· == 1) = false :=
          Bool.eq_false_iff.mpr fun hall => by
            have := (Array.all_eq_true.mp hall) 0 (by decide)
            simp at this
        simp only [↓reduceIte, hA2, Bool.false_eq_true] at h
        cases h
      · have h2F : (rank == 2) = false := Bool.eq_false_iff.mpr h2
        rw [h2F] at h; cases h

private theorem dagInputLogicalShapeEnv_matches
    {inps : List (ValueId × String × TensorType)}
    {dagInps : List DagAneInput} {shapes : List (List Nat)}
    (h : extractDagInputsLogical inps = some (dagInps, shapes)) :
    ∀ v logSh d, lookupLogicalShape (dagInputLogicalShapeEnv dagInps shapes) v = some (logSh, d) →
      logicalToDims? logSh = some d ∧
      ∃ inp ∈ inps, inp.1 = v ∧ inp.2.2.shape.toList = logSh := by
  induction inps generalizing dagInps shapes with
  | nil =>
    unfold extractDagInputsLogical at h; cases h
    intro v logSh d hLu; cases hLu
  | cons inp rest ih =>
    rcases inp with ⟨vid, nm, ty⟩
    unfold extractDagInputsLogical at h
    split at h
    · cases h
    · cases hL : logicalToDims? ty.shape.toList with
      | none => rw [hL] at h; cases h
      | some d0 =>
        rw [hL] at h
        cases hR : extractDagInputsLogical rest with
        | none => rw [hR] at h; cases h
        | some pr =>
          rcases pr with ⟨dRest, sRest⟩
          rw [hR] at h; dsimp only at h
          split at h
          · cases h
          · cases h
            intro v logSh d hLu
            unfold dagInputLogicalShapeEnv lookupLogicalShape at hLu
            by_cases hEq : (vid == v) = true
            · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
              rcases hLu with ⟨rfl, rfl⟩
              exact ⟨hL, (vid, nm, ty), List.mem_cons_self, beq_iff_eq.mp hEq, rfl⟩
            · have hF : (vid == v) = false := Bool.eq_false_iff.mpr hEq
              rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
              obtain ⟨hD, inp', hMem', hId', hSh'⟩ := ih hR v logSh d hLu
              exact ⟨hD, inp', List.mem_cons_of_mem _ hMem', hId', hSh'⟩

private theorem aliasEnvInv_extend_env {env : CoreShapeEnv} {aEnv : CoreAliasEnv}
    {outId : ValueId} {outLog : List Nat} {outD : TensorDims}
    (hInv : AliasEnvInv env aEnv)
    (hNone : (lookupLogicalShape env outId).isNone = true) :
    AliasEnvInv ((outId, outLog, outD) :: env) aEnv := by
  have hSomeExtend : ∀ v, (lookupLogicalShape env v).isSome = true →
      (lookupLogicalShape ((outId, outLog, outD) :: env) v).isSome = true := by
    intro v hv
    unfold lookupLogicalShape
    by_cases hEq : (outId == v) = true
    · simp [hEq]
    · have hF : (outId == v) = false := Bool.eq_false_iff.mpr hEq
      simp [hF, hv]
  refine ⟨fun v hNe => hSomeExtend v (hInv.1 v hNe), fun v hv => ?_, hInv.2.2⟩
  unfold lookupLogicalShape at hv
  by_cases hEq : (outId == v) = true
  · have hVEq : outId = v := beq_iff_eq.mp hEq
    subst hVEq
    have hFix : resolveAlias aEnv outId = outId := by
      cases hEq' : (resolveAlias aEnv outId == outId) with
      | true => exact beq_iff_eq.mp hEq'
      | false =>
        have hNe : resolveAlias aEnv outId ≠ outId := fun hE => by rw [hE] at hEq'; simp at hEq'
        have hSome := hInv.1 outId hNe
        cases hL : lookupLogicalShape env outId <;> simp [hL] at hNone hSome
    rw [hFix]; unfold lookupLogicalShape; simp
  · have hF : (outId == v) = false := Bool.eq_false_iff.mpr hEq
    rw [hF] at hv; simp only [Bool.false_eq_true, ↓reduceIte] at hv
    exact hSomeExtend _ (hInv.2.1 v hv)

private theorem extractCoreDagNode_of_supported {isConstVid : ValueId → Prop}
    {g : SSAGraph CoreOp}
    {env env' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {ns ns' : ValueId}
    {nd : IRNode CoreOp} {cNodes : List DagAneNode}
    (hNdMem : nd ∈ g.nodes.toList)
    (hSup : SupportedCoreNode isConstVid nd)
    (hReshape4D : ReshapeInputsExact4D g)
    (hEnvG : EnvMatchesGraph g env)
    (hAliasInv : AliasEnvInv env aEnv)
    (hAliasFwd : AliasForwardOf g.nodes.toList aEnv)
    (hCEnv : CEnvConstInv isConstVid cEnv)
    (hQNil : mat.qEnv = [])
    (h : extractCoreDagNode true env cEnv aEnv mat ns nd =
      some (cNodes, env', cEnv', aEnv', mat', ns')) :
    EnvMatchesGraph g env' ∧
    AliasEnvInv env' aEnv' ∧
    AliasForwardOf g.nodes.toList aEnv' ∧
    CEnvConstInv isConstVid cEnv' ∧
    mat'.qEnv = [] ∧
    ((cNodes = [] ∧ env' = env ∧ aEnv' = aEnv) ∨
     (cNodes = [] ∧ ∃ outId outLog outD rIn,
        env' = (outId, outLog, outD) :: env ∧
        aEnv' = (outId, rIn) :: aEnv ∧
        (lookupLogicalShape env outId).isNone = true ∧
        rIn ≠ outId) ∨
     ∃ dNd outId outLog outD,
       cNodes = [dNd] ∧
       dNd.outId = outId ∧
       env' = (outId, outLog, outD) :: env ∧
       aEnv' = aEnv ∧
       (lookupLogicalShape env outId).isNone = true ∧
       SupportedDagNode g.nodes.toList dNd) := by
  unfold extractCoreDagNode at h
  cases hOut : nd.outputs.toList with
  | nil => rw [hOut] at h; cases h
  | cons o outs =>
    cases outs with
    | cons _ _ => rw [hOut] at h; cases h
    | nil =>
      rcases o with ⟨outId, outTy⟩
      rw [hOut] at h; dsimp only at h
      have hOutArr : nd.outputs = #[(outId, outTy)] := by
        have := congrArg List.toArray hOut
        simpa using this
      cases hDup : ((lookupLogicalShape env outId).isSome || (lookupCoreConst cEnv outId).isSome ||
          (lookupCoreQuant mat.qEnv outId).isSome) with
      | true => rw [hDup] at h; cases h
      | false =>
        rw [hDup] at h
        have hOutNone : (lookupLogicalShape env outId).isNone = true := by
          simp only [Bool.or_eq_false_iff] at hDup
          cases hL : lookupLogicalShape env outId <;> simp [hL] at hDup ⊢
        have hEnvExtend : ∀ outD, logicalToDims? outTy.shape.toList = some outD →
            EnvMatchesGraph g ((outId, outTy.shape.toList, outD) :: env) := by
          intro outD hD v logSh d hLu
          unfold lookupLogicalShape at hLu
          by_cases hEq : (outId == v) = true
          · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
            rcases hLu with ⟨rfl, rfl⟩
            have hVEq : outId = v := beq_iff_eq.mp hEq
            subst hVEq
            exact ⟨hD, Or.inr ⟨nd, hNdMem, outTy, by simp [hOutArr], rfl⟩⟩
          · have hF : (outId == v) = false := Bool.eq_false_iff.mpr hEq
            rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
            exact hEnvG v logSh d hLu
        rcases hSup with ⟨neAct, _, hLut⟩ | ⟨bop, hBop, hBin, hBinNotC⟩ | ⟨bytes, hConst, hConstOut⟩ | ⟨kh, kw, sh, sw, pads, groups, hasBias, act, hAct, hConv⟩ | hRed | ⟨c, hResh⟩ | ⟨c0, c1, hSl, wSl, hC0LtC1, hSlice⟩ | hConcat
        · rw [hLut] at h; dsimp only at h
          cases hDt : (outTy.dtype != DType.fp16) with
          | true => rw [hDt] at h; cases h
          | false =>
            rw [hDt] at h
            cases hDims : logicalToDims? outTy.shape.toList with
            | none => simp [hDims] at h
            | some outD =>
              simp only [hDims, Bool.false_eq_true, ↓reduceIte] at h
              cases hIn : nd.inputs.toList with
              | nil => rw [hIn] at h; cases h
              | cons inId ins =>
                cases ins with
                | cons _ _ => rw [hIn] at h; cases h
                | nil =>
                  rw [hIn] at h; dsimp only at h
                  cases hLu : lookupLogicalShape env inId with
                  | none => rw [hLu] at h; cases h
                  | some p =>
                    rcases p with ⟨inLog, inD⟩
                    rw [hLu] at h
                    cases hExAct : extractNeActOp? neAct with
                    | none => simp [hExAct] at h
                    | some actOp =>
                      simp only [hExAct] at h
                      cases hEqSh : (inLog != outTy.shape.toList || inD != outD) with
                      | true => rw [hEqSh] at h; cases h
                      | false =>
                        rw [hEqSh] at h
                        cases h
                        exact ⟨hEnvExtend outD hDims, aliasEnvInv_extend_env hAliasInv hOutNone, hAliasFwd, hCEnv, hQNil,
                          Or.inr (Or.inr ⟨DagAneNode.unary (resolveAlias aEnv inId) outId outD (.neAct actOp),
                            outId, outTy.shape.toList, outD, rfl, rfl, rfl, rfl, hOutNone,
                            Or.inl ⟨resolveAlias aEnv inId, outId, outD, actOp, rfl⟩⟩)⟩
        · rw [hBin] at h; dsimp only at h
          cases hDt : (outTy.dtype != DType.fp16) with
          | true => rw [hDt] at h; cases h
          | false =>
            rw [hDt] at h
            cases hDims : logicalToDims? outTy.shape.toList with
            | none => simp [hDims] at h
            | some outD =>
              simp only [hDims, Bool.false_eq_true, ↓reduceIte] at h
              cases hIn : nd.inputs.toList with
              | nil => rw [hIn] at h; cases h
              | cons xId ins1 =>
                cases ins1 with
                | nil => rw [hIn] at h; cases h
                | cons zId ins2 =>
                  cases ins2 with
                  | cons _ _ => rw [hIn] at h; cases h
                  | nil =>
                    rw [hIn] at h; dsimp only at h
                    have hInArr : nd.inputs = #[xId, zId] := by
                      have := congrArg List.toArray hIn
                      simpa using this
                    obtain ⟨hXNotC, hZNotC⟩ := hBinNotC xId zId hInArr
                    have hCX : lookupCoreConst cEnv xId = none := lookupCoreConst_none_of_not_const hCEnv hXNotC
                    have hCZ : lookupCoreConst cEnv zId = none := lookupCoreConst_none_of_not_const hCEnv hZNotC
                    cases hLuX : lookupLogicalShape env xId with
                    | none =>
                      cases hLuZ : lookupLogicalShape env zId with
                      | none => simp [hLuX, hLuZ] at h
                      | some _ => simp [hLuX, hLuZ, hCX] at h
                    | some pX =>
                      cases hLuZ : lookupLogicalShape env zId with
                      | none => simp [hLuX, hLuZ, hCZ] at h
                      | some pZ =>
                        rcases pX with ⟨xLog, xD⟩
                        rcases pZ with ⟨zLog, zD⟩
                        simp only [hLuX, hLuZ] at h
                        split at h
                        · cases h
                        · rcases hBop with rfl | rfl <;> (
                            simp only [coreBinaryToPeBinOp?] at h
                            cases h
                            exact ⟨hEnvExtend outD hDims, aliasEnvInv_extend_env hAliasInv hOutNone, hAliasFwd, hCEnv, hQNil,
                              Or.inr (Or.inr ⟨DagAneNode.binary (resolveAlias aEnv xId) (resolveAlias aEnv zId) outId xD zD outD _ false,
                                outId, outTy.shape.toList, outD, rfl, rfl, rfl, rfl, hOutNone,
                                Or.inr (Or.inr (Or.inl ⟨resolveAlias aEnv xId, resolveAlias aEnv zId, xId, zId, outId, xD, zD, outD, _, _,
                                  by simp [IsSupportedPeBin], rfl, rfl,
                                  fun P hP => ⟨hAliasFwd xId P hP, hAliasFwd zId P hP⟩,
                                  nd, hNdMem, hBin, hInArr, outTy, hOutArr⟩))⟩)⟩)
        · rw [hConst] at h; dsimp only at h
          cases hChk : (!nd.inputs.isEmpty || !outTy.hasPositiveDims) with
          | true => simp [hChk] at h
          | false =>
            simp only [hChk, Bool.false_eq_true, ↓reduceIte] at h
            cases hW : constPayloadToF16Words? (.fp16 bytes) outTy.dtype (shapeProd outTy.shape.toList) with
            | none => rw [hW] at h; cases h
            | some words =>
              rw [hW] at h; cases h
              refine ⟨hEnvG, hAliasInv, hAliasFwd, fun v p hLu => ?_, hQNil, Or.inl ⟨rfl, rfl, rfl⟩⟩
              unfold lookupCoreConst at hLu
              by_cases hEq : (outId == v) = true
              · have hVEq : outId = v := beq_iff_eq.mp hEq
                exact hVEq ▸ hConstOut outId outTy hOutArr
              · have hF : (outId == v) = false := Bool.eq_false_iff.mpr hEq
                rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
                exact hCEnv v p hLu
        · rw [hConv] at h; dsimp only at h
          cases hDt : (outTy.dtype != DType.fp16) with
          | true => simp [hDt] at h
          | false =>
            simp only [hDt, Bool.false_eq_true, ↓reduceIte] at h
            cases hDims : logicalToDims? outTy.shape.toList with
            | none => simp [hDims] at h
            | some outD =>
              simp only [hDims] at h
              split at h
              · cases h
              · rename_i xId wId bId? _hParsed
                cases hLuX : lookupLogicalShape env xId with
                | none => simp [hLuX] at h
                | some pX =>
                  rcases pX with ⟨inLog, inD⟩
                  simp only [hLuX] at h
                  cases hLuW : lookupCoreConst cEnv wId with
                  | none => simp [hLuW, hQNil, lookupCoreQuant] at h
                  | some pW =>
                    rcases pW with ⟨wShape, wWords⟩
                    have hConvActShift : ∃ cAct, extractConvAct? act = some cAct ∧ cAct.inputShift? = none := by
                      rcases hAct with rfl | rfl | ⟨lspec, desc, rfl, hEx, hDesc⟩
                      · exact ⟨.none, rfl, rfl⟩
                      · exact ⟨.relu, rfl, rfl⟩
                      · rcases hDesc with rfl | ⟨lo, hi, rfl⟩
                        · exact ⟨.lut .relu6, by simp [extractConvAct?, hEx], rfl⟩
                        · exact ⟨.lut (.clip lo hi), by simp [extractConvAct?, hEx], rfl⟩
                    obtain ⟨cAct, hCAct, hShiftNone⟩ := hConvActShift
                    simp only [hLuW, hCAct] at h
                    cases hPair : convShapePairOk inLog outTy.shape.toList kh kw sh sw pads groups with
                    | false => simp [hPair] at h
                    | true =>
                      simp only [hPair, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                      cases hGeom : checkCoreConvGeom? inD outD kh kw sh sw pads groups with
                      | none => simp [hGeom] at h
                      | some cg =>
                        rcases cg with ⟨pt, pl, isDw⟩
                        simp only [hGeom] at h
                        cases hWSh : (wShape != [outD.c, if isDw then 1 else inD.c, kh, kw]) with
                        | true => simp [hWSh] at h
                        | false =>
                          simp only [hWSh, Bool.false_eq_true, ↓reduceIte] at h
                          cases bId? with
                          | none =>
                            simp only [effectiveConvBias?, hShiftNone, Option.isSome_some, ↓reduceIte] at h
                            cases h
                            exact ⟨hEnvExtend outD hDims, aliasEnvInv_extend_env hAliasInv hOutNone, hAliasFwd, hCEnv, hQNil,
                              Or.inr (Or.inr ⟨
                                DagAneNode.neConv (resolveAlias aEnv xId) outId inD outD kh kw sh sw pt pl isDw wWords none cAct,
                                outId, outTy.shape.toList, outD, rfl, rfl, rfl, rfl, hOutNone,
                                Or.inr (Or.inl ⟨resolveAlias aEnv xId, outId, inD, outD, kh, kw, sh, sw, pt, pl, isDw, wWords, none, cAct, 1, 1, false, rfl⟩)⟩)⟩
                          | some bId =>
                            cases hLuB : lookupCoreConst cEnv bId with
                            | none => simp [hLuB] at h
                            | some pB =>
                              rcases pB with ⟨bShape, bWords⟩
                              simp only [hLuB] at h
                              cases hBSh : (bShape != [outD.c]) with
                              | true => simp [hBSh] at h
                              | false =>
                                simp only [hBSh, Bool.false_eq_true, ↓reduceIte,
                                  effectiveConvBias?, hShiftNone, Option.isSome_some] at h
                                cases h
                                exact ⟨hEnvExtend outD hDims, aliasEnvInv_extend_env hAliasInv hOutNone, hAliasFwd, hCEnv, hQNil,
                                  Or.inr (Or.inr ⟨
                                    DagAneNode.neConv (resolveAlias aEnv xId) outId inD outD kh kw sh sw pt pl isDw wWords (some bWords) cAct,
                                    outId, outTy.shape.toList, outD, rfl, rfl, rfl, rfl, hOutNone,
                                    Or.inr (Or.inl ⟨resolveAlias aEnv xId, outId, inD, outD, kh, kw, sh, sw, pt, pl, isDw, wWords, some bWords, cAct, 1, 1, false, rfl⟩)⟩)⟩
        · rw [hRed] at h; dsimp only at h
          cases hDt : (outTy.dtype != DType.fp16) with
          | true => simp [hDt] at h
          | false =>
            simp only [hDt, Bool.false_eq_true, ↓reduceIte] at h
            cases hDims : logicalToDims? outTy.shape.toList with
            | none => simp [hDims] at h
            | some outD =>
              simp only [hDims] at h
              cases hIn : nd.inputs.toList with
              | nil => rw [hIn] at h; cases h
              | cons inId ins =>
                cases ins with
                | cons _ _ => rw [hIn] at h; cases h
                | nil =>
                  rw [hIn] at h; dsimp only at h
                  have hInArr : nd.inputs = #[inId] := by
                    have := congrArg List.toArray hIn
                    simpa using this
                  cases hLu : lookupLogicalShape env inId with
                  | none => simp [hLu] at h
                  | some p =>
                    rcases p with ⟨inLog, inD⟩
                    simp only [hLu] at h
                    cases hAx : parseCoreReduceAxesLogical? inLog.length #[2, 3] with
                    | none => simp [hAx] at h
                    | some ax =>
                      rcases ax with ⟨rc, rh, rw'⟩
                      obtain ⟨rfl, rfl, rfl⟩ := parseCoreReduceAxesLogical_hw hAx
                      simp only [hAx, Bool.not_true, Bool.true_or, Bool.false_eq_true, ↓reduceIte] at h
                      split at h
                      · cases h
                      · split at h
                        · cases h
                        · split at h
                          · cases h
                            exact ⟨hEnvExtend outD hDims, aliasEnvInv_extend_env hAliasInv hOutNone, hAliasFwd, hCEnv, hQNil,
                              Or.inr (Or.inr ⟨
                                DagAneNode.peReduce (resolveAlias aEnv inId) outId inD outD false true _,
                                outId, outTy.shape.toList, outD, rfl, rfl, rfl, rfl, hOutNone,
                                Or.inr (Or.inr (Or.inr (Or.inl ⟨resolveAlias aEnv inId, inId, outId, inD, outD, _, rfl,
                                  fun P hP => hAliasFwd inId P hP,
                                  nd, hNdMem, hRed, hInArr, outTy, hOutArr⟩)))⟩)⟩
                          · cases h
        · rw [hResh] at h; dsimp only at h
          cases hDt : (outTy.dtype != DType.fp16) with
          | true => simp [hDt] at h
          | false =>
            simp only [hDt, Bool.false_eq_true, ↓reduceIte] at h
            cases hDims : logicalToDims? outTy.shape.toList with
            | none => simp [hDims] at h
            | some outD =>
              simp only [hDims] at h
              cases hIn : nd.inputs.toList with
              | nil => rw [hIn] at h; cases h
              | cons inId ins =>
                cases ins with
                | cons _ _ => rw [hIn] at h; cases h
                | nil =>
                  rw [hIn] at h; dsimp only at h
                  have hInArr : nd.inputs = #[inId] := by
                    have := congrArg List.toArray hIn
                    simpa using this
                  cases hLu : lookupLogicalShape env inId with
                  | none => simp [hLu] at h
                  | some p =>
                    rcases p with ⟨inLog, inDims⟩
                    simp only [hLu] at h
                    obtain ⟨hOutSh, hInProps⟩ := hReshape4D.1 nd hNdMem c hResh
                    have hOut2 : outTy.shape.toList = [1, c] := hOutSh outId outTy hOutArr
                    obtain ⟨hInLogD, hInSrc⟩ := hEnvG inId inLog inDims hLu
                    have hInLog4 : inLog = [1, c, 1, 1] := by
                      obtain ⟨hInInp, hInNd⟩ := hInProps inId hInArr
                      rcases hInSrc with ⟨inp, hM, hId, hSh⟩ | ⟨pnd, hM, oTy, hOM, hSh⟩
                      · rw [← hSh]; exact hInInp inp hM hId
                      · rw [← hSh]; exact hInNd pnd hM oTy hOM
                    have hDimsEq : outD = inDims := by
                      rw [hOut2] at hDims
                      rw [hInLog4] at hInLogD
                      unfold logicalToDims? at hDims hInLogD
                      by_cases hcPos : c > 0
                      · simp [hcPos] at hDims hInLogD
                        rw [← hDims, ← hInLogD]
                      · simp [hcPos] at hDims
                    have hBeq : (outD == inDims) = true := by
                      rw [hDimsEq]
                      rcases inDims with ⟨cc, hh, ww⟩
                      simp [BEq.beq, instBEqTensorDims.beq]
                    split at h
                    · cases h
                      let rIn := resolveAlias aEnv inId
                      have hInSome : (lookupLogicalShape env inId).isSome = true := by simp [hLu]
                      have hRInSome : (lookupLogicalShape env rIn).isSome = true := hAliasInv.2.1 inId hInSome
                      have hRInNe : rIn ≠ outId := by
                        intro hEq
                        rw [hEq] at hRInSome
                        cases hL : lookupLogicalShape env outId <;> simp [hL] at hOutNone hRInSome
                      have hAliasInv' : AliasEnvInv ((outId, outTy.shape.toList, outD) :: env) ((outId, rIn) :: aEnv) := by
                        have hSomeExtend : ∀ v, (lookupLogicalShape env v).isSome = true →
                            (lookupLogicalShape ((outId, outTy.shape.toList, outD) :: env) v).isSome = true := by
                          intro v hv
                          unfold lookupLogicalShape
                          by_cases hEq : (outId == v) = true
                          · simp [hEq]
                          · have hF : (outId == v) = false := Bool.eq_false_iff.mpr hEq
                            simp [hF, hv]
                        refine ⟨fun v hNe => ?_, fun v hv => ?_, fun v => ?_⟩
                        · unfold resolveAlias at hNe
                          by_cases hEq : (outId == v) = true
                          · have hV : outId = v := beq_iff_eq.mp hEq
                            subst hV; unfold lookupLogicalShape; simp
                          · have hF : (outId == v) = false := Bool.eq_false_iff.mpr hEq
                            rw [hF] at hNe; simp only [Bool.false_eq_true, ↓reduceIte] at hNe
                            exact hSomeExtend v (hAliasInv.1 v hNe)
                        · unfold resolveAlias
                          by_cases hEq : (outId == v) = true
                          · simp only [hEq, ↓reduceIte]
                            exact hSomeExtend rIn hRInSome
                          · have hF : (outId == v) = false := Bool.eq_false_iff.mpr hEq
                            simp only [hF, Bool.false_eq_true, ↓reduceIte]
                            unfold lookupLogicalShape at hv
                            rw [hF] at hv; simp only [Bool.false_eq_true, ↓reduceIte] at hv
                            exact hSomeExtend _ (hAliasInv.2.1 v hv)
                        · have hStep1 : ∀ x, resolveAlias ((outId, rIn) :: aEnv) x =
                              if (outId == x) = true then rIn else resolveAlias aEnv x := fun _ => rfl
                          rw [hStep1 v]
                          by_cases hEq : (outId == v) = true
                          · simp only [hEq, ↓reduceIte]
                            rw [hStep1 rIn]
                            have hNeR : (outId == rIn) = false := beq_false_of_ne hRInNe.symm
                            simp only [hNeR, Bool.false_eq_true, ↓reduceIte]
                            exact hAliasInv.2.2 inId
                          · have hF : (outId == v) = false := Bool.eq_false_iff.mpr hEq
                            simp only [hF, Bool.false_eq_true, ↓reduceIte]
                            rw [hStep1 (resolveAlias aEnv v)]
                            have hRAvNe : outId ≠ resolveAlias aEnv v := by
                              intro hEqRA
                              have hVNe : v ≠ outId := fun hV => by rw [hV] at hF; simp at hF
                              have hChanged : resolveAlias aEnv v ≠ v := by rw [← hEqRA]; exact hVNe.symm
                              have hSomeV := hAliasInv.1 v hChanged
                              have hSomeRA := hAliasInv.2.1 v hSomeV
                              rw [← hEqRA] at hSomeRA
                              cases hL : lookupLogicalShape env outId <;> simp [hL] at hOutNone hSomeRA
                            have hNeRA : (outId == resolveAlias aEnv v) = false := beq_false_of_ne hRAvNe
                            simp only [hNeRA, Bool.false_eq_true, ↓reduceIte]
                            exact hAliasInv.2.2 v
                      have hAliasFwd' : AliasForwardOf g.nodes.toList ((outId, rIn) :: aEnv) := by
                        intro v P hP hPR
                        unfold resolveAlias at hPR
                        by_cases hEq : (outId == v) = true
                        · rw [hEq] at hPR; simp only [↓reduceIte] at hPR
                          have hV : outId = v := beq_iff_eq.mp hEq
                          subst hV
                          have hPIn : P inId := hAliasFwd inId P hP hPR
                          exact hP nd hNdMem c hResh inId outId outTy hInArr hOutArr hPIn
                        · have hF : (outId == v) = false := Bool.eq_false_iff.mpr hEq
                          rw [hF] at hPR; simp only [Bool.false_eq_true, ↓reduceIte] at hPR
                          exact hAliasFwd v P hP hPR
                      exact ⟨hEnvExtend outD hDims, hAliasInv', hAliasFwd', hCEnv, hQNil,
                        Or.inr (Or.inl ⟨rfl, outId, outTy.shape.toList, outD, rIn, rfl, rfl, hOutNone, hRInNe⟩)⟩
                    · cases h
        · -- `.slice #[0, c0, 0, 0] #[1, c1, hSl, wSl] #[1, 1, 1, 1]`
          rw [hSlice] at h; dsimp only at h
          cases hDt : (outTy.dtype != DType.fp16) with
          | true => simp [hDt] at h
          | false =>
            simp only [hDt, Bool.false_eq_true, ↓reduceIte] at h
            cases hDims : logicalToDims? outTy.shape.toList with
            | none => simp [hDims] at h
            | some outD =>
              simp only [hDims] at h
              cases hIn : nd.inputs.toList with
              | nil => rw [hIn] at h; cases h
              | cons inId ins =>
                cases ins with
                | cons _ _ => rw [hIn] at h; cases h
                | nil =>
                  rw [hIn] at h; dsimp only at h
                  have hInArr : nd.inputs = #[inId] := by
                    have := congrArg List.toArray hIn; simpa using this
                  cases hLu : lookupLogicalShape env inId with
                  | none => simp [hLu] at h
                  | some p =>
                    rcases p with ⟨inLog, inDims⟩
                    simp only [hLu] at h
                    obtain ⟨hInLogD, hInSrc⟩ := hEnvG inId inLog inDims hLu
                    obtain ⟨cIn, hInLog4, hStrict⟩ : ∃ cIn, inLog = [1, cIn, hSl, wSl] ∧ (c0 ≠ 0 ∨ c1 ≠ cIn) := by
                      obtain ⟨hInInp, hInNd⟩ := hReshape4D.2 nd hNdMem c0 c1 hSl wSl hSlice inId hInArr
                      rcases hInSrc with ⟨inp, hM, hId, hSh⟩ | ⟨pnd, hM, oTy, hOM, hSh⟩
                      · rw [← hSh]; exact hInInp inp hM hId
                      · rw [← hSh]; exact hInNd pnd hM oTy hOM
                    have hInDimsEq : inDims = { c := cIn, h := hSl, w := wSl } := by
                      rw [hInLog4] at hInLogD
                      unfold logicalToDims? at hInLogD
                      by_cases hPos : (cIn > 0 && hSl > 0 && wSl > 0) = true
                      · simp only [hPos, ↓reduceIte, Option.some.injEq] at hInLogD; exact hInLogD.symm
                      · have hF : (cIn > 0 && hSl > 0 && wSl > 0) = false := Bool.eq_false_iff.mpr hPos
                        simp [hF] at hInLogD
                    rw [hInLog4] at h
                    cases hOL : outTy.shape.toList with
                    | nil => rw [hOL] at h; simp at h
                    | cons b' os1 =>
                      cases b' with
                      | zero => rw [hOL] at h; simp at h
                      | succ b'' =>
                        cases b'' with
                        | succ _ => rw [hOL] at h; simp at h
                        | zero =>
                          cases os1 with
                          | nil => rw [hOL] at h; simp at h
                          | cons cO os2 =>
                            cases os2 with
                            | nil => rw [hOL] at h; simp at h
                            | cons hO os3 =>
                              cases os3 with
                              | nil => rw [hOL] at h; simp at h
                              | cons wO os4 =>
                                cases os4 with
                                | cons _ _ => rw [hOL] at h; simp at h
                                | nil =>
                                  have hOL1 : outTy.shape.toList = [1, cO, hO, wO] := hOL
                                  simp only [hOL1] at h
                                  split at h
                                  · rename_i hCond1
                                    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond1
                                    have hNotId : (c0 == 0 && 0 == 0 && 0 == 0 && c1 == inDims.c &&
                                        hSl == inDims.h && wSl == inDims.w && 1 == 1 && 1 == 1) = false := by
                                      cases hB : (c0 == 0 && 0 == 0 && 0 == 0 && c1 == inDims.c &&
                                          hSl == inDims.h && wSl == inDims.w && 1 == 1 && 1 == 1) with
                                      | false => rfl
                                      | true =>
                                        simp only [Bool.and_eq_true, beq_iff_eq, hInDimsEq] at hB
                                        rcases hStrict with hC0 | hC1
                                        · exact absurd hB.1.1.1.1.1.1.1 hC0
                                        · exact absurd hB.1.1.1.1.2 hC1
                                    rw [hNotId] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
                                    have hCeil1 : ∀ n, Tiling.ceilDiv n 1 = n := fun n => by
                                      unfold Tiling.ceilDiv; simp
                                    have hOutH : outD.h = inDims.h := by
                                      have h1 := hCond1.1.2; rw [hCeil1] at h1; rw [hInDimsEq]; simpa using h1
                                    have hOutW : outD.w = inDims.w := by
                                      have h1 := hCond1.2; rw [hInDimsEq]; simpa using h1
                                    have hOutC : outD.c = c1 - c0 := by
                                      have h1 := hCond1.1.1.2; rw [hCeil1] at h1; exact h1
                                    have hIsCSlice : (0 == 0 && 0 == 0 && outD.h == inDims.h && outD.w == inDims.w &&
                                        (if (outD.c == 1) = true then 1 else 1) == 1 &&
                                        (if (outD.h == 1) = true then 1 else 1) == 1) = true := by
                                      simp [hOutH, hOutW]
                                    rw [hIsCSlice] at h; simp only [↓reduceIte] at h
                                    cases h
                                    have hStrictOut : c0 ≠ 0 ∨ outD ≠ inDims := by
                                      by_cases hZ : c0 = 0
                                      · right
                                        intro hEqD
                                        have hC1Ne : c1 ≠ cIn := hStrict.resolve_left (fun h => h hZ)
                                        have hEqC : outD.c = inDims.c := congrArg TensorDims.c hEqD
                                        rw [hOutC, hZ, Nat.sub_zero, hInDimsEq] at hEqC
                                        exact hC1Ne hEqC
                                      · exact Or.inl hZ
                                    exact ⟨hOL1 ▸ hEnvExtend outD hDims, aliasEnvInv_extend_env hAliasInv hOutNone, hAliasFwd, hCEnv, hQNil,
                                      Or.inr (Or.inr ⟨DagAneNode.cSlice (resolveAlias aEnv inId) outId inDims outD c0,
                                        outId, [1, cO, hO, wO], outD, rfl, rfl, rfl, rfl, hOutNone,
                                        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨resolveAlias aEnv inId, outId, inDims, outD, c0, rfl, hStrictOut⟩))))⟩)⟩
                                  · cases h
        · -- `.concat 1`
          rw [hConcat] at h; dsimp only at h
          cases hDt : (outTy.dtype != DType.fp16) with
          | true => simp [hDt] at h
          | false =>
            simp only [hDt, Bool.false_eq_true, ↓reduceIte] at h
            cases hDims : logicalToDims? outTy.shape.toList with
            | none => simp [hDims] at h
            | some outD =>
              simp only [hDims] at h
              by_cases hSz : nd.inputs.size < 2
              · simp [hSz] at h
              · simp only [hSz, ↓reduceIte] at h
                cases hLuL : lookupLogicalShapeList env nd.inputs.toList with
                | none => simp [hLuL] at h
                | some inPairs =>
                  simp only [hLuL] at h
                  cases hOL : outTy.shape.toList with
                  | nil => simp [hOL] at h
                  | cons d0 ds1 =>
                    cases ds1 with
                    | nil => simp [hOL] at h
                    | cons d1 ds2 =>
                      cases ds2 with
                      | nil =>
                        cases d0 with
                        | zero => simp [hOL] at h
                        | succ d0' =>
                          cases d0' with
                          | succ _ => simp [hOL] at h
                          | zero =>
                            have hOL1 : outTy.shape.toList = [1, d1] := hOL
                            simp only [hOL1] at h
                            split at h
                            · cases h
                              exact ⟨hOL1 ▸ hEnvExtend outD hDims, aliasEnvInv_extend_env hAliasInv hOutNone, hAliasFwd, hCEnv, hQNil,
                                Or.inr (Or.inr ⟨DagAneNode.cConcat (nd.inputs.toList.map (resolveAlias aEnv)) outId (inPairs.map Prod.snd) outD,
                                  outId, [1, d1], outD, rfl, rfl, rfl, rfl, hOutNone,
                                  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨nd.inputs.toList.map (resolveAlias aEnv), outId, inPairs.map Prod.snd, outD, rfl⟩))))⟩)⟩
                            · cases h
                      | cons d2 ds3 =>
                        cases ds3 with
                        | nil =>
                          simp [hOL] at h
                        | cons d3 ds4 =>
                          cases ds4 with
                          | cons _ _ => simp [hOL] at h
                          | nil =>
                            cases d0 with
                            | zero => simp [hOL] at h
                            | succ d0' =>
                              cases d0' with
                              | succ _ => simp [hOL] at h
                              | zero =>
                                have hOL1 : outTy.shape.toList = [1, d1, d2, d3] := hOL
                                simp only [hOL1] at h
                                split at h
                                · cases h
                                · simp only [beq_self_eq_true, ↓reduceIte] at h
                                  split at h
                                  · cases h
                                    exact ⟨hOL1 ▸ hEnvExtend outD hDims, aliasEnvInv_extend_env hAliasInv hOutNone, hAliasFwd, hCEnv, hQNil,
                                      Or.inr (Or.inr ⟨DagAneNode.cConcat (nd.inputs.toList.map (resolveAlias aEnv)) outId (inPairs.map Prod.snd) outD,
                                        outId, [1, d1, d2, d3], outD, rfl, rfl, rfl, rfl, hOutNone,
                                        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨nd.inputs.toList.map (resolveAlias aEnv), outId, inPairs.map Prod.snd, outD, rfl⟩))))⟩)⟩
                                  · cases h

private theorem extractCoreDagNodes_supported {isConstVid : ValueId → Prop}
    {g : SSAGraph CoreOp}
    {env envF : CoreShapeEnv} {cEnv cEnvF : CoreConstEnv}
    {aEnv aEnvF : CoreAliasEnv} {mat matF : CoreMatState} {ns nsF : ValueId}
    {nodes : List (IRNode CoreOp)} {cNodes : List DagAneNode}
    (hSub : ∀ nd ∈ nodes, nd ∈ g.nodes.toList)
    (hSup : SupportedCoreNodes isConstVid nodes)
    (hReshape4D : ReshapeInputsExact4D g)
    (hEnvG : EnvMatchesGraph g env)
    (hAliasInv : AliasEnvInv env aEnv)
    (hAliasFwd : AliasForwardOf g.nodes.toList aEnv)
    (hCEnv : CEnvConstInv isConstVid cEnv)
    (hQNil : mat.qEnv = [])
    (h : extractCoreDagNodes true env cEnv aEnv mat ns nodes =
      some (cNodes, envF, cEnvF, aEnvF, matF, nsF)) :
    AliasEnvInv envF aEnvF ∧
    AliasForwardOf g.nodes.toList aEnvF ∧
    (∀ dNd ∈ cNodes, SupportedDagNode g.nodes.toList dNd) ∧
    (∀ v, (lookupLogicalShape env v).isSome = true →
      (lookupLogicalShape envF v).isSome = true ∧ resolveAlias aEnvF v = resolveAlias aEnv v) ∧
    (∀ w, resolveAlias aEnvF w = w →
      (lookupLogicalShape env w).isNone = true →
      (lookupLogicalShape envF w).isSome = true →
      ∃ dNd ∈ cNodes, dNd.outId = w) := by
  induction nodes generalizing env cEnv aEnv mat ns cNodes with
  | nil =>
    unfold extractCoreDagNodes at h
    cases h
    refine ⟨hAliasInv, hAliasFwd, (fun _ hm => by cases hm), (fun _ hv => ⟨hv, rfl⟩), fun w _ hNone hSome => ?_⟩
    cases hL : lookupLogicalShape envF w <;> simp [hL] at hNone hSome
  | cons nd rest ih =>
    unfold extractCoreDagNodes at h
    cases h1 : extractCoreDagNode true env cEnv aEnv mat ns nd with
    | none => simp [h1] at h
    | some r1 =>
      rcases r1 with ⟨c1, env1, cEnv1, aEnv1, mat1, ns1⟩
      simp only [h1] at h
      obtain ⟨hEnvG1, hAliasInv1, hAliasFwd1, hCEnv1, hQ1, hStep⟩ :=
        extractCoreDagNode_of_supported (hSub nd List.mem_cons_self) (hSup nd List.mem_cons_self)
          hReshape4D hEnvG hAliasInv hAliasFwd hCEnv hQNil h1
      cases h2 : extractCoreDagNodes true env1 cEnv1 aEnv1 mat1 ns1 rest with
      | none => simp [h2] at h
      | some r2 =>
        rcases r2 with ⟨cRest, envF', cEnvF', aEnvF', matF', nsF'⟩
        simp only [h2] at h
        cases h
        obtain ⟨hAliasInvF, hAliasFwdF, hSupRest, hMonoRest, hOutRest⟩ :=
          ih (fun x hx => hSub x (List.mem_cons_of_mem _ hx))
            (fun x hx => hSup x (List.mem_cons_of_mem _ hx))
            hEnvG1 hAliasInv1 hAliasFwd1 hCEnv1 hQ1 h2
        rcases hStep with ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, outId, outLog, outD, rIn, rfl, rfl, hOutNone, hRInNe⟩ |
            ⟨dNd, outId, outLog, outD, rfl, hDId, rfl, rfl, hOutNone, hDSup⟩
        · refine ⟨hAliasInvF, hAliasFwdF, by simpa using hSupRest, hMonoRest, fun w hFix hNone hSome => ?_⟩
          obtain ⟨dNd', hMem, hId⟩ := hOutRest w hFix hNone hSome
          exact ⟨dNd', by simpa using hMem, hId⟩
        · refine ⟨hAliasInvF, hAliasFwdF, by simpa using hSupRest, fun v hv => ?_, fun w hFix hNone hSome => ?_⟩
          · have hVNe : outId ≠ v := by
              intro hEq; subst hEq
              cases hL : lookupLogicalShape env outId <;> simp [hL] at hOutNone hv
            have hNeB : (outId == v) = false := beq_false_of_ne hVNe
            have hv1 : (lookupLogicalShape ((outId, outLog, outD) :: env) v).isSome = true := by
              unfold lookupLogicalShape; simp [hNeB, hv]
            obtain ⟨hSomeF, hRAF⟩ := hMonoRest v hv1
            refine ⟨hSomeF, ?_⟩
            dsimp only [resolveAlias] at hRAF
            rw [hNeB] at hRAF
            simpa using hRAF
          · have hWNe : w ≠ outId := by
              intro hEq; subst w
              have hOutSome1 : (lookupLogicalShape ((outId, outLog, outD) :: env) outId).isSome = true := by
                unfold lookupLogicalShape; simp
              have hRAF := (hMonoRest outId hOutSome1).2
              dsimp only [resolveAlias] at hRAF; simp only [beq_self_eq_true, ↓reduceIte] at hRAF
              rw [hRAF] at hFix
              exact hRInNe hFix
            have hNone1 : (lookupLogicalShape ((outId, outLog, outD) :: env) w).isNone = true := by
              unfold lookupLogicalShape
              have hNeB : (outId == w) = false := beq_false_of_ne hWNe.symm
              rw [hNeB]; exact hNone
            obtain ⟨dNd', hMem, hId⟩ := hOutRest w hFix hNone1 hSome
            exact ⟨dNd', by simpa using hMem, hId⟩
        · refine ⟨hAliasInvF, hAliasFwdF, fun x hx => ?_, fun v hv => ?_, fun w hFix hNone hSome => ?_⟩
          · rcases List.mem_append.mp hx with hL | hR
            · simp only [List.mem_singleton] at hL; subst hL; exact hDSup
            · exact hSupRest x hR
          · have hv1 : (lookupLogicalShape ((outId, outLog, outD) :: env) v).isSome = true := by
              unfold lookupLogicalShape
              by_cases hEq : (outId == v) = true
              · simp [hEq]
              · have hF : (outId == v) = false := Bool.eq_false_iff.mpr hEq
                simp [hF, hv]
            exact hMonoRest v hv1
          · by_cases hEq : outId = w
            · subst hEq; exact ⟨dNd, by simp, hDId⟩
            · have hNone1 : (lookupLogicalShape ((outId, outLog, outD) :: env) w).isNone = true := by
                unfold lookupLogicalShape
                have hNe : (outId == w) = false := beq_false_of_ne hEq
                rw [hNe]; exact hNone
              obtain ⟨dNd', hMem, hId⟩ := hOutRest w hFix hNone1 hSome
              exact ⟨dNd', List.mem_append_right _ hMem, hId⟩

private theorem resolveCoreOutputs_supported
    {gNodes : List (IRNode CoreOp)}
    {env0 envFinal : CoreShapeEnv} {aEnv : CoreAliasEnv} {cNodes : List DagAneNode}
    {nextId nextId' : ValueId} {outVids : List ValueId}
    {copyNodes : List DagAneNode} {outs : List DagAneOutput}
    (hSup : ∀ dNd ∈ cNodes, SupportedDagNode gNodes dNd)
    (h : resolveCoreOutputs env0 envFinal aEnv cNodes nextId outVids = some (copyNodes, outs, nextId')) :
    copyNodes = [] ∧
    outs.map (·.id) = outVids.map (resolveAlias aEnv) ∧
    ∀ o ∈ outs, (lookupLogicalShape env0 o.id).isNone = true ∧
      ∃ outId, o.id = resolveAlias aEnv outId ∧ (lookupLogicalShape envFinal outId).isSome = true := by
  have hNotOv : ∀ v, isOversizedTransposeProducer cNodes v = false := by
    intro v
    unfold isOversizedTransposeProducer
    rw [List.any_eq_false]
    intro nd hMem
    rcases hSup nd hMem with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl⟩ <;> simp
  induction outVids generalizing nextId copyNodes outs with
  | nil =>
    unfold resolveCoreOutputs at h; cases h
    exact ⟨rfl, rfl, fun _ hm => by cases hm⟩
  | cons outId rest ih =>
    unfold resolveCoreOutputs at h
    cases hLu : lookupLogicalShape envFinal outId with
    | none => rw [hLu] at h; cases h
    | some p =>
      rcases p with ⟨_, d⟩
      rw [hLu] at h
      dsimp only at h
      split at h
      · cases h
      · rename_i hNotIn0
        simp only [hNotOv, Bool.false_eq_true, ↓reduceIte] at h
        cases hTail : resolveCoreOutputs env0 envFinal aEnv cNodes nextId rest with
        | none => rw [hTail] at h; cases h
        | some r =>
          rcases r with ⟨cTail, oTail, nsTail⟩
          rw [hTail] at h; cases h
          obtain ⟨hCT, hMapT, hOT⟩ := ih hTail
          refine ⟨hCT, by simp [hMapT], fun o ho => ?_⟩
          rcases List.mem_cons.mp ho with rfl | hMem
          · refine ⟨?_, outId, rfl, by simp [hLu]⟩
            cases h0 : lookupLogicalShape env0 (resolveAlias aEnv outId) with
            | none => rfl
            | some _ => rw [h0] at hNotIn0; simp at hNotIn0
          · exact hOT o hMem

private def NotNeActOrConv (dNd : DagAneNode) : Prop :=
  (∀ inId outId d act, dNd ≠ DagAneNode.unary inId outId d (.neAct act)) ∧
  (∀ inId outId inD outD kh kw sy sx pt pl isDw w b? act hx vy ep,
    dNd ≠ DagAneNode.neConv inId outId inD outD kh kw sy sx pt pl isDw w b? act hx vy ep) ∧
  (∀ inId outId inD outD cStart,
    dNd ≠ DagAneNode.cSlice inId outId inD outD cStart) ∧
  (∀ inIds outId inDs outD,
    dNd ≠ DagAneNode.cConcat inIds outId inDs outD)

private theorem extractDagNode_pe_not_ne
    {sEnv sEnv' : List (ValueId × TensorDims)} {nd : IRNode AneOp} {dNd : DagAneNode}
    {peOp} {tp}
    (hOp : nd.op = AneOp.pe peOp tp)
    (hEx : extractDagNode sEnv nd = some (dNd, sEnv')) :
    NotNeActOrConv dNd := by
  have hElim : ∀ (hBad : (∃ inId outId d act, dNd = DagAneNode.unary inId outId d (.neAct act)) ∨
      (∃ inId outId inD outD kh kw sy sx pt pl isDw w b? act hx vy ep,
        dNd = DagAneNode.neConv inId outId inD outD kh kw sy sx pt pl isDw w b? act hx vy ep) ∨
      (∃ inId outId inD outD cStart, dNd = DagAneNode.cSlice inId outId inD outD cStart) ∨
      (∃ inIds outId inDs outD, dNd = DagAneNode.cConcat inIds outId inDs outD)), False := by
    intro hBad
    unfold extractDagNode at hEx
    cases hO : nd.outputs.toList with
    | nil => rw [hO] at hEx; cases hEx
    | cons o os =>
      cases os with
      | cons _ _ => rw [hO] at hEx; cases hEx
      | nil =>
        rcases o with ⟨outId', outTy⟩
        rw [hO] at hEx; dsimp only at hEx
        cases hDt : (outTy.dtype != DType.fp16) with
        | true => rw [hDt] at hEx; cases hEx
        | false =>
          rw [hDt] at hEx
          cases hSeen : (lookupShape sEnv outId').isSome with
          | true => rw [hSeen] at hEx; cases hEx
          | false =>
            rw [hSeen] at hEx
            cases hP4 : parseDims4D? outTy.shape with
            | none => rw [hP4] at hEx; cases hEx
            | some outDims =>
              rw [hP4, hOp] at hEx; dsimp only at hEx
              cases peOp with
              | unary uOp =>
                cases hI : nd.inputs.toList with
                | nil => rw [hI] at hEx; cases hEx
                | cons a as =>
                  cases as with
                  | cons _ _ => rw [hI] at hEx; cases hEx
                  | nil =>
                    rw [hI] at hEx; dsimp only at hEx
                    cases hLu : lookupShape sEnv a with
                    | none => rw [hLu] at hEx; cases hEx
                    | some inDims =>
                      rw [hLu] at hEx; dsimp only at hEx
                      cases hNe : (inDims != outDims) with
                      | true => rw [hNe] at hEx; cases hEx
                      | false =>
                        rw [hNe] at hEx
                        cases uOp with
                        | abs =>
                          cases hEx
                          rcases hBad with ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, hEq⟩ | ⟨_, _, _, _, hEq⟩ <;> cases hEq
                        | square =>
                          cases hEx
                          rcases hBad with ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, hEq⟩ | ⟨_, _, _, _, hEq⟩ <;> cases hEq
                        | chain inSc bi sc =>
                          by_cases hc : (inSc.isSome || bi.isSome || sc.isSome) = true
                          · simp only [hc, ↓reduceIte] at hEx
                            cases hEx
                            rcases hBad with ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, hEq⟩ | ⟨_, _, _, _, hEq⟩ <;> cases hEq
                          · simp [hc] at hEx
                        | binary _ _ _ _ => cases hEx
              | binary bOp rev =>
                cases hI : nd.inputs.toList with
                | nil => rw [hI] at hEx; cases hEx
                | cons a as =>
                  cases as with
                  | nil => rw [hI] at hEx; cases hEx
                  | cons b bs =>
                    cases bs with
                    | cons _ _ => rw [hI] at hEx; cases hEx
                    | nil =>
                      rw [hI] at hEx; dsimp only at hEx
                      cases hLuA : lookupShape sEnv a with
                      | none => rw [hLuA] at hEx; cases hEx
                      | some xDims =>
                        cases hLuB : lookupShape sEnv b with
                        | none => rw [hLuA, hLuB] at hEx; cases hEx
                        | some zDims =>
                          rw [hLuA, hLuB] at hEx; dsimp only at hEx
                          cases hBc : bcastCompatible xDims zDims outDims with
                          | false => simp [hBc] at hEx
                          | true =>
                            simp only [hBc, ↓reduceIte] at hEx
                            cases hEx
                            rcases hBad with ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, hEq⟩ | ⟨_, _, _, _, hEq⟩ <;> cases hEq
              | pool op kh kw sh sw pad excl =>
                cases hI : nd.inputs.toList with
                | nil => rw [hI] at hEx; cases hEx
                | cons a as =>
                  cases as with
                  | cons _ _ => rw [hI] at hEx; cases hEx
                  | nil =>
                    rw [hI] at hEx; dsimp only at hEx
                    cases hLu : lookupShape sEnv a with
                    | none => rw [hLu] at hEx; cases hEx
                    | some inDims =>
                      rw [hLu] at hEx; dsimp only at hEx
                      cases hGh : Pool.poolAxisGeom inDims.h kh sh pad true <;>
                      cases hGw : Pool.poolAxisGeom inDims.w kw sw pad false <;>
                      rw [hGh, hGw] at hEx <;> try cases hEx
                      rename_i gh gw
                      dsimp only at hEx
                      by_cases hCond :
                          (decide (1 ≤ kh) && decide (kh ≤ 5) && decide (1 ≤ kw) && decide (kw ≤ 5) &&
                            (gh.sEff == 1 || gh.sEff == 2) && (gw.sEff == 1 || gw.sEff == 2) &&
                            decide (gh.padBefore < kh) && decide (gw.padBefore < kw) &&
                            outDims.c == inDims.c && outDims.h == gh.out && outDims.w == gw.out) = true
                      · simp only [hCond, ↓reduceIte] at hEx
                        cases hEx
                        rcases hBad with ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, hEq⟩ | ⟨_, _, _, _, hEq⟩ <;> cases hEq
                      · simp [hCond] at hEx
              | reduce op axes eps =>
                cases hI : nd.inputs.toList with
                | nil => rw [hI] at hEx; cases hEx
                | cons a as =>
                  cases as with
                  | cons _ _ => rw [hI] at hEx; cases hEx
                  | nil =>
                    rw [hI] at hEx; dsimp only at hEx
                    cases hLu : lookupShape sEnv a with
                    | none => rw [hLu] at hEx; cases hEx
                    | some inDims =>
                      rw [hLu] at hEx; dsimp only at hEx
                      by_cases hCond :
                          (((!axes.isEmpty && (axes.reduceW || inDims.w == 1) &&
                            (!op.usesEps ||
                              Float16.f16IsFinite eps && !(eps &&& 32768 != 0 && eps &&& 32767 != 0)) &&
                            decide (inDims.c ≤ 65535) && decide (inDims.h ≤ 65535) &&
                            decide (inDims.w ≤ 65535) &&
                            outDims.c == if axes.reduceC = true then 1 else inDims.c) &&
                            outDims.h == if axes.reduceH = true then 1 else inDims.h) &&
                            outDims.w == 1) = true
                      · rw [ite_eq_left hCond] at hEx
                        cases hEx
                        rcases hBad with ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, hEq⟩ | ⟨_, _, _, _, hEq⟩ <;> cases hEq
                      · rw [ite_eq_right hCond] at hEx; cases hEx
  exact ⟨fun inId outId d act hEq => hElim (Or.inl ⟨inId, outId, d, act, hEq⟩),
    fun inId outId inD outD kh kw sy sx pt pl isDw w b? act hx vy ep hEq =>
      hElim (Or.inr (Or.inl ⟨inId, outId, inD, outD, kh, kw, sy, sx, pt, pl, isDw, w, b?, act, hx, vy, ep, hEq⟩)),
    fun inId outId inD outD cStart hEq =>
      hElim (Or.inr (Or.inr (Or.inl ⟨inId, outId, inD, outD, cStart, hEq⟩))),
    fun inIds outId inDs outD hEq =>
      hElim (Or.inr (Or.inr (Or.inr ⟨inIds, outId, inDs, outD, hEq⟩)))⟩

private theorem extractDagNodes_allPe_not_ne
    {sEnv sEnvF : List (ValueId × TensorDims)}
    {nodes : List (IRNode AneOp)} {dNodes : List DagAneNode}
    (hPe : ∀ nd ∈ nodes, ∃ peOp tp, nd.op = AneOp.pe peOp tp)
    (hEx : extractDagNodes sEnv nodes = some (dNodes, sEnvF)) :
    ∀ dNd ∈ dNodes, NotNeActOrConv dNd := by
  induction nodes generalizing sEnv dNodes with
  | nil =>
    unfold extractDagNodes at hEx; cases hEx
    intro _ hm; cases hm
  | cons nd rest ih =>
    unfold extractDagNodes at hEx
    cases h1 : extractDagNode sEnv nd with
    | none => rw [h1] at hEx; cases hEx
    | some p1 =>
      rcases p1 with ⟨d0, s1⟩
      rw [h1] at hEx; dsimp only at hEx
      cases h2 : extractDagNodes s1 rest with
      | none => rw [h2] at hEx; cases hEx
      | some p2 =>
        rcases p2 with ⟨dRest, sF⟩
        rw [h2] at hEx; cases hEx
        obtain ⟨peOp, tp, hOp⟩ := hPe nd List.mem_cons_self
        intro dNd hMem
        rcases List.mem_cons.mp hMem with rfl | hR
        · exact extractDagNode_pe_not_ne hOp h1
        · exact ih (fun x hx => hPe x (List.mem_cons_of_mem _ hx)) h2 dNd hR

private theorem closeIdentitySlices_supported
    {gNodes : List (IRNode CoreOp)} (cnodes : List DagAneNode) (rel : List (ValueId × ValueId))
    (hSup : ∀ cNd ∈ cnodes, SupportedDagNode gNodes cNd) :
    closeIdentitySlices cnodes rel = rel := by
  induction cnodes generalizing rel with
  | nil => rfl
  | cons cNd rest ih =>
    rcases hSup cNd List.mem_cons_self with
      ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, _, _, rfl, _⟩ |
      ⟨cIn, cOut, cInD, cOutD, cStart, rfl, hStrict⟩ | ⟨_, _, _, _, rfl⟩
    · exact ih rel (fun x hx => hSup x (List.mem_cons_of_mem _ hx))
    · exact ih rel (fun x hx => hSup x (List.mem_cons_of_mem _ hx))
    · exact ih rel (fun x hx => hSup x (List.mem_cons_of_mem _ hx))
    · exact ih rel (fun x hx => hSup x (List.mem_cons_of_mem _ hx))
    · unfold closeIdentitySlices
      have hNotId : (cStart == 0 && cOutD == cInD) = false := by
        cases hB : (cStart == 0 && cOutD == cInD) with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true] at hB
          rcases hStrict with hC0 | hD
          · exact absurd (beq_iff_eq.mp hB.1) hC0
          · have h2 := hB.2
            cases cOutD; cases cInD
            simp only [BEq.beq, instBEqTensorDims.beq, Bool.and_eq_true, decide_eq_true_eq] at h2
            rcases h2 with ⟨rfl, rfl, rfl⟩
            exact False.elim (hD rfl)
      simp only [hNotId, Bool.false_eq_true, ↓reduceIte]
      exact ih rel (fun x hx => hSup x (List.mem_cons_of_mem _ hx))
    · exact ih rel (fun x hx => hSup x (List.mem_cons_of_mem _ hx))

private theorem matchInputs_mem_right
    {aInps cInps : List DagAneInput} {rel : List (ValueId × ValueId)}
    (h : matchInputs aInps cInps = .ok rel) :
    ∀ p ∈ rel, p.2 ∈ cInps.map (·.id) := by
  induction aInps generalizing cInps rel with
  | nil =>
    cases cInps with
    | nil => unfold matchInputs at h; cases h; intro _ hm; cases hm
    | cons _ _ => unfold matchInputs at h; cases h
  | cons a as ih =>
    cases cInps with
    | nil => unfold matchInputs at h; cases h
    | cons c cs =>
      unfold matchInputs at h
      split at h
      · cases h
      · obtain ⟨rest, hRest, hOk⟩ := except_bind_ok h
        cases hOk
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hMem
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hRest p hMem)

private theorem extractDagInputsLogical_ids
    {inps : List (ValueId × String × TensorType)}
    {dagInps : List DagAneInput} {shapes : List (List Nat)}
    (h : extractDagInputsLogical inps = some (dagInps, shapes)) :
    dagInps.map (·.id) = inps.map (·.1) := by
  induction inps generalizing dagInps shapes with
  | nil => unfold extractDagInputsLogical at h; cases h; rfl
  | cons inp rest ih =>
    rcases inp with ⟨vid, nm, ty⟩
    unfold extractDagInputsLogical at h
    split at h
    · cases h
    · cases hL : logicalToDims? ty.shape.toList with
      | none => rw [hL] at h; cases h
      | some d =>
        rw [hL] at h
        cases hR : extractDagInputsLogical rest with
        | none => rw [hR] at h; cases h
        | some pr =>
          rcases pr with ⟨dRest, sRest⟩
          rw [hR] at h; dsimp only at h
          split at h
          · cases h
          · cases h
            simp [ih hR]

private theorem validateDagNodes_preserves_subP
    {g0Nodes : List (IRNode CoreOp)} {P : ValueId → Prop}
    (cnodes : List DagAneNode)
    (hCSup : ∀ cNd ∈ cnodes, SupportedDagNode g0Nodes cNd)
    (hSubP : ∀ nd ∈ g0Nodes, ∀ bop, IsSupportedPeBin bop → nd.op = .elemBinary bop →
      ∀ x z out outTy, nd.inputs = #[x, z] → nd.outputs = #[(out, outTy)] →
      P x → P z → P out)
    (hRedP : ∀ nd ∈ g0Nodes, nd.op = .reduce .mean #[2, 3] true 0 →
      ∀ x out outTy, nd.inputs = #[x] → nd.outputs = #[(out, outTy)] →
      P x → P out)
    (hReshapeP : ReshapePreserves P g0Nodes)
    (aNodes : List DagAneNode)
    (hANotNe : ∀ aNd ∈ aNodes, NotNeActOrConv aNd)
    (rel relF : List (ValueId × ValueId))
    (hRelP : ∀ p ∈ rel, P p.2)
    (hVal : validateDagNodes cnodes rel aNodes = .ok relF) :
    ∀ p ∈ relF, P p.2 := by
  induction aNodes generalizing rel with
  | nil =>
    unfold validateDagNodes at hVal; cases hVal; exact hRelP
  | cons aNd rest ih =>
    unfold validateDagNodes at hVal
    obtain ⟨cOutIds, hFind, hRest⟩ := except_bind_ok hVal
    dsimp only at hRest
    rw [closeIdentitySlices_supported cnodes _ hCSup] at hRest
    have hNewP : ∀ cOut ∈ cOutIds, P cOut := by
      have hFilterEmpty : ∀ p : DagAneNode → Bool,
          (∀ cNd ∈ cnodes, p cNd = false) → cnodes.filter p = [] := fun p hp =>
        List.filter_eq_nil_iff.mpr fun cNd hc => by simp [hp cNd hc]
      unfold findMatchingCoreNodes at hFind
      cases aNd with
      | unary aIn aOut aD aOp =>
        dsimp only at hFind
        split at hFind
        · cases hFind
        · cases hFind
          intro cOut hcOut
          rw [List.mem_map] at hcOut
          rcases hcOut with ⟨cNd, hMemFilt, _⟩
          obtain ⟨hMemC, hPred⟩ := List.mem_filter.mp hMemFilt
          rcases hCSup cNd hMemC with
            ⟨cIn, cOut', cD, cAct, rfl⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ |
            ⟨_, _, _, _, _, _, rfl, _⟩ |
            ⟨_, _, _, _, _, rfl, _⟩ |
            ⟨_, _, _, _, rfl⟩
          · unfold matchesCoreUnary at hPred
            simp only [Bool.and_eq_true] at hPred
            have hB := hPred.2
            cases aOp with
            | neAct act => exact False.elim ((hANotNe _ List.mem_cons_self).1 aIn aOut aD act rfl)
            | _ => cases hB
          · simp [matchesCoreUnary] at hPred
          · simp [matchesCoreUnary] at hPred
          · simp [matchesCoreUnary] at hPred
          · simp [matchesCoreUnary] at hPred
          · simp [matchesCoreUnary] at hPred
      | neConv aIn aOut aInD aOutD aKh aKw aSy aSx aPt aPl aIsDw aW aB? aAct aHx aVy aEp =>
        exact False.elim ((hANotNe _ List.mem_cons_self).2.1
          aIn aOut aInD aOutD aKh aKw aSy aSx aPt aPl aIsDw aW aB? aAct aHx aVy aEp rfl)
      | cSlice aIn aOut aInD aOutD aCStart =>
        exact False.elim ((hANotNe _ List.mem_cons_self).2.2.1 aIn aOut aInD aOutD aCStart rfl)
      | cConcat aInIds aOut aInDs aOutD =>
        exact False.elim ((hANotNe _ List.mem_cons_self).2.2.2 aInIds aOut aInDs aOutD rfl)
      | binary aX aZ aOut aXD aZD aOutD aOp aRev =>
        dsimp only at hFind
        split at hFind
        · cases hFind
        · split at hFind
          · cases hFind
          · cases hFind
            intro cOut hcOut
            rw [List.mem_map] at hcOut
            rcases hcOut with ⟨cNd, hMemFilt, hOutEq⟩
            obtain ⟨hMemC, hPred⟩ := List.mem_filter.mp hMemFilt
            rcases hCSup cNd hMemC with
              ⟨_, _, _, _, rfl⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ |
              ⟨cX, cZ, origX, origZ, cOut', cXD, cZD, cOutD, bop, peOp, hBop, _, rfl, hAliasFn, nd, hNdMem, hNdOp, hNdIn, outTy, hNdOut⟩ |
              ⟨_, _, _, _, _, _, rfl, _⟩ |
              ⟨_, _, _, _, _, rfl, _⟩ |
              ⟨_, _, _, _, rfl⟩
            · simp [matchesCoreBinary] at hPred
            · simp [matchesCoreBinary] at hPred
            · simp only [DagAneNode.outId] at hOutEq
              subst hOutEq
              unfold matchesCoreBinary at hPred
              simp only [Bool.and_eq_true] at hPred
              have hRelX : isRelated rel aX cX = true := hPred.1.1.1.1.1.2
              have hRelZ : isRelated rel aZ cZ = true := hPred.1.1.1.1.2
              obtain ⟨px, hPxMem, hPxEq⟩ := List.any_eq_true.mp hRelX
              obtain ⟨pz, hPzMem, hPzEq⟩ := List.any_eq_true.mp hRelZ
              simp only [Bool.and_eq_true, beq_iff_eq] at hPxEq hPzEq
              have hPX : P cX := hPxEq.2 ▸ hRelP px hPxMem
              have hPZ : P cZ := hPzEq.2 ▸ hRelP pz hPzMem
              obtain ⟨hFX, hFZ⟩ := hAliasFn P hReshapeP
              exact hSubP nd hNdMem bop hBop hNdOp origX origZ cOut' outTy hNdIn hNdOut (hFX hPX) (hFZ hPZ)
            · simp [matchesCoreBinary] at hPred
            · simp [matchesCoreBinary] at hPred
            · simp [matchesCoreBinary] at hPred
      | peReduce aIn aOut aInD aOutD aRc aRh aKind =>
        dsimp only at hFind
        split at hFind
        · cases hFind
        · cases hFind
          intro cOut hcOut
          rw [List.mem_map] at hcOut
          rcases hcOut with ⟨cNd, hMemFilt, hOutEq⟩
          obtain ⟨hMemC, hPred⟩ := List.mem_filter.mp hMemFilt
          rcases hCSup cNd hMemC with
            ⟨_, _, _, _, rfl⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ |
            ⟨cIn, origIn, cOut', cInD, cOutD, cKind, rfl, hAliasFn, nd, hNdMem, hNdOp, hNdIn, outTy, hNdOut⟩ |
            ⟨_, _, _, _, _, rfl, _⟩ |
            ⟨_, _, _, _, rfl⟩
          · simp [matchesCorePeReduce] at hPred
          · simp [matchesCorePeReduce] at hPred
          · simp [matchesCorePeReduce] at hPred
          · simp only [DagAneNode.outId] at hOutEq
            subst hOutEq
            unfold matchesCorePeReduce at hPred
            simp only [Bool.and_eq_true] at hPred
            have hRelIn : isRelated rel aIn cIn = true := hPred.1.1.1.1.1
            obtain ⟨px, hPxMem, hPxEq⟩ := List.any_eq_true.mp hRelIn
            simp only [Bool.and_eq_true, beq_iff_eq] at hPxEq
            have hPX : P cIn := hPxEq.2 ▸ hRelP px hPxMem
            exact hRedP nd hNdMem hNdOp origIn cOut' outTy hNdIn hNdOut (hAliasFn P hReshapeP hPX)
          · simp [matchesCorePeReduce] at hPred
          · simp [matchesCorePeReduce] at hPred
      | _ =>
        dsimp only at hFind
        rw [hFilterEmpty _ (fun cNd hc => by
          rcases hCSup cNd hc with
            ⟨_, _, _, _, rfl⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ |
            ⟨_, _, _, _, _, _, rfl, _⟩ |
            ⟨_, _, _, _, _, rfl, _⟩ |
            ⟨_, _, _, _, rfl⟩ <;> rfl)] at hFind
        cases hFind
    apply ih (fun x hx => hANotNe x (List.mem_cons_of_mem _ hx)) _ _ hRest
    intro p hp
    rcases List.mem_append.mp hp with hNew | hOld
    · rw [List.mem_map] at hNew
      rcases hNew with ⟨cOut, hcMem, rfl⟩
      exact hNewP cOut hcMem
    · exact hRelP p hOld

private theorem checkOutputsRelated_mem
    {rel : List (ValueId × ValueId)} {idx : Nat}
    {aOuts cOuts : List DagAneOutput}
    (h : checkOutputsRelated rel idx aOuts cOuts = .ok ()) :
    ∀ cOut ∈ cOuts, ∃ aId, (aId, cOut.id) ∈ rel := by
  induction aOuts generalizing idx cOuts with
  | nil =>
    cases cOuts with
    | nil => intro _ hm; cases hm
    | cons _ _ => unfold checkOutputsRelated at h; cases h
  | cons a as ih =>
    cases cOuts with
    | nil => unfold checkOutputsRelated at h; cases h
    | cons c cs =>
      unfold checkOutputsRelated at h
      split at h
      · cases h
      · rename_i hNotRel
        split at h
        · cases h
        · intro cOut hcOut
          rcases List.mem_cons.mp hcOut with rfl | hRest
          · have hRel : isRelated rel a.id cOut.id = true := by
              cases hr : isRelated rel a.id cOut.id
              · rw [hr] at hNotRel; exact absurd rfl hNotRel
              · rfl
            obtain ⟨p, hpMem, hpEq⟩ := List.any_eq_true.mp hRel
            simp only [Bool.and_eq_true, beq_iff_eq] at hpEq
            exact ⟨p.1, by rcases p with ⟨p1, p2⟩; dsimp only at hpEq; rw [← hpEq.2]; exact hpMem⟩
          · exact ih h cOut hRest

private theorem validateCoreToAne_noNeNorm_outputs
    {isConstVid : ValueId → Prop}
    {g2 : SSAGraph CoreOp} {opts : LayoutSelectOptions} {aneProg : AneProgram}
    {g0Nodes : List (IRNode CoreOp)} {P : ValueId → Prop}
    (hSup : SupportedCoreNodes isConstVid g2.nodes.toList)
    (hReshape4D : ReshapeInputsExact4D g2)
    (hSubSublist : ∀ nd ∈ g2.nodes.toList, IsPurePeCoreOp nd.op → nd ∈ g0Nodes)
    (hLower : lowerCoreToAne g2 opts = .ok aneProg)
    (hNoNe : aneProgHasNeNormOp aneProg = false)
    (hInP : ∀ inp ∈ g2.inputs.toList, P inp.1)
    (hSubP : ∀ nd ∈ g0Nodes, ∀ bop, IsSupportedPeBin bop → nd.op = .elemBinary bop →
      ∀ x z out outTy, nd.inputs = #[x, z] → nd.outputs = #[(out, outTy)] →
      P x → P z → P out)
    (hRedP : ∀ nd ∈ g0Nodes, nd.op = .reduce .mean #[2, 3] true 0 →
      ∀ x out outTy, nd.inputs = #[x] → nd.outputs = #[(out, outTy)] →
      P x → P out)
    (hReshapeP : ReshapePreserves P g0Nodes) :
    ∀ outVid ∈ g2.outputs.toList, P outVid := by
  have hVal := lowerCoreToAne_validated g2 opts aneProg hLower
  unfold validateCoreToAne at hVal
  cases hCoreExt : extractMultiCoreDag? g2 with
  | none => rw [hCoreExt] at hVal; cases hVal
  | some cdesc =>
    rw [hCoreExt] at hVal
    cases hAneExt : extractMultiDagAne? aneProg with
    | none => rw [hAneExt] at hVal; cases hVal
    | some adesc =>
      rw [hAneExt] at hVal; dsimp only at hVal
      cases hNeed : (cdesc.needsInputNeNorm != adesc.needsInputNeNorm) with
      | true => rw [hNeed] at hVal; cases hVal
      | false =>
        rw [hNeed] at hVal; simp only [Bool.false_eq_true, ↓reduceIte] at hVal
        obtain ⟨rel0, hMatchIn, hVal2⟩ := except_bind_ok hVal
        obtain ⟨relF, hValNds, hChkOuts⟩ := except_bind_ok hVal2
        have hReshapeLift : ∀ Q : ValueId → Prop, ReshapePreserves Q g0Nodes → ReshapePreserves Q g2.nodes.toList := by
          intro Q hQ0 nd hMem c hOp x out outTy hIn hOut hQx
          exact hQ0 nd (hSubSublist nd hMem (Or.inr (Or.inr ⟨c, hOp⟩))) c hOp x out outTy hIn hOut hQx
        have hCoreProps :
            (∀ cIn ∈ cdesc.inputs.toList, P cIn.id) ∧
            (∀ cNd ∈ cdesc.nodes.toList, SupportedDagNode g0Nodes cNd) ∧
            ∃ aEnvF : CoreAliasEnv,
              AliasForwardOf g2.nodes.toList aEnvF ∧
              cdesc.outputs.toList.map (·.id) = g2.outputs.toList.map (resolveAlias aEnvF) := by
          unfold extractMultiCoreDag? at hCoreExt
          split at hCoreExt
          · cases hCoreExt
          · cases hIn : extractDagInputsLogical g2.inputs.toList with
            | none => simp [hIn] at hCoreExt
            | some pIn =>
              rcases pIn with ⟨inps, inShapes⟩
              cases inps with
              | nil => simp [hIn] at hCoreExt
              | cons in0 restInps =>
                cases inShapes with
                | nil => simp [hIn] at hCoreExt
                | cons sh0 restShs =>
                  simp only [hIn] at hCoreExt
                  cases hNds : extractCoreDagNodes true
                      (dagInputLogicalShapeEnv (in0 :: restInps) (sh0 :: restShs)) [] []
                      { in0Id := in0.id, in0Dims := in0.dims } (maxGraphValueId g2 + 1)
                      g2.nodes.toList with
                  | none => simp [hNds] at hCoreExt
                  | some rNds =>
                    rcases rNds with ⟨cNodes, envF, cEnvF, aEnvF, _, nsF⟩
                    simp only [hNds] at hCoreExt
                    split at hCoreExt
                    · cases hCoreExt
                    · have hEnv0G : EnvMatchesGraph g2 (dagInputLogicalShapeEnv (in0 :: restInps) (sh0 :: restShs)) := by
                        intro v logSh d hLu
                        obtain ⟨hD, inp, hMem, hId, hSh⟩ := dagInputLogicalShapeEnv_matches hIn v logSh d hLu
                        exact ⟨hD, Or.inl ⟨inp, hMem, hId, hSh⟩⟩
                      have hAlias0Inv : AliasEnvInv (dagInputLogicalShapeEnv (in0 :: restInps) (sh0 :: restShs)) [] :=
                        ⟨fun _ h => absurd rfl h, fun _ h => h, fun _ => rfl⟩
                      have hAlias0Fwd : AliasForwardOf g2.nodes.toList [] := fun _ _ _ h => h
                      obtain ⟨_, hAliasFwdF, hCSup2, _, _⟩ :=
                        extractCoreDagNodes_supported (fun _ h => h) hSup hReshape4D
                          hEnv0G hAlias0Inv hAlias0Fwd (fun _ _ h => by cases h) rfl hNds
                      have hCSup0 : ∀ cNd ∈ cNodes, SupportedDagNode g0Nodes cNd := fun cNd hc => by
                        rcases hCSup2 cNd hc with hU | hC |
                            ⟨rX, rZ, origX, origZ, oId, xD, zD, oD, bop, peOp, hBop, hPeOp, hEq, hAFn, nd, hMem, hOp, hIns, hOuts⟩ |
                            ⟨rIn, origIn, oId, inD, oD, rKind, hEq, hAFn, nd, hMem, hOp, hIns, hOuts⟩ |
                            hCSl | hCCc
                        · exact Or.inl hU
                        · exact Or.inr (Or.inl hC)
                        · exact Or.inr (Or.inr (Or.inl ⟨rX, rZ, origX, origZ, oId, xD, zD, oD, bop, peOp, hBop, hPeOp, hEq,
                            fun Q hQ => hAFn Q (hReshapeLift Q hQ),
                            nd, hSubSublist nd hMem (Or.inl ⟨bop, hBop, hOp⟩), hOp, hIns, hOuts⟩))
                        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rIn, origIn, oId, inD, oD, rKind, hEq,
                            fun Q hQ => hAFn Q (hReshapeLift Q hQ),
                            nd, hSubSublist nd hMem (Or.inr (Or.inl hOp)), hOp, hIns, hOuts⟩)))
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hCSl))))
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hCCc))))
                      cases hOuts : resolveCoreOutputs
                          (dagInputLogicalShapeEnv (in0 :: restInps) (sh0 :: restShs)) envF aEnvF
                          cNodes nsF g2.outputs.toList with
                      | none => simp [hOuts] at hCoreExt
                      | some rOuts =>
                        rcases rOuts with ⟨copyNodes, outs, _⟩
                        simp only [hOuts] at hCoreExt
                        cases hCoreExt
                        obtain ⟨hCopyNil, hOutMap, _⟩ := resolveCoreOutputs_supported hCSup0 hOuts
                        subst hCopyNil
                        have hInIds := extractDagInputsLogical_ids hIn
                        refine ⟨fun cIn hcIn => ?_, by simpa using hCSup0, aEnvF, hAliasFwdF, by simpa using hOutMap⟩
                        have hMemMap : cIn.id ∈ (in0 :: restInps).map (·.id) :=
                          List.mem_map.mpr ⟨cIn, by simpa using hcIn, rfl⟩
                        rw [hInIds, List.mem_map] at hMemMap
                        rcases hMemMap with ⟨inp, hInpMem, hIdEq⟩
                        exact hIdEq ▸ hInP inp hInpMem
        obtain ⟨hCInP, hCSup0, aEnvF, hAliasFwdF, hCOutsMap⟩ := hCoreProps
        have hAneAllPe : ∀ nd ∈ aneProg.graph.nodes.toList, ∃ peOp tp, nd.op = AneOp.pe peOp tp := by
          intro nd hMem
          have hAnyFalse : ∀ (i : Nat) (hi : i < aneProg.graph.nodes.size),
              (match (aneProg.graph.nodes[i]'hi).op with
               | .neAct _ _ _ | .neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
               | .neMatmul _ _ _ _ _ _ _ _ _ | .dmaView _ _ => true
               | .pe _ _ => false) = false := by
            intro i hi
            cases hM : (match (aneProg.graph.nodes[i]'hi).op with
                | .neAct _ _ _ | .neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                | .neMatmul _ _ _ _ _ _ _ _ _ | .dmaView _ _ => true
                | .pe _ _ => false) with
            | false => rfl
            | true =>
              have hTrue : aneProgHasNeNormOp aneProg = true := by
                unfold aneProgHasNeNormOp
                exact Array.any_eq_true.mpr ⟨i, hi, hM⟩
              rw [hTrue] at hNoNe; cases hNoNe
          obtain ⟨i, hi, hEqNd⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hMem)
          have hF := hAnyFalse i hi
          rw [hEqNd] at hF
          cases hOp : nd.op with
          | pe peOp tp => exact ⟨peOp, tp, rfl⟩
          | neAct _ _ _ => rw [hOp] at hF; cases hF
          | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hOp] at hF; cases hF
          | neMatmul _ _ _ _ _ _ _ _ _ => rw [hOp] at hF; cases hF
          | dmaView _ _ => rw [hOp] at hF; cases hF
        obtain ⟨_, fullDNodes, _, _, _, hFullNds, _, _, hFullNdsArr, _⟩ :=
          extractMultiDagAne_components hAneExt
        have hANotNe : ∀ aNd ∈ adesc.nodes.toList, NotNeActOrConv aNd := by
          have hD := extractDagNodes_allPe_not_ne hAneAllPe hFullNds
          simpa [hFullNdsArr] using hD
        have hRel0P : ∀ p ∈ rel0, P p.2 := by
          intro p hp
          have hMem := matchInputs_mem_right hMatchIn p hp
          rw [List.mem_map] at hMem
          rcases hMem with ⟨cIn, hcIn, hId⟩
          exact hId ▸ hCInP cIn hcIn
        rw [closeIdentitySlices_supported cdesc.nodes.toList rel0 hCSup0] at hValNds
        have hRelFP : ∀ p ∈ relF, P p.2 :=
          validateDagNodes_preserves_subP cdesc.nodes.toList hCSup0 hSubP hRedP hReshapeP
            adesc.nodes.toList hANotNe rel0 relF hRel0P hValNds
        intro outVid hOutMem
        have hMemRA : resolveAlias aEnvF outVid ∈ cdesc.outputs.toList.map (·.id) := by
          rw [hCOutsMap]
          exact List.mem_map.mpr ⟨outVid, hOutMem, rfl⟩
        rw [List.mem_map] at hMemRA
        rcases hMemRA with ⟨cOut, hcOutMem, hIdEq⟩
        obtain ⟨aId, hPairMem⟩ := checkOutputsRelated_mem hChkOuts cOut hcOutMem
        have hPRA : P (resolveAlias aEnvF outVid) := hIdEq ▸ hRelFP (aId, cOut.id) hPairMem
        exact hAliasFwdF outVid P (hReshapeLift P hReshapeP) hPRA

-- ============================================================================
-- 4. ONNX → CoreIR Simulation (`lowerOnnxToCore_sound`)
-- ============================================================================

private theorem lowerCoreToAne_needsInputNeNorm_eq
    (g2 : SSAGraph CoreOp) (opts : LayoutSelectOptions) (aneProg : AneProgram)
    (hCore : MultiCoreDagGraph g2) (hDag : MultiDagAneProgram aneProg)
    (hLower : lowerCoreToAne g2 opts = .ok aneProg) :
    (multiCoreDagDesc g2 hCore).needsInputNeNorm = (multiDagAneDesc aneProg hDag).needsInputNeNorm := by
  have hVal := lowerCoreToAne_validated g2 opts aneProg hLower
  unfold validateCoreToAne at hVal
  rw [extractMultiCoreDag_eq_some_desc hCore, extractMultiDagAne_eq_some_desc hDag] at hVal
  dsimp only at hVal
  cases hNe : ((multiCoreDagDesc g2 hCore).needsInputNeNorm != (multiDagAneDesc aneProg hDag).needsInputNeNorm) with
  | true => rw [hNe] at hVal; cases hVal
  | false => exact bne_eq_false_iff_eq.mp hNe

/-- Structural agreement invariant between `OnnxValEnv` and CoreIR `Env CoreQuantScalar`
    (valid on arbitrary inputs, including inputs with NaNs). -/
private def LowerEnvRel (nextVid : Nat) (mp : OnnxLowerMap)
    (envOnnx : OnnxValEnv) (envCore : Env CoreQuantScalar) : Prop :=
  (∀ name, (lookupLowerMap mp name).isSome = (onnxValEnvLookup envOnnx name).isSome) ∧
  (∀ name vid sh isC, lookupLowerMap mp name = some (vid, sh, isC) →
    vid < nextVid ∧
    ∃ (tvOnnx tvCore : TensorVal UInt16),
      onnxValEnvLookup envOnnx name = some tvOnnx ∧
      envCore vid = some (liftFp16Tensor tvCore) ∧
      tvOnnx.shape = sh ∧
      tvCore.shape = sh ∧
      (isC = false → (logicalToDims? sh).isSome = true)) ∧
  (∀ v, nextVid ≤ v → envCore v = none)

/-- Pointwise exact agreement between `envOnnx` and `envCore` at a CoreIR `ValueId`. -/
private def OnnxCoreVidEq (mp : OnnxLowerMap) (envOnnx : OnnxValEnv)
    (envCore : Env CoreQuantScalar) (vid : ValueId) : Prop :=
  ∀ name sh isC, lookupLowerMap mp name = some (vid, sh, isC) →
    ∃ tv : TensorVal UInt16,
      onnxValEnvLookup envOnnx name = some tv ∧
      envCore vid = some (liftFp16Tensor tv)

/-- Whole-environment exact agreement + non-NaN closure on non-const activations
    (used when `InputsNonNaN` holds). -/
private def AllNonNaNAndEq (mp : OnnxLowerMap) (envOnnx : OnnxValEnv)
    (envCore : Env CoreQuantScalar) : Prop :=
  ∀ name vid sh isC, lookupLowerMap mp name = some (vid, sh, isC) →
    ∃ tv : TensorVal UInt16,
      onnxValEnvLookup envOnnx name = some tv ∧
      envCore vid = some (liftFp16Tensor tv) ∧
      (isC = false → ∀ idx, isF16NaN (tv.data idx) = false)

private theorem evalNodes_append {Op Val : Type} (sem : OpSemantics Op Val)
    (env : Env Val) (ns1 ns2 : List (IRNode Op)) :
    evalNodes sem env (ns1 ++ ns2) = (evalNodes sem env ns1).bind (fun env' => evalNodes sem env' ns2) := by
  induction ns1 generalizing env with
  | nil => rfl
  | cons nd rest ih =>
    simp only [List.cons_append, evalNodes]
    cases h : evalNode sem env nd with
    | none => rfl
    | some env1 => exact ih env1

private theorem unliftFp16Tensor_liftFp16Tensor (tv : TensorVal UInt16) :
    unliftFp16Tensor? (liftFp16Tensor tv) = some tv := by
  unfold unliftFp16Tensor? liftFp16Tensor
  have hAll : isAllFp16Tensor { shape := tv.shape, data := fun i => CoreQuantScalar.fp16 (tv.data i) } = true := by
    unfold isAllFp16Tensor
    simp only [List.all_eq_true, List.mem_range]
    intro i hi
    simp [hi]
  rw [hAll]; simp

private theorem evalLutNode_coreFp16QuantSem_any
    (actSpec : Lut.NeActSpec) (actOp : NeActOpDesc) (hAct : extractNeActOp? actSpec = some actOp)
    (envCore : Env CoreQuantScalar) (inVid outVid : ValueId) (sh : List Nat) (d : TensorDims)
    (hsh : logicalToDims? sh = some d) (name : String) (tv : TensorVal UInt16)
    (hIn : envCore inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = sh) :
    let yCore : TensorVal UInt16 := tensorToTensorValLogical sh d hsh
      (fun ch r col => actOp.eval (tensorValToTensorLogical d tv (hTvSh ▸ hsh) ch r col))
    let coreNd : IRNode CoreOp := {
      name := name
      op := .lut actSpec
      inputs := #[inVid]
      outputs := #[(outVid, { shape := sh.toArray, dtype := .fp16 })]
    }
    evalNode coreFp16QuantSem envCore coreNd =
      some (Env.set envCore outVid (liftFp16Tensor yCore)) := by
  intro yCore coreNd
  have hComp : coreFp16EvalCompute (.lut actSpec) [tv] [{ shape := sh.toArray, dtype := .fp16 }] = some [yCore] := by
    dsimp only [coreFp16EvalCompute]
    have hFp : (DType.fp16 != DType.fp16) = false := rfl
    rw [hFp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i actOp' outD hAct' hOut
      have hActEq : actOp' = actOp := Option.some.inj (hAct'.symm.trans hAct)
      have hD : outD = d := Option.some.inj (hOut.symm.trans hsh)
      subst hActEq; subst hD
      simp only [hTvSh, ↓reduceDIte]
      rfl
    · rename_i hContra
      exact False.elim (hContra actOp d hAct hsh)
  unfold evalNode coreFp16QuantSem mkCoreSemantics
  dsimp only [coreNd]
  simp only [List.map_cons, List.map_nil, lookupAll, hIn]
  dsimp only [coreFp16QuantEvalCompute, unliftFp16Tensors?]
  rw [unliftFp16Tensor_liftFp16Tensor]
  dsimp only
  rw [hComp]
  dsimp only [Option.map_some, List.map_cons, List.map_nil]
  change (if shapesMatch [(outVid, { shape := sh.toArray, dtype := .fp16 })] [liftFp16Tensor yCore] = true then
      some (bindOutputs envCore [(outVid, { shape := sh.toArray, dtype := .fp16 })] [liftFp16Tensor yCore])
    else none) = some (Env.set envCore outVid (liftFp16Tensor yCore))
  have hSm : shapesMatch [(outVid, { shape := sh.toArray, dtype := .fp16 })] [liftFp16Tensor yCore] = true := by
    unfold shapesMatch
    change ((sh == sh) && true) = true
    rw [beq_self_eq_true]; rfl
  rw [hSm]
  rfl

private theorem evalCoreBinaryVal_pe_exists
    (bop : ElemBinaryOp) (hBop : IsSupportedPeBin bop)
    (lhs rhs : TensorVal UInt16) (outSh : List Nat) (outD lhsD rhsD : TensorDims)
    (hOutD : logicalToDims? outSh = some outD)
    (hAlignL : alignToLogical? lhs.shape outSh = some lhsD)
    (hAlignR : alignToLogical? rhs.shape outSh = some rhsD)
    (hRank : max lhs.shape.length rhs.shape.length = outSh.length)
    (hBc : bcastCompatible lhsD rhsD outD = true) :
    ∃ y : TensorVal UInt16,
      evalCoreBinaryVal bop lhs rhs { shape := outSh.toArray, dtype := .fp16 } = some [y] ∧
      y.shape = outSh ∧
      ∀ idx, isF16NaN (y.data idx) = false := by
  have hLPos := alignToLogical_pos hAlignL
  have hRPos := alignToLogical_pos hAlignR
  obtain ⟨hOutBcast, hBxL, hBxR⟩ := bcastCompatible_props hLPos hRPos hBc
  have hProdL := shapeProd_of_alignToLogical hAlignL
  have hProdR := shapeProd_of_alignToLogical hAlignR
  have hRankB : (max lhs.shape.length rhs.shape.length != outSh.length) = false := by
    simp [hRank]
  let peOp : BinaryOp := match bop with | .sub => .sub | _ => .add
  rcases hBop with rfl | rfl <;> (
    let outT : Tensor UInt16 outD := fun ch r col =>
      peF16Binary peOp
        ((tensorValToTensorAligned lhsD lhs hProdL).bget hBxL ch r col)
        ((tensorValToTensorAligned rhsD rhs hProdR).bget hBxR ch r col)
    let y : TensorVal UInt16 := tensorToTensorValLogical outSh outD hOutD outT
    refine ⟨y, ?_, rfl, fun idx => isF16NaN_peF16Binary peOp _ _⟩
    unfold evalCoreBinaryVal
    have hFp : (DType.fp16 != DType.fp16) = false := rfl
    simp only [hFp, Bool.false_eq_true, ↓reduceIte, List.toList_toArray, hRankB]
    split
    · rename_i hN; rw [hOutD] at hN; cases hN
    · rename_i outD' hOutD'
      have hEqD : outD' = outD := Option.some.inj (hOutD'.symm.trans hOutD)
      rcases hEqD with rfl
      rw [hAlignL, hAlignR]
      dsimp only
      have hCond1 : shapeProd lhs.shape = lhsD.c * (lhsD.h * lhsD.w) ∧
          shapeProd rhs.shape = rhsD.c * (rhsD.h * rhsD.w) ∧
          outD' = bcastDims lhsD rhsD := ⟨hProdL, hProdR, hOutBcast⟩
      have hCond2 : BcastValid lhsD outD' ∧ BcastValid rhsD outD' := ⟨hBxL, hBxR⟩
      rw [dite_eq_left hCond1, dite_eq_left hCond2]
      rfl)

private theorem evalPeBinaryNode_coreFp16QuantSem
    (bop : ElemBinaryOp)
    (envCore : Env CoreQuantScalar) (lhsVid rhsVid outVid : ValueId)
    (outSh : List Nat) (name : String) (tvL tvR y : TensorVal UInt16)
    (hL : envCore lhsVid = some (liftFp16Tensor tvL))
    (hR : envCore rhsVid = some (liftFp16Tensor tvR))
    (hEval : evalCoreBinaryVal bop tvL tvR { shape := outSh.toArray, dtype := .fp16 } = some [y])
    (hYSh : y.shape = outSh) :
    let coreNd : IRNode CoreOp := {
      name := name
      op := .elemBinary bop
      inputs := #[lhsVid, rhsVid]
      outputs := #[(outVid, { shape := outSh.toArray, dtype := .fp16 })]
    }
    evalNode coreFp16QuantSem envCore coreNd =
      some (Env.set envCore outVid (liftFp16Tensor y)) := by
  intro coreNd
  unfold evalNode coreFp16QuantSem mkCoreSemantics
  dsimp only [coreNd]
  simp only [List.map_cons, List.map_nil, lookupAll, hL, hR]
  dsimp only [coreFp16QuantEvalCompute, unliftFp16Tensors?]
  rw [unliftFp16Tensor_liftFp16Tensor, unliftFp16Tensor_liftFp16Tensor]
  dsimp only [coreFp16EvalCompute]
  rw [hEval]
  dsimp only [Option.map_some, List.map_cons, List.map_nil]
  change (if shapesMatch [(outVid, { shape := outSh.toArray, dtype := .fp16 })] [liftFp16Tensor y] = true then
      some (bindOutputs envCore [(outVid, { shape := outSh.toArray, dtype := .fp16 })] [liftFp16Tensor y])
    else none) = some (Env.set envCore outVid (liftFp16Tensor y))
  have hSm : shapesMatch [(outVid, { shape := outSh.toArray, dtype := .fp16 })] [liftFp16Tensor y] = true := by
    unfold shapesMatch
    change ((y.shape == outSh) && true) = true
    rw [hYSh, beq_self_eq_true]; rfl
  rw [hSm]
  rfl

private theorem evalCoreReduceVal_meanHW_exists
    (x : TensorVal UInt16) (c h w : Nat)
    (hxSh : x.shape = [1, c, h, w])
    (hC : 0 < c ∧ c ≤ 65535) (hH : 0 < h ∧ h ≤ 65535) (hW : 0 < w ∧ w ≤ 65535) :
    ∃ y : TensorVal UInt16,
      evalCoreReduceVal .mean #[2, 3] true 0 x { shape := #[1, c, 1, 1], dtype := .fp16 } = some [y] ∧
      y.shape = [1, c, 1, 1] ∧
      ∀ idx, isF16NaN (y.data idx) = false := by
  have hInD : logicalToDims? x.shape = some { c := c, h := h, w := w } := by
    rw [hxSh]; unfold logicalToDims?; simp [hC.1, hH.1, hW.1]
  have hOutD : logicalToDims? [1, c, 1, 1] = some { c := c, h := 1, w := 1 } := by
    unfold logicalToDims?; simp [hC.1]
  let inD : TensorDims := { c := c, h := h, w := w }
  let outD : TensorDims := { c := c, h := 1, w := 1 }
  let rKind := peReduceKindOf .mean (1 * h * w) 0
  let outT : Tensor UInt16 outD := peReduceEvalTensor inD outD false true rKind
    (tensorValToTensorLogical inD x hInD)
  let y : TensorVal UInt16 := tensorToTensorValLogical [1, c, 1, 1] outD hOutD outT
  refine ⟨y, ?_, rfl, fun idx => isF16NaN_evalPeReduceCell _ _ _ _ _⟩
  unfold evalCoreReduceVal
  have hCond : (!true || DType.fp16 != DType.fp16) = false := rfl
  rw [hCond]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hLen : x.shape.length = 4 := by rw [hxSh]; rfl
  have hAx : parseCoreReduceAxesLogical? x.shape.length #[2, 3] = some (false, true, true) := by
    rw [hLen]; decide
  have hArr : (#[1, c, 1, 1] : Array Nat).toList = [1, c, 1, 1] := rfl
  split
  · rename_i inD' outD' rc rh rw' hIn' hOut' hAx'
    have hInEq : inD' = inD := Option.some.inj (hIn'.symm.trans hInD)
    have hOutEq : outD' = outD := Option.some.inj (hOut'.symm.trans (hArr ▸ hOutD))
    have hAxEq := Option.some.inj (hAx'.symm.trans hAx)
    rcases Prod.mk.inj hAxEq with ⟨rfl, hAx2⟩
    rcases Prod.mk.inj hAx2 with ⟨rfl, rfl⟩
    subst hInEq; subst hOutEq
    have hExp : (expectedReduceLogicalShape? x.shape false true true == some [1, c, 1, 1]) = true := by
      rw [hxSh]; simp [expectedReduceLogicalShape?]
    simp only [hExp, ↓reduceIte]
    unfold evalCoreReduceTensor?
    have hNe : (c != c || 1 != 1 || 1 != 1) = false := by simp
    have hEps : (!Pool.ReduceOp.mean.usesEps ||
        (Float16.f16IsFinite 0 && !((0 : UInt16) &&& 0x8000 != 0 && (0 : UInt16) &&& 0x7fff != 0))) = true := by
      have h0 : Float16.f16IsFinite 0 = true := by decide
      simp [h0]
    simp only [inD, outD, hC.2, hH.2, hW.2, decide_true, Bool.true_and, hNe, hEps,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  · rename_i hContra
    exact False.elim (hContra inD outD false true true hInD (hArr ▸ hOutD) hAx)

private theorem evalPeReduceNode_coreFp16QuantSem
    (envCore : Env CoreQuantScalar) (inVid outVid : ValueId)
    (outSh : List Nat) (name : String) (tvIn y : TensorVal UInt16)
    (hIn : envCore inVid = some (liftFp16Tensor tvIn))
    (hEval : evalCoreReduceVal .mean #[2, 3] true 0 tvIn { shape := outSh.toArray, dtype := .fp16 } = some [y])
    (hYSh : y.shape = outSh) :
    let coreNd : IRNode CoreOp := {
      name := name
      op := .reduce .mean #[2, 3] true 0
      inputs := #[inVid]
      outputs := #[(outVid, { shape := outSh.toArray, dtype := .fp16 })]
    }
    evalNode coreFp16QuantSem envCore coreNd =
      some (Env.set envCore outVid (liftFp16Tensor y)) := by
  intro coreNd
  unfold evalNode coreFp16QuantSem mkCoreSemantics
  dsimp only [coreNd]
  simp only [List.map_cons, List.map_nil, lookupAll, hIn]
  dsimp only [coreFp16QuantEvalCompute, unliftFp16Tensors?]
  rw [unliftFp16Tensor_liftFp16Tensor]
  dsimp only [coreFp16EvalCompute]
  rw [hEval]
  dsimp only [Option.map_some, List.map_cons, List.map_nil]
  change (if shapesMatch [(outVid, { shape := outSh.toArray, dtype := .fp16 })] [liftFp16Tensor y] = true then
      some (bindOutputs envCore [(outVid, { shape := outSh.toArray, dtype := .fp16 })] [liftFp16Tensor y])
    else none) = some (Env.set envCore outVid (liftFp16Tensor y))
  have hSm : shapesMatch [(outVid, { shape := outSh.toArray, dtype := .fp16 })] [liftFp16Tensor y] = true := by
    unfold shapesMatch
    change ((y.shape == outSh) && true) = true
    rw [hYSh, beq_self_eq_true]; rfl
  rw [hSm]
  rfl

private theorem foldl_add_shift {α : Type} (f : α → Nat) (ls : List α) (init : Nat) :
    ls.foldl (fun acc x => acc + f x) init = init + ls.foldl (fun acc x => acc + f x) 0 := by
  induction ls generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f a), ih (f a)]
    omega

private theorem evalSlice_cSlice_liftFp16
    (x : TensorVal UInt16) (c h w c0 c1 : Nat)
    (hxSh : x.shape = [1, c, h, w])
    (hHPos : 0 < h) (hWPos : 0 < w) (hLt : c0 < c1) (hLe : c1 ≤ c) :
    let dc := c1 - c0
    let sVal : TensorVal UInt16 := {
      shape := [1, dc, h, w]
      data := fun idx =>
        x.data ⟨c0 * (h * w) + idx.val, by
          have hIdx : idx.val < dc * (h * w) := by
            have := idx.isLt
            simp only [shapeProd, Nat.one_mul, Nat.mul_one] at this
            exact this
          have hXProd : shapeProd x.shape = c * (h * w) := by
            rw [hxSh]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
          rw [hXProd]
          have h1 : c0 * (h * w) + dc * (h * w) = c1 * (h * w) := by
            rw [← Nat.add_mul]; congr 1; omega
          have h2 : c1 * (h * w) ≤ c * (h * w) := Nat.mul_le_mul_right (h * w) hLe
          omega⟩
    }
    evalSlice #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1] (liftFp16Tensor x) =
      some (liftFp16Tensor sVal) := by
  intro dc sVal
  have hCPos : 0 < c := by omega
  have hDcPos : 0 < dc := by omega
  have hTSh : (liftFp16Tensor x).shape = [1, c, h, w] := hxSh
  have hValid : validSliceParams (liftFp16Tensor x).shape #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1] = true := by
    rw [hTSh]
    unfold validSliceParams
    simp [List.range_succ, hLt, hLe, hHPos, hWPos]
  have hAllPos : (liftFp16Tensor x).shape.all (· > 0) = true := by
    rw [hTSh]; simp [hCPos, hHPos, hWPos]
  have hOutSh : sliceShape (liftFp16Tensor x).shape #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1] = [1, dc, h, w] := by
    rw [hTSh]
    unfold sliceShape sliceAxisDim
    simp [List.range_succ, dc, Nat.not_le.mpr hLt, Nat.not_le.mpr hHPos, Nat.not_le.mpr hWPos]
  have hNIn : shapeProd (liftFp16Tensor x).shape = c * (h * w) := by
    rw [hTSh]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
  have hNInPos : 0 < shapeProd (liftFp16Tensor x).shape := by
    rw [hNIn]; exact Nat.mul_pos hCPos (Nat.mul_pos hHPos hWPos)
  unfold evalSlice
  simp only [hValid, hAllPos, Bool.and_self, ↓reduceIte, hNInPos, ↓reduceDIte]
  apply congrArg some
  have hShEq : sliceShape (liftFp16Tensor x).shape #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1] =
      (liftFp16Tensor sVal).shape := hOutSh
  have hMk : ∀ (sh1 sh2 : List Nat) (d1 : Fin (shapeProd sh1) → CoreQuantScalar)
      (d2 : Fin (shapeProd sh2) → CoreQuantScalar) (hS : sh1 = sh2),
      (∀ (i : Nat) (h1 : i < shapeProd sh1) (h2 : i < shapeProd sh2), d1 ⟨i, h1⟩ = d2 ⟨i, h2⟩) →
      (⟨sh1, d1⟩ : TensorVal CoreQuantScalar) = ⟨sh2, d2⟩ := by
    intro sh1 sh2 d1 d2 hS hD
    subst hS
    congr 1
    funext idx
    exact hD idx.val idx.isLt idx.isLt
  apply hMk _ _ _ _ hShEq
  intro i h1 h2
  have hiLt : i < dc * (h * w) := by
    simpa [liftFp16Tensor, sVal, shapeProd, Nat.one_mul, Nat.mul_one, Nat.mul_assoc] using h2
  have hLen4 : (liftFp16Tensor x).shape.length = 4 := by rw [hTSh]; rfl
  have hUnf : unflatten (sliceShape (liftFp16Tensor x).shape #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1]) i =
      [0, i / (h * w), (i % (h * w)) / w, (i % (h * w)) % w] := by
    rw [hOutSh]
    simp only [unflatten, shapeProd, Nat.mul_one, Nat.div_eq_of_lt hiLt, Nat.mod_eq_of_lt hiLt, Nat.div_one]
  have hFIdx :
      flatIndex (liftFp16Tensor x).shape
        ((List.range (liftFp16Tensor x).shape.length).map fun j =>
          (#[0, c0, 0, 0] : Array Nat).getD j 0 +
            (unflatten (sliceShape (liftFp16Tensor x).shape #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1]) i).getD j 0 *
            (#[1, 1, 1, 1] : Array Nat).getD j 0) =
      c0 * (h * w) + i := by
    rw [hLen4, hUnf, hTSh]
    have hCoords :
        ((List.range 4).map fun j =>
          (#[0, c0, 0, 0] : Array Nat).getD j 0 +
            ([0, i / (h * w), (i % (h * w)) / w, (i % (h * w)) % w] : List Nat).getD j 0 *
            (#[1, 1, 1, 1] : Array Nat).getD j 0) =
        [0, c0 + i / (h * w), (i % (h * w)) / w, (i % (h * w)) % w] := by
      simp [List.range_succ]
    rw [hCoords]
    simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    have hDivMod1 : (i / (h * w)) * (h * w) + i % (h * w) = i := by
      have := Nat.div_add_mod i (h * w); rw [Nat.mul_comm] at this; exact this
    have hDivMod2 : ((i % (h * w)) / w) * w + (i % (h * w)) % w = i % (h * w) := by
      have := Nat.div_add_mod (i % (h * w)) w; rw [Nat.mul_comm] at this; exact this
    have hAddM : (c0 + i / (h * w)) * (h * w) = c0 * (h * w) + (i / (h * w)) * (h * w) := Nat.add_mul _ _ _
    omega
  have hFLt : c0 * (h * w) + i < shapeProd (liftFp16Tensor x).shape := by
    rw [hNIn]
    have h1 : c0 * (h * w) + dc * (h * w) = c1 * (h * w) := by
      rw [← Nat.add_mul]; congr 1; omega
    have h2 : c1 * (h * w) ≤ c * (h * w) := Nat.mul_le_mul_right (h * w) hLe
    omega
  dsimp only
  split
  · rename_i hlt
    have hIdxEq : (⟨flatIndex (liftFp16Tensor x).shape
        ((List.range (liftFp16Tensor x).shape.length).map fun j =>
          (#[0, c0, 0, 0] : Array Nat).getD j 0 +
            (unflatten (sliceShape (liftFp16Tensor x).shape #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1]) i).getD j 0 *
            (#[1, 1, 1, 1] : Array Nat).getD j 0), hlt⟩ : Fin (shapeProd (liftFp16Tensor x).shape)) =
        ⟨c0 * (h * w) + i, hFLt⟩ := Fin.ext hFIdx
    rw [hIdxEq]
    rfl
  · rename_i hNlt
    exact absurd (hFIdx ▸ hFLt) hNlt

private theorem peReduceEvalTensor_meanHW_cSlice
    (dc c h w c0 : Nat) (kind : PeReduceKind)
    (tC : Tensor UInt16 { c := dc, h := h, w := w })
    (tF : Tensor UInt16 { c := c, h := h, w := w })
    (hData : ∀ (i : Nat) (hiC : i < dc) (hiF : c0 + i < c) (hh : Fin h) (xx : Fin w),
      tC ⟨i, hiC⟩ hh xx = tF ⟨c0 + i, hiF⟩ hh xx)
    (i : Nat) (hiC : i < dc) (hiF : c0 + i < c)
    (rC : Fin 1) (wC : Fin 1) :
    peReduceEvalTensor { c := dc, h := h, w := w } { c := dc, h := 1, w := 1 } false true kind tC ⟨i, hiC⟩ rC wC =
    peReduceEvalTensor { c := c, h := h, w := w } { c := c, h := 1, w := 1 } false true kind tF ⟨c0 + i, hiF⟩ rC wC := by
  simp only [peReduceEvalTensor]
  rw [(Emit.peReduceAxes_false_true dc h).1, (Emit.peReduceAxes_false_true dc h).2,
      (Emit.peReduceAxes_false_true c h).1, (Emit.peReduceAxes_false_true c h).2]
  apply congrArg (evalPeReduceCell h 1 w kind)
  funext hh dd xx
  by_cases hHxx : hh < h ∧ xx < w
  · have hC1 : i < dc ∧ hh < h ∧ xx < w := ⟨hiC, hHxx.1, hHxx.2⟩
    have hC2 : c0 + i < c ∧ hh < h ∧ xx < w := ⟨hiF, hHxx.1, hHxx.2⟩
    simp only [hC1, hC2]
    exact hData i hiC hiF ⟨hh, hHxx.1⟩ ⟨xx, hHxx.2⟩
  · have hN1 : ¬(i < dc ∧ hh < h ∧ xx < w) := fun hc => hHxx ⟨hc.2.1, hc.2.2⟩
    have hN2 : ¬(c0 + i < c ∧ hh < h ∧ xx < w) := fun hc => hHxx ⟨hc.2.1, hc.2.2⟩
    simp only [hN1, hN2, ↓reduceDIte]

private theorem evalCoreReduceVal_meanHW_cSlice
    (x sVal yFull : TensorVal UInt16) (c h w c0 c1 : Nat)
    (hxSh : x.shape = [1, c, h, w])
    (hC : 0 < c ∧ c ≤ 65535) (hH : 0 < h ∧ h ≤ 65535) (hW : 0 < w ∧ w ≤ 65535)
    (hLt : c0 < c1) (hLe : c1 ≤ c)
    (hsSh : sVal.shape = [1, c1 - c0, h, w])
    (hsData : ∀ (i : Nat) (hi : i < shapeProd sVal.shape) (hiX : c0 * (h * w) + i < shapeProd x.shape),
      sVal.data ⟨i, hi⟩ = x.data ⟨c0 * (h * w) + i, hiX⟩)
    (hEvalFull : evalCoreReduceVal .mean #[2, 3] true 0 x { shape := #[1, c, 1, 1], dtype := .fp16 } = some [yFull]) :
    ∃ yChunk : TensorVal UInt16,
      evalCoreReduceVal .mean #[2, 3] true 0 sVal { shape := #[1, c1 - c0, 1, 1], dtype := .fp16 } = some [yChunk] ∧
      yChunk.shape = [1, c1 - c0, 1, 1] ∧
      ∀ (i : Nat) (hi : i < shapeProd yChunk.shape) (hiF : c0 + i < shapeProd yFull.shape),
        yChunk.data ⟨i, hi⟩ = yFull.data ⟨c0 + i, hiF⟩ := by
  let dc := c1 - c0
  have hDcB : 0 < dc ∧ dc ≤ 65535 := ⟨by omega, by omega⟩
  have hInDFull : logicalToDims? x.shape = some { c := c, h := h, w := w } := by
    rw [hxSh]; unfold logicalToDims?; simp [hC.1, hH.1, hW.1]
  have hOutDFull : logicalToDims? [1, c, 1, 1] = some { c := c, h := 1, w := 1 } := by
    unfold logicalToDims?; simp [hC.1]
  have hInDChunk : logicalToDims? sVal.shape = some { c := dc, h := h, w := w } := by
    rw [hsSh]; unfold logicalToDims?; dsimp only [dc] at hDcB ⊢; simp [hDcB.1, hH.1, hW.1]
  have hOutDChunk : logicalToDims? [1, dc, 1, 1] = some { c := dc, h := 1, w := 1 } := by
    unfold logicalToDims?; simp [hDcB.1]
  let inDF : TensorDims := { c := c, h := h, w := w }
  let outDF : TensorDims := { c := c, h := 1, w := 1 }
  let inDC : TensorDims := { c := dc, h := h, w := w }
  let outDC : TensorDims := { c := dc, h := 1, w := 1 }
  let rKind := peReduceKindOf .mean (1 * h * w) 0
  let tFull : Tensor UInt16 outDF :=
    peReduceEvalTensor inDF outDF false true rKind (tensorValToTensorLogical inDF x hInDFull)
  let tChunk : Tensor UInt16 outDC :=
    peReduceEvalTensor inDC outDC false true rKind (tensorValToTensorLogical inDC sVal hInDChunk)
  let yFullCanon : TensorVal UInt16 := tensorToTensorValLogical [1, c, 1, 1] outDF hOutDFull tFull
  let yChunk : TensorVal UInt16 := tensorToTensorValLogical [1, dc, 1, 1] outDC hOutDChunk tChunk
  have hEvalCanon : ∀ (t : TensorVal UInt16) (cc : Nat) (hTSh : t.shape = [1, cc, h, w])
      (hCB : 0 < cc ∧ cc ≤ 65535)
      (hInD : logicalToDims? t.shape = some { c := cc, h := h, w := w })
      (hOutD : logicalToDims? [1, cc, 1, 1] = some { c := cc, h := 1, w := 1 }),
      evalCoreReduceVal .mean #[2, 3] true 0 t { shape := #[1, cc, 1, 1], dtype := .fp16 } =
        some [tensorToTensorValLogical [1, cc, 1, 1] { c := cc, h := 1, w := 1 } hOutD
          (peReduceEvalTensor { c := cc, h := h, w := w } { c := cc, h := 1, w := 1 } false true rKind
            (tensorValToTensorLogical { c := cc, h := h, w := w } t hInD))] := by
    intro t cc hTSh hCB hInD hOutD
    unfold evalCoreReduceVal
    have hCond : (!true || DType.fp16 != DType.fp16) = false := rfl
    rw [hCond]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hLen : t.shape.length = 4 := by rw [hTSh]; rfl
    have hAx : parseCoreReduceAxesLogical? t.shape.length #[2, 3] = some (false, true, true) := by
      rw [hLen]; decide
    have hArr : (#[1, cc, 1, 1] : Array Nat).toList = [1, cc, 1, 1] := rfl
    split
    · rename_i inD' outD' rc rh rw' hIn' hOut' hAx'
      have hInEq : inD' = { c := cc, h := h, w := w } := Option.some.inj (hIn'.symm.trans hInD)
      have hOutEq : outD' = { c := cc, h := 1, w := 1 } := Option.some.inj (hOut'.symm.trans (hArr ▸ hOutD))
      have hAxEq := Option.some.inj (hAx'.symm.trans hAx)
      rcases Prod.mk.inj hAxEq with ⟨rfl, hAx2⟩
      rcases Prod.mk.inj hAx2 with ⟨rfl, rfl⟩
      subst hInEq; subst hOutEq
      have hExp : (expectedReduceLogicalShape? t.shape false true true == some [1, cc, 1, 1]) = true := by
        rw [hTSh]; simp [expectedReduceLogicalShape?]
      simp only [hExp, ↓reduceIte]
      unfold evalCoreReduceTensor?
      have hNe : (cc != cc || 1 != 1 || 1 != 1) = false := by simp
      have hEps : (!Pool.ReduceOp.mean.usesEps ||
          (Float16.f16IsFinite 0 && !((0 : UInt16) &&& 0x8000 != 0 && (0 : UInt16) &&& 0x7fff != 0))) = true := by
        have h0 : Float16.f16IsFinite 0 = true := by decide
        simp [h0]
      simp only [hCB.2, hH.2, hW.2, decide_true, Bool.true_and, Bool.true_or, hNe, hEps, Bool.false_eq_true, ↓reduceIte]
      rfl
    · rename_i hContra
      exact False.elim (hContra { c := cc, h := h, w := w } { c := cc, h := 1, w := 1 } false true true hInD (hArr ▸ hOutD) hAx)
  have hYFullEq : yFull = yFullCanon := by
    have hE := hEvalCanon x c hxSh hC hInDFull hOutDFull
    have hL := Option.some.inj (hEvalFull.symm.trans hE)
    exact (List.cons.inj hL).1
  refine ⟨yChunk, hEvalCanon sVal dc hsSh hDcB hInDChunk hOutDChunk, rfl, ?_⟩
  subst hYFullEq
  intro i hi hiF
  have hiLt : i < dc := by
    simpa [yChunk, tensorToTensorValLogical, shapeProd] using hi
  have hiFLt : c0 + i < c := by omega
  have hAtC : yChunk.data ⟨i, hi⟩ = tChunk ⟨i, hiLt⟩ ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ := by
    have h := tensorToTensorValLogical_data_flatIdx4D [1, dc, 1, 1] outDC hOutDChunk tChunk ⟨i, hiLt⟩ ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
    have hFl : flatIdx4D outDC i 0 0 = i := by
      simp [flatIdx4D, outDC]
    rw [← h]
    congr 1; exact Fin.ext hFl.symm
  have hAtF : yFullCanon.data ⟨c0 + i, hiF⟩ = tFull ⟨c0 + i, hiFLt⟩ ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ := by
    have h := tensorToTensorValLogical_data_flatIdx4D [1, c, 1, 1] outDF hOutDFull tFull ⟨c0 + i, hiFLt⟩ ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
    have hFl : flatIdx4D outDF (c0 + i) 0 0 = c0 + i := by
      simp [flatIdx4D, outDF]
    rw [← h]
    congr 1; exact Fin.ext hFl.symm
  rw [hAtC, hAtF]
  refine peReduceEvalTensor_meanHW_cSlice dc c h w c0 rKind
    (tensorValToTensorLogical inDC sVal hInDChunk)
    (tensorValToTensorLogical inDF x hInDFull) ?_ i hiLt hiFLt ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
  intro j hjC hjF hh xx
  dsimp only [tensorValToTensorLogical, flatIdx4D, inDC, inDF]
  have hIdxEq : c0 * (h * w) + (j * (h * w) + hh.val * w + xx.val) = (c0 + j) * (h * w) + hh.val * w + xx.val := by
    rw [Nat.add_mul]; omega
  have h1 := hsData (j * (h * w) + hh.val * w + xx.val)
    (flatIdx4D_lt_of_logicalToDims hInDChunk ⟨j, hjC⟩ hh xx)
    (hIdxEq ▸ flatIdx4D_lt_of_logicalToDims hInDFull ⟨c0 + j, hjF⟩ hh xx)
  rw [h1]
  congr 1
  exact Fin.ext hIdxEq

private theorem evalSliceNode_coreFp16QuantSem
    (envCore : Env CoreQuantScalar) (inVid outVid : ValueId)
    (name : String) (h w c0 c1 : Nat) (tvIn sVal : TensorVal UInt16)
    (hIn : envCore inVid = some (liftFp16Tensor tvIn))
    (hEval : evalSlice #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1] (liftFp16Tensor tvIn) =
      some (liftFp16Tensor sVal))
    (hSSh : sVal.shape = [1, c1 - c0, h, w]) :
    let coreNd : IRNode CoreOp := {
      name := name
      op := .slice #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1]
      inputs := #[inVid]
      outputs := #[(outVid, { shape := #[1, c1 - c0, h, w], dtype := .fp16 })]
    }
    evalNode coreFp16QuantSem envCore coreNd =
      some (Env.set envCore outVid (liftFp16Tensor sVal)) := by
  intro coreNd
  unfold evalNode coreFp16QuantSem mkCoreSemantics
  dsimp only [coreNd]
  simp only [List.map_cons, List.map_nil, lookupAll, hIn, hEval, Option.map_some]
  change (if shapesMatch [(outVid, { shape := #[1, c1 - c0, h, w], dtype := .fp16 })] [liftFp16Tensor sVal] = true then
      some (bindOutputs envCore [(outVid, { shape := #[1, c1 - c0, h, w], dtype := .fp16 })] [liftFp16Tensor sVal])
    else none) = some (Env.set envCore outVid (liftFp16Tensor sVal))
  have hSm : shapesMatch [(outVid, { shape := #[1, c1 - c0, h, w], dtype := .fp16 })] [liftFp16Tensor sVal] = true := by
    unfold shapesMatch
    change ((sVal.shape == [1, c1 - c0, h, w]) && true) = true
    rw [hSSh, beq_self_eq_true]; rfl
  rw [hSm]
  rfl

private theorem lookupAll_eq_of_agree {α : Type} (env1 env2 : Env α) (vs : List ValueId)
    (hAgree : ∀ v ∈ vs, env1 v = env2 v) :
    lookupAll env1 vs = lookupAll env2 vs := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    unfold lookupAll
    rw [hAgree v List.mem_cons_self, ih (fun w hw => hAgree w (List.mem_cons_of_mem _ hw))]

private theorem buildGapSplitChunks_sim
    (baseName : String) (inVid : ValueId) (c h w c0 nextVid : Nat)
    (envCore : Env CoreQuantScalar) (tvIn yFull : TensorVal UInt16)
    (hC0Le : c0 ≤ c) (hC : 0 < c ∧ c ≤ 65535) (hH : 0 < h ∧ h ≤ 65535) (hW : 0 < w ∧ w ≤ 65535)
    (hInLt : inVid < nextVid)
    (hIn : envCore inVid = some (liftFp16Tensor tvIn))
    (hInSh : tvIn.shape = [1, c, h, w])
    (hEvalFull : evalCoreReduceVal .mean #[2, 3] true 0 tvIn { shape := #[1, c, 1, 1], dtype := .fp16 } = some [yFull]) :
    let res := buildGapSplitChunks baseName inVid c h w c0 nextVid
    ∃ (envMid : Env CoreQuantScalar) (chunkYs : List (TensorVal UInt16)),
      nextVid ≤ res.1 ∧
      evalNodes coreFp16QuantSem envCore res.2.1 = some envMid ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, res.1 ≤ v → envMid v = envCore v) ∧
      lookupAll envMid res.2.2 = some (chunkYs.map liftFp16Tensor) ∧
      (∀ t ∈ chunkYs, ∃ dc, 0 < dc ∧ t.shape = [1, dc, 1, 1]) ∧
      chunkYs.foldl (fun acc t => acc + t.shape.getD 1 0) 0 = c - c0 ∧
      (∀ (k : Nat), k < c - c0 →
        ∃ (srcT : TensorVal CoreQuantScalar) (localAx dc : Nat),
          concatLookup 1 (chunkYs.map liftFp16Tensor) k = some (srcT, localAx) ∧
          srcT.shape = [1, dc, 1, 1] ∧
          localAx < dc ∧
          ∃ (hlt : localAx < shapeProd srcT.shape) (hltF : c0 + k < shapeProd yFull.shape),
            srcT.data ⟨localAx, hlt⟩ = CoreQuantScalar.fp16 (yFull.data ⟨c0 + k, hltF⟩)) ∧
      (c0 < c → chunkYs ≠ []) := by
  unfold buildGapSplitChunks
  by_cases hLt : c0 < c
  · simp only [hLt, ↓reduceIte]
    let dc := min maxMultiPassPeReduceChannels (c - c0)
    let c1 := c0 + dc
    have hDcPos : 0 < dc := by simp only [dc, maxMultiPassPeReduceChannels]; omega
    have hC0LtC1 : c0 < c1 := by omega
    have hC1LeC : c1 ≤ c := by simp only [c1, dc]; omega
    have hDcEq : c1 - c0 = dc := by omega
    have hSub : c - c1 < c - c0 := by omega
    let sVal : TensorVal UInt16 := {
      shape := [1, dc, h, w]
      data := fun idx =>
        tvIn.data ⟨c0 * (h * w) + idx.val, by
          have hIdx : idx.val < dc * (h * w) := by
            have := idx.isLt
            simp only [shapeProd, Nat.one_mul, Nat.mul_one] at this
            exact this
          have hXProd : shapeProd tvIn.shape = c * (h * w) := by
            rw [hInSh]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
          rw [hXProd]
          have h1 : c0 * (h * w) + dc * (h * w) = c1 * (h * w) := by
            rw [← Nat.add_mul]
          have h2 : c1 * (h * w) ≤ c * (h * w) := Nat.mul_le_mul_right (h * w) hC1LeC
          omega⟩
    }
    have hEvalSl : evalSlice #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1] (liftFp16Tensor tvIn) =
        some (liftFp16Tensor sVal) := by
      have hSl := evalSlice_cSlice_liftFp16 tvIn c h w c0 c1 hInSh hH.1 hW.1 hC0LtC1 hC1LeC
      dsimp only at hSl
      rw [hSl]
      have hMkS : ∀ (n1 n2 : Nat) (hn : n1 = n2)
          (d1 : Fin (shapeProd [1, n1, h, w]) → UInt16)
          (d2 : Fin (shapeProd [1, n2, h, w]) → UInt16),
          (∀ (i : Nat) (h1 : i < shapeProd [1, n1, h, w]) (h2 : i < shapeProd [1, n2, h, w]), d1 ⟨i, h1⟩ = d2 ⟨i, h2⟩) →
          (⟨[1, n1, h, w], d1⟩ : TensorVal UInt16) = ⟨[1, n2, h, w], d2⟩ := by
        intro n1 n2 hn; subst hn; intro d1 d2 hd; congr 1; funext ⟨i, hi⟩; exact hd i hi hi
      exact congrArg (fun t => some (liftFp16Tensor t)) (hMkS (c1 - c0) dc hDcEq _ _ (fun _ _ _ => rfl))
    let sliceNode : IRNode CoreOp := {
      name := s!"{baseName}_cslice_{c0}"
      op := .slice #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1]
      inputs := #[inVid]
      outputs := #[(nextVid, { shape := #[1, dc, h, w], dtype := .fp16 })]
    }
    let env1 := Env.set envCore nextVid (liftFp16Tensor sVal)
    have hEvalSliceNd : evalNode coreFp16QuantSem envCore sliceNode = some env1 := by
      have h := evalSliceNode_coreFp16QuantSem envCore inVid nextVid s!"{baseName}_cslice_{c0}"
        h w c0 c1 tvIn sVal hIn hEvalSl (by simp [sVal, hDcEq])
      simpa [sliceNode, hDcEq, env1] using h
    obtain ⟨yChunk, hEvalChunk, hYChunkSh, hYChunkData⟩ :=
      evalCoreReduceVal_meanHW_cSlice tvIn sVal yFull c h w c0 c1 hInSh hC hH hW hC0LtC1 hC1LeC
        (by simp [sVal, hDcEq]) (fun i hi hiX => rfl) hEvalFull
    let redNode : IRNode CoreOp := {
      name := s!"{baseName}_red_{c0}"
      op := .reduce .mean #[2, 3] true 0
      inputs := #[nextVid]
      outputs := #[(nextVid + 1, { shape := #[1, dc, 1, 1], dtype := .fp16 })]
    }
    let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor yChunk)
    have hEnv1AtS : env1 nextVid = some (liftFp16Tensor sVal) := by simp [env1, Env.set]
    have hEvalRedNd : evalNode coreFp16QuantSem env1 redNode = some env2 := by
      have h := evalPeReduceNode_coreFp16QuantSem env1 nextVid (nextVid + 1) [1, dc, 1, 1]
        s!"{baseName}_red_{c0}" sVal yChunk hEnv1AtS
        (by simpa [hDcEq] using hEvalChunk) (by simpa [hDcEq] using hYChunkSh)
      simpa [redNode, env2] using h
    have hEnv2In : env2 inVid = some (liftFp16Tensor tvIn) := by
      simp only [env2, env1, Env.set]
      have hNe1 : (inVid == nextVid + 1) = false := beq_false_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_lt hInLt))
      have hNe2 : (inVid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hInLt)
      rw [hNe1, hNe2]; exact hIn
    obtain ⟨envMid, restYs, hLeRest, hEvalRest, hPresLo, hPresHi, hLookupRest, hShapesRest,
      hSumRest, hConcatRest, _⟩ :=
      buildGapSplitChunks_sim baseName inVid c h w c1 (nextVid + 2) env2 tvIn yFull
        hC1LeC hC hH hW (Nat.lt_trans hInLt (by omega)) hEnv2In hInSh hEvalFull
    refine ⟨envMid, yChunk :: restYs, Nat.le_trans (Nat.le_add_right _ 2) hLeRest, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ hNil => by cases hNil⟩
    · unfold evalNodes
      rw [hEvalSliceNd]
      dsimp only
      unfold evalNodes
      rw [hEvalRedNd]
      exact hEvalRest
    · intro v hv
      rw [hPresLo v (by omega)]
      simp only [env2, env1, Env.set]
      have hNe1 : (v == nextVid + 1) = false := beq_false_of_ne (by omega)
      have hNe2 : (v == nextVid) = false := beq_false_of_ne (by omega)
      rw [hNe1, hNe2]; rfl
    · intro v hv
      rw [hPresHi v hv]
      have hGe : nextVid + 2 ≤ v := Nat.le_trans hLeRest hv
      simp only [env2, env1, Env.set]
      have hNe1 : (v == nextVid + 1) = false := beq_false_of_ne (by omega)
      have hNe2 : (v == nextVid) = false := beq_false_of_ne (by omega)
      rw [hNe1, hNe2]; rfl
    · unfold lookupAll
      have hAtR : envMid (nextVid + 1) = some (liftFp16Tensor yChunk) := by
        rw [hPresLo (nextVid + 1) (by omega)]
        simp [env2, Env.set]
      rw [hAtR, hLookupRest]
      rfl
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | hMemR
      · exact ⟨dc, hDcPos, by simpa [hDcEq] using hYChunkSh⟩
      · exact hShapesRest t hMemR
    · simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift, hSumRest]
      have hGet1 : yChunk.shape.getD 1 0 = dc := by
        rw [hYChunkSh, hDcEq]; rfl
      rw [hGet1]; omega
    · intro k hk
      simp only [List.map_cons, concatLookup]
      have hGet1 : (liftFp16Tensor yChunk).shape.getD 1 0 = dc := by
        change yChunk.shape.getD 1 0 = dc
        rw [hYChunkSh, hDcEq]; rfl
      rw [hGet1]
      by_cases hKLt : k < dc
      · simp only [hKLt, ↓reduceIte]
        have hYSh : (liftFp16Tensor yChunk).shape = [1, dc, 1, 1] := by
          change yChunk.shape = [1, dc, 1, 1]; rw [hYChunkSh, hDcEq]
        have hProdChunk : shapeProd (liftFp16Tensor yChunk).shape = dc := by
          rw [hYSh]; simp [shapeProd]
        have hProdFull : shapeProd yFull.shape = c := by
          have hYFC := evalCoreReduceVal_meanHW_exists tvIn c h w hInSh hC hH hW
          rcases hYFC with ⟨y', hE', hSh', _⟩
          have hEq : yFull = y' := (List.cons.inj (Option.some.inj (hEvalFull.symm.trans hE'))).1
          rw [hEq, hSh']; simp [shapeProd]
        have hProdYChunk : shapeProd yChunk.shape = dc := hProdChunk
        refine ⟨liftFp16Tensor yChunk, k, dc, rfl, hYSh, hKLt, by omega, by omega, ?_⟩
        change CoreQuantScalar.fp16 (yChunk.data ⟨k, _⟩) = CoreQuantScalar.fp16 (yFull.data ⟨c0 + k, _⟩)
        exact congrArg CoreQuantScalar.fp16 (hYChunkData k (by omega) (by omega))
      · simp only [hKLt, ↓reduceIte]
        obtain ⟨srcT, localAx, dc', hCL, hSrcSh, hLocLt, hlt1, hlt2, hDat⟩ :=
          hConcatRest (k - dc) (by omega)
        have hAddEq : c1 + (k - dc) = c0 + k := by omega
        refine ⟨srcT, localAx, dc', hCL, hSrcSh, hLocLt, hlt1, hAddEq ▸ hlt2, ?_⟩
        rw [hDat]
        congr 1; congr 1; exact Fin.ext hAddEq
  · simp only [hLt, ↓reduceIte]
    refine ⟨envCore, [], Nat.le_refl _, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl,
      (fun _ h => by cases h), (by simp only [List.foldl_nil]; omega), (fun k hk => by omega), fun h => False.elim h⟩
termination_by c - c0
decreasing_by
  exact hSub

private theorem evalConcat_cGap_liftFp16
    (chunkYs : List (TensorVal UInt16)) (yFull : TensorVal UInt16) (c : Nat)
    (_hCPos : 0 < c) (hNonEmpty : chunkYs ≠ [])
    (hYFullSh : yFull.shape = [1, c, 1, 1])
    (hShapes : ∀ t ∈ chunkYs, ∃ dc, 0 < dc ∧ t.shape = [1, dc, 1, 1])
    (hSum : chunkYs.foldl (fun acc t => acc + t.shape.getD 1 0) 0 = c)
    (hConcat : ∀ (k : Nat), k < c →
      ∃ (srcT : TensorVal CoreQuantScalar) (localAx dc : Nat),
        concatLookup 1 (chunkYs.map liftFp16Tensor) k = some (srcT, localAx) ∧
        srcT.shape = [1, dc, 1, 1] ∧
        localAx < dc ∧
        ∃ (hlt : localAx < shapeProd srcT.shape) (hltF : 0 + k < shapeProd yFull.shape),
          srcT.data ⟨localAx, hlt⟩ = CoreQuantScalar.fp16 (yFull.data ⟨0 + k, hltF⟩)) :
    evalConcat 1 (chunkYs.map liftFp16Tensor) = some (liftFp16Tensor yFull) := by
  cases chunkYs with
  | nil => exact absurd rfl hNonEmpty
  | cons y0 rest =>
    obtain ⟨dc0, hDc0Pos, hY0Sh⟩ := hShapes y0 List.mem_cons_self
    let ts := (y0 :: rest).map liftFp16Tensor
    have hT0Sh : (liftFp16Tensor y0).shape = [1, dc0, 1, 1] := hY0Sh
    have hR : (liftFp16Tensor y0).shape.length = 4 := by rw [hT0Sh]; rfl
    have hAllPos0 : (liftFp16Tensor y0).shape.all (· > 0) = true := by
      rw [hT0Sh]; simp [hDc0Pos]
    have hCompat : (ts.all fun t =>
        t.shape.length == 4 &&
        t.shape.all (· > 0) &&
        (List.range 4).all fun i => i == 1 || t.shape.getD i 0 == (liftFp16Tensor y0).shape.getD i 0) = true := by
      rw [List.all_eq_true]
      intro t ht
      rw [List.mem_map] at ht
      rcases ht with ⟨u, huMem, rfl⟩
      obtain ⟨dcu, hDcuPos, hUSh⟩ := hShapes u huMem
      change (u.shape.length == 4 && u.shape.all (· > 0) &&
        (List.range 4).all fun i => i == 1 || u.shape.getD i 0 == (liftFp16Tensor y0).shape.getD i 0) = true
      rw [hUSh, hT0Sh]
      simp [List.range_succ, hDcuPos]
    have hSumTs : ts.foldl (fun acc t => acc + t.shape.getD 1 0) 0 = c := by
      simpa [ts, List.foldl_map, liftFp16Tensor] using hSum
    have hOutSh : ((List.range 4).map fun i =>
        if i == 1 then ts.foldl (fun acc t => acc + t.shape.getD 1 0) 0
        else (liftFp16Tensor y0).shape.getD i 0) = [1, c, 1, 1] := by
      rw [hSumTs, hT0Sh]
      simp [List.range_succ]
    have hN0Pos : 0 < shapeProd (liftFp16Tensor y0).shape := by
      rw [hT0Sh]; simp [shapeProd, hDc0Pos]
    have hCompat' : ((liftFp16Tensor y0 :: rest.map liftFp16Tensor).all fun t =>
        t.shape.length == 4 &&
        t.shape.all (· > 0) &&
        (List.range 4).all fun i => i == 1 || t.shape.getD i 0 == (liftFp16Tensor y0).shape.getD i 0) = true := hCompat
    unfold evalConcat
    simp only [List.map_cons, hR, hAllPos0, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, hCompat', hN0Pos, ↓reduceDIte]
    apply congrArg some
    have hShEq : ((List.range (liftFp16Tensor y0).shape.length).map fun i =>
        if i == 1 then ts.foldl (fun acc t => acc + t.shape.getD 1 0) 0
        else (liftFp16Tensor y0).shape.getD i 0) = yFull.shape := by
      rw [hR, hOutSh]; exact hYFullSh.symm
    have hMk : ∀ (sh1 sh2 : List Nat) (d1 : Fin (shapeProd sh1) → CoreQuantScalar)
        (d2 : Fin (shapeProd sh2) → CoreQuantScalar) (hS : sh1 = sh2),
        (∀ (i : Nat) (h1 : i < shapeProd sh1) (h2 : i < shapeProd sh2), d1 ⟨i, h1⟩ = d2 ⟨i, h2⟩) →
        (⟨sh1, d1⟩ : TensorVal CoreQuantScalar) = ⟨sh2, d2⟩ := by
      intro sh1 sh2 d1 d2 hS hD
      subst hS
      congr 1
      funext idx
      exact hD idx.val idx.isLt idx.isLt
    change _ = ({ shape := yFull.shape, data := fun idx => CoreQuantScalar.fp16 (yFull.data idx) } : TensorVal CoreQuantScalar)
    apply hMk _ _ _ _ hShEq
    intro i h1 h2
    have hiLt : i < c := by
      have : shapeProd yFull.shape = c := by
        rw [hYFullSh]; simp [shapeProd]
      omega
    have hOutSh' : ((List.range 4).map fun j =>
        if j == 1 then (liftFp16Tensor y0 :: rest.map liftFp16Tensor).foldl (fun acc t => acc + t.shape.getD 1 0) 0
        else (liftFp16Tensor y0).shape.getD j 0) = [1, c, 1, 1] := hOutSh
    have hUnf : unflatten ((List.range 4).map fun j =>
        if j == 1 then (liftFp16Tensor y0 :: rest.map liftFp16Tensor).foldl (fun acc t => acc + t.shape.getD 1 0) 0
        else (liftFp16Tensor y0).shape.getD j 0) i = [0, i, 0, 0] := by
      rw [hOutSh']
      simp only [unflatten, shapeProd, Nat.mul_one, Nat.div_eq_of_lt hiLt, Nat.mod_eq_of_lt hiLt,
        Nat.div_one, Nat.mod_one]
    obtain ⟨srcT, localAx, dcSrc, hCL, hSrcSh, hLocLt, hlt1, hlt2, hDat⟩ := hConcat i hiLt
    have hCL' : concatLookup 1 (liftFp16Tensor y0 :: rest.map liftFp16Tensor) i = some (srcT, localAx) := hCL
    dsimp only
    simp only [hUnf]
    have hAx : ([0, i, 0, 0] : List Nat).getD 1 0 = i := rfl
    rw [hAx, hCL']
    have hFIdx : flatIndex srcT.shape ((List.range 4).map fun j =>
        if j == 1 then localAx else ([0, i, 0, 0] : List Nat).getD j 0) = localAx := by
      rw [hSrcSh]
      simp [List.range_succ, flatIndex, shapeProd]
    dsimp only
    split
    · rename_i hlt'
      have hEqFin : (⟨flatIndex srcT.shape ((List.range 4).map fun j =>
          if j == 1 then localAx else ([0, i, 0, 0] : List Nat).getD j 0), hlt'⟩ : Fin (shapeProd srcT.shape)) =
          ⟨localAx, hlt1⟩ := Fin.ext hFIdx
      rw [hEqFin, hDat]
      change CoreQuantScalar.fp16 (yFull.data ⟨0 + i, hlt2⟩) = CoreQuantScalar.fp16 (yFull.data ⟨i, h2⟩)
      congr 1; congr 1; exact Fin.ext (Nat.zero_add i)
    · rename_i hNlt
      rw [hFIdx] at hNlt
      exact absurd hlt1 hNlt

private theorem evalConcatNode_coreFp16QuantSem
    (envCore : Env CoreQuantScalar) (inVids : List ValueId) (outVid : ValueId)
    (outSh : List Nat) (name : String) (inVals : List (TensorVal CoreQuantScalar))
    (y : TensorVal UInt16)
    (hIns : lookupAll envCore inVids = some inVals)
    (hEval : evalConcat 1 inVals = some (liftFp16Tensor y))
    (hYSh : y.shape = outSh) :
    let coreNd : IRNode CoreOp := {
      name := name
      op := .concat 1
      inputs := inVids.toArray
      outputs := #[(outVid, { shape := outSh.toArray, dtype := .fp16 })]
    }
    evalNode coreFp16QuantSem envCore coreNd =
      some (Env.set envCore outVid (liftFp16Tensor y)) := by
  intro coreNd
  unfold evalNode coreFp16QuantSem mkCoreSemantics
  dsimp only [coreNd]
  simp only [List.map_cons, List.map_nil, hIns, hEval, Option.map_some]
  change (if shapesMatch [(outVid, { shape := outSh.toArray, dtype := .fp16 })] [liftFp16Tensor y] = true then
      some (bindOutputs envCore [(outVid, { shape := outSh.toArray, dtype := .fp16 })] [liftFp16Tensor y])
    else none) = some (Env.set envCore outVid (liftFp16Tensor y))
  have hSm : shapesMatch [(outVid, { shape := outSh.toArray, dtype := .fp16 })] [liftFp16Tensor y] = true := by
    unfold shapesMatch
    change ((y.shape == outSh) && true) = true
    rw [hYSh, beq_self_eq_true]; rfl
  rw [hSm]
  rfl

private theorem evalReshape_flatten_exists
    (x : TensorVal UInt16) (c : Nat)
    (hxSh : x.shape = [1, c, 1, 1]) (hC : 0 < c) :
    ∃ y : TensorVal UInt16,
      evalReshape #[1, c] x = some y ∧
      y.shape = [1, c] ∧
      ∀ idx, ∃ idx', y.data idx = x.data idx' := by
  have hProd : shapeProd (#[1, c] : Array Nat).toList = shapeProd x.shape := by
    rw [hxSh]; simp [shapeProd]
  have hAllPos : (#[1, c] : Array Nat).all (· > 0) = true := by
    rw [Array.all_eq_true]
    intro i hi
    have hi2 : i < 2 := hi
    cases i with
    | zero => simp
    | succ i' =>
      cases i' with
      | zero => simp [hC]
      | succ _ => omega
  refine ⟨{ shape := [1, c], data := fun idx => x.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProd⟩ }, ?_, rfl,
    fun idx => ⟨⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProd⟩, rfl⟩⟩
  simp only [evalReshape, hProd, ↓reduceDIte, hAllPos, ↓reduceIte]

private theorem evalReshape_liftFp16Tensor (targetShape : Array Nat) (x y : TensorVal UInt16)
    (h : evalReshape targetShape x = some y) :
    evalReshape targetShape (liftFp16Tensor x) = some (liftFp16Tensor y) := by
  unfold evalReshape at h ⊢
  split at h
  · rename_i hProd
    split
    · split at h
      · rename_i hPos
        simp only [hPos, ↓reduceIte]
        cases h; rfl
      · cases h
    · rename_i hNot; exact absurd hProd hNot
  · cases h

private theorem evalReshapeNode_coreFp16QuantSem
    (envCore : Env CoreQuantScalar) (inVid outVid : ValueId)
    (targetShape : Array Nat) (name : String) (tvIn y : TensorVal UInt16)
    (hIn : envCore inVid = some (liftFp16Tensor tvIn))
    (hEval : evalReshape targetShape tvIn = some y)
    (hYSh : y.shape = targetShape.toList) :
    let coreNd : IRNode CoreOp := {
      name := name
      op := .reshape targetShape
      inputs := #[inVid]
      outputs := #[(outVid, { shape := targetShape, dtype := .fp16 })]
    }
    evalNode coreFp16QuantSem envCore coreNd =
      some (Env.set envCore outVid (liftFp16Tensor y)) := by
  intro coreNd
  unfold evalNode coreFp16QuantSem mkCoreSemantics
  dsimp only [coreNd]
  simp only [List.map_cons, List.map_nil, lookupAll, hIn, evalReshape_liftFp16Tensor targetShape tvIn y hEval,
    Option.map_some]
  change (if shapesMatch [(outVid, { shape := targetShape, dtype := .fp16 })] [liftFp16Tensor y] = true then
      some (bindOutputs envCore [(outVid, { shape := targetShape, dtype := .fp16 })] [liftFp16Tensor y])
    else none) = some (Env.set envCore outVid (liftFp16Tensor y))
  have hSm : shapesMatch [(outVid, { shape := targetShape, dtype := .fp16 })] [liftFp16Tensor y] = true := by
    unfold shapesMatch
    change ((y.shape == targetShape.toList) && true) = true
    rw [hYSh, beq_self_eq_true]; rfl
  rw [hSm]
  rfl

private theorem evalConstNode_coreFp16QuantSem
    (envCore : Env CoreQuantScalar) (outVid : ValueId) (spec : OnnxInitSpec) :
    let words := f16BytesToWords spec.fp16Bytes
    let tv : TensorVal UInt16 := {
      shape := spec.shape
      data := fun idx => words.getD idx.val 0x0000
    }
    let coreNd : IRNode CoreOp := {
      name := spec.name
      op := .const (.fp16 spec.fp16Bytes)
      inputs := #[]
      outputs := #[(outVid, { shape := spec.shape.toArray, dtype := .fp16 })]
    }
    evalNode coreFp16QuantSem envCore coreNd =
      some (Env.set envCore outVid (liftFp16Tensor tv)) := by
  intro words tv coreNd
  have hPos : TensorType.hasPositiveDims { shape := spec.shape.toArray, dtype := .fp16 } = true := by
    unfold TensorType.hasPositiveDims
    have hAll := spec.posDims
    simp only [Array.all_eq_true, List.all_eq_true] at hAll ⊢
    intro i hi
    have hMem : spec.shape.toArray[i]'hi ∈ spec.shape := by
      simp
    exact hAll _ hMem
  have hWords : constPayloadToF16Words? (.fp16 spec.fp16Bytes) .fp16 (shapeProd spec.shape) =
      some words := by
    unfold constPayloadToF16Words?
    simp [spec.bytesSize, words]
  unfold evalNode coreFp16QuantSem mkCoreSemantics
  dsimp only [coreNd]
  simp only [List.map_nil, lookupAll, coreFp16QuantEvalCompute, unliftFp16Tensors?,
    coreFp16EvalCompute, List.toList_toArray, hPos, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hWords, Option.map_some, List.map_cons]
  change (if shapesMatch [(outVid, { shape := spec.shape.toArray, dtype := .fp16 })] [liftFp16Tensor tv] = true then
      some (bindOutputs envCore [(outVid, { shape := spec.shape.toArray, dtype := .fp16 })] [liftFp16Tensor tv])
    else none) = some (Env.set envCore outVid (liftFp16Tensor tv))
  have hSm : shapesMatch [(outVid, { shape := spec.shape.toArray, dtype := .fp16 })] [liftFp16Tensor tv] = true := by
    unfold shapesMatch
    change ((spec.shape == spec.shape) && true) = true
    rw [beq_self_eq_true]; rfl
  rw [hSm]
  rfl

private theorem evalCoreConvVal_exists
    (attrs : OnnxConvAttrs) (x w : TensorVal UInt16) (b? : Option (TensorVal UInt16))
    (rc : ResolvedOnnxConv)
    (hRes : resolveOnnxConv attrs x.shape w.shape (b?.map (·.shape)) = .ok rc) :
    (logicalToDims? rc.outShape).isSome = true ∧
    ∃ y : TensorVal UInt16,
      evalCoreConvVal rc.kh rc.kw rc.sy rc.sx rc.pads rc.groups .none x w b?
        { shape := rc.outShape.toArray, dtype := .fp16 } = some [y] ∧
      y.shape = rc.outShape ∧
      ∀ idx, isF16NaN (y.data idx) = false := by
  unfold resolveOnnxConv at hRes
  cases hX : x.shape with
  | nil => rw [hX] at hRes; cases hRes
  | cons x0 xs1 =>
    cases x0 with
    | zero => rw [hX] at hRes; cases hRes
    | succ x0' =>
      cases x0' with
      | succ _ => rw [hX] at hRes; cases hRes
      | zero =>
        cases xs1 with
        | nil => rw [hX] at hRes; cases hRes
        | cons cin xs2 =>
          cases xs2 with
          | nil => rw [hX] at hRes; cases hRes
          | cons hin xs3 =>
            cases xs3 with
            | nil => rw [hX] at hRes; cases hRes
            | cons win xs4 =>
              cases xs4 with
              | cons _ _ => rw [hX] at hRes; cases hRes
              | nil =>
                cases hW : w.shape with
                | nil => rw [hX, hW] at hRes; cases hRes
                | cons cout ws1 =>
                  cases ws1 with
                  | nil => rw [hX, hW] at hRes; cases hRes
                  | cons cinW ws2 =>
                    cases ws2 with
                    | nil => rw [hX, hW] at hRes; cases hRes
                    | cons kh ws3 =>
                      cases ws3 with
                      | nil => rw [hX, hW] at hRes; cases hRes
                      | cons kw ws4 =>
                        cases ws4 with
                        | cons _ _ => rw [hX, hW] at hRes; cases hRes
                        | nil =>
                          rw [hX, hW] at hRes; dsimp only at hRes
                          obtain ⟨_, h1⟩ := except_ite_throw_ok hRes
                          have hAfterKS :
                              (do
                                let groups := attrs.group?.getD 1
                                if groups == 0 || cin % groups != 0 || cout % groups != 0 || cinW != cin / groups then
                                  throw s!"Conv: invalid channel/group geometry cin={cin} cout={cout} cinW={cinW} group={groups}"
                                if let some bSh := b?.map TensorVal.shape then
                                  if bSh != [cout] then
                                    throw s!"Conv: bias shape {bSh} != expected [{cout}]"
                                let (sy, sx) := attrs.strides?.getD (1, 1)
                                let (pt, pl, pb, pr) ←
                                  if attrs.autoPad == "NOTSET" then
                                    pure (attrs.pads?.getD (0, 0, 0, 0))
                                  else if attrs.pads?.isSome then
                                    throw s!"Conv: cannot specify both auto_pad='{attrs.autoPad}' and explicit pads"
                                  else if attrs.autoPad == "VALID" then
                                    pure (0, 0, 0, 0)
                                  else
                                    let oh := (hin + sy - 1) / sy
                                    let ow := (win + sx - 1) / sx
                                    let padH := ((oh - 1) * sy + kh) - hin
                                    let padW := ((ow - 1) * sx + kw) - win
                                    if attrs.autoPad == "SAME_UPPER" then
                                      let pt := padH / 2
                                      let pl := padW / 2
                                      pure (pt, pl, padH - pt, padW - pl)
                                    else
                                      let pb := padH / 2
                                      let pr := padW / 2
                                      pure (padH - pb, padW - pr, pb, pr)
                                if hin + pt + pb < kh || win + pl + pr < kw then
                                  throw s!"Conv: padded input ({hin}+{pt}+{pb}, {win}+{pl}+{pr}) smaller than kernel ({kh}, {kw})"
                                let hout := (hin + pt + pb - kh) / sy + 1
                                let wout := (win + pl + pr - kw) / sx + 1
                                let outSh := [1, cout, hout, wout]
                                let pads := #[pt, pl, pb, pr]
                                let some inD := logicalToDims? [1, cin, hin, win]
                                  | throw s!"Conv: unsupported input shape {[1, cin, hin, win]}"
                                let some outD := logicalToDims? outSh
                                  | throw s!"Conv: unsupported output shape {outSh}"
                                let some (_, _, isDw) := checkCoreConvGeom? inD outD kh kw sy sx pads groups
                                  | throw s!"Conv: unsupported ANE NE conv geometry in={[1, cin, hin, win]} out={outSh} k=({kh},{kw}) s=({sy},{sx}) pads={pads.toList} group={groups}"
                                let expectedCinW := if isDw then 1 else cin
                                if cinW != expectedCinW then
                                  throw s!"Conv: weight input channels {cinW} != expected {expectedCinW} (isDw={isDw})"
                                pure ({ kh := kh, kw := kw, sy := sy, sx := sx, pads := pads, groups := groups, outShape := outSh } : ResolvedOnnxConv) :
                                Except String ResolvedOnnxConv) =
                                Except.ok rc := by
                            cases hKS : attrs.kernelShape? with
                            | none => rw [hKS] at h1; exact h1
                            | some ks =>
                              rcases ks with ⟨khA, kwA⟩
                              rw [hKS] at h1
                              dsimp only at h1
                              obtain ⟨_, h1'⟩ := except_ite_throw_ok h1
                              exact h1'
                          obtain ⟨_, h3⟩ := except_ite_throw_ok hAfterKS
                          have hBiasAndPads :
                              (∀ b, b? = some b → b.shape = [cout]) ∧
                              ∃ pt pl pb pr : Nat,
                                (do
                                  let groups := attrs.group?.getD 1
                                  let (sy, sx) := attrs.strides?.getD (1, 1)
                                  if hin + pt + pb < kh || win + pl + pr < kw then
                                    throw s!"Conv: padded input ({hin}+{pt}+{pb}, {win}+{pl}+{pr}) smaller than kernel ({kh}, {kw})"
                                  let hout := (hin + pt + pb - kh) / sy + 1
                                  let wout := (win + pl + pr - kw) / sx + 1
                                  let outSh := [1, cout, hout, wout]
                                  let pads := #[pt, pl, pb, pr]
                                  let some inD := logicalToDims? [1, cin, hin, win]
                                    | throw s!"Conv: unsupported input shape {[1, cin, hin, win]}"
                                  let some outD := logicalToDims? outSh
                                    | throw s!"Conv: unsupported output shape {outSh}"
                                  let some (_, _, isDw) := checkCoreConvGeom? inD outD kh kw sy sx pads groups
                                    | throw s!"Conv: unsupported ANE NE conv geometry in={[1, cin, hin, win]} out={outSh} k=({kh},{kw}) s=({sy},{sx}) pads={pads.toList} group={groups}"
                                  let expectedCinW := if isDw then 1 else cin
                                  if cinW != expectedCinW then
                                    throw s!"Conv: weight input channels {cinW} != expected {expectedCinW} (isDw={isDw})"
                                  pure ({ kh := kh, kw := kw, sy := sy, sx := sx, pads := pads, groups := groups, outShape := outSh } : ResolvedOnnxConv) :
                                  Except String ResolvedOnnxConv) =
                                  Except.ok rc := by
                            have hAfterBias :
                                (∀ b, b? = some b → b.shape = [cout]) ∧
                                (do
                                  let groups := attrs.group?.getD 1
                                  let (sy, sx) := attrs.strides?.getD (1, 1)
                                  let (pt, pl, pb, pr) ←
                                    if attrs.autoPad == "NOTSET" then
                                      pure (attrs.pads?.getD (0, 0, 0, 0))
                                    else if attrs.pads?.isSome then
                                      throw s!"Conv: cannot specify both auto_pad='{attrs.autoPad}' and explicit pads"
                                    else if attrs.autoPad == "VALID" then
                                      pure (0, 0, 0, 0)
                                    else
                                      let oh := (hin + sy - 1) / sy
                                      let ow := (win + sx - 1) / sx
                                      let padH := ((oh - 1) * sy + kh) - hin
                                      let padW := ((ow - 1) * sx + kw) - win
                                      if attrs.autoPad == "SAME_UPPER" then
                                        let pt := padH / 2
                                        let pl := padW / 2
                                        pure (pt, pl, padH - pt, padW - pl)
                                      else
                                        let pb := padH / 2
                                        let pr := padW / 2
                                        pure (padH - pb, padW - pr, pb, pr)
                                  if hin + pt + pb < kh || win + pl + pr < kw then
                                    throw s!"Conv: padded input ({hin}+{pt}+{pb}, {win}+{pl}+{pr}) smaller than kernel ({kh}, {kw})"
                                  let hout := (hin + pt + pb - kh) / sy + 1
                                  let wout := (win + pl + pr - kw) / sx + 1
                                  let outSh := [1, cout, hout, wout]
                                  let pads := #[pt, pl, pb, pr]
                                  let some inD := logicalToDims? [1, cin, hin, win]
                                    | throw s!"Conv: unsupported input shape {[1, cin, hin, win]}"
                                  let some outD := logicalToDims? outSh
                                    | throw s!"Conv: unsupported output shape {outSh}"
                                  let some (_, _, isDw) := checkCoreConvGeom? inD outD kh kw sy sx pads groups
                                    | throw s!"Conv: unsupported ANE NE conv geometry in={[1, cin, hin, win]} out={outSh} k=({kh},{kw}) s=({sy},{sx}) pads={pads.toList} group={groups}"
                                  let expectedCinW := if isDw then 1 else cin
                                  if cinW != expectedCinW then
                                    throw s!"Conv: weight input channels {cinW} != expected {expectedCinW} (isDw={isDw})"
                                  pure ({ kh := kh, kw := kw, sy := sy, sx := sx, pads := pads, groups := groups, outShape := outSh } : ResolvedOnnxConv) :
                                  Except String ResolvedOnnxConv) =
                                  Except.ok rc := by
                              cases b? with
                              | none => exact ⟨(fun _ h => by cases h), by simpa using h3⟩
                              | some b =>
                                simp only [Option.map_some] at h3
                                obtain ⟨hBNe, h3'⟩ := except_ite_throw_ok h3
                                exact ⟨fun b' hEq => by cases hEq; simpa [bne_eq_false_iff_eq] using hBNe, h3'⟩
                            refine ⟨hAfterBias.1, ?_⟩
                            have hP := hAfterBias.2
                            by_cases hNS : (attrs.autoPad == "NOTSET") = true
                            · simp only [hNS, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hP
                              exact ⟨_, _, _, _, hP⟩
                            · have hNSF : (attrs.autoPad == "NOTSET") = false := Bool.eq_false_iff.mpr hNS
                              simp only [hNSF, Bool.false_eq_true, ↓reduceIte] at hP
                              by_cases hPS : attrs.pads?.isSome = true
                              · simp [hPS, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hP
                              · have hPSF : attrs.pads?.isSome = false := Bool.eq_false_iff.mpr hPS
                                simp only [hPSF, Bool.false_eq_true, ↓reduceIte] at hP
                                by_cases hVal : (attrs.autoPad == "VALID") = true
                                · simp only [hVal, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hP
                                  exact ⟨0, 0, 0, 0, hP⟩
                                · have hValF : (attrs.autoPad == "VALID") = false := Bool.eq_false_iff.mpr hVal
                                  simp only [hValF, Bool.false_eq_true, ↓reduceIte] at hP
                                  by_cases hSU : (attrs.autoPad == "SAME_UPPER") = true
                                  · simp only [hSU, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hP
                                    exact ⟨_, _, _, _, hP⟩
                                  · have hSUF : (attrs.autoPad == "SAME_UPPER") = false := Bool.eq_false_iff.mpr hSU
                                    simp only [hSUF, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hP
                                    exact ⟨_, _, _, _, hP⟩
                          obtain ⟨hBiasShape0, pt, pl, pb, pr, h5⟩ := hBiasAndPads
                          rcases hSt : attrs.strides?.getD (1, 1) with ⟨sy, sx⟩
                          rw [hSt] at h5; dsimp only at h5
                          obtain ⟨_, h6⟩ := except_ite_throw_ok h5
                          cases hInD : logicalToDims? [1, cin, hin, win] with
                          | none => rw [hInD] at h6; cases h6
                          | some inD =>
                            rw [hInD] at h6; dsimp only at h6
                            cases hOutD : logicalToDims? [1, cout, (hin + pt + pb - kh) / sy + 1,
                                (win + pl + pr - kw) / sx + 1] with
                            | none => rw [hOutD] at h6; cases h6
                            | some outD =>
                              rw [hOutD] at h6; dsimp only at h6
                              cases hGeom : checkCoreConvGeom? inD outD kh kw sy sx
                                  #[pt, pl, pb, pr] (attrs.group?.getD 1) with
                              | none => rw [hGeom] at h6; cases h6
                              | some cg =>
                                rcases cg with ⟨pt', pl', isDw⟩
                                rw [hGeom] at h6; dsimp only at h6
                                obtain ⟨hCinW, hPure⟩ := except_ite_throw_ok h6
                                cases hPure
                                clear hRes h1 hAfterKS h3 h5 h6
                                dsimp only
                                have hCinEq : inD.c = cin := by
                                  simp only [logicalToDims?] at hInD
                                  cases hC : (decide (cin > 0) && decide (hin > 0) && decide (win > 0)) with
                                  | false => simp [hC] at hInD
                                  | true => simp only [hC, ↓reduceIte, Option.some.injEq] at hInD; rw [← hInD]
                                have hCoutEq : outD.c = cout := by
                                  simp [logicalToDims?] at hOutD
                                  rw [← hOutD.2]
                                have hCinWEq : cinW = if isDw then 1 else inD.c := by
                                  rw [hCinEq]; simpa [bne_eq_false_iff_eq] using hCinW
                                have hWB : coreConvWBShapeOk w b? inD.c outD.c kh kw isDw = true := by
                                  unfold coreConvWBShapeOk
                                  rw [hW, hCoutEq, hCinWEq]
                                  cases hB : b? with
                                  | none => simp
                                  | some b =>
                                    have hBSh := hBiasShape0 b hB
                                    simp [hBSh]
                                have hInD' : logicalToDims? x.shape = some inD := hX.symm ▸ hInD
                                refine ⟨by rw [hOutD]; rfl, ?_⟩
                                let cinW' := if isDw then 1 else inD.c
                                let tx := tensorValToTensorLogical inD x hInD'
                                let readIn (ch y0 x0 : Nat) : UInt16 :=
                                  if hc : ch < inD.c ∧ y0 < inD.h ∧ x0 < inD.w then
                                    tx ⟨ch, hc.1⟩ ⟨y0, hc.2.1⟩ ⟨x0, hc.2.2⟩
                                  else 0x0000
                                let weightAt (oc ci tp : Nat) : UInt16 :=
                                  let idx := (oc * cinW' + ci) * (kh * kw) + tp
                                  if hi : idx < shapeProd w.shape then w.data ⟨idx, hi⟩ else 0x0000
                                let bWords? : Option (Array UInt16) :=
                                  b?.map fun b =>
                                    Array.ofFn (n := outD.c) fun i =>
                                      if hi : i.val < shapeProd b.shape then b.data ⟨i.val, hi⟩ else 0x0000
                                let biasAt (oc : Nat) : UInt16 :=
                                  match bWords? with
                                  | none => 0x0000
                                  | some b => b.getD oc 0x0000
                                let outT : Tensor UInt16 outD := fun ch r col =>
                                  ConvActDesc.none.eval (evalNeConvPixel inD.h inD.w cinW' kh kw
                                    sy sx pt' pl' isDw readIn weightAt biasAt ch.val r.val col.val)
                                let y : TensorVal UInt16 := tensorToTensorValLogical _ outD hOutD outT
                                refine ⟨y, ?_, rfl, fun idx => isF16NaN_q15ToFp16 _⟩
                                unfold evalCoreConvVal
                                have hFp : (DType.fp16 != DType.fp16) = false := rfl
                                have hPair : convShapePairOk x.shape [1, cout, (hin + pt + pb - kh) / sy + 1,
                                    (win + pl + pr - kw) / sx + 1]
                                    kh kw sy sx #[pt, pl, pb, pr] (attrs.group?.getD 1) = true := by
                                  rw [hX]; rfl
                                simp only [hFp, List.toList_toArray, hPair, Bool.not_true, Bool.or_self,
                                  Bool.false_eq_true, ↓reduceIte, extractConvAct?]
                                split
                                · rename_i inD2 outD2 actDesc hIn2 hOut2 hAct2
                                  have hEqIn : inD2 = inD := Option.some.inj (hIn2.symm.trans hInD')
                                  have hEqOut : outD2 = outD := Option.some.inj (hOut2.symm.trans hOutD)
                                  cases hAct2
                                  rcases hEqIn with rfl
                                  rcases hEqOut with rfl
                                  rw [hGeom]
                                  dsimp only
                                  rw [hWB]
                                  simp only [↓reduceIte, effectiveConvBias?, ConvActDesc.inputShift?]
                                  rfl
                                · rename_i hContra
                                  exact False.elim (hContra inD outD .none hInD' hOutD rfl)

private theorem evalCoreConvVal_exists_gemm
    (x w : TensorVal UInt16) (b? : Option (TensorVal UInt16)) (cin cout : Nat)
    (hXSh : x.shape = [1, cin]) (hWSh : w.shape = [cout, cin, 1, 1])
    (hBSh : ∀ b, b? = some b → b.shape = [cout])
    (hCinPos : 0 < cin) (hCoutPos : 0 < cout) :
    (logicalToDims? [1, cout]).isSome = true ∧
    ∃ y : TensorVal UInt16,
      evalCoreConvVal 1 1 1 1 #[0, 0, 0, 0] 1 .none x w b?
        { shape := #[1, cout], dtype := .fp16 } = some [y] ∧
      y.shape = [1, cout] ∧
      ∀ idx, isF16NaN (y.data idx) = false := by
  let inD : TensorDims := { c := cin, h := 1, w := 1 }
  let outD : TensorDims := { c := cout, h := 1, w := 1 }
  have hInD : logicalToDims? x.shape = some inD := by
    rw [hXSh]; unfold logicalToDims?; simp [hCinPos, inD]
  have hOutD : logicalToDims? [1, cout] = some outD := by
    unfold logicalToDims?; simp [hCoutPos, outD]
  have hGeom : checkCoreConvGeom? inD outD 1 1 1 1 #[0, 0, 0, 0] 1 = some (0, 0, false) := by
    unfold checkCoreConvGeom?; simp [inD, outD]
  have hWB : coreConvWBShapeOk w b? inD.c outD.c 1 1 false = true := by
    unfold coreConvWBShapeOk
    rw [hWSh]
    cases hB : b? with
    | none => simp [inD, outD]
    | some b =>
      have hb := hBSh b hB
      simp [inD, outD, hb]
  refine ⟨by rw [hOutD]; rfl, ?_⟩
  let tx := tensorValToTensorLogical inD x hInD
  let readIn (ch y0 x0 : Nat) : UInt16 :=
    if hc : ch < inD.c ∧ y0 < inD.h ∧ x0 < inD.w then
      tx ⟨ch, hc.1⟩ ⟨y0, hc.2.1⟩ ⟨x0, hc.2.2⟩
    else 0x0000
  let weightAt (oc ci tp : Nat) : UInt16 :=
    let idx := (oc * inD.c + ci) * (1 * 1) + tp
    if hi : idx < shapeProd w.shape then w.data ⟨idx, hi⟩ else 0x0000
  let bWords? : Option (Array UInt16) :=
    b?.map fun b =>
      Array.ofFn (n := outD.c) fun i =>
        if hi : i.val < shapeProd b.shape then b.data ⟨i.val, hi⟩ else 0x0000
  let biasAt (oc : Nat) : UInt16 :=
    match bWords? with
    | none => 0x0000
    | some b => b.getD oc 0x0000
  let outT : Tensor UInt16 outD := fun ch r col =>
    ConvActDesc.none.eval (evalNeConvPixel inD.h inD.w inD.c 1 1
      1 1 0 0 false readIn weightAt biasAt ch.val r.val col.val)
  let y : TensorVal UInt16 := tensorToTensorValLogical [1, cout] outD hOutD outT
  refine ⟨y, ?_, rfl, fun idx => isF16NaN_q15ToFp16 _⟩
  unfold evalCoreConvVal
  have hFp : (DType.fp16 != DType.fp16) = false := rfl
  have hPair : convShapePairOk x.shape [1, cout] 1 1 1 1 #[0, 0, 0, 0] 1 = true := by
    rw [hXSh]; rfl
  simp only [hFp, List.toList_toArray, hPair, Bool.not_true, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, extractConvAct?]
  split
  · rename_i inD2 outD2 actDesc hIn2 hOut2 hAct2
    have hEqIn : inD2 = inD := Option.some.inj (hIn2.symm.trans hInD)
    have hEqOut : outD2 = outD := Option.some.inj (hOut2.symm.trans hOutD)
    cases hAct2
    rcases hEqIn with rfl
    rcases hEqOut with rfl
    rw [hGeom]
    dsimp only
    rw [hWB]
    simp only [↓reduceIte, effectiveConvBias?, ConvActDesc.inputShift?]
    rfl
  · rename_i hContra
    exact False.elim (hContra inD outD .none hInD hOutD rfl)

private theorem evalConvNode_coreFp16QuantSem
    (envCore : Env CoreQuantScalar) (xVid wVid outVid : ValueId) (bVid? : Option ValueId)
    (rc : ResolvedOnnxConv) (name : String)
    (tvX tvW : TensorVal UInt16) (tvB? : Option (TensorVal UInt16)) (y : TensorVal UInt16)
    (hX : envCore xVid = some (liftFp16Tensor tvX))
    (hW : envCore wVid = some (liftFp16Tensor tvW))
    (hB : match bVid?, tvB? with
      | none, none => True
      | some bVid, some tvB => envCore bVid = some (liftFp16Tensor tvB)
      | _, _ => False)
    (hEval : evalCoreConvVal rc.kh rc.kw rc.sy rc.sx rc.pads rc.groups .none tvX tvW tvB?
      { shape := rc.outShape.toArray, dtype := .fp16 } = some [y])
    (hYSh : y.shape = rc.outShape) :
    let coreNd : IRNode CoreOp := {
      name := name
      op := .conv rc.kh rc.kw rc.sy rc.sx rc.pads rc.groups bVid?.isSome .none
      inputs := match bVid? with | none => #[xVid, wVid] | some bVid => #[xVid, wVid, bVid]
      outputs := #[(outVid, { shape := rc.outShape.toArray, dtype := .fp16 })]
    }
    evalNode coreFp16QuantSem envCore coreNd =
      some (Env.set envCore outVid (liftFp16Tensor y)) := by
  intro coreNd
  have hSm : shapesMatch [(outVid, { shape := rc.outShape.toArray, dtype := .fp16 })] [liftFp16Tensor y] = true := by
    unfold shapesMatch
    change ((y.shape == rc.outShape) && true) = true
    rw [hYSh, beq_self_eq_true]; rfl
  cases bVid? with
  | none =>
    cases tvB? with
    | some _ => cases hB
    | none =>
      unfold evalNode coreFp16QuantSem mkCoreSemantics
      dsimp only [coreNd]
      simp only [List.map_cons, List.map_nil, lookupAll, hX, hW, coreFp16QuantEvalCompute,
        Option.isSome_none, Bool.false_eq_true, ↓reduceIte, unliftFp16Tensor_liftFp16Tensor, hEval,
        Option.map_some]
      change (if shapesMatch [(outVid, { shape := rc.outShape.toArray, dtype := .fp16 })] [liftFp16Tensor y] = true then
          some (bindOutputs envCore [(outVid, { shape := rc.outShape.toArray, dtype := .fp16 })] [liftFp16Tensor y])
        else none) = some (Env.set envCore outVid (liftFp16Tensor y))
      rw [hSm]; rfl
  | some bVid =>
    cases tvB? with
    | none => cases hB
    | some tvB =>
      unfold evalNode coreFp16QuantSem mkCoreSemantics
      dsimp only [coreNd]
      simp only [List.map_cons, List.map_nil, lookupAll, hX, hW, hB, coreFp16QuantEvalCompute,
        Option.isSome_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        unliftFp16Tensor_liftFp16Tensor, hEval, Option.map_some]
      change (if shapesMatch [(outVid, { shape := rc.outShape.toArray, dtype := .fp16 })] [liftFp16Tensor y] = true then
          some (bindOutputs envCore [(outVid, { shape := rc.outShape.toArray, dtype := .fp16 })] [liftFp16Tensor y])
        else none) = some (Env.set envCore outVid (liftFp16Tensor y))
      rw [hSm]; rfl

private theorem registerOnnxInputs_rel
    (specs : List OnnxInputSpec) (surfs : List (Machine.Surface UInt16))
    (nextVid : Nat) (mp : OnnxLowerMap) (accIn : List (ValueId × String × TensorType))
    (envOnnx : OnnxValEnv) (envCore : Env CoreQuantScalar)
    (hLen : surfs.length = specs.length)
    (hSurfs : ∀ (i : Fin specs.length),
      ∃ t : Tensor UInt16 (specs[i]'i.isLt).dims,
        surfs[i.val]'(hLen.symm ▸ i.isLt) = surfaceOf (specs[i]'i.isLt).dims t)
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hEqPrev : ∀ v, v < nextVid → OnnxCoreVidEq mp envOnnx envCore v) :
    let res := registerOnnxInputs specs nextVid mp accIn
    ∃ (envOnnx' : OnnxValEnv) (envCore' : Env CoreQuantScalar),
      buildOnnxInputEnv specs surfs envOnnx = .ok envOnnx' ∧
      LowerEnvRel res.1 res.2.1 envOnnx' envCore' ∧
      (∀ v, v < res.1 → OnnxCoreVidEq res.2.1 envOnnx' envCore' v) ∧
      ((AllNonNaNAndEq mp envOnnx envCore ∧
        ∀ (i : Fin specs.length) (t : Tensor UInt16 (specs[i]'i.isLt).dims),
          surfs[i.val]'(hLen.symm ▸ i.isLt) = surfaceOf (specs[i]'i.isLt).dims t →
          ∀ ch r col, isF16NaN (t ch r col) = false) →
       AllNonNaNAndEq res.2.1 envOnnx' envCore') ∧
      (∀ v, v < nextVid → envCore' v = envCore v) ∧
      (∀ (i : Fin specs.length),
        ∃ t : Tensor UInt16 (specs[i]'i.isLt).dims,
          surfs[i.val]'(hLen.symm ▸ i.isLt) = surfaceOf (specs[i]'i.isLt).dims t ∧
          envCore' (nextVid + i.val) =
            some (liftFp16Tensor (tensorToTensorValLogical (specs[i]'i.isLt).shape
              (specs[i]'i.isLt).dims (specs[i]'i.isLt).shapeValid t))) := by
  induction specs generalizing surfs nextVid mp accIn envOnnx envCore with
  | nil =>
    cases surfs with
    | cons _ _ => simp at hLen
    | nil =>
      refine ⟨envOnnx, envCore, rfl, hRel, hEqPrev, fun h => h.1, fun _ _ => rfl, fun i => by cases i.isLt⟩
  | cons spec rest ih =>
    cases surfs with
    | nil => simp at hLen
    | cons surf srest =>
      obtain ⟨t0, hSurf0⟩ := hSurfs ⟨0, Nat.zero_lt_succ _⟩
      dsimp only [List.getElem_cons_zero] at hSurf0
      have hPresent : surfaceAllActivePresent spec.dims surf = true := by
        rw [hSurf0]; exact surfaceAllActivePresent_surfaceOf spec.dims t0
      have hRead : surfaceReadTensor spec.dims surf = t0 := by
        rw [hSurf0]; exact surfaceReadTensor_surfaceOf spec.dims t0
      let tv0 : TensorVal UInt16 := tensorToTensorValLogical spec.shape spec.dims spec.shapeValid t0
      let envOnnx1 : OnnxValEnv := (spec.name, tv0) :: envOnnx
      let envCore1 : Env CoreQuantScalar := Env.set envCore nextVid (liftFp16Tensor tv0)
      let mp1 : OnnxLowerMap := (spec.name, nextVid, spec.shape, false) :: mp
      have hRel1 : LowerEnvRel (nextVid + 1) mp1 envOnnx1 envCore1 := by
        refine ⟨fun nm => ?_, fun nm vid sh isC hLu => ?_, fun v hv => ?_⟩
        · unfold lookupLowerMap onnxValEnvLookup
          by_cases hEq : (spec.name == nm) = true
          · simp [hEq]
          · have hF : (spec.name == nm) = false := Bool.eq_false_iff.mpr hEq
            simp [hF, hRel.1 nm]
        · unfold lookupLowerMap at hLu
          by_cases hEq : (spec.name == nm) = true
          · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
            rcases hLu with ⟨rfl, rfl, rfl⟩
            refine ⟨Nat.lt_succ_self _, tv0, tv0, ?_, ?_, rfl, rfl, fun _ => by rw [spec.shapeValid]; rfl⟩
            · unfold onnxValEnvLookup; simp [hEq]
            · simp [envCore1, Env.set]
          · have hF : (spec.name == nm) = false := Bool.eq_false_iff.mpr hEq
            rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
            obtain ⟨hLt, tvO, tvC, hOnnx, hCoreV, hShO, hShC, hDims⟩ := hRel.2.1 nm vid sh isC hLu
            refine ⟨Nat.lt_succ_of_lt hLt, tvO, tvC, ?_, ?_, hShO, hShC, hDims⟩
            · unfold onnxValEnvLookup; simp [hF, hOnnx]
            · simp only [envCore1, Env.set]
              have hNe : (vid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hLt)
              rw [hNe]; exact hCoreV
        · simp only [envCore1, Env.set]
          have hNe : (v == nextVid) = false := beq_false_of_ne (Nat.ne_of_gt hv)
          rw [hNe]; exact hRel.2.2 v (Nat.le_of_succ_le hv)
      have hEq1 : ∀ v, v < nextVid + 1 → OnnxCoreVidEq mp1 envOnnx1 envCore1 v := by
        intro v hv nm sh isC hLu
        unfold lookupLowerMap at hLu
        by_cases hEq : (spec.name == nm) = true
        · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
          rcases hLu with ⟨rfl, rfl, rfl⟩
          refine ⟨tv0, ?_, ?_⟩
          · unfold onnxValEnvLookup; simp [hEq]
          · simp [envCore1, Env.set]
        · have hF : (spec.name == nm) = false := Bool.eq_false_iff.mpr hEq
          rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
          have hLt : v < nextVid := (hRel.2.1 nm v sh isC hLu).1
          obtain ⟨tv, hO, hC⟩ := hEqPrev v hLt nm sh isC hLu
          refine ⟨tv, ?_, ?_⟩
          · unfold onnxValEnvLookup; simp [hF, hO]
          · simp only [envCore1, Env.set]
            have hNe : (v == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hLt)
            rw [hNe]; exact hC
      have hLen' : srest.length = rest.length := by simpa using hLen
      have hSurfs' : ∀ (i : Fin rest.length),
          ∃ t : Tensor UInt16 (rest[i]'i.isLt).dims,
            srest[i.val]'(hLen'.symm ▸ i.isLt) = surfaceOf (rest[i]'i.isLt).dims t :=
        fun i => hSurfs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      obtain ⟨envOnnx', envCore', hBuildRest, hRel', hEqRest, hNNRest, hPres', hAtRest⟩ :=
        ih srest (nextVid + 1) mp1
          ((nextVid, spec.name, { shape := spec.shape.toArray, dtype := .fp16 }) :: accIn)
          envOnnx1 envCore1 hLen' hSurfs' hRel1 hEq1
      refine ⟨envOnnx', envCore', ?_, hRel', hEqRest, fun hNN => ?_, fun v hv => ?_, fun i => ?_⟩
      · unfold buildOnnxInputEnv
        simp only [hPresent, ↓reduceIte, hRead]
        exact hBuildRest
      · apply hNNRest
        refine ⟨fun nm vid sh isC hLu => ?_, fun i t hSt => hNN.2 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ t hSt⟩
        unfold lookupLowerMap at hLu
        by_cases hEq : (spec.name == nm) = true
        · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
          rcases hLu with ⟨rfl, rfl, rfl⟩
          refine ⟨tv0, ?_, ?_, fun _ idx => hNN.2 ⟨0, Nat.zero_lt_succ _⟩ t0 hSurf0 _ _ _⟩
          · unfold onnxValEnvLookup; simp [hEq]
          · simp [envCore1, Env.set]
        · have hF : (spec.name == nm) = false := Bool.eq_false_iff.mpr hEq
          rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
          have hLt : vid < nextVid := (hRel.2.1 nm vid sh isC hLu).1
          obtain ⟨tv, hO, hC, hN⟩ := hNN.1 nm vid sh isC hLu
          refine ⟨tv, ?_, ?_, hN⟩
          · unfold onnxValEnvLookup; simp [hF, hO]
          · simp only [envCore1, Env.set]
            have hNe : (vid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hLt)
            rw [hNe]; exact hC
      · rw [hPres' v (Nat.lt_succ_of_lt hv)]
        simp only [envCore1, Env.set]
        have hNe : (v == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hv)
        simp [hNe]
      · cases i with
        | mk k hk =>
          cases k with
          | zero =>
            refine ⟨t0, hSurf0, ?_⟩
            rw [Nat.add_zero, hPres' nextVid (Nat.lt_succ_self _)]
            simp only [envCore1, Env.set, beq_self_eq_true, ↓reduceIte]
            rfl
          | succ k' =>
            obtain ⟨tk, hSk, hCk⟩ := hAtRest ⟨k', Nat.lt_of_succ_lt_succ hk⟩
            refine ⟨tk, hSk, ?_⟩
            have hIdxEq : nextVid + (k' + 1) = (nextVid + 1) + k' := by omega
            rw [hIdxEq]
            exact hCk

private theorem registerOnnxInputs_mapConstInv
    (specs : List OnnxInputSpec) (nextVid : Nat) (mp : OnnxLowerMap)
    (accIn : List (ValueId × String × TensorType))
    (isConstVid : ValueId → Prop)
    (hPrev : MapConstInv isConstVid mp)
    (hNotC : ∀ v, nextVid ≤ v → v < nextVid + specs.length → ¬ isConstVid v) :
    MapConstInv isConstVid (registerOnnxInputs specs nextVid mp accIn).2.1 := by
  induction specs generalizing nextVid mp accIn with
  | nil => exact hPrev
  | cons spec rest ih =>
    unfold registerOnnxInputs
    apply ih (nextVid + 1) ((spec.name, nextVid, spec.shape, false) :: mp) _ _ (fun v hLo hHi =>
      hNotC v (Nat.le_of_succ_le hLo) (by simp; omega))
    intro nm vid sh isC hLu
    unfold lookupLowerMap at hLu
    by_cases hEq : (spec.name == nm) = true
    · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
      rcases hLu with ⟨rfl, rfl, rfl⟩
      exact ⟨(fun h => by cases h), fun hC => absurd hC (hNotC nextVid (Nat.le_refl _) (by simp))⟩
    · have hF : (spec.name == nm) = false := Bool.eq_false_iff.mpr hEq
      rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
      exact hPrev nm vid sh isC hLu

private theorem registerOnnxInitializers_sim
    (inits : List OnnxInitSpec) (nextVid : Nat) (mp : OnnxLowerMap)
    (acc : List (IRNode CoreOp))
    (envOnnx : OnnxValEnv) (envCore : Env CoreQuantScalar)
    (isConstVid : ValueId → Prop)
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hEqPrev : ∀ v, v < nextVid → OnnxCoreVidEq mp envOnnx envCore v)
    (hAccSup : SupportedCoreNodes isConstVid acc)
    (hMapPrev : MapConstInv isConstVid mp)
    (hInC : ∀ v, nextVid ≤ v → v < nextVid + inits.length → isConstVid v) :
    let res := registerOnnxInitializers inits nextVid mp acc
    res.1 = nextVid + inits.length ∧
    SupportedCoreNodes isConstVid res.2.2 ∧
    MapConstInv isConstVid res.2.1 ∧
    ∃ (initNodes : List (IRNode CoreOp)) (envCore' : Env CoreQuantScalar),
      res.2.2.reverse = acc.reverse ++ initNodes ∧
      (∀ nd ∈ initNodes, ¬ IsPurePeCoreOp nd.op) ∧
      evalNodes coreFp16QuantSem envCore initNodes = some envCore' ∧
      LowerEnvRel res.1 res.2.1 (buildOnnxInitEnv inits envOnnx) envCore' ∧
      (∀ v, v < res.1 → OnnxCoreVidEq res.2.1 (buildOnnxInitEnv inits envOnnx) envCore' v) ∧
      (AllNonNaNAndEq mp envOnnx envCore →
        AllNonNaNAndEq res.2.1 (buildOnnxInitEnv inits envOnnx) envCore') := by
  induction inits generalizing nextVid mp acc envOnnx envCore with
  | nil =>
    refine ⟨by simp [registerOnnxInitializers], hAccSup, hMapPrev, [], envCore,
      by simp [registerOnnxInitializers], (fun _ hm => by cases hm), rfl, hRel, hEqPrev, id⟩
  | cons spec rest ih =>
    let words := f16BytesToWords spec.fp16Bytes
    let tv0 : TensorVal UInt16 := {
      shape := spec.shape
      data := fun idx => words.getD idx.val 0x0000
    }
    let coreNd : IRNode CoreOp := {
      name := spec.name
      op := .const (.fp16 spec.fp16Bytes)
      inputs := #[]
      outputs := #[(nextVid, { shape := spec.shape.toArray, dtype := .fp16 })]
    }
    let mp1 : OnnxLowerMap := (spec.name, nextVid, spec.shape, true) :: mp
    let envOnnx1 : OnnxValEnv := (spec.name, tv0) :: envOnnx
    let envCore1 : Env CoreQuantScalar := Env.set envCore nextVid (liftFp16Tensor tv0)
    have hEval0 : evalNode coreFp16QuantSem envCore coreNd = some envCore1 :=
      evalConstNode_coreFp16QuantSem envCore nextVid spec
    have hRel1 : LowerEnvRel (nextVid + 1) mp1 envOnnx1 envCore1 := by
      refine ⟨fun nm => ?_, fun nm vid sh isC hLu => ?_, fun v hv => ?_⟩
      · unfold lookupLowerMap onnxValEnvLookup
        by_cases hEq : (spec.name == nm) = true
        · simp [hEq]
        · have hF : (spec.name == nm) = false := Bool.eq_false_iff.mpr hEq
          simp [hF, hRel.1 nm]
      · unfold lookupLowerMap at hLu
        by_cases hEq : (spec.name == nm) = true
        · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
          rcases hLu with ⟨rfl, rfl, rfl⟩
          refine ⟨Nat.lt_succ_self _, tv0, tv0, ?_, ?_, rfl, rfl, fun hF => by cases hF⟩
          · unfold onnxValEnvLookup; simp [hEq]
          · simp [envCore1, Env.set]
        · have hF : (spec.name == nm) = false := Bool.eq_false_iff.mpr hEq
          rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
          obtain ⟨hLt, tvO, tvC, hO, hC, hSO, hSC, hD⟩ := hRel.2.1 nm vid sh isC hLu
          refine ⟨Nat.lt_succ_of_lt hLt, tvO, tvC, ?_, ?_, hSO, hSC, hD⟩
          · unfold onnxValEnvLookup; simp [hF, hO]
          · simp only [envCore1, Env.set]
            have hNe : (vid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hLt)
            rw [hNe]; exact hC
      · simp only [envCore1, Env.set]
        have hNe : (v == nextVid) = false := beq_false_of_ne (Nat.ne_of_gt hv)
        rw [hNe]; exact hRel.2.2 v (Nat.le_of_succ_le hv)
    have hEq1 : ∀ v, v < nextVid + 1 → OnnxCoreVidEq mp1 envOnnx1 envCore1 v := by
      intro v hv nm sh isC hLu
      unfold lookupLowerMap at hLu
      by_cases hEq : (spec.name == nm) = true
      · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
        rcases hLu with ⟨rfl, rfl, rfl⟩
        refine ⟨tv0, ?_, ?_⟩
        · unfold onnxValEnvLookup; simp [hEq]
        · simp [envCore1, Env.set]
      · have hF : (spec.name == nm) = false := Bool.eq_false_iff.mpr hEq
        rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
        have hLt : v < nextVid := (hRel.2.1 nm v sh isC hLu).1
        obtain ⟨tv, hO, hC⟩ := hEqPrev v hLt nm sh isC hLu
        refine ⟨tv, ?_, ?_⟩
        · unfold onnxValEnvLookup; simp [hF, hO]
        · simp only [envCore1, Env.set]
          have hNe : (v == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hLt)
          rw [hNe]; exact hC
    have hNdSup : SupportedCoreNode isConstVid coreNd := by
      refine Or.inr (Or.inr (Or.inl ⟨spec.fp16Bytes, rfl, fun outId outTy hO => ?_⟩))
      have hOL := congrArg Array.toList hO
      simp only [coreNd, List.cons.injEq, Prod.mk.injEq, and_true] at hOL
      rcases hOL with ⟨rfl, _⟩
      exact hInC nextVid (Nat.le_refl _) (by simp)
    have hAcc1 : SupportedCoreNodes isConstVid (coreNd :: acc) := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hM
      · exact hNdSup
      · exact hAccSup x hM
    have hMap1 : MapConstInv isConstVid mp1 := by
      intro nm vid sh isC hLu
      unfold lookupLowerMap at hLu
      by_cases hEq : (spec.name == nm) = true
      · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
        rcases hLu with ⟨rfl, rfl, rfl⟩
        exact ⟨fun _ => hInC nextVid (Nat.le_refl _) (by simp), fun _ => rfl⟩
      · have hF : (spec.name == nm) = false := Bool.eq_false_iff.mpr hEq
        rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
        exact hMapPrev nm vid sh isC hLu
    obtain ⟨hNxtRest, hSupRest, hMapRest, restNodes, envCore', hRevEq, hNoSubRest, hEvalRest, hRel', hEq', hNNRest⟩ :=
      ih (nextVid + 1) mp1 (coreNd :: acc) envOnnx1 envCore1 hRel1 hEq1 hAcc1 hMap1
        (fun v hLo hHi => hInC v (Nat.le_of_succ_le hLo) (by simp; omega))
    refine ⟨by unfold registerOnnxInitializers; rw [hNxtRest]; simp; omega,
      hSupRest, hMapRest, coreNd :: restNodes, envCore', ?_, ?_, ?_, hRel', hEq', ?_⟩
    · simpa [registerOnnxInitializers, List.reverse_cons, List.append_assoc] using hRevEq
    · intro x hx hPe
      rcases List.mem_cons.mp hx with rfl | hM
      · rcases hPe with ⟨_, _, h⟩ | h | ⟨_, h⟩ <;> cases h
      · exact hNoSubRest x hM hPe
    · unfold evalNodes; rw [hEval0]; exact hEvalRest
    · intro hNN
      apply hNNRest
      intro nm vid sh isC hLu
      unfold lookupLowerMap at hLu
      by_cases hEq : (spec.name == nm) = true
      · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
        rcases hLu with ⟨rfl, rfl, rfl⟩
        refine ⟨tv0, ?_, ?_, fun hF => by cases hF⟩
        · unfold onnxValEnvLookup; simp [hEq]
        · simp [envCore1, Env.set]
      · have hF : (spec.name == nm) = false := Bool.eq_false_iff.mpr hEq
        rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
        have hLt : vid < nextVid := (hRel.2.1 nm vid sh isC hLu).1
        obtain ⟨tv, hO, hC, hN⟩ := hNN nm vid sh isC hLu
        refine ⟨tv, ?_, ?_, hN⟩
        · unfold onnxValEnvLookup; simp [hF, hO]
        · simp only [envCore1, Env.set]
          have hNe : (vid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hLt)
          rw [hNe]; exact hC

private def InitEnvMatch (inits : List OnnxInitSpec) (envOnnx : OnnxValEnv) : Prop :=
  ∀ name spec, lookupOnnxInitSpec inits name = some spec →
    onnxValEnvLookup envOnnx name = some {
      shape := spec.shape
      data := fun idx => (f16BytesToWords spec.fp16Bytes).getD idx.val 0x0000
    }

private theorem initEnvMatch_cons {inits : List OnnxInitSpec} {envOnnx : OnnxValEnv}
    {outName : String} {y : TensorVal UInt16}
    (hInit : InitEnvMatch inits envOnnx)
    (hFresh : (onnxValEnvLookup envOnnx outName).isSome = false) :
    InitEnvMatch inits ((outName, y) :: envOnnx) := by
  intro nm spec hLu
  have hOld := hInit nm spec hLu
  unfold onnxValEnvLookup
  by_cases hEq : (outName == nm) = true
  · have hNm : outName = nm := beq_iff_eq.mp hEq
    rw [hNm, hOld] at hFresh; simp at hFresh
  · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
    simp [hF, hOld]

private theorem extractOnnxInitSpecsAux_not_in_seen
    {ts : List OnnxTensor} {seen : List String} {specs : List OnnxInitSpec}
    (h : extractOnnxInitSpecsAux ts seen = .ok specs) :
    ∀ s ∈ specs, ¬ (s.name ∈ seen) := by
  induction ts generalizing seen specs with
  | nil => unfold extractOnnxInitSpecsAux at h; cases h; intro _ hm; cases hm
  | cons t rest ih =>
    unfold extractOnnxInitSpecsAux at h
    obtain ⟨spec, _, h1⟩ := except_bind_ok h
    obtain ⟨hNotSeen, h2⟩ := except_ite_throw_ok h1
    obtain ⟨tail, hTail, hPure⟩ := except_bind_ok h2
    cases hPure
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hMemTail
    · simpa [List.contains_eq_mem] using hNotSeen
    · have hN := ih hTail s hMemTail
      exact fun hm => hN (List.mem_cons_of_mem _ hm)

private theorem extractOnnxInitSpecsAux_nodup
    {ts : List OnnxTensor} {seen : List String} {specs : List OnnxInitSpec}
    (h : extractOnnxInitSpecsAux ts seen = .ok specs) :
    (specs.map (·.name)).Nodup := by
  induction ts generalizing seen specs with
  | nil => unfold extractOnnxInitSpecsAux at h; cases h; exact List.nodup_nil
  | cons t rest ih =>
    unfold extractOnnxInitSpecsAux at h
    obtain ⟨spec, _, h1⟩ := except_bind_ok h
    obtain ⟨_, h2⟩ := except_ite_throw_ok h1
    obtain ⟨tail, hTail, hPure⟩ := except_bind_ok h2
    cases hPure
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hTail⟩
    intro hIn
    rw [List.mem_map] at hIn
    rcases hIn with ⟨s, hsMem, hsEq⟩
    have hNotIn := extractOnnxInitSpecsAux_not_in_seen hTail s hsMem
    exact hNotIn (by rw [hsEq]; exact List.mem_cons_self)

private theorem onnxValEnvLookup_buildOnnxInitEnv_pres
    (inits : List OnnxInitSpec) (acc : OnnxValEnv) (nm : String)
    (hNotIn : nm ∉ inits.map (·.name)) :
    onnxValEnvLookup (buildOnnxInitEnv inits acc) nm = onnxValEnvLookup acc nm := by
  induction inits generalizing acc with
  | nil => rfl
  | cons spec rest ih =>
    have hNe : spec.name ≠ nm := fun heq => hNotIn (by simp [heq])
    have hNotRest : nm ∉ rest.map (·.name) := fun hm => hNotIn (List.mem_cons_of_mem _ hm)
    unfold buildOnnxInitEnv
    rw [ih _ hNotRest]
    have hF : (spec.name == nm) = false := beq_false_of_ne hNe
    simp only [onnxValEnvLookup, hF, Bool.false_eq_true, ↓reduceIte]

private theorem buildOnnxInitEnv_initEnvMatch
    (inits : List OnnxInitSpec) (acc : OnnxValEnv)
    (hNodup : (inits.map (·.name)).Nodup) :
    InitEnvMatch inits (buildOnnxInitEnv inits acc) := by
  induction inits generalizing acc with
  | nil => intro _ _ h; cases h
  | cons spec rest ih =>
    rw [List.map_cons, List.nodup_cons] at hNodup
    intro nm sp hLu
    unfold lookupOnnxInitSpec at hLu
    by_cases hEq : (spec.name == nm) = true
    · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq] at hLu
      subst hLu
      have hNmEq : spec.name = nm := beq_iff_eq.mp hEq
      unfold buildOnnxInitEnv
      rw [onnxValEnvLookup_buildOnnxInitEnv_pres rest _ nm (hNmEq ▸ hNodup.1)]
      unfold onnxValEnvLookup
      simp [hEq]
    · have hF : (spec.name == nm) = false := Bool.eq_false_iff.mpr hEq
      rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
      unfold buildOnnxInitEnv
      exact ih _ hNodup.2 nm sp hLu

private theorem lowerOnnxNodes_sim
    (inits : List OnnxInitSpec) (nodes : List OnnxNode)
    (nextVid nextVid' : Nat) (mp mp' : OnnxLowerMap)
    (acc coreNodes : List (IRNode CoreOp))
    (envOnnx : OnnxValEnv) (envCore : Env CoreQuantScalar)
    (hLower : lowerOnnxNodes inits nextVid mp nodes acc = .ok (nextVid', mp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx) :
    ∃ (envOnnx' : OnnxValEnv) (envCore' : Env CoreQuantScalar) (newNodes : List (IRNode CoreOp)),
      coreNodes = acc.reverse ++ newNodes ∧
      evalOnnxNodes envOnnx nodes = .ok envOnnx' ∧
      evalNodes coreFp16QuantSem envCore newNodes = some envCore' ∧
      LowerEnvRel nextVid' mp' envOnnx' envCore' ∧
      (AllNonNaNAndEq mp envOnnx envCore → AllNonNaNAndEq mp' envOnnx' envCore') ∧
      (∀ v, v < nextVid → envCore' v = envCore v) ∧
      (∀ nm vid sh isC, lookupLowerMap mp nm = some (vid, sh, isC) →
        lookupLowerMap mp' nm = some (vid, sh, isC) ∧
        onnxValEnvLookup envOnnx' nm = onnxValEnvLookup envOnnx nm) ∧
      (∀ v, v < nextVid → OnnxCoreVidEq mp envOnnx envCore v → OnnxCoreVidEq mp' envOnnx' envCore' v) ∧
      (∀ coreNd ∈ newNodes, ∀ bop, IsSupportedPeBin bop → coreNd.op = .elemBinary bop →
        ∀ x z out outTy, coreNd.inputs = #[x, z] → coreNd.outputs = #[(out, outTy)] →
        OnnxCoreVidEq mp' envOnnx' envCore' x →
        OnnxCoreVidEq mp' envOnnx' envCore' z →
        OnnxCoreVidEq mp' envOnnx' envCore' out) ∧
      (∀ coreNd ∈ newNodes, coreNd.op = .reduce .mean #[2, 3] true 0 →
        ∀ x out outTy, coreNd.inputs = #[x] → coreNd.outputs = #[(out, outTy)] →
        OnnxCoreVidEq mp' envOnnx' envCore' x →
        OnnxCoreVidEq mp' envOnnx' envCore' out) ∧
      ReshapePreserves (OnnxCoreVidEq mp' envOnnx' envCore') newNodes := by
  induction nodes generalizing nextVid mp acc envOnnx envCore with
  | nil =>
    unfold lowerOnnxNodes at hLower
    cases hLower
    refine ⟨envOnnx, envCore, [], by simp, rfl, rfl, hRel, id,
      fun _ _ => rfl, fun _ _ _ _ h => ⟨h, rfl⟩, fun _ _ h => h,
      (fun _ hm => by cases hm), (fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩
  | cons nd rest ih =>
    unfold lowerOnnxNodes at hLower
    obtain ⟨⟨nv1, mp1, coreNds⟩, hStep, hTail⟩ := except_bind_ok hLower
    have hStepUnf := hStep
    unfold lowerOnnxNode at hStepUnf
    obtain ⟨hDomOk, hS1⟩ := except_ite_throw_ok hStepUnf
    have hBinStep : ∀ (opName : String) (bop : ElemBinaryOp) (coreNd : IRNode CoreOp),
        coreNds = [coreNd] →
        IsSupportedPeBin bop →
        evalOnnxNode envOnnx nd = evalOnnxPeBinary opName bop envOnnx nd →
        lowerOnnxPeBinary opName bop nextVid mp nd = .ok (nv1, mp1, coreNd) →
        ∃ (envOnnx' : OnnxValEnv) (envCore' : Env CoreQuantScalar) (newNodes : List (IRNode CoreOp)),
          coreNodes = acc.reverse ++ newNodes ∧
          evalOnnxNodes envOnnx (nd :: rest) = .ok envOnnx' ∧
          evalNodes coreFp16QuantSem envCore newNodes = some envCore' ∧
          LowerEnvRel nextVid' mp' envOnnx' envCore' ∧
          (AllNonNaNAndEq mp envOnnx envCore → AllNonNaNAndEq mp' envOnnx' envCore') ∧
          (∀ v, v < nextVid → envCore' v = envCore v) ∧
          (∀ nm vid sh isC, lookupLowerMap mp nm = some (vid, sh, isC) →
            lookupLowerMap mp' nm = some (vid, sh, isC) ∧
            onnxValEnvLookup envOnnx' nm = onnxValEnvLookup envOnnx nm) ∧
          (∀ v, v < nextVid → OnnxCoreVidEq mp envOnnx envCore v → OnnxCoreVidEq mp' envOnnx' envCore' v) ∧
          (∀ cNd ∈ newNodes, ∀ bop', IsSupportedPeBin bop' → cNd.op = .elemBinary bop' →
            ∀ x z out outTy, cNd.inputs = #[x, z] → cNd.outputs = #[(out, outTy)] →
            OnnxCoreVidEq mp' envOnnx' envCore' x →
            OnnxCoreVidEq mp' envOnnx' envCore' z →
            OnnxCoreVidEq mp' envOnnx' envCore' out) ∧
          (∀ cNd ∈ newNodes, cNd.op = .reduce .mean #[2, 3] true 0 →
            ∀ x out outTy, cNd.inputs = #[x] → cNd.outputs = #[(out, outTy)] →
            OnnxCoreVidEq mp' envOnnx' envCore' x →
            OnnxCoreVidEq mp' envOnnx' envCore' out) ∧
          ReshapePreserves (OnnxCoreVidEq mp' envOnnx' envCore') newNodes := by
      intro opName bop coreNd hEqNds hBop hEvalOnnxEq hBinOk
      subst hEqNds
      dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append] at hTail
      unfold lowerOnnxPeBinary at hBinOk
      obtain ⟨hArity, hS2⟩ := except_ite_throw_ok hBinOk
      obtain ⟨hAttrs, hS3⟩ := except_ite_throw_ok hS2
      obtain ⟨hOutNonEmpty, hS4⟩ := except_ite_throw_ok hS3
      obtain ⟨hNotDup, hS5⟩ := except_ite_throw_ok hS4
      cases hLuL : lookupLowerMap mp nd.inputs[0]! with
      | none => simp [hLuL] at hS5
      | some pL =>
        rcases pL with ⟨lhsVid, lhsShape, lhsIsC⟩
        simp only [hLuL] at hS5
        cases hLuR : lookupLowerMap mp nd.inputs[1]! with
        | none => simp [hLuR] at hS5
        | some pR =>
          rcases pR with ⟨rhsVid, rhsShape, rhsIsC⟩
          simp only [hLuR] at hS5
          obtain ⟨_, hS5'⟩ := except_ite_throw_ok hS5
          cases hBcast : onnxBroadcastShape? lhsShape rhsShape with
          | none => simp [hBcast] at hS5'
          | some outShape =>
            simp only [hBcast] at hS5'
            cases hOutD : logicalToDims? outShape with
            | none => simp [hOutD] at hS5'
            | some outD =>
              simp only [hOutD] at hS5'
              cases hLhsD : alignToLogical? lhsShape outShape with
              | none => simp [hLhsD] at hS5'
              | some lhsD =>
                simp only [hLhsD] at hS5'
                cases hRhsD : alignToLogical? rhsShape outShape with
                | none => simp [hRhsD] at hS5'
                | some rhsD =>
                  simp only [hRhsD] at hS5'
                  obtain ⟨hGeomOk, hS6⟩ := except_ite_throw_ok hS5'
                  cases hS6
                  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false'] at hGeomOk
                  obtain ⟨hRankEq, hBcTrue⟩ := hGeomOk
                  obtain ⟨hLhsLt, tvLO, tvLC, hOnnxL, hCoreL, hShLO, hShLC, _⟩ :=
                    hRel.2.1 nd.inputs[0]! lhsVid lhsShape lhsIsC hLuL
                  obtain ⟨hRhsLt, tvRO, tvRC, hOnnxR, hCoreR, hShRO, hShRC, _⟩ :=
                    hRel.2.1 nd.inputs[1]! rhsVid rhsShape rhsIsC hLuR
                  obtain ⟨yOnnx, hEvalBinO, hYOnnxSh, hYOnnxNN⟩ :=
                    evalCoreBinaryVal_pe_exists bop hBop tvLO tvRO outShape outD lhsD rhsD hOutD
                      (hShLO.symm ▸ hLhsD) (hShRO.symm ▸ hRhsD)
                      (by rw [hShLO, hShRO]; exact hRankEq) hBcTrue
                  obtain ⟨yCore, hEvalBinC, hYCoreSh, _⟩ :=
                    evalCoreBinaryVal_pe_exists bop hBop tvLC tvRC outShape outD lhsD rhsD hOutD
                      (hShLC.symm ▸ hLhsD) (hShRC.symm ▸ hRhsD)
                      (by rw [hShLC, hShRC]; exact hRankEq) hBcTrue
                  let outName := nd.outputs[0]!
                  have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
                    rw [← hRel.1 outName]
                    exact hNotDup
                  have hEvalNd : evalOnnxNode envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) := by
                    rw [hEvalOnnxEq]
                    unfold evalOnnxPeBinary
                    simp only [bind, Except.bind, hArity, hAttrs, hOutNonEmpty]
                    have hBcastO : onnxBroadcastShape? tvLO.shape tvRO.shape = some outShape := by
                      rw [hShLO, hShRO]; exact hBcast
                    simp only [outName, hNotDupOnnx, Bool.false_eq_true, ↓reduceIte,
                      hOnnxL, hOnnxR, hBcastO, hEvalBinO, pure, Except.pure]
                  let envCore1 := Env.set envCore nextVid (liftFp16Tensor yCore)
                  let coreNdDef : IRNode CoreOp := {
                    name := if nd.name.isEmpty then outName else nd.name
                    op := .elemBinary bop
                    inputs := #[lhsVid, rhsVid]
                    outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
                  }
                  have hEvalCoreNd : evalNode coreFp16QuantSem envCore coreNdDef = some envCore1 :=
                    evalPeBinaryNode_coreFp16QuantSem bop envCore lhsVid rhsVid nextVid outShape
                      (if nd.name.isEmpty then outName else nd.name) tvLC tvRC yCore
                      hCoreL hCoreR hEvalBinC hYCoreSh
                  let mp1Def : OnnxLowerMap := (outName, nextVid, outShape, false) :: mp
                  let envOnnx1 : OnnxValEnv := (outName, yOnnx) :: envOnnx
                  have hRel1 : LowerEnvRel (nextVid + 1) mp1Def envOnnx1 envCore1 := by
                    refine ⟨fun nm => ?_, fun nm vid sh isC hLu1 => ?_, fun v hv => ?_⟩
                    · unfold lookupLowerMap onnxValEnvLookup
                      by_cases hEq : (outName == nm) = true
                      · simp [hEq]
                      · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
                        simp [hF, hRel.1 nm]
                    · unfold lookupLowerMap at hLu1
                      by_cases hEq : (outName == nm) = true
                      · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
                        rcases hLu1 with ⟨rfl, rfl, rfl⟩
                        refine ⟨Nat.lt_succ_self _, yOnnx, yCore, ?_, ?_, hYOnnxSh, hYCoreSh, fun _ => by rw [hOutD]; rfl⟩
                        · unfold onnxValEnvLookup; simp [hEq]
                        · simp [envCore1, Env.set]
                      · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
                        rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
                        obtain ⟨hLt, tvO, tvC, hO, hC, hSO, hSC, hD⟩ := hRel.2.1 nm vid sh isC hLu1
                        refine ⟨Nat.lt_succ_of_lt hLt, tvO, tvC, ?_, ?_, hSO, hSC, hD⟩
                        · unfold onnxValEnvLookup; simp [hF, hO]
                        · simp only [envCore1, Env.set]
                          have hNe : (vid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hLt)
                          rw [hNe]; exact hC
                    · simp only [envCore1, Env.set]
                      have hNe : (v == nextVid) = false := beq_false_of_ne (Nat.ne_of_gt hv)
                      rw [hNe]; exact hRel.2.2 v (Nat.le_of_succ_le hv)
                  obtain ⟨envOnnx', envCore', restNew, hEqAcc, hEvalRest, hCoreRest, hRel',
                    hNNRest, hCorePres, hMapPres, hVidPres, hSubRest, hRedRest, hReshRest⟩ :=
                    ih (nextVid + 1) mp1Def (coreNdDef :: acc) envOnnx1 envCore1 hTail hRel1
                      (initEnvMatch_cons hInit hNotDupOnnx)
                  have hOutNeOfMem : ∀ nm vid sh isC, lookupLowerMap mp nm = some (vid, sh, isC) → (outName == nm) = false := by
                    intro nm vid sh isC hM
                    cases hEq : (outName == nm) with
                    | false => rfl
                    | true =>
                      have hNmEq : outName = nm := beq_iff_eq.mp hEq
                      have hND : (lookupLowerMap mp outName).isSome = false := hNotDup
                      rw [hNmEq, hM] at hND; simp at hND
                  have hYEqOfInputEq : tvLO = tvLC → tvRO = tvRC → yCore = yOnnx := by
                    intro hLE hRE
                    subst hLE; subst hRE
                    have hS := Option.some.inj (hEvalBinC.symm.trans hEvalBinO)
                    cases hS; rfl
                  refine ⟨envOnnx', envCore', coreNdDef :: restNew, ?_, ?_, ?_, hRel', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · simpa [List.reverse_cons, List.append_assoc] using hEqAcc
                  · unfold evalOnnxNodes
                    simp only [bind, Except.bind, hEvalNd]
                    exact hEvalRest
                  · unfold evalNodes
                    rw [hEvalCoreNd]; exact hCoreRest
                  · intro hNN
                    apply hNNRest
                    obtain ⟨tvLEq, hOLEq, hCLEq, _⟩ := hNN nd.inputs[0]! lhsVid lhsShape lhsIsC hLuL
                    obtain ⟨tvREq, hOREq, hCREq, _⟩ := hNN nd.inputs[1]! rhsVid rhsShape rhsIsC hLuR
                    have hLOEq : tvLO = tvLEq := Option.some.inj (hOnnxL.symm.trans hOLEq)
                    have hLCEq : tvLC = tvLEq := by
                      have hUn := congrArg unliftFp16Tensor? (Option.some.inj (hCoreL.symm.trans hCLEq))
                      rw [unliftFp16Tensor_liftFp16Tensor, unliftFp16Tensor_liftFp16Tensor] at hUn
                      exact Option.some.inj hUn
                    have hROEq : tvRO = tvREq := Option.some.inj (hOnnxR.symm.trans hOREq)
                    have hRCEq : tvRC = tvREq := by
                      have hUn := congrArg unliftFp16Tensor? (Option.some.inj (hCoreR.symm.trans hCREq))
                      rw [unliftFp16Tensor_liftFp16Tensor, unliftFp16Tensor_liftFp16Tensor] at hUn
                      exact Option.some.inj hUn
                    have hYEq : yCore = yOnnx := hYEqOfInputEq (hLOEq.trans hLCEq.symm) (hROEq.trans hRCEq.symm)
                    intro nm vid sh isC hLu1
                    unfold lookupLowerMap at hLu1
                    by_cases hEq : (outName == nm) = true
                    · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
                      rcases hLu1 with ⟨rfl, rfl, rfl⟩
                      refine ⟨yOnnx, ?_, ?_, fun _ => hYOnnxNN⟩
                      · unfold onnxValEnvLookup; simp [hEq]
                      · simp [envCore1, Env.set, hYEq]
                    · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
                      rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
                      have hLt : vid < nextVid := (hRel.2.1 nm vid sh isC hLu1).1
                      obtain ⟨tv, hO, hC, hN⟩ := hNN nm vid sh isC hLu1
                      refine ⟨tv, ?_, ?_, hN⟩
                      · unfold onnxValEnvLookup; simp [hF, hO]
                      · simp only [envCore1, Env.set]
                        have hNe : (vid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hLt)
                        rw [hNe]; exact hC
                  · intro v hv
                    rw [hCorePres v (Nat.lt_succ_of_lt hv)]
                    simp only [envCore1, Env.set]
                    have hNe : (v == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hv)
                    rw [hNe]; rfl
                  · intro nm vid sh isC hM
                    have hF := hOutNeOfMem nm vid sh isC hM
                    have hM1 : lookupLowerMap mp1Def nm = some (vid, sh, isC) := by
                      unfold lookupLowerMap; simp [hF, hM]
                    obtain ⟨hMp', hOnnx'⟩ := hMapPres nm vid sh isC hM1
                    refine ⟨hMp', ?_⟩
                    rw [hOnnx']
                    simp only [envOnnx1, onnxValEnvLookup, hF, Bool.false_eq_true, ↓reduceIte]
                  · intro v hv hEqV
                    apply hVidPres v (Nat.lt_succ_of_lt hv)
                    intro nm sh isC hLu1
                    unfold lookupLowerMap at hLu1
                    by_cases hEq : (outName == nm) = true
                    · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
                      rcases hLu1 with ⟨hV, _, _⟩; exact absurd hV (Nat.ne_of_gt hv)
                    · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
                      rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
                      obtain ⟨tv, hO, hC⟩ := hEqV nm sh isC hLu1
                      refine ⟨tv, ?_, ?_⟩
                      · unfold onnxValEnvLookup; simp [hF, hO]
                      · simp only [envCore1, Env.set]
                        have hNe : (v == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hv)
                        rw [hNe]; exact hC
                  · intro cNd hcNd bop' hBop' hOpBin x z out outTy hInEq hOutEq hX hZ
                    rcases List.mem_cons.mp hcNd with rfl | hRestMem
                    · dsimp only [coreNdDef] at hInEq hOutEq
                      have hInList := congrArg Array.toList hInEq
                      have hOutList := congrArg Array.toList hOutEq
                      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hInList hOutList
                      rcases hInList with ⟨rfl, rfl⟩
                      rcases hOutList with ⟨rfl, _⟩
                      have hFL := hOutNeOfMem nd.inputs[0]! lhsVid lhsShape lhsIsC hLuL
                      have hFR := hOutNeOfMem nd.inputs[1]! rhsVid rhsShape rhsIsC hLuR
                      have hML1 : lookupLowerMap mp1Def nd.inputs[0]! = some (lhsVid, lhsShape, lhsIsC) := by
                        unfold lookupLowerMap; simp [hFL, hLuL]
                      have hMR1 : lookupLowerMap mp1Def nd.inputs[1]! = some (rhsVid, rhsShape, rhsIsC) := by
                        unfold lookupLowerMap; simp [hFR, hLuR]
                      obtain ⟨hML', hOL'⟩ := hMapPres nd.inputs[0]! lhsVid lhsShape lhsIsC hML1
                      obtain ⟨hMR', hOR'⟩ := hMapPres nd.inputs[1]! rhsVid rhsShape rhsIsC hMR1
                      obtain ⟨tvL', hOL'', hCL''⟩ := hX nd.inputs[0]! lhsShape lhsIsC hML'
                      obtain ⟨tvR', hOR'', hCR''⟩ := hZ nd.inputs[1]! rhsShape rhsIsC hMR'
                      have hCLPres : envCore' lhsVid = envCore lhsVid := by
                        rw [hCorePres lhsVid (Nat.lt_succ_of_lt hLhsLt)]
                        simp only [envCore1, Env.set]
                        have hNe : (lhsVid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hLhsLt)
                        rw [hNe]; rfl
                      have hCRPres : envCore' rhsVid = envCore rhsVid := by
                        rw [hCorePres rhsVid (Nat.lt_succ_of_lt hRhsLt)]
                        simp only [envCore1, Env.set]
                        have hNe : (rhsVid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hRhsLt)
                        rw [hNe]; rfl
                      have hOL1 : onnxValEnvLookup envOnnx1 nd.inputs[0]! = some tvLO := by
                        unfold onnxValEnvLookup; simp [hFL, hOnnxL]
                      have hOR1 : onnxValEnvLookup envOnnx1 nd.inputs[1]! = some tvRO := by
                        unfold onnxValEnvLookup; simp [hFR, hOnnxR]
                      have hLOEq : tvLO = tvL' := Option.some.inj (hOL1.symm.trans (hOL'.symm.trans hOL''))
                      have hROEq : tvRO = tvR' := Option.some.inj (hOR1.symm.trans (hOR'.symm.trans hOR''))
                      have hLCEq : tvLC = tvL' := by
                        have hUn := congrArg unliftFp16Tensor? (Option.some.inj (hCoreL.symm.trans (hCLPres.symm.trans hCL'')))
                        rw [unliftFp16Tensor_liftFp16Tensor, unliftFp16Tensor_liftFp16Tensor] at hUn
                        exact Option.some.inj hUn
                      have hRCEq : tvRC = tvR' := by
                        have hUn := congrArg unliftFp16Tensor? (Option.some.inj (hCoreR.symm.trans (hCRPres.symm.trans hCR'')))
                        rw [unliftFp16Tensor_liftFp16Tensor, unliftFp16Tensor_liftFp16Tensor] at hUn
                        exact Option.some.inj hUn
                      have hYEq : yCore = yOnnx := hYEqOfInputEq (hLOEq.trans hLCEq.symm) (hROEq.trans hRCEq.symm)
                      apply hVidPres nextVid (Nat.lt_succ_self _)
                      intro nm sh isC hLu1
                      unfold lookupLowerMap at hLu1
                      by_cases hEq : (outName == nm) = true
                      · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
                        rcases hLu1 with ⟨_, rfl, rfl⟩
                        refine ⟨yOnnx, ?_, ?_⟩
                        · unfold onnxValEnvLookup; simp [hEq]
                        · simp [envCore1, Env.set, hYEq]
                      · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
                        rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
                        have hLt := (hRel.2.1 nm nextVid sh isC hLu1).1
                        exact absurd hLt (Nat.lt_irrefl _)
                    · exact hSubRest cNd hRestMem bop' hBop' hOpBin x z out outTy hInEq hOutEq hX hZ
                  · intro cNd hcNd hOpRed x out outTy hInEq hOutEq hX
                    rcases List.mem_cons.mp hcNd with rfl | hRestMem
                    · cases hOpRed
                    · exact hRedRest cNd hRestMem hOpRed x out outTy hInEq hOutEq hX
                  · intro cNd hcNd c hOpR x out outTy hInEq hOutEq hX
                    rcases List.mem_cons.mp hcNd with rfl | hRestMem
                    · cases hOpR
                    · exact hReshRest cNd hRestMem c hOpR x out outTy hInEq hOutEq hX
    have hLutStep : ∀ (actSpec : Lut.NeActSpec) (actOp : NeActOpDesc) (onnxFn : UInt16 → UInt16)
        (inVid : ValueId) (inShape : List Nat) (inIsC : Bool),
        extractNeActOp? actSpec = some actOp →
        (∀ u, isF16NaN u = false → onnxFn u = actOp.eval u) →
        (∀ u, isF16NaN u = false → isF16NaN (onnxFn u) = false) →
        lookupLowerMap mp nd.inputs[0]! = some (inVid, inShape, inIsC) →
        inIsC = false →
        (lookupLowerMap mp nd.outputs[0]!).isSome = false →
        (∀ tvInO, onnxValEnvLookup envOnnx nd.inputs[0]! = some tvInO →
          evalOnnxNode envOnnx nd = .ok ((nd.outputs[0]!, {
            shape := tvInO.shape
            data := fun idx => onnxFn (tvInO.data idx)
          }) :: envOnnx)) →
        (nv1, mp1, coreNds) = (nextVid + 1, (nd.outputs[0]!, nextVid, inShape, false) :: mp, [{
          name := if nd.name.isEmpty then nd.outputs[0]! else nd.name
          op := .lut actSpec
          inputs := #[inVid]
          outputs := #[(nextVid, { shape := inShape.toArray, dtype := .fp16 })]
        }]) →
        ∃ (envOnnx' : OnnxValEnv) (envCore' : Env CoreQuantScalar) (newNodes : List (IRNode CoreOp)),
          coreNodes = acc.reverse ++ newNodes ∧
          evalOnnxNodes envOnnx (nd :: rest) = .ok envOnnx' ∧
          evalNodes coreFp16QuantSem envCore newNodes = some envCore' ∧
          LowerEnvRel nextVid' mp' envOnnx' envCore' ∧
          (AllNonNaNAndEq mp envOnnx envCore → AllNonNaNAndEq mp' envOnnx' envCore') ∧
          (∀ v, v < nextVid → envCore' v = envCore v) ∧
          (∀ nm vid sh isC, lookupLowerMap mp nm = some (vid, sh, isC) →
            lookupLowerMap mp' nm = some (vid, sh, isC) ∧
            onnxValEnvLookup envOnnx' nm = onnxValEnvLookup envOnnx nm) ∧
          (∀ v, v < nextVid → OnnxCoreVidEq mp envOnnx envCore v → OnnxCoreVidEq mp' envOnnx' envCore' v) ∧
          (∀ cNd ∈ newNodes, ∀ bop', IsSupportedPeBin bop' → cNd.op = .elemBinary bop' →
            ∀ x z out outTy, cNd.inputs = #[x, z] → cNd.outputs = #[(out, outTy)] →
            OnnxCoreVidEq mp' envOnnx' envCore' x →
            OnnxCoreVidEq mp' envOnnx' envCore' z →
            OnnxCoreVidEq mp' envOnnx' envCore' out) ∧
          (∀ cNd ∈ newNodes, cNd.op = .reduce .mean #[2, 3] true 0 →
            ∀ x out outTy, cNd.inputs = #[x] → cNd.outputs = #[(out, outTy)] →
            OnnxCoreVidEq mp' envOnnx' envCore' x →
            OnnxCoreVidEq mp' envOnnx' envCore' out) ∧
          ReshapePreserves (OnnxCoreVidEq mp' envOnnx' envCore') newNodes := by
      intro actSpec actOp onnxFn inVid inShape inIsC hAct hAgree hPresNN hLu hInNotC hNotDup hEvalOnnxFn hEqTuple
      rcases Prod.mk.inj hEqTuple with ⟨rfl, hTuple2⟩
      rcases Prod.mk.inj hTuple2 with ⟨rfl, rfl⟩
      dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append] at hTail
      obtain ⟨hInLt, tvInO, tvInC, hOnnxIn, hCoreIn, hTvOSh, hTvCSh, hDimsFn⟩ :=
        hRel.2.1 nd.inputs[0]! inVid inShape inIsC hLu
      have hDimsSome : (logicalToDims? inShape).isSome = true := hDimsFn hInNotC
      obtain ⟨dIn, hDIn⟩ := Option.isSome_iff_exists.mp hDimsSome
      let outName := nd.outputs[0]!
      let yOnnx : TensorVal UInt16 := {
        shape := tvInO.shape
        data := fun idx => onnxFn (tvInO.data idx)
      }
      let yCore : TensorVal UInt16 := tensorToTensorValLogical inShape dIn hDIn
        (fun ch r col => actOp.eval (tensorValToTensorLogical dIn tvInC (hTvCSh ▸ hDIn) ch r col))
      have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
        rw [← hRel.1 outName]
        exact hNotDup
      have hEvalNd : evalOnnxNode envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) :=
        hEvalOnnxFn tvInO hOnnxIn
      let envCore1 := Env.set envCore nextVid (liftFp16Tensor yCore)
      let coreNdDef : IRNode CoreOp := {
        name := if nd.name.isEmpty then outName else nd.name
        op := .lut actSpec
        inputs := #[inVid]
        outputs := #[(nextVid, { shape := inShape.toArray, dtype := .fp16 })]
      }
      have hEvalCoreNd : evalNode coreFp16QuantSem envCore coreNdDef = some envCore1 :=
        evalLutNode_coreFp16QuantSem_any actSpec actOp hAct envCore inVid nextVid inShape dIn hDIn
          (if nd.name.isEmpty then outName else nd.name) tvInC hCoreIn hTvCSh
      let mp1Def : OnnxLowerMap := (outName, nextVid, inShape, false) :: mp
      let envOnnx1 : OnnxValEnv := (outName, yOnnx) :: envOnnx
      have hRel1 : LowerEnvRel (nextVid + 1) mp1Def envOnnx1 envCore1 := by
        refine ⟨fun nm => ?_, fun nm vid sh isC hLu1 => ?_, fun v hv => ?_⟩
        · unfold lookupLowerMap onnxValEnvLookup
          by_cases hEq : (outName == nm) = true
          · simp [hEq]
          · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
            simp [hF, hRel.1 nm]
        · unfold lookupLowerMap at hLu1
          by_cases hEq : (outName == nm) = true
          · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
            rcases hLu1 with ⟨rfl, rfl, rfl⟩
            refine ⟨Nat.lt_succ_self _, yOnnx, yCore, ?_, ?_, hTvOSh, rfl, fun _ => hDimsSome⟩
            · unfold onnxValEnvLookup; simp [hEq]
            · simp [envCore1, Env.set]
          · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
            rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
            obtain ⟨hLt, tvO, tvC, hO, hC, hSO, hSC, hD⟩ := hRel.2.1 nm vid sh isC hLu1
            refine ⟨Nat.lt_succ_of_lt hLt, tvO, tvC, ?_, ?_, hSO, hSC, hD⟩
            · unfold onnxValEnvLookup; simp [hF, hO]
            · simp only [envCore1, Env.set]
              have hNe : (vid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hLt)
              rw [hNe]; exact hC
        · simp only [envCore1, Env.set]
          have hNe : (v == nextVid) = false := beq_false_of_ne (Nat.ne_of_gt hv)
          rw [hNe]; exact hRel.2.2 v (Nat.le_of_succ_le hv)
      obtain ⟨envOnnx', envCore', restNew, hEqAcc, hEvalRest, hCoreRest, hRel',
        hNNRest, hCorePres, hMapPres, hVidPres, hSubRest, hRedRest, hReshRest⟩ :=
        ih (nextVid + 1) mp1Def (coreNdDef :: acc) envOnnx1 envCore1 hTail hRel1
          (initEnvMatch_cons hInit hNotDupOnnx)
      have hOutNeOfMem : ∀ nm vid sh isC, lookupLowerMap mp nm = some (vid, sh, isC) → (outName == nm) = false := by
        intro nm vid sh isC hM
        cases hEq : (outName == nm) with
        | false => rfl
        | true =>
          have hNmEq : outName = nm := beq_iff_eq.mp hEq
          have hND : (lookupLowerMap mp outName).isSome = false := hNotDup
          rw [hNmEq, hM] at hND; simp at hND
      refine ⟨envOnnx', envCore', coreNdDef :: restNew, ?_, ?_, ?_, hRel', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [List.reverse_cons, List.append_assoc] using hEqAcc
      · unfold evalOnnxNodes
        simp only [bind, Except.bind, hEvalNd]
        exact hEvalRest
      · unfold evalNodes
        rw [hEvalCoreNd]; exact hCoreRest
      · intro hNN
        apply hNNRest
        obtain ⟨tvInEq, hOInEq, hCInEq, hInNonNaNFn⟩ := hNN nd.inputs[0]! inVid inShape inIsC hLu
        have hInNonNaN := hInNonNaNFn hInNotC
        have hOEq : tvInO = tvInEq := Option.some.inj (hOnnxIn.symm.trans hOInEq)
        have hCEq : tvInC = tvInEq := by
          have hLiftEq := Option.some.inj (hCoreIn.symm.trans hCInEq)
          have hUn := congrArg unliftFp16Tensor? hLiftEq
          rw [unliftFp16Tensor_liftFp16Tensor, unliftFp16Tensor_liftFp16Tensor] at hUn
          exact Option.some.inj hUn
        have hYEq : yCore = yOnnx := by
          have hEqAct : (fun ch r col => actOp.eval (tensorValToTensorLogical dIn tvInC (hTvCSh ▸ hDIn) ch r col)) =
              tensorValToTensorLogical dIn yOnnx (hTvOSh ▸ hDIn) := by
            funext ch r col
            dsimp only [tensorValToTensorLogical, yOnnx]
            subst hOEq; subst hCEq
            exact (hAgree _ (hInNonNaN _)).symm
          dsimp only [yCore]
          rw [hEqAct]
          exact tensorToTensorValLogical_tensorValToTensorLogical inShape dIn hDIn yOnnx hTvOSh
        have hNNInO : ∀ idx, isF16NaN (tvInO.data idx) = false := hOEq ▸ hInNonNaN
        intro nm vid sh isC hLu1
        unfold lookupLowerMap at hLu1
        by_cases hEq : (outName == nm) = true
        · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
          rcases hLu1 with ⟨rfl, rfl, rfl⟩
          refine ⟨yOnnx, ?_, ?_, fun _ idx => ?_⟩
          · unfold onnxValEnvLookup; simp [hEq]
          · simp [envCore1, Env.set, hYEq]
          · dsimp only [yOnnx]; exact hPresNN _ (hNNInO idx)
        · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
          rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
          have hLt : vid < nextVid := (hRel.2.1 nm vid sh isC hLu1).1
          obtain ⟨tv, hO, hC, hN⟩ := hNN nm vid sh isC hLu1
          refine ⟨tv, ?_, ?_, hN⟩
          · unfold onnxValEnvLookup; simp [hF, hO]
          · simp only [envCore1, Env.set]
            have hNe : (vid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hLt)
            rw [hNe]; exact hC
      · intro v hv
        rw [hCorePres v (Nat.lt_succ_of_lt hv)]
        simp only [envCore1, Env.set]
        have hNe : (v == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hv)
        rw [hNe]; rfl
      · intro nm vid sh isC hM
        have hF := hOutNeOfMem nm vid sh isC hM
        have hM1 : lookupLowerMap mp1Def nm = some (vid, sh, isC) := by
          unfold lookupLowerMap; simp [hF, hM]
        obtain ⟨hMp', hOnnx'⟩ := hMapPres nm vid sh isC hM1
        refine ⟨hMp', ?_⟩
        rw [hOnnx']
        simp only [envOnnx1, onnxValEnvLookup, hF, Bool.false_eq_true, ↓reduceIte]
      · intro v hv hEqV
        apply hVidPres v (Nat.lt_succ_of_lt hv)
        intro nm sh isC hLu1
        unfold lookupLowerMap at hLu1
        by_cases hEq : (outName == nm) = true
        · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
          rcases hLu1 with ⟨hV, _, _⟩; exact absurd hV (Nat.ne_of_gt hv)
        · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
          rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
          obtain ⟨tv, hO, hC⟩ := hEqV nm sh isC hLu1
          refine ⟨tv, ?_, ?_⟩
          · unfold onnxValEnvLookup; simp [hF, hO]
          · simp only [envCore1, Env.set]
            have hNe : (v == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hv)
            rw [hNe]; exact hC
      · intro cNd hcNd bop' hBop' hOpBin x z out outTy hInEq hOutEq hX hZ
        rcases List.mem_cons.mp hcNd with rfl | hRestMem
        · cases hOpBin
        · exact hSubRest cNd hRestMem bop' hBop' hOpBin x z out outTy hInEq hOutEq hX hZ
      · intro cNd hcNd hOpRed x out outTy hInEq hOutEq hX
        rcases List.mem_cons.mp hcNd with rfl | hRestMem
        · cases hOpRed
        · exact hRedRest cNd hRestMem hOpRed x out outTy hInEq hOutEq hX
      · intro cNd hcNd c hOpR x out outTy hInEq hOutEq hX
        rcases List.mem_cons.mp hcNd with rfl | hRestMem
        · cases hOpR
        · exact hReshRest cNd hRestMem c hOpR x out outTy hInEq hOutEq hX
    cases hOp : nd.opType with
    | _ =>
      rw [hOp] at hS1
      split at hS1
      · -- Case 1: `"Relu"`
        rename_i hReluStr
        obtain ⟨hArity, hS2⟩ := except_ite_throw_ok hS1
        obtain ⟨hAttrs, hS3⟩ := except_ite_throw_ok hS2
        obtain ⟨hOutNonEmpty, hS4⟩ := except_ite_throw_ok hS3
        obtain ⟨hNotDup, hS5⟩ := except_ite_throw_ok hS4
        cases hLu : lookupLowerMap mp nd.inputs[0]! with
        | none => simp [hLu] at hS5
        | some triple =>
          rcases triple with ⟨inVid, inShape, inIsC⟩
          simp only [hLu] at hS5
          obtain ⟨hInNotC, hS6⟩ := except_ite_throw_ok hS5
          cases hS6
          exact hLutStep .relu .relu onnxFp16Relu inVid inShape inIsC rfl
            onnxFp16Relu_eq_neRelu isF16NaN_onnxFp16Relu hLu hInNotC hNotDup
            (fun tvInO hOnnxIn => by
              unfold evalOnnxNode
              simp only [bind, Except.bind, hDomOk, hOp, hReluStr, hArity, hAttrs, hOutNonEmpty]
              have hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false := by
                rw [← hRel.1 nd.outputs[0]!]; exact hNotDup
              simp only [hNotDupOnnx, Bool.false_eq_true, ↓reduceIte, hOnnxIn, pure, Except.pure])
            rfl
      · -- Case 2: `"Clip"`
        rename_i hClipStr
        obtain ⟨hArity, hS2⟩ := except_ite_throw_ok hS1
        obtain ⟨hAttrs, hS3⟩ := except_ite_throw_ok hS2
        obtain ⟨hOutNonEmpty, hS4⟩ := except_ite_throw_ok hS3
        obtain ⟨hNotDup, hS5⟩ := except_ite_throw_ok hS4
        cases hLu : lookupLowerMap mp nd.inputs[0]! with
        | none => simp [hLu] at hS5
        | some triple =>
          rcases triple with ⟨inVid, inShape, inIsC⟩
          simp only [hLu] at hS5
          obtain ⟨hInNotC, hS6⟩ := except_ite_throw_ok hS5
          cases hMin : lookupOnnxInitSpec inits nd.inputs[1]! with
          | none => simp [hMin] at hS6
          | some minSpec =>
            simp only [hMin] at hS6
            cases hMax : lookupOnnxInitSpec inits nd.inputs[2]! with
            | none => simp [hMax] at hS6
            | some maxSpec =>
              simp only [hMax] at hS6
              obtain ⟨hRank0, hS7⟩ := except_ite_throw_ok hS6
              obtain ⟨⟨actSpec, lo, hi⟩, hClipRes, hS8⟩ := except_bind_ok hS7
              cases hS8
              simp only [Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at hRank0
              obtain ⟨hMinEmpty, hMaxEmpty⟩ := hRank0
              obtain ⟨_, hLoN, hHiN, actOp, hActOp, hAgree⟩ := resolveOnnxClip_props hClipRes
              have hOnnxMin := hInit nd.inputs[1]! minSpec hMin
              have hOnnxMax := hInit nd.inputs[2]! maxSpec hMax
              exact hLutStep actSpec actOp (onnxFp16Clip lo hi) inVid inShape inIsC hActOp
                hAgree (fun u hU => isF16NaN_onnxFp16Clip lo hi u hLoN hHiN hU) hLu hInNotC hNotDup
                (fun tvInO hOnnxIn => by
                  unfold evalOnnxNode
                  simp only [bind, Except.bind, hDomOk, hOp, hClipStr, hArity, hAttrs, hOutNonEmpty]
                  have hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false := by
                    rw [← hRel.1 nd.outputs[0]!]; exact hNotDup
                  simp only [hNotDupOnnx, Bool.false_eq_true, ↓reduceIte, hOnnxIn, hOnnxMin, hOnnxMax]
                  split
                  · simp only [hClipRes, pure, Except.pure]
                  · rename_i hContra
                    exact False.elim (hContra hMinEmpty hMaxEmpty))
                rfl
      · -- Case 3: `"Sub"`
        rename_i hSubStr
        obtain ⟨⟨nv1', mp1', coreNd'⟩, hBinOk, hPure⟩ := except_bind_ok hS1
        cases hPure
        exact hBinStep "Sub" .sub coreNd' rfl (Or.inl rfl)
          (by unfold evalOnnxNode; simp only [hDomOk, hOp, hSubStr, Bool.false_eq_true, ↓reduceIte]) hBinOk
      · -- Case 4: `"Add"`
        rename_i hAddStr
        obtain ⟨⟨nv1', mp1', coreNd'⟩, hBinOk, hPure⟩ := except_bind_ok hS1
        cases hPure
        exact hBinStep "Add" .add coreNd' rfl (Or.inr rfl)
          (by unfold evalOnnxNode; simp only [hDomOk, hOp, hAddStr, Bool.false_eq_true, ↓reduceIte]) hBinOk
      · -- Case 5: `"Conv"`
        rename_i hConvStr
        obtain ⟨hArity, hS2⟩ := except_ite_throw_ok hS1
        obtain ⟨hOutNonEmpty, hS3⟩ := except_ite_throw_ok hS2
        obtain ⟨hNotDup, hS4⟩ := except_ite_throw_ok hS3
        cases hLuX : lookupLowerMap mp nd.inputs[0]! with
        | none => simp [hLuX] at hS4
        | some pX =>
          rcases pX with ⟨xVid, xShape, xIsC⟩
          simp only [hLuX] at hS4
          obtain ⟨_, hS5⟩ := except_ite_throw_ok hS4
          cases hLuW : lookupLowerMap mp nd.inputs[1]! with
          | none => simp [hLuW] at hS5
          | some pW =>
            rcases pW with ⟨wVid, wShape, wIsC⟩
            simp only [hLuW] at hS5
            obtain ⟨_, hS6⟩ := except_ite_throw_ok hS5
            let bName? : Option String :=
              if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none
            let mkConvNode (bInfo? : Option (ValueId × List Nat)) (rc : ResolvedOnnxConv) : IRNode CoreOp := {
              name := if nd.name.isEmpty then nd.outputs[0]! else nd.name
              op := .conv rc.kh rc.kw rc.sy rc.sx rc.pads rc.groups bInfo?.isSome .none
              inputs := match bInfo? with
                | none => #[xVid, wVid]
                | some (bVid, _) => #[xVid, wVid, bVid]
              outputs := #[(nextVid, { shape := rc.outShape.toArray, dtype := .fp16 })]
            }
            have hBInfoExtract : ∃ (bInfo? : Option (ValueId × List Nat))
                (tvBO? tvBC? : Option (TensorVal UInt16)),
                (do
                  let attrs ← parseOnnxConvAttrs nd.attributes.toList
                  let rc ← resolveOnnxConv attrs xShape wShape (bInfo?.map Prod.snd)
                  pure (nextVid + 1, (nd.outputs[0]!, nextVid, rc.outShape, false) :: mp, [mkConvNode bInfo? rc]) :
                  Except String (Nat × OnnxLowerMap × List (IRNode CoreOp))) =
                  .ok (nv1, mp1, coreNds) ∧
                ((bName? = none ∧ tvBO? = none) ∨
                 (∃ bn b, bName? = some bn ∧ onnxValEnvLookup envOnnx bn = some b ∧ tvBO? = some b)) ∧
                tvBO?.map TensorVal.shape = bInfo?.map Prod.snd ∧
                tvBC?.map TensorVal.shape = bInfo?.map Prod.snd ∧
                (match bInfo?.map Prod.fst, tvBC? with
                  | none, none => True
                  | some bVid, some tvB => envCore bVid = some (liftFp16Tensor tvB)
                  | _, _ => False) ∧
                (AllNonNaNAndEq mp envOnnx envCore → tvBO? = tvBC?) := by
              cases hBN : bName? with
              | none =>
                have hBN' : (if (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true then some nd.inputs[2]! else none) = none := hBN
                rw [hBN'] at hS6; dsimp only at hS6
                exact ⟨none, none, none,
                  by simpa [mkConvNode, bind, Except.bind, pure, Except.pure] using hS6,
                  Or.inl ⟨rfl, rfl⟩, rfl, rfl, trivial, fun _ => rfl⟩
              | some bn =>
                have hBN' : (if (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true then some nd.inputs[2]! else none) = some bn := hBN
                rw [hBN'] at hS6; dsimp only at hS6
                cases hLuB : lookupLowerMap mp bn with
                | none => simp [hLuB, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hS6
                | some pB =>
                  rcases pB with ⟨bVid, bShape, bIsC⟩
                  rw [hLuB] at hS6; dsimp only at hS6
                  cases hBI : (!bIsC) with
                  | true => simp [hBI, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hS6
                  | false =>
                    rw [hBI] at hS6
                    obtain ⟨_, tvBO, tvBC, hOnnxB, hCoreB, hShBO, hShBC, _⟩ :=
                      hRel.2.1 bn bVid bShape bIsC hLuB
                    refine ⟨some (bVid, bShape), some tvBO, some tvBC,
                      by simpa [mkConvNode, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] using hS6,
                      Or.inr ⟨bn, tvBO, rfl, hOnnxB, rfl⟩, by simp [hShBO], by simp [hShBC], hCoreB, fun hNN => ?_⟩
                    obtain ⟨tvBEq, hOBEq, hCBEq, _⟩ := hNN bn bVid bShape bIsC hLuB
                    have hBOEq : tvBO = tvBEq := Option.some.inj (hOnnxB.symm.trans hOBEq)
                    have hBCEq : tvBC = tvBEq := by
                      have hUn := congrArg unliftFp16Tensor? (Option.some.inj (hCoreB.symm.trans hCBEq))
                      rw [unliftFp16Tensor_liftFp16Tensor, unliftFp16Tensor_liftFp16Tensor] at hUn
                      exact Option.some.inj hUn
                    rw [hBOEq, hBCEq]
            obtain ⟨bInfo?, tvBO?, tvBC?, hS7, hBiasOnnx, hShBOEq, hShBCEq, hBiasCore, hBiasEqOfNN⟩ := hBInfoExtract
            obtain ⟨attrs, hAttrs, hS8⟩ := except_bind_ok hS7
            obtain ⟨rc, hRc, hS9⟩ := except_bind_ok hS8
            cases hS9
            dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append] at hTail
            obtain ⟨_, tvXO, tvXC, hOnnxX, hCoreX, hShXO, hShXC, _⟩ :=
              hRel.2.1 nd.inputs[0]! xVid xShape xIsC hLuX
            obtain ⟨_, tvWO, tvWC, hOnnxW, hCoreW, hShWO, hShWC, _⟩ :=
              hRel.2.1 nd.inputs[1]! wVid wShape wIsC hLuW
            have hRcO : resolveOnnxConv attrs tvXO.shape tvWO.shape (tvBO?.map (·.shape)) = .ok rc := by
              rw [hShXO, hShWO, hShBOEq]; exact hRc
            have hRcC : resolveOnnxConv attrs tvXC.shape tvWC.shape (tvBC?.map (·.shape)) = .ok rc := by
              rw [hShXC, hShWC, hShBCEq]; exact hRc
            obtain ⟨hOutDimsSome, yOnnx, hEvalConvO, hYOnnxSh, hYOnnxNN⟩ :=
              evalCoreConvVal_exists attrs tvXO tvWO tvBO? rc hRcO
            obtain ⟨_, yCore, hEvalConvC, hYCoreSh, _⟩ :=
              evalCoreConvVal_exists attrs tvXC tvWC tvBC? rc hRcC
            let outName := nd.outputs[0]!
            have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
              rw [← hRel.1 outName]
              exact hNotDup
            have hEvalNd : evalOnnxNode envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) := by
              unfold evalOnnxNode
              simp only [bind, Except.bind, hDomOk, hOp, hConvStr, hArity, hOutNonEmpty]
              simp only [outName, hNotDupOnnx, Bool.false_eq_true, ↓reduceIte, hOnnxX, hOnnxW]
              rcases hBiasOnnx with ⟨hBN, rfl⟩ | ⟨bn, b, hBN, hLuB, rfl⟩
              · have hBN' : (if (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true then some nd.inputs[2]! else none) = none := hBN
                rw [hBN']; dsimp only
                simp only [pure, Except.pure, hAttrs, hRcO, hEvalConvO]
              · have hBN' : (if (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true then some nd.inputs[2]! else none) = some bn := hBN
                rw [hBN']; dsimp only
                rw [hLuB]; dsimp only
                simp only [pure, Except.pure, hAttrs, hRcO, hEvalConvO]
            let envCore1 := Env.set envCore nextVid (liftFp16Tensor yCore)
            let coreNdDef : IRNode CoreOp := mkConvNode bInfo? rc
            have hEvalCoreNd : evalNode coreFp16QuantSem envCore coreNdDef = some envCore1 := by
              have hBase := evalConvNode_coreFp16QuantSem envCore xVid wVid nextVid (bInfo?.map (·.1)) rc
                (if nd.name.isEmpty then outName else nd.name) tvXC tvWC tvBC? yCore
                hCoreX hCoreW hBiasCore hEvalConvC hYCoreSh
              cases bInfo? with
              | none => exact hBase
              | some p => exact hBase
            let mp1Def : OnnxLowerMap := (outName, nextVid, rc.outShape, false) :: mp
            let envOnnx1 : OnnxValEnv := (outName, yOnnx) :: envOnnx
            have hRel1 : LowerEnvRel (nextVid + 1) mp1Def envOnnx1 envCore1 := by
              refine ⟨fun nm => ?_, fun nm vid sh isC hLu1 => ?_, fun v hv => ?_⟩
              · unfold lookupLowerMap onnxValEnvLookup
                by_cases hEq : (outName == nm) = true
                · simp [hEq]
                · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
                  simp [hF, hRel.1 nm]
              · unfold lookupLowerMap at hLu1
                by_cases hEq : (outName == nm) = true
                · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
                  rcases hLu1 with ⟨rfl, rfl, rfl⟩
                  refine ⟨Nat.lt_succ_self _, yOnnx, yCore, ?_, ?_, hYOnnxSh, hYCoreSh, fun _ => hOutDimsSome⟩
                  · unfold onnxValEnvLookup; simp [hEq]
                  · simp [envCore1, Env.set]
                · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
                  rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
                  obtain ⟨hLt, tvO, tvC, hO, hC, hSO, hSC, hD⟩ := hRel.2.1 nm vid sh isC hLu1
                  refine ⟨Nat.lt_succ_of_lt hLt, tvO, tvC, ?_, ?_, hSO, hSC, hD⟩
                  · unfold onnxValEnvLookup; simp [hF, hO]
                  · simp only [envCore1, Env.set]
                    have hNe : (vid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hLt)
                    rw [hNe]; exact hC
              · simp only [envCore1, Env.set]
                have hNe : (v == nextVid) = false := beq_false_of_ne (Nat.ne_of_gt hv)
                rw [hNe]; exact hRel.2.2 v (Nat.le_of_succ_le hv)
            obtain ⟨envOnnx', envCore', restNew, hEqAcc, hEvalRest, hCoreRest, hRel',
              hNNRest, hCorePres, hMapPres, hVidPres, hSubRest, hRedRest, hReshRest⟩ :=
              ih (nextVid + 1) mp1Def (coreNdDef :: acc) envOnnx1 envCore1 hTail hRel1
                (initEnvMatch_cons hInit hNotDupOnnx)
            have hOutNeOfMem : ∀ nm vid sh isC, lookupLowerMap mp nm = some (vid, sh, isC) → (outName == nm) = false := by
              intro nm vid sh isC hM
              cases hEq : (outName == nm) with
              | false => rfl
              | true =>
                have hNmEq : outName = nm := beq_iff_eq.mp hEq
                have hND : (lookupLowerMap mp outName).isSome = false := hNotDup
                rw [hNmEq, hM] at hND; simp at hND
            refine ⟨envOnnx', envCore', coreNdDef :: restNew, ?_, ?_, ?_, hRel', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simpa [List.reverse_cons, List.append_assoc] using hEqAcc
            · unfold evalOnnxNodes
              simp only [bind, Except.bind, hEvalNd]
              exact hEvalRest
            · unfold evalNodes
              rw [hEvalCoreNd]; exact hCoreRest
            · intro hNN
              apply hNNRest
              obtain ⟨tvXEq, hOXEq, hCXEq, _⟩ := hNN nd.inputs[0]! xVid xShape xIsC hLuX
              obtain ⟨tvWEq, hOWEq, hCWEq, _⟩ := hNN nd.inputs[1]! wVid wShape wIsC hLuW
              have hXOEq : tvXO = tvXEq := Option.some.inj (hOnnxX.symm.trans hOXEq)
              have hXCEq : tvXC = tvXEq := by
                have hUn := congrArg unliftFp16Tensor? (Option.some.inj (hCoreX.symm.trans hCXEq))
                rw [unliftFp16Tensor_liftFp16Tensor, unliftFp16Tensor_liftFp16Tensor] at hUn
                exact Option.some.inj hUn
              have hWOEq : tvWO = tvWEq := Option.some.inj (hOnnxW.symm.trans hOWEq)
              have hWCEq : tvWC = tvWEq := by
                have hUn := congrArg unliftFp16Tensor? (Option.some.inj (hCoreW.symm.trans hCWEq))
                rw [unliftFp16Tensor_liftFp16Tensor, unliftFp16Tensor_liftFp16Tensor] at hUn
                exact Option.some.inj hUn
              have hYEq : yCore = yOnnx := by
                have hXE : tvXO = tvXC := hXOEq.trans hXCEq.symm
                have hWE : tvWO = tvWC := hWOEq.trans hWCEq.symm
                have hBE : tvBO? = tvBC? := hBiasEqOfNN hNN
                rw [hXE, hWE, hBE] at hEvalConvO
                have hS := Option.some.inj (hEvalConvC.symm.trans hEvalConvO)
                cases hS; rfl
              intro nm vid sh isC hLu1
              unfold lookupLowerMap at hLu1
              by_cases hEq : (outName == nm) = true
              · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
                rcases hLu1 with ⟨rfl, rfl, rfl⟩
                refine ⟨yOnnx, ?_, ?_, fun _ => hYOnnxNN⟩
                · unfold onnxValEnvLookup; simp [hEq]
                · simp [envCore1, Env.set, hYEq]
              · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
                rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
                have hLt : vid < nextVid := (hRel.2.1 nm vid sh isC hLu1).1
                obtain ⟨tv, hO, hC, hN⟩ := hNN nm vid sh isC hLu1
                refine ⟨tv, ?_, ?_, hN⟩
                · unfold onnxValEnvLookup; simp [hF, hO]
                · simp only [envCore1, Env.set]
                  have hNe : (vid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hLt)
                  rw [hNe]; exact hC
            · intro v hv
              rw [hCorePres v (Nat.lt_succ_of_lt hv)]
              simp only [envCore1, Env.set]
              have hNe : (v == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hv)
              rw [hNe]; rfl
            · intro nm vid sh isC hM
              have hF := hOutNeOfMem nm vid sh isC hM
              have hM1 : lookupLowerMap mp1Def nm = some (vid, sh, isC) := by
                unfold lookupLowerMap; simp [hF, hM]
              obtain ⟨hMp', hOnnx'⟩ := hMapPres nm vid sh isC hM1
              refine ⟨hMp', ?_⟩
              rw [hOnnx']
              simp only [envOnnx1, onnxValEnvLookup, hF, Bool.false_eq_true, ↓reduceIte]
            · intro v hv hEqV
              apply hVidPres v (Nat.lt_succ_of_lt hv)
              intro nm sh isC hLu1
              unfold lookupLowerMap at hLu1
              by_cases hEq : (outName == nm) = true
              · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
                rcases hLu1 with ⟨hV, _, _⟩; exact absurd hV (Nat.ne_of_gt hv)
              · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
                rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
                obtain ⟨tv, hO, hC⟩ := hEqV nm sh isC hLu1
                refine ⟨tv, ?_, ?_⟩
                · unfold onnxValEnvLookup; simp [hF, hO]
                · simp only [envCore1, Env.set]
                  have hNe : (v == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hv)
                  rw [hNe]; exact hC
            · intro cNd hcNd bop' hBop' hOpBin x z out outTy hInEq hOutEq hX hZ
              rcases List.mem_cons.mp hcNd with rfl | hRestMem
              · cases hOpBin
              · exact hSubRest cNd hRestMem bop' hBop' hOpBin x z out outTy hInEq hOutEq hX hZ
            · intro cNd hcNd hOpRed x out outTy hInEq hOutEq hX
              rcases List.mem_cons.mp hcNd with rfl | hRestMem
              · cases hOpRed
              · exact hRedRest cNd hRestMem hOpRed x out outTy hInEq hOutEq hX
            · intro cNd hcNd c hOpR x out outTy hInEq hOutEq hX
              rcases List.mem_cons.mp hcNd with rfl | hRestMem
              · cases hOpR
              · exact hReshRest cNd hRestMem c hOpR x out outTy hInEq hOutEq hX
      · -- Case 6: `"GlobalAveragePool"`
        rename_i hOpGap
        obtain ⟨hArity, hS2⟩ := except_ite_throw_ok hS1
        obtain ⟨hAttrs, hS3⟩ := except_ite_throw_ok hS2
        obtain ⟨hOutNonEmpty, hS4⟩ := except_ite_throw_ok hS3
        obtain ⟨hNotDup, hS5⟩ := except_ite_throw_ok hS4
        cases hLu : lookupLowerMap mp nd.inputs[0]! with
        | none => simp [hLu] at hS5
        | some p =>
          rcases p with ⟨inVid, inShape, inIsC⟩
          simp only [hLu] at hS5
          obtain ⟨_, hS6⟩ := except_ite_throw_ok hS5
          cases hSh : inShape with
          | nil => simp [hSh] at hS6
          | cons b rs1 =>
            cases b with
            | zero => simp [hSh] at hS6
            | succ b' =>
              cases b' with
              | succ _ => simp [hSh] at hS6
              | zero =>
                cases rs1 with
                | nil => simp [hSh] at hS6
                | cons c rs2 =>
                  cases rs2 with
                  | nil => simp [hSh] at hS6
                  | cons h' rs3 =>
                    cases rs3 with
                    | nil => simp [hSh] at hS6
                    | cons w' rs4 =>
                      cases rs4 with
                      | cons _ _ => simp [hSh] at hS6
                      | nil =>
                        simp only [hSh] at hS6
                        obtain ⟨hBounds, hS7⟩ := except_ite_throw_ok hS6
                        have hBoundsProps : (0 < c ∧ c ≤ 65535) ∧ (0 < h' ∧ h' ≤ 65535) ∧ (0 < w' ∧ w' ≤ 65535) := by
                          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not,
                            Nat.not_lt] at hBounds
                          omega
                        have hLu' : lookupLowerMap mp nd.inputs[0]! = some (inVid, [1, c, h', w'], inIsC) :=
                          hSh ▸ hLu
                        obtain ⟨hInLt, tvInO, tvInC, hOnnxIn, hCoreIn, hShInO, hShInC, _⟩ :=
                          hRel.2.1 nd.inputs[0]! inVid [1, c, h', w'] inIsC hLu'
                        obtain ⟨yOnnx, hEvalRedO, hYOnnxSh, hYOnnxNN⟩ :=
                          evalCoreReduceVal_meanHW_exists tvInO c h' w' hShInO
                            hBoundsProps.1 hBoundsProps.2.1 hBoundsProps.2.2
                        obtain ⟨yCore, hEvalRedC, hYCoreSh, _⟩ :=
                          evalCoreReduceVal_meanHW_exists tvInC c h' w' hShInC
                            hBoundsProps.1 hBoundsProps.2.1 hBoundsProps.2.2
                        let outName := nd.outputs[0]!
                        let outShape : List Nat := [1, c, 1, 1]
                        have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
                          rw [← hRel.1 outName]
                          exact hNotDup
                        have hEvalNd : evalOnnxNode envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) := by
                          unfold evalOnnxNode
                          simp only [hDomOk, hOp, hOpGap, hArity, hAttrs, hOutNonEmpty,
                            outName, hNotDupOnnx, Bool.false_eq_true, ↓reduceIte, hOnnxIn, hShInO,
                            hBounds, hEvalRedO, pure, Except.pure]
                        have hOutD : (logicalToDims? outShape).isSome = true := by
                          simp [outShape, logicalToDims?, hBoundsProps.1.1]
                        have hOutNeOfMem : ∀ nm vid sh isC, lookupLowerMap mp nm = some (vid, sh, isC) → (outName == nm) = false := by
                          intro nm vid sh isC hM
                          cases hEq : (outName == nm) with
                          | false => rfl
                          | true =>
                            have hNmEq : outName = nm := beq_iff_eq.mp hEq
                            have hND : (lookupLowerMap mp outName).isSome = false := hNotDup
                            rw [hNmEq, hM] at hND; simp at hND
                        have hYEqOfInputEq : tvInO = tvInC → yCore = yOnnx := by
                          intro hE
                          subst hE
                          have hS := Option.some.inj (hEvalRedC.symm.trans hEvalRedO)
                          cases hS; rfl
                        by_cases hSplit : (c > maxMultiPassPeReduceChannels && (h' > 1 || w' > 512)) = true
                        · simp only [hSplit, ↓reduceIte] at hS7
                          cases hS7
                          have hCBig : maxMultiPassPeReduceChannels < c := by
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hSplit
                            exact hSplit.1
                          let baseName := if nd.name.isEmpty then outName else nd.name
                          let splitRes := buildGapSplitChunks baseName inVid c h' w' 0 nextVid
                          let nvMid := splitRes.1
                          let chunkNodes := splitRes.2.1
                          let redVids := splitRes.2.2
                          let concatNode : IRNode CoreOp := {
                            name := baseName
                            op := .concat 1
                            inputs := redVids.toArray
                            outputs := #[(nvMid, { shape := outShape.toArray, dtype := .fp16 })]
                          }
                          obtain ⟨hNvLe, hChunkProps⟩ :=
                            buildGapSplitChunks_props baseName inVid c h' w' 0 nextVid (Nat.zero_le _) hCBig
                          have hSplitEq : splitRes.1 = (buildGapSplitChunks baseName inVid c h' w' 0 nextVid).1 := rfl
                          have hNvMidEq : nvMid = splitRes.1 := rfl
                          have hNvLe' : nextVid ≤ nvMid := hNvLe
                          obtain ⟨envMid, chunkYs, _, hEvalChunks, hMidPresLo, hMidPresHi,
                            hLookupRed, hChunkShapes, hChunkSum, hChunkConcat, hChunkNonEmpty⟩ :=
                            buildGapSplitChunks_sim baseName inVid c h' w' 0 nextVid envCore tvInC yCore
                              (Nat.zero_le _) hBoundsProps.1 hBoundsProps.2.1 hBoundsProps.2.2
                              hInLt hCoreIn hShInC hEvalRedC
                          have hEvalConcat : evalConcat 1 (chunkYs.map liftFp16Tensor) = some (liftFp16Tensor yCore) :=
                            evalConcat_cGap_liftFp16 chunkYs yCore c hBoundsProps.1.1
                              (hChunkNonEmpty hBoundsProps.1.1) hYCoreSh hChunkShapes
                              (by simpa using hChunkSum) hChunkConcat
                          let envCore1 := Env.set envMid nvMid (liftFp16Tensor yCore)
                          have hEvalConcatNd : evalNode coreFp16QuantSem envMid concatNode = some envCore1 :=
                            evalConcatNode_coreFp16QuantSem envMid redVids nvMid outShape baseName
                              (chunkYs.map liftFp16Tensor) yCore hLookupRed hEvalConcat hYCoreSh
                          have hEvalAllGap : evalNodes coreFp16QuantSem envCore (chunkNodes ++ [concatNode]) = some envCore1 := by
                            rw [evalNodes_append, hEvalChunks]
                            simp only [Option.bind_some, evalNodes, hEvalConcatNd]
                          let mp1Def : OnnxLowerMap := (outName, nvMid, outShape, false) :: mp
                          let envOnnx1 : OnnxValEnv := (outName, yOnnx) :: envOnnx
                          have hRel1 : LowerEnvRel (nvMid + 1) mp1Def envOnnx1 envCore1 := by
                            refine ⟨fun nm => ?_, fun nm vid sh isC hLu1 => ?_, fun v hv => ?_⟩
                            · unfold lookupLowerMap onnxValEnvLookup
                              by_cases hEq : (outName == nm) = true
                              · simp [hEq]
                              · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
                                simp [hF, hRel.1 nm]
                            · unfold lookupLowerMap at hLu1
                              by_cases hEq : (outName == nm) = true
                              · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
                                rcases hLu1 with ⟨rfl, rfl, rfl⟩
                                refine ⟨Nat.lt_succ_self _, yOnnx, yCore, ?_, ?_, hYOnnxSh, hYCoreSh, fun _ => hOutD⟩
                                · unfold onnxValEnvLookup; simp [hEq]
                                · simp [envCore1, Env.set]
                              · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
                                rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
                                obtain ⟨hLt, tvO, tvC, hO, hC, hSO, hSC, hD⟩ := hRel.2.1 nm vid sh isC hLu1
                                refine ⟨Nat.lt_of_lt_of_le hLt (Nat.le_succ_of_le hNvLe'), tvO, tvC, ?_, ?_, hSO, hSC, hD⟩
                                · unfold onnxValEnvLookup; simp [hF, hO]
                                · simp only [envCore1, Env.set]
                                  have hNe : (vid == nvMid) = false := beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hLt hNvLe'))
                                  rw [hNe, hMidPresLo vid hLt]; exact hC
                            · simp only [envCore1, Env.set]
                              have hNe : (v == nvMid) = false := beq_false_of_ne (by omega)
                              rw [hNe, hMidPresHi v (by omega)]
                              exact hRel.2.2 v (by omega)
                          obtain ⟨envOnnx', envCore', restNew, hEqAcc, hEvalRest, hCoreRest, hRel',
                            hNNRest, hCorePres, hMapPres, hVidPres, hSubRest, hRedRest, hReshRest⟩ :=
                            ih (nvMid + 1) mp1Def ((chunkNodes ++ [concatNode]).reverse ++ acc) envOnnx1 envCore1 hTail hRel1
                              (initEnvMatch_cons hInit hNotDupOnnx)
                          refine ⟨envOnnx', envCore', (chunkNodes ++ [concatNode]) ++ restNew, ?_, ?_, ?_, hRel', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                          · simpa [List.reverse_append, List.reverse_reverse, List.append_assoc] using hEqAcc
                          · unfold evalOnnxNodes
                            simp only [bind, Except.bind, hEvalNd]
                            exact hEvalRest
                          · rw [evalNodes_append, hEvalAllGap]
                            exact hCoreRest
                          · intro hNN
                            apply hNNRest
                            obtain ⟨tvInEq, hOInEq, hCInEq, _⟩ := hNN nd.inputs[0]! inVid [1, c, h', w'] inIsC hLu'
                            have hOEq : tvInO = tvInEq := Option.some.inj (hOnnxIn.symm.trans hOInEq)
                            have hCEq : tvInC = tvInEq := by
                              have hUn := congrArg unliftFp16Tensor? (Option.some.inj (hCoreIn.symm.trans hCInEq))
                              rw [unliftFp16Tensor_liftFp16Tensor, unliftFp16Tensor_liftFp16Tensor] at hUn
                              exact Option.some.inj hUn
                            have hYEq : yCore = yOnnx := hYEqOfInputEq (hOEq.trans hCEq.symm)
                            intro nm vid sh isC hLu1
                            unfold lookupLowerMap at hLu1
                            by_cases hEq : (outName == nm) = true
                            · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
                              rcases hLu1 with ⟨rfl, rfl, rfl⟩
                              refine ⟨yOnnx, ?_, ?_, fun _ => hYOnnxNN⟩
                              · unfold onnxValEnvLookup; simp [hEq]
                              · simp [envCore1, Env.set, hYEq]
                            · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
                              rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
                              have hLt : vid < nextVid := (hRel.2.1 nm vid sh isC hLu1).1
                              obtain ⟨tv, hO, hC, hN⟩ := hNN nm vid sh isC hLu1
                              refine ⟨tv, ?_, ?_, hN⟩
                              · unfold onnxValEnvLookup; simp [hF, hO]
                              · simp only [envCore1, Env.set]
                                have hNe : (vid == nvMid) = false := beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hLt hNvLe'))
                                rw [hNe, hMidPresLo vid hLt]; exact hC
                          · intro v hv
                            rw [hCorePres v (by omega)]
                            simp only [envCore1, Env.set]
                            have hNe : (v == nvMid) = false := beq_false_of_ne (by omega)
                            rw [hNe, hMidPresLo v hv]; rfl
                          · intro nm vid sh isC hM
                            have hF := hOutNeOfMem nm vid sh isC hM
                            have hM1 : lookupLowerMap mp1Def nm = some (vid, sh, isC) := by
                              unfold lookupLowerMap; simp [hF, hM]
                            obtain ⟨hMp', hOnnx'⟩ := hMapPres nm vid sh isC hM1
                            refine ⟨hMp', ?_⟩
                            rw [hOnnx']
                            simp only [envOnnx1, onnxValEnvLookup, hF, Bool.false_eq_true, ↓reduceIte]
                          · intro v hv hEqV
                            apply hVidPres v (by omega)
                            intro nm sh isC hLu1
                            unfold lookupLowerMap at hLu1
                            by_cases hEq : (outName == nm) = true
                            · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
                              rcases hLu1 with ⟨hV, _, _⟩
                              exact absurd hV.symm (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv hNvLe'))
                            · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
                              rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
                              obtain ⟨tv, hO, hC⟩ := hEqV nm sh isC hLu1
                              refine ⟨tv, ?_, ?_⟩
                              · unfold onnxValEnvLookup; simp [hF, hO]
                              · simp only [envCore1, Env.set]
                                have hNe : (v == nvMid) = false := beq_false_of_ne (by omega)
                                rw [hNe, hMidPresLo v hv]; exact hC
                          · intro cNd hcNd bop' hBop' hOpBin x z out outTy hInEq hOutEq hX hZ
                            rcases List.mem_append.mp hcNd with hInGap | hRestMem
                            · rcases List.mem_append.mp hInGap with hInCh | hInCc
                              · exact absurd hOpBin ((hChunkProps cNd hInCh).2.1 bop')
                              · simp only [List.mem_singleton] at hInCc; subst hInCc; cases hOpBin
                            · exact hSubRest cNd hRestMem bop' hBop' hOpBin x z out outTy hInEq hOutEq hX hZ
                          · intro cNd hcNd hOpRed x out outTy hInEq hOutEq hX
                            rcases List.mem_append.mp hcNd with hInGap | hRestMem
                            · rcases List.mem_append.mp hInGap with hInCh | hInCc
                              · have hOutMem : (out, outTy) ∈ cNd.outputs.toList := by rw [hOutEq]; simp
                                obtain ⟨hOutGe, hOutLt⟩ := (hChunkProps cNd hInCh).2.2.2.2 out outTy hOutMem
                                have hOutLt' : out < nvMid := hOutLt
                                apply hVidPres out (Nat.lt_succ_of_lt hOutLt')
                                intro nm sh isC hLu1
                                unfold lookupLowerMap at hLu1
                                by_cases hEq : (outName == nm) = true
                                · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
                                  rcases hLu1 with ⟨hV, _, _⟩
                                  exact absurd hV.symm (Nat.ne_of_lt hOutLt')
                                · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
                                  rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
                                  have hLt := (hRel.2.1 nm out sh isC hLu1).1
                                  exact absurd hLt (Nat.not_lt.mpr hOutGe)
                              · simp only [List.mem_singleton] at hInCc; subst hInCc; cases hOpRed
                            · exact hRedRest cNd hRestMem hOpRed x out outTy hInEq hOutEq hX
                          · intro cNd hcNd c' hOpR x out outTy hInEq hOutEq hX
                            rcases List.mem_append.mp hcNd with hInGap | hRestMem
                            · rcases List.mem_append.mp hInGap with hInCh | hInCc
                              · exact absurd hOpR ((hChunkProps cNd hInCh).2.2.1 c')
                              · simp only [List.mem_singleton] at hInCc; subst hInCc; cases hOpR
                            · exact hReshRest cNd hRestMem c' hOpR x out outTy hInEq hOutEq hX
                        · have hSplitF : (c > maxMultiPassPeReduceChannels && (h' > 1 || w' > 512)) = false :=
                            Bool.eq_false_iff.mpr hSplit
                          simp only [hSplitF, Bool.false_eq_true, ↓reduceIte] at hS7
                          cases hS7
                          dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append] at hTail
                          let envCore1 := Env.set envCore nextVid (liftFp16Tensor yCore)
                          let coreNdDef : IRNode CoreOp := {
                            name := if nd.name.isEmpty then outName else nd.name
                            op := .reduce .mean #[2, 3] true 0
                            inputs := #[inVid]
                            outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
                          }
                          have hEvalCoreNd : evalNode coreFp16QuantSem envCore coreNdDef = some envCore1 :=
                            evalPeReduceNode_coreFp16QuantSem envCore inVid nextVid outShape
                              (if nd.name.isEmpty then outName else nd.name) tvInC yCore
                              hCoreIn hEvalRedC hYCoreSh
                          let mp1Def : OnnxLowerMap := (outName, nextVid, outShape, false) :: mp
                          let envOnnx1 : OnnxValEnv := (outName, yOnnx) :: envOnnx
                          have hRel1 : LowerEnvRel (nextVid + 1) mp1Def envOnnx1 envCore1 := by
                            refine ⟨fun nm => ?_, fun nm vid sh isC hLu1 => ?_, fun v hv => ?_⟩
                            · unfold lookupLowerMap onnxValEnvLookup
                              by_cases hEq : (outName == nm) = true
                              · simp [hEq]
                              · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
                                simp [hF, hRel.1 nm]
                            · unfold lookupLowerMap at hLu1
                              by_cases hEq : (outName == nm) = true
                              · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
                                rcases hLu1 with ⟨rfl, rfl, rfl⟩
                                refine ⟨Nat.lt_succ_self _, yOnnx, yCore, ?_, ?_, hYOnnxSh, hYCoreSh, fun _ => hOutD⟩
                                · unfold onnxValEnvLookup; simp [hEq]
                                · simp [envCore1, Env.set]
                              · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
                                rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
                                obtain ⟨hLt, tvO, tvC, hO, hC, hSO, hSC, hD⟩ := hRel.2.1 nm vid sh isC hLu1
                                refine ⟨Nat.lt_succ_of_lt hLt, tvO, tvC, ?_, ?_, hSO, hSC, hD⟩
                                · unfold onnxValEnvLookup; simp [hF, hO]
                                · simp only [envCore1, Env.set]
                                  have hNe : (vid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hLt)
                                  rw [hNe]; exact hC
                            · simp only [envCore1, Env.set]
                              have hNe : (v == nextVid) = false := beq_false_of_ne (Nat.ne_of_gt hv)
                              rw [hNe]; exact hRel.2.2 v (Nat.le_of_succ_le hv)
                          obtain ⟨envOnnx', envCore', restNew, hEqAcc, hEvalRest, hCoreRest, hRel',
                            hNNRest, hCorePres, hMapPres, hVidPres, hSubRest, hRedRest, hReshRest⟩ :=
                            ih (nextVid + 1) mp1Def (coreNdDef :: acc) envOnnx1 envCore1 hTail hRel1
                              (initEnvMatch_cons hInit hNotDupOnnx)
                          refine ⟨envOnnx', envCore', coreNdDef :: restNew, ?_, ?_, ?_, hRel', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                          · simpa [List.reverse_cons, List.append_assoc] using hEqAcc
                          · unfold evalOnnxNodes
                            simp only [bind, Except.bind, hEvalNd]
                            exact hEvalRest
                          · unfold evalNodes
                            rw [hEvalCoreNd]; exact hCoreRest
                          · intro hNN
                            apply hNNRest
                            obtain ⟨tvInEq, hOInEq, hCInEq, _⟩ := hNN nd.inputs[0]! inVid [1, c, h', w'] inIsC hLu'
                            have hOEq : tvInO = tvInEq := Option.some.inj (hOnnxIn.symm.trans hOInEq)
                            have hCEq : tvInC = tvInEq := by
                              have hUn := congrArg unliftFp16Tensor? (Option.some.inj (hCoreIn.symm.trans hCInEq))
                              rw [unliftFp16Tensor_liftFp16Tensor, unliftFp16Tensor_liftFp16Tensor] at hUn
                              exact Option.some.inj hUn
                            have hYEq : yCore = yOnnx := hYEqOfInputEq (hOEq.trans hCEq.symm)
                            intro nm vid sh isC hLu1
                            unfold lookupLowerMap at hLu1
                            by_cases hEq : (outName == nm) = true
                            · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
                              rcases hLu1 with ⟨rfl, rfl, rfl⟩
                              refine ⟨yOnnx, ?_, ?_, fun _ => hYOnnxNN⟩
                              · unfold onnxValEnvLookup; simp [hEq]
                              · simp [envCore1, Env.set, hYEq]
                            · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
                              rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
                              have hLt : vid < nextVid := (hRel.2.1 nm vid sh isC hLu1).1
                              obtain ⟨tv, hO, hC, hN⟩ := hNN nm vid sh isC hLu1
                              refine ⟨tv, ?_, ?_, hN⟩
                              · unfold onnxValEnvLookup; simp [hF, hO]
                              · simp only [envCore1, Env.set]
                                have hNe : (vid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hLt)
                                rw [hNe]; exact hC
                          · intro v hv
                            rw [hCorePres v (Nat.lt_succ_of_lt hv)]
                            simp only [envCore1, Env.set]
                            have hNe : (v == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hv)
                            rw [hNe]; rfl
                          · intro nm vid sh isC hM
                            have hF := hOutNeOfMem nm vid sh isC hM
                            have hM1 : lookupLowerMap mp1Def nm = some (vid, sh, isC) := by
                              unfold lookupLowerMap; simp [hF, hM]
                            obtain ⟨hMp', hOnnx'⟩ := hMapPres nm vid sh isC hM1
                            refine ⟨hMp', ?_⟩
                            rw [hOnnx']
                            simp only [envOnnx1, onnxValEnvLookup, hF, Bool.false_eq_true, ↓reduceIte]
                          · intro v hv hEqV
                            apply hVidPres v (Nat.lt_succ_of_lt hv)
                            intro nm sh isC hLu1
                            unfold lookupLowerMap at hLu1
                            by_cases hEq : (outName == nm) = true
                            · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
                              rcases hLu1 with ⟨hV, _, _⟩; exact absurd hV (Nat.ne_of_gt hv)
                            · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
                              rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
                              obtain ⟨tv, hO, hC⟩ := hEqV nm sh isC hLu1
                              refine ⟨tv, ?_, ?_⟩
                              · unfold onnxValEnvLookup; simp [hF, hO]
                              · simp only [envCore1, Env.set]
                                have hNe : (v == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hv)
                                rw [hNe]; exact hC
                          · intro cNd hcNd bop' hBop' hOpBin x z out outTy hInEq hOutEq hX hZ
                            rcases List.mem_cons.mp hcNd with rfl | hRestMem
                            · cases hOpBin
                            · exact hSubRest cNd hRestMem bop' hBop' hOpBin x z out outTy hInEq hOutEq hX hZ
                          · intro cNd hcNd hOpRed x out outTy hInEq hOutEq hX
                            rcases List.mem_cons.mp hcNd with rfl | hRestMem
                            · dsimp only [coreNdDef] at hInEq hOutEq
                              have hInList := congrArg Array.toList hInEq
                              have hOutList := congrArg Array.toList hOutEq
                              simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hInList hOutList
                              subst hInList
                              rcases hOutList with ⟨rfl, _⟩
                              have hFI := hOutNeOfMem nd.inputs[0]! inVid [1, c, h', w'] inIsC hLu'
                              have hMI1 : lookupLowerMap mp1Def nd.inputs[0]! = some (inVid, [1, c, h', w'], inIsC) := by
                                unfold lookupLowerMap; simp [hFI, hLu']
                              obtain ⟨hMI', hOI'⟩ := hMapPres nd.inputs[0]! inVid [1, c, h', w'] inIsC hMI1
                              obtain ⟨tvI', hOI'', hCI''⟩ := hX nd.inputs[0]! [1, c, h', w'] inIsC hMI'
                              have hCIPres : envCore' inVid = envCore inVid := by
                                rw [hCorePres inVid (Nat.lt_succ_of_lt hInLt)]
                                simp only [envCore1, Env.set]
                                have hNe : (inVid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hInLt)
                                rw [hNe]; rfl
                              have hOI1 : onnxValEnvLookup envOnnx1 nd.inputs[0]! = some tvInO := by
                                unfold onnxValEnvLookup; simp [hFI, hOnnxIn]
                              have hOEq : tvInO = tvI' := Option.some.inj (hOI1.symm.trans (hOI'.symm.trans hOI''))
                              have hCEq : tvInC = tvI' := by
                                have hUn := congrArg unliftFp16Tensor? (Option.some.inj (hCoreIn.symm.trans (hCIPres.symm.trans hCI'')))
                                rw [unliftFp16Tensor_liftFp16Tensor, unliftFp16Tensor_liftFp16Tensor] at hUn
                                exact Option.some.inj hUn
                              have hYEq : yCore = yOnnx := hYEqOfInputEq (hOEq.trans hCEq.symm)
                              apply hVidPres nextVid (Nat.lt_succ_self _)
                              intro nm sh isC hLu1
                              unfold lookupLowerMap at hLu1
                              by_cases hEq : (outName == nm) = true
                              · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
                                rcases hLu1 with ⟨_, rfl, rfl⟩
                                refine ⟨yOnnx, ?_, ?_⟩
                                · unfold onnxValEnvLookup; simp [hEq]
                                · simp [envCore1, Env.set, hYEq]
                              · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
                                rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
                                have hLt := (hRel.2.1 nm nextVid sh isC hLu1).1
                                exact absurd hLt (Nat.lt_irrefl _)
                            · exact hRedRest cNd hRestMem hOpRed x out outTy hInEq hOutEq hX
                          · intro cNd hcNd c' hOpR x out outTy hInEq hOutEq hX
                            rcases List.mem_cons.mp hcNd with rfl | hRestMem
                            · cases hOpR
                            · exact hReshRest cNd hRestMem c' hOpR x out outTy hInEq hOutEq hX
      · -- Case 7: `"Flatten"`
        rename_i hOpFlat
        obtain ⟨hArity, hS2⟩ := except_ite_throw_ok hS1
        obtain ⟨axis, hAxis, hS3⟩ := except_bind_ok hS2
        obtain ⟨hOutNonEmpty, hS4⟩ := except_ite_throw_ok hS3
        obtain ⟨hNotDup, hS5⟩ := except_ite_throw_ok hS4
        cases hLu : lookupLowerMap mp nd.inputs[0]! with
        | none => simp [hLu] at hS5
        | some p =>
          rcases p with ⟨inVid, inShape, inIsC⟩
          simp only [hLu] at hS5
          obtain ⟨hInNotC, hS6⟩ := except_ite_throw_ok hS5
          cases hSh : inShape with
          | nil => simp [hSh] at hS6
          | cons b rs1 =>
            cases b with
            | zero => simp [hSh] at hS6
            | succ b' =>
              cases b' with
              | succ _ => simp [hSh] at hS6
              | zero =>
                cases rs1 with
                | nil => simp [hSh] at hS6
                | cons c rs2 =>
                  cases rs2 with
                  | nil => simp [hSh] at hS6
                  | cons h' rs3 =>
                    cases h' with
                    | zero => simp [hSh] at hS6
                    | succ h'' =>
                      cases h'' with
                      | succ _ => simp [hSh] at hS6
                      | zero =>
                        cases rs3 with
                        | nil => simp [hSh] at hS6
                        | cons w' rs4 =>
                          cases w' with
                          | zero => simp [hSh] at hS6
                          | succ w'' =>
                            cases w'' with
                            | succ _ => simp [hSh] at hS6
                            | zero =>
                              cases rs4 with
                              | cons _ _ => simp [hSh] at hS6
                              | nil =>
                                simp only [hSh] at hS6
                                obtain ⟨hBounds, hS7⟩ := except_ite_throw_ok hS6
                                obtain ⟨hAxisOk, hS8⟩ := except_ite_throw_ok hS7
                                cases hS8
                                dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append] at hTail
                                have hCPos : 0 < c := by
                                  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hBounds
                                  omega
                                have hLu' : lookupLowerMap mp nd.inputs[0]! = some (inVid, [1, c, 1, 1], inIsC) :=
                                  hSh ▸ hLu
                                obtain ⟨hInLt, tvInO, tvInC, hOnnxIn, hCoreIn, hShInO, hShInC, _⟩ :=
                                  hRel.2.1 nd.inputs[0]! inVid [1, c, 1, 1] inIsC hLu'
                                obtain ⟨yOnnx, hEvalReshO, hYOnnxSh, hYOnnxElem⟩ :=
                                  evalReshape_flatten_exists tvInO c hShInO hCPos
                                obtain ⟨yCore, hEvalReshC, hYCoreSh, _⟩ :=
                                  evalReshape_flatten_exists tvInC c hShInC hCPos
                                let outName := nd.outputs[0]!
                                let outShape : List Nat := [1, c]
                                have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
                                  rw [← hRel.1 outName]
                                  exact hNotDup
                                have hEvalNd : evalOnnxNode envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) := by
                                  unfold evalOnnxNode
                                  simp only [bind, Except.bind, hDomOk, hOp, hOpFlat, hArity, hAxis, hOutNonEmpty,
                                    outName, hNotDupOnnx, Bool.false_eq_true, ↓reduceIte, hOnnxIn, hShInO,
                                    hBounds, hAxisOk, hEvalReshO, pure, Except.pure]
                                let envCore1 := Env.set envCore nextVid (liftFp16Tensor yCore)
                                let coreNdDef : IRNode CoreOp := {
                                  name := if nd.name.isEmpty then outName else nd.name
                                  op := .reshape #[1, c]
                                  inputs := #[inVid]
                                  outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
                                }
                                have hEvalCoreNd : evalNode coreFp16QuantSem envCore coreNdDef = some envCore1 :=
                                  evalReshapeNode_coreFp16QuantSem envCore inVid nextVid #[1, c]
                                    (if nd.name.isEmpty then outName else nd.name) tvInC yCore
                                    hCoreIn hEvalReshC hYCoreSh
                                let mp1Def : OnnxLowerMap := (outName, nextVid, outShape, false) :: mp
                                let envOnnx1 : OnnxValEnv := (outName, yOnnx) :: envOnnx
                                have hOutD : (logicalToDims? outShape).isSome = true := by
                                  simp [outShape, logicalToDims?, hCPos]
                                have hRel1 : LowerEnvRel (nextVid + 1) mp1Def envOnnx1 envCore1 := by
                                  refine ⟨fun nm => ?_, fun nm vid sh isC hLu1 => ?_, fun v hv => ?_⟩
                                  · unfold lookupLowerMap onnxValEnvLookup
                                    by_cases hEq : (outName == nm) = true
                                    · simp [hEq]
                                    · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
                                      simp [hF, hRel.1 nm]
                                  · unfold lookupLowerMap at hLu1
                                    by_cases hEq : (outName == nm) = true
                                    · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
                                      rcases hLu1 with ⟨rfl, rfl, rfl⟩
                                      refine ⟨Nat.lt_succ_self _, yOnnx, yCore, ?_, ?_, hYOnnxSh, hYCoreSh, fun _ => hOutD⟩
                                      · unfold onnxValEnvLookup; simp [hEq]
                                      · simp [envCore1, Env.set]
                                    · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
                                      rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
                                      obtain ⟨hLt, tvO, tvC, hO, hC, hSO, hSC, hD⟩ := hRel.2.1 nm vid sh isC hLu1
                                      refine ⟨Nat.lt_succ_of_lt hLt, tvO, tvC, ?_, ?_, hSO, hSC, hD⟩
                                      · unfold onnxValEnvLookup; simp [hF, hO]
                                      · simp only [envCore1, Env.set]
                                        have hNe : (vid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hLt)
                                        rw [hNe]; exact hC
                                  · simp only [envCore1, Env.set]
                                    have hNe : (v == nextVid) = false := beq_false_of_ne (Nat.ne_of_gt hv)
                                    rw [hNe]; exact hRel.2.2 v (Nat.le_of_succ_le hv)
                                obtain ⟨envOnnx', envCore', restNew, hEqAcc, hEvalRest, hCoreRest, hRel',
                                  hNNRest, hCorePres, hMapPres, hVidPres, hSubRest, hRedRest, hReshRest⟩ :=
                                  ih (nextVid + 1) mp1Def (coreNdDef :: acc) envOnnx1 envCore1 hTail hRel1
                                    (initEnvMatch_cons hInit hNotDupOnnx)
                                have hOutNeOfMem : ∀ nm vid sh isC, lookupLowerMap mp nm = some (vid, sh, isC) → (outName == nm) = false := by
                                  intro nm vid sh isC hM
                                  cases hEq : (outName == nm) with
                                  | false => rfl
                                  | true =>
                                    have hNmEq : outName = nm := beq_iff_eq.mp hEq
                                    have hND : (lookupLowerMap mp outName).isSome = false := hNotDup
                                    rw [hNmEq, hM] at hND; simp at hND
                                have hYEqOfInputEq : tvInO = tvInC → yCore = yOnnx := by
                                  intro hE
                                  subst hE
                                  exact Option.some.inj (hEvalReshC.symm.trans hEvalReshO)
                                refine ⟨envOnnx', envCore', coreNdDef :: restNew, ?_, ?_, ?_, hRel', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                                · simpa [List.reverse_cons, List.append_assoc] using hEqAcc
                                · unfold evalOnnxNodes
                                  simp only [bind, Except.bind, hEvalNd]
                                  exact hEvalRest
                                · unfold evalNodes
                                  rw [hEvalCoreNd]; exact hCoreRest
                                · intro hNN
                                  apply hNNRest
                                  obtain ⟨tvInEq, hOInEq, hCInEq, hInNNFn⟩ := hNN nd.inputs[0]! inVid [1, c, 1, 1] inIsC hLu'
                                  have hOEq : tvInO = tvInEq := Option.some.inj (hOnnxIn.symm.trans hOInEq)
                                  have hCEq : tvInC = tvInEq := by
                                    have hUn := congrArg unliftFp16Tensor? (Option.some.inj (hCoreIn.symm.trans hCInEq))
                                    rw [unliftFp16Tensor_liftFp16Tensor, unliftFp16Tensor_liftFp16Tensor] at hUn
                                    exact Option.some.inj hUn
                                  have hYEq : yCore = yOnnx := hYEqOfInputEq (hOEq.trans hCEq.symm)
                                  have hInNN : ∀ idx, isF16NaN (tvInO.data idx) = false := hOEq ▸ hInNNFn hInNotC
                                  intro nm vid sh isC hLu1
                                  unfold lookupLowerMap at hLu1
                                  by_cases hEq : (outName == nm) = true
                                  · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
                                    rcases hLu1 with ⟨rfl, rfl, rfl⟩
                                    refine ⟨yOnnx, ?_, ?_, fun _ idx => ?_⟩
                                    · unfold onnxValEnvLookup; simp [hEq]
                                    · simp [envCore1, Env.set, hYEq]
                                    · obtain ⟨idx', hIdxEq⟩ := hYOnnxElem idx
                                      rw [hIdxEq]; exact hInNN idx'
                                  · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
                                    rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
                                    have hLt : vid < nextVid := (hRel.2.1 nm vid sh isC hLu1).1
                                    obtain ⟨tv, hO, hC, hN⟩ := hNN nm vid sh isC hLu1
                                    refine ⟨tv, ?_, ?_, hN⟩
                                    · unfold onnxValEnvLookup; simp [hF, hO]
                                    · simp only [envCore1, Env.set]
                                      have hNe : (vid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hLt)
                                      rw [hNe]; exact hC
                                · intro v hv
                                  rw [hCorePres v (Nat.lt_succ_of_lt hv)]
                                  simp only [envCore1, Env.set]
                                  have hNe : (v == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hv)
                                  rw [hNe]; rfl
                                · intro nm vid sh isC hM
                                  have hF := hOutNeOfMem nm vid sh isC hM
                                  have hM1 : lookupLowerMap mp1Def nm = some (vid, sh, isC) := by
                                    unfold lookupLowerMap; simp [hF, hM]
                                  obtain ⟨hMp', hOnnx'⟩ := hMapPres nm vid sh isC hM1
                                  refine ⟨hMp', ?_⟩
                                  rw [hOnnx']
                                  simp only [envOnnx1, onnxValEnvLookup, hF, Bool.false_eq_true, ↓reduceIte]
                                · intro v hv hEqV
                                  apply hVidPres v (Nat.lt_succ_of_lt hv)
                                  intro nm sh isC hLu1
                                  unfold lookupLowerMap at hLu1
                                  by_cases hEq : (outName == nm) = true
                                  · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
                                    rcases hLu1 with ⟨hV, _, _⟩; exact absurd hV (Nat.ne_of_gt hv)
                                  · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
                                    rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
                                    obtain ⟨tv, hO, hC⟩ := hEqV nm sh isC hLu1
                                    refine ⟨tv, ?_, ?_⟩
                                    · unfold onnxValEnvLookup; simp [hF, hO]
                                    · simp only [envCore1, Env.set]
                                      have hNe : (v == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hv)
                                      rw [hNe]; exact hC
                                · intro cNd hcNd bop' hBop' hOpBin x z out outTy hInEq hOutEq hX hZ
                                  rcases List.mem_cons.mp hcNd with rfl | hRestMem
                                  · cases hOpBin
                                  · exact hSubRest cNd hRestMem bop' hBop' hOpBin x z out outTy hInEq hOutEq hX hZ
                                · intro cNd hcNd hOpRed x out outTy hInEq hOutEq hX
                                  rcases List.mem_cons.mp hcNd with rfl | hRestMem
                                  · cases hOpRed
                                  · exact hRedRest cNd hRestMem hOpRed x out outTy hInEq hOutEq hX
                                · intro cNd hcNd c' hOpR x out outTy hInEq hOutEq hX
                                  rcases List.mem_cons.mp hcNd with rfl | hRestMem
                                  · dsimp only [coreNdDef] at hInEq hOutEq
                                    have hInList := congrArg Array.toList hInEq
                                    have hOutList := congrArg Array.toList hOutEq
                                    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hInList hOutList
                                    subst hInList
                                    rcases hOutList with ⟨rfl, _⟩
                                    have hFI := hOutNeOfMem nd.inputs[0]! inVid [1, c, 1, 1] inIsC hLu'
                                    have hMI1 : lookupLowerMap mp1Def nd.inputs[0]! = some (inVid, [1, c, 1, 1], inIsC) := by
                                      unfold lookupLowerMap; simp [hFI, hLu']
                                    obtain ⟨hMI', hOI'⟩ := hMapPres nd.inputs[0]! inVid [1, c, 1, 1] inIsC hMI1
                                    obtain ⟨tvI', hOI'', hCI''⟩ := hX nd.inputs[0]! [1, c, 1, 1] inIsC hMI'
                                    have hCIPres : envCore' inVid = envCore inVid := by
                                      rw [hCorePres inVid (Nat.lt_succ_of_lt hInLt)]
                                      simp only [envCore1, Env.set]
                                      have hNe : (inVid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hInLt)
                                      rw [hNe]; rfl
                                    have hOI1 : onnxValEnvLookup envOnnx1 nd.inputs[0]! = some tvInO := by
                                      unfold onnxValEnvLookup; simp [hFI, hOnnxIn]
                                    have hOEq : tvInO = tvI' := Option.some.inj (hOI1.symm.trans (hOI'.symm.trans hOI''))
                                    have hCEq : tvInC = tvI' := by
                                      have hUn := congrArg unliftFp16Tensor? (Option.some.inj (hCoreIn.symm.trans (hCIPres.symm.trans hCI'')))
                                      rw [unliftFp16Tensor_liftFp16Tensor, unliftFp16Tensor_liftFp16Tensor] at hUn
                                      exact Option.some.inj hUn
                                    have hYEq : yCore = yOnnx := hYEqOfInputEq (hOEq.trans hCEq.symm)
                                    apply hVidPres nextVid (Nat.lt_succ_self _)
                                    intro nm sh isC hLu1
                                    unfold lookupLowerMap at hLu1
                                    by_cases hEq : (outName == nm) = true
                                    · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
                                      rcases hLu1 with ⟨_, rfl, rfl⟩
                                      refine ⟨yOnnx, ?_, ?_⟩
                                      · unfold onnxValEnvLookup; simp [hEq]
                                      · simp [envCore1, Env.set, hYEq]
                                    · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
                                      rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
                                      have hLt := (hRel.2.1 nm nextVid sh isC hLu1).1
                                      exact absurd hLt (Nat.lt_irrefl _)
                                  · exact hReshRest cNd hRestMem c' hOpR x out outTy hInEq hOutEq hX
      · -- Case 8: `"Gemm"`
        rename_i hOpGemm
        obtain ⟨hArity, hS2⟩ := except_ite_throw_ok hS1
        obtain ⟨⟨⟩, hAttrs, hS3⟩ := except_bind_ok hS2
        obtain ⟨hOutNonEmpty, hS4⟩ := except_ite_throw_ok hS3
        obtain ⟨hNotDup, hS5⟩ := except_ite_throw_ok hS4
        cases hLuA : lookupLowerMap mp nd.inputs[0]! with
        | none => simp [hLuA] at hS5
        | some pA =>
          rcases pA with ⟨aVid, aShape, aIsC⟩
          simp only [hLuA] at hS5
          obtain ⟨_, hS6⟩ := except_ite_throw_ok hS5
          cases hInitB : lookupOnnxInitSpec inits nd.inputs[1]! with
          | none => simp [hInitB] at hS6
          | some bSpec =>
            simp only [hInitB] at hS6
            let cName? : Option String :=
              if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none
            obtain ⟨cInfo?, hCRes, hS7⟩ := except_bind_ok hS6
            have hCInfoExtract : ∃ (tvCO? tvCC? : Option (TensorVal UInt16)),
                ((cName? = none ∧ tvCO? = none) ∨
                 (∃ cn c, cName? = some cn ∧ onnxValEnvLookup envOnnx cn = some c ∧ tvCO? = some c)) ∧
                tvCO?.map TensorVal.shape = cInfo?.map Prod.snd ∧
                tvCC?.map TensorVal.shape = cInfo?.map Prod.snd ∧
                (match cInfo?.map Prod.fst, tvCC? with
                  | none, none => True
                  | some cVid, some tvC => cVid < nextVid ∧ envCore cVid = some (liftFp16Tensor tvC)
                  | _, _ => False) ∧
                (AllNonNaNAndEq mp envOnnx envCore → tvCO? = tvCC?) := by
              cases hCN : cName? with
              | none =>
                have hCN' : (if (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true then some nd.inputs[2]! else none) = none := hCN
                unfold lookupGemmBias at hCRes
                rw [hCN'] at hCRes; dsimp only at hCRes
                cases hCRes
                exact ⟨none, none, Or.inl ⟨rfl, rfl⟩, rfl, rfl, trivial, fun _ => rfl⟩
              | some cn =>
                have hCN' : (if (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true then some nd.inputs[2]! else none) = some cn := hCN
                unfold lookupGemmBias at hCRes
                rw [hCN'] at hCRes; dsimp only at hCRes
                cases hLuC : lookupLowerMap mp cn with
                | none => rw [hLuC] at hCRes; cases hCRes
                | some pC =>
                  rcases pC with ⟨cVid, cShape, cIsC⟩
                  rw [hLuC] at hCRes; dsimp only at hCRes
                  cases hCI : (!cIsC) with
                  | true => rw [hCI] at hCRes; simp only [↓reduceIte] at hCRes; cases hCRes
                  | false =>
                    rw [hCI] at hCRes
                    simp only [Bool.false_eq_true, ↓reduceIte] at hCRes
                    cases hCRes
                    obtain ⟨hCLt, tvCO, tvCC, hOnnxC, hCoreC, hShCO, hShCC, _⟩ :=
                      hRel.2.1 cn cVid cShape cIsC hLuC
                    refine ⟨some tvCO, some tvCC,
                      Or.inr ⟨cn, tvCO, rfl, hOnnxC, rfl⟩, by simp [hShCO], by simp [hShCC], ⟨hCLt, hCoreC⟩, fun hNN => ?_⟩
                    obtain ⟨tvCEq, hOCEq, hCCEq, _⟩ := hNN cn cVid cShape cIsC hLuC
                    have hCOEq : tvCO = tvCEq := Option.some.inj (hOnnxC.symm.trans hOCEq)
                    have hCCEq' : tvCC = tvCEq := by
                      have hUn := congrArg unliftFp16Tensor? (Option.some.inj (hCoreC.symm.trans hCCEq))
                      rw [unliftFp16Tensor_liftFp16Tensor, unliftFp16Tensor_liftFp16Tensor] at hUn
                      exact Option.some.inj hUn
                    rw [hCOEq, hCCEq']
            obtain ⟨tvCO?, tvCC?, hBiasOnnx, hShCOEq, hShCCEq, hBiasCore, hBiasEqOfNN⟩ := hCInfoExtract
            cases hASh : aShape with
            | nil => rw [hASh] at hS7; cases hS7
            | cons a0 as1 =>
              cases a0 with
              | zero => rw [hASh] at hS7; cases hS7
              | succ a0' =>
                cases a0' with
                | succ _ => rw [hASh] at hS7; cases hS7
                | zero =>
                  cases as1 with
                  | nil => rw [hASh] at hS7; cases hS7
                  | cons cin as2 =>
                    cases as2 with
                    | cons _ _ => rw [hASh] at hS7; cases hS7
                    | nil =>
                      cases hBSh : bSpec.shape with
                      | nil => rw [hASh, hBSh] at hS7; cases hS7
                      | cons cout bs1 =>
                        cases bs1 with
                        | nil => rw [hASh, hBSh] at hS7; cases hS7
                        | cons cinB bs2 =>
                          cases bs2 with
                          | cons _ _ => rw [hASh, hBSh] at hS7; cases hS7
                          | nil =>
                            rw [hASh, hBSh] at hS7
                            obtain ⟨hCinNe, hS8⟩ := except_ite_throw_ok hS7
                            obtain ⟨hBounds, hS9⟩ := except_ite_throw_ok hS8
                            obtain ⟨⟨⟩, hBiasChk, hS10⟩ := except_bind_ok hS9
                            cases hS10
                            simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
                              List.cons_append] at hTail
                            have hCinEq : cinB = cin := by simpa [bne_eq_false_iff_eq] using hCinNe
                            have hDimsPos : 0 < cin ∧ 0 < cout := by
                              simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not,
                                Nat.not_lt] at hBounds
                              omega
                            have hCShapeOk : ∀ c, cInfo? = some c → c.2 = [cout] := by
                              intro c hc
                              unfold checkGemmBiasShape at hBiasChk
                              rw [hc] at hBiasChk
                              rcases c with ⟨cVid, cSh⟩
                              dsimp only at hBiasChk
                              split at hBiasChk
                              · cases hBiasChk
                              · rename_i hF; simpa [bne_eq_false_iff_eq] using hF
                            have hCOShapeOk : ∀ b, tvCO? = some b → b.shape = [cout] := by
                              intro b hb
                              have hm := hShCOEq
                              rw [hb, Option.map_some] at hm
                              cases hc : cInfo? with
                              | none => rw [hc] at hm; cases hm
                              | some c =>
                                rw [hc, Option.map_some, Option.some.injEq] at hm
                                exact hm.trans (hCShapeOk c hc)
                            have hCCShapeOk : ∀ b, tvCC? = some b → b.shape = [cout] := by
                              intro b hb
                              have hm := hShCCEq
                              rw [hb, Option.map_some] at hm
                              cases hc : cInfo? with
                              | none => rw [hc] at hm; cases hm
                              | some c =>
                                rw [hc, Option.map_some, Option.some.injEq] at hm
                                exact hm.trans (hCShapeOk c hc)
                            have hLuA' : lookupLowerMap mp nd.inputs[0]! = some (aVid, [1, cin], aIsC) :=
                              hASh ▸ hLuA
                            obtain ⟨hALt, tvAO, tvAC, hOnnxA, hCoreA, hShAO, hShAC, _⟩ :=
                              hRel.2.1 nd.inputs[0]! aVid [1, cin] aIsC hLuA'
                            have hOnnxB := hInit nd.inputs[1]! bSpec hInitB
                            let outName := nd.outputs[0]!
                            let w4D : TensorVal UInt16 := {
                              shape := [cout, cin, 1, 1]
                              data := fun idx => (f16BytesToWords bSpec.fp16Bytes).getD idx.val 0x0000
                            }
                            have hProd4D : shapeProd [cout, cin, 1, 1] = shapeProd bSpec.shape := by
                              rw [hBSh, hCinEq]; simp [shapeProd]
                            let spec4D : OnnxInitSpec := {
                              name := if nd.name.isEmpty then s!"{outName}_w4d" else s!"{nd.name}_w4d"
                              shape := [cout, cin, 1, 1]
                              fp16Bytes := bSpec.fp16Bytes
                              posDims := by
                                simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq, Bool.and_eq_true]
                                exact ⟨hDimsPos.2, hDimsPos.1, Nat.zero_lt_one, Nat.zero_lt_one⟩
                              bytesSize := by rw [hProd4D]; exact bSpec.bytesSize
                            }
                            obtain ⟨hOutDimsSome, yOnnx, hEvalConvO, hYOnnxSh, hYOnnxNN⟩ :=
                              evalCoreConvVal_exists_gemm tvAO w4D tvCO? cin cout hShAO rfl hCOShapeOk hDimsPos.1 hDimsPos.2
                            obtain ⟨_, yCore, hEvalConvC, hYCoreSh, _⟩ :=
                              evalCoreConvVal_exists_gemm tvAC w4D tvCC? cin cout hShAC rfl hCCShapeOk hDimsPos.1 hDimsPos.2
                            have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
                              rw [← hRel.1 outName]
                              exact hNotDup
                            have hEvalNd : evalOnnxNode envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) := by
                              unfold evalOnnxNode
                              simp only [bind, Except.bind, hDomOk, hOp, hOpGemm, hArity, hAttrs, hOutNonEmpty,
                                outName, hNotDupOnnx, Bool.false_eq_true, ↓reduceIte, hOnnxA, hOnnxB]
                              rcases hBiasOnnx with ⟨hCN, hTvNone⟩ | ⟨cn, cVal, hCN, hLuC, hTvSome⟩
                              · have hCN' : (if (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true then some nd.inputs[2]! else none) = none := hCN
                                rw [hCN']
                                dsimp only [pure, Except.pure, bind, Except.bind]
                                subst hTvNone
                                split
                                · rename_i cin_o cout_o cinB_o hAShO hBShO
                                  have hA2 : [1, cin_o] = [1, cin] := hAShO.symm.trans hShAO
                                  have hCinO : cin_o = cin := by injection hA2 with _ hA3; injection hA3
                                  have hB2 : [cout_o, cinB_o] = [cout, cinB] := hBShO.symm.trans hBSh
                                  have hCoutO : cout_o = cout := by injection hB2
                                  have hCinBO : cinB_o = cinB := by injection hB2 with _ hB3; injection hB3
                                  rcases hCinO.symm with rfl; rcases hCoutO.symm with rfl; rcases hCinBO.symm with rfl
                                  simp only [hCinNe, hBounds, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
                                  change (match evalCoreConvVal 1 1 1 1 #[0, 0, 0, 0] 1 .none tvAO w4D none { shape := #[1, cout], dtype := .fp16 } with
                                    | some [y] => Except.ok ((outName, y) :: envOnnx)
                                    | _ => throw _) = _
                                  rw [hEvalConvO]
                                · rename_i hContra
                                  exact False.elim (hContra cin cout cinB hShAO hBSh)
                              · have hCN' : (if (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true then some nd.inputs[2]! else none) = some cn := hCN
                                rw [hCN']; dsimp only
                                rw [hLuC]
                                dsimp only [pure, Except.pure, bind, Except.bind]
                                subst hTvSome
                                have hCValSh : cVal.shape = [cout] := hCOShapeOk cVal rfl
                                have hCValNe : (cVal.shape != [cout]) = false := by rw [hCValSh]; simp
                                split
                                · rename_i cin_o cout_o cinB_o hAShO hBShO
                                  have hA2 : [1, cin_o] = [1, cin] := hAShO.symm.trans hShAO
                                  have hCinO : cin_o = cin := by injection hA2 with _ hA3; injection hA3
                                  have hB2 : [cout_o, cinB_o] = [cout, cinB] := hBShO.symm.trans hBSh
                                  have hCoutO : cout_o = cout := by injection hB2
                                  have hCinBO : cinB_o = cinB := by injection hB2 with _ hB3; injection hB3
                                  rcases hCinO.symm with rfl; rcases hCoutO.symm with rfl; rcases hCinBO.symm with rfl
                                  simp only [hCinNe, hBounds, hCValNe, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
                                  change (match evalCoreConvVal 1 1 1 1 #[0, 0, 0, 0] 1 .none tvAO w4D (some cVal) { shape := #[1, cout], dtype := .fp16 } with
                                    | some [y] => Except.ok ((outName, y) :: envOnnx)
                                    | _ => throw _) = _
                                  rw [hEvalConvO]
                                · rename_i hContra
                                  exact False.elim (hContra cin cout cinB hShAO hBSh)
                            let w4DNodeDef : IRNode CoreOp := {
                              name := if nd.name.isEmpty then s!"{outName}_w4d" else s!"{nd.name}_w4d"
                              op := .const (.fp16 bSpec.fp16Bytes)
                              inputs := #[]
                              outputs := #[(nextVid, { shape := #[cout, cin, 1, 1], dtype := .fp16 })]
                            }
                            let convNodeDef : IRNode CoreOp := {
                              name := if nd.name.isEmpty then outName else nd.name
                              op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 cInfo?.isSome .none
                              inputs := match cInfo? with
                                | none => #[aVid, nextVid]
                                | some (cVid, _) => #[aVid, nextVid, cVid]
                              outputs := #[(nextVid + 1, { shape := #[1, cout], dtype := .fp16 })]
                            }
                            let envCore1 := Env.set envCore nextVid (liftFp16Tensor w4D)
                            let envCore2 := Env.set envCore1 (nextVid + 1) (liftFp16Tensor yCore)
                            have hEvalW4D : evalNode coreFp16QuantSem envCore w4DNodeDef = some envCore1 :=
                              evalConstNode_coreFp16QuantSem envCore nextVid spec4D
                            have hCoreA1 : envCore1 aVid = some (liftFp16Tensor tvAC) := by
                              simp only [envCore1, Env.set]
                              have hNe : (aVid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hALt)
                              rw [hNe]; exact hCoreA
                            have hCoreW1 : envCore1 nextVid = some (liftFp16Tensor w4D) := by
                              simp [envCore1, Env.set]
                            have hEvalConv : evalNode coreFp16QuantSem envCore1 convNodeDef = some envCore2 := by
                              let rcGemm : ResolvedOnnxConv := {
                                kh := 1, kw := 1, sy := 1, sx := 1, pads := #[0, 0, 0, 0], groups := 1,
                                outShape := [1, cout]
                              }
                              cases cInfo? with
                              | none =>
                                cases tvCC? with
                                | none =>
                                  exact evalConvNode_coreFp16QuantSem envCore1 aVid nextVid (nextVid + 1)
                                    none rcGemm (if nd.name.isEmpty then outName else nd.name)
                                    tvAC w4D none yCore hCoreA1 hCoreW1 trivial hEvalConvC hYCoreSh
                                | some _ => cases hBiasCore
                              | some cp =>
                                rcases cp with ⟨cVid, cSh⟩
                                cases tvCC? with
                                | none => cases hBiasCore
                                | some tvC =>
                                  have hCoreC1 : envCore1 cVid = some (liftFp16Tensor tvC) := by
                                    simp only [envCore1, Env.set]
                                    have hNe : (cVid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hBiasCore.1)
                                    rw [hNe]; exact hBiasCore.2
                                  exact evalConvNode_coreFp16QuantSem envCore1 aVid nextVid (nextVid + 1)
                                    (some cVid) rcGemm (if nd.name.isEmpty then outName else nd.name)
                                    tvAC w4D (some tvC) yCore hCoreA1 hCoreW1 hCoreC1 hEvalConvC hYCoreSh
                            let mp1Def : OnnxLowerMap := (outName, nextVid + 1, [1, cout], false) :: mp
                            let envOnnx1 : OnnxValEnv := (outName, yOnnx) :: envOnnx
                            have hRel1 : LowerEnvRel (nextVid + 2) mp1Def envOnnx1 envCore2 := by
                              refine ⟨fun nm => ?_, fun nm vid sh isC hLu1 => ?_, fun v hv => ?_⟩
                              · unfold lookupLowerMap onnxValEnvLookup
                                by_cases hEq : (outName == nm) = true
                                · simp [hEq]
                                · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
                                  simp [hF, hRel.1 nm]
                              · unfold lookupLowerMap at hLu1
                                by_cases hEq : (outName == nm) = true
                                · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
                                  rcases hLu1 with ⟨rfl, rfl, rfl⟩
                                  refine ⟨Nat.lt_succ_self _, yOnnx, yCore, ?_, ?_, hYOnnxSh, hYCoreSh, fun _ => hOutDimsSome⟩
                                  · unfold onnxValEnvLookup; simp [hEq]
                                  · simp [envCore2, Env.set]
                                · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
                                  rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
                                  obtain ⟨hLt, tvO, tvC, hO, hC, hSO, hSC, hD⟩ := hRel.2.1 nm vid sh isC hLu1
                                  refine ⟨Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hLt), tvO, tvC, ?_, ?_, hSO, hSC, hD⟩
                                  · unfold onnxValEnvLookup; simp [hF, hO]
                                  · simp only [envCore2, envCore1, Env.set]
                                    have hNe1 : (vid == nextVid + 1) = false := beq_false_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_lt hLt))
                                    have hNe0 : (vid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hLt)
                                    rw [hNe1, hNe0]; exact hC
                              · simp only [envCore2, envCore1, Env.set]
                                have hNe1 : (v == nextVid + 1) = false := beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hv))
                                have hNe0 : (v == nextVid) = false := beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) hv))
                                rw [hNe1, hNe0]; exact hRel.2.2 v (Nat.le_trans (Nat.le_succ_of_le (Nat.le_succ _)) hv)
                            have hTail' : lowerOnnxNodes inits (nextVid + 2) mp1Def rest (convNodeDef :: w4DNodeDef :: acc) =
                                .ok (nextVid', mp', coreNodes) := by
                              cases cInfo? <;> exact hTail
                            obtain ⟨envOnnx', envCore', restNew, hEqAcc, hEvalRest, hCoreRest, hRel',
                              hNNRest, hCorePres, hMapPres, hVidPres, hSubRest, hRedRest, hReshRest⟩ :=
                              ih (nextVid + 2) mp1Def (convNodeDef :: w4DNodeDef :: acc) envOnnx1 envCore2 hTail' hRel1
                                (initEnvMatch_cons hInit hNotDupOnnx)
                            have hOutNeOfMem : ∀ nm vid sh isC, lookupLowerMap mp nm = some (vid, sh, isC) → (outName == nm) = false := by
                              intro nm vid sh isC hM
                              cases hEq : (outName == nm) with
                              | false => rfl
                              | true =>
                                have hNmEq : outName = nm := beq_iff_eq.mp hEq
                                have hND : (lookupLowerMap mp outName).isSome = false := hNotDup
                                rw [hNmEq, hM] at hND; simp at hND
                            refine ⟨envOnnx', envCore', w4DNodeDef :: convNodeDef :: restNew, ?_, ?_, ?_, hRel', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                            · simpa [List.reverse_cons, List.append_assoc] using hEqAcc
                            · unfold evalOnnxNodes
                              simp only [bind, Except.bind, hEvalNd]
                              exact hEvalRest
                            · unfold evalNodes
                              rw [hEvalW4D]; dsimp only
                              unfold evalNodes
                              rw [hEvalConv]; dsimp only
                              exact hCoreRest
                            · intro hNN
                              apply hNNRest
                              obtain ⟨tvAEq, hOAEq, hCAEq, _⟩ := hNN nd.inputs[0]! aVid [1, cin] aIsC hLuA'
                              have hAOEq : tvAO = tvAEq := Option.some.inj (hOnnxA.symm.trans hOAEq)
                              have hACEq : tvAC = tvAEq := by
                                have hUn := congrArg unliftFp16Tensor? (Option.some.inj (hCoreA.symm.trans hCAEq))
                                rw [unliftFp16Tensor_liftFp16Tensor, unliftFp16Tensor_liftFp16Tensor] at hUn
                                exact Option.some.inj hUn
                              have hYEq : yCore = yOnnx := by
                                have hAE : tvAO = tvAC := hAOEq.trans hACEq.symm
                                have hCE : tvCO? = tvCC? := hBiasEqOfNN hNN
                                rw [hAE, hCE] at hEvalConvO
                                have hS := Option.some.inj (hEvalConvC.symm.trans hEvalConvO)
                                cases hS; rfl
                              intro nm vid sh isC hLu1
                              unfold lookupLowerMap at hLu1
                              by_cases hEq : (outName == nm) = true
                              · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
                                rcases hLu1 with ⟨rfl, rfl, rfl⟩
                                refine ⟨yOnnx, ?_, ?_, fun _ => hYOnnxNN⟩
                                · unfold onnxValEnvLookup; simp [hEq]
                                · simp [envCore2, Env.set, hYEq]
                              · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
                                rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
                                have hLt : vid < nextVid := (hRel.2.1 nm vid sh isC hLu1).1
                                obtain ⟨tv, hO, hC, hN⟩ := hNN nm vid sh isC hLu1
                                refine ⟨tv, ?_, ?_, hN⟩
                                · unfold onnxValEnvLookup; simp [hF, hO]
                                · simp only [envCore2, envCore1, Env.set]
                                  have hNe1 : (vid == nextVid + 1) = false := beq_false_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_lt hLt))
                                  have hNe0 : (vid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hLt)
                                  rw [hNe1, hNe0]; exact hC
                            · intro v hv
                              rw [hCorePres v (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hv))]
                              simp only [envCore2, envCore1, Env.set]
                              have hNe1 : (v == nextVid + 1) = false := beq_false_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_lt hv))
                              have hNe0 : (v == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hv)
                              rw [hNe1, hNe0]; rfl
                            · intro nm vid sh isC hM
                              have hF := hOutNeOfMem nm vid sh isC hM
                              have hM1 : lookupLowerMap mp1Def nm = some (vid, sh, isC) := by
                                unfold lookupLowerMap; simp [hF, hM]
                              obtain ⟨hMp', hOnnx'⟩ := hMapPres nm vid sh isC hM1
                              refine ⟨hMp', ?_⟩
                              rw [hOnnx']
                              simp only [envOnnx1, onnxValEnvLookup, hF, Bool.false_eq_true, ↓reduceIte]
                            · intro v hv hEqV
                              apply hVidPres v (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hv))
                              intro nm sh isC hLu1
                              unfold lookupLowerMap at hLu1
                              by_cases hEq : (outName == nm) = true
                              · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
                                rcases hLu1 with ⟨hV, _, _⟩
                                exact absurd (hV ▸ hv) (Nat.not_lt.mpr (Nat.le_succ _))
                              · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
                                rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
                                obtain ⟨tv, hO, hC⟩ := hEqV nm sh isC hLu1
                                refine ⟨tv, ?_, ?_⟩
                                · unfold onnxValEnvLookup; simp [hF, hO]
                                · simp only [envCore2, envCore1, Env.set]
                                  have hNe1 : (v == nextVid + 1) = false := beq_false_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_lt hv))
                                  have hNe0 : (v == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hv)
                                  rw [hNe1, hNe0]; exact hC
                            · intro cNd hcNd bop' hBop' hOpBin x z out outTy hInEq hOutEq hX hZ
                              rcases List.mem_cons.mp hcNd with rfl | hMem1
                              · cases hOpBin
                              · rcases List.mem_cons.mp hMem1 with rfl | hRestMem
                                · cases hOpBin
                                · exact hSubRest cNd hRestMem bop' hBop' hOpBin x z out outTy hInEq hOutEq hX hZ
                            · intro cNd hcNd hOpRed x out outTy hInEq hOutEq hX
                              rcases List.mem_cons.mp hcNd with rfl | hMem1
                              · cases hOpRed
                              · rcases List.mem_cons.mp hMem1 with rfl | hRestMem
                                · cases hOpRed
                                · exact hRedRest cNd hRestMem hOpRed x out outTy hInEq hOutEq hX
                            · intro cNd hcNd c' hOpR x out outTy hInEq hOutEq hX
                              rcases List.mem_cons.mp hcNd with rfl | hMem1
                              · cases hOpR
                              · rcases List.mem_cons.mp hMem1 with rfl | hRestMem
                                · cases hOpR
                                · exact hReshRest cNd hRestMem c' hOpR x out outTy hInEq hOutEq hX
      · cases hS1

private theorem resolveOnnxOutputs_sim
    (vis : List OnnxValueInfo) (outVids : List ValueId)
    (nextVid : Nat) (mp : OnnxLowerMap)
    (envOnnx : OnnxValEnv) (envCore : Env CoreQuantScalar)
    (hRes : resolveOnnxOutputs mp vis = .ok outVids)
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hOutsEq : ∀ v ∈ outVids, OnnxCoreVidEq mp envOnnx envCore v) :
    ∃ (ysCore : List (TensorVal UInt16)) (outSurfs : List (Machine.Surface UInt16)),
      lookupAll envCore outVids = some (ysCore.map liftFp16Tensor) ∧
      collectOnnxOutputs envOnnx vis = .ok outSurfs ∧
      ∃ hLen : outSurfs.length = ysCore.length,
        ∀ (i : Nat) (hi : i < ysCore.length),
          ∃ (d : TensorDims) (hsh : logicalToDims? ysCore[i].shape = some d),
            outSurfs[i]'(hLen.symm ▸ hi) = surfaceOf d (tensorValToTensorLogical d ysCore[i] hsh) := by
  induction vis generalizing outVids with
  | nil =>
    unfold resolveOnnxOutputs at hRes
    cases hRes
    exact ⟨[], [], rfl, rfl, rfl, fun i hi => by cases hi⟩
  | cons vi rest ih =>
    unfold resolveOnnxOutputs at hRes
    cases hLu : lookupLowerMap mp vi.name with
    | none => simp [hLu] at hRes
    | some p =>
      rcases p with ⟨outVid, outShape, outIsC⟩
      simp only [hLu] at hRes
      obtain ⟨hNotC, hRes0⟩ := except_ite_throw_ok hRes
      obtain ⟨⟨⟩, hChk, hRes1⟩ := except_bind_ok hRes0
      obtain ⟨tailVids, hRest, hPure⟩ := except_bind_ok hRes1
      cases hPure
      obtain ⟨_, tvO, tvC, hOnnxR, hCoreR, hTvOSh, _, hDimsFn⟩ := hRel.2.1 vi.name outVid outShape outIsC hLu
      have hDimsSome : (logicalToDims? outShape).isSome = true := hDimsFn hNotC
      obtain ⟨tv, hOnnx, hCore⟩ := hOutsEq outVid List.mem_cons_self vi.name outShape outIsC hLu
      have hTvEqO : tv = tvO := Option.some.inj (hOnnx.symm.trans hOnnxR)
      have hTvSh : tv.shape = outShape := hTvEqO ▸ hTvOSh
      obtain ⟨d, hD⟩ := Option.isSome_iff_exists.mp hDimsSome
      obtain ⟨ysTail, surfsTail, hEvTail, hColTail, hLenTail, hAtTail⟩ :=
        ih tailVids hRest (fun v hv => hOutsEq v (List.mem_cons_of_mem _ hv))
      have hD' : logicalToDims? tv.shape = some d := hTvSh.symm ▸ hD
      refine ⟨tv :: ysTail,
        surfaceOf d (tensorValToTensorLogical d tv hD') :: surfsTail,
        ?_, ?_, by simp [hLenTail], fun i hi => ?_⟩
      · unfold lookupAll
        rw [hCore, hEvTail]; rfl
      · unfold collectOnnxOutputs
        simp only [bind, Except.bind, hOnnx, hTvSh, hChk]
        split
        · rename_i hN; rw [hD'] at hN; cases hN
        · rename_i d2 hD2
          have hEqD : d2 = d := Option.some.inj (hD2.symm.trans hD')
          subst hEqD
          simp only [hColTail, pure, Except.pure]
      · cases i with
        | zero => exact ⟨d, hD', rfl⟩
        | succ i' => exact hAtTail i' (Nat.lt_of_succ_lt_succ hi)

private theorem unliftFp16Tensors_map_liftFp16Tensor (ys : List (TensorVal UInt16)) :
    unliftFp16Tensors? (ys.map liftFp16Tensor) = some ys := by
  induction ys with
  | nil => rfl
  | cons y rest ih =>
    rw [List.map_cons]
    unfold unliftFp16Tensors?
    rw [unliftFp16Tensor_liftFp16Tensor, ih]

private theorem registerOnnxInputs_inputs_list
    (specs : List OnnxInputSpec) (nextVid : Nat) (mp : OnnxLowerMap)
    (acc : List (ValueId × String × TensorType)) :
    (registerOnnxInputs specs nextVid mp acc).2.2 =
      acc.reverse ++ specs.zipIdx.map (fun p =>
        (nextVid + p.2, p.1.name, { shape := p.1.shape.toArray, dtype := .fp16 })) := by
  induction specs generalizing nextVid mp acc with
  | nil => simp [registerOnnxInputs]
  | cons s rest ih =>
    unfold registerOnnxInputs
    rw [ih]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.zipIdx_cons,
      List.map_cons, Nat.add_zero]
    congr 1; congr 1
    rw [List.zipIdx_succ, List.map_map]
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply]
    have : nextVid + 1 + p.2 = nextVid + (p.2 + 1) := by omega
    rw [this]

private theorem inputShapesMatch_of_specs
    (specs : List OnnxInputSpec) (envCore : Env CoreQuantScalar) (base : Nat)
    (hAt : ∀ (i : Fin specs.length),
      ∃ tv : TensorVal UInt16,
        envCore (base + i.val) = some (liftFp16Tensor tv) ∧
        tv.shape = (specs[i]'i.isLt).shape) :
    inputShapesMatch envCore (specs.zipIdx.map fun p =>
      (base + p.2, p.1.name, ({ shape := p.1.shape.toArray, dtype := .fp16 } : TensorType))) = true := by
  induction specs generalizing base with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨tv0, hEnv0, hSh0⟩ := hAt ⟨0, Nat.zero_lt_succ _⟩
    rw [Nat.add_zero] at hEnv0
    have hSh0' : tv0.shape = s.shape := hSh0
    simp only [List.zipIdx_cons, List.map_cons, Nat.add_zero]
    unfold inputShapesMatch
    rw [hEnv0]
    simp only [liftFp16Tensor, hSh0', beq_self_eq_true, Bool.true_and]
    rw [List.zipIdx_succ, List.map_map]
    have hMap : (rest.zipIdx.map ((fun p : OnnxInputSpec × Nat =>
        (base + p.2, p.1.name, ({ shape := p.1.shape.toArray, dtype := .fp16 } : TensorType))) ∘
        fun p => (p.1, p.2 + 1))) =
        rest.zipIdx.map (fun p =>
          ((base + 1) + p.2, p.1.name, ({ shape := p.1.shape.toArray, dtype := .fp16 } : TensorType))) := by
      apply List.map_congr_left; intro p _; simp only [Function.comp_apply]
      have : base + (p.2 + 1) = (base + 1) + p.2 := by omega
      rw [this]
    rw [hMap]
    exact ih (base + 1) fun i => by
      obtain ⟨tvk, hEk, hSk⟩ := hAt ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      refine ⟨tvk, ?_, hSk⟩
      have : (base + 1) + i.val = base + (i.val + 1) := by omega
      rw [this]; exact hEk

private theorem coreInputSurfacesLogicalList_eq
    (specs : List OnnxInputSpec) (surfs : List (Machine.Surface UInt16))
    (env : Env UInt16) (base : Nat)
    (hLen : surfs.length = specs.length)
    (hAt : ∀ (i : Fin specs.length),
      ∃ t : Tensor UInt16 (specs[i]'i.isLt).dims,
        surfs[i.val]'(hLen.symm ▸ i.isLt) = surfaceOf (specs[i]'i.isLt).dims t ∧
        env (base + i.val) = some (tensorToTensorValLogical (specs[i]'i.isLt).shape
          (specs[i]'i.isLt).dims (specs[i]'i.isLt).shapeValid t)) :
    coreInputSurfacesLogicalList
      (specs.zipIdx.map fun p => ({ id := base + p.2, dims := p.1.dims } : DagAneInput))
      (specs.map (·.shape))
      env = some surfs := by
  induction specs generalizing surfs base with
  | nil =>
    cases surfs with
    | cons _ _ => simp at hLen
    | nil => rfl
  | cons s rest ih =>
    cases surfs with
    | nil => simp at hLen
    | cons surf srest =>
      obtain ⟨t0, hSurf0, hEnv0⟩ := hAt ⟨0, Nat.zero_lt_succ _⟩
      dsimp only [List.getElem_cons_zero] at hSurf0 hEnv0
      rw [Nat.add_zero] at hEnv0
      simp only [List.zipIdx_cons, List.map_cons, Nat.add_zero]
      unfold coreInputSurfacesLogicalList
      have hHead : coreInputSurfaceLogical? { id := base, dims := s.dims } s.shape env = some surf := by
        unfold coreInputSurfaceLogical?
        have hEnv0' : env base = some (tensorToTensorValLogical s.shape s.dims s.shapeValid t0) := hEnv0
        rw [hEnv0']
        simp only [tensorToTensorValLogical, s.shapeValid, ↓reduceDIte]
        have hT0 : tensorValToTensorLogical s.dims
            (tensorToTensorValLogical s.shape s.dims s.shapeValid t0) s.shapeValid = t0 :=
          tensorValToTensorLogical_tensorToTensorValLogical s.shape s.dims s.shapeValid t0
        change some (surfaceOf s.dims
          (tensorValToTensorLogical s.dims (tensorToTensorValLogical s.shape s.dims s.shapeValid t0) s.shapeValid)) = some surf
        have hSurf0' : surf = surfaceOf s.dims t0 := hSurf0
        rw [hT0, hSurf0']
      rw [hHead]
      rw [List.zipIdx_succ, List.map_map]
      have hMapEq : (rest.zipIdx.map ((fun p : OnnxInputSpec × Nat => ({ id := base + p.2, dims := p.1.dims } : DagAneInput)) ∘
          fun p => (p.1, p.2 + 1))) =
          rest.zipIdx.map (fun p => ({ id := (base + 1) + p.2, dims := p.1.dims } : DagAneInput)) := by
        apply List.map_congr_left
        intro p _
        simp only [Function.comp_apply]
        have : base + (p.2 + 1) = (base + 1) + p.2 := by omega
        rw [this]
      rw [hMapEq]
      have hRest := ih srest (base + 1) (by simpa using hLen) (fun i => by
        obtain ⟨tk, hSk, hEk⟩ := hAt ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        refine ⟨tk, hSk, ?_⟩
        have : (base + 1) + i.val = base + (i.val + 1) := by omega
        rw [this]; exact hEk)
      rw [hRest]

private theorem extractDagInputsLogical_of_specs (specs : List OnnxInputSpec) (base : Nat) :
    extractDagInputsLogical (specs.zipIdx.map fun p =>
      (base + p.2, p.1.name, ({ shape := p.1.shape.toArray, dtype := .fp16 } : TensorType))) =
      some (specs.zipIdx.map fun p => ({ id := base + p.2, dims := p.1.dims } : DagAneInput),
        specs.map (·.shape)) := by
  induction specs generalizing base with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.zipIdx_cons, List.map_cons, Nat.add_zero]
    unfold extractDagInputsLogical
    simp only [s.shapeValid]
    rw [List.zipIdx_succ, List.map_map]
    have hMap1 : (rest.zipIdx.map ((fun p : OnnxInputSpec × Nat =>
        (base + p.2, p.1.name, ({ shape := p.1.shape.toArray, dtype := .fp16 } : TensorType))) ∘
        fun p => (p.1, p.2 + 1))) =
        rest.zipIdx.map (fun p =>
          ((base + 1) + p.2, p.1.name, ({ shape := p.1.shape.toArray, dtype := .fp16 } : TensorType))) := by
      apply List.map_congr_left; intro p _; simp only [Function.comp_apply]
      have : base + (p.2 + 1) = (base + 1) + p.2 := by omega
      rw [this]
    rw [hMap1, ih (base + 1)]
    have hNotAny : ((rest.zipIdx.map fun p => ({ id := base + 1 + p.2, dims := p.1.dims } : DagAneInput)).any
        fun inp => inp.id == base) = false := by
      rw [List.any_eq_false]
      intro inp hMem
      rw [List.mem_map] at hMem
      rcases hMem with ⟨p, _, rfl⟩
      simp only [beq_iff_eq]
      exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self base) (Nat.le_add_right _ _))
    have hFp : (DType.fp16 != DType.fp16) = false := rfl
    rw [hFp]
    dsimp only
    rw [hNotAny]
    simp only [Bool.false_eq_true, ↓reduceIte, List.map_map]
    congr 1; congr 1; congr 1
    apply List.map_congr_left; intro p _; simp only [Function.comp_apply]
    have : (base + 1) + p.2 = base + (p.2 + 1) := by omega
    rw [this]

-- ============================================================================
-- 5. Unbroken End-to-End Theorem (`compileOnnxBytes_e2e_sound`)
-- ============================================================================

private theorem safeUnifiedChain_of_multiDag
    (uc : VerifiedUnifiedChain) (hProg : MultiDagAneProgram (unifiedChainProg uc)) :
    SafeUnifiedChain uc := by
  obtain ⟨stepFps, hSteps, _⟩ := unifiedChain_e2e_concurrent_sound uc hProg
  refine ⟨fun i hi => ?_, fun s => ?_⟩
  · have hTgt : uc.kind.target = (unifiedChainProg uc).graph.target := by
      cases hK : uc.kind <;> simp [UnifiedChainKind.target, unifiedChainProg, hK]
    exact ⟨uc.stageHwxEq i hi, hTgt ▸ uc.stageHwxSealed i hi⟩
  · obtain ⟨hwx, info, summary, hStepHwx, hVal, hVer⟩ := hSteps s
    refine ⟨hwx, info, summary, stepFps s, hStepHwx, ?_, hVal, hVer⟩
    cases hK : uc.kind with
    | dag vc =>
      have hs : s.val < vc.part.stages.size := by simpa [unifiedChainStepCount, hK] using s.isLt
      have hi : s.val < uc.stageHwx.size := by
        have hSz := uc.hwxSizeEq; simp only [hK] at hSz; omega
      have hEqSlot := uc.stageHwxEq s.val hi
      simp only [hK, unifiedChainKindSlotHwx?, Array.getElem?_eq_getElem hs, Option.map_some,
        Option.some.injEq] at hEqSlot
      simp only [unifiedChainStepHwx?, hK, Array.getElem?_eq_getElem hs, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hStepHwx
      exact ⟨s.val, hi, hEqSlot.symm.trans hStepHwx.1⟩
    | spatialTile vt =>
      have hs : s.val < vt.tiled.tiles.size := by simpa [unifiedChainStepCount, hK] using s.isLt
      simp only [unifiedChainStepHwx?, hK, Array.getElem?_eq_getElem hs, Option.bind_some] at hStepHwx
      cases hP : vt.tiled.programs[(vt.tiled.tiles[s.val]'hs).programIdx]? with
      | none => simp [hP] at hStepHwx
      | some p =>
        obtain ⟨hpLt, hpEq⟩ := Array.getElem?_eq_some_iff.mp hP
        simp only [hP, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hStepHwx
        have hi : (vt.tiled.tiles[s.val]'hs).programIdx < uc.stageHwx.size := by
          have hSz := uc.hwxSizeEq; simp only [hK] at hSz; omega
        have hEqSlot := uc.stageHwxEq _ hi
        simp only [hK, unifiedChainKindSlotHwx?, Array.getElem?_eq_getElem hpLt, Option.map_some,
          Option.some.injEq] at hEqSlot
        exact ⟨_, hi, hEqSlot.symm.trans (by rw [hpEq]; exact hStepHwx.1)⟩

private theorem sealUnifiedPartitioned_kind
    {prog : AneProgram} {part : PartitionedProgram} {chain : VerifiedUnifiedChain}
    (h : sealUnifiedPartitioned prog part = .ok chain) :
    ∃ vc : VerifiedChain, chain.kind = .dag vc ∧ vc.prog = prog ∧ vc.part = part := by
  unfold sealUnifiedPartitioned at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i vc hVc
      split at h
      · cases h
      · cases h
        unfold verifyAndSealChain at hVc
        split at hVc
        · cases hVc; exact ⟨_, rfl, rfl, rfl⟩
        · cases hVc

private theorem sealUnifiedSingle_kind
    {prog finalAne : AneProgram} {cm : CompiledMachineProgram} {chain : VerifiedUnifiedChain}
    (h : sealUnifiedSingle prog cm finalAne = .ok chain) :
    ∃ (part : PartitionedProgram) (vc : VerifiedChain),
      chain.kind = .dag vc ∧ vc.prog = prog ∧ vc.part = part := by
  unfold sealUnifiedSingle at h
  obtain ⟨part, _, hSeal⟩ := except_bind_ok h
  obtain ⟨vc, hK, hP, hPt⟩ := sealUnifiedPartitioned_kind hSeal
  exact ⟨part, vc, hK, hP, hPt⟩

private theorem sealUnifiedSpatialTiled_kind
    {prog : AneProgram} {tiled : SpatialTiledProgram} {chain : VerifiedUnifiedChain}
    (h : sealUnifiedSpatialTiled prog tiled = .ok chain) :
    ∃ vt : VerifiedTiledWithViews,
      chain.kind = .spatialTile vt ∧ verifyAndSealTiledWithViews prog tiled = .ok vt ∧
      vt.prog = prog ∧ vt.tiled = tiled := by
  unfold sealUnifiedSpatialTiled at h
  split at h
  · cases h
  · rename_i vt hVt
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
        have hOk := verifyAndSealTiledWithViews_ok hVt
        exact ⟨vt, rfl, hVt, hOk.1, hOk.2⟩

private theorem runTiledConcurrent_cast
    (fullInD : TensorDims) (outSpecs : Array DagAneOutput)
    {td1 td2 : SpatialTiledProgram} (heq : td1 = td2)
    (fullInSurf : Machine.Surface UInt16)
    (stepTraces : Array (List MicroOp))
    (hTr1 : stepTraces.size = td1.tiles.size)
    (hTr2 : stepTraces.size = td2.tiles.size)
    (outSurfs : Array (Machine.Surface UInt16))
    (hRun : runTiledConcurrent fullInD outSpecs td2 fullInSurf
      (fun ti => stepTraces[ti.val]'(hTr2.symm ▸ ti.isLt)) = .ok outSurfs) :
    runTiledConcurrent fullInD outSpecs td1 fullInSurf
      (fun ti => stepTraces[ti.val]'(hTr1.symm ▸ ti.isLt)) = .ok outSurfs := by
  subst heq; exact hRun

private theorem registerOnnxInitializers_supported
    (inits : List OnnxInitSpec) (nextVid : Nat) (mp : OnnxLowerMap)
    (acc : List (IRNode CoreOp)) (isConstVid : ValueId → Prop)
    (hAccSup : SupportedCoreNodes isConstVid acc)
    (hMapPrev : MapConstInv isConstVid mp)
    (hInC : ∀ v, nextVid ≤ v → v < nextVid + inits.length → isConstVid v) :
    let res := registerOnnxInitializers inits nextVid mp acc
    res.1 = nextVid + inits.length ∧
    SupportedCoreNodes isConstVid res.2.2 ∧
    MapConstInv isConstVid res.2.1 := by
  induction inits generalizing nextVid mp acc with
  | nil =>
    exact ⟨by simp [registerOnnxInitializers], hAccSup, hMapPrev⟩
  | cons spec rest ih =>
    let coreNd : IRNode CoreOp := {
      name := spec.name
      op := .const (.fp16 spec.fp16Bytes)
      inputs := #[]
      outputs := #[(nextVid, { shape := spec.shape.toArray, dtype := .fp16 })]
    }
    have hNdSup : SupportedCoreNode isConstVid coreNd := by
      refine Or.inr (Or.inr (Or.inl ⟨spec.fp16Bytes, rfl, fun outId outTy hO => ?_⟩))
      have hOL := congrArg Array.toList hO
      simp only [coreNd, List.cons.injEq, Prod.mk.injEq, and_true] at hOL
      rcases hOL with ⟨rfl, _⟩
      exact hInC nextVid (Nat.le_refl _) (by simp)
    have hAcc1 : SupportedCoreNodes isConstVid (coreNd :: acc) := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hM
      · exact hNdSup
      · exact hAccSup x hM
    have hMap1 : MapConstInv isConstVid ((spec.name, nextVid, spec.shape, true) :: mp) := by
      intro nm vid sh isC hLu
      unfold lookupLowerMap at hLu
      by_cases hEq : (spec.name == nm) = true
      · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
        rcases hLu with ⟨rfl, rfl, rfl⟩
        exact ⟨fun _ => hInC nextVid (Nat.le_refl _) (by simp), fun _ => rfl⟩
      · have hF : (spec.name == nm) = false := Bool.eq_false_iff.mpr hEq
        rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
        exact hMapPrev nm vid sh isC hLu
    obtain ⟨hNxtRest, hSupRest, hMapRest⟩ :=
      ih (nextVid + 1) ((spec.name, nextVid, spec.shape, true) :: mp) (coreNd :: acc)
        hAcc1 hMap1 (fun v hLo hHi => hInC v (Nat.le_of_succ_le hLo) (by simp; omega))
    exact ⟨by unfold registerOnnxInitializers; rw [hNxtRest]; simp; omega, hSupRest, hMapRest⟩

private theorem registerOnnxInputs_lowerSupInv
    (specs : List OnnxInputSpec) (nextVid : Nat) (mp : OnnxLowerMap)
    (accIn : List (ValueId × String × TensorType))
    (hPrev : LowerSupInv [] nextVid mp) :
    let res := registerOnnxInputs specs nextVid mp accIn
    LowerSupInv [] res.1 res.2.1 := by
  induction specs generalizing nextVid mp accIn with
  | nil => exact hPrev
  | cons spec rest ih =>
    unfold registerOnnxInputs
    apply ih (nextVid + 1) ((spec.name, nextVid, spec.shape, false) :: mp) _
    refine ⟨(fun _ hm => by cases hm), fun nm vid sh isC hLu => ?_,
      (fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩
    unfold lookupLowerMap at hLu
    by_cases hEq : (spec.name == nm) = true
    · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
      rcases hLu with ⟨rfl, rfl, rfl⟩
      exact ⟨Nat.lt_succ_self _, fun _ ⟨_, hm, _⟩ => by cases hm⟩
    · have hF : (spec.name == nm) = false := Bool.eq_false_iff.mpr hEq
      rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
      obtain ⟨hLt, hNC⟩ := hPrev.2.1 nm vid sh isC hLu
      exact ⟨Nat.lt_succ_of_lt hLt, hNC⟩

private theorem registerOnnxInitializers_lowerSupInv
    (inits : List OnnxInitSpec) (nextVid : Nat) (mp : OnnxLowerMap)
    (acc : List (IRNode CoreOp))
    (hInv : LowerSupInv acc nextVid mp) :
    let res := registerOnnxInitializers inits nextVid mp acc
    LowerSupInv res.2.2 res.1 res.2.1 := by
  induction inits generalizing nextVid mp acc with
  | nil => exact hInv
  | cons spec rest ih =>
    unfold registerOnnxInitializers
    let coreNd : IRNode CoreOp := {
      name := spec.name
      op := .const (.fp16 spec.fp16Bytes)
      inputs := #[]
      outputs := #[(nextVid, { shape := spec.shape.toArray, dtype := .fp16 })]
    }
    have hConstMem : ∀ v, v < nextVid → isConstVidOfNodes (coreNd :: acc) v → isConstVidOfNodes acc v := by
      intro v hv ⟨cnd, hMem, hOp, oTy, hO⟩
      rcases List.mem_cons.mp hMem with rfl | hOld
      · have hVid : nextVid = v := (Prod.mk.inj (List.cons.inj (congrArg Array.toList hO)).1).1
        omega
      · exact ⟨cnd, hOld, hOp, oTy, hO⟩
    apply ih (nextVid + 1) ((spec.name, nextVid, spec.shape, true) :: mp) (coreNd :: acc)
    refine ⟨fun n hn => ?_, fun nm vid sh isC hLu => ?_,
      fun n hn bop x z hOpB hIns => ?_, fun n hn v oTy hO => ?_⟩
    · rcases List.mem_cons.mp hn with rfl | hOld
      · refine Or.inr (Or.inr (Or.inl ⟨spec.fp16Bytes, rfl, fun oId oTy hO => ?_⟩))
        exact ⟨coreNd, List.mem_cons_self, ⟨spec.fp16Bytes, rfl⟩, oTy, hO⟩
      · rcases hInv.1 n hOld with hLut | ⟨bop, hBop, hOpB, hIns⟩ | ⟨b, hOpC, hOutC⟩ | hConv | hRed | hResh | hSl | hCc
        · exact Or.inl hLut
        · refine Or.inr (Or.inl ⟨bop, hBop, hOpB, fun x z hI => ?_⟩)
          obtain ⟨hxLt, hzLt⟩ := hInv.2.2.1 n hOld bop x z hOpB hI
          exact ⟨fun hC => (hIns x z hI).1 (hConstMem x hxLt hC),
                 fun hC => (hIns x z hI).2 (hConstMem z hzLt hC)⟩
        · refine Or.inr (Or.inr (Or.inl ⟨b, hOpC, fun oId oTy hO => ?_⟩))
          obtain ⟨cnd, hM, hOp', hO'⟩ := hOutC oId oTy hO
          exact ⟨cnd, List.mem_cons_of_mem _ hM, hOp', hO'⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl hConv)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hRed))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hResh)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hSl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hCc))))))
    · unfold lookupLowerMap at hLu
      by_cases hEq : (spec.name == nm) = true
      · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
        rcases hLu with ⟨rfl, rfl, rfl⟩
        exact ⟨Nat.lt_succ_self _, fun hF => by cases hF⟩
      · have hF : (spec.name == nm) = false := Bool.eq_false_iff.mpr hEq
        rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
        obtain ⟨hLt, hNC⟩ := hInv.2.1 nm vid sh isC hLu
        exact ⟨Nat.lt_succ_of_lt hLt, fun hFalse hC => hNC hFalse (hConstMem vid hLt hC)⟩
    · rcases List.mem_cons.mp hn with rfl | hOld
      · cases hOpB
      · obtain ⟨hx, hz⟩ := hInv.2.2.1 n hOld bop x z hOpB hIns
        exact ⟨Nat.lt_succ_of_lt hx, Nat.lt_succ_of_lt hz⟩
    · rcases List.mem_cons.mp hn with rfl | hOld
      · have hVid : nextVid = v := (Prod.mk.inj (List.cons.inj (congrArg Array.toList hO)).1).1
        rw [← hVid]; exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hInv.2.2.2 n hOld v oTy hO)

/-- Single unbroken top-level End-to-End ONNX → HWX Soundness Theorem
    (proving `Vane.Spec.S_compileOnnxBytes_e2e_sound`). -/
theorem compileOnnxBytes_e2e_sound : Vane.Spec.S_compileOnnxBytes_e2e_sound := by
  intro rawOnnx opts chain hComp
  unfold compileOnnxBytes at hComp
  obtain ⟨⟨⟩, _, h1⟩ := except_bind_ok hComp
  obtain ⟨model, hParse, h2⟩ := except_bind_ok h1
  obtain ⟨g0, hLowerOnnx, h3⟩ := except_bind_ok h2
  obtain ⟨aneProg, hLowerAne, h4⟩ := except_bind_ok h3
  have hLowerUnf := hLowerOnnx
  unfold lowerOnnxToCore at hLowerUnf
  obtain ⟨⟨⟩, hOpsetOk, hL00⟩ := except_bind_ok hLowerUnf
  obtain ⟨initSpecs, hInitSpecs, hL0⟩ := except_bind_ok hL00
  obtain ⟨inSpecs, hInSpecs, hL1⟩ := except_bind_ok hL0
  obtain ⟨hOutsNonEmpty, hL2⟩ := except_ite_throw_ok hL1
  obtain ⟨⟨nvF, mpF, coreNodes⟩, hNodesLower, hL3⟩ := except_bind_ok hL2
  obtain ⟨coreOutputs, hOutsResolve, hL4⟩ := except_bind_ok hL3
  obtain ⟨⟨⟩, hValG0, hPureG0⟩ := except_bind_ok hL4
  cases hPureG0
  have hRegNext : ∀ (ls : List OnnxInputSpec) (n : Nat) (m : OnnxLowerMap) (a : List (ValueId × String × TensorType)),
      (registerOnnxInputs ls n m a).1 = n + ls.length := by
    intro ls; induction ls with
    | nil => intro n m a; simp [registerOnnxInputs]
    | cons _ rs ih => intro n m a; simp [registerOnnxInputs, ih]; omega
  let resIn := registerOnnxInputs inSpecs.toList 0 [] []
  let resInit := registerOnnxInitializers initSpecs.toList resIn.1 resIn.2.1 []
  let isConstVid : ValueId → Prop := fun v => resIn.1 ≤ v ∧ v < resIn.1 + initSpecs.toList.length
  have hResInNext : resIn.1 = inSpecs.toList.length := by
    simpa [resIn] using hRegNext inSpecs.toList 0 [] []
  have hMapIn : MapConstInv isConstVid resIn.2.1 :=
    registerOnnxInputs_mapConstInv inSpecs.toList 0 [] [] isConstVid
      (fun _ _ _ _ h => by cases h)
      (fun v _ hHi hC => by
        have hLo : inSpecs.toList.length ≤ v := hResInNext ▸ hC.1
        omega)
  obtain ⟨hResInitNext, hInitAccSup, hMapInit⟩ :=
    registerOnnxInitializers_supported initSpecs.toList resIn.1 resIn.2.1 [] isConstVid
      (fun _ h => by cases h) hMapIn (fun _ hLo hHi => ⟨hLo, hHi⟩)
  let g0Def : SSAGraph CoreOp := {
    target := opts.target
    inputs := resIn.2.2.toArray
    nodes := coreNodes.toArray
    outputs := coreOutputs.toArray
  }
  have hwf0 : WellFormed g0Def := validateGraph_ok_implies_wellFormed g0Def hValG0
  let isConstVidG0 : ValueId → Prop := isConstVidOfNodes g0Def.nodes.toList
  have hG0Sup : SupportedCoreNodes isConstVidG0 g0Def.nodes.toList := by
    have hInSupInv : LowerSupInv [] resIn.1 resIn.2.1 :=
      registerOnnxInputs_lowerSupInv inSpecs.toList 0 [] []
        ⟨(fun _ hm => by cases hm), (fun _ _ _ _ h => by cases h),
         (fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩
    have hInitSupInv : LowerSupInv resInit.2.2 resInit.1 resInit.2.1 :=
      registerOnnxInitializers_lowerSupInv initSpecs.toList resIn.1 resIn.2.1 [] hInSupInv
    simpa [g0Def, isConstVidG0] using lowerOnnxNodes_supported hInitSupInv hNodesLower
  have hG0Reshape4D : ReshapeInputsExact4D g0Def := by
    have hInShape : MapShapeMatchesGraph resIn.2.2 [] resIn.1 resIn.2.1 :=
      registerOnnxInputs_shapeMatches inSpecs.toList 0 [] []
        ⟨(fun _ _ _ _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
    obtain ⟨hInitShape, hInitNoResh⟩ :=
      registerOnnxInitializers_shapeMatches initSpecs.toList resIn.2.2 resIn.1 resIn.2.1 []
        hInShape (fun _ h => by cases h)
    have hReshNodes :=
      lowerOnnxNodes_shapeMatches hInitShape
        ⟨fun nd hMem c hOp => absurd hOp ((hInitNoResh nd hMem).1 c),
         fun nd hMem c0 c1 h w hOp => absurd hOp ((hInitNoResh nd hMem).2 c0 c1 h w)⟩
        hNodesLower
    refine ⟨fun nd hMem c hOp => ?_, fun nd hMem c0 c1 h w hOp inId hIns => ?_⟩
    · obtain ⟨hO, hI⟩ := hReshNodes.1 nd (by simpa [g0Def] using hMem) c hOp
      refine ⟨hO, fun inId hIns => ?_⟩
      obtain ⟨_, hInInp, hInNd⟩ := hI inId hIns
      exact ⟨fun inp hM => hInInp inp (by simpa [g0Def] using hM),
        fun pnd hM => hInNd pnd (by simpa [g0Def] using hM)⟩
    · obtain ⟨_, hInInp, hInNd⟩ := hReshNodes.2 nd (by simpa [g0Def] using hMem) c0 c1 h w hOp inId hIns
      exact ⟨fun inp hM => hInInp inp (by simpa [g0Def] using hM),
        fun pnd hM => hInNd pnd (by simpa [g0Def] using hM)⟩
  have hBit0 : GraphBitExactConvActs g0Def := by
    intro idx hidx neAct _ _ _ _ _ _ _ _ _ hOp _ _ _ _
    have hMem : g0Def.nodes[idx] ∈ g0Def.nodes.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hidx)
    rcases hG0Sup _ hMem with ⟨neAct', hNeSup, hLut⟩ | ⟨_, _, hBin, _⟩ | ⟨_, hC, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hConv⟩ | hRed | ⟨_, hRs⟩ | ⟨_, _, _, _, _, hSl⟩ | hCc
    · rw [hLut] at hOp; cases hOp
      rcases hNeSup with rfl | ⟨lspec, desc, rfl, hEx, hDesc⟩
      · rfl
      · unfold isBitExactConvAct
        rw [hEx]
        rcases hDesc with rfl | ⟨lo, hi, rfl⟩ <;> rfl
    · rw [hBin] at hOp; cases hOp
    · rw [hC] at hOp; cases hOp
    · rw [hConv] at hOp; cases hOp
    · rw [hRed] at hOp; cases hOp
    · rw [hRs] at hOp; cases hOp
    · rw [hSl] at hOp; cases hOp
    · rw [hCc] at hOp; cases hOp
  let g1 : SSAGraph CoreOp := (fuseConvActCore g0Def).1
  have hwf1 : WellFormed g1 := wellFormed_fuseConvActCore g0Def hwf0
  obtain ⟨hG1Sup, hG1Sub, hG1Reshape4D, hG1In, hG1Out⟩ := fuseConvActCore_preserves_sup_sub g0Def hG0Sup hG0Reshape4D
  have hDceSublist : ∀ nd ∈ (dce g1).nodes.toList, nd ∈ g1.nodes.toList := fun nd hMem =>
    dceNodes_sublist g1.nodes.toList g1.outputs.toList nd (by simpa [dce] using hMem)
  have hDceSup : SupportedCoreNodes isConstVidG0 (dce g1).nodes.toList := fun nd hMem =>
    hG1Sup nd (hDceSublist nd hMem)
  have hDceReshape4D : ReshapeInputsExact4D (dce g1) := by
    refine ⟨fun nd hMem c hOp => ?_, fun nd hMem c0 c1 h w hOp inId hIns => ?_⟩
    · obtain ⟨hO, hI⟩ := hG1Reshape4D.1 nd (hDceSublist nd hMem) c hOp
      refine ⟨hO, fun inId hIns => ?_⟩
      obtain ⟨hInp, hNd⟩ := hI inId hIns
      exact ⟨hInp, fun pnd hPnd => hNd pnd (hDceSublist pnd hPnd)⟩
    · obtain ⟨hInp, hNd⟩ := hG1Reshape4D.2 nd (hDceSublist nd hMem) c0 c1 h w hOp inId hIns
      exact ⟨hInp, fun pnd hPnd => hNd pnd (hDceSublist pnd hPnd)⟩
  let g2 : SSAGraph CoreOp := viewSimplify (dce g1) compileOnnxViewFuel
  have hG2EqDce : g2 = dce (dce g1) := viewSimplify_eq_dce_of_supported (dce g1) compileOnnxViewFuel hDceSup hDceReshape4D
  have hG2Sublist1 : ∀ nd ∈ g2.nodes.toList, nd ∈ g1.nodes.toList := by
    rw [hG2EqDce]
    exact fun nd hMem => hDceSublist nd (dceNodes_sublist (dce g1).nodes.toList (dce g1).outputs.toList nd (by simpa [dce] using hMem))
  have hG2SubSublist : ∀ nd ∈ g2.nodes.toList, IsPurePeCoreOp nd.op → nd ∈ g0Def.nodes.toList :=
    fun nd hMem hPeOp => hG1Sub nd (hG2Sublist1 nd hMem) hPeOp
  have hG2Sup : SupportedCoreNodes isConstVidG0 g2.nodes.toList := fun nd hMem => hG1Sup nd (hG2Sublist1 nd hMem)
  have hG2In : g2.inputs = g0Def.inputs := by rw [hG2EqDce]; exact hG1In
  have hG2Out : g2.outputs = g0Def.outputs := by rw [hG2EqDce]; exact hG1Out
  have hG2Reshape4D : ReshapeInputsExact4D g2 := by
    refine ⟨fun nd hMem c hOp => ?_, fun nd hMem c0 c1 h w hOp inId hIns => ?_⟩
    · obtain ⟨hO, hI⟩ := hG1Reshape4D.1 nd (hG2Sublist1 nd hMem) c hOp
      refine ⟨hO, fun inId hIns => ?_⟩
      obtain ⟨hInp, hNd⟩ := hI inId hIns
      exact ⟨fun inp hM => hInp inp (by rw [hG1In, ← hG2In]; exact hM),
        fun pnd hPnd => hNd pnd (hG2Sublist1 pnd hPnd)⟩
    · obtain ⟨hInp, hNd⟩ := hG1Reshape4D.2 nd (hG2Sublist1 nd hMem) c0 c1 h w hOp inId hIns
      exact ⟨fun inp hM => hInp inp (by rw [hG1In, ← hG2In]; exact hM),
        fun pnd hPnd => hNd pnd (hG2Sublist1 pnd hPnd)⟩
  have hCore : MultiCoreDagGraph g2 := lowerCoreToAne_strict_multiCoreDag g2 _ aneProg hLowerAne
  obtain ⟨hDag, _, _, _, _⟩ := lowerCoreToAne_multi_sound g2 _ aneProg hCore hLowerAne
  have hCoreNeedsEq : (multiCoreDagDesc g2 hCore).needsInputNeNorm =
      (multiDagAneDesc aneProg hDag).needsInputNeNorm :=
    lowerCoreToAne_needsInputNeNorm_eq g2 _ aneProg hCore hDag hLowerAne

  have hChainProgAndBranch :
      unifiedChainProg chain = aneProg ∧
      (aneProgHasNeNormOp aneProg = true → unifiedChainRequiresNonNaNInputs chain = true) ∧
      ((∃ vc : VerifiedChain, chain.kind = .dag vc ∧ vc.prog = aneProg) ∨
       (∃ (tiled : SpatialTiledProgram) (vt : VerifiedTiledWithViews),
          chain.kind = .spatialTile vt ∧
          verifyAndSealTiledWithViews aneProg tiled = .ok vt ∧
          vt.prog = aneProg ∧ vt.tiled = tiled)) := by
    by_cases hSp : (opts.spatialTileMode != .off) = true
    · simp only [hSp, ↓reduceIte] at h4
      obtain ⟨tiled, _, hSealSp⟩ := except_bind_ok h4
      obtain ⟨vt, hK, hVt, hP, hT⟩ := sealUnifiedSpatialTiled_kind hSealSp
      refine ⟨by simp [unifiedChainProg, hK, hP], fun hNe => ?_, Or.inr ⟨tiled, vt, hK, hVt, hP, hT⟩⟩
      simp [unifiedChainRequiresNonNaNInputs, hK, hP, hNe]
    · have hSpF : (opts.spatialTileMode != .off) = false := Bool.eq_false_iff.mpr hSp
      simp only [hSpF, Bool.false_eq_true, ↓reduceIte] at h4
      by_cases hPt : (opts.partitionMode == .off) = true
      · simp only [hPt, ↓reduceIte] at h4
        obtain ⟨⟨finalAne, cm⟩, _, hSealS⟩ := except_bind_ok h4
        obtain ⟨_, vc, hK, hP, _⟩ := sealUnifiedSingle_kind hSealS
        refine ⟨by simp [unifiedChainProg, hK, hP], fun hNe => ?_, Or.inl ⟨vc, hK, hP⟩⟩
        simp [unifiedChainRequiresNonNaNInputs, hK, hP, hNe]
      · have hPtF : (opts.partitionMode == .off) = false := Bool.eq_false_iff.mpr hPt
        simp only [hPtF, Bool.false_eq_true, ↓reduceIte] at h4
        obtain ⟨part, _, hSealP⟩ := except_bind_ok h4
        obtain ⟨vc, hK, hP, _⟩ := sealUnifiedPartitioned_kind hSealP
        refine ⟨by simp [unifiedChainProg, hK, hP], fun hNe => ?_, Or.inl ⟨vc, hK, hP⟩⟩
        simp [unifiedChainRequiresNonNaNInputs, hK, hP, hNe]

  obtain ⟨hUcProg, hNeReqNonNaN, hBranch⟩ := hChainProgAndBranch
  have hUcDag : MultiDagAneProgram (unifiedChainProg chain) := hUcProg.symm ▸ hDag
  have hUcExt := extractMultiDagAne_eq_some_desc hUcDag

  refine ⟨safeUnifiedChain_of_multiDag chain hUcDag, ?_⟩

  intro inputs stepTraces hValid hNonNaN hNeNorm hSched
  rcases hValid with ⟨model', inSpecs', hParse', hInSpecs', hInSz, hSurfAt⟩
  rw [hParse] at hParse'; cases hParse'
  rw [hInSpecs] at hInSpecs'; cases hInSpecs'
  have hSurfsList : ∀ (i : Fin inSpecs.toList.length),
      ∃ t : Tensor UInt16 (inSpecs.toList[i]'i.isLt).dims,
        inputs.toList[i.val]'(by simp [hInSz]) = surfaceOf (inSpecs.toList[i]'i.isLt).dims t := by
    intro i
    have hiArr : i.val < inSpecs.size := by simp
    obtain ⟨t, ht⟩ := hSurfAt ⟨i.val, hiArr⟩
    exact ⟨t, by simpa using ht⟩
  have hRelInit : LowerEnvRel 0 [] [] (fun _ => none) := by
    refine ⟨fun _ => rfl, ?_, fun _ _ => rfl⟩
    intro _ _ _ _ h; cases h
  obtain ⟨envOnnx0, envCore0Q, hBuildEnv, hRel0, hEq0, hNN0, _, hCore0At⟩ :=
    registerOnnxInputs_rel inSpecs.toList inputs.toList 0 [] [] [] (fun _ => none)
      (by simpa using hInSz) hSurfsList hRelInit (fun _ hv => by cases hv)
  let env0 : Env UInt16 := fun v => (envCore0Q v).bind unliftFp16Tensor?
  have hEnv0Lift : liftFp16Env env0 = envCore0Q := by
    funext v
    by_cases hv : v < inSpecs.toList.length
    · obtain ⟨t, _, hCv⟩ := hCore0At ⟨v, hv⟩
      rw [Nat.zero_add] at hCv
      simp only [liftFp16Env, env0, hCv, Option.bind_some, unliftFp16Tensor_liftFp16Tensor, Option.map_some]
    · have hGe : resIn.1 ≤ v := by
        rw [hResInNext]; exact Nat.le_of_not_lt hv
      have hNone : envCore0Q v = none := hRel0.2.2 v hGe
      simp [liftFp16Env, env0, hNone]
  have hEnv0NonNaN : InputsNonNaN inputs → EnvNonNaN env0 := by
    intro hInNonNaN v tv hEv idx
    by_cases hv : v < inSpecs.toList.length
    · obtain ⟨t, hS, hCv⟩ := hCore0At ⟨v, hv⟩
      rw [Nat.zero_add] at hCv
      simp only [env0, hCv, Option.bind_some, unliftFp16Tensor_liftFp16Tensor, Option.some.injEq] at hEv
      subst hEv
      have hiArr : v < inSpecs.size := by simpa using hv
      have hInLt : v < inputs.size := hInSz.symm ▸ hiArr
      dsimp only [tensorToTensorValLogical]
      apply surfaceOf_getElem_some_isF16NaN _ t
      intro j u hju
      have hSArr : inputs[v]'hInLt = surfaceOf (inSpecs.toList[v]'hv).dims t := by simpa using hS
      have hJLt : j.val < (inputs[v]'hInLt).size := by rw [hSArr]; exact j.isLt
      have hAt := hInNonNaN ⟨v, hInLt⟩ ⟨j.val, hJLt⟩ u
      apply hAt
      simpa [hSArr] using hju
    · have hGe : resIn.1 ≤ v := by
        rw [hResInNext]; exact Nat.le_of_not_lt hv
      have hNone : envCore0Q v = none := hRel0.2.2 v hGe
      simp [env0, hNone] at hEv
  have hEnv0NeNorm : InputsNeNorm inputs → EnvNeNorm env0 := by
    intro hInNN v tv hEv idx
    by_cases hv : v < inSpecs.toList.length
    · obtain ⟨t, hS, hCv⟩ := hCore0At ⟨v, hv⟩
      rw [Nat.zero_add] at hCv
      simp only [env0, hCv, Option.bind_some, unliftFp16Tensor_liftFp16Tensor, Option.some.injEq] at hEv
      subst hEv
      have hiArr : v < inSpecs.size := by simpa using hv
      have hInLt : v < inputs.size := hInSz.symm ▸ hiArr
      dsimp only [tensorToTensorValLogical]
      apply surfaceOf_getElem_some_neNorm _ t
      intro j u hju
      have hSArr : inputs[v]'hInLt = surfaceOf (inSpecs.toList[v]'hv).dims t := by simpa using hS
      have hJLt : j.val < (inputs[v]'hInLt).size := by rw [hSArr]; exact j.isLt
      have hAt := hInNN ⟨v, hInLt⟩ ⟨j.val, hJLt⟩ u
      apply hAt
      simpa [hSArr] using hju
    · have hGe : resIn.1 ≤ v := by
        rw [hResInNext]; exact Nat.le_of_not_lt hv
      have hNone : envCore0Q v = none := hRel0.2.2 v hGe
      simp [env0, hNone] at hEv

  obtain ⟨_, _, _, initNodes, envCore1Q, hInitRev, hNoSubInit, hEvalInitNodes, hRel1, hEq1, hNNInit⟩ :=
    registerOnnxInitializers_sim initSpecs.toList resIn.1 resIn.2.1 [] envOnnx0 envCore0Q isConstVid
      hRel0 hEq0 (fun _ h => by cases h) hMapIn (fun _ hLo hHi => ⟨hLo, hHi⟩)
  simp only [List.reverse_nil, List.nil_append] at hInitRev

  have hInitNodup : (initSpecs.toList.map (·.name)).Nodup := by
    unfold extractOnnxInitSpecs at hInitSpecs
    obtain ⟨specsList, hAux, hPure⟩ := except_bind_ok hInitSpecs
    cases hPure
    simpa using extractOnnxInitSpecsAux_nodup hAux

  obtain ⟨envOnnxFinal, envCoreFinal, newNodes, hNodesEq, hEvalOnnxNodes, hEvalCoreNodes, hRelFinal,
    hNNNodes, _, _, hVidPres, hSubPres, hRedPres, hReshPres⟩ :=
    lowerOnnxNodes_sim initSpecs.toList model.graph.nodes.toList resInit.1 nvF resInit.2.1 mpF resInit.2.2 coreNodes
      (buildOnnxInitEnv initSpecs.toList envOnnx0) envCore1Q hNodesLower hRel1
      (buildOnnxInitEnv_initEnvMatch initSpecs.toList envOnnx0 hInitNodup)
  have hCoreNodesSplit : coreNodes = initNodes ++ newNodes := by
    rw [hNodesEq, hInitRev]

  have hG0InList : g0Def.inputs.toList =
      inSpecs.toList.zipIdx.map fun p =>
        (0 + p.2, p.1.name, ({ shape := p.1.shape.toArray, dtype := .fp16 } : TensorType)) := by
    simp only [g0Def, resIn]
    simpa using registerOnnxInputs_inputs_list inSpecs.toList 0 [] []

  have hOutsVidEq : ∀ v ∈ coreOutputs, OnnxCoreVidEq mpF envOnnxFinal envCoreFinal v := by
    by_cases hHasNe : aneProgHasNeNormOp aneProg = true
    · have hInNonNaN : InputsNonNaN inputs := hNonNaN (hNeReqNonNaN hHasNe)
      have hNNAll : AllNonNaNAndEq mpF envOnnxFinal envCoreFinal := by
        apply hNNNodes
        apply hNNInit
        apply hNN0
        refine ⟨(fun _ _ _ _ h => by cases h), fun i t hSt ch r col => ?_⟩
        apply surfaceOf_getElem_some_isF16NaN _ t
        intro j u hju
        have hiArr : i.val < inSpecs.size := by simp
        have hInLt : i.val < inputs.size := hInSz.symm ▸ hiArr
        have hSArr : inputs[i.val]'hInLt = surfaceOf (inSpecs.toList[i]'i.isLt).dims t := by
          simpa [Array.getElem_toList] using hSt
        have hJLt : j.val < (inputs[i.val]'hInLt).size := by rw [hSArr]; exact j.isLt
        have hAt := hInNonNaN ⟨i.val, hInLt⟩ ⟨j.val, hJLt⟩ u
        apply hAt
        simpa [hSArr] using hju
      intro v _ nm sh isC hLu
      obtain ⟨tv, hO, hC, _⟩ := hNNAll nm v sh isC hLu
      exact ⟨tv, hO, hC⟩
    · have hNoNe : aneProgHasNeNormOp aneProg = false := Bool.eq_false_iff.mpr hHasNe
      have hOutP := validateCoreToAne_noNeNorm_outputs
        (P := OnnxCoreVidEq mpF envOnnxFinal envCoreFinal)
        hG2Sup hG2Reshape4D hG2SubSublist hLowerAne hNoNe
        (fun inp hInp => by
          rw [hG2In, hG0InList, List.mem_map] at hInp
          rcases hInp with ⟨p, hpMem, rfl⟩
          have hpLt : p.2 < inSpecs.toList.length := by
            have := List.mem_zipIdx hpMem
            omega
          have hLtInit : 0 + p.2 < resInit.1 := by
            rw [hResInitNext, hResInNext]; omega
          exact hVidPres (0 + p.2) hLtInit (hEq1 (0 + p.2) hLtInit))
        (fun nd hNdMem bop hBop hOpBin x z out outTy hInEq hOutEq hX hZ => by
          have hMemSplit : nd ∈ initNodes ++ newNodes := by
            simpa [g0Def, hCoreNodesSplit] using hNdMem
          rcases List.mem_append.mp hMemSplit with hInInit | hInNew
          · exact absurd (Or.inl ⟨bop, hBop, hOpBin⟩) (hNoSubInit nd hInInit)
          · exact hSubPres nd hInNew bop hBop hOpBin x z out outTy hInEq hOutEq hX hZ)
        (fun nd hNdMem hOpRed x out outTy hInEq hOutEq hX => by
          have hMemSplit : nd ∈ initNodes ++ newNodes := by
            simpa [g0Def, hCoreNodesSplit] using hNdMem
          rcases List.mem_append.mp hMemSplit with hInInit | hInNew
          · exact absurd (Or.inr (Or.inl hOpRed)) (hNoSubInit nd hInInit)
          · exact hRedPres nd hInNew hOpRed x out outTy hInEq hOutEq hX)
        (fun nd hNdMem c hOpR x out outTy hInEq hOutEq hX => by
          have hMemSplit : nd ∈ initNodes ++ newNodes := by
            simpa [g0Def, hCoreNodesSplit] using hNdMem
          rcases List.mem_append.mp hMemSplit with hInInit | hInNew
          · exact absurd (Or.inr (Or.inr ⟨c, hOpR⟩)) (hNoSubInit nd hInInit)
          · exact hReshPres nd hInNew c hOpR x out outTy hInEq hOutEq hX)
      intro v hv
      exact hOutP v (by rw [hG2Out]; simpa [g0Def] using hv)

  obtain ⟨ysCore, onnxOutSurfsList, hEvalCoreVals, hCollectOnnxOuts, hOutSurfsLen, hOutSurfsAt⟩ :=
    resolveOnnxOutputs_sim model.graph.outputs.toList coreOutputs nvF mpF envOnnxFinal envCoreFinal
      hOutsResolve hRelFinal hOutsVidEq

  have hEvalCoreG0 : evalCoreFp16Outputs g0Def env0 = some ysCore := by
    unfold evalCoreFp16Outputs evalGraphOutputs evalGraph
    rw [hEnv0Lift]
    have hInMatch : inputShapesMatch envCore0Q g0Def.inputs.toList = true := by
      rw [hG0InList]
      exact inputShapesMatch_of_specs inSpecs.toList envCore0Q 0 fun i => by
        obtain ⟨t, _, hCv⟩ := hCore0At i
        exact ⟨tensorToTensorValLogical (inSpecs.toList[i]'i.isLt).shape
          (inSpecs.toList[i]'i.isLt).dims (inSpecs.toList[i]'i.isLt).shapeValid t, hCv, rfl⟩
    simp only [hInMatch, ↓reduceIte]
    have hEvalAll : evalNodes coreFp16QuantSem envCore0Q g0Def.nodes.toList = some envCoreFinal := by
      simp only [g0Def, hCoreNodesSplit, evalNodes_append, hEvalInitNodes, Option.bind_some, hEvalCoreNodes]
    simp only [g0Def, hEvalAll, hEvalCoreVals]
    exact unliftFp16Tensors_map_liftFp16Tensor ysCore

  have hEvalCoreG1 : evalCoreFp16Outputs g1 env0 = some ysCore := by
    unfold evalCoreFp16Outputs at hEvalCoreG0 ⊢
    cases hev0 : evalGraphOutputs coreFp16QuantSem g0Def (liftFp16Env env0) with
    | none => rw [hev0] at hEvalCoreG0; cases hEvalCoreG0
    | some qOuts =>
      simp only [hev0, Option.bind_some] at hEvalCoreG0
      rw [fuseConvActCore_bitExact_coreFp16QuantSem g0Def hwf0 hBit0 env0 qOuts hev0]
      exact hEvalCoreG0

  have hEvalOnnxBytesOk : evalOnnxBytes rawOnnx opts inputs = .ok onnxOutSurfsList.toArray := by
    unfold evalOnnxBytes evalOnnxGraph
    simp only [bind, Except.bind, hParse, hOpsetOk, hInitSpecs, hInSpecs, hOutsNonEmpty, Bool.false_eq_true, ↓reduceIte,
      hBuildEnv, hEvalOnnxNodes, hCollectOnnxOuts, pure, Except.pure]

  have hCoreInSurfs : multiCoreInputSurfaces g2 hCore env0 = some inputs := by
    have hCoreExt := extractMultiCoreDag_eq_some_desc hCore
    have hDescIn : (multiCoreDagDesc g2 hCore).inputs.toList =
        inSpecs.toList.zipIdx.map (fun p => ({ id := 0 + p.2, dims := p.1.dims } : DagAneInput)) ∧
        (multiCoreDagDesc g2 hCore).inputShapes.toList = inSpecs.toList.map (·.shape) := by
      unfold extractMultiCoreDag? at hCoreExt
      split at hCoreExt
      · cases hCoreExt
      · rw [hG2In, hG0InList, extractDagInputsLogical_of_specs inSpecs.toList 0] at hCoreExt
        cases hSpecsList : inSpecs.toList with
        | nil => simp [hSpecsList] at hCoreExt
        | cons sp0 spRest =>
          simp only [hSpecsList, List.zipIdx_cons, List.map_cons] at hCoreExt
          cases hNds : extractCoreDagNodes true _ [] [] _ _ g2.nodes.toList with
          | none => rw [hNds] at hCoreExt; cases hCoreExt
          | some rNds =>
            rw [hNds] at hCoreExt; dsimp only at hCoreExt
            split at hCoreExt
            · cases hCoreExt
            · cases hOuts : resolveCoreOutputs _ _ _ _ _ g2.outputs.toList with
              | none => rw [hOuts] at hCoreExt; cases hCoreExt
              | some rOuts =>
                rw [hOuts] at hCoreExt
                have hDescEq := Option.some.inj hCoreExt
                rw [← hDescEq]
                simp
    unfold multiCoreInputSurfaces
    dsimp only
    rw [hDescIn.1, hDescIn.2]
    have hListEq := coreInputSurfacesLogicalList_eq inSpecs.toList inputs.toList env0 0
      (by simpa using hInSz) (fun i => by
        obtain ⟨t, hS, hCv⟩ := hCore0At i
        refine ⟨t, hS, ?_⟩
        simp only [env0, hCv, Option.bind_some, unliftFp16Tensor_liftFp16Tensor])
    rw [hListEq]
    simp

  rcases hSched with ⟨hTrSz, hStepTraces⟩
  rcases hBranch with ⟨vc, hKind, hVcProg⟩ | ⟨tiled, vt, hKind, hSealVt, hVtProg, hVtTiled⟩
  · -- Branch 1: `.dag vc`
    obtain ⟨hCore', stageSummaries, stageFps, hStageVer, hCoreChainRun⟩ :=
      e2e_core_to_chain_concurrent_sound g1 compileOnnxViewFuel _ aneProg vc hwf1 hLowerAne hVcProg
    have hCoreEq : hCore' = hCore := Subsingleton.elim _ _
    rw [hCoreEq] at hCoreChainRun
    have hEnvNonNaNCond : chainHasWStrip vc.part = true → EnvNonNaN env0 := fun hW =>
      hEnv0NonNaN (hNonNaN (by simp [unifiedChainRequiresNonNaNInputs, hKind, hW]))
    have hDagVc : MultiDagAneProgram vc.prog := hVcProg.symm ▸ hDag
    have hEnvNeNormCond :
        (((multiCoreDagDesc g2 hCore).needsInputNeNorm || chainNeedsInputNeNorm vc.part) = true →
          EnvNeNorm env0) := by
      intro hFlag
      have hChainNeed : chainNeedsInputNeNorm vc.part = true := by
        rcases Bool.or_eq_true _ _ |>.mp hFlag with hC | hCh
        · have hAneNeed : (multiDagAneDesc aneProg hDag).needsInputNeNorm = true := hCoreNeedsEq ▸ hC
          have hVcNeed : (multiDagAneDesc vc.prog hDagVc).needsInputNeNorm = true := by
            have hEq : ∀ (p1 p2 : AneProgram) (hp : p1 = p2) (h1 : MultiDagAneProgram p1) (h2 : MultiDagAneProgram p2),
                (multiDagAneDesc p1 h1).needsInputNeNorm = (multiDagAneDesc p2 h2).needsInputNeNorm := by
              rintro _ _ rfl h1 h2; rw [Subsingleton.elim h1 h2]
            rw [hEq vc.prog aneProg hVcProg hDagVc hDag]; exact hAneNeed
          exact verifiedChain_needsInputNeNorm_implies_chainNeedsInputNeNorm vc hDagVc hVcNeed
        · exact hCh
      exact hEnv0NeNorm (hNeNorm (by simpa [unifiedChainRequiresNeNormInputs, hKind] using hChainNeed))
    obtain ⟨inSurfs, outSurfs, hInSurfsEq, hRunAll, hLenYs, hOutSz, hElems⟩ :=
      hCoreChainRun env0 ysCore hEnvNonNaNCond hEnvNeNormCond hEvalCoreG1
    rw [hCoreInSurfs, Option.some.injEq] at hInSurfsEq
    subst hInSurfsEq
    have hStepEq : unifiedChainStepCount chain = vc.part.stages.size := by
      simp [unifiedChainStepCount, hKind]
    have hTrSz' : stepTraces.size = vc.part.stages.size := hTrSz.trans hStepEq
    have hRunChain : runChainConcurrent vc.part inputs stepTraces = .ok outSurfs := by
      apply hRunAll stepTraces hTrSz'
      intro i
      let s : Fin (unifiedChainStepCount chain) := ⟨i.val, hStepEq.symm ▸ i.isLt⟩
      obtain ⟨hwx, info, summary, fps, stEnd, hStepHwx, hVal, hVer, hCT, hDone⟩ := hStepTraces s
      have hStepEq' : unifiedChainStepHwx? chain i.val =
          some ((vc.part.stages[i.val]'i.isLt).compiled.hwx, (vc.part.stages[i.val]'i.isLt).compiled.info) := by
        simp [unifiedChainStepHwx?, hKind]
      have hPair : (hwx, info) = ((vc.part.stages[i.val]'i.isLt).compiled.hwx, (vc.part.stages[i.val]'i.isLt).compiled.info) :=
        Option.some.inj (hStepHwx.symm.trans hStepEq')
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
      obtain ⟨hValI, hVerI, _⟩ := hStageVer i
      have hVerPair : (summary, fps) = (stageSummaries i, stageFps i) :=
        Except.ok.inj (hVer.symm.trans hVerI)
      obtain ⟨_, rfl⟩ := Prod.mk.inj hVerPair
      exact ⟨stEnd, hCT, hDone⟩
    obtain ⟨hPadSz, hPadAt⟩ :=
      runChainConcurrent_canonicalPadding_verified vc hDagVc inputs stepTraces outSurfs hRunChain
    obtain ⟨hDag2, hOutSzA, hDimsA, _, _⟩ := lowerCoreToAne_multi_sound g2 _ vc.prog hCore (hVcProg.symm ▸ hLowerAne)
    have hDagEq : hDag2 = hDagVc := Subsingleton.elim _ _
    rw [hDagEq] at hOutSzA hDimsA
    have hOutSurfsEq : outSurfs = onnxOutSurfsList.toArray := by
      apply Array.ext
      · simp [hOutSz, hOutSurfsLen, hLenYs]
      · intro oi hOi1 hOi2
        have hOiCore : oi < (multiCoreDagOuts g2 hCore).size := hOutSz ▸ hOi1
        have hOiYs : oi < ysCore.length := hLenYs.symm ▸ hOiCore
        obtain ⟨hShCore, hElemCore⟩ := hElems ⟨oi, hOiCore⟩
        obtain ⟨dOnnx, hShOnnx, hSurfOnnx⟩ := hOutSurfsAt oi hOiYs
        have hDimEq : dOnnx = ((multiCoreDagOuts g2 hCore)[oi]'hOiCore).dims :=
          Option.some.inj (hShOnnx.symm.trans hShCore)
        subst hDimEq
        have hDimAne : ((multiDagAneOuts vc.prog hDagVc)[oi]'(hOutSzA.symm ▸ hOiCore)).dims =
            ((multiCoreDagOuts g2 hCore)[oi]'hOiCore).dims := hDimsA ⟨oi, hOiCore⟩
        have hPadOi : SurfaceHasCanonicalPadding ((multiCoreDagOuts g2 hCore)[oi]'hOiCore).dims
            (outSurfs[oi]'hOi1) := by
          have hp := hPadAt ⟨oi, hOutSzA.symm ▸ hOiCore⟩
          rw [← hDimAne]
          exact hp
        have hGetOnnx : onnxOutSurfsList.toArray[oi]'hOi2 =
            surfaceOf _ (tensorValToTensorLogical _ (ysCore[oi]'hOiYs) hShOnnx) := by
          simpa using hSurfOnnx
        rw [hGetOnnx]
        exact surface_eq_surfaceOf_of_canonical _ _ _ hPadOi (fun ch r col => hElemCore ch r col)
    refine ⟨outSurfs, ?_, hOutSurfsEq ▸ hEvalOnnxBytesOk⟩
    unfold runUnifiedChainConcurrentOnnx
    rw [hUcExt]
    simpa [runUnifiedChainConcurrent, hKind] using hRunChain
  · -- Branch 2: `.spatialTile vt`
    obtain ⟨hCore', hDag', hInSz', hOutSzA, hDimsA, tileFps, hProgFps, hTiledSem⟩ :=
      e2e_core_to_tiledWithViews_concurrent_sound g1 compileOnnxViewFuel _ aneProg tiled vt
        hwf1 hLowerAne hSealVt
    have hCoreEq : hCore' = hCore := Subsingleton.elim _ _
    have hDagEq : hDag' = hDag := Subsingleton.elim _ _
    rw [hDagEq] at hInSz' hOutSzA hDimsA hTiledSem
    rw [hCoreEq] at hOutSzA hDimsA hTiledSem
    have hStepEq : unifiedChainStepCount chain = vt.tiled.tiles.size := by
      simp [unifiedChainStepCount, hKind]
    have hTrSz' : stepTraces.size = vt.tiled.tiles.size := hTrSz.trans hStepEq
    let tileTraces : Fin vt.tiled.tiles.size → List MicroOp :=
      fun ti => stepTraces[ti.val]'(hTrSz'.symm ▸ ti.isLt)
    have hIdxAll : ∀ ti : Fin vt.tiled.tiles.size,
        (vt.tiled.tiles[ti]'ti.isLt).programIdx < vt.tiled.programs.size := by
      intro ti
      obtain ⟨_, _, _, _, _, _, _, _, _, hEachTile⟩ :=
        validateSpatialTiledWithViews_extract vt.valid
      have hT := hEachTile ti.val ti.isLt
      unfold validateOneTileWithViews at hT
      dsimp only at hT
      cases hG : vt.tiled.programs[(vt.tiled.tiles[ti.val]'ti.isLt).programIdx]? with
      | none => rw [hG] at hT; cases hT
      | some _ => exact (Array.getElem?_eq_some_iff.mp hG).1
    have hTileTr : ∀ ti : Fin tiled.tiles.size,
        ∃ (hIdx : (tiled.tiles[ti]'ti.isLt).programIdx < tiled.programs.size) (stEnd : ConcState),
          ConcTrace (tileFps ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩)
            initConcState (tileTraces ⟨ti.val, hVtTiled.symm ▸ ti.isLt⟩) stEnd ∧
          allDone (tileFps ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩).size stEnd := by
      intro ti
      have htiVt : ti.val < vt.tiled.tiles.size := hVtTiled.symm ▸ ti.isLt
      let s : Fin (unifiedChainStepCount chain) := ⟨ti.val, hStepEq.symm ▸ htiVt⟩
      obtain ⟨hwx, info, summary, fps, stEnd, hStepHwx, hVal, hVer, hCT, hDone⟩ := hStepTraces s
      have hIdxVt := hIdxAll ⟨ti.val, htiVt⟩
      have hIdxT : (tiled.tiles[ti]'ti.isLt).programIdx < tiled.programs.size := by
        simpa [hVtTiled] using hIdxVt
      let pi : Fin tiled.programs.size := ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdxT⟩
      have hStepEq' : unifiedChainStepHwx? chain ti.val =
          some ((tiled.programs[pi]'pi.isLt).compiled.hwx, (tiled.programs[pi]'pi.isLt).compiled.info) := by
        simp only [unifiedChainStepHwx?, hKind, hVtTiled, Array.getElem?_eq_getElem ti.isLt, Option.bind_some]
        have hIdxVal : (tiled.tiles[ti.val]'ti.isLt).programIdx < tiled.programs.size := hIdxT
        rw [Array.getElem?_eq_getElem hIdxVal]
        rfl
      have hPair : (hwx, info) = ((tiled.programs[pi]'pi.isLt).compiled.hwx, (tiled.programs[pi]'pi.isLt).compiled.info) :=
        Option.some.inj (hStepHwx.symm.trans hStepEq')
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
      obtain ⟨summaryP, _, _, hVerP⟩ := hProgFps pi
      have hVerPair : (summary, fps) = (summaryP, tileFps pi) :=
        Except.ok.inj (hVer.symm.trans hVerP)
      obtain ⟨_, rfl⟩ := Prod.mk.inj hVerPair
      exact ⟨hIdxT, stEnd, hCT, hDone⟩
    have hTiledEnvNonNaN :
        (∃ p ∈ tiled.programs.toList, p.aneProgram.stripAxis = 3 ∧ p.aneProgram.stripCount > 1) →
          EnvNonNaN env0 := by
      rintro ⟨p, hpMem, hAx, hCnt⟩
      apply hEnv0NonNaN
      apply hNonNaN
      have hAny : vt.tiled.programs.any (fun p => p.aneProgram.stripAxis == 3 && p.aneProgram.stripCount > 1) = true := by
        rw [hVtTiled]
        obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hpMem)
        exact Array.any_eq_true.mpr ⟨i, hi, by simp [hAx, hCnt]⟩
      simp [unifiedChainRequiresNonNaNInputs, hKind, hAny]
    obtain ⟨fullInSurf, outSurfs, hOutSz, hLenYs, hInSing, hRunTiled, hElems⟩ :=
      hTiledSem env0 ysCore
        (fun hC => by
          have hAneNeed : (multiDagAneDesc aneProg hDag).needsInputNeNorm = true := hCoreNeedsEq ▸ hC
          apply hEnv0NeNorm
          apply hNeNorm
          simp only [unifiedChainRequiresNeNormInputs, hKind, hVtProg, extractMultiDagAne_eq_some_desc hDag]
          exact hAneNeed)
        hTiledEnvNonNaN
        hEvalCoreG1 (fun ti => tileTraces ⟨ti.val, hVtTiled.symm ▸ ti.isLt⟩) hTileTr
    rw [hCoreInSurfs, Option.some.injEq] at hInSing
    have hInputsEq : inputs = #[fullInSurf] := hInSing
    have hRunUc : runUnifiedChainConcurrentOnnx chain inputs stepTraces = .ok outSurfs := by
      unfold runUnifiedChainConcurrentOnnx
      rw [hUcExt]
      unfold runUnifiedChainConcurrent
      have hDescEq : multiDagAneDesc (unifiedChainProg chain) hUcDag = multiDagAneDesc aneProg hDag := by
        have hEq : ∀ (p1 p2 : AneProgram) (hp : p1 = p2) (h1 : MultiDagAneProgram p1) (h2 : MultiDagAneProgram p2),
            multiDagAneDesc p1 h1 = multiDagAneDesc p2 h2 := by
          rintro _ _ rfl h1 h2; rw [Subsingleton.elim h1 h2]
        exact hEq _ _ hUcProg hUcDag hDag
      rw [hDescEq]
      simp only [hKind, hInSz', hTrSz', ↓reduceDIte, hInputsEq]
      have hGet0 : (#[fullInSurf] : Array (Machine.Surface UInt16))[0]? = some fullInSurf := rfl
      rw [hGet0]
      unfold multiDagAneOuts at hRunTiled
      exact runTiledConcurrent_cast _ _ hVtTiled fullInSurf stepTraces hTrSz'
        (hVtTiled ▸ hTrSz') outSurfs hRunTiled
    obtain ⟨hPadSz, hPadAt⟩ :=
      runTiledConcurrent_canonicalPadding _ _ _ _ _ outSurfs hRunTiled
    have hOutSurfsEq : outSurfs = onnxOutSurfsList.toArray := by
      apply Array.ext
      · simp [hOutSz, hOutSurfsLen, hLenYs]
      · intro oi hOi1 hOi2
        have hOiCore : oi < (multiCoreDagOuts g2 hCore).size := hOutSz ▸ hOi1
        have hOiYs : oi < ysCore.length := hLenYs.symm ▸ hOiCore
        obtain ⟨hShCore, hElemCore⟩ := hElems ⟨oi, hOiCore⟩
        obtain ⟨dOnnx, hShOnnx, hSurfOnnx⟩ := hOutSurfsAt oi hOiYs
        have hDimEq : dOnnx = ((multiCoreDagOuts g2 hCore)[oi]'hOiCore).dims :=
          Option.some.inj (hShOnnx.symm.trans hShCore)
        subst hDimEq
        have hDimAne : ((multiDagAneDesc aneProg hDag).outputs[oi]'(hOutSzA.symm ▸ hOiCore)).dims =
            ((multiCoreDagOuts g2 hCore)[oi]'hOiCore).dims := hDimsA ⟨oi, hOiCore⟩
        have hPadOi : SurfaceHasCanonicalPadding ((multiCoreDagOuts g2 hCore)[oi]'hOiCore).dims
            (outSurfs[oi]'hOi1) := by
          have hp := hPadAt ⟨oi, hOutSzA.symm ▸ hOiCore⟩
          rw [← hDimAne]
          exact hp
        have hGetOnnx : onnxOutSurfsList.toArray[oi]'hOi2 =
            surfaceOf _ (tensorValToTensorLogical _ (ysCore[oi]'hOiYs) hShOnnx) := by
          simpa using hSurfOnnx
        rw [hGetOnnx]
        exact surface_eq_surfaceOf_of_canonical _ _ _ hPadOi (fun ch r col => hElemCore ch r col)
    exact ⟨outSurfs, hRunUc, hOutSurfsEq ▸ hEvalOnnxBytesOk⟩

end Vane.Proofs.E2E
