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

private theorem isF16NaN_peF16Binary (op : Machine.BinaryOp) (a b : UInt16) :
    isF16NaN (peF16Binary op a b) = false :=
  isF16NaN_false_of_neNorm (neNorm_peF16Binary op a b)

private theorem isF16NaN_q15ToFp16 (a : MacAcc) :
    isF16NaN (q15ToFp16 a) = false :=
  isF16NaN_false_of_neNorm (neNorm_q15ToFp16 a)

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
-- 3. Supported CoreIR Invariant (`Const`/`Relu`/`Sub`/`Conv`) & Validator Bridge
-- ============================================================================

private def SupportedCoreNode (isConstVid : ValueId → Prop) (nd : IRNode CoreOp) : Prop :=
  nd.op = CoreOp.lut .relu ∨
  (nd.op = CoreOp.elemBinary .sub ∧
    ∀ x z, nd.inputs = #[x, z] → ¬ isConstVid x ∧ ¬ isConstVid z) ∨
  (∃ bytes, nd.op = CoreOp.const (.fp16 bytes) ∧
    ∀ outId outTy, nd.outputs = #[(outId, outTy)] → isConstVid outId) ∨
  (∃ kh kw sh sw pads groups hasBias act,
    (act = .none ∨ act = .relu) ∧
    nd.op = CoreOp.conv kh kw sh sw pads groups hasBias act)

private def SupportedCoreNodes (isConstVid : ValueId → Prop) (nodes : List (IRNode CoreOp)) : Prop :=
  ∀ nd ∈ nodes, SupportedCoreNode isConstVid nd

private def SupportedDagNode (gNodes : List (IRNode CoreOp)) (dNd : DagAneNode) : Prop :=
  (∃ inId outId d, dNd = DagAneNode.unary inId outId d (.neAct .relu)) ∨
  (∃ inId outId inD outD kh kw sy sx pt pl isDw w b? act hx vy ep,
    dNd = DagAneNode.neConv inId outId inD outD kh kw sy sx pt pl isDw w b? act hx vy ep) ∨
  (∃ xId zId outId xD zD outD,
    dNd = DagAneNode.binary xId zId outId xD zD outD .sub false ∧
    ∃ nd ∈ gNodes, nd.op = .elemBinary .sub ∧ nd.inputs = #[xId, zId] ∧
      ∃ outTy, nd.outputs = #[(outId, outTy)])

private def MapConstInv (isConstVid : ValueId → Prop) (mp : OnnxLowerMap) : Prop :=
  ∀ nm vid sh isC, lookupLowerMap mp nm = some (vid, sh, isC) → (isC = true ↔ isConstVid vid)

private theorem lowerOnnxNode_supported {isConstVid : ValueId → Prop}
    {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nd : OnnxNode} {coreNd : IRNode CoreOp}
    (hMapInv : MapConstInv isConstVid mp)
    (hNotC : ¬ isConstVid nextVid)
    (h : lowerOnnxNode nextVid mp nd = .ok (nextVid', mp', coreNd)) :
    SupportedCoreNode isConstVid coreNd ∧ MapConstInv isConstVid mp' ∧ nextVid' = nextVid + 1 := by
  have hExtInv : ∀ outName outShape,
      MapConstInv isConstVid ((outName, nextVid, outShape, false) :: mp) := by
    intro outName outShape nm vid sh isC hLu
    unfold lookupLowerMap at hLu
    by_cases hEq : (outName == nm) = true
    · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
      rcases hLu with ⟨rfl, rfl, rfl⟩
      exact ⟨(fun hF => by cases hF), fun hC => absurd hC hNotC⟩
    · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
      rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
      exact hMapInv nm vid sh isC hLu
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
        exact ⟨Or.inl rfl, hExtInv _ _, rfl⟩
    · obtain ⟨_, h2⟩ := except_ite_throw_ok h1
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
                  refine ⟨Or.inr (Or.inl ⟨rfl, fun x z hIns => ?_⟩), hExtInv _ _, rfl⟩
                  have hInList := congrArg Array.toList hIns
                  simp only [List.cons.injEq, and_true] at hInList
                  rcases hInList with ⟨rfl, rfl⟩
                  have hNL : ¬ isConstVid lhsVid := fun hc => by
                    have := (hMapInv _ _ _ _ hLuL).mpr hc; rw [hNotConst.1] at this; cases this
                  have hNR : ¬ isConstVid rhsVid := fun hc => by
                    have := (hMapInv _ _ _ _ hLuR).mpr hc; rw [hNotConst.2] at this; cases this
                  exact ⟨hNL, hNR⟩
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
                pure (nextVid + 1, (nd.outputs[0]!, outVid, rc.outShape, false) :: mp, coreNode) :
                Except String (Nat × OnnxLowerMap × IRNode CoreOp)) =
                .ok (nextVid', mp', coreNd) →
              SupportedCoreNode isConstVid coreNd ∧ MapConstInv isConstVid mp' ∧ nextVid' = nextVid + 1 := by
            intro bInfo? hTail
            obtain ⟨attrs, _, h8⟩ := except_bind_ok hTail
            obtain ⟨rc, _, h9⟩ := except_bind_ok h8
            cases h9
            exact ⟨Or.inr (Or.inr (Or.inr ⟨rc.kh, rc.kw, rc.sy, rc.sx, rc.pads, rc.groups, bInfo?.isSome, .none, Or.inl rfl, rfl⟩)),
              hExtInv _ _, rfl⟩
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
    · cases h1

private theorem lowerOnnxNodes_supported {isConstVid : ValueId → Prop}
    {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nodes : List OnnxNode} {acc coreNodes : List (IRNode CoreOp)}
    (hAcc : SupportedCoreNodes isConstVid acc)
    (hMapInv : MapConstInv isConstVid mp)
    (hNotC : ∀ v, nextVid ≤ v → ¬ isConstVid v)
    (h : lowerOnnxNodes nextVid mp nodes acc = .ok (nextVid', mp', coreNodes)) :
    SupportedCoreNodes isConstVid coreNodes := by
  induction nodes generalizing nextVid mp acc with
  | nil =>
    unfold lowerOnnxNodes at h
    cases h
    intro nd hMem
    exact hAcc nd (List.mem_reverse.mp hMem)
  | cons nd rest ih =>
    unfold lowerOnnxNodes at h
    obtain ⟨⟨nv1, mp1, coreNd⟩, hStep, hTail⟩ := except_bind_ok h
    obtain ⟨hSupNd, hMap1, rfl⟩ := lowerOnnxNode_supported hMapInv (hNotC nextVid (Nat.le_refl _)) hStep
    apply ih (acc := coreNd :: acc) _ hMap1 (fun v hv => hNotC v (Nat.le_of_succ_le hv)) hTail
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hSupNd
    · exact hAcc x hmem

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

private theorem viewSimplify_eq_dce_of_supported {isConstVid : ValueId → Prop}
    (g : SSAGraph CoreOp) (fuel : Nat)
    (hSup : SupportedCoreNodes isConstVid g.nodes.toList) :
    viewSimplify g fuel = dce g := by
  have hNoRule : ∀ r ∈ viewSimplifyRules (Op := CoreOp), r.apply g = none := by
    intro r hr
    simp only [viewSimplifyRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · unfold ruleTransposeId; dsimp only
      exact findFirstNodeMatch_none_of_all _ 0 g.nodes.toList fun _ nd hmem => by
        rcases hSup nd hmem with hEq | ⟨hEq, _⟩ | ⟨_, hEq, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hEq⟩ <;> rw [hEq] <;> rfl
    · unfold ruleTransposeCompose; dsimp only
      exact findFirstNodeMatch_none_of_all _ 0 g.nodes.toList fun _ nd hmem => by
        rcases hSup nd hmem with hEq | ⟨hEq, _⟩ | ⟨_, hEq, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hEq⟩ <;> rw [hEq] <;> rfl
    · unfold ruleReshapeId; dsimp only
      exact findFirstNodeMatch_none_of_all _ 0 g.nodes.toList fun _ nd hmem => by
        rcases hSup nd hmem with hEq | ⟨hEq, _⟩ | ⟨_, hEq, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hEq⟩ <;> rw [hEq] <;> rfl
    · unfold ruleReshapeCompose; dsimp only
      exact findFirstNodeMatch_none_of_all _ 0 g.nodes.toList fun _ nd hmem => by
        rcases hSup nd hmem with hEq | ⟨hEq, _⟩ | ⟨_, hEq, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hEq⟩ <;> rw [hEq] <;> rfl
    · unfold ruleSliceId; dsimp only
      exact findFirstNodeMatch_none_of_all _ 0 g.nodes.toList fun _ nd hmem => by
        rcases hSup nd hmem with hEq | ⟨hEq, _⟩ | ⟨_, hEq, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hEq⟩ <;> rw [hEq] <;> rfl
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
    (hSub : ∀ nd ∈ g.nodes.toList, nd.op = .elemBinary .sub → nd ∈ g0Nodes)
    (happ : ruleFuseConvAct.apply g = some g') :
    SupportedCoreNodes isConstVid g'.nodes.toList ∧
    (∀ nd ∈ g'.nodes.toList, nd.op = .elemBinary .sub → nd ∈ g0Nodes) ∧
    g'.inputs = g.inputs ∧ g'.outputs = g.outputs := by
  exact ruleFuseConvAct_apply_some happ fun idx hidx j _ hjSz neAct convAct _ _ _
      kh kw sh sw pads groups hasBias _ hIOp _ _ hna _ _ _ hg' => by
    subst hg'
    have hActRelu : convAct = .relu := by
      have hMemI : g.nodes[idx] ∈ g.nodes.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hidx)
      rcases hSup _ hMemI with hRelu | ⟨hS, _⟩ | ⟨_, hC, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hCv⟩
      · rw [hRelu] at hIOp; cases hIOp
        exact (Option.some.inj (hna.symm.trans neActToConvAct_relu))
      · rw [hS] at hIOp; cases hIOp
      · rw [hC] at hIOp; cases hIOp
      · rw [hCv] at hIOp; cases hIOp
    have hMemNode : ∀ nd ∈ (rewriteNodeInPlace g idx
        (.conv kh kw sh sw pads groups hasBias convAct) (g.nodes[j]'hjSz).inputs (some (g.nodes[j]'hjSz).name)).nodes.toList,
        nd ∈ g.nodes.toList ∨ nd.op = .conv kh kw sh sw pads groups hasBias convAct := by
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
      · right; rw [hGet, ite_eq_left hEq]
      · left; rw [hGet, ite_eq_right hEq]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hkG)
    refine ⟨fun nd hMem => ?_, fun nd hMem hOpSub => ?_, rfl, rfl⟩
    · rcases hMemNode nd hMem with hOld | hNew
      · exact hSup nd hOld
      · exact Or.inr (Or.inr (Or.inr ⟨kh, kw, sh, sw, pads, groups, hasBias, convAct, Or.inr hActRelu, hNew⟩))
    · rcases hMemNode nd hMem with hOld | hNew
      · exact hSub nd hOld hOpSub
      · rw [hNew] at hOpSub; cases hOpSub

private theorem applyRewrites_fuseConvAct_preserves_sup_sub {isConstVid : ValueId → Prop}
    {g0Nodes : List (IRNode CoreOp)} (fuel : Nat) (g : SSAGraph CoreOp)
    (hSup : SupportedCoreNodes isConstVid g.nodes.toList)
    (hSub : ∀ nd ∈ g.nodes.toList, nd.op = .elemBinary .sub → nd ∈ g0Nodes) :
    let g' := applyRewrites fuel [ruleFuseConvAct] g
    SupportedCoreNodes isConstVid g'.nodes.toList ∧
    (∀ nd ∈ g'.nodes.toList, nd.op = .elemBinary .sub → nd ∈ g0Nodes) ∧
    g'.inputs = g.inputs ∧ g'.outputs = g.outputs := by
  induction fuel generalizing g with
  | zero => exact ⟨hSup, hSub, rfl, rfl⟩
  | succ k ih =>
    unfold applyRewrites applyFirstRule
    cases hApp : ruleFuseConvAct.apply g with
    | none => exact ⟨hSup, hSub, rfl, rfl⟩
    | some g1 =>
      obtain ⟨hSup1, hSub1, hIn1, hOut1⟩ := ruleFuseConvAct_preserves_sup_sub hSup hSub hApp
      obtain ⟨hSup2, hSub2, hIn2, hOut2⟩ := ih g1 hSup1 hSub1
      exact ⟨hSup2, hSub2, hIn2.trans hIn1, hOut2.trans hOut1⟩

private theorem fuseConvActCore_preserves_sup_sub {isConstVid : ValueId → Prop}
    (g : SSAGraph CoreOp)
    (hSup : SupportedCoreNodes isConstVid g.nodes.toList) :
    let g1 := (fuseConvActCore g).1
    SupportedCoreNodes isConstVid g1.nodes.toList ∧
    (∀ nd ∈ g1.nodes.toList, nd.op = .elemBinary .sub → nd ∈ g.nodes.toList) ∧
    g1.inputs = g.inputs ∧ g1.outputs = g.outputs := by
  dsimp only
  rw [fuseConvActCore_fst g]
  obtain ⟨hSupR, hSubR, hInR, hOutR⟩ :=
    applyRewrites_fuseConvAct_preserves_sup_sub (g0Nodes := g.nodes.toList)
      (g.nodes.size + 1) g hSup (fun _ h _ => h)
  have hDceSub : ∀ nd ∈ (dce (applyRewrites (g.nodes.size + 1) [ruleFuseConvAct] g)).nodes.toList,
      nd ∈ (applyRewrites (g.nodes.size + 1) [ruleFuseConvAct] g).nodes.toList := fun nd hMem =>
    dceNodes_sublist _ _ nd (by simpa [dce] using hMem)
  exact ⟨fun nd hMem => hSupR nd (hDceSub nd hMem),
    fun nd hMem hOp => hSubR nd (hDceSub nd hMem) hOp, hInR, hOutR⟩

private def CEnvConstInv (isConstVid : ValueId → Prop) (cEnv : CoreConstEnv) : Prop :=
  ∀ v p, lookupCoreConst cEnv v = some p → isConstVid v

private theorem lookupCoreConst_none_of_not_const {isConstVid : ValueId → Prop}
    {cEnv : CoreConstEnv} {v : ValueId}
    (hInv : CEnvConstInv isConstVid cEnv) (hNot : ¬ isConstVid v) :
    lookupCoreConst cEnv v = none := by
  cases h : lookupCoreConst cEnv v with
  | none => rfl
  | some p => exact absurd (hInv v p h) hNot

private theorem extractCoreDagNode_of_supported {isConstVid : ValueId → Prop}
    {allowLogical : Bool} {env env' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {ns ns' : ValueId}
    {nd : IRNode CoreOp} {cNodes : List DagAneNode}
    (hSup : SupportedCoreNode isConstVid nd)
    (hCEnv : CEnvConstInv isConstVid cEnv)
    (hQNil : mat.qEnv = [])
    (h : extractCoreDagNode allowLogical env cEnv [] mat ns nd =
      some (cNodes, env', cEnv', aEnv', mat', ns')) :
    aEnv' = [] ∧
    CEnvConstInv isConstVid cEnv' ∧
    mat'.qEnv = [] ∧
    ((cNodes = [] ∧ env' = env) ∨
     ∃ dNd outId outLog outD,
       cNodes = [dNd] ∧
       dNd.outId = outId ∧
       env' = (outId, outLog, outD) :: env ∧
       ((∃ inId, dNd = DagAneNode.unary inId outId outD (.neAct .relu)) ∨
        (∃ inId inD kh kw sy sx pt pl isDw w b? act hx vy ep,
          dNd = DagAneNode.neConv inId outId inD outD kh kw sy sx pt pl isDw w b? act hx vy ep) ∨
        (∃ xId zId xD zD,
          dNd = DagAneNode.binary xId zId outId xD zD outD .sub false ∧
          nd.op = .elemBinary .sub ∧
          nd.inputs = #[xId, zId] ∧
          ∃ outTy, nd.outputs = #[(outId, outTy)]))) := by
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
        rcases hSup with hRelu | ⟨hSub, hSubNotC⟩ | ⟨bytes, hConst, hConstOut⟩ | ⟨kh, kw, sh, sw, pads, groups, hasBias, act, hAct, hConv⟩
        · rw [hRelu] at h; dsimp only at h
          cases hDt : (outTy.dtype != DType.fp16) with
          | true => rw [hDt] at h; cases h
          | false =>
            rw [hDt] at h
            cases hDims : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
            | none => rw [hDims] at h; cases h
            | some outD =>
              rw [hDims] at h; dsimp only at h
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
                    simp only [Bool.false_eq_true, ↓reduceIte, extractNeActOp?] at h
                    cases hEqSh : (inLog != outTy.shape.toList || inD != outD) with
                    | true => rw [hEqSh] at h; cases h
                    | false =>
                      rw [hEqSh] at h
                      cases h
                      exact ⟨rfl, hCEnv, hQNil, Or.inr ⟨DagAneNode.unary (resolveAlias [] inId) outId outD (.neAct .relu),
                        outId, outTy.shape.toList, outD, rfl, rfl, rfl,
                        Or.inl ⟨resolveAlias [] inId, rfl⟩⟩⟩
        · rw [hSub] at h; dsimp only at h
          cases hDt : (outTy.dtype != DType.fp16) with
          | true => rw [hDt] at h; cases h
          | false =>
            rw [hDt] at h
            cases hDims : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
            | none => rw [hDims] at h; cases h
            | some outD =>
              rw [hDims] at h; dsimp only at h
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
                    obtain ⟨hXNotC, hZNotC⟩ := hSubNotC xId zId hInArr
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
                        simp only [hLuX, hLuZ, Bool.false_eq_true, ↓reduceIte] at h
                        split at h
                        · cases h
                        · simp only [coreBinaryToPeBinOp?] at h
                          cases h
                          exact ⟨rfl, hCEnv, hQNil, Or.inr ⟨DagAneNode.binary xId zId outId xD zD outD .sub false,
                            outId, outTy.shape.toList, outD, rfl, rfl, rfl,
                            Or.inr (Or.inr ⟨xId, zId, xD, zD, rfl, hSub, hInArr, outTy, hOutArr⟩)⟩⟩
        · rw [hConst] at h; dsimp only at h
          cases hChk : (!nd.inputs.isEmpty || !outTy.hasPositiveDims) with
          | true => simp [hChk] at h
          | false =>
            simp only [hChk, Bool.false_eq_true, ↓reduceIte] at h
            cases hW : constPayloadToF16Words? (.fp16 bytes) outTy.dtype (shapeProd outTy.shape.toList) with
            | none => rw [hW] at h; cases h
            | some words =>
              rw [hW] at h; cases h
              refine ⟨rfl, fun v p hLu => ?_, hQNil, Or.inl ⟨rfl, rfl⟩⟩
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
            cases hDims : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
            | none => rw [hDims] at h; cases h
            | some outD =>
              rw [hDims] at h; dsimp only at h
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
                    rcases hAct with rfl | rfl <;> (
                      simp only [hLuW, extractConvAct?] at h
                      cases hPair : convShapePairOk inLog outTy.shape.toList kh kw sh sw pads groups with
                      | false => simp [hPair] at h
                      | true =>
                        simp only [hPair, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                        cases hGeom : checkCoreConvGeom? inD outD kh kw sh sw pads groups with
                        | none => simp [hGeom] at h
                        | some g =>
                          rcases g with ⟨pt, pl, isDw⟩
                          simp only [hGeom] at h
                          cases hWSh : (wShape != [outD.c, if isDw then 1 else inD.c, kh, kw]) with
                          | true => simp [hWSh] at h
                          | false =>
                            simp only [hWSh, Bool.false_eq_true, ↓reduceIte] at h
                            cases bId? with
                            | none =>
                              simp only [effectiveConvBias?, ConvActDesc.inputShift?, Option.isSome_some, ↓reduceIte] at h
                              cases h
                              exact ⟨rfl, hCEnv, hQNil, Or.inr ⟨
                                DagAneNode.neConv (resolveAlias [] xId) outId inD outD kh kw sh sw pt pl isDw wWords none _,
                                outId, outTy.shape.toList, outD, rfl, rfl, rfl,
                                Or.inr (Or.inl ⟨resolveAlias [] xId, inD, kh, kw, sh, sw, pt, pl, isDw, wWords, none, _, 1, 1, false, rfl⟩)⟩⟩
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
                                    effectiveConvBias?, ConvActDesc.inputShift?, Option.isSome_some] at h
                                  cases h
                                  exact ⟨rfl, hCEnv, hQNil, Or.inr ⟨
                                    DagAneNode.neConv (resolveAlias [] xId) outId inD outD kh kw sh sw pt pl isDw wWords (some bWords) _,
                                    outId, outTy.shape.toList, outD, rfl, rfl, rfl,
                                    Or.inr (Or.inl ⟨resolveAlias [] xId, inD, kh, kw, sh, sw, pt, pl, isDw, wWords, some bWords, _, 1, 1, false, rfl⟩)⟩⟩)

private theorem extractCoreDagNodes_supported {isConstVid : ValueId → Prop}
    {allowLogical : Bool} {env envF : CoreShapeEnv} {cEnv cEnvF : CoreConstEnv}
    {aEnvF : CoreAliasEnv} {mat matF : CoreMatState} {ns nsF : ValueId}
    {nodes : List (IRNode CoreOp)} {cNodes : List DagAneNode}
    (hSup : SupportedCoreNodes isConstVid nodes)
    (hCEnv : CEnvConstInv isConstVid cEnv)
    (hQNil : mat.qEnv = [])
    (h : extractCoreDagNodes allowLogical env cEnv [] mat ns nodes =
      some (cNodes, envF, cEnvF, aEnvF, matF, nsF)) :
    aEnvF = [] ∧
    (∀ dNd ∈ cNodes, SupportedDagNode nodes dNd) ∧
    (∀ v, (lookupLogicalShape env v).isNone = true →
      (lookupLogicalShape envF v).isSome = true →
      ∃ dNd ∈ cNodes, dNd.outId = v) := by
  induction nodes generalizing env cEnv mat ns cNodes with
  | nil =>
    unfold extractCoreDagNodes at h
    cases h
    refine ⟨rfl, ?_, ?_⟩
    · intro _ hm; cases hm
    · intro v hNone hSome
      cases hL : lookupLogicalShape envF v with
      | none => rw [hL] at hSome; cases hSome
      | some _ => rw [hL] at hNone; cases hNone
  | cons nd rest ih =>
    unfold extractCoreDagNodes at h
    cases h1 : extractCoreDagNode allowLogical env cEnv [] mat ns nd with
    | none => simp [h1] at h
    | some r1 =>
      rcases r1 with ⟨c1, env1, cEnv1, aEnv1, mat1, ns1⟩
      simp only [h1] at h
      obtain ⟨hA1, hCEnv1, hQ1, hStep⟩ :=
        extractCoreDagNode_of_supported (hSup nd List.mem_cons_self) hCEnv hQNil h1
      subst hA1
      cases h2 : extractCoreDagNodes allowLogical env1 cEnv1 [] mat1 ns1 rest with
      | none => simp [h2] at h
      | some r2 =>
        rcases r2 with ⟨cRest, envF', cEnvF', aEnvF', matF', nsF'⟩
        simp only [h2] at h
        cases h
        obtain ⟨hARest, hSupRest, hOutRest⟩ :=
          ih (fun x hx => hSup x (List.mem_cons_of_mem _ hx)) hCEnv1 hQ1 h2
        rcases hStep with ⟨rfl, rfl⟩ | ⟨dNd, outId, outLog, outD, rfl, hDId, rfl, hDKind⟩
        · refine ⟨hARest, fun x hx => ?_, fun v hNone hSome => ?_⟩
          · rcases hSupRest x (by simpa using hx) with hU | hC | ⟨xId, zId, oId, xD, zD, oD, hEq, nd', hMem', hOp', hIns', hOuts'⟩
            · exact Or.inl hU
            · exact Or.inr (Or.inl hC)
            · exact Or.inr (Or.inr ⟨xId, zId, oId, xD, zD, oD, hEq, nd', List.mem_cons_of_mem _ hMem', hOp', hIns', hOuts'⟩)
          · obtain ⟨dNd', hMem, hId⟩ := hOutRest v hNone hSome
            exact ⟨dNd', by simpa using hMem, hId⟩
        · refine ⟨hARest, fun x hx => ?_, fun v hNone hSome => ?_⟩
          · rcases List.mem_append.mp hx with hL | hR
            · simp only [List.mem_singleton] at hL; subst hL
              rcases hDKind with ⟨inId, rfl⟩ | ⟨inId, inD, kh, kw, sy, sx, pt, pl, isDw, w, b?, act, hx', vy', ep', rfl⟩ |
                  ⟨xId, zId, xD, zD, rfl, hOpSub, hIns, outTy, hOuts⟩
              · exact Or.inl ⟨inId, outId, outD, rfl⟩
              · exact Or.inr (Or.inl ⟨inId, outId, inD, outD, kh, kw, sy, sx, pt, pl, isDw, w, b?, act, hx', vy', ep', rfl⟩)
              · exact Or.inr (Or.inr ⟨xId, zId, outId, xD, zD, outD, rfl, nd, List.mem_cons_self, hOpSub, hIns, outTy, hOuts⟩)
            · rcases hSupRest x hR with hU | hC | ⟨xId, zId, oId, xD, zD, oD, hEq, nd', hMem', hOp', hIns', hOuts'⟩
              · exact Or.inl hU
              · exact Or.inr (Or.inl hC)
              · exact Or.inr (Or.inr ⟨xId, zId, oId, xD, zD, oD, hEq, nd', List.mem_cons_of_mem _ hMem', hOp', hIns', hOuts'⟩)
          · by_cases hEq : outId = v
            · subst hEq
              exact ⟨dNd, by simp, hDId⟩
            · have hNone1 : (lookupLogicalShape ((outId, outLog, outD) :: env) v).isNone = true := by
                unfold lookupLogicalShape
                have hNe : (outId == v) = false := beq_false_of_ne hEq
                rw [hNe]; exact hNone
              obtain ⟨dNd', hMem, hId⟩ := hOutRest v hNone1 hSome
              exact ⟨dNd', List.mem_append_right _ hMem, hId⟩

private theorem resolveCoreOutputs_supported_emptyAlias
    {gNodes : List (IRNode CoreOp)}
    {env0 envFinal : CoreShapeEnv} {cNodes : List DagAneNode}
    {nextId nextId' : ValueId} {outVids : List ValueId}
    {copyNodes : List DagAneNode} {outs : List DagAneOutput}
    (hSup : ∀ dNd ∈ cNodes, SupportedDagNode gNodes dNd)
    (h : resolveCoreOutputs env0 envFinal [] cNodes nextId outVids = some (copyNodes, outs, nextId')) :
    copyNodes = [] ∧
    outs.map (·.id) = outVids ∧
    ∀ o ∈ outs, (lookupLogicalShape env0 o.id).isNone = true ∧ (lookupLogicalShape envFinal o.id).isSome = true := by
  have hNotOv : ∀ v, isOversizedTransposeProducer cNodes v = false := by
    intro v
    unfold isOversizedTransposeProducer
    rw [List.any_eq_false]
    intro nd hMem
    rcases hSup nd hMem with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl, _⟩ <;> simp
  have hAliasNil : ∀ v, resolveAlias [] v = v := fun _ => rfl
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
      dsimp only [hAliasNil] at h
      split at h
      · cases h
      · rename_i hNotIn0
        simp only [hNotOv, Bool.false_eq_true, ↓reduceIte] at h
        cases hTail : resolveCoreOutputs env0 envFinal [] cNodes nextId rest with
        | none => rw [hTail] at h; cases h
        | some r =>
          rcases r with ⟨cTail, oTail, nsTail⟩
          rw [hTail] at h; cases h
          obtain ⟨hCT, hMapT, hOT⟩ := ih hTail
          refine ⟨hCT, by simp [hAliasNil, hMapT], fun o ho => ?_⟩
          rcases List.mem_cons.mp ho with rfl | hMem
          · refine ⟨?_, by simp [hAliasNil, hLu]⟩
            cases h0 : lookupLogicalShape env0 (resolveAlias [] outId) with
            | none => rfl
            | some _ => rw [h0] at hNotIn0; simp at hNotIn0
          · exact hOT o hMem

private def NotNeActOrConv (dNd : DagAneNode) : Prop :=
  (∀ inId outId d, dNd ≠ DagAneNode.unary inId outId d (.neAct .relu)) ∧
  (∀ inId outId inD outD kh kw sy sx pt pl isDw w b? act hx vy ep,
    dNd ≠ DagAneNode.neConv inId outId inD outD kh kw sy sx pt pl isDw w b? act hx vy ep)

private theorem extractDagNode_pe_not_ne
    {sEnv sEnv' : List (ValueId × TensorDims)} {nd : IRNode AneOp} {dNd : DagAneNode}
    {peOp} {tp}
    (hOp : nd.op = AneOp.pe peOp tp)
    (hEx : extractDagNode sEnv nd = some (dNd, sEnv')) :
    NotNeActOrConv dNd := by
  have hElim : ∀ (hBad : (∃ inId outId d, dNd = DagAneNode.unary inId outId d (.neAct .relu)) ∨
      (∃ inId outId inD outD kh kw sy sx pt pl isDw w b? act hx vy ep,
        dNd = DagAneNode.neConv inId outId inD outD kh kw sy sx pt pl isDw w b? act hx vy ep)), False := by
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
                          rcases hBad with ⟨_, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq⟩ <;> cases hEq
                        | square =>
                          cases hEx
                          rcases hBad with ⟨_, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq⟩ <;> cases hEq
                        | chain inSc bi sc =>
                          by_cases hc : (inSc.isSome || bi.isSome || sc.isSome) = true
                          · simp only [hc, ↓reduceIte] at hEx
                            cases hEx
                            rcases hBad with ⟨_, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq⟩ <;> cases hEq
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
                            rcases hBad with ⟨_, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq⟩ <;> cases hEq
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
                        rcases hBad with ⟨_, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq⟩ <;> cases hEq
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
                        rcases hBad with ⟨_, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq⟩ <;> cases hEq
                      · rw [ite_eq_right hCond] at hEx; cases hEx
  exact ⟨fun inId outId d hEq => hElim (Or.inl ⟨inId, outId, d, hEq⟩),
    fun inId outId inD outD kh kw sy sx pt pl isDw w b? act hx vy ep hEq =>
      hElim (Or.inr ⟨inId, outId, inD, outD, kh, kw, sy, sx, pt, pl, isDw, w, b?, act, hx, vy, ep, hEq⟩)⟩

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
      ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl, _⟩ <;>
    exact ih rel (fun x hx => hSup x (List.mem_cons_of_mem _ hx))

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
    (hSubP : ∀ nd ∈ g0Nodes, nd.op = .elemBinary .sub →
      ∀ x z out outTy, nd.inputs = #[x, z] → nd.outputs = #[(out, outTy)] →
      P x → P z → P out)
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
            ⟨cIn, cOut', cD, rfl⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ |
            ⟨_, _, _, _, _, _, rfl, _⟩
          · unfold matchesCoreUnary at hPred
            simp only [Bool.and_eq_true] at hPred
            have hOpEq : DagNodeOp.neAct NeActOpDesc.relu = aOp := by
              have hB := hPred.2
              cases aOp with
              | neAct act => cases act <;> first | rfl | (cases hB)
              | _ => cases hB
            exact False.elim ((hANotNe _ List.mem_cons_self).1 aIn aOut aD (by rw [← hOpEq]))
          · simp [matchesCoreUnary] at hPred
          · simp [matchesCoreUnary] at hPred
      | neConv aIn aOut aInD aOutD aKh aKw aSy aSx aPt aPl aIsDw aW aB? aAct aHx aVy aEp =>
        exact False.elim ((hANotNe _ List.mem_cons_self).2
          aIn aOut aInD aOutD aKh aKw aSy aSx aPt aPl aIsDw aW aB? aAct aHx aVy aEp rfl)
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
              ⟨_, _, _, rfl⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ |
              ⟨cX, cZ, cOut', cXD, cZD, cOutD, rfl, nd, hNdMem, hNdOp, hNdIn, outTy, hNdOut⟩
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
              exact hSubP nd hNdMem hNdOp cX cZ cOut' outTy hNdIn hNdOut hPX hPZ
      | _ =>
        dsimp only at hFind
        rw [hFilterEmpty _ (fun cNd hc => by
          rcases hCSup cNd hc with
            ⟨_, _, _, rfl⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ |
            ⟨_, _, _, _, _, _, rfl, _⟩ <;> rfl)] at hFind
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
    (hSubSublist : ∀ nd ∈ g2.nodes.toList, nd.op = .elemBinary .sub → nd ∈ g0Nodes)
    (hLower : lowerCoreToAne g2 opts = .ok aneProg)
    (hNoNe : aneProgHasNeNormOp aneProg = false)
    (hInP : ∀ inp ∈ g2.inputs.toList, P inp.1)
    (hSubP : ∀ nd ∈ g0Nodes, nd.op = .elemBinary .sub →
      ∀ x z out outTy, nd.inputs = #[x, z] → nd.outputs = #[(out, outTy)] →
      P x → P z → P out) :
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
      cases hNeed : (!cdesc.needsInputNeNorm && adesc.needsInputNeNorm) with
      | true => rw [hNeed] at hVal; cases hVal
      | false =>
        rw [hNeed] at hVal; simp only [Bool.false_eq_true, ↓reduceIte] at hVal
        obtain ⟨rel0, hMatchIn, hVal2⟩ := except_bind_ok hVal
        obtain ⟨relF, hValNds, hChkOuts⟩ := except_bind_ok hVal2
        have hCoreProps :
            (∀ cIn ∈ cdesc.inputs.toList, P cIn.id) ∧
            (∀ cNd ∈ cdesc.nodes.toList, SupportedDagNode g0Nodes cNd) ∧
            cdesc.outputs.toList.map (·.id) = g2.outputs.toList := by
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
                    · obtain ⟨hAEmpty, hCSup2, _⟩ :=
                        extractCoreDagNodes_supported hSup (fun _ _ h => by cases h) rfl hNds
                      subst hAEmpty
                      have hCSup0 : ∀ cNd ∈ cNodes, SupportedDagNode g0Nodes cNd := fun cNd hc => by
                        rcases hCSup2 cNd hc with hU | hC | ⟨xId, zId, oId, xD, zD, oD, hEq, nd, hMem, hOp, hIns, hOuts⟩
                        · exact Or.inl hU
                        · exact Or.inr (Or.inl hC)
                        · exact Or.inr (Or.inr ⟨xId, zId, oId, xD, zD, oD, hEq, nd, hSubSublist nd hMem hOp, hOp, hIns, hOuts⟩)
                      cases hOuts : resolveCoreOutputs
                          (dagInputLogicalShapeEnv (in0 :: restInps) (sh0 :: restShs)) envF []
                          cNodes nsF g2.outputs.toList with
                      | none => simp [hOuts] at hCoreExt
                      | some rOuts =>
                        rcases rOuts with ⟨copyNodes, outs, _⟩
                        simp only [hOuts] at hCoreExt
                        cases hCoreExt
                        obtain ⟨hCopyNil, hOutMap, _⟩ := resolveCoreOutputs_supported_emptyAlias hCSup0 hOuts
                        subst hCopyNil
                        have hInIds := extractDagInputsLogical_ids hIn
                        refine ⟨fun cIn hcIn => ?_, by simpa using hCSup0, by simpa using hOutMap⟩
                        have hMemMap : cIn.id ∈ (in0 :: restInps).map (·.id) :=
                          List.mem_map.mpr ⟨cIn, by simpa using hcIn, rfl⟩
                        rw [hInIds, List.mem_map] at hMemMap
                        rcases hMemMap with ⟨inp, hInpMem, hIdEq⟩
                        exact hIdEq ▸ hInP inp hInpMem
        obtain ⟨hCInP, hCSup0, hCOutsMap⟩ := hCoreProps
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
          validateDagNodes_preserves_subP cdesc.nodes.toList hCSup0 hSubP
            adesc.nodes.toList hANotNe rel0 relF hRel0P hValNds
        intro outVid hOutMem
        rw [← hCOutsMap, List.mem_map] at hOutMem
        rcases hOutMem with ⟨cOut, hcOutMem, rfl⟩
        obtain ⟨aId, hPairMem⟩ := checkOutputsRelated_mem hChkOuts cOut hcOutMem
        exact hRelFP (aId, cOut.id) hPairMem

-- ============================================================================
-- 4. ONNX → CoreIR Simulation (`lowerOnnxToCore_sound`)
-- ============================================================================

private theorem dagNormFreeAux_supported {gNodes : List (IRNode CoreOp)}
    (normed outIds : List ValueId) (nodes : List DagAneNode)
    (hSup : ∀ nd ∈ nodes, SupportedDagNode gNodes nd)
    (hCov : ∀ v ∈ outIds, v ∈ normed ∨ ∃ nd ∈ nodes, nd.outId = v) :
    dagNormFreeAux normed outIds nodes = true := by
  induction nodes generalizing normed with
  | nil =>
    unfold dagNormFreeAux
    simp only [List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq]
    intro v hv
    rcases hCov v hv with hMem | ⟨nd, hN, _⟩
    · exact hMem
    · cases hN
  | cons nd rest ih =>
    have hStep : dagNormFreeAux normed outIds (nd :: rest) =
        dagNormFreeAux (nd.outId :: normed) outIds rest := by
      rcases hSup nd List.mem_cons_self with
        ⟨_, _, _, rfl⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ |
        ⟨_, _, _, _, _, _, rfl, _⟩ <;> rfl
    rw [hStep]
    apply ih (nd.outId :: normed) (fun x hx => hSup x (List.mem_cons_of_mem _ hx))
    intro v hv
    rcases hCov v hv with hMem | ⟨nd', hMem', hEq⟩
    · exact Or.inl (List.mem_cons_of_mem _ hMem)
    · rcases List.mem_cons.mp hMem' with rfl | hRest
      · exact Or.inl (by subst hEq; exact List.mem_cons_self)
      · exact Or.inr ⟨nd', hRest, hEq⟩

private theorem multiCoreDagDesc_needsInputNeNorm_false_of_supported
    {isConstVid : ValueId → Prop}
    (g2 : SSAGraph CoreOp) (hCore : MultiCoreDagGraph g2)
    (hSup : SupportedCoreNodes isConstVid g2.nodes.toList) :
    (multiCoreDagDesc g2 hCore).needsInputNeNorm = false := by
  have hExt := extractMultiCoreDag_eq_some_desc hCore
  unfold extractMultiCoreDag? at hExt
  split at hExt
  · cases hExt
  · cases hIn : extractDagInputsLogical g2.inputs.toList with
    | none => simp [hIn] at hExt
    | some pIn =>
      rcases pIn with ⟨inps, inShapes⟩
      cases inps with
      | nil => simp [hIn] at hExt
      | cons in0 restInps =>
        cases inShapes with
        | nil => simp [hIn] at hExt
        | cons sh0 restShs =>
          simp only [hIn] at hExt
          cases hNds : extractCoreDagNodes true
              (dagInputLogicalShapeEnv (in0 :: restInps) (sh0 :: restShs)) [] []
              { in0Id := in0.id, in0Dims := in0.dims } (maxGraphValueId g2 + 1)
              g2.nodes.toList with
          | none => simp [hNds] at hExt
          | some rNds =>
            rcases rNds with ⟨cNodes, envF, cEnvF, aEnvF, _, nsF⟩
            simp only [hNds] at hExt
            split at hExt
            · cases hExt
            · obtain ⟨hAEmpty, hCSup, hCOut⟩ :=
                extractCoreDagNodes_supported hSup (fun _ _ h => by cases h) rfl hNds
              subst hAEmpty
              cases hOuts : resolveCoreOutputs
                  (dagInputLogicalShapeEnv (in0 :: restInps) (sh0 :: restShs)) envF []
                  cNodes nsF g2.outputs.toList with
              | none => simp [hOuts] at hExt
              | some rOuts =>
                rcases rOuts with ⟨copyNodes, outs, _⟩
                rw [hOuts] at hExt
                have hDescEq : MultiCoreDagDesc.mk (in0 :: restInps).toArray (sh0 :: restShs).toArray
                    (cNodes ++ copyNodes).toArray outs.toArray =
                    multiCoreDagDesc g2 hCore := Option.some.inj hExt
                rw [← hDescEq]
                obtain ⟨hCopyNil, _, hOutSpecs⟩ := resolveCoreOutputs_supported_emptyAlias hCSup hOuts
                subst hCopyNil
                unfold MultiCoreDagDesc.needsInputNeNorm dagNeedsInputNeNorm
                have hFree : dagNormFreeAux [] (outs.map (·.id)) cNodes = true := by
                  apply dagNormFreeAux_supported [] (outs.map (·.id)) cNodes hCSup
                  intro v hv
                  rw [List.mem_map] at hv
                  rcases hv with ⟨o, hoMem, rfl⟩
                  obtain ⟨hNone0, hSomeF⟩ := hOutSpecs o hoMem
                  exact Or.inr (hCOut o.id hNone0 hSomeF)
                simp [hFree]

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

private theorem evalReluNode_coreFp16QuantSem_any
    (envCore : Env CoreQuantScalar) (inVid outVid : ValueId) (sh : List Nat) (d : TensorDims)
    (hsh : logicalToDims? sh = some d) (name : String) (tv : TensorVal UInt16)
    (hIn : envCore inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = sh) :
    let yCore : TensorVal UInt16 := tensorToTensorValLogical sh d hsh
      (fun ch r col => neRelu (tensorValToTensorLogical d tv (hTvSh ▸ hsh) ch r col))
    let coreNd : IRNode CoreOp := {
      name := name
      op := .lut .relu
      inputs := #[inVid]
      outputs := #[(outVid, { shape := sh.toArray, dtype := .fp16 })]
    }
    evalNode coreFp16QuantSem envCore coreNd =
      some (Env.set envCore outVid (liftFp16Tensor yCore)) := by
  intro yCore coreNd
  have hComp : coreFp16EvalCompute (.lut .relu) [tv] [{ shape := sh.toArray, dtype := .fp16 }] = some [yCore] := by
    dsimp only [coreFp16EvalCompute]
    have hFp : (DType.fp16 != DType.fp16) = false := rfl
    rw [hFp]
    simp only [Bool.false_eq_true, ↓reduceIte, extractNeActOp?]
    split
    · rename_i actOp outD hAct hOut
      cases hAct
      have hD : outD = d := Option.some.inj (hOut.symm.trans hsh)
      subst hD
      simp only [hTvSh, ↓reduceDIte]
      rfl
    · rename_i hContra
      exact False.elim (hContra NeActOpDesc.relu d rfl hsh)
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

private theorem evalCoreBinaryVal_sub_exists
    (lhs rhs : TensorVal UInt16) (outSh : List Nat) (outD lhsD rhsD : TensorDims)
    (hOutD : logicalToDims? outSh = some outD)
    (hAlignL : alignToLogical? lhs.shape outSh = some lhsD)
    (hAlignR : alignToLogical? rhs.shape outSh = some rhsD)
    (hRank : max lhs.shape.length rhs.shape.length = outSh.length)
    (hBc : bcastCompatible lhsD rhsD outD = true) :
    ∃ y : TensorVal UInt16,
      evalCoreBinaryVal .sub lhs rhs { shape := outSh.toArray, dtype := .fp16 } = some [y] ∧
      y.shape = outSh ∧
      ∀ idx, isF16NaN (y.data idx) = false := by
  have hLPos := alignToLogical_pos hAlignL
  have hRPos := alignToLogical_pos hAlignR
  obtain ⟨hOutBcast, hBxL, hBxR⟩ := bcastCompatible_props hLPos hRPos hBc
  have hProdL := shapeProd_of_alignToLogical hAlignL
  have hProdR := shapeProd_of_alignToLogical hAlignR
  have hRankB : (max lhs.shape.length rhs.shape.length != outSh.length) = false := by
    simp [hRank]
  let outT : Tensor UInt16 outD := fun ch r col =>
    peF16Binary .sub
      ((tensorValToTensorAligned lhsD lhs hProdL).bget hBxL ch r col)
      ((tensorValToTensorAligned rhsD rhs hProdR).bget hBxR ch r col)
  let y : TensorVal UInt16 := tensorToTensorValLogical outSh outD hOutD outT
  refine ⟨y, ?_, rfl, fun idx => isF16NaN_peF16Binary .sub _ _⟩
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
    rfl

private theorem evalSubNode_coreFp16QuantSem
    (envCore : Env CoreQuantScalar) (lhsVid rhsVid outVid : ValueId)
    (outSh : List Nat) (name : String) (tvL tvR y : TensorVal UInt16)
    (hL : envCore lhsVid = some (liftFp16Tensor tvL))
    (hR : envCore rhsVid = some (liftFp16Tensor tvR))
    (hEval : evalCoreBinaryVal .sub tvL tvR { shape := outSh.toArray, dtype := .fp16 } = some [y])
    (hYSh : y.shape = outSh) :
    let coreNd : IRNode CoreOp := {
      name := name
      op := .elemBinary .sub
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
      (∀ nd ∈ initNodes, nd.op ≠ .elemBinary .sub) ∧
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
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hM
      · intro h; cases h
      · exact hNoSubRest x hM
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

private theorem lowerOnnxNodes_sim
    (nodes : List OnnxNode)
    (nextVid nextVid' : Nat) (mp mp' : OnnxLowerMap)
    (acc coreNodes : List (IRNode CoreOp))
    (envOnnx : OnnxValEnv) (envCore : Env CoreQuantScalar)
    (hLower : lowerOnnxNodes nextVid mp nodes acc = .ok (nextVid', mp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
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
      (∀ coreNd ∈ newNodes, coreNd.op = .elemBinary .sub →
        ∀ x z out outTy, coreNd.inputs = #[x, z] → coreNd.outputs = #[(out, outTy)] →
        OnnxCoreVidEq mp' envOnnx' envCore' x →
        OnnxCoreVidEq mp' envOnnx' envCore' z →
        OnnxCoreVidEq mp' envOnnx' envCore' out) := by
  induction nodes generalizing nextVid mp acc envOnnx envCore with
  | nil =>
    unfold lowerOnnxNodes at hLower
    cases hLower
    refine ⟨envOnnx, envCore, [], by simp, rfl, rfl, hRel, id,
      fun _ _ => rfl, fun _ _ _ _ h => ⟨h, rfl⟩, fun _ _ h => h, fun _ hm => by cases hm⟩
  | cons nd rest ih =>
    unfold lowerOnnxNodes at hLower
    obtain ⟨⟨nv1, mp1, coreNd⟩, hStep, hTail⟩ := except_bind_ok hLower
    have hStepUnf := hStep
    unfold lowerOnnxNode at hStepUnf
    obtain ⟨hDomOk, hS1⟩ := except_ite_throw_ok hStepUnf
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
          obtain ⟨hInLt, tvInO, tvInC, hOnnxIn, hCoreIn, hTvOSh, hTvCSh, hDimsFn⟩ :=
            hRel.2.1 nd.inputs[0]! inVid inShape inIsC hLu
          have hDimsSome : (logicalToDims? inShape).isSome = true := hDimsFn hInNotC
          obtain ⟨dIn, hDIn⟩ := Option.isSome_iff_exists.mp hDimsSome
          let outName := nd.outputs[0]!
          let yOnnx : TensorVal UInt16 := {
            shape := tvInO.shape
            data := fun idx => onnxFp16Relu (tvInO.data idx)
          }
          let yCore : TensorVal UInt16 := tensorToTensorValLogical inShape dIn hDIn
            (fun ch r col => neRelu (tensorValToTensorLogical dIn tvInC (hTvCSh ▸ hDIn) ch r col))
          have hEvalNd : evalOnnxNode envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) := by
            unfold evalOnnxNode
            simp only [bind, Except.bind, hDomOk, hOp, hReluStr,
              hArity, hAttrs, hOutNonEmpty]
            have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
              rw [← hRel.1 outName]
              exact hNotDup
            simp only [outName, hNotDupOnnx, Bool.false_eq_true, ↓reduceIte, hOnnxIn,
              pure, Except.pure]
            rfl
          let envCore1 := Env.set envCore nextVid (liftFp16Tensor yCore)
          let coreNdDef : IRNode CoreOp := {
            name := if nd.name.isEmpty then outName else nd.name
            op := .lut .relu
            inputs := #[inVid]
            outputs := #[(nextVid, { shape := inShape.toArray, dtype := .fp16 })]
          }
          have hEvalCoreNd : evalNode coreFp16QuantSem envCore coreNdDef = some envCore1 :=
            evalReluNode_coreFp16QuantSem_any envCore inVid nextVid inShape dIn hDIn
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
            hNNRest, hCorePres, hMapPres, hVidPres, hSubRest⟩ :=
            ih (nextVid + 1) mp1Def (coreNdDef :: acc) envOnnx1 envCore1 hTail hRel1
          have hOutNeOfMem : ∀ nm vid sh isC, lookupLowerMap mp nm = some (vid, sh, isC) → (outName == nm) = false := by
            intro nm vid sh isC hM
            cases hEq : (outName == nm) with
            | false => rfl
            | true =>
              have hNmEq : outName = nm := beq_iff_eq.mp hEq
              have hND : (lookupLowerMap mp outName).isSome = false := hNotDup
              rw [hNmEq, hM] at hND; simp at hND
          refine ⟨envOnnx', envCore', coreNdDef :: restNew, ?_, ?_, ?_, hRel', ?_, ?_, ?_, ?_, ?_⟩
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
              have hEqRelu : (fun ch r col => neRelu (tensorValToTensorLogical dIn tvInC (hTvCSh ▸ hDIn) ch r col)) =
                  tensorValToTensorLogical dIn yOnnx (hTvOSh ▸ hDIn) := by
                funext ch r col
                dsimp only [tensorValToTensorLogical, yOnnx]
                subst hOEq; subst hCEq
                exact (onnxFp16Relu_eq_neRelu _ (hInNonNaN _)).symm
              dsimp only [yCore]
              rw [hEqRelu]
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
              · dsimp only [yOnnx]; exact isF16NaN_onnxFp16Relu _ (hNNInO idx)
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
          · intro cNd hcNd hOpSub x z out outTy hInEq hOutEq hX hZ
            rcases List.mem_cons.mp hcNd with rfl | hRestMem
            · cases hOpSub
            · exact hSubRest cNd hRestMem hOpSub x z out outTy hInEq hOutEq hX hZ
      · -- Case 2: `"Sub"`
        rename_i hSubStr
        obtain ⟨hArity, hS2⟩ := except_ite_throw_ok hS1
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
                      evalCoreBinaryVal_sub_exists tvLO tvRO outShape outD lhsD rhsD hOutD
                        (hShLO.symm ▸ hLhsD) (hShRO.symm ▸ hRhsD)
                        (by rw [hShLO, hShRO]; exact hRankEq) hBcTrue
                    obtain ⟨yCore, hEvalBinC, hYCoreSh, _⟩ :=
                      evalCoreBinaryVal_sub_exists tvLC tvRC outShape outD lhsD rhsD hOutD
                        (hShLC.symm ▸ hLhsD) (hShRC.symm ▸ hRhsD)
                        (by rw [hShLC, hShRC]; exact hRankEq) hBcTrue
                    let outName := nd.outputs[0]!
                    have hEvalNd : evalOnnxNode envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) := by
                      unfold evalOnnxNode
                      simp only [bind, Except.bind, hDomOk, hOp, hSubStr,
                        hArity, hAttrs, hOutNonEmpty]
                      have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
                        rw [← hRel.1 outName]
                        exact hNotDup
                      have hBcastO : onnxBroadcastShape? tvLO.shape tvRO.shape = some outShape := by
                        rw [hShLO, hShRO]; exact hBcast
                      simp only [outName, hNotDupOnnx, Bool.false_eq_true, ↓reduceIte,
                        hOnnxL, hOnnxR, hBcastO, hEvalBinO, pure, Except.pure]
                    let envCore1 := Env.set envCore nextVid (liftFp16Tensor yCore)
                    let coreNdDef : IRNode CoreOp := {
                      name := if nd.name.isEmpty then outName else nd.name
                      op := .elemBinary .sub
                      inputs := #[lhsVid, rhsVid]
                      outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
                    }
                    have hEvalCoreNd : evalNode coreFp16QuantSem envCore coreNdDef = some envCore1 :=
                      evalSubNode_coreFp16QuantSem envCore lhsVid rhsVid nextVid outShape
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
                      hNNRest, hCorePres, hMapPres, hVidPres, hSubRest⟩ :=
                      ih (nextVid + 1) mp1Def (coreNdDef :: acc) envOnnx1 envCore1 hTail hRel1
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
                    refine ⟨envOnnx', envCore', coreNdDef :: restNew, ?_, ?_, ?_, hRel', ?_, ?_, ?_, ?_, ?_⟩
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
                    · intro cNd hcNd hOpSub x z out outTy hInEq hOutEq hX hZ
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
                      · exact hSubRest cNd hRestMem hOpSub x z out outTy hInEq hOutEq hX hZ
      · -- Case 3: `"Conv"`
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
                  pure (nextVid + 1, (nd.outputs[0]!, nextVid, rc.outShape, false) :: mp, mkConvNode bInfo? rc) :
                  Except String (Nat × OnnxLowerMap × IRNode CoreOp)) =
                  .ok (nv1, mp1, coreNd) ∧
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
            dsimp only at hTail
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
            have hEvalNd : evalOnnxNode envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) := by
              unfold evalOnnxNode
              simp only [bind, Except.bind, hDomOk, hOp, hConvStr, hArity, hOutNonEmpty]
              have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
                rw [← hRel.1 outName]
                exact hNotDup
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
              hNNRest, hCorePres, hMapPres, hVidPres, hSubRest⟩ :=
              ih (nextVid + 1) mp1Def (coreNdDef :: acc) envOnnx1 envCore1 hTail hRel1
            have hOutNeOfMem : ∀ nm vid sh isC, lookupLowerMap mp nm = some (vid, sh, isC) → (outName == nm) = false := by
              intro nm vid sh isC hM
              cases hEq : (outName == nm) with
              | false => rfl
              | true =>
                have hNmEq : outName = nm := beq_iff_eq.mp hEq
                have hND : (lookupLowerMap mp outName).isSome = false := hNotDup
                rw [hNmEq, hM] at hND; simp at hND
            refine ⟨envOnnx', envCore', coreNdDef :: restNew, ?_, ?_, ?_, hRel', ?_, ?_, ?_, ?_, ?_⟩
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
            · intro cNd hcNd hOpSub x z out outTy hInEq hOutEq hX hZ
              rcases List.mem_cons.mp hcNd with rfl | hRestMem
              · cases hOpSub
              · exact hSubRest cNd hRestMem hOpSub x z out outTy hInEq hOutEq hX hZ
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
  have hG0Sup : SupportedCoreNodes isConstVid g0Def.nodes.toList := by
    simpa [g0Def] using lowerOnnxNodes_supported hInitAccSup hMapInit
      (fun v hv hC => by rw [hResInitNext] at hv; exact Nat.not_lt.mpr hv hC.2)
      hNodesLower
  have hBit0 : GraphBitExactConvActs g0Def := by
    intro idx hidx neAct _ _ _ _ _ _ _ _ _ hOp _ _ _ _
    have hMem : g0Def.nodes[idx] ∈ g0Def.nodes.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hidx)
    rcases hG0Sup _ hMem with hRelu | ⟨hSub, _⟩ | ⟨_, hC, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hConv⟩
    · rw [hRelu] at hOp; cases hOp; rfl
    · rw [hSub] at hOp; cases hOp
    · rw [hC] at hOp; cases hOp
    · rw [hConv] at hOp; cases hOp
  let g1 : SSAGraph CoreOp := (fuseConvActCore g0Def).1
  have hwf1 : WellFormed g1 := wellFormed_fuseConvActCore g0Def hwf0
  obtain ⟨hG1Sup, hG1Sub, hG1In, hG1Out⟩ := fuseConvActCore_preserves_sup_sub g0Def hG0Sup
  have hDceSublist : ∀ nd ∈ (dce g1).nodes.toList, nd ∈ g1.nodes.toList := fun nd hMem =>
    dceNodes_sublist g1.nodes.toList g1.outputs.toList nd (by simpa [dce] using hMem)
  have hDceSup : SupportedCoreNodes isConstVid (dce g1).nodes.toList := fun nd hMem =>
    hG1Sup nd (hDceSublist nd hMem)
  let g2 : SSAGraph CoreOp := viewSimplify (dce g1) compileOnnxViewFuel
  have hG2EqDce : g2 = dce (dce g1) := viewSimplify_eq_dce_of_supported (dce g1) compileOnnxViewFuel hDceSup
  have hG2Sublist1 : ∀ nd ∈ g2.nodes.toList, nd ∈ g1.nodes.toList := by
    rw [hG2EqDce]
    exact fun nd hMem => hDceSublist nd (dceNodes_sublist (dce g1).nodes.toList (dce g1).outputs.toList nd (by simpa [dce] using hMem))
  have hG2SubSublist : ∀ nd ∈ g2.nodes.toList, nd.op = .elemBinary .sub → nd ∈ g0Def.nodes.toList :=
    fun nd hMem hOp => hG1Sub nd (hG2Sublist1 nd hMem) hOp
  have hG2Sup : SupportedCoreNodes isConstVid g2.nodes.toList := fun nd hMem => hG1Sup nd (hG2Sublist1 nd hMem)
  have hG2In : g2.inputs = g0Def.inputs := by rw [hG2EqDce]; exact hG1In
  have hG2Out : g2.outputs = g0Def.outputs := by rw [hG2EqDce]; exact hG1Out
  have hCore : MultiCoreDagGraph g2 := lowerCoreToAne_strict_multiCoreDag g2 _ aneProg hLowerAne
  obtain ⟨hDag, _, _, _, _⟩ := lowerCoreToAne_multi_sound g2 _ aneProg hCore hLowerAne
  have hCoreNoNeNorm : (multiCoreDagDesc g2 hCore).needsInputNeNorm = false :=
    multiCoreDagDesc_needsInputNeNorm_false_of_supported g2 hCore hG2Sup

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

  obtain ⟨envOnnxFinal, envCoreFinal, newNodes, hNodesEq, hEvalOnnxNodes, hEvalCoreNodes, hRelFinal,
    hNNNodes, _, _, hVidPres, hSubPres⟩ :=
    lowerOnnxNodes_sim model.graph.nodes.toList resInit.1 nvF resInit.2.1 mpF resInit.2.2 coreNodes
      (buildOnnxInitEnv initSpecs.toList envOnnx0) envCore1Q hNodesLower hRel1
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
        hG2Sup hG2SubSublist hLowerAne hNoNe
        (fun inp hInp => by
          rw [hG2In, hG0InList, List.mem_map] at hInp
          rcases hInp with ⟨p, hpMem, rfl⟩
          have hpLt : p.2 < inSpecs.toList.length := by
            have := List.mem_zipIdx hpMem
            omega
          have hLtInit : 0 + p.2 < resInit.1 := by
            rw [hResInitNext, hResInNext]; omega
          exact hVidPres (0 + p.2) hLtInit (hEq1 (0 + p.2) hLtInit))
        (fun nd hNdMem hOpSub x z out outTy hInEq hOutEq hX hZ => by
          have hMemSplit : nd ∈ initNodes ++ newNodes := by
            simpa [g0Def, hCoreNodesSplit] using hNdMem
          rcases List.mem_append.mp hMemSplit with hInInit | hInNew
          · exact absurd hOpSub (hNoSubInit nd hInInit)
          · exact hSubPres nd hInNew hOpSub x z out outTy hInEq hOutEq hX hZ)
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
    have hEnvNeNormCond :
        (((multiCoreDagDesc g2 hCore).needsInputNeNorm || chainNeedsInputNeNorm vc.part) = true →
          EnvNeNorm env0) := by
      intro hFlag
      rw [hCoreNoNeNorm, Bool.false_or] at hFlag
      exact hEnv0NeNorm (hNeNorm (by simpa [unifiedChainRequiresNeNormInputs, hKind] using hFlag))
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
    have hDagVc : MultiDagAneProgram vc.prog := hVcProg.symm ▸ hDag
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
        (fun hC => by rw [hCoreNoNeNorm] at hC; cases hC)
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
