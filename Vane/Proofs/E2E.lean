module

public import Vane.Spec.FrozenE2E
import Vane.Proofs.CoreIR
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
1. `lowerOnnxToCore_sound`: ONNX graph semantics (`evalOnnxGraph`) agrees with CoreIR semantics
   (`evalCoreFp16Outputs`) on every non-NaN valid input, and every lowered node is `CoreOp.lut .relu`
   so `aneProgHasNeNormOp` is `true` (hence `unifiedChainRequiresNonNaNInputs chain = true`).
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
-- 3. All-`Relu` CoreIR Invariant → `aneProgHasNeNormOp = true`
-- ============================================================================

private def AllReluNodes (nodes : List (IRNode CoreOp)) : Prop :=
  ∀ nd ∈ nodes, nd.op = CoreOp.lut .relu

private theorem lowerOnnxNode_op {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nd : OnnxNode} {coreNd : IRNode CoreOp}
    (h : lowerOnnxNode nextVid mp nd = .ok (nextVid', mp', coreNd)) :
    coreNd.op = CoreOp.lut .relu := by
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
        simp only [hLu, pure, Except.pure] at h5
        cases h5; rfl
    · cases h1

private theorem lowerOnnxNodes_allRelu {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nodes : List OnnxNode} {acc coreNodes : List (IRNode CoreOp)}
    (hAcc : AllReluNodes acc)
    (h : lowerOnnxNodes nextVid mp nodes acc = .ok (nextVid', mp', coreNodes)) :
    AllReluNodes coreNodes := by
  induction nodes generalizing nextVid mp acc with
  | nil =>
    unfold lowerOnnxNodes at h
    cases h
    intro nd hMem
    exact hAcc nd (List.mem_reverse.mp hMem)
  | cons nd rest ih =>
    unfold lowerOnnxNodes at h
    obtain ⟨⟨nv1, mp1, coreNd⟩, hStep, hTail⟩ := except_bind_ok h
    apply ih (acc := coreNd :: acc) _ hTail
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact lowerOnnxNode_op hStep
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

private theorem viewSimplify_eq_dce_of_allRelu (g : SSAGraph CoreOp) (fuel : Nat)
    (hRelu : AllReluNodes g.nodes.toList) :
    viewSimplify g fuel = dce g := by
  have hNoRule : ∀ r ∈ viewSimplifyRules (Op := CoreOp), r.apply g = none := by
    intro r hr
    simp only [viewSimplifyRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · unfold ruleTransposeId; dsimp only
      exact findFirstNodeMatch_none_of_all _ 0 g.nodes.toList fun _ nd hmem => by
        rw [hRelu nd hmem]; rfl
    · unfold ruleTransposeCompose; dsimp only
      exact findFirstNodeMatch_none_of_all _ 0 g.nodes.toList fun _ nd hmem => by
        rw [hRelu nd hmem]; rfl
    · unfold ruleReshapeId; dsimp only
      exact findFirstNodeMatch_none_of_all _ 0 g.nodes.toList fun _ nd hmem => by
        rw [hRelu nd hmem]; rfl
    · unfold ruleReshapeCompose; dsimp only
      exact findFirstNodeMatch_none_of_all _ 0 g.nodes.toList fun _ nd hmem => by
        rw [hRelu nd hmem]; rfl
    · unfold ruleSliceId; dsimp only
      exact findFirstNodeMatch_none_of_all _ 0 g.nodes.toList fun _ nd hmem => by
        rw [hRelu nd hmem]; rfl
  have hStepNone : applyFirstRule viewSimplifyRules g = none :=
    applyFirstRule_none_of_all viewSimplifyRules g hNoRule
  have hApp : ∀ k, applyRewrites k viewSimplifyRules g = g := fun k => by
    cases k with
    | zero => rfl
    | succ k' => unfold applyRewrites; rw [hStepNone]
  unfold viewSimplify
  dsimp only
  rw [hApp]

private theorem extractCoreDagNode_of_relu
    {allowLogical : Bool} {env env' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {ns ns' : ValueId}
    {nd : IRNode CoreOp} {cNodes : List DagAneNode}
    (hOp : nd.op = CoreOp.lut .relu)
    (h : extractCoreDagNode allowLogical env cEnv aEnv mat ns nd =
      some (cNodes, env', cEnv', aEnv', mat', ns')) :
    aEnv' = aEnv ∧
    ∃ inId outId outLog outD,
      cNodes = [DagAneNode.unary inId outId outD (.neAct .relu)] ∧
      env' = (outId, outLog, outD) :: env := by
  unfold extractCoreDagNode at h
  cases hOut : nd.outputs.toList with
  | nil => rw [hOut] at h; cases h
  | cons o outs =>
    cases outs with
    | cons _ _ => rw [hOut] at h; cases h
    | nil =>
      rcases o with ⟨outId, outTy⟩
      rw [hOut] at h; dsimp only at h
      cases hDup : ((lookupLogicalShape env outId).isSome || (lookupCoreConst cEnv outId).isSome ||
          (lookupCoreQuant mat.qEnv outId).isSome) with
      | true => rw [hDup] at h; cases h
      | false =>
        rw [hDup, hOp] at h; dsimp only at h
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
                    exact ⟨rfl, resolveAlias aEnv inId, outId, outTy.shape.toList, outD, rfl, rfl⟩

private theorem extractCoreDagNodes_allRelu
    {allowLogical : Bool} {env envF : CoreShapeEnv} {cEnv cEnvF : CoreConstEnv}
    {aEnv aEnvF : CoreAliasEnv} {mat matF : CoreMatState} {ns nsF : ValueId}
    {nodes : List (IRNode CoreOp)} {cNodes : List DagAneNode}
    (hRelu : AllReluNodes nodes)
    (h : extractCoreDagNodes allowLogical env cEnv aEnv mat ns nodes =
      some (cNodes, envF, cEnvF, aEnvF, matF, nsF)) :
    aEnvF = aEnv ∧
    (∀ dNd ∈ cNodes, ∃ inId outId d, dNd = DagAneNode.unary inId outId d (.neAct .relu)) ∧
    (∀ v, (lookupLogicalShape env v).isNone = true →
      (lookupLogicalShape envF v).isSome = true →
      ∃ dNd ∈ cNodes, dNd.outId = v) := by
  induction nodes generalizing env cEnv aEnv mat ns cNodes with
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
    cases h1 : extractCoreDagNode allowLogical env cEnv aEnv mat ns nd with
    | none => simp [h1] at h
    | some r1 =>
      rcases r1 with ⟨c1, env1, cEnv1, aEnv1, mat1, ns1⟩
      simp only [h1] at h
      cases h2 : extractCoreDagNodes allowLogical env1 cEnv1 aEnv1 mat1 ns1 rest with
      | none => simp [h2] at h
      | some r2 =>
        rcases r2 with ⟨cRest, envF', cEnvF', aEnvF', matF', nsF'⟩
        simp only [h2] at h
        cases h
        obtain ⟨hA1, inId, outId, outLog, outD, rfl, rfl⟩ :=
          extractCoreDagNode_of_relu (hRelu nd List.mem_cons_self) h1
        obtain ⟨hA2, hReluRest, hOutRest⟩ :=
          ih (fun x hx => hRelu x (List.mem_cons_of_mem _ hx)) h2
        refine ⟨hA2.trans hA1, fun x hx => ?_, fun v hNone hSome => ?_⟩
        · rcases List.mem_append.mp hx with hL | hR
          · simp only [List.mem_singleton] at hL; subst hL
            exact ⟨inId, outId, outD, rfl⟩
          · exact hReluRest x hR
        · by_cases hEq : outId = v
          · subst hEq
            exact ⟨DagAneNode.unary inId outId outD (.neAct .relu), by simp, rfl⟩
          · have hNone1 : (lookupLogicalShape ((outId, outLog, outD) :: env) v).isNone = true := by
              unfold lookupLogicalShape
              have hNe : (outId == v) = false := beq_false_of_ne hEq
              rw [hNe]; exact hNone
            obtain ⟨dNd, hMem, hId⟩ := hOutRest v hNone1 hSome
            exact ⟨dNd, List.mem_append_right _ hMem, hId⟩

private theorem resolveCoreOutputs_allRelu_emptyAlias
    {env0 envFinal : CoreShapeEnv} {cNodes : List DagAneNode}
    {nextId nextId' : ValueId} {outVids : List ValueId}
    {copyNodes : List DagAneNode} {outs : List DagAneOutput}
    (hRelu : ∀ dNd ∈ cNodes, ∃ inId outId d, dNd = DagAneNode.unary inId outId d (.neAct .relu))
    (h : resolveCoreOutputs env0 envFinal [] cNodes nextId outVids = some (copyNodes, outs, nextId')) :
    copyNodes = [] ∧
    ∀ o ∈ outs, (lookupLogicalShape env0 o.id).isNone = true ∧ (lookupLogicalShape envFinal o.id).isSome = true := by
  have hNotOv : ∀ v, isOversizedTransposeProducer cNodes v = false := by
    intro v
    unfold isOversizedTransposeProducer
    rw [List.any_eq_false]
    intro nd hMem
    obtain ⟨_, _, _, rfl⟩ := hRelu nd hMem
    simp
  have hAliasNil : ∀ v, resolveAlias [] v = v := fun _ => rfl
  induction outVids generalizing nextId copyNodes outs with
  | nil =>
    unfold resolveCoreOutputs at h; cases h
    exact ⟨rfl, fun _ hm => by cases hm⟩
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
          obtain ⟨hCT, hOT⟩ := ih hTail
          refine ⟨hCT, fun o ho => ?_⟩
          rcases List.mem_cons.mp ho with rfl | hMem
          · refine ⟨?_, by simp [hAliasNil, hLu]⟩
            cases h0 : lookupLogicalShape env0 (resolveAlias [] outId) with
            | none => rfl
            | some _ => rw [h0] at hNotIn0; simp at hNotIn0
          · exact hOT o hMem

private theorem aneProgHasNeNormOp_of_allRelu
    (g2 : SSAGraph CoreOp) (opts : LayoutSelectOptions) (aneProg : AneProgram)
    (hRelu : AllReluNodes g2.nodes.toList)
    (hLower : lowerCoreToAne g2 opts = .ok aneProg) :
    aneProgHasNeNormOp aneProg = true := by
  have hVal := lowerCoreToAne_validated g2 opts aneProg hLower
  unfold validateCoreToAne at hVal
  cases hCoreExt : extractMultiCoreDag? g2 with
  | none => rw [hCoreExt] at hVal; cases hVal
  | some cdesc =>
    rw [hCoreExt] at hVal
    cases hAneExt : extractMultiDagAne? aneProg with
    | none => rw [hAneExt] at hVal; cases hVal
    | some adesc =>
      rw [hAneExt] at hVal
      have hNodesPos : 0 < aneProg.graph.nodes.size := by
        unfold extractMultiDagAne? at hAneExt
        split at hAneExt
        · cases hAneExt
        · rename_i hCond
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hCond
          omega
      -- Every node in `cdesc.nodes` is `.unary _ _ _ (.neAct .relu)`.
      have hCoreAllRelu : ∀ dNd ∈ cdesc.nodes.toList,
          ∃ inId outId d, dNd = DagAneNode.unary inId outId d (.neAct .relu) := by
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
                  rcases rNds with ⟨cNodes, envF, _, aEnvF, _, nsF⟩
                  simp only [hNds] at hCoreExt
                  split at hCoreExt
                  · cases hCoreExt
                  · obtain ⟨hAEmpty, hCRelu, _⟩ := extractCoreDagNodes_allRelu hRelu hNds
                    subst hAEmpty
                    cases hOuts : resolveCoreOutputs
                        (dagInputLogicalShapeEnv (in0 :: restInps) (sh0 :: restShs)) envF []
                        cNodes nsF g2.outputs.toList with
                    | none => simp [hOuts] at hCoreExt
                    | some rOuts =>
                      rcases rOuts with ⟨copyNodes, outs, _⟩
                      simp only [hOuts] at hCoreExt
                      cases hCoreExt
                      obtain ⟨hCopyNil, _⟩ := resolveCoreOutputs_allRelu_emptyAlias hCRelu hOuts
                      subst hCopyNil
                      simpa using hCRelu
      have hAneNodesNonEmpty : adesc.nodes.toList ≠ [] := by
        obtain ⟨_, fullDNodes, _, _, _, hFullNds, _, _, hFullNdsArr, _⟩ :=
          extractMultiDagAne_components hAneExt
        have hLen := (extractDagNodes_getElem hFullNds).1
        intro hEmpty
        have h0 : adesc.nodes.size = 0 := by rw [← Array.length_toList, hEmpty]; rfl
        rw [hFullNdsArr, List.size_toArray, hLen, Array.length_toList] at h0
        omega
      cases hAN : adesc.nodes.toList with
      | nil => exact absurd hAN hAneNodesNonEmpty
      | cons aNd0 aRest =>
        have hMatch0 : ∃ inId outId d, aNd0 = DagAneNode.unary inId outId d (.neAct .relu) := by
          dsimp only at hVal
          cases hNeed : (!cdesc.needsInputNeNorm && adesc.needsInputNeNorm) with
          | true => rw [hNeed] at hVal; cases hVal
          | false =>
            rw [hNeed] at hVal
            simp only [Bool.false_eq_true, ↓reduceIte] at hVal
            obtain ⟨rel0, _, hVal2⟩ := except_bind_ok hVal
            obtain ⟨relF, hMN, _⟩ := except_bind_ok hVal2
            rw [hAN] at hMN
            unfold validateDagNodes at hMN
            obtain ⟨cOutIds, hFind, _⟩ := except_bind_ok hMN
            have hFilterNil : ∀ p : DagAneNode → Bool,
                (∀ inId outId d, p (DagAneNode.unary inId outId d (.neAct .relu)) = false) →
                cdesc.nodes.toList.filter p = [] := fun p hp =>
              List.filter_eq_nil_iff.mpr fun cNd hc => by
                obtain ⟨i1, i2, d1, rfl⟩ := hCoreAllRelu cNd hc
                simp [hp i1 i2 d1]
            unfold findMatchingCoreNodes at hFind
            cases aNd0 with
            | unary aIn aOut aD aOp =>
              dsimp only at hFind
              split at hFind
              · cases hFind
              · rename_i hNotEmpty
                have hFilterNE : cdesc.nodes.toList.filter
                    (matchesCoreUnary (closeIdentitySlices cdesc.nodes.toList rel0) aIn aD aOp) ≠ [] := by
                  intro hNil; simp [hNil] at hNotEmpty
                obtain ⟨cNd, hMemFilt⟩ := List.exists_mem_of_ne_nil _ hFilterNE
                obtain ⟨hMemC, hPred⟩ := List.mem_filter.mp hMemFilt
                obtain ⟨cIn, cOut, cD, rfl⟩ := hCoreAllRelu cNd hMemC
                unfold matchesCoreUnary at hPred
                simp only [Bool.and_eq_true] at hPred
                have hOpEq : DagNodeOp.neAct NeActOpDesc.relu = aOp := by
                  have hB := hPred.2
                  cases aOp with
                  | neAct act =>
                    cases act <;> first | rfl | (cases hB)
                  | _ => cases hB
                rw [← hOpEq]
                exact ⟨aIn, aOut, aD, rfl⟩
            | binary _ _ _ _ _ _ _ _ =>
              dsimp only at hFind
              split at hFind
              · cases hFind
              · rw [hFilterNil _ (fun _ _ _ => rfl)] at hFind; cases hFind
            | _ =>
              dsimp only at hFind
              rw [hFilterNil _ (fun _ _ _ => rfl)] at hFind
              cases hFind
        obtain ⟨_, _, _, hNd0Eq⟩ := hMatch0
        obtain ⟨fullInps, fullDNodes, _, _, _, hFullNds, _, _, hFullNdsArr, _⟩ :=
          extractMultiDagAne_components hAneExt
        have hNodesList : ∃ nd0 restN, aneProg.graph.nodes.toList = nd0 :: restN := by
          cases hL : aneProg.graph.nodes.toList with
          | nil =>
            have : aneProg.graph.nodes.size = 0 := by rw [← Array.length_toList, hL]; rfl
            omega
          | cons nd0 restN => exact ⟨nd0, restN, rfl⟩
        rcases hNodesList with ⟨nd0, restN, hNdList⟩
        rw [hNdList] at hFullNds
        unfold extractDagNodes at hFullNds
        cases hEx0 : extractDagNode (dagInputShapeEnv fullInps) nd0 with
        | none => rw [hEx0] at hFullNds; cases hFullNds
        | some p0 =>
          rcases p0 with ⟨d0, s1⟩
          rw [hEx0] at hFullNds; dsimp only at hFullNds
          cases hExRest : extractDagNodes s1 restN with
          | none => rw [hExRest] at hFullNds; cases hFullNds
          | some pRest =>
            rw [hExRest] at hFullNds; cases hFullNds
            have hD0Eq : d0 = aNd0 := by
              have hA := congrArg Array.toList hFullNdsArr
              rw [hAN] at hA
              cases hA; rfl
            rw [hD0Eq, hNd0Eq] at hEx0
            have hNotPe : ∀ peOp tp, nd0.op ≠ AneOp.pe peOp tp := by
              intro peOp tp hOp
              unfold extractDagNode at hEx0
              cases hO : nd0.outputs.toList with
              | nil => rw [hO] at hEx0; cases hEx0
              | cons o os =>
                cases os with
                | cons _ _ => rw [hO] at hEx0; cases hEx0
                | nil =>
                  rcases o with ⟨outId, outTy⟩
                  rw [hO] at hEx0; dsimp only at hEx0
                  cases hDt : (outTy.dtype != DType.fp16) with
                  | true => rw [hDt] at hEx0; cases hEx0
                  | false =>
                    rw [hDt] at hEx0
                    cases hSeen : (lookupShape (dagInputShapeEnv fullInps) outId).isSome with
                    | true => rw [hSeen] at hEx0; cases hEx0
                    | false =>
                      rw [hSeen] at hEx0
                      cases hP4 : parseDims4D? outTy.shape with
                      | none => rw [hP4] at hEx0; cases hEx0
                      | some outDims =>
                        rw [hP4, hOp] at hEx0; dsimp only at hEx0
                        cases peOp with
                        | unary uOp =>
                          cases hI : nd0.inputs.toList with
                          | nil => rw [hI] at hEx0; cases hEx0
                          | cons a as =>
                            cases as with
                            | cons _ _ => rw [hI] at hEx0; cases hEx0
                            | nil =>
                              rw [hI] at hEx0; dsimp only at hEx0
                              cases hLu : lookupShape (dagInputShapeEnv fullInps) a with
                              | none => rw [hLu] at hEx0; cases hEx0
                              | some inDims =>
                                rw [hLu] at hEx0; dsimp only at hEx0
                                cases hNe : (inDims != outDims) with
                                | true => rw [hNe] at hEx0; cases hEx0
                                | false =>
                                  rw [hNe] at hEx0
                                  cases uOp with
                                  | abs => cases hEx0
                                  | square => cases hEx0
                                  | chain inSc bi sc =>
                                    by_cases hc : (inSc.isSome || bi.isSome || sc.isSome) = true <;>
                                      simp [hc] at hEx0
                                  | binary _ _ _ _ => cases hEx0
                        | binary bOp rev =>
                          cases hI : nd0.inputs.toList with
                          | nil => rw [hI] at hEx0; cases hEx0
                          | cons a as =>
                            cases as with
                            | nil => rw [hI] at hEx0; cases hEx0
                            | cons b bs =>
                              cases bs with
                              | cons _ _ => rw [hI] at hEx0; cases hEx0
                              | nil =>
                                rw [hI] at hEx0; dsimp only at hEx0
                                cases hLuA : lookupShape (dagInputShapeEnv fullInps) a with
                                | none => rw [hLuA] at hEx0; cases hEx0
                                | some xDims =>
                                  cases hLuB : lookupShape (dagInputShapeEnv fullInps) b with
                                  | none => rw [hLuA, hLuB] at hEx0; cases hEx0
                                  | some zDims =>
                                    rw [hLuA, hLuB] at hEx0; dsimp only at hEx0
                                    cases hBc : bcastCompatible xDims zDims outDims <;> simp [hBc] at hEx0
                        | pool op kh kw sh sw pad excl =>
                          cases hI : nd0.inputs.toList with
                          | nil => rw [hI] at hEx0; cases hEx0
                          | cons a as =>
                            cases as with
                            | cons _ _ => rw [hI] at hEx0; cases hEx0
                            | nil =>
                              rw [hI] at hEx0; dsimp only at hEx0
                              cases hLu : lookupShape (dagInputShapeEnv fullInps) a with
                              | none => rw [hLu] at hEx0; cases hEx0
                              | some inDims =>
                                rw [hLu] at hEx0; dsimp only at hEx0
                                cases hGh : Pool.poolAxisGeom inDims.h kh sh pad true <;>
                                cases hGw : Pool.poolAxisGeom inDims.w kw sw pad false <;>
                                rw [hGh, hGw] at hEx0 <;> try cases hEx0
                                rename_i gh gw
                                dsimp only at hEx0
                                by_cases hCond :
                                    (decide (1 ≤ kh) && decide (kh ≤ 5) && decide (1 ≤ kw) && decide (kw ≤ 5) &&
                                      (gh.sEff == 1 || gh.sEff == 2) && (gw.sEff == 1 || gw.sEff == 2) &&
                                      decide (gh.padBefore < kh) && decide (gw.padBefore < kw) &&
                                      outDims.c == inDims.c && outDims.h == gh.out && outDims.w == gw.out) = true <;>
                                  simp [hCond] at hEx0
                        | reduce op axes eps =>
                          cases hI : nd0.inputs.toList with
                          | nil => rw [hI] at hEx0; cases hEx0
                          | cons a as =>
                            cases as with
                            | cons _ _ => rw [hI] at hEx0; cases hEx0
                            | nil =>
                              rw [hI] at hEx0; dsimp only at hEx0
                              cases hLu : lookupShape (dagInputShapeEnv fullInps) a with
                              | none => rw [hLu] at hEx0; cases hEx0
                              | some inDims =>
                                rw [hLu] at hEx0; dsimp only at hEx0
                                by_cases hCond :
                                    (((!axes.isEmpty && (axes.reduceW || inDims.w == 1) &&
                                      (!op.usesEps ||
                                        Float16.f16IsFinite eps && !(eps &&& 32768 != 0 && eps &&& 32767 != 0)) &&
                                      decide (inDims.c ≤ 65535) && decide (inDims.h ≤ 65535) &&
                                      decide (inDims.w ≤ 65535) &&
                                      outDims.c == if axes.reduceC = true then 1 else inDims.c) &&
                                      outDims.h == if axes.reduceH = true then 1 else inDims.h) &&
                                      outDims.w == 1) = true
                                · rw [ite_eq_left hCond] at hEx0; cases hEx0
                                · rw [ite_eq_right hCond] at hEx0; cases hEx0
            have hIsNe : (match nd0.op with | .neAct _ _ _ | .neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ | .neMatmul _ _ _ _ _ _ _ _ _ | .dmaView _ _ => true | .pe _ _ => false) = true := by
              cases hOp : nd0.op with
              | neAct _ _ _ => rfl
              | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
              | neMatmul _ _ _ _ _ _ _ _ _ => rfl
              | dmaView _ _ => rfl
              | pe peOp tp => exact False.elim (hNotPe peOp tp hOp)
            unfold aneProgHasNeNormOp
            rw [Array.any_eq_true]
            refine ⟨0, hNodesPos, ?_⟩
            have hGet0 : aneProg.graph.nodes[0]'hNodesPos = nd0 := by
              have hL := congrArg (fun l => l[0]?) hNdList
              rw [Array.getElem?_toList, Array.getElem?_eq_getElem hNodesPos] at hL
              simpa using hL
            rw [hGet0]
            exact hIsNe

-- ============================================================================
-- 4. ONNX → CoreIR Simulation (`lowerOnnxToCore_sound`)
-- ============================================================================

private theorem dagNormFreeAux_allRelu (normed outIds : List ValueId)
    (nodes : List DagAneNode)
    (hRelu : ∀ nd ∈ nodes, ∃ inId outId d, nd = DagAneNode.unary inId outId d (.neAct .relu))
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
    obtain ⟨inId, outId, d, rfl⟩ := hRelu nd List.mem_cons_self
    unfold dagNormFreeAux
    apply ih (outId :: normed) (fun x hx => hRelu x (List.mem_cons_of_mem _ hx))
    intro v hv
    rcases hCov v hv with hMem | ⟨nd', hMem', hEq⟩
    · exact Or.inl (List.mem_cons_of_mem _ hMem)
    · rcases List.mem_cons.mp hMem' with rfl | hRest
      · exact Or.inl (by simp [DagAneNode.outId] at hEq; subst hEq; exact List.mem_cons_self)
      · exact Or.inr ⟨nd', hRest, hEq⟩

private theorem multiCoreDagDesc_needsInputNeNorm_false_of_allRelu
    (g2 : SSAGraph CoreOp) (hCore : MultiCoreDagGraph g2)
    (hRelu : AllReluNodes g2.nodes.toList) :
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
            rcases rNds with ⟨cNodes, envF, _, aEnvF, _, nsF⟩
            simp only [hNds] at hExt
            split at hExt
            · cases hExt
            · obtain ⟨hAEmpty, hCRelu, hCOut⟩ := extractCoreDagNodes_allRelu hRelu hNds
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
                obtain ⟨hCopyNil, hOutSpecs⟩ := resolveCoreOutputs_allRelu_emptyAlias hCRelu hOuts
                subst hCopyNil
                unfold MultiCoreDagDesc.needsInputNeNorm dagNeedsInputNeNorm
                have hFree : dagNormFreeAux [] (outs.map (·.id)) cNodes = true := by
                  apply dagNormFreeAux_allRelu [] (outs.map (·.id)) cNodes hCRelu
                  intro v hv
                  rw [List.mem_map] at hv
                  rcases hv with ⟨o, hoMem, rfl⟩
                  obtain ⟨hNone0, hSomeF⟩ := hOutSpecs o hoMem
                  exact Or.inr (hCOut o.id hNone0 hSomeF)
                simp [hFree]

/-- Agreement invariant between `OnnxValEnv` and CoreIR `Env CoreQuantScalar`. -/
private def LowerEnvRel (nextVid : Nat) (mp : OnnxLowerMap)
    (envOnnx : OnnxValEnv) (envCore : Env CoreQuantScalar) : Prop :=
  (∀ name, (lookupLowerMap mp name).isSome = (onnxValEnvLookup envOnnx name).isSome) ∧
  (∀ name vid sh, lookupLowerMap mp name = some (vid, sh) →
    vid < nextVid ∧
    ∃ (tv : TensorVal UInt16),
      onnxValEnvLookup envOnnx name = some tv ∧
      envCore vid = some (liftFp16Tensor tv) ∧
      tv.shape = sh ∧
      (logicalToDims? sh).isSome = true ∧
      ∀ idx, isF16NaN (tv.data idx) = false) ∧
  (∀ v, nextVid ≤ v → envCore v = none)

private theorem unliftFp16Tensor_liftFp16Tensor (tv : TensorVal UInt16) :
    unliftFp16Tensor? (liftFp16Tensor tv) = some tv := by
  unfold unliftFp16Tensor? liftFp16Tensor
  have hAll : isAllFp16Tensor { shape := tv.shape, data := fun i => CoreQuantScalar.fp16 (tv.data i) } = true := by
    unfold isAllFp16Tensor
    simp only [List.all_eq_true, List.mem_range]
    intro i hi
    simp [hi]
  rw [hAll]; simp

private theorem evalReluNode_coreFp16QuantSem
    (envCore : Env CoreQuantScalar) (inVid outVid : ValueId) (sh : List Nat) (d : TensorDims)
    (hsh : logicalToDims? sh = some d) (name : String) (tv : TensorVal UInt16)
    (hIn : envCore inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = sh)
    (hNonNaN : ∀ idx, isF16NaN (tv.data idx) = false) :
    let y : TensorVal UInt16 := { shape := tv.shape, data := fun idx => onnxFp16Relu (tv.data idx) }
    let coreNd : IRNode CoreOp := {
      name := name
      op := .lut .relu
      inputs := #[inVid]
      outputs := #[(outVid, { shape := sh.toArray, dtype := .fp16 })]
    }
    evalNode coreFp16QuantSem envCore coreNd =
      some (Env.set envCore outVid (liftFp16Tensor y)) := by
  intro y coreNd
  have hEqY : tensorToTensorValLogical sh d hsh
      (fun ch r col => neRelu (tensorValToTensorLogical d tv (hTvSh ▸ hsh) ch r col)) = y := by
    have hEqRelu : (fun ch r col => neRelu (tensorValToTensorLogical d tv (hTvSh ▸ hsh) ch r col)) =
        tensorValToTensorLogical d y (hTvSh ▸ hsh) := by
      funext ch r col
      dsimp only [tensorValToTensorLogical, y]
      exact (onnxFp16Relu_eq_neRelu _ (hNonNaN _)).symm
    rw [hEqRelu]
    exact tensorToTensorValLogical_tensorValToTensorLogical sh d hsh y hTvSh
  have hComp : coreFp16EvalCompute (.lut .relu) [tv] [{ shape := sh.toArray, dtype := .fp16 }] = some [y] := by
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
      exact congrArg (fun z => some [z]) hEqY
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
  change (if shapesMatch [(outVid, { shape := sh.toArray, dtype := .fp16 })] [liftFp16Tensor y] = true then
      some (bindOutputs envCore [(outVid, { shape := sh.toArray, dtype := .fp16 })] [liftFp16Tensor y])
    else none) = some (Env.set envCore outVid (liftFp16Tensor y))
  have hSm : shapesMatch [(outVid, { shape := sh.toArray, dtype := .fp16 })] [liftFp16Tensor y] = true := by
    unfold shapesMatch
    change ((y.shape == sh) && true) = true
    have hYSh : y.shape = sh := hTvSh
    rw [hYSh, beq_self_eq_true]; rfl
  rw [hSm]
  rfl

private theorem registerOnnxInputs_rel
    (specs : List OnnxInputSpec) (surfs : List (Machine.Surface UInt16))
    (nextVid : Nat) (mp : OnnxLowerMap) (accIn : List (ValueId × String × TensorType))
    (envOnnx : OnnxValEnv) (envCore : Env CoreQuantScalar)
    (hLen : surfs.length = specs.length)
    (hSurfs : ∀ (i : Fin specs.length),
      ∃ t : Tensor UInt16 (specs[i]'i.isLt).dims,
        surfs[i.val]'(hLen.symm ▸ i.isLt) = surfaceOf (specs[i]'i.isLt).dims t ∧
        ∀ ch r col, isF16NaN (t ch r col) = false)
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    let res := registerOnnxInputs specs nextVid mp accIn
    ∃ (envOnnx' : OnnxValEnv) (envCore' : Env CoreQuantScalar),
      buildOnnxInputEnv specs surfs envOnnx = .ok envOnnx' ∧
      LowerEnvRel res.1 res.2.1 envOnnx' envCore' ∧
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
      refine ⟨envOnnx, envCore, rfl, hRel, fun _ _ => rfl, fun i => by cases i.isLt⟩
  | cons spec rest ih =>
    cases surfs with
    | nil => simp at hLen
    | cons surf srest =>
      obtain ⟨t0, hSurf0, hNonNaN0⟩ := hSurfs ⟨0, Nat.zero_lt_succ _⟩
      dsimp only [List.getElem_cons_zero] at hSurf0 hNonNaN0
      have hPresent : surfaceAllActivePresent spec.dims surf = true := by
        rw [hSurf0]; exact surfaceAllActivePresent_surfaceOf spec.dims t0
      have hRead : surfaceReadTensor spec.dims surf = t0 := by
        rw [hSurf0]; exact surfaceReadTensor_surfaceOf spec.dims t0
      let tv0 : TensorVal UInt16 := tensorToTensorValLogical spec.shape spec.dims spec.shapeValid t0
      let envOnnx1 : OnnxValEnv := (spec.name, tv0) :: envOnnx
      let envCore1 : Env CoreQuantScalar := Env.set envCore nextVid (liftFp16Tensor tv0)
      have hTv0NonNaN : ∀ idx, isF16NaN (tv0.data idx) = false := by
        intro idx; exact hNonNaN0 _ _ _
      have hRel1 : LowerEnvRel (nextVid + 1) ((spec.name, nextVid, spec.shape) :: mp) envOnnx1 envCore1 := by
        refine ⟨fun nm => ?_, fun nm vid sh hLu => ?_, fun v hv => ?_⟩
        · unfold lookupLowerMap onnxValEnvLookup
          by_cases hEq : (spec.name == nm) = true
          · simp [hEq]
          · have hF : (spec.name == nm) = false := Bool.eq_false_iff.mpr hEq
            simp [hF, hRel.1 nm]
        · unfold lookupLowerMap at hLu
          by_cases hEq : (spec.name == nm) = true
          · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
            rcases hLu with ⟨rfl, rfl⟩
            refine ⟨Nat.lt_succ_self _, tv0, ?_, ?_, rfl, by rw [spec.shapeValid]; rfl, hTv0NonNaN⟩
            · unfold onnxValEnvLookup; simp [hEq]
            · simp [envCore1, Env.set]
          · have hF : (spec.name == nm) = false := Bool.eq_false_iff.mpr hEq
            rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
            obtain ⟨hLt, tv, hOnnx, hCoreV, hSh, hDims, hNN⟩ := hRel.2.1 nm vid sh hLu
            refine ⟨Nat.lt_succ_of_lt hLt, tv, ?_, ?_, hSh, hDims, hNN⟩
            · unfold onnxValEnvLookup; simp [hF, hOnnx]
            · simp only [envCore1, Env.set]
              have hNe : (vid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hLt)
              rw [hNe]; exact hCoreV
        · simp only [envCore1, Env.set]
          have hNe : (v == nextVid) = false := beq_false_of_ne (Nat.ne_of_gt hv)
          rw [hNe]; exact hRel.2.2 v (Nat.le_of_succ_le hv)
      have hLen' : srest.length = rest.length := by simpa using hLen
      have hSurfs' : ∀ (i : Fin rest.length),
          ∃ t : Tensor UInt16 (rest[i]'i.isLt).dims,
            srest[i.val]'(hLen'.symm ▸ i.isLt) = surfaceOf (rest[i]'i.isLt).dims t ∧
            ∀ ch r col, isF16NaN (t ch r col) = false := fun i => hSurfs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      obtain ⟨envOnnx', envCore', hBuildRest, hRel', hPres', hAtRest⟩ :=
        ih srest (nextVid + 1) ((spec.name, nextVid, spec.shape) :: mp)
          ((nextVid, spec.name, { shape := spec.shape.toArray, dtype := .fp16 }) :: accIn)
          envOnnx1 envCore1 hLen' hSurfs' hRel1
      refine ⟨envOnnx', envCore', ?_, hRel', fun v hv => ?_, fun i => ?_⟩
      · unfold buildOnnxInputEnv
        simp only [hPresent, ↓reduceIte, hRead]
        exact hBuildRest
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
      LowerEnvRel nextVid' mp' envOnnx' envCore' := by
  induction nodes generalizing nextVid mp acc envOnnx envCore with
  | nil =>
    unfold lowerOnnxNodes at hLower
    cases hLower
    exact ⟨envOnnx, envCore, [], by simp, rfl, rfl, hRel⟩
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
      · rename_i hReluStr
        obtain ⟨hArity, hS2⟩ := except_ite_throw_ok hS1
        obtain ⟨hAttrs, hS3⟩ := except_ite_throw_ok hS2
        obtain ⟨hOutNonEmpty, hS4⟩ := except_ite_throw_ok hS3
        obtain ⟨hNotDup, hS5⟩ := except_ite_throw_ok hS4
        cases hLu : lookupLowerMap mp nd.inputs[0]! with
        | none => simp [hLu] at hS5
        | some pair =>
          rcases pair with ⟨inVid, inShape⟩
          simp only [hLu, pure, Except.pure] at hS5
          cases hS5
          obtain ⟨hInLt, tvIn, hOnnxIn, hCoreIn, hTvSh, hDimsSome, hInNonNaN⟩ :=
            hRel.2.1 nd.inputs[0]! inVid inShape hLu
          obtain ⟨dIn, hDIn⟩ := Option.isSome_iff_exists.mp hDimsSome
          let outName := nd.outputs[0]!
          let y : TensorVal UInt16 := {
            shape := tvIn.shape
            data := fun idx => onnxFp16Relu (tvIn.data idx)
          }
          have hEvalNd : evalOnnxNode envOnnx nd = .ok ((outName, y) :: envOnnx) := by
            unfold evalOnnxNode
            simp only [bind, Except.bind, hDomOk, hOp, hReluStr,
              hArity, hAttrs, hOutNonEmpty]
            have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
              rw [← hRel.1 outName]
              exact hNotDup
            simp only [outName, hNotDupOnnx, Bool.false_eq_true, ↓reduceIte, hOnnxIn,
              pure, Except.pure]
            rfl
          let envCore1 := Env.set envCore nextVid (liftFp16Tensor y)
          have hEvalCoreNd : evalNode coreFp16QuantSem envCore
              { name := if nd.name.isEmpty then outName else nd.name,
                op := .lut .relu,
                inputs := #[inVid],
                outputs := #[(nextVid, { shape := inShape.toArray, dtype := .fp16 })] } =
              some envCore1 :=
            evalReluNode_coreFp16QuantSem envCore inVid nextVid inShape dIn hDIn
              (if nd.name.isEmpty then outName else nd.name) tvIn hCoreIn hTvSh hInNonNaN
          have hRel1 : LowerEnvRel (nextVid + 1) ((outName, nextVid, inShape) :: mp)
              ((outName, y) :: envOnnx) envCore1 := by
            refine ⟨fun nm => ?_, fun nm vid sh hLu1 => ?_, fun v hv => ?_⟩
            · unfold lookupLowerMap onnxValEnvLookup
              by_cases hEq : (outName == nm) = true
              · simp [hEq]
              · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
                simp [hF, hRel.1 nm]
            · unfold lookupLowerMap at hLu1
              by_cases hEq : (outName == nm) = true
              · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
                rcases hLu1 with ⟨rfl, rfl⟩
                refine ⟨Nat.lt_succ_self _, y, ?_, ?_, hTvSh, hDimsSome,
                  fun idx => isF16NaN_onnxFp16Relu _ (hInNonNaN idx)⟩
                · unfold onnxValEnvLookup; simp [hEq]
                · simp [envCore1, Env.set]
              · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
                rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
                obtain ⟨hLt, tv, hO, hC, hS, hD, hNN⟩ := hRel.2.1 nm vid sh hLu1
                refine ⟨Nat.lt_succ_of_lt hLt, tv, ?_, ?_, hS, hD, hNN⟩
                · unfold onnxValEnvLookup; simp [hF, hO]
                · simp only [envCore1, Env.set]
                  have hNe : (vid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hLt)
                  rw [hNe]; exact hC
            · simp only [envCore1, Env.set]
              have hNe : (v == nextVid) = false := beq_false_of_ne (Nat.ne_of_gt hv)
              rw [hNe]; exact hRel.2.2 v (Nat.le_of_succ_le hv)
          obtain ⟨envOnnx', envCore', restNew, hEqAcc, hEvalRest, hCoreRest, hRel'⟩ :=
            ih (nextVid + 1) ((outName, nextVid, inShape) :: mp)
              ({ name := if nd.name.isEmpty then outName else nd.name,
                 op := .lut .relu,
                 inputs := #[inVid],
                 outputs := #[(nextVid, { shape := inShape.toArray, dtype := .fp16 })] } :: acc)
              ((outName, y) :: envOnnx) envCore1 hTail hRel1
          refine ⟨envOnnx', envCore',
            { name := if nd.name.isEmpty then outName else nd.name,
              op := .lut .relu,
              inputs := #[inVid],
              outputs := #[(nextVid, { shape := inShape.toArray, dtype := .fp16 })] } :: restNew,
            ?_, ?_, ?_, hRel'⟩
          · simpa [List.reverse_cons, List.append_assoc] using hEqAcc
          · unfold evalOnnxNodes
            simp only [bind, Except.bind, hEvalNd]
            exact hEvalRest
          · unfold evalNodes
            rw [hEvalCoreNd]; exact hCoreRest
      · cases hS1

private theorem resolveOnnxOutputs_sim
    (vis : List OnnxValueInfo) (outVids : List ValueId)
    (nextVid : Nat) (mp : OnnxLowerMap)
    (envOnnx : OnnxValEnv) (envCore : Env CoreQuantScalar)
    (hRes : resolveOnnxOutputs mp vis = .ok outVids)
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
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
      rcases p with ⟨outVid, outShape⟩
      simp only [hLu] at hRes
      obtain ⟨⟨⟩, hChk, hRes1⟩ := except_bind_ok hRes
      obtain ⟨tailVids, hRest, hPure⟩ := except_bind_ok hRes1
      cases hPure
      obtain ⟨_, tv, hOnnx, hCore, hTvSh, hDimsSome, _⟩ := hRel.2.1 vi.name outVid outShape hLu
      obtain ⟨d, hD⟩ := Option.isSome_iff_exists.mp hDimsSome
      obtain ⟨ysTail, surfsTail, hEvTail, hColTail, hLenTail, hAtTail⟩ := ih tailVids hRest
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
  obtain ⟨inSpecs, hInSpecs, hL1⟩ := except_bind_ok hLowerUnf
  obtain ⟨hOutsNonEmpty, hL2⟩ := except_ite_throw_ok hL1
  obtain ⟨⟨nvF, mpF, coreNodes⟩, hNodesLower, hL3⟩ := except_bind_ok hL2
  obtain ⟨coreOutputs, hOutsResolve, hL4⟩ := except_bind_ok hL3
  obtain ⟨⟨⟩, hValG0, hPureG0⟩ := except_bind_ok hL4
  cases hPureG0
  let g0Def : SSAGraph CoreOp := {
    target := opts.target
    inputs := (registerOnnxInputs inSpecs.toList 0 [] []).2.2.toArray
    nodes := coreNodes.toArray
    outputs := coreOutputs.toArray
  }
  have hwf0 : WellFormed g0Def := validateGraph_ok_implies_wellFormed g0Def hValG0
  have hG0Relu : AllReluNodes g0Def.nodes.toList := by
    simpa [g0Def] using lowerOnnxNodes_allRelu (fun _ h => by cases h) hNodesLower
  have hDceRelu : AllReluNodes (dce g0Def).nodes.toList := fun nd hMem =>
    hG0Relu nd (dceNodes_sublist g0Def.nodes.toList g0Def.outputs.toList nd (by simpa [dce] using hMem))
  let g2 : SSAGraph CoreOp := viewSimplify (dce g0Def) compileOnnxViewFuel
  have hG2EqDce : g2 = dce (dce g0Def) := viewSimplify_eq_dce_of_allRelu (dce g0Def) compileOnnxViewFuel hDceRelu
  have hG2Relu : AllReluNodes g2.nodes.toList := by
    rw [hG2EqDce]
    exact fun nd hMem => hDceRelu nd (dceNodes_sublist (dce g0Def).nodes.toList (dce g0Def).outputs.toList nd (by simpa [dce] using hMem))
  have hCore : MultiCoreDagGraph g2 := lowerCoreToAne_strict_multiCoreDag g2 _ aneProg hLowerAne
  obtain ⟨hDag, _, _, _, _⟩ := lowerCoreToAne_multi_sound g2 _ aneProg hCore hLowerAne
  have hNeNormOp : aneProgHasNeNormOp aneProg = true :=
    aneProgHasNeNormOp_of_allRelu g2 _ aneProg hG2Relu hLowerAne
  have hCoreNoNeNorm : (multiCoreDagDesc g2 hCore).needsInputNeNorm = false :=
    multiCoreDagDesc_needsInputNeNorm_false_of_allRelu g2 hCore hG2Relu

  have hChainProgAndFlag :
      unifiedChainProg chain = aneProg ∧
      unifiedChainRequiresNonNaNInputs chain = true ∧
      ((∃ vc : VerifiedChain, chain.kind = .dag vc ∧ vc.prog = aneProg) ∨
       (∃ (tiled : SpatialTiledProgram) (vt : VerifiedTiledWithViews),
          chain.kind = .spatialTile vt ∧
          verifyAndSealTiledWithViews aneProg tiled = .ok vt ∧
          vt.prog = aneProg ∧ vt.tiled = tiled)) := by
    by_cases hSp : (opts.spatialTileMode != .off) = true
    · simp only [hSp, ↓reduceIte] at h4
      obtain ⟨tiled, _, hSealSp⟩ := except_bind_ok h4
      obtain ⟨vt, hK, hVt, hP, hT⟩ := sealUnifiedSpatialTiled_kind hSealSp
      refine ⟨by simp [unifiedChainProg, hK, hP], ?_, Or.inr ⟨tiled, vt, hK, hVt, hP, hT⟩⟩
      simp [unifiedChainRequiresNonNaNInputs, hK, hP, hNeNormOp]
    · have hSpF : (opts.spatialTileMode != .off) = false := Bool.eq_false_iff.mpr hSp
      simp only [hSpF, Bool.false_eq_true, ↓reduceIte] at h4
      by_cases hPt : (opts.partitionMode == .off) = true
      · simp only [hPt, ↓reduceIte] at h4
        obtain ⟨⟨finalAne, cm⟩, _, hSealS⟩ := except_bind_ok h4
        obtain ⟨_, vc, hK, hP, _⟩ := sealUnifiedSingle_kind hSealS
        refine ⟨by simp [unifiedChainProg, hK, hP], ?_, Or.inl ⟨vc, hK, hP⟩⟩
        simp [unifiedChainRequiresNonNaNInputs, hK, hP, hNeNormOp]
      · have hPtF : (opts.partitionMode == .off) = false := Bool.eq_false_iff.mpr hPt
        simp only [hPtF, Bool.false_eq_true, ↓reduceIte] at h4
        obtain ⟨part, _, hSealP⟩ := except_bind_ok h4
        obtain ⟨vc, hK, hP, _⟩ := sealUnifiedPartitioned_kind hSealP
        refine ⟨by simp [unifiedChainProg, hK, hP], ?_, Or.inl ⟨vc, hK, hP⟩⟩
        simp [unifiedChainRequiresNonNaNInputs, hK, hP, hNeNormOp]

  obtain ⟨hUcProg, hReqNonNaN, hBranch⟩ := hChainProgAndFlag
  have hUcDag : MultiDagAneProgram (unifiedChainProg chain) := hUcProg.symm ▸ hDag
  have hUcExt := extractMultiDagAne_eq_some_desc hUcDag

  refine ⟨safeUnifiedChain_of_multiDag chain hUcDag, ?_⟩

  intro inputs stepTraces hValid hNonNaN hNeNorm hSched
  have hInNonNaN : InputsNonNaN inputs := hNonNaN hReqNonNaN
  rcases hValid with ⟨model', inSpecs', hParse', hInSpecs', hInSz, hSurfAt⟩
  rw [hParse] at hParse'; cases hParse'
  rw [hInSpecs] at hInSpecs'; cases hInSpecs'
  have hSurfsList : ∀ (i : Fin inSpecs.toList.length),
      ∃ t : Tensor UInt16 (inSpecs.toList[i]'i.isLt).dims,
        inputs.toList[i.val]'(by simp [hInSz]) = surfaceOf (inSpecs.toList[i]'i.isLt).dims t ∧
        ∀ ch r col, isF16NaN (t ch r col) = false := by
    intro i
    have hiArr : i.val < inSpecs.size := by simp
    obtain ⟨t, ht⟩ := hSurfAt ⟨i.val, hiArr⟩
    refine ⟨t, by simpa using ht, fun ch r col => ?_⟩
    apply surfaceOf_getElem_some_isF16NaN _ t
    intro j u hju
    have hInLt : i.val < inputs.size := hInSz.symm ▸ hiArr
    have hJLt : j.val < (inputs[i.val]'hInLt).size := by rw [ht]; exact j.isLt
    have hInAt := hInNonNaN ⟨i.val, hInLt⟩ ⟨j.val, hJLt⟩ u
    apply hInAt
    simpa [ht] using hju
  have hRelInit : LowerEnvRel 0 [] [] (fun _ => none) := by
    refine ⟨fun _ => rfl, ?_, fun _ _ => rfl⟩
    intro _ _ _ h; cases h
  obtain ⟨envOnnx0, envCore0Q, hBuildEnv, hRel0, _, hCore0At⟩ :=
    registerOnnxInputs_rel inSpecs.toList inputs.toList 0 [] [] [] (fun _ => none)
      (by simpa using hInSz) hSurfsList hRelInit
  let env0 : Env UInt16 := fun v => (envCore0Q v).bind unliftFp16Tensor?
  have hRegNext : ∀ (ls : List OnnxInputSpec) (n : Nat) (m : OnnxLowerMap) (a : List (ValueId × String × TensorType)),
      (registerOnnxInputs ls n m a).1 = n + ls.length := by
    intro ls; induction ls with
    | nil => intro n m a; simp [registerOnnxInputs]
    | cons _ rs ih => intro n m a; simp [registerOnnxInputs, ih]; omega
  have hEnv0Lift : liftFp16Env env0 = envCore0Q := by
    funext v
    by_cases hv : v < inSpecs.toList.length
    · obtain ⟨t, _, hCv⟩ := hCore0At ⟨v, hv⟩
      rw [Nat.zero_add] at hCv
      simp only [liftFp16Env, env0, hCv, Option.bind_some, unliftFp16Tensor_liftFp16Tensor, Option.map_some]
    · have hGe : (registerOnnxInputs inSpecs.toList 0 [] []).1 ≤ v := by
        rw [hRegNext, Nat.zero_add]; exact Nat.le_of_not_lt hv
      have hNone : envCore0Q v = none := hRel0.2.2 v hGe
      simp [liftFp16Env, env0, hNone]
  have hEnv0NonNaN : EnvNonNaN env0 := by
    intro v tv hEv idx
    by_cases hv : v < inSpecs.toList.length
    · obtain ⟨t, hS, hCv⟩ := hCore0At ⟨v, hv⟩
      rw [Nat.zero_add] at hCv
      simp only [env0, hCv, Option.bind_some, unliftFp16Tensor_liftFp16Tensor, Option.some.injEq] at hEv
      subst hEv
      obtain ⟨t', hS', hNN'⟩ := hSurfsList ⟨v, hv⟩
      have hTEq : t = t' := by
        have h1 := surfaceReadTensor_surfaceOf (inSpecs.toList[v]'hv).dims t
        have h2 := surfaceReadTensor_surfaceOf (inSpecs.toList[v]'hv).dims t'
        have hSurfEq : surfaceOf (inSpecs.toList[v]'hv).dims t = surfaceOf (inSpecs.toList[v]'hv).dims t' :=
          hS.symm.trans hS'
        rw [← h1, hSurfEq, h2]
      subst hTEq
      exact hNN' _ _ _
    · have hGe : (registerOnnxInputs inSpecs.toList 0 [] []).1 ≤ v := by
        rw [hRegNext, Nat.zero_add]; exact Nat.le_of_not_lt hv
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
    · have hGe : (registerOnnxInputs inSpecs.toList 0 [] []).1 ≤ v := by
        rw [hRegNext, Nat.zero_add]; exact Nat.le_of_not_lt hv
      have hNone : envCore0Q v = none := hRel0.2.2 v hGe
      simp [env0, hNone] at hEv

  obtain ⟨envOnnxFinal, envCoreFinal, newNodes, hNodesEq, hEvalOnnxNodes, hEvalCoreNodes, hRelFinal⟩ :=
    lowerOnnxNodes_sim model.graph.nodes.toList _ nvF _ mpF [] coreNodes envOnnx0 envCore0Q
      hNodesLower hRel0
  simp only [List.reverse_nil, List.nil_append] at hNodesEq
  obtain ⟨ysCore, onnxOutSurfsList, hEvalCoreVals, hCollectOnnxOuts, hOutSurfsLen, hOutSurfsAt⟩ :=
    resolveOnnxOutputs_sim model.graph.outputs.toList coreOutputs nvF mpF envOnnxFinal envCoreFinal
      hOutsResolve hRelFinal

  have hG0InList : g0Def.inputs.toList =
      inSpecs.toList.zipIdx.map fun p =>
        (0 + p.2, p.1.name, ({ shape := p.1.shape.toArray, dtype := .fp16 } : TensorType)) := by
    simp only [g0Def]
    simpa using registerOnnxInputs_inputs_list inSpecs.toList 0 [] []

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
    simp only [g0Def, hNodesEq, hEvalCoreNodes, hEvalCoreVals]
    exact unliftFp16Tensors_map_liftFp16Tensor ysCore

  have hEvalOnnxBytesOk : evalOnnxBytes rawOnnx opts inputs = .ok onnxOutSurfsList.toArray := by
    unfold evalOnnxBytes evalOnnxGraph
    simp only [bind, Except.bind, hParse, hInSpecs, hOutsNonEmpty, Bool.false_eq_true, ↓reduceIte,
      hBuildEnv, hEvalOnnxNodes, hCollectOnnxOuts, pure, Except.pure]

  have hCoreInSurfs : multiCoreInputSurfaces g2 hCore env0 = some inputs := by
    have hG2In : g2.inputs = g0Def.inputs := by rw [hG2EqDce]; rfl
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
      e2e_core_to_chain_concurrent_sound g0Def compileOnnxViewFuel _ aneProg vc hwf0 hLowerAne hVcProg
    have hCoreEq : hCore' = hCore := Subsingleton.elim _ _
    rw [hCoreEq] at hCoreChainRun
    have hEnvNeNormCond :
        (((multiCoreDagDesc g2 hCore).needsInputNeNorm || chainNeedsInputNeNorm vc.part) = true →
          EnvNeNorm env0) := by
      intro hFlag
      rw [hCoreNoNeNorm, Bool.false_or] at hFlag
      exact hEnv0NeNorm (hNeNorm (by simpa [unifiedChainRequiresNeNormInputs, hKind] using hFlag))
    obtain ⟨inSurfs, outSurfs, hInSurfsEq, hRunAll, hLenYs, hOutSz, hElems⟩ :=
      hCoreChainRun env0 ysCore (fun _ => hEnv0NonNaN) hEnvNeNormCond hEvalCoreG0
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
      e2e_core_to_tiledWithViews_concurrent_sound g0Def compileOnnxViewFuel _ aneProg tiled vt
        hwf0 hLowerAne hSealVt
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
    obtain ⟨fullInSurf, outSurfs, hOutSz, hLenYs, hInSing, hRunTiled, hElems⟩ :=
      hTiledSem env0 ysCore
        (fun hC => by rw [hCoreNoNeNorm] at hC; cases hC)
        (fun _ => hEnv0NonNaN)
        hEvalCoreG0 (fun ti => tileTraces ⟨ti.val, hVtTiled.symm ▸ ti.isLt⟩) hTileTr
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
