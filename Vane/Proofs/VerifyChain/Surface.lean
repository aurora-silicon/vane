module

public import Vane.Spec.FrozenVerifyChain
import all Vane.VerifyChain
import Vane.Proofs.ProofHelpers
import Vane.Proofs.BackendDag.InitState

public section

/-!
# Surface Unpacking & Packed Output Offset Lemmas (`Vane.Proofs.VerifyChain.Surface`)
-/

namespace Vane.Proofs

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Verify
open Vane.Pe
open Vane.View
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Backend.Partition
open Vane.Backend.ValidateDag
open Vane.Backend.ValidateStripDag
open Vane.Backend.ValidateWStripDag
open Vane.VerifyChain
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs.ProofHelpers

theorem unpackOutputSurface_eq_surfaceOf
    {d : TensorDims} {byteOff : Nat} {yHwx : Machine.Surface UInt16} {t : Tensor UInt16 d}
    (hElems : ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w),
      elemAt d byteOff yHwx ch r col = some (t ch r col)) :
    unpackOutputSurface d byteOff yHwx = surfaceOf d t := by
  unfold unpackOutputSurface surfaceOf
  apply Array.ext (by simp)
  intro idx h1 h2
  simp only [Array.getElem_ofFn]
  let b := 2 * idx
  let ch := b / surfPlane d
  let r := b % surfPlane d / surfRow d
  let xb := b % surfPlane d % surfRow d
  change (if ch < d.c ∧ r < d.h ∧ xb / 2 < d.w then yHwx.getD ((byteOff + b) / 2) none else none) =
    if h : ch < d.c ∧ r < d.h ∧ xb / 2 < d.w then some (t ⟨ch, h.1⟩ ⟨r, h.2.1⟩ ⟨xb / 2, h.2.2⟩) else none
  split
  · rename_i hc
    have hR2 : surfRow d % 2 = 0 := by
      unfold surfRow Vane.Binary.alignUp
      dsimp only
      split
      · omega
      · split <;> omega
    have hP2 : surfPlane d % 2 = 0 := by
      unfold surfPlane
      exact mul_mod_zero_of_right hR2
    have hb2 : b % 2 = 0 := Nat.mul_mod_right 2 idx
    have hModP2 : (b % surfPlane d) % 2 = 0 := by
      have hdm := Nat.div_add_mod b (surfPlane d)
      have hMul2 : (surfPlane d * (b / surfPlane d)) % 2 = 0 := by
        rw [Nat.mul_comm]; exact mul_mod_zero_of_right hP2
      omega
    have hXb2 : xb % 2 = 0 := by
      have hdm := Nat.div_add_mod (b % surfPlane d) (surfRow d)
      have hMul2 : (surfRow d * (b % surfPlane d / surfRow d)) % 2 = 0 := by
        rw [Nat.mul_comm]; exact mul_mod_zero_of_right hR2
      omega
    have hbEq : b = surfOffset d ch r (xb / 2) := by
      unfold surfOffset
      have h1 : ch * surfPlane d + b % surfPlane d = b := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod b (surfPlane d)
      have h2 : r * surfRow d + xb = b % surfPlane d := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod (b % surfPlane d) (surfRow d)
      have h3 : 2 * (xb / 2) = xb := by
        have := Nat.div_add_mod xb 2; omega
      omega
    rw [hbEq]
    exact hElems ⟨ch, hc.1⟩ ⟨r, hc.2.1⟩ ⟨xb / 2, hc.2.2⟩
  · rfl

theorem stagePackedOutOffset_eq_packedOutOffset
    {sOuts : Array StageOutputInfo} {dOuts : Array DagAneOutput}
    (hSz : sOuts.size = dOuts.size)
    (hDims : ∀ j : Fin dOuts.size,
      shape4DToDims (sOuts[j.val]'(hSz.symm ▸ j.isLt)).shape = dOuts[j].dims)
    (oi : Nat) :
    stagePackedOutOffset sOuts oi = packedOutOffset dOuts oi := by
  unfold stagePackedOutOffset packedOutOffset
  have hGo : ∀ (rem j acc : Nat), rem = min oi dOuts.size - j →
      stagePackedOutOffset.go sOuts oi j acc = packedOutOffset.go dOuts oi j acc := by
    intro rem
    induction rem with
    | zero =>
      intro j acc hrem
      unfold stagePackedOutOffset.go packedOutOffset.go
      have hGe : min oi dOuts.size ≤ j := Nat.sub_eq_zero_iff_le.mp hrem.symm
      have hGeS : min oi sOuts.size ≤ j := by rwa [hSz]
      simp only [Nat.not_lt.mpr hGe, Nat.not_lt.mpr hGeS, ↓reduceDIte]
    | succ r ih =>
      intro j acc hrem
      unfold stagePackedOutOffset.go packedOutOffset.go
      have hj : j < min oi dOuts.size := Nat.lt_of_sub_pos (hrem ▸ Nat.zero_lt_succ r)
      have hjS : j < min oi sOuts.size := by rwa [hSz]
      have hjD : j < dOuts.size := Nat.lt_of_lt_of_le hj (Nat.min_le_right _ _)
      simp only [hj, hjS, ↓reduceDIte]
      have hrem' : r = min oi dOuts.size - (j + 1) := by
        rw [Nat.sub_add_eq, ← hrem, Nat.add_sub_cancel]
      have hDimJ := hDims ⟨j, hjD⟩
      simp only [Fin.getElem_fin] at hDimJ
      rw [hDimJ]
      exact ih (j + 1) (acc + surfSpan dOuts[j].dims) hrem'
  exact hGo (min oi dOuts.size) 0 0 (Nat.sub_zero _).symm

theorem elem_surfaceOf (d : TensorDims) (t : Tensor UInt16 d)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    elem d (surfaceOf d t) ch r col = some (t ch r col) := by
  have h := surfaceOf_getD_inputPort d t ch r col
  simpa only [elem, MemPort.offset, surfOffset, Nat.zero_add] using h

theorem surfaceOf_eq_cast_vc {d1 d2 : TensorDims} (h : d1 = d2) (t : Tensor UInt16 d1) :
    surfaceOf d2 (h ▸ t) = surfaceOf d1 t := by
  subst h; rfl

theorem tensor_cast_apply_vc {d1 d2 : TensorDims} (h : d1 = d2) (t : Tensor UInt16 d1)
    (ch : Fin d1.c) (r : Fin d1.h) (col : Fin d1.w) :
    (h ▸ t : Tensor UInt16 d2) ⟨ch.val, h ▸ ch.isLt⟩ ⟨r.val, h ▸ r.isLt⟩ ⟨col.val, h ▸ col.isLt⟩ =
      t ch r col := by
  subst h; rfl

theorem elem_cast_vc {d1 d2 : TensorDims} (h : d1 = d2) (s : Machine.Surface UInt16)
    (ch : Fin d1.c) (r : Fin d1.h) (col : Fin d1.w) :
    elem d2 s ⟨ch.val, h ▸ ch.isLt⟩ ⟨r.val, h ▸ r.isLt⟩ ⟨col.val, h ▸ col.isLt⟩ =
      elem d1 s ch r col := by
  subst h; rfl

end Vane.Proofs
