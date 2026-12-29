module

import Vane.Proofs.ProofHelpers
import Vane.Proofs.CoreToHwx.MatmulView.Basic
public import Vane.Spec.CoreFp16Sem

public section

/-!
# CoreIR → `DagAneNode` Semantic Equivalence — Reshape/Transpose (`Vane.Proofs.CoreToHwx.MatmulView.ReshapeTranspose`)

Semantic equivalence of `evalReshape` and `evalTranspose` (including 2D/3D identity and
3D `021` special cases). Second submodule of `Vane.Proofs.CoreToHwx.MatmulView`.
-/

namespace Vane.Proofs

open Vane.Float16
open Vane.Pe
open Vane.IR
open Vane.Backend.ValidateCoreToAne
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 4. Semantic Equivalence of `evalReshape` and `evalTranspose`
-- ============================================================================

theorem flatIdx4D_recomb (d : TensorDims) (hPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w)
    {flat : Nat} (hLt : flat < d.c * (d.h * d.w)) :
    flatIdx4D d (flat / (d.h * d.w)) ((flat % (d.h * d.w)) / d.w) ((flat % (d.h * d.w)) % d.w) = flat := by
  have _ := hPos; have _ := hLt
  unfold flatIdx4D
  rw [Nat.add_assoc, Nat.mul_comm ((flat % (d.h * d.w)) / d.w) d.w, Nat.div_add_mod,
    Nat.mul_comm (flat / (d.h * d.w)) (d.h * d.w), Nat.div_add_mod]

theorem evalReshape_pixel_eq
    {inDims outDims : TensorDims} {targetShape : Array Nat}
    {txVal tyVal : TensorVal UInt16}
    (hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hCount : inDims.c * inDims.h * inDims.w = outDims.c * outDims.h * outDims.w)
    (hx : logicalToDims? txVal.shape = some inDims)
    (hy : logicalToDims? tyVal.shape = some outDims)
    (hEv : evalReshape targetShape txVal = some tyVal)
    (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) :
    let flat := (ch.val * outDims.h + r.val) * outDims.w + col.val
    let inHw := inDims.h * inDims.w
    have hInHwPos : 0 < inHw := Nat.mul_pos hInPos.2.1 hInPos.2.2
    have hFlatLt : flat < inDims.c * inHw := by
      have hA : ch.val * outDims.h + r.val < outDims.c * outDims.h :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt _)
          (Nat.succ_mul ch.val outDims.h ▸ Nat.mul_le_mul_right outDims.h ch.isLt)
      have hB : flat < outDims.c * outDims.h * outDims.w :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left col.isLt _)
          (Nat.succ_mul _ outDims.w ▸ Nat.mul_le_mul_right outDims.w hA)
      exact (Nat.mul_assoc ..).symm ▸ hCount ▸ hB
    tensorValToTensorLogical outDims tyVal hy ch r col =
      tensorValToTensorLogical inDims txVal hx
        ⟨flat / inHw, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
        ⟨(flat % inHw) / inDims.w, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ hInHwPos)⟩
        ⟨(flat % inHw) % inDims.w, Nat.mod_lt _ hInPos.2.2⟩ := by
  unfold evalReshape at hEv
  rcases option_dite_some hEv with ⟨_, hEv⟩
  rcases option_ite_some_none hEv with ⟨_, hEv⟩
  cases hEv
  dsimp only [tensorValToTensorLogical]; congr 1; apply Fin.ext; dsimp only
  have hFlatEq : flatIdx4D outDims ch.val r.val col.val = (ch.val * outDims.h + r.val) * outDims.w + col.val := by
    unfold flatIdx4D; rw [Nat.add_mul, Nat.mul_assoc]
  have hFlatLt : (ch.val * outDims.h + r.val) * outDims.w + col.val < inDims.c * (inDims.h * inDims.w) := by
    rw [← Nat.mul_assoc, hCount]; exact mul_add_lt_mul (mul_add_lt_mul ch.isLt r.isLt) col.isLt
  rw [hFlatEq, flatIdx4D_recomb inDims hInPos hFlatLt]

private theorem unflatten_cons {d : Nat} {ds : List Nat} {i rem : Nat} (hrem : rem < shapeProd ds) :
    unflatten (d :: ds) (i * shapeProd ds + rem) = i :: unflatten ds rem := by
  simp only [unflatten, mul_add_div hrem, mul_add_mod hrem]
private theorem unflatten_singleton (d i : Nat) : unflatten [d] i = [i] := by simp only [unflatten, shapeProd, Nat.div_one]
private theorem unflatten_flatIdx4D_mv (d : TensorDims) (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    unflatten [1, d.c, d.h, d.w] (flatIdx4D d ch.val r.val col.val) = [0, ch.val, r.val, col.val] := by
  have h1 : r.val * d.w + col.val < d.h * (d.w * 1) := by rw [Nat.mul_one]; exact mul_add_lt_mul r.isLt col.isLt
  have h2 : ch.val * (d.h * d.w) + (r.val * d.w + col.val) < d.c * (d.h * (d.w * 1)) := by
    rw [Nat.mul_one]; exact mul_add_lt_mul ch.isLt (mul_add_lt_mul r.isLt col.isLt)
  rw [show flatIdx4D d ch.val r.val col.val = 0 * shapeProd [d.c, d.h, d.w] + (ch.val * (d.h * d.w) + (r.val * d.w + col.val)) by
    simp only [flatIdx4D, Nat.zero_mul, Nat.zero_add, Nat.add_assoc],
    unflatten_cons h2, show ch.val * (d.h * d.w) = ch.val * shapeProd [d.h, d.w] by simp only [shapeProd, Nat.mul_one],
    unflatten_cons h1, show r.val * d.w = r.val * shapeProd [d.w] by simp only [shapeProd, Nat.mul_one],
    unflatten_cons (by simp only [shapeProd, Nat.mul_one]; exact col.isLt), unflatten_singleton]

theorem unflatten_flatIdx4D_3d_mv {h0 r0 c0 : Nat} (bi : Fin h0) (ri : Fin r0) (ci : Fin c0) :
    unflatten [h0, r0, c0] (flatIdx4D { c := h0 * r0, h := 1, w := c0 } (bi.val * r0 + ri.val) 0 ci.val) =
      [bi.val, ri.val, ci.val] := by
  have h1 : ri.val * c0 + ci.val < r0 * (c0 * 1) := by rw [Nat.mul_one]; exact mul_add_lt_mul ri.isLt ci.isLt
  rw [show flatIdx4D { c := h0 * r0, h := 1, w := c0 } (bi.val * r0 + ri.val) 0 ci.val =
      bi.val * shapeProd [r0, c0] + (ri.val * c0 + ci.val) by
    simp only [flatIdx4D, shapeProd, Nat.one_mul, Nat.zero_mul, Nat.mul_one, Nat.add_zero, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc],
    unflatten_cons h1, show ri.val * c0 = ri.val * shapeProd [c0] by simp only [shapeProd, Nat.mul_one],
    unflatten_cons (by simp only [shapeProd, Nat.mul_one]; exact ci.isLt), unflatten_singleton]

theorem unflatten_flatIdx4D_2d_mv {c0 : Nat} (ci : Fin c0) :
    unflatten [1, c0] (flatIdx4D { c := c0, h := 1, w := 1 } ci.val 0 0) = [0, ci.val] := by
  rw [show flatIdx4D { c := c0, h := 1, w := 1 } ci.val 0 0 = 0 * shapeProd [c0] + ci.val by
    simp only [flatIdx4D, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero],
    unflatten_cons (by simp only [shapeProd, Nat.mul_one]; exact ci.isLt), unflatten_singleton]

private theorem evalTranspose_pixel_general
    {inDims outDims : TensorDims} {perm : Array Nat} {txVal tyVal : TensorVal UInt16}
    (hxL : logicalToDims? txVal.shape = some inDims) (hyL : logicalToDims? tyVal.shape = some outDims)
    (hEv : evalTranspose perm txVal = some tyVal)
    (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w)
    (outCoords inCoords : List Nat)
    (hUnf : unflatten tyVal.shape (flatIdx4D outDims ch.val r.val col.val) = outCoords)
    (hMap : (List.range txVal.shape.length).map (fun a => outCoords.getD ((invPerm perm).getD a 0) 0) = inCoords)
    (inCh : Fin inDims.c) (inR : Fin inDims.h) (inCol : Fin inDims.w)
    (hFlat : flatIndex txVal.shape inCoords = flatIdx4D inDims inCh.val inR.val inCol.val) :
    tensorValToTensorLogical outDims tyVal hyL ch r col =
      tensorValToTensorLogical inDims txVal hxL inCh inR inCol := by
  unfold evalTranspose at hEv
  rcases option_ite_some_none hEv with ⟨_, hEv⟩
  rcases option_dite_some hEv with ⟨_, hEv⟩
  cases hEv
  have hFlt : flatIndex txVal.shape inCoords < shapeProd txVal.shape :=
    hFlat ▸ flatIdx4D_lt_of_logicalToDims hxL inCh inR inCol
  dsimp only [tensorValToTensorLogical]; rw [hUnf, hMap]; simp only [hFlt, ↓reduceDIte]
  congr 1; exact Fin.ext hFlat

theorem evalTranspose_pixel_eq
    {inDims outDims : TensorDims} {perm : Array Nat}
    {txVal tyVal : TensorVal UInt16}
    (hx : txVal.shape = [1, inDims.c, inDims.h, inDims.w])
    (hy : tyVal.shape = [1, outDims.c, outDims.h, outDims.w])
    (hxL : logicalToDims? txVal.shape = some inDims)
    (hyL : logicalToDims? tyVal.shape = some outDims)
    (hSz : perm.size = 4) (h0 : perm[0]! = 0) (hV : isValidPerm perm = true)
    (hOutC : outDims.c = dimAt inDims perm[1]!)
    (hOutH : outDims.h = dimAt inDims perm[2]!)
    (hOutW : outDims.w = dimAt inDims perm[3]!)
    (hEv : evalTranspose perm txVal = some tyVal)
    (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) :
    let inC := transposeReadCoord perm ch.val r.val col.val 1
    let inH := transposeReadCoord perm ch.val r.val col.val 2
    let inW := transposeReadCoord perm ch.val r.val col.val 3
    tensorValToTensorLogical outDims tyVal hyL ch r col =
      if hc : inC < inDims.c ∧ inH < inDims.h ∧ inW < inDims.w then
        tensorValToTensorLogical inDims txVal hxL ⟨inC, hc.1⟩ ⟨inH, hc.2.1⟩ ⟨inW, hc.2.2⟩
      else 0x0000 := by
  have hCases := validPerm4_cases_mv hSz h0 hV
  have hBounds : transposeReadCoord perm ch.val r.val col.val 1 < inDims.c ∧
      transposeReadCoord perm ch.val r.val col.val 2 < inDims.h ∧
      transposeReadCoord perm ch.val r.val col.val 3 < inDims.w := by
    have ltEq : ∀ {a b c : Nat}, a < b → b = c → a < c := fun h he => he ▸ h
    have hch := ch.isLt; have hr := r.isLt; have hcol := col.isLt
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨ltEq (by assumption) (by assumption), ltEq (by assumption) (by assumption), ltEq (by assumption) (by assumption)⟩
  simp only [hBounds, and_self, ↓reduceDIte]
  exact evalTranspose_pixel_general hxL hyL hEv ch r col
    [0, ch.val, r.val, col.val]
    [0, transposeReadCoord perm ch.val r.val col.val 1, transposeReadCoord perm ch.val r.val col.val 2, transposeReadCoord perm ch.val r.val col.val 3]
    (by rw [hy]; exact unflatten_flatIdx4D_mv outDims ch r col)
    (by rw [hx]; rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    ⟨_, hBounds.1⟩ ⟨_, hBounds.2.1⟩ ⟨_, hBounds.2.2⟩
    (by rw [hx]; simp only [flatIndex, shapeProd, flatIdx4D, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.add_assoc])

theorem evalTranspose_2d_id_pixel_eq
    {c0 : Nat} {txVal tyVal : TensorVal UInt16}
    (hx : txVal.shape = [1, c0]) (hy : tyVal.shape = [1, c0])
    (hxL : logicalToDims? txVal.shape = some { c := c0, h := 1, w := 1 })
    (hyL : logicalToDims? tyVal.shape = some { c := c0, h := 1, w := 1 })
    (hEv : evalTranspose #[0, 1] txVal = some tyVal)
    (ch : Fin c0) (r : Fin 1) (col : Fin 1) :
    tensorValToTensorLogical { c := c0, h := 1, w := 1 } tyVal hyL ch r col =
      tensorValToTensorLogical { c := c0, h := 1, w := 1 } txVal hxL ch r col := by
  have hr0 : r.val = 0 := Nat.lt_one_iff.mp r.isLt
  have hcol0 : col.val = 0 := Nat.lt_one_iff.mp col.isLt
  exact evalTranspose_pixel_general hxL hyL hEv ch r col [0, ch.val] [0, ch.val]
    (by rw [hy, hr0, hcol0]; exact unflatten_flatIdx4D_2d_mv ch)
    (by rw [hx]; rfl) ch r col
    (by rw [hx, hr0, hcol0]; simp only [flatIndex, shapeProd, flatIdx4D, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero])

theorem evalTranspose_3d_id_pixel_eq
    {h0 r0 c0 : Nat} {txVal tyVal : TensorVal UInt16}
    (hx : txVal.shape = [h0, r0, c0]) (hy : tyVal.shape = [h0, r0, c0])
    (hxL : logicalToDims? txVal.shape = some { c := h0 * r0, h := 1, w := c0 })
    (hyL : logicalToDims? tyVal.shape = some { c := h0 * r0, h := 1, w := c0 })
    (hEv : evalTranspose #[0, 1, 2] txVal = some tyVal)
    (ch : Fin (h0 * r0)) (r : Fin 1) (col : Fin c0) :
    tensorValToTensorLogical { c := h0 * r0, h := 1, w := c0 } tyVal hyL ch r col =
      tensorValToTensorLogical { c := h0 * r0, h := 1, w := c0 } txVal hxL ch r col := by
  have hr0 : r.val = 0 := Nat.lt_one_iff.mp r.isLt
  have hRPos : 0 < r0 := Nat.pos_of_ne_zero fun h => by
    have h0' : h0 * r0 = 0 := by rw [h, Nat.mul_zero]
    exact Nat.not_lt_zero ch.val (h0' ▸ ch.isLt)
  have hRec : ch.val / r0 * r0 + ch.val % r0 = ch.val := by rw [Nat.mul_comm, Nat.div_add_mod]
  exact evalTranspose_pixel_general hxL hyL hEv ch r col
    [ch.val / r0, ch.val % r0, col.val] [ch.val / r0, ch.val % r0, col.val]
    (by rw [hy, hr0]; have h0' := unflatten_flatIdx4D_3d_mv ⟨ch.val / r0, (Nat.div_lt_iff_lt_mul hRPos).mpr ch.isLt⟩ ⟨ch.val % r0, Nat.mod_lt _ hRPos⟩ col; rwa [hRec] at h0')
    (by rw [hx]; rfl) ch r col
    (by rw [hx, hr0]; simp only [flatIndex, shapeProd, flatIdx4D, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
        rw [← Nat.add_assoc, ← Nat.mul_assoc, ← Nat.add_mul, hRec])

theorem evalTranspose_3d_021_pixel_eq
    {h0 r0 c0 : Nat} {txVal tyVal : TensorVal UInt16}
    (hx : txVal.shape = [h0, r0, c0]) (hy : tyVal.shape = [h0, c0, r0])
    (hxL : logicalToDims? txVal.shape = some { c := h0 * r0, h := 1, w := c0 })
    (hyL : logicalToDims? tyVal.shape = some { c := h0 * c0, h := 1, w := r0 })
    (hEv : evalTranspose #[0, 2, 1] txVal = some tyVal)
    (bi : Fin h0) (ci : Fin c0) (ri : Fin r0) :
    have hOutCh : bi.val * c0 + ci.val < h0 * c0 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left ci.isLt _) (Nat.succ_mul bi.val c0 ▸ Nat.mul_le_mul_right c0 bi.isLt)
    have hInCh : bi.val * r0 + ri.val < h0 * r0 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left ri.isLt _) (Nat.succ_mul bi.val r0 ▸ Nat.mul_le_mul_right r0 bi.isLt)
    tensorValToTensorLogical { c := h0 * c0, h := 1, w := r0 } tyVal hyL ⟨bi.val * c0 + ci.val, hOutCh⟩ ⟨0, Nat.zero_lt_one⟩ ri =
      tensorValToTensorLogical { c := h0 * r0, h := 1, w := c0 } txVal hxL ⟨bi.val * r0 + ri.val, hInCh⟩ ⟨0, Nat.zero_lt_one⟩ ci :=
  evalTranspose_pixel_general hxL hyL hEv ⟨bi.val * c0 + ci.val, mul_add_lt_mul bi.isLt ci.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ri
    [bi.val, ci.val, ri.val] [bi.val, ri.val, ci.val]
    (by rw [hy]; exact unflatten_flatIdx4D_3d_mv bi ci ri)
    (by rw [hx]; rfl) ⟨bi.val * r0 + ri.val, mul_add_lt_mul bi.isLt ri.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ci
    (by rw [hx]; simp only [flatIndex, shapeProd, flatIdx4D, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
        rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc])


end Vane.Proofs
