module

import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimExtendedBase
import Vane.Proofs.E2E.SimExtendedRuntime.State
import Vane.Proofs.E2E.SimTensorOpsHelpers.Bridged
import Vane.Proofs.E2E.SimTensorOpsHelpers.Concat2D
import Vane.Proofs.E2E.SimTensorOpsHelpers.Const
import Vane.Proofs.E2E.SimExtendedHelpers
import Vane.Proofs.E2E.SimHelpers
public import Vane.Proofs.E2E.SimExtendedOps.Core

public section

/-!
# SimExtendedRuntime.Gather (`Vane.Proofs.E2E.SimExtendedRuntime.Gather`)

Activation `Gather` simulation (`lowerGatherAct_sim`), split from `SimExtendedRuntime`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 5. `lowerGatherAct_sim`
-- ============================================================================

private theorem normalizeGatherIndicesAux_props {axDim : Nat} :
    ∀ (raw : List Int) (norm : List Nat),
      normalizeGatherIndicesAux axDim raw = .ok norm →
      norm.length = raw.length ∧ ∀ x ∈ norm, x < axDim
  | [], norm, h => by cases h; exact ⟨rfl, fun _ hm => by cases hm⟩
  | v :: rest, norm, h => by
    unfold normalizeGatherIndicesAux at h
    dsimp only at h
    let vn : Int := if v < 0 then v + (axDim : Int) else v
    by_cases hBad : (decide (vn < 0) || decide (vn ≥ (axDim : Int))) = true
    · simp only [vn, hBad, ↓reduceIte] at h; cases h
    · have hGood := Bool.eq_false_iff.mpr hBad
      simp only [vn, hGood, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨tl, hTl, hP⟩ := except_bind_ok h; cases hP
      obtain ⟨hLen, hMem⟩ := normalizeGatherIndicesAux_props rest tl hTl
      have hLt : vn.toNat < axDim := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hGood; omega
      refine ⟨by simp [hLen], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hLt
      · exact hMem x hx'

private theorem gather_canon4_k_split {α : Type} {inShape : List Nat} {ax : Nat}
    {k : (Nat × Nat × Nat × Nat) → Except String α} {v : α}
    (h : (match inShape with
          | [1, c, h, w] => pure (c, h, w, ax) >>= k
          | [d0, d1, d2] => pure (d0, d1, d2, ax + 1) >>= k
          | [1, c] => if ax == 0 then pure (1, 1, c, 2) >>= k else pure (c, 1, 1, 1) >>= k
          | [m, k0] => pure (1, m, k0, ax + 2) >>= k
          | _ => throw s!"lowerOnnxToCore: activation Gather unsupported input shape {inShape}" >>= k) = Except.ok v) :
    ∃ c h w ax4,
      ((inShape = [1, c, h, w] ∧ ax4 = ax) ∨
       (inShape = [c, h, w] ∧ ax4 = ax + 1) ∨
       (inShape = [1, w] ∧ ax = 0 ∧ c = 1 ∧ h = 1 ∧ ax4 = 2) ∨
       (inShape = [1, c] ∧ ax ≠ 0 ∧ h = 1 ∧ w = 1 ∧ ax4 = 1) ∨
       (inShape = [h, w] ∧ c = 1 ∧ ax4 = ax + 2)) ∧
      k (c, h, w, ax4) = Except.ok v := by
  split at h
  · exact ⟨_, _, _, _, Or.inl ⟨rfl, rfl⟩, h⟩
  · exact ⟨_, _, _, _, Or.inr (Or.inl ⟨rfl, rfl⟩), h⟩
  · rename_i c'
    by_cases hAx0 : ax = 0
    · simp only [hAx0, beq_self_eq_true, ↓reduceIte] at h
      exact ⟨1, 1, c', 2, Or.inr (Or.inr (Or.inl ⟨rfl, hAx0, rfl, rfl, rfl⟩)), h⟩
    · have hAx0F : (ax == 0) = false := beq_false_of_ne hAx0
      simp only [hAx0F, Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨c', 1, 1, 1, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hAx0, rfl, rfl, rfl⟩))), h⟩
  · exact ⟨1, _, _, _, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))), h⟩
  · cases h

private theorem gather_fast_or_gen_split {α : Type}
    {inShape : List Nat} {ax : Nat} {idxSh : List Nat} {normIdx : List Nat}
    {fFast : Nat → Nat → Except String α} {kGen : Except String α} {v : α}
    (h : (match inShape, ax, idxSh, normIdx with
          | [1, _, k], 1, [], [sel] => fFast k sel
          | _, _, _, _ => kGen) = Except.ok v) :
    (∃ m k sel, inShape = [1, m, k] ∧ ax = 1 ∧ idxSh = [] ∧ normIdx = [sel] ∧ fFast k sel = Except.ok v) ∨
    kGen = Except.ok v := by
  split at h
  · exact Or.inl ⟨_, _, _, rfl, rfl, rfl, rfl, h⟩
  · exact Or.inr h

private theorem evalSlice_3d_axis1 {m k sel : Nat} (hm : 0 < m) (hk : 0 < k) (hSel : sel < m)
    (t : TensorVal UInt16) (hSh : t.shape = [1, m, k]) :
    ∃ y : TensorVal UInt16,
      evalSlice #[0, sel, 0] #[1, sel + 1, k] #[1, 1, 1] t = some y ∧
      y.shape = [1, 1, k] ∧
      ∀ (ki : Nat) (h1 : ki < shapeProd y.shape) (h2 : sel * k + ki < shapeProd t.shape),
        y.data ⟨ki, h1⟩ = t.data ⟨sel * k + ki, h2⟩ := by
  have hDim1 : sliceAxisDim sel (sel + 1) 1 = 1 := by
    unfold sliceAxisDim
    have hF : (1 == 0 || decide (sel + 1 ≤ sel)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by decide, by omega⟩
    simp only [hF, Bool.false_eq_true, ↓reduceIte]; omega
  have hDimFull : ∀ d, 0 < d → sliceAxisDim 0 d 1 = d := by
    intro d hd; unfold sliceAxisDim
    have hF : (1 == 0 || decide (d ≤ 0)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by decide, by omega⟩
    simp only [hF, Bool.false_eq_true, ↓reduceIte]; omega
  have hVal : validSliceParams t.shape #[0, sel, 0] #[1, sel + 1, k] #[1, 1, 1] = true := by
    rw [hSh]; unfold validSliceParams
    rw [show List.range ([1, m, k] : List Nat).length = [0, 1, 2] from rfl]
    simp only [List.length_cons, List.length_nil, List.size_toArray, List.all_cons, List.all_nil,
      Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, List.getD_cons_zero, List.getD_cons_succ,
      show (#[0, sel, 0] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, sel, 0] : Array Nat).getD 1 0 = sel from rfl,
      show (#[0, sel, 0] : Array Nat).getD 2 0 = 0 from rfl,
      show (#[1, sel + 1, k] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, sel + 1, k] : Array Nat).getD 1 0 = sel + 1 from rfl,
      show (#[1, sel + 1, k] : Array Nat).getD 2 0 = k from rfl,
      show (#[1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
      show (#[1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl]
    refine ⟨⟨⟨rfl, rfl⟩, rfl⟩, ?_⟩; omega
  have hPos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hm, hk]
  have hNInPos : 0 < shapeProd t.shape := by rw [hSh]; simp [shapeProd, hm, hk]
  have hSlSh : sliceShape t.shape #[0, sel, 0] #[1, sel + 1, k] #[1, 1, 1] = [1, 1, k] := by
    rw [hSh]; unfold sliceShape
    rw [show List.range ([1, m, k] : List Nat).length = [0, 1, 2] from rfl]
    simp only [List.map_cons, List.map_nil,
      show (#[0, sel, 0] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, sel, 0] : Array Nat).getD 1 0 = sel from rfl,
      show (#[0, sel, 0] : Array Nat).getD 2 0 = 0 from rfl,
      show (#[1, sel + 1, k] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, sel + 1, k] : Array Nat).getD 1 0 = sel + 1 from rfl,
      show (#[1, sel + 1, k] : Array Nat).getD 2 0 = k from rfl,
      show (#[1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
      show (#[1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl,
      hDim1, hDimFull 1 Nat.zero_lt_one, hDimFull k hk]
  unfold evalSlice; rw [hVal, hPos]; simp only [Bool.and_self, ↓reduceIte, dite_eq_left hNInPos]
  refine ⟨_, rfl, hSlSh, fun ki h1 h2 => ?_⟩
  have hKiLt : ki < k := by rw [hSlSh] at h1; simpa [shapeProd] using h1
  dsimp only
  have hFl : flatIndex t.shape ((List.range t.shape.length).map fun i =>
      #[0, sel, 0].getD i 0 + (unflatten (sliceShape t.shape #[0, sel, 0] #[1, sel + 1, k] #[1, 1, 1]) ki).getD i 0 *
        #[1, 1, 1].getD i 0) = sel * k + ki := by
    rw [hSlSh, hSh]
    rw [show List.range ([1, m, k] : List Nat).length = [0, 1, 2] from rfl]
    simp only [unflatten, shapeProd, Nat.one_mul, Nat.mul_one, Nat.div_one,
      Nat.div_eq_of_lt hKiLt, Nat.mod_eq_of_lt hKiLt, List.map_cons, List.map_nil,
      List.getD_cons_zero, List.getD_cons_succ,
      show (#[0, sel, 0] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, sel, 0] : Array Nat).getD 1 0 = sel from rfl,
      show (#[0, sel, 0] : Array Nat).getD 2 0 = 0 from rfl,
      show (#[1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
      show (#[1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl,
      flatIndex, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.mul_one]
  simp only [hFl, h2, ↓reduceDIte]

theorem lowerGatherAct_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hNotI64 : (nd.inputs.size >= 1 && (onnxInt64EnvLookup st.int64Inits nd.inputs[0]!).isSome) = false)
    (hOp : nd.opType = "Gather")
    (hStep : lowerGatherAct st nd = .ok (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerGatherAct at hStep
  obtain ⟨hIO, h1⟩ := except_ite_throw_any hStep
  obtain ⟨rawAxis, hRawAx, h2⟩ := except_bind_ok h1
  have hOut1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hIn2 : nd.inputs.size = 2 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.1
  have hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
    (isNameBoundInState_false_parts (hOutProps nd.outputs[0]! (by rw [array_toList_singleton hOut1]; simp)).2).1
  have hNotI640 : (onnxInt64EnvLookup evalSt.int64Inits nd.inputs[0]!).isSome = false := by
    rw [← hRel.int64InitsEq]
    have hG1 : nd.inputs.size ≥ 1 := by omega
    rw [decide_eq_true hG1, Bool.true_and] at hNotI64
    exact hNotI64
  cases hIdx : onnxInt64EnvLookup st.int64Inits nd.inputs[1]! with
  | none => simp [hIdx] at h2
  | some idxSpec =>
    simp only [hIdx] at h2
    obtain ⟨hIdxRk, h3⟩ := except_ite_prop_throw_any h2
    have hIdxLe1 : idxSpec.shape.length ≤ 1 := Nat.le_of_not_lt hIdxRk
    have hIdxE : onnxInt64EnvLookup evalSt.int64Inits nd.inputs[1]! = some idxSpec := by
      rw [← hRel.int64InitsEq]; exact hIdx
    -- Branch A: rank-5 symbolic view collapse
    cases hSv : lookupSymView st.symViews nd.inputs[0]! with
    | some sv =>
      simp only [hSv] at h3
      cases sv with
      | packedReshape _ _ _ _ _ _ | packedSliced _ _ _ _ _ _ _ _ | flatView _ _ _ => cases h3
      | packedPermuted baseVid baseSh s k h dh batchFirst swapSH =>
        dsimp only at h3
        obtain ⟨hAxBnd, h4⟩ := except_ite_throw_any h3
        obtain ⟨hExpAx, h5⟩ := except_ite_throw_any h4
        obtain ⟨normIdx, hNorm, h6⟩ := except_bind_ok h5
        cases normIdx with
        | nil => cases h6
        | cons sel restN =>
          cases restN with
          | cons _ _ => cases h6
          | nil =>
            dsimp only at h6
            obtain ⟨hOutDimsN, h7⟩ := except_ite_throw_any h6
            obtain ⟨pC, hEmC, hPure⟩ := except_bind_ok h7
            rcases pC with ⟨nv1, outVid, ndsC⟩
            dsimp only at hPure
            cases hPure
            have hOutDimsSome : (onnxShapeToDims? (if swapSH then [1, h, s, dh] else [1, s, h, dh])).isSome = true := by
              cases hX : onnxShapeToDims? (if swapSH then [1, h, s, dh] else [1, s, h, dh]) <;> simp [hX] at hOutDimsN ⊢
            obtain ⟨tvSv, hOnnxSv, hSvValid, _⟩ := hRel.symValid nd.inputs[0]! _ hSv
            rcases hSvValid with ⟨hTvSvSh, hs, hk, hh, hdh, hBSh, hBaseLt, _, baseTv, hBaseCore, hBaseTvSh, hPermData⟩
            have hBaseTvSh2 : baseTv.shape = [1, s, k * h * dh] ∨ baseTv.shape = [1, 1, s, k * h * dh] := by
              cases hBSh with
              | inl h1 => rw [h1] at hBaseTvSh; exact Or.inl hBaseTvSh
              | inr h2 => rw [h2] at hBaseTvSh; exact Or.inr hBaseTvSh
            obtain ⟨_, hSelBnd⟩ := normalizeGatherIndicesAux_props idxSpec.values.toList [sel] hNorm
            have hSelLt : sel < k := hSelBnd sel List.mem_cons_self
            obtain ⟨yCore, envCore', hLe1, hOutLt, hNoLut, hEvCore, hCoreOut, hLo, hHi, hYCoreSh, hYCoreData⟩ :=
              emitPackedRank5Collapse4D_sim hEmC hs hk hh hdh hSelLt hBaseTvSh2 hBaseLt hBaseCore
            have hIdxEmpty : idxSpec.shape = [] := by
              simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false', List.isEmpty_iff] at hExpAx
              exact hExpAx.2
            have hAxEq : (if rawAxis < 0 then rawAxis + (5 : Int) else rawAxis).toNat = if batchFirst then 1 else 0 := by
              simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hExpAx; exact hExpAx.1
            -- Show `evalOnnxGatherAct` produces `yCore` bit-for-bit!
            have hOutShEq : tvSv.shape.take (if batchFirst then 1 else 0) ++ idxSpec.shape ++
                tvSv.shape.drop ((if batchFirst then 1 else 0) + 1) = (if swapSH then [1, h, s, dh] else [1, s, h, dh]) := by
              rw [hTvSvSh, hIdxEmpty]; cases batchFirst <;> cases swapSH <;> rfl
            have hNInPos : 0 < shapeProd tvSv.shape := by
              rw [hTvSvSh]; cases batchFirst <;> cases swapSH <;> simp [OnnxSymView.shape, shapeProd, hs, hk, hh, hdh]
            have hOutPos : (if swapSH then [1, h, s, dh] else [1, s, h, dh]).all (· > 0) = true := by
              cases swapSH <;> simp [hs, hh, hdh]
            have hAxDim : tvSv.shape.getD (if batchFirst then 1 else 0) 0 = k := by
              rw [hTvSvSh]; cases batchFirst <;> cases swapSH <;> rfl
            have hRk5 : tvSv.shape.length = 5 := by
              rw [hTvSvSh]; cases batchFirst <;> cases swapSH <;> rfl
            have hPostSize : shapeProd (tvSv.shape.drop ((if batchFirst then 1 else 0) + 1)) = h * s * dh := by
              rw [hTvSvSh]; cases batchFirst <;> cases swapSH <;>
                simp [OnnxSymView.shape, shapeProd, Nat.mul_comm, Nat.mul_left_comm]
            have hAxBnd' : (decide ((if rawAxis < 0 then rawAxis + ((5 : Nat) : Int) else rawAxis) < 0) ||
                decide ((if rawAxis < 0 then rawAxis + ((5 : Nat) : Int) else rawAxis) ≥ ((5 : Nat) : Int))) = false := hAxBnd
            have hAxEq' : (if rawAxis < 0 then rawAxis + ((5 : Nat) : Int) else rawAxis).toNat = if batchFirst then 1 else 0 := hAxEq
            have hEvalAct : evalOnnxGatherAct evalSt nd = .ok { evalSt with env := (nd.outputs[0]!, yCore) :: evalSt.env } := by
              unfold evalOnnxGatherAct
              simp only [bind, Except.bind, pure, Except.pure, hIO, hRawAx, hOnnxSv, hIdxE, hIdxRk,
                hRk5, show (5 == 0) = false from rfl, hAxBnd', hAxEq', hAxDim, hNorm,
                hOutShEq, hOutPos, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hNInPos, ↓reduceDIte]
              apply congrArg (fun tv => (Except.ok { evalSt with env := (nd.outputs[0]!, tv) :: evalSt.env } : Except String OnnxEvalState))
              apply tensorVal_ext_u16
              · dsimp only; rw [hRk5, hAxEq', hOutShEq, hYCoreSh]
              · intro i hi1 hi2
                have hPPos : 0 < h * s * dh := Nat.mul_pos (Nat.mul_pos hh hs) hdh
                have hPNe : (h * s * dh == 0) = false := beq_false_of_ne (Nat.ne_of_gt hPPos)
                dsimp only
                simp only [hPostSize, hIdxEmpty, shapeProd, Nat.mod_one, Nat.div_one,
                  hPNe, show (1 == 0) = false from rfl, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                have hILt : i < h * s * dh := by
                  have h2' : i < shapeProd (if swapSH then [1, h, s, dh] else [1, s, h, dh]) := hYCoreSh ▸ hi2
                  cases swapSH <;> (simp only [↓reduceIte, Bool.false_eq_true] at h2'; simpa [shapeProd, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h2')
                simp only [Nat.mod_eq_of_lt hILt, Nat.div_eq_of_lt hILt, Nat.zero_mul, Nat.zero_add,
                  show (#[sel] : Array Nat).getD 0 0 = sel from rfl]
                have hFlatSvLt : sel * (h * s * dh) + i < shapeProd tvSv.shape := by
                  have hProdSv : shapeProd tvSv.shape = k * (h * s * dh) := by
                    rw [hTvSvSh]; cases batchFirst <;> cases swapSH <;> simp [OnnxSymView.shape, shapeProd, Nat.mul_comm, Nat.mul_left_comm]
                  rw [hProdSv]
                  have hMul : (sel + 1) * (h * s * dh) ≤ k * (h * s * dh) := Nat.mul_le_mul_right _ hSelLt
                  rw [Nat.add_mul, Nat.one_mul] at hMul; omega
                simp only [hFlatSvLt, ↓reduceDIte]
                cases swapSH with
                | true =>
                  obtain ⟨hi, si, di, hHi, hSi, hDi, _, hFl⟩ := unflatten_4d_coords' hh hs hdh (hYCoreSh ▸ hi2)
                  have hIEq : i = (hi * s + si) * dh + di := by
                    rw [← hFl, flatIndex_4d_eq', Nat.add_mul, Nat.mul_assoc]
                  have hOutSv : sel * (h * s * dh) + i = ((sel * h + hi) * s + si) * dh + di := by
                    rw [hIEq]; simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
                  have hInBaseLt : ((si * k + sel) * h + hi) * dh + di < shapeProd baseTv.shape := by
                    have hProdB : shapeProd baseTv.shape = s * k * h * dh := by
                      rcases hBaseTvSh2 with hB | hB <;> rw [hB] <;> simp [shapeProd, Nat.mul_assoc]
                    rw [hProdB]
                    have h1' : hi * dh + di < h * dh := by
                      have := Nat.mul_le_mul_right dh (Nat.succ_le_of_lt hHi); rw [Nat.succ_mul] at this; omega
                    have h2' : (si * k + sel) < s * k := by
                      have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hSi); rw [Nat.succ_mul] at this; omega
                    have h3' := Nat.mul_le_mul_right (h * dh) (Nat.succ_le_of_lt h2')
                    rw [Nat.succ_mul] at h3'
                    have : ((si * k + sel) * h + hi) * dh + di = (si * k + sel) * (h * dh) + (hi * dh + di) := by
                      simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
                    have : s * k * h * dh = (s * k) * (h * dh) := by simp [Nat.mul_assoc]
                    omega
                  have h1p := hPermData sel si hi di hSelLt hSi hHi hDi (by rwa [← hOutSv]) hInBaseLt
                  have h2p := hYCoreData si hi di hSi hHi hDi (by rwa [← hIEq]) hInBaseLt
                  simp only [↓reduceIte] at h1p h2p
                  have hEq1 : (⟨sel * (h * s * dh) + i, hFlatSvLt⟩ : Fin (shapeProd tvSv.shape)) =
                      ⟨((sel * h + hi) * s + si) * dh + di, by rwa [← hOutSv]⟩ := Fin.ext hOutSv
                  have hEq2 : (⟨i, hi2⟩ : Fin (shapeProd yCore.shape)) =
                      ⟨(hi * s + si) * dh + di, by rwa [← hIEq]⟩ := Fin.ext hIEq
                  rw [hEq1, h1p, hEq2, h2p]
                | false =>
                  obtain ⟨si, hi, di, hSi, hHi, hDi, _, hFl⟩ := unflatten_4d_coords' hs hh hdh (hYCoreSh ▸ hi2)
                  have hIEq : i = (si * h + hi) * dh + di := by
                    rw [← hFl, flatIndex_4d_eq', Nat.add_mul, Nat.mul_assoc]
                  have hOutSv : sel * (h * s * dh) + i = ((sel * s + si) * h + hi) * dh + di := by
                    rw [hIEq]; simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
                    rw [Nat.mul_left_comm h s dh]
                  have hInBaseLt : ((si * k + sel) * h + hi) * dh + di < shapeProd baseTv.shape := by
                    have hProdB : shapeProd baseTv.shape = s * k * h * dh := by
                      rcases hBaseTvSh2 with hB | hB <;> rw [hB] <;> simp [shapeProd, Nat.mul_assoc]
                    rw [hProdB]
                    have h1' : hi * dh + di < h * dh := by
                      have := Nat.mul_le_mul_right dh (Nat.succ_le_of_lt hHi); rw [Nat.succ_mul] at this; omega
                    have h2' : (si * k + sel) < s * k := by
                      have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hSi); rw [Nat.succ_mul] at this; omega
                    have h3' := Nat.mul_le_mul_right (h * dh) (Nat.succ_le_of_lt h2')
                    rw [Nat.succ_mul] at h3'
                    have : ((si * k + sel) * h + hi) * dh + di = (si * k + sel) * (h * dh) + (hi * dh + di) := by
                      simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
                    have : s * k * h * dh = (s * k) * (h * dh) := by simp [Nat.mul_assoc]
                    omega
                  have h1p := hPermData sel si hi di hSelLt hSi hHi hDi (by rwa [← hOutSv]) hInBaseLt
                  have h2p := hYCoreData si hi di hSi hHi hDi (by rwa [← hIEq]) hInBaseLt
                  simp only [Bool.false_eq_true, ↓reduceIte] at h1p h2p
                  have hEq1 : (⟨sel * (h * s * dh) + i, hFlatSvLt⟩ : Fin (shapeProd tvSv.shape)) =
                      ⟨((sel * s + si) * h + hi) * dh + di, by rwa [← hOutSv]⟩ := Fin.ext hOutSv
                  have hEq2 : (⟨i, hi2⟩ : Fin (shapeProd yCore.shape)) =
                      ⟨(si * h + hi) * dh + di, by rwa [← hIEq]⟩ := Fin.ext hIEq
                  rw [hEq1, h1p, hEq2, h2p]
            have hEval : evalOnnxNodeExtended opset evalSt nd =
                .ok { evalSt with env := (nd.outputs[0]!, yCore) :: evalSt.env } := by
              unfold evalOnnxNodeExtended evalOnnxGatherExtended
              simp only [bind, Except.bind, hDom, Bool.false_eq_true, ↓reduceIte,
                hFreshEval, hOp, hIO, hNotI640, hIdxE, hIdxLe1, hEvalAct]
            have hLiftY : liftOnnxToCoreTensorVal yCore = yCore := by
              apply liftOnnxToCoreTensorVal_eq_self
              rw [hYCoreSh]; cases swapSH <;> rfl
            refine ⟨_, envCore', hEval, hEvCore, ?_, fun hNN => ⟨?_, ?_⟩⟩
            · exact lowerStateRel_add_mp_act hRel hFreshEnv hLe1 hOutLt hYCoreSh hOutDimsSome
                (hLiftY.symm ▸ hCoreOut) hLo (fun v hv => (hHi v hv).trans (hRel.freshCore v (Nat.le_trans hLe1 hv)))
            · rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLut]; exact hEvCore
            · obtain ⟨tv0, hO0, hNN0⟩ := hNN.2 nd.inputs[0]! _ hSv
              have hEq : tv0 = tvSv := Option.some.inj (hO0.symm.trans hOnnxSv)
              rw [hEq] at hNN0
              have hYCoreNN : ∀ idx, isF16NaN (yCore.data idx) = false := by
                intro idx
                have hPPos : 0 < h * s * dh := Nat.mul_pos (Nat.mul_pos hh hs) hdh
                have hILt : idx.val < h * s * dh := by
                  have hlt : idx.val < shapeProd (if swapSH then [1, h, s, dh] else [1, s, h, dh]) := hYCoreSh ▸ idx.isLt
                  cases swapSH <;> (simp only [↓reduceIte, Bool.false_eq_true] at hlt; simpa [shapeProd, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hlt)
                have hFlatSvLt : sel * (h * s * dh) + idx.val < shapeProd tvSv.shape := by
                  have hProdSv : shapeProd tvSv.shape = k * (h * s * dh) := by
                    rw [hTvSvSh]; cases batchFirst <;> cases swapSH <;> simp [OnnxSymView.shape, shapeProd, Nat.mul_comm, Nat.mul_left_comm]
                  rw [hProdSv]
                  have hMul := Nat.mul_le_mul_right (h * s * dh) (Nat.succ_le_of_lt hSelLt)
                  rw [Nat.succ_mul] at hMul; omega
                -- From hEvalAct, `yCore` is equal to the GatherAct tensor over `tvSv`
                have hValEq : yCore.data idx = tvSv.data ⟨sel * (h * s * dh) + idx.val, hFlatSvLt⟩ := by
                  unfold evalOnnxGatherAct at hEvalAct
                  simp only [bind, Except.bind, pure, Except.pure, hIO, hRawAx, hOnnxSv, hIdxE, hIdxRk,
                    hRk5, show (5 == 0) = false from rfl, hAxBnd', hAxEq', hAxDim, hNorm,
                    hOutShEq, hOutPos, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hNInPos, ↓reduceDIte] at hEvalAct
                  have hEqY := (Prod.mk.inj (List.cons.inj (congrArg OnnxEvalState.env (Except.ok.inj hEvalAct))).1).2
                  have hNotZ : (shapeProd (tvSv.shape.drop ((if batchFirst then 1 else 0) + 1)) == 0 || shapeProd idxSpec.shape == 0) = false := by
                    rw [hPostSize, hIdxEmpty]; simp [shapeProd, Nat.ne_of_gt hPPos]
                  have hDataEq : ∀ (t1 t2 : TensorVal UInt16) (he : t1 = t2) (i : Nat) (h1 : i < shapeProd t1.shape) (h2 : i < shapeProd t2.shape),
                      t1.data ⟨i, h1⟩ = t2.data ⟨i, h2⟩ := by
                    intro t1 t2 he; subst he; intros; rfl
                  have hShTvEq : (tvSv.shape.take (if rawAxis < 0 then rawAxis + ((tvSv.shape.length : Nat) : Int) else rawAxis).toNat ++ idxSpec.shape ++
                      tvSv.shape.drop ((if rawAxis < 0 then rawAxis + ((tvSv.shape.length : Nat) : Int) else rawAxis).toNat + 1)) = yCore.shape := by
                    rw [hRk5, hAxEq', hOutShEq, hYCoreSh]
                  have hD := hDataEq _ yCore hEqY idx.val (hShTvEq.symm ▸ idx.isLt) idx.isLt
                  rw [← hD]; dsimp only
                  have hPNe : (h * s * dh == 0) = false := beq_false_of_ne (Nat.ne_of_gt hPPos)
                  simp only [Bool.false_eq_true, ↓reduceIte, hPostSize, hIdxEmpty, shapeProd,
                    Nat.mod_one, Nat.div_one, Nat.mod_eq_of_lt hILt, Nat.div_eq_of_lt hILt,
                    Nat.zero_mul, Nat.zero_add, show (#[sel] : Array Nat).getD 0 0 = sel from rfl,
                    hFlatSvLt, ↓reduceDIte, hPNe, show (1 == 0) = false from rfl, Bool.or_self]
                rw [hValEq]; exact hNN0 _
              exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN hYCoreNN
    | none =>
      -- Branch B & C: standard activation in `st.mp`
      simp only [hSv] at h3
      obtain ⟨pIn, hAct, h4⟩ := except_bind_ok h3
      rcases pIn with ⟨inVid, inShape⟩
      dsimp only at h4
      obtain ⟨hRkNe0, h5⟩ := except_ite_throw_any h4
      obtain ⟨hAxBnd, h6⟩ := except_ite_throw_any h5
      obtain ⟨normIdx, hNorm, h7⟩ := except_bind_ok h6
      obtain ⟨hOutPosB, h8⟩ := except_ite_throw_any h7
      obtain ⟨hOutDimsN, h9⟩ := except_ite_throw_any h8
      obtain ⟨hNormNe, h10⟩ := except_ite_throw_any h9
      let ax := (if rawAxis < 0 then rawAxis + Int.ofNat inShape.length else rawAxis).toNat
      let preShape := inShape.take ax
      let postShape := inShape.drop (ax + 1)
      let outShape := preShape ++ idxSpec.shape ++ postShape
      have hOutDimsSome : (onnxShapeToDims? outShape).isSome = true := by
        cases hX : onnxShapeToDims? outShape with
        | none => change (onnxShapeToDims? outShape).isNone = false at hOutDimsN; rw [hX] at hOutDimsN; cases hOutDimsN
        | some _ => rfl
      have hLu := lookupActivation_ok hAct
      obtain ⟨hInLt, tvIn, hOnnxIn, hCoreIn, hTvSh, hInDimsFn⟩ := hRel.mpValid nd.inputs[0]! inVid inShape false hLu
      simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
      have hInPos : inShape.all (· > 0) = true :=
        onnxShapeToDims?_all_pos (Option.isSome_iff_exists.mp (hInDimsFn rfl)).choose_spec
      have hNInPos : 0 < shapeProd tvIn.shape := by
        rw [hTvSh]; exact shapeProd_pos_of_all_pos inShape hInPos
      have hOutPos : outShape.all (· > 0) = true := by
        cases h : outShape.all (· > 0) with
        | false => change (!outShape.all (· > 0)) = false at hOutPosB; rw [h] at hOutPosB; cases hOutPosB
        | true => rfl
      obtain ⟨hNormLen, hNormBnds⟩ := normalizeGatherIndicesAux_props idxSpec.values.toList normIdx hNorm
      have hNormNeNil : normIdx ≠ [] := by
        intro h; rw [h] at hNormNe; simp at hNormNe
      have hIdxSizeEq : shapeProd idxSpec.shape = normIdx.length := by
        rw [hNormLen, Array.length_toList, idxSpec.valuesSize]
      let ySpec : TensorVal UInt16 := {
        shape := outShape
        data := fun outIdx =>
          let idxSize := shapeProd idxSpec.shape
          let postSize := shapeProd postShape
          let axPostSize := inShape.getD ax 0 * postSize
          if postSize == 0 || idxSize == 0 then tvIn.data ⟨0, hNInPos⟩
          else
            let postIdx := outIdx.val % postSize
            let rem1 := outIdx.val / postSize
            let idxFlat := rem1 % idxSize
            let preIdx := rem1 / idxSize
            let sel := normIdx.toArray.getD idxFlat 0
            let inFlat := preIdx * axPostSize + sel * postSize + postIdx
            if hlt : inFlat < shapeProd tvIn.shape then tvIn.data ⟨inFlat, hlt⟩ else tvIn.data ⟨0, hNInPos⟩
      }
      have hEvalSpec : evalOnnxNodeExtended opset evalSt nd =
          .ok { evalSt with env := (nd.outputs[0]!, ySpec) :: evalSt.env } := by
        have hNInPos' : 0 < shapeProd inShape := hTvSh ▸ hNInPos
        unfold evalOnnxNodeExtended evalOnnxGatherExtended evalOnnxGatherAct
        simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hOp, hIO, hNotI640, hIdxE, hIdxLe1, hRawAx, hOnnxIn, hIdxRk, hTvSh,
          hRkNe0, hAxBnd, hNorm, hOutPosB, hNInPos', ↓reduceDIte]
        apply congrArg (fun tv => (Except.ok { evalSt with env := (nd.outputs[0]!, tv) :: evalSt.env } : Except String OnnxEvalState))
        dsimp only [ySpec]
        apply tensorVal_ext_u16
        · simp only [hTvSh]; rfl
        · intro i hi1 hi2
          dsimp only [ax, postShape]
          simp only [hTvSh]
          rfl
      have hYSpecNN : (∀ idx, isF16NaN (tvIn.data idx) = false) → ∀ idx, isF16NaN (ySpec.data idx) = false := by
        intro hInNN idx; dsimp only [ySpec]; split
        · exact hInNN _
        · split <;> exact hInNN _
      -- Branch B vs C
      have hNormPos : 0 < normIdx.length := by
        cases hN : normIdx with
        | nil => exact False.elim (hNormNeNil hN)
        | cons _ _ => exact Nat.zero_lt_succ _
      have hFastOrGen :
          (∃ m k sel, inShape = [1, m, k] ∧ ax = 1 ∧ idxSpec.shape = [] ∧ normIdx = [sel] ∧
            (let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
             let slVid := st.nextVid
             let slNd : IRNode CoreOp := {
               name := s!"{baseName}_gsl3"
               op := .slice #[0, sel, 0] #[1, sel + 1, k] #[1, 1, 1]
               inputs := #[inVid]
               outputs := #[(slVid, { shape := #[1, 1, k], dtype := .fp16 })]
             }
             let (nv2, outVid, rshNds) := emitReshapeBridged baseName slVid [1, 1, k] (onnxShapeToCoreShape outShape) (st.nextVid + 1)
             Except.ok ({ st with nextVid := nv2, mp := (nd.outputs[0]!, outVid, outShape, false) :: st.mp }, slNd :: rshNds) =
               (Except.ok (st', nds) : Except String (LowerState × List (IRNode CoreOp))))) ∨
          (∃ c h w ax4,
            ((inShape = [1, c, h, w] ∧ ax4 = ax) ∨
             (inShape = [c, h, w] ∧ ax4 = ax + 1) ∨
             (inShape = [1, w] ∧ ax = 0 ∧ c = 1 ∧ h = 1 ∧ ax4 = 2) ∨
             (inShape = [1, c] ∧ ax ≠ 0 ∧ h = 1 ∧ w = 1 ∧ ax4 = 1) ∨
             (inShape = [h, w] ∧ c = 1 ∧ ax4 = ax + 2)) ∧
            (let inCoreSh := onnxShapeToCoreShape inShape
             let outCoreSh := onnxShapeToCoreShape outShape
             let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
             let in4Sh := [1, c, h, w]
             let gathered4Sh := in4Sh.set ax4 normIdx.length
             let (nv1, vIn4, preNds) :=
               if inCoreSh == in4Sh then (st.nextVid, inVid, [])
               else emitReshapeBridged s!"{baseName}_gpre" inVid inCoreSh in4Sh st.nextVid
             let (nv2, vGath4, gathNds) := emitGatherAxis4D baseName vIn4 c h w ax4 normIdx nv1
             let (nv3, outVid, postNds) :=
               if outCoreSh == gathered4Sh then (nv2, vGath4, [])
               else emitReshapeBridged baseName vGath4 gathered4Sh outCoreSh nv2
             Except.ok ({ st with nextVid := nv3, mp := (nd.outputs[0]!, outVid, outShape, false) :: st.mp },
               preNds ++ gathNds ++ postNds) =
               (Except.ok (st', nds) : Except String (LowerState × List (IRNode CoreOp))))) := by
        rcases gather_fast_or_gen_split h10 with ⟨m, k, sel, hIn3, hAx1, hIdxE0, hNorm1, hF⟩ | hGen
        · exact Or.inl ⟨m, k, sel, hIn3, hAx1, hIdxE0, hNorm1, hF⟩
        · exact Or.inr (gather_canon4_k_split hGen)
      rcases hFastOrGen with ⟨m, k, sel, hIn3, hAx1, hIdxE0, hNorm1, hFastEq⟩ | ⟨c, h, w, ax4, hCanon, h11⟩
      · -- Fast path: [1, m, k], ax = 1, idxSpec.shape = [], normIdx = [sel]
        have hm : 0 < m := by rw [hIn3] at hInPos; simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hInPos; exact hInPos.2.1
        have hk : 0 < k := by rw [hIn3] at hInPos; simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hInPos; exact hInPos.2.2.1
        have hSelLt : sel < m := by
          have hb := hNormBnds sel (by rw [hNorm1]; exact List.mem_cons_self)
          change sel < inShape.getD ax 0 at hb
          rw [hIn3, hAx1] at hb; simpa using hb
        have hLiftSelf : liftOnnxToCoreTensorVal tvIn = tvIn := by
          apply liftOnnxToCoreTensorVal_eq_self; rw [hTvSh, hIn3]; rfl
        obtain ⟨tSl, hSlEv, hSlSh, hSlData⟩ := evalSlice_3d_axis1 hm hk hSelLt tvIn (hTvSh.trans hIn3)
        let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
        let slNd : IRNode CoreOp := {
          name := s!"{baseName}_gsl3"
          op := .slice #[0, sel, 0] #[1, sel + 1, k] #[1, 1, 1]
          inputs := #[inVid]
          outputs := #[(st.nextVid, { shape := #[1, 1, k], dtype := .fp16 })]
        }
        have hSlNd : evalNode onnxCoreQuantSem envCore slNd =
            some (Env.set envCore st.nextVid (liftFp16Tensor tSl)) :=
          evalSingleOutputNode_sem onnxCoreQuantSem envCore slNd [liftFp16Tensor tvIn] st.nextVid _ tSl rfl
            (by simp [slNd, lookupAll, hLiftSelf ▸ hCoreIn])
            (by simp [slNd, onnxCoreQuantSem, mkCoreSemantics,
                  evalSlice_liftFp16Tensor #[0, sel, 0] #[1, sel + 1, k] #[1, 1, 1] tvIn tSl hSlEv])
            (by simpa [slNd] using hSlSh)
        cases hEmR : emitReshapeBridged baseName st.nextVid [1, 1, k] (onnxShapeToCoreShape outShape) (st.nextVid + 1) with
        | mk nv2 p2 =>
          rcases p2 with ⟨outVid, rshNds⟩
          dsimp only at hFastEq
          rw [hEmR] at hFastEq; dsimp only at hFastEq
          cases hFastEq
          have hOutShEq : outShape = [1, k] := by simp [outShape, preShape, postShape, hIn3, hAx1, hIdxE0]
          have hRsh : evalReshape (onnxShapeToCoreShape outShape).toArray tSl =
              some (liftOnnxToCoreTensorVal ySpec) := by
            unfold evalReshape
            have hP : shapeProd tSl.shape = shapeProd (onnxShapeToCoreShape outShape) := by
              rw [hSlSh, shapeProd_onnxShapeToCoreShape, hOutShEq]; simp [shapeProd]
            have hPosC : (onnxShapeToCoreShape outShape).toArray.all (· > 0) = true := by
              rw [← Array.all_toList, hOutShEq]; simp [onnxShapeToCoreShape, hk]
            simp only [List.toList_toArray, hP, ↓reduceDIte, hPosC, ↓reduceIte, Option.some.injEq]
            apply tensorVal_ext_u16 (by simp [liftOnnxToCoreTensorVal, ySpec])
            intro i hi1 hi2
            have hiK : i < k := by
              dsimp only [liftOnnxToCoreTensorVal, ySpec] at hi2
              rw [hOutShEq] at hi2; simpa [onnxShapeToCoreShape, shapeProd] using hi2
            have h2' : sel * k + i < shapeProd tvIn.shape := by
              rw [hTvSh, hIn3]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
              have hMul := Nat.mul_le_mul_right k hSelLt
              rw [Nat.succ_mul] at hMul; omega
            rw [hSlData i (hP ▸ hi1) h2']
            dsimp only [liftOnnxToCoreTensorVal, ySpec, postShape]
            have hPostEq : shapeProd (inShape.drop (ax + 1)) = k := by rw [hIn3, hAx1]; simp [shapeProd]
            have hKNe0 : (k == 0) = false := beq_false_of_ne (Nat.ne_of_gt hk)
            simp only [hPostEq, hIdxE0, shapeProd, hKNe0, show (1 == 0) = false from rfl, Bool.false_or,
              Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hiK, Nat.div_eq_of_lt hiK,
              Nat.zero_mod, Nat.zero_div, Nat.zero_mul, Nat.zero_add, hNorm1,
              show (#[sel] : Array Nat).getD 0 0 = sel from rfl, h2', ↓reduceDIte]
          obtain ⟨envMid, rfl, hGe, hNoLR, hEvR, hLoR, hHiR⟩ :=
            emitReshapeBridged_sim hEmR (Nat.lt_succ_self st.nextVid) (Env.set_eq envCore st.nextVid _) hSlSh hRsh
          have hNoLutAll : ∀ n ∈ slNd :: rshNds, ∀ a, n.op ≠ .lut a := by
            intro n hm a; rcases List.mem_cons.mp hm with rfl | hm'
            · intro h; cases h
            · exact hNoLR n hm' a
          have hEvAll : evalNodes onnxCoreQuantSem envCore (slNd :: rshNds) =
              some (Env.set envMid outVid (liftFp16Tensor (liftOnnxToCoreTensorVal ySpec))) := by
            simp only [evalNodes, hSlNd, hEvR]
          refine ⟨_, Env.set envMid outVid (liftFp16Tensor (liftOnnxToCoreTensorVal ySpec)),
            hEvalSpec, hEvAll, ?_, fun hNN => ⟨?_, ?_⟩⟩
          · exact lowerStateRel_add_mp_act hRel hFreshEnv
              (Nat.le_trans (Nat.le_succ _) (Nat.le_trans hGe (Nat.le_succ _))) (Nat.lt_succ_self _)
              rfl hOutDimsSome (Env.set_eq _ _ _)
              (fun v hv => by
                have hLt1 : v < st.nextVid + 1 := Nat.lt_succ_of_lt hv
                have hLtOut : v < outVid := Nat.lt_of_lt_of_le hLt1 hGe
                rw [Env.set_ne _ _ _ v (Nat.ne_of_lt hLtOut), hLoR v hLt1,
                    Env.set_ne _ _ _ v (Nat.ne_of_lt hv)])
              (fun v hv => by
                have hGe1 : st.nextVid + 1 ≤ v := Nat.le_trans (Nat.le_trans hGe (Nat.le_succ _)) hv
                have hGe0 : st.nextVid ≤ v := Nat.le_trans (Nat.le_succ _) hGe1
                rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hv), hHiR v (Nat.le_trans (Nat.le_succ _) hv),
                    Env.set_ne _ _ _ v (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hGe1))]
                exact hRel.freshCore v hGe0)
          · rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLutAll]; exact hEvAll
          · obtain ⟨tv0, hO0, hNN0⟩ := hNN.1 nd.inputs[0]! inVid inShape hLu
            have hEq : tv0 = tvIn := Option.some.inj (hO0.symm.trans hOnnxIn)
            subst hEq
            exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN (hYSpecNN hNN0)
      · -- General 4D canonical path
        have hAxLtRank : ax < inShape.length := by
          have hB := hAxBnd
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hB
          have hGe0 : ¬((if rawAxis < 0 then rawAxis + (inShape.length : Int) else rawAxis) < 0) := hB.1
          have hLtR : ¬((if rawAxis < 0 then rawAxis + (inShape.length : Int) else rawAxis) ≥ (inShape.length : Int)) := hB.2
          change (if rawAxis < 0 then rawAxis + (inShape.length : Int) else rawAxis).toNat < inShape.length
          omega
        have hCanonProps :
            0 < c ∧ 0 < h ∧ 0 < w ∧ ax4 < 4 ∧
            shapeProd inShape = shapeProd [1, c, h, w] ∧
            shapeProd outShape = shapeProd (([1, c, h, w] : List Nat).set ax4 normIdx.length) ∧
            ([1, c, h, w] : List Nat).getD ax4 0 = inShape.getD ax 0 ∧
            (ax4 = 0 → normIdx.length = 1) ∧
            ∀ (ci hi wi : Nat),
              ci < (([1, c, h, w] : List Nat).set ax4 normIdx.length).getD 1 0 →
              hi < (([1, c, h, w] : List Nat).set ax4 normIdx.length).getD 2 0 →
              wi < (([1, c, h, w] : List Nat).set ax4 normIdx.length).getD 3 0 →
              let outFlat := flatIndex (([1, c, h, w] : List Nat).set ax4 normIdx.length) [0, ci, hi, wi]
              let ciIn := if ax4 = 1 then normIdx.getD ci 0 else ci
              let hiIn := if ax4 = 2 then normIdx.getD hi 0 else hi
              let wiIn := if ax4 = 3 then normIdx.getD wi 0 else wi
              let postSize := shapeProd postShape
              let idxSize := shapeProd idxSpec.shape
              0 < postSize ∧ 0 < idxSize ∧
              (outFlat / postSize / idxSize) * (inShape.getD ax 0 * postSize) +
                normIdx.toArray.getD ((outFlat / postSize) % idxSize) 0 * postSize +
                outFlat % postSize =
              flatIndex [1, c, h, w] [0, ciIn, hiIn, wiIn] := by
          have hGetEq : ∀ j, normIdx.toArray.getD j 0 = normIdx.getD j 0 := by
            intro j
            unfold Array.getD
            by_cases hj : j < normIdx.length
            · simp [List.getD_eq_getElem?_getD, hj]
            · simp [List.getD_eq_getElem?_getD, hj]
          rcases hCanon with ⟨hIn4, rfl⟩ | ⟨hIn3, rfl⟩ | ⟨hIn2', hA0, rfl, rfl, rfl⟩ | ⟨hIn2', hNe0, rfl, rfl, rfl⟩ | ⟨hIn2', rfl, rfl⟩
          · -- [1, c, h, w]
            rw [hIn4] at hInPos hAxLtRank
            simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hInPos
            have hAxLt4 : ax < 4 := by simpa using hAxLtRank
            have hPostProd : shapeProd (inShape.take ax) * shapeProd idxSpec.shape * shapeProd (inShape.drop (ax + 1)) =
                shapeProd (([1, c, h, w] : List Nat).set ax normIdx.length) := by
              rw [hIn4, hIdxSizeEq]
              have hAxCases : ax = 0 ∨ ax = 1 ∨ ax = 2 ∨ ax = 3 := by omega
              rcases hAxCases with hA | hA | hA | hA <;> rw [hA] <;> simp [shapeProd, Nat.mul_assoc]
            have hOutProd : shapeProd outShape = shapeProd (([1, c, h, w] : List Nat).set ax normIdx.length) := by
              have hApp : ∀ l1 l2 : List Nat, shapeProd (l1 ++ l2) = shapeProd l1 * shapeProd l2 := by
                intro l1 l2; induction l1 with | nil => simp [shapeProd] | cons a r ih => simp [shapeProd, ih, Nat.mul_assoc]
              simp only [outShape, preShape, postShape, hApp]; exact hPostProd
            have hAx0Len : ax = 0 → normIdx.length = 1 := by
              intro hA0
              have hO : outShape = idxSpec.shape ++ [c, h, w] := by
                simp [outShape, preShape, postShape, hIn4, hA0]
              cases hIS : idxSpec.shape with
              | nil => rw [← hIdxSizeEq, hIS]; rfl
              | cons k0 restI =>
                cases restI with
                | cons _ _ => simp [hIS] at hIdxLe1
                | nil =>
                  rw [hIS] at hO
                  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hOutDimsSome
                  rw [hO] at hd; unfold onnxShapeToDims? logicalToDims? at hd
                  dsimp only [List.cons_append, List.nil_append] at hd
                  cases k0 with
                  | zero => cases hd
                  | succ k0' =>
                    cases k0' with
                    | zero => rw [← hIdxSizeEq, hIS]; rfl
                    | succ _ => cases hd
            refine ⟨hInPos.2.1, hInPos.2.2.1, hInPos.2.2.2, hAxLt4, by rw [hIn4], hOutProd, by rw [hIn4], hAx0Len, ?_⟩
            intro ci hi wi hCi hHi hWi
            have hAxCases : ax = 0 ∨ ax = 1 ∨ ax = 2 ∨ ax = 3 := by omega
            rcases hAxCases with hA0 | hA1 | hA2 | hA3
            · rw [hA0] at hCi hHi hWi ⊢
              have hL1 := hAx0Len hA0
              simp only [postShape, hIn4, hA0, hIdxSizeEq, hL1, List.set, List.getD_cons_zero, List.getD_cons_succ] at hCi hHi hWi ⊢
              have hPost : shapeProd [c, h, w] = c * (h * w) := by simp [shapeProd]
              have hLt : ci * (h * w) + hi * w + wi < c * (h * w) := by
                simpa [flatIndex_4d_eq', shapeProd] using flatIndex_4d_lt' hCi hHi hWi
              refine ⟨by change 0 < shapeProd [c, h, w]; rw [hPost]; exact Nat.mul_pos hInPos.2.1 (Nat.mul_pos hInPos.2.2.1 hInPos.2.2.2), Nat.zero_lt_one, ?_⟩
              change (flatIndex [1, c, h, w] [0, ci, hi, wi] / shapeProd [c, h, w] / 1) * (1 * shapeProd [c, h, w]) +
                normIdx.toArray.getD ((flatIndex [1, c, h, w] [0, ci, hi, wi] / shapeProd [c, h, w]) % 1) 0 * shapeProd [c, h, w] +
                flatIndex [1, c, h, w] [0, ci, hi, wi] % shapeProd [c, h, w] = flatIndex [1, c, h, w] [0, ci, hi, wi]
              rw [hPost, flatIndex_4d_eq', Nat.div_eq_of_lt hLt, Nat.mod_eq_of_lt hLt]
              have hSel0 : normIdx.toArray.getD 0 0 = 0 := by
                rw [hGetEq]
                have hMem : normIdx[0]'(by omega) ∈ normIdx := List.getElem_mem _
                have hB := hNormBnds _ hMem
                change normIdx[0]'(by omega) < inShape.getD ax 0 at hB
                rw [hIn4, hA0] at hB
                have hEq0 : normIdx.getD 0 0 = normIdx[0]'(by omega) := by
                  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < normIdx.length)]
                rw [hEq0]; simp at hB; omega
              simp [hSel0]
            · rw [hA1] at hCi hHi hWi ⊢
              simp only [postShape, hIn4, hA1, hIdxSizeEq, List.set, List.getD_cons_zero, List.getD_cons_succ] at hCi hHi hWi ⊢
              have hPost : shapeProd [h, w] = h * w := by simp [shapeProd]
              have hSub : hi * w + wi < h * w := by
                have := Nat.mul_le_mul_right w hHi; rw [Nat.succ_mul] at this; omega
              refine ⟨by change 0 < shapeProd [h, w]; rw [hPost]; exact Nat.mul_pos hInPos.2.2.1 hInPos.2.2.2, hNormPos, ?_⟩
              change (flatIndex [1, normIdx.length, h, w] [0, ci, hi, wi] / shapeProd [h, w] / normIdx.length) * (c * shapeProd [h, w]) +
                normIdx.toArray.getD ((flatIndex [1, normIdx.length, h, w] [0, ci, hi, wi] / shapeProd [h, w]) % normIdx.length) 0 * shapeProd [h, w] +
                flatIndex [1, normIdx.length, h, w] [0, ci, hi, wi] % shapeProd [h, w] = flatIndex [1, c, h, w] [0, normIdx.getD ci 0, hi, wi]
              rw [hPost, flatIndex_4d_eq', flatIndex_4d_eq', Nat.mul_comm ci (h * w), Nat.add_assoc (h * w * ci),
                  Nat.mul_add_div (Nat.mul_pos hInPos.2.2.1 hInPos.2.2.2), Nat.div_eq_of_lt hSub, Nat.add_zero,
                  Nat.mul_add_mod, Nat.mod_eq_of_lt hSub, Nat.div_eq_of_lt hCi, Nat.mod_eq_of_lt hCi,
                  Nat.zero_mul, Nat.zero_add, hGetEq]
              omega
            · rw [hA2] at hCi hHi hWi ⊢
              simp only [postShape, hIn4, hA2, hIdxSizeEq, List.set, List.getD_cons_zero, List.getD_cons_succ] at hCi hHi hWi ⊢
              have hPost : shapeProd [w] = w := by simp [shapeProd]
              refine ⟨by change 0 < shapeProd [w]; rw [hPost]; exact hInPos.2.2.2, hNormPos, ?_⟩
              change (flatIndex [1, c, normIdx.length, w] [0, ci, hi, wi] / shapeProd [w] / normIdx.length) * (h * shapeProd [w]) +
                normIdx.toArray.getD ((flatIndex [1, c, normIdx.length, w] [0, ci, hi, wi] / shapeProd [w]) % normIdx.length) 0 * shapeProd [w] +
                flatIndex [1, c, normIdx.length, w] [0, ci, hi, wi] % shapeProd [w] = flatIndex [1, c, h, w] [0, ci, normIdx.getD hi 0, wi]
              rw [hPost, flatIndex_4d_eq', flatIndex_4d_eq']
              have hMul : ci * (normIdx.length * w) + hi * w + wi = w * (ci * normIdx.length + hi) + wi := by
                have := Nat.mul_assoc ci normIdx.length w; rw [← this, ← Nat.add_mul, Nat.mul_comm]
              rw [hMul, Nat.mul_add_div hInPos.2.2.2, Nat.div_eq_of_lt hWi, Nat.add_zero,
                  Nat.mul_add_mod, Nat.mod_eq_of_lt hWi,
                  Nat.mul_comm ci normIdx.length, Nat.mul_add_div hNormPos,
                  Nat.div_eq_of_lt hHi, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hHi, hGetEq]
            · rw [hA3] at hCi hHi hWi ⊢
              simp only [postShape, hIn4, hA3, hIdxSizeEq, List.set, List.getD_cons_zero, List.getD_cons_succ] at hCi hHi hWi ⊢
              refine ⟨Nat.zero_lt_one, hNormPos, ?_⟩
              change (flatIndex [1, c, h, normIdx.length] [0, ci, hi, wi] / 1 / normIdx.length) * (w * 1) +
                normIdx.toArray.getD ((flatIndex [1, c, h, normIdx.length] [0, ci, hi, wi] / 1) % normIdx.length) 0 * 1 +
                flatIndex [1, c, h, normIdx.length] [0, ci, hi, wi] % 1 = flatIndex [1, c, h, w] [0, ci, hi, normIdx.getD wi 0]
              rw [flatIndex_4d_eq', flatIndex_4d_eq', Nat.div_one, Nat.mod_one, Nat.add_zero, Nat.mul_one, Nat.mul_one]
              have hMul : ci * (h * normIdx.length) + hi * normIdx.length + wi = normIdx.length * (ci * h + hi) + wi := by
                have := Nat.mul_assoc ci h normIdx.length; rw [← this, ← Nat.add_mul, Nat.mul_comm]
              rw [hMul, Nat.mul_add_div hNormPos, Nat.div_eq_of_lt hWi, Nat.add_zero,
                  Nat.mul_add_mod, Nat.mod_eq_of_lt hWi, hGetEq]
              rw [Nat.add_mul, Nat.mul_assoc]
          · -- [c, h, w] -> [1, c, h, w], ax4 = ax + 1
            rw [hIn3] at hInPos hAxLtRank
            simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hInPos
            have hAxLt3 : ax < 3 := by simpa using hAxLtRank
            have hOutProd : shapeProd outShape = shapeProd (([1, c, h, w] : List Nat).set (ax + 1) normIdx.length) := by
              have hApp : ∀ l1 l2 : List Nat, shapeProd (l1 ++ l2) = shapeProd l1 * shapeProd l2 := by
                intro l1 l2; induction l1 with | nil => simp [shapeProd] | cons a r ih => simp [shapeProd, ih, Nat.mul_assoc]
              simp only [outShape, preShape, postShape, hApp, hIn3, hIdxSizeEq]
              have hAxCases : ax = 0 ∨ ax = 1 ∨ ax = 2 := by omega
              rcases hAxCases with hA | hA | hA <;> rw [hA] <;> simp [shapeProd, Nat.mul_assoc]
            refine ⟨hInPos.1, hInPos.2.1, hInPos.2.2, by omega, by rw [hIn3]; simp [shapeProd], hOutProd,
              by rw [hIn3]; rcases (by omega : ax = 0 ∨ ax = 1 ∨ ax = 2) with hA | hA | hA <;> simp [hA],
              fun h => by omega, ?_⟩
            intro ci hi wi hCi hHi hWi
            have hAxCases : ax = 0 ∨ ax = 1 ∨ ax = 2 := by omega
            rcases hAxCases with hA0 | hA1 | hA2
            · rw [hA0] at hCi hHi hWi ⊢
              simp only [postShape, hIn3, hA0, hIdxSizeEq, List.set, List.getD_cons_zero, List.getD_cons_succ] at hCi hHi hWi ⊢
              have hPost : shapeProd [h, w] = h * w := by simp [shapeProd]
              have hSub : hi * w + wi < h * w := by
                have := Nat.mul_le_mul_right w hHi; rw [Nat.succ_mul] at this; omega
              refine ⟨by change 0 < shapeProd [h, w]; rw [hPost]; exact Nat.mul_pos hInPos.2.1 hInPos.2.2, hNormPos, ?_⟩
              change (flatIndex [1, normIdx.length, h, w] [0, ci, hi, wi] / shapeProd [h, w] / normIdx.length) * (c * shapeProd [h, w]) +
                normIdx.toArray.getD ((flatIndex [1, normIdx.length, h, w] [0, ci, hi, wi] / shapeProd [h, w]) % normIdx.length) 0 * shapeProd [h, w] +
                flatIndex [1, normIdx.length, h, w] [0, ci, hi, wi] % shapeProd [h, w] = flatIndex [1, c, h, w] [0, normIdx.getD ci 0, hi, wi]
              rw [hPost, flatIndex_4d_eq', flatIndex_4d_eq', Nat.mul_comm ci (h * w), Nat.add_assoc (h * w * ci),
                  Nat.mul_add_div (Nat.mul_pos hInPos.2.1 hInPos.2.2), Nat.div_eq_of_lt hSub, Nat.add_zero,
                  Nat.mul_add_mod, Nat.mod_eq_of_lt hSub, Nat.div_eq_of_lt hCi, Nat.mod_eq_of_lt hCi,
                  Nat.zero_mul, Nat.zero_add, hGetEq]; omega
            · rw [hA1] at hCi hHi hWi ⊢
              simp only [postShape, hIn3, hA1, hIdxSizeEq, List.set, List.getD_cons_zero, List.getD_cons_succ] at hCi hHi hWi ⊢
              have hPost : shapeProd [w] = w := by simp [shapeProd]
              refine ⟨by change 0 < shapeProd [w]; rw [hPost]; exact hInPos.2.2, hNormPos, ?_⟩
              change (flatIndex [1, c, normIdx.length, w] [0, ci, hi, wi] / shapeProd [w] / normIdx.length) * (h * shapeProd [w]) +
                normIdx.toArray.getD ((flatIndex [1, c, normIdx.length, w] [0, ci, hi, wi] / shapeProd [w]) % normIdx.length) 0 * shapeProd [w] +
                flatIndex [1, c, normIdx.length, w] [0, ci, hi, wi] % shapeProd [w] = flatIndex [1, c, h, w] [0, ci, normIdx.getD hi 0, wi]
              rw [hPost, flatIndex_4d_eq', flatIndex_4d_eq']
              have hMul : ci * (normIdx.length * w) + hi * w + wi = w * (ci * normIdx.length + hi) + wi := by
                have := Nat.mul_assoc ci normIdx.length w; rw [← this, ← Nat.add_mul, Nat.mul_comm]
              rw [hMul, Nat.mul_add_div hInPos.2.2, Nat.div_eq_of_lt hWi, Nat.add_zero,
                  Nat.mul_add_mod, Nat.mod_eq_of_lt hWi,
                  Nat.mul_comm ci normIdx.length, Nat.mul_add_div hNormPos,
                  Nat.div_eq_of_lt hHi, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hHi, hGetEq]
            · rw [hA2] at hCi hHi hWi ⊢
              simp only [postShape, hIn3, hA2, hIdxSizeEq, List.set, List.getD_cons_zero, List.getD_cons_succ] at hCi hHi hWi ⊢
              refine ⟨Nat.zero_lt_one, hNormPos, ?_⟩
              change (flatIndex [1, c, h, normIdx.length] [0, ci, hi, wi] / 1 / normIdx.length) * (w * 1) +
                normIdx.toArray.getD ((flatIndex [1, c, h, normIdx.length] [0, ci, hi, wi] / 1) % normIdx.length) 0 * 1 +
                flatIndex [1, c, h, normIdx.length] [0, ci, hi, wi] % 1 = flatIndex [1, c, h, w] [0, ci, hi, normIdx.getD wi 0]
              rw [flatIndex_4d_eq', flatIndex_4d_eq', Nat.div_one, Nat.mod_one, Nat.add_zero, Nat.mul_one, Nat.mul_one]
              have hMul : ci * (h * normIdx.length) + hi * normIdx.length + wi = normIdx.length * (ci * h + hi) + wi := by
                have := Nat.mul_assoc ci h normIdx.length; rw [← this, ← Nat.add_mul, Nat.mul_comm]
              rw [hMul, Nat.mul_add_div hNormPos, Nat.div_eq_of_lt hWi, Nat.add_zero,
                  Nat.mul_add_mod, Nat.mod_eq_of_lt hWi, hGetEq]
              rw [Nat.add_mul, Nat.mul_assoc]
          · -- [1, w], ax = 0 -> [1, 1, 1, w], ax4 = 2
            rw [hIn2'] at hInPos
            simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hInPos
            have hOutProd : shapeProd outShape = shapeProd [1, 1, normIdx.length, w] := by
              have hApp : ∀ l1 l2 : List Nat, shapeProd (l1 ++ l2) = shapeProd l1 * shapeProd l2 := by
                intro l1 l2; induction l1 with | nil => simp [shapeProd] | cons a r ih => simp [shapeProd, ih, Nat.mul_assoc]
              simp [outShape, preShape, postShape, hApp, hIn2', hA0, hIdxSizeEq, shapeProd]
            refine ⟨Nat.zero_lt_one, Nat.zero_lt_one, hInPos.2, by omega, by rw [hIn2']; simp [shapeProd],
              hOutProd, by rw [hIn2', hA0]; rfl, fun h => by omega, fun ci hi wi hCi hHi hWi => ?_⟩
            simp only [postShape, hIn2', hA0, hIdxSizeEq, List.set, List.getD_cons_zero, List.getD_cons_succ] at hCi hHi hWi ⊢
            have hCi0 : ci = 0 := by omega
            subst hCi0
            have hPost : shapeProd [w] = w := by simp [shapeProd]
            refine ⟨by change 0 < shapeProd [w]; rw [hPost]; exact hInPos.2, hNormPos, ?_⟩
            change (flatIndex [1, 1, normIdx.length, w] [0, 0, hi, wi] / shapeProd [w] / normIdx.length) * (1 * shapeProd [w]) +
              normIdx.toArray.getD ((flatIndex [1, 1, normIdx.length, w] [0, 0, hi, wi] / shapeProd [w]) % normIdx.length) 0 * shapeProd [w] +
              flatIndex [1, 1, normIdx.length, w] [0, 0, hi, wi] % shapeProd [w] = flatIndex [1, 1, 1, w] [0, 0, normIdx.getD hi 0, wi]
            rw [hPost, flatIndex_4d_eq', flatIndex_4d_eq']
            simp only [Nat.zero_mul, Nat.zero_add]
            rw [Nat.mul_comm hi w, Nat.mul_add_div hInPos.2, Nat.div_eq_of_lt hWi, Nat.add_zero,
                Nat.mul_add_mod, Nat.mod_eq_of_lt hWi, Nat.div_eq_of_lt hHi, Nat.mod_eq_of_lt hHi,
                Nat.zero_mul, Nat.zero_add, hGetEq]
          · -- [1, c], ax ≠ 0 -> ax = 1 -> [1, c, 1, 1], ax4 = 1
            rw [hIn2'] at hInPos hAxLtRank
            simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hInPos
            have hAxLt2 : ax < 2 := by simpa using hAxLtRank
            have hA1 : ax = 1 := by omega
            have hOutProd : shapeProd outShape = shapeProd [1, normIdx.length, 1, 1] := by
              simp [outShape, preShape, postShape, hIn2', hA1, hIdxSizeEq, shapeProd]
            refine ⟨hInPos.2, Nat.zero_lt_one, Nat.zero_lt_one, by omega, by rw [hIn2']; simp [shapeProd],
              hOutProd, by rw [hIn2', hA1]; rfl, fun h => by omega, fun ci hi wi hCi hHi hWi => ?_⟩
            simp only [postShape, hIn2', hA1, hIdxSizeEq, List.set, List.getD_cons_zero, List.getD_cons_succ] at hCi hHi hWi ⊢
            have hHi0 : hi = 0 := by omega
            have hWi0 : wi = 0 := by omega
            subst hHi0; subst hWi0
            refine ⟨Nat.zero_lt_one, hNormPos, ?_⟩
            change (flatIndex [1, normIdx.length, 1, 1] [0, ci, 0, 0] / 1 / normIdx.length) * (c * 1) +
              normIdx.toArray.getD ((flatIndex [1, normIdx.length, 1, 1] [0, ci, 0, 0] / 1) % normIdx.length) 0 * 1 +
              flatIndex [1, normIdx.length, 1, 1] [0, ci, 0, 0] % 1 = flatIndex [1, c, 1, 1] [0, normIdx.getD ci 0, 0, 0]
            simp only [flatIndex_4d_eq', Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero,
              Nat.div_one, Nat.mod_one, Nat.div_eq_of_lt hCi, Nat.mod_eq_of_lt hCi, hGetEq]
          · -- [h, w] -> [1, 1, h, w], ax4 = ax + 2
            rw [hIn2'] at hInPos hAxLtRank
            simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hInPos
            have hAxLt2 : ax < 2 := by simpa using hAxLtRank
            have hAx01 : ax = 0 ∨ ax = 1 := by omega
            have hOutProd : shapeProd outShape = shapeProd (([1, 1, h, w] : List Nat).set (ax + 2) normIdx.length) := by
              have hApp : ∀ l1 l2 : List Nat, shapeProd (l1 ++ l2) = shapeProd l1 * shapeProd l2 := by
                intro l1 l2; induction l1 with | nil => simp [shapeProd] | cons a r ih => simp [shapeProd, ih, Nat.mul_assoc]
              simp only [outShape, preShape, postShape, hApp, hIn2', hIdxSizeEq]
              rcases hAx01 with hA | hA <;> rw [hA] <;> simp [shapeProd]
            refine ⟨Nat.zero_lt_one, hInPos.1, hInPos.2, by omega, by rw [hIn2']; simp [shapeProd], hOutProd,
              by rw [hIn2']; rcases hAx01 with hA | hA <;> rw [hA] <;> rfl, fun h => by omega, ?_⟩
            intro ci hi wi hCi hHi hWi
            rcases hAx01 with hA0 | hA1
            · rw [hA0] at hCi hHi hWi ⊢
              simp only [postShape, hIn2', hA0, hIdxSizeEq, List.set, List.getD_cons_zero, List.getD_cons_succ] at hCi hHi hWi ⊢
              have hCi0 : ci = 0 := by omega
              subst hCi0
              have hPost : shapeProd [w] = w := by simp [shapeProd]
              refine ⟨by change 0 < shapeProd [w]; rw [hPost]; exact hInPos.2, hNormPos, ?_⟩
              change (flatIndex [1, 1, normIdx.length, w] [0, 0, hi, wi] / shapeProd [w] / normIdx.length) * (h * shapeProd [w]) +
                normIdx.toArray.getD ((flatIndex [1, 1, normIdx.length, w] [0, 0, hi, wi] / shapeProd [w]) % normIdx.length) 0 * shapeProd [w] +
                flatIndex [1, 1, normIdx.length, w] [0, 0, hi, wi] % shapeProd [w] = flatIndex [1, 1, h, w] [0, 0, normIdx.getD hi 0, wi]
              rw [hPost, flatIndex_4d_eq', flatIndex_4d_eq']
              simp only [Nat.zero_mul, Nat.zero_add]
              rw [Nat.mul_comm hi w, Nat.mul_add_div hInPos.2, Nat.div_eq_of_lt hWi, Nat.add_zero,
                  Nat.mul_add_mod, Nat.mod_eq_of_lt hWi, Nat.div_eq_of_lt hHi, Nat.mod_eq_of_lt hHi,
                  Nat.zero_mul, Nat.zero_add, hGetEq]
            · rw [hA1] at hCi hHi hWi ⊢
              simp only [postShape, hIn2', hA1, hIdxSizeEq, List.set, List.getD_cons_zero, List.getD_cons_succ] at hCi hHi hWi ⊢
              have hCi0 : ci = 0 := by omega
              subst hCi0
              refine ⟨Nat.zero_lt_one, hNormPos, ?_⟩
              change (flatIndex [1, 1, h, normIdx.length] [0, 0, hi, wi] / 1 / normIdx.length) * (w * 1) +
                normIdx.toArray.getD ((flatIndex [1, 1, h, normIdx.length] [0, 0, hi, wi] / 1) % normIdx.length) 0 * 1 +
                flatIndex [1, 1, h, normIdx.length] [0, 0, hi, wi] % 1 = flatIndex [1, 1, h, w] [0, 0, hi, normIdx.getD wi 0]
              rw [flatIndex_4d_eq', flatIndex_4d_eq']
              simp only [Nat.zero_mul, Nat.zero_add, Nat.div_one, Nat.mod_one, Nat.add_zero, Nat.mul_one]
              rw [Nat.mul_comm hi normIdx.length, Nat.mul_add_div hNormPos,
                  Nat.div_eq_of_lt hWi, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hWi, hGetEq]
        obtain ⟨hc, hh, hw, hAx4Lt, hProdIn4, hProdOut4, hAxDim4, hAx0Len, hIdxMatch⟩ := hCanonProps
        let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
        let inCoreSh := onnxShapeToCoreShape inShape
        let outCoreSh := onnxShapeToCoreShape outShape
        let in4Sh := [1, c, h, w]
        let gathered4Sh := in4Sh.set ax4 normIdx.length
        let tvIn4 : TensorVal UInt16 := {
          shape := in4Sh
          data := fun idx => (liftOnnxToCoreTensorVal tvIn).data ⟨idx.val, by
            rw [liftOnnxToCoreTensorVal_shape, shapeProd_onnxShapeToCoreShape, hTvSh, hProdIn4]; exact idx.isLt⟩
        }
        -- Pre-reshape
        have hPreStep : ∃ (nv1 vIn4 : Nat) (preNds : List (IRNode CoreOp)) (env1 : Env CoreQuantScalar),
            (if inCoreSh == in4Sh then (st.nextVid, inVid, [])
             else emitReshapeBridged s!"{baseName}_gpre" inVid inCoreSh in4Sh st.nextVid) = (nv1, vIn4, preNds) ∧
            st.nextVid ≤ nv1 ∧ vIn4 < nv1 ∧
            (∀ n ∈ preNds, ∀ a, n.op ≠ .lut a) ∧
            evalNodes onnxCoreQuantSem envCore preNds = some env1 ∧
            env1 vIn4 = some (liftFp16Tensor tvIn4) ∧
            (∀ v, v < st.nextVid → env1 v = envCore v) ∧
            (∀ v, nv1 ≤ v → env1 v = envCore v) := by
          by_cases hEq : inCoreSh = in4Sh
          · simp only [hEq, beq_self_eq_true, ↓reduceIte]
            have hTvEq : liftOnnxToCoreTensorVal tvIn = tvIn4 := by
              apply tensorVal_ext_u16 (by rw [liftOnnxToCoreTensorVal_shape, hTvSh]; exact hEq)
              intro i _ _; rfl
            exact ⟨st.nextVid, inVid, [], envCore, rfl, Nat.le_refl _, hInLt, (fun _ hm => by cases hm),
              rfl, hTvEq ▸ hCoreIn, (fun _ _ => rfl), (fun _ _ => rfl)⟩
          · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte]
            cases hEm : emitReshapeBridged s!"{baseName}_gpre" inVid inCoreSh in4Sh st.nextVid with
            | mk nv1 p1 =>
              rcases p1 with ⟨vIn4, preNds⟩
              have hRsh : evalReshape in4Sh.toArray (liftOnnxToCoreTensorVal tvIn) = some tvIn4 := by
                unfold evalReshape
                have hP : shapeProd (liftOnnxToCoreTensorVal tvIn).shape = shapeProd in4Sh := by
                  rw [liftOnnxToCoreTensorVal_shape, shapeProd_onnxShapeToCoreShape, hTvSh, hProdIn4]
                have hPos4 : in4Sh.toArray.all (· > 0) = true := by
                  rw [← Array.all_toList]; simp [in4Sh, hc, hh, hw]
                simp only [List.toList_toArray, hP, ↓reduceDIte, hPos4, ↓reduceIte]; rfl
              obtain ⟨envMid, rfl, hGe, hNoL, hEv, hLo, hHi⟩ :=
                emitReshapeBridged_sim hEm hInLt hCoreIn (by rw [liftOnnxToCoreTensorVal_shape, hTvSh]) hRsh
              exact ⟨vIn4 + 1, vIn4, preNds, Env.set envMid vIn4 (liftFp16Tensor tvIn4), rfl,
                by omega, Nat.lt_succ_self _, hNoL, hEv, Env.set_eq _ _ _,
                fun v hv => by rw [Env.set_ne _ _ _ v (by omega), hLo v hv],
                fun v hv => by rw [Env.set_ne _ _ _ v (by omega), hHi v (by omega)]⟩
        obtain ⟨nv1, vIn4, preNds, env1, hPreEq, hLe1, hVIn4Lt, hNoL1, hEv1, hCore1, hLo1, hHi1⟩ := hPreStep
        dsimp only at h11
        rw [hPreEq] at h11; dsimp only at h11
        cases hEmG : emitGatherAxis4D baseName vIn4 c h w ax4 normIdx nv1 with
        | mk nv2 p2 =>
          rcases p2 with ⟨vGath4, gathNds⟩
          rw [hEmG] at h11; dsimp only at h11
          obtain ⟨y4, env2, hLe2, hVGathLt, hNoL2, hEv2, hCore2, hLo2, hHi2, hY4Sh, hY4Data⟩ :=
            emitGatherAxis4D_sim hEmG hc hh hw hAx4Lt hNormNeNil hAx0Len
              (fun sel hsel => hAxDim4 ▸ hNormBnds sel hsel) hVIn4Lt hCore1 rfl
          have hY4DataSpec : ∀ (i : Nat) (h1' : i < shapeProd y4.shape) (h2' : i < shapeProd ySpec.shape),
              y4.data ⟨i, h1'⟩ = ySpec.data ⟨i, h2'⟩ := by
            intro i h1' h2'
            have hGath4Form : ∃ c' h' w', gathered4Sh = [1, c', h', w'] ∧ 0 < c' ∧ 0 < h' ∧ 0 < w' := by
              have hCases : ax4 = 0 ∨ ax4 = 1 ∨ ax4 = 2 ∨ ax4 = 3 := by omega
              rcases hCases with rfl | rfl | rfl | rfl
              · exact ⟨c, h, w, by simp [gathered4Sh, in4Sh, hAx0Len rfl], hc, hh, hw⟩
              · exact ⟨normIdx.length, h, w, rfl, hNormPos, hh, hw⟩
              · exact ⟨c, normIdx.length, w, rfl, hc, hNormPos, hw⟩
              · exact ⟨c, h, normIdx.length, rfl, hc, hh, hNormPos⟩
            obtain ⟨c', h', w', hGSh, hc', hh', hw'⟩ := hGath4Form
            have hILt : i < shapeProd [1, c', h', w'] := by
              rw [← hGSh]; simpa [gathered4Sh, in4Sh, hY4Sh] using h1'
            obtain ⟨ci, hi, wi, hCi, hHi, hWi, _, hFlat4⟩ := unflatten_4d_coords' hc' hh' hw' hILt
            have hCi' : ci < gathered4Sh.getD 1 0 := by rw [hGSh]; exact hCi
            have hHi' : hi < gathered4Sh.getD 2 0 := by rw [hGSh]; exact hHi
            have hWi' : wi < gathered4Sh.getD 3 0 := by rw [hGSh]; exact hWi
            have hFlatG : flatIndex gathered4Sh [0, ci, hi, wi] = i := by rw [hGSh]; exact hFlat4
            have hA : flatIndex gathered4Sh [0, ci, hi, wi] < shapeProd y4.shape := by rwa [hFlatG]
            have hSelLtDim : ∀ j, j < normIdx.length → normIdx.getD j 0 < ([1, c, h, w] : List Nat).getD ax4 0 := by
              intro j hj
              have hEq : normIdx.getD j 0 = normIdx[j]'hj := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
              rw [hEq, hAxDim4]; exact hNormBnds _ (List.getElem_mem hj)
            have hB : flatIndex [1, c, h, w] [0, if ax4 = 1 then normIdx.getD ci 0 else ci,
                if ax4 = 2 then normIdx.getD hi 0 else hi, if ax4 = 3 then normIdx.getD wi 0 else wi] < shapeProd tvIn4.shape := by
              have hCases : ax4 = 0 ∨ ax4 = 1 ∨ ax4 = 2 ∨ ax4 = 3 := by omega
              rcases hCases with rfl | rfl | rfl | rfl
              · simp only [show (0 = 1) ↔ False from by decide, show (0 = 2) ↔ False from by decide,
                  show (0 = 3) ↔ False from by decide, ↓reduceIte]
                exact flatIndex_4d_lt' (by simpa [gathered4Sh, in4Sh] using hCi')
                  (by simpa [gathered4Sh, in4Sh] using hHi') (by simpa [gathered4Sh, in4Sh] using hWi')
              · simp only [↓reduceIte, show (1 = 2) ↔ False from by decide, show (1 = 3) ↔ False from by decide]
                exact flatIndex_4d_lt' (hSelLtDim ci (by simpa [gathered4Sh, in4Sh] using hCi'))
                  (by simpa [gathered4Sh, in4Sh] using hHi') (by simpa [gathered4Sh, in4Sh] using hWi')
              · simp only [show (2 = 1) ↔ False from by decide, ↓reduceIte, show (2 = 3) ↔ False from by decide]
                exact flatIndex_4d_lt' (by simpa [gathered4Sh, in4Sh] using hCi')
                  (hSelLtDim hi (by simpa [gathered4Sh, in4Sh] using hHi')) (by simpa [gathered4Sh, in4Sh] using hWi')
              · simp only [show (3 = 1) ↔ False from by decide, show (3 = 2) ↔ False from by decide, ↓reduceIte]
                exact flatIndex_4d_lt' (by simpa [gathered4Sh, in4Sh] using hCi')
                  (by simpa [gathered4Sh, in4Sh] using hHi') (hSelLtDim wi (by simpa [gathered4Sh, in4Sh] using hWi'))
            have hIdxEq : (⟨i, h1'⟩ : Fin (shapeProd y4.shape)) = ⟨flatIndex gathered4Sh [0, ci, hi, wi], hA⟩ :=
              Fin.ext hFlatG.symm
            rw [hIdxEq, hY4Data ci hi wi hCi' hHi' hWi' hA hB]
            dsimp only [tvIn4, liftOnnxToCoreTensorVal, ySpec]
            obtain ⟨hPPos, hIPos, hM⟩ := hIdxMatch ci hi wi hCi' hHi' hWi'
            rw [hFlatG] at hM
            have hNotZ : (shapeProd postShape == 0 || shapeProd idxSpec.shape == 0) = false := by
              simp [Nat.ne_of_gt hPPos, Nat.ne_of_gt hIPos]
            simp only [hNotZ, Bool.false_eq_true, ↓reduceIte, hM]
            have hBLt : flatIndex [1, c, h, w] [0, if ax4 = 1 then normIdx.getD ci 0 else ci,
                if ax4 = 2 then normIdx.getD hi 0 else hi, if ax4 = 3 then normIdx.getD wi 0 else wi] < shapeProd tvIn.shape := by
              rw [hTvSh, hProdIn4]; exact hB
            simp only [hBLt, ↓reduceDIte]
          -- Post-reshape
          have hPostStep : ∃ (nv3 outVid : Nat) (postNds : List (IRNode CoreOp)) (env3 : Env CoreQuantScalar),
              (if outCoreSh == gathered4Sh then (nv2, vGath4, [])
               else emitReshapeBridged baseName vGath4 gathered4Sh outCoreSh nv2) = (nv3, outVid, postNds) ∧
              nv2 ≤ nv3 ∧ outVid < nv3 ∧
              (∀ n ∈ postNds, ∀ a, n.op ≠ .lut a) ∧
              evalNodes onnxCoreQuantSem env2 postNds = some env3 ∧
              env3 outVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal ySpec)) ∧
              (∀ v, v < nv2 → env3 v = env2 v) ∧
              (∀ v, nv3 ≤ v → env3 v = env2 v) := by
            by_cases hEq : outCoreSh = gathered4Sh
            · simp only [hEq, beq_self_eq_true, ↓reduceIte]
              have hYEq : y4 = liftOnnxToCoreTensorVal ySpec := by
                apply tensorVal_ext_u16 (hY4Sh.trans hEq.symm)
                intro i hi1 hi2
                have hi2' : i < shapeProd ySpec.shape := by
                  rw [liftOnnxToCoreTensorVal_shape, shapeProd_onnxShapeToCoreShape] at hi2; exact hi2
                exact hY4DataSpec i hi1 hi2'
              exact ⟨nv2, vGath4, [], env2, rfl, Nat.le_refl _, hVGathLt, (fun _ hm => by cases hm),
                rfl, hYEq ▸ hCore2, (fun _ _ => rfl), (fun _ _ => rfl)⟩
            · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte]
              cases hEm : emitReshapeBridged baseName vGath4 gathered4Sh outCoreSh nv2 with
              | mk nv3 p3 =>
                rcases p3 with ⟨outVid, postNds⟩
                have hRsh : evalReshape outCoreSh.toArray y4 = some (liftOnnxToCoreTensorVal ySpec) := by
                  unfold evalReshape
                  have hP : shapeProd y4.shape = shapeProd outCoreSh := by
                    rw [hY4Sh, ← hProdOut4]; exact (shapeProd_onnxShapeToCoreShape outShape).symm
                  have hPosOutC : outCoreSh.toArray.all (· > 0) = true := by
                    rw [← Array.all_toList]
                    have hLog := (onnxShapeToDims?_eq_logicalToDims?_core outShape).symm.trans
                      (Option.isSome_iff_exists.mp hOutDimsSome).choose_spec
                    simpa using logicalToDims?_all_pos hLog
                  simp only [List.toList_toArray, hP, ↓reduceDIte, hPosOutC, ↓reduceIte, Option.some.injEq]
                  apply tensorVal_ext_u16 (by simp [liftOnnxToCoreTensorVal, ySpec, outCoreSh])
                  intro i hi1 hi2
                  have hi2' : i < shapeProd ySpec.shape := by
                    rw [liftOnnxToCoreTensorVal_shape, shapeProd_onnxShapeToCoreShape] at hi2; exact hi2
                  exact hY4DataSpec i (hP ▸ hi1) hi2'
                obtain ⟨envMid, rfl, hGe, hNoL, hEv, hLo, hHi⟩ :=
                  emitReshapeBridged_sim hEm hVGathLt hCore2 hY4Sh hRsh
                exact ⟨outVid + 1, outVid, postNds, Env.set envMid outVid (liftFp16Tensor (liftOnnxToCoreTensorVal ySpec)),
                  rfl, by omega, Nat.lt_succ_self _, hNoL, hEv, Env.set_eq _ _ _,
                  fun v hv => by rw [Env.set_ne _ _ _ v (by omega), hLo v hv],
                  fun v hv => by rw [Env.set_ne _ _ _ v (by omega), hHi v (by omega)]⟩
          obtain ⟨nv3, outVid, postNds, env3, hPostEq, hLe3, hOutLt, hNoL3, hEv3, hCore3, hLo3, hHi3⟩ := hPostStep
          rw [hPostEq] at h11; cases h11
          have hNoLutAll : ∀ n ∈ preNds ++ gathNds ++ postNds, ∀ a, n.op ≠ .lut a := by
            intro n hm a
            rcases List.mem_append.mp hm with hm12 | hm3
            · rcases List.mem_append.mp hm12 with hm1 | hm2
              · exact hNoL1 n hm1 a
              · exact hNoL2 n hm2 a
            · exact hNoL3 n hm3 a
          have hEvAll : evalNodes onnxCoreQuantSem envCore (preNds ++ gathNds ++ postNds) = some env3 := by
            rw [evalNodes_append, evalNodes_append, hEv1, Option.bind_some, hEv2, Option.bind_some, hEv3]
          refine ⟨_, env3, hEvalSpec, hEvAll, ?_, fun hNN => ⟨?_, ?_⟩⟩
          · exact lowerStateRel_add_mp_act hRel hFreshEnv (Nat.le_trans hLe1 (Nat.le_trans hLe2 hLe3)) hOutLt rfl hOutDimsSome hCore3
              (fun v hv => by
                rw [hLo3 v (Nat.lt_of_lt_of_le hv (Nat.le_trans hLe1 hLe2)),
                    hLo2 v (Nat.lt_of_lt_of_le hv hLe1), hLo1 v hv])
              (fun v hv => by
                rw [hHi3 v hv, hHi2 v (Nat.le_trans hLe3 hv), hHi1 v (Nat.le_trans (Nat.le_trans hLe2 hLe3) hv)]
                exact hRel.freshCore v (Nat.le_trans (Nat.le_trans hLe1 (Nat.le_trans hLe2 hLe3)) hv))
          · rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLutAll]; exact hEvAll
          · obtain ⟨tv0, hO0, hNN0⟩ := hNN.1 nd.inputs[0]! inVid inShape hLu
            have hEq : tv0 = tvIn := Option.some.inj (hO0.symm.trans hOnnxIn)
            subst hEq
            exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN (hYSpecNN hNN0)

end Vane.Proofs.E2E
