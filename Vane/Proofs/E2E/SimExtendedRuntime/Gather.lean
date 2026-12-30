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

private theorem have_elim {α β : Type} {a : α} {f : α → β} {r : β} {P : Prop}
    (hk : f a = r → P) : (have x := a; f x) = r → P := hk

private theorem except_throw_cps {ε α β : Type} {e : ε} {k : α → Except ε β} {r : β} {P : Prop} :
    (throw e >>= k) = .ok r → P :=
  fun h => nomatch h

private theorem except_ite_throw_cps {ε α β : Type} {c : Bool} {e : ε}
    {k : α → Except ε β} {rest : Except ε β} {r : β} {P : Prop}
    (hk : c = false → rest = .ok r → P) :
    (if c = true then throw e >>= k else rest) = .ok r → P := by
  cases c with | true => exact except_throw_cps | false => exact hk rfl

private theorem except_ite_throw_jp {ε β : Type} {c : Bool} {e : ε}
    {k : Unit → Except ε β} {r : β} {P : Prop}
    (hk : c = false → k () = .ok r → P) :
    (have __do_jp := k; if c = true then (throw e : Except ε Unit) >>= __do_jp else __do_jp ()) = .ok r → P := by
  cases c with | true => exact except_throw_cps | false => exact hk rfl

private theorem except_ite_prop_throw_jp {ε β : Type} {p : Prop} [Decidable p] {e : ε}
    {k : Unit → Except ε β} {r : β} {P : Prop}
    (hk : ¬p → k () = .ok r → P) :
    (have __do_jp := k; if p then (throw e : Except ε Unit) >>= __do_jp else __do_jp ()) = .ok r → P := by
  intro h
  by_cases hp : p
  · rw [ite_eq_left hp] at h; cases h
  · rw [ite_eq_right hp] at h; exact hk hp h

private theorem except_bind_cps {ε α β : Type} {m : Except ε α}
    {k : α → Except ε β} {r : β} {P : Prop}
    (hk : ∀ a, m = .ok a → k a = .ok r → P) :
    (m >>= k) = .ok r → P := by
  cases m with | error _ => exact fun h => nomatch h | ok a => exact hk a rfl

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

private def gatherActTensor (tvIn : TensorVal UInt16) (idxShape : List Nat)
    (ax : Nat) (normIdx : List Nat) (hNInPos : 0 < shapeProd tvIn.shape) : TensorVal UInt16 := {
  shape := tvIn.shape.take ax ++ idxShape ++ tvIn.shape.drop (ax + 1)
  data := fun outIdx =>
    let postShape := tvIn.shape.drop (ax + 1)
    let idxSize := shapeProd idxShape
    let postSize := shapeProd postShape
    let axPostSize := tvIn.shape.getD ax 0 * postSize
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

private theorem gatherActTensor_nonNaN {tvIn : TensorVal UInt16} {idxShape : List Nat}
    {ax : Nat} {normIdx : List Nat} {hNInPos : 0 < shapeProd tvIn.shape}
    (hInNN : ∀ idx, isF16NaN (tvIn.data idx) = false) :
    ∀ idx, isF16NaN ((gatherActTensor tvIn idxShape ax normIdx hNInPos).data idx) = false := by
  intro idx; dsimp only [gatherActTensor]; split
  · exact hInNN _
  · split <;> exact hInNN _

private theorem evalOnnxGatherAct_ext_ok {opset : Int} {evalSt : OnnxEvalState} {nd : OnnxNode}
    {rawAxis : Int} {tvIn : TensorVal UInt16} {idxSpec : OnnxInt64InitSpec} {normIdx : List Nat}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFreshEval : checkOutputsFreshInState evalSt [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Gather")
    (hIO : (nd.inputs.size != 2 || nd.outputs.size != 1) = false)
    (hNotI640 : (onnxInt64EnvLookup evalSt.int64Inits nd.inputs[0]!).isSome = false)
    (hRawAx : parseOnnxGatherAxisAux false 0 nd.attributes.toList = .ok rawAxis)
    (hOnnxIn : onnxValEnvLookup evalSt.env nd.inputs[0]! = some tvIn)
    (hIdxE : onnxInt64EnvLookup evalSt.int64Inits nd.inputs[1]! = some idxSpec)
    (hIdxRk : ¬(idxSpec.shape.length > 1))
    (hRkNe0 : (tvIn.shape.length == 0) = false)
    (hAxBnd : (decide ((if rawAxis < 0 then rawAxis + (tvIn.shape.length : Int) else rawAxis) < 0) ||
        decide ((if rawAxis < 0 then rawAxis + (tvIn.shape.length : Int) else rawAxis) ≥ (tvIn.shape.length : Int))) = false)
    (hNorm : normalizeGatherIndicesAux (tvIn.shape.getD
        (if rawAxis < 0 then rawAxis + (tvIn.shape.length : Int) else rawAxis).toNat 0)
        idxSpec.values.toList = .ok normIdx)
    (hOutPosB : (!(tvIn.shape.take (if rawAxis < 0 then rawAxis + (tvIn.shape.length : Int) else rawAxis).toNat ++
        idxSpec.shape ++ tvIn.shape.drop ((if rawAxis < 0 then rawAxis + (tvIn.shape.length : Int) else rawAxis).toNat + 1)).all (· > 0)) = false)
    (hNInPos : 0 < shapeProd tvIn.shape) :
    evalOnnxNodeExtended opset evalSt nd =
      .ok { evalSt with env := (nd.outputs[0]!, gatherActTensor tvIn idxSpec.shape
        (if rawAxis < 0 then rawAxis + (tvIn.shape.length : Int) else rawAxis).toNat normIdx hNInPos) :: evalSt.env } := by
  have hIdxLe1 : idxSpec.shape.length ≤ 1 := Nat.le_of_not_lt hIdxRk
  have hEvalAct : evalOnnxGatherAct evalSt nd =
      .ok { evalSt with env := (nd.outputs[0]!, gatherActTensor tvIn idxSpec.shape
        (if rawAxis < 0 then rawAxis + (tvIn.shape.length : Int) else rawAxis).toNat normIdx hNInPos) :: evalSt.env } := by
    unfold evalOnnxGatherAct
    simp only [bind, Except.bind, pure, Except.pure, hIO, hRawAx, hOnnxIn, hIdxE, hIdxRk,
      hRkNe0, hAxBnd, hNorm, hOutPosB, hNInPos, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
    rfl
  unfold evalOnnxNodeExtended evalOnnxGatherExtended
  simp only [bind, Except.bind, hDom, Bool.false_eq_true, ↓reduceIte,
    hFreshEval, hOp, hIO, hNotI640, hIdxE, hIdxLe1, hEvalAct]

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

private theorem rank5_base_idx_lt {s k h dh sel si hi di : Nat}
    (hSelLt : sel < k) (hSi : si < s) (hHi : hi < h) (hDi : di < dh)
    {sh : List Nat} (hBSh : sh = [1, s, k * h * dh] ∨ sh = [1, 1, s, k * h * dh]) :
    ((si * k + sel) * h + hi) * dh + di < shapeProd sh := by
  have hProdB : shapeProd sh = s * k * h * dh := by
    rcases hBSh with rfl | rfl <;> simp [shapeProd, Nat.mul_assoc]
  rw [hProdB]
  have h1' : hi * dh + di < h * dh := by
    have := Nat.mul_le_mul_right dh (Nat.succ_le_of_lt hHi); rw [Nat.succ_mul] at this; omega
  have h2' : si * k + sel < s * k := by
    have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hSi); rw [Nat.succ_mul] at this; omega
  have h3' := Nat.mul_le_mul_right (h * dh) (Nat.succ_le_of_lt h2')
  rw [Nat.succ_mul] at h3'
  have : ((si * k + sel) * h + hi) * dh + di = (si * k + sel) * (h * dh) + (hi * dh + di) := by
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have : s * k * h * dh = (s * k) * (h * dh) := by simp [Nat.mul_assoc]
  omega

private theorem lowerGatherAct_sym_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    {rawAxis : Int} {idxSpec : OnnxInt64InitSpec}
    {baseVid : ValueId} {baseSh : List Nat} {s k h dh sel : Nat} {batchFirst swapSH : Bool}
    {nv1 outVid : Nat}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFreshEval : checkOutputsFreshInState evalSt [] nd.outputs.toList = .ok ())
    (hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none)
    (hOp : nd.opType = "Gather")
    (hIO : (nd.inputs.size != 2 || nd.outputs.size != 1) = false)
    (hNotI640 : (onnxInt64EnvLookup evalSt.int64Inits nd.inputs[0]!).isSome = false)
    (hRawAx : parseOnnxGatherAxisAux false 0 nd.attributes.toList = .ok rawAxis)
    (hIdxE : onnxInt64EnvLookup evalSt.int64Inits nd.inputs[1]! = some idxSpec)
    (hIdxRk : ¬(idxSpec.shape.length > 1))
    (hSv : lookupSymView st.symViews nd.inputs[0]! = some (.packedPermuted baseVid baseSh s k h dh batchFirst swapSH))
    (hAxBnd : (decide ((if rawAxis < 0 then rawAxis + (5 : Int) else rawAxis) < 0) ||
        decide ((if rawAxis < 0 then rawAxis + (5 : Int) else rawAxis) ≥ (5 : Int))) = false)
    (hExpAx : ((if rawAxis < 0 then rawAxis + (5 : Int) else rawAxis).toNat !=
        (if batchFirst then 1 else 0) || !idxSpec.shape.isEmpty) = false)
    (hNorm : normalizeGatherIndicesAux k idxSpec.values.toList = .ok [sel])
    (hOutDimsN : (onnxShapeToDims? (if swapSH then [1, h, s, dh] else [1, s, h, dh])).isNone = false)
    (hEmC : emitPackedRank5Collapse4D (if nd.name.isEmpty then nd.outputs[0]! else nd.name)
        baseVid s k h dh sel swapSH st.nextVid = .ok (nv1, outVid, nds))
    (hSt' : st' = { st with nextVid := nv1, mp := (nd.outputs[0]!, outVid, if swapSH then [1, h, s, dh] else [1, s, h, dh], false) :: st.mp })
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  subst hSt'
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
  have hAxEq' : (if rawAxis < 0 then rawAxis + (tvSv.shape.length : Int) else rawAxis).toNat =
      if batchFirst then 1 else 0 := by rw [hRk5]; exact hAxEq
  have hYEq : gatherActTensor tvSv idxSpec.shape
      (if rawAxis < 0 then rawAxis + (tvSv.shape.length : Int) else rawAxis).toNat [sel] hNInPos = yCore := by
    apply tensorVal_ext_u16 (by dsimp only [gatherActTensor]; rw [hAxEq', hOutShEq, hYCoreSh])
    intro i hi1 hi2
    have hPPos : 0 < h * s * dh := Nat.mul_pos (Nat.mul_pos hh hs) hdh
    have hPNe : (h * s * dh == 0) = false := beq_false_of_ne (Nat.ne_of_gt hPPos)
    dsimp only [gatherActTensor]
    simp only [hAxEq', hPostSize, hIdxEmpty, shapeProd, Nat.mod_one, Nat.div_one, hPNe,
      show (1 == 0) = false from rfl, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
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
      have hInBaseLt := rank5_base_idx_lt hSelLt hSi hHi hDi hBaseTvSh2
      have h1p := hPermData sel si hi di hSelLt hSi hHi hDi (by rwa [← hOutSv]) hInBaseLt
      have h2p := hYCoreData si hi di hSi hHi hDi (by rwa [← hIEq]) hInBaseLt
      simp only [↓reduceIte] at h1p h2p
      rw [show (⟨sel * (h * s * dh) + i, hFlatSvLt⟩ : Fin _) = ⟨_, by rwa [← hOutSv]⟩ from Fin.ext hOutSv, h1p,
          show (⟨i, hi2⟩ : Fin _) = ⟨_, by rwa [← hIEq]⟩ from Fin.ext hIEq, h2p]
    | false =>
      obtain ⟨si, hi, di, hSi, hHi, hDi, _, hFl⟩ := unflatten_4d_coords' hs hh hdh (hYCoreSh ▸ hi2)
      have hIEq : i = (si * h + hi) * dh + di := by
        rw [← hFl, flatIndex_4d_eq', Nat.add_mul, Nat.mul_assoc]
      have hOutSv : sel * (h * s * dh) + i = ((sel * s + si) * h + hi) * dh + di := by
        rw [hIEq]; simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]; rw [Nat.mul_left_comm h s dh]
      have hInBaseLt := rank5_base_idx_lt hSelLt hSi hHi hDi hBaseTvSh2
      have h1p := hPermData sel si hi di hSelLt hSi hHi hDi (by rwa [← hOutSv]) hInBaseLt
      have h2p := hYCoreData si hi di hSi hHi hDi (by rwa [← hIEq]) hInBaseLt
      simp only [Bool.false_eq_true, ↓reduceIte] at h1p h2p
      rw [show (⟨sel * (h * s * dh) + i, hFlatSvLt⟩ : Fin _) = ⟨_, by rwa [← hOutSv]⟩ from Fin.ext hOutSv, h1p,
          show (⟨i, hi2⟩ : Fin _) = ⟨_, by rwa [← hIEq]⟩ from Fin.ext hIEq, h2p]
  have hEval := evalOnnxGatherAct_ext_ok (opset := opset) hDom hFreshEval hOp hIO hNotI640 hRawAx hOnnxSv hIdxE hIdxRk
    (by rw [hRk5]; rfl) (by rw [hRk5]; exact hAxBnd) (by rw [hAxEq', hAxDim]; exact hNorm)
    (by rw [hAxEq', hOutShEq, hOutPos]; rfl) hNInPos
  rw [hYEq] at hEval
  have hLiftY : liftOnnxToCoreTensorVal yCore = yCore := by
    apply liftOnnxToCoreTensorVal_eq_self; rw [hYCoreSh]; cases swapSH <;> rfl
  refine ⟨_, envCore', hEval, hEvCore, ?_, fun hNN => ⟨?_, ?_⟩⟩
  · exact lowerStateRel_add_mp_act hRel hFreshEnv hLe1 hOutLt hYCoreSh hOutDimsSome
      (hLiftY.symm ▸ hCoreOut) hLo (fun v hv => (hHi v hv).trans (hRel.freshCore v (Nat.le_trans hLe1 hv)))
  · rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLut]; exact hEvCore
  · obtain ⟨tv0, hO0, hNN0⟩ := hNN.2 nd.inputs[0]! _ hSv
    have hEq : tv0 = tvSv := Option.some.inj (hO0.symm.trans hOnnxSv)
    subst hEq
    exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN (hYEq ▸ gatherActTensor_nonNaN hNN0)

private theorem shapeProd_append_list (l1 l2 : List Nat) :
    shapeProd (l1 ++ l2) = shapeProd l1 * shapeProd l2 := by
  induction l1 with
  | nil => simp [shapeProd]
  | cons a r ih => simp [shapeProd, ih, Nat.mul_assoc]

private theorem array_getD_toArray_eq (l : List Nat) (j : Nat) :
    l.toArray.getD j 0 = l.getD j 0 := by
  unfold Array.getD
  by_cases hj : j < l.length <;> simp [List.getD_eq_getElem?_getD, hj]

private theorem flatIndex_gather_ax1 {c h w ci hi wi : Nat} {normIdx : List Nat}
    (hh : 0 < h) (hw : 0 < w) (hCi : ci < normIdx.length) (hHi : hi < h) (hWi : wi < w) :
    (flatIndex [1, normIdx.length, h, w] [0, ci, hi, wi] / shapeProd [h, w] / normIdx.length) * (c * shapeProd [h, w]) +
      normIdx.toArray.getD ((flatIndex [1, normIdx.length, h, w] [0, ci, hi, wi] / shapeProd [h, w]) % normIdx.length) 0 * shapeProd [h, w] +
      flatIndex [1, normIdx.length, h, w] [0, ci, hi, wi] % shapeProd [h, w] =
    flatIndex [1, c, h, w] [0, normIdx.getD ci 0, hi, wi] := by
  have hPost : shapeProd [h, w] = h * w := by simp [shapeProd]
  have hSub : hi * w + wi < h * w := by
    have := Nat.mul_le_mul_right w hHi; rw [Nat.succ_mul] at this; omega
  rw [hPost, flatIndex_4d_eq', flatIndex_4d_eq', Nat.mul_comm ci (h * w), Nat.add_assoc (h * w * ci),
      Nat.mul_add_div (Nat.mul_pos hh hw), Nat.div_eq_of_lt hSub, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hSub, Nat.div_eq_of_lt hCi, Nat.mod_eq_of_lt hCi,
      Nat.zero_mul, Nat.zero_add, array_getD_toArray_eq]
  omega

private theorem flatIndex_gather_ax2 {c h w ci hi wi : Nat} {normIdx : List Nat}
    (hw : 0 < w) (hNormPos : 0 < normIdx.length) (hHi : hi < normIdx.length) (hWi : wi < w) :
    (flatIndex [1, c, normIdx.length, w] [0, ci, hi, wi] / shapeProd [w] / normIdx.length) * (h * shapeProd [w]) +
      normIdx.toArray.getD ((flatIndex [1, c, normIdx.length, w] [0, ci, hi, wi] / shapeProd [w]) % normIdx.length) 0 * shapeProd [w] +
      flatIndex [1, c, normIdx.length, w] [0, ci, hi, wi] % shapeProd [w] =
    flatIndex [1, c, h, w] [0, ci, normIdx.getD hi 0, wi] := by
  have hPost : shapeProd [w] = w := by simp [shapeProd]
  rw [hPost, flatIndex_4d_eq', flatIndex_4d_eq']
  have hMul : ci * (normIdx.length * w) + hi * w + wi = w * (ci * normIdx.length + hi) + wi := by
    have := Nat.mul_assoc ci normIdx.length w; rw [← this, ← Nat.add_mul, Nat.mul_comm]
  rw [hMul, Nat.mul_add_div hw, Nat.div_eq_of_lt hWi, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hWi,
      Nat.mul_comm ci normIdx.length, Nat.mul_add_div hNormPos,
      Nat.div_eq_of_lt hHi, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hHi, array_getD_toArray_eq]

private theorem flatIndex_gather_ax3 {c h w ci hi wi : Nat} {normIdx : List Nat}
    (hNormPos : 0 < normIdx.length) (hWi : wi < normIdx.length) :
    (flatIndex [1, c, h, normIdx.length] [0, ci, hi, wi] / 1 / normIdx.length) * (w * 1) +
      normIdx.toArray.getD ((flatIndex [1, c, h, normIdx.length] [0, ci, hi, wi] / 1) % normIdx.length) 0 * 1 +
      flatIndex [1, c, h, normIdx.length] [0, ci, hi, wi] % 1 =
    flatIndex [1, c, h, w] [0, ci, hi, normIdx.getD wi 0] := by
  rw [flatIndex_4d_eq', flatIndex_4d_eq', Nat.div_one, Nat.mod_one, Nat.add_zero, Nat.mul_one, Nat.mul_one]
  have hMul : ci * (h * normIdx.length) + hi * normIdx.length + wi = normIdx.length * (ci * h + hi) + wi := by
    have := Nat.mul_assoc ci h normIdx.length; rw [← this, ← Nat.add_mul, Nat.mul_comm]
  rw [hMul, Nat.mul_add_div hNormPos, Nat.div_eq_of_lt hWi, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hWi, array_getD_toArray_eq, Nat.add_mul, Nat.mul_assoc]

private theorem gather_canon4_props
    {inShape idxShape normIdx : List Nat} {ax c h w ax4 : Nat}
    (hInPos : inShape.all (· > 0) = true)
    (hAxLtRank : ax < inShape.length)
    (hIdxLe1 : idxShape.length ≤ 1)
    (hIdxSizeEq : shapeProd idxShape = normIdx.length)
    (hNormPos : 0 < normIdx.length)
    (hNormBnds : ∀ x ∈ normIdx, x < inShape.getD ax 0)
    (hOutDimsSome : (onnxShapeToDims? (inShape.take ax ++ idxShape ++ inShape.drop (ax + 1))).isSome = true)
    (hCanon :
      (inShape = [1, c, h, w] ∧ ax4 = ax) ∨
      (inShape = [c, h, w] ∧ ax4 = ax + 1) ∨
      (inShape = [1, w] ∧ ax = 0 ∧ c = 1 ∧ h = 1 ∧ ax4 = 2) ∨
      (inShape = [1, c] ∧ ax ≠ 0 ∧ h = 1 ∧ w = 1 ∧ ax4 = 1) ∨
      (inShape = [h, w] ∧ c = 1 ∧ ax4 = ax + 2)) :
    0 < c ∧ 0 < h ∧ 0 < w ∧ ax4 < 4 ∧
    shapeProd inShape = shapeProd [1, c, h, w] ∧
    shapeProd (inShape.take ax ++ idxShape ++ inShape.drop (ax + 1)) =
      shapeProd (([1, c, h, w] : List Nat).set ax4 normIdx.length) ∧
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
      let postSize := shapeProd (inShape.drop (ax + 1))
      let idxSize := shapeProd idxShape
      0 < postSize ∧ 0 < idxSize ∧
      (outFlat / postSize / idxSize) * (inShape.getD ax 0 * postSize) +
        normIdx.toArray.getD ((outFlat / postSize) % idxSize) 0 * postSize +
        outFlat % postSize =
      flatIndex [1, c, h, w] [0, ciIn, hiIn, wiIn] := by
  rcases hCanon with ⟨rfl, hAx4Eq⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, hNe0, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · subst ax4
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hInPos
    have hAxLt4 : ax < 4 := by simpa using hAxLtRank
    have hAxCases : ax = 0 ∨ ax = 1 ∨ ax = 2 ∨ ax = 3 := by omega
    have hOutProd : shapeProd ([1, c, h, w].take ax ++ idxShape ++ [1, c, h, w].drop (ax + 1)) =
        shapeProd (([1, c, h, w] : List Nat).set ax normIdx.length) := by
      simp only [shapeProd_append_list, hIdxSizeEq]
      rcases hAxCases with hA | hA | hA | hA <;> rw [hA] <;> simp [shapeProd, Nat.mul_assoc]
    have hAx0Len : ax = 0 → normIdx.length = 1 := by
      intro hA0
      have hO : [1, c, h, w].take ax ++ idxShape ++ [1, c, h, w].drop (ax + 1) = idxShape ++ [c, h, w] := by
        simp [hA0]
      cases hIS : idxShape with
      | nil => rw [← hIdxSizeEq, hIS]; rfl
      | cons k0 restI =>
        cases restI with
        | cons _ _ => simp [hIS] at hIdxLe1
        | nil =>
          rw [hO, hIS] at hOutDimsSome
          obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hOutDimsSome
          unfold onnxShapeToDims? logicalToDims? at hd
          dsimp only [List.cons_append, List.nil_append] at hd
          cases k0 with
          | zero => cases hd
          | succ k0' =>
            cases k0' with
            | zero => rw [← hIdxSizeEq, hIS]; rfl
            | succ _ => cases hd
    refine ⟨hInPos.2.1, hInPos.2.2.1, hInPos.2.2.2, hAxLt4, rfl, hOutProd, rfl, hAx0Len, fun ci hi wi hCi hHi hWi => ?_⟩
    rcases hAxCases with rfl | rfl | rfl | rfl
    · have hL1 := hAx0Len rfl
      simp only [hIdxSizeEq, hL1, List.set, List.getD_cons_zero, List.getD_cons_succ, List.drop] at hCi hHi hWi ⊢
      have hPost : shapeProd [c, h, w] = c * (h * w) := by simp [shapeProd]
      have hLt : ci * (h * w) + hi * w + wi < c * (h * w) := by
        simpa [flatIndex_4d_eq', shapeProd] using flatIndex_4d_lt' hCi hHi hWi
      refine ⟨by rw [hPost]; exact Nat.mul_pos hInPos.2.1 (Nat.mul_pos hInPos.2.2.1 hInPos.2.2.2), Nat.zero_lt_one, ?_⟩
      change (flatIndex [1, c, h, w] [0, ci, hi, wi] / shapeProd [c, h, w] / 1) * (1 * shapeProd [c, h, w]) +
        normIdx.toArray.getD ((flatIndex [1, c, h, w] [0, ci, hi, wi] / shapeProd [c, h, w]) % 1) 0 * shapeProd [c, h, w] +
        flatIndex [1, c, h, w] [0, ci, hi, wi] % shapeProd [c, h, w] = flatIndex [1, c, h, w] [0, ci, hi, wi]
      rw [hPost, flatIndex_4d_eq', Nat.div_eq_of_lt hLt, Nat.mod_eq_of_lt hLt]
      have hSel0 : normIdx.toArray.getD 0 0 = 0 := by
        rw [array_getD_toArray_eq]
        have hB := hNormBnds _ (List.getElem_mem (by omega : 0 < normIdx.length))
        have hEq0 : normIdx.getD 0 0 = normIdx[0]'(by omega) := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < normIdx.length)]
        rw [hEq0]; simp at hB; omega
      simp [hSel0]
    · simp only [hIdxSizeEq, List.set, List.getD_cons_zero, List.getD_cons_succ, List.drop] at hCi hHi hWi ⊢
      exact ⟨by simp [shapeProd, hInPos.2.2.1, hInPos.2.2.2], hNormPos,
        flatIndex_gather_ax1 hInPos.2.2.1 hInPos.2.2.2 hCi hHi hWi⟩
    · simp only [hIdxSizeEq, List.set, List.getD_cons_zero, List.getD_cons_succ, List.drop] at hCi hHi hWi ⊢
      exact ⟨by simp [shapeProd, hInPos.2.2.2], hNormPos,
        flatIndex_gather_ax2 hInPos.2.2.2 hNormPos hHi hWi⟩
    · simp only [hIdxSizeEq, List.set, List.getD_cons_zero, List.getD_cons_succ, List.drop] at hCi hHi hWi ⊢
      exact ⟨Nat.zero_lt_one, hNormPos, flatIndex_gather_ax3 hNormPos hWi⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hInPos
    have hAxLt3 : ax < 3 := by simpa using hAxLtRank
    have hAxCases : ax = 0 ∨ ax = 1 ∨ ax = 2 := by omega
    have hOutProd : shapeProd ([c, h, w].take ax ++ idxShape ++ [c, h, w].drop (ax + 1)) =
        shapeProd (([1, c, h, w] : List Nat).set (ax + 1) normIdx.length) := by
      simp only [shapeProd_append_list, hIdxSizeEq]
      rcases hAxCases with hA | hA | hA <;> rw [hA] <;> simp [shapeProd, Nat.mul_assoc]
    refine ⟨hInPos.1, hInPos.2.1, hInPos.2.2, by omega, by simp [shapeProd], hOutProd,
      by rcases hAxCases with rfl | rfl | rfl <;> rfl, fun h => by omega, fun ci hi wi hCi hHi hWi => ?_⟩
    rcases hAxCases with rfl | rfl | rfl
    · simp only [hIdxSizeEq, List.set, List.getD_cons_zero, List.getD_cons_succ, List.drop] at hCi hHi hWi ⊢
      exact ⟨by simp [shapeProd, hInPos.2.1, hInPos.2.2], hNormPos,
        flatIndex_gather_ax1 hInPos.2.1 hInPos.2.2 hCi hHi hWi⟩
    · simp only [hIdxSizeEq, List.set, List.getD_cons_zero, List.getD_cons_succ, List.drop] at hCi hHi hWi ⊢
      exact ⟨by simp [shapeProd, hInPos.2.2], hNormPos,
        flatIndex_gather_ax2 hInPos.2.2 hNormPos hHi hWi⟩
    · simp only [hIdxSizeEq, List.set, List.getD_cons_zero, List.getD_cons_succ, List.drop] at hCi hHi hWi ⊢
      exact ⟨Nat.zero_lt_one, hNormPos, flatIndex_gather_ax3 hNormPos hWi⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hInPos
    have hOutProd : shapeProd ([1, w].take 0 ++ idxShape ++ [1, w].drop 1) =
        shapeProd [1, 1, normIdx.length, w] := by
      simp [shapeProd_append_list, hIdxSizeEq, shapeProd]
    refine ⟨Nat.zero_lt_one, Nat.zero_lt_one, hInPos.2, by omega, by simp [shapeProd],
      hOutProd, rfl, fun h => by omega, fun ci hi wi hCi hHi hWi => ?_⟩
    simp only [hIdxSizeEq, List.set, List.getD_cons_zero, List.getD_cons_succ, List.drop] at hCi hHi hWi ⊢
    exact ⟨by simp [shapeProd, hInPos.2], hNormPos,
      flatIndex_gather_ax2 hInPos.2 hNormPos hHi hWi⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hInPos
    have hAxLt2 : ax < 2 := by simpa using hAxLtRank
    have hA1 : ax = 1 := by omega
    subst hA1
    have hOutProd : shapeProd ([1, c].take 1 ++ idxShape ++ [1, c].drop 2) =
        shapeProd [1, normIdx.length, 1, 1] := by
      simp [hIdxSizeEq, shapeProd]
    refine ⟨hInPos.2, Nat.zero_lt_one, Nat.zero_lt_one, by omega, by simp [shapeProd],
      hOutProd, rfl, fun h => by omega, fun ci hi wi hCi hHi hWi => ?_⟩
    simp only [hIdxSizeEq, List.set, List.getD_cons_zero, List.getD_cons_succ, List.drop] at hCi hHi hWi ⊢
    have hHi0 : hi = 0 := by omega
    have hWi0 : wi = 0 := by omega
    subst hHi0; subst hWi0
    refine ⟨Nat.zero_lt_one, hNormPos, ?_⟩
    simp only [flatIndex_4d_eq', shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero,
      Nat.div_one, Nat.mod_one, Nat.div_eq_of_lt hCi, Nat.mod_eq_of_lt hCi, array_getD_toArray_eq,
      ↓reduceIte, show (1 = 2) ↔ False from by decide, show (1 = 3) ↔ False from by decide]
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hInPos
    have hAxLt2 : ax < 2 := by simpa using hAxLtRank
    have hAx01 : ax = 0 ∨ ax = 1 := by omega
    have hOutProd : shapeProd ([h, w].take ax ++ idxShape ++ [h, w].drop (ax + 1)) =
        shapeProd (([1, 1, h, w] : List Nat).set (ax + 2) normIdx.length) := by
      simp only [shapeProd_append_list, hIdxSizeEq]
      rcases hAx01 with hA | hA <;> rw [hA] <;> simp [shapeProd]
    refine ⟨Nat.zero_lt_one, hInPos.1, hInPos.2, by omega, by simp [shapeProd], hOutProd,
      by rcases hAx01 with rfl | rfl <;> rfl, fun h => by omega, fun ci hi wi hCi hHi hWi => ?_⟩
    rcases hAx01 with rfl | rfl
    · simp only [hIdxSizeEq, List.set, List.getD_cons_zero, List.getD_cons_succ, List.drop] at hCi hHi hWi ⊢
      exact ⟨by simp [shapeProd, hInPos.2], hNormPos,
        flatIndex_gather_ax2 hInPos.2 hNormPos hHi hWi⟩
    · simp only [hIdxSizeEq, List.set, List.getD_cons_zero, List.getD_cons_succ, List.drop] at hCi hHi hWi ⊢
      exact ⟨Nat.zero_lt_one, hNormPos, flatIndex_gather_ax3 hNormPos hWi⟩

private theorem lowerGatherAct_fast_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    {inVid : ValueId} {m k sel : Nat} {tvIn : TensorVal UInt16}
    {hNInPos : 0 < shapeProd tvIn.shape}
    (hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none)
    (hLu : lookupLowerMap st.mp nd.inputs[0]! = some (inVid, [1, m, k], false))
    (hOnnxIn : onnxValEnvLookup evalSt.env nd.inputs[0]! = some tvIn)
    (hCoreIn : envCore inVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal tvIn)))
    (hTvSh : tvIn.shape = [1, m, k])
    (hInPos : ([1, m, k] : List Nat).all (· > 0) = true)
    (hSelLt : sel < m)
    (hOutDimsSome : (onnxShapeToDims? [1, k]).isSome = true)
    (hEvalSpec : evalOnnxNodeExtended opset evalSt nd =
      .ok { evalSt with env := (nd.outputs[0]!, gatherActTensor tvIn [] 1 [sel] hNInPos) :: evalSt.env })
    (hRel : LowerStateRel st evalSt envCore)
    (hFastEq :
      let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
      let slNd : IRNode CoreOp := {
        name := s!"{baseName}_gsl3"
        op := .slice #[0, sel, 0] #[1, sel + 1, k] #[1, 1, 1]
        inputs := #[inVid]
        outputs := #[(st.nextVid, { shape := #[1, 1, k], dtype := .fp16 })]
      }
      let (nv2, outVid, rshNds) := emitReshapeBridged baseName st.nextVid [1, 1, k] (onnxShapeToCoreShape [1, k]) (st.nextVid + 1)
      (Except.ok ({ st with nextVid := nv2, mp := (nd.outputs[0]!, outVid, [1, k], false) :: st.mp }, slNd :: rshNds) :
        Except String (LowerState × List (IRNode CoreOp))) = .ok (st', nds)) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  have hm : 0 < m := by simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hInPos; exact hInPos.2.1
  have hk : 0 < k := by simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hInPos; exact hInPos.2.2.1
  have hLiftSelf : liftOnnxToCoreTensorVal tvIn = tvIn :=
    liftOnnxToCoreTensorVal_eq_self tvIn (by rw [hTvSh]; rfl)
  obtain ⟨tSl, hSlEv, hSlSh, hSlData⟩ := evalSlice_3d_axis1 hm hk hSelLt tvIn hTvSh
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
  cases hEmR : emitReshapeBridged baseName st.nextVid [1, 1, k] (onnxShapeToCoreShape [1, k]) (st.nextVid + 1) with
  | mk nv2 p2 =>
    rcases p2 with ⟨outVid, rshNds⟩
    dsimp only at hFastEq; rw [hEmR] at hFastEq; dsimp only at hFastEq; cases hFastEq
    let ySpec := gatherActTensor tvIn [] 1 [sel] hNInPos
    have hYSpecSh : ySpec.shape = [1, k] := by dsimp only [ySpec, gatherActTensor]; rw [hTvSh]; rfl
    have hRsh : evalReshape (onnxShapeToCoreShape [1, k]).toArray tSl =
        some (liftOnnxToCoreTensorVal ySpec) := by
      unfold evalReshape
      have hP : shapeProd tSl.shape = shapeProd (onnxShapeToCoreShape [1, k]) := by
        rw [hSlSh, shapeProd_onnxShapeToCoreShape]; simp [shapeProd]
      have hPosC : (onnxShapeToCoreShape [1, k]).toArray.all (· > 0) = true := by
        rw [← Array.all_toList]; simp [onnxShapeToCoreShape, hk]
      simp only [List.toList_toArray, hP, ↓reduceDIte, hPosC, ↓reduceIte, Option.some.injEq]
      apply tensorVal_ext_u16 (by rw [liftOnnxToCoreTensorVal_shape, hYSpecSh])
      intro i hi1 hi2
      have hiK : i < k := by
        rw [liftOnnxToCoreTensorVal_shape, hYSpecSh] at hi2
        simpa [onnxShapeToCoreShape, shapeProd] using hi2
      have h2' : sel * k + i < shapeProd tvIn.shape := by
        rw [hTvSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
        have hMul := Nat.mul_le_mul_right k hSelLt; rw [Nat.succ_mul] at hMul; omega
      rw [hSlData i (hP ▸ hi1) h2']
      dsimp only [liftOnnxToCoreTensorVal, ySpec, gatherActTensor]
      have hPostEq : shapeProd (tvIn.shape.drop 2) = k := by rw [hTvSh]; simp [shapeProd]
      have hKNe0 : (k == 0) = false := beq_false_of_ne (Nat.ne_of_gt hk)
      simp only [hPostEq, shapeProd, hKNe0, show (1 == 0) = false from rfl, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hiK, Nat.div_eq_of_lt hiK,
        Nat.zero_mod, Nat.zero_div, Nat.zero_mul, Nat.zero_add,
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
        hYSpecSh hOutDimsSome (Env.set_eq _ _ _)
        (fun v hv => by
          have hLt1 : v < st.nextVid + 1 := Nat.lt_succ_of_lt hv
          rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (Nat.lt_of_lt_of_le hLt1 hGe)), hLoR v hLt1,
              Env.set_ne _ _ _ v (Nat.ne_of_lt hv)])
        (fun v hv => by
          have hGe1 : st.nextVid + 1 ≤ v := Nat.le_trans (Nat.le_trans hGe (Nat.le_succ _)) hv
          rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hv), hHiR v (Nat.le_trans (Nat.le_succ _) hv),
              Env.set_ne _ _ _ v (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hGe1))]
          exact hRel.freshCore v (Nat.le_trans (Nat.le_succ _) hGe1))
    · rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLutAll]; exact hEvAll
    · obtain ⟨tv0, hO0, hNN0⟩ := hNN.1 nd.inputs[0]! inVid [1, m, k] hLu
      have hEq : tv0 = tvIn := Option.some.inj (hO0.symm.trans hOnnxIn)
      subst hEq
      exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN (gatherActTensor_nonNaN hNN0)

private theorem lowerGatherAct_canon4_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    {inVid : ValueId} {inShape idxShape normIdx : List Nat} {ax c h w ax4 : Nat}
    {tvIn : TensorVal UInt16} {hNInPos : 0 < shapeProd tvIn.shape}
    (hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none)
    (hInLt : inVid < st.nextVid)
    (hLu : lookupLowerMap st.mp nd.inputs[0]! = some (inVid, inShape, false))
    (hOnnxIn : onnxValEnvLookup evalSt.env nd.inputs[0]! = some tvIn)
    (hCoreIn : envCore inVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal tvIn)))
    (hTvSh : tvIn.shape = inShape)
    (hInPos : inShape.all (· > 0) = true)
    (hAxLtRank : ax < inShape.length)
    (hIdxLe1 : idxShape.length ≤ 1)
    (hIdxSizeEq : shapeProd idxShape = normIdx.length)
    (hNormNeNil : normIdx ≠ [])
    (hNormBnds : ∀ x ∈ normIdx, x < inShape.getD ax 0)
    (hOutDimsSome : (onnxShapeToDims? (inShape.take ax ++ idxShape ++ inShape.drop (ax + 1))).isSome = true)
    (hEvalSpec : evalOnnxNodeExtended opset evalSt nd =
      .ok { evalSt with env := (nd.outputs[0]!, gatherActTensor tvIn idxShape ax normIdx hNInPos) :: evalSt.env })
    (hCanon :
      (inShape = [1, c, h, w] ∧ ax4 = ax) ∨
      (inShape = [c, h, w] ∧ ax4 = ax + 1) ∨
      (inShape = [1, w] ∧ ax = 0 ∧ c = 1 ∧ h = 1 ∧ ax4 = 2) ∨
      (inShape = [1, c] ∧ ax ≠ 0 ∧ h = 1 ∧ w = 1 ∧ ax4 = 1) ∨
      (inShape = [h, w] ∧ c = 1 ∧ ax4 = ax + 2))
    (hRel : LowerStateRel st evalSt envCore)
    (h11 :
      let outShape := inShape.take ax ++ idxShape ++ inShape.drop (ax + 1)
      let inCoreSh := onnxShapeToCoreShape inShape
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
      (Except.ok ({ st with nextVid := nv3, mp := (nd.outputs[0]!, outVid, outShape, false) :: st.mp },
        preNds ++ gathNds ++ postNds) : Except String (LowerState × List (IRNode CoreOp))) = .ok (st', nds)) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  have hNormPos : 0 < normIdx.length := by
    cases normIdx with | nil => exact False.elim (hNormNeNil rfl) | cons _ _ => exact Nat.zero_lt_succ _
  obtain ⟨hc, hh, hw, hAx4Lt, hProdIn4, hProdOut4, hAxDim4, hAx0Len, hIdxMatch⟩ :=
    gather_canon4_props hInPos hAxLtRank hIdxLe1 hIdxSizeEq hNormPos hNormBnds hOutDimsSome hCanon
  let outShape := inShape.take ax ++ idxShape ++ inShape.drop (ax + 1)
  let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
  let inCoreSh := onnxShapeToCoreShape inShape
  let outCoreSh := onnxShapeToCoreShape outShape
  let in4Sh := [1, c, h, w]
  let gathered4Sh := in4Sh.set ax4 normIdx.length
  let ySpec := gatherActTensor tvIn idxShape ax normIdx hNInPos
  have hYSpecSh : ySpec.shape = outShape := by dsimp only [ySpec, gatherActTensor]; rw [hTvSh]
  let tvIn4 : TensorVal UInt16 := {
    shape := in4Sh
    data := fun idx => (liftOnnxToCoreTensorVal tvIn).data ⟨idx.val, by
      rw [liftOnnxToCoreTensorVal_shape, shapeProd_onnxShapeToCoreShape, hTvSh, hProdIn4]; exact idx.isLt⟩
  }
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
  dsimp only at h11; rw [hPreEq] at h11; dsimp only at h11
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
      rw [show (⟨i, h1'⟩ : Fin _) = ⟨flatIndex gathered4Sh [0, ci, hi, wi], hA⟩ from Fin.ext hFlatG.symm,
          hY4Data ci hi wi hCi' hHi' hWi' hA hB]
      dsimp only [tvIn4, liftOnnxToCoreTensorVal, ySpec, gatherActTensor]
      obtain ⟨hPPos, hIPos, hM⟩ := hIdxMatch ci hi wi hCi' hHi' hWi'
      rw [hFlatG] at hM
      have hNotZ : (shapeProd (tvIn.shape.drop (ax + 1)) == 0 || shapeProd idxShape == 0) = false := by
        rw [hTvSh]; simp [Nat.ne_of_gt hPPos, Nat.ne_of_gt hIPos]
      simp only [hNotZ, Bool.false_eq_true, ↓reduceIte]
      have hM' : i / shapeProd (tvIn.shape.drop (ax + 1)) / shapeProd idxShape *
          (tvIn.shape.getD ax 0 * shapeProd (tvIn.shape.drop (ax + 1))) +
          normIdx.toArray.getD (i / shapeProd (tvIn.shape.drop (ax + 1)) % shapeProd idxShape) 0 *
          shapeProd (tvIn.shape.drop (ax + 1)) + i % shapeProd (tvIn.shape.drop (ax + 1)) =
          flatIndex [1, c, h, w] [0, if ax4 = 1 then normIdx.getD ci 0 else ci,
            if ax4 = 2 then normIdx.getD hi 0 else hi, if ax4 = 3 then normIdx.getD wi 0 else wi] := by
        rw [hTvSh]; exact hM
      rw [hM']
      have hBLt : flatIndex [1, c, h, w] [0, if ax4 = 1 then normIdx.getD ci 0 else ci,
          if ax4 = 2 then normIdx.getD hi 0 else hi, if ax4 = 3 then normIdx.getD wi 0 else wi] < shapeProd tvIn.shape := by
        rw [hTvSh, hProdIn4]; exact hB
      simp only [hBLt, ↓reduceDIte]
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
          apply tensorVal_ext_u16 (by rw [hY4Sh, liftOnnxToCoreTensorVal_shape, hYSpecSh]; exact hEq.symm)
          intro i hi1 hi2
          exact hY4DataSpec i hi1 (by rw [liftOnnxToCoreTensorVal_shape, shapeProd_onnxShapeToCoreShape] at hi2; exact hi2)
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
            apply tensorVal_ext_u16 (by rw [liftOnnxToCoreTensorVal_shape, hYSpecSh])
            intro i hi1 hi2
            exact hY4DataSpec i (hP ▸ hi1) (by rw [liftOnnxToCoreTensorVal_shape, shapeProd_onnxShapeToCoreShape] at hi2; exact hi2)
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
    · exact lowerStateRel_add_mp_act hRel hFreshEnv (Nat.le_trans hLe1 (Nat.le_trans hLe2 hLe3)) hOutLt
        hYSpecSh hOutDimsSome hCore3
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
      exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN (gatherActTensor_nonNaN hNN0)

private theorem gather_canon4_k_cps {α : Type} {inShape : List Nat} {ax : Nat}
    {k : (Nat × Nat × Nat × Nat) → Except String α} {v : α} {P : Prop}
    (hk : ∀ c h w ax4,
      ((inShape = [1, c, h, w] ∧ ax4 = ax) ∨
       (inShape = [c, h, w] ∧ ax4 = ax + 1) ∨
       (inShape = [1, w] ∧ ax = 0 ∧ c = 1 ∧ h = 1 ∧ ax4 = 2) ∨
       (inShape = [1, c] ∧ ax ≠ 0 ∧ h = 1 ∧ w = 1 ∧ ax4 = 1) ∨
       (inShape = [h, w] ∧ c = 1 ∧ ax4 = ax + 2)) →
      k (c, h, w, ax4) = Except.ok v → P) :
    (match inShape with
      | [1, c, h, w] => pure (c, h, w, ax) >>= k
      | [d0, d1, d2] => pure (d0, d1, d2, ax + 1) >>= k
      | [1, c] => if ax == 0 then pure (1, 1, c, 2) >>= k else pure (c, 1, 1, 1) >>= k
      | [m, k0] => pure (1, m, k0, ax + 2) >>= k
      | _ => throw s!"lowerOnnxToCore: activation Gather unsupported input shape {inShape}" >>= k) = Except.ok v →
    P := by
  intro h
  split at h
  · exact hk _ _ _ _ (Or.inl ⟨rfl, rfl⟩) h
  · exact hk _ _ _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)) h
  · rename_i c'
    by_cases hAx0 : ax = 0
    · simp only [hAx0, beq_self_eq_true, ↓reduceIte] at h
      exact hk 1 1 c' 2 (Or.inr (Or.inr (Or.inl ⟨rfl, hAx0, rfl, rfl, rfl⟩))) h
    · simp only [beq_false_of_ne hAx0, Bool.false_eq_true, ↓reduceIte] at h
      exact hk c' 1 1 1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hAx0, rfl, rfl, rfl⟩)))) h
  · exact hk 1 _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) h
  · cases h

private theorem gather_fast_or_gen_cps {α : Type}
    {inShape : List Nat} {ax : Nat} {idxSh : List Nat} {normIdx : List Nat}
    {fFast : Nat → Nat → Except String α} {kGen : Except String α} {v : α} {P : Prop}
    (hFast : ∀ m k sel, inShape = [1, m, k] → ax = 1 → idxSh = [] → normIdx = [sel] →
      fFast k sel = Except.ok v → P)
    (hGen : kGen = Except.ok v → P) :
    (match inShape, ax, idxSh, normIdx with
      | [1, _, k], 1, [], [sel] => fFast k sel
      | _, _, _, _ => kGen) = Except.ok v → P := by
  intro h
  split at h
  · exact hFast _ _ _ rfl rfl rfl rfl h
  · exact hGen h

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
  revert hStep; unfold lowerGatherAct
  refine except_ite_throw_cps fun hIO => except_bind_cps fun rawAxis hRawAx => ?_
  have hOut1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hIn2 : nd.inputs.size = 2 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.1
  have hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
    (isNameBoundInState_false_parts (hOutProps nd.outputs[0]! (by rw [array_toList_singleton hOut1]; simp)).2).1
  have hNotI640 : (onnxInt64EnvLookup evalSt.int64Inits nd.inputs[0]!).isSome = false := by
    rw [← hRel.int64InitsEq]
    rw [decide_eq_true (by omega : nd.inputs.size ≥ 1), Bool.true_and] at hNotI64
    exact hNotI64
  refine have_elim (have_elim (have_elim ?_))
  generalize hIdx : onnxInt64EnvLookup st.int64Inits nd.inputs[1]! = idx?
  cases idx? with
  | none => exact fun h => nomatch h
  | some idxSpec =>
    dsimp -zetaHave only
    refine except_ite_prop_throw_jp fun hIdxRk => ?_
    have hIdxLe1 : idxSpec.shape.length ≤ 1 := Nat.le_of_not_lt hIdxRk
    have hIdxE : onnxInt64EnvLookup evalSt.int64Inits nd.inputs[1]! = some idxSpec := by
      rw [← hRel.int64InitsEq]; exact hIdx
    refine have_elim ?_
    generalize hSv : lookupSymView st.symViews nd.inputs[0]! = sv?
    cases sv? with
    | some sv =>
      dsimp -zetaHave only
      cases sv with
      | packedReshape _ _ _ _ _ _ | packedSliced _ _ _ _ _ _ _ _ | flatView _ _ _ => exact fun h => nomatch h
      | packedPermuted baseVid baseSh s k h dh batchFirst swapSH =>
        dsimp -zetaHave only
        refine have_elim (have_elim (except_ite_throw_jp fun hAxBnd => have_elim (have_elim (except_ite_throw_jp fun hExpAx =>
          except_bind_cps fun normIdx hNorm => ?_))))
        cases normIdx with
        | nil => exact fun h => nomatch h
        | cons sel restN =>
          cases restN with
          | cons _ _ => exact fun h => nomatch h
          | nil =>
            dsimp -zetaHave only
            refine have_elim (except_ite_throw_jp fun hOutDimsN => except_bind_cps fun pC hEmC => ?_)
            rcases pC with ⟨nv1, outVid, ndsC⟩
            intro hPure; cases hPure
            exact lowerGatherAct_sym_sim hDom hFreshEval hFreshEnv hOp hIO hNotI640 hRawAx hIdxE hIdxRk
              hSv hAxBnd hExpAx hNorm hOutDimsN hEmC rfl hRel
    | none =>
      dsimp -zetaHave only
      refine except_bind_cps fun pIn hAct => ?_
      rcases pIn with ⟨inVid, inShape⟩; dsimp -zetaHave only
      refine have_elim (except_ite_throw_jp fun hRkNe0 => have_elim (except_ite_throw_jp fun hAxBnd =>
        have_elim (have_elim (except_bind_cps fun normIdx hNorm => have_elim (have_elim (have_elim (
        except_ite_throw_jp fun hOutPosB => except_ite_throw_jp fun hOutDimsN =>
        except_ite_throw_jp fun hNormNe => have_elim (have_elim ?_))))))))
      let ax := (if rawAxis < 0 then rawAxis + Int.ofNat inShape.length else rawAxis).toNat
      let outShape := inShape.take ax ++ idxSpec.shape ++ inShape.drop (ax + 1)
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
      obtain ⟨hNormLen, hNormBnds⟩ := normalizeGatherIndicesAux_props idxSpec.values.toList normIdx hNorm
      have hNormNeNil : normIdx ≠ [] := by intro h; rw [h] at hNormNe; simp at hNormNe
      have hIdxSizeEq : shapeProd idxSpec.shape = normIdx.length := by
        rw [hNormLen, Array.length_toList, idxSpec.valuesSize]
      have hEvalSpec : evalOnnxNodeExtended opset evalSt nd =
          .ok { evalSt with env := (nd.outputs[0]!, gatherActTensor tvIn idxSpec.shape ax normIdx hNInPos) :: evalSt.env } := by
        have hEq := evalOnnxGatherAct_ext_ok (opset := opset) hDom hFreshEval hOp hIO hNotI640 hRawAx hOnnxIn hIdxE hIdxRk
          (by rw [hTvSh]; exact hRkNe0) (by rw [hTvSh]; exact hAxBnd) (by rw [hTvSh]; exact hNorm)
          (by rw [hTvSh]; exact hOutPosB) hNInPos
        have hAxTv : (if rawAxis < 0 then rawAxis + (tvIn.shape.length : Int) else rawAxis).toNat = ax := by
          rw [hTvSh]; rfl
        rw [hAxTv] at hEq; exact hEq
      refine gather_fast_or_gen_cps
        (fun m k sel hIn3 hAx1 hIdxE0 hNorm1 hFastEq => ?_)
        (gather_canon4_k_cps fun c h w ax4 hCanon h11 => ?_)
      · have hAx1' : (if rawAxis < 0 then rawAxis + Int.ofNat inShape.length else rawAxis).toNat = 1 := hAx1
        have hSelLt : sel < m := by
          have hb := hNormBnds sel (by rw [hNorm1]; exact List.mem_cons_self)
          rw [hAx1, hIn3] at hb; exact hb
        have hOutEq : inShape.take (if rawAxis < 0 then rawAxis + (inShape.length : Int) else rawAxis).toNat ++
            idxSpec.shape ++ inShape.drop ((if rawAxis < 0 then rawAxis + (inShape.length : Int) else rawAxis).toNat + 1) = [1, k] := by
          rw [hAx1, hIn3, hIdxE0]; rfl
        have hOutDimsK : (onnxShapeToDims? [1, k]).isSome = true := by
          change (onnxShapeToDims? (inShape.take (if rawAxis < 0 then rawAxis + (inShape.length : Int) else rawAxis).toNat ++
            idxSpec.shape ++ inShape.drop ((if rawAxis < 0 then rawAxis + (inShape.length : Int) else rawAxis).toNat + 1))).isSome = true at hOutDimsSome
          rwa [hOutEq] at hOutDimsSome
        rw [hIn3] at hLu hTvSh hInPos
        dsimp only [ax] at hEvalSpec
        rw [hAx1', hIdxE0, hNorm1] at hEvalSpec
        rw [hOutEq] at hFastEq
        exact lowerGatherAct_fast_sim hFreshEnv hLu hOnnxIn hCoreIn hTvSh hInPos hSelLt
          hOutDimsK hEvalSpec hRel hFastEq
      · have hAxLtRank : ax < inShape.length := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hAxBnd
          change (if rawAxis < 0 then rawAxis + (inShape.length : Int) else rawAxis).toNat < inShape.length
          omega
        exact lowerGatherAct_canon4_sim hFreshEnv hInLt hLu hOnnxIn hCoreIn hTvSh hInPos hAxLtRank
          hIdxLe1 hIdxSizeEq hNormNeNil hNormBnds hOutDimsSome hEvalSpec hCanon hRel h11

end Vane.Proofs.E2E
