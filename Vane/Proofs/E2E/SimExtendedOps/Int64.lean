module

import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimExtendedBase
public import Vane.Proofs.E2E.SimExtendedOps.Core

public section

/-!
# Extended Ops INT64 Shape-Graph (`Vane.Proofs.E2E.SimExtendedOps.Int64`)

Static `INT64` lift helpers and `lowerInt64Op_sim`. Split from `Vane.Proofs.E2E.SimExtendedOps`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Proofs.ProofHelpers


-- ============================================================================
-- 3. Static `INT64` Shape-Graph Ops (11 ops, 0 CoreIR nodes)
-- ============================================================================

private theorem evalOnnxInt64Gather_lift {st1 st2 st1' : OnnxEvalState} {nd : OnnxNode}
    (hI64 : st1.int64Inits = st2.int64Inits)
    (h : evalOnnxInt64Gather st1 nd = .ok st1') :
    evalOnnxInt64Gather st2 nd = .ok { st2 with int64Inits := st1'.int64Inits } := by
  unfold evalOnnxInt64Gather at h ⊢
  obtain ⟨hIO, h1⟩ := except_ite_throw_any h
  obtain ⟨ax, hAx, h2⟩ := except_bind_ok h1
  rw [hI64] at h2
  cases hD : onnxInt64EnvLookup st2.int64Inits nd.inputs[0]! with | none => simp [hD] at h2 | some d =>
  simp only [hD] at h2
  cases hI : onnxInt64EnvLookup st2.int64Inits nd.inputs[1]! with | none => simp [hI] at h2 | some idx =>
  simp only [hI] at h2
  obtain ⟨hRk, h3⟩ := except_ite_throw_any h2
  obtain ⟨hBnd, h4⟩ := except_ite_throw_any h3
  obtain ⟨nIdx, hNIdx, h5⟩ := except_bind_ok h4
  cases h5
  simp only [hIO, Bool.false_eq_true, ↓reduceIte]
  rw [hAx]; simp only [except_bind_ok_eq, hD, hI, hRk, hBnd, Bool.false_eq_true, ↓reduceIte]
  rw [hNIdx]; simp only [except_bind_ok_eq]; rfl


private theorem evalOnnxInt64Slice_lift {opset : Int} {st1 st2 st1' : OnnxEvalState} {nd : OnnxNode}
    (hI64 : st1.int64Inits = st2.int64Inits)
    (h : evalOnnxInt64Slice opset st1 nd = .ok st1') :
    evalOnnxInt64Slice opset st2 nd = .ok { st2 with int64Inits := st1'.int64Inits } := by
  unfold evalOnnxInt64Slice at h ⊢
  obtain ⟨hOp, h1⟩ := except_ite_prop_throw_any h
  obtain ⟨hIO, h2⟩ := except_ite_throw_any h1
  obtain ⟨hAt, h3⟩ := except_ite_throw_any h2
  rw [hI64] at h3
  cases hD : onnxInt64EnvLookup st2.int64Inits nd.inputs[0]! with | none => simp [hD] at h3 | some d =>
  simp only [hD] at h3
  obtain ⟨stA, hStA, h4⟩ := except_bind_ok h3
  obtain ⟨enA, hEnA, h5⟩ := except_bind_ok h4
  obtain ⟨hSz, h6⟩ := except_ite_throw_any h5
  obtain ⟨hM, h7⟩ := except_ite_prop_throw_any h6
  simp only [hOp, hIO, hAt, Bool.false_eq_true, ↓reduceIte, hD]
  rw [hStA]; simp only [except_bind_ok_eq]
  rw [hEnA]; simp only [except_bind_ok_eq, hSz, hM, Bool.false_eq_true, ↓reduceIte]
  have hAfterSteps : ∀ (axes steps : Array Int),
      (applyOnnxInt64SliceSpecs d.shape (Array.replicate d.shape.length 0) (Array.replicate d.shape.length 1)
          d.shape.toArray [] axes.toList stA.toList enA.toList steps.toList >>= fun p =>
        pure { st1 with int64Inits := (nd.outputs[0]!, {
          name := nd.outputs[0]!, shape := p.2.2.toList,
          values := Array.ofFn (n := shapeProd p.2.2.toList) fun outIdx =>
            let outCoords := unflatten p.2.2.toList outIdx.val
            let inCoords := (List.range d.shape.length).map fun i =>
              (p.1.getD i 0 + (outCoords.getD i 0 : Int) * p.2.1.getD i 1).toNat
            d.values.getD (flatIndex d.shape inCoords) 0,
          valuesSize := Array.size_ofFn }) :: st2.int64Inits }) = .ok st1' →
      (applyOnnxInt64SliceSpecs d.shape (Array.replicate d.shape.length 0) (Array.replicate d.shape.length 1)
          d.shape.toArray [] axes.toList stA.toList enA.toList steps.toList >>= fun p =>
        pure { st2 with int64Inits := (nd.outputs[0]!, {
          name := nd.outputs[0]!, shape := p.2.2.toList,
          values := Array.ofFn (n := shapeProd p.2.2.toList) fun outIdx =>
            let outCoords := unflatten p.2.2.toList outIdx.val
            let inCoords := (List.range d.shape.length).map fun i =>
              (p.1.getD i 0 + (outCoords.getD i 0 : Int) * p.2.1.getD i 1).toNat
            d.values.getD (flatIndex d.shape inCoords) 0,
          valuesSize := Array.size_ofFn }) :: st2.int64Inits }) =
      .ok { st2 with int64Inits := st1'.int64Inits } := by
    intro axes steps hT
    obtain ⟨p, hP, hT2⟩ := except_bind_ok hT
    cases hT2
    rw [hP]; rfl
  have hAfterAxes : ∀ (axes : Array Int),
      (if (decide (nd.inputs.size ≥ 5) && !nd.inputs[4]!.isEmpty) = true then do
          let s ← lookupOnnxSliceInt64Param "steps" st2.int64Inits nd.inputs[4]!
          if s.size != stA.size then throw s!"evalOnnxNode: Slice steps length {s.size} != starts length {stA.size}"
          applyOnnxInt64SliceSpecs d.shape (Array.replicate d.shape.length 0) (Array.replicate d.shape.length 1)
            d.shape.toArray [] axes.toList stA.toList enA.toList s.toList >>= fun p =>
          pure { st1 with int64Inits := (nd.outputs[0]!, {
            name := nd.outputs[0]!, shape := p.2.2.toList,
            values := Array.ofFn (n := shapeProd p.2.2.toList) fun outIdx =>
              let outCoords := unflatten p.2.2.toList outIdx.val
              let inCoords := (List.range d.shape.length).map fun i =>
                (p.1.getD i 0 + (outCoords.getD i 0 : Int) * p.2.1.getD i 1).toNat
              d.values.getD (flatIndex d.shape inCoords) 0,
            valuesSize := Array.size_ofFn }) :: st2.int64Inits }
        else
          applyOnnxInt64SliceSpecs d.shape (Array.replicate d.shape.length 0) (Array.replicate d.shape.length 1)
            d.shape.toArray [] axes.toList stA.toList enA.toList (Array.replicate stA.size (1 : Int)).toList >>= fun p =>
          pure { st1 with int64Inits := (nd.outputs[0]!, {
            name := nd.outputs[0]!, shape := p.2.2.toList,
            values := Array.ofFn (n := shapeProd p.2.2.toList) fun outIdx =>
              let outCoords := unflatten p.2.2.toList outIdx.val
              let inCoords := (List.range d.shape.length).map fun i =>
                (p.1.getD i 0 + (outCoords.getD i 0 : Int) * p.2.1.getD i 1).toNat
              d.values.getD (flatIndex d.shape inCoords) 0,
            valuesSize := Array.size_ofFn }) :: st2.int64Inits }) = .ok st1' →
      (if (decide (nd.inputs.size ≥ 5) && !nd.inputs[4]!.isEmpty) = true then do
          let s ← lookupOnnxSliceInt64Param "steps" st2.int64Inits nd.inputs[4]!
          if s.size != stA.size then throw s!"evalOnnxNode: Slice steps length {s.size} != starts length {stA.size}"
          applyOnnxInt64SliceSpecs d.shape (Array.replicate d.shape.length 0) (Array.replicate d.shape.length 1)
            d.shape.toArray [] axes.toList stA.toList enA.toList s.toList >>= fun p =>
          pure { st2 with int64Inits := (nd.outputs[0]!, {
            name := nd.outputs[0]!, shape := p.2.2.toList,
            values := Array.ofFn (n := shapeProd p.2.2.toList) fun outIdx =>
              let outCoords := unflatten p.2.2.toList outIdx.val
              let inCoords := (List.range d.shape.length).map fun i =>
                (p.1.getD i 0 + (outCoords.getD i 0 : Int) * p.2.1.getD i 1).toNat
              d.values.getD (flatIndex d.shape inCoords) 0,
            valuesSize := Array.size_ofFn }) :: st2.int64Inits }
        else
          applyOnnxInt64SliceSpecs d.shape (Array.replicate d.shape.length 0) (Array.replicate d.shape.length 1)
            d.shape.toArray [] axes.toList stA.toList enA.toList (Array.replicate stA.size (1 : Int)).toList >>= fun p =>
          pure { st2 with int64Inits := (nd.outputs[0]!, {
            name := nd.outputs[0]!, shape := p.2.2.toList,
            values := Array.ofFn (n := shapeProd p.2.2.toList) fun outIdx =>
              let outCoords := unflatten p.2.2.toList outIdx.val
              let inCoords := (List.range d.shape.length).map fun i =>
                (p.1.getD i 0 + (outCoords.getD i 0 : Int) * p.2.1.getD i 1).toNat
              d.values.getD (flatIndex d.shape inCoords) 0,
            valuesSize := Array.size_ofFn }) :: st2.int64Inits }) =
      .ok { st2 with int64Inits := st1'.int64Inits } := by
    intro axes hT
    by_cases h5 : (decide (nd.inputs.size ≥ 5) && !nd.inputs[4]!.isEmpty) = true
    · simp only [h5, ↓reduceIte] at hT ⊢
      obtain ⟨s, hS, hT1⟩ := except_bind_ok hT
      obtain ⟨hSSz, hT2⟩ := except_ite_throw_any hT1
      rw [hS]; simp only [except_bind_ok_eq, hSSz, Bool.false_eq_true, ↓reduceIte]
      exact hAfterSteps axes s hT2
    · have h5F := Bool.eq_false_iff.mpr h5
      simp only [h5F, Bool.false_eq_true, ↓reduceIte] at hT ⊢
      exact hAfterSteps axes (Array.replicate stA.size (1 : Int)) hT
  by_cases h4c : (decide (nd.inputs.size ≥ 4) && !nd.inputs[3]!.isEmpty) = true
  · simp only [h4c, ↓reduceIte] at h7 ⊢
    obtain ⟨a, hA, h8⟩ := except_bind_ok h7
    obtain ⟨hASz, h9⟩ := except_ite_throw_any h8
    rw [hA]; simp only [except_bind_ok_eq, hASz, Bool.false_eq_true, ↓reduceIte]
    exact hAfterAxes a h9
  · have h4cF := Bool.eq_false_iff.mpr h4c
    simp only [h4cF, Bool.false_eq_true, ↓reduceIte] at h7 ⊢
    exact hAfterAxes ((List.range stA.size).map Int.ofNat).toArray h7


private theorem evalOnnxInt64Unsqueeze_lift {opset : Int} {st1 st2 st1' : OnnxEvalState} {nd : OnnxNode}
    (hI64 : st1.int64Inits = st2.int64Inits)
    (h : evalOnnxInt64Unsqueeze opset st1 nd = .ok st1') :
    evalOnnxInt64Unsqueeze opset st2 nd = .ok { st2 with int64Inits := st1'.int64Inits } := by
  unfold evalOnnxInt64Unsqueeze at h ⊢
  rw [hI64] at h
  obtain ⟨ax, hAx, h1⟩ := except_bind_ok h
  obtain ⟨hNe, h2⟩ := except_ite_throw_any h1
  cases hD : onnxInt64EnvLookup st2.int64Inits nd.inputs[0]! with | none => simp [hD] at h2 | some d =>
  simp only [hD] at h2
  obtain ⟨sa, hSa, h3⟩ := except_bind_ok h2
  split at h3
  · rename_i hSz; cases h3
    rw [hAx]; simp only [except_bind_ok_eq, hNe, Bool.false_eq_true, ↓reduceIte, hD]
    rw [hSa]; simp only [except_bind_ok_eq, hSz, ↓reduceDIte]; rfl
  · cases h3


private theorem evalOnnxInt64Squeeze_lift {opset : Int} {st1 st2 st1' : OnnxEvalState} {nd : OnnxNode}
    (hI64 : st1.int64Inits = st2.int64Inits)
    (h : evalOnnxInt64Squeeze opset st1 nd = .ok st1') :
    evalOnnxInt64Squeeze opset st2 nd = .ok { st2 with int64Inits := st1'.int64Inits } := by
  unfold evalOnnxInt64Squeeze at h ⊢
  rw [hI64] at h
  obtain ⟨ax?, hAx, h1⟩ := except_bind_ok h
  cases hD : onnxInt64EnvLookup st2.int64Inits nd.inputs[0]! with | none => simp [hD] at h1 | some d =>
  simp only [hD] at h1
  rw [hAx]; simp only [except_bind_ok_eq, hD]
  cases ax? with
  | none =>
    simp only [bind, Except.bind, pure, Except.pure] at h1 ⊢
    split at h1
    · rename_i hSz; cases h1; simp only [hSz, ↓reduceDIte]
    · cases h1
  | some axesVals =>
    dsimp only at h1 ⊢
    obtain ⟨hEmp, h2⟩ := except_ite_throw_any h1
    obtain ⟨sa, hSa, h3⟩ := except_bind_ok h2
    obtain ⟨hUnit, h4⟩ := except_ite_throw_any h3
    simp only [hEmp, Bool.false_eq_true, ↓reduceIte]
    rw [hSa]; simp only [except_bind_ok_eq, hUnit, Bool.false_eq_true, ↓reduceIte]
    simp only [bind, Except.bind, pure, Except.pure] at h4 ⊢
    split at h4
    · rename_i hSz; cases h4; simp only [hSz, ↓reduceDIte]
    · cases h4


private theorem evalOnnxInt64Reshape_lift {opset : Int} {st1 st2 st1' : OnnxEvalState} {nd : OnnxNode}
    (hI64 : st1.int64Inits = st2.int64Inits)
    (h : evalOnnxInt64Reshape opset st1 nd = .ok st1') :
    evalOnnxInt64Reshape opset st2 nd = .ok { st2 with int64Inits := st1'.int64Inits } := by
  unfold evalOnnxInt64Reshape at h ⊢
  obtain ⟨hOp, h1⟩ := except_ite_prop_throw_any h
  obtain ⟨hIO, h2⟩ := except_ite_throw_any h1
  obtain ⟨az, hAz, h3⟩ := except_bind_ok h2
  rw [hI64] at h3
  cases hD : onnxInt64EnvLookup st2.int64Inits nd.inputs[0]! with | none => simp [hD] at h3 | some d =>
  simp only [hD] at h3
  cases hS : onnxInt64EnvLookup st2.int64Inits nd.inputs[1]! with | none => simp [hS] at h3 | some sp =>
  simp only [hS] at h3
  obtain ⟨h1D, h4⟩ := except_ite_throw_any h3
  obtain ⟨p, hP, h5⟩ := except_bind_ok h4
  simp only [hOp, hIO, Bool.false_eq_true, ↓reduceIte]
  rw [hAz]; simp only [except_bind_ok_eq, hD, hS, h1D, Bool.false_eq_true, ↓reduceIte]
  rw [hP]; simp only [except_bind_ok_eq]
  cases hNeg : p.2.1 with
  | none =>
    simp only [hNeg, bind, Except.bind, pure, Except.pure] at h5 ⊢
    split at h5
    · rename_i hSz; cases h5; simp only [hSz, ↓reduceDIte]
    · cases h5
  | some negIdx =>
    simp only [hNeg] at h5 ⊢
    obtain ⟨hK0, h6⟩ := except_ite_throw_any h5
    simp only [hK0, Bool.false_eq_true, ↓reduceIte]
    simp only [bind, Except.bind, pure, Except.pure] at h6 ⊢
    split at h6
    · rename_i hSz; cases h6; simp only [hSz, ↓reduceDIte]
    · cases h6


private theorem evalOnnxInt64Concat_lift {st1 st2 st1' : OnnxEvalState} {nd : OnnxNode}
    (hI64 : st1.int64Inits = st2.int64Inits)
    (h : evalOnnxInt64Concat st1 nd = .ok st1') :
    evalOnnxInt64Concat st2 nd = .ok { st2 with int64Inits := st1'.int64Inits } := by
  unfold evalOnnxInt64Concat at h ⊢
  obtain ⟨hIO, h1⟩ := except_ite_throw_any h
  obtain ⟨ax, hAx, h2⟩ := except_bind_ok h1
  rw [hI64] at h2
  obtain ⟨ts, hTs, h3⟩ := except_bind_ok h2
  cases ts with
  | nil => cases h3
  | cons t0 rest =>
    dsimp only at h3
    obtain ⟨hRk, h4⟩ := except_ite_throw_any h3
    obtain ⟨hBnd, h5⟩ := except_ite_throw_any h4
    obtain ⟨hComp, h6⟩ := except_ite_throw_any h5
    obtain ⟨hSum, h7⟩ := except_ite_throw_any h6
    cases h7
    simp only [hIO, Bool.false_eq_true, ↓reduceIte]
    rw [hAx]; simp only [except_bind_ok_eq]
    rw [hTs]; simp only [except_bind_ok_eq, hRk, hBnd, hComp, hSum, Bool.false_eq_true, ↓reduceIte]; rfl


private theorem evalOnnxInt64Binary_lift {opName : String} {op : OnnxInt64BinOp}
    {st1 st2 st1' : OnnxEvalState} {nd : OnnxNode}
    (hI64 : st1.int64Inits = st2.int64Inits)
    (h : evalOnnxInt64Binary opName op st1 nd = .ok st1') :
    evalOnnxInt64Binary opName op st2 nd = .ok { st2 with int64Inits := st1'.int64Inits } := by
  unfold evalOnnxInt64Binary at h ⊢
  obtain ⟨hIO, h1⟩ := except_ite_throw_any h
  obtain ⟨hAt, h2⟩ := except_ite_throw_any h1
  rw [hI64] at h2
  cases hL : onnxInt64EnvLookup st2.int64Inits nd.inputs[0]! with | none => simp [hL] at h2 | some lhs =>
  simp only [hL] at h2
  cases hR : onnxInt64EnvLookup st2.int64Inits nd.inputs[1]! with | none => simp [hR] at h2 | some rhs =>
  simp only [hR] at h2
  cases hBc : onnxBroadcastShapeNonNeg? lhs.shape rhs.shape with | none => simp [hBc] at h2 | some outSh =>
  simp only [hBc] at h2
  obtain ⟨hMax, h3⟩ := except_ite_prop_throw_any h2
  simp only [hIO, hAt, Bool.false_eq_true, ↓reduceIte, hL, hR, hBc, hMax]
  split at h3
  · rename_i hDiv
    simp only [hDiv, ↓reduceIte]
    obtain ⟨hZ, h4⟩ := except_ite_throw_any h3
    obtain ⟨hRng, h5⟩ := except_ite_throw_any h4
    cases h5; simp only [hZ, hRng, Bool.false_eq_true, ↓reduceIte]; rfl
  · rename_i hDiv
    simp only [hDiv]
    obtain ⟨hRng, h4⟩ := except_ite_throw_any h3
    cases h4; simp only [hRng, Bool.false_eq_true, ↓reduceIte]; rfl


private theorem evalOnnxExpand_int64_lift {opset : Int} {st1 st2 st1' : OnnxEvalState} {nd : OnnxNode}
    (hI64 : st1.int64Inits = st2.int64Inits)
    (hHas : (onnxInt64EnvLookup st2.int64Inits nd.inputs[0]!).isSome = true)
    (h : evalOnnxExpand opset st1 nd = .ok st1') :
    evalOnnxExpand opset st2 nd = .ok { st2 with int64Inits := st1'.int64Inits } := by
  unfold evalOnnxExpand at h ⊢
  obtain ⟨hOp, h1⟩ := except_ite_prop_throw_any h
  obtain ⟨hIO, h2⟩ := except_ite_throw_any h1
  obtain ⟨hAt, h3⟩ := except_ite_throw_any h2
  rw [hI64] at h3
  cases hSp : onnxInt64EnvLookup st2.int64Inits nd.inputs[1]! with | none => simp [hSp] at h3 | some sp =>
  simp only [hSp] at h3
  obtain ⟨h1D, h4⟩ := except_ite_throw_any h3
  obtain ⟨dSpec, hD⟩ := Option.isSome_iff_exists.mp hHas
  simp only [hD] at h4
  cases hTgt : parseNonNegInitDims sp.values.toList with | error e => simp [hTgt, bind, Except.bind] at h4 | ok tgt =>
  simp only [hTgt, bind, Except.bind, pure, Except.pure] at h4
  cases hBc : onnxBroadcastShapeNonNeg? dSpec.shape tgt with | none => simp [hBc] at h4 | some outSh =>
  simp only [hBc] at h4
  by_cases hMax : shapeProd outSh > maxStaticMaterializedElems
  · simp only [hMax, ↓reduceIte] at h4; cases h4
  · simp only [hMax, ↓reduceIte] at h4
    cases h4
    simp only [hOp, hIO, hAt, Bool.false_eq_true, ↓reduceIte, hSp, h1D, hD, hTgt, bind, Except.bind, pure, Except.pure, hBc, hMax]


theorem lowerInt64Op_sim
    {opset : Int} {st st' : LowerState} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hIsI64 : (nd.inputs.size >= 1 && (onnxInt64EnvLookup st.int64Inits nd.inputs[0]!).isSome) = true)
    (_hNotMeta : nd.opType ≠ "Constant" ∧ nd.opType ≠ "Shape" ∧ nd.opType ≠ "Identity" ∧
      nd.opType ≠ "Cast" ∧ nd.opType ≠ "ConstantOfShape")
    (hStep : ((match nd.opType with
      | "Gather" => evalOnnxInt64Gather (st.toEvalState []) nd >>= fun stE => pure ({ st with int64Inits := stE.int64Inits }, [])
      | "Slice" => evalOnnxInt64Slice opset (st.toEvalState []) nd >>= fun stE => pure ({ st with int64Inits := stE.int64Inits }, [])
      | "Unsqueeze" => evalOnnxInt64Unsqueeze opset (st.toEvalState []) nd >>= fun stE => pure ({ st with int64Inits := stE.int64Inits }, [])
      | "Squeeze" => evalOnnxInt64Squeeze opset (st.toEvalState []) nd >>= fun stE => pure ({ st with int64Inits := stE.int64Inits }, [])
      | "Reshape" => evalOnnxInt64Reshape opset (st.toEvalState []) nd >>= fun stE => pure ({ st with int64Inits := stE.int64Inits }, [])
      | "Concat" => evalOnnxInt64Concat (st.toEvalState []) nd >>= fun stE => pure ({ st with int64Inits := stE.int64Inits }, [])
      | "Add" => evalOnnxInt64Binary "Add" .add (st.toEvalState []) nd >>= fun stE => pure ({ st with int64Inits := stE.int64Inits }, [])
      | "Sub" => evalOnnxInt64Binary "Sub" .sub (st.toEvalState []) nd >>= fun stE => pure ({ st with int64Inits := stE.int64Inits }, [])
      | "Mul" => evalOnnxInt64Binary "Mul" .mul (st.toEvalState []) nd >>= fun stE => pure ({ st with int64Inits := stE.int64Inits }, [])
      | "Div" => evalOnnxInt64Binary "Div" .div (st.toEvalState []) nd >>= fun stE => pure ({ st with int64Inits := stE.int64Inits }, [])
      | "Expand" => evalOnnxExpand opset (st.toEvalState []) nd >>= fun stE => pure ({ st with int64Inits := stE.int64Inits }, [])
      | other => throw s!"lowerOnnxToCore: unsupported INT64 op '{other}'") :
        Except String (LowerState × List (IRNode CoreOp))) = .ok (st', []))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd [] evalSt envCore := by
  obtain ⟨hFreshEval, _⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  have hIsI64E : (nd.inputs.size >= 1 && (onnxInt64EnvLookup evalSt.int64Inits nd.inputs[0]!).isSome) = true := by
    rw [← hRel.int64InitsEq]; exact hIsI64
  have hHas0 : (onnxInt64EnvLookup evalSt.int64Inits nd.inputs[0]!).isSome = true := by
    simp only [Bool.and_eq_true] at hIsI64E; exact hIsI64E.2
  have finish : ∀ (stE : OnnxEvalState),
      st' = { st with int64Inits := stE.int64Inits } →
      evalOnnxNodeExtended opset evalSt nd = .ok { evalSt with int64Inits := stE.int64Inits } →
      LowerOnnxNodeExtResult opset st st' nd [] evalSt envCore := fun stE hSt' hEv => by
    subst hSt'
    exact lowerOnnxNodeExtResult_zero_nodes hEv
      (lowerStateRel_update_static_tables hRel stE.int64Inits st.f32Inits st.quantInits |>
        fun h => by simpa [hRel.f32InitsEq, hRel.quantInitsEq] using h) id
  cases hOp : nd.opType with
  | ofByteArray _ =>
    split at hStep
    · rename_i hEq; obtain ⟨stE, hE, hP⟩ := except_bind_ok hStep; cases hP
      have hLift := evalOnnxInt64Gather_lift hRel.int64InitsEq hE
      have hIO : (nd.inputs.size != 2 || nd.outputs.size != 1) = false := by
        unfold evalOnnxInt64Gather at hLift; exact (except_ite_throw_any hLift).1
      exact finish stE rfl (by
        unfold evalOnnxNodeExtended evalOnnxGatherExtended
        simp only [bind, Except.bind, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hEq, hIO, hHas0, hLift])
    · rename_i hEq; obtain ⟨stE, hE, hP⟩ := except_bind_ok hStep; cases hP
      have hLift := evalOnnxInt64Slice_lift hRel.int64InitsEq hE
      exact finish stE rfl (by
        unfold evalOnnxNodeExtended
        simp only [bind, Except.bind, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hEq, hIsI64E, hLift])
    · rename_i hEq; obtain ⟨stE, hE, hP⟩ := except_bind_ok hStep; cases hP
      have hLift := evalOnnxInt64Unsqueeze_lift hRel.int64InitsEq hE
      exact finish stE rfl (by
        unfold evalOnnxNodeExtended
        simp only [bind, Except.bind, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hEq, hIsI64E, hLift])
    · rename_i hEq; obtain ⟨stE, hE, hP⟩ := except_bind_ok hStep; cases hP
      have hLift := evalOnnxInt64Squeeze_lift hRel.int64InitsEq hE
      exact finish stE rfl (by
        unfold evalOnnxNodeExtended
        simp only [bind, Except.bind, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hEq, hIsI64E, hLift])
    · rename_i hEq; obtain ⟨stE, hE, hP⟩ := except_bind_ok hStep; cases hP
      have hLift := evalOnnxInt64Reshape_lift hRel.int64InitsEq hE
      exact finish stE rfl (by
        unfold evalOnnxNodeExtended
        simp only [bind, Except.bind, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hEq, hIsI64E, hLift])
    · rename_i hEq; obtain ⟨stE, hE, hP⟩ := except_bind_ok hStep; cases hP
      have hLift := evalOnnxInt64Concat_lift hRel.int64InitsEq hE
      exact finish stE rfl (by
        unfold evalOnnxNodeExtended
        simp only [bind, Except.bind, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hEq, hIsI64E, hLift])
    · rename_i hEq; obtain ⟨stE, hE, hP⟩ := except_bind_ok hStep; cases hP
      have hLift := evalOnnxInt64Binary_lift hRel.int64InitsEq hE
      exact finish stE rfl (by
        unfold evalOnnxNodeExtended
        simp only [bind, Except.bind, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hEq, hIsI64E, hLift])
    · rename_i hEq; obtain ⟨stE, hE, hP⟩ := except_bind_ok hStep; cases hP
      have hLift := evalOnnxInt64Binary_lift hRel.int64InitsEq hE
      exact finish stE rfl (by
        unfold evalOnnxNodeExtended
        simp only [bind, Except.bind, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hEq, hIsI64E, hLift])
    · rename_i hEq; obtain ⟨stE, hE, hP⟩ := except_bind_ok hStep; cases hP
      have hLift := evalOnnxInt64Binary_lift hRel.int64InitsEq hE
      exact finish stE rfl (by
        unfold evalOnnxNodeExtended
        simp only [bind, Except.bind, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hEq, hIsI64E, hLift])
    · rename_i hEq; obtain ⟨stE, hE, hP⟩ := except_bind_ok hStep; cases hP
      have hLift := evalOnnxInt64Binary_lift hRel.int64InitsEq hE
      exact finish stE rfl (by
        unfold evalOnnxNodeExtended
        simp only [bind, Except.bind, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hEq, hIsI64E, hLift])
    · rename_i hEq; obtain ⟨stE, hE, hP⟩ := except_bind_ok hStep; cases hP
      have hLift := evalOnnxExpand_int64_lift hRel.int64InitsEq hHas0 hE
      exact finish stE rfl (by
        unfold evalOnnxNodeExtended
        simp only [bind, Except.bind, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hEq, hLift])
    · cases hStep

end Vane.Proofs.E2E
