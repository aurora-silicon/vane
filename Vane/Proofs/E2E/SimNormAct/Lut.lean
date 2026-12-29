module

import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
public import Vane.Proofs.E2E.SimHelpers.LookupConcat
import Vane.Proofs.E2E.SimHelpers
import Vane.Proofs.E2E.SimNormActHelpers.ShapeSteps

public section

/-!
# NormAct Unshifted LUT Ops (`Vane.Proofs.E2E.SimNormAct.Lut`)

`Sigmoid`, `Tanh`, `Gelu`, `Reciprocal`, and `Sqrt` simulation via the unshifted LUT helper. Split from `Vane.Proofs.E2E.SimNormAct`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Pool
open Vane.Lut
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.ProofHelpers


-- ============================================================================
-- 1–5. Unshifted General-LUT Ops (`Sigmoid`, `Tanh`, `Gelu`, `Reciprocal`, `Sqrt`)
-- ============================================================================

private theorem lowerUnshiftedLutOp_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {opName : String} {lspec : Lut.LutSpec}
    {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hStep : lowerUnshiftedLutOp opName lspec nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hEvalOf : ∀ (xOnnx yOnnx : TensorVal UInt16),
      nd.outputs[0]!.isEmpty = false →
      (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false →
      onnxValEnvLookup envOnnx nd.inputs[0]! = some xOnnx →
      evalOnnxCoreLutTensor opName (.lut lspec) xOnnx = .ok yOnnx →
      evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
        .ok (((nd.outputs[0]!, yOnnx) :: envOnnx), int64Inits, deqEnv)) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  unfold lowerUnshiftedLutOp at hStep
  obtain ⟨⟨⟩, hFresh, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨inVid, inShape⟩, hIn, hStep⟩ := except_bind_ok hStep
  obtain ⟨coreSh, hVal, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨⟩, hLut, hPure⟩ := except_bind_ok hStep
  cases hPure
  obtain ⟨hOutNe, hNotDup⟩ := checkOutFresh_ok hFresh
  have hLu := lookupActivation_ok hIn
  obtain ⟨_, xOnnx, hOnnxIn, hCoreIn, hXSh, _⟩ := hRel.2.1 nd.inputs[0]! inVid inShape false hLu
  simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
  have hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false := by
    rw [← hRel.1]; exact hNotDup
  let nodeName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
  obtain ⟨yOnnx, hEvalLut, hYSh, hYNN, hNdOnnx, hNdCore⟩ :=
    evalOnnxCoreLutTensor_step (nodeName := nodeName) (outVid := nextVid) hVal hLut hXSh hCoreIn
  exact (CoreMacroState.init hRel).finishSingle hRel hYSh (validateCoreLutShape_dimsSome hVal) hNotDupOnnx
    (hEvalOf xOnnx yOnnx hOutNe hNotDupOnnx hOnnxIn hEvalLut) _ hNdOnnx (fun _ => hNdCore) (fun _ => hYNN)


theorem lowerSigmoid_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Sigmoid")
    (hStep : lowerSigmoid nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  unfold lowerSigmoid at hStep
  obtain ⟨hArity, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨hAttrs, hStep⟩ := except_ite_throw_ok hStep
  exact lowerUnshiftedLutOp_sim hStep hRel
    (fun xOnnx yOnnx hOutNe hNotDupOnnx hOnnxIn hEvalLut => by
      unfold evalOnnxNode
      simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD, hOp]
      unfold evalOnnxSigmoid
      simp only [hArity, hAttrs, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
        hOutNe, hNotDupOnnx, hOnnxIn, pure, Except.pure]
      cases hAct : validateOnnxActShape "Sigmoid" xOnnx.shape with
      | error e =>
        simp only [hEvalLut]
      | ok d =>
        have hLog : logicalToDims? xOnnx.shape = some d := (validateOnnxActShape_ok hAct).1
        unfold evalOnnxCoreLutTensor at hEvalLut
        rw [hLog] at hEvalLut
        obtain ⟨⟨⟩, _, hEvalLut⟩ := except_bind_ok hEvalLut
        dsimp only at hEvalLut
        cases hEv : evalCoreLutVal (.lut .sigmoid) xOnnx { shape := xOnnx.shape.toArray, dtype := .fp16 } with
        | none => rw [hEv] at hEvalLut; cases hEvalLut
        | some ys =>
          cases ys with
          | nil => rw [hEv] at hEvalLut; cases hEvalLut
          | cons y rest =>
            cases rest with
            | cons _ _ => rw [hEv] at hEvalLut; cases hEvalLut
            | nil =>
              rw [hEv] at hEvalLut
              cases hEvalLut
              rfl)


theorem lowerTanh_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Tanh")
    (hStep : lowerTanh opset nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  unfold lowerTanh at hStep
  obtain ⟨hOpset, hStep⟩ := except_ite_prop_throw_ok hStep
  obtain ⟨hArity, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨hAttrs, hStep⟩ := except_ite_throw_ok hStep
  exact lowerUnshiftedLutOp_sim hStep hRel
    (fun xOnnx yOnnx hOutNe hNotDupOnnx hOnnxIn hEvalLut => by
      unfold evalOnnxNode
      simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD, hOp]
      unfold evalOnnxTanh
      simp only [hOpset, hArity, hAttrs, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
        hOutNe, hNotDupOnnx, hOnnxIn, hEvalLut, pure, Except.pure])


theorem lowerGelu_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Gelu")
    (hStep : lowerGelu opset nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  unfold lowerGelu at hStep
  obtain ⟨hOpset, hStep⟩ := except_ite_prop_throw_ok hStep
  obtain ⟨hArity, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨⟨⟩, hAttrs, hStep⟩ := except_bind_ok hStep
  exact lowerUnshiftedLutOp_sim hStep hRel
    (fun xOnnx yOnnx hOutNe hNotDupOnnx hOnnxIn hEvalLut => by
      unfold evalOnnxNode
      simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD, hOp]
      unfold evalOnnxGelu
      simp only [hOpset, hArity, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hAttrs,
        hOutNe, hNotDupOnnx, hOnnxIn, hEvalLut, pure, Except.pure])


theorem lowerReciprocal_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Reciprocal")
    (hStep : lowerReciprocal nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  unfold lowerReciprocal at hStep
  obtain ⟨hArity, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨hAttrs, hStep⟩ := except_ite_throw_ok hStep
  exact lowerUnshiftedLutOp_sim hStep hRel
    (fun xOnnx yOnnx hOutNe hNotDupOnnx hOnnxIn hEvalLut => by
      unfold evalOnnxNode
      simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD, hOp]
      unfold evalOnnxReciprocal
      simp only [hArity, hAttrs, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
        hOutNe, hNotDupOnnx, hOnnxIn, hEvalLut, pure, Except.pure])


theorem lowerSqrt_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Sqrt")
    (hStep : lowerSqrt nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  unfold lowerSqrt at hStep
  obtain ⟨hArity, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨hAttrs, hStep⟩ := except_ite_throw_ok hStep
  exact lowerUnshiftedLutOp_sim hStep hRel
    (fun xOnnx yOnnx hOutNe hNotDupOnnx hOnnxIn hEvalLut => by
      unfold evalOnnxNode
      simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD, hOp]
      unfold evalOnnxSqrt
      simp only [hArity, hAttrs, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
        hOutNe, hNotDupOnnx, hOnnxIn, hEvalLut, pure, Except.pure])

end Vane.Proofs.E2E
