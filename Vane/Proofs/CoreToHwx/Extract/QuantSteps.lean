module

public import Vane.Proofs.CoreToHwx.Extract.StepInfra
import Vane.Proofs.ProofHelpers
import Vane.Proofs.CoreToHwx.Extract.Helpers

public section

/-!
# Quantized Extraction Step Soundness (`Vane.Proofs.CoreToHwx.Extract.QuantSteps`)

Split from `Vane.Proofs.CoreToHwx.Extract`.
-/

namespace Vane.Proofs

open Vane.Float16
open Vane.Register
open Vane.Pe
open Vane.Lut
open Vane.Tiling
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidateCoreToAne
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs
open Vane.Proofs.ProofHelpers

section StepProofs
variable {allowLogical : Bool}
  {name : String} {ins : List ValueId} {outId inId : ValueId} {outTy : TensorType}
  {inVals : List (TensorVal UInt16)} {txVal rxVal tyVal : TensorVal UInt16}
  {outLog rxLog : List Nat} {inDims outDims : TensorDims}
  {qEnv qEnv' : Env CoreQuantScalar}


theorem extractCoreDequantize_step {ctx : StepCtx} {res : CoreExtractResult} {fmt : Vane.Quant.QuantFormat}
    (hcEnv : ctx.cEnv = unliftFp16Env qEnv) (hOutLt : outId < ctx.synthBase) (hPre : StepPre ctx) (hqtyped : CoreQuantEnvTyped ctx.mat.qEnv qEnv)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId ⟨name, .dequantize fmt, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res)
    (hev : evalNode coreFp16QuantSem qEnv ⟨name, .dequantize fmt, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some qEnv') : QuantStepPost ctx qEnv qEnv' res := by
  dsimp -zeta only [extractCoreDagNode] at hext
  obtain ⟨hfreshS, hfreshC, hfreshQ, hext1⟩ := fresh_guard_some ctx.sEnv ctx.constEnv ctx.mat outId hext; clear hext
  obtain ⟨hDtF, hext⟩ := option_ite_none_some hext1; clear hext1
  rcases ins with _ | ⟨qId, _ | _⟩ <;> try cases hext
  dsimp only at hext; revert hext
  cases hQLu : lookupCoreQuant ctx.mat.qEnv qId with
  | none => intro hext; cases hext
  | some qEntry =>
    rcases qEntry with ⟨isDeqQ, qShape, qWeights⟩
    cases isDeqQ with
    | true => intro hext; cases hext
    | false =>
      intro hext; obtain ⟨hCond, hext'⟩ := option_ite_some_none hext; clear hext; cases hext'
      obtain ⟨hShEq, hFmtV, hMatchFmt⟩ := band3 hCond; clear hCond
      have hShEq : qShape = outTy.shape.toList := beq_iff_eq.mp hShEq
      obtain ⟨cout, cin, kh, kw, hQSh, hco, hci, hkh, hkw, hQWV, hQInEnv⟩ := hqtyped qId false qShape qWeights hQLu
      dsimp only at hQInEnv
      have hIsQ : isQuantTensorOfFormat fmt (quantWeightsToTensorVal cout cin kh kw qWeights) = true := by
        unfold isQuantTensorOfFormat; rw [hFmtV, Bool.true_and, List.all_eq_true]
        intro i hi; rw [List.mem_range] at hi; rw [dite_t hi]; dsimp only [quantWeightsToTensorVal]
        cases qWeights <;> exact hMatchFmt
      let deqVal : TensorVal CoreQuantScalar := ⟨[cout, cin, kh, kw], fun idx =>
        match (quantWeightsToTensorVal cout cin kh kw qWeights).data idx with
        | .quantPal wWidth c v => .deqPal wWidth c v | .quantInt wKind c zp? sc pexp fbs? => .deqInt wKind c zp? sc pexp fbs? | other => other⟩
      unfold evalNode at hev; simp only [lookupAll, List.map_cons, List.map_nil] at hev; rw [hQInEnv] at hev; dsimp only at hev
      rw [show coreFp16QuantSem.evalOp (.dequantize fmt) [quantWeightsToTensorVal cout cin kh kw qWeights] [outTy] =
          evalCoreDeqVal fmt (quantWeightsToTensorVal cout cin kh kw qWeights) outTy from rfl] at hev
      unfold evalCoreDeqVal at hev
      simp only [hDtF, hIsQ, show (quantWeightsToTensorVal cout cin kh kw qWeights).shape = [cout, cin, kh, kw] from rfl, ← hShEq, hQSh,
        bne_self_eq_false, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, shapesMatch, beq_self_eq_true, Bool.and_self, bindOutputs, Option.some.injEq] at hev
      rw [hev.symm]
      refine finishQuantEnvOnly hcEnv hPre hqtyped hOutLt hfreshS hfreshC hfreshQ ⟨cout, cin, kh, kw, hQSh, hco, hci, hkh, hkw, hQWV, deqVal, envSet_self .., rfl, fun i => ?_⟩
      dsimp only [deqVal, quantWeightsToTensorVal, deqWeightAt]
      cases qWeights with
      | pal _ _ _ => rfl
      | int _ _ _ _ _ _ => have hStr : cin * (kh * kw) = cin * kh * kw := (Nat.mul_assoc _ _ _).symm; simp only [hStr]


end StepProofs

end Vane.Proofs
