module

public import Vane.Spec.CoreFp16Sem
import Vane.Proofs.ViewSimplify

public section

/-!
# Semantic Interface (`Vane.Proofs.LayoutLift.Sem`)

The unified `LayoutLiftSem` semantic interface covering both
`coreFp16QuantSem` and `onnxCoreQuantSem`. Split from `Vane.Proofs.LayoutLift`.
-/

namespace Vane.Proofs

open Vane.IR
open Vane.Spec
open Vane.Spec.Machine

/-- Unified semantic interface covering both `coreFp16QuantSem` and `onnxCoreQuantSem`. -/
structure LayoutLiftSem (sem : OpSemantics CoreOp CoreQuantScalar) : Prop where
  viewLaw : CoreViewLawful sem
  nonLut : ∀ op ins outTys, (∀ act, op ≠ .lut act) →
    sem.evalOp op ins outTys = coreFp16QuantSem.evalOp op ins outTys
  lutEval : ∃ f : NeActOpDesc → UInt16 → UInt16,
    ∀ act x outTy,
      sem.evalOp (.lut act) [liftFp16Tensor x] [outTy] =
        (if outTy.dtype != .fp16 then none
         else match extractNeActOp? act, hOut : logicalToDims? outTy.shape.toList with
          | some actOp, some outD =>
            if hsh : x.shape = outTy.shape.toList then
              some [tensorToTensorValLogical outTy.shape.toList outD hOut
                (fun ch r col => f actOp (tensorValToTensorLogical outD x (hsh ▸ hOut) ch r col))]
            else none
          | _, _ => none).map (·.map liftFp16Tensor)
  lutUnlift : ∀ act ins outTys outs,
    sem.evalOp (.lut act) ins outTys = some outs →
    ∃ insF, unliftFp16Tensors? ins = some insF

theorem unliftFp16Tensor_lift_self (x : TensorVal UInt16) :
    unliftFp16Tensor? (liftFp16Tensor x) = some x := by
  have hall : isAllFp16Tensor (liftFp16Tensor x) = true := by
    unfold isAllFp16Tensor
    rw [List.all_eq_true]; intro i _
    dsimp only [liftFp16Tensor]
    by_cases h : i < shapeProd x.shape <;> simp [h]
  unfold unliftFp16Tensor?
  rw [hall]
  simp [liftFp16Tensor]

theorem coreFp16QuantSem_layoutLiftSem : LayoutLiftSem coreFp16QuantSem where
  viewLaw := mkCoreSemantics_lawful coreFp16QuantEvalCompute coreFp16QuantEvalCompute_len
  nonLut := fun _ _ _ _ => rfl
  lutEval := ⟨NeActOpDesc.eval, fun act x outTy => by
    unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute
    dsimp only
    have hu : unliftFp16Tensors? [liftFp16Tensor x] = some [x] := by
      simp [unliftFp16Tensors?, unliftFp16Tensor_lift_self]
    rw [hu]; rfl⟩
  lutUnlift := fun act ins outTys outs h => by
    unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute at h
    dsimp only at h
    cases hu : unliftFp16Tensors? ins with
    | none => rw [hu] at h; cases h
    | some insF => exact ⟨insF, rfl⟩

end Vane.Proofs
