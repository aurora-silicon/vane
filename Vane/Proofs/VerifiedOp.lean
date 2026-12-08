module

public import Vane.Spec.FrozenVerifiedOp
import Vane.Proofs.CoreToHwx.Common

public section

/-!
# Machine-Checked Bit-Exact FP16 Soundness of Proof-Gated ONNX Lowering (`VerifiedOp`)

Proves bit-exact FP16 soundness for every ONNX operator in `Vane.Frontend.VerifiedOp.verifiedOnnxOps`:
1. Node-level soundness against `Vane.Spec.coreFp16Sem.evalOp` (`lowerVerifiedUnaryOp_coreFp16Sem_sound`,
   `lowerVerifiedBinaryOp_coreFp16Sem_sound`);
2. Element-level bit-exact `UInt16` soundness (`lowerVerifiedUnaryOp_bitExact`,
   `lowerVerifiedBinaryOp_bitExact`);
3. Single-op CoreIR graph soundness against `Vane.Spec.evalCoreFp16Outputs`
   (`lowerVerifiedUnaryOp_evalCoreFp16Outputs_sound`, `lowerVerifiedBinaryOp_evalCoreFp16Outputs_sound`);
4. Non-vacuity theorems (`evalOnnxScalarUnaryFp16_closedForm_isSome`,
   `evalOnnxScalarBinaryFp16_pe_isSome`, `evalOnnxScalarUnaryFp16_isSome`,
   `evalOnnxScalarBinaryFp16_isSome`);
5. Named per-op proof witnesses (`verifiedOpProof_<Op>` for every op in `verifiedOnnxOps`),
   registry completeness (`verifiedOnnxOps_all_sound`, `verifiedOnnxOps_complete_unary`,
   `verifiedOnnxOps_complete_binary`, `verifiedOnnxOps_nodup`,
   `verifiedOnnxOps_unary_binary_disjoint`), and strengthened rule-table soundness
   (`verifiedUnaryRules_sound`, `verifiedBinaryRules_sound`).
-/

namespace Vane.Proofs

open Vane.TaskStream
open Vane.IR
open Vane.Spec
open Vane.Frontend.OnnxSem
open Vane.Frontend.VerifiedOp

-- ============================================================================
-- 1. Node-Level Bit-Exact Soundness Against `coreFp16Sem`
-- ============================================================================

/-- Helper: every Wave 1 `OnnxScalarUnaryOp` lowers to a `CoreOp` whose `coreFp16Sem.evalOp`
    agrees identically with `evalOnnxUnaryTensorFp16`. -/
theorem lowerUnaryScalarOp_coreFp16Sem_eq (uop : OnnxScalarUnaryOp)
    (x : TensorVal UInt16) (outTy : TensorType) :
    coreFp16Sem.evalOp (lowerUnaryScalarOp uop) [x] [outTy] =
      (evalOnnxUnaryTensorFp16 uop x outTy).map (fun r => [r]) := by
  cases uop with
  | abs | neg =>
    simp only [lowerUnaryScalarOp, coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute,
      evalCoreUnaryVal, coreUnaryToDagOp?, evalOnnxUnaryTensorFp16, evalOnnxScalarUnaryFp16?]
    by_cases hdt : (outTy.dtype != .fp16) = true
    · simp [hdt]
    · simp only [hdt, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i hOut
        split
        · rename_i outD _ hOut' _; rw [hOut] at hOut'; cases hOut'
        · rfl
      · rename_i outD hOut
        by_cases hsh : x.shape = outTy.shape.toList
        · simp only [hsh, ↓reduceDIte]
          split
          · rename_i outD' fn hOut' hFn
            rw [hOut] at hOut'; cases hOut'; cases hFn
            simp only [Option.map_some, evalDagUnaryOp]
          · rename_i hNone; exact absurd rfl (hNone outD _ hOut)
        · simp only [hsh, ↓reduceDIte]
          split
          · rename_i outD' fn hOut' hFn
            rw [hOut] at hOut'; cases hOut'; cases hFn; rfl
          · rfl
  | log =>
    simp only [lowerUnaryScalarOp, coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute,
      evalCoreUnaryVal, coreUnaryToDagOp?, evalOnnxUnaryTensorFp16, evalOnnxScalarUnaryFp16?]
    by_cases hdt : (outTy.dtype != .fp16) = true
    · simp [hdt]
    · simp only [hdt, Bool.false_eq_true, ↓reduceIte]
      cases hLog2 : extractNeActOp? (.lut .log2) with
      | none =>
        simp only [Option.map_none]
        split
        · split <;> simp_all
        · by_cases hsh : x.shape = outTy.shape.toList
          · simp only [hsh, ↓reduceDIte]; split <;> simp_all
          · simp only [hsh, ↓reduceDIte]; split <;> simp_all
      | some log2Act =>
        simp only [Option.map_some]
        split
        · rename_i hOut
          split
          · rename_i outD _ hOut' _; rw [hOut] at hOut'; cases hOut'
          · rfl
        · rename_i outD hOut
          by_cases hsh : x.shape = outTy.shape.toList
          · simp only [hsh, ↓reduceDIte]
            split
            · rename_i outD' fn hOut' hFn
              rw [hOut] at hOut'; cases hOut'; cases hFn
              simp only [Option.map_some, evalDagUnaryOp]
            · rename_i hNone; exact absurd rfl (hNone outD _ hOut)
          · simp only [hsh, ↓reduceDIte]
            split
            · rename_i outD' fn hOut' hFn
              rw [hOut] at hOut'; cases hOut'; cases hFn; rfl
            · rfl
  | softplus =>
    simp only [lowerUnaryScalarOp, coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute,
      evalCoreUnaryVal, coreUnaryToDagOp?, evalOnnxUnaryTensorFp16, evalOnnxScalarUnaryFp16?]
    by_cases hdt : (outTy.dtype != .fp16) = true
    · simp [hdt]
    · simp only [hdt, Bool.false_eq_true, ↓reduceIte]
      cases hExp : extractNeActOp? (.lut .exp) with
      | none =>
        split
        · split <;> simp_all
        · by_cases hsh : x.shape = outTy.shape.toList
          · simp only [hsh, ↓reduceDIte]; split <;> simp_all
          · simp only [hsh, ↓reduceDIte]; split <;> simp_all
      | some expAct =>
        cases hLog2 : extractNeActOp? (.lut .log2) with
        | none =>
          split
          · split <;> simp_all
          · by_cases hsh : x.shape = outTy.shape.toList
            · simp only [hsh, ↓reduceDIte]; split <;> simp_all
            · simp only [hsh, ↓reduceDIte]; split <;> simp_all
        | some log2Act =>
          split
          · rename_i hOut
            split
            · rename_i outD _ hOut' _; rw [hOut] at hOut'; cases hOut'
            · rfl
          · rename_i outD hOut
            by_cases hsh : x.shape = outTy.shape.toList
            · simp only [hsh, ↓reduceDIte]
              split
              · rename_i outD' fn hOut' hFn
                rw [hOut] at hOut'; cases hOut'; cases hFn
                simp only [Option.map_some, evalDagUnaryOp]
              · rename_i hNone; exact absurd rfl (hNone outD _ hOut)
            · simp only [hsh, ↓reduceDIte]
              split
              · rename_i outD' fn hOut' hFn
                rw [hOut] at hOut'; cases hOut'; cases hFn; rfl
              · rfl
  | relu =>
    simp only [lowerUnaryScalarOp, coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute,
      extractNeActOp?, evalOnnxUnaryTensorFp16, evalOnnxScalarUnaryFp16?]
    by_cases hdt : (outTy.dtype != .fp16) = true
    · simp [hdt]
    · simp only [hdt, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i actOp outD hAct hOut
        cases hAct
        by_cases hsh : x.shape = outTy.shape.toList
        · simp only [hsh, ↓reduceDIte]
          split
          · rename_i outD' fn hOut' hFn
            rw [hOut] at hOut'; cases hOut'; cases hFn
            simp only [Option.map_some, NeActOpDesc.eval]
          · rename_i hNone; exact absurd rfl (hNone outD _ hOut)
        · simp only [hsh, ↓reduceDIte]
          split
          · rename_i outD' fn hOut' hFn
            rw [hOut] at hOut'; cases hOut'; cases hFn; rfl
          · rfl
      · rename_i hNone
        split
        · rename_i outD fn hOut hFn
          cases hFn
          exact absurd hOut (hNone .relu outD rfl)
        · rfl
  | sign =>
    simp only [lowerUnaryScalarOp, coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute,
      extractNeActOp?, evalOnnxUnaryTensorFp16, evalOnnxScalarUnaryFp16?]
    by_cases hdt : (outTy.dtype != .fp16) = true
    · simp [hdt]
    · simp only [hdt, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i actOp outD hAct hOut
        cases hAct
        by_cases hsh : x.shape = outTy.shape.toList
        · simp only [hsh, ↓reduceDIte]
          split
          · rename_i outD' fn hOut' hFn
            rw [hOut] at hOut'; cases hOut'; cases hFn
            simp only [Option.map_some]
          · rename_i hNone; exact absurd rfl (hNone outD _ hOut)
        · simp only [hsh, ↓reduceDIte]
          split
          · rename_i outD' fn hOut' hFn
            rw [hOut] at hOut'; cases hOut'; cases hFn; rfl
          · rfl
      · rename_i hNone
        split
        · rename_i outD fn hOut hFn
          cases hFn
          exact absurd hOut (hNone .sign outD rfl)
        · rfl
  | sigmoid | tanh | exp | erf | sqrt | silu | reciprocal =>
    simp only [lowerUnaryScalarOp, coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute,
      evalOnnxUnaryTensorFp16, evalOnnxScalarUnaryFp16?]
    by_cases hdt : (outTy.dtype != .fp16) = true
    · simp [hdt]
    · simp only [hdt, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i actOp outD hAct hOut
        by_cases hsh : x.shape = outTy.shape.toList
        · simp only [hsh, ↓reduceDIte]
          split
          · rename_i outD' fn hOut' hFn
            rw [hOut] at hOut'; cases hOut'
            rw [hAct] at hFn; cases hFn
            simp only [Option.map_some]
          · rename_i hNone
            exact absurd (by rw [hAct]; rfl) (hNone outD actOp.eval hOut)
        · simp only [hsh, ↓reduceDIte]
          split
          · rename_i outD' fn hOut' hFn
            rw [hOut] at hOut'; cases hOut'
            rw [hAct] at hFn; cases hFn; rfl
          · rfl
      · rename_i hNone
        split
        · rename_i outD fn hOut hFn
          simp only [Option.map_eq_some_iff] at hFn
          rcases hFn with ⟨actOp, hAct, _⟩
          exact absurd hOut (hNone actOp outD hAct)
        · rfl

/-- Helper: every Wave 1 `OnnxScalarBinaryOp` lowers to an `ElemBinaryOp` whose `coreFp16Sem.evalOp`
    agrees identically with `evalOnnxBinaryTensorFp16`. -/
theorem lowerBinaryScalarOp_coreFp16Sem_eq (bop : OnnxScalarBinaryOp)
    (x z : TensorVal UInt16) (outTy : TensorType) :
    coreFp16Sem.evalOp (.elemBinary (lowerBinaryScalarOp bop)) [x, z] [outTy] =
      (evalOnnxBinaryTensorFp16 bop x z outTy).map (fun r => [r]) := by
  cases bop with
  | add | sub | mul | max | min =>
    simp only [lowerBinaryScalarOp, coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute,
      evalCoreBinaryVal, coreBinaryToPeBinOp?, peBinOpToMachine,
      evalOnnxBinaryTensorFp16, evalOnnxScalarBinaryFp16?]
    by_cases hdt : (outTy.dtype != .fp16) = true
    · simp [hdt]
    · simp only [hdt, Bool.false_eq_true, ↓reduceIte]
      by_cases hlen : (max x.shape.length z.shape.length != outTy.shape.toList.length) = true
      · simp only [hlen, ↓reduceIte]; rfl
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i hOut
          split
          · rename_i outD _ hOut' _; rw [hOut] at hOut'; cases hOut'
          · rfl
        · rename_i outD hOut
          cases hAx : alignToLogical? x.shape outTy.shape.toList with
          | none =>
            dsimp only
            split
            · rename_i outD' fn hOut' hFn
              rw [hOut] at hOut'; cases hOut'; cases hFn; rfl
            · rfl
          | some dx =>
            cases hAz : alignToLogical? z.shape outTy.shape.toList with
            | none =>
              dsimp only
              split
              · rename_i outD' fn hOut' hFn
                rw [hOut] at hOut'; cases hOut'; cases hFn; rfl
              · rfl
            | some dz =>
              dsimp only
              by_cases h : shapeProd x.shape = dx.c * (dx.h * dx.w) ∧
                           shapeProd z.shape = dz.c * (dz.h * dz.w) ∧
                           outD = bcastDims dx dz
              · by_cases hb : BcastValid dx outD ∧ BcastValid dz outD
                · rw [dite_eq_left h, dite_eq_left hb]
                  split
                  · rename_i outD' fn hOut' hFn
                    rw [hOut] at hOut'; cases hOut'; cases hFn
                    rw [dite_eq_left h, dite_eq_left hb]; rfl
                  · rename_i hNone; exact absurd rfl (hNone outD _ hOut)
                · rw [dite_eq_left h, dite_eq_right hb]
                  split
                  · rename_i outD' fn hOut' hFn
                    rw [hOut] at hOut'; cases hOut'; cases hFn
                    rw [dite_eq_left h, dite_eq_right hb]; rfl
                  · rfl
              · rw [dite_eq_right h]
                split
                · rename_i outD' fn hOut' hFn
                  rw [hOut] at hOut'; cases hOut'; cases hFn
                  rw [dite_eq_right h]; rfl
                · rfl
  | div =>
    simp only [lowerBinaryScalarOp, coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute,
      evalCoreBinaryVal, coreBinaryToPeBinOp?, evalOnnxBinaryTensorFp16, evalOnnxScalarBinaryFp16?]
    by_cases hdt : (outTy.dtype != .fp16) = true
    · simp [hdt]
    · simp only [hdt, Bool.false_eq_true, ↓reduceIte]
      by_cases hlen : (max x.shape.length z.shape.length != outTy.shape.toList.length) = true
      · simp only [hlen, ↓reduceIte]; rfl
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
        cases hInv : extractNeActOp? (.lut .inverse) with
        | none =>
          simp only [Option.map_none]
          split
          · split <;> simp_all
          · rename_i outD hOut
            cases alignToLogical? x.shape outTy.shape.toList with
            | none => dsimp only; split <;> simp_all
            | some dx =>
              cases alignToLogical? z.shape outTy.shape.toList with
              | none => dsimp only; split <;> simp_all
              | some dz =>
                dsimp only
                by_cases h : shapeProd x.shape = dx.c * (dx.h * dx.w) ∧
                             shapeProd z.shape = dz.c * (dz.h * dz.w) ∧
                             outD = bcastDims dx dz
                · by_cases hb : BcastValid dx outD ∧ BcastValid dz outD
                  · rw [dite_eq_left h, dite_eq_left hb]; split <;> simp_all
                  · rw [dite_eq_left h, dite_eq_right hb]; split <;> simp_all
                · rw [dite_eq_right h]; split <;> simp_all
        | some invAct =>
          simp only [Option.map_some]
          split
          · rename_i hOut
            split
            · rename_i outD _ hOut' _; rw [hOut] at hOut'; cases hOut'
            · rfl
          · rename_i outD hOut
            cases hAx : alignToLogical? x.shape outTy.shape.toList with
            | none =>
              dsimp only
              split
              · rename_i outD' fn hOut' hFn
                rw [hOut] at hOut'; cases hOut'; cases hFn; rfl
              · rfl
            | some dx =>
              cases hAz : alignToLogical? z.shape outTy.shape.toList with
              | none =>
                dsimp only
                split
                · rename_i outD' fn hOut' hFn
                  rw [hOut] at hOut'; cases hOut'; cases hFn; rfl
                · rfl
              | some dz =>
                dsimp only
                by_cases h : shapeProd x.shape = dx.c * (dx.h * dx.w) ∧
                             shapeProd z.shape = dz.c * (dz.h * dz.w) ∧
                             outD = bcastDims dx dz
                · by_cases hb : BcastValid dx outD ∧ BcastValid dz outD
                  · rw [dite_eq_left h, dite_eq_left hb]
                    split
                    · rename_i outD' fn hOut' hFn
                      rw [hOut] at hOut'; cases hOut'; cases hFn
                      rw [dite_eq_left h, dite_eq_left hb]; rfl
                    · rename_i hNone; exact absurd rfl (hNone outD _ hOut)
                  · rw [dite_eq_left h, dite_eq_right hb]
                    split
                    · rename_i outD' fn hOut' hFn
                      rw [hOut] at hOut'; cases hOut'; cases hFn
                      rw [dite_eq_left h, dite_eq_right hb]; rfl
                    · rfl
                · rw [dite_eq_right h]
                  split
                  · rename_i outD' fn hOut' hFn
                    rw [hOut] at hOut'; cases hOut'; cases hFn
                    rw [dite_eq_right h]; rfl
                  · rfl

/-- Whenever `lowerVerifiedUnaryOp? opType = some cop`, evaluating `cop` under `coreFp16Sem`
    produces the exact result of `evalOnnxUnaryFp16 opType` on every input tensor `x`. -/
theorem lowerVerifiedUnaryOp_coreFp16Sem_sound :
    Vane.Spec.S_lowerVerifiedUnaryOp_coreFp16Sem_sound := by
  intro opType cop x outTy h
  unfold lowerVerifiedUnaryOp? at h
  simp only [Option.map_eq_some_iff] at h
  rcases h with ⟨uop, hParse, rfl⟩
  unfold evalOnnxUnaryFp16
  rw [hParse]
  exact lowerUnaryScalarOp_coreFp16Sem_eq uop x outTy

/-- Whenever `lowerVerifiedUnaryOpWithAttrs? opType attrs = .ok (some cop)`, `lowerVerifiedUnaryOp?`
    returns `some cop` and evaluating `cop` under `coreFp16Sem` produces the exact result of
    `evalOnnxUnaryFp16 opType` on every input tensor `x`. -/
theorem lowerVerifiedUnaryOpWithAttrs?_sound :
    Vane.Spec.S_lowerVerifiedUnaryOpWithAttrs_coreFp16Sem_sound := by
  intro opType attrs cop x outTy h
  unfold lowerVerifiedUnaryOpWithAttrs? at h
  cases hLow : lowerVerifiedUnaryOp? opType with
  | none =>
    rw [hLow] at h
    cases h
  | some cop' =>
    rw [hLow] at h
    cases hChk : checkVerifiedUnaryAttrs opType attrs with
    | error e =>
      rw [hChk] at h
      cases h
    | ok u =>
      rw [hChk] at h
      cases h
      exact ⟨rfl, lowerVerifiedUnaryOp_coreFp16Sem_sound opType cop x outTy hLow⟩

/-- Whenever `lowerVerifiedBinaryOp? opType = some bop`, evaluating `CoreOp.elemBinary bop` under
    `coreFp16Sem` produces the exact result of `evalOnnxBinaryFp16 opType` on every broadcast-
    compatible input pair `(x, z)`. -/
theorem lowerVerifiedBinaryOp_coreFp16Sem_sound :
    Vane.Spec.S_lowerVerifiedBinaryOp_coreFp16Sem_sound := by
  intro opType bop x z outTy h
  unfold lowerVerifiedBinaryOp? at h
  simp only [Option.map_eq_some_iff] at h
  rcases h with ⟨sOp, hParse, rfl⟩
  unfold evalOnnxBinaryFp16
  rw [hParse]
  exact lowerBinaryScalarOp_coreFp16Sem_eq sOp x z outTy

-- ============================================================================
-- 2. Bit-Exact `UInt16` Elementwise & Graph-Level `evalCoreFp16Outputs` Soundness
-- ============================================================================

/-- Bit-exact `UInt16` soundness for every verified unary ONNX operator: every output element word
    equals `evalOnnxUnaryFp16` bit-for-bit. -/
theorem lowerVerifiedUnaryOp_bitExact (opType : String) (cop : CoreOp)
    (x y : TensorVal UInt16) (outTy : TensorType)
    (hLow : lowerVerifiedUnaryOp? opType = some cop)
    (hOnnx : evalOnnxUnaryFp16 opType x outTy = some y) :
    ∃ yCore, coreFp16Sem.evalOp cop [x] [outTy] = some [yCore] ∧
      yCore.shape = y.shape ∧
      ∀ (hsh : yCore.shape = y.shape) (i : Fin (shapeProd yCore.shape)),
        yCore.data i = y.data ⟨i.val, hsh ▸ i.isLt⟩ := by
  have hSem := lowerVerifiedUnaryOp_coreFp16Sem_sound opType cop x outTy hLow
  rw [hOnnx] at hSem
  exact ⟨y, hSem, rfl, fun _ _ => rfl⟩

/-- Bit-exact `UInt16` soundness for every verified binary ONNX operator: every output element word
    equals `evalOnnxBinaryFp16` bit-for-bit across all broadcast-compatible inputs. -/
theorem lowerVerifiedBinaryOp_bitExact (opType : String) (bop : ElemBinaryOp)
    (x z y : TensorVal UInt16) (outTy : TensorType)
    (hLow : lowerVerifiedBinaryOp? opType = some bop)
    (hOnnx : evalOnnxBinaryFp16 opType x z outTy = some y) :
    ∃ yCore, coreFp16Sem.evalOp (.elemBinary bop) [x, z] [outTy] = some [yCore] ∧
      yCore.shape = y.shape ∧
      ∀ (hsh : yCore.shape = y.shape) (i : Fin (shapeProd yCore.shape)),
        yCore.data i = y.data ⟨i.val, hsh ▸ i.isLt⟩ := by
  have hSem := lowerVerifiedBinaryOp_coreFp16Sem_sound opType bop x z outTy hLow
  rw [hOnnx] at hSem
  exact ⟨y, hSem, rfl, fun _ _ => rfl⟩

private theorem evalOnnxUnaryFp16_shapes {opType : String} {x y : TensorVal UInt16} {outTy : TensorType}
    (h : evalOnnxUnaryFp16 opType x outTy = some y) :
    x.shape = outTy.shape.toList ∧ y.shape = outTy.shape.toList := by
  unfold evalOnnxUnaryFp16 at h
  cases hp : parseOnnxUnaryOp? opType with
  | none => rw [hp] at h; cases h
  | some uop =>
    rw [hp] at h; dsimp only at h
    unfold evalOnnxUnaryTensorFp16 at h
    split at h
    · cases h
    · split at h
      · split at h
        · rename_i hsh
          cases h
          exact ⟨hsh, rfl⟩
        · cases h
      · cases h

private theorem evalOnnxBinaryFp16_outShape {opType : String} {x z y : TensorVal UInt16}
    {outTy : TensorType} (h : evalOnnxBinaryFp16 opType x z outTy = some y) :
    y.shape = outTy.shape.toList := by
  unfold evalOnnxBinaryFp16 at h
  cases hp : parseOnnxBinaryOp? opType with
  | none => rw [hp] at h; cases h
  | some bop =>
    rw [hp] at h; dsimp only at h
    unfold evalOnnxBinaryTensorFp16 at h
    split at h
    · cases h
    · dsimp only at h
      split at h
      · cases h
      · split at h
        · split at h
          · split at h
            · split at h
              · cases h; rfl
              · cases h
            · cases h
          · cases h
        · cases h

/-- Graph-level bit-exact soundness against `Vane.Spec.evalCoreFp16Outputs`: evaluating the single-
    node CoreIR graph emitted for any verified unary ONNX op returns `some [y]` identically. -/
theorem lowerVerifiedUnaryOp_evalCoreFp16Outputs_sound (target : Target)
    (opType : String) (cop : CoreOp) (x y : TensorVal UInt16) (outTy : TensorType)
    (env : Env UInt16)
    (hLow : lowerVerifiedUnaryOp? opType = some cop)
    (hOnnx : evalOnnxUnaryFp16 opType x outTy = some y)
    (hEnv : env 0 = some x) :
    evalCoreFp16Outputs (mkSingleUnaryCoreGraph target cop outTy) env = some [y] := by
  apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
  obtain ⟨hxSh, hySh⟩ := evalOnnxUnaryFp16_shapes hOnnx
  have hSem : coreFp16Sem.evalOp cop [x] [outTy] = some [y] := by
    rw [lowerVerifiedUnaryOp_coreFp16Sem_sound opType cop x outTy hLow, hOnnx]; rfl
  simp only [evalGraphOutputs, evalGraph, mkSingleUnaryCoreGraph, inputShapesMatch,
    evalNodes, evalNode, lookupAll, shapesMatch, bindOutputs, Env.set, List.map,
    hEnv, hxSh, hySh, hSem, beq_self_eq_true, Bool.and_true, ↓reduceIte]

/-- Graph-level bit-exact soundness against `Vane.Spec.evalCoreFp16Outputs`: evaluating the single-
    node CoreIR graph emitted for any verified binary ONNX op returns `some [y]` identically. -/
theorem lowerVerifiedBinaryOp_evalCoreFp16Outputs_sound (target : Target)
    (opType : String) (bop : ElemBinaryOp) (x z y : TensorVal UInt16)
    (aTy bTy outTy : TensorType) (env : Env UInt16)
    (hLow : lowerVerifiedBinaryOp? opType = some bop)
    (hOnnx : evalOnnxBinaryFp16 opType x z outTy = some y)
    (hShA : x.shape = aTy.shape.toList)
    (hShB : z.shape = bTy.shape.toList)
    (hEnv0 : env 0 = some x)
    (hEnv1 : env 1 = some z) :
    evalCoreFp16Outputs (mkSingleBinaryCoreGraph target bop aTy bTy outTy) env = some [y] := by
  apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
  have hySh := evalOnnxBinaryFp16_outShape hOnnx
  have hSem : coreFp16Sem.evalOp (.elemBinary bop) [x, z] [outTy] = some [y] := by
    rw [lowerVerifiedBinaryOp_coreFp16Sem_sound opType bop x z outTy hLow, hOnnx]; rfl
  simp only [evalGraphOutputs, evalGraph, mkSingleBinaryCoreGraph, inputShapesMatch,
    evalNodes, evalNode, lookupAll, shapesMatch, bindOutputs, Env.set, List.map,
    hEnv0, hEnv1, hShA, hShB, hySh, hSem, beq_self_eq_true, Bool.and_true, ↓reduceIte]

-- ============================================================================
-- 3. Non-Vacuity Theorems (`evalOnnxScalar*Fp16?` Is Defined)
-- ============================================================================

/-- Unconditional kernel-checked non-vacuity for all 4 zero-`Float` closed-form unary ops
    (`abs`, `neg`, `relu`, `sign`). -/
theorem evalOnnxScalarUnaryFp16_closedForm_isSome (uop : OnnxScalarUnaryOp)
    (h : uop ∈ [OnnxScalarUnaryOp.abs, .neg, .relu, .sign]) :
    (evalOnnxScalarUnaryFp16? uop).isSome = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> rfl

/-- Unconditional kernel-checked non-vacuity for all 5 zero-`Float` PE binary ops
    (`add`, `sub`, `mul`, `max`, `min`). -/
theorem evalOnnxScalarBinaryFp16_pe_isSome (bop : OnnxScalarBinaryOp)
    (h : bop ∈ [OnnxScalarBinaryOp.add, .sub, .mul, .max, .min]) :
    (evalOnnxScalarBinaryFp16? bop).isSome = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Complete Wave 1 unary scalar non-vacuity: every `OnnxScalarUnaryOp` evaluates to `some _`
    whenever the compiled `.generalLut` tables satisfy `GeneralLutOpsReady` (unconditionally for
    `abs`, `neg`, `relu`, `sign`). -/
theorem evalOnnxScalarUnaryFp16_isSome : Vane.Spec.S_evalOnnxScalarUnaryFp16_isSome := by
  intro hLut uop
  rcases hLut with ⟨hLog2, hExp, hSig, hTanh, hErf, hSqrt, hSilu, hInv⟩
  cases uop with
  | abs | neg | relu | sign => rfl
  | log =>
    unfold evalOnnxScalarUnaryFp16?
    cases h : extractNeActOp? (.lut .log2) with
    | none => rw [h] at hLog2; cases hLog2
    | some _ => rfl
  | softplus =>
    unfold evalOnnxScalarUnaryFp16?
    cases h1 : extractNeActOp? (.lut .exp) with
    | none => rw [h1] at hExp; cases hExp
    | some _ =>
      cases h2 : extractNeActOp? (.lut .log2) with
      | none => rw [h2] at hLog2; cases hLog2
      | some _ => rfl
  | sigmoid =>
    unfold evalOnnxScalarUnaryFp16?
    cases h : extractNeActOp? (.lut .sigmoid) with
    | none => rw [h] at hSig; cases hSig
    | some _ => rfl
  | tanh =>
    unfold evalOnnxScalarUnaryFp16?
    cases h : extractNeActOp? (.lut .tanh) with
    | none => rw [h] at hTanh; cases hTanh
    | some _ => rfl
  | exp =>
    unfold evalOnnxScalarUnaryFp16?
    cases h : extractNeActOp? (.lut .exp) with
    | none => rw [h] at hExp; cases hExp
    | some _ => rfl
  | erf =>
    unfold evalOnnxScalarUnaryFp16?
    cases h : extractNeActOp? (.lut .erf) with
    | none => rw [h] at hErf; cases hErf
    | some _ => rfl
  | sqrt =>
    unfold evalOnnxScalarUnaryFp16?
    cases h : extractNeActOp? (.lut .sqrt) with
    | none => rw [h] at hSqrt; cases hSqrt
    | some _ => rfl
  | silu =>
    unfold evalOnnxScalarUnaryFp16?
    cases h : extractNeActOp? (.lut .silu) with
    | none => rw [h] at hSilu; cases hSilu
    | some _ => rfl
  | reciprocal =>
    unfold evalOnnxScalarUnaryFp16?
    cases h : extractNeActOp? (.lut .inverse) with
    | none => rw [h] at hInv; cases hInv
    | some _ => rfl

/-- Complete Wave 1 binary scalar non-vacuity: every `OnnxScalarBinaryOp` evaluates to `some _`
    whenever `GeneralLutOpsReady` holds (unconditionally for `add`, `sub`, `mul`, `max`, `min`). -/
theorem evalOnnxScalarBinaryFp16_isSome : Vane.Spec.S_evalOnnxScalarBinaryFp16_isSome := by
  intro hLut bop
  rcases hLut with ⟨_, _, _, _, _, _, _, hInv⟩
  cases bop with
  | add | sub | mul | max | min => rfl
  | div =>
    unfold evalOnnxScalarBinaryFp16?
    cases h : extractNeActOp? (.lut .inverse) with
    | none => rw [h] at hInv; cases hInv
    | some _ => rfl

/-- Unconditional (no `GeneralLutOpsReady` assumption) tensor-level non-vacuity for all 9
    zero-`Float` verified ops (`Relu`, `Abs`, `Neg`, `Sign`, `Add`, `Sub`, `Mul`, `Max`, `Min`)
    on concrete `TensorVal UInt16` inputs. -/
theorem evalOnnxTensor_nonvacuous : Vane.Spec.S_evalOnnxTensor_nonvacuous :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- 4. Per-Op Soundness Witnesses
-- ============================================================================

private theorem mkUnaryProof {opType : String} {cop : CoreOp}
    (h : lowerVerifiedUnaryOp? opType = some cop) : VerifiedUnaryOpProof opType cop where
  lower_eq := h
  node_sound x outTy := lowerVerifiedUnaryOp_coreFp16Sem_sound opType cop x outTy h
  graph_sound target x y outTy env hOnnx hEnv :=
    lowerVerifiedUnaryOp_evalCoreFp16Outputs_sound target opType cop x y outTy env h hOnnx hEnv

private theorem mkBinaryProof {opType : String} {bop : ElemBinaryOp}
    (h : lowerVerifiedBinaryOp? opType = some bop) : VerifiedBinaryOpProof opType bop where
  lower_eq := h
  node_sound x z outTy := lowerVerifiedBinaryOp_coreFp16Sem_sound opType bop x z outTy h
  graph_sound target x z y aTy bTy outTy env hOnnx hShA hShB hEnv0 hEnv1 :=
    lowerVerifiedBinaryOp_evalCoreFp16Outputs_sound target opType bop x z y aTy bTy outTy env
      h hOnnx hShA hShB hEnv0 hEnv1

-- Explicit named per-op soundness witnesses (1-to-1 with `verifiedOnnxOps`, also checked by
-- `lean-guard legacy-ratchet`).
theorem verifiedOpProof_Abs        : VerifiedOpProof "Abs"        := .unary _ (mkUnaryProof rfl)
theorem verifiedOpProof_Add        : VerifiedOpProof "Add"        := .binary _ (mkBinaryProof rfl)
theorem verifiedOpProof_Div        : VerifiedOpProof "Div"        := .binary _ (mkBinaryProof rfl)
theorem verifiedOpProof_Erf        : VerifiedOpProof "Erf"        := .unary _ (mkUnaryProof rfl)
theorem verifiedOpProof_Exp        : VerifiedOpProof "Exp"        := .unary _ (mkUnaryProof rfl)
theorem verifiedOpProof_Log        : VerifiedOpProof "Log"        := .unary _ (mkUnaryProof rfl)
theorem verifiedOpProof_Max        : VerifiedOpProof "Max"        := .binary _ (mkBinaryProof rfl)
theorem verifiedOpProof_Min        : VerifiedOpProof "Min"        := .binary _ (mkBinaryProof rfl)
theorem verifiedOpProof_Mul        : VerifiedOpProof "Mul"        := .binary _ (mkBinaryProof rfl)
theorem verifiedOpProof_Neg        : VerifiedOpProof "Neg"        := .unary _ (mkUnaryProof rfl)
theorem verifiedOpProof_Reciprocal : VerifiedOpProof "Reciprocal" := .unary _ (mkUnaryProof rfl)
theorem verifiedOpProof_Relu       : VerifiedOpProof "Relu"       := .unary _ (mkUnaryProof rfl)
theorem verifiedOpProof_Sigmoid    : VerifiedOpProof "Sigmoid"    := .unary _ (mkUnaryProof rfl)
theorem verifiedOpProof_Sign       : VerifiedOpProof "Sign"       := .unary _ (mkUnaryProof rfl)
theorem verifiedOpProof_Silu       : VerifiedOpProof "Silu"       := .unary _ (mkUnaryProof rfl)
theorem verifiedOpProof_Softplus   : VerifiedOpProof "Softplus"   := .unary _ (mkUnaryProof rfl)
theorem verifiedOpProof_Sqrt       : VerifiedOpProof "Sqrt"       := .unary _ (mkUnaryProof rfl)
theorem verifiedOpProof_Sub        : VerifiedOpProof "Sub"        := .binary _ (mkBinaryProof rfl)
theorem verifiedOpProof_Swish      : VerifiedOpProof "Swish"      := .unary _ (mkUnaryProof rfl)
theorem verifiedOpProof_Tanh       : VerifiedOpProof "Tanh"       := .unary _ (mkUnaryProof rfl)

-- ============================================================================
-- 5. Registry Completeness, Disjointness, Rule-Table & Frozen-Spec Theorems
-- ============================================================================

/-- Every entry in `verifiedUnaryRules` parses to its declared `onnxOp`, lowers to its declared
    `coreOp`, and carries a kernel-checked `VerifiedUnaryOpProof`. -/
theorem verifiedUnaryRules_sound :
    ∀ r ∈ verifiedUnaryRules.toList,
      parseOnnxUnaryOp? r.opType = some r.onnxOp ∧
      lowerUnaryScalarOp r.onnxOp = r.coreOp ∧
      VerifiedUnaryOpProof r.opType r.coreOp := by
  intro r hr
  simp only [verifiedUnaryRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl, mkUnaryProof rfl⟩

/-- Every entry in `verifiedBinaryRules` parses to its declared `onnxOp`, lowers to its declared
    `binOp`, and carries a kernel-checked `VerifiedBinaryOpProof`. -/
theorem verifiedBinaryRules_sound :
    ∀ r ∈ verifiedBinaryRules.toList,
      parseOnnxBinaryOp? r.opType = some r.onnxOp ∧
      lowerBinaryScalarOp r.onnxOp = r.binOp ∧
      VerifiedBinaryOpProof r.opType r.binOp := by
  intro r hr
  simp only [verifiedBinaryRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl, mkBinaryProof rfl⟩

/-- EVERY op listed in `verifiedOnnxOps` has a verified lowering AND a kernel-checked bit-exact
    FP16 soundness proof. -/
theorem verifiedOnnxOps_all_sound : Vane.Spec.S_verifiedOnnxOps_all_sound := by
  intro opType hmem
  simp only [verifiedOnnxOps, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verifiedOpProof_Abs
  · exact verifiedOpProof_Add
  · exact verifiedOpProof_Div
  · exact verifiedOpProof_Erf
  · exact verifiedOpProof_Exp
  · exact verifiedOpProof_Log
  · exact verifiedOpProof_Max
  · exact verifiedOpProof_Min
  · exact verifiedOpProof_Mul
  · exact verifiedOpProof_Neg
  · exact verifiedOpProof_Reciprocal
  · exact verifiedOpProof_Relu
  · exact verifiedOpProof_Sigmoid
  · exact verifiedOpProof_Sign
  · exact verifiedOpProof_Silu
  · exact verifiedOpProof_Softplus
  · exact verifiedOpProof_Sqrt
  · exact verifiedOpProof_Sub
  · exact verifiedOpProof_Swish
  · exact verifiedOpProof_Tanh

/-- Every ONNX opType accepted by `lowerVerifiedUnaryOp?` is listed in `verifiedOnnxOps`. -/
theorem verifiedOnnxOps_complete_unary : Vane.Spec.S_verifiedOnnxOps_complete_unary := by
  intro opType cop h
  unfold lowerVerifiedUnaryOp? parseOnnxUnaryOp? at h
  split at h <;> simp_all [verifiedOnnxOps]

/-- Every ONNX opType accepted by `lowerVerifiedBinaryOp?` is listed in `verifiedOnnxOps`. -/
theorem verifiedOnnxOps_complete_binary : Vane.Spec.S_verifiedOnnxOps_complete_binary := by
  intro opType bop h
  unfold lowerVerifiedBinaryOp? parseOnnxBinaryOp? at h
  split at h <;> simp_all [verifiedOnnxOps]

/-- `verifiedOnnxOps` contains no duplicate opType names. -/
theorem verifiedOnnxOps_nodup : Vane.Spec.S_verifiedOnnxOps_nodup := by
  unfold S_verifiedOnnxOps_nodup
  decide

/-- The unary and binary verified lowering registries are strictly disjoint. -/
theorem verifiedOnnxOps_unary_binary_disjoint :
    Vane.Spec.S_verifiedOnnxOps_unary_binary_disjoint := by
  intro opType ⟨hu, hb⟩
  unfold lowerVerifiedUnaryOp? parseOnnxUnaryOp? at hu
  split at hu
  all_goals first | exact absurd hb (by decide) | cases hu

/-- Bundle witnessing all 11 frozen specifications in `Vane.Spec.FrozenVerifiedOp`. -/
theorem verifiedOp_frozen_bundle :
    S_lowerVerifiedUnaryOp_coreFp16Sem_sound ∧
    S_lowerVerifiedUnaryOpWithAttrs_coreFp16Sem_sound ∧
    S_lowerVerifiedBinaryOp_coreFp16Sem_sound ∧
    S_verifiedOnnxOps_all_sound ∧
    S_verifiedOnnxOps_complete_unary ∧
    S_verifiedOnnxOps_complete_binary ∧
    S_verifiedOnnxOps_nodup ∧
    S_verifiedOnnxOps_unary_binary_disjoint ∧
    S_evalOnnxScalarUnaryFp16_isSome ∧
    S_evalOnnxScalarBinaryFp16_isSome ∧
    S_evalOnnxTensor_nonvacuous :=
  ⟨lowerVerifiedUnaryOp_coreFp16Sem_sound,
   lowerVerifiedUnaryOpWithAttrs?_sound,
   lowerVerifiedBinaryOp_coreFp16Sem_sound,
   verifiedOnnxOps_all_sound,
   verifiedOnnxOps_complete_unary,
   verifiedOnnxOps_complete_binary,
   verifiedOnnxOps_nodup,
   verifiedOnnxOps_unary_binary_disjoint,
   evalOnnxScalarUnaryFp16_isSome,
   evalOnnxScalarBinaryFp16_isSome,
   evalOnnxTensor_nonvacuous⟩

end Vane.Proofs
