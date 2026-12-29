module

import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimExtendedBase
public import Vane.Proofs.E2E.SimExtendedHelpers.StateRel

public section

/-!
# Extended Ops Core (`Vane.Proofs.E2E.SimExtendedOps.Core`)

`LowerOnnxNodeExtResult` and the zero-node / static-table helpers, plus `Constant` and `Shape` simulation. Split from `Vane.Proofs.E2E.SimExtendedOps`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Proofs.ProofHelpers


-- ============================================================================
-- 1. Uniform Extended Node Simulation Result
-- ============================================================================

/-- Exact simulation postcondition for one `lowerOnnxNodeExtended` step. -/
@[expose] def LowerOnnxNodeExtResult (opset : Int) (st st' : LowerState)
    (nd : OnnxNode) (coreNds : List (IRNode CoreOp))
    (evalSt : OnnxEvalState) (envCore : Env CoreQuantScalar) : Prop :=
  ∃ (evalSt' : OnnxEvalState) (envCore' : Env CoreQuantScalar),
    evalOnnxNodeExtended opset evalSt nd = .ok evalSt' ∧
    evalNodes onnxCoreQuantSem envCore coreNds = some envCore' ∧
    LowerStateRel st' evalSt' envCore' ∧
    (AllNonNaNExt st evalSt →
      evalNodes coreFp16QuantSem envCore coreNds = some envCore' ∧
      AllNonNaNExt st' evalSt')


/-- Helper constructing a 0-CoreIR-node `LowerOnnxNodeExtResult` when only static tables change. -/
theorem lowerOnnxNodeExtResult_zero_nodes
    {opset : Int} {st st' : LowerState} {nd : OnnxNode}
    {evalSt evalSt' : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hEval : evalOnnxNodeExtended opset evalSt nd = .ok evalSt')
    (hRel' : LowerStateRel st' evalSt' envCore)
    (hNN : AllNonNaNExt st evalSt → AllNonNaNExt st' evalSt') :
    LowerOnnxNodeExtResult opset st st' nd [] evalSt envCore :=
  ⟨evalSt', envCore, hEval, rfl, hRel', fun h => ⟨rfl, hNN h⟩⟩


/-- Helper updating only `int64Inits` / `f32Inits` / `quantInits` (zero CoreIR nodes). -/
theorem lowerStateRel_update_static_tables
    {st : LowerState} {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hRel : LowerStateRel st evalSt envCore)
    (i64' : OnnxInt64InitMap) (f32' : OnnxF32InitMap) (q' : OnnxQuantInitMap) :
    LowerStateRel
      { st with int64Inits := i64', f32Inits := f32', quantInits := q' }
      { evalSt with int64Inits := i64', f32Inits := f32', quantInits := q' }
      envCore :=
  { fp16InitsEq := hRel.fp16InitsEq
    quantInitsEq := rfl
    int64InitsEq := rfl
    f32InitsEq := rfl
    deqRel := hRel.deqRel
    envDom := hRel.envDom
    mpValid := hRel.mpValid
    freshCore := hRel.freshCore
    staticValid := hRel.staticValid
    symValid := hRel.symValid
    fp16InitsMatch := hRel.fp16InitsMatch
    constSpecsMatch := hRel.constSpecsMatch }


/-- Helper adding a fresh static FP16 constant entry (with optional `fp16Inits` update) to `st` and `evalSt`. -/
theorem lowerStateRel_add_staticFp16
    {st : LowerState} {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hRel : LowerStateRel st evalSt envCore)
    {outName : String} {entry : OnnxStaticFp16Entry} {fp16Inits' : List OnnxInitSpec}
    (hFreshEnv : onnxValEnvLookup evalSt.env outName = none)
    (hFp16Match' : InitEnvMatch fp16Inits' ((outName, entry.toTensorVal) :: evalSt.env))
    (hFp16SymNe : ∀ nm sv, lookupSymView st.symViews nm = some sv →
      onnxFp16InitLookup fp16Inits' nm = none) :
    LowerStateRel
      { st with fp16Inits := fp16Inits', staticFp16 := (outName, entry) :: st.staticFp16 }
      { evalSt with fp16Inits := fp16Inits', env := (outName, entry.toTensorVal) :: evalSt.env }
      envCore ∧
    (AllNonNaNExt st evalSt →
      AllNonNaNExt
        { st with fp16Inits := fp16Inits', staticFp16 := (outName, entry) :: st.staticFp16 }
        { evalSt with fp16Inits := fp16Inits', env := (outName, entry.toTensorVal) :: evalSt.env }) := by
  have hNeMp : ∀ nm vid sh isC, lookupLowerMap st.mp nm = some (vid, sh, isC) → outName ≠ nm := by
    intro nm vid sh isC hLu hEq; subst hEq
    obtain ⟨_, tv, hO, _, _, _⟩ := hRel.mpValid outName vid sh isC hLu
    rw [hFreshEnv] at hO; cases hO
  have hNeSt : ∀ nm e, lookupStaticFp16 st.staticFp16 nm = some e → outName ≠ nm := by
    intro nm e hLu hEq; subst hEq
    have hO := hRel.staticValid outName e hLu
    rw [hFreshEnv] at hO; cases hO
  have hNeSv : ∀ nm sv, lookupSymView st.symViews nm = some sv → outName ≠ nm := by
    intro nm sv hLu hEq; subst hEq
    obtain ⟨tv, hO, _, _⟩ := hRel.symValid outName sv hLu
    rw [hFreshEnv] at hO; cases hO
  refine ⟨{
    fp16InitsEq := rfl
    quantInitsEq := hRel.quantInitsEq
    int64InitsEq := hRel.int64InitsEq
    f32InitsEq := hRel.f32InitsEq
    deqRel := hRel.deqRel
    envDom := fun nm => by
      by_cases hEq : outName = nm
      · subst hEq
        simp only [lookupStaticFp16, onnxValEnvLookup, beq_self_eq_true, ↓reduceIte,
          Option.isSome_some, Bool.or_true, Bool.true_or]
      · have hNe : (outName == nm) = false := beq_false_of_ne hEq
        simpa [lookupStaticFp16, onnxValEnvLookup, hNe] using hRel.envDom nm
    mpValid := fun nm vid sh isC hLu => by
      have hNe : (outName == nm) = false := beq_false_of_ne (hNeMp nm vid sh isC hLu)
      simpa [onnxValEnvLookup, hNe] using hRel.mpValid nm vid sh isC hLu
    freshCore := hRel.freshCore
    staticValid := fun nm e hLu => by
      unfold lookupStaticFp16 at hLu
      by_cases hEq : outName = nm
      · subst hEq
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hLu
        subst hLu; simp [onnxValEnvLookup]
      · have hNe : (outName == nm) = false := beq_false_of_ne hEq
        simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hLu
        simpa [onnxValEnvLookup, hNe] using hRel.staticValid nm e hLu
    symValid := fun nm sv hLu => by
      have hNe : (outName == nm) = false := beq_false_of_ne (hNeSv nm sv hLu)
      obtain ⟨tv, hO, hV, _⟩ := hRel.symValid nm sv hLu
      exact ⟨tv, by simpa [onnxValEnvLookup, hNe] using hO, hV, hFp16SymNe nm sv hLu⟩
    fp16InitsMatch := hFp16Match'
    constSpecsMatch := initEnvMatch_cons_fresh hRel.constSpecsMatch hFreshEnv
  }, fun hNN => ⟨fun nm vid sh hLu => by
      have hNe : (outName == nm) = false := beq_false_of_ne (hNeMp nm vid sh false hLu)
      simpa [onnxValEnvLookup, hNe] using hNN.1 nm vid sh hLu,
    fun nm sv hLu => by
      have hNe : (outName == nm) = false := beq_false_of_ne (hNeSv nm sv hLu)
      simpa [onnxValEnvLookup, hNe] using hNN.2 nm sv hLu⟩⟩


-- ============================================================================
-- 2. Compile-Time Ops: `Constant`, `Shape`, `Identity`, `Cast`, `ConstantOfShape`
-- ============================================================================

theorem lowerConstant_sim
    {opset : Int} {st st' : LowerState} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Constant")
    (hStep : lowerConstant opset st nd = .ok st')
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd [] evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerConstant at hStep
  obtain ⟨hIO, h1⟩ := except_ite_throw_any hStep
  obtain ⟨hAttrSz, h2⟩ := except_ite_throw_any h1
  have hOut1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hOutMem : nd.outputs[0]! ∈ nd.outputs.toList := by
    rw [array_toList_singleton hOut1]; simp
  have hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
    (isNameBoundInState_false_parts (hOutProps nd.outputs[0]! hOutMem).2).1
  dsimp only at h2
  have hScalarArm : ∀ (hNm : nd.attributes[0]!.name = "value_int" ∨
        nd.attributes[0]!.name = "value_ints" ∨
        nd.attributes[0]!.name = "value_float" ∨
        nd.attributes[0]!.name = "value_floats"),
      (do
        let stE ← evalOnnxConstant opset st.toEvalState nd
        pure { st with int64Inits := stE.int64Inits, f32Inits := stE.f32Inits }) = .ok st' →
      LowerOnnxNodeExtResult opset st st' nd [] evalSt envCore := by
    intro hNm hArm
    obtain ⟨stE, hEvC, hPure⟩ := except_bind_ok hArm
    cases hPure
    unfold evalOnnxConstant at hEvC
    simp only [hIO, hAttrSz, Bool.false_eq_true, ↓reduceIte] at hEvC
    have hLift : evalOnnxConstant opset evalSt nd =
        .ok { evalSt with int64Inits := stE.int64Inits, f32Inits := stE.f32Inits } := by
      unfold evalOnnxConstant
      simp only [hIO, hAttrSz, Bool.false_eq_true, ↓reduceIte]
      rcases hNm with hNm | hNm | hNm | hNm
      · simp only [hNm] at hEvC ⊢
        obtain ⟨h12, hE1⟩ := except_ite_prop_throw_any hEvC
        obtain ⟨hAT, hE2⟩ := except_ite_throw_any hE1
        cases hE2
        simp only [h12, hAT, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
          LowerState.toEvalState, hRel.int64InitsEq, hRel.f32InitsEq]
      · simp only [hNm] at hEvC ⊢
        obtain ⟨h12, hE1⟩ := except_ite_prop_throw_any hEvC
        obtain ⟨hAT, hE2⟩ := except_ite_throw_any hE1
        cases hE2
        simp only [h12, hAT, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
          LowerState.toEvalState, hRel.int64InitsEq, hRel.f32InitsEq]
      · simp only [hNm] at hEvC ⊢
        obtain ⟨h12, hE1⟩ := except_ite_prop_throw_any hEvC
        obtain ⟨hAT, hE2⟩ := except_ite_throw_any hE1
        cases hE2
        simp only [h12, hAT, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
          LowerState.toEvalState, hRel.int64InitsEq, hRel.f32InitsEq]
      · simp only [hNm] at hEvC ⊢
        obtain ⟨h12, hE1⟩ := except_ite_prop_throw_any hEvC
        obtain ⟨hAT, hE2⟩ := except_ite_throw_any hE1
        obtain ⟨hNE, hE3⟩ := except_ite_throw_any hE2
        cases hE3
        simp only [h12, hAT, hNE, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
          LowerState.toEvalState, hRel.int64InitsEq, hRel.f32InitsEq]
    have hEval : evalOnnxNodeExtended opset evalSt nd =
        .ok { evalSt with int64Inits := stE.int64Inits, f32Inits := stE.f32Inits } := by
      unfold evalOnnxNodeExtended
      simp only [bind, Except.bind, hDom, Bool.false_eq_true, ↓reduceIte,
        hFreshEval, hOp, hLift]
    exact lowerOnnxNodeExtResult_zero_nodes hEval
      (lowerStateRel_update_static_tables hRel stE.int64Inits stE.f32Inits st.quantInits |>
        fun h => by simpa [hRel.quantInitsEq] using h) id
  split at h2
  · -- "value"
    rename_i hValName
    obtain ⟨hOp9, h3⟩ := except_ite_prop_throw_any h2
    obtain ⟨hATy, h4⟩ := except_ite_throw_any h3
    cases hT : nd.attributes[0]!.t with
    | none => simp [hT] at h4
    | some t =>
      simp only [hT] at h4
      by_cases hF16 : (t.dataType == onnxFloat16) = true
      · simp only [hF16, ↓reduceIte] at h4
        obtain ⟨spec, hSpec, h5⟩ := except_bind_ok h4
        split at h5
        · rename_i hWSz
          cases h5
          let words := f16BytesToWords spec.fp16Bytes
          let entry : OnnxStaticFp16Entry := {
            name := nd.outputs[0]!, shape := spec.shape, words := words, wordsSize := hWSz
          }
          have hSpecName : spec.name = nd.outputs[0]! := by
            unfold parseOnnxInitSpec at hSpec
            obtain ⟨_, hP1⟩ := except_ite_throw_any hSpec
            obtain ⟨_, hP2⟩ := except_ite_throw_any hP1
            obtain ⟨_, hP3⟩ := except_ite_throw_any hP2
            obtain ⟨_, hP4⟩ := except_ite_throw_any hP3
            obtain ⟨_, hP5⟩ := except_ite_prop_throw_any hP4
            dsimp only at hP5
            split at hP5
            · cases hP5
            · split at hP5
              · split at hP5
                · cases hP5
                · simp only [bind, Except.bind, pure, Except.pure] at hP5
                  split at hP5 <;> (cases hP5; try rfl)
              · split at hP5
                · split at hP5
                  · cases hP5
                  · obtain ⟨_, _, hP6⟩ := except_bind_ok hP5
                    split at hP6 <;> (cases hP6; try rfl)
                · cases hP5
          have hEval : evalOnnxNodeExtended opset evalSt nd =
              .ok { evalSt with
                env := (nd.outputs[0]!, entry.toTensorVal) :: evalSt.env
                fp16Inits := spec :: evalSt.fp16Inits } := by
            unfold evalOnnxNodeExtended evalOnnxConstant
            simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
              hFreshEval, hOp, hIO, hAttrSz, hValName, hOp9, hATy, hT, hF16, hSpec]
            rfl
          have hFp16Match' : InitEnvMatch (spec :: st.fp16Inits)
              ((nd.outputs[0]!, entry.toTensorVal) :: evalSt.env) := by
            intro nm sp hLu
            unfold lookupOnnxInitSpec at hLu
            by_cases hEq : spec.name = nm
            · subst hEq
              simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hLu
              subst hLu
              simp only [onnxValEnvLookup, hSpecName, beq_self_eq_true, ↓reduceIte]
              rfl
            · have hNe : (spec.name == nm) = false := beq_false_of_ne hEq
              simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hLu
              exact initEnvMatch_cons_fresh hRel.fp16InitsMatch hFreshEnv nm sp hLu
          have hSymNoInit : ∀ nm sv, lookupSymView st.symViews nm = some sv →
              onnxFp16InitLookup (spec :: st.fp16Inits) nm = none := by
            intro nm sv hSv
            obtain ⟨_, hO, _, hNoI⟩ := hRel.symValid nm sv hSv
            have hNe : spec.name ≠ nm := by
              intro hEq; rw [hSpecName] at hEq; subst hEq; rw [hFreshEnv] at hO; cases hO
            simpa [onnxFp16InitLookup, beq_false_of_ne hNe] using hNoI
          obtain ⟨hRel', hNN'⟩ :=
            lowerStateRel_add_staticFp16 hRel hFreshEnv hFp16Match' hSymNoInit
          rw [← hRel.fp16InitsEq] at hEval
          exact lowerOnnxNodeExtResult_zero_nodes hEval hRel' hNN'
        · cases h5
      · have hF16F : (t.dataType == onnxFloat16) = false := Bool.eq_false_iff.mpr hF16
        simp only [hF16F, Bool.false_eq_true, ↓reduceIte] at h4
        by_cases hI64 : (t.dataType == onnxInt64) = true
        · simp only [hI64, ↓reduceIte] at h4
          obtain ⟨spec, hSpec, h5⟩ := except_bind_ok h4; cases h5
          have hEval : evalOnnxNodeExtended opset evalSt nd =
              .ok { evalSt with int64Inits := (nd.outputs[0]!, spec) :: evalSt.int64Inits } := by
            unfold evalOnnxNodeExtended evalOnnxConstant
            simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
              hFreshEval, hOp, hIO, hAttrSz, hValName, hOp9, hATy, hT, hF16F, hI64, hSpec]
          rw [← hRel.int64InitsEq] at hEval
          exact lowerOnnxNodeExtResult_zero_nodes hEval
            (lowerStateRel_update_static_tables hRel ((nd.outputs[0]!, spec) :: st.int64Inits) st.f32Inits st.quantInits |>
              fun h => by simpa [hRel.f32InitsEq, hRel.quantInitsEq] using h) id
        · have hI64F : (t.dataType == onnxInt64) = false := Bool.eq_false_iff.mpr hI64
          simp only [hI64F, Bool.false_eq_true, ↓reduceIte] at h4
          by_cases hF32 : (t.dataType == onnxFloat32) = true
          · simp only [hF32, ↓reduceIte] at h4
            obtain ⟨spec, hSpec, h5⟩ := except_bind_ok h4; cases h5
            have hEval : evalOnnxNodeExtended opset evalSt nd =
                .ok { evalSt with f32Inits := (nd.outputs[0]!, spec) :: evalSt.f32Inits } := by
              unfold evalOnnxNodeExtended evalOnnxConstant
              simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
                hFreshEval, hOp, hIO, hAttrSz, hValName, hOp9, hATy, hT, hF16F, hI64F, hF32, hSpec]
            rw [← hRel.f32InitsEq] at hEval
            exact lowerOnnxNodeExtResult_zero_nodes hEval
              (lowerStateRel_update_static_tables hRel st.int64Inits ((nd.outputs[0]!, spec) :: st.f32Inits) st.quantInits |>
                fun h => by simpa [hRel.int64InitsEq, hRel.quantInitsEq] using h) id
          · have hF32F : (t.dataType == onnxFloat32) = false := Bool.eq_false_iff.mpr hF32
            simp only [hF32F, Bool.false_eq_true, ↓reduceIte] at h4
            by_cases hQ : isOnnxQuantDataType t.dataType = true
            · simp only [hQ, ↓reduceIte] at h4
              obtain ⟨spec, hSpec, h5⟩ := except_bind_ok h4; cases h5
              have hEval : evalOnnxNodeExtended opset evalSt nd =
                  .ok { evalSt with quantInits := (nd.outputs[0]!, spec) :: evalSt.quantInits } := by
                unfold evalOnnxNodeExtended evalOnnxConstant
                simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
                  hFreshEval, hOp, hIO, hAttrSz, hValName, hOp9, hATy, hT, hF16F, hI64F, hF32F, hQ, hSpec]
              rw [← hRel.quantInitsEq] at hEval
              exact lowerOnnxNodeExtResult_zero_nodes hEval
                (lowerStateRel_update_static_tables hRel st.int64Inits st.f32Inits ((nd.outputs[0]!, spec) :: st.quantInits) |>
                  fun h => by simpa [hRel.int64InitsEq, hRel.f32InitsEq] using h) id
            · have hQF : isOnnxQuantDataType t.dataType = false := Bool.eq_false_iff.mpr hQ
              simp only [hQF, Bool.false_eq_true, ↓reduceIte] at h4; cases h4
  · rename_i hNm; exact hScalarArm (Or.inl hNm) h2
  · rename_i hNm; exact hScalarArm (Or.inr (Or.inl hNm)) h2
  · rename_i hNm; exact hScalarArm (Or.inr (Or.inr (Or.inl hNm))) h2
  · rename_i hNm; exact hScalarArm (Or.inr (Or.inr (Or.inr hNm))) h2
  · cases h2


theorem lowerShape_sim
    {opset : Int} {st st' : LowerState} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Shape")
    (hStep : lowerShape opset st nd = .ok st')
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd [] evalSt envCore := by
  obtain ⟨hFreshEval, _⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerShape at hStep
  obtain ⟨hIO, h1⟩ := except_ite_throw_any hStep
  obtain ⟨attrs, hAttrs, h2⟩ := except_bind_ok h1
  cases hSh : lookupShapeInLowerState st nd.inputs[0]! with
  | none => simp [hSh] at h2
  | some inShape =>
    simp only [hSh] at h2; cases h2
    have hShEval : lookupShapeInState evalSt nd.inputs[0]! = some inShape := by
      rw [← hRel.lookupShape_eq]; exact hSh
    let r : Int := (inShape.length : Int)
    let sRaw := attrs.start?.getD 0
    let sNorm := if sRaw < 0 then sRaw + r else sRaw
    let startIdx := (clampSliceBound sNorm r).toNat
    let eRaw := attrs.end?.getD r
    let eNorm := if eRaw < 0 then eRaw + r else eRaw
    let endIdx := (clampSliceBound eNorm r).toNat
    let sliced : List Nat :=
      if endIdx <= startIdx then []
      else (inShape.drop startIdx).take (endIdx - startIdx)
    let vals : Array Int := (sliced.map Int.ofNat).toArray
    let spec : OnnxInt64InitSpec := {
      name := nd.outputs[0]!, shape := [vals.size], values := vals,
      valuesSize := by simp [shapeProd]
    }
    have hEval : evalOnnxNodeExtended opset evalSt nd =
        .ok { evalSt with int64Inits := (nd.outputs[0]!, spec) :: evalSt.int64Inits } := by
      unfold evalOnnxNodeExtended evalOnnxShape
      simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
        hFreshEval, hOp, hIO, hAttrs, hShEval]
      rfl
    rw [← hRel.int64InitsEq] at hEval
    have hRel' := lowerStateRel_update_static_tables hRel ((nd.outputs[0]!, spec) :: st.int64Inits) st.f32Inits st.quantInits
    conv at hRel' => arg 2; rw [hRel.f32InitsEq, hRel.quantInitsEq]
    exact lowerOnnxNodeExtResult_zero_nodes hEval hRel' id

end Vane.Proofs.E2E
