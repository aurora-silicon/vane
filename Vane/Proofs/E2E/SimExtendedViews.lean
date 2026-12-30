module

public import Vane.Proofs.E2E.SimExtendedViews.BaseBridge
public import Vane.Proofs.E2E.SimExtendedViews.Helpers
public import Vane.Proofs.E2E.SimExtendedViews.ReshapeTranspose
public import Vane.Proofs.E2E.SimExtendedViews.UnsqueezeSqueeze
import Vane.Proofs.E2E.SimExtendedBase
import Vane.Proofs.E2E.SimExtendedBase.LiftFinal
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimExtendedRuntime.State

public section

/-!
# Extended ONNX View Ops & Legacy Bridge Simulation (`Vane.Proofs.E2E.SimExtendedViews`)

Proves 0-ULP simulation against `evalOnnxNodeExtended` for the extended view ops. `Split` and `Slice` are kept here; the base bridge, shared helpers, `Reshape`/`Transpose`, and `Unsqueeze`/`Squeeze` live in the `SimExtendedViews.BaseBridge`, `SimExtendedViews.Helpers`, `SimExtendedViews.ReshapeTranspose`, and `SimExtendedViews.UnsqueezeSqueeze` submodules, publicly re-exported above.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Proofs.ProofHelpers


-- ============================================================================
-- 7. `lowerSplitExtended_sim` & `lowerSliceExtended_sim`
-- ============================================================================

private theorem bindPackedSplitSymViews_sim
    {baseVid nextVid s k h dh : Nat} {baseSh : List Nat} {batchFirst swapSH : Bool}
    {envCore : Env CoreQuantScalar} {tvIn : TensorVal UInt16}
    (hValid : SymViewValid (.packedPermuted baseVid baseSh s k h dh batchFirst swapSH) tvIn nextVid envCore) :
    ∀ (names : List String) (sizes : List Nat) (offset : Nat)
      (stCur : LowerState) (evalCur : OnnxEvalState) (symViews' : OnnxSymViewMap),
      stCur.nextVid = nextVid →
      LowerStateRel stCur evalCur envCore →
      (∀ nm ∈ names, nm.isEmpty = false ∧ isNameBoundInState evalCur nm = false) →
      names.Nodup →
      offset + sizes.sum ≤ k →
      bindPackedSplitSymViews baseVid baseSh s k h dh swapSH offset stCur.symViews names sizes = .ok symViews' →
      ∃ env' : OnnxValEnv,
        evalOnnxSplitOutputsExtendedAux tvIn (if batchFirst then 1 else 0) offset evalCur.env names sizes = .ok env' ∧
        LowerStateRel { stCur with symViews := symViews' } { evalCur with env := env' } envCore ∧
        (AllNonNaNExt stCur evalCur →
          (∀ idx, isF16NaN (tvIn.data idx) = false) →
          AllNonNaNExt { stCur with symViews := symViews' } { evalCur with env := env' }) := by
  intro names
  induction names with
  | nil =>
    intro sizes offset stCur evalCur symViews' _ hRelCur _ _ _ hBind
    cases sizes with
    | nil => cases hBind; exact ⟨evalCur.env, rfl, hRelCur, fun hNN _ => hNN⟩
    | cons _ _ => cases hBind
  | cons nm rest ih =>
    intro sizes offset stCur evalCur symViews' hNvEq hRelCur hFresh hNodup hSum hBind
    cases sizes with
    | nil => cases hBind
    | cons sz restSz =>
      unfold bindPackedSplitSymViews at hBind
      by_cases hSz1 : (sz != 1) = true
      · simp only [hSz1, ↓reduceIte] at hBind; cases hBind
      · have hSzF := Bool.eq_false_iff.mpr hSz1
        simp only [hSzF, Bool.false_eq_true, ↓reduceIte] at hBind
        have hSzEq : sz = 1 := by simpa [bne_eq_false_iff_eq] using hSzF
        subst hSzEq
        have hOffLt : offset < k := by simp only [List.sum_cons] at hSum; omega
        have hValidCur : SymViewValid (.packedPermuted baseVid baseSh s k h dh batchFirst swapSH) tvIn stCur.nextVid envCore :=
          hNvEq.symm ▸ hValid
        obtain ⟨tvSl, hEvSl, hValidSl, hSlNN⟩ := evalSlice_packedPermuted_valid hValidCur hOffLt
        have hNmProp := hFresh nm List.mem_cons_self
        have hNmParts := isNameBoundInState_false_parts hNmProp.2
        have hRelNext := lowerStateRel_add_symView hRelCur hNmParts.1 hValidSl
        obtain ⟨hNotMem, hRestNodup⟩ := List.nodup_cons.mp hNodup
        have hFreshRest : ∀ nm' ∈ rest, nm'.isEmpty = false ∧
            isNameBoundInState { evalCur with env := (nm, tvSl) :: evalCur.env } nm' = false := by
          intro nm' hMem
          have hP := hFresh nm' (List.mem_cons_of_mem _ hMem)
          refine ⟨hP.1, ?_⟩
          have hNe : (nm == nm') = false := beq_false_of_ne (fun hEq => hNotMem (hEq ▸ hMem))
          have hOld := hP.2
          unfold isNameBoundInState at hOld ⊢
          dsimp only
          unfold onnxValEnvLookup; simp only [hNe, Bool.false_eq_true, ↓reduceIte]; exact hOld
        have hSumRest : (offset + 1) + restSz.sum ≤ k := by simp only [List.sum_cons] at hSum; omega
        obtain ⟨env', hEvRest, hRelEnd, hNNEnd⟩ :=
          ih restSz (offset + 1) { stCur with symViews := (nm, .packedSliced baseVid baseSh s k h dh offset swapSH) :: stCur.symViews }
            { evalCur with env := (nm, tvSl) :: evalCur.env } symViews' hNvEq hRelNext hFreshRest hRestNodup hSumRest hBind
        refine ⟨env', ?_, hRelEnd, fun hNN hTvNN => hNNEnd (allNonNaNExt_add_symView hRelCur hNmParts.1 hNN (hSlNN hTvNN)) hTvNN⟩
        unfold evalOnnxSplitOutputsExtendedAux
        dsimp only
        have hRk5 : tvIn.shape.length = 5 := by
          rw [hValid.1]; cases batchFirst <;> cases swapSH <;> rfl
        rw [hRk5, hEvSl]; exact hEvRest


theorem lowerSplitExtended_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Split")
    (hStep : lowerSplitExtended opset st nd = .ok (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  have hNodup := (checkOutputsFresh_nodup [] nd.outputs.toList hFresh).1
  unfold lowerSplitExtended at hStep
  by_cases hIn1 : nd.inputs.size >= 1
  · simp only [hIn1, ↓reduceIte] at hStep
    cases hSv : lookupSymView st.symViews nd.inputs[0]! with
    | some sv =>
      simp only [hSv] at hStep
      obtain ⟨hOp13, h1⟩ := except_ite_prop_throw_any hStep
      obtain ⟨hIO, h2⟩ := except_ite_throw_any h1
      obtain ⟨hOuts, h3⟩ := except_ite_throw_any h2
      obtain ⟨attrs, hAttrs, h4⟩ := except_bind_ok h3
      obtain ⟨tvSv, hOnnxSv, hSvValid, _⟩ := hRel.symValid nd.inputs[0]! sv hSv
      cases sv with
      | packedPermuted baseVid baseSh s k h dh batchFirst swapSH =>
        dsimp only at h4
        obtain ⟨hAxEqB, h5⟩ := except_ite_throw_any h4
        have hSplitSplit : ∃ (splitVals? : Option (Array Int)) (sizes : List Nat) (symViews' : OnnxSymViewMap),
            (if (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = true then
              match onnxInt64EnvLookup evalSt.int64Inits nd.inputs[1]! with
              | some splitSpec =>
                if (splitSpec.shape.length != 1) = true then
                  throw s!"evalOnnxNode: Split split tensor '{nd.inputs[1]!}' must be 1D, got shape {splitSpec.shape}"
                else pure (some splitSpec.values)
              | none => throw s!"evalOnnxNode: Split split input '{nd.inputs[1]!}' must be a static INT64 tensor"
            else pure none) = Except.ok splitVals? ∧
            resolveOnnxSplitSizes opset k nd.outputs.size attrs.numOutputs? splitVals? = .ok sizes ∧
            bindPackedSplitSymViews baseVid baseSh s k h dh swapSH 0 st.symViews nd.outputs.toList sizes = .ok symViews' ∧
            st' = { st with symViews := symViews' } ∧ nds = [] := by
          by_cases h2In : (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = true
          · simp only [h2In, ↓reduceIte] at h5 ⊢
            cases hSp : onnxInt64EnvLookup st.int64Inits nd.inputs[1]! with
            | none => simp [hSp, throw, MonadExcept.throw, bind, Except.bind] at h5
            | some sp =>
              simp only [hSp] at h5
              obtain ⟨h1D, h5b⟩ := except_ite_throw_any h5
              simp only [bind, Except.bind, pure, Except.pure] at h5b
              obtain ⟨sizes, hSizes, h7⟩ := except_bind_ok h5b
              obtain ⟨symViews', hBind, hPure⟩ := except_bind_ok h7
              cases hPure
              refine ⟨some sp.values, sizes, symViews', ?_, hSizes, hBind, rfl, rfl⟩
              rw [← hRel.int64InitsEq, hSp]; simp only [h1D, Bool.false_eq_true, ↓reduceIte]; rfl
          · have h2F := Bool.eq_false_iff.mpr h2In
            simp only [h2F, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h5 ⊢
            obtain ⟨sizes, hSizes, h7⟩ := except_bind_ok h5
            obtain ⟨symViews', hBind, hPure⟩ := except_bind_ok h7
            cases hPure
            exact ⟨none, sizes, symViews', rfl, hSizes, hBind, rfl, rfl⟩
        obtain ⟨splitVals?, sizes, symViews', hSplitVSpec, hSizes, hBind, rfl, rfl⟩ := hSplitSplit
        have hTvSh := hSvValid.1
        have hRk5 : tvSv.shape.length = 5 := by rw [hTvSh]; cases batchFirst <;> cases swapSH <;> rfl
        have hAxEq : (if attrs.axis < 0 then attrs.axis + (5 : Int) else attrs.axis) =
            (if batchFirst then (1 : Int) else (0 : Int)) := by
          cases batchFirst <;> simpa [bne_eq_false_iff_eq] using hAxEqB
        have hAxBnd : ((if attrs.axis < 0 then attrs.axis + (tvSv.shape.length : Int) else attrs.axis) < 0 ||
            (if attrs.axis < 0 then attrs.axis + (tvSv.shape.length : Int) else attrs.axis) >= (tvSv.shape.length : Int)) = false := by
          rw [hRk5]
          change ((if attrs.axis < 0 then attrs.axis + (5 : Int) else attrs.axis) < 0 ||
              (if attrs.axis < 0 then attrs.axis + (5 : Int) else attrs.axis) >= (5 : Int)) = false
          rw [hAxEq]; cases batchFirst <;> decide
        have hAxNat : (if attrs.axis < 0 then attrs.axis + (tvSv.shape.length : Int) else attrs.axis).toNat =
            if batchFirst then 1 else 0 := by
          rw [hRk5]
          change (if attrs.axis < 0 then attrs.axis + (5 : Int) else attrs.axis).toNat = if batchFirst then 1 else 0
          rw [hAxEq]; cases batchFirst <;> rfl
        have hDimK : tvSv.shape.getD (if batchFirst then 1 else 0) 0 = k := by
          rw [hTvSh]; cases batchFirst <;> cases swapSH <;> rfl
        have hSumLe : 0 + sizes.sum ≤ k := by
          have hSum := resolveOnnxSplitSizes_sum hSizes; omega
        obtain ⟨env', hEvAux, hRelEnd, hNNEnd⟩ :=
          bindPackedSplitSymViews_sim hSvValid nd.outputs.toList sizes 0 st evalSt symViews' rfl
            hRel hOutProps hNodup hSumLe hBind
        have hPosSv : tvSv.shape.all (· > 0) = true := by
          rcases hSvValid with ⟨_, hs, hk, hh, hdh, _⟩
          rw [hTvSh]; cases batchFirst <;> cases swapSH <;> simp [OnnxSymView.shape, hs, hk, hh, hdh]
        have hEvExt : evalOnnxNodeExtended opset evalSt nd = .ok { evalSt with env := env' } := by
          have hAxNat' : (if attrs.axis < 0 then attrs.axis + ((5 : Nat) : Int) else attrs.axis).toNat =
              if batchFirst then 1 else 0 := by rw [← hRk5]; exact hAxNat
          have hAxBnd' : ((if attrs.axis < 0 then attrs.axis + ((5 : Nat) : Int) else attrs.axis) < 0 ||
              (if attrs.axis < 0 then attrs.axis + ((5 : Nat) : Int) else attrs.axis) >= ((5 : Nat) : Int)) = false := by
            rw [← hRk5]; exact hAxBnd
          unfold evalOnnxNodeExtended evalOnnxSplitExtended
          simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
            hFreshEval, hOp, hOp13, hIO, hOuts, hAttrs, hOnnxSv, hRk5,
            hPosSv, Bool.not_true, show (5 == 0 || false) = false from rfl, hAxBnd']
          by_cases h2In : (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = true
          · simp only [h2In, ↓reduceIte] at hSplitVSpec ⊢
            cases hSp : onnxInt64EnvLookup evalSt.int64Inits nd.inputs[1]! with
            | none => simp [hSp] at hSplitVSpec
            | some sp =>
              simp only [hSp] at hSplitVSpec ⊢
              split at hSplitVSpec
              · cases hSplitVSpec
              · rename_i h1D; cases hSplitVSpec
                have h1DF := Bool.eq_false_iff.mpr h1D
                simp only [h1DF, Bool.false_eq_true, ↓reduceIte, hAxNat', hDimK, hSizes, hEvAux]
          · have h2F := Bool.eq_false_iff.mpr h2In
            simp only [h2F, Bool.false_eq_true, ↓reduceIte] at hSplitVSpec ⊢
            cases hSplitVSpec
            simp only [hAxNat', hDimK, hSizes, hEvAux]
        refine ⟨_, envCore, hEvExt, rfl, hRelEnd, fun hNN => ⟨rfl, ?_⟩⟩
        obtain ⟨tv0, hO0, hNN0⟩ := hNN.2 nd.inputs[0]! _ hSv
        have hEq : tv0 = tvSv := Option.some.inj (hO0.symm.trans hOnnxSv); subst hEq
        exact hNNEnd hNN hNN0
      | packedReshape _ _ _ _ _ _ => cases h4
      | packedSliced _ _ _ _ _ _ _ _ => cases h4
      | flatView _ _ _ => cases h4
    | none =>
      simp only [hSv] at hStep
      obtain ⟨⟨nv1, mp1, nds1⟩, hSp, hPure⟩ := except_bind_ok hStep
      cases hPure
      have hDisjI := checkOutputsDisjointFromInt64_of_fresh st.int64Inits nd.outputs.toList
        (fun nm hm => by rw [hRel.int64InitsEq, (isNameBoundInState_false_parts (hOutProps nm hm).2).2.1]; rfl)
      have hDisjQ := checkOutputsDisjointFromQuant_of_fresh st.quantInits nd.outputs.toList
        (fun nm hm => by rw [hRel.quantInitsEq, (isNameBoundInState_false_parts (hOutProps nm hm).2).2.2.1]; rfl)
      have hDisjD := checkOutputsDisjointFromDeqLower_of_fresh st.deqMp nd.outputs.toList
        (fun nm hm => by
          have := (isNameBoundInState_false_parts (hOutProps nm hm).2).2.2.2.2
          have hE := hRel.deqRel.1 nm; rw [this] at hE; exact hE)
      have hLegStep : lowerOnnxNode opset [] st.int64Inits st.quantInits st.nextVid st.mp st.deqMp nd =
          .ok (nv1, mp1, st.int64Inits, st.deqMp, nds1) := by
        unfold lowerOnnxNode
        simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
          hDisjI, hDisjQ, hDisjD, hOp, hSp]
      exact liftBaseStep_sim hRel hFresh (fun _ _ hm => by cases hm) hLegStep (fun hEvSub => by
        have hExt : OnnxNodeEnvExtends [] evalSt.fp16Inits (restrictOnnxValEnv st.mp evalSt.env) evalSt.env nd.outputs.toList := by
          unfold OnnxNodeEnvExtends
          exact ⟨(fun _ _ h => by cases h),
          (fun nm tv h => by rw [onnxValEnvLookup_restrictOnnxValEnv] at h; split at h <;> first | exact h | cases h),
            (fun nm hm => by rw [(isNameBoundInState_false_parts (hOutProps nm hm).2).1]; rfl)⟩
        obtain ⟨added, hSubEq, hMem, hEvFull⟩ := evalOnnxNode_env_lift hExt hEvSub
        refine ⟨added, hSubEq, hMem, ?_⟩
        rw [hRel.quantInitsEq, hRel.int64InitsEq] at hEvFull
        unfold evalOnnxNode at hEvFull
        obtain ⟨_, ha1⟩ := except_ite_throw_any hEvFull
        obtain ⟨_, _, ha2⟩ := except_bind_ok ha1
        obtain ⟨_, _, ha3⟩ := except_bind_ok ha2
        obtain ⟨_, _, ha4⟩ := except_bind_ok ha3
        simp only [hOp] at ha4
        obtain ⟨envSp, hSpE, hP⟩ := except_bind_ok ha4
        cases hP
        unfold evalOnnxNodeExtended
        simp only [bind, Except.bind, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hOp]
        rw [evalOnnxSplit_implies_extended hSpE, hRel.int64InitsEq])
  · simp only [hIn1, ↓reduceIte] at hStep; cases hStep


theorem lowerSliceExtended_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hNotI64 : (decide (nd.inputs.size ≥ 1) && (onnxInt64EnvLookup st.int64Inits nd.inputs[0]!).isSome) = false)
    (hOp : nd.opType = "Slice")
    (hStep : lowerSliceExtended opset st nd = .ok (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  have hNotI640 : (decide (nd.inputs.size ≥ 1) && (onnxInt64EnvLookup evalSt.int64Inits nd.inputs[0]!).isSome) = false := by
    rw [← hRel.int64InitsEq]; exact hNotI64
  unfold lowerSliceExtended at hStep
  by_cases hIn1 : nd.inputs.size >= 1
  · simp only [hIn1, ↓reduceIte] at hStep
    cases hSv : lookupSymView st.symViews nd.inputs[0]! with
    | some sv =>
      simp only [hSv] at hStep
      obtain ⟨hOp10, h1⟩ := except_ite_prop_throw_any hStep
      obtain ⟨hIO, h2⟩ := except_ite_throw_any h1
      obtain ⟨hAttr, h3⟩ := except_ite_throw_any h2
      obtain ⟨starts, hStarts, h4⟩ := except_bind_ok h3
      obtain ⟨ends, hEnds, h5⟩ := except_bind_ok h4
      obtain ⟨hSE, h6⟩ := except_ite_throw_any h5
      have hOut1 : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
      have hOutProp := hOutProps nd.outputs[0]! (array_toList_get0_mem hOut1)
      have hOutParts := isNameBoundInState_false_parts hOutProp.2
      obtain ⟨tvSv, hOnnxSv, hSvValid, _⟩ := hRel.symValid nd.inputs[0]! sv hSv
      -- Factor out the axes/steps continuation so both `if` branches share one clean proof
      have hExtractAxStp : ∃ (axes steps : Array Int),
          (if (nd.inputs.size >= 4 && !nd.inputs[3]!.isEmpty) = true then
            lookupOnnxSliceInt64Param "axes" evalSt.int64Inits nd.inputs[3]! >>= fun a =>
              if (a.size != starts.size) = true then
                throw s!"evalOnnxNode: Slice axes length {a.size} != starts length {starts.size}"
              else pure a
          else pure ((List.range starts.size).map Int.ofNat).toArray) = Except.ok axes ∧
          (if (nd.inputs.size >= 5 && !nd.inputs[4]!.isEmpty) = true then
            lookupOnnxSliceInt64Param "steps" evalSt.int64Inits nd.inputs[4]! >>= fun s =>
              if (s.size != starts.size) = true then
                throw s!"evalOnnxNode: Slice steps length {s.size} != starts length {starts.size}"
              else pure s
          else pure (Array.replicate starts.size (1 : Int))) = Except.ok steps ∧
          (do
            let (beg, en, stp) ←
              applyOnnxSliceSpecs sv.shape (Array.replicate 5 0) sv.shape.toArray (Array.replicate 5 1) []
                axes.toList starts.toList ends.toList steps.toList
            if !validSliceParams sv.shape beg en stp then
              throw s!"lowerOnnxToCore: rank-5 Slice invalid bounds for {sv.shape}"
            match sv with
            | .packedPermuted baseVid baseSh s k h dh batchFirst swapSH =>
              let kAx := if batchFirst then 1 else 0
              let sel := beg.getD kAx 0
              let expectedBeg := (Array.replicate 5 0).set! kAx sel
              let expectedEn := sv.shape.toArray.set! kAx (sel + 1)
              if beg == expectedBeg && en == expectedEn && stp == Array.replicate 5 1 then
                pure ({ st with symViews := (nd.outputs[0]!, .packedSliced baseVid baseSh s k h dh sel swapSH) :: st.symViews }, [])
              else
                throw s!"lowerOnnxToCore: rank-5 Slice must select a single slice along axis {kAx}"
            | _ =>
              throw s!"lowerOnnxToCore: unsupported rank-5 Slice on symbolic view '{nd.inputs[0]!}'") = Except.ok (st', nds) := by
        have hStepCont : ∀ (axes : Array Int),
            (if (nd.inputs.size >= 5 && !nd.inputs[4]!.isEmpty) = true then
              lookupOnnxSliceInt64Param "steps" st.int64Inits nd.inputs[4]! >>= fun s =>
                if (s.size != starts.size) = true then
                  throw "lowerOnnxToCore: Slice steps length mismatch" >>= fun (_ : PUnit) =>
                    pure s >>= fun steps => (do
                      let (beg, en, stp) ← applyOnnxSliceSpecs sv.shape (Array.replicate 5 0) sv.shape.toArray (Array.replicate 5 1) []
                        axes.toList starts.toList ends.toList steps.toList
                      if !validSliceParams sv.shape beg en stp then
                        throw s!"lowerOnnxToCore: rank-5 Slice invalid bounds for {sv.shape}"
                      match sv with
                      | .packedPermuted baseVid baseSh s k h dh batchFirst swapSH =>
                        let kAx := if batchFirst then 1 else 0
                        let sel := beg.getD kAx 0
                        let expectedBeg := (Array.replicate 5 0).set! kAx sel
                        let expectedEn := sv.shape.toArray.set! kAx (sel + 1)
                        if beg == expectedBeg && en == expectedEn && stp == Array.replicate 5 1 then
                          pure ({ st with symViews := (nd.outputs[0]!, .packedSliced baseVid baseSh s k h dh sel swapSH) :: st.symViews }, [])
                        else
                          throw s!"lowerOnnxToCore: rank-5 Slice must select a single slice along axis {kAx}"
                      | _ => throw s!"lowerOnnxToCore: unsupported rank-5 Slice on symbolic view '{nd.inputs[0]!}'")
                else (do
                  let (beg, en, stp) ← applyOnnxSliceSpecs sv.shape (Array.replicate 5 0) sv.shape.toArray (Array.replicate 5 1) []
                    axes.toList starts.toList ends.toList s.toList
                  if !validSliceParams sv.shape beg en stp then
                    throw s!"lowerOnnxToCore: rank-5 Slice invalid bounds for {sv.shape}"
                  match sv with
                  | .packedPermuted baseVid baseSh s k h dh batchFirst swapSH =>
                    let kAx := if batchFirst then 1 else 0
                    let sel := beg.getD kAx 0
                    let expectedBeg := (Array.replicate 5 0).set! kAx sel
                    let expectedEn := sv.shape.toArray.set! kAx (sel + 1)
                    if beg == expectedBeg && en == expectedEn && stp == Array.replicate 5 1 then
                      pure ({ st with symViews := (nd.outputs[0]!, .packedSliced baseVid baseSh s k h dh sel swapSH) :: st.symViews }, [])
                    else
                      throw s!"lowerOnnxToCore: rank-5 Slice must select a single slice along axis {kAx}"
                  | _ => throw s!"lowerOnnxToCore: unsupported rank-5 Slice on symbolic view '{nd.inputs[0]!}'")
            else (do
              let steps := Array.replicate starts.size (1 : Int)
              let (beg, en, stp) ← applyOnnxSliceSpecs sv.shape (Array.replicate 5 0) sv.shape.toArray (Array.replicate 5 1) []
                axes.toList starts.toList ends.toList steps.toList
              if !validSliceParams sv.shape beg en stp then
                throw s!"lowerOnnxToCore: rank-5 Slice invalid bounds for {sv.shape}"
              match sv with
              | .packedPermuted baseVid baseSh s k h dh batchFirst swapSH =>
                let kAx := if batchFirst then 1 else 0
                let sel := beg.getD kAx 0
                let expectedBeg := (Array.replicate 5 0).set! kAx sel
                let expectedEn := sv.shape.toArray.set! kAx (sel + 1)
                if beg == expectedBeg && en == expectedEn && stp == Array.replicate 5 1 then
                  pure ({ st with symViews := (nd.outputs[0]!, .packedSliced baseVid baseSh s k h dh sel swapSH) :: st.symViews }, [])
                else
                  throw s!"lowerOnnxToCore: rank-5 Slice must select a single slice along axis {kAx}"
              | _ => throw s!"lowerOnnxToCore: unsupported rank-5 Slice on symbolic view '{nd.inputs[0]!}'")) = Except.ok (st', nds) →
            ∃ steps,
              (if (nd.inputs.size >= 5 && !nd.inputs[4]!.isEmpty) = true then
                lookupOnnxSliceInt64Param "steps" evalSt.int64Inits nd.inputs[4]! >>= fun s =>
                  if (s.size != starts.size) = true then
                    throw s!"evalOnnxNode: Slice steps length {s.size} != starts length {starts.size}"
                  else pure s
              else pure (Array.replicate starts.size (1 : Int))) = Except.ok steps ∧
              (do
                let (beg, en, stp) ← applyOnnxSliceSpecs sv.shape (Array.replicate 5 0) sv.shape.toArray (Array.replicate 5 1) []
                  axes.toList starts.toList ends.toList steps.toList
                if !validSliceParams sv.shape beg en stp then
                  throw s!"lowerOnnxToCore: rank-5 Slice invalid bounds for {sv.shape}"
                match sv with
                | .packedPermuted baseVid baseSh s k h dh batchFirst swapSH =>
                  let kAx := if batchFirst then 1 else 0
                  let sel := beg.getD kAx 0
                  let expectedBeg := (Array.replicate 5 0).set! kAx sel
                  let expectedEn := sv.shape.toArray.set! kAx (sel + 1)
                  if beg == expectedBeg && en == expectedEn && stp == Array.replicate 5 1 then
                    pure ({ st with symViews := (nd.outputs[0]!, .packedSliced baseVid baseSh s k h dh sel swapSH) :: st.symViews }, [])
                  else
                    throw s!"lowerOnnxToCore: rank-5 Slice must select a single slice along axis {kAx}"
                | _ => throw s!"lowerOnnxToCore: unsupported rank-5 Slice on symbolic view '{nd.inputs[0]!}'") = Except.ok (st', nds) := by
          intro axes hStpC
          by_cases h5I : (nd.inputs.size >= 5 && !nd.inputs[4]!.isEmpty) = true
          · simp only [h5I, ↓reduceIte] at hStpC ⊢
            obtain ⟨s0, hs0, hP⟩ := except_bind_ok hStpC
            obtain ⟨hsSz, hP2⟩ := except_ite_throw_any hP
            refine ⟨s0, ?_, hP2⟩
            rw [← hRel.int64InitsEq, hs0]; simp only [bind, Except.bind, hsSz, Bool.false_eq_true, ↓reduceIte]; rfl
          · have h5F := Bool.eq_false_iff.mpr h5I
            simp only [h5F, Bool.false_eq_true, ↓reduceIte] at hStpC ⊢
            exact ⟨Array.replicate starts.size (1 : Int), rfl, hStpC⟩
        by_cases h4I : (nd.inputs.size >= 4 && !nd.inputs[3]!.isEmpty) = true
        · simp only [h4I, ↓reduceIte] at h6 ⊢
          obtain ⟨a0, ha0, h6a⟩ := except_bind_ok h6
          obtain ⟨haSz, h6b⟩ := except_ite_throw_any h6a
          obtain ⟨steps, hStpSp, hCont⟩ := hStepCont a0 h6b
          refine ⟨a0, steps, ?_, hStpSp, hCont⟩
          rw [← hRel.int64InitsEq, ha0]; simp only [bind, Except.bind, haSz, Bool.false_eq_true, ↓reduceIte]; rfl
        · have h4F := Bool.eq_false_iff.mpr h4I
          simp only [h4F, Bool.false_eq_true, ↓reduceIte] at h6 ⊢
          obtain ⟨steps, hStpSp, hCont⟩ := hStepCont ((List.range starts.size).map Int.ofNat).toArray h6
          exact ⟨((List.range starts.size).map Int.ofNat).toArray, steps, rfl, hStpSp, hCont⟩
      obtain ⟨axes, steps, hAxesSpec, hStepsSpec, h8⟩ := hExtractAxStp
      obtain ⟨⟨beg, en, stp⟩, hApp, h9⟩ := except_bind_ok h8
      obtain ⟨hValidP, h10⟩ := except_ite_throw_any h9
      cases sv with
      | packedPermuted baseVid baseSh s k h dh batchFirst swapSH =>
        dsimp only at h10
        by_cases hEqSl : (beg == (Array.replicate 5 0).set! (if batchFirst then 1 else 0) (beg.getD (if batchFirst then 1 else 0) 0) &&
            en == (OnnxSymView.packedPermuted baseVid baseSh s k h dh batchFirst swapSH).shape.toArray.set!
              (if batchFirst then 1 else 0) (beg.getD (if batchFirst then 1 else 0) 0 + 1) &&
            stp == Array.replicate 5 1) = true
        · simp only [hEqSl, ↓reduceIte] at h10; cases h10
          simp only [Bool.and_eq_true, beq_iff_eq] at hEqSl
          rcases hEqSl with ⟨⟨hBegEq, hEnEq⟩, hStpEq⟩
          let kAx := if batchFirst then 1 else 0
          let sel := beg.getD kAx 0
          have hSelLt : sel < k := by
            have hValT : validSliceParams (OnnxSymView.packedPermuted baseVid baseSh s k h dh batchFirst swapSH).shape beg en stp = true := by
              simpa [Bool.not_eq_false'] using hValidP
            unfold validSliceParams at hValT
            have hDimK : (OnnxSymView.packedPermuted baseVid baseSh s k h dh batchFirst swapSH).shape.getD kAx 0 = k := by
              cases batchFirst <;> cases swapSH <;> rfl
            have hKAxLt : kAx < (OnnxSymView.packedPermuted baseVid baseSh s k h dh batchFirst swapSH).shape.length := by
              cases batchFirst <;> cases swapSH <;> simp [kAx, OnnxSymView.shape]
            have hAll := (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hValT).2) kAx (List.mem_range.mpr hKAxLt)
            simp only [Bool.and_eq_true, decide_eq_true_eq, hDimK] at hAll
            have hEnK : en.getD kAx 0 = sel + 1 := by
              rw [hEnEq]; cases batchFirst <;> cases swapSH <;> rfl
            rw [hEnK] at hAll; omega
          obtain ⟨tvOut, hEvSl, hValidOut, hOutNN⟩ := evalSlice_packedPermuted_valid hSvValid hSelLt
          have hEvSl' : evalSlice beg en stp tvSv = some tvOut := by
            rw [hBegEq, hEnEq, hStpEq, ← hSvValid.1]; exact hEvSl
          have hEvExt : evalOnnxNodeExtended opset evalSt nd = .ok { evalSt with env := (nd.outputs[0]!, tvOut) :: evalSt.env } := by
            have hRk5 : tvSv.shape.length = 5 := by rw [hSvValid.1]; cases batchFirst <;> cases swapSH <;> rfl
            have hSENe : (starts.size != ends.size) = false := (Bool.or_eq_false_iff.mp hSE).1
            have hMGt : ¬(starts.size > tvSv.shape.length) := by
              rw [hRk5]; exact decide_eq_false_iff_not.mp (Bool.or_eq_false_iff.mp hSE).2
            have hStartsE : lookupOnnxSliceInt64Param "starts" evalSt.int64Inits nd.inputs[1]! = .ok starts := by
              rw [← hRel.int64InitsEq]; exact hStarts
            have hEndsE : lookupOnnxSliceInt64Param "ends" evalSt.int64Inits nd.inputs[2]! = .ok ends := by
              rw [← hRel.int64InitsEq]; exact hEnds
            have hSlEv : evalOnnxSlice opset evalSt.int64Inits evalSt.env nd = .ok ((nd.outputs[0]!, tvOut) :: evalSt.env) := by
              unfold evalOnnxSlice
              simp only [bind, Except.bind, pure, Except.pure, hOp10, hIO, hAttr, hOutProp.1, hOutParts.1, hOutParts.2.1,
                Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hOnnxSv, hStartsE, hEndsE, hSENe, hMGt]
              by_cases h4I : (nd.inputs.size >= 4 && !nd.inputs[3]!.isEmpty) = true
              · simp only [h4I, ↓reduceIte] at hAxesSpec ⊢
                obtain ⟨a0, ha0, hPa⟩ := except_bind_ok hAxesSpec
                split at hPa
                · cases hPa
                · rename_i haSz; cases hPa
                  have haSzF := Bool.eq_false_iff.mpr haSz
                  rw [ha0]; simp only [haSzF, Bool.false_eq_true, ↓reduceIte]
                  by_cases h5I : (nd.inputs.size >= 5 && !nd.inputs[4]!.isEmpty) = true
                  · simp only [h5I, ↓reduceIte] at hStepsSpec ⊢
                    obtain ⟨s0, hs0, hPs⟩ := except_bind_ok hStepsSpec
                    split at hPs
                    · cases hPs
                    · rename_i hsSz; cases hPs
                      have hsSzF := Bool.eq_false_iff.mpr hsSz
                      rw [hs0]; simp only [hsSzF, Bool.false_eq_true, ↓reduceIte]
                      rw [hRk5, hSvValid.1, hApp]; dsimp only; rw [← hSvValid.1, hEvSl']
                  · have h5F := Bool.eq_false_iff.mpr h5I
                    simp only [h5F, Bool.false_eq_true, ↓reduceIte] at hStepsSpec ⊢; cases hStepsSpec
                    rw [hRk5, hSvValid.1, hApp]; dsimp only; rw [← hSvValid.1, hEvSl']
              · have h4F := Bool.eq_false_iff.mpr h4I
                simp only [h4F, Bool.false_eq_true, ↓reduceIte] at hAxesSpec ⊢; cases hAxesSpec
                by_cases h5I : (nd.inputs.size >= 5 && !nd.inputs[4]!.isEmpty) = true
                · simp only [h5I, ↓reduceIte] at hStepsSpec ⊢
                  obtain ⟨s0, hs0, hPs⟩ := except_bind_ok hStepsSpec
                  split at hPs
                  · cases hPs
                  · rename_i hsSz; cases hPs
                    have hsSzF := Bool.eq_false_iff.mpr hsSz
                    rw [hs0]; simp only [hsSzF, Bool.false_eq_true, ↓reduceIte]
                    rw [hRk5, hSvValid.1, hApp]; dsimp only; rw [← hSvValid.1, hEvSl']
                · have h5F := Bool.eq_false_iff.mpr h5I
                  simp only [h5F, Bool.false_eq_true, ↓reduceIte] at hStepsSpec ⊢; cases hStepsSpec
                  rw [hRk5, hSvValid.1, hApp]; dsimp only; rw [← hSvValid.1, hEvSl']
            unfold evalOnnxNodeExtended
            simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
              hFreshEval, hOp, hNotI640]
            rw [hSlEv]
          refine ⟨_, envCore, hEvExt, rfl, lowerStateRel_add_symView hRel hOutParts.1 hValidOut,
            fun hNN => ⟨rfl, ?_⟩⟩
          obtain ⟨tv0, hO0, hNN0⟩ := hNN.2 nd.inputs[0]! _ hSv
          have hEq : tv0 = tvSv := Option.some.inj (hO0.symm.trans hOnnxSv); subst hEq
          exact allNonNaNExt_add_symView hRel hOutParts.1 hNN (hOutNN hNN0)
        · simp only [Bool.eq_false_iff.mpr hEqSl, Bool.false_eq_true, ↓reduceIte] at h10; cases h10
      | packedReshape _ _ _ _ _ _ => cases h10
      | packedSliced _ _ _ _ _ _ _ _ => cases h10
      | flatView _ _ _ => cases h10
    | none =>
      simp only [hSv] at hStep
      obtain ⟨⟨nv1, mp1, nds1⟩, hSl, hPure⟩ := except_bind_ok hStep
      cases hPure
      have hDisjI := checkOutputsDisjointFromInt64_of_fresh st.int64Inits nd.outputs.toList
        (fun nm hm => by rw [hRel.int64InitsEq, (isNameBoundInState_false_parts (hOutProps nm hm).2).2.1]; rfl)
      have hDisjQ := checkOutputsDisjointFromQuant_of_fresh st.quantInits nd.outputs.toList
        (fun nm hm => by rw [hRel.quantInitsEq, (isNameBoundInState_false_parts (hOutProps nm hm).2).2.2.1]; rfl)
      have hDisjD := checkOutputsDisjointFromDeqLower_of_fresh st.deqMp nd.outputs.toList
        (fun nm hm => by
          have := (isNameBoundInState_false_parts (hOutProps nm hm).2).2.2.2.2
          have hE := hRel.deqRel.1 nm; rw [this] at hE; exact hE)
      have hLegStep : lowerOnnxNode opset [] st.int64Inits st.quantInits st.nextVid st.mp st.deqMp nd =
          .ok (nv1, mp1, st.int64Inits, st.deqMp, nds1) := by
        unfold lowerOnnxNode
        simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
          hDisjI, hDisjQ, hDisjD, hOp]
        rw [hSl]; rfl
      exact liftBaseStep_sim hRel hFresh (fun _ _ hm => by cases hm) hLegStep (fun hEvSub => by
        have hExt : OnnxNodeEnvExtends [] evalSt.fp16Inits (restrictOnnxValEnv st.mp evalSt.env) evalSt.env nd.outputs.toList := by
          unfold OnnxNodeEnvExtends
          exact ⟨(fun _ _ h => by cases h),
          (fun nm tv h => by rw [onnxValEnvLookup_restrictOnnxValEnv] at h; split at h <;> first | exact h | cases h),
            (fun nm hm => by rw [(isNameBoundInState_false_parts (hOutProps nm hm).2).1]; rfl)⟩
        obtain ⟨added, hSubEq, hMem, hEvFull⟩ := evalOnnxNode_env_lift hExt hEvSub
        refine ⟨added, hSubEq, hMem, ?_⟩
        rw [hRel.quantInitsEq, hRel.int64InitsEq] at hEvFull
        unfold evalOnnxNode at hEvFull
        obtain ⟨_, ha1⟩ := except_ite_throw_any hEvFull
        obtain ⟨_, _, ha2⟩ := except_bind_ok ha1
        obtain ⟨_, _, ha3⟩ := except_bind_ok ha2
        obtain ⟨_, _, ha4⟩ := except_bind_ok ha3
        simp only [hOp] at ha4
        obtain ⟨envSl, hSlE, hP⟩ := except_bind_ok ha4
        cases hP
        unfold evalOnnxNodeExtended
        simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hOp, hNotI640]
        rw [hSlE, hRel.int64InitsEq])
  · simp only [hIn1, ↓reduceIte] at hStep; cases hStep

end Vane.Proofs.E2E
