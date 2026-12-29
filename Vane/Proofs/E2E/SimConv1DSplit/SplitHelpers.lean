module

import all Vane.Frontend.Lower
import Vane.Proofs.E2E.SimTensorOpsHelpers
import Vane.Proofs.ProofHelpers
public import Vane.Proofs.E2E.SimHelpers.Step
import Vane.Proofs.E2E.SimHelpers

public section

/-!
# SimConv1DSplit.SplitHelpers (`Vane.Proofs.E2E.SimConv1DSplit.SplitHelpers`)

Helpers for multi-output `Split` (`lowerSplit_sim`), split from `SimConv1DSplit`.
-/

namespace Vane.Proofs.E2E

open Vane.Float16
open Vane.Pe
open Vane.Quant
open Vane.Conv
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 4. Multi-Output `Split` (`lowerSplit_sim`)
-- ============================================================================

theorem checkSplitOutputsFresh_of_lower
    {int64Inits : OnnxInt64InitMap} {quantInits : OnnxQuantInitMap}
    {nextVid : Nat} {deqMp : OnnxDeqLowerMap} {deqEnv : OnnxDeqWeightMap}
    {mp : OnnxLowerMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    {seen outs : List String}
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hDeqRel : DeqEnvRel nextVid deqMp deqEnv envCore)
    (hFresh : checkSplitOutputsFreshLower int64Inits quantInits deqMp mp seen outs = .ok ()) :
    checkSplitOutputsFresh int64Inits quantInits deqEnv envOnnx seen outs = .ok () ∧
    outs.Nodup ∧
    (∀ nm ∈ outs, nm ∉ seen) ∧
    ∀ nm ∈ outs, (onnxValEnvLookup envOnnx nm).isSome = false := by
  induction outs generalizing seen with
  | nil =>
    exact ⟨rfl, List.nodup_nil, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | cons name rest ih =>
    unfold checkSplitOutputsFreshLower at hFresh
    unfold checkSplitOutputsFresh
    cases hEmpty : name.isEmpty with
    | true => simp [hEmpty] at hFresh
    | false =>
      simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at hFresh ⊢
      by_cases hDup : (seen.contains name || (lookupLowerMap mp name).isSome ||
          (onnxInt64EnvLookup int64Inits name).isSome ||
          (onnxQuantInitLookup quantInits name).isSome ||
          (lookupDeqLowerMap deqMp name).isSome) = true
      · simp only [hDup, ↓reduceIte] at hFresh; cases hFresh
      · have hNotDupF : (seen.contains name || (lookupLowerMap mp name).isSome ||
            (onnxInt64EnvLookup int64Inits name).isSome ||
            (onnxQuantInitLookup quantInits name).isSome ||
            (lookupDeqLowerMap deqMp name).isSome) = false := Bool.eq_false_iff.mpr hDup
        simp only [hNotDupF, Bool.false_eq_true, ↓reduceIte] at hFresh
        have hNotDupOnnx : (seen.contains name || (onnxValEnvLookup envOnnx name).isSome ||
            (onnxInt64EnvLookup int64Inits name).isSome ||
            (onnxQuantInitLookup quantInits name).isSome ||
            (onnxDeqWeightLookup deqEnv name).isSome) = false := by
          rw [← hRel.1 name, ← hDeqRel.1 name]; exact hNotDupF
        simp only [hNotDupOnnx, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.or_eq_false_iff] at hNotDupOnnx
        have hNotSeen : name ∉ seen := by
          intro hIn
          have hC : seen.contains name = true := List.contains_iff_mem.mpr hIn
          rw [hC] at hNotDupOnnx
          cases hNotDupOnnx.1.1.1.1
        have hNotEnv : (onnxValEnvLookup envOnnx name).isSome = false := hNotDupOnnx.1.1.1.2
        obtain ⟨hRest, hRestNodup, hRestNotSeen, hRestFresh⟩ := ih hFresh
        have hNameNotRest : name ∉ rest := fun hMem =>
          hRestNotSeen name hMem List.mem_cons_self
        refine ⟨hRest, List.nodup_cons.mpr ⟨hNameNotRest, hRestNodup⟩, fun nm hMem => ?_, fun nm hMem => ?_⟩
        · rcases List.mem_cons.mp hMem with rfl | hM
          · exact hNotSeen
          · exact fun hIn => hRestNotSeen nm hM (List.mem_cons_of_mem _ hIn)
        · rcases List.mem_cons.mp hMem with rfl | hM
          · exact hNotEnv
          · exact hRestFresh nm hM

theorem lowerSplitOutputsAux_sim
    {inits : List OnnxInitSpec} {baseName : String} {inVid : ValueId} {inShape : List Nat}
    {ax : Nat} {tvX : TensorVal UInt16}
    {outNames : List String} {sizes : List Nat}
    {offset nextVid nvF : Nat} {mp mpF : OnnxLowerMap} {coreNds : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hInLt : inVid < nextVid)
    (hCoreX : envCore inVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal tvX)))
    (hTvXSh : tvX.shape = inShape)
    (hPos : inShape.all (· > 0) = true)
    (hNodup : outNames.Nodup)
    (hFreshAll : ∀ nm ∈ outNames, (onnxValEnvLookup envOnnx nm).isSome = false)
    (hStep : lowerSplitOutputsAux baseName inVid inShape ax offset nextVid mp outNames sizes =
      .ok (nvF, mpF, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    ∃ (envOnnxF : OnnxValEnv) (envCoreF : Env CoreQuantScalar),
      nextVid ≤ nvF ∧
      (∀ v, v < nextVid → envCoreF v = envCore v) ∧
      (InitEnvMatch inits envOnnx → InitEnvMatch inits envOnnxF) ∧
      evalOnnxSplitOutputsAux tvX ax offset envOnnx outNames sizes = .ok envOnnxF ∧
      evalNodes onnxCoreQuantSem envCore coreNds = some envCoreF ∧
      LowerEnvRel nvF mpF envOnnxF envCoreF ∧
      (AllNonNaN mp envOnnx →
        (∀ idx, isF16NaN (tvX.data idx) = false) →
        evalNodes coreFp16QuantSem envCore coreNds = some envCoreF ∧
        AllNonNaN mpF envOnnxF) := by
  induction outNames generalizing sizes offset nextVid mp coreNds envOnnx envCore with
  | nil =>
    cases sizes with
    | cons _ _ => unfold lowerSplitOutputsAux at hStep; cases hStep
    | nil =>
      unfold lowerSplitOutputsAux at hStep; cases hStep
      exact ⟨envOnnx, envCore, Nat.le_refl _, fun _ _ => rfl, id, rfl, rfl, hRel, fun hNN _ => ⟨rfl, hNN⟩⟩
  | cons outName restNames ih =>
    cases sizes with
    | nil => unfold lowerSplitOutputsAux at hStep; cases hStep
    | cons sz restSizes =>
      unfold lowerSplitOutputsAux at hStep
      obtain ⟨hValNeg, hS1⟩ := except_ite_throw_ok hStep
      have hVal : validSliceParams inShape ((Array.replicate inShape.length 0).set! ax offset)
          (inShape.toArray.set! ax (offset + sz)) (Array.replicate inShape.length 1) = true := by
        simpa only [Bool.not_eq_false'] using hValNeg
      obtain ⟨hOutDimsNone, hS2⟩ := except_ite_throw_ok hS1
      let beg := (Array.replicate inShape.length 0).set! ax offset
      let en := inShape.toArray.set! ax (offset + sz)
      let st := Array.replicate inShape.length 1
      let outShape := sliceShape inShape beg en st
      let outBase := s!"{baseName}_{outName}"
      have hOutDims : (onnxShapeToDims? outShape).isSome = true := by
        cases h : onnxShapeToDims? outShape with
        | none => rw [h] at hOutDimsNone; cases hOutDimsNone
        | some _ => rfl
      obtain ⟨yOnnx, hEvalSl, hYSh0, hYNN⟩ :=
        evalSlice_exists_of_valid (hTvXSh.symm ▸ hPos) (hTvXSh.symm ▸ hVal)
      have hYOutSh : yOnnx.shape = outShape := hYSh0.trans (by rw [hTvXSh])
      obtain ⟨hNotInRest, hRestNodup⟩ := List.nodup_cons.mp hNodup
      have hNotDup0 : (onnxValEnvLookup envOnnx outName).isSome = false :=
        hFreshAll outName List.mem_cons_self
      have hOneStep :
          ∃ (nv1 : Nat) (outVid : ValueId) (nds1 : List (IRNode CoreOp)) (envCore1 : Env CoreQuantScalar),
            (nv1, outVid, nds1) =
              (if inShape.length == 2 && inShape.getD 0 0 >= 2 then
                let beg3 := #[0, beg.getD 0 0, beg.getD 1 0]
                let en3 := #[1, en.getD 0 0, en.getD 1 0]
                let st3 := #[1, st.getD 0 0, st.getD 1 0]
                let o0 := outShape.getD 0 0
                let o1 := outShape.getD 1 0
                let slVid := nextVid
                let slNode : IRNode CoreOp := {
                  name := if o0 == 1 then s!"{outBase}_sl3" else outBase
                  op := .slice beg3 en3 st3
                  inputs := #[inVid]
                  outputs := #[(slVid, { shape := #[1, o0, o1], dtype := .fp16 })]
                }
                if o0 == 1 then
                  let (nv2, rVid, rshNds) := emitReshapeBridged outBase slVid [1, 1, o1] [1, o1] (nextVid + 1)
                  (nv2, rVid, slNode :: rshNds)
                else
                  (nextVid + 1, slVid, [slNode])
              else
                let slNode : IRNode CoreOp := {
                  name := outBase
                  op := .slice beg en st
                  inputs := #[inVid]
                  outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
                }
                (nextVid + 1, nextVid, [slNode])) ∧
            nextVid ≤ nv1 ∧
            (∀ v, v < nextVid → envCore1 v = envCore v) ∧
            evalNodes onnxCoreQuantSem envCore nds1 = some envCore1 ∧
            evalNodes coreFp16QuantSem envCore nds1 = some envCore1 ∧
            LowerEnvRel nv1 ((outName, outVid, outShape, false) :: mp) ((outName, yOnnx) :: envOnnx) envCore1 := by
        have hOutLen : outShape.length = inShape.length := by simp [outShape, sliceShape]
        by_cases hLift2D : (inShape.length == 2 && inShape.getD 0 0 >= 2) = true
        · simp only [hLift2D, ↓reduceIte]
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hLift2D
          obtain ⟨hLen2, hMGe2⟩ := hLift2D
          rcases hIn2 : inShape with _ | ⟨mIn, _ | ⟨kIn, _ | _⟩⟩ <;> simp [hIn2] at hLen2
          rw [hIn2] at hMGe2 hPos hTvXSh hVal
          simp only [List.getD_cons_zero] at hMGe2
          have hPos2 : 0 < mIn ∧ 0 < kIn := by simp at hPos; exact hPos
          obtain ⟨hY2Sh, hO0Pos, hO1Pos, y3, hEvalSl3, hY3Sh, hEq1, hNe1⟩ :=
            evalSlice_2d_lift hTvXSh hMGe2 hPos2.2 (hTvXSh.symm ▸ hVal) hEvalSl
          let o0 := outShape.getD 0 0
          let o1 := outShape.getD 1 0
          have hO0Eq : yOnnx.shape.getD 0 0 = o0 := by rw [hYOutSh]
          have hO1Eq : yOnnx.shape.getD 1 0 = o1 := by rw [hYOutSh]
          rw [hO0Eq] at hY2Sh hO0Pos hY3Sh hEq1 hNe1
          rw [hO1Eq] at hY2Sh hO1Pos hY3Sh hEq1
          let beg3 := #[0, beg.getD 0 0, beg.getD 1 0]
          let en3 := #[1, en.getD 0 0, en.getD 1 0]
          let st3 := #[1, st.getD 0 0, st.getD 1 0]
          by_cases hO01 : (o0 == 1) = true
          · simp only [o0, hO01, ↓reduceIte]
            cases hEmit : emitReshapeBridged outBase nextVid [1, 1, o1] [1, o1] (nextVid + 1) with
            | mk nvR pairR =>
              cases pairR with
              | mk outVidR rshNds =>
                have hO01' : o0 = 1 := beq_iff_eq.mp hO01
                have hRsh := hEq1 hO01'
                let slNode : IRNode CoreOp := {
                  name := s!"{outBase}_sl3"
                  op := .slice beg3 en3 st3
                  inputs := #[inVid]
                  outputs := #[(nextVid, { shape := #[1, o0, o1], dtype := .fp16 })]
                }
                let envMid1 := Env.set envCore nextVid (liftFp16Tensor y3)
                have hNd1 : evalNode onnxCoreQuantSem envCore slNode = some envMid1 :=
                  evalSingleOutputNode_sem onnxCoreQuantSem envCore slNode
                    [liftFp16Tensor (liftOnnxToCoreTensorVal tvX)] nextVid _ y3 rfl
                    (by simp [slNode, lookupAll, hCoreX])
                    (by simp only [slNode, onnxCoreQuantSem, mkCoreSemantics, beg3, en3, st3, beg, en, st, hIn2]
                        rw [hTvXSh] at hEvalSl3
                        exact congrArg (Option.map fun r => [r]) (evalSlice_liftFp16Tensor _ _ _ _ _ hEvalSl3))
                    (by simpa using hY3Sh)
                obtain ⟨envMid2, hNvEq, hLeOut, hNoLutRsh, hEvalRshNds, hFrLoRsh, hFrHiRsh⟩ :=
                  emitReshapeBridged_sim (envCore := envMid1) hEmit (by omega)
                    (by simp [envMid1, Env.set]) (hO01' ▸ hY3Sh) hRsh
                have hEvalStep : evalNodes onnxCoreQuantSem envCore (slNode :: rshNds) =
                    some (Env.set envMid2 outVidR (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
                  simp only [evalNodes, hNd1]; exact hEvalRshNds
                have hNoLutAll : ∀ x ∈ slNode :: rshNds, ∀ a, x.op ≠ .lut a := by
                  intro x hx a hOp
                  rcases List.mem_cons.mp hx with rfl | hx2
                  · cases hOp
                  · exact hNoLutRsh x hx2 a hOp
                have hRel1 : LowerEnvRel nvR ((outName, outVidR, outShape, false) :: mp)
                    ((outName, yOnnx) :: envOnnx)
                    (Env.set envMid2 outVidR (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
                  rw [hNvEq]
                  exact lowerEnvRel_step_mid (outName := outName) (yOnnx := yOnnx) false
                    hRel (by omega)
                    (fun v hv => by
                      rw [hFrLoRsh v (by omega)]
                      simp [envMid1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid)])
                    (fun v hv => by
                      rw [hFrHiRsh v hv]
                      simp [envMid1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid)])
                    hYOutSh (fun _ => hOutDims)
                refine ⟨nvR, outVidR, slNode :: rshNds,
                  Env.set envMid2 outVidR (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx)),
                  by simp [slNode, beg3, en3, st3, beg, en, st, outShape, o0, o1],
                  by omega, ?_, hEvalStep,
                  by rw [evalNodes_onnx_eq_core_of_no_lut _ _ hNoLutAll]; exact hEvalStep,
                  hRel1⟩
                intro v hv
                simp only [Env.set, beq_false_of_ne (by omega : v ≠ outVidR), Bool.false_eq_true, ↓reduceIte]
                rw [hFrLoRsh v (by omega)]
                simp [envMid1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid)]
          · have hO01F : (o0 == 1) = false := Bool.eq_false_iff.mpr hO01
            simp only [o0, hO01F, Bool.false_eq_true, ↓reduceIte]
            have hY3Eq : y3 = liftOnnxToCoreTensorVal yOnnx := hNe1 (beq_eq_false_iff_ne.mp hO01F)
            let slNode : IRNode CoreOp := {
              name := outBase
              op := .slice beg3 en3 st3
              inputs := #[inVid]
              outputs := #[(nextVid, { shape := #[1, o0, o1], dtype := .fp16 })]
            }
            have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore slNode
              [liftFp16Tensor (liftOnnxToCoreTensorVal tvX)] nextVid _ y3 rfl
              (by simp [slNode, lookupAll, hCoreX])
              (by simp only [slNode, onnxCoreQuantSem, mkCoreSemantics, beg3, en3, st3, beg, en, st, hIn2]
                  rw [hTvXSh] at hEvalSl3
                  exact congrArg (Option.map fun r => [r]) (evalSlice_liftFp16Tensor _ _ _ _ _ hEvalSl3))
              (by simpa using hY3Sh)
            have hEvalStep : evalNodes onnxCoreQuantSem envCore [slNode] =
                some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
              rw [← hY3Eq]; simp [evalNodes, hNd]
            have hRel1 := lowerEnvRel_step_mid (envMid := envCore) (outName := outName) (yOnnx := yOnnx) false
              hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl) hYOutSh (fun _ => hOutDims)
            refine ⟨nextVid + 1, nextVid, [slNode],
              Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx)),
              by simp [slNode, beg3, en3, st3, beg, en, st, outShape, o0, o1],
              Nat.le_succ _,
              fun v hv => by simp [Env.set, beq_false_of_ne (Nat.ne_of_lt hv)],
              hEvalStep,
              by rw [evalNodes_onnx_eq_core_of_no_lut _ _ (fun x hx a hEq => by
                    simp only [List.mem_singleton] at hx; subst hx; cases hEq)]
                 exact hEvalStep,
              hRel1⟩
        · have hLift2DF : (inShape.length == 2 && inShape.getD 0 0 >= 2) = false := Bool.eq_false_iff.mpr hLift2D
          simp only [hLift2DF, Bool.false_eq_true, ↓reduceIte]
          have hInOutNL : onnxShapeToCoreShape inShape = inShape ∧ onnxShapeToCoreShape outShape = outShape := by
            rcases inShape with _ | ⟨mIn, _ | ⟨kIn, _ | _⟩⟩
            · exact ⟨rfl, by rw [List.eq_nil_of_length_eq_zero hOutLen]; rfl⟩
            · rcases hO : outShape with _ | ⟨a, _ | _⟩
              · rw [hO] at hOutLen; cases hOutLen
              · exact ⟨rfl, rfl⟩
              · rw [hO] at hOutLen; cases hOutLen
            · simp only [List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and,
                List.getD_cons_zero, decide_eq_false_iff_not, Nat.not_le] at hLift2DF
              have hPos2 : 0 < mIn ∧ 0 < kIn := by simp at hPos; exact hPos
              have hM1 : mIn = 1 := by omega
              subst hM1
              have hOut1 : outShape = [1, sliceAxisDim (beg.getD 1 0) (en.getD 1 0) (st.getD 1 0)] := by
                have hVal' : validSliceParams [1, kIn] beg en st = true := hVal
                unfold validSliceParams at hVal'
                simp only [List.length_cons, List.length_nil, List.range, List.range.loop,
                  List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                  decide_eq_true_eq, beq_iff_eq, List.getD_cons_zero] at hVal'
                obtain ⟨_, ⟨⟨⟨hs0, hb0⟩, he0⟩, _⟩⟩ := hVal'
                have hb0z : beg.getD 0 0 = 0 := by omega
                have he01 : en.getD 0 0 = 1 := by omega
                have hDim0 : sliceAxisDim (beg.getD 0 0) (en.getD 0 0) (st.getD 0 0) = 1 := by
                  rw [hb0z, he01]; unfold sliceAxisDim
                  have hF : (st.getD 0 0 == 0 || decide (1 ≤ 0)) = false := by
                    rw [beq_false_of_ne (by omega)]; rfl
                  simp only [hF, Bool.false_eq_true, ↓reduceIte]
                  have : (1 - 0 + st.getD 0 0 - 1) / st.getD 0 0 = st.getD 0 0 / st.getD 0 0 := by
                    rw [show 1 - 0 + st.getD 0 0 - 1 = st.getD 0 0 by omega]
                  rw [this, Nat.div_self hs0]
                simp only [outShape, sliceShape, List.length_cons, List.length_nil,
                  List.range, List.range.loop, List.map_cons, List.map_nil, hDim0]
              exact ⟨by simp [onnxShapeToCoreShape], by simp [hOut1, onnxShapeToCoreShape]⟩
            · rcases hO : outShape with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
              · rw [hO] at hOutLen; cases hOutLen
              · rw [hO] at hOutLen; cases hOutLen
              · rw [hO] at hOutLen; cases hOutLen
              · exact ⟨rfl, rfl⟩
          have hLiftIn : liftOnnxToCoreTensorVal tvX = tvX :=
            liftOnnxToCoreTensorVal_eq_self tvX (by rw [hTvXSh, hInOutNL.1])
          have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
            liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYOutSh, hInOutNL.2])
          have hCoreX' : envCore inVid = some (liftFp16Tensor tvX) := by rwa [hLiftIn] at hCoreX
          let slNode : IRNode CoreOp := {
            name := outBase
            op := .slice beg en st
            inputs := #[inVid]
            outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
          }
          have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore slNode
            [liftFp16Tensor tvX] nextVid _ yOnnx rfl
            (by simp [slNode, lookupAll, hCoreX'])
            (by simp only [slNode, onnxCoreQuantSem, mkCoreSemantics, beg, en, st]
                rw [← hTvXSh]
                exact congrArg (Option.map fun r => [r]) (evalSlice_liftFp16Tensor _ _ _ _ _ hEvalSl))
            (by simpa using hYOutSh)
          have hEvalStep : evalNodes onnxCoreQuantSem envCore [slNode] =
              some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
            rw [hLiftY]; simp [evalNodes, hNd]
          have hRel1 := lowerEnvRel_step_mid (envMid := envCore) (outName := outName) (yOnnx := yOnnx) false
            hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl) hYOutSh (fun _ => hOutDims)
          refine ⟨nextVid + 1, nextVid, [slNode],
            Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx)),
            rfl, Nat.le_succ _,
            fun v hv => by simp [Env.set, beq_false_of_ne (Nat.ne_of_lt hv)],
            hEvalStep,
            by rw [evalNodes_onnx_eq_core_of_no_lut _ _ (fun x hx a hEq => by
                  simp only [List.mem_singleton] at hx; subst hx; cases hEq)]
               exact hEvalStep,
            hRel1⟩
      obtain ⟨nv1, outVid, nds1, envCore1, hTriEq, hLe1, hPres1, hEval1Onnx, hEval1Core, hRel1⟩ := hOneStep
      have hS2' :
          (let (nv1', outVid', nds1') := (nv1, outVid, nds1)
           do
             let (nvRest, mpRest, ndsRest) ←
               lowerSplitOutputsAux baseName inVid inShape ax (offset + sz) nv1'
                 ((outName, outVid', outShape, false) :: mp) restNames restSizes
             pure (nvRest, mpRest, nds1' ++ ndsRest)) = .ok (nvF, mpF, coreNds) := by
        rw [hTriEq]; exact hS2
      dsimp only at hS2'
      obtain ⟨⟨nvRest, mpRest, ndsRest⟩, hRestStep, hRestPure⟩ := except_bind_ok hS2'
      cases hRestPure
      have hRestFresh : ∀ nm ∈ restNames, (onnxValEnvLookup ((outName, yOnnx) :: envOnnx) nm).isSome = false := by
        intro nm hMem
        have hNe : (outName == nm) = false := beq_false_of_ne (fun hEq => hNotInRest (hEq ▸ hMem))
        unfold onnxValEnvLookup
        simp only [hNe, Bool.false_eq_true, ↓reduceIte]
        exact hFreshAll nm (List.mem_cons_of_mem _ hMem)
      obtain ⟨envOnnxF, envCoreF, hLeRest, hPresRest, hInitRest, hEvalRestOnnx, hEvalRestCoreOnnx, hRelF, hNNRest⟩ :=
        ih (Nat.lt_of_lt_of_le hInLt hLe1) ((hPres1 inVid hInLt).trans hCoreX)
          hRestNodup hRestFresh hRestStep hRel1
      refine ⟨envOnnxF, envCoreF, Nat.le_trans hLe1 hLeRest,
        fun v hv => (hPresRest v (Nat.lt_of_lt_of_le hv hLe1)).trans (hPres1 v hv),
        fun hInit => hInitRest (initEnvMatch_cons hInit hNotDup0), ?_, ?_, hRelF, ?_⟩
      · unfold evalOnnxSplitOutputsAux
        dsimp only
        rw [hEvalSl]
        have hOutDimsNoneY : (onnxShapeToDims? yOnnx.shape).isNone = false := by
          rw [hYOutSh]; exact hOutDimsNone
        simp only [hOutDimsNoneY, Bool.false_eq_true, ↓reduceIte]
        exact hEvalRestOnnx
      · rw [evalNodes_append, hEval1Onnx]; exact hEvalRestCoreOnnx
      · intro hNN hXNN
        have hAllNN1 : AllNonNaN ((outName, outVid, outShape, false) :: mp) ((outName, yOnnx) :: envOnnx) :=
          allNonNaN_step false hNN (fun _ => hYNN hXNN)
        obtain ⟨hCoreRest, hAllNNF⟩ := hNNRest hAllNN1 hXNN
        exact ⟨by rw [evalNodes_append, hEval1Core]; exact hCoreRest, hAllNNF⟩

end Vane.Proofs.E2E
