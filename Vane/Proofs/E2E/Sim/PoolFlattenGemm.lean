module

import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
public import Vane.Proofs.E2E.SimHelpers.LookupConcat
import Vane.Proofs.E2E.SimHelpers.ConcatReshape
import Vane.Proofs.E2E.Sim.BasicOps

public section

/-!
# ONNX → CoreIR Pool / Flatten / Gemm Simulation Lemmas (`Vane.Proofs.E2E.Sim.PoolFlattenGemm`)

Per-op simulation lemmas for `Pool`, `Flatten`, and `Gemm`. Split from `Vane.Proofs.E2E.Sim`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Pool
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Proofs.ProofHelpers

theorem lowerPool_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {kind : PoolKind} {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisj : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = match kind with | .max => "MaxPool" | .avg => "AveragePool")
    (hStep : lowerPool kind nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
      deqEnv envOnnx envCore := by
  let opName := match kind with | .max => "MaxPool" | .avg => "AveragePool"
  unfold lowerPool at hStep
  obtain ⟨hArity, hS2⟩ := except_ite_throw_ok hStep
  obtain ⟨⟨⟩, hFresh, hS3⟩ := except_bind_ok hS2
  obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨inVid, inShape⟩, hInAct, hS4⟩ := except_bind_ok hS3
  obtain ⟨⟨c, h', w'⟩, hShOk, hS5⟩ := except_bind_ok hS4
  obtain ⟨attrs, hAttrs, hS6⟩ := except_bind_ok hS5
  obtain ⟨resolved, hResOnnx, hS7⟩ := except_bind_ok hS6
  obtain ⟨⟨backend, gh, gw⟩, hResBack, hS8⟩ := except_bind_ok hS7
  obtain ⟨hGuardOr, hS9⟩ := except_ite_throw_ok hS8
  cases hS9
  have hInShEq : inShape = [1, c, h', w'] := expectShape1CHW_ok hShOk
  subst hInShEq
  obtain ⟨hCPos, hHPos, hWPos, backend0, gh0, gw0, hRes0, hOutSh0, hGhPos, hGwPos, hOutDimsSome⟩ :=
    resolveOnnxPool_props hResOnnx
  have hBackEq : (backend, gh, gw) = (backend0, gh0, gw0) :=
    Except.ok.inj (hResBack.symm.trans hRes0)
  rcases Prod.mk.inj hBackEq with ⟨rfl, hGhwEq⟩
  rcases Prod.mk.inj hGhwEq with ⟨rfl, rfl⟩
  have hGuard : poolBackendGuardOk kind { c := c, h := h', w := w' }
      resolved.kh resolved.kw resolved.excludePad backend gh gw = true := by
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hGuardOr
    exact hGuardOr.2
  have hLu' : lookupLowerMap mp nd.inputs[0]! = some (inVid, [1, c, h', w'], false) :=
    lookupActivation_ok hInAct
  obtain ⟨_, tvIn, hOnnxIn, hCoreIn, hShIn, _⟩ :=
    hRel.2.1 nd.inputs[0]! inVid [1, c, h', w'] false hLu'
  simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
  have hLiftIn : liftOnnxToCoreTensorVal tvIn = tvIn :=
    liftOnnxToCoreTensorVal_eq_self tvIn (by rw [hShIn]; rfl)
  rw [hLiftIn] at hCoreIn
  obtain ⟨yOnnx, hEvalPool, hYOnnxSh, hYOnnxNN⟩ :=
    evalCorePoolVal_exists kind resolved.kh resolved.kw resolved.sh resolved.sw resolved.pad
      resolved.excludePad tvIn c h' w' backend gh gw hShIn
      ⟨hCPos, hHPos, hWPos⟩ ⟨hGhPos, hGwPos⟩ hResBack hGuard
  have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
    liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYOnnxSh]; rfl)
  let outName := nd.outputs[0]!
  have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
    rw [← hRel.1 outName]; exact hNotDup
  have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv) := by
    unfold evalOnnxNode
    cases kind <;> (
      dsimp only [opName] at hOp hAttrs hResOnnx
      simp only [bind, Except.bind, hDomOk, hDisj, hDisjQ, hDisjD, hOp,
        Bool.false_eq_true, ↓reduceIte]
      unfold evalOnnxPool
      simp only [bind, Except.bind, hArity, hOutNonEmpty, outName, hNotDupOnnx,
        Bool.false_eq_true, ↓reduceIte, hOnnxIn, hShIn, hAttrs, hResOnnx, hOutSh0,
        hEvalPool, pure, Except.pure])
  let coreNdDef : IRNode CoreOp := {
    name := if nd.name.isEmpty then outName else nd.name
    op := .pool kind resolved.kh resolved.kw resolved.sh resolved.sw resolved.pad resolved.excludePad
    inputs := #[inVid]
    outputs := #[(nextVid, { shape := resolved.outShape.toArray, dtype := .fp16 })]
  }
  have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore [coreNdDef] =
      some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
    rw [hLiftY]
    have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef [liftFp16Tensor tvIn] nextVid _ yOnnx rfl
      (by simp [coreNdDef, lookupAll, hCoreIn])
      (by simp [coreNdDef, hOutSh0, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
            coreFp16QuantEvalCompute, unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor,
            coreFp16EvalCompute, hEvalPool])
      (by simpa [hOutSh0] using hYOnnxSh)
    simp [evalNodes, hNd]
  have hOutDimsOnnx : (onnxShapeToDims? resolved.outShape).isSome = true := by
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hOutDimsSome
    rw [onnxShapeToDims?_of_logicalToDims? hd]; rfl
  exact lowerOnnxNodeResult_single (emitted := [coreNdDef]) (envMid := envCore)
    hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl)
    (hYOnnxSh.trans hOutSh0.symm) hOutDimsOnnx hNotDupOnnx
    hEvalNd hEvalOnnxStep
    (fun _ =>
      ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore [coreNdDef]
                (fun x hx a hOp => by simp only [List.mem_singleton] at hx; subst hx; cases hOp)]
          exact hEvalOnnxStep,
       hYOnnxNN⟩)

theorem lowerFlatten_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap} {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisj : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOpFlat : nd.opType = "Flatten")
    (hStep : lowerFlatten nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
      deqEnv envOnnx envCore := by
  unfold lowerFlatten at hStep
  obtain ⟨hArity, hS2⟩ := except_ite_throw_ok hStep
  obtain ⟨axis, hAxis, hS3⟩ := except_bind_ok hS2
  obtain ⟨⟨⟩, hFresh, hS4⟩ := except_bind_ok hS3
  obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨inVid, inShape⟩, hInAct, hS5⟩ := except_bind_ok hS4
  obtain ⟨c, hShOk, hS6⟩ := except_bind_ok hS5
  obtain ⟨hBounds, hS7⟩ := except_ite_throw_ok hS6
  obtain ⟨hAxisOk, hS8⟩ := except_ite_throw_ok hS7
  cases hS8
  have hCPos : 0 < c := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hBounds
    omega
  have hLu' : lookupLowerMap mp nd.inputs[0]! = some (inVid, [1, c, 1, 1], false) :=
    expectShape1C11_ok hShOk ▸ lookupActivation_ok hInAct
  obtain ⟨_, tvIn, hOnnxIn, hCoreIn, hShIn, _⟩ :=
    hRel.2.1 nd.inputs[0]! inVid [1, c, 1, 1] false hLu'
  simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
  have hLiftIn : liftOnnxToCoreTensorVal tvIn = tvIn :=
    liftOnnxToCoreTensorVal_eq_self tvIn (by rw [hShIn]; rfl)
  rw [hLiftIn] at hCoreIn
  obtain ⟨yOnnx, hEvalResh, hYOnnxSh, hYOnnxElem⟩ :=
    evalReshape_flatten_exists tvIn c hShIn hCPos
  have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
    liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYOnnxSh]; simp [onnxShapeToCoreShape])
  let outName := nd.outputs[0]!
  let outShape : List Nat := [1, c]
  have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
    rw [← hRel.1 outName]; exact hNotDup
  have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv) := by
    unfold evalOnnxNode
    simp only [bind, Except.bind, hDomOk, hDisj, hDisjQ, hDisjD, hOpFlat, hArity, hAxis,
      hOutNonEmpty, outName, hNotDupOnnx, Bool.false_eq_true, ↓reduceIte, hOnnxIn, hShIn,
      hBounds, hAxisOk, hEvalResh, pure, Except.pure]
  let coreNdDef : IRNode CoreOp := {
    name := if nd.name.isEmpty then outName else nd.name
    op := .reshape #[1, c]
    inputs := #[inVid]
    outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
  }
  have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore [coreNdDef] =
      some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
    rw [hLiftY]
    have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef [liftFp16Tensor tvIn] nextVid _ yOnnx rfl
      (by simp [coreNdDef, lookupAll, hCoreIn])
      (by simp [coreNdDef, onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor #[1, c] tvIn yOnnx hEvalResh])
      (by simpa [outShape] using hYOnnxSh)
    simp [evalNodes, hNd]
  have hOutD : (onnxShapeToDims? outShape).isSome = true := by
    simp [outShape, onnxShapeToDims?, logicalToDims?, hCPos]
  exact lowerOnnxNodeResult_single (emitted := [coreNdDef]) (envMid := envCore)
    hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl) hYOnnxSh hOutD hNotDupOnnx
    hEvalNd hEvalOnnxStep
    (fun hNN => by
      have hInNN := allNonNaN_val hNN hLu' hOnnxIn
      refine ⟨by
                rw [evalNodes_onnx_eq_core_of_no_lut envCore [coreNdDef]
                  (fun x hx a hOp => by simp only [List.mem_singleton] at hx; subst hx; cases hOp)]
                exact hEvalOnnxStep,
              fun idx => ?_⟩
      obtain ⟨idx', hIdxEq⟩ := hYOnnxElem idx
      rw [hIdxEq]; exact hInNN idx')

theorem lowerGemm_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap} {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisj : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hNotQuantW : (nd.inputs.size >= 2 && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome) = false)
    (hOpGemm : nd.opType = "Gemm")
    (hStep : lowerGemm inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
      deqEnv envOnnx envCore := by
  unfold lowerGemm at hStep
  obtain ⟨hArity, hS2⟩ := except_ite_throw_ok hStep
  cases hMode : parseOnnxGemmMode nd.attributes.toList with
  | error _ => simp [hMode] at hS2
  | ok mode =>
    cases mode with
    | staticMatVec =>
      simp only [hMode] at hS2
      have hAttrs : parseOnnxGemmAttrs nd.attributes.toList = .ok () :=
        parseOnnxGemmAttrs_of_parseOnnxGemmMode_staticMatVec hMode
      obtain ⟨⟨⟩, hFresh, hS4⟩ := except_bind_ok hS2
      obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
      obtain ⟨⟨aVid, aShape⟩, hAAct, hS5⟩ := except_bind_ok hS4
      cases hInitB : lookupOnnxInitSpec inits nd.inputs[1]! with
      | none => simp [hInitB] at hS5
      | some bSpec =>
        simp only [hInitB] at hS5
        obtain ⟨cInfo?, hCRes, hS6⟩ := except_bind_ok hS5
        obtain ⟨cin, hAShOk, hS7⟩ := except_bind_ok hS6
        obtain ⟨⟨cout, cinB⟩, hBShOk, hS8⟩ := except_bind_ok hS7
        obtain ⟨hCinNe, hS9⟩ := except_ite_throw_ok hS8
        obtain ⟨hBounds, hS10⟩ := except_ite_throw_ok hS9
        obtain ⟨⟨⟩, hBiasChk, hS11⟩ := except_bind_ok hS10
        cases hS11
        have hASh : aShape = [1, cin] := expectShape1C_ok hAShOk
        have hBSh : bSpec.shape = [cout, cinB] := expectShape2D_ok hBShOk
        obtain ⟨tvC?, hBiasOnnx, hShCEq, hBiasCore⟩ := lookupOptionalConstInit_sim hRel hCRes
        have hCinEq : cinB = cin := by simpa [bne_eq_false_iff_eq] using hCinNe
        have hDimsPos : 0 < cin ∧ 0 < cout := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, Nat.not_lt] at hBounds
          omega
        have hCShapeOk := checkGemmBiasShape_ok hBiasChk
        have hCValShapeOk : ∀ b, tvC? = some b → b.shape = [cout] := by
          intro b hb; have hm := hShCEq; rw [hb, Option.map_some] at hm
          cases hc : cInfo? with
          | none => rw [hc] at hm; cases hm
          | some c => rw [hc, Option.map_some, Option.some.injEq] at hm; exact hm.trans (hCShapeOk c hc)
        have hLuA' : lookupLowerMap mp nd.inputs[0]! = some (aVid, [1, cin], false) :=
          hASh ▸ lookupActivation_ok hAAct
        obtain ⟨hALt, tvA, hOnnxA, hCoreA, hShA, _⟩ :=
          hRel.2.1 nd.inputs[0]! aVid [1, cin] false hLuA'
        simp only [Bool.false_eq_true, ↓reduceIte] at hCoreA
        have hLiftA : liftOnnxToCoreTensorVal tvA = tvA :=
          liftOnnxToCoreTensorVal_eq_self tvA (by rw [hShA]; simp [onnxShapeToCoreShape])
        rw [hLiftA] at hCoreA
        have hOnnxB := hInit nd.inputs[1]! bSpec hInitB
        let outName := nd.outputs[0]!
        let w4D : TensorVal UInt16 := {
          shape := [cout, cin, 1, 1]
          data := fun idx => (f16BytesToWords bSpec.fp16Bytes).getD idx.val 0x0000
        }
        have hProd4D : shapeProd [cout, cin, 1, 1] = shapeProd bSpec.shape := by
          rw [hBSh, hCinEq]; simp [shapeProd]
        let spec4D : OnnxInitSpec := {
          name := if nd.name.isEmpty then s!"{outName}_w4d" else s!"{nd.name}_w4d"
          shape := [cout, cin, 1, 1]
          fp16Bytes := bSpec.fp16Bytes
          posDims := by
            simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq, Bool.and_eq_true]
            exact ⟨hDimsPos.2, hDimsPos.1, Nat.zero_lt_one, Nat.zero_lt_one⟩
          bytesSize := by rw [hProd4D]; exact bSpec.bytesSize
        }
        obtain ⟨hOutDimsSome, yOnnx, hEvalConv, hYOnnxSh, hYOnnxNN⟩ :=
          evalCoreConvVal_exists_gemm tvA w4D tvC? cin cout hShA rfl hCValShapeOk hDimsPos.1 hDimsPos.2
        have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
          liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYOnnxSh]; simp [onnxShapeToCoreShape])
        have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
          rw [← hRel.1 outName]; exact hNotDup
        have hEvalGemm1 : evalOnnxGemm envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) := by
          unfold evalOnnxGemm
          simp only [bind, Except.bind, hArity, hAttrs, hOutNonEmpty,
            outName, hNotDupOnnx, Bool.false_eq_true, ↓reduceIte, hOnnxA, hOnnxB]
          rcases hBiasOnnx with ⟨hCN, hTvNone⟩ | ⟨cn, cVal, hCN, hLuC, hTvSome⟩
          · have hCN' : (if (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true then some nd.inputs[2]! else none) = none := hCN
            rw [hCN']; dsimp only [pure, Except.pure, bind, Except.bind]; subst hTvNone
            split
            · rename_i cin_o cout_o cinB_o hAShO hBShO
              have hA2 : [1, cin_o] = [1, cin] := hAShO.symm.trans hShA
              have hCinO : cin_o = cin := by injection hA2 with _ hA3; injection hA3
              have hB2 : [cout_o, cinB_o] = [cout, cinB] := hBShO.symm.trans hBSh
              have hCoutO : cout_o = cout := by injection hB2
              have hCinBO : cinB_o = cinB := by injection hB2 with _ hB3; injection hB3
              rcases hCinO.symm with rfl; rcases hCoutO.symm with rfl; rcases hCinBO.symm with rfl
              simp only [hCinNe, hBounds, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
              change (match evalCoreConvVal 1 1 1 1 #[0, 0, 0, 0] 1 .none tvA w4D none { shape := #[1, cout], dtype := .fp16 } with
                | some [y] => Except.ok ((outName, y) :: envOnnx) | _ => throw _) = _
              rw [hEvalConv]
            · rename_i hContra; exact False.elim (hContra cin cout cinB hShA hBSh)
          · have hCN' : (if (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true then some nd.inputs[2]! else none) = some cn := hCN
            rw [hCN']; dsimp only; rw [hLuC]; dsimp only [pure, Except.pure, bind, Except.bind]; subst hTvSome
            have hCValNe : (cVal.shape != [cout]) = false := by rw [hCValShapeOk cVal rfl]; simp
            split
            · rename_i cin_o cout_o cinB_o hAShO hBShO
              have hA2 : [1, cin_o] = [1, cin] := hAShO.symm.trans hShA
              have hCinO : cin_o = cin := by injection hA2 with _ hA3; injection hA3
              have hB2 : [cout_o, cinB_o] = [cout, cinB] := hBShO.symm.trans hBSh
              have hCoutO : cout_o = cout := by injection hB2
              have hCinBO : cinB_o = cinB := by injection hB2 with _ hB3; injection hB3
              rcases hCinO.symm with rfl; rcases hCoutO.symm with rfl; rcases hCinBO.symm with rfl
              simp only [hCinNe, hBounds, hCValNe, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
              change (match evalCoreConvVal 1 1 1 1 #[0, 0, 0, 0] 1 .none tvA w4D (some cVal) { shape := #[1, cout], dtype := .fp16 } with
                | some [y] => Except.ok ((outName, y) :: envOnnx) | _ => throw _) = _
              rw [hEvalConv]
            · rename_i hContra; exact False.elim (hContra cin cout cinB hShA hBSh)
        have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
            .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv) := by
          unfold evalOnnxNode
          simp only [bind, Except.bind, pure, Except.pure, hDomOk, hDisj, hDisjQ, hDisjD, hOpGemm,
            hNotQuantW, hEvalGemm1, Bool.false_eq_true, ↓reduceIte]
        let w4DNodeDef : IRNode CoreOp := {
          name := if nd.name.isEmpty then s!"{outName}_w4d" else s!"{nd.name}_w4d"
          op := .const (.fp16 bSpec.fp16Bytes)
          inputs := #[]
          outputs := #[(nextVid, { shape := #[cout, cin, 1, 1], dtype := .fp16 })]
        }
        let convNodeDef : IRNode CoreOp := {
          name := if nd.name.isEmpty then outName else nd.name
          op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 cInfo?.isSome .none
          inputs := match cInfo? with
            | none => #[aVid, nextVid]
            | some (cVid, _) => #[aVid, nextVid, cVid]
          outputs := #[(nextVid + 1, { shape := #[1, cout], dtype := .fp16 })]
        }
        let envMid := Env.set envCore nextVid (liftFp16Tensor w4D)
        have hEvalW4D : evalNode onnxCoreQuantSem envCore w4DNodeDef = some envMid :=
          evalSingleOutputNode_sem onnxCoreQuantSem envCore w4DNodeDef [] nextVid _ w4D rfl rfl
            (by simp [w4DNodeDef, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
                  coreFp16QuantEvalCompute, unliftFp16Tensors?, evalCoreConstVal_initSpec spec4D, spec4D, w4D])
            rfl
        have hCoreA1 : envMid aVid = some (liftFp16Tensor tvA) := by
          simp only [envMid, Env.set]
          have hNe : (aVid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hALt)
          rw [hNe]; exact hCoreA
        have hCoreW1 : envMid nextVid = some (liftFp16Tensor w4D) := by simp [envMid, Env.set]
        have hEvalConvNd : evalNode onnxCoreQuantSem envMid convNodeDef =
            some (Env.set envMid (nextVid + 1) (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
          rw [hLiftY]
          cases cInfo? with
          | none =>
            cases tvC? with
            | none =>
              exact evalSingleOutputNode_sem onnxCoreQuantSem envMid convNodeDef
                [liftFp16Tensor tvA, liftFp16Tensor w4D] (nextVid + 1) _ yOnnx rfl
                (by simp [convNodeDef, lookupAll, hCoreA1, hCoreW1])
                (by simp [convNodeDef, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
                      coreFp16QuantEvalCompute, unliftFp16Tensor_liftFp16Tensor,
                      coreFp16EvalCompute, hEvalConv])
                (by simpa using hYOnnxSh)
            | some _ => cases hBiasCore
          | some cp =>
            rcases cp with ⟨cVid, cSh⟩
            cases tvC? with
            | none => cases hBiasCore
            | some tvC =>
              have hCoreC1 : envMid cVid = some (liftFp16Tensor tvC) := by
                simp only [envMid, Env.set]
                have hNe : (cVid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hBiasCore.1)
                rw [hNe]; exact hBiasCore.2
              exact evalSingleOutputNode_sem onnxCoreQuantSem envMid convNodeDef
                [liftFp16Tensor tvA, liftFp16Tensor w4D, liftFp16Tensor tvC] (nextVid + 1) _ yOnnx rfl
                (by simp [convNodeDef, lookupAll, hCoreA1, hCoreW1, hCoreC1])
                (by simp [convNodeDef, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
                      coreFp16QuantEvalCompute, unliftFp16Tensor_liftFp16Tensor,
                      coreFp16EvalCompute, hEvalConv])
                (by simpa using hYOnnxSh)
        have hEvalGemm : evalNodes onnxCoreQuantSem envCore [w4DNodeDef, convNodeDef] =
            some (Env.set envMid (nextVid + 1) (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
          simp [evalNodes, hEvalW4D, hEvalConvNd]
        have hMidLo : ∀ v, v < nextVid → envMid v = envCore v := fun v hv => by
          simp only [envMid, Env.set]
          have hNe : (v == nextVid) = false := beq_false_of_ne (by omega); simp [hNe]
        have hMidHi : ∀ v, nextVid + 1 ≤ v → envMid v = envCore v := fun v hv => by
          simp only [envMid, Env.set]
          have hNe : (v == nextVid) = false := beq_false_of_ne (by omega); simp [hNe]
        have hOutDimsOnnx : (onnxShapeToDims? [1, cout]).isSome = true := by
          obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hOutDimsSome
          rw [onnxShapeToDims?_of_logicalToDims? hd]; rfl
        have hRes := lowerOnnxNodeResult_single (emitted := [w4DNodeDef, convNodeDef]) (envMid := envMid)
          hRel (Nat.le_succ _) hMidLo hMidHi hYOnnxSh hOutDimsOnnx hNotDupOnnx
          hEvalNd hEvalGemm
          (fun _ =>
            ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore [w4DNodeDef, convNodeDef]
                      (fun x hx a hOp => by
                        rcases List.mem_cons.mp hx with rfl | hM1
                        · cases hOp
                        · simp only [List.mem_singleton] at hM1; subst hM1; cases hOp)]
                exact hEvalGemm,
             hYOnnxNN⟩)
        cases cInfo? <;> exact hRes
    | dynamicMatMul scaleBits =>
      simp only [hMode] at hS2
      obtain ⟨e, hAttrs⟩ := parseOnnxGemmAttrs_err_of_parseOnnxGemmMode_dynamicMatMul hMode
      obtain ⟨hNoC, hS3⟩ := except_ite_throw_ok hS2
      obtain ⟨⟨⟩, hFresh, hS4⟩ := except_bind_ok hS3
      obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
      obtain ⟨⟨aVid, aShape⟩, hAAct, hS5⟩ := except_bind_ok hS4
      obtain ⟨⟨bVid, bShape⟩, hBAct, hS6⟩ := except_bind_ok hS5
      cases hASh : aShape with
      | nil => simp [hASh] at hS6
      | cons m rA1 =>
        cases rA1 with
        | nil => simp [hASh] at hS6
        | cons k rA2 =>
          cases rA2 with
          | cons _ _ => simp [hASh] at hS6
          | nil =>
            cases hBSh : bShape with
            | nil => simp [hASh, hBSh] at hS6
            | cons kB rB1 =>
              cases rB1 with
              | nil => simp [hASh, hBSh] at hS6
              | cons n rB2 =>
                cases rB2 with
                | cons _ _ => simp [hASh, hBSh] at hS6
                | nil =>
                  simp only [hASh, hBSh] at hS6
                  split at hS6
                  · cases hS6
                  · rename_i hGuardNeg
                    cases hS6
                    have hGuard : (k == kB && decide (2 ≤ m) && decide (m ≤ 2048) &&
                        decide (2 ≤ k) && decide (k ≤ 32768) && decide (1 ≤ n) && decide (n ≤ 65535)) = true := by
                      cases hG : (k == kB && decide (2 ≤ m) && decide (m ≤ 2048) &&
                          decide (2 ≤ k) && decide (k ≤ 32768) && decide (1 ≤ n) && decide (n ≤ 65535))
                      · simp [hG] at hGuardNeg
                      · rfl
                    have hGuardProps : k = kB ∧ 2 ≤ m ∧ m ≤ 2048 ∧ 2 ≤ k ∧ k ≤ 32768 ∧ 1 ≤ n ∧ n ≤ 65535 := by
                      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hGuard
                      exact ⟨hGuard.1.1.1.1.1.1, hGuard.1.1.1.1.1.2, hGuard.1.1.1.1.2,
                        hGuard.1.1.1.2, hGuard.1.1.2, hGuard.1.2, hGuard.2⟩
                    rcases hGuardProps with ⟨hKeq, hMGe, hMLe, hKGe, hKLe, hNGe, hNLe⟩
                    subst hKeq
                    obtain ⟨hFin, hNz⟩ := parseOnnxGemmMode_dynamicMatMul_scale_ok hMode
                    have hLuA' : lookupLowerMap mp nd.inputs[0]! = some (aVid, [m, k], false) :=
                      hASh ▸ lookupActivation_ok hAAct
                    have hLuB' : lookupLowerMap mp nd.inputs[1]! = some (bVid, [k, n], false) :=
                      hBSh ▸ lookupActivation_ok hBAct
                    obtain ⟨_, tvA, hOnnxA, hCoreA, hShA, _⟩ :=
                      hRel.2.1 nd.inputs[0]! aVid [m, k] false hLuA'
                    obtain ⟨_, tvB, hOnnxB, hCoreB, hShB, _⟩ :=
                      hRel.2.1 nd.inputs[1]! bVid [k, n] false hLuB'
                    simp only [Bool.false_eq_true, ↓reduceIte] at hCoreA hCoreB
                    have hCoreShA : onnxShapeToCoreShape [m, k] = [1, m, k] := by
                      unfold onnxShapeToCoreShape
                      simp [show m ≥ 2 by omega, show k ≥ 1 by omega]
                    have hCoreShB : onnxShapeToCoreShape [k, n] = [1, k, n] := by
                      unfold onnxShapeToCoreShape
                      simp [show k ≥ 2 by omega, show n ≥ 1 by omega]
                    have hCoreShY : onnxShapeToCoreShape [m, n] = [1, m, n] := by
                      unfold onnxShapeToCoreShape
                      simp [show m ≥ 2 by omega, show n ≥ 1 by omega]
                    let a3O : TensorVal UInt16 := liftOnnxToCoreTensorVal tvA
                    let b3O : TensorVal UInt16 := liftOnnxToCoreTensorVal tvB
                    have hShA3O : a3O.shape = [1, m, k] := by
                      simp [a3O, liftOnnxToCoreTensorVal, hShA, hCoreShA]
                    have hShB3O : b3O.shape = [1, k, n] := by
                      simp [b3O, liftOnnxToCoreTensorVal, hShB, hCoreShB]
                    obtain ⟨y3O, hEvalMm, hY3OSh, hY3ONN⟩ :=
                      evalCoreMatmulVal_exists_2d scaleBits a3O b3O m k n hShA3O hShB3O
                        ⟨hMGe, hMLe⟩ ⟨hKGe, hKLe⟩ ⟨hNGe, hNLe⟩ hFin hNz
                    have hProdY : shapeProd [m, n] = shapeProd y3O.shape := by
                      rw [hY3OSh]; simp [shapeProd]
                    let yOnnx : TensorVal UInt16 := {
                      shape := [m, n]
                      data := fun idx => y3O.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProdY⟩
                    }
                    have hYOnnxNN : ∀ idx, isF16NaN (yOnnx.data idx) = false :=
                      fun idx => hY3ONN _
                    have hTvMkEq : ∀ {s1 s2 : List Nat} (hs : s1 = s2)
                        (d1 : Fin (shapeProd s1) → UInt16) (d2 : Fin (shapeProd s2) → UInt16),
                        (∀ i : Fin (shapeProd s1), d1 i = d2 ⟨i.val, hs ▸ i.isLt⟩) →
                        (⟨s1, d1⟩ : TensorVal UInt16) = ⟨s2, d2⟩ := by
                      intro s1 s2 hs d1 d2 hd
                      subst hs; congr 1; funext i; exact hd i
                    have hLiftY : y3O = liftOnnxToCoreTensorVal yOnnx := by
                      cases y3O with
                      | mk sh3 d3 =>
                        dsimp only at hY3OSh
                        subst hY3OSh
                        dsimp only [liftOnnxToCoreTensorVal, yOnnx]
                        have hShEq : ([1, m, n] : List Nat) = onnxShapeToCoreShape [m, n] := hCoreShY.symm
                        exact hTvMkEq hShEq _ _ (fun _ => rfl)
                    let outName := nd.outputs[0]!
                    have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
                      rw [← hRel.1 outName]; exact hNotDup
                    have hEvalGemm2 : evalOnnxGemm envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) := by
                      unfold evalOnnxGemm
                      simp only [hArity, hAttrs, hMode, hNoC,
                        hOutNonEmpty, outName, hNotDupOnnx, Bool.false_eq_true, ↓reduceIte,
                        hOnnxA, hOnnxB]
                      split
                      · rename_i m_o k_o kB_o n_o hAO hBO
                        have hA2 : [m_o, k_o] = [m, k] := hAO.symm.trans hShA
                        have hB2 : [kB_o, n_o] = [k, n] := hBO.symm.trans hShB
                        have hmEq : m_o = m := by injection hA2
                        have hkEq : k_o = k := by injection hA2 with _ hA3; injection hA3
                        have hkBEq : kB_o = k := by injection hB2
                        have hnEq : n_o = n := by injection hB2 with _ hB3; injection hB3
                        rcases hmEq.symm with rfl; rcases hkEq.symm with rfl; rcases hkBEq.symm with rfl; rcases hnEq.symm with rfl
                        simp only [hGuard, ↓reduceDIte]
                        have hA3Eq : ∀ (hP : ∀ idx : Fin (shapeProd [1, m, k]), idx.val < shapeProd tvA.shape),
                            (⟨[1, m, k], fun idx => tvA.data ⟨idx.val, hP idx⟩⟩ : TensorVal UInt16) = a3O := by
                          intro hP
                          dsimp only [a3O, liftOnnxToCoreTensorVal]
                          have hEq : ([1, m, k] : List Nat) = onnxShapeToCoreShape tvA.shape := by
                            rw [hShA, hCoreShA]
                          exact hTvMkEq hEq _ _ (fun _ => rfl)
                        have hB3Eq : ∀ (hP : ∀ idx : Fin (shapeProd [1, k, n]), idx.val < shapeProd tvB.shape),
                            (⟨[1, k, n], fun idx => tvB.data ⟨idx.val, hP idx⟩⟩ : TensorVal UInt16) = b3O := by
                          intro hP
                          dsimp only [b3O, liftOnnxToCoreTensorVal]
                          have hEq : ([1, k, n] : List Nat) = onnxShapeToCoreShape tvB.shape := by
                            rw [hShB, hCoreShB]
                          exact hTvMkEq hEq _ _ (fun _ => rfl)
                        rw [hA3Eq, hB3Eq, hEvalMm]
                        simp only [hY3OSh, ↓reduceDIte, pure, Except.pure]
                        rfl
                      · rename_i hContra
                        exact False.elim (hContra m k k n hShA hShB)
                    have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
                        .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv) := by
                      unfold evalOnnxNode
                      simp only [bind, Except.bind, pure, Except.pure, hDomOk, hDisj, hDisjQ, hDisjD,
                        hOpGemm, hNotQuantW, hEvalGemm2, Bool.false_eq_true, ↓reduceIte]
                    let coreNdDef : IRNode CoreOp := {
                      name := if nd.name.isEmpty then outName else nd.name
                      op := .matmul false false scaleBits
                      inputs := #[aVid, bVid]
                      outputs := #[(nextVid, { shape := #[1, m, n], dtype := .fp16 })]
                    }
                    have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore [coreNdDef] =
                        some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
                      rw [← hLiftY]
                      have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef
                        [liftFp16Tensor a3O, liftFp16Tensor b3O] nextVid _ y3O rfl
                        (by simp [coreNdDef, lookupAll, a3O, b3O, hCoreA, hCoreB])
                        (by simp [coreNdDef, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
                              coreFp16QuantEvalCompute, unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor,
                              coreFp16EvalCompute, hEvalMm])
                        (by simpa using hY3OSh)
                      simp [evalNodes, hNd]
                    have hOutDimsOnnx : (onnxShapeToDims? [m, n]).isSome = true := by
                      rw [onnxShapeToDims?_eq_logicalToDims?_core, hCoreShY]
                      unfold logicalToDims?
                      simp [show m > 0 by omega, show n > 0 by omega]
                    exact lowerOnnxNodeResult_single (emitted := [coreNdDef]) (envMid := envCore)
                      (outShape := [m, n]) hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl)
                      rfl hOutDimsOnnx hNotDupOnnx hEvalNd hEvalOnnxStep
                      (fun _ =>
                        ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore [coreNdDef]
                                  (fun x hx a hOp => by simp only [List.mem_singleton] at hx; subst hx; cases hOp)]
                            exact hEvalOnnxStep,
                         hYOnnxNN⟩)

end Vane.Proofs.E2E
