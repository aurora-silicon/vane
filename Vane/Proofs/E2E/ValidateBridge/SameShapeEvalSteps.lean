module

public import Vane.Proofs.E2E.ValidateBridge.ShapePreservation

public section

/-!
# `SameShapeAndConst` and single/pair node evaluation steps. (`Vane.Proofs.E2E.ValidateBridge.SameShapeEvalSteps`)
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Ane
open Vane.Lut
open Vane.Pool
open Vane.Backend.LayoutSelect
open Vane.Backend.ValidateCoreToAne
open Vane.UnifiedChain
open Vane.Spec
open Vane.Float16
open Vane.Tiling


/-- Shape, fp16-tag, and constant-equality invariant linking `onnxCoreQuantSem` and
    `coreFp16QuantSem` environments along any `extractCoreDagNodes`-accepted graph. -/
@[expose]
def SameShapeAndConst (envS : CoreShapeEnv) (cEnv : CoreConstEnv) (qEnv : CoreQuantEnv)
    (envO envC : Env CoreQuantScalar) : Prop :=
  ∀ v,
    (envO v = none ∧ envC v = none) ∨
    ∃ tO tC, envO v = some tO ∧ envC v = some tC ∧
      tO.shape = tC.shape ∧
      ((lookupLogicalShape envS v).isSome = true → IsFp16Val tO ∧ IsFp16Val tC) ∧
      (((lookupCoreConst cEnv v).isSome = true ∨ (lookupCoreQuant qEnv v).isSome = true) → tO = tC) ∧
      ((lookupCoreConst cEnv v).isSome = true → IsFp16Val tO ∧ IsFp16Val tC)

theorem sameShapeAndConst_lookup {envS : CoreShapeEnv} {cEnv : CoreConstEnv}
    {qEnv : CoreQuantEnv} {envO envC : Env CoreQuantScalar}
    (hInv : SameShapeAndConst envS cEnv qEnv envO envC) {v : ValueId} {tO : TensorVal CoreQuantScalar}
    (hO : envO v = some tO) :
    ∃ tC, envC v = some tC ∧ tO.shape = tC.shape ∧
      ((lookupLogicalShape envS v).isSome = true → IsFp16Val tO ∧ IsFp16Val tC) ∧
      (((lookupCoreConst cEnv v).isSome = true ∨ (lookupCoreQuant qEnv v).isSome = true) → tO = tC) := by
  rcases hInv v with ⟨hN, _⟩ | ⟨tO', tC, hO', hC, hSh, hFp, hEq, _⟩
  · rw [hN] at hO; cases hO
  · rw [hO] at hO'; cases hO'; exact ⟨tC, hC, hSh, hFp, hEq⟩

private theorem sameShapeAndConst_lookup_fp16_or_const {envS : CoreShapeEnv} {cEnv : CoreConstEnv}
    {qEnv : CoreQuantEnv} {envO envC : Env CoreQuantScalar}
    (hInv : SameShapeAndConst envS cEnv qEnv envO envC) {v : ValueId} {tO : TensorVal CoreQuantScalar}
    (hO : envO v = some tO)
    (hMem : (lookupLogicalShape envS v).isSome = true ∨ (lookupCoreConst cEnv v).isSome = true) :
    ∃ tC, envC v = some tC ∧ tO.shape = tC.shape ∧ IsFp16Val tO ∧ IsFp16Val tC := by
  rcases hInv v with ⟨hN, _⟩ | ⟨tO', tC, hO', hC, hSh, hFpS, _, hFpC⟩
  · rw [hN] at hO; cases hO
  · rw [hO] at hO'; cases hO'
    rcases hMem with hS | hC'
    · obtain ⟨h1, h2⟩ := hFpS hS; exact ⟨tC, hC, hSh, h1, h2⟩
    · obtain ⟨h1, h2⟩ := hFpC hC'; exact ⟨tC, hC, hSh, h1, h2⟩

theorem sameShapeAndConst_set_fp16 {envS : CoreShapeEnv} {cEnv : CoreConstEnv}
    {qEnv : CoreQuantEnv} {envO envC : Env CoreQuantScalar}
    (hInv : SameShapeAndConst envS cEnv qEnv envO envC)
    {outId : ValueId} {outLog : List Nat} {outD : TensorDims}
    {yO yC : TensorVal CoreQuantScalar}
    (hFreshC : (lookupCoreConst cEnv outId).isSome = false)
    (hFreshQ : (lookupCoreQuant qEnv outId).isSome = false)
    (hSh : yO.shape = yC.shape) (hFpO : IsFp16Val yO) (hFpC : IsFp16Val yC) :
    SameShapeAndConst ((outId, outLog, outD) :: envS) cEnv qEnv
      (Env.set envO outId yO) (Env.set envC outId yC) := by
  intro v
  by_cases hEq : v = outId
  · subst hEq
    refine Or.inr ⟨yO, yC, by simp [Env.set], by simp [Env.set], hSh, fun _ => ⟨hFpO, hFpC⟩, fun h => ?_, fun hc => ?_⟩
    · rcases h with hc | hq
      · rw [hFreshC] at hc; cases hc
      · rw [hFreshQ] at hq; cases hq
    · rw [hFreshC] at hc; cases hc
  · have hNe : (outId == v) = false := beq_false_of_ne (Ne.symm hEq)
    rcases hInv v with ⟨hNO, hNC⟩ | ⟨tO, tC, hO, hC, hS, hF, hE, hFC⟩
    · exact Or.inl ⟨by simp [Env.set, hEq, hNO], by simp [Env.set, hEq, hNC]⟩
    · refine Or.inr ⟨tO, tC, by simp [Env.set, hEq, hO], by simp [Env.set, hEq, hC], hS, ?_, hE, hFC⟩
      intro hl; unfold lookupLogicalShape at hl; rw [hNe] at hl; exact hF hl

theorem sameShapeAndConst_set_eq {envS : CoreShapeEnv} {cEnv : CoreConstEnv}
    {qEnv : CoreQuantEnv} {envO envC : Env CoreQuantScalar}
    (hInv : SameShapeAndConst envS cEnv qEnv envO envC)
    {outId : ValueId} {y : TensorVal CoreQuantScalar}
    {cEnv' : CoreConstEnv} {qEnv' : CoreQuantEnv}
    (hFreshS : (lookupLogicalShape envS outId).isSome = false)
    (hC' : ∀ v, v ≠ outId → (lookupCoreConst cEnv' v).isSome = (lookupCoreConst cEnv v).isSome)
    (hQ' : ∀ v, v ≠ outId → (lookupCoreQuant qEnv' v).isSome = (lookupCoreQuant qEnv v).isSome)
    (hFpCOut : (lookupCoreConst cEnv' outId).isSome = true → IsFp16Val y) :
    SameShapeAndConst envS cEnv' qEnv' (Env.set envO outId y) (Env.set envC outId y) := by
  intro v
  by_cases hEq : v = outId
  · subst hEq
    refine Or.inr ⟨y, y, by simp [Env.set], by simp [Env.set], rfl, fun hl => ?_, fun _ => rfl, fun hc => ⟨hFpCOut hc, hFpCOut hc⟩⟩
    rw [hFreshS] at hl; cases hl
  · rcases hInv v with ⟨hNO, hNC⟩ | ⟨tO, tC, hO, hC, hS, hF, hE, hFC⟩
    · exact Or.inl ⟨by simp [Env.set, hEq, hNO], by simp [Env.set, hEq, hNC]⟩
    · refine Or.inr ⟨tO, tC, by simp [Env.set, hEq, hO], by simp [Env.set, hEq, hC], hS, hF, ?_, ?_⟩
      · rw [hC' v hEq, hQ' v hEq]; exact hE
      · rw [hC' v hEq]; exact hFC

theorem lookupAll_sameShape_fp16 {envS : CoreShapeEnv} {cEnv : CoreConstEnv}
    {qEnv : CoreQuantEnv} {envO envC : Env CoreQuantScalar}
    (hInv : SameShapeAndConst envS cEnv qEnv envO envC)
    {ids : List ValueId} {tsO : List (TensorVal CoreQuantScalar)}
    (hAllS : ∀ v ∈ ids, (lookupLogicalShape envS v).isSome = true ∨ (lookupCoreConst cEnv v).isSome = true)
    (hLu : lookupAll envO ids = some tsO) :
    ∃ tsC, lookupAll envC ids = some tsC ∧
      tsO.map (·.shape) = tsC.map (·.shape) ∧
      (∀ t ∈ tsO, IsFp16Val t) ∧ (∀ t ∈ tsC, IsFp16Val t) := by
  induction ids generalizing tsO with
  | nil =>
    unfold lookupAll at hLu; cases hLu
    exact ⟨[], rfl, rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | cons v rest ih =>
    unfold lookupAll at hLu ⊢
    cases hv : envO v with
    | none => rw [hv] at hLu; cases hLu
    | some tO =>
      rw [hv] at hLu
      cases hr : lookupAll envO rest with
      | none => rw [hr] at hLu; cases hLu
      | some restO =>
        rw [hr] at hLu; cases hLu
        obtain ⟨tC, htC, hSh, hFpO, hFpC⟩ :=
          sameShapeAndConst_lookup_fp16_or_const hInv hv (hAllS v List.mem_cons_self)
        obtain ⟨restC, hRestC, hRestSh, hRFpO, hRFpC⟩ :=
          ih (fun u hu => hAllS u (List.mem_cons_of_mem _ hu)) hr
        rw [htC, hRestC]
        refine ⟨tC :: restC, rfl, by simp [hSh, hRestSh], ?_, ?_⟩
        · intro t ht; rcases List.mem_cons.mp ht with rfl | hm; exact hFpO; exact hRFpO t hm
        · intro t ht; rcases List.mem_cons.mp ht with rfl | hm; exact hFpC; exact hRFpC t hm

theorem resolveCoreConcatInputs_mem_and_qEnv
    {allowLogical : Bool} {envS : CoreShapeEnv} {cEnv : CoreConstEnv} {aEnv : CoreAliasEnv} :
    ∀ {mat mat' : CoreMatState} {nid nid' : ValueId} {ids rIns : List ValueId}
      {ps : List (List Nat × TensorDims)},
      resolveCoreConcatInputs allowLogical envS cEnv aEnv mat nid ids = some (rIns, ps, mat', nid') →
      (∀ v ∈ ids, (lookupLogicalShape envS v).isSome = true ∨ (lookupCoreConst cEnv v).isSome = true) ∧
      mat'.qEnv = mat.qEnv
  | _, _, _, _, [], _, _, h => by
    unfold resolveCoreConcatInputs at h; cases h
    exact ⟨(fun _ hm => by cases hm), rfl⟩
  | mat, mat', nid, nid', iv :: rest, rIns, ps, h => by
    unfold resolveCoreConcatInputs at h
    cases hS : lookupLogicalShape envS iv with
    | some p =>
      rw [hS] at h; dsimp only at h
      cases hR : resolveCoreConcatInputs allowLogical envS cEnv aEnv mat nid rest with
      | none => rw [hR] at h; cases h
      | some r =>
        rcases r with ⟨rRest, pRest, matR, nidR⟩
        rw [hR] at h; cases h
        obtain ⟨hMemR, hQR⟩ := resolveCoreConcatInputs_mem_and_qEnv hR
        refine ⟨fun u hu => ?_, hQR⟩
        rcases List.mem_cons.mp hu with rfl | hm
        · exact Or.inl (by simp [hS])
        · exact hMemR u hm
    | none =>
      rw [hS] at h; dsimp only at h
      cases hC : lookupCoreConst cEnv iv with
      | none => rw [hC] at h; cases h
      | some cEnt =>
        rw [hC] at h; dsimp only at h
        cases hD : (if allowLogical then logicalToDims? cEnt.1 else parseDims4DList? cEnt.1) with
        | none => rw [hD] at h; cases h
        | some cDims =>
          rw [hD] at h; dsimp only at h
          split at h
          · cases hR : resolveCoreConcatInputs allowLogical envS cEnv aEnv
                (bindStaticConst mat iv cDims cEnt.2 nid).2.1
                (bindStaticConst mat iv cDims cEnt.2 nid).2.2 rest with
            | none => rw [hR] at h; cases h
            | some r =>
              rcases r with ⟨rRest, pRest, matR, nidR⟩
              rw [hR] at h; cases h
              obtain ⟨hMemR, hQR⟩ := resolveCoreConcatInputs_mem_and_qEnv hR
              have hBindQ : (bindStaticConst mat iv cDims cEnt.2 nid).2.1.qEnv = mat.qEnv := by
                unfold bindStaticConst; split <;> rfl
              refine ⟨fun u hu => ?_, hQR.trans hBindQ⟩
              rcases List.mem_cons.mp hu with rfl | hm
              · exact Or.inr (by simp [hC])
              · exact hMemR u hm
          · cases h

theorem evalNode_single_elim {α : Type} {sem : OpSemantics CoreOp α}
    {env env' : Env α} {nd : IRNode CoreOp} {outId : ValueId} {outTy : TensorType}
    (hOut : nd.outputs.toList = [(outId, outTy)])
    (hEval : evalNode sem env nd = some env') :
    ∃ ins y, lookupAll env nd.inputs.toList = some ins ∧
      sem.evalOp nd.op ins [outTy] = some [y] ∧
      y.shape = outTy.shape.toList ∧
      env' = Env.set env outId y := by
  unfold evalNode at hEval
  cases hIn : lookupAll env nd.inputs.toList with
  | none => rw [hIn] at hEval; cases hEval
  | some ins =>
    rw [hIn] at hEval; dsimp only at hEval
    have hMap : nd.outputs.toList.map Prod.snd = [outTy] := by rw [hOut]; rfl
    rw [hMap] at hEval
    cases hOp : sem.evalOp nd.op ins [outTy] with
    | none => rw [hOp] at hEval; cases hEval
    | some ys =>
      rw [hOp] at hEval; dsimp only at hEval
      have hLen := sem.evalOp_len nd.op ins [outTy] ys hOp
      cases ys with
      | nil => cases hLen
      | cons y rest =>
        cases rest with
        | cons _ _ => cases hLen
        | nil =>
          rw [hOut] at hEval
          simp only [shapesMatch, Bool.and_true] at hEval
          split at hEval
          · rename_i hSh
            simp only [bindOutputs, Option.some.injEq] at hEval
            exact ⟨ins, y, rfl, hOp, beq_iff_eq.mp hSh, hEval.symm⟩
          · cases hEval

theorem evalNode_single_intro {α : Type} {sem : OpSemantics CoreOp α}
    {env : Env α} {nd : IRNode CoreOp} {outId : ValueId} {outTy : TensorType}
    {ins : List (TensorVal α)} {y : TensorVal α}
    (hOut : nd.outputs.toList = [(outId, outTy)])
    (hIn : lookupAll env nd.inputs.toList = some ins)
    (hOp : sem.evalOp nd.op ins [outTy] = some [y])
    (hSh : y.shape = outTy.shape.toList) :
    evalNode sem env nd = some (Env.set env outId y) := by
  unfold evalNode
  rw [hIn]; dsimp only
  have hMap : nd.outputs.toList.map Prod.snd = [outTy] := by rw [hOut]; rfl
  rw [hMap, hOp]; dsimp only; rw [hOut]
  simp only [shapesMatch, hSh, beq_self_eq_true, Bool.and_true, ↓reduceIte, bindOutputs]

theorem evalNodes_lookup_single {α : Type} {env : Env α} {v : ValueId}
    {ins : List (TensorVal α)} (h : lookupAll env [v] = some ins) :
    ∃ t, env v = some t ∧ ins = [t] := by
  unfold lookupAll at h
  cases hv : env v with
  | none => rw [hv] at h; cases h
  | some t => rw [hv] at h; cases h; exact ⟨t, rfl, rfl⟩

theorem evalNodes_lookup_pair {α : Type} {env : Env α} {v1 v2 : ValueId}
    {ins : List (TensorVal α)} (h : lookupAll env [v1, v2] = some ins) :
    ∃ t1 t2, env v1 = some t1 ∧ env v2 = some t2 ∧ ins = [t1, t2] := by
  unfold lookupAll at h
  cases h1 : env v1 with
  | none => rw [h1] at h; cases h
  | some t1 =>
    rw [h1] at h
    unfold lookupAll at h
    cases h2 : env v2 with
    | none => rw [h2] at h; cases h
    | some t2 => rw [h2] at h; cases h; exact ⟨t1, t2, rfl, rfl, rfl⟩

theorem evalNodes_lookup_triple {α : Type} {env : Env α} {v1 v2 v3 : ValueId}
    {ins : List (TensorVal α)} (h : lookupAll env [v1, v2, v3] = some ins) :
    ∃ t1 t2 t3, env v1 = some t1 ∧ env v2 = some t2 ∧ env v3 = some t3 ∧ ins = [t1, t2, t3] := by
  unfold lookupAll at h
  cases h1 : env v1 with
  | none => rw [h1] at h; cases h
  | some t1 =>
    rw [h1] at h
    unfold lookupAll at h
    cases h2 : env v2 with
    | none => rw [h2] at h; cases h
    | some t2 =>
      rw [h2] at h
      unfold lookupAll at h
      cases h3 : env v3 with
      | none => rw [h3] at h; cases h
      | some t3 => rw [h3] at h; cases h; exact ⟨t1, t2, t3, rfl, rfl, rfl, rfl⟩

theorem unliftFp16Tensors_single {t : TensorVal CoreQuantScalar} {tF : TensorVal UInt16}
    (h : unliftFp16Tensor? t = some tF) :
    unliftFp16Tensors? [t] = some [tF] := by
  simp [unliftFp16Tensors?, h]

private theorem unliftFp16Tensors_pair {t1 t2 : TensorVal CoreQuantScalar}
    {t1F t2F : TensorVal UInt16}
    (h1 : unliftFp16Tensor? t1 = some t1F) (h2 : unliftFp16Tensor? t2 = some t2F) :
    unliftFp16Tensors? [t1, t2] = some [t1F, t2F] := by
  simp [unliftFp16Tensors?, h1, h2]

private theorem unliftFp16Tensors_pair_elim {t1 t2 : TensorVal CoreQuantScalar}
    {tsF : List (TensorVal UInt16)} (h : unliftFp16Tensors? [t1, t2] = some tsF) :
    ∃ t1F t2F, unliftFp16Tensor? t1 = some t1F ∧ unliftFp16Tensor? t2 = some t2F ∧
      tsF = [t1F, t2F] := by
  unfold unliftFp16Tensors? at h
  cases h1 : unliftFp16Tensor? t1 with
  | none => rw [h1] at h; cases h
  | some t1F =>
    rw [h1] at h
    unfold unliftFp16Tensors? at h
    cases h2 : unliftFp16Tensor? t2 with
    | none => rw [h2] at h; cases h
    | some t2F => rw [h2] at h; cases h; exact ⟨t1F, t2F, rfl, rfl, rfl⟩

theorem eval_single_compute_step
    {name : String} {op : CoreOp} {inputs : Array ValueId} {outputs : Array (ValueId × TensorType)}
    {outId : ValueId} {outTy : TensorType} {inId : ValueId}
    {outLog : List Nat} {outD : TensorDims}
    {envS : CoreShapeEnv} {cEnv : CoreConstEnv} {qEnv : CoreQuantEnv}
    {envO envC : Env CoreQuantScalar} {yO : TensorVal CoreQuantScalar}
    (hOutList : outputs.toList = [(outId, outTy)])
    (hInList : inputs.toList = [inId])
    (hInS : (lookupLogicalShape envS inId).isSome = true)
    (hFreshC : (lookupCoreConst cEnv outId).isSome = false)
    (hFreshQ : (lookupCoreQuant qEnv outId).isSome = false)
    (hInv : SameShapeAndConst envS cEnv qEnv envO envC)
    (hLuO : lookupAll envO inputs.toList = some insO)
    (hOpO : onnxCoreQuantSem.evalOp op insO [outTy] = some [yO])
    (hYShTy : yO.shape = outTy.shape.toList)
    (hStep : ∀ (xO xC yOF : TensorVal UInt16),
      xO.shape = xC.shape →
      onnxCoreEvalCompute op [xO] [outTy] = some [yOF] →
      ∃ yCF, coreFp16EvalCompute op [xC] [outTy] = some [yCF] ∧ yOF.shape = yCF.shape)
    (hIsComp : ∀ (xO : TensorVal CoreQuantScalar) (xOF : TensorVal UInt16),
      unliftFp16Tensor? xO = some xOF →
      onnxCoreQuantSem.evalOp op [xO] [outTy] =
        (onnxCoreEvalCompute op [xOF] [outTy]).map (·.map liftFp16Tensor) ∧
      coreFp16QuantSem.evalOp op [xO] [outTy] =
        (coreFp16EvalCompute op [xOF] [outTy]).map (·.map liftFp16Tensor)) :
    ∃ envC', evalNode coreFp16QuantSem envC ⟨name, op, inputs, outputs⟩ = some envC' ∧
      SameShapeAndConst ((outId, outLog, outD) :: envS) cEnv qEnv
        (Env.set envO outId yO) envC' := by
  rw [hInList] at hLuO
  obtain ⟨xO, hxO, rfl⟩ := evalNodes_lookup_single hLuO
  obtain ⟨xC, hxC, hShX, hFp, _⟩ := sameShapeAndConst_lookup hInv hxO
  obtain ⟨hFpXO, hFpXC⟩ := hFp hInS
  obtain ⟨xOF, hUnO, hShO⟩ := unliftFp16Tensor_some_of_isFp16 hFpXO
  obtain ⟨xCF, hUnC, hShC⟩ := unliftFp16Tensor_some_of_isFp16 hFpXC
  rw [(hIsComp xO xOF hUnO).1] at hOpO
  simp only [Option.map_eq_some_iff] at hOpO
  rcases hOpO with ⟨ysOF, hCompO, hMapO⟩
  cases ysOF with
  | nil => cases hMapO
  | cons yOF rest =>
    cases rest with
    | cons _ _ => cases hMapO
    | nil =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hMapO
      subst hMapO
      obtain ⟨yCF, hCompC, hYSh⟩ := hStep xOF xCF yOF (by rw [hShO, hShX, hShC]) hCompO
      have hLuC : lookupAll envC inputs.toList = some [xC] := by
        rw [hInList]; simp [lookupAll, hxC]
      have hOpC : coreFp16QuantSem.evalOp op [xC] [outTy] = some [liftFp16Tensor yCF] := by
        rw [(hIsComp xC xCF hUnC).2, hCompC]; rfl
      refine ⟨Env.set envC outId (liftFp16Tensor yCF),
        evalNode_single_intro hOutList hLuC hOpC (by simpa [liftFp16Tensor, hYSh] using hYShTy),
        sameShapeAndConst_set_fp16 hInv hFreshC hFreshQ (by simpa [liftFp16Tensor] using hYSh)
          (isFp16Val_liftFp16Tensor _) (isFp16Val_liftFp16Tensor _)⟩

theorem unary_extract_guard_elim {α : Type}
    {allowLogical : Bool} {outTy : TensorType} {inputs : Array ValueId} {envS : CoreShapeEnv}
    {guard : Bool}
    {k : TensorDims → ValueId → List Nat → TensorDims → Option α} {res : α}
    (h : (if (outTy.dtype != .fp16) = true then none
          else match (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
          | none => none
          | some outD =>
            if guard = true then none
            else match inputs.toList with
              | [inId] => match lookupLogicalShape envS inId with
                | some (inLog, inDims) => k outD inId inLog inDims
                | none => none
              | _ => none) = some res) :
    ∃ outD inId inLog inDims,
      guard = false ∧ inputs.toList = [inId] ∧ lookupLogicalShape envS inId = some (inLog, inDims) ∧
      k outD inId inLog inDims = some res := by
  split at h; · cases h
  cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
  | none => rw [hOD] at h; cases h
  | some outD =>
    rw [hOD] at h; dsimp only at h
    cases hG : guard with
    | true => simp [hG] at h
    | false =>
      simp only [hG, Bool.false_eq_true, ↓reduceIte] at h
      cases hIL : inputs.toList with
      | nil => rw [hIL] at h; cases h
      | cons inId r1 =>
        cases r1 with
        | cons _ _ => rw [hIL] at h; cases h
        | nil =>
          rw [hIL] at h; dsimp only at h
          cases hInS : lookupLogicalShape envS inId with
          | none => rw [hInS] at h; cases h
          | some p =>
            rcases p with ⟨inLog, inDims⟩
            rw [hInS] at h
            exact ⟨outD, inId, inLog, inDims, rfl, rfl, hInS, h⟩

theorem unary_in_extract_elim {α : Type}
    {allowLogical : Bool} {outTy : TensorType} {inputs : Array ValueId}
    {k : TensorDims → ValueId → Option α} {res : α}
    (h : (if (outTy.dtype != .fp16) = true then none
          else match (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
          | none => none
          | some outD => match inputs.toList with
            | [inId] => k outD inId
            | _ => none) = some res) :
    ∃ outD inId, inputs.toList = [inId] ∧ k outD inId = some res := by
  split at h; · cases h
  cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
  | none => rw [hOD] at h; cases h
  | some outD =>
    rw [hOD] at h; dsimp only at h
    cases hIL : inputs.toList with
    | nil => rw [hIL] at h; cases h
    | cons inId r1 =>
      cases r1 with
      | cons _ _ => rw [hIL] at h; cases h
      | nil => rw [hIL] at h; exact ⟨outD, inId, rfl, h⟩

theorem unary_extract_elim {α : Type}
    {allowLogical : Bool} {outTy : TensorType} {inputs : Array ValueId} {envS : CoreShapeEnv}
    {k : TensorDims → ValueId → List Nat → TensorDims → Option α} {res : α}
    (h : (if (outTy.dtype != .fp16) = true then none
          else match (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
          | none => none
          | some outD => match inputs.toList with
            | [inId] => match lookupLogicalShape envS inId with
              | some (inLog, inDims) => k outD inId inLog inDims
              | none => none
            | _ => none) = some res) :
    ∃ outD inId inLog inDims,
      inputs.toList = [inId] ∧ lookupLogicalShape envS inId = some (inLog, inDims) ∧
      k outD inId inLog inDims = some res := by
  obtain ⟨outD, inId, inLog, inDims, _, hIL, hInS, hK⟩ :=
    unary_extract_guard_elim (guard := false) (by simp only [Bool.false_eq_true, ↓reduceIte]; exact h)
  exact ⟨outD, inId, inLog, inDims, hIL, hInS, hK⟩

theorem conv_parsed_inputs_elim {inputs : Array ValueId} {hasBias : Bool}
    {xId wId : ValueId} {bId? : Option ValueId}
    (h : (match inputs.toList with
          | [xId, wId] => if !hasBias then some (xId, wId, none) else none
          | [xId, wId, bId] => if hasBias then some (xId, wId, some bId) else none
          | _ => none) = some (xId, wId, bId?)) :
    inputs.toList = bId?.elim [xId, wId] (fun bId => [xId, wId, bId]) ∧
    (bId? = none → hasBias = false) ∧
    (∀ bId, bId? = some bId → hasBias = true) := by
  cases hIL : inputs.toList with
  | nil => rw [hIL] at h; cases h
  | cons a r1 =>
    cases r1 with
    | nil => rw [hIL] at h; cases h
    | cons b r2 =>
      cases r2 with
      | nil =>
        rw [hIL] at h; cases hasBias <;> simp at h
        rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, fun _ => rfl, fun _ hc => by cases hc⟩
      | cons c r3 =>
        cases r3 with
        | nil =>
          rw [hIL] at h; cases hasBias <;> simp at h
          rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, (fun hc => by cases hc), fun _ _ => rfl⟩
        | cons _ _ => rw [hIL] at h; cases h

theorem binary_extract_elim {α : Type}
    {allowLogical : Bool} {outTy : TensorType} {inputs : Array ValueId}
    {k : TensorDims → ValueId → ValueId → Option α} {res : α}
    (h : (if (outTy.dtype != .fp16) = true then none
          else match (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
          | none => none
          | some outD => match inputs.toList with
            | [aId, bId] => k outD aId bId
            | _ => none) = some res) :
    ∃ outD aId bId, inputs.toList = [aId, bId] ∧ k outD aId bId = some res := by
  split at h; · cases h
  cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
  | none => rw [hOD] at h; cases h
  | some outD =>
    rw [hOD] at h; dsimp only at h
    cases hIL : inputs.toList with
    | nil => rw [hIL] at h; cases h
    | cons aId r1 =>
      cases r1 with
      | nil => rw [hIL] at h; cases h
      | cons bId r2 =>
        cases r2 with
        | cons _ _ => rw [hIL] at h; cases h
        | nil => rw [hIL] at h; exact ⟨outD, aId, bId, rfl, h⟩

theorem eval_pair_compute_step
    {name : String} {op : CoreOp} {inputs : Array ValueId} {outputs : Array (ValueId × TensorType)}
    {outId : ValueId} {outTy : TensorType} {aId bId : ValueId}
    {outLog : List Nat} {outD : TensorDims}
    {envS : CoreShapeEnv} {cEnv : CoreConstEnv} {qEnv : CoreQuantEnv}
    {envO envC : Env CoreQuantScalar} {insO : List (TensorVal CoreQuantScalar)} {yO : TensorVal CoreQuantScalar}
    (hOutList : outputs.toList = [(outId, outTy)])
    (hInList : inputs.toList = [aId, bId])
    (hAOk : (lookupLogicalShape envS aId).isSome = true ∨ (lookupCoreConst cEnv aId).isSome = true)
    (hBOk : (lookupLogicalShape envS bId).isSome = true ∨ (lookupCoreConst cEnv bId).isSome = true)
    (hFreshC : (lookupCoreConst cEnv outId).isSome = false)
    (hFreshQ : (lookupCoreQuant qEnv outId).isSome = false)
    (hInv : SameShapeAndConst envS cEnv qEnv envO envC)
    (hLuO : lookupAll envO inputs.toList = some insO)
    (hOpO : onnxCoreQuantSem.evalOp op insO [outTy] = some [yO])
    (hYShTy : yO.shape = outTy.shape.toList)
    (hIsComp : ∀ (a b : TensorVal CoreQuantScalar),
      onnxCoreQuantSem.evalOp op [a, b] [outTy] =
        (unliftFp16Tensors? [a, b]).bind (fun insF => (coreFp16EvalCompute op insF [outTy]).map (·.map liftFp16Tensor)) ∧
      coreFp16QuantSem.evalOp op [a, b] [outTy] =
        (unliftFp16Tensors? [a, b]).bind (fun insF => (coreFp16EvalCompute op insF [outTy]).map (·.map liftFp16Tensor)))
    (hStep : ∀ (aO bO aC bC yOF : TensorVal UInt16),
      aO.shape = aC.shape → bO.shape = bC.shape →
      coreFp16EvalCompute op [aO, bO] [outTy] = some [yOF] →
      ∃ yCF, coreFp16EvalCompute op [aC, bC] [outTy] = some [yCF] ∧ yOF.shape = yCF.shape) :
    ∃ envC', evalNode coreFp16QuantSem envC ⟨name, op, inputs, outputs⟩ = some envC' ∧
      SameShapeAndConst ((outId, outLog, outD) :: envS) cEnv qEnv
        (Env.set envO outId yO) envC' := by
  rw [hInList] at hLuO
  obtain ⟨aO, bO, haO, hbO, rfl⟩ := evalNodes_lookup_pair hLuO
  obtain ⟨aC, haC, hShA, hFpA, hEqA⟩ := sameShapeAndConst_lookup hInv haO
  obtain ⟨bC, hbC, hShB, hFpB, hEqB⟩ := sameShapeAndConst_lookup hInv hbO
  rw [(hIsComp aO bO).1] at hOpO
  cases hUn : unliftFp16Tensors? [aO, bO] with
  | none => rw [hUn] at hOpO; cases hOpO
  | some insF =>
    rw [hUn] at hOpO
    obtain ⟨aOF, bOF, hUnAO, hUnBO, rfl⟩ := unliftFp16Tensors_pair_elim hUn
    obtain ⟨_, hShAO⟩ := unliftFp16Tensor_some_elim hUnAO
    obtain ⟨_, hShBO⟩ := unliftFp16Tensor_some_elim hUnBO
    have haCF : ∃ aCF, unliftFp16Tensor? aC = some aCF ∧ aOF.shape = aCF.shape := by
      rcases hAOk with hS | hC
      · obtain ⟨_, hFpAC⟩ := hFpA hS
        obtain ⟨aCF, hUnAC, hShAC⟩ := unliftFp16Tensor_some_of_isFp16 hFpAC
        exact ⟨aCF, hUnAC, by rw [hShAO, hShA, hShAC]⟩
      · rw [← hEqA (Or.inl hC)]; exact ⟨aOF, hUnAO, rfl⟩
    have hbCF : ∃ bCF, unliftFp16Tensor? bC = some bCF ∧ bOF.shape = bCF.shape := by
      rcases hBOk with hS | hC
      · obtain ⟨_, hFpBC⟩ := hFpB hS
        obtain ⟨bCF, hUnBC, hShBC⟩ := unliftFp16Tensor_some_of_isFp16 hFpBC
        exact ⟨bCF, hUnBC, by rw [hShBO, hShB, hShBC]⟩
      · rw [← hEqB (Or.inl hC)]; exact ⟨bOF, hUnBO, rfl⟩
    obtain ⟨aCF, hUnAC, hShA'⟩ := haCF
    obtain ⟨bCF, hUnBC, hShB'⟩ := hbCF
    simp only [Option.bind_some, Option.map_eq_some_iff] at hOpO
    rcases hOpO with ⟨ysOF, hCompO, hMapO⟩
    cases ysOF with
    | nil => cases hMapO
    | cons yOF rest =>
      cases rest with
      | cons _ _ => cases hMapO
      | nil =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hMapO
        subst hMapO
        obtain ⟨yCF, hCompC, hYSh⟩ := hStep aOF bOF aCF bCF yOF hShA' hShB' hCompO
        refine ⟨Env.set envC outId (liftFp16Tensor yCF),
          evalNode_single_intro hOutList (ins := [aC, bC]) (by dsimp only; rw [hInList]; simp [lookupAll, haC, hbC])
            (by dsimp only; rw [(hIsComp aC bC).2, unliftFp16Tensors_pair hUnAC hUnBC]; simp only [Option.bind_some, hCompC]; rfl)
            (by simpa [liftFp16Tensor, hYSh] using hYShTy),
          sameShapeAndConst_set_fp16 hInv hFreshC hFreshQ (by simpa [liftFp16Tensor] using hYSh)
            (isFp16Val_liftFp16Tensor _) (isFp16Val_liftFp16Tensor _)⟩

theorem evalNode_unary_view_of_extracted
    {name : String} {op : CoreOp} {inputs : Array ValueId} {outputs : Array (ValueId × TensorType)}
    {outId : ValueId} {outTy : TensorType} {inId : ValueId}
    {outLog : List Nat} {outD : TensorDims}
    {envS : CoreShapeEnv} {cEnv : CoreConstEnv} {qEnv : CoreQuantEnv}
    {envO envC : Env CoreQuantScalar} {insO : List (TensorVal CoreQuantScalar)} {yO : TensorVal CoreQuantScalar}
    {f : TensorVal CoreQuantScalar → Option (TensorVal CoreQuantScalar)}
    (hOutList : outputs.toList = [(outId, outTy)])
    (hInList : inputs.toList = [inId])
    (hInS : (lookupLogicalShape envS inId).isSome = true)
    (hFreshC : (lookupCoreConst cEnv outId).isSome = false)
    (hFreshQ : (lookupCoreQuant qEnv outId).isSome = false)
    (hInv : SameShapeAndConst envS cEnv qEnv envO envC)
    (hLuO : lookupAll envO inputs.toList = some insO)
    (hOpO : onnxCoreQuantSem.evalOp op insO [outTy] = some [yO])
    (hYShTy : yO.shape = outTy.shape.toList)
    (hEvalView : ∀ x : TensorVal CoreQuantScalar,
      onnxCoreQuantSem.evalOp op [x] [outTy] = (f x).map (fun y => [y]) ∧
      coreFp16QuantSem.evalOp op [x] [outTy] = (f x).map (fun y => [y]))
    (hViewSameShape : ∀ {xO xC yO' : TensorVal CoreQuantScalar},
      xO.shape = xC.shape → IsFp16Val xO → IsFp16Val xC → f xO = some yO' →
      ∃ yC, f xC = some yC ∧ yO'.shape = yC.shape ∧ IsFp16Val yO' ∧ IsFp16Val yC) :
    ∃ envC', evalNode coreFp16QuantSem envC ⟨name, op, inputs, outputs⟩ = some envC' ∧
      SameShapeAndConst ((outId, outLog, outD) :: envS) cEnv qEnv
        (Env.set envO outId yO) envC' := by
  rw [hInList] at hLuO
  obtain ⟨xO, hxO, rfl⟩ := evalNodes_lookup_single hLuO
  obtain ⟨xC, hxC, hShX, hFp, _⟩ := sameShapeAndConst_lookup hInv hxO
  obtain ⟨hFpXO, hFpXC⟩ := hFp hInS
  rw [(hEvalView xO).1] at hOpO
  simp only [Option.map_eq_some_iff] at hOpO
  rcases hOpO with ⟨yO', hyO', hCons⟩; cases hCons
  obtain ⟨yC, hyC, hYSh, hFpYO, hFpYC⟩ := hViewSameShape hShX hFpXO hFpXC hyO'
  refine ⟨Env.set envC outId yC,
    evalNode_single_intro hOutList (ins := [xC]) (by dsimp only; rw [hInList]; simp [lookupAll, hxC])
      (by dsimp only; rw [(hEvalView xC).2, hyC]; rfl)
      (hYSh.symm.trans hYShTy),
    sameShapeAndConst_set_fp16 hInv hFreshC hFreshQ hYSh hFpYO hFpYC⟩

theorem lookupCoreConst_cons_ne {cEnv : CoreConstEnv} {k v : ValueId}
    {sh : List Nat} {ws : Array UInt16} (hne : v ≠ k) :
    lookupCoreConst ((k, sh, ws) :: cEnv) v = lookupCoreConst cEnv v := by
  simp [lookupCoreConst, beq_false_of_ne (Ne.symm hne)]

theorem lookupCoreQuant_cons_ne {qEnv : CoreQuantEnv} {k v : ValueId}
    {isD : Bool} {sh : List Nat} {qw : QuantConvWeights} (hne : v ≠ k) :
    lookupCoreQuant ((k, isD, sh, qw) :: qEnv) v = lookupCoreQuant qEnv v := by
  simp [lookupCoreQuant, beq_false_of_ne (Ne.symm hne)]

theorem extractCoreConstBinary_qEnv
    {bop : ElemBinaryOp} {outId xId cId : ValueId} {outLog xLog cSh : List Nat}
    {outDims xDims : TensorDims} {cWords : Array UInt16} {constOnLeft : Bool}
    {mat mat1 : CoreMatState} {nid nid1 : ValueId} {nds : List DagAneNode}
    (hCB : extractCoreConstBinary? bop outId outLog outDims xId xLog xDims cId cSh cWords
      constOnLeft mat nid = some (nds, mat1, nid1)) :
    mat1.qEnv = mat.qEnv := by
  unfold extractCoreConstBinary? at hCB
  dsimp only at hCB
  split at hCB; · cases hCB
  split at hCB; · cases hCB
  cases hA1 : alignToLogical? xLog outLog with
  | none => rw [hA1] at hCB; cases hCB
  | some xAlDims =>
    cases hA2 : alignToLogical? cSh outLog with
    | none => rw [hA1, hA2] at hCB; cases hCB
    | some cDims =>
      rw [hA1, hA2] at hCB; dsimp only at hCB
      by_cases h1 : (xAlDims != xDims) = true
      · rw [ite_eq_then h1] at hCB; cases hCB
      · rw [ite_eq_else h1] at hCB
        by_cases h2 : (cWords.size != cDims.c * (cDims.h * cDims.w) ||
            !bcastCompatible (if constOnLeft then cDims else xDims)
              (if constOnLeft then xDims else cDims) outDims) = true
        · rw [ite_eq_then h2] at hCB; cases hCB
        · rw [ite_eq_else h2] at hCB
          cases hU : (if (outDims == xDims && (bop == ElemBinaryOp.add || bop == ElemBinaryOp.sub ||
              bop == ElemBinaryOp.mul || bop == ElemBinaryOp.div)) = true then uniformFiniteF16? cWords else none) with
          | some scBits =>
            rw [hU] at hCB; dsimp only at hCB
            cases bop with
            | add | mul =>
              dsimp only at hCB
              split at hCB
              · exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj hCB)).2).1.symm ▸ rfl
              · cases hCB
            | sub =>
              dsimp only at hCB
              cases constOnLeft with
              | true =>
                by_cases hC1 : (Vane.Spec.Machine.f32ToF16 (f16ToF32Bits scBits) == scBits) = true
                · rw [ite_eq_then hC1] at hCB
                  exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj hCB)).2).1.symm ▸ rfl
                · rw [ite_eq_else hC1] at hCB; cases hCB
              | false =>
                by_cases hC1 : (Vane.Float16.f16IsFinite (Vane.Float16.negF16CanonicalZero scBits) &&
                    Vane.Spec.Machine.f32ToF16 (f16ToF32Bits (Vane.Float16.negF16CanonicalZero scBits)) == Vane.Float16.negF16CanonicalZero scBits) = true
                · rw [ite_eq_then hC1] at hCB
                  exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj hCB)).2).1.symm ▸ rfl
                · rw [ite_eq_else hC1] at hCB; cases hCB
            | div =>
              dsimp only at hCB
              cases hInv : extractNeActOp? (.lut .inverse) with
              | none => rw [hInv] at hCB; cases hCB
              | some invAct =>
                rw [hInv] at hCB; dsimp only at hCB
                cases constOnLeft with
                | false =>
                  by_cases hC1 : ((scBits &&& 0x7fff) != 0 && Vane.Float16.f16IsFinite (invAct.eval scBits) &&
                      Vane.Spec.Machine.f32ToF16 (f16ToF32Bits (invAct.eval scBits)) == invAct.eval scBits) = true
                  · rw [ite_eq_then hC1] at hCB
                    exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj hCB)).2).1.symm ▸ rfl
                  · rw [ite_eq_else hC1] at hCB; cases hCB
                | true =>
                  by_cases hC1 : (Vane.Spec.Machine.f32ToF16 (f16ToF32Bits scBits) == scBits) = true
                  · rw [ite_eq_then hC1] at hCB
                    exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj hCB)).2).1.symm ▸ rfl
                  · rw [ite_eq_else hC1] at hCB; cases hCB
            | min | max => dsimp only at hCB; cases hCB
          | none =>
            rw [hU] at hCB; dsimp only at hCB
            split at hCB; · cases hCB
            have hBindQ : (bindStaticConst mat cId cDims cWords nid).2.1.qEnv = mat.qEnv := by
              unfold bindStaticConst; split <;> rfl
            cases hP : coreBinaryToPeBinOp? bop with
            | some peBin =>
              rw [hP] at hCB; cases hCB; exact hBindQ
            | none =>
              rw [hP] at hCB; dsimp only at hCB
              cases hInv : extractNeActOp? (.lut .inverse) with
              | none => rw [hInv] at hCB; cases hCB
              | some invAct =>
                rw [hInv] at hCB; cases hCB; exact hBindQ


end Vane.Proofs.E2E
