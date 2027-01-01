module

public import Vane.Proofs.E2E.ValidateBridge.SameShapeEvalSteps

public section

/-!
# Node-level and graph-level ONNX-to-core evaluation agreement for extracted nodes. (`Vane.Proofs.E2E.ValidateBridge.NodeAgreement`)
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

private theorem ite_none_elim {α : Type} {c : Bool} {a : Option α} {x : α}
    (h : (if c = true then a else none) = some x) : a = some x := by
  cases c with | true => exact h | false => cases h

private theorem ite_none_then_elim_eq {α : Type} {c : Bool} {a : Option α} {x : α}
    (h : (if c = true then none else a) = some x) : c = false ∧ a = some x := by
  cases c with | true => cases h | false => exact ⟨rfl, h⟩

private theorem ite_none_then_elim {α : Type} {c : Bool} {a : Option α} {x : α}
    (h : (if c = true then none else a) = some x) : a = some x :=
  (ite_none_then_elim_eq h).2

private theorem ite_some_disj {α : Type} {c : Bool} {a b : Option α} {x : α}
    (h : (if c = true then a else b) = some x) : a = some x ∨ b = some x := by
  cases c with | true => exact Or.inl h | false => exact Or.inr h

private theorem list_map_liftFp16_single {ysF : List (TensorVal UInt16)} {yO : TensorVal CoreQuantScalar}
    (hMap : List.map liftFp16Tensor ysF = [yO]) :
    ∃ yF, ysF = [yF] ∧ liftFp16Tensor yF = yO := by
  cases ysF with
  | nil => cases hMap
  | cons yF rest =>
    cases rest with
    | cons _ _ => cases hMap
    | nil =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hMap
      exact ⟨yF, rfl, hMap⟩

private theorem phaseConv_eval_step
    {kh kw sh sw : Nat} {pads : Array Nat} {groups hx vy : Nat} {edgePad hasBias : Bool}
    {act : Conv.ConvActivation} {outTy : TensorType} {bId? : Option ValueId}
    {yO xO xC w bVal : TensorVal CoreQuantScalar} {insO insC : List (TensorVal CoreQuantScalar)}
    (hHB0 : bId? = none → hasBias = false)
    (hHB1 : ∀ bId, bId? = some bId → hasBias = true)
    (hNone : bId? = none → insO = [xO, w] ∧ insC = [xC, w])
    (hSome : ∀ bId, bId? = some bId → insO = [xO, w, bVal] ∧ insC = [xC, w, bVal])
    (hShX : xO.shape = xC.shape) (hFpXO : IsFp16Val xO) (hFpXC : IsFp16Val xC)
    (hOpO' : onnxCoreQuantSem.evalOp (.phaseConv kh kw sh sw pads groups hx vy edgePad hasBias act) insO [outTy] = some [yO]) :
    ∃ yC, coreFp16QuantSem.evalOp (.phaseConv kh kw sh sw pads groups hx vy edgePad hasBias act) insC [outTy] = some [yC] ∧
      yO.shape = yC.shape ∧ IsFp16Val yO ∧ IsFp16Val yC := by
  obtain ⟨xOF, hUnXO, hShXO⟩ := unliftFp16Tensor_some_of_isFp16 hFpXO
  obtain ⟨xCF, hUnXC, hShXC⟩ := unliftFp16Tensor_some_of_isFp16 hFpXC
  have hShXF : xOF.shape = xCF.shape := by rw [hShXO, hShX, hShXC]
  cases bId? with
  | none =>
    obtain ⟨rfl, rfl⟩ := hNone rfl
    have hHB : hasBias = false := hHB0 rfl
    dsimp only [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
      coreFp16QuantEvalCompute, unliftFp16Tensors?] at hOpO'
    dsimp only [coreFp16QuantSem, mkCoreSemantics, coreFp16QuantEvalCompute, unliftFp16Tensors?]
    rw [hUnXO] at hOpO'; rw [hUnXC]
    cases hUnW : unliftFp16Tensor? w with
    | none => rw [hUnW] at hOpO'; cases hOpO'
    | some wF =>
      rw [hUnW] at hOpO'; dsimp only at hOpO' ⊢
      obtain ⟨ysOF, hCompO, hMapO⟩ := Option.map_eq_some_iff.mp hOpO'
      dsimp only [coreFp16EvalCompute] at hCompO
      simp only [hHB, Bool.false_eq_true, ↓reduceIte] at hCompO
      obtain ⟨yOF, rfl, rfl⟩ := list_map_liftFp16_single hMapO
      obtain ⟨yCF, hCompC, hYSh⟩ := evalCorePhaseConvVal_sameShape hShXF hCompO
      refine ⟨liftFp16Tensor yCF, Option.map_eq_some_iff.mpr ⟨[yCF], ?_, rfl⟩,
        hYSh, isFp16Val_liftFp16Tensor _, isFp16Val_liftFp16Tensor _⟩
      dsimp only [coreFp16EvalCompute]; simp only [hHB, Bool.false_eq_true, ↓reduceIte]; exact hCompC
  | some bId =>
    obtain ⟨rfl, rfl⟩ := hSome bId rfl
    have hHB : hasBias = true := hHB1 bId rfl
    dsimp only [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
      coreFp16QuantEvalCompute, unliftFp16Tensors?] at hOpO'
    dsimp only [coreFp16QuantSem, mkCoreSemantics, coreFp16QuantEvalCompute, unliftFp16Tensors?]
    rw [hUnXO] at hOpO'; rw [hUnXC]
    cases hUnW : unliftFp16Tensor? w with
    | none => rw [hUnW] at hOpO'; cases hOpO'
    | some wF =>
      cases hUnB : unliftFp16Tensor? bVal with
      | none => rw [hUnW, hUnB] at hOpO'; cases hOpO'
      | some bF =>
        rw [hUnW, hUnB] at hOpO'; dsimp only at hOpO' ⊢
        obtain ⟨ysOF, hCompO, hMapO⟩ := Option.map_eq_some_iff.mp hOpO'
        dsimp only [coreFp16EvalCompute] at hCompO
        simp only [hHB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hCompO
        obtain ⟨yOF, rfl, rfl⟩ := list_map_liftFp16_single hMapO
        obtain ⟨yCF, hCompC, hYSh⟩ := evalCorePhaseConvVal_sameShape hShXF hCompO
        refine ⟨liftFp16Tensor yCF, Option.map_eq_some_iff.mpr ⟨[yCF], ?_, rfl⟩,
          hYSh, isFp16Val_liftFp16Tensor _, isFp16Val_liftFp16Tensor _⟩
        dsimp only [coreFp16EvalCompute]; simp only [hHB, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hCompC

private theorem conv_eval_step
    {kh kw sh sw : Nat} {pads : Array Nat} {groups : Nat} {hasBias : Bool}
    {act : Conv.ConvActivation} {outTy : TensorType} {bId? : Option ValueId}
    {yO xO xC w bVal : TensorVal CoreQuantScalar} {insO insC : List (TensorVal CoreQuantScalar)}
    (hHB0 : bId? = none → hasBias = false)
    (hHB1 : ∀ bId, bId? = some bId → hasBias = true)
    (hNone : bId? = none → insO = [xO, w] ∧ insC = [xC, w])
    (hSome : ∀ bId, bId? = some bId → insO = [xO, w, bVal] ∧ insC = [xC, w, bVal])
    (hShX : xO.shape = xC.shape) (hFpXO : IsFp16Val xO) (hFpXC : IsFp16Val xC)
    (hOpO' : onnxCoreQuantSem.evalOp (.conv kh kw sh sw pads groups hasBias act) insO [outTy] = some [yO]) :
    ∃ yC, coreFp16QuantSem.evalOp (.conv kh kw sh sw pads groups hasBias act) insC [outTy] = some [yC] ∧
      yO.shape = yC.shape ∧ IsFp16Val yO ∧ IsFp16Val yC := by
  obtain ⟨xOF, hUnXO, hShXO⟩ := unliftFp16Tensor_some_of_isFp16 hFpXO
  obtain ⟨xCF, hUnXC, hShXC⟩ := unliftFp16Tensor_some_of_isFp16 hFpXC
  have hShXF : xOF.shape = xCF.shape := by rw [hShXO, hShX, hShXC]
  cases bId? with
  | none =>
    obtain ⟨rfl, rfl⟩ := hNone rfl
    have hHB : hasBias = false := hHB0 rfl
    dsimp only [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute] at hOpO'
    dsimp only [coreFp16QuantSem, mkCoreSemantics, coreFp16QuantEvalCompute]
    simp only [hHB, Bool.false_eq_true, ↓reduceIte, hUnXO, hUnXC] at hOpO' ⊢
    cases hUnW : unliftFp16Tensor? w with
    | some wF =>
      rw [hUnW] at hOpO'; dsimp only at hOpO' ⊢
      obtain ⟨ysOF, hCompO, hMapO⟩ := Option.map_eq_some_iff.mp hOpO'
      obtain ⟨yOF, rfl, rfl⟩ := list_map_liftFp16_single hMapO
      obtain ⟨yCF, hCompC, hYSh⟩ := evalCoreConvVal_sameShape hShXF hCompO
      rw [hCompC]
      exact ⟨liftFp16Tensor yCF, rfl, hYSh, isFp16Val_liftFp16Tensor _, isFp16Val_liftFp16Tensor _⟩
    | none =>
      rw [hUnW] at hOpO'; dsimp only at hOpO' ⊢
      exact evalCoreConvQuantVal_sameShape hShXF hOpO'
  | some bId =>
    obtain ⟨rfl, rfl⟩ := hSome bId rfl
    have hHB : hasBias = true := hHB1 bId rfl
    dsimp only [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute] at hOpO'
    dsimp only [coreFp16QuantSem, mkCoreSemantics, coreFp16QuantEvalCompute]
    simp only [hHB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hUnXO, hUnXC] at hOpO' ⊢
    cases hUnW : unliftFp16Tensor? w with
    | some wF =>
      cases hUnB : unliftFp16Tensor? bVal with
      | some bF =>
        rw [hUnW, hUnB] at hOpO'; dsimp only at hOpO' ⊢
        obtain ⟨ysOF, hCompO, hMapO⟩ := Option.map_eq_some_iff.mp hOpO'
        obtain ⟨yOF, rfl, rfl⟩ := list_map_liftFp16_single hMapO
        obtain ⟨yCF, hCompC, hYSh⟩ := evalCoreConvVal_sameShape hShXF hCompO
        rw [hCompC]
        exact ⟨liftFp16Tensor yCF, rfl, hYSh, isFp16Val_liftFp16Tensor _, isFp16Val_liftFp16Tensor _⟩
      | none => rw [hUnW, hUnB] at hOpO'; cases hOpO'
    | none =>
      cases hUnB : unliftFp16Tensor? bVal with
      | some bF =>
        rw [hUnW, hUnB] at hOpO'; dsimp only at hOpO' ⊢
        exact evalCoreConvQuantVal_sameShape hShXF hOpO'
      | none => rw [hUnW, hUnB] at hOpO'; cases hOpO'

private theorem array_toList_eq_nil_of_not_not_isEmpty {α : Type} {a : Array α}
    (h : ¬((!a.isEmpty) = true)) : a.toList = [] := by
  cases a with
  | mk l =>
    cases l with
    | nil => rfl
    | cons _ _ => exact absurd rfl h

private theorem conv_finish_eval
    {envS : CoreShapeEnv} {cEnv : CoreConstEnv} {qEnv : CoreQuantEnv}
    {envO envC : Env CoreQuantScalar} {name : String} {op : CoreOp}
    {inputs : Array ValueId} {outputs : Array (ValueId × TensorType)}
    {outId : ValueId} {outTy : TensorType} {outD : TensorDims}
    {xId wId : ValueId} {bId? : Option ValueId}
    {insO : List (TensorVal CoreQuantScalar)} {yO : TensorVal CoreQuantScalar}
    (hOutList : outputs.toList = [(outId, outTy)])
    (hFreshC : (lookupCoreConst cEnv outId).isSome = false)
    (hFreshQ : (lookupCoreQuant qEnv outId).isSome = false)
    (hInv : SameShapeAndConst envS cEnv qEnv envO envC)
    (hLuO : lookupAll envO inputs.toList = some insO)
    (hOpO : onnxCoreQuantSem.evalOp op insO [outTy] = some [yO])
    (hYShTy : yO.shape = outTy.shape.toList)
    (hIL : inputs.toList = bId?.elim [xId, wId] fun bId => [xId, wId, bId])
    (hXS : (lookupLogicalShape envS xId).isSome = true)
    (hWOk : (lookupCoreConst cEnv wId).isSome = true ∨ (lookupCoreQuant qEnv wId).isSome = true)
    (hBOk : ∀ bId, bId? = some bId → (lookupCoreConst cEnv bId).isSome = true)
    (hStepNone : ∀ {xO xC w}, bId? = none → insO = [xO, w] →
      xO.shape = xC.shape → IsFp16Val xO → IsFp16Val xC →
      onnxCoreQuantSem.evalOp op [xO, w] [outTy] = some [yO] →
      ∃ yC, coreFp16QuantSem.evalOp op [xC, w] [outTy] = some [yC] ∧
        yO.shape = yC.shape ∧ IsFp16Val yO ∧ IsFp16Val yC)
    (hStepSome : ∀ {bId xO xC w bO}, bId? = some bId → insO = [xO, w, bO] →
      xO.shape = xC.shape → IsFp16Val xO → IsFp16Val xC →
      onnxCoreQuantSem.evalOp op [xO, w, bO] [outTy] = some [yO] →
      ∃ yC, coreFp16QuantSem.evalOp op [xC, w, bO] [outTy] = some [yC] ∧
        yO.shape = yC.shape ∧ IsFp16Val yO ∧ IsFp16Val yC) :
    ∃ envC', evalNode coreFp16QuantSem envC ⟨name, op, inputs, outputs⟩ = some envC' ∧
      SameShapeAndConst ((outId, outTy.shape.toList, outD) :: envS) cEnv qEnv
        (Env.set envO outId yO) envC' := by
  cases hB : bId? with
  | none =>
    rw [hB] at hIL; rw [hIL] at hLuO
    obtain ⟨xO, wO, hxO, hwO, rfl⟩ := evalNodes_lookup_pair hLuO
    obtain ⟨xC, hxC, hShX, hFpX, _⟩ := sameShapeAndConst_lookup hInv hxO
    obtain ⟨wC, hwC, _, _, hEqW⟩ := sameShapeAndConst_lookup hInv hwO
    obtain ⟨hFpXO, hFpXC⟩ := hFpX hXS
    have hwEq : wO = wC := hEqW hWOk
    subst hwEq
    obtain ⟨yC, hOpC, hYSh, hFpYO, hFpYC⟩ := hStepNone hB rfl hShX hFpXO hFpXC hOpO
    refine ⟨Env.set envC outId yC,
      evalNode_single_intro hOutList (by rw [hIL]; dsimp only [Option.elim, lookupAll]; rw [hxC, hwC])
        hOpC (hYSh.symm.trans hYShTy),
      sameShapeAndConst_set_fp16 hInv hFreshC hFreshQ hYSh hFpYO hFpYC⟩
  | some bId =>
    rw [hB] at hIL; rw [hIL] at hLuO
    obtain ⟨xO, wO, bO, hxO, hwO, hbO, rfl⟩ := evalNodes_lookup_triple hLuO
    obtain ⟨xC, hxC, hShX, hFpX, _⟩ := sameShapeAndConst_lookup hInv hxO
    obtain ⟨wC, hwC, _, _, hEqW⟩ := sameShapeAndConst_lookup hInv hwO
    obtain ⟨bC, hbC, _, _, hEqB⟩ := sameShapeAndConst_lookup hInv hbO
    obtain ⟨hFpXO, hFpXC⟩ := hFpX hXS
    have hwEq : wO = wC := hEqW hWOk
    have hbEq : bO = bC := hEqB (Or.inl (hBOk bId hB))
    subst hwEq; subst hbEq
    obtain ⟨yC, hOpC, hYSh, hFpYO, hFpYC⟩ := hStepSome hB rfl hShX hFpXO hFpXC hOpO
    refine ⟨Env.set envC outId yC,
      evalNode_single_intro hOutList (by rw [hIL]; dsimp only [Option.elim, lookupAll]; rw [hxC, hwC, hbC])
        hOpC (hYSh.symm.trans hYShTy),
      sameShapeAndConst_set_fp16 hInv hFreshC hFreshQ hYSh hFpYO hFpYC⟩

private theorem evalNode_const_of_extracted
    {allowLogical : Bool} {envS envS' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nid nid' outId : ValueId}
    {name : String} {payload : ConstPayload} {inputs : Array ValueId} {outTy : TensorType}
    {cNodes1 : List DagAneNode} {envO envC : Env CoreQuantScalar}
    {insO : List (TensorVal CoreQuantScalar)} {yO : TensorVal CoreQuantScalar}
    (hFreshS : (lookupLogicalShape envS outId).isSome = false)
    (hFreshC : (lookupCoreConst cEnv outId).isSome = false)
    (hExt : extractCoreDagNode allowLogical envS cEnv aEnv mat nid
      ⟨name, .const payload, inputs, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, envS', cEnv', aEnv', mat', nid'))
    (hInv : SameShapeAndConst envS cEnv mat.qEnv envO envC)
    (hLuO : lookupAll envO inputs.toList = some insO)
    (hOpO : onnxCoreQuantSem.evalOp (.const payload) insO [outTy] = some [yO])
    (hYShTy : yO.shape = outTy.shape.toList) :
    ∃ envC', evalNode coreFp16QuantSem envC ⟨name, .const payload, inputs, ⟨[(outId, outTy)]⟩⟩ = some envC' ∧
      SameShapeAndConst envS' cEnv' mat'.qEnv (Env.set envO outId yO) envC' := by
  have hNeLut : ∀ act, CoreOp.const payload ≠ .lut act := fun _ h => by cases h
  rw [onnxCoreQuantSem_evalOp_ne_lut _ _ _ hNeLut] at hOpO
  dsimp -zetaHave only [extractCoreDagNode] at hExt
  replace hExt := ite_none_then_elim hExt
  cases payload with
  | quant q =>
    dsimp only at hExt
    split at hExt
    · cases hExt
    · rename_i hCnd
      have hEmpty : inputs.toList = [] := array_toList_eq_nil_of_not_not_isEmpty (by
        simp only [Bool.or_eq_true, not_or] at hCnd; exact hCnd.1.1)
      rw [hEmpty] at hLuO; dsimp only [lookupAll] at hLuO; cases hLuO
      split at hExt
      · split at hExt
        · cases hExt
          refine ⟨Env.set envC outId yO,
            evalNode_single_intro rfl (by rw [hEmpty]; rfl) hOpO hYShTy,
            sameShapeAndConst_set_eq hInv hFreshS (fun _ _ => rfl)
              (fun v hne => by dsimp only; rw [lookupCoreQuant_cons_ne hne])
              (fun hc => by rw [hFreshC] at hc; cases hc)⟩
        · cases hExt
      · cases hExt
  | fp16 _ | f32 _ =>
    dsimp only at hExt
    split at hExt
    · cases hExt
    · rename_i hCnd
      have hEmpty : inputs.toList = [] := array_toList_eq_nil_of_not_not_isEmpty (by
        simp only [Bool.or_eq_true, not_or] at hCnd; exact hCnd.1)
      rw [hEmpty] at hLuO; dsimp only [lookupAll] at hLuO; cases hLuO
      split at hExt
      · cases hExt
        have hFpYO : IsFp16Val yO := by
          dsimp only [coreFp16QuantSem, mkCoreSemantics, coreFp16QuantEvalCompute, unliftFp16Tensors?] at hOpO
          obtain ⟨ysF, _, hMap⟩ := Option.map_eq_some_iff.mp hOpO
          obtain ⟨yF, rfl, rfl⟩ := list_map_liftFp16_single hMap
          exact isFp16Val_liftFp16Tensor yF
        refine ⟨Env.set envC outId yO,
          evalNode_single_intro rfl (by rw [hEmpty]; rfl) hOpO hYShTy,
          sameShapeAndConst_set_eq hInv hFreshS
            (fun v hne => by rw [lookupCoreConst_cons_ne hne]) (fun _ _ => rfl)
            (fun _ => hFpYO)⟩
      · cases hExt

private theorem evalNode_dequantize_of_extracted
    {allowLogical : Bool} {envS envS' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nid nid' outId : ValueId}
    {name : String} {fmt : Quant.QuantFormat} {inputs : Array ValueId} {outTy : TensorType}
    {cNodes1 : List DagAneNode} {envO envC : Env CoreQuantScalar}
    {insO : List (TensorVal CoreQuantScalar)} {yO : TensorVal CoreQuantScalar}
    (hFreshS : (lookupLogicalShape envS outId).isSome = false)
    (hFreshC : (lookupCoreConst cEnv outId).isSome = false)
    (hExt : extractCoreDagNode allowLogical envS cEnv aEnv mat nid
      ⟨name, .dequantize fmt, inputs, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, envS', cEnv', aEnv', mat', nid'))
    (hInv : SameShapeAndConst envS cEnv mat.qEnv envO envC)
    (hLuO : lookupAll envO inputs.toList = some insO)
    (hOpO : onnxCoreQuantSem.evalOp (.dequantize fmt) insO [outTy] = some [yO])
    (hYShTy : yO.shape = outTy.shape.toList) :
    ∃ envC', evalNode coreFp16QuantSem envC ⟨name, .dequantize fmt, inputs, ⟨[(outId, outTy)]⟩⟩ = some envC' ∧
      SameShapeAndConst envS' cEnv' mat'.qEnv (Env.set envO outId yO) envC' := by
  have hNeLut : ∀ act, CoreOp.dequantize fmt ≠ .lut act := fun _ h => by cases h
  rw [onnxCoreQuantSem_evalOp_ne_lut _ _ _ hNeLut] at hOpO
  dsimp -zetaHave only [extractCoreDagNode] at hExt
  replace hExt := ite_none_then_elim hExt
  split at hExt
  · cases hExt
  · cases hInList : inputs.toList with
    | nil => rw [hInList] at hExt; cases hExt
    | cons qId restI =>
      cases restI with
      | cons _ _ => rw [hInList] at hExt; cases hExt
      | nil =>
        rw [hInList] at hExt hLuO; dsimp only at hExt
        cases hQ : lookupCoreQuant mat.qEnv qId with
        | none => rw [hQ] at hExt; cases hExt
        | some qEnt =>
          rcases qEnt with ⟨isD, qSh, qW⟩
          cases isD with
          | true => rw [hQ] at hExt; cases hExt
          | false =>
            rw [hQ] at hExt; dsimp only at hExt
            split at hExt
            · cases hExt
              obtain ⟨xO, hxO, rfl⟩ := evalNodes_lookup_single hLuO
              obtain ⟨xC, hxC, _, _, hEq⟩ := sameShapeAndConst_lookup hInv hxO
              have hxEq : xO = xC := hEq (Or.inr (by rw [hQ]; rfl))
              subst hxEq
              refine ⟨Env.set envC outId yO,
                evalNode_single_intro rfl (by rw [hInList]; simp only [lookupAll, hxC]) hOpO hYShTy,
                sameShapeAndConst_set_eq hInv hFreshS (fun _ _ => rfl)
                  (fun v hne => by dsimp only; rw [lookupCoreQuant_cons_ne hne])
                  (fun hc => by rw [hFreshC] at hc; cases hc)⟩
            · cases hExt

private theorem evalNode_elemUnary_of_extracted
    {allowLogical : Bool} {envS envS' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nid nid' outId : ValueId}
    {name : String} {uop : ElemUnaryOp} {inputs : Array ValueId} {outTy : TensorType}
    {cNodes1 : List DagAneNode} {envO envC : Env CoreQuantScalar}
    {insO : List (TensorVal CoreQuantScalar)} {yO : TensorVal CoreQuantScalar}
    (hFreshC : (lookupCoreConst cEnv outId).isSome = false)
    (hFreshQ : (lookupCoreQuant mat.qEnv outId).isSome = false)
    (hExt : extractCoreDagNode allowLogical envS cEnv aEnv mat nid
      ⟨name, .elemUnary uop, inputs, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, envS', cEnv', aEnv', mat', nid'))
    (hInv : SameShapeAndConst envS cEnv mat.qEnv envO envC)
    (hLuO : lookupAll envO inputs.toList = some insO)
    (hOpO : onnxCoreQuantSem.evalOp (.elemUnary uop) insO [outTy] = some [yO])
    (hYShTy : yO.shape = outTy.shape.toList) :
    ∃ envC', evalNode coreFp16QuantSem envC ⟨name, .elemUnary uop, inputs, ⟨[(outId, outTy)]⟩⟩ = some envC' ∧
      SameShapeAndConst envS' cEnv' mat'.qEnv (Env.set envO outId yO) envC' := by
  dsimp -zetaHave only [extractCoreDagNode] at hExt
  replace hExt := ite_none_then_elim hExt
  obtain ⟨outD, inId, inLog, inDims, hInList, hInS, hExt⟩ := unary_extract_elim hExt
  have hEnvEq : envS' = (outId, outTy.shape.toList, outD) :: envS ∧
      cEnv' = cEnv ∧ mat'.qEnv = mat.qEnv := by
    split at hExt; · cases hExt
    split at hExt
    · cases hExt; exact ⟨rfl, rfl, rfl⟩
    · split at hExt
      · split at hExt <;> cases hExt; exact ⟨rfl, rfl, rfl⟩
      · split at hExt <;> cases hExt; exact ⟨rfl, rfl, rfl⟩
      · cases hExt
  rcases hEnvEq with ⟨rfl, rfl, hQEq⟩; rw [hQEq]
  exact eval_single_compute_step rfl hInList (by rw [hInS]; rfl)
    hFreshC hFreshQ hInv hLuO hOpO hYShTy
    (fun _ _ _ hSh hE => evalCoreUnaryVal_sameShape hSh hE)
    (fun _ _ hUn => by
      dsimp only [onnxCoreQuantSem, coreFp16QuantSem, mkCoreSemantics,
        onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute]
      rw [unliftFp16Tensors_single hUn]; exact ⟨rfl, rfl⟩)

private theorem evalNode_lut_of_extracted
    {allowLogical : Bool} {envS envS' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nid nid' outId : ValueId}
    {name : String} {act : NeActSpec} {inputs : Array ValueId} {outTy : TensorType}
    {cNodes1 : List DagAneNode} {envO envC : Env CoreQuantScalar}
    {insO : List (TensorVal CoreQuantScalar)} {yO : TensorVal CoreQuantScalar}
    (hFreshC : (lookupCoreConst cEnv outId).isSome = false)
    (hFreshQ : (lookupCoreQuant mat.qEnv outId).isSome = false)
    (hExt : extractCoreDagNode allowLogical envS cEnv aEnv mat nid
      ⟨name, .lut act, inputs, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, envS', cEnv', aEnv', mat', nid'))
    (hInv : SameShapeAndConst envS cEnv mat.qEnv envO envC)
    (hLuO : lookupAll envO inputs.toList = some insO)
    (hOpO : onnxCoreQuantSem.evalOp (.lut act) insO [outTy] = some [yO])
    (hYShTy : yO.shape = outTy.shape.toList) :
    ∃ envC', evalNode coreFp16QuantSem envC ⟨name, .lut act, inputs, ⟨[(outId, outTy)]⟩⟩ = some envC' ∧
      SameShapeAndConst envS' cEnv' mat'.qEnv (Env.set envO outId yO) envC' := by
  dsimp -zetaHave only [extractCoreDagNode] at hExt
  replace hExt := ite_none_then_elim hExt
  obtain ⟨outD, inId, hInList, hExt⟩ := unary_in_extract_elim hExt
  cases hInS : lookupLogicalShape envS inId with
  | none => rw [hInS] at hExt; cases hExt
  | some p =>
    cases hAct : extractNeActOp? act with
    | none => rw [hInS, hAct] at hExt; cases hExt
    | some actOp =>
      rw [hInS, hAct] at hExt; dsimp only at hExt
      split at hExt; · cases hExt
      cases hExt
      exact eval_single_compute_step rfl hInList (by rw [hInS]; rfl)
        hFreshC hFreshQ hInv hLuO hOpO hYShTy
        (fun _ _ _ hSh hE => onnxLut_to_coreLut_sameShape hSh hE)
        (fun _ _ hUn => by
          dsimp only [onnxCoreQuantSem, coreFp16QuantSem, mkCoreSemantics,
            onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute]
          rw [unliftFp16Tensors_single hUn]; exact ⟨rfl, rfl⟩)

private theorem evalNode_pool_of_extracted
    {allowLogical : Bool} {envS envS' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nid nid' outId : ValueId}
    {name : String} {kind : PoolKind} {kh kw sh sw : Nat} {pad : PoolPad} {excl : Bool}
    {inputs : Array ValueId} {outTy : TensorType}
    {cNodes1 : List DagAneNode} {envO envC : Env CoreQuantScalar}
    {insO : List (TensorVal CoreQuantScalar)} {yO : TensorVal CoreQuantScalar}
    (hFreshC : (lookupCoreConst cEnv outId).isSome = false)
    (hFreshQ : (lookupCoreQuant mat.qEnv outId).isSome = false)
    (hExt : extractCoreDagNode allowLogical envS cEnv aEnv mat nid
      ⟨name, .pool kind kh kw sh sw pad excl, inputs, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, envS', cEnv', aEnv', mat', nid'))
    (hInv : SameShapeAndConst envS cEnv mat.qEnv envO envC)
    (hLuO : lookupAll envO inputs.toList = some insO)
    (hOpO : onnxCoreQuantSem.evalOp (.pool kind kh kw sh sw pad excl) insO [outTy] = some [yO])
    (hYShTy : yO.shape = outTy.shape.toList) :
    ∃ envC', evalNode coreFp16QuantSem envC ⟨name, .pool kind kh kw sh sw pad excl, inputs, ⟨[(outId, outTy)]⟩⟩ = some envC' ∧
      SameShapeAndConst envS' cEnv' mat'.qEnv (Env.set envO outId yO) envC' := by
  dsimp -zetaHave only [extractCoreDagNode] at hExt
  replace hExt := ite_none_then_elim hExt
  obtain ⟨outD, inId, inLog, inDims, _, hInList, hInS, hExt⟩ := unary_extract_guard_elim hExt
  have hEnvEq : envS' = (outId, outTy.shape.toList, outD) :: envS ∧
      cEnv' = cEnv ∧ mat'.qEnv = mat.qEnv := by
    dsimp only at hExt
    split at hExt; · cases hExt
    split at hExt
    · split at hExt
      · cases kind <;> split at hExt <;> (dsimp only at hExt; split at hExt <;> cases hExt; exact ⟨rfl, rfl, rfl⟩)
      · cases hExt
    · cases hExt
  rcases hEnvEq with ⟨rfl, rfl, hQEq⟩; rw [hQEq]
  exact eval_single_compute_step rfl hInList (by rw [hInS]; rfl)
    hFreshC hFreshQ hInv hLuO hOpO hYShTy
    (fun _ _ _ hSh hE => evalCorePoolVal_sameShape hSh hE)
    (fun _ _ hUn => by
      dsimp only [onnxCoreQuantSem, coreFp16QuantSem, mkCoreSemantics,
        onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute]
      rw [unliftFp16Tensors_single hUn]; exact ⟨rfl, rfl⟩)

private theorem evalNode_reduce_of_extracted
    {allowLogical : Bool} {envS envS' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nid nid' outId : ValueId}
    {name : String} {rop : ReduceOp} {axes : Array Nat} {keepDims : Bool} {eps : UInt16}
    {inputs : Array ValueId} {outTy : TensorType}
    {cNodes1 : List DagAneNode} {envO envC : Env CoreQuantScalar}
    {insO : List (TensorVal CoreQuantScalar)} {yO : TensorVal CoreQuantScalar}
    (hFreshC : (lookupCoreConst cEnv outId).isSome = false)
    (hFreshQ : (lookupCoreQuant mat.qEnv outId).isSome = false)
    (hExt : extractCoreDagNode allowLogical envS cEnv aEnv mat nid
      ⟨name, .reduce rop axes keepDims eps, inputs, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, envS', cEnv', aEnv', mat', nid'))
    (hInv : SameShapeAndConst envS cEnv mat.qEnv envO envC)
    (hLuO : lookupAll envO inputs.toList = some insO)
    (hOpO : onnxCoreQuantSem.evalOp (.reduce rop axes keepDims eps) insO [outTy] = some [yO])
    (hYShTy : yO.shape = outTy.shape.toList) :
    ∃ envC', evalNode coreFp16QuantSem envC ⟨name, .reduce rop axes keepDims eps, inputs, ⟨[(outId, outTy)]⟩⟩ = some envC' ∧
      SameShapeAndConst envS' cEnv' mat'.qEnv (Env.set envO outId yO) envC' := by
  dsimp -zetaHave only [extractCoreDagNode] at hExt
  replace hExt := ite_none_then_elim hExt
  obtain ⟨outD, inId, inLog, inDims, _, hInList, hInS, hExt⟩ := unary_extract_guard_elim hExt
  have hEnvEq : envS' = (outId, outTy.shape.toList, outD) :: envS ∧
      cEnv' = cEnv ∧ mat'.qEnv = mat.qEnv := by
    cases hAx : parseCoreReduceAxesLogical? inLog.length axes with
    | none => rw [hAx] at hExt; cases hExt
    | some ax =>
      rcases ax with ⟨rc, rh, rw_⟩
      rw [hAx] at hExt; dsimp only at hExt
      replace hExt := ite_none_then_elim hExt
      replace hExt := ite_none_then_elim hExt
      rcases ite_some_disj hExt with hExt | hExt
      · replace hExt := ite_none_elim hExt; cases hExt; exact ⟨rfl, rfl, rfl⟩
      · replace hExt := ite_none_elim hExt
        rcases ite_some_disj hExt with hExt | hExt
        · split at hExt
          · split at hExt <;> cases hExt; exact ⟨rfl, rfl, rfl⟩
          · cases hExt
        · by_cases hCLe : inDims.c ≤ 65535
          · rw [ite_eq_then hCLe] at hExt
            cases rop with
            | rsqrtMeanSquare | rsqrtSumSquare =>
              dsimp -zeta only at hExt
              replace hExt := ite_none_then_elim hExt
              split at hExt
              · cases hExt
              · rcases ite_some_disj hExt with hExt | hExt <;> (cases hExt; exact ⟨rfl, rfl, rfl⟩)
            | sumSquare => dsimp -zeta only at hExt; cases hExt; exact ⟨rfl, rfl, rfl⟩
            | l2 | invSum =>
              dsimp -zeta only at hExt; split at hExt <;> cases hExt; exact ⟨rfl, rfl, rfl⟩
            | _ => dsimp -zeta only at hExt; cases hExt
          · rw [ite_eq_else hCLe] at hExt; cases hExt
  rcases hEnvEq with ⟨rfl, rfl, hQEq⟩; rw [hQEq]
  exact eval_single_compute_step rfl hInList (by rw [hInS]; rfl)
    hFreshC hFreshQ hInv hLuO hOpO hYShTy
    (fun _ _ _ hSh hE => evalCoreReduceVal_sameShape hSh hE)
    (fun _ _ hUn => by
      dsimp only [onnxCoreQuantSem, coreFp16QuantSem, mkCoreSemantics,
        onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute]
      rw [unliftFp16Tensors_single hUn]; exact ⟨rfl, rfl⟩)

private theorem evalNode_slice_of_extracted
    {allowLogical : Bool} {envS envS' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nid nid' outId : ValueId}
    {name : String} {beg en st : Array Nat} {inputs : Array ValueId} {outTy : TensorType}
    {cNodes1 : List DagAneNode} {envO envC : Env CoreQuantScalar}
    {insO : List (TensorVal CoreQuantScalar)} {yO : TensorVal CoreQuantScalar}
    (hFreshC : (lookupCoreConst cEnv outId).isSome = false)
    (hFreshQ : (lookupCoreQuant mat.qEnv outId).isSome = false)
    (hExt : extractCoreDagNode allowLogical envS cEnv aEnv mat nid
      ⟨name, .slice beg en st, inputs, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, envS', cEnv', aEnv', mat', nid'))
    (hInv : SameShapeAndConst envS cEnv mat.qEnv envO envC)
    (hLuO : lookupAll envO inputs.toList = some insO)
    (hOpO : onnxCoreQuantSem.evalOp (.slice beg en st) insO [outTy] = some [yO])
    (hYShTy : yO.shape = outTy.shape.toList) :
    ∃ envC', evalNode coreFp16QuantSem envC ⟨name, .slice beg en st, inputs, ⟨[(outId, outTy)]⟩⟩ = some envC' ∧
      SameShapeAndConst envS' cEnv' mat'.qEnv (Env.set envO outId yO) envC' := by
  dsimp -zetaHave only [extractCoreDagNode] at hExt
  replace hExt := ite_none_then_elim hExt
  obtain ⟨outD, inId, inLog, inDims, hInList, hInS, hExt⟩ := unary_extract_elim hExt
  have hEnvEq : envS' = (outId, outTy.shape.toList, outD) :: envS ∧
      cEnv' = cEnv ∧ mat'.qEnv = mat.qEnv := by
    split at hExt
    · replace hExt := ite_none_elim hExt
      rcases ite_some_disj hExt with hExt | hExt
      · cases hExt; exact ⟨rfl, rfl, rfl⟩
      · rcases ite_some_disj hExt with hExt | hExt <;> (cases hExt; exact ⟨rfl, rfl, rfl⟩)
    · replace hExt := ite_none_elim hExt
      rcases ite_some_disj hExt with hExt | hExt
      · cases hExt; exact ⟨rfl, rfl, rfl⟩
      · rcases ite_some_disj hExt with hExt | hExt
        · cases hExt; exact ⟨rfl, rfl, rfl⟩
        · rcases ite_some_disj hExt with hExt | hExt
          · cases hExt; exact ⟨rfl, rfl, rfl⟩
          · replace hExt := ite_none_elim hExt; cases hExt; exact ⟨rfl, rfl, rfl⟩
    · replace hExt := ite_none_elim hExt
      rcases ite_some_disj hExt with hExt | hExt
      · cases hExt; exact ⟨rfl, rfl, rfl⟩
      · rcases ite_some_disj hExt with hExt | hExt <;> (cases hExt; exact ⟨rfl, rfl, rfl⟩)
    · cases hExt
  rcases hEnvEq with ⟨rfl, rfl, hQEq⟩; rw [hQEq]
  exact evalNode_unary_view_of_extracted rfl hInList (by rw [hInS]; rfl)
    hFreshC hFreshQ hInv hLuO hOpO hYShTy
    (fun _ => ⟨rfl, rfl⟩)
    (fun hSh hO hC hE => evalSlice_sameShape hSh hO hC hE)

private theorem evalNode_reshape_of_extracted
    {allowLogical : Bool} {envS envS' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nid nid' outId : ValueId}
    {name : String} {targetShape : Array Nat} {inputs : Array ValueId} {outTy : TensorType}
    {cNodes1 : List DagAneNode} {envO envC : Env CoreQuantScalar}
    {insO : List (TensorVal CoreQuantScalar)} {yO : TensorVal CoreQuantScalar}
    (hFreshC : (lookupCoreConst cEnv outId).isSome = false)
    (hFreshQ : (lookupCoreQuant mat.qEnv outId).isSome = false)
    (hExt : extractCoreDagNode allowLogical envS cEnv aEnv mat nid
      ⟨name, .reshape targetShape, inputs, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, envS', cEnv', aEnv', mat', nid'))
    (hInv : SameShapeAndConst envS cEnv mat.qEnv envO envC)
    (hLuO : lookupAll envO inputs.toList = some insO)
    (hOpO : onnxCoreQuantSem.evalOp (.reshape targetShape) insO [outTy] = some [yO])
    (hYShTy : yO.shape = outTy.shape.toList) :
    ∃ envC', evalNode coreFp16QuantSem envC ⟨name, .reshape targetShape, inputs, ⟨[(outId, outTy)]⟩⟩ = some envC' ∧
      SameShapeAndConst envS' cEnv' mat'.qEnv (Env.set envO outId yO) envC' := by
  dsimp -zetaHave only [extractCoreDagNode] at hExt
  replace hExt := ite_none_then_elim hExt
  obtain ⟨outD, inId, inLog, inDims, hInList, hInS, hExt⟩ := unary_extract_elim hExt
  have hEnvEq : envS' = (outId, outTy.shape.toList, outD) :: envS ∧
      cEnv' = cEnv ∧ mat'.qEnv = mat.qEnv := by
    replace hExt := ite_none_elim hExt
    rcases ite_some_disj hExt with hExt | hExt <;> (cases hExt; exact ⟨rfl, rfl, rfl⟩)
  rcases hEnvEq with ⟨rfl, rfl, hQEq⟩; rw [hQEq]
  exact evalNode_unary_view_of_extracted rfl hInList (by rw [hInS]; rfl)
    hFreshC hFreshQ hInv hLuO hOpO hYShTy
    (fun _ => ⟨rfl, rfl⟩)
    (fun hSh hO hC hE => evalReshape_sameShape hSh hO hC hE)

private theorem evalNode_transpose_of_extracted
    {allowLogical : Bool} {envS envS' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nid nid' outId : ValueId}
    {name : String} {perm : Array Nat} {inputs : Array ValueId} {outTy : TensorType}
    {cNodes1 : List DagAneNode} {envO envC : Env CoreQuantScalar}
    {insO : List (TensorVal CoreQuantScalar)} {yO : TensorVal CoreQuantScalar}
    (hFreshC : (lookupCoreConst cEnv outId).isSome = false)
    (hFreshQ : (lookupCoreQuant mat.qEnv outId).isSome = false)
    (hExt : extractCoreDagNode allowLogical envS cEnv aEnv mat nid
      ⟨name, .transpose perm, inputs, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, envS', cEnv', aEnv', mat', nid'))
    (hInv : SameShapeAndConst envS cEnv mat.qEnv envO envC)
    (hLuO : lookupAll envO inputs.toList = some insO)
    (hOpO : onnxCoreQuantSem.evalOp (.transpose perm) insO [outTy] = some [yO])
    (hYShTy : yO.shape = outTy.shape.toList) :
    ∃ envC', evalNode coreFp16QuantSem envC ⟨name, .transpose perm, inputs, ⟨[(outId, outTy)]⟩⟩ = some envC' ∧
      SameShapeAndConst envS' cEnv' mat'.qEnv (Env.set envO outId yO) envC' := by
  dsimp -zetaHave only [extractCoreDagNode] at hExt
  replace hExt := ite_none_then_elim hExt
  obtain ⟨outD, inId, inLog, inDims, hInList, hInS, hExt⟩ := unary_extract_elim hExt
  have hEnvEq : envS' = (outId, outTy.shape.toList, outD) :: envS ∧
      cEnv' = cEnv ∧ mat'.qEnv = mat.qEnv := by
    split at hExt
    · replace hExt := ite_none_elim hExt; cases hExt; exact ⟨rfl, rfl, rfl⟩
    · rcases ite_some_disj hExt with hExt | hExt
      · cases hExt; exact ⟨rfl, rfl, rfl⟩
      · replace hExt := ite_none_elim hExt
        rcases ite_some_disj hExt with hExt | hExt <;>
          (replace hExt := ite_none_elim hExt; cases hExt; exact ⟨rfl, rfl, rfl⟩)
    · replace hExt := ite_none_elim hExt
      rcases ite_some_disj hExt with hExt | hExt <;> (cases hExt; exact ⟨rfl, rfl, rfl⟩)
    · cases hExt
  rcases hEnvEq with ⟨rfl, rfl, hQEq⟩; rw [hQEq]
  exact evalNode_unary_view_of_extracted rfl hInList (by rw [hInS]; rfl)
    hFreshC hFreshQ hInv hLuO hOpO hYShTy
    (fun _ => ⟨rfl, rfl⟩)
    (fun hSh hO hC hE => evalTranspose_sameShape hSh hO hC hE)

private theorem evalNode_concat_of_extracted
    {allowLogical : Bool} {envS envS' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nid nid' outId : ValueId}
    {name : String} {axis : Nat} {inputs : Array ValueId} {outTy : TensorType}
    {cNodes1 : List DagAneNode} {envO envC : Env CoreQuantScalar}
    {insO : List (TensorVal CoreQuantScalar)} {yO : TensorVal CoreQuantScalar}
    (hFreshC : (lookupCoreConst cEnv outId).isSome = false)
    (hFreshQ : (lookupCoreQuant mat.qEnv outId).isSome = false)
    (hExt : extractCoreDagNode allowLogical envS cEnv aEnv mat nid
      ⟨name, .concat axis, inputs, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, envS', cEnv', aEnv', mat', nid'))
    (hInv : SameShapeAndConst envS cEnv mat.qEnv envO envC)
    (hLuO : lookupAll envO inputs.toList = some insO)
    (hOpO : onnxCoreQuantSem.evalOp (.concat axis) insO [outTy] = some [yO])
    (hYShTy : yO.shape = outTy.shape.toList) :
    ∃ envC', evalNode coreFp16QuantSem envC ⟨name, .concat axis, inputs, ⟨[(outId, outTy)]⟩⟩ = some envC' ∧
      SameShapeAndConst envS' cEnv' mat'.qEnv (Env.set envO outId yO) envC' := by
  dsimp -zetaHave only [extractCoreDagNode] at hExt
  replace hExt := ite_none_then_elim hExt
  split at hExt; · cases hExt
  dsimp only at hExt
  cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
  | none => rw [hOD] at hExt; cases hExt
  | some outD =>
    rw [hOD] at hExt; dsimp only at hExt
    split at hExt; · cases hExt
    cases hRes : resolveCoreConcatInputs allowLogical envS cEnv aEnv mat nid inputs.toList with
    | none => rw [hRes] at hExt; cases hExt
    | some rC =>
      rcases rC with ⟨rIns, inPairs, mat1, nid1⟩
      rw [hRes] at hExt; dsimp only at hExt
      have hEnvEq : envS' = (outId, outTy.shape.toList, outD) :: envS ∧
          cEnv' = cEnv ∧ mat' = mat1 := by
        split at hExt
        · replace hExt := ite_none_then_elim hExt
          rcases ite_some_disj hExt with hExt | hExt
          · replace hExt := ite_none_elim hExt; cases hExt; exact ⟨rfl, rfl, rfl⟩
          · replace hExt := ite_none_elim hExt
            replace hExt := ite_none_elim hExt; cases hExt; exact ⟨rfl, rfl, rfl⟩
        · rcases ite_some_disj hExt with hExt | hExt
          · cases hExt; exact ⟨rfl, rfl, rfl⟩
          · replace hExt := ite_none_elim hExt; cases hExt; exact ⟨rfl, rfl, rfl⟩
        · replace hExt := ite_none_elim hExt; cases hExt; exact ⟨rfl, rfl, rfl⟩
        · cases hExt
      rcases hEnvEq with ⟨rfl, rfl, rfl⟩
      obtain ⟨hMem, hQEq⟩ := resolveCoreConcatInputs_mem_and_qEnv hRes
      rw [hQEq]
      obtain ⟨insC, hLuC, hShIns, hFpO, hFpC⟩ :=
        lookupAll_sameShape_fp16 hInv hMem hLuO
      dsimp only [onnxCoreQuantSem, mkCoreSemantics] at hOpO
      obtain ⟨yO', hyO', hCons⟩ := Option.map_eq_some_iff.mp hOpO; cases hCons
      obtain ⟨yC, hyC, hYSh, hFpYO, hFpYC⟩ := evalConcat_sameShape hShIns hFpO hFpC hyO'
      refine ⟨Env.set envC outId yC,
        evalNode_single_intro rfl hLuC
          (by dsimp only [coreFp16QuantSem, mkCoreSemantics]; rw [hyC]; rfl)
          (hYSh.symm.trans hYShTy),
        sameShapeAndConst_set_fp16 hInv hFreshC hFreshQ hYSh hFpYO hFpYC⟩

private theorem evalNode_matmul_of_extracted
    {allowLogical : Bool} {envS envS' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nid nid' outId : ValueId}
    {name : String} {trA trB : Bool} {scaleBits : UInt16} {inputs : Array ValueId} {outTy : TensorType}
    {cNodes1 : List DagAneNode} {envO envC : Env CoreQuantScalar}
    {insO : List (TensorVal CoreQuantScalar)} {yO : TensorVal CoreQuantScalar}
    (hFreshC : (lookupCoreConst cEnv outId).isSome = false)
    (hFreshQ : (lookupCoreQuant mat.qEnv outId).isSome = false)
    (hExt : extractCoreDagNode allowLogical envS cEnv aEnv mat nid
      ⟨name, .matmul trA trB scaleBits, inputs, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, envS', cEnv', aEnv', mat', nid'))
    (hInv : SameShapeAndConst envS cEnv mat.qEnv envO envC)
    (hLuO : lookupAll envO inputs.toList = some insO)
    (hOpO : onnxCoreQuantSem.evalOp (.matmul trA trB scaleBits) insO [outTy] = some [yO])
    (hYShTy : yO.shape = outTy.shape.toList) :
    ∃ envC', evalNode coreFp16QuantSem envC ⟨name, .matmul trA trB scaleBits, inputs, ⟨[(outId, outTy)]⟩⟩ = some envC' ∧
      SameShapeAndConst envS' cEnv' mat'.qEnv (Env.set envO outId yO) envC' := by
  dsimp -zetaHave only [extractCoreDagNode] at hExt
  replace hExt := ite_none_then_elim hExt
  obtain ⟨outD, aId, bId, hInList, hExt⟩ := binary_extract_elim hExt
  cases hAS : lookupLogicalShape envS aId with
  | none => rw [hAS] at hExt; cases hExt
  | some pA =>
    cases hBS : lookupLogicalShape envS bId with
    | none => rw [hAS, hBS] at hExt; cases hExt
    | some pB =>
      rw [hAS, hBS] at hExt; dsimp only at hExt
      split at hExt
      · cases hExt
        exact eval_pair_compute_step rfl hInList
          (Or.inl (by rw [hAS]; rfl)) (Or.inl (by rw [hBS]; rfl))
          hFreshC hFreshQ hInv hLuO hOpO hYShTy
          (fun a b => by
            dsimp only [onnxCoreQuantSem, coreFp16QuantSem, mkCoreSemantics,
              onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute]
            cases unliftFp16Tensors? [a, b] <;> exact ⟨rfl, rfl⟩)
          (fun _ _ _ _ _ hA hB hE => evalCoreMatmulVal_sameShape hA hB hE)
      · cases hExt

private theorem evalNode_elemBinary_of_extracted
    {allowLogical : Bool} {envS envS' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nid nid' outId : ValueId}
    {name : String} {bop : ElemBinaryOp} {inputs : Array ValueId} {outTy : TensorType}
    {cNodes1 : List DagAneNode} {envO envC : Env CoreQuantScalar}
    {insO : List (TensorVal CoreQuantScalar)} {yO : TensorVal CoreQuantScalar}
    (hFreshC : (lookupCoreConst cEnv outId).isSome = false)
    (hFreshQ : (lookupCoreQuant mat.qEnv outId).isSome = false)
    (hExt : extractCoreDagNode allowLogical envS cEnv aEnv mat nid
      ⟨name, .elemBinary bop, inputs, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, envS', cEnv', aEnv', mat', nid'))
    (hInv : SameShapeAndConst envS cEnv mat.qEnv envO envC)
    (hLuO : lookupAll envO inputs.toList = some insO)
    (hOpO : onnxCoreQuantSem.evalOp (.elemBinary bop) insO [outTy] = some [yO])
    (hYShTy : yO.shape = outTy.shape.toList) :
    ∃ envC', evalNode coreFp16QuantSem envC ⟨name, .elemBinary bop, inputs, ⟨[(outId, outTy)]⟩⟩ = some envC' ∧
      SameShapeAndConst envS' cEnv' mat'.qEnv (Env.set envO outId yO) envC' := by
  dsimp -zetaHave only [extractCoreDagNode] at hExt
  replace hExt := ite_none_then_elim hExt
  obtain ⟨outD, xId, zId, hInList, hExt⟩ := binary_extract_elim hExt
  have hInfo :
      ((lookupLogicalShape envS xId).isSome = true ∨ (lookupCoreConst cEnv xId).isSome = true) ∧
      ((lookupLogicalShape envS zId).isSome = true ∨ (lookupCoreConst cEnv zId).isSome = true) ∧
      envS' = (outId, outTy.shape.toList, outD) :: envS ∧
      cEnv' = cEnv ∧ mat'.qEnv = mat.qEnv := by
    cases hX : lookupLogicalShape envS xId with
    | some pX =>
      rcases pX with ⟨xLog, xDims⟩
      cases hZ : lookupLogicalShape envS zId with
      | some pZ =>
        rcases pZ with ⟨zLog, zDims⟩
        rw [hX, hZ] at hExt; dsimp only at hExt
        split at hExt; · cases hExt
        split at hExt
        · cases hExt; exact ⟨Or.inl rfl, Or.inl rfl, rfl, rfl, rfl⟩
        · split at hExt; · cases hExt
          · cases hExt; exact ⟨Or.inl rfl, Or.inl rfl, rfl, rfl, rfl⟩
      | none =>
        rw [hX, hZ] at hExt; dsimp only at hExt
        cases hCZ : lookupCoreConst cEnv zId with
        | none => rw [hCZ] at hExt; cases hExt
        | some cZ =>
          rcases cZ with ⟨cSh, cWords⟩
          rw [hCZ] at hExt; dsimp only at hExt
          obtain ⟨⟨nds, mat1, nid1⟩, hCB, hEq⟩ := Option.map_eq_some_iff.mp hExt
          cases hEq
          exact ⟨Or.inl rfl, Or.inr rfl, rfl, rfl, extractCoreConstBinary_qEnv hCB⟩
    | none =>
      cases hZ : lookupLogicalShape envS zId with
      | none => rw [hX, hZ] at hExt; cases hExt
      | some pZ =>
        rcases pZ with ⟨zLog, zDims⟩
        rw [hX, hZ] at hExt; dsimp only at hExt
        cases hCX : lookupCoreConst cEnv xId with
        | none => rw [hCX] at hExt; cases hExt
        | some cX =>
          rcases cX with ⟨cSh, cWords⟩
          rw [hCX] at hExt; dsimp only at hExt
          obtain ⟨⟨nds, mat1, nid1⟩, hCB, hEq⟩ := Option.map_eq_some_iff.mp hExt
          cases hEq
          exact ⟨Or.inr rfl, Or.inl rfl, rfl, rfl, extractCoreConstBinary_qEnv hCB⟩
  rcases hInfo with ⟨hXOk, hZOk, rfl, rfl, hQEq⟩; rw [hQEq]
  exact eval_pair_compute_step rfl hInList hXOk hZOk
    hFreshC hFreshQ hInv hLuO hOpO hYShTy
    (fun a b => by
      dsimp only [onnxCoreQuantSem, coreFp16QuantSem, mkCoreSemantics,
        onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute]
      cases unliftFp16Tensors? [a, b] <;> exact ⟨rfl, rfl⟩)
    (fun _ _ _ _ _ hX hZ hE => evalCoreBinaryVal_sameShape hX hZ hE)

private theorem evalNode_phaseConv_of_extracted
    {allowLogical : Bool} {envS envS' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nid nid' outId : ValueId}
    {name : String} {kh kw sh sw : Nat} {pads : Array Nat} {groups hx vy : Nat}
    {edgePad hasBias : Bool} {act : Conv.ConvActivation} {inputs : Array ValueId} {outTy : TensorType}
    {cNodes1 : List DagAneNode} {envO envC : Env CoreQuantScalar}
    {insO : List (TensorVal CoreQuantScalar)} {yO : TensorVal CoreQuantScalar}
    (hFreshC : (lookupCoreConst cEnv outId).isSome = false)
    (hFreshQ : (lookupCoreQuant mat.qEnv outId).isSome = false)
    (hExt : extractCoreDagNode allowLogical envS cEnv aEnv mat nid
      ⟨name, .phaseConv kh kw sh sw pads groups hx vy edgePad hasBias act, inputs, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, envS', cEnv', aEnv', mat', nid'))
    (hInv : SameShapeAndConst envS cEnv mat.qEnv envO envC)
    (hLuO : lookupAll envO inputs.toList = some insO)
    (hOpO : onnxCoreQuantSem.evalOp (.phaseConv kh kw sh sw pads groups hx vy edgePad hasBias act) insO [outTy] = some [yO])
    (hYShTy : yO.shape = outTy.shape.toList) :
    ∃ envC', evalNode coreFp16QuantSem envC
        ⟨name, .phaseConv kh kw sh sw pads groups hx vy edgePad hasBias act, inputs, ⟨[(outId, outTy)]⟩⟩ = some envC' ∧
      SameShapeAndConst envS' cEnv' mat'.qEnv (Env.set envO outId yO) envC' := by
  dsimp -zetaHave only [extractCoreDagNode] at hExt
  replace hExt := ite_none_then_elim hExt
  split at hExt; · cases hExt
  dsimp only at hExt
  cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
  | none => rw [hOD] at hExt; cases hExt
  | some outD =>
    rw [hOD] at hExt; dsimp only at hExt
    split at hExt; · cases hExt
    rename_i xId wId bId? hParsed
    obtain ⟨hIL, hHB0, hHB1⟩ := conv_parsed_inputs_elim hParsed
    have hInfo :
        (lookupLogicalShape envS xId).isSome = true ∧
        ((lookupCoreConst cEnv wId).isSome = true ∨ (lookupCoreQuant mat.qEnv wId).isSome = true) ∧
        (∀ bId, bId? = some bId → (lookupCoreConst cEnv bId).isSome = true) ∧
        envS' = (outId, outTy.shape.toList, outD) :: envS ∧
        cEnv' = cEnv ∧ mat'.qEnv = mat.qEnv := by
      cases hXS : lookupLogicalShape envS xId with
      | none => rw [hXS] at hExt; cases hExt
      | some pX =>
        rw [hXS] at hExt; dsimp only at hExt
        cases hCW : lookupCoreConst cEnv wId with
        | none => rw [hCW] at hExt; cases hExt
        | some wEnt =>
          rw [hCW] at hExt
          cases hAct : extractConvAct? act with
          | none => rw [hAct] at hExt; cases hExt
          | some actDesc =>
            rw [hAct] at hExt; dsimp only at hExt
            split at hExt; · cases hExt
            cases hGeom : checkCorePhaseConvGeom? pX.2 outD kh kw sh sw pads groups hx vy with
            | none => rw [hGeom] at hExt; cases hExt
            | some geom =>
              rw [hGeom] at hExt; dsimp only at hExt
              by_cases hWSh : (wEnt.1 != [outD.c * (hx * vy), if geom.2.2 then 1 else pX.2.c, kh, kw]) = true
              · rw [ite_eq_then hWSh] at hExt; cases hExt
              · rw [ite_eq_else hWSh] at hExt
                cases bId? with
                | none =>
                  dsimp only at hExt
                  split at hExt
                  · cases hExt; exact ⟨rfl, Or.inl rfl, (fun _ h => by cases h), rfl, rfl, rfl⟩
                  · cases hExt
                | some bId =>
                  dsimp only at hExt
                  cases hCB : lookupCoreConst cEnv bId with
                  | none => rw [hCB] at hExt; cases hExt
                  | some bEnt =>
                    rw [hCB] at hExt; dsimp only at hExt
                    split at hExt; · cases hExt
                    split at hExt
                    · cases hExt; exact ⟨rfl, Or.inl rfl, (fun _ h => by cases h; rw [hCB]; rfl), rfl, rfl, rfl⟩
                    · cases hExt
    rcases hInfo with ⟨hXS, hWOk, hBOk, rfl, rfl, hQEq⟩
    rw [hQEq]
    exact conv_finish_eval rfl hFreshC hFreshQ hInv hLuO hOpO hYShTy hIL hXS hWOk hBOk
      (fun {_ _ w} hB _ hShX hFpXO hFpXC hOp =>
        phaseConv_eval_step (bId? := bId?) (bVal := w) hHB0 hHB1
          (fun _ => ⟨rfl, rfl⟩) (fun _ h => by rw [hB] at h; cases h) hShX hFpXO hFpXC hOp)
      (fun {_ _ _ _ bO} hB _ hShX hFpXO hFpXC hOp =>
        phaseConv_eval_step (bId? := bId?) (bVal := bO) hHB0 hHB1
          (fun h => by rw [hB] at h; cases h) (fun _ _ => ⟨rfl, rfl⟩) hShX hFpXO hFpXC hOp)

private theorem evalNode_conv_of_extracted
    {allowLogical : Bool} {envS envS' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nid nid' outId : ValueId}
    {name : String} {kh kw sh sw : Nat} {pads : Array Nat} {groups : Nat}
    {hasBias : Bool} {act : Conv.ConvActivation} {inputs : Array ValueId} {outTy : TensorType}
    {cNodes1 : List DagAneNode} {envO envC : Env CoreQuantScalar}
    {insO : List (TensorVal CoreQuantScalar)} {yO : TensorVal CoreQuantScalar}
    (hFreshC : (lookupCoreConst cEnv outId).isSome = false)
    (hFreshQ : (lookupCoreQuant mat.qEnv outId).isSome = false)
    (hExt : extractCoreDagNode allowLogical envS cEnv aEnv mat nid
      ⟨name, .conv kh kw sh sw pads groups hasBias act, inputs, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, envS', cEnv', aEnv', mat', nid'))
    (hInv : SameShapeAndConst envS cEnv mat.qEnv envO envC)
    (hLuO : lookupAll envO inputs.toList = some insO)
    (hOpO : onnxCoreQuantSem.evalOp (.conv kh kw sh sw pads groups hasBias act) insO [outTy] = some [yO])
    (hYShTy : yO.shape = outTy.shape.toList) :
    ∃ envC', evalNode coreFp16QuantSem envC
        ⟨name, .conv kh kw sh sw pads groups hasBias act, inputs, ⟨[(outId, outTy)]⟩⟩ = some envC' ∧
      SameShapeAndConst envS' cEnv' mat'.qEnv (Env.set envO outId yO) envC' := by
  dsimp -zetaHave only [extractCoreDagNode] at hExt
  replace hExt := ite_none_then_elim hExt
  split at hExt; · cases hExt
  dsimp only at hExt
  cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
  | none => rw [hOD] at hExt; cases hExt
  | some outD =>
    rw [hOD] at hExt; dsimp only at hExt
    split at hExt; · cases hExt
    rename_i xId wId bId? hParsed
    obtain ⟨hIL, hHB0, hHB1⟩ := conv_parsed_inputs_elim hParsed
    have hInfo :
        (lookupLogicalShape envS xId).isSome = true ∧
        ((lookupCoreConst cEnv wId).isSome = true ∨ (lookupCoreQuant mat.qEnv wId).isSome = true) ∧
        (∀ bId, bId? = some bId → (lookupCoreConst cEnv bId).isSome = true) ∧
        envS' = (outId, outTy.shape.toList, outD) :: envS ∧
        cEnv' = cEnv ∧ mat'.qEnv = mat.qEnv := by
      cases hXS : lookupLogicalShape envS xId with
      | none => rw [hXS] at hExt; cases hExt
      | some pX =>
        rw [hXS] at hExt; dsimp only at hExt
        cases hCW : lookupCoreConst cEnv wId with
        | some wEnt =>
          rw [hCW] at hExt; dsimp only at hExt
          split at hExt; · cases hExt
          split at hExt; · cases hExt
          cases hGeom : checkCoreConvGeom? pX.2 outD kh kw sh sw pads groups with
          | none => rw [hGeom] at hExt; cases hExt
          | some geom =>
            rw [hGeom] at hExt; dsimp only at hExt
            by_cases hWSh : (wEnt.1 != [outD.c, if geom.2.2 then 1 else pX.2.c, kh, kw]) = true
            · rw [ite_eq_then hWSh] at hExt; cases hExt
            · rw [ite_eq_else hWSh] at hExt
              cases bId? with
              | none =>
                dsimp only at hExt
                split at hExt
                · cases hExt; exact ⟨rfl, Or.inl rfl, (fun _ h => by cases h), rfl, rfl, rfl⟩
                · cases hExt
              | some bId =>
                dsimp only at hExt
                cases hCB : lookupCoreConst cEnv bId with
                | none => rw [hCB] at hExt; cases hExt
                | some bEnt =>
                  rw [hCB] at hExt; dsimp only at hExt
                  split at hExt; · cases hExt
                  split at hExt
                  · cases hExt; exact ⟨rfl, Or.inl rfl, (fun _ h => by cases h; rw [hCB]; rfl), rfl, rfl, rfl⟩
                  · cases hExt
        | none =>
          rw [hCW] at hExt; dsimp only at hExt
          cases hQW : lookupCoreQuant mat.qEnv wId with
          | none => rw [hQW] at hExt; cases hExt
          | some qEnt =>
            rcases qEnt with ⟨isD, wSh, qW⟩
            cases isD with
            | false => rw [hQW] at hExt; cases hExt
            | true =>
              rw [hQW] at hExt
              split at hExt
              · split at hExt; · cases hExt
                split at hExt
                · cases bId? with
                  | none =>
                    dsimp only at hExt; cases hExt
                    exact ⟨rfl, Or.inr rfl, (fun _ h => by cases h), rfl, rfl, rfl⟩
                  | some bId =>
                    dsimp only at hExt
                    cases hCB : lookupCoreConst cEnv bId with
                    | none => rw [hCB] at hExt; cases hExt
                    | some bEnt =>
                      rw [hCB] at hExt; dsimp only at hExt
                      split at hExt
                      · cases hExt; exact ⟨rfl, Or.inr rfl, (fun _ h => by cases h; rw [hCB]; rfl), rfl, rfl, rfl⟩
                      · cases hExt
                · cases hExt
              · cases hExt
    rcases hInfo with ⟨hXS, hWOk, hBOk, rfl, rfl, hQEq⟩
    rw [hQEq]
    exact conv_finish_eval rfl hFreshC hFreshQ hInv hLuO hOpO hYShTy hIL hXS hWOk hBOk
      (fun {_ _ w} hB _ hShX hFpXO hFpXC hOp =>
        conv_eval_step (bId? := bId?) (bVal := w) hHB0 hHB1
          (fun _ => ⟨rfl, rfl⟩) (fun _ h => by rw [hB] at h; cases h) hShX hFpXO hFpXC hOp)
      (fun {_ _ _ _ bO} hB _ hShX hFpXO hFpXC hOp =>
        conv_eval_step (bId? := bId?) (bVal := bO) hHB0 hHB1
          (fun h => by rw [hB] at h; cases h) (fun _ _ => ⟨rfl, rfl⟩) hShX hFpXO hFpXC hOp)

private theorem evalNode_onnx_to_core_of_extracted
    {allowLogical : Bool} {envS envS' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nid nid' : ValueId}
    {nd : IRNode CoreOp} {cNodes1 : List DagAneNode}
    {envO envO' envC : Env CoreQuantScalar}
    (hExt : extractCoreDagNode allowLogical envS cEnv aEnv mat nid nd =
      some (cNodes1, envS', cEnv', aEnv', mat', nid'))
    (hInv : SameShapeAndConst envS cEnv mat.qEnv envO envC)
    (hEvalO : evalNode onnxCoreQuantSem envO nd = some envO') :
    ∃ envC', evalNode coreFp16QuantSem envC nd = some envC' ∧
      SameShapeAndConst envS' cEnv' mat'.qEnv envO' envC' := by
  rcases nd with ⟨name, op, inputs, outputs⟩
  rcases outputs with ⟨outsL⟩
  cases outsL with
  | nil => dsimp -zetaHave only [extractCoreDagNode] at hExt; cases hExt
  | cons o restO =>
    cases restO with
    | cons _ _ => dsimp -zetaHave only [extractCoreDagNode] at hExt; cases hExt
    | nil =>
      rcases o with ⟨outId, outTy⟩
      have hDup : ((lookupLogicalShape envS outId).isSome ||
          (lookupCoreConst cEnv outId).isSome || (lookupCoreQuant mat.qEnv outId).isSome) = false := by
        have hE := hExt; dsimp -zetaHave only [extractCoreDagNode] at hE
        exact (ite_none_then_elim_eq hE).1
      have hDup' := hDup
      simp only [Bool.or_eq_false_iff] at hDup'
      have hFreshS : (lookupLogicalShape envS outId).isSome = false := hDup'.1.1
      have hFreshC : (lookupCoreConst cEnv outId).isSome = false := hDup'.1.2
      have hFreshQ : (lookupCoreQuant mat.qEnv outId).isSome = false := hDup'.2
      obtain ⟨insO, yO, hLuO, hOpO, hYShTy, rfl⟩ := evalNode_single_elim rfl hEvalO
      cases op with
      | const _ => exact evalNode_const_of_extracted hFreshS hFreshC hExt hInv hLuO hOpO hYShTy
      | dequantize _ => exact evalNode_dequantize_of_extracted hFreshS hFreshC hExt hInv hLuO hOpO hYShTy
      | elemUnary _ => exact evalNode_elemUnary_of_extracted hFreshC hFreshQ hExt hInv hLuO hOpO hYShTy
      | lut _ => exact evalNode_lut_of_extracted hFreshC hFreshQ hExt hInv hLuO hOpO hYShTy
      | pool _ _ _ _ _ _ _ => exact evalNode_pool_of_extracted hFreshC hFreshQ hExt hInv hLuO hOpO hYShTy
      | reduce _ _ _ _ => exact evalNode_reduce_of_extracted hFreshC hFreshQ hExt hInv hLuO hOpO hYShTy
      | slice _ _ _ => exact evalNode_slice_of_extracted hFreshC hFreshQ hExt hInv hLuO hOpO hYShTy
      | reshape _ => exact evalNode_reshape_of_extracted hFreshC hFreshQ hExt hInv hLuO hOpO hYShTy
      | transpose _ => exact evalNode_transpose_of_extracted hFreshC hFreshQ hExt hInv hLuO hOpO hYShTy
      | concat _ => exact evalNode_concat_of_extracted hFreshC hFreshQ hExt hInv hLuO hOpO hYShTy
      | matmul _ _ _ => exact evalNode_matmul_of_extracted hFreshC hFreshQ hExt hInv hLuO hOpO hYShTy
      | elemBinary _ => exact evalNode_elemBinary_of_extracted hFreshC hFreshQ hExt hInv hLuO hOpO hYShTy
      | phaseConv _ _ _ _ _ _ _ _ _ _ _ => exact evalNode_phaseConv_of_extracted hFreshC hFreshQ hExt hInv hLuO hOpO hYShTy
      | conv _ _ _ _ _ _ _ _ => exact evalNode_conv_of_extracted hFreshC hFreshQ hExt hInv hLuO hOpO hYShTy

theorem evalNodes_onnx_to_core_of_extracted
    {allowLogical : Bool} {envS envSF : CoreShapeEnv} {cEnv cEnvF : CoreConstEnv}
    {aEnv aEnvF : CoreAliasEnv} {mat matF : CoreMatState} {nid nidF : ValueId}
    {nodes : List (IRNode CoreOp)} {cNodes : List DagAneNode}
    {envO envOF envC : Env CoreQuantScalar}
    (hExt : extractCoreDagNodes allowLogical envS cEnv aEnv mat nid nodes =
      some (cNodes, envSF, cEnvF, aEnvF, matF, nidF))
    (hInv : SameShapeAndConst envS cEnv mat.qEnv envO envC)
    (hEvalO : evalNodes onnxCoreQuantSem envO nodes = some envOF) :
    ∃ envCF, evalNodes coreFp16QuantSem envC nodes = some envCF ∧
      SameShapeAndConst envSF cEnvF matF.qEnv envOF envCF := by
  induction nodes generalizing envS cEnv aEnv mat nid cNodes envO envC with
  | nil =>
    dsimp only [extractCoreDagNodes] at hExt; cases hExt
    dsimp only [evalNodes] at hEvalO; cases hEvalO
    exact ⟨envC, rfl, hInv⟩
  | cons nd rest ih =>
    dsimp only [extractCoreDagNodes] at hExt
    cases h1 : extractCoreDagNode allowLogical envS cEnv aEnv mat nid nd with
    | none => rw [h1] at hExt; cases hExt
    | some r1 =>
      rcases r1 with ⟨cN1, envS1, cEnv1, aEnv1, mat1, nid1⟩
      rw [h1] at hExt; dsimp only at hExt
      cases h2 : extractCoreDagNodes allowLogical envS1 cEnv1 aEnv1 mat1 nid1 rest with
      | none => rw [h2] at hExt; cases hExt
      | some r2 =>
        rcases r2 with ⟨cNR, envS2, cEnv2, aEnv2, mat2, nid2⟩
        rw [h2] at hExt; cases hExt
        dsimp only [evalNodes] at hEvalO
        cases hEO1 : evalNode onnxCoreQuantSem envO nd with
        | none => rw [hEO1] at hEvalO; cases hEvalO
        | some envO1 =>
          rw [hEO1] at hEvalO; dsimp only at hEvalO
          obtain ⟨envC1, hEC1, hInv1⟩ := evalNode_onnx_to_core_of_extracted h1 hInv hEO1
          obtain ⟨envCF, hECF, hInvF⟩ := ih h2 hInv1 hEvalO
          exact ⟨envCF, by dsimp only [evalNodes]; rw [hEC1]; exact hECF, hInvF⟩

end Vane.Proofs.E2E
