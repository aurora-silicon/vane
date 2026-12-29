module

public import Vane.Spec.FrozenFusion
import all Vane.IR.Passes.CoreFuse
import Vane.Proofs.ProofHelpers
import Vane.Proofs.CoreIR
import Vane.Proofs.CoreFuse
import Vane.Proofs.BackendStripDag
import Vane.Proofs.Fusion.Helpers
import Vane.Proofs.Fusion.MatmulCore
import Vane.Proofs.Fusion.BitExactFp16
import Vane.Proofs.Fusion.BitExactQuant
import Vane.Proofs.Fusion.BitExactLoop
import Vane.Proofs.Fp16Helpers
import Vane.Proofs.CoreToHwx.Common.Fp16Lift

public section

namespace Vane.Proofs

open Vane.Float16
open Vane.Conv
open Vane.Lut
open Vane.IR
open Vane.Ane
open Vane.Verify
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs
open Vane.Proofs.Fp16Helpers
open Vane.Proofs.ProofHelpers

theorem evalCoreConvQuantOutTensor_act_and_valid {kh kw pt pl : Nat} {inD outD : Vane.Pe.TensorDims}
    {act : ConvActDesc} {tx : Tensor UInt16 inD} {w : TensorVal CoreQuantScalar}
    {bWords? : Option (Array UInt16)} {outT : Tensor UInt16 outD}
    (h : evalCoreConvQuantOutTensor? kh kw pt pl .none inD outD tx w bWords? = some outT)
    (hSup : ∀ (hPos : 0 < shapeProd w.shape),
      match w.data ⟨0, hPos⟩ with
      | .deqPal _ _ _ => act.quantSupported true = true
      | .deqInt _ _ _ _ _ _ => act.quantSupported false = true
      | _ => True) :
    evalCoreConvQuantOutTensor? kh kw pt pl act inD outD tx w bWords? =
      some (fun ch r col => act.eval (outT ch r col)) ∧
    (∀ ch r col, neNorm (outT ch r col) = outT ch r col) := by
  unfold evalCoreConvQuantOutTensor? at h ⊢; dsimp only at h ⊢
  obtain ⟨hFin, h⟩ := option_ite_none_some h
  rw [hFin]; simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hPos, h⟩ := option_dite_some h
  simp only [hPos, ↓reduceDIte]
  have hSup0 := hSup hPos
  generalize w.data ⟨0, hPos⟩ = s0 at h hSup0 ⊢
  cases s0 with
  | deqPal _ _ _ =>
    obtain ⟨hPal, h⟩ := option_ite_none_some h
    simp only [Bool.or_eq_false_iff] at hPal
    simp only [hPal.1, hSup0, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    obtain rfl := Option.some.inj h
    exact ⟨rfl, fun _ _ _ => Fp16Helpers.neNorm_q15ToFp16 _⟩
  | deqInt _ _ _ _ _ _ =>
    obtain ⟨hMeta, h⟩ := option_ite_none_some h
    simp only [Bool.or_eq_false_iff] at hMeta
    simp only [hMeta.1, hSup0, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    exact evalNeConvQuantTensor_act_and_valid h
  | fp16 _ | quantPal _ _ _ | quantInt _ _ _ _ _ _ => exact (none_ne_some h).elim

theorem quantSupported_of_quantFormatSupportsLut {lspec : LutSpec}
    {actDesc : ConvActDesc} {isPal : Bool}
    (hExt : extractConvAct? (.lut lspec) = some actDesc)
    (hSup : Vane.Quant.quantFormatSupportsLut (if isPal then .pal 4 else .int8) lspec = true) :
    actDesc.quantSupported isPal = true := by
  dsimp only [extractConvAct?] at hExt
  cases hNe : extractNeActOp? (.lut lspec) with
  | none => rw [hNe] at hExt; cases hExt
  | some actOp =>
    obtain ⟨_, _, hGen⟩ := extractNeActOp?_lut_elim hNe
    cases hOp : actOp with
    | copy | relu => rw [hNe, hOp] at hExt; cases hExt
    | relu6 | clip _ _ | abs | sign | threshold _ | thresholdedRelu _ | clampMax _ | clampMin _ =>
      simp only [hNe, hOp, Option.some.injEq] at hExt; subst hExt
      cases isPal <;> rfl
    | generalLut tbl preSc sh? =>
      simp only [hNe, hOp, Option.some.injEq] at hExt; subst hExt
      obtain ⟨lp, hB, rfl, rfl⟩ := hGen tbl preSc sh? hOp
      unfold Vane.Quant.quantFormatSupportsLut at hSup; rw [hB] at hSup; dsimp only at hSup
      cases hSh : lp.inputShiftBits with
      | some _ => rw [hSh] at hSup; cases hSup
      | none =>
        cases isPal with
        | true => rfl
        | false =>
          simp only [hSh, Option.isNone_none, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            Vane.Quant.QuantFormat.isPalette, Bool.false_or, beq_iff_eq] at hSup
          simp only [ConvActDesc.quantSupported, NeActOpDesc.inputShift?, NeActOpDesc.preScale,
            Option.isNone_none, hSup, Vane.Float16.f16PosOne, beq_self_eq_true, Bool.or_true, Bool.and_self]

theorem map_liftFp16_notDeqInt {o : Option (List (TensorVal UInt16))}
    {outs : List (TensorVal CoreQuantScalar)}
    (h : o.map (·.map liftFp16Tensor) = some outs)
    {qv : TensorVal CoreQuantScalar} (hm : qv ∈ outs) (hPos : 0 < shapeProd qv.shape) :
    match qv.data ⟨0, hPos⟩ with
    | .deqInt _ _ _ _ _ _ => False
    | _ => True := by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm; trivial

theorem coreFp16QuantEvalCompute_constQuant_notDeqInt
    (q : Vane.Quant.QuantWeightSpec) (ins : List (TensorVal CoreQuantScalar))
    (outTys : List TensorType) (outs : List (TensorVal CoreQuantScalar))
    (h : coreFp16QuantEvalCompute (.const (.quant q)) ins outTys = some outs)
    (qv : TensorVal CoreQuantScalar) (hm : qv ∈ outs) (hPos : 0 < shapeProd qv.shape) :
    match qv.data ⟨0, hPos⟩ with
    | .deqInt _ _ _ _ _ _ => False
    | _ => True := by
  unfold coreFp16QuantEvalCompute at h
  rcases ins with _ | ⟨x, xs⟩
  · rcases outTys with _ | ⟨outTy, _ | _⟩
    · dsimp only [unliftFp16Tensors?] at h; exact map_liftFp16_notDeqInt h hm hPos
    · dsimp only at h
      obtain ⟨_, h⟩ := option_ite_none_some h
      generalize outTy.shape.toList = sh at h
      rcases sh with _ | ⟨cout, _ | ⟨cin, _ | ⟨kh, _ | ⟨kw, _ | _⟩⟩⟩⟩ <;> try cases h
      dsimp only at h
      cases hW : extractQuantConvWeights? q cout cin (kh * kw) with
      | none => rw [hW] at h; cases h
      | some qW => rw [hW] at h; cases h; rcases List.mem_singleton.mp hm with rfl; cases qW <;> trivial
    · dsimp only [unliftFp16Tensors?] at h; exact map_liftFp16_notDeqInt h hm hPos
  · dsimp only at h; cases hu : unliftFp16Tensors? (x :: xs) with
    | none => rw [hu] at h; cases h | some _ => rw [hu] at h; exact map_liftFp16_notDeqInt h hm hPos

theorem coreFp16QuantEvalCompute_deqPal_notDeqInt
    (fmt : Vane.Quant.QuantFormat) (ins : List (TensorVal CoreQuantScalar))
    (outTys : List TensorType) (outs : List (TensorVal CoreQuantScalar))
    (hPal : fmt.isPalette = true)
    (h : coreFp16QuantEvalCompute (.dequantize fmt) ins outTys = some outs)
    (qv : TensorVal CoreQuantScalar) (hm : qv ∈ outs) (hPos : 0 < shapeProd qv.shape) :
    match qv.data ⟨0, hPos⟩ with
    | .deqInt _ _ _ _ _ _ => False
    | _ => True := by
  unfold coreFp16QuantEvalCompute at h
  rcases ins with _ | ⟨qVal, _ | ⟨x, xs⟩⟩
  · dsimp only [unliftFp16Tensors?] at h; exact map_liftFp16_notDeqInt h hm hPos
  · rcases outTys with _ | ⟨outTy, _ | _⟩
    · dsimp only at h; cases hu : unliftFp16Tensors? [qVal] with
      | none => rw [hu] at h; cases h | some _ => rw [hu] at h; exact map_liftFp16_notDeqInt h hm hPos
    · dsimp only at h; unfold evalCoreDeqVal at h
      obtain ⟨hCond, h⟩ := option_ite_none_some h
      have hFmt : isQuantTensorOfFormat fmt qVal = true := by
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hCond; exact hCond.2
      cases h; rcases List.mem_singleton.mp hm with rfl; dsimp only
      unfold isQuantTensorOfFormat at hFmt
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hFmt
      have h0 := hFmt.2 0 hPos; simp only [hPos, ↓reduceDIte] at h0
      cases hq0 : qVal.data ⟨0, hPos⟩ with
      | quantPal _ _ _ => trivial
      | quantInt _ _ _ _ _ _ =>
        rw [hq0] at h0
        cases fmt with
        | pal _ => simp only [Vane.Quant.QuantFormat.isInteger, Bool.false_and] at h0; cases h0
        | _ => cases hPal
      | fp16 _ | deqPal _ _ _ | deqInt _ _ _ _ _ _ => rw [hq0] at h0; cases h0
    · dsimp only at h; cases hu : unliftFp16Tensors? [qVal] with
      | none => rw [hu] at h; cases h | some _ => rw [hu] at h; exact map_liftFp16_notDeqInt h hm hPos
  · dsimp only at h; cases hu : unliftFp16Tensors? (qVal :: x :: xs) with
    | none => rw [hu] at h; cases h | some _ => rw [hu] at h; exact map_liftFp16_notDeqInt h hm hPos

theorem evalNodes_directPalWeight_notDeqInt {g : SSAGraph CoreOp} (hwf : WellFormed g)
    (env : Env UInt16) :
    ∀ (idx : Nat) (_hidx : idx ≤ g.nodes.size) (envIdx : Env CoreQuantScalar),
      evalNodes coreFp16QuantSem (liftFp16Env env) (g.nodes.toList.take idx) = some envIdx →
      ∀ (v : ValueId) (qv : TensorVal CoreQuantScalar),
        v ∈ g.allDefinedIdsBefore idx →
        envIdx v = some qv →
        isDirectPalWeightCore g v = true →
        ∀ (hPos : 0 < shapeProd qv.shape),
          match qv.data ⟨0, hPos⟩ with
          | .deqInt _ _ _ _ _ _ => False
          | _ => True := by
  intro idx
  induction idx with
  | zero =>
    intro _ envIdx hev v qv _ hEnv _ hPos
    simp only [List.take_zero, evalNodes, Option.some.injEq] at hev; subst hev
    unfold liftFp16Env at hEnv
    cases h0 : env v with
    | none => rw [h0] at hEnv; cases hEnv
    | some tF => simp only [h0, Option.map_some, Option.some.injEq] at hEnv; subst hEnv; trivial
  | succ k ih =>
    intro hkLe envNext hev v qv hvDef hEnv hPal hPos
    have hkLt : k < g.nodes.size := Nat.lt_of_succ_le hkLe
    obtain ⟨envPre, ins, outs, hevPre, _, hop, hSm, rfl⟩ := evalNodes_take_succ_elim coreFp16QuantSem hkLt hev
    rcases bindOutputs_mem_or_prev (shapesMatch_len hSm) hEnv with ⟨hNotOut, hPre⟩ | ⟨hIsOut, hMemOut⟩
    · exact ih (Nat.le_of_lt hkLt) envPre hevPre v qv
        (mem_allDefinedIdsBefore_prev hkLt hvDef hNotOut) hPre hPal hPos
    · unfold isDirectPalWeightCore at hPal; rw [findProducerNode?_at_k hwf hkLt hIsOut] at hPal; dsimp only at hPal
      cases hOp : (g.nodes[k]'hkLt).op with
      | const payload =>
        cases payload with
        | quant q => rw [hOp] at hop; exact coreFp16QuantEvalCompute_constQuant_notDeqInt q _ _ _ hop qv hMemOut hPos
        | f32 _ | fp16 _ => rw [hOp] at hPal; cases hPal
      | dequantize fmt =>
        simp only [hOp] at hPal; rw [hOp] at hop
        exact coreFp16QuantEvalCompute_deqPal_notDeqInt fmt _ _ _ hPal hop qv hMemOut hPos
      | _ => rw [hOp] at hPal; cases hPal

theorem coreFp16Quant_lut_lift_elim {neAct : NeActSpec} {cF : TensorVal UInt16}
    {y : TensorVal CoreQuantScalar} {outTy : TensorType}
    (h : coreFp16QuantSem.evalOp (.lut neAct) [liftFp16Tensor cF] [outTy] = some [y]) :
    ∃ yF, y = liftFp16Tensor yF ∧ coreFp16EvalCompute (.lut neAct) [cF] [outTy] = some [yF] := by
  unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute at h; dsimp only at h
  rw [show unliftFp16Tensors? [liftFp16Tensor cF] = some [cF] by simp only [unliftFp16Tensors?, unliftFp16Tensor_lift]] at h
  obtain ⟨ysF, hysF, hmap⟩ := Option.map_eq_some_iff.mp h
  rcases ysF with _ | ⟨yF, _ | _⟩
  · cases hmap
  · exact ⟨yF, (List.cons.inj hmap).1.symm, hysF⟩
  · cases hmap

theorem evalCoreConvQuantVal_bitExact_act
    (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat)
    (neAct : NeActSpec) (convAct : ConvActivation)
    (xF16 : TensorVal UInt16) (w : TensorVal CoreQuantScalar)
    (b? : Option (TensorVal UInt16)) (c y : TensorVal CoreQuantScalar)
    (convOutTy actOutTy : TensorType)
    (hAct : neActToConvAct neAct = some convAct)
    (hBit : isBitExactConvAct neAct = true)
    (hTyEq : convOutTy = actOutTy)
    (hConv : evalCoreConvQuantVal kh kw sh sw pads groups .none xF16 w b? convOutTy = some [c])
    (hLut : coreFp16QuantSem.evalOp (.lut neAct) [c] [actOutTy] = some [y])
    (hSup : ∀ actDesc, extractConvAct? convAct = some actDesc →
      ∀ (hPos : 0 < shapeProd w.shape),
        match w.data ⟨0, hPos⟩ with
        | .deqPal _ _ _ => actDesc.quantSupported true = true
        | .deqInt _ _ _ _ _ _ => actDesc.quantSupported false = true
        | _ => True) :
    evalCoreConvQuantVal kh kw sh sw pads groups convAct xF16 w b? actOutTy = some [y] := by
  subst hTyEq; unfold evalCoreConvQuantVal at hConv ⊢
  obtain ⟨hPreF, hConv⟩ := option_ite_none_some hConv
  simp only [hPreF, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨inD, outD, act0, hIn, hOut, hAct0, hConv⟩ := evalCoreConvVal_match7_some hConv
  simp only [extractConvAct?, Option.some.injEq] at hAct0; subst hAct0
  cases hGeom : checkCoreConvGeom? inD outD kh kw 1 1 pads 1 with
  | none => rw [hGeom] at hConv; cases hConv
  | some g3 =>
    rcases g3 with ⟨pt, pl, isDw⟩
    cases isDw with
    | true => rw [hGeom] at hConv; cases hConv
    | false =>
      rw [hGeom] at hConv; dsimp only at hConv
      obtain ⟨hShOk, hConv⟩ := option_ite_some_none hConv
      obtain ⟨outT, hOutT, hCEq⟩ := Option.map_eq_some_iff.mp hConv
      have hC : c = liftFp16Tensor (tensorToTensorValLogical convOutTy.shape.toList outD hOut outT) :=
        (List.cons.inj hCEq).1.symm
      subst hC
      obtain ⟨yF, rfl, hActF⟩ := coreFp16Quant_lut_lift_elim hLut
      have hdtF : (convOutTy.dtype != .fp16) = false := by
        simp only [Bool.or_eq_false_iff] at hPreF; exact hPreF.1.1.1.1.1
      obtain ⟨actOp, hActOp, hyF⟩ := coreFp16EvalCompute_lut_of_logical hdtF hOut outT hActF
      obtain ⟨actDesc, hExtC, _, hEvalEq⟩ := bitExact_convAct_desc_valid hAct hBit hActOp
      rw [evalCoreConvVal_match7_eq hIn hOut hExtC, hyF]
      simp only [hGeom, hShOk, ↓reduceIte]
      obtain ⟨hActOut, hValidOut⟩ := evalCoreConvQuantOutTensor_act_and_valid hOutT (hSup actDesc hExtC)
      rw [hActOut]
      simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true]
      congr 2; funext ch r col
      exact hEvalEq (outT ch r col) (hValidOut ch r col)

theorem list_set_eq_take_cons_drop {α : Type}
    (xs : List α) (idx : Nat) (v : α) (h : idx < xs.length) :
    xs.set idx v = xs.take idx ++ [v] ++ xs.drop (idx + 1) := by
  induction xs generalizing idx with
  | nil => cases h
  | cons x xs ih =>
    cases idx with
    | zero => rfl
    | succ idx =>
      simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      exact congrArg (x :: ·) (ih idx (Nat.lt_of_succ_lt_succ h))

theorem rewriteNodeInPlace_preservesSem_at {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} (hwf : WellFormed g) {idx : Nat} (hidx : idx < g.nodes.size)
    (newOp : Op) (newInputs : Array ValueId) (newName? : Option String := none)
    (env : Env α)
    (hstep : ∀ (envIdx envAfter : Env α),
      inputShapesMatch env g.inputs.toList = true →
      evalNodes sem env (g.nodes.toList.take idx) = some envIdx →
      evalNode sem envIdx g.nodes[idx] = some envAfter →
      evalNode sem envIdx { g.nodes[idx] with
        name := newName?.getD g.nodes[idx].name, op := newOp, inputs := newInputs } = some envAfter)
    (outs : List (TensorVal α))
    (hout : evalGraphOutputs sem g env = some outs) :
    evalGraphOutputs sem (rewriteNodeInPlace g idx newOp newInputs newName?) env = some outs := by
  let newNd : IRNode Op := { g.nodes[idx] with name := newName?.getD g.nodes[idx].name, op := newOp, inputs := newInputs }
  have hEq : rewriteNodeInPlace g idx newOp newInputs newName? =
      { g with nodes := (g.nodes.toList.take idx ++ [] ++ [newNd] ++ g.nodes.toList.drop (idx + 1)).toArray } := by
    unfold rewriteNodeInPlace; congr 1
    apply Array.toList_inj.mp
    rw [List.toList_toArray, List.append_nil]
    unfold Array.modify
    simp only [Array.modifyM, Id.run, pure, hidx, ↓reduceDIte]
    exact list_set_eq_take_cons_drop g.nodes.toList idx newNd hidx
  rw [hEq]
  exact insertBeforeAndRewrite_preservesSem_at sem hwf hidx [] newNd env
    (fun envIdx envAfter hIn hevPre hevI => ⟨envIdx, envAfter, rfl, hstep envIdx envAfter hIn hevPre hevI, fun _ _ => rfl⟩)
    outs hout

theorem lookupAll_get1 {α : Type} {env : Env α} {ids : List ValueId} {x w : TensorVal α} {rest : List (TensorVal α)}
    (h : lookupAll env ids = some (x :: w :: rest)) :
    ∃ wId, ids[1]? = some wId ∧ env wId = some w := by
  rcases ids with _ | ⟨_, _ | ⟨wId, _⟩⟩
  · cases h
  · obtain ⟨_, _, hEq⟩ := lookupAll_one_elim h; cases hEq
  · obtain ⟨_, _, _, h1, hEq1⟩ := lookupAll_cons_elim h
    obtain ⟨_, _, hw, _, hEq2⟩ := lookupAll_cons_elim h1
    subst hEq2; injection hEq1 with _ htl; injection htl with hwEq; subst hwEq
    exact ⟨wId, rfl, hw⟩

theorem convAct_rewriteInPlace_bitExact_quant_sem {g : SSAGraph CoreOp}
    (hwf : WellFormed g) {idx : Nat} (hidx : idx < g.nodes.size)
    {j : Nat} (hjLt : j < idx) (hjSz : j < g.nodes.size)
    {neAct : NeActSpec} {convAct : ConvActivation} {inId actOutId : ValueId} {actOutTy : TensorType}
    {kh kw sh sw : Nat} {pads : Array Nat} {groups : Nat} {hasBias : Bool}
    (hIOp : (g.nodes[idx]'hidx).op = .lut neAct)
    (hIIn : (g.nodes[idx]'hidx).inputs.toList = [inId])
    (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(actOutId, actOutTy)])
    (hna : neActToConvAct neAct = some convAct)
    (hBitAct : isBitExactConvAct neAct = true)
    (hJOp : (g.nodes[j]'hjSz).op = .conv kh kw sh sw pads groups hasBias .none)
    (hJOut : (g.nodes[j]'hjSz).outputs.toList = [(inId, actOutTy)])
    (hLegal : isConvActQuantLegalCore g (g.nodes[j]'hjSz) convAct = true) :
    ∀ (env : Env UInt16) (qOuts : List (TensorVal CoreQuantScalar)),
      evalGraphOutputs coreFp16QuantSem g (liftFp16Env env) = some qOuts →
      evalGraphOutputs coreFp16QuantSem
        (rewriteNodeInPlace g idx (.conv kh kw sh sw pads groups hasBias convAct)
          (g.nodes[j]'hjSz).inputs (some (g.nodes[j]'hjSz).name))
        (liftFp16Env env) = some qOuts := by
  intro env qOuts hqOuts
  refine rewriteNodeInPlace_preservesSem_at coreFp16QuantSem hwf hidx (.conv kh kw sh sw pads groups hasBias convAct)
    (g.nodes[j]'hjSz).inputs (some (g.nodes[j]'hjSz).name) (liftFp16Env env) (fun envIdx envAfter _ hevPre hevI => ?_) qOuts hqOuts
  obtain ⟨convIns, c, hluJ, hEnvIn, hopJ⟩ := evalNodes_take_node_at_j coreFp16QuantSem hwf hjLt hidx hJOut hevPre
  rw [hJOp] at hopJ
  obtain ⟨lutIns, y, hluI, hopI, hsmI, hAfterEq⟩ := evalNode_singleOut_elim hIOut hevI
  rw [hIIn] at hluI; rw [hIOp] at hopI
  simp only [lookupAll, hEnvIn, Option.some.injEq] at hluI; rw [← hluI] at hopI
  have hWQuantSup : ∀ (w : TensorVal CoreQuantScalar) (wId : ValueId),
      (g.nodes[j]'hjSz).inputs[1]? = some wId → envIdx wId = some w → unliftFp16Tensor? w = none →
      ∀ actDesc, extractConvAct? convAct = some actDesc → ∀ (hPos : 0 < shapeProd w.shape),
        match w.data ⟨0, hPos⟩ with | .deqPal _ _ _ => actDesc.quantSupported true = true | .deqInt _ _ _ _ _ _ => actDesc.quantSupported false = true | _ => True := by
    intro w wId hwId hEnvW hwNone actDesc hExtA hPos
    have hwDefIdx : wId ∈ g.allDefinedIdsBefore idx := by
      simp only [Array.getElem?_eq_some_iff] at hwId
      exact defBeforeUse_of_lt hwf hjLt hjSz (hwId.2 ▸ List.getElem_mem (l := (g.nodes[j]'hjSz).inputs.toList) (by rw [Array.length_toList]; exact hwId.1))
    unfold isConvActQuantLegalCore at hLegal
    cases hIsQ : isConvQuantWeightCore g (g.nodes[j]'hjSz) with
    | false =>
      unfold isConvQuantWeightCore at hIsQ; rw [hwId] at hIsQ
      obtain ⟨wF, hwLift⟩ := evalNodes_nonQuantCarrier_fp16 hwf env idx (Nat.le_of_lt hidx) envIdx hevPre wId w (g.nodes.size + 1) (Nat.succ_le_succ (Nat.le_of_lt hidx)) hwDefIdx hEnvW hIsQ
      rw [hwLift, unliftFp16Tensor_lift] at hwNone; cases hwNone
    | true =>
      simp only [hIsQ, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hLegal
      cases convAct with
      | none | relu => cases hExtA; cases w.data ⟨0, hPos⟩ <;> trivial
      | lut lspec =>
        simp only [hwId] at hLegal
        cases hPal : isDirectPalWeightCore g wId with
        | true =>
          simp only [hPal, ↓reduceIte] at hLegal
          have hNotInt := evalNodes_directPalWeight_notDeqInt hwf env idx (Nat.le_of_lt hidx) envIdx hevPre wId w hwDefIdx hEnvW hPal hPos
          cases hw0 : w.data ⟨0, hPos⟩ with
          | deqPal _ _ _ => exact quantSupported_of_quantFormatSupportsLut (isPal := true) hExtA hLegal
          | deqInt _ _ _ _ _ _ => rw [hw0] at hNotInt; exact False.elim hNotInt
          | _ => trivial
        | false =>
          simp only [hPal, Bool.false_eq_true, ↓reduceIte] at hLegal
          have hSupF := quantSupported_of_quantFormatSupportsLut (isPal := false) hExtA hLegal
          have hSupT : actDesc.quantSupported true = true := by cases actDesc with | none | relu => rfl | lut _ => simp only [ConvActDesc.quantSupported, Bool.and_eq_true] at hSupF ⊢; exact ⟨hSupF.1, rfl⟩
          cases w.data ⟨0, hPos⟩ <;> first | exact hSupT | exact hSupF | trivial
  have hDisp : ∀ (xF : TensorVal UInt16) (w : TensorVal CoreQuantScalar) (bF? : Option (TensorVal UInt16))
      (hW : ∃ wId, (g.nodes[j]'hjSz).inputs[1]? = some wId ∧ envIdx wId = some w),
      (match unliftFp16Tensor? w with | some wF => (evalCoreConvVal kh kw sh sw pads groups .none xF wF bF? actOutTy).map (·.map liftFp16Tensor) | none => evalCoreConvQuantVal kh kw sh sw pads groups .none xF w bF? actOutTy) = some [c] →
      (match unliftFp16Tensor? w with | some wF => (evalCoreConvVal kh kw sh sw pads groups convAct xF wF bF? actOutTy).map (·.map liftFp16Tensor) | none => evalCoreConvQuantVal kh kw sh sw pads groups convAct xF w bF? actOutTy) = some [y] := by
    intro xF w bF? ⟨wId, hwId, hEnvW⟩ hD
    cases hw : unliftFp16Tensor? w with
    | some wF =>
      simp only [hw] at hD ⊢; obtain ⟨csF, hcsF, hmap⟩ := Option.map_eq_some_iff.mp hD
      rcases csF with _ | ⟨cF, _ | _⟩
      · cases hmap
      · obtain ⟨yF, rfl, hActF⟩ := coreFp16Quant_lut_lift_elim ((List.cons.inj hmap).1.symm ▸ hopI)
        exact congrArg (Option.map (List.map liftFp16Tensor)) (evalCoreConvVal_bitExact_act kh kw sh sw pads groups neAct convAct xF wF bF? cF yF actOutTy hna hBitAct hcsF hActF)
      · cases hmap
    | none =>
      simp only [hw] at hD ⊢
      exact evalCoreConvQuantVal_bitExact_act kh kw sh sw pads groups neAct convAct xF w bF? c y actOutTy actOutTy hna hBitAct rfl hD hopI (hWQuantSup w wId hwId hEnvW hw)
  rw [hAfterEq]; refine evalNode_singleOut_intro hIOut hluJ ?_ hsmI
  unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute at hopJ ⊢; dsimp only at hopJ ⊢
  rcases convIns with _ | ⟨x, _ | ⟨w, _ | ⟨b, _ | _⟩⟩⟩ <;> try cases hopJ
  · dsimp only at hopJ ⊢; cases hasBias with | true => simp only [↓reduceIte] at hopJ; cases hopJ | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hopJ ⊢
    cases hx : unliftFp16Tensor? x with | none => rw [hx] at hopJ; cases hopJ | some xF =>
    simp only [hx] at hopJ ⊢; obtain ⟨wId, hwId, hEnvW⟩ := lookupAll_get1 hluJ
    exact hDisp xF w none ⟨wId, by rw [← Array.getElem?_toList]; exact hwId, hEnvW⟩ hopJ
  · dsimp only at hopJ ⊢; cases hasBias with | false => simp only [Bool.not_false, ↓reduceIte] at hopJ; cases hopJ | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hopJ ⊢
    cases hx : unliftFp16Tensor? x with | none => rw [hx] at hopJ; cases hopJ | some xF =>
    cases hb : unliftFp16Tensor? b with | none => rw [hx, hb] at hopJ; cases hopJ | some bF =>
    simp only [hx, hb] at hopJ ⊢; obtain ⟨wId, hwId, hEnvW⟩ := lookupAll_get1 hluJ
    exact hDisp xF w (some bF) ⟨wId, by rw [← Array.getElem?_toList]; exact hwId, hEnvW⟩ hopJ

theorem ruleFuseConvAct_bitExact_quant_sem {g g' : SSAGraph CoreOp}
    (hwf : WellFormed g) (hBit : GraphBitExactConvActs g) (happ : ruleFuseConvAct.apply g = some g') :
    ∀ (env : Env UInt16) (qOuts : List (TensorVal CoreQuantScalar)),
      evalGraphOutputs coreFp16QuantSem g (liftFp16Env env) = some qOuts →
      evalGraphOutputs coreFp16QuantSem g' (liftFp16Env env) = some qOuts := by
  obtain ⟨idx, hidx, j, hjLt, hjSz, neAct, convAct, inId, actOutId, actOutTy,
    kh, kw, sh, sw, pads, groups, hasBias, hIOp, hIIn, hIOut, hna, _, hfp, hJOp, hJOut, hLegal, hgEq⟩ := ruleFuseConvAct_elim happ
  rw [hgEq]
  have hBitAct : isBitExactConvAct neAct = true :=
    hBit idx hidx neAct inId (g.nodes[j]'hjSz) kh kw sh sw pads groups hasBias hIOp hIIn (by rw [hna]; exact Option.some_ne_none _) hfp hJOp
  exact convAct_rewriteInPlace_bitExact_quant_sem hwf hidx hjLt hjSz hIOp hIIn hIOut hna hBitAct hJOp hJOut hLegal

theorem fuseConvActCore_bitExact_coreFp16QuantSem (g : SSAGraph CoreOp)
    (hwf : WellFormed g) (hBit : GraphBitExactConvActs g) :
    ∀ (env : Env UInt16) (qOuts : List (TensorVal CoreQuantScalar)),
      evalGraphOutputs coreFp16QuantSem g (liftFp16Env env) = some qOuts →
      evalGraphOutputs coreFp16QuantSem (fuseConvActCore g).1 (liftFp16Env env) = some qOuts := by
  rw [fuseConvActCore_fst_eq]
  obtain ⟨⟨hwf1, _⟩, hsem1⟩ := applyRewrites_single_ind ruleFuseConvAct
    (fun g => WellFormed g ∧ GraphBitExactConvActs g)
    (fun g1 g2 => ∀ (env : Env UInt16) (qOuts : List (TensorVal CoreQuantScalar)),
      evalGraphOutputs coreFp16QuantSem g1 (liftFp16Env env) = some qOuts →
      evalGraphOutputs coreFp16QuantSem g2 (liftFp16Env env) = some qOuts)
    (fun _ _ _ h => h) (fun _ _ _ h1 h2 env outs hout => h2 env outs (h1 env outs hout))
    (fun g0 g1 hP happ => ⟨ruleFuseConvAct_preservesWF g0 g1 hP.1 happ, ruleFuseConvAct_preserves_bitExact hP.1 hP.2 happ⟩)
    (fun _ _ hP happ => ruleFuseConvAct_bitExact_quant_sem hP.1 hP.2 happ)
    (g.nodes.size + 1) g ⟨hwf, hBit⟩
  exact fun env outs hout => evalGraph_dce coreFp16QuantSem _ hwf1 (liftFp16Env env) outs (hsem1 env outs hout)

theorem unflatten3D_flatIdx4D {h r c : Nat} (hr : 0 < r) (hc : 0 < c) {i : Nat}
    (hi : i < h * (r * c)) :
    ∃ (bi : Fin h) (ri : Fin r) (ci : Fin c), flatIdx4D { c := h, h := r, w := c } bi.val ri.val ci.val = i := by
  have hrcPos : 0 < r * c := Nat.mul_pos hr hc
  refine ⟨⟨i / (r * c), (Nat.div_lt_iff_lt_mul hrcPos).mpr hi⟩,
    ⟨(i % (r * c)) / c, (Nat.div_lt_iff_lt_mul hc).mpr (Nat.mod_lt _ hrcPos)⟩,
    ⟨(i % (r * c)) % c, Nat.mod_lt _ hc⟩, ?_⟩
  dsimp only [flatIdx4D]
  have h1 : (i % (r * c)) / c * c + (i % (r * c)) % c = i % (r * c) := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have h2 : i / (r * c) * (r * c) + i % (r * c) = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  rw [Nat.add_assoc, h1, h2]

theorem evalTranspose_0132_unlift {h r c : Nat} (hh : 0 < h) (hr : 0 < r) (hc : 0 < c)
    {orig tT : TensorVal CoreQuantScalar} {tTF : TensorVal UInt16}
    (hSh : orig.shape = [1, h, r, c])
    (hTr : evalTranspose #[0, 1, 3, 2] orig = some tT)
    (hUnl : unliftFp16Tensor? tT = some tTF) :
    ∃ origF : TensorVal UInt16,
      orig = liftFp16Tensor origF ∧ evalTranspose #[0, 1, 3, 2] origF = some tTF := by
  have hTlift : tT = liftFp16Tensor tTF := liftFp16Tensor_of_unlift hUnl; subst hTlift
  obtain ⟨_, hData⟩ := evalTranspose_0132_data_poly hh hr hc hSh hTr
  have hOrigFp16 : ∀ i : Fin (shapeProd orig.shape), isFp16Scalar (orig.data i) = true := by
    intro i
    obtain ⟨bi, ri, ci, hIdxEq⟩ := unflatten3D_flatIdx4D (h := h) hr hc
      (Nat.lt_of_lt_of_eq i.isLt (by rw [hSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]))
    have hEq := hData bi ci ri
    rw [show (⟨flatIdx4D { c := h, h := r, w := c } bi.val ri.val ci.val, _⟩ : Fin (shapeProd orig.shape)) = i from Fin.ext hIdxEq] at hEq
    rw [← hEq]; rfl
  obtain ⟨origF, rfl⟩ := eq_liftFp16Tensor_of_all_fp16 hOrigFp16
  rw [evalTranspose_lift] at hTr
  obtain ⟨tTF', hTrF, hEq⟩ := Option.map_eq_some_iff.mp hTr
  obtain rfl := some_eq_of_eq_some (unliftFp16Tensor_lift tTF') (hEq ▸ unliftFp16Tensor_lift tTF)
  exact ⟨origF, rfl, hTrF⟩

theorem coreFp16Quant_matmul_transfer {trA1 trB1 trA2 trB2 : Bool} {scaleBits : UInt16}
    {a1 b1 a2 b2 y : TensorVal CoreQuantScalar} {outTy : TensorType}
    (hMm : coreFp16QuantSem.evalOp (.matmul trA1 trB1 scaleBits) [a1, b1] [outTy] = some [y])
    (hBody : ∀ aF1 bF1, unliftFp16Tensor? a1 = some aF1 → unliftFp16Tensor? b1 = some bF1 →
      ∃ aF2 bF2, a2 = liftFp16Tensor aF2 ∧ b2 = liftFp16Tensor bF2 ∧
        coreFp16Sem.evalOp (.matmul trA1 trB1 scaleBits) [aF1, bF1] [outTy] =
        coreFp16Sem.evalOp (.matmul trA2 trB2 scaleBits) [aF2, bF2] [outTy]) :
    coreFp16QuantSem.evalOp (.matmul trA2 trB2 scaleBits) [a2, b2] [outTy] = some [y] := by
  unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute at hMm ⊢; dsimp only at hMm ⊢
  cases huA : unliftFp16Tensor? a1 with
  | none => simp only [unliftFp16Tensors?, huA] at hMm; cases hMm
  | some aF1 =>
    cases huB : unliftFp16Tensor? b1 with
    | none => simp only [unliftFp16Tensors?, huA, huB] at hMm; cases hMm
    | some bF1 =>
      simp only [unliftFp16Tensors?, huA, huB] at hMm
      obtain ⟨aF2, bF2, rfl, rfl, hEq⟩ := hBody aF1 bF1 huA huB
      simp only [unliftFp16Tensors?, unliftFp16Tensor_lift]
      exact (congrArg (Option.map (List.map liftFp16Tensor)) hEq).symm.trans hMm

theorem fuseMatmulTransposeLoop_bitExact_coreFp16QuantSem (fuel : Nat) (g g' : SSAGraph CoreOp)
    (acc cnt : Nat) (hwf : WellFormed g) (hBit : GraphBitExactMatmul4D g)
    (h : fuseMatmulTransposeLoop fuel g acc = .ok (g', cnt)) :
    SemRefines coreFp16QuantSem g g' := by
  have hTrRawElim : ∀ {orig tT : TensorVal CoreQuantScalar} {ty : TensorType},
      coreFp16QuantSem.evalOp (.transpose #[0, 1, 3, 2]) [orig] [ty] = some [tT] →
      evalTranspose #[0, 1, 3, 2] orig = some tT := by
    intro orig tT ty hOp
    unfold coreFp16QuantSem mkCoreSemantics at hOp; dsimp only at hOp
    obtain ⟨t1, h1, hEq⟩ := Option.map_eq_some_iff.mp hOp; cases (List.cons.inj hEq).1; exact h1
  refine fuseMatmulTransposeLoop_bitExact_of_laws coreFp16QuantSem (fun _ _ hwf0 hBit0 hs =>
    fuseMatmulTransposeStep_bitExact_of_laws coreFp16QuantSem ?_ ?_ hwf0 hBit0 hs) fuel g g' acc cnt hwf hBit h
  · intro trB scaleBits hH m k n origA aT bVal y _ outTy hmGt1 hkLe128 hOrigShVal hbShVal houtSh hopJ hMm
    have hTrRaw := hTrRawElim hopJ
    obtain ⟨hhP, hkP, hmP⟩ := evalTranspose_0132_pos_4D hOrigShVal hTrRaw
    refine coreFp16Quant_matmul_transfer hMm fun aTF bF huA huB => ?_
    obtain ⟨origAF, hOrigLift, hTrF⟩ := evalTranspose_0132_unlift hhP hkP hmP hOrigShVal hTrRaw huA
    exact ⟨origAF, bF, hOrigLift, liftFp16Tensor_of_unlift huB,
      matmulTranspose4D_bitExact_coreFp16Sem.2 trB scaleBits hH m k n origAF aTF bF outTy hmGt1 hkLe128
        (by rwa [hOrigLift] at hOrigShVal) (by rwa [liftFp16Tensor_of_unlift huB] at hbShVal) houtSh
        (by unfold coreFp16Sem mkCoreSemantics; dsimp only; rw [hTrF]; rfl)⟩
  · intro trA scaleBits hH m k n aVal origB bT y _ outTy hkGt1 hnLe128 haShVal hOrigShVal houtSh hopJ hMm
    have hTrRaw := hTrRawElim hopJ
    obtain ⟨hhP, hnP, hkP⟩ := evalTranspose_0132_pos_4D hOrigShVal hTrRaw
    refine coreFp16Quant_matmul_transfer hMm fun aF bTF huA huB => ?_
    obtain ⟨origBF, hOrigLift, hTrF⟩ := evalTranspose_0132_unlift hhP hnP hkP hOrigShVal hTrRaw huB
    exact ⟨aF, origBF, liftFp16Tensor_of_unlift huA, hOrigLift,
      matmulTranspose4D_bitExact_coreFp16Sem.1 trA scaleBits hH m k n aF origBF bTF outTy hkGt1 hnLe128
        (by rwa [liftFp16Tensor_of_unlift huA] at haShVal) (by rwa [hOrigLift] at hOrigShVal) houtSh
        (by unfold coreFp16Sem mkCoreSemantics; dsimp only; rw [hTrF]; rfl)⟩

theorem e2e_strict_verified_fused_concurrent_sound : S_e2e_strict_verified_fused_concurrent := by
  intro g0 g1 mmTrCnt fuel opts stripMode allowW aneProg aneOut cm
    hwf0 hBitConv0 hBitMm0 gConv hMmTr g2 hLower hComp
  have hwfConv : WellFormed gConv := wellFormed_fuseConvActCore g0 hwf0
  have hsemConv := fuseConvActCore_bitExact_coreFp16QuantSem g0 hwf0 hBitConv0
  have hBitMmConv : GraphBitExactMatmul4D gConv :=
    fuseConvActCore_preserves_bitExactMatmul4D g0 hwf0 hBitMm0
  have hwf1 : WellFormed g1 := fuseMatmulTransposeLoop_wf _ gConv g1 0 mmTrCnt hwfConv hMmTr
  have hsem1 : SemRefines coreFp16QuantSem gConv g1 :=
    fuseMatmulTransposeLoop_bitExact_coreFp16QuantSem _ gConv g1 0 mmTrCnt hwfConv hBitMmConv hMmTr
  obtain ⟨hCore, summary, fps, hFp, hSz, hFresh, hDon, hEval1⟩ :=
    e2e_strict_verified_concurrent_sound g1 fuel opts stripMode allowW
      aneProg aneOut cm hwf1 hLower hComp
  refine ⟨hCore, summary, fps, hFp, hSz, hFresh, hDon, ?_⟩
  intro env ysCore hNonNaN hNeNorm hEval0
  have hEval1' : evalCoreFp16Outputs g1 env = some ysCore := by
    unfold evalCoreFp16Outputs at hEval0 ⊢
    cases hev0 : evalGraphOutputs coreFp16QuantSem g0 (liftFp16Env env) with
    | none => rw [hev0] at hEval0; cases hEval0
    | some qOuts =>
      simp only [hev0, Option.bind_some] at hEval0
      rw [hsem1 (liftFp16Env env) qOuts (hsemConv env qOuts hev0)]
      exact hEval0
  exact hEval1 env ysCore hNonNaN hNeNorm hEval1'

theorem fuseMatmulTransposeBitExactLoop_wf (fuel : Nat) (g : SSAGraph CoreOp) (acc : Nat)
    (hwf : WellFormed g) : WellFormed (fuseMatmulTransposeBitExactLoop fuel g acc).1 := by
  induction fuel generalizing g acc with
  | zero => exact hwf
  | succ f ih =>
    unfold fuseMatmulTransposeBitExactLoop
    cases hs : fuseMatmulTransposeBitExactStep g with
    | none => exact hwf
    | some g' => exact ih g' (acc + 1) (fuseMatmulTransposeBitExactStep_wf hwf hs)

theorem fuseMatmulTransposeBitExactLoop_inputs (fuel : Nat) (g : SSAGraph CoreOp) (acc : Nat)
    (hwf : WellFormed g) : (fuseMatmulTransposeBitExactLoop fuel g acc).1.inputs = g.inputs := by
  induction fuel generalizing g acc with
  | zero => rfl
  | succ f ih =>
    unfold fuseMatmulTransposeBitExactLoop
    cases hs : fuseMatmulTransposeBitExactStep g with
    | none => rfl
    | some g' =>
      rw [ih g' (acc + 1) (fuseMatmulTransposeBitExactStep_wf hwf hs),
        fuseMatmulTransposeBitExactStep_inputs hwf hs]

theorem fuseMatmulTransposeBitExactLoop_bitExact_of_quant
    (sem : OpSemantics CoreOp CoreQuantScalar)
    (hTrRawElim : ∀ {orig tT : TensorVal CoreQuantScalar} {ty : TensorType},
      sem.evalOp (.transpose #[0, 1, 3, 2]) [orig] [ty] = some [tT] →
      evalTranspose #[0, 1, 3, 2] orig = some tT)
    (hMmEq : ∀ trA trB scaleBits a b outTy,
      sem.evalOp (.matmul trA trB scaleBits) [a, b] [outTy] =
      coreFp16QuantSem.evalOp (.matmul trA trB scaleBits) [a, b] [outTy])
    (fuel : Nat) (g : SSAGraph CoreOp) (acc : Nat) (hwf : WellFormed g) :
    SemRefines sem g (fuseMatmulTransposeBitExactLoop fuel g acc).1 := by
  refine fuseMatmulTransposeBitExactLoop_bitExact_of_laws sem ?_ ?_ fuel g acc hwf
  · intro trB scaleBits hH m k n origA aT bVal y _ outTy hmGt1 hkLe128 hOrigShVal hbShVal houtSh hopJ hMm
    have hTrRaw := hTrRawElim hopJ
    obtain ⟨hhP, hkP, hmP⟩ := evalTranspose_0132_pos_4D hOrigShVal hTrRaw
    rw [hMmEq] at hMm ⊢
    refine coreFp16Quant_matmul_transfer hMm fun aTF bF huA huB => ?_
    obtain ⟨origAF, hOrigLift, hTrF⟩ := evalTranspose_0132_unlift hhP hkP hmP hOrigShVal hTrRaw huA
    exact ⟨origAF, bF, hOrigLift, liftFp16Tensor_of_unlift huB,
      matmulTranspose4D_bitExact_coreFp16Sem.2 trB scaleBits hH m k n origAF aTF bF outTy hmGt1 hkLe128
        (by rwa [hOrigLift] at hOrigShVal) (by rwa [liftFp16Tensor_of_unlift huB] at hbShVal) houtSh
        (by unfold coreFp16Sem mkCoreSemantics; dsimp only; rw [hTrF]; rfl)⟩
  · intro trA scaleBits hH m k n aVal origB bT y _ outTy hkGt1 hnLe128 haShVal hOrigShVal houtSh hopJ hMm
    have hTrRaw := hTrRawElim hopJ
    obtain ⟨hhP, hnP, hkP⟩ := evalTranspose_0132_pos_4D hOrigShVal hTrRaw
    rw [hMmEq] at hMm ⊢
    refine coreFp16Quant_matmul_transfer hMm fun aF bTF huA huB => ?_
    obtain ⟨origBF, hOrigLift, hTrF⟩ := evalTranspose_0132_unlift hhP hnP hkP hOrigShVal hTrRaw huB
    exact ⟨aF, origBF, liftFp16Tensor_of_unlift huA, hOrigLift,
      matmulTranspose4D_bitExact_coreFp16Sem.1 trA scaleBits hH m k n aF origBF bTF outTy hkGt1 hnLe128
        (by rwa [liftFp16Tensor_of_unlift huA] at haShVal) (by rwa [hOrigLift] at hOrigShVal) houtSh
        (by unfold coreFp16Sem mkCoreSemantics; dsimp only; rw [hTrF]; rfl)⟩

theorem fuseMatmulTransposeBitExactLoop_bitExact_coreFp16QuantSem
    (fuel : Nat) (g : SSAGraph CoreOp) (acc : Nat) (hwf : WellFormed g) :
    SemRefines coreFp16QuantSem g (fuseMatmulTransposeBitExactLoop fuel g acc).1 :=
  fuseMatmulTransposeBitExactLoop_bitExact_of_quant coreFp16QuantSem
    (fun hOp => by
      unfold coreFp16QuantSem mkCoreSemantics at hOp; dsimp only at hOp
      obtain ⟨t1, h1, hEq⟩ := Option.map_eq_some_iff.mp hOp
      cases (List.cons.inj hEq).1; exact h1)
    (fun _ _ _ _ _ _ => rfl) fuel g acc hwf

end Vane.Proofs
