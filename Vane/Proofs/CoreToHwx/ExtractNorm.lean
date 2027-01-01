module

import Vane.Proofs.BackendDag.Conv
import Vane.Proofs.BackendDag.Matmul
import Vane.Proofs.ProofHelpers
public import Vane.Proofs.CoreToHwx.SynOk
public import Vane.Proofs.CoreToHwx.Common
import Vane.Proofs.CoreToHwx.MatmulView.ReshapeTranspose

public section

/-!
# CoreToHwx `ExtractNorm`

`extractCoreDagNode`/`extractCoreDagNodes` `SynOk`, normedness, and output-resolution helpers.
-/

namespace Vane.Proofs

open Vane.Float16
open Vane.Pe
open Vane.Lut
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidateCoreToAne
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs
open Vane.Proofs.ProofHelpers (option_ite_some_none option_ite_none_some except_ite_error_ok)

private theorem synOk_elemUnary {allowLogical : Bool} {env env' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nextSynthId nextSynthId' outId : ValueId}
    {nm : String} {uop : ElemUnaryOp} {insL : List ValueId} {outTy : TensorType} {cNodes1 : List DagAneNode}
    (h : extractCoreDagNode allowLogical env cEnv aEnv mat nextSynthId
      ⟨nm, .elemUnary uop, ⟨insL⟩, ⟨[(outId, outTy)]⟩⟩ = some (cNodes1, env', cEnv', aEnv', mat', nextSynthId')) :
    coreToHwx_SynOkPost allowLogical env env' cNodes1 := by
  dsimp -zetaHave only [extractCoreDagNode] at h
  refine coreToHwx_fp16_guard env cEnv mat outId outTy h fun outDims hd h1 => ?_; clear h
  refine coreToHwx_match_single_in env insL h1 fun _ _ _ h2 => ?_; clear h1
  have h3 := (option_ite_none_some h2).2; clear h2
  cases hdu : coreUnaryToDagOp? uop with
  | some _ => rw [hdu] at h3; exact coreToHwx_synOk_one hd h3 (coreUnaryToDagOp?_valid hdu)
  | none =>
    rw [hdu] at h3
    cases uop with
    | log => cases hLog2 : extractNeActOp? (.lut .log2) with | none => rw [hLog2] at h3; cases h3 | some _ => rw [hLog2] at h3; exact coreToHwx_synOk_two hd h3 (extractNeActOp?_valid hLog2) rfl
    | softplus =>
      cases hExp : extractNeActOp? (.lut .exp) with | none => rw [hExp] at h3; cases h3 | some _ =>
      cases hLog2 : extractNeActOp? (.lut .log2) with | none => rw [hExp, hLog2] at h3; cases h3 | some _ =>
      rw [hExp, hLog2] at h3; exact coreToHwx_synOk_four hd h3 (extractNeActOp?_valid hExp) rfl (extractNeActOp?_valid hLog2) rfl
    | _ => cases h3

private theorem synOk_elemBinary {allowLogical : Bool} {env env' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nextSynthId nextSynthId' outId : ValueId}
    {nm : String} {bop : ElemBinaryOp} {insL : List ValueId} {outTy : TensorType} {cNodes1 : List DagAneNode}
    (h : extractCoreDagNode allowLogical env cEnv aEnv mat nextSynthId
      ⟨nm, .elemBinary bop, ⟨insL⟩, ⟨[(outId, outTy)]⟩⟩ = some (cNodes1, env', cEnv', aEnv', mat', nextSynthId')) :
    coreToHwx_SynOkPost allowLogical env env' cNodes1 := by
  dsimp -zetaHave only [extractCoreDagNode] at h
  refine coreToHwx_fp16_guard env cEnv mat outId outTy h fun outDims hd h1 => ?_; clear h
  refine coreToHwx_match_two_ins insL h1 fun xId zId h2 => ?_; clear h1
  cases hlx : lookupLogicalShape env xId with
  | none =>
    cases hlz : lookupLogicalShape env zId with | none => rw [hlx, hlz] at h2; cases h2 | some pz =>
    rcases pz with ⟨zLog, zDims⟩; rw [hlx, hlz] at h2; clear hlx hlz; dsimp only at h2
    cases hlc : lookupCoreConst cEnv xId with | none => rw [hlc] at h2; cases h2 | some pc =>
    rcases pc with ⟨cSh, cWords⟩; rw [hlc] at h2; dsimp only at h2; clear hlc
    cases hcb : extractCoreConstBinary? bop outId outTy.shape.toList outDims (resolveAlias aEnv zId) zLog zDims xId cSh cWords true mat nextSynthId with
    | none => rw [hcb] at h2; cases h2 | some _ => rw [hcb] at h2; exact coreToHwx_synOk_done hd h2 (coreToHwx_extractCoreConstBinary_synOk hcb)
  | some px =>
    rcases px with ⟨xLog, xDims⟩
    cases hlz : lookupLogicalShape env zId with
    | none =>
      rw [hlx, hlz] at h2; clear hlx hlz; dsimp only at h2
      cases hlc : lookupCoreConst cEnv zId with | none => rw [hlc] at h2; cases h2 | some pc =>
      rcases pc with ⟨cSh, cWords⟩; rw [hlc] at h2; dsimp only at h2; clear hlc
      cases hcb : extractCoreConstBinary? bop outId outTy.shape.toList outDims (resolveAlias aEnv xId) xLog xDims zId cSh cWords false mat nextSynthId with
      | none => rw [hcb] at h2; cases h2 | some _ => rw [hcb] at h2; exact coreToHwx_synOk_done hd h2 (coreToHwx_extractCoreConstBinary_synOk hcb)
    | some pz =>
      rcases pz with ⟨_, _⟩; rw [hlx, hlz] at h2; clear hlx hlz
      have h3 := (option_ite_none_some h2).2; clear h2
      cases hb : coreBinaryToPeBinOp? bop with
      | some _ => rw [hb] at h3; exact coreToHwx_synOk_one hd h3 trivial
      | none => rw [hb] at h3; cases hInv : extractNeActOp? (.lut .inverse) with | none => rw [hInv] at h3; cases h3 | some _ => rw [hInv] at h3; exact coreToHwx_synOk_two hd h3 (extractNeActOp?_valid hInv) trivial

private theorem synOk_conv {allowLogical : Bool} {env env' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nextSynthId nextSynthId' outId : ValueId}
    {nm : String} {kh kw sh sw : Nat} {pads : Array Nat} {groups : Nat} {hasBias : Bool} {act : Conv.ConvActivation}
    {insL : List ValueId} {outTy : TensorType} {cNodes1 : List DagAneNode}
    (h : extractCoreDagNode allowLogical env cEnv aEnv mat nextSynthId
      ⟨nm, .conv kh kw sh sw pads groups hasBias act, ⟨insL⟩, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, env', cEnv', aEnv', mat', nextSynthId')) :
    coreToHwx_SynOkPost allowLogical env env' cNodes1 := by
  dsimp -zetaHave only [extractCoreDagNode] at h
  refine coreToHwx_fp16_guard env cEnv mat outId outTy h fun outDims hd h1 => ?_; clear h
  refine coreToHwx_match_conv_ins insL hasBias h1 fun xId wId bId? hb => ?_; clear h1
  cases hlx : lookupLogicalShape env xId with | none => rw [hlx] at hb; cases hb | some px =>
  rcases px with ⟨_, inDims⟩; rw [hlx] at hb; clear hlx
  cases hlw : lookupCoreConst cEnv wId with
  | none =>
    rw [hlw] at hb; clear hlw
    cases hlq : lookupCoreQuant mat.qEnv wId with | none => rw [hlq] at hb; cases hb | some pq =>
    rcases pq with ⟨isDeq, _, _⟩; cases isDeq with | false => rw [hlq] at hb; cases hb | true =>
    cases ha : extractConvAct? act with | none => rw [hlq, ha] at hb; cases hb | some _ =>
    rw [hlq, ha] at hb; clear hlq; have hv := extractConvAct?_valid ha
    have hb1 := (option_ite_none_some hb).2; clear hb
    cases hcg : checkCoreConvGeom? inDims outDims kh kw 1 1 pads 1 with | none => rw [hcg] at hb1; cases hb1 | some cg =>
    rcases cg with ⟨_, _, isDw⟩; rw [hcg] at hb1; clear hcg
    cases isDw with | true => cases hb1 | false =>
    cases bId? with
    | none => exact coreToHwx_synOk_one hd hb1 hv
    | some bId => dsimp only at hb1; cases hlb : lookupCoreConst cEnv bId with | none => rw [hlb] at hb1; cases hb1 | some _ => rw [hlb] at hb1; exact coreToHwx_synOk_one hd (option_ite_some_none hb1).2 hv
  | some pw =>
    rcases pw with ⟨_, _⟩; rw [hlw] at hb; clear hlw
    cases ha : extractConvAct? act with | none => rw [ha] at hb; cases hb | some _ =>
    rw [ha] at hb; have hv := extractConvAct?_valid ha
    have hb1 := (option_ite_none_some hb).2; clear hb
    cases hcg : checkCoreConvGeom? inDims outDims kh kw sh sw pads groups with | none => rw [hcg] at hb1; cases hb1 | some cg =>
    rcases cg with ⟨_, _, _⟩; rw [hcg] at hb1; clear hcg
    have hb2 := (option_ite_none_some hb1).2; clear hb1
    cases bId? with
    | none => exact coreToHwx_synOk_one hd (option_ite_some_none hb2).2 hv
    | some bId => dsimp only at hb2; cases hlb : lookupCoreConst cEnv bId with | none => rw [hlb] at hb2; cases hb2 | some _ => rw [hlb] at hb2; exact coreToHwx_synOk_one hd (option_ite_some_none (option_ite_none_some hb2).2).2 hv

private theorem synOk_phaseConv {allowLogical : Bool} {env env' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nextSynthId nextSynthId' outId : ValueId}
    {nm : String} {kh kw sh sw : Nat} {pads : Array Nat} {groups hx vy : Nat} {edgePad hasBias : Bool} {act : Conv.ConvActivation}
    {insL : List ValueId} {outTy : TensorType} {cNodes1 : List DagAneNode}
    (h : extractCoreDagNode allowLogical env cEnv aEnv mat nextSynthId
      ⟨nm, .phaseConv kh kw sh sw pads groups hx vy edgePad hasBias act, ⟨insL⟩, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, env', cEnv', aEnv', mat', nextSynthId')) :
    coreToHwx_SynOkPost allowLogical env env' cNodes1 := by
  dsimp -zetaHave only [extractCoreDagNode] at h
  refine coreToHwx_fp16_guard env cEnv mat outId outTy h fun outDims hd h1 => ?_; clear h
  refine coreToHwx_match_conv_ins insL hasBias h1 fun xId wId bId? hb => ?_; clear h1
  cases hlx : lookupLogicalShape env xId with | none => rw [hlx] at hb; cases hb | some px =>
  rcases px with ⟨_, inDims⟩; rw [hlx] at hb; clear hlx
  cases hlw : lookupCoreConst cEnv wId with | none => rw [hlw] at hb; cases hb | some pw =>
  rcases pw with ⟨_, _⟩; rw [hlw] at hb; clear hlw
  cases ha : extractConvAct? act with | none => rw [ha] at hb; cases hb | some _ =>
  rw [ha] at hb; have hv := extractConvAct?_valid ha
  have hb1 := (option_ite_none_some hb).2; clear hb
  cases hcg : checkCorePhaseConvGeom? inDims outDims kh kw sh sw pads groups hx vy with | none => rw [hcg] at hb1; cases hb1 | some cg =>
  rcases cg with ⟨_, _, _⟩; rw [hcg] at hb1; clear hcg
  have hb2 := (option_ite_none_some hb1).2; clear hb1
  cases bId? with
  | none => exact coreToHwx_synOk_one hd (option_ite_some_none hb2).2 hv
  | some bId => dsimp only at hb2; cases hlb : lookupCoreConst cEnv bId with | none => rw [hlb] at hb2; cases hb2 | some _ => rw [hlb] at hb2; exact coreToHwx_synOk_one hd (option_ite_some_none (option_ite_none_some hb2).2).2 hv

private theorem synOk_reduce {allowLogical : Bool} {env env' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nextSynthId nextSynthId' outId : ValueId}
    {nm : String} {op : Pool.ReduceOp} {axes : Array Nat} {keepDims : Bool} {eps : UInt16}
    {insL : List ValueId} {outTy : TensorType} {cNodes1 : List DagAneNode}
    (h : extractCoreDagNode allowLogical env cEnv aEnv mat nextSynthId
      ⟨nm, .reduce op axes keepDims eps, ⟨insL⟩, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, env', cEnv', aEnv', mat', nextSynthId')) :
    coreToHwx_SynOkPost allowLogical env env' cNodes1 := by
  dsimp -zetaHave only [extractCoreDagNode] at h
  refine coreToHwx_fp16_guard env cEnv mat outId outTy h fun outDims hd h1 => ?_; clear h
  have h2 := (option_ite_none_some h1).2; clear h1
  refine coreToHwx_match_single_in env insL h2 fun _ inLog inDims h3 => ?_; clear h2
  cases hax : parseCoreReduceAxesLogical? inLog.length axes with | none => rw [hax] at h3; cases h3 | some pAx =>
  rcases pAx with ⟨_, _, _⟩; rw [hax] at h3; clear hax
  have h5 := (option_ite_none_some (option_ite_none_some h3).2).2; clear h3
  refine coreToHwx_opt_ite_branch h5 (fun h6 => coreToHwx_synOk_one hd (option_ite_some_none h6).2 trivial) fun h6 =>
    coreToHwx_opt_ite_branch (option_ite_some_none h6).2 (fun h7 => ?_) fun h7 => ?_
  · clear h5 h6
    cases op with
    | max | min | sum => exact coreToHwx_synOk_one hd (coreToHwx_opt_ite_prop_some_none h7).2 trivial
    | mean =>
      by_cases hle : inDims.c ≤ 16384 <;> simp only [hle, ↓reduceIte] at h7
      · exact coreToHwx_synOk_one hd (coreToHwx_opt_ite_prop_some_none h7).2 trivial
      · cases h7
    | _ => cases h7
  · have h8 := (coreToHwx_opt_ite_prop_some_none h7).2; clear h5 h6 h7
    cases op with
    | rsqrtMeanSquare | rsqrtSumSquare =>
      have h9 := (option_ite_none_some h8).2; clear h8
      cases hAct : extractNeActOp? (.lut (.rsqrt 0.0)) with | none => rw [hAct] at h9; cases h9 | some _ =>
      rw [hAct] at h9; have hv := extractNeActOp?_valid hAct
      exact coreToHwx_opt_ite_branch h9 (fun h10 => coreToHwx_synOk_three hd h10 trivial trivial hv) (fun h10 => coreToHwx_synOk_four hd h10 trivial trivial rfl hv)
    | sumSquare => exact coreToHwx_synOk_two hd h8 trivial trivial
    | l2 => cases hAct : extractNeActOp? (.lut .sqrt) with | none => rw [hAct] at h8; cases h8 | some _ => rw [hAct] at h8; exact coreToHwx_synOk_three hd h8 trivial trivial (extractNeActOp?_valid hAct)
    | invSum => cases hAct : extractNeActOp? (.lut .inverse) with | none => rw [hAct] at h8; cases h8 | some _ => rw [hAct] at h8; exact coreToHwx_synOk_two hd h8 trivial (extractNeActOp?_valid hAct)
    | _ => cases h8

private theorem extractCoreDagNode_synOk_and_env
    {allowLogical : Bool} {env env' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState}
    {nextSynthId nextSynthId' : ValueId} {nd : IRNode CoreOp} {cNodes1 : List DagAneNode}
    (h : extractCoreDagNode allowLogical env cEnv aEnv mat nextSynthId nd = some (cNodes1, env', cEnv', aEnv', mat', nextSynthId')) :
    coreToHwx_SynOkPost allowLogical env env' cNodes1 := by
  cases nd with | mk _ op ins outs =>
  cases ins with | mk insL =>
  cases outs with | mk outsL =>
  cases outsL with
  | nil => dsimp -zetaHave only [extractCoreDagNode] at h; cases h
  | cons p tl =>
    cases tl with
    | cons _ _ => dsimp -zetaHave only [extractCoreDagNode] at h; cases h
    | nil =>
      cases p with | mk outId outTy =>
      cases op with
      | const p =>
        cases p with
        | quant q =>
          dsimp -zetaHave only [extractCoreDagNode] at h
          have h1 := (option_ite_none_some (option_ite_none_some h).2).2; clear h
          rcases hsh : outTy.shape.toList with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | _⟩⟩⟩⟩ <;>
            (rw [hsh] at h1; try cases h1)
          dsimp only at h1; clear hsh
          cases hw : extractQuantConvWeights? q d0 d1 (d2 * d3) with | none => rw [hw] at h1; cases h1 | some _ => rw [hw] at h1; exact coreToHwx_synOk_const h1
        | fp16 _ | f32 _ =>
          dsimp -zetaHave only [extractCoreDagNode] at h
          have h1 := (option_ite_none_some (option_ite_none_some h).2).2; clear h
          cases hw : constPayloadToF16Words? _ outTy.dtype (shapeProd outTy.shape.toList) with | none => rw [hw] at h1; cases h1 | some _ => rw [hw] at h1; exact coreToHwx_synOk_const h1
      | dequantize _ =>
        dsimp -zetaHave only [extractCoreDagNode] at h
        have h1 := (option_ite_none_some (option_ite_none_some h).2).2; clear h
        refine coreToHwx_match_one_in insL h1 fun qId h2 => ?_; clear h1
        cases hq : lookupCoreQuant mat.qEnv qId with | none => rw [hq] at h2; cases h2 | some ent =>
        rcases ent with ⟨isDeq, _, _⟩
        rw [hq] at h2; clear hq; cases isDeq with | true => cases h2 | false => exact coreToHwx_synOk_const (option_ite_some_none h2).2
      | elemUnary _ => exact synOk_elemUnary h
      | elemBinary _ => exact synOk_elemBinary h
      | lut act =>
        dsimp -zetaHave only [extractCoreDagNode] at h
        refine coreToHwx_fp16_guard env cEnv mat outId outTy h fun outDims hd h1 => ?_; clear h
        refine coreToHwx_match_one_in insL h1 fun inId h2 => ?_; clear h1
        cases hlu : lookupLogicalShape env inId with | none => rw [hlu] at h2; cases h2 | some _ =>
        cases ha : extractNeActOp? act with | none => rw [hlu, ha] at h2; cases h2 | some _ =>
        rw [hlu, ha] at h2; exact coreToHwx_synOk_one hd (option_ite_none_some h2).2 (extractNeActOp?_valid ha)
      | conv _ _ _ _ _ _ _ _ => exact synOk_conv h
      | phaseConv _ _ _ _ _ _ _ _ _ _ _ => exact synOk_phaseConv h
      | pool kind kh kw sh sw pad excl =>
        dsimp -zetaHave only [extractCoreDagNode] at h
        refine coreToHwx_fp16_guard env cEnv mat outId outTy h fun outDims hd h1 => ?_; clear h
        have h2 := (option_ite_none_some h1).2; clear h1
        refine coreToHwx_match_single_in env insL h2 fun _ _ inDims h3 => ?_; clear h2
        have h4 := (option_ite_none_some h3).2; clear h3; dsimp only at h4
        cases hrb : Vane.Pool.resolvePoolBackend { target := .h16, op := kind, dims := inDims, kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl } with
        | error _ => rw [hrb] at h4; cases h4
        | ok res => rcases res with ⟨backend, _⟩; rw [hrb] at h4; clear hrb; have h5 := (option_ite_some_none h4).2; clear h4; cases backend <;> exact coreToHwx_synOk_one hd (option_ite_some_none h5).2 trivial
      | reduce _ _ _ _ => exact synOk_reduce h
      | slice beg en st =>
        dsimp -zetaHave only [extractCoreDagNode] at h
        refine coreToHwx_fp16_guard env cEnv mat outId outTy h fun outDims hd h1 => ?_; clear h
        refine coreToHwx_match_single_in env insL h1 fun _ inLog _ h2 => ?_; clear h1
        exact coreToHwx_slice_shape_elim inLog outTy.shape.toList beg.toList en.toList st.toList h2
          (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h3 => coreToHwx_opt_ite_branch (option_ite_some_none h3).2 (coreToHwx_synOk_nil hd) fun h4 => coreToHwx_opt_ite_branch h4 (fun h5 => coreToHwx_synOk_one hd h5 trivial) fun h5 => coreToHwx_synOk_one hd h5 trivial)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ h3 => coreToHwx_opt_ite_branch (option_ite_some_none h3).2 (coreToHwx_synOk_nil hd) fun h4 => coreToHwx_opt_ite_branch h4 (fun h5 => coreToHwx_synOk_one hd h5 trivial) fun h5 => coreToHwx_opt_ite_branch h5 (fun h6 => coreToHwx_synOk_one hd h6 trivial) fun h6 => coreToHwx_synOk_one hd (option_ite_some_none h6).2 trivial)
          (fun _ _ _ _ _ h3 => coreToHwx_opt_ite_branch (option_ite_some_none h3).2 (coreToHwx_synOk_nil hd) fun h4 => coreToHwx_opt_ite_branch h4 (fun h5 => coreToHwx_synOk_one hd h5 trivial) fun h5 => coreToHwx_synOk_one hd h5 trivial)
      | concat _ =>
        dsimp -zetaHave only [extractCoreDagNode] at h
        refine coreToHwx_fp16_guard env cEnv mat outId outTy h fun outDims hd h1 => ?_; clear h
        have h2 := (coreToHwx_opt_ite_prop_none_some h1).2; clear h1
        cases hlp : resolveCoreConcatInputs allowLogical env cEnv aEnv mat nextSynthId insL with | none => rw [hlp] at h2; cases h2 | some _ =>
        rw [hlp] at h2; clear hlp
        exact coreToHwx_concat_shape_elim outTy.shape.toList h2
          (fun _ _ _ h4 => coreToHwx_opt_ite_branch (option_ite_none_some h4).2 (fun h5 => coreToHwx_synOk_one hd (option_ite_some_none h5).2 trivial) fun h5 => coreToHwx_synOk_one hd (option_ite_some_none (option_ite_some_none h5).2).2 trivial)
          (fun _ _ _ h4 => coreToHwx_opt_ite_branch h4 (fun h5 => coreToHwx_synOk_one hd h5 trivial) fun h5 => coreToHwx_synOk_one hd (option_ite_some_none h5).2 trivial) (fun _ h4 => coreToHwx_synOk_one hd (option_ite_some_none h4).2 trivial)
      | reshape _ =>
        dsimp -zetaHave only [extractCoreDagNode] at h
        refine coreToHwx_fp16_guard env cEnv mat outId outTy h fun outDims hd h1 => ?_; clear h
        refine coreToHwx_match_single_in env insL h1 fun _ _ _ h2 => ?_; clear h1
        exact coreToHwx_opt_ite_branch (option_ite_some_none h2).2 (coreToHwx_synOk_nil hd) fun h3 => coreToHwx_synOk_one hd h3 trivial
      | transpose _ =>
        dsimp -zetaHave only [extractCoreDagNode] at h
        refine coreToHwx_fp16_guard env cEnv mat outId outTy h fun outDims hd h1 => ?_; clear h
        refine coreToHwx_match_single_in env insL h1 fun _ inLog _ h2 => ?_; clear h1
        exact coreToHwx_transpose_shape_elim inLog outTy.shape.toList h2
          (fun _ _ h3 => coreToHwx_synOk_nil hd (option_ite_some_none h3).2)
          (fun _ _ _ _ _ _ h3 => coreToHwx_opt_ite_branch h3 (coreToHwx_synOk_nil hd) fun h4 => coreToHwx_opt_ite_branch (option_ite_some_none h4).2 (fun h5 => coreToHwx_synOk_one hd (option_ite_some_none h5).2 trivial) fun h5 => coreToHwx_synOk_three hd (option_ite_some_none h5).2 trivial trivial trivial)
          (fun _ _ _ _ _ _ h3 => coreToHwx_opt_ite_branch (option_ite_some_none h3).2 (coreToHwx_synOk_nil hd) fun h4 => coreToHwx_synOk_one hd h4 trivial)
      | matmul trA trB scaleBits =>
        dsimp -zetaHave only [extractCoreDagNode] at h
        refine coreToHwx_fp16_guard env cEnv mat outId outTy h fun outDims hd h1 => ?_; clear h
        refine coreToHwx_match_two_ins insL h1 fun aId bId h2 => ?_; clear h1
        cases hla : lookupLogicalShape env aId with | none => rw [hla] at h2; cases h2 | some pa =>
        cases hlb : lookupLogicalShape env bId with | none => rw [hla, hlb] at h2; cases h2 | some pb =>
        rcases pa with ⟨aLog, aDims⟩; rcases pb with ⟨bLog, bDims⟩
        rw [hla, hlb] at h2; dsimp only at h2; clear hla hlb
        cases hpm : parseCoreMatmulModeLogical? trA trB scaleBits aLog bLog outTy.shape.toList aDims bDims outDims with
        | none => rw [hpm] at h2; cases h2 | some _ => rw [hpm] at h2; exact coreToHwx_synOk_done hd h2 (coreToHwx_buildCoreMatmulDagNodes_synOk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

theorem coreToHwx_extractCoreDagNodes_synOk :
    ∀ {allowLogical : Bool} {env envFinal : CoreShapeEnv} {cEnv cEnvFinal : CoreConstEnv}
      {aEnv aEnvFinal : CoreAliasEnv} {mat matFinal : CoreMatState}
      {nextSynthId nextSynthIdFinal : ValueId} {rawNodes : List (IRNode CoreOp)}
      {cNodes : List DagAneNode},
      extractCoreDagNodes allowLogical env cEnv aEnv mat nextSynthId rawNodes =
        some (cNodes, envFinal, cEnvFinal, aEnvFinal, matFinal, nextSynthIdFinal) →
      ∀ cn ∈ cNodes, coreToHwx_CoreNodeSynOk cNodes cn := by
  intro allowLogical env envFinal cEnv cEnvFinal aEnv aEnvFinal mat matFinal nextSynthId nextSynthIdFinal rawNodes
  induction rawNodes generalizing env cEnv aEnv mat nextSynthId with
  | nil => intro _ h _ hm; cases h; cases hm
  | cons nd rest ih =>
    intro _ h; dsimp only [extractCoreDagNodes] at h
    cases h1 : extractCoreDagNode allowLogical env cEnv aEnv mat nextSynthId nd with
    | none => rw [h1] at h; cases h
    | some s1 =>
      rcases s1 with ⟨c1, e1, ce1, ae1, m1, n1⟩; rw [h1] at h; dsimp only at h
      cases h2 : extractCoreDagNodes allowLogical e1 ce1 ae1 m1 n1 rest with
      | none => rw [h2] at h; cases h
      | some s2 =>
        rcases s2 with ⟨c2, eF, ceF, aeF, mF, nF⟩; rw [h2] at h; cases h
        intro cn hcn
        rcases List.mem_append.mp hcn with h1m | h2m
        · exact coreToHwx_coreNodeSynOk_mono (fun _ => List.mem_append_left _) ((extractCoreDagNode_synOk_and_env h1).1 cn h1m)
        · exact coreToHwx_coreNodeSynOk_mono (fun _ => List.mem_append_right _) (ih h2 cn h2m)

private theorem tensorValNormed_of_logical {d : TensorDims} {t : TensorVal UInt16}
    (hsh : logicalToDims? t.shape = some d)
    (hPix : ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w),
      neNorm (tensorValToTensorLogical d t hsh ch r col) = tensorValToTensorLogical d t hsh ch r col) :
    ∀ idx : Fin (shapeProd t.shape), neNorm (t.data idx) = t.data idx := by
  intro idx
  have hIdxLt : idx.val < d.c * (d.h * d.w) :=
    Nat.lt_of_lt_of_eq idx.isLt (shapeProd_of_logicalToDims hsh)
  have ⟨hCPos, hHPos, hWPos⟩ := logicalToDims_pos hsh
  have hHwPos : 0 < d.h * d.w := Nat.mul_pos hHPos hWPos
  let ch : Fin d.c := ⟨idx.val / (d.h * d.w), Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
  let r : Fin d.h := ⟨(idx.val % (d.h * d.w)) / d.w,
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (Nat.mod_lt _ hHwPos) (Nat.mul_comm d.h d.w))⟩
  let col : Fin d.w := ⟨(idx.val % (d.h * d.w)) % d.w, Nat.mod_lt _ hWPos⟩
  have hP := hPix ch r col
  dsimp only [tensorValToTensorLogical] at hP
  have hFinEq : (⟨flatIdx4D d ch.val r.val col.val, flatIdx4D_lt_of_logicalToDims hsh ch r col⟩ : Fin (shapeProd t.shape)) = idx :=
    Fin.ext (flatIdx4D_recomb d ⟨hCPos, hHPos, hWPos⟩ hIdxLt)
  rwa [hFinEq] at hP

private theorem envValNormed_of_sat {cEnv : Env UInt16} {v : ValueId} {d : TensorDims} {tyVal : TensorVal UInt16}
    (hy : logicalToDims? tyVal.shape = some d) (hTy : cEnv v = some tyVal)
    (hPix : ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w),
      neNorm (tensorValToTensorLogical d tyVal hy ch r col) = tensorValToTensorLogical d tyVal hy ch r col) :
    coreToHwx_EnvValNormed cEnv v := by
  intro t ht; cases Option.some.inj (ht.symm.trans hTy)
  exact tensorValNormed_of_logical hy hPix

private theorem envValNormed_extend {cEnv : Env UInt16} {normed : List ValueId} {v : ValueId}
    (hNormed : ∀ w ∈ normed, coreToHwx_EnvValNormed cEnv w) (hV : coreToHwx_EnvValNormed cEnv v) :
    ∀ w ∈ v :: normed, coreToHwx_EnvValNormed cEnv w := fun w hw => by
  rcases List.mem_cons.mp hw with rfl | hw'
  · exact hV
  · exact hNormed w hw'

private theorem envValNormed_cond_extend {cEnv : Env UInt16} {normed : List ValueId} {v : ValueId} {b : Bool}
    (hNormed : ∀ w ∈ normed, coreToHwx_EnvValNormed cEnv w) (hV : b = true → coreToHwx_EnvValNormed cEnv v) :
    ∀ w ∈ (if b then v :: normed else normed), coreToHwx_EnvValNormed cEnv w := by
  cases b with
  | false => exact hNormed
  | true => exact envValNormed_extend hNormed (hV rfl)

private theorem neNorm_evalConcatPixel {hOut wOut : Nat} :
    ∀ {ts : List ((d : TensorDims) × Tensor UInt16 d)},
      (∀ elem ∈ ts, ∀ ch r col, neNorm (elem.2 ch r col) = elem.2 ch r col) →
      ∀ ch (r : Fin hOut) (col : Fin wOut),
        neNorm (evalConcatPixel hOut wOut ts ch r col) = evalConcatPixel hOut wOut ts ch r col := by
  intro ts; induction ts with
  | nil => intro _ _ _ _; dsimp only [evalConcatPixel]; rfl
  | cons elem _ ih =>
    rcases elem with ⟨d0, t0⟩; intro hAll ch r col
    dsimp only [evalConcatPixel]
    by_cases hc : ch < d0.c ∧ d0.h = hOut ∧ d0.w = wOut
    · rw [dite_eq_left_of_eq_true (eq_true hc)]; exact hAll _ (List.mem_cons_self ..) _ _ _
    · rw [dite_eq_right_of_eq_false (eq_false hc)]
      exact ih (fun e he => hAll e (List.mem_cons_of_mem _ he)) _ _ _

private theorem neNorm_evalHwConcatPixel {axis : Nat} {outDims : TensorDims} :
    ∀ {ts : List ((d : TensorDims) × Tensor UInt16 d)},
      (∀ elem ∈ ts, ∀ ch r col, neNorm (elem.2 ch r col) = elem.2 ch r col) →
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) (coord : Nat),
        neNorm (evalHwConcatPixel axis outDims ts ch r col coord) = evalHwConcatPixel axis outDims ts ch r col coord := by
  intro ts; induction ts with
  | nil => intro _ _ _ _ _; dsimp only [evalHwConcatPixel]; rfl
  | cons elem _ ih =>
    rcases elem with ⟨d0, t0⟩; intro hAll ch r col coord
    dsimp only [evalHwConcatPixel]
    by_cases hAx : axis = 2
    · rw [ite_eq_left_of_eq_true (h := eq_true hAx)]
      by_cases hc : coord < d0.h ∧ d0.c = outDims.c ∧ d0.w = outDims.w
      · rw [dite_eq_left_of_eq_true (eq_true hc)]; exact hAll _ (List.mem_cons_self ..) _ _ _
      · rw [dite_eq_right_of_eq_false (eq_false hc)]
        exact ih (fun e he => hAll e (List.mem_cons_of_mem _ he)) ch r col _
    · rw [ite_eq_right_of_eq_false (h := eq_false hAx)]
      by_cases hc : coord < d0.w ∧ d0.c = outDims.c ∧ d0.h = outDims.h
      · rw [dite_eq_left_of_eq_true (eq_true hc)]; exact hAll _ (List.mem_cons_self ..) _ _ _
      · rw [dite_eq_right_of_eq_false (eq_false hc)]
        exact ih (fun e he => hAll e (List.mem_cons_of_mem _ he)) ch r col _

private theorem neNorm_evalMatmulJoinPixel {heads n : Nat} :
    ∀ {ts : List ((mi : Nat) × Tensor UInt16 { c := heads * mi, h := 1, w := n })},
      (∀ elem ∈ ts, ∀ ch r col, neNorm (elem.2 ch r col) = elem.2 ch r col) →
      ∀ bi row (ni : Fin n),
        neNorm (evalMatmulJoinPixel heads n ts bi row ni) = evalMatmulJoinPixel heads n ts bi row ni := by
  intro ts; induction ts with
  | nil => intro _ _ _ _; dsimp only [evalMatmulJoinPixel]; rfl
  | cons elem _ ih =>
    rcases elem with ⟨mi, t0⟩; intro hAll bi row ni
    dsimp only [evalMatmulJoinPixel]
    by_cases hc : row < mi ∧ bi < heads
    · rw [dite_eq_left_of_eq_true (eq_true hc)]; exact hAll _ (List.mem_cons_self ..) _ _ _
    · rw [dite_eq_right_of_eq_false (eq_false hc)]
      exact ih (fun e he => hAll e (List.mem_cons_of_mem _ he)) bi _ ni

private theorem coreConcatInputs_normed {cEnv : Env UInt16} :
    ∀ {vs : List ValueId} {ds : List TensorDims} {ts : List ((d : TensorDims) × Tensor UInt16 d)},
      CoreConcatInputs cEnv vs ds ts →
      (∀ v ∈ vs, coreToHwx_EnvValNormed cEnv v) →
      ∀ elem ∈ ts, ∀ ch r col, neNorm (elem.2 ch r col) = elem.2 ch r col := by
  intro vs; induction vs with
  | nil =>
    intro ds ts h _ _ hm
    cases ds with | cons _ _ => exact False.elim h | nil =>
    cases ts with | cons _ _ => exact False.elim h | nil => cases hm
  | cons v _ ih =>
    intro ds ts h hNorm elem hmem
    cases ds with | nil => exact False.elim h | cons _ _ =>
    cases ts with | nil => exact False.elim h | cons _ _ =>
    rcases h with ⟨_, ⟨tVal, _, hEnv, hEq⟩, hRest⟩
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · intro ch r col; rw [hEq ch r col]; exact hNorm v (List.mem_cons_self ..) tVal hEnv _
    · exact ih hRest (fun w hw => hNorm w (List.mem_cons_of_mem _ hw)) elem hmem'

private theorem coreMatmulJoinInputs_normed {cEnv : Env UInt16} {heads n : Nat} :
    ∀ {vs : List ValueId} {ms : List Nat}
      {ts : List ((mi : Nat) × Tensor UInt16 { c := heads * mi, h := 1, w := n })},
      CoreMatmulJoinInputs cEnv heads n vs ms ts →
      (∀ v ∈ vs, coreToHwx_EnvValNormed cEnv v) →
      ∀ elem ∈ ts, ∀ ch r col, neNorm (elem.2 ch r col) = elem.2 ch r col := by
  intro vs; induction vs with
  | nil =>
    intro ms ts h _ _ hm
    cases ms with | cons _ _ => exact False.elim h | nil =>
    cases ts with | cons _ _ => exact False.elim h | nil => cases hm
  | cons v _ ih =>
    intro ms ts h hNorm elem hmem
    cases ms with | nil => exact False.elim h | cons _ _ =>
    cases ts with | nil => exact False.elim h | cons _ _ =>
    rcases h with ⟨_, ⟨tVal, _, hEnv, hEq⟩, hRest⟩
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · intro ch r col; rw [hEq ch r col]; exact hNorm v (List.mem_cons_self ..) tVal hEnv _
    · exact ih hRest (fun w hw => hNorm w (List.mem_cons_of_mem _ hw)) elem hmem'

private theorem coreNode_normed_step
    {cEnvExt : Env UInt16} {allNodes rest : List DagAneNode} {normed : List ValueId} {nd : DagAneNode}
    (hAllSat : ∀ cn ∈ allNodes, CoreNodeSatisfied cEnvExt cn)
    (hSatNd : CoreNodeSatisfied cEnvExt nd) (hSynNd : coreToHwx_CoreNodeSynOk allNodes nd)
    (hNormOk : dagNodesNormOk normed (nd :: rest) = true) (hNormed : ∀ v ∈ normed, coreToHwx_EnvValNormed cEnvExt v) :
    ∃ normed', dagNodesNormOk normed' rest = true ∧ (∀ v ∈ normed', coreToHwx_EnvValNormed cEnvExt v) ∧ coreToHwx_TransposeOutNormed cEnvExt nd := by
  cases nd with
  | unary _ _ _ _ => rcases hSatNd with ⟨_, _, _, hy, _, hTy, hPix⟩; exact ⟨_, hNormOk, envValNormed_extend hNormed (envValNormed_of_sat hy hTy fun _ _ _ => by rw [hPix]; exact neNorm_evalDagUnaryOp hSynNd _), trivial⟩
  | binary _ _ _ _ _ _ _ _ => rcases hSatNd with ⟨_, _, _, _, _, _, hy, _, _, _, _, hTy, hPix⟩; exact ⟨_, hNormOk, envValNormed_extend hNormed (envValNormed_of_sat hy hTy fun _ _ _ => by rw [hPix]; exact neNorm_peF16Binary _ _ _), trivial⟩
  | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    rcases hSatNd with ⟨_, _, _, _, _, hy, _, hTy, hPix⟩; exact ⟨_, hNormOk, envValNormed_extend hNormed (envValNormed_of_sat hy hTy fun _ _ _ => by rw [hPix]; exact neNorm_convActDesc hSynNd (neNorm_q15ToFp16 _)), trivial⟩
  | neConvQuant _ _ _ _ _ _ _ _ _ _ _ => rcases hSatNd with ⟨_, _, _, hy, _, hTy, hEvQ⟩; exact ⟨_, hNormOk, envValNormed_extend hNormed (envValNormed_of_sat hy hTy fun ch r col => neNorm_evalNeConvQuantTensor hSynNd hEvQ ch r col), trivial⟩
  | pePool _ _ _ _ _ _ _ _ _ _ _ => rcases hSatNd with ⟨_, _, _, hy, _, hTy, hPix⟩; exact ⟨_, hNormOk, envValNormed_extend hNormed (envValNormed_of_sat hy hTy fun _ _ _ => by rw [hPix]; exact neNorm_evalPePoolPixel ..), trivial⟩
  | nePool _ _ _ _ _ _ _ _ _ _ _ => rcases hSatNd with ⟨_, _, _, hy, _, hTy, hPix⟩; exact ⟨_, hNormOk, envValNormed_extend hNormed (envValNormed_of_sat hy hTy fun _ _ _ => by rw [hPix]; exact neNorm_evalNePoolPixel ..), trivial⟩
  | peReduce _ _ _ _ _ _ _ => rcases hSatNd with ⟨_, _, _, hy, _, hTy, hPix⟩; exact ⟨_, hNormOk, envValNormed_extend hNormed (envValNormed_of_sat hy hTy fun _ _ _ => by rw [hPix]; exact neNorm_evalPeReduceCell ..), trivial⟩
  | neChannelReduce _ _ _ _ _ => rcases hSatNd with ⟨_, _, _, hy, _, hTy, hPix⟩; exact ⟨_, hNormOk, envValNormed_extend hNormed (envValNormed_of_sat hy hTy fun _ _ _ => by rw [hPix]; exact neNorm_evalNeChannelReducePixel ..), trivial⟩
  | cSlice cIn _ _ _ _ =>
    dsimp only [dagNodesNormOk] at hNormOk; rcases hSatNd with ⟨_, _, _, txVal, _, _, hy, hTx, hTy, hPix⟩
    exact ⟨_, hNormOk, envValNormed_cond_extend hNormed fun hc => envValNormed_of_sat hy hTy fun _ _ _ => by rw [hPix]; exact hNormed cIn (List.contains_iff_mem.mp hc) txVal hTx _, trivial⟩
  | cConcat cInIds _ _ _ =>
    dsimp only [dagNodesNormOk] at hNormOk; rcases hSatNd with ⟨_, hy, _, hTy, hCci, hPix⟩
    exact ⟨_, hNormOk, envValNormed_cond_extend hNormed fun hc => envValNormed_of_sat hy hTy fun _ _ _ => by
      rw [hPix]; exact neNorm_evalConcatPixel (coreConcatInputs_normed hCci fun v hv => hNormed v (List.contains_iff_mem.mp (List.all_eq_true.mp hc v hv))) _ _ _, trivial⟩
  | slice4D cIn _ _ _ _ _ _ _ _ =>
    dsimp only [dagNodesNormOk] at hNormOk; simp only [Bool.and_eq_true] at hNormOk; rcases hSatNd with ⟨_, _, _, txVal, _, _, hy, hTx, hTy, hPix⟩
    exact ⟨_, hNormOk.2, envValNormed_extend hNormed (envValNormed_of_sat hy hTy fun _ _ _ => by rw [hPix]; exact hNormed cIn (List.contains_iff_mem.mp hNormOk.1) txVal hTx _), trivial⟩
  | hwConcat cInIds _ _ _ _ =>
    dsimp only [dagNodesNormOk] at hNormOk; simp only [Bool.and_eq_true] at hNormOk; rcases hSatNd with ⟨_, hy, _, hTy, hCci, hPix⟩
    exact ⟨_, hNormOk.2, envValNormed_extend hNormed (envValNormed_of_sat hy hTy fun _ _ _ => by
      rw [hPix]; exact neNorm_evalHwConcatPixel (coreConcatInputs_normed hCci fun v hv => hNormed v (List.contains_iff_mem.mp (List.all_eq_true.mp hNormOk.1 v hv))) _ _ _ _), trivial⟩
  | reshape cIn cOut inD outD applyNorm =>
    cases applyNorm with
    | true => rcases hSatNd with ⟨_, _, _, _, _, hy, _, hTy, hPix⟩
              exact ⟨_, hNormOk, envValNormed_extend hNormed (envValNormed_of_sat hy hTy fun ch r col => by have hP := hPix ch r col; simp only [↓reduceIte] at hP; rw [hP]; exact neNorm_neNorm _), trivial⟩
    | false =>
      have hOutOf : normed.contains cIn = true → coreToHwx_EnvValNormed cEnvExt cOut := fun hc => by
        rcases hSatNd with ⟨_, _, txVal, _, _, hy, hTx, hTy, hPix⟩
        exact envValNormed_of_sat hy hTy fun ch r col => by have hP := hPix ch r col; simp only [Bool.false_eq_true, ↓reduceIte] at hP; rw [hP]; exact hNormed cIn (List.contains_iff_mem.mp hc) txVal hTx _
      dsimp only [dagNodesNormOk] at hNormOk
      cases hId : (inD == outD) with
      | true => rw [hId] at hNormOk; exact ⟨_, hNormOk, envValNormed_cond_extend hNormed hOutOf, trivial⟩
      | false => rw [hId] at hNormOk; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hNormOk; exact ⟨_, hNormOk.2, envValNormed_extend hNormed (hOutOf hNormOk.1), trivial⟩
  | transpose cIn cOut inD _ perm =>
    have hOutOf : normed.contains cIn = true → coreToHwx_EnvValNormed cEnvExt cOut := fun hc => by
      rcases hSatNd with ⟨txVal, _, _, hy, hTx, hTy, hPix⟩
      exact envValNormed_of_sat hy hTy fun ch r col => by
        rw [hPix]
        by_cases hb : transposeReadCoord perm ch.val r.val col.val 1 < inD.c ∧ transposeReadCoord perm ch.val r.val col.val 2 < inD.h ∧ transposeReadCoord perm ch.val r.val col.val 3 < inD.w
        · rw [dite_eq_left_of_eq_true (eq_true hb)]; exact hNormed cIn (List.contains_iff_mem.mp hc) txVal hTx _
        · rw [dite_eq_right_of_eq_false (eq_false hb)]; rfl
    dsimp only [dagNodesNormOk] at hNormOk
    cases hId : (perm == #[0, 1, 2, 3]) with
    | true => rw [hId] at hNormOk; exact ⟨_, hNormOk, envValNormed_cond_extend hNormed hOutOf, fun hne => absurd (beq_iff_eq.mp hId) hne⟩
    | false => rw [hId] at hNormOk; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hNormOk; exact ⟨_, hNormOk.2, envValNormed_extend hNormed (hOutOf hNormOk.1), fun _ => hOutOf hNormOk.1⟩
  | matmulTr _ cOut heads rows cols => rcases hSatNd with ⟨_, _, _, _, hy, _, hTy, hPix⟩; exact ⟨_, hNormOk, envValNormed_extend hNormed (@envValNormed_of_sat cEnvExt cOut { c := heads * cols, h := 1, w := rows } _ hy hTy fun _ _ _ => by rw [hPix]; exact neNorm_neNorm _), trivial⟩
  | neMatmul _ _ cOut heads m _ n _ _ _ => rcases hSatNd with ⟨_, _, _, _, _, _, hy, _, _, hTy, hPix⟩; exact ⟨_, hNormOk, envValNormed_extend hNormed (@envValNormed_of_sat cEnvExt cOut { c := heads * m, h := 1, w := n } _ hy hTy fun _ _ _ => by rw [hPix]; exact neNorm_evalNeMatmulCell ..), trivial⟩
  | matmulJoin cIns cOut heads totalM n _ =>
    have hInN : ∀ v ∈ cIns, coreToHwx_EnvValNormed cEnvExt v := fun v hv => by
      obtain ⟨_, _, hh, mm, _, nn, _, _, _, hmem⟩ := hSynNd v hv; rcases hAllSat _ hmem with ⟨_, _, _, _, _, _, hy, _, _, hTy, hPix⟩
      exact @envValNormed_of_sat cEnvExt v { c := hh * mm, h := 1, w := nn } _ hy hTy fun _ _ _ => by rw [hPix]; exact neNorm_evalNeMatmulCell ..
    rcases hSatNd with ⟨_, _, hy, _, hTy, hCmi, hPix⟩
    exact ⟨_, hNormOk, envValNormed_extend hNormed (@envValNormed_of_sat cEnvExt cOut { c := heads * totalM, h := 1, w := n } _ hy hTy fun _ _ _ => by rw [hPix]; exact neNorm_evalMatmulJoinPixel (coreMatmulJoinInputs_normed hCmi hInN) _ _ _), trivial⟩
  | constAnchor _ cOut _ => rcases hSatNd with ⟨_, _, _, _, _, _, hy, _, hTy, hPix⟩; exact ⟨_, hNormOk, envValNormed_extend hNormed (@envValNormed_of_sat cEnvExt cOut { c := 1, h := 1, w := 1 } _ hy hTy fun _ _ _ => by rw [hPix]; exact neNorm_neNorm _), trivial⟩

theorem coreToHwx_coreNodes_normed_of_dagNodesNormOk
    {cEnvExt : Env UInt16} {allNodes : List DagAneNode}
    (hAllSat : ∀ cn ∈ allNodes, CoreNodeSatisfied cEnvExt cn)
    (hAllSyn : ∀ cn ∈ allNodes, coreToHwx_CoreNodeSynOk allNodes cn) :
    ∀ {normed : List ValueId} {rest : List DagAneNode},
      dagNodesNormOk normed rest = true →
      (∀ cn ∈ rest, cn ∈ allNodes) →
      (∀ v ∈ normed, coreToHwx_EnvValNormed cEnvExt v) →
      ∀ cn ∈ rest, coreToHwx_TransposeOutNormed cEnvExt cn := by
  intro normed rest; induction rest generalizing normed with
  | nil => intro _ _ _ _ h; cases h
  | cons nd rest ih =>
    intro hNormOk hSub hNormed
    have hMemNd : nd ∈ allNodes := hSub nd (List.mem_cons_self ..)
    obtain ⟨normed', hNormRest, hNormed', hNdRes⟩ :=
      coreNode_normed_step hAllSat (hAllSat nd hMemNd) (hAllSyn nd hMemNd) hNormOk hNormed
    have ih' := ih hNormRest (fun cn hcn => hSub cn (List.mem_cons_of_mem _ hcn)) hNormed'
    intro cn hcn; rcases List.mem_cons.mp hcn with rfl | hrest
    · exact hNdRes
    · exact ih' cn hrest

theorem coreToHwx_dagNodesNormOk_of_dagNormFreeAux_append
    {outIds : List ValueId} {tail : List DagAneNode} :
    ∀ {normed : List ValueId} {nodes : List DagAneNode},
      dagNormFreeAux normed outIds (nodes ++ tail) = true →
      dagNodesNormOk normed nodes = true := by
  intro normed nodes; induction nodes generalizing normed with
  | nil => intro _; rfl
  | cons nd _ ih =>
    intro h; simp only [List.cons_append] at h
    cases nd with
    | reshape _ _ inD outD applyNorm =>
      cases applyNorm with
      | true => exact ih h
      | false =>
        dsimp only [dagNormFreeAux] at h; dsimp only [dagNodesNormOk]
        cases hId : (inD == outD) with
        | true => rw [hId] at h; exact ih h
        | false =>
          rw [hId] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h ⊢
          exact ⟨h.1, ih h.2⟩
    | transpose _ _ _ _ perm =>
      dsimp only [dagNormFreeAux] at h; dsimp only [dagNodesNormOk]
      cases hId : (perm == #[0, 1, 2, 3]) with
      | true => rw [hId] at h; exact ih h
      | false =>
        rw [hId] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, ih h.2⟩
    | cSlice _ _ _ _ _ | cConcat _ _ _ _ =>
      dsimp only [dagNormFreeAux] at h; dsimp only [dagNodesNormOk]
      simp only [Bool.and_eq_true] at h; rw [h.1]; exact ih h.2
    | slice4D _ _ _ _ _ _ _ _ _ | hwConcat _ _ _ _ _ =>
      dsimp only [dagNormFreeAux] at h; dsimp only [dagNodesNormOk]
      simp only [Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih h.2⟩
    | _ => exact ih h

private theorem dagNodesNormOk_mono :
    ∀ {n1 n2 : List ValueId} {nodes : List DagAneNode},
      (∀ v, n1.contains v = true → n2.contains v = true) →
      dagNodesNormOk n1 nodes = true →
      dagNodesNormOk n2 nodes = true := by
  intro n1 n2 nodes; induction nodes generalizing n1 n2 with
  | nil => intro _ _; rfl
  | cons nd _ ih =>
    intro hSub h
    have hSubCons : ∀ (id : ValueId) v, (id :: n1).contains v = true → (id :: n2).contains v = true := fun id v hv => by
      simp only [List.contains_cons, Bool.or_eq_true] at hv ⊢
      exact hv.elim Or.inl (fun h' => Or.inr (hSub v h'))
    have hAllSub : ∀ (vs : List ValueId), vs.all (n1.contains ·) = true → vs.all (n2.contains ·) = true := fun vs hv =>
      List.all_eq_true.mpr (fun v hm => hSub v (List.all_eq_true.mp hv v hm))
    have hCondMono : ∀ (outId : ValueId) (b1 b2 : Bool), (b1 = true → b2 = true) →
        dagNodesNormOk (if b1 then outId :: n1 else n1) _ = true →
        dagNodesNormOk (if b2 then outId :: n2 else n2) _ = true := fun outId b1 b2 hb hm => by
      cases b1 with
      | true => rw [hb rfl]; exact ih (hSubCons outId) hm
      | false =>
        cases b2 with
        | true => simp only [↓reduceIte]; exact ih (fun v hv => by simp only [List.contains_cons, Bool.or_eq_true]; exact Or.inr (hSub v hv)) hm
        | false => exact ih hSub hm
    cases nd with
    | reshape inId outId inD outD applyNorm =>
      dsimp only [dagNodesNormOk] at h ⊢
      cases applyNorm with
      | true => exact ih (hSubCons outId) h
      | false =>
        cases hId : (inD == outD) with
        | true => simp only [hId, ↓reduceIte] at h ⊢; exact hCondMono outId _ _ (hSub inId) h
        | false => simp only [hId, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h ⊢; exact ⟨hSub inId h.1, ih (hSubCons outId) h.2⟩
    | transpose inId outId _ _ perm =>
      dsimp only [dagNodesNormOk] at h ⊢
      cases hId : (perm == #[0, 1, 2, 3]) with
      | true => simp only [hId, ↓reduceIte] at h ⊢; exact hCondMono outId _ _ (hSub inId) h
      | false => simp only [hId, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h ⊢; exact ⟨hSub inId h.1, ih (hSubCons outId) h.2⟩
    | cSlice inId outId _ _ _ =>
      dsimp only [dagNodesNormOk] at h ⊢; exact hCondMono outId _ _ (hSub inId) h
    | cConcat inIds outId _ _ =>
      dsimp only [dagNodesNormOk] at h ⊢; exact hCondMono outId _ _ (hAllSub inIds) h
    | slice4D inId outId _ _ _ _ _ _ _ =>
      dsimp only [dagNodesNormOk] at h ⊢; simp only [Bool.and_eq_true] at h ⊢
      exact ⟨hSub inId h.1, ih (hSubCons outId) h.2⟩
    | hwConcat inIds outId _ _ _ =>
      dsimp only [dagNodesNormOk] at h ⊢; simp only [Bool.and_eq_true] at h ⊢
      exact ⟨hAllSub inIds h.1, ih (hSubCons outId) h.2⟩
    | _ => exact ih (hSubCons _) h

theorem coreToHwx_isOversizedTranspose_ne_id {inDims : TensorDims} {perm : Array Nat}
    (h : isOversizedTranspose inDims perm = true) : perm ≠ #[0, 1, 2, 3] := by
  intro heq; subst heq; unfold isOversizedTranspose at h; dsimp only at h
  cases hp : planTransposeViewCopy { n := 1, c := inDims.c, h := inDims.h, w := inDims.w } #[0, 1, 2, 3] with
  | none => rw [hp] at h; cases h
  | some p =>
    cases p with | mk y cp =>
    rw [hp] at h
    unfold planTransposeViewCopy at hp; dsimp only at hp
    have hp := (option_ite_none_some hp).2
    have hp := (option_ite_none_some hp).2
    have h3 : ((#[0, 1, 2, 3] : Array Nat)[3]! == 3) = true := rfl
    simp only [h3, Bool.true_or, ↓reduceIte] at hp; cases hp; cases h

theorem coreToHwx_resolveCoreOutputs_satisfies
    {synthBase : ValueId} {env0 sEnvFinal : CoreShapeEnv}
    {aEnv : CoreAliasEnv} {cNodes : List DagAneNode} {cEnvFinal : Env UInt16}
    (hShapeLt : ∀ p ∈ sEnvFinal, p.1 < synthBase)
    (hTyped : CoreEnvTyped sEnvFinal cEnvFinal)
    (hAlias : CoreAliasEnvValid sEnvFinal aEnv cEnvFinal)
    (hOversizedN : ∀ rOut, rOut < synthBase → isOversizedTransposeProducer cNodes rOut = true →
      coreToHwx_EnvValNormed cEnvFinal rOut) :
    ∀ {nextId nextIdFinal : ValueId} {rawOuts : List ValueId}
      {copyNodes : List DagAneNode} {outs : List DagAneOutput} {cEnvExt : Env UInt16},
      synthBase ≤ nextId →
      (∀ v < synthBase, cEnvExt v = cEnvFinal v) →
      resolveCoreOutputs env0 sEnvFinal aEnv cNodes nextId rawOuts = some (copyNodes, outs, nextIdFinal) →
      ∃ cEnvExtOut : Env UInt16,
        nextId ≤ nextIdFinal ∧
        (∀ v < nextId, cEnvExtOut v = cEnvExt v) ∧
        (∀ cn ∈ copyNodes, CoreNodeSatisfied cEnvExtOut cn) ∧
        outs.length = rawOuts.length ∧
        ∀ (k : Nat) (hk1 : k < outs.length) (hk2 : k < rawOuts.length),
          ∃ (cOutVal yVal : TensorVal UInt16)
            (hOutLog : logicalToDims? cOutVal.shape = some outs[k].dims)
            (hyLog : logicalToDims? yVal.shape = some outs[k].dims),
            cEnvExtOut outs[k].id = some cOutVal ∧
            cEnvFinal rawOuts[k] = some yVal ∧
            ∀ (ch : Fin outs[k].dims.c) (r : Fin outs[k].dims.h) (col : Fin outs[k].dims.w),
              tensorValToTensorLogical outs[k].dims cOutVal hOutLog ch r col =
                tensorValToTensorLogical outs[k].dims yVal hyLog ch r col := by
  intro nextId nextIdFinal rawOuts; induction rawOuts generalizing nextId with
  | nil =>
    intro _ _ cEnvExt _ _ hRes; cases hRes
    exact ⟨cEnvExt, Nat.le_refl _, fun _ _ => rfl, (fun _ hm => by cases hm), rfl, (fun _ hk1 _ => by cases hk1)⟩
  | cons outId rest ih =>
    intro _ _ cEnvExt hBaseLe hExtAgree hRes
    dsimp only [resolveCoreOutputs] at hRes
    cases hLu : lookupLogicalShape sEnvFinal outId with | none => rw [hLu] at hRes; cases hRes | some entry =>
    rcases entry with ⟨outLog, d⟩; rw [hLu] at hRes
    have ⟨_, hRes⟩ := option_ite_none_some hRes
    obtain ⟨_, hRSh, hRFn⟩ := hAlias.2 outId outLog d hLu
    obtain ⟨tVal, hOutEnv, _, hOutLog⟩ := hTyped outId outLog d hLu
    obtain ⟨rxVal, hrxLog, hrxEnv, hRPix⟩ := hRFn tVal hOutLog hOutEnv
    have hRLt : resolveAlias aEnv outId < synthBase := by
      obtain ⟨p, hp, hpid⟩ := lookupLogicalShape_mem_id hRSh; exact hpid ▸ hShapeLt p hp
    cases hNeed : isOversizedTransposeProducer cNodes (resolveAlias aEnv outId) with
    | true =>
      rw [hNeed] at hRes; simp only [↓reduceIte] at hRes
      cases hRest : resolveCoreOutputs env0 sEnvFinal aEnv cNodes (nextId + 1) rest with
      | none => rw [hRest] at hRes; cases hRes
      | some triple =>
        rcases triple with ⟨copyRest, outsRest, nidF⟩; rw [hRest] at hRes; cases hRes
        let cEnvExt1 := Env.set cEnvExt nextId rxVal
        have hAgree1 : ∀ v < synthBase, cEnvExt1 v = cEnvFinal v := fun v hv => by
          dsimp only [cEnvExt1]; unfold Env.set
          rw [beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv hBaseLe))]; exact hExtAgree v hv
        obtain ⟨cEnvExtOut, hLeRest, hPresRest, hSatRest, hLenRest, hEachRest⟩ :=
          ih (Nat.le_trans hBaseLe (Nat.le_succ _)) hAgree1 hRest
        have hPres0 : ∀ v < nextId, cEnvExtOut v = cEnvExt v := fun v hv => by
          rw [hPresRest v (Nat.lt_succ_of_lt hv)]
          dsimp only [cEnvExt1]; unfold Env.set; rw [beq_false_of_ne (Nat.ne_of_lt hv)]; rfl
        have hNextVal : cEnvExtOut nextId = some rxVal := by
          rw [hPresRest nextId (Nat.lt_succ_self _)]
          dsimp only [cEnvExt1]; unfold Env.set; rw [beq_self_eq_true]; rfl
        have hROutExt : cEnvExtOut (resolveAlias aEnv outId) = some rxVal := by
          rw [hPres0 _ (Nat.lt_of_lt_of_le hRLt hBaseLe), hExtAgree _ hRLt, hrxEnv]
        refine ⟨cEnvExtOut, Nat.le_trans (Nat.le_succ _) hLeRest, hPres0, ?_, congrArg Nat.succ hLenRest, ?_⟩
        · intro cn hcn; rcases List.mem_cons.mp hcn with rfl | hcn'
          · exact ⟨rxVal, rxVal, hrxLog, hrxLog, hROutExt, hNextVal,
              fun ch r col => (hOversizedN _ hRLt hNeed rxVal hrxEnv _).symm⟩
          · exact hSatRest cn hcn'
        · intro k hk1 hk2; cases k with
          | zero => exact ⟨rxVal, tVal, hrxLog, hOutLog, hNextVal, hOutEnv, hRPix⟩
          | succ k' => exact hEachRest k' (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)
    | false =>
      rw [hNeed] at hRes; simp only [Bool.false_eq_true, ↓reduceIte] at hRes
      cases hRest : resolveCoreOutputs env0 sEnvFinal aEnv cNodes nextId rest with
      | none => rw [hRest] at hRes; cases hRes
      | some triple =>
        rcases triple with ⟨copyRest, outsRest, nidF⟩; rw [hRest] at hRes; cases hRes
        obtain ⟨cEnvExtOut, hLeRest, hPresRest, hSatRest, hLenRest, hEachRest⟩ :=
          ih hBaseLe hExtAgree hRest
        refine ⟨cEnvExtOut, hLeRest, hPresRest, hSatRest, congrArg Nat.succ hLenRest, ?_⟩
        intro k hk1 hk2; cases k with
        | zero =>
          have hROutExt : cEnvExtOut (resolveAlias aEnv outId) = some rxVal := by
            rw [hPresRest _ (Nat.lt_of_lt_of_le hRLt hBaseLe), hExtAgree _ hRLt, hrxEnv]
          exact ⟨rxVal, tVal, hrxLog, hOutLog, hROutExt, hOutEnv, hRPix⟩
        | succ k' => exact hEachRest k' (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)

theorem coreToHwx_tensorValToTensorLogical_dim_eq {d1 d2 : TensorDims} (hD : d1 = d2)
    (v : TensorVal UInt16) (h1 : logicalToDims? v.shape = some d1) (h2 : logicalToDims? v.shape = some d2)
    (ch : Fin d2.c) (r : Fin d2.h) (col : Fin d2.w) :
    tensorValToTensorLogical d1 v h1 ⟨ch.val, hD ▸ ch.isLt⟩ ⟨r.val, hD ▸ r.isLt⟩ ⟨col.val, hD ▸ col.isLt⟩ =
      tensorValToTensorLogical d2 v h2 ch r col := by
  subst hD; rfl

theorem coreToHwx_inputShapesMatch_lift (env : Env UInt16) (ins : List (ValueId × String × TensorType)) :
    inputShapesMatch (liftFp16Env env) ins = inputShapesMatch env ins := by
  induction ins with
  | nil => rfl
  | cons hd _ ih =>
    rcases hd with ⟨v, _, _⟩; dsimp only [inputShapesMatch, liftFp16Env]
    cases env v with
    | none => rfl
    | some _ => simp only [Option.map_some, liftFp16Tensor, ih]

theorem coreToHwx_lookupAll_unlift_eq {qEnv : Env CoreQuantScalar} :
    ∀ {vs : List ValueId} {qVals : List (TensorVal CoreQuantScalar)} {ys : List (TensorVal UInt16)},
      lookupAll qEnv vs = some qVals →
      unliftFp16Tensors? qVals = some ys →
      lookupAll (unliftFp16Env qEnv) vs = some ys := by
  intro vs; induction vs with
  | nil =>
    intro qVals ys hlu hunl; cases hlu; cases hunl; rfl
  | cons v vs ih =>
    intro qVals ys hlu hunl; dsimp only [lookupAll] at hlu ⊢
    cases hqv : qEnv v with | none => rw [hqv] at hlu; cases hlu | some tv =>
    cases hlr : lookupAll qEnv vs with | none => rw [hqv, hlr] at hlu; cases hlu | some rest =>
    rw [hqv, hlr] at hlu; cases hlu; dsimp only [unliftFp16Tensors?] at hunl
    cases hu : unliftFp16Tensor? tv with | none => rw [hu] at hunl; cases hunl | some u =>
    cases hur : unliftFp16Tensors? rest with | none => rw [hu, hur] at hunl; cases hunl | some us =>
    rw [hu, hur] at hunl; cases hunl
    simp only [unliftFp16Env, hqv, Option.bind_some, hu, ih hlr hur]

end Vane.Proofs
