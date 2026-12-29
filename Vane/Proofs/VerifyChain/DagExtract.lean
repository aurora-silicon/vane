module

public import Vane.Spec.DagAneDesc
import Vane.Proofs.VerifyChain.DagSubEnv

public section

/-!
# `extractDag*` Output Properties (`Vane.Proofs.VerifyChain.DagExtract`)
-/

namespace Vane.Proofs

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Verify
open Vane.Pe
open Vane.View
open Vane.IR
open Vane.Ane
open Vane.Spec
open Vane.Spec.Machine

private theorem extractDagHwConcatNode_out_props
    {env env' : List (ValueId × TensorDims)} {inputs : Array ValueId}
    {outId : ValueId} {outDims : TensorDims} {desc : DmaViewSpec} {dNd : DagAneNode}
    (h : extractDagHwConcatNode env inputs outId outDims desc = some (dNd, env')) :
    dNd.outId = outId ∧ dNd.outDims = outDims ∧ env' = (outId, outDims) :: env := by
  unfold extractDagHwConcatNode at h
  dsimp only at h
  cases hL : lookupShapeList env inputs.toList with
  | none => rw [hL] at h; cases h
  | some inDims =>
    rw [hL] at h; dsimp only at h
    obtain ⟨_, hSome⟩ := opt_ite_some h
    cases hSome; exact ⟨rfl, rfl, rfl⟩

private theorem extractDagSliceNode_out_props
    {env env' : List (ValueId × TensorDims)} {inputs : Array ValueId}
    {outId : ValueId} {outDims : TensorDims} {desc : DmaViewSpec} {dNd : DagAneNode}
    (h : extractDagSliceNode env inputs outId outDims desc = some (dNd, env')) :
    dNd.outId = outId ∧ dNd.outDims = outDims ∧ env' = (outId, outDims) :: env := by
  unfold extractDagSliceNode at h
  generalize inputs.toList = ins at h
  rcases ins with _ | ⟨inId, _ | _⟩
  · cases h
  · dsimp only at h
    cases hL : lookupShape env inId with
    | none => rw [hL] at h; cases h
    | some inDims =>
      rw [hL] at h; dsimp only at h
      obtain ⟨_, h1⟩ := opt_ite_some h
      obtain ⟨_, h2⟩ := opt_ite_some h1
      cases hb : (desc.srcBaseOff % surfPlane inDims / surfRow inDims == 0 &&
          desc.srcBaseOff % surfPlane inDims % surfRow inDims / 2 == 0 &&
          outDims.h == inDims.h && outDims.w == inDims.w &&
          (if outDims.c == 1 then 1 else desc.srcStrides.getD 1 0 / surfPlane inDims) == 1 &&
          (if outDims.h == 1 then 1 else desc.srcStrides.getD 2 0 / surfRow inDims) == 1) with
      | true => simp only [hb, ↓reduceIte] at h2; cases h2; exact ⟨rfl, rfl, rfl⟩
      | false => simp only [hb, Bool.false_eq_true, ↓reduceIte] at h2; cases h2; exact ⟨rfl, rfl, rfl⟩
  · cases h

private theorem extractDagDmaViewNode_out_props
    {env env' : List (ValueId × TensorDims)} {inputs : Array ValueId}
    {outId : ValueId} {outDims : TensorDims} {desc : DmaViewSpec} {lbl : String} {dNd : DagAneNode}
    (h : extractDagDmaViewNode env inputs outId outDims desc lbl = some (dNd, env')) :
    dNd.outId = outId ∧ dNd.outDims = outDims ∧ env' = (outId, outDims) :: env := by
  unfold extractDagDmaViewNode at h
  by_cases h1 : lbl = "concat"
  · subst h1; dsimp only at h
    cases hc1 : (desc.concatAxis? == some 1 && decide (inputs.size ≥ 2) && !desc.transposeCW && desc.batchN == 1) with
    | true =>
      simp only [hc1, ↓reduceIte] at h
      cases hL : lookupShapeList env inputs.toList with
      | none => rw [hL] at h; cases h
      | some inDims =>
        rw [hL] at h; dsimp only at h
        obtain ⟨_, hS⟩ := opt_ite_some h
        cases hS; exact ⟨rfl, rfl, rfl⟩
    | false =>
      simp only [hc1, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, hS⟩ := opt_ite_some h
      exact extractDagHwConcatNode_out_props hS
  · by_cases h2 : lbl = "const_cat"
    · subst h2; dsimp only at h
      obtain ⟨_, hS⟩ := opt_ite_some h
      exact extractDagHwConcatNode_out_props hS
    · by_cases h3 : lbl = "matmul_join"
      · subst h3; dsimp only at h
        obtain ⟨hmj, hS1⟩ := opt_ite_some h
        cases hL : lookupShapeList env inputs.toList with
        | none => rw [hL] at hS1; cases hS1
        | some inDims =>
          rw [hL] at hS1; dsimp only at hS1
          obtain ⟨hc, hS2⟩ := opt_ite_some hS1
          cases hS2
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmj hc
          have hMul : desc.batchN * (outDims.c / desc.batchN) = outDims.c :=
            Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hc.1.1.1.1.1.1)
          have hDimsEq : ({ c := desc.batchN * (outDims.c / desc.batchN), h := 1, w := outDims.w } : TensorDims) = outDims := by
            cases outDims; simp only [TensorDims.mk.injEq] at hmj hMul ⊢
            exact ⟨hMul, hmj.2.symm, trivial⟩
          exact ⟨rfl, hDimsEq, rfl⟩
      · by_cases h4 : lbl = "slice"
        · subst h4; dsimp only at h
          obtain ⟨_, hS⟩ := opt_ite_some h
          exact extractDagSliceNode_out_props hS
        · by_cases h5 : lbl = "reshape" ∨ lbl = "matmul_pack"
          · rcases h5 with rfl | rfl <;> (
              dsimp only at h
              obtain ⟨_, hS1⟩ := opt_ite_some h
              generalize inputs.toList = ins at hS1
              rcases ins with _ | ⟨inId, _ | _⟩
              · cases hS1
              · dsimp only at hS1
                cases hL : lookupShape env inId with
                | none => rw [hL] at hS1; cases hS1
                | some inDims =>
                  rw [hL] at hS1; dsimp only at hS1
                  obtain ⟨_, hS2⟩ := opt_ite_some hS1
                  cases hP : planReshape { n := 1, c := inDims.c, h := inDims.h, w := inDims.w }
                      { n := 1, c := outDims.c, h := outDims.h, w := outDims.w } with
                  | error _ => rw [hP] at hS2; cases hS2
                  | ok vp =>
                    rw [hP] at hS2; dsimp only at hS2
                    obtain ⟨_, hS3⟩ := opt_ite_some hS2
                    cases hS3; exact ⟨rfl, rfl, rfl⟩
              · cases hS1)
          · by_cases h6 : lbl = "transpose"
            · subst h6; dsimp only at h
              obtain ⟨_, hS1⟩ := opt_ite_some h
              generalize inputs.toList = ins at hS1
              rcases ins with _ | ⟨inId, _ | _⟩
              · cases hS1
              · dsimp only at hS1
                cases hL : lookupShape env inId with
                | none => rw [hL] at hS1; cases hS1
                | some inDims =>
                  rw [hL] at hS1; dsimp only at hS1
                  obtain ⟨_, hS2⟩ := opt_ite_some hS1
                  cases hM : matchTransposePerm? inDims outDims desc with
                  | none => rw [hM] at hS2; cases hS2
                  | some perm => rw [hM] at hS2; cases hS2; exact ⟨rfl, rfl, rfl⟩
              · cases hS1
            · by_cases h7 : lbl = "matmul_trA" ∨ lbl = "matmul_trB"
              · rcases h7 with rfl | rfl <;> (
                  dsimp only at h
                  obtain ⟨hmt, hS1⟩ := opt_ite_some h
                  generalize inputs.toList = ins at hS1
                  rcases ins with _ | ⟨inId, _ | _⟩
                  · cases hS1
                  · dsimp only at hS1
                    cases hL : lookupShape env inId with
                    | none => rw [hL] at hS1; cases hS1
                    | some inDims =>
                      rw [hL] at hS1; dsimp only at hS1
                      obtain ⟨hc, hS2⟩ := opt_ite_some hS1
                      cases hP : Vane.Matmul.planMatmulScratchTranspose desc.batchN outDims.w inDims.w with
                      | error _ => rw [hP] at hS2; cases hS2
                      | ok p =>
                        rw [hP] at hS2; dsimp only at hS2
                        obtain ⟨_, hS3⟩ := opt_ite_some hS2
                        cases hS3
                        simp only [Bool.and_eq_true, beq_iff_eq] at hmt hc
                        have hDimsEq : ({ c := desc.batchN * inDims.w, h := 1, w := outDims.w } : TensorDims) = outDims := by
                          cases outDims; simp only [TensorDims.mk.injEq] at hmt hc ⊢
                          exact ⟨hc.1.1.2.symm, hmt.1.2.symm, trivial⟩
                        exact ⟨rfl, hDimsEq, rfl⟩
                  · cases hS1)
              · by_cases h8 : lbl = "const_anchor"
                · subst h8; dsimp only at h
                  obtain ⟨hca, hS1⟩ := opt_ite_some h
                  generalize inputs.toList = ins at hS1
                  rcases ins with _ | ⟨inId, _ | _⟩
                  · cases hS1
                  · dsimp only at hS1
                    cases hL : lookupShape env inId with
                    | none => rw [hL] at hS1; cases hS1
                    | some inDims =>
                      rw [hL] at hS1; dsimp only at hS1
                      obtain ⟨_, hS2⟩ := opt_ite_some hS1
                      cases hS2
                      simp only [Bool.and_eq_true] at hca
                      exact ⟨rfl, (tensorDims_beq_eq hca.2).symm, rfl⟩
                  · cases hS1
                · split at h
                  · exact absurd rfl h1
                  · exact absurd rfl h2
                  · exact absurd rfl h3
                  · exact absurd rfl h4
                  · exact absurd (Or.inl rfl) h5
                  · exact absurd (Or.inr rfl) h5
                  · exact absurd rfl h6
                  · exact absurd (Or.inl rfl) h7
                  · exact absurd (Or.inr rfl) h7
                  · exact absurd rfl h8
                  · cases h

private theorem extractDagNode_out_props
    {sEnv sEnv' : List (ValueId × TensorDims)} {irNd : IRNode AneOp} {dNd : DagAneNode}
    (h : extractDagNode sEnv irNd = some (dNd, sEnv')) :
    ∃ outId outTy outDims,
      irNd.outputs.toList = [(outId, outTy)] ∧
      parseDims4D? outTy.shape = some outDims ∧
      dNd.outId = outId ∧
      dNd.outDims = outDims ∧
      sEnv' = (outId, outDims) :: sEnv := by
  unfold extractDagNode at h
  generalize hOuts : irNd.outputs.toList = outs at h
  rcases outs with _ | ⟨⟨outId, outTy⟩, _ | _⟩
  · cases h
  · dsimp only at h
    obtain ⟨_, h1⟩ := opt_ite_none h
    obtain ⟨_, h2⟩ := opt_ite_none h1
    cases hp : parseDims4D? outTy.shape with
    | none => rw [hp] at h2; cases h2
    | some outDims =>
      rw [hp] at h2; dsimp only at h2
      refine ⟨outId, outTy, outDims, rfl, hp, ?_⟩
      cases hOp : irNd.op with
      | pe peOp _ =>
        rw [hOp] at h2
        cases peOp with
        | unary uop =>
          dsimp only at h2
          generalize irNd.inputs.toList = ins at h2
          rcases ins with _ | ⟨inId, _ | _⟩
          · cases h2
          · dsimp only at h2
            cases hL : lookupShape sEnv inId with
            | none => rw [hL] at h2; cases h2
            | some inDims =>
              rw [hL] at h2; dsimp only at h2
              obtain ⟨_, h3⟩ := opt_ite_none h2
              cases uop with
              | abs | square => cases h3; exact ⟨rfl, rfl, rfl⟩
              | chain _ _ _ => obtain ⟨_, h4⟩ := opt_ite_some h3; cases h4; exact ⟨rfl, rfl, rfl⟩
              | binary _ => cases h3
          · cases h2
        | binary bop rev =>
          dsimp only at h2
          generalize irNd.inputs.toList = ins at h2
          rcases ins with _ | ⟨xId, _ | ⟨zId, _ | _⟩⟩
          · cases h2
          · cases h2
          · dsimp only at h2
            cases hLx : lookupShape sEnv xId with
            | none => rw [hLx] at h2; cases h2
            | some xDims =>
              cases hLz : lookupShape sEnv zId with
              | none => rw [hLx, hLz] at h2; cases h2
              | some zDims =>
                rw [hLx, hLz] at h2; dsimp only at h2
                obtain ⟨_, h3⟩ := opt_ite_some h2
                cases h3; exact ⟨rfl, rfl, rfl⟩
          · cases h2
        | pool op kh kw sh sw pad excl =>
          dsimp only at h2
          generalize irNd.inputs.toList = ins at h2
          rcases ins with _ | ⟨inId, _ | _⟩
          · cases h2
          · dsimp only at h2
            cases hL : lookupShape sEnv inId with
            | none => rw [hL] at h2; cases h2
            | some inDims =>
              rw [hL] at h2; dsimp only at h2
              cases hGh : Vane.Pool.poolAxisGeom inDims.h kh sh pad true with
              | error _ => rw [hGh] at h2; cases h2
              | ok gh =>
                cases hGw : Vane.Pool.poolAxisGeom inDims.w kw sw pad false with
                | error _ => rw [hGh, hGw] at h2; cases h2
                | ok gw =>
                  rw [hGh, hGw] at h2; dsimp only at h2
                  obtain ⟨_, h3⟩ := opt_ite_some h2
                  cases h3; exact ⟨rfl, rfl, rfl⟩
          · cases h2
        | reduce op axes eps =>
          dsimp only at h2
          generalize irNd.inputs.toList = ins at h2
          rcases ins with _ | ⟨inId, _ | _⟩
          · cases h2
          · dsimp only at h2
            cases hL : lookupShape sEnv inId with
            | none => rw [hL] at h2; cases h2
            | some inDims =>
              rw [hL] at h2; dsimp only at h2
              obtain ⟨_, h3⟩ := opt_ite_some h2
              cases h3; exact ⟨rfl, rfl, rfl⟩
          · cases h2
      | neAct actOp _ _ =>
        rw [hOp] at h2
        cases actOp with
        | act spec =>
          dsimp only at h2
          generalize irNd.inputs.toList = ins at h2
          rcases ins with _ | ⟨inId, _ | _⟩
          · cases h2
          · dsimp only at h2
            cases hL : lookupShape sEnv inId with
            | none => rw [hL] at h2; cases h2
            | some inDims =>
              rw [hL] at h2; dsimp only at h2
              obtain ⟨_, h3⟩ := opt_ite_none h2
              cases hA : extractNeActOp? spec with
              | none => rw [hA] at h3; cases h3
              | some op => rw [hA] at h3; cases h3; exact ⟨rfl, rfl, rfl⟩
          · cases h2
        | nePool op kh kw sh sw pad excl =>
          dsimp only at h2
          generalize irNd.inputs.toList = ins at h2
          rcases ins with _ | ⟨inId, _ | _⟩
          · cases h2
          · dsimp only at h2
            cases hL : lookupShape sEnv inId with
            | none => rw [hL] at h2; cases h2
            | some inDims =>
              rw [hL] at h2; dsimp only at h2
              cases hGh : Vane.Pool.poolAxisGeom inDims.h kh sh pad true with
              | error _ => rw [hGh] at h2; cases h2
              | ok gh =>
                cases hGw : Vane.Pool.poolAxisGeom inDims.w kw sw pad false with
                | error _ => rw [hGh, hGw] at h2; cases h2
                | ok gw =>
                  rw [hGh, hGw] at h2; dsimp only at h2
                  obtain ⟨_, h3⟩ := opt_ite_some h2
                  cases h3; exact ⟨rfl, rfl, rfl⟩
          · cases h2
        | channelReduce op =>
          dsimp only at h2
          generalize irNd.inputs.toList = ins at h2
          rcases ins with _ | ⟨inId, _ | _⟩
          · cases h2
          · dsimp only at h2
            cases hL : lookupShape sEnv inId with
            | none => rw [hL] at h2; cases h2
            | some inDims =>
              rw [hL] at h2; dsimp only at h2
              cases op with
              | max | min | sum =>
                dsimp only at h2
                obtain ⟨_, h3⟩ := opt_ite_some h2
                cases h3; exact ⟨rfl, rfl, rfl⟩
              | mean =>
                dsimp only at h2
                split at h2
                · obtain ⟨_, h3⟩ := opt_ite_some h2
                  cases h3; exact ⟨rfl, rfl, rfl⟩
                · cases h2
              | l1 | sumSquare | l2 | invSum | rsqrtSumSquare | rsqrtMeanSquare =>
                cases h2
          · cases h2
      | neConv kh kw sh sw pad mode cin cout wSrc bias? act _ _ _ hx vy edgePad =>
        rw [hOp] at h2
        cases wSrc with
        | fp16 wBytes =>
          dsimp only at h2
          generalize irNd.inputs.toList = ins at h2
          rcases ins with _ | ⟨inId, _ | _⟩
          · cases h2
          · dsimp only at h2
            cases hL : lookupShape sEnv inId with
            | none => rw [hL] at h2; cases h2
            | some inDims =>
              cases hM : mode.toConv3x3Mode? with
              | none => rw [hL, hM] at h2; cases h2
              | some cMode =>
                cases hA : extractConvAct? act with
                | none => rw [hL, hM, hA] at h2; cases h2
                | some actDesc =>
                  rw [hL, hM, hA] at h2; dsimp only at h2
                  obtain ⟨_, h3⟩ := opt_ite_some h2
                  cases h3; exact ⟨rfl, rfl, rfl⟩
          · cases h2
        | quant q =>
          dsimp only at h2
          generalize irNd.inputs.toList = ins at h2
          rcases ins with _ | ⟨inId, _ | _⟩
          · cases h2
          · dsimp only at h2
            cases hL : lookupShape sEnv inId with
            | none => rw [hL] at h2; cases h2
            | some inDims =>
              cases hA : extractConvAct? act with
              | none => rw [hL, hA] at h2; cases h2
              | some actDesc =>
                rw [hL, hA] at h2; dsimp only at h2
                obtain ⟨_, h3⟩ := opt_ite_some h2
                obtain ⟨_, h4⟩ := opt_ite_some h3
                cases hQ : extractQuantConvWeights? q cout cin (kh * kw) with
                | none => rw [hQ] at h4; cases h4
                | some qWeights =>
                  rw [hQ] at h4; dsimp only at h4
                  obtain ⟨_, h5⟩ := opt_ite_some h4
                  cases h5; exact ⟨rfl, rfl, rfl⟩
          · cases h2
      | neMatmul heads m k n trA trB scaleBits m0 totalM =>
        rw [hOp] at h2; dsimp only at h2
        generalize irNd.inputs.toList = ins at h2
        rcases ins with _ | ⟨aId, _ | ⟨bId, _ | _⟩⟩
        · cases h2
        · cases h2
        · dsimp only at h2
          cases hLa : lookupShape sEnv aId with
          | none => rw [hLa] at h2; cases h2
          | some aDims =>
            cases hLb : lookupShape sEnv bId with
            | none => rw [hLa, hLb] at h2; cases h2
            | some bDims =>
              rw [hLa, hLb] at h2; dsimp only at h2
              obtain ⟨hc, h3⟩ := opt_ite_some h2
              cases h3
              simp only [Bool.and_eq_true] at hc
              exact ⟨rfl, (tensorDims_beq_eq hc.2).symm, rfl⟩
        · cases h2
      | dmaView desc lbl =>
        rw [hOp] at h2; dsimp only at h2
        exact extractDagDmaViewNode_out_props h2
  · cases h

theorem extractDagNodes_getElem
    {sEnv sEnvOut : List (ValueId × TensorDims)} {raw : List (IRNode AneOp)} {dNodes : List DagAneNode}
    (h : extractDagNodes sEnv raw = some (dNodes, sEnvOut)) :
    ∃ hLen : dNodes.length = raw.length,
      ∀ (ni : Nat) (hni : ni < raw.length),
        ∃ outId outTy outDims,
          raw[ni].outputs.toList = [(outId, outTy)] ∧
          parseDims4D? outTy.shape = some outDims ∧
          (dNodes[ni]'(hLen.symm ▸ hni)).outId = outId ∧
          (dNodes[ni]'(hLen.symm ▸ hni)).outDims = outDims := by
  induction raw generalizing sEnv dNodes with
  | nil =>
    cases h; exact ⟨rfl, fun ni hni => absurd hni (Nat.not_lt_zero _)⟩
  | cons irNd rest ih =>
    unfold extractDagNodes at h
    cases h1 : extractDagNode sEnv irNd with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rw [h1] at h; dsimp only at h
      rcases p1 with ⟨dNd, sEnv1⟩
      cases h2 : extractDagNodes sEnv1 rest with
      | none => rw [h2] at h; cases h
      | some p2 =>
        rw [h2] at h; dsimp only at h
        rcases p2 with ⟨dRest, sEnv2⟩
        cases h
        obtain ⟨outId, outTy, outDims, hOuts, hP, hId, hD, _⟩ := extractDagNode_out_props h1
        obtain ⟨hLen, hAll⟩ := ih h2
        refine ⟨by simp [hLen], fun ni hni => ?_⟩
        cases ni with
        | zero => exact ⟨outId, outTy, outDims, hOuts, hP, hId, hD⟩
        | succ ni' => exact hAll ni' (Nat.lt_of_succ_lt_succ hni)

theorem extractDagOutputs_getElem
    {env0 envFinal : List (ValueId × TensorDims)} {raw : List ValueId} {outs : List DagAneOutput}
    (h : extractDagOutputs env0 envFinal raw = some outs) :
    ∃ hLen : outs.length = raw.length,
      ∀ (oi : Nat) (hoi : oi < raw.length),
        (outs[oi]'(hLen.symm ▸ hoi)).id = raw[oi] := by
  induction raw generalizing outs with
  | nil =>
    cases h; exact ⟨rfl, fun oi hoi => absurd hoi (Nat.not_lt_zero _)⟩
  | cons vid rest ih =>
    unfold extractDagOutputs at h
    split at h
    · cases h
    · cases hl : lookupShape envFinal vid with
      | none => rw [hl] at h; cases h
      | some d =>
        cases hr : extractDagOutputs env0 envFinal rest with
        | none => rw [hl, hr] at h; cases h
        | some restOuts =>
          rw [hl, hr] at h; cases h
          obtain ⟨hLen, hAll⟩ := ih hr
          refine ⟨by simp [hLen], fun oi hoi => ?_⟩
          cases oi with
          | zero => rfl
          | succ oi' => exact hAll oi' (Nat.lt_of_succ_lt_succ hoi)

end Vane.Proofs
