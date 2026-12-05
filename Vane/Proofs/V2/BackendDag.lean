module

public import Vane.Proofs.V2.BackendDag.Core
public import Vane.Proofs.V2.BackendDag.Conv
public import Vane.Proofs.V2.BackendDag.Pool
public import Vane.Proofs.V2.BackendDag.Reduce
public import Vane.Proofs.V2.BackendDag.View
public import Vane.Proofs.V2.BackendDag.Matmul
public import Vane.Spec.FrozenBackendDag
import all Vane.Backend.SyncAndEmit
import all Vane.Backend.ValidateDag
import Vane.Proofs.V2.BackendNeAct

public section

/-!
# Verified Translation Validation soundness for C2 multi-task PE + NE Act + NE View + NE MatMul DAG compilation

Proves `Vane.Proofs.V2.backend_dag_sound : Vane.Spec.S_c2_dag` (and `Vane.Proofs.V2.s_c2_dag_unfolded`)
by composing:
1. `Vane.Proofs.V2.BackendDag.Core`: `MemPort` geometry, `writeRegion` read-after-write / frame lemmas,
   and single-op validators for unary, binary, NE conv, PE/NE pool, PE/NE reduce, and `neView` copy.
2. `Vane.Proofs.V2.BackendDag.View`: `validateDagReshape_sound`, `validateDagTranspose_sound`,
   `validateDagMatmulTr_sound`.
3. `Vane.Proofs.V2.BackendDag.Matmul`: `validateDagNeMatmulRaw_sound`, `validateDagNeMatmulSingle_sound`,
   `validateMatmulSlices_sound`, and multi-slice `.neMatmul` + `.matmulJoin` soundness.
4. Single-step invariant preservation `validateDagStep_sound`, structural/well-founded induction
   `validateDagStepsWithCont_sound` → `validateDagSteps_sound` → `validateDagHwx_sound` /
   `validateMultiDagHwx_sound` → `backend_dag_sound`.
-/

namespace Vane.Proofs.V2

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.Lut
open Vane.Pe
open Vane.Pool
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidatePe
open Vane.Backend.ValidateNeAct
open Vane.Backend.ValidateDag
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine

private theorem validateDagStep_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks : Nat} {lastUse : ValueId → Nat} {nodeIdx taskId : Nat}
    {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {nd : DagAneNode} {task : DecodedTask} {loc loc' : LiveLocMap} {st : ProgState}
    {forbidOutputSurf : Bool}
    (hNdV : nd.Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hVal : validateDagStep hwx info out0 totalTasks lastUse nodeIdx taskId nd task loc
      forbidOutputSurf = .ok loc') :
    ∃ vEnv' st', evalDagNode vEnv nd = some vEnv' ∧
      Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      (∀ k, (lookupDagVal vEnv' k).isSome = (lookupShape ((nd.outId, nd.outDims) :: sEnv) k).isSome) ∧
      LiveStateMatch out0 vEnv' loc' st' ∧
      st'.inputs = st.inputs ∧
      (forbidOutputSurf = true → st'.outputs = st.outputs) := by
  unfold validateDagStep at hVal
  obtain ⟨_, hNodupB, hVal⟩ := except_bind_ok_dag hVal; have hNodupB := guardOk_ok_dag hNodupB
  obtain ⟨⟨dst, stages⟩, hBody, hTail0⟩ := except_bind_ok_dag hVal; dsimp only at hTail0
  obtain ⟨hNoOutF, hTail⟩ := guardForbidOutputSurf_ok hTail0
  obtain ⟨_, hDisjAll, hTail2⟩ := except_bind_ok_dag hTail
  obtain ⟨_, hStageAll, hPure⟩ := except_bind_ok_dag hTail2; cases hPure
  have hDomExt : ∀ (outId : ValueId) (outDims : TensorDims) (outT : Tensor UInt16 outDims) k,
      (lookupDagVal ((outId, ⟨outDims, outT⟩) :: vEnv) k).isSome =
      (lookupShape ((outId, outDims) :: sEnv) k).isSome := fun outId outDims outT k => by
    unfold lookupDagVal lookupShape; by_cases hk : outId == k <;> simp [hk, hDom k]
  unfold validateDagNodeTask at hBody
  cases nd with
  | unary inId outId dims op =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, hOpV⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨srcReg, srcDims, srcNorm⟩, hLocIn, hBody1⟩ := except_bind_ok_dag hBody
    have hLocIn := requireSome_ok_dag hLocIn; dsimp only at hBody1
    obtain ⟨_, hDimsEq, hBody2⟩ := except_bind_ok_dag hBody1
    have hDimsEq : srcDims = dims := of_decide_eq_true (guardOk_ok_dag hDimsEq)
    rcases hDimsEq.symm with rfl
    have ⟨_, t, htLookup, hSrcM, _⟩ := hInv.2 inId srcReg dims srcNorm (lookupLoc_mem hLocIn)
    have hEval : evalDagNode vEnv (.unary inId outId dims op) =
        some ((outId, ⟨dims, fun ch r col => evalDagUnaryOp op (t ch r col)⟩) :: vEnv) := by
      simp [evalDagNode, htLookup]
    have hOutNorm : TensorNormed dims (fun ch r col => evalDagUnaryOp op (t ch r col)) :=
      fun ch r col => neNorm_evalDagUnaryOp hOpV (t ch r col)
    cases op with
    | peAbs =>
      obtain ⟨_, hCls, hBody⟩ := except_bind_ok_dag hBody2; have hCls := taskKind_eq_of_beq (guardOk_ok_dag hCls)
      obtain ⟨_, hPeComReg, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hModeDec, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hModeEq, hBody⟩ := except_bind_ok_dag hBody; have hModeEq := beq_iff_eq.mp (guardOk_ok_dag hModeEq)
      obtain ⟨_, hOpFind, hBody⟩ := except_bind_ok_dag hBody; have hOpFind := requireSome_ok_dag hOpFind
      obtain ⟨_, hOpVal, hOne⟩ := except_bind_ok_dag hBody; have hOpVal := beq_iff_eq.mp (guardOk_ok_dag hOpVal)
      obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
        validateDagOneSrc_sound ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hOne (peF16Unary .abs)
      refine ⟨_, st', hEval, ?_, hDomExt outId dims _,
        liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM (fun _ => hOutNorm) hFrame hDisjAll hStageAll,
        hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
      unfold Machine.stepTask
      simp only [hNodupB, hCls, hPeComReg, hModeDec, hModeEq, hOpFind, hOpVal,
        Bool.not_true, Bool.false_eq_true, bne_self_eq_false, beq_self_eq_true,
        show (peCommonOneSrcValue == peCommonTwoSrcValue) = false from rfl,
        ↓reduceIte, bind, Except.bind]; exact hStep
    | peSquare =>
      obtain ⟨_, hCls, hBody⟩ := except_bind_ok_dag hBody2; have hCls := taskKind_eq_of_beq (guardOk_ok_dag hCls)
      obtain ⟨_, hPeComReg, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hModeDec, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hModeEq, hBody⟩ := except_bind_ok_dag hBody; have hModeEq := beq_iff_eq.mp (guardOk_ok_dag hModeEq)
      obtain ⟨_, hOpFind, hBody⟩ := except_bind_ok_dag hBody; have hOpFind := requireSome_ok_dag hOpFind
      obtain ⟨_, hOpVal, hOne⟩ := except_bind_ok_dag hBody; have hOpVal := beq_iff_eq.mp (guardOk_ok_dag hOpVal)
      obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
        validateDagOneSrc_sound ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hOne (peF16Unary .square)
      refine ⟨_, st', hEval, ?_, hDomExt outId dims _,
        liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM (fun _ => hOutNorm) hFrame hDisjAll hStageAll,
        hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
      unfold Machine.stepTask
      simp only [hNodupB, hCls, hPeComReg, hModeDec, hModeEq, hOpFind, hOpVal,
        Bool.not_true, Bool.false_eq_true, bne_self_eq_false, beq_self_eq_true,
        show (peCommonOneSrcValue == peCommonTwoSrcValue) = false from rfl,
        show (peOpSquareValue == peOpAbsValue) = false from rfl,
        ↓reduceIte, bind, Except.bind]; exact hStep
    | peChain inScale bias scale =>
      obtain ⟨_, hCls, hBody⟩ := except_bind_ok_dag hBody2; have hCls := taskKind_eq_of_beq (guardOk_ok_dag hCls)
      obtain ⟨_, hPeComReg, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hModeDec, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hModeEq, hBody⟩ := except_bind_ok_dag hBody; have hModeEq := beq_iff_eq.mp (guardOk_ok_dag hModeEq)
      obtain ⟨_, hNoOp, hBody⟩ := except_bind_ok_dag hBody; have hNoOp := requireNone_ok_dag hNoOp
      obtain ⟨_, hAnyC, hBody⟩ := except_bind_ok_dag hBody; have hAnyC := guardOk_ok_dag hAnyC
      obtain ⟨_, hInS, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hBias, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hScale, hOne⟩ := except_bind_ok_dag hBody
      have hcInS := checkChainReg_sound_dag hInS
      have hcBias := checkChainReg_sound_dag hBias
      have hcScale := checkChainReg_sound_dag hScale
      have hNotAllNone :
          ((inScale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h)).isNone &&
           (bias.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h)).isNone &&
           (scale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h)).isNone) = false := by
        cases inScale <;> cases bias <;> cases scale <;> simp at hAnyC ⊢
      obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
        validateDagOneSrc_sound ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hOne
          (peF16Chain
            (inScale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h))
            (bias.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h))
            (scale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h)))
      refine ⟨_, st', hEval, ?_, hDomExt outId dims _,
        liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM (fun _ => hOutNorm) hFrame hDisjAll hStageAll,
        hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
      unfold Machine.stepTask
      simp only [hNodupB, hCls, hPeComReg, hModeDec, hModeEq, hNoOp, hcInS, hcBias, hcScale,
        hNotAllNone, Bool.not_true, Bool.false_eq_true, bne_self_eq_false,
        show (peCommonOneSrcValue == peCommonTwoSrcValue) = false from rfl,
        ↓reduceIte, bind, Except.bind]; exact hStep
    | neAct actOp =>
      by_cases hCV : (actOp == .copy && classifyTask task == .neView) = true
      · simp only [hCV, ↓reduceIte] at hBody2
        simp only [Bool.and_eq_true] at hCV
        have hActCopy : actOp = .copy := by
          cases actOp <;> first | rfl | (exfalso; exact Bool.false_ne_true hCV.1)
        have hCls : classifyTask task = .neView := taskKind_eq_of_beq hCV.2
        obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
          validateDagNeViewCopy_sound ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hBody2
        refine ⟨_, st', by simpa [hActCopy, evalDagUnaryOp, NeActOpDesc.eval] using hEval, ?_,
          hDomExt outId dims _,
          liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM
            (fun _ ch r col => neNorm_neNorm _) hFrame hDisjAll hStageAll,
          hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
        unfold Machine.stepTask
        simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact hStep
      · simp only [hCV] at hBody2
        obtain ⟨_, hClsRaw, hBody⟩ := except_bind_ok_dag hBody2
        have hCls : classifyTask task = .neAct := taskKind_eq_of_beq (guardOk_ok_dag hClsRaw)
        obtain ⟨_, hDwReg, hBody⟩ := except_bind_ok_dag hBody
        obtain ⟨_, hDwDec, hBody⟩ := except_bind_ok_dag hBody
        obtain ⟨_, hPgi, hBody⟩ := except_bind_ok_dag hBody; have hPgi := beq_iff_eq.mp (guardOk_ok_dag hPgi)
        obtain ⟨_, hNcReg, hBody⟩ := except_bind_ok_dag hBody
        obtain ⟨_, hKindDec, hBody⟩ := except_bind_ok_dag hBody
        obtain ⟨_, hWideDec, hBody⟩ := except_bind_ok_dag hBody
        obtain ⟨_, hNcOk, hBody⟩ := except_bind_ok_dag hBody
        have hNcOk := guardOk_ok_dag hNcOk; simp only [Bool.and_eq_true, beq_iff_eq] at hNcOk
        obtain ⟨_, hNtReg, hBody⟩ := except_bind_ok_dag hBody
        obtain ⟨_, hOcgDec, hBody⟩ := except_bind_ok_dag hBody
        obtain ⟨_, hOcg, hBody⟩ := except_bind_ok_dag hBody; have hOcg := beq_iff_eq.mp (guardOk_ok_dag hOcg)
        obtain ⟨_, hOpReg, hBody⟩ := except_bind_ok_dag hBody
        obtain ⟨_, hNoShDec, hBody⟩ := except_bind_ok_dag hBody
        obtain ⟨_, hReluDec, hBody⟩ := except_bind_ok_dag hBody
        obtain ⟨_, hLutDec, hBody⟩ := except_bind_ok_dag hBody
        obtain ⟨_, hScReg, hBody⟩ := except_bind_ok_dag hBody
        obtain ⟨_, hScDec, hBody⟩ := except_bind_ok_dag hBody
        cases hExp : expectedLutConfig? actOp with
        | none =>
          simp only [hExp] at hBody
          obtain ⟨_, hBits, hBody⟩ := except_bind_ok_dag hBody
          have hBits := guardOk_ok_dag hBits; simp only [Bool.and_eq_true, beq_iff_eq] at hBits
          rcases hBits with ⟨⟨hNoSh, hLut0⟩, hReluEq⟩
          obtain ⟨_, hSc, hOne⟩ := except_bind_ok_dag hBody
          have hSc := beq_iff_eq.mp (guardOk_ok_dag hSc)
          cases hop : actOp with
          | copy =>
            simp only [hop] at hReluEq
            obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
              validateDagOneSrc_sound ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hOne neNorm
            refine ⟨_, st', by simpa [hop, evalDagUnaryOp, NeActOpDesc.eval] using hEval, ?_, hDomExt outId dims _,
              liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM (fun _ ch r col => neNorm_neNorm _) hFrame hDisjAll hStageAll,
              hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
            unfold Machine.stepTask
            simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hWideDec,
              hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
              hLutDec, hLut0, hReluEq, hScReg, hScDec, hSc, bne_self_eq_false, beq_self_eq_true,
              Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
              show ((0 : UInt32) == 1) = false from rfl, ↓reduceIte, bind, Except.bind]; exact hStep
          | relu =>
            simp only [hop] at hReluEq
            obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
              validateDagOneSrc_sound ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hOne neRelu
            refine ⟨_, st', by simpa [hop, evalDagUnaryOp, NeActOpDesc.eval] using hEval, ?_, hDomExt outId dims _,
              liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM (fun _ ch r col => neNorm_neRelu _) hFrame hDisjAll hStageAll,
              hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
            unfold Machine.stepTask
            simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hWideDec,
              hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
              hLutDec, hLut0, hReluEq, hScReg, hScDec, hSc, bne_self_eq_false, beq_self_eq_true,
              Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
              show ((1 : UInt32) == 0) = false from rfl, show ((0 : UInt32) == 1) = false from rfl,
              Bool.and_false, ↓reduceIte, bind, Except.bind]; exact hStep
          | relu6 | clip _ _ | abs | sign | threshold _ | thresholdedRelu _ | clampMax _ | clampMin _
          | generalLut _ _ _ =>
            simp [hop, expectedLutConfig?, expectedPwlLut?] at hExp
        | some cfg =>
          rcases cfg with ⟨expTbl, expPreScale, expShift?⟩
          simp only [hExp] at hBody
          obtain ⟨_, hBits, hBody⟩ := except_bind_ok_dag hBody
          have hBits := guardOk_ok_dag hBits; simp only [Bool.and_eq_true, beq_iff_eq] at hBits
          rcases hBits with ⟨hLut1, hRelu0⟩
          obtain ⟨_, hSc, hBody⟩ := except_bind_ok_dag hBody
          have hSc := guardOk_ok_dag hSc; simp only [Bool.and_eq_true, beq_iff_eq] at hSc
          rcases hSc with ⟨hScEq, hScFin⟩
          obtain ⟨tbl, hLutTbl, hBody⟩ := except_bind_ok_dag hBody
          obtain ⟨_, hTblEq, hBodyAfterTbl⟩ := except_bind_ok_dag hBody
          have hTblEq := beq_iff_eq.mp (guardOk_ok_dag hTblEq); subst hTblEq
          cases hSh : expShift? with
          | none =>
            simp only [hSh] at hBodyAfterTbl
            obtain ⟨_, hNoSh, hOne⟩ := except_bind_ok_dag hBodyAfterTbl
            have hNoSh := beq_iff_eq.mp (guardOk_ok_dag hNoSh)
            obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
              validateDagOneSrc_sound ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hOne (fun u => tbl.eval expPreScale none u false)
            have hFunEq : (fun ch r col => tbl.eval expPreScale none (t ch r col) false) =
                (fun ch r col => evalDagUnaryOp (.neAct actOp) (t ch r col)) :=
              funext fun ch => funext fun r => funext fun col =>
                lutTable_eval_eq_op hOpV (hSh ▸ hExp) (t ch r col)
            rw [hFunEq] at hDstM
            refine ⟨_, st', hEval, ?_, hDomExt outId dims _,
              liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM (fun _ => hOutNorm) hFrame hDisjAll hStageAll,
              hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
            unfold Machine.stepTask
            simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hWideDec,
              hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
              hLutDec, hLut1, hRelu0, hScReg, hScDec, hScEq, hScFin, hLutTbl, bne_self_eq_false,
              beq_self_eq_true, Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
              show ((1 : UInt32) == 0) = false from rfl, show ((0 : UInt32) == 1) = false from rfl,
              Bool.false_and, ↓reduceIte, bind, Except.bind]; exact hStep
          | some expShift =>
            simp only [hSh] at hBodyAfterTbl
            obtain ⟨_, hNoSh, hBodyAfterTbl⟩ := except_bind_ok_dag hBodyAfterTbl
            have hNoSh := beq_iff_eq.mp (guardOk_ok_dag hNoSh)
            obtain ⟨_, hSeReg, hBodyAfterTbl⟩ := except_bind_ok_dag hBodyAfterTbl
            obtain ⟨_, hSeDec, hBodyAfterTbl⟩ := except_bind_ok_dag hBodyAfterTbl
            obtain ⟨_, hSe1, hBodyAfterTbl⟩ := except_bind_ok_dag hBodyAfterTbl
            have hSe1 := beq_iff_eq.mp (guardOk_ok_dag hSe1)
            obtain ⟨_, hSbReg, hBodyAfterTbl⟩ := except_bind_ok_dag hBodyAfterTbl
            obtain ⟨_, hSbDec, hBodyAfterTbl⟩ := except_bind_ok_dag hBodyAfterTbl
            obtain ⟨_, hSb, hOne⟩ := except_bind_ok_dag hBodyAfterTbl
            have hSb := guardOk_ok_dag hSb; simp only [Bool.and_eq_true, beq_iff_eq] at hSb
            rcases hSb with ⟨hSbEq, hSbFin⟩
            obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
              validateDagOneSrc_sound ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hOne (fun u => tbl.eval expPreScale (some expShift) u false)
            have hFunEq : (fun ch r col => tbl.eval expPreScale (some expShift) (t ch r col) false) =
                (fun ch r col => evalDagUnaryOp (.neAct actOp) (t ch r col)) :=
              funext fun ch => funext fun r => funext fun col =>
                lutTable_eval_eq_op hOpV (hSh ▸ hExp) (t ch r col)
            rw [hFunEq] at hDstM
            refine ⟨_, st', hEval, ?_, hDomExt outId dims _,
              liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM (fun _ => hOutNorm) hFrame hDisjAll hStageAll,
              hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
            unfold Machine.stepTask
            simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hWideDec,
              hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
              hLutDec, hLut1, hRelu0, hScReg, hScDec, hScEq, hScFin, hLutTbl, hSeReg, hSeDec, hSe1,
              hSbReg, hSbDec, hSbEq, hSbFin, bne_self_eq_false, beq_self_eq_true, Bool.not_true,
              Bool.or_self, Bool.and_self, Bool.false_eq_true,
              show ((1 : UInt32) == 0) = false from rfl, show ((0 : UInt32) == 1) = false from rfl,
              Bool.false_and, ↓reduceIte, bind, Except.bind]; exact hStep
  | binary xId zId outId xDims zDims outDims binOp rev =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, houtEq, hbx, hbz⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨xReg, xD, xNorm⟩, hLocX, hBody1⟩ := except_bind_ok_dag hBody
    have hLocX := requireSome_ok_dag hLocX; dsimp only at hBody1
    obtain ⟨⟨zReg, zD, zNorm⟩, hLocZ, hBody2⟩ := except_bind_ok_dag hBody1
    have hLocZ := requireSome_ok_dag hLocZ; dsimp only at hBody2
    obtain ⟨_, hDms, hBody3⟩ := except_bind_ok_dag hBody2
    have ⟨hxEq, hzEq⟩ : xD = xDims ∧ zD = zDims := of_decide_eq_true (guardOk_ok_dag hDms)
    rcases hxEq.symm with rfl; rcases hzEq.symm with rfl
    obtain ⟨_, hCls, hBody⟩ := except_bind_ok_dag hBody3; have hCls := taskKind_eq_of_beq (guardOk_ok_dag hCls)
    obtain ⟨_, hPeComReg, hBody⟩ := except_bind_ok_dag hBody
    obtain ⟨_, hModeDec, hBody⟩ := except_bind_ok_dag hBody
    obtain ⟨_, hModeEq, hTwo⟩ := except_bind_ok_dag hBody; have hModeEq := beq_iff_eq.mp (guardOk_ok_dag hModeEq)
    have ⟨_, tx, htxLookup, hxM, _⟩ := hInv.2 xId xReg xDims xNorm (lookupLoc_mem hLocX)
    have ⟨_, tz, htzLookup, hzM, _⟩ := hInv.2 zId zReg zDims zNorm (lookupLoc_mem hLocZ)
    let outT : Tensor UInt16 outDims := fun ch r col =>
      let a := tx.bget hbx ch r col
      let b := tz.bget hbz ch r col
      if rev then peF16Binary (peBinOpToMachine binOp) b a
      else peF16Binary (peBinOpToMachine binOp) a b
    have hEval : evalDagNode vEnv (.binary xId zId outId xDims zDims outDims binOp rev) =
        some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
      have hcond : xDims = xDims ∧ zDims = zDims ∧ outDims = bcastDims xDims zDims := ⟨rfl, rfl, houtEq⟩
      have hb : BcastValid xDims outDims ∧ BcastValid zDims outDims := ⟨hbx, hbz⟩
      dsimp only [evalDagNode]; rw [htxLookup, htzLookup]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hcond), dite_eq_left_of_eq_true (eq_true hb)]
    have hOutNorm : TensorNormed outDims outT := fun ch r col => by
      dsimp only [outT]; split <;> exact neNorm_peF16Binary _ _ _
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagTwoSrc_sound ⟨hc0, hh0, hw0⟩ hbx hbz hInv.1 hxM hzM hTwo
    refine ⟨_, st', hEval, ?_, hDomExt outId outDims outT,
      liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM (fun _ => hOutNorm) hFrame hDisjAll hStageAll,
      hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
    unfold Machine.stepTask
    simp only [hNodupB, hCls, hPeComReg, hModeDec, hModeEq,
      Bool.not_true, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, bind, Except.bind]; exact hStep
  | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, _, _, _, _, hSy, hSx, _, _, hDwC, _, _, _, _, hActV, hEffSome⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocIn, hBody1⟩ := except_bind_ok_dag hBody
    have hLocIn := requireSome_ok_dag hLocIn; dsimp only at hBody1
    obtain ⟨_, hDimsEq, hBody2⟩ := except_bind_ok_dag hBody1
    have hDimsEq : srcD = inDims := of_decide_eq_true (guardOk_ok_dag hDimsEq)
    rcases hDimsEq.symm with rfl
    obtain ⟨_, hCls, hConv⟩ := except_bind_ok_dag hBody2
    have hCls := taskKind_eq_of_beq (guardOk_ok_dag hCls)
    have ⟨_, t, htLookup, hSrcM, _⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    cases hEff : effectiveConvBias? outDims.c bias? act with
    | none => simp [hEff] at hEffSome
    | some effBias? =>
      obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
        validateDagNeConv_sound ⟨hc0, hh0, hw0⟩ hSy hSx hDwC hActV hEff hInv.1 hSrcM hConv
      have hEval : evalDagNode vEnv (.neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act) =
          some ((outId, ⟨outDims, fun ch r col =>
            act.eval (evalNeConvPixel inDims.h inDims.w (if isDw then 1 else inDims.c) kh kw sy sx pt pl isDw
              (fun c y x => if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then t ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
              (fun oc ci tp => weights.getD ((oc * (if isDw then 1 else inDims.c) + ci) * (kh * kw) + tp) 0x0000)
              (fun oc => match (generalizing := false) effBias? with | none => 0x0000 | some b => b.getD oc 0x0000)
              ch.val r.val col.val)⟩) :: vEnv) := by
        simp only [evalDagNode, htLookup, hEff, ↓reduceDIte]; rfl
      refine ⟨_, st', hEval, ?_, hDomExt outId outDims _,
        liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM
          (fun _ ch r col => neNorm_convActDesc hActV (neNorm_q15ToFp16 _)) hFrame hDisjAll hStageAll,
        hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
      unfold Machine.stepTask
      simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact hStep
  | pePool inId outId inDims outDims kh kw sy sx pt pl kind =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, hCC, _, _, _, _, _, _, hPt, hPl⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocIn, hBody1⟩ := except_bind_ok_dag hBody
    have hLocIn := requireSome_ok_dag hLocIn; dsimp only at hBody1
    obtain ⟨_, hDimsEq, hBody2⟩ := except_bind_ok_dag hBody1
    have hDimsEq : srcD = inDims := of_decide_eq_true (guardOk_ok_dag hDimsEq)
    rcases hDimsEq.symm with rfl
    obtain ⟨_, hCls, hPool⟩ := except_bind_ok_dag hBody2
    have hCls := taskKind_eq_of_beq (guardOk_ok_dag hCls)
    have ⟨_, t, htLookup, hSrcM, _⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagPePool_sound ⟨hc0, hh0, hw0⟩ hCC hPt hPl hInv.1 hSrcM hPool
    have hEval : evalDagNode vEnv (.pePool inId outId inDims outDims kh kw sy sx pt pl kind) =
        some ((outId, ⟨outDims, fun ch r col =>
          evalPePoolPixel inDims.h inDims.w kh kw sy sx pt pl kind
            (fun c y x => if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then t ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
            ch.val r.val col.val⟩) :: vEnv) := by
      simp only [evalDagNode, htLookup, ↓reduceDIte]
    refine ⟨_, st', hEval, ?_, hDomExt outId outDims _,
      liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM
        (fun _ ch r col => neNorm_evalPePoolPixel _ _ _ _ _ _ _ _ _ _ _ _ _) hFrame hDisjAll hStageAll,
      hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
    unfold Machine.stepTask
    simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hStep
  | nePool inId outId inDims outDims kh kw sy sx pt pl kind =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, hCC, _, _, _, _, _, _, hPt, hPl⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocIn, hBody1⟩ := except_bind_ok_dag hBody
    have hLocIn := requireSome_ok_dag hLocIn; dsimp only at hBody1
    obtain ⟨_, hDimsEq, hBody2⟩ := except_bind_ok_dag hBody1
    have hDimsEq : srcD = inDims := of_decide_eq_true (guardOk_ok_dag hDimsEq)
    rcases hDimsEq.symm with rfl
    obtain ⟨_, hCls, hPool⟩ := except_bind_ok_dag hBody2
    have hCls := taskKind_eq_of_beq (guardOk_ok_dag hCls)
    have ⟨_, t, htLookup, hSrcM, _⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNePool_sound ⟨hc0, hh0, hw0⟩ hCC hPt hPl hInv.1 hSrcM hPool
    have hEval : evalDagNode vEnv (.nePool inId outId inDims outDims kh kw sy sx pt pl kind) =
        some ((outId, ⟨outDims, fun ch r col =>
          evalNePoolPixel inDims.h inDims.w kh kw sy sx pt pl kind
            (fun c y x => if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then t ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
            ch.val r.val col.val⟩) :: vEnv) := by
      simp only [evalDagNode, htLookup, ↓reduceDIte]
    refine ⟨_, st', hEval, ?_, hDomExt outId outDims _,
      liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM
        (fun _ ch r col => neNorm_evalNePoolPixel _ _ _ _ _ _ _ _ _ _ _ _ _) hFrame hDisjAll hStageAll,
      hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
    unfold Machine.stepTask
    simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hStep
  | peReduce inId outId inDims outDims rc rh kind =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, hic0, hih0, hiw0, _⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocIn, hBody1⟩ := except_bind_ok_dag hBody
    have hLocIn := requireSome_ok_dag hLocIn; dsimp only at hBody1
    obtain ⟨_, hDimsEq, hBody2⟩ := except_bind_ok_dag hBody1
    have hDimsEq : srcD = inDims := of_decide_eq_true (guardOk_ok_dag hDimsEq)
    rcases hDimsEq.symm with rfl
    obtain ⟨_, hCls, hRed⟩ := except_bind_ok_dag hBody2
    have hCls := taskKind_eq_of_beq (guardOk_ok_dag hCls)
    have ⟨_, t, htLookup, hSrcM, _⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagPeReduce_sound ⟨hic0, hih0, hiw0⟩ ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hRed
    have hEval : evalDagNode vEnv (.peReduce inId outId inDims outDims rc rh kind) =
        some ((outId, ⟨outDims, peReduceEvalTensor inDims outDims rc rh kind t⟩) :: vEnv) := by
      simp only [evalDagNode, htLookup, ↓reduceDIte]
    refine ⟨_, st', hEval, ?_, hDomExt outId outDims _,
      liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM
        (fun _ ch r col => neNorm_evalPeReduceCell _ _ _ _ _) hFrame hDisjAll hStageAll,
      hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
    unfold Machine.stepTask
    simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hStep
  | neChannelReduce inId outId inDims outDims kind =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocIn, hBody1⟩ := except_bind_ok_dag hBody
    have hLocIn := requireSome_ok_dag hLocIn; dsimp only at hBody1
    obtain ⟨_, hDimsEq, hBody2⟩ := except_bind_ok_dag hBody1
    have hDimsEq : srcD = inDims := of_decide_eq_true (guardOk_ok_dag hDimsEq)
    rcases hDimsEq.symm with rfl
    obtain ⟨_, hCls, hRed⟩ := except_bind_ok_dag hBody2
    have hCls := taskKind_eq_of_beq (guardOk_ok_dag hCls)
    have ⟨_, t, htLookup, hSrcM, _⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNeChannelReduce_sound ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hRed
    have hEval : evalDagNode vEnv (.neChannelReduce inId outId inDims outDims kind) =
        some ((outId, ⟨outDims, fun _ r col =>
          evalNeChannelReducePixel inDims.c kind
            (fun c y x => if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then t ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
            r.val col.val⟩) :: vEnv) := by
      simp only [evalDagNode, htLookup, ↓reduceDIte]
    refine ⟨_, st', hEval, ?_, hDomExt outId outDims _,
      liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM
        (fun _ ch r col => neNorm_evalNeChannelReducePixel _ _ _ _ _) hFrame hDisjAll hStageAll,
      hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
    unfold Machine.stepTask
    simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hStep
  | reshape inId outId inDims outDims applyNorm =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, hic0, hih0, hiw0, hCount⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocIn, hBody1⟩ := except_bind_ok_dag hBody
    have hLocIn := requireSome_ok_dag hLocIn; dsimp only at hBody1
    obtain ⟨_, hDimsEq, hBody2⟩ := except_bind_ok_dag hBody1
    have hDimsEq : srcD = inDims := of_decide_eq_true (guardOk_ok_dag hDimsEq)
    rcases hDimsEq.symm with rfl
    have ⟨hNormReq, hBody3⟩ : (applyNorm = false → srcNorm = true) ∧
        (do
          guardOk (classifyTask task == TaskKind.neView)
            s!"DAG validator (task {taskId}): expected NE view task for reshape"
          validateDagReshape info out0 task.writes inDims outDims srcReg taskId) = .ok (dst, stages) := by
      cases applyNorm with
      | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hBody2; exact ⟨(fun h => by cases h), hBody2⟩
      | false =>
        simp only [Bool.not_false, ↓reduceIte] at hBody2
        obtain ⟨_, hN, hRest⟩ := except_bind_ok_dag hBody2
        exact ⟨fun _ => guardOk_ok_dag hN, hRest⟩
    obtain ⟨_, hCls, hResh⟩ := except_bind_ok_dag hBody3
    have hCls := taskKind_eq_of_beq (guardOk_ok_dag hCls)
    have ⟨_, t, htLookup, hSrcM, hSrcN⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    obtain ⟨hDstV, hOutNorm, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagReshape_sound (applyNorm := applyNorm) ⟨hic0, hih0, hiw0⟩ ⟨hc0, hh0, hw0⟩ hCount
        (fun hF => hSrcN (hNormReq hF)) hInv.1 hSrcM hResh
    have hEval : evalDagNode vEnv (.reshape inId outId inDims outDims applyNorm) =
        some ((outId, ⟨outDims, fun ch r col =>
          let flat := (ch.val * outDims.h + r.val) * outDims.w + col.val
          let inHw := inDims.h * inDims.w
          have hInHwPos : 0 < inHw := Nat.mul_pos hih0 hiw0
          have hFlatLt : flat < inDims.c * inHw := by
            have hA : ch.val * outDims.h + r.val < outDims.c * outDims.h := by
              have h2 : (ch.val + 1) * outDims.h ≤ outDims.c * outDims.h := Nat.mul_le_mul_right _ ch.isLt
              rw [Nat.add_mul, Nat.one_mul] at h2; omega
            have hB : (ch.val * outDims.h + r.val + 1) * outDims.w ≤ outDims.c * outDims.h * outDims.w :=
              Nat.mul_le_mul_right _ hA
            rw [Nat.add_mul, Nat.one_mul] at hB
            have hcol := col.isLt
            have hAssoc : inDims.c * inHw = inDims.c * inDims.h * inDims.w := (Nat.mul_assoc ..).symm
            omega
          let v := t ⟨flat / inHw, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
            ⟨(flat % inHw) / inDims.w, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ hInHwPos)⟩
            ⟨(flat % inHw) % inDims.w, Nat.mod_lt _ hiw0⟩
          if applyNorm then neNorm v else v⟩) :: vEnv) := by
      have hc : inDims = inDims ∧ 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w ∧
          inDims.c * inDims.h * inDims.w = outDims.c * outDims.h * outDims.w := ⟨rfl, hic0, hih0, hiw0, hCount⟩
      dsimp only [evalDagNode]; rw [htLookup]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hc)]
    refine ⟨_, st', hEval, ?_, hDomExt outId outDims _,
      liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM (fun _ => hOutNorm) hFrame hDisjAll hStageAll,
      hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
    unfold Machine.stepTask
    simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hStep
  | transpose inId outId inDims outDims perm =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, hic0, hih0, hiw0, _⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocIn, hBody1⟩ := except_bind_ok_dag hBody
    have hLocIn := requireSome_ok_dag hLocIn; dsimp only at hBody1
    obtain ⟨_, hDimsEq, hBody2⟩ := except_bind_ok_dag hBody1
    have hDimsEq : srcD = inDims := of_decide_eq_true (guardOk_ok_dag hDimsEq)
    rcases hDimsEq.symm with rfl
    obtain ⟨_, hNormOk, hBody3⟩ := except_bind_ok_dag hBody2; have hNormOk := guardOk_ok_dag hNormOk
    obtain ⟨_, hCls, hTr⟩ := except_bind_ok_dag hBody3
    have hCls := taskKind_eq_of_beq (guardOk_ok_dag hCls)
    have ⟨_, t, htLookup, hSrcM, hSrcN⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    obtain ⟨hDstV, hOutNorm, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagTranspose_sound ⟨hic0, hih0, hiw0⟩ ⟨hc0, hh0, hw0⟩ (hSrcN hNormOk) hInv.1 hSrcM hTr
    have hEval : evalDagNode vEnv (.transpose inId outId inDims outDims perm) =
        some ((outId, ⟨outDims, fun ch r col =>
          let inC := transposeReadCoord perm ch.val r.val col.val 1
          let inH := transposeReadCoord perm ch.val r.val col.val 2
          let inW := transposeReadCoord perm ch.val r.val col.val 3
          if hc : inC < inDims.c ∧ inH < inDims.h ∧ inW < inDims.w then
            t ⟨inC, hc.1⟩ ⟨inH, hc.2.1⟩ ⟨inW, hc.2.2⟩
          else 0x0000⟩) :: vEnv) := by
      simp only [evalDagNode, htLookup, ↓reduceDIte]
    refine ⟨_, st', hEval, ?_, hDomExt outId outDims _,
      liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM (fun _ => hOutNorm) hFrame hDisjAll hStageAll,
      hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
    unfold Machine.stepTask
    simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hStep
  | matmulTr inId outId heads rows cols =>
    rcases hNdV with ⟨hHPos, hRPos, hCPos, hFreshS, _⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocIn, hBody1⟩ := except_bind_ok_dag hBody
    have hLocIn := requireSome_ok_dag hLocIn; dsimp only at hBody1
    obtain ⟨_, hDimsEq, hBody2⟩ := except_bind_ok_dag hBody1
    have hDimsEq : srcD = { c := heads * rows, h := 1, w := cols } := of_decide_eq_true (guardOk_ok_dag hDimsEq)
    rcases hDimsEq.symm with rfl
    obtain ⟨_, hCls, hMt⟩ := except_bind_ok_dag hBody2
    have hCls := taskKind_eq_of_beq (guardOk_ok_dag hCls)
    have ⟨_, t, htLookup, hSrcM, _⟩ := hInv.2 inId srcReg { c := heads * rows, h := 1, w := cols } srcNorm (lookupLoc_mem hLocIn)
    obtain ⟨hDstV, hOutNorm, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagMatmulTr_sound ⟨hHPos, hRPos, hCPos⟩ hInv.1 hSrcM hMt
    have hEval : evalDagNode vEnv (.matmulTr inId outId heads rows cols) =
        some ((outId, ⟨{ c := heads * cols, h := 1, w := rows }, fun outCh _ outW =>
          let bi := outCh.val / cols
          let ci := outCh.val % cols
          let ri := outW.val
          have hbi : bi < heads := Nat.div_lt_of_lt_mul (Nat.mul_comm heads cols ▸ (outCh.isLt : outCh.val < heads * cols))
          have hci : ci < cols := Nat.mod_lt _ hCPos
          have hri : ri < rows := outW.isLt
          have hInCh : bi * rows + ri < heads * rows :=
            calc bi * rows + ri < bi * rows + rows := Nat.add_lt_add_left hri _
              _ = (bi + 1) * rows := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ heads * rows := Nat.mul_le_mul_right rows hbi
          neNorm (t ⟨bi * rows + ri, hInCh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ci, hci⟩)⟩) :: vEnv) := by
      have hc : ({ c := heads * rows, h := 1, w := cols } : TensorDims) = { c := heads * rows, h := 1, w := cols } ∧
          0 < heads ∧ 0 < rows ∧ 0 < cols := ⟨rfl, hHPos, hRPos, hCPos⟩
      dsimp only [evalDagNode]; rw [htLookup]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hc)]
    refine ⟨_, st', hEval, ?_, hDomExt outId { c := heads * cols, h := 1, w := rows } _,
      liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM (fun _ => hOutNorm) hFrame hDisjAll hStageAll,
      hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
    unfold Machine.stepTask
    simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hStep
  | neMatmul aId bId outId heads m k n m0 totalM scaleBits =>
    rcases hNdV with ⟨hHPos, hm1, _, hKPos, hNPos, hmBound, _, hFreshS, _, _⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨_, hSingleB, hBody0⟩ := except_bind_ok_dag hBody
    have hSingleB := guardOk_ok_dag hSingleB
    simp only [Bool.and_eq_true, beq_iff_eq] at hSingleB
    rcases hSingleB with ⟨hmEq, hm0Eq⟩
    subst totalM m0
    obtain ⟨⟨aReg, aD, aNorm⟩, hLocA, hBody1⟩ := except_bind_ok_dag hBody0
    have hLocA := requireSome_ok_dag hLocA; dsimp only at hBody1
    obtain ⟨⟨bReg, bD, bNorm⟩, hLocB, hBody2⟩ := except_bind_ok_dag hBody1
    have hLocB := requireSome_ok_dag hLocB; dsimp only at hBody2
    obtain ⟨_, hDimsEq, hBody3⟩ := except_bind_ok_dag hBody2
    have hDimsEq : aD = { c := heads * m, h := 1, w := k } ∧ bD = { c := heads * k, h := 1, w := n } :=
      of_decide_eq_true (guardOk_ok_dag hDimsEq)
    rcases hDimsEq with ⟨haDEq, hbDEq⟩; subst aD bD
    obtain ⟨_, hCls, hMm⟩ := except_bind_ok_dag hBody3
    have hCls := taskKind_eq_of_beq (guardOk_ok_dag hCls)
    have ⟨_, ta, htaLookup, hAM, _⟩ := hInv.2 aId aReg { c := heads * m, h := 1, w := k } aNorm (lookupLoc_mem hLocA)
    have ⟨_, tb, htbLookup, hBM, _⟩ := hInv.2 bId bReg { c := heads * k, h := 1, w := n } bNorm (lookupLoc_mem hLocB)
    obtain ⟨hDstV, hOutNorm, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNeMatmulSingle_sound ⟨hHPos, by omega, hKPos, hNPos⟩ hInv.1 hAM hBM hMm
    have hEval : evalDagNode vEnv (.neMatmul aId bId outId heads m k n 0 m scaleBits) =
        some ((outId, ⟨{ c := heads * m, h := 1, w := n }, fun outCh _ ni =>
          let bi := outCh.val / m
          let mi := outCh.val % m
          have hbi : bi < heads := Nat.div_lt_of_lt_mul (Nat.mul_comm heads m ▸ (outCh.isLt : outCh.val < heads * m))
          have hmi : mi < m := Nat.mod_lt _ (by omega)
          have hACh : bi * m + mi < heads * m :=
            calc bi * m + mi < bi * m + m := Nat.add_lt_add_left hmi _
              _ = (bi + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ heads * m := Nat.mul_le_mul_right m hbi
          evalNeMatmulCell k scaleBits
            (fun ki => if hki : ki < k then ta ⟨bi * m + mi, hACh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
            (fun ki => if hki : ki < k then
              have hBCh : bi * k + ki < heads * k :=
                calc bi * k + ki < bi * k + k := Nat.add_lt_add_left hki _
                  _ = (bi + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
                  _ ≤ heads * k := Nat.mul_le_mul_right k hbi
              tb ⟨bi * k + ki, hBCh⟩ ⟨0, Nat.zero_lt_one⟩ ni
            else 0x0000)⟩) :: vEnv) := by
      have hc : ({ c := heads * m, h := 1, w := k } : TensorDims) = { c := heads * m, h := 1, w := k } ∧
          ({ c := heads * k, h := 1, w := n } : TensorDims) = { c := heads * k, h := 1, w := n } ∧
          0 < heads ∧ 0 < m ∧ 0 + m ≤ m := ⟨rfl, rfl, hHPos, by omega, by omega⟩
      dsimp only [evalDagNode]; rw [htaLookup, htbLookup]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hc)]
      congr 1; congr 1; congr 1; congr 1
      funext outCh r ni
      have hCongr : ∀ (f1 f2 g1 g2 : Nat → UInt16), f1 = f2 → g1 = g2 →
          evalNeMatmulCell k scaleBits f1 g1 = evalNeMatmulCell k scaleBits f2 g2 :=
        fun _ _ _ _ hf hg => by rw [hf, hg]
      apply hCongr
      · funext ki; by_cases hki : ki < k <;> simp only [hki, ↓reduceDIte, Nat.zero_add]
      · funext ki; by_cases hki : ki < k <;> simp only [hki, ↓reduceDIte, Fin.eta]
    refine ⟨_, st', hEval, ?_, hDomExt outId { c := heads * m, h := 1, w := n } _,
      liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM (fun _ => hOutNorm) hFrame hDisjAll hStageAll,
      hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
    unfold Machine.stepTask
    simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hStep
  | constAnchor inId outId inDims =>
    rcases hNdV with ⟨hic0, hih0, hiw0, hFreshS, _⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocIn, hBody1⟩ := except_bind_ok_dag hBody
    have hLocIn := requireSome_ok_dag hLocIn; dsimp only at hBody1
    obtain ⟨_, hDimsEq, hBody2⟩ := except_bind_ok_dag hBody1
    have hDimsEq : srcD = inDims := of_decide_eq_true (guardOk_ok_dag hDimsEq)
    rcases hDimsEq.symm with rfl
    obtain ⟨_, hCls, hView⟩ := except_bind_ok_dag hBody2
    have hCls := taskKind_eq_of_beq (guardOk_ok_dag hCls)
    have ⟨_, t, htLookup, hSrcM, _⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    have hSrcM1 : RegionMatches st srcReg { c := 1, h := 1, w := 1 }
        (fun _ _ _ => t ⟨0, hic0⟩ ⟨0, hih0⟩ ⟨0, hiw0⟩) := by
      rcases hSrcM with ⟨buf, hRd, hElems⟩
      exact ⟨buf, hRd, fun ch r col => by
        have hc0 : ch.val = 0 := Nat.lt_one_iff.mp ch.isLt
        have hr0 : r.val = 0 := Nat.lt_one_iff.mp r.isLt
        have hcol0 : col.val = 0 := Nat.lt_one_iff.mp col.isLt
        rw [hc0, hr0, hcol0]
        exact hElems ⟨0, hic0⟩ ⟨0, hih0⟩ ⟨0, hiw0⟩⟩
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNeViewCopy_sound ⟨Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one⟩
        hInv.1 hSrcM1 hView
    have hEval : evalDagNode vEnv (.constAnchor inId outId inDims) =
        some ((outId, ⟨{ c := 1, h := 1, w := 1 },
          fun _ _ _ => neNorm (t ⟨0, hic0⟩ ⟨0, hih0⟩ ⟨0, hiw0⟩)⟩) :: vEnv) := by
      have hc : inDims = inDims ∧ 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w :=
        ⟨rfl, hic0, hih0, hiw0⟩
      dsimp only [evalDagNode]; rw [htLookup]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hc)]
    refine ⟨_, st', hEval, ?_, hDomExt outId { c := 1, h := 1, w := 1 } _,
      liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM
        (fun _ _ _ _ => neNorm_neNorm _) hFrame hDisjAll hStageAll,
      hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
    unfold Machine.stepTask
    simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hStep
  | slice4D inId outId inDims outDims c0 h0 w0 cStep hStep =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, hic0, hih0, hiw0, _, _, _, _, _, hCBound, hHBound, hWBound⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocIn, hBody1⟩ := except_bind_ok_dag hBody
    have hLocIn := requireSome_ok_dag hLocIn; dsimp only at hBody1
    obtain ⟨_, hDimsEq, hBody2⟩ := except_bind_ok_dag hBody1
    have hDimsEq : srcD = inDims := of_decide_eq_true (guardOk_ok_dag hDimsEq)
    rcases hDimsEq.symm with rfl
    obtain ⟨_, hNormOk, hBody3⟩ := except_bind_ok_dag hBody2; have hNormOk := guardOk_ok_dag hNormOk
    obtain ⟨_, _, hBody4⟩ := except_bind_ok_dag hBody3
    obtain ⟨_, _, hBody5⟩ := except_bind_ok_dag hBody4
    obtain ⟨_, hCanonEq, hBody6⟩ := except_bind_ok_dag hBody5; have hCanonEq := guardOk_ok_dag hCanonEq
    obtain ⟨_, hCls, hView⟩ := except_bind_ok_dag hBody6
    have hCls := taskKind_eq_of_beq (guardOk_ok_dag hCls)
    have ⟨_, t, htLookup, hSrcM, hSrcN⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    let outT : Tensor UInt16 outDims := fun ch r col =>
      have hch : c0 + ch.val * cStep < inDims.c := by
        have hle : ch.val * cStep ≤ (outDims.c - 1) * cStep := Nat.mul_le_mul_right cStep (by omega)
        omega
      have hr : h0 + r.val * hStep < inDims.h := by
        have hle : r.val * hStep ≤ (outDims.h - 1) * hStep := Nat.mul_le_mul_right hStep (by omega)
        omega
      t ⟨c0 + ch.val * cStep, hch⟩ ⟨h0 + r.val * hStep, hr⟩ ⟨w0 + col.val, by omega⟩
    let sliceSrcReg : MemRegion := {
      target := srcReg.target
      port := {
        layout := .chw
        base := srcReg.port.base + c0 * surfPlane inDims + h0 * surfRow inDims + 2 * w0
        chanStride := cStep * surfPlane inDims
        rowStride := hStep * surfRow inDims
      }
    }
    have hSliceSrcM : RegionMatches st sliceSrcReg outDims outT := by
      rcases hSrcM with ⟨buf, hRd, hElems⟩
      refine ⟨buf, hRd, fun ch r col => ?_⟩
      have hch : c0 + ch.val * cStep < inDims.c := by
        have hle : ch.val * cStep ≤ (outDims.c - 1) * cStep := Nat.mul_le_mul_right cStep (by omega)
        omega
      have hr : h0 + r.val * hStep < inDims.h := by
        have hle : r.val * hStep ≤ (outDims.h - 1) * hStep := Nat.mul_le_mul_right hStep (by omega)
        omega
      have hOffEq : sliceSrcReg.port.offset ch.val r.val col.val =
          srcReg.port.offset (c0 + ch.val * cStep) (h0 + r.val * hStep) (w0 + col.val) := by
        have hC := memRegionEquiv_offset hCanonEq hch hr (x := w0 + col.val)
        rw [hC]
        simp only [sliceSrcReg, MemPort.offset, Nat.add_mul, Nat.mul_assoc]
        omega
      rw [hOffEq]
      exact hElems ⟨c0 + ch.val * cStep, hch⟩ ⟨h0 + r.val * hStep, hr⟩ ⟨w0 + col.val, by omega⟩
    obtain ⟨hDstV, st', hStepNe, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNeViewCopy_sound ⟨hc0, hh0, hw0⟩ hInv.1 hSliceSrcM hView
    have hOutNorm : TensorNormed outDims outT := fun ch r col => hSrcN hNormOk _ _ _
    have hFunEq : (fun ch r col => neNorm (outT ch r col)) = outT :=
      funext fun ch => funext fun r => funext fun col => hOutNorm ch r col
    rw [hFunEq] at hDstM
    have hEval : evalDagNode vEnv (.slice4D inId outId inDims outDims c0 h0 w0 cStep hStep) =
        some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
      have hc : inDims = inDims ∧ c0 + (outDims.c - 1) * cStep < inDims.c ∧
          h0 + (outDims.h - 1) * hStep < inDims.h ∧ w0 + outDims.w ≤ inDims.w :=
        ⟨rfl, hCBound, hHBound, hWBound⟩
      dsimp only [evalDagNode]; rw [htLookup]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hc)]
    refine ⟨_, st', hEval, ?_, hDomExt outId outDims _,
      liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM (fun _ => hOutNorm) hFrame hDisjAll hStageAll,
      hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
    unfold Machine.stepTask
    simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hStepNe
  | cSlice _ _ _ _ _ => cases hBody
  | cConcat _ _ _ _ => cases hBody
  | hwConcat _ _ _ _ _ => cases hBody
  | matmulJoin _ _ _ _ _ _ => cases hBody

theorem runTasksFrom_append_dag (hwx : ByteArray) (info : HwxInfo) (totalTasks : Nat) :
    ∀ (start : Nat) (ts1 ts2 : List DecodedTask) (st : ProgState),
      Machine.runTasksFrom hwx info totalTasks start (ts1 ++ ts2) st =
      (Machine.runTasksFrom hwx info totalTasks start ts1 st >>=
        Machine.runTasksFrom hwx info totalTasks (start + ts1.length) ts2)
  | start, [], ts2, st => by simp [Machine.runTasksFrom, bind, Except.bind]
  | start, t :: ts1, ts2, st => by
    simp only [List.cons_append, Machine.runTasksFrom, bind, Except.bind]
    cases hStep : Machine.stepTask hwx info totalTasks start t st with
    | error e => rfl
    | ok st' =>
      have ih := runTasksFrom_append_dag hwx info totalTasks (start + 1) ts1 ts2 st'
      have hIdx : start + (t :: ts1).length = start + 1 + ts1.length := by simp; omega
      rw [hIdx]; exact ih

private theorem validateDagCSliceSubview_sound
    {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st : ProgState}
    {inId : ValueId} {inDims outDims : TensorDims} {cStart taskId : Nat}
    {subReg : MemRegion} {srcNorm : Bool}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hH : outDims.h = inDims.h) (hW : outDims.w = inDims.w) (hCB : cStart + outDims.c ≤ inDims.c)
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hVal : validateDagCSliceSubview loc inId inDims outDims cStart taskId = .ok (subReg, srcNorm)) :
    RegionValid subReg outDims ∧
    ∃ t : Tensor UInt16 inDims, lookupDagVal vEnv inId = some ⟨inDims, t⟩ ∧
      let outT : Tensor UInt16 outDims := fun ch r col =>
        t ⟨cStart + ch.val, by omega⟩ ⟨r.val, hH ▸ r.isLt⟩ ⟨col.val, hW ▸ col.isLt⟩
      RegionMatches st subReg outDims outT ∧
      (srcNorm = true → TensorNormed outDims outT) := by
  unfold validateDagCSliceSubview at hVal
  obtain ⟨⟨srcReg, srcD, srcNorm'⟩, hLocIn, hVal1⟩ := except_bind_ok_dag hVal
  have hLocIn := requireSome_ok_dag hLocIn; dsimp only at hVal1
  obtain ⟨_, hDimsEq, hVal2⟩ := except_bind_ok_dag hVal1
  have hDimsEq : srcD = inDims := of_decide_eq_true (guardOk_ok_dag hDimsEq)
  rcases hDimsEq.symm with rfl
  obtain ⟨_, hLay, hVal3⟩ := except_bind_ok_dag hVal2; have hLay := memLayout_eq_of_beq (guardOk_ok_dag hLay)
  obtain ⟨_, _, hVal4⟩ := except_bind_ok_dag hVal3
  obtain ⟨_, hCanonEq, hPure⟩ := except_bind_ok_dag hVal4
  have hCanonEq := guardOk_ok_dag hCanonEq
  cases hPure
  have ⟨hSrcV, t, htLookup, hSrcM, hSrcN⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
  have hr64 : surfRow inDims % 64 = 0 := alignUp64_dvd _
  have hp64 : surfPlane inDims % 64 = 0 := by unfold surfPlane; rw [Nat.mul_mod, hr64]; simp
  have hBase64 : srcReg.port.base % 64 = 0 := by
    have := hSrcV.2.2.2; unfold memPortStridesOk at this; rw [hLay] at this; exact this.1
  have hSubBase64 : (srcReg.port.base + cStart * surfPlane inDims) % 64 = 0 := by
    have h1 : (cStart * surfPlane inDims) % 64 = 0 := by rw [Nat.mul_mod, hp64]; simp
    omega
  have hSubV : RegionValid
      { target := srcReg.target
        port := { layout := .chw, base := srcReg.port.base + cStart * surfPlane inDims,
                  chanStride := surfPlane inDims, rowStride := surfRow inDims } } outDims :=
    ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2,
      ⟨hSubBase64, hr64, hp64, by rw [hW]; exact alignUp64_ge (2 * inDims.w), by unfold surfPlane; rw [hH]; exact Nat.le_refl _⟩⟩
  refine ⟨hSubV, t, htLookup, ?_, fun hN ch r col => hSrcN hN _ _ _⟩
  rcases hSrcM with ⟨buf, hRead, hElem⟩
  refine ⟨buf, hRead, fun ch r col => ?_⟩
  have hOffEq : (MemPort.mk .chw (srcReg.port.base + cStart * surfPlane inDims)
      (surfPlane inDims) (surfRow inDims)).offset ch.val r.val col.val =
      srcReg.port.offset (cStart + ch.val) r.val col.val := by
    have hC := memRegionEquiv_offset hCanonEq (show cStart + ch.val < inDims.c by omega) (by omega : r.val < inDims.h) (x := col.val)
    rw [hC]
    simp only [MemPort.offset, Nat.add_mul]; omega
  rw [hOffEq]
  exact hElem ⟨cStart + ch.val, by omega⟩ ⟨r.val, hH ▸ r.isLt⟩ ⟨col.val, hW ▸ col.isLt⟩

private theorem checkZeroCopyCConcatSlices_sound
    {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st : ProgState}
    {outDims : TensorDims} {parentTgt : MemTarget} {parentBase taskId : Nat}
    {buf : Surface UInt16}
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hRead : st.readBuf parentTgt = .ok buf) :
    ∀ {cOff : Nat} {inIds : List ValueId} {inDims : List TensorDims}
      {allNorm : Bool},
      inIds.length = inDims.length →
      (∀ d ∈ inDims, 0 < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w) →
      checkZeroCopyCConcatSlices loc outDims parentTgt parentBase taskId cOff inIds inDims = .ok allNorm →
      ∃ ts, lookupDagConcatInputs vEnv outDims.h outDims.w inIds inDims = some ts ∧
        (∀ (ch : Nat) (_hch : ch < cConcatSumC inDims) (r : Fin outDims.h) (col : Fin outDims.w),
          let parentPort : MemPort :=
            { layout := .chw, base := parentBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
          buf.getD (parentPort.offset (cOff + ch) r.val col.val / 2) none =
            some (evalConcatPixel outDims.h outDims.w ts ch r col) ∧
          (allNorm = true → neNorm (evalConcatPixel outDims.h outDims.w ts ch r col) =
            evalConcatPixel outDims.h outDims.w ts ch r col))
  | _, [], [], allNorm, _, _, hVal => by
    cases hVal
    exact ⟨[], rfl, fun ch hch => by simp [cConcatSumC] at hch⟩
  | _, [], _ :: _, _, hlen, _, _ => by cases hlen
  | _, _ :: _, [], _, hlen, _, _ => by cases hlen
  | cOff, v :: vs, d :: ds, allNorm, hlen, hAllD, hVal => by
    unfold checkZeroCopyCConcatSlices at hVal
    obtain ⟨⟨reg, d', normed⟩, hLocV, hVal1⟩ := except_bind_ok_dag hVal
    have hLocV := requireSome_ok_dag hLocV; dsimp only at hVal1
    obtain ⟨_, hDEq, hVal2⟩ := except_bind_ok_dag hVal1
    have hDEq : d' = d := of_decide_eq_true (guardOk_ok_dag hDEq)
    rcases hDEq.symm with rfl
    obtain ⟨_, hRegEq, hVal3⟩ := except_bind_ok_dag hVal2; have hRegEq := guardOk_ok_dag hRegEq
    obtain ⟨restNorm, hRestVal, hPure⟩ := except_bind_ok_dag hVal3; cases hPure
    have ⟨_, hhD, hwD⟩ := hAllD d (List.mem_cons_self ..)
    have ⟨_, t, htLookup, hRegM, hRegN⟩ := hInv.2 v reg d normed (lookupLoc_mem hLocV)
    obtain ⟨tsRest, hTsRest, hRestElems⟩ :=
      checkZeroCopyCConcatSlices_sound hInv hRead (by simpa using hlen)
        (fun x hx => hAllD x (List.mem_cons_of_mem _ hx)) hRestVal
    have hRegM' := memRegionEquiv_regionMatches (memRegionEquiv_symm hRegEq) hRegM
    rcases hRegM' with ⟨buf', hRead', hElem'⟩
    have hBufEq : buf' = buf := Except.ok.inj (hRead'.symm.trans hRead)
    subst hBufEq
    refine ⟨⟨d, t⟩ :: tsRest, ?_, ?_⟩
    · unfold lookupDagConcatInputs
      rw [htLookup, hTsRest]
      have hc : d.h = outDims.h ∧ d.w = outDims.w := ⟨hhD, hwD⟩
      simp [hc]
    · intro ch hch r col
      dsimp only [cConcatSumC] at hch
      by_cases hlt : ch < d.c
      · have hEvalEq : evalConcatPixel outDims.h outDims.w (⟨d, t⟩ :: tsRest) ch r col =
            t ⟨ch, hlt⟩ ⟨r.val, hhD.symm ▸ r.isLt⟩ ⟨col.val, hwD.symm ▸ col.isLt⟩ := by
          unfold evalConcatPixel
          have hc : ch < d.c ∧ outDims.h = d.h ∧ outDims.w = d.w := ⟨hlt, hhD.symm, hwD.symm⟩
          simp [hc]
        rw [hEvalEq]
        have hOffEq : (MemPort.mk .chw parentBase (surfPlane outDims) (surfRow outDims)).offset
              (cOff + ch) r.val col.val =
            (MemPort.mk .chw (parentBase + cOff * surfPlane outDims)
              (surfPlane outDims) (surfRow outDims)).offset ch r.val col.val := by
          simp only [MemPort.offset, Nat.add_mul]; omega
        dsimp only
        rw [hOffEq]
        refine ⟨hElem' ⟨ch, hlt⟩ ⟨r.val, hhD.symm ▸ r.isLt⟩ ⟨col.val, hwD.symm ▸ col.isLt⟩, fun hAN => ?_⟩
        simp only [Bool.and_eq_true] at hAN
        exact hRegN hAN.1 _ _ _
      · have hEvalEq : evalConcatPixel outDims.h outDims.w (⟨d, t⟩ :: tsRest) ch r col =
            evalConcatPixel outDims.h outDims.w tsRest (ch - d.c) r col := by
          have hc : ¬(ch < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w) := fun h => hlt h.1
          change (if h : ch < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w then
            t ⟨ch, h.1⟩ ⟨r.val, h.2.1.symm ▸ r.isLt⟩ ⟨col.val, h.2.2.symm ▸ col.isLt⟩
            else evalConcatPixel outDims.h outDims.w tsRest (ch - d.c) r col) = _
          rw [dite_eq_right_of_eq_false (eq_false hc)]
        rw [hEvalEq]
        have hIdxEq : cOff + ch = (cOff + d.c) + (ch - d.c) := by omega
        rw [hIdxEq]
        have ⟨hE, hN⟩ := hRestElems (ch - d.c) (by omega) r col
        exact ⟨hE, fun hAN => hN (by simp only [Bool.and_eq_true] at hAN; exact hAN.2)⟩

private theorem validateDagMatCConcatRest_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks : Nat}
    {vEnv : DagEnv} {loc : LiveLocMap} {outDims : TensorDims}
    {dstTgt : MemTarget} {dstBase : Nat}
    (hNotL2 : dstTgt ≠ .l2)
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) :
    ∀ {taskId cOff nextTaskId : Nat} {inIds : List ValueId} {inDims : List TensorDims}
      {tasks restTasks : List DecodedTask} {st : ProgState}
      {buf0 : Surface UInt16} {prevVal : Nat → Fin outDims.h → Fin outDims.w → UInt16},
      inIds.length = inDims.length →
      (∀ d ∈ inDims, 0 < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w) →
      LiveStateMatch out0 vEnv loc st →
      st.readBuf dstTgt = .ok buf0 →
      (∀ ch' < cOff, ∀ (r : Fin outDims.h) (col : Fin outDims.w),
        let parentPort : MemPort :=
          { layout := .chw, base := dstBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
        buf0.getD (parentPort.offset ch' r.val col.val / 2) none = some (prevVal ch' r col)) →
      validateDagMatCConcatRest info out0 loc outDims dstTgt dstBase taskId cOff inIds inDims tasks =
        .ok (nextTaskId, restTasks) →
      ∃ ts tsConsumed stFinal bufF,
        lookupDagConcatInputs vEnv outDims.h outDims.w inIds inDims = some ts ∧
        tasks = tsConsumed ++ restTasks ∧
        nextTaskId = taskId + tsConsumed.length ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        LiveStateMatch out0 vEnv loc stFinal ∧
        stFinal.readBuf dstTgt = .ok bufF ∧
        (∀ ch' < cOff, ∀ (r : Fin outDims.h) (col : Fin outDims.w),
          let parentPort : MemPort :=
            { layout := .chw, base := dstBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
          bufF.getD (parentPort.offset ch' r.val col.val / 2) none = some (prevVal ch' r col)) ∧
        (∀ ch < cConcatSumC inDims, ∀ (r : Fin outDims.h) (col : Fin outDims.w),
          let parentPort : MemPort :=
            { layout := .chw, base := dstBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
          bufF.getD (parentPort.offset (cOff + ch) r.val col.val / 2) none =
            some (evalConcatPixel outDims.h outDims.w ts ch r col)) ∧
        stFinal.inputs = st.inputs ∧
        ((∀ a sp, dstTgt ≠ .outputSurf a sp) → stFinal.outputs = st.outputs)
  | taskId, cOff, _, [], [], tasks, restTasks, st, buf0, prevVal, _, _, hInv, hRead0, hPrev, hVal => by
    cases hVal
    exact ⟨[], [], st, buf0, rfl, rfl, rfl, rfl, hInv, hRead0, hPrev,
      fun ch hch => by simp [cConcatSumC] at hch, rfl, fun _ => rfl⟩
  | _, _, _, [], _ :: _, _, _, _, _, _, hlen, _, _, _, _, _ => by cases hlen
  | _, _, _, _ :: _, [], _, _, _, _, _, hlen, _, _, _, _, _ => by cases hlen
  | _, _, _, _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, _, hVal => by cases hVal
  | taskId, cOff, nextTaskId, v :: vs, d :: ds, task :: tasks, restTasks, st, buf0, prevVal,
      hlen, hAllD, hInv, hRead0, hPrev, hVal => by
    unfold validateDagMatCConcatRest at hVal
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocV, hVal1⟩ := except_bind_ok_dag hVal
    have hLocV := requireSome_ok_dag hLocV; dsimp only at hVal1
    obtain ⟨_, hDEq, hVal2⟩ := except_bind_ok_dag hVal1
    have hDEq : srcD = d := of_decide_eq_true (guardOk_ok_dag hDEq)
    rcases hDEq.symm with rfl
    obtain ⟨_, hNormOk, hVal3⟩ := except_bind_ok_dag hVal2; have hNormOk := guardOk_ok_dag hNormOk
    obtain ⟨⟨dst, stages⟩, hViewCopy, hVal4⟩ := except_bind_ok_dag hVal3; dsimp only at hVal4
    obtain ⟨_, hDstEq, hVal5⟩ := except_bind_ok_dag hVal4; have hDstEq := guardOk_ok_dag hDstEq
    obtain ⟨_, hDisjAll, hVal6⟩ := except_bind_ok_dag hVal5
    obtain ⟨_, hStageAll, hRestVal⟩ := except_bind_ok_dag hVal6
    have ⟨hcD, hhD, hwD⟩ := hAllD d (List.mem_cons_self ..)
    have ⟨_, t, htLookup, hSrcM, hSrcN⟩ := hInv.2 v srcReg d srcNorm (lookupLoc_mem hLocV)
    obtain ⟨hDstV, st1, hStep1, hOuts1, hDstM1, hOutPres1, hFrame1⟩ :=
      validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks)
        ⟨hcD, hhD ▸ hOutPos.2.1, hwD ▸ hOutPos.2.2⟩ (hSrcN hNormOk) hInv.1 hSrcM hViewCopy
    have hDstM1' := memRegionEquiv_regionMatches (memRegionEquiv_symm hDstEq) hDstM1
    rcases hDstM1' with ⟨buf1, hRead1, hElem1⟩
    have hInv1 : LiveStateMatch out0 vEnv loc st1 := by
      refine ⟨hOuts1, fun vk rk dk nk hmk => ?_⟩
      have ⟨hrv, tk, htk, hrm, hrn⟩ := hInv.2 vk rk dk nk hmk
      exact ⟨hrv, tk, htk,
        hFrame1 rk dk tk hrv hrm (checkDisjointAll_elim hDisjAll vk rk dk nk hmk)
          (checkStageDisjointAll_elim hStageAll vk rk dk nk hmk), hrn⟩
    -- Prove `buf1` preserves all earlier channels `ch' < cOff`
    have hPrev1 : ∀ ch' < cOff, ∀ (r : Fin outDims.h) (col : Fin outDims.w),
        let parentPort : MemPort :=
          { layout := .chw, base := dstBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
        buf1.getD (parentPort.offset ch' r.val col.val / 2) none = some (prevVal ch' r col) := by
      intro ch' hch' r col
      -- Use `hOutPres1` (if outputSurf) or `hFrame1` via a synthetic `MemRegion` of 1×1×1 at `ch'`?
      -- Even cleaner: build a 1-channel `RegionMatches` or directly inspect `dstTgt`!
      have hr64 : surfRow outDims % 64 = 0 := alignUp64_dvd _
      have hp64 : surfPlane outDims % 64 = 0 := by unfold surfPlane; rw [Nat.mul_mod, hr64]; simp
      have hDstBaseEq : dst.port.base = dstBase + cOff * surfPlane outDims := (memRegionEquiv_elim hDstEq).2.2.1
      have hBase64 : dstBase % 64 = 0 := by
        have h1 : dst.port.base % 64 = 0 := by
          have := hDstV.2.2.2; unfold memPortStridesOk at this
          rw [(memRegionEquiv_elim hDstEq).2.1] at this; exact this.1
        have h2 : (cOff * surfPlane outDims) % 64 = 0 := by rw [Nat.mul_mod, hp64]; simp
        omega
      let sliceReg : MemRegion := {
        target := dstTgt
        port := { layout := .chw, base := dstBase + ch' * surfPlane outDims,
                  chanStride := surfPlane outDims, rowStride := surfRow outDims }
      }
      have hSliceBase64 : (dstBase + ch' * surfPlane outDims) % 64 = 0 := by
        have h2 : (ch' * surfPlane outDims) % 64 = 0 := by rw [Nat.mul_mod, hp64]; simp
        omega
      let sliceD : TensorDims := { c := 1, h := outDims.h, w := outDims.w }
      have hSliceV : RegionValid sliceReg sliceD :=
        ⟨by dsimp only [sliceD]; omega, hOutPos.2.1, hOutPos.2.2,
          ⟨hSliceBase64, hr64, hp64, alignUp64_ge _, Nat.le_refl _⟩⟩
      let sliceT : Tensor UInt16 sliceD := fun _ r' col' => prevVal ch' r' col'
      have hSliceM : RegionMatches st sliceReg sliceD sliceT := by
        refine ⟨buf0, hRead0, fun ch0 r' col' => ?_⟩
        have h0 : ch0.val = 0 := by have := ch0.isLt; dsimp only [sliceD] at this; omega
        have hOff : sliceReg.port.offset ch0.val r'.val col'.val =
            (MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch' r'.val col'.val := by
          simp only [sliceReg, MemPort.offset, h0, Nat.zero_mul, Nat.add_zero]
        rw [hOff]
        exact hPrev ch' hch' r' col'
      have hSliceDisj : regionDisjointFromWrite dst d sliceReg sliceD = true := by
        unfold regionDisjointFromWrite
        have hExtLe : sliceReg.port.extent 1 outDims.h outDims.w ≤ surfPlane outDims := by
          unfold MemPort.extent
          simp only [sliceReg, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
          have hrowGe : 2 * outDims.w ≤ surfRow outDims := alignUp64_ge _
          have h1 : 2 * outDims.w + (outDims.h - 1) * surfRow outDims ≤ outDims.h * surfRow outDims := by
            have hhh : outDims.h * surfRow outDims = surfRow outDims + (outDims.h - 1) * surfRow outDims := by
              cases hh : outDims.h with
              | zero => omega
              | succ h' => simp [Nat.succ_mul, Nat.add_comm]
            omega
          have hle := alignUp64_le_of_le_dvd h1 hp64
          exact hle
        have hHiLe : sliceReg.port.base + sliceReg.port.extent 1 outDims.h outDims.w ≤ dst.port.base := by
          rw [hDstBaseEq]
          have hstep : (ch' + 1) * surfPlane outDims ≤ cOff * surfPlane outDims :=
            Nat.mul_le_mul_right _ hch'
          rw [Nat.add_mul, Nat.one_mul] at hstep
          have hBaseEq : sliceReg.port.base = dstBase + ch' * surfPlane outDims := rfl
          rw [hBaseEq]
          omega
        split
        · rfl
        · simp only [Bool.or_eq_true, decide_eq_true_eq]
          exact Or.inr hHiLe
      have hSliceM1 := hFrame1 sliceReg sliceD sliceT hSliceV hSliceM hSliceDisj
        (fun hL2 => absurd hL2 hNotL2)
      rcases hSliceM1 with ⟨buf1', hRead1', hElem1'⟩
      have hEqBuf : buf1' = buf1 := Except.ok.inj (hRead1'.symm.trans hRead1)
      subst hEqBuf
      have hOff : sliceReg.port.offset 0 r.val col.val =
          (MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch' r.val col.val := by
        simp only [sliceReg, MemPort.offset, Nat.zero_mul, Nat.add_zero]
      dsimp only
      rw [← hOff]
      exact hElem1' ⟨0, by dsimp only [sliceD]; omega⟩ r col
    let nextPrev : Nat → Fin outDims.h → Fin outDims.w → UInt16 := fun ch' r col =>
      if h : ch' < cOff then prevVal ch' r col
      else if h2 : ch' - cOff < d.c then
        t ⟨ch' - cOff, h2⟩ ⟨r.val, hhD.symm ▸ r.isLt⟩ ⟨col.val, hwD.symm ▸ col.isLt⟩
      else 0x0000
    have hNextPrev : ∀ ch' < cOff + d.c, ∀ (r : Fin outDims.h) (col : Fin outDims.w),
        let parentPort : MemPort :=
          { layout := .chw, base := dstBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
        buf1.getD (parentPort.offset ch' r.val col.val / 2) none = some (nextPrev ch' r col) := by
      intro ch' hch' r col
      by_cases hlt : ch' < cOff
      · simp only [nextPrev, hlt, ↓reduceDIte]
        exact hPrev1 ch' hlt r col
      · have hlt2 : ch' - cOff < d.c := by omega
        simp only [nextPrev, hlt, hlt2, ↓reduceDIte]
        have hOffEq : (MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset
              ch' r.val col.val =
            (MemPort.mk .chw (dstBase + cOff * surfPlane outDims)
              (surfPlane outDims) (surfRow outDims)).offset (ch' - cOff) r.val col.val := by
          simp only [MemPort.offset]
          have hmul : cOff * surfPlane outDims + (ch' - cOff) * surfPlane outDims =
              ch' * surfPlane outDims := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
          omega
        rw [hOffEq]
        exact hElem1 ⟨ch' - cOff, hlt2⟩ ⟨r.val, hhD.symm ▸ r.isLt⟩ ⟨col.val, hwD.symm ▸ col.isLt⟩
    obtain ⟨tsRest, tsConsumedRest, stFinal, bufF, hTsRest, hTasksRest, hNextId, hRunRest, hInvF,
        hReadF, hPrevF, hRestF, hInF, hOutF⟩ :=
      validateDagMatCConcatRest_sound hNotL2 hOutPos (by simpa using hlen)
        (fun x hx => hAllD x (List.mem_cons_of_mem _ hx)) hInv1 hRead1 hNextPrev hRestVal
    refine ⟨⟨d, t⟩ :: tsRest, task :: tsConsumedRest, stFinal, bufF, ?_, by simp [hTasksRest],
      by simp [hNextId]; omega,
      by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
      hInvF, hReadF, ?_, ?_, hInF.trans hOutPres1.1, fun hNoOut =>
        (hOutF hNoOut).trans (hOutPres1.2.1 (fun a sp => (memRegionEquiv_elim hDstEq).1.symm ▸ hNoOut a sp))⟩
    · unfold lookupDagConcatInputs
      rw [htLookup, hTsRest]
      have hc : d.h = outDims.h ∧ d.w = outDims.w := ⟨hhD, hwD⟩
      simp [hc]
    · intro ch' hch' r col
      have h1 := hPrevF ch' (by omega) r col
      simpa [nextPrev, hch'] using h1
    · intro ch hch r col
      dsimp only [cConcatSumC] at hch
      by_cases hlt : ch < d.c
      · have hEvalEq : evalConcatPixel outDims.h outDims.w (⟨d, t⟩ :: tsRest) ch r col =
            t ⟨ch, hlt⟩ ⟨r.val, hhD.symm ▸ r.isLt⟩ ⟨col.val, hwD.symm ▸ col.isLt⟩ := by
          unfold evalConcatPixel
          have hc : ch < d.c ∧ outDims.h = d.h ∧ outDims.w = d.w := ⟨hlt, hhD.symm, hwD.symm⟩
          simp [hc]
        rw [hEvalEq]
        have h1 := hPrevF (cOff + ch) (by omega) r col
        have hnotLt : ¬(cOff + ch < cOff) := by omega
        have hsub : cOff + ch - cOff = ch := by omega
        simpa [nextPrev, hnotLt, hsub, hlt] using h1
      · have hEvalEq : evalConcatPixel outDims.h outDims.w (⟨d, t⟩ :: tsRest) ch r col =
            evalConcatPixel outDims.h outDims.w tsRest (ch - d.c) r col := by
          have hc : ¬(ch < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w) := fun h => hlt h.1
          change (if h : ch < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w then
            t ⟨ch, h.1⟩ ⟨r.val, h.2.1.symm ▸ r.isLt⟩ ⟨col.val, h.2.2.symm ▸ col.isLt⟩
            else evalConcatPixel outDims.h outDims.w tsRest (ch - d.c) r col) = _
          rw [dite_eq_right_of_eq_false (eq_false hc)]
        rw [hEvalEq]
        have hIdxEq : cOff + ch = (cOff + d.c) + (ch - d.c) := by omega
        rw [hIdxEq]
        exact hRestF (ch - d.c) (by omega) r col

private theorem hwConcat_slice_outside_earlier
    {outDims d : TensorDims} {axis dstBase axOff ch' r' col' : Nat} {dst : MemRegion}
    (hAxis : axis = 2 ∨ axis = 3)
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hDPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w)
    (hDC : d.c = outDims.c)
    (hAx2 : axis = 2 → d.w = outDims.w ∧ axOff + d.h ≤ outDims.h)
    (hAx3 : axis = 3 → d.h = outDims.h ∧ axOff % 32 = 0 ∧ axOff + d.w ≤ outDims.w)
    (hBase64 : dstBase % 64 = 0)
    (hSingStr :
      (d.h = 1 → dst.port.rowStride = alignUp (2 * d.w) 64) ∧
      (d.c = 1 → dst.port.chanStride = d.h * dst.port.rowStride))
    (hDstEq : memRegionEquiv d dst {
      target := dst.target
      port := {
        layout := .chw
        base := dstBase + (if axis == 2 then axOff * surfRow outDims else 2 * axOff)
        chanStride := surfPlane outDims
        rowStride := surfRow outDims
      }
    } = true)
    (hCh' : ch' < outDims.c) (hR' : r' < outDims.h) (hCol' : col' < outDims.w)
    (hEarlier : (if axis = 2 then r' else col') < axOff) :
    let parentPort : MemPort :=
      { layout := .chw, base := dstBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
    let b := parentPort.offset ch' r' col'
    b % 2 = 0 ∧
    dst.port.coordOf d.c d.h d.w b = none ∧
    dst.port.inWrittenRow d.c d.h d.w (dst.port.extent d.c d.h d.w) b = false := by
  intro parentPort b
  have ⟨_, hDstLay, hDstBase, hDstRowOr, hDstChanOr⟩ := memRegionEquiv_elim hDstEq
  dsimp only at hDstLay hDstBase hDstRowOr hDstChanOr
  have hr64 : surfRow outDims % 64 = 0 := alignUp64_dvd _
  have hp64 : surfPlane outDims % 64 = 0 := by unfold surfPlane; rw [Nat.mul_mod, hr64]; simp
  have hRowGe : 2 * outDims.w ≤ surfRow outDims := alignUp64_ge _
  have hColLt : 2 * col' < surfRow outDims := by omega
  have hbEv : b % 2 = 0 := by
    have h1 : (ch' * surfPlane outDims) % 2 = 0 := by
      rw [Nat.mul_mod, show surfPlane outDims % 2 = 0 by omega]; simp
    have h2 : (r' * surfRow outDims) % 2 = 0 := by
      rw [Nat.mul_mod, show surfRow outDims % 2 = 0 by omega]; simp
    dsimp only [b, parentPort, MemPort.offset]; omega
  refine ⟨hbEv, ?_⟩
  have hOfLtBase : b < dst.port.base →
      dst.port.coordOf d.c d.h d.w b = none ∧
      dst.port.inWrittenRow d.c d.h d.w (dst.port.extent d.c d.h d.w) b = false := fun hlt => by
    constructor
    · unfold MemPort.coordOf; simp [hlt]
    · unfold MemPort.inWrittenRow; rw [hDstLay]; simp [hlt]
  have hOfYGe : ¬(b < dst.port.base) →
      d.h ≤ (b - dst.port.base) % dst.port.chanStride / dst.port.rowStride →
      dst.port.coordOf d.c d.h d.w b = none ∧
      dst.port.inWrittenRow d.c d.h d.w (dst.port.extent d.c d.h d.w) b = false := fun hGeB hYGe => by
    have hNotY : ¬((b - dst.port.base) % dst.port.chanStride / dst.port.rowStride < d.h) := by omega
    constructor
    · unfold MemPort.coordOf; rw [hDstLay]; simp [hGeB, hNotY]
    · unfold MemPort.inWrittenRow; rw [hDstLay]; dsimp only
      split
      · rfl
      · have hF : decide ((b - dst.port.base) % dst.port.chanStride / dst.port.rowStride < d.h) = false :=
          decide_eq_false hNotY
        simp [hF]
  have hOfXbGe : ¬(b < dst.port.base) →
      alignUp (2 * d.w) 64 ≤ (b - dst.port.base) % dst.port.chanStride % dst.port.rowStride →
      dst.port.coordOf d.c d.h d.w b = none ∧
      dst.port.inWrittenRow d.c d.h d.w (dst.port.extent d.c d.h d.w) b = false := fun hGeB hXbGe => by
    have hRowWGe : 2 * d.w ≤ alignUp (2 * d.w) 64 := alignUp64_ge _
    have hNotX : ¬((b - dst.port.base) % dst.port.chanStride % dst.port.rowStride / 2 < d.w) := by omega
    have hNotRowX : ¬((b - dst.port.base) % dst.port.chanStride % dst.port.rowStride < alignUp (2 * d.w) 64) := by omega
    constructor
    · unfold MemPort.coordOf; rw [hDstLay]; simp [hGeB, hNotX]
    · unfold MemPort.inWrittenRow; rw [hDstLay]; dsimp only
      split
      · rfl
      · have hF : decide ((b - dst.port.base) % dst.port.chanStride % dst.port.rowStride < alignUp (2 * d.w) 64) = false :=
          decide_eq_false hNotRowX
        simp [hF]
  rcases hAxis with rfl | rfl
  · -- axis = 2 (H-concat)
    have ⟨hDW, hAxBound⟩ := hAx2 rfl
    have hrLt : r' < axOff := by simpa using hEarlier
    have hBaseEq : dst.port.base = dstBase + axOff * surfRow outDims := by simpa using hDstBase
    by_cases hCh0 : ch' = 0
    · apply hOfLtBase
      rw [hBaseEq]
      dsimp only [b, parentPort, MemPort.offset]
      rw [hCh0, Nat.zero_mul, Nat.add_zero]
      have h1 : r' * surfRow outDims + 2 * col' < (r' + 1) * surfRow outDims := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (r' + 1) * surfRow outDims ≤ axOff * surfRow outDims := Nat.mul_le_mul_right _ hrLt
      omega
    · have hChPos : 0 < ch' := Nat.pos_of_ne_zero hCh0
      have hChanEq : dst.port.chanStride = surfPlane outDims := by
        rcases hDstChanOr with hc1 | hce
        · omega
        · exact hce
      have hRowEq : dst.port.rowStride = surfRow outDims := by
        rcases hDstRowOr with hh1 | hre
        · rw [hSingStr.1 hh1, hDW]; rfl
        · exact hre
      have hChMul : ch' * surfPlane outDims = (ch' - 1) * surfPlane outDims + outDims.h * surfRow outDims := by
        have h1 : (ch' - 1 + 1) * surfPlane outDims = (ch' - 1) * surfPlane outDims + surfPlane outDims := by
          rw [Nat.add_mul, Nat.one_mul]
        rw [Nat.sub_add_cancel hChPos] at h1
        exact h1
      have hAxLePlane : axOff * surfRow outDims ≤ outDims.h * surfRow outDims :=
        Nat.mul_le_mul_right _ (by omega)
      have hGeB : ¬(b < dst.port.base) := by
        rw [hBaseEq]; dsimp only [b, parentPort, MemPort.offset]; rw [hChMul]; omega
      apply hOfYGe hGeB
      rw [hBaseEq, hChanEq, hRowEq]
      have hRowSub : outDims.h * surfRow outDims + r' * surfRow outDims - axOff * surfRow outDims =
          (outDims.h + r' - axOff) * surfRow outDims := by
        rw [← Nat.add_mul, ← Nat.sub_mul]
      have hDiff : b - (dstBase + axOff * surfRow outDims) =
          (ch' - 1) * surfPlane outDims + ((outDims.h + r' - axOff) * surfRow outDims + 2 * col') := by
        dsimp only [b, parentPort, MemPort.offset]; rw [hChMul]
        have hA : dstBase + ((ch' - 1) * surfPlane outDims + outDims.h * surfRow outDims) + r' * surfRow outDims + 2 * col' -
            (dstBase + axOff * surfRow outDims) =
            (ch' - 1) * surfPlane outDims + (outDims.h * surfRow outDims + r' * surfRow outDims - axOff * surfRow outDims) + 2 * col' := by
          omega
        rw [hA, hRowSub]; omega
      have hRemLt : (outDims.h + r' - axOff) * surfRow outDims + 2 * col' < surfPlane outDims := by
        unfold surfPlane
        have h1 : (outDims.h + r' - axOff) * surfRow outDims + 2 * col' < (outDims.h + r' - axOff + 1) * surfRow outDims := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (outDims.h + r' - axOff + 1) * surfRow outDims ≤ outDims.h * surfRow outDims :=
          Nat.mul_le_mul_right _ (by omega)
        exact Nat.lt_of_lt_of_le h1 h2
      have ⟨_, hmC⟩ := div_mod_linear (a := ch' - 1) hRemLt
      have ⟨hdR, _⟩ := div_mod_linear (a := outDims.h + r' - axOff) hColLt
      rw [hDiff, hmC, hdR]; omega
  · -- axis = 3 (W-concat)
    have ⟨hDH, hAxMod, hAxBound⟩ := hAx3 rfl
    have hcolLt : col' < axOff := by simpa using hEarlier
    have hBaseEq : dst.port.base = dstBase + 2 * axOff := by simpa using hDstBase
    have h2AxLe : 2 * axOff + 2 * d.w ≤ surfRow outDims := by omega
    have hRemRowDvd : (surfRow outDims - 2 * axOff) % 64 = 0 := by omega
    have hAlLe : alignUp (2 * d.w) 64 ≤ surfRow outDims - 2 * axOff :=
      alignUp64_le_of_le_dvd (by omega) hRemRowDvd
    let xb := surfRow outDims - 2 * axOff + 2 * col'
    have hXbGe : alignUp (2 * d.w) 64 ≤ xb := by dsimp only [xb]; omega
    have hXbLt : xb < surfRow outDims := by dsimp only [xb]; omega
    by_cases hBoth0 : ch' = 0 ∧ r' = 0
    · apply hOfLtBase
      rw [hBaseEq]
      dsimp only [b, parentPort, MemPort.offset]
      rw [hBoth0.1, hBoth0.2]; simp; omega
    · by_cases hrPos : 0 < r'
      · have hRowEq : dst.port.rowStride = surfRow outDims := by
          rcases hDstRowOr with hh1 | hre
          · omega
          · exact hre
        have hChanEq : dst.port.chanStride = surfPlane outDims := by
          rcases hDstChanOr with hc1 | hce
          · rw [hSingStr.2 hc1, hDH, hRowEq]; rfl
          · exact hce
        have hRMul : r' * surfRow outDims = (r' - 1) * surfRow outDims + surfRow outDims := by
          have h1 : (r' - 1 + 1) * surfRow outDims = (r' - 1) * surfRow outDims + surfRow outDims := by
            rw [Nat.add_mul, Nat.one_mul]
          rwa [Nat.sub_add_cancel hrPos] at h1
        have hGeB : ¬(b < dst.port.base) := by
          rw [hBaseEq]; dsimp only [b, parentPort, MemPort.offset]; rw [hRMul]; omega
        apply hOfXbGe hGeB
        rw [hBaseEq, hChanEq, hRowEq]
        have hDiff : b - (dstBase + 2 * axOff) =
            ch' * surfPlane outDims + ((r' - 1) * surfRow outDims + xb) := by
          dsimp only [b, parentPort, MemPort.offset, xb]; rw [hRMul]; omega
        have hRemLt : (r' - 1) * surfRow outDims + xb < surfPlane outDims := by
          unfold surfPlane
          have h1 : (r' - 1) * surfRow outDims + xb < (r' - 1 + 1) * surfRow outDims := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have h2 : (r' - 1 + 1) * surfRow outDims ≤ outDims.h * surfRow outDims :=
            Nat.mul_le_mul_right _ (by omega)
          exact Nat.lt_of_lt_of_le h1 h2
        have ⟨_, hmC⟩ := div_mod_linear (a := ch') hRemLt
        have ⟨_, hmR⟩ := div_mod_linear (a := r' - 1) hXbLt
        rw [hDiff, hmC, hmR]; exact hXbGe
      · have hr0 : r' = 0 := by omega
        have hChPos : 0 < ch' := by omega
        have hChanEq : dst.port.chanStride = surfPlane outDims := by
          rcases hDstChanOr with hc1 | hce
          · omega
          · exact hce
        have hChMul : ch' * surfPlane outDims = (ch' - 1) * surfPlane outDims +
            ((outDims.h - 1) * surfRow outDims + surfRow outDims) := by
          have h1 : (ch' - 1 + 1) * surfPlane outDims = (ch' - 1) * surfPlane outDims + surfPlane outDims := by
            rw [Nat.add_mul, Nat.one_mul]
          rw [Nat.sub_add_cancel hChPos] at h1
          have h2 : (outDims.h - 1 + 1) * surfRow outDims = (outDims.h - 1) * surfRow outDims + surfRow outDims := by
            rw [Nat.add_mul, Nat.one_mul]
          rw [Nat.sub_add_cancel hOutPos.2.1] at h2
          rw [h1]; unfold surfPlane; rw [h2]
        have hGeB : ¬(b < dst.port.base) := by
          rw [hBaseEq]; dsimp only [b, parentPort, MemPort.offset]; rw [hChMul]; omega
        have hDiff : b - (dstBase + 2 * axOff) =
            (ch' - 1) * surfPlane outDims + ((outDims.h - 1) * surfRow outDims + xb) := by
          dsimp only [b, parentPort, MemPort.offset, xb]; rw [hr0, Nat.zero_mul, Nat.add_zero, hChMul]; omega
        have hRemLt : (outDims.h - 1) * surfRow outDims + xb < surfPlane outDims := by
          unfold surfPlane
          have h1 : (outDims.h - 1) * surfRow outDims + xb < (outDims.h - 1 + 1) * surfRow outDims := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          rw [Nat.sub_add_cancel hOutPos.2.1] at h1; exact h1
        have ⟨_, hmC⟩ := div_mod_linear (a := ch' - 1) hRemLt
        by_cases hH1 : d.h = 1
        · apply hOfYGe hGeB
          rw [hBaseEq, hChanEq, hDiff, hmC, hSingStr.1 hH1]
          have hOutH1 : outDims.h = 1 := by omega
          rw [hOutH1, Nat.sub_self, Nat.zero_mul, Nat.zero_add, hH1]
          have hRowWPos : 0 < alignUp (2 * d.w) 64 := Nat.lt_of_lt_of_le (by omega) (alignUp64_ge _)
          exact (Nat.le_div_iff_mul_le hRowWPos).mpr (by simpa using hXbGe)
        · apply hOfXbGe hGeB
          have hRowEq : dst.port.rowStride = surfRow outDims := by
            rcases hDstRowOr with hh1 | hre
            · exact absurd hh1 hH1
            · exact hre
          rw [hBaseEq, hChanEq, hRowEq, hDiff, hmC]
          have ⟨_, hmR⟩ := div_mod_linear (a := outDims.h - 1) hXbLt
          rw [hmR]; exact hXbGe

private theorem validateDagMatHwConcatRest_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks : Nat}
    {vEnv : DagEnv} {loc : LiveLocMap} {outDims : TensorDims} {axis : Nat}
    {dstTgt : MemTarget} {dstBase : Nat}
    (hAxis : axis = 2 ∨ axis = 3)
    (hNotL2 : dstTgt ≠ .l2)
    (hBase64 : dstBase % 64 = 0)
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) :
    ∀ {taskId axOff nextTaskId : Nat} {inIds : List ValueId} {inDims : List TensorDims}
      {tasks restTasks : List DecodedTask} {st : ProgState}
      {buf0 : Surface UInt16} {prevVal : Fin outDims.c → Fin outDims.h → Fin outDims.w → UInt16},
      inIds.length = inDims.length →
      (∀ d ∈ inDims, 0 < d.c ∧ 0 < d.h ∧ 0 < d.w ∧ d.c = outDims.c ∧
        (axis = 2 → d.w = outDims.w) ∧ (axis = 3 → d.h = outDims.h)) →
      axOff + hwConcatSumAxis axis inDims ≤ (if axis = 2 then outDims.h else outDims.w) →
      (axis = 3 → wConcatPrefixAligned axOff inDims = true) →
      LiveStateMatch out0 vEnv loc st →
      st.readBuf dstTgt = .ok buf0 →
      (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        (if axis = 2 then r.val else col.val) < axOff →
        let parentPort : MemPort :=
          { layout := .chw, base := dstBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
        buf0.getD (parentPort.offset ch.val r.val col.val / 2) none = some (prevVal ch r col)) →
      validateDagMatHwConcatRest info out0 loc outDims axis dstTgt dstBase taskId axOff inIds inDims tasks =
        .ok (nextTaskId, restTasks) →
      ∃ ts tsConsumed stFinal bufF,
        lookupDagHwConcatInputs vEnv axis outDims inIds inDims = some ts ∧
        tasks = tsConsumed ++ restTasks ∧
        nextTaskId = taskId + tsConsumed.length ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        LiveStateMatch out0 vEnv loc stFinal ∧
        stFinal.readBuf dstTgt = .ok bufF ∧
        (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
          (if axis = 2 then r.val else col.val) < axOff →
          let parentPort : MemPort :=
            { layout := .chw, base := dstBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
          bufF.getD (parentPort.offset ch.val r.val col.val / 2) none = some (prevVal ch r col)) ∧
        (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
          axOff ≤ (if axis = 2 then r.val else col.val) →
          (if axis = 2 then r.val else col.val) < axOff + hwConcatSumAxis axis inDims →
          let parentPort : MemPort :=
            { layout := .chw, base := dstBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
          bufF.getD (parentPort.offset ch.val r.val col.val / 2) none =
            some (evalHwConcatPixel axis outDims ts ch r col ((if axis = 2 then r.val else col.val) - axOff))) ∧
        (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) (coord : Nat),
          neNorm (evalHwConcatPixel axis outDims ts ch r col coord) =
            evalHwConcatPixel axis outDims ts ch r col coord) ∧
        stFinal.inputs = st.inputs ∧
        ((∀ a sp, dstTgt ≠ .outputSurf a sp) → stFinal.outputs = st.outputs)
  | taskId, axOff, _, [], [], tasks, restTasks, st, buf0, prevVal, _, _, _, _, hInv, hRead0, hPrev, hVal => by
    cases hVal
    exact ⟨[], [], st, buf0, rfl, rfl, rfl, rfl, hInv, hRead0, hPrev,
      (fun _ _ _ h1 h2 => by simp [hwConcatSumAxis] at h2; omega),
      (fun _ _ _ _ => by unfold evalHwConcatPixel; decide), rfl, fun _ => rfl⟩
  | _, _, _, [], _ :: _, _, _, _, _, _, hlen, _, _, _, _, _, _, _ => by cases hlen
  | _, _, _, _ :: _, [], _, _, _, _, _, hlen, _, _, _, _, _, _, _ => by cases hlen
  | _, _, _, _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, hVal => by cases hVal
  | taskId, axOff, nextTaskId, v :: vs, d :: ds, task :: tasks, restTasks, st, buf0, prevVal,
      hlen, hAllD, hSumLe, hWAlign, hInv, hRead0, hPrev, hVal => by
    unfold validateDagMatHwConcatRest at hVal
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocV, hVal1⟩ := except_bind_ok_dag hVal
    have hLocV := requireSome_ok_dag hLocV; dsimp only at hVal1
    obtain ⟨_, hDEq, hVal2⟩ := except_bind_ok_dag hVal1
    have hDEq : srcD = d := of_decide_eq_true (guardOk_ok_dag hDEq)
    rcases hDEq.symm with rfl
    obtain ⟨_, hNormOk, hVal3⟩ := except_bind_ok_dag hVal2; have hNormOk := guardOk_ok_dag hNormOk
    obtain ⟨_, hNodupB, hVal4⟩ := except_bind_ok_dag hVal3; have hNodupB := guardOk_ok_dag hNodupB
    obtain ⟨_, hClsRaw, hVal5⟩ := except_bind_ok_dag hVal4; have hCls := taskKind_eq_of_beq (guardOk_ok_dag hClsRaw)
    obtain ⟨⟨dst, stages⟩, hViewCopy, hVal6⟩ := except_bind_ok_dag hVal5; dsimp only at hVal6
    obtain ⟨_, hDstEq, hVal7⟩ := except_bind_ok_dag hVal6; have hDstEq := guardOk_ok_dag hDstEq
    obtain ⟨_, hDisjAll, hVal8⟩ := except_bind_ok_dag hVal7
    obtain ⟨_, hStageAll, hRestVal⟩ := except_bind_ok_dag hVal8
    have ⟨hcD, hhD, hwD, hDC, hDW2, hDH3⟩ := hAllD d (List.mem_cons_self ..)
    have ⟨_, t, htLookup, hSrcM, hSrcN⟩ := hInv.2 v srcReg d srcNorm (lookupLoc_mem hLocV)
    obtain ⟨hDstV, hSingStr, st1, hStepNe, hOuts1, hDstM1, hOutPres1, hTgtPres1, hFrame1⟩ :=
      validateDagNeViewCopy_sound_exact ⟨hcD, hhD, hwD⟩ hInv.1 hSrcM hViewCopy
    have hFunEq : (fun ch r col => neNorm (t ch r col)) = t :=
      funext fun ch => funext fun r => funext fun col => hSrcN hNormOk ch r col
    rw [hFunEq] at hDstM1
    have hStep1 : Machine.stepTask hwx info totalTasks taskId task st = .ok st1 := by
      unfold Machine.stepTask
      simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact hStepNe
    have hDstTgtEq : dst.target = dstTgt := (memRegionEquiv_elim hDstEq).1
    have hDstM1' := memRegionEquiv_regionMatches (memRegionEquiv_symm hDstEq) hDstM1
    rcases hDstM1' with ⟨buf1, hRead1, hElem1⟩
    have hInv1 : LiveStateMatch out0 vEnv loc st1 := by
      refine ⟨hOuts1, fun vk rk dk nk hmk => ?_⟩
      have ⟨hrv, tk, htk, hrm, hrn⟩ := hInv.2 vk rk dk nk hmk
      exact ⟨hrv, tk, htk,
        hFrame1 rk dk tk hrv hrm (checkDisjointAll_elim hDisjAll vk rk dk nk hmk)
          (checkStageDisjointAll_elim hStageAll vk rk dk nk hmk), hrn⟩
    have hAx2B : axis = 2 → d.w = outDims.w ∧ axOff + d.h ≤ outDims.h := fun h2 => by
      have hSum2 : axOff + (d.h + hwConcatSumAxis 2 ds) ≤ outDims.h := by
        simpa [h2, hwConcatSumAxis] using hSumLe
      exact ⟨hDW2 h2, by omega⟩
    have hAx3B : axis = 3 → d.h = outDims.h ∧ axOff % 32 = 0 ∧ axOff + d.w ≤ outDims.w := fun h3 => by
      have hSum3 : axOff + (d.w + hwConcatSumAxis 3 ds) ≤ outDims.w := by
        simpa [h3, hwConcatSumAxis] using hSumLe
      have hWA := hWAlign h3
      unfold wConcatPrefixAligned at hWA
      simp only [Bool.and_eq_true, beq_iff_eq] at hWA
      exact ⟨hDH3 h3, hWA.1, by omega⟩
    have hPrev1 : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        (if axis = 2 then r.val else col.val) < axOff →
        let parentPort : MemPort :=
          { layout := .chw, base := dstBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
        buf1.getD (parentPort.offset ch.val r.val col.val / 2) none = some (prevVal ch r col) := by
      intro ch r col hEar
      have ⟨hbEv, hCoord, hRow⟩ := hwConcat_slice_outside_earlier hAxis hOutPos ⟨hcD, hhD, hwD⟩ hDC
        hAx2B hAx3B hBase64 (hSingStr (hDstTgtEq.symm ▸ hNotL2))
        (by simpa [hDstTgtEq] using hDstEq) ch.isLt r.isLt col.isLt hEar
      have hEqBuf := hTgtPres1 buf0 buf1 (hDstTgtEq.symm ▸ hRead0) (hDstTgtEq.symm ▸ hRead1)
        (hDstTgtEq.symm ▸ hNotL2) _ hbEv hCoord hRow
      dsimp only
      rw [hEqBuf]
      exact hPrev ch r col hEar
    let step := if axis == 2 then d.h else d.w
    have hStepEq : step = if axis = 2 then d.h else d.w := by
      rcases hAxis with rfl | rfl <;> rfl
    let nextPrev : Fin outDims.c → Fin outDims.h → Fin outDims.w → UInt16 := fun ch r col =>
      if h : (if axis = 2 then r.val else col.val) < axOff then prevVal ch r col
      else if h2 : axis = 2 then
        if hlt : r.val - axOff < d.h then
          t ⟨ch.val, hDC.symm ▸ ch.isLt⟩ ⟨r.val - axOff, hlt⟩ ⟨col.val, (hDW2 h2).symm ▸ col.isLt⟩
        else 0x0000
      else
        have h3 : axis = 3 := by rcases hAxis with ha | ha; exact absurd ha h2; exact ha
        if hlt : col.val - axOff < d.w then
          t ⟨ch.val, hDC.symm ▸ ch.isLt⟩ ⟨r.val, (hDH3 h3).symm ▸ r.isLt⟩ ⟨col.val - axOff, hlt⟩
        else 0x0000
    have hNextPrev : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        (if axis = 2 then r.val else col.val) < axOff + step →
        let parentPort : MemPort :=
          { layout := .chw, base := dstBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
        buf1.getD (parentPort.offset ch.val r.val col.val / 2) none = some (nextPrev ch r col) := by
      intro ch r col hLtStep
      by_cases hEar : (if axis = 2 then r.val else col.val) < axOff
      · simp only [nextPrev, hEar, ↓reduceDIte]
        exact hPrev1 ch r col hEar
      · simp only [nextPrev, hEar, ↓reduceDIte]
        rcases hAxis with rfl | rfl
        · simp only [↓reduceDIte, step, beq_self_eq_true, ↓reduceIte] at hEar hLtStep ⊢
          have hlt : r.val - axOff < d.h := by omega
          simp only [hlt, ↓reduceDIte]
          have hOffEq : (MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val =
              (MemPort.mk .chw (dstBase + axOff * surfRow outDims) (surfPlane outDims) (surfRow outDims)).offset
                ch.val (r.val - axOff) col.val := by
            simp only [MemPort.offset]
            have hmul : axOff * surfRow outDims + (r.val - axOff) * surfRow outDims = r.val * surfRow outDims := by
              rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
            omega
          rw [hOffEq]
          exact hElem1 ⟨ch.val, hDC.symm ▸ ch.isLt⟩ ⟨r.val - axOff, hlt⟩ ⟨col.val, (hDW2 rfl).symm ▸ col.isLt⟩
        · simp only [show ((3 : Nat) = 2) = False by decide, ↓reduceDIte, step,
            show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hEar hLtStep ⊢
          have hlt : col.val - axOff < d.w := by omega
          simp only [hlt, ↓reduceDIte]
          have hOffEq : (MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val =
              (MemPort.mk .chw (dstBase + 2 * axOff) (surfPlane outDims) (surfRow outDims)).offset
                ch.val r.val (col.val - axOff) := by
            simp only [MemPort.offset]; omega
          rw [hOffEq]
          exact hElem1 ⟨ch.val, hDC.symm ▸ ch.isLt⟩ ⟨r.val, (hDH3 rfl).symm ▸ r.isLt⟩ ⟨col.val - axOff, hlt⟩
    have hSumRest : (axOff + step) + hwConcatSumAxis axis ds ≤ (if axis = 2 then outDims.h else outDims.w) := by
      rcases hAxis with rfl | rfl
      · simp only [hwConcatSumAxis, beq_self_eq_true, ↓reduceIte, step] at hSumLe ⊢; omega
      · simp only [hwConcatSumAxis, show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true,
          ↓reduceIte, step] at hSumLe ⊢; omega
    have hWAlignRest : axis = 3 → wConcatPrefixAligned (axOff + step) ds = true := fun h3 => by
      have hWA := hWAlign h3
      unfold wConcatPrefixAligned at hWA
      simp only [Bool.and_eq_true] at hWA
      simpa [step, h3] using hWA.2
    obtain ⟨tsRest, tsConsumedRest, stFinal, bufF, hTsRest, hTasksRest, hNextId, hRunRest, hInvF,
        hReadF, hPrevF, hRestF, hNormRest, hInF, hOutF⟩ :=
      validateDagMatHwConcatRest_sound (hwx := hwx) (totalTasks := totalTasks)
        hAxis hNotL2 hBase64 hOutPos (by simpa using hlen)
        (fun x hx => hAllD x (List.mem_cons_of_mem _ hx)) hSumRest hWAlignRest hInv1 hRead1 hNextPrev hRestVal
    have hEvalCur : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) (coord : Nat),
        evalHwConcatPixel axis outDims (⟨d, t⟩ :: tsRest) ch r col coord =
        if h2 : axis = 2 then
          if hlt : coord < d.h then
            t ⟨ch.val, hDC.symm ▸ ch.isLt⟩ ⟨coord, hlt⟩ ⟨col.val, (hDW2 h2).symm ▸ col.isLt⟩
          else evalHwConcatPixel axis outDims tsRest ch r col (coord - d.h)
        else
          have h3 : axis = 3 := by rcases hAxis with ha | ha; exact absurd ha h2; exact ha
          if hlt : coord < d.w then
            t ⟨ch.val, hDC.symm ▸ ch.isLt⟩ ⟨r.val, (hDH3 h3).symm ▸ r.isLt⟩ ⟨coord, hlt⟩
          else evalHwConcatPixel axis outDims tsRest ch r col (coord - d.w) := by
      intro ch r col coord
      conv => lhs; unfold evalHwConcatPixel
      rcases hAxis with rfl | rfl
      · simp only [↓reduceIte, ↓reduceDIte]
        by_cases hlt : coord < d.h
        · have hc : coord < d.h ∧ d.c = outDims.c ∧ d.w = outDims.w := ⟨hlt, hDC, hDW2 rfl⟩
          simp [hc]
        · simp [hlt]
      · simp only [↓reduceIte, show ((3 : Nat) = 2) = False by decide, ↓reduceDIte]
        by_cases hlt : coord < d.w
        · have hc : coord < d.w ∧ d.c = outDims.c ∧ d.h = outDims.h := ⟨hlt, hDC, hDH3 rfl⟩
          simp [hc]
        · simp [hlt]
    refine ⟨⟨d, t⟩ :: tsRest, task :: tsConsumedRest, stFinal, bufF, ?_, by simp [hTasksRest],
      by simp [hNextId]; omega,
      by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
      hInvF, hReadF, ?_, ?_, ?_, hInF.trans hOutPres1.1, fun hNoOut =>
        (hOutF hNoOut).trans (hOutPres1.2.1 (fun a sp => hDstTgtEq.symm ▸ hNoOut a sp))⟩
    · unfold lookupDagHwConcatInputs
      rw [htLookup, hTsRest]
      have hc : d = d ∧ d.c = outDims.c ∧ (if axis = 2 then d.w = outDims.w else d.h = outDims.h) := by
        rcases hAxis with rfl | rfl
        · exact ⟨rfl, hDC, by simpa using hDW2 rfl⟩
        · exact ⟨rfl, hDC, by simpa using hDH3 rfl⟩
      simp [hc]
    · intro ch r col hEar
      have h1 := hPrevF ch r col (by omega)
      simpa [nextPrev, hEar] using h1
    · intro ch r col hGe hLt
      rw [hEvalCur]
      by_cases hInCur : (if axis = 2 then r.val else col.val) < axOff + step
      · have h1 := hPrevF ch r col hInCur
        have hNotEar : ¬((if axis = 2 then r.val else col.val) < axOff) := by omega
        rcases hAxis with rfl | rfl
        · simp only [↓reduceDIte, ↓reduceIte, step, beq_self_eq_true] at hGe hInCur hNotEar h1 ⊢
          have hlt : r.val - axOff < d.h := by omega
          simpa [nextPrev, hNotEar, hlt] using h1
        · simp only [show ((3 : Nat) = 2) = False by decide, ↓reduceDIte, step,
            show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hGe hInCur hNotEar h1 ⊢
          have hlt : col.val - axOff < d.w := by omega
          simpa [nextPrev, hNotEar, hlt] using h1
      · have h2 := hRestF ch r col (by omega) (by
          rcases hAxis with rfl | rfl <;> simp [hwConcatSumAxis, step] at hLt ⊢ <;> omega)
        rcases hAxis with rfl | rfl
        · simp only [↓reduceDIte, ↓reduceIte, step, beq_self_eq_true] at hGe hInCur h2 ⊢
          have hNotLt : ¬(r.val - axOff < d.h) := by omega
          have hSubEq : r.val - (axOff + d.h) = r.val - axOff - d.h := by omega
          simpa [hNotLt, hSubEq] using h2
        · simp only [show ((3 : Nat) = 2) = False by decide, ↓reduceDIte, step,
            show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hGe hInCur h2 ⊢
          have hNotLt : ¬(col.val - axOff < d.w) := by omega
          have hSubEq : col.val - (axOff + d.w) = col.val - axOff - d.w := by omega
          simpa [hNotLt, hSubEq] using h2
    · intro ch r col coord
      rw [hEvalCur]
      rcases hAxis with rfl | rfl
      · simp only [↓reduceDIte]
        split
        · exact hSrcN hNormOk _ _ _
        · exact hNormRest ch r col (coord - d.h)
      · simp only [show ((3 : Nat) = 2) = False by decide, ↓reduceDIte]
        split
        · exact hSrcN hNormOk _ _ _
        · exact hNormRest ch r col (coord - d.w)

-- ============================================================================
-- 3b. SOK Channel-Split Dense Conv Soundness (Pattern 1A & Pattern 1B)
-- ============================================================================

private theorem array_extract_getD {α : Type} (arr : Array α) (lo hi idx : Nat) (d : α)
    (hHi : hi ≤ arr.size) (hIdx : idx < hi - lo) :
    (arr.extract lo hi).getD idx d = arr.getD (lo + idx) d := by
  have hSz : (arr.extract lo hi).size = hi - lo := by
    rw [Array.size_extract]; omega
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega)]
  simp [Array.getElem_extract]

/-- Every collected SOK output slice `(r, sd, c0)` is valid and matches the corresponding
    channel slice `[c0, c0 + sd.c)` of `fullOutT` in `st`. -/
def SokSlicesMatch (st : ProgState) (outDims : TensorDims) (fullOutT : Tensor UInt16 outDims)
    (slices : List (MemRegion × TensorDims × Nat)) : Prop :=
  ∀ r sd c0, (r, sd, c0) ∈ slices →
    ∃ (hH : sd.h = outDims.h) (hW : sd.w = outDims.w) (_hC : 0 < sd.c) (hBound : c0 + sd.c ≤ outDims.c),
      RegionValid r sd ∧
      RegionMatches st r sd (fun ch row col =>
        fullOutT ⟨c0 + ch.val, by have := ch.isLt; omega⟩
          ⟨row.val, hH ▸ row.isLt⟩
          ⟨col.val, hW ▸ col.isLt⟩)

/-- Contiguous partition of channel interval `[lo, hi)` by a list of SOK slices. -/
def SokPartition : Nat → Nat → List (MemRegion × TensorDims × Nat) → Prop
  | lo, hi, [] => lo = hi
  | lo, hi, (_, sd, c0) :: rest =>
    c0 = lo ∧ 0 < sd.c ∧ c0 + sd.c ≤ hi ∧ SokPartition (c0 + sd.c) hi rest

private theorem sokPartition_snoc :
    ∀ {lo mid hi : Nat} {xs : List (MemRegion × TensorDims × Nat)} {r : MemRegion} {sd : TensorDims},
      SokPartition lo mid xs → 0 < sd.c → mid + sd.c = hi →
      SokPartition lo hi (xs ++ [(r, sd, mid)])
  | lo, mid, hi, [], _, _, hP, hc, hEq => by
    dsimp only [SokPartition] at hP ⊢
    subst hP; exact ⟨rfl, hc, by omega, hEq⟩
  | lo, mid, hi, (r0, sd0, c0) :: rest, r, sd, ⟨h1, h2, h3, hRest⟩, hc, hEq => by
    exact ⟨h1, h2, by omega, sokPartition_snoc hRest hc hEq⟩

private theorem sokPartition_mem_of_lt :
    ∀ {lo hi : Nat} {xs : List (MemRegion × TensorDims × Nat)} {ch : Nat},
      SokPartition lo hi xs → lo ≤ ch → ch < hi →
      ∃ r sd c0, (r, sd, c0) ∈ xs ∧ c0 ≤ ch ∧ ch < c0 + sd.c
  | _, _, [], _, hP, hLo, hHi => by dsimp only [SokPartition] at hP; omega
  | _, _, (r0, sd0, c0) :: rest, ch, ⟨h1, h2, h3, hRest⟩, hLo, hHi => by
    by_cases hlt : ch < c0 + sd0.c
    · exact ⟨r0, sd0, c0, List.mem_cons_self .., by omega, hlt⟩
    · obtain ⟨r, sd, c, hm, hL, hU⟩ := sokPartition_mem_of_lt hRest (by omega) hHi
      exact ⟨r, sd, c, List.mem_cons_of_mem _ hm, hL, hU⟩

private theorem forIn_except_guard_list {α : Type} (p : α → Bool) (msg : α → String) :
    ∀ (xs : List α),
      forIn xs () (fun x _ => do guardOk (p x) (msg x); pure (ForInStep.yield ())) = .ok () →
      ∀ x ∈ xs, p x = true
  | [], _, _, hm => by cases hm
  | x :: rest, hOk, y, hm => by
    simp only [List.forIn_cons] at hOk
    obtain ⟨step, hStep, hRest⟩ := except_bind_ok_dag hOk
    obtain ⟨_, hP, hPure⟩ := except_bind_ok_dag hStep
    cases hPure
    dsimp only at hRest
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact guardOk_ok_dag hP
    · exact forIn_except_guard_list p msg rest hRest y hm'

private theorem shiftBiasWordsList?_props {sh : UInt16} :
    ∀ {ws us : List UInt16}, shiftBiasWordsList? sh ws = some us →
      us.length = ws.length ∧
      ∀ i (hi : i < ws.length), shiftBiasWord? sh ws[i] = us[i]?
  | [], _, h => by cases h; exact ⟨rfl, fun _ hi => absurd hi (by simp)⟩
  | w :: ws, us, h => by
    unfold shiftBiasWordsList? at h
    cases hw : shiftBiasWord? sh w with
    | none => simp [hw] at h
    | some u =>
      cases hws : shiftBiasWordsList? sh ws with
      | none => simp [hw, hws] at h
      | some us' =>
        simp only [hw, hws, Option.some.injEq] at h; subst h
        have ⟨hlen, hget⟩ := shiftBiasWordsList?_props hws
        refine ⟨by simp [hlen], fun i hi => ?_⟩
        cases i with
        | zero => exact hw
        | succ i' => exact hget i' (by simpa using hi)

private theorem shiftBiasWordsList?_of_forall {sh : UInt16} :
    ∀ {ws : List UInt16} {f : Nat → UInt16},
      (∀ i (hi : i < ws.length), shiftBiasWord? sh ws[i] = some (f i)) →
      ∃ us : List UInt16, shiftBiasWordsList? sh ws = some us ∧
        us.length = ws.length ∧
        ∀ i, i < ws.length → us[i]? = some (f i)
  | [], _, _ => ⟨[], rfl, rfl, fun _ hi => absurd hi (by simp)⟩
  | w :: ws, f, hall => by
    have h0 : shiftBiasWord? sh w = some (f 0) := hall 0 (by simp)
    obtain ⟨us', hws, hlen, hget⟩ := shiftBiasWordsList?_of_forall (ws := ws) (f := fun j => f (j + 1))
      fun j hj => hall (j + 1) (by simpa using hj)
    refine ⟨f 0 :: us', by unfold shiftBiasWordsList?; simp [h0, hws], by simp [hlen], fun i hi => ?_⟩
    cases i with
    | zero => rfl
    | succ i' => exact hget i' (by simpa using hi)

private theorem effectiveConvBias?_slice {cout cOff dc : Nat}
    {bias? : Option (Array UInt16)} {act : ConvActDesc} {effBias? : Option (Array UInt16)}
    (hEff : effectiveConvBias? cout bias? act = some effBias?)
    (hBSz : ∀ b, bias? = some b → b.size = cout)
    (hBound : cOff + dc ≤ cout) :
    ∃ sliceEffBias?,
      effectiveConvBias? dc (bias?.map fun b => b.extract cOff (cOff + dc)) act = some sliceEffBias? ∧
      ∀ ch, ch < dc →
        (match (generalizing := false) sliceEffBias? with | none => 0x0000 | some b => b.getD ch 0x0000) =
        (match (generalizing := false) effBias? with | none => 0x0000 | some b => b.getD (cOff + ch) 0x0000) := by
  unfold effectiveConvBias? at hEff ⊢
  cases hSh : act.inputShift? with
  | none =>
    simp only [hSh, Option.some.injEq] at hEff ⊢
    subst hEff
    refine ⟨bias?.map fun b => b.extract cOff (cOff + dc), rfl, fun ch hch => ?_⟩
    cases hbi : bias? with
    | none => rfl
    | some b =>
      simp only [Option.map_some]
      have hBSz' := hBSz b hbi
      exact array_extract_getD b cOff (cOff + dc) ch 0x0000 (by omega) (by omega)
  | some sh =>
    simp only [hSh] at hEff ⊢
    cases hFin : f16IsFinite sh with
    | false => simp [hFin] at hEff
    | true =>
      simp only [hFin, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEff ⊢
      cases hbi : bias? with
      | none =>
        simp only [hbi, Option.map_none, Option.some.injEq] at hEff ⊢
        subst hEff
        refine ⟨some (Array.replicate dc sh), rfl, fun ch hch => ?_⟩
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, hch,
          show cOff + ch < cout by omega, ↓reduceIte]
      | some b =>
        have hBSz' := hBSz b hbi
        simp only [hbi, Option.map_some, hBSz', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hEff ⊢
        cases hList : shiftBiasWordsList? sh b.toList with
        | none => simp [hList] at hEff
        | some fullUs =>
          simp only [hList, Option.map_some, Option.some.injEq] at hEff
          subst hEff
          have ⟨hFullLen, hFullGet⟩ := shiftBiasWordsList?_props hList
          let bSlice := b.extract cOff (cOff + dc)
          have hSliceSz : bSlice.size = dc := by
            dsimp only [bSlice]; rw [Array.size_extract]; omega
          have hSliceLen : bSlice.toList.length = dc := by simpa using hSliceSz
          have hSliceAll : ∀ i (hi : i < bSlice.toList.length),
              shiftBiasWord? sh bSlice.toList[i] = some (fullUs[cOff + i]'(by
                rw [hFullLen, Array.length_toList]; omega)) := by
            intro i hi
            have hiDc : i < dc := by omega
            have hElem : bSlice.toList[i] = b.toList[cOff + i]'(by rw [Array.length_toList]; omega) := by
              have h1 := array_extract_getD b cOff (cOff + dc) i 0x0000 (by omega) (by omega)
              change bSlice.getD i 0x0000 = b.getD (cOff + i) 0x0000 at h1
              simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : i < bSlice.size),
                Array.getElem?_eq_getElem (by omega : cOff + i < b.size), Option.getD_some] at h1
              exact h1
            rw [hElem]
            have hlt : cOff + i < fullUs.length := by rw [hFullLen, Array.length_toList]; omega
            have hfg := hFullGet (cOff + i) (by rw [Array.length_toList]; omega)
            rw [List.getElem?_eq_getElem hlt] at hfg
            exact hfg
          obtain ⟨sliceUs, hSliceList, hSliceUsLen, hSliceUsGet⟩ :=
            shiftBiasWordsList?_of_forall (ws := bSlice.toList)
              (f := fun i => fullUs.getD (cOff + i) 0x0000) fun i hi => by
                have hlt : cOff + i < fullUs.length := by rw [hFullLen, Array.length_toList]; omega
                simpa [List.getD_eq_getElem?_getD, hlt] using hSliceAll i hi
          have hSliceBne : (bSlice.size != dc) = false := by simp [hSliceSz]
          simp only [bSlice] at hSliceBne hSliceList
          simp only [hSliceBne, Bool.false_eq_true, ↓reduceIte, hSliceList, Option.map_some]
          refine ⟨some sliceUs.toArray, rfl, fun ch hch => ?_⟩
          have h2l : cOff + ch < fullUs.length := by rw [hFullLen, Array.length_toList]; omega
          simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray,
            hSliceUsGet ch (by omega), Option.getD_some,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2l]

private theorem collectSokConvSlices_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks : Nat}
    {inDims outDims : TensorDims} {kh kw sy sx pt pl : Nat}
    {weights : Array UInt16} {bias? : Option (Array UInt16)} {act : ConvActDesc}
    {effBias? : Option (Array UInt16)}
    {srcReg : MemRegion} {vEnv : DagEnv} {baseLoc : LiveLocMap} {forbidOutputSurf : Bool}
    {t : Tensor UInt16 inDims}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (_hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hSy : sy = 1 ∨ sy = 2) (hSx : sx = 1 ∨ sx = 2) (hActV : act.Valid)
    (hEff : effectiveConvBias? outDims.c bias? act = some effBias?)
    (hWSz : weights.size = outDims.c * inDims.c * (kh * kw))
    (hBSz : ∀ b, bias? = some b → b.size = outDims.c)
    (hSrcInBase : ∃ inId srcNorm, (inId, srcReg, inDims, srcNorm) ∈ baseLoc ∧
      lookupDagVal vEnv inId = some ⟨inDims, t⟩) :
    let taps := kh * kw
    let readIn (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let weightAt (oc ci tp : Nat) : UInt16 :=
      weights.getD ((oc * inDims.c + ci) * taps + tp) 0x0000
    let biasAt (oc : Nat) : UInt16 :=
      match (generalizing := false) effBias? with
      | none => 0x0000
      | some b => b.getD oc 0x0000
    let fullOutT : Tensor UInt16 outDims := fun ch row col =>
      act.eval (evalNeConvPixel inDims.h inDims.w inDims.c kh kw sy sx pt pl false
        readIn weightAt biasAt ch.val row.val col.val)
    ∀ (tasks : List DecodedTask) {cOff taskId nextTaskId : Nat}
      {acc slices : List (MemRegion × TensorDims × Nat)}
      {sliceLoc : LiveLocMap} {remTasks : List DecodedTask} {st : ProgState},
      LiveStateMatch out0 vEnv baseLoc st →
      SokSlicesMatch st outDims fullOutT acc →
      SokPartition 0 cOff acc.reverse →
      (∀ r sd c0, (r, sd, c0) ∈ acc → (0, r, sd, true) ∈ sliceLoc) →
      collectSokConvSlices hwx info out0 totalTasks inDims outDims kh kw sy sx pt pl
        weights bias? act srcReg baseLoc cOff taskId tasks acc sliceLoc forbidOutputSurf =
        .ok (slices, nextTaskId, remTasks) →
      ∃ tsConsumed stFinal,
        tasks = tsConsumed ++ remTasks ∧
        nextTaskId = taskId + tsConsumed.length ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        LiveStateMatch out0 vEnv baseLoc stFinal ∧
        SokSlicesMatch stFinal outDims fullOutT slices ∧
        SokPartition 0 outDims.c slices ∧
        stFinal.inputs = st.inputs ∧
        (forbidOutputSurf = true → stFinal.outputs = st.outputs) := by
  intro taps readIn weightAt biasAt fullOutT tasks
  induction tasks with
  | nil =>
    intro cOff taskId nextTaskId acc slices sliceLoc remTasks st hInv hAccM hPart _ hVal
    unfold collectSokConvSlices at hVal
    by_cases hGe : cOff ≥ outDims.c
    · simp only [hGe, ↓reduceIte] at hVal
      split at hVal
      · rename_i hDone
        simp only [Except.ok.injEq, Prod.mk.injEq] at hVal
        rcases hVal with ⟨rfl, rfl, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hDone
        refine ⟨[], st, rfl, rfl, rfl, hInv, ?_, hDone.1 ▸ hPart, rfl, fun _ => rfl⟩
        intro r sd c0 hm
        exact hAccM r sd c0 (List.mem_reverse.mp hm)
      · cases hVal
    · simp only [hGe, ↓reduceIte] at hVal; cases hVal
  | cons task rest ih =>
    intro cOff taskId nextTaskId acc slices sliceLoc remTasks st hInv hAccM hPart hSliceLoc hVal
    unfold collectSokConvSlices at hVal
    by_cases hGe : cOff ≥ outDims.c
    · simp only [hGe, ↓reduceIte] at hVal
      split at hVal
      · rename_i hDone
        simp only [Except.ok.injEq, Prod.mk.injEq] at hVal
        rcases hVal with ⟨rfl, rfl, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hDone
        refine ⟨[], st, rfl, rfl, rfl, hInv, ?_, hDone.1 ▸ hPart, rfl, fun _ => rfl⟩
        intro r sd c0 hm
        exact hAccM r sd c0 (List.mem_reverse.mp hm)
      · cases hVal
    · simp only [hGe, ↓reduceIte] at hVal
      obtain ⟨_, hNodupB, hVal1⟩ := except_bind_ok_dag hVal; have hNodupB := guardOk_ok_dag hNodupB
      obtain ⟨_, hCls, hVal2⟩ := except_bind_ok_dag hVal1; have hCls := taskKind_eq_of_beq (guardOk_ok_dag hCls)
      obtain ⟨⟨_, _, _, dc, _, _⟩, _, hVal3⟩ := except_bind_ok_dag hVal2; dsimp only at hVal3
      obtain ⟨_, hDcOk, hVal4⟩ := except_bind_ok_dag hVal3
      have hDcOk := guardOk_ok_dag hDcOk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hDcOk
      rcases hDcOk with ⟨hDcPos, hDcBound⟩
      obtain ⟨⟨dst, stages⟩, hConv, hVal5⟩ := except_bind_ok_dag hVal4; dsimp only at hVal5
      let sliceOutDims : TensorDims := { outDims with c := dc }
      obtain ⟨hNoOutF, hVal6⟩ := guardForbidOutputSurf_ok hVal5
      obtain ⟨_, hDisjAll, hVal7⟩ := except_bind_ok_dag hVal6
      obtain ⟨_, hStageAll, hRecVal⟩ := except_bind_ok_dag hVal7
      -- Recover `RegionMatches st srcReg inDims t` from `hSrcInBase` and `hInv`
      rcases hSrcInBase with ⟨inId, srcNorm, hSrcMem, hSrcLu⟩
      have ⟨_, t', ht'Lu, hSrcM', _⟩ := hInv.2 inId srcReg inDims srcNorm hSrcMem
      have htEq : t' = t := by
        rw [hSrcLu] at ht'Lu
        have hInj := Option.some.inj ht'Lu
        exact eq_of_heq (Sigma.mk.inj hInj).2.symm
      subst htEq
      -- Apply `validateDagNeConv_sound` to this SOK slice
      obtain ⟨sliceEffBias?, hSliceEff, hSliceChEq⟩ :=
        effectiveConvBias?_slice hEff hBSz hDcBound
      obtain ⟨hDstV, st1, hStepNeConv, hOuts1, hDstM1, hOutPres1, hFrame1⟩ :=
        validateDagNeConv_sound (isDw := false) (outDims := sliceOutDims)
          ⟨hDcPos, hOutPos.2.1, hOutPos.2.2⟩ hSy hSx (fun hc => by cases hc) hActV hSliceEff hInv.1 hSrcM' hConv
      have hStep1 : Machine.stepTask hwx info totalTasks taskId task st = .ok st1 := by
        unfold Machine.stepTask
        simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact hStepNeConv
      -- Prove the slice tensor matches `fullOutT` on channels `[cOff, cOff + dc)`
      have hSliceTensorEq :
          (fun (ch : Fin sliceOutDims.c) (row : Fin sliceOutDims.h) (col : Fin sliceOutDims.w) =>
            act.eval (evalNeConvPixel inDims.h inDims.w (if false then 1 else inDims.c) kh kw sy sx pt pl false
              readIn
              (fun oc ci tp => (weights.extract (cOff * inDims.c * taps) ((cOff + dc) * inDims.c * taps)).getD
                ((oc * (if false then 1 else inDims.c) + ci) * taps + tp) 0x0000)
              (fun oc => match (generalizing := false) sliceEffBias? with
                | none => 0x0000
                | some b => b.getD oc 0x0000)
              ch.val row.val col.val)) =
          (fun (ch : Fin sliceOutDims.c) (row : Fin sliceOutDims.h) (col : Fin sliceOutDims.w) =>
            fullOutT ⟨cOff + ch.val, by have hChLt : ch.val < dc := ch.isLt; omega⟩
              ⟨row.val, row.isLt⟩ ⟨col.val, col.isLt⟩) := by
        funext ch row col
        have hChLt : ch.val < dc := ch.isLt
        dsimp only [fullOutT]
        apply congrArg act.eval
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hShift :
            evalNeConvPixel inDims.h inDims.w inDims.c kh kw sy sx pt pl false
              readIn (fun oc ci tp => weightAt (cOff + oc) ci tp) (fun oc => biasAt (cOff + oc))
              ch.val row.val col.val =
            evalNeConvPixel inDims.h inDims.w inDims.c kh kw sy sx pt pl false
              readIn weightAt biasAt (cOff + ch.val) row.val col.val := rfl
        rw [← hShift]
        apply evalNeConvPixel_congr
        · exact hSliceChEq ch.val hChLt
        · intro ci hci tp htp x
          have hHiW : (cOff + dc) * inDims.c * taps ≤ weights.size := by
            rw [hWSz]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hDcBound)
          have hSubW : (cOff + dc) * inDims.c * taps - cOff * inDims.c * taps = dc * inDims.c * taps := by
            have h1 : (cOff + dc) * inDims.c * taps = cOff * inDims.c * taps + dc * inDims.c * taps := by
              rw [Nat.add_mul, Nat.add_mul]
            omega
          have hIdxLt : (ch.val * inDims.c + ci) * taps + tp < dc * inDims.c * taps := by
            have h1 : ch.val * inDims.c + ci < dc * inDims.c := by
              have h2 : (ch.val + 1) * inDims.c ≤ dc * inDims.c :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, Nat.one_mul] at h2; omega
            have h3 : (ch.val * inDims.c + ci + 1) * taps ≤ dc * inDims.c * taps :=
              Nat.mul_le_mul_right _ h1
            rw [Nat.add_mul, Nat.one_mul] at h3; omega
          have hOffEq : cOff * inDims.c * taps + ((ch.val * inDims.c + ci) * taps + tp) =
              ((cOff + ch.val) * inDims.c + ci) * taps + tp := by
            simp only [Nat.add_mul]; omega
          dsimp only [weightAt]
          rw [array_extract_getD weights (cOff * inDims.c * taps) ((cOff + dc) * inDims.c * taps)
                ((ch.val * inDims.c + ci) * taps + tp) 0x0000 hHiW (by omega), hOffEq]
        · intro _ _; exact Iff.rfl
        · intro _ _; exact Iff.rfl
        · intro _ _ _ _ _ _; rfl
      have hDstM1 : RegionMatches st1 dst sliceOutDims (fun ch row col =>
          fullOutT ⟨cOff + ch.val, by have hChLt : ch.val < dc := ch.isLt; omega⟩
            ⟨row.val, row.isLt⟩ ⟨col.val, col.isLt⟩) := by
        rcases hDstM1 with ⟨buf1, hRead1, hElem1⟩
        refine ⟨buf1, hRead1, fun ch row col => ?_⟩
        exact (hElem1 ch row col).trans (congrArg some (congrFun (congrFun (congrFun hSliceTensorEq ch) row) col))
      -- Preserve `LiveStateMatch` on `baseLoc`
      have hInv1 : LiveStateMatch out0 vEnv baseLoc st1 := by
        refine ⟨hOuts1, fun vk rk dk nk hmk => ?_⟩
        have ⟨hrv, tk, htk, hrm, hrn⟩ := hInv.2 vk rk dk nk hmk
        have hInAll : (vk, rk, dk, nk) ∈ sliceLoc ++ baseLoc := List.mem_append_right _ hmk
        exact ⟨hrv, tk, htk,
          hFrame1 rk dk tk hrv hrm (checkDisjointAll_elim hDisjAll vk rk dk nk hInAll)
            (checkStageDisjointAll_elim hStageAll vk rk dk nk hInAll), hrn⟩
      -- Preserve `SokSlicesMatch` on `(dst, sliceOutDims, cOff) :: acc`
      have hAccM1 : SokSlicesMatch st1 outDims fullOutT ((dst, sliceOutDims, cOff) :: acc) := by
        intro r sd c0 hm
        rcases List.mem_cons.mp hm with heq | hm'
        · cases heq
          exact ⟨rfl, rfl, hDcPos, hDcBound, hDstV, hDstM1⟩
        · obtain ⟨hsh, hsw, hsc, hsb, hrv, hrm⟩ := hAccM r sd c0 hm'
          have hInAll : (0, r, sd, true) ∈ sliceLoc ++ baseLoc :=
            List.mem_append_left _ (hSliceLoc r sd c0 hm')
          exact ⟨hsh, hsw, hsc, hsb, hrv,
            hFrame1 r sd _ hrv hrm (checkDisjointAll_elim hDisjAll 0 r sd true hInAll)
              (checkStageDisjointAll_elim hStageAll 0 r sd true hInAll)⟩
      have hPart1 : SokPartition 0 (cOff + dc) ((dst, sliceOutDims, cOff) :: acc).reverse := by
        rw [List.reverse_cons]
        exact sokPartition_snoc hPart hDcPos rfl
      have hSliceLoc1 : ∀ r sd c0, (r, sd, c0) ∈ (dst, sliceOutDims, cOff) :: acc →
          (0, r, sd, true) ∈ (0, dst, sliceOutDims, true) :: sliceLoc := by
        intro r sd c0 hm
        rcases List.mem_cons.mp hm with heq | hm'
        · cases heq; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hSliceLoc r sd c0 hm')
      obtain ⟨tsRest, stFinal, hTasksRest, hNextId, hRunRest, hInvF, hSlicesF, hPartF, hInF, hOutF⟩ :=
        ih hInv1 hAccM1 hPart1 hSliceLoc1 hRecVal
      refine ⟨task :: tsRest, stFinal, by simp [hTasksRest], by simp [hNextId]; omega,
        by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
        hInvF, hSlicesF, hPartF, hInF.trans hOutPres1.1,
        fun hF => (hOutF hF).trans (hOutPres1.2.1 (hNoOutF hF))⟩

private theorem checkSokZeroCopy_sound
    {st : ProgState} {outDims : TensorDims} {fullOutT : Tensor UInt16 outDims}
    {taskId : Nat} {slices : List (MemRegion × TensorDims × Nat)} {parentReg : MemRegion}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hSlicesM : SokSlicesMatch st outDims fullOutT slices)
    (hPart : SokPartition 0 outDims.c slices)
    (hVal : checkSokZeroCopy outDims taskId slices = .ok parentReg) :
    RegionValid parentReg outDims ∧ RegionMatches st parentReg outDims fullOutT := by
  unfold checkSokZeroCopy at hVal
  cases slices with
  | nil => cases hVal
  | cons s0 rest =>
    rcases s0 with ⟨dst0, d0, c0⟩
    obtain ⟨_, hc0, hVal1⟩ := except_bind_ok_dag hVal; have hc0 : c0 = 0 := beq_iff_eq.mp (guardOk_ok_dag hc0)
    subst hc0
    obtain ⟨_, hLay0, hVal2⟩ := except_bind_ok_dag hVal1; have hLay0 := memLayout_eq_of_beq (guardOk_ok_dag hLay0)
    obtain ⟨_, _, hVal3⟩ := except_bind_ok_dag hVal2
    obtain ⟨_, hEq0, hVal4⟩ := except_bind_ok_dag hVal3; have hEq0 := guardOk_ok_dag hEq0
    obtain ⟨_, hFor, hPure⟩ := except_bind_ok_dag hVal4
    simp only [pure, Except.pure, Except.ok.injEq] at hPure
    subst hPure
    have hAllRest : ∀ s ∈ rest,
        memRegionEquiv s.2.1 s.1 {
          target := dst0.target
          port := {
            layout := .chw
            base := dst0.port.base + s.2.2 * surfPlane outDims
            chanStride := surfPlane outDims
            rowStride := surfRow outDims
          }
        } = true := by
      intro s hs
      exact forIn_except_guard_list
        (fun x : MemRegion × TensorDims × Nat =>
          memRegionEquiv x.2.1 x.1 {
            target := dst0.target
            port := {
              layout := .chw
              base := dst0.port.base + x.2.2 * surfPlane outDims
              chanStride := surfPlane outDims
              rowStride := surfRow outDims
            }
          })
        (fun x => s!"DAG validator (task {taskId}): SOK zero-copy slice at c={x.2.2} region mismatch")
        rest hFor s hs
    obtain ⟨_, _, _, _, hDst0V, ⟨buf, hRead0, _⟩⟩ := hSlicesM dst0 d0 0 (List.mem_cons_self ..)
    have hBase64 : dst0.port.base % 64 = 0 := by
      have := hDst0V.2.2.2; unfold memPortStridesOk at this; rw [hLay0] at this; exact this.1
    have hr64 : surfRow outDims % 64 = 0 := alignUp64_dvd _
    have hp64 : surfPlane outDims % 64 = 0 := by unfold surfPlane; rw [Nat.mul_mod, hr64]; simp
    refine ⟨⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, ⟨hBase64, hr64, hp64, alignUp64_ge _, Nat.le_refl _⟩⟩,
      ⟨buf, hRead0, fun ch row col => ?_⟩⟩
    obtain ⟨r, sd, cJ, hm, hcLo, hcHi⟩ := sokPartition_mem_of_lt hPart (Nat.zero_le ch.val) ch.isLt
    obtain ⟨hsdh, hsdw, _, _, _, hSliceM⟩ := hSlicesM r sd cJ hm
    have hEqJ : memRegionEquiv sd r {
        target := dst0.target
        port := {
          layout := .chw
          base := dst0.port.base + cJ * surfPlane outDims
          chanStride := surfPlane outDims
          rowStride := surfRow outDims
        }
      } = true := by
      rcases List.mem_cons.mp hm with heq | hm'
      · cases heq; simpa using hEq0
      · exact hAllRest (r, sd, cJ) hm'
    have hSliceM' := memRegionEquiv_regionMatches (memRegionEquiv_symm hEqJ) hSliceM
    rcases hSliceM' with ⟨buf', hRead', hElem'⟩
    have hBufEq : buf' = buf := Except.ok.inj (hRead'.symm.trans hRead0)
    subst hBufEq
    have hOffEq :
        (MemPort.mk .chw dst0.port.base (surfPlane outDims) (surfRow outDims)).offset ch.val row.val col.val =
        (MemPort.mk .chw (dst0.port.base + cJ * surfPlane outDims)
          (surfPlane outDims) (surfRow outDims)).offset (ch.val - cJ) row.val col.val := by
      simp only [MemPort.offset]
      have hmul : cJ * surfPlane outDims + (ch.val - cJ) * surfPlane outDims = ch.val * surfPlane outDims := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' hcLo]
      omega
    rw [hOffEq]
    have h1 := hElem' ⟨ch.val - cJ, by omega⟩ ⟨row.val, hsdh.symm ▸ row.isLt⟩ ⟨col.val, hsdw.symm ▸ col.isLt⟩
    have hChEq : (⟨cJ + (ch.val - cJ), by omega⟩ : Fin outDims.c) = ch := by
      apply Fin.ext; dsimp only; omega
    simpa [hChEq] using h1

private theorem validateSokMatCopiesRest_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks : Nat}
    {vEnv : DagEnv} {baseLoc : LiveLocMap} {outDims : TensorDims}
    {parentTgt : MemTarget} {parentBase : Nat} {forbidOutputSurf : Bool}
    {fullOutT : Tensor UInt16 outDims}
    (hNotL2 : parentTgt ≠ .l2)
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hFullNorm : TensorNormed outDims fullOutT) :
    ∀ {taskId cOff nextTaskId : Nat}
      {slices : List (MemRegion × TensorDims × Nat)}
      {tasks remTasks : List DecodedTask} {st : ProgState} {buf0 : Surface UInt16},
      LiveStateMatch out0 vEnv baseLoc st →
      SokSlicesMatch st outDims fullOutT slices →
      SokPartition cOff outDims.c slices →
      st.readBuf parentTgt = .ok buf0 →
      (∀ ch' (_hch' : ch' < cOff) (hcLt : ch' < outDims.c) (row : Fin outDims.h) (col : Fin outDims.w),
        let parentPort : MemPort :=
          { layout := .chw, base := parentBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
        buf0.getD (parentPort.offset ch' row.val col.val / 2) none =
          some (fullOutT ⟨ch', hcLt⟩ row col)) →
      validateSokMatCopiesRest info out0 baseLoc outDims parentTgt parentBase
        taskId slices tasks forbidOutputSurf = .ok (nextTaskId, remTasks) →
      ∃ tsConsumed stFinal bufF,
        tasks = tsConsumed ++ remTasks ∧
        nextTaskId = taskId + tsConsumed.length ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        LiveStateMatch out0 vEnv baseLoc stFinal ∧
        stFinal.readBuf parentTgt = .ok bufF ∧
        (∀ (ch : Fin outDims.c) (row : Fin outDims.h) (col : Fin outDims.w),
          let parentPort : MemPort :=
            { layout := .chw, base := parentBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
          bufF.getD (parentPort.offset ch.val row.val col.val / 2) none =
            some (fullOutT ch row col)) ∧
        stFinal.inputs = st.inputs ∧
        (forbidOutputSurf = true → stFinal.outputs = st.outputs)
  | taskId, cOff, _, [], tasks, remTasks, st, buf0, hInv, _, hPart, hRead0, hPrev, hVal => by
    cases hVal
    dsimp only [SokPartition] at hPart
    exact ⟨[], st, buf0, rfl, rfl, rfl, hInv, hRead0,
      fun ch row col => hPrev ch.val (hPart ▸ ch.isLt) ch.isLt row col, rfl, fun _ => rfl⟩
  | _, _, _, _ :: _, [], _, _, _, _, _, _, _, _, hVal => by cases hVal
  | taskId, cOff, nextTaskId, (srcReg, d, c0) :: restSlices, task :: restTasks, remTasks, st, buf0,
      hInv, hSlicesM, ⟨hc0Eq, hdcPos, hdcBound, hPartRest⟩, hRead0, hPrev, hVal => by
    subst hc0Eq
    unfold validateSokMatCopiesRest at hVal
    obtain ⟨⟨dst, stages⟩, hViewCopy, hVal1⟩ := except_bind_ok_dag hVal; dsimp only at hVal1
    obtain ⟨hNoOutF, hVal2⟩ := guardForbidOutputSurf_ok hVal1
    obtain ⟨_, hDstEq, hVal3⟩ := except_bind_ok_dag hVal2; have hDstEq := guardOk_ok_dag hDstEq
    obtain ⟨_, hDisjAll, hVal4⟩ := except_bind_ok_dag hVal3
    obtain ⟨_, hStageAll, hRestVal⟩ := except_bind_ok_dag hVal4
    obtain ⟨hdh, hdw, _, _, _, hSrcM⟩ := hSlicesM srcReg d c0 (List.mem_cons_self ..)
    have hSliceNorm : TensorNormed d (fun ch row col =>
        fullOutT ⟨c0 + ch.val, by have := ch.isLt; omega⟩
          ⟨row.val, hdh ▸ row.isLt⟩ ⟨col.val, hdw ▸ col.isLt⟩) :=
      fun ch row col => hFullNorm _ _ _
    obtain ⟨hDstV, st1, hStep1, hOuts1, hDstM1, hOutPres1, hFrame1⟩ :=
      validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks)
        ⟨hdcPos, hdh ▸ hOutPos.2.1, hdw ▸ hOutPos.2.2⟩ hSliceNorm hInv.1 hSrcM hViewCopy
    have hDstM1' := memRegionEquiv_regionMatches (memRegionEquiv_symm hDstEq) hDstM1
    rcases hDstM1' with ⟨buf1, hRead1, hElem1⟩
    let unreadLoc : LiveLocMap := restSlices.map fun (r, sd, _) => (0, r, sd, true)
    have hInv1 : LiveStateMatch out0 vEnv baseLoc st1 := by
      refine ⟨hOuts1, fun vk rk dk nk hmk => ?_⟩
      have ⟨hrv, tk, htk, hrm, hrn⟩ := hInv.2 vk rk dk nk hmk
      have hInAll : (vk, rk, dk, nk) ∈ unreadLoc ++ baseLoc := List.mem_append_right _ hmk
      exact ⟨hrv, tk, htk,
        hFrame1 rk dk tk hrv hrm (checkDisjointAll_elim hDisjAll vk rk dk nk hInAll)
          (checkStageDisjointAll_elim hStageAll vk rk dk nk hInAll), hrn⟩
    have hSlicesM1 : SokSlicesMatch st1 outDims fullOutT restSlices := by
      intro r sd cJ hm
      obtain ⟨hsh, hsw, hsc, hsb, hrv, hrm⟩ := hSlicesM r sd cJ (List.mem_cons_of_mem _ hm)
      have hInUnread : (0, r, sd, true) ∈ unreadLoc :=
        List.mem_map.mpr ⟨(r, sd, cJ), hm, rfl⟩
      have hInAll : (0, r, sd, true) ∈ unreadLoc ++ baseLoc := List.mem_append_left _ hInUnread
      exact ⟨hsh, hsw, hsc, hsb, hrv,
        hFrame1 r sd _ hrv hrm (checkDisjointAll_elim hDisjAll 0 r sd true hInAll)
          (checkStageDisjointAll_elim hStageAll 0 r sd true hInAll)⟩
    have hPrev1 : ∀ ch' (hch' : ch' < c0 + d.c) (hcLt : ch' < outDims.c)
        (row : Fin outDims.h) (col : Fin outDims.w),
        let parentPort : MemPort :=
          { layout := .chw, base := parentBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
        buf1.getD (parentPort.offset ch' row.val col.val / 2) none =
          some (fullOutT ⟨ch', hcLt⟩ row col) := by
      intro ch' hch' hcLt row col
      by_cases hlt : ch' < c0
      · have hr64 : surfRow outDims % 64 = 0 := alignUp64_dvd _
        have hp64 : surfPlane outDims % 64 = 0 := by unfold surfPlane; rw [Nat.mul_mod, hr64]; simp
        have hDstBaseEq : dst.port.base = parentBase + c0 * surfPlane outDims := (memRegionEquiv_elim hDstEq).2.2.1
        have hBase64 : parentBase % 64 = 0 := by
          have h1 : dst.port.base % 64 = 0 := by
            have := hDstV.2.2.2; unfold memPortStridesOk at this
            rw [(memRegionEquiv_elim hDstEq).2.1] at this; exact this.1
          have h2 : (c0 * surfPlane outDims) % 64 = 0 := by rw [Nat.mul_mod, hp64]; simp
          omega
        let sliceReg : MemRegion := {
          target := parentTgt
          port := { layout := .chw, base := parentBase + ch' * surfPlane outDims,
                    chanStride := surfPlane outDims, rowStride := surfRow outDims }
        }
        have hSliceBase64 : (parentBase + ch' * surfPlane outDims) % 64 = 0 := by
          have h2 : (ch' * surfPlane outDims) % 64 = 0 := by rw [Nat.mul_mod, hp64]; simp
          omega
        let sliceD : TensorDims := { c := 1, h := outDims.h, w := outDims.w }
        have hSliceV : RegionValid sliceReg sliceD :=
          ⟨by dsimp only [sliceD]; omega, hOutPos.2.1, hOutPos.2.2,
            ⟨hSliceBase64, hr64, hp64, alignUp64_ge _, Nat.le_refl _⟩⟩
        let sliceT : Tensor UInt16 sliceD := fun _ r' col' => fullOutT ⟨ch', hcLt⟩ r' col'
        have hSliceM : RegionMatches st sliceReg sliceD sliceT := by
          refine ⟨buf0, hRead0, fun ch0 r' col' => ?_⟩
          have h0 : ch0.val = 0 := by have := ch0.isLt; dsimp only [sliceD] at this; omega
          have hOff : sliceReg.port.offset ch0.val r'.val col'.val =
              (MemPort.mk .chw parentBase (surfPlane outDims) (surfRow outDims)).offset ch' r'.val col'.val := by
            simp only [sliceReg, MemPort.offset, h0, Nat.zero_mul, Nat.add_zero]
          rw [hOff]; exact hPrev ch' hlt hcLt r' col'
        have hSliceDisj : regionDisjointFromWrite dst d sliceReg sliceD = true := by
          unfold regionDisjointFromWrite
          have hExtLe : sliceReg.port.extent 1 outDims.h outDims.w ≤ surfPlane outDims := by
            unfold MemPort.extent
            simp only [sliceReg, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
            have hrowGe : 2 * outDims.w ≤ surfRow outDims := alignUp64_ge _
            have h1 : 2 * outDims.w + (outDims.h - 1) * surfRow outDims ≤ outDims.h * surfRow outDims := by
              have hhh : outDims.h * surfRow outDims = surfRow outDims + (outDims.h - 1) * surfRow outDims := by
                cases hh : outDims.h with
                | zero => omega
                | succ h' => simp [Nat.succ_mul, Nat.add_comm]
              omega
            exact alignUp64_le_of_le_dvd h1 hp64
          have hHiLe : sliceReg.port.base + sliceReg.port.extent 1 outDims.h outDims.w ≤ dst.port.base := by
            rw [hDstBaseEq]
            have hstep : (ch' + 1) * surfPlane outDims ≤ c0 * surfPlane outDims :=
              Nat.mul_le_mul_right _ hlt
            rw [Nat.add_mul, Nat.one_mul] at hstep
            have hBaseEq : sliceReg.port.base = parentBase + ch' * surfPlane outDims := rfl
            rw [hBaseEq]; omega
          split
          · rfl
          · simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr hHiLe
        have hSliceM1 := hFrame1 sliceReg sliceD sliceT hSliceV hSliceM hSliceDisj
          (fun hL2 => absurd hL2 hNotL2)
        rcases hSliceM1 with ⟨buf1', hRead1', hElem1'⟩
        have hEqBuf : buf1' = buf1 := Except.ok.inj (hRead1'.symm.trans hRead1)
        subst hEqBuf
        have hOff : sliceReg.port.offset 0 row.val col.val =
            (MemPort.mk .chw parentBase (surfPlane outDims) (surfRow outDims)).offset ch' row.val col.val := by
          simp only [sliceReg, MemPort.offset, Nat.zero_mul, Nat.add_zero]
        dsimp only; rw [← hOff]
        exact hElem1' ⟨0, by dsimp only [sliceD]; omega⟩ row col
      · have hOffEq : (MemPort.mk .chw parentBase (surfPlane outDims) (surfRow outDims)).offset
              ch' row.val col.val =
            (MemPort.mk .chw (parentBase + c0 * surfPlane outDims)
              (surfPlane outDims) (surfRow outDims)).offset (ch' - c0) row.val col.val := by
          simp only [MemPort.offset]
          have hmul : c0 * surfPlane outDims + (ch' - c0) * surfPlane outDims = ch' * surfPlane outDims := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
          omega
        dsimp only; rw [hOffEq]
        have h1 := hElem1 ⟨ch' - c0, by omega⟩ ⟨row.val, hdh.symm ▸ row.isLt⟩ ⟨col.val, hdw.symm ▸ col.isLt⟩
        have hChEq : (⟨c0 + (ch' - c0), by omega⟩ : Fin outDims.c) = ⟨ch', hcLt⟩ := by
          apply Fin.ext; dsimp only; omega
        simpa [hChEq] using h1
    obtain ⟨tsConsumedRest, stFinal, bufF, hTasksRest, hNextId, hRunRest, hInvF, hReadF, hElemF,
        hInF, hOutF⟩ :=
      validateSokMatCopiesRest_sound hNotL2 hOutPos hFullNorm hInv1 hSlicesM1 hPartRest hRead1 hPrev1 hRestVal
    exact ⟨task :: tsConsumedRest, stFinal, bufF, by simp [hTasksRest], by simp [hNextId]; omega,
      by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
      hInvF, hReadF, hElemF, hInF.trans hOutPres1.1,
      fun hF => (hOutF hF).trans (hOutPres1.2.1 (hNoOutF hF))⟩

private theorem validateSokMatCopies_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks : Nat}
    {vEnv : DagEnv} {baseLoc : LiveLocMap} {outDims : TensorDims}
    {slices : List (MemRegion × TensorDims × Nat)}
    {taskId nextTaskId : Nat} {tasks remTasks : List DecodedTask}
    {st : ProgState} {parentReg : MemRegion} {forbidOutputSurf : Bool}
    {fullOutT : Tensor UInt16 outDims}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hFullNorm : TensorNormed outDims fullOutT)
    (hInv : LiveStateMatch out0 vEnv baseLoc st)
    (hSlicesM : SokSlicesMatch st outDims fullOutT slices)
    (hPart : SokPartition 0 outDims.c slices)
    (hVal : validateSokMatCopies info out0 baseLoc outDims slices taskId tasks forbidOutputSurf =
      .ok (parentReg, nextTaskId, remTasks)) :
    RegionValid parentReg outDims ∧
    ∃ tsConsumed stFinal,
      tasks = tsConsumed ++ remTasks ∧
      nextTaskId = taskId + tsConsumed.length ∧
      Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
      LiveStateMatch out0 vEnv baseLoc stFinal ∧
      RegionMatches stFinal parentReg outDims fullOutT ∧
      stFinal.inputs = st.inputs ∧
      (forbidOutputSurf = true → stFinal.outputs = st.outputs) := by
  unfold validateSokMatCopies at hVal
  cases slices with
  | nil => cases hVal
  | cons s0 restSlices =>
    rcases s0 with ⟨srcReg0, d0, c0⟩
    cases tasks with
    | nil => cases hVal
    | cons task0 restTasks =>
      obtain ⟨_, hc0, hVal1⟩ := except_bind_ok_dag hVal; have hc0 : c0 = 0 := beq_iff_eq.mp (guardOk_ok_dag hc0)
      subst hc0
      obtain ⟨⟨dst0, stages0⟩, hView0, hVal2⟩ := except_bind_ok_dag hVal1; dsimp only at hVal2
      obtain ⟨hNoOutF, hVal3⟩ := guardForbidOutputSurf_ok hVal2
      obtain ⟨_, hLay0, hVal4⟩ := except_bind_ok_dag hVal3; have hLay0 := memLayout_eq_of_beq (guardOk_ok_dag hLay0)
      obtain ⟨_, hNotL2B, hVal5⟩ := except_bind_ok_dag hVal4; have hNotL2B := guardOk_ok_dag hNotL2B
      have hNotL2 : dst0.target ≠ .l2 := fun hEq => by rw [hEq] at hNotL2B; cases hNotL2B
      obtain ⟨_, hDst0Eq, hVal6⟩ := except_bind_ok_dag hVal5; have hDst0Eq := guardOk_ok_dag hDst0Eq
      obtain ⟨_, hDisj0, hVal7⟩ := except_bind_ok_dag hVal6
      obtain ⟨_, hStage0, hVal8⟩ := except_bind_ok_dag hVal7
      obtain ⟨⟨nextTaskId', remTasks'⟩, hRestMat, hPure⟩ := except_bind_ok_dag hVal8
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
      rcases hPure with ⟨hParentEq, rfl, rfl⟩
      rcases hPart with ⟨_, hd0Pos, _, hPartRest⟩
      obtain ⟨hd0h, hd0w, _, _, _, hSrcM0⟩ := hSlicesM srcReg0 d0 0 (List.mem_cons_self ..)
      have hSlice0Norm : TensorNormed d0 (fun ch row col =>
          fullOutT ⟨0 + ch.val, by have := ch.isLt; omega⟩
            ⟨row.val, hd0h ▸ row.isLt⟩ ⟨col.val, hd0w ▸ col.isLt⟩) :=
        fun ch row col => hFullNorm _ _ _
      obtain ⟨hDst0V, st1, hStep0, hOuts1, hDstM0, hOutPres0, hFrame0⟩ :=
        validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks)
          ⟨hd0Pos, hd0h ▸ hOutPos.2.1, hd0w ▸ hOutPos.2.2⟩ hSlice0Norm hInv.1 hSrcM0 hView0
      have hDstM0' := memRegionEquiv_regionMatches (memRegionEquiv_symm hDst0Eq) hDstM0
      rcases hDstM0' with ⟨buf1, hRead1, hElem0⟩
      let unreadLoc : LiveLocMap := restSlices.map fun (r, sd, _) => (0, r, sd, true)
      have hInv1 : LiveStateMatch out0 vEnv baseLoc st1 := by
        refine ⟨hOuts1, fun vk rk dk nk hmk => ?_⟩
        have ⟨hrv, tk, htk, hrm, hrn⟩ := hInv.2 vk rk dk nk hmk
        have hInAll : (vk, rk, dk, nk) ∈ unreadLoc ++ baseLoc := List.mem_append_right _ hmk
        exact ⟨hrv, tk, htk,
          hFrame0 rk dk tk hrv hrm (checkDisjointAll_elim hDisj0 vk rk dk nk hInAll)
            (checkStageDisjointAll_elim hStage0 vk rk dk nk hInAll), hrn⟩
      have hSlicesM1 : SokSlicesMatch st1 outDims fullOutT restSlices := by
        intro r sd cJ hm
        obtain ⟨hsh, hsw, hsc, hsb, hrv, hrm⟩ := hSlicesM r sd cJ (List.mem_cons_of_mem _ hm)
        have hInUnread : (0, r, sd, true) ∈ unreadLoc := List.mem_map.mpr ⟨(r, sd, cJ), hm, rfl⟩
        have hInAll : (0, r, sd, true) ∈ unreadLoc ++ baseLoc := List.mem_append_left _ hInUnread
        exact ⟨hsh, hsw, hsc, hsb, hrv,
          hFrame0 r sd _ hrv hrm (checkDisjointAll_elim hDisj0 0 r sd true hInAll)
            (checkStageDisjointAll_elim hStage0 0 r sd true hInAll)⟩
      have hPrev0 : ∀ ch' (hch' : ch' < 0 + d0.c) (hcLt : ch' < outDims.c)
          (row : Fin outDims.h) (col : Fin outDims.w),
          let parentPort : MemPort :=
            { layout := .chw, base := dst0.port.base, chanStride := surfPlane outDims, rowStride := surfRow outDims }
          buf1.getD (parentPort.offset ch' row.val col.val / 2) none =
            some (fullOutT ⟨ch', hcLt⟩ row col) := by
        intro ch' hch' hcLt row col
        have h1 := hElem0 ⟨ch', by omega⟩ ⟨row.val, hd0h.symm ▸ row.isLt⟩ ⟨col.val, hd0w.symm ▸ col.isLt⟩
        simpa using h1
      obtain ⟨tsConsumedRest, stFinal, bufF, hTasksRest, hNextId, hRunRest, hInvF, hReadF, hElemF,
          hInF, hOutF⟩ :=
        validateSokMatCopiesRest_sound hNotL2 hOutPos hFullNorm hInv1 hSlicesM1 hPartRest hRead1 hPrev0 hRestMat
      have hBase64 : dst0.port.base % 64 = 0 := by
        have := hDst0V.2.2.2; unfold memPortStridesOk at this; rw [hLay0] at this; exact this.1
      have hr64 : surfRow outDims % 64 = 0 := alignUp64_dvd _
      have hp64 : surfPlane outDims % 64 = 0 := by unfold surfPlane; rw [Nat.mul_mod, hr64]; simp
      have hParentV : RegionValid parentReg outDims := by
        rw [← hParentEq]
        exact ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, ⟨hBase64, hr64, hp64, alignUp64_ge _, Nat.le_refl _⟩⟩
      refine ⟨hParentV, task0 :: tsConsumedRest, stFinal, by simp [hTasksRest], by simp [hNextId]; omega,
        by simp only [Machine.runTasksFrom, hStep0, bind, Except.bind]; exact hRunRest,
        hInvF, ?_, hInF.trans hOutPres0.1,
        fun hF => (hOutF hF).trans (hOutPres0.2.1 (hNoOutF hF))⟩
      rw [← hParentEq]
      exact ⟨bufF, hReadF, hElemF⟩

/-- General continuation-passing soundness of `validateDagStepsWithCont` (supporting zero-copy and
    materialized `cSlice`/`cConcat`, Pattern 1A/1B SOK channel-split dense `.neConv`, and
    `forbidOutputSurf` preservation of `stFinal.outputs = st.outputs`). -/
theorem validateDagStepsWithCont_sound {α : Type}
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α}
    {forbidOutputSurf : Bool} :
    ∀ {nodeIdx taskId : Nat} {sEnv sEnvOut : List (ValueId × TensorDims)} {vEnv : DagEnv}
      {nodes : List DagAneNode} {tasks : List DecodedTask}
      {loc : LiveLocMap} {st : ProgState} {res : α},
      DagNodesValid sEnv nodes sEnvOut →
      (∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) →
      LiveStateMatch out0 vEnv loc st →
      validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
        nodeIdx taskId nodes tasks loc forbidOutputSurf = .ok res →
      ∃ vEnvFinal stFinal tsConsumed remTasks nextTaskId locFinal,
        tasks = tsConsumed ++ remTasks ∧
        nextTaskId = taskId + tsConsumed.length ∧
        evalDagNodes vEnv nodes = some vEnvFinal ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        LiveStateMatch out0 vEnvFinal locFinal stFinal ∧
        finish nextTaskId remTasks locFinal = .ok res ∧
        stFinal.inputs = st.inputs ∧
        (forbidOutputSurf = true → stFinal.outputs = st.outputs)
  | _, taskId, _, _, vEnv, [], tasks, loc, st, _, _, _, hInv, hVal => by
    unfold validateDagStepsWithCont at hVal
    exact ⟨vEnv, st, [], tasks, taskId, loc, rfl, rfl, rfl, rfl, hInv, hVal, rfl, fun _ => rfl⟩
  | nodeIdx, taskId, sEnv, sEnvOut, vEnv, nd :: nds, tasks, loc, st, res,
      ⟨hndV, hrestV⟩, hDom, hInv, hVal => by
    have hDomExt : ∀ (outId : ValueId) (outDims : TensorDims) (outT : Tensor UInt16 outDims) k,
        (lookupDagVal ((outId, ⟨outDims, outT⟩) :: vEnv) k).isSome =
        (lookupShape ((outId, outDims) :: sEnv) k).isSome := fun outId outDims outT k => by
      unfold lookupDagVal lookupShape; by_cases hk : outId == k <;> simp [hk, hDom k]
    cases nd with
    | cSlice inId outId inDims outDims cStart =>
      rcases hndV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, hH, hW, hCB⟩
      have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
      unfold validateDagStepsWithCont at hVal
      dsimp only at hVal
      split at hVal
      · rename_i rMat hMat
        cases hVal
        obtain ⟨⟨subReg, srcNorm⟩, hSubVal, hMat1⟩ := except_bind_ok_dag hMat; dsimp only at hMat1
        obtain ⟨_, hNormOk, hMat2⟩ := except_bind_ok_dag hMat1; have hNormOk := guardOk_ok_dag hNormOk
        cases tasks with
        | nil => cases hMat2
        | cons task restTasks =>
          obtain ⟨⟨dst, stages⟩, hViewCopy, hMat3⟩ := except_bind_ok_dag hMat2; dsimp only at hMat3
          obtain ⟨hNoOutF, hMat4⟩ := guardForbidOutputSurf_ok hMat3
          obtain ⟨_, hDisjAll, hMat5⟩ := except_bind_ok_dag hMat4
          obtain ⟨_, hStageAll, hRestVal⟩ := except_bind_ok_dag hMat5
          obtain ⟨_, t, htLookup, hSubM, hSubN⟩ :=
            validateDagCSliceSubview_sound ⟨hc0, hh0, hw0⟩ hH hW hCB hInv hSubVal
          let outT : Tensor UInt16 outDims := fun ch r col =>
            t ⟨cStart + ch.val, by omega⟩ ⟨r.val, hH ▸ r.isLt⟩ ⟨col.val, hW ▸ col.isLt⟩
          have hEval1 : evalDagNode vEnv (.cSlice inId outId inDims outDims cStart) =
              some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
            have hcond : inDims = inDims ∧ outDims.h = inDims.h ∧ outDims.w = inDims.w ∧ cStart + outDims.c ≤ inDims.c :=
              ⟨rfl, hH, hW, hCB⟩
            dsimp only [evalDagNode]; rw [htLookup]; dsimp only
            rw [dite_eq_left_of_eq_true (eq_true hcond)]
          obtain ⟨hDstV, st', hStep1, hOuts', hDstM, hOutPres1, hFrame⟩ :=
            validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks)
              ⟨hc0, hh0, hw0⟩ (hSubN hNormOk) hInv.1 hSubM hViewCopy
          have hInv' := liveStateMatch_after_step (lastUse := lastUse) (nodeIdx := nodeIdx) (isNormed := true)
            hInv hFreshV hOuts' hDstV hDstM (fun _ => hSubN hNormOk) hFrame hDisjAll hStageAll
          obtain ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId, hEvRest,
              hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
            validateDagStepsWithCont_sound hrestV (hDomExt outId outDims outT) hInv' hRestVal
          exact ⟨vEnvF, stF, task :: tsRest, remTasks, nextTaskId, locF,
            by simp [hTasksR], by simp [hNextId]; omega,
            by simp [evalDagNodes, hEval1, hEvRest],
            by simp [Machine.runTasksFrom, hStep1, hRunRest, bind, Except.bind],
            hInvF, hFin, hInF.trans hOutPres1.1,
            fun hF => (hOutF hF).trans (hOutPres1.2.1 (hNoOutF hF))⟩
      · obtain ⟨⟨subReg, srcNorm⟩, hSubVal, hRestVal⟩ := except_bind_ok_dag hVal; dsimp only at hRestVal
        obtain ⟨hSubV, t, htLookup, hSubM, hSubN⟩ :=
          validateDagCSliceSubview_sound ⟨hc0, hh0, hw0⟩ hH hW hCB hInv hSubVal
        let outT : Tensor UInt16 outDims := fun ch r col =>
          t ⟨cStart + ch.val, by omega⟩ ⟨r.val, hH ▸ r.isLt⟩ ⟨col.val, hW ▸ col.isLt⟩
        have hEval1 : evalDagNode vEnv (.cSlice inId outId inDims outDims cStart) =
            some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
          have hcond : inDims = inDims ∧ outDims.h = inDims.h ∧ outDims.w = inDims.w ∧ cStart + outDims.c ≤ inDims.c :=
            ⟨rfl, hH, hW, hCB⟩
          dsimp only [evalDagNode]; rw [htLookup]; dsimp only
          rw [dite_eq_left_of_eq_true (eq_true hcond)]
        have hInv' : LiveStateMatch out0 ((outId, ⟨outDims, outT⟩) :: vEnv)
            ((outId, subReg, outDims, srcNorm) :: (loc.filter fun e => lastUse e.1 > nodeIdx)) st := by
          refine ⟨hInv.1, fun v reg d normed hm => ?_⟩
          rcases List.mem_cons.mp hm with heq | hm'
          · cases heq; exact ⟨hSubV, outT, by simp [lookupDagVal], hSubM, hSubN⟩
          · have hmLoc := (List.mem_filter.mp hm').1
            have ⟨hRegV, tv, htvLookup, hRegM, hRegN⟩ := hInv.2 v reg d normed hmLoc
            have hNe : outId ≠ v := fun hEq => by subst hEq; rw [hFreshV] at htvLookup; cases htvLookup
            exact ⟨hRegV, tv, by unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hNe, htvLookup], hRegM, hRegN⟩
        obtain ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId, hEvRest,
            hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
          validateDagStepsWithCont_sound hrestV (hDomExt outId outDims outT) hInv' hRestVal
        exact ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId,
          by simp [evalDagNodes, hEval1, hEvRest], hRunRest, hInvF, hFin, hInF, hOutF⟩
    | cConcat inIds outId inDims outDims =>
      rcases hndV with ⟨hc0, hh0, hw0, hFreshS, hGe2, hLenEq, hAllZip, hSumC⟩
      have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
      have hAllD : ∀ d ∈ inDims, 0 < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w := by
        intro d hd
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
        have hi' : i < (inIds.zip inDims).length := by rw [List.length_zip]; omega
        have hmem : (inIds[i]'(by omega), inDims[i]) ∈ inIds.zip inDims := by
          have : (inIds.zip inDims)[i]'hi' = (inIds[i]'(by omega), inDims[i]) := List.getElem_zip
          rw [← this]; exact List.getElem_mem hi'
        exact (hAllZip _ hmem).2
      unfold validateDagStepsWithCont at hVal
      dsimp only at hVal
      split at hVal
      · rename_i rZc hZc
        cases hVal
        obtain ⟨⟨parentReg, allNorm⟩, hZcVal, hRestVal⟩ := except_bind_ok_dag hZc; dsimp only at hRestVal
        unfold validateDagZeroCopyCConcat at hZcVal
        cases hInIds : inIds with
        | nil => simp [hInIds] at hZcVal
        | cons v0 vs =>
          cases hInDims : inDims with
          | nil => simp [hInIds, hInDims] at hZcVal
          | cons d0 ds =>
            simp only [hInIds, hInDims] at hZcVal
            obtain ⟨⟨reg0, d0', norm0⟩, hLoc0, hZc1⟩ := except_bind_ok_dag hZcVal
            have hLoc0 := requireSome_ok_dag hLoc0; dsimp only at hZc1
            obtain ⟨_, hD0Eq, hZc2⟩ := except_bind_ok_dag hZc1
            have hD0Eq : d0' = d0 := of_decide_eq_true (guardOk_ok_dag hD0Eq)
            rcases hD0Eq.symm with rfl
            obtain ⟨_, hLay0, hZc3⟩ := except_bind_ok_dag hZc2; have hLay0 := memLayout_eq_of_beq (guardOk_ok_dag hLay0)
            obtain ⟨_, _, hZc4⟩ := except_bind_ok_dag hZc3
            obtain ⟨allNorm', hSlices, hPure⟩ := except_bind_ok_dag hZc4
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
            rcases hPure with ⟨hParentEq, rfl⟩
            have ⟨hReg0V, _, _, ⟨buf, hRead0, _⟩, _⟩ := hInv.2 v0 reg0 d0 norm0 (lookupLoc_mem hLoc0)
            have hBase64 : reg0.port.base % 64 = 0 := by
              have := hReg0V.2.2.2; unfold memPortStridesOk at this; rw [hLay0] at this; exact this.1
            have hr64 : surfRow outDims % 64 = 0 := alignUp64_dvd _
            have hp64 : surfPlane outDims % 64 = 0 := by unfold surfPlane; rw [Nat.mul_mod, hr64]; simp
            have hParentV : RegionValid parentReg outDims := by
              rw [← hParentEq]
              exact ⟨hc0, hh0, hw0, ⟨hBase64, hr64, hp64, alignUp64_ge _, Nat.le_refl _⟩⟩
            obtain ⟨ts, hTsLookup, hElems⟩ :=
              checkZeroCopyCConcatSlices_sound hInv hRead0
                (by simpa [hInIds, hInDims] using hLenEq)
                (by simpa [hInDims] using hAllD) hSlices
            let outT : Tensor UInt16 outDims := fun ch r col =>
              evalConcatPixel outDims.h outDims.w ts ch.val r col
            have hEval1 : evalDagNode vEnv (.cConcat (v0 :: vs) outId (d0 :: ds) outDims) =
                some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
              simp only [evalDagNode, hTsLookup]; rfl
            have hSumC' : cConcatSumC (d0 :: ds) = outDims.c := by simpa [hInDims] using hSumC
            have hParentM : RegionMatches st parentReg outDims outT := by
              rw [← hParentEq]
              refine ⟨buf, hRead0, fun ch r col => ?_⟩
              have hchSum : ch.val < cConcatSumC (d0 :: ds) := by rw [hSumC']; exact ch.isLt
              have ⟨hE, _⟩ := hElems ch.val hchSum r col
              simpa [Nat.zero_add] using hE
            have hParentN : allNorm' = true → TensorNormed outDims outT := fun hAN ch r col => by
              have hchSum : ch.val < cConcatSumC (d0 :: ds) := by rw [hSumC']; exact ch.isLt
              exact (hElems ch.val hchSum r col).2 hAN
            have hInv' : LiveStateMatch out0 ((outId, ⟨outDims, outT⟩) :: vEnv)
                ((outId, parentReg, outDims, allNorm') :: (loc.filter fun e => lastUse e.1 > nodeIdx)) st := by
              refine ⟨hInv.1, fun v reg d normed hm => ?_⟩
              rcases List.mem_cons.mp hm with heq | hm'
              · cases heq; exact ⟨hParentV, outT, by simp [lookupDagVal], hParentM, hParentN⟩
              · have hmLoc := (List.mem_filter.mp hm').1
                have ⟨hRegV, tv, htvLookup, hRegM, hRegN⟩ := hInv.2 v reg d normed hmLoc
                have hNe : outId ≠ v := fun hEq => by subst hEq; rw [hFreshV] at htvLookup; cases htvLookup
                exact ⟨hRegV, tv, by unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hNe, htvLookup], hRegM, hRegN⟩
            obtain ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId, hEvRest,
                hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
              validateDagStepsWithCont_sound hrestV (hDomExt outId outDims outT) hInv' hRestVal
            exact ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId,
              by simp [evalDagNodes, hEval1, hEvRest], hRunRest, hInvF, hFin, hInF, hOutF⟩
      · obtain ⟨⟨parentReg, nextTaskId0, restTasks0⟩, hMatVal, hValAfterMat⟩ := except_bind_ok_dag hVal
        dsimp only at hValAfterMat
        obtain ⟨hNoOutParent, hRestVal⟩ := guardForbidOutputSurf_ok hValAfterMat
        unfold validateDagMatCConcat at hMatVal
        cases hInIds : inIds with
        | nil => simp [hInIds] at hMatVal
        | cons v0 vs =>
          cases hInDims : inDims with
          | nil => simp [hInIds, hInDims] at hMatVal
          | cons d0 ds =>
            cases tasks with
            | nil => simp [hInIds, hInDims] at hMatVal
            | cons task0 tasks0 =>
              simp only [hInIds, hInDims] at hMatVal
              obtain ⟨⟨srcReg0, srcD0, srcNorm0⟩, hLoc0, hM1⟩ := except_bind_ok_dag hMatVal
              have hLoc0 := requireSome_ok_dag hLoc0; dsimp only at hM1
              obtain ⟨_, hD0Eq, hM2⟩ := except_bind_ok_dag hM1
              have hD0Eq : srcD0 = d0 := of_decide_eq_true (guardOk_ok_dag hD0Eq)
              rcases hD0Eq.symm with rfl
              obtain ⟨_, hNorm0Ok, hM3⟩ := except_bind_ok_dag hM2; have hNorm0Ok := guardOk_ok_dag hNorm0Ok
              obtain ⟨⟨dst0, stages0⟩, hView0, hM4⟩ := except_bind_ok_dag hM3; dsimp only at hM4
              obtain ⟨_, hLay0, hM5⟩ := except_bind_ok_dag hM4; have hLay0 := memLayout_eq_of_beq (guardOk_ok_dag hLay0)
              obtain ⟨_, hNotL2B, hM6⟩ := except_bind_ok_dag hM5; have hNotL2B := guardOk_ok_dag hNotL2B
              have hNotL2 : dst0.target ≠ .l2 := by
                intro hEq; rw [hEq] at hNotL2B; cases hNotL2B
              obtain ⟨_, hDst0Eq, hM7⟩ := except_bind_ok_dag hM6; have hDst0Eq := guardOk_ok_dag hDst0Eq
              obtain ⟨_, hDisj0, hM8⟩ := except_bind_ok_dag hM7
              obtain ⟨_, hStage0, hM9⟩ := except_bind_ok_dag hM8
              obtain ⟨⟨nextTaskId', restTasks'⟩, hRestMat, hPure⟩ := except_bind_ok_dag hM9
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
              rcases hPure with ⟨hParentEq, rfl, rfl⟩
              have hNoOutDst0 : forbidOutputSurf = true → ∀ a sp, dst0.target ≠ .outputSurf a sp := by
                intro hF a sp; have := hNoOutParent hF a sp; rw [← hParentEq] at this; exact this
              have hAllD' : ∀ d ∈ d0 :: ds, 0 < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w := by
                simpa [hInDims] using hAllD
              have ⟨hcD0, hhD0, hwD0⟩ := hAllD' d0 (List.mem_cons_self ..)
              have ⟨_, t0, ht0Lookup, hSrcM0, hSrcN0⟩ := hInv.2 v0 srcReg0 d0 srcNorm0 (lookupLoc_mem hLoc0)
              obtain ⟨hDst0V, st1, hStep0, hOuts1, hDstM0, hOutPres0, hFrame0⟩ :=
                validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks)
                  ⟨hcD0, hhD0 ▸ hh0, hwD0 ▸ hw0⟩ (hSrcN0 hNorm0Ok) hInv.1 hSrcM0 hView0
              have hDstM0' := memRegionEquiv_regionMatches (memRegionEquiv_symm hDst0Eq) hDstM0
              rcases hDstM0' with ⟨buf1, hRead1, hElem0⟩
              have hInv1 : LiveStateMatch out0 vEnv loc st1 := by
                refine ⟨hOuts1, fun vk rk dk nk hmk => ?_⟩
                have ⟨hrv, tk, htk, hrm, hrn⟩ := hInv.2 vk rk dk nk hmk
                exact ⟨hrv, tk, htk,
                  hFrame0 rk dk tk hrv hrm (checkDisjointAll_elim hDisj0 vk rk dk nk hmk)
                    (checkStageDisjointAll_elim hStage0 vk rk dk nk hmk), hrn⟩
              let prev0 : Nat → Fin outDims.h → Fin outDims.w → UInt16 := fun ch' r col =>
                if h : ch' < d0.c then
                  t0 ⟨ch', h⟩ ⟨r.val, hhD0.symm ▸ r.isLt⟩ ⟨col.val, hwD0.symm ▸ col.isLt⟩
                else 0x0000
              have hPrev0 : ∀ ch' < d0.c, ∀ (r : Fin outDims.h) (col : Fin outDims.w),
                  buf1.getD ((MemPort.mk .chw dst0.port.base (surfPlane outDims)
                    (surfRow outDims)).offset ch' r.val col.val / 2) none =
                    some (prev0 ch' r col) := fun ch' hch' r col => by
                simp only [prev0, hch', ↓reduceDIte]
                exact hElem0 ⟨ch', hch'⟩ ⟨r.val, hhD0.symm ▸ r.isLt⟩ ⟨col.val, hwD0.symm ▸ col.isLt⟩
              obtain ⟨tsRest, tsConsumedRest, stMid, bufMid, hTsRest, hTasksRest, hNextIdMid, hRunMid,
                  hInvMid, hReadMid, hPrevMid, hRestMid, hInMid, hOutMid⟩ :=
                validateDagMatCConcatRest_sound (hwx := hwx) (totalTasks := totalTasks)
                  hNotL2 ⟨hc0, hh0, hw0⟩
                  (by simpa [hInIds, hInDims] using hLenEq)
                  (fun x hx => hAllD' x (List.mem_cons_of_mem _ hx))
                  hInv1 hRead1 hPrev0 hRestMat
              let tsAll := ⟨d0, t0⟩ :: tsRest
              have hTsAll : lookupDagConcatInputs vEnv outDims.h outDims.w (v0 :: vs) (d0 :: ds) = some tsAll := by
                unfold lookupDagConcatInputs
                rw [ht0Lookup, hTsRest]
                have hc : d0.h = outDims.h ∧ d0.w = outDims.w := ⟨hhD0, hwD0⟩
                simp [hc, tsAll]
              let outT : Tensor UInt16 outDims := fun ch r col =>
                evalConcatPixel outDims.h outDims.w tsAll ch.val r col
              have hEval1 : evalDagNode vEnv (.cConcat (v0 :: vs) outId (d0 :: ds) outDims) =
                  some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
                simp only [evalDagNode, hTsAll]; rfl
              have hBase64 : dst0.port.base % 64 = 0 := by
                have := hDst0V.2.2.2; unfold memPortStridesOk at this; rw [hLay0] at this; exact this.1
              have hr64 : surfRow outDims % 64 = 0 := alignUp64_dvd _
              have hp64 : surfPlane outDims % 64 = 0 := by unfold surfPlane; rw [Nat.mul_mod, hr64]; simp
              have hParentV : RegionValid parentReg outDims := by
                rw [← hParentEq]
                exact ⟨hc0, hh0, hw0, ⟨hBase64, hr64, hp64, alignUp64_ge _, Nat.le_refl _⟩⟩
              have hSumC' : d0.c + cConcatSumC ds = outDims.c := by
                simpa [hInDims, cConcatSumC] using hSumC
              have hParentM : RegionMatches stMid parentReg outDims outT := by
                rw [← hParentEq]
                refine ⟨bufMid, hReadMid, fun ch r col => ?_⟩
                by_cases hlt : ch.val < d0.c
                · have hEvalEq : outT ch r col =
                      t0 ⟨ch.val, hlt⟩ ⟨r.val, hhD0.symm ▸ r.isLt⟩ ⟨col.val, hwD0.symm ▸ col.isLt⟩ := by
                    dsimp only [outT, tsAll]; unfold evalConcatPixel
                    have hc : ch.val < d0.c ∧ outDims.h = d0.h ∧ outDims.w = d0.w := ⟨hlt, hhD0.symm, hwD0.symm⟩
                    simp [hc]
                  rw [hEvalEq]
                  have h1 := hPrevMid ch.val hlt r col
                  simpa [prev0, hlt] using h1
                · have hEvalEq : outT ch r col =
                      evalConcatPixel outDims.h outDims.w tsRest (ch.val - d0.c) r col := by
                    have hc : ¬(ch.val < d0.c ∧ d0.h = outDims.h ∧ d0.w = outDims.w) := fun h => hlt h.1
                    change (if h : ch.val < d0.c ∧ d0.h = outDims.h ∧ d0.w = outDims.w then
                      t0 ⟨ch.val, h.1⟩ ⟨r.val, h.2.1.symm ▸ r.isLt⟩ ⟨col.val, h.2.2.symm ▸ col.isLt⟩
                      else evalConcatPixel outDims.h outDims.w tsRest (ch.val - d0.c) r col) = _
                    rw [dite_eq_right_of_eq_false (eq_false hc)]
                  rw [hEvalEq]
                  have hIdx : d0.c + (ch.val - d0.c) = ch.val := by omega
                  have h1 := hRestMid (ch.val - d0.c) (by omega) r col
                  simpa [hIdx] using h1
              have hOutNorm : TensorNormed outDims outT := by
                have hRestNorm : ∀ {tid cO nt : Nat} {is : List ValueId} {ds' : List TensorDims}
                    {tsIn tsR : List DecodedTask} {tsVals : List ((d : TensorDims) × Tensor UInt16 d)},
                    validateDagMatCConcatRest info out0 loc outDims dst0.target dst0.port.base tid cO is ds' tsIn =
                      .ok (nt, tsR) →
                    lookupDagConcatInputs vEnv outDims.h outDims.w is ds' = some tsVals →
                    ∀ ch r col, neNorm (evalConcatPixel outDims.h outDims.w tsVals ch r col) =
                      evalConcatPixel outDims.h outDims.w tsVals ch r col := by
                  intro tid cO nt is
                  induction is generalizing tid cO nt with
                  | nil =>
                    intro ds' tsIn tsR tsVals hV hL ch r col
                    cases ds' with
                    | nil => cases hL; unfold evalConcatPixel; rfl
                    | cons _ _ => cases hV
                  | cons vi vis ih =>
                    intro ds' tsIn tsR tsVals hV hL ch r col
                    cases ds' with
                    | nil => cases hV
                    | cons di dis =>
                      cases tsIn with
                      | nil => cases hV
                      | cons ti tis =>
                        unfold validateDagMatCConcatRest at hV
                        obtain ⟨⟨ri, di', ni⟩, hli, hV1⟩ := except_bind_ok_dag hV
                        have hli := requireSome_ok_dag hli; dsimp only at hV1
                        obtain ⟨_, hdi, hV2⟩ := except_bind_ok_dag hV1
                        have hdiEq : di' = di := of_decide_eq_true (guardOk_ok_dag hdi); rcases hdiEq.symm with rfl
                        obtain ⟨_, hni, hV3⟩ := except_bind_ok_dag hV2; have hniOk := guardOk_ok_dag hni
                        obtain ⟨⟨_, _⟩, _, hV4⟩ := except_bind_ok_dag hV3
                        obtain ⟨_, _, hV5⟩ := except_bind_ok_dag hV4
                        obtain ⟨_, _, hV6⟩ := except_bind_ok_dag hV5
                        obtain ⟨_, _, hVRest⟩ := except_bind_ok_dag hV6
                        have ⟨_, tvi, htvi, _, hNvi⟩ := hInv.2 vi ri di ni (lookupLoc_mem hli)
                        unfold lookupDagConcatInputs at hL
                        rw [htvi] at hL
                        cases hLR : lookupDagConcatInputs vEnv outDims.h outDims.w vis dis with
                        | none => simp [hLR] at hL
                        | some tsRest' =>
                          simp only [hLR] at hL
                          split at hL
                          · cases hL
                            unfold evalConcatPixel
                            split
                            · exact hNvi hniOk _ _ _
                            · exact ih hVRest hLR _ r col
                          · cases hL
                intro ch r col
                dsimp only [outT, tsAll]; unfold evalConcatPixel
                split
                · exact hSrcN0 hNorm0Ok _ _ _
                · exact hRestNorm hRestMat hTsRest _ r col
              have hInvMid' : LiveStateMatch out0 ((outId, ⟨outDims, outT⟩) :: vEnv)
                  ((outId, parentReg, outDims, true) :: (loc.filter fun e => lastUse e.1 > nodeIdx)) stMid := by
                refine ⟨hInvMid.1, fun v reg d normed hm => ?_⟩
                rcases List.mem_cons.mp hm with heq | hm'
                · cases heq; exact ⟨hParentV, outT, by simp [lookupDagVal], hParentM, fun _ => hOutNorm⟩
                · have hmLoc := (List.mem_filter.mp hm').1
                  have ⟨hRegV, tv, htvLookup, hRegM, hRegN⟩ := hInvMid.2 v reg d normed hmLoc
                  have hNe : outId ≠ v := fun hEq => by subst hEq; rw [hFreshV] at htvLookup; cases htvLookup
                  exact ⟨hRegV, tv, by unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hNe, htvLookup], hRegM, hRegN⟩
              obtain ⟨vEnvF, stF, tsAfter, remTasks, nextTaskIdF, locF, hTasksAfter, hNextIdF, hEvRest,
                  hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
                validateDagStepsWithCont_sound hrestV (hDomExt outId outDims outT) hInvMid' hRestVal
              refine ⟨vEnvF, stF, task0 :: (tsConsumedRest ++ tsAfter), remTasks, nextTaskIdF, locF,
                by simp [hTasksRest, hTasksAfter, List.append_assoc],
                by simp [hNextIdF, hNextIdMid]; omega,
                by simp [evalDagNodes, hEval1, hEvRest], ?_, hInvF, hFin,
                hInF.trans (hInMid.trans hOutPres0.1),
                fun hF => (hOutF hF).trans ((hOutMid (hNoOutDst0 hF)).trans (hOutPres0.2.1 (hNoOutDst0 hF)))⟩
              simp only [Machine.runTasksFrom, hStep0, bind, Except.bind]
              rw [runTasksFrom_append_dag, hRunMid]
              simp only [bind, Except.bind]
              rw [← hNextIdMid]
              exact hRunRest
    | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act =>
      cases isDw with
      | true =>
        unfold validateDagStepsWithCont at hVal; dsimp only at hVal
        cases tasks with
        | nil => cases hVal
        | cons task restTasks =>
          obtain ⟨loc', hStepVal, hRestVal⟩ := except_bind_ok_dag hVal
          obtain ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hIn1, hOut1⟩ :=
            validateDagStep_sound hndV hDom hInv hStepVal
          obtain ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId, hEvRest,
              hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
            validateDagStepsWithCont_sound hrestV hDom' hInv' hRestVal
          exact ⟨vEnvF, stF, task :: tsRest, remTasks, nextTaskId, locF,
            by simp [hTasksR], by simp [hNextId]; omega,
            by simp [evalDagNodes, hEv1, hEvRest],
            by simp [Machine.runTasksFrom, hRun1, hRunRest, bind, Except.bind],
            hInvF, hFin, hInF.trans hIn1, fun hF => (hOutF hF).trans (hOut1 hF)⟩
      | false =>
        unfold validateDagStepsWithCont at hVal; dsimp only at hVal
        cases tasks with
        | nil => cases hVal
        | cons task0 rest0 =>
          obtain ⟨_, _, hVal1⟩ := except_bind_ok_dag hVal
          obtain ⟨⟨_, _, _, dc0, _, _⟩, _, hVal2⟩ := except_bind_ok_dag hVal1; dsimp only at hVal2
          by_cases hDcEq : (dc0 == outDims.c) = true
          · simp only [hDcEq, ↓reduceIte] at hVal2
            obtain ⟨loc', hStepVal, hRestVal⟩ := except_bind_ok_dag hVal2
            obtain ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hIn1, hOut1⟩ :=
              validateDagStep_sound hndV hDom hInv hStepVal
            obtain ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId, hEvRest,
                hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
              validateDagStepsWithCont_sound hrestV hDom' hInv' hRestVal
            exact ⟨vEnvF, stF, task0 :: tsRest, remTasks, nextTaskId, locF,
              by simp [hTasksR], by simp [hNextId]; omega,
              by simp [evalDagNodes, hEv1, hEvRest],
              by simp [Machine.runTasksFrom, hRun1, hRunRest, bind, Except.bind],
              hInvF, hFin, hInF.trans hIn1, fun hF => (hOutF hF).trans (hOut1 hF)⟩
          · simp only [hDcEq, Bool.false_eq_true, ↓reduceIte] at hVal2
            rcases hndV with ⟨hc0, hh0, hw0, hFreshS, _, hInC, hInH, hInW, _, _, _, _,
              hSy, hSx, _, _, _, _, _, hWSz, hBSz, hActV, hEffSome⟩
            cases hEff : effectiveConvBias? outDims.c bias? act with
            | none => simp [hEff] at hEffSome
            | some effBias? =>
            have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
            obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocIn, hVal3⟩ := except_bind_ok_dag hVal2
            have hLocIn := requireSome_ok_dag hLocIn; dsimp only at hVal3
            obtain ⟨_, hDimsEq, hVal4⟩ := except_bind_ok_dag hVal3
            have hDimsEq : srcD = inDims := of_decide_eq_true (guardOk_ok_dag hDimsEq)
            rcases hDimsEq.symm with rfl
            obtain ⟨⟨slices, afterConvId, afterConvTasks⟩, hCollect, hVal5⟩ := except_bind_ok_dag hVal4
            dsimp only at hVal5
            have ⟨_, t, htLookup, _, _⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
            let taps := kh * kw
            let readIn (ch y x : Nat) : UInt16 :=
              if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
                t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
              else 0x0000
            let weightAt (oc ci tp : Nat) : UInt16 :=
              weights.getD ((oc * inDims.c + ci) * taps + tp) 0x0000
            let biasAt (oc : Nat) : UInt16 :=
              match (generalizing := false) effBias? with
              | none => 0x0000
              | some b => b.getD oc 0x0000
            let fullOutT : Tensor UInt16 outDims := fun ch row col =>
              act.eval (evalNeConvPixel inDims.h inDims.w inDims.c kh kw sy sx pt pl false
                readIn weightAt biasAt ch.val row.val col.val)
            have hEval1 : evalDagNode vEnv
                (.neConv inId outId inDims outDims kh kw sy sx pt pl false weights bias? act) =
                some ((outId, ⟨outDims, fullOutT⟩) :: vEnv) := by
              simp only [evalDagNode, htLookup, hEff, ↓reduceDIte]; rfl
            have hFullNorm : TensorNormed outDims fullOutT :=
              fun ch row col => neNorm_convActDesc hActV (neNorm_q15ToFp16 _)
            have hWSz' : weights.size = outDims.c * inDims.c * (kh * kw) := by simpa using hWSz
            obtain ⟨tsConv, stConv, hTasksConv, hAfterConvId, hRunConv, hInvConv, hSlicesM, hPart,
                hInConv, hOutConv⟩ :=
              collectSokConvSlices_sound ⟨hc0, hh0, hw0⟩ ⟨hInC, hInH, hInW⟩ hSy hSx hActV hEff
                hWSz' hBSz ⟨inId, srcNorm, lookupLoc_mem hLocIn, htLookup⟩
                (task0 :: rest0) (cOff := 0) (acc := []) hInv (fun _ _ _ hm => by cases hm) rfl
                (fun _ _ _ hm => by cases hm) hCollect
            let pruned := loc.filter fun e => lastUse e.1 > nodeIdx
            have hInvPruned : LiveStateMatch out0 vEnv pruned stConv :=
              ⟨hInvConv.1, fun v r d n hm => hInvConv.2 v r d n (List.mem_filter.mp hm).1⟩
            split at hVal5
            · -- Pattern 1A: zero-copy SOK
              rename_i r1A h1A
              cases hVal5
              obtain ⟨parentReg, hZc, hRestVal⟩ := except_bind_ok_dag h1A
              obtain ⟨hParentV, hParentM⟩ := checkSokZeroCopy_sound ⟨hc0, hh0, hw0⟩ hSlicesM hPart hZc
              have hInvNext : LiveStateMatch out0 ((outId, ⟨outDims, fullOutT⟩) :: vEnv)
                  ((outId, parentReg, outDims, true) :: pruned) stConv := by
                refine ⟨hInvConv.1, fun v r d n hm => ?_⟩
                rcases List.mem_cons.mp hm with heq | hm'
                · cases heq; exact ⟨hParentV, fullOutT, by simp [lookupDagVal], hParentM, fun _ => hFullNorm⟩
                · have hmLoc := (List.mem_filter.mp hm').1
                  have ⟨hrv, tv, htvLu, hrm, hrn⟩ := hInvConv.2 v r d n hmLoc
                  have hNe : outId ≠ v := fun hEq => by subst hEq; rw [hFreshV] at htvLu; cases htvLu
                  exact ⟨hrv, tv, by unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hNe, htvLu], hrm, hrn⟩
              obtain ⟨vEnvF, stF, tsAfter, remTasks, nextTaskIdF, locF, hTasksAfter, hNextIdF, hEvRest,
                  hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
                validateDagStepsWithCont_sound hrestV (hDomExt outId outDims fullOutT) hInvNext hRestVal
              refine ⟨vEnvF, stF, tsConv ++ tsAfter, remTasks, nextTaskIdF, locF,
                by rw [hTasksConv, hTasksAfter, List.append_assoc],
                by simp [hNextIdF, hAfterConvId]; omega,
                by simp [evalDagNodes, hEval1, hEvRest], ?_, hInvF, hFin,
                hInF.trans hInConv, fun hF => (hOutF hF).trans (hOutConv hF)⟩
              rw [runTasksFrom_append_dag, hRunConv]
              simp only [bind, Except.bind]
              rw [← hAfterConvId]
              exact hRunRest
            · -- Pattern 1B: materialized SOK (`sok_concat`)
              obtain ⟨⟨parentReg, afterJoinId, afterJoinTasks⟩, hMatSok, hRestVal⟩ := except_bind_ok_dag hVal5
              dsimp only at hRestVal
              obtain ⟨hParentV, tsJoin, stJoin, hTasksJoin, hAfterJoinId, hRunJoin, hInvJoin,
                  hParentM, hInJoin, hOutJoin⟩ :=
                validateSokMatCopies_sound ⟨hc0, hh0, hw0⟩ hFullNorm hInvPruned hSlicesM hPart hMatSok
              have hInvNext : LiveStateMatch out0 ((outId, ⟨outDims, fullOutT⟩) :: vEnv)
                  ((outId, parentReg, outDims, true) :: pruned) stJoin := by
                refine ⟨hInvJoin.1, fun v r d n hm => ?_⟩
                rcases List.mem_cons.mp hm with heq | hm'
                · cases heq; exact ⟨hParentV, fullOutT, by simp [lookupDagVal], hParentM, fun _ => hFullNorm⟩
                · have ⟨hrv, tv, htvLu, hrm, hrn⟩ := hInvJoin.2 v r d n hm'
                  have hNe : outId ≠ v := fun hEq => by subst hEq; rw [hFreshV] at htvLu; cases htvLu
                  exact ⟨hrv, tv, by unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hNe, htvLu], hrm, hrn⟩
              obtain ⟨vEnvF, stF, tsAfter, remTasks, nextTaskIdF, locF, hTasksAfter, hNextIdF, hEvRest,
                  hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
                validateDagStepsWithCont_sound hrestV (hDomExt outId outDims fullOutT) hInvNext hRestVal
              refine ⟨vEnvF, stF, tsConv ++ (tsJoin ++ tsAfter), remTasks, nextTaskIdF, locF,
                by rw [hTasksConv, hTasksJoin, hTasksAfter, List.append_assoc, List.append_assoc],
                by simp [hNextIdF, hAfterJoinId, hAfterConvId]; omega,
                by simp [evalDagNodes, hEval1, hEvRest], ?_, hInvF, hFin,
                hInF.trans (hInJoin.trans hInConv),
                fun hF => (hOutF hF).trans ((hOutJoin hF).trans (hOutConv hF))⟩
              rw [runTasksFrom_append_dag, hRunConv]
              simp only [bind, Except.bind]
              rw [← hAfterConvId, runTasksFrom_append_dag, hRunJoin]
              simp only [bind, Except.bind]
              rw [← hAfterJoinId]
              exact hRunRest
    | unary _ _ _ _ =>
      unfold validateDagStepsWithCont at hVal; dsimp only at hVal
      cases tasks with
      | nil => cases hVal
      | cons task restTasks =>
        obtain ⟨loc', hStepVal, hRestVal⟩ := except_bind_ok_dag hVal
        obtain ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hIn1, hOut1⟩ :=
          validateDagStep_sound hndV hDom hInv hStepVal
        obtain ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId, hEvRest,
            hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
          validateDagStepsWithCont_sound hrestV hDom' hInv' hRestVal
        exact ⟨vEnvF, stF, task :: tsRest, remTasks, nextTaskId, locF,
          by simp [hTasksR], by simp [hNextId]; omega,
          by simp [evalDagNodes, hEv1, hEvRest],
          by simp [Machine.runTasksFrom, hRun1, hRunRest, bind, Except.bind],
          hInvF, hFin, hInF.trans hIn1, fun hF => (hOutF hF).trans (hOut1 hF)⟩
    | binary _ _ _ _ _ _ _ _ =>
      unfold validateDagStepsWithCont at hVal; dsimp only at hVal
      cases tasks with
      | nil => cases hVal
      | cons task restTasks =>
        obtain ⟨loc', hStepVal, hRestVal⟩ := except_bind_ok_dag hVal
        obtain ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hIn1, hOut1⟩ :=
          validateDagStep_sound hndV hDom hInv hStepVal
        obtain ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId, hEvRest,
            hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
          validateDagStepsWithCont_sound hrestV hDom' hInv' hRestVal
        exact ⟨vEnvF, stF, task :: tsRest, remTasks, nextTaskId, locF,
          by simp [hTasksR], by simp [hNextId]; omega,
          by simp [evalDagNodes, hEv1, hEvRest],
          by simp [Machine.runTasksFrom, hRun1, hRunRest, bind, Except.bind],
          hInvF, hFin, hInF.trans hIn1, fun hF => (hOutF hF).trans (hOut1 hF)⟩
    | pePool _ _ _ _ _ _ _ _ _ _ _ =>
      unfold validateDagStepsWithCont at hVal; dsimp only at hVal
      cases tasks with
      | nil => cases hVal
      | cons task restTasks =>
        obtain ⟨loc', hStepVal, hRestVal⟩ := except_bind_ok_dag hVal
        obtain ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hIn1, hOut1⟩ :=
          validateDagStep_sound hndV hDom hInv hStepVal
        obtain ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId, hEvRest,
            hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
          validateDagStepsWithCont_sound hrestV hDom' hInv' hRestVal
        exact ⟨vEnvF, stF, task :: tsRest, remTasks, nextTaskId, locF,
          by simp [hTasksR], by simp [hNextId]; omega,
          by simp [evalDagNodes, hEv1, hEvRest],
          by simp [Machine.runTasksFrom, hRun1, hRunRest, bind, Except.bind],
          hInvF, hFin, hInF.trans hIn1, fun hF => (hOutF hF).trans (hOut1 hF)⟩
    | nePool _ _ _ _ _ _ _ _ _ _ _ =>
      unfold validateDagStepsWithCont at hVal; dsimp only at hVal
      cases tasks with
      | nil => cases hVal
      | cons task restTasks =>
        obtain ⟨loc', hStepVal, hRestVal⟩ := except_bind_ok_dag hVal
        obtain ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hIn1, hOut1⟩ :=
          validateDagStep_sound hndV hDom hInv hStepVal
        obtain ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId, hEvRest,
            hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
          validateDagStepsWithCont_sound hrestV hDom' hInv' hRestVal
        exact ⟨vEnvF, stF, task :: tsRest, remTasks, nextTaskId, locF,
          by simp [hTasksR], by simp [hNextId]; omega,
          by simp [evalDagNodes, hEv1, hEvRest],
          by simp [Machine.runTasksFrom, hRun1, hRunRest, bind, Except.bind],
          hInvF, hFin, hInF.trans hIn1, fun hF => (hOutF hF).trans (hOut1 hF)⟩
    | peReduce _ _ _ _ _ _ _ =>
      unfold validateDagStepsWithCont at hVal; dsimp only at hVal
      cases tasks with
      | nil => cases hVal
      | cons task restTasks =>
        obtain ⟨loc', hStepVal, hRestVal⟩ := except_bind_ok_dag hVal
        obtain ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hIn1, hOut1⟩ :=
          validateDagStep_sound hndV hDom hInv hStepVal
        obtain ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId, hEvRest,
            hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
          validateDagStepsWithCont_sound hrestV hDom' hInv' hRestVal
        exact ⟨vEnvF, stF, task :: tsRest, remTasks, nextTaskId, locF,
          by simp [hTasksR], by simp [hNextId]; omega,
          by simp [evalDagNodes, hEv1, hEvRest],
          by simp [Machine.runTasksFrom, hRun1, hRunRest, bind, Except.bind],
          hInvF, hFin, hInF.trans hIn1, fun hF => (hOutF hF).trans (hOut1 hF)⟩
    | neChannelReduce _ _ _ _ _ =>
      unfold validateDagStepsWithCont at hVal; dsimp only at hVal
      cases tasks with
      | nil => cases hVal
      | cons task restTasks =>
        obtain ⟨loc', hStepVal, hRestVal⟩ := except_bind_ok_dag hVal
        obtain ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hIn1, hOut1⟩ :=
          validateDagStep_sound hndV hDom hInv hStepVal
        obtain ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId, hEvRest,
            hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
          validateDagStepsWithCont_sound hrestV hDom' hInv' hRestVal
        exact ⟨vEnvF, stF, task :: tsRest, remTasks, nextTaskId, locF,
          by simp [hTasksR], by simp [hNextId]; omega,
          by simp [evalDagNodes, hEv1, hEvRest],
          by simp [Machine.runTasksFrom, hRun1, hRunRest, bind, Except.bind],
          hInvF, hFin, hInF.trans hIn1, fun hF => (hOutF hF).trans (hOut1 hF)⟩
    | reshape _ _ _ _ _ =>
      unfold validateDagStepsWithCont at hVal; dsimp only at hVal
      cases tasks with
      | nil => cases hVal
      | cons task restTasks =>
        obtain ⟨loc', hStepVal, hRestVal⟩ := except_bind_ok_dag hVal
        obtain ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hIn1, hOut1⟩ :=
          validateDagStep_sound hndV hDom hInv hStepVal
        obtain ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId, hEvRest,
            hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
          validateDagStepsWithCont_sound hrestV hDom' hInv' hRestVal
        exact ⟨vEnvF, stF, task :: tsRest, remTasks, nextTaskId, locF,
          by simp [hTasksR], by simp [hNextId]; omega,
          by simp [evalDagNodes, hEv1, hEvRest],
          by simp [Machine.runTasksFrom, hRun1, hRunRest, bind, Except.bind],
          hInvF, hFin, hInF.trans hIn1, fun hF => (hOutF hF).trans (hOut1 hF)⟩
    | transpose _ _ _ _ _ =>
      unfold validateDagStepsWithCont at hVal; dsimp only at hVal
      cases tasks with
      | nil => cases hVal
      | cons task restTasks =>
        obtain ⟨loc', hStepVal, hRestVal⟩ := except_bind_ok_dag hVal
        obtain ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hIn1, hOut1⟩ :=
          validateDagStep_sound hndV hDom hInv hStepVal
        obtain ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId, hEvRest,
            hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
          validateDagStepsWithCont_sound hrestV hDom' hInv' hRestVal
        exact ⟨vEnvF, stF, task :: tsRest, remTasks, nextTaskId, locF,
          by simp [hTasksR], by simp [hNextId]; omega,
          by simp [evalDagNodes, hEv1, hEvRest],
          by simp [Machine.runTasksFrom, hRun1, hRunRest, bind, Except.bind],
          hInvF, hFin, hInF.trans hIn1, fun hF => (hOutF hF).trans (hOut1 hF)⟩
    | matmulTr _ _ _ _ _ =>
      unfold validateDagStepsWithCont at hVal; dsimp only at hVal
      cases tasks with
      | nil => cases hVal
      | cons task restTasks =>
        obtain ⟨loc', hStepVal, hRestVal⟩ := except_bind_ok_dag hVal
        obtain ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hIn1, hOut1⟩ :=
          validateDagStep_sound hndV hDom hInv hStepVal
        obtain ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId, hEvRest,
            hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
          validateDagStepsWithCont_sound hrestV hDom' hInv' hRestVal
        exact ⟨vEnvF, stF, task :: tsRest, remTasks, nextTaskId, locF,
          by simp [hTasksR], by simp [hNextId]; omega,
          by simp [evalDagNodes, hEv1, hEvRest],
          by simp [Machine.runTasksFrom, hRun1, hRunRest, bind, Except.bind],
          hInvF, hFin, hInF.trans hIn1, fun hF => (hOutF hF).trans (hOut1 hF)⟩
    | neMatmul aId bId outId heads m k n m0 totalM scaleBits =>
      unfold validateDagStepsWithCont at hVal; dsimp only at hVal
      by_cases hSingle : (m == totalM && m0 == 0) = true
      · simp only [hSingle, ↓reduceIte] at hVal
        cases tasks with
        | nil => cases hVal
        | cons task restTasks =>
          obtain ⟨loc', hStepVal, hRestVal⟩ := except_bind_ok_dag hVal
          obtain ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hIn1, hOut1⟩ :=
            validateDagStep_sound hndV hDom hInv hStepVal
          obtain ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId, hEvRest,
              hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
            validateDagStepsWithCont_sound hrestV hDom' hInv' hRestVal
          exact ⟨vEnvF, stF, task :: tsRest, remTasks, nextTaskId, locF,
            by simp [hTasksR], by simp [hNextId]; omega,
            by simp [evalDagNodes, hEv1, hEvRest],
            by simp [Machine.runTasksFrom, hRun1, hRunRest, bind, Except.bind],
            hInvF, hFin, hInF.trans hIn1, fun hF => (hOutF hF).trans (hOut1 hF)⟩
      · simp only [hSingle, Bool.false_eq_true, ↓reduceIte] at hVal
        split at hVal
        · cases hVal
        · rename_i slices joinOutId remNds hSplit
          obtain ⟨_, hLastUseB, hVal1⟩ := except_bind_ok_dag hVal
          have hLastUse : ∀ s ∈ slices, lastUse s.1 = nodeIdx + slices.length := by
            intro s hs
            have := List.all_eq_true.mp (guardOk_ok_dag hLastUseB) s hs
            exact beq_iff_eq.mp this
          obtain ⟨⟨aReg, aD, aNorm⟩, hLocA, hVal2⟩ := except_bind_ok_dag hVal1
          have hLocA := requireSome_ok_dag hLocA; dsimp only at hVal2
          obtain ⟨⟨bReg, bD, bNorm⟩, hLocB, hVal3⟩ := except_bind_ok_dag hVal2
          have hLocB := requireSome_ok_dag hLocB; dsimp only at hVal3
          obtain ⟨_, hDimsEq, hVal4⟩ := except_bind_ok_dag hVal3
          have hDimsEq : aD = { c := heads * totalM, h := 1, w := k } ∧
              bD = { c := heads * k, h := 1, w := n } := of_decide_eq_true (guardOk_ok_dag hDimsEq)
          rcases hDimsEq with ⟨haDEq, hbDEq⟩; subst aD bD
          obtain ⟨⟨parentReg, afterMmId, afterMmTasks⟩, hMmVal, hRestVal⟩ := except_bind_ok_dag hVal4
          dsimp only at hRestVal
          have ⟨hHPos, hm1, _, hKPos, hNPos, hmBound, _, _, _, _⟩ := hndV
          have hTotPos : 0 < totalM := by omega
          have ⟨suf, hSufEq, _, hPart, hNdsEq⟩ := splitMatmulSliceGroup_props
            (acc := []) (expM0 := 0) (by dsimp [MatmulSlicePartition]) hSplit
          simp only [List.reverse_nil, List.nil_append] at hSufEq; subst hSufEq
          let sliceNodes := slices.map fun s =>
            DagAneNode.neMatmul aId bId s.1 heads s.2.2 k n s.2.1 totalM scaleBits
          let joinNode := DagAneNode.matmulJoin (slices.map (·.1)) joinOutId heads totalM n (slices.map (·.2.2))
          have hNdsEq' : DagAneNode.neMatmul aId bId outId heads m k n m0 totalM scaleBits :: nds =
              (sliceNodes ++ [joinNode]) ++ remNds := by
            rw [hNdsEq, List.append_assoc]; rfl
          have hAllV : DagNodesValid sEnv ((sliceNodes ++ [joinNode]) ++ remNds) sEnvOut := by
            rw [← hNdsEq']; exact ⟨hndV, hrestV⟩
          have hSplitV : ∀ {l1 l2 : List DagAneNode} {se0 se2 : List (ValueId × TensorDims)},
              DagNodesValid se0 (l1 ++ l2) se2 → ∃ se1, DagNodesValid se0 l1 se1 ∧ DagNodesValid se1 l2 se2 := by
            intro l1; induction l1 with
            | nil => intro _ se0 _ h; exact ⟨se0, rfl, h⟩
            | cons x xs ih => intro l2 se0 se2 ⟨hx, hr⟩; obtain ⟨se1, h1, h2⟩ := ih hr; exact ⟨se1, ⟨hx, h1⟩, h2⟩
          obtain ⟨sEnvAfterJoin, hGroupV, hRemV⟩ := hSplitV hAllV
          obtain ⟨sEnvMid, hSlV, hJoinV, _⟩ := hSplitV hGroupV
          have hJoinFreshS : lookupShape sEnvMid joinOutId = none := hJoinV.2.2.2.1
          have ⟨hAV, ta, htaLu, hAM, _⟩ := hInv.2 aId aReg { c := heads * totalM, h := 1, w := k } aNorm (lookupLoc_mem hLocA)
          have ⟨hBV, tb, htbLu, hBM, _⟩ := hInv.2 bId bReg { c := heads * k, h := 1, w := n } bNorm (lookupLoc_mem hLocB)
          have hAMem : (aReg, { c := heads * totalM, h := 1, w := k }) ∈ loc.map (fun e => (e.2.1, e.2.2.1)) :=
            List.mem_map.mpr ⟨(aId, aReg, { c := heads * totalM, h := 1, w := k }, aNorm), lookupLoc_mem hLocA, rfl⟩
          have hBMem : (bReg, { c := heads * k, h := 1, w := n }) ∈ loc.map (fun e => (e.2.1, e.2.2.1)) :=
            List.mem_map.mpr ⟨(bId, bReg, { c := heads * k, h := 1, w := n }, bNorm), lookupLoc_mem hLocB, rfl⟩
          obtain ⟨hParentV, hOutNorm, tsMm, stMm, hTasksMm, hAfterMmId, hRunMm, hInvMm, hParentM, hInMm, hOutMm⟩ :=
            validateMatmulSlices_sound (hwx := hwx) ⟨hHPos, hTotPos, hKPos, hNPos⟩
              hInv hAM hBM hAV hBV hAMem hBMem hPart hMmVal
          obtain ⟨vEnvMid, hEvGroup, hDomAfterJoin, hPresGroup⟩ :=
            evalDagNodes_matmulSliceGroup ⟨hHPos, hTotPos, hKPos, hNPos⟩ hGroupV hDom htaLu htbLu hPart
          -- Monotonicity of `lookupShape` along `DagNodesValid`
          have hShapeMono : ∀ {l : List DagAneNode} {se0 se1 : List (ValueId × TensorDims)} {v : ValueId},
              DagNodesValid se0 l se1 → (lookupShape se0 v).isSome = true → (lookupShape se1 v).isSome = true := by
            intro l; induction l with
            | nil => intro _ _ _ h hs; subst h; exact hs
            | cons x xs ih =>
              intro se0 se1 v ⟨_, hr⟩ hs
              apply ih hr
              unfold lookupShape; by_cases hv : x.outId == v <;> simp [hv, hs]
          let outDims : TensorDims := { c := heads * totalM, h := 1, w := n }
          let fullOutT : Tensor UInt16 outDims := fun outCh _ ni =>
            let bi := outCh.val / totalM
            let row := outCh.val % totalM
            have hbi : bi < heads := Nat.div_lt_of_lt_mul (Nat.mul_comm heads totalM ▸ (outCh.isLt : outCh.val < heads * totalM))
            have hrow : row < totalM := Nat.mod_lt _ hTotPos
            have hACh : bi * totalM + row < heads * totalM :=
              calc bi * totalM + row < bi * totalM + totalM := Nat.add_lt_add_left hrow _
                _ = (bi + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
                _ ≤ heads * totalM := Nat.mul_le_mul_right totalM hbi
            evalNeMatmulCell k scaleBits
              (fun ki => if hki : ki < k then ta ⟨bi * totalM + row, hACh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
              (fun ki => if hki : ki < k then
                have hBCh : bi * k + ki < heads * k :=
                  calc bi * k + ki < bi * k + k := Nat.add_lt_add_left hki _
                    _ = (bi + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
                    _ ≤ heads * k := Nat.mul_le_mul_right k hbi
                tb ⟨bi * k + ki, hBCh⟩ ⟨0, Nat.zero_lt_one⟩ ni
              else 0x0000)
          have hInvAfterJoin : LiveStateMatch out0 ((joinOutId, ⟨outDims, fullOutT⟩) :: vEnvMid)
              ((joinOutId, parentReg, outDims, true) :: loc.filter (fun e => lastUse e.1 > nodeIdx + slices.length)) stMm := by
            refine ⟨hInvMm.1, fun v r d nm hm => ?_⟩
            rcases List.mem_cons.mp hm with heq | hm'
            · cases heq; exact ⟨hParentV, fullOutT, by simp [lookupDagVal], hParentM, fun _ => hOutNorm⟩
            · have ⟨hmLoc, hGt⟩ := List.mem_filter.mp hm'
              have hGt : lastUse v > nodeIdx + slices.length := of_decide_eq_true hGt
              have ⟨hrv, tv, htvLu, hrm, hrn⟩ := hInvMm.2 v r d nm hmLoc
              have hNotSl : ∀ s ∈ slices, s.1 ≠ v := fun s hs hEq => by
                subst hEq; have := hLastUse s hs; omega
              have hNeJoin : joinOutId ≠ v := fun hEq => by
                subst hEq
                have hSome0 : (lookupShape sEnv joinOutId).isSome = true := by
                  rw [← hDom joinOutId, htvLu]; rfl
                have hSomeMid := hShapeMono hSlV hSome0
                rw [hJoinFreshS] at hSomeMid; cases hSomeMid
              exact ⟨hrv, tv, by rw [hPresGroup v hNotSl hNeJoin]; exact htvLu, hrm, hrn⟩
          have _hlt : remNds.length < (DagAneNode.neMatmul aId bId outId heads m k n m0 totalM scaleBits :: nds).length := by
            have := congrArg List.length hNdsEq'
            simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
            omega
          obtain ⟨vEnvF, stF, tsAfter, remTasks, nextTaskIdF, locF, hTasksAfter, hNextIdF, hEvRest,
              hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
            validateDagStepsWithCont_sound hRemV hDomAfterJoin hInvAfterJoin hRestVal
          have hEvalAppend : ∀ {l1 l2 : List DagAneNode} {ve0 ve1 : DagEnv},
              evalDagNodes ve0 l1 = some ve1 → evalDagNodes ve0 (l1 ++ l2) = evalDagNodes ve1 l2 := by
            intro l1; induction l1 with
            | nil => intro _ _ _ h; cases h; rfl
            | cons x xs ih =>
              intro l2 ve0 ve1 h; unfold evalDagNodes at h
              cases hx : evalDagNode ve0 x with
              | none => simp [hx] at h
              | some ve' =>
                simp only [hx] at h; rw [List.cons_append]
                change (match evalDagNode ve0 x with | none => none | some env' => evalDagNodes env' (xs ++ l2)) = _
                rw [hx]; exact ih (l2 := l2) h
          refine ⟨vEnvF, stF, tsMm ++ tsAfter, remTasks, nextTaskIdF, locF,
            by rw [hTasksMm, hTasksAfter, List.append_assoc],
            by simp [hNextIdF, hAfterMmId]; omega,
            by rw [hNdsEq', hEvalAppend hEvGroup]; exact hEvRest, ?_, hInvF, hFin,
            hInF.trans hInMm, fun hF => (hOutF hF).trans (hOutMm hF)⟩
          rw [runTasksFrom_append_dag, hRunMm]
          simp only [bind, Except.bind]
          rw [← hAfterMmId]
          exact hRunRest
    | matmulJoin _ _ _ _ _ _ =>
      unfold validateDagStepsWithCont at hVal; cases hVal
    | constAnchor _ _ _ =>
      unfold validateDagStepsWithCont at hVal; dsimp only at hVal
      cases tasks with
      | nil => cases hVal
      | cons task restTasks =>
        obtain ⟨loc', hStepVal, hRestVal⟩ := except_bind_ok_dag hVal
        obtain ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hIn1, hOut1⟩ :=
          validateDagStep_sound hndV hDom hInv hStepVal
        obtain ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId, hEvRest,
            hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
          validateDagStepsWithCont_sound hrestV hDom' hInv' hRestVal
        exact ⟨vEnvF, stF, task :: tsRest, remTasks, nextTaskId, locF,
          by simp [hTasksR], by simp [hNextId]; omega,
          by simp [evalDagNodes, hEv1, hEvRest],
          by simp [Machine.runTasksFrom, hRun1, hRunRest, bind, Except.bind],
          hInvF, hFin, hInF.trans hIn1, fun hF => (hOutF hF).trans (hOut1 hF)⟩
    | slice4D _ _ _ _ _ _ _ _ _ =>
      unfold validateDagStepsWithCont at hVal; dsimp only at hVal
      cases tasks with
      | nil => cases hVal
      | cons task restTasks =>
        obtain ⟨loc', hStepVal, hRestVal⟩ := except_bind_ok_dag hVal
        obtain ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hIn1, hOut1⟩ :=
          validateDagStep_sound hndV hDom hInv hStepVal
        obtain ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId, hEvRest,
            hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
          validateDagStepsWithCont_sound hrestV hDom' hInv' hRestVal
        exact ⟨vEnvF, stF, task :: tsRest, remTasks, nextTaskId, locF,
          by simp [hTasksR], by simp [hNextId]; omega,
          by simp [evalDagNodes, hEv1, hEvRest],
          by simp [Machine.runTasksFrom, hRun1, hRunRest, bind, Except.bind],
          hInvF, hFin, hInF.trans hIn1, fun hF => (hOutF hF).trans (hOut1 hF)⟩
    | hwConcat inIds outId inDims outDims axis =>
      rcases hndV with ⟨hc0, hh0, hw0, hFreshS, hAxis, _, hLenEq, hAllZip, hSumAx, hWAlign⟩
      have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
      have hAllD' : ∀ d ∈ inDims, 0 < d.c ∧ 0 < d.h ∧ 0 < d.w ∧ d.c = outDims.c ∧
          (axis = 2 → d.w = outDims.w) ∧ (axis = 3 → d.h = outDims.h) := by
        intro d hd
        obtain ⟨k, hk, hdk⟩ := List.mem_iff_getElem.mp hd
        have hkIn : k < inIds.length := by omega
        have hkZip : k < (inIds.zip inDims).length := by rw [List.length_zip]; omega
        have hMemZ : (inIds[k], inDims[k]) ∈ inIds.zip inDims := by
          have hGet : (inIds.zip inDims)[k]'hkZip = (inIds[k], inDims[k]) := List.getElem_zip
          rw [← hGet]; exact List.getElem_mem hkZip
        have ⟨_, h1, h2, h3, h4, h5, h6⟩ := hAllZip (inIds[k], inDims[k]) hMemZ
        rw [hdk] at h1 h2 h3 h4 h5 h6
        exact ⟨h1, h2, h3, h4, h5, h6⟩
      unfold validateDagStepsWithCont at hVal; dsimp only at hVal
      obtain ⟨⟨parentReg, nextTaskIdMid, remAfterMat⟩, hMat, hTail0⟩ := except_bind_ok_dag hVal
      dsimp only at hTail0
      obtain ⟨hNoOutP, hRestVal⟩ := guardForbidOutputSurf_ok hTail0
      unfold validateDagMatHwConcat at hMat
      cases hInIds : inIds with
      | nil => simp [hInIds] at hMat
      | cons v0 vs =>
        cases hInDims : inDims with
        | nil => simp [hInIds, hInDims] at hMat
        | cons d0 ds =>
          cases tasks with
          | nil => simp [hInIds, hInDims] at hMat
          | cons task0 tasks0 =>
            simp only [hInIds, hInDims] at hMat
            obtain ⟨⟨srcReg0, srcD0, srcNorm0⟩, hLoc0, hM1⟩ := except_bind_ok_dag hMat
            have hLoc0 := requireSome_ok_dag hLoc0; dsimp only at hM1
            obtain ⟨_, hD0Eq, hM2⟩ := except_bind_ok_dag hM1
            have hD0Eq : srcD0 = d0 := of_decide_eq_true (guardOk_ok_dag hD0Eq); rcases hD0Eq.symm with rfl
            obtain ⟨_, hNorm0Ok, hM3⟩ := except_bind_ok_dag hM2; have hNorm0Ok := guardOk_ok_dag hNorm0Ok
            obtain ⟨_, hNodup0, hM4⟩ := except_bind_ok_dag hM3; have hNodup0 := guardOk_ok_dag hNodup0
            obtain ⟨_, hCls0Raw, hM5⟩ := except_bind_ok_dag hM4; have hCls0 := taskKind_eq_of_beq (guardOk_ok_dag hCls0Raw)
            obtain ⟨⟨dst0, stages0⟩, hView0, hM6⟩ := except_bind_ok_dag hM5; dsimp only at hM6
            obtain ⟨_, hLay0, hM7⟩ := except_bind_ok_dag hM6; have hLay0 := memLayout_eq_of_beq (guardOk_ok_dag hLay0)
            obtain ⟨_, hNotL2B, hM8⟩ := except_bind_ok_dag hM7; have hNotL2B := guardOk_ok_dag hNotL2B
            have hNotL2 : dst0.target ≠ .l2 := fun hEq => by rw [hEq] at hNotL2B; cases hNotL2B
            obtain ⟨_, hDst0Eq, hM9⟩ := except_bind_ok_dag hM8; have hDst0Eq := guardOk_ok_dag hDst0Eq
            obtain ⟨_, _, hM10⟩ := except_bind_ok_dag hM9
            obtain ⟨_, hDisj0, hM11⟩ := except_bind_ok_dag hM10
            obtain ⟨_, hStage0, hM12⟩ := except_bind_ok_dag hM11
            obtain ⟨⟨nextId', rem'⟩, hRestMat, hPure⟩ := except_bind_ok_dag hM12
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
            rcases hPure with ⟨hParentEq, rfl, rfl⟩
            have hNoOutDst0 : forbidOutputSurf = true → ∀ a sp, dst0.target ≠ .outputSurf a sp :=
              fun hF a sp hEq => hNoOutP hF a sp (by rw [← hParentEq]; exact hEq)
            have ⟨hcD0, hhD0, hwD0, hDC0, hDW02, hDH03⟩ := hAllD' d0 (by simp [hInDims])
            have ⟨_, t0, ht0Lookup, hSrcM0, hSrcN0⟩ := hInv.2 v0 srcReg0 d0 srcNorm0 (lookupLoc_mem hLoc0)
            obtain ⟨hDst0V, _, st1, hStep0Ne, hOuts1, hDstM0, hOutPres0, _, hFrame0⟩ :=
              validateDagNeViewCopy_sound_exact ⟨hcD0, hhD0, hwD0⟩ hInv.1 hSrcM0 hView0
            have hFun0Eq : (fun ch r col => neNorm (t0 ch r col)) = t0 :=
              funext fun ch => funext fun r => funext fun col => hSrcN0 hNorm0Ok ch r col
            rw [hFun0Eq] at hDstM0
            have hStep0 : Machine.stepTask hwx info totalTasks taskId task0 st = .ok st1 := by
              unfold Machine.stepTask
              simp only [hNodup0, hCls0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact hStep0Ne
            have hDstM0' := memRegionEquiv_regionMatches (memRegionEquiv_symm hDst0Eq) hDstM0
            rcases hDstM0' with ⟨buf1, hRead1, hElem0⟩
            have hInv1 : LiveStateMatch out0 vEnv loc st1 := by
              refine ⟨hOuts1, fun vk rk dk nk hmk => ?_⟩
              have ⟨hrv, tk, htk, hrm, hrn⟩ := hInv.2 vk rk dk nk hmk
              exact ⟨hrv, tk, htk,
                hFrame0 rk dk tk hrv hrm (checkDisjointAll_elim hDisj0 vk rk dk nk hmk)
                  (checkStageDisjointAll_elim hStage0 vk rk dk nk hmk), hrn⟩
            have hBase64 : dst0.port.base % 64 = 0 := by
              have := hDst0V.2.2.2; unfold memPortStridesOk at this; rw [hLay0] at this; exact this.1
            let step0 := if axis == 2 then d0.h else d0.w
            let prev0 : Fin outDims.c → Fin outDims.h → Fin outDims.w → UInt16 := fun ch r col =>
              if h2 : axis = 2 then
                if hlt : r.val < d0.h then
                  t0 ⟨ch.val, hDC0.symm ▸ ch.isLt⟩ ⟨r.val, hlt⟩ ⟨col.val, (hDW02 h2).symm ▸ col.isLt⟩
                else 0x0000
              else
                have h3 : axis = 3 := by rcases hAxis with ha | ha; exact absurd ha h2; exact ha
                if hlt : col.val < d0.w then
                  t0 ⟨ch.val, hDC0.symm ▸ ch.isLt⟩ ⟨r.val, (hDH03 h3).symm ▸ r.isLt⟩ ⟨col.val, hlt⟩
                else 0x0000
            have hPrev0 : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
                (if axis = 2 then r.val else col.val) < step0 →
                let parentPort : MemPort :=
                  { layout := .chw, base := dst0.port.base, chanStride := surfPlane outDims, rowStride := surfRow outDims }
                buf1.getD (parentPort.offset ch.val r.val col.val / 2) none = some (prev0 ch r col) := by
              intro ch r col hlt
              rcases hAxis with rfl | rfl
              · simp only [step0, beq_self_eq_true, ↓reduceIte] at hlt
                simp only [prev0, ↓reduceDIte, hlt]
                exact hElem0 ⟨ch.val, hDC0.symm ▸ ch.isLt⟩ ⟨r.val, hlt⟩ ⟨col.val, (hDW02 rfl).symm ▸ col.isLt⟩
              · simp only [step0, show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte,
                  show ((3 : Nat) = 2) = False by decide] at hlt
                simp only [prev0, show ((3 : Nat) = 2) = False by decide, ↓reduceDIte, hlt]
                exact hElem0 ⟨ch.val, hDC0.symm ▸ ch.isLt⟩ ⟨r.val, (hDH03 rfl).symm ▸ r.isLt⟩ ⟨col.val, hlt⟩
            have hSumRest : step0 + hwConcatSumAxis axis ds ≤ (if axis = 2 then outDims.h else outDims.w) := by
              rcases hAxis with rfl | rfl
              · simp only [hInDims, hwConcatSumAxis, beq_self_eq_true, ↓reduceIte] at hSumAx
                simp only [step0, beq_self_eq_true, ↓reduceIte]; omega
              · simp only [hInDims, hwConcatSumAxis, show ((3 : Nat) == 2) = false from rfl,
                  Bool.false_eq_true, ↓reduceIte] at hSumAx
                simp only [step0, show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte]; omega
            have hWAlignRest : axis = 3 → wConcatPrefixAligned step0 ds = true := fun h3 => by
              have hWA := hWAlign h3
              rw [hInDims] at hWA; unfold wConcatPrefixAligned at hWA
              simp only [Bool.and_eq_true, Nat.zero_add] at hWA
              simpa [step0, h3] using hWA.2
            obtain ⟨tsRest, tsConsumedRest, stMid, bufMid, hTsRest, hTasksRest, hNextIdMid, hRunMid,
                hInvMid, hReadMid, hPrevMid, hRestMid, hNormRest, hInMid, hOutMid⟩ :=
              validateDagMatHwConcatRest_sound (hwx := hwx) (totalTasks := totalTasks)
                hAxis hNotL2 hBase64 ⟨hc0, hh0, hw0⟩
                (by simpa [hInIds, hInDims] using hLenEq)
                (fun x hx => hAllD' x (by simp [hInDims, hx]))
                hSumRest hWAlignRest hInv1 hRead1 hPrev0 hRestMat
            let tsAll := ⟨d0, t0⟩ :: tsRest
            have hTsAll : lookupDagHwConcatInputs vEnv axis outDims (v0 :: vs) (d0 :: ds) = some tsAll := by
              unfold lookupDagHwConcatInputs
              rw [ht0Lookup, hTsRest]
              have hc : d0 = d0 ∧ d0.c = outDims.c ∧ (if axis = 2 then d0.w = outDims.w else d0.h = outDims.h) := by
                rcases hAxis with rfl | rfl
                · exact ⟨rfl, hDC0, by simpa using hDW02 rfl⟩
                · exact ⟨rfl, hDC0, by simpa using hDH03 rfl⟩
              simp [hc, tsAll]
            let outT : Tensor UInt16 outDims := fun ch r col =>
              evalHwConcatPixel axis outDims tsAll ch r col (if axis == 2 then r.val else col.val)
            have hEval1 : evalDagNode vEnv (.hwConcat (v0 :: vs) outId (d0 :: ds) outDims axis) =
                some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
              simp only [evalDagNode, hTsAll]; rfl
            have hr64 : surfRow outDims % 64 = 0 := alignUp64_dvd _
            have hp64 : surfPlane outDims % 64 = 0 := by unfold surfPlane; rw [Nat.mul_mod, hr64]; simp
            have hParentV : RegionValid parentReg outDims := by
              rw [← hParentEq]
              exact ⟨hc0, hh0, hw0, ⟨hBase64, hr64, hp64, alignUp64_ge _, Nat.le_refl _⟩⟩
            have hParentM : RegionMatches stMid parentReg outDims outT := by
              rw [← hParentEq]
              refine ⟨bufMid, hReadMid, fun ch r col => ?_⟩
              rcases hAxis with rfl | rfl
              · simp only [outT, tsAll, beq_self_eq_true, ↓reduceIte]
                unfold evalHwConcatPixel
                simp only [↓reduceIte]
                by_cases hlt : r.val < d0.h
                · have hc : r.val < d0.h ∧ d0.c = outDims.c ∧ d0.w = outDims.w := ⟨hlt, hDC0, hDW02 rfl⟩
                  simp only [hc, and_self, ↓reduceDIte]
                  have h1 := hPrevMid ch r col (by simpa [step0] using hlt)
                  simpa [prev0, hlt] using h1
                · have hc : ¬(r.val < d0.h ∧ d0.c = outDims.c ∧ d0.w = outDims.w) := fun h => hlt h.1
                  simp only [hc, ↓reduceDIte]
                  have hSum2 : d0.h + hwConcatSumAxis 2 ds = outDims.h := by
                    simpa [hInDims, hwConcatSumAxis] using hSumAx
                  have h2 := hRestMid ch r col (by simpa [step0] using Nat.le_of_not_lt hlt)
                    (by simp [step0, hSum2])
                  simpa [step0] using h2
              · simp only [outT, tsAll, show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte]
                unfold evalHwConcatPixel
                by_cases hlt : col.val < d0.w
                · have hc : col.val < d0.w ∧ d0.c = outDims.c ∧ d0.h = outDims.h := ⟨hlt, hDC0, hDH03 rfl⟩
                  simp only [hc, and_self, ↓reduceDIte]
                  have h1 := hPrevMid ch r col (by simpa [step0] using hlt)
                  simpa [prev0, hlt] using h1
                · have hc : ¬(col.val < d0.w ∧ d0.c = outDims.c ∧ d0.h = outDims.h) := fun h => hlt h.1
                  simp only [hc, ↓reduceDIte]
                  have hSum3 : d0.w + hwConcatSumAxis 3 ds = outDims.w := by
                    simpa [hInDims, hwConcatSumAxis] using hSumAx
                  have h2 := hRestMid ch r col (by simpa [step0] using Nat.le_of_not_lt hlt)
                    (by simp [step0, hSum3])
                  simpa [step0] using h2
            have hOutNorm : TensorNormed outDims outT := by
              intro ch r col
              rcases hAxis with rfl | rfl
              · simp only [outT, tsAll, beq_self_eq_true, ↓reduceIte]
                unfold evalHwConcatPixel
                simp only [↓reduceIte]
                split
                · exact hSrcN0 hNorm0Ok _ _ _
                · exact hNormRest ch r col _
              · simp only [outT, tsAll, show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte]
                unfold evalHwConcatPixel
                simp only [show ((3 : Nat) = 2) = False by decide, ↓reduceIte]
                split
                · exact hSrcN0 hNorm0Ok _ _ _
                · exact hNormRest ch r col _
            have hInvMid' : LiveStateMatch out0 ((outId, ⟨outDims, outT⟩) :: vEnv)
                ((outId, parentReg, outDims, true) :: (loc.filter fun e => lastUse e.1 > nodeIdx)) stMid := by
              refine ⟨hInvMid.1, fun v reg d normed hm => ?_⟩
              rcases List.mem_cons.mp hm with heq | hm'
              · cases heq; exact ⟨hParentV, outT, by simp [lookupDagVal], hParentM, fun _ => hOutNorm⟩
              · have hmLoc := (List.mem_filter.mp hm').1
                have ⟨hRegV, tv, htvLookup, hRegM, hRegN⟩ := hInvMid.2 v reg d normed hmLoc
                have hNe : outId ≠ v := fun hEq => by subst hEq; rw [hFreshV] at htvLookup; cases htvLookup
                exact ⟨hRegV, tv, by unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hNe, htvLookup], hRegM, hRegN⟩
            obtain ⟨vEnvF, stF, tsAfter, remTasks, nextTaskIdF, locF, hTasksAfter, hNextIdF, hEvRest,
                hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
              validateDagStepsWithCont_sound hrestV (hDomExt outId outDims outT) hInvMid' hRestVal
            refine ⟨vEnvF, stF, task0 :: (tsConsumedRest ++ tsAfter), remTasks, nextTaskIdF, locF,
              by simp [hTasksRest, hTasksAfter, List.append_assoc],
              by simp [hNextIdF, hNextIdMid]; omega,
              by simp [evalDagNodes, hEval1, hEvRest], ?_, hInvF, hFin,
              hInF.trans (hInMid.trans hOutPres0.1),
              fun hF => (hOutF hF).trans ((hOutMid (hNoOutDst0 hF)).trans (hOutPres0.2.1 (hNoOutDst0 hF)))⟩
            simp only [Machine.runTasksFrom, hStep0, bind, Except.bind]
            rw [runTasksFrom_append_dag, hRunMid]
            simp only [bind, Except.bind]
            rw [← hNextIdMid]
            exact hRunRest
termination_by _ _ _ _ _ nodes _ _ _ _ _ _ _ _ => nodes.length

private theorem validateDagSteps_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks : Nat} {lastUse : ValueId → Nat}
    {nodeIdx taskId : Nat} {sEnv sEnvOut : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {nodes : List DagAneNode} {tasks : List DecodedTask}
    {loc locFinal : LiveLocMap} {st : ProgState}
    (hNodesV : DagNodesValid sEnv nodes sEnvOut)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hVal : validateDagSteps hwx info out0 totalTasks lastUse nodeIdx taskId nodes tasks loc = .ok locFinal) :
    ∃ vEnvFinal stFinal, evalDagNodes vEnv nodes = some vEnvFinal ∧
      Machine.runTasksFrom hwx info totalTasks taskId tasks st = .ok stFinal ∧
      LiveStateMatch out0 vEnvFinal locFinal stFinal := by
  unfold validateDagSteps at hVal
  obtain ⟨vEnvF, stF, tsConsumed, remTasks, _, locF, hTasks, _, hEv, hRun, hInvF, hFin, _, _⟩ :=
    validateDagStepsWithCont_sound hNodesV hDom hInv hVal
  cases remTasks with
  | nil =>
    cases hFin
    rw [List.append_nil] at hTasks
    subst hTasks
    exact ⟨vEnvF, stF, hEv, hRun, hInvF⟩
  | cons _ _ => cases hFin

-- ============================================================================
-- 4. Initial Input State, `validateDagHwx_sound`, and End-to-End `S_c2_dag`
-- ============================================================================

private theorem inputSurfRegion_stridesOk (s : ValidatedSurface) (d : TensorDims) :
    memPortStridesOk (inputSurfRegion s d).port d.c d.h d.w := by
  have hr : surfRow d % 64 = 0 := alignUp64_dvd _
  have hp : surfPlane d % 64 = 0 := by unfold surfPlane; rw [Nat.mul_mod, hr]; simp
  exact ⟨rfl, hr, hp, alignUp64_ge _, Nat.le_refl _⟩

theorem surfaceOf_getD_inputPort (d : TensorDims) (t : Tensor UInt16 d)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    (surfaceOf d t).getD
      (({ layout := .chw, base := 0, chanStride := surfPlane d, rowStride := surfRow d } : MemPort).offset
        ch.val r.val col.val / 2) none = some (t ch r col) := by
  have hrow : 2 * d.w ≤ surfRow d := alignUp64_ge _
  have hr64 : surfRow d % 64 = 0 := alignUp64_dvd _
  have hp64 : surfPlane d % 64 = 0 := by unfold surfPlane; rw [Nat.mul_mod, hr64]; simp
  have hr2 : surfRow d % 2 = 0 := by omega
  have hp2 : surfPlane d % 2 = 0 := by omega
  have hspEv : surfSpan d % 2 = 0 := by unfold surfSpan; rw [Nat.mul_mod, hp2]; simp
  have hrc : r.val * surfRow d + 2 * col.val < surfPlane d := by
    have h1 : r.val * surfRow d + 2 * col.val < (r.val + 1) * surfRow d := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ r.isLt)
  have hlt : surfOffset d ch.val r.val col.val < surfSpan d := by
    unfold surfOffset surfSpan
    have h1 : ch.val * surfPlane d + r.val * surfRow d + 2 * col.val < (ch.val + 1) * surfPlane d := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ ch.isLt)
  have hev : surfOffset d ch.val r.val col.val % 2 = 0 := by
    unfold surfOffset
    have h1 : (ch.val * surfPlane d) % 2 = 0 := by rw [Nat.mul_mod, hp2]; simp
    have h2 : (r.val * surfRow d) % 2 = 0 := by rw [Nat.mul_mod, hr2]; simp
    omega
  have hOffEq : ({ layout := .chw, base := 0, chanStride := surfPlane d, rowStride := surfRow d } : MemPort).offset
      ch.val r.val col.val = surfOffset d ch.val r.val col.val := by simp [MemPort.offset, surfOffset]
  have ⟨hdP, hmP⟩ := div_mod_linear (a := ch.val) hrc
  have ⟨hdR, hmR⟩ := div_mod_linear (a := r.val) (show 2 * col.val < surfRow d by omega)
  have hAssoc : surfOffset d ch.val r.val col.val = ch.val * surfPlane d + (r.val * surfRow d + 2 * col.val) := by
    unfold surfOffset; omega
  have hdivP : surfOffset d ch.val r.val col.val / surfPlane d = ch.val := by rw [hAssoc]; exact hdP
  have hmodP : surfOffset d ch.val r.val col.val % surfPlane d = r.val * surfRow d + 2 * col.val := by
    rw [hAssoc]; exact hmP
  have hIdxLt : surfOffset d ch.val r.val col.val / 2 < surfSpan d / 2 := by omega
  have hMul : 2 * (surfOffset d ch.val r.val col.val / 2) = surfOffset d ch.val r.val col.val := by omega
  rw [hOffEq, Array.getD_eq_getD_getElem?]
  simp only [surfaceOf, Array.getElem?_ofFn, hIdxLt, ↓reduceDIte, Option.getD_some, hMul,
    hdivP, hmodP, hdR, hmR, ch.isLt, r.isLt, show 2 * col.val / 2 = col.val by omega, col.isLt, and_self]

theorem find_zip_nodup {α β : Type} {f : α → UInt64} :
    ∀ {xs : List α} {ys : List β} {a : α} {b : β},
      (xs.map f).Nodup → (a, b) ∈ xs.zip ys →
      (xs.zip ys).find? (fun p => f p.1 == f a) = some (a, b)
  | [], _, _, _, _, hm => by simp at hm
  | _ :: _, [], _, _, _, hm => by simp at hm
  | x :: xs, y :: ys, a, b, hnd, hm => by
    rcases List.nodup_cons.mp hnd with ⟨hNotMem, hndRest⟩
    rcases List.mem_cons.mp hm with heq | hmRest
    · cases heq; simp
    · have hne : f x ≠ f a := fun hEq => hNotMem (List.mem_map.mpr ⟨a, (List.of_mem_zip hmRest).1, hEq.symm⟩)
      simp [beq_eq_false_iff_ne.mpr hne, find_zip_nodup hndRest hmRest]

private theorem initDagLoc_props :
    ∀ {ss : List ValidatedSurface} {inps : List DagAneInput} {loc0 : LiveLocMap},
      initDagLoc ss inps = .ok loc0 →
      (∀ (s : ValidatedSurface) (inp : DagAneInput), (s, inp) ∈ ss.zip inps → s.span.toNat = surfSpan inp.dims) ∧
      (∀ v reg d normed, (v, reg, d, normed) ∈ loc0 →
        ∃ s, (s, { id := v, dims := d : DagAneInput }) ∈ ss.zip inps ∧ reg = inputSurfRegion s d ∧ normed = false)
  | [], [], _, h => by
    cases h
    exact ⟨fun _ _ hm => by simp at hm, fun _ _ _ _ hm => by simp at hm⟩
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | s :: ss, inp :: inps, _, h => by
    unfold initDagLoc at h
    obtain ⟨_, hSpan, h⟩ := except_bind_ok_dag h; have hSpan := beq_iff_eq.mp (guardOk_ok_dag hSpan)
    obtain ⟨rest, hRest, hPure⟩ := except_bind_ok_dag h; cases hPure
    have ⟨hSpRest, hLocRest⟩ := initDagLoc_props hRest
    refine ⟨fun s' inp' hm => ?_, fun v reg d normed hm => ?_⟩
    · rcases List.mem_cons.mp hm with heq | hm'
      · cases heq; exact hSpan
      · exact hSpRest s' inp' hm'
    · rcases List.mem_cons.mp hm with heq | hm'
      · cases heq; exact ⟨s, List.mem_cons_self .., rfl, rfl⟩
      · obtain ⟨s', hm', hr', hn'⟩ := hLocRest v reg d normed hm'; exact ⟨s', List.mem_cons_of_mem _ hm', hr', hn'⟩

theorem mem_zip_ofFn_find {n : Nat} (ss : List ValidatedSurface)
    (f : Fin n → DagAneInput) (g : (i : Fin n) → Tensor UInt16 (f i).dims) (hlen : ss.length = n) :
    ∀ {s : ValidatedSurface} {v : ValueId} {d : TensorDims},
      (s, { id := v, dims := d : DagAneInput }) ∈ ss.zip (List.ofFn f) →
      ∃ (i : Fin n), (f i).dims = d ∧ (f i).id = v ∧
        (s, surfaceOf (f i).dims (g i)) ∈ ss.zip (List.ofFn fun j : Fin n => surfaceOf (f j).dims (g j)) ∧
        ((f i).id, (⟨(f i).dims, g i⟩ : DagVal)) ∈
          List.ofFn (fun j : Fin n => ((f j).id, (⟨(f j).dims, g j⟩ : DagVal))) := by
  induction n generalizing ss with
  | zero => intro _ _ _ hm; simp [List.ofFn] at hm
  | succ k ih =>
    cases ss with
    | nil => simp at hlen
    | cons s0 srest =>
      intro s v d hm; rw [List.ofFn_succ] at hm
      rcases List.mem_cons.mp hm with heq | hmRest
      · obtain ⟨hs, hf⟩ := Prod.mk.inj heq; subst hs
        refine ⟨0, congrArg DagAneInput.dims hf.symm, congrArg DagAneInput.id hf.symm, ?_, ?_⟩
        · rw [List.ofFn_succ]; exact List.mem_cons_self ..
        · rw [List.ofFn_succ]; exact List.mem_cons_self ..
      · obtain ⟨i, hd, hid, hSurf, hEnv⟩ :=
          ih srest (fun j => f j.succ) (fun j => g j.succ) (by simpa using hlen) hmRest
        refine ⟨i.succ, hd, hid, ?_, ?_⟩
        · rw [List.ofFn_succ]; exact List.mem_cons_of_mem _ hSurf
        · rw [List.ofFn_succ]; exact List.mem_cons_of_mem _ hEnv

theorem lookupDagVal_of_mem_nodup :
    ∀ {env : DagEnv} {v : ValueId} {val : DagVal},
      (env.map Prod.fst).Nodup → (v, val) ∈ env → lookupDagVal env v = some val
  | [], _, _, _, hm => by cases hm
  | (k, _) :: rest, v, val, hnd, hm => by
    rcases List.nodup_cons.mp hnd with ⟨hNotMem, hndRest⟩
    rcases List.mem_cons.mp hm with heq | hmRest
    · cases heq; simp [lookupDagVal]
    · have hne : k ≠ v := fun hEq => by subst hEq; exact hNotMem (List.mem_map.mpr ⟨(k, val), hmRest, rfl⟩)
      unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hne, lookupDagVal_of_mem_nodup hndRest hmRest]

private theorem initDagEnv_dom (desc : DagAneDesc) (xs : desc.Inputs) (k : ValueId) :
    (lookupDagVal (initDagEnv desc xs) k).isSome =
    (lookupShape (dagInputShapeEnv desc.inputs.toList) k).isSome := by
  have hAux : ∀ {n : Nat} (f : Fin n → DagAneInput) (g : (i : Fin n) → Tensor UInt16 (f i).dims),
      (lookupDagVal (List.ofFn fun i : Fin n => ((f i).id, (⟨(f i).dims, g i⟩ : DagVal))) k).isSome =
      (lookupShape (dagInputShapeEnv (List.ofFn f)) k).isSome := by
    intro n; induction n with
    | zero => intro _ _; simp [List.ofFn, lookupDagVal, dagInputShapeEnv, lookupShape]
    | succ _ ih =>
      intro f g; rw [List.ofFn_succ, List.ofFn_succ, dagInputShapeEnv, lookupDagVal, lookupShape]
      by_cases hEq : (f 0).id == k
      · simp [hEq]
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact ih (fun i => f i.succ) (fun i => g i.succ)
  have hToList : desc.inputs.toList = List.ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) := by
    apply List.ext_getElem <;> simp
  rw [hToList]; exact hAux (fun i => desc.inputs[i]) xs

private theorem validateDagHwx_sound_desc
    (aneIn : AneProgram) (hwx : ByteArray) (info : HwxInfo) (strict : Bool)
    (desc : DagAneDesc) (hValid : desc.Valid)
    (hDesc : extractDagAne? aneIn = some desc)
    (hVal : validateDagHwx aneIn hwx info strict = .ok ())
    (xs : desc.Inputs) :
    ∃ y, Machine.runProgram hwx info (desc.inputSurfaces xs) = .ok #[y] ∧
      ∀ (ch : Fin desc.outDims.c) (r : Fin desc.outDims.h) (col : Fin desc.outDims.w),
        elem desc.outDims y ch r col = some (desc.eval hValid xs ch r col) := by
  unfold validateDagHwx at hVal; rw [hDesc] at hVal
  obtain ⟨text, hSlice, hv1⟩ := except_bind_ok_dag hVal; clear hVal
  obtain ⟨tasks, hDecode, hv2⟩ := except_bind_ok_dag hv1; clear hv1
  obtain ⟨_, hTGe, hv3⟩ := except_bind_ok_dag hv2; clear hv2
  have hTGe : 1 ≤ tasks.size := by simpa using guardOk_ok_dag hTGe
  dsimp only at hv3
  have hAfterVar :
      (do
        let ins := info.surfaces.filter (fun s : ValidatedSurface => s.direction == SurfaceDirection.input)
        let outs := info.surfaces.filter (fun s : ValidatedSurface => s.direction == SurfaceDirection.output)
        guardOk (ins.size == desc.inputs.size)
          s!"DAG validator: expected {desc.inputs.size} input surface(s), got {ins.size}"
        guardOk (outs.size == 1)
          s!"DAG validator: expected 1 output surface, got {outs.size}"
        guardOk (decide (ins.map (fun s : ValidatedSurface => s.sect.addr)).toList.Nodup)
          "DAG validator: duplicate input surface VM address"
        guardOk (decide (outs.map (fun s : ValidatedSurface => s.sect.addr)).toList.Nodup)
          "DAG validator: duplicate output surface VM address"
        let out0 ← requireSome outs[0]? "DAG validator: missing output surface 0"
        let loc0 ← initDagLoc ins.toList desc.inputs.toList
        let lastUse := lastUseOf desc.nodes.toList desc.outId desc.nodes.size
        let locFinal ← validateDagSteps hwx info out0 tasks.size lastUse 0 0
          desc.nodes.toList tasks.toList loc0
        let (outReg, outDims, _) ← requireSome (lookupLoc locFinal desc.outId)
          s!"DAG validator: output value {desc.outId} missing from final live map"
        guardOk (decide (outDims = desc.outDims))
          s!"DAG validator: final output dims {repr outDims} != expected {repr desc.outDims}"
        guardOk (memRegionEquiv desc.outDims outReg (outputSurfRegion out0 desc.outDims))
          "DAG validator: final output region does not match output surface 0"
        guardOk (out0.span.toNat == surfSpan desc.outDims)
          s!"DAG validator: output surface span {out0.span.toNat} != expected {surfSpan desc.outDims}") = .ok () := by
    split at hv3
    · obtain ⟨_, _, hv4⟩ := except_bind_ok_dag hv3; exact hv4
    · exact hv3
  clear hv3
  obtain ⟨_, hInSz, hv4⟩ := except_bind_ok_dag hAfterVar; clear hAfterVar; have hInSz := beq_iff_eq.mp (guardOk_ok_dag hInSz)
  obtain ⟨_, hOutSz, hv5⟩ := except_bind_ok_dag hv4; clear hv4; have hOutSz := beq_iff_eq.mp (guardOk_ok_dag hOutSz)
  obtain ⟨_, hInNdB, hv6⟩ := except_bind_ok_dag hv5; clear hv5; have hInNdB := guardOk_ok_dag hInNdB
  obtain ⟨_, hOutNdB, hv7⟩ := except_bind_ok_dag hv6; clear hv6; have hOutNdB := guardOk_ok_dag hOutNdB
  obtain ⟨out0, hOut0, hv8⟩ := except_bind_ok_dag hv7; clear hv7; have hOut0 := requireSome_ok_dag hOut0
  obtain ⟨loc0, hLoc0, hv9⟩ := except_bind_ok_dag hv8; clear hv8
  obtain ⟨locFinal, hSteps, hv10⟩ := except_bind_ok_dag hv9; clear hv9
  obtain ⟨⟨outReg, outDims, outNorm⟩, hOutLoc, hVal1⟩ := except_bind_ok_dag hv10; clear hv10
  have hOutLoc := requireSome_ok_dag hOutLoc; dsimp only at hVal1
  obtain ⟨_, hOutDimsEq, hVal2⟩ := except_bind_ok_dag hVal1; clear hVal1
  have hOutDimsEq : outDims = desc.outDims := of_decide_eq_true (guardOk_ok_dag hOutDimsEq)
  rcases hOutDimsEq with rfl
  obtain ⟨_, hOutRegEq, _⟩ := except_bind_ok_dag hVal2; clear hVal2
  have hOutRegEq := guardOk_ok_dag hOutRegEq
  have hOutsEq : info.surfaces.filter (·.direction == .output) = #[out0] := by
    cases h : info.surfaces.filter (·.direction == .output) with
    | mk l => cases l with
      | nil => rw [h] at hOutSz; simp at hOutSz
      | cons a t => cases t with
        | nil => rw [h] at hOut0; simp at hOut0; subst hOut0; rfl
        | cons _ _ => rw [h] at hOutSz; simp at hOutSz
  have ⟨hSpans, hLoc0Mem⟩ := initDagLoc_props hLoc0
  have hInNdList : ((info.surfaces.filter (·.direction == .input)).toList.map (·.sect.addr)).Nodup := by
    simpa using of_decide_eq_true hInNdB
  have hSurfToList : (desc.inputSurfaces xs).toList =
      List.ofFn (fun i : Fin desc.inputs.size => surfaceOf desc.inputs[i].dims (xs i)) := by
    apply List.ext_getElem <;> simp [DagAneDesc.inputSurfaces]
  have hInpToList : desc.inputs.toList = List.ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) := by
    apply List.ext_getElem <;> simp
  have hAllSurfSize : ((info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)).all
      (fun p => p.2.size == p.1.span.toNat / 2) = true := by
    rw [Array.all_eq_true]; intro idx hidx
    have hidx1 : idx < (info.surfaces.filter (·.direction == .input)).size := by simp at hidx; omega
    have hidx2 : idx < desc.inputs.size := by omega
    have hMem : ((info.surfaces.filter (·.direction == .input))[idx], desc.inputs[idx]) ∈
        (info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList := by
      have hlenZ : idx < ((info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList).length := by
        rw [List.length_zip, Array.length_toList, Array.length_toList]; omega
      have hGet : ((info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList)[idx]'hlenZ =
          ((info.surfaces.filter (·.direction == .input))[idx], desc.inputs[idx]) := by
        rw [List.getElem_zip]; rfl
      rw [← hGet]; exact List.getElem_mem hlenZ
    have hSp := hSpans _ _ hMem
    simp [DagAneDesc.inputSurfaces, surfaceOf, hSp]
  let st0 : ProgState := {
    inputs := (info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)
    outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
    l2 := #[], scratch := #[]
  }
  rcases hValid with ⟨hI1, hI3, hN1, hIdNd, hInPos, envFinal, hNodesV, hOutNone0, hOutShape⟩
  have hInv0 : LiveStateMatch out0 (initDagEnv desc xs) loc0 st0 := by
    refine ⟨⟨Array.replicate (out0.span.toNat / 2) none, by simp [st0, hOutsEq]⟩, ?_⟩
    intro v reg d normed hm
    obtain ⟨s, hsMem, rfl, rfl⟩ := hLoc0Mem v reg d normed hm
    rw [hInpToList] at hsMem
    obtain ⟨i, hd, hid, hSurfMem, hEnvMem⟩ :=
      mem_zip_ofFn_find (info.surfaces.filter (·.direction == .input)).toList
        (fun j => desc.inputs[j]) xs (by rw [Array.length_toList]; exact hInSz) hsMem
    have hPosI := hInPos desc.inputs[i] (List.mem_iff_getElem.mpr ⟨i.val, by simp, rfl⟩)
    subst hd; subst hid
    have hEnvNd : ((initDagEnv desc xs).map Prod.fst).Nodup := by
      have hmap : (initDagEnv desc xs).map Prod.fst = desc.inputs.toList.map (·.id) := by
        apply List.ext_getElem <;> simp [initDagEnv]
      rw [hmap]; exact hIdNd
    have hReadBuf : st0.readBuf (.inputSurf s.sect.addr s.span.toNat) =
        .ok (surfaceOf desc.inputs[i].dims (xs i)) := by
      have hZip : ((info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)).toList =
          (info.surfaces.filter (·.direction == .input)).toList.zip (desc.inputSurfaces xs).toList := by
        apply List.ext_getElem <;> simp
      have hFind : ∀ {α : Type} (a : Array α) (p : α → Bool), a.find? p = a.toList.find? p := fun a p => by
        cases a; simp
      dsimp only [ProgState.readBuf, st0]
      rw [hFind, hZip, hSurfToList, find_zip_nodup (f := fun s : ValidatedSurface => s.sect.addr) hInNdList hSurfMem]
    exact ⟨⟨hPosI.1, hPosI.2.1, hPosI.2.2, inputSurfRegion_stridesOk s desc.inputs[i].dims⟩,
      xs i, lookupDagVal_of_mem_nodup hEnvNd hEnvMem,
      ⟨surfaceOf desc.inputs[i].dims (xs i), hReadBuf,
        fun ch r col => surfaceOf_getD_inputPort desc.inputs[i].dims (xs i) ch r col⟩,
      fun hc => by cases hc⟩
  obtain ⟨vEnvFinal, stFinal, hEvNodes, hRunTasks, hInvFinal⟩ :=
    validateDagSteps_sound hNodesV (initDagEnv_dom desc xs) hInv0 hSteps
  rcases hInvFinal.1 with ⟨y, hyEq⟩
  have ⟨_, tOut, htOutLookup, hOutM0, _⟩ :=
    hInvFinal.2 desc.outId outReg desc.outDims outNorm (lookupLoc_mem hOutLoc)
  rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hOutRegEq) hOutM0 with ⟨bufOut, hReadOut, hElemOut⟩
  simp only [outputSurfRegion, ProgState.readBuf, hyEq, beq_self_eq_true, Array.find?_singleton,
    ↓reduceIte, Except.ok.injEq] at hReadOut; subst hReadOut
  have hEvalEq : desc.evalTensor xs = some tOut := by simp [DagAneDesc.evalTensor, hEvNodes, htOutLookup]
  have hEvalGet : desc.eval ⟨hI1, hI3, hN1, hIdNd, hInPos, envFinal, hNodesV, hOutNone0, hOutShape⟩ xs = tOut := by
    unfold DagAneDesc.eval; simp [hEvalEq]
  refine ⟨y, ?_, fun ch r col => ?_⟩
  · unfold Machine.runProgram
    have hInSurfSz : (desc.inputSurfaces xs).size = (info.surfaces.filter (·.direction == .input)).size := by
      simp [DagAneDesc.inputSurfaces, hInSz]
    simp only [hSlice, hDecode, show ¬(tasks.size < 1) by omega, hInNdB, hOutNdB, hInSurfSz,
      hAllSurfSize, bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      bind, Except.bind, pure, Except.pure]
    change (Machine.runTasksFrom hwx info tasks.size 0 tasks.toList st0 >>=
      fun stF => pure (stF.outputs.map Prod.snd)) = .ok #[y]
    rw [hRunTasks]; simp [hyEq, bind, Except.bind, pure, Except.pure]
  · rw [hEvalGet]
    have hOffEq : (outputSurfRegion out0 desc.outDims).port.offset ch.val r.val col.val =
        surfOffset desc.outDims ch.val r.val col.val := by simp [outputSurfRegion, MemPort.offset, surfOffset]
    unfold elem; rw [← hOffEq]; exact hElemOut ch r col

/-- Reusable Translation Validator soundness theorem for multi-task DAGs (any `strict : Bool`). -/
theorem validateDagHwx_sound
    (aneIn : AneProgram) (hwx : ByteArray) (info : HwxInfo) (strict : Bool := false)
    (hVal : validateDagHwx aneIn hwx info strict = .ok ())
    (h : DagAneProgram aneIn) (xs : DagAneInputs aneIn h) :
    ∃ y, Machine.runProgram hwx info (dagAneInputSurfaces aneIn h xs) = .ok #[y] ∧
      ∀ (ch : Fin (dagAneOutDims aneIn h).c) (r : Fin (dagAneOutDims aneIn h).h)
        (col : Fin (dagAneOutDims aneIn h).w),
        elem (dagAneOutDims aneIn h) y ch r col = some (dagAneSem aneIn h xs ch r col) :=
  validateDagHwx_sound_desc aneIn hwx info strict (dagAneDesc aneIn h) (dagAneDesc_valid aneIn h)
    (Option.some_get h).symm hVal xs

/-- When `validateDagHwx` succeeds with `strict = true`, `aneIn` is guaranteed to be a `DagAneProgram`. -/
theorem validateDagHwx_strict_extract
    {aneIn : AneProgram} {hwx : ByteArray} {info : HwxInfo}
    (hVal : validateDagHwx aneIn hwx info true = .ok ()) :
    DagAneProgram aneIn := by
  unfold validateDagHwx at hVal
  cases hExt : extractDagAne? aneIn with
  | none => simp [hExt] at hVal
  | some _ => simp [DagAneProgram, hExt]

-- ============================================================================
-- 4b. Multi-Output Packed Surface Soundness (`validatePackedOutputs_sound`, `validateMultiDagHwx_sound`)
-- ============================================================================

theorem surfSpan_dvd_64 (d : TensorDims) : surfSpan d % 64 = 0 := by
  have hr : surfRow d % 64 = 0 := alignUp64_dvd _
  have hp : surfPlane d % 64 = 0 := by unfold surfPlane; rw [Nat.mul_mod, hr]; simp
  unfold surfSpan; rw [Nat.mul_mod, hp]; simp

theorem packedOutOffset_dvd_64 (outs : Array DagAneOutput) (oi : Nat) :
    packedOutOffset outs oi % 64 = 0 := by
  have hGo : ∀ (rem j acc : Nat), rem = min oi outs.size - j → acc % 64 = 0 →
      packedOutOffset.go outs oi j acc % 64 = 0 := by
    intro rem
    induction rem with
    | zero =>
      intro j acc hrem hacc
      unfold packedOutOffset.go
      have hNotLt : ¬ j < min oi outs.size := by omega
      simp only [hNotLt, ↓reduceDIte]
      exact hacc
    | succ r ih =>
      intro j acc hrem hacc
      unfold packedOutOffset.go
      have hLt : j < min oi outs.size := by omega
      simp only [hLt, ↓reduceDIte]
      have hSp : surfSpan outs[j].dims % 64 = 0 := surfSpan_dvd_64 _
      exact ih (j + 1) (acc + surfSpan outs[j].dims) (by omega) (by omega)
  exact hGo (min oi outs.size) 0 0 (by omega) rfl

theorem packedOutOffset_zero (outs : Array DagAneOutput) :
    packedOutOffset outs 0 = 0 := by
  unfold packedOutOffset packedOutOffset.go
  simp

theorem elemAt_zero_eq_elem (d : TensorDims) (y : Surface UInt16)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    elemAt d 0 y ch r col = elem d y ch r col := by
  unfold elemAt elem; simp

/-- Every already-packed logical output `j < oi` lives at `outputSurfRegionAt out0 d slotOff`
    in `st` and is recorded in `packedSlots`. -/
def PackedSlotsMatch (out0 : ValidatedSurface) (allOuts : Array DagAneOutput)
    (vEnv : DagEnv) (st : ProgState) (oi : Nat)
    (packedSlots : List (MemRegion × TensorDims)) : Prop :=
  ∀ j (hj : j < oi) (hjSz : j < allOuts.size),
    let spec := allOuts[j]
    let expReg := outputSurfRegionAt out0 spec.dims (packedOutOffset allOuts j)
    (expReg, spec.dims) ∈ packedSlots ∧
    RegionValid expReg spec.dims ∧
    ∃ t : Tensor UInt16 spec.dims,
      lookupDagVal vEnv spec.id = some ⟨spec.dims, t⟩ ∧
      RegionMatches st expReg spec.dims t

/-- Soundness of trailing packed multi-output stores (`validatePackedOutputs`). -/
theorem validatePackedOutputs_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks : Nat} {allOuts : Array DagAneOutput} {vEnv : DagEnv} :
    ∀ {oi taskId : Nat} {remOuts : List DagAneOutput} {tasks : List DecodedTask}
      {loc : LiveLocMap} {packedSlots : List (MemRegion × TensorDims)} {st : ProgState}
      (_hLen : oi + remOuts.length = allOuts.size),
      (∀ k (hk : k < remOuts.length), remOuts[k] = allOuts[oi + k]'(by omega)) →
      LiveStateMatch out0 vEnv loc st →
      PackedSlotsMatch out0 allOuts vEnv st oi packedSlots →
      validatePackedOutputs info out0 allOuts oi remOuts taskId tasks loc packedSlots = .ok () →
      ∃ stFinal y,
        Machine.runTasksFrom hwx info totalTasks taskId tasks st = .ok stFinal ∧
        stFinal.outputs = #[(out0, y)] ∧
        ∀ (idx : Fin allOuts.size),
          ∃ t : Tensor UInt16 allOuts[idx].dims,
            lookupDagVal vEnv allOuts[idx].id = some ⟨allOuts[idx].dims, t⟩ ∧
            RegionMatches stFinal
              (outputSurfRegionAt out0 allOuts[idx].dims (packedOutOffset allOuts idx.val))
              allOuts[idx].dims t
  | oi, taskId, [], tasks, loc, packedSlots, st, hLen, _, hInv, hPacked, hVal => by
    unfold validatePackedOutputs at hVal
    have hEmpty := guardOk_ok_dag hVal
    cases tasks with
    | cons _ _ => simp at hEmpty
    | nil =>
      rcases hInv.1 with ⟨y, hy⟩
      have hOiEq : oi = allOuts.size := by simp at hLen; exact hLen
      refine ⟨st, y, rfl, hy, fun idx => ?_⟩
      obtain ⟨_, _, t, hLu, hM⟩ := hPacked idx.val (hOiEq ▸ idx.isLt) idx.isLt
      exact ⟨t, hLu, hM⟩
  | oi, taskId, outSpec :: restOuts, tasks, loc, packedSlots, st, hLen, hIdxEq, hInv, hPacked, hVal => by
    unfold validatePackedOutputs at hVal
    obtain ⟨⟨curReg, curDims, curNorm⟩, hLocOut, hVal1⟩ := except_bind_ok_dag hVal
    have hLocOut := requireSome_ok_dag hLocOut; dsimp only at hVal1
    obtain ⟨_, hDimsEq, hVal2⟩ := except_bind_ok_dag hVal1
    have hDimsEq : curDims = outSpec.dims := of_decide_eq_true (guardOk_ok_dag hDimsEq)
    rcases hDimsEq.symm with rfl
    have hOiLt : oi < allOuts.size := by simp at hLen; omega
    have hSpecEq : outSpec = allOuts[oi] := by
      have h0 := hIdxEq 0 (by simp)
      simpa using h0
    have ⟨hCurV, tOut, htOutLu, hCurM, hCurN⟩ :=
      hInv.2 outSpec.id curReg outSpec.dims curNorm (lookupLoc_mem hLocOut)
    let slotOff := packedOutOffset allOuts oi
    let expReg := outputSurfRegionAt out0 outSpec.dims slotOff
    have hExpV : RegionValid expReg outSpec.dims := by
      have hr64 : surfRow outSpec.dims % 64 = 0 := alignUp64_dvd _
      have hp64 : surfPlane outSpec.dims % 64 = 0 := by unfold surfPlane; rw [Nat.mul_mod, hr64]; simp
      exact ⟨hCurV.1, hCurV.2.1, hCurV.2.2.1,
        ⟨packedOutOffset_dvd_64 allOuts oi, hr64, hp64, alignUp64_ge _, Nat.le_refl _⟩⟩
    have hLenRest : oi + 1 + restOuts.length = allOuts.size := by simp at hLen; omega
    have hIdxRest : ∀ k (hk : k < restOuts.length), restOuts[k] = allOuts[oi + 1 + k]'(by omega) := by
      intro k hk
      have hk1 := hIdxEq (k + 1) (by simp; omega)
      have hAdd : oi + (k + 1) = oi + 1 + k := by omega
      simpa [hAdd] using hk1
    let stillNeeded := restOuts.any (·.id == outSpec.id)
    let loc' := if stillNeeded then loc else loc.filter fun e => e.1 != outSpec.id
    have hLoc'Sub : ∀ e ∈ loc', e ∈ loc := by
      intro e he
      dsimp only [loc'] at he
      split at he
      · exact he
      · exact (List.mem_filter.mp he).1
    by_cases hDirect : memRegionEquiv outSpec.dims curReg expReg = true
    · simp only [expReg, slotOff] at hDirect
      simp only [hDirect, ↓reduceIte] at hVal2
      obtain ⟨_, _, hRestVal⟩ := except_bind_ok_dag hVal2
      have hInv' : LiveStateMatch out0 vEnv loc' st :=
        ⟨hInv.1, fun v r d n hm => hInv.2 v r d n (hLoc'Sub _ hm)⟩
      have hPacked' : PackedSlotsMatch out0 allOuts vEnv st (oi + 1) ((expReg, outSpec.dims) :: packedSlots) := by
        intro j hj hjSz
        by_cases hjeq : j = oi
        · subst hjeq
          rw [← hSpecEq]
          exact ⟨List.mem_cons_self .., hExpV, tOut, htOutLu,
            memRegionEquiv_regionMatches (memRegionEquiv_symm hDirect) hCurM⟩
        · obtain ⟨hMem, hV, tj, hLu, hM⟩ := hPacked j (by omega) hjSz
          exact ⟨List.mem_cons_of_mem _ hMem, hV, tj, hLu, hM⟩
      exact validatePackedOutputs_sound hLenRest hIdxRest hInv' hPacked' hRestVal
    · simp only [expReg, slotOff] at hDirect
      simp only [hDirect, Bool.false_eq_true, ↓reduceIte] at hVal2
      obtain ⟨_, hNormOk, hVal3⟩ := except_bind_ok_dag hVal2; have hNormOk := guardOk_ok_dag hNormOk
      cases tasks with
      | nil => cases hVal3
      | cons task restTasks =>
        obtain ⟨⟨dst, stages⟩, hViewCopy, hVal4⟩ := except_bind_ok_dag hVal3; dsimp only at hVal4
        obtain ⟨_, hDstEq, hVal5⟩ := except_bind_ok_dag hVal4; have hDstEq := guardOk_ok_dag hDstEq
        obtain ⟨_, hDisjAll, hVal6⟩ := except_bind_ok_dag hVal5
        obtain ⟨_, hStageAll, hRestVal⟩ := except_bind_ok_dag hVal6
        obtain ⟨hDstV, st1, hStep1, hOuts1, hDstM1, _, hFrame1⟩ :=
          validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks)
            ⟨hCurV.1, hCurV.2.1, hCurV.2.2.1⟩ (hCurN hNormOk) hInv.1 hCurM hViewCopy
        let packedLoc : LiveLocMap := packedSlots.map fun (r, pd) => (0, r, pd, true)
        have hInv1 : LiveStateMatch out0 vEnv loc' st1 := by
          refine ⟨hOuts1, fun v r d n hm => ?_⟩
          have hmLoc := hLoc'Sub _ hm
          have ⟨hrv, tv, htvLu, hrm, hrn⟩ := hInv.2 v r d n hmLoc
          have hInAll : (v, r, d, n) ∈ packedLoc ++ loc := List.mem_append_right _ hmLoc
          exact ⟨hrv, tv, htvLu,
            hFrame1 r d tv hrv hrm (checkDisjointAll_elim hDisjAll v r d n hInAll)
              (checkStageDisjointAll_elim hStageAll v r d n hmLoc), hrn⟩
        have hPacked1 : PackedSlotsMatch out0 allOuts vEnv st1 (oi + 1) ((expReg, outSpec.dims) :: packedSlots) := by
          intro j hj hjSz
          by_cases hjeq : j = oi
          · subst hjeq
            rw [← hSpecEq]
            exact ⟨List.mem_cons_self .., hExpV, tOut, htOutLu,
              memRegionEquiv_regionMatches (memRegionEquiv_symm hDstEq) hDstM1⟩
          · obtain ⟨hMem, hV, tj, hLu, hM⟩ := hPacked j (by omega) hjSz
            have hInPacked : (0, outputSurfRegionAt out0 allOuts[j].dims (packedOutOffset allOuts j),
                allOuts[j].dims, true) ∈ packedLoc :=
              List.mem_map.mpr ⟨_, hMem, rfl⟩
            have hInAll := List.mem_append_left loc hInPacked
            have hNotL2 : (outputSurfRegionAt out0 allOuts[j].dims (packedOutOffset allOuts j)).target ≠ .l2 := by
              simp [outputSurfRegionAt]
            exact ⟨List.mem_cons_of_mem _ hMem, hV, tj, hLu,
              hFrame1 _ _ tj hV hM (checkDisjointAll_elim hDisjAll _ _ _ _ hInAll)
                (fun hL2 => absurd hL2 hNotL2)⟩
        obtain ⟨stFinal, y, hRunRest, hyEq, hOutAll⟩ :=
          validatePackedOutputs_sound hLenRest hIdxRest hInv1 hPacked1 hRestVal
        exact ⟨stFinal, y,
          by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
          hyEq, hOutAll⟩

private theorem initMultiDagEnv_dom (desc : MultiDagAneDesc) (xs : desc.Inputs) (k : ValueId) :
    (lookupDagVal (initMultiDagEnv desc xs) k).isSome =
    (lookupShape (dagInputShapeEnv desc.inputs.toList) k).isSome := by
  have hAux : ∀ {n : Nat} (f : Fin n → DagAneInput) (g : (i : Fin n) → Tensor UInt16 (f i).dims),
      (lookupDagVal (List.ofFn fun i : Fin n => ((f i).id, (⟨(f i).dims, g i⟩ : DagVal))) k).isSome =
      (lookupShape (dagInputShapeEnv (List.ofFn f)) k).isSome := by
    intro n; induction n with
    | zero => intro _ _; simp [List.ofFn, lookupDagVal, dagInputShapeEnv, lookupShape]
    | succ _ ih =>
      intro f g; rw [List.ofFn_succ, List.ofFn_succ, dagInputShapeEnv, lookupDagVal, lookupShape]
      by_cases hEq : (f 0).id == k
      · simp [hEq]
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact ih (fun i => f i.succ) (fun i => g i.succ)
  have hToList : desc.inputs.toList = List.ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) := by
    apply List.ext_getElem <;> simp
  rw [hToList]; exact hAux (fun i => desc.inputs[i]) xs

/-- Reusable Translation Validator soundness theorem for multi-output (`K ≥ 1`) unstripped DAGs
    (`validateMultiDagHwx`), supporting SOK channel-split dense convs, `cSlice`/`cConcat`, and
    ABI v3 packed multi-output surfaces. -/
theorem validateMultiDagHwx_sound
    (prog : AneProgram) (hwx : ByteArray) (info : HwxInfo) (strict : Bool := false)
    (desc : MultiDagAneDesc)
    (hDesc : extractMultiDagAne? prog = some desc)
    (hVal : validateMultiDagHwx prog hwx info strict = .ok ())
    (xs : desc.Inputs) :
    ∃ y, Machine.runProgram hwx info (desc.inputSurfaces xs) = .ok #[y] ∧
      ∀ (oi : Fin desc.outputs.size)
        (ch : Fin desc.outputs[oi].dims.c) (r : Fin desc.outputs[oi].dims.h)
        (col : Fin desc.outputs[oi].dims.w),
        elemAt desc.outputs[oi].dims (packedOutOffset desc.outputs oi.val) y ch r col =
          some (desc.eval (extractMultiDagAne_valid hDesc) xs oi ch r col) := by
  have hValid := extractMultiDagAne_valid hDesc
  have hSurfToList : (desc.inputSurfaces xs).toList =
      List.ofFn (fun i : Fin desc.inputs.size => surfaceOf desc.inputs[i].dims (xs i)) := by
    apply List.ext_getElem <;> simp [MultiDagAneDesc.inputSurfaces]
  have hInpToList : desc.inputs.toList = List.ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) := by
    apply List.ext_getElem <;> simp
  unfold validateMultiDagHwx at hVal; rw [hDesc] at hVal
  obtain ⟨text, hSlice, hv1⟩ := except_bind_ok_dag hVal; clear hVal
  obtain ⟨tasks, hDecode, hv2⟩ := except_bind_ok_dag hv1; clear hv1
  obtain ⟨_, hTGe, hv3⟩ := except_bind_ok_dag hv2; clear hv2; have hTGe : 1 ≤ tasks.size := by simpa using guardOk_ok_dag hTGe
  obtain ⟨_, hInSz, hv4⟩ := except_bind_ok_dag hv3; clear hv3; have hInSz := beq_iff_eq.mp (guardOk_ok_dag hInSz)
  obtain ⟨_, hOutSz, hv5⟩ := except_bind_ok_dag hv4; clear hv4; have hOutSz := beq_iff_eq.mp (guardOk_ok_dag hOutSz)
  obtain ⟨_, hInNdB, hv6⟩ := except_bind_ok_dag hv5; clear hv5; have hInNdB := guardOk_ok_dag hInNdB
  obtain ⟨_, hOutNdB, hv7⟩ := except_bind_ok_dag hv6; clear hv6; have hOutNdB := guardOk_ok_dag hOutNdB
  obtain ⟨out0, hOut0, hv8⟩ := except_bind_ok_dag hv7; clear hv7; have hOut0 := requireSome_ok_dag hOut0
  have hAfterSpan :
      (do
        let loc0 ← initDagLoc (info.surfaces.filter (fun s : ValidatedSurface => s.direction == SurfaceDirection.input)).toList desc.inputs.toList
        let lastUse := lastUseOfMulti desc.nodes.toList desc.outputs desc.nodes.size
        validateDagStepsWithCont hwx info out0 tasks.size lastUse
          (fun tid remTasks locF =>
            validatePackedOutputs info out0 desc.outputs 0 desc.outputs.toList tid remTasks locF [])
          0 0 desc.nodes.toList tasks.toList loc0) = .ok () := by
    dsimp only at hv8
    split at hv8
    · obtain ⟨_, _, hRest⟩ := except_bind_ok_dag hv8; exact hRest
    · obtain ⟨_, _, hRest⟩ := except_bind_ok_dag hv8; exact hRest
  clear hv8
  obtain ⟨loc0, hLoc0, hSteps⟩ := except_bind_ok_dag hAfterSpan; clear hAfterSpan
  have hOutsEq : info.surfaces.filter (·.direction == .output) = #[out0] := by
    cases h : info.surfaces.filter (·.direction == .output) with
    | mk l => cases l with
      | nil => rw [h] at hOutSz; simp at hOutSz
      | cons a t => cases t with
        | nil => rw [h] at hOut0; simp at hOut0; subst hOut0; rfl
        | cons _ _ => rw [h] at hOutSz; simp at hOutSz
  have ⟨hSpans, hLoc0Mem⟩ := initDagLoc_props hLoc0
  have hInNdList : ((info.surfaces.filter (·.direction == .input)).toList.map (·.sect.addr)).Nodup := by
    simpa using of_decide_eq_true hInNdB
  have hAllSurfSize : ((info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)).all
      (fun p => p.2.size == p.1.span.toNat / 2) = true := by
    rw [Array.all_eq_true]; intro idx hidx
    have hidx1 : idx < (info.surfaces.filter (·.direction == .input)).size := by simp at hidx; omega
    have hidx2 : idx < desc.inputs.size := by omega
    have hMem : ((info.surfaces.filter (·.direction == .input))[idx], desc.inputs[idx]) ∈
        (info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList := by
      have hlenZ : idx < ((info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList).length := by
        rw [List.length_zip, Array.length_toList, Array.length_toList]; omega
      have hGet : ((info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList)[idx]'hlenZ =
          ((info.surfaces.filter (·.direction == .input))[idx], desc.inputs[idx]) := by
        rw [List.getElem_zip]; rfl
      rw [← hGet]; exact List.getElem_mem hlenZ
    have hSp := hSpans _ _ hMem
    simp [MultiDagAneDesc.inputSurfaces, surfaceOf, hSp]
  let st0 : ProgState := {
    inputs := (info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)
    outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
    l2 := #[], scratch := #[]
  }
  rcases hValid with ⟨hI1, hI3, hN1, hO1, hIdNd, hInPos, envFinal, hNodesV, hOutsSpec⟩
  have hInv0 : LiveStateMatch out0 (initMultiDagEnv desc xs) loc0 st0 := by
    refine ⟨⟨Array.replicate (out0.span.toNat / 2) none, by simp [st0, hOutsEq]⟩, ?_⟩
    intro v reg d normed hm
    obtain ⟨s, hsMem, rfl, rfl⟩ := hLoc0Mem v reg d normed hm
    rw [hInpToList] at hsMem
    obtain ⟨i, hd, hid, hSurfMem, hEnvMem⟩ :=
      mem_zip_ofFn_find (info.surfaces.filter (·.direction == .input)).toList
        (fun j => desc.inputs[j]) xs (by rw [Array.length_toList]; exact hInSz) hsMem
    have hPosI := hInPos desc.inputs[i] (List.mem_iff_getElem.mpr ⟨i.val, by simp, rfl⟩)
    subst hd; subst hid
    have hEnvNd : ((initMultiDagEnv desc xs).map Prod.fst).Nodup := by
      have hmap : (initMultiDagEnv desc xs).map Prod.fst = desc.inputs.toList.map (·.id) := by
        apply List.ext_getElem <;> simp [initMultiDagEnv]
      rw [hmap]; exact hIdNd
    have hReadBuf : st0.readBuf (.inputSurf s.sect.addr s.span.toNat) =
        .ok (surfaceOf desc.inputs[i].dims (xs i)) := by
      have hZip : ((info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)).toList =
          (info.surfaces.filter (·.direction == .input)).toList.zip (desc.inputSurfaces xs).toList := by
        apply List.ext_getElem <;> simp
      have hFind : ∀ {α : Type} (a : Array α) (p : α → Bool), a.find? p = a.toList.find? p := fun a p => by
        cases a; simp
      dsimp only [ProgState.readBuf, st0]
      rw [hFind, hZip, hSurfToList, find_zip_nodup (f := fun s : ValidatedSurface => s.sect.addr) hInNdList hSurfMem]
    exact ⟨⟨hPosI.1, hPosI.2.1, hPosI.2.2, inputSurfRegion_stridesOk s desc.inputs[i].dims⟩,
      xs i, lookupDagVal_of_mem_nodup hEnvNd hEnvMem,
      ⟨surfaceOf desc.inputs[i].dims (xs i), hReadBuf,
        fun ch r col => surfaceOf_getD_inputPort desc.inputs[i].dims (xs i) ch r col⟩,
      fun hc => by cases hc⟩
  obtain ⟨vEnvMid, stMid, tsCompute, remTasks, afterComputeId, locMid,
      hTasksSplit, hAfterComputeId, hEvNodes, hRunCompute, hInvMid, hPackVal, _, _⟩ :=
    validateDagStepsWithCont_sound hNodesV (initMultiDagEnv_dom desc xs) hInv0 hSteps
  obtain ⟨stFinal, y, hRunPack, hyEq, hOutAll⟩ :=
    validatePackedOutputs_sound
      (by simp) (fun k hk => by simp) hInvMid (fun _ hj _ => by omega) hPackVal
  have hRunAll : Machine.runTasksFrom hwx info tasks.size 0 tasks.toList st0 = .ok stFinal := by
    rw [hTasksSplit, runTasksFrom_append_dag, hRunCompute]
    simp only [bind, Except.bind]
    have hIdEq : 0 + tsCompute.length = afterComputeId := hAfterComputeId.symm
    rw [hIdEq]
    exact hRunPack
  refine ⟨y, ?_, fun oi ch r col => ?_⟩
  · unfold Machine.runProgram
    have hInSurfSz : (desc.inputSurfaces xs).size = (info.surfaces.filter (·.direction == .input)).size := by
      simp [MultiDagAneDesc.inputSurfaces, hInSz]
    simp only [hSlice, hDecode, show ¬(tasks.size < 1) by omega, hInNdB, hOutNdB, hInSurfSz,
      hAllSurfSize, bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      bind, Except.bind, pure, Except.pure]
    change (Machine.runTasksFrom hwx info tasks.size 0 tasks.toList st0 >>=
      fun stF => pure (stF.outputs.map Prod.snd)) = .ok #[y]
    rw [hRunAll]; simp [hyEq, bind, Except.bind, pure, Except.pure]
  · clear hSteps hInv0 hInvMid hPackVal hRunCompute hRunPack hRunAll
    obtain ⟨tOut, htOutLu, ⟨bufOut, hReadOut, hElemOut⟩⟩ := hOutAll oi
    simp only [outputSurfRegionAt, ProgState.readBuf, hyEq, beq_self_eq_true, Array.find?_singleton,
      ↓reduceIte, Except.ok.injEq] at hReadOut; subst hReadOut
    have hEvalEq : desc.evalTensor xs oi = some tOut := by
      unfold MultiDagAneDesc.evalTensor
      rw [hEvNodes]
      dsimp only
      rw [htOutLu]
      simp
    have hEvalGet : desc.eval (extractMultiDagAne_valid hDesc) xs oi = tOut := by
      unfold MultiDagAneDesc.eval; simp [hEvalEq]
    rw [hEvalGet]
    have hElemOut' := hElemOut ch r col
    simp only [outputSurfRegionAt, MemPort.offset, Nat.add_assoc] at hElemOut'
    simpa only [elemAt, surfOffset, Nat.add_assoc] using hElemOut'

/-- When `validateMultiDagHwx` succeeds with `strict = true`, `prog` is guaranteed to be a
    `MultiDagAneProgram`. -/
theorem validateMultiDagHwx_strict_extract
    {prog : AneProgram} {hwx : ByteArray} {info : HwxInfo}
    (hVal : validateMultiDagHwx prog hwx info true = .ok ()) :
    MultiDagAneProgram prog := by
  unfold validateMultiDagHwx at hVal
  cases hExt : extractMultiDagAne? prog with
  | none => simp [hExt] at hVal
  | some _ => simp [MultiDagAneProgram, hExt]

-- ============================================================================
-- 5. `compileAneProgram` Validation Gate & End-to-End `S_c2_dag`
-- ============================================================================

private theorem finalizeAneCompile_dag_sound
    {aneIn a aneOut : AneProgram} {c cm : CompiledMachineProgram}
    (h : finalizeAneCompile aneIn a c = .ok (aneOut, cm))
    (htot : cm.verifySummary.total = aneIn.graph.nodes.size) :
    validateDagHwx aneIn cm.hwx cm.info = .ok () := by
  unfold finalizeAneCompile at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  have hAfter :
      (do
        if c.verifySummary.total == aneIn.graph.nodes.size then
          if aneIn.donations.isEmpty then
            validateDagHwx aneIn c.hwx c.info false
          else
            validateMultiDagHwx aneIn c.hwx c.info false
        else if a.stripAxis == 2 && a.stripCount > 1 &&
                c.verifySummary.total == a.stripCount * aneIn.graph.nodes.size then
          if aneIn.donations.isEmpty then
            Vane.Backend.ValidateStripDag.validateStripDagHwx aneIn a c.hwx c.info false
          else
            Vane.Backend.ValidateStripDag.validateMultiStripDagHwx aneIn a c.hwx c.info false
        pure (a, c)) = .ok (aneOut, cm) := by
    by_cases h1 : (c.verifySummary.total == 1) = true
    · simp only [h1, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := except_bind_ok_dag h
      obtain ⟨_, _, h⟩ := except_bind_ok_dag h
      exact h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      exact h
  have hPairEq : a = aneOut ∧ c = cm := by
    split at hAfter
    · split at hAfter <;> (obtain ⟨_, _, hPure⟩ := except_bind_ok_dag hAfter; cases hPure; exact ⟨rfl, rfl⟩)
    · split at hAfter
      · split at hAfter <;> (obtain ⟨_, _, hPure⟩ := except_bind_ok_dag hAfter; cases hPure; exact ⟨rfl, rfl⟩)
      · cases hAfter; exact ⟨rfl, rfl⟩
  rcases hPairEq with ⟨rfl, rfl⟩
  have hCond : (c.verifySummary.total == aneIn.graph.nodes.size) = true := by
    simp [htot]
  simp only [hCond, ↓reduceIte] at hAfter
  cases hDon : aneIn.donations.isEmpty with
  | true =>
    simp only [hDon, ↓reduceIte] at hAfter
    obtain ⟨_, hVal, hPure⟩ := except_bind_ok_dag hAfter
    cases hPure
    exact hVal
  | false =>
    unfold validateDagHwx extractDagAne?
    simp [hDon]

private theorem finalizeAneCompile_multi_dag_nonStrict_sound
    {aneIn a aneOut : AneProgram} {c cm : CompiledMachineProgram}
    (h : finalizeAneCompile aneIn a c = .ok (aneOut, cm))
    (hDon : aneIn.donations.isEmpty = false)
    (htot : cm.verifySummary.total = aneIn.graph.nodes.size) :
    validateMultiDagHwx aneIn cm.hwx cm.info false = .ok () := by
  unfold finalizeAneCompile at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  have hAfter :
      (do
        if c.verifySummary.total == aneIn.graph.nodes.size then
          if aneIn.donations.isEmpty then
            validateDagHwx aneIn c.hwx c.info false
          else
            validateMultiDagHwx aneIn c.hwx c.info false
        else if a.stripAxis == 2 && a.stripCount > 1 &&
                c.verifySummary.total == a.stripCount * aneIn.graph.nodes.size then
          if aneIn.donations.isEmpty then
            Vane.Backend.ValidateStripDag.validateStripDagHwx aneIn a c.hwx c.info false
          else
            Vane.Backend.ValidateStripDag.validateMultiStripDagHwx aneIn a c.hwx c.info false
        pure (a, c)) = .ok (aneOut, cm) := by
    by_cases h1 : (c.verifySummary.total == 1) = true
    · simp only [h1, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := except_bind_ok_dag h
      obtain ⟨_, _, h⟩ := except_bind_ok_dag h
      exact h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      exact h
  have hPairEq : a = aneOut ∧ c = cm := by
    split at hAfter
    · split at hAfter <;> (obtain ⟨_, _, hPure⟩ := except_bind_ok_dag hAfter; cases hPure; exact ⟨rfl, rfl⟩)
    · split at hAfter
      · split at hAfter <;> (obtain ⟨_, _, hPure⟩ := except_bind_ok_dag hAfter; cases hPure; exact ⟨rfl, rfl⟩)
      · cases hAfter; exact ⟨rfl, rfl⟩
  rcases hPairEq with ⟨rfl, rfl⟩
  have hCond : (c.verifySummary.total == aneIn.graph.nodes.size) = true := by
    simp [htot]
  simp only [hCond, hDon, Bool.false_eq_true, ↓reduceIte] at hAfter
  obtain ⟨_, hVal, hPure⟩ := except_bind_ok_dag hAfter
  cases hPure
  exact hVal

/-- Every unstripped `.ok (aneOut, cm)` returned by `compileAneProgram aneIn`
    (`cm.verifySummary.total = aneIn.graph.nodes.size`) has passed `validateDagHwx`. -/
theorem compileAneProgram_dag_validated
    (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram)
    (h : compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm))
    (htot : cm.verifySummary.total = aneIn.graph.nodes.size) :
    validateDagHwx aneIn cm.hwx cm.info = .ok () := by
  unfold compileAneProgram at h
  obtain ⟨aneSplit, _, h⟩ := except_bind_ok_dag h
  cases stripMode with
  | off =>
    obtain ⟨_, _, h⟩ := except_bind_ok_dag h
    obtain ⟨_, _, h⟩ := except_bind_ok_dag h
    exact finalizeAneCompile_dag_sound h htot
  | fixed hOut =>
    obtain ⟨_, _, h⟩ := except_bind_ok_dag h
    obtain ⟨_, _, h⟩ := except_bind_ok_dag h
    obtain ⟨_, _, h⟩ := except_bind_ok_dag h
    exact finalizeAneCompile_dag_sound h htot
  | auto =>
    dsimp only at h
    repeat
      first
        | exact finalizeAneCompile_dag_sound h htot
        | (cases h; exact finalizeAneCompile_dag_sound ‹_› htot)
        | (obtain ⟨_, _, h⟩ := except_bind_ok_dag h)
        | split at h

/-- Every unstripped donated `.ok (aneOut, cm)` returned by `compileAneProgram aneIn`
    (`aneIn.donations.isEmpty = false`, `cm.verifySummary.total = aneIn.graph.nodes.size`)
    has passed `validateMultiDagHwx`. -/
theorem compileAneProgram_multi_dag_nonStrict_validated
    (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram)
    (h : compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm))
    (hDon : aneIn.donations.isEmpty = false)
    (htot : cm.verifySummary.total = aneIn.graph.nodes.size) :
    validateMultiDagHwx aneIn cm.hwx cm.info false = .ok () := by
  unfold compileAneProgram at h
  obtain ⟨aneSplit, _, h⟩ := except_bind_ok_dag h
  cases stripMode with
  | off =>
    obtain ⟨_, _, h⟩ := except_bind_ok_dag h
    obtain ⟨_, _, h⟩ := except_bind_ok_dag h
    exact finalizeAneCompile_multi_dag_nonStrict_sound h hDon htot
  | fixed hOut =>
    obtain ⟨_, _, h⟩ := except_bind_ok_dag h
    obtain ⟨_, _, h⟩ := except_bind_ok_dag h
    obtain ⟨_, _, h⟩ := except_bind_ok_dag h
    exact finalizeAneCompile_multi_dag_nonStrict_sound h hDon htot
  | auto =>
    dsimp only at h
    repeat
      first
        | exact finalizeAneCompile_multi_dag_nonStrict_sound h hDon htot
        | (cases h; exact finalizeAneCompile_multi_dag_nonStrict_sound ‹_› hDon htot)
        | (obtain ⟨_, _, h⟩ := except_bind_ok_dag h)
        | split at h

/-- End-to-end soundness of C2's `compileAneProgram` for multi-task PE + NE Act DAGs. -/
theorem backend_dag_sound : Vane.Spec.S_c2_dag := by
  intro aneIn stripMode allowW aneOut cm hComp htot hDag xs
  exact validateDagHwx_sound aneIn cm.hwx cm.info false
    (compileAneProgram_dag_validated aneIn stripMode allowW aneOut cm hComp htot) hDag xs

/-- Unfolded form of `backend_dag_sound` (registered in `Test/Audit.lean`). -/
theorem s_c2_dag_unfolded :
    ∀ (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
      (aneOut : AneProgram) (cm : CompiledMachineProgram),
      compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm) →
      cm.verifySummary.total = aneIn.graph.nodes.size →
      (h : DagAneProgram aneIn) →
      ∀ (xs : DagAneInputs aneIn h),
        ∃ y, Machine.runProgram cm.hwx cm.info (dagAneInputSurfaces aneIn h xs) = .ok #[y] ∧
          ∀ (ch : Fin (dagAneOutDims aneIn h).c) (r : Fin (dagAneOutDims aneIn h).h)
            (col : Fin (dagAneOutDims aneIn h).w),
            elem (dagAneOutDims aneIn h) y ch r col = some (dagAneSem aneIn h xs ch r col) :=
  backend_dag_sound

end Vane.Proofs.V2