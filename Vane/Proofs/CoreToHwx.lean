module
public import Vane.Backend.LayoutSelect
public import Vane.IR.Passes.ViewSimplify
public import Vane.Proofs.CoreToHwx.Common
public import Vane.Proofs.CoreToHwx.Extract
public import Vane.Proofs.CoreToHwx.Validate
import Vane.Proofs.CoreIR
import Vane.Proofs.ProofHelpers
import Vane.Proofs.ViewSimplify
public import Vane.Proofs.CoreToHwx.SynOk
public import Vane.Proofs.CoreToHwx.ExtractNorm


public section


/-!
# End-to-End CoreIR → LayoutSelect Translation Validation Soundness Proof

Proves:
1. `coreFp16Sem_viewLaw : CoreViewLawful coreFp16Sem` and the extension bridge theorem
   `evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs` (in `CoreToHwx.Common`,
   publicly re-exported here).
2. `validateCoreToAne_multi_sound`, `validateCoreToAne_multi_sound_dagNorm`,
   `lowerCoreToAne_multi_sound`, and `lowerCoreToAne_multi_sound_dagNorm`.

Zero proofs of `Vane.Backend.LayoutSelect.lowerCoreToAneRaw` body; zero float reasoning.
-/

namespace Vane.Proofs

open Vane.Float16
open Vane.Pe
open Vane.Lut
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.ValidateCoreToAne
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs
open Vane.Proofs.ProofHelpers (option_ite_some_none option_ite_none_some except_ite_error_ok)


private theorem evalCoreFp16Outputs_destruct {g : SSAGraph CoreOp} {env : Env UInt16}
    {ys : List (TensorVal UInt16)} (h : evalCoreFp16Outputs g env = some ys) :
    inputShapesMatch env g.inputs.toList = true ∧
    ∃ qEnvF, evalNodes coreFp16QuantSem (liftFp16Env env) g.nodes.toList = some qEnvF ∧
      lookupAll (unliftFp16Env qEnvF) g.outputs.toList = some ys := by
  unfold evalCoreFp16Outputs evalGraphOutputs evalGraph at h
  rw [coreToHwx_inputShapesMatch_lift] at h
  cases hInMatch : inputShapesMatch env g.inputs.toList with
  | false => rw [hInMatch] at h; cases h
  | true =>
    rw [hInMatch] at h; simp only [↓reduceIte] at h
    cases hEv : evalNodes coreFp16QuantSem (liftFp16Env env) g.nodes.toList with
    | none => rw [hEv] at h; cases h
    | some qEnvF =>
      rw [hEv] at h; dsimp only at h
      cases hLuQ : lookupAll qEnvF g.outputs.toList with
      | none => rw [hLuQ] at h; cases h
      | some qOuts =>
        rw [hLuQ] at h; dsimp only [Option.bind_some] at h
        exact ⟨rfl, qEnvF, rfl, coreToHwx_lookupAll_unlift_eq hLuQ h⟩

theorem evalCoreFp16Outputs_dce (g : SSAGraph CoreOp) (hwf : WellFormed g)
    (env : Env UInt16) (ys : List (TensorVal UInt16))
    (h : evalCoreFp16Outputs g env = some ys) :
    evalCoreFp16Outputs (dce g) env = some ys := by
  unfold evalCoreFp16Outputs at h ⊢
  cases hev : evalGraphOutputs coreFp16QuantSem g (liftFp16Env env) with
  | none => rw [hev] at h; cases h
  | some qOuts =>
    rw [hev] at h; dsimp only [Option.bind_some] at h
    rw [evalGraph_dce coreFp16QuantSem g hwf (liftFp16Env env) qOuts hev]; exact h

theorem evalCoreFp16Outputs_viewSimplify (g : SSAGraph CoreOp) (hwf : WellFormed g)
    (fuel : Nat) (env : Env UInt16) (ys : List (TensorVal UInt16))
    (h : evalCoreFp16Outputs g env = some ys) :
    evalCoreFp16Outputs (viewSimplify g fuel) env = some ys := by
  unfold evalCoreFp16Outputs at h ⊢
  cases hev : evalGraphOutputs coreFp16QuantSem g (liftFp16Env env) with
  | none => rw [hev] at h; cases h
  | some qOuts =>
    rw [hev] at h; dsimp only [Option.bind_some] at h
    rw [(evalGraph_viewSimplify coreFp16QuantSem coreFp16QuantSem_viewLaw fuel).2 g hwf (liftFp16Env env) qOuts hev]
    exact h

private theorem extractMultiCoreDag_destruct {g : SSAGraph CoreOp} {cdesc : MultiCoreDagDesc}
    (h : extractMultiCoreDag? g = some cdesc) :
    ∃ (in0 : DagAneInput) (restInps : List DagAneInput) (sh0 : List Nat) (restShs : List (List Nat))
      (cNodes copyNodes : List DagAneNode) (sEnvFinal : CoreShapeEnv)
      (constEnvFinal : CoreConstEnv) (aliasFinal : CoreAliasEnv) (matFinal : CoreMatState)
      (nextSynthFinal nextSynthOut : ValueId) (cOuts : List DagAneOutput),
      let inpsL := in0 :: restInps
      let shsL := sh0 :: restShs
      extractDagInputsLogical g.inputs.toList = some (inpsL, shsL) ∧
      extractCoreDagNodes true (dagInputLogicalShapeEnv inpsL shsL) [] []
        {} (maxGraphValueId g + 1) g.nodes.toList =
        some (cNodes, sEnvFinal, constEnvFinal, aliasFinal, matFinal, nextSynthFinal) ∧
      dagNodesNormOk (inpsL.map (·.id) ++ staticNormedIds matFinal.staticInputs) cNodes = true ∧
      resolveCoreOutputs (dagInputLogicalShapeEnv inpsL shsL) sEnvFinal aliasFinal cNodes nextSynthFinal g.outputs.toList =
        some (copyNodes, cOuts, nextSynthOut) ∧
      cdesc = { inputs := inpsL.toArray, inputShapes := shsL.toArray,
                nodes := (cNodes ++ copyNodes).toArray, outputs := cOuts.toArray,
                staticInputs := matFinal.staticInputs.toArray } := by
  unfold extractMultiCoreDag? at h
  have ⟨_, h⟩ := option_ite_none_some h
  cases hInExt : extractDagInputsLogical g.inputs.toList with | none => rw [hInExt] at h; cases h | some inPair =>
  rcases inPair with ⟨inps, shs⟩
  cases inps with | nil => rw [hInExt] at h; cases h | cons in0 restInps =>
  cases shs with | nil => rw [hInExt] at h; cases h | cons sh0 restShs =>
  rw [hInExt] at h; dsimp only at h
  cases hNdExt : extractCoreDagNodes true (dagInputLogicalShapeEnv (in0 :: restInps) (sh0 :: restShs)) [] []
      {} (maxGraphValueId g + 1) g.nodes.toList with
  | none => rw [hNdExt] at h; cases h
  | some sext =>
    rcases sext with ⟨cNodes, sEnvFinal, constEnvFinal, aliasFinal, matFinal, nextSynthFinal⟩
    rw [hNdExt] at h; dsimp only at h
    have ⟨hNonEmptyCov, h⟩ := option_ite_none_some h
    have hNormOk : dagNodesNormOk ((in0 :: restInps).map (·.id) ++ staticNormedIds matFinal.staticInputs) cNodes = true :=
      Bool.not_eq_eq_eq_not.mp (Bool.or_eq_false_iff.mp hNonEmptyCov).2
    cases hOutsExt : resolveCoreOutputs (dagInputLogicalShapeEnv (in0 :: restInps) (sh0 :: restShs))
        sEnvFinal aliasFinal cNodes nextSynthFinal g.outputs.toList with
    | none => rw [hOutsExt] at h; cases h
    | some outTriple =>
      rcases outTriple with ⟨copyNodes, cOuts, nextSynthOut⟩
      rw [hOutsExt] at h; cases h
      exact ⟨in0, restInps, sh0, restShs, cNodes, copyNodes, sEnvFinal, constEnvFinal,
        aliasFinal, matFinal, nextSynthFinal, nextSynthOut, cOuts, rfl, hNdExt, hNormOk, hOutsExt, rfl⟩

private instance : LawfulBEq TensorDims where
  eq_of_beq h := tensorDims_eq_of_beq h
  rfl {a} := by cases a; change (_ == _ && (_ == _ && _ == _)) = true; simp

theorem validateCoreToAne_static_eq {g : SSAGraph CoreOp} {aneProg : AneProgram}
    {cdesc : MultiCoreDagDesc} {adesc : MultiDagAneDesc}
    (hExtCore : extractMultiCoreDag? g = some cdesc)
    (hExtAne : extractMultiDagAne? aneProg = some adesc)
    (hVal : validateCoreToAne g aneProg = .ok ()) :
    cdesc.staticInputs.toList.map (fun x => (x.dims, x.staticData?)) =
      adesc.staticInputs.toList.map (fun x => (x.dims, x.staticData?)) := by
  unfold validateCoreToAne at hVal
  rw [hExtCore, hExtAne] at hVal; dsimp only at hVal
  have ⟨_, hVal⟩ := except_ite_error_ok hVal
  have ⟨hStNeF, _⟩ := except_ite_error_ok hVal
  have hArrEq : cdesc.staticInputs.map (fun x => (x.dims, x.staticData?)) =
      adesc.staticInputs.map (fun x => (x.dims, x.staticData?)) := by
    have hBeq : (cdesc.staticInputs.map (fun x => (x.dims, x.staticData?)) ==
        adesc.staticInputs.map (fun x => (x.dims, x.staticData?))) = true := by
      unfold bne at hStNeF; exact Bool.not_eq_eq_eq_not.mp hStNeF
    exact beq_iff_eq.mp hBeq
  simpa only [Array.toList_map] using congrArg Array.toList hArrEq

theorem validateCoreToAne_planShape_eq {g : SSAGraph CoreOp} {aneProg : AneProgram}
    {cdesc : MultiCoreDagDesc} {adesc : MultiDagAneDesc}
    (hExtCore : extractMultiCoreDag? g = some cdesc)
    (hExtAne : extractMultiDagAne? aneProg = some adesc)
    (hVal : validateCoreToAne g aneProg = .ok ()) :
    let cPlan := packRuntimeInputPlanList cdesc.inputs.toList (!cdesc.staticInputs.isEmpty) cdesc.nodes.toList
    let aPlan := packRuntimeInputPlan adesc.inputs.toList adesc.nodes.toList
    cPlan.isPacked = aPlan.isPacked ∧
    cPlan.dedicatedRtIdxs = aPlan.dedicatedRtIdxs ∧
    cPlan.packedSlots.map (fun s => (s.rtIdx, s.inp.dims, s.byteOff, s.needsUnpack)) =
      aPlan.packedSlots.map (fun s => (s.rtIdx, s.inp.dims, s.byteOff, s.needsUnpack)) ∧
    cPlan.packedSurfDims = aPlan.packedSurfDims := by
  unfold validateCoreToAne at hVal
  rw [hExtCore, hExtAne] at hVal; dsimp only at hVal
  have ⟨_, hVal⟩ := except_ite_error_ok hVal
  have ⟨_, hVal⟩ := except_ite_error_ok hVal
  obtain ⟨_, _, hVal⟩ := except_bind_ok_c2a hVal
  have ⟨hPlanNeF, _⟩ := except_ite_error_ok hVal
  have hBeq : ((let cPlan := packRuntimeInputPlanList cdesc.inputs.toList (!cdesc.staticInputs.isEmpty) cdesc.nodes.toList
      (cPlan.isPacked, cPlan.dedicatedRtIdxs,
       cPlan.packedSlots.map (fun s => (s.rtIdx, s.inp.dims, s.byteOff, s.needsUnpack)),
       cPlan.packedSurfDims, cPlan.packedPhysIdx, cPlan.staticPhysIdx)) ==
      (let aPlan := packRuntimeInputPlan adesc.inputs.toList adesc.nodes.toList
       (aPlan.isPacked, aPlan.dedicatedRtIdxs,
        aPlan.packedSlots.map (fun s => (s.rtIdx, s.inp.dims, s.byteOff, s.needsUnpack)),
        aPlan.packedSurfDims, aPlan.packedPhysIdx, aPlan.staticPhysIdx))) = true := by
    unfold bne at hPlanNeF; exact Bool.not_eq_eq_eq_not.mp hPlanNeF
  have hEq := beq_iff_eq.mp hBeq
  simp only [Prod.mk.injEq] at hEq
  exact ⟨hEq.1, hEq.2.1, hEq.2.2.1, hEq.2.2.2.1⟩

private theorem validateCoreToAne_multi_sound_desc
    (g : SSAGraph CoreOp) (aneProg : AneProgram)
    (cdesc : MultiCoreDagDesc) (adesc : MultiDagAneDesc)
    (hExtCore : extractMultiCoreDag? g = some cdesc)
    (hExtAne : extractMultiDagAne? aneProg = some adesc)
    (hVal : validateCoreToAne g aneProg = .ok ()) :
    ∃ (hOutSz : adesc.outputs.size = cdesc.outputs.size)
      (hDims : ∀ oi : Fin cdesc.outputs.size,
        (adesc.outputs[oi.val]'(hOutSz.symm ▸ oi.isLt)).dims = cdesc.outputs[oi].dims)
      (_hNormImpl : adesc.needsInputNeNorm = true → cdesc.needsInputNeNorm = true),
      ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
        (dagNeedsInputNeNorm cdesc.nodes.toList (cdesc.outputs.toList.map (·.id))
          (staticNormedIds cdesc.staticInputs.toList) = true → EnvNeNorm env) →
        evalCoreFp16Outputs g env = some ysCore →
        ∃ (xs : adesc.Inputs)
          (hLen : ysCore.length = cdesc.outputs.size),
          (coreInputSurfacesLogicalList cdesc.inputs.toList cdesc.inputShapes.toList env).map List.toArray =
            some (adesc.inputSurfaces xs) ∧
          (EnvNonNaN env →
            ∀ (ii : Fin adesc.runtimeInputs.size)
              (ch : Fin adesc.runtimeInputs[ii].dims.c)
              (r : Fin adesc.runtimeInputs[ii].dims.h)
              (col : Fin adesc.runtimeInputs[ii].dims.w),
              isF16NaN (xs ii ch r col) = false) ∧
          (EnvNeNorm env →
            ∀ (ii : Fin adesc.runtimeInputs.size)
              (ch : Fin adesc.runtimeInputs[ii].dims.c)
              (r : Fin adesc.runtimeInputs[ii].dims.h)
              (col : Fin adesc.runtimeInputs[ii].dims.w),
              neNorm (xs ii ch r col) = xs ii ch r col) ∧
          ∀ (oi : Fin cdesc.outputs.size),
            let outSpec := cdesc.outputs[oi]
            let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
            ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
              ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                adesc.eval (extractMultiDagAne_valid hExtAne) xs
                  ⟨oi.val, hOutSz.symm ▸ oi.isLt⟩
                  ⟨ch.val, (hDims oi).symm ▸ ch.isLt⟩
                  ⟨r.val, (hDims oi).symm ▸ r.isLt⟩
                  ⟨col.val, (hDims oi).symm ▸ col.isLt⟩ =
                  yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                    flatIdx4D_lt_of_logicalToDims hsh ch r col⟩ := by
  unfold validateCoreToAne at hVal
  rw [hExtCore, hExtAne] at hVal; dsimp only at hVal
  have ⟨hNormGuardFalse, hVal⟩ := except_ite_error_ok hVal
  have hNormEqB := (Bool.or_eq_false_iff.mp hNormGuardFalse).1
  have hNormImpl : adesc.needsInputNeNorm = true → cdesc.needsInputNeNorm = true := fun hA => by
    cases hC : cdesc.needsInputNeNorm with
    | true => rfl
    | false => rw [hC, hA] at hNormEqB; cases hNormEqB
  have ⟨_, hVal⟩ := except_ite_error_ok hVal
  obtain ⟨relRt, hMatchRt, hRest0a⟩ := except_bind_ok_c2a hVal
  have ⟨_, hRest0⟩ := except_ite_error_ok hRest0a
  obtain ⟨relSt, hMatchSt, hRest1⟩ := except_bind_ok_c2a hRest0
  obtain ⟨relFinal, hValNodes, hOutCheck⟩ := except_bind_ok_c2a hRest1
  have ⟨hOutLenList, hOutEach⟩ := coreToHwx_checkOutputsRelated_props hOutCheck
  have hOutSz : adesc.outputs.size = cdesc.outputs.size := by
    simp only [Array.length_toList] at hOutLenList; exact hOutLenList
  have hDims : ∀ oi : Fin cdesc.outputs.size,
      (adesc.outputs[oi.val]'(hOutSz.symm ▸ oi.isLt)).dims = cdesc.outputs[oi].dims := fun oi =>
    (hOutEach oi.val (Array.length_toList.symm ▸ (hOutSz.symm ▸ oi.isLt)) (Array.length_toList.symm ▸ oi.isLt)).2
  refine ⟨hOutSz, hDims, hNormImpl, fun env ysCore hEnvNeNormCond hEvalOut => ?_⟩
  obtain ⟨in0, restInps, sh0, restShs, cNodes, copyNodes, sEnvFinal, constEnvFinal, aliasFinal,
    matFinal, nextSynthFinal, nextSynthOut, cOuts, hInExt, hNdExt, hNormOk, hOutsExt, hCdescEq⟩ :=
    extractMultiCoreDag_destruct hExtCore
  let inpsL := in0 :: restInps
  let shsL := sh0 :: restShs
  have hCdescInps : cdesc.inputs.toList = inpsL := by rw [hCdescEq]
  have hCdescShs : cdesc.inputShapes.toList = shsL := by rw [hCdescEq]
  have hCdescNodes : cdesc.nodes.toList = cNodes ++ copyNodes := by rw [hCdescEq]
  have hCdescOuts : cdesc.outputs.toList = cOuts := by rw [hCdescEq]
  have hCdescStatic : cdesc.staticInputs.toList = matFinal.staticInputs := by rw [hCdescEq]
  obtain ⟨hInMatch, qEnvFinal, hEvNodes, hLuU⟩ := evalCoreFp16Outputs_destruct hEvalOut
  let cEnvFinal := unliftFp16Env qEnvFinal
  have ⟨hYsLen, hYsEach⟩ := coreToHwx_lookupAll_props hLuU
  have ⟨_, hShLen, hInNodup, hShLog, hEnvOk, hRawMem, hInTyped⟩ := extractDagInputsLogical_props hInExt
  have hUnlLift : unliftFp16Env (liftFp16Env env) = env := unliftFp16Env_lift env
  have hMat0Valid : CoreMatStateValid (maxGraphValueId g + 1) (maxGraphValueId g + 1)
      (dagInputLogicalShapeEnv inpsL shsL) [] env {} :=
    ⟨(fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  have hInShapeLt : ∀ p ∈ dagInputLogicalShapeEnv inpsL shsL, p.1 < maxGraphValueId g + 1 := fun p hm => by
    obtain ⟨_, _, hraw⟩ := hRawMem p hm; exact Nat.lt_succ_of_le (maxGraphValueId_ge_input hraw)
  obtain ⟨cEnvExtFinal, hSynthLe, hShapeLtF, hTypedF, hAliasF, hExtAgreeFinal, hPres0, _, hMatValidF, hSatCore⟩ :=
    evalCoreNodes_quant_satisfies
      (Nat.le_refl _) (fun nd hnd => Nat.lt_succ_of_le (maxGraphValueId_ge_node hnd))
      hInShapeLt (fun p hm => logicalToDims_pos (hEnvOk p hm))
      (by rw [hUnlLift]; exact hInTyped hInMatch) (fun _ _ _ hl => by cases hl)
      (coreQuantEnvTyped_nil _) (by rw [hUnlLift]; exact coreAliasEnvValid_nil _ _) hMat0Valid
      (fun _ _ => by rw [hUnlLift]) hNdExt hEvNodes
  rw [hUnlLift] at hPres0
  have hSynOkCore := coreToHwx_extractCoreDagNodes_synOk hNdExt
  have hStaticNormed : ∀ v ∈ staticNormedIds matFinal.staticInputs, coreToHwx_EnvValNormed cEnvExtFinal v := by
    intro v hv t ht idx
    unfold staticNormedIds at hv
    obtain ⟨inp, hInpFilt, rfl⟩ := List.mem_map.mp hv
    obtain ⟨hInpMem, hWordsNorm⟩ := List.mem_filter.mp hInpFilt
    obtain ⟨_, _, _, ws, hSd, hWsSz, tMat, hsh, htMat, hPix⟩ := hMatValidF.1 inp hInpMem
    cases Option.some.inj (ht.symm.trans htMat)
    have hWsAll : ∀ (k : Nat) (hk : k < ws.size), neNorm ws[k] = ws[k] := by
      unfold staticWordsNeNorm at hWordsNorm; rw [hSd] at hWordsNorm
      intro k hk
      have h1 := Array.all_eq_true.mp hWordsNorm k hk
      exact beq_iff_eq.mp h1
    have hProdEq : shapeProd t.shape = inp.dims.c * (inp.dims.h * inp.dims.w) := by
      have hGen : ∀ (sh : List Nat), logicalToDims? sh = some inp.dims →
          shapeProd sh = inp.dims.c * (inp.dims.h * inp.dims.w) := by
        intro sh hsh'
        unfold logicalToDims? at hsh'
        split at hsh'
        · split at hsh'
          · rw [← Option.some.inj hsh']; simp [shapeProd]
          · cases hsh'
        · split at hsh'
          · rw [← Option.some.inj hsh']; simp [shapeProd, Nat.mul_assoc]
          · cases hsh'
        · split at hsh'
          · rw [← Option.some.inj hsh']; simp [shapeProd]
          · cases hsh'
        · cases hsh'
      exact hGen t.shape hsh
    have hIdxLt : idx.val < inp.dims.c * (inp.dims.h * inp.dims.w) := hProdEq ▸ idx.isLt
    have hHwPos : 0 < inp.dims.h * inp.dims.w := Nat.mul_pos (hMatValidF.1 inp hInpMem).2.2.1.2.1 (hMatValidF.1 inp hInpMem).2.2.1.2.2
    have hWPos : 0 < inp.dims.w := (hMatValidF.1 inp hInpMem).2.2.1.2.2
    let ch : Fin inp.dims.c := ⟨idx.val / (inp.dims.h * inp.dims.w), Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
    let rem := idx.val % (inp.dims.h * inp.dims.w)
    have hRemLt : rem < inp.dims.h * inp.dims.w := Nat.mod_lt _ hHwPos
    let r : Fin inp.dims.h := ⟨rem / inp.dims.w, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
    let col : Fin inp.dims.w := ⟨rem % inp.dims.w, Nat.mod_lt _ hWPos⟩
    have hFlatEq : flatIdx4D inp.dims ch.val r.val col.val = idx.val := by
      dsimp only [flatIdx4D, ch, r, col, rem]
      have h1 := Nat.div_add_mod idx.val (inp.dims.h * inp.dims.w)
      have h2 := Nat.div_add_mod (idx.val % (inp.dims.h * inp.dims.w)) inp.dims.w
      rw [Nat.mul_comm inp.dims.w] at h2
      rw [Nat.mul_comm (inp.dims.h * inp.dims.w)] at h1
      omega
    have hPixIdx := hPix ch r col
    unfold tensorValToTensorLogical at hPixIdx
    have hDataEq : t.data idx = ws.getD idx.val 0x0000 := by
      rw [← hFlatEq]
      have hFinEq : (⟨flatIdx4D inp.dims ch.val r.val col.val, flatIdx4D_lt_of_logicalToDims hsh ch r col⟩ : Fin (shapeProd t.shape)) = idx :=
        Fin.ext hFlatEq
      rw [← hFinEq]; exact hPixIdx
    rw [hDataEq]
    simp only [Array.getD, hWsSz ▸ hIdxLt, ↓reduceDIte]
    exact hWsAll idx.val (hWsSz ▸ hIdxLt)
  have hTrNormed : ∀ cn ∈ cNodes, coreToHwx_TransposeOutNormed cEnvExtFinal cn := by
    cases hNeed : dagNeedsInputNeNorm cdesc.nodes.toList (cdesc.outputs.toList.map (·.id))
        (staticNormedIds cdesc.staticInputs.toList) with
    | false =>
      have hFree : dagNormFreeAux (staticNormedIds matFinal.staticInputs) (cOuts.map (·.id)) (cNodes ++ copyNodes) = true := by
        unfold dagNeedsInputNeNorm at hNeed
        rw [hCdescNodes, hCdescOuts, hCdescStatic] at hNeed; exact Bool.not_eq_eq_eq_not.mp hNeed
      exact coreToHwx_coreNodes_normed_of_dagNodesNormOk (fun cn hcn => (hSatCore cn hcn).1) hSynOkCore
        (coreToHwx_dagNodesNormOk_of_dagNormFreeAux_append hFree) (fun _ h => h) hStaticNormed
    | true =>
      have hEnvN := hEnvNeNormCond hNeed
      have hInNormed : ∀ v ∈ inpsL.map (·.id) ++ staticNormedIds matFinal.staticInputs, coreToHwx_EnvValNormed cEnvExtFinal v := by
        intro v hv
        rcases List.mem_append.mp hv with hvRt | hvSt
        · intro t ht
          obtain ⟨inp, hInpMem, rfl⟩ := List.mem_map.mp hvRt
          obtain ⟨idxI, hIdxLt, hEqInp⟩ := List.mem_iff_getElem.mp hInpMem
          have hluS := coreToHwx_lookupLogicalShape_dagInputLogicalShapeEnv_of_nodup hShLen hInNodup idxI hIdxLt (hShLen ▸ hIdxLt)
          rw [hEqInp] at hluS
          obtain ⟨p, hp, hpid⟩ := lookupLogicalShape_mem_id hluS
          rw [hExtAgreeFinal inp.id (hpid ▸ hInShapeLt p hp), hPres0 inp.id _ _ hluS] at ht
          exact hEnvN inp.id t ht
        · exact hStaticNormed v hvSt
      exact coreToHwx_coreNodes_normed_of_dagNodesNormOk (fun cn hcn => (hSatCore cn hcn).1) hSynOkCore
        hNormOk (fun _ h => h) hInNormed
  have hOversizedN : ∀ rOut, rOut < maxGraphValueId g + 1 →
      isOversizedTransposeProducer cNodes rOut = true → coreToHwx_EnvValNormed cEnvFinal rOut := by
    intro rOut hRLt hOv t ht
    unfold isOversizedTransposeProducer at hOv; rw [List.any_eq_true] at hOv
    rcases hOv with ⟨cn, hcnMem, hcnPred⟩
    cases cn with
    | transpose cIn trOut inD trOutD perm =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcnPred; rcases hcnPred with ⟨rfl, hOvTr⟩
      exact hTrNormed (.transpose cIn trOut inD trOutD perm) hcnMem
        (coreToHwx_isOversizedTranspose_ne_id hOvTr) t (by rw [hExtAgreeFinal trOut hRLt]; exact ht)
    | _ => cases hcnPred
  obtain ⟨cEnvExtOut, _, hPresExtOut, hSatCopy, hOutsLen, hOutsValEq⟩ :=
    coreToHwx_resolveCoreOutputs_satisfies hShapeLtF hTypedF hAliasF hOversizedN hSynthLe hExtAgreeFinal hOutsExt
  have hLen : ysCore.length = cdesc.outputs.size := by
    rw [← Array.length_toList, hCdescOuts, hOutsLen, hYsLen]
  have hSatAll : ∀ cn ∈ cNodes ++ copyNodes, CoreNodeSatisfied cEnvExtOut cn := fun cn hcn => by
    rcases List.mem_append.mp hcn with hm1 | hm2
    · obtain ⟨hsat, houtLt, hinLt⟩ := hSatCore cn hm1
      exact coreNodeSatisfied_of_agree hsat (hPresExtOut cn.outId houtLt) (fun v hv => hPresExtOut v (hinLt v hv))
    · exact hSatCopy cn hm2
  have hPres0Ext : ∀ v logSh d, lookupLogicalShape (dagInputLogicalShapeEnv inpsL shsL) v = some (logSh, d) →
      cEnvExtOut v = env v := fun v logSh d hlv => by
    obtain ⟨p, hp, hpid⟩ := lookupLogicalShape_mem_id hlv
    have hvLt : v < maxGraphValueId g + 1 := hpid ▸ hInShapeLt p hp
    rw [hPresExtOut v (Nat.lt_of_lt_of_le hvLt hSynthLe), hExtAgreeFinal v hvLt]
    exact hPres0 v logSh d hlv
  have hStValidOut : ∀ c ∈ cdesc.staticInputs.toList,
      ∃ ws, c.staticData? = some ws ∧
        ∃ (tMat : TensorVal UInt16) (hsh : logicalToDims? tMat.shape = some c.dims),
          cEnvExtOut c.id = some tMat ∧
          ∀ ch r col, tensorValToTensorLogical c.dims tMat hsh ch r col =
            ws.getD (flatIdx4D c.dims ch.val r.val col.val) 0x0000 := by
    intro c hc
    rw [hCdescStatic] at hc
    obtain ⟨_, hLt, _, ws, hSd, _, tMat, hsh, htMat, hPix⟩ := hMatValidF.1 c hc
    exact ⟨ws, hSd, tMat, hsh, (hPresExtOut c.id hLt).trans htMat, hPix⟩
  rcases extractMultiDagAne_valid hExtAne with ⟨_, _, _, _, hAInNd, _, _, hNodesV, hOutsAne⟩
  obtain ⟨xs, hSurfsEq, hDom0, hRel0, hNonNaNxs, hNeNormXs⟩ :=
    coreToHwx_validateCoreToAne_multi_inputs_aux hCdescInps hCdescShs hShLen hShLog hInNodup
      (hInTyped hInMatch) hPres0Ext hAInNd hMatchRt hMatchSt hStValidOut
  obtain ⟨vEnvFinal, hEvDag, hShapesOut⟩ :=
    evalDagNodes_valid (coreToHwx_initMultiDagEnv_shapesMatch_c2a adesc xs) hNodesV
  have ⟨hDom0', hRel0'⟩ := closeIdentitySlices_sound
    (fun cn hm => hSatAll cn (hCdescNodes ▸ hm)) hDom0 hRel0
  have hRelFinal := validateDagNodes_sound
    (fun cn hm => hSatAll cn (hCdescNodes ▸ hm)) hNodesV hDom0' hRel0' hValNodes hEvDag
  refine ⟨xs, hLen, hSurfsEq, hNonNaNxs, hNeNormXs, fun oi => ?_⟩
  let oiA : Fin adesc.outputs.size := ⟨oi.val, hOutSz.symm ▸ oi.isLt⟩
  have hOutMemA : adesc.outputs[oiA] ∈ adesc.outputs.toList := Array.getElem_mem_toList oiA.isLt
  obtain ⟨tOut, htOut⟩ := hShapesOut _ _ (hOutsAne _ hOutMemA).2
  obtain ⟨cOutVal, hOutLogA, hOutEnvExt, hOutEq⟩ :=
    hRelFinal _ _ (hOutEach oi.val (Array.length_toList.symm ▸ oiA.isLt) (Array.length_toList.symm ▸ oi.isLt)).1 _ tOut htOut
  have hOiOuts : oi.val < cOuts.length := hCdescOuts ▸ (Array.length_toList.symm ▸ oi.isLt)
  have hOiRaw : oi.val < g.outputs.toList.length := hOutsLen ▸ hOiOuts
  have hOutSpecEq : cOuts[oi.val]'hOiOuts = cdesc.outputs[oi] := by
    simp only [Fin.getElem_fin, ← Array.getElem_toList, hCdescOuts]
  obtain ⟨cOutVal2, yVal2, hOutLog2, hyLog2, hExt2, hFin2, hPix2⟩ :=
    hOutsValEq oi.val hOiOuts hOiRaw
  generalize hCoEq : cOuts[oi.val]'hOiOuts = cO at hOutSpecEq hOutLog2 hyLog2 hExt2 hPix2
  subst hOutSpecEq
  have hYLookupI := hYsEach oi.val (hLen.symm ▸ oi.isLt) hOiRaw
  have hCOutEq : cOutVal2 = cOutVal := Option.some.inj (hExt2.symm.trans hOutEnvExt)
  have hYEq : yVal2 = ysCore[oi.val]'(hLen.symm ▸ oi.isLt) := Option.some.inj (hFin2.symm.trans hYLookupI)
  subst hCOutEq
  have hyLogCore : logicalToDims? (ysCore[oi.val]'(hLen.symm ▸ oi.isLt)).shape = some cdesc.outputs[oi].dims :=
    hYEq ▸ hyLog2
  have hEvalGet : adesc.eval (extractMultiDagAne_valid hExtAne) xs oiA = tOut := by
    have hEvalTensor : adesc.evalTensor xs oiA = some tOut := by
      unfold MultiDagAneDesc.evalTensor; rw [hEvDag]; dsimp only; rw [htOut]; simp only [↓reduceDIte]
    unfold MultiDagAneDesc.eval; simp only [hEvalTensor, Option.get_some]
  refine ⟨hyLogCore, fun ch r col => ?_⟩
  dsimp only [oiA] at hEvalGet
  rw [hEvalGet, hOutEq]
  exact (coreToHwx_tensorValToTensorLogical_dim_eq (hDims oi) cOutVal2 hOutLogA hOutLog2 ch r col).trans
    ((hPix2 ch r col).trans (by cases hYEq; rfl))

/-- Multi-output soundness theorem for the `CoreOp` → `AneProgram` translation validator
    (`validateCoreToAne`), supporting `outputs.size ≥ 1` and native 2D/3D/4D logical shapes,
    preserving `EnvNonNaN` on inputs. -/
theorem validateCoreToAne_multi_sound
    (g : SSAGraph CoreOp) (aneProg : AneProgram)
    (hCore : MultiCoreDagGraph g)
    (hVal : validateCoreToAne g aneProg = .ok ()) :
    ∃ (hDag : MultiDagAneProgram aneProg)
      (hOutSz : (multiDagAneDesc aneProg hDag).outputs.size = (multiCoreDagOuts g hCore).size)
      (hDims : ∀ oi : Fin (multiCoreDagOuts g hCore).size,
        ((multiDagAneDesc aneProg hDag).outputs[oi.val]'(hOutSz.symm ▸ oi.isLt)).dims =
          (multiCoreDagOuts g hCore)[oi].dims)
      (_hNormImpl : (multiDagAneDesc aneProg hDag).needsInputNeNorm = true →
        (multiCoreDagDesc g hCore).needsInputNeNorm = true),
      ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
        ((multiCoreDagDesc g hCore).needsInputNeNorm = true → EnvNeNorm env) →
        evalCoreFp16Outputs g env = some ysCore →
        ∃ (xs : (multiDagAneDesc aneProg hDag).Inputs)
          (hLen : ysCore.length = (multiCoreDagOuts g hCore).size),
          multiCoreInputSurfaces g hCore env = some ((multiDagAneDesc aneProg hDag).inputSurfaces xs) ∧
          (EnvNonNaN env →
            ∀ (ii : Fin (multiDagAneDesc aneProg hDag).runtimeInputs.size)
              (ch : Fin (multiDagAneDesc aneProg hDag).runtimeInputs[ii].dims.c)
              (r : Fin (multiDagAneDesc aneProg hDag).runtimeInputs[ii].dims.h)
              (col : Fin (multiDagAneDesc aneProg hDag).runtimeInputs[ii].dims.w),
              isF16NaN (xs ii ch r col) = false) ∧
          (EnvNeNorm env →
            ∀ (ii : Fin (multiDagAneDesc aneProg hDag).runtimeInputs.size)
              (ch : Fin (multiDagAneDesc aneProg hDag).runtimeInputs[ii].dims.c)
              (r : Fin (multiDagAneDesc aneProg hDag).runtimeInputs[ii].dims.h)
              (col : Fin (multiDagAneDesc aneProg hDag).runtimeInputs[ii].dims.w),
              neNorm (xs ii ch r col) = xs ii ch r col) ∧
          ∀ (oi : Fin (multiCoreDagOuts g hCore).size),
            let outSpec := (multiCoreDagOuts g hCore)[oi]
            let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
            ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
              ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                (multiDagAneDesc aneProg hDag).eval (multiDagAneDesc_valid aneProg hDag) xs
                  ⟨oi.val, hOutSz.symm ▸ oi.isLt⟩
                  ⟨ch.val, (hDims oi).symm ▸ ch.isLt⟩
                  ⟨r.val, (hDims oi).symm ▸ r.isLt⟩
                  ⟨col.val, (hDims oi).symm ▸ col.isLt⟩ =
                  yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                    flatIdx4D_lt_of_logicalToDims hsh ch r col⟩ := by
  have hExtCore : extractMultiCoreDag? g = some (multiCoreDagDesc g hCore) := (Option.some_get hCore).symm
  have hVal' := hVal
  unfold validateCoreToAne at hVal'; rw [hExtCore] at hVal'; dsimp only at hVal'
  cases hExtAne : extractMultiDagAne? aneProg with
  | none => rw [hExtAne] at hVal'; cases hVal'
  | some _ =>
    have hDag : MultiDagAneProgram aneProg := by unfold MultiDagAneProgram; rw [hExtAne]; rfl
    obtain ⟨hOutSz, hDims, hNormImpl, hRun⟩ :=
      validateCoreToAne_multi_sound_desc g aneProg (multiCoreDagDesc g hCore)
        (multiDagAneDesc aneProg hDag) hExtCore (Option.some_get hDag).symm hVal
    exact ⟨hDag, hOutSz, hDims, hNormImpl, fun env ysCore hNeNorm hEval =>
      hRun env ysCore (fun hD => hNeNorm (by unfold MultiCoreDagDesc.needsInputNeNorm; simp [hD])) hEval⟩

/-- Tighter variant of `validateCoreToAne_multi_sound` gated only on pure `dagNeedsInputNeNorm`
    (independent of single-stage runtime input packing). -/
theorem validateCoreToAne_multi_sound_dagNorm
    (g : SSAGraph CoreOp) (aneProg : AneProgram)
    (hCore : MultiCoreDagGraph g)
    (hVal : validateCoreToAne g aneProg = .ok ()) :
    ∃ (hDag : MultiDagAneProgram aneProg)
      (hOutSz : (multiDagAneDesc aneProg hDag).outputs.size = (multiCoreDagOuts g hCore).size)
      (hDims : ∀ oi : Fin (multiCoreDagOuts g hCore).size,
        ((multiDagAneDesc aneProg hDag).outputs[oi.val]'(hOutSz.symm ▸ oi.isLt)).dims =
          (multiCoreDagOuts g hCore)[oi].dims)
      (_hNormImpl : (multiDagAneDesc aneProg hDag).needsInputNeNorm = true →
        (multiCoreDagDesc g hCore).needsInputNeNorm = true),
      ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
        (dagNeedsInputNeNorm (multiCoreDagDesc g hCore).nodes.toList
          ((multiCoreDagDesc g hCore).outputs.toList.map (·.id))
          (staticNormedIds (multiCoreDagDesc g hCore).staticInputs.toList) = true → EnvNeNorm env) →
        evalCoreFp16Outputs g env = some ysCore →
        ∃ (xs : (multiDagAneDesc aneProg hDag).Inputs)
          (hLen : ysCore.length = (multiCoreDagOuts g hCore).size),
          multiCoreInputSurfaces g hCore env = some ((multiDagAneDesc aneProg hDag).inputSurfaces xs) ∧
          (EnvNonNaN env →
            ∀ (ii : Fin (multiDagAneDesc aneProg hDag).runtimeInputs.size)
              (ch : Fin (multiDagAneDesc aneProg hDag).runtimeInputs[ii].dims.c)
              (r : Fin (multiDagAneDesc aneProg hDag).runtimeInputs[ii].dims.h)
              (col : Fin (multiDagAneDesc aneProg hDag).runtimeInputs[ii].dims.w),
              isF16NaN (xs ii ch r col) = false) ∧
          (EnvNeNorm env →
            ∀ (ii : Fin (multiDagAneDesc aneProg hDag).runtimeInputs.size)
              (ch : Fin (multiDagAneDesc aneProg hDag).runtimeInputs[ii].dims.c)
              (r : Fin (multiDagAneDesc aneProg hDag).runtimeInputs[ii].dims.h)
              (col : Fin (multiDagAneDesc aneProg hDag).runtimeInputs[ii].dims.w),
              neNorm (xs ii ch r col) = xs ii ch r col) ∧
          ∀ (oi : Fin (multiCoreDagOuts g hCore).size),
            let outSpec := (multiCoreDagOuts g hCore)[oi]
            let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
            ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
              ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                (multiDagAneDesc aneProg hDag).eval (multiDagAneDesc_valid aneProg hDag) xs
                  ⟨oi.val, hOutSz.symm ▸ oi.isLt⟩
                  ⟨ch.val, (hDims oi).symm ▸ ch.isLt⟩
                  ⟨r.val, (hDims oi).symm ▸ r.isLt⟩
                  ⟨col.val, (hDims oi).symm ▸ col.isLt⟩ =
                  yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                    flatIdx4D_lt_of_logicalToDims hsh ch r col⟩ := by
  have hExtCore : extractMultiCoreDag? g = some (multiCoreDagDesc g hCore) := (Option.some_get hCore).symm
  have hVal' := hVal
  unfold validateCoreToAne at hVal'; rw [hExtCore] at hVal'; dsimp only at hVal'
  cases hExtAne : extractMultiDagAne? aneProg with
  | none => rw [hExtAne] at hVal'; cases hVal'
  | some _ =>
    have hDag : MultiDagAneProgram aneProg := by unfold MultiDagAneProgram; rw [hExtAne]; rfl
    obtain ⟨hOutSz, hDims, hNormImpl, hRun⟩ :=
      validateCoreToAne_multi_sound_desc g aneProg (multiCoreDagDesc g hCore)
        (multiDagAneDesc aneProg hDag) hExtCore (Option.some_get hDag).symm hVal
    exact ⟨hDag, hOutSz, hDims, hNormImpl, hRun⟩

private theorem packRuntimeInputSurface_congr_planShape
    {p1 p2 : RuntimeInputPackPlan} {rtSurfs : Array (Machine.Surface UInt16)}
    (hSlots : p1.packedSlots.map (fun s => (s.rtIdx, s.inp.dims, s.byteOff, s.needsUnpack)) =
      p2.packedSlots.map (fun s => (s.rtIdx, s.inp.dims, s.byteOff, s.needsUnpack)))
    (hDims : p1.packedSurfDims = p2.packedSurfDims) :
    packRuntimeInputSurface p1 rtSurfs = packRuntimeInputSurface p2 rtSurfs := by
  unfold packRuntimeInputSurface
  rw [hDims]
  have hMap : p1.packedSlots.map (fun s => (s.byteOff, rtSurfs.getD s.rtIdx #[])) =
      p2.packedSlots.map (fun s => (s.byteOff, rtSurfs.getD s.rtIdx #[])) := by
    have h := congrArg (List.map fun t : Nat × TensorDims × Nat × Bool => (t.2.2.1, rtSurfs.getD t.1 #[])) hSlots
    simpa only [List.map_map, Function.comp_def] using h
  rw [hMap]

theorem hwxInputSurfaces_eq_of_runtime_and_static
    {g : SSAGraph CoreOp} {aneProg : AneProgram}
    {hMultiCore : MultiCoreDagGraph g} {hMultiDag : MultiDagAneProgram aneProg}
    {env : Env UInt16} {xsM : (multiDagAneDesc aneProg hMultiDag).Inputs}
    (hVal : validateCoreToAne g aneProg = .ok ())
    (hRtSurfs : multiCoreInputSurfaces g hMultiCore env =
      some ((multiDagAneDesc aneProg hMultiDag).inputSurfaces xsM)) :
    multiCoreHwxInputSurfaces g hMultiCore env =
      some ((multiDagAneDesc aneProg hMultiDag).hwxInputSurfaces xsM) := by
  have hExtMC : extractMultiCoreDag? g = some (multiCoreDagDesc g hMultiCore) :=
    (Option.some_get hMultiCore).symm
  have hExtMA : extractMultiDagAne? aneProg = some (multiDagAneDesc aneProg hMultiDag) :=
    (Option.some_get hMultiDag).symm
  have hStMap := validateCoreToAne_static_eq hExtMC hExtMA hVal
  obtain ⟨hPackedEq, hDedEq, hSlotsEq, hDimsEq⟩ :=
    validateCoreToAne_planShape_eq hExtMC hExtMA hVal
  have hStListEmpty : (multiCoreDagDesc g hMultiCore).staticInputs.toList.isEmpty =
      (multiDagAneDesc aneProg hMultiDag).staticInputs.toList.isEmpty := by
    have hLen := congrArg List.length hStMap
    simp only [List.length_map] at hLen
    cases h1 : (multiCoreDagDesc g hMultiCore).staticInputs.toList <;>
      cases h2 : (multiDagAneDesc aneProg hMultiDag).staticInputs.toList
    · rfl
    · simp only [h1, h2, List.length_nil, List.length_cons] at hLen; omega
    · simp only [h1, h2, List.length_nil, List.length_cons] at hLen; omega
    · rfl
  have hPackEq : packStaticConstSurface (multiCoreDagDesc g hMultiCore).staticInputs.toList =
      packStaticConstSurface (multiDagAneDesc aneProg hMultiDag).staticInputs.toList :=
    packStaticConstSurface_congr hStMap
  have hSurfEq := packRuntimeInputSurface_congr_planShape
    (rtSurfs := (multiDagAneDesc aneProg hMultiDag).inputSurfaces xsM) hSlotsEq hDimsEq
  unfold multiCoreInputSurfaces at hRtSurfs; dsimp only at hRtSurfs
  unfold multiCoreHwxInputSurfaces MultiDagAneDesc.hwxInputSurfaces packPhysicalInputSurfaces; dsimp only
  cases hCL : coreInputSurfacesLogicalList (multiCoreDagDesc g hMultiCore).inputs.toList
      (multiCoreDagDesc g hMultiCore).inputShapes.toList env with
  | none => rw [hCL] at hRtSurfs; cases hRtSurfs
  | some ss =>
    rw [hCL] at hRtSurfs; simp only [Option.map_some, Option.some.injEq] at hRtSurfs ⊢
    rw [hRtSurfs, hPackedEq, hDedEq, hStListEmpty, hPackEq, hSurfEq]

-- ============================================================================
-- 5. `lowerCoreToAne` Gate
-- ============================================================================

/-- Every `.ok prog` returned by `lowerCoreToAne g opts` has passed `validateCoreToAne g prog`. -/
theorem lowerCoreToAne_validated (g : SSAGraph CoreOp) (opts : LayoutSelectOptions)
    (prog : AneProgram) (h : lowerCoreToAne g opts = .ok prog) :
    validateCoreToAne g prog = .ok () := by
  unfold lowerCoreToAne at h
  obtain ⟨_, _, hFin⟩ := except_bind_ok_c2a h
  unfold finalizeLowerCoreToAne at hFin
  obtain ⟨_, hVal, hPure⟩ := except_bind_ok_c2a hFin
  cases hPure; exact hVal

/-- Fail-closed gate: whenever `lowerCoreToAne g opts = .ok prog`,
    `g` is guaranteed to lie inside the modelled `MultiCoreDagGraph` subset. -/
theorem lowerCoreToAne_strict_multiCoreDag (g : SSAGraph CoreOp) (opts : LayoutSelectOptions)
    (prog : AneProgram)
    (h : lowerCoreToAne g opts = .ok prog) :
    MultiCoreDagGraph g := by
  have hVal := lowerCoreToAne_validated g opts prog h
  unfold validateCoreToAne at hVal; unfold MultiCoreDagGraph
  cases hext : extractMultiCoreDag? g with
  | none => rw [hext] at hVal; cases hVal
  | some _ => rfl

/-- Multi-output soundness of `Vane.Backend.LayoutSelect.lowerCoreToAne`. -/
theorem lowerCoreToAne_multi_sound (g : SSAGraph CoreOp) (opts : LayoutSelectOptions)
    (aneProg : AneProgram) (hCore : MultiCoreDagGraph g)
    (hLower : lowerCoreToAne g opts = .ok aneProg) :
    ∃ (hDag : MultiDagAneProgram aneProg)
      (hOutSz : (multiDagAneDesc aneProg hDag).outputs.size = (multiCoreDagOuts g hCore).size)
      (hDims : ∀ oi : Fin (multiCoreDagOuts g hCore).size,
        ((multiDagAneDesc aneProg hDag).outputs[oi.val]'(hOutSz.symm ▸ oi.isLt)).dims =
          (multiCoreDagOuts g hCore)[oi].dims)
      (_hNormImpl : (multiDagAneDesc aneProg hDag).needsInputNeNorm = true →
        (multiCoreDagDesc g hCore).needsInputNeNorm = true),
      ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
        ((multiCoreDagDesc g hCore).needsInputNeNorm = true → EnvNeNorm env) →
        evalCoreFp16Outputs g env = some ysCore →
        ∃ (xs : (multiDagAneDesc aneProg hDag).Inputs)
          (hLen : ysCore.length = (multiCoreDagOuts g hCore).size),
          multiCoreInputSurfaces g hCore env = some ((multiDagAneDesc aneProg hDag).inputSurfaces xs) ∧
          (EnvNonNaN env →
            ∀ (ii : Fin (multiDagAneDesc aneProg hDag).runtimeInputs.size)
              (ch : Fin (multiDagAneDesc aneProg hDag).runtimeInputs[ii].dims.c)
              (r : Fin (multiDagAneDesc aneProg hDag).runtimeInputs[ii].dims.h)
              (col : Fin (multiDagAneDesc aneProg hDag).runtimeInputs[ii].dims.w),
              isF16NaN (xs ii ch r col) = false) ∧
          (EnvNeNorm env →
            ∀ (ii : Fin (multiDagAneDesc aneProg hDag).runtimeInputs.size)
              (ch : Fin (multiDagAneDesc aneProg hDag).runtimeInputs[ii].dims.c)
              (r : Fin (multiDagAneDesc aneProg hDag).runtimeInputs[ii].dims.h)
              (col : Fin (multiDagAneDesc aneProg hDag).runtimeInputs[ii].dims.w),
              neNorm (xs ii ch r col) = xs ii ch r col) ∧
          ∀ (oi : Fin (multiCoreDagOuts g hCore).size),
            let outSpec := (multiCoreDagOuts g hCore)[oi]
            let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
            ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
              ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                (multiDagAneDesc aneProg hDag).eval (multiDagAneDesc_valid aneProg hDag) xs
                  ⟨oi.val, hOutSz.symm ▸ oi.isLt⟩
                  ⟨ch.val, (hDims oi).symm ▸ ch.isLt⟩
                  ⟨r.val, (hDims oi).symm ▸ r.isLt⟩
                  ⟨col.val, (hDims oi).symm ▸ col.isLt⟩ =
                  yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                    flatIdx4D_lt_of_logicalToDims hsh ch r col⟩ :=
  validateCoreToAne_multi_sound g aneProg hCore (lowerCoreToAne_validated g opts aneProg hLower)

/-- Tighter variant of `lowerCoreToAne_multi_sound` gated only on pure `dagNeedsInputNeNorm`. -/
theorem lowerCoreToAne_multi_sound_dagNorm (g : SSAGraph CoreOp) (opts : LayoutSelectOptions)
    (aneProg : AneProgram) (hCore : MultiCoreDagGraph g)
    (hLower : lowerCoreToAne g opts = .ok aneProg) :
    ∃ (hDag : MultiDagAneProgram aneProg)
      (hOutSz : (multiDagAneDesc aneProg hDag).outputs.size = (multiCoreDagOuts g hCore).size)
      (hDims : ∀ oi : Fin (multiCoreDagOuts g hCore).size,
        ((multiDagAneDesc aneProg hDag).outputs[oi.val]'(hOutSz.symm ▸ oi.isLt)).dims =
          (multiCoreDagOuts g hCore)[oi].dims)
      (_hNormImpl : (multiDagAneDesc aneProg hDag).needsInputNeNorm = true →
        (multiCoreDagDesc g hCore).needsInputNeNorm = true),
      ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
        (dagNeedsInputNeNorm (multiCoreDagDesc g hCore).nodes.toList
          ((multiCoreDagDesc g hCore).outputs.toList.map (·.id))
          (staticNormedIds (multiCoreDagDesc g hCore).staticInputs.toList) = true → EnvNeNorm env) →
        evalCoreFp16Outputs g env = some ysCore →
        ∃ (xs : (multiDagAneDesc aneProg hDag).Inputs)
          (hLen : ysCore.length = (multiCoreDagOuts g hCore).size),
          multiCoreInputSurfaces g hCore env = some ((multiDagAneDesc aneProg hDag).inputSurfaces xs) ∧
          (EnvNonNaN env →
            ∀ (ii : Fin (multiDagAneDesc aneProg hDag).runtimeInputs.size)
              (ch : Fin (multiDagAneDesc aneProg hDag).runtimeInputs[ii].dims.c)
              (r : Fin (multiDagAneDesc aneProg hDag).runtimeInputs[ii].dims.h)
              (col : Fin (multiDagAneDesc aneProg hDag).runtimeInputs[ii].dims.w),
              isF16NaN (xs ii ch r col) = false) ∧
          (EnvNeNorm env →
            ∀ (ii : Fin (multiDagAneDesc aneProg hDag).runtimeInputs.size)
              (ch : Fin (multiDagAneDesc aneProg hDag).runtimeInputs[ii].dims.c)
              (r : Fin (multiDagAneDesc aneProg hDag).runtimeInputs[ii].dims.h)
              (col : Fin (multiDagAneDesc aneProg hDag).runtimeInputs[ii].dims.w),
              neNorm (xs ii ch r col) = xs ii ch r col) ∧
          ∀ (oi : Fin (multiCoreDagOuts g hCore).size),
            let outSpec := (multiCoreDagOuts g hCore)[oi]
            let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
            ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
              ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                (multiDagAneDesc aneProg hDag).eval (multiDagAneDesc_valid aneProg hDag) xs
                  ⟨oi.val, hOutSz.symm ▸ oi.isLt⟩
                  ⟨ch.val, (hDims oi).symm ▸ ch.isLt⟩
                  ⟨r.val, (hDims oi).symm ▸ r.isLt⟩
                  ⟨col.val, (hDims oi).symm ▸ col.isLt⟩ =
                  yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                    flatIdx4D_lt_of_logicalToDims hsh ch r col⟩ :=
  validateCoreToAne_multi_sound_dagNorm g aneProg hCore (lowerCoreToAne_validated g opts aneProg hLower)

end Vane.Proofs