module

public import Vane.Spec.FrozenCoreToHwx
public import Vane.Proofs.V2.CoreToHwx.Common
public import Vane.Proofs.V2.CoreToHwx.Extract
public import Vane.Proofs.V2.CoreToHwx.Validate
import Vane.Proofs.CoreIR
import Vane.Proofs.V2.BackendDag
import Vane.Proofs.ViewSimplify

public section

/-!
# Target 4 Soundness Proof — End-to-End CoreIR → LayoutSelect → compileAneProgram → HWX

Proves:
1. `coreFp16Sem_viewLaw : CoreViewLawful coreFp16Sem` (in `CoreToHwx.Common`).
2. `validateCoreToAne_sound` & `lowerCoreToAne_sound : Vane.Spec.S_lowerCoreToAne`.
3. `e2e_core_to_hwx_sound : Vane.Spec.S_e2e_core_to_hwx` and `s_e2e_core_to_hwx_unfolded`
   (composing `evalGraph_dce`, `evalGraph_viewSimplify`,
   `lowerCoreToAne_sound`, and `backend_dag_sound`).

Zero proofs of `Vane.Backend.LayoutSelect.lowerCoreToAneRaw` body; zero float reasoning.
-/

namespace Vane.Proofs.V2

open Vane.Float16
open Vane.Pe
open Vane.Lut
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.ValidateCoreToAne
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs

private theorem relMatchesCore_init_aux :
    ∀ {n : Nat} (fA fC : Fin n → DagAneInput)
      (xs : (i : Fin n) → Tensor UInt16 (fA i).dims)
      (cEnvFinal : Env UInt16),
      (List.ofFn fun i : Fin n => (fA i).id).Nodup →
      (∀ i : Fin n,
        ∃ (cVal : TensorVal UInt16) (hsh : cVal.shape = [1, (fA i).dims.c, (fA i).dims.h, (fA i).dims.w]),
          cEnvFinal (fC i).id = some cVal ∧
          ∀ ch r col, xs i ch r col = tensorValToTensor (fA i).dims cVal hsh ch r col) →
      RelMatchesCore
        (List.ofFn fun i : Fin n => ((fA i).id, (fC i).id))
        (List.ofFn fun i : Fin n => ((fA i).id, (⟨(fA i).dims, xs i⟩ : DagVal)))
        cEnvFinal
  | 0, _, _, _, _, _, _ => by
    intro aVid cVid hRel; simp [List.ofFn, isRelated] at hRel
  | k + 1, fA, fC, xs, cEnvFinal, hNd, hAll => by
    rw [List.ofFn_succ, List.nodup_cons] at hNd
    intro aVid cVid hRel d t hlv
    rw [isRelated_iff, List.ofFn_succ, List.mem_cons] at hRel
    rw [List.ofFn_succ, lookupDagVal] at hlv
    by_cases heq : (fA 0).id == aVid
    · have hAEq : aVid = (fA 0).id := (beq_iff_eq.mp heq).symm
      subst hAEq
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv
      cases hlv
      rcases hRel with hHead | hTail
      · injection hHead with _ hCEq
        subst hCEq
        exact hAll 0
      · exfalso
        rw [List.mem_ofFn] at hTail
        rcases hTail with ⟨j, hj⟩
        injection hj with hIdEq _
        apply hNd.1
        rw [List.mem_ofFn]
        exact ⟨j, hIdEq⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
      rcases hRel with hHead | hTail
      · injection hHead with hIdEq _
        simp [hIdEq] at heq
      · exact relMatchesCore_init_aux (fun i => fA i.succ) (fun i => fC i.succ)
          (fun i => xs i.succ) cEnvFinal hNd.2 (fun i => hAll i.succ)
          aVid cVid (isRelated_iff.mpr hTail) d t hlv

private theorem coreInputSurfacesList_ofFn :
    ∀ {n : Nat} (fC : Fin n → DagAneInput) (fS : Fin n → Machine.Surface UInt16) (env : Env UInt16),
      (∀ i : Fin n, coreInputSurface? (fC i) env = some (fS i)) →
      coreInputSurfacesList (List.ofFn fC) env = some (List.ofFn fS)
  | 0, _, _, _, _ => by simp [List.ofFn, coreInputSurfacesList]
  | k + 1, fC, fS, env, hAll => by
    rw [List.ofFn_succ, List.ofFn_succ, coreInputSurfacesList, hAll 0,
      coreInputSurfacesList_ofFn (fun i => fC i.succ) (fun i => fS i.succ) env (fun i => hAll i.succ)]

private theorem lookupShape_dagInputShapeEnv_of_nodup :
    ∀ {inps : List DagAneInput}, (inps.map (·.id)).Nodup →
      ∀ (i : Nat) (hi : i < inps.length),
        lookupShape (dagInputShapeEnv inps) inps[i].id = some inps[i].dims
  | [], _, _, hi => by cases hi
  | inp :: rest, hnd, i, hi => by
    rw [List.map_cons, List.nodup_cons] at hnd
    cases i with
    | zero => simp [dagInputShapeEnv, lookupShape]
    | succ k =>
      have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
      have hne : (inp.id == rest[k].id) = false := by
        cases hb : (inp.id == rest[k].id)
        · rfl
        · exfalso; apply hnd.1
          have heq : inp.id = rest[k].id := beq_iff_eq.mp hb
          rw [heq]; exact List.mem_map.mpr ⟨rest[k], List.getElem_mem hk, rfl⟩
      simp only [dagInputShapeEnv, lookupShape, List.getElem_cons_succ, hne, Bool.false_eq_true, ↓reduceIte]
      exact lookupShape_dagInputShapeEnv_of_nodup hnd.2 k hk

private theorem checkOutputsRelated_props {rel : List (ValueId × ValueId)} :
    ∀ {oi : Nat} {as cs : List DagAneOutput},
      checkOutputsRelated rel oi as cs = .ok () →
      as.length = cs.length ∧
      ∀ (k : Nat) (hk1 : k < as.length) (hk2 : k < cs.length),
        isRelated rel as[k].id cs[k].id = true ∧ as[k].dims = cs[k].dims
  | _, [], [], _ => ⟨rfl, fun _ hk1 _ => by cases hk1⟩
  | _, [], _ :: _, h => by cases h
  | _, _ :: _, [], h => by cases h
  | oi, a :: as, c :: cs, h => by
    unfold checkOutputsRelated at h
    split at h
    · cases h
    · rename_i hNotRel
      split at h
      · cases h
      · rename_i hNotDimNe
        have hRel : isRelated rel a.id c.id = true := by
          cases hr : isRelated rel a.id c.id with
          | true => rfl
          | false => simp [hr] at hNotRel
        have hDim : a.dims = c.dims := tensorDims_eq_of_not_bne_c2a hNotDimNe
        have ⟨hlen, hrest⟩ := checkOutputsRelated_props h
        refine ⟨by simp [hlen], fun k hk1 hk2 => ?_⟩
        cases k with
        | zero => exact ⟨hRel, hDim⟩
        | succ k' => exact hrest k' (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)

private theorem lookupAll_props {α : Type} {env : Env α} :
    ∀ {vs : List ValueId} {vals : List (TensorVal α)},
      lookupAll env vs = some vals →
      vals.length = vs.length ∧
      ∀ (k : Nat) (hk1 : k < vals.length) (hk2 : k < vs.length),
        env vs[k] = some vals[k]
  | [], vals, h => by cases h; exact ⟨rfl, fun _ hk1 _ => by cases hk1⟩
  | v :: vs, vals, h => by
    unfold lookupAll at h
    cases hv : env v with
    | none => simp [hv] at h
    | some tv =>
      cases hr : lookupAll env vs with
      | none => simp [hv, hr] at h
      | some rest =>
        simp only [hv, hr, Option.some.injEq] at h
        subst h
        have ⟨hlen, hrest⟩ := lookupAll_props hr
        refine ⟨by simp [hlen], fun k hk1 hk2 => ?_⟩
        cases k with
        | zero => exact hv
        | succ k' => exact hrest k' (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)

private theorem extractDagOutputs_ids :
    ∀ {env0 envFinal : List (ValueId × TensorDims)} {raw : List ValueId} {outs : List DagAneOutput},
      extractDagOutputs env0 envFinal raw = some outs →
      outs.length = raw.length ∧
      ∀ (k : Nat) (hk1 : k < outs.length) (hk2 : k < raw.length),
        outs[k].id = raw[k] ∧ lookupShape envFinal raw[k] = some outs[k].dims
  | _, _, [], outs, h => by cases h; exact ⟨rfl, fun _ hk1 _ => by cases hk1⟩
  | env0, envFinal, id :: rest, outs, h => by
    unfold extractDagOutputs at h
    split at h
    · cases h
    · cases ho : lookupShape envFinal id with
      | none => simp [ho] at h
      | some d =>
        cases hr : extractDagOutputs env0 envFinal rest with
        | none => simp [ho, hr] at h
        | some outs' =>
          simp only [ho, hr, Option.some.injEq] at h
          subst h
          have ⟨hlen, hrest⟩ := extractDagOutputs_ids hr
          refine ⟨by simp [hlen], fun k hk1 hk2 => ?_⟩
          cases k with
          | zero => exact ⟨rfl, ho⟩
          | succ k' => exact hrest k' (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)

private theorem initMultiDagEnv_shapesMatch_c2a (desc : MultiDagAneDesc) (xs : desc.Inputs) :
    EnvShapesMatch (dagInputShapeEnv desc.inputs.toList) (initMultiDagEnv desc xs) := by
  have hAux : ∀ {n : Nat} (f : Fin n → DagAneInput)
      (g : (i : Fin n) → Tensor UInt16 (f i).dims) (v : ValueId) (d : TensorDims),
      lookupShape (dagInputShapeEnv (List.ofFn f)) v = some d →
      ∃ t : Tensor UInt16 d,
        lookupDagVal (List.ofFn fun i : Fin n => ((f i).id, (⟨(f i).dims, g i⟩ : DagVal))) v =
          some ⟨d, t⟩ := by
    intro n; induction n with
    | zero => intro _ _ _ _ hl; simp [List.ofFn, dagInputShapeEnv, lookupShape] at hl
    | succ k ih =>
      intro f g v d hl
      rw [List.ofFn_succ, dagInputShapeEnv, lookupShape] at hl
      rw [List.ofFn_succ, lookupDagVal]
      by_cases hEq : (f 0).id == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
        subst hl; exact ⟨g 0, rfl⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
        exact ih (fun i => f i.succ) (fun i => g i.succ) v d hl
  intro v d hl
  have hToList : desc.inputs.toList = List.ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) := by
    apply List.ext_getElem <;> simp
  rw [hToList] at hl
  exact hAux (fun i => desc.inputs[i]) xs v d hl

private theorem validateCoreToAne_multi_inputs_aux
    {inps : List DagAneInput} {adesc : MultiDagAneDesc} {cdesc : MultiCoreDagDesc}
    {env cEnvFinal : Env UInt16} {rel0 : List (ValueId × ValueId)}
    (hCdescInps : cdesc.inputs.toList = inps)
    (hInNodup : (inps.map (·.id)).Nodup)
    (hInTyped : CoreEnvTyped (dagInputShapeEnv inps) env)
    (hPres0 : ∀ v d, lookupShape (dagInputShapeEnv inps) v = some d → cEnvFinal v = env v)
    (hAInNd : (adesc.inputs.toList.map (·.id)).Nodup)
    (hMatchIn : matchInputs adesc.inputs.toList cdesc.inputs.toList = .ok rel0) :
    ∃ (xs : adesc.Inputs),
      (coreInputSurfacesList cdesc.inputs.toList env).map List.toArray = some (adesc.inputSurfaces xs) ∧
      RelDomainIn (dagInputShapeEnv adesc.inputs.toList) rel0 ∧
      RelMatchesCore rel0 (initMultiDagEnv adesc xs) cEnvFinal ∧
      (EnvNonNaN env → ∀ (ii : Fin adesc.inputs.size)
        (ch : Fin adesc.inputs[ii].dims.c) (r : Fin adesc.inputs[ii].dims.h)
        (col : Fin adesc.inputs[ii].dims.w), isF16NaN (xs ii ch r col) = false) := by
  have ⟨hInLen, hInDims, hm0Zip⟩ := matchInputs_props hMatchIn
  have hInSz : adesc.inputs.size = cdesc.inputs.size := by
    simpa [Array.length_toList] using hInLen
  have hInDimsFin : ∀ i : Fin adesc.inputs.size,
      adesc.inputs[i].dims = (cdesc.inputs[i.val]'(by omega)).dims := fun i =>
    hInDims i.val (by simp) (by simp [← hInSz])
  let xs0 : adesc.Inputs := fun i =>
    let cInp := cdesc.inputs[i.val]'(by omega)
    match env cInp.id with
    | some t =>
      if hsh : t.shape = [1, adesc.inputs[i].dims.c, adesc.inputs[i].dims.h, adesc.inputs[i].dims.w] then
        tensorValToTensor adesc.inputs[i].dims t hsh
      else fun _ _ _ => 0
    | none => fun _ _ _ => 0
  have hEachIn : ∀ i : Fin adesc.inputs.size,
      ∃ (cVal : TensorVal UInt16)
        (hsh : cVal.shape = [1, adesc.inputs[i].dims.c, adesc.inputs[i].dims.h, adesc.inputs[i].dims.w]),
        env (cdesc.inputs[i.val]'(by omega)).id = some cVal ∧
        cEnvFinal (cdesc.inputs[i.val]'(by omega)).id = some cVal ∧
        xs0 i = tensorValToTensor adesc.inputs[i].dims cVal hsh ∧
        coreInputSurface? (cdesc.inputs[i.val]'(by omega)) env =
          some (surfaceOf adesc.inputs[i].dims (xs0 i)) := by
    intro i
    have hcLt : i.val < inps.length := by rw [← hCdescInps]; simp [← hInSz]
    have hInpEq : cdesc.inputs[i.val]'(by omega) = inps[i.val] := by
      rw [← Array.getElem_toList]; simp [hCdescInps]
    have hluS : lookupShape (dagInputShapeEnv inps) inps[i.val].id = some inps[i.val].dims :=
      lookupShape_dagInputShapeEnv_of_nodup hInNodup i.val hcLt
    obtain ⟨cVal, hcEnv, hcSh⟩ := hInTyped inps[i.val].id inps[i.val].dims hluS
    have hPresI : cEnvFinal inps[i.val].id = some cVal := by
      rw [hPres0 _ _ hluS]; exact hcEnv
    have hDimEqI : inps[i.val].dims = adesc.inputs[i].dims := by
      rw [← hInpEq]; exact (hInDimsFin i).symm
    have hcShA : cVal.shape = [1, adesc.inputs[i].dims.c, adesc.inputs[i].dims.h, adesc.inputs[i].dims.w] := by
      rw [← hDimEqI]; exact hcSh
    have hxsEq : xs0 i = tensorValToTensor adesc.inputs[i].dims cVal hcShA := by
      dsimp only [xs0]; rw [hInpEq, hcEnv]; simp only [hcShA, ↓reduceDIte]
    have hSurfEq : coreInputSurface? (cdesc.inputs[i.val]'(by omega)) env =
        some (surfaceOf adesc.inputs[i].dims (xs0 i)) := by
      rw [hInpEq]; unfold coreInputSurface?; rw [hcEnv]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hcSh), hxsEq]
      exact congrArg some (surfaceOf_tensorValToTensor_eq hDimEqI cVal hcSh hcShA)
    exact ⟨cVal, hcShA, hInpEq ▸ hcEnv, hInpEq ▸ hPresI, hxsEq, hSurfEq⟩
  have hrel0OfFn : rel0 = List.ofFn fun i : Fin adesc.inputs.size =>
      (adesc.inputs[i].id, (cdesc.inputs[i.val]'(by omega)).id) := by
    rw [hm0Zip]
    apply List.ext_getElem
    · simp [hInSz]
    · intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_zip, Array.getElem_toList,
        List.getElem_ofFn, Fin.getElem_fin]
  have hAInNdOfFn : (List.ofFn fun i : Fin adesc.inputs.size => adesc.inputs[i].id).Nodup := by
    have hEqList : (List.ofFn fun i : Fin adesc.inputs.size => adesc.inputs[i].id) =
        adesc.inputs.toList.map (·.id) := by
      apply List.ext_getElem <;> simp
    rw [hEqList]; exact hAInNd
  have hRel0 : RelMatchesCore rel0 (initMultiDagEnv adesc xs0) cEnvFinal := by
    rw [hrel0OfFn]; unfold initMultiDagEnv
    exact relMatchesCore_init_aux
      (fun i : Fin adesc.inputs.size => adesc.inputs[i])
      (fun i : Fin adesc.inputs.size => cdesc.inputs[i.val]'(by omega))
      xs0 cEnvFinal hAInNdOfFn
      (fun i => by
        obtain ⟨cVal, hsh, _, hFinal, hxsEq, _⟩ := hEachIn i
        exact ⟨cVal, hsh, hFinal, fun ch r col => by rw [hxsEq]⟩)
  have hDom0 : RelDomainIn (dagInputShapeEnv adesc.inputs.toList) rel0 := by
    rw [hrel0OfFn]; intro p hp; rw [List.mem_ofFn] at hp; rcases hp with ⟨i, rfl⟩
    have hlu := lookupShape_dagInputShapeEnv_of_nodup hAInNd i.val (by simp)
    simp only [Array.getElem_toList] at hlu; simp [hlu]
  have hSurfsList : coreInputSurfacesList cdesc.inputs.toList env =
      some (List.ofFn fun i : Fin adesc.inputs.size =>
        surfaceOf adesc.inputs[i].dims (xs0 i)) := by
    have hListEq : cdesc.inputs.toList =
        List.ofFn (fun i : Fin adesc.inputs.size => cdesc.inputs[i.val]'(by omega)) := by
      apply List.ext_getElem
      · simp [hInSz]
      · intro j hj1 hj2; simp
    rw [hListEq]
    exact coreInputSurfacesList_ofFn
      (fun i : Fin adesc.inputs.size => cdesc.inputs[i.val]'(by omega))
      (fun i : Fin adesc.inputs.size => surfaceOf adesc.inputs[i].dims (xs0 i))
      env (fun i => by obtain ⟨_, _, _, _, _, hSurf⟩ := hEachIn i; exact hSurf)
  have hSurfsEq : (coreInputSurfacesList cdesc.inputs.toList env).map List.toArray =
      some (adesc.inputSurfaces xs0) := by
    rw [hSurfsList]
    simp only [Option.map_some, Option.some.injEq, MultiDagAneDesc.inputSurfaces]
    apply Array.ext <;> simp
  refine ⟨xs0, hSurfsEq, hDom0, hRel0, fun hNonNaN ii ch r col => ?_⟩
  obtain ⟨cVal, hsh, hcEnv, _, hxsEq, _⟩ := hEachIn ii
  rw [hxsEq]
  exact hNonNaN _ cVal hcEnv _

private theorem validateCoreToAne_multi_sound_desc
    (g : SSAGraph CoreOp) (aneProg : AneProgram)
    (cdesc : MultiCoreDagDesc) (adesc : MultiDagAneDesc)
    (hExtCore : extractMultiCoreDag? g = some cdesc)
    (hExtAne : extractMultiDagAne? aneProg = some adesc)
    {strict : Bool}
    (hVal : validateCoreToAne g aneProg strict = .ok ()) :
    ∃ (hOutSz : adesc.outputs.size = cdesc.outputs.size)
      (hDims : ∀ oi : Fin cdesc.outputs.size,
        (adesc.outputs[oi.val]'(hOutSz.symm ▸ oi.isLt)).dims = cdesc.outputs[oi].dims),
      ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
        evalGraphOutputs coreFp16Sem g env = some ysCore →
        ∃ (xs : adesc.Inputs)
          (hLen : ysCore.length = cdesc.outputs.size),
          (coreInputSurfacesList cdesc.inputs.toList env).map List.toArray = some (adesc.inputSurfaces xs) ∧
          (EnvNonNaN env →
            ∀ (ii : Fin adesc.inputs.size)
              (ch : Fin adesc.inputs[ii].dims.c)
              (r : Fin adesc.inputs[ii].dims.h)
              (col : Fin adesc.inputs[ii].dims.w),
              isF16NaN (xs ii ch r col) = false) ∧
          ∀ (oi : Fin cdesc.outputs.size),
            let outSpec := cdesc.outputs[oi]
            let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
            ∃ (hsh : yCore.shape = [1, outSpec.dims.c, outSpec.dims.h, outSpec.dims.w]),
              ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                adesc.eval (extractMultiDagAne_valid hExtAne) xs
                  ⟨oi.val, hOutSz.symm ▸ oi.isLt⟩
                  ⟨ch.val, (hDims oi).symm ▸ ch.isLt⟩
                  ⟨r.val, (hDims oi).symm ▸ r.isLt⟩
                  ⟨col.val, (hDims oi).symm ▸ col.isLt⟩ =
                  yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                    hsh ▸ flatIdx4D_lt outSpec.dims ch r col⟩ := by
  unfold validateCoreToAne at hVal
  rw [hExtCore, hExtAne] at hVal
  dsimp only at hVal
  obtain ⟨rel0, hMatchIn, hRest1⟩ := except_bind_ok_c2a hVal
  obtain ⟨relFinal, hValNodes, hOutCheck⟩ := except_bind_ok_c2a hRest1
  have ⟨hOutLenList, hOutEach⟩ := checkOutputsRelated_props hOutCheck
  have hOutSz : adesc.outputs.size = cdesc.outputs.size := by
    simpa [Array.length_toList] using hOutLenList
  have hDims : ∀ oi : Fin cdesc.outputs.size,
      (adesc.outputs[oi.val]'(hOutSz.symm ▸ oi.isLt)).dims = cdesc.outputs[oi].dims := fun oi => by
    exact (hOutEach oi.val (by simp [hOutSz]) (by simp)).2
  refine ⟨hOutSz, hDims, ?_⟩
  intro env ysCore hEvalOut
  have hExtCore' := hExtCore
  unfold extractMultiCoreDag? at hExtCore'
  split at hExtCore'
  · cases hExtCore'
  · cases hInExt : extractDagInputs g.inputs.toList with
    | none => simp [hInExt] at hExtCore'
    | some inps =>
      cases inps with
      | nil => simp [hInExt] at hExtCore'
      | cons in0 restInps =>
        simp only [hInExt] at hExtCore'
        cases hNdExt : extractCoreDagNodes (dagInputShapeEnv (in0 :: restInps)) []
            { in0Id := in0.id, in0Dims := in0.dims } (maxGraphValueId g + 1) g.nodes.toList with
        | none => simp [hNdExt] at hExtCore'
        | some quint =>
          rcases quint with ⟨cNodes, sEnvFinal, constEnvFinal, matFinal, nextSynthFinal⟩
          simp only [hNdExt] at hExtCore'
          split at hExtCore'
          · cases hExtCore'
          · cases hOutsExt : extractDagOutputs (dagInputShapeEnv (in0 :: restInps)) sEnvFinal g.outputs.toList with
            | none => simp [hOutsExt] at hExtCore'
            | some cOuts =>
              simp only [hOutsExt, Option.some.injEq] at hExtCore'
              have hCdescEq : cdesc = {
                  inputs := (in0 :: restInps).toArray, nodes := cNodes.toArray, outputs := cOuts.toArray } :=
                hExtCore'.symm
              have hCdescInps : cdesc.inputs.toList = in0 :: restInps := by rw [hCdescEq]
              have hCdescNodes : cdesc.nodes.toList = cNodes := by rw [hCdescEq]
              have hCdescOuts : cdesc.outputs.toList = cOuts := by rw [hCdescEq]
              unfold evalGraphOutputs evalGraph at hEvalOut
              cases hInMatch : inputShapesMatch env g.inputs.toList with
              | false => simp [hInMatch] at hEvalOut
              | true =>
                simp only [hInMatch, ↓reduceIte] at hEvalOut
                cases hEvNodes : evalNodes coreFp16Sem env g.nodes.toList with
                | none => simp [hEvNodes] at hEvalOut
                | some cEnvFinal =>
                  simp only [hEvNodes] at hEvalOut
                  have ⟨hYsLen, hYsEach⟩ := lookupAll_props hEvalOut
                  have ⟨hOutIdsLen, hOutIdsEach⟩ := extractDagOutputs_ids hOutsExt
                  have hLen : ysCore.length = cdesc.outputs.size := by
                    rw [← Array.length_toList, hCdescOuts, hOutIdsLen, hYsLen]
                  have ⟨_, hInNodup, hInPos, hInTyped⟩ := extractDagInputs_props_c2a hInExt
                  have hCEmpty : CoreConstEnvTyped [] env := fun _ _ _ hl => by cases hl
                  have hMat0Valid : CoreMatStateValid (maxGraphValueId g + 1) (maxGraphValueId g + 1)
                      (dagInputShapeEnv (in0 :: restInps)) [] env { in0Id := in0.id, in0Dims := in0.dims } := by
                    refine ⟨by simp [dagInputShapeEnv, lookupShape], ?_, ?_⟩
                    · intro _ h; cases h
                    · intro _ _ _ h; simp [lookupMatConst] at h
                  have hInShapeLt : ∀ p ∈ dagInputShapeEnv (in0 :: restInps), p.1 < maxGraphValueId g + 1 := by
                    have hMem : ∀ (xs : List DagAneInput) (p : ValueId × TensorDims),
                        p ∈ dagInputShapeEnv xs → ∃ inp ∈ xs, p = (inp.id, inp.dims) := by
                      intro xs
                      induction xs with
                      | nil => intro _ h; cases h
                      | cons x xs ih =>
                        intro p h
                        simp only [dagInputShapeEnv, List.mem_cons] at h
                        rcases h with rfl | hrest
                        · exact ⟨x, List.mem_cons_self .., rfl⟩
                        · obtain ⟨inp', hm', heq⟩ := ih p hrest
                          exact ⟨inp', List.mem_cons_of_mem _ hm', heq⟩
                    intro p hm
                    obtain ⟨inp, hinp, rfl⟩ := hMem (in0 :: restInps) p hm
                    obtain ⟨nm, ty, hraw⟩ := extractDagInputs_mem_raw hInExt inp hinp
                    exact Nat.lt_succ_of_le (maxGraphValueId_ge_input hraw)
                  obtain ⟨cEnvExtFinal, hExtAgreeFinal, hPres0, _, hSatCore⟩ := evalCoreNodes_satisfies
                    (Nat.le_refl _) (fun nd hnd => Nat.lt_succ_of_le (maxGraphValueId_ge_node hnd))
                    hInShapeLt (dagInputShapeEnv_pos_c2a hInPos) (hInTyped hInMatch) hCEmpty hMat0Valid
                    (fun _ _ => rfl) hNdExt hEvNodes
                  have hPres0Ext : ∀ v d, lookupShape (dagInputShapeEnv (in0 :: restInps)) v = some d → cEnvExtFinal v = env v := by
                    intro v d hlv
                    obtain ⟨p, hp, hpid⟩ := lookupShape_mem_id hlv
                    rw [hExtAgreeFinal v (hpid ▸ hInShapeLt p hp)]
                    exact hPres0 v d hlv
                  have hAdescValid : adesc.Valid := extractMultiDagAne_valid hExtAne
                  rcases hAdescValid with ⟨_, _, _, _, hAInNd, _, sEnvAne, hNodesV, hOutsAne⟩
                  obtain ⟨xs, hSurfsEq, hDom0, hRel0, hNonNaNxs⟩ :=
                    validateCoreToAne_multi_inputs_aux hCdescInps hInNodup (hInTyped hInMatch)
                      hPres0Ext hAInNd hMatchIn
                  obtain ⟨vEnvFinal, hEvDag, hShapesOut⟩ :=
                    evalDagNodes_valid (initMultiDagEnv_shapesMatch_c2a adesc xs) hNodesV
                  have ⟨hDom0', hRel0'⟩ := closeIdentitySlices_sound
                    (fun cn hm => hSatCore cn (hCdescNodes ▸ hm)) hDom0 hRel0
                  have hRelFinal : RelMatchesCore relFinal vEnvFinal cEnvExtFinal :=
                    validateDagNodes_sound
                      (fun cn hm => hSatCore cn (hCdescNodes ▸ hm))
                      hNodesV hDom0' hRel0' hValNodes hEvDag
                  refine ⟨xs, hLen, hSurfsEq, hNonNaNxs, ?_⟩
                  · intro oi
                    let oiA : Fin adesc.outputs.size := ⟨oi.val, hOutSz.symm ▸ oi.isLt⟩
                    have hOutMemA : adesc.outputs[oiA] ∈ adesc.outputs.toList :=
                      Array.getElem_mem_toList oiA.isLt
                    have hOutShapeA := (hOutsAne _ hOutMemA).2
                    obtain ⟨tOut, htOut⟩ := hShapesOut _ _ hOutShapeA
                    have hOutRelI : isRelated relFinal adesc.outputs[oiA].id cdesc.outputs[oi].id = true :=
                      (hOutEach oi.val (by simp [hOutSz]) (by simp)).1
                    obtain ⟨cOutVal, hOutSh, hOutEnvExt, hOutEq⟩ :=
                      hRelFinal _ _ hOutRelI _ tOut htOut
                    have hCOutId : cdesc.outputs[oi].id =
                        g.outputs.toList[oi.val]'(by rw [← hOutIdsLen, ← hCdescOuts]; simp) := by
                      have h1 := (hOutIdsEach oi.val (by rw [← hCdescOuts]; simp)
                        (by rw [← hOutIdsLen, ← hCdescOuts]; simp)).1
                      have h2 : cOuts[oi.val]'(by rw [← hCdescOuts]; simp) = cdesc.outputs[oi] := by
                        simp only [Fin.getElem_fin, ← Array.getElem_toList, hCdescOuts]
                      rw [← h2]; exact h1
                    have hOutEnv : cEnvFinal cdesc.outputs[oi].id = some cOutVal := by
                      have hOutLt : cdesc.outputs[oi].id < maxGraphValueId g + 1 := by
                        rw [hCOutId]
                        exact Nat.lt_succ_of_le (maxGraphValueId_ge_output (List.getElem_mem _))
                      rw [← hExtAgreeFinal _ hOutLt]; exact hOutEnvExt
                    have hYLookupI : cEnvFinal cdesc.outputs[oi].id =
                        some (ysCore[oi.val]'(hLen.symm ▸ oi.isLt)) := by
                      rw [hCOutId]
                      exact hYsEach oi.val (hLen.symm ▸ oi.isLt)
                        (by rw [← hOutIdsLen, ← hCdescOuts]; simp)
                    have hYEq : ysCore[oi.val]'(hLen.symm ▸ oi.isLt) = cOutVal :=
                      Option.some.inj (hYLookupI.symm.trans hOutEnv)
                    have hOutShCore : (ysCore[oi.val]'(hLen.symm ▸ oi.isLt)).shape =
                        [1, cdesc.outputs[oi].dims.c, cdesc.outputs[oi].dims.h, cdesc.outputs[oi].dims.w] := by
                      rw [hYEq, ← hDims oi]; exact hOutSh
                    have hEvalTensor : adesc.evalTensor xs oiA = some tOut := by
                      unfold MultiDagAneDesc.evalTensor
                      rw [hEvDag]; dsimp only; rw [htOut]; simp
                    have hEvalGet : adesc.eval (extractMultiDagAne_valid hExtAne) xs oiA = tOut := by
                      unfold MultiDagAneDesc.eval; simp [hEvalTensor]
                    refine ⟨hOutShCore, fun ch r col => ?_⟩
                    dsimp only [oiA] at hEvalGet
                    rw [hEvalGet, hOutEq]
                    dsimp only [tensorValToTensor]
                    have hValEq : cOutVal = ysCore[oi.val]'(hLen.symm ▸ oi.isLt) := hYEq.symm
                    cases hValEq
                    congr 1
                    apply Fin.ext
                    dsimp only [flatIdx4D, oiA]
                    simp only [Fin.getElem_fin]
                    rw [hDims oi]
                    simp only [Fin.getElem_fin]

/-- Multi-output soundness theorem for the Option A `CoreOp` → `AneProgram` translation validator
    (`validateCoreToAne`), supporting `outputs.size ≥ 1` and preserving `EnvNonNaN` on inputs. -/
theorem validateCoreToAne_multi_sound
    (g : SSAGraph CoreOp) (aneProg : AneProgram)
    (hCore : MultiCoreDagGraph g)
    {strict : Bool}
    (hVal : validateCoreToAne g aneProg strict = .ok ()) :
    ∃ (hDag : MultiDagAneProgram aneProg)
      (hOutSz : (multiDagAneDesc aneProg hDag).outputs.size = (multiCoreDagOuts g hCore).size)
      (hDims : ∀ oi : Fin (multiCoreDagOuts g hCore).size,
        ((multiDagAneDesc aneProg hDag).outputs[oi.val]'(hOutSz.symm ▸ oi.isLt)).dims =
          (multiCoreDagOuts g hCore)[oi].dims),
      ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
        evalGraphOutputs coreFp16Sem g env = some ysCore →
        ∃ (xs : (multiDagAneDesc aneProg hDag).Inputs)
          (hLen : ysCore.length = (multiCoreDagOuts g hCore).size),
          multiCoreInputSurfaces g hCore env = some ((multiDagAneDesc aneProg hDag).inputSurfaces xs) ∧
          (EnvNonNaN env →
            ∀ (ii : Fin (multiDagAneDesc aneProg hDag).inputs.size)
              (ch : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.c)
              (r : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.h)
              (col : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.w),
              isF16NaN (xs ii ch r col) = false) ∧
          ∀ (oi : Fin (multiCoreDagOuts g hCore).size),
            let outSpec := (multiCoreDagOuts g hCore)[oi]
            let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
            ∃ (hsh : yCore.shape = [1, outSpec.dims.c, outSpec.dims.h, outSpec.dims.w]),
              ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                (multiDagAneDesc aneProg hDag).eval (multiDagAneDesc_valid aneProg hDag) xs
                  ⟨oi.val, hOutSz.symm ▸ oi.isLt⟩
                  ⟨ch.val, (hDims oi).symm ▸ ch.isLt⟩
                  ⟨r.val, (hDims oi).symm ▸ r.isLt⟩
                  ⟨col.val, (hDims oi).symm ▸ col.isLt⟩ =
                  yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                    hsh ▸ flatIdx4D_lt outSpec.dims ch r col⟩ := by
  have hExtCore : extractMultiCoreDag? g = some (multiCoreDagDesc g hCore) := (Option.some_get hCore).symm
  have hVal' := hVal
  unfold validateCoreToAne at hVal'
  rw [hExtCore] at hVal'
  dsimp only at hVal'
  cases hExtAne : extractMultiDagAne? aneProg with
  | none => simp [hExtAne] at hVal'
  | some adesc =>
    have hDag : MultiDagAneProgram aneProg := by simp [MultiDagAneProgram, hExtAne]
    have hExtAne' : extractMultiDagAne? aneProg = some (multiDagAneDesc aneProg hDag) :=
      (Option.some_get hDag).symm
    obtain ⟨hOutSz, hDims, hRun⟩ :=
      validateCoreToAne_multi_sound_desc g aneProg (multiCoreDagDesc g hCore)
        (multiDagAneDesc aneProg hDag) hExtCore hExtAne' hVal
    exact ⟨hDag, hOutSz, hDims, hRun⟩

theorem extractCoreDag_to_multi {g : SSAGraph CoreOp} {cdesc : CoreDagDesc}
    (h : extractCoreDag? g = some cdesc) :
    extractMultiCoreDag? g = some {
      inputs := cdesc.inputs
      nodes := cdesc.nodes
      outputs := #[{ id := cdesc.outId, dims := cdesc.outDims }]
    } := by
  unfold extractCoreDag? at h
  unfold extractMultiCoreDag?
  split at h
  · cases h
  · rename_i hsz
    cases hOuts : g.outputs.toList with
    | nil => simp [hOuts] at h
    | cons outId rest =>
      cases rest with
      | cons _ _ => simp [hOuts] at h
      | nil =>
        have hOutSz1 : g.outputs.size = 1 := by rw [← Array.length_toList, hOuts]; rfl
        have hSzMulti : (g.nodes.size < 1 || g.inputs.size < 1 || g.inputs.size > 3 || g.outputs.size < 1) = false := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hsz
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
          exact ⟨⟨⟨hsz.1.1, hsz.1.2⟩, hsz.2⟩, by omega⟩
        simp only [hSzMulti, Bool.false_eq_true, ↓reduceIte]
        simp only [hOuts] at h
        cases hi : extractDagInputs g.inputs.toList with
        | none => simp [hi] at h
        | some inps =>
          cases inps with
          | nil => simp [hi] at h
          | cons in0 restInps =>
            simp only [hi] at h ⊢
            cases hn : extractCoreDagNodes (dagInputShapeEnv (in0 :: restInps)) []
                { in0Id := in0.id, in0Dims := in0.dims } (maxGraphValueId g + 1) g.nodes.toList with
            | none => simp [hn] at h
            | some quint =>
              rcases quint with ⟨cNodes, envFinal, cEnvFinal, matFinal, nextSynthF⟩
              simp only [hn] at h ⊢
              split at h
              · cases h
              · rename_i hne
                simp only [Bool.or_eq_true, not_or] at hne
                have hNotEmpty : cNodes.isEmpty = false := by
                  cases hc : cNodes.isEmpty with | false => rfl | true => exact absurd hc hne.1.1
                have hNormOk : (!dagNodesNormOk [] cNodes) = false := by
                  cases hc : (!dagNodesNormOk [] cNodes) with | false => rfl | true => exact absurd hc hne.1.2
                have hNotIn0 : (lookupShape (dagInputShapeEnv (in0 :: restInps)) outId).isSome = false := by
                  cases hc : (lookupShape (dagInputShapeEnv (in0 :: restInps)) outId).isSome with
                  | false => rfl | true => exact absurd hc hne.2
                simp only [hNotEmpty, hNormOk, Bool.or_self, Bool.false_eq_true, ↓reduceIte, extractDagOutputs, hNotIn0]
                cases ho : lookupShape envFinal outId with
                | none => simp [ho] at h
                | some outDims =>
                  simp only [ho, Option.some.injEq] at h ⊢
                  subst h; rfl

private theorem extractMultiDagAne_to_single {ane : AneProgram} {adesc : MultiDagAneDesc}
    (h : extractMultiDagAne? ane = some adesc)
    (hNoDon : ane.donations.isEmpty = true)
    (hSz1 : adesc.outputs.size = 1) :
    extractDagAne? ane = some {
      inputs := adesc.inputs
      nodes := adesc.nodes
      outId := (adesc.outputs[0]'(by omega)).id
      outDims := (adesc.outputs[0]'(by omega)).dims
    } := by
  unfold extractMultiDagAne? at h
  unfold extractDagAne?
  simp only [hNoDon, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split at h
  · cases h
  · rename_i hsz
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hsz
    have hSzSingle : (ane.graph.nodes.size < 1 || ane.graph.inputs.size < 1 || ane.graph.inputs.size > 3) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨⟨hsz.1.1.1, hsz.1.1.2⟩, hsz.1.2⟩
    simp only [hSzSingle, Bool.false_eq_true, ↓reduceIte]
    cases hi : extractDagInputs ane.graph.inputs.toList with
    | none => simp [hi] at h
    | some inps =>
      simp only [hi] at h
      cases hn : extractDagNodes (dagInputShapeEnv inps) ane.graph.nodes.toList with
      | none => simp [hn] at h
      | some pair =>
        rcases pair with ⟨dNodes, envFinal⟩
        simp only [hn] at h
        cases hNorm : dagNodesNormOk [] dNodes with
        | false => simp [hNorm] at h
        | true =>
          simp only [hNorm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases ho : extractDagOutputs (dagInputShapeEnv inps) envFinal ane.graph.outputs.toList with
          | none => simp [ho] at h
          | some outs =>
            simp only [ho, Option.some.injEq] at h
            subst h
            have hOutsLen1 : outs.length = 1 := by simpa using hSz1
            have ⟨hRawLen, _⟩ := extractDagOutputs_ids ho
            have hRawLen1 : ane.graph.outputs.toList.length = 1 := by omega
            cases hRaw : ane.graph.outputs.toList with
            | nil => simp [hRaw] at hRawLen1
            | cons outId rest =>
              cases rest with
              | cons _ _ => simp [hRaw] at hRawLen1
              | nil =>
                rw [hRaw] at ho
                unfold extractDagOutputs at ho
                split at ho
                · cases ho
                · rename_i hNotIn0
                  cases hLu : lookupShape envFinal outId with
                  | none => simp [hLu] at ho
                  | some outDims =>
                    simp only [hLu, extractDagOutputs, Option.some.injEq] at ho
                    subst ho
                    simp [hn, hNorm, hNotIn0, hLu]

private theorem surfaceOf_eq_cast {d1 d2 : TensorDims} (h : d1 = d2) (t : Tensor UInt16 d1) :
    surfaceOf d2 (h ▸ t) = surfaceOf d1 t := by
  cases h; rfl

private theorem sigma_mk_cast {d1 d2 : TensorDims} (h : d1 = d2) (t : Tensor UInt16 d1) :
    (⟨d2, h ▸ t⟩ : DagVal) = ⟨d1, t⟩ := by
  cases h; rfl

private theorem tensor_cast_apply {d1 d2 : TensorDims} (h : d1 = d2) (t : Tensor UInt16 d1)
    (ch : Fin d2.c) (r : Fin d2.h) (col : Fin d2.w) :
    (h ▸ t) ch r col = t ⟨ch.val, h ▸ ch.isLt⟩ ⟨r.val, h ▸ r.isLt⟩ ⟨col.val, h ▸ col.isLt⟩ := by
  cases h; rfl

/-- Reusable soundness theorem for the Option A `CoreOp` → `AneProgram` translation validator. -/
theorem validateCoreToAne_sound
    (g : SSAGraph CoreOp) (aneProg : AneProgram)
    (hCore : CoreDagGraph g)
    {strict : Bool}
    (hVal : validateCoreToAne g aneProg strict = .ok ())
    (hNoDon : aneProg.donations.isEmpty = true) :
    ∃ (hDag : DagAneProgram aneProg)
      (hDim : dagAneOutDims aneProg hDag = coreDagOutDims g hCore),
      ∀ (env : Env UInt16) (yCore : TensorVal UInt16),
        evalGraphOutputs coreFp16Sem g env = some [yCore] →
        ∃ (xs : DagAneInputs aneProg hDag)
          (hsh : yCore.shape = [1, (coreDagOutDims g hCore).c, (coreDagOutDims g hCore).h, (coreDagOutDims g hCore).w]),
          coreInputSurfaces g hCore env = some (dagAneInputSurfaces aneProg hDag xs) ∧
          ∀ (ch : Fin (dagAneOutDims aneProg hDag).c)
            (r : Fin (dagAneOutDims aneProg hDag).h)
            (col : Fin (dagAneOutDims aneProg hDag).w),
            dagAneSem aneProg hDag xs ch r col =
              yCore.data ⟨flatIdx4D (coreDagOutDims g hCore) ch.val r.val col.val,
                hsh ▸ hDim ▸ flatIdx4D_lt (dagAneOutDims aneProg hDag) ch r col⟩ := by
  have hExtCore : extractCoreDag? g = some (coreDagDesc g hCore) := (Option.some_get hCore).symm
  have hExtMultiCore := extractCoreDag_to_multi hExtCore
  have hMultiCore : MultiCoreDagGraph g := by simp [MultiCoreDagGraph, hExtMultiCore]
  obtain ⟨hMultiDag, hOutSz, hDims, hRun⟩ := validateCoreToAne_multi_sound g aneProg hMultiCore hVal
  have hMultiCoreDesc : multiCoreDagDesc g hMultiCore = {
      inputs := (coreDagDesc g hCore).inputs
      nodes := (coreDagDesc g hCore).nodes
      outputs := #[{ id := (coreDagDesc g hCore).outId, dims := (coreDagDesc g hCore).outDims }]
    } := by
    unfold multiCoreDagDesc; simp [hExtMultiCore]
  have hOutSz1 : (multiDagAneDesc aneProg hMultiDag).outputs.size = 1 := by
    rw [hOutSz]; simp [multiCoreDagOuts, hMultiCoreDesc]
  have hExtMultiAne : extractMultiDagAne? aneProg = some (multiDagAneDesc aneProg hMultiDag) :=
    (Option.some_get hMultiDag).symm
  have hExtSingleAne := extractMultiDagAne_to_single hExtMultiAne hNoDon hOutSz1
  have hDag : DagAneProgram aneProg := by simp [DagAneProgram, hExtSingleAne]
  have hSingleAneDesc : dagAneDesc aneProg hDag = {
      inputs := (multiDagAneDesc aneProg hMultiDag).inputs
      nodes := (multiDagAneDesc aneProg hMultiDag).nodes
      outId := ((multiDagAneDesc aneProg hMultiDag).outputs[0]'(by omega)).id
      outDims := ((multiDagAneDesc aneProg hMultiDag).outputs[0]'(by omega)).dims
    } := by
    unfold dagAneDesc; simp [hExtSingleAne]
  have h0Lt : 0 < (multiCoreDagOuts g hMultiCore).size := by
    simp [multiCoreDagOuts, hMultiCoreDesc]
  have hDim : dagAneOutDims aneProg hDag = coreDagOutDims g hCore := by
    unfold dagAneOutDims coreDagOutDims
    rw [hSingleAneDesc]
    have hD0 := hDims ⟨0, h0Lt⟩
    simpa [multiCoreDagOuts, hMultiCoreDesc] using hD0
  refine ⟨hDag, hDim, ?_⟩
  intro env yCore hEval
  obtain ⟨xsM, hLen, hSurfs, _, hOutAll⟩ := hRun env [yCore] hEval
  have hInEq : (dagAneDesc aneProg hDag).inputs = (multiDagAneDesc aneProg hMultiDag).inputs := by
    rw [hSingleAneDesc]
  have hInSzEq : (dagAneDesc aneProg hDag).inputs.size = (multiDagAneDesc aneProg hMultiDag).inputs.size :=
    congrArg Array.size hInEq
  have hInElemEq : ∀ (j : Nat) (hj1 : j < (dagAneDesc aneProg hDag).inputs.size)
      (hj2 : j < (multiDagAneDesc aneProg hMultiDag).inputs.size),
      (multiDagAneDesc aneProg hMultiDag).inputs[j]'hj2 = (dagAneDesc aneProg hDag).inputs[j]'hj1 := by
    intro j hj1 hj2
    have hL : (multiDagAneDesc aneProg hMultiDag).inputs.toList = (dagAneDesc aneProg hDag).inputs.toList :=
      congrArg Array.toList hInEq.symm
    have hG := congrArg (fun l : List DagAneInput => l[j]?) hL
    simp only [Array.getElem?_toList, getElem?_pos, hj1, hj2, Option.some.injEq] at hG
    exact hG
  let xs : DagAneInputs aneProg hDag := fun i =>
    (congrArg DagAneInput.dims (hInElemEq i.val i.isLt (hInSzEq ▸ i.isLt))) ▸ xsM ⟨i.val, hInSzEq ▸ i.isLt⟩
  have hSurfsEq : coreInputSurfaces g hCore env = some (dagAneInputSurfaces aneProg hDag xs) := by
    have hMC : multiCoreInputSurfaces g hMultiCore env = coreInputSurfaces g hCore env := by
      unfold multiCoreInputSurfaces coreInputSurfaces; rw [hMultiCoreDesc]
    rw [← hMC, hSurfs]
    congr 1
    unfold dagAneInputSurfaces DagAneDesc.inputSurfaces MultiDagAneDesc.inputSurfaces
    apply Array.ext
    · simp [hInSzEq]
    · intro j hj1 hj2
      simp only [Array.getElem_ofFn, xs]
      exact (surfaceOf_eq_cast _ _).symm
  obtain ⟨hsh0, hElem0⟩ := hOutAll ⟨0, h0Lt⟩
  have hOutSpec0 : (multiCoreDagOuts g hMultiCore)[0]'h0Lt =
      { id := (coreDagDesc g hCore).outId, dims := (coreDagDesc g hCore).outDims } := by
    simp [multiCoreDagOuts, hMultiCoreDesc]
  have hsh : yCore.shape =
      [1, (coreDagOutDims g hCore).c, (coreDagOutDims g hCore).h, (coreDagOutDims g hCore).w] := by
    simpa [coreDagOutDims, hOutSpec0] using hsh0
  refine ⟨xs, hsh, hSurfsEq, ?_⟩
  intro ch r col
  have hE := hElem0 ⟨ch.val, by simpa [hOutSpec0, coreDagOutDims, hDim] using ch.isLt⟩
    ⟨r.val, by simpa [hOutSpec0, coreDagOutDims, hDim] using r.isLt⟩
    ⟨col.val, by simpa [hOutSpec0, coreDagOutDims, hDim] using col.isLt⟩
  have hInitEq : initDagEnv (dagAneDesc aneProg hDag) xs =
      initMultiDagEnv (multiDagAneDesc aneProg hMultiDag) xsM := by
    unfold initDagEnv initMultiDagEnv
    apply List.ext_getElem
    · simp [hInSzEq]
    · intro j hj1 hj2
      simp only [List.getElem_ofFn, xs]
      exact Prod.ext (congrArg DagAneInput.id (hInElemEq j _ _)).symm (sigma_mk_cast _ _)
  have hNodesEq : (dagAneDesc aneProg hDag).nodes = (multiDagAneDesc aneProg hMultiDag).nodes := by
    rw [hSingleAneDesc]
  have hIdEq : (dagAneDesc aneProg hDag).outId =
      ((multiDagAneDesc aneProg hMultiDag).outputs[0]'(by omega)).id := by
    rw [hSingleAneDesc]
  have hDEq : (dagAneDesc aneProg hDag).outDims =
      ((multiDagAneDesc aneProg hMultiDag).outputs[0]'(by omega)).dims := by
    rw [hSingleAneDesc]
  have hSemEq : dagAneSem aneProg hDag xs ch r col =
      (multiDagAneDesc aneProg hMultiDag).eval (multiDagAneDesc_valid aneProg hMultiDag) xsM
        ⟨0, hOutSz.symm ▸ h0Lt⟩
        ⟨ch.val, hDEq ▸ ch.isLt⟩
        ⟨r.val, hDEq ▸ r.isLt⟩
        ⟨col.val, hDEq ▸ col.isLt⟩ := by
    unfold dagAneSem DagAneDesc.eval MultiDagAneDesc.eval
    obtain ⟨t1, hEv1⟩ := Option.isSome_iff_exists.mp
      ((dagAneDesc aneProg hDag).evalTensor_isSome (dagAneDesc_valid aneProg hDag) xs)
    have hEv2 : (multiDagAneDesc aneProg hMultiDag).evalTensor xsM ⟨0, hOutSz.symm ▸ h0Lt⟩ =
        some (hDEq ▸ t1) := by
      unfold DagAneDesc.evalTensor at hEv1
      unfold MultiDagAneDesc.evalTensor
      rw [← hInitEq, ← hNodesEq]
      cases hRunN : evalDagNodes (initDagEnv (dagAneDesc aneProg hDag) xs)
          (dagAneDesc aneProg hDag).nodes.toList with
      | none => simp [hRunN] at hEv1
      | some envF =>
        simp only [hRunN, Fin.getElem_fin] at hEv1 ⊢
        rw [← hIdEq]
        cases hLu : lookupDagVal envF (dagAneDesc aneProg hDag).outId with
        | none => simp [hLu] at hEv1
        | some dv =>
          rcases dv with ⟨d, t⟩
          simp only [hLu] at hEv1 ⊢
          split at hEv1
          · rename_i hd1
            cases hEv1
            have hd2 : d = ((multiDagAneDesc aneProg hMultiDag).outputs[0]'(hOutSz.symm ▸ h0Lt)).dims :=
              hd1.trans hDEq
            rw [dite_eq_left_of_eq_true (eq_true hd2)]
            have hCast : ∀ {d1 d2 d3 : TensorDims} (h1 : d1 = d2) (h2 : d2 = d3) (tv : Tensor UInt16 d1),
                (h1.trans h2) ▸ tv = h2 ▸ (h1 ▸ tv) := by
              intro _ _ _ h1 h2 tv; subst h1; subst h2; rfl
            exact congrArg some (hCast hd1 hDEq t)
          · cases hEv1
    have hGet1 : ((dagAneDesc aneProg hDag).evalTensor xs).get
        ((dagAneDesc aneProg hDag).evalTensor_isSome (dagAneDesc_valid aneProg hDag) xs) = t1 := by
      simp [hEv1]
    have hGet2 : ((multiDagAneDesc aneProg hMultiDag).evalTensor xsM ⟨0, hOutSz.symm ▸ h0Lt⟩).get
        ((multiDagAneDesc aneProg hMultiDag).evalTensor_isSome (multiDagAneDesc_valid aneProg hMultiDag)
          xsM ⟨0, hOutSz.symm ▸ h0Lt⟩) = hDEq ▸ t1 := by
      simp [hEv2]
    change (((dagAneDesc aneProg hDag).evalTensor xs).get _ ch r col) =
      (((multiDagAneDesc aneProg hMultiDag).evalTensor xsM ⟨0, hOutSz.symm ▸ h0Lt⟩).get _
        ⟨ch.val, hDEq ▸ ch.isLt⟩ ⟨r.val, hDEq ▸ r.isLt⟩ ⟨col.val, hDEq ▸ col.isLt⟩)
    rw [hGet1, hGet2, tensor_cast_apply hDEq t1]
    rfl
  rw [hSemEq, hE]
  congr 1
  apply Fin.ext
  simp [flatIdx4D, hOutSpec0, coreDagOutDims]

-- ============================================================================
-- 5. `lowerCoreToAne` Gate & End-to-End `S_e2e_core_to_hwx`
-- ============================================================================

/-- Every `.ok prog` returned by `lowerCoreToAne g opts` has passed `validateCoreToAne g prog opts.strictVerified`. -/
theorem lowerCoreToAne_validated (g : SSAGraph CoreOp) (opts : LayoutSelectOptions)
    (prog : AneProgram) (h : lowerCoreToAne g opts = .ok prog) :
    validateCoreToAne g prog opts.strictVerified = .ok () := by
  unfold lowerCoreToAne at h
  obtain ⟨p, _, hFin⟩ := except_bind_ok_c2a h
  unfold finalizeLowerCoreToAne at hFin
  obtain ⟨_, hVal, hPure⟩ := except_bind_ok_c2a hFin
  cases hPure
  exact hVal

/-- Fail-closed gate: whenever `lowerCoreToAne g opts = .ok prog` with `opts.strictVerified = true`,
    `g` is guaranteed to lie inside the modelled `MultiCoreDagGraph` subset. -/
theorem lowerCoreToAne_strict_multiCoreDag (g : SSAGraph CoreOp) (opts : LayoutSelectOptions)
    (prog : AneProgram) (hStrict : opts.strictVerified = true)
    (h : lowerCoreToAne g opts = .ok prog) :
    MultiCoreDagGraph g := by
  have hVal := lowerCoreToAne_validated g opts prog h
  rw [hStrict] at hVal
  unfold validateCoreToAne at hVal
  unfold MultiCoreDagGraph
  cases hext : extractMultiCoreDag? g with
  | none => simp [hext] at hVal
  | some _ => rfl

/-- Multi-output soundness of `Vane.Backend.LayoutSelect.lowerCoreToAne`. -/
theorem lowerCoreToAne_multi_sound (g : SSAGraph CoreOp) (opts : LayoutSelectOptions)
    (aneProg : AneProgram) (hCore : MultiCoreDagGraph g)
    (hLower : lowerCoreToAne g opts = .ok aneProg) :
    ∃ (hDag : MultiDagAneProgram aneProg)
      (hOutSz : (multiDagAneDesc aneProg hDag).outputs.size = (multiCoreDagOuts g hCore).size)
      (hDims : ∀ oi : Fin (multiCoreDagOuts g hCore).size,
        ((multiDagAneDesc aneProg hDag).outputs[oi.val]'(hOutSz.symm ▸ oi.isLt)).dims =
          (multiCoreDagOuts g hCore)[oi].dims),
      ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
        evalGraphOutputs coreFp16Sem g env = some ysCore →
        ∃ (xs : (multiDagAneDesc aneProg hDag).Inputs)
          (hLen : ysCore.length = (multiCoreDagOuts g hCore).size),
          multiCoreInputSurfaces g hCore env = some ((multiDagAneDesc aneProg hDag).inputSurfaces xs) ∧
          (EnvNonNaN env →
            ∀ (ii : Fin (multiDagAneDesc aneProg hDag).inputs.size)
              (ch : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.c)
              (r : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.h)
              (col : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.w),
              isF16NaN (xs ii ch r col) = false) ∧
          ∀ (oi : Fin (multiCoreDagOuts g hCore).size),
            let outSpec := (multiCoreDagOuts g hCore)[oi]
            let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
            ∃ (hsh : yCore.shape = [1, outSpec.dims.c, outSpec.dims.h, outSpec.dims.w]),
              ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                (multiDagAneDesc aneProg hDag).eval (multiDagAneDesc_valid aneProg hDag) xs
                  ⟨oi.val, hOutSz.symm ▸ oi.isLt⟩
                  ⟨ch.val, (hDims oi).symm ▸ ch.isLt⟩
                  ⟨r.val, (hDims oi).symm ▸ r.isLt⟩
                  ⟨col.val, (hDims oi).symm ▸ col.isLt⟩ =
                  yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                    hsh ▸ flatIdx4D_lt outSpec.dims ch r col⟩ :=
  validateCoreToAne_multi_sound g aneProg hCore (lowerCoreToAne_validated g opts aneProg hLower)

/-- Single-stage soundness of `Vane.Backend.LayoutSelect.lowerCoreToAne`. -/
theorem lowerCoreToAne_sound : Vane.Spec.S_lowerCoreToAne := by
  intro g opts aneProg hCore hLower hNoDon
  exact validateCoreToAne_sound g aneProg hCore (lowerCoreToAne_validated g opts aneProg hLower) hNoDon

private theorem e2e_core_to_hwx_donated_aux
    (g2 : SSAGraph CoreOp) (opts : LayoutSelectOptions)
    (stripMode : StripMode) (allowW : Bool)
    (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram)
    (hCore : CoreDagGraph g2)
    (hLower : lowerCoreToAne g2 opts = .ok aneProg)
    (hComp : compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm))
    (hTot : cm.verifySummary.total = aneProg.graph.nodes.size)
    (hDon : aneProg.donations.isEmpty = false)
    (env : Env UInt16) (yCore : TensorVal UInt16)
    (hev2 : evalGraphOutputs coreFp16Sem g2 env = some [yCore]) :
    ∃ (inSurfs : Array (Machine.Surface UInt16)) (yHwx : Machine.Surface UInt16),
      coreInputSurfaces g2 hCore env = some inSurfs ∧
      Machine.runProgram cm.hwx cm.info inSurfs = .ok #[yHwx] ∧
      ∃ (hsh : yCore.shape = [1, (coreDagOutDims g2 hCore).c, (coreDagOutDims g2 hCore).h, (coreDagOutDims g2 hCore).w]),
        ∀ (ch : Fin (coreDagOutDims g2 hCore).c)
          (r : Fin (coreDagOutDims g2 hCore).h)
          (col : Fin (coreDagOutDims g2 hCore).w),
          elem (coreDagOutDims g2 hCore) yHwx ch r col =
            some (yCore.data ⟨flatIdx4D (coreDagOutDims g2 hCore) ch.val r.val col.val,
              hsh ▸ flatIdx4D_lt (coreDagOutDims g2 hCore) ch r col⟩) := by
  have hExtCore : extractCoreDag? g2 = some (coreDagDesc g2 hCore) := (Option.some_get hCore).symm
  have hExtMultiCore := extractCoreDag_to_multi hExtCore
  have hMultiCore : MultiCoreDagGraph g2 := by simp [MultiCoreDagGraph, hExtMultiCore]
  have hMultiCoreDesc : multiCoreDagDesc g2 hMultiCore = {
      inputs := (coreDagDesc g2 hCore).inputs
      nodes := (coreDagDesc g2 hCore).nodes
      outputs := #[{ id := (coreDagDesc g2 hCore).outId, dims := (coreDagDesc g2 hCore).outDims }]
    } := by
    unfold multiCoreDagDesc; simp [hExtMultiCore]
  obtain ⟨hMultiDag, hOutSz, hDims, hLow⟩ := lowerCoreToAne_multi_sound g2 opts aneProg hMultiCore hLower
  obtain ⟨xs, _, hSurfs, _, hOutAll⟩ := hLow env [yCore] hev2
  have hExtMultiAne : extractMultiDagAne? aneProg = some (multiDagAneDesc aneProg hMultiDag) :=
    (Option.some_get hMultiDag).symm
  have hVal := compileAneProgram_multi_dag_nonStrict_validated aneProg stripMode allowW aneOut cm hComp hDon hTot
  obtain ⟨yHwx, hRun, hHwxEq⟩ :=
    validateMultiDagHwx_sound aneProg cm.hwx cm.info false (multiDagAneDesc aneProg hMultiDag) hExtMultiAne hVal xs
  have h0Lt : 0 < (multiCoreDagOuts g2 hMultiCore).size := by
    simp [multiCoreDagOuts, hMultiCoreDesc]
  have hOutSpec0 : (multiCoreDagOuts g2 hMultiCore)[0]'h0Lt =
      { id := (coreDagDesc g2 hCore).outId, dims := (coreDagDesc g2 hCore).outDims } := by
    simp [multiCoreDagOuts, hMultiCoreDesc]
  have hDim0 : ((multiDagAneDesc aneProg hMultiDag).outputs[0]'(hOutSz.symm ▸ h0Lt)).dims =
      coreDagOutDims g2 hCore := by
    have hD0 := hDims ⟨0, h0Lt⟩
    simpa [coreDagOutDims, hOutSpec0] using hD0
  have hMC : multiCoreInputSurfaces g2 hMultiCore env = coreInputSurfaces g2 hCore env := by
    unfold multiCoreInputSurfaces coreInputSurfaces; rw [hMultiCoreDesc]
  rw [hMC] at hSurfs
  obtain ⟨hsh0, hElem0⟩ := hOutAll ⟨0, h0Lt⟩
  have hsh : yCore.shape =
      [1, (coreDagOutDims g2 hCore).c, (coreDagOutDims g2 hCore).h, (coreDagOutDims g2 hCore).w] := by
    simpa [coreDagOutDims, hOutSpec0] using hsh0
  refine ⟨(multiDagAneDesc aneProg hMultiDag).inputSurfaces xs, yHwx, hSurfs, hRun, hsh, ?_⟩
  intro ch r col
  let oiA : Fin (multiDagAneDesc aneProg hMultiDag).outputs.size := ⟨0, hOutSz.symm ▸ h0Lt⟩
  have hDimOi : (multiDagAneDesc aneProg hMultiDag).outputs[oiA].dims = coreDagOutDims g2 hCore := by
    simpa [oiA] using hDim0
  have h1 := hHwxEq oiA ⟨ch.val, by rw [hDimOi]; exact ch.isLt⟩
    ⟨r.val, by rw [hDimOi]; exact r.isLt⟩ ⟨col.val, by rw [hDimOi]; exact col.isLt⟩
  rw [packedOutOffset_zero, elemAt_zero_eq_elem] at h1
  have h2 := hElem0 ⟨ch.val, by simpa [hOutSpec0, coreDagOutDims] using ch.isLt⟩
    ⟨r.val, by simpa [hOutSpec0, coreDagOutDims] using r.isLt⟩
    ⟨col.val, by simpa [hOutSpec0, coreDagOutDims] using col.isLt⟩
  have hEvalEq : (multiDagAneDesc aneProg hMultiDag).eval (extractMultiDagAne_valid hExtMultiAne) xs oiA
      ⟨ch.val, by rw [hDimOi]; exact ch.isLt⟩ ⟨r.val, by rw [hDimOi]; exact r.isLt⟩
      ⟨col.val, by rw [hDimOi]; exact col.isLt⟩ =
      yCore.data ⟨flatIdx4D (coreDagOutDims g2 hCore) ch.val r.val col.val,
        hsh ▸ flatIdx4D_lt (coreDagOutDims g2 hCore) ch r col⟩ := by
    simpa [oiA, hOutSpec0, coreDagOutDims] using h2
  rw [hEvalEq] at h1
  have hElemEq : elem (coreDagOutDims g2 hCore) yHwx ch r col =
      elem (multiDagAneDesc aneProg hMultiDag).outputs[oiA].dims yHwx
        ⟨ch.val, by rw [hDimOi]; exact ch.isLt⟩ ⟨r.val, by rw [hDimOi]; exact r.isLt⟩
        ⟨col.val, by rw [hDimOi]; exact col.isLt⟩ := by
    unfold elem; dsimp only [oiA]
    let cv := ch.val; let rv := r.val; let colv := col.val
    change yHwx.getD (surfOffset (coreDagOutDims g2 hCore) cv rv colv / 2) none =
      yHwx.getD (surfOffset (multiDagAneDesc aneProg hMultiDag).outputs[oiA].dims cv rv colv / 2) none
    rw [hDimOi]
  rw [hElemEq, h1]

/-- Unbroken end-to-end compilation soundness from `WellFormed` L1b `SSAGraph CoreOp`,
    through `dce → viewSimplify → lowerCoreToAne → compileAneProgram`,
    to decoded ANE `.hwx` execution under `Vane.Spec.Machine.runProgram`. -/
theorem e2e_core_to_hwx_sound : Vane.Spec.S_e2e_core_to_hwx := by
  intro g0 fuel opts stripMode allowW aneProg aneOut cm hwf0 g2 hCore hLower hComp hTot env yCore hEval0
  let g_dce := dce g0
  have hwf_dce : WellFormed g_dce := wellFormed_dce g0 hwf0
  have hev_dce : evalGraphOutputs coreFp16Sem g_dce env = some [yCore] :=
    evalGraph_dce coreFp16Sem g0 hwf0 env [yCore] hEval0
  have hvs := evalGraph_viewSimplify coreFp16Sem coreFp16Sem_viewLaw fuel
  have hev2 : evalGraphOutputs coreFp16Sem g2 env = some [yCore] :=
    hvs.2 g_dce hwf_dce env [yCore] hev_dce
  cases hDon : aneProg.donations.isEmpty with
  | true =>
    obtain ⟨hDag, hDim, hLow⟩ := lowerCoreToAne_sound g2 opts aneProg hCore hLower hDon
    obtain ⟨xs, hsh, hSurfs, hDagEq⟩ := hLow env yCore hev2
    obtain ⟨yHwx, hRun, hHwxEq⟩ := backend_dag_sound aneProg stripMode allowW aneOut cm hComp hTot hDag xs
    refine ⟨dagAneInputSurfaces aneProg hDag xs, yHwx, hSurfs, hRun, hsh, ?_⟩
    intro ch r col
    have h1 := hHwxEq ⟨ch.val, hDim.symm ▸ ch.isLt⟩ ⟨r.val, hDim.symm ▸ r.isLt⟩
      ⟨col.val, hDim.symm ▸ col.isLt⟩
    have h2 := hDagEq ⟨ch.val, hDim.symm ▸ ch.isLt⟩ ⟨r.val, hDim.symm ▸ r.isLt⟩
      ⟨col.val, hDim.symm ▸ col.isLt⟩
    rw [h2] at h1
    have hElemEq : elem (coreDagOutDims g2 hCore) yHwx ch r col =
        elem (dagAneOutDims aneProg hDag) yHwx ⟨ch.val, hDim.symm ▸ ch.isLt⟩
          ⟨r.val, hDim.symm ▸ r.isLt⟩ ⟨col.val, hDim.symm ▸ col.isLt⟩ := by
      unfold elem; dsimp only; rw [hDim]
    rw [hElemEq, h1]
  | false =>
    exact e2e_core_to_hwx_donated_aux g2 opts stripMode allowW aneProg aneOut cm
      hCore hLower hComp hTot hDon env yCore hev2

/-- Unfolded form of `e2e_core_to_hwx_sound` (registered in `Test/Audit.lean`). -/
theorem s_e2e_core_to_hwx_unfolded :
    ∀ (g0 : SSAGraph CoreOp) (fuel : Nat) (opts : LayoutSelectOptions)
      (stripMode : StripMode) (allowW : Bool)
      (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram),
      WellFormed g0 →
      let g2 := viewSimplify (dce g0) fuel
      (hCore : CoreDagGraph g2) →
      lowerCoreToAne g2 opts = .ok aneProg →
      compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm) →
      cm.verifySummary.total = aneProg.graph.nodes.size →
      ∀ (env : Env UInt16) (yCore : TensorVal UInt16),
        evalGraphOutputs coreFp16Sem g0 env = some [yCore] →
        ∃ (inSurfs : Array (Machine.Surface UInt16)) (yHwx : Machine.Surface UInt16),
          coreInputSurfaces g2 hCore env = some inSurfs ∧
          Machine.runProgram cm.hwx cm.info inSurfs = .ok #[yHwx] ∧
          ∃ (hsh : yCore.shape = [1, (coreDagOutDims g2 hCore).c, (coreDagOutDims g2 hCore).h, (coreDagOutDims g2 hCore).w]),
            ∀ (ch : Fin (coreDagOutDims g2 hCore).c)
              (r : Fin (coreDagOutDims g2 hCore).h)
              (col : Fin (coreDagOutDims g2 hCore).w),
              elem (coreDagOutDims g2 hCore) yHwx ch r col =
                some (yCore.data ⟨flatIdx4D (coreDagOutDims g2 hCore) ch.val r.val col.val,
                  hsh ▸ flatIdx4D_lt (coreDagOutDims g2 hCore) ch r col⟩) :=
  e2e_core_to_hwx_sound

end Vane.Proofs.V2
