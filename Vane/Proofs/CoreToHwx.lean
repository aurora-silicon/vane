module

public import Vane.Spec.FrozenCoreToHwx
public import Vane.Proofs.CoreToHwx.Common
public import Vane.Proofs.CoreToHwx.Extract
public import Vane.Proofs.CoreToHwx.Validate
import Vane.Proofs.CoreIR
import Vane.Proofs.BackendDag
import Vane.Proofs.ProofHelpers
import Vane.Proofs.ViewSimplify

public section

/-!
# Target 4 Soundness Proof — End-to-End CoreIR → LayoutSelect → compileAneProgram → HWX

Proves:
1. `coreFp16Sem_viewLaw : CoreViewLawful coreFp16Sem` and the extension bridge theorem
   `evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs` (in `CoreToHwx.Common`,
   publicly re-exported here).
2. `validateCoreToAne_sound` & `lowerCoreToAne_sound : Vane.Spec.S_lowerCoreToAne`.
3. `e2e_core_to_hwx_sound : Vane.Spec.S_e2e_core_to_hwx` and `s_e2e_core_to_hwx_unfolded`
   (composing `evalGraph_dce`, `evalGraph_viewSimplify`,
   `lowerCoreToAne_sound`, and `backend_dag_sound`).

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
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs
open Vane.Proofs.ProofHelpers (option_ite_some_none option_ite_none_some except_ite_error_ok)

private def CoreNodeSynOk (allNodes : List DagAneNode) : DagAneNode → Prop
  | .unary _ _ _ op => op.Valid
  | .neConv _ _ _ _ _ _ _ _ _ _ _ _ _ act _ _ _ => act.Valid
  | .neConvQuant _ _ _ _ _ _ _ _ _ _ act => act.Valid
  | .matmulJoin inIds _ _ _ _ _ => ∀ v ∈ inIds, ∃ a b h m k n m0 tm sc, DagAneNode.neMatmul a b v h m k n m0 tm sc ∈ allNodes
  | _ => True

private abbrev SynOkPost (allowLogical : Bool) (env env' : CoreShapeEnv) (cNodes1 : List DagAneNode) : Prop :=
  (∀ cn ∈ cNodes1, CoreNodeSynOk cNodes1 cn) ∧
  (env' = env ∨ ∃ (outId : ValueId) (outTy : TensorType) (outDims : TensorDims),
    (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) = some outDims ∧
    env' = (outId, outTy.shape.toList, outDims) :: env)

private abbrev EnvValNormed (cEnv : Env UInt16) (v : ValueId) : Prop :=
  ∀ t, cEnv v = some t → ∀ idx, neNorm (t.data idx) = t.data idx

private def TransposeOutNormed (cEnvExt : Env UInt16) : DagAneNode → Prop
  | .transpose _ outId _ _ perm => perm ≠ #[0, 1, 2, 3] → EnvValNormed cEnvExt outId
  | _ => True

private theorem relMatchesCore_init_aux :
    ∀ {n : Nat} (fA fC : Fin n → DagAneInput) (xs : (i : Fin n) → Tensor UInt16 (fA i).dims) (cEnvFinal : Env UInt16),
      (List.ofFn fun i : Fin n => (fA i).id).Nodup →
      (∀ i : Fin n, ∃ (cVal : TensorVal UInt16) (hsh : logicalToDims? cVal.shape = some (fA i).dims),
          cEnvFinal (fC i).id = some cVal ∧ ∀ ch r col, xs i ch r col = tensorValToTensorLogical (fA i).dims cVal hsh ch r col) →
      RelMatchesCore (List.ofFn fun i : Fin n => ((fA i).id, (fC i).id))
        (List.ofFn fun i : Fin n => ((fA i).id, (⟨(fA i).dims, xs i⟩ : DagVal))) cEnvFinal := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ _ _ hRel; simp only [List.ofFn_zero, isRelated, List.any_nil] at hRel; cases hRel
  | succ _ ih =>
    intro fA fC xs cEnvFinal hNd hAll aVid cVid hRel d t hlv
    rw [List.ofFn_succ, List.nodup_cons] at hNd
    rw [isRelated_iff, List.ofFn_succ, List.mem_cons] at hRel; rw [List.ofFn_succ, lookupDagVal] at hlv
    cases heq : ((fA 0).id == aVid) with
    | true =>
      rw [heq] at hlv; cases hlv; obtain rfl := (beq_iff_eq.mp heq).symm
      rcases hRel with hHead | hTail
      · injection hHead with _ hCEq; subst hCEq; exact hAll 0
      · rw [List.mem_ofFn] at hTail; rcases hTail with ⟨j, hj⟩; injection hj with hIdEq _
        exact absurd (List.mem_ofFn.mpr ⟨j, hIdEq⟩) hNd.1
    | false =>
      rw [heq] at hlv
      rcases hRel with hHead | hTail
      · injection hHead with hIdEq _; rw [hIdEq, beq_self_eq_true] at heq; cases heq
      · exact ih (fun i => fA i.succ) (fun i => fC i.succ) (fun i => xs i.succ) cEnvFinal hNd.2 (fun i => hAll i.succ) aVid cVid (isRelated_iff.mpr hTail) d t hlv

private theorem coreInputSurfacesLogicalList_ofFn :
    ∀ {n : Nat} (fC : Fin n → DagAneInput) (fSh : Fin n → List Nat) (fS : Fin n → Machine.Surface UInt16) (env : Env UInt16),
      (∀ i : Fin n, coreInputSurfaceLogical? (fC i) (fSh i) env = some (fS i)) →
      coreInputSurfacesLogicalList (List.ofFn fC) (List.ofFn fSh) env = some (List.ofFn fS) := by
  intro n; induction n with
  | zero => intro _ _ _ _ _; rfl
  | succ _ ih => intro fC fSh fS env hAll; rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, coreInputSurfacesLogicalList, hAll 0,
      ih (fun i => fC i.succ) (fun i => fSh i.succ) (fun i => fS i.succ) env (fun i => hAll i.succ)]

private theorem beq_false_of_nodup_cons {inps : List DagAneInput} {inp : DagAneInput}
    (hNotMem : inp.id ∉ inps.map (·.id)) {k : Nat} (hk : k < inps.length) : (inp.id == inps[k].id) = false := by
  cases hb : (inp.id == inps[k].id)
  · rfl
  · exact absurd (beq_iff_eq.mp hb ▸ List.mem_map.mpr ⟨inps[k], List.getElem_mem hk, rfl⟩) hNotMem

private theorem lookupShape_dagInputShapeEnv_of_nodup :
    ∀ {inps : List DagAneInput}, (inps.map (·.id)).Nodup →
      ∀ (i : Nat) (hi : i < inps.length), lookupShape (dagInputShapeEnv inps) inps[i].id = some inps[i].dims := by
  intro inps; induction inps with
  | nil => intro _ _ hi; cases hi
  | cons _ _ ih =>
    intro hnd i hi; cases i with
    | zero => dsimp only [dagInputShapeEnv, lookupShape, List.getElem_cons_zero]; rw [beq_self_eq_true]; rfl
    | succ k => rw [List.map_cons, List.nodup_cons] at hnd; have hk := Nat.lt_of_succ_lt_succ hi
                simp only [dagInputShapeEnv, lookupShape, List.getElem_cons_succ, beq_false_of_nodup_cons hnd.1 hk, Bool.false_eq_true, ↓reduceIte]
                exact ih hnd.2 k hk

private theorem lookupLogicalShape_dagInputLogicalShapeEnv_of_nodup :
    ∀ {inps : List DagAneInput} {shs : List (List Nat)}, shs.length = inps.length → (inps.map (·.id)).Nodup →
      ∀ (i : Nat) (hi : i < inps.length) (hs : i < shs.length),
        lookupLogicalShape (dagInputLogicalShapeEnv inps shs) inps[i].id = some (shs[i], inps[i].dims) := by
  intro inps; induction inps with
  | nil => intro _ _ _ _ hi _; cases hi
  | cons _ _ ih =>
    intro shs hlen hnd i hi hs; cases shs with | nil => cases hlen | cons _ _ =>
    cases i with
    | zero => dsimp only [dagInputLogicalShapeEnv, lookupLogicalShape, List.getElem_cons_zero]; rw [beq_self_eq_true]; rfl
    | succ k => rw [List.map_cons, List.nodup_cons] at hnd; have hk := Nat.lt_of_succ_lt_succ hi
                simp only [dagInputLogicalShapeEnv, lookupLogicalShape, List.getElem_cons_succ, beq_false_of_nodup_cons hnd.1 hk, Bool.false_eq_true, ↓reduceIte]
                exact ih (Nat.succ.inj hlen) hnd.2 k hk (Nat.lt_of_succ_lt_succ hs)

private theorem checkOutputsRelated_props {rel : List (ValueId × ValueId)} :
    ∀ {oi : Nat} {as cs : List DagAneOutput}, checkOutputsRelated rel oi as cs = .ok () →
      as.length = cs.length ∧ ∀ (k : Nat) (hk1 : k < as.length) (hk2 : k < cs.length),
        isRelated rel as[k].id cs[k].id = true ∧ as[k].dims = cs[k].dims := by
  intro oi as; induction as generalizing oi with
  | nil => intro cs h; cases cs with | cons _ _ => cases h | nil => exact ⟨rfl, fun _ hk1 _ => by cases hk1⟩
  | cons _ _ ih =>
    intro cs h; cases cs with | nil => cases h | cons _ _ =>
    dsimp only [checkOutputsRelated] at h
    have ⟨hNotRel, h⟩ := except_ite_error_ok h; have ⟨hNotDimNe, h⟩ := except_ite_error_ok h
    have ⟨hlen, hrest⟩ := ih h
    refine ⟨congrArg Nat.succ hlen, fun k hk1 hk2 => ?_⟩
    cases k with
    | zero => exact ⟨Bool.not_eq_eq_eq_not.mp hNotRel, tensorDims_eq_of_not_bne_c2a (by simp only [List.getElem_cons_zero, hNotDimNe]; exact Bool.false_ne_true)⟩
    | succ k' => exact hrest k' (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)

private theorem lookupAll_props {α : Type} {env : Env α} :
    ∀ {vs : List ValueId} {vals : List (TensorVal α)}, lookupAll env vs = some vals →
      vals.length = vs.length ∧ ∀ (k : Nat) (hk1 : k < vals.length) (hk2 : k < vs.length), env vs[k] = some vals[k] := by
  intro vs; induction vs with
  | nil => intro _ h; cases h; exact ⟨rfl, fun _ hk1 _ => by cases hk1⟩
  | cons v vs ih =>
    intro _ h; dsimp only [lookupAll] at h
    cases hv : env v with | none => rw [hv] at h; cases h | some _ =>
    cases hr : lookupAll env vs with | none => rw [hv, hr] at h; cases h | some _ =>
    rw [hv, hr] at h; cases h; have ⟨hlen, hrest⟩ := ih hr
    refine ⟨congrArg Nat.succ hlen, fun k hk1 hk2 => ?_⟩
    cases k with | zero => exact hv | succ k' => exact hrest k' (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)

private theorem extractDagOutputs_ids :
    ∀ {env0 envFinal : List (ValueId × TensorDims)} {raw : List ValueId} {outs : List DagAneOutput},
      extractDagOutputs env0 envFinal raw = some outs →
      outs.length = raw.length ∧ ∀ (k : Nat) (hk1 : k < outs.length) (hk2 : k < raw.length),
        outs[k].id = raw[k] ∧ lookupShape envFinal raw[k] = some outs[k].dims := by
  intro env0 envFinal raw; induction raw with
  | nil => intro _ h; cases h; exact ⟨rfl, fun _ hk1 _ => by cases hk1⟩
  | cons id rest ih =>
    intro _ h; dsimp only [extractDagOutputs] at h; have ⟨_, h⟩ := option_ite_none_some h
    cases ho : lookupShape envFinal id with | none => rw [ho] at h; cases h | some _ =>
    cases hr : extractDagOutputs env0 envFinal rest with | none => rw [ho, hr] at h; cases h | some _ =>
    rw [ho, hr] at h; cases h; have ⟨hlen, hrest⟩ := ih hr
    refine ⟨congrArg Nat.succ hlen, fun k hk1 hk2 => ?_⟩
    cases k with | zero => exact ⟨rfl, ho⟩ | succ k' => exact hrest k' (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)

private theorem initMultiDagEnv_shapesMatch_c2a (desc : MultiDagAneDesc) (xs : desc.Inputs) :
    EnvShapesMatch (dagInputShapeEnv desc.inputs.toList) (initMultiDagEnv desc xs) := by
  have hAux : ∀ {n : Nat} (f : Fin n → DagAneInput) (g : (i : Fin n) → Tensor UInt16 (f i).dims) (v : ValueId) (d : TensorDims),
      lookupShape (dagInputShapeEnv (List.ofFn f)) v = some d →
      ∃ t : Tensor UInt16 d, lookupDagVal (List.ofFn fun i : Fin n => ((f i).id, (⟨(f i).dims, g i⟩ : DagVal))) v = some ⟨d, t⟩ := by
    intro n; induction n with
    | zero => intro _ _ _ _ hl; cases hl
    | succ _ ih =>
      intro f g v d hl; simp only [List.ofFn_succ, dagInputShapeEnv, lookupShape] at hl; simp only [List.ofFn_succ, lookupDagVal]
      cases hEq : ((f 0).id == v) with
      | true => rw [hEq] at hl; cases hl; exact ⟨g 0, rfl⟩
      | false => rw [hEq] at hl; exact ih (fun i => f i.succ) (fun i => g i.succ) v d hl
  intro v d hl
  have hToList : desc.inputs.toList = List.ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) :=
    List.ext_getElem (by rw [Array.length_toList, List.length_ofFn]) (fun _ _ _ => by simp only [Array.getElem_toList, List.getElem_ofFn, Fin.getElem_fin])
  rw [hToList] at hl; exact hAux (fun i => desc.inputs[i]) xs v d hl

private theorem validateCoreToAne_multi_inputs_aux
    {inps : List DagAneInput} {shs : List (List Nat)} {adesc : MultiDagAneDesc} {cdesc : MultiCoreDagDesc}
    {env cEnvFinal : Env UInt16} {rel0 : List (ValueId × ValueId)}
    (hCdescInps : cdesc.inputs.toList = inps)
    (hCdescShs : cdesc.inputShapes.toList = shs)
    (hShLen : shs.length = inps.length)
    (hShLog : ∀ (i : Nat) (hi : i < inps.length) (hs : i < shs.length), logicalToDims? shs[i] = some inps[i].dims)
    (hInNodup : (inps.map (·.id)).Nodup)
    (hInTyped : CoreEnvTyped (dagInputLogicalShapeEnv inps shs) env)
    (hPres0 : ∀ v logSh d, lookupLogicalShape (dagInputLogicalShapeEnv inps shs) v = some (logSh, d) → cEnvFinal v = env v)
    (hAInNd : (adesc.inputs.toList.map (·.id)).Nodup)
    (hMatchIn : matchInputs adesc.inputs.toList cdesc.inputs.toList = .ok rel0) :
    ∃ (xs : adesc.Inputs),
      (coreInputSurfacesLogicalList cdesc.inputs.toList cdesc.inputShapes.toList env).map List.toArray =
        some (adesc.inputSurfaces xs) ∧
      RelDomainIn (dagInputShapeEnv adesc.inputs.toList) rel0 ∧
      RelMatchesCore rel0 (initMultiDagEnv adesc xs) cEnvFinal ∧
      (EnvNonNaN env → ∀ (ii : Fin adesc.inputs.size)
        (ch : Fin adesc.inputs[ii].dims.c) (r : Fin adesc.inputs[ii].dims.h)
        (col : Fin adesc.inputs[ii].dims.w), isF16NaN (xs ii ch r col) = false) ∧
      (EnvNeNorm env → ∀ (ii : Fin adesc.inputs.size)
        (ch : Fin adesc.inputs[ii].dims.c) (r : Fin adesc.inputs[ii].dims.h)
        (col : Fin adesc.inputs[ii].dims.w), neNorm (xs ii ch r col) = xs ii ch r col) := by
  have ⟨hInLen, hInDims, hm0Zip⟩ := matchInputs_props hMatchIn
  have hInSz : adesc.inputs.size = cdesc.inputs.size := by
    simp only [Array.length_toList] at hInLen; exact hInLen
  have hShSz : cdesc.inputShapes.size = cdesc.inputs.size := by
    rw [← Array.length_toList, hCdescShs, hShLen, ← hCdescInps, Array.length_toList]
  have hInShSz : adesc.inputs.size = cdesc.inputShapes.size := hInSz.trans hShSz.symm
  let xs0 : adesc.Inputs := fun i =>
    match env (cdesc.inputs[i.val]'(hInSz ▸ i.isLt)).id with
    | some t =>
      if hsh : logicalToDims? t.shape = some adesc.inputs[i].dims then
        tensorValToTensorLogical adesc.inputs[i].dims t hsh
      else fun _ _ _ => 0
    | none => fun _ _ _ => 0
  have hEachIn : ∀ i : Fin adesc.inputs.size,
      ∃ (cVal : TensorVal UInt16)
        (hsh : logicalToDims? cVal.shape = some adesc.inputs[i].dims),
        env (cdesc.inputs[i.val]'(hInSz ▸ i.isLt)).id = some cVal ∧
        cEnvFinal (cdesc.inputs[i.val]'(hInSz ▸ i.isLt)).id = some cVal ∧
        xs0 i = tensorValToTensorLogical adesc.inputs[i].dims cVal hsh ∧
        coreInputSurfaceLogical? (cdesc.inputs[i.val]'(hInSz ▸ i.isLt)) (cdesc.inputShapes[i.val]'(hInShSz ▸ i.isLt)) env =
          some (surfaceOf adesc.inputs[i].dims (xs0 i)) := by
    intro i
    have hcLt : i.val < inps.length := by rw [← hCdescInps, Array.length_toList, ← hInSz]; exact i.isLt
    have hsLt : i.val < shs.length := hShLen.symm ▸ hcLt
    have hInpEq : cdesc.inputs[i.val]'(hInSz ▸ i.isLt) = inps[i.val] := by
      rw [← Array.getElem_toList]; simp only [hCdescInps]
    have hShEq : cdesc.inputShapes[i.val]'(hInShSz ▸ i.isLt) = shs[i.val] := by
      rw [← Array.getElem_toList]; simp only [hCdescShs]
    have hluS := lookupLogicalShape_dagInputLogicalShapeEnv_of_nodup hShLen hInNodup i.val hcLt hsLt
    obtain ⟨cVal, hcEnv, hcSh, hcLog⟩ := hInTyped _ _ _ hluS
    have hDimEqI : inps[i.val].dims = adesc.inputs[i].dims := by
      rw [← hInpEq]
      exact (hInDims i.val (Array.length_toList.symm ▸ i.isLt) (Array.length_toList.symm ▸ (hInSz ▸ i.isLt))).symm
    have hcLogA : logicalToDims? cVal.shape = some adesc.inputs[i].dims := hDimEqI ▸ hcLog
    have hxsEq : xs0 i = tensorValToTensorLogical adesc.inputs[i].dims cVal hcLogA := by
      dsimp only [xs0]; rw [hInpEq, hcEnv]; simp only [hcLogA, ↓reduceDIte]
    have hSurfEq : coreInputSurfaceLogical? (cdesc.inputs[i.val]'(hInSz ▸ i.isLt)) (cdesc.inputShapes[i.val]'(hInShSz ▸ i.isLt)) env =
        some (surfaceOf adesc.inputs[i].dims (xs0 i)) := by
      rw [hInpEq, hShEq]; unfold coreInputSurfaceLogical?; rw [hcEnv]; dsimp only
      have hLogI := hShLog i.val hcLt hsLt
      rw [dite_eq_left_of_eq_true (eq_true hcSh), dite_eq_left_of_eq_true (eq_true hLogI), hxsEq]
      exact congrArg some (surfaceOf_tensorValToTensorLogical_eq hDimEqI cVal (hcSh ▸ hLogI) hcLogA)
    exact ⟨cVal, hcLogA, hInpEq ▸ hcEnv, hInpEq ▸ (hPres0 _ _ _ hluS ▸ hcEnv), hxsEq, hSurfEq⟩
  have hrel0OfFn : rel0 = List.ofFn fun i : Fin adesc.inputs.size =>
      (adesc.inputs[i].id, (cdesc.inputs[i.val]'(hInSz ▸ i.isLt)).id) :=
    hm0Zip.trans (List.ext_getElem
      (by simp only [List.length_map, List.length_zip, Array.length_toList, hInSz, Nat.min_self, List.length_ofFn])
      fun _ _ _ => by simp only [List.getElem_map, List.getElem_zip, Array.getElem_toList, List.getElem_ofFn, Fin.getElem_fin])
  have hRel0 : RelMatchesCore rel0 (initMultiDagEnv adesc xs0) cEnvFinal := by
    rw [hrel0OfFn]; unfold initMultiDagEnv
    have hAInNdOfFn : (List.ofFn fun i : Fin adesc.inputs.size => adesc.inputs[i].id).Nodup :=
      (List.ext_getElem (by simp only [List.length_ofFn, List.length_map, Array.length_toList])
        fun _ _ _ => by simp only [List.getElem_ofFn, List.getElem_map, Array.getElem_toList, Fin.getElem_fin] :
        (List.ofFn fun i : Fin adesc.inputs.size => adesc.inputs[i].id) = adesc.inputs.toList.map (·.id)) ▸ hAInNd
    exact relMatchesCore_init_aux (fun i => adesc.inputs[i]) (fun i => cdesc.inputs[i.val]'(hInSz ▸ i.isLt))
      xs0 cEnvFinal hAInNdOfFn fun i => by
        obtain ⟨cVal, hsh, _, hFinal, hxsEq, _⟩ := hEachIn i
        exact ⟨cVal, hsh, hFinal, fun _ _ _ => by rw [hxsEq]⟩
  have hDom0 : RelDomainIn (dagInputShapeEnv adesc.inputs.toList) rel0 := by
    rw [hrel0OfFn]; intro p hp; rw [List.mem_ofFn] at hp; rcases hp with ⟨i, rfl⟩
    have hlu := lookupShape_dagInputShapeEnv_of_nodup hAInNd i.val (Array.length_toList.symm ▸ i.isLt)
    simp only [Array.getElem_toList] at hlu; dsimp only [Fin.getElem_fin]; rw [hlu]; rfl
  have hSurfsEq : (coreInputSurfacesLogicalList cdesc.inputs.toList cdesc.inputShapes.toList env).map List.toArray =
      some (adesc.inputSurfaces xs0) := by
    have hListEq : cdesc.inputs.toList = List.ofFn fun i : Fin adesc.inputs.size => cdesc.inputs[i.val]'(hInSz ▸ i.isLt) :=
      List.ext_getElem (by rw [Array.length_toList, List.length_ofFn, hInSz])
        fun _ _ _ => by simp only [Array.getElem_toList, List.getElem_ofFn]
    have hShListEq : cdesc.inputShapes.toList = List.ofFn fun i : Fin adesc.inputs.size => cdesc.inputShapes[i.val]'(hInShSz ▸ i.isLt) :=
      List.ext_getElem (by rw [Array.length_toList, List.length_ofFn, hInShSz])
        fun _ _ _ => by simp only [Array.getElem_toList, List.getElem_ofFn]
    rw [hListEq, hShListEq, coreInputSurfacesLogicalList_ofFn _ _ _ env fun i => by
      obtain ⟨_, _, _, _, _, hSurf⟩ := hEachIn i; exact hSurf]
    simp only [Option.map_some, Option.some.injEq, MultiDagAneDesc.inputSurfaces]
    exact Array.ext (by simp only [List.size_toArray, List.length_ofFn, Array.size_ofFn])
      fun _ _ _ => by simp only [List.getElem_toArray, List.getElem_ofFn, Array.getElem_ofFn]
  refine ⟨xs0, hSurfsEq, hDom0, hRel0,
    fun hNonNaN ii _ _ _ => by obtain ⟨cVal, _, hcEnv, _, hxsEq, _⟩ := hEachIn ii; rw [hxsEq]; exact hNonNaN _ cVal hcEnv _,
    fun hNeNorm ii _ _ _ => by obtain ⟨cVal, _, hcEnv, _, hxsEq, _⟩ := hEachIn ii; rw [hxsEq]; exact hNeNorm _ cVal hcEnv _⟩

private theorem buildMatmulSliceNodes_synOk (curA curB : ValueId) (heads totalM k n : Nat) (scaleBits : UInt16) :
    ∀ (si rem : Nat) (nextId : ValueId),
      let res := buildMatmulSliceNodes curA curB heads totalM k n scaleBits si rem nextId
      (∀ cn ∈ res.1, ∃ a b o h m kk nn m0 tm sc, cn = .neMatmul a b o h m kk nn m0 tm sc) ∧
      (∀ v ∈ res.2.1, ∃ a b h m kk nn m0 tm sc, DagAneNode.neMatmul a b v h m kk nn m0 tm sc ∈ res.1) := by
  intro si rem; induction rem generalizing si with
  | zero => intro _; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  | succ _ ih =>
    intro nextId; have ⟨hRestNodes, hRestIds⟩ := ih (si + 1) (nextId + 1); dsimp only [buildMatmulSliceNodes]
    exact ⟨fun cn hcn => (List.mem_cons.mp hcn).elim (fun h => h ▸ ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩) (hRestNodes cn),
      fun v hv => (List.mem_cons.mp hv).elim (fun h => h ▸ ⟨_, _, _, _, _, _, _, _, _, List.mem_cons_self ..⟩)
        (fun h => let ⟨a, b, hh, m, kk, nn, m0, tm, sc, hm⟩ := hRestIds v h; ⟨a, b, hh, m, kk, nn, m0, tm, sc, List.mem_cons_of_mem _ hm⟩)⟩

private theorem coreNodeSynOk_mono {l1 l2 : List DagAneNode} (hSub : ∀ x ∈ l1, x ∈ l2) {cn : DagAneNode} (h : CoreNodeSynOk l1 cn) : CoreNodeSynOk l2 cn := by
  cases cn with
  | matmulJoin _ _ _ _ _ _ => intro v hv; obtain ⟨a, b, hh, m, k, n, m0, tm, sc, hm⟩ := h v hv; exact ⟨a, b, hh, m, k, n, m0, tm, sc, hSub _ hm⟩
  | _ => exact h

private theorem mem_ite_singleton {α : Type} {p : Prop} [Decidable p] {x y : α} (h : y ∈ (if p then [x] else [])) : y = x := by
  by_cases hp : p <;> simp only [hp, ↓reduceIte] at h
  · exact List.mem_singleton.mp h
  · cases h

private theorem mem_ite_fst_singleton {α β : Type} {p : Prop} [Decidable p] {x y : α} {a b : β} (h : y ∈ (if p then ([x], a) else ([], b)).1) : y = x := by
  by_cases hp : p <;> simp only [hp, ↓reduceIte] at h
  · exact List.mem_singleton.mp h
  · cases h

private theorem buildMaterializeConstDagNodes_synOk (ancVid : ValueId) (cDims : TensorDims) (words : Array UInt16) (nextSynthId : ValueId) (allNodes : List DagAneNode) :
    ∀ cn ∈ (buildMaterializeConstDagNodes ancVid cDims words nextSynthId).1, CoreNodeSynOk allNodes cn := by
  intro cn hcn; unfold buildMaterializeConstDagNodes at hcn; dsimp only at hcn
  cases h1 : (cDims.h == 1 && cDims.w == 1) with
  | true => simp only [h1, ↓reduceIte, List.mem_singleton] at hcn; subst hcn; trivial
  | false =>
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hcn
    cases h2 : (cDims.w == 1) with
    | true => simp only [h2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hcn; rcases hcn with rfl | rfl <;> trivial
    | false =>
      simp only [h2, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcn
      rcases hcn with (((rfl | hA) | rfl) | hB)
      · trivial
      · rw [mem_ite_fst_singleton hA]; trivial
      · trivial
      · rw [mem_ite_fst_singleton hB]; trivial

private theorem buildWideConstChunks_synOk (ancVid : ValueId) (cDims : TensorDims) (words : Array UInt16) :
    ∀ (ci rem : Nat) (nextId : ValueId) (allNodes : List DagAneNode),
      ∀ cn ∈ (buildWideConstChunks ancVid cDims words ci rem nextId).1, CoreNodeSynOk allNodes cn := by
  intro ci rem; induction rem generalizing ci with
  | zero => intro _ _ _ h; cases h
  | succ _ ih =>
    intro _ allNodes cn h; dsimp only [buildWideConstChunks] at h
    exact (List.mem_append.mp h).elim (buildMaterializeConstDagNodes_synOk _ _ _ _ allNodes cn) (ih (ci + 1) _ allNodes cn)

private theorem buildMaterializeConst4DDagNodes_synOk (ancVid : ValueId) (cDims : TensorDims) (words : Array UInt16) (nextSynthId : ValueId) (allNodes : List DagAneNode) :
    ∀ cn ∈ (buildMaterializeConst4DDagNodes ancVid cDims words nextSynthId).1, CoreNodeSynOk allNodes cn := by
  intro cn hcn; unfold buildMaterializeConst4DDagNodes at hcn
  by_cases hw : cDims.w ≤ 128
  · simp only [hw, ↓reduceIte] at hcn; exact buildMaterializeConstDagNodes_synOk _ _ _ _ allNodes cn hcn
  · simp only [hw, ↓reduceIte] at hcn
    exact (List.mem_append.mp hcn).elim (buildWideConstChunks_synOk _ _ _ _ _ _ allNodes cn) (fun h => by rw [List.mem_singleton.mp h]; trivial)

private theorem matConst_synOk (mat : CoreMatState) (cId nextSynthId : ValueId) (cDims : TensorDims) (cWords : Array UInt16) (allN : List DagAneNode) (cn : DagAneNode)
    (hcn : cn ∈ (match lookupMatConst mat.matCache cId cDims with
      | some existingVid => ([], existingVid, mat, nextSynthId)
      | none =>
        let (ancNodes, ancVid, ancOpt, nid0) :=
          match mat.anchor? with
          | some av => ([], av, some av, nextSynthId)
          | none => ([DagAneNode.constAnchor mat.in0Id nextSynthId mat.in0Dims], nextSynthId, some nextSynthId, nextSynthId + 1)
        let (chunkNodes, mv, nidC) := buildMaterializeConst4DDagNodes ancVid cDims cWords nid0
        (ancNodes ++ chunkNodes, mv, { mat with anchor? := ancOpt, matCache := (cId, cDims, mv) :: mat.matCache }, nidC)).1) :
    CoreNodeSynOk allN cn := by
  cases hlm : lookupMatConst mat.matCache cId cDims with | some _ => rw [hlm] at hcn; cases hcn | none =>
  rw [hlm] at hcn
  cases hAnc : mat.anchor? with
  | some av => rw [hAnc] at hcn; dsimp only [List.nil_append] at hcn; exact buildMaterializeConst4DDagNodes_synOk av cDims cWords nextSynthId allN cn hcn
  | none => rw [hAnc] at hcn; dsimp only [List.singleton_append] at hcn
            exact (List.mem_cons.mp hcn).elim (fun h => h ▸ trivial) (buildMaterializeConst4DDagNodes_synOk nextSynthId cDims cWords (nextSynthId + 1) allN cn)

private theorem extractCoreConstBinary_synOk
    {bop : ElemBinaryOp} {outId xId cId : ValueId} {outLog xLog : List Nat} {outDims xDims : TensorDims}
    {cSh : List Nat} {cWords : Array UInt16} {constOnLeft : Bool} {mat mat' : CoreMatState} {nextSynthId nextSynthId' : ValueId} {nds : List DagAneNode}
    (h : extractCoreConstBinary? bop outId outLog outDims xId xLog xDims cId cSh cWords constOnLeft mat nextSynthId = some (nds, mat', nextSynthId')) :
    ∀ cn ∈ nds, CoreNodeSynOk nds cn := by
  unfold extractCoreConstBinary? at h; have h := (option_ite_none_some (option_ite_none_some h).2).2
  generalize alignToLogical? xLog outLog = ax at h; cases ax with | none => cases h | some _ =>
  generalize alignToLogical? cSh outLog = ac at h; cases ac with | none => cases h | some cDims =>
  have h := (option_ite_none_some (option_ite_none_some h).2).2
  generalize (if (outDims == xDims && (bop == .add || bop == .sub || bop == .mul || bop == .div)) = true then uniformFiniteF16? cWords else none) = ou at h
  cases ou with
  | some _ =>
    cases bop with
    | add | mul => have h := (option_ite_some_none h).2; cases h; intro _ hcn; rw [List.mem_singleton.mp hcn]; rfl
    | sub => cases constOnLeft <;> (have h := (option_ite_some_none h).2; cases h; intro _ hcn; rw [List.mem_singleton.mp hcn]; rfl)
    | div =>
      cases hInv : extractNeActOp? (.lut .inverse) with | none => rw [hInv] at h; cases h | some _ =>
      rw [hInv] at h
      cases constOnLeft with
      | false => have h := (option_ite_some_none h).2; cases h; intro _ hcn; rw [List.mem_singleton.mp hcn]; rfl
      | true => have h := (option_ite_some_none h).2; cases h; intro _ hcn
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hcn; rcases hcn with rfl | rfl; exact extractNeActOp?_valid hInv; rfl
    | max | min => cases h
  | none =>
    have h := (option_ite_none_some h).2
    generalize coreBinaryToPeBinOp? bop = obin at h
    cases obin with
    | some _ => cases h; intro cn hcn
                exact (List.mem_append.mp hcn).elim (matConst_synOk mat cId nextSynthId cDims cWords _ cn) (fun hb => by rw [List.mem_singleton.mp hb]; trivial)
    | none =>
      cases hInv : extractNeActOp? (.lut .inverse) with | none => rw [hInv] at h; cases h | some _ =>
      rw [hInv] at h; cases h; intro cn hcn
      rcases List.mem_append.mp hcn with hm | hb
      · exact matConst_synOk mat cId nextSynthId cDims cWords _ cn hm
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl; exact extractNeActOp?_valid hInv; trivial

private theorem buildCoreMatmulDagNodes_synOk
    (aId bId outId : ValueId) (aDims bDims outDims : TensorDims) (is4D trA trB : Bool) (heads m k n : Nat) (scaleBits : UInt16) (nextSynthId : ValueId) :
    ∀ cn ∈ (buildCoreMatmulDagNodes aId bId outId aDims bDims outDims is4D trA trB heads m k n scaleBits nextSynthId).1,
      CoreNodeSynOk (buildCoreMatmulDagNodes aId bId outId aDims bDims outDims is4D trA trB heads m k n scaleBits nextSynthId).1 cn := by
  intro cn hcn; have hcn' := hcn; unfold buildCoreMatmulDagNodes at hcn'; dsimp only at hcn'; simp only [List.mem_append] at hcn'
  rcases hcn' with (((((h1 | h2) | h3) | h4) | h5) | h6)
  · rw [mem_ite_fst_singleton h1]; trivial
  · rw [mem_ite_fst_singleton h2]; trivial
  · rw [mem_ite_fst_singleton h3]; trivial
  · rw [mem_ite_fst_singleton h4]; trivial
  · by_cases hm16 : m ≤ 16
    · simp only [hm16, ↓reduceIte, List.mem_singleton] at h5; subst h5; trivial
    · simp only [hm16, ↓reduceIte, List.mem_append, List.mem_singleton] at h5
      rcases h5 with hSl | rfl
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := (buildMatmulSliceNodes_synOk _ _ heads m k n scaleBits 0 (Vane.Tiling.ceilDiv m 16) _).1 cn hSl; trivial
      · intro v hv; obtain ⟨a, b, hh, mm, kk, nn, m0, tm, sc, hmem⟩ := (buildMatmulSliceNodes_synOk _ _ heads m k n scaleBits 0 (Vane.Tiling.ceilDiv m 16) _).2 v hv
        exact ⟨a, b, hh, mm, kk, nn, m0, tm, sc, by unfold buildCoreMatmulDagNodes; dsimp only; simp only [List.mem_append, hm16, ↓reduceIte]; exact Or.inl (Or.inr (Or.inl hmem))⟩
  · rw [mem_ite_singleton h6]; trivial

private theorem opt_ite_prop_none_some {p : Prop} [Decidable p] {α : Type} {a : Option α} {y : α} (h : (if p then none else a) = some y) : ¬ p ∧ a = some y := by
  by_cases hp : p <;> simp only [hp, ↓reduceIte] at h
  · cases h
  · exact ⟨hp, h⟩

private theorem opt_ite_prop_some_none {p : Prop} [Decidable p] {α : Type} {a : Option α} {y : α} (h : (if p then a else none) = some y) : p ∧ a = some y := by
  by_cases hp : p <;> simp only [hp, ↓reduceIte] at h
  · exact ⟨hp, h⟩
  · cases h

private theorem opt_ite_branch {α : Type} {c : Bool} {a b : Option α} {r : α} {P : Prop}
    (h : (if c = true then a else b) = some r) (ha : a = some r → P) (hb : b = some r → P) : P := by
  cases c with | true => exact ha h | false => exact hb h

section SynOkHelpers
variable {allowLogical : Bool} {env env' : CoreShapeEnv} {cEnv' ce' : CoreConstEnv} {aEnv' ae' : CoreAliasEnv}
  {mat' m' : CoreMatState} {n' nextSynthId' outId : ValueId} {outTy : TensorType} {outDims : TensorDims} {cNodes1 : List DagAneNode}

private theorem synOk_const (hEq : some ([], env, ce', ae', m', n') = some (cNodes1, env', cEnv', aEnv', mat', nextSynthId')) :
    SynOkPost allowLogical env env' cNodes1 := by cases hEq; exact ⟨(fun _ hm => by cases hm), Or.inl rfl⟩

private theorem synOk_done {ns : List DagAneNode}
    (hd : (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) = some outDims)
    (hEq : some (ns, (outId, outTy.shape.toList, outDims) :: env, ce', ae', m', n') = some (cNodes1, env', cEnv', aEnv', mat', nextSynthId'))
    (hOk : ∀ cn ∈ ns, CoreNodeSynOk ns cn) : SynOkPost allowLogical env env' cNodes1 := by
  cases hEq; exact ⟨hOk, Or.inr ⟨outId, outTy, outDims, hd, rfl⟩⟩

private theorem synOk_nil
    (hd : (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) = some outDims)
    (hEq : some ([], (outId, outTy.shape.toList, outDims) :: env, ce', ae', m', n') = some (cNodes1, env', cEnv', aEnv', mat', nextSynthId')) :
    SynOkPost allowLogical env env' cNodes1 := synOk_done hd hEq (fun _ hm => by cases hm)

private theorem synOk_one {cn0 : DagAneNode}
    (hd : (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) = some outDims)
    (hEq : some ([cn0], (outId, outTy.shape.toList, outDims) :: env, ce', ae', m', n') = some (cNodes1, env', cEnv', aEnv', mat', nextSynthId'))
    (hOk : CoreNodeSynOk [cn0] cn0) : SynOkPost allowLogical env env' cNodes1 := synOk_done hd hEq (fun _ hcn => List.mem_singleton.mp hcn ▸ hOk)

private theorem synOk_two {a b : DagAneNode}
    (hd : (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) = some outDims)
    (hEq : some ([a, b], (outId, outTy.shape.toList, outDims) :: env, ce', ae', m', n') = some (cNodes1, env', cEnv', aEnv', mat', nextSynthId'))
    (ha : CoreNodeSynOk [a, b] a) (hb : CoreNodeSynOk [a, b] b) : SynOkPost allowLogical env env' cNodes1 :=
  synOk_done hd hEq (fun _ hcn => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hcn; rcases hcn with rfl | rfl; exact ha; exact hb)

private theorem synOk_three {a b c : DagAneNode}
    (hd : (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) = some outDims)
    (hEq : some ([a, b, c], (outId, outTy.shape.toList, outDims) :: env, ce', ae', m', n') = some (cNodes1, env', cEnv', aEnv', mat', nextSynthId'))
    (ha : CoreNodeSynOk [a, b, c] a) (hb : CoreNodeSynOk [a, b, c] b) (hc : CoreNodeSynOk [a, b, c] c) : SynOkPost allowLogical env env' cNodes1 :=
  synOk_done hd hEq (fun _ hcn => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hcn; rcases hcn with rfl | rfl | rfl; exact ha; exact hb; exact hc)

private theorem synOk_four {a b c d : DagAneNode}
    (hd : (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) = some outDims)
    (hEq : some ([a, b, c, d], (outId, outTy.shape.toList, outDims) :: env, ce', ae', m', n') = some (cNodes1, env', cEnv', aEnv', mat', nextSynthId'))
    (ha : CoreNodeSynOk [a, b, c, d] a) (hb : CoreNodeSynOk [a, b, c, d] b) (hc : CoreNodeSynOk [a, b, c, d] c) (hd4 : CoreNodeSynOk [a, b, c, d] d) :
    SynOkPost allowLogical env env' cNodes1 :=
  synOk_done hd hEq (fun _ hcn => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hcn; rcases hcn with rfl | rfl | rfl | rfl; exact ha; exact hb; exact hc; exact hd4)
end SynOkHelpers

section ExtractMatchElims
variable {β : Type} {r : β} {P : Prop}

private theorem fp16_guard {α : Type} {allowLogical : Bool}
    (env : CoreShapeEnv) (cEnv : CoreConstEnv) (mat : CoreMatState)
    (outId : ValueId) (outTy : TensorType) {f : TensorDims → Option α} {res : α}
    (h : (if (lookupLogicalShape env outId).isSome || (lookupCoreConst cEnv outId).isSome ||
             (lookupCoreQuant mat.qEnv outId).isSome then none
          else if outTy.dtype != .fp16 then none
          else match (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
            | none => none
            | some outDims => f outDims) = some res)
    (k : ∀ outDims, (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) = some outDims → f outDims = some res → P) : P := by
  have h1 := (option_ite_none_some h).2
  have h2 := (option_ite_none_some h1).2
  cases hd : (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
  | none => rw [hd] at h2; cases h2
  | some outDims => rw [hd] at h2; exact k outDims hd h2

private theorem fp16_guard_transfer {α : Type}
    (env : CoreShapeEnv) (cEnv : CoreConstEnv) (mat : CoreMatState)
    (outId : ValueId) (outTy : TensorType) {f : TensorDims → Option α} {res : α}
    (h : (if (lookupLogicalShape env outId).isSome || (lookupCoreConst cEnv outId).isSome ||
             (lookupCoreQuant mat.qEnv outId).isSome then none
          else if outTy.dtype != .fp16 then none
          else match parseDims4D? outTy.shape with
            | none => none
            | some outDims => f outDims) = some res) :
    (if (lookupLogicalShape env outId).isSome || (lookupCoreConst cEnv outId).isSome ||
        (lookupCoreQuant mat.qEnv outId).isSome then none
     else if outTy.dtype != .fp16 then none
     else match logicalToDims? outTy.shape.toList with
       | none => none
       | some outDims => f outDims) = some res := by
  have ⟨hDup, h1⟩ := option_ite_none_some h
  have ⟨hFp, h2⟩ := option_ite_none_some h1
  rw [hDup, hFp]; simp only [Bool.false_eq_true, ↓reduceIte]
  cases hd : parseDims4D? outTy.shape with
  | none => rw [hd] at h2; cases h2
  | some outDims =>
    rw [hd] at h2
    have hlog : logicalToDims? outTy.shape.toList = some outDims :=
      (parseDims4D_props hd).1 ▸ logicalToDims_of_4D (parseDims4D_props hd).2
    rw [hlog]; exact h2

private theorem match_one_in {α : Type} (ins : List ValueId)
    {f : ValueId → Option α} {res : α}
    (h : (match ins with | [inId] => f inId | _ => none) = some res)
    (k : ∀ inId, f inId = some res → P) : P := by
  cases ins with | nil => cases h | cons inId tl => cases tl with | cons _ _ => cases h | nil => exact k inId h

private theorem match_two_ins {α : Type} (ins : List ValueId)
    {f : ValueId → ValueId → Option α} {res : α}
    (h : (match ins with | [aId, bId] => f aId bId | _ => none) = some res)
    (k : ∀ aId bId, f aId bId = some res → P) : P := by
  cases ins with | nil => cases h | cons a l1 => cases l1 with | nil => cases h | cons b l2 => cases l2 with | cons _ _ => cases h | nil => exact k a b h

private theorem match_single_in {α : Type} (env : CoreShapeEnv) (ins : List ValueId)
    {f : ValueId → List Nat → TensorDims → Option α} {res : α}
    (h : (match ins with
          | [inId] => match lookupLogicalShape env inId with
            | some (inLog, inDims) => f inId inLog inDims
            | none => none
          | _ => none) = some res)
    (k : ∀ inId inLog inDims, f inId inLog inDims = some res → P) : P := by
  cases ins with | nil => cases h | cons inId tl => cases tl with | cons _ _ => cases h | nil =>
  dsimp only at h
  cases hl : lookupLogicalShape env inId with
  | none => rw [hl] at h; cases h
  | some p => rcases p with ⟨inLog, inDims⟩; rw [hl] at h; exact k inId inLog inDims h

private theorem match_conv_ins {α : Type} (ins : List ValueId) (hasBias : Bool)
    {f : ValueId → ValueId → Option ValueId → Option α} {res : α}
    (h : (let parsed? : Option (ValueId × ValueId × Option ValueId) :=
            match ins with
            | [xId, wId] => if !hasBias then some (xId, wId, none) else none
            | [xId, wId, bId] => if hasBias then some (xId, wId, some bId) else none
            | _ => none
          match parsed? with
          | none => none
          | some (xId, wId, bId?) => f xId wId bId?) = some res)
    (k : ∀ xId wId bId?, f xId wId bId? = some res → P) : P := by
  cases ins with | nil => cases h | cons xId l1 =>
  cases l1 with | nil => cases h | cons wId l2 =>
  cases l2 with
  | nil => cases hasBias with | true => cases h | false => exact k xId wId none h
  | cons bId l3 => cases l3 with | cons _ _ => cases h | nil => cases hasBias with | false => cases h | true => exact k xId wId (some bId) h

private theorem concat_shape_elim (xs : List Nat)
    {f4 : Nat → Nat → Nat → Option β} {f3 : Nat → Nat → Nat → Option β} {f2 : Nat → Option β}
    (h : (match xs with | [1, c, h, w] => f4 c h w | [h, m, k] => f3 h m k | [1, c] => f2 c | _ => none) = some r)
    (h4 : ∀ c h w, f4 c h w = some r → P) (h3 : ∀ h m k, f3 h m k = some r → P) (h2 : ∀ c, f2 c = some r → P) : P := by
  cases xs with | nil => cases h | cons a l1 =>
  cases l1 with
  | nil => cases a with | zero => cases h | succ a' => cases a' with | zero => cases h | succ _ => cases h
  | cons b l2 =>
    cases l2 with
    | nil => cases a with | zero => cases h | succ a' => cases a' with | succ _ => cases h | zero => exact h2 b h
    | cons c l3 =>
      cases l3 with
      | nil => rcases a with _ | _ | _ <;> exact h3 _ b c h
      | cons d l4 =>
        cases l4 with
        | cons _ _ => cases a with | zero => cases h | succ a' => cases a' with | zero => cases h | succ _ => cases h
        | nil => cases a with | zero => cases h | succ a' => cases a' with | succ _ => cases h | zero => exact h4 b c d h

private theorem transpose_shape_elim (a b : List Nat)
    {f2 : Nat → Nat → Option β}
    {f3 : Nat → Nat → Nat → Nat → Nat → Nat → Option β}
    {f4 : Nat → Nat → Nat → Nat → Nat → Nat → Option β}
    (h : (match a, b with
      | [1, x1], [1, x2] => f2 x1 x2
      | [x1, x2, x3], [x4, x5, x6] => f3 x1 x2 x3 x4 x5 x6
      | [1, x1, x2, x3], [1, x4, x5, x6] => f4 x1 x2 x3 x4 x5 x6
      | _, _ => none) = some r)
    (h2 : ∀ x1 x2, f2 x1 x2 = some r → P)
    (h3 : ∀ x1 x2 x3 x4 x5 x6, f3 x1 x2 x3 x4 x5 x6 = some r → P)
    (h4 : ∀ x1 x2 x3 x4 x5 x6, f4 x1 x2 x3 x4 x5 x6 = some r → P) : P := by
  cases a with | nil => cases h | cons a0 al1 =>
  cases al1 with
  | nil => cases a0 with | zero => cases h | succ a0' => cases a0' with | zero => cases h | succ _ => cases h
  | cons a1 al2 =>
    cases al2 with
    | nil =>
      cases a0 with | zero => cases h | succ a0' => cases a0' with | succ _ => cases h | zero =>
      cases b with | nil => cases h | cons b0 bl1 => cases b0 with | zero => cases h | succ b0' => cases b0' with | succ _ => cases h | zero =>
      cases bl1 with | nil => cases h | cons b1 bl2 => cases bl2 with | cons _ _ => cases h | nil => exact h2 a1 b1 h
    | cons a2 al3 =>
      cases al3 with
      | nil =>
        cases b with | nil => rcases a0 with _ | _ | _ <;> cases h | cons b0 bl1 =>
        cases bl1 with | nil => rcases a0 with _ | _ | _ <;> cases h | cons b1 bl2 =>
        cases bl2 with | nil => rcases a0 with _ | _ | _ <;> cases h | cons b2 bl3 =>
        cases bl3 with | cons _ _ => rcases a0 with _ | _ | _ <;> cases h | nil => rcases a0 with _ | _ | _ <;> exact h3 _ a1 a2 b0 b1 b2 h
      | cons a3 al4 =>
        cases al4 with
        | cons _ _ => cases a0 with | zero => cases h | succ a0' => cases a0' with | zero => cases h | succ _ => cases h
        | nil =>
          cases a0 with | zero => cases h | succ a0' => cases a0' with | succ _ => cases h | zero =>
          cases b with | nil => cases h | cons b0 bl1 => cases b0 with | zero => cases h | succ b0' => cases b0' with | succ _ => cases h | zero =>
          cases bl1 with | nil => cases h | cons b1 bl2 => cases bl2 with | nil => cases h | cons b2 bl3 =>
          cases bl3 with | nil => cases h | cons b3 bl4 => cases bl4 with | cons _ _ => cases h | nil => exact h4 a1 a2 a3 b1 b2 b3 h

private theorem slice_shape_elim (a b c d e : List Nat)
    {f4 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Option β}
    {f3 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Option β}
    {f2 : Nat → Nat → Nat → Nat → Nat → Option β}
    (h : (match a, b, c, d, e with
      | [1, x1, x2, x3], [1, x4, x5, x6], [0, x7, x8, x9], [1, x10, x11, x12], [1, x13, x14, 1] => f4 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
      | [x1, x2, x3], [x4, x5, x6], [x7, x8, x9], [x10, x11, x12], [1, 1, 1] => f3 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      | [1, x1], [1, x2], [0, x3], [1, x4], [1, x5] => f2 x1 x2 x3 x4 x5
      | _, _, _, _, _ => none) = some r)
    (h4 : ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14, f4 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = some r → P)
    (h3 : ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12, f3 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 = some r → P)
    (h2 : ∀ x1 x2 x3 x4 x5, f2 x1 x2 x3 x4 x5 = some r → P) : P := by
  cases a with | nil => cases h | cons a0 al1 =>
  cases al1 with
  | nil => cases a0 with | zero => cases h | succ a0' => cases a0' with | zero => cases h | succ _ => cases h
  | cons a1 al2 =>
    cases al2 with
    | nil =>
      cases a0 with | zero => cases h | succ a0' => cases a0' with | succ _ => cases h | zero =>
      cases b with | nil => cases h | cons b0 bl1 => cases b0 with | zero => cases h | succ b0' => cases b0' with | succ _ => cases h | zero =>
      cases bl1 with | nil => cases h | cons b1 bl2 => cases bl2 with | cons _ _ => cases h | nil =>
      cases c with | nil => cases h | cons c0 cl1 => cases c0 with | succ _ => cases h | zero =>
      cases cl1 with | nil => cases h | cons c1 cl2 => cases cl2 with | cons _ _ => cases h | nil =>
      cases d with | nil => cases h | cons d0 dl1 => cases d0 with | zero => cases h | succ d0' => cases d0' with | succ _ => cases h | zero =>
      cases dl1 with | nil => cases h | cons d1 dl2 => cases dl2 with | cons _ _ => cases h | nil =>
      cases e with | nil => cases h | cons e0 el1 => cases e0 with | zero => cases h | succ e0' => cases e0' with | succ _ => cases h | zero =>
      cases el1 with | nil => cases h | cons e1 el2 => cases el2 with | cons _ _ => cases h | nil =>
      exact h2 a1 b1 c1 d1 e1 h
    | cons a2 al3 =>
      cases al3 with
      | nil =>
        cases b with | nil => rcases a0 with _ | _ | _ <;> cases h | cons b0 bl1 => cases bl1 with | nil => rcases a0 with _ | _ | _ <;> cases h | cons b1 bl2 => cases bl2 with | nil => rcases a0 with _ | _ | _ <;> cases h | cons b2 bl3 => cases bl3 with | cons _ _ => rcases a0 with _ | _ | _ <;> cases h | nil =>
        cases c with | nil => rcases a0 with _ | _ | _ <;> cases h | cons c0 cl1 => cases cl1 with | nil => rcases a0 with _ | _ | _ <;> cases h | cons c1 cl2 => cases cl2 with | nil => rcases a0 with _ | _ | _ <;> cases h | cons c2 cl3 => cases cl3 with | cons _ _ => rcases a0 with _ | _ | _ <;> cases h | nil =>
        cases d with | nil => rcases a0 with _ | _ | _ <;> cases h | cons d0 dl1 => cases dl1 with | nil => rcases a0 with _ | _ | _ <;> cases h | cons d1 dl2 => cases dl2 with | nil => rcases a0 with _ | _ | _ <;> cases h | cons d2 dl3 => cases dl3 with | cons _ _ => rcases a0 with _ | _ | _ <;> cases h | nil =>
        cases e with | nil => rcases a0 with _ | _ | _ <;> cases h | cons e0 el1 => cases e0 with | zero => rcases a0 with _ | _ | _ <;> cases h | succ e0' => cases e0' with | succ _ => rcases a0 with _ | _ | _ <;> cases h | zero =>
        cases el1 with | nil => rcases a0 with _ | _ | _ <;> cases h | cons e1 el2 => cases e1 with | zero => rcases a0 with _ | _ | _ <;> cases h | succ e1' => cases e1' with | succ _ => rcases a0 with _ | _ | _ <;> cases h | zero =>
        cases el2 with | nil => rcases a0 with _ | _ | _ <;> cases h | cons e2 el3 => cases e2 with | zero => rcases a0 with _ | _ | _ <;> cases h | succ e2' => cases e2' with | succ _ => rcases a0 with _ | _ | _ <;> cases h | zero =>
        cases el3 with | cons _ _ => rcases a0 with _ | _ | _ <;> cases h | nil =>
        rcases a0 with _ | _ | _ <;> exact h3 _ a1 a2 b0 b1 b2 c0 c1 c2 d0 d1 d2 h
      | cons a3 al4 =>
        cases al4 with
        | cons _ _ => cases a0 with | zero => cases h | succ a0' => cases a0' with | zero => cases h | succ _ => cases h
        | nil =>
          cases a0 with | zero => cases h | succ a0' => cases a0' with | succ _ => cases h | zero =>
          cases b with | nil => cases h | cons b0 bl1 => cases b0 with | zero => cases h | succ b0' => cases b0' with | succ _ => cases h | zero =>
          cases bl1 with | nil => cases h | cons b1 bl2 => cases bl2 with | nil => cases h | cons b2 bl3 => cases bl3 with | nil => cases h | cons b3 bl4 => cases bl4 with | cons _ _ => cases h | nil =>
          cases c with | nil => cases h | cons c0 cl1 => cases c0 with | succ _ => cases h | zero =>
          cases cl1 with | nil => cases h | cons c1 cl2 => cases cl2 with | nil => cases h | cons c2 cl3 => cases cl3 with | nil => cases h | cons c3 cl4 => cases cl4 with | cons _ _ => cases h | nil =>
          cases d with | nil => cases h | cons d0 dl1 => cases d0 with | zero => cases h | succ d0' => cases d0' with | succ _ => cases h | zero =>
          cases dl1 with | nil => cases h | cons d1 dl2 => cases dl2 with | nil => cases h | cons d2 dl3 => cases dl3 with | nil => cases h | cons d3 dl4 => cases dl4 with | cons _ _ => cases h | nil =>
          cases e with | nil => cases h | cons e0 el1 => cases e0 with | zero => cases h | succ e0' => cases e0' with | succ _ => cases h | zero =>
          cases el1 with | nil => cases h | cons e1 el2 => cases el2 with | nil => cases h | cons e2 el3 => cases el3 with | nil => cases h | cons e3 el4 =>
          cases e3 with | zero => cases h | succ e3' => cases e3' with | succ _ => cases h | zero =>
          cases el4 with | cons _ _ => cases h | nil =>
          exact h4 a1 a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 d3 e1 e2 h
end ExtractMatchElims

private theorem extractCoreDagNode_synOk_and_env
    {allowLogical : Bool} {env env' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState}
    {nextSynthId nextSynthId' : ValueId} {nd : IRNode CoreOp} {cNodes1 : List DagAneNode}
    (h : extractCoreDagNode allowLogical env cEnv aEnv mat nextSynthId nd = some (cNodes1, env', cEnv', aEnv', mat', nextSynthId')) :
    SynOkPost allowLogical env env' cNodes1 := by
  cases nd with | mk _ op ins outs =>
  cases ins with | mk insL =>
  cases outs with | mk outsL =>
  cases outsL with
  | nil => unfold extractCoreDagNode at h; cases h
  | cons p tl =>
    cases tl with
    | cons _ _ => unfold extractCoreDagNode at h; cases h
    | nil =>
      cases p with | mk outId outTy =>
      cases op with
      | const p =>
        cases p with
        | quant q =>
          unfold extractCoreDagNode at h
          have h1 := (option_ite_none_some (option_ite_none_some h).2).2; clear h
          cases hsh : outTy.shape.toList with | nil => rw [hsh] at h1; cases h1 | cons d0 l1 =>
          cases l1 with | nil => rw [hsh] at h1; cases h1 | cons d1 l2 => cases l2 with | nil => rw [hsh] at h1; cases h1 | cons d2 l3 =>
          cases l3 with | nil => rw [hsh] at h1; cases h1 | cons d3 l4 => cases l4 with | cons _ _ => rw [hsh] at h1; cases h1 | nil =>
          rw [hsh] at h1; dsimp only at h1; clear hsh
          cases hw : extractQuantConvWeights? q d0 d1 (d2 * d3) with | none => rw [hw] at h1; cases h1 | some _ => rw [hw] at h1; exact synOk_const h1
        | fp16 _ | f32 _ =>
          unfold extractCoreDagNode at h
          have h1 := (option_ite_none_some (option_ite_none_some h).2).2; clear h
          cases hw : constPayloadToF16Words? _ outTy.dtype (shapeProd outTy.shape.toList) with | none => rw [hw] at h1; cases h1 | some _ => rw [hw] at h1; exact synOk_const h1
      | dequantize _ =>
        unfold extractCoreDagNode at h
        have h1 := (option_ite_none_some (option_ite_none_some h).2).2; clear h
        refine match_one_in insL h1 fun qId h2 => ?_; clear h1
        cases hq : lookupCoreQuant mat.qEnv qId with | none => rw [hq] at h2; cases h2 | some ent =>
        rcases ent with ⟨isDeq, _, _⟩
        rw [hq] at h2; clear hq; cases isDeq with | true => cases h2 | false => exact synOk_const (option_ite_some_none h2).2
      | elemUnary uop =>
        unfold extractCoreDagNode at h
        refine fp16_guard env cEnv mat outId outTy h fun outDims hd h1 => ?_; clear h
        refine match_single_in env insL h1 fun _ _ _ h2 => ?_; clear h1
        have h3 := (option_ite_none_some h2).2; clear h2
        cases hdu : coreUnaryToDagOp? uop with
        | some _ => rw [hdu] at h3; exact synOk_one hd h3 (coreUnaryToDagOp?_valid hdu)
        | none =>
          rw [hdu] at h3
          cases uop with
          | log => cases hLog2 : extractNeActOp? (.lut .log2) with | none => rw [hLog2] at h3; cases h3 | some _ => rw [hLog2] at h3; exact synOk_two hd h3 (extractNeActOp?_valid hLog2) rfl
          | softplus =>
            cases hExp : extractNeActOp? (.lut .exp) with | none => rw [hExp] at h3; cases h3 | some _ =>
            cases hLog2 : extractNeActOp? (.lut .log2) with | none => rw [hExp, hLog2] at h3; cases h3 | some _ =>
            rw [hExp, hLog2] at h3; exact synOk_four hd h3 (extractNeActOp?_valid hExp) rfl (extractNeActOp?_valid hLog2) rfl
          | _ => cases h3
      | elemBinary bop =>
        unfold extractCoreDagNode at h
        refine fp16_guard env cEnv mat outId outTy h fun outDims hd h1 => ?_; clear h
        refine match_two_ins insL h1 fun xId zId h2 => ?_; clear h1
        cases hlx : lookupLogicalShape env xId with
        | none =>
          cases hlz : lookupLogicalShape env zId with | none => rw [hlx, hlz] at h2; cases h2 | some pz =>
          rcases pz with ⟨zLog, zDims⟩; rw [hlx, hlz] at h2; clear hlx hlz; dsimp only at h2
          cases hlc : lookupCoreConst cEnv xId with | none => rw [hlc] at h2; cases h2 | some pc =>
          rcases pc with ⟨cSh, cWords⟩; rw [hlc] at h2; dsimp only at h2; clear hlc
          cases hcb : extractCoreConstBinary? bop outId outTy.shape.toList outDims (resolveAlias aEnv zId) zLog zDims xId cSh cWords true mat nextSynthId with
          | none => rw [hcb] at h2; cases h2 | some _ => rw [hcb] at h2; exact synOk_done hd h2 (extractCoreConstBinary_synOk hcb)
        | some px =>
          rcases px with ⟨xLog, xDims⟩
          cases hlz : lookupLogicalShape env zId with
          | none =>
            rw [hlx, hlz] at h2; clear hlx hlz; dsimp only at h2
            cases hlc : lookupCoreConst cEnv zId with | none => rw [hlc] at h2; cases h2 | some pc =>
            rcases pc with ⟨cSh, cWords⟩; rw [hlc] at h2; dsimp only at h2; clear hlc
            cases hcb : extractCoreConstBinary? bop outId outTy.shape.toList outDims (resolveAlias aEnv xId) xLog xDims zId cSh cWords false mat nextSynthId with
            | none => rw [hcb] at h2; cases h2 | some _ => rw [hcb] at h2; exact synOk_done hd h2 (extractCoreConstBinary_synOk hcb)
          | some pz =>
            rcases pz with ⟨_, _⟩; rw [hlx, hlz] at h2; clear hlx hlz
            have h3 := (option_ite_none_some h2).2; clear h2
            cases hb : coreBinaryToPeBinOp? bop with
            | some _ => rw [hb] at h3; exact synOk_one hd h3 trivial
            | none => rw [hb] at h3; cases hInv : extractNeActOp? (.lut .inverse) with | none => rw [hInv] at h3; cases h3 | some _ => rw [hInv] at h3; exact synOk_two hd h3 (extractNeActOp?_valid hInv) trivial
      | lut act =>
        unfold extractCoreDagNode at h
        refine fp16_guard env cEnv mat outId outTy h fun outDims hd h1 => ?_; clear h
        refine match_one_in insL h1 fun inId h2 => ?_; clear h1
        cases hlu : lookupLogicalShape env inId with | none => rw [hlu] at h2; cases h2 | some _ =>
        cases ha : extractNeActOp? act with | none => rw [hlu, ha] at h2; cases h2 | some _ =>
        rw [hlu, ha] at h2; exact synOk_one hd (option_ite_none_some h2).2 (extractNeActOp?_valid ha)
      | conv kh kw sh sw pads groups hasBias act =>
        unfold extractCoreDagNode at h
        refine fp16_guard env cEnv mat outId outTy h fun outDims hd h1 => ?_; clear h
        refine match_conv_ins insL hasBias h1 fun xId wId bId? hb => ?_; clear h1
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
          | none => exact synOk_one hd hb1 hv
          | some bId => dsimp only at hb1; cases hlb : lookupCoreConst cEnv bId with | none => rw [hlb] at hb1; cases hb1 | some _ => rw [hlb] at hb1; exact synOk_one hd (option_ite_some_none hb1).2 hv
        | some pw =>
          rcases pw with ⟨_, _⟩; rw [hlw] at hb; clear hlw
          cases ha : extractConvAct? act with | none => rw [ha] at hb; cases hb | some _ =>
          rw [ha] at hb; have hv := extractConvAct?_valid ha
          have hb1 := (option_ite_none_some hb).2; clear hb
          cases hcg : checkCoreConvGeom? inDims outDims kh kw sh sw pads groups with | none => rw [hcg] at hb1; cases hb1 | some cg =>
          rcases cg with ⟨_, _, _⟩; rw [hcg] at hb1; clear hcg
          have hb2 := (option_ite_none_some hb1).2; clear hb1
          cases bId? with
          | none => exact synOk_one hd (option_ite_some_none hb2).2 hv
          | some bId => dsimp only at hb2; cases hlb : lookupCoreConst cEnv bId with | none => rw [hlb] at hb2; cases hb2 | some _ => rw [hlb] at hb2; exact synOk_one hd (option_ite_some_none (option_ite_none_some hb2).2).2 hv
      | pool kind kh kw sh sw pad excl =>
        unfold extractCoreDagNode at h
        refine fp16_guard env cEnv mat outId outTy h fun outDims hd h1 => ?_; clear h
        have h2 := (option_ite_none_some h1).2; clear h1
        refine match_single_in env insL h2 fun _ _ inDims h3 => ?_; clear h2
        have h4 := (option_ite_none_some h3).2; clear h3; dsimp only at h4
        cases hrb : Vane.Pool.resolvePoolBackend { target := .h16, op := kind, dims := inDims, kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl } with
        | error _ => rw [hrb] at h4; cases h4
        | ok res => rcases res with ⟨backend, _⟩; rw [hrb] at h4; clear hrb; have h5 := (option_ite_some_none h4).2; clear h4; cases backend <;> exact synOk_one hd (option_ite_some_none h5).2 trivial
      | reduce op axes _ _ =>
        unfold extractCoreDagNode at h
        refine fp16_guard env cEnv mat outId outTy h fun outDims hd h1 => ?_; clear h
        have h2 := (option_ite_none_some h1).2; clear h1
        refine match_single_in env insL h2 fun _ inLog inDims h3 => ?_; clear h2
        cases hax : parseCoreReduceAxesLogical? inLog.length axes with | none => rw [hax] at h3; cases h3 | some pAx =>
        rcases pAx with ⟨_, _, _⟩; rw [hax] at h3; clear hax
        have h5 := (option_ite_none_some (option_ite_none_some h3).2).2; clear h3
        refine opt_ite_branch h5 (fun h6 => synOk_one hd (option_ite_some_none h6).2 trivial) fun h6 =>
          opt_ite_branch (option_ite_some_none h6).2 (fun h7 => ?_) fun h7 => ?_
        · clear h5 h6
          cases op with
          | max | min | sum => exact synOk_one hd (opt_ite_prop_some_none h7).2 trivial
          | mean =>
            by_cases hle : inDims.c ≤ 16384 <;> simp only [hle, ↓reduceIte] at h7
            · exact synOk_one hd (opt_ite_prop_some_none h7).2 trivial
            · cases h7
          | _ => cases h7
        · have h8 := (opt_ite_prop_some_none h7).2; clear h5 h6 h7
          cases op with
          | rsqrtMeanSquare | rsqrtSumSquare =>
            have h9 := (option_ite_none_some h8).2; clear h8
            cases hAct : extractNeActOp? (.lut (.rsqrt 0.0)) with | none => rw [hAct] at h9; cases h9 | some _ =>
            rw [hAct] at h9; have hv := extractNeActOp?_valid hAct
            exact opt_ite_branch h9 (fun h10 => synOk_three hd h10 trivial trivial hv) (fun h10 => synOk_four hd h10 trivial trivial rfl hv)
          | sumSquare => exact synOk_two hd h8 trivial trivial
          | l2 => cases hAct : extractNeActOp? (.lut .sqrt) with | none => rw [hAct] at h8; cases h8 | some _ => rw [hAct] at h8; exact synOk_three hd h8 trivial trivial (extractNeActOp?_valid hAct)
          | invSum => cases hAct : extractNeActOp? (.lut .inverse) with | none => rw [hAct] at h8; cases h8 | some _ => rw [hAct] at h8; exact synOk_two hd h8 trivial (extractNeActOp?_valid hAct)
          | _ => cases h8
      | slice beg en st =>
        unfold extractCoreDagNode at h
        refine fp16_guard env cEnv mat outId outTy h fun outDims hd h1 => ?_; clear h
        refine match_single_in env insL h1 fun _ inLog _ h2 => ?_; clear h1
        exact slice_shape_elim inLog outTy.shape.toList beg.toList en.toList st.toList h2
          (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h3 => opt_ite_branch (option_ite_some_none h3).2 (synOk_nil hd) fun h4 => opt_ite_branch h4 (fun h5 => synOk_one hd h5 trivial) fun h5 => synOk_one hd h5 trivial)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ h3 => opt_ite_branch (option_ite_some_none h3).2 (synOk_nil hd) fun h4 => opt_ite_branch h4 (fun h5 => synOk_one hd h5 trivial) fun h5 => synOk_one hd (option_ite_some_none h5).2 trivial)
          (fun _ _ _ _ _ h3 => opt_ite_branch (option_ite_some_none h3).2 (synOk_nil hd) fun h4 => opt_ite_branch h4 (fun h5 => synOk_one hd h5 trivial) fun h5 => synOk_one hd h5 trivial)
      | concat _ =>
        unfold extractCoreDagNode at h
        refine fp16_guard env cEnv mat outId outTy h fun outDims hd h1 => ?_; clear h
        have h2 := (opt_ite_prop_none_some h1).2; clear h1
        cases hlp : lookupLogicalShapeList env insL with | none => rw [hlp] at h2; cases h2 | some _ =>
        rw [hlp] at h2; clear hlp
        exact concat_shape_elim outTy.shape.toList h2
          (fun _ _ _ h4 => opt_ite_branch (option_ite_none_some h4).2 (fun h5 => synOk_one hd (option_ite_some_none h5).2 trivial) fun h5 => synOk_one hd (option_ite_some_none (option_ite_some_none h5).2).2 trivial)
          (fun _ _ _ h4 => synOk_one hd (option_ite_some_none h4).2 trivial) (fun _ h4 => synOk_one hd (option_ite_some_none h4).2 trivial)
      | reshape _ =>
        unfold extractCoreDagNode at h
        refine fp16_guard env cEnv mat outId outTy h fun outDims hd h1 => ?_; clear h
        refine match_single_in env insL h1 fun _ _ _ h2 => ?_; clear h1
        exact opt_ite_branch (option_ite_some_none h2).2 (synOk_nil hd) fun h3 => synOk_one hd h3 trivial
      | transpose _ =>
        unfold extractCoreDagNode at h
        refine fp16_guard env cEnv mat outId outTy h fun outDims hd h1 => ?_; clear h
        refine match_single_in env insL h1 fun _ inLog _ h2 => ?_; clear h1
        exact transpose_shape_elim inLog outTy.shape.toList h2
          (fun _ _ h3 => synOk_nil hd (option_ite_some_none h3).2)
          (fun _ _ _ _ _ _ h3 => opt_ite_branch h3 (synOk_nil hd) fun h4 => opt_ite_branch (option_ite_some_none h4).2 (fun h5 => synOk_one hd (option_ite_some_none h5).2 trivial) fun h5 => synOk_three hd (option_ite_some_none h5).2 trivial trivial trivial)
          (fun _ _ _ _ _ _ h3 => opt_ite_branch (option_ite_some_none h3).2 (synOk_nil hd) fun h4 => synOk_one hd h4 trivial)
      | matmul trA trB scaleBits =>
        unfold extractCoreDagNode at h
        refine fp16_guard env cEnv mat outId outTy h fun outDims hd h1 => ?_; clear h
        refine match_two_ins insL h1 fun aId bId h2 => ?_; clear h1
        cases hla : lookupLogicalShape env aId with | none => rw [hla] at h2; cases h2 | some pa =>
        cases hlb : lookupLogicalShape env bId with | none => rw [hla, hlb] at h2; cases h2 | some pb =>
        rcases pa with ⟨aLog, aDims⟩; rcases pb with ⟨bLog, bDims⟩
        rw [hla, hlb] at h2; dsimp only at h2; clear hla hlb
        cases hpm : parseCoreMatmulModeLogical? trA trB scaleBits aLog bLog outTy.shape.toList aDims bDims outDims with
        | none => rw [hpm] at h2; cases h2 | some _ => rw [hpm] at h2; exact synOk_done hd h2 (buildCoreMatmulDagNodes_synOk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

private theorem extractCoreDagNodes_synOk :
    ∀ {allowLogical : Bool} {env envFinal : CoreShapeEnv} {cEnv cEnvFinal : CoreConstEnv}
      {aEnv aEnvFinal : CoreAliasEnv} {mat matFinal : CoreMatState}
      {nextSynthId nextSynthIdFinal : ValueId} {rawNodes : List (IRNode CoreOp)}
      {cNodes : List DagAneNode},
      extractCoreDagNodes allowLogical env cEnv aEnv mat nextSynthId rawNodes =
        some (cNodes, envFinal, cEnvFinal, aEnvFinal, matFinal, nextSynthIdFinal) →
      ∀ cn ∈ cNodes, CoreNodeSynOk cNodes cn := by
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
        · exact coreNodeSynOk_mono (fun _ => List.mem_append_left _) ((extractCoreDagNode_synOk_and_env h1).1 cn h1m)
        · exact coreNodeSynOk_mono (fun _ => List.mem_append_right _) (ih h2 cn h2m)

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
    EnvValNormed cEnv v := by
  intro t ht; cases Option.some.inj (ht.symm.trans hTy)
  exact tensorValNormed_of_logical hy hPix

private theorem envValNormed_extend {cEnv : Env UInt16} {normed : List ValueId} {v : ValueId}
    (hNormed : ∀ w ∈ normed, EnvValNormed cEnv w) (hV : EnvValNormed cEnv v) :
    ∀ w ∈ v :: normed, EnvValNormed cEnv w := fun w hw => by
  rcases List.mem_cons.mp hw with rfl | hw'
  · exact hV
  · exact hNormed w hw'

private theorem envValNormed_cond_extend {cEnv : Env UInt16} {normed : List ValueId} {v : ValueId} {b : Bool}
    (hNormed : ∀ w ∈ normed, EnvValNormed cEnv w) (hV : b = true → EnvValNormed cEnv v) :
    ∀ w ∈ (if b then v :: normed else normed), EnvValNormed cEnv w := by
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
      (∀ v ∈ vs, EnvValNormed cEnv v) →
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
      (∀ v ∈ vs, EnvValNormed cEnv v) →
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
    (hSatNd : CoreNodeSatisfied cEnvExt nd) (hSynNd : CoreNodeSynOk allNodes nd)
    (hNormOk : dagNodesNormOk normed (nd :: rest) = true) (hNormed : ∀ v ∈ normed, EnvValNormed cEnvExt v) :
    ∃ normed', dagNodesNormOk normed' rest = true ∧ (∀ v ∈ normed', EnvValNormed cEnvExt v) ∧ TransposeOutNormed cEnvExt nd := by
  cases nd with
  | unary _ _ _ _ => rcases hSatNd with ⟨_, _, _, hy, _, hTy, hPix⟩; exact ⟨_, hNormOk, envValNormed_extend hNormed (envValNormed_of_sat hy hTy fun _ _ _ => by rw [hPix]; exact neNorm_evalDagUnaryOp hSynNd _), trivial⟩
  | binary _ _ _ _ _ _ _ _ => rcases hSatNd with ⟨_, _, _, _, _, _, hy, _, _, _, _, hTy, hPix⟩; exact ⟨_, hNormOk, envValNormed_extend hNormed (envValNormed_of_sat hy hTy fun _ _ _ => by rw [hPix]; exact neNorm_peF16Binary _ _ _), trivial⟩
  | neConv _ cOut _ _ _ _ _ _ _ _ _ _ _ _ hx' vy' ep' =>
    have hOutN : EnvValNormed cEnvExt cOut := by
      cases hx' with | zero => exact False.elim hSatNd | succ n1 => cases n1 with | succ _ => exact False.elim hSatNd | zero =>
      cases vy' with | zero => exact False.elim hSatNd | succ n2 => cases n2 with | succ _ => exact False.elim hSatNd | zero =>
      cases ep' with | true => exact False.elim hSatNd | false =>
      rcases hSatNd with ⟨_, _, _, _, _, hy, _, hTy, hPix⟩; exact envValNormed_of_sat hy hTy fun _ _ _ => by rw [hPix]; exact neNorm_convActDesc hSynNd (neNorm_q15ToFp16 _)
    exact ⟨_, hNormOk, envValNormed_extend hNormed hOutN, trivial⟩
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
      have hOutOf : normed.contains cIn = true → EnvValNormed cEnvExt cOut := fun hc => by
        rcases hSatNd with ⟨_, _, txVal, _, _, hy, hTx, hTy, hPix⟩
        exact envValNormed_of_sat hy hTy fun ch r col => by have hP := hPix ch r col; simp only [Bool.false_eq_true, ↓reduceIte] at hP; rw [hP]; exact hNormed cIn (List.contains_iff_mem.mp hc) txVal hTx _
      dsimp only [dagNodesNormOk] at hNormOk
      cases hId : (inD == outD) with
      | true => rw [hId] at hNormOk; exact ⟨_, hNormOk, envValNormed_cond_extend hNormed hOutOf, trivial⟩
      | false => rw [hId] at hNormOk; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hNormOk; exact ⟨_, hNormOk.2, envValNormed_extend hNormed (hOutOf hNormOk.1), trivial⟩
  | transpose cIn cOut inD _ perm =>
    have hOutOf : normed.contains cIn = true → EnvValNormed cEnvExt cOut := fun hc => by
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
    have hInN : ∀ v ∈ cIns, EnvValNormed cEnvExt v := fun v hv => by
      obtain ⟨_, _, hh, mm, _, nn, _, _, _, hmem⟩ := hSynNd v hv; rcases hAllSat _ hmem with ⟨_, _, _, _, _, _, hy, _, _, hTy, hPix⟩
      exact @envValNormed_of_sat cEnvExt v { c := hh * mm, h := 1, w := nn } _ hy hTy fun _ _ _ => by rw [hPix]; exact neNorm_evalNeMatmulCell ..
    rcases hSatNd with ⟨_, _, hy, _, hTy, hCmi, hPix⟩
    exact ⟨_, hNormOk, envValNormed_extend hNormed (@envValNormed_of_sat cEnvExt cOut { c := heads * totalM, h := 1, w := n } _ hy hTy fun _ _ _ => by rw [hPix]; exact neNorm_evalMatmulJoinPixel (coreMatmulJoinInputs_normed hCmi hInN) _ _ _), trivial⟩
  | constAnchor _ cOut _ => rcases hSatNd with ⟨_, _, _, _, _, _, hy, _, hTy, hPix⟩; exact ⟨_, hNormOk, envValNormed_extend hNormed (@envValNormed_of_sat cEnvExt cOut { c := 1, h := 1, w := 1 } _ hy hTy fun _ _ _ => by rw [hPix]; exact neNorm_neNorm _), trivial⟩

private theorem coreNodes_normed_of_dagNodesNormOk
    {cEnvExt : Env UInt16} {allNodes : List DagAneNode}
    (hAllSat : ∀ cn ∈ allNodes, CoreNodeSatisfied cEnvExt cn)
    (hAllSyn : ∀ cn ∈ allNodes, CoreNodeSynOk allNodes cn) :
    ∀ {normed : List ValueId} {rest : List DagAneNode},
      dagNodesNormOk normed rest = true →
      (∀ cn ∈ rest, cn ∈ allNodes) →
      (∀ v ∈ normed, EnvValNormed cEnvExt v) →
      ∀ cn ∈ rest, TransposeOutNormed cEnvExt cn := by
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

private theorem dagNodesNormOk_of_dagNormFreeAux_append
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

private theorem dagNodesNormOk_of_dagNodesAllCovered :
    ∀ {normed : List ValueId} {nodes : List DagAneNode},
      dagNodesAllCovered normed nodes = true →
      dagNodesNormOk normed nodes = true := by
  intro normed nodes; induction nodes generalizing normed with
  | nil => intro _; rfl
  | cons nd _ ih =>
    intro h; dsimp only [dagNodesAllCovered] at h; simp only [Bool.and_eq_true] at h
    rcases h with ⟨hIn, hRest⟩
    have ih' := ih hRest
    cases nd with
    | reshape _ _ inD outD applyNorm =>
      dsimp only [dagNodesNormOk]
      cases applyNorm with
      | true => exact ih'
      | false =>
        simp only [DagAneNode.inIds, List.all_cons, List.all_nil, Bool.and_true] at hIn
        cases hId : (inD == outD) with
        | true => simp only [hId, hIn, ↓reduceIte]; exact ih'
        | false => simp only [hId, Bool.false_eq_true, ↓reduceIte, hIn, Bool.true_and]; exact ih'
    | transpose _ _ _ _ perm =>
      simp only [DagAneNode.inIds, List.all_cons, List.all_nil, Bool.and_true] at hIn
      dsimp only [dagNodesNormOk]
      cases hId : (perm == #[0, 1, 2, 3]) with
      | true => simp only [hIn, ↓reduceIte]; exact ih'
      | false => simp only [Bool.false_eq_true, ↓reduceIte, hIn, Bool.true_and]; exact ih'
    | cSlice _ _ _ _ _ =>
      simp only [DagAneNode.inIds, List.all_cons, List.all_nil, Bool.and_true] at hIn
      dsimp only [dagNodesNormOk]; rw [hIn]; exact ih'
    | cConcat _ _ _ _ =>
      simp only [DagAneNode.inIds] at hIn; dsimp only [dagNodesNormOk]; rw [hIn]; exact ih'
    | slice4D _ _ _ _ _ _ _ _ _ =>
      simp only [DagAneNode.inIds, List.all_cons, List.all_nil, Bool.and_true] at hIn
      dsimp only [dagNodesNormOk]; simp only [hIn, Bool.true_and]; exact ih'
    | hwConcat _ _ _ _ _ =>
      simp only [DagAneNode.inIds] at hIn
      dsimp only [dagNodesNormOk]; simp only [hIn, Bool.true_and]; exact ih'
    | _ => exact ih'

private theorem isOversizedTranspose_ne_id {inDims : TensorDims} {perm : Array Nat}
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

private theorem resolveCoreOutputs_satisfies
    {synthBase : ValueId} {env0 sEnvFinal : CoreShapeEnv}
    {aEnv : CoreAliasEnv} {cNodes : List DagAneNode} {cEnvFinal : Env UInt16}
    (hShapeLt : ∀ p ∈ sEnvFinal, p.1 < synthBase)
    (hTyped : CoreEnvTyped sEnvFinal cEnvFinal)
    (hAlias : CoreAliasEnvValid sEnvFinal aEnv cEnvFinal)
    (hOversizedN : ∀ rOut, rOut < synthBase → isOversizedTransposeProducer cNodes rOut = true →
      EnvValNormed cEnvFinal rOut) :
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

private theorem tensorValToTensorLogical_dim_eq {d1 d2 : TensorDims} (hD : d1 = d2)
    (v : TensorVal UInt16) (h1 : logicalToDims? v.shape = some d1) (h2 : logicalToDims? v.shape = some d2)
    (ch : Fin d2.c) (r : Fin d2.h) (col : Fin d2.w) :
    tensorValToTensorLogical d1 v h1 ⟨ch.val, hD ▸ ch.isLt⟩ ⟨r.val, hD ▸ r.isLt⟩ ⟨col.val, hD ▸ col.isLt⟩ =
      tensorValToTensorLogical d2 v h2 ch r col := by
  subst hD; rfl

private theorem inputShapesMatch_lift (env : Env UInt16) (ins : List (ValueId × String × TensorType)) :
    inputShapesMatch (liftFp16Env env) ins = inputShapesMatch env ins := by
  induction ins with
  | nil => rfl
  | cons hd _ ih =>
    rcases hd with ⟨v, _, _⟩; dsimp only [inputShapesMatch, liftFp16Env]
    cases env v with
    | none => rfl
    | some _ => simp only [Option.map_some, liftFp16Tensor, ih]

private theorem lookupAll_unlift_eq {qEnv : Env CoreQuantScalar} :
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

private theorem evalCoreFp16Outputs_destruct {g : SSAGraph CoreOp} {env : Env UInt16}
    {ys : List (TensorVal UInt16)} (h : evalCoreFp16Outputs g env = some ys) :
    inputShapesMatch env g.inputs.toList = true ∧
    ∃ qEnvF, evalNodes coreFp16QuantSem (liftFp16Env env) g.nodes.toList = some qEnvF ∧
      lookupAll (unliftFp16Env qEnvF) g.outputs.toList = some ys := by
  unfold evalCoreFp16Outputs evalGraphOutputs evalGraph at h
  rw [inputShapesMatch_lift] at h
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
        exact ⟨rfl, qEnvF, rfl, lookupAll_unlift_eq hLuQ h⟩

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
        { in0Id := in0.id, in0Dims := in0.dims } (maxGraphValueId g + 1) g.nodes.toList =
        some (cNodes, sEnvFinal, constEnvFinal, aliasFinal, matFinal, nextSynthFinal) ∧
      dagNodesAllCovered (inpsL.map (·.id)) cNodes = true ∧
      resolveCoreOutputs (dagInputLogicalShapeEnv inpsL shsL) sEnvFinal aliasFinal cNodes nextSynthFinal g.outputs.toList =
        some (copyNodes, cOuts, nextSynthOut) ∧
      cdesc = { inputs := inpsL.toArray, inputShapes := shsL.toArray,
                nodes := (cNodes ++ copyNodes).toArray, outputs := cOuts.toArray } := by
  unfold extractMultiCoreDag? at h
  have ⟨_, h⟩ := option_ite_none_some h
  cases hInExt : extractDagInputsLogical g.inputs.toList with | none => rw [hInExt] at h; cases h | some inPair =>
  rcases inPair with ⟨inps, shs⟩
  cases inps with | nil => rw [hInExt] at h; cases h | cons in0 restInps =>
  cases shs with | nil => rw [hInExt] at h; cases h | cons sh0 restShs =>
  rw [hInExt] at h; dsimp only at h
  cases hNdExt : extractCoreDagNodes true (dagInputLogicalShapeEnv (in0 :: restInps) (sh0 :: restShs)) [] []
      { in0Id := in0.id, in0Dims := in0.dims } (maxGraphValueId g + 1) g.nodes.toList with
  | none => rw [hNdExt] at h; cases h
  | some sext =>
    rcases sext with ⟨cNodes, sEnvFinal, constEnvFinal, aliasFinal, matFinal, nextSynthFinal⟩
    rw [hNdExt] at h; dsimp only at h
    have ⟨hNonEmptyCov, h⟩ := option_ite_none_some h
    have hCov : dagNodesAllCovered ((in0 :: restInps).map (·.id)) cNodes = true :=
      Bool.not_eq_eq_eq_not.mp (Bool.or_eq_false_iff.mp hNonEmptyCov).2
    cases hOutsExt : resolveCoreOutputs (dagInputLogicalShapeEnv (in0 :: restInps) (sh0 :: restShs))
        sEnvFinal aliasFinal cNodes nextSynthFinal g.outputs.toList with
    | none => rw [hOutsExt] at h; cases h
    | some outTriple =>
      rcases outTriple with ⟨copyNodes, cOuts, nextSynthOut⟩
      rw [hOutsExt] at h; cases h
      exact ⟨in0, restInps, sh0, restShs, cNodes, copyNodes, sEnvFinal, constEnvFinal,
        aliasFinal, matFinal, nextSynthFinal, nextSynthOut, cOuts, rfl, hNdExt, hCov, hOutsExt, rfl⟩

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
        (cdesc.needsInputNeNorm = true → EnvNeNorm env) →
        evalCoreFp16Outputs g env = some ysCore →
        ∃ (xs : adesc.Inputs)
          (hLen : ysCore.length = cdesc.outputs.size),
          (coreInputSurfacesLogicalList cdesc.inputs.toList cdesc.inputShapes.toList env).map List.toArray =
            some (adesc.inputSurfaces xs) ∧
          (EnvNonNaN env →
            ∀ (ii : Fin adesc.inputs.size)
              (ch : Fin adesc.inputs[ii].dims.c)
              (r : Fin adesc.inputs[ii].dims.h)
              (col : Fin adesc.inputs[ii].dims.w),
              isF16NaN (xs ii ch r col) = false) ∧
          (EnvNeNorm env →
            ∀ (ii : Fin adesc.inputs.size)
              (ch : Fin adesc.inputs[ii].dims.c)
              (r : Fin adesc.inputs[ii].dims.h)
              (col : Fin adesc.inputs[ii].dims.w),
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
  have hNormImpl : adesc.needsInputNeNorm = true → cdesc.needsInputNeNorm = true := fun hA => by
    cases hC : cdesc.needsInputNeNorm with
    | true => rfl
    | false => rw [hC, hA] at hNormGuardFalse; cases hNormGuardFalse
  obtain ⟨rel0, hMatchIn, hRest1⟩ := except_bind_ok_c2a hVal
  obtain ⟨relFinal, hValNodes, hOutCheck⟩ := except_bind_ok_c2a hRest1
  have ⟨hOutLenList, hOutEach⟩ := checkOutputsRelated_props hOutCheck
  have hOutSz : adesc.outputs.size = cdesc.outputs.size := by
    simp only [Array.length_toList] at hOutLenList; exact hOutLenList
  have hDims : ∀ oi : Fin cdesc.outputs.size,
      (adesc.outputs[oi.val]'(hOutSz.symm ▸ oi.isLt)).dims = cdesc.outputs[oi].dims := fun oi =>
    (hOutEach oi.val (Array.length_toList.symm ▸ (hOutSz.symm ▸ oi.isLt)) (Array.length_toList.symm ▸ oi.isLt)).2
  refine ⟨hOutSz, hDims, hNormImpl, fun env ysCore hEnvNeNormCond hEvalOut => ?_⟩
  obtain ⟨in0, restInps, sh0, restShs, cNodes, copyNodes, sEnvFinal, constEnvFinal, aliasFinal,
    matFinal, nextSynthFinal, nextSynthOut, cOuts, hInExt, hNdExt, hCov, hOutsExt, hCdescEq⟩ :=
    extractMultiCoreDag_destruct hExtCore
  let inpsL := in0 :: restInps
  let shsL := sh0 :: restShs
  have hCdescInps : cdesc.inputs.toList = inpsL := by rw [hCdescEq]
  have hCdescShs : cdesc.inputShapes.toList = shsL := by rw [hCdescEq]
  have hCdescNodes : cdesc.nodes.toList = cNodes ++ copyNodes := by rw [hCdescEq]
  have hCdescOuts : cdesc.outputs.toList = cOuts := by rw [hCdescEq]
  obtain ⟨hInMatch, qEnvFinal, hEvNodes, hLuU⟩ := evalCoreFp16Outputs_destruct hEvalOut
  let cEnvFinal := unliftFp16Env qEnvFinal
  have ⟨hYsLen, hYsEach⟩ := lookupAll_props hLuU
  have ⟨_, hShLen, hInNodup, hShLog, hEnvOk, hRawMem, hInTyped⟩ := extractDagInputsLogical_props hInExt
  have hUnlLift : unliftFp16Env (liftFp16Env env) = env := unliftFp16Env_lift env
  have hMat0Valid : CoreMatStateValid (maxGraphValueId g + 1) (maxGraphValueId g + 1)
      (dagInputLogicalShapeEnv inpsL shsL) [] env { in0Id := in0.id, in0Dims := in0.dims } :=
    ⟨⟨sh0, by dsimp only [inpsL, shsL, dagInputLogicalShapeEnv, lookupLogicalShape]; rw [beq_self_eq_true]; rfl⟩,
     (fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  have hInShapeLt : ∀ p ∈ dagInputLogicalShapeEnv inpsL shsL, p.1 < maxGraphValueId g + 1 := fun p hm => by
    obtain ⟨_, _, hraw⟩ := hRawMem p hm; exact Nat.lt_succ_of_le (maxGraphValueId_ge_input hraw)
  obtain ⟨cEnvExtFinal, hSynthLe, hShapeLtF, hTypedF, hAliasF, hExtAgreeFinal, hPres0, _, hSatCore⟩ :=
    evalCoreNodes_quant_satisfies
      (Nat.le_refl _) (fun nd hnd => Nat.lt_succ_of_le (maxGraphValueId_ge_node hnd))
      hInShapeLt (fun p hm => logicalToDims_pos (hEnvOk p hm))
      (by rw [hUnlLift]; exact hInTyped hInMatch) (fun _ _ _ hl => by cases hl)
      (coreQuantEnvTyped_nil _) (by rw [hUnlLift]; exact coreAliasEnvValid_nil _ _) hMat0Valid
      (fun _ _ => by rw [hUnlLift]) hNdExt hEvNodes
  rw [hUnlLift] at hPres0
  have hSynOkCore := extractCoreDagNodes_synOk hNdExt
  have hTrNormed : ∀ cn ∈ cNodes, TransposeOutNormed cEnvExtFinal cn := by
    cases hNeed : cdesc.needsInputNeNorm with
    | false =>
      have hFree : dagNormFreeAux [] (cOuts.map (·.id)) (cNodes ++ copyNodes) = true := by
        unfold MultiCoreDagDesc.needsInputNeNorm dagNeedsInputNeNorm at hNeed
        rw [hCdescNodes, hCdescOuts] at hNeed; exact Bool.not_eq_eq_eq_not.mp hNeed
      exact coreNodes_normed_of_dagNodesNormOk (fun cn hcn => (hSatCore cn hcn).1) hSynOkCore
        (dagNodesNormOk_of_dagNormFreeAux_append hFree) (fun _ h => h) (fun _ h => by cases h)
    | true =>
      have hEnvN := hEnvNeNormCond hNeed
      have hInNormed : ∀ v ∈ inpsL.map (·.id), EnvValNormed cEnvExtFinal v := fun v hv t ht => by
        obtain ⟨inp, hInpMem, rfl⟩ := List.mem_map.mp hv
        obtain ⟨idxI, hIdxLt, hEqInp⟩ := List.mem_iff_getElem.mp hInpMem
        have hluS := lookupLogicalShape_dagInputLogicalShapeEnv_of_nodup hShLen hInNodup idxI hIdxLt (hShLen ▸ hIdxLt)
        rw [hEqInp] at hluS
        obtain ⟨p, hp, hpid⟩ := lookupLogicalShape_mem_id hluS
        rw [hExtAgreeFinal inp.id (hpid ▸ hInShapeLt p hp), hPres0 inp.id _ _ hluS] at ht
        exact hEnvN inp.id t ht
      exact coreNodes_normed_of_dagNodesNormOk (fun cn hcn => (hSatCore cn hcn).1) hSynOkCore
        (dagNodesNormOk_of_dagNodesAllCovered hCov) (fun _ h => h) hInNormed
  have hOversizedN : ∀ rOut, rOut < maxGraphValueId g + 1 →
      isOversizedTransposeProducer cNodes rOut = true → EnvValNormed cEnvFinal rOut := by
    intro rOut hRLt hOv t ht
    unfold isOversizedTransposeProducer at hOv; rw [List.any_eq_true] at hOv
    rcases hOv with ⟨cn, hcnMem, hcnPred⟩
    cases cn with
    | transpose cIn trOut inD trOutD perm =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcnPred; rcases hcnPred with ⟨rfl, hOvTr⟩
      exact hTrNormed (.transpose cIn trOut inD trOutD perm) hcnMem
        (isOversizedTranspose_ne_id hOvTr) t (by rw [hExtAgreeFinal trOut hRLt]; exact ht)
    | _ => cases hcnPred
  obtain ⟨cEnvExtOut, _, hPresExtOut, hSatCopy, hOutsLen, hOutsValEq⟩ :=
    resolveCoreOutputs_satisfies hShapeLtF hTypedF hAliasF hOversizedN hSynthLe hExtAgreeFinal hOutsExt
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
  rcases extractMultiDagAne_valid hExtAne with ⟨_, _, _, _, hAInNd, _, _, hNodesV, hOutsAne⟩
  obtain ⟨xs, hSurfsEq, hDom0, hRel0, hNonNaNxs, hNeNormXs⟩ :=
    validateCoreToAne_multi_inputs_aux hCdescInps hCdescShs hShLen hShLog hInNodup
      (hInTyped hInMatch) hPres0Ext hAInNd hMatchIn
  obtain ⟨vEnvFinal, hEvDag, hShapesOut⟩ :=
    evalDagNodes_valid (initMultiDagEnv_shapesMatch_c2a adesc xs) hNodesV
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
  exact (tensorValToTensorLogical_dim_eq (hDims oi) cOutVal2 hOutLogA hOutLog2 ch r col).trans
    ((hPix2 ch r col).trans (by cases hYEq; rfl))

/-- Multi-output soundness theorem for the Option A `CoreOp` → `AneProgram` translation validator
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
            ∀ (ii : Fin (multiDagAneDesc aneProg hDag).inputs.size)
              (ch : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.c)
              (r : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.h)
              (col : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.w),
              isF16NaN (xs ii ch r col) = false) ∧
          (EnvNeNorm env →
            ∀ (ii : Fin (multiDagAneDesc aneProg hDag).inputs.size)
              (ch : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.c)
              (r : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.h)
              (col : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.w),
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

private theorem extractCoreDagNode_false_to_true
    {env : CoreShapeEnv} {cEnv : CoreConstEnv} {aEnv : CoreAliasEnv}
    {mat : CoreMatState} {nextSynthId : ValueId} {nd : IRNode CoreOp} {res}
    (h : extractCoreDagNode false env cEnv aEnv mat nextSynthId nd = some res) :
    extractCoreDagNode true env cEnv aEnv mat nextSynthId nd = some res := by
  cases nd with | mk _ op ins outs =>
  cases outs with | mk outsL =>
  cases outsL with | nil => exact h | cons p tl =>
  cases tl with | cons _ _ => exact h | nil =>
  cases p with | mk outId outTy =>
  cases op with
  | const p => cases p <;> exact h
  | dequantize _ => exact h
  | _ =>
    unfold extractCoreDagNode at h ⊢
    exact fp16_guard_transfer env cEnv mat outId outTy h

private theorem extractCoreDagNodes_false_to_true :
    ∀ {env : CoreShapeEnv} {cEnv : CoreConstEnv} {aEnv : CoreAliasEnv}
      {mat : CoreMatState} {nextSynthId : ValueId} {nds : List (IRNode CoreOp)} {res},
      extractCoreDagNodes false env cEnv aEnv mat nextSynthId nds = some res →
      extractCoreDagNodes true env cEnv aEnv mat nextSynthId nds = some res := by
  intro env cEnv aEnv mat nextSynthId nds
  induction nds generalizing env cEnv aEnv mat nextSynthId with
  | nil => intro _ h; exact h
  | cons nd rest ih =>
    intro _ h; dsimp only [extractCoreDagNodes] at h ⊢
    cases h1 : extractCoreDagNode false env cEnv aEnv mat nextSynthId nd with
    | none => rw [h1] at h; cases h
    | some s1 =>
      rcases s1 with ⟨c1, e1, ce1, ae1, m1, n1⟩
      rw [h1] at h; dsimp only at h; rw [extractCoreDagNode_false_to_true h1]; dsimp only
      cases h2 : extractCoreDagNodes false e1 ce1 ae1 m1 n1 rest with
      | none => rw [h2] at h; cases h
      | some _ => rw [h2] at h; rw [ih h2]; exact h

private theorem extractCoreDagNode_false_all4d
    {env env' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv} {aEnv aEnv' : CoreAliasEnv}
    {mat mat' : CoreMatState} {nextSynthId nextSynthId' : ValueId} {nd : IRNode CoreOp} {cNodes1 : List DagAneNode}
    (hAll : ∀ p ∈ env, p.2.1 = [1, p.2.2.c, p.2.2.h, p.2.2.w])
    (h : extractCoreDagNode false env cEnv aEnv mat nextSynthId nd =
      some (cNodes1, env', cEnv', aEnv', mat', nextSynthId')) :
    ∀ p ∈ env', p.2.1 = [1, p.2.2.c, p.2.2.h, p.2.2.w] := by
  rcases (extractCoreDagNode_synOk_and_env h).2 with rfl | ⟨_, _, _, hd, rfl⟩
  · exact hAll
  · simp only [Bool.false_eq_true, ↓reduceIte] at hd
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact (parseDims4D_props hd).1
    · exact hAll p hp'

private theorem extractCoreDagNodes_false_all4d :
    ∀ {env envFinal : CoreShapeEnv} {cEnv cEnvFinal : CoreConstEnv}
      {aEnv aEnvFinal : CoreAliasEnv} {mat matFinal : CoreMatState}
      {nextSynthId nextSynthIdFinal : ValueId} {nds : List (IRNode CoreOp)} {cNodes : List DagAneNode},
      (∀ p ∈ env, p.2.1 = [1, p.2.2.c, p.2.2.h, p.2.2.w]) →
      extractCoreDagNodes false env cEnv aEnv mat nextSynthId nds =
        some (cNodes, envFinal, cEnvFinal, aEnvFinal, matFinal, nextSynthIdFinal) →
      ∀ p ∈ envFinal, p.2.1 = [1, p.2.2.c, p.2.2.h, p.2.2.w] := by
  intro env envFinal cEnv cEnvFinal aEnv aEnvFinal mat matFinal nextSynthId nextSynthIdFinal nds
  induction nds generalizing env cEnv aEnv mat nextSynthId with
  | nil => intro _ hAll h; cases h; exact hAll
  | cons nd rest ih =>
    intro _ hAll h; dsimp only [extractCoreDagNodes] at h
    cases h1 : extractCoreDagNode false env cEnv aEnv mat nextSynthId nd with
    | none => rw [h1] at h; cases h
    | some s1 =>
      rcases s1 with ⟨_, e1, ce1, ae1, m1, n1⟩; rw [h1] at h; dsimp only at h
      cases h2 : extractCoreDagNodes false e1 ce1 ae1 m1 n1 rest with
      | none => rw [h2] at h; cases h
      | some s2 =>
        rcases s2 with ⟨_, _, _, _, _, _⟩; rw [h2] at h; cases h
        exact ih (extractCoreDagNode_false_all4d hAll h1) h2

private theorem extractCoreDag_destruct {g : SSAGraph CoreOp} {cdesc : CoreDagDesc}
    (h : extractCoreDag? g = some cdesc) :
    ∃ (outId : ValueId) (in0 : DagAneInput) (restInps : List DagAneInput)
      (cNodes copyNodes : List DagAneNode) (envFinal : CoreShapeEnv)
      (cEnvFinal : CoreConstEnv) (aliasFinal : CoreAliasEnv) (matFinal : CoreMatState)
      (nextSynthF nidF : ValueId) (outSpec : DagAneOutput),
      let inps := in0 :: restInps
      let inShapes := inps.map fun i => [1, i.dims.c, i.dims.h, i.dims.w]
      ¬((g.nodes.size < 1 || g.inputs.size < 1 || g.inputs.size > 3) = true) ∧
      g.outputs.toList = [outId] ∧
      extractDagInputs g.inputs.toList = some inps ∧
      extractCoreDagNodes false (dagInputLogicalShapeEnv inps inShapes) [] []
        { in0Id := in0.id, in0Dims := in0.dims } (maxGraphValueId g + 1) g.nodes.toList =
        some (cNodes, envFinal, cEnvFinal, aliasFinal, matFinal, nextSynthF) ∧
      (cNodes.isEmpty || !dagNodesAllCovered (inps.map (·.id)) cNodes) = false ∧
      resolveCoreOutputs (dagInputLogicalShapeEnv inps inShapes) envFinal aliasFinal cNodes nextSynthF [outId] =
        some (copyNodes, [outSpec], nidF) ∧
      dagNeedsInputNeNorm (cNodes ++ copyNodes) [outSpec.id] = false ∧
      cdesc = { inputs := inps.toArray, nodes := (cNodes ++ copyNodes).toArray,
                outId := outSpec.id, outDims := outSpec.dims } := by
  unfold extractCoreDag? at h
  have ⟨hsz, h⟩ := option_ite_none_some h
  cases hOuts : g.outputs.toList with | nil => rw [hOuts] at h; cases h | cons outId orest =>
  cases orest with | cons _ _ => rw [hOuts] at h; cases h | nil =>
  rw [hOuts] at h
  cases hIn : extractDagInputs g.inputs.toList with | none => rw [hIn] at h; cases h | some inps =>
  cases inps with | nil => rw [hIn] at h; cases h | cons in0 restInps =>
  rw [hIn] at h; dsimp only at h
  cases hNd : extractCoreDagNodes false
      (dagInputLogicalShapeEnv (in0 :: restInps) ((in0 :: restInps).map fun i => [1, i.dims.c, i.dims.h, i.dims.w]))
      [] [] { in0Id := in0.id, in0Dims := in0.dims } (maxGraphValueId g + 1) g.nodes.toList with
  | none => rw [hNd] at h; cases h
  | some sext =>
    rcases sext with ⟨cNodes, envFinal, cEnvFinal, aliasFinal, matFinal, nextSynthF⟩
    rw [hNd] at h; dsimp only at h
    have ⟨hCov, h⟩ := option_ite_none_some h
    cases hRes : resolveCoreOutputs
        (dagInputLogicalShapeEnv (in0 :: restInps) ((in0 :: restInps).map fun i => [1, i.dims.c, i.dims.h, i.dims.w]))
        envFinal aliasFinal cNodes nextSynthF [outId] with
    | none => rw [hRes] at h; cases h
    | some triple =>
      rcases triple with ⟨copyNodes, outs, nidF⟩; rw [hRes] at h
      cases outs with | nil => cases h | cons outSpec orest2 =>
      cases orest2 with | cons _ _ => cases h | nil =>
      dsimp only at h
      have ⟨hNotNeed, hEq⟩ := option_ite_none_some h
      exact ⟨outId, in0, restInps, cNodes, copyNodes, envFinal, cEnvFinal, aliasFinal, matFinal,
        nextSynthF, nidF, outSpec, by rw [hsz]; exact Bool.false_ne_true, rfl, rfl, hNd,
        hCov, hRes, hNotNeed, (Option.some.inj hEq).symm⟩

private theorem lookupLogicalShape_all4d {e : CoreShapeEnv} {v : ValueId} {l : List Nat} {d' : TensorDims}
    (hall : ∀ p ∈ e, p.2.1 = [1, p.2.2.c, p.2.2.h, p.2.2.w])
    (hl : lookupLogicalShape e v = some (l, d')) : l = [1, d'.c, d'.h, d'.w] := by
  induction e with
  | nil => cases hl
  | cons p _ ih =>
    dsimp only [lookupLogicalShape] at hl
    cases heq : (p.1 == v) with
    | true => rw [heq] at hl; cases hl; exact hall p (List.mem_cons_self ..)
    | false => rw [heq] at hl; exact ih (fun q hq => hall q (List.mem_cons_of_mem _ hq)) hl

theorem extractCoreDag_out_shape_4d {g : SSAGraph CoreOp} {cdesc : CoreDagDesc}
    {env : Env UInt16} {yCore : TensorVal UInt16}
    (hExt : extractCoreDag? g = some cdesc)
    (hEval : evalCoreFp16Outputs g env = some [yCore]) :
    yCore.shape = [1, cdesc.outDims.c, cdesc.outDims.h, cdesc.outDims.w] := by
  obtain ⟨outId, in0, restInps, cNodes, copyNodes, envFinal, cEnvFinal, aliasFinal, matFinal,
    nextSynthF, nidF, outSpec, _, hOuts, hIn, hNd, _, hRes, _, hDescEq⟩ := extractCoreDag_destruct hExt
  subst hDescEq
  let inpsL := in0 :: restInps
  let inShapes := inpsL.map fun i => [1, i.dims.c, i.dims.h, i.dims.w]
  obtain ⟨hInMatch, qEnvF, hEvNodes, hLuU⟩ := evalCoreFp16Outputs_destruct hEval
  rw [hOuts] at hLuU
  have hcOut : unliftFp16Env qEnvF outId = some yCore := by
    dsimp only [lookupAll] at hLuU
    cases h1 : unliftFp16Env qEnvF outId with
    | none => rw [h1] at hLuU; cases hLuU
    | some y => rw [h1] at hLuU; cases hLuU; rfl
  have ⟨_, _, _, _, hEnvOk, hRawMem, hInTyped⟩ :=
    extractDagInputsLogical_props (extractDagInputs_to_logical hIn)
  have hUnlLift : unliftFp16Env (liftFp16Env env) = env := unliftFp16Env_lift env
  have hInit4d : ∀ (xs : List DagAneInput),
      ∀ p ∈ dagInputLogicalShapeEnv xs (xs.map fun i => [1, i.dims.c, i.dims.h, i.dims.w]),
        p.2.1 = [1, p.2.2.c, p.2.2.h, p.2.2.w] := fun xs => by
    induction xs with
    | nil => intro _ hm; cases hm
    | cons _ _ ih => intro p hm; rcases List.mem_cons.mp hm with rfl | hm'; rfl; exact ih p hm'
  have hAll4dF := extractCoreDagNodes_false_all4d (hInit4d inpsL) hNd
  have hInShapeLt : ∀ p ∈ dagInputLogicalShapeEnv inpsL inShapes, p.1 < maxGraphValueId g + 1 := fun p hm => by
    obtain ⟨_, _, hraw⟩ := hRawMem p hm; exact Nat.lt_succ_of_le (maxGraphValueId_ge_input hraw)
  have hMat0Valid : CoreMatStateValid (maxGraphValueId g + 1) (maxGraphValueId g + 1)
      (dagInputLogicalShapeEnv inpsL inShapes) [] env { in0Id := in0.id, in0Dims := in0.dims } :=
    ⟨⟨[1, in0.dims.c, in0.dims.h, in0.dims.w],
      by dsimp only [inpsL, inShapes]; simp only [List.map_cons, dagInputLogicalShapeEnv, lookupLogicalShape, beq_self_eq_true, ↓reduceIte]⟩,
     (fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  obtain ⟨_, _, _, hTypedF, _⟩ := evalCoreNodes_quant_satisfies
    (Nat.le_refl _) (fun nd hnd => Nat.lt_succ_of_le (maxGraphValueId_ge_node hnd))
    hInShapeLt (fun p hm => logicalToDims_pos (hEnvOk p hm))
    (by rw [hUnlLift]; exact hInTyped hInMatch) (fun _ _ _ hl => by cases hl)
    (coreQuantEnvTyped_nil _) (by rw [hUnlLift]; exact coreAliasEnvValid_nil _ _) hMat0Valid
    (fun _ _ => by rw [hUnlLift]) hNd hEvNodes
  dsimp only [resolveCoreOutputs] at hRes
  cases hLu : lookupLogicalShape envFinal outId with | none => rw [hLu] at hRes; cases hRes | some entry =>
  rcases entry with ⟨outLog, d⟩; rw [hLu] at hRes
  have ⟨_, hRes⟩ := option_ite_none_some hRes
  have hdEq : outSpec.dims = d := by
    cases hb : isOversizedTransposeProducer cNodes (resolveAlias aliasFinal outId) <;>
      (rw [hb] at hRes; simp only [Bool.false_eq_true, ↓reduceIte] at hRes; cases hRes; rfl)
  obtain ⟨tF, htEnv, htSh, _⟩ := hTypedF outId outLog d hLu
  cases Option.some.inj (hcOut.symm.trans htEnv)
  rw [hdEq, htSh]; exact lookupLogicalShape_all4d hAll4dF hLu

theorem coreInputSurfacesLogicalList_4d :
    ∀ (inps : List DagAneInput) (env : Env UInt16),
      (∀ inp ∈ inps, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w) →
      coreInputSurfacesLogicalList inps (inps.map fun i => [1, i.dims.c, i.dims.h, i.dims.w]) env =
        coreInputSurfacesList inps env := by
  intro inps; induction inps with
  | nil => intro _ _; rfl
  | cons inp rest ih =>
    intro env hPos
    have h0 := hPos inp (List.mem_cons_self ..)
    have hRest := ih env (fun q hq => hPos q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, coreInputSurfacesLogicalList, coreInputSurfacesList, hRest]
    have h1 : coreInputSurfaceLogical? inp [1, inp.dims.c, inp.dims.h, inp.dims.w] env =
        coreInputSurface? inp env := by
      unfold coreInputSurfaceLogical? coreInputSurface?
      cases env inp.id with
      | none => rfl
      | some t =>
        dsimp only
        by_cases hsh : t.shape = [1, inp.dims.c, inp.dims.h, inp.dims.w]
        · simp only [hsh, logicalToDims_of_4D h0, ↓reduceDIte]; congr 1
        · simp only [hsh, ↓reduceDIte]
    rw [h1]

theorem extractCoreDag_inputs_pos {g : SSAGraph CoreOp} {cdesc : CoreDagDesc}
    (h : extractCoreDag? g = some cdesc) :
    ∀ inp ∈ cdesc.inputs.toList, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hIn, _, _, _, _, hDescEq⟩ := extractCoreDag_destruct h
  subst hDescEq; exact (extractDagInputs_props_c2a hIn).2.2.1

theorem extractCoreDag_to_multi {g : SSAGraph CoreOp} {cdesc : CoreDagDesc}
    (h : extractCoreDag? g = some cdesc) :
    extractMultiCoreDag? g = some {
      inputs := cdesc.inputs
      inputShapes := cdesc.inputs.map fun i => [1, i.dims.c, i.dims.h, i.dims.w]
      nodes := cdesc.nodes
      outputs := #[{ id := cdesc.outId, dims := cdesc.outDims }]
    } ∧
    ({ inputs := cdesc.inputs
       inputShapes := cdesc.inputs.map fun i => [1, i.dims.c, i.dims.h, i.dims.w]
       nodes := cdesc.nodes
       outputs := #[{ id := cdesc.outId, dims := cdesc.outDims }] } : MultiCoreDagDesc).needsInputNeNorm = false := by
  obtain ⟨outId, in0, restInps, cNodes, copyNodes, envFinal, cEnvFinal, aliasFinal, matFinal,
    nextSynthF, nidF, outSpec, hsz, hOuts, hIn, hNd, hCov, hRes, hNeedF, hDescEq⟩ := extractCoreDag_destruct h
  subst hDescEq
  have hOutSz1 : g.outputs.size = 1 := by rw [← Array.length_toList, hOuts]; rfl
  have hSzMulti : (g.nodes.size < 1 || g.inputs.size < 1 || g.inputs.size > 3 || g.outputs.size < 1) = false := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hsz
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨⟨⟨hsz.1.1, hsz.1.2⟩, hsz.2⟩, by rw [hOutSz1]; exact Nat.not_lt.mpr (Nat.le_refl 1)⟩
  unfold extractMultiCoreDag?
  simp only [hSzMulti, Bool.false_eq_true, ↓reduceIte, hOuts, extractDagInputs_to_logical hIn, List.map_cons]
  have hNdT := extractCoreDagNodes_false_to_true hNd
  rw [List.map_cons] at hNdT hRes hCov
  simp only [hNdT, hCov, Bool.false_eq_true, ↓reduceIte, hRes]
  refine ⟨congrArg some (by congr 1; exact Array.toList_inj.mp (by rw [List.toList_toArray, Array.toList_map, List.toList_toArray, List.map_cons])), ?_⟩
  exact hNeedF

private theorem extractMultiDagAne_to_single {ane : AneProgram} {adesc : MultiDagAneDesc}
    (h : extractMultiDagAne? ane = some adesc)
    (hNoDon : ane.donations.isEmpty = true)
    (hSz1 : adesc.outputs.size = 1)
    (hNoNorm : adesc.needsInputNeNorm = false) :
    extractDagAne? ane = some {
      inputs := adesc.inputs
      nodes := adesc.nodes
      outId := (adesc.outputs[0]'(hSz1.symm ▸ Nat.zero_lt_one)).id
      outDims := (adesc.outputs[0]'(hSz1.symm ▸ Nat.zero_lt_one)).dims
    } := by
  unfold extractMultiDagAne? at h; unfold extractDagAne?
  simp only [hNoDon, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have ⟨hsz, h⟩ := option_ite_none_some h
  have hSzSingle : (ane.graph.nodes.size < 1 || ane.graph.inputs.size < 1 || ane.graph.inputs.size > 3) = false :=
    (Bool.or_eq_false_iff.mp hsz).1
  simp only [hSzSingle, Bool.false_eq_true, ↓reduceIte]
  cases hi : extractDagInputs ane.graph.inputs.toList with | none => rw [hi] at h; cases h | some inps =>
  rw [hi] at h; dsimp only at h
  cases hn : extractDagNodes (dagInputShapeEnv inps) ane.graph.nodes.toList with | none => rw [hn] at h; cases h | some pair =>
  rcases pair with ⟨dNodes, envFinal⟩; rw [hn] at h; dsimp only at h
  cases ho : extractDagOutputs (dagInputShapeEnv inps) envFinal ane.graph.outputs.toList with | none => rw [ho] at h; cases h | some outs =>
  rw [ho] at h; cases h
  have hRawLen1 : ane.graph.outputs.toList.length = 1 :=
    (extractDagOutputs_ids ho).1.symm.trans (by rw [← List.size_toArray]; exact hSz1)
  cases hRaw : ane.graph.outputs.toList with
  | nil => rw [hRaw] at hRawLen1; cases hRawLen1
  | cons outId rest =>
    cases rest with | cons _ _ => rw [hRaw] at hRawLen1; cases hRawLen1 | nil =>
    rw [hRaw] at ho; dsimp only [extractDagOutputs] at ho
    have ⟨hNotIn0, ho⟩ := option_ite_none_some ho
    cases hLu : lookupShape envFinal outId with | none => rw [hLu] at ho; cases ho | some outDims =>
    rw [hLu] at ho; cases ho
    have hNeedF : dagNeedsInputNeNorm dNodes [outId] = false := hNoNorm
    simp only [hn, hNeedF, hNotIn0, hLu, Bool.false_eq_true, ↓reduceIte]
    rfl

private theorem surfaceOf_eq_cast {d1 d2 : TensorDims} (h : d1 = d2) (t : Tensor UInt16 d1) :
    surfaceOf d2 (h ▸ t) = surfaceOf d1 t := by cases h; rfl

private theorem sigma_mk_cast {d1 d2 : TensorDims} (h : d1 = d2) (t : Tensor UInt16 d1) :
    (⟨d2, h ▸ t⟩ : DagVal) = ⟨d1, t⟩ := by cases h; rfl

private theorem tensor_cast_apply {d1 d2 : TensorDims} (h : d1 = d2) (t : Tensor UInt16 d1)
    (ch : Fin d2.c) (r : Fin d2.h) (col : Fin d2.w) :
    (h ▸ t) ch r col = t ⟨ch.val, h ▸ ch.isLt⟩ ⟨r.val, h ▸ r.isLt⟩ ⟨col.val, h ▸ col.isLt⟩ := by cases h; rfl

private theorem coreDag_multi_bridge (g : SSAGraph CoreOp) (hCore : CoreDagGraph g) :
    ∃ (hMultiCore : MultiCoreDagGraph g) (h0Lt : 0 < (multiCoreDagOuts g hMultiCore).size),
      multiCoreDagDesc g hMultiCore = {
        inputs := (coreDagDesc g hCore).inputs
        inputShapes := (coreDagDesc g hCore).inputs.map fun i => [1, i.dims.c, i.dims.h, i.dims.w]
        nodes := (coreDagDesc g hCore).nodes
        outputs := #[{ id := (coreDagDesc g hCore).outId, dims := (coreDagDesc g hCore).outDims }]
      } ∧
      (multiCoreDagDesc g hMultiCore).needsInputNeNorm = false ∧
      (multiCoreDagOuts g hMultiCore)[0]'h0Lt =
        { id := (coreDagDesc g hCore).outId, dims := (coreDagDesc g hCore).outDims } ∧
      ∀ env, multiCoreInputSurfaces g hMultiCore env = coreInputSurfaces g hCore env := by
  have hExtCore : extractCoreDag? g = some (coreDagDesc g hCore) := (Option.some_get hCore).symm
  obtain ⟨hExtMultiCore, hNoNormCore⟩ := extractCoreDag_to_multi hExtCore
  have hMultiCore : MultiCoreDagGraph g := by unfold MultiCoreDagGraph; rw [hExtMultiCore]; rfl
  have hMultiCoreDesc : multiCoreDagDesc g hMultiCore = {
      inputs := (coreDagDesc g hCore).inputs
      inputShapes := (coreDagDesc g hCore).inputs.map fun i => [1, i.dims.c, i.dims.h, i.dims.w]
      nodes := (coreDagDesc g hCore).nodes
      outputs := #[{ id := (coreDagDesc g hCore).outId, dims := (coreDagDesc g hCore).outDims }]
    } := by unfold multiCoreDagDesc; simp only [hExtMultiCore, Option.get_some]
  have h0Lt : 0 < (multiCoreDagOuts g hMultiCore).size := by
    unfold multiCoreDagOuts; rw [hMultiCoreDesc]; exact Nat.zero_lt_one
  refine ⟨hMultiCore, h0Lt, hMultiCoreDesc, by rw [hMultiCoreDesc]; exact hNoNormCore,
    by simp only [multiCoreDagOuts, hMultiCoreDesc]; rfl, fun env => ?_⟩
  unfold multiCoreInputSurfaces coreInputSurfaces; rw [hMultiCoreDesc]; dsimp only
  rw [Array.toList_map, coreInputSurfacesLogicalList_4d _ env (extractCoreDag_inputs_pos hExtCore)]

/-- Reusable soundness theorem for the Option A `CoreOp` → `AneProgram` translation validator. -/
theorem validateCoreToAne_sound
    (g : SSAGraph CoreOp) (aneProg : AneProgram)
    (hCore : CoreDagGraph g)
    (hVal : validateCoreToAne g aneProg = .ok ())
    (hNoDon : aneProg.donations.isEmpty = true) :
    ∃ (hDag : DagAneProgram aneProg)
      (hDim : dagAneOutDims aneProg hDag = coreDagOutDims g hCore),
      ∀ (env : Env UInt16) (yCore : TensorVal UInt16),
        evalCoreFp16Outputs g env = some [yCore] →
        ∃ (xs : DagAneInputs aneProg hDag)
          (hsh : yCore.shape = [1, (coreDagOutDims g hCore).c, (coreDagOutDims g hCore).h, (coreDagOutDims g hCore).w]),
          coreInputSurfaces g hCore env = some (dagAneInputSurfaces aneProg hDag xs) ∧
          ∀ (ch : Fin (dagAneOutDims aneProg hDag).c)
            (r : Fin (dagAneOutDims aneProg hDag).h)
            (col : Fin (dagAneOutDims aneProg hDag).w),
            dagAneSem aneProg hDag xs ch r col =
              yCore.data ⟨flatIdx4D (coreDagOutDims g hCore) ch.val r.val col.val,
                hsh ▸ hDim ▸ flatIdx4D_lt (dagAneOutDims aneProg hDag) ch r col⟩ := by
  obtain ⟨hMultiCore, h0Lt, hMultiCoreDesc, hNoNormMC, hOutSpec0, hMC⟩ := coreDag_multi_bridge g hCore
  obtain ⟨hMultiDag, hOutSz, hDims, hNormImpl, hRun⟩ := validateCoreToAne_multi_sound g aneProg hMultiCore hVal
  have hNoNormMA : (multiDagAneDesc aneProg hMultiDag).needsInputNeNorm = false := by
    cases hb : (multiDagAneDesc aneProg hMultiDag).needsInputNeNorm
    · rfl
    · exact absurd (hNoNormMC.symm.trans (hNormImpl hb)) Bool.false_ne_true
  have hOutSz1 : (multiDagAneDesc aneProg hMultiDag).outputs.size = 1 := by
    simp only [hOutSz]; unfold multiCoreDagOuts; rw [hMultiCoreDesc]; rfl
  have hExtMultiAne : extractMultiDagAne? aneProg = some (multiDagAneDesc aneProg hMultiDag) :=
    (Option.some_get hMultiDag).symm
  have hExtSingleAne := extractMultiDagAne_to_single hExtMultiAne hNoDon hOutSz1 hNoNormMA
  have hDag : DagAneProgram aneProg := by unfold DagAneProgram; rw [hExtSingleAne]; rfl
  have hSingleAneDesc : dagAneDesc aneProg hDag = {
      inputs := (multiDagAneDesc aneProg hMultiDag).inputs
      nodes := (multiDagAneDesc aneProg hMultiDag).nodes
      outId := ((multiDagAneDesc aneProg hMultiDag).outputs[0]'(hOutSz1.symm ▸ Nat.zero_lt_one)).id
      outDims := ((multiDagAneDesc aneProg hMultiDag).outputs[0]'(hOutSz1.symm ▸ Nat.zero_lt_one)).dims
    } := by unfold dagAneDesc; simp only [hExtSingleAne, Option.get_some]
  have hDim : dagAneOutDims aneProg hDag = coreDagOutDims g hCore := by
    unfold dagAneOutDims coreDagOutDims; rw [hSingleAneDesc]
    have h0 := hDims ⟨0, h0Lt⟩; rw [Fin.getElem_fin, hOutSpec0] at h0; exact h0
  refine ⟨hDag, hDim, fun env yCore hEval => ?_⟩
  obtain ⟨xsM, _, hSurfs, _, _, hOutAll⟩ :=
    hRun env [yCore] (fun hT => absurd (hNoNormMC.symm.trans hT) Bool.false_ne_true) hEval
  have hInEq : (dagAneDesc aneProg hDag).inputs = (multiDagAneDesc aneProg hMultiDag).inputs := by rw [hSingleAneDesc]
  have hInSzEq := congrArg Array.size hInEq
  have hInElemEq : ∀ (j : Nat) (hj1 : j < (dagAneDesc aneProg hDag).inputs.size)
      (hj2 : j < (multiDagAneDesc aneProg hMultiDag).inputs.size),
      (multiDagAneDesc aneProg hMultiDag).inputs[j]'hj2 = (dagAneDesc aneProg hDag).inputs[j]'hj1 := fun j hj1 hj2 => by
    have hG := congrArg (fun l : List DagAneInput => l[j]?) (congrArg Array.toList hInEq.symm)
    simp only [Array.getElem?_toList, getElem?_pos, hj1, hj2, Option.some.injEq] at hG; exact hG
  let xs : DagAneInputs aneProg hDag := fun i =>
    (congrArg DagAneInput.dims (hInElemEq i.val i.isLt (hInSzEq ▸ i.isLt))) ▸ xsM ⟨i.val, hInSzEq ▸ i.isLt⟩
  have hSurfsEq : coreInputSurfaces g hCore env = some (dagAneInputSurfaces aneProg hDag xs) := by
    rw [← hMC env, hSurfs]; congr 1
    unfold dagAneInputSurfaces DagAneDesc.inputSurfaces MultiDagAneDesc.inputSurfaces
    apply Array.ext (by simp only [Array.size_ofFn, hInSzEq])
    intro j _ _; simp only [Array.getElem_ofFn, xs]; exact (surfaceOf_eq_cast _ _).symm
  obtain ⟨_, hElem0⟩ := hOutAll ⟨0, h0Lt⟩
  have hsh := extractCoreDag_out_shape_4d (Option.some_get hCore).symm hEval
  refine ⟨xs, hsh, hSurfsEq, fun ch r col => ?_⟩
  have hDimOut0 : (multiCoreDagOuts g hMultiCore)[(⟨0, h0Lt⟩ : Fin _)].dims = dagAneOutDims aneProg hDag := by
    rw [Fin.getElem_fin, hOutSpec0]; exact hDim.symm
  have hE := hElem0 ⟨ch.val, hDimOut0.symm ▸ ch.isLt⟩ ⟨r.val, hDimOut0.symm ▸ r.isLt⟩ ⟨col.val, hDimOut0.symm ▸ col.isLt⟩
  have hInitEq : initDagEnv (dagAneDesc aneProg hDag) xs =
      initMultiDagEnv (multiDagAneDesc aneProg hMultiDag) xsM := by
    unfold initDagEnv initMultiDagEnv
    exact List.ext_getElem (by simp only [List.length_ofFn, hInSzEq]) fun j _ _ => by
      simp only [List.getElem_ofFn, xs]
      exact Prod.ext (congrArg DagAneInput.id (hInElemEq j _ _)).symm (sigma_mk_cast _ _)
  have hNodesEq : (dagAneDesc aneProg hDag).nodes = (multiDagAneDesc aneProg hMultiDag).nodes := by rw [hSingleAneDesc]
  have hIdEq : (dagAneDesc aneProg hDag).outId = ((multiDagAneDesc aneProg hMultiDag).outputs[0]'(hOutSz1.symm ▸ Nat.zero_lt_one)).id := by rw [hSingleAneDesc]
  have hDEq : (dagAneDesc aneProg hDag).outDims = ((multiDagAneDesc aneProg hMultiDag).outputs[0]'(hOutSz1.symm ▸ Nat.zero_lt_one)).dims := by rw [hSingleAneDesc]
  have hSemEq : dagAneSem aneProg hDag xs ch r col =
      (multiDagAneDesc aneProg hMultiDag).eval (multiDagAneDesc_valid aneProg hMultiDag) xsM
        ⟨0, hOutSz.symm ▸ h0Lt⟩
        ⟨ch.val, hDEq ▸ ch.isLt⟩ ⟨r.val, hDEq ▸ r.isLt⟩ ⟨col.val, hDEq ▸ col.isLt⟩ := by
    unfold dagAneSem DagAneDesc.eval MultiDagAneDesc.eval
    obtain ⟨t1, hEv1⟩ := Option.isSome_iff_exists.mp
      ((dagAneDesc aneProg hDag).evalTensor_isSome (dagAneDesc_valid aneProg hDag) xs)
    have hEv2 : (multiDagAneDesc aneProg hMultiDag).evalTensor xsM ⟨0, hOutSz.symm ▸ h0Lt⟩ = some (hDEq ▸ t1) := by
      unfold DagAneDesc.evalTensor at hEv1; unfold MultiDagAneDesc.evalTensor
      rw [← hInitEq, ← hNodesEq]
      cases hRunN : evalDagNodes (initDagEnv (dagAneDesc aneProg hDag) xs) (dagAneDesc aneProg hDag).nodes.toList with
      | none => rw [hRunN] at hEv1; cases hEv1
      | some envF =>
        rw [hRunN] at hEv1; dsimp only [Fin.getElem_fin] at hEv1 ⊢; rw [← hIdEq]
        cases hLu : lookupDagVal envF (dagAneDesc aneProg hDag).outId with
        | none => rw [hLu] at hEv1; cases hEv1
        | some dv =>
          rcases dv with ⟨d, t⟩; rw [hLu] at hEv1; dsimp only at hEv1 ⊢
          by_cases hd1 : d = (dagAneDesc aneProg hDag).outDims
          · simp only [hd1, ↓reduceDIte] at hEv1; cases hEv1
            rw [dite_eq_left_of_eq_true (eq_true (hd1.trans hDEq))]
            have hCast : ∀ {d1 d2 d3 : TensorDims} (h1 : d1 = d2) (h2 : d2 = d3) (tv : Tensor UInt16 d1),
                (h1.trans h2) ▸ tv = h2 ▸ (h1 ▸ tv) := by intro _ _ _ h1 h2 tv; subst h1; subst h2; rfl
            exact congrArg some (hCast hd1 hDEq t)
          · simp only [hd1, ↓reduceDIte] at hEv1; cases hEv1
    have hGet1 : ((dagAneDesc aneProg hDag).evalTensor xs).get
        ((dagAneDesc aneProg hDag).evalTensor_isSome (dagAneDesc_valid aneProg hDag) xs) = t1 := by
      simp only [hEv1, Option.get_some]
    have hGet2 : ((multiDagAneDesc aneProg hMultiDag).evalTensor xsM ⟨0, hOutSz.symm ▸ h0Lt⟩).get
        ((multiDagAneDesc aneProg hMultiDag).evalTensor_isSome (multiDagAneDesc_valid aneProg hMultiDag)
          xsM ⟨0, hOutSz.symm ▸ h0Lt⟩) = hDEq ▸ t1 := by
      simp only [hEv2, Option.get_some]
    change (((dagAneDesc aneProg hDag).evalTensor xs).get _ ch r col) =
      (((multiDagAneDesc aneProg hMultiDag).evalTensor xsM ⟨0, hOutSz.symm ▸ h0Lt⟩).get _
        ⟨ch.val, hDEq ▸ ch.isLt⟩ ⟨r.val, hDEq ▸ r.isLt⟩ ⟨col.val, hDEq ▸ col.isLt⟩)
    rw [hGet1, hGet2, tensor_cast_apply hDEq t1]; rfl
  rw [hSemEq, hE]
  congr 1; apply Fin.ext; dsimp only [flatIdx4D, coreDagOutDims]
  rw [Fin.getElem_fin, hOutSpec0]

-- ============================================================================
-- 5. `lowerCoreToAne` Gate & End-to-End `S_e2e_core_to_hwx`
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
            ∀ (ii : Fin (multiDagAneDesc aneProg hDag).inputs.size)
              (ch : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.c)
              (r : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.h)
              (col : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.w),
              isF16NaN (xs ii ch r col) = false) ∧
          (EnvNeNorm env →
            ∀ (ii : Fin (multiDagAneDesc aneProg hDag).inputs.size)
              (ch : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.c)
              (r : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.h)
              (col : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.w),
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
    (_hDon : aneProg.donations.isEmpty = false)
    (env : Env UInt16) (yCore : TensorVal UInt16)
    (hev2 : evalCoreFp16Outputs g2 env = some [yCore]) :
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
  obtain ⟨hMultiCore, h0Lt, _, hNoNormMC, hOutSpec0, hMC⟩ := coreDag_multi_bridge g2 hCore
  obtain ⟨hMultiDag, hOutSz, hDims, hNormImpl, hLow⟩ := lowerCoreToAne_multi_sound g2 opts aneProg hMultiCore hLower
  obtain ⟨xs, _, hSurfs, _, _, hOutAll⟩ :=
    hLow env [yCore] (fun hT => absurd (hNoNormMC.symm.trans hT) Bool.false_ne_true) hev2
  have hExtMultiAne : extractMultiDagAne? aneProg = some (multiDagAneDesc aneProg hMultiDag) :=
    (Option.some_get hMultiDag).symm
  obtain ⟨yHwx, hRun, hHwxEq⟩ :=
    validateMultiDagHwx_sound aneProg cm.hwx cm.info true (multiDagAneDesc aneProg hMultiDag) hExtMultiAne
      (compileAneProgram_multi_dag_validated aneProg stripMode allowW aneOut cm hComp hTot) xs
      (fun hT => absurd (hNoNormMC.symm.trans (hNormImpl hT)) Bool.false_ne_true)
  rw [hMC env] at hSurfs
  obtain ⟨_, hElem0⟩ := hOutAll ⟨0, h0Lt⟩
  have hsh := extractCoreDag_out_shape_4d (Option.some_get hCore).symm hev2
  let oiA : Fin (multiDagAneDesc aneProg hMultiDag).outputs.size := ⟨0, hOutSz.symm ▸ h0Lt⟩
  have hDimOi : (multiDagAneDesc aneProg hMultiDag).outputs[oiA].dims = coreDagOutDims g2 hCore := by
    have h0 := hDims ⟨0, h0Lt⟩; rw [Fin.getElem_fin, hOutSpec0] at h0; exact h0
  have hDimMC0 : (multiCoreDagOuts g2 hMultiCore)[(⟨0, h0Lt⟩ : Fin _)].dims = coreDagOutDims g2 hCore := by
    rw [Fin.getElem_fin, hOutSpec0]; rfl
  refine ⟨(multiDagAneDesc aneProg hMultiDag).inputSurfaces xs, yHwx, hSurfs, hRun, hsh, fun ch r col => ?_⟩
  have h1 := hHwxEq oiA ⟨ch.val, hDimOi.symm ▸ ch.isLt⟩
    ⟨r.val, hDimOi.symm ▸ r.isLt⟩ ⟨col.val, hDimOi.symm ▸ col.isLt⟩
  rw [packedOutOffset_zero, elemAt_zero_eq_elem] at h1
  have h2 := hElem0 ⟨ch.val, hDimMC0.symm ▸ ch.isLt⟩
    ⟨r.val, hDimMC0.symm ▸ r.isLt⟩ ⟨col.val, hDimMC0.symm ▸ col.isLt⟩
  have hEvalEq : (multiDagAneDesc aneProg hMultiDag).eval (extractMultiDagAne_valid hExtMultiAne) xs oiA
      ⟨ch.val, hDimOi.symm ▸ ch.isLt⟩ ⟨r.val, hDimOi.symm ▸ r.isLt⟩
      ⟨col.val, hDimOi.symm ▸ col.isLt⟩ =
      yCore.data ⟨flatIdx4D (coreDagOutDims g2 hCore) ch.val r.val col.val,
        hsh ▸ flatIdx4D_lt (coreDagOutDims g2 hCore) ch r col⟩ := by
    refine h2.trans ?_; congr 1; apply Fin.ext; dsimp only [flatIdx4D, coreDagOutDims]
    rw [Fin.getElem_fin, hOutSpec0]
  rw [hEvalEq] at h1
  have hElemEq : elem (coreDagOutDims g2 hCore) yHwx ch r col =
      elem ((multiDagAneDesc aneProg hMultiDag).outputs[oiA].dims) yHwx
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
  have hev2 : evalCoreFp16Outputs g2 env = some [yCore] :=
    evalCoreFp16Outputs_viewSimplify (dce g0) (wellFormed_dce g0 hwf0) fuel env [yCore]
      (evalCoreFp16Outputs_dce g0 hwf0 env [yCore] hEval0)
  cases hDon : aneProg.donations.isEmpty with
  | true =>
    obtain ⟨hDag, hDim, hLow⟩ := lowerCoreToAne_sound g2 opts aneProg hCore hLower hDon
    obtain ⟨xs, hsh, hSurfs, hDagEq⟩ := hLow env yCore hev2
    obtain ⟨yHwx, hRun, hHwxEq⟩ := backend_dag_sound aneProg stripMode allowW aneOut cm hComp hTot hDag xs
    refine ⟨dagAneInputSurfaces aneProg hDag xs, yHwx, hSurfs, hRun, hsh, fun ch r col => ?_⟩
    have h1 := hHwxEq ⟨ch.val, hDim.symm ▸ ch.isLt⟩ ⟨r.val, hDim.symm ▸ r.isLt⟩ ⟨col.val, hDim.symm ▸ col.isLt⟩
    rw [hDagEq ⟨ch.val, hDim.symm ▸ ch.isLt⟩ ⟨r.val, hDim.symm ▸ r.isLt⟩ ⟨col.val, hDim.symm ▸ col.isLt⟩] at h1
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
        evalCoreFp16Outputs g0 env = some [yCore] →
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

end Vane.Proofs
