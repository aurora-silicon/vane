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
open Vane.Proofs.ProofHelpers (option_ite_some_none option_ite_none_some)

private theorem relMatchesCore_init_aux :
    ∀ {n : Nat} (fA fC : Fin n → DagAneInput)
      (xs : (i : Fin n) → Tensor UInt16 (fA i).dims)
      (cEnvFinal : Env UInt16),
      (List.ofFn fun i : Fin n => (fA i).id).Nodup →
      (∀ i : Fin n,
        ∃ (cVal : TensorVal UInt16) (hsh : logicalToDims? cVal.shape = some (fA i).dims),
          cEnvFinal (fC i).id = some cVal ∧
          ∀ ch r col, xs i ch r col = tensorValToTensorLogical (fA i).dims cVal hsh ch r col) →
      RelMatchesCore
        (List.ofFn fun i : Fin n => ((fA i).id, (fC i).id))
        (List.ofFn fun i : Fin n => ((fA i).id, (⟨(fA i).dims, xs i⟩ : DagVal)))
        cEnvFinal
  | 0, _, _, _, _, _, _ => by
    intro _ _ hRel; simp [List.ofFn, isRelated] at hRel
  | _ + 1, fA, fC, xs, cEnvFinal, hNd, hAll => by
    intro aVid cVid hRel d t hlv
    rw [List.ofFn_succ, List.nodup_cons] at hNd
    rw [isRelated_iff, List.ofFn_succ, List.mem_cons] at hRel
    rw [List.ofFn_succ, lookupDagVal] at hlv
    by_cases heq : (fA 0).id == aVid
    · have hAEq : aVid = (fA 0).id := (beq_iff_eq.mp heq).symm
      subst hAEq
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv
      cases hlv
      rcases hRel with hHead | hTail
      · injection hHead with _ hCEq; subst hCEq; exact hAll 0
      · rw [List.mem_ofFn] at hTail
        rcases hTail with ⟨j, hj⟩
        injection hj with hIdEq _
        exact absurd (List.mem_ofFn.mpr ⟨j, hIdEq⟩) hNd.1
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
      rcases hRel with hHead | hTail
      · injection hHead with hIdEq _; simp [hIdEq] at heq
      · exact relMatchesCore_init_aux (fun i => fA i.succ) (fun i => fC i.succ)
          (fun i => xs i.succ) cEnvFinal hNd.2 (fun i => hAll i.succ)
          aVid cVid (isRelated_iff.mpr hTail) d t hlv

private theorem coreInputSurfacesLogicalList_ofFn :
    ∀ {n : Nat} (fC : Fin n → DagAneInput) (fSh : Fin n → List Nat)
      (fS : Fin n → Machine.Surface UInt16) (env : Env UInt16),
      (∀ i : Fin n, coreInputSurfaceLogical? (fC i) (fSh i) env = some (fS i)) →
      coreInputSurfacesLogicalList (List.ofFn fC) (List.ofFn fSh) env = some (List.ofFn fS)
  | 0, _, _, _, _, _ => by simp [List.ofFn, coreInputSurfacesLogicalList]
  | _ + 1, fC, fSh, fS, env, hAll => by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, coreInputSurfacesLogicalList, hAll 0,
      coreInputSurfacesLogicalList_ofFn (fun i => fC i.succ) (fun i => fSh i.succ)
        (fun i => fS i.succ) env (fun i => hAll i.succ)]

private theorem beq_false_of_nodup_cons {inps : List DagAneInput} {inp : DagAneInput}
    (hNotMem : inp.id ∉ inps.map (·.id)) {k : Nat} (hk : k < inps.length) :
    (inp.id == inps[k].id) = false := by
  cases hb : (inp.id == inps[k].id)
  · rfl
  · exact absurd (beq_iff_eq.mp hb ▸ List.mem_map.mpr ⟨inps[k], List.getElem_mem hk, rfl⟩) hNotMem

private theorem lookupShape_dagInputShapeEnv_of_nodup :
    ∀ {inps : List DagAneInput}, (inps.map (·.id)).Nodup →
      ∀ (i : Nat) (hi : i < inps.length),
        lookupShape (dagInputShapeEnv inps) inps[i].id = some inps[i].dims
  | [], _, _, hi => by cases hi
  | inp :: rest, hnd, 0, _ => by simp [dagInputShapeEnv, lookupShape]
  | inp :: rest, hnd, k + 1, hi => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
    simp only [dagInputShapeEnv, lookupShape, List.getElem_cons_succ,
      beq_false_of_nodup_cons hnd.1 hk, Bool.false_eq_true, ↓reduceIte]
    exact lookupShape_dagInputShapeEnv_of_nodup hnd.2 k hk

private theorem lookupLogicalShape_dagInputLogicalShapeEnv_of_nodup :
    ∀ {inps : List DagAneInput} {shs : List (List Nat)},
      shs.length = inps.length →
      (inps.map (·.id)).Nodup →
      ∀ (i : Nat) (hi : i < inps.length) (hs : i < shs.length),
        lookupLogicalShape (dagInputLogicalShapeEnv inps shs) inps[i].id = some (shs[i], inps[i].dims)
  | [], [], _, _, _, hi, _ => by cases hi
  | [], _ :: _, hlen, _, _, _, _ | _ :: _, [], hlen, _, _, _, _ => by simp at hlen
  | inp :: restIn, sh :: restSh, _, _, 0, _, _ => by simp [dagInputLogicalShapeEnv, lookupLogicalShape]
  | inp :: restIn, sh :: restSh, hlen, hnd, k + 1, hi, hs => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hk : k < restIn.length := Nat.lt_of_succ_lt_succ hi
    simp only [dagInputLogicalShapeEnv, lookupLogicalShape, List.getElem_cons_succ,
      beq_false_of_nodup_cons hnd.1 hk, Bool.false_eq_true, ↓reduceIte]
    exact lookupLogicalShape_dagInputLogicalShapeEnv_of_nodup
      (Nat.succ.inj hlen) hnd.2 k hk (Nat.lt_of_succ_lt_succ hs)

private theorem checkOutputsRelated_props {rel : List (ValueId × ValueId)} :
    ∀ {oi : Nat} {as cs : List DagAneOutput},
      checkOutputsRelated rel oi as cs = .ok () →
      as.length = cs.length ∧
      ∀ (k : Nat) (hk1 : k < as.length) (hk2 : k < cs.length),
        isRelated rel as[k].id cs[k].id = true ∧ as[k].dims = cs[k].dims
  | _, [], [], _ => ⟨rfl, fun _ hk1 _ => by cases hk1⟩
  | _, [], _ :: _, h | _, _ :: _, [], h => by cases h
  | _, a :: as, c :: cs, h => by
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
        have ⟨hlen, hrest⟩ := checkOutputsRelated_props h
        refine ⟨by simp [hlen], fun k hk1 hk2 => ?_⟩
        cases k with
        | zero => exact ⟨hRel, tensorDims_eq_of_not_bne_c2a hNotDimNe⟩
        | succ k' => exact hrest k' (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)

private theorem lookupAll_props {α : Type} {env : Env α} :
    ∀ {vs : List ValueId} {vals : List (TensorVal α)},
      lookupAll env vs = some vals →
      vals.length = vs.length ∧
      ∀ (k : Nat) (hk1 : k < vals.length) (hk2 : k < vs.length),
        env vs[k] = some vals[k]
  | [], _, h => by cases h; exact ⟨rfl, fun _ hk1 _ => by cases hk1⟩
  | v :: vs, vals, h => by
    unfold lookupAll at h
    cases hv : env v <;> cases hr : lookupAll env vs <;> simp [hv, hr] at h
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
  | _, _, [], _, h => by cases h; exact ⟨rfl, fun _ hk1 _ => by cases hk1⟩
  | env0, envFinal, id :: rest, outs, h => by
    unfold extractDagOutputs at h
    split at h
    · cases h
    · cases ho : lookupShape envFinal id <;> cases hr : extractDagOutputs env0 envFinal rest <;>
        simp [ho, hr] at h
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
    | succ _ ih =>
      intro f g v d hl
      rw [List.ofFn_succ, dagInputShapeEnv, lookupShape] at hl
      rw [List.ofFn_succ, lookupDagVal]
      by_cases hEq : (f 0).id == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢; subst hl; exact ⟨g 0, rfl⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
        exact ih (fun i => f i.succ) (fun i => g i.succ) v d hl
  intro v d hl
  have hToList : desc.inputs.toList = List.ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) :=
    List.ext_getElem (by simp) (fun _ _ _ => by simp)
  rw [hToList] at hl
  exact hAux (fun i => desc.inputs[i]) xs v d hl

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
  have hInSz : adesc.inputs.size = cdesc.inputs.size := by simpa [Array.length_toList] using hInLen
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
    have hcLt : i.val < inps.length := by rw [← hCdescInps]; simp [← hInSz]
    have hsLt : i.val < shs.length := hShLen.symm ▸ hcLt
    have hInpEq : cdesc.inputs[i.val]'(hInSz ▸ i.isLt) = inps[i.val] := by
      rw [← Array.getElem_toList]; simp [hCdescInps]
    have hShEq : cdesc.inputShapes[i.val]'(hInShSz ▸ i.isLt) = shs[i.val] := by
      rw [← Array.getElem_toList]; simp [hCdescShs]
    have hluS := lookupLogicalShape_dagInputLogicalShapeEnv_of_nodup hShLen hInNodup i.val hcLt hsLt
    obtain ⟨cVal, hcEnv, hcSh, hcLog⟩ := hInTyped _ _ _ hluS
    have hDimEqI : inps[i.val].dims = adesc.inputs[i].dims := by
      rw [← hInpEq]; exact (hInDims i.val (by simp) (by simp [← hInSz])).symm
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
    hm0Zip.trans (List.ext_getElem (by simp [hInSz]) fun _ _ _ => by simp)
  have hRel0 : RelMatchesCore rel0 (initMultiDagEnv adesc xs0) cEnvFinal := by
    rw [hrel0OfFn]; unfold initMultiDagEnv
    have hAInNdOfFn : (List.ofFn fun i : Fin adesc.inputs.size => adesc.inputs[i].id).Nodup :=
      (List.ext_getElem (by simp) fun _ _ _ => by simp :
        (List.ofFn fun i : Fin adesc.inputs.size => adesc.inputs[i].id) = adesc.inputs.toList.map (·.id)) ▸ hAInNd
    exact relMatchesCore_init_aux (fun i => adesc.inputs[i]) (fun i => cdesc.inputs[i.val]'(hInSz ▸ i.isLt))
      xs0 cEnvFinal hAInNdOfFn fun i => by
        obtain ⟨cVal, hsh, _, hFinal, hxsEq, _⟩ := hEachIn i
        exact ⟨cVal, hsh, hFinal, fun _ _ _ => by rw [hxsEq]⟩
  have hDom0 : RelDomainIn (dagInputShapeEnv adesc.inputs.toList) rel0 := by
    rw [hrel0OfFn]; intro p hp; rw [List.mem_ofFn] at hp; rcases hp with ⟨i, rfl⟩
    have hlu := lookupShape_dagInputShapeEnv_of_nodup hAInNd i.val (by simp)
    simp only [Array.getElem_toList] at hlu; simp [hlu]
  have hSurfsEq : (coreInputSurfacesLogicalList cdesc.inputs.toList cdesc.inputShapes.toList env).map List.toArray =
      some (adesc.inputSurfaces xs0) := by
    have hListEq : cdesc.inputs.toList = List.ofFn fun i : Fin adesc.inputs.size => cdesc.inputs[i.val]'(hInSz ▸ i.isLt) :=
      List.ext_getElem (by simp [hInSz]) fun _ _ _ => by simp
    have hShListEq : cdesc.inputShapes.toList = List.ofFn fun i : Fin adesc.inputs.size => cdesc.inputShapes[i.val]'(hInShSz ▸ i.isLt) :=
      List.ext_getElem (by simp [hShSz, hInSz]) fun _ _ _ => by simp
    rw [hListEq, hShListEq, coreInputSurfacesLogicalList_ofFn _ _ _ env fun i => by
      obtain ⟨_, _, _, _, _, hSurf⟩ := hEachIn i; exact hSurf]
    simp only [Option.map_some, Option.some.injEq, MultiDagAneDesc.inputSurfaces]
    apply Array.ext <;> simp
  refine ⟨xs0, hSurfsEq, hDom0, hRel0,
    fun hNonNaN ii _ _ _ => by obtain ⟨cVal, _, hcEnv, _, hxsEq, _⟩ := hEachIn ii; rw [hxsEq]; exact hNonNaN _ cVal hcEnv _,
    fun hNeNorm ii _ _ _ => by obtain ⟨cVal, _, hcEnv, _, hxsEq, _⟩ := hEachIn ii; rw [hxsEq]; exact hNeNorm _ cVal hcEnv _⟩

private theorem buildMatmulSliceNodes_synOk (curA curB : ValueId) (heads totalM k n : Nat) (scaleBits : UInt16) :
    ∀ (si rem : Nat) (nextId : ValueId),
      let res := buildMatmulSliceNodes curA curB heads totalM k n scaleBits si rem nextId
      (∀ cn ∈ res.1, ∃ a b o h m kk nn m0 tm sc, cn = .neMatmul a b o h m kk nn m0 tm sc) ∧
      (∀ v ∈ res.2.1, ∃ a b h m kk nn m0 tm sc, DagAneNode.neMatmul a b v h m kk nn m0 tm sc ∈ res.1)
  | _, 0, _ => ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | si, rem + 1, nextId => by
    have ⟨hRestNodes, hRestIds⟩ := buildMatmulSliceNodes_synOk curA curB heads totalM k n scaleBits (si + 1) rem (nextId + 1)
    unfold buildMatmulSliceNodes; dsimp only
    refine ⟨fun cn hcn => ?_, fun v hv => ?_⟩
    · rcases List.mem_cons.mp hcn with rfl | hrest
      · exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
      · exact hRestNodes cn hrest
    · rcases List.mem_cons.mp hv with rfl | hrest
      · exact ⟨_, _, _, _, _, _, _, _, _, List.mem_cons_self ..⟩
      · obtain ⟨a, b, h, m, kk, nn, m0, tm, sc, hm⟩ := hRestIds v hrest
        exact ⟨a, b, h, m, kk, nn, m0, tm, sc, List.mem_cons_of_mem _ hm⟩

private def CoreNodeSynOk (allNodes : List DagAneNode) : DagAneNode → Prop
  | .unary _ _ _ op => op.Valid
  | .neConv _ _ _ _ _ _ _ _ _ _ _ _ _ act _ _ _ => act.Valid
  | .neConvQuant _ _ _ _ _ _ _ _ _ _ act => act.Valid
  | .matmulJoin inIds _ _ _ _ _ =>
    ∀ v ∈ inIds, ∃ a b h m k n m0 tm sc, DagAneNode.neMatmul a b v h m k n m0 tm sc ∈ allNodes
  | _ => True

private theorem coreNodeSynOk_mono {l1 l2 : List DagAneNode} (hSub : ∀ x ∈ l1, x ∈ l2)
    {cn : DagAneNode} (h : CoreNodeSynOk l1 cn) : CoreNodeSynOk l2 cn := by
  cases cn with
  | matmulJoin _ _ _ _ _ _ =>
    intro v hv; obtain ⟨a, b, hh, m, k, n, m0, tm, sc, hm⟩ := h v hv
    exact ⟨a, b, hh, m, k, n, m0, tm, sc, hSub _ hm⟩
  | _ => exact h

private theorem buildMaterializeConstDagNodes_synOk (ancVid : ValueId) (cDims : TensorDims)
    (words : Array UInt16) (nextSynthId : ValueId) (allNodes : List DagAneNode) :
    ∀ cn ∈ (buildMaterializeConstDagNodes ancVid cDims words nextSynthId).1, CoreNodeSynOk allNodes cn := by
  intro cn hcn
  unfold buildMaterializeConstDagNodes at hcn; dsimp only at hcn
  split at hcn
  · simp only [List.mem_singleton] at hcn; subst hcn; trivial
  · split at hcn
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcn
      rcases hcn with rfl | rfl <;> trivial
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcn
      rcases hcn with (((rfl | h1) | rfl) | h2)
      · trivial
      · split at h1 <;> simp at h1; subst h1; trivial
      · trivial
      · split at h2 <;> simp at h2; subst h2; trivial

private theorem buildWideConstChunks_synOk (ancVid : ValueId) (cDims : TensorDims) (words : Array UInt16) :
    ∀ (ci rem : Nat) (nextId : ValueId) (allNodes : List DagAneNode),
      ∀ cn ∈ (buildWideConstChunks ancVid cDims words ci rem nextId).1, CoreNodeSynOk allNodes cn
  | _, 0, _, _, _, h => by cases h
  | ci, rem + 1, nextId, allNodes, cn, h => by
    unfold buildWideConstChunks at h; dsimp only at h
    rcases List.mem_append.mp h with h1 | h2
    · exact buildMaterializeConstDagNodes_synOk _ _ _ _ allNodes cn h1
    · exact buildWideConstChunks_synOk ancVid cDims words (ci + 1) rem _ allNodes cn h2

private theorem buildMaterializeConst4DDagNodes_synOk (ancVid : ValueId) (cDims : TensorDims)
    (words : Array UInt16) (nextSynthId : ValueId) (allNodes : List DagAneNode) :
    ∀ cn ∈ (buildMaterializeConst4DDagNodes ancVid cDims words nextSynthId).1, CoreNodeSynOk allNodes cn := by
  intro cn hcn
  unfold buildMaterializeConst4DDagNodes at hcn
  split at hcn
  · exact buildMaterializeConstDagNodes_synOk _ _ _ _ allNodes cn hcn
  · rcases List.mem_append.mp hcn with hW | hCat
    · exact buildWideConstChunks_synOk _ _ _ _ _ _ allNodes cn hW
    · simp only [List.mem_singleton] at hCat; subst hCat; trivial

private theorem extractCoreConstBinary_synOk
    {bop : ElemBinaryOp} {outId xId cId : ValueId} {outLog xLog : List Nat} {outDims xDims : TensorDims}
    {cSh : List Nat} {cWords : Array UInt16} {constOnLeft : Bool}
    {mat mat' : CoreMatState} {nextSynthId nextSynthId' : ValueId} {nds : List DagAneNode}
    (h : extractCoreConstBinary? bop outId outLog outDims xId xLog xDims cId cSh cWords constOnLeft mat nextSynthId =
      some (nds, mat', nextSynthId')) :
    ∀ cn ∈ nds, CoreNodeSynOk nds cn := by
  unfold extractCoreConstBinary? at h
  by_cases hLenBad : (max xLog.length cSh.length != outLog.length) = true
  · rw [ite_eq_left_of_eq_true (h := eq_true hLenBad)] at h; cases h
  rw [ite_eq_right_of_eq_false (h := eq_false hLenBad)] at h
  by_cases hXBad : (!(xDims == { c := 1, h := 1, w := 1 } || xLog.length == outLog.length)) = true
  · rw [ite_eq_left_of_eq_true (h := eq_true hXBad)] at h; cases h
  rw [ite_eq_right_of_eq_false (h := eq_false hXBad)] at h
  cases hax : alignToLogical? xLog outLog with
  | none => simp [hax] at h
  | some xAlDims =>
    cases hac : alignToLogical? cSh outLog with
    | none => simp [hax, hac] at h
    | some cDims =>
      simp only [hax, hac] at h
      by_cases hXAl : (xAlDims != xDims) = true
      · rw [ite_eq_left_of_eq_true (h := eq_true hXAl)] at h; cases h
      rw [ite_eq_right_of_eq_false (h := eq_false hXAl)] at h
      by_cases hBad : (cWords.size != cDims.c * (cDims.h * cDims.w) ||
          !bcastCompatible (if constOnLeft then cDims else xDims) (if constOnLeft then xDims else cDims) outDims) = true
      · rw [ite_eq_left_of_eq_true (h := eq_true hBad)] at h; cases h
      rw [ite_eq_right_of_eq_false (h := eq_false hBad)] at h
      cases hu : (if (outDims == xDims && (bop == .add || bop == .sub || bop == .mul || bop == .div)) = true then
          uniformFiniteF16? cWords else none) with
      | some scBits =>
        simp only [hu] at h
        cases bop with
        | add | mul =>
          dsimp only at h
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
            intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn; rfl
          · cases h
        | sub =>
          dsimp only at h
          cases constOnLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;>
            (split at h
             · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
               intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn; rfl
             · cases h)
        | div =>
          dsimp only at h
          cases hInv : extractNeActOp? (.lut .inverse) with
          | none => simp [hInv] at h
          | some invAct =>
            simp only [hInv] at h
            cases constOnLeft <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            · split at h
              · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn; rfl
              · cases h
            · split at h
              · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                intro cn hcn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcn
                rcases hcn with rfl | rfl; exact extractNeActOp?_valid hInv; rfl
              · cases h
        | max | min => dsimp only at h; cases h
      | none =>
        simp only [hu] at h
        by_cases hRt : (!q15BiasRoundtripOk cWords) = true
        · rw [ite_eq_left_of_eq_true (h := eq_true hRt)] at h; cases h
        rw [ite_eq_right_of_eq_false (h := eq_false hRt)] at h
        have hMatOk : ∀ (allN : List DagAneNode) cn,
            cn ∈ (match lookupMatConst mat.matCache cId cDims with
              | some existingVid => ([], existingVid, mat, nextSynthId)
              | none =>
                let (ancNodes, ancVid, ancOpt, nid0) :=
                  match mat.anchor? with
                  | some av => ([], av, some av, nextSynthId)
                  | none => ([DagAneNode.constAnchor mat.in0Id nextSynthId mat.in0Dims],
                      nextSynthId, some nextSynthId, nextSynthId + 1)
                let (chunkNodes, mv, nidC) := buildMaterializeConst4DDagNodes ancVid cDims cWords nid0
                (ancNodes ++ chunkNodes, mv,
                 { mat with anchor? := ancOpt, matCache := (cId, cDims, mv) :: mat.matCache }, nidC)).1 →
            CoreNodeSynOk allN cn := by
          intro allN cn hcn
          cases hlm : lookupMatConst mat.matCache cId cDims with
          | some _ => simp [hlm] at hcn
          | none =>
            simp only [hlm] at hcn
            cases hAnc : mat.anchor? with
            | some av =>
              simp only [hAnc, List.nil_append] at hcn
              exact buildMaterializeConst4DDagNodes_synOk av cDims cWords nextSynthId allN cn hcn
            | none =>
              simp only [hAnc, List.singleton_append] at hcn
              rcases List.mem_cons.mp hcn with rfl | hcm
              · trivial
              · exact buildMaterializeConst4DDagNodes_synOk nextSynthId cDims cWords (nextSynthId + 1) allN cn hcm
        cases hbin : coreBinaryToPeBinOp? bop with
        | some peBin =>
          simp only [hbin, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
          intro cn hcn; rcases List.mem_append.mp hcn with hm | hb
          · exact hMatOk _ cn hm
          · simp only [List.mem_singleton] at hb; subst hb; trivial
        | none =>
          simp only [hbin] at h
          cases hInv : extractNeActOp? (.lut .inverse) with
          | none => simp [hInv] at h
          | some invAct =>
            simp only [hInv, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
            intro cn hcn; rcases List.mem_append.mp hcn with hm | hb
            · exact hMatOk _ cn hm
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
              rcases hb with rfl | rfl
              · exact extractNeActOp?_valid hInv
              · trivial

private theorem buildCoreMatmulDagNodes_synOk
    (aId bId outId : ValueId) (aDims bDims outDims : TensorDims)
    (is4D trA trB : Bool) (heads m k n : Nat) (scaleBits : UInt16) (nextSynthId : ValueId) :
    ∀ cn ∈ (buildCoreMatmulDagNodes aId bId outId aDims bDims outDims is4D trA trB heads m k n scaleBits nextSynthId).1,
      CoreNodeSynOk (buildCoreMatmulDagNodes aId bId outId aDims bDims outDims is4D trA trB heads m k n scaleBits nextSynthId).1 cn := by
  intro cn hcn
  unfold buildCoreMatmulDagNodes at hcn ⊢; dsimp only at hcn ⊢
  simp only [List.mem_append] at hcn
  rcases hcn with (((((h1 | h2) | h3) | h4) | h5) | h6)
  · by_cases hb : (is4D && (if trA then k else m) != 1) = true <;>
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, List.not_mem_nil] at h1
    subst h1; trivial
  · by_cases hb : (is4D && (if trB then n else k) != 1) = true <;>
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, List.not_mem_nil] at h2
    subst h2; trivial
  · cases trA <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton, List.not_mem_nil] at h3
    subst h3; trivial
  · cases trB <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton, List.not_mem_nil] at h4
    subst h4; trivial
  · by_cases hm16 : m ≤ 16
    · simp only [hm16, ↓reduceIte, List.mem_singleton] at h5; subst h5; trivial
    · simp only [hm16, ↓reduceIte, List.mem_append, List.mem_singleton] at h5
      rcases h5 with hSl | rfl
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ :=
          (buildMatmulSliceNodes_synOk _ _ heads m k n scaleBits 0 (Vane.Tiling.ceilDiv m 16) _).1 cn hSl
        trivial
      · intro v hv
        obtain ⟨a, b, hh, mm, kk, nn, m0, tm, sc, hmem⟩ :=
          (buildMatmulSliceNodes_synOk _ _ heads m k n scaleBits 0 (Vane.Tiling.ceilDiv m 16) _).2 v hv
        exact ⟨a, b, hh, mm, kk, nn, m0, tm, sc, by
          simp only [List.mem_append, hm16, ↓reduceIte]; exact Or.inl (Or.inr (Or.inl hmem))⟩
  · by_cases hb : (is4D && m != 1) = true <;>
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, List.not_mem_nil] at h6
    subst h6; trivial

private theorem opt_ite_prop_none_some {p : Prop} [Decidable p] {α : Type} {a : Option α} {y : α}
    (h : (if p then none else a) = some y) : ¬ p ∧ a = some y := by
  by_cases hp : p <;> simp only [hp, ↓reduceIte] at h
  · cases h
  · exact ⟨hp, h⟩

private theorem opt_ite_prop_some_none {p : Prop} [Decidable p] {α : Type} {a : Option α} {y : α}
    (h : (if p then a else none) = some y) : p ∧ a = some y := by
  by_cases hp : p <;> simp only [hp, ↓reduceIte] at h
  · exact ⟨hp, h⟩
  · cases h

private theorem opt_ite_branch {α : Type} {c : Bool} {a b : Option α} {r : α} {P : Prop}
    (h : (if c = true then a else b) = some r)
    (ha : a = some r → P) (hb : b = some r → P) : P := by
  cases c with
  | true => exact ha h
  | false => exact hb h

private theorem extractCoreDagNode_synOk_and_env
    {allowLogical : Bool} {env env' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState}
    {nextSynthId nextSynthId' : ValueId} {nd : IRNode CoreOp} {cNodes1 : List DagAneNode}
    (h : extractCoreDagNode allowLogical env cEnv aEnv mat nextSynthId nd =
      some (cNodes1, env', cEnv', aEnv', mat', nextSynthId')) :
    (∀ cn ∈ cNodes1, CoreNodeSynOk cNodes1 cn) ∧
    (env' = env ∨ ∃ (outId : ValueId) (outTy : TensorType) (outDims : TensorDims),
      (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) = some outDims ∧
      env' = (outId, outTy.shape.toList, outDims) :: env) := by
  unfold extractCoreDagNode at h
  generalize nd.outputs.toList = outs at h
  rcases outs with _ | ⟨⟨outId, outTy⟩, _ | _⟩
  · cases h
  · dsimp only at h
    have ⟨_, h⟩ := option_ite_none_some h
    have hConst : ∀ {ce' ae' m' n'},
        some ([], env, ce', ae', m', n') =
          some (cNodes1, env', cEnv', aEnv', mat', nextSynthId') →
        (∀ cn ∈ cNodes1, CoreNodeSynOk cNodes1 cn) ∧
        (env' = env ∨ ∃ (outId : ValueId) (outTy : TensorType) (outDims : TensorDims),
          (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) = some outDims ∧
          env' = (outId, outTy.shape.toList, outDims) :: env) := fun hEq => by
      simp only [Option.some.injEq, Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, _⟩
      exact ⟨fun _ hm => (by cases hm), Or.inl rfl⟩
    split at h
    · rename_i q _
      have ⟨_, h⟩ := option_ite_none_some h
      generalize outTy.shape.toList = sh at h
      rcases sh with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩
      all_goals try cases h
      dsimp only at h
      generalize extractQuantConvWeights? q _ _ _ = w? at h
      cases w? with | none => cases h | some _ => exact hConst h
    · have ⟨_, h⟩ := option_ite_none_some h
      generalize constPayloadToF16Words? _ _ _ = w? at h
      cases w? with | none => cases h | some _ => exact hConst h
    · have ⟨_, h⟩ := option_ite_none_some h
      generalize nd.inputs.toList = ins at h
      rcases ins with _ | ⟨qId, _ | _⟩
      · cases h
      · dsimp only at h
        generalize lookupCoreQuant mat.qEnv qId = q? at h
        rcases q? with _ | ⟨_ | _, _, _⟩
        · cases h
        · exact hConst (option_ite_some_none h).2
        · cases h
      · cases h
    · have ⟨_, h⟩ := option_ite_none_some h
      generalize hd : (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) = outDims? at h
      cases outDims? with
      | none => cases h
      | some outDims =>
        dsimp only at h
        have hDone : ∀ {ns : List DagAneNode} {ce' ae' m' n'},
            some (ns, (outId, outTy.shape.toList, outDims) :: env, ce', ae', m', n') =
              some (cNodes1, env', cEnv', aEnv', mat', nextSynthId') →
            (∀ cn ∈ ns, CoreNodeSynOk ns cn) →
            (∀ cn ∈ cNodes1, CoreNodeSynOk cNodes1 cn) ∧
            (env' = env ∨ ∃ (outId : ValueId) (outTy : TensorType) (outDims : TensorDims),
              (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) = some outDims ∧
              env' = (outId, outTy.shape.toList, outDims) :: env) := fun hEq hOk => by
          simp only [Option.some.injEq, Prod.mk.injEq] at hEq
          rcases hEq with ⟨rfl, rfl, _⟩
          exact ⟨hOk, Or.inr ⟨outId, outTy, outDims, hd, rfl⟩⟩
        have hNil : ∀ {ce' ae' m' n'},
            some ([], (outId, outTy.shape.toList, outDims) :: env, ce', ae', m', n') =
              some (cNodes1, env', cEnv', aEnv', mat', nextSynthId') → _ :=
          fun hEq => hDone hEq (fun _ hm => (by cases hm))
        have hOne : ∀ {cn0 : DagAneNode} {ce' ae' m' n'},
            some ([cn0], (outId, outTy.shape.toList, outDims) :: env, ce', ae', m', n') =
              some (cNodes1, env', cEnv', aEnv', mat', nextSynthId') →
            CoreNodeSynOk [cn0] cn0 → _ :=
          fun hEq hOk => hDone hEq (fun _ hcn => List.mem_singleton.mp hcn ▸ hOk)
        have hTwo : ∀ {a b : DagAneNode} {ce' ae' m' n'},
            some ([a, b], (outId, outTy.shape.toList, outDims) :: env, ce', ae', m', n') =
              some (cNodes1, env', cEnv', aEnv', mat', nextSynthId') →
            CoreNodeSynOk [a, b] a → CoreNodeSynOk [a, b] b → _ := fun hEq ha hb =>
          hDone hEq (fun _ hcn => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hcn
            rcases hcn with rfl | rfl; exact ha; exact hb)
        have hThree : ∀ {a b c : DagAneNode} {ce' ae' m' n'},
            some ([a, b, c], (outId, outTy.shape.toList, outDims) :: env, ce', ae', m', n') =
              some (cNodes1, env', cEnv', aEnv', mat', nextSynthId') →
            CoreNodeSynOk [a, b, c] a → CoreNodeSynOk [a, b, c] b → CoreNodeSynOk [a, b, c] c → _ :=
          fun hEq ha hb hc => hDone hEq (fun _ hcn => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hcn
            rcases hcn with rfl | rfl | rfl; exact ha; exact hb; exact hc)
        have hFour : ∀ {a b c d : DagAneNode} {ce' ae' m' n'},
            some ([a, b, c, d], (outId, outTy.shape.toList, outDims) :: env, ce', ae', m', n') =
              some (cNodes1, env', cEnv', aEnv', mat', nextSynthId') →
            CoreNodeSynOk [a, b, c, d] a → CoreNodeSynOk [a, b, c, d] b →
            CoreNodeSynOk [a, b, c, d] c → CoreNodeSynOk [a, b, c, d] d → _ :=
          fun hEq ha hb hc hd4 => hDone hEq (fun _ hcn => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hcn
            rcases hcn with rfl | rfl | rfl | rfl; exact ha; exact hb; exact hc; exact hd4)
        generalize nd.op = ndOp at h
        cases ndOp with
        | const _ | dequantize _ => dsimp only at h; cases h
        | elemUnary uop =>
          dsimp only at h; generalize nd.inputs.toList = ins at h; rcases ins with _ | ⟨inId, _ | _⟩
          all_goals try cases h
          dsimp only at h; generalize lookupLogicalShape env inId = lu? at h; rcases lu? with _ | ⟨inLog, inDims⟩
          · cases h
          · dsimp only at h; have ⟨_, h⟩ := option_ite_none_some h
            cases hdu : coreUnaryToDagOp? uop with
            | some dagOp => simp only [hdu] at h; exact hOne h (coreUnaryToDagOp?_valid hdu)
            | none =>
              simp only [hdu] at h
              cases uop with
              | log =>
                cases hLog2 : extractNeActOp? (.lut .log2) with
                | none => simp only [hLog2] at h; cases h
                | some _ => simp only [hLog2] at h; exact hTwo h (extractNeActOp?_valid hLog2) rfl
              | softplus =>
                cases hExp : extractNeActOp? (.lut .exp) with
                | none => simp only [hExp] at h; cases h
                | some _ =>
                  cases hLog2 : extractNeActOp? (.lut .log2) with
                  | none => simp only [hExp, hLog2] at h; cases h
                  | some _ =>
                    simp only [hExp, hLog2] at h
                    exact hFour h (extractNeActOp?_valid hExp) rfl (extractNeActOp?_valid hLog2) rfl
              | _ => cases h
        | elemBinary bop =>
          dsimp only at h; generalize nd.inputs.toList = ins at h; rcases ins with _ | ⟨xId, _ | ⟨zId, _ | _⟩⟩
          all_goals try cases h
          dsimp only at h
          generalize lookupLogicalShape env xId = lx? at h; generalize lookupLogicalShape env zId = lz? at h
          rcases lx? with _ | ⟨xLog, xDims⟩ <;> rcases lz? with _ | ⟨zLog, zDims⟩
          · cases h
          · dsimp only at h; generalize lookupCoreConst cEnv xId = lc? at h; rcases lc? with _ | ⟨cSh, cWords⟩
            · cases h
            · dsimp only at h
              cases hcb : extractCoreConstBinary? bop outId outTy.shape.toList outDims
                  (resolveAlias aEnv zId) zLog zDims xId cSh cWords true mat nextSynthId with
              | none => simp only [hcb] at h; cases h
              | some _ => simp only [hcb, Option.map_some] at h; exact hDone h (extractCoreConstBinary_synOk hcb)
          · dsimp only at h; generalize lookupCoreConst cEnv zId = lc? at h; rcases lc? with _ | ⟨cSh, cWords⟩
            · cases h
            · dsimp only at h
              cases hcb : extractCoreConstBinary? bop outId outTy.shape.toList outDims
                  (resolveAlias aEnv xId) xLog xDims zId cSh cWords false mat nextSynthId with
              | none => simp only [hcb] at h; cases h
              | some _ => simp only [hcb, Option.map_some] at h; exact hDone h (extractCoreConstBinary_synOk hcb)
          · dsimp only at h; have ⟨_, h⟩ := option_ite_none_some h
            generalize coreBinaryToPeBinOp? bop = b? at h
            cases b? with
            | some _ => exact hOne h trivial
            | none =>
              dsimp only at h
              cases hInv : extractNeActOp? (.lut .inverse) with
              | none => simp only [hInv] at h; cases h
              | some _ => simp only [hInv] at h; exact hTwo h (extractNeActOp?_valid hInv) trivial
        | lut act =>
          dsimp only at h; generalize nd.inputs.toList = ins at h; rcases ins with _ | ⟨inId, _ | _⟩
          all_goals try cases h
          dsimp only at h; generalize lookupLogicalShape env inId = lu? at h; rcases lu? with _ | ⟨inLog, inDims⟩
          · cases h
          · cases ha : extractNeActOp? act with
            | none => simp only [ha] at h; cases h
            | some _ => simp only [ha] at h; exact hOne (option_ite_none_some h).2 (extractNeActOp?_valid ha)
        | conv kh kw sh sw pads groups hasBias act =>
          dsimp only at h; split at h; · cases h
          rename_i xId wId bId? _
          generalize lookupLogicalShape env xId = lx? at h; rcases lx? with _ | ⟨inLog, inDims⟩
          · cases h
          · dsimp only at h; generalize lookupCoreConst cEnv wId = lw? at h; rcases lw? with _ | ⟨wShape, wWords⟩
            · dsimp only at h; generalize lookupCoreQuant mat.qEnv wId = lq? at h
              rcases lq? with _ | ⟨_ | _, wShape, qWeights⟩
              all_goals try cases h
              cases ha : extractConvAct? act with
              | none => simp only [ha] at h; cases h
              | some _ =>
                simp only [ha] at h; have hv := extractConvAct?_valid ha
                have ⟨_, h⟩ := option_ite_none_some h
                generalize checkCoreConvGeom? inDims outDims kh kw 1 1 pads 1 = cg? at h
                rcases cg? with _ | ⟨pt, pl, _ | _⟩
                all_goals try cases h
                dsimp only at h
                cases bId? with
                | none => exact hOne h hv
                | some bId =>
                  dsimp only at h; generalize lookupCoreConst cEnv bId = lb? at h; rcases lb? with _ | ⟨_, _⟩
                  · cases h
                  · dsimp only at h; exact hOne (option_ite_some_none h).2 hv
            · dsimp only at h
              cases ha : extractConvAct? act with
              | none => simp only [ha] at h; cases h
              | some _ =>
                simp only [ha] at h; have hv := extractConvAct?_valid ha
                have ⟨_, h⟩ := option_ite_none_some h
                generalize checkCoreConvGeom? inDims outDims kh kw sh sw pads groups = cg? at h
                rcases cg? with _ | ⟨pt, pl, isDw⟩
                · cases h
                · dsimp only at h; have ⟨_, h⟩ := option_ite_none_some h
                  cases bId? with
                  | none => exact hOne (option_ite_some_none h).2 hv
                  | some bId =>
                    dsimp only at h; generalize lookupCoreConst cEnv bId = lb? at h; rcases lb? with _ | ⟨_, _⟩
                    · cases h
                    · dsimp only at h; exact hOne (option_ite_some_none (option_ite_none_some h).2).2 hv
        | pool kind kh kw sh sw pad excl =>
          dsimp only at h; have ⟨_, h⟩ := option_ite_none_some h
          generalize nd.inputs.toList = ins at h; rcases ins with _ | ⟨inId, _ | _⟩
          all_goals try cases h
          dsimp only at h; generalize lookupLogicalShape env inId = lu? at h; rcases lu? with _ | ⟨inLog, inDims⟩
          · cases h
          · dsimp only at h; have ⟨_, h⟩ := option_ite_none_some h
            generalize Vane.Pool.resolvePoolBackend _ = rb at h; rcases rb with _ | ⟨backend, _, _⟩
            · cases h
            · dsimp only at h; have ⟨_, h⟩ := option_ite_some_none h
              cases backend <;> exact hOne (option_ite_some_none h).2 trivial
        | reduce op axes keepDims eps =>
          dsimp only at h; have ⟨_, h⟩ := option_ite_none_some h
          generalize nd.inputs.toList = ins at h; rcases ins with _ | ⟨inId, _ | _⟩
          all_goals try cases h
          dsimp only at h; generalize lookupLogicalShape env inId = lu? at h; rcases lu? with _ | ⟨inLog, inDims⟩
          · cases h
          · dsimp only at h; generalize parseCoreReduceAxesLogical? inLog.length axes = ax? at h
            rcases ax? with _ | ⟨rc, rh, rw_⟩
            · cases h
            · dsimp only at h
              have ⟨_, h⟩ := option_ite_none_some h; have ⟨_, h⟩ := option_ite_none_some h
              refine opt_ite_branch h (fun h => hOne (option_ite_some_none h).2 trivial) fun h => ?_
              refine opt_ite_branch (option_ite_some_none h).2 (fun h => ?_) fun h => ?_
              · split at h
                · exact hOne (opt_ite_prop_some_none h).2 trivial
                · cases h
              · have ⟨_, h⟩ := opt_ite_prop_some_none h
                cases op with
                | rsqrtMeanSquare | rsqrtSumSquare =>
                  dsimp only at h; have ⟨_, h⟩ := option_ite_none_some h
                  cases hAct : extractNeActOp? (.lut (.rsqrt 0.0)) with
                  | none => simp only [hAct] at h; cases h
                  | some _ =>
                    simp only [hAct] at h; have hv := extractNeActOp?_valid hAct
                    exact opt_ite_branch h (fun h => hThree h trivial trivial hv) (fun h => hFour h trivial trivial rfl hv)
                | sumSquare => exact hTwo h trivial trivial
                | l2 =>
                  cases hAct : extractNeActOp? (.lut .sqrt) with
                  | none => simp only [hAct] at h; cases h
                  | some _ => simp only [hAct] at h; exact hThree h trivial trivial (extractNeActOp?_valid hAct)
                | invSum =>
                  cases hAct : extractNeActOp? (.lut .inverse) with
                  | none => simp only [hAct] at h; cases h
                  | some _ => simp only [hAct] at h; exact hTwo h trivial (extractNeActOp?_valid hAct)
                | _ => cases h
        | slice beg en st =>
          dsimp only at h; generalize nd.inputs.toList = ins at h; rcases ins with _ | ⟨inId, _ | _⟩
          all_goals try cases h
          dsimp only at h; generalize lookupLogicalShape env inId = lu? at h; rcases lu? with _ | ⟨_, _⟩
          · cases h
          · dsimp only at h; split at h
            · exact opt_ite_branch (option_ite_some_none h).2 hNil fun h =>
                opt_ite_branch h (fun h => hOne h trivial) fun h => hOne h trivial
            · exact opt_ite_branch (option_ite_some_none h).2 hNil fun h =>
                opt_ite_branch h (fun h => hOne h trivial) fun h => hOne (option_ite_some_none h).2 trivial
            · exact opt_ite_branch (option_ite_some_none h).2 hNil fun h =>
                opt_ite_branch h (fun h => hOne h trivial) fun h => hOne h trivial
            · cases h
        | concat axis =>
          dsimp only at h; have ⟨_, h⟩ := opt_ite_prop_none_some h
          generalize lookupLogicalShapeList env nd.inputs.toList = ll? at h; rcases ll? with _ | _
          · cases h
          · dsimp only at h; split at h
            · exact opt_ite_branch (option_ite_none_some h).2
                (fun h => hOne (option_ite_some_none h).2 trivial)
                fun h => hOne (option_ite_some_none (option_ite_some_none h).2).2 trivial
            · exact hOne (option_ite_some_none h).2 trivial
            · exact hOne (option_ite_some_none h).2 trivial
            · cases h
        | reshape targetShape =>
          dsimp only at h; generalize nd.inputs.toList = ins at h; rcases ins with _ | ⟨inId, _ | _⟩
          all_goals try cases h
          dsimp only at h; generalize lookupLogicalShape env inId = lu? at h; rcases lu? with _ | ⟨_, _⟩
          · cases h
          · dsimp only at h; exact opt_ite_branch (option_ite_some_none h).2 hNil fun h => hOne h trivial
        | transpose perm =>
          dsimp only at h; generalize nd.inputs.toList = ins at h; rcases ins with _ | ⟨inId, _ | _⟩
          all_goals try cases h
          dsimp only at h; generalize lookupLogicalShape env inId = lu? at h; rcases lu? with _ | ⟨_, _⟩
          · cases h
          · dsimp only at h; split at h
            · exact hNil (option_ite_some_none h).2
            · exact opt_ite_branch h hNil fun h =>
                opt_ite_branch (option_ite_some_none h).2
                  (fun h => hOne (option_ite_some_none h).2 trivial)
                  fun h => hThree (option_ite_some_none h).2 trivial trivial trivial
            · exact opt_ite_branch (option_ite_some_none h).2 hNil fun h => hOne h trivial
            · cases h
        | matmul trA trB scaleBits =>
          dsimp only at h; generalize nd.inputs.toList = ins at h; rcases ins with _ | ⟨aId, _ | ⟨bId, _ | _⟩⟩
          all_goals try cases h
          dsimp only at h
          generalize lookupLogicalShape env aId = la? at h; generalize lookupLogicalShape env bId = lb? at h
          rcases la? with _ | ⟨aLog, aDims⟩ <;> rcases lb? with _ | ⟨bLog, bDims⟩
          all_goals try cases h
          dsimp only at h
          generalize parseCoreMatmulModeLogical? trA trB scaleBits aLog bLog outTy.shape.toList aDims bDims outDims = pm? at h
          rcases pm? with _ | ⟨_, _, _, _, _⟩
          · cases h
          · exact hDone h (buildCoreMatmulDagNodes_synOk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  · cases h

private theorem extractCoreDagNodes_synOk :
    ∀ {allowLogical : Bool} {env envFinal : CoreShapeEnv} {cEnv cEnvFinal : CoreConstEnv}
      {aEnv aEnvFinal : CoreAliasEnv} {mat matFinal : CoreMatState}
      {nextSynthId nextSynthIdFinal : ValueId} {rawNodes : List (IRNode CoreOp)}
      {cNodes : List DagAneNode},
      extractCoreDagNodes allowLogical env cEnv aEnv mat nextSynthId rawNodes =
        some (cNodes, envFinal, cEnvFinal, aEnvFinal, matFinal, nextSynthIdFinal) →
      ∀ cn ∈ cNodes, CoreNodeSynOk cNodes cn
  | _, _, _, _, _, _, _, _, _, _, _, [], _, h => by cases h; intro _ hm; cases hm
  | allowLogical, env, _, cEnv, _, aEnv, _, mat, _, nextSynthId, _, nd :: rest, _, h => by
    unfold extractCoreDagNodes at h
    cases h1 : extractCoreDagNode allowLogical env cEnv aEnv mat nextSynthId nd with
    | none => simp [h1] at h
    | some s1 =>
      rcases s1 with ⟨c1, e1, ce1, ae1, m1, n1⟩
      simp only [h1] at h
      cases h2 : extractCoreDagNodes allowLogical e1 ce1 ae1 m1 n1 rest with
      | none => simp [h2] at h
      | some s2 =>
        rcases s2 with ⟨c2, eF, ceF, aeF, mF, nF⟩
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        intro cn hcn
        rcases List.mem_append.mp hcn with h1m | h2m
        · exact coreNodeSynOk_mono (fun _ => List.mem_append_left _) ((extractCoreDagNode_synOk_and_env h1).1 cn h1m)
        · exact coreNodeSynOk_mono (fun _ => List.mem_append_right _) (extractCoreDagNodes_synOk h2 cn h2m)

private abbrev EnvValNormed (cEnv : Env UInt16) (v : ValueId) : Prop :=
  ∀ t, cEnv v = some t → ∀ idx, neNorm (t.data idx) = t.data idx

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
        neNorm (evalConcatPixel hOut wOut ts ch r col) = evalConcatPixel hOut wOut ts ch r col
  | [], _, _, _, _ => by unfold evalConcatPixel; decide
  | ⟨_, _⟩ :: _, hAll, _, _, _ => by
    unfold evalConcatPixel; split
    · exact hAll _ (List.mem_cons_self ..) _ _ _
    · exact neNorm_evalConcatPixel (fun e he => hAll e (List.mem_cons_of_mem _ he)) _ _ _

private theorem neNorm_evalHwConcatPixel {axis : Nat} {outDims : TensorDims} :
    ∀ {ts : List ((d : TensorDims) × Tensor UInt16 d)},
      (∀ elem ∈ ts, ∀ ch r col, neNorm (elem.2 ch r col) = elem.2 ch r col) →
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) (coord : Nat),
        neNorm (evalHwConcatPixel axis outDims ts ch r col coord) = evalHwConcatPixel axis outDims ts ch r col coord
  | [], _, _, _, _, _ => by unfold evalHwConcatPixel; decide
  | ⟨_, _⟩ :: _, hAll, ch, r, col, _ => by
    unfold evalHwConcatPixel
    split <;> split
    · exact hAll _ (List.mem_cons_self ..) _ _ _
    · exact neNorm_evalHwConcatPixel (fun e he => hAll e (List.mem_cons_of_mem _ he)) ch r col _
    · exact hAll _ (List.mem_cons_self ..) _ _ _
    · exact neNorm_evalHwConcatPixel (fun e he => hAll e (List.mem_cons_of_mem _ he)) ch r col _

private theorem neNorm_evalMatmulJoinPixel {heads n : Nat} :
    ∀ {ts : List ((mi : Nat) × Tensor UInt16 { c := heads * mi, h := 1, w := n })},
      (∀ elem ∈ ts, ∀ ch r col, neNorm (elem.2 ch r col) = elem.2 ch r col) →
      ∀ bi row (ni : Fin n),
        neNorm (evalMatmulJoinPixel heads n ts bi row ni) = evalMatmulJoinPixel heads n ts bi row ni
  | [], _, _, _, _ => by unfold evalMatmulJoinPixel; decide
  | ⟨_, _⟩ :: _, hAll, bi, _, ni => by
    unfold evalMatmulJoinPixel; split
    · exact hAll _ (List.mem_cons_self ..) _ _ _
    · exact neNorm_evalMatmulJoinPixel (fun e he => hAll e (List.mem_cons_of_mem _ he)) bi _ ni

private theorem coreConcatInputs_normed {cEnv : Env UInt16} :
    ∀ {vs : List ValueId} {ds : List TensorDims} {ts : List ((d : TensorDims) × Tensor UInt16 d)},
      CoreConcatInputs cEnv vs ds ts →
      (∀ v ∈ vs, EnvValNormed cEnv v) →
      ∀ elem ∈ ts, ∀ ch r col, neNorm (elem.2 ch r col) = elem.2 ch r col
  | [], [], [], _, _, _, h => by cases h
  | v :: _, _ :: _, ⟨_, _⟩ :: _, ⟨_, ⟨tVal, _, hEnv, hEq⟩, hRest⟩, hNorm, elem, hmem => by
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · intro ch r col; dsimp only; rw [hEq ch r col]; exact hNorm v (List.mem_cons_self ..) tVal hEnv _
    · exact coreConcatInputs_normed hRest (fun w hw => hNorm w (List.mem_cons_of_mem _ hw)) elem hmem'
  | [], _ :: _, _, h, _, _, _ | [], [], _ :: _, h, _, _, _
  | _ :: _, [], _, h, _, _, _ | _ :: _, _ :: _, [], h, _, _, _ => False.elim h

private theorem coreMatmulJoinInputs_normed {cEnv : Env UInt16} {heads n : Nat} :
    ∀ {vs : List ValueId} {ms : List Nat}
      {ts : List ((mi : Nat) × Tensor UInt16 { c := heads * mi, h := 1, w := n })},
      CoreMatmulJoinInputs cEnv heads n vs ms ts →
      (∀ v ∈ vs, EnvValNormed cEnv v) →
      ∀ elem ∈ ts, ∀ ch r col, neNorm (elem.2 ch r col) = elem.2 ch r col
  | [], [], [], _, _, _, h => by cases h
  | v :: _, _ :: _, ⟨_, _⟩ :: _, ⟨_, ⟨tVal, _, hEnv, hEq⟩, hRest⟩, hNorm, elem, hmem => by
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · intro ch r col; dsimp only; rw [hEq ch r col]; exact hNorm v (List.mem_cons_self ..) tVal hEnv _
    · exact coreMatmulJoinInputs_normed hRest (fun w hw => hNorm w (List.mem_cons_of_mem _ hw)) elem hmem'
  | [], _ :: _, _, h, _, _, _ | [], [], _ :: _, h, _, _, _
  | _ :: _, [], _, h, _, _, _ | _ :: _, _ :: _, [], h, _, _, _ => False.elim h

private def TransposeOutNormed (cEnvExt : Env UInt16) : DagAneNode → Prop
  | .transpose _ outId _ _ perm => perm ≠ #[0, 1, 2, 3] → EnvValNormed cEnvExt outId
  | _ => True

private theorem coreNodes_normed_of_dagNodesNormOk
    {cEnvExt : Env UInt16} {allNodes : List DagAneNode}
    (hAllSat : ∀ cn ∈ allNodes, CoreNodeSatisfied cEnvExt cn)
    (hAllSyn : ∀ cn ∈ allNodes, CoreNodeSynOk allNodes cn) :
    ∀ {normed : List ValueId} {rest : List DagAneNode},
      dagNodesNormOk normed rest = true →
      (∀ cn ∈ rest, cn ∈ allNodes) →
      (∀ v ∈ normed, EnvValNormed cEnvExt v) →
      ∀ cn ∈ rest, TransposeOutNormed cEnvExt cn
  | _, [], _, _, _ => fun _ h => by cases h
  | normed, nd :: rest, hNormOk, hSub, hNormed => by
    have hMemNd : nd ∈ allNodes := hSub nd (List.mem_cons_self ..)
    have hSatNd := hAllSat nd hMemNd
    have hSynNd := hAllSyn nd hMemNd
    have hStep : ∃ normed', dagNodesNormOk normed' rest = true ∧
        (∀ v ∈ normed', EnvValNormed cEnvExt v) ∧
        TransposeOutNormed cEnvExt nd := by
      cases nd with
      | unary _ cOut _ _ =>
        rcases hSatNd with ⟨_, _, _, hy, _, hTy, hPix⟩
        exact ⟨_, hNormOk, envValNormed_extend hNormed
          (envValNormed_of_sat hy hTy fun ch r col => by rw [hPix]; exact neNorm_evalDagUnaryOp hSynNd _), trivial⟩
      | binary _ _ cOut _ _ _ _ _ =>
        rcases hSatNd with ⟨_, _, _, _, _, _, hy, _, _, _, _, hTy, hPix⟩
        exact ⟨_, hNormOk, envValNormed_extend hNormed
          (envValNormed_of_sat hy hTy fun ch r col => by rw [hPix]; exact neNorm_peF16Binary _ _ _), trivial⟩
      | neConv _ cOut _ _ _ _ _ _ _ _ _ _ _ _ hx' vy' ep' =>
        have hOutN : EnvValNormed cEnvExt cOut := by
          rcases hx' with _ | _ | _ <;> rcases vy' with _ | _ | _ <;> rcases ep' with _ | _
          all_goals try exact False.elim hSatNd
          rcases hSatNd with ⟨_, _, _, _, _, hy, _, hTy, hPix⟩
          exact envValNormed_of_sat hy hTy fun ch r col => by rw [hPix]; exact neNorm_convActDesc hSynNd (neNorm_q15ToFp16 _)
        exact ⟨_, hNormOk, envValNormed_extend hNormed hOutN, trivial⟩
      | neConvQuant _ cOut _ _ _ _ _ _ _ _ _ =>
        rcases hSatNd with ⟨_, _, _, hy, _, hTy, hEvQ⟩
        exact ⟨_, hNormOk, envValNormed_extend hNormed
          (envValNormed_of_sat hy hTy fun ch r col => neNorm_evalNeConvQuantTensor hSynNd hEvQ ch r col), trivial⟩
      | pePool _ cOut _ _ _ _ _ _ _ _ _ =>
        rcases hSatNd with ⟨_, _, _, hy, _, hTy, hPix⟩
        exact ⟨_, hNormOk, envValNormed_extend hNormed
          (envValNormed_of_sat hy hTy fun ch r col => by rw [hPix]; exact neNorm_evalPePoolPixel ..), trivial⟩
      | nePool _ cOut _ _ _ _ _ _ _ _ _ =>
        rcases hSatNd with ⟨_, _, _, hy, _, hTy, hPix⟩
        exact ⟨_, hNormOk, envValNormed_extend hNormed
          (envValNormed_of_sat hy hTy fun ch r col => by rw [hPix]; exact neNorm_evalNePoolPixel ..), trivial⟩
      | peReduce _ cOut _ _ _ _ _ =>
        rcases hSatNd with ⟨_, _, _, hy, _, hTy, hPix⟩
        exact ⟨_, hNormOk, envValNormed_extend hNormed
          (envValNormed_of_sat hy hTy fun ch r col => by rw [hPix]; exact neNorm_evalPeReduceCell ..), trivial⟩
      | neChannelReduce _ cOut _ _ _ =>
        rcases hSatNd with ⟨_, _, _, hy, _, hTy, hPix⟩
        exact ⟨_, hNormOk, envValNormed_extend hNormed
          (envValNormed_of_sat hy hTy fun ch r col => by rw [hPix]; exact neNorm_evalNeChannelReducePixel ..), trivial⟩
      | cSlice cIn cOut _ _ _ =>
        unfold dagNodesNormOk at hNormOk; dsimp only at hNormOk
        refine ⟨_, hNormOk, envValNormed_cond_extend hNormed fun hc => ?_, trivial⟩
        rcases hSatNd with ⟨_, _, _, txVal, _, _, hy, hTx, hTy, hPix⟩
        exact envValNormed_of_sat hy hTy fun ch r col => by
          rw [hPix]; exact hNormed cIn (List.contains_iff_mem.mp hc) txVal hTx _
      | cConcat cInIds cOut _ _ =>
        unfold dagNodesNormOk at hNormOk; dsimp only at hNormOk
        refine ⟨_, hNormOk, envValNormed_cond_extend hNormed fun hc => ?_, trivial⟩
        rcases hSatNd with ⟨_, hy, _, hTy, hCci, hPix⟩
        have hInN : ∀ v ∈ cInIds, EnvValNormed cEnvExt v := fun v hv =>
          hNormed v (List.contains_iff_mem.mp (List.all_eq_true.mp hc v hv))
        exact envValNormed_of_sat hy hTy fun ch r col => by
          rw [hPix]; exact neNorm_evalConcatPixel (coreConcatInputs_normed hCci hInN) _ _ _
      | slice4D cIn cOut _ _ _ _ _ _ _ =>
        unfold dagNodesNormOk at hNormOk; simp only [Bool.and_eq_true] at hNormOk
        rcases hSatNd with ⟨_, _, _, txVal, _, _, hy, hTx, hTy, hPix⟩
        exact ⟨_, hNormOk.2, envValNormed_extend hNormed (envValNormed_of_sat hy hTy fun ch r col => by
          rw [hPix]; exact hNormed cIn (List.contains_iff_mem.mp hNormOk.1) txVal hTx _), trivial⟩
      | hwConcat cInIds cOut _ _ _ =>
        unfold dagNodesNormOk at hNormOk; simp only [Bool.and_eq_true] at hNormOk
        rcases hSatNd with ⟨_, hy, _, hTy, hCci, hPix⟩
        have hInN : ∀ v ∈ cInIds, EnvValNormed cEnvExt v := fun v hv =>
          hNormed v (List.contains_iff_mem.mp (List.all_eq_true.mp hNormOk.1 v hv))
        exact ⟨_, hNormOk.2, envValNormed_extend hNormed (envValNormed_of_sat hy hTy fun ch r col => by
          rw [hPix]; exact neNorm_evalHwConcatPixel (coreConcatInputs_normed hCci hInN) _ _ _ _), trivial⟩
      | reshape cIn cOut inD outD applyNorm =>
        cases applyNorm with
        | true =>
          rcases hSatNd with ⟨_, _, _, _, _, hy, _, hTy, hPix⟩
          exact ⟨_, hNormOk, envValNormed_extend hNormed (envValNormed_of_sat hy hTy fun ch r col => by
            have hP := hPix ch r col; simp only [↓reduceIte] at hP; rw [hP]; exact neNorm_neNorm _), trivial⟩
        | false =>
          have hOutOf : normed.contains cIn = true → EnvValNormed cEnvExt cOut := fun hc => by
            rcases hSatNd with ⟨_, _, txVal, _, _, hy, hTx, hTy, hPix⟩
            exact envValNormed_of_sat hy hTy fun ch r col => by
              have hP := hPix ch r col; simp only [Bool.false_eq_true, ↓reduceIte] at hP
              rw [hP]; exact hNormed cIn (List.contains_iff_mem.mp hc) txVal hTx _
          unfold dagNodesNormOk at hNormOk
          by_cases hId : (inD == outD) = true
          · simp only [hId, ↓reduceIte] at hNormOk
            exact ⟨_, hNormOk, envValNormed_cond_extend hNormed hOutOf, trivial⟩
          · simp only [hId, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hNormOk
            exact ⟨_, hNormOk.2, envValNormed_extend hNormed (hOutOf hNormOk.1), trivial⟩
      | transpose cIn cOut _ _ perm =>
        have hOutOf : normed.contains cIn = true → EnvValNormed cEnvExt cOut := fun hc => by
          rcases hSatNd with ⟨txVal, _, _, hy, hTx, hTy, hPix⟩
          exact envValNormed_of_sat hy hTy fun ch r col => by
            rw [hPix]; split
            · exact hNormed cIn (List.contains_iff_mem.mp hc) txVal hTx _
            · rfl
        unfold dagNodesNormOk at hNormOk
        by_cases hId : (perm == #[0, 1, 2, 3]) = true
        · simp only [hId, ↓reduceIte] at hNormOk
          exact ⟨_, hNormOk, envValNormed_cond_extend hNormed hOutOf, fun hne => absurd (beq_iff_eq.mp hId) hne⟩
        · simp only [hId, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hNormOk
          exact ⟨_, hNormOk.2, envValNormed_extend hNormed (hOutOf hNormOk.1), fun _ => hOutOf hNormOk.1⟩
      | matmulTr _ cOut heads rows cols =>
        rcases hSatNd with ⟨_, _, _, _, hy, _, hTy, hPix⟩
        exact ⟨_, hNormOk, envValNormed_extend hNormed
          (@envValNormed_of_sat cEnvExt cOut { c := heads * cols, h := 1, w := rows } _ hy hTy
            fun ch r col => by rw [hPix]; exact neNorm_neNorm _), trivial⟩
      | neMatmul _ _ cOut heads m _ n _ _ _ =>
        rcases hSatNd with ⟨_, _, _, _, _, _, hy, _, _, hTy, hPix⟩
        exact ⟨_, hNormOk, envValNormed_extend hNormed
          (@envValNormed_of_sat cEnvExt cOut { c := heads * m, h := 1, w := n } _ hy hTy
            fun ch r col => by rw [hPix]; exact neNorm_evalNeMatmulCell ..), trivial⟩
      | matmulJoin cIns cOut heads totalM n _ =>
        have hInN : ∀ v ∈ cIns, EnvValNormed cEnvExt v := fun v hv => by
          obtain ⟨_, _, hh, mm, _, nn, _, _, _, hmem⟩ := hSynNd v hv
          rcases hAllSat _ hmem with ⟨_, _, _, _, _, _, hy, _, _, hTy, hPix⟩
          exact @envValNormed_of_sat cEnvExt v { c := hh * mm, h := 1, w := nn } _ hy hTy
            fun ch r col => by rw [hPix]; exact neNorm_evalNeMatmulCell ..
        rcases hSatNd with ⟨_, _, hy, _, hTy, hCmi, hPix⟩
        exact ⟨_, hNormOk, envValNormed_extend hNormed
          (@envValNormed_of_sat cEnvExt cOut { c := heads * totalM, h := 1, w := n } _ hy hTy
            fun ch r col => by rw [hPix]; exact neNorm_evalMatmulJoinPixel (coreMatmulJoinInputs_normed hCmi hInN) _ _ _), trivial⟩
      | constAnchor _ cOut _ =>
        rcases hSatNd with ⟨_, _, _, _, _, _, hy, _, hTy, hPix⟩
        exact ⟨_, hNormOk, envValNormed_extend hNormed
          (@envValNormed_of_sat cEnvExt cOut { c := 1, h := 1, w := 1 } _ hy hTy
            fun ch r col => by rw [hPix]; exact neNorm_neNorm _), trivial⟩
    obtain ⟨normed', hNormRest, hNormed', hNdRes⟩ := hStep
    have ih := coreNodes_normed_of_dagNodesNormOk hAllSat hAllSyn hNormRest
      (fun cn hcn => hSub cn (List.mem_cons_of_mem _ hcn)) hNormed'
    intro cn hcn; rcases List.mem_cons.mp hcn with rfl | hrest
    · exact hNdRes
    · exact ih cn hrest

private theorem dagNodesNormOk_of_dagNormFreeAux_append
    {outIds : List ValueId} {tail : List DagAneNode} :
    ∀ {normed : List ValueId} {nodes : List DagAneNode},
      dagNormFreeAux normed outIds (nodes ++ tail) = true →
      dagNodesNormOk normed nodes = true
  | _, [], _ => rfl
  | normed, nd :: rest, h => by
    simp only [List.cons_append] at h
    cases nd with
    | reshape _ _ inD outD applyNorm =>
      unfold dagNormFreeAux at h; unfold dagNodesNormOk
      cases applyNorm with
      | true => exact dagNodesNormOk_of_dagNormFreeAux_append h
      | false =>
        by_cases hId : (inD == outD) = true
        · simp only [hId, ↓reduceIte] at h ⊢; exact dagNodesNormOk_of_dagNormFreeAux_append h
        · simp only [hId, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h ⊢
          exact ⟨h.1, dagNodesNormOk_of_dagNormFreeAux_append h.2⟩
    | transpose _ _ _ _ perm =>
      unfold dagNormFreeAux at h; unfold dagNodesNormOk
      by_cases hId : (perm == #[0, 1, 2, 3]) = true
      · simp only [hId, ↓reduceIte] at h ⊢; exact dagNodesNormOk_of_dagNormFreeAux_append h
      · simp only [hId, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, dagNodesNormOk_of_dagNormFreeAux_append h.2⟩
    | cSlice _ _ _ _ _ | cConcat _ _ _ _ =>
      unfold dagNormFreeAux at h; unfold dagNodesNormOk
      simp only [Bool.and_eq_true] at h; simp only [h.1, ↓reduceIte]
      exact dagNodesNormOk_of_dagNormFreeAux_append h.2
    | slice4D _ _ _ _ _ _ _ _ _ | hwConcat _ _ _ _ _ =>
      unfold dagNormFreeAux at h; unfold dagNodesNormOk
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, dagNodesNormOk_of_dagNormFreeAux_append h.2⟩
    | _ =>
      unfold dagNormFreeAux at h; unfold dagNodesNormOk
      exact dagNodesNormOk_of_dagNormFreeAux_append h

private theorem dagNodesNormOk_of_dagNodesAllCovered :
    ∀ {normed : List ValueId} {nodes : List DagAneNode},
      dagNodesAllCovered normed nodes = true →
      dagNodesNormOk normed nodes = true
  | _, [], _ => rfl
  | normed, nd :: rest, h => by
    unfold dagNodesAllCovered at h; simp only [Bool.and_eq_true] at h
    rcases h with ⟨hIn, hRest⟩
    have ih := dagNodesNormOk_of_dagNodesAllCovered hRest
    cases nd with
    | reshape _ _ inD outD applyNorm =>
      unfold dagNodesNormOk
      cases applyNorm with
      | true => exact ih
      | false =>
        simp only [DagAneNode.inIds, List.all_cons, List.all_nil, Bool.and_true] at hIn
        by_cases hId : (inD == outD) = true
        · simp only [hId, hIn, ↓reduceIte]; exact ih
        · simp only [hId, Bool.false_eq_true, ↓reduceIte, hIn, Bool.true_and]; exact ih
    | transpose _ _ _ _ perm =>
      simp only [DagAneNode.inIds, List.all_cons, List.all_nil, Bool.and_true] at hIn
      unfold dagNodesNormOk
      by_cases hId : (perm == #[0, 1, 2, 3]) = true
      · simp only [hId, hIn, ↓reduceIte]; exact ih
      · simp only [hId, Bool.false_eq_true, ↓reduceIte, hIn, Bool.true_and]; exact ih
    | cSlice _ _ _ _ _ =>
      simp only [DagAneNode.inIds, List.all_cons, List.all_nil, Bool.and_true] at hIn
      unfold dagNodesNormOk; simp only [hIn, ↓reduceIte]; exact ih
    | cConcat _ _ _ _ =>
      simp only [DagAneNode.inIds] at hIn
      unfold dagNodesNormOk; simp only [hIn, ↓reduceIte]; exact ih
    | slice4D _ _ _ _ _ _ _ _ _ =>
      simp only [DagAneNode.inIds, List.all_cons, List.all_nil, Bool.and_true] at hIn
      unfold dagNodesNormOk; simp only [hIn, Bool.true_and]; exact ih
    | hwConcat _ _ _ _ _ =>
      simp only [DagAneNode.inIds] at hIn
      unfold dagNodesNormOk; simp only [hIn, Bool.true_and]; exact ih
    | _ => unfold dagNodesNormOk; exact ih

private theorem isOversizedTranspose_ne_id {inDims : TensorDims} {perm : Array Nat}
    (h : isOversizedTranspose inDims perm = true) : perm ≠ #[0, 1, 2, 3] := by
  intro heq; subst heq
  unfold isOversizedTranspose at h
  cases hp : planTransposeViewCopy { n := 1, c := inDims.c, h := inDims.h, w := inDims.w } #[0, 1, 2, 3] with
  | none => simp [hp] at h
  | some p =>
    rcases p with ⟨y, cp⟩; simp only [hp] at h
    unfold planTransposeViewCopy at hp
    by_cases hc1 : ({ n := 1, c := inDims.c, h := inDims.h, w := inDims.w : Vane.View.Shape4D }.n != 1 ||
        inDims.c == 0 || inDims.h == 0 || inDims.w == 0 ||
        inDims.c > Vane.Binary.maxU32Nat || inDims.h > 65535 || inDims.w > 65535 ||
        (#[0, 1, 2, 3] : Array Nat).size != 4 || (#[0, 1, 2, 3] : Array Nat)[0]! != 0 ||
        !isValidPerm #[0, 1, 2, 3]) = true
    · rw [ite_eq_left_of_eq_true (h := eq_true hc1)] at hp; cases hp
    rw [ite_eq_right_of_eq_false (h := eq_false hc1)] at hp
    dsimp only at hp
    let xSh : Vane.View.Shape4D := { n := 1, c := inDims.c, h := inDims.h, w := inDims.w }
    let y0 : Vane.View.Shape4D := {
      n := 1
      c := xSh.toArray[(#[0, 1, 2, 3] : Array Nat)[1]!]!
      h := xSh.toArray[(#[0, 1, 2, 3] : Array Nat)[2]!]!
      w := xSh.toArray[(#[0, 1, 2, 3] : Array Nat)[3]!]!
    }
    by_cases hc2 : (y0.c == 0 || y0.h == 0 || y0.w == 0 ||
        y0.c > Vane.Binary.maxU32Nat || y0.h > 65535 || y0.w > 65535) = true
    · rw [ite_eq_left_of_eq_true (h := eq_true hc2)] at hp; cases hp
    rw [ite_eq_right_of_eq_false (h := eq_false hc2)] at hp
    have hp3 : (((#[0, 1, 2, 3] : Array Nat)[3]! == 3) || (inDims.w == 1 && y0.w == 1)) = true := by
      have h3 : ((#[0, 1, 2, 3] : Array Nat)[3]! == 3) = true := rfl
      rw [h3]; rfl
    rw [ite_eq_left_of_eq_true (h := eq_true hp3)] at hp
    simp only [Option.some.injEq, Prod.mk.injEq] at hp
    rcases hp with ⟨_, rfl⟩; simp at h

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
                tensorValToTensorLogical outs[k].dims yVal hyLog ch r col
  | _, _, [], _, _, cEnvExt, _, _, hRes => by
    cases hRes
    exact ⟨cEnvExt, Nat.le_refl _, fun _ _ => rfl, fun _ hm => (by cases hm), rfl, fun _ hk1 _ => (by cases hk1)⟩
  | nextId, _, outId :: rest, copyNodes, outs, cEnvExt, hBaseLe, hExtAgree, hRes => by
    unfold resolveCoreOutputs at hRes
    cases hLu : lookupLogicalShape sEnvFinal outId with
    | none => simp [hLu] at hRes
    | some entry =>
      rcases entry with ⟨outLog, d⟩; simp only [hLu] at hRes
      split at hRes; · cases hRes
      obtain ⟨_, hRSh, hRFn⟩ := hAlias.2 outId outLog d hLu
      obtain ⟨tVal, hOutEnv, _, hOutLog⟩ := hTyped outId outLog d hLu
      obtain ⟨rxVal, hrxLog, hrxEnv, hRPix⟩ := hRFn tVal hOutLog hOutEnv
      have hRLt : resolveAlias aEnv outId < synthBase := by
        obtain ⟨p, hp, hpid⟩ := lookupLogicalShape_mem_id hRSh
        exact hpid ▸ hShapeLt p hp
      by_cases hNeed : isOversizedTransposeProducer cNodes (resolveAlias aEnv outId) = true
      · simp only [hNeed, ↓reduceIte] at hRes
        cases hRest : resolveCoreOutputs env0 sEnvFinal aEnv cNodes (nextId + 1) rest with
        | none => simp [hRest] at hRes
        | some triple =>
          rcases triple with ⟨copyRest, outsRest, nidF⟩
          simp only [hRest, Option.some.injEq, Prod.mk.injEq] at hRes; rcases hRes with ⟨rfl, rfl, rfl⟩
          let cEnvExt1 := Env.set cEnvExt nextId rxVal
          have hAgree1 : ∀ v < synthBase, cEnvExt1 v = cEnvFinal v := fun v hv => by
            dsimp only [cEnvExt1]; unfold Env.set
            rw [beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv hBaseLe))]; exact hExtAgree v hv
          obtain ⟨cEnvExtOut, hLeRest, hPresRest, hSatRest, hLenRest, hEachRest⟩ :=
            resolveCoreOutputs_satisfies hShapeLt hTyped hAlias hOversizedN
              (Nat.le_trans hBaseLe (Nat.le_succ _)) hAgree1 hRest
          have hPres0 : ∀ v < nextId, cEnvExtOut v = cEnvExt v := fun v hv => by
            rw [hPresRest v (Nat.lt_succ_of_lt hv)]; simp [cEnvExt1, Env.set, beq_false_of_ne (Nat.ne_of_lt hv)]
          have hNextVal : cEnvExtOut nextId = some rxVal := by
            rw [hPresRest nextId (Nat.lt_succ_self _)]; simp [cEnvExt1, Env.set]
          have hROutExt : cEnvExtOut (resolveAlias aEnv outId) = some rxVal := by
            rw [hPres0 _ (Nat.lt_of_lt_of_le hRLt hBaseLe), hExtAgree _ hRLt, hrxEnv]
          refine ⟨cEnvExtOut, Nat.le_trans (Nat.le_succ _) hLeRest, hPres0, ?_, by simp [hLenRest], ?_⟩
          · intro cn hcn; rcases List.mem_cons.mp hcn with rfl | hcn'
            · refine ⟨rxVal, rxVal, hrxLog, hrxLog, hROutExt, hNextVal, fun ch r col => ?_⟩
              exact (hOversizedN _ hRLt hNeed rxVal hrxEnv _).symm
            · exact hSatRest cn hcn'
          · intro k hk1 hk2; cases k with
            | zero => exact ⟨rxVal, tVal, hrxLog, hOutLog, hNextVal, hOutEnv, hRPix⟩
            | succ k' => exact hEachRest k' (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)
      · simp only [hNeed, Bool.false_eq_true, ↓reduceIte] at hRes
        cases hRest : resolveCoreOutputs env0 sEnvFinal aEnv cNodes nextId rest with
        | none => simp [hRest] at hRes
        | some triple =>
          rcases triple with ⟨copyRest, outsRest, nidF⟩
          simp only [hRest, Option.some.injEq, Prod.mk.injEq] at hRes; rcases hRes with ⟨rfl, rfl, rfl⟩
          obtain ⟨cEnvExtOut, hLeRest, hPresRest, hSatRest, hLenRest, hEachRest⟩ :=
            resolveCoreOutputs_satisfies hShapeLt hTyped hAlias hOversizedN hBaseLe hExtAgree hRest
          refine ⟨cEnvExtOut, hLeRest, hPresRest, hSatRest, by simp [hLenRest], ?_⟩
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

private theorem inputShapesMatch_lift (env : Env UInt16) :
    ∀ ins, inputShapesMatch (liftFp16Env env) ins = inputShapesMatch env ins
  | [] => rfl
  | (v, _, _) :: rest => by
    unfold inputShapesMatch
    cases hv : env v with
    | none => simp [liftFp16Env, hv]
    | some _ => simp only [liftFp16Env, hv, Option.map_some, liftFp16Tensor, inputShapesMatch_lift env rest]

private theorem lookupAll_unlift_eq {qEnv : Env CoreQuantScalar} :
    ∀ {vs : List ValueId} {qVals : List (TensorVal CoreQuantScalar)} {ys : List (TensorVal UInt16)},
      lookupAll qEnv vs = some qVals →
      unliftFp16Tensors? qVals = some ys →
      lookupAll (unliftFp16Env qEnv) vs = some ys
  | [], [], [], _, _ => rfl
  | v :: vs, qv :: qvs, y :: ys, hlu, hunl => by
    unfold lookupAll at hlu ⊢; unfold unliftFp16Tensors? at hunl
    cases hqv : qEnv v with
    | none => simp [hqv] at hlu
    | some tv =>
      cases hlr : lookupAll qEnv vs with
      | none => simp [hqv, hlr] at hlu
      | some rest =>
        simp only [hqv, hlr, Option.some.injEq, List.cons.injEq] at hlu; rcases hlu with ⟨rfl, rfl⟩
        cases hu : unliftFp16Tensor? tv with
        | none => simp [hu] at hunl
        | some u =>
          cases hur : unliftFp16Tensors? rest with
          | none => simp [hu, hur] at hunl
          | some us =>
            simp only [hu, hur, Option.some.injEq, List.cons.injEq] at hunl; rcases hunl with ⟨rfl, rfl⟩
            simp [unliftFp16Env, hqv, hu, lookupAll_unlift_eq hlr hur]
  | [], _ :: _, _, h, _ => by simp [lookupAll] at h
  | v :: vs, [], _, h, _ => by
    unfold lookupAll at h; cases h1 : qEnv v <;> cases h2 : lookupAll qEnv vs <;> simp [h1, h2] at h
  | _, [], _ :: _, _, h => by simp [unliftFp16Tensors?] at h
  | _, t :: ts, [], _, h => by
    unfold unliftFp16Tensors? at h; cases h1 : unliftFp16Tensor? t <;> cases h2 : unliftFp16Tensors? ts <;> simp [h1, h2] at h

theorem evalCoreFp16Outputs_dce (g : SSAGraph CoreOp) (hwf : WellFormed g)
    (env : Env UInt16) (ys : List (TensorVal UInt16))
    (h : evalCoreFp16Outputs g env = some ys) :
    evalCoreFp16Outputs (dce g) env = some ys := by
  unfold evalCoreFp16Outputs at h ⊢
  cases hev : evalGraphOutputs coreFp16QuantSem g (liftFp16Env env) with
  | none => simp [hev] at h
  | some qOuts =>
    simp only [hev, Option.bind_some] at h
    rw [evalGraph_dce coreFp16QuantSem g hwf (liftFp16Env env) qOuts hev]; exact h

theorem evalCoreFp16Outputs_viewSimplify (g : SSAGraph CoreOp) (hwf : WellFormed g)
    (fuel : Nat) (env : Env UInt16) (ys : List (TensorVal UInt16))
    (h : evalCoreFp16Outputs g env = some ys) :
    evalCoreFp16Outputs (viewSimplify g fuel) env = some ys := by
  unfold evalCoreFp16Outputs at h ⊢
  cases hev : evalGraphOutputs coreFp16QuantSem g (liftFp16Env env) with
  | none => simp [hev] at h
  | some qOuts =>
    simp only [hev, Option.bind_some] at h
    rw [(evalGraph_viewSimplify coreFp16QuantSem coreFp16QuantSem_viewLaw fuel).2 g hwf (liftFp16Env env) qOuts hev]
    exact h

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
  have hNormImpl : adesc.needsInputNeNorm = true → cdesc.needsInputNeNorm = true := fun hA => by
    cases hC : cdesc.needsInputNeNorm with
    | true => rfl
    | false => simp [hC, hA] at hVal
  have hNormGuardFalse : (!cdesc.needsInputNeNorm && adesc.needsInputNeNorm) = false := by
    cases hC : cdesc.needsInputNeNorm <;> cases hA : adesc.needsInputNeNorm <;>
      first | rfl | simp [hC, hA] at hVal
  simp only [hNormGuardFalse, Bool.false_eq_true, ↓reduceIte] at hVal
  obtain ⟨rel0, hMatchIn, hRest1⟩ := except_bind_ok_c2a hVal
  obtain ⟨relFinal, hValNodes, hOutCheck⟩ := except_bind_ok_c2a hRest1
  have ⟨hOutLenList, hOutEach⟩ := checkOutputsRelated_props hOutCheck
  have hOutSz : adesc.outputs.size = cdesc.outputs.size := by simpa [Array.length_toList] using hOutLenList
  have hDims : ∀ oi : Fin cdesc.outputs.size,
      (adesc.outputs[oi.val]'(hOutSz.symm ▸ oi.isLt)).dims = cdesc.outputs[oi].dims := fun oi =>
    (hOutEach oi.val (by simp [hOutSz]) (by simp)).2
  refine ⟨hOutSz, hDims, hNormImpl, fun env ysCore hEnvNeNormCond hEvalOut => ?_⟩
  have hExtCore' := hExtCore
  unfold extractMultiCoreDag? at hExtCore'
  split at hExtCore'; · cases hExtCore'
  cases hInExt : extractDagInputsLogical g.inputs.toList with
  | none => simp [hInExt] at hExtCore'
  | some inPair =>
    rcases inPair with ⟨inps, shs⟩
    cases inps with | nil => simp [hInExt] at hExtCore' | cons in0 restInps =>
    cases shs with | nil => simp [hInExt] at hExtCore' | cons sh0 restShs =>
    rw [hInExt] at hExtCore'; dsimp only at hExtCore'
    let inpsL := in0 :: restInps
    let shsL := sh0 :: restShs
    cases hNdExt : extractCoreDagNodes true (dagInputLogicalShapeEnv inpsL shsL) [] []
        { in0Id := in0.id, in0Dims := in0.dims } (maxGraphValueId g + 1) g.nodes.toList with
    | none => rw [hNdExt] at hExtCore'; cases hExtCore'
    | some sext =>
      rcases sext with ⟨cNodes, sEnvFinal, constEnvFinal, aliasFinal, matFinal, nextSynthFinal⟩
      rw [hNdExt] at hExtCore'; dsimp only at hExtCore'
      split at hExtCore'; · cases hExtCore'
      rename_i hNonEmptyCov
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hNonEmptyCov
      cases hOutsExt : resolveCoreOutputs (dagInputLogicalShapeEnv inpsL shsL) sEnvFinal aliasFinal cNodes nextSynthFinal g.outputs.toList with
      | none => rw [hOutsExt] at hExtCore'; cases hExtCore'
      | some outTriple =>
        rcases outTriple with ⟨copyNodes, cOuts, nextSynthOut⟩
        rw [hOutsExt] at hExtCore'; simp only [Option.some.injEq] at hExtCore'
        have hCdescEq : cdesc = {
            inputs := inpsL.toArray, inputShapes := shsL.toArray,
            nodes := (cNodes ++ copyNodes).toArray, outputs := cOuts.toArray } := hExtCore'.symm
        have hCdescInps : cdesc.inputs.toList = inpsL := by rw [hCdescEq]
        have hCdescShs : cdesc.inputShapes.toList = shsL := by rw [hCdescEq]
        have hCdescNodes : cdesc.nodes.toList = cNodes ++ copyNodes := by rw [hCdescEq]
        have hCdescOuts : cdesc.outputs.toList = cOuts := by rw [hCdescEq]
        unfold evalCoreFp16Outputs evalGraphOutputs evalGraph at hEvalOut
        rw [inputShapesMatch_lift] at hEvalOut
        cases hInMatch : inputShapesMatch env g.inputs.toList with
        | false => simp [hInMatch] at hEvalOut
        | true =>
          simp only [hInMatch, ↓reduceIte] at hEvalOut
          cases hEvNodes : evalNodes coreFp16QuantSem (liftFp16Env env) g.nodes.toList with
          | none => simp [hEvNodes] at hEvalOut
          | some qEnvFinal =>
            simp only [hEvNodes] at hEvalOut
            cases hLuQ : lookupAll qEnvFinal g.outputs.toList with
            | none => simp [hLuQ] at hEvalOut
            | some qOuts =>
              simp only [hLuQ, Option.bind_some] at hEvalOut
              let cEnvFinal := unliftFp16Env qEnvFinal
              have ⟨hYsLen, hYsEach⟩ := lookupAll_props (lookupAll_unlift_eq hLuQ hEvalOut)
              have ⟨_, hShLen, hInNodup, hShLog, hEnvOk, hRawMem, hInTyped⟩ :=
                extractDagInputsLogical_props hInExt
              have hUnlLift : unliftFp16Env (liftFp16Env env) = env := unliftFp16Env_lift env
              have hMat0Valid : CoreMatStateValid (maxGraphValueId g + 1) (maxGraphValueId g + 1)
                  (dagInputLogicalShapeEnv inpsL shsL) [] env { in0Id := in0.id, in0Dims := in0.dims } :=
                ⟨⟨sh0, by simp [inpsL, shsL, dagInputLogicalShapeEnv, lookupLogicalShape]⟩,
                 (fun _ h => by cases h), (fun _ _ _ h => by simp [lookupMatConst] at h)⟩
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
                    rw [hCdescNodes, hCdescOuts] at hNeed
                    cases hf : dagNormFreeAux [] (cOuts.map (·.id)) (cNodes ++ copyNodes) with
                    | true => rfl
                    | false => simp [hf] at hNeed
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
                    (dagNodesNormOk_of_dagNodesAllCovered hNonEmptyCov.2) (fun _ h => h) hInNormed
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
                | _ => simp at hcnPred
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
                hRelFinal _ _ (hOutEach oi.val (by simp [hOutSz]) (by simp)).1 _ tOut htOut
              have hOutSpecEq : cOuts[oi.val]'(by rw [← hCdescOuts]; simp) = cdesc.outputs[oi] := by
                simp only [Fin.getElem_fin, ← Array.getElem_toList, hCdescOuts]
              obtain ⟨cOutVal2, yVal2, hOutLog2, hyLog2, hExt2, hFin2, hPix2⟩ :=
                hOutsValEq oi.val (by rw [← hCdescOuts]; simp) (by rw [← hOutsLen, ← hCdescOuts]; simp)
              generalize hCoEq : cOuts[oi.val]'(by rw [← hCdescOuts]; simp) = cO at hOutSpecEq hOutLog2 hyLog2 hExt2 hPix2
              subst hOutSpecEq
              have hYLookupI := hYsEach oi.val (hLen.symm ▸ oi.isLt) (by rw [← hOutsLen, ← hCdescOuts]; simp)
              have hCOutEq : cOutVal2 = cOutVal := Option.some.inj (hExt2.symm.trans hOutEnvExt)
              have hYEq : yVal2 = ysCore[oi.val]'(hLen.symm ▸ oi.isLt) := Option.some.inj (hFin2.symm.trans hYLookupI)
              subst hCOutEq
              have hyLogCore : logicalToDims? (ysCore[oi.val]'(hLen.symm ▸ oi.isLt)).shape = some cdesc.outputs[oi].dims :=
                hYEq ▸ hyLog2
              have hEvalGet : adesc.eval (extractMultiDagAne_valid hExtAne) xs oiA = tOut := by
                have hEvalTensor : adesc.evalTensor xs oiA = some tOut := by
                  unfold MultiDagAneDesc.evalTensor; rw [hEvDag]; dsimp only; rw [htOut]; simp
                unfold MultiDagAneDesc.eval; simp [hEvalTensor]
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
  | none => simp [hExtAne] at hVal'
  | some _ =>
    have hDag : MultiDagAneProgram aneProg := by simp [MultiDagAneProgram, hExtAne]
    obtain ⟨hOutSz, hDims, hNormImpl, hRun⟩ :=
      validateCoreToAne_multi_sound_desc g aneProg (multiCoreDagDesc g hCore)
        (multiDagAneDesc aneProg hDag) hExtCore (Option.some_get hDag).symm hVal
    exact ⟨hDag, hOutSz, hDims, hNormImpl, hRun⟩

private theorem extractCoreDagNode_false_to_true
    {env : CoreShapeEnv} {cEnv : CoreConstEnv} {aEnv : CoreAliasEnv}
    {mat : CoreMatState} {nextSynthId : ValueId} {nd : IRNode CoreOp} {res}
    (h : extractCoreDagNode false env cEnv aEnv mat nextSynthId nd = some res) :
    extractCoreDagNode true env cEnv aEnv mat nextSynthId nd = some res := by
  unfold extractCoreDagNode at h ⊢
  generalize nd.outputs.toList = outs at h ⊢
  rcases outs with _ | ⟨⟨outId, outTy⟩, _ | _⟩
  · cases h
  · dsimp only at h ⊢
    cases hd : parseDims4D? outTy.shape with
    | some outDims =>
      have ⟨hsh, hpos⟩ := parseDims4D_props hd
      have hIf : (if false = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) =
          (if true = true then logicalToDims? outTy.shape.toList else some outDims) :=
        hd.trans (hsh ▸ logicalToDims_of_4D hpos).symm
      rw [← hIf]; exact h
    | none =>
      have ⟨hf, h⟩ := option_ite_none_some h
      rw [ite_eq_right (by rw [hf]; exact Bool.false_ne_true)]
      generalize nd.op = ndOp at h ⊢
      cases ndOp with
      | const payload => cases payload <;> exact h
      | dequantize _ => exact h
      | _ =>
        dsimp only at h
        have ⟨_, h⟩ := option_ite_none_some h
        rw [ite_eq_right Bool.false_ne_true, hd] at h; cases h
  · cases h

private theorem extractCoreDagNodes_false_to_true :
    ∀ {env : CoreShapeEnv} {cEnv : CoreConstEnv} {aEnv : CoreAliasEnv}
      {mat : CoreMatState} {nextSynthId : ValueId} {nds : List (IRNode CoreOp)} {res},
      extractCoreDagNodes false env cEnv aEnv mat nextSynthId nds = some res →
      extractCoreDagNodes true env cEnv aEnv mat nextSynthId nds = some res
  | _, _, _, _, _, [], _, h => h
  | env, cEnv, aEnv, mat, nextSynthId, nd :: rest, _, h => by
    unfold extractCoreDagNodes at h ⊢
    cases h1 : extractCoreDagNode false env cEnv aEnv mat nextSynthId nd with
    | none => simp [h1] at h
    | some s1 =>
      rcases s1 with ⟨c1, e1, ce1, ae1, m1, n1⟩
      simp only [h1] at h; rw [extractCoreDagNode_false_to_true h1]; dsimp only
      cases h2 : extractCoreDagNodes false e1 ce1 ae1 m1 n1 rest with
      | none => simp [h2] at h
      | some s2 =>
        simp only [h2] at h; rw [extractCoreDagNodes_false_to_true h2]; exact h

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
      ∀ p ∈ envFinal, p.2.1 = [1, p.2.2.c, p.2.2.h, p.2.2.w]
  | _, _, _, _, _, _, _, _, _, _, [], _, hAll, h => by cases h; exact hAll
  | env, _, cEnv, _, aEnv, _, mat, _, nextSynthId, _, nd :: rest, _, hAll, h => by
    unfold extractCoreDagNodes at h
    cases h1 : extractCoreDagNode false env cEnv aEnv mat nextSynthId nd with
    | none => simp [h1] at h
    | some s1 =>
      rcases s1 with ⟨_, e1, ce1, ae1, m1, n1⟩; simp only [h1] at h
      cases h2 : extractCoreDagNodes false e1 ce1 ae1 m1 n1 rest with
      | none => simp [h2] at h
      | some s2 =>
        rcases s2 with ⟨_, _, _, _, _, _⟩
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact extractCoreDagNodes_false_all4d (extractCoreDagNode_false_all4d hAll h1) h2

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
  split at h; · cases h
  rename_i hsz
  cases hOuts : g.outputs.toList with
  | nil => simp [hOuts] at h
  | cons outId orest =>
    cases orest with | cons _ _ => simp [hOuts] at h | nil =>
    simp only [hOuts] at h
    cases hIn : extractDagInputs g.inputs.toList with
    | none => simp [hIn] at h
    | some inps =>
      cases inps with | nil => simp [hIn] at h | cons in0 restInps =>
      rw [hIn] at h; dsimp only at h
      cases hNd : extractCoreDagNodes false
          (dagInputLogicalShapeEnv (in0 :: restInps) ((in0 :: restInps).map fun i => [1, i.dims.c, i.dims.h, i.dims.w]))
          [] [] { in0Id := in0.id, in0Dims := in0.dims } (maxGraphValueId g + 1) g.nodes.toList with
      | none => rw [hNd] at h; cases h
      | some sext =>
        rcases sext with ⟨cNodes, envFinal, cEnvFinal, aliasFinal, matFinal, nextSynthF⟩
        rw [hNd] at h; dsimp only at h
        split at h; · cases h
        rename_i hCov
        cases hRes : resolveCoreOutputs
            (dagInputLogicalShapeEnv (in0 :: restInps) ((in0 :: restInps).map fun i => [1, i.dims.c, i.dims.h, i.dims.w]))
            envFinal aliasFinal cNodes nextSynthF [outId] with
        | none => rw [hRes] at h; cases h
        | some triple =>
          rcases triple with ⟨copyNodes, outs, nidF⟩
          rw [hRes] at h
          cases outs with | nil => simp at h | cons outSpec orest2 =>
          cases orest2 with | cons _ _ => simp at h | nil =>
          dsimp only at h
          split at h; · cases h
          rename_i hNotNeed
          exact ⟨outId, in0, restInps, cNodes, copyNodes, envFinal, cEnvFinal, aliasFinal, matFinal,
            nextSynthF, nidF, outSpec, hsz, rfl, rfl, hNd,
            Bool.eq_false_iff.mpr hCov, hRes, Bool.eq_false_iff.mpr hNotNeed,
            (Option.some.inj h).symm⟩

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
  unfold evalCoreFp16Outputs evalGraphOutputs evalGraph at hEval
  rw [inputShapesMatch_lift] at hEval
  cases hInMatch : inputShapesMatch env g.inputs.toList with
  | false => simp [hInMatch] at hEval
  | true =>
    simp only [hInMatch, ↓reduceIte] at hEval
    cases hEvNodes : evalNodes coreFp16QuantSem (liftFp16Env env) g.nodes.toList with
    | none => simp [hEvNodes] at hEval
    | some qEnvF =>
      simp only [hEvNodes, hOuts, lookupAll] at hEval
      cases hqOut : qEnvF outId with
      | none => simp [hqOut] at hEval
      | some qv =>
        simp only [hqOut, Option.bind_some, unliftFp16Tensors?] at hEval
        cases huOut : unliftFp16Tensor? qv with
        | none => simp [huOut] at hEval
        | some yv =>
          simp only [huOut, Option.some.injEq, List.cons.injEq, and_true] at hEval; subst hEval
          have hcOut : unliftFp16Env qEnvF outId = some yv := by unfold unliftFp16Env; rw [hqOut]; exact huOut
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
              by simp [inpsL, inShapes, dagInputLogicalShapeEnv, lookupLogicalShape]⟩,
             (fun _ h => by cases h), (fun _ _ _ h => by simp [lookupMatConst] at h)⟩
          obtain ⟨_, _, _, hTypedF, _⟩ := evalCoreNodes_quant_satisfies
            (Nat.le_refl _) (fun nd hnd => Nat.lt_succ_of_le (maxGraphValueId_ge_node hnd))
            hInShapeLt (fun p hm => logicalToDims_pos (hEnvOk p hm))
            (by rw [hUnlLift]; exact hInTyped hInMatch) (fun _ _ _ hl => by cases hl)
            (coreQuantEnvTyped_nil _) (by rw [hUnlLift]; exact coreAliasEnvValid_nil _ _) hMat0Valid
            (fun _ _ => by rw [hUnlLift]) hNd hEvNodes
          unfold resolveCoreOutputs at hRes
          cases hLu : lookupLogicalShape envFinal outId with
          | none => simp [hLu] at hRes
          | some entry =>
            rcases entry with ⟨outLog, d⟩; simp only [hLu] at hRes
            split at hRes; · cases hRes
            simp only [resolveCoreOutputs] at hRes
            have hdEq : outSpec.dims = d := by
              split at hRes
              · simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hRes
                rcases hRes with ⟨_, ⟨rfl, _⟩, _⟩; rfl
              · simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hRes
                rcases hRes with ⟨_, ⟨rfl, _⟩, _⟩; rfl
            obtain ⟨tF, htEnv, htSh, _⟩ := hTypedF outId outLog d hLu
            cases Option.some.inj (hcOut.symm.trans htEnv)
            have hLog4d : ∀ {e : CoreShapeEnv} {v l d'},
                (∀ p ∈ e, p.2.1 = [1, p.2.2.c, p.2.2.h, p.2.2.w]) →
                lookupLogicalShape e v = some (l, d') → l = [1, d'.c, d'.h, d'.w] := by
              intro e; induction e with
              | nil => intro _ _ _ _ hl; cases hl
              | cons p _ ih =>
                intro v l d' hall hl; unfold lookupLogicalShape at hl
                split at hl
                · cases hl; exact hall p (List.mem_cons_self ..)
                · exact ih (fun q hq => hall q (List.mem_cons_of_mem _ hq)) hl
            rw [hdEq, htSh]; exact hLog4d hAll4dF hLu

theorem coreInputSurfacesLogicalList_4d :
    ∀ (inps : List DagAneInput) (env : Env UInt16),
      (∀ inp ∈ inps, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w) →
      coreInputSurfacesLogicalList inps (inps.map fun i => [1, i.dims.c, i.dims.h, i.dims.w]) env =
        coreInputSurfacesList inps env
  | [], _, _ => rfl
  | inp :: rest, env, hPos => by
    have h0 := hPos inp (List.mem_cons_self ..)
    have hRest := coreInputSurfacesLogicalList_4d rest env (fun q hq => hPos q (List.mem_cons_of_mem _ hq))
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
  refine ⟨congrArg some (by congr 1; exact Array.toList_inj.mp (by simp)), ?_⟩
  simpa [MultiCoreDagDesc.needsInputNeNorm] using hNeedF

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
  split at h; · cases h
  rename_i hsz
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hsz
  have hSzSingle : (ane.graph.nodes.size < 1 || ane.graph.inputs.size < 1 || ane.graph.inputs.size > 3) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨⟨hsz.1.1.1, hsz.1.1.2⟩, hsz.1.2⟩
  simp only [hSzSingle, Bool.false_eq_true, ↓reduceIte]
  cases hi : extractDagInputs ane.graph.inputs.toList with
  | none => simp [hi] at h
  | some inps =>
    simp only [hi] at h
    cases hn : extractDagNodes (dagInputShapeEnv inps) ane.graph.nodes.toList with
    | none => simp [hn] at h
    | some pair =>
      rcases pair with ⟨dNodes, envFinal⟩; simp only [hn] at h
      cases ho : extractDagOutputs (dagInputShapeEnv inps) envFinal ane.graph.outputs.toList with
      | none => simp [ho] at h
      | some outs =>
        simp only [ho, Option.some.injEq] at h; subst h
        have hRawLen1 : ane.graph.outputs.toList.length = 1 :=
          (extractDagOutputs_ids ho).1.symm.trans (by simpa using hSz1)
        cases hRaw : ane.graph.outputs.toList with
        | nil => simp [hRaw] at hRawLen1
        | cons outId rest =>
          cases rest with | cons _ _ => simp [hRaw] at hRawLen1 | nil =>
          rw [hRaw] at ho; unfold extractDagOutputs at ho
          split at ho; · cases ho
          rename_i hNotIn0
          cases hLu : lookupShape envFinal outId with
          | none => simp [hLu] at ho
          | some outDims =>
            simp only [hLu, extractDagOutputs, Option.some.injEq] at ho; subst ho
            have hNeedF : dagNeedsInputNeNorm dNodes [outId] = false := by
              simpa [MultiDagAneDesc.needsInputNeNorm] using hNoNorm
            simp [hn, hNeedF, hNotIn0, hLu]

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
  have hMultiCore : MultiCoreDagGraph g := by simp [MultiCoreDagGraph, hExtMultiCore]
  have hMultiCoreDesc : multiCoreDagDesc g hMultiCore = {
      inputs := (coreDagDesc g hCore).inputs
      inputShapes := (coreDagDesc g hCore).inputs.map fun i => [1, i.dims.c, i.dims.h, i.dims.w]
      nodes := (coreDagDesc g hCore).nodes
      outputs := #[{ id := (coreDagDesc g hCore).outId, dims := (coreDagDesc g hCore).outDims }]
    } := by unfold multiCoreDagDesc; simp [hExtMultiCore]
  have h0Lt : 0 < (multiCoreDagOuts g hMultiCore).size := by simp [multiCoreDagOuts, hMultiCoreDesc]
  refine ⟨hMultiCore, h0Lt, hMultiCoreDesc, by rw [hMultiCoreDesc]; exact hNoNormCore,
    by simp [multiCoreDagOuts, hMultiCoreDesc], fun env => ?_⟩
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
    rw [hOutSz]; simp [multiCoreDagOuts, hMultiCoreDesc]
  have hExtMultiAne : extractMultiDagAne? aneProg = some (multiDagAneDesc aneProg hMultiDag) :=
    (Option.some_get hMultiDag).symm
  have hExtSingleAne := extractMultiDagAne_to_single hExtMultiAne hNoDon hOutSz1 hNoNormMA
  have hDag : DagAneProgram aneProg := by simp [DagAneProgram, hExtSingleAne]
  have hSingleAneDesc : dagAneDesc aneProg hDag = {
      inputs := (multiDagAneDesc aneProg hMultiDag).inputs
      nodes := (multiDagAneDesc aneProg hMultiDag).nodes
      outId := ((multiDagAneDesc aneProg hMultiDag).outputs[0]'(hOutSz1.symm ▸ Nat.zero_lt_one)).id
      outDims := ((multiDagAneDesc aneProg hMultiDag).outputs[0]'(hOutSz1.symm ▸ Nat.zero_lt_one)).dims
    } := by unfold dagAneDesc; simp [hExtSingleAne]
  have hDim : dagAneOutDims aneProg hDag = coreDagOutDims g hCore := by
    unfold dagAneOutDims coreDagOutDims; rw [hSingleAneDesc]
    simpa [multiCoreDagOuts, hMultiCoreDesc] using hDims ⟨0, h0Lt⟩
  refine ⟨hDag, hDim, fun env yCore hEval => ?_⟩
  obtain ⟨xsM, _, hSurfs, _, _, hOutAll⟩ :=
    hRun env [yCore] (fun hT => absurd (hNoNormMC.symm.trans hT) Bool.false_ne_true) hEval
  have hInEq : (dagAneDesc aneProg hDag).inputs = (multiDagAneDesc aneProg hMultiDag).inputs := by rw [hSingleAneDesc]
  have hInSzEq := congrArg Array.size hInEq
  have hInElemEq : ∀ (j : Nat) (hj1 : j < (dagAneDesc aneProg hDag).inputs.size)
      (hj2 : j < (multiDagAneDesc aneProg hMultiDag).inputs.size),
      (multiDagAneDesc aneProg hMultiDag).inputs[j]'hj2 = (dagAneDesc aneProg hDag).inputs[j]'hj1 := fun j hj1 hj2 => by
    have hG := congrArg (fun l : List DagAneInput => l[j]?) (congrArg Array.toList hInEq.symm)
    simpa [Array.getElem?_toList, getElem?_pos, hj1, hj2] using hG
  let xs : DagAneInputs aneProg hDag := fun i =>
    (congrArg DagAneInput.dims (hInElemEq i.val i.isLt (hInSzEq ▸ i.isLt))) ▸ xsM ⟨i.val, hInSzEq ▸ i.isLt⟩
  have hSurfsEq : coreInputSurfaces g hCore env = some (dagAneInputSurfaces aneProg hDag xs) := by
    rw [← hMC env, hSurfs]; congr 1
    unfold dagAneInputSurfaces DagAneDesc.inputSurfaces MultiDagAneDesc.inputSurfaces
    apply Array.ext (by simp [hInSzEq])
    intro j _ _; simp only [Array.getElem_ofFn, xs]; exact (surfaceOf_eq_cast _ _).symm
  obtain ⟨_, hElem0⟩ := hOutAll ⟨0, h0Lt⟩
  have hsh := extractCoreDag_out_shape_4d (Option.some_get hCore).symm hEval
  refine ⟨xs, hsh, hSurfsEq, fun ch r col => ?_⟩
  have hE := hElem0 ⟨ch.val, by simpa [hOutSpec0, coreDagOutDims, hDim] using ch.isLt⟩
    ⟨r.val, by simpa [hOutSpec0, coreDagOutDims, hDim] using r.isLt⟩
    ⟨col.val, by simpa [hOutSpec0, coreDagOutDims, hDim] using col.isLt⟩
  have hInitEq : initDagEnv (dagAneDesc aneProg hDag) xs =
      initMultiDagEnv (multiDagAneDesc aneProg hMultiDag) xsM := by
    unfold initDagEnv initMultiDagEnv
    exact List.ext_getElem (by simp [hInSzEq]) fun j _ _ => by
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
      | none => simp [hRunN] at hEv1
      | some envF =>
        simp only [hRunN, Fin.getElem_fin] at hEv1 ⊢; rw [← hIdEq]
        cases hLu : lookupDagVal envF (dagAneDesc aneProg hDag).outId with
        | none => simp [hLu] at hEv1
        | some dv =>
          rcases dv with ⟨d, t⟩; simp only [hLu] at hEv1 ⊢
          split at hEv1
          · rename_i hd1; cases hEv1
            rw [dite_eq_left_of_eq_true (eq_true (hd1.trans hDEq))]
            have hCast : ∀ {d1 d2 d3 : TensorDims} (h1 : d1 = d2) (h2 : d2 = d3) (tv : Tensor UInt16 d1),
                (h1.trans h2) ▸ tv = h2 ▸ (h1 ▸ tv) := by intro _ _ _ h1 h2 tv; subst h1; subst h2; rfl
            exact congrArg some (hCast hd1 hDEq t)
          · cases hEv1
    have hGet1 : ((dagAneDesc aneProg hDag).evalTensor xs).get
        ((dagAneDesc aneProg hDag).evalTensor_isSome (dagAneDesc_valid aneProg hDag) xs) = t1 := by simp [hEv1]
    have hGet2 : ((multiDagAneDesc aneProg hMultiDag).evalTensor xsM ⟨0, hOutSz.symm ▸ h0Lt⟩).get
        ((multiDagAneDesc aneProg hMultiDag).evalTensor_isSome (multiDagAneDesc_valid aneProg hMultiDag)
          xsM ⟨0, hOutSz.symm ▸ h0Lt⟩) = hDEq ▸ t1 := by simp [hEv2]
    change (((dagAneDesc aneProg hDag).evalTensor xs).get _ ch r col) =
      (((multiDagAneDesc aneProg hMultiDag).evalTensor xsM ⟨0, hOutSz.symm ▸ h0Lt⟩).get _
        ⟨ch.val, hDEq ▸ ch.isLt⟩ ⟨r.val, hDEq ▸ r.isLt⟩ ⟨col.val, hDEq ▸ col.isLt⟩)
    rw [hGet1, hGet2, tensor_cast_apply hDEq t1]
    rfl
  rw [hSemEq, hE]
  congr 1; apply Fin.ext; simp [flatIdx4D, hOutSpec0, coreDagOutDims]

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
  cases hext : extractMultiCoreDag? g <;> simp [hext] at hVal ⊢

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
    simpa [oiA, coreDagOutDims, hOutSpec0] using hDims ⟨0, h0Lt⟩
  refine ⟨(multiDagAneDesc aneProg hMultiDag).inputSurfaces xs, yHwx, hSurfs, hRun, hsh, fun ch r col => ?_⟩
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
