module

public import Vane.Proofs.CoreToHwx.Validate
import Vane.Proofs.ProofHelpers
import Vane.Proofs.CoreToHwx.Common

public section

/-!
# CoreToHwx `SynOk`

Static-surface congruence, `SynOk` postcondition, extract shape-match eliminators.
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

@[expose] def coreToHwx_CoreNodeSynOk (allNodes : List DagAneNode) : DagAneNode → Prop
  | .unary _ _ _ op => op.Valid
  | .neConv _ _ _ _ _ _ _ _ _ _ _ _ _ act _ _ _ => act.Valid
  | .neConvQuant _ _ _ _ _ _ _ _ _ _ act => act.Valid
  | .matmulJoin inIds _ _ _ _ _ => ∀ v ∈ inIds, ∃ a b h m k n m0 tm sc, DagAneNode.neMatmul a b v h m k n m0 tm sc ∈ allNodes
  | _ => True

@[expose] def coreToHwx_SynOkPost (allowLogical : Bool) (env env' : CoreShapeEnv) (cNodes1 : List DagAneNode) : Prop :=
  (∀ cn ∈ cNodes1, coreToHwx_CoreNodeSynOk cNodes1 cn) ∧
  (env' = env ∨ ∃ (outId : ValueId) (outTy : TensorType) (outDims : TensorDims),
    (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) = some outDims ∧
    env' = (outId, outTy.shape.toList, outDims) :: env)

@[expose] def coreToHwx_EnvValNormed (cEnv : Env UInt16) (v : ValueId) : Prop :=
  ∀ t, cEnv v = some t → ∀ idx, neNorm (t.data idx) = t.data idx

@[expose] def coreToHwx_TransposeOutNormed (cEnvExt : Env UInt16) : DagAneNode → Prop
  | .transpose _ outId _ _ perm => perm ≠ #[0, 1, 2, 3] → coreToHwx_EnvValNormed cEnvExt outId
  | _ => True

private theorem lookupDagVal_ofFn_nodup :
    ∀ {n : Nat} (f : Fin n → DagAneInput) (g : (i : Fin n) → Tensor UInt16 (f i).dims),
      (List.ofFn fun i : Fin n => (f i).id).Nodup →
      ∀ (i : Fin n),
        lookupDagVal (List.ofFn fun j : Fin n => ((f j).id, (⟨(f j).dims, g j⟩ : DagVal))) (f i).id =
          some ⟨(f i).dims, g i⟩ := by
  intro n; induction n with
  | zero => intro _ _ _ i; exact i.elim0
  | succ _ ih =>
    intro f g hNd i
    rw [List.ofFn_succ, List.nodup_cons] at hNd
    refine Fin.cases ?_ ?_ i
    · simp only [List.ofFn_succ, lookupDagVal, beq_self_eq_true, ↓reduceIte]
    · intro k
      have hNe : ((f 0).id == (f k.succ).id) = false := by
        cases hb : ((f 0).id == (f k.succ).id)
        · rfl
        · exact absurd (List.mem_ofFn.mpr ⟨k, (beq_iff_eq.mp hb).symm⟩) hNd.1
      simp only [List.ofFn_succ, lookupDagVal, hNe, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun j => f j.succ) (fun j => g j.succ) hNd.2 k

private theorem insertStaticByAlign_map :
    ∀ {x1 x2 : DagAneInput} {ys1 ys2 : List DagAneInput},
      (x1.dims, x1.staticData?) = (x2.dims, x2.staticData?) →
      ys1.map (fun x => (x.dims, x.staticData?)) = ys2.map (fun x => (x.dims, x.staticData?)) →
      (insertStaticByAlign x1 ys1).map (fun x => (x.dims, x.staticData?)) =
        (insertStaticByAlign x2 ys2).map (fun x => (x.dims, x.staticData?)) := by
  intro x1 x2 ys1 ys2 hx hys
  induction ys1 generalizing ys2 with
  | nil =>
    cases ys2 with
    | nil => simp [insertStaticByAlign, hx]
    | cons _ _ => cases hys
  | cons y1 r1 ih =>
    cases ys2 with
    | nil => cases hys
    | cons y2 r2 =>
      simp only [List.map_cons, List.cons.injEq] at hys
      have hxD : x1.dims = x2.dims := congrArg Prod.fst hx
      have hyD : y1.dims = y2.dims := congrArg Prod.fst hys.1
      dsimp only [insertStaticByAlign]
      rw [hxD, hyD]
      split
      · simp [hx, hys.1, hys.2]
      · simp [hys.1, ih hys.2]

private theorem sortStaticByAlign_map :
    ∀ {l1 l2 : List DagAneInput},
      l1.map (fun x => (x.dims, x.staticData?)) = l2.map (fun x => (x.dims, x.staticData?)) →
      (sortStaticByAlign l1).map (fun x => (x.dims, x.staticData?)) =
        (sortStaticByAlign l2).map (fun x => (x.dims, x.staticData?)) := by
  intro l1; induction l1 with
  | nil => intro l2 h; cases l2 with | nil => rfl | cons _ _ => cases h
  | cons x1 r1 ih =>
    intro l2 h; cases l2 with | nil => cases h | cons x2 r2 =>
    simp only [List.map_cons, List.cons.injEq] at h
    exact insertStaticByAlign_map h.1 (ih h.2)

private theorem layoutStaticSlotsAux_map :
    ∀ {l1 l2 : List DagAneInput} (curOff : Nat),
      l1.map (fun x => (x.dims, x.staticData?)) = l2.map (fun x => (x.dims, x.staticData?)) →
      let r1 := layoutStaticSlotsAux curOff l1
      let r2 := layoutStaticSlotsAux curOff l2
      r1.1.map (fun p => ((p.1.dims, p.1.staticData?), p.2)) =
        r2.1.map (fun p => ((p.1.dims, p.1.staticData?), p.2)) ∧ r1.2 = r2.2 := by
  intro l1; induction l1 with
  | nil => intro l2 curOff h; cases l2 with | nil => exact ⟨rfl, rfl⟩ | cons _ _ => cases h
  | cons x1 r1 ih =>
    intro l2 curOff h; cases l2 with | nil => cases h | cons x2 r2 =>
    simp only [List.map_cons, List.cons.injEq] at h
    have hxD : x1.dims = x2.dims := congrArg Prod.fst h.1
    dsimp only [layoutStaticSlotsAux]
    rw [hxD]
    have ⟨hRest1, hRest2⟩ := ih (Vane.Binary.alignUp curOff (staticSlotAlign x2.dims) + surfSpan x2.dims) h.2
    exact ⟨by simp [h.1, hRest1], hRest2⟩

private theorem staticSlotWordAt_congr {a b : DagAneInput} (hd : a.dims = b.dims) (hs : a.staticData? = b.staticData?)
    (slotOff byteOff : Nat) : staticSlotWordAt a slotOff byteOff = staticSlotWordAt b slotOff byteOff := by
  unfold staticSlotWordAt; rw [hd, hs]

private theorem staticSlotsWordAt_congr :
    ∀ {s1 s2 : List (DagAneInput × Nat)} (byteOff : Nat),
      s1.map (fun p => ((p.1.dims, p.1.staticData?), p.2)) =
        s2.map (fun p => ((p.1.dims, p.1.staticData?), p.2)) →
      staticSlotsWordAt s1 byteOff = staticSlotsWordAt s2 byteOff := by
  intro s1; induction s1 with
  | nil => intro s2 _ h; cases s2 with | nil => rfl | cons _ _ => cases h
  | cons p1 r1 ih =>
    intro s2 byteOff h; cases s2 with | nil => cases h | cons p2 r2 =>
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    rcases h with ⟨⟨⟨hd, hs⟩, hoff⟩, hrest⟩
    dsimp only [staticSlotsWordAt]
    rw [hoff, staticSlotWordAt_congr hd hs p2.2 byteOff, ih byteOff hrest]

theorem encodeStaticConstSurfaceBytes_congr {l1 l2 : List DagAneInput}
    (h : l1.map (fun x => (x.dims, x.staticData?)) = l2.map (fun x => (x.dims, x.staticData?))) :
    encodeStaticConstSurfaceBytes l1 = encodeStaticConstSurfaceBytes l2 := by
  unfold encodeStaticConstSurfaceBytes layoutStaticSlots
  have ⟨hSlots, hTot⟩ := layoutStaticSlotsAux_map 0 (sortStaticByAlign_map h)
  rcases hL1 : layoutStaticSlotsAux 0 (sortStaticByAlign l1) with ⟨s1, tot1⟩
  rcases hL2 : layoutStaticSlotsAux 0 (sortStaticByAlign l2) with ⟨s2, tot2⟩
  rw [hL1, hL2] at hSlots hTot
  dsimp only at hSlots hTot ⊢
  subst hTot
  congr 1
  apply Array.ext (by simp only [Array.size_ofFn])
  intro i hi1 hi2
  simp only [Array.getElem_ofFn, staticSlotsWordAt_congr _ hSlots]

theorem packStaticConstSurface_congr {l1 l2 : List DagAneInput}
    (h : l1.map (fun x => (x.dims, x.staticData?)) = l2.map (fun x => (x.dims, x.staticData?))) :
    packStaticConstSurface l1 = packStaticConstSurface l2 := by
  unfold packStaticConstSurface; rw [encodeStaticConstSurfaceBytes_congr h]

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

theorem coreToHwx_lookupLogicalShape_dagInputLogicalShapeEnv_of_nodup :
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

theorem coreToHwx_checkOutputsRelated_props {rel : List (ValueId × ValueId)} :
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

theorem coreToHwx_lookupAll_props {α : Type} {env : Env α} :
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

theorem coreToHwx_initMultiDagEnv_shapesMatch_c2a (desc : MultiDagAneDesc) (xs : desc.Inputs) :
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
  rw [hToList] at hl; exact hAux (fun i => desc.inputs[i]) (fun i => dagInputTensor desc.inputs xs i) v d hl

private theorem lookupDagVal_initMultiDagEnv_of_nodup (adesc : MultiDagAneDesc) (xs : adesc.Inputs)
    (hAInNd : (adesc.inputs.toList.map (·.id)).Nodup) (i : Fin adesc.inputs.size) :
    lookupDagVal (initMultiDagEnv adesc xs) adesc.inputs[i].id =
      some ⟨adesc.inputs[i].dims, dagInputTensor adesc.inputs xs i⟩ := by
  have hNdOfFn : (List.ofFn fun j : Fin adesc.inputs.size => adesc.inputs[j].id).Nodup :=
    (List.ext_getElem (by simp only [List.length_ofFn, List.length_map, Array.length_toList])
      fun _ _ _ => by simp only [List.getElem_ofFn, List.getElem_map, Array.getElem_toList, Fin.getElem_fin] :
      (List.ofFn fun j : Fin adesc.inputs.size => adesc.inputs[j].id) = adesc.inputs.toList.map (·.id)) ▸ hAInNd
  exact lookupDagVal_ofFn_nodup (fun j => adesc.inputs[j]) (fun j => dagInputTensor adesc.inputs xs j) hNdOfFn i

private theorem dagInputTensor_runtime_eq_of_nodup {inps : Array DagAneInput}
    (hNd : (inps.toList.map (·.id)).Nodup)
    (xs : (k : Fin (runtimeDagInputs inps).size) → Tensor UInt16 (runtimeDagInputs inps)[k].dims)
    {i : Fin inps.size} {k : Fin (runtimeDagInputs inps).size}
    (hEq : (runtimeDagInputs inps)[k] = inps[i]) :
    dagInputTensor inps xs i = hEq ▸ xs k := by
  have hMemRt : (runtimeDagInputs inps)[k] ∈ inps.toList.filter (!·.isStatic) := by
    have h : (runtimeDagInputs inps)[k] ∈ (runtimeDagInputs inps).toList :=
      Array.getElem_mem_toList k.isLt
    change (runtimeDagInputs inps)[k] ∈ (inps.filter (!·.isStatic)).toList at h
    rw [Array.toList_filter] at h
    exact h
  have hNotSt : inps[i].isStatic = false := by
    have h1 := (List.mem_filter.mp hMemRt).2
    rw [hEq] at h1
    cases hst : inps[i].isStatic
    · rfl
    · rw [hst] at h1; cases h1
  have hStNone : inps[i].staticData? = none := by
    cases hsd : inps[i].staticData? with
    | none => rfl
    | some _ => unfold DagAneInput.isStatic at hNotSt; rw [hsd] at hNotSt; cases hNotSt
  unfold dagInputTensor
  split
  · rename_i ws hsd; rw [hStNone] at hsd; cases hsd
  · rename_i hsd
    have hRtNd : ((runtimeDagInputs inps).toList.map (·.id)).Nodup := by
      rw [runtimeDagInputs, Array.toList_filter]
      exact hNd.sublist (List.Sublist.map _ List.filter_sublist)
    let j := ((inps.toList.take i.val).filter (!·.isStatic)).length
    have hEx := filter_not_static_getElem_of_false inps.toList i.val i.isLt (by rw [Array.getElem_toList]; exact hNotSt)
    have hjLt : j < (runtimeDagInputs inps).size := by
      rw [← Array.length_toList, runtimeDagInputs, Array.toList_filter]
      exact hEx.1
    have hJId : ((runtimeDagInputs inps).toList.map (·.id))[j]'(by rw [List.length_map, Array.length_toList]; exact hjLt) =
        ((runtimeDagInputs inps).toList.map (·.id))[k.val]'(by rw [List.length_map, Array.length_toList]; exact k.isLt) := by
      simp only [List.getElem_map, Array.getElem_toList]
      have h1 : (runtimeDagInputs inps)[j]'hjLt = (inps.toList.filter (!·.isStatic))[j]'hEx.1 := by
        rw [← Array.getElem_toList]; simp only [runtimeDagInputs, Array.toList_filter]
      rw [h1, hEx.2]; change inps[i].id = (runtimeDagInputs inps)[k].id; rw [hEq]
    have hjk : j = k.val := by
      by_cases hjeq : j = k.val
      · exact hjeq
      · exfalso
        have hPw := List.pairwise_iff_getElem.mp hRtNd
        rcases Nat.lt_or_gt_of_ne hjeq with hlt | hgt
        · exact hPw j k.val (by rw [List.length_map, Array.length_toList]; exact hjLt)
            (by rw [List.length_map, Array.length_toList]; exact k.isLt) hlt hJId
        · exact hPw k.val j (by rw [List.length_map, Array.length_toList]; exact k.isLt)
            (by rw [List.length_map, Array.length_toList]; exact hjLt) hgt hJId.symm
    have hFinEq : (⟨j, hjLt⟩ : Fin (runtimeDagInputs inps).size) = k := Fin.ext hjk
    have hCastEq : ∀ (k1 k2 : Fin (runtimeDagInputs inps).size) (hk : k1 = k2)
        (a : DagAneInput) (he1 : (runtimeDagInputs inps)[k1] = a)
        (he2 : (runtimeDagInputs inps)[k2] = a),
        he1 ▸ xs k1 = he2 ▸ xs k2 := by
      intro k1 k2 hk a he1 he2; subst hk; subst he2; rfl
    dsimp only
    exact hCastEq ⟨j, _⟩ k (Fin.ext hjk) inps[i] _ hEq

private theorem dagInputTensor_static_eq {inps : Array DagAneInput}
    (xs : (k : Fin (runtimeDagInputs inps).size) → Tensor UInt16 (runtimeDagInputs inps)[k].dims)
    {i : Fin inps.size} {ws : Array UInt16}
    (hSt : inps[i].staticData? = some ws) :
    dagInputTensor inps xs i = wordsToTensor inps[i].dims ws := by
  unfold dagInputTensor
  split
  · rename_i ws' hsd; rw [hSt] at hsd; cases hsd; rfl
  · rename_i hsd; rw [hSt] at hsd; cases hsd

theorem coreToHwx_validateCoreToAne_multi_inputs_aux
    {inps : List DagAneInput} {shs : List (List Nat)} {adesc : MultiDagAneDesc} {cdesc : MultiCoreDagDesc}
    {env cEnvFinal : Env UInt16} {relRt relSt : List (ValueId × ValueId)}
    (hCdescInps : cdesc.inputs.toList = inps)
    (hCdescShs : cdesc.inputShapes.toList = shs)
    (hShLen : shs.length = inps.length)
    (hShLog : ∀ (i : Nat) (hi : i < inps.length) (hs : i < shs.length), logicalToDims? shs[i] = some inps[i].dims)
    (hInNodup : (inps.map (·.id)).Nodup)
    (hInTyped : CoreEnvTyped (dagInputLogicalShapeEnv inps shs) env)
    (hPres0 : ∀ v logSh d, lookupLogicalShape (dagInputLogicalShapeEnv inps shs) v = some (logSh, d) → cEnvFinal v = env v)
    (hAInNd : (adesc.inputs.toList.map (·.id)).Nodup)
    (hMatchRt : matchInputs adesc.runtimeInputs.toList cdesc.inputs.toList = .ok relRt)
    (hMatchSt : matchStaticInputs cdesc.staticInputs.toList adesc.staticInputs.toList = .ok relSt)
    (hStValid : ∀ c ∈ cdesc.staticInputs.toList,
      ∃ ws, c.staticData? = some ws ∧
        ∃ (tMat : TensorVal UInt16) (hsh : logicalToDims? tMat.shape = some c.dims),
          cEnvFinal c.id = some tMat ∧
          ∀ ch r col, tensorValToTensorLogical c.dims tMat hsh ch r col =
            ws.getD (flatIdx4D c.dims ch.val r.val col.val) 0x0000) :
    ∃ (xs : adesc.Inputs),
      (coreInputSurfacesLogicalList cdesc.inputs.toList cdesc.inputShapes.toList env).map List.toArray =
        some (adesc.inputSurfaces xs) ∧
      RelDomainIn (dagInputShapeEnv adesc.inputs.toList) (relSt ++ relRt) ∧
      RelMatchesCore (relSt ++ relRt) (initMultiDagEnv adesc xs) cEnvFinal ∧
      (EnvNonNaN env → ∀ (ii : Fin adesc.runtimeInputs.size)
        (ch : Fin adesc.runtimeInputs[ii].dims.c) (r : Fin adesc.runtimeInputs[ii].dims.h)
        (col : Fin adesc.runtimeInputs[ii].dims.w), isF16NaN (xs ii ch r col) = false) ∧
      (EnvNeNorm env → ∀ (ii : Fin adesc.runtimeInputs.size)
        (ch : Fin adesc.runtimeInputs[ii].dims.c) (r : Fin adesc.runtimeInputs[ii].dims.h)
        (col : Fin adesc.runtimeInputs[ii].dims.w), neNorm (xs ii ch r col) = xs ii ch r col) := by
  have ⟨hInLen, hInDims, hm0Zip⟩ := matchInputs_props hMatchRt
  have hInSz : adesc.runtimeInputs.size = cdesc.inputs.size := by
    simp only [Array.length_toList] at hInLen; exact hInLen
  have hShSz : cdesc.inputShapes.size = cdesc.inputs.size := by
    rw [← Array.length_toList, hCdescShs, hShLen, ← hCdescInps, Array.length_toList]
  have hInShSz : adesc.runtimeInputs.size = cdesc.inputShapes.size := hInSz.trans hShSz.symm
  let xs0 : adesc.Inputs := fun i =>
    match env (cdesc.inputs[i.val]'(hInSz ▸ i.isLt)).id with
    | some t =>
      if hsh : logicalToDims? t.shape = some adesc.runtimeInputs[i].dims then
        tensorValToTensorLogical adesc.runtimeInputs[i].dims t hsh
      else fun _ _ _ => 0
    | none => fun _ _ _ => 0
  have hEachIn : ∀ i : Fin adesc.runtimeInputs.size,
      ∃ (cVal : TensorVal UInt16)
        (hsh : logicalToDims? cVal.shape = some adesc.runtimeInputs[i].dims),
        env (cdesc.inputs[i.val]'(hInSz ▸ i.isLt)).id = some cVal ∧
        cEnvFinal (cdesc.inputs[i.val]'(hInSz ▸ i.isLt)).id = some cVal ∧
        xs0 i = tensorValToTensorLogical adesc.runtimeInputs[i].dims cVal hsh ∧
        coreInputSurfaceLogical? (cdesc.inputs[i.val]'(hInSz ▸ i.isLt)) (cdesc.inputShapes[i.val]'(hInShSz ▸ i.isLt)) env =
          some (surfaceOf adesc.runtimeInputs[i].dims (xs0 i)) := by
    intro i
    have hcLt : i.val < inps.length := by rw [← hCdescInps, Array.length_toList, ← hInSz]; exact i.isLt
    have hsLt : i.val < shs.length := hShLen.symm ▸ hcLt
    have hInpEq : cdesc.inputs[i.val]'(hInSz ▸ i.isLt) = inps[i.val] := by
      rw [← Array.getElem_toList]; simp only [hCdescInps]
    have hShEq : cdesc.inputShapes[i.val]'(hInShSz ▸ i.isLt) = shs[i.val] := by
      rw [← Array.getElem_toList]; simp only [hCdescShs]
    have hluS := coreToHwx_lookupLogicalShape_dagInputLogicalShapeEnv_of_nodup hShLen hInNodup i.val hcLt hsLt
    obtain ⟨cVal, hcEnv, hcSh, hcLog⟩ := hInTyped _ _ _ hluS
    have hDimEqI : inps[i.val].dims = adesc.runtimeInputs[i].dims := by
      rw [← hInpEq]
      exact (hInDims i.val (Array.length_toList.symm ▸ i.isLt) (Array.length_toList.symm ▸ (hInSz ▸ i.isLt))).symm
    have hcLogA : logicalToDims? cVal.shape = some adesc.runtimeInputs[i].dims := hDimEqI ▸ hcLog
    have hxsEq : xs0 i = tensorValToTensorLogical adesc.runtimeInputs[i].dims cVal hcLogA := by
      dsimp only [xs0]; rw [hInpEq, hcEnv]; simp only [hcLogA, ↓reduceDIte]
    have hSurfEq : coreInputSurfaceLogical? (cdesc.inputs[i.val]'(hInSz ▸ i.isLt)) (cdesc.inputShapes[i.val]'(hInShSz ▸ i.isLt)) env =
        some (surfaceOf adesc.runtimeInputs[i].dims (xs0 i)) := by
      rw [hInpEq, hShEq]; unfold coreInputSurfaceLogical?; rw [hcEnv]; dsimp only
      have hLogI := hShLog i.val hcLt hsLt
      rw [dite_eq_left_of_eq_true (eq_true hcSh), dite_eq_left_of_eq_true (eq_true hLogI), hxsEq]
      exact congrArg some (surfaceOf_tensorValToTensorLogical_eq hDimEqI cVal (hcSh ▸ hLogI) hcLogA)
    exact ⟨cVal, hcLogA, hInpEq ▸ hcEnv, hInpEq ▸ (hPres0 _ _ _ hluS ▸ hcEnv), hxsEq, hSurfEq⟩
  have hrelRtOfFn : relRt = List.ofFn fun i : Fin adesc.runtimeInputs.size =>
      (adesc.runtimeInputs[i].id, (cdesc.inputs[i.val]'(hInSz ▸ i.isLt)).id) :=
    hm0Zip.trans (List.ext_getElem
      (by simp only [List.length_map, List.length_zip, Array.length_toList, hInSz, Nat.min_self, List.length_ofFn])
      fun _ _ _ => by simp only [List.getElem_map, List.getElem_zip, Array.getElem_toList, List.getElem_ofFn, Fin.getElem_fin])
  have hMemInputsIdx : ∀ a ∈ adesc.inputs.toList, ∃ i : Fin adesc.inputs.size, adesc.inputs[i] = a := by
    intro a ha
    obtain ⟨idx, hIdxLt, hEq⟩ := List.mem_iff_getElem.mp ha
    exact ⟨⟨idx, Array.length_toList ▸ hIdxLt⟩, by dsimp only [Fin.getElem_fin]; rw [← Array.getElem_toList]; exact hEq⟩
  have hDom0 : RelDomainIn (dagInputShapeEnv adesc.inputs.toList) (relSt ++ relRt) := by
    intro p hp
    rcases List.mem_append.mp hp with hpSt | hpRt
    · obtain ⟨a, haSt, _, _, rfl, _, _⟩ := matchStaticInputs_props hMatchSt p hpSt
      have haIn : a ∈ adesc.inputs.toList := by
        rw [MultiDagAneDesc.staticInputs, staticDagInputs, Array.toList_filter] at haSt
        exact (List.mem_filter.mp haSt).1
      obtain ⟨i, hiEq⟩ := hMemInputsIdx a haIn
      have hlu := lookupShape_dagInputShapeEnv_of_nodup hAInNd i.val (Array.length_toList.symm ▸ i.isLt)
      simp only [Array.getElem_toList] at hlu
      have hiId : adesc.inputs[i.val].id = a.id := congrArg DagAneInput.id hiEq
      rw [hiId] at hlu; dsimp only; rw [hlu]; rfl
    · rw [hrelRtOfFn, List.mem_ofFn] at hpRt; rcases hpRt with ⟨k, rfl⟩
      have hkIn : adesc.runtimeInputs[k] ∈ adesc.inputs.toList := by
        have hkMem : adesc.runtimeInputs[k] ∈ (runtimeDagInputs adesc.inputs).toList := Array.getElem_mem_toList k.isLt
        rw [runtimeDagInputs, Array.toList_filter] at hkMem
        exact (List.mem_filter.mp hkMem).1
      obtain ⟨i, hiEq⟩ := hMemInputsIdx adesc.runtimeInputs[k] hkIn
      have hlu := lookupShape_dagInputShapeEnv_of_nodup hAInNd i.val (Array.length_toList.symm ▸ i.isLt)
      simp only [Array.getElem_toList] at hlu
      have hiId : adesc.inputs[i.val].id = adesc.runtimeInputs[k].id := congrArg DagAneInput.id hiEq
      rw [hiId] at hlu; dsimp only; rw [hlu]; rfl
  have hRel0 : RelMatchesCore (relSt ++ relRt) (initMultiDagEnv adesc xs0) cEnvFinal := by
    intro aVid cVid hRel d t hlv
    rw [isRelated_iff] at hRel
    rcases List.mem_append.mp hRel with hMemSt | hMemRt
    · obtain ⟨a, haSt, c, hcSt, hpEq, hDimEq, hSdEq⟩ := matchStaticInputs_props hMatchSt _ hMemSt
      injection hpEq with hAIdEq hCIdEq; subst hAIdEq hCIdEq
      have haIn : a ∈ adesc.inputs.toList := by
        rw [MultiDagAneDesc.staticInputs, staticDagInputs, Array.toList_filter] at haSt
        exact (List.mem_filter.mp haSt).1
      obtain ⟨i, hiEq⟩ := hMemInputsIdx a haIn
      have hLuI := lookupDagVal_initMultiDagEnv_of_nodup adesc xs0 hAInNd i
      have hiId : adesc.inputs[i].id = a.id := congrArg DagAneInput.id hiEq
      rw [hiId] at hLuI; rw [hLuI] at hlv; cases hlv
      obtain ⟨ws, hcSd, tMat, hsh, hcEnv, hPix⟩ := hStValid c hcSt
      have hiSd : adesc.inputs[i].staticData? = some ws := by rw [hiEq, hSdEq, hcSd]
      have hTensorEq : dagInputTensor adesc.inputs xs0 i = wordsToTensor adesc.inputs[i].dims ws :=
        dagInputTensor_static_eq xs0 hiSd
      have hDimI : adesc.inputs[i].dims = c.dims := by rw [hiEq, hDimEq]
      have hshA : logicalToDims? tMat.shape = some adesc.inputs[i].dims := hDimI.symm ▸ hsh
      refine ⟨tMat, hshA, hcEnv, fun ch r col => ?_⟩
      rw [hTensorEq]; unfold wordsToTensor
      have hPix' := hPix ⟨ch.val, hDimI ▸ ch.isLt⟩ ⟨r.val, hDimI ▸ r.isLt⟩ ⟨col.val, hDimI ▸ col.isLt⟩
      have hCastSt : ∀ (d1 d2 : TensorDims) (he : d1 = d2)
          (h1 : logicalToDims? tMat.shape = some d1) (h2 : logicalToDims? tMat.shape = some d2)
          (ch : Fin d1.c) (r : Fin d1.h) (col : Fin d1.w),
          tensorValToTensorLogical d1 tMat h1 ch r col =
            tensorValToTensorLogical d2 tMat h2 ⟨ch.val, he ▸ ch.isLt⟩ ⟨r.val, he ▸ r.isLt⟩ ⟨col.val, he ▸ col.isLt⟩ ∧
          flatIdx4D d1 ch.val r.val col.val = flatIdx4D d2 ch.val r.val col.val := by
        intro d1 d2 he h1 h2 ch r col; subst he; exact ⟨rfl, rfl⟩
      have ⟨hTvEq, hFlatEq⟩ := hCastSt _ _ hDimI hshA hsh ch r col
      rw [hTvEq, hPix']
      change ws.getD (flatIdx4D adesc.inputs[i].dims ch.val r.val col.val) 0 =
        ws.getD (flatIdx4D c.dims ch.val r.val col.val) 0
      rw [hFlatEq]
    · rw [hrelRtOfFn, List.mem_ofFn] at hMemRt; rcases hMemRt with ⟨k, hkEq⟩
      injection hkEq with hAIdEq hCIdEq; subst hAIdEq hCIdEq
      have hkIn : adesc.runtimeInputs[k] ∈ adesc.inputs.toList := by
        have hkMem : adesc.runtimeInputs[k] ∈ (runtimeDagInputs adesc.inputs).toList := Array.getElem_mem_toList k.isLt
        rw [runtimeDagInputs, Array.toList_filter] at hkMem
        exact (List.mem_filter.mp hkMem).1
      obtain ⟨i, hiEq⟩ := hMemInputsIdx adesc.runtimeInputs[k] hkIn
      have hLuI := lookupDagVal_initMultiDagEnv_of_nodup adesc xs0 hAInNd i
      have hiId : adesc.inputs[i].id = adesc.runtimeInputs[k].id := congrArg DagAneInput.id hiEq
      rw [hiId] at hLuI; rw [hLuI] at hlv; cases hlv
      have hRtTensor : dagInputTensor adesc.inputs xs0 i = hiEq.symm ▸ xs0 k :=
        dagInputTensor_runtime_eq_of_nodup hAInNd xs0 hiEq.symm
      obtain ⟨cVal, hsh, _, hFinal, hxsEq, _⟩ := hEachIn k
      have hDimEq : adesc.runtimeInputs[k].dims = adesc.inputs[i].dims := congrArg DagAneInput.dims hiEq.symm
      have hshI : logicalToDims? cVal.shape = some adesc.inputs[i].dims := hDimEq ▸ hsh
      refine ⟨cVal, hshI, hFinal, fun ch r col => ?_⟩
      rw [hRtTensor]
      have hCast : ∀ (a b : DagAneInput) (he : a = b) (t1 : Tensor UInt16 a.dims)
          (h1 : logicalToDims? cVal.shape = some a.dims) (h2 : logicalToDims? cVal.shape = some b.dims)
          (ch : Fin b.dims.c) (r : Fin b.dims.h) (col : Fin b.dims.w),
          t1 = tensorValToTensorLogical a.dims cVal h1 →
          (he ▸ t1 : Tensor UInt16 b.dims) ch r col = tensorValToTensorLogical b.dims cVal h2 ch r col := by
        intro a b he t1 h1 h2 ch r col ht; subst he; rw [ht]
      exact hCast _ _ hiEq.symm (xs0 k) hsh hshI ch r col hxsEq
  have hSurfsEq : (coreInputSurfacesLogicalList cdesc.inputs.toList cdesc.inputShapes.toList env).map List.toArray =
      some (adesc.inputSurfaces xs0) := by
    have hListEq : cdesc.inputs.toList = List.ofFn fun i : Fin adesc.runtimeInputs.size => cdesc.inputs[i.val]'(hInSz ▸ i.isLt) :=
      List.ext_getElem (by rw [Array.length_toList, List.length_ofFn, hInSz])
        fun _ _ _ => by simp only [Array.getElem_toList, List.getElem_ofFn]
    have hShListEq : cdesc.inputShapes.toList = List.ofFn fun i : Fin adesc.runtimeInputs.size => cdesc.inputShapes[i.val]'(hInShSz ▸ i.isLt) :=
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

theorem coreToHwx_coreNodeSynOk_mono {l1 l2 : List DagAneNode} (hSub : ∀ x ∈ l1, x ∈ l2) {cn : DagAneNode} (h : coreToHwx_CoreNodeSynOk l1 cn) : coreToHwx_CoreNodeSynOk l2 cn := by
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

theorem coreToHwx_extractCoreConstBinary_synOk
    {bop : ElemBinaryOp} {outId xId cId : ValueId} {outLog xLog : List Nat} {outDims xDims : TensorDims}
    {cSh : List Nat} {cWords : Array UInt16} {constOnLeft : Bool} {mat mat' : CoreMatState} {nextSynthId nextSynthId' : ValueId} {nds : List DagAneNode}
    (h : extractCoreConstBinary? bop outId outLog outDims xId xLog xDims cId cSh cWords constOnLeft mat nextSynthId = some (nds, mat', nextSynthId')) :
    ∀ cn ∈ nds, coreToHwx_CoreNodeSynOk nds cn := by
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
    | some _ => cases h; intro _ hcn; rw [List.mem_singleton.mp hcn]; trivial
    | none =>
      cases hInv : extractNeActOp? (.lut .inverse) with | none => rw [hInv] at h; cases h | some _ =>
      rw [hInv] at h; cases h; intro _ hcn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcn; rcases hcn with rfl | rfl; exact extractNeActOp?_valid hInv; trivial

theorem coreToHwx_buildCoreMatmulDagNodes_synOk
    (aId bId outId : ValueId) (aDims bDims outDims : TensorDims) (is4D trA trB : Bool) (heads m k n : Nat) (scaleBits : UInt16) (nextSynthId : ValueId) :
    ∀ cn ∈ (buildCoreMatmulDagNodes aId bId outId aDims bDims outDims is4D trA trB heads m k n scaleBits nextSynthId).1,
      coreToHwx_CoreNodeSynOk (buildCoreMatmulDagNodes aId bId outId aDims bDims outDims is4D trA trB heads m k n scaleBits nextSynthId).1 cn := by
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

theorem coreToHwx_opt_ite_prop_none_some {p : Prop} [Decidable p] {α : Type} {a : Option α} {y : α} (h : (if p then none else a) = some y) : ¬ p ∧ a = some y := by
  by_cases hp : p <;> simp only [hp, ↓reduceIte] at h
  · cases h
  · exact ⟨hp, h⟩

theorem coreToHwx_opt_ite_prop_some_none {p : Prop} [Decidable p] {α : Type} {a : Option α} {y : α} (h : (if p then a else none) = some y) : p ∧ a = some y := by
  by_cases hp : p <;> simp only [hp, ↓reduceIte] at h
  · exact ⟨hp, h⟩
  · cases h

theorem coreToHwx_opt_ite_branch {α : Type} {c : Bool} {a b : Option α} {r : α} {P : Prop}
    (h : (if c = true then a else b) = some r) (ha : a = some r → P) (hb : b = some r → P) : P := by
  cases c with | true => exact ha h | false => exact hb h

section SynOkHelpers
variable {allowLogical : Bool} {env env' : CoreShapeEnv} {cEnv' ce' : CoreConstEnv} {aEnv' ae' : CoreAliasEnv}
  {mat' m' : CoreMatState} {n' nextSynthId' outId : ValueId} {outTy : TensorType} {outDims : TensorDims} {cNodes1 : List DagAneNode}

theorem coreToHwx_synOk_const (hEq : some ([], env, ce', ae', m', n') = some (cNodes1, env', cEnv', aEnv', mat', nextSynthId')) :
    coreToHwx_SynOkPost allowLogical env env' cNodes1 := by cases hEq; exact ⟨(fun _ hm => by cases hm), Or.inl rfl⟩

theorem coreToHwx_synOk_done {ns : List DagAneNode}
    (hd : (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) = some outDims)
    (hEq : some (ns, (outId, outTy.shape.toList, outDims) :: env, ce', ae', m', n') = some (cNodes1, env', cEnv', aEnv', mat', nextSynthId'))
    (hOk : ∀ cn ∈ ns, coreToHwx_CoreNodeSynOk ns cn) : coreToHwx_SynOkPost allowLogical env env' cNodes1 := by
  cases hEq; exact ⟨hOk, Or.inr ⟨outId, outTy, outDims, hd, rfl⟩⟩

theorem coreToHwx_synOk_nil
    (hd : (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) = some outDims)
    (hEq : some ([], (outId, outTy.shape.toList, outDims) :: env, ce', ae', m', n') = some (cNodes1, env', cEnv', aEnv', mat', nextSynthId')) :
    coreToHwx_SynOkPost allowLogical env env' cNodes1 := coreToHwx_synOk_done hd hEq (fun _ hm => by cases hm)

theorem coreToHwx_synOk_one {cn0 : DagAneNode}
    (hd : (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) = some outDims)
    (hEq : some ([cn0], (outId, outTy.shape.toList, outDims) :: env, ce', ae', m', n') = some (cNodes1, env', cEnv', aEnv', mat', nextSynthId'))
    (hOk : coreToHwx_CoreNodeSynOk [cn0] cn0) : coreToHwx_SynOkPost allowLogical env env' cNodes1 := coreToHwx_synOk_done hd hEq (fun _ hcn => List.mem_singleton.mp hcn ▸ hOk)

theorem coreToHwx_synOk_two {a b : DagAneNode}
    (hd : (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) = some outDims)
    (hEq : some ([a, b], (outId, outTy.shape.toList, outDims) :: env, ce', ae', m', n') = some (cNodes1, env', cEnv', aEnv', mat', nextSynthId'))
    (ha : coreToHwx_CoreNodeSynOk [a, b] a) (hb : coreToHwx_CoreNodeSynOk [a, b] b) : coreToHwx_SynOkPost allowLogical env env' cNodes1 :=
  coreToHwx_synOk_done hd hEq (fun _ hcn => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hcn; rcases hcn with rfl | rfl; exact ha; exact hb)

theorem coreToHwx_synOk_three {a b c : DagAneNode}
    (hd : (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) = some outDims)
    (hEq : some ([a, b, c], (outId, outTy.shape.toList, outDims) :: env, ce', ae', m', n') = some (cNodes1, env', cEnv', aEnv', mat', nextSynthId'))
    (ha : coreToHwx_CoreNodeSynOk [a, b, c] a) (hb : coreToHwx_CoreNodeSynOk [a, b, c] b) (hc : coreToHwx_CoreNodeSynOk [a, b, c] c) : coreToHwx_SynOkPost allowLogical env env' cNodes1 :=
  coreToHwx_synOk_done hd hEq (fun _ hcn => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hcn; rcases hcn with rfl | rfl | rfl; exact ha; exact hb; exact hc)

theorem coreToHwx_synOk_four {a b c d : DagAneNode}
    (hd : (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) = some outDims)
    (hEq : some ([a, b, c, d], (outId, outTy.shape.toList, outDims) :: env, ce', ae', m', n') = some (cNodes1, env', cEnv', aEnv', mat', nextSynthId'))
    (ha : coreToHwx_CoreNodeSynOk [a, b, c, d] a) (hb : coreToHwx_CoreNodeSynOk [a, b, c, d] b) (hc : coreToHwx_CoreNodeSynOk [a, b, c, d] c) (hd4 : coreToHwx_CoreNodeSynOk [a, b, c, d] d) :
    coreToHwx_SynOkPost allowLogical env env' cNodes1 :=
  coreToHwx_synOk_done hd hEq (fun _ hcn => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hcn; rcases hcn with rfl | rfl | rfl | rfl; exact ha; exact hb; exact hc; exact hd4)
end SynOkHelpers

section ExtractMatchElims
variable {β : Type} {r : β} {P : Prop}

theorem coreToHwx_fp16_guard {α : Type} {allowLogical : Bool}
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

theorem coreToHwx_match_one_in {α : Type} (ins : List ValueId)
    {f : ValueId → Option α} {res : α}
    (h : (match ins with | [inId] => f inId | _ => none) = some res)
    (k : ∀ inId, f inId = some res → P) : P := by
  cases ins with | nil => cases h | cons inId tl => cases tl with | cons _ _ => cases h | nil => exact k inId h

theorem coreToHwx_match_two_ins {α : Type} (ins : List ValueId)
    {f : ValueId → ValueId → Option α} {res : α}
    (h : (match ins with | [aId, bId] => f aId bId | _ => none) = some res)
    (k : ∀ aId bId, f aId bId = some res → P) : P := by
  cases ins with | nil => cases h | cons a l1 => cases l1 with | nil => cases h | cons b l2 => cases l2 with | cons _ _ => cases h | nil => exact k a b h

theorem coreToHwx_match_single_in {α : Type} (env : CoreShapeEnv) (ins : List ValueId)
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

theorem coreToHwx_match_conv_ins {α : Type} (ins : List ValueId) (hasBias : Bool)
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

theorem coreToHwx_concat_shape_elim (xs : List Nat)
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

theorem coreToHwx_transpose_shape_elim (a b : List Nat)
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

theorem coreToHwx_slice_shape_elim (a b c d e : List Nat)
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

end Vane.Proofs
