module

public import Vane.Spec.FrozenVerifiedOpWave5
import all Vane.Frontend.Onnx
import Vane.Proofs.CoreIR
import Vane.Proofs.CoreToHwx.ConstBinary
import Vane.Proofs.Fp16Helpers
import Vane.Proofs.ProofHelpers

public section

/-!
# Machine-Checked Soundness of Proof-Gated ONNX Lowering — Wave 5 (`VerifiedOpWave5`)

Proves all 15 frozen Wave 5 specifications from `Vane/Spec/FrozenVerifiedOpWave5.lean` (typed
directly `: Vane.Spec.S_...`) plus all 16 explicit per-op soundness witnesses
`verifiedOpWave5Proof_<Op>` for every op in `verifiedOnnxOpsWave5`.
-/

namespace Vane.Proofs

open Vane.Float16
open Vane.Pe
open Vane.TaskStream
open Vane.IR
open Vane.Spec
open Vane.Spec.Machine
open Vane.Frontend.Onnx
open Vane.Frontend.VerifiedOp
open Vane.Frontend.VerifiedOpWave2
open Vane.Frontend.VerifiedOpWave3
open Vane.Frontend.VerifiedOpWave4
open Vane.Frontend.VerifiedOpWave5
open Vane.Proofs.Fp16Helpers
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. Core Shape, Coordinate & CoreViewLawful Helper Lemmas
-- ============================================================================

private theorem shapeProd_append (l1 l2 : List Nat) :
    shapeProd (l1 ++ l2) = shapeProd l1 * shapeProd l2 := by
  induction l1 with
  | nil => simp [shapeProd]
  | cons d ds ih => simp [shapeProd, ih, Nat.mul_assoc]

private theorem shapeProd_replicate_one (k : Nat) :
    shapeProd (List.replicate k 1) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, shapeProd, ih]

private theorem list_all_pos_of_array {a : Array Nat} (h : a.all (· > 0) = true) :
    ∀ d ∈ a.toList, d > 0 := by
  have h' : ∀ i (hi : i < a.size), 0 < a[i] := by
    simpa [Array.all_eq_true] using h
  intro d hd
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  exact h' i (by simpa using hi)

private theorem array_all_pos_of_forall {a : Array Nat} (h : ∀ d ∈ a.toList, d > 0) :
    a.all (· > 0) = true := by
  rw [Array.all_eq_true]
  intro i hi
  exact decide_eq_true (h a[i] (List.getElem_mem (by simpa using hi)))

private theorem list_all_pos_of_forall {l : List Nat} (h : ∀ d ∈ l, d > 0) :
    l.all (· > 0) = true :=
  (list_all_pos_iff l).mpr h

private theorem getD_list_of_lt {α : Type} {l : List α} {i : Nat} {d : α} (h : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD, List.getElem?_eq_getElem h]

private theorem getD_array_of_lt {α : Type} {a : Array α} {i : Nat} {d : α} (h : i < a.size) :
    a.getD i d = a[i] := by
  simp [Array.getD, h]

private theorem listSetAt_length (l : List Nat) (i v : Nat) :
    (listSetAt l i v).length = l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => simp [listSetAt, ih]

private theorem listSetAt_getElem (l : List Nat) (i j v : Nat) (hj : j < l.length) :
    (listSetAt l i v)[j]'(by rw [listSetAt_length]; exact hj) = if j == i then v else l[j] := by
  induction l generalizing i j with
  | nil => cases hj
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => simp [listSetAt]
    | succ i =>
      cases j with
      | zero => simp [listSetAt]
      | succ j =>
        simp only [listSetAt, List.getElem_cons_succ]
        rw [ih i j (Nat.lt_of_succ_lt_succ hj)]
        simp

private theorem shapeProd_listSetAt_zero (l : List Nat) (i v : Nat)
    (hi : i < l.length) (h0 : l[i] = 0) :
    shapeProd (listSetAt l i v) =
      v * shapeProd (l.take i) * shapeProd (l.drop (i + 1)) := by
  induction l generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp [listSetAt, shapeProd]
    | succ i =>
      simp only [listSetAt, shapeProd, List.take_succ_cons, List.drop_succ_cons]
      have h0' : xs[i]'(Nat.lt_of_succ_lt_succ hi) = 0 := h0
      rw [ih i (Nat.lt_of_succ_lt_succ hi) h0']
      ac_rfl

private theorem shapeProd_set_mul (l : List Nat) (ax k : Nat) (hax : ax < l.length) :
    shapeProd (l.set ax (l[ax] * k)) = shapeProd l * k := by
  induction l generalizing ax with
  | nil => cases hax
  | cons d ds ih =>
    cases ax with
    | zero => simp [List.set, shapeProd]; ac_rfl
    | succ ax =>
      simp only [List.set, List.getElem_cons_succ, shapeProd]
      rw [ih ax (Nat.lt_of_succ_lt_succ hax)]
      ac_rfl

private theorem shapeProd_set_replace (l : List Nat) (ax v : Nat) (hax : ax < l.length) :
    shapeProd (l.set ax v) = v * (shapeProd (l.take ax) * shapeProd (l.drop (ax + 1))) := by
  induction l generalizing ax with
  | nil => cases hax
  | cons d ds ih =>
    cases ax with
    | zero => simp [List.set, shapeProd]
    | succ ax =>
      simp only [List.set, shapeProd, List.take_succ_cons, List.drop_succ_cons]
      rw [ih ax (Nat.lt_of_succ_lt_succ hax)]
      ac_rfl

private theorem shapeProd_eq_decomp (l : List Nat) (ax : Nat) (hax : ax < l.length) :
    shapeProd l = l[ax] * (shapeProd (l.take ax) * shapeProd (l.drop (ax + 1))) := by
  have h := shapeProd_set_replace l ax l[ax] hax
  have hset : l.set ax l[ax] = l := List.set_getElem_self hax
  rw [hset] at h
  exact h

private theorem shapeProd_perm {l1 l2 : List Nat} (hp : l1.Perm l2) :
    shapeProd l1 = shapeProd l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [shapeProd, ih]
  | swap x y l => simp [shapeProd]; ac_rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem nodup_range_perm_of_validPerm (p : Array Nat) (hp : ValidPerm p) :
    p.toList.Perm (List.range p.size) := by
  refine (List.perm_ext_iff_of_nodup hp.2 List.nodup_range).mpr ?_
  intro x
  rw [List.mem_range]
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact hp.1 i (by simpa using hi)
  · intro hx
    have hinv := invPerm_right p hp x hx
    have hget : p.toList[(invPerm p)[x]'(by simp [invPerm]; exact hx)]'(by simpa using hinv.1) = x := by
      simpa using hinv.2
    rw [← hget]
    exact List.getElem_mem _

private theorem shapeProd_transposeShape (s : List Nat) (p : Array Nat)
    (hp : ValidPerm p) (hsz : p.size = s.length) :
    shapeProd (transposeShape s p) = shapeProd s := by
  have hperm := nodup_range_perm_of_validPerm p hp
  have hmap := hperm.map (fun a => s.getD a 0)
  have hrange : (List.range p.size).map (fun a => s.getD a 0) = s := by
    refine List.ext_getElem (by simp [hsz]) fun i hi1 hi2 => ?_
    simp only [List.getElem_map, List.getElem_range]
    exact getD_list_of_lt hi2
  rw [hrange] at hmap
  exact shapeProd_perm hmap

private theorem flatIndex_4D (c h w ch y x : Nat) :
    flatIndex [1, c, h, w] [0, ch, y, x] = (ch * h + y) * w + x := by
  simp only [flatIndex, shapeProd, Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.add_zero]
  rw [Nat.add_mul, Nat.mul_assoc]; omega

private theorem flatIndex_4D_lt {c h w ch y x : Nat}
    (hch : ch < c) (hy : y < h) (hx : x < w) :
    (ch * h + y) * w + x < 1 * (c * (h * (w * 1))) := by
  have h1 : ch * h + y < c * h := by
    have : (ch + 1) * h ≤ c * h := Nat.mul_le_mul_right h (Nat.succ_le_of_lt hch)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have h2 : (ch * h + y + 1) * w ≤ (c * h) * w :=
    Nat.mul_le_mul_right w (Nat.succ_le_of_lt h1)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at h2
  simp only [Nat.one_mul, Nat.mul_one]
  omega

private theorem validCoords_lt {s cs : List Nat} (hv : ValidCoords s cs) :
    ∀ i (hi : i < s.length), cs[i]'(hv.1.symm ▸ hi) < s[i] := by
  intro i hi
  have hic : i < cs.length := hv.1.symm ▸ hi
  have h := hv.2 i hi
  rw [getD_list_of_lt hic, getD_list_of_lt hi] at h
  exact h

private theorem flatIndex_lt_of_validCoords {s cs : List Nat} (hv : ValidCoords s cs) :
    flatIndex s cs < shapeProd s :=
  flatIndex_lt s cs hv.1 (validCoords_lt hv)

private theorem unflatten_flatIndex_of_validCoords {s cs : List Nat}
    (hpos : ∀ d ∈ s, d > 0) (hv : ValidCoords s cs) :
    unflatten s (flatIndex s cs) = cs :=
  unflatten_flatIndex s cs hpos hv.1 (validCoords_lt hv)

private theorem tensorAtCoords_of_valid {α : Type} (t : TensorVal α) (cs : List Nat)
    (hv : ValidCoords t.shape cs) :
    tensorAtCoords? t cs = some (t.data ⟨flatIndex t.shape cs, flatIndex_lt_of_validCoords hv⟩) := by
  unfold tensorAtCoords?
  simp [flatIndex_lt_of_validCoords hv]

private theorem evalNodes_cons_step {Op α : Type} {sem : OpSemantics Op α}
    {env : Env α} {nd : IRNode Op} {rest : List (IRNode Op)} {outV : TensorVal α}
    {inVals : List (TensorVal α)} {outId : ValueId} {outTy : TensorType}
    (hOut : nd.outputs = #[(outId, outTy)])
    (hLookup : lookupAll env nd.inputs.toList = some inVals)
    (hEval : sem.evalOp nd.op inVals [outTy] = some [outV])
    (hSh : outV.shape = outTy.shape.toList) :
    evalNodes sem env (nd :: rest) = evalNodes sem (Env.set env outId outV) rest := by
  simp only [evalNodes, evalNode, hLookup, hOut, List.map, hEval, shapesMatch,
    hSh, beq_self_eq_true, Bool.and_true, ↓reduceIte, bindOutputs]

private theorem evalNodes_append {Op α : Type} (sem : OpSemantics Op α)
    (env : Env α) (l1 l2 : List (IRNode Op)) :
    evalNodes sem env (l1 ++ l2) =
      match evalNodes sem env l1 with
      | none => none
      | some env' => evalNodes sem env' l2 := by
  induction l1 generalizing env with
  | nil => rfl
  | cons nd rest ih =>
    simp only [List.cons_append, evalNodes]
    cases evalNode sem env nd with
    | none => rfl
    | some env' => exact ih env'

private theorem evalGraphOutputs_single_step {sem : OpSemantics CoreOp UInt16}
    {target : Target} {inTy : TensorType} {st : TypedCoreStep}
    {x y : TensorVal UInt16} {env : Env UInt16}
    (hxSh : x.shape = inTy.shape.toList) (hEnv0 : env 0 = some x)
    (hRefs : st.inputRefs = #[0])
    (hEval : sem.evalOp st.op [x] [st.outTy] = some [y])
    (hySh : y.shape = st.outTy.shape.toList) :
    evalGraphOutputs sem (mkWave5CoreGraph target inTy #[st]) env = some [y] := by
  simp only [evalGraphOutputs, evalGraph, mkWave5CoreGraph, inputShapesMatch,
    hEnv0, hxSh, beq_self_eq_true, Bool.and_true, ↓reduceIte,
    Array.toList_ofFn, List.size_toArray, List.length_cons, List.length_nil,
    List.ofFn_succ, List.ofFn_zero, Fin.val_zero]
  rw [evalNodes_cons_step rfl (by simp [hRefs, lookupAll, hEnv0]) hEval hySh]
  simp [evalNodes, lookupAll, Env.set]

private theorem concatLookup_replicate {α : Type} (axis r : Nat) (t : TensorVal α)
    (coord : Nat) (_hd : 0 < t.shape.getD axis 0) (hc : coord < r * t.shape.getD axis 0) :
    concatLookup axis (List.replicate r t) coord = some (t, coord % t.shape.getD axis 0) := by
  induction r generalizing coord with
  | zero => simp at hc
  | succ r ih =>
    simp only [List.replicate_succ, concatLookup]
    by_cases hlt : coord < t.shape.getD axis 0
    · simp only [hlt, ↓reduceIte, Nat.mod_eq_of_lt hlt]
    · simp only [hlt, ↓reduceIte]
      have hge : t.shape.getD axis 0 ≤ coord := Nat.le_of_not_lt hlt
      have hc' : coord - t.shape.getD axis 0 < r * t.shape.getD axis 0 := by
        rw [Nat.succ_mul] at hc; omega
      rw [ih (coord - t.shape.getD axis 0) hc']
      have hmod : (coord - t.shape.getD axis 0) % t.shape.getD axis 0 =
          coord % t.shape.getD axis 0 := by
        conv => rhs; rw [← Nat.sub_add_cancel hge]
        rw [Nat.add_mod_right]
      rw [hmod]

private theorem concatLookup_append {α : Type} (axis : Nat)
    (l1 l2 : List (TensorVal α)) (coord : Nat) :
    let sum1 := l1.foldl (fun acc t => acc + t.shape.getD axis 0) 0
    concatLookup axis (l1 ++ l2) coord =
      if coord < sum1 then concatLookup axis l1 coord
      else concatLookup axis l2 (coord - sum1) := by
  have hfold : ∀ (init : Nat) (l : List (TensorVal α)),
      l.foldl (fun acc t => acc + t.shape.getD axis 0) init =
        init + l.foldl (fun acc t => acc + t.shape.getD axis 0) 0 := by
    intro init l
    induction l generalizing init with
    | nil => simp
    | cons t ts ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + t.shape.getD axis 0), ih (t.shape.getD axis 0)]
      omega
  induction l1 generalizing coord with
  | nil => simp
  | cons t ts ih =>
    dsimp only
    simp only [List.cons_append, concatLookup, List.foldl_cons, Nat.zero_add]
    rw [hfold (t.shape.getD axis 0) ts]
    by_cases h1 : coord < t.shape.getD axis 0
    · have h2 : coord < t.shape.getD axis 0 + ts.foldl (fun acc t => acc + t.shape.getD axis 0) 0 := by omega
      simp only [h1, h2, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      rw [ih (coord - t.shape.getD axis 0)]
      have hiff : (coord - t.shape.getD axis 0 < ts.foldl (fun acc t => acc + t.shape.getD axis 0) 0) ↔
          (coord < t.shape.getD axis 0 + ts.foldl (fun acc t => acc + t.shape.getD axis 0) 0) := by omega
      by_cases h2 : coord < t.shape.getD axis 0 + ts.foldl (fun acc t => acc + t.shape.getD axis 0) 0
      · have h2' : coord - t.shape.getD axis 0 < ts.foldl (fun acc t => acc + t.shape.getD axis 0) 0 := hiff.mpr h2
        simp only [h2, h2', ↓reduceIte]
      · have h2' : ¬ (coord - t.shape.getD axis 0 < ts.foldl (fun acc t => acc + t.shape.getD axis 0) 0) := fun hc => h2 (hiff.mp hc)
        simp only [h2, h2', ↓reduceIte, Nat.sub_sub]

private theorem evalConcat_replicate {α : Type} (axis r : Nat) (t : TensorVal α)
    (hr : r > 0) (hax : axis < t.shape.length) (hpos : ∀ d ∈ t.shape, d > 0) :
    ∃ y, evalConcat axis (List.replicate r t) = some y ∧
      y.shape = t.shape.set axis (t.shape[axis] * r) ∧
      ∀ coords, ValidCoords y.shape coords →
        let inCoords := (List.range t.shape.length).map fun i =>
          if i == axis then coords.getD i 0 % t.shape[axis] else coords.getD i 0
        tensorAtCoords? y coords = tensorAtCoords? t inCoords := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  have hall : t.shape.all (· > 0) = true := list_all_pos_of_forall hpos
  have haxGe : decide (axis >= t.shape.length) = false := decide_eq_false (Nat.not_le_of_gt hax)
  have hcompat : ((t :: List.replicate r' t).all fun u =>
      u.shape.length == t.shape.length && u.shape.all (· > 0) &&
      (List.range t.shape.length).all fun i => i == axis || u.shape.getD i 0 == t.shape.getD i 0) = true := by
    rw [List.all_eq_true]
    intro u hu
    have huEq : u = t := by
      rcases List.mem_cons.mp hu with rfl | hmem
      · rfl
      · exact List.eq_of_mem_replicate hmem
    subst huEq
    simp [hall]
  have hsum : (t :: List.replicate r' t).foldl (fun acc u => acc + u.shape.getD axis 0) 0 =
      t.shape[axis] * (r' + 1) := by
    have haux : ∀ (init k : Nat),
        (List.replicate k t).foldl (fun acc u => acc + u.shape.getD axis 0) init =
          init + t.shape[axis] * k := by
      intro init k
      induction k generalizing init with
      | zero => simp
      | succ k ih =>
        simp only [List.replicate_succ, List.foldl_cons, getD_list_of_lt hax]
        rw [ih]; rw [Nat.mul_succ]; omega
    simp only [List.foldl_cons, Nat.zero_add, getD_list_of_lt hax, haux, Nat.mul_succ]; omega
  have houtSh : ((List.range t.shape.length).map fun i =>
      if i == axis then t.shape[axis] * (r' + 1) else t.shape.getD i 0) =
      t.shape.set axis (t.shape[axis] * (r' + 1)) := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    have hi : i < t.shape.length := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range, List.getElem_set]
    by_cases heq : i = axis
    · subst heq; simp
    · have hne : (i == axis) = false := beq_false_of_ne heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Ne.symm heq]
      exact getD_list_of_lt hi
  have hn0 : 0 < shapeProd t.shape := shapeProd_pos t.shape hpos
  let outSh := (List.range t.shape.length).map fun i =>
    if i == axis then (t :: List.replicate r' t).foldl (fun acc u => acc + u.shape.getD axis 0) 0
    else t.shape.getD i 0
  have hshEq : outSh = t.shape.set axis (t.shape[axis] * (r' + 1)) := by
    dsimp only [outSh]; rw [hsum, houtSh]
  let y : TensorVal α := {
    shape := outSh
    data := fun outIdx =>
      let outCoords := unflatten outSh outIdx.val
      let axCoord := outCoords.getD axis 0
      match concatLookup axis (t :: List.replicate r' t) axCoord with
      | some (srcT, localAx) =>
        let inCoords := (List.range t.shape.length).map fun i =>
          if i == axis then localAx else outCoords.getD i 0
        let fIdx := flatIndex srcT.shape inCoords
        if hlt : fIdx < shapeProd srcT.shape then srcT.data ⟨fIdx, hlt⟩
        else t.data ⟨0, hn0⟩
      | none => t.data ⟨0, hn0⟩
  }
  have heval : evalConcat axis (List.replicate (r' + 1) t) = some y := by
    simp only [List.replicate_succ, evalConcat, hall, Bool.not_true, haxGe, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, hcompat, hn0, ↓reduceDIte, y, outSh]
    rfl
  refine ⟨y, heval, hshEq, ?_⟩
  intro coords hvc
  have hdPos : 0 < t.shape[axis] := hpos _ (List.getElem_mem hax)
  have hyPos : ∀ d ∈ y.shape, d > 0 := by
    change ∀ d ∈ outSh, d > 0
    rw [hshEq]
    intro d hd
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    rw [List.getElem_set]
    split
    · exact Nat.mul_pos hdPos (Nat.succ_pos r')
    · exact hpos _ (List.getElem_mem (by simpa using hj))
  rw [tensorAtCoords_of_valid y coords hvc]
  dsimp only [y]
  rw [unflatten_flatIndex_of_validCoords hyPos hvc]
  have hvcSet : ValidCoords (t.shape.set axis (t.shape[axis] * (r' + 1))) coords := hshEq ▸ hvc
  have haxLt : coords.getD axis 0 < (r' + 1) * t.shape.getD axis 0 := by
    have h1 := hvcSet.2 axis (by simp [hax])
    have hlenS : axis < (t.shape.set axis (t.shape[axis] * (r' + 1))).length := by rw [List.length_set]; exact hax
    rw [getD_list_of_lt hlenS, List.getElem_set_self] at h1
    rw [getD_list_of_lt hax, Nat.mul_comm]
    exact h1
  have hcl := concatLookup_replicate axis (r' + 1) t (coords.getD axis 0)
    (by rw [getD_list_of_lt hax]; exact hdPos) haxLt
  simp only [List.replicate_succ] at hcl
  rw [hcl, getD_list_of_lt hax]
  dsimp only
  have hInValid : ValidCoords t.shape
      ((List.range t.shape.length).map fun i =>
        if i == axis then coords.getD i 0 % t.shape[axis] else coords.getD i 0) := by
    refine ⟨by simp, fun i hi => ?_⟩
    rw [getD_list_of_lt (by simp [hi]), List.getElem_map, List.getElem_range, getD_list_of_lt hi]
    by_cases heq : i = axis
    · subst heq; simp [Nat.mod_lt _ hdPos]
    · have hne : (i == axis) = false := beq_false_of_ne heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have h1 := hvcSet.2 i (by simp [hi])
      have hlenS : i < (t.shape.set axis (t.shape[axis] * (r' + 1))).length := by rw [List.length_set]; exact hi
      rw [getD_list_of_lt hlenS, List.getElem_set_ne (Ne.symm heq)] at h1
      exact h1
  have hInEq : ((List.range t.shape.length).map fun i =>
      if i == axis then coords.getD axis 0 % t.shape[axis] else coords.getD i 0) =
      ((List.range t.shape.length).map fun i =>
        if i == axis then coords.getD i 0 % t.shape[axis] else coords.getD i 0) := by
    refine List.ext_getElem (by simp) fun i hi1 _ => ?_
    simp only [List.getElem_map, List.getElem_range]
    by_cases heq : i = axis
    · subst heq; simp
    · simp [beq_false_of_ne heq]
  rw [hInEq]
  rw [dite_eq_left (flatIndex_lt_of_validCoords hInValid)]
  rw [tensorAtCoords_of_valid t _ hInValid]

private theorem bind_except_ok {α β : Type} {m : Except String α} {f : α → Except String β} {b : β}
    (h : (m >>= f) = Except.ok b) :
    ∃ a, m = Except.ok a ∧ f a = Except.ok b := by
  cases m with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

-- ============================================================================
-- 2. Frozen Spec 1: Constant (`S_wave5_constant_sound`)
-- ============================================================================

theorem wave5_constant_sound : Vane.Spec.S_wave5_constant_sound := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro attrs outputs nodeName outName payload h
    unfold extractVerifiedConstant? isVerifiedConstantOp at h
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hbad : (outputs.size != 1 || outputs[0]!.isEmpty) = true
    · simp only [hbad, ↓reduceIte] at h
      cases h
    · simp only [Bool.not_eq_true] at hbad
      simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hbad
      have hsz : outputs.size = 1 := hbad.1
      have hne : !outputs[0]!.isEmpty = true := by simp [hbad.2]
      by_cases hmult : countConstantValueAttrs attrs > 1
      · simp only [hmult, ↓reduceIte] at h
        cases h
      · simp only [hmult, ↓reduceIte] at h
        suffices hEq : outName = outputs[0]! from ⟨hsz, hEq, hEq ▸ hne⟩
        split at h
        · rename_i t ht
          revert h
          generalize hd : (if t.name.isEmpty then { t with name := outputs[0]! } else t).dimsToNat = r
          cases r with
          | error _ => intro h; simp [Bind.bind, Except.bind] at h
          | ok dims => intro h; simp [Bind.bind, Except.bind, pure, Pure.pure, Except.pure] at h; exact h.1.symm
        · split at h
          · simp [pure, Except.pure] at h; exact h.1.symm
          · split at h
            · simp [pure, Except.pure] at h; exact h.1.symm
            · split at h
              · simp [pure, Except.pure] at h; exact h.1.symm
              · split at h
                · simp [pure, Except.pure] at h; exact h.1.symm
                · cases h
  · intro attrs outputs nodeName hgt
    unfold extractVerifiedConstant? isVerifiedConstantOp
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hbad : (outputs.size != 1 || outputs[0]!.isEmpty) = true
    · simp [hbad, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind, Except.isOk, Except.toBool]
    · simp [hbad, hgt, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind, Except.isOk, Except.toBool]
  · intro nd t dims hsz hne hcnt hattr outName tNamed hdims
    have hf : nd.outputs[0]!.isEmpty = false := by simpa using hne
    have hnotGt : ¬ (countConstantValueAttrs nd.attributes > 1) := by omega
    have htw5 : attrTensorWave5? nd.attributes "value" = some t := by
      unfold attrTensorWave5? attrWave2?
      unfold OnnxNode.attrTensor? OnnxNode.attr? at hattr
      cases h : Array.find? (fun a => a.name == "value") nd.attributes with
      | none => simp [h] at hattr
      | some a => simpa [h] using hattr
    refine ⟨?_, ?_⟩
    · unfold extractVerifiedConstant? isVerifiedConstantOp
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hsz, bne_self_eq_false, hf, Bool.or_self, hnotGt, htw5, hdims, outName, tNamed,
        Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
    · dsimp only [tNamed, outName]
      by_cases he : t.name.isEmpty <;> simp [he]
  · intro v outName nodeName hne
    have hf : outName.isEmpty = false := by simpa using hne
    simp [extractVerifiedConstant?, isVerifiedConstantOp, hf,
      countConstantValueAttrs, countConstantValueAttrsAux, isConstantValueAttrName,
      attrTensorWave5?, attrWave2?, pure, Except.pure]
  · intro v outName nodeName hne
    have hf : outName.isEmpty = false := by simpa using hne
    simp [extractVerifiedConstant?, isVerifiedConstantOp, hf,
      countConstantValueAttrs, countConstantValueAttrsAux, isConstantValueAttrName,
      attrTensorWave5?, attrWave2?, pure, Except.pure]
  · intro fs outName nodeName hne
    have hf : outName.isEmpty = false := by simpa using hne
    simp [extractVerifiedConstant?, isVerifiedConstantOp, hf,
      countConstantValueAttrs, countConstantValueAttrsAux, isConstantValueAttrName,
      attrTensorWave5?, attrFloatsWave5?, attrWave2?, pure, Except.pure]
  · intro is outName nodeName hne
    have hf : outName.isEmpty = false := by simpa using hne
    simp [extractVerifiedConstant?, isVerifiedConstantOp, hf,
      countConstantValueAttrs, countConstantValueAttrsAux, isConstantValueAttrName,
      attrTensorWave5?, attrFloatsWave5?, attrIntsWave5?, attrWave2?, pure, Except.pure]
  · decide
  · decide
  · decide
  · decide
  · decide

-- ============================================================================
-- 3. Frozen Spec 2: Reshape-Family (`Reshape`, `Flatten`, `Squeeze`, `Unsqueeze`)
-- ============================================================================

private theorem evalReshape_graph_of_eq {inDims outShape : Array Nat}
    (hProd : shapeProd outShape.toList = shapeProd inDims.toList)
    (hPos : outShape.all (· > 0) = true)
    (sem : OpSemantics CoreOp UInt16) (hlaw : CoreViewLawful sem)
    (target : Target) (x : TensorVal UInt16) (env : Env UInt16)
    (hxSh : x.shape = inDims.toList) (hEnv0 : env 0 = some x) :
    ∃ y, evalGraphOutputs sem (mkWave5CoreGraph target { shape := inDims, dtype := .fp16 }
        #[{ suffix := "", op := .reshape outShape, inputRefs := #[0], outTy := { shape := outShape, dtype := .fp16 } }]) env = some [y] ∧
      y.shape = outShape.toList ∧
      ∀ (idx : Fin (shapeProd y.shape)), ∃ hlt : idx.val < shapeProd x.shape, y.data idx = x.data ⟨idx.val, hlt⟩ := by
  have hProdX : shapeProd outShape.toList = shapeProd x.shape := hxSh ▸ hProd
  let y : TensorVal UInt16 := {
    shape := outShape.toList
    data := fun idx => x.data ⟨idx.val, hProdX ▸ idx.isLt⟩
  }
  have hEval : sem.evalOp (.reshape outShape) [x] [{ shape := outShape, dtype := .fp16 }] = some [y] := by
    rw [hlaw.reshape_law (.reshape outShape) outShape x _ rfl]
    unfold evalReshape
    simp [hProdX, hPos, y]
  refine ⟨y, evalGraphOutputs_single_step hxSh hEnv0 rfl hEval rfl, rfl, fun idx => ?_⟩
  exact ⟨hProdX ▸ idx.isLt, rfl⟩

private theorem resolveReshapeListAux_invariants (inDims : Array Nat) (allowZero : Bool)
    (rawFull : List Int) (hInPos : ∀ d ∈ inDims.toList, d > 0) :
    ∀ (idx : Nat) (rem : List Int) (negIdx : Option Nat) (kp : Nat)
      (res : List Nat) (neg' : Option Nat) (kp' : Nat),
      kp > 0 →
      (∀ ni, negIdx = some ni → ni < idx) →
      resolveReshapeListAux inDims allowZero rawFull idx rem negIdx kp = .ok (res, neg', kp') →
      res.length = rem.length ∧
      kp' > 0 ∧
      (match negIdx, neg' with
       | none, none =>
         (∀ d ∈ res, d > 0) ∧ kp * shapeProd res = kp'
       | none, some ni =>
         idx ≤ ni ∧ ni < idx + rem.length ∧
         (∀ hlt : ni - idx < res.length, res[ni - idx]'hlt = 0) ∧
         (∀ j (hj : j < res.length), j ≠ ni - idx → res[j] > 0) ∧
         kp * (shapeProd (res.take (ni - idx)) * shapeProd (res.drop (ni - idx + 1))) = kp'
       | some ni0, some ni =>
         ni = ni0 ∧ (∀ d ∈ res, d > 0) ∧ kp * shapeProd res = kp'
       | some _, none => False) := by
  intro idx rem
  induction rem generalizing idx with
  | nil =>
    intro negIdx kp res neg' kp' hkp _ h
    cases h
    cases negIdx with
    | none => exact ⟨rfl, hkp, (fun _ hc => by cases hc), by simp [shapeProd]⟩
    | some ni0 => exact ⟨rfl, hkp, rfl, (fun _ hc => by cases hc), by simp [shapeProd]⟩
  | cons d0 rest ih =>
    intro negIdx kp res neg' kp' hkp hneg h
    unfold resolveReshapeListAux at h
    by_cases hm1 : d0 == -1
    · simp only [hm1, ↓reduceIte] at h
      cases negIdx with
      | some _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
        cases hrec : resolveReshapeListAux inDims allowZero rawFull (idx + 1) rest (some idx) kp with
        | error _ => simp [hrec, Bind.bind, Except.bind] at h
        | ok p =>
          rcases p with ⟨tail, neg1, kp1⟩
          simp only [hrec, Bind.bind, Except.bind, pure, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          have hih := ih (idx + 1) (some idx) kp tail neg1 kp1 hkp (fun _ hEq => by cases hEq; omega) hrec
          rcases hih with ⟨hlen, hkp1, hrest⟩
          cases neg1 with
          | none => exact False.elim hrest
          | some ni =>
            rcases hrest with ⟨rfl, hallPos, hprod⟩
            refine ⟨by simp [hlen], hkp1, Nat.le_refl _, by simp, fun _ => by simp, ?_, ?_⟩
            · intro j hj hne
              cases j with
              | zero => simp at hne
              | succ j => exact hallPos _ (List.getElem_mem (by simpa using hj))
            · simp [shapeProd, hprod]
    · simp only [hm1, Bool.false_eq_true, ↓reduceIte] at h
      have hTail : ∀ (d : Nat) (n0 n1 : Option Nat), d > 0 →
          (∀ ni, n0 = some ni → ni < idx) →
          (if kp * d > 18446744073709551615 then
            throw "Reshape element count overflow"
           else do
            let (tail, neg', kp') ← resolveReshapeListAux inDims allowZero rawFull (idx + 1) rest n0 (kp * d)
            pure (d :: tail, neg', kp') : Except String (List Nat × Option Nat × Nat)) = .ok (res, n1, kp') →
          res.length = (d0 :: rest).length ∧ kp' > 0 ∧
          (match n0, n1 with
           | none, none => (∀ d ∈ res, d > 0) ∧ kp * shapeProd res = kp'
           | none, some ni =>
             idx ≤ ni ∧ ni < idx + (d0 :: rest).length ∧
             (∀ hlt : ni - idx < res.length, res[ni - idx]'hlt = 0) ∧
             (∀ j (hj : j < res.length), j ≠ ni - idx → res[j] > 0) ∧
             kp * (shapeProd (res.take (ni - idx)) * shapeProd (res.drop (ni - idx + 1))) = kp'
           | some ni0, some ni => ni = ni0 ∧ (∀ d ∈ res, d > 0) ∧ kp * shapeProd res = kp'
           | some _, none => False) := by
        intro d n0 n1 hdPos hn0 hT
        dsimp only at hT
        split at hT
        · cases hT
        · cases hrec : resolveReshapeListAux inDims allowZero rawFull (idx + 1) rest n0 (kp * d) with
          | error _ => simp only [hrec, Bind.bind, Except.bind] at hT; cases hT
          | ok p =>
            rcases p with ⟨tail, neg1, kp1⟩
            simp only [hrec, Bind.bind, Except.bind, pure, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hT
            rcases hT with ⟨rfl, rfl, rfl⟩
            have hih := ih (idx + 1) n0 (kp * d) tail neg1 kp1 (Nat.mul_pos hkp hdPos)
              (fun ni hEq => Nat.lt_trans (hn0 ni hEq) (Nat.lt_succ_self idx)) hrec
            rcases hih with ⟨hlen, hkp1, hrest⟩
            refine ⟨by simp [hlen], hkp1, ?_⟩
            cases n0 with
            | none =>
              cases neg1 with
              | none =>
                rcases hrest with ⟨hallPos, hprod⟩
                refine ⟨fun x hx => ?_, ?_⟩
                · rcases List.mem_cons.mp hx with rfl | hx'
                  · exact hdPos
                  · exact hallPos x hx'
                · simp only [shapeProd]; rw [← Nat.mul_assoc]; exact hprod
              | some ni =>
                rcases hrest with ⟨hlo, hhi, hzero, hallPos, hprod⟩
                have hsub : ni - idx = (ni - (idx + 1)) + 1 := by omega
                refine ⟨by omega, by simp; omega, fun _ => ?_, ?_, ?_⟩
                · simp [hsub, hzero]
                · intro j hj hne
                  cases j with
                  | zero => exact hdPos
                  | succ j => exact hallPos j (Nat.lt_of_succ_lt_succ hj) (by omega)
                · simp only [hsub, List.take_succ_cons, List.drop_succ_cons, shapeProd]
                  rw [← hprod]; ac_rfl
            | some ni0 =>
              cases neg1 with
              | none => exact False.elim hrest
              | some ni =>
                rcases hrest with ⟨rfl, hallPos, hprod⟩
                refine ⟨rfl, fun x hx => ?_, ?_⟩
                · rcases List.mem_cons.mp hx with rfl | hx'
                  · exact hdPos
                  · exact hallPos x hx'
                · simp only [shapeProd]; rw [← Nat.mul_assoc]; exact hprod
      by_cases h0 : (d0 == 0 && !allowZero) = true
      · simp only [h0, ↓reduceIte] at h
        by_cases hlt : idx < inDims.size
        · simp only [hlt, ↓reduceDIte, pure, Pure.pure, Except.pure, Bind.bind, Except.bind] at h
          exact hTail inDims[idx] negIdx neg' (hInPos _ (List.getElem_mem (by simpa using hlt))) hneg h
        · simp only [hlt, ↓reduceDIte] at h; cases h
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hle : d0 ≤ 0
        · simp only [hle, ↓reduceIte] at h; cases h
        · simp only [hle, ↓reduceIte, pure, Pure.pure, Except.pure, Bind.bind, Except.bind] at h
          exact hTail d0.toNat negIdx neg' (by omega) hneg h

private theorem resolveReshapeListAux_entries (inDims : Array Nat) (allowZero : Bool) (rawFull : List Int) :
    ∀ (idx : Nat) (l : List Int) (negIdx : Option Nat) (kp : Nat)
      (out : List Nat) (neg' : Option Nat) (kp' : Nat),
      (∀ ni, negIdx = some ni → ni < idx) →
      resolveReshapeListAux inDims allowZero rawFull idx l negIdx kp = .ok (out, neg', kp') →
      out.length = l.length ∧
      (∀ j (hj : j < l.length),
        (l[j] > 0 → neg' ≠ some (idx + j) ∧ out.getD j 0 = l[j].toNat) ∧
        (l[j] = 0 → !allowZero = true → neg' ≠ some (idx + j) ∧ idx + j < inDims.size ∧ out.getD j 0 = inDims.getD (idx + j) 0)) := by
  intro idx l
  induction l generalizing idx with
  | nil =>
    intro negIdx kp out neg' kp' _ h
    cases h; exact ⟨rfl, fun j hj => by simp at hj⟩
  | cons d0 rest ih =>
    intro negIdx kp out neg' kp' hneg h
    unfold resolveReshapeListAux at h
    by_cases hneg1 : d0 = -1
    · simp only [hneg1, beq_self_eq_true, ↓reduceIte] at h
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
      · cases hrec : resolveReshapeListAux inDims allowZero rawFull (idx + 1) rest (some idx) kp with
        | error _ => simp [hrec, Bind.bind, Except.bind] at h
        | ok p =>
          rcases p with ⟨tail, neg1, kp1⟩
          simp only [hrec, Bind.bind, Except.bind, pure, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          have hih := ih (idx + 1) (some idx) kp tail neg1 kp1
            (fun ni hEq => by cases hEq; exact Nat.lt_succ_self idx) hrec
          refine ⟨by simp [hih.1], fun j hj => ?_⟩
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero, hneg1]
            exact ⟨fun hgt => by omega, fun hz _ => by omega⟩
          | succ j =>
            have hrecJ := hih.2 j (Nat.lt_of_succ_lt_succ hj)
            simpa [Nat.add_assoc, Nat.add_comm 1 j] using hrecJ
    · simp only [beq_false_of_ne hneg1, Bool.false_eq_true, ↓reduceIte] at h
      have hTail : ∀ (d : Nat) (n0 : Option Nat),
          (∀ ni, n0 = some ni → ni < idx) →
          (if kp * d > 18446744073709551615 then
            throw "Reshape element count overflow"
           else do
            let (tail, neg', kp') ← resolveReshapeListAux inDims allowZero rawFull (idx + 1) rest n0 (kp * d)
            pure (d :: tail, neg', kp') : Except String (List Nat × Option Nat × Nat)) = .ok (out, neg', kp') →
          out.length = rest.length + 1 ∧
          (neg' ≠ some idx) ∧
          (out.getD 0 0 = d) ∧
          (∀ j (hj : j < rest.length),
            (rest[j] > 0 → neg' ≠ some (idx + (j + 1)) ∧ out.getD (j + 1) 0 = rest[j].toNat) ∧
            (rest[j] = 0 → !allowZero = true → neg' ≠ some (idx + (j + 1)) ∧ idx + (j + 1) < inDims.size ∧ out.getD (j + 1) 0 = inDims.getD (idx + (j + 1)) 0)) := by
        intro d n0 hn0 hT
        dsimp only at hT
        split at hT
        · cases hT
        · cases hrec : resolveReshapeListAux inDims allowZero rawFull (idx + 1) rest n0 (kp * d) with
          | error _ => simp only [hrec, Bind.bind, Except.bind] at hT; cases hT
          | ok p =>
            rcases p with ⟨tail, neg1, kp1⟩
            simp only [hrec, Bind.bind, Except.bind, pure, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hT
            rcases hT with ⟨rfl, rfl, rfl⟩
            have hih := ih (idx + 1) n0 (kp * d) tail neg1 kp1
              (fun ni hEq => Nat.lt_trans (hn0 ni hEq) (Nat.lt_succ_self idx)) hrec
            have hneIdx : neg1 ≠ some idx := by
              intro hEq
              have hno : ∀ (idx' : Nat) (rs : List Int) (n' : Option Nat) (k' : Nat) (tl : List Nat) (ng : Option Nat) (kp2 : Nat),
                  (∀ ni, n' = some ni → ni < idx) → idx < idx' →
                  resolveReshapeListAux inDims allowZero rawFull idx' rs n' k' = .ok (tl, ng, kp2) →
                  ng ≠ some idx := by
                intro idx' rs
                induction rs generalizing idx' with
                | nil =>
                  intro n' k' tl ng kp2 hn' _ h0
                  cases h0; intro heq; have := hn' idx heq; omega
                | cons x xs ihx =>
                  intro n' k' tl ng kp2 hn' hlt' h0
                  unfold resolveReshapeListAux at h0
                  by_cases hx : x = -1
                  · simp only [hx, beq_self_eq_true, ↓reduceIte] at h0
                    split at h0
                    · cases h0
                    · cases hr : resolveReshapeListAux inDims allowZero rawFull (idx' + 1) xs (some idx') k' with
                      | error _ => simp [hr, Bind.bind, Except.bind] at h0
                      | ok q =>
                        rcases q with ⟨tl', ng', kp'⟩
                        simp only [hr, Bind.bind, Except.bind, pure, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
                        rcases h0 with ⟨_, rfl, _⟩
                        have hpres : ∀ (i2 : Nat) (ys : List Int) (k2 : Nat) (t2 : List Nat) (g2 : Option Nat) (kp3 : Nat),
                            resolveReshapeListAux inDims allowZero rawFull i2 ys (some idx') k2 = .ok (t2, g2, kp3) →
                            g2 = some idx' := by
                          intro i2 ys
                          induction ys generalizing i2 with
                          | nil => intro k2 t2 g2 kp3 h2; cases h2; rfl
                          | cons y ys ihy =>
                            intro k2 t2 g2 kp3 h2
                            unfold resolveReshapeListAux at h2
                            by_cases hy : y = -1
                            · simp [hy, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h2
                            · simp only [beq_false_of_ne hy, Bool.false_eq_true, ↓reduceIte] at h2
                              have hStep : ∀ (d2 : Nat),
                                  (if k2 * d2 > 18446744073709551615 then
                                     throw "Reshape element count overflow"
                                   else do
                                     let (tail, neg', kp') ← resolveReshapeListAux inDims allowZero rawFull (i2 + 1) ys (some idx') (k2 * d2)
                                     pure (d2 :: tail, neg', kp') : Except String (List Nat × Option Nat × Nat)) = .ok (t2, g2, kp3) →
                                  g2 = some idx' := by
                                intro d2 hd2
                                split at hd2
                                · cases hd2
                                · cases hr2 : resolveReshapeListAux inDims allowZero rawFull (i2 + 1) ys (some idx') (k2 * d2) with
                                  | error _ => simp only [hr2, Bind.bind, Except.bind] at hd2; cases hd2
                                  | ok q2 =>
                                    rcases q2 with ⟨_, g2', _⟩
                                    simp only [hr2, Bind.bind, Except.bind, pure, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hd2
                                    rcases hd2 with ⟨_, rfl, _⟩
                                    exact ihy (i2 + 1) (k2 * d2) _ g2' _ hr2
                              by_cases hy0 : (y == 0 && !allowZero) = true
                              · simp only [hy0, ↓reduceIte] at h2
                                by_cases hlt2 : i2 < inDims.size
                                · simp only [hlt2, ↓reduceDIte, pure, Pure.pure, Except.pure, Bind.bind, Except.bind] at h2
                                  exact hStep inDims[i2] h2
                                · simp only [hlt2, ↓reduceDIte] at h2; cases h2
                              · simp only [hy0, Bool.false_eq_true, ↓reduceIte] at h2
                                by_cases hyle : y ≤ 0
                                · simp only [hyle, ↓reduceIte] at h2; cases h2
                                · simp only [hyle, ↓reduceIte, pure, Pure.pure, Except.pure, Bind.bind, Except.bind] at h2
                                  exact hStep y.toNat h2
                        rw [hpres (idx' + 1) xs k' tl' ng' kp' hr]
                        intro hEq'; cases hEq'; omega
                  · simp only [beq_false_of_ne hx, Bool.false_eq_true, ↓reduceIte] at h0
                    have hStep : ∀ (d2 : Nat),
                        (if k' * d2 > 18446744073709551615 then
                           throw "Reshape element count overflow"
                         else do
                           let (tail, neg', kp') ← resolveReshapeListAux inDims allowZero rawFull (idx' + 1) xs n' (k' * d2)
                           pure (d2 :: tail, neg', kp') : Except String (List Nat × Option Nat × Nat)) = .ok (tl, ng, kp2) →
                        ng ≠ some idx := by
                      intro d2 hd2
                      split at hd2
                      · cases hd2
                      · cases hr2 : resolveReshapeListAux inDims allowZero rawFull (idx' + 1) xs n' (k' * d2) with
                        | error _ => simp only [hr2, Bind.bind, Except.bind] at hd2; cases hd2
                        | ok q2 =>
                          rcases q2 with ⟨tl', ng', kp'⟩
                          simp only [hr2, Bind.bind, Except.bind, pure, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hd2
                          rcases hd2 with ⟨_, rfl, _⟩
                          exact ihx (idx' + 1) n' (k' * d2) tl' ng' kp' hn' (by omega) hr2
                    by_cases hx0 : (x == 0 && !allowZero) = true
                    · simp only [hx0, ↓reduceIte] at h0
                      by_cases hlt2 : idx' < inDims.size
                      · simp only [hlt2, ↓reduceDIte, pure, Pure.pure, Except.pure, Bind.bind, Except.bind] at h0
                        exact hStep inDims[idx'] h0
                      · simp only [hlt2, ↓reduceDIte] at h0; cases h0
                    · simp only [hx0, Bool.false_eq_true, ↓reduceIte] at h0
                      by_cases hxle : x ≤ 0
                      · simp only [hxle, ↓reduceIte] at h0; cases h0
                      · simp only [hxle, ↓reduceIte, pure, Pure.pure, Except.pure, Bind.bind, Except.bind] at h0
                        exact hStep x.toNat h0
              exact hno (idx + 1) rest n0 (kp * d) tail neg1 kp1 hn0 (Nat.lt_succ_self idx) hrec hEq
            refine ⟨by simp [hih.1], hneIdx, rfl, fun j hj => ?_⟩
            have hrecJ := hih.2 j hj
            simpa [Nat.add_assoc, Nat.add_comm 1 j] using hrecJ
      by_cases h0 : (d0 == 0 && !allowZero) = true
      · simp only [h0, ↓reduceIte] at h
        by_cases hlt : idx < inDims.size
        · simp only [hlt, ↓reduceDIte, pure, Pure.pure, Except.pure, Bind.bind, Except.bind] at h
          have ht := hTail inDims[idx] negIdx hneg h
          refine ⟨ht.1, fun j hj => ?_⟩
          cases j with
          | zero =>
            have hd0 : d0 = 0 := by simp only [Bool.and_eq_true, beq_iff_eq] at h0; exact h0.1
            simp only [List.getElem_cons_zero, hd0]
            refine ⟨fun hgt => by omega, fun _ _ => ⟨ht.2.1, hlt, ?_⟩⟩
            simpa [getD_array_of_lt hlt] using ht.2.2.1
          | succ j => exact ht.2.2.2 j (Nat.lt_of_succ_lt_succ hj)
        · simp only [hlt, ↓reduceDIte] at h; cases h
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hle : d0 ≤ 0
        · simp only [hle, ↓reduceIte] at h; cases h
        · simp only [hle, ↓reduceIte, pure, Pure.pure, Except.pure, Bind.bind, Except.bind] at h
          have hdGt : d0 > 0 := by omega
          have ht := hTail d0.toNat negIdx hneg h
          refine ⟨ht.1, fun j hj => ?_⟩
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero]
            exact ⟨fun _ => ⟨ht.2.1, ht.2.2.1⟩, fun hz _ => by omega⟩
          | succ j => exact ht.2.2.2 j (Nat.lt_of_succ_lt_succ hj)

private theorem planReshapeShape_sound {inDims : Array Nat} {raw : Array Int}
    {allowZero : Bool} {outShape : Array Nat}
    (hInPos : inDims.all (· > 0) = true)
    (hPlan : planReshapeShape inDims raw allowZero = .ok outShape) :
    outShape.size = raw.size ∧
    (∀ i (hi : i < raw.size),
      (raw[i] > 0 → outShape.getD i 0 = raw[i].toNat) ∧
      (raw[i] = 0 → !allowZero = true → i < inDims.size ∧ outShape.getD i 0 = inDims.getD i 0)) ∧
    shapeProd outShape.toList = shapeProd inDims.toList ∧
    outShape.all (· > 0) = true ∧
    (outShape.size = 2 ∨ outShape.size = 3 ∨ outShape.size = 4) ∧
    ((outShape.size = 2 ∨ outShape.size = 4) → outShape[0]! = 1) := by
  unfold planReshapeShape at hPlan
  by_cases hemp : raw.isEmpty
  · simp [hemp, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hPlan
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hPlan
    cases hrec : resolveReshapeListAux inDims allowZero raw.toList 0 raw.toList none 1 with
    | error _ => simp [hrec, Bind.bind, Except.bind] at hPlan
    | ok p =>
      rcases p with ⟨res0, negIdx, kp⟩
      simp only [hrec, Bind.bind, Except.bind] at hPlan
      have hinv := resolveReshapeListAux_invariants inDims allowZero raw.toList
        (list_all_pos_of_array hInPos) 0 raw.toList none 1 res0 negIdx kp Nat.zero_lt_one
        (fun _ h => by cases h) hrec
      have hent := resolveReshapeListAux_entries inDims allowZero raw.toList
        0 raw.toList none 1 res0 negIdx kp (fun _ h => by cases h) hrec
      rcases hinv with ⟨hlen, hkpPos, hrest⟩
      have hTailGen : ∀ (resList : List Nat) (e1 e2 e3 : String),
          resList.length = raw.size →
          (∀ i (hi : i < raw.size),
            (raw[i] > 0 → resList.getD i 0 = raw[i].toNat) ∧
            (raw[i] = 0 → !allowZero = true → i < inDims.size ∧ resList.getD i 0 = inDims.getD i 0)) →
          shapeProd resList = shapeProd inDims.toList →
          (∀ d ∈ resList, d > 0) →
          (if (resList.toArray.size == 4) = true then
             if (resList.toArray[0]! != 1) = true then
               match (throw e1 : Except String Unit) with
               | Except.error err => Except.error err
               | Except.ok _ => Except.ok resList.toArray
             else Except.ok resList.toArray
           else if (resList.toArray.size == 2) = true then
             if (resList.toArray[0]! != 1) = true then
               match (throw e2 : Except String Unit) with
               | Except.error err => Except.error err
               | Except.ok _ => Except.ok resList.toArray
             else Except.ok resList.toArray
           else if (resList.toArray.size != 3) = true then
             match (throw e3 : Except String Unit) with
             | Except.error err => Except.error err
             | Except.ok _ => Except.ok resList.toArray
           else Except.ok resList.toArray) = .ok outShape →
          outShape.size = raw.size ∧
          (∀ i (hi : i < raw.size),
            (raw[i] > 0 → outShape.getD i 0 = raw[i].toNat) ∧
            (raw[i] = 0 → !allowZero = true → i < inDims.size ∧ outShape.getD i 0 = inDims.getD i 0)) ∧
          shapeProd outShape.toList = shapeProd inDims.toList ∧
          outShape.all (· > 0) = true ∧
          (outShape.size = 2 ∨ outShape.size = 3 ∨ outShape.size = 4) ∧
          ((outShape.size = 2 ∨ outShape.size = 4) → outShape[0]! = 1) := by
        intro resList e1 e2 e3 hLenR hEntR hProd hallPos hT
        have hOutEq : outShape = resList.toArray ∧
            (outShape.size = 2 ∨ outShape.size = 3 ∨ outShape.size = 4) ∧
            ((outShape.size = 2 ∨ outShape.size = 4) → outShape[0]! = 1) := by
          split at hT
          · rename_i h4
            have h4' : resList.toArray.size = 4 := by simpa using h4
            split at hT
            · simp [throw, throwThe, MonadExceptOf.throw] at hT
            · rename_i hb
              have hb' : resList.toArray[0]! = 1 := by simpa using hb
              cases hT
              exact ⟨rfl, Or.inr (Or.inr h4'), fun _ => hb'⟩
          · split at hT
            · rename_i _ h2
              have h2' : resList.toArray.size = 2 := by simpa using h2
              split at hT
              · simp [throw, throwThe, MonadExceptOf.throw] at hT
              · rename_i hb
                have hb' : resList.toArray[0]! = 1 := by simpa using hb
                cases hT
                exact ⟨rfl, Or.inl h2', fun _ => hb'⟩
            · split at hT
              · simp [throw, throwThe, MonadExceptOf.throw] at hT
              · rename_i _ _ h3
                have h3' : resList.toArray.size = 3 := by simpa using h3
                cases hT
                exact ⟨rfl, Or.inr (Or.inl h3'), fun hc => by omega⟩
        rcases hOutEq with ⟨rfl, hRk, hB⟩
        refine ⟨by simpa using hLenR, fun i hi => ?_, hProd, array_all_pos_of_forall hallPos, hRk, hB⟩
        have hgd : resList.toArray.getD i 0 = resList.getD i 0 := by
          rw [getD_array_of_lt (by simpa [hLenR] using hi), getD_list_of_lt (by omega)]; rfl
        rw [hgd]; exact hEntR i hi
      cases negIdx with
      | none =>
        rcases hrest with ⟨hallPos, hprod⟩
        simp only [Nat.one_mul] at hprod
        by_cases hne : (kp != shapeProd inDims.toList) = true
        · simp [hne, throw, throwThe, MonadExceptOf.throw] at hPlan
        · have heq : kp = shapeProd inDims.toList := by simpa [bne] using hne
          simp only [hne, Bool.false_eq_true, ↓reduceIte, pure, Pure.pure, Except.pure] at hPlan
          exact hTailGen res0 _ _ _ (by simpa using hlen)
            (fun i hi => by
              have he := hent.2 i (by simpa using hi)
              refine ⟨fun hgt => (he.1 (by simpa using hgt)).2, fun hz haz => ?_⟩
              have h2 := he.2 (by simpa using hz) haz
              exact ⟨by simpa using h2.2.1, by simpa using h2.2.2⟩)
            (hprod.trans heq) hallPos hPlan
      | some ni =>
        rcases hrest with ⟨_, hniLt, hzero, hallPos, hprod⟩
        simp only [Nat.zero_add, Nat.sub_zero, Nat.one_mul] at hniLt hzero hallPos hprod
        have hniRes : ni < res0.length := by omega
        by_cases hbad1 : (kp == 0 || shapeProd inDims.toList % kp != 0) = true
        · simp [hbad1, throw, throwThe, MonadExceptOf.throw] at hPlan
        · by_cases hbad2 : (shapeProd inDims.toList / kp == 0) = true
          · simp [hbad1, hbad2, throw, throwThe, MonadExceptOf.throw] at hPlan
          · have hmod : shapeProd inDims.toList % kp = 0 := by
              simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or] at hbad1
              omega
            have hdivPos : shapeProd inDims.toList / kp > 0 := by
              have hne0 : shapeProd inDims.toList / kp ≠ 0 := by simpa [beq_iff_eq] using hbad2
              exact Nat.pos_of_ne_zero hne0
            simp only [hbad1, hbad2, Bool.false_eq_true, ↓reduceIte, pure, Pure.pure, Except.pure] at hPlan
            apply hTailGen (listSetAt res0 ni (shapeProd inDims.toList / kp)) _ _ _
              (by rw [listSetAt_length]; simpa using hlen) _ _ _ hPlan
            · intro i hi
              have hi0 : i < res0.length := by simpa [hlen] using hi
              have he := hent.2 i (by simpa using hi)
              have hgdSet : (listSetAt res0 ni (shapeProd inDims.toList / kp)).getD i 0 =
                  (if i == ni then shapeProd inDims.toList / kp else res0[i]'hi0) := by
                rw [getD_list_of_lt (by rw [listSetAt_length]; exact hi0),
                    listSetAt_getElem res0 ni i _ hi0]
              have hgd0 : res0.getD i 0 = res0[i]'hi0 := getD_list_of_lt hi0
              refine ⟨fun hgt => ?_, fun hz haz => ?_⟩
              · have ⟨hneNi, hval⟩ := he.1 (by simpa using hgt)
                have hneI : i ≠ ni := fun hEq => hneNi (by simp [hEq])
                rw [hgdSet, beq_false_of_ne hneI, ← hgd0]; exact hval
              · have ⟨hneNi, hltIn, hval⟩ := he.2 (by simpa using hz) haz
                have hneI : i ≠ ni := fun hEq => hneNi (by simp [hEq])
                refine ⟨by simpa using hltIn, ?_⟩
                rw [hgdSet, beq_false_of_ne hneI, ← hgd0]; simpa using hval
            · rw [shapeProd_listSetAt_zero res0 ni _ hniRes (hzero hniRes), Nat.mul_assoc, hprod,
                Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)]
            · intro d hd
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
              have hj0 : j < res0.length := by rw [listSetAt_length] at hj; exact hj
              rw [listSetAt_getElem res0 ni j _ hj0]
              by_cases hjeq : j = ni
              · subst hjeq; simp [hdivPos]
              · simp [beq_false_of_ne hjeq, hallPos j hj0 hjeq]

private theorem planFlattenShape_sound {inDims : Array Nat} {ax0 : Int} {outShape : Array Nat}
    (hInPos : inDims.all (· > 0) = true)
    (hPlan : planFlattenShape inDims ax0 = .ok outShape) :
    let axInt := if ax0 < 0 then ax0 + (inDims.size : Int) else ax0
    0 ≤ axInt ∧ axInt ≤ (inDims.size : Int) ∧
    shapeProd (inDims.toList.take axInt.toNat) = 1 ∧
    outShape = #[1, shapeProd (inDims.toList.drop axInt.toNat)] ∧
    outShape.size = 2 ∧ outShape[0]! = 1 ∧
    shapeProd outShape.toList = shapeProd inDims.toList ∧
    outShape.all (· > 0) = true := by
  unfold planFlattenShape computeFlattenShapeWave5 at hPlan
  dsimp only at hPlan ⊢
  generalize hax : (if ax0 < 0 then ax0 + (inDims.size : Int) else ax0) = axInt at hPlan ⊢
  split at hPlan
  · cases hPlan
  · rename_i hbounds
    have hb : 0 ≤ axInt ∧ axInt ≤ (inDims.size : Int) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbounds; omega
    simp only [pure, Pure.pure, Except.pure, Bind.bind, Except.bind] at hPlan
    let ax := axInt.toNat
    split at hPlan
    · cases hPlan
    · rename_i hnd0
      have hd0 : shapeProd (inDims.toList.take ax) = 1 := by simpa [ax] using hnd0
      cases hPlan
      have hsplit : shapeProd (inDims.toList.take ax) * shapeProd (inDims.toList.drop ax) =
          shapeProd inDims.toList := by
        rw [← shapeProd_append, List.take_append_drop]
      rw [hd0, Nat.one_mul] at hsplit
      have hpos : shapeProd inDims.toList > 0 := shapeProd_pos _ (list_all_pos_of_array hInPos)
      refine ⟨hb.1, hb.2, hd0, rfl, rfl, rfl, ?_, ?_⟩
      · simp only [shapeProd, Nat.one_mul, Nat.mul_one]
        exact hsplit
      · apply array_all_pos_of_forall
        intro d hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · exact Nat.zero_lt_one
        · exact hsplit.symm ▸ hpos

private theorem unitAxisIndicesAux_all_one :
    ∀ (i : Nat) (l : List Nat) (a : Nat),
      a ∈ unitAxisIndicesAux i l → i ≤ a ∧ a < i + l.length ∧ ∀ hlt : a - i < l.length, l[a - i]'hlt = 1 := by
  intro i l
  induction l generalizing i with
  | nil => intro a ha; cases ha
  | cons d ds ih =>
    intro a ha
    unfold unitAxisIndicesAux at ha
    by_cases h1 : d = 1
    · simp only [h1, beq_self_eq_true, ↓reduceIte, List.mem_cons] at ha
      rcases ha with rfl | ha'
      · exact ⟨Nat.le_refl _, by simp, fun _ => by simp [h1]⟩
      · have h := ih (i + 1) a ha'
        have hsub : a - i = (a - (i + 1)) + 1 := by omega
        exact ⟨by omega, by simp; omega, fun _ => by simp [hsub, h.2.2 (by omega)]⟩
    · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte] at ha
      have h := ih (i + 1) a ha
      have hsub : a - i = (a - (i + 1)) + 1 := by omega
      exact ⟨by omega, by simp; omega, fun _ => by simp [hsub, h.2.2 (by omega)]⟩

private theorem normalizeSqueezeAxesAux_all_one (inShape : Array Nat) :
    ∀ (raw : List Int) (acc out : List Nat),
      (∀ a ∈ acc, inShape.getD a 0 = 1) →
      normalizeSqueezeAxesAux inShape raw acc = .ok out →
      ∀ a ∈ out, inShape.getD a 0 = 1 := by
  intro raw
  induction raw with
  | nil =>
    intro acc out hacc h
    cases h; exact hacc
  | cons a0 rest ih =>
    intro acc out hacc h
    unfold normalizeSqueezeAxesAux at h
    dsimp only at h
    generalize ha : (if a0 < 0 then a0 + (inShape.size : Int) else a0) = aInt at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
    · split at h
      · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
      · split at h
        · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
        · rename_i _ _ hne1
          have h1 : inShape.getD aInt.toNat 0 = 1 := by simpa using hne1
          apply ih (acc ++ [aInt.toNat]) out _ h
          intro a ha'
          rcases List.mem_append.mp ha' with h2 | h3
          · exact hacc a h2
          · simp only [List.mem_singleton] at h3; subst h3; exact h1

private theorem filterOutAxesAux_invariants (dropSet : List Nat) (inShape : Array Nat) :
    ∀ (i : Nat) (rem : List Nat),
      (∀ k (hk : k < rem.length), rem[k] = inShape.getD (i + k) 0) →
      (∀ a ∈ dropSet, inShape.getD a 0 = 1) →
      shapeProd (filterOutAxesAux dropSet i rem) = shapeProd rem ∧
      (filterOutAxesAux dropSet i rem).length ≤ rem.length ∧
      (∀ d ∈ filterOutAxesAux dropSet i rem, d ∈ rem) := by
  intro i rem
  induction rem generalizing i with
  | nil =>
    intro _ _; exact ⟨rfl, Nat.le_refl 0, fun _ h => h⟩
  | cons d ds ih =>
    intro hrem hdrop
    have hih := ih (i + 1) (fun k hk => by
      have := hrem (k + 1) (Nat.succ_lt_succ hk)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using this) hdrop
    unfold filterOutAxesAux
    by_cases hc : dropSet.contains i
    · simp only [hc, ↓reduceIte]
      have hd1 : d = 1 := by
        have h0 := hrem 0 (Nat.zero_lt_succ _)
        simp only [List.getElem_cons_zero, Nat.add_zero] at h0
        rw [h0]; exact hdrop i (List.contains_iff_mem.mp hc)
      refine ⟨by rw [hih.1, shapeProd, hd1, Nat.one_mul], by simp; omega,
        fun x hx => List.mem_cons_of_mem d (hih.2.2 x hx)⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by simp [shapeProd, hih.1], by simp; omega, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem d (hih.2.2 x hx')

private theorem filterOutAxesAux_unitAxisIndices_eq :
    ∀ (i : Nat) (l : List Nat),
      filterOutAxesAux (unitAxisIndicesAux i l) i l = l.filter (· != 1) := by
  intro i l
  induction l generalizing i with
  | nil => rfl
  | cons d ds ih =>
    have hnotMem : ∀ (j : Nat) (m : List Nat) (a : Nat), a ∈ unitAxisIndicesAux j m → j ≤ a :=
      fun j m a ha => (unitAxisIndicesAux_all_one j m a ha).1
    have hnot : (unitAxisIndicesAux (i + 1) ds).contains i = false := by
      cases hc : (unitAxisIndicesAux (i + 1) ds).contains i with
      | false => rfl
      | true => have := hnotMem (i + 1) ds i (List.contains_iff_mem.mp hc); omega
    have hdropHead : ∀ (dropSet : List Nat) (j : Nat) (m : List Nat) (a : Nat),
        a < j → filterOutAxesAux (a :: dropSet) j m = filterOutAxesAux dropSet j m := by
      intro dropSet j m a hlt
      induction m generalizing j with
      | nil => rfl
      | cons x xs ihx =>
        unfold filterOutAxesAux
        have hne : a ≠ j := by omega
        have hc : (a :: dropSet).contains j = dropSet.contains j := by
          simp only [List.contains_cons, beq_false_of_ne (Ne.symm hne), Bool.false_or]
        rw [hc]; cases dropSet.contains j <;> simp [ihx (j + 1) (by omega)]
    unfold unitAxisIndicesAux filterOutAxesAux
    by_cases h1 : d = 1
    · subst h1
      simp only [beq_self_eq_true, ↓reduceIte, List.contains_cons, Bool.true_or, List.filter_cons,
        bne_self_eq_false, Bool.false_eq_true]
      rw [hdropHead _ (i + 1) ds i (Nat.lt_succ_self i), ih (i + 1)]
    · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte, hnot, List.filter_cons,
        bne_iff_ne, ne_eq, h1, not_false_eq_true]
      rw [ih (i + 1)]

private theorem count_in_range_of_nodup :
    ∀ (s : List Nat), s.Nodup →
      ∀ (i len : Nat), (∀ a ∈ s, a < i + len) →
        (s.filter fun a => decide (i ≤ a)).length =
          ((List.range len).map (· + i)).countP (fun k => s.contains k) := by
  intro s
  induction s with
  | nil =>
    intro _ i len _
    simp
  | cons x xs ih =>
    intro hnd i len hlt
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hxNotMem, hndXs⟩
    have hxLt : x < i + len := hlt x (List.mem_cons_self ..)
    have hxsLt : ∀ a ∈ xs, a < i + len := fun a ha => hlt a (List.mem_cons_of_mem x ha)
    have hih := ih hndXs i len hxsLt
    have hSplitCount : ∀ (l : List Nat),
        l.countP (fun k => (x :: xs).contains k) =
          l.countP (fun k => k == x) + l.countP (fun k => xs.contains k) := by
      intro l
      induction l with
      | nil => rfl
      | cons y ys ihl =>
        rw [List.countP_cons, List.countP_cons, List.countP_cons, ihl]
        by_cases hyx : y = x
        · subst hyx
          have hnotC : xs.contains y = false := by
            cases hc : xs.contains y with
            | false => rfl
            | true => exact absurd (List.contains_iff_mem.mp hc) hxNotMem
          have hmem : (y :: xs).contains y = true := by simp
          simp only [hmem, beq_self_eq_true, hnotC, ↓reduceIte, Bool.false_eq_true]
          omega
        · have hne1 : (y == x) = false := beq_false_of_ne hyx
          have hmem : (x :: xs).contains y = xs.contains y := by
            simp only [List.contains_cons, hne1, Bool.false_or]
          rw [hmem, hne1]
          cases xs.contains y <;> simp <;> omega
    have hCountX : ∀ (j n : Nat), x < j + n →
        ((List.range n).map (· + j)).countP (fun k => k == x) = if j ≤ x then 1 else 0 := by
      intro j n
      induction n generalizing j with
      | zero =>
        intro h
        have hnj : ¬ (j ≤ x) := by omega
        simp [hnj]
      | succ n ihn =>
        intro h
        have hr : (List.range (n + 1)).map (· + j) = j :: (List.range n).map (· + (j + 1)) := by
          refine List.ext_getElem (by simp) fun k _ _ => ?_
          cases k <;> simp <;> omega
        rw [hr, List.countP_cons]
        by_cases hjx : j = x
        · subst hjx
          have hzero : ((List.range n).map (· + (j + 1))).countP (fun k => k == j) = 0 := by
            rw [List.countP_eq_zero]
            intro y hy
            simp only [List.mem_map, List.mem_range] at hy
            rcases hy with ⟨k, _, rfl⟩
            simp; omega
          simp [hzero]
        · rw [beq_false_of_ne hjx]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hstep := ihn (j + 1) (by omega)
          by_cases hle : j ≤ x
          · have hle' : j + 1 ≤ x := by omega
            simp only [hle, hle', ↓reduceIte] at hstep ⊢; exact hstep
          · have hle' : ¬ (j + 1 ≤ x) := by omega
            simp only [hle, hle', ↓reduceIte] at hstep ⊢; exact hstep
    rw [hSplitCount, hCountX i len hxLt, ← hih]
    rw [List.filter_cons]
    by_cases hle : i ≤ x
    · simp only [hle, decide_true, ↓reduceIte, List.length_cons]; omega
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]

private theorem normalizeSqueezeAxesAux_invariants (inShape : Array Nat) :
    ∀ (raw : List Int) (acc out : List Nat),
      acc.Nodup →
      (∀ a ∈ acc, a < inShape.size ∧ inShape.getD a 0 = 1) →
      normalizeSqueezeAxesAux inShape raw acc = .ok out →
      out.length = acc.length + raw.length ∧ out.Nodup ∧
      (∀ a ∈ out, a < inShape.size ∧ inShape.getD a 0 = 1) ∧
      (∀ a0 ∈ raw,
        let aInt := if a0 < 0 then a0 + (inShape.size : Int) else a0
        0 ≤ aInt ∧ aInt < (inShape.size : Int) ∧ inShape.getD aInt.toNat 0 = 1) := by
  intro raw
  induction raw with
  | nil =>
    intro acc out hnd hacc h
    cases h; exact ⟨by simp, hnd, hacc, fun _ hm => by cases hm⟩
  | cons a0 rest ih =>
    intro acc out hnd hacc h
    unfold normalizeSqueezeAxesAux at h
    dsimp only at h
    generalize ha : (if a0 < 0 then a0 + (inShape.size : Int) else a0) = aInt at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
    · rename_i hoob
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
      · rename_i hdup
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
        · rename_i hne1
          have hb : 0 ≤ aInt ∧ aInt < (inShape.size : Int) := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hoob; omega
          have haLt : aInt.toNat < inShape.size := by omega
          have h1 : inShape.getD aInt.toNat 0 = 1 := by simpa using hne1
          have haNotMem : aInt.toNat ∉ acc := fun hm => hdup (List.contains_iff_mem.mpr hm)
          have hnd' : (acc ++ [aInt.toNat]).Nodup := by
            rw [List.nodup_append]
            exact ⟨hnd, by simp, fun x hx y hy => by
              simp only [List.mem_singleton] at hy; subst hy; exact fun heq => haNotMem (heq ▸ hx)⟩
          have hacc' : ∀ a ∈ acc ++ [aInt.toNat], a < inShape.size ∧ inShape.getD a 0 = 1 := by
            intro a ha'
            rcases List.mem_append.mp ha' with h2 | h3
            · exact hacc a h2
            · simp only [List.mem_singleton] at h3; subst h3; exact ⟨haLt, h1⟩
          have hih := ih (acc ++ [aInt.toNat]) out hnd' hacc' h
          refine ⟨by simp [hih.1]; omega, hih.2.1, hih.2.2.1, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · dsimp only; rw [ha]; exact ⟨hb.1, hb.2, h1⟩
          · exact hih.2.2.2 x hx'

private theorem filterOutAxesAux_length_eq (dropSet : List Nat) (hnd : dropSet.Nodup) :
    ∀ (i : Nat) (rem : List Nat),
      (∀ a ∈ dropSet, a < i + rem.length) →
      (filterOutAxesAux dropSet i rem).length + (dropSet.filter fun a => decide (i ≤ a)).length = rem.length := by
  intro i rem
  induction rem generalizing i with
  | nil =>
    intro hlt
    have he : dropSet.filter (fun a => decide (i ≤ a)) = [] := by
      rw [List.filter_eq_nil_iff]; intro a ha; simp; have := hlt a ha; omega
    simp [filterOutAxesAux, he]
  | cons d ds ih =>
    intro hlt
    have hsplit : (dropSet.filter fun a => decide (i ≤ a)).length =
        (if dropSet.contains i then 1 else 0) + (dropSet.filter fun a => decide (i + 1 ≤ a)).length := by
      have h1 := count_in_range_of_nodup dropSet hnd i (ds.length + 1) (by simpa using hlt)
      have h2 := count_in_range_of_nodup dropSet hnd (i + 1) ds.length (fun a ha => by have := hlt a ha; simp at this; omega)
      have hr : (List.range (ds.length + 1)).map (· + i) = i :: (List.range ds.length).map (· + (i + 1)) := by
        refine List.ext_getElem (by simp) fun j _ _ => ?_
        cases j <;> simp <;> omega
      rw [h1, hr, List.countP_cons, ← h2]
      cases dropSet.contains i <;> simp <;> omega
    have hih := ih (i + 1) (fun a ha => by have := hlt a ha; simp at this; omega)
    unfold filterOutAxesAux
    by_cases hc : dropSet.contains i
    · simp only [hc, ↓reduceIte] at hsplit ⊢; simp; omega
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hsplit ⊢; simp; omega

private theorem planSqueezeShape_sound {inDims : Array Nat} {rawAxes : Array Int} {outShape : Array Nat}
    (hInPos : inDims.all (· > 0) = true)
    (hPlan : planSqueezeShape inDims rawAxes = .ok outShape) :
    (rawAxes.isEmpty = true → outShape.toList = inDims.toList.filter (· != 1)) ∧
    (rawAxes.isEmpty = false →
      outShape.size + rawAxes.size = inDims.size ∧
      ∀ a0 ∈ rawAxes.toList,
        let aInt := if a0 < 0 then a0 + (inDims.size : Int) else a0
        0 ≤ aInt ∧ aInt < (inDims.size : Int) ∧ inDims.getD aInt.toNat 0 = 1) ∧
    shapeProd outShape.toList = shapeProd inDims.toList ∧
    outShape.all (· > 0) = true ∧
    outShape.size ≤ inDims.size := by
  unfold planSqueezeShape at hPlan
  have hTail : ∀ (sqAxes : List Nat) (e1 e2 : String),
      (∀ a ∈ sqAxes, inDims.getD a 0 = 1) →
      (let os := (filterOutAxesAux sqAxes 0 inDims.toList).toArray
       if (os.size != 2 && os.size != 3 && os.size != 4) = true then
         match (throw e1 : Except String Unit) with
         | Except.error err => Except.error err
         | Except.ok _ => Except.ok os
       else if ((os.size == 2 || os.size == 4) && os[0]! != 1) = true then
         match (throw e2 : Except String Unit) with
         | Except.error err => Except.error err
         | Except.ok _ => Except.ok os
       else Except.ok os) = .ok outShape →
      outShape = (filterOutAxesAux sqAxes 0 inDims.toList).toArray ∧
      shapeProd outShape.toList = shapeProd inDims.toList ∧
      outShape.all (· > 0) = true ∧
      outShape.size ≤ inDims.size := by
    intro sqAxes e1 e2 hdrop hT
    dsimp only at hT
    split at hT
    · simp [throw, throwThe, MonadExceptOf.throw] at hT
    · split at hT
      · simp [throw, throwThe, MonadExceptOf.throw] at hT
      · cases hT
        have hf := filterOutAxesAux_invariants sqAxes inDims 0 inDims.toList
          (fun k hk => by simp [getD_array_of_lt (by simpa using hk)]) hdrop
        refine ⟨rfl, hf.1, array_all_pos_of_forall fun d hd => list_all_pos_of_array hInPos d (hf.2.2 d hd), ?_⟩
        simpa using hf.2.1
  by_cases hemp : rawAxes.isEmpty
  · simp only [hemp, ↓reduceIte, pure, Pure.pure, Except.pure, Bind.bind, Except.bind] at hPlan
    have ht := hTail (unitAxisIndicesAux 0 inDims.toList) _ _ (fun a ha => by
      have h := unitAxisIndicesAux_all_one 0 inDims.toList a ha
      rw [getD_array_of_lt (by simpa using h.2.1)]
      simpa using h.2.2 (by simpa using h.2.1)) hPlan
    refine ⟨fun _ => by rw [ht.1]; simpa using filterOutAxesAux_unitAxisIndices_eq 0 inDims.toList,
      (fun hf => by rw [hemp] at hf; cases hf), ht.2.1, ht.2.2.1, ht.2.2.2⟩
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hPlan
    cases hn : normalizeSqueezeAxesAux inDims rawAxes.toList [] with
    | error _ => simp [hn, Bind.bind, Except.bind] at hPlan
    | ok sq =>
      simp only [hn, Bind.bind, Except.bind] at hPlan
      have hni := normalizeSqueezeAxesAux_invariants inDims rawAxes.toList [] sq
        List.nodup_nil (fun _ h => by cases h) hn
      have ht := hTail sq _ _ (fun a ha => (hni.2.2.1 a ha).2) hPlan
      have hlenEq := filterOutAxesAux_length_eq sq hni.2.1 0 inDims.toList
        (fun a ha => by simpa using (hni.2.2.1 a ha).1)
      have hfilt : (sq.filter fun a => decide (0 ≤ a)) = sq := by simp
      rw [hfilt] at hlenEq
      have hSzEq : outShape.size + rawAxes.size = inDims.size := by
        rw [ht.1, List.size_toArray]
        have h1 : sq.length = rawAxes.size := by simpa using hni.1
        have h2 : inDims.toList.length = inDims.size := Array.length_toList
        omega
      refine ⟨(fun ht' => by rw [ht'] at hemp; exact absurd rfl hemp),
        fun _ => ⟨hSzEq, hni.2.2.2⟩,
        ht.2.1, ht.2.2.1, ht.2.2.2⟩

private theorem normalizeUnsqueezeAxesAux_invariants (outRank : Nat) :
    ∀ (raw : List Int) (acc out : List Nat),
      acc.Nodup →
      (∀ a ∈ acc, a < outRank) →
      normalizeUnsqueezeAxesAux outRank raw acc = .ok out →
      out.length = acc.length + raw.length ∧ out.Nodup ∧ (∀ a ∈ out, a < outRank) := by
  intro raw
  induction raw with
  | nil =>
    intro acc out hnd hacc h
    cases h; exact ⟨by simp, hnd, hacc⟩
  | cons a0 rest ih =>
    intro acc out hnd hacc h
    unfold normalizeUnsqueezeAxesAux at h
    dsimp only at h
    generalize ha : (if a0 < 0 then a0 + (outRank : Int) else a0) = aInt at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
    · rename_i hoob
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
      · rename_i hdup
        have hb : 0 ≤ aInt ∧ aInt < (outRank : Int) := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hoob; omega
        have haLt : aInt.toNat < outRank := by omega
        have haNotMem : aInt.toNat ∉ acc := fun hm => hdup (List.contains_iff_mem.mpr hm)
        have hnd' : (acc ++ [aInt.toNat]).Nodup := by
          rw [List.nodup_append]
          exact ⟨hnd, by simp, fun x hx y hy => by
            simp only [List.mem_singleton] at hy; subst hy; exact fun heq => haNotMem (heq ▸ hx)⟩
        have hacc' : ∀ a ∈ acc ++ [aInt.toNat], a < outRank := by
          intro a ha'
          rcases List.mem_append.mp ha' with h2 | h3
          · exact hacc a h2
          · simp only [List.mem_singleton] at h3; subst h3; exact haLt
        have hih := ih (acc ++ [aInt.toNat]) out hnd' hacc' h
        exact ⟨by simp [hih.1]; omega, hih.2.1, hih.2.2⟩

private theorem insertUnitAxesAux_invariants (normAxes : List Nat) (hnd : normAxes.Nodup) :
    ∀ (rem i : Nat) (xs : List Nat),
      (∀ a ∈ normAxes, a < i + rem) →
      xs.length + (normAxes.filter fun a => decide (i ≤ a)).length = rem →
      shapeProd (insertUnitAxesAux normAxes rem i xs) = shapeProd xs ∧
      (insertUnitAxesAux normAxes rem i xs).length = rem ∧
      (∀ d ∈ insertUnitAxesAux normAxes rem i xs, d = 1 ∨ d ∈ xs) := by
  intro rem
  induction rem with
  | zero =>
    intro i xs _ hcnt
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hxs
    exact ⟨rfl, rfl, fun _ h => by cases h⟩
  | succ rem ih =>
    intro i xs hlt hcnt
    have hsplit : (normAxes.filter fun a => decide (i ≤ a)).length =
        (if normAxes.contains i then 1 else 0) + (normAxes.filter fun a => decide (i + 1 ≤ a)).length := by
      have h1 := count_in_range_of_nodup normAxes hnd i (rem + 1) hlt
      have h2 := count_in_range_of_nodup normAxes hnd (i + 1) rem (fun a ha => by have := hlt a ha; omega)
      have hr : (List.range (rem + 1)).map (· + i) = i :: (List.range rem).map (· + (i + 1)) := by
        refine List.ext_getElem (by simp) fun j _ _ => ?_
        cases j <;> simp <;> omega
      rw [h1, hr, List.countP_cons, ← h2]
      cases normAxes.contains i <;> simp <;> omega
    unfold insertUnitAxesAux
    by_cases hc : normAxes.contains i
    · simp only [hc, ↓reduceIte] at hsplit ⊢
      have hih := ih (i + 1) xs (fun x hx => by have := hlt x hx; omega) (by omega)
      refine ⟨by simp [shapeProd, hih.1], by simp [hih.2.1], fun d hd => ?_⟩
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact Or.inl rfl
      · exact hih.2.2 d hd'
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hsplit ⊢
      cases xs with
      | nil =>
        have hltF : (normAxes.filter fun a => decide (i + 1 ≤ a)).length ≤ rem := by
          have h1 := count_in_range_of_nodup normAxes hnd (i + 1) rem (fun x hx => by have := hlt x hx; omega)
          rw [h1]; exact Nat.le_trans (List.countP_le_length) (by simp)
        simp only [List.length_nil, Nat.zero_add] at hcnt; omega
      | cons d ds =>
        have hih := ih (i + 1) ds (fun x hx => by have := hlt x hx; omega) (by simp at hcnt; omega)
        refine ⟨by simp [shapeProd, hih.1], by simp [hih.2.1], fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inr (List.mem_cons_self ..)
        · rcases hih.2.2 x hx' with rfl | hmem'
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem d hmem')

private theorem normalizeUnsqueezeAxesAux_mem (outRank : Nat) :
    ∀ (raw : List Int) (acc out : List Nat),
      (∀ x ∈ acc, x ∈ out) →
      normalizeUnsqueezeAxesAux outRank raw acc = .ok out →
      ∀ a0 ∈ raw,
        let aInt := if a0 < 0 then a0 + (outRank : Int) else a0
        0 ≤ aInt ∧ aInt < (outRank : Int) ∧ aInt.toNat ∈ out := by
  intro raw
  induction raw with
  | nil => intro acc out _ _ _ hm; cases hm
  | cons a0 rest ih =>
    intro acc out _ h
    unfold normalizeUnsqueezeAxesAux at h
    dsimp only at h
    generalize ha : (if a0 < 0 then a0 + (outRank : Int) else a0) = aInt at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
    · rename_i hoob
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
      · have hb : 0 ≤ aInt ∧ aInt < (outRank : Int) := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hoob; omega
        have hsub : ∀ (r2 : List Int) (a2 o2 : List Nat),
            normalizeUnsqueezeAxesAux outRank r2 a2 = .ok o2 → ∀ x ∈ a2, x ∈ o2 := by
          intro r2
          induction r2 with
          | nil => intro a2 o2 h2 x hx; cases h2; exact hx
          | cons b bs ihb =>
            intro a2 o2 h2 x hx
            unfold normalizeUnsqueezeAxesAux at h2; dsimp only at h2
            generalize hb2 : (if b < 0 then b + (outRank : Int) else b) = bInt at h2
            split at h2
            · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h2
            · split at h2
              · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h2
              · exact ihb _ o2 h2 x (List.mem_append_left _ hx)
        have hih := ih (acc ++ [aInt.toNat]) out (hsub rest _ out h) h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · dsimp only; rw [ha]; exact ⟨hb.1, hb.2, hsub rest _ out h aInt.toNat (by simp)⟩
        · exact hih x hx'

private theorem insertUnitAxesAux_at_mem (normAxes : List Nat) (hnd : normAxes.Nodup) :
    ∀ (rem i : Nat) (xs : List Nat),
      (∀ a ∈ normAxes, a < i + rem) →
      xs.length + (normAxes.filter fun a => decide (i ≤ a)).length = rem →
      ∀ a ∈ normAxes, i ≤ a → (insertUnitAxesAux normAxes rem i xs).getD (a - i) 0 = 1 := by
  intro rem
  induction rem with
  | zero =>
    intro i xs hlt _ a ha hle
    have := hlt a ha; omega
  | succ rem ih =>
    intro i xs hlt hcnt a ha hle
    have hsplit : (normAxes.filter fun a => decide (i ≤ a)).length =
        (if normAxes.contains i then 1 else 0) + (normAxes.filter fun a => decide (i + 1 ≤ a)).length := by
      have h1 := count_in_range_of_nodup normAxes hnd i (rem + 1) hlt
      have h2 := count_in_range_of_nodup normAxes hnd (i + 1) rem (fun a ha => by have := hlt a ha; omega)
      have hr : (List.range (rem + 1)).map (· + i) = i :: (List.range rem).map (· + (i + 1)) := by
        refine List.ext_getElem (by simp) fun j _ _ => ?_
        cases j <;> simp <;> omega
      rw [h1, hr, List.countP_cons, ← h2]
      cases normAxes.contains i <;> simp <;> omega
    unfold insertUnitAxesAux
    by_cases hEq : a = i
    · subst hEq
      have hc : normAxes.contains a = true := List.contains_iff_mem.mpr ha
      simp only [hc, ↓reduceIte, Nat.sub_self]; rfl
    · have hsub : a - i = (a - (i + 1)) + 1 := by omega
      by_cases hc : normAxes.contains i
      · simp only [hc, ↓reduceIte] at hsplit ⊢
        rw [hsub]; exact ih (i + 1) xs (fun x hx => by have := hlt x hx; omega) (by omega) a ha (by omega)
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hsplit ⊢
        cases xs with
        | nil =>
          have hltF : (normAxes.filter fun a => decide (i + 1 ≤ a)).length ≤ rem := by
            have h1 := count_in_range_of_nodup normAxes hnd (i + 1) rem (fun x hx => by have := hlt x hx; omega)
            rw [h1]; exact Nat.le_trans (List.countP_le_length) (by simp)
          simp only [List.length_nil, Nat.zero_add] at hcnt; omega
        | cons d ds =>
          rw [hsub]; exact ih (i + 1) ds (fun x hx => by have := hlt x hx; omega) (by simp at hcnt; omega) a ha (by omega)

private theorem planUnsqueezeShape_sound {inDims : Array Nat} {rawAxes : Array Int} {plan : UnsqueezePlan}
    (hInPos : inDims.all (· > 0) = true)
    (hPlan : planUnsqueezeShape inDims rawAxes = .ok plan) :
    (∀ a0 ∈ rawAxes.toList,
      let outR := inDims.size + rawAxes.size
      let aInt := if a0 < 0 then a0 + (outR : Int) else a0
      0 ≤ aInt ∧ aInt < (outR : Int) ∧ plan.outShape.getD aInt.toNat 0 = 1) ∧
    shapeProd plan.outShape.toList = shapeProd inDims.toList ∧
    plan.outShape.size = inDims.size + rawAxes.size ∧
    plan.outShape.all (· > 0) = true := by
  unfold planUnsqueezeShape at hPlan
  cases hn : normalizeUnsqueezeAxesAux (inDims.size + rawAxes.size) rawAxes.toList [] with
  | error _ => simp [hn, Bind.bind, Except.bind] at hPlan
  | ok normAxes =>
    simp only [hn, Bind.bind, Except.bind] at hPlan
    have hnorm := normalizeUnsqueezeAxesAux_invariants (inDims.size + rawAxes.size) rawAxes.toList [] normAxes
      List.nodup_nil (fun _ h => by cases h) hn
    have hmem := normalizeUnsqueezeAxesAux_mem (inDims.size + rawAxes.size) rawAxes.toList [] normAxes
      (fun _ h => by cases h) hn
    rcases hnorm with ⟨hlen, hnd, hlt⟩
    have hfilt : (normAxes.filter fun a => decide (0 ≤ a)) = normAxes := by
      simp
    have hins := insertUnitAxesAux_invariants normAxes hnd (inDims.size + rawAxes.size) 0 inDims.toList
      (by simpa using hlt) (by rw [hfilt]; simp [hlen])
    have hat := insertUnitAxesAux_at_mem normAxes hnd (inDims.size + rawAxes.size) 0 inDims.toList
      (by simpa using hlt) (by rw [hfilt]; simp [hlen])
    let outShapeArr := (insertUnitAxesAux normAxes (inDims.size + rawAxes.size) 0 inDims.toList).toArray
    have hShapeEq : plan.outShape = outShapeArr := by
      split at hPlan
      · cases hPlan; rfl
      · split at hPlan
        · split at hPlan
          · simp [throw, throwThe, MonadExceptOf.throw] at hPlan
          · cases hPlan; rfl
        · simp [throw, throwThe, MonadExceptOf.throw] at hPlan
    rw [hShapeEq]
    refine ⟨fun a0 ha0 => ?_, hins.1, by simpa [outShapeArr] using hins.2.1, array_all_pos_of_forall fun d hd => ?_⟩
    · have ⟨hlo, hhi, hIn⟩ := hmem a0 ha0
      refine ⟨hlo, hhi, ?_⟩
      let aInt := if a0 < 0 then a0 + ((inDims.size + rawAxes.size : Nat) : Int) else a0
      have hltSz : aInt.toNat < outShapeArr.size := by
        simp only [outShapeArr, List.size_toArray, hins.2.1]; omega
      have hgd : outShapeArr.getD aInt.toNat 0 =
          (insertUnitAxesAux normAxes (inDims.size + rawAxes.size) 0 inDims.toList).getD aInt.toNat 0 := by
        rw [getD_array_of_lt hltSz, getD_list_of_lt (by simpa [outShapeArr] using hltSz)]; rfl
      change outShapeArr.getD aInt.toNat 0 = 1
      rw [hgd]
      simpa [aInt] using hat _ hIn (Nat.zero_le _)
    · rcases hins.2.2 d hd with rfl | hmem'
      · exact Nat.zero_lt_one
      · exact list_all_pos_of_array hInPos d hmem'

theorem wave5_view_reshape_family_sound : Vane.Spec.S_wave5_view_reshape_family_sound := by
  refine ⟨?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩
  · intro inDims raw allowZero outShape hInPos hPlan
    obtain ⟨hSz, hEnt, hProd, hPos, hRk, hB⟩ := planReshapeShape_sound hInPos hPlan
    exact ⟨hSz, hEnt, hProd, hPos, hRk, hB, evalReshape_graph_of_eq hProd hPos⟩
  · intro inDims ax0 outShape hInPos hPlan
    obtain ⟨hLo, hHi, hTake, hOut, hSz, hB, hProd, hPos⟩ := planFlattenShape_sound hInPos hPlan
    exact ⟨hLo, hHi, hTake, hOut, hSz, hB, hProd, hPos, evalReshape_graph_of_eq hProd hPos⟩
  · intro inDims rawAxes outShape hInPos hPlan
    obtain ⟨hEmp, hNonEmp, hProd, hPos, hSz⟩ := planSqueezeShape_sound hInPos hPlan
    exact ⟨hEmp, hNonEmp, hProd, hPos, hSz, evalReshape_graph_of_eq hProd hPos⟩
  · intro inDims rawAxes plan hInPos hPlan
    obtain ⟨hIns, hProd, hSz, hPos⟩ := planUnsqueezeShape_sound hInPos hPlan
    refine ⟨hIns, hProd, hSz, hPos, fun outShape hEq => ?_⟩
    subst hEq
    exact evalReshape_graph_of_eq hProd hPos

-- ============================================================================
-- 4. Frozen Spec 3: Transpose (`S_wave5_transpose_sound`)
-- ============================================================================

private theorem parsePermEntriesAux_len (rank : Nat) (rawFull : List Int) :
    ∀ (l : List Int) (out : List Nat),
      parsePermEntriesAux rank rawFull l = .ok out → out.length = l.length := by
  intro l
  induction l with
  | nil => intro out h; cases h; rfl
  | cons p rest ih =>
    intro out h
    unfold parsePermEntriesAux at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
    · cases hrec : parsePermEntriesAux rank rawFull rest with
      | error _ => simp [hrec, Bind.bind, Except.bind] at h
      | ok tail =>
        simp only [hrec, Bind.bind, Except.bind, pure, Pure.pure, Except.pure, Except.ok.injEq] at h
        subst h; simp [ih tail hrec]

private theorem parsePermEntriesAux_default (rank : Nat) :
    ∀ (k : Nat), k ≤ rank →
      parsePermEntriesAux rank (List.ofFn (n := rank) fun i : Fin rank => ((rank : Int) - 1 - (i.val : Int)))
        ((List.range k).map fun i : Nat => ((rank : Int) - 1 - (i : Int))) =
        .ok ((List.range k).map fun i => rank - 1 - i) := by
  intro k hk
  have hgen : ∀ (l : List Nat), (∀ x ∈ l, x < rank) →
      parsePermEntriesAux rank (List.ofFn (n := rank) fun i : Fin rank => ((rank : Int) - 1 - (i.val : Int)))
        (l.map fun i : Nat => ((rank : Int) - 1 - (i : Int))) = .ok (l.map fun i => rank - 1 - i) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x xs ih =>
      have hx : x < rank := hl x (List.mem_cons_self ..)
      simp only [List.map_cons, parsePermEntriesAux]
      have hbad : ¬ (((rank : Int) - 1 - (x : Int)) < 0 ∨ ((rank : Int) - 1 - (x : Int)) ≥ (rank : Int)) := by omega
      have htoNat : ((rank : Int) - 1 - (x : Int)).toNat = rank - 1 - x := by omega
      rw [ite_eq_right (by simpa using hbad)]
      rw [ih (fun y hy => hl y (List.mem_cons_of_mem x hy))]
      simp only [Bind.bind, Except.bind, pure, Pure.pure, Except.pure, htoNat]
  exact hgen (List.range k) (fun x hx => Nat.lt_of_lt_of_le (List.mem_range.mp hx) hk)

theorem wave5_transpose_sound : Vane.Spec.S_wave5_transpose_sound := by
  refine ⟨?_, ?_,
    by simp [planTransposeOp, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool],
    by simp [planTransposeOp, parsePermEntriesAux, isValidPerm, listNodupB, Bind.bind, Except.bind, pure, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool],
    by simp [planTransposeOp, parsePermEntriesAux, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool],
    by simp [planTransposeOp, parsePermEntriesAux, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]⟩
  · intro inShape permAttr? perm outShape hInPos hPlan
    unfold planTransposeOp at hPlan
    dsimp only at hPlan
    let perm64 := permAttr?.getD (Array.ofFn (n := inShape.size) fun i : Fin inShape.size => ((inShape.size : Int) - 1 - (i.val : Int)))
    split at hPlan
    · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hPlan
    · rename_i hlen
      have hlenEq : perm64.size = inShape.size := by simpa [perm64] using hlen
      cases hp : parsePermEntriesAux inShape.size perm64.toList perm64.toList with
      | error _ => simp [perm64, hp, Bind.bind, Except.bind] at hPlan
      | ok permList =>
        simp only [perm64, hp, Bind.bind, Except.bind] at hPlan
        split at hPlan
        · simp [throw, throwThe, MonadExceptOf.throw] at hPlan
        · rename_i hval
          simp only [pure, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPlan
          rcases hPlan with ⟨rfl, rfl⟩
          have hvpB : isValidPerm permList.toArray = true := by simpa using hval
          have hvp : ValidPerm permList.toArray := (isValidPerm_iff _).mp hvpB
          have hpSz : permList.toArray.size = inShape.size := by
            have := parsePermEntriesAux_len inShape.size perm64.toList perm64.toList permList hp
            simpa [hlenEq] using this
          have hPosIn := list_all_pos_of_array hInPos
          have hPosOut : ∀ d ∈ transposeShape inShape.toList permList.toArray, d > 0 := by
            intro d hd
            unfold transposeShape at hd
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ha
            have haLt : permList.toArray[idx]'(by simpa using hidx) < inShape.size :=
              hpSz ▸ hvp.1 idx (by simpa using hidx)
            rw [getD_list_of_lt (by simpa using haLt)]
            exact hPosIn _ (List.getElem_mem _)
          refine ⟨hvp, hpSz, rfl, array_all_pos_of_forall hPosOut,
            shapeProd_transposeShape inShape.toList permList.toArray hvp (by simpa using hpSz), ?_⟩
          intro sem hlaw target x env hxSh hEnv0
          have hallPosX : x.shape.all (· > 0) = true := list_all_pos_of_forall (hxSh ▸ hPosIn)
          have hnIn : 0 < shapeProd x.shape := shapeProd_pos x.shape (hxSh ▸ hPosIn)
          let y : TensorVal UInt16 := {
            shape := transposeShape x.shape permList.toArray
            data := fun outIdx =>
              let outCoords := unflatten (transposeShape x.shape permList.toArray) outIdx.val
              let inCoords := (List.range x.shape.length).map fun a =>
                outCoords.getD ((invPerm permList.toArray).getD a 0) 0
              let fIdx := flatIndex x.shape inCoords
              if hlt : fIdx < shapeProd x.shape then x.data ⟨fIdx, hlt⟩ else x.data ⟨0, hnIn⟩
          }
          have hEval : sem.evalOp (.transpose permList.toArray) [x]
              [{ shape := (transposeShape inShape.toList permList.toArray).toArray, dtype := .fp16 }] = some [y] := by
            rw [hlaw.transpose_law _ _ x _ rfl]
            unfold evalTranspose
            have hpSzX : permList.toArray.size = x.shape.length := by simpa [hxSh] using hpSz
            simp [hvpB, hpSzX, hallPosX, hnIn, y]
          have hySh : y.shape = (transposeShape inShape.toList permList.toArray) := by simp [y, hxSh]
          refine ⟨y, evalGraphOutputs_single_step hxSh hEnv0 rfl hEval hySh, hySh, ?_⟩
          intro inCoords hvc
          have hOutValid : ValidCoords y.shape (permList.toArray.toList.map fun a => inCoords.getD a 0) := by
            rw [hySh]
            refine ⟨by simp [transposeShape], fun i hi => ?_⟩
            have hiP : i < permList.toArray.size := by simpa [transposeShape] using hi
            have hiL : i < permList.length := by simpa using hiP
            have haLt : permList.toArray[i] < inShape.size := hpSz ▸ hvp.1 i hiP
            have h1 := hvc.2 (permList.toArray[i]) (by simpa using haLt)
            simpa [transposeShape, getD_list_of_lt (by simpa using hiP), getD_list_of_lt hi,
              List.getElem?_eq_getElem hiL] using h1
          dsimp only
          rw [tensorAtCoords_of_valid y _ hOutValid]
          dsimp only [y]
          rw [unflatten_flatIndex_of_validCoords (by rw [hxSh]; exact hPosOut) (by simpa [y] using hOutValid)]
          have hRecover : ((List.range x.shape.length).map fun a =>
              (permList.toArray.toList.map fun b => inCoords.getD b 0).getD
                ((invPerm permList.toArray).getD a 0) 0) = inCoords := by
            refine List.ext_getElem (by rw [List.length_map, List.length_range, hxSh, hvc.1]) fun a ha1 ha2 => ?_
            have haP : a < permList.toArray.size := by rw [hpSz]; simpa [hxSh] using ha1
            have hinv := invPerm_right permList.toArray hvp a haP
            have haInv : a < (invPerm permList.toArray).size := by simp only [invPerm, Array.size_ofFn]; exact haP
            have hlenMap : (invPerm permList.toArray)[a] < (permList.toArray.toList.map fun b => inCoords.getD b 0).length := by
              rw [List.length_map, Array.length_toList]; exact hinv.1
            simp only [List.getElem_map, List.getElem_range]
            rw [getD_array_of_lt haInv, getD_list_of_lt hlenMap,
              List.getElem_map, Array.getElem_toList, hinv.2, getD_list_of_lt ha2]
          rw [hRecover]
          have hvcX : ValidCoords x.shape inCoords := hxSh ▸ hvc
          rw [dite_eq_left (flatIndex_lt_of_validCoords hvcX), tensorAtCoords_of_valid x inCoords hvcX]
  · intro inShape perm outShape hPlan
    unfold planTransposeOp at hPlan
    dsimp only at hPlan
    simp only [Option.getD_none] at hPlan
    have hdef : (Array.ofFn (n := inShape.size) fun i : Fin inShape.size => ((inShape.size : Int) - 1 - (i.val : Int))).toList =
        (List.range inShape.size).map fun i : Nat => ((inShape.size : Int) - 1 - (i : Int)) := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp
    have hparse := parsePermEntriesAux_default inShape.size inShape.size (Nat.le_refl _)
    rw [← hdef] at hparse
    have hofFnEq : (List.ofFn (n := inShape.size) fun i : Fin inShape.size => ((inShape.size : Int) - 1 - (i.val : Int))) =
        (Array.ofFn (n := inShape.size) fun i : Fin inShape.size => ((inShape.size : Int) - 1 - (i.val : Int))).toList := by
      simp
    rw [hofFnEq] at hparse
    simp only [Array.size_ofFn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hparse,
      Bind.bind, Except.bind] at hPlan
    split at hPlan
    · simp [throw, throwThe, MonadExceptOf.throw] at hPlan
    · simp only [pure, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPlan
      rcases hPlan with ⟨rfl, _⟩
      refine Array.ext' ?_
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp

-- ============================================================================
-- 5. Frozen Spec 4: Concat (`S_wave5_concat_sound`)
-- ============================================================================

private theorem checkConcatShapesAux_invariants (sh0 : Array Nat) (rank axis : Nat)
    (hrk0 : sh0.size = rank) (hax : axis < rank) :
    ∀ (idx : Nat) (l : List (Array Nat)) (sumDim : Nat),
      checkConcatShapesAux sh0 rank axis idx l = .ok sumDim →
      (∀ sh ∈ l, sh.size = rank ∧ ∀ i, i < rank → i ≠ axis → sh.getD i 0 = sh0.getD i 0) ∧
      sumDim = l.foldl (fun acc sh => acc + sh.getD axis 0) 0 ∧
      sumDim * (shapeProd (sh0.toList.take axis) * shapeProd (sh0.toList.drop (axis + 1))) =
        l.foldl (fun acc sh => acc + shapeProd sh.toList) 0 := by
  intro idx l
  induction l generalizing idx with
  | nil =>
    intro sumDim h
    cases h
    exact ⟨(fun _ hm => by cases hm), rfl, by simp⟩
  | cons sh rest ih =>
    intro sumDim h
    unfold checkConcatShapesAux at h
    dsimp only at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
    · rename_i hsz
      have hszEq : sh.size = rank := by simpa using hsz
      have hposF : (!sh.all (· > 0)) = false := by
        cases hp : !sh.all (· > 0) with
        | false => rfl
        | true => simp only [hp, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h; cases h
      simp only [hposF, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · split at h <;> simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
      · rename_i hna
        have hnaT : ∀ i, i < rank → i ≠ axis → sh.getD i 0 = sh0.getD i 0 := by
          simpa using hna
        cases hrec : checkConcatShapesAux sh0 rank axis (idx + 1) rest with
        | error _ => simp [hrec, Bind.bind, Except.bind] at h
        | ok tailSum =>
          simp only [hrec, Bind.bind, Except.bind, pure, Pure.pure, Except.pure, Except.ok.injEq] at h
          subst h
          have hih := ih (idx + 1) tailSum hrec
          have htake : sh.toList.take axis = sh0.toList.take axis := by
            refine List.ext_getElem (by simp [hszEq, hrk0]) fun i hi1 hi2 => ?_
            have hiLt : i < axis := by simp at hi1; omega
            have hiRk : i < rank := Nat.lt_trans hiLt hax
            have hEq := hnaT i hiRk (Nat.ne_of_lt hiLt)
            simpa [getD_array_of_lt (hszEq ▸ hiRk), getD_array_of_lt (hrk0 ▸ hiRk)] using hEq
          have hdrop : sh.toList.drop (axis + 1) = sh0.toList.drop (axis + 1) := by
            refine List.ext_getElem (by simp [hszEq, hrk0]) fun i hi1 hi2 => ?_
            have hiRk : axis + 1 + i < rank := by simp [hszEq] at hi1; omega
            have hEq := hnaT (axis + 1 + i) hiRk (by omega)
            simpa [getD_array_of_lt (hszEq ▸ hiRk), getD_array_of_lt (hrk0 ▸ hiRk)] using hEq
          have hshProd : shapeProd sh.toList =
              sh.getD axis 0 * (shapeProd (sh0.toList.take axis) * shapeProd (sh0.toList.drop (axis + 1))) := by
            rw [shapeProd_eq_decomp sh.toList axis (by simpa [hszEq] using hax),
              htake, hdrop, getD_array_of_lt (hszEq ▸ hax)]
            rfl
          have hfoldAdd : ∀ (f : Array Nat → Nat) (init : Nat) (xs : List (Array Nat)),
              xs.foldl (fun acc s => acc + f s) init = init + xs.foldl (fun acc s => acc + f s) 0 := by
            intro f init xs
            induction xs generalizing init with
            | nil => simp
            | cons a as iha => simp only [List.foldl_cons, Nat.zero_add]; rw [iha, iha (f a)]; omega
          refine ⟨fun s hs => ?_, ?_, ?_⟩
          · rcases List.mem_cons.mp hs with rfl | hs'
            · exact ⟨hszEq, hnaT⟩
            · exact hih.1 s hs'
          · simp only [List.foldl_cons, Nat.zero_add]
            rw [hfoldAdd (fun s => s.getD axis 0) (sh.getD axis 0) rest, ← hih.2.1]
          · simp only [List.foldl_cons, Nat.zero_add]
            rw [hfoldAdd (fun s => shapeProd s.toList) (shapeProd sh.toList) rest,
              Nat.add_mul, hshProd, hih.2.2]

private theorem tensorVal_ext {α : Type} {a b : TensorVal α}
    (hsh : a.shape = b.shape)
    (hdata : ∀ (i : Nat) (ha : i < shapeProd a.shape), a.data ⟨i, ha⟩ = b.data ⟨i, hsh ▸ ha⟩) :
    a = b := by
  cases a; cases b; dsimp only at hsh; subst hsh
  congr 1; funext ⟨i, hi⟩; exact hdata i hi

theorem wave5_concat_sound : Vane.Spec.S_wave5_concat_sound := by
  refine ⟨?_,
    by simp [planConcatOp, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool],
    by simp [planConcatOp, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool],
    by simp [planConcatOp, checkConcatRanksAux, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool],
    by simp [planConcatOp, checkConcatRanksAux, checkConcatShapesAux, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]; decide,
    by simp [planConcatOp, checkConcatRanksAux, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool],
    by simp [planConcatOp, checkConcatRanksAux, checkConcatShapesAux, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]; decide⟩
  intro inShapes axisAttr? axis outShape hInPos hPlan
  unfold planConcatOp at hPlan
  dsimp only at hPlan
  split at hPlan
  · cases hPlan
  · rename_i hlt2
    cases axisAttr? with
    | none => cases hPlan
    | some axRaw =>
      cases hcr : checkConcatRanksAux inShapes[0]!.size 0 inShapes.toList with
      | error _ => simp only [hcr, Bind.bind, Except.bind] at hPlan; cases hPlan
      | ok _ =>
        simp only [hcr, Bind.bind, Except.bind] at hPlan
        let sh0 := inShapes[0]!
        let rank := sh0.size
        split at hPlan
        · cases hPlan
        · let axInt : Int := if axRaw < 0 then axRaw + (rank : Int) else axRaw
          by_cases hoob : (decide ((if axRaw < 0 then axRaw + (inShapes[0]!.size : Int) else axRaw) < 0) ||
              decide ((if axRaw < 0 then axRaw + (inShapes[0]!.size : Int) else axRaw) ≥ (inShapes[0]!.size : Int))) = true
          · simp only [hoob, ↓reduceIte] at hPlan; cases hPlan
          · simp only [hoob, Bool.false_eq_true, ↓reduceIte] at hPlan
            by_cases h3d : (inShapes[0]!.size == 3 &&
                (if axRaw < 0 then axRaw + (inShapes[0]!.size : Int) else axRaw).toNat != 2) = true
            · simp only [h3d, ↓reduceIte] at hPlan; cases hPlan
            · simp only [h3d, Bool.false_eq_true, ↓reduceIte] at hPlan
              cases hcs : checkConcatShapesAux sh0 rank axInt.toNat 0 inShapes.toList with
              | error _ => simp only [sh0, rank, axInt] at hcs; rw [hcs] at hPlan; cases hPlan
              | ok sumDim =>
                have hcs' : checkConcatShapesAux inShapes[0]! inShapes[0]!.size
                    (if axRaw < 0 then axRaw + ↑inShapes[0]!.size else axRaw).toNat 0 inShapes.toList = Except.ok sumDim := hcs
                rw [hcs'] at hPlan
                simp only [pure, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPlan
                rcases hPlan with ⟨rfl, rfl⟩
                have haxLt : axInt.toNat < rank := by
                  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hoob
                  change (if axRaw < 0 then axRaw + (inShapes[0]!.size : Int) else axRaw).toNat < inShapes[0]!.size
                  omega
                have hge2 : inShapes.size ≥ 2 := by omega
                have hinv := checkConcatShapesAux_invariants sh0 rank axInt.toNat rfl haxLt 0 inShapes.toList sumDim hcs
                have hsh0Mem : sh0 ∈ inShapes.toList := by
                  have h0 : 0 < inShapes.size := by omega
                  have : sh0 = inShapes[0] := by simp [sh0, h0]
                  rw [this]; exact List.getElem_mem (by simpa using h0)
                have hsh0Pos : ∀ d ∈ sh0.toList, d > 0 := by
                  have := Array.all_eq_true_iff_forall_mem.mp hInPos sh0 (Array.mem_def.mpr hsh0Mem)
                  exact list_all_pos_of_array this
                have hsumPos : sumDim > 0 := by
                  have h0 : 0 < inShapes.size := by omega
                  have hcons : ∃ rest, inShapes.toList = sh0 :: rest := by
                    cases hl : inShapes.toList with
                    | nil => have := congrArg List.length hl; simp only [Array.length_toList, List.length_nil] at this; omega
                    | cons a as =>
                      have ha : a = sh0 := by
                        have hget : inShapes[0] = a := by
                          have := List.getElem_of_eq hl (i := 0) (by simp [h0])
                          simpa using this
                        simp [sh0, h0, hget]
                      exact ⟨as, by rw [ha]⟩
                  obtain ⟨rest, hcons⟩ := hcons
                  have hfoldAdd : ∀ (init : Nat) (xs : List (Array Nat)),
                      xs.foldl (fun acc s => acc + s.getD axInt.toNat 0) init =
                        init + xs.foldl (fun acc s => acc + s.getD axInt.toNat 0) 0 := by
                    intro init xs
                    induction xs generalizing init with
                    | nil => simp
                    | cons a as iha => simp only [List.foldl_cons, Nat.zero_add]; rw [iha, iha (a.getD axInt.toNat 0)]; omega
                  rw [hinv.2.1, hcons, List.foldl_cons, Nat.zero_add, hfoldAdd]
                  have hd0Pos : sh0.getD axInt.toNat 0 > 0 := by
                    rw [getD_array_of_lt haxLt]; exact hsh0Pos _ (List.getElem_mem (by simpa using haxLt))
                  omega
                let outL := (List.range rank).map fun i => if i == axInt.toNat then sumDim else sh0.getD i 0
                have houtSet : outL = sh0.toList.set axInt.toNat sumDim := by
                  refine List.ext_getElem (by simp [outL, rank]) fun i hi1 hi2 => ?_
                  have hi : i < rank := by simpa [outL] using hi1
                  simp only [outL, List.getElem_map, List.getElem_range, List.getElem_set]
                  by_cases heq : i = axInt.toNat
                  · subst heq; simp
                  · simp [beq_false_of_ne heq, Ne.symm heq, getD_array_of_lt hi]
                have houtPos : ∀ d ∈ outL, d > 0 := by
                  rw [houtSet]
                  intro d hd
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
                  rw [List.getElem_set]
                  split
                  · exact hsumPos
                  · exact hsh0Pos _ (List.getElem_mem (by simpa using hj))
                have houtProd : shapeProd outL = inShapes.toList.foldl (fun acc s => acc + shapeProd s.toList) 0 := by
                  rw [houtSet, shapeProd_set_replace sh0.toList axInt.toNat sumDim (by simpa [rank] using haxLt)]
                  exact hinv.2.2
                refine ⟨hge2, by simpa [outL] using haxLt, array_all_pos_of_forall houtPos, houtProd, ?_⟩
                intro sem hlaw target ts env htsSz htsMatch
                have htsNonEmpty : ts.toList ≠ [] := by
                  intro hnil; have := congrArg List.length hnil; simp only [Array.length_toList, List.length_nil] at this; omega
                obtain ⟨t0, trest, htsCons⟩ := List.exists_cons_of_ne_nil htsNonEmpty
                have ht0Sh : t0.shape = sh0.toList := by
                  have h0 : 0 < ts.size := by omega
                  have h0In : 0 < inShapes.size := by omega
                  have hget : ts[0] = t0 := by
                    have := List.getElem_of_eq htsCons (i := 0) (by simp [h0])
                    simpa using this
                  have hm := (htsMatch 0 h0).1
                  rw [hget, getD_array_of_lt h0In] at hm
                  simpa [sh0, getElem!_pos, h0In] using hm
                have htAll : ∀ t ∈ ts.toList,
                    t.shape.length = rank ∧ t.shape.all (· > 0) = true ∧
                    ∀ i, i < rank → i ≠ axInt.toNat → t.shape.getD i 0 = t0.shape.getD i 0 := by
                  intro t ht
                  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ht
                  have hidxA : idx < ts.size := by simpa using hidx
                  have hm := (htsMatch idx hidxA).1
                  have hidxIn : idx < inShapes.size := by omega
                  rw [getD_array_of_lt hidxIn] at hm
                  have hmemIn : inShapes[idx] ∈ inShapes.toList := List.getElem_mem (by simpa using hidxIn)
                  have hposI := Array.all_eq_true_iff_forall_mem.mp hInPos inShapes[idx] (Array.mem_def.mpr hmemIn)
                  have hci := hinv.1 inShapes[idx] hmemIn
                  have htsIdxEq : (ts.toList[idx]'hidx).shape = inShapes[idx].toList := hm
                  refine ⟨by rw [htsIdxEq, Array.length_toList]; exact hci.1,
                    list_all_pos_of_forall (htsIdxEq ▸ list_all_pos_of_array hposI), ?_⟩
                  intro i hi hne
                  have h1 := hci.2 i hi hne
                  rw [htsIdxEq, ht0Sh, getD_list_of_lt (by simpa [hci.1] using hi),
                    getD_list_of_lt (by simpa [rank] using hi)]
                  simpa [getD_array_of_lt (hci.1 ▸ hi), getD_array_of_lt hi] using h1
                have hsumTs : ts.toList.foldl (fun acc t => acc + t.shape.getD axInt.toNat 0) 0 = sumDim := by
                  have haux : ∀ (k : Nat) (hk : k ≤ ts.size),
                      (ts.toList.take k).foldl (fun acc t => acc + t.shape.getD axInt.toNat 0) 0 =
                      (inShapes.toList.take k).foldl (fun acc s => acc + s.getD axInt.toNat 0) 0 := by
                    intro k hk
                    induction k with
                    | zero => simp
                    | succ k ihk =>
                      have hkLt : k < ts.size := Nat.lt_of_succ_le hk
                      have hkIn : k < inShapes.size := by omega
                      rw [List.take_succ_eq_append_getElem (by simpa using hkLt),
                        List.take_succ_eq_append_getElem (by simpa using hkIn),
                        List.foldl_append, List.foldl_append, ihk (Nat.le_of_lt hkLt)]
                      simp only [List.foldl_cons, List.foldl_nil]
                      have hm := (htsMatch k hkLt).1
                      rw [getD_array_of_lt hkIn] at hm
                      have hshEq : (ts.toList[k]'(by simpa using hkLt)).shape = inShapes[k].toList := by simpa using hm
                      have hszK := (hinv.1 inShapes[k] (List.getElem_mem (by simpa using hkIn))).1
                      have haxK : axInt.toNat < inShapes[k].toList.length := by rw [Array.length_toList, hszK]; exact haxLt
                      rw [hshEq, getD_list_of_lt haxK, getD_array_of_lt (hszK ▸ haxLt)]; rfl
                  have hfull := haux ts.size (Nat.le_refl _)
                  rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp [htsSz])] at hfull
                  rw [hfull, ← hinv.2.1]
                have hcompat : (ts.toList.all fun t =>
                    t.shape.length == t0.shape.length && t.shape.all (· > 0) &&
                    (List.range t0.shape.length).all fun i => i == axInt.toNat || t.shape.getD i 0 == t0.shape.getD i 0) = true := by
                  rw [List.all_eq_true]
                  intro t ht
                  have hta := htAll t ht
                  simp only [ht0Sh, Array.length_toList, rank, hta.1, hta.2.1, beq_self_eq_true,
                    Bool.and_self, Bool.true_and, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq]
                  intro i hi
                  by_cases heq : i = axInt.toNat
                  · exact Or.inl heq
                  · exact Or.inr (by rw [← ht0Sh]; exact hta.2.2 i hi heq)
                have hn0 : 0 < shapeProd t0.shape := shapeProd_pos _ (ht0Sh ▸ hsh0Pos)
                have ht0AllPos : t0.shape.all (· > 0) = true := list_all_pos_of_forall (ht0Sh ▸ hsh0Pos)
                have haxGe : decide (axInt.toNat >= t0.shape.length) = false :=
                  decide_eq_false (by rw [ht0Sh]; simpa [rank] using Nat.not_le_of_gt haxLt)
                have houtEqT0 : ((List.range t0.shape.length).map fun i =>
                    if i == axInt.toNat then sumDim else t0.shape.getD i 0) = outL := by
                  refine List.ext_getElem (by simp [outL, ht0Sh, rank]) fun i hi1 hi2 => ?_
                  have hi : i < rank := by simpa [outL] using hi2
                  simp only [outL, List.getElem_map, List.getElem_range]
                  by_cases heq : i = axInt.toNat
                  · subst heq; simp
                  · have hiL : i < sh0.toList.length := by rw [Array.length_toList]; exact hi
                    simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte, ht0Sh,
                      getD_list_of_lt hiL, getD_array_of_lt hi]
                    rfl
                let y : TensorVal UInt16 := {
                  shape := outL
                  data := fun outIdx =>
                    let outCoords := unflatten outL outIdx.val
                    let axCoord := outCoords.getD axInt.toNat 0
                    match concatLookup axInt.toNat ts.toList axCoord with
                    | some (srcT, localAx) =>
                      let inCoords := (List.range rank).map fun i =>
                        if i == axInt.toNat then localAx else outCoords.getD i 0
                      let fIdx := flatIndex srcT.shape inCoords
                      if hlt : fIdx < shapeProd srcT.shape then srcT.data ⟨fIdx, hlt⟩
                      else t0.data ⟨0, hn0⟩
                    | none => t0.data ⟨0, hn0⟩
                }
                have hevalCat : evalConcat axInt.toNat ts.toList = some y := by
                  rw [htsCons]; unfold evalConcat
                  simp only [ht0AllPos, Bool.not_true, haxGe, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
                    ← htsCons, hcompat, hn0, ↓reduceDIte]
                  have hsum' : List.foldl (fun acc t => acc + t.shape.getD axInt.toNat 0) 0 ts.toList = sumDim := hsumTs
                  have hshEq : ((List.range t0.shape.length).map fun i =>
                      if i == axInt.toNat then List.foldl (fun acc t => acc + t.shape.getD axInt.toNat 0) 0 ts.toList
                      else t0.shape.getD i 0) = outL := by rw [hsum', houtEqT0]
                  have hlenT0 : t0.shape.length = rank := by rw [ht0Sh, Array.length_toList]
                  apply congrArg some
                  apply tensorVal_ext (by dsimp only; rw [← htsCons, hshEq])
                  intro idx hidx
                  dsimp only
                  simp only [hshEq]
                  simp only [hlenT0]
                  dsimp only [y]
                  cases hcl : concatLookup axInt.toNat ts.toList ((unflatten outL idx).getD axInt.toNat 0) <;> rfl
                have hInMatch : inputShapesMatch env
                    (Array.ofFn (n := (inShapes.map fun s => ({ shape := s, dtype := .fp16 } : TensorType)).size)
                      fun i => (i.val, s!"x{i.val}", (inShapes.map fun s => ({ shape := s, dtype := .fp16 } : TensorType))[i.val])).toList = true := by
                  have haux : ∀ (k : Nat) (hk : k ≤ ts.size),
                      inputShapesMatch env
                        (List.ofFn (n := k) fun i : Fin k => (i.val, s!"x{i.val}",
                          ({ shape := inShapes.getD i.val #[], dtype := .fp16 } : TensorType))) = true := by
                    intro k hk
                    have hgen : ∀ (m start : Nat), start + m ≤ ts.size →
                        inputShapesMatch env
                          (List.ofFn (n := m) fun i : Fin m => (start + i.val, s!"x{start + i.val}",
                            ({ shape := inShapes.getD (start + i.val) #[], dtype := .fp16 } : TensorType))) = true := by
                      intro m
                      induction m with
                      | zero => intro _ _; rfl
                      | succ m ihm =>
                        intro start hsm
                        rw [List.ofFn_succ]
                        simp only [inputShapesMatch, Fin.val_zero, Nat.add_zero]
                        have hstLt : start < ts.size := by omega
                        have hm := htsMatch start hstLt
                        simp only [hm.2, hm.1, beq_self_eq_true, Bool.true_and]
                        have := ihm (start + 1) (by omega)
                        simpa [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1] using this
                    simpa using hgen k 0 (by omega)
                  have heqL : (Array.ofFn (n := (inShapes.map fun s => ({ shape := s, dtype := .fp16 } : TensorType)).size)
                      fun i => (i.val, s!"x{i.val}", (inShapes.map fun s => ({ shape := s, dtype := .fp16 } : TensorType))[i.val])).toList =
                      List.ofFn (n := ts.size) fun i : Fin ts.size => (i.val, s!"x{i.val}",
                        ({ shape := inShapes.getD i.val #[], dtype := .fp16 } : TensorType)) := by
                    refine List.ext_getElem (by simp [htsSz]) fun i hi1 hi2 => ?_
                    have hiIn : i < inShapes.size := by simpa using hi1
                    simp only [Array.toList_ofFn, List.getElem_ofFn, Array.getElem_map, getD_array_of_lt hiIn]
                  rw [heqL]; exact haux ts.size (Nat.le_refl _)
                have hLookIn : lookupAll env (Array.ofFn (n := inShapes.size) fun i => i.val).toList = some ts.toList := by
                  have hgen : ∀ (m start : Nat), start + m ≤ ts.size →
                      lookupAll env (List.ofFn (n := m) fun i : Fin m => start + i.val) =
                        some ((ts.toList.drop start).take m) := by
                    intro m
                    induction m with
                    | zero => intro _ _; simp [lookupAll]
                    | succ m ihm =>
                      intro start hsm
                      rw [List.ofFn_succ, lookupAll]
                      have hstLt : start < ts.size := by omega
                      have hm := htsMatch start hstLt
                      have hrec := ihm (start + 1) (by omega)
                      have hrec' : lookupAll env (List.ofFn (n := m) fun i : Fin m => start + (i.val + 1)) =
                          some ((ts.toList.drop (start + 1)).take m) := by
                        simpa [Nat.add_assoc, Nat.add_comm 1] using hrec
                      simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ, hm.2, hrec']
                      congr 1
                      have hdrop : ts.toList.drop start = ts[start] :: ts.toList.drop (start + 1) := by
                        rw [List.drop_eq_getElem_cons (by simpa using hstLt)]; rfl
                      rw [hdrop, List.take_succ_cons]
                  have heqL : (Array.ofFn (n := inShapes.size) fun i => i.val).toList =
                      List.ofFn (n := ts.size) fun i : Fin ts.size => i.val := by
                    refine List.ext_getElem (by simp [htsSz]) fun i _ _ => by simp
                  rw [heqL]
                  have hfull := hgen ts.size 0 (by omega)
                  simp only [Nat.zero_add, List.drop_zero] at hfull
                  rw [List.take_of_length_le (by simp)] at hfull
                  exact hfull
                have hEvalNode : sem.evalOp (.concat axInt.toNat) ts.toList [{ shape := outL.toArray, dtype := .fp16 }] = some [y] := by
                  rw [hlaw.concat_law _ _ _ _ rfl, hevalCat]; rfl
                have hGraph : evalGraphOutputs sem
                    (mkWave5ConcatGraph target (inShapes.map fun s => { shape := s, dtype := .fp16 }) axInt.toNat { shape := outL.toArray, dtype := .fp16 }) env = some [y] := by
                  have hLookIn' : lookupAll env
                      (Array.ofFn (n := (inShapes.map fun s => ({ shape := s, dtype := .fp16 } : TensorType)).size) fun i => i.val).toList =
                      some ts.toList := by
                    have hEq : (Array.ofFn (n := (inShapes.map fun s => ({ shape := s, dtype := .fp16 } : TensorType)).size) fun i => i.val).toList =
                        (Array.ofFn (n := inShapes.size) fun i => i.val).toList := by
                      refine List.ext_getElem (by simp) fun i _ _ => by simp
                    rw [hEq]; exact hLookIn
                  simp only [evalGraphOutputs, evalGraph, mkWave5ConcatGraph, hInMatch, ↓reduceIte]
                  rw [evalNodes_cons_step rfl hLookIn' hEvalNode rfl]
                  simp [evalNodes, lookupAll, Env.set]
                refine ⟨y, hGraph, rfl, ?_⟩
                intro outCoords hvc
                have haxC : outCoords.getD axInt.toNat 0 < sumDim := by
                  have hlenO : axInt.toNat < outL.length := by simp [outL, haxLt]
                  have h1 := hvc.2 axInt.toNat hlenO
                  rw [getD_list_of_lt hlenO] at h1
                  simpa [outL, haxLt] using h1
                have hLookupSome : ∀ (ls : List (TensorVal UInt16)) (c : Nat),
                    c < ls.foldl (fun acc t => acc + t.shape.getD axInt.toNat 0) 0 →
                    ∃ srcT localAx, concatLookup axInt.toNat ls c = some (srcT, localAx) ∧
                      srcT ∈ ls ∧ localAx < srcT.shape.getD axInt.toNat 0 := by
                  intro ls
                  induction ls with
                  | nil => intro c hc; simp at hc
                  | cons u us ihu =>
                    intro c hc
                    have hfoldAdd : ∀ (init : Nat) (xs : List (TensorVal UInt16)),
                        xs.foldl (fun acc t => acc + t.shape.getD axInt.toNat 0) init =
                          init + xs.foldl (fun acc t => acc + t.shape.getD axInt.toNat 0) 0 := by
                      intro init xs
                      induction xs generalizing init with
                      | nil => simp
                      | cons a as iha => simp only [List.foldl_cons, Nat.zero_add]; rw [iha, iha (a.shape.getD axInt.toNat 0)]; omega
                    simp only [List.foldl_cons, Nat.zero_add] at hc
                    rw [hfoldAdd] at hc
                    unfold concatLookup
                    by_cases hlt : c < u.shape.getD axInt.toNat 0
                    · exact ⟨u, c, by simp only [hlt, ↓reduceIte], List.mem_cons_self .., hlt⟩
                    · obtain ⟨srcT, localAx, hcl, hmem, hloc⟩ := ihu (c - u.shape.getD axInt.toNat 0) (by omega)
                      exact ⟨srcT, localAx, by simp only [hlt, ↓reduceIte]; exact hcl, List.mem_cons_of_mem u hmem, hloc⟩
                obtain ⟨srcT, localAx, hcl, hmemSrc, hlocLt⟩ := hLookupSome ts.toList (outCoords.getD axInt.toNat 0) (hsumTs ▸ haxC)
                refine ⟨srcT, localAx, hcl, ?_⟩
                have hsrcA := htAll srcT hmemSrc
                have hInValid : ValidCoords srcT.shape
                    ((List.range outL.toArray.size).map fun i =>
                      if i == axInt.toNat then localAx else outCoords.getD i 0) := by
                  refine ⟨by simp [outL, hsrcA.1], fun i hi => ?_⟩
                  have hiRk : i < rank := hsrcA.1 ▸ hi
                  have hlenMap : i < ((List.range outL.toArray.size).map fun j =>
                      if j == axInt.toNat then localAx else outCoords.getD j 0).length := by
                    simp [outL, hiRk]
                  rw [getD_list_of_lt hlenMap, List.getElem_map, List.getElem_range]
                  by_cases heq : i = axInt.toNat
                  · subst heq; simpa using hlocLt
                  · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
                    rw [hsrcA.2.2 i hiRk heq, ht0Sh]
                    have hlenO : i < outL.length := by simp [outL, hiRk]
                    have h1 := hvc.2 i hlenO
                    rw [getD_list_of_lt hlenO] at h1
                    have hiShL : i < sh0.toList.length := by rw [Array.length_toList]; exact hiRk
                    rw [getD_list_of_lt hiShL]
                    simp only [outL, List.getElem_map, List.getElem_range, beq_false_of_ne heq,
                      Bool.false_eq_true, ↓reduceIte, getD_array_of_lt hiRk] at h1
                    exact h1
                rw [tensorAtCoords_of_valid y outCoords hvc]
                dsimp only [y]
                rw [unflatten_flatIndex_of_validCoords houtPos hvc, hcl]
                dsimp only
                have hInEq : ((List.range rank).map fun i => if i == axInt.toNat then localAx else outCoords.getD i 0) =
                    ((List.range outL.toArray.size).map fun i => if i == axInt.toNat then localAx else outCoords.getD i 0) := by
                  simp [outL]
                rw [hInEq, dite_eq_left (flatIndex_lt_of_validCoords hInValid),
                  tensorAtCoords_of_valid srcT _ hInValid]

-- ============================================================================
-- 6. Frozen Specs 5 & 6: Split (`S_wave5_split_sound`) & Slice (`S_wave5_slice_sound`)
-- ============================================================================

private theorem parseSplitSizesAux_pos :
    ∀ (raw : List Int) (out : List Nat),
      parseSplitSizesAux raw = .ok out → ∀ s ∈ out, s > 0 := by
  intro raw
  induction raw with
  | nil => intro out h; cases h; intro _ hm; cases hm
  | cons v rest ih =>
    intro out h
    unfold parseSplitSizesAux at h
    dsimp only at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
    · rename_i hle
      cases hrec : parseSplitSizesAux rest with
      | error _ => simp [hrec, Bind.bind, Except.bind] at h
      | ok tail =>
        simp only [hrec, Bind.bind, Except.bind, pure, Pure.pure, Except.pure, Except.ok.injEq] at h
        subst h
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs'
        · omega
        · exact ih tail hrec s hs'

private theorem computeDefaultSplitSizesWave5_pos {dim n : Nat} {sizes : List Nat}
    (h : computeDefaultSplitSizesWave5 dim n = .ok sizes) :
    ∀ s ∈ sizes, s > 0 := by
  unfold computeDefaultSplitSizesWave5 at h
  by_cases hn0 : n = 0
  · simp [hn0] at h
  · simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hlt : dim < n
    · simp [hlt] at h
    · simp only [hlt, ↓reduceIte] at h
      by_cases hmod : dim % n = 0
      · simp only [hmod, beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at h
        subst h
        intro s hs
        rw [List.eq_of_mem_replicate hs]
        exact Nat.div_pos (Nat.le_of_not_lt hlt) (Nat.pos_of_ne_zero hn0)
      · simp only [beq_false_of_ne hmod, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · rename_i hpf
          cases h
          intro s hs
          rcases List.mem_append.mp hs with h1 | h2
          · rw [List.eq_of_mem_replicate h1]
            unfold Vane.Tiling.ceilDiv; simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte]
            exact Nat.div_pos (by omega) (Nat.pos_of_ne_zero hn0)
          · simp only [List.mem_singleton] at h2; omega
        · cases h

private theorem prefixSumsAux_len (l : List Nat) (off : Nat) :
    (prefixSumsAux l off).length = l.length := by
  induction l generalizing off with
  | nil => rfl
  | cons s rest ih => simp [prefixSumsAux, ih]

private theorem prefixSumsAux_bounds :
    ∀ (l : List Nat) (off k : Nat) (hk : k < l.length),
      (prefixSumsAux l off).getD k 0 + l[k] ≤ off + l.foldl (· + ·) 0 := by
  have hfold : ∀ (init : Nat) (xs : List Nat),
      xs.foldl (· + ·) init = init + xs.foldl (· + ·) 0 := by
    intro init xs
    induction xs generalizing init with
    | nil => simp
    | cons a as iha => simp only [List.foldl_cons, Nat.zero_add]; rw [iha, iha a]; omega
  intro l
  induction l with
  | nil => intro _ _ hk; cases hk
  | cons s rest ih =>
    intro off k hk
    cases k with
    | zero =>
      simp only [prefixSumsAux, List.getD_cons_zero, List.getElem_cons_zero, List.foldl_cons, Nat.zero_add]
      rw [hfold s rest]; omega
    | succ k =>
      simp only [prefixSumsAux, List.getD_cons_succ, List.getElem_cons_succ, List.foldl_cons, Nat.zero_add]
      have h := ih (off + s) k (Nat.lt_of_succ_lt_succ hk)
      rw [hfold s rest]; omega

private theorem evalSlice_of_valid {α : Type} (beg en st : Array Nat) (t : TensorVal α)
    (hv : validSliceParams t.shape beg en st = true) (hpos : ∀ d ∈ t.shape, d > 0) :
    ∃ y, evalSlice beg en st t = some y ∧
      y.shape = sliceShape t.shape beg en st ∧
      (∀ d ∈ y.shape, d > 0) ∧
      ∀ outCoords, ValidCoords y.shape outCoords →
        let inCoords := (List.range t.shape.length).map fun i =>
          beg.getD i 0 + outCoords.getD i 0 * st.getD i 0
        tensorAtCoords? y outCoords = tensorAtCoords? t inCoords := by
  have hallPos : t.shape.all (· > 0) = true := list_all_pos_of_forall hpos
  have hn : 0 < shapeProd t.shape := shapeProd_pos t.shape hpos
  have hParams : beg.size = t.shape.length ∧ en.size = t.shape.length ∧ st.size = t.shape.length ∧
      ∀ i, i < t.shape.length → st.getD i 0 > 0 ∧ beg.getD i 0 < en.getD i 0 ∧ en.getD i 0 ≤ t.shape.getD i 0 := by
    unfold validSliceParams at hv
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hv
    exact ⟨hv.1.1.1, hv.1.1.2, hv.1.2, fun i hi => ⟨(hv.2 i hi).1.1, (hv.2 i hi).1.2, (hv.2 i hi).2⟩⟩
  have houtPos : ∀ d ∈ sliceShape t.shape beg en st, d > 0 := by
    intro d hd
    unfold sliceShape at hd
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
    have hiLt := List.mem_range.mp hi
    have hp := hParams.2.2.2 i hiLt
    unfold sliceAxisDim
    have hcond : (st.getD i 0 == 0 || decide (en.getD i 0 ≤ beg.getD i 0)) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    exact Nat.div_pos (by omega) hp.1
  let y : TensorVal α := {
    shape := sliceShape t.shape beg en st
    data := fun outIdx =>
      let outCoords := unflatten (sliceShape t.shape beg en st) outIdx.val
      let inCoords := (List.range t.shape.length).map fun i =>
        beg.getD i 0 + outCoords.getD i 0 * st.getD i 0
      let fIdx := flatIndex t.shape inCoords
      if hlt : fIdx < shapeProd t.shape then t.data ⟨fIdx, hlt⟩ else t.data ⟨0, hn⟩
  }
  have heval : evalSlice beg en st t = some y := by
    unfold evalSlice; simp [hv, hallPos, hn, y]
  refine ⟨y, heval, rfl, houtPos, fun outCoords hvc => ?_⟩
  rw [tensorAtCoords_of_valid y outCoords hvc]
  dsimp only [y]
  rw [unflatten_flatIndex_of_validCoords houtPos hvc]
  have hInValid : ValidCoords t.shape
      ((List.range t.shape.length).map fun i => beg.getD i 0 + outCoords.getD i 0 * st.getD i 0) := by
    refine ⟨by simp, fun i hi => ?_⟩
    rw [getD_list_of_lt (by simp [hi]), List.getElem_map, List.getElem_range]
    have hp := hParams.2.2.2 i hi
    have hoLt : outCoords.getD i 0 < sliceAxisDim (beg.getD i 0) (en.getD i 0) (st.getD i 0) := by
      have hlenSl : i < (sliceShape t.shape beg en st).length := by simp [sliceShape, hi]
      have h1 := hvc.2 i hlenSl
      rw [getD_list_of_lt hlenSl] at h1
      simpa [y, sliceShape, hi] using h1
    unfold sliceAxisDim at hoLt
    have hcond : (st.getD i 0 == 0 || decide (en.getD i 0 ≤ beg.getD i 0)) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hoLt
    have hmul : (outCoords.getD i 0 + 1) * st.getD i 0 ≤ en.getD i 0 - beg.getD i 0 + st.getD i 0 - 1 := by
      have h1 : outCoords.getD i 0 + 1 ≤ (en.getD i 0 - beg.getD i 0 + st.getD i 0 - 1) / st.getD i 0 :=
        Nat.succ_le_of_lt hoLt
      exact Nat.le_trans (Nat.mul_le_mul_right _ h1) (Nat.div_mul_le_self _ _)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  rw [dite_eq_left (flatIndex_lt_of_validCoords hInValid), tensorAtCoords_of_valid t _ hInValid]

private theorem applySliceAxesAux_invariants
    (inShape : Array Nat) (starts ends axes steps : Array Int) :
    ∀ (rem i : Nat) (beg0 en0 st0 : Array Nat) (seen0 : Array Bool)
      (beg en st : Array Nat) (seen : Array Bool),
      beg0.size = inShape.size → en0.size = inShape.size → st0.size = inShape.size → seen0.size = inShape.size →
      applySliceAxesAux inShape starts ends axes steps rem i beg0 en0 st0 seen0 = .ok (beg, en, st, seen) →
      beg.size = inShape.size ∧ en.size = inShape.size ∧ st.size = inShape.size ∧ seen.size = inShape.size ∧
      (∀ a, a < inShape.size → seen0.getD a false = true →
        seen.getD a false = true ∧ beg.getD a 0 = beg0.getD a 0 ∧ en.getD a 0 = en0.getD a 0 ∧ st.getD a 0 = st0.getD a 0) ∧
      (∀ j, i ≤ j → j < i + rem →
        let axRaw := axes[j]!
        let axInt := if axRaw < 0 then axRaw + (inShape.size : Int) else axRaw
        0 ≤ axInt ∧ axInt < (inShape.size : Int) ∧ steps[j]! > 0 ∧
        let a := axInt.toNat
        seen.getD a false = true ∧
        beg.getD a 0 = clampSliceBound starts[j]! (inShape.getD a 0) ∧
        en.getD a 0 = clampSliceBound ends[j]! (inShape.getD a 0) ∧
        st.getD a 0 = steps[j]!.toNat ∧
        beg.getD a 0 < en.getD a 0) ∧
      (∀ a, a < inShape.size → seen0.getD a false = false →
        (∀ j, i ≤ j → j < i + rem →
          let axRaw := axes[j]!
          let axInt := if axRaw < 0 then axRaw + (inShape.size : Int) else axRaw
          axInt.toNat ≠ a) →
        seen.getD a false = false ∧ beg.getD a 0 = beg0.getD a 0 ∧ en.getD a 0 = en0.getD a 0 ∧ st.getD a 0 = st0.getD a 0) := by
  intro rem
  induction rem with
  | zero =>
    intro i beg0 en0 st0 seen0 beg en st seen hsb hse hss hsn h
    cases h
    exact ⟨hsb, hse, hss, hsn, fun _ _ hseen => ⟨hseen, rfl, rfl, rfl⟩,
      fun _ hlo hhi => by omega, fun _ _ hns _ => ⟨hns, rfl, rfl, rfl⟩⟩
  | succ rem ih =>
    intro i beg0 en0 st0 seen0 beg en st seen hsb hse hss hsn h
    unfold applySliceAxesAux at h
    dsimp only at h
    generalize haxInt : (if axes[i]! < 0 then axes[i]! + (inShape.size : Int) else axes[i]!) = axInt at h
    by_cases hoob : (decide (axInt < 0) || decide (axInt ≥ (inShape.size : Int))) = true
    · simp only [hoob, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at h; cases h
    · simp only [hoob, Bool.false_eq_true, ↓reduceIte] at h
      have haxBounds : 0 ≤ axInt ∧ axInt < (inShape.size : Int) := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hoob; omega
      have haxLt : axInt.toNat < inShape.size := by omega
      by_cases hdup : seen0[axInt.toNat]! = true
      · simp only [hdup, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at h; cases h
      · simp only [hdup, Bool.false_eq_true, ↓reduceIte] at h
        have hnotSeen0 : seen0.getD axInt.toNat false = false := by
          have := getD_array_of_lt (a := seen0) (i := axInt.toNat) (d := false) (by omega)
          have hbg : seen0[axInt.toNat]! = seen0.getD axInt.toNat false := by
            simp [getElem!_pos seen0 axInt.toNat (by omega), this]
          rw [← hbg]; exact Bool.eq_false_iff.mpr hdup
        by_cases h3d : (inShape.size == 3 && axInt.toNat != 2 && axInt.toNat != 0) = true
        · simp only [h3d, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at h; cases h
        · simp only [h3d, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hst : steps[i]! ≤ 0
          · simp only [hst, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at h; cases h
          · simp only [hst, ↓reduceIte] at h
            have hstPos : steps[i]! > 0 := by omega
            by_cases hemp : clampSliceBound ends[i]! inShape[axInt.toNat]! ≤ clampSliceBound starts[i]! inShape[axInt.toNat]!
            · simp only [hemp, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at h; cases h
            · simp only [hemp, ↓reduceIte] at h
              let sVal := clampSliceBound starts[i]! inShape[axInt.toNat]!
              let eVal := clampSliceBound ends[i]! inShape[axInt.toNat]!
              have hseLt : sVal < eVal := by omega
              have hInEq : inShape[axInt.toNat]! = inShape.getD axInt.toNat 0 := by
                rw [getElem!_pos inShape axInt.toNat haxLt, getD_array_of_lt haxLt]
              have hih := ih (i + 1)
                (beg0.set! axInt.toNat sVal) (en0.set! axInt.toNat eVal)
                (st0.set! axInt.toNat steps[i]!.toNat) (seen0.set! axInt.toNat true)
                beg en st seen
                (by simp [Array.set!, hsb]) (by simp [Array.set!, hse])
                (by simp [Array.set!, hss]) (by simp [Array.set!, hsn]) h
              rcases hih with ⟨hb1, he1, hs1, hsn1, hmono, hjs, hunt⟩
              have hsetGet : ∀ {α : Type} (arr : Array α) (k a : Nat) (v d : α),
                  arr.size = inShape.size → k < inShape.size → a < inShape.size →
                  (arr.set! k v).getD a d = if a = k then v else arr.getD a d := by
                intro α arr k a v d hsz hk ha
                have hk' : k < arr.size := by omega
                have ha' : a < (arr.set! k v).size := by simp [Array.set!, hsz]; omega
                rw [getD_array_of_lt ha', getD_array_of_lt (by omega : a < arr.size)]
                simp only [Array.set!, Array.setIfInBounds, hk', ↓reduceDIte]
                by_cases heq : a = k
                · subst heq; simp
                · simp [heq, Ne.symm heq, Array.getElem_set]
              refine ⟨hb1, he1, hs1, hsn1, ?_, ?_, ?_⟩
              · intro a ha hseenA
                have hne : a ≠ axInt.toNat := fun hEq => by rw [hEq, hnotSeen0] at hseenA; cases hseenA
                have hsA : (seen0.set! axInt.toNat true).getD a false = true := by
                  rw [hsetGet seen0 axInt.toNat a true false hsn haxLt ha, ite_eq_right hne]; exact hseenA
                have hm := hmono a ha hsA
                rw [hsetGet beg0 axInt.toNat a sVal 0 hsb haxLt ha, ite_eq_right hne,
                    hsetGet en0 axInt.toNat a eVal 0 hse haxLt ha, ite_eq_right hne,
                    hsetGet st0 axInt.toNat a steps[i]!.toNat 0 hss haxLt ha, ite_eq_right hne] at hm
                exact hm
              · intro j hlo hhi
                by_cases hji : j = i
                · subst hji
                  have hsSelf : (seen0.set! axInt.toNat true).getD axInt.toNat false = true := by
                    rw [hsetGet seen0 axInt.toNat axInt.toNat true false hsn haxLt haxLt, ite_eq_left rfl]
                  have hm := hmono axInt.toNat haxLt hsSelf
                  rw [hsetGet beg0 axInt.toNat axInt.toNat sVal 0 hsb haxLt haxLt, ite_eq_left rfl,
                      hsetGet en0 axInt.toNat axInt.toNat eVal 0 hse haxLt haxLt, ite_eq_left rfl,
                      hsetGet st0 axInt.toNat axInt.toNat steps[j]!.toNat 0 hss haxLt haxLt, ite_eq_left rfl] at hm
                  dsimp only
                  rw [haxInt]
                  refine ⟨haxBounds.1, haxBounds.2, hstPos, hm.1, ?_, ?_, hm.2.2.2, ?_⟩
                  · rw [hm.2.1]; simp [sVal, hInEq]
                  · rw [hm.2.2.1]; simp [eVal, hInEq]
                  · rw [hm.2.1, hm.2.2.1]; exact hseLt
                · exact hjs j (by omega) (by omega)
              · intro a ha hnsA hnotTouch
                have hne : a ≠ axInt.toNat := by
                  have h0 := hnotTouch i (Nat.le_refl i) (by omega)
                  dsimp only at h0; rw [haxInt] at h0; exact Ne.symm h0
                have hns' : (seen0.set! axInt.toNat true).getD a false = false := by
                  rw [hsetGet seen0 axInt.toNat a true false hsn haxLt ha, ite_eq_right hne]; exact hnsA
                have hu := hunt a ha hns' (fun j hlo hhi => hnotTouch j (by omega) (by omega))
                rw [hsetGet beg0 axInt.toNat a sVal 0 hsb haxLt ha, ite_eq_right hne,
                    hsetGet en0 axInt.toNat a eVal 0 hse haxLt ha, ite_eq_right hne,
                    hsetGet st0 axInt.toNat a steps[i]!.toNat 0 hss haxLt ha, ite_eq_right hne] at hu
                exact hu

theorem wave5_slice_sound : Vane.Spec.S_wave5_slice_sound := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  intro inShape starts ends axes0 steps0 beg en st outShape hInPos hPlan
  unfold planSliceOp at hPlan
  dsimp only at hPlan
  by_cases h1 : (inShape.size != 4 && inShape.size != 3 && inShape.size != 2) = true
  · simp only [h1, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hPlan; cases hPlan
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hPlan
    by_cases h2 : (starts.size != ends.size || starts.isEmpty) = true
    · simp only [h2, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hPlan; cases hPlan
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hPlan
      have hStEn : starts.size = ends.size ∧ starts.size > 0 := by
        simp only [Bool.or_eq_true, bne_iff_ne, Array.isEmpty_iff_size_eq_zero, not_or] at h2
        omega
      let axes := if axes0.isEmpty then Array.ofFn (n := starts.size) (fun i => (i.val : Int)) else axes0
      let steps := if steps0.isEmpty then Array.replicate starts.size (1 : Int) else steps0
      have hAfterAxSt : axes.size = starts.size ∧ steps.size = starts.size ∧
          ((do
            let (beg, en, st, _) ←
              applySliceAxesAux inShape starts ends axes steps starts.size 0
                (Array.replicate inShape.size 0) inShape (Array.replicate inShape.size 1) (Array.replicate inShape.size false)
            if !validSliceParams inShape.toList beg en st then
              throw s!"Slice invalid slice parameters beg={beg.toList} end={en.toList} step={st.toList} for shape {inShape.toList}"
            let outShape := (sliceShape inShape.toList beg en st).toArray
            pure (beg, en, st, outShape)) : Except String (Array Nat × Array Nat × Array Nat × Array Nat)) = .ok (beg, en, st, outShape) := by
        have hStepCont : ∀ (ax' : Array Int), ax' = axes → axes.size = starts.size →
            ((do
              let steps' : Array Int ←
                if steps0.isEmpty then pure (Array.replicate starts.size (1 : Int))
                else if steps0.size != starts.size then
                  throw s!"Slice steps length {steps0.size} != starts length {starts.size}"
                else pure steps0
              let (beg, en, st, _) ←
                applySliceAxesAux inShape starts ends ax' steps' starts.size 0
                  (Array.replicate inShape.size 0) inShape (Array.replicate inShape.size 1) (Array.replicate inShape.size false)
              if !validSliceParams inShape.toList beg en st then
                throw s!"Slice invalid slice parameters beg={beg.toList} end={en.toList} step={st.toList} for shape {inShape.toList}"
              let outShape := (sliceShape inShape.toList beg en st).toArray
              pure (beg, en, st, outShape)) : Except String (Array Nat × Array Nat × Array Nat × Array Nat)) = .ok (beg, en, st, outShape) →
            axes.size = starts.size ∧ steps.size = starts.size ∧
            ((do
              let (beg, en, st, _) ←
                applySliceAxesAux inShape starts ends axes steps starts.size 0
                  (Array.replicate inShape.size 0) inShape (Array.replicate inShape.size 1) (Array.replicate inShape.size false)
              if !validSliceParams inShape.toList beg en st then
                throw s!"Slice invalid slice parameters beg={beg.toList} end={en.toList} step={st.toList} for shape {inShape.toList}"
              let outShape := (sliceShape inShape.toList beg en st).toArray
              pure (beg, en, st, outShape)) : Except String (Array Nat × Array Nat × Array Nat × Array Nat)) = .ok (beg, en, st, outShape) := by
          intro ax' haxEq haxSz hC
          subst haxEq
          by_cases hs1 : steps0.isEmpty
          · simp only [hs1, ↓reduceIte, pure, Pure.pure, Except.pure, Bind.bind, Except.bind] at hC
            have hStepsEq : Array.replicate starts.size (1 : Int) = steps := by simp [steps, hs1]
            rw [hStepsEq] at hC
            exact ⟨haxSz, by simp [steps, hs1], hC⟩
          · by_cases hs2 : (steps0.size != starts.size) = true
            · simp only [hs1, Bool.false_eq_true, ↓reduceIte, hs2, throw, throwThe, MonadExceptOf.throw,
                Bind.bind, Except.bind] at hC; cases hC
            · simp only [hs1, Bool.false_eq_true, ↓reduceIte, hs2, pure, Pure.pure, Except.pure,
                Bind.bind, Except.bind] at hC
              have hsz : steps0.size = starts.size := by simpa [bne] using hs2
              have hStepsEq : steps0 = steps := by simp [steps, hs1]
              rw [hStepsEq] at hC
              exact ⟨haxSz, by simp [steps, hs1, hsz], hC⟩
        by_cases ha1 : axes0.isEmpty
        · simp only [ha1, ↓reduceIte, pure, Pure.pure, Except.pure, Bind.bind, Except.bind] at hPlan
          exact hStepCont (Array.ofFn (n := starts.size) fun i => (i.val : Int)) (by simp [axes, ha1]) (by simp [axes, ha1]) hPlan
        · by_cases ha2 : (axes0.size != starts.size) = true
          · simp only [ha1, Bool.false_eq_true, ↓reduceIte, ha2, throw, throwThe, MonadExceptOf.throw,
              Bind.bind, Except.bind] at hPlan; cases hPlan
          · simp only [ha1, Bool.false_eq_true, ↓reduceIte, ha2, pure, Pure.pure, Except.pure,
              Bind.bind, Except.bind] at hPlan
            have hsz : axes0.size = starts.size := by simpa [bne] using ha2
            exact hStepCont axes0 (by simp [axes, ha1]) (by simp [axes, ha1, hsz]) hPlan
      obtain ⟨hAxSz, hStSz, hTail⟩ := hAfterAxSt
      cases hloop : applySliceAxesAux inShape starts ends axes steps starts.size 0
          (Array.replicate inShape.size 0) inShape (Array.replicate inShape.size 1) (Array.replicate inShape.size false) with
      | error _ => simp [hloop, Bind.bind, Except.bind] at hTail
      | ok res =>
        rcases res with ⟨beg', en', st', seen'⟩
        simp only [hloop, Bind.bind, Except.bind] at hTail
        by_cases hv : (!validSliceParams inShape.toList beg' en' st') = true
        · simp only [hv, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hTail; cases hTail
        · simp only [hv, Bool.false_eq_true, ↓reduceIte, pure, Pure.pure, Except.pure,
            Except.ok.injEq, Prod.mk.injEq] at hTail
          rcases hTail with ⟨rfl, rfl, rfl, rfl⟩
          have hvTrue : validSliceParams inShape.toList beg' en' st' = true := by simpa using hv
          have hinv := applySliceAxesAux_invariants inShape starts ends axes steps starts.size 0
            (Array.replicate inShape.size 0) inShape (Array.replicate inShape.size 1) (Array.replicate inShape.size false)
            beg' en' st' seen' (by simp) rfl (by simp) (by simp) hloop
          rcases hinv with ⟨_, _, _, _, _, hjs, hunt⟩
          have hPosIn := list_all_pos_of_array hInPos
          have hSlicePos : ∀ d ∈ sliceShape inShape.toList beg' en' st', d > 0 := by
            let dummy : TensorVal UInt16 := { shape := inShape.toList, data := fun _ => 0 }
            obtain ⟨_, _, hsh, hp, _⟩ := evalSlice_of_valid beg' en' st' dummy hvTrue hPosIn
            exact hsh ▸ hp
          refine ⟨hStEn.1, hStEn.2, hAxSz, hStSz, ?_, ?_, hvTrue, rfl, array_all_pos_of_forall hSlicePos, ?_⟩
          · intro j hj
            have h := hjs j (Nat.zero_le j) (by omega)
            exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
          · intro a ha hnt
            have hns0 : (Array.replicate inShape.size false).getD a false = false := by
              rw [getD_array_of_lt (by simpa using ha)]; simp
            have hu := hunt a ha hns0 (fun j _ hj => hnt j (by omega))
            refine ⟨?_, ?_, ?_⟩
            · rw [hu.2.1, getD_array_of_lt (by simpa using ha)]; simp
            · rw [hu.2.2.1, getD_array_of_lt ha]
            · rw [hu.2.2.2, getD_array_of_lt (by simpa using ha)]; simp
          · intro sem hlaw target x env hxSh hEnv0
            obtain ⟨y, heval, hySh, _, hcoords⟩ := evalSlice_of_valid beg' en' st' x (hxSh ▸ hvTrue) (hxSh ▸ hPosIn)
            have hEvalNode : sem.evalOp (.slice beg' en' st') [x]
                [{ shape := (sliceShape inShape.toList beg' en' st').toArray, dtype := .fp16 }] = some [y] := by
              rw [hlaw.slice_law _ _ _ _ _ _ rfl, heval]; rfl
            refine ⟨y, evalGraphOutputs_single_step hxSh hEnv0 rfl hEvalNode (by simpa [hxSh] using hySh),
              by simpa [hxSh] using hySh, fun outCoords hvc => ?_⟩
            simpa [hxSh] using hcoords outCoords (by simpa [hySh, hxSh] using hvc)

private theorem evalNodes_congr_ignore_name {Op α : Type} (sem : OpSemantics Op α) :
    ∀ (l1 l2 : List (IRNode Op)) (env : Env α) (hlen : l1.length = l2.length),
      (∀ i (hi : i < l1.length),
        (l1[i]).op = (l2[i]'(hlen ▸ hi)).op ∧
        (l1[i]).inputs = (l2[i]'(hlen ▸ hi)).inputs ∧
        (l1[i]).outputs = (l2[i]'(hlen ▸ hi)).outputs) →
      evalNodes sem env l1 = evalNodes sem env l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 env hlen _
    cases l2 with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a as ih =>
    intro l2 env hlen hEq
    cases l2 with
    | nil => simp at hlen
    | cons b bs =>
      have h0 := hEq 0 (Nat.zero_lt_succ _)
      simp only [List.getElem_cons_zero] at h0
      have hNode : evalNode sem env a = evalNode sem env b := by
        unfold evalNode; rw [h0.1, h0.2.1, h0.2.2]
      simp only [evalNodes, hNode]
      cases evalNode sem env b with
      | none => rfl
      | some env' =>
        exact ih bs env' (Nat.succ.inj hlen) fun i hi => hEq (i + 1) (Nat.succ_lt_succ hi)

private theorem prefixSumsAux_getD_eq_take_foldl (l : List Nat) :
    ∀ (off j : Nat), j < l.length →
      (prefixSumsAux l off).getD j 0 = off + (l.take j).foldl (· + ·) 0 := by
  induction l with
  | nil => intro _ _ hj; cases hj
  | cons a as ih =>
    intro off j hj
    cases j with
    | zero => simp [prefixSumsAux]
    | succ j =>
      simp only [prefixSumsAux, List.getD_cons_succ, List.take_succ_cons, List.foldl_cons, Nat.zero_add]
      rw [ih (off + a) j (Nat.lt_of_succ_lt_succ hj)]
      have hfold : ∀ (init : Nat) (xs : List Nat),
          xs.foldl (· + ·) init = init + xs.foldl (· + ·) 0 := by
        intro init xs
        induction xs generalizing init with
        | nil => simp
        | cons b bs ihb => simp only [List.foldl_cons, Nat.zero_add]; rw [ihb, ihb b]; omega
      rw [hfold a (as.take j)]; omega

private theorem decomposeSplitSlicesAux_spec
    (nodeName : String) (xId : ValueId) (xShape : Array Nat) (axis : Nat)
    (sizes : Array Nat) (outputs : Array (ValueId × TensorType)) :
    ∀ (rem i curStart : Nat) (outNodes : Array (IRNode CoreOp))
      (hrem : rem = sizes.size - i)
      (hle : i ≤ sizes.size),
      curStart = (sizes.toList.take i).foldl (· + ·) 0 →
      let res := decomposeSplitSlicesAux nodeName xId xShape axis sizes outputs i curStart outNodes
      ∃ hsz : res.size = outNodes.size + rem,
        (∀ j (hj : j < outNodes.size), res[j]'(by omega) = outNodes[j]) ∧
        (∀ j (hj : j < rem),
          let idx := i + j
          let off := (prefixSumsAux sizes.toList 0).getD idx 0
          let sz := sizes[idx]'(by omega)
          let nd := res[outNodes.size + j]'(by omega)
          nd.op = .slice ((Array.replicate xShape.size 0).set! axis off)
            (xShape.set! axis (off + sz)) (Array.replicate xShape.size 1) ∧
          nd.inputs = #[xId] ∧
          nd.outputs = #[outputs[idx]!]) := by
  intro rem
  induction rem with
  | zero =>
    intro i curStart outNodes hrem hle _
    have hnotLt : ¬ (i < sizes.size) := by omega
    dsimp only
    unfold decomposeSplitSlicesAux
    simp only [hnotLt, ↓reduceDIte]
    exact ⟨by simp, by simp, fun j hj => by omega⟩
  | succ rem ih =>
    intro i curStart outNodes hrem hle hcur
    have hiLt : i < sizes.size := by omega
    dsimp only
    unfold decomposeSplitSlicesAux
    simp only [hiLt, ↓reduceDIte]
    let sz := sizes[i]
    let nd0 : IRNode CoreOp := {
      name := s!"{nodeName}_p{i}"
      op := .slice ((Array.replicate xShape.size 0).set! axis curStart)
        (xShape.set! axis (curStart + sz)) (Array.replicate xShape.size 1)
      inputs := #[xId]
      outputs := #[outputs[i]!]
    }
    have hcurNext : curStart + sz = (sizes.toList.take (i + 1)).foldl (· + ·) 0 := by
      have hiL : i < sizes.toList.length := by simpa using hiLt
      rw [List.take_succ_eq_append_getElem hiL, List.foldl_append, List.foldl_cons, List.foldl_nil, hcur]
      rfl
    have hrec := ih (i + 1) (curStart + sz) (outNodes.push nd0) (by omega) (by omega) hcurNext
    rcases hrec with ⟨hsz, hpre, hrest⟩
    have hszFinal : (decomposeSplitSlicesAux nodeName xId xShape axis sizes outputs (i + 1)
        (curStart + sz) (outNodes.push nd0)).size = outNodes.size + (rem + 1) := by
      rw [hsz]; simp; omega
    refine ⟨hszFinal, ?_, ?_⟩
    · intro j hj
      have h1 := hpre j (by simp; omega)
      rw [h1, Array.getElem_push_lt hj]
    · intro j hj
      cases j with
      | zero =>
        have h1 := hpre outNodes.size (by simp)
        have hEqIdx : outNodes.size + 0 = outNodes.size := by omega
        have hpf : (prefixSumsAux sizes.toList 0).getD (i + 0) 0 = curStart := by
          have := prefixSumsAux_getD_eq_take_foldl sizes.toList 0 i (by simpa using hiLt)
          simpa [hcur] using this
        have hndEq : (decomposeSplitSlicesAux nodeName xId xShape axis sizes outputs (i + 1)
            (curStart + sz) (outNodes.push nd0))[outNodes.size + 0]'(by omega) = nd0 := by
          simpa [hEqIdx] using h1.trans (Array.getElem_push_eq (xs := outNodes) (x := nd0))
        rw [hndEq, hpf]
        exact ⟨rfl, rfl, rfl⟩
      | succ j =>
        have h2 := hrest j (Nat.lt_of_succ_lt_succ hj)
        have hidxEq : i + (j + 1) = (i + 1) + j := by omega
        have houtEq : outNodes.size + (j + 1) = (outNodes.push nd0).size + j := by simp; omega
        simpa [hidxEq, houtEq, sz, nd0] using h2

theorem wave5_split_sound : Vane.Spec.S_wave5_split_sound := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  intro inShape axisAttr numOutAttr? explicitSizes? numOutputs axis sizes outShapes hInPos hPlan
  unfold planSplitOp at hPlan
  dsimp only at hPlan
  by_cases hn0 : (numOutputs == 0) = true
  · simp only [hn0, ↓reduceIte] at hPlan; cases hPlan
  · simp only [hn0, Bool.false_eq_true, ↓reduceIte] at hPlan
    have hnumPos : numOutputs ≥ 1 := by
      have : numOutputs ≠ 0 := by simpa using hn0
      omega
    by_cases hrk : (inShape.size != 4 && inShape.size != 3) = true
    · simp only [hrk, ↓reduceIte] at hPlan; cases hPlan
    · simp only [hrk, Bool.false_eq_true, ↓reduceIte] at hPlan
      have hrk34 : inShape.size = 4 ∨ inShape.size = 3 := by
        simp only [Bool.and_eq_true, bne_iff_ne, not_and, Classical.not_not] at hrk
        by_cases h4 : inShape.size = 4
        · exact Or.inl h4
        · exact Or.inr (hrk h4)
      let axNorm := if axisAttr < 0 then axisAttr + (inShape.size : Int) else axisAttr
      have hAxFin : ∃ (ax : Nat) (szList : List Nat), ax < inShape.size ∧ (∀ s ∈ szList, s > 0) ∧
          axis = ax ∧ sizes = szList.toArray ∧
          outShapes = szList.toArray.map (fun sz => inShape.set! ax sz) ∧
          szList.length = numOutputs ∧ szList.foldl (· + ·) 0 = inShape.getD ax 0 := by
        rcases hrk34 with h4 | h3
        · have h3f : (inShape.size == 3) = false := by simp [h4]
          simp only [h3f, Bool.false_eq_true, ↓reduceIte] at hPlan
          by_cases h123 : (axNorm == 1 || axNorm == 2 || axNorm == 3) = true
          · have hlt : axNorm.toNat < 4 := by
              simp only [Bool.or_eq_true, beq_iff_eq] at h123; omega
            have hcond : ((if axisAttr < 0 then axisAttr + (inShape.size : Int) else axisAttr) == 1 ||
                (if axisAttr < 0 then axisAttr + (inShape.size : Int) else axisAttr) == 2 ||
                (if axisAttr < 0 then axisAttr + (inShape.size : Int) else axisAttr) == 3) = true := h123
            simp only [hcond, ↓reduceIte, pure, Pure.pure, Except.pure, Bind.bind, Except.bind] at hPlan
            cases numOutAttr? with
            | none =>
              dsimp only at hPlan
              cases explicitSizes? with
              | some raw =>
                dsimp only at hPlan
                cases hp : parseSplitSizesAux raw.toList with
                | error _ => rw [hp] at hPlan; cases hPlan
                | ok ls =>
                  rw [hp] at hPlan
                  by_cases hlen : (ls.toArray.size != numOutputs) = true
                  · simp only [hlen, ↓reduceIte] at hPlan; cases hPlan
                  · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hPlan
                    by_cases hsum : (ls.foldl (· + ·) 0 != inShape.getD (if axisAttr < 0 then axisAttr + (inShape.size : Int) else axisAttr).toNat 0) = true
                    · simp only [hsum, ↓reduceIte] at hPlan; cases hPlan
                    · simp only [hsum, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hPlan
                      rcases hPlan with ⟨h1, h2, h3'⟩
                      exact ⟨axNorm.toNat, ls, h4 ▸ hlt, parseSplitSizesAux_pos raw.toList ls hp,
                        h1.symm, h2.symm, h3'.symm, by simpa [bne] using hlen, by simpa [bne] using hsum⟩
              | none =>
                dsimp only at hPlan
                cases hc : computeDefaultSplitSizesWave5 (inShape.getD (if axisAttr < 0 then axisAttr + (inShape.size : Int) else axisAttr).toNat 0) numOutputs with
                | error _ => rw [hc] at hPlan; cases hPlan
                | ok ls =>
                  rw [hc] at hPlan
                  by_cases hlen : (ls.toArray.size != numOutputs) = true
                  · simp only [hlen, ↓reduceIte] at hPlan; cases hPlan
                  · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hPlan
                    by_cases hsum : (ls.foldl (· + ·) 0 != inShape.getD (if axisAttr < 0 then axisAttr + (inShape.size : Int) else axisAttr).toNat 0) = true
                    · simp only [hsum, ↓reduceIte] at hPlan; cases hPlan
                    · simp only [hsum, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hPlan
                      rcases hPlan with ⟨h1, h2, h3'⟩
                      exact ⟨axNorm.toNat, ls, h4 ▸ hlt, computeDefaultSplitSizesWave5_pos hc,
                        h1.symm, h2.symm, h3'.symm, by simpa [bne] using hlen, by simpa [bne] using hsum⟩
            | some nOut =>
              dsimp only at hPlan
              by_cases hno : (decide (nOut ≤ 0) || nOut.toNat != numOutputs) = true
              · simp only [hno, ↓reduceIte] at hPlan; cases hPlan
              · simp only [hno, Bool.false_eq_true, ↓reduceIte] at hPlan
                cases explicitSizes? with
                | some raw =>
                  dsimp only at hPlan
                  cases hp : parseSplitSizesAux raw.toList with
                  | error _ => rw [hp] at hPlan; cases hPlan
                  | ok ls =>
                    rw [hp] at hPlan
                    by_cases hlen : (ls.toArray.size != numOutputs) = true
                    · simp only [hlen, ↓reduceIte] at hPlan; cases hPlan
                    · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hPlan
                      by_cases hsum : (ls.foldl (· + ·) 0 != inShape.getD (if axisAttr < 0 then axisAttr + (inShape.size : Int) else axisAttr).toNat 0) = true
                      · simp only [hsum, ↓reduceIte] at hPlan; cases hPlan
                      · simp only [hsum, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hPlan
                        rcases hPlan with ⟨h1, h2, h3'⟩
                        exact ⟨axNorm.toNat, ls, h4 ▸ hlt, parseSplitSizesAux_pos raw.toList ls hp,
                          h1.symm, h2.symm, h3'.symm, by simpa [bne] using hlen, by simpa [bne] using hsum⟩
                | none =>
                  dsimp only at hPlan
                  cases hc : computeDefaultSplitSizesWave5 (inShape.getD (if axisAttr < 0 then axisAttr + (inShape.size : Int) else axisAttr).toNat 0) numOutputs with
                  | error _ => rw [hc] at hPlan; cases hPlan
                  | ok ls =>
                    rw [hc] at hPlan
                    by_cases hlen : (ls.toArray.size != numOutputs) = true
                    · simp only [hlen, ↓reduceIte] at hPlan; cases hPlan
                    · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hPlan
                      by_cases hsum : (ls.foldl (· + ·) 0 != inShape.getD (if axisAttr < 0 then axisAttr + (inShape.size : Int) else axisAttr).toNat 0) = true
                      · simp only [hsum, ↓reduceIte] at hPlan; cases hPlan
                      · simp only [hsum, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hPlan
                        rcases hPlan with ⟨h1, h2, h3'⟩
                        exact ⟨axNorm.toNat, ls, h4 ▸ hlt, computeDefaultSplitSizesWave5_pos hc,
                          h1.symm, h2.symm, h3'.symm, by simpa [bne] using hlen, by simpa [bne] using hsum⟩
          · have hcond : ((if axisAttr < 0 then axisAttr + (inShape.size : Int) else axisAttr) == 1 ||
                (if axisAttr < 0 then axisAttr + (inShape.size : Int) else axisAttr) == 2 ||
                (if axisAttr < 0 then axisAttr + (inShape.size : Int) else axisAttr) == 3) = false :=
              Bool.eq_false_iff.mpr h123
            simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hPlan
            cases hPlan
        · have h3t : (inShape.size == 3) = true := by simp [h3]
          simp only [h3t, ↓reduceIte] at hPlan
          by_cases h2 : (axNorm == 2) = true
          · have hcond : ((if axisAttr < 0 then axisAttr + (inShape.size : Int) else axisAttr) == 2) = true := h2
            simp only [hcond, ↓reduceIte, pure, Pure.pure, Except.pure, Bind.bind, Except.bind] at hPlan
            cases numOutAttr? with
            | none =>
              dsimp only at hPlan
              cases explicitSizes? with
              | some raw =>
                dsimp only at hPlan
                cases hp : parseSplitSizesAux raw.toList with
                | error _ => rw [hp] at hPlan; cases hPlan
                | ok ls =>
                  rw [hp] at hPlan
                  by_cases hlen : (ls.toArray.size != numOutputs) = true
                  · simp only [hlen, ↓reduceIte] at hPlan; cases hPlan
                  · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hPlan
                    by_cases hsum : (ls.foldl (· + ·) 0 != inShape.getD 2 0) = true
                    · simp only [hsum, ↓reduceIte] at hPlan; cases hPlan
                    · simp only [hsum, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hPlan
                      rcases hPlan with ⟨h1, h2', h3'⟩
                      exact ⟨2, ls, by omega, parseSplitSizesAux_pos raw.toList ls hp,
                        h1.symm, h2'.symm, h3'.symm, by simpa [bne] using hlen, by simpa [bne] using hsum⟩
              | none =>
                dsimp only at hPlan
                cases hc : computeDefaultSplitSizesWave5 (inShape.getD 2 0) numOutputs with
                | error _ => rw [hc] at hPlan; cases hPlan
                | ok ls =>
                  rw [hc] at hPlan
                  by_cases hlen : (ls.toArray.size != numOutputs) = true
                  · simp only [hlen, ↓reduceIte] at hPlan; cases hPlan
                  · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hPlan
                    by_cases hsum : (ls.foldl (· + ·) 0 != inShape.getD 2 0) = true
                    · simp only [hsum, ↓reduceIte] at hPlan; cases hPlan
                    · simp only [hsum, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hPlan
                      rcases hPlan with ⟨h1, h2', h3'⟩
                      exact ⟨2, ls, by omega, computeDefaultSplitSizesWave5_pos hc,
                        h1.symm, h2'.symm, h3'.symm, by simpa [bne] using hlen, by simpa [bne] using hsum⟩
            | some nOut =>
              dsimp only at hPlan
              by_cases hno : (decide (nOut ≤ 0) || nOut.toNat != numOutputs) = true
              · simp only [hno, ↓reduceIte] at hPlan; cases hPlan
              · simp only [hno, Bool.false_eq_true, ↓reduceIte] at hPlan
                cases explicitSizes? with
                | some raw =>
                  dsimp only at hPlan
                  cases hp : parseSplitSizesAux raw.toList with
                  | error _ => rw [hp] at hPlan; cases hPlan
                  | ok ls =>
                    rw [hp] at hPlan
                    by_cases hlen : (ls.toArray.size != numOutputs) = true
                    · simp only [hlen, ↓reduceIte] at hPlan; cases hPlan
                    · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hPlan
                      by_cases hsum : (ls.foldl (· + ·) 0 != inShape.getD 2 0) = true
                      · simp only [hsum, ↓reduceIte] at hPlan; cases hPlan
                      · simp only [hsum, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hPlan
                        rcases hPlan with ⟨h1, h2', h3'⟩
                        exact ⟨2, ls, by omega, parseSplitSizesAux_pos raw.toList ls hp,
                          h1.symm, h2'.symm, h3'.symm, by simpa [bne] using hlen, by simpa [bne] using hsum⟩
                | none =>
                  dsimp only at hPlan
                  cases hc : computeDefaultSplitSizesWave5 (inShape.getD 2 0) numOutputs with
                  | error _ => rw [hc] at hPlan; cases hPlan
                  | ok ls =>
                    rw [hc] at hPlan
                    by_cases hlen : (ls.toArray.size != numOutputs) = true
                    · simp only [hlen, ↓reduceIte] at hPlan; cases hPlan
                    · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hPlan
                      by_cases hsum : (ls.foldl (· + ·) 0 != inShape.getD 2 0) = true
                      · simp only [hsum, ↓reduceIte] at hPlan; cases hPlan
                      · simp only [hsum, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hPlan
                        rcases hPlan with ⟨h1, h2', h3'⟩
                        exact ⟨2, ls, by omega, computeDefaultSplitSizesWave5_pos hc,
                          h1.symm, h2'.symm, h3'.symm, by simpa [bne] using hlen, by simpa [bne] using hsum⟩
          · have hcond : ((if axisAttr < 0 then axisAttr + (inShape.size : Int) else axisAttr) == 2) = false :=
              Bool.eq_false_iff.mpr h2
            simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hPlan
            cases hPlan
      cases hAxFin with
      | intro ax hAxRest =>
          rcases hAxRest with ⟨szList, haxLt, hszPos, hAxEq, rfl, rfl, hszLen, hsumEq⟩
          subst axis
          have hProdSum : ((szList.toArray.map fun sz => inShape.set! ax sz).toList.foldl
              (fun acc s => acc + shapeProd s.toList) 0) = shapeProd inShape.toList := by
            have haux : ∀ (l : List Nat),
                (l.map fun sz => inShape.set! ax sz).foldl (fun acc s => acc + shapeProd s.toList) 0 =
                (l.foldl (· + ·) 0) * (shapeProd (inShape.toList.take ax) * shapeProd (inShape.toList.drop (ax + 1))) := by
              intro l
              have hfold : ∀ (f : Nat → Nat) (init : Nat) (xs : List Nat),
                  xs.foldl (fun acc s => acc + f s) init = init + xs.foldl (fun acc s => acc + f s) 0 := by
                intro f init xs
                induction xs generalizing init with
                | nil => simp
                | cons a as iha => simp only [List.foldl_cons, Nat.zero_add]; rw [iha, iha (f a)]; omega
              have hfoldSum : ∀ (init : Nat) (xs : List Nat),
                  xs.foldl (· + ·) init = init + xs.foldl (· + ·) 0 := by
                intro init xs
                induction xs generalizing init with
                | nil => simp
                | cons a as iha => simp only [List.foldl_cons, Nat.zero_add]; rw [iha, iha a]; omega
              have hmapFold : ∀ (init : Nat) (xs : List Nat),
                  (xs.map fun sz => inShape.set! ax sz).foldl (fun acc sh => acc + shapeProd sh.toList) init =
                  xs.foldl (fun acc sz => acc + shapeProd (inShape.set! ax sz).toList) init := by
                intro init xs
                induction xs generalizing init with
                | nil => rfl
                | cons a as iha => simp only [List.map_cons, List.foldl_cons]; exact iha _
              induction l with
              | nil => simp
              | cons s rest ih =>
                simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
                have hset : (inShape.set! ax s).toList = inShape.toList.set ax s := by
                  simp [Array.set!]
                rw [hmapFold (shapeProd (inShape.set! ax s).toList) rest,
                  hfold (fun x => shapeProd (inShape.set! ax x).toList) (shapeProd (inShape.set! ax s).toList) rest,
                  ← hmapFold 0 rest, ih, hset, shapeProd_set_replace inShape.toList ax s (by simpa using haxLt),
                  hfoldSum s rest, Nat.add_mul]
            rw [Array.toList_map, List.toList_toArray, haux szList, hsumEq, getD_array_of_lt haxLt]
            exact (shapeProd_eq_decomp inShape.toList ax (by simpa using haxLt)).symm
          have hEvalSplitGraph :
              ∀ (sem : OpSemantics CoreOp UInt16), CoreViewLawful sem →
                ∀ (target : Target) (x : TensorVal UInt16) (env : Env UInt16),
                  x.shape = inShape.toList → env 0 = some x →
                  ∃ ys, evalGraphOutputs sem (mkWave5SplitSliceGraph target { shape := inShape, dtype := .fp16 } ax szList.toArray) env = some ys ∧
                    ys.length = numOutputs ∧
                    (∀ k (hk : k < ys.length),
                      let y := ys[k]
                      let off := (prefixSumsAux szList.toArray.toList 0).getD k 0
                      y.shape = ((szList.toArray.map fun sz => inShape.set! ax sz).getD k #[]).toList ∧
                      ∀ (coords : List Nat), ValidCoords y.shape coords →
                        let inCoords := (List.range inShape.size).map fun i =>
                          if i == ax then off + coords.getD i 0 else coords.getD i 0
                        tensorAtCoords? y coords = tensorAtCoords? x inCoords) ∧
                    evalConcat ax ys = some x := by {
          intro sem hlaw target x env hxSh hEnv0
          have hPosIn := list_all_pos_of_array hInPos
          let offs := (prefixSumsAux szList 0).toArray
          -- Build each slice output explicitly
          have hSliceEach : ∀ k (hk : k < szList.length),
              let off := offs.getD k 0
              let sz := szList[k]
              let beg := (Array.replicate inShape.size 0).set! ax off
              let en := inShape.set! ax (off + sz)
              let st := Array.replicate inShape.size 1
              validSliceParams x.shape beg en st = true ∧
              sliceShape x.shape beg en st = (inShape.set! ax sz).toList := by
            intro k hk
            have hkOff : k < offs.size := by simp [offs, prefixSumsAux_len, hk]
            have hbound := prefixSumsAux_bounds szList 0 k hk
            simp only [Nat.zero_add, hsumEq] at hbound
            have hoffEq : offs.getD k 0 = (prefixSumsAux szList 0).getD k 0 := by
              rw [getD_array_of_lt hkOff, getD_list_of_lt (by rw [prefixSumsAux_len]; exact hk)]
              rfl
            have hszKPos : szList[k] > 0 := hszPos _ (List.getElem_mem hk)
            constructor
            · unfold validSliceParams
              simp only [hxSh, Array.length_toList, Array.size_set!, Array.size_replicate,
                beq_self_eq_true, Bool.true_and, List.all_eq_true, List.mem_range, Bool.and_eq_true,
                decide_eq_true_eq]
              intro i hi
              have hgetSt : (Array.replicate inShape.size 1).getD i 0 = 1 := by
                rw [getD_array_of_lt (by simp [hi])]; simp
              have hgetBeg : ((Array.replicate inShape.size 0).set! ax (offs.getD k 0)).getD i 0 =
                  if i = ax then offs.getD k 0 else 0 := by
                rw [getD_array_of_lt (by simp [hi])]
                simp only [Array.set!, Array.setIfInBounds, Array.size_replicate, haxLt, ↓reduceDIte]
                rw [Array.getElem_set]
                by_cases heq : i = ax
                · subst heq; simp
                · simp [Ne.symm heq, heq]
              have hgetEn : (inShape.set! ax (offs.getD k 0 + szList[k])).getD i 0 =
                  if i = ax then offs.getD k 0 + szList[k] else inShape[i] := by
                rw [getD_array_of_lt (by simp [hi])]
                simp only [Array.set!, Array.setIfInBounds, haxLt, ↓reduceDIte]
                rw [Array.getElem_set]
                by_cases heq : i = ax
                · subst heq; simp
                · simp [Ne.symm heq, heq]
              rw [hgetSt, hgetBeg, hgetEn, getD_list_of_lt (by simpa using hi)]
              by_cases heq : i = ax
              · subst heq
                simp only [↓reduceIte, hoffEq]
                have hgetAx : inShape.getD i 0 = inShape[i] := getD_array_of_lt haxLt
                have hlistEq : inShape.toList[i] = inShape[i] := rfl
                omega
              · simp only [heq, ↓reduceIte]
                exact ⟨⟨Nat.zero_lt_one, hPosIn _ (List.getElem_mem (by simpa using hi))⟩, Nat.le_refl _⟩
            · have hsetL : (inShape.set! ax szList[k]).toList = inShape.toList.set ax szList[k] := by
                simp [Array.set!]
              rw [hsetL]
              refine List.ext_getElem (by simp [sliceShape, hxSh]) fun i hi1 hi2 => ?_
              have hi : i < inShape.size := by simpa [sliceShape, hxSh] using hi1
              have hgetSt : (Array.replicate inShape.size 1).getD i 0 = 1 := by
                rw [getD_array_of_lt (by simp [hi])]; simp
              have hgetBeg : ((Array.replicate inShape.size 0).set! ax (offs.getD k 0)).getD i 0 =
                  if i = ax then offs.getD k 0 else 0 := by
                rw [getD_array_of_lt (by simp [hi])]
                simp only [Array.set!, Array.setIfInBounds, Array.size_replicate, haxLt, ↓reduceDIte]
                rw [Array.getElem_set]
                by_cases heq : i = ax
                · subst heq; simp
                · simp [Ne.symm heq, heq]
              have hgetEn : (inShape.set! ax (offs.getD k 0 + szList[k])).getD i 0 =
                  if i = ax then offs.getD k 0 + szList[k] else inShape[i] := by
                rw [getD_array_of_lt (by simp [hi])]
                simp only [Array.set!, Array.setIfInBounds, haxLt, ↓reduceDIte]
                rw [Array.getElem_set]
                by_cases heq : i = ax
                · subst heq; simp
                · simp [Ne.symm heq, heq]
              simp only [sliceShape, hxSh, Array.length_toList, List.getElem_map, List.getElem_range,
                List.getElem_set, hgetSt, hgetBeg, hgetEn]
              by_cases heq : i = ax
              · subst heq
                simp only [↓reduceIte, sliceAxisDim]
                have hcond : (1 == 0 || decide (offs.getD k 0 + szList[k] ≤ offs.getD k 0)) = false := by
                  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
                simp only [hcond, Bool.false_eq_true, ↓reduceIte]
                omega
              · simp only [heq, Ne.symm heq, ↓reduceIte, sliceAxisDim]
                have hdPos : inShape[i] > 0 := hPosIn _ (List.getElem_mem (by simpa using hi))
                have hcond : (1 == 0 || decide (inShape[i] ≤ 0)) = false := by
                  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
                simp only [hcond, Bool.false_eq_true, ↓reduceIte]
                have hlistEq : inShape.toList[i] = inShape[i] := rfl
                omega
          -- Evaluate all slice nodes sequentially
          let sliceVal (k : Fin szList.length) : TensorVal UInt16 :=
            (evalSlice ((Array.replicate inShape.size 0).set! ax (offs.getD k.val 0))
              (inShape.set! ax (offs.getD k.val 0 + szList[k.val]))
              (Array.replicate inShape.size 1) x).getD x
          have hSliceValEq : ∀ (k : Fin szList.length),
              evalSlice ((Array.replicate inShape.size 0).set! ax (offs.getD k.val 0))
                (inShape.set! ax (offs.getD k.val 0 + szList[k.val]))
                (Array.replicate inShape.size 1) x = some (sliceVal k) := by
            intro k
            obtain ⟨y, hy, _, _, _⟩ := evalSlice_of_valid _ _ _ x (hSliceEach k.val k.isLt).1 (hxSh ▸ hPosIn)
            dsimp only [sliceVal]; rw [hy]; rfl
          let ys : List (TensorVal UInt16) := List.ofFn sliceVal
          -- Prove evalNodes on the split-slice graph binds k + 1 -> sliceVal k and leaves 0 -> x
          have hEvalNodes : ∀ (m : Nat) (hm : m ≤ szList.length),
              ∃ envM, evalNodes sem env
                ((mkWave5SplitSliceGraph target { shape := inShape, dtype := .fp16 } ax szList.toArray).nodes.toList.take m) = some envM ∧
                envM 0 = some x ∧
                ∀ j (hj : j < m), envM (j + 1) = some (sliceVal ⟨j, Nat.lt_of_lt_of_le hj hm⟩) := by
            intro m hm
            induction m with
            | zero => exact ⟨env, rfl, hEnv0, fun _ hj => by cases hj⟩
            | succ m ihm =>
              obtain ⟨envM, hEM, hE0, hEj⟩ := ihm (Nat.le_of_lt hm)
              have hlenNodes : (mkWave5SplitSliceGraph target { shape := inShape, dtype := .fp16 } ax szList.toArray).nodes.toList.length = szList.length := by
                simp [mkWave5SplitSliceGraph]
              rw [List.take_succ_eq_append_getElem (by omega), evalNodes_append, hEM]
              dsimp only [Option.bind]
              have hnd : (mkWave5SplitSliceGraph target { shape := inShape, dtype := .fp16 } ax szList.toArray).nodes.toList[m]'(by omega) =
                  { name := s!"split_{m}",
                    op := .slice ((Array.replicate inShape.size 0).set! ax (offs.getD m 0))
                      (inShape.set! ax (offs.getD m 0 + szList[m])) (Array.replicate inShape.size 1),
                    inputs := #[0],
                    outputs := #[(m + 1, { shape := inShape.set! ax szList[m], dtype := .fp16 })] } := by
                simp [mkWave5SplitSliceGraph, offs]
              rw [hnd]
              have hsv := hSliceValEq ⟨m, hm⟩
              have hEvOp : sem.evalOp
                  (.slice ((Array.replicate inShape.size 0).set! ax (offs.getD m 0))
                    (inShape.set! ax (offs.getD m 0 + szList[m])) (Array.replicate inShape.size 1))
                  [x] [{ shape := inShape.set! ax szList[m], dtype := .fp16 }] =
                  some [sliceVal ⟨m, hm⟩] := by
                rw [hlaw.slice_law _ _ _ _ _ _ rfl, hsv]; rfl
              have hShY : (sliceVal ⟨m, hm⟩).shape = (inShape.set! ax szList[m]).toList := by
                obtain ⟨y, hy, hsh, _, _⟩ := evalSlice_of_valid _ _ _ x (hSliceEach m hm).1 (hxSh ▸ hPosIn)
                have hyEq : sliceVal ⟨m, hm⟩ = y := Option.some.inj (hsv.symm.trans hy)
                rw [hyEq, hsh, (hSliceEach m hm).2]
              rw [evalNodes_cons_step rfl (by simp [lookupAll, hE0]) hEvOp hShY]
              refine ⟨Env.set envM (m + 1) (sliceVal ⟨m, hm⟩), rfl, by simp [Env.set, hE0], fun j hj => ?_⟩
              by_cases hjm : j = m
              · subst hjm; simp [Env.set]
              · have hne : (j + 1 == m + 1) = false := beq_false_of_ne (by omega)
                simp [Env.set, hne, hEj j (by omega)]
          obtain ⟨envF, hEF, _, hFj⟩ := hEvalNodes szList.length (Nat.le_refl _)
          have hTakeAll : (mkWave5SplitSliceGraph target { shape := inShape, dtype := .fp16 } ax szList.toArray).nodes.toList.take szList.length =
              (mkWave5SplitSliceGraph target { shape := inShape, dtype := .fp16 } ax szList.toArray).nodes.toList := by
            apply List.take_of_length_le; simp [mkWave5SplitSliceGraph]
          rw [hTakeAll] at hEF
          have hLookOut : lookupAll envF
              (mkWave5SplitSliceGraph target { shape := inShape, dtype := .fp16 } ax szList.toArray).outputs.toList = some ys := by
            have hgen : ∀ (m start : Nat) (hsm : start + m ≤ szList.length),
                lookupAll envF (List.ofFn (n := m) fun i : Fin m => start + i.val + 1) =
                  some (List.ofFn (n := m) fun i : Fin m => sliceVal ⟨start + i.val, by omega⟩) := by
              intro m
              induction m with
              | zero => intro _ _; rfl
              | succ m ihm =>
                intro start hsm
                rw [List.ofFn_succ, lookupAll, List.ofFn_succ]
                have hstLt : start < szList.length := by omega
                have hrec := ihm (start + 1) (by omega)
                have hrec' : lookupAll envF (List.ofFn (n := m) fun i : Fin m => start + (i.val + 1) + 1) =
                    some (List.ofFn (n := m) fun i : Fin m => sliceVal ⟨start + (i.val + 1), by omega⟩) := by
                  simpa [Nat.add_assoc, Nat.add_comm 1] using hrec
                simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ, hFj start hstLt, hrec']
            have heqO : (mkWave5SplitSliceGraph target { shape := inShape, dtype := .fp16 } ax szList.toArray).outputs.toList =
                List.ofFn (n := szList.length) fun i : Fin szList.length => 0 + i.val + 1 := by
              refine List.ext_getElem (by simp [mkWave5SplitSliceGraph]) fun i _ _ => by simp [mkWave5SplitSliceGraph]
            rw [heqO]; simpa [ys] using hgen szList.length 0 (by omega)
          have hGraph : evalGraphOutputs sem
              (mkWave5SplitSliceGraph target { shape := inShape, dtype := .fp16 } ax szList.toArray) env = some ys := by
            have hInM : inputShapesMatch env
                (mkWave5SplitSliceGraph target { shape := inShape, dtype := .fp16 } ax szList.toArray).inputs.toList = true := by
              simp [mkWave5SplitSliceGraph, inputShapesMatch, hEnv0, hxSh]
            unfold evalGraphOutputs evalGraph
            simp only [hInM, ↓reduceIte, hEF, hLookOut]
          have hEachProp : ∀ k (hk : k < ys.length),
              let y := ys[k]
              let off := (prefixSumsAux szList 0).getD k 0
              y.shape = ((szList.toArray.map fun sz => inShape.set! ax sz).getD k #[]).toList ∧
              ∀ (coords : List Nat), ValidCoords y.shape coords →
                let inCoords := (List.range inShape.size).map fun i =>
                  if i == ax then off + coords.getD i 0 else coords.getD i 0
                tensorAtCoords? y coords = tensorAtCoords? x inCoords := by
            intro k hk
            have hkSz : k < szList.length := by simpa [ys] using hk
            have hyk : ys[k] = sliceVal ⟨k, hkSz⟩ := by simp [ys]
            obtain ⟨y, hy, hsh, _, hcoords⟩ := evalSlice_of_valid _ _ _ x (hSliceEach k hkSz).1 (hxSh ▸ hPosIn)
            have hyEq : sliceVal ⟨k, hkSz⟩ = y := Option.some.inj ((hSliceValEq ⟨k, hkSz⟩).symm.trans hy)
            have hshEq : (ys[k]).shape = (inShape.set! ax szList[k]).toList := by
              rw [hyk, hyEq, hsh, (hSliceEach k hkSz).2]
            have hgetOut : (szList.toArray.map fun sz => inShape.set! ax sz).getD k #[] = inShape.set! ax szList[k] := by
              rw [getD_array_of_lt (by simpa using hkSz)]; simp
            refine ⟨by rw [hshEq, hgetOut], fun coords hvc => ?_⟩
            rw [hyk, hyEq]
            have hc := hcoords coords (by simpa [hyk, hyEq] using hvc)
            rw [hc]
            congr 1
            refine List.ext_getElem (by simp [hxSh]) fun i hi1 hi2 => ?_
            have hi : i < inShape.size := by simpa using hi2
            simp only [List.getElem_map, List.getElem_range]
            have hgetSt : (Array.replicate inShape.size 1).getD i 0 = 1 := by
              rw [getD_array_of_lt (by simp [hi])]; simp
            have hgetBeg : ((Array.replicate inShape.size 0).set! ax (offs.getD k 0)).getD i 0 =
                if i = ax then offs.getD k 0 else 0 := by
              rw [getD_array_of_lt (by simp [hi])]
              simp only [Array.set!, Array.setIfInBounds, Array.size_replicate, haxLt, ↓reduceDIte]
              rw [Array.getElem_set]
              by_cases heq : i = ax
              · subst heq; simp
              · simp [Ne.symm heq, heq]
            rw [hgetSt, hgetBeg, Nat.mul_one]
            by_cases heq : i = ax
            · subst heq
              simp only [↓reduceIte, beq_self_eq_true]
              have hkOff : k < offs.size := by simp [offs, prefixSumsAux_len, hkSz]
              have hEqOff : offs.getD k 0 = (prefixSumsAux szList 0).getD k 0 := by
                rw [getD_array_of_lt hkOff, getD_list_of_lt (by rw [prefixSumsAux_len]; exact hkSz)]; rfl
              rw [hEqOff]
            · simp only [heq, ↓reduceIte, Nat.zero_add, beq_false_of_ne heq, Bool.false_eq_true]
          -- Prove left-inverse round-trip `evalConcat ax ys = some x`
          have hRoundTrip : evalConcat ax ys = some x := by
            have hysNe : ys ≠ [] := by
              intro h; have := congrArg List.length h; simp only [ys, List.length_ofFn, List.length_nil] at this; omega
            obtain ⟨y0, yrest, hysCons⟩ := List.exists_cons_of_ne_nil hysNe
            have hy0 : y0 = ys[0]'(by simp [ys]; omega) := by
              have := List.getElem_of_eq hysCons (i := 0) (by simp [ys]; omega); simpa using this.symm
            have hEachSh : ∀ k (hk : k < ys.length), (ys[k]).shape = inShape.toList.set ax (szList[k]'(by simpa [ys] using hk)) := by
              intro k hk
              have hkSz : k < szList.length := by simpa [ys] using hk
              have h1 := (hEachProp k hk).1
              rw [getD_array_of_lt (by simpa using hkSz)] at h1
              simpa [Array.set!] using h1
            have hy0Sh : y0.shape = inShape.toList.set ax (szList[0]'(by omega)) := by
              rw [hy0]; exact hEachSh 0 (by simp [ys]; omega)
            have hy0Pos : y0.shape.all (· > 0) = true := by
              apply list_all_pos_of_forall; rw [hy0Sh]; intro d hd
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd; rw [List.getElem_set]
              split
              · exact hszPos _ (List.getElem_mem (by omega))
              · exact hPosIn _ (List.getElem_mem (by simpa using hj))
            have haxGe : decide (ax >= y0.shape.length) = false :=
              decide_eq_false (by rw [hy0Sh, List.length_set, Array.length_toList]; omega)
            have hcompat : (ys.all fun u =>
                u.shape.length == y0.shape.length && u.shape.all (· > 0) &&
                (List.range y0.shape.length).all fun i => i == ax || u.shape.getD i 0 == y0.shape.getD i 0) = true := by
              rw [List.all_eq_true]; intro u hu
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
              have hsk := hEachSh k hk
              have huPos : (ys[k]).shape.all (· > 0) = true := by
                apply list_all_pos_of_forall; rw [hsk]; intro d hd
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd; rw [List.getElem_set]
                split
                · exact hszPos _ (List.getElem_mem _)
                · exact hPosIn _ (List.getElem_mem (by simpa using hj))
              rw [huPos]
              simp only [hsk, hy0Sh, List.length_set, beq_self_eq_true, Bool.and_self,
                Bool.true_and, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq]
              intro i hi
              by_cases heq : i = ax
              · exact Or.inl heq
              · right
                have hiIn : i < inShape.toList.length := by simpa using hi
                have hkSz : k < szList.length := by simpa [ys] using hk
                have h0Sz : 0 < szList.length := by omega
                rw [getD_list_of_lt (l := inShape.toList.set ax (szList[k]'hkSz)) (by rw [List.length_set]; exact hiIn),
                  getD_list_of_lt (l := inShape.toList.set ax (szList[0]'h0Sz)) (by rw [List.length_set]; exact hiIn),
                  List.getElem_set, List.getElem_set]
                simp [Ne.symm heq]
            have hsumYs : ys.foldl (fun acc u => acc + u.shape.getD ax 0) 0 = inShape.getD ax 0 := by
              have haux : ∀ (k : Nat) (hk : k ≤ ys.length),
                  (ys.take k).foldl (fun acc u => acc + u.shape.getD ax 0) 0 =
                  (szList.take k).foldl (· + ·) 0 := by
                intro k hk
                induction k with
                | zero => simp
                | succ k ihk =>
                  have hkLt : k < ys.length := Nat.lt_of_succ_le hk
                  have hkSz : k < szList.length := by simpa [ys] using hkLt
                  rw [List.take_succ_eq_append_getElem hkLt, List.take_succ_eq_append_getElem hkSz,
                    List.foldl_append, List.foldl_append, ihk (Nat.le_of_lt hkLt)]
                  simp only [List.foldl_cons, List.foldl_nil, hEachSh k hkLt]
                  rw [getD_list_of_lt (by simp [haxLt]), List.getElem_set_self]
              have hfull := haux ys.length (Nat.le_refl _)
              rw [List.take_of_length_le (Nat.le_refl _), List.take_of_length_le (by simp [ys]), hsumEq] at hfull
              exact hfull
            have houtSh : ((List.range y0.shape.length).map fun i =>
                if i == ax then inShape.getD ax 0 else y0.shape.getD i 0) = x.shape := by
              rw [hxSh]; refine List.ext_getElem (by simp [hy0Sh]) fun i hi1 hi2 => ?_
              have hi : i < inShape.size := by simpa using hi2
              simp only [List.getElem_map, List.getElem_range]
              by_cases heq : i = ax
              · subst heq; simp [getD_array_of_lt hi]
              · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte, hy0Sh]
                rw [getD_list_of_lt (by simp [hi]), List.getElem_set]
                simp [Ne.symm heq]
            have hn0 : 0 < shapeProd y0.shape := shapeProd_pos _ ((list_all_pos_iff _).mp hy0Pos)
            rw [hysCons]; unfold evalConcat
            simp only [hy0Pos, Bool.not_true, haxGe, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
              ← hysCons, hcompat, hsumYs, houtSh, hn0, ↓reduceDIte]
            apply congrArg some
            cases x with | mk xSh xData =>
            dsimp only at hxSh ⊢
            have hCatSh : ((List.range y0.shape.length).map fun i =>
                if i == ax then List.foldl (fun acc t => acc + t.shape.getD ax 0) 0 (y0 :: yrest)
                else y0.shape.getD i 0) = xSh := by rw [← hysCons, hsumYs, houtSh]
            apply tensorVal_ext (by dsimp only; exact hCatSh)
            intro outIdxVal outIdxLt
            have outIdxLt' : outIdxVal < shapeProd xSh := by dsimp only at outIdxLt; rw [hCatSh] at outIdxLt; exact outIdxLt
            let outIdx : Fin (shapeProd xSh) := ⟨outIdxVal, outIdxLt'⟩
            dsimp only
            -- Prove concatLookup on ys at axCoord finds slice k with off + localAx = axCoord
            have hLookupInv : ∀ (m : Nat) (hm : m ≤ ys.length) (c : Nat),
                c < (szList.take m).foldl (· + ·) 0 →
                ∃ (k : Nat) (hk : k < m),
                  concatLookup ax (ys.take m) c = some (ys[k]'(Nat.lt_of_lt_of_le hk hm), c - (prefixSumsAux szList 0).getD k 0) ∧
                  (prefixSumsAux szList 0).getD k 0 ≤ c ∧
                  c - (prefixSumsAux szList 0).getD k 0 < szList[k]'(by have := Nat.lt_of_lt_of_le hk hm; simpa [ys] using this) := by
              intro m
              induction m with
              | zero => intro _ c hc; simp at hc
              | succ m ihm =>
                intro hm c hc
                have hmLt : m < ys.length := Nat.lt_of_succ_le hm
                have hmSz : m < szList.length := by simpa [ys] using hmLt
                rw [List.take_succ_eq_append_getElem hmLt, concatLookup_append]
                have hsumM : (ys.take m).foldl (fun acc u => acc + u.shape.getD ax 0) 0 =
                    (szList.take m).foldl (· + ·) 0 := by
                  have haux : ∀ (j : Nat) (hj : j ≤ ys.length),
                      (ys.take j).foldl (fun acc u => acc + u.shape.getD ax 0) 0 = (szList.take j).foldl (· + ·) 0 := by
                    intro j hj
                    induction j with
                    | zero => simp
                    | succ j ihj =>
                      have hjLt : j < ys.length := Nat.lt_of_succ_le hj
                      have hjSz : j < szList.length := by simpa [ys] using hjLt
                      rw [List.take_succ_eq_append_getElem hjLt, List.take_succ_eq_append_getElem hjSz,
                        List.foldl_append, List.foldl_append, ihj (Nat.le_of_lt hjLt)]
                      simp only [List.foldl_cons, List.foldl_nil, hEachSh j hjLt]
                      rw [getD_list_of_lt (by simp [haxLt]), List.getElem_set_self]
                  exact haux m (Nat.le_of_lt hmLt)
                rw [hsumM]
                by_cases hltM : c < (szList.take m).foldl (· + ·) 0
                · simp only [hltM, ↓reduceIte]
                  obtain ⟨k, hk, hcl, hle, hloc⟩ := ihm (Nat.le_of_lt hm) c hltM
                  exact ⟨k, Nat.lt_succ_of_lt hk, hcl, hle, hloc⟩
                · simp only [hltM, ↓reduceIte, concatLookup]
                  have hpfM : (prefixSumsAux szList 0).getD m 0 = (szList.take m).foldl (· + ·) 0 := by
                    have hgen : ∀ (l : List Nat) (off j : Nat) (hj : j < l.length),
                        (prefixSumsAux l off).getD j 0 = off + (l.take j).foldl (· + ·) 0 := by
                      intro l
                      induction l with
                      | nil => intro _ _ hj; cases hj
                      | cons a as iha =>
                        intro off j hj
                        cases j with
                        | zero => simp [prefixSumsAux]
                        | succ j =>
                          simp only [prefixSumsAux, List.getD_cons_succ, List.take_succ_cons, List.foldl_cons, Nat.zero_add]
                          rw [iha (off + a) j (Nat.lt_of_succ_lt_succ hj)]
                          have hfold : ∀ (init : Nat) (xs : List Nat),
                              xs.foldl (· + ·) init = init + xs.foldl (· + ·) 0 := by
                            intro init xs
                            induction xs generalizing init with
                            | nil => simp
                            | cons b bs ihb => simp only [List.foldl_cons, Nat.zero_add]; rw [ihb, ihb b]; omega
                          rw [hfold a (as.take j)]; omega
                    simpa using hgen szList 0 m hmSz
                  rw [List.take_succ_eq_append_getElem hmSz, List.foldl_append, List.foldl_cons, List.foldl_nil] at hc
                  have hdm : (ys[m]).shape.getD ax 0 = szList[m] := by
                    rw [hEachSh m hmLt, getD_list_of_lt (by simp [haxLt]), List.getElem_set_self]
                  have hsubLt : c - (szList.take m).foldl (· + ·) 0 < (ys[m]).shape.getD ax 0 := by omega
                  simp only [hsubLt, ↓reduceIte]
                  exact ⟨m, Nat.lt_succ_self m, by rw [hpfM], by omega, by omega⟩
            have hUnfLt := unflatten_lt xSh (hxSh ▸ hPosIn) outIdx.val outIdx.isLt
            have haxCLt : (unflatten xSh outIdx.val).getD ax 0 < (szList.take ys.length).foldl (· + ·) 0 := by
              rw [List.take_of_length_le (by simp [ys]), hsumEq, getD_array_of_lt haxLt]
              have haxX : ax < xSh.length := by simpa [hxSh] using haxLt
              rw [getD_list_of_lt (by rw [unflatten_length]; exact haxX)]
              simpa [hxSh] using hUnfLt ax haxX
            obtain ⟨k, hk, hcl, hle, hloc⟩ := hLookupInv ys.length (Nat.le_refl _) _ haxCLt
            rw [List.take_of_length_le (Nat.le_refl _)] at hcl
            rw [hcl]
            dsimp only
            let locCoords := (List.range y0.shape.length).map fun i =>
              if i == ax then (unflatten xSh outIdx.val).getD ax 0 - (prefixSumsAux szList 0).getD k 0
              else (unflatten xSh outIdx.val).getD i 0
            have hLocValid : ValidCoords (ys[k]).shape locCoords := by
              rw [hEachSh k hk]
              refine ⟨by simp [locCoords, hy0Sh], fun i hi => ?_⟩
              have hiIn : i < inShape.size := by simpa using hi
              have hkSz : k < szList.length := by simpa [ys] using hk
              rw [getD_list_of_lt (l := locCoords) (by simp [locCoords, hy0Sh, hiIn]),
                List.getElem_map, List.getElem_range,
                getD_list_of_lt (l := inShape.toList.set ax (szList[k]'hkSz)) (by simp [hiIn]), List.getElem_set]
              by_cases heq : i = ax
              · subst heq; simp only [beq_self_eq_true, ↓reduceIte]; exact hloc
              · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte, Ne.symm heq]
                have hiX : i < xSh.length := by simpa [hxSh] using hiIn
                rw [getD_list_of_lt (by rw [unflatten_length]; exact hiX)]
                simpa [hxSh] using hUnfLt i hiX
            have hflLt := flatIndex_lt_of_validCoords hLocValid
            rw [dite_eq_left hflLt]
            have hAt := (hEachProp k hk).2 locCoords hLocValid
            rw [tensorAtCoords_of_valid (ys[k]) locCoords hLocValid] at hAt
            have hInCoordsEq : ((List.range inShape.size).map fun i =>
                if i == ax then (prefixSumsAux szList 0).getD k 0 + locCoords.getD i 0
                else locCoords.getD i 0) = unflatten xSh outIdx.val := by
              refine List.ext_getElem (by rw [List.length_map, List.length_range, unflatten_length, hxSh]; simp) fun i hi1 hi2 => ?_
              have hi : i < inShape.size := by simpa using hi1
              simp only [List.getElem_map, List.getElem_range]
              rw [getD_list_of_lt (l := locCoords) (by simp [locCoords, hy0Sh, hi]), List.getElem_map, List.getElem_range]
              by_cases heq : i = ax
              · subst heq
                simp only [beq_self_eq_true, ↓reduceIte]
                rw [getD_list_of_lt hi2] at hle ⊢; omega
              · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte, getD_list_of_lt hi2]
            rw [hInCoordsEq] at hAt
            have hUnfValid : ValidCoords xSh (unflatten xSh outIdx.val) :=
              ⟨unflatten_length _ _, fun i hi => by
                rw [getD_list_of_lt (by rw [unflatten_length]; exact hi), getD_list_of_lt hi]
                exact hUnfLt i hi⟩
            have hAtX := tensorAtCoords_of_valid ({ shape := xSh, data := xData } : TensorVal UInt16) _ hUnfValid
            dsimp only at hAt
            rw [hAtX] at hAt
            have hval := Option.some.inj hAt
            rw [hval]
            congr 1
            exact Fin.ext (flatIndex_unflatten xSh (hxSh ▸ hPosIn) outIdx.val outIdx.isLt)
          exact ⟨ys, hGraph, by simp [ys, hszLen], hEachProp, hRoundTrip⟩ }
          refine ⟨hnumPos, by simpa using hszLen, by simp [hszLen], haxLt,
            array_all_pos_of_forall (by simpa using hszPos), by simpa using hsumEq, hProdSum, hEvalSplitGraph, ?_⟩
          · intro target nodeName
            let inTy : TensorType := { shape := inShape, dtype := .fp16 }
            let outShapesArr := szList.toArray.map fun sz => inShape.set! ax sz
            let spOuts : Array (ValueId × TensorType) :=
              Array.ofFn (n := szList.toArray.size) fun k => (k.val + 1, { shape := outShapesArr.getD k.val #[], dtype := .fp16 })
            let decompNodes := decomposeSplitSlicesAux nodeName 0 inShape ax szList.toArray spOuts 0 0 #[]
            let specNodes := (mkWave5SplitSliceGraph target inTy ax szList.toArray).nodes
            have hAux := decomposeSplitSlicesAux_spec nodeName 0 inShape ax szList.toArray spOuts
              szList.toArray.size 0 0 #[] (by simp) (Nat.zero_le _) (by simp)
            rcases hAux with ⟨hDSz, _, hDEach⟩
            have hDSzEq : decompNodes.size = szList.toArray.size := by simpa [decompNodes] using hDSz
            have hSpecSz : specNodes.size = szList.toArray.size := by simp [specNodes, mkWave5SplitSliceGraph]
            have hMatchEach : ∀ k (hk : k < szList.toArray.size),
                (decompNodes[k]'(by omega)).op = (specNodes[k]'(by omega)).op ∧
                (decompNodes[k]'(by omega)).inputs = (specNodes[k]'(by omega)).inputs ∧
                (decompNodes[k]'(by omega)).outputs = (specNodes[k]'(by omega)).outputs := by
              intro k hk
              have h1 := hDEach k hk
              dsimp only at h1
              have hkL : k < szList.length := by simpa using hk
              have hoffEq : (prefixSumsAux szList 0).toArray.getD k 0 = (prefixSumsAux szList 0).getD k 0 := by
                rw [getD_array_of_lt (by simp [prefixSumsAux_len, hkL]), getD_list_of_lt (by rw [prefixSumsAux_len]; exact hkL)]
                rfl
              have hOutEq : spOuts[k]! = (k + 1, { shape := inShape.set! ax szList[k], dtype := .fp16 }) := by
                have hkSp : k < spOuts.size := by simp [spOuts, hkL]
                rw [getElem!_pos spOuts k hkSp]
                simp only [spOuts, Array.getElem_ofFn]
                congr 1; congr 1
                rw [getD_array_of_lt (by simp [outShapesArr, hkL])]
                simp [outShapesArr]
              refine ⟨?_, ?_, ?_⟩
              · simpa [decompNodes, specNodes, mkWave5SplitSliceGraph, hoffEq] using h1.1
              · simpa [decompNodes, specNodes, mkWave5SplitSliceGraph] using h1.2.1
              · simpa [decompNodes, specNodes, mkWave5SplitSliceGraph, hOutEq] using h1.2.2
            have hNodesExists : ∀ k, k < szList.toArray.size →
                ∃ d s, decompNodes[k]? = some d ∧ specNodes[k]? = some s ∧
                  d.op = s.op ∧ d.inputs = s.inputs ∧ d.outputs = s.outputs := by
              intro k hk
              have hm := hMatchEach k hk
              exact ⟨decompNodes[k]'(by omega), specNodes[k]'(by omega),
                Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega),
                hm.1, hm.2.1, hm.2.2⟩
            let st0 : DecomposeState := { outNodes := #[], aliases := #[], nextId := szList.toArray.size + 1, elidedCount := 0 }
            let spNode : IRNode HighOp := { name := nodeName, op := .split ax szList.toArray, inputs := #[0], outputs := spOuts }
            have hDecompSplitCommon :
                (szList.toArray.size = 1 →
                  decomposeNode #[(0, "x", inTy)] true st0 spNode =
                    .ok { outNodes := #[], aliases := #[(1, 0)], nextId := 2, elidedCount := 1 }) ∧
                (szList.toArray.size ≥ 2 →
                  decomposeNode #[(0, "x", inTy)] true st0 spNode =
                    .ok { outNodes := decompNodes, aliases := #[], nextId := szList.toArray.size + 1, elidedCount := 0 }) := by
              have hSzSp : spOuts.size = szList.toArray.size := by simp [spOuts]
              have hAxNotGe : (decide (ax ≥ inShape.size)) = false := decide_eq_false (by omega)
              have hSumFold : szList.toArray.foldl (· + ·) 0 = inShape[ax]! := by
                rw [getElem!_pos inShape ax haxLt, ← getD_array_of_lt haxLt]
                simpa using hsumEq
              have hLookTy : lookupTypeInCore #[(0, "x", { shape := inShape, dtype := .fp16 })] #[] 0 = some { shape := inShape, dtype := .fp16 } := by
                simp [lookupTypeInCore]
              have hBase : ∀ (hEq1 : Bool), (szList.toArray.size == 1) = hEq1 →
                  decomposeNode #[(0, "x", inTy)] true st0 spNode =
                    if hEq1 then
                      .ok { outNodes := #[], aliases := #[(spOuts[0]!.1, 0)], nextId := szList.toArray.size + 1, elidedCount := 1 }
                    else
                      .ok { outNodes := decompNodes, aliases := #[], nextId := szList.toArray.size + 1, elidedCount := 0 } := by
                intro hEq1 hh
                unfold decomposeNode
                have hMap0 : Array.map (lookupAlias #[]) #[0] = #[0] := by
                  apply Array.ext (by simp)
                  intro i hi1 _
                  have hi0 : i = 0 := by simp at hi1; omega
                  subst hi0; simp [lookupAlias, lookupAliasAux]
                have hSz0 : (#[0] : Array ValueId).size = 1 := rfl
                have hNotLe : ¬ (inShape.size ≤ ax) := by omega
                simp only [spNode, st0, inTy, hMap0, hSz0,
                  bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hSzSp,
                  hSumFold, hh, Bool.not_true, bind, Except.bind, pure, Pure.pure,
                  Except.pure, decompNodes]
                cases hEq1 <;> simp [hLookTy, hNotLe]
              constructor
              · intro h1
                have hres := hBase true (by simp [h1])
                have h0Lt : 0 < spOuts.size := by omega
                have hSp0 : spOuts[0]!.1 = 1 := by
                  rw [getElem!_pos spOuts 0 h0Lt]; simp [spOuts]
                simpa [h1, hSp0] using hres
              · intro hge2
                have hne1 : (szList.toArray.size == 1) = false := beq_false_of_ne (by omega)
                simpa using hBase false hne1
            refine ⟨hDSzEq.trans hSpecSz.symm, hNodesExists, ?_, ?_⟩
            · intro hge2
              have hszGe2 : szList.toArray.size ≥ 2 := by simpa [hszLen] using hge2
              refine ⟨hDecompSplitCommon.2 hszGe2, fun sem _ x env _ _ => ?_⟩
              unfold evalGraphOutputs evalGraph
              have hEvEq : evalNodes sem env decompNodes.toList =
                  evalNodes sem env specNodes.toList :=
                evalNodes_congr_ignore_name sem decompNodes.toList specNodes.toList env
                  (by simp only [Array.length_toList, hDSzEq, hSpecSz])
                  fun i hi => by
                    have hiSz : i < szList.toArray.size := by
                      simp only [Array.length_toList, hDSzEq] at hi; exact hi
                    exact hMatchEach i hiSz
              simp only [specNodes, mkWave5SplitSliceGraph, inTy] at hEvEq ⊢
              rw [hEvEq]
              rfl
            · intro heq1
              have hszEq1 : szList.toArray.size = 1 := by simpa [hszLen] using heq1
              exact hDecompSplitCommon.1 hszEq1


-- ============================================================================
-- 7. Shared Multi-Step CoreIR Chain & Broadcast/Tile Helpers (Specs 7 & 8)
-- ============================================================================

private theorem parsePositiveDimsAux_invariants (ctx : String) :
    ∀ (raw : List Int) (out : List Nat),
      parsePositiveDimsAux ctx raw = .ok out →
      out.length = raw.length ∧
      (∀ d ∈ out, d > 0) ∧
      ∀ k (hk : k < raw.length) (hko : k < out.length), out[k]'hko = raw[k].toNat := by
  intro raw
  induction raw with
  | nil =>
    intro out h; cases h; exact ⟨rfl, (fun _ hm => by cases hm), fun _ hk _ => by cases hk⟩
  | cons d rest ih =>
    intro out h
    unfold parsePositiveDimsAux at h
    dsimp only at h
    split at h
    · cases h
    · rename_i hle
      cases hrec : parsePositiveDimsAux ctx rest with
      | error _ => simp only [hrec, Bind.bind, Except.bind] at h; cases h
      | ok tail =>
        simp only [hrec, Bind.bind, Except.bind, pure, Pure.pure, Except.pure, Except.ok.injEq] at h
        subst h
        have hih := ih tail hrec
        refine ⟨by simp [hih.1], fun x hx => ?_, fun k hk hko => ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact hih.2.1 x hx'
        · cases k with
          | zero => rfl
          | succ k => exact hih.2.2 k (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ hko)

private theorem broadcastShapesListAux_invariants (a b : Array Nat) (outR : Nat) :
    ∀ (rem i : Nat) (out : List Nat),
      broadcastShapesListAux a b outR rem i = .ok out →
      out.length = rem ∧
      ∀ k (_hk : k < rem) (hko : k < out.length),
        let idx := i + k
        let da := if idx + a.size >= outR then a.getD (idx + a.size - outR) 1 else 1
        let db := if idx + b.size >= outR then b.getD (idx + b.size - outR) 1 else 1
        (da = db ∨ da = 1 ∨ db = 1) ∧ out[k]'hko = max da db := by
  intro rem
  induction rem with
  | zero =>
    intro i out h; cases h; exact ⟨rfl, fun _ hk _ => by cases hk⟩
  | succ rem ih =>
    intro i out h
    unfold broadcastShapesListAux at h
    dsimp only at h
    let da := if i + a.size >= outR then a.getD (i + a.size - outR) 1 else 1
    let db := if i + b.size >= outR then b.getD (i + b.size - outR) 1 else 1
    by_cases hbad : (da != db && da != 1 && db != 1) = true
    · simp only [da, db, hbad, ↓reduceIte] at h; cases h
    · simp only [da, db, hbad, Bool.false_eq_true, ↓reduceIte] at h
      cases hrec : broadcastShapesListAux a b outR rem (i + 1) with
      | error _ => simp only [hrec, Bind.bind, Except.bind] at h; cases h
      | ok tail =>
        simp only [hrec, Bind.bind, Except.bind, pure, Pure.pure, Except.pure, Except.ok.injEq] at h
        subst h
        have hih := ih (i + 1) tail hrec
        have hok : da = db ∨ da = 1 ∨ db = 1 := by
          simp only [Bool.and_eq_true, bne_iff_ne] at hbad
          by_cases h1 : da = db
          · exact Or.inl h1
          · by_cases h2 : da = 1
            · exact Or.inr (Or.inl h2)
            · by_cases h3 : db = 1
              · exact Or.inr (Or.inr h3)
              · exact absurd ⟨⟨h1, h2⟩, h3⟩ hbad
        refine ⟨by simp [hih.1], fun k _hk hko => ?_⟩
        cases k with
        | zero => exact ⟨hok, rfl⟩
        | succ k =>
          have h1 := hih.2 k (Nat.lt_of_succ_lt_succ _hk) (Nat.lt_of_succ_lt_succ hko)
          have hidx : i + 1 + k = i + (k + 1) := by omega
          simpa [hidx] using h1

private theorem lowerConcatChainStepsAux_len (dtype : DType) (curRef : Nat) (isFirst : Bool)
    (csteps : List (Nat × Nat × Array Nat)) :
    (lowerConcatChainStepsAux dtype curRef isFirst csteps).length = csteps.length := by
  induction csteps generalizing curRef isFirst with
  | nil => rfl
  | cons s rest ih =>
    rcases s with ⟨ax, rep, nextSh⟩
    simp [lowerConcatChainStepsAux, ih]

private theorem lowerConcatChainStepsAux_refs (dtype : DType) :
    ∀ (csteps : List (Nat × Nat × Array Nat)) (curRef : Nat) (isFirst : Bool)
      (k : Nat) (hk : k < csteps.length),
      ∀ r ∈ ((lowerConcatChainStepsAux dtype curRef isFirst csteps)[k]'(by rw [lowerConcatChainStepsAux_len]; exact hk)).inputRefs.toList,
        r = curRef + k := by
  intro csteps
  induction csteps with
  | nil => intro _ _ _ hk; cases hk
  | cons s rest ih =>
    rcases s with ⟨ax, rep, nextSh⟩
    intro curRef isFirst k hk r hr
    cases k with
    | zero =>
      simp only [lowerConcatChainStepsAux, List.getElem_cons_zero, Array.toList_replicate] at hr
      simpa using List.eq_of_mem_replicate hr
    | succ k =>
      simp only [lowerConcatChainStepsAux, List.getElem_cons_succ] at hr
      have h := ih (curRef + 1) false k (Nat.lt_of_succ_lt_succ hk) r hr
      omega

private theorem lookupAll_replicate {α : Type} (env : Env α) (id : ValueId) (v : TensorVal α)
    (h : env id = some v) :
    ∀ n, lookupAll env (List.replicate n id) = some (List.replicate n v) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, lookupAll, h, ih]

/-- General multi-step evaluation of `lowerConcatChainStepsAux` mapped to `IRNode CoreOp`. -/
private theorem evalNodes_lowerConcatChain {sem : OpSemantics CoreOp UInt16} (hlaw : CoreViewLawful sem)
    (csteps : List (Nat × Nat × Array Nat)) :
    ∀ (base : Nat) (isFirst : Bool) (env : Env UInt16) (t : TensorVal UInt16)
      (curShape : Array Nat) (stepInv : List (Nat × Nat × Array Nat) → Array Nat → Prop),
      env base = some t →
      t.shape = curShape.toList →
      curShape.all (· > 0) = true →
      (∀ ax rep nextSh rest sh,
        stepInv ((ax, rep, nextSh) :: rest) sh →
        ax < sh.size ∧ rep > 0 ∧ nextSh = sh.set! ax (sh.getD ax 0 * rep) ∧ stepInv rest nextSh) →
      stepInv csteps curShape →
      ∃ envF y,
        evalNodes sem env
          (List.ofFn (n := csteps.length) fun k : Fin csteps.length =>
            let st := (lowerConcatChainStepsAux .fp16 base isFirst csteps)[k.val]'(by rw [lowerConcatChainStepsAux_len]; exact k.isLt)
            ({ name := st.nodeName "op", op := st.op, inputs := st.inputRefs, outputs := #[(base + k.val + 1, st.outTy)] } : IRNode CoreOp)) = some envF ∧
        envF (base + csteps.length) = some y ∧
        y.shape.length = curShape.size ∧
        y.shape.all (· > 0) = true ∧
        (csteps = [] → y = t) ∧
        (∀ finalSh,
          (csteps.foldl (fun sh s => sh.set! s.1 (sh.getD s.1 0 * s.2.1)) curShape = finalSh) →
          y.shape = finalSh.toList) ∧
        (∀ coords, ValidCoords y.shape coords →
          let srcCoords := (List.range curShape.size).map fun i =>
            if csteps.any (fun s => s.1 == i) then coords.getD i 0 % curShape.getD i 0
            else coords.getD i 0
          (csteps.map Prod.fst).Nodup →
          tensorAtCoords? y coords = tensorAtCoords? t srcCoords) := by
  induction csteps with
  | nil =>
    intro base isFirst env t curShape _ hEnvBase htSh hPos _ _
    refine ⟨env, t, rfl, by simpa using hEnvBase, by rw [htSh, Array.length_toList],
      list_all_pos_of_forall (htSh ▸ list_all_pos_of_array hPos), fun _ => rfl,
      fun finalSh hf => by simp only [List.foldl_nil] at hf; rw [← hf, htSh], ?_⟩
    dsimp only
    intro coords hvc _
    change tensorAtCoords? t coords = tensorAtCoords? t _
    have heq : ((List.range curShape.size).map fun i =>
        if ([].any fun s : Nat × Nat × Array Nat => s.1 == i) then coords.getD i 0 % curShape.getD i 0
        else coords.getD i 0) = coords := by
      refine List.ext_getElem (by rw [List.length_map, List.length_range, hvc.1, htSh, Array.length_toList]) fun i hi1 hi2 => ?_
      simp only [List.getElem_map, List.getElem_range, List.any_nil, Bool.false_eq_true, ↓reduceIte]
      exact getD_list_of_lt hi2
    rw [heq]
  | cons s rest ih =>
    rcases s with ⟨ax, rep, nextSh⟩
    intro base isFirst env t curShape stepInv hEnvBase htSh hPos hStep hInv
    obtain ⟨haxLt, hrepPos, hnextEq, hInvRest⟩ := hStep ax rep nextSh rest curShape hInv
    have htPos := list_all_pos_of_array hPos
    obtain ⟨y1, heval1, hy1Sh, hy1Coords⟩ :=
      evalConcat_replicate ax rep t hrepPos (by simpa [htSh] using haxLt) (htSh ▸ htPos)
    have hnextShList : nextSh.toList = t.shape.set ax (t.shape[ax]'(by simpa [htSh] using haxLt) * rep) := by
      rw [hnextEq, getD_array_of_lt haxLt]; simp [Array.set!, htSh]
    have hnextPos : nextSh.all (· > 0) = true := by
      apply array_all_pos_of_forall
      rw [hnextShList]
      intro d hd
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
      rw [List.getElem_set]
      split
      · exact Nat.mul_pos ((htSh ▸ htPos) _ (List.getElem_mem (by rw [htSh, Array.length_toList]; exact haxLt))) hrepPos
      · exact (htSh ▸ htPos) _ (List.getElem_mem (by simpa using hj))
    have hNode0 : sem.evalOp (.concat ax) (List.replicate rep t) [{ shape := nextSh, dtype := .fp16 }] = some [y1] := by
      rw [hlaw.concat_law _ _ _ _ rfl, heval1]; rfl
    have hLook0 : lookupAll env (Array.replicate rep base).toList = some (List.replicate rep t) := by
      rw [Array.toList_replicate]; exact lookupAll_replicate env base t hEnvBase rep
    have hRec := ih (base + 1) false (Env.set env (base + 1) y1) y1 nextSh stepInv
      (by simp [Env.set]) (by rw [hy1Sh, ← hnextShList]) hnextPos hStep hInvRest
    obtain ⟨envF, y, hEvalRest, hEnvF, hyLen, hyPos, _, hyFinal, hyCoords⟩ := hRec
    have hListEq : (List.ofFn (n := ((ax, rep, nextSh) :: rest).length) fun k : Fin ((ax, rep, nextSh) :: rest).length =>
        let st := (lowerConcatChainStepsAux .fp16 base isFirst ((ax, rep, nextSh) :: rest))[k.val]'(by rw [lowerConcatChainStepsAux_len]; exact k.isLt)
        ({ name := st.nodeName "op", op := st.op, inputs := st.inputRefs, outputs := #[(base + k.val + 1, st.outTy)] } : IRNode CoreOp)) =
        ({ name := (TypedCoreStep.mk (if isFirst then "" else s!"ax{ax}") (.concat ax) (Array.replicate rep base) { shape := nextSh, dtype := .fp16 }).nodeName "op",
           op := .concat ax, inputs := Array.replicate rep base,
           outputs := #[(base + 1, { shape := nextSh, dtype := .fp16 })] } : IRNode CoreOp) ::
        (List.ofFn (n := rest.length) fun k : Fin rest.length =>
          let st := (lowerConcatChainStepsAux .fp16 (base + 1) false rest)[k.val]'(by rw [lowerConcatChainStepsAux_len]; exact k.isLt)
          ({ name := st.nodeName "op", op := st.op, inputs := st.inputRefs, outputs := #[(base + 1 + k.val + 1, st.outTy)] } : IRNode CoreOp)) := by
      change (List.ofFn (n := rest.length + 1) _) = _
      rw [List.ofFn_succ]
      congr 1
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp only [List.getElem_ofFn, Fin.val_succ, lowerConcatChainStepsAux, List.getElem_cons_succ]
      have hadd : base + (i + 1) + 1 = base + 1 + i + 1 := by omega
      rw [hadd]
    have hEvalAll : evalNodes sem env (List.ofFn (n := ((ax, rep, nextSh) :: rest).length) fun k : Fin ((ax, rep, nextSh) :: rest).length =>
        let st := (lowerConcatChainStepsAux .fp16 base isFirst ((ax, rep, nextSh) :: rest))[k.val]'(by rw [lowerConcatChainStepsAux_len]; exact k.isLt)
        ({ name := st.nodeName "op", op := st.op, inputs := st.inputRefs, outputs := #[(base + k.val + 1, st.outTy)] } : IRNode CoreOp)) = some envF := by
      rw [hListEq, evalNodes_cons_step rfl hLook0 hNode0 (by rw [hy1Sh, ← hnextShList])]
      exact hEvalRest
    have hnextSz : nextSh.size = curShape.size := by rw [hnextEq]; simp
    refine ⟨envF, y, hEvalAll, by simpa [Nat.add_assoc, Nat.add_comm 1] using hEnvF,
      by rw [hyLen, hnextSz], hyPos, (fun h => by cases h), ?_, ?_⟩
    · intro finalSh hf
      apply hyFinal
      simp only [List.foldl_cons] at hf
      rw [← hnextEq] at hf
      exact hf
    · dsimp only
      intro coords hvc hnodup
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rcases hnodup with ⟨haxNotRest, hndRest⟩
      have hmid := hyCoords coords hvc hndRest
      -- Show midCoords is ValidCoords y1.shape
      let midCoords := (List.range nextSh.size).map fun i =>
        if rest.any (fun s => s.1 == i) then coords.getD i 0 % nextSh.getD i 0
        else coords.getD i 0
      have hMidValid : ValidCoords y1.shape midCoords := by
        rw [hy1Sh, ← hnextShList]
        refine ⟨by simp [midCoords], fun i hi => ?_⟩
        have hiN : i < nextSh.size := by simpa using hi
        rw [getD_list_of_lt (by simp [midCoords, hiN]), List.getElem_map, List.getElem_range,
          getD_list_of_lt hi]
        by_cases hany : rest.any (fun s => s.1 == i)
        · simp only [hany, ↓reduceIte, getD_array_of_lt hiN]
          exact Nat.mod_lt _ (list_all_pos_of_array hnextPos _ (List.getElem_mem hi))
        · simp only [hany, Bool.false_eq_true, ↓reduceIte]
          -- Since i is not in rest, y.shape[i] = nextSh[i]!
          have hRestUnch : ∀ (l : List (Nat × Nat × Array Nat)) (sh : Array Nat),
              (∀ p ∈ l, p.1 ≠ i) →
              (l.foldl (fun a s => a.set! s.1 (a.getD s.1 0 * s.2.1)) sh).getD i 0 = sh.getD i 0 := by
            intro l
            induction l with
            | nil => intro _ _; rfl
            | cons p ps ihp =>
              intro sh hne
              simp only [List.foldl_cons]
              rw [ihp _ (fun q hq => hne q (List.mem_cons_of_mem p hq))]
              have hpne : p.1 ≠ i := hne p (List.mem_cons_self ..)
              by_cases hlt : p.1 < sh.size
              · by_cases hiS : i < sh.size
                · rw [getD_array_of_lt (by simp [hiS]), getD_array_of_lt hiS]
                  simp only [Array.set!, Array.setIfInBounds, hlt, ↓reduceDIte]
                  rw [Array.getElem_set]; simp [hpne]
                · rw [Array.getD, Array.getD]; simp [hiS]
              · simp [Array.set!, Array.setIfInBounds, hlt]
          have hNotInRest : ∀ p ∈ rest, p.1 ≠ i := by
            intro p hp heq
            have : rest.any (fun s => s.1 == i) = true := List.any_eq_true.mpr ⟨p, hp, beq_iff_eq.mpr heq⟩
            exact absurd this hany
          have hyShI := hyFinal _ rfl
          have hci := hvc.2 i (by rw [hyLen]; exact hiN)
          rw [getD_list_of_lt (l := y.shape) (by rw [hyLen]; exact hiN)] at hci
          have hfinalGet := hRestUnch rest nextSh hNotInRest
          have hltF : i < (rest.foldl (fun a s => a.set! s.1 (a.getD s.1 0 * s.2.1)) nextSh).size := by
            have := congrArg List.length hyShI; simp only [Array.length_toList, hyLen] at this; omega
          rw [getD_array_of_lt hltF, getD_array_of_lt hiN] at hfinalGet
          have hyShAt : y.shape[i]'(by rw [hyLen]; exact hiN) = nextSh[i]'hiN := by
            rw [← hfinalGet]
            exact List.getElem_of_eq hyShI (i := i) (by rw [hyLen]; exact hiN)
          rw [hyShAt] at hci; exact hci
      rw [hmid, hy1Coords midCoords hMidValid]
      congr 1
      refine List.ext_getElem (by simp [htSh]) fun i hi1 hi2 => ?_
      have hiC : i < curShape.size := by simpa using hi2
      have hiN : i < nextSh.size := hnextSz ▸ hiC
      simp only [List.getElem_map, List.getElem_range]
      by_cases heq : i = ax
      · subst heq
        have hNotAny : rest.any (fun s => s.1 == i) = false := by
          rw [Bool.eq_false_iff]; intro h
          obtain ⟨p, hp, hpeq⟩ := List.any_eq_true.mp h
          exact haxNotRest (List.mem_map.mpr ⟨p, hp, beq_iff_eq.mp hpeq⟩)
        have hmidAt : midCoords.getD i 0 = coords.getD i 0 := by
          rw [getD_list_of_lt (by simp [midCoords, hiN])]
          simp [midCoords, hNotAny]
        simp only [beq_self_eq_true, ↓reduceIte, List.any_cons, Bool.true_or, hmidAt, htSh,
          getD_array_of_lt hiC]
        rfl
      · have hne : (i == ax) = false := beq_false_of_ne heq
        have hne' : (ax == i) = false := beq_false_of_ne (Ne.symm heq)
        have hnextI : nextSh.getD i 0 = curShape.getD i 0 := by
          rw [getD_array_of_lt hiN, getD_array_of_lt hiC]
          simp only [hnextEq, Array.set!, Array.setIfInBounds, haxLt, ↓reduceDIte]
          rw [Array.getElem_set]; simp [Ne.symm heq]
        have hmidAt : midCoords.getD i 0 =
            if rest.any (fun s => s.1 == i) then coords.getD i 0 % curShape.getD i 0 else coords.getD i 0 := by
          rw [getD_list_of_lt (by simp [midCoords, hiN])]
          simp only [midCoords, List.getElem_map, List.getElem_range, hnextI]
        simp only [hne, hne', Bool.false_eq_true, Bool.false_or, ↓reduceIte, List.any_cons, hmidAt]

-- ============================================================================
-- 8. Frozen Spec 7: Expand (`S_wave5_expand_sound`)
-- ============================================================================

private theorem buildExpandConcatStepsAux_invariants (outShape : Array Nat) :
    ∀ (rem ax : Nat) (curShape : Array Nat) (steps : List (Nat × Nat × Array Nat)),
      ax + rem = outShape.size →
      curShape.size = outShape.size →
      outShape.all (· > 0) = true →
      (∀ j, j < ax → curShape.getD j 0 = outShape.getD j 0) →
      (∀ j, ax ≤ j → j < outShape.size → curShape.getD j 0 = outShape.getD j 0 ∨ curShape.getD j 0 = 1) →
      buildExpandConcatStepsAux outShape rem ax curShape = .ok steps →
      (∀ s ∈ steps, ax ≤ s.1 ∧ s.1 < outShape.size ∧ s.2.1 > 0 ∧ curShape.getD s.1 0 = 1) ∧
      (steps.map Prod.fst).Nodup ∧
      (∀ j, ax ≤ j → j < outShape.size →
        (steps.any (fun s => s.1 == j) = true → curShape.getD j 0 = 1) ∧
        (steps.any (fun s => s.1 == j) = false → curShape.getD j 0 = outShape.getD j 0)) ∧
      (steps.foldl (fun sh s => sh.set! s.1 (sh.getD s.1 0 * s.2.1)) curShape = outShape) ∧
      (∀ ax' rep' nextSh' rest' sh',
        ∀ k, steps.drop k = (ax', rep', nextSh') :: rest' →
        sh' = (steps.take k).foldl (fun a s => a.set! s.1 (a.getD s.1 0 * s.2.1)) curShape →
        ax' < sh'.size ∧ rep' > 0 ∧ nextSh' = sh'.set! ax' (sh'.getD ax' 0 * rep')) := by
  intro rem
  induction rem with
  | zero =>
    intro ax curShape steps hsum hsz houtPos hlt hge h
    cases h
    have hcurEq : curShape = outShape := by
      apply Array.ext (by omega)
      intro j hj1 hj2
      have h1 := hlt j (by omega)
      simpa [getD_array_of_lt hj1, getD_array_of_lt hj2] using h1
    refine ⟨(fun _ hm => by cases hm), List.nodup_nil,
      (fun j hj1 hj2 => by omega), hcurEq, fun _ _ _ _ _ k hk => by simp at hk⟩
  | succ rem ih =>
    intro ax curShape steps hsum hsz houtPos hlt hge h
    unfold buildExpandConcatStepsAux at h
    dsimp only at h
    have haxLt : ax < outShape.size := by omega
    have haxC : ax < curShape.size := by omega
    have houtAxPos : outShape.getD ax 0 > 0 := by
      rw [getD_array_of_lt haxLt]
      exact list_all_pos_of_array houtPos _ (List.getElem_mem (by simpa using haxLt))
    by_cases heq : curShape.getD ax 0 == outShape.getD ax 0
    · simp only [heq, ↓reduceIte] at h
      have heq' : curShape.getD ax 0 = outShape.getD ax 0 := beq_iff_eq.mp heq
      have hih := ih (ax + 1) curShape steps (by omega) hsz houtPos
        (fun j hj => if hj' : j = ax then hj' ▸ heq' else hlt j (by omega))
        (fun j hj1 hj2 => hge j (by omega) hj2) h
      refine ⟨fun s hs => ⟨by have := (hih.1 s hs).1; omega, (hih.1 s hs).2⟩, hih.2.1, fun j hj1 hj2 => ?_, hih.2.2.2.1, hih.2.2.2.2⟩
      by_cases hjax : j = ax
      · subst hjax
        have hnot : steps.any (fun s => s.1 == j) = false := by
          rw [Bool.eq_false_iff]; intro ha
          obtain ⟨s, hs, hseq⟩ := List.any_eq_true.mp ha
          have := (hih.1 s hs).1; have := beq_iff_eq.mp hseq; omega
        exact ⟨fun h => absurd h (by simp [hnot]), fun _ => heq'⟩
      · exact hih.2.2.1 j (by omega) hj2
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hne1 : curShape.getD ax 0 != 1
      · simp only [hne1, ↓reduceIte] at h; cases h
      · simp only [hne1, Bool.false_eq_true, ↓reduceIte] at h
        have hcur1 : curShape.getD ax 0 = 1 := by simpa [bne] using hne1
        cases hrec : buildExpandConcatStepsAux outShape rem (ax + 1) (curShape.set! ax (outShape.getD ax 0)) with
        | error _ => simp only [hrec, Bind.bind, Except.bind] at h; cases h
        | ok tail =>
          simp only [hrec, Bind.bind, Except.bind, pure, Pure.pure, Except.pure, Except.ok.injEq] at h
          subst h
          let nextSh := curShape.set! ax (outShape.getD ax 0)
          have hnextSz : nextSh.size = outShape.size := by simp [nextSh, hsz]
          have hnextGet : ∀ j, j < outShape.size → nextSh.getD j 0 = if j == ax then outShape.getD ax 0 else curShape.getD j 0 := by
            intro j hj
            rw [getD_array_of_lt (by omega), getD_array_of_lt (by omega)]
            simp only [nextSh, Array.set!, Array.setIfInBounds, haxC, ↓reduceDIte]
            rw [Array.getElem_set]
            by_cases hja : j = ax
            · subst hja; simp [getD_array_of_lt haxLt]
            · simp [Ne.symm hja, beq_false_of_ne hja, getD_array_of_lt (by omega : j < curShape.size)]
          have hih := ih (ax + 1) nextSh tail (by omega) hnextSz houtPos
            (fun j hj => by
              rw [hnextGet j (by omega)]
              by_cases hja : j = ax
              · subst hja; simp
              · simp [beq_false_of_ne hja, hlt j (by omega)])
            (fun j hj1 hj2 => by
              rw [hnextGet j hj2, beq_false_of_ne (by omega)]
              exact hge j (by omega) hj2) hrec
          have hstepNext : curShape.set! ax (curShape.getD ax 0 * outShape.getD ax 0) = nextSh := by
            simp [nextSh, hcur1]
          refine ⟨fun s hs => ?_, ?_, fun j hj1 hj2 => ?_, ?_, ?_⟩
          · rcases List.mem_cons.mp hs with rfl | hs'
            · exact ⟨Nat.le_refl _, haxLt, houtAxPos, hcur1⟩
            · have h1 := hih.1 s hs'
              have hne : s.1 ≠ ax := by omega
              have hns := hnextGet s.1 h1.2.1
              simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] at hns
              exact ⟨by omega, h1.2.1, h1.2.2.1, hns ▸ h1.2.2.2⟩
          · simp only [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, hih.2.1⟩
            obtain ⟨s, hs, hseq⟩ := List.mem_map.mp hm
            have := (hih.1 s hs).1; omega
          · by_cases hja : j = ax
            · subst hja
              exact ⟨fun _ => hcur1, fun h => by simp at h⟩
            · have hne : (ax == j) = false := beq_false_of_ne (Ne.symm hja)
              have h1 := hih.2.2.1 j (by omega) hj2
              have hns := hnextGet j hj2
              rw [beq_false_of_ne (by omega)] at hns
              simpa [List.any_cons, hne, hns] using h1
          · simp only [List.foldl_cons, hstepNext]; exact hih.2.2.2.1
          · intro ax' rep' nextSh' rest' sh' k hk hsh'
            cases k with
            | zero =>
              simp only [List.drop_zero, List.cons.injEq] at hk
              rcases hk with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
              simp only [List.take_zero, List.foldl_nil] at hsh'
              subst hsh'
              exact ⟨haxC, houtAxPos, hstepNext.symm⟩
            | succ k =>
              simp only [List.drop_succ_cons] at hk
              simp only [List.take_succ_cons, List.foldl_cons, hstepNext] at hsh'
              exact hih.2.2.2.2 ax' rep' nextSh' rest' sh' k hk hsh'

private theorem flatIndex_prepend_ones (k : Nat) (s cs : List Nat) :
    flatIndex (List.replicate k 1 ++ s) (List.replicate k 0 ++ cs) = flatIndex s cs := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, flatIndex, Nat.zero_mul, Nat.zero_add, ih]

theorem wave5_expand_sound : Vane.Spec.S_wave5_expand_sound := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  intro inShape rawTarget plan hInPos hPlan
  unfold planExpandOp at hPlan
  dsimp only at hPlan
  cases hp : parsePositiveDimsAux "Expand target shape" rawTarget.toList with
  | error _ => simp only [hp, Bind.bind, Except.bind] at hPlan; cases hPlan
  | ok targetList =>
    simp only [hp, Bind.bind, Except.bind] at hPlan
    have hT := parsePositiveDimsAux_invariants "Expand target shape" rawTarget.toList targetList hp
    unfold broadcastShapesWave5 at hPlan
    dsimp only at hPlan
    let outR := max inShape.size targetList.toArray.size
    cases hb : broadcastShapesListAux inShape targetList.toArray outR outR 0 with
    | error _ =>
      have hb' : broadcastShapesListAux inShape targetList.toArray
          (max inShape.size targetList.toArray.size) (max inShape.size targetList.toArray.size) 0 = Except.error _ := hb
      rw [hb'] at hPlan; cases hPlan
    | ok outList =>
      have hb' : broadcastShapesListAux inShape targetList.toArray
          (max inShape.size targetList.toArray.size) (max inShape.size targetList.toArray.size) 0 = Except.ok outList := hb
      rw [hb'] at hPlan
      simp only [Bind.bind, Except.bind, pure, Pure.pure, Except.pure] at hPlan
      have hB := broadcastShapesListAux_invariants inShape targetList.toArray outR outR 0 outList hb
      let outShape := outList.toArray
      have houtSz : outShape.size = max inShape.size rawTarget.size := by
        simp [outShape, hB.1, outR, hT.1]
      have houtRule : ∀ i (hi : i < outShape.size),
          let da := if i + inShape.size >= outShape.size then inShape.getD (i + inShape.size - outShape.size) 1 else 1
          let db := if i + rawTarget.size >= outShape.size then (rawTarget.getD (i + rawTarget.size - outShape.size) 1).toNat else 1
          (da = db ∨ da = 1 ∨ db = 1) ∧ outShape[i] = max da db := by
        intro i hi
        have hiR : i < outR := by simpa [outShape, hB.1] using hi
        have hbi := hB.2 i hiR (by simpa [outShape] using hi)
        simp only [Nat.zero_add] at hbi
        have hszT : targetList.toArray.size = rawTarget.size := by simp [hT.1]
        have houtREq : outR = outShape.size := by simp [outShape, hB.1]
        have hdbEq : (if i + targetList.toArray.size >= outR then targetList.toArray.getD (i + targetList.toArray.size - outR) 1 else 1) =
            (if i + rawTarget.size >= outShape.size then (rawTarget.getD (i + rawTarget.size - outShape.size) 1).toNat else 1) := by
          rw [hszT, houtREq]
          by_cases hge : i + rawTarget.size ≥ outShape.size
          · simp only [hge, ↓reduceIte]
            have hlt : i + rawTarget.size - outShape.size < rawTarget.size := by omega
            rw [getD_array_of_lt (by simpa [hT.1] using hlt), getD_array_of_lt hlt]
            exact hT.2.2 (i + rawTarget.size - outShape.size) (by simpa using hlt) (by simpa [hT.1] using hlt)
          · simp [hge]
        dsimp only
        rw [← hdbEq, ← houtREq]
        exact hbi
      have houtPos : outShape.all (· > 0) = true := by
        apply array_all_pos_of_forall
        intro d hd
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
        have hiA : i < outShape.size := by simpa using hi
        have hr := houtRule i hiA
        have hdaPos : (if i + inShape.size >= outShape.size then inShape.getD (i + inShape.size - outShape.size) 1 else 1) > 0 := by
          split
          · next hge =>
            have hlt : i + inShape.size - outShape.size < inShape.size := by omega
            rw [getD_array_of_lt hlt]
            exact list_all_pos_of_array hInPos _ (List.getElem_mem (by simpa using hlt))
          · exact Nat.zero_lt_one
        have : outShape.toList[i] = outShape[i] := rfl
        rw [this, hr.2]; omega
      by_cases hrk : (outList.toArray.size != 2 && outList.toArray.size != 3 && outList.toArray.size != 4) = true
      · simp only [hrk, ↓reduceIte] at hPlan; cases hPlan
      · simp only [hrk, Bool.false_eq_true, ↓reduceIte] at hPlan
        by_cases hbat : ((outList.toArray.size == 2 || outList.toArray.size == 4) && outList.toArray[0]! != 1) = true
        · simp only [hbat, ↓reduceIte] at hPlan; cases hPlan
        · simp only [hbat, Bool.false_eq_true, ↓reduceIte] at hPlan
          by_cases heq : outList.toArray == inShape
          · simp only [heq, ↓reduceIte, Except.ok.injEq] at hPlan
            subst hPlan
            have hEqIn : outList.toArray = inShape := beq_iff_eq.mp heq
            have hEqInL : outList = inShape.toList := by simpa using congrArg Array.toList hEqIn
            refine ⟨houtPos, houtSz, houtRule, fun _ hk => by simp [lowerExpandSteps] at hk, ?_⟩
            intro sem _ target x env hxSh hEnv0
            refine ⟨x, ?_, by dsimp only; rw [hxSh, ← hEqInL], ?_⟩
            · simp [lowerExpandSteps, evalGraphOutputs, evalGraph, mkWave5CoreGraph,
                inputShapesMatch, hEnv0, hxSh, evalNodes, lookupAll]
            · intro outCoords hvc
              dsimp only at hvc
              have hsrc : broadcastSrcCoords inShape.toList outCoords = outCoords := by
                refine List.ext_getElem (by simp [broadcastSrcCoords, hvc.1, hEqInL]) fun i hi1 hi2 => ?_
                have hiIn : i < inShape.size := by simpa [broadcastSrcCoords] using hi1
                have hoff : outCoords.length - inShape.toList.length = 0 := by rw [hvc.1, List.toList_toArray, hEqInL]; simp
                simp only [broadcastSrcCoords, List.getElem_map, List.getElem_range, hoff, Nat.zero_add]
                by_cases hd1 : inShape.toList.getD i 0 == 1
                · simp only [hd1, ↓reduceIte]
                  have h1 := hvc.2 i (by simpa [hEqInL] using hiIn)
                  have hd1' : inShape.toList.getD i 0 = 1 := beq_iff_eq.mp hd1
                  rw [hEqInL, hd1'] at h1
                  rw [getD_list_of_lt hi2] at h1; omega
                · simp only [hd1, Bool.false_eq_true, ↓reduceIte, getD_list_of_lt hi2]
              rw [hsrc]
          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hPlan
            have hInLeOut : inShape.size ≤ outShape.size := by rw [houtSz]; exact Nat.le_max_left _ _
            let startShape := if inShape.size < outShape.size then Array.replicate (outShape.size - inShape.size) 1 ++ inShape else inShape
            have hSnd : (if inShape.size < outList.toArray.size then
                (some (Array.replicate (outList.toArray.size - inShape.size) 1 ++ inShape),
                  Array.replicate (outList.toArray.size - inShape.size) 1 ++ inShape)
                else (none, inShape)).snd = startShape := by dsimp only [startShape, outShape]; split <;> rfl
            have hFst : (if inShape.size < outList.toArray.size then
                (some (Array.replicate (outList.toArray.size - inShape.size) 1 ++ inShape),
                  Array.replicate (outList.toArray.size - inShape.size) 1 ++ inShape)
                else (none, inShape)).fst =
                if inShape.size < outShape.size then some (Array.replicate (outShape.size - inShape.size) 1 ++ inShape) else none := by
              dsimp only [outShape]; split <;> rfl
            rw [hSnd] at hPlan
            cases hbc : buildExpandConcatStepsAux outShape outShape.size 0 startShape with
            | error _ =>
              have hbc' : buildExpandConcatStepsAux outList.toArray outList.toArray.size 0 startShape = Except.error _ := hbc
              rw [hbc'] at hPlan; cases hPlan
            | ok stepsList =>
              have hbc' : buildExpandConcatStepsAux outList.toArray outList.toArray.size 0 startShape = Except.ok stepsList := hbc
              rw [hbc'] at hPlan
              simp only [hFst, Except.ok.injEq] at hPlan
              subst hPlan
              have hStartSz : startShape.size = outShape.size := by
                by_cases hlt : inShape.size < outShape.size
                · simp [startShape, hlt]; omega
                · simp [startShape, hlt]; omega
              have hStartPos : startShape.all (· > 0) = true := by
                by_cases hlt : inShape.size < outShape.size
                · apply array_all_pos_of_forall; intro d hd
                  simp only [startShape, hlt, ↓reduceIte, Array.toList_append, Array.toList_replicate, List.mem_append] at hd
                  rcases hd with h1 | h2
                  · rw [List.eq_of_mem_replicate h1]; exact Nat.zero_lt_one
                  · exact list_all_pos_of_array hInPos d h2
                · simpa [startShape, hlt] using hInPos
              have hStartGet : ∀ j, j < outShape.size →
                  startShape.getD j 0 = if j + inShape.size >= outShape.size then inShape.getD (j + inShape.size - outShape.size) 1 else 1 := by
                intro j hj
                by_cases hlt : inShape.size < outShape.size
                · simp only [startShape, hlt, ↓reduceIte]
                  rw [getD_array_of_lt (by simp; omega)]
                  by_cases hj' : j < outShape.size - inShape.size
                  · have hge : ¬ (j + inShape.size ≥ outShape.size) := by omega
                    simp [hge, Array.getElem_append_left (by simp [hj'] : j < (Array.replicate (outShape.size - inShape.size) 1).size)]
                  · have hge : j + inShape.size ≥ outShape.size := by omega
                    simp only [hge, ↓reduceIte]
                    rw [Array.getElem_append_right (by simp; omega), getD_array_of_lt (by omega)]
                    simp; congr 1; omega
                · have heqSz : inShape.size = outShape.size := by omega
                  simp only [startShape, hlt, ↓reduceIte]
                  have hge : j + inShape.size ≥ outShape.size := by omega
                  have hsub : j + inShape.size - outShape.size = j := by omega
                  simp only [hge, ↓reduceIte, hsub]
                  rw [getD_array_of_lt (by omega), getD_array_of_lt (by omega)]
              have hStartCompat : ∀ j, 0 ≤ j → j < outShape.size →
                  startShape.getD j 0 = outShape.getD j 0 ∨ startShape.getD j 0 = 1 := by
                intro j _ hj
                have hr := houtRule j hj
                rw [hStartGet j hj, getD_array_of_lt hj, hr.2]
                rcases hr.1 with h1 | h2 | h3
                · left; omega
                · right; exact h2
                · left
                  have hdaPos : (if j + inShape.size ≥ outShape.size then inShape.getD (j + inShape.size - outShape.size) 1 else 1) ≥ 1 := by
                    split
                    · next hge =>
                      have hlt' : j + inShape.size - outShape.size < inShape.size := by omega
                      rw [getD_array_of_lt hlt']
                      exact list_all_pos_of_array hInPos _ (List.getElem_mem (by simpa using hlt'))
                    · exact Nat.le_refl 1
                  omega
              have hBI := buildExpandConcatStepsAux_invariants outShape outShape.size 0 startShape stepsList
                (by omega) hStartSz houtPos (fun _ hj => by cases hj) hStartCompat hbc
              -- Prove Wave5StepsScoped (lowerExpandSteps .fp16 plan)
              have hScoped : Wave5StepsScoped (lowerExpandSteps .fp16
                  { outShape := outShape, isElided := false,
                    liftShape? := if inShape.size < outShape.size then some (Array.replicate (outShape.size - inShape.size) 1 ++ inShape) else none,
                    concatSteps := stepsList.toArray }) := by
                intro k hk r hr
                unfold lowerExpandSteps at hk hr
                simp only [Bool.false_eq_true, ↓reduceIte] at hk hr
                by_cases hlt : inShape.size < outShape.size
                · simp only [hlt, ↓reduceIte] at hk hr
                  cases k with
                  | zero =>
                    simp only [List.getElem_toArray, List.getElem_cons_zero, List.toList_toArray,
                      List.mem_singleton] at hr
                    omega
                  | succ k =>
                    have hk' : k < stepsList.length := by
                      simp [lowerConcatChainStepsAux_len] at hk; omega
                    simp only [List.getElem_toArray, List.getElem_cons_succ] at hr
                    have hreq := lowerConcatChainStepsAux_refs .fp16 stepsList 1 true k hk' r hr
                    omega
                · simp only [hlt, ↓reduceIte] at hk hr
                  have hk' : k < stepsList.length := by
                    simpa [lowerConcatChainStepsAux_len] using hk
                  have hreq := lowerConcatChainStepsAux_refs .fp16 stepsList 0 true k hk' r hr
                  omega
              refine ⟨houtPos, houtSz, houtRule, hScoped, ?_⟩
              intro sem hlaw target x env hxSh hEnv0
              -- Build stepInv for evalNodes_lowerConcatChain
              let stepInv : List (Nat × Nat × Array Nat) → Array Nat → Prop :=
                fun remL sh => ∃ k, stepsList.drop k = remL ∧
                  sh = (stepsList.take k).foldl (fun a s => a.set! s.1 (a.getD s.1 0 * s.2.1)) startShape
              have hStepOk : ∀ ax rep nextSh rest sh,
                  stepInv ((ax, rep, nextSh) :: rest) sh →
                  ax < sh.size ∧ rep > 0 ∧ nextSh = sh.set! ax (sh.getD ax 0 * rep) ∧ stepInv rest nextSh := by
                intro ax rep nextSh rest sh ⟨k, hdrop, hshEq⟩
                have h1 := hBI.2.2.2.2 ax rep nextSh rest sh k hdrop hshEq
                have hkLt : k < stepsList.length := by
                  apply Classical.byContradiction; intro hc
                  have : stepsList.drop k = [] := List.drop_of_length_le (Nat.le_of_not_lt hc)
                  rw [this] at hdrop; cases hdrop
                have hcons : stepsList.drop k = stepsList[k] :: stepsList.drop (k + 1) :=
                  List.drop_eq_getElem_cons hkLt
                rw [hcons] at hdrop
                injection hdrop with hhd htl
                refine ⟨h1.1, h1.2.1, h1.2.2, k + 1, htl, ?_⟩
                rw [List.take_succ_eq_append_getElem hkLt, List.foldl_append, List.foldl_cons, List.foldl_nil,
                  ← hshEq, hhd, h1.2.2]
              have hInv0 : stepInv stepsList startShape := ⟨0, rfl, rfl⟩
              -- Common coordinate post-processing given start tensor tStart
              have hFinish : ∀ (base : Nat) (envStart : Env UInt16) (tStart : TensorVal UInt16),
                  envStart base = some tStart →
                  tStart.shape = startShape.toList →
                  (∀ coords, ValidCoords startShape.toList coords →
                    tensorAtCoords? tStart coords = tensorAtCoords? x (coords.drop (outShape.size - inShape.size))) →
                  ∃ envF y,
                    evalNodes sem envStart
                      (List.ofFn (n := stepsList.length) fun k : Fin stepsList.length =>
                        let st := (lowerConcatChainStepsAux .fp16 base true stepsList)[k.val]'(by rw [lowerConcatChainStepsAux_len]; exact k.isLt)
                        { name := st.nodeName "op", op := st.op, inputs := st.inputRefs, outputs := #[(base + k.val + 1, st.outTy)] }) = some envF ∧
                    envF (base + stepsList.length) = some y ∧
                    y.shape = outShape.toList ∧
                    ∀ outCoords, ValidCoords outShape.toList outCoords →
                      tensorAtCoords? y outCoords = tensorAtCoords? x (broadcastSrcCoords inShape.toList outCoords) := by
                intro base envStart tStart hEnvS htS hAtS
                obtain ⟨envF, y, hEv, hEF, _, _, _, hFinal, hCoords⟩ :=
                  evalNodes_lowerConcatChain hlaw stepsList base true envStart tStart startShape stepInv
                    hEnvS htS hStartPos hStepOk hInv0
                have hySh : y.shape = outShape.toList := hFinal outShape hBI.2.2.2.1
                refine ⟨envF, y, hEv, hEF, hySh, fun outCoords hvc => ?_⟩
                have hc := hCoords outCoords (hySh ▸ hvc) hBI.2.1
                let midC := (List.range startShape.size).map fun i =>
                  if stepsList.any (fun s => s.1 == i) then outCoords.getD i 0 % startShape.getD i 0
                  else outCoords.getD i 0
                have hMidValid : ValidCoords startShape.toList midC := by
                  refine ⟨by simp [midC], fun i hi => ?_⟩
                  have hiOut : i < outShape.size := by simpa [hStartSz] using hi
                  have hiS : i < startShape.size := by simpa using hi
                  rw [getD_list_of_lt (by simp [midC, hStartSz, hiOut]), List.getElem_map, List.getElem_range,
                    getD_list_of_lt hi]
                  have hStartEl : startShape.toList[i] = startShape[i]'hiS := rfl
                  rw [hStartEl]
                  by_cases hany : stepsList.any (fun s => s.1 == i)
                  · simp only [hany, ↓reduceIte]
                    have h1 := (hBI.2.2.1 i (Nat.zero_le _) hiOut).1 hany
                    rw [h1]
                    rw [getD_array_of_lt hiS] at h1
                    rw [h1]; exact Nat.mod_lt _ Nat.zero_lt_one
                  · simp only [hany, Bool.false_eq_true, ↓reduceIte]
                    have h1 := (hBI.2.2.1 i (Nat.zero_le _) hiOut).2 (Bool.eq_false_iff.mpr hany)
                    rw [getD_array_of_lt hiS, getD_array_of_lt hiOut] at h1
                    rw [h1]
                    have h2 := hvc.2 i (by simpa using hiOut)
                    rw [getD_list_of_lt (l := outShape.toList) (by simpa using hiOut)] at h2
                    exact h2
                rw [hc, hAtS midC hMidValid]
                congr 1
                refine List.ext_getElem (by simp [midC, hStartSz, broadcastSrcCoords]; omega) fun j hj1 hj2 => ?_
                have hjIn : j < inShape.size := by simpa [broadcastSrcCoords] using hj2
                have hoff : outCoords.length - inShape.toList.length = outShape.size - inShape.size := by
                  rw [hvc.1]; simp
                have hiOut : outShape.size - inShape.size + j < outShape.size := by omega
                simp only [List.getElem_drop, midC, List.getElem_map, List.getElem_range,
                  broadcastSrcCoords, hoff]
                have hst := hStartGet (outShape.size - inShape.size + j) hiOut
                have hge : outShape.size - inShape.size + j + inShape.size ≥ outShape.size := by omega
                have hsub : outShape.size - inShape.size + j + inShape.size - outShape.size = j := by omega
                simp only [hge, ↓reduceIte, hsub] at hst
                have hinGet : inShape.toList.getD j 0 = inShape.getD j 1 := by
                  rw [getD_list_of_lt (by simpa using hjIn), getD_array_of_lt hjIn]; rfl
                by_cases hd1 : inShape.toList.getD j 0 == 1
                · have hd1' : inShape.toList.getD j 0 = 1 := beq_iff_eq.mp hd1
                  have hst1 : startShape.getD (outShape.size - inShape.size + j) 0 = 1 := by rw [hst, ← hinGet, hd1']
                  simp only [hd1, ↓reduceIte]
                  by_cases hany : stepsList.any (fun s => s.1 == outShape.size - inShape.size + j)
                  · simp [hany, hst1, Nat.mod_one]
                  · simp only [hany, Bool.false_eq_true, ↓reduceIte]
                    have h2 := (hBI.2.2.1 _ (Nat.zero_le _) hiOut).2 (Bool.eq_false_iff.mpr hany)
                    rw [hst1] at h2
                    have h3 := hvc.2 (outShape.size - inShape.size + j) (by simpa using hiOut)
                    rw [getD_list_of_lt (l := outShape.toList) (by simpa using hiOut)] at h3
                    have hOutEl : outShape.toList[outShape.size - inShape.size + j]'(by simpa using hiOut) =
                        outShape[outShape.size - inShape.size + j]'hiOut := rfl
                    rw [hOutEl, ← getD_array_of_lt hiOut, ← h2] at h3
                    omega
                · have hne1 : startShape.getD (outShape.size - inShape.size + j) 0 ≠ 1 := by
                    rw [hst, ← hinGet]; exact fun h => hd1 (beq_iff_eq.mpr h)
                  have hnotAny : stepsList.any (fun s => s.1 == outShape.size - inShape.size + j) = false := by
                    rw [Bool.eq_false_iff]; intro ha
                    exact hne1 ((hBI.2.2.1 _ (Nat.zero_le _) hiOut).1 ha)
                  have hd1f : (inShape.toList.getD j 0 == 1) = false := Bool.eq_false_iff.mpr hd1
                  simp only [hd1f, hnotAny, Bool.false_eq_true, ↓reduceIte]
              by_cases hlt : inShape.size < outShape.size
              · -- Lift step (reshape) followed by concat chain
                let lifted := Array.replicate (outShape.size - inShape.size) 1 ++ inShape
                have hLiftProd : shapeProd lifted.toList = shapeProd x.shape := by
                  rw [hxSh]; simp [lifted, shapeProd_append, shapeProd_replicate_one]
                have hLiftPos : lifted.all (· > 0) = true := by simpa [startShape, hlt, lifted] using hStartPos
                have hEvalLift : evalReshape lifted x = some {
                    shape := lifted.toList
                    data := fun i => x.data ⟨i.val, hLiftProd ▸ i.isLt⟩
                  } := by
                  unfold evalReshape
                  simp [hLiftPos, hLiftProd]
                let tLift : TensorVal UInt16 := {
                  shape := lifted.toList
                  data := fun i => x.data ⟨i.val, hLiftProd ▸ i.isLt⟩
                }
                have hLiftNode : sem.evalOp (.reshape lifted) [x] [{ shape := lifted, dtype := .fp16 }] = some [tLift] := by
                  rw [hlaw.reshape_law _ _ _ _ rfl, hEvalLift]; rfl
                have hAtLift : ∀ coords, ValidCoords startShape.toList coords →
                    tensorAtCoords? tLift coords = tensorAtCoords? x (coords.drop (outShape.size - inShape.size)) := by
                  intro coords hvc
                  have hvcL : ValidCoords tLift.shape coords := by simpa [tLift, startShape, hlt, lifted] using hvc
                  have hpref : coords.take (outShape.size - inShape.size) = List.replicate (outShape.size - inShape.size) 0 := by
                    refine List.ext_getElem (by simp [hvcL.1, tLift, lifted]) fun i hi1 hi2 => ?_
                    have hiK : i < outShape.size - inShape.size := by simp at hi2; exact hi2
                    have h1 := hvcL.2 i (by simp [tLift, lifted]; omega)
                    rw [getD_list_of_lt (l := coords) (by rw [hvcL.1]; simp [tLift, lifted]; omega),
                      getD_list_of_lt (l := tLift.shape) (by simp [tLift, lifted]; omega)] at h1
                    have hl1 : lifted.toList[i]'(by simp [lifted]; omega) = 1 := by
                      simp [lifted, List.getElem_append_left (by simp [hiK] : i < (List.replicate (outShape.size - inShape.size) 1).length)]
                    simp only [tLift, hl1] at h1
                    simp only [List.getElem_take, List.getElem_replicate]; omega
                  have hDropValid : ValidCoords x.shape (coords.drop (outShape.size - inShape.size)) := by
                    refine ⟨by simp [hvcL.1, tLift, lifted, hxSh], fun j hj => ?_⟩
                    have hjIn : j < inShape.size := by simpa [hxSh] using hj
                    have h1 := hvcL.2 (outShape.size - inShape.size + j) (by simp [tLift, lifted]; omega)
                    rw [getD_list_of_lt (l := coords) (by rw [hvcL.1]; simp [tLift, lifted]; omega),
                      getD_list_of_lt (l := tLift.shape) (by simp [tLift, lifted]; omega)] at h1
                    have hlR : lifted.toList[outShape.size - inShape.size + j]'(by simp [lifted]; omega) = inShape[j] := by
                      simp only [lifted, Array.toList_append, Array.toList_replicate]
                      rw [List.getElem_append_right (by simp)]
                      simp
                    rw [getD_list_of_lt (by simp [hvcL.1, tLift, lifted]; omega), List.getElem_drop,
                      getD_list_of_lt hj]
                    simpa [tLift, hlR, hxSh] using h1
                  have hflEq : flatIndex tLift.shape coords = flatIndex x.shape (coords.drop (outShape.size - inShape.size)) := by
                    have hsplit : coords = coords.take (outShape.size - inShape.size) ++ coords.drop (outShape.size - inShape.size) :=
                      (List.take_append_drop _ _).symm
                    conv => lhs; rw [hsplit, hpref]
                    simp only [tLift, lifted, Array.toList_append, Array.toList_replicate, hxSh]
                    exact flatIndex_prepend_ones _ _ _
                  rw [tensorAtCoords_of_valid tLift coords hvcL, tensorAtCoords_of_valid x _ hDropValid]
                  dsimp only [tLift]
                  congr 1; congr 1; exact Fin.ext hflEq
                obtain ⟨envF, y, hEvRest, hEF, hySh, hCoords⟩ :=
                  hFinish 1 (Env.set env 1 tLift) tLift (by simp [Env.set]) (by simp [tLift, startShape, hlt, lifted]) hAtLift
                refine ⟨y, ?_, hySh, hCoords⟩
                have hStepsEq : lowerExpandSteps .fp16
                    { outShape := outShape, isElided := false,
                      liftShape? := if inShape.size < outShape.size then some (Array.replicate (outShape.size - inShape.size) 1 ++ inShape) else none,
                      concatSteps := stepsList.toArray } =
                    ({ suffix := "lift", op := .reshape lifted, inputRefs := #[0], outTy := { shape := lifted, dtype := .fp16 } } ::
                      lowerConcatChainStepsAux .fp16 1 true stepsList).toArray := by
                  unfold lowerExpandSteps; simp only [Bool.false_eq_true, hlt, ↓reduceIte]; rfl
                rw [hStepsEq]
                have hNodesEq : (mkWave5CoreGraph target { shape := inShape, dtype := .fp16 }
                    ({ suffix := "lift", op := .reshape lifted, inputRefs := #[0], outTy := { shape := lifted, dtype := .fp16 } } ::
                      lowerConcatChainStepsAux .fp16 1 true stepsList).toArray).nodes.toList =
                    ({ name := (TypedCoreStep.mk "lift" (.reshape lifted) #[0] { shape := lifted, dtype := .fp16 }).nodeName "op",
                       op := .reshape lifted, inputs := #[0], outputs := #[(1, { shape := lifted, dtype := .fp16 })] } : IRNode CoreOp) ::
                    (List.ofFn (n := stepsList.length) fun k : Fin stepsList.length =>
                      let st := (lowerConcatChainStepsAux .fp16 1 true stepsList)[k.val]'(by rw [lowerConcatChainStepsAux_len]; exact k.isLt)
                      ({ name := st.nodeName "op", op := st.op, inputs := st.inputRefs, outputs := #[(1 + k.val + 1, st.outTy)] } : IRNode CoreOp)) := by
                  refine List.ext_getElem (by simp [mkWave5CoreGraph, lowerConcatChainStepsAux_len]) fun i hi1 hi2 => ?_
                  simp only [mkWave5CoreGraph, Array.toList_ofFn, List.getElem_ofFn]
                  cases i with
                  | zero => rfl
                  | succ i =>
                    simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_ofFn]
                    have hadd : i + 1 + 1 = 1 + i + 1 := by omega
                    simp only [hadd]
                have hInM : inputShapesMatch env
                    (mkWave5CoreGraph target { shape := inShape, dtype := .fp16 }
                      ({ suffix := "lift", op := .reshape lifted, inputRefs := #[0], outTy := { shape := lifted, dtype := .fp16 } } ::
                        lowerConcatChainStepsAux .fp16 1 true stepsList).toArray).inputs.toList = true := by
                  simp [mkWave5CoreGraph, inputShapesMatch, hEnv0, hxSh]
                unfold evalGraphOutputs evalGraph
                simp only [hInM, ↓reduceIte]
                rw [hNodesEq, evalNodes_cons_step rfl (by simp [lookupAll, hEnv0]) hLiftNode rfl, hEvRest]
                have hOutId : ({ suffix := "lift", op := .reshape lifted, inputRefs := #[0], outTy := { shape := lifted, dtype := .fp16 } } ::
                    lowerConcatChainStepsAux .fp16 1 true stepsList).toArray.size = 1 + stepsList.length := by
                  simp [lowerConcatChainStepsAux_len]; omega
                dsimp only [mkWave5CoreGraph]
                rw [hOutId]
                simp [lookupAll, hEF]
              · -- No lift step: start directly from %0
                have hEqSz : inShape.size = outShape.size := by omega
                obtain ⟨envF, y, hEvRest, hEF, hySh, hCoords⟩ :=
                  hFinish 0 env x hEnv0 (by simp [startShape, hlt, hxSh]) (fun coords _ => by
                    have hsub : outShape.size - inShape.size = 0 := by omega
                    simp [hsub])
                refine ⟨y, ?_, hySh, hCoords⟩
                have hStepsEq : lowerExpandSteps .fp16
                    { outShape := outShape, isElided := false,
                      liftShape? := if inShape.size < outShape.size then some (Array.replicate (outShape.size - inShape.size) 1 ++ inShape) else none,
                      concatSteps := stepsList.toArray } =
                    (lowerConcatChainStepsAux .fp16 0 true stepsList).toArray := by
                  unfold lowerExpandSteps; simp only [Bool.false_eq_true, hlt, ↓reduceIte]
                rw [hStepsEq]
                have hNodesEq : (mkWave5CoreGraph target { shape := inShape, dtype := .fp16 }
                    (lowerConcatChainStepsAux .fp16 0 true stepsList).toArray).nodes.toList =
                    (List.ofFn (n := stepsList.length) fun k : Fin stepsList.length =>
                      let st := (lowerConcatChainStepsAux .fp16 0 true stepsList)[k.val]'(by rw [lowerConcatChainStepsAux_len]; exact k.isLt)
                      ({ name := st.nodeName "op", op := st.op, inputs := st.inputRefs, outputs := #[(0 + k.val + 1, st.outTy)] } : IRNode CoreOp)) := by
                  refine List.ext_getElem (by simp [mkWave5CoreGraph, lowerConcatChainStepsAux_len]) fun i hi1 hi2 => ?_
                  simp [mkWave5CoreGraph]
                have hInM : inputShapesMatch env
                    (mkWave5CoreGraph target { shape := inShape, dtype := .fp16 }
                      (lowerConcatChainStepsAux .fp16 0 true stepsList).toArray).inputs.toList = true := by
                  simp [mkWave5CoreGraph, inputShapesMatch, hEnv0, hxSh]
                unfold evalGraphOutputs evalGraph
                simp only [hInM, ↓reduceIte]
                rw [hNodesEq, hEvRest]
                simp only [Nat.zero_add] at hEF
                dsimp only [mkWave5CoreGraph]
                simp [lookupAll, lowerConcatChainStepsAux_len, hEF]

-- ============================================================================
-- 9. Frozen Spec 8: Tile (`S_wave5_tile_sound`)
-- ============================================================================

private theorem buildTileConcatStepsAux_invariants (rank : Nat) :
    ∀ (remReps : List Nat) (ax : Nat) (curShape : Array Nat)
      (steps : List (Nat × Nat × Array Nat)) (finalShape : Array Nat)
      (hsum : ax + remReps.length = rank),
      curShape.size = rank →
      curShape.all (· > 0) = true →
      (∀ r ∈ remReps, r > 0) →
      buildTileConcatStepsAux rank ax remReps curShape = .ok (steps, finalShape) →
      finalShape.size = rank ∧
      finalShape.all (· > 0) = true ∧
      (∀ i, i < ax → finalShape.getD i 0 = curShape.getD i 0) ∧
      (∀ i (hi : ax ≤ i) (hi2 : i < rank),
        finalShape.getD i 0 = curShape.getD i 0 * remReps[i - ax]'(by omega)) ∧
      shapeProd finalShape.toList = shapeProd curShape.toList * shapeProd remReps ∧
      (∀ s ∈ steps, ax ≤ s.1 ∧ s.1 < rank ∧ s.2.1 > 0) ∧
      (steps.map Prod.fst).Nodup ∧
      (∀ i (hi : ax ≤ i) (hi2 : i < rank),
        steps.any (fun s => s.1 == i) = false → remReps[i - ax]'(by omega) = 1) ∧
      (steps.foldl (fun sh s => sh.set! s.1 (sh.getD s.1 0 * s.2.1)) curShape = finalShape) ∧
      (∀ ax' rep' nextSh' rest' sh' k,
        steps.drop k = (ax', rep', nextSh') :: rest' →
        sh' = (steps.take k).foldl (fun a s => a.set! s.1 (a.getD s.1 0 * s.2.1)) curShape →
        ax' < sh'.size ∧ rep' > 0 ∧ nextSh' = sh'.set! ax' (sh'.getD ax' 0 * rep')) := by
  intro remReps
  induction remReps with
  | nil =>
    intro ax curShape steps finalShape hsum hsz hpos _ h
    cases h
    exact ⟨hsz, hpos, (fun _ _ => rfl), (fun _ hi1 hi2 => by simp at hsum; omega),
      (by simp [shapeProd]), (fun _ hm => by cases hm), List.nodup_nil,
      (fun _ hi1 hi2 _ => by simp at hsum; omega), rfl, (fun _ _ _ _ _ _ hk => by simp at hk)⟩
  | cons r rest ih =>
    intro ax curShape steps finalShape hsum hsz hpos hrPos h
    unfold buildTileConcatStepsAux at h
    dsimp only at h
    have haxLt : ax < rank := by simp at hsum; omega
    have hr0 : r > 0 := hrPos r (List.mem_cons_self ..)
    have hrestPos : ∀ x ∈ rest, x > 0 := fun x hx => hrPos x (List.mem_cons_of_mem r hx)
    by_cases hr1 : r == 1
    · simp only [hr1, ↓reduceIte] at h
      have hrEq1 : r = 1 := beq_iff_eq.mp hr1
      have hih := ih (ax + 1) curShape steps finalShape (by simp at hsum; omega) hsz hpos hrestPos h
      refine ⟨hih.1, hih.2.1, fun i hi => hih.2.2.1 i (by omega), fun i hi1 hi2 => ?_, ?_,
        fun s hs => ⟨by have := (hih.2.2.2.2.2.1 s hs).1; omega, (hih.2.2.2.2.2.1 s hs).2⟩,
        hih.2.2.2.2.2.2.1, fun i hi1 hi2 hany => ?_, hih.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2⟩
      · by_cases hia : i = ax
        · subst hia; simp [hrEq1, hih.2.2.1 i (by omega)]
        · have hsub : i - ax = (i - (ax + 1)) + 1 := by omega
          simpa [hsub] using hih.2.2.2.1 i (by omega) hi2
      · rw [hih.2.2.2.2.1]; simp [shapeProd, hrEq1]
      · by_cases hia : i = ax
        · subst hia; simp [hrEq1]
        · have hsub : i - ax = (i - (ax + 1)) + 1 := by omega
          simpa [hsub] using hih.2.2.2.2.2.2.2.1 i (by omega) hi2 hany
    · simp only [hr1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hbat : ((rank == 2 || rank == 4) && ax == 0) = true
      · simp only [hbat, ↓reduceIte] at h; cases h
      · simp only [hbat, Bool.false_eq_true, ↓reduceIte] at h
        let nextSh := curShape.set! ax (curShape.getD ax 0 * r)
        cases hrec : buildTileConcatStepsAux rank (ax + 1) rest nextSh with
        | error _ =>
          have hrec' : buildTileConcatStepsAux rank (ax + 1) rest (curShape.set! ax (curShape.getD ax 0 * r)) = Except.error _ := hrec
          rw [hrec'] at h; cases h
        | ok res =>
          rcases res with ⟨tail, finSh⟩
          have hrec' : buildTileConcatStepsAux rank (ax + 1) rest (curShape.set! ax (curShape.getD ax 0 * r)) = Except.ok (tail, finSh) := hrec
          rw [hrec'] at h
          simp only [pure, Pure.pure, Except.pure] at h
          cases h
          have haxC : ax < curShape.size := hsz.symm ▸ haxLt
          have hnextSz : nextSh.size = rank := by simp [nextSh, hsz]
          have hnextPos : nextSh.all (· > 0) = true := by
            apply array_all_pos_of_forall; intro d hd
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
            have hjC : j < curShape.size := by simpa [nextSh] using hj
            simp only [nextSh, Array.set!, Array.setIfInBounds, haxC, ↓reduceDIte, Array.toList_set, List.getElem_set]
            split
            · change curShape[ax] * r > 0
              exact Nat.mul_pos (list_all_pos_of_array hpos _ (List.getElem_mem (by simpa using haxC))) hr0
            · exact list_all_pos_of_array hpos _ (List.getElem_mem (by simpa using hjC))
          have hnextGet : ∀ j, j < rank → nextSh.getD j 0 = if j == ax then curShape.getD ax 0 * r else curShape.getD j 0 := by
            intro j hj
            rw [getD_array_of_lt (i := j) (hnextSz.symm ▸ hj), getD_array_of_lt (i := j) (hsz.symm ▸ hj)]
            simp only [nextSh, Array.set!, Array.setIfInBounds, haxC, ↓reduceDIte]
            rw [Array.getElem_set]
            by_cases hja : j = ax
            · subst hja; simp [getD_array_of_lt haxC]
            · simp [Ne.symm hja, beq_false_of_ne hja]
          have hih := ih (ax + 1) nextSh tail finSh (by simp at hsum; omega) hnextSz hnextPos hrestPos hrec
          have hnextProd : shapeProd nextSh.toList = shapeProd curShape.toList * r := by
            have hset : nextSh.toList = curShape.toList.set ax (curShape.toList[ax]'(by simpa using haxC) * r) := by
              simp [nextSh, Array.setIfInBounds, haxC, getD_array_of_lt haxC]
            rw [hset, shapeProd_set_mul curShape.toList ax r (by simpa using haxC)]
          refine ⟨hih.1, hih.2.1, fun i hi => ?_, fun i hi1 hi2 => ?_, ?_,
            fun s hs => ?_, ?_, fun i hi1 hi2 hany => ?_, ?_, ?_⟩
          · rw [hih.2.2.1 i (by omega), hnextGet i (by omega), beq_false_of_ne (by omega)]; rfl
          · by_cases hia : i = ax
            · subst hia; rw [hih.2.2.1 i (by omega), hnextGet i hi2]; simp
            · have hsub : i - ax = (i - (ax + 1)) + 1 := by omega
              have h1 := hih.2.2.2.1 i (by omega) hi2
              rw [hnextGet i hi2, beq_false_of_ne hia] at h1
              simpa [hsub] using h1
          · rw [hih.2.2.2.2.1, hnextProd]; simp only [shapeProd]; ac_rfl
          · rcases List.mem_cons.mp hs with rfl | hs'
            · exact ⟨Nat.le_refl _, haxLt, hr0⟩
            · exact ⟨by have := (hih.2.2.2.2.2.1 s hs').1; omega, (hih.2.2.2.2.2.1 s hs').2⟩
          · simp only [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, hih.2.2.2.2.2.2.1⟩
            obtain ⟨s, hs, hseq⟩ := List.mem_map.mp hm
            have := (hih.2.2.2.2.2.1 s hs).1; omega
          · by_cases hia : i = ax
            · subst hia; simp at hany
            · have hne : (ax == i) = false := beq_false_of_ne (Ne.symm hia)
              simp only [List.any_cons, hne, Bool.false_or] at hany
              have hsub : i - ax = (i - (ax + 1)) + 1 := by omega
              simpa [hsub] using hih.2.2.2.2.2.2.2.1 i (by omega) hi2 hany
          · simp only [List.foldl_cons]; exact hih.2.2.2.2.2.2.2.2.1
          · intro ax' rep' nextSh' rest' sh' k hk hsh'
            cases k with
            | zero =>
              simp only [List.drop_zero, List.cons.injEq] at hk
              rcases hk with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
              simp only [List.take_zero, List.foldl_nil] at hsh'
              subst hsh'
              exact ⟨haxC, hr0, rfl⟩
            | succ k =>
              simp only [List.drop_succ_cons] at hk
              simp only [List.take_succ_cons, List.foldl_cons] at hsh'
              exact hih.2.2.2.2.2.2.2.2.2 ax' rep' nextSh' rest' sh' k hk hsh'

theorem wave5_tile_sound : Vane.Spec.S_wave5_tile_sound := by
  refine ⟨?_, by decide, by decide,
    by simp [planTileOp, parsePositiveDimsAux, buildTileConcatStepsAux, Bind.bind, Except.bind, pure, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]⟩
  intro inShape rawReps plan hInPos hPlan
  unfold planTileOp at hPlan
  dsimp only at hPlan
  by_cases hlen : (rawReps.size != inShape.size) = true
  · simp only [hlen, ↓reduceIte] at hPlan; cases hPlan
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hPlan
    have hSzEq : rawReps.size = inShape.size := by simpa [bne] using hlen
    cases hp : parsePositiveDimsAux "Tile repeat" rawReps.toList with
    | error _ => rw [hp] at hPlan; cases hPlan
    | ok repsList =>
      rw [hp] at hPlan
      simp only [Bind.bind, Except.bind] at hPlan
      have hR := parsePositiveDimsAux_invariants "Tile repeat" rawReps.toList repsList hp
      have hRepsSz : repsList.length = inShape.size := by rw [hR.1, Array.length_toList, hSzEq]
      by_cases hall1 : repsList.toArray.all (· == 1) = true
      · simp only [hall1, ↓reduceIte, pure, Pure.pure, Except.pure, Except.ok.injEq] at hPlan
        subst hPlan
        have hEach1 : ∀ r ∈ repsList, r = 1 := by
          intro r hr
          exact beq_iff_eq.mp (Array.all_eq_true_iff_forall_mem.mp hall1 r (Array.mem_def.mpr (by simpa using hr)))
        have hProd1 : shapeProd repsList = 1 := by
          have : ∀ (l : List Nat), (∀ r ∈ l, r = 1) → shapeProd l = 1 := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons a as iha =>
              intro h; simp [shapeProd, h a (List.mem_cons_self ..), iha fun x hx => h x (List.mem_cons_of_mem a hx)]
          exact this repsList hEach1
        refine ⟨by simpa using hRepsSz, rfl, array_all_pos_of_forall (by simpa using hR.2.1), hInPos,
          fun i hi => by
            rw [getD_array_of_lt hi, getD_array_of_lt (by simpa [hRepsSz] using hi)]
            have h1 := hEach1 repsList[i] (List.getElem_mem (by omega))
            simp [h1],
          by simp [hProd1], fun _ hk => by simp [lowerTileSteps] at hk, ?_⟩
        intro sem _ target x env hxSh hEnv0
        refine ⟨x, by simp [lowerTileSteps, evalGraphOutputs, evalGraph, mkWave5CoreGraph,
          inputShapesMatch, hEnv0, hxSh, evalNodes, lookupAll], hxSh, ?_⟩
        intro outCoords hvc
        have hsrc : tileSrcCoords inShape.toList outCoords = outCoords := by
          refine List.ext_getElem (by simp [tileSrcCoords, hvc.1]) fun i hi1 hi2 => ?_
          have hiIn : i < inShape.size := by simpa [tileSrcCoords] using hi1
          simp only [tileSrcCoords, List.getElem_map, List.getElem_range]
          have h1 := hvc.2 i (by simpa using hiIn)
          rw [Nat.mod_eq_of_lt h1, getD_list_of_lt hi2]
        rw [hsrc]
      · simp only [hall1, Bool.false_eq_true, ↓reduceIte] at hPlan
        cases hbt : buildTileConcatStepsAux inShape.size 0 repsList inShape with
        | error _ => rw [hbt] at hPlan; cases hPlan
        | ok res =>
          rcases res with ⟨stepsList, outShape⟩
          rw [hbt] at hPlan
          simp only [pure, Pure.pure, Except.pure, Except.ok.injEq] at hPlan
          subst hPlan
          have hBT := buildTileConcatStepsAux_invariants inShape.size repsList 0 inShape stepsList outShape
            (by omega) rfl hInPos hR.2.1 hbt
          have hScoped : Wave5StepsScoped (lowerTileSteps .fp16
              { reps := repsList.toArray, outShape := outShape, isElided := false, concatSteps := stepsList.toArray }) := by
            intro k hk r hr
            unfold lowerTileSteps at hk hr
            simp only [Bool.false_eq_true, ↓reduceIte] at hk hr
            have hk' : k < stepsList.length := by simpa [lowerConcatChainStepsAux_len] using hk
            have hreq := lowerConcatChainStepsAux_refs .fp16 stepsList 0 true k hk' r hr
            omega
          refine ⟨by simpa using hRepsSz, hBT.1, array_all_pos_of_forall (by simpa using hR.2.1), hBT.2.1,
            fun i hi => by
              dsimp only
              have h1 := hBT.2.2.2.1 i (Nat.zero_le _) hi
              rw [getD_array_of_lt (a := repsList.toArray) (by simpa [hRepsSz] using hi)]
              simpa [getD_array_of_lt hi] using h1,
            by simpa using hBT.2.2.2.2.1, hScoped, ?_⟩
          intro sem hlaw target x env hxSh hEnv0
          let stepInv : List (Nat × Nat × Array Nat) → Array Nat → Prop :=
            fun remL sh => ∃ k, stepsList.drop k = remL ∧
              sh = (stepsList.take k).foldl (fun a s => a.set! s.1 (a.getD s.1 0 * s.2.1)) inShape
          have hStepOk : ∀ ax rep nextSh rest sh,
              stepInv ((ax, rep, nextSh) :: rest) sh →
              ax < sh.size ∧ rep > 0 ∧ nextSh = sh.set! ax (sh.getD ax 0 * rep) ∧ stepInv rest nextSh := by
            intro ax rep nextSh rest sh ⟨k, hdrop, hshEq⟩
            have h1 := hBT.2.2.2.2.2.2.2.2.2 ax rep nextSh rest sh k hdrop hshEq
            have hkLt : k < stepsList.length := by
              apply Classical.byContradiction; intro hc
              have : stepsList.drop k = [] := List.drop_of_length_le (Nat.le_of_not_lt hc)
              rw [this] at hdrop; cases hdrop
            have hcons : stepsList.drop k = stepsList[k] :: stepsList.drop (k + 1) :=
              List.drop_eq_getElem_cons hkLt
            rw [hcons] at hdrop
            injection hdrop with hhd htl
            refine ⟨h1.1, h1.2.1, h1.2.2, k + 1, htl, ?_⟩
            rw [List.take_succ_eq_append_getElem hkLt, List.foldl_append, List.foldl_cons, List.foldl_nil,
              ← hshEq, hhd, h1.2.2]
          obtain ⟨envF, y, hEv, hEF, _, _, _, hFinal, hCoords⟩ :=
            evalNodes_lowerConcatChain hlaw stepsList 0 true env x inShape stepInv
              hEnv0 hxSh hInPos hStepOk ⟨0, rfl, rfl⟩
          have hySh : y.shape = outShape.toList := hFinal outShape hBT.2.2.2.2.2.2.2.2.1
          have hGraph : evalGraphOutputs sem (mkWave5CoreGraph target { shape := inShape, dtype := .fp16 }
              (lowerTileSteps .fp16 { reps := repsList.toArray, outShape := outShape, isElided := false, concatSteps := stepsList.toArray })) env = some [y] := by
            have hStepsEq : lowerTileSteps .fp16
                { reps := repsList.toArray, outShape := outShape, isElided := false, concatSteps := stepsList.toArray } =
                (lowerConcatChainStepsAux .fp16 0 true stepsList).toArray := rfl
            rw [hStepsEq]
            have hNodesEq : (mkWave5CoreGraph target { shape := inShape, dtype := .fp16 }
                (lowerConcatChainStepsAux .fp16 0 true stepsList).toArray).nodes.toList =
                (List.ofFn (n := stepsList.length) fun k : Fin stepsList.length =>
                  let st := (lowerConcatChainStepsAux .fp16 0 true stepsList)[k.val]'(by rw [lowerConcatChainStepsAux_len]; exact k.isLt)
                  ({ name := st.nodeName "op", op := st.op, inputs := st.inputRefs, outputs := #[(0 + k.val + 1, st.outTy)] } : IRNode CoreOp)) := by
              refine List.ext_getElem (by simp [mkWave5CoreGraph, lowerConcatChainStepsAux_len]) fun i _ _ => by
                simp [mkWave5CoreGraph]
            have hInM : inputShapesMatch env
                (mkWave5CoreGraph target { shape := inShape, dtype := .fp16 }
                  (lowerConcatChainStepsAux .fp16 0 true stepsList).toArray).inputs.toList = true := by
              simp [mkWave5CoreGraph, inputShapesMatch, hEnv0, hxSh]
            unfold evalGraphOutputs evalGraph
            simp only [hInM, ↓reduceIte]
            rw [hNodesEq, hEv]
            simp only [Nat.zero_add] at hEF
            dsimp only [mkWave5CoreGraph]
            simp [lookupAll, lowerConcatChainStepsAux_len, hEF]
          refine ⟨y, hGraph, hySh, fun outCoords hvc => ?_⟩
          have hc := hCoords outCoords (hySh ▸ hvc) hBT.2.2.2.2.2.2.1
          rw [hc]
          congr 1
          refine List.ext_getElem (by simp [tileSrcCoords]) fun i hi1 hi2 => ?_
          have hiIn : i < inShape.size := by simpa using hi1
          simp only [List.getElem_map, List.getElem_range, tileSrcCoords]
          by_cases hany : stepsList.any (fun s => s.1 == i)
          · simp only [hany, ↓reduceIte]
            rw [getD_array_of_lt hiIn, getD_list_of_lt (l := inShape.toList) (by simpa using hiIn)]
            rfl
          · simp only [hany, Bool.false_eq_true, ↓reduceIte]
            have hr1 : repsList[i]'(by omega) = 1 := by
              simpa using hBT.2.2.2.2.2.2.2.1 i (Nat.zero_le _) hiIn (Bool.eq_false_iff.mpr hany)
            have houtI : outShape.getD i 0 = inShape.getD i 0 := by
              have h1 := hBT.2.2.2.1 i (Nat.zero_le _) hiIn
              simpa [hr1] using h1
            have hltI : outCoords.getD i 0 < inShape.toList.getD i 0 := by
              have h1 := hvc.2 i (by simpa [hBT.1] using hiIn)
              rw [getD_list_of_lt (l := outShape.toList) (by simpa [hBT.1] using hiIn)] at h1
              have hOutEl : outShape.toList[i]'(by simpa [hBT.1] using hiIn) = outShape[i]'(hBT.1.symm ▸ hiIn) := rfl
              rw [hOutEl, ← getD_array_of_lt (hBT.1.symm ▸ hiIn), houtI, getD_array_of_lt hiIn] at h1
              rw [getD_list_of_lt (l := inShape.toList) (by simpa using hiIn)]
              exact h1
            exact (Nat.mod_eq_of_lt hltI).symm

-- ============================================================================
-- 10. Frozen Spec 9: Pad (`S_wave5_pad_sound`)
-- ============================================================================

private theorem validateFiniteFp16ScalarWave2_isFinite {v : Float} {h : UInt16}
    (hv : validateFiniteFp16ScalarWave2 v = .ok h) : f16IsFinite h = true := by
  unfold validateFiniteFp16ScalarWave2 at hv
  dsimp only at hv
  by_cases hbad : (v.isNaN || v.isInf) = true
  · simp only [hbad, ↓reduceIte] at hv; cases hv
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hv
    by_cases hnf : (!f16IsFinite (floatToF16CanonicalZero v)) = true
    · simp only [hnf, ↓reduceIte] at hv; cases hv
    · simp only [hnf, Bool.false_eq_true, ↓reduceIte, pure, Pure.pure, Except.pure, Except.ok.injEq] at hv
      subst hv
      simpa using hnf

private theorem round16_ofBits_eq_finite (u : UInt16) (hFin : f16IsFinite u = true) :
    F16Exact.round16 (F16Exact.ofBits u) = f16CanonZero u := by
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  have hExp := u16_expRaw_toNat u
  have hFrac := u16_and_3ff_toNat u
  have hSign : ((u >>> 15) == 1) = decide (32768 ≤ u.toNat) := by
    have h1 : (u >>> 15).toNat = u.toNat / 32768 := by
      rw [UInt16.toNat_shiftRight, show (15 : UInt16).toNat % 16 = 15 from rfl, Nat.shiftRight_eq_div_pow]
    by_cases hs : 32768 ≤ u.toNat
    · have hq : u.toNat / 32768 = 1 := by omega
      have hU : (u >>> 15) = 1 := u16_eq_of_toNat (by rw [h1, hq]; rfl)
      simp [hU, hs]
    · have hq : u.toNat / 32768 = 0 := by omega
      have hU : (u >>> 15) = 0 := u16_eq_of_toNat (by rw [h1, hq]; rfl)
      simp [hU, hs]
  have hModLt : u.toNat % 32768 < 31744 := by
    unfold f16IsFinite at hFin
    have h7c := u16_and_7c00_eq_iff u
    have hne : ((u &&& 0x7c00) == 0x7c00) = false := by
      cases hb : ((u &&& 0x7c00) == 0x7c00)
      · rfl
      · simp [bne, hb] at hFin
    rw [hne] at h7c
    have : ¬ (31744 ≤ u.toNat % 32768) := of_decide_eq_false h7c.symm
    omega
  let e := (u.toNat % 32768) / 1024
  let f := u.toNat % 1024
  have hDecomp : u.toNat % 32768 = e * 1024 + f := by omega
  have hFull : u.toNat = (if 32768 ≤ u.toNat then 32768 else 0) + e * 1024 + f := by
    by_cases hs : 32768 ≤ u.toNat <;> simp [hs, e, f] <;> omega
  have heLe30 : e ≤ 30 := by omega
  have hfLt1024 : f < 1024 := by omega
  have hfIsZ : ∀ v : UInt16, f16IsZero v = decide (v.toNat % 32768 = 0) := by
    intro v; unfold f16IsZero
    have h7f := u16_and_7fff_toNat v
    by_cases hz : v.toNat % 32768 = 0
    · have : (v &&& 0x7fff) = 0 := u16_eq_of_toNat (by rw [h7f, hz]; rfl)
      simp [this, hz]
    · have : (v &&& 0x7fff) ≠ 0 := fun h => hz (by have := congrArg UInt16.toNat h; rw [h7f] at this; exact this)
      simp [beq_false_of_ne this, hz]
  unfold F16Exact.ofBits
  simp only [hExp, hFrac, hSign]
  change F16Exact.round16
    (if e == 0 then ⟨decide (32768 ≤ u.toNat), f, -24⟩
     else ⟨decide (32768 ≤ u.toNat), 1024 + f, (e : Int) - 25⟩) = f16CanonZero u
  by_cases he0 : e = 0
  · simp only [beq_iff_eq.mpr he0, ↓reduceIte]
    by_cases hf0 : f = 0
    · have hz : f16IsZero u = true := by rw [hfIsZ]; exact decide_eq_true (by omega)
      simp [hf0, F16Exact.round16, f16CanonZero, hz, f16PosZero]
    · have hnz : f16IsZero u = false := by rw [hfIsZ]; exact decide_eq_false (by omega)
      simp only [f16CanonZero, hnz, Bool.false_eq_true, ↓reduceIte]
      unfold F16Exact.round16
      simp only [beq_false_of_ne hf0, Bool.false_eq_true, ↓reduceIte]
      have hlLt10 : Nat.log2 f < 10 := (Nat.log2_lt hf0).mpr hfLt1024
      have hGe0 : (10 : Int) - (Nat.log2 f : Int) ≥ 0 := by omega
      have hToNat : ((10 : Int) - (Nat.log2 f : Int)).toNat = 10 - Nat.log2 f := by omega
      have hn1Eq : scaleRna f (10 - (Nat.log2 f : Int)) = f * 2 ^ (10 - Nat.log2 f) := by
        unfold scaleRna; simp only [hGe0, ↓reduceIte, hToNat]
      have hPowLo : 2 ^ Nat.log2 f ≤ f := Nat.log2_self_le hf0
      have hPowHi : f < 2 ^ (Nat.log2 f + 1) := (Nat.log2_lt hf0).mp (Nat.lt_succ_self _)
      have hMulHi : f * 2 ^ (10 - Nat.log2 f) < 2048 := by
        have h1 : f * 2 ^ (10 - Nat.log2 f) < 2 ^ (Nat.log2 f + 1) * 2 ^ (10 - Nat.log2 f) :=
          Nat.mul_lt_mul_of_pos_right hPowHi (Nat.two_pow_pos _)
        rw [← Nat.pow_add, show Nat.log2 f + 1 + (10 - Nat.log2 f) = 11 by omega] at h1
        exact h1
      have hn1Ne : scaleRna f (10 - (Nat.log2 f : Int)) ≠ 2048 := by rw [hn1Eq]; omega
      simp only [beq_false_of_ne hn1Ne, Bool.false_eq_true, ↓reduceIte]
      have hNot16 : ¬ ((Nat.log2 f : Int) + (-24 : Int) ≥ 16) := by omega
      have hNot14 : ¬ ((Nat.log2 f : Int) + (-24 : Int) ≥ -14) := by omega
      simp only [hNot16, hNot14, ↓reduceIte]
      have hn2Eq : scaleRna (scaleRna f (10 - (Nat.log2 f : Int))) ((Nat.log2 f : Int) + (-24 : Int) + 14) = f := by
        rw [hn1Eq]; unfold scaleRna
        have hNeg : ¬ ((Nat.log2 f : Int) + (-24 : Int) + 14 ≥ 0) := by omega
        have hK : (-((Nat.log2 f : Int) + (-24 : Int) + 14)).toNat = 10 - Nat.log2 f := by omega
        simp only [hNeg, ↓reduceIte, hK]
        have hPos : 0 < 2 ^ (10 - Nat.log2 f) := Nat.two_pow_pos _
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hPos,
          Nat.div_eq_of_lt (Nat.div_lt_self hPos Nat.one_lt_two), Nat.zero_add]
      rw [hn2Eq]
      simp only [beq_false_of_ne hf0, Bool.false_eq_true, ↓reduceIte]
      apply u16_eq_of_toNat
      have hToNatU : ∀ n : Nat, n < 65536 → n.toUInt16.toNat = n := fun n hn => by
        simp [Nat.mod_eq_of_lt hn]
      rw [hToNatU _ (by cases decide (32768 ≤ u.toNat) <;> simp <;> omega)]
      by_cases hs : 32768 ≤ u.toNat <;> simp [hs] <;> omega
  · simp only [beq_false_of_ne he0, Bool.false_eq_true, ↓reduceIte]
    have hnz : f16IsZero u = false := by rw [hfIsZ]; exact decide_eq_false (by omega)
    simp only [f16CanonZero, hnz, Bool.false_eq_true, ↓reduceIte]
    unfold F16Exact.round16
    have hmNe : 1024 + f ≠ 0 := by omega
    simp only [beq_false_of_ne hmNe, Bool.false_eq_true, ↓reduceIte]
    have hLog : Nat.log2 (1024 + f) = 10 :=
      Nat.le_antisymm
        (Nat.le_of_lt_succ ((Nat.log2_lt hmNe).mpr (by omega : 1024 + f < 2 ^ 11)))
        ((Nat.le_log2 hmNe).mpr (by omega : 2 ^ 10 ≤ 1024 + f))
    rw [hLog]
    have hn1Eq : scaleRna (1024 + f) (10 - ((10 : Nat) : Int)) = 1024 + f := by
      unfold scaleRna; simp
    rw [hn1Eq]
    have hn1Ne : 1024 + f ≠ 2048 := by omega
    simp only [beq_false_of_ne hn1Ne, Bool.false_eq_true, ↓reduceIte]
    have hNot16 : ¬ (((10 : Nat) : Int) + ((e : Int) - 25) ≥ 16) := by omega
    have hGe14 : ((10 : Nat) : Int) + ((e : Int) - 25) ≥ -14 := by omega
    simp only [hNot16, hGe14, ↓reduceIte]
    apply u16_eq_of_toNat
    have hEToNat : (((10 : Nat) : Int) + ((e : Int) - 25) + 15).toNat = e := by omega
    rw [hEToNat]
    have hToNatU : ∀ n : Nat, n < 65536 → n.toUInt16.toNat = n := fun n hn => by
      simp [Nat.mod_eq_of_lt hn]
    rw [hToNatU _ (by cases decide (32768 ≤ u.toNat) <;> simp <;> omega)]
    by_cases hs : 32768 ≤ u.toNat <;> simp [hs] <;> omega

private theorem evalDagUnaryOp_linearAct_zero_eq (x cBits : UInt16)
    (hFin : f16IsFinite cBits = true) (hRt : f32ToF16 (f16ToF32Bits cBits) = cBits) :
    evalDagUnaryOp (.peChain (some f16PosZero) (some cBits) none) x = f16CanonZero cBits := by
  have hConst0 : PeScalar.const (α := F16Exact) (f16ToF32Bits f16PosZero) = ⟨false, 0, -24⟩ := rfl
  have hConstC : PeScalar.const (α := F16Exact) (f16ToF32Bits cBits) = F16Exact.ofBits cBits := by
    change F16Exact.ofReg (f16ToF32Bits cBits) = F16Exact.ofBits cBits
    unfold F16Exact.ofReg; rw [hRt]
    unfold f16IsFinite at hFin
    have hNe : ((cBits &&& 0x7c00) == 0x7c00) = false := by
      cases hb : ((cBits &&& 0x7c00) == 0x7c00); · rfl
      rw [bne, hb] at hFin; cases hFin
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
  have hMul0 : F16Exact.round11 (PeScalar.mul (F16Exact.ofBits x) ⟨false, 0, -24⟩) =
      ⟨(F16Exact.ofBits x).neg != false, 0, (F16Exact.ofBits x).exp + (-24)⟩ := by
    change F16Exact.round11 ⟨(F16Exact.ofBits x).neg != false, (F16Exact.ofBits x).mag * 0, (F16Exact.ofBits x).exp + (-24)⟩ = _
    simp [F16Exact.round11]
  have hAdd0 : ∀ (neg : Bool) (e : Int) (v : F16Exact),
      F16Exact.round16 (F16Exact.add ⟨neg, 0, e⟩ v) = F16Exact.round16 v := by
    intro neg e v
    rcases v with ⟨vneg, vmag, vexp⟩
    unfold F16Exact.add F16Exact.sigAt
    simp only [Int.ofNat_zero, Int.zero_mul, Int.neg_zero, ite_self, Int.zero_add]
    have hLe : min e vexp ≤ vexp := Int.min_le_right e vexp
    let k := (vexp - min e vexp).toNat
    have hPowEq : ((vmag : Int) * (2 : Int) ^ k) = ((vmag * 2 ^ k : Nat) : Int) := by
      simp [Int.natCast_mul, Int.natCast_pow]
    have hExpEq : min e vexp = vexp - (k : Int) := by
      have : (k : Int) = vexp - min e vexp := Int.toNat_of_nonneg (Int.sub_nonneg.mpr hLe)
      omega
    have hDiff : (vexp - min e vexp).toNat = k := rfl
    cases vneg
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hNonNeg : ¬ (((vmag * 2 ^ k : Nat) : Int) < 0) := by omega
      have hEq1 : ((vmag : Int) * (2 : Int) ^ (vexp - min e vexp).toNat) = ((vmag * 2 ^ k : Nat) : Int) := hPowEq
      rw [hEq1, hExpEq]
      simp only [hNonNeg, decide_false, Int.natAbs_natCast]
      exact round16_scale2 false vmag vexp k
    · simp only [↓reduceIte]
      by_cases hm0 : vmag = 0
      · simp [hm0, F16Exact.round16]
      · have hPos : 0 < vmag * 2 ^ k := Nat.mul_pos (Nat.pos_of_ne_zero hm0) (Nat.two_pow_pos k)
        have hNeg : -((vmag * 2 ^ k : Nat) : Int) < 0 := by omega
        have hEq1 : ((vmag : Int) * (2 : Int) ^ (vexp - min e vexp).toNat) = ((vmag * 2 ^ k : Nat) : Int) := hPowEq
        rw [hEq1, hExpEq]
        simp only [hNeg, decide_true, Int.natAbs_neg, Int.natAbs_natCast]
        exact round16_scale2 true vmag vexp k
  unfold evalDagUnaryOp peF16Chain chainApply
  simp only [Option.map_none, Option.map_some, hConst0, hConstC]
  dsimp only [PeScalar.roundOut, PeScalar.step, PeScalar.add]
  rw [hMul0, round16_round11, hAdd0, round16_ofBits_eq_finite cBits hFin]
  have hFinCanon : f16IsFinite (f16CanonZero cBits) = true := by
    unfold f16CanonZero; split
    · rfl
    · exact hFin
  rw [round16_ofBits_eq_finite _ hFinCanon]
  unfold f16CanonZero
  by_cases hz : f16IsZero cBits = true
  · simp only [hz, ↓reduceIte]; rfl
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]

private theorem evalDagUnaryOp_linearAct_zero_indep (x y cBits : UInt16) :
    evalDagUnaryOp (.peChain (some f16PosZero) (some cBits) none) x =
    evalDagUnaryOp (.peChain (some f16PosZero) (some cBits) none) y := by
  have hConst0 : PeScalar.const (α := F16Exact) (f16ToF32Bits f16PosZero) = ⟨false, 0, -24⟩ := rfl
  have hMul0 : ∀ z : UInt16, F16Exact.round11 (PeScalar.mul (F16Exact.ofBits z) ⟨false, 0, -24⟩) =
      ⟨(F16Exact.ofBits z).neg != false, 0, (F16Exact.ofBits z).exp + (-24)⟩ := fun z => by
    change F16Exact.round11 ⟨(F16Exact.ofBits z).neg != false, (F16Exact.ofBits z).mag * 0, (F16Exact.ofBits z).exp + (-24)⟩ = _
    simp [F16Exact.round11]
  have hAdd0 : ∀ (neg : Bool) (e : Int) (v : F16Exact),
      F16Exact.round16 (F16Exact.add ⟨neg, 0, e⟩ v) = F16Exact.round16 v := by
    intro neg e v
    rcases v with ⟨vneg, vmag, vexp⟩
    unfold F16Exact.add F16Exact.sigAt
    simp only [Int.ofNat_zero, Int.zero_mul, Int.neg_zero, ite_self, Int.zero_add]
    have hLe : min e vexp ≤ vexp := Int.min_le_right e vexp
    let k := (vexp - min e vexp).toNat
    have hPowEq : ((vmag : Int) * (2 : Int) ^ k) = ((vmag * 2 ^ k : Nat) : Int) := by
      simp [Int.natCast_mul, Int.natCast_pow]
    have hExpEq : min e vexp = vexp - (k : Int) := by
      have : (k : Int) = vexp - min e vexp := Int.toNat_of_nonneg (Int.sub_nonneg.mpr hLe)
      omega
    cases vneg
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hNonNeg : ¬ (((vmag * 2 ^ k : Nat) : Int) < 0) := by omega
      have hEq1 : ((vmag : Int) * (2 : Int) ^ (vexp - min e vexp).toNat) = ((vmag * 2 ^ k : Nat) : Int) := hPowEq
      rw [hEq1, hExpEq]
      simp only [hNonNeg, decide_false, Int.natAbs_natCast]
      exact round16_scale2 false vmag vexp k
    · simp only [↓reduceIte]
      by_cases hm0 : vmag = 0
      · simp [hm0, F16Exact.round16]
      · have hPos : 0 < vmag * 2 ^ k := Nat.mul_pos (Nat.pos_of_ne_zero hm0) (Nat.two_pow_pos k)
        have hNeg : -((vmag * 2 ^ k : Nat) : Int) < 0 := by omega
        have hEq1 : ((vmag : Int) * (2 : Int) ^ (vexp - min e vexp).toNat) = ((vmag * 2 ^ k : Nat) : Int) := hPowEq
        rw [hEq1, hExpEq]
        simp only [hNeg, decide_true, Int.natAbs_neg, Int.natAbs_natCast]
        exact round16_scale2 true vmag vexp k
  unfold evalDagUnaryOp peF16Chain chainApply
  simp only [Option.map_none, Option.map_some, hConst0]
  dsimp only [PeScalar.roundOut, PeScalar.step, PeScalar.add]
  rw [hMul0 x, hMul0 y, round16_round11, round16_round11, hAdd0, hAdd0]

private theorem coreFp16Sem_viewLawful : CoreViewLawful coreFp16Sem :=
  coreFp16Sem_viewLaw

private theorem evalCoreFp16_linearAct_4D (c w : Nat) (hc : c > 0) (hw : w > 0) (cBits : UInt16)
    (t : TensorVal UInt16) (htSh : t.shape = [1, c, 1, w]) :
    ∃ y, coreFp16Sem.evalOp (.elemUnary (.linearAct f16PosZero cBits)) [t] [{ shape := #[1, c, 1, w], dtype := .fp16 }] = some [y] ∧
      y.shape = [1, c, 1, w] ∧
      ∀ ch col, ch < c → col < w →
        tensorAtCoords? y [0, ch, 0, col] =
          (tensorAtCoords? t [0, ch, 0, col]).map fun x0 =>
            evalDagUnaryOp (.peChain (some f16PosZero) (some cBits) none) x0 := by
  have hLog : logicalToDims? [1, c, 1, w] = some { c := c, h := 1, w := w } := by
    simp [logicalToDims?, hc, hw]
  have hDag : coreUnaryToDagOp? (.linearAct f16PosZero cBits) = some (.peChain (some f16PosZero) (some cBits) none) := rfl
  let y := tensorToTensorValLogical [1, c, 1, w] { c := c, h := 1, w := w } hLog
    (fun ch r col => evalDagUnaryOp (.peChain (some f16PosZero) (some cBits) none)
      (tensorValToTensorLogical { c := c, h := 1, w := w } t (htSh ▸ hLog) ch r col))
  have hEv : coreFp16Sem.evalOp (.elemUnary (.linearAct f16PosZero cBits)) [t] [{ shape := #[1, c, 1, w], dtype := .fp16 }] = some [y] := by
    change evalCoreUnaryVal (.linearAct f16PosZero cBits) t { shape := #[1, c, 1, w], dtype := .fp16 } = some [y]
    unfold evalCoreUnaryVal
    have hne : (DType.fp16 != DType.fp16) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, List.toList_toArray]
    split
    · next hnone => rw [hLog] at hnone; cases hnone
    · next outD hout =>
      have houtEq : outD = { c := c, h := 1, w := w } := Option.some.inj (hout.symm.trans hLog)
      subst houtEq
      simp only [htSh, ↓reduceDIte, hDag]
      rfl
  refine ⟨y, hEv, rfl, fun ch col hch hcol => ?_⟩
  have hvcY : ValidCoords y.shape [0, ch, 0, col] := by
    change ValidCoords [1, c, 1, w] [0, ch, 0, col]
    refine ⟨rfl, fun i hi => ?_⟩
    rcases i with _ | (_ | (_ | (_ | i)))
    · simp
    · simp [hch]
    · simp
    · simp [hcol]
    · simp at hi; omega
  have hvcT : ValidCoords t.shape [0, ch, 0, col] := by
    rw [htSh]; refine ⟨rfl, fun i hi => ?_⟩
    rcases i with _ | (_ | (_ | (_ | i)))
    · simp
    · simp [hch]
    · simp
    · simp [hcol]
    · simp at hi; omega
  rw [tensorAtCoords_of_valid y _ hvcY, tensorAtCoords_of_valid t _ hvcT]
  simp only [Option.map_some]
  congr 1
  -- Evaluate tensorToTensorValLogical / tensorValToTensorLogical at flatIndex [1, c, 1, w] [0, ch, 0, col]
  have hIdx : flatIndex [1, c, 1, w] [0, ch, 0, col] = ch * w + col := by
    rw [flatIndex_4D]; simp
  have hDiv : (ch * w + col) / (1 * w) = ch := by
    rw [Nat.one_mul, Nat.mul_comm ch w, Nat.mul_add_div hw, Nat.div_eq_of_lt hcol, Nat.add_zero]
  have hMod : (ch * w + col) % (1 * w) = col := by
    rw [Nat.one_mul, Nat.mul_comm ch w, Nat.mul_add_mod, Nat.mod_eq_of_lt hcol]
  have hDivW : col / w = 0 := Nat.div_eq_of_lt hcol
  have hModW : col % w = col := Nat.mod_eq_of_lt hcol
  dsimp only [y, tensorToTensorValLogical, tensorValToTensorLogical]
  simp only [hIdx, hDiv, hMod, hDivW, hModW, htSh]
  congr 1; congr 1
  apply Fin.ext
  simp [flatIdx4D]

/-- Helper for 4D `ValidCoords [1, c, h, w] [0, ch, y, x]`. -/
private theorem validCoords_4D {c h w ch y x : Nat} (hch : ch < c) (hy : y < h) (hx : x < w) :
    ValidCoords [1, c, h, w] [0, ch, y, x] := by
  refine ⟨rfl, fun i hi => ?_⟩
  rcases i with _ | (_ | (_ | (_ | i))) <;> simp [hch, hy, hx] at hi ⊢ <;> omega

/-- Helper to evaluate a 1-row axis-2 slice `[0,0,ry,0]..[1,c,ry+1,w]` on a `[1,c,d,w]` tensor. -/
private theorem evalSlice_row_4D {c d w ry : Nat} (hc : c > 0) (hd : d > 0) (hw : w > 0)
    (hry : ry < d) (x : TensorVal UInt16) (hxSh : x.shape = [1, c, d, w]) :
    ∃ rT, evalSlice #[0, 0, ry, 0] #[1, c, ry + 1, w] #[1, 1, 1, 1] x = some rT ∧
      rT.shape = [1, c, 1, w] ∧
      ∀ ch col, ch < c → col < w →
        tensorAtCoords? rT [0, ch, 0, col] = tensorAtCoords? x [0, ch, ry, col] := by
  have hv : validSliceParams x.shape #[0, 0, ry, 0] #[1, c, ry + 1, w] #[1, 1, 1, 1] = true := by
    rw [hxSh]; unfold validSliceParams
    simp only [List.length_cons, List.length_nil, List.size_toArray, beq_self_eq_true, Bool.true_and,
      List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    intro i hi
    rcases i with _ | (_ | (_ | (_ | i))) <;> simp at hi ⊢ <;> omega
  have hpos : ∀ dim ∈ x.shape, dim > 0 := by
    rw [hxSh]; intro dim hdim
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdim
    rcases hdim with rfl | rfl | rfl | rfl <;> omega
  obtain ⟨rT, hev, hsh, _, hcoords⟩ := evalSlice_of_valid _ _ _ x hv hpos
  have hshEq : rT.shape = [1, c, 1, w] := by
    rw [hsh, hxSh]; unfold sliceShape sliceAxisDim
    simp [List.range_succ]; omega
  refine ⟨rT, hev, hshEq, fun ch col hch hcol => ?_⟩
  have hvc : ValidCoords rT.shape [0, ch, 0, col] := hshEq ▸ validCoords_4D hch Nat.zero_lt_one hcol
  have hc0 := hcoords [0, ch, 0, col] hvc
  simp only [hxSh, List.length_cons, List.length_nil] at hc0
  simpa [List.range_succ] using hc0

/-- Helper to evaluate `evalConcat 2 (pre ++ [x] ++ post)` where every element of `pre` and `post`
    has shape `[1, c, 1, w]` and `x` has shape `[1, c, d, w]`. -/
private theorem evalConcat_axis2_pad {c d w : Nat} (hc : c > 0) (hd : d > 0) (hw : w > 0)
    (pre post : List (TensorVal UInt16)) (x : TensorVal UInt16) (hxSh : x.shape = [1, c, d, w])
    (hPreSh : ∀ t ∈ pre, t.shape = [1, c, 1, w])
    (hPostSh : ∀ t ∈ post, t.shape = [1, c, 1, w]) :
    ∃ y, evalConcat 2 (pre ++ [x] ++ post) = some y ∧
      y.shape = [1, c, pre.length + d + post.length, w] ∧
      ∀ ch row col, ch < c → (hrow : row < pre.length + d + post.length) → col < w →
        tensorAtCoords? y [0, ch, row, col] =
          if hlt1 : row < pre.length then tensorAtCoords? (pre[row]'hlt1) [0, ch, 0, col]
          else if hlt2 : row < pre.length + d then tensorAtCoords? x [0, ch, row - pre.length, col]
          else tensorAtCoords? (post[row - (pre.length + d)]'(by omega)) [0, ch, 0, col] := by
  let ls := pre ++ [x] ++ post
  have hlsNe : ls ≠ [] := by intro h; have := congrArg List.length h; simp [ls] at this
  obtain ⟨t0, trest, hlsCons⟩ := List.exists_cons_of_ne_nil hlsNe
  have ht0Mem : t0 ∈ ls := by rw [hlsCons]; exact List.mem_cons_self ..
  have hSumRows : ∀ (xs : List (TensorVal UInt16)),
      (∀ t ∈ xs, t.shape = [1, c, 1, w]) →
      xs.foldl (fun acc t => acc + t.shape.getD 2 0) 0 = xs.length := by
    intro xs hxs
    have hgen : ∀ (init : Nat), xs.foldl (fun acc t => acc + t.shape.getD 2 0) init = init + xs.length := by
      induction xs with
      | nil => intro _; simp
      | cons a as iha =>
        intro init
        have ha := hxs a (List.mem_cons_self ..)
        simp only [List.foldl_cons, ha, List.getD_cons_succ, List.getD_cons_zero, List.length_cons]
        rw [iha (fun u hu => hxs u (List.mem_cons_of_mem a hu)) (init + 1)]; omega
    simpa using hgen 0
  have hShapeEach : ∀ t ∈ ls, t.shape.length = 4 ∧ t.shape.all (· > 0) = true ∧
      t.shape.getD 0 0 = 1 ∧ t.shape.getD 1 0 = c ∧ t.shape.getD 3 0 = w := by
    intro t ht
    simp only [ls, List.mem_append, List.mem_singleton] at ht
    rcases ht with (h1 | rfl) | h3
    · rw [hPreSh t h1]; exact ⟨rfl, by simp [hc, hw], rfl, rfl, rfl⟩
    · rw [hxSh]; exact ⟨rfl, by simp [hc, hd, hw], rfl, rfl, rfl⟩
    · rw [hPostSh t h3]; exact ⟨rfl, by simp [hc, hw], rfl, rfl, rfl⟩
  have ht0Info := hShapeEach t0 ht0Mem
  have haxGe : decide (2 >= t0.shape.length) = false := by rw [ht0Info.1]; rfl
  have hcompat : (ls.all fun t =>
      t.shape.length == t0.shape.length && t.shape.all (· > 0) &&
      (List.range t0.shape.length).all fun i => i == 2 || t.shape.getD i 0 == t0.shape.getD i 0) = true := by
    rw [List.all_eq_true]; intro t ht
    have hti := hShapeEach t ht
    simp only [ht0Info.1, hti.1, hti.2.1, beq_self_eq_true, Bool.and_self, Bool.true_and,
      List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq]
    intro i hi
    rcases i with _ | (_ | (_ | (_ | i)))
    · exact Or.inr (by rw [hti.2.2.1, ht0Info.2.2.1])
    · exact Or.inr (by rw [hti.2.2.2.1, ht0Info.2.2.2.1])
    · exact Or.inl rfl
    · exact Or.inr (by rw [hti.2.2.2.2, ht0Info.2.2.2.2])
    · omega
  have hfoldAdd : ∀ (init : Nat) (xs : List (TensorVal UInt16)),
      xs.foldl (fun acc t => acc + t.shape.getD 2 0) init = init + xs.foldl (fun acc t => acc + t.shape.getD 2 0) 0 := by
    intro init xs
    induction xs generalizing init with
    | nil => simp
    | cons a as iha => simp only [List.foldl_cons, Nat.zero_add]; rw [iha, iha (a.shape.getD 2 0)]; omega
  have hSumLs : ls.foldl (fun acc t => acc + t.shape.getD 2 0) 0 = pre.length + d + post.length := by
    simp only [ls, List.foldl_append, List.foldl_cons, List.foldl_nil, hxSh]
    rw [hfoldAdd _ post, hSumRows pre hPreSh, hSumRows post hPostSh]; rfl
  have houtSh : ((List.range t0.shape.length).map fun i =>
      if i == 2 then pre.length + d + post.length else t0.shape.getD i 0) =
      [1, c, pre.length + d + post.length, w] := by
    rw [ht0Info.1]
    change [t0.shape.getD 0 0, t0.shape.getD 1 0, pre.length + d + post.length, t0.shape.getD 3 0] = _
    rw [ht0Info.2.2.1, ht0Info.2.2.2.1, ht0Info.2.2.2.2]
  have hn0 : 0 < shapeProd t0.shape := shapeProd_pos _ ((list_all_pos_iff _).mp ht0Info.2.1)
  let y : TensorVal UInt16 := {
    shape := [1, c, pre.length + d + post.length, w]
    data := fun outIdx =>
      let outCoords := unflatten [1, c, pre.length + d + post.length, w] outIdx.val
      let axCoord := outCoords.getD 2 0
      match concatLookup 2 ls axCoord with
      | some (srcT, localAx) =>
        let inCoords := (List.range 4).map fun i =>
          if i == 2 then localAx else outCoords.getD i 0
        let fIdx := flatIndex srcT.shape inCoords
        if hlt : fIdx < shapeProd srcT.shape then srcT.data ⟨fIdx, hlt⟩
        else t0.data ⟨0, hn0⟩
      | none => t0.data ⟨0, hn0⟩
  }
  have hev : evalConcat 2 ls = some y := by
    rw [hlsCons]; unfold evalConcat
    simp only [ht0Info.2.1, Bool.not_true, haxGe, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      ← hlsCons, hcompat, hSumLs, houtSh, hn0, ↓reduceDIte]
    apply congrArg some
    apply tensorVal_ext (by dsimp only [y]; rw [← hlsCons, hSumLs, houtSh])
    intro idx hidx
    dsimp only [y]
    simp only [ht0Info.1]
    cases hcl : concatLookup 2 ls ((unflatten [1, c, pre.length + d + post.length, w] idx).getD 2 0) <;> rfl
  have hLookupUnit : ∀ (xs : List (TensorVal UInt16)),
      (∀ t ∈ xs, t.shape = [1, c, 1, w]) →
      ∀ (r : Nat) (hr : r < xs.length), concatLookup 2 xs r = some (xs[r], 0) := by
    intro xs
    induction xs with
    | nil => intro _ _ hr; cases hr
    | cons a as iha =>
      intro hxs r hr
      have ha := hxs a (List.mem_cons_self ..)
      unfold concatLookup
      cases r with
      | zero => simp [ha]
      | succ r =>
        simp only [ha, List.getD_cons_succ, List.getD_cons_zero]
        have hnot : ¬ (r + 1 < 1) := by omega
        simp only [hnot, ↓reduceIte, Nat.add_sub_cancel]
        exact iha (fun u hu => hxs u (List.mem_cons_of_mem a hu)) r (Nat.lt_of_succ_lt_succ hr)
  refine ⟨y, hev, rfl, fun ch row col hch hrow hcol => ?_⟩
  have hyPos : ∀ dim ∈ [1, c, pre.length + d + post.length, w], dim > 0 := by
    intro dim hdim; simp only [List.mem_cons, List.not_mem_nil, or_false] at hdim
    rcases hdim with rfl | rfl | rfl | rfl <;> omega
  have hvcY := validCoords_4D hch hrow hcol
  rw [tensorAtCoords_of_valid y [0, ch, row, col] hvcY]
  dsimp only [y]
  rw [unflatten_flatIndex_of_validCoords hyPos hvcY]
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  have hcl : concatLookup 2 ls row =
      if hlt1 : row < pre.length then some (pre[row]'hlt1, 0)
      else if hlt2 : row < pre.length + d then some (x, row - pre.length)
      else some (post[row - (pre.length + d)]'(by omega), 0) := by
    dsimp only [ls]
    rw [concatLookup_append, concatLookup_append]
    have hsp1 : (pre ++ [x]).foldl (fun acc t => acc + t.shape.getD 2 0) 0 = pre.length + d := by
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, hxSh, hSumRows pre hPreSh]; rfl
    rw [hsp1, hSumRows pre hPreSh]
    by_cases h1 : row < pre.length
    · have h12 : row < pre.length + d := by omega
      simp only [h1, h12, ↓reduceIte, ↓reduceDIte, hLookupUnit pre hPreSh row h1]
    · by_cases h2 : row < pre.length + d
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte, concatLookup, hxSh, List.getD_cons_succ, List.getD_cons_zero]
        have hsub : row - pre.length < d := by omega
        simp [hsub]
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte, hLookupUnit post hPostSh (row - (pre.length + d)) (by omega)]
  rw [hcl]
  by_cases h1 : row < pre.length
  · simp only [h1, ↓reduceDIte]
    have hshP := hPreSh (pre[row]'h1) (List.getElem_mem h1)
    have hvcP : ValidCoords (pre[row]'h1).shape [0, ch, 0, col] := hshP ▸ validCoords_4D hch Nat.zero_lt_one hcol
    have hInEq : ((List.range 4).map fun i => if i == 2 then 0 else [0, ch, row, col].getD i 0) = [0, ch, 0, col] := rfl
    rw [hInEq, dite_eq_left (flatIndex_lt_of_validCoords hvcP), tensorAtCoords_of_valid _ _ hvcP]
  · by_cases h2 : row < pre.length + d
    · simp only [h1, h2, ↓reduceDIte]
      have hvcX : ValidCoords x.shape [0, ch, row - pre.length, col] := hxSh ▸ validCoords_4D hch (by omega) hcol
      have hInEq : ((List.range 4).map fun i => if i == 2 then row - pre.length else [0, ch, row, col].getD i 0) = [0, ch, row - pre.length, col] := rfl
      rw [hInEq, dite_eq_left (flatIndex_lt_of_validCoords hvcX), tensorAtCoords_of_valid _ _ hvcX]
    · simp only [h1, h2, ↓reduceDIte]
      have hidx : row - (pre.length + d) < post.length := by omega
      have hshQ := hPostSh (post[row - (pre.length + d)]'hidx) (List.getElem_mem hidx)
      have hvcQ : ValidCoords (post[row - (pre.length + d)]'hidx).shape [0, ch, 0, col] := hshQ ▸ validCoords_4D hch Nat.zero_lt_one hcol
      have hInEq : ((List.range 4).map fun i => if i == 2 then 0 else [0, ch, row, col].getD i 0) = [0, ch, 0, col] := rfl
      rw [hInEq, dite_eq_left (flatIndex_lt_of_validCoords hvcQ), tensorAtCoords_of_valid _ _ hvcQ]

private theorem lowerAxis2PadSteps_sound_sem (c d w pBefore pAfter : Nat) (mode : PadMode) (constValBits : UInt16)
    (hc : c > 0) (hd : d > 0) (hw : w > 0)
    (hrefl : mode = .reflect → pBefore < d ∧ pAfter < d) :
    let steps := lowerAxis2PadSteps .fp16 c d w pBefore pAfter mode constValBits
    Wave5StepsScoped steps ∧
    ∀ (target : Target) (x : TensorVal UInt16) (env : Env UInt16),
      x.shape = [1, c, d, w] → env 0 = some x →
      ∃ y, evalGraphOutputs coreFp16Sem (mkWave5CoreGraph target { shape := #[1, c, d, w], dtype := .fp16 } steps) env = some [y] ∧
        y.shape = [1, c, pBefore + d + pAfter, w] ∧
        ∀ ch row col, ch < c → row < pBefore + d + pAfter → col < w →
          tensorAtCoords? y [0, ch, row, col] =
            padAxis2SpecElem x d pBefore mode constValBits ch row col := by
  dsimp only
  unfold lowerAxis2PadSteps appendAxis2PadSteps
  by_cases hzero : (pBefore == 0 && pAfter == 0) = true
  · simp only [hzero, ↓reduceIte]
    have hpB0 : pBefore = 0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hzero; exact hzero.1
    have hpA0 : pAfter = 0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hzero; exact hzero.2
    refine ⟨(fun _ hk => by cases hk), fun target x env hxSh hEnv0 => ?_⟩
    refine ⟨x, ?_, by rw [hxSh, hpB0, hpA0]; simp, fun ch row col hch hrow hcol => ?_⟩
    · simp [evalGraphOutputs, evalGraph, mkWave5CoreGraph,
        inputShapesMatch, hEnv0, hxSh, evalNodes, lookupAll]
    · rw [hpB0, hpA0] at hrow
      rw [hpB0]
      simp only [Nat.zero_add, Nat.add_zero] at hrow
      unfold padAxis2SpecElem
      simp [hrow]
  · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
    cases mode with
    | constant =>
      dsimp only
      by_cases hd1 : d > 1
      · -- 3 steps: slice r0 -> linearAct cfill -> concat 2
        simp only [hd1, ↓reduceIte, Array.size_push, List.size_toArray, List.length_nil, Nat.zero_add]
        have hScoped : Wave5StepsScoped (#[
            { suffix := joinSuffix "" "r0", op := .slice #[0, 0, 0, 0] #[1, c, 1, w] #[1, 1, 1, 1], inputRefs := #[0], outTy := { shape := #[1, c, 1, w], dtype := .fp16 } },
            { suffix := joinSuffix "" "cfill", op := .elemUnary (.linearAct f16PosZero constValBits), inputRefs := #[1], outTy := { shape := #[1, c, 1, w], dtype := .fp16 } },
            { suffix := "", op := .concat 2, inputRefs := Array.replicate pBefore 2 ++ #[0] ++ Array.replicate pAfter 2, outTy := { shape := #[1, c, pBefore + d + pAfter, w], dtype := .fp16 } }]) := by
          intro k hk r hr
          rcases k with _ | (_ | (_ | k))
          · simp at hr; omega
          · simp at hr; omega
          · simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
              Array.toList_append, Array.toList_replicate, List.mem_append, List.mem_singleton] at hr
            rcases hr with (h1 | rfl) | h3
            · rw [List.eq_of_mem_replicate h1]; omega
            · omega
            · rw [List.eq_of_mem_replicate h3]; omega
          · simp at hk; omega
        refine ⟨hScoped, fun target x env hxSh hEnv0 => ?_⟩
        obtain ⟨r0, hr0Ev, hr0Sh, hr0At⟩ := evalSlice_row_4D hc hd hw hd x hxSh
        obtain ⟨cf, hcfEv, hcfSh, hcfAt⟩ := evalCoreFp16_linearAct_4D c w hc hw constValBits r0 hr0Sh
        obtain ⟨y, hyEv, hySh, hyAt⟩ := evalConcat_axis2_pad hc hd hw
          (List.replicate pBefore cf) (List.replicate pAfter cf) x hxSh
          (fun t ht => by rw [List.eq_of_mem_replicate ht]; exact hcfSh)
          (fun t ht => by rw [List.eq_of_mem_replicate ht]; exact hcfSh)
        have hSlNode : coreFp16Sem.evalOp (.slice #[0, 0, 0, 0] #[1, c, 1, w] #[1, 1, 1, 1]) [x] [{ shape := #[1, c, 1, w], dtype := .fp16 }] = some [r0] := by
          rw [coreFp16Sem_viewLawful.slice_law _ _ _ _ _ _ rfl, hr0Ev]; rfl
        have hCatNode : coreFp16Sem.evalOp (.concat 2) (List.replicate pBefore cf ++ [x] ++ List.replicate pAfter cf)
            [{ shape := #[1, c, pBefore + d + pAfter, w], dtype := .fp16 }] = some [y] := by
          rw [coreFp16Sem_viewLawful.concat_law _ _ _ _ rfl, hyEv]; rfl
        have hLookCat : lookupAll (Env.set (Env.set env 1 r0) 2 cf)
            (Array.replicate pBefore 2 ++ #[0] ++ Array.replicate pAfter 2).toList =
            some (List.replicate pBefore cf ++ [x] ++ List.replicate pAfter cf) := by
          have hApp : ∀ (e : Env UInt16) (l1 l2 : List ValueId) (v1 v2 : List (TensorVal UInt16)),
              lookupAll e l1 = some v1 → lookupAll e l2 = some v2 → lookupAll e (l1 ++ l2) = some (v1 ++ v2) := by
            intro e l1
            induction l1 with
            | nil => intro _ v1 _ h1 h2; cases h1; exact h2
            | cons a as iha =>
              intro l2 v1 v2 h1 h2
              simp only [lookupAll] at h1
              cases ha : e a with
              | none => simp [ha] at h1
              | some va =>
                simp only [ha] at h1
                cases hrec : lookupAll e as with
                | none => simp [hrec] at h1
                | some vas =>
                  simp only [hrec, Option.some.injEq] at h1
                  subst h1
                  simp [lookupAll, ha, iha l2 vas v2 hrec h2]
          simp only [Array.toList_append, Array.toList_replicate]
          apply hApp _ _ _ _ _ _ (lookupAll_replicate _ 2 cf (by simp [Env.set]) pAfter)
          apply hApp _ _ _ _ _ (lookupAll_replicate _ 2 cf (by simp [Env.set]) pBefore)
          simp [lookupAll, Env.set, hEnv0]
        refine ⟨y, ?_, by simpa using hySh, fun ch row col hch hrow hcol => ?_⟩
        · change evalGraphOutputs coreFp16Sem (mkWave5CoreGraph target { shape := #[1, c, d, w], dtype := .fp16 }
            #[{ suffix := joinSuffix "" "r0", op := .slice #[0, 0, 0, 0] #[1, c, 1, w] #[1, 1, 1, 1], inputRefs := #[0], outTy := { shape := #[1, c, 1, w], dtype := .fp16 } },
              { suffix := joinSuffix "" "cfill", op := .elemUnary (.linearAct f16PosZero constValBits), inputRefs := #[1], outTy := { shape := #[1, c, 1, w], dtype := .fp16 } },
              { suffix := "", op := .concat 2, inputRefs := Array.replicate pBefore 2 ++ #[0] ++ Array.replicate pAfter 2, outTy := { shape := #[1, c, pBefore + d + pAfter, w], dtype := .fp16 } }]) env = some [y]
          have hInM : inputShapesMatch env
              (mkWave5CoreGraph target { shape := #[1, c, d, w], dtype := .fp16 }
                #[{ suffix := joinSuffix "" "r0", op := .slice #[0, 0, 0, 0] #[1, c, 1, w] #[1, 1, 1, 1], inputRefs := #[0], outTy := { shape := #[1, c, 1, w], dtype := .fp16 } },
                  { suffix := joinSuffix "" "cfill", op := .elemUnary (.linearAct f16PosZero constValBits), inputRefs := #[1], outTy := { shape := #[1, c, 1, w], dtype := .fp16 } },
                  { suffix := "", op := .concat 2, inputRefs := Array.replicate pBefore 2 ++ #[0] ++ Array.replicate pAfter 2, outTy := { shape := #[1, c, pBefore + d + pAfter, w], dtype := .fp16 } }]).inputs.toList = true := by
            simp [mkWave5CoreGraph, inputShapesMatch, hEnv0, hxSh]
          unfold evalGraphOutputs evalGraph
          simp only [hInM, ↓reduceIte]
          simp only [mkWave5CoreGraph, Array.toList_ofFn, List.size_toArray, List.length_cons,
            List.length_nil, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
          rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0]) hSlNode hr0Sh]
          rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hcfEv hcfSh]
          rw [evalNodes_cons_step rfl hLookCat hCatNode (by simpa using hySh)]
          simp [evalNodes, lookupAll, Env.set]
        · have hy := hyAt ch row col hch (by simpa using hrow) hcol
          rw [hy]
          unfold padAxis2SpecElem
          by_cases h1 : row < pBefore
          · simp only [List.length_replicate, h1, ↓reduceDIte, ↓reduceIte, List.getElem_replicate,
              hcfAt ch col hch hcol, hr0At ch col hch hcol]
          · by_cases h2 : row < pBefore + d
            · simp only [List.length_replicate, h1, h2, ↓reduceDIte, ↓reduceIte]
            · simp only [List.length_replicate, h1, h2, ↓reduceDIte, ↓reduceIte, List.getElem_replicate,
                hcfAt ch col hch hcol, hr0At ch col hch hcol]
      · -- d = 1: 2 steps: linearAct cfill -> concat 2
        have hdEq1 : d = 1 := by omega
        subst hdEq1
        simp only [hd1, ↓reduceIte, Array.size_push, List.size_toArray, List.length_nil, Nat.zero_add]
        have hScoped : Wave5StepsScoped (#[
            { suffix := joinSuffix "" "cfill", op := .elemUnary (.linearAct f16PosZero constValBits), inputRefs := #[0], outTy := { shape := #[1, c, 1, w], dtype := .fp16 } },
            { suffix := "", op := .concat 2, inputRefs := Array.replicate pBefore 1 ++ #[0] ++ Array.replicate pAfter 1, outTy := { shape := #[1, c, pBefore + 1 + pAfter, w], dtype := .fp16 } }]) := by
          intro k hk r hr
          rcases k with _ | (_ | k)
          · simp at hr; omega
          · simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
              Array.toList_append, Array.toList_replicate, List.mem_append, List.mem_singleton] at hr
            rcases hr with (h1 | rfl) | h3
            · rw [List.eq_of_mem_replicate h1]; omega
            · omega
            · rw [List.eq_of_mem_replicate h3]; omega
          · simp at hk; omega
        refine ⟨hScoped, fun target x env hxSh hEnv0 => ?_⟩
        obtain ⟨cf, hcfEv, hcfSh, hcfAt⟩ := evalCoreFp16_linearAct_4D c w hc hw constValBits x hxSh
        obtain ⟨y, hyEv, hySh, hyAt⟩ := evalConcat_axis2_pad hc Nat.zero_lt_one hw
          (List.replicate pBefore cf) (List.replicate pAfter cf) x hxSh
          (fun t ht => by rw [List.eq_of_mem_replicate ht]; exact hcfSh)
          (fun t ht => by rw [List.eq_of_mem_replicate ht]; exact hcfSh)
        have hCatNode : coreFp16Sem.evalOp (.concat 2) (List.replicate pBefore cf ++ [x] ++ List.replicate pAfter cf)
            [{ shape := #[1, c, pBefore + 1 + pAfter, w], dtype := .fp16 }] = some [y] := by
          rw [coreFp16Sem_viewLawful.concat_law _ _ _ _ rfl, hyEv]; rfl
        have hLookCat : lookupAll (Env.set env 1 cf)
            (Array.replicate pBefore 1 ++ #[0] ++ Array.replicate pAfter 1).toList =
            some (List.replicate pBefore cf ++ [x] ++ List.replicate pAfter cf) := by
          have hApp : ∀ (e : Env UInt16) (l1 l2 : List ValueId) (v1 v2 : List (TensorVal UInt16)),
              lookupAll e l1 = some v1 → lookupAll e l2 = some v2 → lookupAll e (l1 ++ l2) = some (v1 ++ v2) := by
            intro e l1
            induction l1 with
            | nil => intro _ v1 _ h1 h2; cases h1; exact h2
            | cons a as iha =>
              intro l2 v1 v2 h1 h2
              simp only [lookupAll] at h1
              cases ha : e a with
              | none => simp [ha] at h1
              | some va =>
                simp only [ha] at h1
                cases hrec : lookupAll e as with
                | none => simp [hrec] at h1
                | some vas =>
                  simp only [hrec, Option.some.injEq] at h1; subst h1
                  simp [lookupAll, ha, iha l2 vas v2 hrec h2]
          simp only [Array.toList_append, Array.toList_replicate]
          apply hApp _ _ _ _ _ _ (lookupAll_replicate _ 1 cf (by simp [Env.set]) pAfter)
          apply hApp _ _ _ _ _ (lookupAll_replicate _ 1 cf (by simp [Env.set]) pBefore)
          simp [lookupAll, Env.set, hEnv0]
        refine ⟨y, ?_, by simpa using hySh, fun ch row col hch hrow hcol => ?_⟩
        · change evalGraphOutputs coreFp16Sem (mkWave5CoreGraph target { shape := #[1, c, 1, w], dtype := .fp16 }
            #[{ suffix := joinSuffix "" "cfill", op := .elemUnary (.linearAct f16PosZero constValBits), inputRefs := #[0], outTy := { shape := #[1, c, 1, w], dtype := .fp16 } },
              { suffix := "", op := .concat 2, inputRefs := Array.replicate pBefore 1 ++ #[0] ++ Array.replicate pAfter 1, outTy := { shape := #[1, c, pBefore + 1 + pAfter, w], dtype := .fp16 } }]) env = some [y]
          have hInM : inputShapesMatch env
              (mkWave5CoreGraph target { shape := #[1, c, 1, w], dtype := .fp16 }
                #[{ suffix := joinSuffix "" "cfill", op := .elemUnary (.linearAct f16PosZero constValBits), inputRefs := #[0], outTy := { shape := #[1, c, 1, w], dtype := .fp16 } },
                  { suffix := "", op := .concat 2, inputRefs := Array.replicate pBefore 1 ++ #[0] ++ Array.replicate pAfter 1, outTy := { shape := #[1, c, pBefore + 1 + pAfter, w], dtype := .fp16 } }]).inputs.toList = true := by
            simp [mkWave5CoreGraph, inputShapesMatch, hEnv0, hxSh]
          unfold evalGraphOutputs evalGraph
          simp only [hInM, ↓reduceIte]
          simp only [mkWave5CoreGraph, Array.toList_ofFn, List.size_toArray, List.length_cons,
            List.length_nil, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
          rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0]) hcfEv hcfSh]
          rw [evalNodes_cons_step rfl hLookCat hCatNode (by simpa using hySh)]
          simp [evalNodes, lookupAll, Env.set]
        · have hy := hyAt ch row col hch (by simpa using hrow) hcol
          rw [hy]; unfold padAxis2SpecElem
          by_cases h1 : row < pBefore
          · simp only [List.length_replicate, h1, ↓reduceDIte, ↓reduceIte, List.getElem_replicate,
              hcfAt ch col hch hcol]
          · by_cases h2 : row < pBefore + 1
            · simp only [List.length_replicate, h1, h2, ↓reduceDIte, ↓reduceIte]
            · simp only [List.length_replicate, h1, h2, ↓reduceDIte, ↓reduceIte, List.getElem_replicate,
                hcfAt ch col hch hcol]
    | edge =>
      dsimp only
      have hAppLook : ∀ (e : Env UInt16) (l1 l2 : List ValueId) (v1 v2 : List (TensorVal UInt16)),
          lookupAll e l1 = some v1 → lookupAll e l2 = some v2 → lookupAll e (l1 ++ l2) = some (v1 ++ v2) := by
        intro e l1
        induction l1 with
        | nil => intro _ v1 _ h1 h2; cases h1; exact h2
        | cons a as iha =>
          intro l2 v1 v2 h1 h2; simp only [lookupAll] at h1
          cases ha : e a with
          | none => simp [ha] at h1
          | some va =>
            simp only [ha] at h1
            cases hrec : lookupAll e as with
            | none => simp [hrec] at h1
            | some vas =>
              simp only [hrec, Option.some.injEq] at h1; subst h1
              simp [lookupAll, ha, iha l2 vas v2 hrec h2]
      by_cases hd1 : d > 1
      · by_cases hpB : pBefore > 0
        · by_cases hpA : pAfter > 0
          · -- top + bot + concat
            simp only [hpB, hpA, hd1, ↓reduceIte, Array.size_push, List.size_toArray, List.length_nil, Nat.zero_add]
            have hScoped : Wave5StepsScoped (#[
                { suffix := joinSuffix "" "top", op := .slice #[0, 0, 0, 0] #[1, c, 1, w] #[1, 1, 1, 1], inputRefs := #[0], outTy := { shape := #[1, c, 1, w], dtype := .fp16 } },
                { suffix := joinSuffix "" "bot", op := .slice #[0, 0, d - 1, 0] #[1, c, d, w] #[1, 1, 1, 1], inputRefs := #[0], outTy := { shape := #[1, c, 1, w], dtype := .fp16 } },
                { suffix := "", op := .concat 2, inputRefs := Array.replicate pBefore 1 ++ #[0] ++ Array.replicate pAfter 2, outTy := { shape := #[1, c, pBefore + d + pAfter, w], dtype := .fp16 } }]) := by
              intro k hk r hr
              rcases k with _ | (_ | (_ | k))
              · simp at hr; omega
              · simp at hr; omega
              · simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
                  Array.toList_append, Array.toList_replicate, List.mem_append, List.mem_singleton] at hr
                rcases hr with (h1 | rfl) | h3
                · rw [List.eq_of_mem_replicate h1]; omega
                · omega
                · rw [List.eq_of_mem_replicate h3]; omega
              · simp at hk; omega
            refine ⟨hScoped, fun target x env hxSh hEnv0 => ?_⟩
            obtain ⟨tTop, htTopEv, htTopSh, htTopAt⟩ := evalSlice_row_4D hc hd hw hd x hxSh
            obtain ⟨tBot, htBotEv, htBotSh, htBotAt⟩ := evalSlice_row_4D hc hd hw (show d - 1 < d by omega) x hxSh
            rw [show d - 1 + 1 = d by omega] at htBotEv
            obtain ⟨y, hyEv, hySh, hyAt⟩ := evalConcat_axis2_pad hc hd hw
              (List.replicate pBefore tTop) (List.replicate pAfter tBot) x hxSh
              (fun t ht => by rw [List.eq_of_mem_replicate ht]; exact htTopSh)
              (fun t ht => by rw [List.eq_of_mem_replicate ht]; exact htBotSh)
            have hN1 : coreFp16Sem.evalOp (.slice #[0, 0, 0, 0] #[1, c, 1, w] #[1, 1, 1, 1]) [x] [{ shape := #[1, c, 1, w], dtype := .fp16 }] = some [tTop] := by
              rw [coreFp16Sem_viewLawful.slice_law _ _ _ _ _ _ rfl, htTopEv]; rfl
            have hN2 : coreFp16Sem.evalOp (.slice #[0, 0, d - 1, 0] #[1, c, d, w] #[1, 1, 1, 1]) [x] [{ shape := #[1, c, 1, w], dtype := .fp16 }] = some [tBot] := by
              rw [coreFp16Sem_viewLawful.slice_law _ _ _ _ _ _ rfl, htBotEv]; rfl
            have hN3 : coreFp16Sem.evalOp (.concat 2) (List.replicate pBefore tTop ++ [x] ++ List.replicate pAfter tBot)
                [{ shape := #[1, c, pBefore + d + pAfter, w], dtype := .fp16 }] = some [y] := by
              rw [coreFp16Sem_viewLawful.concat_law _ _ _ _ rfl, hyEv]; rfl
            have hLookCat : lookupAll (Env.set (Env.set env 1 tTop) 2 tBot)
                (Array.replicate pBefore 1 ++ #[0] ++ Array.replicate pAfter 2).toList =
                some (List.replicate pBefore tTop ++ [x] ++ List.replicate pAfter tBot) := by
              simp only [Array.toList_append, Array.toList_replicate]
              apply hAppLook _ _ _ _ _ _ (lookupAll_replicate _ 2 tBot (by simp [Env.set]) pAfter)
              apply hAppLook _ _ _ _ _ (lookupAll_replicate _ 1 tTop (by simp [Env.set]) pBefore)
              simp [lookupAll, Env.set, hEnv0]
            refine ⟨y, ?_, by simpa using hySh, fun ch row col hch hrow hcol => ?_⟩
            · change evalGraphOutputs coreFp16Sem (mkWave5CoreGraph target { shape := #[1, c, d, w], dtype := .fp16 }
                #[{ suffix := joinSuffix "" "top", op := .slice #[0, 0, 0, 0] #[1, c, 1, w] #[1, 1, 1, 1], inputRefs := #[0], outTy := { shape := #[1, c, 1, w], dtype := .fp16 } },
                  { suffix := joinSuffix "" "bot", op := .slice #[0, 0, d - 1, 0] #[1, c, d, w] #[1, 1, 1, 1], inputRefs := #[0], outTy := { shape := #[1, c, 1, w], dtype := .fp16 } },
                  { suffix := "", op := .concat 2, inputRefs := Array.replicate pBefore 1 ++ #[0] ++ Array.replicate pAfter 2, outTy := { shape := #[1, c, pBefore + d + pAfter, w], dtype := .fp16 } }]) env = some [y]
              have hInM : inputShapesMatch env
                  (mkWave5CoreGraph target { shape := #[1, c, d, w], dtype := .fp16 }
                    #[{ suffix := joinSuffix "" "top", op := .slice #[0, 0, 0, 0] #[1, c, 1, w] #[1, 1, 1, 1], inputRefs := #[0], outTy := { shape := #[1, c, 1, w], dtype := .fp16 } },
                      { suffix := joinSuffix "" "bot", op := .slice #[0, 0, d - 1, 0] #[1, c, d, w] #[1, 1, 1, 1], inputRefs := #[0], outTy := { shape := #[1, c, 1, w], dtype := .fp16 } },
                      { suffix := "", op := .concat 2, inputRefs := Array.replicate pBefore 1 ++ #[0] ++ Array.replicate pAfter 2, outTy := { shape := #[1, c, pBefore + d + pAfter, w], dtype := .fp16 } }]).inputs.toList = true := by
                simp [mkWave5CoreGraph, inputShapesMatch, hEnv0, hxSh]
              unfold evalGraphOutputs evalGraph
              simp only [hInM, ↓reduceIte]
              simp only [mkWave5CoreGraph, Array.toList_ofFn, List.size_toArray, List.length_cons,
                List.length_nil, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
              rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0]) hN1 htTopSh]
              rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set, hEnv0]) hN2 htBotSh]
              rw [evalNodes_cons_step rfl hLookCat hN3 (by simpa using hySh)]
              simp [evalNodes, lookupAll, Env.set]
            · rw [hyAt ch row col hch (by simpa using hrow) hcol]; unfold padAxis2SpecElem
              by_cases h1 : row < pBefore
              · simp [h1, htTopAt ch col hch hcol]
              · by_cases h2 : row < pBefore + d
                · simp [h1, h2]
                · simp [h1, h2, htBotAt ch col hch hcol]
          · -- pBefore > 0, pAfter = 0: top + concat
            have hpA0 : pAfter = 0 := by omega
            subst hpA0
            simp only [hpB, hpA, hd1, ↓reduceIte, Array.size_push, List.size_toArray, List.length_nil, Nat.zero_add]
            have hScoped : Wave5StepsScoped (#[
                { suffix := joinSuffix "" "top", op := .slice #[0, 0, 0, 0] #[1, c, 1, w] #[1, 1, 1, 1], inputRefs := #[0], outTy := { shape := #[1, c, 1, w], dtype := .fp16 } },
                { suffix := "", op := .concat 2, inputRefs := Array.replicate pBefore 1 ++ #[0] ++ #[], outTy := { shape := #[1, c, pBefore + d + 0, w], dtype := .fp16 } }]) := by
              intro k hk r hr
              rcases k with _ | (_ | k)
              · simp at hr; omega
              · simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
                  Array.toList_append, Array.toList_replicate, List.mem_append, List.mem_singleton,
                  List.not_mem_nil, or_false] at hr
                rcases hr with h1 | rfl
                · rw [List.eq_of_mem_replicate h1]; omega
                · omega
              · simp at hk; omega
            refine ⟨hScoped, fun target x env hxSh hEnv0 => ?_⟩
            obtain ⟨tTop, htTopEv, htTopSh, htTopAt⟩ := evalSlice_row_4D hc hd hw hd x hxSh
            obtain ⟨y, hyEv, hySh, hyAt⟩ := evalConcat_axis2_pad hc hd hw
              (List.replicate pBefore tTop) [] x hxSh
              (fun t ht => by rw [List.eq_of_mem_replicate ht]; exact htTopSh)
              (fun _ ht => by cases ht)
            have hN1 : coreFp16Sem.evalOp (.slice #[0, 0, 0, 0] #[1, c, 1, w] #[1, 1, 1, 1]) [x] [{ shape := #[1, c, 1, w], dtype := .fp16 }] = some [tTop] := by
              rw [coreFp16Sem_viewLawful.slice_law _ _ _ _ _ _ rfl, htTopEv]; rfl
            have hN2 : coreFp16Sem.evalOp (.concat 2) (List.replicate pBefore tTop ++ [x] ++ [])
                [{ shape := #[1, c, pBefore + d + 0, w], dtype := .fp16 }] = some [y] := by
              rw [coreFp16Sem_viewLawful.concat_law _ _ _ _ rfl, hyEv]; rfl
            have hLookCat : lookupAll (Env.set env 1 tTop)
                (Array.replicate pBefore 1 ++ #[0] ++ #[]).toList =
                some (List.replicate pBefore tTop ++ [x] ++ []) := by
              simp only [Array.toList_append, Array.toList_replicate, List.append_nil]
              apply hAppLook _ _ _ _ _ (lookupAll_replicate _ 1 tTop (by simp [Env.set]) pBefore)
              simp [lookupAll, Env.set, hEnv0]
            refine ⟨y, ?_, by simpa using hySh, fun ch row col hch hrow hcol => ?_⟩
            · change evalGraphOutputs coreFp16Sem (mkWave5CoreGraph target { shape := #[1, c, d, w], dtype := .fp16 }
                #[{ suffix := joinSuffix "" "top", op := .slice #[0, 0, 0, 0] #[1, c, 1, w] #[1, 1, 1, 1], inputRefs := #[0], outTy := { shape := #[1, c, 1, w], dtype := .fp16 } },
                  { suffix := "", op := .concat 2, inputRefs := Array.replicate pBefore 1 ++ #[0] ++ #[], outTy := { shape := #[1, c, pBefore + d + 0, w], dtype := .fp16 } }]) env = some [y]
              have hInM : inputShapesMatch env
                  (mkWave5CoreGraph target { shape := #[1, c, d, w], dtype := .fp16 }
                    #[{ suffix := joinSuffix "" "top", op := .slice #[0, 0, 0, 0] #[1, c, 1, w] #[1, 1, 1, 1], inputRefs := #[0], outTy := { shape := #[1, c, 1, w], dtype := .fp16 } },
                      { suffix := "", op := .concat 2, inputRefs := Array.replicate pBefore 1 ++ #[0] ++ #[], outTy := { shape := #[1, c, pBefore + d + 0, w], dtype := .fp16 } }]).inputs.toList = true := by
                simp [mkWave5CoreGraph, inputShapesMatch, hEnv0, hxSh]
              unfold evalGraphOutputs evalGraph
              simp only [hInM, ↓reduceIte]
              simp only [mkWave5CoreGraph, Array.toList_ofFn, List.size_toArray, List.length_cons,
                List.length_nil, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
              rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0]) hN1 htTopSh]
              rw [evalNodes_cons_step rfl hLookCat hN2 (by simpa using hySh)]
              simp [evalNodes, lookupAll, Env.set]
            · rw [hyAt ch row col hch (by simpa using hrow) hcol]; unfold padAxis2SpecElem
              by_cases h1 : row < pBefore
              · simp [h1, htTopAt ch col hch hcol]
              · have h2 : row < pBefore + d := by omega
                simp [h1, h2]
        · -- pBefore = 0, pAfter > 0: bot + concat
          have hpB0 : pBefore = 0 := by omega
          have hpA : pAfter > 0 := by
            simp only [Bool.and_eq_true, beq_iff_eq] at hzero; omega
          subst hpB0
          simp only [hpB, hpA, hd1, ↓reduceIte, Array.size_push, List.size_toArray, List.length_nil, Nat.zero_add]
          have hScoped : Wave5StepsScoped (#[
              { suffix := joinSuffix "" "bot", op := .slice #[0, 0, d - 1, 0] #[1, c, d, w] #[1, 1, 1, 1], inputRefs := #[0], outTy := { shape := #[1, c, 1, w], dtype := .fp16 } },
              { suffix := "", op := .concat 2, inputRefs := #[] ++ #[0] ++ Array.replicate pAfter 1, outTy := { shape := #[1, c, d + pAfter, w], dtype := .fp16 } }]) := by
            intro k hk r hr
            rcases k with _ | (_ | k)
            · simp at hr; omega
            · simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
                Array.toList_append, Array.toList_replicate, List.mem_append, List.mem_singleton,
                List.not_mem_nil, false_or] at hr
              rcases hr with rfl | h3
              · omega
              · rw [List.eq_of_mem_replicate h3]; omega
            · simp at hk; omega
          refine ⟨hScoped, fun target x env hxSh hEnv0 => ?_⟩
          obtain ⟨tBot, htBotEv, htBotSh, htBotAt⟩ := evalSlice_row_4D hc hd hw (show d - 1 < d by omega) x hxSh
          rw [show d - 1 + 1 = d by omega] at htBotEv
          obtain ⟨y, hyEv, hySh, hyAt⟩ := evalConcat_axis2_pad hc hd hw
            [] (List.replicate pAfter tBot) x hxSh
            (fun _ ht => by cases ht)
            (fun t ht => by rw [List.eq_of_mem_replicate ht]; exact htBotSh)
          have hN1 : coreFp16Sem.evalOp (.slice #[0, 0, d - 1, 0] #[1, c, d, w] #[1, 1, 1, 1]) [x] [{ shape := #[1, c, 1, w], dtype := .fp16 }] = some [tBot] := by
            rw [coreFp16Sem_viewLawful.slice_law _ _ _ _ _ _ rfl, htBotEv]; rfl
          have hN2 : coreFp16Sem.evalOp (.concat 2) ([] ++ [x] ++ List.replicate pAfter tBot)
              [{ shape := #[1, c, d + pAfter, w], dtype := .fp16 }] = some [y] := by
            rw [coreFp16Sem_viewLawful.concat_law _ _ _ _ rfl, hyEv]; rfl
          have hLookCat : lookupAll (Env.set env 1 tBot)
              (#[] ++ #[0] ++ Array.replicate pAfter 1).toList =
              some ([] ++ [x] ++ List.replicate pAfter tBot) := by
            simp only [Array.toList_append, Array.toList_replicate, List.nil_append]
            apply hAppLook _ _ _ _ _ (by simp [lookupAll, Env.set, hEnv0])
              (lookupAll_replicate _ 1 tBot (by simp [Env.set]) pAfter)
          refine ⟨y, ?_, by simpa using hySh, fun ch row col hch hrow hcol => ?_⟩
          · change evalGraphOutputs coreFp16Sem (mkWave5CoreGraph target { shape := #[1, c, d, w], dtype := .fp16 }
              #[{ suffix := joinSuffix "" "bot", op := .slice #[0, 0, d - 1, 0] #[1, c, d, w] #[1, 1, 1, 1], inputRefs := #[0], outTy := { shape := #[1, c, 1, w], dtype := .fp16 } },
                { suffix := "", op := .concat 2, inputRefs := #[] ++ #[0] ++ Array.replicate pAfter 1, outTy := { shape := #[1, c, d + pAfter, w], dtype := .fp16 } }]) env = some [y]
            have hInM : inputShapesMatch env
                (mkWave5CoreGraph target { shape := #[1, c, d, w], dtype := .fp16 }
                  #[{ suffix := joinSuffix "" "bot", op := .slice #[0, 0, d - 1, 0] #[1, c, d, w] #[1, 1, 1, 1], inputRefs := #[0], outTy := { shape := #[1, c, 1, w], dtype := .fp16 } },
                    { suffix := "", op := .concat 2, inputRefs := #[] ++ #[0] ++ Array.replicate pAfter 1, outTy := { shape := #[1, c, d + pAfter, w], dtype := .fp16 } }]).inputs.toList = true := by
              simp [mkWave5CoreGraph, inputShapesMatch, hEnv0, hxSh]
            unfold evalGraphOutputs evalGraph
            simp only [hInM, ↓reduceIte]
            simp only [mkWave5CoreGraph, Array.toList_ofFn, List.size_toArray, List.length_cons,
              List.length_nil, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
            rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0]) hN1 htBotSh]
            rw [evalNodes_cons_step rfl hLookCat hN2 (by simpa using hySh)]
            simp [evalNodes, lookupAll, Env.set]
          · rw [hyAt ch row col hch (by simpa using hrow) hcol]; unfold padAxis2SpecElem
            by_cases h2 : row < d
            · simp [h2]
            · simp [h2, htBotAt ch col hch hcol]
      · -- d = 1 edge: single concat of (pBefore + 1 + pAfter) copies of %0
        have hdEq1 : d = 1 := by omega
        subst hdEq1
        simp only [hd1, ↓reduceIte]
        have hStepEq : (if pAfter > 0 then
            ((if pBefore > 0 then ((#[] : Array TypedCoreStep), Array.replicate pBefore 0) else (#[], #[])).fst, Array.replicate pAfter 0)
          else ((if pBefore > 0 then (#[], Array.replicate pBefore 0) else (#[], #[])).fst, #[])).fst = #[] := by
          by_cases h1 : pBefore > 0 <;> by_cases h2 : pAfter > 0 <;> simp [h1, h2]
        have hPreEq : (if pBefore > 0 then ((#[] : Array TypedCoreStep), Array.replicate pBefore 0) else (#[], #[])).snd =
            Array.replicate pBefore 0 := by
          by_cases h : pBefore > 0
          · simp only [h, ↓reduceIte]
          · have h0 : pBefore = 0 := by omega
            subst h0; rfl
        have hPostEq : (if pAfter > 0 then
            ((if pBefore > 0 then ((#[] : Array TypedCoreStep), Array.replicate pBefore 0) else (#[], #[])).fst, Array.replicate pAfter 0)
          else ((if pBefore > 0 then (#[], Array.replicate pBefore 0) else (#[], #[])).fst, #[])).snd =
            Array.replicate pAfter 0 := by
          by_cases h : pAfter > 0
          · simp only [h, ↓reduceIte]
          · have h0 : pAfter = 0 := by omega
            subst h0; simp only [h, ↓reduceIte]; rfl
        rw [hStepEq, hPreEq, hPostEq]
        have hScoped : Wave5StepsScoped (#[
            { suffix := "", op := .concat 2, inputRefs := Array.replicate pBefore 0 ++ #[0] ++ Array.replicate pAfter 0, outTy := { shape := #[1, c, pBefore + 1 + pAfter, w], dtype := .fp16 } }]) := by
          intro k hk r hr
          rcases k with _ | k
          · simp only [List.getElem_toArray, List.getElem_cons_zero, Array.toList_append,
              Array.toList_replicate, List.mem_append, List.mem_singleton] at hr
            rcases hr with (h1 | rfl) | h3
            · rw [List.eq_of_mem_replicate h1]; omega
            · omega
            · rw [List.eq_of_mem_replicate h3]; omega
          · simp at hk
        refine ⟨hScoped, fun target x env hxSh hEnv0 => ?_⟩
        obtain ⟨y, hyEv, hySh, hyAt⟩ := evalConcat_axis2_pad hc Nat.zero_lt_one hw
          (List.replicate pBefore x) (List.replicate pAfter x) x hxSh
          (fun t ht => by rw [List.eq_of_mem_replicate ht]; exact hxSh)
          (fun t ht => by rw [List.eq_of_mem_replicate ht]; exact hxSh)
        have hCatNode : coreFp16Sem.evalOp (.concat 2) (List.replicate pBefore x ++ [x] ++ List.replicate pAfter x)
            [{ shape := #[1, c, pBefore + 1 + pAfter, w], dtype := .fp16 }] = some [y] := by
          rw [coreFp16Sem_viewLawful.concat_law _ _ _ _ rfl, hyEv]; rfl
        have hLookCat : lookupAll env (Array.replicate pBefore 0 ++ #[0] ++ Array.replicate pAfter 0).toList =
            some (List.replicate pBefore x ++ [x] ++ List.replicate pAfter x) := by
          simp only [Array.toList_append, Array.toList_replicate]
          apply hAppLook _ _ _ _ _ _ (lookupAll_replicate env 0 x hEnv0 pAfter)
          apply hAppLook _ _ _ _ _ (lookupAll_replicate env 0 x hEnv0 pBefore)
          simp [lookupAll, hEnv0]
        refine ⟨y, ?_, by simpa using hySh, fun ch row col hch hrow hcol => ?_⟩
        · change evalGraphOutputs coreFp16Sem (mkWave5CoreGraph target { shape := #[1, c, 1, w], dtype := .fp16 }
            #[{ suffix := "", op := .concat 2, inputRefs := Array.replicate pBefore 0 ++ #[0] ++ Array.replicate pAfter 0, outTy := { shape := #[1, c, pBefore + 1 + pAfter, w], dtype := .fp16 } }]) env = some [y]
          have hInM : inputShapesMatch env
              (mkWave5CoreGraph target { shape := #[1, c, 1, w], dtype := .fp16 }
                #[{ suffix := "", op := .concat 2, inputRefs := Array.replicate pBefore 0 ++ #[0] ++ Array.replicate pAfter 0, outTy := { shape := #[1, c, pBefore + 1 + pAfter, w], dtype := .fp16 } }]).inputs.toList = true := by
            simp [mkWave5CoreGraph, inputShapesMatch, hEnv0, hxSh]
          unfold evalGraphOutputs evalGraph
          simp only [hInM, ↓reduceIte]
          simp only [mkWave5CoreGraph, Array.toList_ofFn, List.size_toArray, List.length_cons,
            List.length_nil, List.ofFn_succ, List.ofFn_zero, Fin.val_zero]
          rw [evalNodes_cons_step rfl hLookCat hCatNode (by simpa using hySh)]
          simp [evalNodes, lookupAll, Env.set]
        · rw [hyAt ch row col hch (by simpa using hrow) hcol]; unfold padAxis2SpecElem
          by_cases h1 : row < pBefore
          · simp [h1]
          · by_cases h2 : row < pBefore + 1
            · simp [h1, h2]
            · simp [h1, h2]
    | reflect =>
      obtain ⟨hpBLt, hpALt⟩ := hrefl rfl
      dsimp only
      let bSteps : Array TypedCoreStep := Array.ofFn (n := pBefore) fun i =>
        { suffix := joinSuffix "" s!"rfb_{i.val}",
          op := .slice #[0, 0, pBefore - i.val, 0] #[1, c, pBefore - i.val + 1, w] #[1, 1, 1, 1],
          inputRefs := #[0], outTy := { shape := #[1, c, 1, w], dtype := .fp16 } }
      let aSteps : Array TypedCoreStep := Array.ofFn (n := pAfter) fun i =>
        { suffix := joinSuffix "" s!"rfa_{i.val}",
          op := .slice #[0, 0, d - 2 - i.val, 0] #[1, c, d - 2 - i.val + 1, w] #[1, 1, 1, 1],
          inputRefs := #[0], outTy := { shape := #[1, c, 1, w], dtype := .fp16 } }
      let bRefs : Array Nat := Array.ofFn (n := pBefore) fun i => 0 + i.val + 1
      let aRefs : Array Nat := Array.ofFn (n := pAfter) fun i => (0 + pBefore) + i.val + 1
      let catStep : TypedCoreStep := {
        suffix := "", op := .concat 2,
        inputRefs := bRefs ++ #[0] ++ aRefs,
        outTy := { shape := #[1, c, pBefore + d + pAfter, w], dtype := .fp16 }
      }
      let allSteps := (#[] ++ bSteps ++ aSteps).push catStep
      have hAllEq : allSteps = (bSteps ++ aSteps).push catStep := by
        apply Array.ext_iff.mpr; simp [allSteps]
      have hAllSz : allSteps.size = pBefore + pAfter + 1 := by
        rw [hAllEq]; simp [bSteps, aSteps]; omega
      have hGetAll : ∀ (k : Nat) (hk : k < allSteps.size),
          allSteps[k] =
            if h1 : k < pBefore then bSteps[k]'(by simp [bSteps, h1])
            else if h2 : k < pBefore + pAfter then aSteps[k - pBefore]'(by simp [aSteps]; omega)
            else catStep := by
        intro k hk
        have hba : (bSteps ++ aSteps).size = pBefore + pAfter := by simp [bSteps, aSteps]
        have hbSz : bSteps.size = pBefore := by simp [bSteps]
        have hEqK : allSteps[k] = ((bSteps ++ aSteps).push catStep)[k]'(by rw [← hAllEq]; exact hk) := by
          simp only [hAllEq]
        rw [hEqK, Array.getElem_push]
        by_cases h1 : k < pBefore
        · have hlt : k < (bSteps ++ aSteps).size := by rw [hba]; omega
          simp only [hlt, h1, ↓reduceDIte]
          rw [Array.getElem_append]
          have hltB : k < bSteps.size := by rw [hbSz]; exact h1
          simp only [hltB, ↓reduceDIte]
        · by_cases h2 : k < pBefore + pAfter
          · have hlt : k < (bSteps ++ aSteps).size := by rw [hba]; exact h2
            simp only [hlt, h1, h2, ↓reduceDIte]
            rw [Array.getElem_append]
            have hltB : ¬ (k < bSteps.size) := by rw [hbSz]; exact h1
            simp only [hltB, ↓reduceDIte]
            congr 1; rw [hbSz]
          · have hlt : ¬ (k < (bSteps ++ aSteps).size) := by rw [hba]; exact h2
            simp only [hlt, h1, h2, ↓reduceDIte]
      have hScoped : Wave5StepsScoped allSteps := by
        intro k hk r hr
        rw [hGetAll k hk] at hr
        by_cases hlt1 : k < pBefore
        · simp only [hlt1, ↓reduceDIte] at hr; simp [bSteps] at hr; omega
        · by_cases hlt2 : k < pBefore + pAfter
          · simp only [hlt1, hlt2, ↓reduceDIte] at hr; simp [aSteps] at hr; omega
          · have hkEq : k = pBefore + pAfter := by rw [hAllSz] at hk; omega
            simp only [hlt1, hlt2, ↓reduceDIte, catStep, bRefs, aRefs, Array.toList_append,
              Array.toList_ofFn, List.mem_append, List.mem_ofFn, List.mem_singleton] at hr
            rcases hr with (⟨i, rfl⟩ | rfl) | ⟨i, rfl⟩
            · have := i.isLt; omega
            · omega
            · have := i.isLt; omega
      refine ⟨hScoped, fun target x env hxSh hEnv0 => ?_⟩
      -- Evaluate all pBefore + pAfter reflection slices in one uniform induction
      let rowSlice (ry : Nat) : TensorVal UInt16 :=
        (evalSlice #[0, 0, ry, 0] #[1, c, ry + 1, w] #[1, 1, 1, 1] x).getD x
      have hRowSliceOk : ∀ ry, ry < d →
          evalSlice #[0, 0, ry, 0] #[1, c, ry + 1, w] #[1, 1, 1, 1] x = some (rowSlice ry) ∧
          (rowSlice ry).shape = [1, c, 1, w] ∧
          ∀ ch col, ch < c → col < w →
            tensorAtCoords? (rowSlice ry) [0, ch, 0, col] = tensorAtCoords? x [0, ch, ry, col] := by
        intro ry hry
        obtain ⟨rT, hev, hsh, hat⟩ := evalSlice_row_4D hc hd hw hry x hxSh
        have heq : rowSlice ry = rT := by simp [rowSlice, hev]
        exact ⟨heq ▸ hev, heq ▸ hsh, heq ▸ hat⟩
      let preList : List (TensorVal UInt16) := List.ofFn (n := pBefore) fun i => rowSlice (pBefore - i.val)
      let postList : List (TensorVal UInt16) := List.ofFn (n := pAfter) fun i => rowSlice (d - 2 - i.val)
      have hPreSh : ∀ t ∈ preList, t.shape = [1, c, 1, w] := by
        intro t ht; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
        exact (hRowSliceOk (pBefore - i.val) (by omega)).2.1
      have hPostSh : ∀ t ∈ postList, t.shape = [1, c, 1, w] := by
        intro t ht; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
        exact (hRowSliceOk (d - 2 - i.val) (by omega)).2.1
      obtain ⟨y, hyEv, hySh, hyAt⟩ := evalConcat_axis2_pad hc hd hw preList postList x hxSh hPreSh hPostSh
      -- Evaluate the first (pBefore + pAfter) slice nodes
      let g := mkWave5CoreGraph target { shape := #[1, c, d, w], dtype := .fp16 } allSteps
      have hEvalSlices : ∀ (m : Nat) (hm : m ≤ pBefore + pAfter),
          ∃ envM, evalNodes coreFp16Sem env (g.nodes.toList.take m) = some envM ∧
            envM 0 = some x ∧
            (∀ j (hj : j < m), j < pBefore → envM (j + 1) = some (rowSlice (pBefore - j))) ∧
            (∀ j (hj : j < m), pBefore ≤ j → envM (j + 1) = some (rowSlice (d - 2 - (j - pBefore)))) := by
        intro m hm
        induction m with
        | zero => exact ⟨env, rfl, hEnv0, (fun _ hj => by cases hj), (fun _ hj => by cases hj)⟩
        | succ m ihm =>
          obtain ⟨envM, hEM, hE0, hEb, hEa⟩ := ihm (Nat.le_of_lt hm)
          have hlenG : g.nodes.toList.length = pBefore + pAfter + 1 := by simp [g, mkWave5CoreGraph, hAllSz]
          rw [List.take_succ_eq_append_getElem (by omega), evalNodes_append, hEM]
          dsimp only
          by_cases hmB : m < pBefore
          · have hst : allSteps[m]'(by omega) = bSteps[m]'(by simp [bSteps, hmB]) := by
              rw [hGetAll m (by omega)]; simp only [hmB, ↓reduceDIte]
            have hnd : g.nodes.toList[m]'(by omega) =
                { name := (bSteps[m]'(by simp [bSteps, hmB])).nodeName "op",
                  op := .slice #[0, 0, pBefore - m, 0] #[1, c, pBefore - m + 1, w] #[1, 1, 1, 1],
                  inputs := #[0], outputs := #[(m + 1, { shape := #[1, c, 1, w], dtype := .fp16 })] } := by
              simp [g, mkWave5CoreGraph, hst, bSteps]
            rw [hnd]
            have hok := hRowSliceOk (pBefore - m) (by omega)
            have hEvOp : coreFp16Sem.evalOp (.slice #[0, 0, pBefore - m, 0] #[1, c, pBefore - m + 1, w] #[1, 1, 1, 1]) [x]
                [{ shape := #[1, c, 1, w], dtype := .fp16 }] = some [rowSlice (pBefore - m)] := by
              rw [coreFp16Sem_viewLawful.slice_law _ _ _ _ _ _ rfl, hok.1]; rfl
            rw [evalNodes_cons_step rfl (by simp [lookupAll, hE0]) hEvOp hok.2.1]
            refine ⟨Env.set envM (m + 1) (rowSlice (pBefore - m)), rfl, by simp [Env.set, hE0], ?_, ?_⟩
            · intro j hj hjB
              by_cases hjm : j = m
              · subst hjm; simp [Env.set]
              · simp [Env.set, beq_false_of_ne (show j + 1 ≠ m + 1 by omega), hEb j (by omega) hjB]
            · intro j hj hjA
              have hjm : j ≠ m := by omega
              simp [Env.set, beq_false_of_ne (show j + 1 ≠ m + 1 by omega), hEa j (by omega) hjA]
          · have hst : allSteps[m]'(by omega) = aSteps[m - pBefore]'(by simp [aSteps]; omega) := by
              rw [hGetAll m (by omega)]; simp only [hmB, show m < pBefore + pAfter by omega, ↓reduceDIte]
            have hnd : g.nodes.toList[m]'(by omega) =
                { name := (aSteps[m - pBefore]'(by simp [aSteps]; omega)).nodeName "op",
                  op := .slice #[0, 0, d - 2 - (m - pBefore), 0] #[1, c, d - 2 - (m - pBefore) + 1, w] #[1, 1, 1, 1],
                  inputs := #[0], outputs := #[(m + 1, { shape := #[1, c, 1, w], dtype := .fp16 })] } := by
              simp [g, mkWave5CoreGraph, hst, aSteps]
            rw [hnd]
            have hok := hRowSliceOk (d - 2 - (m - pBefore)) (by omega)
            have hEvOp : coreFp16Sem.evalOp (.slice #[0, 0, d - 2 - (m - pBefore), 0] #[1, c, d - 2 - (m - pBefore) + 1, w] #[1, 1, 1, 1]) [x]
                [{ shape := #[1, c, 1, w], dtype := .fp16 }] = some [rowSlice (d - 2 - (m - pBefore))] := by
              rw [coreFp16Sem_viewLawful.slice_law _ _ _ _ _ _ rfl, hok.1]; rfl
            rw [evalNodes_cons_step rfl (by simp [lookupAll, hE0]) hEvOp hok.2.1]
            refine ⟨Env.set envM (m + 1) (rowSlice (d - 2 - (m - pBefore))), rfl, by simp [Env.set, hE0], ?_, ?_⟩
            · intro j hj hjB
              have hjm : j ≠ m := by omega
              simp [Env.set, beq_false_of_ne (show j + 1 ≠ m + 1 by omega), hEb j (by omega) hjB]
            · intro j hj hjA
              by_cases hjm : j = m
              · subst hjm; simp [Env.set]
              · simp [Env.set, beq_false_of_ne (show j + 1 ≠ m + 1 by omega), hEa j (by omega) hjA]
      obtain ⟨envS, hES, hES0, hESb, hESa⟩ := hEvalSlices (pBefore + pAfter) (Nat.le_refl _)
      have hAppLook : ∀ (e : Env UInt16) (l1 l2 : List ValueId) (v1 v2 : List (TensorVal UInt16)),
          lookupAll e l1 = some v1 → lookupAll e l2 = some v2 → lookupAll e (l1 ++ l2) = some (v1 ++ v2) := by
        intro e l1
        induction l1 with
        | nil => intro _ v1 _ h1 h2; cases h1; exact h2
        | cons a as iha =>
          intro l2 v1 v2 h1 h2; simp only [lookupAll] at h1
          cases ha : e a with
          | none => simp [ha] at h1
          | some va =>
            simp only [ha] at h1
            cases hrec : lookupAll e as with
            | none => simp [hrec] at h1
            | some vas =>
              simp only [hrec, Option.some.injEq] at h1; subst h1
              simp [lookupAll, ha, iha l2 vas v2 hrec h2]
      have hLookOfFn : ∀ (n : Nat) (f : Fin n → ValueId) (v : Fin n → TensorVal UInt16),
          (∀ i : Fin n, envS (f i) = some (v i)) →
          lookupAll envS (List.ofFn f) = some (List.ofFn v) := by
        intro n
        induction n with
        | zero => intro _ _ _; rfl
        | succ n ihn =>
          intro f v hf
          rw [List.ofFn_succ, lookupAll, List.ofFn_succ, hf 0, ihn _ _ (fun i => hf i.succ)]
      have hLookCat : lookupAll envS (bRefs ++ #[0] ++ aRefs).toList = some (preList ++ [x] ++ postList) := by
        simp only [Array.toList_append, bRefs, aRefs, Array.toList_ofFn]
        apply hAppLook _ _ _ _ _ _ (hLookOfFn pAfter _ _ (fun i => by
          have h := hESa (pBefore + i.val) (by omega) (by omega)
          simpa [Nat.add_sub_cancel_left] using h))
        apply hAppLook _ _ _ _ _ (hLookOfFn pBefore _ _ (fun i => by
          simpa using hESb i.val (by omega) i.isLt))
        simp [lookupAll, hES0]
      have hCatNode : coreFp16Sem.evalOp (.concat 2) (preList ++ [x] ++ postList)
          [{ shape := #[1, c, pBefore + d + pAfter, w], dtype := .fp16 }] = some [y] := by
        rw [coreFp16Sem_viewLawful.concat_law _ _ _ _ rfl, hyEv]; rfl
      have hNodesSplit : g.nodes.toList = g.nodes.toList.take (pBefore + pAfter) ++
          [{ name := catStep.nodeName "op", op := .concat 2, inputs := bRefs ++ #[0] ++ aRefs,
             outputs := #[(pBefore + pAfter + 1, { shape := #[1, c, pBefore + d + pAfter, w], dtype := .fp16 })] }] := by
        have hlenG : g.nodes.toList.length = pBefore + pAfter + 1 := by simp [g, mkWave5CoreGraph, hAllSz]
        have h1 := List.take_succ_eq_append_getElem (l := g.nodes.toList) (i := pBefore + pAfter) (by omega)
        rw [List.take_of_length_le (by omega)] at h1
        rw [h1]; congr 2
        have hst : allSteps[pBefore + pAfter]'(by omega) = catStep := by
          rw [hGetAll (pBefore + pAfter) (by omega)]
          have h1 : ¬ (pBefore + pAfter < pBefore) := by omega
          have h2 : ¬ (pBefore + pAfter < pBefore + pAfter) := by omega
          simp only [h1, h2, ↓reduceDIte]
        simp [g, mkWave5CoreGraph, hst, catStep]
      have hGraph : evalGraphOutputs coreFp16Sem g env = some [y] := by
        simp only [evalGraphOutputs, evalGraph]
        have hInM : inputShapesMatch env g.inputs.toList = true := by
          simp [g, mkWave5CoreGraph, inputShapesMatch, hEnv0, hxSh]
        simp only [hInM, ↓reduceIte]
        rw [hNodesSplit, evalNodes_append, hES]
        dsimp only
        rw [evalNodes_cons_step rfl hLookCat hCatNode (by simpa [preList, postList] using hySh)]
        simp [evalNodes, lookupAll, g, mkWave5CoreGraph, hAllSz, Env.set]
      refine ⟨y, hGraph, by simpa [preList, postList] using hySh, fun ch row col hch hrow hcol => ?_⟩
      have hy := hyAt ch row col hch (by simpa [preList, postList] using hrow) hcol
      rw [hy]; unfold padAxis2SpecElem
      by_cases h1 : row < pBefore
      · simp only [preList, List.length_ofFn, h1, ↓reduceDIte, ↓reduceIte, List.getElem_ofFn]
        exact (hRowSliceOk (pBefore - row) (by omega)).2.2 ch col hch hcol
      · by_cases h2 : row < pBefore + d
        · simp only [preList, List.length_ofFn, h1, h2, ↓reduceDIte, ↓reduceIte]
        · simp only [preList, postList, List.length_ofFn, h1, h2, ↓reduceDIte, ↓reduceIte, List.getElem_ofFn]
          exact (hRowSliceOk (d - 2 - (row - (pBefore + d))) (by omega)).2.2 ch col hch hcol

private theorem lowerAxis2PadSteps_sound (c d w pBefore pAfter : Nat) (mode : PadMode) (constValBits : UInt16)
    (hc : c > 0) (hd : d > 0) (hw : w > 0)
    (hrefl : mode = .reflect → pBefore < d ∧ pAfter < d) :
    let steps := lowerAxis2PadSteps .fp16 c d w pBefore pAfter mode constValBits
    Wave5StepsScoped steps ∧
    ∀ (target : Target) (x : TensorVal UInt16) (env : Env UInt16),
      x.shape = [1, c, d, w] → env 0 = some x →
      ∃ y, evalCoreFp16Outputs (mkWave5CoreGraph target { shape := #[1, c, d, w], dtype := .fp16 } steps) env = some [y] ∧
        y.shape = [1, c, pBefore + d + pAfter, w] ∧
        ∀ ch row col, ch < c → row < pBefore + d + pAfter → col < w →
          tensorAtCoords? y [0, ch, row, col] =
            padAxis2SpecElem x d pBefore mode constValBits ch row col := by
  have h := lowerAxis2PadSteps_sound_sem c d w pBefore pAfter mode constValBits hc hd hw hrefl
  exact ⟨h.1, fun target x env hxSh hEnv0 =>
    let ⟨y, hy, hsh, hat⟩ := h.2 target x env hxSh hEnv0
    ⟨y, evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs _ _ _ hy, hsh, hat⟩⟩

private theorem evalTranspose_4D_0132 {c h w : Nat} (hc : c > 0) (hh : h > 0) (hw : w > 0)
    (t : TensorVal UInt16) (htSh : t.shape = [1, c, h, w]) :
    ∃ y, evalTranspose #[0, 1, 3, 2] t = some y ∧
      y.shape = [1, c, w, h] ∧
      ∀ ch x0 y0, ch < c → x0 < w → y0 < h →
        tensorAtCoords? y [0, ch, x0, y0] = tensorAtCoords? t [0, ch, y0, x0] := by
  have hpos : ∀ d ∈ t.shape, d > 0 := by
    rw [htSh]; intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> omega
  have hts : transposeShape t.shape #[0, 1, 3, 2] = [1, c, w, h] := by
    rw [htSh]; rfl
  have hcheck : (t.shape.all (· > 0)) = true := list_all_pos_of_forall hpos
  have hInv : invPerm #[0, 1, 3, 2] = #[0, 1, 3, 2] := by decide
  have hposY : ∀ d ∈ [1, c, w, h], d > 0 := by
    intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> omega
  have hn : 0 < shapeProd t.shape := shapeProd_pos _ hpos
  let y : TensorVal UInt16 := {
    shape := [1, c, w, h]
    data := fun outIdx =>
      let outCoords := unflatten [1, c, w, h] outIdx.val
      let inCoords := (List.range 4).map fun a => outCoords.getD (#[0, 1, 3, 2].getD a 0) 0
      let fIdx := flatIndex t.shape inCoords
      if hlt : fIdx < shapeProd t.shape then t.data ⟨fIdx, hlt⟩ else t.data ⟨0, hn⟩
  }
  have hev : evalTranspose #[0, 1, 3, 2] t = some y := by
    unfold evalTranspose
    have hvpB : isValidPerm #[0, 1, 3, 2] = true := by unfold isValidPerm; simp; decide
    have hlen : t.shape.length = 4 := by rw [htSh]; rfl
    have hcond : (isValidPerm #[0, 1, 3, 2] && (#[0, 1, 3, 2]).size == t.shape.length && t.shape.all (· > 0)) = true := by
      simp [hvpB, hlen, hcheck]
    simp only [hcond, ↓reduceIte, hts, hInv, hn, ↓reduceDIte]
    apply congrArg some
    apply tensorVal_ext (by dsimp only [y]; exact hts)
    intro idx _; dsimp only [y]; rw [hlen]
  refine ⟨y, hev, rfl, fun ch x0 y0 hch hx0 hy0 => ?_⟩
  have hvcY := validCoords_4D hch hx0 hy0
  have hvcT : ValidCoords t.shape [0, ch, y0, x0] := htSh ▸ validCoords_4D hch hy0 hx0
  rw [tensorAtCoords_of_valid y [0, ch, x0, y0] hvcY]
  dsimp only [y]
  rw [unflatten_flatIndex_of_validCoords hposY hvcY]
  have hInEq : ((List.range 4).map fun a => [0, ch, x0, y0].getD (#[0, 1, 3, 2].getD a 0) 0) = [0, ch, y0, x0] := rfl
  rw [hInEq, dite_eq_left (flatIndex_lt_of_validCoords hvcT), tensorAtCoords_of_valid t _ hvcT]

private theorem wave5StepsScoped_append_shifted {steps0 subSteps shifted : Array TypedCoreStep} {inRef : Nat}
    (hSc0 : Wave5StepsScoped steps0) (hScSub : Wave5StepsScoped subSteps)
    (hInRefLe : inRef ≤ steps0.size)
    (hShSz : shifted.size = subSteps.size)
    (hShift : ∀ j (hj : j < subSteps.size),
      (shifted[j]'(by omega)).inputRefs = subSteps[j].inputRefs.map (fun r => if r == 0 then inRef else steps0.size + r)) :
    Wave5StepsScoped (steps0 ++ shifted) := by
  intro k hk r hr
  by_cases hlt : k < steps0.size
  · have hEq : (steps0 ++ shifted)[k] = steps0[k] := Array.getElem_append_left hlt
    rw [hEq] at hr
    exact hSc0 k hlt r hr
  · have hge : steps0.size ≤ k := Nat.le_of_not_lt hlt
    have hj : k - steps0.size < subSteps.size := by simp [hShSz] at hk; omega
    have hEq : (steps0 ++ shifted)[k] = shifted[k - steps0.size]'(by omega) := Array.getElem_append_right hge
    rw [hEq, hShift (k - steps0.size) hj, Array.toList_map, List.mem_map] at hr
    rcases hr with ⟨r0, hr0, rfl⟩
    have hr0Lt := hScSub (k - steps0.size) hj r0 hr0
    by_cases hz : r0 = 0
    · subst hz; simp; omega
    · simp [beq_false_of_ne hz]; omega

private theorem evalNodes_shifted_steps {sem : OpSemantics CoreOp UInt16}
    {target : Target} {inTy : TensorType} {base inRef : Nat}
    {subSteps shifted : Array TypedCoreStep} {env0 : Env UInt16} {x y : TensorVal UInt16}
    (hScoped : Wave5StepsScoped subSteps)
    (hInRefLe : inRef ≤ base)
    (hEnv0 : env0 inRef = some x)
    (hxSh : x.shape = inTy.shape.toList)
    (hShSz : shifted.size = subSteps.size)
    (hShift : ∀ j (hj : j < subSteps.size),
      (shifted[j]'(by omega)).op = subSteps[j].op ∧
      (shifted[j]'(by omega)).outTy = subSteps[j].outTy ∧
      (shifted[j]'(by omega)).inputRefs = subSteps[j].inputRefs.map (fun r => if r == 0 then inRef else base + r))
    (hSubEval : evalGraphOutputs sem (mkWave5CoreGraph target inTy subSteps) (Env.set Env.empty 0 x) = some [y]) :
    ∃ env1,
      evalNodes sem env0 (List.ofFn (n := shifted.size) fun j =>
        { name := shifted[j.val].nodeName "op", op := shifted[j.val].op,
          inputs := shifted[j.val].inputRefs, outputs := #[(base + j.val + 1, shifted[j.val].outTy)] }) = some env1 ∧
      env1 (if subSteps.isEmpty then inRef else base + subSteps.size) = some y := by
  let gSub := mkWave5CoreGraph target inTy subSteps
  let envSub0 : Env UInt16 := Env.set Env.empty 0 x
  have hInM : inputShapesMatch envSub0 gSub.inputs.toList = true := by
    simp [gSub, mkWave5CoreGraph, inputShapesMatch, envSub0, Env.set, hxSh]
  change evalGraphOutputs sem gSub envSub0 = some [y] at hSubEval
  unfold evalGraphOutputs evalGraph at hSubEval
  simp only [hInM, ↓reduceIte] at hSubEval
  cases hSubN : evalNodes sem envSub0 gSub.nodes.toList with
  | none => simp [hSubN] at hSubEval
  | some envSubF =>
    simp only [hSubN] at hSubEval
    have hLookOut : envSubF subSteps.size = some y := by
      simp only [gSub, mkWave5CoreGraph, lookupAll] at hSubEval
      cases hval : envSubF subSteps.size with
      | none => simp [hval] at hSubEval
      | some v => simp [hval] at hSubEval; exact congrArg some hSubEval
    let bigNodes : List (IRNode CoreOp) := List.ofFn (n := shifted.size) fun j =>
      { name := shifted[j.val].nodeName "op", op := shifted[j.val].op,
        inputs := shifted[j.val].inputRefs, outputs := #[(base + j.val + 1, shifted[j.val].outTy)] }
    have hInd : ∀ (m : Nat) (hm : m ≤ subSteps.size),
        ∃ envSubM envBigM,
          evalNodes sem envSub0 (gSub.nodes.toList.take m) = some envSubM ∧
          evalNodes sem env0 (bigNodes.take m) = some envBigM ∧
          ∀ r, r < 1 + m → envBigM (if r == 0 then inRef else base + r) = envSubM r := by
      intro m hm
      induction m with
      | zero =>
        refine ⟨envSub0, env0, rfl, rfl, fun r hr => ?_⟩
        have hr0 : r = 0 := by omega
        subst hr0
        simp [envSub0, Env.set, hEnv0]
      | succ m ihm =>
        obtain ⟨envSubM, envBigM, hESM, hEBM, hInv⟩ := ihm (Nat.le_of_lt hm)
        have hSubLen : gSub.nodes.toList.length = subSteps.size := by simp [gSub, mkWave5CoreGraph]
        have hBigLen : bigNodes.length = subSteps.size := by simp [bigNodes, hShSz]
        rw [List.take_succ_eq_append_getElem (by omega), evalNodes_append, hESM]
        rw [List.take_succ_eq_append_getElem (by omega), evalNodes_append, hEBM]
        -- Extract that evaluating node m in gSub must succeed (since full evalNodes succeeded)
        have hDrop : gSub.nodes.toList = gSub.nodes.toList.take (m + 1) ++ gSub.nodes.toList.drop (m + 1) :=
          (List.take_append_drop (m + 1) gSub.nodes.toList).symm
        rw [hDrop, evalNodes_append, List.take_succ_eq_append_getElem (by omega), evalNodes_append, hESM] at hSubN
        dsimp only at hSubN ⊢
        let ndSub := gSub.nodes.toList[m]'(by omega)
        let ndBig := bigNodes[m]'(by omega)
        have hLookEq : lookupAll envBigM ndBig.inputs.toList = lookupAll envSubM ndSub.inputs.toList := by
          have hSubInps : ndSub.inputs = subSteps[m].inputRefs := by simp [ndSub, gSub, mkWave5CoreGraph]
          have hBigInps : ndBig.inputs = subSteps[m].inputRefs.map (fun r => if r == 0 then inRef else base + r) := by
            have h1 := (hShift m hm).2.2
            simpa [ndBig, bigNodes] using h1
          rw [hSubInps, hBigInps, Array.toList_map]
          have hScM : ∀ r ∈ subSteps[m].inputRefs.toList, r < 1 + m := hScoped m hm
          clear hSubInps hBigInps hSubN hESM hEBM
          generalize subSteps[m].inputRefs.toList = rs0 at hScM ⊢
          induction rs0 with
          | nil => rfl
          | cons r rs ihr =>
            simp only [List.map_cons, lookupAll]
            rw [hInv r (hScM r (List.mem_cons_self ..))]
            rw [ihr (fun r' hr' => hScM r' (List.mem_cons_of_mem _ hr'))]
        have hOpEq : ndBig.op = ndSub.op := by
          simpa [ndBig, bigNodes, ndSub, gSub, mkWave5CoreGraph] using (hShift m hm).1
        have hTyEq : (shifted[m]'(by omega)).outTy = subSteps[m].outTy := (hShift m hm).2.1
        cases hEvSub : evalNode sem envSubM ndSub with
        | none =>
          simp only [evalNodes] at hSubN
          have hEvSub' : evalNode sem envSubM (gSub.nodes.toList[m]'(by omega)) = none := hEvSub
          rw [hEvSub'] at hSubN
          cases hSubN
        | some envSubNext =>
          -- Unpack evalNode to bind the same output value in envBigM
          unfold evalNode at hEvSub
          have hNdSubOut : ndSub.outputs = #[(m + 1, subSteps[m].outTy)] := by simp [ndSub, gSub, mkWave5CoreGraph]
          have hNdBigOut : ndBig.outputs = #[(base + m + 1, subSteps[m].outTy)] := by
            simp [ndBig, bigNodes, hTyEq]
          cases hLk : lookupAll envSubM ndSub.inputs.toList with
          | none => simp [hLk] at hEvSub
          | some inVals =>
            simp only [hLk, hNdSubOut, List.map_cons, List.map_nil] at hEvSub
            cases hEvOp : sem.evalOp ndSub.op inVals [subSteps[m].outTy] with
            | none => simp [hEvOp] at hEvSub
            | some outVals =>
              simp only [hEvOp] at hEvSub
              by_cases hShM : shapesMatch [(m + 1, subSteps[m].outTy)] outVals = true
              · simp only [hShM, ↓reduceIte, Option.some.injEq] at hEvSub
                cases outVals with
                | nil => simp [shapesMatch] at hShM
                | cons ov rest =>
                  cases rest with
                  | cons _ _ => simp [shapesMatch] at hShM
                  | nil =>
                    have hOvSh : ov.shape = subSteps[m].outTy.shape.toList := by
                      simpa [shapesMatch] using hShM
                    have hSubNextEq : envSubNext = Env.set envSubM (m + 1) ov := by
                      simpa [bindOutputs] using hEvSub.symm
                    have hSubStep : evalNodes sem envSubM [ndSub] = some (Env.set envSubM (m + 1) ov) :=
                      evalNodes_cons_step hNdSubOut hLk hEvOp hOvSh
                    have hBigStep : evalNodes sem envBigM [ndBig] = some (Env.set envBigM (base + m + 1) ov) :=
                      evalNodes_cons_step hNdBigOut (hLookEq.trans hLk) (hOpEq ▸ hEvOp) hOvSh
                    refine ⟨Env.set envSubM (m + 1) ov, Env.set envBigM (base + m + 1) ov, hSubStep, hBigStep, fun r hr => ?_⟩
                    by_cases hrEq : r = m + 1
                    · subst hrEq; simp [Env.set, Nat.add_assoc]
                    · have hrLt : r < 1 + m := by omega
                      by_cases hr0 : r = 0
                      · subst hr0
                        have hneB : (inRef == base + m + 1) = false := beq_false_of_ne (by omega)
                        have hneS : (0 == m + 1) = false := beq_false_of_ne (by omega)
                        simpa [Env.set, hneB, hneS] using hInv 0 (by omega)
                      · have hne0 : (r == 0) = false := beq_false_of_ne hr0
                        have hneB : (base + r == base + m + 1) = false := beq_false_of_ne (by omega)
                        have hneS : (r == m + 1) = false := beq_false_of_ne hrEq
                        simpa [Env.set, hne0, hneB, hneS] using hInv r hrLt
              · simp [hShM] at hEvSub
    obtain ⟨envSubM, envBigM, hESM, hEBM, hInv⟩ := hInd subSteps.size (Nat.le_refl _)
    have hTakeSub : gSub.nodes.toList.take subSteps.size = gSub.nodes.toList :=
      List.take_of_length_le (by simp [gSub, mkWave5CoreGraph])
    have hTakeBig : bigNodes.take subSteps.size = bigNodes :=
      List.take_of_length_le (by simp [bigNodes, hShSz])
    rw [hTakeSub] at hESM
    rw [hTakeBig] at hEBM
    have hSubEq : envSubM = envSubF := Option.some.inj (hESM.symm.trans hSubN)
    subst hSubEq
    refine ⟨envBigM, hEBM, ?_⟩
    by_cases hemp : subSteps.isEmpty = true
    · have hsz0 : subSteps.size = 0 := by simpa [Array.isEmpty] using hemp
      simp only [hemp, ↓reduceIte]
      have h0 := hInv 0 (by omega)
      simpa [hsz0] using h0.trans (hsz0 ▸ hLookOut)
    · have hszPos : subSteps.size > 0 := by
        have : subSteps.size ≠ 0 := by simpa [Array.isEmpty] using hemp
        omega
      have hne0 : (subSteps.size == 0) = false := beq_false_of_ne (by omega)
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      have hEnd := hInv subSteps.size (by omega)
      simpa [hne0] using hEnd.trans hLookOut

private theorem appendAxis2PadSteps_eq_append_shifted
    (inRef : Nat) (dtype : DType) (c d w pBefore pAfter : Nat)
    (mode : PadMode) (constValBits : UInt16) (tag : String) (steps0 : Array TypedCoreStep) :
    let res := appendAxis2PadSteps inRef dtype c d w pBefore pAfter mode constValBits tag steps0
    let sub := lowerAxis2PadSteps dtype c d w pBefore pAfter mode constValBits
    ∃ (shifted : Array TypedCoreStep) (hShSz : shifted.size = sub.size),
      res.2 = steps0 ++ shifted ∧
      res.1 = (if sub.isEmpty then inRef else steps0.size + sub.size) ∧
      ∀ j (hj : j < sub.size),
        (shifted[j]'(by omega)).op = sub[j].op ∧
        (shifted[j]'(by omega)).outTy = sub[j].outTy ∧
        (shifted[j]'(by omega)).inputRefs = sub[j].inputRefs.map (fun r => if r == 0 then inRef else steps0.size + r) := by
  dsimp only
  unfold lowerAxis2PadSteps appendAxis2PadSteps
  by_cases hzero : (pBefore == 0 && pAfter == 0) = true
  · simp only [hzero, ↓reduceIte]
    exact ⟨#[], rfl, by simp, by simp, fun j hj => by simp at hj⟩
  · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
    have hMapRep : ∀ (n v : Nat) (f : Nat → Nat),
        (Array.replicate n v).map f = Array.replicate n (f v) := by
      intro n v f
      apply Array.ext (by simp)
      intro i hi1 _; simp
    cases mode with
    | constant =>
      by_cases hd1 : d > 1
      · simp only [hd1, ↓reduceIte, Array.size_push, List.size_toArray, List.length_nil, Nat.zero_add]
        let s0 : TypedCoreStep := { suffix := joinSuffix tag "r0", op := .slice #[0, 0, 0, 0] #[1, c, 1, w] #[1, 1, 1, 1], inputRefs := #[inRef], outTy := { shape := #[1, c, 1, w], dtype := dtype } }
        let s1 : TypedCoreStep := { suffix := joinSuffix tag "cfill", op := .elemUnary (.linearAct f16PosZero constValBits), inputRefs := #[steps0.size + 1], outTy := { shape := #[1, c, 1, w], dtype := dtype } }
        let s2 : TypedCoreStep := { suffix := tag, op := .concat 2, inputRefs := Array.replicate pBefore (steps0.size + 2) ++ #[inRef] ++ Array.replicate pAfter (steps0.size + 2), outTy := { shape := #[1, c, pBefore + d + pAfter, w], dtype := dtype } }
        refine ⟨#[s0, s1, s2], by simp, ?_, by simp, fun j hj => ?_⟩
        · apply Array.toList_inj.mp; simp [s0, s1, s2]
        · rcases j with _ | (_ | (_ | j))
          · exact ⟨rfl, rfl, by simp [s0]⟩
          · exact ⟨rfl, rfl, by simp [s1]⟩
          · exact ⟨rfl, rfl, by simp [s2, Array.map_append, hMapRep]⟩
          · simp at hj; omega
      · simp only [hd1, ↓reduceIte, Array.size_push, List.size_toArray, List.length_nil, Nat.zero_add]
        let s0 : TypedCoreStep := { suffix := joinSuffix tag "cfill", op := .elemUnary (.linearAct f16PosZero constValBits), inputRefs := #[inRef], outTy := { shape := #[1, c, 1, w], dtype := dtype } }
        let s1 : TypedCoreStep := { suffix := tag, op := .concat 2, inputRefs := Array.replicate pBefore (steps0.size + 1) ++ #[inRef] ++ Array.replicate pAfter (steps0.size + 1), outTy := { shape := #[1, c, pBefore + d + pAfter, w], dtype := dtype } }
        refine ⟨#[s0, s1], by simp, ?_, by simp, fun j hj => ?_⟩
        · apply Array.toList_inj.mp; simp [s0, s1]
        · rcases j with _ | (_ | j)
          · exact ⟨rfl, rfl, by simp [s0]⟩
          · exact ⟨rfl, rfl, by simp [s1, Array.map_append, hMapRep]⟩
          · simp at hj; omega
    | edge =>
      by_cases hd1 : d > 1
      · by_cases hpB : pBefore > 0
        · by_cases hpA : pAfter > 0
          · simp only [hd1, hpB, hpA, ↓reduceIte, Array.size_push, List.size_toArray, List.length_nil, Nat.zero_add]
            let s0 : TypedCoreStep := { suffix := joinSuffix tag "top", op := .slice #[0, 0, 0, 0] #[1, c, 1, w] #[1, 1, 1, 1], inputRefs := #[inRef], outTy := { shape := #[1, c, 1, w], dtype := dtype } }
            let s1 : TypedCoreStep := { suffix := joinSuffix tag "bot", op := .slice #[0, 0, d - 1, 0] #[1, c, d, w] #[1, 1, 1, 1], inputRefs := #[inRef], outTy := { shape := #[1, c, 1, w], dtype := dtype } }
            let s2 : TypedCoreStep := { suffix := tag, op := .concat 2, inputRefs := Array.replicate pBefore (steps0.size + 1) ++ #[inRef] ++ Array.replicate pAfter (steps0.size + 2), outTy := { shape := #[1, c, pBefore + d + pAfter, w], dtype := dtype } }
            refine ⟨#[s0, s1, s2], by simp, ?_, by simp, fun j hj => ?_⟩
            · apply Array.toList_inj.mp; simp [s0, s1, s2]
            · rcases j with _ | (_ | (_ | j))
              · exact ⟨rfl, rfl, by simp [s0]⟩
              · exact ⟨rfl, rfl, by simp [s1]⟩
              · exact ⟨rfl, rfl, by simp [s2, Array.map_append, hMapRep]⟩
              · simp at hj; omega
          · simp only [hd1, hpB, hpA, ↓reduceIte, Array.size_push, List.size_toArray, List.length_nil, Nat.zero_add]
            let s0 : TypedCoreStep := { suffix := joinSuffix tag "top", op := .slice #[0, 0, 0, 0] #[1, c, 1, w] #[1, 1, 1, 1], inputRefs := #[inRef], outTy := { shape := #[1, c, 1, w], dtype := dtype } }
            let s1 : TypedCoreStep := { suffix := tag, op := .concat 2, inputRefs := Array.replicate pBefore (steps0.size + 1) ++ #[inRef] ++ #[], outTy := { shape := #[1, c, pBefore + d + pAfter, w], dtype := dtype } }
            refine ⟨#[s0, s1], by simp, ?_, by simp, fun j hj => ?_⟩
            · apply Array.toList_inj.mp; simp [s0, s1]
            · rcases j with _ | (_ | j)
              · exact ⟨rfl, rfl, by simp [s0]⟩
              · exact ⟨rfl, rfl, by simp [s1, hMapRep]⟩
              · simp at hj; omega
        · by_cases hpA : pAfter > 0
          · simp only [hd1, hpB, hpA, ↓reduceIte, Array.size_push, List.size_toArray, List.length_nil, Nat.zero_add]
            let s0 : TypedCoreStep := { suffix := joinSuffix tag "bot", op := .slice #[0, 0, d - 1, 0] #[1, c, d, w] #[1, 1, 1, 1], inputRefs := #[inRef], outTy := { shape := #[1, c, 1, w], dtype := dtype } }
            let s1 : TypedCoreStep := { suffix := tag, op := .concat 2, inputRefs := #[] ++ #[inRef] ++ Array.replicate pAfter (steps0.size + 1), outTy := { shape := #[1, c, pBefore + d + pAfter, w], dtype := dtype } }
            refine ⟨#[s0, s1], by simp, ?_, by simp, fun j hj => ?_⟩
            · apply Array.toList_inj.mp; simp [s0, s1]
            · rcases j with _ | (_ | j)
              · exact ⟨rfl, rfl, by simp [s0]⟩
              · exact ⟨rfl, rfl, by simp [s1, Array.map_append, hMapRep]⟩
              · simp at hj; omega
          · exfalso
            have hpB0 : pBefore = 0 := by omega
            have hpA0 : pAfter = 0 := by omega
            simp [hpB0, hpA0] at hzero
      · simp only [hd1, ↓reduceIte]
        have hPreEq : ∀ (r : Nat) (s0 : Array TypedCoreStep),
            (if pBefore > 0 then (s0, Array.replicate pBefore r) else (s0, #[])) = (s0, Array.replicate pBefore r) := by
          intro r s0
          by_cases hpB : pBefore > 0
          · simp [hpB]
          · have hpB0 : pBefore = 0 := by omega
            subst hpB0; simp
        have hPostEq : ∀ (r : Nat) (s0 : Array TypedCoreStep),
            (if pAfter > 0 then (s0, Array.replicate pAfter r) else (s0, #[])) = (s0, Array.replicate pAfter r) := by
          intro r s0
          by_cases hpA : pAfter > 0
          · simp [hpA]
          · have hpA0 : pAfter = 0 := by omega
            subst hpA0; simp
        simp only [hPreEq, hPostEq]
        let s0 : TypedCoreStep := { suffix := tag, op := .concat 2, inputRefs := Array.replicate pBefore inRef ++ #[inRef] ++ Array.replicate pAfter inRef, outTy := { shape := #[1, c, pBefore + d + pAfter, w], dtype := dtype } }
        refine ⟨#[s0], by simp, ?_, by simp, fun j hj => ?_⟩
        · apply Array.toList_inj.mp; simp [s0]
        · rcases j with _ | j
          · exact ⟨rfl, rfl, by simp [s0, Array.map_append, hMapRep]⟩
          · simp at hj
    | reflect =>
      dsimp only
      let bSteps : Array TypedCoreStep := Array.ofFn (n := pBefore) fun i =>
        { suffix := joinSuffix tag s!"rfb_{i.val}", op := .slice #[0, 0, pBefore - i.val, 0] #[1, c, pBefore - i.val + 1, w] #[1, 1, 1, 1], inputRefs := #[inRef], outTy := { shape := #[1, c, 1, w], dtype := dtype } }
      let aSteps : Array TypedCoreStep := Array.ofFn (n := pAfter) fun i =>
        { suffix := joinSuffix tag s!"rfa_{i.val}", op := .slice #[0, 0, d - 2 - i.val, 0] #[1, c, d - 2 - i.val + 1, w] #[1, 1, 1, 1], inputRefs := #[inRef], outTy := { shape := #[1, c, 1, w], dtype := dtype } }
      let bRefs : Array Nat := Array.ofFn (n := pBefore) fun i => steps0.size + i.val + 1
      let aRefs : Array Nat := Array.ofFn (n := pAfter) fun i => steps0.size + pBefore + i.val + 1
      let catStep : TypedCoreStep := { suffix := tag, op := .concat 2, inputRefs := bRefs ++ #[inRef] ++ aRefs, outTy := { shape := #[1, c, pBefore + d + pAfter, w], dtype := dtype } }
      let bSteps0 : Array TypedCoreStep := Array.ofFn (n := pBefore) fun i =>
        { suffix := joinSuffix "" s!"rfb_{i.val}", op := .slice #[0, 0, pBefore - i.val, 0] #[1, c, pBefore - i.val + 1, w] #[1, 1, 1, 1], inputRefs := #[0], outTy := { shape := #[1, c, 1, w], dtype := dtype } }
      let aSteps0 : Array TypedCoreStep := Array.ofFn (n := pAfter) fun i =>
        { suffix := joinSuffix "" s!"rfa_{i.val}", op := .slice #[0, 0, d - 2 - i.val, 0] #[1, c, d - 2 - i.val + 1, w] #[1, 1, 1, 1], inputRefs := #[0], outTy := { shape := #[1, c, 1, w], dtype := dtype } }
      let bRefs0 : Array Nat := Array.ofFn (n := pBefore) fun i => (#[] : Array TypedCoreStep).size + i.val + 1
      let aRefs0 : Array Nat := Array.ofFn (n := pAfter) fun i => (#[] : Array TypedCoreStep).size + pBefore + i.val + 1
      let catStep0 : TypedCoreStep := { suffix := "", op := .concat 2, inputRefs := bRefs0 ++ #[0] ++ aRefs0, outTy := { shape := #[1, c, pBefore + d + pAfter, w], dtype := dtype } }
      let shifted := (bSteps ++ aSteps).push catStep
      let subRefl := (#[] ++ bSteps0 ++ aSteps0).push catStep0
      have hShEq : (steps0 ++ bSteps ++ aSteps).push catStep = steps0 ++ shifted := by
        apply Array.toList_inj.mp; simp [shifted]
      have hShSz : shifted.size = pBefore + pAfter + 1 := by simp [shifted, bSteps, aSteps]; omega
      have hSubSz : subRefl.size = pBefore + pAfter + 1 := by simp [subRefl, bSteps0, aSteps0]; omega
      have hMapB : bRefs0.map (fun r => if r == 0 then inRef else steps0.size + r) = bRefs := by
        apply Array.ext (by simp [bRefs0, bRefs])
        intro i hi1 _
        simp only [bRefs0, bRefs, Array.getElem_map, Array.getElem_ofFn, Array.size_empty, Nat.zero_add]
        have hne : (i + 1 == 0) = false := beq_false_of_ne (by omega)
        simp only [hne, Bool.false_eq_true, ↓reduceIte]; omega
      have hMapA : aRefs0.map (fun r => if r == 0 then inRef else steps0.size + r) = aRefs := by
        apply Array.ext (by simp [aRefs0, aRefs])
        intro i hi1 _
        simp only [aRefs0, aRefs, Array.getElem_map, Array.getElem_ofFn, Array.size_empty, Nat.zero_add]
        have hne : (pBefore + i + 1 == 0) = false := beq_false_of_ne (by omega)
        simp only [hne, Bool.false_eq_true, ↓reduceIte]; omega
      have hneEmp : subRefl.isEmpty = false := by simp [Array.isEmpty, hSubSz]
      change ∃ (sh : Array TypedCoreStep) (hSz : sh.size = subRefl.size),
        ((steps0 ++ bSteps ++ aSteps).push catStep) = steps0 ++ sh ∧
        ((steps0 ++ bSteps ++ aSteps).push catStep).size = (if subRefl.isEmpty then inRef else steps0.size + subRefl.size) ∧
        ∀ j (hj : j < subRefl.size),
          (sh[j]'(by omega)).op = subRefl[j].op ∧
          (sh[j]'(by omega)).outTy = subRefl[j].outTy ∧
          (sh[j]'(by omega)).inputRefs = subRefl[j].inputRefs.map (fun r => if r == 0 then inRef else steps0.size + r)
      refine ⟨shifted, by omega, hShEq, ?_, fun j hj => ?_⟩
      · rw [hShEq, Array.size_append, hneEmp]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · have hjLt : j < pBefore + pAfter + 1 := by omega
        by_cases h1 : j < pBefore
        · have hG1 : shifted[j]'(by omega) = bSteps[j]'(by simp [bSteps]; exact h1) := by
            simp only [shifted]
            rw [Array.getElem_push_lt (by simp [bSteps, aSteps]; omega),
                Array.getElem_append_left (by simp [bSteps]; exact h1)]
          have hG2 : subRefl[j]'hj = bSteps0[j]'(by simp [bSteps0]; exact h1) := by
            simp only [subRefl]
            rw [Array.getElem_push_lt (by simp [bSteps0, aSteps0]; omega),
                Array.getElem_append_left (by simp [bSteps0]; exact h1),
                Array.getElem_append_right (by simp)]
            simp
          rw [hG1, hG2]; simp [bSteps, bSteps0]
        · by_cases h2 : j < pBefore + pAfter
          · have hG1 : shifted[j]'(by omega) = aSteps[j - pBefore]'(by simp [aSteps]; omega) := by
              simp only [shifted]
              rw [Array.getElem_push_lt (by simp [bSteps, aSteps]; omega),
                  Array.getElem_append_right (by simp [bSteps]; omega)]
              simp [bSteps]
            have hG2 : subRefl[j]'hj = aSteps0[j - pBefore]'(by simp [aSteps0]; omega) := by
              simp only [subRefl]
              rw [Array.getElem_push_lt (by simp [bSteps0, aSteps0]; omega),
                  Array.getElem_append_right (by simp [bSteps0]; omega)]
              simp [bSteps0]
            rw [hG1, hG2]; simp [aSteps, aSteps0]
          · have hjEq : j = pBefore + pAfter := by omega
            have hG1 : shifted[j]'(by omega) = catStep := by
              have hszBA : (bSteps ++ aSteps).size = j := by simp [bSteps, aSteps]; omega
              have h1 : ((bSteps ++ aSteps).push catStep)[(bSteps ++ aSteps).size]'(by simp) = catStep :=
                Array.getElem_push_eq
              simpa [shifted, hszBA] using h1
            have hG2 : subRefl[j]'hj = catStep0 := by
              have hszBA : bSteps0.size + aSteps0.size = j := by simp [bSteps0, aSteps0]; omega
              have h1 : subRefl[(#[] ++ bSteps0 ++ aSteps0).size]'(by simp [subRefl]) = catStep0 :=
                Array.getElem_push_eq
              simpa [hszBA] using h1
            rw [hG1, hG2]
            refine ⟨rfl, rfl, ?_⟩
            simp only [catStep, catStep0, Array.map_append]
            have hMap0 : Array.map (fun r => if (r == 0) = true then inRef else steps0.size + r) #[0] = #[inRef] := by simp
            rw [hMapB, hMapA, hMap0]

private theorem lowerSpatialPadSteps_hOnly_eq (dtype : DType) (plan : PadPlan) (needsGuard : Bool)
    (hEl : plan.isElided = (plan.pT == 0 && plan.pB == 0 && plan.pL == 0 && plan.pR == 0))
    (hpL : plan.pL = 0) (hpR : plan.pR = 0) :
    lowerSpatialPadSteps dtype plan needsGuard =
      lowerAxis2PadSteps dtype plan.c plan.h plan.w plan.pT plan.pB plan.mode plan.constValBits := by
  unfold lowerSpatialPadSteps
  by_cases hel : plan.isElided = true
  · simp only [hel, ↓reduceIte]
    rw [hEl] at hel
    have hpT : plan.pT = 0 := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hel; exact hel.1.1.1
    have hpB : plan.pB = 0 := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hel; exact hel.1.1.2
    unfold lowerAxis2PadSteps appendAxis2PadSteps
    simp [hpT, hpB]
  · simp only [hel, Bool.false_eq_true, ↓reduceIte]
    unfold appendSpatialPadSteps lowerAxis2PadSteps
    simp [Id.run, hpL, hpR, pure, Pure.pure]

private theorem padAxis2_eq_padSpatial2D_wZero {c h w pT pB : Nat} {mode : PadMode} {constValBits : UInt16}
    (_hc : c > 0) (hh : h > 0) (_hw : w > 0)
    (x : TensorVal UInt16) (hxSh : x.shape = [1, c, h, w])
    {ch row col : Nat} (hch : ch < c) (_hrow : row < pT + h + pB) (hcol : col < w) :
    padAxis2SpecElem x h pT mode constValBits ch row col =
      padSpatial2DSpecElem x h w pT 0 mode constValBits ch row col := by
  unfold padAxis2SpecElem padSpatial2DSpecElem
  cases mode with
  | constant =>
    have hvc0 : ValidCoords x.shape [0, ch, 0, col] := hxSh ▸ validCoords_4D hch hh hcol
    have hx0 := tensorAtCoords_of_valid x [0, ch, 0, col] hvc0
    by_cases h1 : row < pT
    · have hnot : ¬ (pT ≤ row ∧ row < pT + h ∧ 0 ≤ col ∧ col < 0 + w) := by omega
      simp only [h1, ↓reduceIte, hnot, hx0, Option.map_some]
      exact congrArg some (evalDagUnaryOp_linearAct_zero_indep _ f16PosZero constValBits)
    · by_cases h2 : row < pT + h
      · have hcond : pT ≤ row ∧ row < pT + h ∧ 0 ≤ col ∧ col < 0 + w := by omega
        simp only [h1, h2, hcond, ↓reduceIte, Nat.sub_zero, and_self]
      · simp only [h1, h2, ↓reduceIte, hx0, Option.map_some, and_false, false_and]
        exact congrArg some (evalDagUnaryOp_linearAct_zero_indep _ f16PosZero constValBits)
  | edge =>
    have hcol0 : ¬ (col < 0) := by omega
    by_cases h1 : row < pT
    · simp [h1, hcol0, hcol]
    · by_cases h2 : row < pT + h
      · simp [h1, h2, hcol0, hcol]
      · simp [h1, h2, hcol0, hcol]
  | reflect =>
    have hcol0 : ¬ (col < 0) := by omega
    by_cases h1 : row < pT
    · simp [h1, hcol0, hcol]
    · by_cases h2 : row < pT + h
      · simp [h1, h2, hcol0, hcol]
      · simp [h1, h2, hcol0, hcol]

private theorem lowerSpatialPadSteps_untiled_sound (plan : PadPlan)
    (hc : plan.c > 0) (hh : plan.h > 0) (hw : plan.w > 0)
    (hOutSh : plan.outShape = #[1, plan.c, plan.h + plan.pT + plan.pB, plan.w + plan.pL + plan.pR])
    (hEl : plan.isElided = (plan.pT == 0 && plan.pB == 0 && plan.pL == 0 && plan.pR == 0))
    (hrefl : plan.mode = .reflect → plan.pT < plan.h ∧ plan.pB < plan.h ∧ plan.pL < plan.w ∧ plan.pR < plan.w)
    (hH1 : plan.pT + plan.h + plan.pB ≤ 128)
    (hW1 : plan.pL + plan.w + plan.pR ≤ 128) :
    let steps := lowerSpatialPadSteps .fp16 plan false
    Wave5StepsScoped steps ∧
    ∀ (target : Target) (x : TensorVal UInt16) (env : Env UInt16),
      x.shape = [1, plan.c, plan.h, plan.w] → env 0 = some x →
      ∃ y, evalCoreFp16Outputs (mkWave5CoreGraph target { shape := #[1, plan.c, plan.h, plan.w], dtype := .fp16 } steps) env = some [y] ∧
        y.shape = plan.outShape.toList ∧
        ∀ ch row col, ch < plan.c → row < plan.pT + plan.h + plan.pB → col < plan.pL + plan.w + plan.pR →
          tensorAtCoords? y [0, ch, row, col] =
            padSpatial2DSpecElem x plan.h plan.w plan.pT plan.pL plan.mode plan.constValBits ch row col := by
  dsimp only
  have hOutEq : [1, plan.c, plan.pT + plan.h + plan.pB, plan.pL + plan.w + plan.pR] = plan.outShape.toList := by
    rw [hOutSh]; simp only [List.cons.injEq, true_and, and_true]; exact ⟨by omega, by omega⟩
  by_cases hwZero : plan.pL = 0 ∧ plan.pR = 0
  · rw [lowerSpatialPadSteps_hOnly_eq .fp16 plan false hEl hwZero.1 hwZero.2]
    have h1D := lowerAxis2PadSteps_sound plan.c plan.h plan.w plan.pT plan.pB plan.mode plan.constValBits
      hc hh hw (fun hr => let h := hrefl hr; ⟨h.1, h.2.1⟩)
    refine ⟨h1D.1, fun target x env hxSh hEnv0 => ?_⟩
    obtain ⟨y, hyEv, hySh, hyAt⟩ := h1D.2 target x env hxSh hEnv0
    refine ⟨y, hyEv, by rw [← hOutEq, hwZero.1, hwZero.2]; simpa using hySh, fun ch row col hch hrow hcol => ?_⟩
    have hcolW : col < plan.w := by omega
    rw [hyAt ch row col hch hrow hcolW, hwZero.1]
    exact padAxis2_eq_padSpatial2D_wZero (pB := plan.pB) hc hh hw x hxSh hch hrow hcolW
  · have hnotLR : (plan.pL == 0 && plan.pR == 0) = false := by
      cases hL : (plan.pL == 0) <;> cases hR : (plan.pR == 0) <;> simp_all
    have hnotEl : plan.isElided = false := by
      rw [hEl]; simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases hL : plan.pL = 0
      · right; omega
      · left; right; exact hL
    let c := plan.c; let h := plan.h; let w := plan.w
    let pT := plan.pT; let pL := plan.pL; let pB := plan.pB; let pR := plan.pR
    let mode := plan.mode; let cBits := plan.constValBits
    let h1 := pT + h + pB
    let w1 := pL + w + pR
    have hh1Pos : h1 > 0 := by omega
    have hw1Pos : w1 > 0 := by omega
    have hFast : (decide (h1 > 0) && decide (h1 ≤ 128) && decide (w1 ≤ 128)) = true := by
      simp [h1, w1, hh1Pos, hH1, hW1, pT, h, pB, pL, w, pR]
    let resH := appendAxis2PadSteps 0 .fp16 c h w pT pB mode cBits (joinSuffix "" "h") #[]
    let hRef := resH.1
    let steps1 := resH.2
    let tr1Step : TypedCoreStep := {
      suffix := joinSuffix (joinSuffix "" "w") "tr1"
      op := .transpose #[0, 1, 3, 2]
      inputRefs := #[hRef]
      outTy := { shape := #[1, c, w, h1], dtype := .fp16 }
    }
    let stepsTr1 := steps1.push tr1Step
    let trInRef := stepsTr1.size
    let resW := appendAxis2PadSteps trInRef .fp16 c w h1 pL pR mode cBits (joinSuffix (joinSuffix "" "w") "pad") stepsTr1
    let padTrRef := resW.1
    let steps2 := resW.2
    let tr2Step : TypedCoreStep := {
      suffix := ""
      op := .transpose #[0, 1, 3, 2]
      inputRefs := #[padTrRef]
      outTy := { shape := #[1, c, h1, w1], dtype := .fp16 }
    }
    let stepsFinal := steps2.push tr2Step
    have hStepsEq : lowerSpatialPadSteps .fp16 plan false = stepsFinal := by
      unfold lowerSpatialPadSteps
      simp only [hnotEl, Bool.false_eq_true, ↓reduceIte]
      unfold appendSpatialPadSteps
      simp only [Id.run, hnotLR, Bool.false_eq_true, ↓reduceIte]
      have hFast' : (decide (plan.pT + plan.h + plan.pB > 0) && decide (plan.pT + plan.h + plan.pB ≤ 128) && decide (plan.pL + plan.w + plan.pR ≤ 128)) = true := hFast
      simp only [hFast', ↓reduceIte, Bool.not_false, pure, Pure.pure]
      rfl
    rw [hStepsEq]
    -- Stage 1: H-pad via lowerAxis2PadSteps_sound_sem + appendAxis2PadSteps_eq_append_shifted
    have hSubH := lowerAxis2PadSteps_sound_sem c h w pT pB mode cBits hc hh hw (fun hr => let r := hrefl hr; ⟨r.1, r.2.1⟩)
    obtain ⟨shiftedH, hShHSz, hSt1Eq, hHRefEq, hShiftH⟩ :=
      appendAxis2PadSteps_eq_append_shifted 0 .fp16 c h w pT pB mode cBits (joinSuffix "" "h") #[]
    have hSt1Sh : steps1 = shiftedH := by simpa [steps1, resH] using hSt1Eq
    have hSc1 : Wave5StepsScoped steps1 := by
      have h0 : Wave5StepsScoped (#[] ++ shiftedH) :=
        wave5StepsScoped_append_shifted (fun _ hk => by cases hk) hSubH.1 (Nat.zero_le _) hShHSz (fun j hj => (hShiftH j hj).2.2)
      simpa [hSt1Sh] using h0
    have hHRefLe : hRef ≤ steps1.size := by
      have : hRef = if (lowerAxis2PadSteps .fp16 c h w pT pB mode cBits).isEmpty then 0 else 0 + (lowerAxis2PadSteps .fp16 c h w pT pB mode cBits).size := by
        simpa [hRef, resH] using hHRefEq
      rw [this, hSt1Sh, hShHSz]; split <;> omega
    have hScTr1 : Wave5StepsScoped stepsTr1 := by
      intro k hk r hr
      by_cases hlt : k < steps1.size
      · rw [Array.getElem_push_lt hlt] at hr; exact hSc1 k hlt r hr
      · have hkEq : k = steps1.size := by simp [stepsTr1] at hk; omega
        subst hkEq
        have hget : stepsTr1[steps1.size]'(by simp [stepsTr1]) = tr1Step := Array.getElem_push_eq
        rw [hget] at hr
        simp only [tr1Step, List.mem_singleton] at hr
        omega
    -- Stage 3: W-pad via lowerAxis2PadSteps_sound_sem + appendAxis2PadSteps_eq_append_shifted
    have hSubW := lowerAxis2PadSteps_sound_sem c w h1 pL pR mode cBits hc hw hh1Pos (fun hr => let r := hrefl hr; ⟨r.2.2.1, r.2.2.2⟩)
    obtain ⟨shiftedW, hShWSz, hSt2Eq, hPadTrRefEq, hShiftW⟩ :=
      appendAxis2PadSteps_eq_append_shifted trInRef .fp16 c w h1 pL pR mode cBits (joinSuffix (joinSuffix "" "w") "pad") stepsTr1
    have hSt2 : steps2 = stepsTr1 ++ shiftedW := hSt2Eq
    have hSc2 : Wave5StepsScoped steps2 := by
      rw [hSt2]
      exact wave5StepsScoped_append_shifted hScTr1 hSubW.1 (Nat.le_refl _) hShWSz (fun j hj => (hShiftW j hj).2.2)
    have hPadTrRefLe : padTrRef ≤ steps2.size := by
      have hsz2 : steps2.size = stepsTr1.size + shiftedW.size := by rw [hSt2, Array.size_append]
      have hpad2 : padTrRef = if (lowerAxis2PadSteps .fp16 c w h1 pL pR mode cBits).isEmpty then trInRef else stepsTr1.size + (lowerAxis2PadSteps .fp16 c w h1 pL pR mode cBits).size :=
        hPadTrRefEq
      rw [hsz2, hpad2, hShWSz]; dsimp only [trInRef]; split <;> omega
    have hScFinal : Wave5StepsScoped stepsFinal := by
      intro k hk r hr
      by_cases hlt : k < steps2.size
      · rw [Array.getElem_push_lt hlt] at hr; exact hSc2 k hlt r hr
      · have hkEq : k = steps2.size := by simp [stepsFinal] at hk; omega
        subst hkEq
        have hget : stepsFinal[steps2.size]'(by simp [stepsFinal]) = tr2Step := Array.getElem_push_eq
        rw [hget] at hr
        simp only [tr2Step, List.mem_singleton] at hr
        omega
    refine ⟨hScFinal, fun target x env hxSh hEnv0 => ?_⟩
    -- Obtain semantic results of all 4 stages
    obtain ⟨yH, hyHEv, hyHSh, hyHAt⟩ := hSubH.2 target x (Env.set Env.empty 0 x) hxSh (by simp [Env.set])
    obtain ⟨yT1, hyT1Ev, hyT1Sh, hyT1At⟩ := evalTranspose_4D_0132 hc hh1Pos hw yH hyHSh
    obtain ⟨yPadT, hyPadTEv, hyPadTSh, hyPadTAt⟩ := hSubW.2 target yT1 (Env.set Env.empty 0 yT1) hyT1Sh (by simp [Env.set])
    obtain ⟨y, hyEv, hySh, hyAt⟩ := evalTranspose_4D_0132 hc hw1Pos hh1Pos yPadT hyPadTSh
    -- Execute all 4 stages through evalNodes on mkWave5CoreGraph
    obtain ⟨env1, hEv1, hEnv1H⟩ := evalNodes_shifted_steps hSubH.1 (Nat.zero_le 0) hEnv0 hxSh hShHSz hShiftH hyHEv
    have hEnv1H' : env1 hRef = some yH := by simpa [hRef, resH, hHRefEq] using hEnv1H
    let ndTr1 : IRNode CoreOp := {
      name := tr1Step.nodeName "op", op := tr1Step.op,
      inputs := tr1Step.inputRefs, outputs := #[(steps1.size + 1, tr1Step.outTy)]
    }
    have hTr1Op : coreFp16Sem.evalOp (.transpose #[0, 1, 3, 2]) [yH] [{ shape := #[1, c, w, h1], dtype := .fp16 }] = some [yT1] := by
      rw [coreFp16Sem_viewLawful.transpose_law _ _ _ _ rfl, hyT1Ev]; rfl
    let env2 := Env.set env1 (steps1.size + 1) yT1
    have hEvTr1 : evalNodes coreFp16Sem env1 [ndTr1] = some env2 :=
      evalNodes_cons_step rfl (by simp [ndTr1, tr1Step, lookupAll, hEnv1H']) hTr1Op hyT1Sh
    have hEnv2Tr1 : env2 trInRef = some yT1 := by
      have : trInRef = steps1.size + 1 := by simp [trInRef, stepsTr1]
      simp [env2, this, Env.set]
    obtain ⟨env3, hEv3, hEnv3W⟩ := evalNodes_shifted_steps hSubW.1 (Nat.le_refl _) hEnv2Tr1 hyT1Sh hShWSz hShiftW hyPadTEv
    have hEnv3W' : env3 padTrRef = some yPadT := by simpa [padTrRef, resW, hPadTrRefEq] using hEnv3W
    let ndTr2 : IRNode CoreOp := {
      name := tr2Step.nodeName "op", op := tr2Step.op,
      inputs := tr2Step.inputRefs, outputs := #[(steps2.size + 1, tr2Step.outTy)]
    }
    have hTr2Op : coreFp16Sem.evalOp (.transpose #[0, 1, 3, 2]) [yPadT] [{ shape := #[1, c, h1, w1], dtype := .fp16 }] = some [y] := by
      rw [coreFp16Sem_viewLawful.transpose_law _ _ _ _ rfl, hyEv]; rfl
    let env4 := Env.set env3 (steps2.size + 1) y
    have hEvTr2 : evalNodes coreFp16Sem env3 [ndTr2] = some env4 :=
      evalNodes_cons_step rfl (by simp [ndTr2, tr2Step, lookupAll, hEnv3W']) hTr2Op hySh
    -- Show the node list of mkWave5CoreGraph splits into those exact 4 segments
    let seg1 : List (IRNode CoreOp) := List.ofFn (n := shiftedH.size) fun j =>
      { name := shiftedH[j.val].nodeName "op", op := shiftedH[j.val].op,
        inputs := shiftedH[j.val].inputRefs, outputs := #[(0 + j.val + 1, shiftedH[j.val].outTy)] }
    let seg3 : List (IRNode CoreOp) := List.ofFn (n := shiftedW.size) fun j =>
      { name := shiftedW[j.val].nodeName "op", op := shiftedW[j.val].op,
        inputs := shiftedW[j.val].inputRefs, outputs := #[(stepsTr1.size + j.val + 1, shiftedW[j.val].outTy)] }
    have hNodesDecomp :
        (mkWave5CoreGraph target { shape := #[1, c, h, w], dtype := .fp16 } stepsFinal).nodes.toList =
        seg1 ++ [ndTr1] ++ seg3 ++ [ndTr2] := by
      have hSzF : stepsFinal.size = shiftedH.size + 1 + shiftedW.size + 1 := by
        simp only [stepsFinal, Array.size_push, hSt2, Array.size_append, stepsTr1, hSt1Sh]
      refine List.ext_getElem (by simp [mkWave5CoreGraph, seg1, seg3, hSzF]; omega) fun i hi1 hi2 => ?_
      have hiF : i < stepsFinal.size := by simpa [mkWave5CoreGraph] using hi1
      simp only [mkWave5CoreGraph, Array.toList_ofFn, List.getElem_ofFn]
      by_cases h1i : i < shiftedH.size
      · have hStepI : stepsFinal[i]'hiF = shiftedH[i]'h1i := by
          simp only [stepsFinal]
          rw [Array.getElem_push_lt (by rw [hSt2, Array.size_append]; simp [stepsTr1, hSt1Sh]; omega)]
          have hStep2I : steps2[i]'(by rw [hSt2, Array.size_append]; simp [stepsTr1, hSt1Sh]; omega) =
              (stepsTr1 ++ shiftedW)[i]'(by simp [stepsTr1, hSt1Sh]; omega) := by simp only [hSt2]
          rw [hStep2I, Array.getElem_append_left (by simp [stepsTr1, hSt1Sh]; omega)]
          simp only [stepsTr1]
          rw [Array.getElem_push_lt (by rw [hSt1Sh]; exact h1i)]
          simp only [hSt1Sh]
        have hRhs : (seg1 ++ [ndTr1] ++ seg3 ++ [ndTr2])[i]'hi2 = seg1[i]'(by simp [seg1]; exact h1i) := by
          rw [List.getElem_append_left (by simp [seg1, seg3]; omega),
              List.getElem_append_left (by simp [seg1]; omega),
              List.getElem_append_left (by simp [seg1]; exact h1i)]
        rw [hStepI, hRhs]; simp [seg1]
      · by_cases h2i : i = shiftedH.size
        · subst h2i
          have hStepI : stepsFinal[shiftedH.size]'hiF = tr1Step := by
            simp only [stepsFinal]
            rw [Array.getElem_push_lt (by rw [hSt2, Array.size_append]; simp [stepsTr1, hSt1Sh]; omega)]
            have hStep2I : steps2[shiftedH.size]'(by rw [hSt2, Array.size_append]; simp [stepsTr1, hSt1Sh]; omega) =
                (stepsTr1 ++ shiftedW)[shiftedH.size]'(by simp [stepsTr1, hSt1Sh]; omega) := by simp only [hSt2]
            rw [hStep2I, Array.getElem_append_left (by simp [stepsTr1, hSt1Sh])]
            have : stepsTr1[steps1.size]'(by simp [stepsTr1]) = tr1Step := Array.getElem_push_eq
            simpa [hSt1Sh] using this
          have hRhs : (seg1 ++ [ndTr1] ++ seg3 ++ [ndTr2])[shiftedH.size]'hi2 = ndTr1 := by
            rw [List.getElem_append_left (by simp [seg1, seg3]),
                List.getElem_append_left (by simp [seg1]),
                List.getElem_append_right (by simp [seg1])]
            simp [seg1]
          rw [hStepI, hRhs]; simp [ndTr1, hSt1Sh]
        · by_cases h3i : i < shiftedH.size + 1 + shiftedW.size
          · have hjW : i - (shiftedH.size + 1) < shiftedW.size := by omega
            have hStepI : stepsFinal[i]'hiF = shiftedW[i - (shiftedH.size + 1)]'hjW := by
              simp only [stepsFinal]
              rw [Array.getElem_push_lt (by rw [hSt2, Array.size_append]; simp [stepsTr1, hSt1Sh]; omega)]
              have hStep2I : steps2[i]'(by rw [hSt2, Array.size_append]; simp [stepsTr1, hSt1Sh]; omega) =
                  (stepsTr1 ++ shiftedW)[i]'(by simp [stepsTr1, hSt1Sh]; omega) := by simp only [hSt2]
              rw [hStep2I, Array.getElem_append_right (by simp [stepsTr1, hSt1Sh]; omega)]
              simp [stepsTr1, hSt1Sh]
            have hRhs : (seg1 ++ [ndTr1] ++ seg3 ++ [ndTr2])[i]'hi2 = seg3[i - (shiftedH.size + 1)]'(by simp [seg3]; exact hjW) := by
              rw [List.getElem_append_left (by simp [seg1, seg3]; omega),
                  List.getElem_append_right (by simp [seg1]; omega)]
              simp [seg1]
            rw [hStepI, hRhs]
            simp only [seg3, List.getElem_ofFn]
            have hIdEq : i + 1 = stepsTr1.size + (i - (shiftedH.size + 1)) + 1 := by
              simp [stepsTr1, hSt1Sh]; omega
            rw [hIdEq]
          · have hiLast : i = shiftedH.size + 1 + shiftedW.size := by omega
            have hStepI : stepsFinal[i]'hiF = tr2Step := by
              have hsz2 : steps2.size = i := by
                dsimp only [steps2, resW]; rw [hSt2Eq, Array.size_append]; simp [stepsTr1, hSt1Sh]; omega
              have : stepsFinal[steps2.size]'(by simp [stepsFinal]) = tr2Step := Array.getElem_push_eq
              simpa [hsz2] using this
            have hRhs : (seg1 ++ [ndTr1] ++ seg3 ++ [ndTr2])[i]'hi2 = ndTr2 := by
              rw [List.getElem_append_right (by simp [seg1, seg3]; omega)]
              simp [seg1, seg3, hiLast]
            rw [hStepI, hRhs]
            have hIdEq : i + 1 = steps2.size + 1 := by
              dsimp only [steps2, resW]; rw [hSt2Eq, Array.size_append]; simp [stepsTr1, hSt1Sh]; omega
            simp [ndTr2, hIdEq]
    have hGraphSem : evalGraphOutputs coreFp16Sem (mkWave5CoreGraph target { shape := #[1, c, h, w], dtype := .fp16 } stepsFinal) env = some [y] := by
      have hInM : inputShapesMatch env (mkWave5CoreGraph target { shape := #[1, c, h, w], dtype := .fp16 } stepsFinal).inputs.toList = true := by
        simp [mkWave5CoreGraph, inputShapesMatch, hEnv0, hxSh, c, h, w]
      unfold evalGraphOutputs evalGraph
      simp only [hInM, ↓reduceIte, hNodesDecomp]
      rw [evalNodes_append, evalNodes_append, evalNodes_append, hEv1]
      dsimp only
      rw [hEvTr1]; dsimp only
      rw [hEv3]; dsimp only
      rw [hEvTr2]; dsimp only
      have hOutId : stepsFinal.size = steps2.size + 1 := by simp [stepsFinal]
      simp [mkWave5CoreGraph, hOutId, lookupAll, env4, Env.set]
    refine ⟨y, evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs _ _ _ hGraphSem, by rw [hySh, hOutEq], fun ch row col hch hrow hcol => ?_⟩
    rw [hyAt ch row col hch hrow hcol, hyPadTAt ch col row hch hcol hrow]
    unfold padAxis2SpecElem padSpatial2DSpecElem
    have hc' : c > 0 := hc
    have hh' : h > 0 := hh
    have hw' : w > 0 := hw
    have hch' : ch < c := hch
    have hrow' : row < pT + h + pB := hrow
    have hcol' : col < pL + w + pR := hcol
    cases hMode : plan.mode with
    | constant =>
      simp only [mode, hMode]
      by_cases hc1 : col < pL
      · have hnot : ¬ (plan.pT ≤ row ∧ row < plan.pT + plan.h ∧ plan.pL ≤ col ∧ col < plan.pL + plan.w) := by
          dsimp only [pL] at hc1; omega
        have hvcT : ValidCoords yT1.shape [0, ch, 0, row] := hyT1Sh ▸ validCoords_4D hch hw hrow
        simp only [hc1, ↓reduceIte, hnot, tensorAtCoords_of_valid yT1 _ hvcT, Option.map_some]
        exact congrArg some (evalDagUnaryOp_linearAct_zero_indep _ f16PosZero cBits)
      · by_cases hc2 : col < pL + w
        · simp only [hc1, hc2, ↓reduceIte]
          have hcolIn : col - pL < w := by omega
          rw [hyT1At ch (col - pL) row hch hcolIn hrow, hyHAt ch row (col - pL) hch hrow hcolIn]
          unfold padAxis2SpecElem
          simp only [mode, hMode]
          have hvc0 : ValidCoords x.shape [0, ch, 0, col - pL] := hxSh ▸ validCoords_4D hch hh hcolIn
          by_cases hr1 : row < pT
          · have hnot : ¬ (plan.pT ≤ row ∧ row < plan.pT + plan.h ∧ plan.pL ≤ col ∧ col < plan.pL + plan.w) := by
              dsimp only [pT] at hr1; omega
            simp only [hr1, ↓reduceIte, hnot, tensorAtCoords_of_valid x _ hvc0, Option.map_some]
            exact congrArg some (evalDagUnaryOp_linearAct_zero_indep _ f16PosZero cBits)
          · by_cases hr2 : row < pT + h
            · have hcond : plan.pT ≤ row ∧ row < plan.pT + plan.h ∧ plan.pL ≤ col ∧ col < plan.pL + plan.w := by
                dsimp only [pT, pL, h, w] at hr1 hr2 hc1 hc2; omega
              simp only [hr1, hr2, hcond, and_self, ↓reduceIte, pT, pL]
            · have hnot : ¬ (plan.pT ≤ row ∧ row < plan.pT + plan.h ∧ plan.pL ≤ col ∧ col < plan.pL + plan.w) := by
                dsimp only [pT, h] at hr2; omega
              simp only [hr1, hr2, hnot, ↓reduceIte, tensorAtCoords_of_valid x _ hvc0, Option.map_some]
              exact congrArg some (evalDagUnaryOp_linearAct_zero_indep _ f16PosZero cBits)
        · have hnot : ¬ (plan.pT ≤ row ∧ row < plan.pT + plan.h ∧ plan.pL ≤ col ∧ col < plan.pL + plan.w) := by
            dsimp only [pL, w] at hc2; omega
          have hvcT : ValidCoords yT1.shape [0, ch, 0, row] := hyT1Sh ▸ validCoords_4D hch hw hrow
          simp only [hc1, hc2, ↓reduceIte, hnot, tensorAtCoords_of_valid yT1 _ hvcT, Option.map_some]
          exact congrArg some (evalDagUnaryOp_linearAct_zero_indep _ f16PosZero cBits)
    | edge =>
      simp only [mode, hMode]
      have hsrcC : (if col < pL then 0 else if col < pL + w then col - pL else w - 1) < w := by
        by_cases hc1 : col < pL
        · simp [hc1, hw']
        · by_cases hc2 : col < pL + w <;> simp [hc1, hc2] <;> omega
      have hstep1 :
          (if col < pL then tensorAtCoords? yT1 [0, ch, 0, row]
           else if col < pL + w then tensorAtCoords? yT1 [0, ch, col - pL, row]
           else tensorAtCoords? yT1 [0, ch, w - 1, row]) =
          tensorAtCoords? yT1 [0, ch, (if col < pL then 0 else if col < pL + w then col - pL else w - 1), row] := by
        by_cases hc1 : col < pL
        · simp [hc1]
        · by_cases hc2 : col < pL + w <;> simp [hc1, hc2]
      rw [hstep1, hyT1At ch _ row hch hsrcC hrow, hyHAt ch row _ hch hrow hsrcC]
      unfold padAxis2SpecElem
      simp only [mode, hMode]
      by_cases hr1 : row < pT
      · simp [hr1, pT, pL, w]
      · by_cases hr2 : row < pT + h <;> simp [hr1, hr2, pT, pL, h, w]
    | reflect =>
      simp only [mode, hMode]
      have href := hrefl hMode
      have hsrcC : (if col < pL then pL - col else if col < pL + w then col - pL else w - 2 - (col - (pL + w))) < w := by
        dsimp only [pL, pR, w] at *
        by_cases hc1 : col < plan.pL
        · simp [hc1]; omega
        · by_cases hc2 : col < plan.pL + plan.w <;> simp [hc1, hc2] <;> omega
      have hstep1 :
          (if col < pL then tensorAtCoords? yT1 [0, ch, pL - col, row]
           else if col < pL + w then tensorAtCoords? yT1 [0, ch, col - pL, row]
           else tensorAtCoords? yT1 [0, ch, w - 2 - (col - (pL + w)), row]) =
          tensorAtCoords? yT1 [0, ch, (if col < pL then pL - col else if col < pL + w then col - pL else w - 2 - (col - (pL + w))), row] := by
        by_cases hc1 : col < pL
        · simp [hc1]
        · by_cases hc2 : col < pL + w <;> simp [hc1, hc2]
      rw [hstep1, hyT1At ch _ row hch hsrcC hrow, hyHAt ch row _ hch hrow hsrcC]
      unfold padAxis2SpecElem
      simp only [mode, hMode]
      by_cases hr1 : row < pT
      · simp [hr1, pT, pL, w]
      · by_cases hr2 : row < pT + h <;> simp [hr1, hr2, pT, pL, h, w]

private theorem checkNonNegPadsAux_ok :
    ∀ (l : List Int), checkNonNegPadsAux l = .ok () → ∀ p ∈ l, p ≥ 0 := by
  intro l
  induction l with
  | nil => intro _ _ hp; cases hp
  | cons p rest ih =>
    intro h q hq
    unfold checkNonNegPadsAux at h
    by_cases hneg : p < 0
    · simp only [hneg, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at h; cases h
    · simp only [hneg, ↓reduceIte] at h
      rcases List.mem_cons.mp hq with rfl | hq'
      · omega
      · exact ih h q hq'

private theorem scatterPadAxesAux_invariants (rawPads rawAxes : Array Int)
    (hPadsSz : rawPads.size = 2 * rawAxes.size) :
    ∀ (rem i : Nat) (seen0 : Array Bool) (full0 : Array Int)
      (seen : Array Bool) (full : Array Int),
      i + rem = rawAxes.size →
      seen0.size = 4 → full0.size = 8 →
      scatterPadAxesAux rawPads rawAxes rem i seen0 full0 = .ok (seen, full) →
      seen.size = 4 ∧ full.size = 8 ∧
      (∀ ax, ax < 4 → seen0.getD ax false = true →
        seen.getD ax false = true ∧ full.getD ax 0 = full0.getD ax 0 ∧ full.getD (4 + ax) 0 = full0.getD (4 + ax) 0) ∧
      (∀ j, i ≤ j → j < i + rem →
        let a0 := rawAxes[j]!
        let aInt := if a0 < 0 then a0 + 4 else a0
        0 ≤ aInt ∧ aInt < 4 ∧
        seen.getD aInt.toNat false = true ∧
        full.getD aInt.toNat 0 = rawPads.getD j 0 ∧
        full.getD (4 + aInt.toNat) 0 = rawPads.getD (rawAxes.size + j) 0) ∧
      (∀ ax, ax < 4 → seen0.getD ax false = false →
        (∀ j, i ≤ j → j < i + rem →
          let a0 := rawAxes[j]!
          let aInt := if a0 < 0 then a0 + 4 else a0
          aInt.toNat ≠ ax) →
        seen.getD ax false = false ∧ full.getD ax 0 = full0.getD ax 0 ∧ full.getD (4 + ax) 0 = full0.getD (4 + ax) 0) := by
  intro rem
  induction rem with
  | zero =>
    intro i seen0 full0 seen full _ hs hf h
    cases h
    exact ⟨hs, hf, fun _ _ hseen => ⟨hseen, rfl, rfl⟩,
      fun _ hlo hhi => by omega, fun _ _ hns _ => ⟨hns, rfl, rfl⟩⟩
  | succ rem ih =>
    intro i seen0 full0 seen full hir hs hf h
    unfold scatterPadAxesAux at h
    dsimp only at h
    generalize haInt : (if rawAxes[i]! < 0 then rawAxes[i]! + 4 else rawAxes[i]!) = aInt at h
    by_cases hoob : (decide (aInt < 0) || decide (aInt ≥ 4)) = true
    · simp only [hoob, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at h; cases h
    · simp only [hoob, Bool.false_eq_true, ↓reduceIte] at h
      have hBounds : 0 ≤ aInt ∧ aInt < 4 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hoob; omega
      have haxLt : aInt.toNat < 4 := by omega
      by_cases hdup : seen0[aInt.toNat]! = true
      · simp only [hdup, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at h; cases h
      · simp only [hdup, Bool.false_eq_true, ↓reduceIte] at h
        have hnotSeen0 : seen0.getD aInt.toNat false = false := by
          have hbg : seen0[aInt.toNat]! = seen0.getD aInt.toNat false := by
            rw [getElem!_pos seen0 aInt.toNat (by omega), getD_array_of_lt (by omega)]
          rw [← hbg]; exact Bool.eq_false_iff.mpr hdup
        have hiLt1 : i < rawPads.size := by omega
        have hiLt2 : rawAxes.size + i < rawPads.size := by omega
        have hp1Eq : rawPads[i]! = rawPads.getD i 0 := by
          rw [getElem!_pos rawPads i hiLt1, getD_array_of_lt hiLt1]
        have hp2Eq : rawPads[rawAxes.size + i]! = rawPads.getD (rawAxes.size + i) 0 := by
          rw [getElem!_pos rawPads (rawAxes.size + i) hiLt2, getD_array_of_lt hiLt2]
        let seen1 := seen0.set! aInt.toNat true
        let full1 := full0.set! aInt.toNat rawPads[i]!
        let full2 := full1.set! (4 + aInt.toNat) rawPads[rawAxes.size + i]!
        have hih := ih (i + 1) seen1 full2 seen full (by omega)
          (by simp [seen1, hs]) (by simp [full2, full1, hf]) h
        rcases hih with ⟨hs1, hf1, hmono, hjs, hunt⟩
        have hsetGet : ∀ {α : Type} {n : Nat} (arr : Array α) (k a : Nat) (v d : α),
            arr.size = n → k < n → a < n →
            (arr.set! k v).getD a d = if a = k then v else arr.getD a d := by
          intro α n arr k a v d hsz hk ha
          have hk' : k < arr.size := by omega
          have ha' : a < (arr.set! k v).size := by simp [Array.set!, hsz]; omega
          rw [getD_array_of_lt ha', getD_array_of_lt (by omega : a < arr.size)]
          simp only [Array.set!, Array.setIfInBounds, hk', ↓reduceDIte]
          by_cases heq : a = k
          · subst heq; simp
          · simp [heq, Ne.symm heq, Array.getElem_set]
        have hfull1Sz : full1.size = 8 := by simp [full1, hf]
        refine ⟨hs1, hf1, ?_, ?_, ?_⟩
        · intro ax hax hseenAx
          have hne : ax ≠ aInt.toNat := fun hEq => by rw [hEq, hnotSeen0] at hseenAx; cases hseenAx
          have hsAx : seen1.getD ax false = true := by
            rw [hsetGet seen0 aInt.toNat ax true false hs haxLt hax, ite_eq_right hne]; exact hseenAx
          have hm := hmono ax hax hsAx
          have hne2 : ax ≠ 4 + aInt.toNat := by omega
          have hne3 : 4 + ax ≠ 4 + aInt.toNat := by omega
          have hne4 : 4 + ax ≠ aInt.toNat := by omega
          have hf2a : full2.getD ax 0 = full0.getD ax 0 := by
            rw [hsetGet full1 (4 + aInt.toNat) ax _ 0 hfull1Sz (by omega) (by omega), ite_eq_right hne2,
                hsetGet full0 aInt.toNat ax _ 0 hf (by omega) (by omega), ite_eq_right hne]
          have hf2b : full2.getD (4 + ax) 0 = full0.getD (4 + ax) 0 := by
            rw [hsetGet full1 (4 + aInt.toNat) (4 + ax) _ 0 hfull1Sz (by omega) (by omega), ite_eq_right hne3,
                hsetGet full0 aInt.toNat (4 + ax) _ 0 hf (by omega) (by omega), ite_eq_right hne4]
          exact ⟨hm.1, hm.2.1.trans hf2a, hm.2.2.trans hf2b⟩
        · intro j hlo hhi
          by_cases hji : j = i
          · subst hji
            have hsSelf : seen1.getD aInt.toNat false = true := by
              rw [hsetGet seen0 aInt.toNat aInt.toNat true false hs haxLt haxLt, ite_eq_left rfl]
            have hm := hmono aInt.toNat haxLt hsSelf
            have hf2a : full2.getD aInt.toNat 0 = rawPads.getD j 0 := by
              rw [hsetGet full1 (4 + aInt.toNat) aInt.toNat _ 0 hfull1Sz (by omega) (by omega),
                  ite_eq_right (by omega),
                  hsetGet full0 aInt.toNat aInt.toNat _ 0 hf (by omega) (by omega),
                  ite_eq_left rfl, hp1Eq]
            have hf2b : full2.getD (4 + aInt.toNat) 0 = rawPads.getD (rawAxes.size + j) 0 := by
              rw [hsetGet full1 (4 + aInt.toNat) (4 + aInt.toNat) _ 0 hfull1Sz (by omega) (by omega),
                  ite_eq_left rfl, hp2Eq]
            dsimp only
            rw [haInt]
            exact ⟨hBounds.1, hBounds.2, hm.1, hm.2.1.trans hf2a, hm.2.2.trans hf2b⟩
          · exact hjs j (by omega) (by omega)
        · intro ax hax hnsAx hnotTouch
          have hne : ax ≠ aInt.toNat := by
            have h0 := hnotTouch i (Nat.le_refl i) (by omega)
            dsimp only at h0; rw [haInt] at h0; exact Ne.symm h0
          have hns' : seen1.getD ax false = false := by
            rw [hsetGet seen0 aInt.toNat ax true false hs haxLt hax, ite_eq_right hne]; exact hnsAx
          have hu := hunt ax hax hns' (fun j hlo hhi => hnotTouch j (by omega) (by omega))
          have hne2 : ax ≠ 4 + aInt.toNat := by omega
          have hne3 : 4 + ax ≠ 4 + aInt.toNat := by omega
          have hne4 : 4 + ax ≠ aInt.toNat := by omega
          have hf2a : full2.getD ax 0 = full0.getD ax 0 := by
            rw [hsetGet full1 (4 + aInt.toNat) ax _ 0 hfull1Sz (by omega) (by omega), ite_eq_right hne2,
                hsetGet full0 aInt.toNat ax _ 0 hf (by omega) (by omega), ite_eq_right hne]
          have hf2b : full2.getD (4 + ax) 0 = full0.getD (4 + ax) 0 := by
            rw [hsetGet full1 (4 + aInt.toNat) (4 + ax) _ 0 hfull1Sz (by omega) (by omega), ite_eq_right hne3,
                hsetGet full0 aInt.toNat (4 + ax) _ 0 hf (by omega) (by omega), ite_eq_right hne4]
          exact ⟨hu.1, hu.2.1.trans hf2a, hu.2.2.trans hf2b⟩

private theorem padTail_ok {c h w : Nat} {mode : PadMode} {constVal : Float} {pads8 : Array Int} {plan : PadPlan}
    (_hc : c > 0) (_hh : h > 0) (_hw : w > 0)
    (hp8Sz : pads8.size = 8)
    (hTail : ((do
      checkNonNegPadsAux pads8.toList
      if pads8[0]! != 0 || pads8[4]! != 0 || pads8[1]! != 0 || pads8[5]! != 0 then
        throw s!"Pad only supports spatial (H, W) padding (got N=[{pads8[0]!},{pads8[4]!}], C=[{pads8[1]!},{pads8[5]!}] )"
      let pT := pads8[2]!.toNat; let pL := pads8[3]!.toNat
      let pB := pads8[6]!.toNat; let pR := pads8[7]!.toNat
      if mode == PadMode.reflect then
        if pT >= h || pB >= h || pL >= w || pR >= w then
          throw s!"Pad reflect requires pad < dim (got pT={pT}, pB={pB} for H={h}; pL={pL}, pR={pR} for W={w})"
      if h + pT + pB > 65535 || w + pL + pR > 65535 then
        throw s!"Pad output spatial dims ({h + pT + pB}x{w + pL + pR}) exceed maximum 65535"
      let constValBits ←
        match mode with
        | .constant => validateFiniteFp16ScalarWave2 constVal
        | .edge | .reflect => pure f16PosZero
      let isElided := pT == 0 && pB == 0 && pL == 0 && pR == 0
      pure ({
        mode := mode
        c := c, h := h, w := w
        pT := pT, pL := pL, pB := pB, pR := pR
        constValBits := constValBits
        outShape := #[1, c, h + pT + pB, w + pL + pR]
        isElided := isElided
      } : PadPlan)) : Except String PadPlan) = .ok plan) :
    plan.mode = mode ∧
    (∀ i, i < 8 → pads8.getD i 0 ≥ 0) ∧
    pads8.getD 0 0 = 0 ∧ pads8.getD 1 0 = 0 ∧ pads8.getD 4 0 = 0 ∧ pads8.getD 5 0 = 0 ∧
    plan.pT = (pads8.getD 2 0).toNat ∧ plan.pL = (pads8.getD 3 0).toNat ∧
    plan.pB = (pads8.getD 6 0).toNat ∧ plan.pR = (pads8.getD 7 0).toNat ∧
    plan.c = c ∧ plan.h = h ∧ plan.w = w ∧
    plan.outShape = #[1, plan.c, plan.h + plan.pT + plan.pB, plan.w + plan.pL + plan.pR] ∧
    plan.h + plan.pT + plan.pB ≤ 65535 ∧
    plan.w + plan.pL + plan.pR ≤ 65535 ∧
    (plan.mode = .reflect → plan.pT < plan.h ∧ plan.pB < plan.h ∧ plan.pL < plan.w ∧ plan.pR < plan.w) ∧
    (plan.mode = .constant → f16IsFinite plan.constValBits = true) ∧
    plan.isElided = (plan.pT == 0 && plan.pB == 0 && plan.pL == 0 && plan.pR == 0) := by
  obtain ⟨u, hnn, hTail⟩ := bind_except_ok hTail
  cases u
  have hNonNeg : ∀ i (hi : i < 8), pads8.getD i 0 ≥ 0 := by
    intro i hi
    have hi' : i < pads8.size := by omega
    rw [getD_array_of_lt hi']
    exact checkNonNegPadsAux_ok pads8.toList hnn pads8[i] (List.getElem_mem (by simpa using hi'))
  have hgetEq : ∀ k (hk : k < 8), pads8[k]! = pads8.getD k 0 := by
    intro k hk
    rw [getElem!_pos pads8 k (by omega), getD_array_of_lt (by omega)]
  by_cases hns : (pads8[0]! != 0 || pads8[4]! != 0 || pads8[1]! != 0 || pads8[5]! != 0) = true
  · simp only [hns, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hTail; cases hTail
  · simp only [hns, Bool.false_eq_true, ↓reduceIte] at hTail
    have hNCZero : pads8.getD 0 0 = 0 ∧ pads8.getD 1 0 = 0 ∧ pads8.getD 4 0 = 0 ∧ pads8.getD 5 0 = 0 := by
      simp only [Bool.or_eq_true, bne_iff_ne, not_or, Classical.not_not] at hns
      rw [← hgetEq 0 (by omega), ← hgetEq 1 (by omega), ← hgetEq 4 (by omega), ← hgetEq 5 (by omega)]
      exact ⟨hns.1.1.1, hns.1.2, hns.1.1.2, hns.2⟩
    have hAfterRefl :
        ((do
          if h + pads8[2]!.toNat + pads8[6]!.toNat > 65535 || w + pads8[3]!.toNat + pads8[7]!.toNat > 65535 then
            throw s!"Pad output spatial dims ({h + pads8[2]!.toNat + pads8[6]!.toNat}x{w + pads8[3]!.toNat + pads8[7]!.toNat}) exceed maximum 65535"
          let constValBits ←
            match mode with
            | .constant => validateFiniteFp16ScalarWave2 constVal
            | .edge | .reflect => pure f16PosZero
          let isElided := pads8[2]!.toNat == 0 && pads8[6]!.toNat == 0 && pads8[3]!.toNat == 0 && pads8[7]!.toNat == 0
          pure ({
            mode := mode, c := c, h := h, w := w,
            pT := pads8[2]!.toNat, pL := pads8[3]!.toNat, pB := pads8[6]!.toNat, pR := pads8[7]!.toNat,
            constValBits := constValBits,
            outShape := #[1, c, h + pads8[2]!.toNat + pads8[6]!.toNat, w + pads8[3]!.toNat + pads8[7]!.toNat],
            isElided := isElided
          } : PadPlan)) : Except String PadPlan) = .ok plan ∧
        (mode = .reflect → pads8[2]!.toNat < h ∧ pads8[6]!.toNat < h ∧ pads8[3]!.toNat < w ∧ pads8[7]!.toNat < w) := by
      cases mode with
      | constant => exact ⟨hTail, fun h => by cases h⟩
      | edge => exact ⟨hTail, fun h => by cases h⟩
      | reflect =>
        dsimp only at hTail
        by_cases hbad : (decide (pads8[2]!.toNat ≥ h) || decide (pads8[6]!.toNat ≥ h) || decide (pads8[3]!.toNat ≥ w) || decide (pads8[7]!.toNat ≥ w)) = true
        · simp only [hbad, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hTail; cases hTail
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hTail
          refine ⟨hTail, fun _ => ?_⟩
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad; omega
    obtain ⟨hTail2, hReflCheck⟩ := hAfterRefl
    by_cases hmax : (decide (h + pads8[2]!.toNat + pads8[6]!.toNat > 65535) || decide (w + pads8[3]!.toNat + pads8[7]!.toNat > 65535)) = true
    · simp only [hmax, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hTail2; cases hTail2
    · simp only [hmax, Bool.false_eq_true, ↓reduceIte] at hTail2
      have hLe65535 : h + pads8[2]!.toNat + pads8[6]!.toNat ≤ 65535 ∧ w + pads8[3]!.toNat + pads8[7]!.toNat ≤ 65535 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hmax; omega
      cases mode with
      | constant =>
        obtain ⟨cBits, hcbOk, hTail2⟩ := bind_except_ok hTail2
        simp only [pure, Except.pure, Except.ok.injEq] at hTail2
        subst hTail2
        exact ⟨rfl, hNonNeg, hNCZero.1, hNCZero.2.1, hNCZero.2.2.1, hNCZero.2.2.2,
          congrArg Int.toNat (hgetEq 2 (by omega)), congrArg Int.toNat (hgetEq 3 (by omega)),
          congrArg Int.toNat (hgetEq 6 (by omega)), congrArg Int.toNat (hgetEq 7 (by omega)),
          rfl, rfl, rfl, rfl, hLe65535.1, hLe65535.2, hReflCheck, fun _ => validateFiniteFp16ScalarWave2_isFinite hcbOk, rfl⟩
      | edge =>
        obtain ⟨cBits, _, hTail2⟩ := bind_except_ok hTail2
        simp only [pure, Except.pure, Except.ok.injEq] at hTail2
        subst hTail2
        exact ⟨rfl, hNonNeg, hNCZero.1, hNCZero.2.1, hNCZero.2.2.1, hNCZero.2.2.2,
          congrArg Int.toNat (hgetEq 2 (by omega)), congrArg Int.toNat (hgetEq 3 (by omega)),
          congrArg Int.toNat (hgetEq 6 (by omega)), congrArg Int.toNat (hgetEq 7 (by omega)),
          rfl, rfl, rfl, rfl, hLe65535.1, hLe65535.2, hReflCheck, (fun h => by cases h), rfl⟩
      | reflect =>
        obtain ⟨cBits, _, hTail2⟩ := bind_except_ok hTail2
        simp only [pure, Except.pure, Except.ok.injEq] at hTail2
        subst hTail2
        exact ⟨rfl, hNonNeg, hNCZero.1, hNCZero.2.1, hNCZero.2.2.1, hNCZero.2.2.2,
          congrArg Int.toNat (hgetEq 2 (by omega)), congrArg Int.toNat (hgetEq 3 (by omega)),
          congrArg Int.toNat (hgetEq 6 (by omega)), congrArg Int.toNat (hgetEq 7 (by omega)),
          rfl, rfl, rfl, rfl, hLe65535.1, hLe65535.2, hReflCheck, (fun h => by cases h), rfl⟩

theorem wave5_pad_sound : Vane.Spec.S_wave5_pad_sound := by
  refine ⟨?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide, ?_, by decide⟩
  · intro inShape modeStr rawPads rawAxes? constVal plan hPlan
    unfold planPadOp at hPlan
    by_cases hbadSh : (inShape.size != 4 || inShape[0]! != 1) = true
    · simp only [hbadSh, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hPlan; cases hPlan
    · simp only [hbadSh, Bool.false_eq_true, ↓reduceIte] at hPlan
      have hSh4 : inShape.size = 4 ∧ inShape[0]! = 1 := by
        simp only [Bool.or_eq_true, bne_iff_ne, not_or, Classical.not_not] at hbadSh; exact hbadSh
      have hInEq : inShape = #[1, inShape[1]!, inShape[2]!, inShape[3]!] := by
        apply Array.ext (by simp [hSh4.1])
        intro i hi1 hi2
        rcases i with _ | (_ | (_ | (_ | i)))
        · simpa [hSh4.1] using hSh4.2
        · simp [hSh4.1]
        · simp [hSh4.1]
        · simp [hSh4.1]
        · omega
      by_cases hzeroDim : (inShape[1]! == 0 || inShape[2]! == 0 || inShape[3]! == 0) = true
      · simp only [hzeroDim, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hPlan; cases hPlan
      · simp only [hzeroDim, Bool.false_eq_true, ↓reduceIte] at hPlan
        have hPosDims : inShape[1]! > 0 ∧ inShape[2]! > 0 ∧ inShape[3]! > 0 := by
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hzeroDim; omega
        obtain ⟨mode, hModeOk, hPlan⟩ := bind_except_ok hPlan
        cases rawAxes? with
        | none =>
          by_cases h8 : (rawPads.size != 8) = true
          · simp only [h8, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hPlan; cases hPlan
          · simp only [h8, Bool.false_eq_true, ↓reduceIte, pure, Pure.pure, Except.pure, bind, Except.bind] at hPlan
            have hSz8 : rawPads.size = 8 := by simpa [bne] using h8
            obtain ⟨hModEq, hNN, h0, h1, h4, h5, hpT, hpL, hpB, hpR, hc, hh, hw, hOut, hH, hW, hR, hC, hEl⟩ :=
              padTail_ok hPosDims.1 hPosDims.2.1 hPosDims.2.2 hSz8 hPlan
            have hInPlan : inShape = #[1, plan.c, plan.h, plan.w] := by rw [hc, hh, hw]; exact hInEq
            refine ⟨hModEq ▸ hModeOk, ⟨hSz8, hNN, h0, h1, h4, h5, hpT, hpL, hpB, hpR⟩,
              hInPlan, by omega, by omega, by omega, hOut, hH, hW, hR, hC,
              fun dtype ng hpL0 hpR0 => lowerSpatialPadSteps_hOnly_eq dtype plan ng hEl hpL0 hpR0,
              fun hH1 hW1 => by
                rw [hInPlan]
                exact lowerSpatialPadSteps_untiled_sound plan (by omega) (by omega) (by omega) hOut hEl hR hH1 hW1⟩
        | some rawAxes =>
          by_cases hsz : (rawPads.size != 2 * rawAxes.size) = true
          · simp only [hsz, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hPlan; cases hPlan
          · simp only [hsz, Bool.false_eq_true, ↓reduceIte] at hPlan
            have hPadsSz : rawPads.size = 2 * rawAxes.size := by simpa [bne] using hsz
            obtain ⟨⟨seen', pads8⟩, hScat, hPlan⟩ := bind_except_ok hPlan
            simp only [pure, Pure.pure, Except.pure, bind, Except.bind] at hPlan
            have hsc := scatterPadAxesAux_invariants rawPads rawAxes hPadsSz rawAxes.size 0
              (Array.replicate 4 false) (Array.replicate 8 (0 : Int)) seen' pads8
              (by omega) (by simp) (by simp) hScat
            rcases hsc with ⟨_, hp8Sz, _, hjs, hunt⟩
            obtain ⟨hModEq, hNN, h0, h1, h4, h5, hpT, hpL, hpB, hpR, hc, hh, hw, hOut, hH, hW, hR, hC, hEl⟩ :=
              padTail_ok hPosDims.1 hPosDims.2.1 hPosDims.2.2 hp8Sz hPlan
            have hInPlan : inShape = #[1, plan.c, plan.h, plan.w] := by rw [hc, hh, hw]; exact hInEq
            refine ⟨hModEq ▸ hModeOk, ?_, hInPlan, by omega, by omega, by omega, hOut, hH, hW, hR, hC,
              fun dtype ng hpL0 hpR0 => lowerSpatialPadSteps_hOnly_eq dtype plan ng hEl hpL0 hpR0,
              fun hH1 hW1 => by
                rw [hInPlan]
                exact lowerSpatialPadSteps_untiled_sound plan (by omega) (by omega) (by omega) hOut hEl hR hH1 hW1⟩
            refine ⟨hPadsSz, ?_, ?_, ?_⟩
            · intro j hj
              have hje := hjs j (Nat.zero_le j) (by omega)
              have haxEq : rawAxes[j]! = rawAxes[j] := getElem!_pos rawAxes j hj
              dsimp only at hje ⊢
              rw [haxEq] at hje
              rcases hje with ⟨hlo, hhi, _, hBef, hAft⟩
              let aInt := if rawAxes[j] < 0 then rawAxes[j] + 4 else rawAxes[j]
              have haLt4 : aInt.toNat < 4 := by omega
              refine ⟨hlo, hhi, ?_, ?_, ?_, ?_, ?_⟩
              · rw [← hBef]; exact hNN aInt.toNat (by omega)
              · rw [← hAft]; exact hNN (4 + aInt.toNat) (by omega)
              · intro h01
                rcases h01 with hEq0 | hEq1
                · change rawPads.getD j 0 = 0 ∧ rawPads.getD (rawAxes.size + j) 0 = 0
                  rw [hEq0] at hBef hAft; exact ⟨hBef.symm.trans h0, hAft.symm.trans h4⟩
                · change rawPads.getD j 0 = 0 ∧ rawPads.getD (rawAxes.size + j) 0 = 0
                  rw [hEq1] at hBef hAft; exact ⟨hBef.symm.trans h1, hAft.symm.trans h5⟩
              · intro hEq2
                rw [hEq2] at hBef hAft
                exact ⟨by rw [hpT, hBef], by rw [hpB, hAft]⟩
              · intro hEq3
                rw [hEq3] at hBef hAft
                exact ⟨by rw [hpL, hBef], by rw [hpR, hAft]⟩
            · intro hno2
              have hns2 : (Array.replicate 4 false).getD 2 false = false := by decide
              have hu := hunt 2 (by omega) hns2 (fun j _ hj => by
                dsimp only
                have hj' : j < rawAxes.size := by omega
                rw [getElem!_pos rawAxes j hj']
                exact hno2 j hj')
              have hz2 : (Array.replicate 8 (0 : Int)).getD 2 0 = 0 := by decide
              have hz6 : (Array.replicate 8 (0 : Int)).getD 6 0 = 0 := by decide
              rw [hpT, hpB, hu.2.1, hu.2.2, hz2, hz6]; exact ⟨rfl, rfl⟩
            · intro hno3
              have hns3 : (Array.replicate 4 false).getD 3 false = false := by decide
              have hu := hunt 3 (by omega) hns3 (fun j _ hj => by
                dsimp only
                have hj' : j < rawAxes.size := by omega
                rw [getElem!_pos rawAxes j hj']
                exact hno3 j hj')
              have hz3 : (Array.replicate 8 (0 : Int)).getD 3 0 = 0 := by decide
              have hz7 : (Array.replicate 8 (0 : Int)).getD 7 0 = 0 := by decide
              rw [hpL, hpR, hu.2.1, hu.2.2, hz3, hz7]; exact ⟨rfl, rfl⟩
  · intro c d w pBefore pAfter mode constValBits hc hd hw hrefl
    exact lowerAxis2PadSteps_sound c d w pBefore pAfter mode constValBits hc hd hw hrefl
  · intro x cBits hFin hRt
    exact evalDagUnaryOp_linearAct_zero_eq x cBits hFin hRt
  · unfold planPadOp parsePadMode? asciiToLower
    simp [scatterPadAxesAux, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
      Except.isOk]; rfl


-- ============================================================================
-- 11. Reusable 4D View Step Lemmas (Transpose / Reshape) for Specs 10 & 11
-- ============================================================================

private theorem evalTranspose_4D_0213 {a b w : Nat} (ha : a > 0) (hb : b > 0) (hw : w > 0)
    (t : TensorVal UInt16) (htSh : t.shape = [1, a, b, w]) :
    ∃ y, evalTranspose #[0, 2, 1, 3] t = some y ∧
      y.shape = [1, b, a, w] ∧
      ∀ j i col, j < b → i < a → col < w →
        tensorAtCoords? y [0, j, i, col] = tensorAtCoords? t [0, i, j, col] := by
  have hpos : ∀ d ∈ t.shape, d > 0 := by
    rw [htSh]; intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> omega
  have hts : transposeShape t.shape #[0, 2, 1, 3] = [1, b, a, w] := by rw [htSh]; rfl
  have hcheck : (t.shape.all (· > 0)) = true := list_all_pos_of_forall hpos
  have hInv : invPerm #[0, 2, 1, 3] = #[0, 2, 1, 3] := by decide
  have hposY : ∀ d ∈ [1, b, a, w], d > 0 := by
    intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> omega
  have hn : 0 < shapeProd t.shape := shapeProd_pos _ hpos
  let y : TensorVal UInt16 := {
    shape := [1, b, a, w]
    data := fun outIdx =>
      let outCoords := unflatten [1, b, a, w] outIdx.val
      let inCoords := (List.range 4).map fun a => outCoords.getD (#[0, 2, 1, 3].getD a 0) 0
      let fIdx := flatIndex t.shape inCoords
      if hlt : fIdx < shapeProd t.shape then t.data ⟨fIdx, hlt⟩ else t.data ⟨0, hn⟩
  }
  have hev : evalTranspose #[0, 2, 1, 3] t = some y := by
    unfold evalTranspose
    have hvpB : isValidPerm #[0, 2, 1, 3] = true := by unfold isValidPerm; simp; decide
    have hlen : t.shape.length = 4 := by rw [htSh]; rfl
    have hcond : (isValidPerm #[0, 2, 1, 3] && (#[0, 2, 1, 3]).size == t.shape.length && t.shape.all (· > 0)) = true := by
      simp [hvpB, hlen, hcheck]
    simp only [hcond, ↓reduceIte, hts, hInv, hn, ↓reduceDIte]
    apply congrArg some
    apply tensorVal_ext (by dsimp only [y]; exact hts)
    intro idx _; dsimp only [y]; rw [hlen]
  refine ⟨y, hev, rfl, fun j i col hj hi hcol => ?_⟩
  have hvcY := validCoords_4D hj hi hcol
  have hvcT : ValidCoords t.shape [0, i, j, col] := htSh ▸ validCoords_4D hi hj hcol
  rw [tensorAtCoords_of_valid y [0, j, i, col] hvcY]
  dsimp only [y]
  rw [unflatten_flatIndex_of_validCoords hposY hvcY]
  have hInEq : ((List.range 4).map fun a => [0, j, i, col].getD (#[0, 2, 1, 3].getD a 0) 0) = [0, i, j, col] := rfl
  rw [hInEq, dite_eq_left (flatIndex_lt_of_validCoords hvcT), tensorAtCoords_of_valid t _ hvcT]

private theorem evalReshape_4D {c1 h1 w1 c2 h2 w2 : Nat}
    (hc2 : c2 > 0) (hh2 : h2 > 0) (hw2 : w2 > 0)
    (hprod : c1 * h1 * w1 = c2 * h2 * w2)
    (t : TensorVal UInt16) (htSh : t.shape = [1, c1, h1, w1]) :
    ∃ y, evalReshape #[1, c2, h2, w2] t = some y ∧
      y.shape = [1, c2, h2, w2] ∧
      ∀ ch2 y2 x2 ch1 y1 x1,
        ch2 < c2 → y2 < h2 → x2 < w2 →
        ch1 < c1 → y1 < h1 → x1 < w1 →
        (ch2 * h2 + y2) * w2 + x2 = (ch1 * h1 + y1) * w1 + x1 →
        tensorAtCoords? y [0, ch2, y2, x2] = tensorAtCoords? t [0, ch1, y1, x1] := by
  have hSpEq : shapeProd t.shape = shapeProd [1, c2, h2, w2] := by
    rw [htSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one, ← Nat.mul_assoc]; exact hprod
  have hPos2 : (#[1, c2, h2, w2]).all (· > 0) = true := by
    apply array_all_pos_of_forall; intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> omega
  let y : TensorVal UInt16 := {
    shape := [1, c2, h2, w2]
    data := fun i => t.data ⟨i.val, hSpEq.symm ▸ i.isLt⟩
  }
  have hev : evalReshape #[1, c2, h2, w2] t = some y := by
    unfold evalReshape
    have hSpEq' : shapeProd (#[1, c2, h2, w2]).toList = shapeProd t.shape := hSpEq.symm
    simp only [hSpEq', ↓reduceDIte, hPos2, ↓reduceIte]
    rfl
  refine ⟨y, hev, rfl, fun ch2 y2 x2 ch1 y1 x1 hch2 hy2 hx2 hch1 hy1 hx1 hfl => ?_⟩
  have hvc2 := validCoords_4D hch2 hy2 hx2
  have hvc1 : ValidCoords t.shape [0, ch1, y1, x1] := htSh ▸ validCoords_4D hch1 hy1 hx1
  rw [tensorAtCoords_of_valid y [0, ch2, y2, x2] hvc2, tensorAtCoords_of_valid t [0, ch1, y1, x1] hvc1]
  dsimp only [y]
  congr 1; congr 1; apply Fin.ext
  have hf2 : flatIndex [1, c2, h2, w2] [0, ch2, y2, x2] = (ch2 * h2 + y2) * w2 + x2 := by
    rw [flatIndex_4D]
  have hf1 : flatIndex t.shape [0, ch1, y1, x1] = (ch1 * h1 + y1) * w1 + x1 := by
    rw [htSh, flatIndex_4D]
  exact (hf2.trans hfl).trans hf1.symm

-- ============================================================================
-- 12. Frozen Spec 10: DepthToSpace & SpaceToDepth (`S_wave5_depth_space_sound`)
-- ============================================================================

private theorem d2s_view_8step {sem : OpSemantics CoreOp UInt16} (hlaw : CoreViewLawful sem)
    {c h w b reordRef : Nat} (hc : c > 0) (hh : h > 0) (hw : w > 0) (hbPos : b > 0)
    (hdiv : c % (b * b) = 0)
    (envR : Env UInt16) (tReord : TensorVal UInt16)
    (hReordSh : tReord.shape = [1, c, h, w]) (hEnvR : envR reordRef = some tReord) :
    let p := b * b
    let cOut := c / p
    let c1 := b * cOut
    let midRef := reordRef + 5
    let tail8 : Array TypedCoreStep := #[
      { suffix := joinSuffix (joinSuffix "" "w") "tr1", op := .transpose #[0, 1, 3, 2], inputRefs := #[reordRef], outTy := { shape := #[1, c, w, h], dtype := .fp16 } },
      { suffix := joinSuffix (joinSuffix "" "w") "rs1", op := .reshape #[1, b, c1 * w, h], inputRefs := #[reordRef + 1], outTy := { shape := #[1, b, c1 * w, h], dtype := .fp16 } },
      { suffix := joinSuffix (joinSuffix "" "w") "tr2", op := .transpose #[0, 2, 1, 3], inputRefs := #[reordRef + 2], outTy := { shape := #[1, c1 * w, b, h], dtype := .fp16 } },
      { suffix := joinSuffix (joinSuffix "" "w") "rs2", op := .reshape #[1, c1, w * b, h], inputRefs := #[reordRef + 3], outTy := { shape := #[1, c1, w * b, h], dtype := .fp16 } },
      { suffix := joinSuffix "" "w_tr3", op := .transpose #[0, 1, 3, 2], inputRefs := #[reordRef + 4], outTy := { shape := #[1, c1, h, w * b], dtype := .fp16 } },
      { suffix := joinSuffix "" "hrs1", op := .reshape #[1, b, cOut * h, w * b], inputRefs := #[midRef], outTy := { shape := #[1, b, cOut * h, w * b], dtype := .fp16 } },
      { suffix := joinSuffix "" "htr", op := .transpose #[0, 2, 1, 3], inputRefs := #[midRef + 1], outTy := { shape := #[1, cOut * h, b, w * b], dtype := .fp16 } },
      { suffix := "", op := .reshape #[1, cOut, h * b, w * b], inputRefs := #[midRef + 2], outTy := { shape := #[1, cOut, h * b, w * b], dtype := .fp16 } }
    ]
    ∃ y envF,
      evalNodes sem envR (List.ofFn (n := 8) fun j : Fin 8 =>
        let st := tail8[j.val]'(by simp [tail8])
        { name := st.nodeName "op", op := st.op, inputs := st.inputRefs, outputs := #[(reordRef + j.val + 1, st.outTy)] }) = some envF ∧
      envF (reordRef + 8) = some y ∧
      y.shape = [1, cOut, h * b, w * b] ∧
      ∀ co yo xo, co < cOut → yo < h * b → xo < w * b →
        tensorAtCoords? y [0, co, yo, xo] =
        tensorAtCoords? tReord [0, ((xo % b) * b + (yo % b)) * cOut + co, yo / b, xo / b] := by
  dsimp only
  let p := b * b
  let cOut := c / p
  let c1 := b * cOut
  let midRef := reordRef + 5
  have hpPos : p > 0 := Nat.mul_pos hbPos hbPos
  have hcEq : c = p * cOut := by
    have hdm := Nat.div_add_mod c p; rw [hdiv, Nat.add_zero] at hdm; exact hdm.symm
  have hcOutPos : cOut > 0 := by
    cases hc0 : cOut with
    | zero => rw [hc0, Nat.mul_zero] at hcEq; omega
    | succ _ => omega
  have hc1Pos : c1 > 0 := Nat.mul_pos hbPos hcOutPos
  have hcEqB : c = b * c1 := by rw [hcEq]; dsimp only [p, c1]; ac_rfl
  obtain ⟨t1, ht1Ev, ht1Sh, ht1At⟩ := evalTranspose_4D_0132 hc hh hw tReord hReordSh
  obtain ⟨t2, ht2Ev, ht2Sh, ht2At⟩ := evalReshape_4D hbPos (Nat.mul_pos hc1Pos hw) hh
    (by rw [hcEqB]; ac_rfl) t1 ht1Sh
  obtain ⟨t3, ht3Ev, ht3Sh, ht3At⟩ := evalTranspose_4D_0213 hbPos (Nat.mul_pos hc1Pos hw) hh t2 ht2Sh
  obtain ⟨t4, ht4Ev, ht4Sh, ht4At⟩ := evalReshape_4D hc1Pos (Nat.mul_pos hw hbPos) hh
    (by ac_rfl) t3 ht3Sh
  obtain ⟨t5, ht5Ev, ht5Sh, ht5At⟩ := evalTranspose_4D_0132 hc1Pos (Nat.mul_pos hw hbPos) hh t4 ht4Sh
  obtain ⟨t6, ht6Ev, ht6Sh, ht6At⟩ := evalReshape_4D hbPos (Nat.mul_pos hcOutPos hh) (Nat.mul_pos hw hbPos)
    (by dsimp only [c1]; ac_rfl) t5 ht5Sh
  obtain ⟨t7, ht7Ev, ht7Sh, ht7At⟩ := evalTranspose_4D_0213 hbPos (Nat.mul_pos hcOutPos hh) (Nat.mul_pos hw hbPos) t6 ht6Sh
  obtain ⟨y, hyEv, hySh, hyAt⟩ := evalReshape_4D hcOutPos (Nat.mul_pos hh hbPos) (Nat.mul_pos hw hbPos)
    (by ac_rfl) t7 ht7Sh
  have hEv1 : sem.evalOp (.transpose #[0, 1, 3, 2]) [tReord] [{ shape := #[1, c, w, h], dtype := .fp16 }] = some [t1] := by rw [hlaw.transpose_law _ _ _ _ rfl, ht1Ev]; rfl
  have hEv2 : sem.evalOp (.reshape #[1, b, c1 * w, h]) [t1] [{ shape := #[1, b, c1 * w, h], dtype := .fp16 }] = some [t2] := by rw [hlaw.reshape_law _ _ _ _ rfl, ht2Ev]; rfl
  have hEv3 : sem.evalOp (.transpose #[0, 2, 1, 3]) [t2] [{ shape := #[1, c1 * w, b, h], dtype := .fp16 }] = some [t3] := by rw [hlaw.transpose_law _ _ _ _ rfl, ht3Ev]; rfl
  have hEv4 : sem.evalOp (.reshape #[1, c1, w * b, h]) [t3] [{ shape := #[1, c1, w * b, h], dtype := .fp16 }] = some [t4] := by rw [hlaw.reshape_law _ _ _ _ rfl, ht4Ev]; rfl
  have hEv5 : sem.evalOp (.transpose #[0, 1, 3, 2]) [t4] [{ shape := #[1, c1, h, w * b], dtype := .fp16 }] = some [t5] := by rw [hlaw.transpose_law _ _ _ _ rfl, ht5Ev]; rfl
  have hEv6 : sem.evalOp (.reshape #[1, b, cOut * h, w * b]) [t5] [{ shape := #[1, b, cOut * h, w * b], dtype := .fp16 }] = some [t6] := by rw [hlaw.reshape_law _ _ _ _ rfl, ht6Ev]; rfl
  have hEv7 : sem.evalOp (.transpose #[0, 2, 1, 3]) [t6] [{ shape := #[1, cOut * h, b, w * b], dtype := .fp16 }] = some [t7] := by rw [hlaw.transpose_law _ _ _ _ rfl, ht7Ev]; rfl
  have hEv8 : sem.evalOp (.reshape #[1, cOut, h * b, w * b]) [t7] [{ shape := #[1, cOut, h * b, w * b], dtype := .fp16 }] = some [y] := by rw [hlaw.reshape_law _ _ _ _ rfl, hyEv]; rfl
  refine ⟨y, Env.set (Env.set (Env.set (Env.set (Env.set (Env.set (Env.set (Env.set envR
    (reordRef + 1) t1) (reordRef + 2) t2) (reordRef + 3) t3) (reordRef + 4) t4)
    (reordRef + 5) t5) (reordRef + 6) t6) (reordRef + 7) t7) (reordRef + 8) y, ?_, by simp [Env.set], hySh, ?_⟩
  · simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, Nat.add_zero]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnvR]) hEv1 ht1Sh]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hEv2 ht2Sh]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hEv3 ht3Sh]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hEv4 ht4Sh]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hEv5 ht5Sh]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hEv6 ht6Sh]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hEv7 ht7Sh]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hEv8 hySh]
    rfl
  · intro co yo xo hco hyo hxo
    let yIn := yo / b; let byIdx := yo % b
    let xIn := xo / b; let bxIdx := xo % b
    have hyInLt : yIn < h := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hyo)
    have hbyLt : byIdx < b := Nat.mod_lt _ hbPos
    have hxInLt : xIn < w := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hxo)
    have hbxLt : bxIdx < b := Nat.mod_lt _ hbPos
    have hyoEq : yIn * b + byIdx = yo := by rw [Nat.mul_comm]; exact Nat.div_add_mod yo b
    have hxoEq : xIn * b + bxIdx = xo := by rw [Nat.mul_comm]; exact Nat.div_add_mod xo b
    have hcohLt : co * h + yIn < cOut * h := by
      have : (co + 1) * h ≤ cOut * h := Nat.mul_le_mul_right h (Nat.succ_le_of_lt hco)
      rw [Nat.add_mul, Nat.one_mul] at this
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hyInLt _) this
    have hbycoLt : byIdx * cOut + co < c1 := by
      have : (byIdx + 1) * cOut ≤ b * cOut := Nat.mul_le_mul_right cOut (Nat.succ_le_of_lt hbyLt)
      rw [Nat.add_mul, Nat.one_mul] at this
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hco _) this
    have hc1xLt : (byIdx * cOut + co) * w + xIn < c1 * w := by
      have : (byIdx * cOut + co + 1) * w ≤ c1 * w := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hbycoLt)
      rw [Nat.add_mul, Nat.one_mul] at this
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hxInLt _) this
    have hreordChLt : (bxIdx * b + byIdx) * cOut + co < c := by
      have h1 : bxIdx * b + byIdx < p := by
        have : (bxIdx + 1) * b ≤ b * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hbxLt)
        rw [Nat.add_mul, Nat.one_mul] at this
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hbyLt _) this
      have h2 : (bxIdx * b + byIdx + 1) * cOut ≤ p * cOut := Nat.mul_le_mul_right cOut (Nat.succ_le_of_lt h1)
      rw [Nat.add_mul, Nat.one_mul, ← hcEq] at h2
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hco _) h2
    rw [hyAt co yo xo (co * h + yIn) byIdx xo hco hyo hxo hcohLt hbyLt hxo
      (by congr 1; congr 1; rw [← hyoEq, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc])]
    rw [ht7At (co * h + yIn) byIdx xo hcohLt hbyLt hxo]
    rw [ht6At byIdx (co * h + yIn) xo (byIdx * cOut + co) yIn xo hbyLt hcohLt hxo hbycoLt hyInLt hxo
      (by congr 1; congr 1; rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc])]
    rw [ht5At (byIdx * cOut + co) yIn xo hbycoLt hyInLt hxo]
    rw [ht4At (byIdx * cOut + co) xo yIn ((byIdx * cOut + co) * w + xIn) bxIdx yIn hbycoLt hxo hyInLt hc1xLt hbxLt hyInLt
      (by congr 1; congr 1; simp only [← hxoEq, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc])]
    rw [ht3At ((byIdx * cOut + co) * w + xIn) bxIdx yIn hc1xLt hbxLt hyInLt]
    rw [ht2At bxIdx ((byIdx * cOut + co) * w + xIn) yIn ((bxIdx * b + byIdx) * cOut + co) xIn yIn hbxLt hc1xLt hyInLt hreordChLt hxInLt hyInLt
      (by congr 1; congr 1; dsimp only [c1]; simp only [Nat.add_mul, Nat.mul_assoc]; omega)]
    exact ht1At ((bxIdx * b + byIdx) * cOut + co) xIn yIn hreordChLt hxInLt hyInLt

private theorem d2s_untiled_sound {c h w b : Nat} (mode : DepthToSpaceMode)
    (hc : c > 0) (hh : h > 0) (hw : w > 0) (hb2 : b ≥ 2) (hdiv : c % (b * b) = 0)
    (hhLe : h ≤ 128) (hwLe : w * b ≤ 128)
    (hc1wLe : (b * (c / (b * b))) * w ≤ 16384) (hcohLe : (c / (b * b)) * h ≤ 16384) :
    let plan : DepthToSpacePlan := { c := c, h := h, w := w, b := b, mode := mode, outShape := #[1, c / (b * b), h * b, w * b], isElided := b == 1 }
    ∃ steps, lowerDepthToSpaceSteps .fp16 plan = .ok steps ∧
      Wave5StepsScoped steps ∧
      ∀ (sem : OpSemantics CoreOp UInt16), CoreViewLawful sem →
        ∀ (target : Target) (x : TensorVal UInt16) (env : Env UInt16),
          x.shape = [1, c, h, w] → env 0 = some x →
          ∃ y, evalGraphOutputs sem (mkWave5CoreGraph target { shape := #[1, c, h, w], dtype := .fp16 } steps) env = some [y] ∧
            y.shape = [1, c / (b * b), h * b, w * b] ∧
            let cOut := c / (b * b)
            ∀ co yo xo, co < cOut → yo < h * b → xo < w * b →
              let yIn := yo / b; let byIdx := yo % b
              let xIn := xo / b; let bxIdx := xo % b
              let cIn := match mode with
                | .dcr => (byIdx * b + bxIdx) * cOut + co
                | .crd => (co * b + byIdx) * b + bxIdx
              tensorAtCoords? y [0, co, yo, xo] = tensorAtCoords? x [0, cIn, yIn, xIn] := by
  dsimp only
  let p := b * b
  let cOut := c / p
  let c1 := b * cOut
  have hbPos : b > 0 := by omega
  have hpPos : p > 0 := Nat.mul_pos hbPos hbPos
  have hcEq : c = p * cOut := by
    have hdm := Nat.div_add_mod c p; rw [hdiv, Nat.add_zero] at hdm; exact hdm.symm
  have hcOutPos : cOut > 0 := by
    apply Classical.byContradiction; intro h0
    have h0' : cOut = 0 := Nat.eq_zero_of_not_pos h0
    have hcEq' : c = p * cOut := hcEq
    rw [h0', Nat.mul_zero] at hcEq'; omega
  have hc1Pos : c1 > 0 := Nat.mul_pos hbPos hcOutPos
  have hcEqB : c = b * c1 := by rw [hcEq]; dsimp only [p, c1]; ac_rfl
  have hbNe1 : (b == 1) = false := beq_false_of_ne (by omega)
  have hUntiledW : (h <= 128 && w * b <= 128 && c1 * w <= 16384) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hhLe, hwLe⟩, hc1wLe⟩
  have hUntiledH : decide (cOut * h <= 16384) = true := decide_eq_true hcohLe
  -- Explicit step list produced by lowerDepthToSpaceSteps in the untiled regime
  let slSteps := d2sReordSliceSteps 0 .fp16 c h w b b mode ""
  let chRefs : Array Nat := Array.ofFn (n := p) fun i => 0 + i.val + 1
  let reordStep : TypedCoreStep := { suffix := joinSuffix "" "reord", op := .concat 1, inputRefs := chRefs, outTy := { shape := #[1, c, h, w], dtype := .fp16 } }
  let reordRef := p + 1
  let wSteps : Array TypedCoreStep := #[
    { suffix := joinSuffix (joinSuffix "" "w") "tr1", op := .transpose #[0, 1, 3, 2], inputRefs := #[reordRef], outTy := { shape := #[1, c, w, h], dtype := .fp16 } },
    { suffix := joinSuffix (joinSuffix "" "w") "rs1", op := .reshape #[1, b, c1 * w, h], inputRefs := #[reordRef + 1], outTy := { shape := #[1, b, c1 * w, h], dtype := .fp16 } },
    { suffix := joinSuffix (joinSuffix "" "w") "tr2", op := .transpose #[0, 2, 1, 3], inputRefs := #[reordRef + 2], outTy := { shape := #[1, c1 * w, b, h], dtype := .fp16 } },
    { suffix := joinSuffix (joinSuffix "" "w") "rs2", op := .reshape #[1, c1, w * b, h], inputRefs := #[reordRef + 3], outTy := { shape := #[1, c1, w * b, h], dtype := .fp16 } },
    { suffix := joinSuffix "" "w_tr3", op := .transpose #[0, 1, 3, 2], inputRefs := #[reordRef + 4], outTy := { shape := #[1, c1, h, w * b], dtype := .fp16 } }
  ]
  let midRef := reordRef + 5
  let hSteps : Array TypedCoreStep := #[
    { suffix := joinSuffix "" "hrs1", op := .reshape #[1, b, cOut * h, w * b], inputRefs := #[midRef], outTy := { shape := #[1, b, cOut * h, w * b], dtype := .fp16 } },
    { suffix := joinSuffix "" "htr", op := .transpose #[0, 2, 1, 3], inputRefs := #[midRef + 1], outTy := { shape := #[1, cOut * h, b, w * b], dtype := .fp16 } },
    { suffix := "", op := .reshape #[1, cOut, h * b, w * b], inputRefs := #[midRef + 2], outTy := { shape := #[1, cOut, h * b, w * b], dtype := .fp16 } }
  ]
  let steps := (slSteps.push reordStep) ++ (wSteps ++ hSteps)
  have hSlSz : slSteps.size = p := by dsimp only [slSteps, d2sReordSliceSteps]; rw [Array.size_ofFn]
  have hStepsEq : lowerDepthToSpaceSteps .fp16
      { c := c, h := h, w := w, b := b, mode := mode, outShape := #[1, cOut, h * b, w * b], isElided := b == 1 } = .ok steps := by
    unfold lowerDepthToSpaceSteps appendRectDepthToSpaceSteps
    dsimp only [bind, Except.bind, pure, Except.pure]
    have hUW : (decide (h ≤ 128) && decide (w * b ≤ 128) && decide (b * (c / (b * b)) * w ≤ 16384)) = true := hUntiledW
    simp only [hbNe1, Bool.false_eq_true, Bool.or_self, Bool.and_false, Bool.false_and, ↓reduceIte,
      hUW, hcohLe, Except.ok.injEq]
    apply Array.toList_inj.mp
    simp [steps, wSteps, hSteps, reordStep, slSteps, chRefs, reordRef, midRef, c1, cOut, p, hSlSz]
  have hStepsSz : steps.size = p + 9 := by simp [steps, wSteps, hSteps, hSlSz]
  have hGetStep : ∀ (k : Nat) (hk : k < steps.size),
      steps[k] =
        if h1 : k < p then slSteps[k]'(by omega)
        else if h2 : k = p then reordStep
        else (wSteps ++ hSteps)[k - (p + 1)]'(by simp [wSteps, hSteps]; omega) := by
    intro k hk
    have hLsz : (slSteps.push reordStep).size = p + 1 := by simp [hSlSz]
    dsimp only [steps]
    rw [Array.getElem_append]
    by_cases h1 : k < p
    · have hltL : k < (slSteps.push reordStep).size := by rw [hLsz]; omega
      simp only [hltL, h1, ↓reduceDIte]
      rw [Array.getElem_push]
      simp only [show k < slSteps.size by rw [hSlSz]; exact h1, ↓reduceDIte]
    · by_cases h2 : k = p
      · subst h2
        have hltL : p < (slSteps.push reordStep).size := by rw [hLsz]; omega
        simp only [hltL, h1, ↓reduceDIte]
        rw [Array.getElem_push]
        simp only [show ¬ (p < slSteps.size) by rw [hSlSz]; omega, ↓reduceDIte]
      · have hltL : ¬ (k < (slSteps.push reordStep).size) := by rw [hLsz]; omega
        simp only [hltL, h1, h2, ↓reduceDIte]
        congr 1; rw [hLsz]
  have hScoped : Wave5StepsScoped steps := by
    intro k hk r hr
    rw [hGetStep k hk] at hr
    by_cases h1 : k < p
    · simp only [h1, ↓reduceDIte] at hr; simp [slSteps, d2sReordSliceSteps] at hr; omega
    · by_cases h2 : k = p
      · subst h2
        simp only [h1, ↓reduceDIte, reordStep, chRefs, Array.toList_ofFn, List.mem_ofFn] at hr
        obtain ⟨i, rfl⟩ := hr; have := i.isLt; omega
      · simp only [h1, h2, ↓reduceDIte] at hr
        have hkRel : k - (p + 1) < 8 := by omega
        have h8 : ∀ (j : Nat) (hj : j < 8),
            r ∈ ((wSteps ++ hSteps)[j]'(by simp [wSteps, hSteps]; omega)).inputRefs.toList → r ≤ p + 1 + j := by
          intro j hj hr'
          rcases j with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | n)))))))
          · simp [wSteps, hSteps, reordRef] at hr'; omega
          · simp [wSteps, hSteps, reordRef] at hr'; omega
          · simp [wSteps, hSteps, reordRef] at hr'; omega
          · simp [wSteps, hSteps, reordRef] at hr'; omega
          · simp [wSteps, hSteps, reordRef] at hr'; omega
          · simp [wSteps, hSteps, midRef, reordRef] at hr'; omega
          · simp [wSteps, hSteps, midRef, reordRef] at hr'; omega
          · simp [wSteps, hSteps, midRef, reordRef] at hr'; omega
          · omega
        have hle := h8 (k - (p + 1)) hkRel hr
        omega
  refine ⟨steps, hStepsEq, hScoped, fun sem hlaw target x env hxSh hEnv0 => ?_⟩
  -- Evaluate Step 0: p channel slices + concat 1 -> tReord
  have hPosX : ∀ d ∈ x.shape, d > 0 := by
    rw [hxSh]; intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> omega
  have hSlValid : ∀ (idx : Fin p),
      let bx := idx.val / b; let byIdx := idx.val % b
      let (beg, en, st) := match mode with
        | .dcr => (#[0, (byIdx * b + bx) * cOut, 0, 0], #[1, (byIdx * b + bx) * cOut + cOut, h, w], #[1, 1, 1, 1])
        | .crd => (#[0, byIdx * b + bx, 0, 0], #[1, c, h, w], #[1, p, 1, 1])
      validSliceParams x.shape beg en st = true ∧
      sliceShape x.shape beg en st = [1, cOut, h, w] := by
    intro idx
    have hbxLt : idx.val / b < b := Nat.div_lt_of_lt_mul (by exact idx.isLt)
    have hbyLt : idx.val % b < b := Nat.mod_lt _ hbPos
    have hblkLt : idx.val % b * b + idx.val / b < p := by
      have : (idx.val % b + 1) * b ≤ b * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hbyLt)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    cases mode with
    | dcr =>
      have hendLe : (idx.val % b * b + idx.val / b) * cOut + cOut ≤ c := by
        have : (idx.val % b * b + idx.val / b + 1) * cOut ≤ p * cOut :=
          Nat.mul_le_mul_right cOut (Nat.succ_le_of_lt hblkLt)
        rw [Nat.add_mul, Nat.one_mul, ← hcEq] at this; exact this
      constructor
      · rw [hxSh]; unfold validSliceParams
        simp only [List.length_cons, List.length_nil, List.size_toArray, beq_self_eq_true, Bool.true_and,
          List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
        intro i hi; rcases i with _ | (_ | (_ | (_ | i))) <;> simp at hi ⊢ <;> omega
      · rw [hxSh]; unfold sliceShape sliceAxisDim
        simp [List.range_succ]; omega
    | crd =>
      have hc0Lt : idx.val % b * b + idx.val / b < c := by
        have : p ≤ c := by rw [hcEq]; exact Nat.le_mul_of_pos_right p hcOutPos
        omega
      constructor
      · rw [hxSh]; unfold validSliceParams
        simp only [List.length_cons, List.length_nil, List.size_toArray, beq_self_eq_true, Bool.true_and,
          List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
        intro i hi; rcases i with _ | (_ | (_ | (_ | i))) <;> simp at hi ⊢ <;> omega
      · rw [hxSh]; unfold sliceShape sliceAxisDim
        have h1 : (p == 0 || decide (c ≤ idx.val % b * b + idx.val / b)) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
        have hdivEq : (c - (idx.val % b * b + idx.val / b) + p - 1) / p = cOut := by
          have hblk' : idx.val % b * b + idx.val / b < b * b := hblkLt
          have hcp : c = cOut * (b * b) := by rw [hcEq, Nat.mul_comm]
          have hcGe : b * b ≤ cOut * (b * b) := Nat.le_mul_of_pos_left (b * b) hcOutPos
          have hp1 : b * b ≥ 1 := hpPos
          have hnum : c - (idx.val % b * b + idx.val / b) + p - 1 = cOut * p + (p - 1 - (idx.val % b * b + idx.val / b)) := by
            dsimp only [p]; rw [hcp]; omega
          have hremLt : p - 1 - (idx.val % b * b + idx.val / b) < p :=
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hpPos Nat.zero_lt_one)
          rw [hnum, Nat.mul_comm cOut p, Nat.mul_add_div hpPos, Nat.div_eq_of_lt hremLt, Nat.add_zero]
        simp [List.range_succ, hdivEq]; omega
  let slVal (idx : Fin p) : TensorVal UInt16 :=
    let bx := idx.val / b; let byIdx := idx.val % b
    let (beg, en, st) := match mode with
      | .dcr => (#[0, (byIdx * b + bx) * cOut, 0, 0], #[1, (byIdx * b + bx) * cOut + cOut, h, w], #[1, 1, 1, 1])
      | .crd => (#[0, byIdx * b + bx, 0, 0], #[1, c, h, w], #[1, p, 1, 1])
    (evalSlice beg en st x).getD x
  have hSlValOk : ∀ (idx : Fin p),
      let bx := idx.val / b; let byIdx := idx.val % b
      let (beg, en, st) := match mode with
        | .dcr => (#[0, (byIdx * b + bx) * cOut, 0, 0], #[1, (byIdx * b + bx) * cOut + cOut, h, w], #[1, 1, 1, 1])
        | .crd => (#[0, byIdx * b + bx, 0, 0], #[1, c, h, w], #[1, p, 1, 1])
      evalSlice beg en st x = some (slVal idx) ∧
      (slVal idx).shape = [1, cOut, h, w] ∧
      ∀ co y0 x0, co < cOut → y0 < h → x0 < w →
        let cIn := match mode with
          | .dcr => (byIdx * b + bx) * cOut + co
          | .crd => (co * b + byIdx) * b + bx
        tensorAtCoords? (slVal idx) [0, co, y0, x0] = tensorAtCoords? x [0, cIn, y0, x0] := by
    intro idx
    have hv := hSlValid idx
    obtain ⟨y, hev, hsh, _, hcoords⟩ := evalSlice_of_valid _ _ _ x hv.1 hPosX
    have heq : slVal idx = y := by simp [slVal, hev]
    refine ⟨heq ▸ hev, by rw [heq, hsh, hv.2], fun co y0 x0 hco hy0 hx0 => ?_⟩
    rw [heq]
    have hvc : ValidCoords y.shape [0, co, y0, x0] := by rw [hsh, hv.2]; exact validCoords_4D hco hy0 hx0
    have hc0 := hcoords [0, co, y0, x0] hvc
    rw [hc0]; congr 1
    cases mode with
    | dcr => simp [hxSh, List.range_succ]
    | crd =>
      have hchEq : idx.val % b * b + idx.val / b + co * p = (co * b + idx.val % b) * b + idx.val / b := by
        dsimp only [p]; rw [Nat.add_mul, Nat.mul_assoc]; omega
      simp [hxSh, List.range_succ, hchEq]
  -- Evaluate concat 1 of List.ofFn slVal -> tReord
  let slList := List.ofFn slVal
  have hCatReord : ∃ tReord, evalConcat 1 slList = some tReord ∧
      tReord.shape = [1, c, h, w] ∧
      ∀ bx byIdx co y0 x0, bx < b → byIdx < b → co < cOut → y0 < h → x0 < w →
        let cIn := match mode with
          | .dcr => (byIdx * b + bx) * cOut + co
          | .crd => (co * b + byIdx) * b + bx
        tensorAtCoords? tReord [0, (bx * b + byIdx) * cOut + co, y0, x0] = tensorAtCoords? x [0, cIn, y0, x0] := by
    have hslNe : slList ≠ [] := by intro h0; have := congrArg List.length h0; simp [slList] at this; omega
    obtain ⟨t0, trest, hslCons⟩ := List.exists_cons_of_ne_nil hslNe
    have htAllSh : ∀ t ∈ slList, t.shape = [1, cOut, h, w] := by
      intro t ht; obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp ht; exact (hSlValOk idx).2.1
    have ht0Sh : t0.shape = [1, cOut, h, w] := htAllSh t0 (by rw [hslCons]; exact List.mem_cons_self ..)
    have ht0Pos : t0.shape.all (· > 0) = true := by rw [ht0Sh]; simp [hcOutPos, hh, hw]
    have hcompat : (slList.all fun t =>
        t.shape.length == t0.shape.length && t.shape.all (· > 0) &&
        (List.range t0.shape.length).all fun i => i == 1 || t.shape.getD i 0 == t0.shape.getD i 0) = true := by
      rw [List.all_eq_true]; intro t ht
      rw [htAllSh t ht, ht0Sh]; simp [hcOutPos, hh, hw]
    have hsumC : slList.foldl (fun acc t => acc + t.shape.getD 1 0) 0 = c := by
      have hgen : ∀ (xs : List (TensorVal UInt16)) (init : Nat),
          (∀ t ∈ xs, t.shape = [1, cOut, h, w]) →
          xs.foldl (fun acc t => acc + t.shape.getD 1 0) init = init + xs.length * cOut := by
        intro xs
        induction xs with
        | nil => intro _ _; simp
        | cons a as iha =>
          intro init hxs
          have ha := hxs a (List.mem_cons_self ..)
          simp only [List.foldl_cons, ha, List.getD_cons_succ, List.getD_cons_zero, List.length_cons]
          rw [iha (init + cOut) (fun u hu => hxs u (List.mem_cons_of_mem a hu)), Nat.succ_mul]; omega
      rw [hgen slList 0 htAllSh]; simp [slList, hcEq]
    have houtSh : ((List.range t0.shape.length).map fun i =>
        if i == 1 then c else t0.shape.getD i 0) = [1, c, h, w] := by
      rw [ht0Sh]; rfl
    have hn0 : 0 < shapeProd t0.shape := shapeProd_pos _ ((list_all_pos_iff _).mp ht0Pos)
    let tReord : TensorVal UInt16 := {
      shape := [1, c, h, w]
      data := fun outIdx =>
        let outCoords := unflatten [1, c, h, w] outIdx.val
        let axCoord := outCoords.getD 1 0
        match concatLookup 1 slList axCoord with
        | some (srcT, localAx) =>
          let inCoords := (List.range 4).map fun i => if i == 1 then localAx else outCoords.getD i 0
          let fIdx := flatIndex srcT.shape inCoords
          if hlt : fIdx < shapeProd srcT.shape then srcT.data ⟨fIdx, hlt⟩ else t0.data ⟨0, hn0⟩
        | none => t0.data ⟨0, hn0⟩
    }
    have hev : evalConcat 1 slList = some tReord := by
      rw [hslCons]; unfold evalConcat
      have haxGe : decide (1 >= t0.shape.length) = false := by rw [ht0Sh]; rfl
      simp only [ht0Pos, Bool.not_true, haxGe, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        ← hslCons, hcompat, hsumC, houtSh, hn0, ↓reduceDIte]
      apply congrArg some
      apply tensorVal_ext (by dsimp only [tReord]; rw [← hslCons, hsumC, houtSh])
      intro idx _
      dsimp only [tReord]
      have hlen4 : t0.shape.length = 4 := by rw [ht0Sh]; rfl
      simp only [hlen4]
      cases hcl : concatLookup 1 slList ((unflatten [1, c, h, w] idx).getD 1 0) <;> rfl
    have hLookupConst : ∀ (xs : List (TensorVal UInt16)),
        (∀ t ∈ xs, t.shape = [1, cOut, h, w]) →
        ∀ (q r : Nat) (hq : q < xs.length), r < cOut →
        concatLookup 1 xs (q * cOut + r) = some (xs[q], r) := by
      intro xs
      induction xs with
      | nil => intro _ _ _ hq; cases hq
      | cons a as iha =>
        intro hxs q r hq hr
        have ha := hxs a (List.mem_cons_self ..)
        unfold concatLookup
        cases q with
        | zero => simp [ha, hr]
        | succ q =>
          simp only [ha, List.getD_cons_succ, List.getD_cons_zero]
          have hnot : ¬ ((q + 1) * cOut + r < cOut) := by rw [Nat.succ_mul]; omega
          have hsub : (q + 1) * cOut + r - cOut = q * cOut + r := by rw [Nat.succ_mul]; omega
          simp only [hnot, ↓reduceIte, hsub]
          exact iha (fun u hu => hxs u (List.mem_cons_of_mem a hu)) q r (Nat.lt_of_succ_lt_succ hq) hr
    refine ⟨tReord, hev, rfl, fun bx byIdx co y0 x0 hbx hby hco hy0 hx0 => ?_⟩
    have hqLt : bx * b + byIdx < p := by
      have : (bx + 1) * b ≤ b * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hbx)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hchLt : (bx * b + byIdx) * cOut + co < c := by
      have : (bx * b + byIdx + 1) * cOut ≤ p * cOut := Nat.mul_le_mul_right cOut (Nat.succ_le_of_lt hqLt)
      rw [Nat.add_mul, Nat.one_mul, ← hcEq] at this; omega
    have hvcR := validCoords_4D hchLt hy0 hx0
    rw [tensorAtCoords_of_valid tReord _ hvcR]
    dsimp only [tReord]
    rw [unflatten_flatIndex_of_validCoords (by rw [← hxSh]; exact hPosX) hvcR]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [hLookupConst slList htAllSh (bx * b + byIdx) co (by simp [slList, hqLt]) hco]
    dsimp only
    have hgetSl : slList[bx * b + byIdx]'(by simp [slList, hqLt]) = slVal ⟨bx * b + byIdx, hqLt⟩ := by simp [slList]
    rw [hgetSl]
    have hvcS : ValidCoords (slVal ⟨bx * b + byIdx, hqLt⟩).shape [0, co, y0, x0] :=
      (hSlValOk _).2.1 ▸ validCoords_4D hco hy0 hx0
    have hInEq : ((List.range 4).map fun i => if i == 1 then co else [0, (bx * b + byIdx) * cOut + co, y0, x0].getD i 0) = [0, co, y0, x0] := rfl
    rw [hInEq, dite_eq_left (flatIndex_lt_of_validCoords hvcS), ← tensorAtCoords_of_valid _ _ hvcS]
    have hdivB : (bx * b + byIdx) / b = bx := by
      rw [Nat.mul_comm bx b, Nat.mul_add_div hbPos, Nat.div_eq_of_lt hby, Nat.add_zero]
    have hmodB : (bx * b + byIdx) % b = byIdx := by
      rw [Nat.mul_comm bx b, Nat.mul_add_mod, Nat.mod_eq_of_lt hby]
    simpa [hdivB, hmodB] using (hSlValOk ⟨bx * b + byIdx, hqLt⟩).2.2 co y0 x0 hco hy0 hx0
  obtain ⟨tReord, hReordEv, hReordSh, hReordAt⟩ := hCatReord
  -- Wire all (p + 9) nodes through evalNodes
  let g := mkWave5CoreGraph target { shape := #[1, c, h, w], dtype := .fp16 } steps
  have hEvalSl : ∀ (m : Nat) (hm : m ≤ p),
      ∃ envM, evalNodes sem env (g.nodes.toList.take m) = some envM ∧
        envM 0 = some x ∧
        ∀ j (hj : j < m), envM (j + 1) = some (slVal ⟨j, Nat.lt_of_lt_of_le hj hm⟩) := by
    intro m hm
    induction m with
    | zero => exact ⟨env, rfl, hEnv0, fun _ hj => by cases hj⟩
    | succ m ihm =>
      obtain ⟨envM, hEM, hE0, hEj⟩ := ihm (Nat.le_of_lt hm)
      have hlenG : g.nodes.toList.length = p + 9 := by simp [g, mkWave5CoreGraph, hStepsSz]
      rw [List.take_succ_eq_append_getElem (by omega), evalNodes_append, hEM]
      dsimp only
      have hst : steps[m]'(by omega) = slSteps[m]'(by omega) := by
        rw [hGetStep m (by omega)]; simp only [show m < p by omega, ↓reduceDIte]
      have hnd : g.nodes.toList[m]'(by omega) =
          { name := (slSteps[m]'(by omega)).nodeName "op",
            op := (slSteps[m]'(by omega)).op,
            inputs := #[0],
            outputs := #[(m + 1, { shape := #[1, cOut, h, w], dtype := .fp16 })] } := by
        have hInputs : (slSteps[m]'(by omega)).inputRefs = #[0] := by simp [slSteps, d2sReordSliceSteps]
        have hOutTy : (slSteps[m]'(by omega)).outTy = { shape := #[1, cOut, h, w], dtype := .fp16 } := by
          simp [slSteps, d2sReordSliceSteps, cOut, p]
        simp only [g, mkWave5CoreGraph, Array.toList_ofFn, List.getElem_ofFn, hst, hInputs, hOutTy]
      rw [hnd]
      have hok := hSlValOk ⟨m, hm⟩
      have hEvOp : sem.evalOp (slSteps[m]'(by omega)).op [x] [{ shape := #[1, cOut, h, w], dtype := .fp16 }] =
          some [slVal ⟨m, hm⟩] := by
        simp only [slSteps, d2sReordSliceSteps, Array.getElem_ofFn]
        cases mode <;> (rw [hlaw.slice_law _ _ _ _ _ _ rfl, hok.1]; rfl)
      rw [evalNodes_cons_step rfl (by simp [lookupAll, hE0]) hEvOp hok.2.1]
      refine ⟨Env.set envM (m + 1) (slVal ⟨m, hm⟩), rfl, by simp [Env.set, hE0], fun j hj => ?_⟩
      by_cases hjm : j = m
      · subst hjm; simp [Env.set]
      · simp [Env.set, beq_false_of_ne (show j + 1 ≠ m + 1 by omega), hEj j (by omega)]
  obtain ⟨envS, hES, _, hESj⟩ := hEvalSl p (Nat.le_refl _)
  have hLookCh : lookupAll envS chRefs.toList = some slList := by
    have hgen : ∀ (n : Nat) (f : Fin n → ValueId) (v : Fin n → TensorVal UInt16),
        (∀ i : Fin n, envS (f i) = some (v i)) →
        lookupAll envS (List.ofFn f) = some (List.ofFn v) := by
      intro n; induction n with
      | zero => intro _ _ _; rfl
      | succ n ihn => intro f v hf; rw [List.ofFn_succ, lookupAll, List.ofFn_succ, hf 0, ihn _ _ (fun i => hf i.succ)]
    simp only [chRefs, Array.toList_ofFn]
    exact hgen p _ _ (fun i => by simpa using hESj i.val i.isLt)
  let tail8 : Array TypedCoreStep := #[
    { suffix := joinSuffix (joinSuffix "" "w") "tr1", op := .transpose #[0, 1, 3, 2], inputRefs := #[reordRef], outTy := { shape := #[1, c, w, h], dtype := .fp16 } },
    { suffix := joinSuffix (joinSuffix "" "w") "rs1", op := .reshape #[1, b, c1 * w, h], inputRefs := #[reordRef + 1], outTy := { shape := #[1, b, c1 * w, h], dtype := .fp16 } },
    { suffix := joinSuffix (joinSuffix "" "w") "tr2", op := .transpose #[0, 2, 1, 3], inputRefs := #[reordRef + 2], outTy := { shape := #[1, c1 * w, b, h], dtype := .fp16 } },
    { suffix := joinSuffix (joinSuffix "" "w") "rs2", op := .reshape #[1, c1, w * b, h], inputRefs := #[reordRef + 3], outTy := { shape := #[1, c1, w * b, h], dtype := .fp16 } },
    { suffix := joinSuffix "" "w_tr3", op := .transpose #[0, 1, 3, 2], inputRefs := #[reordRef + 4], outTy := { shape := #[1, c1, h, w * b], dtype := .fp16 } },
    { suffix := joinSuffix "" "hrs1", op := .reshape #[1, b, cOut * h, w * b], inputRefs := #[midRef], outTy := { shape := #[1, b, cOut * h, w * b], dtype := .fp16 } },
    { suffix := joinSuffix "" "htr", op := .transpose #[0, 2, 1, 3], inputRefs := #[midRef + 1], outTy := { shape := #[1, cOut * h, b, w * b], dtype := .fp16 } },
    { suffix := "", op := .reshape #[1, cOut, h * b, w * b], inputRefs := #[midRef + 2], outTy := { shape := #[1, cOut, h * b, w * b], dtype := .fp16 } }
  ]
  have hWH : wSteps ++ hSteps = tail8 := by apply Array.toList_inj.mp; simp [wSteps, hSteps, tail8]
  have hDropNodes : g.nodes.toList = g.nodes.toList.take p ++
      ({ name := reordStep.nodeName "op", op := reordStep.op, inputs := reordStep.inputRefs, outputs := #[(reordRef, reordStep.outTy)] } ::
      List.ofFn (n := 8) fun j : Fin 8 =>
        let st := tail8[j.val]'(by simp [tail8])
        { name := st.nodeName "op", op := st.op, inputs := st.inputRefs, outputs := #[(reordRef + j.val + 1, st.outTy)] }) := by
    have hlenG : g.nodes.toList.length = p + 9 := by simp [g, mkWave5CoreGraph, hStepsSz]
    refine List.ext_getElem (by simp [hlenG]) fun k hk1 hk2 => ?_
    by_cases hkP : k < p
    · rw [List.getElem_append_left (by simp [hlenG]; omega), List.getElem_take]
    · have hlenT : (g.nodes.toList.take p).length = p := by simp [hlenG]
      rw [List.getElem_append_right (by rw [hlenT]; omega)]
      by_cases hkEq : k = p
      · subst hkEq
        have hstP : steps[p]'(by omega) = reordStep := by rw [hGetStep p (by omega)]; simp
        simp only [hlenT, Nat.sub_self, List.getElem_cons_zero]
        simp only [g, mkWave5CoreGraph, Array.toList_ofFn, List.getElem_ofFn, hstP, reordRef]
      · have hpos : k - p = (k - (p + 1)) + 1 := by omega
        have hstK : steps[k]'(by omega) = tail8[k - (p + 1)]'(by simp [tail8]; omega) := by
          rw [hGetStep k (by omega)]
          simp only [show ¬ (k < p) by omega, show ¬ (k = p) by omega, ↓reduceDIte, hWH]
        have hOutId : reordRef + (k - (p + 1)) + 1 = k + 1 := by dsimp only [reordRef]; omega
        simp only [hlenT, hpos, List.getElem_cons_succ, List.getElem_ofFn]
        simp only [g, mkWave5CoreGraph, Array.toList_ofFn, List.getElem_ofFn, hstK, hOutId]
  have hEvReord : sem.evalOp (.concat 1) slList [{ shape := #[1, c, h, w], dtype := .fp16 }] = some [tReord] := by
    rw [hlaw.concat_law _ _ _ _ rfl, hReordEv]; rfl
  obtain ⟨y, envF, hEv8, hEnvF, hySh, hyAt⟩ :=
    d2s_view_8step (reordRef := reordRef) hlaw hc hh hw hbPos hdiv (Env.set envS reordRef tReord) tReord hReordSh (by simp [Env.set])
  have hGraph : evalGraphOutputs sem g env = some [y] := by
    simp only [evalGraphOutputs, evalGraph]
    have hInM : inputShapesMatch env g.inputs.toList = true := by
      simp [g, mkWave5CoreGraph, inputShapesMatch, hEnv0, hxSh]
    simp only [hInM, ↓reduceIte]
    rw [hDropNodes, evalNodes_append, hES]
    dsimp only
    rw [evalNodes_cons_step rfl hLookCh hEvReord hReordSh]
    rw [hEv8]
    dsimp only
    have hOutRef : steps.size = reordRef + 8 := by dsimp only [reordRef]; omega
    simp [lookupAll, g, mkWave5CoreGraph, hOutRef, hEnvF]
  refine ⟨y, hGraph, hySh, fun co yo xo hco hyo hxo => ?_⟩
  rw [hyAt co yo xo hco hyo hxo]
  exact hReordAt (xo % b) (yo % b) co (yo / b) (xo / b)
    (Nat.mod_lt _ hbPos) (Nat.mod_lt _ hbPos) hco
    (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hyo))
    (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hxo))

private theorem s2d_untiled_sound {c h w b : Nat}
    (hc : c > 0) (hh : h > 0) (hw : w > 0) (hb2 : b ≥ 2) (hdivH : h % b = 0) (hdivW : w % b = 0)
    (hhLe : h ≤ 128) (hwOutLe : w / b ≤ 128)
    (hcwLe : c * (w / b) ≤ 16384) (hcmhLe : (b * c) * (h / b) ≤ 16384) :
    let plan : SpaceToDepthPlan := { c := c, h := h, w := w, b := b, outShape := #[1, b * b * c, h / b, w / b], isElided := b == 1 }
    let steps := lowerSpaceToDepthSteps .fp16 plan
    Wave5StepsScoped steps ∧
    ∀ (sem : OpSemantics CoreOp UInt16), CoreViewLawful sem →
      ∀ (target : Target) (x : TensorVal UInt16) (env : Env UInt16),
        x.shape = [1, c, h, w] → env 0 = some x →
        ∃ y, evalGraphOutputs sem (mkWave5CoreGraph target { shape := #[1, c, h, w], dtype := .fp16 } steps) env = some [y] ∧
          y.shape = [1, b * b * c, h / b, w / b] ∧
          ∀ co yo xo, co < b * b * c → yo < h / b → xo < w / b →
            let byIdx := co / (b * c)
            let rem := co % (b * c)
            let bxIdx := rem / c
            let cIn := rem % c
            tensorAtCoords? y [0, co, yo, xo] =
              tensorAtCoords? x [0, cIn, yo * b + byIdx, xo * b + bxIdx] := by
  dsimp only
  let hOut := h / b
  let wOut := w / b
  let cMid := b * c
  let cOut := b * b * c
  have hbPos : b > 0 := by omega
  have hhEq : h = hOut * b := by
    have hdm := Nat.div_add_mod h b; rw [hdivH, Nat.add_zero, Nat.mul_comm] at hdm; exact hdm.symm
  have hwEq : w = wOut * b := by
    have hdm := Nat.div_add_mod w b; rw [hdivW, Nat.add_zero, Nat.mul_comm] at hdm; exact hdm.symm
  have hhOutPos : hOut > 0 := by
    apply Classical.byContradiction; intro h0
    have h0' : hOut = 0 := Nat.eq_zero_of_not_pos h0
    have hhEq' : h = hOut * b := hhEq
    rw [h0', Nat.zero_mul] at hhEq'; omega
  have hwOutPos : wOut > 0 := by
    apply Classical.byContradiction; intro h0
    have h0' : wOut = 0 := Nat.eq_zero_of_not_pos h0
    have hwEq' : w = wOut * b := hwEq
    rw [h0', Nat.zero_mul] at hwEq'; omega
  have hcMidPos : cMid > 0 := Nat.mul_pos hbPos hc
  have hcOutPos : cOut > 0 := Nat.mul_pos (Nat.mul_pos hbPos hbPos) hc
  have hbNe1 : (b == 1) = false := beq_false_of_ne (by omega)
  have hU1 : (h <= 128 && wOut <= 128) = true := by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hhLe, hwOutLe⟩
  have hU2 : decide (c * wOut <= 16384) = true := decide_eq_true hcwLe
  have hU3 : decide (cMid * hOut <= 16384) = true := decide_eq_true hcmhLe
  let steps8 : Array TypedCoreStep := #[
    { suffix := joinSuffix "w" "tr1", op := .transpose #[0, 1, 3, 2], inputRefs := #[0], outTy := { shape := #[1, c, w, h], dtype := .fp16 } },
    { suffix := joinSuffix "w" "rs1", op := .reshape #[1, c * wOut, b, h], inputRefs := #[1], outTy := { shape := #[1, c * wOut, b, h], dtype := .fp16 } },
    { suffix := joinSuffix "w" "tr2", op := .transpose #[0, 2, 1, 3], inputRefs := #[2], outTy := { shape := #[1, b, c * wOut, h], dtype := .fp16 } },
    { suffix := joinSuffix "w" "rs2", op := .reshape #[1, cMid, wOut, h], inputRefs := #[3], outTy := { shape := #[1, cMid, wOut, h], dtype := .fp16 } },
    { suffix := joinSuffix "w" "tr3", op := .transpose #[0, 1, 3, 2], inputRefs := #[4], outTy := { shape := #[1, cMid, h, wOut], dtype := .fp16 } },
    { suffix := "hrs1", op := .reshape #[1, cMid * hOut, b, wOut], inputRefs := #[5], outTy := { shape := #[1, cMid * hOut, b, wOut], dtype := .fp16 } },
    { suffix := "htr", op := .transpose #[0, 2, 1, 3], inputRefs := #[6], outTy := { shape := #[1, b, cMid * hOut, wOut], dtype := .fp16 } },
    { suffix := "", op := .reshape #[1, cOut, hOut, wOut], inputRefs := #[7], outTy := { shape := #[1, cOut, hOut, wOut], dtype := .fp16 } }
  ]
  have hStepsEq : lowerSpaceToDepthSteps .fp16
      { c := c, h := h, w := w, b := b, outShape := #[1, cOut, hOut, wOut], isElided := b == 1 } = steps8 := by
    unfold lowerSpaceToDepthSteps
    dsimp only [Id.run, bind, Bind.bind, pure, Pure.pure]
    have hU1' : h ≤ 128 ∧ w / b ≤ 128 := ⟨hhLe, hwOutLe⟩
    simp only [hbNe1, Bool.false_eq_true, ↓reduceIte, hU1', hcwLe, hcmhLe]
    apply Array.ext_iff.mpr
    simp [steps8, cMid, cOut, hOut, wOut]
  rw [hStepsEq]
  have hScoped : Wave5StepsScoped steps8 := by
    intro k hk r hr
    rcases k with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | k))))))) <;> simp [steps8] at hk hr <;> omega
  refine ⟨hScoped, fun sem hlaw target x env hxSh hEnv0 => ?_⟩
  obtain ⟨t1, ht1Ev, ht1Sh, ht1At⟩ := evalTranspose_4D_0132 hc hh hw x hxSh
  obtain ⟨t2, ht2Ev, ht2Sh, ht2At⟩ := evalReshape_4D (Nat.mul_pos hc hwOutPos) hbPos hh
    (by rw [hwEq]; ac_rfl) t1 ht1Sh
  obtain ⟨t3, ht3Ev, ht3Sh, ht3At⟩ := evalTranspose_4D_0213 (Nat.mul_pos hc hwOutPos) hbPos hh t2 ht2Sh
  obtain ⟨t4, ht4Ev, ht4Sh, ht4At⟩ := evalReshape_4D hcMidPos hwOutPos hh
    (by dsimp only [cMid]; ac_rfl) t3 ht3Sh
  obtain ⟨t5, ht5Ev, ht5Sh, ht5At⟩ := evalTranspose_4D_0132 hcMidPos hwOutPos hh t4 ht4Sh
  obtain ⟨t6, ht6Ev, ht6Sh, ht6At⟩ := evalReshape_4D (Nat.mul_pos hcMidPos hhOutPos) hbPos hwOutPos
    (by rw [hhEq]; ac_rfl) t5 ht5Sh
  obtain ⟨t7, ht7Ev, ht7Sh, ht7At⟩ := evalTranspose_4D_0213 (Nat.mul_pos hcMidPos hhOutPos) hbPos hwOutPos t6 ht6Sh
  obtain ⟨y, hyEv, hySh, hyAt⟩ := evalReshape_4D hcOutPos hhOutPos hwOutPos
    (by dsimp only [cOut, cMid]; ac_rfl) t7 ht7Sh
  have hEv1 : sem.evalOp (.transpose #[0, 1, 3, 2]) [x] [{ shape := #[1, c, w, h], dtype := .fp16 }] = some [t1] := by rw [hlaw.transpose_law _ _ _ _ rfl, ht1Ev]; rfl
  have hEv2 : sem.evalOp (.reshape #[1, c * wOut, b, h]) [t1] [{ shape := #[1, c * wOut, b, h], dtype := .fp16 }] = some [t2] := by rw [hlaw.reshape_law _ _ _ _ rfl, ht2Ev]; rfl
  have hEv3 : sem.evalOp (.transpose #[0, 2, 1, 3]) [t2] [{ shape := #[1, b, c * wOut, h], dtype := .fp16 }] = some [t3] := by rw [hlaw.transpose_law _ _ _ _ rfl, ht3Ev]; rfl
  have hEv4 : sem.evalOp (.reshape #[1, cMid, wOut, h]) [t3] [{ shape := #[1, cMid, wOut, h], dtype := .fp16 }] = some [t4] := by rw [hlaw.reshape_law _ _ _ _ rfl, ht4Ev]; rfl
  have hEv5 : sem.evalOp (.transpose #[0, 1, 3, 2]) [t4] [{ shape := #[1, cMid, h, wOut], dtype := .fp16 }] = some [t5] := by rw [hlaw.transpose_law _ _ _ _ rfl, ht5Ev]; rfl
  have hEv6 : sem.evalOp (.reshape #[1, cMid * hOut, b, wOut]) [t5] [{ shape := #[1, cMid * hOut, b, wOut], dtype := .fp16 }] = some [t6] := by rw [hlaw.reshape_law _ _ _ _ rfl, ht6Ev]; rfl
  have hEv7 : sem.evalOp (.transpose #[0, 2, 1, 3]) [t6] [{ shape := #[1, b, cMid * hOut, wOut], dtype := .fp16 }] = some [t7] := by rw [hlaw.transpose_law _ _ _ _ rfl, ht7Ev]; rfl
  have hEv8 : sem.evalOp (.reshape #[1, cOut, hOut, wOut]) [t7] [{ shape := #[1, cOut, hOut, wOut], dtype := .fp16 }] = some [y] := by rw [hlaw.reshape_law _ _ _ _ rfl, hyEv]; rfl
  have hGraph : evalGraphOutputs sem (mkWave5CoreGraph target { shape := #[1, c, h, w], dtype := .fp16 } steps8) env = some [y] := by
    simp only [evalGraphOutputs, evalGraph, mkWave5CoreGraph, inputShapesMatch, hEnv0, hxSh,
      beq_self_eq_true, Bool.and_true, ↓reduceIte, Array.toList_ofFn, steps8,
      List.size_toArray, List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero,
      Fin.val_zero, Fin.val_succ]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0]) hEv1 ht1Sh]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hEv2 ht2Sh]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hEv3 ht3Sh]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hEv4 ht4Sh]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hEv5 ht5Sh]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hEv6 ht6Sh]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hEv7 ht7Sh]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hEv8 hySh]
    simp [evalNodes, lookupAll, Env.set]
  refine ⟨y, hGraph, hySh, fun co yo xo hco hyo hxo => ?_⟩
  let byIdx := co / cMid; let rem := co % cMid; let bxIdx := rem / c; let cIn := rem % c
  have hbyLt : byIdx < b := Nat.div_lt_of_lt_mul (by
    dsimp only [cMid, cOut] at hco ⊢
    rw [Nat.mul_comm (b * c) b, ← Nat.mul_assoc]; exact hco)
  have hremLt : rem < cMid := Nat.mod_lt _ hcMidPos
  have hbxLt : bxIdx < b := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hremLt)
  have hcInLt : cIn < c := Nat.mod_lt _ hc
  have hcoEq : byIdx * cMid + rem = co := by rw [Nat.mul_comm]; exact Nat.div_add_mod co cMid
  have hremEq : bxIdx * c + cIn = rem := by rw [Nat.mul_comm]; exact Nat.div_add_mod rem c
  have hyInLt : yo * b + byIdx < h := by
    have : (yo + 1) * b ≤ hOut * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hyo)
    rw [Nat.add_mul, Nat.one_mul, ← hhEq] at this; omega
  have hxInLt : xo * b + bxIdx < w := by
    have : (xo + 1) * b ≤ wOut * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hxo)
    rw [Nat.add_mul, Nat.one_mul, ← hwEq] at this; omega
  have hrhLt : rem * hOut + yo < cMid * hOut := by
    have : (rem + 1) * hOut ≤ cMid * hOut := Nat.mul_le_mul_right hOut (Nat.succ_le_of_lt hremLt)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hcxLt : cIn * wOut + xo < c * wOut := by
    have : (cIn + 1) * wOut ≤ c * wOut := Nat.mul_le_mul_right wOut (Nat.succ_le_of_lt hcInLt)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  rw [hyAt co yo xo byIdx (rem * hOut + yo) xo hco hyo hxo hbyLt hrhLt hxo
    (by congr 1; congr 1; rw [← hcoEq, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc])]
  rw [ht7At byIdx (rem * hOut + yo) xo hbyLt hrhLt hxo]
  rw [ht6At (rem * hOut + yo) byIdx xo rem (yo * b + byIdx) xo hrhLt hbyLt hxo hremLt hyInLt hxo
    (by congr 1; congr 1; rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, ← hhEq])]
  rw [ht5At rem (yo * b + byIdx) xo hremLt hyInLt hxo]
  rw [ht4At rem xo (yo * b + byIdx) bxIdx (cIn * wOut + xo) (yo * b + byIdx) hremLt hxo hyInLt hbxLt hcxLt hyInLt
    (by congr 1; congr 1; rw [← hremEq, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc])]
  rw [ht3At bxIdx (cIn * wOut + xo) (yo * b + byIdx) hbxLt hcxLt hyInLt]
  rw [ht2At (cIn * wOut + xo) bxIdx (yo * b + byIdx) cIn (xo * b + bxIdx) (yo * b + byIdx) hcxLt hbxLt hyInLt hcInLt hxInLt hyInLt
    (by congr 1; congr 1; rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, ← hwEq])]
  exact ht1At cIn (xo * b + bxIdx) (yo * b + byIdx) hcInLt hxInLt hyInLt

theorem wave5_depth_space_sound : Vane.Spec.S_wave5_depth_space_sound := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · -- DepthToSpace
    intro inShape bs? modeStr plan hPlan
    unfold planDepthToSpaceOp at hPlan
    dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hPlan
    by_cases hbadSh : (inShape.size != 4 || inShape[0]! != 1) = true
    · simp only [hbadSh, ↓reduceIte] at hPlan; cases hPlan
    · simp only [hbadSh, Bool.false_eq_true, ↓reduceIte] at hPlan
      have hSh4 : inShape.size = 4 ∧ inShape[0]! = 1 := by
        simp only [Bool.or_eq_true, bne_iff_ne, not_or, Classical.not_not] at hbadSh; exact hbadSh
      have hInEq : inShape = #[1, inShape[1]!, inShape[2]!, inShape[3]!] := by
        apply Array.ext (by simp [hSh4.1]); intro i hi1 _
        rcases i with _ | (_ | (_ | (_ | i)))
        · simpa [hSh4.1] using hSh4.2
        · simp [hSh4.1]
        · simp [hSh4.1]
        · simp [hSh4.1]
        · omega
      by_cases hzeroDim : (inShape[1]! == 0 || inShape[2]! == 0 || inShape[3]! == 0) = true
      · simp only [hzeroDim, ↓reduceIte] at hPlan; cases hPlan
      · simp only [hzeroDim, Bool.false_eq_true, ↓reduceIte] at hPlan
        have hPos : inShape[1]! > 0 ∧ inShape[2]! > 0 ∧ inShape[3]! > 0 := by
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hzeroDim; omega
        cases bs? with
        | none => cases hPlan
        | some bs =>
          by_cases hbs : bs ≤ 0
          · simp only [hbs, ↓reduceIte] at hPlan; cases hPlan
          · simp only [hbs, ↓reduceIte] at hPlan
            have hbGe1 : bs.toNat ≥ 1 := by omega
            have hBranch : ∀ m : DepthToSpaceMode,
                (if (inShape[1]! % (bs.toNat * bs.toNat) != 0) = true then
                  Except.error (toString "DepthToSpace input channels C=" ++ toString inShape[1]! ++
                    toString " not divisible by blocksize^2=" ++ toString (bs.toNat * bs.toNat))
                else
                  Except.ok ({
                    c := inShape[1]!, h := inShape[2]!, w := inShape[3]!, b := bs.toNat, mode := m,
                    outShape := #[1, inShape[1]! / (bs.toNat * bs.toNat), inShape[2]! * bs.toNat, inShape[3]! * bs.toNat],
                    isElided := bs.toNat == 1
                  } : DepthToSpacePlan)) = .ok plan →
                inShape = #[1, plan.c, plan.h, plan.w] ∧
                plan.c > 0 ∧ plan.h > 0 ∧ plan.w > 0 ∧ plan.b ≥ 1 ∧
                plan.c % (plan.b * plan.b) = 0 ∧
                plan.outShape = #[1, plan.c / (plan.b * plan.b), plan.h * plan.b, plan.w * plan.b] ∧
                shapeProd plan.outShape.toList = shapeProd inShape.toList ∧
                (plan.b ≥ 2 → plan.h ≤ 128 → plan.w * plan.b ≤ 128 →
                 plan.b * (plan.c / (plan.b * plan.b)) * plan.w ≤ 16384 →
                 (plan.c / (plan.b * plan.b)) * plan.h ≤ 16384 →
                 ∃ steps, lowerDepthToSpaceSteps .fp16 plan = .ok steps ∧
                   Wave5StepsScoped steps ∧
                   ∀ (sem : OpSemantics CoreOp UInt16), CoreViewLawful sem →
                     ∀ (target : Target) (x : TensorVal UInt16) (env : Env UInt16),
                       x.shape = inShape.toList → env 0 = some x →
                       ∃ y, evalGraphOutputs sem (mkWave5CoreGraph target { shape := inShape, dtype := .fp16 } steps) env = some [y] ∧
                         y.shape = plan.outShape.toList ∧
                         ∀ co yo xo, co < plan.c / (plan.b * plan.b) → yo < plan.h * plan.b → xo < plan.w * plan.b →
                           let cIn := match plan.mode with
                             | .dcr => ((yo % plan.b) * plan.b + (xo % plan.b)) * (plan.c / (plan.b * plan.b)) + co
                             | .crd => (co * plan.b + (yo % plan.b)) * plan.b + (xo % plan.b)
                           tensorAtCoords? y [0, co, yo, xo] = tensorAtCoords? x [0, cIn, yo / plan.b, xo / plan.b]) := by
              intro mode hBr
              by_cases hdiv : (inShape[1]! % (bs.toNat * bs.toNat) != 0) = true
              · simp only [hdiv, ↓reduceIte] at hBr; cases hBr
              · simp only [hdiv, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hBr
                subst hBr
                have hdiv0 : inShape[1]! % (bs.toNat * bs.toNat) = 0 := by simpa [bne] using hdiv
                have hProd : shapeProd (#[1, inShape[1]! / (bs.toNat * bs.toNat), inShape[2]! * bs.toNat, inShape[3]! * bs.toNat]).toList =
                    shapeProd inShape.toList := by
                  rw [hInEq]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
                  have hdm := Nat.div_add_mod inShape[1]! (bs.toNat * bs.toNat)
                  rw [hdiv0, Nat.add_zero] at hdm
                  calc inShape[1]! / (bs.toNat * bs.toNat) * (inShape[2]! * bs.toNat * (inShape[3]! * bs.toNat))
                      = (bs.toNat * bs.toNat * (inShape[1]! / (bs.toNat * bs.toNat))) * (inShape[2]! * inShape[3]!) := by ac_rfl
                    _ = inShape[1]! * (inShape[2]! * inShape[3]!) := by rw [hdm]
                refine ⟨hInEq, hPos.1, hPos.2.1, hPos.2.2, hbGe1, hdiv0, rfl, hProd, ?_⟩
                intro hb2 hhLe hwLe hc1wLe hcohLe
                have h := d2s_untiled_sound mode hPos.1 hPos.2.1 hPos.2.2 hb2 hdiv0 hhLe hwLe hc1wLe hcohLe
                rw [hInEq]; exact h
            split at hPlan
            · exact hBranch .dcr hPlan
            · exact hBranch .crd hPlan
            · cases hPlan
  · -- SpaceToDepth
    intro inShape bs? plan hPlan
    unfold planSpaceToDepthOp at hPlan
    dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hPlan
    by_cases hbadSh : (inShape.size != 4 || inShape[0]! != 1) = true
    · simp only [hbadSh, ↓reduceIte] at hPlan; cases hPlan
    · simp only [hbadSh, Bool.false_eq_true, ↓reduceIte] at hPlan
      have hSh4 : inShape.size = 4 ∧ inShape[0]! = 1 := by
        simp only [Bool.or_eq_true, bne_iff_ne, not_or, Classical.not_not] at hbadSh; exact hbadSh
      have hInEq : inShape = #[1, inShape[1]!, inShape[2]!, inShape[3]!] := by
        apply Array.ext (by simp [hSh4.1]); intro i hi1 _
        rcases i with _ | (_ | (_ | (_ | i)))
        · simpa [hSh4.1] using hSh4.2
        · simp [hSh4.1]
        · simp [hSh4.1]
        · simp [hSh4.1]
        · omega
      by_cases hzeroDim : (inShape[1]! == 0 || inShape[2]! == 0 || inShape[3]! == 0) = true
      · simp only [hzeroDim, ↓reduceIte] at hPlan; cases hPlan
      · simp only [hzeroDim, Bool.false_eq_true, ↓reduceIte] at hPlan
        have hPos : inShape[1]! > 0 ∧ inShape[2]! > 0 ∧ inShape[3]! > 0 := by
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hzeroDim; omega
        cases bs? with
        | none => cases hPlan
        | some bs =>
          by_cases hbs : bs ≤ 0
          · simp only [hbs, ↓reduceIte] at hPlan; cases hPlan
          · simp only [hbs, ↓reduceIte] at hPlan
            have hbGe1 : bs.toNat ≥ 1 := by omega
            by_cases hdiv : (inShape[2]! % bs.toNat != 0 || inShape[3]! % bs.toNat != 0) = true
            · simp only [hdiv, ↓reduceIte] at hPlan; cases hPlan
            · simp only [hdiv, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hPlan
              subst hPlan
              have hdivHW : inShape[2]! % bs.toNat = 0 ∧ inShape[3]! % bs.toNat = 0 := by
                simp only [Bool.or_eq_true, bne_iff_ne, not_or, Classical.not_not] at hdiv; exact hdiv
              have hProd : shapeProd (#[1, bs.toNat * bs.toNat * inShape[1]!, inShape[2]! / bs.toNat, inShape[3]! / bs.toNat]).toList =
                  shapeProd inShape.toList := by
                rw [hInEq]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
                have hdmH := Nat.div_add_mod inShape[2]! bs.toNat
                have hdmW := Nat.div_add_mod inShape[3]! bs.toNat
                rw [hdivHW.1, Nat.add_zero] at hdmH
                rw [hdivHW.2, Nat.add_zero] at hdmW
                calc bs.toNat * bs.toNat * inShape[1]! * (inShape[2]! / bs.toNat * (inShape[3]! / bs.toNat))
                    = inShape[1]! * ((bs.toNat * (inShape[2]! / bs.toNat)) * (bs.toNat * (inShape[3]! / bs.toNat))) := by ac_rfl
                  _ = inShape[1]! * (inShape[2]! * inShape[3]!) := by rw [hdmH, hdmW]
              refine ⟨hInEq, hPos.1, hPos.2.1, hPos.2.2, hbGe1, hdivHW.1, hdivHW.2, rfl, hProd, ?_⟩
              intro hb2 hhLe hwOutLe hcwLe hcmhLe
              have h := s2d_untiled_sound hPos.1 hPos.2.1 hPos.2.2 hb2 hdivHW.1 hdivHW.2 hhLe hwOutLe hcwLe hcmhLe
              rw [hInEq]; exact h

-- ============================================================================
-- 13. Frozen Spec 11: Resize & Upsample (`S_wave5_resize_upsample_sound`)
-- ============================================================================

private theorem parseIntScaleWave5_pos {opName axLbl : String} {f : Float} {n : Nat}
    (h : parseIntScaleWave5 opName f axLbl = .ok n) : n ≥ 1 := by
  unfold parseIntScaleWave5 at h
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  by_cases h1 : (f.isNaN || f.isInf || decide (f < 1.0) || decide (f > 65535.0)) = true
  · simp only [h1, ↓reduceIte] at h; cases h
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (f != Float.ofNat f.toUInt64.toNat || f.toUInt64.toNat == 0) = true
    · simp only [h2, ↓reduceIte] at h; cases h
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
      subst h
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h2; omega

private theorem nearest_wUpsample_5step {sem : OpSemantics CoreOp UInt16} (hlaw : CoreViewLawful sem)
    {c h w sw : Nat} (hc : c > 0) (hh : h > 0) (hw : w > 0) (hsw : sw > 1)
    (env : Env UInt16) (x : TensorVal UInt16) (hxSh : x.shape = [1, c, h, w]) (hEnv0 : env 0 = some x) :
    ∃ t5 env5,
      let wSteps : Array TypedCoreStep := #[
        { suffix := joinSuffix "w" "tr1", op := .transpose #[0, 1, 3, 2], inputRefs := #[0], outTy := { shape := #[1, c, w, h], dtype := .fp16 } },
        { suffix := joinSuffix "w" "rs1", op := .reshape #[1, c * w, 1, h], inputRefs := #[1], outTy := { shape := #[1, c * w, 1, h], dtype := .fp16 } },
        { suffix := joinSuffix "w" "cat", op := .concat 2, inputRefs := Array.replicate sw 2, outTy := { shape := #[1, c * w, sw, h], dtype := .fp16 } },
        { suffix := joinSuffix "w" "rs2", op := .reshape #[1, c, sw * w, h], inputRefs := #[3], outTy := { shape := #[1, c, sw * w, h], dtype := .fp16 } },
        { suffix := joinSuffix "w" "tr2", op := .transpose #[0, 1, 3, 2], inputRefs := #[4], outTy := { shape := #[1, c, h, sw * w], dtype := .fp16 } }
      ]
      evalNodes sem env (List.ofFn (n := 5) fun k : Fin 5 =>
        let st := wSteps[k.val]'(by simp [wSteps])
        { name := st.nodeName "op", op := st.op, inputs := st.inputRefs, outputs := #[(k.val + 1, st.outTy)] }) = some env5 ∧
      env5 5 = some t5 ∧
      t5.shape = [1, c, h, sw * w] ∧
      ∀ ch y0 xo, ch < c → y0 < h → xo < sw * w →
        tensorAtCoords? t5 [0, ch, y0, xo] = tensorAtCoords? x [0, ch, y0, xo / sw] := by
  have hswPos : sw > 0 := by omega
  obtain ⟨t1, ht1Ev, ht1Sh, ht1At⟩ := evalTranspose_4D_0132 hc hh hw x hxSh
  obtain ⟨t2, ht2Ev, ht2Sh, ht2At⟩ := evalReshape_4D (Nat.mul_pos hc hw) Nat.zero_lt_one hh (by simp) t1 ht1Sh
  have ht2Pos : ∀ d ∈ t2.shape, d > 0 := by
    rw [ht2Sh]; intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · omega
    · exact Nat.mul_pos hc hw
    · omega
    · omega
  obtain ⟨t3, ht3Ev, ht3Sh, ht3At⟩ := evalConcat_replicate 2 sw t2 hswPos (by rw [ht2Sh]; simp) ht2Pos
  have ht3Sh4 : t3.shape = [1, c * w, sw, h] := by simp [ht3Sh, ht2Sh]
  obtain ⟨t4, ht4Ev, ht4Sh, ht4At⟩ := evalReshape_4D hc (Nat.mul_pos hswPos hw) hh
    (by ac_rfl) t3 ht3Sh4
  obtain ⟨t5, ht5Ev, ht5Sh, ht5At⟩ := evalTranspose_4D_0132 hc (Nat.mul_pos hswPos hw) hh t4 ht4Sh
  have hEv1 : sem.evalOp (.transpose #[0, 1, 3, 2]) [x] [{ shape := #[1, c, w, h], dtype := .fp16 }] = some [t1] := by rw [hlaw.transpose_law _ _ _ _ rfl, ht1Ev]; rfl
  have hEv2 : sem.evalOp (.reshape #[1, c * w, 1, h]) [t1] [{ shape := #[1, c * w, 1, h], dtype := .fp16 }] = some [t2] := by rw [hlaw.reshape_law _ _ _ _ rfl, ht2Ev]; rfl
  have hEv3 : sem.evalOp (.concat 2) (List.replicate sw t2) [{ shape := #[1, c * w, sw, h], dtype := .fp16 }] = some [t3] := by rw [hlaw.concat_law _ _ _ _ rfl, ht3Ev]; rfl
  have hEv4 : sem.evalOp (.reshape #[1, c, sw * w, h]) [t3] [{ shape := #[1, c, sw * w, h], dtype := .fp16 }] = some [t4] := by rw [hlaw.reshape_law _ _ _ _ rfl, ht4Ev]; rfl
  have hEv5 : sem.evalOp (.transpose #[0, 1, 3, 2]) [t4] [{ shape := #[1, c, h, sw * w], dtype := .fp16 }] = some [t5] := by rw [hlaw.transpose_law _ _ _ _ rfl, ht5Ev]; rfl
  have hLook3 : lookupAll (Env.set (Env.set env 1 t1) 2 t2) (Array.replicate sw 2).toList = some (List.replicate sw t2) := by
    rw [Array.toList_replicate]; exact lookupAll_replicate _ 2 t2 (by simp [Env.set]) sw
  refine ⟨t5, Env.set (Env.set (Env.set (Env.set (Env.set env 1 t1) 2 t2) 3 t3) 4 t4) 5 t5, ?_, by simp [Env.set], ht5Sh, ?_⟩
  · simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv0]) hEv1 ht1Sh]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hEv2 ht2Sh]
    rw [evalNodes_cons_step rfl hLook3 hEv3 ht3Sh4]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hEv4 ht4Sh]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hEv5 ht5Sh]
    rfl
  · intro ch y0 xo hch hy0 hxo
    let xIn := xo / sw; let bx := xo % sw
    have hxInLt : xIn < w := Nat.div_lt_of_lt_mul hxo
    have hbxLt : bx < sw := Nat.mod_lt _ hswPos
    have hxoEq : xIn * sw + bx = xo := by rw [Nat.mul_comm]; exact Nat.div_add_mod xo sw
    have hcxLt : ch * w + xIn < c * w := by
      have : (ch + 1) * w ≤ c * w := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hch)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    rw [ht5At ch y0 xo hch hy0 hxo]
    rw [ht4At ch xo y0 (ch * w + xIn) bx y0 hch hxo hy0 hcxLt hbxLt hy0
      (by congr 1; congr 1; rw [← hxoEq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm w sw, Nat.add_assoc])]
    have hvc3 : ValidCoords t3.shape [0, ch * w + xIn, bx, y0] := ht3Sh4 ▸ validCoords_4D hcxLt hbxLt hy0
    have hcat := ht3At [0, ch * w + xIn, bx, y0] hvc3
    have hInEq : ((List.range t2.shape.length).map fun i =>
        if i == 2 then [0, ch * w + xIn, bx, y0].getD i 0 % t2.shape[2]'(by rw [ht2Sh]; simp)
        else [0, ch * w + xIn, bx, y0].getD i 0) = [0, ch * w + xIn, 0, y0] := by
      have hlen2 : t2.shape.length = 4 := by rw [ht2Sh]; rfl
      have ht22 : ∀ hp : 2 < t2.shape.length, t2.shape[2]'hp = 1 := by
        have h : ∀ (l : List Nat) (hl : l = [1, c * w, 1, h]) (hp : 2 < l.length), l[2]'hp = 1 := by
          rintro _ rfl _; rfl
        exact h t2.shape ht2Sh
      simp only [ht22, Nat.mod_one]; rw [hlen2]; rfl
    rw [hcat, hInEq]
    rw [ht2At (ch * w + xIn) 0 y0 ch xIn y0 hcxLt Nat.zero_lt_one hy0 hch hxInLt hy0 (by simp)]
    exact ht1At ch xIn y0 hch hxInLt hy0

private theorem nearest_hUpsample_3step {sem : OpSemantics CoreOp UInt16} (hlaw : CoreViewLawful sem)
    {c h curW sh base : Nat} (hc : c > 0) (hh : h > 0) (hcurW : curW > 0) (hsh : sh > 1)
    (env : Env UInt16) (tIn : TensorVal UInt16) (htSh : tIn.shape = [1, c, h, curW]) (hEnvB : env base = some tIn) :
    ∃ y envF,
      let hSteps : Array TypedCoreStep := #[
        { suffix := "hrs1", op := .reshape #[1, c * h, 1, curW], inputRefs := #[base], outTy := { shape := #[1, c * h, 1, curW], dtype := .fp16 } },
        { suffix := "hdup", op := .concat 2, inputRefs := Array.replicate sh (base + 1), outTy := { shape := #[1, c * h, sh, curW], dtype := .fp16 } },
        { suffix := "", op := .reshape #[1, c, sh * h, curW], inputRefs := #[base + 2], outTy := { shape := #[1, c, sh * h, curW], dtype := .fp16 } }
      ]
      evalNodes sem env (List.ofFn (n := 3) fun k : Fin 3 =>
        let st := hSteps[k.val]'(by simp [hSteps])
        { name := st.nodeName "op", op := st.op, inputs := st.inputRefs, outputs := #[(base + k.val + 1, st.outTy)] }) = some envF ∧
      envF (base + 3) = some y ∧
      y.shape = [1, c, sh * h, curW] ∧
      ∀ ch yo xo, ch < c → yo < sh * h → xo < curW →
        tensorAtCoords? y [0, ch, yo, xo] = tensorAtCoords? tIn [0, ch, yo / sh, xo] := by
  have hshPos : sh > 0 := by omega
  obtain ⟨u1, hu1Ev, hu1Sh, hu1At⟩ := evalReshape_4D (Nat.mul_pos hc hh) Nat.zero_lt_one hcurW (by simp) tIn htSh
  have hu1Pos : ∀ d ∈ u1.shape, d > 0 := by
    rw [hu1Sh]; intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · omega
    · exact Nat.mul_pos hc hh
    · omega
    · omega
  obtain ⟨u2, hu2Ev, hu2Sh, hu2At⟩ := evalConcat_replicate 2 sh u1 hshPos (by rw [hu1Sh]; simp) hu1Pos
  have hu2Sh4 : u2.shape = [1, c * h, sh, curW] := by simp [hu2Sh, hu1Sh]
  obtain ⟨y, hyEv, hySh, hyAt⟩ := evalReshape_4D hc (Nat.mul_pos hshPos hh) hcurW (by ac_rfl) u2 hu2Sh4
  have hEv1 : sem.evalOp (.reshape #[1, c * h, 1, curW]) [tIn] [{ shape := #[1, c * h, 1, curW], dtype := .fp16 }] = some [u1] := by rw [hlaw.reshape_law _ _ _ _ rfl, hu1Ev]; rfl
  have hEv2 : sem.evalOp (.concat 2) (List.replicate sh u1) [{ shape := #[1, c * h, sh, curW], dtype := .fp16 }] = some [u2] := by rw [hlaw.concat_law _ _ _ _ rfl, hu2Ev]; rfl
  have hEv3 : sem.evalOp (.reshape #[1, c, sh * h, curW]) [u2] [{ shape := #[1, c, sh * h, curW], dtype := .fp16 }] = some [y] := by rw [hlaw.reshape_law _ _ _ _ rfl, hyEv]; rfl
  have hLook2 : lookupAll (Env.set env (base + 1) u1) (Array.replicate sh (base + 1)).toList = some (List.replicate sh u1) := by
    rw [Array.toList_replicate]; exact lookupAll_replicate _ (base + 1) u1 (by simp [Env.set]) sh
  refine ⟨y, Env.set (Env.set (Env.set env (base + 1) u1) (base + 2) u2) (base + 3) y, ?_, by simp [Env.set], hySh, ?_⟩
  · simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, Nat.add_zero]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnvB]) hEv1 hu1Sh]
    rw [evalNodes_cons_step rfl hLook2 hEv2 hu2Sh4]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hEv3 hySh]
    rfl
  · intro ch yo xo hch hyo hxo
    let yIn := yo / sh; let byIdx := yo % sh
    have hyInLt : yIn < h := Nat.div_lt_of_lt_mul hyo
    have hbyLt : byIdx < sh := Nat.mod_lt _ hshPos
    have hyoEq : yIn * sh + byIdx = yo := by rw [Nat.mul_comm]; exact Nat.div_add_mod yo sh
    have hchHLt : ch * h + yIn < c * h := by
      have : (ch + 1) * h ≤ c * h := Nat.mul_le_mul_right h (Nat.succ_le_of_lt hch)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    rw [hyAt ch yo xo (ch * h + yIn) byIdx xo hch hyo hxo hchHLt hbyLt hxo
      (by congr 1; congr 1; rw [← hyoEq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm h sh, Nat.add_assoc])]
    have hvc2 : ValidCoords u2.shape [0, ch * h + yIn, byIdx, xo] := hu2Sh4 ▸ validCoords_4D hchHLt hbyLt hxo
    have hcat := hu2At [0, ch * h + yIn, byIdx, xo] hvc2
    have hInEq : ((List.range u1.shape.length).map fun i =>
        if i == 2 then [0, ch * h + yIn, byIdx, xo].getD i 0 % u1.shape[2]'(by rw [hu1Sh]; simp)
        else [0, ch * h + yIn, byIdx, xo].getD i 0) = [0, ch * h + yIn, 0, xo] := by
      have hlen1 : u1.shape.length = 4 := by rw [hu1Sh]; rfl
      have hu12 : ∀ hp : 2 < u1.shape.length, u1.shape[2]'hp = 1 := by
        have h : ∀ (l : List Nat) (hl : l = [1, c * h, 1, curW]) (hp : 2 < l.length), l[2]'hp = 1 := by
          rintro _ rfl _; rfl
        exact h u1.shape hu1Sh
      simp only [hu12, Nat.mod_one]; rw [hlen1]; rfl
    rw [hcat, hInEq]
    exact hu1At (ch * h + yIn) 0 xo ch yIn xo hchHLt Nat.zero_lt_one hxo hch hyInLt hxo (by simp)

private theorem lowerNearestResizeSteps_untiled_sound {c h w sh sw : Nat} {cm : ResizeCoordMode}
    (hc : c > 0) (hh : h > 0) (hw : w > 0) (hsh : sh ≥ 1) (hsw : sw ≥ 1)
    (hhLe : h ≤ 128) (hswWLe : sw * w ≤ 128) :
    let plan : ResizePlan := { mode := .nearest, coordMode := cm, c := c, h := h, w := w, sh := sh, sw := sw, outShape := #[1, c, h * sh, w * sw], isElided := sh == 1 && sw == 1 }
    ∃ steps, lowerNearestResizeSteps .fp16 plan = .ok steps ∧
      Wave5StepsScoped steps ∧
      ∀ (sem : OpSemantics CoreOp UInt16), CoreViewLawful sem →
        ∀ (target : Target) (x : TensorVal UInt16) (env : Env UInt16),
          x.shape = [1, c, h, w] → env 0 = some x →
          ∃ y, evalGraphOutputs sem (mkWave5CoreGraph target { shape := #[1, c, h, w], dtype := .fp16 } steps) env = some [y] ∧
            y.shape = [1, c, h * sh, w * sw] ∧
            ∀ ch yo xo, ch < c → yo < h * sh → xo < w * sw →
              tensorAtCoords? y [0, ch, yo, xo] = tensorAtCoords? x [0, ch, yo / sh, xo / sw] := by
  dsimp only
  by_cases hel : (sh == 1 && sw == 1) = true
  · have hsh1 : sh = 1 := by simp only [Bool.and_eq_true, beq_iff_eq] at hel; exact hel.1
    have hsw1 : sw = 1 := by simp only [Bool.and_eq_true, beq_iff_eq] at hel; exact hel.2
    refine ⟨#[], by simp [lowerNearestResizeSteps, hel, pure, Except.pure], (fun _ hk => by cases hk), ?_⟩
    intro sem _ target x env hxSh hEnv0
    refine ⟨x, by simp [evalGraphOutputs, evalGraph, mkWave5CoreGraph, inputShapesMatch, hEnv0, hxSh, evalNodes, lookupAll],
      by rw [hxSh, hsh1, hsw1]; simp, fun ch yo xo _ _ _ => by simp [hsh1, hsw1]⟩
  · have hU : (decide (h ≤ 128) && decide (sw * w ≤ 128)) = true := by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hhLe, hswWLe⟩
    by_cases hswGt : sw > 1
    · by_cases hshGt : sh > 1
      · -- Both W (5 steps) and H (3 steps) = 8 steps
        let wSteps : Array TypedCoreStep := #[
          { suffix := joinSuffix "w" "tr1", op := .transpose #[0, 1, 3, 2], inputRefs := #[0], outTy := { shape := #[1, c, w, h], dtype := .fp16 } },
          { suffix := joinSuffix "w" "rs1", op := .reshape #[1, c * w, 1, h], inputRefs := #[1], outTy := { shape := #[1, c * w, 1, h], dtype := .fp16 } },
          { suffix := joinSuffix "w" "cat", op := .concat 2, inputRefs := Array.replicate sw 2, outTy := { shape := #[1, c * w, sw, h], dtype := .fp16 } },
          { suffix := joinSuffix "w" "rs2", op := .reshape #[1, c, sw * w, h], inputRefs := #[3], outTy := { shape := #[1, c, sw * w, h], dtype := .fp16 } },
          { suffix := joinSuffix "w" "tr2", op := .transpose #[0, 1, 3, 2], inputRefs := #[4], outTy := { shape := #[1, c, h, sw * w], dtype := .fp16 } }
        ]
        let hSteps : Array TypedCoreStep := #[
          { suffix := "hrs1", op := .reshape #[1, c * h, 1, sw * w], inputRefs := #[5], outTy := { shape := #[1, c * h, 1, sw * w], dtype := .fp16 } },
          { suffix := "hdup", op := .concat 2, inputRefs := Array.replicate sh 6, outTy := { shape := #[1, c * h, sh, sw * w], dtype := .fp16 } },
          { suffix := "", op := .reshape #[1, c, sh * h, sw * w], inputRefs := #[7], outTy := { shape := #[1, c, sh * h, sw * w], dtype := .fp16 } }
        ]
        let steps := wSteps ++ hSteps
        have hEq : lowerNearestResizeSteps .fp16
            { mode := .nearest, coordMode := cm, c := c, h := h, w := w, sh := sh, sw := sw, outShape := #[1, c, h * sh, w * sw], isElided := sh == 1 && sw == 1 } = .ok steps := by
          unfold lowerNearestResizeSteps
          dsimp only [bind, Except.bind, pure, Except.pure]
          simp only [hel, Bool.false_eq_true, hswGt, hshGt, hU, ↓reduceIte, Except.ok.injEq]
          apply Array.ext_iff.mpr
          simp [steps, wSteps, hSteps]
        have hScoped : Wave5StepsScoped steps := by
          intro k hk r hr
          rcases k with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | k)))))))
          · simp [steps, wSteps, hSteps] at hr; omega
          · simp [steps, wSteps, hSteps] at hr; omega
          · simp [steps, wSteps, hSteps] at hr; omega
          · simp [steps, wSteps, hSteps] at hr; omega
          · simp [steps, wSteps, hSteps] at hr; omega
          · simp [steps, wSteps, hSteps] at hr; omega
          · simp [steps, wSteps, hSteps] at hr; omega
          · simp [steps, wSteps, hSteps] at hr; omega
          · simp [steps, wSteps, hSteps] at hk; omega
        refine ⟨steps, hEq, hScoped, fun sem hlaw target x env hxSh hEnv0 => ?_⟩
        obtain ⟨t5, env5, hEvW, hEnv5, ht5Sh, ht5At⟩ := nearest_wUpsample_5step hlaw hc hh hw hswGt env x hxSh hEnv0
        obtain ⟨y, env8, hEvH, hEnv8, hySh, hyAt⟩ := nearest_hUpsample_3step hlaw hc hh (Nat.mul_pos (by omega) hw) hshGt env5 t5 ht5Sh hEnv5
        have hNodesSplit : (mkWave5CoreGraph target { shape := #[1, c, h, w], dtype := .fp16 } steps).nodes.toList =
            (List.ofFn (n := 5) fun k : Fin 5 => let st := wSteps[k.val]'(by simp [wSteps]); { name := st.nodeName "op", op := st.op, inputs := st.inputRefs, outputs := #[(k.val + 1, st.outTy)] }) ++
            (List.ofFn (n := 3) fun k : Fin 3 => let st := hSteps[k.val]'(by simp [hSteps]); { name := st.nodeName "op", op := st.op, inputs := st.inputRefs, outputs := #[(5 + k.val + 1, st.outTy)] }) := by
          refine List.ext_getElem (by simp [mkWave5CoreGraph, steps, wSteps, hSteps]) fun i hi1 _ => ?_
          rcases i with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | i)))))))
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · simp [mkWave5CoreGraph, steps, wSteps, hSteps] at hi1; omega
        have hGraph : evalGraphOutputs sem (mkWave5CoreGraph target { shape := #[1, c, h, w], dtype := .fp16 } steps) env = some [y] := by
          simp only [evalGraphOutputs, evalGraph]
          have hInM : inputShapesMatch env (mkWave5CoreGraph target { shape := #[1, c, h, w], dtype := .fp16 } steps).inputs.toList = true := by
            simp [mkWave5CoreGraph, inputShapesMatch, hEnv0, hxSh]
          simp only [hInM, ↓reduceIte]
          rw [hNodesSplit, evalNodes_append, hEvW]
          dsimp only
          rw [hEvH]
          simp [mkWave5CoreGraph, steps, wSteps, hSteps, lookupAll, hEnv8]
        refine ⟨y, hGraph, by rw [hySh, Nat.mul_comm sh h, Nat.mul_comm sw w], fun ch yo xo hch hyo hxo => ?_⟩
        rw [hyAt ch yo xo hch (Nat.mul_comm h sh ▸ hyo) (Nat.mul_comm w sw ▸ hxo)]
        exact ht5At ch (yo / sh) xo hch (Nat.div_lt_of_lt_mul (Nat.mul_comm h sh ▸ hyo)) (Nat.mul_comm w sw ▸ hxo)
      · -- W only (5 steps), sh = 1
        have hsh1 : sh = 1 := by omega
        let wSteps : Array TypedCoreStep := #[
          { suffix := joinSuffix "w" "tr1", op := .transpose #[0, 1, 3, 2], inputRefs := #[0], outTy := { shape := #[1, c, w, h], dtype := .fp16 } },
          { suffix := joinSuffix "w" "rs1", op := .reshape #[1, c * w, 1, h], inputRefs := #[1], outTy := { shape := #[1, c * w, 1, h], dtype := .fp16 } },
          { suffix := joinSuffix "w" "cat", op := .concat 2, inputRefs := Array.replicate sw 2, outTy := { shape := #[1, c * w, sw, h], dtype := .fp16 } },
          { suffix := joinSuffix "w" "rs2", op := .reshape #[1, c, sw * w, h], inputRefs := #[3], outTy := { shape := #[1, c, sw * w, h], dtype := .fp16 } },
          { suffix := joinSuffix "w" "tr2", op := .transpose #[0, 1, 3, 2], inputRefs := #[4], outTy := { shape := #[1, c, h, sw * w], dtype := .fp16 } }
        ]
        have hEq : lowerNearestResizeSteps .fp16
            { mode := .nearest, coordMode := cm, c := c, h := h, w := w, sh := sh, sw := sw, outShape := #[1, c, h * sh, w * sw], isElided := sh == 1 && sw == 1 } = .ok wSteps := by
          unfold lowerNearestResizeSteps
          dsimp only [bind, Except.bind, pure, Except.pure]
          simp only [hel, Bool.false_eq_true, hswGt, hshGt, hU, ↓reduceIte, Except.ok.injEq]
          apply Array.ext_iff.mpr
          simp [wSteps]
        have hScoped : Wave5StepsScoped wSteps := by
          intro k hk r hr
          rcases k with _ | (_ | (_ | (_ | (_ | k))))
          · simp [wSteps] at hr; omega
          · simp [wSteps] at hr; omega
          · simp [wSteps] at hr; omega
          · simp [wSteps] at hr; omega
          · simp [wSteps] at hr; omega
          · simp [wSteps] at hk; omega
        refine ⟨wSteps, hEq, hScoped, fun sem hlaw target x env hxSh hEnv0 => ?_⟩
        obtain ⟨t5, env5, hEvW, hEnv5, ht5Sh, ht5At⟩ := nearest_wUpsample_5step hlaw hc hh hw hswGt env x hxSh hEnv0
        have hGraph : evalGraphOutputs sem (mkWave5CoreGraph target { shape := #[1, c, h, w], dtype := .fp16 } wSteps) env = some [t5] := by
          have hInM : inputShapesMatch env (mkWave5CoreGraph target { shape := #[1, c, h, w], dtype := .fp16 } wSteps).inputs.toList = true := by
            simp [mkWave5CoreGraph, inputShapesMatch, hEnv0, hxSh]
          unfold evalGraphOutputs evalGraph
          simp only [hInM, ↓reduceIte]
          have hNEq : (mkWave5CoreGraph target { shape := #[1, c, h, w], dtype := .fp16 } wSteps).nodes.toList =
              (List.ofFn (n := 5) fun k : Fin 5 => let st := wSteps[k.val]'(by simp [wSteps]); { name := st.nodeName "op", op := st.op, inputs := st.inputRefs, outputs := #[(k.val + 1, st.outTy)] }) := rfl
          rw [hNEq, hEvW]
          simp [mkWave5CoreGraph, wSteps, lookupAll, hEnv5]
        refine ⟨t5, hGraph, by rw [ht5Sh, hsh1, Nat.mul_one, Nat.mul_comm sw w], fun ch yo xo hch hyo hxo => ?_⟩
        rw [hsh1, Nat.mul_one] at hyo; rw [hsh1, Nat.div_one]
        exact ht5At ch yo xo hch hyo (Nat.mul_comm w sw ▸ hxo)
    · -- H only (3 steps), sw = 1, sh > 1
      have hsw1 : sw = 1 := by omega
      have hshGt : sh > 1 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hel; omega
      let hSteps : Array TypedCoreStep := #[
        { suffix := "hrs1", op := .reshape #[1, c * h, 1, w], inputRefs := #[0], outTy := { shape := #[1, c * h, 1, w], dtype := .fp16 } },
        { suffix := "hdup", op := .concat 2, inputRefs := Array.replicate sh 1, outTy := { shape := #[1, c * h, sh, w], dtype := .fp16 } },
        { suffix := "", op := .reshape #[1, c, sh * h, w], inputRefs := #[2], outTy := { shape := #[1, c, sh * h, w], dtype := .fp16 } }
      ]
      have hEq : lowerNearestResizeSteps .fp16
          { mode := .nearest, coordMode := cm, c := c, h := h, w := w, sh := sh, sw := sw, outShape := #[1, c, h * sh, w * sw], isElided := sh == 1 && sw == 1 } = .ok hSteps := by
        unfold lowerNearestResizeSteps
        dsimp only [bind, Except.bind, pure, Except.pure]
        simp only [hel, Bool.false_eq_true, hswGt, hshGt, ↓reduceIte, Except.ok.injEq]
        apply Array.ext_iff.mpr
        simp [hSteps]
      have hScoped : Wave5StepsScoped hSteps := by
        intro k hk r hr
        rcases k with _ | (_ | (_ | k))
        · simp [hSteps] at hr; omega
        · simp [hSteps] at hr; omega
        · simp [hSteps] at hr; omega
        · simp [hSteps] at hk; omega
      refine ⟨hSteps, hEq, hScoped, fun sem hlaw target x env hxSh hEnv0 => ?_⟩
      obtain ⟨y, env3, hEvH, hEnv3, hySh, hyAt⟩ := nearest_hUpsample_3step hlaw hc hh hw hshGt env x hxSh hEnv0
      have hGraph : evalGraphOutputs sem (mkWave5CoreGraph target { shape := #[1, c, h, w], dtype := .fp16 } hSteps) env = some [y] := by
        have hInM : inputShapesMatch env (mkWave5CoreGraph target { shape := #[1, c, h, w], dtype := .fp16 } hSteps).inputs.toList = true := by
          simp [mkWave5CoreGraph, inputShapesMatch, hEnv0, hxSh]
        unfold evalGraphOutputs evalGraph
        simp only [hInM, ↓reduceIte]
        have hNEq : (mkWave5CoreGraph target { shape := #[1, c, h, w], dtype := .fp16 } hSteps).nodes.toList =
            (List.ofFn (n := 3) fun k : Fin 3 => let st := hSteps[k.val]'(by simp [hSteps]); { name := st.nodeName "op", op := st.op, inputs := st.inputRefs, outputs := #[(0 + k.val + 1, st.outTy)] }) := by
          simp [mkWave5CoreGraph, hSteps, List.ofFn_succ, List.ofFn_zero]
        rw [hNEq, hEvH]
        simp [mkWave5CoreGraph, hSteps, lookupAll, hEnv3]
      refine ⟨y, hGraph, by rw [hySh, hsw1, Nat.mul_one, Nat.mul_comm sh h], fun ch yo xo hch hyo hxo => ?_⟩
      rw [hsw1, Nat.mul_one] at hxo; rw [hsw1, Nat.div_one]
      exact hyAt ch yo xo hch (Nat.mul_comm h sh ▸ hyo) hxo

private theorem resizeAfterScales_ok {opName : String} {c h w sh sw : Nat}
    {mode : ResizeMode} {cm : ResizeCoordMode} {plan : ResizePlan}
    (hshGe : sh ≥ 1) (hswGe : sw ≥ 1)
    (hA : ((do
      if sh * h > 65535 || sw * w > 65535 then
        throw s!"{opName} output spatial dims ({sh * h}x{sw * w}) exceed maximum 65535"
      let isElided := sh == 1 && sw == 1
      if !isElided && mode == ResizeMode.linear then
        if !((sh == 2 && sw == 2) || (sh == 2 && sw == 1) || (sh == 1 && sw == 2)) then
          throw s!"{opName} mode='linear' only supports 2x spatial upsampling (scales (2,2), (2,1), or (1,2)), got ({sh},{sw})"
      pure ({
        mode := mode, coordMode := cm, c := c, h := h, w := w, sh := sh, sw := sw,
        outShape := #[1, c, h * sh, w * sw], isElided := isElided
      } : ResizePlan)) : Except String ResizePlan) = .ok plan) :
    ∃ sh' sw', sh' ≥ 1 ∧ sw' ≥ 1 ∧ h * sh' ≤ 65535 ∧ w * sw' ≤ 65535 ∧
      (mode = .linear → (sh' == 1 && sw' == 1) = false →
        (sh' = 2 ∧ sw' = 2) ∨ (sh' = 2 ∧ sw' = 1) ∨ (sh' = 1 ∧ sw' = 2)) ∧
      plan = { mode := mode, coordMode := cm, c := c, h := h, w := w, sh := sh', sw := sw',
               outShape := #[1, c, h * sh', w * sw'], isElided := sh' == 1 && sw' == 1 } := by
  by_cases hmax : (decide (sh * h > 65535) || decide (sw * w > 65535)) = true
  · simp only [hmax, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hA; cases hA
  · simp only [hmax, Bool.false_eq_true, ↓reduceIte] at hA
    have hLe65535 : h * sh ≤ 65535 ∧ w * sw ≤ 65535 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hmax
      rw [Nat.mul_comm sh h, Nat.mul_comm sw w] at hmax; omega
    by_cases hlinBad : (!(sh == 1 && sw == 1) && mode == ResizeMode.linear) = true
    · simp only [hlinBad, ↓reduceIte] at hA
      by_cases h2x : (!((sh == 2 && sw == 2) || (sh == 2 && sw == 1) || (sh == 1 && sw == 2))) = true
      · simp only [h2x, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hA; cases hA
      · simp only [h2x, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hA
        refine ⟨sh, sw, hshGe, hswGe, hLe65535.1, hLe65535.2, ?_, hA.symm⟩
        intro _ _
        simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h2x
        by_cases h1 : sh = 2 ∧ sw = 2
        · exact Or.inl h1
        · by_cases h2 : sh = 2 ∧ sw = 1
          · exact Or.inr (Or.inl h2)
          · by_cases h3 : sh = 1 ∧ sw = 2
            · exact Or.inr (Or.inr h3)
            · exfalso; apply h2x
              exact ⟨⟨by by_cases h : sh = 2; exact Or.inr (fun h' => h1 ⟨h, h'⟩); exact Or.inl h,
                      by by_cases h : sh = 2; exact Or.inr (fun h' => h2 ⟨h, h'⟩); exact Or.inl h⟩,
                     by by_cases h : sh = 1; exact Or.inr (fun h' => h3 ⟨h, h'⟩); exact Or.inl h⟩
    · simp only [hlinBad, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hA
      refine ⟨sh, sw, hshGe, hswGe, hLe65535.1, hLe65535.2, ?_, hA.symm⟩
      intro hlm hel
      exfalso; apply hlinBad; simp [hlm, hel]; rfl

private theorem resizeAfterCoord_ok {isUpsample : Bool} {c h w : Nat} {attrs : Array OnnxAttribute}
    {scales? : Option (Array Float)} {sizes? : Option (Array Int)}
    {mode : ResizeMode} {cm : ResizeCoordMode} {modeStr : String} {plan : ResizePlan}
    (_hc : c > 0) (_hh : h > 0) (_hw : w > 0)
    (hTail : ((do
      let opName := if isUpsample then "Upsample" else "Resize"
      let (sh, sw) ←
        if isUpsample then
          let some scVals := scales? <|> attrFloatsWave5? attrs "scales"
            | throw "Upsample missing scales"
          if scVals.size != 4 then throw s!"Upsample scales length {scVals.size} != 4"
          let sn ← parseIntScaleWave5 opName scVals[0]! "N"
          let sc ← parseIntScaleWave5 opName scVals[1]! "C"
          let sh1 ← parseIntScaleWave5 opName scVals[2]! "H"
          let sw1 ← parseIntScaleWave5 opName scVals[3]! "W"
          if sn != 1 || sc != 1 then
            throw s!"Upsample only supports spatial (H,W) scaling (got N={sn}, C={sc})"
          pure (sh1, sw1)
        else
          match scales?, sizes? with
          | some _, some _ =>
            throw "Resize cannot specify both 'scales' (input 2) and 'sizes' (input 3)"
          | none, some szs =>
            if szs.size != 4 then throw s!"Resize sizes length {szs.size} != 4"
            if szs[0]! != 1 || szs[1]! != (c : Int) || szs[2]! <= 0 || szs[3]! <= 0 then
              throw s!"Resize sizes {szs.toList} incompatible with input [1,{c},{h},{w}]"
            let oh := szs[2]!.toNat; let ow := szs[3]!.toNat
            if oh % h != 0 || ow % w != 0 then
              throw s!"Resize {modeStr} sizes ({oh}x{ow}) must be integer multiples of input ({h}x{w})"
            pure (oh / h, ow / w)
          | some scVals, none =>
            if scVals.size != 4 then throw s!"Resize scales length {scVals.size} != 4"
            let sn ← parseIntScaleWave5 opName scVals[0]! "N"
            let sc ← parseIntScaleWave5 opName scVals[1]! "C"
            let sh1 ← parseIntScaleWave5 opName scVals[2]! "H"
            let sw1 ← parseIntScaleWave5 opName scVals[3]! "W"
            if sn != 1 || sc != 1 then
              throw s!"Resize only supports spatial (H,W) scaling (got N={sn}, C={sc})"
            pure (sh1, sw1)
          | none, none =>
            throw "Resize requires either constant 'scales' (input 2) or 'sizes' (input 3)"
      if sh * h > 65535 || sw * w > 65535 then
        throw s!"{opName} output spatial dims ({sh * h}x{sw * w}) exceed maximum 65535"
      let isElided := sh == 1 && sw == 1
      if !isElided && mode == ResizeMode.linear then
        if !((sh == 2 && sw == 2) || (sh == 2 && sw == 1) || (sh == 1 && sw == 2)) then
          throw s!"{opName} mode='linear' only supports 2x spatial upsampling (scales (2,2), (2,1), or (1,2)), got ({sh},{sw})"
      pure ({
        mode := mode, coordMode := cm, c := c, h := h, w := w, sh := sh, sw := sw,
        outShape := #[1, c, h * sh, w * sw], isElided := isElided
      } : ResizePlan)) : Except String ResizePlan) = .ok plan) :
    ∃ sh sw, sh ≥ 1 ∧ sw ≥ 1 ∧ h * sh ≤ 65535 ∧ w * sw ≤ 65535 ∧
      (mode = .linear → (sh == 1 && sw == 1) = false →
        (sh = 2 ∧ sw = 2) ∨ (sh = 2 ∧ sw = 1) ∨ (sh = 1 ∧ sw = 2)) ∧
      plan = { mode := mode, coordMode := cm, c := c, h := h, w := w, sh := sh, sw := sw,
               outShape := #[1, c, h * sh, w * sw], isElided := sh == 1 && sw == 1 } := by
  cases isUpsample with
  | true =>
    simp only [↓reduceIte] at hTail
    cases hscOpt : (scales? <|> attrFloatsWave5? attrs "scales") with
    | none => rw [hscOpt] at hTail; simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hTail
    | some scVals =>
      rw [hscOpt] at hTail; dsimp only at hTail
      by_cases h4 : (scVals.size != 4) = true
      · simp only [h4, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hTail; cases hTail
      · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hTail
        obtain ⟨sn, _, hTail⟩ := bind_except_ok hTail
        obtain ⟨sc, _, hTail⟩ := bind_except_ok hTail
        obtain ⟨sh1, hsh1, hTail⟩ := bind_except_ok hTail
        obtain ⟨sw1, hsw1, hTail⟩ := bind_except_ok hTail
        by_cases hnc : (sn != 1 || sc != 1) = true
        · simp only [hnc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hTail; cases hTail
        · simp only [hnc, Bool.false_eq_true, ↓reduceIte] at hTail
          obtain ⟨⟨sh, sw⟩, heq, hTail⟩ := bind_except_ok hTail
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          exact resizeAfterScales_ok (parseIntScaleWave5_pos hsh1) (parseIntScaleWave5_pos hsw1) hTail
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hTail
    cases scales? with
    | some scVals =>
      cases sizes? with
      | some _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hTail
      | none =>
        by_cases h4 : (scVals.size != 4) = true
        · simp only [h4, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hTail; cases hTail
        · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hTail
          obtain ⟨sn, _, hTail⟩ := bind_except_ok hTail
          obtain ⟨sc, _, hTail⟩ := bind_except_ok hTail
          obtain ⟨sh1, hsh1, hTail⟩ := bind_except_ok hTail
          obtain ⟨sw1, hsw1, hTail⟩ := bind_except_ok hTail
          by_cases hnc : (sn != 1 || sc != 1) = true
          · simp only [hnc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hTail; cases hTail
          · simp only [hnc, Bool.false_eq_true, ↓reduceIte] at hTail
            obtain ⟨⟨sh, sw⟩, heq, hTail⟩ := bind_except_ok hTail
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩
            exact resizeAfterScales_ok (parseIntScaleWave5_pos hsh1) (parseIntScaleWave5_pos hsw1) hTail
    | none =>
      cases sizes? with
      | none => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hTail
      | some szs =>
        by_cases h4 : (szs.size != 4) = true
        · simp only [h4, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hTail; cases hTail
        · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hTail
          by_cases hinc : (szs[0]! != 1 || szs[1]! != (c : Int) || decide (szs[2]! ≤ 0) || decide (szs[3]! ≤ 0)) = true
          · simp only [hinc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hTail; cases hTail
          · simp only [hinc, Bool.false_eq_true, ↓reduceIte] at hTail
            by_cases hmod : (szs[2]!.toNat % h != 0 || szs[3]!.toNat % w != 0) = true
            · simp only [hmod, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hTail; cases hTail
            · simp only [hmod, Bool.false_eq_true, ↓reduceIte] at hTail
              obtain ⟨⟨sh, sw⟩, heq, hTail⟩ := bind_except_ok hTail
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at heq
              rcases heq with ⟨rfl, rfl⟩
              simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, Classical.not_not] at hinc hmod
              have hohPos : szs[2]!.toNat > 0 := by omega
              have howPos : szs[3]!.toNat > 0 := by omega
              have hshGe : szs[2]!.toNat / h ≥ 1 := by
                cases hq : szs[2]!.toNat / h with
                | zero =>
                  have hdm := Nat.div_add_mod szs[2]!.toNat h
                  rw [hq, Nat.mul_zero, hmod.1] at hdm; omega
                | succ _ => omega
              have hswGe : szs[3]!.toNat / w ≥ 1 := by
                cases hq : szs[3]!.toNat / w with
                | zero =>
                  have hdm := Nat.div_add_mod szs[3]!.toNat w
                  rw [hq, Nat.mul_zero, hmod.2] at hdm; omega
                | succ _ => omega
              exact resizeAfterScales_ok hshGe hswGe hTail

private theorem resizeAfterMode_ok {isUpsample : Bool} {c h w : Nat} {attrs : Array OnnxAttribute}
    {hasRoi : Bool} {scales? : Option (Array Float)} {sizes? : Option (Array Int)}
    {mode : ResizeMode} {modeStr : String} {plan : ResizePlan}
    (hc : c > 0) (hh : h > 0) (hw : w > 0)
    (hTail : ((do
      let opName := if isUpsample then "Upsample" else "Resize"
      let coordMode ←
        if !isUpsample then
          if hasRoi then
            throw "Resize non-empty roi input is not supported"
          if let some axAttr := attrIntsWave5? attrs "axes" then
            if !axAttr.isEmpty then
              throw s!"Resize non-empty axes attribute {axAttr.toList} is not supported"
          if attrIntWave5 attrs "exclude_outside" 0 != 0 then
            throw "Resize exclude_outside != 0 is not supported"
          if attrIntWave5 attrs "antialias" 0 != 0 then
            throw "Resize antialias != 0 is not supported"
          let policy := asciiToLower (← attrStringCheckedWave2 attrs "keep_aspect_ratio_policy" "")
          if !policy.isEmpty && policy != "stretch" then
            throw s!"Resize keep_aspect_ratio_policy '{policy}' is not supported (only 'stretch' is supported)"
          let cmStr := asciiToLower (← attrStringCheckedWave2 attrs "coordinate_transformation_mode" "half_pixel")
          match mode with
          | .nearest =>
            let nearMode := asciiToLower (← attrStringCheckedWave2 attrs "nearest_mode" "round_prefer_floor")
            match cmStr with
            | "half_pixel" =>
              if nearMode == "round_prefer_floor" || nearMode == "round_prefer_ceil" then pure ResizeCoordMode.halfPixel
              else throw s!"Resize coordinate_transformation_mode='{cmStr}' with nearest_mode='{nearMode}' is not supported (only half_pixel/pytorch_half_pixel + round_prefer_floor/round_prefer_ceil or asymmetric + floor match exact integer pixel duplication)"
            | "pytorch_half_pixel" =>
              if nearMode == "round_prefer_floor" || nearMode == "round_prefer_ceil" then pure ResizeCoordMode.pytorchHalfPixel
              else throw s!"Resize coordinate_transformation_mode='{cmStr}' with nearest_mode='{nearMode}' is not supported (only half_pixel/pytorch_half_pixel + round_prefer_floor/round_prefer_ceil or asymmetric + floor match exact integer pixel duplication)"
            | "asymmetric" =>
              if nearMode == "floor" then pure ResizeCoordMode.asymmetric
              else throw s!"Resize coordinate_transformation_mode='{cmStr}' with nearest_mode='{nearMode}' is not supported (only half_pixel/pytorch_half_pixel + round_prefer_floor/round_prefer_ceil or asymmetric + floor match exact integer pixel duplication)"
            | _ =>
              throw s!"Resize coordinate_transformation_mode='{cmStr}' with nearest_mode='{nearMode}' is not supported (only half_pixel/pytorch_half_pixel + round_prefer_floor/round_prefer_ceil or asymmetric + floor match exact integer pixel duplication)"
          | .linear =>
            match cmStr with
            | "half_pixel" => pure ResizeCoordMode.halfPixel
            | "pytorch_half_pixel" => pure ResizeCoordMode.pytorchHalfPixel
            | "asymmetric" => pure ResizeCoordMode.asymmetric
            | _ =>
              throw s!"Resize linear coordinate_transformation_mode='{cmStr}' is not supported (supported: 'half_pixel', 'pytorch_half_pixel', 'asymmetric')"
        else
          pure ResizeCoordMode.asymmetric
      let (sh, sw) ←
        if isUpsample then
          let some scVals := scales? <|> attrFloatsWave5? attrs "scales"
            | throw "Upsample missing scales"
          if scVals.size != 4 then throw s!"Upsample scales length {scVals.size} != 4"
          let sn ← parseIntScaleWave5 opName scVals[0]! "N"
          let sc ← parseIntScaleWave5 opName scVals[1]! "C"
          let sh1 ← parseIntScaleWave5 opName scVals[2]! "H"
          let sw1 ← parseIntScaleWave5 opName scVals[3]! "W"
          if sn != 1 || sc != 1 then
            throw s!"Upsample only supports spatial (H,W) scaling (got N={sn}, C={sc})"
          pure (sh1, sw1)
        else
          match scales?, sizes? with
          | some _, some _ =>
            throw "Resize cannot specify both 'scales' (input 2) and 'sizes' (input 3)"
          | none, some szs =>
            if szs.size != 4 then throw s!"Resize sizes length {szs.size} != 4"
            if szs[0]! != 1 || szs[1]! != (c : Int) || szs[2]! <= 0 || szs[3]! <= 0 then
              throw s!"Resize sizes {szs.toList} incompatible with input [1,{c},{h},{w}]"
            let oh := szs[2]!.toNat; let ow := szs[3]!.toNat
            if oh % h != 0 || ow % w != 0 then
              throw s!"Resize {modeStr} sizes ({oh}x{ow}) must be integer multiples of input ({h}x{w})"
            pure (oh / h, ow / w)
          | some scVals, none =>
            if scVals.size != 4 then throw s!"Resize scales length {scVals.size} != 4"
            let sn ← parseIntScaleWave5 opName scVals[0]! "N"
            let sc ← parseIntScaleWave5 opName scVals[1]! "C"
            let sh1 ← parseIntScaleWave5 opName scVals[2]! "H"
            let sw1 ← parseIntScaleWave5 opName scVals[3]! "W"
            if sn != 1 || sc != 1 then
              throw s!"Resize only supports spatial (H,W) scaling (got N={sn}, C={sc})"
            pure (sh1, sw1)
          | none, none =>
            throw "Resize requires either constant 'scales' (input 2) or 'sizes' (input 3)"
      if sh * h > 65535 || sw * w > 65535 then
        throw s!"{opName} output spatial dims ({sh * h}x{sw * w}) exceed maximum 65535"
      let isElided := sh == 1 && sw == 1
      if !isElided && mode == ResizeMode.linear then
        if !((sh == 2 && sw == 2) || (sh == 2 && sw == 1) || (sh == 1 && sw == 2)) then
          throw s!"{opName} mode='linear' only supports 2x spatial upsampling (scales (2,2), (2,1), or (1,2)), got ({sh},{sw})"
      pure ({
        mode := mode, coordMode := coordMode, c := c, h := h, w := w, sh := sh, sw := sw,
        outShape := #[1, c, h * sh, w * sw], isElided := isElided
      } : ResizePlan)) : Except String ResizePlan) = .ok plan) :
    ∃ cm sh sw, sh ≥ 1 ∧ sw ≥ 1 ∧ h * sh ≤ 65535 ∧ w * sw ≤ 65535 ∧
      (mode = .linear → (sh == 1 && sw == 1) = false →
        (sh = 2 ∧ sw = 2) ∨ (sh = 2 ∧ sw = 1) ∨ (sh = 1 ∧ sw = 2)) ∧
      plan = { mode := mode, coordMode := cm, c := c, h := h, w := w, sh := sh, sw := sw,
               outShape := #[1, c, h * sh, w * sw], isElided := sh == 1 && sw == 1 } := by
  cases isUpsample with
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hTail
    obtain ⟨cm, _, hTail⟩ := bind_except_ok hTail
    cases hscOpt : (scales? <|> attrFloatsWave5? attrs "scales") with
    | none => rw [hscOpt] at hTail; simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hTail
    | some scVals =>
      rw [hscOpt] at hTail; dsimp only at hTail
      by_cases h4 : (scVals.size != 4) = true
      · simp only [h4, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hTail; cases hTail
      · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hTail
        obtain ⟨sn, _, hTail⟩ := bind_except_ok hTail
        obtain ⟨sc, _, hTail⟩ := bind_except_ok hTail
        obtain ⟨sh1, hsh1, hTail⟩ := bind_except_ok hTail
        obtain ⟨sw1, hsw1, hTail⟩ := bind_except_ok hTail
        by_cases hnc : (sn != 1 || sc != 1) = true
        · simp only [hnc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hTail; cases hTail
        · simp only [hnc, Bool.false_eq_true, ↓reduceIte] at hTail
          obtain ⟨⟨sh, sw⟩, heq, hTail⟩ := bind_except_ok hTail
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          obtain ⟨sh', sw', h⟩ := resizeAfterScales_ok (parseIntScaleWave5_pos hsh1) (parseIntScaleWave5_pos hsw1) hTail
          exact ⟨cm, sh', sw', h⟩
  | false =>
    simp only [Bool.not_false, ↓reduceIte] at hTail
    cases hasRoi with
    | true => simp only [↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hTail; cases hTail
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hTail
      cases hax : attrIntsWave5? attrs "axes" with
      | none =>
        rw [hax] at hTail; dsimp only at hTail
        by_cases hexcl : (attrIntWave5 attrs "exclude_outside" 0 != 0) = true
        · simp only [hexcl, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hTail; cases hTail
        · simp only [hexcl, Bool.false_eq_true, ↓reduceIte] at hTail
          by_cases haa : (attrIntWave5 attrs "antialias" 0 != 0) = true
          · simp only [haa, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hTail; cases hTail
          · simp only [haa, Bool.false_eq_true, ↓reduceIte] at hTail
            obtain ⟨polRaw, _, hTail⟩ := bind_except_ok hTail
            by_cases hpol : (!(asciiToLower polRaw).isEmpty && asciiToLower polRaw != "stretch") = true
            · simp only [hpol, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hTail; cases hTail
            · simp only [hpol, Bool.false_eq_true, ↓reduceIte] at hTail
              obtain ⟨cmRaw, _, hTail⟩ := bind_except_ok hTail
              cases mode with
              | nearest =>
                obtain ⟨nearRaw, _, hTail⟩ := bind_except_ok hTail
                split at hTail
                · by_cases hnm : (asciiToLower nearRaw == "round_prefer_floor" || asciiToLower nearRaw == "round_prefer_ceil") = true
                  · simp only [hnm, ↓reduceIte] at hTail
                    obtain ⟨cm, _, hTail⟩ := bind_except_ok hTail
                    obtain ⟨sh, sw, h⟩ := resizeAfterCoord_ok (isUpsample := false) (attrs := attrs) (mode := .nearest) (cm := cm) (modeStr := modeStr) hc hh hw hTail
                    exact ⟨cm, sh, sw, h⟩
                  · simp only [hnm, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hTail; cases hTail
                · by_cases hnm : (asciiToLower nearRaw == "round_prefer_floor" || asciiToLower nearRaw == "round_prefer_ceil") = true
                  · simp only [hnm, ↓reduceIte] at hTail
                    obtain ⟨cm, _, hTail⟩ := bind_except_ok hTail
                    obtain ⟨sh, sw, h⟩ := resizeAfterCoord_ok (isUpsample := false) (attrs := attrs) (mode := .nearest) (cm := cm) (modeStr := modeStr) hc hh hw hTail
                    exact ⟨cm, sh, sw, h⟩
                  · simp only [hnm, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hTail; cases hTail
                · by_cases hnm : (asciiToLower nearRaw == "floor") = true
                  · simp only [hnm, ↓reduceIte] at hTail
                    obtain ⟨cm, _, hTail⟩ := bind_except_ok hTail
                    obtain ⟨sh, sw, h⟩ := resizeAfterCoord_ok (isUpsample := false) (attrs := attrs) (mode := .nearest) (cm := cm) (modeStr := modeStr) hc hh hw hTail
                    exact ⟨cm, sh, sw, h⟩
                  · simp only [hnm, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hTail; cases hTail
                · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hTail; cases hTail
              | linear =>
                dsimp only at hTail
                split at hTail
                · obtain ⟨cm, _, hTail⟩ := bind_except_ok hTail
                  obtain ⟨sh, sw, h⟩ := resizeAfterCoord_ok (isUpsample := false) (attrs := attrs) (mode := .linear) (cm := cm) (modeStr := modeStr) hc hh hw hTail
                  exact ⟨cm, sh, sw, h⟩
                · obtain ⟨cm, _, hTail⟩ := bind_except_ok hTail
                  obtain ⟨sh, sw, h⟩ := resizeAfterCoord_ok (isUpsample := false) (attrs := attrs) (mode := .linear) (cm := cm) (modeStr := modeStr) hc hh hw hTail
                  exact ⟨cm, sh, sw, h⟩
                · obtain ⟨cm, _, hTail⟩ := bind_except_ok hTail
                  obtain ⟨sh, sw, h⟩ := resizeAfterCoord_ok (isUpsample := false) (attrs := attrs) (mode := .linear) (cm := cm) (modeStr := modeStr) hc hh hw hTail
                  exact ⟨cm, sh, sw, h⟩
                · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hTail; cases hTail
      | some axAttr =>
        rw [hax] at hTail; dsimp only at hTail
        by_cases he : (!axAttr.isEmpty) = true
        · simp only [he, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hTail; cases hTail
        · simp only [he, Bool.false_eq_true, ↓reduceIte] at hTail
          by_cases hexcl : (attrIntWave5 attrs "exclude_outside" 0 != 0) = true
          · simp only [hexcl, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hTail; cases hTail
          · simp only [hexcl, Bool.false_eq_true, ↓reduceIte] at hTail
            by_cases haa : (attrIntWave5 attrs "antialias" 0 != 0) = true
            · simp only [haa, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hTail; cases hTail
            · simp only [haa, Bool.false_eq_true, ↓reduceIte] at hTail
              obtain ⟨polRaw, _, hTail⟩ := bind_except_ok hTail
              by_cases hpol : (!(asciiToLower polRaw).isEmpty && asciiToLower polRaw != "stretch") = true
              · simp only [hpol, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hTail; cases hTail
              · simp only [hpol, Bool.false_eq_true, ↓reduceIte] at hTail
                obtain ⟨cmRaw, _, hTail⟩ := bind_except_ok hTail
                cases mode with
                | nearest =>
                  obtain ⟨nearRaw, _, hTail⟩ := bind_except_ok hTail
                  split at hTail
                  · by_cases hnm : (asciiToLower nearRaw == "round_prefer_floor" || asciiToLower nearRaw == "round_prefer_ceil") = true
                    · simp only [hnm, ↓reduceIte] at hTail
                      obtain ⟨cm, _, hTail⟩ := bind_except_ok hTail
                      obtain ⟨sh, sw, h⟩ := resizeAfterCoord_ok (isUpsample := false) (attrs := attrs) (mode := .nearest) (cm := cm) (modeStr := modeStr) hc hh hw hTail
                      exact ⟨cm, sh, sw, h⟩
                    · simp only [hnm, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hTail; cases hTail
                  · by_cases hnm : (asciiToLower nearRaw == "round_prefer_floor" || asciiToLower nearRaw == "round_prefer_ceil") = true
                    · simp only [hnm, ↓reduceIte] at hTail
                      obtain ⟨cm, _, hTail⟩ := bind_except_ok hTail
                      obtain ⟨sh, sw, h⟩ := resizeAfterCoord_ok (isUpsample := false) (attrs := attrs) (mode := .nearest) (cm := cm) (modeStr := modeStr) hc hh hw hTail
                      exact ⟨cm, sh, sw, h⟩
                    · simp only [hnm, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hTail; cases hTail
                  · by_cases hnm : (asciiToLower nearRaw == "floor") = true
                    · simp only [hnm, ↓reduceIte] at hTail
                      obtain ⟨cm, _, hTail⟩ := bind_except_ok hTail
                      obtain ⟨sh, sw, h⟩ := resizeAfterCoord_ok (isUpsample := false) (attrs := attrs) (mode := .nearest) (cm := cm) (modeStr := modeStr) hc hh hw hTail
                      exact ⟨cm, sh, sw, h⟩
                    · simp only [hnm, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hTail; cases hTail
                  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hTail; cases hTail
                | linear =>
                  dsimp only at hTail
                  split at hTail
                  · obtain ⟨cm, _, hTail⟩ := bind_except_ok hTail
                    obtain ⟨sh, sw, h⟩ := resizeAfterCoord_ok (isUpsample := false) (attrs := attrs) (mode := .linear) (cm := cm) (modeStr := modeStr) hc hh hw hTail
                    exact ⟨cm, sh, sw, h⟩
                  · obtain ⟨cm, _, hTail⟩ := bind_except_ok hTail
                    obtain ⟨sh, sw, h⟩ := resizeAfterCoord_ok (isUpsample := false) (attrs := attrs) (mode := .linear) (cm := cm) (modeStr := modeStr) hc hh hw hTail
                    exact ⟨cm, sh, sw, h⟩
                  · obtain ⟨cm, _, hTail⟩ := bind_except_ok hTail
                    obtain ⟨sh, sw, h⟩ := resizeAfterCoord_ok (isUpsample := false) (attrs := attrs) (mode := .linear) (cm := cm) (modeStr := modeStr) hc hh hw hTail
                    exact ⟨cm, sh, sw, h⟩
                  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hTail; cases hTail

theorem wave5_resize_upsample_sound : Vane.Spec.S_wave5_resize_upsample_sound := by
  refine ⟨?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide, ?_, by decide⟩
  · intro isUpsample inShape attrs hasRoi scales? sizes? plan hPlan
    unfold planResizeOp at hPlan
    by_cases hbadSh : (inShape.size != 4 || inShape[0]! != 1) = true
    · simp only [hbadSh, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hPlan; cases hPlan
    · simp only [hbadSh, Bool.false_eq_true, ↓reduceIte] at hPlan
      have hSh4 : inShape.size = 4 ∧ inShape[0]! = 1 := by
        simp only [Bool.or_eq_true, bne_iff_ne, not_or, Classical.not_not] at hbadSh; exact hbadSh
      have hInEq : inShape = #[1, inShape[1]!, inShape[2]!, inShape[3]!] := by
        apply Array.ext (by simp [hSh4.1]); intro i hi1 _
        rcases i with _ | (_ | (_ | (_ | i)))
        · simpa [hSh4.1] using hSh4.2
        · simp [hSh4.1]
        · simp [hSh4.1]
        · simp [hSh4.1]
        · omega
      by_cases hzeroDim : (inShape[1]! == 0 || inShape[2]! == 0 || inShape[3]! == 0) = true
      · simp only [hzeroDim, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hPlan; cases hPlan
      · simp only [hzeroDim, Bool.false_eq_true, ↓reduceIte] at hPlan
        have hPos : inShape[1]! > 0 ∧ inShape[2]! > 0 ∧ inShape[3]! > 0 := by
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hzeroDim; omega
        obtain ⟨modeRaw, _, hPlan⟩ := bind_except_ok hPlan
        have hDone : ∀ (mode : ResizeMode) (cm : ResizeCoordMode) (sh sw : Nat),
            sh ≥ 1 → sw ≥ 1 → inShape[2]! * sh ≤ 65535 → inShape[3]! * sw ≤ 65535 →
            (mode = .linear → (sh == 1 && sw == 1) = false →
              (sh = 2 ∧ sw = 2) ∨ (sh = 2 ∧ sw = 1) ∨ (sh = 1 ∧ sw = 2)) →
            plan = { mode := mode, coordMode := cm, c := inShape[1]!, h := inShape[2]!, w := inShape[3]!,
                     sh := sh, sw := sw, outShape := #[1, inShape[1]!, inShape[2]! * sh, inShape[3]! * sw],
                     isElided := sh == 1 && sw == 1 } →
            inShape = #[1, plan.c, plan.h, plan.w] ∧
            plan.c > 0 ∧ plan.h > 0 ∧ plan.w > 0 ∧
            plan.sh ≥ 1 ∧ plan.sw ≥ 1 ∧
            plan.h * plan.sh ≤ 65535 ∧ plan.w * plan.sw ≤ 65535 ∧
            plan.outShape = #[1, plan.c, plan.h * plan.sh, plan.w * plan.sw] ∧
            shapeProd plan.outShape.toList = shapeProd inShape.toList * (plan.sh * plan.sw) ∧
            (plan.mode = .linear → plan.isElided = false →
              (plan.sh = 2 ∧ plan.sw = 2) ∨ (plan.sh = 2 ∧ plan.sw = 1) ∨ (plan.sh = 1 ∧ plan.sw = 2)) ∧
            (plan.mode = .nearest → plan.h ≤ 128 → plan.sw * plan.w ≤ 128 →
              ∃ steps, lowerNearestResizeSteps .fp16 plan = .ok steps ∧
                Wave5StepsScoped steps ∧
                ∀ (sem : OpSemantics CoreOp UInt16), CoreViewLawful sem →
                  ∀ (target : Target) (x : TensorVal UInt16) (env : Env UInt16),
                    x.shape = inShape.toList → env 0 = some x →
                    ∃ y, evalGraphOutputs sem (mkWave5CoreGraph target { shape := inShape, dtype := .fp16 } steps) env = some [y] ∧
                      y.shape = plan.outShape.toList ∧
                      ∀ ch yo xo, ch < plan.c → yo < plan.h * plan.sh → xo < plan.w * plan.sw →
                        tensorAtCoords? y [0, ch, yo, xo] = tensorAtCoords? x [0, ch, yo / plan.sh, xo / plan.sw]) := by
          intro mode cm sh sw hshGe hswGe hH hW hLin hPl
          subst hPl
          have hProd : shapeProd (#[1, inShape[1]!, inShape[2]! * sh, inShape[3]! * sw]).toList =
              shapeProd inShape.toList * (sh * sw) := by
            rw [hInEq]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]; ac_rfl
          refine ⟨hInEq, hPos.1, hPos.2.1, hPos.2.2, hshGe, hswGe, hH, hW, rfl, hProd, hLin, ?_⟩
          intro hNear hhLe hswWLe
          subst hNear
          have h := lowerNearestResizeSteps_untiled_sound (cm := cm) hPos.1 hPos.2.1 hPos.2.2 hshGe hswGe hhLe hswWLe
          rw [hInEq]; exact h
        split at hPlan
        · obtain ⟨mode, hmEq, hPlan⟩ := bind_except_ok hPlan
          simp only [pure, Except.pure, Except.ok.injEq] at hmEq; subst hmEq
          obtain ⟨cm, sh, sw, hshGe, hswGe, hH, hW, hLin, hPl⟩ :=
            resizeAfterMode_ok (mode := .nearest) (modeStr := asciiToLower modeRaw) hPos.1 hPos.2.1 hPos.2.2 hPlan
          exact hDone .nearest cm sh sw hshGe hswGe hH hW hLin hPl
        · obtain ⟨mode, hmEq, hPlan⟩ := bind_except_ok hPlan
          simp only [pure, Except.pure, Except.ok.injEq] at hmEq; subst hmEq
          obtain ⟨cm, sh, sw, hshGe, hswGe, hH, hW, hLin, hPl⟩ :=
            resizeAfterMode_ok (mode := .linear) (modeStr := asciiToLower modeRaw) hPos.1 hPos.2.1 hPos.2.2 hPlan
          exact hDone .linear cm sh sw hshGe hswGe hH hW hLin hPl
        · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hPlan; cases hPlan
  · -- Bilinear 2x exact dyadic partition-of-unity
    intro cm sh sw hsc byIdx bxIdx hby hbx
    rcases hsc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases cm <;> (rcases byIdx with _ | (_ | byIdx) <;> try omega) <;> (rcases bxIdx with _ | (_ | bxIdx) <;> try omega) <;> rfl
    · cases cm <;> (rcases byIdx with _ | (_ | byIdx) <;> try omega) <;> (rcases bxIdx with _ | bxIdx <;> try omega) <;> rfl
    · cases cm <;> (rcases byIdx with _ | byIdx <;> try omega) <;> (rcases bxIdx with _ | (_ | bxIdx) <;> try omega) <;> rfl
  · unfold planResizeOp attrStringCheckedWave2
    simp [asciiToLower, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Except.isOk]; rfl
  · unfold planResizeOp attrStringCheckedWave2
    simp [asciiToLower, attrIntsWave5?, attrIntWave5, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Except.isOk]; rfl

-- ============================================================================
-- 14. Explicit Per-Op Soundness Witnesses (`verifiedOpWave5Proof_<Op>`)
-- ============================================================================

theorem verifiedOpWave5Proof_Concat : VerifiedOpWave5Proof "Concat" :=
  .partition .concat rfl fun inShapes axisAttr? axis outShape hInPos hPlan =>
    let h := wave5_concat_sound.1 inShapes axisAttr? axis outShape hInPos hPlan
    ⟨h.1, h.2.1, h.2.2.2.1⟩

theorem verifiedOpWave5Proof_Constant : VerifiedOpWave5Proof "Constant" :=
  .constant rfl wave5_constant_sound.1

theorem verifiedOpWave5Proof_DepthToSpace : VerifiedOpWave5Proof "DepthToSpace" :=
  .spatialLayout .depthToSpace rfl fun inShape bs? modeStr plan hPlan =>
    let h := wave5_depth_space_sound.1 inShape bs? modeStr plan hPlan
    ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

theorem verifiedOpWave5Proof_Expand : VerifiedOpWave5Proof "Expand" :=
  .repPad .expand rfl fun inShape rawTarget plan hInPos hPlan =>
    let h := wave5_expand_sound.1 inShape rawTarget plan hInPos hPlan
    ⟨h.1, h.2.2.2.1⟩

theorem verifiedOpWave5Proof_Flatten : VerifiedOpWave5Proof "Flatten" :=
  .viewCore .flatten rfl fun inDims ax0 outShape hInPos hPlan =>
    let h := wave5_view_reshape_family_sound.2.1 inDims ax0 outShape hInPos hPlan
    ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

theorem verifiedOpWave5Proof_Pad : VerifiedOpWave5Proof "Pad" :=
  .repPad .pad rfl fun inShape modeStr rawPads rawAxes? constVal plan hPlan =>
    let h := wave5_pad_sound.1 inShape modeStr rawPads rawAxes? constVal plan hPlan
    ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
     (wave5_pad_sound.2.1 plan.c plan.h plan.w plan.pT plan.pB plan.mode plan.constValBits
       h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 (fun hr =>
         let hr' := h.2.2.2.2.2.2.2.2.2.1 hr
         ⟨hr'.1, hr'.2.1⟩)).1⟩

theorem verifiedOpWave5Proof_Reshape : VerifiedOpWave5Proof "Reshape" :=
  .viewCore .reshape rfl fun inDims raw allowZero outShape hInPos hPlan =>
    let h := wave5_view_reshape_family_sound.1 inDims raw allowZero outShape hInPos hPlan
    ⟨h.2.2.1, h.2.2.2.1⟩

theorem verifiedOpWave5Proof_Resize : VerifiedOpWave5Proof "Resize" :=
  .spatialLayout .resize rfl fun inShape attrs hasRoi scales? sizes? plan hPlan =>
    let h := wave5_resize_upsample_sound.1 false inShape attrs hasRoi scales? sizes? plan hPlan
    ⟨h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩

theorem verifiedOpWave5Proof_Slice : VerifiedOpWave5Proof "Slice" :=
  .partition .slice rfl fun inShape starts ends axes0 steps0 beg en st outShape hInPos hPlan =>
    let h := wave5_slice_sound.1 inShape starts ends axes0 steps0 beg en st outShape hInPos hPlan
    ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩

theorem verifiedOpWave5Proof_SpaceToDepth : VerifiedOpWave5Proof "SpaceToDepth" :=
  .spatialLayout .spaceToDepth rfl fun inShape bs? plan hPlan =>
    let h := wave5_depth_space_sound.2.1 inShape bs? plan hPlan
    ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩

theorem verifiedOpWave5Proof_Split : VerifiedOpWave5Proof "Split" :=
  .partition .split rfl fun inShape axisAttr numOutAttr? explicitSizes? numOutputs axis sizes outShapes hInPos hPlan =>
    let h := wave5_split_sound.1 inShape axisAttr numOutAttr? explicitSizes? numOutputs axis sizes outShapes hInPos hPlan
    ⟨h.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

theorem verifiedOpWave5Proof_Squeeze : VerifiedOpWave5Proof "Squeeze" :=
  .viewCore .squeeze rfl fun inDims rawAxes outShape hInPos hPlan =>
    let h := wave5_view_reshape_family_sound.2.2.1 inDims rawAxes outShape hInPos hPlan
    ⟨h.2.2.1, h.2.2.2.1⟩

theorem verifiedOpWave5Proof_Tile : VerifiedOpWave5Proof "Tile" :=
  .repPad .tile rfl fun inShape rawReps plan hInPos hPlan =>
    let h := wave5_tile_sound.1 inShape rawReps plan hInPos hPlan
    ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

theorem verifiedOpWave5Proof_Transpose : VerifiedOpWave5Proof "Transpose" :=
  .viewCore .transpose rfl fun inDims permAttr? perm outShape hInPos hPlan =>
    let h := wave5_transpose_sound.1 inDims permAttr? perm outShape hInPos hPlan
    ⟨h.1, h.2.2.1, h.2.2.2.2.1⟩

theorem verifiedOpWave5Proof_Unsqueeze : VerifiedOpWave5Proof "Unsqueeze" :=
  .viewCore .unsqueeze rfl fun inDims rawAxes plan hInPos hPlan =>
    let h := wave5_view_reshape_family_sound.2.2.2.1 inDims rawAxes plan hInPos hPlan
    ⟨h.2.1, h.2.2.2.1⟩

theorem verifiedOpWave5Proof_Upsample : VerifiedOpWave5Proof "Upsample" :=
  .spatialLayout .upsample rfl fun inShape attrs hasRoi scales? sizes? plan hPlan =>
    let h := wave5_resize_upsample_sound.1 true inShape attrs hasRoi scales? sizes? plan hPlan
    ⟨h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩

-- ============================================================================
-- 15. Frozen Specs 12–15: Registry Integrity & Concrete Non-Vacuity
-- ============================================================================

theorem verifiedOnnxOpsWave5_nodup : Vane.Spec.S_verifiedOnnxOpsWave5_nodup := by
  unfold S_verifiedOnnxOpsWave5_nodup; decide

theorem verifiedOnnxOpsWave5_disjoint : Vane.Spec.S_verifiedOnnxOpsWave5_disjoint := by
  unfold S_verifiedOnnxOpsWave5_disjoint; decide

theorem verifiedOnnxOpsWave5_complete : Vane.Spec.S_verifiedOnnxOpsWave5_complete := by
  constructor
  · intro opType h
    rcases h with h1 | h2 | h3 | h4 | h5
    · unfold isVerifiedConstantOp at h1
      have : opType = "Constant" := beq_iff_eq.mp h1
      subst this; decide
    · unfold parseViewCoreOp? at h2
      split at h2 <;> simp at h2
      all_goals decide
    · unfold parsePartitionOp? at h3
      split at h3 <;> simp at h3
      all_goals decide
    · unfold parseRepPadOp? at h4
      split at h4 <;> simp at h4
      all_goals decide
    · unfold parseSpatialLayoutOp? at h5
      split at h5 <;> simp at h5
      all_goals decide
  · intro opType hmem
    simp only [verifiedOnnxOpsWave5, List.toList_toArray, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, rfl, verifiedOpWave5Proof_Concat⟩
    · exact ⟨rfl, rfl, verifiedOpWave5Proof_Constant⟩
    · exact ⟨rfl, rfl, verifiedOpWave5Proof_DepthToSpace⟩
    · exact ⟨rfl, rfl, verifiedOpWave5Proof_Expand⟩
    · exact ⟨rfl, rfl, verifiedOpWave5Proof_Flatten⟩
    · exact ⟨rfl, rfl, verifiedOpWave5Proof_Pad⟩
    · exact ⟨rfl, rfl, verifiedOpWave5Proof_Reshape⟩
    · exact ⟨rfl, rfl, verifiedOpWave5Proof_Resize⟩
    · exact ⟨rfl, rfl, verifiedOpWave5Proof_Slice⟩
    · exact ⟨rfl, rfl, verifiedOpWave5Proof_SpaceToDepth⟩
    · exact ⟨rfl, rfl, verifiedOpWave5Proof_Split⟩
    · exact ⟨rfl, rfl, verifiedOpWave5Proof_Squeeze⟩
    · exact ⟨rfl, rfl, verifiedOpWave5Proof_Tile⟩
    · exact ⟨rfl, rfl, verifiedOpWave5Proof_Transpose⟩
    · exact ⟨rfl, rfl, verifiedOpWave5Proof_Unsqueeze⟩
    · exact ⟨rfl, rfl, verifiedOpWave5Proof_Upsample⟩

theorem wave5_nonvacuous : Vane.Spec.S_wave5_nonvacuous := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 2. Reshape (via planReshapeShape with -1 inference)
  · have hok : planReshapeShape #[1, 4, 2, 2] #[1, 2, -1, 4] false = .ok #[1, 2, 2, 4] := rfl
    rw [hok]
    have h := (wave5_view_reshape_family_sound.1 #[1, 4, 2, 2] #[1, 2, -1, 4] false #[1, 2, 2, 4] (by simp) hok).2.2.2.2.2.2
      coreFp16Sem coreFp16Sem_viewLawful .h17 nonvacuousWave5Tensor4x2x2 (Env.set Env.empty 0 nonvacuousWave5Tensor4x2x2) rfl (by simp [Env.set])
    obtain ⟨y, hy, _, _⟩ := h; dsimp only; rw [evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs _ _ _ hy]; rfl
  -- 3. Flatten (via planFlattenShape)
  · have hok : planFlattenShape #[1, 4, 2, 2] 1 = .ok #[1, 16] := rfl
    rw [hok]
    have h := (wave5_view_reshape_family_sound.2.1 #[1, 4, 2, 2] 1 #[1, 16] (by simp) hok).2.2.2.2.2.2.2.2
      coreFp16Sem coreFp16Sem_viewLawful .h17 nonvacuousWave5Tensor4x2x2 (Env.set Env.empty 0 nonvacuousWave5Tensor4x2x2) rfl (by simp [Env.set])
    obtain ⟨y, hy, _, _⟩ := h; dsimp only; rw [evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs _ _ _ hy]; rfl
  -- 4. Squeeze (via planSqueezeShape)
  · have hok : planSqueezeShape #[1, 1, 2, 2] #[1] = .ok #[1, 2, 2] := rfl
    rw [hok]
    have h := (wave5_view_reshape_family_sound.2.2.1 #[1, 1, 2, 2] #[1] #[1, 2, 2] (by simp) hok).2.2.2.2.2
      coreFp16Sem coreFp16Sem_viewLawful .h17 nonvacuousWave5Tensor1x2x2 (Env.set Env.empty 0 nonvacuousWave5Tensor1x2x2) rfl (by simp [Env.set])
    obtain ⟨y, hy, _, _⟩ := h; dsimp only; rw [evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs _ _ _ hy]; rfl
  -- 5. Unsqueeze (via planUnsqueezeShape)
  · have hok : planUnsqueezeShape #[1, 4] #[2, 3] = .ok (.reshape #[1, 4, 1, 1]) := rfl
    rw [hok]
    have h := (wave5_view_reshape_family_sound.2.2.2.1 #[1, 4] #[2, 3] (.reshape #[1, 4, 1, 1]) (by simp) hok).2.2.2.2 #[1, 4, 1, 1] rfl
      coreFp16Sem coreFp16Sem_viewLawful .h17 { shape := [1, 4], data := fun i => (0x3c00 + i.val).toUInt16 }
      (Env.set Env.empty 0 { shape := [1, 4], data := fun i => (0x3c00 + i.val).toUInt16 }) rfl (by simp [Env.set])
    obtain ⟨y, hy, _, _⟩ := h; dsimp only; rw [evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs _ _ _ hy]; rfl
  -- 6. Transpose (via planTransposeOp)
  · have hTr : planTransposeOp #[1, 4, 2, 2] (some #[0, 1, 3, 2]) = .ok (#[0, 1, 3, 2], #[1, 4, 2, 2]) := by
      have hv : isValidPerm #[0, 1, 3, 2] = true := by unfold isValidPerm; simp; decide
      unfold planTransposeOp; simp [parsePermEntriesAux, hv, transposeShape, bind, Except.bind, pure, Except.pure]
    rw [hTr]
    have h := (wave5_transpose_sound.1 #[1, 4, 2, 2] (some #[0, 1, 3, 2]) #[0, 1, 3, 2] #[1, 4, 2, 2] (by simp) hTr).2.2.2.2.2
      coreFp16Sem coreFp16Sem_viewLawful .h17 nonvacuousWave5Tensor4x2x2 (Env.set Env.empty 0 nonvacuousWave5Tensor4x2x2) rfl (by simp [Env.set])
    obtain ⟨y, hy, _, _⟩ := h; dsimp only; rw [evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs _ _ _ hy]; rfl
  -- 7. Concat (via planConcatOp)
  · have hCat : planConcatOp #[#[1, 1, 2, 2], #[1, 1, 2, 2]] (some 1) = .ok (1, #[1, 2, 2, 2]) := by
      unfold planConcatOp; simp [checkConcatRanksAux, checkConcatShapesAux, bind, Except.bind, pure, Except.pure]; rfl
    rw [hCat]
    have h := (wave5_concat_sound.1 #[#[1, 1, 2, 2], #[1, 1, 2, 2]] (some 1) 1 #[1, 2, 2, 2] (by simp) hCat).2.2.2.2
      coreFp16Sem coreFp16Sem_viewLawful .h17 #[nonvacuousWave5Tensor1x2x2, nonvacuousWave5Tensor1x2x2]
      (Env.set (Env.set Env.empty 0 nonvacuousWave5Tensor1x2x2) 1 nonvacuousWave5Tensor1x2x2) rfl (fun i hi => by
        rcases i with _ | (_ | i) <;> simp [Env.set, nonvacuousWave5Tensor1x2x2] at hi ⊢ <;> omega)
    obtain ⟨y, hy, _, _⟩ := h
    have hArr : Array.map (fun s => ({ shape := s, dtype := .fp16 } : TensorType)) #[#[1, 1, 2, 2], #[1, 1, 2, 2]] =
        #[{ shape := #[1, 1, 2, 2], dtype := .fp16 }, { shape := #[1, 1, 2, 2], dtype := .fp16 }] := by
      apply Array.toList_inj.mp; simp
    rw [hArr] at hy
    dsimp only; rw [evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs _ _ _ hy]; rfl
  -- 8. Split (via planSplitOp)
  · have hSp : planSplitOp #[1, 4, 2, 2] 1 none (some #[2, 2]) 2 = .ok (1, #[2, 2], #[#[1, 2, 2, 2], #[1, 2, 2, 2]]) := by
      unfold planSplitOp; simp [bind, Except.bind, pure, Except.pure, Array.setIfInBounds]; rfl
    rw [hSp]
    have h := (wave5_split_sound.1 #[1, 4, 2, 2] 1 none (some #[2, 2]) 2 1 #[2, 2] #[#[1, 2, 2, 2], #[1, 2, 2, 2]] (by simp) hSp).2.2.2.2.2.2.2.1
      coreFp16Sem coreFp16Sem_viewLawful .h17 nonvacuousWave5Tensor4x2x2 (Env.set Env.empty 0 nonvacuousWave5Tensor4x2x2) rfl (by simp [Env.set])
    obtain ⟨ys, hys, _, _, _⟩ := h; dsimp only; rw [evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs _ _ _ hys]; rfl
  -- 9. Slice (via planSliceOp)
  · have hSl : planSliceOp #[1, 4, 2, 2] #[0] #[2] #[1] #[1] = .ok (#[0, 0, 0, 0], #[1, 2, 2, 2], #[1, 1, 1, 1], #[1, 2, 2, 2]) := rfl
    rw [hSl]
    have h := (wave5_slice_sound.1 #[1, 4, 2, 2] #[0] #[2] #[1] #[1] #[0, 0, 0, 0] #[1, 2, 2, 2] #[1, 1, 1, 1] #[1, 2, 2, 2] (by simp) hSl).2.2.2.2.2.2.2.2.2
      coreFp16Sem coreFp16Sem_viewLawful .h17 nonvacuousWave5Tensor4x2x2 (Env.set Env.empty 0 nonvacuousWave5Tensor4x2x2) rfl (by simp [Env.set])
    obtain ⟨y, hy, _, _⟩ := h; dsimp only; rw [evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs _ _ _ hy]; rfl
  -- 10. Expand (via planExpandOp)
  · have hOk : (planExpandOp #[1, 1, 2, 2] #[1, 2, 2, 2]).isOk = true := by decide
    cases hp : planExpandOp #[1, 1, 2, 2] #[1, 2, 2, 2] with
    | error _ => rw [hp] at hOk; cases hOk
    | ok plan =>
      have h := (wave5_expand_sound.1 #[1, 1, 2, 2] #[1, 2, 2, 2] plan (by simp) hp).2.2.2.2
        coreFp16Sem coreFp16Sem_viewLawful .h17 nonvacuousWave5Tensor1x2x2 (Env.set Env.empty 0 nonvacuousWave5Tensor1x2x2) rfl (by simp [Env.set])
      obtain ⟨y, hy, _, _⟩ := h; dsimp only; rw [evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs _ _ _ hy]; rfl
  -- 11. Tile (via planTileOp)
  · have hOk : (planTileOp #[1, 1, 2, 2] #[1, 2, 1, 1]).isOk = true := by
      unfold planTileOp; simp [parsePositiveDimsAux, buildTileConcatStepsAux, bind, Except.bind, pure, Except.pure, Array.setIfInBounds, Except.isOk]; rfl
    cases hp : planTileOp #[1, 1, 2, 2] #[1, 2, 1, 1] with
    | error _ => rw [hp] at hOk; cases hOk
    | ok plan =>
      have h := (wave5_tile_sound.1 #[1, 1, 2, 2] #[1, 2, 1, 1] plan (by simp) hp).2.2.2.2.2.2.2
        coreFp16Sem coreFp16Sem_viewLawful .h17 nonvacuousWave5Tensor1x2x2 (Env.set Env.empty 0 nonvacuousWave5Tensor1x2x2) rfl (by simp [Env.set])
      obtain ⟨y, hy, _, _⟩ := h; dsimp only; rw [evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs _ _ _ hy]; rfl
  -- 12a. Pad constant CoreIR witness
  · obtain ⟨y, hy, _, _⟩ := (wave5_pad_sound.2.1 1 2 2 1 1 .constant f16PosOne (by omega) (by omega) (by omega) (fun h => by cases h)).2
      .h17 nonvacuousWave5Tensor1x2x2 (Env.set Env.empty 0 nonvacuousWave5Tensor1x2x2) rfl (by simp [Env.set])
    simp [hy]
  -- 12b. Pad edge (via planPadOp)
  · have hok : planPadOp #[1, 1, 2, 2] "edge" #[0, 0, 1, 0, 0, 0, 1, 0] none 0.0 =
        .ok { mode := .edge, c := 1, h := 2, w := 2, pT := 1, pL := 0, pB := 1, pR := 0, constValBits := f16PosZero, outShape := #[1, 1, 4, 2], isElided := false } := rfl
    rw [hok]
    obtain ⟨y, hy, _, _⟩ := (wave5_pad_sound.2.1 1 2 2 1 1 .edge f16PosZero (by omega) (by omega) (by omega) (fun h => by cases h)).2
      .h17 nonvacuousWave5Tensor1x2x2 (Env.set Env.empty 0 nonvacuousWave5Tensor1x2x2) rfl (by simp [Env.set])
    simp [hy]
  -- 12c. Pad reflect (via planPadOp)
  · have hok : planPadOp #[1, 1, 2, 2] "reflect" #[0, 0, 1, 0, 0, 0, 1, 0] none 0.0 =
        .ok { mode := .reflect, c := 1, h := 2, w := 2, pT := 1, pL := 0, pB := 1, pR := 0, constValBits := f16PosZero, outShape := #[1, 1, 4, 2], isElided := false } := rfl
    rw [hok]
    obtain ⟨y, hy, _, _⟩ := (wave5_pad_sound.2.1 1 2 2 1 1 .reflect f16PosZero (by omega) (by omega) (by omega) (fun _ => ⟨by omega, by omega⟩)).2
      .h17 nonvacuousWave5Tensor1x2x2 (Env.set Env.empty 0 nonvacuousWave5Tensor1x2x2) rfl (by simp [Env.set])
    simp [hy]
  -- 13a. DepthToSpace DCR
  · have hok : planDepthToSpaceOp #[1, 4, 2, 2] (some 2) "DCR" = .ok { c := 4, h := 2, w := 2, b := 2, mode := .dcr, outShape := #[1, 1, 4, 4], isElided := false } := by
      unfold planDepthToSpaceOp; simp [bind, Except.bind, pure, Except.pure]
    rw [hok]
    have h := (wave5_depth_space_sound.1 #[1, 4, 2, 2] (some 2) "DCR" _ hok)
    obtain ⟨steps, hsEq, _, hEv⟩ := h.2.2.2.2.2.2.2.2 (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only at hsEq ⊢; rw [hsEq]; dsimp only
    obtain ⟨y, hy, _, _⟩ := hEv coreFp16Sem coreFp16Sem_viewLawful .h17 nonvacuousWave5Tensor4x2x2 (Env.set Env.empty 0 nonvacuousWave5Tensor4x2x2) rfl (by simp [Env.set])
    rw [evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs _ _ _ hy]; rfl
  -- 13b. DepthToSpace CRD
  · have hok : planDepthToSpaceOp #[1, 4, 2, 2] (some 2) "CRD" = .ok { c := 4, h := 2, w := 2, b := 2, mode := .crd, outShape := #[1, 1, 4, 4], isElided := false } := by
      unfold planDepthToSpaceOp; simp [bind, Except.bind, pure, Except.pure]
    rw [hok]
    have h := (wave5_depth_space_sound.1 #[1, 4, 2, 2] (some 2) "CRD" _ hok)
    obtain ⟨steps, hsEq, _, hEv⟩ := h.2.2.2.2.2.2.2.2 (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only at hsEq ⊢; rw [hsEq]; dsimp only
    obtain ⟨y, hy, _, _⟩ := hEv coreFp16Sem coreFp16Sem_viewLawful .h17 nonvacuousWave5Tensor4x2x2 (Env.set Env.empty 0 nonvacuousWave5Tensor4x2x2) rfl (by simp [Env.set])
    rw [evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs _ _ _ hy]; rfl
  -- 14. SpaceToDepth
  · have hok : planSpaceToDepthOp #[1, 4, 2, 2] (some 2) = .ok { c := 4, h := 2, w := 2, b := 2, outShape := #[1, 16, 1, 1], isElided := false } := by
      unfold planSpaceToDepthOp; simp [pure, Except.pure]
    rw [hok]
    have h := (wave5_depth_space_sound.2.1 #[1, 4, 2, 2] (some 2) _ hok)
    have hEv := (h.2.2.2.2.2.2.2.2.2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
    obtain ⟨y, hy, _, _⟩ := hEv coreFp16Sem coreFp16Sem_viewLawful .h17 nonvacuousWave5Tensor4x2x2 (Env.set Env.empty 0 nonvacuousWave5Tensor4x2x2) rfl (by simp [Env.set])
    dsimp only; rw [evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs _ _ _ hy]; rfl
  -- 15. Resize nearest 2x2
  · have hok : planResizeOp false #[1, 1, 2, 2] #[] false none (some #[1, 1, 4, 4]) = .ok { mode := .nearest, coordMode := .halfPixel, c := 1, h := 2, w := 2, sh := 2, sw := 2, outShape := #[1, 1, 4, 4], isElided := false } := by
      unfold planResizeOp attrStringCheckedWave2; simp [asciiToLower, attrIntsWave5?, attrIntWave5, bind, Except.bind, pure, Except.pure]; rfl
    rw [hok]
    have h := (wave5_resize_upsample_sound.1 false #[1, 1, 2, 2] #[] false none (some #[1, 1, 4, 4]) _ hok)
    obtain ⟨steps, hsEq, _, hEv⟩ := h.2.2.2.2.2.2.2.2.2.2.2 rfl (by decide) (by decide)
    dsimp only at hsEq ⊢; rw [hsEq]; dsimp only
    obtain ⟨y, hy, _, _⟩ := hEv coreFp16Sem coreFp16Sem_viewLawful .h17 nonvacuousWave5Tensor1x2x2 (Env.set Env.empty 0 nonvacuousWave5Tensor1x2x2) rfl (by simp [Env.set])
    rw [evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs _ _ _ hy]; rfl
  -- 16. Upsample nearest 2x2 CoreIR witness
  · obtain ⟨steps, hsEq, _, hEv⟩ := lowerNearestResizeSteps_untiled_sound (c := 1) (h := 2) (w := 2) (sh := 2) (sw := 2) (cm := .asymmetric)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    change lowerNearestResizeSteps .fp16 { mode := .nearest, coordMode := .asymmetric, c := 1, h := 2, w := 2, sh := 2, sw := 2, outShape := #[1, 1, 4, 4], isElided := false } = .ok steps at hsEq
    rw [hsEq]; dsimp only
    obtain ⟨y, hy, _, _⟩ := hEv coreFp16Sem coreFp16Sem_viewLawful .h17 nonvacuousWave5Tensor1x2x2 (Env.set Env.empty 0 nonvacuousWave5Tensor1x2x2) rfl (by simp [Env.set])
    rw [evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs _ _ _ hy]; rfl

end Vane.Proofs
