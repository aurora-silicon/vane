module

public import Vane.IR.Passes.LayoutLift
public import Vane.Proofs.LayoutLift.Sem
public import Vane.Proofs.LayoutLift.Views
import Vane.Proofs.CoreIR
import Vane.Proofs.ProofHelpers
import Vane.Proofs.ViewSimplify
import Vane.Proofs.LayoutLift.Helpers

public section

/-!
# Static-Map & Helper-Emitter Lemmas (`Vane.Proofs.LayoutLift.Emitter`)

Static-map, `NodesValid`, and helper-emitter WF / semantic lemmas.
Split from `Vane.Proofs.LayoutLift`.
-/

namespace Vane.Proofs

open Vane.IR
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

theorem evalNode_single {Op α : Type} {sem : OpSemantics Op α} {env : Env α}
    {nd : IRNode Op} {inVals : List (TensorVal α)} {outId : ValueId} {outTy : TensorType}
    {outVal : TensorVal α}
    (hOut : nd.outputs.toList = [(outId, outTy)])
    (hLu : lookupAll env nd.inputs.toList = some inVals)
    (hOp : sem.evalOp nd.op inVals [outTy] = some [outVal])
    (hSh : outVal.shape = outTy.shape.toList) :
    evalNode sem env nd = some (bindOutputs env [(outId, outTy)] [outVal]) := by
  unfold evalNode
  rw [hLu, hOut]
  simp only [List.map_cons, List.map_nil, hOp, shapesMatch, hSh, beq_self_eq_true, Bool.and_true, ↓reduceIte]

theorem bindOutputs_single {α : Type} (env : Env α) (outId : ValueId) (outTy : TensorType)
    (outVal : TensorVal α) (v : ValueId) :
    bindOutputs env [(outId, outTy)] [outVal] v = if v = outId then some outVal else env v := by
  unfold bindOutputs Env.set
  by_cases h : v = outId
  · subst h; simp [bindOutputs]
  · simp [bindOutputs, h]

theorem bindOutputs_single_self {α : Type} (env : Env α) (outId : ValueId) (outTy : TensorType)
    (outVal : TensorVal α) :
    bindOutputs env [(outId, outTy)] [outVal] outId = some outVal := by
  rw [bindOutputs_single]; simp

theorem bindOutputs_single_ne {α : Type} (env : Env α) (outId : Nat) (outTy : TensorType)
    (outVal : TensorVal α) {v : Nat} (hne : v ≠ outId) :
    bindOutputs env [(outId, outTy)] [outVal] v = env v := by
  rw [bindOutputs_single]; simp [hne]

theorem unliftFp16Tensor_some_eq {t : TensorVal CoreQuantScalar} {x : TensorVal UInt16}
    (h : unliftFp16Tensor? t = some x) : t = liftFp16Tensor x := by
  unfold unliftFp16Tensor? at h
  obtain ⟨hall, heq⟩ := option_ite_some_none h
  cases heq
  refine tensorVal_ext rfl fun i h1 _ => ?_
  have hall' := List.all_eq_true.mp hall i (List.mem_range.mpr h1)
  dsimp only [liftFp16Tensor]
  rw [dite_eq_left h1] at hall'
  cases ht : t.data ⟨i, h1⟩ with
  | fp16 u => rfl
  | _ => rw [ht] at hall'; cases hall'

theorem unliftFp16Tensors_single {t : TensorVal CoreQuantScalar} {xs : List (TensorVal UInt16)}
    (h : unliftFp16Tensors? [t] = some xs) : ∃ x, xs = [x] ∧ t = liftFp16Tensor x := by
  unfold unliftFp16Tensors? at h
  cases hu : unliftFp16Tensor? t with
  | none => rw [hu] at h; cases h
  | some x =>
    rw [hu] at h; simp [unliftFp16Tensors?] at h
    exact ⟨x, h.symm, unliftFp16Tensor_some_eq hu⟩

theorem unliftFp16Tensors_pair {t1 t2 : TensorVal CoreQuantScalar} {xs : List (TensorVal UInt16)}
    (h : unliftFp16Tensors? [t1, t2] = some xs) :
    ∃ x1 x2, xs = [x1, x2] ∧ t1 = liftFp16Tensor x1 ∧ t2 = liftFp16Tensor x2 := by
  unfold unliftFp16Tensors? at h
  cases hu1 : unliftFp16Tensor? t1 with
  | none => rw [hu1] at h; cases h
  | some x1 =>
    rw [hu1] at h
    cases hu2 : unliftFp16Tensors? [t2] with
    | none => rw [hu2] at h; cases h
    | some xs2 =>
      rw [hu2] at h; dsimp only at h
      obtain ⟨x2, rfl, ht2⟩ := unliftFp16Tensors_single hu2
      cases h
      exact ⟨x1, x2, rfl, unliftFp16Tensor_some_eq hu1, ht2⟩

theorem sdcfRel_left_unique {α : Type} {s d : Nat} {t1 t2 tCF : TensorVal α}
    (h1 : SDCFRel s d t1 tCF) (h2 : SDCFRel s d t2 tCF) : t1 = t2 := by
  obtain ⟨hs, hd, hsh1, hcfSh, hd1⟩ := h1
  obtain ⟨_, _, hsh2, _, hd2⟩ := h2
  refine tensorVal_ext (hsh1.trans hsh2.symm) fun i hi1 hi2 => ?_
  have hlt : i < s * d := by rw [hsh1, shapeProd_1_a_b] at hi1; exact hi1
  have hsi : i / d < s := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hdi : i % d < d := Nat.mod_lt i hd
  have hEq : (i / d) * d + i % d = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i d
  have hCFIdx : (i % d) * s + i / d < shapeProd tCF.shape := by
    rw [hcfSh, shapeProd_1_a_1_b]; exact mul_add_lt_mul hdi hsi
  have hi1' : (i / d) * d + i % d < shapeProd t1.shape := by rwa [hEq]
  have hi2' : (i / d) * d + i % d < shapeProd t2.shape := by rwa [hEq]
  have hA := hd1 (i / d) (i % d) hsi hdi hCFIdx hi1'
  have hB := hd2 (i / d) (i % d) hsi hdi hCFIdx hi2'
  have he : t1.data ⟨(i / d) * d + i % d, hi1'⟩ = t2.data ⟨(i / d) * d + i % d, hi2'⟩ :=
    hA.symm.trans hB
  have hf1 : (⟨i, hi1⟩ : Fin (shapeProd t1.shape)) = ⟨(i / d) * d + i % d, hi1'⟩ := Fin.ext hEq.symm
  have hf2 : (⟨i, hi2⟩ : Fin (shapeProd t2.shape)) = ⟨(i / d) * d + i % d, hi2'⟩ := Fin.ext hEq.symm
  rw [hf1, hf2]; exact he

theorem sdcfRel_right_liftFp16 {s d : Nat} {tSD : TensorVal UInt16}
    {tCF : TensorVal CoreQuantScalar}
    (hRel : SDCFRel s d (liftFp16Tensor tSD) tCF) :
    ∃ tCFF : TensorVal UInt16, tCF = liftFp16Tensor tCFF := by
  obtain ⟨hs, hd, hSDSh, hCFSh, hData⟩ := hRel
  refine ⟨{ shape := tCF.shape, data := fun idx =>
      match tCF.data idx with | .fp16 u => u | _ => 0x0000 }, ?_⟩
  refine tensorVal_ext rfl fun i hi1 _ => ?_
  dsimp only [liftFp16Tensor]
  have hlt : i < d * s := by rw [hCFSh, shapeProd_1_a_1_b] at hi1; exact hi1
  have hdi : i / s < d := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hsi : i % s < s := Nat.mod_lt i hs
  have hEq : (i / s) * s + i % s = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i s
  have hCFIdx : (i / s) * s + i % s < shapeProd tCF.shape := by rwa [hEq]
  have hSDIdx : (i % s) * d + i / s < shapeProd (liftFp16Tensor tSD).shape := by
    rw [hSDSh, shapeProd_1_a_b]; exact mul_add_lt_mul hsi hdi
  have hD := hData (i % s) (i / s) hsi hdi hCFIdx hSDIdx
  have hf : (⟨i, hi1⟩ : Fin (shapeProd tCF.shape)) = ⟨(i / s) * s + i % s, hCFIdx⟩ := Fin.ext hEq.symm
  rw [hf, hD]; rfl

theorem staticRel_liftFp16 {sh : List Nat} {bs : ByteArray} {t : TensorVal CoreQuantScalar}
    (hSt : StaticRel sh bs t) :
    ∃ tF : TensorVal UInt16, t = liftFp16Tensor tF := by
  obtain ⟨_, _, _, hData⟩ := hSt
  refine ⟨{ shape := t.shape, data := fun idx =>
      match t.data idx with | .fp16 u => u | _ => 0x0000 }, ?_⟩
  refine tensorVal_ext rfl fun i hi1 _ => ?_
  dsimp only [liftFp16Tensor]
  rw [hData ⟨i, hi1⟩]

theorem staticRel_of_const_fp16 {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) {bs : ByteArray} {outTy : TensorType} {t : TensorVal CoreQuantScalar}
    (hDt : outTy.dtype = .fp16) (hPos : outTy.hasPositiveDims = true)
    (hSz : bs.size = 2 * shapeProd outTy.shape.toList)
    (hEv : sem.evalOp (.const (.fp16 bs)) [] [outTy] = some [t]) :
    StaticRel outTy.shape.toList bs t := by
  rw [hsem.nonLut _ _ _ (fun _ h => by cases h)] at hEv
  unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute coreFp16EvalCompute
    constPayloadToF16Words? at hEv
  dsimp only [unliftFp16Tensors?] at hEv
  rw [hPos, hDt] at hEv
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hSz, beq_self_eq_true,
    Option.map_some, List.map_cons, List.map_nil, Option.some.injEq, List.cons.injEq, and_true] at hEv
  subst hEv
  refine ⟨hSz, rfl, ?_, fun idx => rfl⟩
  intro d hd
  have hAll := Array.all_eq_true_iff_forall_mem.mp hPos d (Array.mem_def.mpr hd)
  exact decide_eq_true_eq.mp hAll

theorem staticRel_of_concat1 {r0 r1 f : Nat} {bs0 bs1 : ByteArray}
    {t0 t1 tO : TensorVal CoreQuantScalar}
    (hr0 : 0 < r0) (hr1 : 0 < r1) (hf : 0 < f)
    (hSt0 : StaticRel [1, r0, f] bs0 t0)
    (hSt1 : StaticRel [1, r1, f] bs1 t1)
    (hCat : evalConcat 1 [t0, t1] = some tO) :
    StaticRel [1, r0 + r1, f] (bs0 ++ bs1) tO := by
  obtain ⟨hBs0, hSh0, _, hData0⟩ := hSt0
  obtain ⟨hBs1, hSh1, _, hData1⟩ := hSt1
  cases t0 with | mk sh0 d0 =>
  cases t1 with | mk sh1 d1 =>
  dsimp only at hSh0 hSh1 hData0 hData1
  subst hSh0; subst hSh1
  have hBs0' : bs0.size = 2 * (r0 * f) := by simpa [shapeProd_1_a_b] using hBs0
  have hBs1' : bs1.size = 2 * (r1 * f) := by simpa [shapeProd_1_a_b] using hBs1
  have hPos0 : ([1, r0, f] : List Nat).all (· > 0) = true := by simp [hr0, hf]
  have hPos1 : ([1, r1, f] : List Nat).all (· > 0) = true := by simp [hr1, hf]
  have hN0Pos : 0 < shapeProd [1, r0, f] := by rw [shapeProd_1_a_b]; exact Nat.mul_pos hr0 hf
  have hCompat : ([⟨[1, r0, f], d0⟩, ⟨[1, r1, f], d1⟩] : List (TensorVal CoreQuantScalar)).all (fun t =>
      t.shape.length == ([1, r0, f] : List Nat).length &&
      t.shape.all (· > 0) &&
      (List.range ([1, r0, f] : List Nat).length).all fun i => i == 1 || t.shape.getD i 0 == ([1, r0, f] : List Nat).getD i 0) = true := by
    have hR : List.range 3 = [0, 1, 2] := rfl
    simp [hPos0, hPos1, hR]
  unfold evalConcat at hCat
  have hPre : (1 ≥ ([1, r0, f] : List Nat).length || !([1, r0, f] : List Nat).all (· > 0)) = false := by
    rw [hPos0]; rfl
  simp only [hPre, Bool.false_eq_true, ↓reduceIte, hCompat, Bool.not_true, dite_eq_left hN0Pos] at hCat
  cases hCat
  have hOutSh : ((List.range ([1, r0, f] : List Nat).length).map fun i =>
      if i == 1 then ([⟨[1, r0, f], d0⟩, ⟨[1, r1, f], d1⟩] : List (TensorVal CoreQuantScalar)).foldl (fun acc t => acc + t.shape.getD 1 0) 0
      else ([1, r0, f] : List Nat).getD i 0) = [1, r0 + r1, f] := by
    have hR : List.range 3 = [0, 1, 2] := rfl
    change ((List.range 3).map _) = _
    rw [hR]; simp
  refine ⟨by rw [ByteArray.size_append, shapeProd_1_a_b, hBs0', hBs1', Nat.add_mul, Nat.mul_add],
    hOutSh, by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> omega,
    fun idx => ?_⟩
  dsimp only
  have hIdxLt : idx.val < (r0 + r1) * f :=
    shapeProd_1_a_b (r0 + r1) f ▸ congrArg shapeProd hOutSh ▸ idx.isLt
  have hri : idx.val / f < r0 + r1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hfi : idx.val % f < f := Nat.mod_lt idx.val hf
  have hEq : (idx.val / f) * f + idx.val % f = idx.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx.val f
  have hUnf : unflatten ((List.range ([1, r0, f] : List Nat).length).map fun i =>
      if i == 1 then ([⟨[1, r0, f], d0⟩, ⟨[1, r1, f], d1⟩] : List (TensorVal CoreQuantScalar)).foldl (fun acc t => acc + t.shape.getD 1 0) 0
      else ([1, r0, f] : List Nat).getD i 0) idx.val = [0, idx.val / f, idx.val % f] := by
    rw [congrArg (fun sh => unflatten sh idx.val) hOutSh]
    simp only [unflatten, shapeProd, Nat.mul_one]
    rw [Nat.div_eq_of_lt hIdxLt, Nat.mod_eq_of_lt hIdxLt, Nat.div_one]
  simp only [hUnf]
  have hAx : ([0, idx.val / f, idx.val % f] : List Nat).getD 1 0 = idx.val / f := rfl
  rw [hAx]
  unfold concatLookup
  simp only [show ({ shape := [1, r0, f], data := d0 } : TensorVal CoreQuantScalar).shape.getD 1 0 = r0 from rfl]
  by_cases hlt : idx.val / f < r0
  · simp only [hlt, ↓reduceIte]
    have hInC : ((List.range ([1, r0, f] : List Nat).length).map fun i =>
        if i == 1 then idx.val / f else ([0, idx.val / f, idx.val % f] : List Nat).getD i 0) =
        [0, idx.val / f, idx.val % f] := rfl
    simp only [hInC]
    have hFl : flatIndex [1, r0, f] [0, idx.val / f, idx.val % f] = idx.val := by
      simp [flatIndex, shapeProd, hEq]
    have hFlLt : flatIndex [1, r0, f] [0, idx.val / f, idx.val % f] < shapeProd [1, r0, f] := by
      rw [hFl]; exact Nat.lt_of_lt_of_eq (by rw [← hEq]; exact mul_add_lt_mul hlt hfi) (shapeProd_1_a_b r0 f).symm
    rw [dite_eq_left hFlLt, hData0]
    congr 1; dsimp only; rw [hFl]
    exact (f16BytesToWords_append_left bs0 bs1 (r0 * f) (r1 * f) idx.val hBs0' hBs1'
      (by rw [← hEq]; exact mul_add_lt_mul hlt hfi)).symm
  · simp only [hlt, ↓reduceIte]
    unfold concatLookup
    have hlt2 : idx.val / f - r0 < r1 := by omega
    simp only [show ({ shape := [1, r1, f], data := d1 } : TensorVal CoreQuantScalar).shape.getD 1 0 = r1 from rfl,
      hlt2, ↓reduceIte]
    have hInC : ((List.range ([1, r0, f] : List Nat).length).map fun i =>
        if i == 1 then idx.val / f - r0 else ([0, idx.val / f, idx.val % f] : List Nat).getD i 0) =
        [0, idx.val / f - r0, idx.val % f] := rfl
    simp only [hInC]
    have hGe : r0 * f ≤ (idx.val / f) * f := Nat.mul_le_mul_right f (by omega)
    have hFl : flatIndex [1, r1, f] [0, idx.val / f - r0, idx.val % f] = idx.val - r0 * f := by
      simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add]
      rw [Nat.sub_mul]; omega
    have hSubLt : idx.val - r0 * f < r1 * f := by rw [Nat.add_mul] at hIdxLt; omega
    have hFlLt : flatIndex [1, r1, f] [0, idx.val / f - r0, idx.val % f] < shapeProd [1, r1, f] := by
      rw [hFl]; exact (shapeProd_1_a_b r1 f).symm ▸ hSubLt
    rw [dite_eq_left hFlLt, hData1]
    congr 1; dsimp only; rw [hFl]
    have hIdxEq : r0 * f + (idx.val - r0 * f) = idx.val := by omega
    have hApp := f16BytesToWords_append_right bs0 bs1 (r0 * f) (r1 * f) (idx.val - r0 * f) hBs0' hBs1' hSubLt
    rw [hIdxEq] at hApp
    exact hApp.symm

theorem staticRel_of_slice1 {f : Nat} {bs : ByteArray}
    {t0 tO : TensorVal CoreQuantScalar}
    (hf : 0 < f) (hSt0 : StaticRel [1, 2, f] bs t0)
    (hSl : evalSlice #[0, 0, 0] #[1, 1, f] #[1, 1, 1] t0 = some tO) :
    StaticRel [1, 1, f] (bs.extract 0 (2 * f)) tO := by
  obtain ⟨hBs, hSh0, _, hData0⟩ := hSt0
  cases t0 with | mk sh0 d0 =>
  dsimp only at hSh0 hData0
  subst hSh0
  have hBs' : bs.size = 2 * (2 * f) := by simpa [shapeProd_1_a_b] using hBs
  have hVal : validSliceParams [1, 2, f] #[0, 0, 0] #[1, 1, f] #[1, 1, 1] = true := by
    unfold validSliceParams
    have hR : List.range ([1, 2, f] : List Nat).length = [0, 1, 2] := rfl
    rw [hR]; simp [hf]
  have hPos0 : ([1, 2, f] : List Nat).all (· > 0) = true := by simp [hf]
  have hN0Pos : 0 < shapeProd [1, 2, f] := by rw [shapeProd_1_a_b]; omega
  have hOutSh : sliceShape [1, 2, f] #[0, 0, 0] #[1, 1, f] #[1, 1, 1] = [1, 1, f] := by
    unfold sliceShape
    have hR : List.range ([1, 2, f] : List Nat).length = [0, 1, 2] := rfl
    rw [hR]; simp only [List.map_cons, List.map_nil, sliceAxisDim]
    have hnf : ¬ (f ≤ 0) := by omega
    simp [hnf]
  unfold evalSlice at hSl
  rw [ite_eq_left (by rw [hVal, hPos0]; rfl), dite_eq_left hN0Pos] at hSl
  cases hSl
  refine ⟨by rw [ByteArray.size_extract, shapeProd_1_a_b, hBs', Nat.min_eq_left (by omega)]; omega,
    hOutSh, by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> omega,
    fun idx => ?_⟩
  dsimp only
  have hIdxLt : idx.val < f := by
    have h : idx.val < 1 * f := shapeProd_1_a_b 1 f ▸ congrArg shapeProd hOutSh ▸ idx.isLt
    omega
  have hUnf : unflatten (sliceShape [1, 2, f] #[0, 0, 0] #[1, 1, f] #[1, 1, 1]) idx.val = [0, 0, idx.val] := by
    rw [congrArg (fun sh => unflatten sh idx.val) hOutSh]
    simp only [unflatten, shapeProd, Nat.mul_one, Nat.one_mul]
    rw [Nat.div_eq_of_lt hIdxLt, Nat.mod_eq_of_lt hIdxLt, Nat.div_eq_of_lt hIdxLt, Nat.mod_eq_of_lt hIdxLt, Nat.div_one]
  generalize hCoords : unflatten _ idx.val = coords
  have hCoordsEq : coords = [0, 0, idx.val] := hCoords.symm.trans hUnf
  subst hCoordsEq
  have hInC : ((List.range ([1, 2, f] : List Nat).length).map fun i =>
      (#[0, 0, 0] : Array Nat).getD i 0 +
        ([0, 0, idx.val] : List Nat).getD i 0 * (#[1, 1, 1] : Array Nat).getD i 0) =
      [0, 0, idx.val] := by
    have hR : List.range 3 = [0, 1, 2] := rfl
    change ((List.range 3).map _) = _
    rw [hR]; simp
  generalize hInCDef : ((List.range ([1, 2, f] : List Nat).length).map _) = inCoords
  have hInCEq : inCoords = [0, 0, idx.val] := hInCDef.symm.trans hInC
  subst hInCEq
  have hFl : flatIndex [1, 2, f] [0, 0, idx.val] = idx.val := by
    simp [flatIndex, shapeProd]
  have hFlLt : flatIndex [1, 2, f] [0, 0, idx.val] < shapeProd [1, 2, f] := by
    rw [hFl]; exact Nat.lt_of_lt_of_le hIdxLt (by rw [shapeProd_1_a_b]; omega)
  rw [dite_eq_left hFlLt, hData0]
  congr 1; dsimp only; rw [hFl]
  exact (f16BytesToWords_extract_zero bs f idx.val (by omega) hIdxLt).symm

theorem checkContigTrChunks_spec {α : Type}
    {trChunkMap : Array (Option (ValueId × Nat × Nat × Nat × Nat))}
    {env : Env α} {v4d d s : Nat} {t4 : TensorVal α}
    (hInv : ∀ vid v4' off endOff d' s',
      vidMapGet trChunkMap vid = some (v4', off, endOff, d', s') →
      ∃ t4' tTr, env v4' = some t4' ∧ env vid = some tTr ∧ TrChunkRel off endOff d' s' t4' tTr)
    (hV4 : env v4d = some t4)
    {vids : List ValueId} {curOff : Nat}
    (hChk : checkContigTrChunks trChunkMap v4d d s vids curOff = true) :
    ∃ ts, lookupAll env vids = some ts ∧ ContigTrChunks d s t4 curOff ts := by
  induction vids generalizing curOff with
  | nil =>
    unfold checkContigTrChunks at hChk
    have hEq : curOff = d := beq_iff_eq.mp hChk
    subst hEq
    exact ⟨[], rfl, .nil⟩
  | cons vid rest ih =>
    unfold checkContigTrChunks at hChk
    cases hGet : vidMapGet trChunkMap vid with
    | none => rw [hGet] at hChk; cases hChk
    | some entry =>
      rcases entry with ⟨v4d', off, endOff, d', s'⟩
      rw [hGet] at hChk
      dsimp only at hChk
      split at hChk
      · rename_i hCond
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
        rcases hCond with ⟨⟨⟨⟨⟨hV, hOff⟩, _⟩, _⟩, hD⟩, hS⟩
        rcases hV.symm with rfl
        rcases hOff.symm with rfl
        rcases hD.symm with rfl
        rcases hS.symm with rfl
        obtain ⟨t4', tTr, ht4', htTr, hRel⟩ := hInv vid v4d curOff endOff d s hGet
        have htEq : t4' = t4 := some_eq_of_eq_some ht4' hV4
        rcases htEq with rfl
        obtain ⟨tsRest, hLuRest, hContigRest⟩ := ih hChk
        refine ⟨tTr :: tsRest, ?_, .cons hRel hContigRest⟩
        simp [lookupAll, htTr, hLuRest]
      · cases hChk

theorem checkContigHWChunks_spec {α : Type}
    {trHWChunkMap : Array (Option (ValueId × Nat × Nat × Nat × Nat × Nat))}
    {env : Env α} {vSrc c w s : Nat} {tSrc : TensorVal α}
    (hInv : ∀ vid vSrc' c' w' s' off endOff,
      vidMapGet trHWChunkMap vid = some (vSrc', c', w', s', off, endOff) →
      ∃ tSrc' tCh, env vSrc' = some tSrc' ∧ env vid = some tCh ∧ TrHWChunkRel c' w' s' off endOff tSrc' tCh)
    (hVSrc : env vSrc = some tSrc)
    {vids : List ValueId} {curOff : Nat}
    (hChk : checkContigHWChunks trHWChunkMap vSrc c w s vids curOff = true) :
    ∃ ts, lookupAll env vids = some ts ∧ ContigHWChunks c w s tSrc curOff ts := by
  induction vids generalizing curOff with
  | nil =>
    unfold checkContigHWChunks at hChk
    have hEq : curOff = s := beq_iff_eq.mp hChk
    subst hEq
    exact ⟨[], rfl, .nil⟩
  | cons vid rest ih =>
    unfold checkContigHWChunks at hChk
    cases hGet : vidMapGet trHWChunkMap vid with
    | none => rw [hGet] at hChk; cases hChk
    | some entry =>
      rcases entry with ⟨vSrc', c', w', s', off, endOff⟩
      rw [hGet] at hChk
      dsimp only at hChk
      split at hChk
      · rename_i hCond
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
        rcases hCond with ⟨⟨⟨⟨⟨⟨hV, hC⟩, hW⟩, hS⟩, hOff⟩, _⟩, _⟩
        rcases hV.symm with rfl
        rcases hC.symm with rfl
        rcases hW.symm with rfl
        rcases hS.symm with rfl
        rcases hOff.symm with rfl
        obtain ⟨tSrc', tCh, htSrc', htCh, hRel⟩ := hInv vid vSrc c w s curOff endOff hGet
        have htEq : tSrc' = tSrc := some_eq_of_eq_some htSrc' hVSrc
        rcases htEq with rfl
        obtain ⟨tsRest, hLuRest, hContigRest⟩ := ih hChk
        refine ⟨tCh :: tsRest, ?_, .cons hRel hContigRest⟩
        simp [lookupAll, htCh, hLuRest]
      · cases hChk

/-- Structural well-formedness predicate for a list of newly emitted CoreIR nodes
    appended after an already-defined prefix `avail`. -/
@[expose]
def NodesValid (avail : List ValueId) (nds : List (IRNode CoreOp)) : Prop :=
  (nds.flatMap IRNode.outputIds).Nodup ∧
  (∀ v ∈ nds.flatMap IRNode.outputIds, v ∉ avail) ∧
  (∀ i (hi : i < nds.length), ∀ v ∈ nds[i].inputs.toList,
    v ∈ avail ++ (nds.take i).flatMap IRNode.outputIds) ∧
  (∀ nd ∈ nds, ∀ o ∈ nd.outputs.toList, ∀ d ∈ o.2.shape.toList, d > 0)

theorem nodesValid_nil (avail : List ValueId) : NodesValid avail [] :=
  ⟨List.nodup_nil, (fun _ h => by cases h), (fun _ hi => absurd hi (Nat.not_lt_zero _)),
   (fun _ h => by cases h)⟩

theorem nodesValid_single {avail : List ValueId} {nd : IRNode CoreOp}
    (hNdNodup : nd.outputIds.Nodup)
    (hDisj : ∀ v ∈ nd.outputIds, v ∉ avail)
    (hIn : ∀ v ∈ nd.inputs.toList, v ∈ avail)
    (hPos : ∀ o ∈ nd.outputs.toList, ∀ d ∈ o.2.shape.toList, d > 0) :
    NodesValid avail [nd] := by
  refine ⟨by simpa using hNdNodup, fun v hv => hDisj v (by simpa using hv), fun i hi v hv => ?_, fun nd' hnd' => ?_⟩
  · have hi0 : i = 0 := by simp at hi; exact hi
    subst hi0
    simpa using hIn v (by simpa using hv)
  · rcases List.mem_singleton.mp hnd' with rfl
    exact hPos

theorem nodesValid_append {avail : List ValueId} {l1 l2 : List (IRNode CoreOp)}
    (h1 : NodesValid avail l1)
    (h2 : NodesValid (avail ++ l1.flatMap IRNode.outputIds) l2) :
    NodesValid avail (l1 ++ l2) := by
  obtain ⟨hnd1, hdisj1, hdef1, hpos1⟩ := h1
  obtain ⟨hnd2, hdisj2, hdef2, hpos2⟩ := h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append, List.nodup_append]
    refine ⟨hnd1, hnd2, fun a ha b hb hab => ?_⟩
    subst hab
    exact hdisj2 a hb (List.mem_append_right _ ha)
  · intro v hv
    rw [List.flatMap_append, List.mem_append] at hv
    rcases hv with hv1 | hv2
    · exact hdisj1 v hv1
    · exact fun hav => hdisj2 v hv2 (List.mem_append_left _ hav)
  · intro i hi v hv
    by_cases hlt : i < l1.length
    · rw [List.getElem_append_left hlt] at hv
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      exact hdef1 i hlt v hv
    · have hj : i - l1.length < l2.length := by rw [List.length_append] at hi; omega
      rw [List.getElem_append_right (Nat.le_of_not_lt hlt)] at hv
      have hTake : (l1 ++ l2).take i = l1 ++ l2.take (i - l1.length) := by
        rw [List.take_append, List.take_of_length_le (Nat.le_of_not_lt hlt)]
      rw [hTake, List.flatMap_append, ← List.append_assoc]
      exact hdef2 (i - l1.length) hj v hv
  · intro nd hnd
    rcases List.mem_append.mp hnd with h | h
    · exact hpos1 nd h
    · exact hpos2 nd h

theorem emitChunkedTransposeC4DChunksCore_wf (baseName : String) (inVid c w : Nat)
    (_hc : 0 < c) (hw : 0 < w) :
    ∀ fuel off nextVid (avail : List Nat),
      (∀ u : Nat, u ∈ avail → u < nextVid) →
      inVid ∈ avail →
      let res := emitChunkedTransposeC4DChunksCore baseName inVid c w fuel off nextVid
      nextVid ≤ res.1 ∧
      (∀ v : Nat, v ∈ res.2.1 → nextVid ≤ v ∧ v < res.1 ∧ v ∈ res.2.2.flatMap IRNode.outputIds) ∧
      (∀ v : Nat, v ∈ res.2.2.flatMap IRNode.outputIds → nextVid ≤ v ∧ v < res.1) ∧
      NodesValid avail res.2.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro off nextVid avail _ _
    simp only [emitChunkedTransposeC4DChunksCore]
    exact ⟨Nat.le_refl _, (fun _ h => by cases h), (fun _ h => by cases h), nodesValid_nil avail⟩
  | succ fuel ih =>
    intro off nextVid avail hAvailLt hInMem
    unfold emitChunkedTransposeC4DChunksCore
    by_cases hge : off ≥ c
    · simp only [hge, ↓reduceIte]
      exact ⟨Nat.le_refl _, (fun _ h => by cases h), (fun _ h => by cases h), nodesValid_nil avail⟩
    · simp only [hge, ↓reduceIte]
      have hChunkPos : 0 < min 128 (c - off) := by omega
      let slNode : IRNode CoreOp := {
        name := s!"{baseName}_csl_{off}"
        op := .slice #[0, off, 0, 0] #[1, off + min 128 (c - off), 1, w] #[1, 1, 1, 1]
        inputs := #[inVid]
        outputs := #[(nextVid, { shape := #[1, min 128 (c - off), 1, w], dtype := .fp16 })]
      }
      let trNode : IRNode CoreOp := {
        name := s!"{baseName}_ctr_{off}"
        op := .transpose #[0, 3, 2, 1]
        inputs := #[nextVid]
        outputs := #[(nextVid + 1, { shape := #[1, w, 1, min 128 (c - off)], dtype := .fp16 })]
      }
      have hAvail2 : ∀ u : Nat, u ∈ avail ++ [slNode, trNode].flatMap IRNode.outputIds → u < nextVid + 2 := by
        intro u hu
        rcases List.mem_append.mp hu with hA | hB
        · exact Nat.lt_trans (hAvailLt u hA) (by omega)
        · simp [slNode, trNode, IRNode.outputIds] at hB
          rcases hB with rfl | rfl <;> omega
      have hRec := ih (off + min 128 (c - off)) (nextVid + 2)
        (avail ++ [slNode, trNode].flatMap IRNode.outputIds)
        hAvail2 (List.mem_append_left _ hInMem)
      cases hRecEq : emitChunkedTransposeC4DChunksCore baseName inVid c w fuel (off + min 128 (c - off)) (nextVid + 2) with
      | mk nv' rest =>
      cases rest with | mk vidsRest ndsRest =>
      rw [hRecEq] at hRec
      dsimp only at hRec
      rcases hRec with ⟨hLe, hVids, hOutRange, hValidRest⟩
      have hSlValid : NodesValid avail [slNode] := by
        refine nodesValid_single (by simp [slNode, IRNode.outputIds]) (fun v hv hav => ?_) (fun v hv => ?_) (fun o ho d hd => ?_)
        · simp [slNode, IRNode.outputIds] at hv; subst hv; exact absurd (hAvailLt _ hav) (Nat.lt_irrefl _)
        · simp [slNode] at hv; subst hv; exact hInMem
        · simp [slNode] at ho; subst ho
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl <;> omega
      have hTrValid : NodesValid (avail ++ [slNode].flatMap IRNode.outputIds) [trNode] := by
        refine nodesValid_single (by simp [trNode, IRNode.outputIds]) (fun v hv hav => ?_) (fun v hv => ?_) (fun o ho d hd => ?_)
        · simp [trNode, IRNode.outputIds] at hv; subst hv
          rcases List.mem_append.mp hav with hA | hS
          · have : nextVid + 1 < nextVid := hAvailLt (nextVid + 1) hA; omega
          · simp [slNode, IRNode.outputIds] at hS
        · simp [trNode] at hv; subst hv
          exact List.mem_append_right _ (by simp [slNode, IRNode.outputIds])
        · simp [trNode] at ho; subst ho
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl <;> omega
      have hPairValid : NodesValid avail [slNode, trNode] := nodesValid_append hSlValid hTrValid
      have hAllValid : NodesValid avail (slNode :: trNode :: ndsRest) := nodesValid_append hPairValid hValidRest
      dsimp only
      refine ⟨by omega, fun v hv => ?_, fun v hv => ?_, hAllValid⟩
      · rcases List.mem_cons.mp hv with rfl | hvRest
        · refine ⟨by omega, by omega, ?_⟩
          simp [IRNode.outputIds]
        · obtain ⟨h1, h2, h3⟩ := hVids v hvRest
          exact ⟨by omega, h2, by simp [h3]⟩
      · rw [List.flatMap_cons, List.flatMap_cons, List.mem_append] at hv
        rcases hv with hSl | hv2
        · simp [IRNode.outputIds] at hSl; subst hSl; exact ⟨by omega, by omega⟩
        · rw [List.mem_append] at hv2
          rcases hv2 with hTr | hvRest
          · simp [IRNode.outputIds] at hTr; subst hTr; exact ⟨by omega, by omega⟩
          · obtain ⟨h1, h2⟩ := hOutRange v hvRest
            exact ⟨by omega, h2⟩

theorem emitChunkedTransposeC4DChunksCore_eval {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) (baseName : String) (inVid c w : Nat)
    (hc : 0 < c) (hw : 0 < w) {tIn : TensorVal CoreQuantScalar} (htSh : tIn.shape = [1, c, 1, w]) :
    ∀ fuel off nextVid (env : Env CoreQuantScalar),
      off ≤ c → c - off ≤ fuel → inVid < nextVid → env inVid = some tIn →
      let res := emitChunkedTransposeC4DChunksCore baseName inVid c w fuel off nextVid
      ∃ env' ts,
        evalNodes sem env res.2.2 = some env' ∧
        (∀ v : Nat, v < nextVid ∨ res.1 ≤ v → env' v = env v) ∧
        lookupAll env' res.2.1 = some ts ∧
        ContigTrChunks c w tIn off ts := by
  intro fuel
  induction fuel with
  | zero =>
    intro off nextVid env hoff hfuel _ _
    have hEq : off = c := by omega
    subst hEq
    exact ⟨env, [], rfl, fun _ _ => rfl, rfl, .nil⟩
  | succ fuel ih =>
    intro off nextVid env hoff hfuel hInLt hEnvIn
    unfold emitChunkedTransposeC4DChunksCore
    by_cases hge : off ≥ c
    · simp only [hge, ↓reduceIte]
      have hEq : off = c := by omega
      subst hEq
      exact ⟨env, [], rfl, fun _ _ => rfl, rfl, .nil⟩
    · simp only [hge, ↓reduceIte]
      have hoffLt : off < off + min 128 (c - off) := by omega
      have hendLe : off + min 128 (c - off) ≤ c := by omega
      obtain ⟨tSl, hSl, hSlRel⟩ := evalSlice_c1_rel hw hc hoffLt hendLe tIn htSh
      have hSlSh : tSl.shape = [1, min 128 (c - off), 1, w] := by
        simpa [Nat.add_sub_cancel_left] using hSlRel.2.2.2.2.2.1
      have hChunkPos : 0 < min 128 (c - off) := by omega
      obtain ⟨tTr, hTr, hTrRel⟩ := evalTranspose_0321_rel hChunkPos hw tSl hSlSh
      have hTrSh : tTr.shape = [1, w, 1, min 128 (c - off)] := hTrRel.2.2.2.1
      have hChunkRel : TrChunkRel off (off + min 128 (c - off)) c w tIn tTr :=
        trChunkRel_of_slice_tr hSlRel hTr
      let env1 := bindOutputs env [(nextVid, { shape := #[1, min 128 (c - off), 1, w], dtype := .fp16 })] [tSl]
      let env2 := bindOutputs env1 [(nextVid + 1, { shape := #[1, w, 1, min 128 (c - off)], dtype := .fp16 })] [tTr]
      have hEvSl : evalNode sem env {
          name := s!"{baseName}_csl_{off}"
          op := .slice #[0, off, 0, 0] #[1, off + min 128 (c - off), 1, w] #[1, 1, 1, 1]
          inputs := #[inVid]
          outputs := #[(nextVid, { shape := #[1, min 128 (c - off), 1, w], dtype := .fp16 })]
        } = some env1 := by
        refine evalNode_single (inVals := [tIn]) rfl (by simp [lookupAll, hEnvIn]) ?_ (by simpa using hSlSh)
        rw [hsem.viewLaw.slice_law _ _ _ _ _ _ rfl, hSl]; rfl
      have hEnv1Sl : env1 nextVid = some tSl := bindOutputs_single_self ..
      have hEvTr : evalNode sem env1 {
          name := s!"{baseName}_ctr_{off}"
          op := .transpose #[0, 3, 2, 1]
          inputs := #[nextVid]
          outputs := #[(nextVid + 1, { shape := #[1, w, 1, min 128 (c - off)], dtype := .fp16 })]
        } = some env2 := by
        refine evalNode_single (inVals := [tSl]) rfl (by simp [lookupAll, hEnv1Sl]) ?_ (by simpa using hTrSh)
        rw [hsem.viewLaw.transpose_law _ _ _ _ rfl, hTr]; rfl
      have hEnv2In : env2 inVid = some tIn := by
        dsimp only [env2, env1]
        rw [bindOutputs_single_ne _ (nextVid + 1) _ _ (by omega),
            bindOutputs_single_ne _ nextVid _ _ (by omega), hEnvIn]
      have hEnv2Tr : env2 (nextVid + 1) = some tTr := bindOutputs_single_self ..
      have hRec := ih (off + min 128 (c - off)) (nextVid + 2) env2 hendLe (by omega) (by omega) hEnv2In
      have hWfRec := emitChunkedTransposeC4DChunksCore_wf baseName inVid c w hc hw fuel
        (off + min 128 (c - off)) (nextVid + 2) [inVid]
        (fun u hu => by simp at hu; subst hu; omega) (List.mem_singleton.mpr rfl)
      cases hRecEq : emitChunkedTransposeC4DChunksCore baseName inVid c w fuel (off + min 128 (c - off)) (nextVid + 2) with
      | mk nv' rest =>
      cases rest with | mk vidsRest ndsRest =>
      rw [hRecEq] at hRec hWfRec
      dsimp only at hRec hWfRec
      obtain ⟨env', tsRest, hEvRest, hPresRest, hLuRest, hContigRest⟩ := hRec
      have hLeNv : nextVid + 2 ≤ nv' := hWfRec.1
      dsimp only
      refine ⟨env', tTr :: tsRest, ?_, ?_, ?_, .cons hChunkRel hContigRest⟩
      · simp only [evalNodes, hEvSl, hEvTr]; exact hEvRest
      · intro v hv
        rw [hPresRest v (by omega)]
        dsimp only [env2, env1]
        rw [bindOutputs_single_ne _ (nextVid + 1) _ _ (by omega),
            bindOutputs_single_ne _ nextVid _ _ (by omega)]
      · have hTrPres : env' (nextVid + 1) = some tTr := by
          rw [hPresRest (nextVid + 1) (Or.inl (by omega)), hEnv2Tr]
        simp [lookupAll, hTrPres, hLuRest]

theorem emitChunkedTransposeC4DCore_wf (baseName : String) (inVid c w nextVid : Nat)
    (avail : List Nat) (hc : 0 < c) (hw : 0 < w)
    (hAvailLt : ∀ u : Nat, u ∈ avail → u < nextVid) (hInMem : inVid ∈ avail) :
    let res := emitChunkedTransposeC4DCore baseName inVid c w nextVid
    nextVid ≤ res.1 ∧
    nextVid ≤ res.2.1 ∧ res.2.1 < res.1 ∧
    res.2.1 ∈ res.2.2.flatMap IRNode.outputIds ∧
    (∀ v : Nat, v ∈ res.2.2.flatMap IRNode.outputIds → nextVid ≤ v ∧ v < res.1) ∧
    NodesValid avail res.2.2 := by
  unfold emitChunkedTransposeC4DCore
  by_cases hle : c ≤ 128
  · simp only [hle, ↓reduceIte]
    have hV : NodesValid avail [{
        name := baseName
        op := .transpose #[0, 3, 2, 1]
        inputs := #[inVid]
        outputs := #[(nextVid, { shape := #[1, w, 1, c], dtype := .fp16 })]
      }] := by
      refine nodesValid_single (by simp [IRNode.outputIds]) (fun v hv hav => ?_) (fun v hv => ?_) (fun o ho d hd => ?_)
      · simp [IRNode.outputIds] at hv; subst hv; exact absurd (hAvailLt _ hav) (Nat.lt_irrefl _)
      · simp at hv; subst hv; exact hInMem
      · simp at ho; subst ho
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> omega
    refine ⟨Nat.le_succ nextVid, Nat.le_refl nextVid, Nat.lt_succ_self nextVid, by simp [IRNode.outputIds], fun v hv => ?_, hV⟩
    simp [IRNode.outputIds] at hv
    subst hv; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  · simp only [hle, ↓reduceIte]
    have hCh := emitChunkedTransposeC4DChunksCore_wf baseName inVid c w hc hw c 0 nextVid avail hAvailLt hInMem
    cases hResEq : emitChunkedTransposeC4DChunksCore baseName inVid c w c 0 nextVid with
    | mk nv1 rest =>
    cases rest with | mk chunkVids chunkNds =>
    rw [hResEq] at hCh
    dsimp only at hCh ⊢
    rcases hCh with ⟨hLe1, hVids, hOutRange, hValidCh⟩
    have hCatValid : NodesValid (avail ++ chunkNds.flatMap IRNode.outputIds) [{
        name := baseName
        op := .concat 3
        inputs := chunkVids.toArray
        outputs := #[(nv1, { shape := #[1, w, 1, c], dtype := .fp16 })]
      }] := by
      refine nodesValid_single (by simp [IRNode.outputIds]) (fun v hv hav => ?_) (fun v hv => ?_) (fun o ho d hd => ?_)
      · simp [IRNode.outputIds] at hv; subst hv
        rcases List.mem_append.mp hav with hA | hB
        · have := hAvailLt _ hA; omega
        · have := (hOutRange _ hB).2; omega
      · exact List.mem_append_right _ (hVids v hv).2.2
      · simp at ho; subst ho
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> omega
    refine ⟨by omega, hLe1, Nat.lt_succ_self nv1, ?_, fun v hv => ?_, nodesValid_append hValidCh hCatValid⟩
    · simp [List.flatMap_append, IRNode.outputIds]
    · rw [List.flatMap_append, List.mem_append] at hv
      rcases hv with h1 | h2
      · have := hOutRange v h1; exact ⟨by omega, by omega⟩
      · simp [IRNode.outputIds] at h2
        subst h2; exact ⟨by omega, by omega⟩

theorem emitChunkedTransposeC4DCore_eval {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) (baseName : String) (inVid c w nextVid : Nat)
    (env : Env CoreQuantScalar) {tIn : TensorVal CoreQuantScalar}
    (hc : 0 < c) (hw : 0 < w) (htSh : tIn.shape = [1, c, 1, w])
    (hInLt : inVid < nextVid) (hEnvIn : env inVid = some tIn) :
    let res := emitChunkedTransposeC4DCore baseName inVid c w nextVid
    ∃ env' tOut,
      evalNodes sem env res.2.2 = some env' ∧
      (∀ v : Nat, v < nextVid ∨ res.1 ≤ v → env' v = env v) ∧
      env' res.2.1 = some tOut ∧
      Tr0321Rel w c tIn tOut := by
  unfold emitChunkedTransposeC4DCore
  by_cases hle : c ≤ 128
  · simp only [hle, ↓reduceIte]
    obtain ⟨tOut, hTr, hRel⟩ := evalTranspose_0321_rel hc hw tIn htSh
    let env' := bindOutputs env [(nextVid, { shape := #[1, w, 1, c], dtype := .fp16 })] [tOut]
    have hEv : evalNode sem env {
        name := baseName
        op := .transpose #[0, 3, 2, 1]
        inputs := #[inVid]
        outputs := #[(nextVid, { shape := #[1, w, 1, c], dtype := .fp16 })]
      } = some env' := by
      refine evalNode_single (inVals := [tIn]) rfl (by simp [lookupAll, hEnvIn]) ?_ (by simpa using hRel.2.2.2.1)
      rw [hsem.viewLaw.transpose_law _ _ _ _ rfl, hTr]; rfl
    refine ⟨env', tOut, by simp [evalNodes, hEv], fun v hv => ?_, bindOutputs_single_self .., hRel⟩
    dsimp only [env']
    exact bindOutputs_single_ne _ nextVid _ _ (by omega)
  · simp only [hle, ↓reduceIte]
    have hCh := emitChunkedTransposeC4DChunksCore_eval hsem baseName inVid c w hc hw htSh c 0 nextVid env
      (Nat.zero_le c) (by omega) hInLt hEnvIn
    have hWfCh := emitChunkedTransposeC4DChunksCore_wf baseName inVid c w hc hw c 0 nextVid [inVid]
      (fun u hu => by simp at hu; subst hu; omega) (List.mem_singleton.mpr rfl)
    cases hResEq : emitChunkedTransposeC4DChunksCore baseName inVid c w c 0 nextVid with
    | mk nv1 rest =>
    cases rest with | mk chunkVids chunkNds =>
    rw [hResEq] at hCh hWfCh
    dsimp only at hCh hWfCh ⊢
    obtain ⟨env1, ts, hEvCh, hPresCh, hLuCh, hContig⟩ := hCh
    have hLe1 : nextVid ≤ nv1 := hWfCh.1
    cases hts : ts with
    | nil =>
      rw [hts] at hContig
      cases hContig; omega
    | cons t0 rest =>
      rw [hts] at hContig hLuCh
      obtain ⟨tCat, hCat, hRel⟩ := evalConcat_w3_contigTrChunks hw hc htSh hContig
      let env' := bindOutputs env1 [(nv1, { shape := #[1, w, 1, c], dtype := .fp16 })] [tCat]
      have hEvCat : evalNode sem env1 {
          name := baseName
          op := .concat 3
          inputs := chunkVids.toArray
          outputs := #[(nv1, { shape := #[1, w, 1, c], dtype := .fp16 })]
        } = some env' := by
        refine evalNode_single (inVals := t0 :: rest) rfl (by simpa using hLuCh) ?_ (by simpa using hRel.2.2.2.1)
        rw [hsem.viewLaw.concat_law _ _ _ _ rfl, hCat]; rfl
      refine ⟨env', tCat, ?_, fun v hv => ?_, bindOutputs_single_self .., hRel⟩
      · rw [evalNodes_append, hEvCh]; simp [evalNodes, hEvCat]
      · dsimp only [env']
        rw [bindOutputs_single_ne _ nv1 _ _ (by omega)]
        exact hPresCh v (by omega)

theorem emit3DToCF_wf (baseName : String) (inVid s d nextVid : Nat)
    (avail : List Nat) (hs : 0 < s) (hd : 0 < d)
    (hAvailLt : ∀ u : Nat, u ∈ avail → u < nextVid) (hInMem : inVid ∈ avail) :
    let res := emit3DToCF baseName inVid s d nextVid
    nextVid ≤ res.1 ∧
    nextVid ≤ res.2.1 ∧ res.2.1 < res.1 ∧
    res.2.1 ∈ res.2.2.flatMap IRNode.outputIds ∧
    (∀ v : Nat, v ∈ res.2.2.flatMap IRNode.outputIds → nextVid ≤ v ∧ v < res.1) ∧
    NodesValid avail res.2.2 := by
  unfold emit3DToCF
  let rNode : IRNode CoreOp := {
    name := s!"{baseName}_in4d"
    op := .reshape #[1, s, 1, d]
    inputs := #[inVid]
    outputs := #[(nextVid, { shape := #[1, s, 1, d], dtype := .fp16 })]
  }
  have hRValid : NodesValid avail [rNode] := by
    refine nodesValid_single (by simp [rNode, IRNode.outputIds]) (fun v hv hav => ?_) (fun v hv => ?_) (fun o ho d' hd' => ?_)
    · simp [rNode, IRNode.outputIds] at hv; subst hv; exact absurd (hAvailLt _ hav) (Nat.lt_irrefl _)
    · simp [rNode] at hv; subst hv; exact hInMem
    · simp [rNode] at ho; subst ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
      rcases hd' with rfl | rfl | rfl | rfl <;> omega
  have hAvail1 : ∀ u : Nat, u ∈ avail ++ [rNode].flatMap IRNode.outputIds → u < nextVid + 1 := by
    intro u hu
    rcases List.mem_append.mp hu with hA | hR
    · exact Nat.lt_trans (hAvailLt u hA) (by omega)
    · simp [rNode, IRNode.outputIds] at hR; subst hR; omega
  have hTr := emitChunkedTransposeC4DCore_wf s!"{baseName}_intr" nextVid s d (nextVid + 1)
    (avail ++ [rNode].flatMap IRNode.outputIds) hs hd hAvail1
    (List.mem_append_right _ (by simp [rNode, IRNode.outputIds]))
  dsimp only
  cases hTrEq : emitChunkedTransposeC4DCore s!"{baseName}_intr" nextVid s d (nextVid + 1) with
  | mk nv1 rest =>
  cases rest with | mk vCF trNds =>
  rw [hTrEq] at hTr
  dsimp only at hTr ⊢
  rcases hTr with ⟨hLe1, hCfLo, hCfHi, hCfMem, hOutRange, hTrValid⟩
  refine ⟨by omega, by omega, hCfHi, ?_, fun v hv => ?_, nodesValid_append hRValid hTrValid⟩
  · rw [List.flatMap_cons, List.mem_append]; exact Or.inr hCfMem
  · rw [List.flatMap_cons, List.mem_append] at hv
    rcases hv with hR | hvRest
    · simp [IRNode.outputIds] at hR; subst hR; exact ⟨by omega, by omega⟩
    · have := hOutRange v hvRest; exact ⟨by omega, by omega⟩

theorem emit3DToCF_eval {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) (baseName : String) (inVid s d nextVid : Nat)
    (env : Env CoreQuantScalar) {tIn : TensorVal CoreQuantScalar}
    (hs : 0 < s) (hd : 0 < d) (htSh : tIn.shape = [1, s, d])
    (hInLt : inVid < nextVid) (hEnvIn : env inVid = some tIn) :
    let res := emit3DToCF baseName inVid s d nextVid
    ∃ env' tCF,
      evalNodes sem env res.2.2 = some env' ∧
      (∀ v : Nat, v < nextVid ∨ res.1 ≤ v → env' v = env v) ∧
      env' res.2.1 = some tCF ∧
      SDCFRel s d tIn tCF := by
  unfold emit3DToCF
  have hProd : shapeProd (#[1, s, 1, d] : Array Nat).toList = shapeProd tIn.shape := by
    rw [htSh]; simp [shapeProd]
  have hPos : (#[1, s, 1, d] : Array Nat).all (· > 0) = true := by
    rw [← Array.all_toList]; simp [hs, hd]
  let t4d : TensorVal CoreQuantScalar :=
    { shape := [1, s, 1, d], data := fun i => tIn.data ⟨i.val, hProd ▸ i.isLt⟩ }
  have hRsh : evalReshape #[1, s, 1, d] tIn = some t4d := by
    unfold evalReshape
    rw [dite_eq_left hProd, ite_eq_left hPos]
  let env1 := bindOutputs env [(nextVid, { shape := #[1, s, 1, d], dtype := .fp16 })] [t4d]
  have hEvR : evalNode sem env {
      name := s!"{baseName}_in4d"
      op := .reshape #[1, s, 1, d]
      inputs := #[inVid]
      outputs := #[(nextVid, { shape := #[1, s, 1, d], dtype := .fp16 })]
    } = some env1 := by
    refine evalNode_single (inVals := [tIn]) rfl (by simp [lookupAll, hEnvIn]) ?_ rfl
    rw [hsem.viewLaw.reshape_law _ _ _ _ rfl, hRsh]; rfl
  have hTr := emitChunkedTransposeC4DCore_eval hsem s!"{baseName}_intr" nextVid s d (nextVid + 1)
    env1 hs hd rfl (by omega) (bindOutputs_single_self ..)
  have hWfTr := emitChunkedTransposeC4DCore_wf s!"{baseName}_intr" nextVid s d (nextVid + 1) [nextVid]
    hs hd (fun u hu => by simp at hu; subst hu; omega) (List.mem_singleton.mpr rfl)
  dsimp only
  cases hTrEq : emitChunkedTransposeC4DCore s!"{baseName}_intr" nextVid s d (nextVid + 1) with
  | mk nv1 rest =>
  cases rest with | mk vCF trNds =>
  rw [hTrEq] at hTr hWfTr
  dsimp only at hTr hWfTr ⊢
  obtain ⟨env', tCF, hEvTr, hPresTr, hEnvCf, hTrRel⟩ := hTr
  have hLe1 : nextVid + 1 ≤ nv1 := hWfTr.1
  refine ⟨env', tCF, by simp only [evalNodes, hEvR]; exact hEvTr, fun v hv => ?_, hEnvCf, ?_⟩
  · rw [hPresTr v (by omega)]
    dsimp only [env1]
    exact bindOutputs_single_ne _ nextVid _ _ (by omega)
  · obtain ⟨_, _, _, hCFSh, hTrData⟩ := hTrRel
    refine ⟨hs, hd, htSh, hCFSh, fun si di hsi hdi h1 h2 => ?_⟩
    have h4Idx : si * d + di < shapeProd t4d.shape := by
      rw [show t4d.shape = [1, s, 1, d] from rfl, shapeProd_1_a_1_b]; exact mul_add_lt_mul hsi hdi
    have hEq := hTrData di si hdi hsi h1 h4Idx
    simpa [t4d] using hEq

theorem emitCFTo3D_wf (baseName : String) (inCFVid f s outVid nextVid : Nat)
    (avail : List Nat) (hf : 0 < f) (hs : 0 < s)
    (hAvailLt : ∀ u : Nat, u ∈ avail → u < nextVid) (hInMem : inCFVid ∈ avail)
    (hOutNotAvail : outVid ∉ avail) (hOutLt : outVid < nextVid) :
    let res := emitCFTo3D baseName inCFVid f s outVid nextVid
    nextVid ≤ res.1 ∧
    outVid ∈ res.2.flatMap IRNode.outputIds ∧
    (∀ v : Nat, v ∈ res.2.flatMap IRNode.outputIds → v = outVid ∨ (nextVid ≤ v ∧ v < res.1)) ∧
    NodesValid avail res.2 := by
  unfold emitCFTo3D
  have hTr := emitChunkedTransposeC4DCore_wf s!"{baseName}_outtr" inCFVid f s nextVid avail hf hs hAvailLt hInMem
  dsimp only
  cases hTrEq : emitChunkedTransposeC4DCore s!"{baseName}_outtr" inCFVid f s nextVid with
  | mk nv1 rest =>
  cases rest with | mk vTr trNds =>
  rw [hTrEq] at hTr
  dsimp only at hTr ⊢
  rcases hTr with ⟨hLe1, hVTrLo, hVTrHi, hVTrMem, hOutRange, hTrValid⟩
  have hRValid : NodesValid (avail ++ trNds.flatMap IRNode.outputIds) [{
      name := baseName
      op := .reshape #[1, s, f]
      inputs := #[vTr]
      outputs := #[(outVid, { shape := #[1, s, f], dtype := .fp16 })]
    }] := by
    refine nodesValid_single (by simp [IRNode.outputIds]) (fun v hv hav => ?_) (fun v hv => ?_) (fun o ho d hd => ?_)
    · simp [IRNode.outputIds] at hv; subst hv
      rcases List.mem_append.mp hav with hA | hB
      · exact hOutNotAvail hA
      · have := (hOutRange _ hB).1; omega
    · simp at hv; subst hv
      exact List.mem_append_right _ hVTrMem
    · simp at ho; subst ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> omega
  refine ⟨hLe1, ?_, fun v hv => ?_, nodesValid_append hTrValid hRValid⟩
  · simp [List.flatMap_append, IRNode.outputIds]
  · rw [List.flatMap_append, List.mem_append] at hv
    rcases hv with h1 | h2
    · exact Or.inr (hOutRange v h1)
    · simp [IRNode.outputIds] at h2
      exact Or.inl h2

theorem emitCFTo3D_eval {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) (baseName : String) (inCFVid f s outVid nextVid : Nat)
    (env : Env CoreQuantScalar) {tCF : TensorVal CoreQuantScalar}
    (hf : 0 < f) (hs : 0 < s) (htSh : tCF.shape = [1, f, 1, s])
    (hInLt : inCFVid < nextVid) (hEnvIn : env inCFVid = some tCF) :
    let res := emitCFTo3D baseName inCFVid f s outVid nextVid
    ∃ env' tOut,
      evalNodes sem env res.2 = some env' ∧
      (∀ v : Nat, (v < nextVid ∨ res.1 ≤ v) → v ≠ outVid → env' v = env v) ∧
      env' outVid = some tOut ∧
      SDCFRel s f tOut tCF := by
  unfold emitCFTo3D
  have hTr := emitChunkedTransposeC4DCore_eval hsem s!"{baseName}_outtr" inCFVid f s nextVid env hf hs htSh hInLt hEnvIn
  dsimp only
  cases hTrEq : emitChunkedTransposeC4DCore s!"{baseName}_outtr" inCFVid f s nextVid with
  | mk nv1 rest =>
  cases rest with | mk vTr trNds =>
  rw [hTrEq] at hTr
  dsimp only at hTr ⊢
  obtain ⟨env1, t4t, hEvTr, hPresTr, hEnvTr, hTrRel⟩ := hTr
  have hProd : shapeProd (#[1, s, f] : Array Nat).toList = shapeProd t4t.shape := by
    rw [hTrRel.2.2.2.1]; simp [shapeProd]
  have hPos : (#[1, s, f] : Array Nat).all (· > 0) = true := by
    rw [← Array.all_toList]; simp [hs, hf]
  let tOut : TensorVal CoreQuantScalar :=
    { shape := [1, s, f], data := fun i => t4t.data ⟨i.val, hProd ▸ i.isLt⟩ }
  have hRsh : evalReshape #[1, s, f] t4t = some tOut := by
    unfold evalReshape
    rw [dite_eq_left hProd, ite_eq_left hPos]
  let env' := bindOutputs env1 [(outVid, { shape := #[1, s, f], dtype := .fp16 })] [tOut]
  have hEvR : evalNode sem env1 {
      name := baseName
      op := .reshape #[1, s, f]
      inputs := #[vTr]
      outputs := #[(outVid, { shape := #[1, s, f], dtype := .fp16 })]
    } = some env' := by
    refine evalNode_single (inVals := [t4t]) rfl (by simp [lookupAll, hEnvTr]) ?_ rfl
    rw [hsem.viewLaw.reshape_law _ _ _ _ rfl, hRsh]; rfl
  refine ⟨env', tOut, ?_, fun v hv hne => ?_, bindOutputs_single_self .., evalReshape_sd_of_tr0321 hTrRel hRsh⟩
  · rw [evalNodes_append, hEvTr]; simp [evalNodes, hEvR]
  · dsimp only [env']
    rw [bindOutputs_single_ne _ _ _ _ hne]
    exact hPresTr v hv

end Vane.Proofs
