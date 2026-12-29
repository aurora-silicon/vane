module

import Vane.Proofs.E2E.SimTensorOpsHelpers.Const
import Vane.Proofs.E2E.SimTensorOpsHelpers.Bridged
public import Vane.Proofs.E2E.SimTensorOpsHelpers.ConcatGeneral
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimHelpers.LookupConcat
import Vane.Proofs.CoreToHwx.Common.Fp16Lift
public section

/-!
# 2D `Concat` Lifting (`Vane.Proofs.E2E.SimTensorOpsHelpers.Concat2D`)

2D concat lifting, shape conversion helpers, and `prepareConcat2DInputs_sim`. Split from `Vane.Proofs.E2E.SimTensorOpsHelpers`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Pool
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

theorem prepareConcat2DInputs_sim
    {baseName : String} {inits : List OnnxInitSpec} {nextVid nv1 : Nat}
    {named : List (String × ValueId × List Nat × Bool)}
    {prepVids : List ValueId} {prepNds : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    {ts : List (TensorVal UInt16)}
    (hPrep : prepareConcat2DInputs baseName inits nextVid named = .ok (nv1, prepVids, prepNds))
    (hLen : named.length = ts.length)
    (hAt : ∀ (i : Nat) (hi : i < named.length),
      let (nm, vid, sh, isC) := named[i]'hi
      let tv := ts[i]'(hLen ▸ hi)
      vid < nextVid ∧
      onnxValEnvLookup envOnnx nm = some tv ∧
      envCore vid = some (liftFp16Tensor (if isC then tv else liftOnnxToCoreTensorVal tv)) ∧
      tv.shape = sh ∧
      sh.length = 2 ∧
      sh.all (· > 0) = true)
    (hInit : InitEnvMatch inits envOnnx) :
    ∃ (envMid : Env CoreQuantScalar) (ts' : List (TensorVal UInt16)),
      nextVid ≤ nv1 ∧
      (∀ nd ∈ prepNds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore prepNds = some envMid ∧
      lookupAll envMid prepVids = some (ts'.map liftFp16Tensor) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, nv1 ≤ v → envMid v = envCore v) ∧
      PairwiseRel (fun t t' =>
        ∃ r c, 0 < r ∧ 0 < c ∧ t.shape = [r, c] ∧ t'.shape = [1, r, c] ∧
          ∀ (i : Nat) (h1 : i < shapeProd t.shape) (h2 : i < shapeProd t'.shape),
            t.data ⟨i, h1⟩ = t'.data ⟨i, h2⟩) ts ts' := by
  induction named generalizing ts nextVid nv1 prepVids prepNds envCore with
  | nil =>
    cases ts with
    | cons _ _ => simp at hLen
    | nil =>
      unfold prepareConcat2DInputs at hPrep; cases hPrep
      exact ⟨envCore, [], Nat.le_refl _, (fun _ h => by cases h), rfl, rfl,
        (fun _ _ => rfl), (fun _ _ => rfl), PairwiseRel.nil⟩
  | cons entry rest ih =>
    cases ts with
    | nil => simp at hLen
    | cons tv0 tsRest =>
      rcases entry with ⟨nm, vid, sh, isC⟩
      have h0 := hAt 0 (Nat.zero_lt_succ _)
      simp only [List.getElem_cons_zero] at h0
      rcases h0 with ⟨hVidLt, hOnnx0, hCore0, hSh0, hLen2, hPos0⟩
      unfold prepareConcat2DInputs at hPrep
      obtain ⟨⟨nvStep, v1, sh3, nds1⟩, hLift1, hRestBind⟩ := except_bind_ok hPrep
      obtain ⟨⟨nv2, vidsRest, ndsRest⟩, hRestPrep, hPure⟩ := except_bind_ok hRestBind
      cases hPure
      obtain ⟨env1, hLe1, hV1Lt, hSh3Eq, hNoLut1, hEval1, hEnv1V1, hFrLo1, hFrHi1⟩ :=
        liftBinaryOperand2D_sim hLift1 hVidLt hOnnx0 hCore0 hSh0 hInit hPos0
      cases hSh : sh with
      | nil => rw [hSh] at hLen2; cases hLen2
      | cons r0 rRest =>
        cases rRest with
        | nil => rw [hSh] at hLen2; cases hLen2
        | cons c0 rTail =>
          cases rTail with
          | cons _ _ => rw [hSh] at hLen2; cases hLen2
          | nil =>
            rw [hSh] at hSh0 hPos0
            have hr0 : 0 < r0 := by simp at hPos0; exact hPos0.1
            have hc0 : 0 < c0 := by simp at hPos0; exact hPos0.2
            have hAtRest : ∀ (i : Nat) (hi : i < rest.length),
                let (nm, vid, sh, isC) := rest[i]'hi
                let tv := tsRest[i]'(Nat.succ.inj hLen ▸ hi)
                vid < nvStep ∧
                onnxValEnvLookup envOnnx nm = some tv ∧
                env1 vid = some (liftFp16Tensor (if isC then tv else liftOnnxToCoreTensorVal tv)) ∧
                tv.shape = sh ∧ sh.length = 2 ∧ sh.all (· > 0) = true := by
              intro i hi
              have hI := hAt (i + 1) (Nat.succ_lt_succ hi)
              simp only [List.getElem_cons_succ] at hI
              rcases hEntry : rest[i]'hi with ⟨nm', vid', sh', isC'⟩
              simp only [hEntry] at hI ⊢
              rcases hI with ⟨hV, hO, hC, hS, hL2, hP⟩
              refine ⟨Nat.lt_of_lt_of_le hV hLe1, hO, ?_, hS, hL2, hP⟩
              rw [hFrLo1 _ hV]; exact hC
            obtain ⟨envMid, tsRest', hLe2, hNoLut2, hEval2, hLu2, hFrLo2, hFrHi2, hForall2⟩ :=
              ih hRestPrep (Nat.succ.inj hLen) hAtRest
            have hLiftedSh : (liftOnnxTensorVal2DTo3D tv0).shape = [1, r0, c0] := by
              unfold liftOnnxTensorVal2DTo3D; split
              · rename_i m' k' heq
                have := hSh0.symm.trans heq
                rcases List.cons.inj this with ⟨rfl, h2⟩
                rcases List.cons.inj h2 with ⟨rfl, _⟩
                rfl
              · rename_i hne; exact absurd hSh0 (hne r0 c0)
            refine ⟨envMid, liftOnnxTensorVal2DTo3D tv0 :: tsRest', Nat.le_trans hLe1 hLe2,
              (fun nd hnd a => by
                rcases List.mem_append.mp hnd with h1 | h2
                · exact hNoLut1 nd h1 a
                · exact hNoLut2 nd h2 a),
              by rw [evalNodes_append, hEval1]; exact hEval2,
              ?_,
              (fun v hv => (hFrLo2 v (Nat.lt_of_lt_of_le hv hLe1)).trans (hFrLo1 v hv)),
              (fun v hv => (hFrHi2 v hv).trans (hFrHi1 v (Nat.le_trans hLe2 hv))),
              PairwiseRel.cons ⟨r0, c0, hr0, hc0, hSh0, hLiftedSh, fun i h1 h2 =>
                (liftOnnxTensorVal2DTo3D_data tv0 hSh0 i h2 h1).symm⟩ hForall2⟩
            simp only [lookupAll, List.map_cons]
            rw [hFrLo2 v1 hV1Lt, hEnv1V1, hLu2]

private theorem concatLookup_2d_corresp (ax coord : Nat) (hAx : ax < 2)
    (ts ts' : List (TensorVal UInt16))
    (hCorresp : PairwiseRel (fun t t' =>
      ∃ r c, 0 < r ∧ 0 < c ∧ t.shape = [r, c] ∧ t'.shape = [1, r, c] ∧
        ∀ (i : Nat) (h1 : i < shapeProd t.shape) (h2 : i < shapeProd t'.shape),
          t.data ⟨i, h1⟩ = t'.data ⟨i, h2⟩) ts ts') :
    (concatLookup ax ts coord = none ∧ concatLookup (ax + 1) ts' coord = none) ∨
    (∃ t t' loc r c,
      concatLookup ax ts coord = some (t, loc) ∧
      concatLookup (ax + 1) ts' coord = some (t', loc) ∧
      loc < (if ax = 0 then r else c) ∧
      t.shape = [r, c] ∧ t'.shape = [1, r, c] ∧
      ∀ (i : Nat) (h1 : i < shapeProd t.shape) (h2 : i < shapeProd t'.shape),
        t.data ⟨i, h1⟩ = t'.data ⟨i, h2⟩) := by
  induction hCorresp generalizing coord with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons hHead _ ih =>
    rcases hHead with ⟨r, c, hr, hc, hSh, hSh', hData⟩
    unfold concatLookup
    have hD : (List.getD [r, c] ax 0 : Nat) = (if ax = 0 then r else c) ∧
        (List.getD [1, r, c] (ax + 1) 0 : Nat) = (if ax = 0 then r else c) := by
      match ax with | 0 => simp | 1 => simp
    rw [hSh, hSh', hD.1, hD.2]
    by_cases hLt : coord < (if ax = 0 then r else c)
    · simp only [hLt, ↓reduceIte]
      exact Or.inr ⟨_, _, coord, r, c, rfl, rfl, hLt, hSh, hSh', hData⟩
    · simp only [hLt, ↓reduceIte]
      exact ih (coord - (if ax = 0 then r else c))

theorem shapeProd_onnxShapeToCoreShape (sh : List Nat) :
    shapeProd (onnxShapeToCoreShape sh) = shapeProd sh := by
  unfold onnxShapeToCoreShape
  match sh with
  | [m, k] => by_cases hm : m >= 2 <;> by_cases hk : k >= 1 <;> simp [hm, hk, shapeProd]
  | [] | [_] | _ :: _ :: _ :: _ => rfl

theorem onnxShapeToCoreShape_all_pos {sh : List Nat} (hPos : sh.all (· > 0) = true) :
    (onnxShapeToCoreShape sh).all (· > 0) = true := by
  unfold onnxShapeToCoreShape
  match sh with
  | [m, k] =>
    by_cases hm : m >= 2
    · by_cases hk : k >= 1
      · simp [hm, hk, show 0 < m by omega, show 0 < k by omega]
      · simpa [show ¬(m ≥ 2 ∧ k ≥ 1) by omega] using hPos
    · simpa [show ¬(m ≥ 2 ∧ k ≥ 1) by omega] using hPos
  | [] | [_] | _ :: _ :: _ :: _ => exact hPos

theorem liftOnnxToCoreTensorVal_data (x : TensorVal UInt16)
    (i : Nat) (h1 : i < shapeProd (liftOnnxToCoreTensorVal x).shape) (h2 : i < shapeProd x.shape) :
    (liftOnnxToCoreTensorVal x).data ⟨i, h1⟩ = x.data ⟨i, h2⟩ := rfl

theorem evalConcat_2d_lift_eq (ax m k : Nat) (hAx : ax < 2) (hm : 2 ≤ m) (hk : 0 < k)
    (ts ts' : List (TensorVal UInt16))
    (hNe : ts ≠ [])
    (hCorresp : PairwiseRel (fun t t' =>
      ∃ r c, 0 < r ∧ 0 < c ∧ t.shape = [r, c] ∧ t'.shape = [1, r, c] ∧
        ∀ (i : Nat) (h1 : i < shapeProd t.shape) (h2 : i < shapeProd t'.shape),
          t.data ⟨i, h1⟩ = t'.data ⟨i, h2⟩) ts ts')
    (y : TensorVal UInt16)
    (hCat : evalConcat ax ts = some y)
    (hYSh : y.shape = [m, k]) :
    evalConcat (ax + 1) ts' = some (liftOnnxToCoreTensorVal y) := by
  have hAx01 : ax = 0 ∨ ax = 1 := by omega
  have hSumEq : ∀ (ls ls' : List (TensorVal UInt16)) (acc : Nat),
      PairwiseRel (fun t t' => ∃ r c, 0 < r ∧ 0 < c ∧ t.shape = [r, c] ∧ t'.shape = [1, r, c] ∧
        ∀ (i : Nat) (h1 : i < shapeProd t.shape) (h2 : i < shapeProd t'.shape),
          t.data ⟨i, h1⟩ = t'.data ⟨i, h2⟩) ls ls' →
      ls'.foldl (fun a t => a + t.shape.getD (ax + 1) 0) acc =
        ls.foldl (fun a t => a + t.shape.getD ax 0) acc := by
    intro ls ls' acc hF
    induction hF generalizing acc with
    | nil => rfl
    | cons hH _ ih =>
      rcases hH with ⟨r, c, _, _, hS, hS', _⟩
      have hG : ([1, r, c] : List Nat).getD (ax + 1) 0 = ([r, c] : List Nat).getD ax 0 := by
        rcases hAx01 with rfl | rfl <;> rfl
      simp only [List.foldl_cons, hS, hS', hG]; exact ih _
  cases hCorresp with
  | nil => exact absurd rfl hNe
  | @cons t0 t0' rest rest' hHead hTail =>
    rcases hHead with ⟨r0, c0, hr0, hc0, hSh0, hSh0', hData0⟩
    have hCat' := hCat
    unfold evalConcat at hCat'
    have hCond0 : (decide (ax ≥ t0.shape.length) || !t0.shape.all (· > 0)) = false := by
      rw [hSh0]; simp [hr0, hc0, show ¬(ax ≥ 2) by omega]
    have hN0Pos : 0 < shapeProd t0.shape := by rw [hSh0]; simp [shapeProd, hr0, hc0]
    have hCompat : ((t0 :: rest).all fun t =>
        t.shape.length == t0.shape.length && t.shape.all (· > 0) &&
        (List.range t0.shape.length).all fun i => i == ax || t.shape.getD i 0 == t0.shape.getD i 0) = true := by
      cases h : ((t0 :: rest).all fun t =>
          t.shape.length == t0.shape.length && t.shape.all (· > 0) &&
          (List.range t0.shape.length).all fun i => i == ax || t.shape.getD i 0 == t0.shape.getD i 0)
      · simp only [hCond0, Bool.false_eq_true, ↓reduceIte, h, Bool.not_false, ↓reduceIte] at hCat'
        cases hCat'
      · rfl
    simp only [hCond0, Bool.false_eq_true, ↓reduceIte, hCompat, Bool.not_true, dite_eq_left hN0Pos, Option.some.injEq] at hCat'
    have hCond1 : (decide (ax + 1 ≥ t0'.shape.length) || !t0'.shape.all (· > 0)) = false := by
      rw [hSh0']; simp [hr0, hc0, show ¬(ax + 1 ≥ 3) by omega]
    have hN0Pos' : 0 < shapeProd t0'.shape := by rw [hSh0']; simp [shapeProd, hr0, hc0]
    have hCompat' : ((t0' :: rest').all fun t' =>
        t'.shape.length == t0'.shape.length && t'.shape.all (· > 0) &&
        (List.range t0'.shape.length).all fun i => i == ax + 1 || t'.shape.getD i 0 == t0'.shape.getD i 0) = true := by
      have hPair : ∀ (ls ls' : List (TensorVal UInt16)),
          PairwiseRel (fun a b => ∃ r c, 0 < r ∧ 0 < c ∧ a.shape = [r, c] ∧ b.shape = [1, r, c] ∧
            ∀ (i : Nat) (h1 : i < shapeProd a.shape) (h2 : i < shapeProd b.shape), a.data ⟨i, h1⟩ = b.data ⟨i, h2⟩) ls ls' →
          (ls.all fun t => t.shape.length == t0.shape.length && t.shape.all (· > 0) &&
            (List.range t0.shape.length).all fun i => i == ax || t.shape.getD i 0 == t0.shape.getD i 0) = true →
          (ls'.all fun t' => t'.shape.length == t0'.shape.length && t'.shape.all (· > 0) &&
            (List.range t0'.shape.length).all fun i => i == ax + 1 || t'.shape.getD i 0 == t0'.shape.getD i 0) = true := by
        intro ls ls' hF hA
        induction hF with
        | nil => rfl
        | cons hH _ ihF =>
          simp only [List.all_cons, Bool.and_eq_true] at hA ⊢
          refine ⟨?_, ihF hA.2⟩
          rcases hH with ⟨r, c, hr, hc, hS, hS', _⟩
          have hA1 := hA.1
          rw [hSh0, hS] at hA1
          rw [hSh0', hS']
          rcases hAx01 with rfl | rfl
          · simp [hr, hc, List.range, List.range.loop] at hA1 ⊢; exact hA1
          · simp [hr, hc, List.range, List.range.loop] at hA1 ⊢; exact hA1
      exact hPair (t0 :: rest) (t0' :: rest') (PairwiseRel.cons ⟨r0, c0, hr0, hc0, hSh0, hSh0', hData0⟩ hTail) hCompat
    have hOutSh0 : ((List.range t0.shape.length).map fun i =>
        if i == ax then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD ax 0) 0
        else t0.shape.getD i 0) = [m, k] := by
      have hY : y.shape = _ := congrArg TensorVal.shape hCat'.symm
      exact hY.symm.trans hYSh
    have hOutSh1 : ((List.range t0'.shape.length).map fun i =>
        if i == ax + 1 then (t0' :: rest').foldl (fun acc t => acc + t.shape.getD (ax + 1) 0) 0
        else t0'.shape.getD i 0) = [1, m, k] := by
      have hSum := hSumEq (t0 :: rest) (t0' :: rest') 0 (PairwiseRel.cons ⟨r0, c0, hr0, hc0, hSh0, hSh0', hData0⟩ hTail)
      rw [hSum, hSh0']
      rw [hSh0] at hOutSh0
      rcases hAx01 with rfl | rfl
      · simp [List.range, List.range.loop] at hOutSh0 ⊢; exact hOutSh0
      · simp [List.range, List.range.loop] at hOutSh0 ⊢; exact hOutSh0
    have hLiftY : (liftOnnxToCoreTensorVal y).shape = [1, m, k] := by
      rw [liftOnnxToCoreTensorVal_shape, hYSh]; simp [onnxShapeToCoreShape, hm, show 1 ≤ k by omega]
    unfold evalConcat
    simp only [hCond1, Bool.false_eq_true, ↓reduceIte, hCompat', Bool.not_true, dite_eq_left hN0Pos']
    apply congrArg some
    apply tensorVal_ext_u16 (hOutSh1.trans hLiftY.symm)
    intro i h1 h2
    have hLtY : i < shapeProd y.shape := by rw [hYSh]; simpa [hLiftY, shapeProd] using h2
    rw [liftOnnxToCoreTensorVal_data y i h2 hLtY]
    have hiLt : i < m * k := by rw [hOutSh1] at h1; simpa [shapeProd] using h1
    have hRowLt : i / k < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hColLt : i % k < k := Nat.mod_lt i hk
    have hUnf3 : unflatten [1, m, k] i = [0, i / k, i % k] := by
      simp [unflatten, shapeProd, Nat.div_eq_of_lt hiLt, Nat.mod_eq_of_lt hiLt]
    have hUnf2 : unflatten [m, k] i = [i / k, i % k] := by
      simp [unflatten, shapeProd]
    have hYData : y.data ⟨i, hLtY⟩ =
        (let outCoords := unflatten [m, k] i
         match concatLookup ax (t0 :: rest) (outCoords.getD ax 0) with
         | some (srcT, localAx) =>
           let inCoords := (List.range t0.shape.length).map fun j =>
             if j == ax then localAx else outCoords.getD j 0
           let fIdx := flatIndex srcT.shape inCoords
           if hlt : fIdx < shapeProd srcT.shape then srcT.data ⟨fIdx, hlt⟩ else t0.data ⟨0, hN0Pos⟩
         | none => t0.data ⟨0, hN0Pos⟩) := by
      have hCongr : ∀ (z : TensorVal UInt16) (hz : z = y) (h : i < shapeProd z.shape),
          y.data ⟨i, hLtY⟩ = z.data ⟨i, h⟩ := by rintro _ rfl _; rfl
      rw [hCongr _ hCat' (hCat'.symm ▸ hLtY)]
      dsimp only
      simp only [hOutSh0]
      cases concatLookup ax (t0 :: rest) ((unflatten [m, k] i).getD ax 0) with
      | none => rfl
      | some p => rcases p with ⟨srcT, localAx⟩; rfl
    rw [hYData]; dsimp only
    simp only [hOutSh1, hUnf3, hUnf2]
    have hCoord : ([0, i / k, i % k] : List Nat).getD (ax + 1) 0 = ([i / k, i % k] : List Nat).getD ax 0 := by
      rcases hAx01 with rfl | rfl <;> rfl
    rw [hCoord]
    have hCorrespAll := PairwiseRel.cons ⟨r0, c0, hr0, hc0, hSh0, hSh0', hData0⟩ hTail
    rcases concatLookup_2d_corresp ax (([i / k, i % k] : List Nat).getD ax 0) hAx (t0 :: rest) (t0' :: rest') hCorrespAll with
      ⟨hN0, hN1⟩ | ⟨tk, tk', loc, rk, ck, hS0, hS1, hLocLt, hSk, hSk', hDk⟩
    · rw [hN1, hN0]; exact (hData0 0 hN0Pos hN0Pos').symm
    · rw [hS1, hS0]; dsimp only
      have hMemK : tk ∈ t0 :: rest := concatLookup_mem hS0
      have hCompatK := (List.all_eq_true.mp hCompat) tk hMemK
      simp only [Bool.and_eq_true, beq_iff_eq] at hCompatK
      rcases hAx01 with rfl | rfl
      · have hCkEq : ck = k := by
          have h1' := (List.all_eq_true.mp hCompatK.2) 1 (by rw [hSh0]; simp)
          rw [hSh0, hSk] at h1'; simp at h1'
          rw [hSh0] at hOutSh0; simp [List.range, List.range.loop] at hOutSh0
          omega
        subst ck
        let coords3 := (List.range t0'.shape.length).map fun j =>
          if j == 1 then loc else ([0, i / k, i % k] : List Nat).getD j 0
        let coords2 := (List.range t0.shape.length).map fun j =>
          if j == 0 then loc else ([i / k, i % k] : List Nat).getD j 0
        have hFl3 : flatIndex tk'.shape coords3 = loc * k + i % k := by
          rw [hSk']; simp [coords3, hSh0', List.range, List.range.loop, flatIndex, shapeProd]
        have hFl2 : flatIndex tk.shape coords2 = loc * k + i % k := by
          rw [hSk]; simp [coords2, hSh0, List.range, List.range.loop, flatIndex, shapeProd]
        have hBnd : loc * k + i % k < rk * k := ProofHelpers.mul_add_lt_mul (by simpa using hLocLt) hColLt
        have hLt3 : flatIndex tk'.shape coords3 < shapeProd tk'.shape := by rw [hFl3, hSk']; simpa [shapeProd] using hBnd
        have hLt2 : flatIndex tk.shape coords2 < shapeProd tk.shape := by rw [hFl2, hSk]; simpa [shapeProd] using hBnd
        change (if hlt : flatIndex tk'.shape coords3 < shapeProd tk'.shape then tk'.data ⟨flatIndex tk'.shape coords3, hlt⟩ else _) =
               (if hlt : flatIndex tk.shape coords2 < shapeProd tk.shape then tk.data ⟨flatIndex tk.shape coords2, hlt⟩ else _)
        simp only [hLt3, hLt2, ↓reduceDIte]
        have hB3 : loc * k + i % k < shapeProd tk'.shape := by rw [hSk']; simpa [shapeProd] using hBnd
        have hB2 : loc * k + i % k < shapeProd tk.shape := by rw [hSk]; simpa [shapeProd] using hBnd
        have hE3 : (⟨flatIndex tk'.shape coords3, hLt3⟩ : Fin (shapeProd tk'.shape)) = ⟨loc * k + i % k, hB3⟩ := Fin.ext hFl3
        have hE2 : (⟨flatIndex tk.shape coords2, hLt2⟩ : Fin (shapeProd tk.shape)) = ⟨loc * k + i % k, hB2⟩ := Fin.ext hFl2
        rw [hE3, hE2]
        exact (hDk _ hB2 hB3).symm
      · have hRkEq : rk = m := by
          have h0' := (List.all_eq_true.mp hCompatK.2) 0 (by rw [hSh0]; simp)
          rw [hSh0, hSk] at h0'; simp at h0'
          rw [hSh0] at hOutSh0; simp [List.range, List.range.loop] at hOutSh0
          omega
        subst rk
        let coords3 := (List.range t0'.shape.length).map fun j =>
          if j == 2 then loc else ([0, i / k, i % k] : List Nat).getD j 0
        let coords2 := (List.range t0.shape.length).map fun j =>
          if j == 1 then loc else ([i / k, i % k] : List Nat).getD j 0
        have hFl3 : flatIndex tk'.shape coords3 = (i / k) * ck + loc := by
          rw [hSk']; simp [coords3, hSh0', List.range, List.range.loop, flatIndex, shapeProd]
        have hFl2 : flatIndex tk.shape coords2 = (i / k) * ck + loc := by
          rw [hSk]; simp [coords2, hSh0, List.range, List.range.loop, flatIndex, shapeProd]
        have hBnd : (i / k) * ck + loc < m * ck := ProofHelpers.mul_add_lt_mul hRowLt (by simpa using hLocLt)
        have hLt3 : flatIndex tk'.shape coords3 < shapeProd tk'.shape := by rw [hFl3, hSk']; simpa [shapeProd] using hBnd
        have hLt2 : flatIndex tk.shape coords2 < shapeProd tk.shape := by rw [hFl2, hSk]; simpa [shapeProd] using hBnd
        change (if hlt : flatIndex tk'.shape coords3 < shapeProd tk'.shape then tk'.data ⟨flatIndex tk'.shape coords3, hlt⟩ else _) =
               (if hlt : flatIndex tk.shape coords2 < shapeProd tk.shape then tk.data ⟨flatIndex tk.shape coords2, hlt⟩ else _)
        simp only [hLt3, hLt2, ↓reduceDIte]
        have hB3 : (i / k) * ck + loc < shapeProd tk'.shape := by rw [hSk']; simpa [shapeProd] using hBnd
        have hB2 : (i / k) * ck + loc < shapeProd tk.shape := by rw [hSk]; simpa [shapeProd] using hBnd
        have hE3 : (⟨flatIndex tk'.shape coords3, hLt3⟩ : Fin (shapeProd tk'.shape)) = ⟨(i / k) * ck + loc, hB3⟩ := Fin.ext hFl3
        have hE2 : (⟨flatIndex tk.shape coords2, hLt2⟩ : Fin (shapeProd tk.shape)) = ⟨(i / k) * ck + loc, hB2⟩ := Fin.ext hFl2
        rw [hE3, hE2]
        exact (hDk _ hB2 hB3).symm

-- ============================================================================
-- `Reshape`, `Transpose`, `Slice`, and `MatMul` Helpers
-- ============================================================================

end Vane.Proofs.E2E
