module

public import Vane.Proofs.E2E.SimExtendedHelpers.StateRel
import Vane.Proofs.E2E.SimHelpers.LookupConcat
import all Vane.Frontend.Lower
import Vane.Proofs.E2E.SimExtendedBase
import Vane.Proofs.E2E.SimTensorOpsHelpers.Const

public section

/-!
# Extended ONNX → CoreIR Simulation Helpers — `MaterializeCoords` (`Vane.Proofs.E2E.SimExtendedHelpers.MaterializeCoords`)

Lazy static-constant materialization simulation and 4D coordinate arithmetic helpers; second submodule of `Vane.Proofs.E2E.SimExtendedHelpers`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine

-- ============================================================================
-- 3. Lazy Static-Constant Materialization Simulation
-- ============================================================================

theorem materializeStaticToMp_sim
    {st st' : LowerState} {nds : List (IRNode CoreOp)}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar} {name : String}
    (hMat : materializeStaticToMp st name = (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    ∃ envCore' : Env CoreQuantScalar,
      st.nextVid ≤ st'.nextVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some envCore' ∧
      (∀ v, v < st.nextVid → envCore' v = envCore v) ∧
      LowerStateRel st' evalSt envCore' ∧
      (AllNonNaNExt st evalSt → AllNonNaNExt st' evalSt) := by
  have hNoop : st' = st ∧ nds = [] →
      ∃ envCore' : Env CoreQuantScalar,
        st.nextVid ≤ st'.nextVid ∧
        (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
        evalNodes onnxCoreQuantSem envCore nds = some envCore' ∧
        (∀ v, v < st.nextVid → envCore' v = envCore v) ∧
        LowerStateRel st' evalSt envCore' ∧
        (AllNonNaNExt st evalSt → AllNonNaNExt st' evalSt) := by
    rintro ⟨rfl, rfl⟩
    exact ⟨envCore, Nat.le_refl _, (fun _ h => by cases h), rfl, (fun _ _ => rfl), hRel, id⟩
  unfold materializeStaticToMp at hMat
  cases hMp : lookupLowerMap st.mp name with
  | some _ => rw [hMp] at hMat; cases hMat; exact hNoop ⟨rfl, rfl⟩
  | none =>
    rw [hMp] at hMat
    cases hSt : lookupStaticFp16 st.staticFp16 name with
    | none => rw [hSt] at hMat; cases hMat; exact hNoop ⟨rfl, rfl⟩
    | some e =>
      rw [hSt] at hMat
      by_cases hRk : e.shape.length ≤ 4
      · simp only [hRk, ↓reduceIte] at hMat
        by_cases hPos : e.shape.all (· > 0) = true
        · simp only [hPos, ↓reduceDIte] at hMat
          by_cases hSz : (f16WordsToBytes e.words).size = 2 * shapeProd e.shape
          · simp only [hSz, ↓reduceDIte] at hMat
            cases hMat
            let bytes := f16WordsToBytes e.words
            let tv : TensorVal UInt16 := {
              shape := e.shape
              data := fun idx => (f16BytesToWords bytes).getD idx.val 0x0000
            }
            have hTvEq : tv = e.toTensorVal := by
              apply tensorVal_ext_u16 (show tv.shape = e.toTensorVal.shape from rfl)
              intro i h1 h2
              dsimp only [tv, bytes, OnnxStaticFp16Entry.toTensorVal]
              rw [f16BytesToWords_f16WordsToBytes]
            have hOnnx : onnxValEnvLookup evalSt.env name = some e.toTensorVal :=
              hRel.staticValid name e hSt
            have hEvalNd := evalCoreConstNode_sim envCore s!"init_{name}" bytes e.shape st.nextVid hPos hSz
            refine ⟨Env.set envCore st.nextVid (liftFp16Tensor tv), Nat.le_succ _, ?_, ?_, ?_, ?_, ?_⟩
            · intro nd hMem a; rcases List.mem_singleton.mp hMem with rfl; intro h; cases h
            · unfold evalNodes; dsimp only [bytes] at hEvalNd; rw [hEvalNd]; rfl
            · intro v hv; exact Env.set_ne envCore _ _ v (Nat.ne_of_lt hv)
            · refine {
                fp16InitsEq := hRel.fp16InitsEq
                quantInitsEq := hRel.quantInitsEq
                int64InitsEq := hRel.int64InitsEq
                f32InitsEq := hRel.f32InitsEq
                deqRel := hRel.deqRel.mono (Nat.le_succ _) (fun v hv => Env.set_ne _ _ _ v (Nat.ne_of_lt hv))
                envDom := fun nm => by
                  by_cases hEq : name = nm
                  · subst hEq
                    simp only [lookupLowerMap, beq_self_eq_true, ↓reduceIte, Option.isSome_some,
                      Bool.true_or, hOnnx]
                  · have hNe : (name == nm) = false := beq_false_of_ne hEq
                    simpa [lookupLowerMap, hNe] using hRel.envDom nm
                mpValid := fun nm vid sh isC hLu => by
                  unfold lookupLowerMap at hLu
                  by_cases hEq : name = nm
                  · subst hEq
                    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
                    rcases hLu with ⟨rfl, rfl, rfl⟩
                    refine ⟨Nat.lt_succ_self _, e.toTensorVal, hOnnx, ?_, rfl, fun h => by cases h⟩
                    simp only [↓reduceIte, Env.set_eq, hTvEq]
                  · have hNe : (name == nm) = false := beq_false_of_ne hEq
                    simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hLu
                    obtain ⟨hLt, tv0, hO0, hC0, hSh0, hD0⟩ := hRel.mpValid nm vid sh isC hLu
                    exact ⟨Nat.lt_succ_of_lt hLt, tv0, hO0,
                      (Env.set_ne _ _ _ vid (Nat.ne_of_lt hLt)).trans hC0, hSh0, hD0⟩
                freshCore := fun v hv => by
                  dsimp only at hv
                  rw [Env.set_ne envCore st.nextVid _ v (by omega)]
                  exact hRel.freshCore v (by omega)
                staticValid := hRel.staticValid
                symValid := fun nm sv hSv => by
                  obtain ⟨tv0, hO0, hV0, hNoInit⟩ := hRel.symValid nm sv hSv
                  exact ⟨tv0, hO0, hV0.mono (Nat.le_succ _) (fun v hv => Env.set_ne _ _ _ v (Nat.ne_of_lt hv)), hNoInit⟩
                fp16InitsMatch := hRel.fp16InitsMatch
                constSpecsMatch := fun nm sp hSp => by
                  unfold lookupOnnxInitSpec at hSp
                  by_cases hEq : name = nm
                  · subst hEq
                    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hSp
                    subst hSp
                    rw [hOnnx]; congr 1
                    exact hTvEq.symm
                  · have hNe : (name == nm) = false := beq_false_of_ne hEq
                    simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hSp
                    exact hRel.constSpecsMatch nm sp hSp
              }
            · intro hNN
              refine ⟨fun nm vid sh hLu => ?_, hNN.2⟩
              unfold lookupLowerMap at hLu
              by_cases hEq : name = nm
              · subst hEq; simp at hLu
              · have hNe : (name == nm) = false := beq_false_of_ne hEq
                simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hLu
                exact hNN.1 nm vid sh hLu
          · simp only [hSz, ↓reduceDIte] at hMat; cases hMat; exact hNoop ⟨rfl, rfl⟩
        · simp only [hPos] at hMat; cases hMat; exact hNoop ⟨rfl, rfl⟩
      · simp only [hRk, ↓reduceIte] at hMat; cases hMat; exact hNoop ⟨rfl, rfl⟩

theorem materializeStaticListToMp_sim
    {st st' : LowerState} {nds : List (IRNode CoreOp)}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar} {names : List String}
    (hMat : materializeStaticListToMp st names = (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    ∃ envCore' : Env CoreQuantScalar,
      st.nextVid ≤ st'.nextVid ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some envCore' ∧
      (∀ v, v < st.nextVid → envCore' v = envCore v) ∧
      LowerStateRel st' evalSt envCore' ∧
      (AllNonNaNExt st evalSt → AllNonNaNExt st' evalSt) := by
  induction names generalizing st st' nds envCore with
  | nil =>
    cases hMat
    exact ⟨envCore, Nat.le_refl _, (fun _ h => by cases h), rfl, (fun _ _ => rfl), hRel, id⟩
  | cons nm rest ih =>
    unfold materializeStaticListToMp at hMat
    cases h1 : materializeStaticToMp st nm with
    | mk st1 nds1 =>
      cases h2 : materializeStaticListToMp st1 rest with
      | mk st2 nds2 =>
        simp only [h1, h2] at hMat; cases hMat
        obtain ⟨env1, hLe1, hNoL1, hEv1, hPr1, hRel1, hNN1⟩ := materializeStaticToMp_sim h1 hRel
        obtain ⟨env2, hLe2, hNoL2, hEv2, hPr2, hRel2, hNN2⟩ := ih h2 hRel1
        refine ⟨env2, Nat.le_trans hLe1 hLe2, ?_, ?_, ?_, hRel2, fun hNN => hNN2 (hNN1 hNN)⟩
        · intro nd hMem a
          rcases List.mem_append.mp hMem with hm1 | hm2
          · exact hNoL1 nd hm1 a
          · exact hNoL2 nd hm2 a
        · rw [evalNodes_append, hEv1, Option.bind_some, hEv2]
        · intro v hv
          rw [hPr2 v (Nat.lt_of_lt_of_le hv hLe1), hPr1 v hv]

-- ============================================================================
-- 4. 4D Coordinate Arithmetic Helpers for Expand / Gather / Rank-5 Collapse
-- ============================================================================

theorem flatIndex_4d_eq' (c a b ci ai bi : Nat) :
    flatIndex [1, c, a, b] [0, ci, ai, bi] = ci * (a * b) + ai * b + bi := by
  simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  omega

theorem flatIndex_4d_lt' {c a b ci ai bi : Nat}
    (hc : ci < c) (ha : ai < a) (hb : bi < b) :
    flatIndex [1, c, a, b] [0, ci, ai, bi] < shapeProd [1, c, a, b] := by
  rw [flatIndex_4d_eq']
  simp only [shapeProd, Nat.one_mul, Nat.mul_one]
  have h1 : ai * b + bi < a * b := by
    have hMul : (ai + 1) * b ≤ a * b := Nat.mul_le_mul_right b ha
    rw [Nat.add_mul, Nat.one_mul] at hMul; omega
  have h2 : (ci + 1) * (a * b) ≤ c * (a * b) := Nat.mul_le_mul_right (a * b) hc
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

theorem unflatten_4d_coords' {c a b i : Nat}
    (_hc : 0 < c) (ha : 0 < a) (hb : 0 < b) (hi : i < shapeProd [1, c, a, b]) :
    ∃ ci ai bi,
      ci < c ∧ ai < a ∧ bi < b ∧
      unflatten [1, c, a, b] i = [0, ci, ai, bi] ∧
      flatIndex [1, c, a, b] [0, ci, ai, bi] = i := by
  let ci := i / (a * b)
  let ai := (i % (a * b)) / b
  let bi := i % b
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have hi' : i < c * (a * b) := by simpa [shapeProd] using hi
  have hCi : ci < c := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hModAb : i % (a * b) < a * b := Nat.mod_lt i hab
  have hAi : ai < a := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hModAb (Nat.mul_comm a b))
  have hBi : bi < b := Nat.mod_lt i hb
  have hModB : (i % (a * b)) % b = i % b := Nat.mod_mul_left_mod i a b
  have hUnf : unflatten [1, c, a, b] i = [0, ci, ai, bi] := by
    simp only [unflatten, shapeProd, Nat.mul_one, Nat.div_one,
      Nat.div_eq_of_lt hi', Nat.mod_eq_of_lt hi', hModB, ci, ai, bi]
  have hFlat : flatIndex [1, c, a, b] [0, ci, ai, bi] = i := by
    rw [flatIndex_4d_eq']
    have hDm1 := Nat.div_add_mod i (a * b)
    have hDm2 := Nat.div_add_mod (i % (a * b)) b
    rw [hModB] at hDm2
    have hC1 := Nat.mul_comm ci (a * b)
    have hC2 := Nat.mul_comm ai b
    dsimp only [ci, ai, bi] at hC1 hC2 ⊢
    omega
  exact ⟨ci, ai, bi, hCi, hAi, hBi, hUnf, hFlat⟩

theorem unflatten_flatIndex_4d' {c a b ci ai bi : Nat}
    (hc : ci < c) (ha : ai < a) (hb : bi < b) :
    unflatten [1, c, a, b] (flatIndex [1, c, a, b] [0, ci, ai, bi]) = [0, ci, ai, bi] := by
  have hFl := flatIndex_4d_eq' c a b ci ai bi
  have hLt := flatIndex_4d_lt' hc ha hb
  have hab : 0 < a * b := Nat.mul_pos (by omega) (by omega)
  have hSub : ai * b + bi < a * b := by
    have hMul : (ai + 1) * b ≤ a * b := Nat.mul_le_mul_right b ha
    rw [Nat.add_mul, Nat.one_mul] at hMul; omega
  have hDiv1 : (ci * (a * b) + ai * b + bi) / (a * b) = ci := by
    rw [Nat.add_assoc, Nat.mul_comm ci (a * b), Nat.mul_add_div hab, Nat.div_eq_of_lt hSub, Nat.add_zero]
  have hMod1 : (ci * (a * b) + ai * b + bi) % (a * b) = ai * b + bi := by
    rw [Nat.add_assoc, Nat.mul_comm ci (a * b), Nat.mul_add_mod, Nat.mod_eq_of_lt hSub]
  have hDiv2 : (ai * b + bi) / b = ai := by
    rw [Nat.mul_comm ai b, Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt hb, Nat.add_zero]
  have hLt' : ci * (a * b) + ai * b + bi < c * (a * b) := by
    rw [← hFl]; simpa [shapeProd] using hLt
  rw [hFl]
  simp only [unflatten, shapeProd, Nat.mul_one, Nat.div_one,
    Nat.div_eq_of_lt hLt', Nat.mod_eq_of_lt hLt', hDiv1, hMod1, hDiv2]
  rw [Nat.mul_comm ai b, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

private theorem lookupAll_replicate {Val : Type} (env : Env Val) (vid : ValueId) (v : TensorVal Val)
    (hEv : env vid = some v) (n : Nat) :
    lookupAll env (List.replicate n vid) = some (List.replicate n v) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, lookupAll, hEv, ih]

private theorem concatLookup_replicate_unit (ax : Nat) (t : TensorVal UInt16)
    (hDim1 : t.shape.getD ax 0 = 1) :
    ∀ (n coord : Nat), coord < n →
      concatLookup ax (List.replicate n t) coord = some (t, 0)
  | 0, _, h => by cases h
  | k + 1, 0, _ => by
    simp only [List.replicate_succ, concatLookup, hDim1, Nat.zero_lt_one, ↓reduceIte]
  | k + 1, c + 1, h => by
    simp only [List.replicate_succ, concatLookup, hDim1]
    have hNotLt : ¬ (c + 1 < 1) := by omega
    simp only [hNotLt, ↓reduceIte, Nat.add_sub_cancel]
    exact concatLookup_replicate_unit ax t hDim1 k c (by omega)

private theorem foldl_add_const {α : Type} (c : Nat) :
    ∀ (l : List α) (init : Nat),
      l.foldl (fun acc _ => acc + c) init = init + l.length * c
  | [], init => by simp
  | _ :: rest, init => by
    simp only [List.foldl_cons, List.length_cons]
    rw [foldl_add_const c rest (init + c)]
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem evalConcat_replicate_4d_axis2 {c h w : Nat}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (t : TensorVal UInt16) (hSh : t.shape = [1, c, 1, w]) :
    ∃ y : TensorVal UInt16,
      evalConcat 2 (List.replicate h t) = some y ∧
      y.shape = [1, c, h, w] ∧
      ∀ (ci hi wi : Nat), ci < c → hi < h → wi < w →
        ∀ (h1 : flatIndex [1, c, h, w] [0, ci, hi, wi] < shapeProd y.shape)
          (h2 : flatIndex [1, c, 1, w] [0, ci, 0, wi] < shapeProd t.shape),
          y.data ⟨flatIndex [1, c, h, w] [0, ci, hi, wi], h1⟩ =
            t.data ⟨flatIndex [1, c, 1, w] [0, ci, 0, wi], h2⟩ := by
  have hRepCons : List.replicate h t = t :: List.replicate (h - 1) t := by
    cases h with | zero => omega | succ k => rfl
  have hT0Pos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hc, hw]
  have hN0Pos : 0 < shapeProd t.shape := by rw [hSh]; simp [shapeProd, hc, hw]
  have hCompat : (List.replicate h t).all (fun x =>
      x.shape.length == t.shape.length &&
      x.shape.all (· > 0) &&
      (List.range t.shape.length).all fun i => i == 2 || x.shape.getD i 0 == t.shape.getD i 0) = true := by
    simp only [List.all_eq_true, List.mem_replicate]
    rintro x ⟨_, rfl⟩
    simp only [beq_self_eq_true, hT0Pos, Bool.true_and, List.all_eq_true, Bool.or_true, implies_true]
  have hSum : (List.replicate h t).foldl (fun acc x => acc + x.shape.getD 2 0) 0 = h := by
    have hEq : (List.replicate h t).foldl (fun acc x => acc + x.shape.getD 2 0) 0 =
        (List.replicate h t).foldl (fun acc _ => acc + 1) 0 := by
      clear hRepCons hT0Pos hN0Pos hCompat
      suffices ∀ n init, (List.replicate n t).foldl (fun acc x => acc + x.shape.getD 2 0) init =
          (List.replicate n t).foldl (fun acc _ => acc + 1) init from this h 0
      intro n; induction n with
      | zero => intro _; rfl
      | succ k ih => intro init; simp only [List.replicate_succ, List.foldl_cons, hSh]; exact ih _
    rw [hEq, foldl_add_const]; simp
  have hOutSh : ((List.range t.shape.length).map fun i =>
      if i == 2 then (List.replicate h t).foldl (fun acc x => acc + x.shape.getD 2 0) 0
      else t.shape.getD i 0) = [1, c, h, w] := by
    rw [hSum, hSh]; rfl
  have hDim1 : t.shape.getD 2 0 = 1 := by rw [hSh]; rfl
  unfold evalConcat
  rw [hRepCons]
  dsimp only
  have hNotGe : decide (2 ≥ t.shape.length) = false := by rw [hSh]; rfl
  have hRkEq : t.shape.length = 4 := by rw [hSh]; rfl
  rw [← hRepCons]
  simp only [hNotGe, hT0Pos, hCompat, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    dite_eq_left hN0Pos]
  refine ⟨_, rfl, hOutSh, fun ci hi wi hCi hHi hWi h1 h2 => ?_⟩
  dsimp only
  have hUnf : unflatten ((List.range t.shape.length).map fun i =>
      if i == 2 then (List.replicate h t).foldl (fun acc x => acc + x.shape.getD 2 0) 0
      else t.shape.getD i 0) (flatIndex [1, c, h, w] [0, ci, hi, wi]) = [0, ci, hi, wi] := by
    rw [hOutSh]; exact unflatten_flatIndex_4d' hCi hHi hWi
  rw [hUnf]
  have hGet2 : ([0, ci, hi, wi] : List Nat).getD 2 0 = hi := rfl
  rw [hGet2, concatLookup_replicate_unit 2 t hDim1 h hi hHi]
  dsimp only
  have hInCoords : ((List.range t.shape.length).map fun i =>
      if i == 2 then 0 else ([0, ci, hi, wi] : List Nat).getD i 0) = [0, ci, 0, wi] := by
    rw [hRkEq]; rfl
  rw [hInCoords]
  have hIdxEq : flatIndex t.shape [0, ci, 0, wi] = flatIndex [1, c, 1, w] [0, ci, 0, wi] := by rw [hSh]
  simp only [hIdxEq, h2, ↓reduceDIte]

theorem evalConcat_replicate_4d_axis1 {c h w : Nat}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (t : TensorVal UInt16) (hSh : t.shape = [1, 1, h, w]) :
    ∃ y : TensorVal UInt16,
      evalConcat 1 (List.replicate c t) = some y ∧
      y.shape = [1, c, h, w] ∧
      ∀ (ci hi wi : Nat), ci < c → hi < h → wi < w →
        ∀ (h1 : flatIndex [1, c, h, w] [0, ci, hi, wi] < shapeProd y.shape)
          (h2 : flatIndex [1, 1, h, w] [0, 0, hi, wi] < shapeProd t.shape),
          y.data ⟨flatIndex [1, c, h, w] [0, ci, hi, wi], h1⟩ =
            t.data ⟨flatIndex [1, 1, h, w] [0, 0, hi, wi], h2⟩ := by
  have hRepCons : List.replicate c t = t :: List.replicate (c - 1) t := by
    cases c with | zero => omega | succ k => rfl
  have hT0Pos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hh, hw]
  have hN0Pos : 0 < shapeProd t.shape := by rw [hSh]; simp [shapeProd, hh, hw]
  have hCompat : (List.replicate c t).all (fun x =>
      x.shape.length == t.shape.length &&
      x.shape.all (· > 0) &&
      (List.range t.shape.length).all fun i => i == 1 || x.shape.getD i 0 == t.shape.getD i 0) = true := by
    simp only [List.all_eq_true, List.mem_replicate]
    rintro x ⟨_, rfl⟩
    simp only [beq_self_eq_true, hT0Pos, Bool.true_and, List.all_eq_true, Bool.or_true, implies_true]
  have hSum : (List.replicate c t).foldl (fun acc x => acc + x.shape.getD 1 0) 0 = c := by
    have hEq : (List.replicate c t).foldl (fun acc x => acc + x.shape.getD 1 0) 0 =
        (List.replicate c t).foldl (fun acc _ => acc + 1) 0 := by
      clear hRepCons hT0Pos hN0Pos hCompat
      suffices ∀ n init, (List.replicate n t).foldl (fun acc x => acc + x.shape.getD 1 0) init =
          (List.replicate n t).foldl (fun acc _ => acc + 1) init from this c 0
      intro n; induction n with
      | zero => intro _; rfl
      | succ k ih => intro init; simp only [List.replicate_succ, List.foldl_cons, hSh]; exact ih _
    rw [hEq, foldl_add_const]; simp
  have hOutSh : ((List.range t.shape.length).map fun i =>
      if i == 1 then (List.replicate c t).foldl (fun acc x => acc + x.shape.getD 1 0) 0
      else t.shape.getD i 0) = [1, c, h, w] := by
    rw [hSum, hSh]; rfl
  have hDim1 : t.shape.getD 1 0 = 1 := by rw [hSh]; rfl
  unfold evalConcat
  rw [hRepCons]
  dsimp only
  have hNotGe : decide (1 ≥ t.shape.length) = false := by rw [hSh]; rfl
  have hRkEq : t.shape.length = 4 := by rw [hSh]; rfl
  rw [← hRepCons]
  simp only [hNotGe, hT0Pos, hCompat, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    dite_eq_left hN0Pos]
  refine ⟨_, rfl, hOutSh, fun ci hi wi hCi hHi hWi h1 h2 => ?_⟩
  dsimp only
  have hUnf : unflatten ((List.range t.shape.length).map fun i =>
      if i == 1 then (List.replicate c t).foldl (fun acc x => acc + x.shape.getD 1 0) 0
      else t.shape.getD i 0) (flatIndex [1, c, h, w] [0, ci, hi, wi]) = [0, ci, hi, wi] := by
    rw [hOutSh]; exact unflatten_flatIndex_4d' hCi hHi hWi
  rw [hUnf]
  have hGet1 : ([0, ci, hi, wi] : List Nat).getD 1 0 = ci := rfl
  rw [hGet1, concatLookup_replicate_unit 1 t hDim1 c ci hCi]
  dsimp only
  have hInCoords : ((List.range t.shape.length).map fun i =>
      if i == 1 then 0 else ([0, ci, hi, wi] : List Nat).getD i 0) = [0, 0, hi, wi] := by
    rw [hRkEq]; rfl
  rw [hInCoords]
  have hIdxEq : flatIndex t.shape [0, 0, hi, wi] = flatIndex [1, 1, h, w] [0, 0, hi, wi] := by rw [hSh]
  simp only [hIdxEq, h2, ↓reduceDIte]

theorem evalNode_concat_replicate_4d
    (envCore : Env CoreQuantScalar) (nm : String) (ax n : Nat) (inVid outVid : ValueId)
    (outSh : List Nat) (t y : TensorVal UInt16)
    (hCore : envCore inVid = some (liftFp16Tensor t))
    (hCat : evalConcat ax (List.replicate n t) = some y)
    (hYSh : y.shape = outSh) :
    evalNode onnxCoreQuantSem envCore {
      name := nm, op := .concat ax, inputs := Array.replicate n inVid,
      outputs := #[(outVid, { shape := outSh.toArray, dtype := .fp16 })]
    } = some (Env.set envCore outVid (liftFp16Tensor y)) := by
  apply evalSingleOutputNode_sem onnxCoreQuantSem envCore _
    (List.replicate n (liftFp16Tensor t)) outVid _ y rfl
  · simp only [Array.toList_replicate]; exact lookupAll_replicate envCore inVid _ hCore n
  · simp only [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute]
    rw [← List.map_replicate, evalConcat_liftFp16Tensor hCat]
    rfl
  · simpa using hYSh

-- ============================================================================
-- 5. `emitExpand4D_sim`

end Vane.Proofs.E2E
