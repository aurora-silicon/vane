module

public import Vane.Proofs.E2E.SimExtendedOps
import Vane.Proofs.E2E.SimNormActHelpers
import Vane.Proofs.E2E.SimTensorOpsHelpers
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers

public section

/-!
# Extended ONNX New Runtime Op Simulation (`Vane.Proofs.E2E.SimExtendedRuntime`)

Proves 0-ULP simulation against `evalOnnxNodeExtended` for:
- `lowerErf_sim` (`Erf`, opset ≥ 9)
- `lowerPow_sim` (`Pow`, opset ≥ 7, static scalar exponents `2.0, 1.0, 0.5, -0.5, -1.0, 3.0`)
- `lowerExpandFp16_sim` (`Expand`, opset ≥ 8, runtime FP16 4D/3D/2D)
- `lowerGatherAct_sim` (activation `Gather`, opset ≥ 1, rank-5 symbolic collapse + 3D/4D/2D)
- `lowerConv2DPatchify_sim` (power-of-two patchify 2D `Conv`: `4×4 s=4`, `8×8 s=8`, `16×16 s=16`)
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

private theorem except_ite_throw_any_rt {ε β : Type} {c : Bool} {e : ε}
    {k1 : Unit → Except ε β} {k2 : Except ε β} {r : β}
    (h : (if c = true then (throw e >>= k1) else k2) = .ok r) :
    c = false ∧ k2 = .ok r := by
  cases c with | true => cases h | false => exact ⟨rfl, h⟩

private theorem except_ite_prop_throw_any_rt {ε β : Type} {p : Prop} [Decidable p] {e : ε}
    {k1 : Unit → Except ε β} {k2 : Except ε β} {r : β}
    (h : (if p then (throw e >>= k1) else k2) = .ok r) :
    ¬ p ∧ k2 = .ok r := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h; cases h
  · simp only [hp, ↓reduceIte] at h; exact ⟨hp, h⟩

private theorem array_toList_singleton {α : Type} [Inhabited α] {a : Array α} (h : a.size = 1) :
    a.toList = [a[0]!] := by
  cases hL : a.toList with
  | nil => have := congrArg List.length hL; simp [h] at this
  | cons x r =>
    cases r with
    | nil =>
      have hx : a[0]! = x := by
        have h0 : 0 < a.size := by omega
        rw [getElem!_pos a 0 h0, ← Array.getElem_toList h0]; simp [hL]
      rw [hx]
    | cons _ _ => have := congrArg List.length hL; simp [h] at this

private theorem except_bind_ok_ops {ε α β : Type} (x : α) (f : α → Except ε β) :
    (Except.ok x >>= f) = f x := rfl

private theorem logicalToDims?_pos {sh : List Nat} {d : TensorDims}
    (h : logicalToDims? sh = some d) : sh.all (· > 0) = true := by
  unfold logicalToDims? at h
  split at h
  · split at h
    · rename_i hP; simp only [Bool.and_eq_true, decide_eq_true_eq] at hP; simp [hP]
    · cases h
  · split at h
    · rename_i hP; simp only [Bool.and_eq_true, decide_eq_true_eq] at hP; simp [hP]
    · cases h
  · split at h
    · rename_i hP; simp [hP]
    · cases h
  · cases h

private theorem onnxShapeToDims?_all_pos {sh : List Nat} {d : TensorDims}
    (h : onnxShapeToDims? sh = some d) : sh.all (· > 0) = true := by
  unfold onnxShapeToDims? at h
  cases hL : logicalToDims? sh with
  | some d0 => exact logicalToDims?_pos hL
  | none =>
    simp only [hL] at h
    have hC := logicalToDims?_pos h
    unfold onnxShapeToCoreShape at hC
    split at hC
    · split at hC
      · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hC ⊢
        exact ⟨hC.2.1, hC.2.2⟩
      · exact hC
    · exact hC

private theorem shapeProd_pos_of_all_pos : ∀ (sh : List Nat), sh.all (· > 0) = true → 0 < shapeProd sh
  | [], _ => Nat.zero_lt_one
  | a :: r, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [shapeProd]; exact Nat.mul_pos h.1 (shapeProd_pos_of_all_pos r h.2)

private theorem flatIndex_4d_eq' (c a b ci ai bi : Nat) :
    flatIndex [1, c, a, b] [0, ci, ai, bi] = ci * (a * b) + ai * b + bi := by
  simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  omega

private theorem flatIndex_4d_lt' {c a b ci ai bi : Nat}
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

private theorem unflatten_4d_coords' {c a b i : Nat}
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

private theorem unflatten_flatIndex_4d' {c a b ci ai bi : Nat}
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
  have hMod2 : (ci * (a * b) + ai * b + bi) % b = bi := by
    have hMulB : ci * (a * b) + ai * b + bi = b * (ci * a + ai) + bi := by
      have h1 : ci * (a * b) = (ci * a) * b := (Nat.mul_assoc ci a b).symm
      rw [h1, ← Nat.add_mul, Nat.mul_comm]
    rw [hMulB, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  have hLt' : ci * (a * b) + ai * b + bi < c * (a * b) := by
    rw [← hFl]; simpa [shapeProd] using hLt
  rw [hFl]
  simp only [unflatten, shapeProd, Nat.mul_one, Nat.div_one,
    Nat.div_eq_of_lt hLt', Nat.mod_eq_of_lt hLt', hDiv1, hMod1, hDiv2]
  rw [Nat.mul_comm ai b, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

private theorem lookupAll_replicate_rt (env : Env CoreQuantScalar) (vid : ValueId)
    (v : TensorVal CoreQuantScalar) (h : env vid = some v) :
    ∀ n, lookupAll env (List.replicate n vid) = some (List.replicate n v)
  | 0 => rfl
  | n + 1 => by
    simp only [List.replicate_succ, lookupAll, h, lookupAll_replicate_rt env vid v h n]

private theorem evalNode_concat_replicate_4d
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
  · simp only [Array.toList_replicate]; exact lookupAll_replicate_rt envCore inVid _ hCore n
  · simp only [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute]
    rw [← List.map_replicate, evalConcat_liftFp16Tensor hCat]; rfl
  · simpa using hYSh

private theorem expand_match4_split {α : Type} {paddedIn outShape : List Nat}
    {k : ((Nat × Nat × Nat) × (Nat × Nat × Nat)) → Except String α} {msg : String} {v : α}
    (h : (match paddedIn, outShape with
          | [1, c0, h0, w0], [1, c1, h1, w1] => pure ((c0, h0, w0), (c1, h1, w1)) >>= k
          | [c0, h0, w0], [c1, h1, w1] => pure ((c0, h0, w0), (c1, h1, w1)) >>= k
          | [1, c0], [1, c1] => pure ((c0, 1, 1), (c1, 1, 1)) >>= k
          | [h0, w0], [h1, w1] => pure ((1, h0, w0), (1, h1, w1)) >>= k
          | _, _ => throw msg >>= k) = Except.ok v) :
    ∃ c0 h0 w0 c1 h1 w1,
      ((paddedIn = [1, c0, h0, w0] ∧ outShape = [1, c1, h1, w1]) ∨
       (paddedIn = [c0, h0, w0] ∧ outShape = [c1, h1, w1]) ∨
       (h0 = 1 ∧ w0 = 1 ∧ h1 = 1 ∧ w1 = 1 ∧ paddedIn = [1, c0] ∧ outShape = [1, c1]) ∨
       (c0 = 1 ∧ c1 = 1 ∧ paddedIn = [h0, w0] ∧ outShape = [h1, w1])) ∧
      k ((c0, h0, w0), (c1, h1, w1)) = Except.ok v := by
  split at h
  · exact ⟨_, _, _, _, _, _, Or.inl ⟨rfl, rfl⟩, h⟩
  · exact ⟨_, _, _, _, _, _, Or.inr (Or.inl ⟨rfl, rfl⟩), h⟩
  · exact ⟨_, _, _, _, _, _, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)), h⟩
  · exact ⟨_, _, _, _, _, _, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)), h⟩
  · cases h

-- ============================================================================
-- 1. Shared State-Update Helpers for New Activations & Symbolic Views
-- ============================================================================

theorem lowerStateRel_add_mp_act
    {st : LowerState} {evalSt : OnnxEvalState} {envCore envCore' : Env CoreQuantScalar}
    (hRel : LowerStateRel st evalSt envCore)
    {outName : String} {outVid nv1 : ValueId} {outShape : List Nat} {yOnnx : TensorVal UInt16}
    (hFreshEnv : onnxValEnvLookup evalSt.env outName = none)
    (hLe : st.nextVid ≤ nv1)
    (hOutLt : outVid < nv1)
    (hYSh : yOnnx.shape = outShape)
    (hDims : (onnxShapeToDims? outShape).isSome = true)
    (hOutCore : envCore' outVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx)))
    (hPresLo : ∀ v, v < st.nextVid → envCore' v = envCore v)
    (hFreshHi : ∀ v, nv1 ≤ v → envCore' v = none) :
    LowerStateRel
      { st with nextVid := nv1, mp := (outName, outVid, outShape, false) :: st.mp }
      { evalSt with env := (outName, yOnnx) :: evalSt.env }
      envCore' := by
  have hNeMp : ∀ nm vid sh isC, lookupLowerMap st.mp nm = some (vid, sh, isC) → outName ≠ nm := by
    intro nm vid sh isC hLu hEq; subst hEq
    obtain ⟨_, tv, hO, _, _, _⟩ := hRel.mpValid outName vid sh isC hLu
    rw [hFreshEnv] at hO; cases hO
  have hNeSt : ∀ nm e, lookupStaticFp16 st.staticFp16 nm = some e → outName ≠ nm := by
    intro nm e hLu hEq; subst hEq
    have hO := hRel.staticValid outName e hLu
    rw [hFreshEnv] at hO; cases hO
  have hNeSv : ∀ nm sv, lookupSymView st.symViews nm = some sv → outName ≠ nm := by
    intro nm sv hLu hEq; subst hEq
    obtain ⟨_, hO, _, _⟩ := hRel.symValid outName sv hLu
    rw [hFreshEnv] at hO; cases hO
  refine {
    fp16InitsEq := hRel.fp16InitsEq
    quantInitsEq := hRel.quantInitsEq
    int64InitsEq := hRel.int64InitsEq
    f32InitsEq := hRel.f32InitsEq
    deqRel := hRel.deqRel.mono hLe hPresLo
    envDom := fun nm => by
      by_cases hEq : outName = nm
      · subst hEq; simp [lookupLowerMap, onnxValEnvLookup]
      · have hNe : (outName == nm) = false := beq_false_of_ne hEq
        simpa [lookupLowerMap, onnxValEnvLookup, hNe] using hRel.envDom nm
    mpValid := fun nm vid sh isC hLu => by
      unfold lookupLowerMap at hLu
      by_cases hEq : outName = nm
      · subst hEq
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
        rcases hLu with ⟨rfl, rfl, rfl⟩
        exact ⟨hOutLt, yOnnx, by simp [onnxValEnvLookup], by simpa using hOutCore, hYSh, fun _ => hDims⟩
      · have hNe : (outName == nm) = false := beq_false_of_ne hEq
        simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hLu
        obtain ⟨hLt, tv0, hO0, hC0, hSh0, hD0⟩ := hRel.mpValid nm vid sh isC hLu
        exact ⟨Nat.lt_of_lt_of_le hLt hLe, tv0, by simpa [onnxValEnvLookup, hNe] using hO0,
          (hPresLo vid hLt).trans hC0, hSh0, hD0⟩
    freshCore := hFreshHi
    staticValid := fun nm e hLu => by
      have hNe : (outName == nm) = false := beq_false_of_ne (hNeSt nm e hLu)
      simpa [onnxValEnvLookup, hNe] using hRel.staticValid nm e hLu
    symValid := fun nm sv hLu => by
      have hNe : (outName == nm) = false := beq_false_of_ne (hNeSv nm sv hLu)
      obtain ⟨tv0, hO0, hV0, hNoI0⟩ := hRel.symValid nm sv hLu
      exact ⟨tv0, by simpa [onnxValEnvLookup, hNe] using hO0, hV0.mono hLe hPresLo, hNoI0⟩
    fp16InitsMatch := initEnvMatch_cons_fresh hRel.fp16InitsMatch hFreshEnv
    constSpecsMatch := initEnvMatch_cons_fresh hRel.constSpecsMatch hFreshEnv
  }

theorem allNonNaNExt_add_mp_act
    {st : LowerState} {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hRel : LowerStateRel st evalSt envCore)
    {outName : String} {outVid nv1 : ValueId} {outShape : List Nat} {yOnnx : TensorVal UInt16}
    (hFreshEnv : onnxValEnvLookup evalSt.env outName = none)
    (hNN : AllNonNaNExt st evalSt)
    (hYNN : ∀ idx, isF16NaN (yOnnx.data idx) = false) :
    AllNonNaNExt
      { st with nextVid := nv1, mp := (outName, outVid, outShape, false) :: st.mp }
      { evalSt with env := (outName, yOnnx) :: evalSt.env } := by
  refine ⟨fun nm vid sh hLu => ?_, fun nm sv hSv => ?_⟩
  · unfold lookupLowerMap at hLu
    by_cases hEq : outName = nm
    · subst hEq
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
      exact ⟨yOnnx, by simp [onnxValEnvLookup], hYNN⟩
    · have hNe : (outName == nm) = false := beq_false_of_ne hEq
      simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hLu
      simpa [onnxValEnvLookup, hNe] using hNN.1 nm vid sh hLu
  · obtain ⟨_, hO0, _, _⟩ := hRel.symValid nm sv hSv
    have hNe : outName ≠ nm := fun hEq => by subst hEq; rw [hFreshEnv] at hO0; cases hO0
    simpa [onnxValEnvLookup, beq_false_of_ne hNe] using hNN.2 nm sv hSv

theorem lowerStateRel_add_symView
    {st : LowerState} {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hRel : LowerStateRel st evalSt envCore)
    {outName : String} {sv : OnnxSymView} {yOnnx : TensorVal UInt16}
    (hFreshEnv : onnxValEnvLookup evalSt.env outName = none)
    (hSvValid : SymViewValid sv yOnnx st.nextVid envCore) :
    LowerStateRel
      { st with symViews := (outName, sv) :: st.symViews }
      { evalSt with env := (outName, yOnnx) :: evalSt.env }
      envCore := by
  have hNeMp : ∀ nm vid sh isC, lookupLowerMap st.mp nm = some (vid, sh, isC) → outName ≠ nm := by
    intro nm vid sh isC hLu hEq; subst hEq
    obtain ⟨_, tv, hO, _, _, _⟩ := hRel.mpValid outName vid sh isC hLu
    rw [hFreshEnv] at hO; cases hO
  have hNeSt : ∀ nm e, lookupStaticFp16 st.staticFp16 nm = some e → outName ≠ nm := by
    intro nm e hLu hEq; subst hEq
    have hO := hRel.staticValid outName e hLu
    rw [hFreshEnv] at hO; cases hO
  have hNoIOut : onnxFp16InitLookup st.fp16Inits outName = none := by
    cases hX : onnxFp16InitLookup st.fp16Inits outName with
    | none => rfl
    | some sp =>
      have hEqLu : ∀ l nm, onnxFp16InitLookup l nm = lookupOnnxInitSpec l nm := by
        intro l nm; induction l with | nil => rfl | cons a r ih => simp [onnxFp16InitLookup, lookupOnnxInitSpec, ih]
      have hO := hRel.fp16InitsMatch outName sp (by rw [← hEqLu]; exact hX)
      rw [hFreshEnv] at hO; cases hO
  refine {
    fp16InitsEq := hRel.fp16InitsEq
    quantInitsEq := hRel.quantInitsEq
    int64InitsEq := hRel.int64InitsEq
    f32InitsEq := hRel.f32InitsEq
    deqRel := hRel.deqRel
    envDom := fun nm => by
      by_cases hEq : outName = nm
      · subst hEq; simp [lookupSymView, onnxValEnvLookup]
      · have hNe : (outName == nm) = false := beq_false_of_ne hEq
        simpa [lookupSymView, onnxValEnvLookup, hNe] using hRel.envDom nm
    mpValid := fun nm vid sh isC hLu => by
      have hNe : (outName == nm) = false := beq_false_of_ne (hNeMp nm vid sh isC hLu)
      simpa [onnxValEnvLookup, hNe] using hRel.mpValid nm vid sh isC hLu
    freshCore := hRel.freshCore
    staticValid := fun nm e hLu => by
      have hNe : (outName == nm) = false := beq_false_of_ne (hNeSt nm e hLu)
      simpa [onnxValEnvLookup, hNe] using hRel.staticValid nm e hLu
    symValid := fun nm sv0 hSv0 => by
      unfold lookupSymView at hSv0
      by_cases hEq : outName = nm
      · subst hEq
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hSv0
        subst hSv0
        exact ⟨yOnnx, by simp [onnxValEnvLookup], hSvValid, hNoIOut⟩
      · have hNe : (outName == nm) = false := beq_false_of_ne hEq
        simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hSv0
        obtain ⟨tv0, hO0, hV0, hNoI0⟩ := hRel.symValid nm sv0 hSv0
        exact ⟨tv0, by simpa [onnxValEnvLookup, hNe] using hO0, hV0, hNoI0⟩
    fp16InitsMatch := initEnvMatch_cons_fresh hRel.fp16InitsMatch hFreshEnv
    constSpecsMatch := initEnvMatch_cons_fresh hRel.constSpecsMatch hFreshEnv
  }

theorem allNonNaNExt_add_symView
    {st : LowerState} {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hRel : LowerStateRel st evalSt envCore)
    {outName : String} {sv : OnnxSymView} {yOnnx : TensorVal UInt16}
    (hFreshEnv : onnxValEnvLookup evalSt.env outName = none)
    (hNN : AllNonNaNExt st evalSt)
    (hYNN : ∀ idx, isF16NaN (yOnnx.data idx) = false) :
    AllNonNaNExt
      { st with symViews := (outName, sv) :: st.symViews }
      { evalSt with env := (outName, yOnnx) :: evalSt.env } := by
  refine ⟨fun nm vid sh hLu => ?_, fun nm sv0 hSv0 => ?_⟩
  · obtain ⟨_, _, hO0, _, _, _⟩ := hRel.mpValid nm vid sh false hLu
    have hNe : outName ≠ nm := fun hEq => by subst hEq; rw [hFreshEnv] at hO0; cases hO0
    simpa [onnxValEnvLookup, beq_false_of_ne hNe] using hNN.1 nm vid sh hLu
  · unfold lookupSymView at hSv0
    by_cases hEq : outName = nm
    · subst hEq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hSv0
      exact ⟨yOnnx, by simp [onnxValEnvLookup], hYNN⟩
    · have hNe : (outName == nm) = false := beq_false_of_ne hEq
      simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hSv0
      simpa [onnxValEnvLookup, hNe] using hNN.2 nm sv0 hSv0

-- ============================================================================
-- 2. `lowerErf_sim`
-- ============================================================================

theorem lowerErf_sim
    {opset : Int} {st : LowerState} {nv1 : Nat} {mp1 : OnnxLowerMap}
    {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Erf")
    (hStep : lowerErf opset st.nextVid st.mp nd = .ok (nv1, mp1, nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st { st with nextVid := nv1, mp := mp1 } nd nds evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerErf at hStep
  obtain ⟨hOp9, h1⟩ := except_ite_prop_throw_any_rt hStep
  obtain ⟨hIO, h2⟩ := except_ite_throw_any_rt h1
  obtain ⟨hAt, h3⟩ := except_ite_throw_any_rt h2
  have hOut1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
    (isNameBoundInState_false_parts (hOutProps nd.outputs[0]! (by rw [array_toList_singleton hOut1]; simp)).2).1
  unfold lowerUnshiftedLutOp at h3
  dsimp only at h3
  obtain ⟨⟨⟩, _, h5⟩ := except_bind_ok h3
  obtain ⟨p, hAct, h6⟩ := except_bind_ok h5
  rcases p with ⟨inVid, inShape⟩
  dsimp only at h6
  obtain ⟨coreSh, hValSh, h7⟩ := except_bind_ok h6
  obtain ⟨⟨⟩, hLutOk, h8⟩ := except_bind_ok h7
  cases h8
  have hLu := lookupActivation_ok hAct
  obtain ⟨_, tvIn, hOnnxIn, hCoreIn, hTvSh, hDimsFn⟩ := hRel.mpValid nd.inputs[0]! inVid inShape false hLu
  simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
  obtain ⟨yOnnx, hEvLut, hYSh, hYNN, hNdOnnx, hNdCore⟩ :=
    evalOnnxCoreLutTensor_step (nodeName := if nd.name.isEmpty then nd.outputs[0]! else nd.name)
      (outVid := st.nextVid) hValSh hLutOk hTvSh hCoreIn
  have hEval : evalOnnxNodeExtended opset evalSt nd =
      .ok { evalSt with env := (nd.outputs[0]!, yOnnx) :: evalSt.env } := by
    unfold evalOnnxNodeExtended evalOnnxErf
    simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
      hFreshEval, hOp, hOp9, hIO, hAt, hOnnxIn, hEvLut]
  refine ⟨_, Env.set envCore st.nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx)),
    hEval, by simp only [evalNodes, hNdOnnx], ?_, fun hNN => ⟨by simp only [evalNodes, hNdCore], ?_⟩⟩
  · exact lowerStateRel_add_mp_act hRel hFreshEnv (Nat.le_succ _) (Nat.lt_succ_self _)
      hYSh (hDimsFn rfl) (Env.set_eq _ _ _)
      (fun v hv => Env.set_ne _ _ _ v (Nat.ne_of_lt hv))
      (fun v hv => by
        have hGt : st.nextVid < v := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hv
        rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hGt)]; exact hRel.freshCore v (Nat.le_of_lt hGt))
  · exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN hYNN

-- ============================================================================
-- 3. `lowerPow_sim`
-- ============================================================================

private theorem evalOnnxCoreBinaryTensor_same_shape_mul
    {opName nodeName : String} {inShape coreSh : List Nat}
    {lhsVid rhsVid outVid : ValueId}
    {envCur : Env CoreQuantScalar} {aOnnx bOnnx : TensorVal UInt16}
    (hVal : validateCoreLutShape opName inShape = .ok coreSh)
    (hASh : aOnnx.shape = inShape) (hBSh : bOnnx.shape = inShape)
    (hEnvL : envCur lhsVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal aOnnx)))
    (hEnvR : envCur rhsVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal bOnnx))) :
    ∃ yOnnx : TensorVal UInt16,
      evalOnnxCoreBinaryTensor opName .mul aOnnx bOnnx = .ok yOnnx ∧
      yOnnx.shape = inShape ∧
      (∀ idx, isF16NaN (yOnnx.data idx) = false) ∧
      let binNd : IRNode CoreOp := {
        name := nodeName, op := .elemBinary .mul, inputs := #[lhsVid, rhsVid],
        outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
      }
      evalNode onnxCoreQuantSem envCur binNd =
        some (Env.set envCur outVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
  have hCoreShEq := validateCoreLutShape_coreShape hVal
  have hPos := validateCoreLutShape_all_pos hVal
  have hBcastSelf : ∀ s : List Nat, s.all (· > 0) = true → onnxBroadcastShape? s s = some s := by
    intro s hs
    have hAux : ∀ l : List Nat, l.all (· > 0) = true → onnxBroadcastShapeAux l l = some l := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons x r ih =>
        intro hl; simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
        unfold onnxBroadcastShapeAux
        have hx0 : (x == 0) = false := beq_false_of_ne (by omega)
        simp [hx0, ih hl.2]
    unfold onnxBroadcastShape?
    simp [hAux s hs]
  have hBc := hBcastSelf inShape hPos
  have hDimsSome := validateCoreLutShape_dimsSome hVal
  obtain ⟨d, hDOnnx⟩ := Option.isSome_iff_exists.mp hDimsSome
  have hCoreD : logicalToDims? coreSh = some d := by
    rw [hCoreShEq]; exact (onnxShapeToDims?_eq_logicalToDims?_core inShape).symm.trans hDOnnx
  have hAlignSelf : ∀ sh d0, logicalToDims? sh = some d0 → alignToLogical? sh sh = some d0 := by
    intro sh d0 hL
    have hP := logicalToDims?_pos hL
    unfold alignToLogical?
    simp only [hP, Bool.not_true, Nat.lt_irrefl, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      Nat.sub_self, List.replicate_zero, List.nil_append]
    unfold logicalToDims? at hL
    split at hL
    · split at hL
      · rename_i hP2; cases hL; simp [hP2]
      · cases hL
    · split at hL
      · rename_i hP2; cases hL; simp [hP2]
      · cases hL
    · split at hL
      · rename_i hP2; cases hL; simp [hP2]
      · cases hL
    · cases hL
  have hAlignC := hAlignSelf coreSh d hCoreD
  have hBcComp : bcastCompatible d d d = true := by
    unfold bcastCompatible; simp
  obtain ⟨yCore, hEvCore, hYCoreSh, hYCoreNN⟩ :=
    evalCoreBinaryVal_pe_exists .mul (Or.inr (Or.inr (Or.inl rfl))) (fun h => by cases h)
      (liftOnnxToCoreTensorVal aOnnx) (liftOnnxToCoreTensorVal bOnnx) coreSh d d d
      hCoreD (by rw [liftOnnxToCoreTensorVal_shape, hASh, ← hCoreShEq]; exact hAlignC)
      (by rw [liftOnnxToCoreTensorVal_shape, hBSh, ← hCoreShEq]; exact hAlignC)
      (by rw [liftOnnxToCoreTensorVal_shape, liftOnnxToCoreTensorVal_shape, hASh, hBSh, ← hCoreShEq, Nat.max_self])
      hBcComp
  have hNd : evalNode onnxCoreQuantSem envCur {
      name := nodeName, op := .elemBinary .mul, inputs := #[lhsVid, rhsVid],
      outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
    } = some (Env.set envCur outVid (liftFp16Tensor yCore)) :=
    evalSingleOutputNode_sem onnxCoreQuantSem envCur _
      [liftFp16Tensor (liftOnnxToCoreTensorVal aOnnx), liftFp16Tensor (liftOnnxToCoreTensorVal bOnnx)]
      outVid _ yCore rfl (by simp [lookupAll, hEnvL, hEnvR])
      (by simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
            unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor, coreFp16EvalCompute, hEvCore])
      (by simpa using hYCoreSh)
  cases hLog : logicalToDims? inShape with
  | some dIn =>
    have hDeq : dIn = d := Option.some.inj ((onnxShapeToDims?_of_logicalToDims? hLog).symm.trans hDOnnx)
    subst hDeq
    have hCoreEqIn : coreSh = inShape := by
      rw [hCoreShEq]; exact onnxShapeToCoreShape_of_logicalToDims? hLog
    have hLiftA : liftOnnxToCoreTensorVal aOnnx = aOnnx :=
      liftOnnxToCoreTensorVal_of_logicalToDims (hASh.symm ▸ hLog)
    have hLiftB : liftOnnxToCoreTensorVal bOnnx = bOnnx :=
      liftOnnxToCoreTensorVal_of_logicalToDims (hBSh.symm ▸ hLog)
    have hEvOnnx : evalOnnxCoreBinaryTensor opName .mul aOnnx bOnnx = .ok yCore := by
      unfold evalOnnxCoreBinaryTensor
      rw [hASh, hBSh, hBc]; dsimp only
      rw [hCoreEqIn, hLiftA, hLiftB] at hEvCore
      simp only [hEvCore]; rfl
    have hLiftY : liftOnnxToCoreTensorVal yCore = yCore :=
      liftOnnxToCoreTensorVal_of_logicalToDims (by rw [hYCoreSh, hCoreEqIn]; exact hLog)
    exact ⟨yCore, hEvOnnx, hYCoreSh.trans hCoreEqIn, hYCoreNN, by rw [hLiftY]; exact hNd⟩
  | none =>
    unfold onnxShapeToDims? onnxShapeToCoreShape at hDOnnx
    rw [hLog] at hDOnnx
    dsimp only at hDOnnx
    split at hDOnnx
    · rename_i m k
      split at hDOnnx
      · rename_i hC
        have hMk : m ≥ 2 ∧ k ≥ 1 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hC; exact hC
        have hCore3 : coreSh = [1, m, k] := by
          rw [hCoreShEq]; simp [onnxShapeToCoreShape, hMk.1, Nat.ne_of_gt hMk.2]
        have hLiftA := liftOnnxToCoreTensorVal_eq_2DTo3D hASh hMk.1 hMk.2
        have hLiftB := liftOnnxToCoreTensorVal_eq_2DTo3D hBSh hMk.1 hMk.2
        obtain ⟨y2, hUnlift, hY2Sh, hY2Data⟩ := unliftOnnxTensorVal3DTo2D_some (hYCoreSh.trans hCore3)
        have hLiftY2 := liftOnnxToCoreTensorVal_unlift3DTo2D hMk.1 hMk.2 (hYCoreSh.trans hCore3) hUnlift
        have hCoreNone : evalCoreBinaryVal .mul aOnnx bOnnx { shape := [m, k].toArray } = none := by
          unfold evalCoreBinaryVal
          simp only [List.toList_toArray, hASh, hBSh,
            show (DType.fp16 != DType.fp16) = false from rfl,
            show (max [m, k].length [m, k].length != [m, k].length) = false from rfl,
            Bool.false_eq_true, ↓reduceIte]
          split
          · rfl
          · rename_i _ hEq; rw [hLog] at hEq; cases hEq
        have hEvOnnx : evalOnnxCoreBinaryTensor opName .mul aOnnx bOnnx = .ok y2 := by
          unfold evalOnnxCoreBinaryTensor
          rw [hASh, hBSh, hBc]; dsimp only
          rw [hCoreNone]; dsimp only
          unfold evalOnnxPeBinary2DFallback
          simp only [hMk.1, hMk.2, decide_true, Bool.and_self, ↓reduceIte]
          rw [hCore3, hLiftA, hLiftB] at hEvCore
          simp only [hEvCore]
          unfold unliftOnnxTensorVal3DTo2D at hUnlift
          simp only [hYCoreSh.trans hCore3, ↓reduceDIte, Option.some.injEq] at hUnlift
          simp only [hYCoreSh.trans hCore3, ↓reduceDIte, hUnlift]; rfl
        refine ⟨y2, hEvOnnx, hY2Sh, fun idx => ?_, by rw [hLiftY2]; exact hNd⟩
        have hLt3 : idx.val < shapeProd yCore.shape := by
          rw [hYCoreSh, hCore3]
          have h := idx.isLt
          simp only [hY2Sh, shapeProd, Nat.one_mul, Nat.mul_one] at h ⊢; exact h
        rw [hY2Data idx.val idx.isLt hLt3]
        exact hYCoreNN ⟨idx.val, hLt3⟩
      · rw [hLog] at hDOnnx; cases hDOnnx
    · rw [hLog] at hDOnnx; cases hDOnnx

theorem lowerPow_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Pow")
    (hStep : lowerPow opset st nd = .ok (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerPow at hStep
  obtain ⟨hOp7, h1⟩ := except_ite_prop_throw_any_rt hStep
  obtain ⟨hIO, h2⟩ := except_ite_throw_any_rt h1
  obtain ⟨hAt, h3⟩ := except_ite_throw_any_rt h2
  obtain ⟨pX, hXAct, h4⟩ := except_bind_ok h3
  rcases pX with ⟨xVid, xShape⟩
  dsimp only at h4
  have hOut1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
    (isNameBoundInState_false_parts (hOutProps nd.outputs[0]! (by rw [array_toList_singleton hOut1]; simp)).2).1
  cases hExp : lookupStaticFp16TensorVal? st nd.inputs[1]! with
  | none => simp [hExp] at h4
  | some expTv =>
    simp only [hExp] at h4
    have hOnnxExp := hRel.lookupStaticFp16TensorVal_eq hExp
    have hLuX := lookupActivation_ok hXAct
    obtain ⟨hXLt, tvX, hOnnxX, hCoreX, hTvXSh, hDimsXFn⟩ := hRel.mpValid nd.inputs[0]! xVid xShape false hLuX
    simp only [Bool.false_eq_true, ↓reduceIte] at hCoreX
    by_cases hProd1 : shapeProd expTv.shape = 1
    · simp only [hProd1, ↓reduceDIte] at h4
      obtain ⟨hBc, h5⟩ := except_ite_throw_any_rt h4
      let expWord := expTv.data ⟨0, by rw [hProd1]; exact Nat.zero_lt_one⟩
      have hEvalBase : evalOnnxNodeExtended opset evalSt nd =
          ((if expWord == 0x4000 then evalOnnxCoreUnaryTensor "Pow" .square tvX
            else if expWord == 0x3c00 then pure tvX
            else if expWord == 0x3800 then evalOnnxCoreLutTensor "Pow" (.lut .sqrt) tvX
            else if expWord == 0xb800 then evalOnnxCoreLutTensor "Pow" (.lut (.rsqrt 0.0)) tvX
            else if expWord == 0xbc00 then evalOnnxCoreLutTensor "Pow" (.lut .inverse) tvX
            else if expWord == 0x4200 then
              evalOnnxCoreUnaryTensor "Pow" .square tvX >>= fun sq => evalOnnxCoreBinaryTensor "Pow" .mul sq tvX
            else throw s!"evalOnnxNode: Pow unsupported FP16 exponent word {expWord}") >>= fun z =>
            pure { evalSt with env := (nd.outputs[0]!, z) :: evalSt.env }) := by
        unfold evalOnnxNodeExtended evalOnnxPow
        simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hOp, hOp7, hIO, hAt, hOnnxX, hOnnxExp, hProd1, ↓reduceDIte, hTvXSh, hBc, expWord]
        split <;> try rfl
        split <;> try rfl
        split <;> try rfl
        split <;> try rfl
        split <;> try rfl
        split
        · cases evalOnnxCoreUnaryTensor "Pow" .square tvX <;> rfl
        · rfl
      have hEvalWrap : ∀ (z : TensorVal UInt16),
          (if expWord == 0x4000 then evalOnnxCoreUnaryTensor "Pow" .square tvX
           else if expWord == 0x3c00 then pure tvX
           else if expWord == 0x3800 then evalOnnxCoreLutTensor "Pow" (.lut .sqrt) tvX
           else if expWord == 0xb800 then evalOnnxCoreLutTensor "Pow" (.lut (.rsqrt 0.0)) tvX
           else if expWord == 0xbc00 then evalOnnxCoreLutTensor "Pow" (.lut .inverse) tvX
           else if expWord == 0x4200 then
             evalOnnxCoreUnaryTensor "Pow" .square tvX >>= fun sq => evalOnnxCoreBinaryTensor "Pow" .mul sq tvX
           else throw s!"evalOnnxNode: Pow unsupported FP16 exponent word {expWord}") = .ok z →
          evalOnnxNodeExtended opset evalSt nd = .ok { evalSt with env := (nd.outputs[0]!, z) :: evalSt.env } := by
        intro z hZ; rw [hEvalBase, hZ]; rfl
      -- Case 1: expWord == 0x3c00 (1.0)
      by_cases h10 : (expWord == 0x3c00) = true
      · simp only [expWord, h10, ↓reduceIte] at h5; cases h5
        have hNe40 : (expWord == 0x4000) = false := by rw [beq_iff_eq.mp h10]; decide
        have hEval := hEvalWrap tvX (by simp [hNe40, h10]; rfl)
        refine ⟨_, envCore, hEval, rfl, ?_, fun hNN => ⟨rfl, ?_⟩⟩
        · exact lowerStateRel_add_mp_act hRel hFreshEnv (Nat.le_refl _) hXLt hTvXSh (hDimsXFn rfl)
            hCoreX (fun _ _ => rfl) hRel.freshCore
        · obtain ⟨tv0, hO0, hNN0⟩ := hNN.1 nd.inputs[0]! xVid xShape hLuX
          have hEq : tv0 = tvX := Option.some.inj (hO0.symm.trans hOnnxX)
          subst hEq
          exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN hNN0
      · have h10F : (expWord == 0x3c00) = false := Bool.eq_false_iff.mpr h10
        simp only [expWord, h10F, Bool.false_eq_true, ↓reduceIte] at h5
        obtain ⟨coreSh, hValSh, h6⟩ := except_bind_ok h5
        -- Case 2: expWord == 0x4000 (2.0)
        by_cases h20 : (expWord == 0x4000) = true
        · simp only [expWord, h20, ↓reduceIte] at h6; cases h6
          obtain ⟨z, hEvSq, hZSh, hNdSq⟩ :=
            evalOnnxCoreUnaryTensor_step (nodeName := if nd.name.isEmpty then nd.outputs[0]! else nd.name)
              (outVid := st.nextVid) (uop := .square) (by rfl : coreUnaryToDagOp? .square = some _) hValSh hTvXSh hCoreX
          have hEval := hEvalWrap z (by simp [h20, hEvSq])
          have hNoLut : ∀ n ∈ [({ name := if nd.name.isEmpty then nd.outputs[0]! else nd.name,
                                  op := .elemUnary .square, inputs := #[xVid],
                                  outputs := #[(st.nextVid, { shape := coreSh.toArray, dtype := .fp16 })] } : IRNode CoreOp)],
              ∀ a, n.op ≠ .lut a := fun n hm a => by rcases List.mem_singleton.mp hm with rfl; intro h; cases h
          refine ⟨_, Env.set envCore st.nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal z)),
            hEval, by simp only [evalNodes, hNdSq], ?_, fun hNN => ⟨?_, ?_⟩⟩
          · exact lowerStateRel_add_mp_act hRel hFreshEnv (Nat.le_succ _) (Nat.lt_succ_self _)
              hZSh (hDimsXFn rfl) (Env.set_eq _ _ _)
              (fun v hv => Env.set_ne _ _ _ v (Nat.ne_of_lt hv))
              (fun v hv => by
                have hGt : st.nextVid < v := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hv
                rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hGt)]; exact hRel.freshCore v (Nat.le_of_lt hGt))
          · rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLut]; simp only [evalNodes, hNdSq]
          · exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN (evalOnnxCoreUnaryTensor_nonNaN (dagOp := .peSquare) rfl trivial hEvSq)
        · have h20F : (expWord == 0x4000) = false := Bool.eq_false_iff.mpr h20
          simp only [expWord, h20F, Bool.false_eq_true, ↓reduceIte] at h6
          -- Case 3: expWord == 0x3800 (0.5 -> sqrt)
          by_cases h05 : (expWord == 0x3800) = true
          · simp only [expWord, h05, ↓reduceIte] at h6
            obtain ⟨⟨⟩, hLutOk, h7⟩ := except_bind_ok h6; cases h7
            obtain ⟨z, hEvL, hZSh, hZNN, hNdOnnx, hNdCore⟩ :=
              evalOnnxCoreLutTensor_step (nodeName := if nd.name.isEmpty then nd.outputs[0]! else nd.name)
                (outVid := st.nextVid) hValSh hLutOk hTvXSh hCoreX
            have hEval := hEvalWrap z (by simp [h20F, h10F, h05, hEvL])
            refine ⟨_, Env.set envCore st.nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal z)),
              hEval, by simp only [evalNodes, hNdOnnx], ?_, fun hNN => ⟨by simp only [evalNodes, hNdCore], ?_⟩⟩
            · exact lowerStateRel_add_mp_act hRel hFreshEnv (Nat.le_succ _) (Nat.lt_succ_self _)
                hZSh (hDimsXFn rfl) (Env.set_eq _ _ _)
                (fun v hv => Env.set_ne _ _ _ v (Nat.ne_of_lt hv))
                (fun v hv => by
                  have hGt : st.nextVid < v := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hv
                  rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hGt)]; exact hRel.freshCore v (Nat.le_of_lt hGt))
            · exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN hZNN
          · have h05F : (expWord == 0x3800) = false := Bool.eq_false_iff.mpr h05
            simp only [expWord, h05F, Bool.false_eq_true, ↓reduceIte] at h6
            -- Case 4: expWord == 0xb800 (-0.5 -> rsqrt)
            by_cases hm05 : (expWord == 0xb800) = true
            · simp only [expWord, hm05, ↓reduceIte] at h6
              obtain ⟨⟨⟩, hLutOk, h7⟩ := except_bind_ok h6; cases h7
              obtain ⟨z, hEvL, hZSh, hZNN, hNdOnnx, hNdCore⟩ :=
                evalOnnxCoreLutTensor_step (nodeName := if nd.name.isEmpty then nd.outputs[0]! else nd.name)
                  (outVid := st.nextVid) hValSh hLutOk hTvXSh hCoreX
              have hEval := hEvalWrap z (by simp [h20F, h10F, h05F, hm05, hEvL])
              refine ⟨_, Env.set envCore st.nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal z)),
                hEval, by simp only [evalNodes, hNdOnnx], ?_, fun hNN => ⟨by simp only [evalNodes, hNdCore], ?_⟩⟩
              · exact lowerStateRel_add_mp_act hRel hFreshEnv (Nat.le_succ _) (Nat.lt_succ_self _)
                  hZSh (hDimsXFn rfl) (Env.set_eq _ _ _)
                  (fun v hv => Env.set_ne _ _ _ v (Nat.ne_of_lt hv))
                  (fun v hv => by
                    have hGt : st.nextVid < v := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hv
                    rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hGt)]; exact hRel.freshCore v (Nat.le_of_lt hGt))
              · exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN hZNN
            · have hm05F : (expWord == 0xb800) = false := Bool.eq_false_iff.mpr hm05
              simp only [expWord, hm05F, Bool.false_eq_true, ↓reduceIte] at h6
              -- Case 5: expWord == 0xbc00 (-1.0 -> inverse)
              by_cases hm10 : (expWord == 0xbc00) = true
              · simp only [expWord, hm10, ↓reduceIte] at h6
                obtain ⟨⟨⟩, hLutOk, h7⟩ := except_bind_ok h6; cases h7
                obtain ⟨z, hEvL, hZSh, hZNN, hNdOnnx, hNdCore⟩ :=
                  evalOnnxCoreLutTensor_step (nodeName := if nd.name.isEmpty then nd.outputs[0]! else nd.name)
                    (outVid := st.nextVid) hValSh hLutOk hTvXSh hCoreX
                have hEval := hEvalWrap z (by simp [h20F, h10F, h05F, hm05F, hm10, hEvL])
                refine ⟨_, Env.set envCore st.nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal z)),
                  hEval, by simp only [evalNodes, hNdOnnx], ?_, fun hNN => ⟨by simp only [evalNodes, hNdCore], ?_⟩⟩
                · exact lowerStateRel_add_mp_act hRel hFreshEnv (Nat.le_succ _) (Nat.lt_succ_self _)
                    hZSh (hDimsXFn rfl) (Env.set_eq _ _ _)
                    (fun v hv => Env.set_ne _ _ _ v (Nat.ne_of_lt hv))
                    (fun v hv => by
                      have hGt : st.nextVid < v := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hv
                      rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hGt)]; exact hRel.freshCore v (Nat.le_of_lt hGt))
                · exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN hZNN
              · have hm10F : (expWord == 0xbc00) = false := Bool.eq_false_iff.mpr hm10
                simp only [expWord, hm10F, Bool.false_eq_true, ↓reduceIte] at h6
                -- Case 6: expWord == 0x4200 (3.0 -> square + mul)
                by_cases h30 : (expWord == 0x4200) = true
                · simp only [expWord, h30, ↓reduceIte] at h6; cases h6
                  let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
                  obtain ⟨sq, hEvSq, hSqSh, hNdSq⟩ :=
                    evalOnnxCoreUnaryTensor_step (nodeName := s!"{baseName}_sq")
                      (outVid := st.nextVid) (uop := .square) (by rfl : coreUnaryToDagOp? .square = some _) hValSh hTvXSh hCoreX
                  let env1 := Env.set envCore st.nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal sq))
                  have hCoreX1 : env1 xVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal tvX)) := by
                    dsimp only [env1]; rw [Env.set_ne _ _ _ xVid (Nat.ne_of_lt hXLt)]; exact hCoreX
                  obtain ⟨z, hEvMul, hZSh, hZNN, hNdMul⟩ :=
                    evalOnnxCoreBinaryTensor_same_shape_mul (opName := "Pow") (nodeName := baseName)
                      (outVid := st.nextVid + 1) hValSh hSqSh hTvXSh (Env.set_eq _ _ _) hCoreX1
                  have hEval := hEvalWrap z (by simp [h20F, h10F, h05F, hm05F, hm10F, h30, hEvSq, hEvMul, bind, Except.bind])
                  have hNoLut : ∀ n ∈ [
                      ({ name := s!"{baseName}_sq", op := .elemUnary .square, inputs := #[xVid],
                         outputs := #[(st.nextVid, { shape := coreSh.toArray, dtype := .fp16 })] } : IRNode CoreOp),
                      ({ name := baseName, op := .elemBinary .mul, inputs := #[st.nextVid, xVid],
                         outputs := #[(st.nextVid + 1, { shape := coreSh.toArray, dtype := .fp16 })] } : IRNode CoreOp)],
                      ∀ a, n.op ≠ .lut a := by
                    intro n hm a; rcases List.mem_cons.mp hm with rfl | hm'
                    · intro h; cases h
                    · rcases List.mem_singleton.mp hm' with rfl; intro h; cases h
                  have hEvBoth : evalNodes onnxCoreQuantSem envCore [
                      ({ name := s!"{baseName}_sq", op := .elemUnary .square, inputs := #[xVid],
                         outputs := #[(st.nextVid, { shape := coreSh.toArray, dtype := .fp16 })] } : IRNode CoreOp),
                      ({ name := baseName, op := .elemBinary .mul, inputs := #[st.nextVid, xVid],
                         outputs := #[(st.nextVid + 1, { shape := coreSh.toArray, dtype := .fp16 })] } : IRNode CoreOp)] =
                      some (Env.set env1 (st.nextVid + 1) (liftFp16Tensor (liftOnnxToCoreTensorVal z))) := by
                    dsimp only [env1] at hNdMul ⊢
                    simp only [evalNodes, hNdSq, hNdMul]
                  refine ⟨_, Env.set env1 (st.nextVid + 1) (liftFp16Tensor (liftOnnxToCoreTensorVal z)),
                    hEval, hEvBoth, ?_, fun hNN => ⟨?_, ?_⟩⟩
                  · exact lowerStateRel_add_mp_act hRel hFreshEnv (by omega) (Nat.lt_succ_self _)
                      hZSh (hDimsXFn rfl) (Env.set_eq _ _ _)
                      (fun v hv => by
                        dsimp only [env1]
                        rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (Nat.lt_trans hv (Nat.lt_succ_self _))),
                            Env.set_ne _ _ _ v (Nat.ne_of_lt hv)])
                      (fun v hv => by
                        dsimp only [env1]
                        have hGt1 : st.nextVid + 1 < v := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hv
                        have hGt0 : st.nextVid < v := Nat.lt_trans (Nat.lt_succ_self _) hGt1
                        rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hGt1), Env.set_ne _ _ _ v (Nat.ne_of_gt hGt0)]
                        exact hRel.freshCore v (Nat.le_of_lt hGt0))
                  · rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLut]; exact hEvBoth
                  · exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN hZNN
                · have h30F : (expWord == 0x4200) = false := Bool.eq_false_iff.mpr h30
                  simp only [expWord, h30F, Bool.false_eq_true, ↓reduceIte] at h6; cases h6
    · simp only [hProd1, ↓reduceDIte] at h4; cases h4

-- ============================================================================
-- 4. `lowerExpandFp16_sim`
-- ============================================================================

private theorem flatIndex_unflatten_id (sh : List Nat) (hPos : sh.all (· > 0) = true) :
    ∀ i, i < shapeProd sh → flatIndex sh (unflatten sh i) = i := by
  induction sh with
  | nil =>
    intro i hi; simp [shapeProd] at hi; subst hi; rfl
  | cons d rest ih =>
    intro i hi
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hPos
    simp only [shapeProd] at hi
    have hRestPos : 0 < shapeProd rest := by
      have hR := hPos.2
      clear hi hPos ih
      induction rest with
      | nil => exact Nat.zero_lt_one
      | cons a rs ihr =>
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hR
        simp only [shapeProd]; exact Nat.mul_pos hR.1 (ihr hR.2)
    have hMod : i % shapeProd rest < shapeProd rest := Nat.mod_lt i hRestPos
    simp only [unflatten, flatIndex]
    rw [ih hPos.2 (i % shapeProd rest) hMod]
    rw [Nat.mul_comm (i / shapeProd rest) (shapeProd rest)]
    exact Nat.div_add_mod i (shapeProd rest)

private theorem unflatten_length (sh : List Nat) (i : Nat) :
    (unflatten sh i).length = sh.length := by
  induction sh generalizing i with
  | nil => rfl
  | cons d rest ih => simp [unflatten, ih]

private theorem unflatten_lt (sh : List Nat) (hPos : sh.all (· > 0) = true) :
    ∀ i, i < shapeProd sh → ∀ j, j < sh.length → (unflatten sh i).getD j 0 < sh.getD j 0 := by
  induction sh with
  | nil => intro _ _ _ hj; cases hj
  | cons d rest ih =>
    intro i hi j hj
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hPos
    have hRestPos : 0 < shapeProd rest := by
      have hR := hPos.2
      clear ih hi hPos hj
      induction rest with
      | nil => exact Nat.zero_lt_one
      | cons a rs ihr =>
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hR
        simp only [shapeProd]; exact Nat.mul_pos hR.1 (ihr hR.2)
    cases j with
    | zero =>
      simp only [unflatten, List.getD_cons_zero]
      simp only [shapeProd] at hi
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    | succ j' =>
      simp only [unflatten, List.getD_cons_succ]
      exact ih hPos.2 (i % shapeProd rest) (Nat.mod_lt i hRestPos) j' (by simpa using hj)

private theorem broadcastInCoords_self (sh : List Nat) (hPos : sh.all (· > 0) = true)
    (i : Nat) (hi : i < shapeProd sh) :
    broadcastInCoords sh sh.length (unflatten sh i) = unflatten sh i := by
  unfold broadcastInCoords
  rw [Nat.sub_self]
  apply List.ext_getElem
  · simp [unflatten_length]
  · intro j hj1 hj2
    have hjSh : j < sh.length := by simpa using hj1
    simp only [List.getElem_map, List.getElem_range, Nat.zero_add]
    have hLt := unflatten_lt sh hPos i hi j hjSh
    have hGet : (unflatten sh i).getD j 0 = (unflatten sh i)[j]'hj2 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]
    rw [hGet]
    by_cases h1 : sh.getD j 0 = 1
    · rw [h1] at hLt ⊢
      have hZ : (unflatten sh i)[j]'hj2 = 0 := by omega
      simp [hZ]
    · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]

private theorem flatIndex_replicate_ones (k : Nat) (sh coords : List Nat) :
    flatIndex (List.replicate k 1 ++ sh) (List.replicate k 0 ++ coords) = flatIndex sh coords := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    simp only [List.replicate_succ, List.cons_append, flatIndex, Nat.zero_mul, Nat.zero_add]
    exact ih

private theorem broadcastInCoords_prepend_ones (k : Nat) (sh : List Nat) (outRank : Nat)
    (outCoords : List Nat) (hLe : k + sh.length ≤ outRank) :
    flatIndex sh (broadcastInCoords sh outRank outCoords) =
      flatIndex (List.replicate k 1 ++ sh) (broadcastInCoords (List.replicate k 1 ++ sh) outRank outCoords) := by
  have hBc : broadcastInCoords (List.replicate k 1 ++ sh) outRank outCoords =
      List.replicate k 0 ++ broadcastInCoords sh outRank outCoords := by
    unfold broadcastInCoords
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_append, List.length_replicate, List.length_map, List.length_range] at hi1 hi2
      simp only [List.getElem_map, List.getElem_range]
      by_cases hik : i < k
      · rw [List.getElem_append_left (by simp [hik]), List.getElem_replicate]
        have hGet1 : (List.replicate k 1 ++ sh).getD i 0 = 1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
              List.getElem_append_left (by simp [hik]), List.getElem_replicate]; rfl
        rw [hGet1]; rfl
      · have hGe : k ≤ i := Nat.le_of_not_lt hik
        rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_replicate, List.getElem_map, List.getElem_range]
        have hGetS : (List.replicate k 1 ++ sh).getD i 0 = sh.getD (i - k) 0 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by omega),
              List.getElem_append_right (by simp; omega)]; simp
        rw [hGetS]
        simp only [List.length_append, List.length_replicate]
        have hOff : outRank - (k + sh.length) + i = outRank - sh.length + (i - k) := by omega
        rw [hOff]
  rw [hBc, flatIndex_replicate_ones]

private theorem onnxBroadcastShapeAux_pos_and_compat :
    ∀ (a b out : List Nat),
      onnxBroadcastShapeAux a b = some out →
      a.length = b.length ∧ out.length = a.length ∧
      a.all (· > 0) = true ∧ b.all (· > 0) = true ∧ out.all (· > 0) = true ∧
      ∀ i, i < a.length → a.getD i 0 = out.getD i 0 ∨ a.getD i 0 = 1
  | [], [], out, h => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ hi => by cases hi⟩
  | a :: as, b :: bs, out, h => by
    unfold onnxBroadcastShapeAux at h
    split at h
    · cases h
    · rename_i hNz
      have hPosAB : 0 < a ∧ 0 < b := by
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hNz; omega
      cases hD : (if a == b then some a else if a == 1 then some b else if b == 1 then some a else none) with
      | none => rw [hD] at h; cases h
      | some d =>
        cases hRest : onnxBroadcastShapeAux as bs with
        | none => rw [hD, hRest] at h; cases h
        | some rest =>
          rw [hD, hRest] at h; cases h
          obtain ⟨hLen, hOLen, hPosA, hPosB, hPosO, hComp⟩ := onnxBroadcastShapeAux_pos_and_compat as bs rest hRest
          have hdProps : 0 < d ∧ (a = d ∨ a = 1) := by
            by_cases hab : a = b
            · simp only [hab, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hD
              subst hD; exact ⟨hPosAB.2, Or.inl hab⟩
            · simp only [beq_false_of_ne hab, Bool.false_eq_true, ↓reduceIte] at hD
              by_cases ha1 : a = 1
              · simp only [ha1, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hD
                subst hD; exact ⟨hPosAB.2, Or.inr ha1⟩
              · simp only [beq_false_of_ne ha1, Bool.false_eq_true, ↓reduceIte] at hD
                by_cases hb1 : b = 1
                · simp only [hb1, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hD
                  subst hD; exact ⟨hPosAB.1, Or.inl rfl⟩
                · simp only [beq_false_of_ne hb1, Bool.false_eq_true, ↓reduceIte] at hD; cases hD
          refine ⟨by simp [hLen], by simp [hOLen], by simp [hPosAB.1, hPosA], by simp [hPosAB.2, hPosB],
            by simp [hdProps.1, hPosO], fun i hi => ?_⟩
          cases i with
          | zero => simpa using hdProps.2
          | succ i' => exact hComp i' (by simpa using hi)
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h

private theorem flatIndex_3d_eq (h m k hi mi ki : Nat) :
    flatIndex [h, m, k] [hi, mi, ki] = hi * (m * k) + mi * k + ki := by
  simp only [flatIndex, shapeProd, Nat.mul_one, Nat.add_zero]; omega

private theorem flatIndex_2d_eq (m k mi ki : Nat) :
    flatIndex [m, k] [mi, ki] = mi * k + ki := by
  simp only [flatIndex, shapeProd, Nat.mul_one, Nat.add_zero]

private theorem evalConcat_replicate_3d_axis1 {m k : Nat} (hm : 0 < m) (hk : 0 < k)
    (t : TensorVal UInt16) (hSh : t.shape = [1, 1, k]) :
    ∃ y : TensorVal UInt16,
      evalConcat 1 (List.replicate m t) = some y ∧
      y.shape = [1, m, k] ∧
      ∀ (mi ki : Nat), mi < m → ki < k →
        ∀ (h1 : mi * k + ki < shapeProd y.shape) (h2 : ki < shapeProd t.shape),
          y.data ⟨mi * k + ki, h1⟩ = t.data ⟨ki, h2⟩ := by
  have hRepCons : List.replicate m t = t :: List.replicate (m - 1) t := by
    cases m with | zero => omega | succ r => rfl
  have hT0Pos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hk]
  have hN0Pos : 0 < shapeProd t.shape := by rw [hSh]; simp [shapeProd, hk]
  have hCompat : (List.replicate m t).all (fun x =>
      x.shape.length == t.shape.length &&
      x.shape.all (· > 0) &&
      (List.range t.shape.length).all fun i => i == 1 || x.shape.getD i 0 == t.shape.getD i 0) = true := by
    simp only [List.all_eq_true, List.mem_replicate]
    rintro x ⟨_, rfl⟩
    simp only [beq_self_eq_true, hT0Pos, Bool.true_and, List.all_eq_true, Bool.or_true, implies_true]
  have hSum : (List.replicate m t).foldl (fun acc x => acc + x.shape.getD 1 0) 0 = m := by
    suffices ∀ n init, (List.replicate n t).foldl (fun acc x => acc + x.shape.getD 1 0) init = init + n by
      simpa using this m 0
    intro n; induction n with
    | zero => intro _; simp
    | succ r ih => intro init; simp only [List.replicate_succ, List.foldl_cons, hSh, List.getD_cons_succ, List.getD_cons_zero]; rw [ih]; omega
  have hOutSh : ((List.range t.shape.length).map fun i =>
      if i == 1 then (List.replicate m t).foldl (fun acc x => acc + x.shape.getD 1 0) 0
      else t.shape.getD i 0) = [1, m, k] := by
    rw [hSum, hSh]; rfl
  have hDim1 : t.shape.getD 1 0 = 1 := by rw [hSh]; rfl
  have hNotGe : decide (1 ≥ t.shape.length) = false := by rw [hSh]; rfl
  have hRkEq : t.shape.length = 3 := by rw [hSh]; rfl
  unfold evalConcat
  rw [hRepCons]; dsimp only; rw [← hRepCons]
  simp only [hNotGe, hT0Pos, hCompat, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    dite_eq_left hN0Pos]
  refine ⟨_, rfl, hOutSh, fun mi ki hMi hKi h1 h2 => ?_⟩
  dsimp only
  have hMkLt : mi * k + ki < m * k := by
    have hMul : (mi + 1) * k ≤ m * k := Nat.mul_le_mul_right k hMi
    rw [Nat.add_mul, Nat.one_mul] at hMul; omega
  have hUnf : unflatten ((List.range t.shape.length).map fun i =>
      if i == 1 then (List.replicate m t).foldl (fun acc x => acc + x.shape.getD 1 0) 0
      else t.shape.getD i 0) (mi * k + ki) = [0, mi, ki] := by
    rw [hOutSh]
    simp only [unflatten, shapeProd, Nat.mul_one, Nat.div_one,
      Nat.div_eq_of_lt hMkLt, Nat.mod_eq_of_lt hMkLt]
    rw [Nat.mul_comm mi k, Nat.mul_add_div hk, Nat.div_eq_of_lt hKi, Nat.add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hKi]
  rw [hUnf]
  have hCLu : concatLookup 1 (List.replicate m t) mi = some (t, 0) := by
    clear hUnf hMkLt h1 h2 hOutSh hSum hCompat hT0Pos hRepCons
    induction m generalizing mi with
    | zero => omega
    | succ r ih =>
      cases mi with
      | zero => simp only [List.replicate_succ, concatLookup, hDim1]; rfl
      | succ mi' =>
        simp only [List.replicate_succ, concatLookup, hDim1]
        have hN : ¬ (mi' + 1 < 1) := by omega
        simp only [hN, ↓reduceIte, Nat.add_sub_cancel]
        exact ih (by omega) mi' (by omega)
  rw [show ([0, mi, ki] : List Nat).getD 1 0 = mi from rfl, hCLu]
  dsimp only
  have hInC : ((List.range t.shape.length).map fun i =>
      if i == 1 then 0 else ([0, mi, ki] : List Nat).getD i 0) = [0, 0, ki] := by
    rw [hRkEq]; rfl
  rw [hInC]
  have hFl : flatIndex t.shape [0, 0, ki] = ki := by rw [hSh]; simp [flatIndex, shapeProd]
  simp only [hFl, h2, ↓reduceDIte]

theorem lowerExpandFp16_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hNotI64 : (nd.inputs.size >= 1 && (onnxInt64EnvLookup st.int64Inits nd.inputs[0]!).isSome) = false)
    (hOp : nd.opType = "Expand")
    (hStep : lowerExpandFp16 opset st nd = .ok (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerExpandFp16 at hStep
  obtain ⟨hOp8, h1⟩ := except_ite_prop_throw_any_rt hStep
  obtain ⟨hIO, h2⟩ := except_ite_throw_any_rt h1
  obtain ⟨hAt, h3⟩ := except_ite_throw_any_rt h2
  obtain ⟨⟨inVid, inShape⟩, hAct, h4⟩ := except_bind_ok h3
  have hOut1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hIn1 : nd.inputs.size ≥ 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; omega
  have hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
    (isNameBoundInState_false_parts (hOutProps nd.outputs[0]! (by rw [array_toList_singleton hOut1]; simp)).2).1
  have hNotI640 : onnxInt64EnvLookup evalSt.int64Inits nd.inputs[0]! = none := by
    rw [← hRel.int64InitsEq]
    simp only [hIn1, decide_true, Bool.true_and, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hNotI64
    exact hNotI64
  cases hShSp : onnxInt64EnvLookup st.int64Inits nd.inputs[1]! with
  | none => simp [hShSp] at h4
  | some shapeSpec =>
    simp only [hShSp] at h4
    obtain ⟨h1D, h5⟩ := except_ite_throw_any_rt h4
    cases hTgt : parseStaticInitDims shapeSpec.values.toList with
    | error _ => simp [hTgt, bind, Except.bind] at h5
    | ok targetShape =>
      simp only [hTgt] at h5
      obtain ⟨_, hEqT, h5⟩ := except_bind_ok h5; cases hEqT
      cases hBc : onnxBroadcastShape? inShape targetShape with
      | none => simp [hBc] at h5
      | some outShape =>
        simp only [hBc] at h5
        obtain ⟨hOutDimsNone, h6⟩ := except_ite_throw_any_rt h5
        have hOutDimsSome : (onnxShapeToDims? outShape).isSome = true := by
          cases hX : onnxShapeToDims? outShape <;> simp [hX] at hOutDimsNone ⊢
        have hOutPos := onnxShapeToDims?_all_pos (Option.isSome_iff_exists.mp hOutDimsSome).choose_spec
        have hOutNe : outShape.isEmpty = false := by
          obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hOutDimsSome
          cases outShape with
          | nil => unfold onnxShapeToDims? onnxShapeToCoreShape logicalToDims? at hd; cases hd
          | cons _ _ => rfl
        have hLu := lookupActivation_ok hAct
        obtain ⟨hInLt, tvIn, hOnnxIn, hCoreIn, hTvSh, hInDimsFn⟩ := hRel.mpValid nd.inputs[0]! inVid inShape false hLu
        simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
        have hInPos : inShape.all (· > 0) = true :=
          onnxShapeToDims?_all_pos (Option.isSome_iff_exists.mp (hInDimsFn rfl)).choose_spec
        have hNInPos : 0 < shapeProd tvIn.shape := by
          rw [hTvSh]; exact shapeProd_pos_of_all_pos inShape hInPos
        have hShSpE : onnxInt64EnvLookup evalSt.int64Inits nd.inputs[1]! = some shapeSpec := by
          rw [← hRel.int64InitsEq]; exact hShSp
        let ySpec : TensorVal UInt16 := {
          shape := outShape
          data := fun outIdx =>
            let outCoords := unflatten outShape outIdx.val
            let inCoords := broadcastInCoords tvIn.shape outShape.length outCoords
            let fIdx := flatIndex tvIn.shape inCoords
            if hlt : fIdx < shapeProd tvIn.shape then tvIn.data ⟨fIdx, hlt⟩ else tvIn.data ⟨0, hNInPos⟩
        }
        have hEvalSpec : evalOnnxNodeExtended opset evalSt nd =
            .ok { evalSt with env := (nd.outputs[0]!, ySpec) :: evalSt.env } := by
          have hNInPos' : 0 < shapeProd inShape := hTvSh ▸ hNInPos
          unfold evalOnnxNodeExtended evalOnnxExpand
          simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
            hFreshEval, hOp, hOp8, hIO, hAt, hShSpE, h1D, hNotI640, hOnnxIn, hTgt, hTvSh, hBc,
            hOutNe, hNInPos', ↓reduceDIte]
          apply congrArg (fun tv => (Except.ok { evalSt with env := (nd.outputs[0]!, tv) :: evalSt.env } : Except String OnnxEvalState))
          dsimp only [ySpec]
          apply tensorVal_ext_u16
          · rfl
          · intro i hi1 hi2
            simp only [hTvSh]
        have hYSpecNN : (∀ idx, isF16NaN (tvIn.data idx) = false) → ∀ idx, isF16NaN (ySpec.data idx) = false := by
          intro hInNN idx; dsimp only [ySpec]; split <;> exact hInNN _
        -- Case 1: outShape == inShape (identity alias, 0 nodes)
        by_cases hSame : (outShape == inShape) = true
        · simp only [hSame, ↓reduceIte] at h6; cases h6
          have hEqSh : outShape = inShape := beq_iff_eq.mp hSame
          have hYEqIn : ySpec = tvIn := by
            apply tensorVal_ext_u16 (hEqSh.trans hTvSh.symm)
            intro i h1' h2'
            dsimp only [ySpec]
            have h1'' : i < shapeProd tvIn.shape := by rw [hTvSh, ← hEqSh]; exact h1'
            have hBcId : broadcastInCoords tvIn.shape outShape.length (unflatten outShape i) =
                unflatten tvIn.shape i := by
              rw [hEqSh, ← hTvSh]; exact broadcastInCoords_self tvIn.shape (hTvSh.symm ▸ hInPos) i h1''
            rw [hBcId, flatIndex_unflatten_id tvIn.shape (hTvSh.symm ▸ hInPos) i h1'']
            simp only [h1'', ↓reduceDIte]
          rw [hYEqIn] at hEvalSpec
          refine ⟨_, envCore, hEvalSpec, rfl, ?_, fun hNN => ⟨rfl, ?_⟩⟩
          · exact lowerStateRel_add_mp_act hRel hFreshEnv (Nat.le_refl _) hInLt
              (hTvSh.trans hEqSh.symm) hOutDimsSome hCoreIn (fun _ _ => rfl) hRel.freshCore
          · obtain ⟨tv0, hO0, hNN0⟩ := hNN.1 nd.inputs[0]! inVid inShape hLu
            have hEq : tv0 = tvIn := Option.some.inj (hO0.symm.trans hOnnxIn)
            subst hEq
            exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN hNN0
        · have hSameF : (outShape == inShape) = false := Bool.eq_false_iff.mpr hSame
          simp only [hSameF, Bool.false_eq_true, ↓reduceIte] at h6
          -- Extract broadcast compatibility on paddedIn vs outShape
          unfold onnxBroadcastShape? at hBc
          obtain ⟨hLenEq, hOLen, hPadInPos, _, _, hPadCompat⟩ :=
            onnxBroadcastShapeAux_pos_and_compat
              (List.replicate (max inShape.length targetShape.length - inShape.length) 1 ++ inShape)
              (List.replicate (max inShape.length targetShape.length - targetShape.length) 1 ++ targetShape)
              outShape hBc
          have hInLeOut : inShape.length ≤ outShape.length := by
            rw [hOLen, List.length_append, List.length_replicate]; omega
          have hPadEq : List.replicate (outShape.length - inShape.length) 1 ++ inShape =
              List.replicate (max inShape.length targetShape.length - inShape.length) 1 ++ inShape := by
            have hMaxEq : outShape.length = max inShape.length targetShape.length := by
              rw [hOLen, List.length_append, List.length_replicate]; omega
            rw [hMaxEq]
          rw [← hPadEq] at hPadInPos hPadCompat
          -- Match on `(paddedIn, outShape)`
          let paddedIn := List.replicate (outShape.length - inShape.length) 1 ++ inShape
          obtain ⟨c0, d0h, w0, c1, d1h, w1, hCase4, h7⟩ := expand_match4_split h6
          dsimp only at h7
          have hDims4Props :
              0 < c0 ∧ 0 < d0h ∧ 0 < w0 ∧ 0 < c1 ∧ 0 < d1h ∧ 0 < w1 ∧
              (c0 = c1 ∨ c0 = 1) ∧ (d0h = d1h ∨ d0h = 1) ∧ (w0 = w1 ∨ w0 = 1) ∧
              shapeProd inShape = shapeProd [1, c0, d0h, w0] ∧
              shapeProd outShape = shapeProd [1, c1, d1h, w1] ∧
              ∀ (ci hi wi : Nat), ci < c1 → hi < d1h → wi < w1 →
                let ci0 := if c0 = 1 then 0 else ci
                let hi0 := if d0h = 1 then 0 else hi
                let wi0 := if w0 = 1 then 0 else wi
                flatIndex tvIn.shape (broadcastInCoords tvIn.shape outShape.length
                  (unflatten outShape (flatIndex [1, c1, d1h, w1] [0, ci, hi, wi]))) =
                flatIndex [1, c0, d0h, w0] [0, ci0, hi0, wi0] := by
            have hProdPad : shapeProd (List.replicate (outShape.length - inShape.length) 1 ++ inShape) = shapeProd inShape := by
              induction (outShape.length - inShape.length) with
              | zero => simp
              | succ r ih => simp [List.replicate_succ, shapeProd, ih]
            have hBcPad : ∀ outCoords,
                flatIndex tvIn.shape (broadcastInCoords tvIn.shape outShape.length outCoords) =
                flatIndex (List.replicate (outShape.length - inShape.length) 1 ++ inShape)
                  (broadcastInCoords (List.replicate (outShape.length - inShape.length) 1 ++ inShape) outShape.length outCoords) := by
              intro oc; rw [hTvSh]
              exact broadcastInCoords_prepend_ones (outShape.length - inShape.length) inShape outShape.length oc (by omega)
            rcases hCase4 with ⟨hPSh, hOSh⟩ | ⟨hPSh, hOSh⟩ | ⟨rfl, rfl, rfl, rfl, hPSh, hOSh⟩ | ⟨rfl, rfl, hPSh, hOSh⟩
            · -- [1, c0, d0h, w0], [1, c1, d1h, w1]
              rw [hPSh] at hPadInPos hPadCompat hProdPad
              rw [hOSh] at hOutPos hPadCompat
              simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hPadInPos hOutPos
              refine ⟨hPadInPos.2.1, hPadInPos.2.2.1, hPadInPos.2.2.2, hOutPos.2.1, hOutPos.2.2.1, hOutPos.2.2.2,
                hPadCompat 1 (by simp), hPadCompat 2 (by simp), hPadCompat 3 (by simp),
                hProdPad.symm, by rw [hOSh], fun ci hi wi hCi hHi hWi => ?_⟩
              rw [hBcPad, hPSh, hOSh]
              rw [unflatten_flatIndex_4d' hCi hHi hWi]
              unfold broadcastInCoords
              simp only [List.length_cons, List.length_nil, Nat.sub_self, Nat.zero_add,
                show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil,
                List.getD_cons_zero, List.getD_cons_succ, beq_self_eq_true, ↓reduceIte]
              by_cases hc : c0 = 1 <;> by_cases hh : d0h = 1 <;> by_cases hw : w0 = 1 <;>
                simp [hc, hh, hw]
            · -- [c0, d0h, w0], [c1, d1h, w1]
              rw [hPSh] at hPadInPos hPadCompat hProdPad
              rw [hOSh] at hOutPos hPadCompat
              simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hPadInPos hOutPos
              refine ⟨hPadInPos.1, hPadInPos.2.1, hPadInPos.2.2, hOutPos.1, hOutPos.2.1, hOutPos.2.2,
                hPadCompat 0 (by simp), hPadCompat 1 (by simp), hPadCompat 2 (by simp),
                by rw [← hProdPad]; simp [shapeProd], by rw [hOSh]; simp [shapeProd], fun ci hi wi hCi hHi hWi => ?_⟩
              rw [hBcPad, hPSh, hOSh]
              have hUnf3 : unflatten [c1, d1h, w1] (flatIndex [1, c1, d1h, w1] [0, ci, hi, wi]) = [ci, hi, wi] := by
                have hFlEq : flatIndex [1, c1, d1h, w1] [0, ci, hi, wi] = flatIndex [c1, d1h, w1] [ci, hi, wi] := by
                  simp [flatIndex, shapeProd]
                rw [hFlEq]
                have hU4 := unflatten_flatIndex_4d' hCi hHi hWi
                have hLt3 : flatIndex [c1, d1h, w1] [ci, hi, wi] < shapeProd [c1, d1h, w1] := by
                  rw [← hFlEq]; simpa [shapeProd] using flatIndex_4d_lt' hCi hHi hWi
                have hLt3' : flatIndex [c1, d1h, w1] [ci, hi, wi] < c1 * (d1h * (w1 * 1)) := by
                  simpa [shapeProd] using hLt3
                rw [hFlEq] at hU4
                unfold unflatten at hU4
                simp only [shapeProd, Nat.mod_eq_of_lt hLt3'] at hU4
                exact (List.cons.inj hU4).2
              rw [hUnf3]
              unfold broadcastInCoords
              simp only [List.length_cons, List.length_nil, Nat.sub_self, Nat.zero_add,
                show List.range 3 = [0, 1, 2] from rfl, List.map_cons, List.map_nil,
                List.getD_cons_zero, List.getD_cons_succ]
              by_cases hc : c0 = 1 <;> by_cases hh : d0h = 1 <;> by_cases hw : w0 = 1 <;>
                simp [hc, hh, hw, flatIndex, shapeProd]
            · -- [1, c0], [1, c1]
              rw [hPSh] at hPadInPos hPadCompat hProdPad
              rw [hOSh] at hOutPos hPadCompat
              simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hPadInPos hOutPos
              refine ⟨hPadInPos.2, Nat.zero_lt_one, Nat.zero_lt_one, hOutPos.2, Nat.zero_lt_one, Nat.zero_lt_one,
                hPadCompat 1 (by simp), Or.inl rfl, Or.inl rfl,
                by rw [← hProdPad]; simp [shapeProd], by rw [hOSh]; simp [shapeProd], fun ci hi wi hCi hHi hWi => ?_⟩
              have hHi0 : hi = 0 := by omega
              have hWi0 : wi = 0 := by omega
              subst hHi0; subst hWi0
              rw [hBcPad, hPSh, hOSh]
              have hFl : flatIndex [1, c1, 1, 1] [0, ci, 0, 0] = ci := by simp [flatIndex, shapeProd]
              rw [hFl]
              have hUnf2 : unflatten [1, c1] ci = [0, ci] := by
                simp [unflatten, shapeProd, Nat.div_eq_of_lt hCi, Nat.mod_eq_of_lt hCi]
              rw [hUnf2]
              unfold broadcastInCoords
              simp only [List.length_cons, List.length_nil, Nat.sub_self, Nat.zero_add,
                show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil,
                List.getD_cons_zero, List.getD_cons_succ, beq_self_eq_true, ↓reduceIte]
              by_cases hc : c0 = 1 <;> simp [hc, flatIndex, shapeProd]
            · -- [d0h, w0], [d1h, w1]
              rw [hPSh] at hPadInPos hPadCompat hProdPad
              rw [hOSh] at hOutPos hPadCompat
              simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hPadInPos hOutPos
              refine ⟨Nat.zero_lt_one, hPadInPos.1, hPadInPos.2, Nat.zero_lt_one, hOutPos.1, hOutPos.2,
                Or.inl rfl, hPadCompat 0 (by simp), hPadCompat 1 (by simp),
                by rw [← hProdPad]; simp [shapeProd], by rw [hOSh]; simp [shapeProd], fun ci hi wi hCi hHi hWi => ?_⟩
              have hCi0 : ci = 0 := by omega
              subst hCi0
              rw [hBcPad, hPSh, hOSh]
              have hFl : flatIndex [1, 1, d1h, w1] [0, 0, hi, wi] = hi * w1 + wi := by
                rw [flatIndex_4d_eq']; simp
              rw [hFl]
              have hUnf2 : unflatten [d1h, w1] (hi * w1 + wi) = [hi, wi] := by
                simp only [unflatten, shapeProd, Nat.mul_one, Nat.div_one]
                rw [Nat.mul_comm hi w1, Nat.mul_add_div hOutPos.2, Nat.div_eq_of_lt hWi, Nat.add_zero,
                    Nat.mul_add_mod, Nat.mod_eq_of_lt hWi]
              rw [hUnf2]
              unfold broadcastInCoords
              simp only [List.length_cons, List.length_nil, Nat.sub_self, Nat.zero_add,
                show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil,
                List.getD_cons_zero, List.getD_cons_succ]
              by_cases hh : d0h = 1 <;> by_cases hw : w0 = 1 <;> simp [hh, hw, flatIndex, shapeProd]
          obtain ⟨hc0, hh0, hw0, hc1, hh1, hw1, hBcC, hBcH, hBcW, hProdIn4, hProdOut4, hIdxMatch⟩ := hDims4Props
          -- Fast path vs general 4D path
          by_cases hFast : (onnxShapeToCoreShape inShape == [1, 1, w0] &&
              onnxShapeToCoreShape outShape == [1, d1h, w1] && w0 == w1 && d1h > 1) = true
          · simp only [hFast, ↓reduceIte] at h7; cases h7
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hFast
            rcases hFast with ⟨⟨⟨hInC3, hOutC3⟩, hW01⟩, hH1Gt⟩
            subst hW01
            have hC01 : c0 = 1 ∧ d0h = 1 := by
              have hP1 : shapeProd [1, c0, d0h, w0] = w0 := by
                rw [← hProdIn4, ← shapeProd_onnxShapeToCoreShape inShape, hInC3]; simp [shapeProd]
              have hP2 : c0 * d0h * w0 = 1 * w0 := by simpa [shapeProd, Nat.mul_assoc] using hP1
              have hCh1 : c0 * d0h = 1 := Nat.eq_of_mul_eq_mul_right hw0 hP2
              have hC0Le : c0 ≤ 1 := by
                have := Nat.mul_le_mul_left c0 hh0; omega
              have hH0Le : d0h ≤ 1 := by
                have := Nat.mul_le_mul_right d0h hc0; omega
              omega
            have hC11 : c1 = 1 := by
              have hP1 : shapeProd [1, c1, d1h, w0] = d1h * w0 := by
                rw [← hProdOut4, ← shapeProd_onnxShapeToCoreShape outShape, hOutC3]; simp [shapeProd]
              have hP2 : c1 * (d1h * w0) = 1 * (d1h * w0) := by simpa [shapeProd, Nat.mul_assoc] using hP1
              exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hh1 hw0) hP2
            rcases hC01 with ⟨rfl, rfl⟩; subst hC11
            obtain ⟨yCore, hCatEv, hYCoreSh, hYCoreData⟩ :=
              evalConcat_replicate_3d_axis1 hh1 hw0 (liftOnnxToCoreTensorVal tvIn)
                (by rw [liftOnnxToCoreTensorVal_shape, hTvSh, hInC3])
            have hYCoreEq : yCore = liftOnnxToCoreTensorVal ySpec := by
              apply tensorVal_ext_u16 (hYCoreSh.trans (by rw [liftOnnxToCoreTensorVal_shape, hOutC3]))
              intro i hi1 hi2
              have hILt : i < shapeProd [1, 1, d1h, w0] := by rw [hYCoreSh] at hi1; simpa [shapeProd] using hi1
              obtain ⟨ci0, hi, wi, hCi0, hHi, hWi, _, hFlat4⟩ := unflatten_4d_coords' Nat.zero_lt_one hh1 hw0 hILt
              have hCi0Eq : ci0 = 0 := by omega
              subst hCi0Eq
              have hIEq : i = hi * w0 + wi := by
                rw [← hFlat4, flatIndex_4d_eq']; simp
              have h1' : hi * w0 + wi < shapeProd yCore.shape := by rwa [← hIEq]
              have h2' : wi < shapeProd (liftOnnxToCoreTensorVal tvIn).shape := by
                rw [liftOnnxToCoreTensorVal_shape, hTvSh, hInC3]; simpa [shapeProd] using hWi
              have hIdx1 : (⟨i, hi1⟩ : Fin (shapeProd yCore.shape)) = ⟨hi * w0 + wi, h1'⟩ := Fin.ext hIEq
              rw [hIdx1, hYCoreData hi wi hHi hWi h1' h2']
              dsimp only [liftOnnxToCoreTensorVal, ySpec]
              have hOutFlat : flatIndex [1, 1, d1h, w0] [0, 0, hi, wi] = i := hFlat4
              have hInFlat := hIdxMatch 0 hi wi Nat.zero_lt_one hHi hWi
              rw [hOutFlat] at hInFlat
              have hInFlat' : flatIndex tvIn.shape (broadcastInCoords tvIn.shape outShape.length (unflatten outShape i)) = wi := by
                rw [hInFlat, flatIndex_4d_eq']
                by_cases hw1 : w0 = 1 <;> simp [hw1] <;> omega
              have hWiIn : wi < shapeProd tvIn.shape := by
                rw [← shapeProd_onnxShapeToCoreShape tvIn.shape, hTvSh, hInC3]; simpa [shapeProd] using hWi
              simp only [hInFlat', hWiIn, ↓reduceDIte]
            have hCatNd := evalNode_concat_replicate_4d envCore (if nd.name.isEmpty then nd.outputs[0]! else nd.name)
              1 d1h inVid st.nextVid [1, d1h, w0] (liftOnnxToCoreTensorVal tvIn) yCore hCoreIn hCatEv hYCoreSh
            rw [hYCoreEq] at hCatNd
            have hArrEq : ([1, d1h, w0] : List Nat).toArray = #[1, d1h, w0] := rfl
            rw [hArrEq] at hCatNd
            have hNoLut : ∀ n ∈ [({ name := if nd.name.isEmpty then nd.outputs[0]! else nd.name,
                                    op := .concat 1, inputs := Array.replicate d1h inVid,
                                    outputs := #[(st.nextVid, { shape := #[1, d1h, w0], dtype := .fp16 })] } : IRNode CoreOp)],
                ∀ a, n.op ≠ .lut a := fun n hm a => by rcases List.mem_singleton.mp hm with rfl; intro h; cases h
            refine ⟨_, Env.set envCore st.nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal ySpec)),
              hEvalSpec, by simp only [evalNodes, hCatNd], ?_, fun hNN => ⟨?_, ?_⟩⟩
            · exact lowerStateRel_add_mp_act hRel hFreshEnv (Nat.le_succ _) (Nat.lt_succ_self _)
                rfl hOutDimsSome (Env.set_eq _ _ _)
                (fun v hv => Env.set_ne _ _ _ v (Nat.ne_of_lt hv))
                (fun v hv => by
                  have hGt : st.nextVid < v := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hv
                  rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hGt)]; exact hRel.freshCore v (Nat.le_of_lt hGt))
            · rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLut]; simp only [evalNodes, hCatNd]
            · obtain ⟨tv0, hO0, hNN0⟩ := hNN.1 nd.inputs[0]! inVid inShape hLu
              have hEq : tv0 = tvIn := Option.some.inj (hO0.symm.trans hOnnxIn)
              subst hEq
              exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN (hYSpecNN hNN0)
          · -- General 4D path: pre-reshape -> emitExpand4D -> post-reshape
            have hFastF : (onnxShapeToCoreShape inShape == [1, 1, w0] &&
                onnxShapeToCoreShape outShape == [1, d1h, w1] && w0 == w1 && d1h > 1) = false :=
              Bool.eq_false_iff.mpr hFast
            simp only [hFastF, Bool.false_eq_true, ↓reduceIte] at h7
            let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
            let inCoreSh := onnxShapeToCoreShape inShape
            let outCoreSh := onnxShapeToCoreShape outShape
            let in4Sh := [1, c0, d0h, w0]
            let out4Sh := [1, c1, d1h, w1]
            let tvIn4 : TensorVal UInt16 := {
              shape := in4Sh
              data := fun idx => (liftOnnxToCoreTensorVal tvIn).data ⟨idx.val, by
                rw [liftOnnxToCoreTensorVal_shape, shapeProd_onnxShapeToCoreShape, hTvSh, hProdIn4]; exact idx.isLt⟩
            }
            -- Pre-reshape step
            have hPreStep : ∃ (nv1 vIn4 : Nat) (preNds : List (IRNode CoreOp)) (env1 : Env CoreQuantScalar),
                (if inCoreSh == in4Sh then (st.nextVid, inVid, [])
                 else emitReshapeBridged s!"{baseName}_epre" inVid inCoreSh in4Sh st.nextVid) = (nv1, vIn4, preNds) ∧
                st.nextVid ≤ nv1 ∧ vIn4 < nv1 ∧
                (∀ n ∈ preNds, ∀ a, n.op ≠ .lut a) ∧
                evalNodes onnxCoreQuantSem envCore preNds = some env1 ∧
                env1 vIn4 = some (liftFp16Tensor tvIn4) ∧
                (∀ v, v < st.nextVid → env1 v = envCore v) ∧
                (∀ v, nv1 ≤ v → env1 v = envCore v) := by
              by_cases hEq : inCoreSh = in4Sh
              · simp only [hEq, beq_self_eq_true, ↓reduceIte]
                have hTvEq : liftOnnxToCoreTensorVal tvIn = tvIn4 := by
                  apply tensorVal_ext_u16 (by rw [liftOnnxToCoreTensorVal_shape, hTvSh]; exact hEq)
                  intro i _ _; rfl
                exact ⟨st.nextVid, inVid, [], envCore, rfl, Nat.le_refl _, hInLt, (fun _ h => by cases h),
                  rfl, hTvEq ▸ hCoreIn, (fun _ _ => rfl), (fun _ _ => rfl)⟩
              · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte]
                cases hEm : emitReshapeBridged s!"{baseName}_epre" inVid inCoreSh in4Sh st.nextVid with
                | mk nv1 p1 =>
                  rcases p1 with ⟨vIn4, preNds⟩
                  have hRsh : evalReshape in4Sh.toArray (liftOnnxToCoreTensorVal tvIn) = some tvIn4 := by
                    unfold evalReshape
                    have hP : shapeProd (liftOnnxToCoreTensorVal tvIn).shape = shapeProd in4Sh := by
                      rw [liftOnnxToCoreTensorVal_shape, shapeProd_onnxShapeToCoreShape, hTvSh, hProdIn4]
                    have hPos4 : in4Sh.toArray.all (· > 0) = true := by
                      rw [← Array.all_toList]; simp [in4Sh, hc0, hh0, hw0]
                    simp only [List.toList_toArray, hP, ↓reduceDIte, hPos4, ↓reduceIte]; rfl
                  obtain ⟨envMid, rfl, hGe, hNoL, hEv, hLo, hHi⟩ :=
                    emitReshapeBridged_sim hEm hInLt hCoreIn (by rw [liftOnnxToCoreTensorVal_shape, hTvSh]) hRsh
                  exact ⟨vIn4 + 1, vIn4, preNds, Env.set envMid vIn4 (liftFp16Tensor tvIn4), rfl,
                    Nat.le_trans hGe (Nat.le_succ _), Nat.lt_succ_self _, hNoL, hEv, Env.set_eq _ _ _,
                    fun v hv => by rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv hGe)), hLo v hv],
                    fun v hv => by
                      have hGt : vIn4 < v := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hv
                      rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hGt), hHi v (Nat.le_of_lt hGt)]⟩
            obtain ⟨nv1, vIn4, preNds, env1, hPreEq, hLe1, hVIn4Lt, hNoL1, hEv1, hCore1, hLo1, hHi1⟩ := hPreStep
            rw [hPreEq] at h7; dsimp only at h7
            cases hEmExp : emitExpand4D baseName vIn4 c0 d0h w0 c1 d1h w1 nv1 with
            | mk nv2 p2 =>
              rcases p2 with ⟨vExp4, expNds⟩
              rw [hEmExp] at h7; dsimp only at h7
              obtain ⟨y4, env2, hLe2, hVExpLt, hNoL2, hEv2, hCore2, hLo2, hHi2, hY4Sh, hY4Data⟩ :=
                emitExpand4D_sim hEmExp hc0 hh0 hw0 hc1 hh1 hw1 hBcC hBcH hBcW hVIn4Lt hCore1 rfl
              -- Verify `y4` matches `ySpec` at every flat index!
              have hY4DataSpec : ∀ (i : Nat) (h1' : i < shapeProd y4.shape) (h2' : i < shapeProd ySpec.shape),
                  y4.data ⟨i, h1'⟩ = ySpec.data ⟨i, h2'⟩ := by
                intro i h1' h2'
                have hILt : i < shapeProd [1, c1, d1h, w1] := by rw [← hY4Sh]; exact h1'
                obtain ⟨ci, hi, wi, hCi, hHi, hWi, _, hFlat4⟩ := unflatten_4d_coords' hc1 hh1 hw1 hILt
                have hA : flatIndex [1, c1, d1h, w1] [0, ci, hi, wi] < shapeProd y4.shape := by rwa [hFlat4]
                have hB : flatIndex [1, c0, d0h, w0] [0, if c0 = 1 then 0 else ci, if d0h = 1 then 0 else hi, if w0 = 1 then 0 else wi] < shapeProd tvIn4.shape :=
                  flatIndex_4d_lt' (by split <;> omega) (by split <;> omega) (by split <;> omega)
                have hIdxEq : (⟨i, h1'⟩ : Fin (shapeProd y4.shape)) = ⟨flatIndex [1, c1, d1h, w1] [0, ci, hi, wi], hA⟩ :=
                  Fin.ext hFlat4.symm
                rw [hIdxEq, hY4Data ci hi wi hCi hHi hWi hA hB]
                dsimp only [tvIn4, liftOnnxToCoreTensorVal, ySpec]
                have hM := hIdxMatch ci hi wi hCi hHi hWi
                rw [hFlat4] at hM
                rw [hM]
                have hBLt : flatIndex [1, c0, d0h, w0] [0, if c0 = 1 then 0 else ci, if d0h = 1 then 0 else hi, if w0 = 1 then 0 else wi] < shapeProd tvIn.shape := by
                  rw [hTvSh, hProdIn4]; exact hB
                simp only [hBLt, ↓reduceDIte]
              -- Post-reshape step
              have hPostStep : ∃ (nv3 outVid : Nat) (postNds : List (IRNode CoreOp)) (env3 : Env CoreQuantScalar),
                  (if outCoreSh == out4Sh then (nv2, vExp4, [])
                   else emitReshapeBridged baseName vExp4 out4Sh outCoreSh nv2) = (nv3, outVid, postNds) ∧
                  nv2 ≤ nv3 ∧ outVid < nv3 ∧
                  (∀ n ∈ postNds, ∀ a, n.op ≠ .lut a) ∧
                  evalNodes onnxCoreQuantSem env2 postNds = some env3 ∧
                  env3 outVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal ySpec)) ∧
                  (∀ v, v < nv2 → env3 v = env2 v) ∧
                  (∀ v, nv3 ≤ v → env3 v = env2 v) := by
                by_cases hEq : outCoreSh = out4Sh
                · simp only [hEq, beq_self_eq_true, ↓reduceIte]
                  have hYEq : y4 = liftOnnxToCoreTensorVal ySpec := by
                    apply tensorVal_ext_u16 (hY4Sh.trans hEq.symm)
                    intro i hi1 hi2
                    have hi2' : i < shapeProd ySpec.shape := by
                      rw [liftOnnxToCoreTensorVal_shape, shapeProd_onnxShapeToCoreShape] at hi2; exact hi2
                    exact hY4DataSpec i hi1 hi2'
                  exact ⟨nv2, vExp4, [], env2, rfl, Nat.le_refl _, hVExpLt, (fun _ h => by cases h),
                    rfl, hYEq ▸ hCore2, (fun _ _ => rfl), (fun _ _ => rfl)⟩
                · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte]
                  cases hEm : emitReshapeBridged baseName vExp4 out4Sh outCoreSh nv2 with
                  | mk nv3 p3 =>
                    rcases p3 with ⟨outVid, postNds⟩
                    have hRsh : evalReshape outCoreSh.toArray y4 = some (liftOnnxToCoreTensorVal ySpec) := by
                      unfold evalReshape
                      have hP : shapeProd y4.shape = shapeProd outCoreSh := by
                        rw [hY4Sh, ← hProdOut4]; exact (shapeProd_onnxShapeToCoreShape outShape).symm
                      have hPosOutC : outCoreSh.toArray.all (· > 0) = true := by
                        rw [← Array.all_toList]
                        have hLog := (onnxShapeToDims?_eq_logicalToDims?_core outShape).symm.trans
                          (Option.isSome_iff_exists.mp hOutDimsSome).choose_spec
                        simpa using logicalToDims?_pos hLog
                      simp only [List.toList_toArray, hP, ↓reduceDIte, hPosOutC, ↓reduceIte, Option.some.injEq]
                      apply tensorVal_ext_u16
                      · rfl
                      · intro i hi1 hi2
                        have hi2' : i < shapeProd ySpec.shape := by
                          rw [liftOnnxToCoreTensorVal_shape, shapeProd_onnxShapeToCoreShape] at hi2; exact hi2
                        exact hY4DataSpec i (hP ▸ hi1) hi2'
                    obtain ⟨envMid, rfl, hGe, hNoL, hEv, hLo, hHi⟩ :=
                      emitReshapeBridged_sim hEm hVExpLt hCore2 hY4Sh hRsh
                    exact ⟨outVid + 1, outVid, postNds, Env.set envMid outVid (liftFp16Tensor (liftOnnxToCoreTensorVal ySpec)),
                      rfl, Nat.le_trans hGe (Nat.le_succ _), Nat.lt_succ_self _, hNoL, hEv, Env.set_eq _ _ _,
                      fun v hv => by rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv hGe)), hLo v hv],
                      fun v hv => by
                        have hGt : outVid < v := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hv
                        rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hGt), hHi v (Nat.le_of_lt hGt)]⟩
              obtain ⟨nv3, outVid, postNds, env3, hPostEq, hLe3, hOutLt, hNoL3, hEv3, hCore3, hLo3, hHi3⟩ := hPostStep
              rw [hPostEq] at h7; cases h7
              have hNoLutAll : ∀ n ∈ preNds ++ expNds ++ postNds, ∀ a, n.op ≠ .lut a := by
                intro n hm a
                rcases List.mem_append.mp hm with hm12 | hm3
                · rcases List.mem_append.mp hm12 with hm1 | hm2
                  · exact hNoL1 n hm1 a
                  · exact hNoL2 n hm2 a
                · exact hNoL3 n hm3 a
              have hEvAll : evalNodes onnxCoreQuantSem envCore (preNds ++ expNds ++ postNds) = some env3 := by
                rw [evalNodes_append, evalNodes_append, hEv1, Option.bind_some, hEv2, Option.bind_some, hEv3]
              refine ⟨_, env3, hEvalSpec, hEvAll, ?_, fun hNN => ⟨?_, ?_⟩⟩
              · exact lowerStateRel_add_mp_act hRel hFreshEnv (Nat.le_trans hLe1 (Nat.le_trans hLe2 hLe3)) hOutLt rfl hOutDimsSome hCore3
                  (fun v hv => by
                    rw [hLo3 v (Nat.lt_of_lt_of_le hv (Nat.le_trans hLe1 hLe2)),
                        hLo2 v (Nat.lt_of_lt_of_le hv hLe1), hLo1 v hv])
                  (fun v hv => by
                    rw [hHi3 v hv, hHi2 v (Nat.le_trans hLe3 hv),
                        hHi1 v (Nat.le_trans (Nat.le_trans hLe2 hLe3) hv)]
                    exact hRel.freshCore v (Nat.le_trans (Nat.le_trans hLe1 (Nat.le_trans hLe2 hLe3)) hv))
              · rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLutAll]; exact hEvAll
              · obtain ⟨tv0, hO0, hNN0⟩ := hNN.1 nd.inputs[0]! inVid inShape hLu
                have hEq : tv0 = tvIn := Option.some.inj (hO0.symm.trans hOnnxIn)
                subst hEq
                exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN (hYSpecNN hNN0)

-- ============================================================================
-- 5. `lowerGatherAct_sim`
-- ============================================================================

private theorem normalizeGatherIndicesAux_props {axDim : Nat} :
    ∀ (raw : List Int) (norm : List Nat),
      normalizeGatherIndicesAux axDim raw = .ok norm →
      norm.length = raw.length ∧ ∀ x ∈ norm, x < axDim
  | [], norm, h => by cases h; exact ⟨rfl, fun _ hm => by cases hm⟩
  | v :: rest, norm, h => by
    unfold normalizeGatherIndicesAux at h
    dsimp only at h
    let vn : Int := if v < 0 then v + (axDim : Int) else v
    by_cases hBad : (decide (vn < 0) || decide (vn ≥ (axDim : Int))) = true
    · simp only [vn, hBad, ↓reduceIte] at h; cases h
    · have hGood := Bool.eq_false_iff.mpr hBad
      simp only [vn, hGood, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨tl, hTl, hP⟩ := except_bind_ok h; cases hP
      obtain ⟨hLen, hMem⟩ := normalizeGatherIndicesAux_props rest tl hTl
      have hLt : vn.toNat < axDim := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hGood; omega
      refine ⟨by simp [hLen], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hLt
      · exact hMem x hx'

private theorem gather_canon4_k_split {α : Type} {inShape : List Nat} {ax : Nat}
    {k : (Nat × Nat × Nat × Nat) → Except String α} {v : α}
    (h : (match inShape with
          | [1, c, h, w] => pure (c, h, w, ax) >>= k
          | [d0, d1, d2] => pure (d0, d1, d2, ax + 1) >>= k
          | [1, c] => if ax == 0 then pure (1, 1, c, 2) >>= k else pure (c, 1, 1, 1) >>= k
          | [m, k0] => pure (1, m, k0, ax + 2) >>= k
          | _ => throw s!"lowerOnnxToCore: activation Gather unsupported input shape {inShape}" >>= k) = Except.ok v) :
    ∃ c h w ax4,
      ((inShape = [1, c, h, w] ∧ ax4 = ax) ∨
       (inShape = [c, h, w] ∧ ax4 = ax + 1) ∨
       (inShape = [1, w] ∧ ax = 0 ∧ c = 1 ∧ h = 1 ∧ ax4 = 2) ∨
       (inShape = [1, c] ∧ ax ≠ 0 ∧ h = 1 ∧ w = 1 ∧ ax4 = 1) ∨
       (inShape = [h, w] ∧ c = 1 ∧ ax4 = ax + 2)) ∧
      k (c, h, w, ax4) = Except.ok v := by
  split at h
  · exact ⟨_, _, _, _, Or.inl ⟨rfl, rfl⟩, h⟩
  · exact ⟨_, _, _, _, Or.inr (Or.inl ⟨rfl, rfl⟩), h⟩
  · rename_i c'
    by_cases hAx0 : ax = 0
    · simp only [hAx0, beq_self_eq_true, ↓reduceIte] at h
      exact ⟨1, 1, c', 2, Or.inr (Or.inr (Or.inl ⟨rfl, hAx0, rfl, rfl, rfl⟩)), h⟩
    · have hAx0F : (ax == 0) = false := beq_false_of_ne hAx0
      simp only [hAx0F, Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨c', 1, 1, 1, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hAx0, rfl, rfl, rfl⟩))), h⟩
  · exact ⟨1, _, _, _, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))), h⟩
  · cases h

private theorem gather_fast_or_gen_split {α : Type}
    {inShape : List Nat} {ax : Nat} {idxSh : List Nat} {normIdx : List Nat}
    {fFast : Nat → Nat → Except String α} {kGen : Except String α} {v : α}
    (h : (match inShape, ax, idxSh, normIdx with
          | [1, _, k], 1, [], [sel] => fFast k sel
          | _, _, _, _ => kGen) = Except.ok v) :
    (∃ m k sel, inShape = [1, m, k] ∧ ax = 1 ∧ idxSh = [] ∧ normIdx = [sel] ∧ fFast k sel = Except.ok v) ∨
    kGen = Except.ok v := by
  split at h
  · exact Or.inl ⟨_, _, _, rfl, rfl, rfl, rfl, h⟩
  · exact Or.inr h

private theorem evalSlice_3d_axis1 {m k sel : Nat} (hm : 0 < m) (hk : 0 < k) (hSel : sel < m)
    (t : TensorVal UInt16) (hSh : t.shape = [1, m, k]) :
    ∃ y : TensorVal UInt16,
      evalSlice #[0, sel, 0] #[1, sel + 1, k] #[1, 1, 1] t = some y ∧
      y.shape = [1, 1, k] ∧
      ∀ (ki : Nat) (h1 : ki < shapeProd y.shape) (h2 : sel * k + ki < shapeProd t.shape),
        y.data ⟨ki, h1⟩ = t.data ⟨sel * k + ki, h2⟩ := by
  have hDim1 : sliceAxisDim sel (sel + 1) 1 = 1 := by
    unfold sliceAxisDim
    have hF : (1 == 0 || decide (sel + 1 ≤ sel)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by decide, by omega⟩
    simp only [hF, Bool.false_eq_true, ↓reduceIte]; omega
  have hDimFull : ∀ d, 0 < d → sliceAxisDim 0 d 1 = d := by
    intro d hd; unfold sliceAxisDim
    have hF : (1 == 0 || decide (d ≤ 0)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by decide, by omega⟩
    simp only [hF, Bool.false_eq_true, ↓reduceIte]; omega
  have hVal : validSliceParams t.shape #[0, sel, 0] #[1, sel + 1, k] #[1, 1, 1] = true := by
    rw [hSh]; unfold validSliceParams
    rw [show List.range ([1, m, k] : List Nat).length = [0, 1, 2] from rfl]
    simp only [List.length_cons, List.length_nil, List.size_toArray, List.all_cons, List.all_nil,
      Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, List.getD_cons_zero, List.getD_cons_succ,
      show (#[0, sel, 0] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, sel, 0] : Array Nat).getD 1 0 = sel from rfl,
      show (#[0, sel, 0] : Array Nat).getD 2 0 = 0 from rfl,
      show (#[1, sel + 1, k] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, sel + 1, k] : Array Nat).getD 1 0 = sel + 1 from rfl,
      show (#[1, sel + 1, k] : Array Nat).getD 2 0 = k from rfl,
      show (#[1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
      show (#[1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl]
    refine ⟨⟨⟨rfl, rfl⟩, rfl⟩, ?_⟩; omega
  have hPos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hm, hk]
  have hNInPos : 0 < shapeProd t.shape := by rw [hSh]; simp [shapeProd, hm, hk]
  have hSlSh : sliceShape t.shape #[0, sel, 0] #[1, sel + 1, k] #[1, 1, 1] = [1, 1, k] := by
    rw [hSh]; unfold sliceShape
    rw [show List.range ([1, m, k] : List Nat).length = [0, 1, 2] from rfl]
    simp only [List.map_cons, List.map_nil,
      show (#[0, sel, 0] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, sel, 0] : Array Nat).getD 1 0 = sel from rfl,
      show (#[0, sel, 0] : Array Nat).getD 2 0 = 0 from rfl,
      show (#[1, sel + 1, k] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, sel + 1, k] : Array Nat).getD 1 0 = sel + 1 from rfl,
      show (#[1, sel + 1, k] : Array Nat).getD 2 0 = k from rfl,
      show (#[1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
      show (#[1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl,
      hDim1, hDimFull 1 Nat.zero_lt_one, hDimFull k hk]
  unfold evalSlice; rw [hVal, hPos]; simp only [Bool.and_self, ↓reduceIte, dite_eq_left hNInPos]
  refine ⟨_, rfl, hSlSh, fun ki h1 h2 => ?_⟩
  have hKiLt : ki < k := by rw [hSlSh] at h1; simpa [shapeProd] using h1
  dsimp only
  have hFl : flatIndex t.shape ((List.range t.shape.length).map fun i =>
      #[0, sel, 0].getD i 0 + (unflatten (sliceShape t.shape #[0, sel, 0] #[1, sel + 1, k] #[1, 1, 1]) ki).getD i 0 *
        #[1, 1, 1].getD i 0) = sel * k + ki := by
    rw [hSlSh, hSh]
    rw [show List.range ([1, m, k] : List Nat).length = [0, 1, 2] from rfl]
    simp only [unflatten, shapeProd, Nat.one_mul, Nat.mul_one, Nat.div_one,
      Nat.div_eq_of_lt hKiLt, Nat.mod_eq_of_lt hKiLt, List.map_cons, List.map_nil,
      List.getD_cons_zero, List.getD_cons_succ,
      show (#[0, sel, 0] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, sel, 0] : Array Nat).getD 1 0 = sel from rfl,
      show (#[0, sel, 0] : Array Nat).getD 2 0 = 0 from rfl,
      show (#[1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
      show (#[1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl,
      flatIndex, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.mul_one]
  simp only [hFl, h2, ↓reduceDIte]

theorem lowerGatherAct_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hNotI64 : (nd.inputs.size >= 1 && (onnxInt64EnvLookup st.int64Inits nd.inputs[0]!).isSome) = false)
    (hOp : nd.opType = "Gather")
    (hStep : lowerGatherAct st nd = .ok (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerGatherAct at hStep
  obtain ⟨hIO, h1⟩ := except_ite_throw_any_rt hStep
  obtain ⟨rawAxis, hRawAx, h2⟩ := except_bind_ok h1
  have hOut1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hIn2 : nd.inputs.size = 2 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.1
  have hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
    (isNameBoundInState_false_parts (hOutProps nd.outputs[0]! (by rw [array_toList_singleton hOut1]; simp)).2).1
  have hNotI640 : (onnxInt64EnvLookup evalSt.int64Inits nd.inputs[0]!).isSome = false := by
    rw [← hRel.int64InitsEq]
    have hG1 : nd.inputs.size ≥ 1 := by omega
    rw [decide_eq_true hG1, Bool.true_and] at hNotI64
    exact hNotI64
  cases hIdx : onnxInt64EnvLookup st.int64Inits nd.inputs[1]! with
  | none => simp [hIdx] at h2
  | some idxSpec =>
    simp only [hIdx] at h2
    obtain ⟨hIdxRk, h3⟩ := except_ite_prop_throw_any_rt h2
    have hIdxLe1 : idxSpec.shape.length ≤ 1 := Nat.le_of_not_lt hIdxRk
    have hIdxE : onnxInt64EnvLookup evalSt.int64Inits nd.inputs[1]! = some idxSpec := by
      rw [← hRel.int64InitsEq]; exact hIdx
    -- Branch A: rank-5 symbolic view collapse
    cases hSv : lookupSymView st.symViews nd.inputs[0]! with
    | some sv =>
      simp only [hSv] at h3
      cases sv with
      | packedReshape _ _ _ _ _ _ | packedSliced _ _ _ _ _ _ _ _ | flatView _ _ _ => cases h3
      | packedPermuted baseVid baseSh s k h dh batchFirst swapSH =>
        dsimp only at h3
        obtain ⟨hAxBnd, h4⟩ := except_ite_throw_any_rt h3
        obtain ⟨hExpAx, h5⟩ := except_ite_throw_any_rt h4
        obtain ⟨normIdx, hNorm, h6⟩ := except_bind_ok h5
        cases normIdx with
        | nil => cases h6
        | cons sel restN =>
          cases restN with
          | cons _ _ => cases h6
          | nil =>
            dsimp only at h6
            obtain ⟨hOutDimsN, h7⟩ := except_ite_throw_any_rt h6
            obtain ⟨pC, hEmC, hPure⟩ := except_bind_ok h7
            rcases pC with ⟨nv1, outVid, ndsC⟩
            dsimp only at hPure
            cases hPure
            have hOutDimsSome : (onnxShapeToDims? (if swapSH then [1, h, s, dh] else [1, s, h, dh])).isSome = true := by
              cases hX : onnxShapeToDims? (if swapSH then [1, h, s, dh] else [1, s, h, dh]) <;> simp [hX] at hOutDimsN ⊢
            obtain ⟨tvSv, hOnnxSv, hSvValid, _⟩ := hRel.symValid nd.inputs[0]! _ hSv
            rcases hSvValid with ⟨hTvSvSh, hs, hk, hh, hdh, hBSh, hBaseLt, _, baseTv, hBaseCore, hBaseTvSh, hPermData⟩
            have hBaseTvSh2 : baseTv.shape = [1, s, k * h * dh] ∨ baseTv.shape = [1, 1, s, k * h * dh] := by
              cases hBSh with
              | inl h1 => rw [h1] at hBaseTvSh; exact Or.inl hBaseTvSh
              | inr h2 => rw [h2] at hBaseTvSh; exact Or.inr hBaseTvSh
            obtain ⟨_, hSelBnd⟩ := normalizeGatherIndicesAux_props idxSpec.values.toList [sel] hNorm
            have hSelLt : sel < k := hSelBnd sel List.mem_cons_self
            obtain ⟨yCore, envCore', hLe1, hOutLt, hNoLut, hEvCore, hCoreOut, hLo, hHi, hYCoreSh, hYCoreData⟩ :=
              emitPackedRank5Collapse4D_sim hEmC hs hk hh hdh hSelLt hBaseTvSh2 hBaseLt hBaseCore
            have hIdxEmpty : idxSpec.shape = [] := by
              simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false', List.isEmpty_iff] at hExpAx
              exact hExpAx.2
            have hAxEq : (if rawAxis < 0 then rawAxis + (5 : Int) else rawAxis).toNat = if batchFirst then 1 else 0 := by
              simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hExpAx; exact hExpAx.1
            -- Show `evalOnnxGatherAct` produces `yCore` bit-for-bit!
            have hOutShEq : tvSv.shape.take (if batchFirst then 1 else 0) ++ idxSpec.shape ++
                tvSv.shape.drop ((if batchFirst then 1 else 0) + 1) = (if swapSH then [1, h, s, dh] else [1, s, h, dh]) := by
              rw [hTvSvSh, hIdxEmpty]; cases batchFirst <;> cases swapSH <;> rfl
            have hNInPos : 0 < shapeProd tvSv.shape := by
              rw [hTvSvSh]; cases batchFirst <;> cases swapSH <;> simp [OnnxSymView.shape, shapeProd, hs, hk, hh, hdh]
            have hOutPos : (if swapSH then [1, h, s, dh] else [1, s, h, dh]).all (· > 0) = true := by
              cases swapSH <;> simp [hs, hh, hdh]
            have hAxDim : tvSv.shape.getD (if batchFirst then 1 else 0) 0 = k := by
              rw [hTvSvSh]; cases batchFirst <;> cases swapSH <;> rfl
            have hRk5 : tvSv.shape.length = 5 := by
              rw [hTvSvSh]; cases batchFirst <;> cases swapSH <;> rfl
            have hPostSize : shapeProd (tvSv.shape.drop ((if batchFirst then 1 else 0) + 1)) = h * s * dh := by
              rw [hTvSvSh]; cases batchFirst <;> cases swapSH <;>
                simp [OnnxSymView.shape, shapeProd, Nat.mul_comm, Nat.mul_left_comm]
            have hAxBnd' : (decide ((if rawAxis < 0 then rawAxis + ((5 : Nat) : Int) else rawAxis) < 0) ||
                decide ((if rawAxis < 0 then rawAxis + ((5 : Nat) : Int) else rawAxis) ≥ ((5 : Nat) : Int))) = false := hAxBnd
            have hAxEq' : (if rawAxis < 0 then rawAxis + ((5 : Nat) : Int) else rawAxis).toNat = if batchFirst then 1 else 0 := hAxEq
            have hEvalAct : evalOnnxGatherAct evalSt nd = .ok { evalSt with env := (nd.outputs[0]!, yCore) :: evalSt.env } := by
              unfold evalOnnxGatherAct
              simp only [bind, Except.bind, pure, Except.pure, hIO, hRawAx, hOnnxSv, hIdxE, hIdxRk,
                hRk5, show (5 == 0) = false from rfl, hAxBnd', hAxEq', hAxDim, hNorm,
                hOutShEq, hOutPos, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hNInPos, ↓reduceDIte]
              apply congrArg (fun tv => (Except.ok { evalSt with env := (nd.outputs[0]!, tv) :: evalSt.env } : Except String OnnxEvalState))
              apply tensorVal_ext_u16
              · dsimp only; rw [hRk5, hAxEq', hOutShEq, hYCoreSh]
              · intro i hi1 hi2
                have hPPos : 0 < h * s * dh := Nat.mul_pos (Nat.mul_pos hh hs) hdh
                have hPNe : (h * s * dh == 0) = false := beq_false_of_ne (Nat.ne_of_gt hPPos)
                dsimp only
                simp only [hPostSize, hIdxEmpty, shapeProd, Nat.mod_one, Nat.div_one,
                  hPNe, show (1 == 0) = false from rfl, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                have hILt : i < h * s * dh := by
                  have h2' : i < shapeProd (if swapSH then [1, h, s, dh] else [1, s, h, dh]) := hYCoreSh ▸ hi2
                  cases swapSH <;> (simp only [↓reduceIte, Bool.false_eq_true] at h2'; simpa [shapeProd, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h2')
                simp only [Nat.mod_eq_of_lt hILt, Nat.div_eq_of_lt hILt, Nat.zero_mul, Nat.zero_add,
                  show (#[sel] : Array Nat).getD 0 0 = sel from rfl]
                have hFlatSvLt : sel * (h * s * dh) + i < shapeProd tvSv.shape := by
                  have hProdSv : shapeProd tvSv.shape = k * (h * s * dh) := by
                    rw [hTvSvSh]; cases batchFirst <;> cases swapSH <;> simp [OnnxSymView.shape, shapeProd, Nat.mul_comm, Nat.mul_left_comm]
                  rw [hProdSv]
                  have hMul : (sel + 1) * (h * s * dh) ≤ k * (h * s * dh) := Nat.mul_le_mul_right _ hSelLt
                  rw [Nat.add_mul, Nat.one_mul] at hMul; omega
                simp only [hFlatSvLt, ↓reduceDIte]
                cases swapSH with
                | true =>
                  obtain ⟨hi, si, di, hHi, hSi, hDi, _, hFl⟩ := unflatten_4d_coords' hh hs hdh (hYCoreSh ▸ hi2)
                  have hIEq : i = (hi * s + si) * dh + di := by
                    rw [← hFl, flatIndex_4d_eq', Nat.add_mul, Nat.mul_assoc]
                  have hOutSv : sel * (h * s * dh) + i = ((sel * h + hi) * s + si) * dh + di := by
                    rw [hIEq]; simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
                  have hInBaseLt : ((si * k + sel) * h + hi) * dh + di < shapeProd baseTv.shape := by
                    have hProdB : shapeProd baseTv.shape = s * k * h * dh := by
                      rcases hBaseTvSh2 with hB | hB <;> rw [hB] <;> simp [shapeProd, Nat.mul_assoc]
                    rw [hProdB]
                    have h1' : hi * dh + di < h * dh := by
                      have := Nat.mul_le_mul_right dh (Nat.succ_le_of_lt hHi); rw [Nat.succ_mul] at this; omega
                    have h2' : (si * k + sel) < s * k := by
                      have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hSi); rw [Nat.succ_mul] at this; omega
                    have h3' := Nat.mul_le_mul_right (h * dh) (Nat.succ_le_of_lt h2')
                    rw [Nat.succ_mul] at h3'
                    have : ((si * k + sel) * h + hi) * dh + di = (si * k + sel) * (h * dh) + (hi * dh + di) := by
                      simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
                    have : s * k * h * dh = (s * k) * (h * dh) := by simp [Nat.mul_assoc]
                    omega
                  have h1p := hPermData sel si hi di hSelLt hSi hHi hDi (by rwa [← hOutSv]) hInBaseLt
                  have h2p := hYCoreData si hi di hSi hHi hDi (by rwa [← hIEq]) hInBaseLt
                  simp only [↓reduceIte] at h1p h2p
                  have hEq1 : (⟨sel * (h * s * dh) + i, hFlatSvLt⟩ : Fin (shapeProd tvSv.shape)) =
                      ⟨((sel * h + hi) * s + si) * dh + di, by rwa [← hOutSv]⟩ := Fin.ext hOutSv
                  have hEq2 : (⟨i, hi2⟩ : Fin (shapeProd yCore.shape)) =
                      ⟨(hi * s + si) * dh + di, by rwa [← hIEq]⟩ := Fin.ext hIEq
                  rw [hEq1, h1p, hEq2, h2p]
                | false =>
                  obtain ⟨si, hi, di, hSi, hHi, hDi, _, hFl⟩ := unflatten_4d_coords' hs hh hdh (hYCoreSh ▸ hi2)
                  have hIEq : i = (si * h + hi) * dh + di := by
                    rw [← hFl, flatIndex_4d_eq', Nat.add_mul, Nat.mul_assoc]
                  have hOutSv : sel * (h * s * dh) + i = ((sel * s + si) * h + hi) * dh + di := by
                    rw [hIEq]; simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
                    rw [Nat.mul_left_comm h s dh]
                  have hInBaseLt : ((si * k + sel) * h + hi) * dh + di < shapeProd baseTv.shape := by
                    have hProdB : shapeProd baseTv.shape = s * k * h * dh := by
                      rcases hBaseTvSh2 with hB | hB <;> rw [hB] <;> simp [shapeProd, Nat.mul_assoc]
                    rw [hProdB]
                    have h1' : hi * dh + di < h * dh := by
                      have := Nat.mul_le_mul_right dh (Nat.succ_le_of_lt hHi); rw [Nat.succ_mul] at this; omega
                    have h2' : (si * k + sel) < s * k := by
                      have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hSi); rw [Nat.succ_mul] at this; omega
                    have h3' := Nat.mul_le_mul_right (h * dh) (Nat.succ_le_of_lt h2')
                    rw [Nat.succ_mul] at h3'
                    have : ((si * k + sel) * h + hi) * dh + di = (si * k + sel) * (h * dh) + (hi * dh + di) := by
                      simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
                    have : s * k * h * dh = (s * k) * (h * dh) := by simp [Nat.mul_assoc]
                    omega
                  have h1p := hPermData sel si hi di hSelLt hSi hHi hDi (by rwa [← hOutSv]) hInBaseLt
                  have h2p := hYCoreData si hi di hSi hHi hDi (by rwa [← hIEq]) hInBaseLt
                  simp only [Bool.false_eq_true, ↓reduceIte] at h1p h2p
                  have hEq1 : (⟨sel * (h * s * dh) + i, hFlatSvLt⟩ : Fin (shapeProd tvSv.shape)) =
                      ⟨((sel * s + si) * h + hi) * dh + di, by rwa [← hOutSv]⟩ := Fin.ext hOutSv
                  have hEq2 : (⟨i, hi2⟩ : Fin (shapeProd yCore.shape)) =
                      ⟨(si * h + hi) * dh + di, by rwa [← hIEq]⟩ := Fin.ext hIEq
                  rw [hEq1, h1p, hEq2, h2p]
            have hEval : evalOnnxNodeExtended opset evalSt nd =
                .ok { evalSt with env := (nd.outputs[0]!, yCore) :: evalSt.env } := by
              unfold evalOnnxNodeExtended evalOnnxGatherExtended
              simp only [bind, Except.bind, hDom, Bool.false_eq_true, ↓reduceIte,
                hFreshEval, hOp, hIO, hNotI640, hIdxE, hIdxLe1, hEvalAct]
            have hLiftY : liftOnnxToCoreTensorVal yCore = yCore := by
              apply liftOnnxToCoreTensorVal_eq_self
              rw [hYCoreSh]; cases swapSH <;> rfl
            refine ⟨_, envCore', hEval, hEvCore, ?_, fun hNN => ⟨?_, ?_⟩⟩
            · exact lowerStateRel_add_mp_act hRel hFreshEnv hLe1 hOutLt hYCoreSh hOutDimsSome
                (hLiftY.symm ▸ hCoreOut) hLo (fun v hv => (hHi v hv).trans (hRel.freshCore v (Nat.le_trans hLe1 hv)))
            · rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLut]; exact hEvCore
            · obtain ⟨tv0, hO0, hNN0⟩ := hNN.2 nd.inputs[0]! _ hSv
              have hEq : tv0 = tvSv := Option.some.inj (hO0.symm.trans hOnnxSv)
              rw [hEq] at hNN0
              have hYCoreNN : ∀ idx, isF16NaN (yCore.data idx) = false := by
                intro idx
                have hPPos : 0 < h * s * dh := Nat.mul_pos (Nat.mul_pos hh hs) hdh
                have hILt : idx.val < h * s * dh := by
                  have hlt : idx.val < shapeProd (if swapSH then [1, h, s, dh] else [1, s, h, dh]) := hYCoreSh ▸ idx.isLt
                  cases swapSH <;> (simp only [↓reduceIte, Bool.false_eq_true] at hlt; simpa [shapeProd, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hlt)
                have hFlatSvLt : sel * (h * s * dh) + idx.val < shapeProd tvSv.shape := by
                  have hProdSv : shapeProd tvSv.shape = k * (h * s * dh) := by
                    rw [hTvSvSh]; cases batchFirst <;> cases swapSH <;> simp [OnnxSymView.shape, shapeProd, Nat.mul_comm, Nat.mul_left_comm]
                  rw [hProdSv]
                  have hMul := Nat.mul_le_mul_right (h * s * dh) (Nat.succ_le_of_lt hSelLt)
                  rw [Nat.succ_mul] at hMul; omega
                -- From hEvalAct, `yCore` is equal to the GatherAct tensor over `tvSv`
                have hValEq : yCore.data idx = tvSv.data ⟨sel * (h * s * dh) + idx.val, hFlatSvLt⟩ := by
                  unfold evalOnnxGatherAct at hEvalAct
                  simp only [bind, Except.bind, pure, Except.pure, hIO, hRawAx, hOnnxSv, hIdxE, hIdxRk,
                    hRk5, show (5 == 0) = false from rfl, hAxBnd', hAxEq', hAxDim, hNorm,
                    hOutShEq, hOutPos, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hNInPos, ↓reduceDIte] at hEvalAct
                  have hEqY := (Prod.mk.inj (List.cons.inj (congrArg OnnxEvalState.env (Except.ok.inj hEvalAct))).1).2
                  have hNotZ : (shapeProd (tvSv.shape.drop ((if batchFirst then 1 else 0) + 1)) == 0 || shapeProd idxSpec.shape == 0) = false := by
                    rw [hPostSize, hIdxEmpty]; simp [shapeProd, Nat.ne_of_gt hPPos]
                  have hDataEq : ∀ (t1 t2 : TensorVal UInt16) (he : t1 = t2) (i : Nat) (h1 : i < shapeProd t1.shape) (h2 : i < shapeProd t2.shape),
                      t1.data ⟨i, h1⟩ = t2.data ⟨i, h2⟩ := by
                    intro t1 t2 he; subst he; intros; rfl
                  have hShTvEq : (tvSv.shape.take (if rawAxis < 0 then rawAxis + ((tvSv.shape.length : Nat) : Int) else rawAxis).toNat ++ idxSpec.shape ++
                      tvSv.shape.drop ((if rawAxis < 0 then rawAxis + ((tvSv.shape.length : Nat) : Int) else rawAxis).toNat + 1)) = yCore.shape := by
                    rw [hRk5, hAxEq', hOutShEq, hYCoreSh]
                  have hD := hDataEq _ yCore hEqY idx.val (hShTvEq.symm ▸ idx.isLt) idx.isLt
                  rw [← hD]; dsimp only
                  have hPNe : (h * s * dh == 0) = false := beq_false_of_ne (Nat.ne_of_gt hPPos)
                  simp only [Bool.false_eq_true, ↓reduceIte, hPostSize, hIdxEmpty, shapeProd,
                    Nat.mod_one, Nat.div_one, Nat.mod_eq_of_lt hILt, Nat.div_eq_of_lt hILt,
                    Nat.zero_mul, Nat.zero_add, show (#[sel] : Array Nat).getD 0 0 = sel from rfl,
                    hFlatSvLt, ↓reduceDIte, hPNe, show (1 == 0) = false from rfl, Bool.or_self]
                rw [hValEq]; exact hNN0 _
              exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN hYCoreNN
    | none =>
      -- Branch B & C: standard activation in `st.mp`
      simp only [hSv] at h3
      obtain ⟨pIn, hAct, h4⟩ := except_bind_ok h3
      rcases pIn with ⟨inVid, inShape⟩
      dsimp only at h4
      obtain ⟨hRkNe0, h5⟩ := except_ite_throw_any_rt h4
      obtain ⟨hAxBnd, h6⟩ := except_ite_throw_any_rt h5
      obtain ⟨normIdx, hNorm, h7⟩ := except_bind_ok h6
      obtain ⟨hOutPosB, h8⟩ := except_ite_throw_any_rt h7
      obtain ⟨hOutDimsN, h9⟩ := except_ite_throw_any_rt h8
      obtain ⟨hNormNe, h10⟩ := except_ite_throw_any_rt h9
      let ax := (if rawAxis < 0 then rawAxis + Int.ofNat inShape.length else rawAxis).toNat
      let preShape := inShape.take ax
      let postShape := inShape.drop (ax + 1)
      let outShape := preShape ++ idxSpec.shape ++ postShape
      have hOutDimsSome : (onnxShapeToDims? outShape).isSome = true := by
        cases hX : onnxShapeToDims? outShape with
        | none => change (onnxShapeToDims? outShape).isNone = false at hOutDimsN; rw [hX] at hOutDimsN; cases hOutDimsN
        | some _ => rfl
      have hLu := lookupActivation_ok hAct
      obtain ⟨hInLt, tvIn, hOnnxIn, hCoreIn, hTvSh, hInDimsFn⟩ := hRel.mpValid nd.inputs[0]! inVid inShape false hLu
      simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
      have hInPos : inShape.all (· > 0) = true :=
        onnxShapeToDims?_all_pos (Option.isSome_iff_exists.mp (hInDimsFn rfl)).choose_spec
      have hNInPos : 0 < shapeProd tvIn.shape := by
        rw [hTvSh]; exact shapeProd_pos_of_all_pos inShape hInPos
      have hOutPos : outShape.all (· > 0) = true := by
        cases h : outShape.all (· > 0) with
        | false => change (!outShape.all (· > 0)) = false at hOutPosB; rw [h] at hOutPosB; cases hOutPosB
        | true => rfl
      obtain ⟨hNormLen, hNormBnds⟩ := normalizeGatherIndicesAux_props idxSpec.values.toList normIdx hNorm
      have hNormNeNil : normIdx ≠ [] := by
        intro h; rw [h] at hNormNe; simp at hNormNe
      have hIdxSizeEq : shapeProd idxSpec.shape = normIdx.length := by
        rw [hNormLen, Array.length_toList, idxSpec.valuesSize]
      let ySpec : TensorVal UInt16 := {
        shape := outShape
        data := fun outIdx =>
          let idxSize := shapeProd idxSpec.shape
          let postSize := shapeProd postShape
          let axPostSize := inShape.getD ax 0 * postSize
          if postSize == 0 || idxSize == 0 then tvIn.data ⟨0, hNInPos⟩
          else
            let postIdx := outIdx.val % postSize
            let rem1 := outIdx.val / postSize
            let idxFlat := rem1 % idxSize
            let preIdx := rem1 / idxSize
            let sel := normIdx.toArray.getD idxFlat 0
            let inFlat := preIdx * axPostSize + sel * postSize + postIdx
            if hlt : inFlat < shapeProd tvIn.shape then tvIn.data ⟨inFlat, hlt⟩ else tvIn.data ⟨0, hNInPos⟩
      }
      have hEvalSpec : evalOnnxNodeExtended opset evalSt nd =
          .ok { evalSt with env := (nd.outputs[0]!, ySpec) :: evalSt.env } := by
        have hNInPos' : 0 < shapeProd inShape := hTvSh ▸ hNInPos
        unfold evalOnnxNodeExtended evalOnnxGatherExtended evalOnnxGatherAct
        simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hOp, hIO, hNotI640, hIdxE, hIdxLe1, hRawAx, hOnnxIn, hIdxRk, hTvSh,
          hRkNe0, hAxBnd, hNorm, hOutPosB, hNInPos', ↓reduceDIte]
        apply congrArg (fun tv => (Except.ok { evalSt with env := (nd.outputs[0]!, tv) :: evalSt.env } : Except String OnnxEvalState))
        dsimp only [ySpec]
        apply tensorVal_ext_u16
        · simp only [hTvSh]; rfl
        · intro i hi1 hi2
          dsimp only [ax, postShape]
          simp only [hTvSh]
          rfl
      have hYSpecNN : (∀ idx, isF16NaN (tvIn.data idx) = false) → ∀ idx, isF16NaN (ySpec.data idx) = false := by
        intro hInNN idx; dsimp only [ySpec]; split
        · exact hInNN _
        · split <;> exact hInNN _
      -- Branch B vs C
      have hNormPos : 0 < normIdx.length := by
        cases hN : normIdx with
        | nil => exact False.elim (hNormNeNil hN)
        | cons _ _ => exact Nat.zero_lt_succ _
      have hFastOrGen :
          (∃ m k sel, inShape = [1, m, k] ∧ ax = 1 ∧ idxSpec.shape = [] ∧ normIdx = [sel] ∧
            (let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
             let slVid := st.nextVid
             let slNd : IRNode CoreOp := {
               name := s!"{baseName}_gsl3"
               op := .slice #[0, sel, 0] #[1, sel + 1, k] #[1, 1, 1]
               inputs := #[inVid]
               outputs := #[(slVid, { shape := #[1, 1, k], dtype := .fp16 })]
             }
             let (nv2, outVid, rshNds) := emitReshapeBridged baseName slVid [1, 1, k] (onnxShapeToCoreShape outShape) (st.nextVid + 1)
             Except.ok ({ st with nextVid := nv2, mp := (nd.outputs[0]!, outVid, outShape, false) :: st.mp }, slNd :: rshNds) =
               (Except.ok (st', nds) : Except String (LowerState × List (IRNode CoreOp))))) ∨
          (∃ c h w ax4,
            ((inShape = [1, c, h, w] ∧ ax4 = ax) ∨
             (inShape = [c, h, w] ∧ ax4 = ax + 1) ∨
             (inShape = [1, w] ∧ ax = 0 ∧ c = 1 ∧ h = 1 ∧ ax4 = 2) ∨
             (inShape = [1, c] ∧ ax ≠ 0 ∧ h = 1 ∧ w = 1 ∧ ax4 = 1) ∨
             (inShape = [h, w] ∧ c = 1 ∧ ax4 = ax + 2)) ∧
            (let inCoreSh := onnxShapeToCoreShape inShape
             let outCoreSh := onnxShapeToCoreShape outShape
             let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
             let in4Sh := [1, c, h, w]
             let gathered4Sh := in4Sh.set ax4 normIdx.length
             let (nv1, vIn4, preNds) :=
               if inCoreSh == in4Sh then (st.nextVid, inVid, [])
               else emitReshapeBridged s!"{baseName}_gpre" inVid inCoreSh in4Sh st.nextVid
             let (nv2, vGath4, gathNds) := emitGatherAxis4D baseName vIn4 c h w ax4 normIdx nv1
             let (nv3, outVid, postNds) :=
               if outCoreSh == gathered4Sh then (nv2, vGath4, [])
               else emitReshapeBridged baseName vGath4 gathered4Sh outCoreSh nv2
             Except.ok ({ st with nextVid := nv3, mp := (nd.outputs[0]!, outVid, outShape, false) :: st.mp },
               preNds ++ gathNds ++ postNds) =
               (Except.ok (st', nds) : Except String (LowerState × List (IRNode CoreOp))))) := by
        rcases gather_fast_or_gen_split h10 with ⟨m, k, sel, hIn3, hAx1, hIdxE0, hNorm1, hF⟩ | hGen
        · exact Or.inl ⟨m, k, sel, hIn3, hAx1, hIdxE0, hNorm1, hF⟩
        · exact Or.inr (gather_canon4_k_split hGen)
      rcases hFastOrGen with ⟨m, k, sel, hIn3, hAx1, hIdxE0, hNorm1, hFastEq⟩ | ⟨c, h, w, ax4, hCanon, h11⟩
      · -- Fast path: [1, m, k], ax = 1, idxSpec.shape = [], normIdx = [sel]
        have hm : 0 < m := by rw [hIn3] at hInPos; simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hInPos; exact hInPos.2.1
        have hk : 0 < k := by rw [hIn3] at hInPos; simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hInPos; exact hInPos.2.2.1
        have hSelLt : sel < m := by
          have hb := hNormBnds sel (by rw [hNorm1]; exact List.mem_cons_self)
          change sel < inShape.getD ax 0 at hb
          rw [hIn3, hAx1] at hb; simpa using hb
        have hLiftSelf : liftOnnxToCoreTensorVal tvIn = tvIn := by
          apply liftOnnxToCoreTensorVal_eq_self; rw [hTvSh, hIn3]; rfl
        obtain ⟨tSl, hSlEv, hSlSh, hSlData⟩ := evalSlice_3d_axis1 hm hk hSelLt tvIn (hTvSh.trans hIn3)
        let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
        let slNd : IRNode CoreOp := {
          name := s!"{baseName}_gsl3"
          op := .slice #[0, sel, 0] #[1, sel + 1, k] #[1, 1, 1]
          inputs := #[inVid]
          outputs := #[(st.nextVid, { shape := #[1, 1, k], dtype := .fp16 })]
        }
        have hSlNd : evalNode onnxCoreQuantSem envCore slNd =
            some (Env.set envCore st.nextVid (liftFp16Tensor tSl)) :=
          evalSingleOutputNode_sem onnxCoreQuantSem envCore slNd [liftFp16Tensor tvIn] st.nextVid _ tSl rfl
            (by simp [slNd, lookupAll, hLiftSelf ▸ hCoreIn])
            (by simp [slNd, onnxCoreQuantSem, mkCoreSemantics,
                  evalSlice_liftFp16Tensor #[0, sel, 0] #[1, sel + 1, k] #[1, 1, 1] tvIn tSl hSlEv])
            (by simpa [slNd] using hSlSh)
        cases hEmR : emitReshapeBridged baseName st.nextVid [1, 1, k] (onnxShapeToCoreShape outShape) (st.nextVid + 1) with
        | mk nv2 p2 =>
          rcases p2 with ⟨outVid, rshNds⟩
          dsimp only at hFastEq
          rw [hEmR] at hFastEq; dsimp only at hFastEq
          cases hFastEq
          have hOutShEq : outShape = [1, k] := by simp [outShape, preShape, postShape, hIn3, hAx1, hIdxE0]
          have hRsh : evalReshape (onnxShapeToCoreShape outShape).toArray tSl =
              some (liftOnnxToCoreTensorVal ySpec) := by
            unfold evalReshape
            have hP : shapeProd tSl.shape = shapeProd (onnxShapeToCoreShape outShape) := by
              rw [hSlSh, shapeProd_onnxShapeToCoreShape, hOutShEq]; simp [shapeProd]
            have hPosC : (onnxShapeToCoreShape outShape).toArray.all (· > 0) = true := by
              rw [← Array.all_toList, hOutShEq]; simp [onnxShapeToCoreShape, hk]
            simp only [List.toList_toArray, hP, ↓reduceDIte, hPosC, ↓reduceIte, Option.some.injEq]
            apply tensorVal_ext_u16 (by simp [liftOnnxToCoreTensorVal, ySpec])
            intro i hi1 hi2
            have hiK : i < k := by
              dsimp only [liftOnnxToCoreTensorVal, ySpec] at hi2
              rw [hOutShEq] at hi2; simpa [onnxShapeToCoreShape, shapeProd] using hi2
            have h2' : sel * k + i < shapeProd tvIn.shape := by
              rw [hTvSh, hIn3]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
              have hMul := Nat.mul_le_mul_right k hSelLt
              rw [Nat.succ_mul] at hMul; omega
            rw [hSlData i (hP ▸ hi1) h2']
            dsimp only [liftOnnxToCoreTensorVal, ySpec, postShape]
            have hPostEq : shapeProd (inShape.drop (ax + 1)) = k := by rw [hIn3, hAx1]; simp [shapeProd]
            have hKNe0 : (k == 0) = false := beq_false_of_ne (Nat.ne_of_gt hk)
            simp only [hPostEq, hIdxE0, shapeProd, hKNe0, show (1 == 0) = false from rfl, Bool.false_or,
              Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hiK, Nat.div_eq_of_lt hiK,
              Nat.zero_mod, Nat.zero_div, Nat.zero_mul, Nat.zero_add, hNorm1,
              show (#[sel] : Array Nat).getD 0 0 = sel from rfl, h2', ↓reduceDIte]
          obtain ⟨envMid, rfl, hGe, hNoLR, hEvR, hLoR, hHiR⟩ :=
            emitReshapeBridged_sim hEmR (Nat.lt_succ_self st.nextVid) (Env.set_eq envCore st.nextVid _) hSlSh hRsh
          have hNoLutAll : ∀ n ∈ slNd :: rshNds, ∀ a, n.op ≠ .lut a := by
            intro n hm a; rcases List.mem_cons.mp hm with rfl | hm'
            · intro h; cases h
            · exact hNoLR n hm' a
          have hEvAll : evalNodes onnxCoreQuantSem envCore (slNd :: rshNds) =
              some (Env.set envMid outVid (liftFp16Tensor (liftOnnxToCoreTensorVal ySpec))) := by
            simp only [evalNodes, hSlNd, hEvR]
          refine ⟨_, Env.set envMid outVid (liftFp16Tensor (liftOnnxToCoreTensorVal ySpec)),
            hEvalSpec, hEvAll, ?_, fun hNN => ⟨?_, ?_⟩⟩
          · exact lowerStateRel_add_mp_act hRel hFreshEnv
              (Nat.le_trans (Nat.le_succ _) (Nat.le_trans hGe (Nat.le_succ _))) (Nat.lt_succ_self _)
              rfl hOutDimsSome (Env.set_eq _ _ _)
              (fun v hv => by
                have hLt1 : v < st.nextVid + 1 := Nat.lt_succ_of_lt hv
                have hLtOut : v < outVid := Nat.lt_of_lt_of_le hLt1 hGe
                rw [Env.set_ne _ _ _ v (Nat.ne_of_lt hLtOut), hLoR v hLt1,
                    Env.set_ne _ _ _ v (Nat.ne_of_lt hv)])
              (fun v hv => by
                have hGe1 : st.nextVid + 1 ≤ v := Nat.le_trans (Nat.le_trans hGe (Nat.le_succ _)) hv
                have hGe0 : st.nextVid ≤ v := Nat.le_trans (Nat.le_succ _) hGe1
                rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hv), hHiR v (Nat.le_trans (Nat.le_succ _) hv),
                    Env.set_ne _ _ _ v (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hGe1))]
                exact hRel.freshCore v hGe0)
          · rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLutAll]; exact hEvAll
          · obtain ⟨tv0, hO0, hNN0⟩ := hNN.1 nd.inputs[0]! inVid inShape hLu
            have hEq : tv0 = tvIn := Option.some.inj (hO0.symm.trans hOnnxIn)
            subst hEq
            exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN (hYSpecNN hNN0)
      · -- General 4D canonical path
        have hAxLtRank : ax < inShape.length := by
          have hB := hAxBnd
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hB
          have hGe0 : ¬((if rawAxis < 0 then rawAxis + (inShape.length : Int) else rawAxis) < 0) := hB.1
          have hLtR : ¬((if rawAxis < 0 then rawAxis + (inShape.length : Int) else rawAxis) ≥ (inShape.length : Int)) := hB.2
          change (if rawAxis < 0 then rawAxis + (inShape.length : Int) else rawAxis).toNat < inShape.length
          omega
        have hCanonProps :
            0 < c ∧ 0 < h ∧ 0 < w ∧ ax4 < 4 ∧
            shapeProd inShape = shapeProd [1, c, h, w] ∧
            shapeProd outShape = shapeProd (([1, c, h, w] : List Nat).set ax4 normIdx.length) ∧
            ([1, c, h, w] : List Nat).getD ax4 0 = inShape.getD ax 0 ∧
            (ax4 = 0 → normIdx.length = 1) ∧
            ∀ (ci hi wi : Nat),
              ci < (([1, c, h, w] : List Nat).set ax4 normIdx.length).getD 1 0 →
              hi < (([1, c, h, w] : List Nat).set ax4 normIdx.length).getD 2 0 →
              wi < (([1, c, h, w] : List Nat).set ax4 normIdx.length).getD 3 0 →
              let outFlat := flatIndex (([1, c, h, w] : List Nat).set ax4 normIdx.length) [0, ci, hi, wi]
              let ciIn := if ax4 = 1 then normIdx.getD ci 0 else ci
              let hiIn := if ax4 = 2 then normIdx.getD hi 0 else hi
              let wiIn := if ax4 = 3 then normIdx.getD wi 0 else wi
              let postSize := shapeProd postShape
              let idxSize := shapeProd idxSpec.shape
              0 < postSize ∧ 0 < idxSize ∧
              (outFlat / postSize / idxSize) * (inShape.getD ax 0 * postSize) +
                normIdx.toArray.getD ((outFlat / postSize) % idxSize) 0 * postSize +
                outFlat % postSize =
              flatIndex [1, c, h, w] [0, ciIn, hiIn, wiIn] := by
          have hGetEq : ∀ j, normIdx.toArray.getD j 0 = normIdx.getD j 0 := by
            intro j
            unfold Array.getD
            by_cases hj : j < normIdx.length
            · simp [List.getD_eq_getElem?_getD, hj]
            · simp [List.getD_eq_getElem?_getD, hj]
          rcases hCanon with ⟨hIn4, rfl⟩ | ⟨hIn3, rfl⟩ | ⟨hIn2', hA0, rfl, rfl, rfl⟩ | ⟨hIn2', hNe0, rfl, rfl, rfl⟩ | ⟨hIn2', rfl, rfl⟩
          · -- [1, c, h, w]
            rw [hIn4] at hInPos hAxLtRank
            simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hInPos
            have hAxLt4 : ax < 4 := by simpa using hAxLtRank
            have hPostProd : shapeProd (inShape.take ax) * shapeProd idxSpec.shape * shapeProd (inShape.drop (ax + 1)) =
                shapeProd (([1, c, h, w] : List Nat).set ax normIdx.length) := by
              rw [hIn4, hIdxSizeEq]
              have hAxCases : ax = 0 ∨ ax = 1 ∨ ax = 2 ∨ ax = 3 := by omega
              rcases hAxCases with hA | hA | hA | hA <;> rw [hA] <;> simp [shapeProd, Nat.mul_assoc]
            have hOutProd : shapeProd outShape = shapeProd (([1, c, h, w] : List Nat).set ax normIdx.length) := by
              have hApp : ∀ l1 l2 : List Nat, shapeProd (l1 ++ l2) = shapeProd l1 * shapeProd l2 := by
                intro l1 l2; induction l1 with | nil => simp [shapeProd] | cons a r ih => simp [shapeProd, ih, Nat.mul_assoc]
              simp only [outShape, preShape, postShape, hApp]; exact hPostProd
            have hAx0Len : ax = 0 → normIdx.length = 1 := by
              intro hA0
              have hO : outShape = idxSpec.shape ++ [c, h, w] := by
                simp [outShape, preShape, postShape, hIn4, hA0]
              cases hIS : idxSpec.shape with
              | nil => rw [← hIdxSizeEq, hIS]; rfl
              | cons k0 restI =>
                cases restI with
                | cons _ _ => simp [hIS] at hIdxLe1
                | nil =>
                  rw [hIS] at hO
                  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hOutDimsSome
                  rw [hO] at hd; unfold onnxShapeToDims? logicalToDims? at hd
                  dsimp only [List.cons_append, List.nil_append] at hd
                  cases k0 with
                  | zero => cases hd
                  | succ k0' =>
                    cases k0' with
                    | zero => rw [← hIdxSizeEq, hIS]; rfl
                    | succ _ => cases hd
            refine ⟨hInPos.2.1, hInPos.2.2.1, hInPos.2.2.2, hAxLt4, by rw [hIn4], hOutProd, by rw [hIn4], hAx0Len, ?_⟩
            intro ci hi wi hCi hHi hWi
            have hAxCases : ax = 0 ∨ ax = 1 ∨ ax = 2 ∨ ax = 3 := by omega
            rcases hAxCases with hA0 | hA1 | hA2 | hA3
            · rw [hA0] at hCi hHi hWi ⊢
              have hL1 := hAx0Len hA0
              simp only [postShape, hIn4, hA0, hIdxSizeEq, hL1, List.set, List.getD_cons_zero, List.getD_cons_succ] at hCi hHi hWi ⊢
              have hPost : shapeProd [c, h, w] = c * (h * w) := by simp [shapeProd]
              have hLt : ci * (h * w) + hi * w + wi < c * (h * w) := by
                simpa [flatIndex_4d_eq', shapeProd] using flatIndex_4d_lt' hCi hHi hWi
              refine ⟨by change 0 < shapeProd [c, h, w]; rw [hPost]; exact Nat.mul_pos hInPos.2.1 (Nat.mul_pos hInPos.2.2.1 hInPos.2.2.2), Nat.zero_lt_one, ?_⟩
              change (flatIndex [1, c, h, w] [0, ci, hi, wi] / shapeProd [c, h, w] / 1) * (1 * shapeProd [c, h, w]) +
                normIdx.toArray.getD ((flatIndex [1, c, h, w] [0, ci, hi, wi] / shapeProd [c, h, w]) % 1) 0 * shapeProd [c, h, w] +
                flatIndex [1, c, h, w] [0, ci, hi, wi] % shapeProd [c, h, w] = flatIndex [1, c, h, w] [0, ci, hi, wi]
              rw [hPost, flatIndex_4d_eq', Nat.div_eq_of_lt hLt, Nat.mod_eq_of_lt hLt]
              have hSel0 : normIdx.toArray.getD 0 0 = 0 := by
                rw [hGetEq]
                have hMem : normIdx[0]'(by omega) ∈ normIdx := List.getElem_mem _
                have hB := hNormBnds _ hMem
                change normIdx[0]'(by omega) < inShape.getD ax 0 at hB
                rw [hIn4, hA0] at hB
                have hEq0 : normIdx.getD 0 0 = normIdx[0]'(by omega) := by
                  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < normIdx.length)]
                rw [hEq0]; simp at hB; omega
              simp [hSel0]
            · rw [hA1] at hCi hHi hWi ⊢
              simp only [postShape, hIn4, hA1, hIdxSizeEq, List.set, List.getD_cons_zero, List.getD_cons_succ] at hCi hHi hWi ⊢
              have hPost : shapeProd [h, w] = h * w := by simp [shapeProd]
              have hSub : hi * w + wi < h * w := by
                have := Nat.mul_le_mul_right w hHi; rw [Nat.succ_mul] at this; omega
              refine ⟨by change 0 < shapeProd [h, w]; rw [hPost]; exact Nat.mul_pos hInPos.2.2.1 hInPos.2.2.2, hNormPos, ?_⟩
              change (flatIndex [1, normIdx.length, h, w] [0, ci, hi, wi] / shapeProd [h, w] / normIdx.length) * (c * shapeProd [h, w]) +
                normIdx.toArray.getD ((flatIndex [1, normIdx.length, h, w] [0, ci, hi, wi] / shapeProd [h, w]) % normIdx.length) 0 * shapeProd [h, w] +
                flatIndex [1, normIdx.length, h, w] [0, ci, hi, wi] % shapeProd [h, w] = flatIndex [1, c, h, w] [0, normIdx.getD ci 0, hi, wi]
              rw [hPost, flatIndex_4d_eq', flatIndex_4d_eq', Nat.mul_comm ci (h * w), Nat.add_assoc (h * w * ci),
                  Nat.mul_add_div (Nat.mul_pos hInPos.2.2.1 hInPos.2.2.2), Nat.div_eq_of_lt hSub, Nat.add_zero,
                  Nat.mul_add_mod, Nat.mod_eq_of_lt hSub, Nat.div_eq_of_lt hCi, Nat.mod_eq_of_lt hCi,
                  Nat.zero_mul, Nat.zero_add, hGetEq]
              omega
            · rw [hA2] at hCi hHi hWi ⊢
              simp only [postShape, hIn4, hA2, hIdxSizeEq, List.set, List.getD_cons_zero, List.getD_cons_succ] at hCi hHi hWi ⊢
              have hPost : shapeProd [w] = w := by simp [shapeProd]
              refine ⟨by change 0 < shapeProd [w]; rw [hPost]; exact hInPos.2.2.2, hNormPos, ?_⟩
              change (flatIndex [1, c, normIdx.length, w] [0, ci, hi, wi] / shapeProd [w] / normIdx.length) * (h * shapeProd [w]) +
                normIdx.toArray.getD ((flatIndex [1, c, normIdx.length, w] [0, ci, hi, wi] / shapeProd [w]) % normIdx.length) 0 * shapeProd [w] +
                flatIndex [1, c, normIdx.length, w] [0, ci, hi, wi] % shapeProd [w] = flatIndex [1, c, h, w] [0, ci, normIdx.getD hi 0, wi]
              rw [hPost, flatIndex_4d_eq', flatIndex_4d_eq']
              have hMul : ci * (normIdx.length * w) + hi * w + wi = w * (ci * normIdx.length + hi) + wi := by
                have := Nat.mul_assoc ci normIdx.length w; rw [← this, ← Nat.add_mul, Nat.mul_comm]
              rw [hMul, Nat.mul_add_div hInPos.2.2.2, Nat.div_eq_of_lt hWi, Nat.add_zero,
                  Nat.mul_add_mod, Nat.mod_eq_of_lt hWi,
                  Nat.mul_comm ci normIdx.length, Nat.mul_add_div hNormPos,
                  Nat.div_eq_of_lt hHi, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hHi, hGetEq]
            · rw [hA3] at hCi hHi hWi ⊢
              simp only [postShape, hIn4, hA3, hIdxSizeEq, List.set, List.getD_cons_zero, List.getD_cons_succ] at hCi hHi hWi ⊢
              refine ⟨Nat.zero_lt_one, hNormPos, ?_⟩
              change (flatIndex [1, c, h, normIdx.length] [0, ci, hi, wi] / 1 / normIdx.length) * (w * 1) +
                normIdx.toArray.getD ((flatIndex [1, c, h, normIdx.length] [0, ci, hi, wi] / 1) % normIdx.length) 0 * 1 +
                flatIndex [1, c, h, normIdx.length] [0, ci, hi, wi] % 1 = flatIndex [1, c, h, w] [0, ci, hi, normIdx.getD wi 0]
              rw [flatIndex_4d_eq', flatIndex_4d_eq', Nat.div_one, Nat.mod_one, Nat.add_zero, Nat.mul_one, Nat.mul_one]
              have hMul : ci * (h * normIdx.length) + hi * normIdx.length + wi = normIdx.length * (ci * h + hi) + wi := by
                have := Nat.mul_assoc ci h normIdx.length; rw [← this, ← Nat.add_mul, Nat.mul_comm]
              rw [hMul, Nat.mul_add_div hNormPos, Nat.div_eq_of_lt hWi, Nat.add_zero,
                  Nat.mul_add_mod, Nat.mod_eq_of_lt hWi, hGetEq]
              rw [Nat.add_mul, Nat.mul_assoc]
          · -- [c, h, w] -> [1, c, h, w], ax4 = ax + 1
            rw [hIn3] at hInPos hAxLtRank
            simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hInPos
            have hAxLt3 : ax < 3 := by simpa using hAxLtRank
            have hOutProd : shapeProd outShape = shapeProd (([1, c, h, w] : List Nat).set (ax + 1) normIdx.length) := by
              have hApp : ∀ l1 l2 : List Nat, shapeProd (l1 ++ l2) = shapeProd l1 * shapeProd l2 := by
                intro l1 l2; induction l1 with | nil => simp [shapeProd] | cons a r ih => simp [shapeProd, ih, Nat.mul_assoc]
              simp only [outShape, preShape, postShape, hApp, hIn3, hIdxSizeEq]
              have hAxCases : ax = 0 ∨ ax = 1 ∨ ax = 2 := by omega
              rcases hAxCases with hA | hA | hA <;> rw [hA] <;> simp [shapeProd, Nat.mul_assoc]
            refine ⟨hInPos.1, hInPos.2.1, hInPos.2.2, by omega, by rw [hIn3]; simp [shapeProd], hOutProd,
              by rw [hIn3]; rcases (by omega : ax = 0 ∨ ax = 1 ∨ ax = 2) with hA | hA | hA <;> simp [hA],
              fun h => by omega, ?_⟩
            intro ci hi wi hCi hHi hWi
            have hAxCases : ax = 0 ∨ ax = 1 ∨ ax = 2 := by omega
            rcases hAxCases with hA0 | hA1 | hA2
            · rw [hA0] at hCi hHi hWi ⊢
              simp only [postShape, hIn3, hA0, hIdxSizeEq, List.set, List.getD_cons_zero, List.getD_cons_succ] at hCi hHi hWi ⊢
              have hPost : shapeProd [h, w] = h * w := by simp [shapeProd]
              have hSub : hi * w + wi < h * w := by
                have := Nat.mul_le_mul_right w hHi; rw [Nat.succ_mul] at this; omega
              refine ⟨by change 0 < shapeProd [h, w]; rw [hPost]; exact Nat.mul_pos hInPos.2.1 hInPos.2.2, hNormPos, ?_⟩
              change (flatIndex [1, normIdx.length, h, w] [0, ci, hi, wi] / shapeProd [h, w] / normIdx.length) * (c * shapeProd [h, w]) +
                normIdx.toArray.getD ((flatIndex [1, normIdx.length, h, w] [0, ci, hi, wi] / shapeProd [h, w]) % normIdx.length) 0 * shapeProd [h, w] +
                flatIndex [1, normIdx.length, h, w] [0, ci, hi, wi] % shapeProd [h, w] = flatIndex [1, c, h, w] [0, normIdx.getD ci 0, hi, wi]
              rw [hPost, flatIndex_4d_eq', flatIndex_4d_eq', Nat.mul_comm ci (h * w), Nat.add_assoc (h * w * ci),
                  Nat.mul_add_div (Nat.mul_pos hInPos.2.1 hInPos.2.2), Nat.div_eq_of_lt hSub, Nat.add_zero,
                  Nat.mul_add_mod, Nat.mod_eq_of_lt hSub, Nat.div_eq_of_lt hCi, Nat.mod_eq_of_lt hCi,
                  Nat.zero_mul, Nat.zero_add, hGetEq]; omega
            · rw [hA1] at hCi hHi hWi ⊢
              simp only [postShape, hIn3, hA1, hIdxSizeEq, List.set, List.getD_cons_zero, List.getD_cons_succ] at hCi hHi hWi ⊢
              have hPost : shapeProd [w] = w := by simp [shapeProd]
              refine ⟨by change 0 < shapeProd [w]; rw [hPost]; exact hInPos.2.2, hNormPos, ?_⟩
              change (flatIndex [1, c, normIdx.length, w] [0, ci, hi, wi] / shapeProd [w] / normIdx.length) * (h * shapeProd [w]) +
                normIdx.toArray.getD ((flatIndex [1, c, normIdx.length, w] [0, ci, hi, wi] / shapeProd [w]) % normIdx.length) 0 * shapeProd [w] +
                flatIndex [1, c, normIdx.length, w] [0, ci, hi, wi] % shapeProd [w] = flatIndex [1, c, h, w] [0, ci, normIdx.getD hi 0, wi]
              rw [hPost, flatIndex_4d_eq', flatIndex_4d_eq']
              have hMul : ci * (normIdx.length * w) + hi * w + wi = w * (ci * normIdx.length + hi) + wi := by
                have := Nat.mul_assoc ci normIdx.length w; rw [← this, ← Nat.add_mul, Nat.mul_comm]
              rw [hMul, Nat.mul_add_div hInPos.2.2, Nat.div_eq_of_lt hWi, Nat.add_zero,
                  Nat.mul_add_mod, Nat.mod_eq_of_lt hWi,
                  Nat.mul_comm ci normIdx.length, Nat.mul_add_div hNormPos,
                  Nat.div_eq_of_lt hHi, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hHi, hGetEq]
            · rw [hA2] at hCi hHi hWi ⊢
              simp only [postShape, hIn3, hA2, hIdxSizeEq, List.set, List.getD_cons_zero, List.getD_cons_succ] at hCi hHi hWi ⊢
              refine ⟨Nat.zero_lt_one, hNormPos, ?_⟩
              change (flatIndex [1, c, h, normIdx.length] [0, ci, hi, wi] / 1 / normIdx.length) * (w * 1) +
                normIdx.toArray.getD ((flatIndex [1, c, h, normIdx.length] [0, ci, hi, wi] / 1) % normIdx.length) 0 * 1 +
                flatIndex [1, c, h, normIdx.length] [0, ci, hi, wi] % 1 = flatIndex [1, c, h, w] [0, ci, hi, normIdx.getD wi 0]
              rw [flatIndex_4d_eq', flatIndex_4d_eq', Nat.div_one, Nat.mod_one, Nat.add_zero, Nat.mul_one, Nat.mul_one]
              have hMul : ci * (h * normIdx.length) + hi * normIdx.length + wi = normIdx.length * (ci * h + hi) + wi := by
                have := Nat.mul_assoc ci h normIdx.length; rw [← this, ← Nat.add_mul, Nat.mul_comm]
              rw [hMul, Nat.mul_add_div hNormPos, Nat.div_eq_of_lt hWi, Nat.add_zero,
                  Nat.mul_add_mod, Nat.mod_eq_of_lt hWi, hGetEq]
              rw [Nat.add_mul, Nat.mul_assoc]
          · -- [1, w], ax = 0 -> [1, 1, 1, w], ax4 = 2
            rw [hIn2'] at hInPos
            simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hInPos
            have hOutProd : shapeProd outShape = shapeProd [1, 1, normIdx.length, w] := by
              have hApp : ∀ l1 l2 : List Nat, shapeProd (l1 ++ l2) = shapeProd l1 * shapeProd l2 := by
                intro l1 l2; induction l1 with | nil => simp [shapeProd] | cons a r ih => simp [shapeProd, ih, Nat.mul_assoc]
              simp [outShape, preShape, postShape, hApp, hIn2', hA0, hIdxSizeEq, shapeProd]
            refine ⟨Nat.zero_lt_one, Nat.zero_lt_one, hInPos.2, by omega, by rw [hIn2']; simp [shapeProd],
              hOutProd, by rw [hIn2', hA0]; rfl, fun h => by omega, fun ci hi wi hCi hHi hWi => ?_⟩
            simp only [postShape, hIn2', hA0, hIdxSizeEq, List.set, List.getD_cons_zero, List.getD_cons_succ] at hCi hHi hWi ⊢
            have hCi0 : ci = 0 := by omega
            subst hCi0
            have hPost : shapeProd [w] = w := by simp [shapeProd]
            refine ⟨by change 0 < shapeProd [w]; rw [hPost]; exact hInPos.2, hNormPos, ?_⟩
            change (flatIndex [1, 1, normIdx.length, w] [0, 0, hi, wi] / shapeProd [w] / normIdx.length) * (1 * shapeProd [w]) +
              normIdx.toArray.getD ((flatIndex [1, 1, normIdx.length, w] [0, 0, hi, wi] / shapeProd [w]) % normIdx.length) 0 * shapeProd [w] +
              flatIndex [1, 1, normIdx.length, w] [0, 0, hi, wi] % shapeProd [w] = flatIndex [1, 1, 1, w] [0, 0, normIdx.getD hi 0, wi]
            rw [hPost, flatIndex_4d_eq', flatIndex_4d_eq']
            simp only [Nat.zero_mul, Nat.zero_add]
            rw [Nat.mul_comm hi w, Nat.mul_add_div hInPos.2, Nat.div_eq_of_lt hWi, Nat.add_zero,
                Nat.mul_add_mod, Nat.mod_eq_of_lt hWi, Nat.div_eq_of_lt hHi, Nat.mod_eq_of_lt hHi,
                Nat.zero_mul, Nat.zero_add, hGetEq]
          · -- [1, c], ax ≠ 0 -> ax = 1 -> [1, c, 1, 1], ax4 = 1
            rw [hIn2'] at hInPos hAxLtRank
            simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hInPos
            have hAxLt2 : ax < 2 := by simpa using hAxLtRank
            have hA1 : ax = 1 := by omega
            have hOutProd : shapeProd outShape = shapeProd [1, normIdx.length, 1, 1] := by
              simp [outShape, preShape, postShape, hIn2', hA1, hIdxSizeEq, shapeProd]
            refine ⟨hInPos.2, Nat.zero_lt_one, Nat.zero_lt_one, by omega, by rw [hIn2']; simp [shapeProd],
              hOutProd, by rw [hIn2', hA1]; rfl, fun h => by omega, fun ci hi wi hCi hHi hWi => ?_⟩
            simp only [postShape, hIn2', hA1, hIdxSizeEq, List.set, List.getD_cons_zero, List.getD_cons_succ] at hCi hHi hWi ⊢
            have hHi0 : hi = 0 := by omega
            have hWi0 : wi = 0 := by omega
            subst hHi0; subst hWi0
            refine ⟨Nat.zero_lt_one, hNormPos, ?_⟩
            change (flatIndex [1, normIdx.length, 1, 1] [0, ci, 0, 0] / 1 / normIdx.length) * (c * 1) +
              normIdx.toArray.getD ((flatIndex [1, normIdx.length, 1, 1] [0, ci, 0, 0] / 1) % normIdx.length) 0 * 1 +
              flatIndex [1, normIdx.length, 1, 1] [0, ci, 0, 0] % 1 = flatIndex [1, c, 1, 1] [0, normIdx.getD ci 0, 0, 0]
            simp only [flatIndex_4d_eq', Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero,
              Nat.div_one, Nat.mod_one, Nat.div_eq_of_lt hCi, Nat.mod_eq_of_lt hCi, hGetEq]
          · -- [h, w] -> [1, 1, h, w], ax4 = ax + 2
            rw [hIn2'] at hInPos hAxLtRank
            simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hInPos
            have hAxLt2 : ax < 2 := by simpa using hAxLtRank
            have hAx01 : ax = 0 ∨ ax = 1 := by omega
            have hOutProd : shapeProd outShape = shapeProd (([1, 1, h, w] : List Nat).set (ax + 2) normIdx.length) := by
              have hApp : ∀ l1 l2 : List Nat, shapeProd (l1 ++ l2) = shapeProd l1 * shapeProd l2 := by
                intro l1 l2; induction l1 with | nil => simp [shapeProd] | cons a r ih => simp [shapeProd, ih, Nat.mul_assoc]
              simp only [outShape, preShape, postShape, hApp, hIn2', hIdxSizeEq]
              rcases hAx01 with hA | hA <;> rw [hA] <;> simp [shapeProd]
            refine ⟨Nat.zero_lt_one, hInPos.1, hInPos.2, by omega, by rw [hIn2']; simp [shapeProd], hOutProd,
              by rw [hIn2']; rcases hAx01 with hA | hA <;> rw [hA] <;> rfl, fun h => by omega, ?_⟩
            intro ci hi wi hCi hHi hWi
            rcases hAx01 with hA0 | hA1
            · rw [hA0] at hCi hHi hWi ⊢
              simp only [postShape, hIn2', hA0, hIdxSizeEq, List.set, List.getD_cons_zero, List.getD_cons_succ] at hCi hHi hWi ⊢
              have hCi0 : ci = 0 := by omega
              subst hCi0
              have hPost : shapeProd [w] = w := by simp [shapeProd]
              refine ⟨by change 0 < shapeProd [w]; rw [hPost]; exact hInPos.2, hNormPos, ?_⟩
              change (flatIndex [1, 1, normIdx.length, w] [0, 0, hi, wi] / shapeProd [w] / normIdx.length) * (h * shapeProd [w]) +
                normIdx.toArray.getD ((flatIndex [1, 1, normIdx.length, w] [0, 0, hi, wi] / shapeProd [w]) % normIdx.length) 0 * shapeProd [w] +
                flatIndex [1, 1, normIdx.length, w] [0, 0, hi, wi] % shapeProd [w] = flatIndex [1, 1, h, w] [0, 0, normIdx.getD hi 0, wi]
              rw [hPost, flatIndex_4d_eq', flatIndex_4d_eq']
              simp only [Nat.zero_mul, Nat.zero_add]
              rw [Nat.mul_comm hi w, Nat.mul_add_div hInPos.2, Nat.div_eq_of_lt hWi, Nat.add_zero,
                  Nat.mul_add_mod, Nat.mod_eq_of_lt hWi, Nat.div_eq_of_lt hHi, Nat.mod_eq_of_lt hHi,
                  Nat.zero_mul, Nat.zero_add, hGetEq]
            · rw [hA1] at hCi hHi hWi ⊢
              simp only [postShape, hIn2', hA1, hIdxSizeEq, List.set, List.getD_cons_zero, List.getD_cons_succ] at hCi hHi hWi ⊢
              have hCi0 : ci = 0 := by omega
              subst hCi0
              refine ⟨Nat.zero_lt_one, hNormPos, ?_⟩
              change (flatIndex [1, 1, h, normIdx.length] [0, 0, hi, wi] / 1 / normIdx.length) * (w * 1) +
                normIdx.toArray.getD ((flatIndex [1, 1, h, normIdx.length] [0, 0, hi, wi] / 1) % normIdx.length) 0 * 1 +
                flatIndex [1, 1, h, normIdx.length] [0, 0, hi, wi] % 1 = flatIndex [1, 1, h, w] [0, 0, hi, normIdx.getD wi 0]
              rw [flatIndex_4d_eq', flatIndex_4d_eq']
              simp only [Nat.zero_mul, Nat.zero_add, Nat.div_one, Nat.mod_one, Nat.add_zero, Nat.mul_one]
              rw [Nat.mul_comm hi normIdx.length, Nat.mul_add_div hNormPos,
                  Nat.div_eq_of_lt hWi, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hWi, hGetEq]
        obtain ⟨hc, hh, hw, hAx4Lt, hProdIn4, hProdOut4, hAxDim4, hAx0Len, hIdxMatch⟩ := hCanonProps
        let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
        let inCoreSh := onnxShapeToCoreShape inShape
        let outCoreSh := onnxShapeToCoreShape outShape
        let in4Sh := [1, c, h, w]
        let gathered4Sh := in4Sh.set ax4 normIdx.length
        let tvIn4 : TensorVal UInt16 := {
          shape := in4Sh
          data := fun idx => (liftOnnxToCoreTensorVal tvIn).data ⟨idx.val, by
            rw [liftOnnxToCoreTensorVal_shape, shapeProd_onnxShapeToCoreShape, hTvSh, hProdIn4]; exact idx.isLt⟩
        }
        -- Pre-reshape
        have hPreStep : ∃ (nv1 vIn4 : Nat) (preNds : List (IRNode CoreOp)) (env1 : Env CoreQuantScalar),
            (if inCoreSh == in4Sh then (st.nextVid, inVid, [])
             else emitReshapeBridged s!"{baseName}_gpre" inVid inCoreSh in4Sh st.nextVid) = (nv1, vIn4, preNds) ∧
            st.nextVid ≤ nv1 ∧ vIn4 < nv1 ∧
            (∀ n ∈ preNds, ∀ a, n.op ≠ .lut a) ∧
            evalNodes onnxCoreQuantSem envCore preNds = some env1 ∧
            env1 vIn4 = some (liftFp16Tensor tvIn4) ∧
            (∀ v, v < st.nextVid → env1 v = envCore v) ∧
            (∀ v, nv1 ≤ v → env1 v = envCore v) := by
          by_cases hEq : inCoreSh = in4Sh
          · simp only [hEq, beq_self_eq_true, ↓reduceIte]
            have hTvEq : liftOnnxToCoreTensorVal tvIn = tvIn4 := by
              apply tensorVal_ext_u16 (by rw [liftOnnxToCoreTensorVal_shape, hTvSh]; exact hEq)
              intro i _ _; rfl
            exact ⟨st.nextVid, inVid, [], envCore, rfl, Nat.le_refl _, hInLt, (fun _ hm => by cases hm),
              rfl, hTvEq ▸ hCoreIn, (fun _ _ => rfl), (fun _ _ => rfl)⟩
          · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte]
            cases hEm : emitReshapeBridged s!"{baseName}_gpre" inVid inCoreSh in4Sh st.nextVid with
            | mk nv1 p1 =>
              rcases p1 with ⟨vIn4, preNds⟩
              have hRsh : evalReshape in4Sh.toArray (liftOnnxToCoreTensorVal tvIn) = some tvIn4 := by
                unfold evalReshape
                have hP : shapeProd (liftOnnxToCoreTensorVal tvIn).shape = shapeProd in4Sh := by
                  rw [liftOnnxToCoreTensorVal_shape, shapeProd_onnxShapeToCoreShape, hTvSh, hProdIn4]
                have hPos4 : in4Sh.toArray.all (· > 0) = true := by
                  rw [← Array.all_toList]; simp [in4Sh, hc, hh, hw]
                simp only [List.toList_toArray, hP, ↓reduceDIte, hPos4, ↓reduceIte]; rfl
              obtain ⟨envMid, rfl, hGe, hNoL, hEv, hLo, hHi⟩ :=
                emitReshapeBridged_sim hEm hInLt hCoreIn (by rw [liftOnnxToCoreTensorVal_shape, hTvSh]) hRsh
              exact ⟨vIn4 + 1, vIn4, preNds, Env.set envMid vIn4 (liftFp16Tensor tvIn4), rfl,
                by omega, Nat.lt_succ_self _, hNoL, hEv, Env.set_eq _ _ _,
                fun v hv => by rw [Env.set_ne _ _ _ v (by omega), hLo v hv],
                fun v hv => by rw [Env.set_ne _ _ _ v (by omega), hHi v (by omega)]⟩
        obtain ⟨nv1, vIn4, preNds, env1, hPreEq, hLe1, hVIn4Lt, hNoL1, hEv1, hCore1, hLo1, hHi1⟩ := hPreStep
        dsimp only at h11
        rw [hPreEq] at h11; dsimp only at h11
        cases hEmG : emitGatherAxis4D baseName vIn4 c h w ax4 normIdx nv1 with
        | mk nv2 p2 =>
          rcases p2 with ⟨vGath4, gathNds⟩
          rw [hEmG] at h11; dsimp only at h11
          obtain ⟨y4, env2, hLe2, hVGathLt, hNoL2, hEv2, hCore2, hLo2, hHi2, hY4Sh, hY4Data⟩ :=
            emitGatherAxis4D_sim hEmG hc hh hw hAx4Lt hNormNeNil hAx0Len
              (fun sel hsel => hAxDim4 ▸ hNormBnds sel hsel) hVIn4Lt hCore1 rfl
          have hY4DataSpec : ∀ (i : Nat) (h1' : i < shapeProd y4.shape) (h2' : i < shapeProd ySpec.shape),
              y4.data ⟨i, h1'⟩ = ySpec.data ⟨i, h2'⟩ := by
            intro i h1' h2'
            have hGath4Form : ∃ c' h' w', gathered4Sh = [1, c', h', w'] ∧ 0 < c' ∧ 0 < h' ∧ 0 < w' := by
              have hCases : ax4 = 0 ∨ ax4 = 1 ∨ ax4 = 2 ∨ ax4 = 3 := by omega
              rcases hCases with rfl | rfl | rfl | rfl
              · exact ⟨c, h, w, by simp [gathered4Sh, in4Sh, hAx0Len rfl], hc, hh, hw⟩
              · exact ⟨normIdx.length, h, w, rfl, hNormPos, hh, hw⟩
              · exact ⟨c, normIdx.length, w, rfl, hc, hNormPos, hw⟩
              · exact ⟨c, h, normIdx.length, rfl, hc, hh, hNormPos⟩
            obtain ⟨c', h', w', hGSh, hc', hh', hw'⟩ := hGath4Form
            have hILt : i < shapeProd [1, c', h', w'] := by
              rw [← hGSh]; simpa [gathered4Sh, in4Sh, hY4Sh] using h1'
            obtain ⟨ci, hi, wi, hCi, hHi, hWi, _, hFlat4⟩ := unflatten_4d_coords' hc' hh' hw' hILt
            have hCi' : ci < gathered4Sh.getD 1 0 := by rw [hGSh]; exact hCi
            have hHi' : hi < gathered4Sh.getD 2 0 := by rw [hGSh]; exact hHi
            have hWi' : wi < gathered4Sh.getD 3 0 := by rw [hGSh]; exact hWi
            have hFlatG : flatIndex gathered4Sh [0, ci, hi, wi] = i := by rw [hGSh]; exact hFlat4
            have hA : flatIndex gathered4Sh [0, ci, hi, wi] < shapeProd y4.shape := by rwa [hFlatG]
            have hSelLtDim : ∀ j, j < normIdx.length → normIdx.getD j 0 < ([1, c, h, w] : List Nat).getD ax4 0 := by
              intro j hj
              have hEq : normIdx.getD j 0 = normIdx[j]'hj := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
              rw [hEq, hAxDim4]; exact hNormBnds _ (List.getElem_mem hj)
            have hB : flatIndex [1, c, h, w] [0, if ax4 = 1 then normIdx.getD ci 0 else ci,
                if ax4 = 2 then normIdx.getD hi 0 else hi, if ax4 = 3 then normIdx.getD wi 0 else wi] < shapeProd tvIn4.shape := by
              have hCases : ax4 = 0 ∨ ax4 = 1 ∨ ax4 = 2 ∨ ax4 = 3 := by omega
              rcases hCases with rfl | rfl | rfl | rfl
              · simp only [show (0 = 1) ↔ False from by decide, show (0 = 2) ↔ False from by decide,
                  show (0 = 3) ↔ False from by decide, ↓reduceIte]
                exact flatIndex_4d_lt' (by simpa [gathered4Sh, in4Sh] using hCi')
                  (by simpa [gathered4Sh, in4Sh] using hHi') (by simpa [gathered4Sh, in4Sh] using hWi')
              · simp only [↓reduceIte, show (1 = 2) ↔ False from by decide, show (1 = 3) ↔ False from by decide]
                exact flatIndex_4d_lt' (hSelLtDim ci (by simpa [gathered4Sh, in4Sh] using hCi'))
                  (by simpa [gathered4Sh, in4Sh] using hHi') (by simpa [gathered4Sh, in4Sh] using hWi')
              · simp only [show (2 = 1) ↔ False from by decide, ↓reduceIte, show (2 = 3) ↔ False from by decide]
                exact flatIndex_4d_lt' (by simpa [gathered4Sh, in4Sh] using hCi')
                  (hSelLtDim hi (by simpa [gathered4Sh, in4Sh] using hHi')) (by simpa [gathered4Sh, in4Sh] using hWi')
              · simp only [show (3 = 1) ↔ False from by decide, show (3 = 2) ↔ False from by decide, ↓reduceIte]
                exact flatIndex_4d_lt' (by simpa [gathered4Sh, in4Sh] using hCi')
                  (by simpa [gathered4Sh, in4Sh] using hHi') (hSelLtDim wi (by simpa [gathered4Sh, in4Sh] using hWi'))
            have hIdxEq : (⟨i, h1'⟩ : Fin (shapeProd y4.shape)) = ⟨flatIndex gathered4Sh [0, ci, hi, wi], hA⟩ :=
              Fin.ext hFlatG.symm
            rw [hIdxEq, hY4Data ci hi wi hCi' hHi' hWi' hA hB]
            dsimp only [tvIn4, liftOnnxToCoreTensorVal, ySpec]
            obtain ⟨hPPos, hIPos, hM⟩ := hIdxMatch ci hi wi hCi' hHi' hWi'
            rw [hFlatG] at hM
            have hNotZ : (shapeProd postShape == 0 || shapeProd idxSpec.shape == 0) = false := by
              simp [Nat.ne_of_gt hPPos, Nat.ne_of_gt hIPos]
            simp only [hNotZ, Bool.false_eq_true, ↓reduceIte, hM]
            have hBLt : flatIndex [1, c, h, w] [0, if ax4 = 1 then normIdx.getD ci 0 else ci,
                if ax4 = 2 then normIdx.getD hi 0 else hi, if ax4 = 3 then normIdx.getD wi 0 else wi] < shapeProd tvIn.shape := by
              rw [hTvSh, hProdIn4]; exact hB
            simp only [hBLt, ↓reduceDIte]
          -- Post-reshape
          have hPostStep : ∃ (nv3 outVid : Nat) (postNds : List (IRNode CoreOp)) (env3 : Env CoreQuantScalar),
              (if outCoreSh == gathered4Sh then (nv2, vGath4, [])
               else emitReshapeBridged baseName vGath4 gathered4Sh outCoreSh nv2) = (nv3, outVid, postNds) ∧
              nv2 ≤ nv3 ∧ outVid < nv3 ∧
              (∀ n ∈ postNds, ∀ a, n.op ≠ .lut a) ∧
              evalNodes onnxCoreQuantSem env2 postNds = some env3 ∧
              env3 outVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal ySpec)) ∧
              (∀ v, v < nv2 → env3 v = env2 v) ∧
              (∀ v, nv3 ≤ v → env3 v = env2 v) := by
            by_cases hEq : outCoreSh = gathered4Sh
            · simp only [hEq, beq_self_eq_true, ↓reduceIte]
              have hYEq : y4 = liftOnnxToCoreTensorVal ySpec := by
                apply tensorVal_ext_u16 (hY4Sh.trans hEq.symm)
                intro i hi1 hi2
                have hi2' : i < shapeProd ySpec.shape := by
                  rw [liftOnnxToCoreTensorVal_shape, shapeProd_onnxShapeToCoreShape] at hi2; exact hi2
                exact hY4DataSpec i hi1 hi2'
              exact ⟨nv2, vGath4, [], env2, rfl, Nat.le_refl _, hVGathLt, (fun _ hm => by cases hm),
                rfl, hYEq ▸ hCore2, (fun _ _ => rfl), (fun _ _ => rfl)⟩
            · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte]
              cases hEm : emitReshapeBridged baseName vGath4 gathered4Sh outCoreSh nv2 with
              | mk nv3 p3 =>
                rcases p3 with ⟨outVid, postNds⟩
                have hRsh : evalReshape outCoreSh.toArray y4 = some (liftOnnxToCoreTensorVal ySpec) := by
                  unfold evalReshape
                  have hP : shapeProd y4.shape = shapeProd outCoreSh := by
                    rw [hY4Sh, ← hProdOut4]; exact (shapeProd_onnxShapeToCoreShape outShape).symm
                  have hPosOutC : outCoreSh.toArray.all (· > 0) = true := by
                    rw [← Array.all_toList]
                    have hLog := (onnxShapeToDims?_eq_logicalToDims?_core outShape).symm.trans
                      (Option.isSome_iff_exists.mp hOutDimsSome).choose_spec
                    simpa using logicalToDims?_pos hLog
                  simp only [List.toList_toArray, hP, ↓reduceDIte, hPosOutC, ↓reduceIte, Option.some.injEq]
                  apply tensorVal_ext_u16 (by simp [liftOnnxToCoreTensorVal, ySpec, outCoreSh])
                  intro i hi1 hi2
                  have hi2' : i < shapeProd ySpec.shape := by
                    rw [liftOnnxToCoreTensorVal_shape, shapeProd_onnxShapeToCoreShape] at hi2; exact hi2
                  exact hY4DataSpec i (hP ▸ hi1) hi2'
                obtain ⟨envMid, rfl, hGe, hNoL, hEv, hLo, hHi⟩ :=
                  emitReshapeBridged_sim hEm hVGathLt hCore2 hY4Sh hRsh
                exact ⟨outVid + 1, outVid, postNds, Env.set envMid outVid (liftFp16Tensor (liftOnnxToCoreTensorVal ySpec)),
                  rfl, by omega, Nat.lt_succ_self _, hNoL, hEv, Env.set_eq _ _ _,
                  fun v hv => by rw [Env.set_ne _ _ _ v (by omega), hLo v hv],
                  fun v hv => by rw [Env.set_ne _ _ _ v (by omega), hHi v (by omega)]⟩
          obtain ⟨nv3, outVid, postNds, env3, hPostEq, hLe3, hOutLt, hNoL3, hEv3, hCore3, hLo3, hHi3⟩ := hPostStep
          rw [hPostEq] at h11; cases h11
          have hNoLutAll : ∀ n ∈ preNds ++ gathNds ++ postNds, ∀ a, n.op ≠ .lut a := by
            intro n hm a
            rcases List.mem_append.mp hm with hm12 | hm3
            · rcases List.mem_append.mp hm12 with hm1 | hm2
              · exact hNoL1 n hm1 a
              · exact hNoL2 n hm2 a
            · exact hNoL3 n hm3 a
          have hEvAll : evalNodes onnxCoreQuantSem envCore (preNds ++ gathNds ++ postNds) = some env3 := by
            rw [evalNodes_append, evalNodes_append, hEv1, Option.bind_some, hEv2, Option.bind_some, hEv3]
          refine ⟨_, env3, hEvalSpec, hEvAll, ?_, fun hNN => ⟨?_, ?_⟩⟩
          · exact lowerStateRel_add_mp_act hRel hFreshEnv (Nat.le_trans hLe1 (Nat.le_trans hLe2 hLe3)) hOutLt rfl hOutDimsSome hCore3
              (fun v hv => by
                rw [hLo3 v (Nat.lt_of_lt_of_le hv (Nat.le_trans hLe1 hLe2)),
                    hLo2 v (Nat.lt_of_lt_of_le hv hLe1), hLo1 v hv])
              (fun v hv => by
                rw [hHi3 v hv, hHi2 v (Nat.le_trans hLe3 hv), hHi1 v (Nat.le_trans (Nat.le_trans hLe2 hLe3) hv)]
                exact hRel.freshCore v (Nat.le_trans (Nat.le_trans hLe1 (Nat.le_trans hLe2 hLe3)) hv))
          · rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLutAll]; exact hEvAll
          · obtain ⟨tv0, hO0, hNN0⟩ := hNN.1 nd.inputs[0]! inVid inShape hLu
            have hEq : tv0 = tvIn := Option.some.inj (hO0.symm.trans hOnnxIn)
            subst hEq
            exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN (hYSpecNN hNN0)

-- ============================================================================
-- 6. `lowerConv2DPatchify_sim`
-- ============================================================================

private theorem evalOnnxConv2D_err_of_patchify_stride {env : OnnxValEnv} {nd : OnnxNode}
    {x w : TensorVal UInt16} {cin hin win cout cinW kh kw m : Nat}
    {attrs : OnnxConvAttrs}
    (hX : onnxValEnvLookup env nd.inputs[0]! = some x)
    (hW : onnxValEnvLookup env nd.inputs[1]! = some w)
    (hXSh : x.shape = [1, cin, hin, win])
    (hWSh : w.shape = [cout, cinW, kh, kw])
    (hAttrs : parseOnnxConvAttrs nd.attributes.toList = .ok attrs)
    (hStr : attrs.strides?.getD (1, 1) = (kh, kh))
    (hM : patchifyStagesOfKernel? kh = some m) :
    ∃ err, evalOnnxConv2D env nd = .error err := by
  have hKhGe4 : kh ≥ 4 := by
    unfold patchifyStagesOfKernel? at hM; split at hM <;> simp at hM ⊢ <;> omega
  cases hEv : evalOnnxConv2D env nd with
  | error e => exact ⟨e, rfl⟩
  | ok env' =>
    exfalso
    unfold evalOnnxConv2D at hEv
    obtain ⟨_, h1⟩ := except_ite_throw_any_rt hEv
    obtain ⟨_, h2⟩ := except_ite_throw_any_rt h1
    obtain ⟨_, h3⟩ := except_ite_throw_any_rt h2
    rw [hX, hW] at h3; dsimp only at h3
    have hAfterB : ∀ (b? : Option (TensorVal UInt16)),
        (do
          let attrs ← parseOnnxConvAttrs nd.attributes.toList
          let rc ← resolveOnnxConv attrs x.shape w.shape (Option.map TensorVal.shape b?)
          match evalCoreConvVal rc.kh rc.kw rc.sy rc.sx rc.pads rc.groups .none x w b? { shape := rc.outShape.toArray } with
          | some [y] => pure ((nd.outputs[0]!, y) :: env)
          | _ => throw s!"evalOnnxNode: Conv evaluation failed for geometry {x.shape} * {w.shape} -> {rc.outShape}") = .ok env' →
        False := by
      intro b? h4
      rw [hAttrs] at h4; simp only [except_bind_ok_ops] at h4
      obtain ⟨rc, hRc, _⟩ := except_bind_ok h4
      unfold resolveOnnxConv at hRc
      rw [hXSh, hWSh] at hRc; dsimp only at hRc
      have hGeomNone : ∀ inD outD pt pl pb pr g,
          checkCoreConvGeom? inD outD kh kw (attrs.strides?.getD (1, 1)).1 (attrs.strides?.getD (1, 1)).2
            #[pt, pl, pb, pr] g = none := by
        intro inD outD pt pl pb pr g
        unfold checkCoreConvGeom?
        rw [hStr]
        have hS1 : (kh == 1) = false := beq_false_of_ne (by omega)
        have hS2 : (kh == 2) = false := beq_false_of_ne (by omega)
        simp [hS1, hS2]
      obtain ⟨_, hR1⟩ := except_ite_throw_any_rt hRc
      have hAfterK : (do
          if (attrs.group?.getD 1 == 0 || cin % attrs.group?.getD 1 != 0 || cout % attrs.group?.getD 1 != 0 ||
              cinW != cin / attrs.group?.getD 1) = true then
            throw s!"Conv: invalid channel/group geometry cin={cin} cout={cout} cinW={cinW} group={attrs.group?.getD 1}"
          if let some bSh := Option.map TensorVal.shape b? then
            if bSh != [cout] then
              throw s!"Conv: bias shape {bSh} != expected [{cout}]"
          let (sy0, sx0) := attrs.strides?.getD (1, 1)
          let (pt, pl, pb, pr) ←
            if attrs.autoPad == "NOTSET" then pure (attrs.pads?.getD (0, 0, 0, 0))
            else if attrs.pads?.isSome then throw s!"Conv: cannot specify both auto_pad='{attrs.autoPad}' and explicit pads"
            else if attrs.autoPad == "VALID" then pure (0, 0, 0, 0)
            else
              let oh := (hin + sy0 - 1) / sy0
              let ow := (win + sx0 - 1) / sx0
              let padH := ((oh - 1) * sy0 + kh) - hin
              let padW := ((ow - 1) * sx0 + kw) - win
              if attrs.autoPad == "SAME_UPPER" then
                let pt := padH / 2; let pl := padW / 2
                pure (pt, pl, padH - pt, padW - pl)
              else
                let pb := padH / 2; let pr := padW / 2
                pure (padH - pb, padW - pr, pb, pr)
          if hin + pt + pb < kh || win + pl + pr < kw then
            throw s!"Conv: padded input ({hin}+{pt}+{pb}, {win}+{pl}+{pr}) smaller than kernel ({kh}, {kw})"
          let hout := (hin + pt + pb - kh) / sy0 + 1
          let wout := (win + pl + pr - kw) / sx0 + 1
          let outSh := [1, cout, hout, wout]
          let pads := #[pt, pl, pb, pr]
          let some inD := logicalToDims? [1, cin, hin, win] | throw s!"Conv: unsupported input shape {[1, cin, hin, win]}"
          let some outD := logicalToDims? outSh | throw s!"Conv: unsupported output shape {outSh}"
          let some (_, _, isDw) := checkCoreConvGeom? inD outD kh kw sy0 sx0 pads (attrs.group?.getD 1)
            | throw s!"Conv: unsupported ANE NE conv geometry in={[1, cin, hin, win]} out={outSh} k=({kh},{kw}) s=({sy0},{sx0}) pads={pads.toList} group={attrs.group?.getD 1}"
          let expectedCinW := if isDw then 1 else cin
          if cinW != expectedCinW then
            throw s!"Conv: weight input channels {cinW} != expected {expectedCinW} (isDw={isDw})"
          pure ({ kh := kh, kw := kw, sy := sy0, sx := sx0, pads := pads, groups := attrs.group?.getD 1, outShape := outSh } : ResolvedOnnxConv)) = Except.ok rc →
          False := by
        intro hG
        obtain ⟨_, hG1⟩ := except_ite_throw_any_rt hG
        have hAfterBias : ∀ (hB : (do
            let (sy0, sx0) := attrs.strides?.getD (1, 1)
            let (pt, pl, pb, pr) ←
              if attrs.autoPad == "NOTSET" then pure (attrs.pads?.getD (0, 0, 0, 0))
              else if attrs.pads?.isSome then throw s!"Conv: cannot specify both auto_pad='{attrs.autoPad}' and explicit pads"
              else if attrs.autoPad == "VALID" then pure (0, 0, 0, 0)
              else
                let oh := (hin + sy0 - 1) / sy0
                let ow := (win + sx0 - 1) / sx0
                let padH := ((oh - 1) * sy0 + kh) - hin
                let padW := ((ow - 1) * sx0 + kw) - win
                if attrs.autoPad == "SAME_UPPER" then
                  let pt := padH / 2; let pl := padW / 2
                  pure (pt, pl, padH - pt, padW - pl)
                else
                  let pb := padH / 2; let pr := padW / 2
                  pure (padH - pb, padW - pr, pb, pr)
            if hin + pt + pb < kh || win + pl + pr < kw then
              throw s!"Conv: padded input ({hin}+{pt}+{pb}, {win}+{pl}+{pr}) smaller than kernel ({kh}, {kw})"
            let hout := (hin + pt + pb - kh) / sy0 + 1
            let wout := (win + pl + pr - kw) / sx0 + 1
            let outSh := [1, cout, hout, wout]
            let pads := #[pt, pl, pb, pr]
            let some inD := logicalToDims? [1, cin, hin, win] | throw s!"Conv: unsupported input shape {[1, cin, hin, win]}"
            let some outD := logicalToDims? outSh | throw s!"Conv: unsupported output shape {outSh}"
            let some (_, _, isDw) := checkCoreConvGeom? inD outD kh kw sy0 sx0 pads (attrs.group?.getD 1)
              | throw s!"Conv: unsupported ANE NE conv geometry in={[1, cin, hin, win]} out={outSh} k=({kh},{kw}) s=({sy0},{sx0}) pads={pads.toList} group={attrs.group?.getD 1}"
            let expectedCinW := if isDw then 1 else cin
            if cinW != expectedCinW then
              throw s!"Conv: weight input channels {cinW} != expected {expectedCinW} (isDw={isDw})"
            pure ({ kh := kh, kw := kw, sy := sy0, sx := sx0, pads := pads, groups := attrs.group?.getD 1, outShape := outSh } : ResolvedOnnxConv)) = Except.ok rc),
            False := by
          intro hB
          have hAfterPads : ∀ pt pl pb pr, (do
              if hin + pt + pb < kh || win + pl + pr < kw then
                throw s!"Conv: padded input ({hin}+{pt}+{pb}, {win}+{pl}+{pr}) smaller than kernel ({kh}, {kw})"
              let hout := (hin + pt + pb - kh) / (attrs.strides?.getD (1, 1)).1 + 1
              let wout := (win + pl + pr - kw) / (attrs.strides?.getD (1, 1)).2 + 1
              let outSh := [1, cout, hout, wout]
              let pads := #[pt, pl, pb, pr]
              let some inD := logicalToDims? [1, cin, hin, win] | throw s!"Conv: unsupported input shape {[1, cin, hin, win]}"
              let some outD := logicalToDims? outSh | throw s!"Conv: unsupported output shape {outSh}"
              let some (_, _, isDw) := checkCoreConvGeom? inD outD kh kw (attrs.strides?.getD (1, 1)).1 (attrs.strides?.getD (1, 1)).2 pads (attrs.group?.getD 1)
                | throw s!"Conv: unsupported ANE NE conv geometry in={[1, cin, hin, win]} out={outSh} k=({kh},{kw}) s=({(attrs.strides?.getD (1, 1)).1},{(attrs.strides?.getD (1, 1)).2}) pads={pads.toList} group={attrs.group?.getD 1}"
              let expectedCinW := if isDw then 1 else cin
              if cinW != expectedCinW then
                throw s!"Conv: weight input channels {cinW} != expected {expectedCinW} (isDw={isDw})"
              pure ({ kh := kh, kw := kw, sy := (attrs.strides?.getD (1, 1)).1, sx := (attrs.strides?.getD (1, 1)).2, pads := pads, groups := attrs.group?.getD 1, outShape := outSh } : ResolvedOnnxConv)) = Except.ok rc →
              False := by
            intro pt pl pb pr hP
            obtain ⟨_, hP1⟩ := except_ite_throw_any_rt hP
            cases hInD : logicalToDims? [1, cin, hin, win] with
            | none => simp [hInD] at hP1
            | some inD =>
              simp only [hInD] at hP1
              cases hOutD : logicalToDims? [1, cout, (hin + pt + pb - kh) / (attrs.strides?.getD (1, 1)).1 + 1, (win + pl + pr - kw) / (attrs.strides?.getD (1, 1)).2 + 1] with
              | none => simp [hOutD] at hP1
              | some outD =>
                simp only [hOutD, hGeomNone inD outD pt pl pb pr (attrs.group?.getD 1)] at hP1
                cases hP1
          by_cases hNS : (attrs.autoPad == "NOTSET") = true
          · simp only [hNS, ↓reduceIte] at hB
            obtain ⟨pP, _, hP⟩ := except_bind_ok hB; rcases pP with ⟨pt, pl, pb, pr⟩; dsimp only at hP
            exact hAfterPads pt pl pb pr hP
          · simp only [Bool.eq_false_iff.mpr hNS, Bool.false_eq_true, ↓reduceIte] at hB
            by_cases hPS : attrs.pads?.isSome = true
            · simp only [hPS, ↓reduceIte, bind, Except.bind] at hB; cases hB
            · simp only [Bool.eq_false_iff.mpr hPS, Bool.false_eq_true, ↓reduceIte] at hB
              by_cases hV : (attrs.autoPad == "VALID") = true
              · simp only [hV, ↓reduceIte] at hB
                obtain ⟨pP, _, hP⟩ := except_bind_ok hB; rcases pP with ⟨pt, pl, pb, pr⟩; dsimp only at hP
                exact hAfterPads pt pl pb pr hP
              · simp only [Bool.eq_false_iff.mpr hV, Bool.false_eq_true, ↓reduceIte] at hB
                by_cases hSU : (attrs.autoPad == "SAME_UPPER") = true
                · simp only [hSU, ↓reduceIte] at hB
                  obtain ⟨pP, _, hP⟩ := except_bind_ok hB; rcases pP with ⟨pt, pl, pb, pr⟩; dsimp only at hP
                  exact hAfterPads pt pl pb pr hP
                · simp only [Bool.eq_false_iff.mpr hSU, Bool.false_eq_true, ↓reduceIte] at hB
                  obtain ⟨pP, _, hP⟩ := except_bind_ok hB; rcases pP with ⟨pt, pl, pb, pr⟩; dsimp only at hP
                  exact hAfterPads pt pl pb pr hP
        cases hBO : Option.map TensorVal.shape b? with
        | none => simp only [hBO] at hG1; exact hAfterBias hG1
        | some bSh =>
          simp only [hBO] at hG1
          obtain ⟨_, hG2⟩ := except_ite_throw_any_rt hG1
          exact hAfterBias hG2
      cases hKS : attrs.kernelShape? with
      | none => simp only [hKS] at hR1; exact hAfterK hR1
      | some ks =>
        rcases ks with ⟨khA, kwA⟩
        simp only [hKS] at hR1
        obtain ⟨_, hR2⟩ := except_ite_throw_any_rt hR1
        exact hAfterK hR2
    by_cases hBias : (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true
    · simp only [hBias, ↓reduceIte] at h3
      cases hBLu : onnxValEnvLookup env nd.inputs[2]! with
      | none => simp [hBLu, bind, Except.bind] at h3
      | some b =>
        simp only [hBLu] at h3
        obtain ⟨_, hEqB, h4⟩ := except_bind_ok h3; cases hEqB; exact hAfterB (some b) h4
    · have hBiasF := Bool.eq_false_iff.mpr hBias
      simp only [hBiasF, Bool.false_eq_true, ↓reduceIte] at h3
      obtain ⟨_, hEqB, h4⟩ := except_bind_ok h3; cases hEqB; exact hAfterB none h4

private theorem evalOnnxConv2DPatchify_eq_ok
    {env : OnnxValEnv} {nd : OnnxNode}
    {x w xPacked yFinal : TensorVal UInt16} {tvB? : Option (TensorVal UInt16)}
    {attrs : OnnxConvAttrs}
    {cin hin win cout cinW kh kw m pt pl pb pr : Nat}
    (hIO : ((nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1) = false)
    (hOutNe : nd.outputs[0]!.isEmpty = false)
    (hFresh : onnxValEnvLookup env nd.outputs[0]! = none)
    (hOnnxX : onnxValEnvLookup env nd.inputs[0]! = some x)
    (hOnnxW : onnxValEnvLookup env nd.inputs[1]! = some w)
    (hBSpec : (match (if (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true then some nd.inputs[2]! else none) with
        | none => pure none
        | some bn => match onnxValEnvLookup env bn with | some b => pure (some b) | none => throw s!"evalOnnxNode: unknown Conv bias tensor '{bn}'") =
        Except.ok tvB?)
    (hAttrs : parseOnnxConvAttrs nd.attributes.toList = .ok attrs)
    (hXSh : x.shape = [1, cin, hin, win])
    (hWSh : w.shape = [cout, cinW, kh, kw])
    (hDimNz : (cin == 0 || hin == 0 || win == 0 || cout == 0 || cinW == 0) = false)
    (hKS : ∀ khA kwA, attrs.kernelShape? = some (khA, kwA) → (khA != kh || kwA != kw) = false)
    (hGrp : (attrs.group?.getD 1 != 1 || cinW != cin) = false)
    (hBSh : ∀ b, tvB? = some b → b.shape = [cout])
    (hStr : (kh != kw || (attrs.strides?.getD (1, 1)).1 != kh || (attrs.strides?.getD (1, 1)).2 != kh) = false)
    (hM : patchifyStagesOfKernel? kh = some m)
    (hDiv : (hin % kh != 0 || win % kw != 0) = false)
    (hPads : (if (attrs.autoPad == "NOTSET") = true then pure (attrs.pads?.getD (0, 0, 0, 0))
        else if attrs.pads?.isSome = true then throw s!"evalOnnxNode: Conv cannot specify both auto_pad='{attrs.autoPad}' and explicit pads"
        else pure (0, 0, 0, 0)) = (Except.ok (pt, pl, pb, pr) : Except String (Nat × Nat × Nat × Nat)))
    (hPadsZero : (pt != 0 || pl != 0 || pb != 0 || pr != 0) = false)
    (hChMax : (decide (cin * (4 ^ (m - 1)) > 65535) || decide (cout > 65535)) = false)
    (hWPos : 0 < shapeProd w.shape)
    (hRunPack : runPatchifyPackStages (m - 1) x = .ok xPacked)
    (hFinalConv : evalCoreConvVal 2 2 2 2 #[0, 0, 0, 0] 1 .none xPacked
        (mkPatchifyFinalWeight (m - 1) cout cin kh w hWPos) tvB?
        { shape := #[1, cout, hin / kh, win / kw], dtype := .fp16 } = some [yFinal]) :
    evalOnnxConv2DPatchify env nd = .ok ((nd.outputs[0]!, yFinal) :: env) := by
  rcases w with ⟨wSh, wData⟩; dsimp only at hWSh; subst hWSh
  unfold evalOnnxConv2DPatchify
  simp only [bind, Except.bind, pure, Except.pure, hIO, hOutNe, hFresh, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, hOnnxX, hOnnxW]
  cases hOpt : (if (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true then some nd.inputs[2]! else none) with
  | none =>
    rw [hOpt] at hBSpec; cases hBSpec
    dsimp only
    simp only [hAttrs, hXSh, hDimNz, Bool.false_eq_true, ↓reduceIte]
    cases hK : attrs.kernelShape? with
    | none =>
      simp only [hGrp, hStr, Bool.false_eq_true, ↓reduceIte, hM, hDiv]
      by_cases hNS : (attrs.autoPad == "NOTSET") = true
      · simp only [hNS, ↓reduceIte] at hPads ⊢
        have hEq : attrs.pads?.getD (0, 0, 0, 0) = (pt, pl, pb, pr) := Except.ok.inj hPads
        rw [hEq]
        simp only [hPadsZero, hChMax, Bool.false_eq_true, ↓reduceIte, hWPos, ↓reduceDIte, hRunPack, hFinalConv]
      · have hNSF := Bool.eq_false_iff.mpr hNS
        simp only [hNSF, Bool.false_eq_true, ↓reduceIte] at hPads ⊢
        by_cases hPS : attrs.pads?.isSome = true
        · simp [hPS, throw, throwThe, MonadExceptOf.throw] at hPads
        · have hPSF := Bool.eq_false_iff.mpr hPS
          simp only [hPSF, Bool.false_eq_true, ↓reduceIte] at hPads ⊢; cases hPads
          simp only [hPadsZero, hChMax, Bool.false_eq_true, ↓reduceIte, hWPos, ↓reduceDIte, hRunPack, hFinalConv]
    | some pk =>
      rcases pk with ⟨khA, kwA⟩
      simp only [hKS khA kwA hK, hGrp, hStr, Bool.false_eq_true, ↓reduceIte, hM, hDiv]
      by_cases hNS : (attrs.autoPad == "NOTSET") = true
      · simp only [hNS, ↓reduceIte] at hPads ⊢
        have hEq : attrs.pads?.getD (0, 0, 0, 0) = (pt, pl, pb, pr) := Except.ok.inj hPads
        rw [hEq]
        simp only [hPadsZero, hChMax, Bool.false_eq_true, ↓reduceIte, hWPos, ↓reduceDIte, hRunPack, hFinalConv]
      · have hNSF := Bool.eq_false_iff.mpr hNS
        simp only [hNSF, Bool.false_eq_true, ↓reduceIte] at hPads ⊢
        by_cases hPS : attrs.pads?.isSome = true
        · simp [hPS, throw, throwThe, MonadExceptOf.throw] at hPads
        · have hPSF := Bool.eq_false_iff.mpr hPS
          simp only [hPSF, Bool.false_eq_true, ↓reduceIte] at hPads ⊢; cases hPads
          simp only [hPadsZero, hChMax, Bool.false_eq_true, ↓reduceIte, hWPos, ↓reduceDIte, hRunPack, hFinalConv]
  | some bn =>
    rw [hOpt] at hBSpec
    cases hBL : onnxValEnvLookup env bn with
    | none => simp [hBL] at hBSpec
    | some b =>
      simp only [hBL, pure, Except.pure, Except.ok.injEq] at hBSpec; subst hBSpec
      dsimp only
      have hBShB : (b.shape != [cout]) = false := by rw [hBSh b rfl]; simp
      simp only [hBL, hAttrs, hXSh, hDimNz, Bool.false_eq_true, ↓reduceIte]
      cases hK : attrs.kernelShape? with
      | none =>
        simp only [hGrp, hBShB, hStr, Bool.false_eq_true, ↓reduceIte, hM, hDiv]
        by_cases hNS : (attrs.autoPad == "NOTSET") = true
        · simp only [hNS, ↓reduceIte] at hPads ⊢
          have hEq : attrs.pads?.getD (0, 0, 0, 0) = (pt, pl, pb, pr) := Except.ok.inj hPads
          rw [hEq]
          simp only [hPadsZero, hChMax, Bool.false_eq_true, ↓reduceIte, hWPos, ↓reduceDIte, hRunPack, hFinalConv]
        · have hNSF := Bool.eq_false_iff.mpr hNS
          simp only [hNSF, Bool.false_eq_true, ↓reduceIte] at hPads ⊢
          by_cases hPS : attrs.pads?.isSome = true
          · simp [hPS, throw, throwThe, MonadExceptOf.throw] at hPads
          · have hPSF := Bool.eq_false_iff.mpr hPS
            simp only [hPSF, Bool.false_eq_true, ↓reduceIte] at hPads ⊢; cases hPads
            simp only [hPadsZero, hChMax, Bool.false_eq_true, ↓reduceIte, hWPos, ↓reduceDIte, hRunPack, hFinalConv]
      | some pk =>
        rcases pk with ⟨khA, kwA⟩
        simp only [hKS khA kwA hK, hGrp, hBShB, hStr, Bool.false_eq_true, ↓reduceIte, hM, hDiv]
        by_cases hNS : (attrs.autoPad == "NOTSET") = true
        · simp only [hNS, ↓reduceIte] at hPads ⊢
          have hEq : attrs.pads?.getD (0, 0, 0, 0) = (pt, pl, pb, pr) := Except.ok.inj hPads
          rw [hEq]
          simp only [hPadsZero, hChMax, Bool.false_eq_true, ↓reduceIte, hWPos, ↓reduceDIte, hRunPack, hFinalConv]
        · have hNSF := Bool.eq_false_iff.mpr hNS
          simp only [hNSF, Bool.false_eq_true, ↓reduceIte] at hPads ⊢
          by_cases hPS : attrs.pads?.isSome = true
          · simp [hPS, throw, throwThe, MonadExceptOf.throw] at hPads
          · have hPSF := Bool.eq_false_iff.mpr hPS
            simp only [hPSF, Bool.false_eq_true, ↓reduceIte] at hPads ⊢; cases hPads
            simp only [hPadsZero, hChMax, Bool.false_eq_true, ↓reduceIte, hWPos, ↓reduceDIte, hRunPack, hFinalConv]

set_option maxHeartbeats 800000 in
theorem lowerConv2DPatchify_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Conv")
    (hNotQuantW : (nd.inputs.size >= 2 && (lookupDeqLowerMap st.deqMp nd.inputs[1]!).isSome) = false)
    (hStep : lowerConv2DPatchify st nd = .ok (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerConv2DPatchify at hStep
  obtain ⟨hIO, h1⟩ := except_ite_throw_any_rt hStep
  obtain ⟨⟨xVid, xShape⟩, hXAct, h2⟩ := except_bind_ok h1
  have hOut1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hOutProp := hOutProps nd.outputs[0]! (by rw [array_toList_singleton hOut1]; simp)
  have hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
    (isNameBoundInState_false_parts hOutProp.2).1
  cases hWLu : lookupStaticFp16TensorVal? st nd.inputs[1]! with
  | none => simp [hWLu] at h2
  | some wTv =>
    simp only [hWLu] at h2
    have hOnnxW := hRel.lookupStaticFp16TensorVal_eq hWLu
    have hBRes : ∃ (bInfo? : Option (ValueId × List Nat)),
        (match optionalInputName nd with
          | none => (pure none : Except String (Option (ValueId × List Nat)))
          | some bn => do
            let (bVid, bShape) ← lookupConstTensor "Conv" st.mp bn
            pure (some (bVid, bShape))) = Except.ok bInfo? ∧
        (do
          let attrs ← parseOnnxConvAttrs nd.attributes.toList
          match xShape, wTv.shape with
          | [1, cin, hin, win], [cout, cinW, kh, kw] =>
            if cin == 0 || hin == 0 || win == 0 || cout == 0 || cinW == 0 then
              throw s!"lowerOnnxToCore: Conv patchify non-positive dims x={xShape} w={wTv.shape}"
            if let some (khA, kwA) := attrs.kernelShape? then
              if khA != kh || kwA != kw then
                throw s!"lowerOnnxToCore: Conv kernel_shape [{khA}, {kwA}] != weight spatial dims [{kh}, {kw}]"
            let groups := attrs.group?.getD 1
            if groups != 1 || cinW != cin then
              throw s!"lowerOnnxToCore: Conv patchify requires group=1 and cinW=cin"
            if let some (_, bSh) := bInfo? then
              if bSh != [cout] then
                throw s!"lowerOnnxToCore: Conv patchify bias shape {bSh} != [{cout}]"
            let (sy, sx) := attrs.strides?.getD (1, 1)
            if kh != kw || sy != kh || sx != kh then
              throw s!"lowerOnnxToCore: Conv patchify requires kh=kw=sy=sx=2^m"
            let some m := patchifyStagesOfKernel? kh
              | throw s!"lowerOnnxToCore: Conv patchify unsupported kernel size {kh}"
            if hin % kh != 0 || win % kw != 0 then
              throw s!"lowerOnnxToCore: Conv patchify requires H,W divisible by {kh}"
            let (pt, pl, pb, pr) ←
              if attrs.autoPad == "NOTSET" then
                pure (attrs.pads?.getD (0, 0, 0, 0))
              else if attrs.pads?.isSome then
                throw s!"lowerOnnxToCore: Conv cannot specify both auto_pad and explicit pads"
              else
                pure (0, 0, 0, 0)
            if pt != 0 || pl != 0 || pb != 0 || pr != 0 then
              throw s!"lowerOnnxToCore: Conv patchify requires zero pads"
            let packStages := m - 1
            let cinPacked := cin * (4 ^ packStages)
            if cinPacked > 65535 || cout > 65535 then
              throw s!"lowerOnnxToCore: Conv patchify channel count out of range"
            if hPos : 0 < shapeProd wTv.shape then
              let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
              let (nv1, packedVid, _, _, _, packNds) ←
                emitPatchifyPackStages baseName packStages xVid cin hin win st.nextVid
              let wFinal := mkPatchifyFinalWeight packStages cout cin kh wTv hPos
              let wfWords := Array.ofFn (n := shapeProd wFinal.shape) fun idx => wFinal.data idx
              let wfBytes := f16WordsToBytes wfWords
              let wfVid := nv1
              let outVid := nv1 + 1
              let hout := hin / kh
              let wout := win / kw
              let wfNd : IRNode CoreOp := {
                name := s!"{baseName}_wfinal"
                op := .const (.fp16 wfBytes)
                inputs := #[]
                outputs := #[(wfVid, { shape := #[cout, cinPacked, 2, 2], dtype := .fp16 })]
              }
              let (inArr, hasBias) :=
                match bInfo? with
                | some (bVid, _) => (#[packedVid, wfVid, bVid], true)
                | none => (#[packedVid, wfVid], false)
              let finalNd : IRNode CoreOp := {
                name := baseName
                op := .conv 2 2 2 2 #[0, 0, 0, 0] 1 hasBias .none
                inputs := inArr
                outputs := #[(outVid, { shape := #[1, cout, hout, wout], dtype := .fp16 })]
              }
              let outShape := [1, cout, hout, wout]
              pure ({ st with nextVid := outVid + 1, mp := (nd.outputs[0]!, outVid, outShape, false) :: st.mp },
                packNds ++ [wfNd, finalNd])
            else
              throw "lowerOnnxToCore: Conv patchify empty weight shape"
          | _, _ =>
            throw s!"lowerOnnxToCore: Conv patchify expects 4D input and weight" :
            Except String (LowerState × List (IRNode CoreOp))) = Except.ok (st', nds) := by
      cases hOpt : optionalInputName nd with
      | none => simp only [hOpt] at h2; obtain ⟨_, hEqB, h3⟩ := except_bind_ok h2; cases hEqB; exact ⟨none, rfl, h3⟩
      | some bn =>
        simp only [hOpt] at h2
        obtain ⟨pB, hBC, h3⟩ := except_bind_ok h2
        rcases pB with ⟨bVid, bShape⟩
        dsimp only at h3
        obtain ⟨_, hEqB, h3'⟩ := except_bind_ok h3
        cases hEqB
        exact ⟨some (bVid, bShape), by simp [hBC]; rfl, h3'⟩
    obtain ⟨bInfo?, hBRes, h3⟩ := hBRes
    obtain ⟨attrs, hAttrs, h4⟩ := except_bind_ok h3
    have hLuX := lookupActivation_ok hXAct
    obtain ⟨hXLt, tvX, hOnnxX, hCoreX, hTvXSh, hXDimsFn⟩ := hRel.mpValid nd.inputs[0]! xVid xShape false hLuX
    simp only [Bool.false_eq_true, ↓reduceIte] at hCoreX
    rcases wTv with ⟨wSh, wData⟩; dsimp only at h4
    split at h4
    · rename_i cin hin win cout cinW kh kw
      obtain ⟨hDimNz, h5⟩ := except_ite_throw_any_rt h4
      have hKSspec : (match attrs.kernelShape? with
          | some (khA, kwA) => if (khA != kh || kwA != kw) = true then throw s!"evalOnnxNode: Conv kernel_shape [{khA}, {kwA}] != weight spatial dims [{kh}, {kw}]" else pure ()
          | none => pure ()) = Except.ok () := by
        cases hKS : attrs.kernelShape? with
        | none => rfl
        | some p =>
          rcases p with ⟨khA, kwA⟩
          have h5' := h5; rw [hKS] at h5'; dsimp only at h5'
          have hKNe := (except_ite_throw_any_rt h5').1
          simp only [hKNe, Bool.false_eq_true, ↓reduceIte]; rfl
      have h6 := by
        cases hKS : attrs.kernelShape? with
        | none => simp only [hKS] at h5; exact h5
        | some p => rcases p with ⟨khA, kwA⟩; simp only [hKS] at h5; exact (except_ite_throw_any_rt h5).2
      obtain ⟨hGrp, h7⟩ := except_ite_throw_any_rt h6
      have hBGuard : ∀ {o : Option (ValueId × List Nat)} {k : Except String (LowerState × List (IRNode CoreOp))},
          (match o with
           | some (_, bSh) =>
             if (bSh != [cout]) = true then do
               throw s!"lowerOnnxToCore: Conv patchify bias shape {bSh} != [{cout}]"
               k
             else k
           | _ => k) = Except.ok (st', nds) →
          (∀ bVid bSh, o = some (bVid, bSh) → (bSh != [cout]) = false) ∧ k = Except.ok (st', nds) := by
        intro o k hM
        cases o with
        | none => exact ⟨(fun _ _ h => by cases h), hM⟩
        | some p =>
          rcases p with ⟨bVid, bSh⟩
          dsimp only at hM
          obtain ⟨hF, hk⟩ := except_ite_throw_any_rt hM
          exact ⟨(fun _ _ h => by cases h; exact hF), hk⟩
      obtain ⟨hBAll, h8⟩ := hBGuard (o := bInfo?) h7
      -- Bias check
      have hBInfoMatchAux : ∀ (optB : Option String),
          (match optB with
           | none => pure none
           | some bn => lookupConstTensor "Conv" st.mp bn >>= fun p => pure (some p)) = Except.ok bInfo? →
          ∃ tvB? : Option (TensorVal UInt16),
            (match optB with
             | none => pure none
             | some bn => match onnxValEnvLookup evalSt.env bn with | some b => pure (some b) | none => throw s!"evalOnnxNode: unknown Conv bias tensor '{bn}'") = Except.ok tvB? ∧
            (∀ b, tvB? = some b → b.shape = [cout]) ∧
            (match bInfo?, tvB? with
             | none, none => True
             | some (bVid, _), some b => bVid < st.nextVid ∧ envCore bVid = some (liftFp16Tensor b)
             | _, _ => False) := by
        intro optB hB
        cases optB with
        | none =>
          cases hB
          exact ⟨none, rfl, (fun _ h => by cases h), trivial⟩
        | some bn =>
          obtain ⟨pB, hBC, hP⟩ := except_bind_ok hB; rcases pB with ⟨bVid, bSh⟩; cases hP
          obtain ⟨hBLt, tvB, hOnnxB, hCoreB, hTvBSh, _⟩ := hRel.mpValid bn bVid bSh true (lookupConstTensor_ok hBC)
          simp only [↓reduceIte] at hCoreB
          have hBShOk := hBAll bVid bSh rfl
          have hBShEq : bSh = [cout] := by simpa [bne_eq_false_iff_eq] using hBShOk
          exact ⟨some tvB, by simp [hOnnxB]; rfl, (fun b hb => by cases hb; exact hTvBSh.trans hBShEq),
            ⟨hBLt, hCoreB⟩⟩
      obtain ⟨tvB?, hBSpec, hBShOk, hBCoreOk⟩ := hBInfoMatchAux (optionalInputName nd) hBRes
      obtain ⟨hStrEq, h9⟩ := except_ite_throw_any_rt h8
      cases hM : patchifyStagesOfKernel? kh with
      | none => rw [hM] at h9; cases h9
      | some m =>
        rw [hM] at h9; dsimp only at h9
        obtain ⟨hDiv, h10⟩ := except_ite_throw_any_rt h9
        have hPadsSplit : ∃ (pt pl pb pr : Nat),
            (if attrs.autoPad == "NOTSET" then pure (attrs.pads?.getD (0, 0, 0, 0))
             else if attrs.pads?.isSome then throw s!"lowerOnnxToCore: Conv cannot specify both auto_pad and explicit pads"
             else pure (0, 0, 0, 0) : Except String (Nat × Nat × Nat × Nat)) = Except.ok (pt, pl, pb, pr) ∧
            (if (pt != 0 || pl != 0 || pb != 0 || pr != 0) = true then
               throw s!"lowerOnnxToCore: Conv patchify requires zero pads"
             else
               if (cin * (4 ^ (m - 1)) > 65535 || cout > 65535) = true then
                 throw s!"lowerOnnxToCore: Conv patchify channel count out of range"
               else
                 if hPos : 0 < shapeProd [cout, cinW, kh, kw] then do
                   let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
                   let (nv1, packedVid, _, _, _, packNds) ←
                     emitPatchifyPackStages baseName (m - 1) xVid cin hin win st.nextVid
                   let wFinal := mkPatchifyFinalWeight (m - 1) cout cin kh { shape := [cout, cinW, kh, kw], data := wData } hPos
                   let wfWords := Array.ofFn (n := shapeProd wFinal.shape) fun idx => wFinal.data idx
                   let wfBytes := f16WordsToBytes wfWords
                   let wfVid := nv1
                   let outVid := nv1 + 1
                   let hout := hin / kh
                   let wout := win / kw
                   let wfNd : IRNode CoreOp := {
                     name := s!"{baseName}_wfinal"
                     op := .const (.fp16 wfBytes)
                     inputs := #[]
                     outputs := #[(wfVid, { shape := #[cout, cin * (4 ^ (m - 1)), 2, 2], dtype := .fp16 })]
                   }
                   let (inArr, hasBias) :=
                     match bInfo? with
                     | some (bVid, _) => (#[packedVid, wfVid, bVid], true)
                     | none => (#[packedVid, wfVid], false)
                   let finalNd : IRNode CoreOp := {
                     name := baseName
                     op := .conv 2 2 2 2 #[0, 0, 0, 0] 1 hasBias .none
                     inputs := inArr
                     outputs := #[(outVid, { shape := #[1, cout, hout, wout], dtype := .fp16 })]
                   }
                   let outShape := [1, cout, hout, wout]
                   pure ({ st with nextVid := outVid + 1, mp := (nd.outputs[0]!, outVid, outShape, false) :: st.mp },
                     packNds ++ [wfNd, finalNd])
                 else
                   throw "lowerOnnxToCore: Conv patchify empty weight shape" :
              Except String (LowerState × List (IRNode CoreOp))) = Except.ok (st', nds) := by
          by_cases hNS : (attrs.autoPad == "NOTSET") = true
          · simp only [hNS, ↓reduceIte] at h10 ⊢
            obtain ⟨pPad, hEqP, h11⟩ := except_bind_ok h10
            rcases pPad with ⟨pt, pl, pb, pr⟩; dsimp only at h11
            exact ⟨pt, pl, pb, pr, hEqP, h11⟩
          · have hNSF := Bool.eq_false_iff.mpr hNS
            simp only [hNSF, Bool.false_eq_true, ↓reduceIte] at h10 ⊢
            by_cases hPS : attrs.pads?.isSome = true
            · simp only [hPS, ↓reduceIte, bind, Except.bind] at h10; cases h10
            · have hPSF := Bool.eq_false_iff.mpr hPS
              simp only [hPSF, Bool.false_eq_true, ↓reduceIte] at h10 ⊢
              obtain ⟨pPad, hEqP, h11⟩ := except_bind_ok h10
              rcases pPad with ⟨pt, pl, pb, pr⟩; dsimp only at h11
              exact ⟨pt, pl, pb, pr, hEqP, h11⟩
        obtain ⟨pt, pl, pb, pr, hPadsRes, h11⟩ := hPadsSplit
        have hPZ : (pt != 0 || pl != 0 || pb != 0 || pr != 0) = false ∧
            (if (decide (cin * (4 ^ (m - 1)) > 65535) || decide (cout > 65535)) = true then
               throw "lowerOnnxToCore: Conv patchify channel count out of range"
             else
               if hPos : 0 < shapeProd ([cout, cinW, kh, kw] : List Nat) then
                 let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
                 emitPatchifyPackStages baseName (m - 1) xVid cin hin win st.nextVid >>= fun (nv1, packedVid, _, _, _, packNds) =>
                 let wFinal := mkPatchifyFinalWeight (m - 1) cout cin kh { shape := [cout, cinW, kh, kw], data := wData } hPos
                 let wfWords := Array.ofFn (n := shapeProd wFinal.shape) fun idx => wFinal.data idx
                 let wfBytes := f16WordsToBytes wfWords
                 let wfVid := nv1
                 let outVid := nv1 + 1
                 let hout := hin / kh
                 let wout := win / kw
                 let wfNd : IRNode CoreOp := {
                   name := s!"{baseName}_wfinal"
                   op := .const (.fp16 wfBytes)
                   inputs := #[]
                   outputs := #[(wfVid, { shape := #[cout, cin * (4 ^ (m - 1)), 2, 2], dtype := .fp16 })]
                 }
                 let (inArr, hasBias) :=
                   match bInfo? with
                   | some (bVid, _) => (#[packedVid, wfVid, bVid], true)
                   | none => (#[packedVid, wfVid], false)
                 let finalNd : IRNode CoreOp := {
                   name := baseName
                   op := .conv 2 2 2 2 #[0, 0, 0, 0] 1 hasBias .none
                   inputs := inArr
                   outputs := #[(outVid, { shape := #[1, cout, hout, wout], dtype := .fp16 })]
                 }
                 let outShape := [1, cout, hout, wout]
                 pure ({ st with nextVid := outVid + 1, mp := (nd.outputs[0]!, outVid, outShape, false) :: st.mp },
                   packNds ++ [wfNd, finalNd])
               else
                 throw "lowerOnnxToCore: Conv patchify empty weight shape" :
              Except String (LowerState × List (IRNode CoreOp))) = Except.ok (st', nds) := by
          cases hP : (pt != 0 || pl != 0 || pb != 0 || pr != 0)
          · rw [hP] at h11; simp only [Bool.false_eq_true, ↓reduceIte] at h11; exact ⟨rfl, h11⟩
          · simp [hP, throw, throwThe, MonadExceptOf.throw] at h11
        obtain ⟨hPadsZero, h12⟩ := hPZ
        have hCM : (decide (cin * (4 ^ (m - 1)) > 65535) || decide (cout > 65535)) = false ∧
            (if hPos : 0 < shapeProd ([cout, cinW, kh, kw] : List Nat) then
               let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
               emitPatchifyPackStages baseName (m - 1) xVid cin hin win st.nextVid >>= fun (nv1, packedVid, _, _, _, packNds) =>
               let wFinal := mkPatchifyFinalWeight (m - 1) cout cin kh { shape := [cout, cinW, kh, kw], data := wData } hPos
               let wfWords := Array.ofFn (n := shapeProd wFinal.shape) fun idx => wFinal.data idx
               let wfBytes := f16WordsToBytes wfWords
               let wfVid := nv1
               let outVid := nv1 + 1
               let hout := hin / kh
               let wout := win / kw
               let wfNd : IRNode CoreOp := {
                 name := s!"{baseName}_wfinal"
                 op := .const (.fp16 wfBytes)
                 inputs := #[]
                 outputs := #[(wfVid, { shape := #[cout, cin * (4 ^ (m - 1)), 2, 2], dtype := .fp16 })]
               }
               let (inArr, hasBias) :=
                 match bInfo? with
                 | some (bVid, _) => (#[packedVid, wfVid, bVid], true)
                 | none => (#[packedVid, wfVid], false)
               let finalNd : IRNode CoreOp := {
                 name := baseName
                 op := .conv 2 2 2 2 #[0, 0, 0, 0] 1 hasBias .none
                 inputs := inArr
                 outputs := #[(outVid, { shape := #[1, cout, hout, wout], dtype := .fp16 })]
               }
               let outShape := [1, cout, hout, wout]
               pure ({ st with nextVid := outVid + 1, mp := (nd.outputs[0]!, outVid, outShape, false) :: st.mp },
                 packNds ++ [wfNd, finalNd])
             else
               throw "lowerOnnxToCore: Conv patchify empty weight shape" :
              Except String (LowerState × List (IRNode CoreOp))) = Except.ok (st', nds) := by
          cases hC : (decide (cin * (4 ^ (m - 1)) > 65535) || decide (cout > 65535))
          · rw [hC] at h12; simp only [Bool.false_eq_true, ↓reduceIte] at h12; exact ⟨rfl, h12⟩
          · simp [hC, throw, throwThe, MonadExceptOf.throw] at h12
        obtain ⟨hChMax, h13⟩ := hCM
        split at h13
        · rename_i hWPos
          obtain ⟨pPk, hEmPack, hPure⟩ := except_bind_ok h13
          rcases pPk with ⟨nv1, packedVid, cE, hE, wE, packNds⟩
          dsimp only at hPure
          cases hPure
          -- Basic bounds
          obtain ⟨dX, hDXOnnx⟩ := Option.isSome_iff_exists.mp (hXDimsFn rfl)
          have hXBounds : 0 < cin ∧ 0 < hin ∧ 0 < win := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hDimNz
            omega
          have hKW : kh = kw ∧ (attrs.strides?.getD (1, 1)).1 = kh ∧ (attrs.strides?.getD (1, 1)).2 = kh := by
            simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hStrEq; exact ⟨hStrEq.1.1, hStrEq.1.2, hStrEq.2⟩
          have hCoutPos : 0 < cout := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hDimNz
            omega
          have hLiftX : liftOnnxToCoreTensorVal tvX = tvX := by
            apply liftOnnxToCoreTensorVal_eq_self; rw [hTvXSh]; rfl
          -- Packing stages simulation
          obtain ⟨xPacked, env1, hRunPack, hPackedSh, hCEq, hHEq, hWEq, _, hLePack, hPackLt,
            hNoLPack, hEvPack, hCorePack, hLoPack, hHiPack⟩ :=
            emitPatchifyPackStages_sim (m - 1) hEmPack hXBounds.1 hXBounds.2.1 hXBounds.2.2
              hXLt (hLiftX ▸ hCoreX) hTvXSh
          -- Final stage geometry: 2^(m-1) * 2 = kh, hin % kh = 0, win % kw = 0
          have hPow2 : 2 ^ (m - 1) * 2 = kh ∧ m ≥ 2 := by
            unfold patchifyStagesOfKernel? at hM
            split at hM <;> simp at hM <;> subst hM <;> decide
          have hDivHW : hin % kh = 0 ∧ win % kh = 0 := by
            rw [← hKW.1] at hDiv
            simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hDiv; exact hDiv
          have hPowPos : 0 < 2 ^ (m - 1) := Nat.pow_pos (by decide)
          have hHEven : 2 ≤ hE ∧ hE % 2 = 0 ∧ hE / 2 = hin / kh := by
            have hD : hin = (hin / kh) * kh := (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hDivHW.1)).symm
            have hOutPos : 0 < hin / kh := by
              by_cases h0 : hin / kh = 0
              · rw [h0, Nat.zero_mul] at hD; exact absurd hD (Nat.ne_of_gt hXBounds.2.1)
              · exact Nat.pos_of_ne_zero h0
            have hHEq' : hE = (hin / kh) * 2 := calc
              hE = hin / 2 ^ (m - 1) := hHEq
              _ = ((hin / kh) * kh) / 2 ^ (m - 1) := by rw [← hD]
              _ = ((hin / kh) * (2 ^ (m - 1) * 2)) / 2 ^ (m - 1) := by rw [← hPow2.1]
              _ = (2 ^ (m - 1) * ((hin / kh) * 2)) / 2 ^ (m - 1) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (hin / kh) (2 ^ (m - 1)), Nat.mul_assoc]
              _ = (hin / kh) * 2 := Nat.mul_div_cancel_left _ hPowPos
            omega
          have hWEven : 2 ≤ wE ∧ wE % 2 = 0 ∧ wE / 2 = win / kw := by
            rw [← hKW.1]
            have hD : win = (win / kh) * kh := (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hDivHW.2)).symm
            have hOutPos : 0 < win / kh := by
              by_cases h0 : win / kh = 0
              · rw [h0, Nat.zero_mul] at hD; exact absurd hD (Nat.ne_of_gt hXBounds.2.2)
              · exact Nat.pos_of_ne_zero h0
            have hWEq' : wE = (win / kh) * 2 := calc
              wE = win / 2 ^ (m - 1) := hWEq
              _ = ((win / kh) * kh) / 2 ^ (m - 1) := by rw [← hD]
              _ = ((win / kh) * (2 ^ (m - 1) * 2)) / 2 ^ (m - 1) := by rw [← hPow2.1]
              _ = (2 ^ (m - 1) * ((win / kh) * 2)) / 2 ^ (m - 1) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (win / kh) (2 ^ (m - 1)), Nat.mul_assoc]
              _ = (win / kh) * 2 := Nat.mul_div_cancel_left _ hPowPos
            omega
          -- Final weight const node
          let wFinal := mkPatchifyFinalWeight (m - 1) cout cin kh { shape := [cout, cinW, kh, kw], data := wData } hWPos
          let wfWords := Array.ofFn (n := shapeProd wFinal.shape) fun idx => wFinal.data idx
          let wfBytes := f16WordsToBytes wfWords
          have hCinPPos : 0 < cin * (4 ^ (m - 1)) := Nat.mul_pos hXBounds.1 (Nat.pow_pos (by decide))
          have hWfPos : ([cout, cin * (4 ^ (m - 1)), 2, 2] : List Nat).all (· > 0) = true := by
            simp [hCoutPos, hCinPPos]
          have hWfSz : wfBytes.size = 2 * shapeProd [cout, cin * (4 ^ (m - 1)), 2, 2] := by
            simp only [wfBytes, f16WordsToBytes_size, wfWords, Array.size_ofFn]; rfl
          have hWfEq : ({ shape := [cout, cin * (4 ^ (m - 1)), 2, 2],
                          data := fun idx => (f16BytesToWords wfBytes).getD idx.val 0x0000 } : TensorVal UInt16) = wFinal := by
            apply tensorVal_ext_u16 (show [cout, cin * (4 ^ (m - 1)), 2, 2] = wFinal.shape from rfl)
            intro i _ hi2
            dsimp only [wfBytes, wfWords]
            rw [f16BytesToWords_f16WordsToBytes]
            have hILt : i < (Array.ofFn (n := shapeProd wFinal.shape) fun idx => wFinal.data idx).size := by
              simpa [Array.size_ofFn] using hi2
            change (if h : i < _ then _ else _) = wFinal.data ⟨i, hi2⟩
            rw [dite_eq_left hILt]; simp
          let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
          have hWfNd := evalCoreConstNode_sim env1 s!"{baseName}_wfinal" wfBytes
            [cout, cin * (4 ^ (m - 1)), 2, 2] nv1 hWfPos hWfSz
          rw [hWfEq] at hWfNd
          let env2 := Env.set env1 nv1 (liftFp16Tensor wFinal)
          -- Final conv node
          obtain ⟨yFinal, hFinalConv, hYFinalSh, hYFinalNN⟩ :=
            evalCoreConvVal_patchify_2x2_exists (x := xPacked) (wTv := wFinal) (b? := tvB?)
              (by rw [hCEq]; exact hCinPPos)
              hCoutPos ⟨hHEven.1, hHEven.2.1⟩ ⟨hWEven.1, hWEven.2.1⟩
              hPackedSh (by rw [hCEq]; rfl) hBShOk
          rw [hHEven.2.2, hWEven.2.2] at hFinalConv hYFinalSh
          let inHasB := match bInfo? with | some (bVid, _) => (#[packedVid, nv1, bVid], true) | none => (#[packedVid, nv1], false)
          let wfNd : IRNode CoreOp := {
            name := s!"{baseName}_wfinal"
            op := .const (.fp16 wfBytes)
            inputs := #[]
            outputs := #[(nv1, { shape := #[cout, cin * (4 ^ (m - 1)), 2, 2], dtype := .fp16 })]
          }
          let finalNd : IRNode CoreOp := {
            name := baseName
            op := .conv 2 2 2 2 #[0, 0, 0, 0] 1 inHasB.2 .none
            inputs := inHasB.1
            outputs := #[(nv1 + 1, { shape := #[1, cout, hin / kh, win / kw], dtype := .fp16 })]
          }
          have hFinalNd : evalNode onnxCoreQuantSem env2 finalNd =
              some (Env.set env2 (nv1 + 1) (liftFp16Tensor yFinal)) := by
            dsimp only [finalNd, inHasB]
            cases bInfo? with
            | none =>
              cases tvB? with
              | some _ => cases hBCoreOk
              | none =>
                apply evalSingleOutputNode_sem onnxCoreQuantSem env2 _
                  [liftFp16Tensor xPacked, liftFp16Tensor wFinal] (nv1 + 1) _ yFinal rfl
                · simp only [lookupAll, env2,
                    Env.set_ne _ _ _ packedVid (Nat.ne_of_lt hPackLt), hCorePack, Env.set_eq]
                · simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
                    unliftFp16Tensor_liftFp16Tensor, coreFp16EvalCompute, hFinalConv]
                · simpa using hYFinalSh
            | some pB =>
              rcases pB with ⟨bVid, bSh⟩
              cases tvB? with
              | none => cases hBCoreOk
              | some tvB =>
                obtain ⟨hBLt, hCoreB⟩ := hBCoreOk
                apply evalSingleOutputNode_sem onnxCoreQuantSem env2 _
                  [liftFp16Tensor xPacked, liftFp16Tensor wFinal, liftFp16Tensor tvB] (nv1 + 1) _ yFinal rfl
                · simp only [lookupAll, env2,
                    Env.set_ne _ _ _ packedVid (Nat.ne_of_lt hPackLt), hCorePack, Env.set_eq,
                    Env.set_ne _ _ _ bVid (Nat.ne_of_lt (Nat.lt_of_lt_of_le hBLt hLePack)), hLoPack bVid hBLt, hCoreB]
                · simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
                    unliftFp16Tensor_liftFp16Tensor, coreFp16EvalCompute, hFinalConv]
                · simpa using hYFinalSh
          -- Prove `evalOnnxNodeExtended` takes `evalOnnxConv2DPatchify` and returns `yFinal`!
          have hConv2DErr := evalOnnxConv2D_err_of_patchify_stride hOnnxX hOnnxW hTvXSh rfl hAttrs
            (Prod.ext hKW.2.1 hKW.2.2) hM
          have hNotQW : (nd.inputs.size >= 2 && (onnxDeqWeightLookup evalSt.deqEnv nd.inputs[1]!).isSome) = false := by
            rw [← hRel.deqRel.1 nd.inputs[1]!]; exact hNotQuantW
          have hPadsSpec : (if attrs.autoPad == "NOTSET" then pure (attrs.pads?.getD (0, 0, 0, 0))
              else if attrs.pads?.isSome then throw s!"evalOnnxNode: Conv cannot specify both auto_pad='{attrs.autoPad}' and explicit pads"
              else pure (0, 0, 0, 0)) = (Except.ok (pt, pl, pb, pr) : Except String (Nat × Nat × Nat × Nat)) := by
            by_cases hNS : (attrs.autoPad == "NOTSET") = true
            · simp only [hNS, ↓reduceIte] at hPadsRes ⊢; exact hPadsRes
            · have hNSF := Bool.eq_false_iff.mpr hNS
              simp only [hNSF, Bool.false_eq_true, ↓reduceIte] at hPadsRes ⊢
              by_cases hPS : attrs.pads?.isSome = true
              · simp only [hPS, ↓reduceIte] at hPadsRes; cases hPadsRes
              · have hPSF := Bool.eq_false_iff.mpr hPS
                simp only [hPSF, Bool.false_eq_true, ↓reduceIte] at hPadsRes ⊢; exact hPadsRes
          have hEvalPatch : evalOnnxConv2DPatchify evalSt.env nd = .ok ((nd.outputs[0]!, yFinal) :: evalSt.env) :=
            evalOnnxConv2DPatchify_eq_ok hIO hOutProp.1 hFreshEnv hOnnxX hOnnxW hBSpec hAttrs
              hTvXSh rfl hDimNz
              (fun khA kwA hK => by
                have h5' := h5; rw [hK] at h5'; dsimp only at h5'
                exact (except_ite_throw_any_rt h5').1)
              hGrp hBShOk hStrEq hM hDiv hPadsSpec hPadsZero hChMax hWPos hRunPack hFinalConv
          obtain ⟨_, hC2DErr⟩ := hConv2DErr
          have hEval : evalOnnxNodeExtended opset evalSt nd = .ok { evalSt with env := (nd.outputs[0]!, yFinal) :: evalSt.env } := by
            have hIn1 : nd.inputs.size ≥ 1 := by
              simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hIO; omega
            unfold evalOnnxNodeExtended
            simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
              hFreshEval, hOp, hIn1, hOnnxX, hTvXSh, List.length_cons, List.length_nil,
              show (4 == 3) = false from rfl, hNotQW, Bool.or_self, hC2DErr, hEvalPatch]
          have hOutDimsSome : (onnxShapeToDims? [1, cout, hin / kh, win / kw]).isSome = true := by
            rw [onnxShapeToDims?_eq_logicalToDims?_core]
            unfold onnxShapeToCoreShape logicalToDims?
            simp [hCoutPos, show 0 < hin / kh by omega, show 0 < win / kw by omega]
          have hLiftY : liftOnnxToCoreTensorVal yFinal = yFinal := by
            apply liftOnnxToCoreTensorVal_eq_self; rw [hYFinalSh]; rfl
          have hNoLutAll : ∀ n ∈ packNds ++ [wfNd, finalNd], ∀ a, n.op ≠ .lut a := by
            intro n hm a
            rcases List.mem_append.mp hm with hm1 | hm2
            · exact hNoLPack n hm1 a
            · rcases List.mem_cons.mp hm2 with rfl | hm3
              · intro h; cases h
              · rcases List.mem_singleton.mp hm3 with rfl; intro h; cases h
          have hEvAll : evalNodes onnxCoreQuantSem envCore (packNds ++ [wfNd, finalNd]) =
              some (Env.set env2 (nv1 + 1) (liftFp16Tensor yFinal)) := by
            rw [evalNodes_append, hEvPack, Option.bind_some]
            unfold evalNodes
            have hW' : evalNode onnxCoreQuantSem env1 wfNd = some env2 := hWfNd
            rw [hW']; dsimp only; unfold evalNodes; rw [hFinalNd]; rfl
          refine ⟨_, Env.set env2 (nv1 + 1) (liftFp16Tensor yFinal), hEval, hEvAll, ?_, fun hNN => ⟨?_, ?_⟩⟩
          · exact lowerStateRel_add_mp_act hRel hFreshEnv (by omega) (Nat.lt_succ_self _)
              hYFinalSh hOutDimsSome (hLiftY.symm ▸ Env.set_eq _ _ _)
              (fun v hv => by
                dsimp only [env2]
                rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv (Nat.le_trans hLePack (Nat.le_succ _)))),
                    Env.set_ne _ _ _ v (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv hLePack)), hLoPack v hv])
              (fun v hv => by
                dsimp only [env2]
                have hGt1 : nv1 + 1 < v := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hv
                have hGt0 : nv1 < v := Nat.lt_trans (Nat.lt_succ_self _) hGt1
                rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hGt1), Env.set_ne _ _ _ v (Nat.ne_of_gt hGt0),
                    hHiPack v (Nat.le_of_lt hGt0)]
                exact hRel.freshCore v (Nat.le_trans hLePack (Nat.le_of_lt hGt0)))
          · rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLutAll]; exact hEvAll
          · exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN hYFinalNN
        · cases h13
    · cases h4

end Vane.Proofs.E2E
