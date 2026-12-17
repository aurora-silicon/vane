module

public import Vane.Proofs.E2E.SimHelpers
import all Vane.Frontend.Lower
import Vane.Proofs.E2E.SimTensorOpsHelpers
import Vane.Proofs.E2E.SimQuant
import Vane.Proofs.ProofHelpers

public section

/-!
# ONNX → CoreIR 1D-Conv, Split, Unsqueeze & Squeeze Simulation (`Vane.Proofs.E2E.SimConv1DSplit`)

Proves bit-exact ONNX → CoreIR simulation for:
- `lowerConv1D_sim`: FP16 3D 1D-`Conv` (`[1, Cin, Win] * [Cout, CinW, K] -> [1, Cout, Wout]`)
  lifted via `.reshape` + `.const` + `.conv` + `.reshape`.
- `lowerConvQuant1D_sim`: 3D pointwise quantized/palettized 1D-`Conv` lifted via `.reshape` +
  quantized `.conv` + `.reshape`.
- `lowerSplit_sim`: multi-output `Split` (opset ≥ 13 & ≥ 18) via induction over the `K` slice
  outputs (including 2D `[M, K]` lifting and `[1, 1, o1] -> [1, o1]` unlifting).
- `lowerUnsqueeze_sim` & `lowerSqueeze_sim`: opset ≥ 13 unit-axis insertion/removal via
  `emitReshapeBridged`.
- `lowerPad_sim`: opset ≥ 11 constant `Pad` over 4D `[1, C, H, W]` and 3D `[1, C, T]` inputs
  (zero-task all-zero alias fast path and sequential C/H/W `.const` + `.concat` with 3D↔4D
  `CoreOp.reshape` lift/unlift).
-/

namespace Vane.Proofs.E2E

open Vane.Float16
open Vane.Pe
open Vane.Quant
open Vane.Conv
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. 1D-`Conv` Geometry, Lift/Unlift Helpers, and `lowerConv1D_sim`
-- ============================================================================

private theorem onnxShapeToDims?_all_pos {sh : List Nat} {d : TensorDims}
    (h : onnxShapeToDims? sh = some d) : sh.all (· > 0) = true := by
  rw [onnxShapeToDims?_eq_logicalToDims?_core] at h
  have hPosC := logicalToDims?_all_pos h
  unfold onnxShapeToCoreShape at hPosC
  cases sh with
  | nil => exact hPosC
  | cons a r1 =>
    cases r1 with
    | nil => exact hPosC
    | cons b r2 =>
      cases r2 with
      | nil =>
        by_cases hCond : (a ≥ 2 && b ≥ 1) = true
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
          simp [show 0 < a by omega, show 0 < b by omega]
        · have hCondF : (a ≥ 2 && b ≥ 1) = false := Bool.eq_false_iff.mpr hCond
          simpa [hCondF] using hPosC
      | cons _ _ => exact hPosC

private theorem except_opt_guard_ok {ε α β : Type} {opt : Option α}
    {p : α → Bool} {e : α → ε} {k : Except ε β} {r : β}
    (hNone : opt = none → k = .ok r)
    (hSome : ∀ a, opt = some a → (if p a = true then (throw (e a) >>= fun (_ : Unit) => k) else k) = .ok r) :
    (∀ a, opt = some a → p a = false) ∧ k = .ok r := by
  cases opt with
  | none => exact ⟨(fun _ hEq => by cases hEq), hNone rfl⟩
  | some a =>
    obtain ⟨hp, hk⟩ := except_ite_throw_ok (k := fun _ => k) (hSome a rfl)
    exact ⟨(fun _ hEq => by cases hEq; exact hp), hk⟩

private theorem except_conv1d_autopad_ok {β : Type} {attrs : OnnxConv1DAttrs} {win s k : Nat}
    {cont : Nat × Nat → Except String β} {r : β}
    (h : (if (attrs.autoPad == "NOTSET") = true then pure (attrs.pads?.getD (0, 0)) >>= cont
      else if attrs.pads?.isSome = true then
        throw s!"Conv1D: cannot specify both auto_pad='{attrs.autoPad}' and explicit pads" >>= cont
      else if (attrs.autoPad == "VALID") = true then pure (0, 0) >>= cont
      else
        let ow := (win + s - 1) / s
        let padW := ((ow - 1) * s + k) - win
        if (attrs.autoPad == "SAME_UPPER") = true then pure (padW / 2, padW - padW / 2) >>= cont
        else pure (padW - padW / 2, padW / 2) >>= cont) = .ok r) :
    ∃ pl pr : Nat, cont (pl, pr) = .ok r := by
  dsimp only at h
  split at h
  · simp only [bind, Except.bind, pure, Except.pure] at h
    exact ⟨(attrs.pads?.getD (0, 0)).1, (attrs.pads?.getD (0, 0)).2, h⟩
  · split at h
    · cases h
    · split at h
      · exact ⟨0, 0, by simpa [bind, Except.bind, pure, Except.pure] using h⟩
      · split at h
        · exact ⟨_, _, by simpa [bind, Except.bind, pure, Except.pure] using h⟩
        · exact ⟨_, _, by simpa [bind, Except.bind, pure, Except.pure] using h⟩

private theorem resolveOnnxConv1D_props
    {attrs : OnnxConv1DAttrs} {cin win cout cinW k : Nat} {bSh? : Option (List Nat)}
    {rc : ResolvedOnnxConv1D}
    (hRes : resolveOnnxConv1D attrs [1, cin, win] [cout, cinW, k] bSh? = .ok rc) :
    0 < cin ∧ 0 < win ∧ 0 < cout ∧ 0 < cinW ∧ 0 < k ∧ k ≤ 8 ∧
    rc.k = k ∧ rc.outShape = [1, cout, rc.wout] ∧ 0 < rc.wout ∧
    logicalToDims? [1, cin, 1, win] = some { c := cin, h := 1, w := win } ∧
    logicalToDims? [1, cout, 1, rc.wout] = some { c := cout, h := 1, w := rc.wout } ∧
    logicalToDims? [1, cout, rc.wout] = some { c := cout, h := 1, w := rc.wout } ∧
    (∃ pt' pl' isDw,
      checkCoreConvGeom? { c := cin, h := 1, w := win } { c := cout, h := 1, w := rc.wout }
        1 k 1 rc.sx rc.pads rc.groups = some (pt', pl', isDw) ∧
      cinW = (if isDw then 1 else cin) ∧
      (rc.groups = 1 → isDw = false ∧ cinW = cin)) ∧
    (∀ bSh, bSh? = some bSh → bSh = [cout]) := by
  unfold resolveOnnxConv1D at hRes
  dsimp only at hRes
  obtain ⟨hPosNeg, h1⟩ := except_ite_throw_ok hRes
  have hPos : 0 < cin ∧ 0 < win ∧ 0 < cout ∧ 0 < cinW ∧ 0 < k ∧ k ≤ 8 := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, Nat.not_lt] at hPosNeg
    omega
  obtain ⟨_, h1'⟩ := except_opt_guard_ok (opt := attrs.kernelShape?)
    (fun h => by simp only [h] at h1; exact h1)
    (fun _ h => by simp only [h] at h1; exact h1)
  obtain ⟨_, h2⟩ := except_ite_throw_ok h1'
  obtain ⟨hBiasNe, h3⟩ := except_opt_guard_ok (opt := bSh?)
    (fun h => by simp only [h] at h2; exact h2)
    (fun _ h => by simp only [h] at h2; exact h2)
  have hBiasOk : ∀ bSh, bSh? = some bSh → bSh = [cout] := fun bSh hEq => by
    simpa [bne_eq_false_iff_eq] using hBiasNe bSh hEq
  obtain ⟨_, h4⟩ := except_ite_throw_ok h3
  obtain ⟨pl, pr, h5⟩ := except_conv1d_autopad_ok h4
  obtain ⟨_, h6⟩ := except_ite_throw_ok h5
  dsimp only at h6
  obtain ⟨_, h7⟩ := except_ite_prop_throw_ok h6
  have hInD : logicalToDims? [1, cin, 1, win] = some { c := cin, h := 1, w := win } := by
    unfold logicalToDims?; simp [hPos.1, hPos.2.1]
  let wout := (win + pl + pr - k) / (attrs.stride?.getD 1) + 1
  have hWoutPos : 0 < wout := Nat.succ_pos _
  have hOutD : logicalToDims? [1, cout, 1, wout] = some { c := cout, h := 1, w := wout } := by
    unfold logicalToDims?; simp [hPos.2.2.1, hWoutPos]
  have hOutD3 : logicalToDims? [1, cout, wout] = some { c := cout, h := 1, w := wout } := by
    unfold logicalToDims?; simp [hPos.2.2.1, hWoutPos]
  have hOutD' : logicalToDims? [1, cout, 1, (win + pl + pr - k) / (attrs.stride?.getD 1) + 1] =
      some { c := cout, h := 1, w := wout } := hOutD
  simp only [hInD, hOutD'] at h7
  cases hGeom : checkCoreConvGeom? { c := cin, h := 1, w := win } { c := cout, h := 1, w := wout }
      1 k 1 (attrs.stride?.getD 1) #[0, pl, 0, pr] (attrs.group?.getD 1) with
  | none =>
    simp only [hGeom] at h7
    cases h7
  | some gRes =>
    rcases gRes with ⟨pt', pl', isDw⟩
    simp only [hGeom] at h7
    obtain ⟨hCinWNe, hPure⟩ := except_ite_throw_ok h7
    cases hPure
    have hCinWEq : cinW = (if isDw then 1 else cin) := by simpa [bne_eq_false_iff_eq] using hCinWNe
    have hGrp1Imp : attrs.group?.getD 1 = 1 → isDw = false ∧ cinW = cin := by
      intro hG1
      rw [hG1] at hGeom
      unfold checkCoreConvGeom? at hGeom
      dsimp only at hGeom
      have hDwFalse : isDw = false := by
        split at hGeom <;> (
          split at hGeom
          · simp only [Option.some.injEq, Prod.mk.injEq] at hGeom
            rw [← hGeom.2.2]
            by_cases hC1 : cin = 1
            · subst hC1; simp
            · simp [beq_false_of_ne (Ne.symm hC1)]
          · cases hGeom)
      subst hDwFalse
      exact ⟨rfl, by simpa using hCinWEq⟩
    exact ⟨hPos.1, hPos.2.1, hPos.2.2.1, hPos.2.2.2.1, hPos.2.2.2.2.1, hPos.2.2.2.2.2,
      rfl, rfl, hWoutPos, hInD, hOutD, hOutD3,
      ⟨pt', pl', isDw, hGeom, hCinWEq, hGrp1Imp⟩, hBiasOk⟩

private theorem array_all_pos_of_list {sh : List Nat} (h : sh.all (· > 0) = true) :
    sh.toArray.all (· > 0) = true := by
  rw [Array.all_eq_true]
  intro i hi
  have hMem : sh[i]'(by simpa using hi) ∈ sh := List.getElem_mem _
  simpa using List.all_eq_true.mp h _ hMem

private theorem evalReshape_1D_lift (cin win : Nat) (hCin : 0 < cin) (hWin : 0 < win)
    (x : TensorVal UInt16) (hSh : x.shape = [1, cin, win]) :
    evalReshape #[1, cin, 1, win] x = some (liftOnnxTensorVal1DTo4D cin win x hSh) := by
  unfold evalReshape
  have hProd : shapeProd (#[1, cin, 1, win] : Array Nat).toList = shapeProd x.shape := by
    rw [hSh]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
  have hPos : (#[1, cin, 1, win] : Array Nat).all (· > 0) = true :=
    array_all_pos_of_list (sh := [1, cin, 1, win]) (by simp [hCin, hWin])
  simp only [dite_eq_left hProd, hPos, ↓reduceIte]
  rfl

private theorem evalReshape_1D_unlift (cout wout : Nat) (hCout : 0 < cout) (hWout : 0 < wout)
    (y4 : TensorVal UInt16) (hSh : y4.shape = [1, cout, 1, wout]) :
    ∃ y : TensorVal UInt16,
      unliftOnnxTensorVal4DTo1D cout wout y4 = some y ∧
      evalReshape #[1, cout, wout] y4 = some y ∧
      y.shape = [1, cout, wout] ∧
      ((∀ idx, isF16NaN (y4.data idx) = false) → ∀ idx, isF16NaN (y.data idx) = false) := by
  have hProd : shapeProd (#[1, cout, wout] : Array Nat).toList = shapeProd y4.shape := by
    rw [hSh]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
  let y : TensorVal UInt16 := {
    shape := [1, cout, wout]
    data := fun idx => y4.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProd⟩
  }
  have hUnl : unliftOnnxTensorVal4DTo1D cout wout y4 = some y := by
    unfold unliftOnnxTensorVal4DTo1D; simp only [hSh, ↓reduceDIte]; rfl
  have hRsh : evalReshape #[1, cout, wout] y4 = some y := by
    unfold evalReshape
    have hPos : (#[1, cout, wout] : Array Nat).all (· > 0) = true :=
      array_all_pos_of_list (sh := [1, cout, wout]) (by simp [hCout, hWout])
    simp only [dite_eq_left hProd, hPos, ↓reduceIte]; rfl
  exact ⟨y, hUnl, hRsh, rfl, fun hNN idx => hNN _⟩

private theorem evalCoreConstVal_weight1D
    {wSpec : OnnxInitSpec} {cout cinW k : Nat} {w : TensorVal UInt16}
    (hSpecSh : wSpec.shape = [cout, cinW, k])
    (hPos : 0 < cout ∧ 0 < cinW ∧ 0 < k)
    (hW : w = { shape := wSpec.shape, data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000 }) :
    coreFp16EvalCompute (.const (.fp16 wSpec.fp16Bytes)) []
      [{ shape := #[cout, cinW, 1, k], dtype := .fp16 }] =
      some [liftOnnxWeight1DTo4D cout cinW k w (by rw [hW, hSpecSh])] := by
  have hPos4 : ([cout, cinW, 1, k] : List Nat).all (· > 0) = true := by
    simp [hPos.1, hPos.2.1, hPos.2.2]
  have hSz4 : wSpec.fp16Bytes.size = 2 * shapeProd [cout, cinW, 1, k] := by
    have hB := wSpec.bytesSize
    rw [hSpecSh] at hB
    simpa [shapeProd, Nat.one_mul, Nat.mul_one] using hB
  have hEv := evalCoreConstVal_fp16 wSpec.fp16Bytes [cout, cinW, 1, k] hPos4 hSz4
  rw [hEv]
  simp only [Option.some.injEq, List.cons.injEq, and_true]
  refine tensorVal_ext_u16 rfl ?_
  intro i _ _
  subst hW; rfl

private theorem evalCoreConstVal_weight1D_H
    {wSpec : OnnxInitSpec} {cout cinW k : Nat}
    (hSpecSh : wSpec.shape = [cout, cinW, k])
    (hPos : 0 < cout ∧ 0 < cinW ∧ 0 < k) :
    let w : TensorVal UInt16 := {
      shape := wSpec.shape
      data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000
    }
    let w4 : TensorVal UInt16 := {
      shape := [cout, cinW, k, 1]
      data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000
    }
    evalReshape #[cout, cinW, k, 1] w = some w4 ∧
    coreFp16EvalCompute (.const (.fp16 wSpec.fp16Bytes)) []
      [{ shape := #[cout, cinW, k, 1], dtype := .fp16 }] = some [w4] := by
  intro w w4
  have hPos4 : ([cout, cinW, k, 1] : List Nat).all (· > 0) = true := by
    simp [hPos.1, hPos.2.1, hPos.2.2]
  have hProd : shapeProd (#[cout, cinW, k, 1] : Array Nat).toList = shapeProd w.shape := by
    simp [w, hSpecSh, shapeProd, Nat.mul_one]
  have hPosArr : (#[cout, cinW, k, 1] : Array Nat).all (· > 0) = true :=
    array_all_pos_of_list hPos4
  have hSz4 : wSpec.fp16Bytes.size = 2 * shapeProd [cout, cinW, k, 1] := by
    have hB := wSpec.bytesSize
    rw [hSpecSh] at hB
    simpa [shapeProd, Nat.one_mul, Nat.mul_one] using hB
  refine ⟨?_, ?_⟩
  · unfold evalReshape
    simp only [dite_eq_left hProd, hPosArr, ↓reduceIte, Option.some.injEq]
    apply tensorVal_ext_u16 rfl
    intro i _ _; rfl
  · exact evalCoreConstVal_fp16 wSpec.fp16Bytes [cout, cinW, k, 1] hPos4 hSz4

private theorem resolveOnnxConv1DExtended_props
    {attrs : OnnxConv1DAttrs} {cin win cout cinW k : Nat} {bSh? : Option (List Nat)}
    {rc : ResolvedOnnxConv1DExtended}
    (hRes : resolveOnnxConv1DExtended attrs [1, cin, win] [cout, cinW, k] bSh? = .ok rc) :
    0 < cin ∧ 0 < win ∧ 0 < cout ∧ 0 < cinW ∧ 0 < k ∧ k ≤ 16 ∧ 0 < rc.stride ∧
    rc.k = k ∧ rc.outShape = [1, cout, rc.hout] ∧ 0 < rc.hout ∧
    (rc.stride ≥ 3 → 0 < rc.hfull ∧ (rc.hout - 1) * rc.stride + 1 ≤ rc.hfull) ∧
    logicalToDims? [1, cin, win, 1] = some { c := cin, h := win, w := 1 } ∧
    logicalToDims? [1, cout, if rc.stride ≥ 3 then rc.hfull else rc.hout, 1] =
      some { c := cout, h := if rc.stride ≥ 3 then rc.hfull else rc.hout, w := 1 } ∧
    logicalToDims? [1, cout, rc.hout] = some { c := cout, h := 1, w := rc.hout } ∧
    (∃ pt' pl' isDw,
      checkCoreConvGeom? { c := cin, h := win, w := 1 }
        { c := cout, h := if rc.stride ≥ 3 then rc.hfull else rc.hout, w := 1 }
        k 1 (if rc.stride ≥ 3 then 1 else rc.stride) 1 #[rc.pl, 0, rc.pr, 0] rc.groups =
          some (pt', pl', isDw) ∧
      cinW = (if isDw then 1 else cin)) ∧
    (∀ bSh, bSh? = some bSh → bSh = [cout]) := by
  unfold resolveOnnxConv1DExtended at hRes
  dsimp only at hRes
  obtain ⟨hPosNeg, h1⟩ := except_ite_throw_ok hRes
  have hPos : 0 < cin ∧ 0 < win ∧ 0 < cout ∧ 0 < cinW ∧ 0 < k ∧ k ≤ 16 := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, Nat.not_lt] at hPosNeg
    omega
  obtain ⟨_, h1b⟩ := except_ite_throw_ok h1
  obtain ⟨_, h1'⟩ := except_opt_guard_ok (opt := attrs.kernelShape?)
    (fun h => by simp only [h] at h1b; exact h1b)
    (fun _ h => by simp only [h] at h1b; exact h1b)
  obtain ⟨_, h2⟩ := except_ite_throw_ok h1'
  obtain ⟨hBiasNe, h3⟩ := except_opt_guard_ok (opt := bSh?)
    (fun h => by simp only [h] at h2; exact h2)
    (fun _ h => by simp only [h] at h2; exact h2)
  have hBiasOk : ∀ bSh, bSh? = some bSh → bSh = [cout] := fun bSh hEq => by
    simpa [bne_eq_false_iff_eq] using hBiasNe bSh hEq
  obtain ⟨hSZero, h3b⟩ := except_ite_throw_ok h3
  have hSPos : 0 < attrs.stride?.getD 1 := by
    simp only [beq_eq_false_iff_ne] at hSZero; omega
  obtain ⟨_, h4⟩ := except_ite_throw_ok h3b
  obtain ⟨pl, pr, h5⟩ := except_conv1d_autopad_ok h4
  obtain ⟨_, h6⟩ := except_ite_throw_ok h5
  dsimp only at h6
  obtain ⟨_, h7⟩ := except_ite_prop_throw_ok h6
  obtain ⟨_, h8⟩ := except_ite_throw_ok h7
  obtain ⟨_, h9⟩ := except_ite_throw_ok h8
  let s := attrs.stride?.getD 1
  let hout := (win + pl + pr - k) / s + 1
  let hfull := win + pl + pr - k + 1
  let convH := if s ≥ 3 then hfull else hout
  let convSy := if s ≥ 3 then 1 else s
  have hHoutPos : 0 < hout := Nat.succ_pos _
  have hHfullPos : 0 < hfull := Nat.succ_pos _
  have hConvHPos : 0 < convH := by dsimp only [convH]; split <;> omega
  have hInDT : logicalToDims? [1, cin, win, 1] = some { c := cin, h := win, w := 1 } := by
    unfold logicalToDims?; simp [hPos.1, hPos.2.1]
  have hOutDT : logicalToDims? [1, cout, convH, 1] = some { c := cout, h := convH, w := 1 } := by
    unfold logicalToDims?; simp [hPos.2.2.1, hConvHPos]
  have hOutD3 : logicalToDims? [1, cout, hout] = some { c := cout, h := 1, w := hout } := by
    unfold logicalToDims?; simp [hPos.2.2.1, hHoutPos]
  have hOutDT' : logicalToDims? [1, cout,
      if attrs.stride?.getD 1 >= 3 then win + pl + pr - k + 1 else (win + pl + pr - k) / (attrs.stride?.getD 1) + 1, 1] =
      some { c := cout, h := convH, w := 1 } := hOutDT
  simp only [hInDT, hOutDT'] at h9
  cases hGeom : checkCoreConvGeom? { c := cin, h := win, w := 1 } { c := cout, h := convH, w := 1 }
      k 1 convSy 1 #[pl, 0, pr, 0] (attrs.group?.getD 1) with
  | none =>
    dsimp only [convSy, s] at hGeom
    simp only [hGeom] at h9
    cases h9
  | some gRes =>
    rcases gRes with ⟨pt', pl', isDw⟩
    dsimp only [convSy, s] at hGeom
    simp only [hGeom] at h9
    obtain ⟨hCinWNe, hPure⟩ := except_ite_throw_ok h9
    cases hPure
    have hCinWEq : cinW = (if isDw then 1 else cin) := by simpa [bne_eq_false_iff_eq] using hCinWNe
    have hSliceLe : (hout - 1) * s + 1 ≤ hfull := by
      have hDiv : (win + pl + pr - k) / s * s ≤ win + pl + pr - k := Nat.div_mul_le_self _ _
      dsimp only [hout, hfull]
      rw [Nat.add_sub_cancel]
      omega
    exact ⟨hPos.1, hPos.2.1, hPos.2.2.1, hPos.2.2.2.1, hPos.2.2.2.2.1, hPos.2.2.2.2.2, hSPos,
      rfl, rfl, hHoutPos, fun _ => ⟨hHfullPos, hSliceLe⟩,
      hInDT, hOutDT, hOutD3, ⟨pt', pl', isDw, hGeom, hCinWEq⟩, hBiasOk⟩

private theorem validSliceParams_conv1d_ext {cout hfull hout s : Nat}
    (hCout : 0 < cout) (hHout : 0 < hout) (hS : 0 < s) (hLe : (hout - 1) * s + 1 ≤ hfull) :
    let beg := #[0, 0, 0, 0]
    let en := #[1, cout, (hout - 1) * s + 1, 1]
    let st := #[1, 1, s, 1]
    validSliceParams [1, cout, hfull, 1] beg en st = true ∧
    sliceShape [1, cout, hfull, 1] beg en st = [1, cout, hout, 1] := by
  intro beg en st
  have hStep : ((hout - 1) * s + 1 + s - 1) / s = hout := by
    have hEq : (hout - 1) * s + 1 + s - 1 = hout * s := by
      cases hout with
      | zero => omega
      | succ h' => simp [Nat.succ_mul]
    rw [hEq, Nat.mul_div_cancel hout hS]
  refine ⟨?_, ?_⟩
  · unfold validSliceParams
    simp [beg, en, st]
    intro i hi
    match i with
    | 0 => simp
    | 1 => simp [hCout]
    | 2 => simp [hS, hLe]
    | 3 => simp
    | n + 4 => omega
  · unfold sliceShape sliceAxisDim
    simp [beg, en, st, List.range, List.range.loop]
    refine ⟨fun h => absurd h (by omega), ?_⟩
    simp only [show s ≠ 0 by omega, ↓reduceIte]
    have hEq : (hout - 1) * s + 1 + s - 1 = (hout - 1) * s + s := by omega
    rw [← hEq]
    exact hStep

theorem lowerConv1D_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {int64Inits : OnnxInt64InitMap} {quantInits : OnnxQuantInitMap}
    {nd : OnnxNode} {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {deqEnv : OnnxDeqWeightMap} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeqLower deqMp nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Conv")
    (hNotQuantW : (nd.inputs.size >= 2 && (lookupDeqLowerMap deqMp nd.inputs[1]!).isSome) = false)
    (hStep : lowerConv1D inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hDeqRel : DeqEnvRel nextVid deqMp deqEnv envCore)
    (hInit : InitEnvMatch inits envOnnx) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
      deqEnv envOnnx envCore := by
  unfold lowerConv1D at hStep
  obtain ⟨hArity, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨⟨⟩, hFresh, hStep⟩ := except_bind_ok hStep
  obtain ⟨hOutNe, hNotDupMp⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨xVid, xShape⟩, hXAct, hStep⟩ := except_bind_ok hStep
  cases hWSpec : onnxFp16InitLookup inits nd.inputs[1]! with
  | none => simp [hWSpec] at hStep
  | some wSpec =>
    simp only [hWSpec] at hStep
    have hBInfoStep :
        ∃ bInfo? : Option (ValueId × List Nat),
          ((optionalInputName nd = none ∧ bInfo? = none) ∨
           ∃ bn bSpec bVid bSh,
             optionalInputName nd = some bn ∧
             onnxFp16InitLookup inits bn = some bSpec ∧
             bInfo? = some (bVid, bSh) ∧
             lookupConstTensor "Conv1D" mp bn = .ok (bVid, bSh)) ∧
          (do
            let attrs ← parseOnnxConv1DAttrs nd.attributes.toList
            match xShape, wSpec.shape with
            | [1, cin, win], [cout, cinW, k] =>
              let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
              match resolveOnnxConv1D attrs xShape wSpec.shape (bInfo?.map Prod.snd) with
              | .ok rc =>
                let x4Vid := nextVid
                let w4Vid := nextVid + 1
                let y4Vid := nextVid + 2
                let outVid := nextVid + 3
                let x4Node : IRNode CoreOp := {
                  name := s!"{baseName}_x4d"
                  op := .reshape #[1, cin, 1, win]
                  inputs := #[xVid]
                  outputs := #[(x4Vid, { shape := #[1, cin, 1, win], dtype := .fp16 })]
                }
                let w4Node : IRNode CoreOp := {
                  name := s!"{baseName}_w4d"
                  op := .const (.fp16 wSpec.fp16Bytes)
                  inputs := #[]
                  outputs := #[(w4Vid, { shape := #[cout, cinW, 1, k], dtype := .fp16 })]
                }
                let convNode : IRNode CoreOp := {
                  name := s!"{baseName}_conv"
                  op := .conv 1 rc.k 1 rc.sx rc.pads rc.groups bInfo?.isSome .none
                  inputs := match bInfo? with
                    | none => #[x4Vid, w4Vid]
                    | some (bVid, _) => #[x4Vid, w4Vid, bVid]
                  outputs := #[(y4Vid, { shape := #[1, cout, 1, rc.wout], dtype := .fp16 })]
                }
                let outNode : IRNode CoreOp := {
                  name := baseName
                  op := .reshape #[1, cout, rc.wout]
                  inputs := #[y4Vid]
                  outputs := #[(outVid, { shape := #[1, cout, rc.wout], dtype := .fp16 })]
                }
                pure (nextVid + 4, (nd.outputs[0]!, outVid, rc.outShape, false) :: mp,
                  [x4Node, w4Node, convNode, outNode])
              | .error fastErr =>
                let s := attrs.stride?.getD 1
                if (9 <= k && k <= 16) || s >= 3 then
                  lowerConv1DExtended attrs cin win cout cinW wSpec bInfo? nextVid mp baseName nd.outputs[0]! xVid
                else
                  throw fastErr
            | _, _ =>
              throw s!"lowerOnnxToCore: Conv1D expects 3D input [1,Cin,Win] and 3D weight [Cout,Cin/g,K], got x={xShape} w={wSpec.shape}") =
          .ok (nv1, mp1, coreNds) := by
      cases hOpt : optionalInputName nd with
      | none =>
        rw [hOpt] at hStep; dsimp only at hStep
        exact ⟨none, Or.inl ⟨rfl, rfl⟩, by
          simp only [bind, Except.bind, pure, Except.pure, Option.map] at hStep ⊢
          exact hStep⟩
      | some bn =>
        rw [hOpt] at hStep; dsimp only at hStep
        obtain ⟨hBInitSome, hStep⟩ := except_ite_throw_ok hStep
        obtain ⟨bSpec, hBSp⟩ : ∃ s, onnxFp16InitLookup inits bn = some s := by
          cases h : onnxFp16InitLookup inits bn with
          | none => rw [h] at hBInitSome; cases hBInitSome
          | some s => exact ⟨s, rfl⟩
        obtain ⟨⟨bVid, bSh⟩, hBC, hStep⟩ := except_bind_ok hStep
        exact ⟨some (bVid, bSh), Or.inr ⟨bn, bSpec, bVid, bSh, rfl, hBSp, rfl, hBC⟩, by
          simp only [bind, Except.bind, pure, Except.pure, Option.map] at hStep ⊢
          exact hStep⟩
    obtain ⟨bInfo?, hBInfoCases, hStep⟩ := hBInfoStep
    obtain ⟨attrs, hAttrs, hStep⟩ := except_bind_ok hStep
    rcases hXSh3 : xShape with _ | ⟨b0, _ | ⟨cin, _ | ⟨win, _ | _⟩⟩⟩
    · simp [hXSh3] at hStep
    · simp [hXSh3] at hStep
    · simp [hXSh3] at hStep
    · cases b0 with
      | zero => simp [hXSh3] at hStep
      | succ b0' =>
        cases b0' with
        | succ _ => simp [hXSh3] at hStep
        | zero =>
          rcases hWSh3 : wSpec.shape with _ | ⟨cout, _ | ⟨cinW, _ | ⟨k, _ | _⟩⟩⟩
          · simp [hXSh3, hWSh3] at hStep
          · simp [hXSh3, hWSh3] at hStep
          · simp [hXSh3, hWSh3] at hStep
          · simp only [hXSh3, hWSh3] at hStep
            have hLuX := lookupActivation_ok hXAct
            obtain ⟨hXLt, tvX, hOnnxX, hCoreX, hShX, _⟩ := hRel.2.1 nd.inputs[0]! xVid xShape false hLuX
            simp only [Bool.false_eq_true, ↓reduceIte] at hCoreX
            have hLiftX : liftOnnxToCoreTensorVal tvX = tvX :=
              liftOnnxToCoreTensorVal_eq_self tvX (by rw [hShX, hXSh3]; rfl)
            rw [hLiftX] at hCoreX
            have hTvXSh : tvX.shape = [1, cin, win] := hShX.trans hXSh3
            have hInitW := hInit nd.inputs[1]! wSpec
              ((onnxFp16InitLookup_eq_lookupOnnxInitSpec inits nd.inputs[1]!).symm.trans hWSpec)
            let tvW : TensorVal UInt16 := {
              shape := wSpec.shape
              data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000
            }
            have hOnnxW : onnxValEnvLookup envOnnx nd.inputs[1]! = some tvW := hInitW
            have hTvWSh : tvW.shape = [cout, cinW, k] := hWSh3
            have hBiasExtract :
                ∃ tvB? : Option (TensorVal UInt16),
                  ((optionalInputName nd = none ∧ bInfo? = none ∧ tvB? = none) ∨
                   ∃ bn bSpec bVid bSh tvB,
                     optionalInputName nd = some bn ∧
                     onnxFp16InitLookup inits bn = some bSpec ∧
                     bInfo? = some (bVid, bSh) ∧
                     tvB? = some tvB ∧
                     onnxValEnvLookup envOnnx bn = some tvB ∧
                     bVid < nextVid ∧
                     envCore bVid = some (liftFp16Tensor tvB) ∧
                     tvB.shape = bSh) := by
              rcases hBInfoCases with ⟨hOptN, rfl⟩ | ⟨bn, bSpec, bVid, bSh, hOptS, hBSp, rfl, hBConst⟩
              · exact ⟨none, Or.inl ⟨hOptN, rfl, rfl⟩⟩
              · obtain ⟨hBLt, tvB, hOnnxB, hCoreB, hShB, _⟩ :=
                  hRel.2.1 bn bVid bSh true (lookupConstTensor_ok hBConst)
                simp only [↓reduceIte] at hCoreB
                exact ⟨some tvB, Or.inr ⟨bn, bSpec, bVid, bSh, tvB, hOptS, hBSp, rfl, rfl,
                  hOnnxB, hBLt, hCoreB, hShB⟩⟩
            obtain ⟨tvB?, hBiasRel⟩ := hBiasExtract
            have hBShEq : tvB?.map TensorVal.shape = bInfo?.map Prod.snd := by
              rcases hBiasRel with ⟨_, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl, _, _, _, hShB⟩
              · rfl
              · simp [hShB]
            let x4 := liftOnnxTensorVal1DTo4D cin win tvX hTvXSh
            let outName := nd.outputs[0]!
            let baseName := if nd.name.isEmpty then outName else nd.name
            have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
              rw [← hRel.1 outName]; exact hNotDupMp
            have hDisjDeq := checkOutputsDisjointFromDeq_of_lower hDeqRel hDisjD
            have hInGe1 : nd.inputs.size >= 1 := by
              simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hArity
              rcases hArity.1 with h2 | h3 <;> omega
            have hNotQuantOnnx : (nd.inputs.size >= 2 && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome) = false := by
              rw [← hDeqRel.1]; exact hNotQuantW
            have mkEvalNd : ∀ yOnnx,
                evalOnnxConv1D inits envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) →
                evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
                  .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv) := fun yOnnx hEv => by
              unfold evalOnnxNode
              simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ,
                hDisjDeq, hOp, hInGe1, hOnnxX, hTvXSh, List.length_cons, List.length_nil,
                beq_self_eq_true, hNotQuantOnnx, hEv, pure, Except.pure]
            cases hFast : resolveOnnxConv1D attrs [1, cin, win] [cout, cinW, k] (bInfo?.map Prod.snd) with
            | ok rc =>
              rw [hFast] at hStep
              cases hStep
              obtain ⟨hCin, hWin, hCout, hCinW, hKPos, _, hRcK, hOutShEq, hWoutPos,
                hInD4, hOutD4, hOutD3, ⟨pt', pl', isDw, hGeom, hCinWEq, _⟩, hBiasShOk⟩ :=
                resolveOnnxConv1D_props hFast
              let w4 := liftOnnxWeight1DTo4D cout cinW k tvW hTvWSh
              have hWB : coreConvWBShapeOk w4 tvB? cin cout 1 k isDw = true := by
                unfold coreConvWBShapeOk
                have hW4Sh : w4.shape = [cout, if isDw then 1 else cin, 1, k] := by
                  simp [w4, liftOnnxWeight1DTo4D, hCinWEq]
                simp only [hW4Sh, beq_self_eq_true, Bool.true_and]
                rcases hBiasRel with ⟨_, _, rfl⟩ | ⟨_, _, _, bSh, tvB, _, _, hBInf, rfl, _, _, _, hShB⟩
                · rfl
                · simp [hShB, hBiasShOk bSh (by simp [hBInf])]
              have hPair4 : convShapePairOk x4.shape [1, cout, 1, rc.wout] 1 k 1 rc.sx rc.pads rc.groups = true := rfl
              obtain ⟨_, y4, hEvalConv4, hY4Sh, hY4NN⟩ :=
                evalCoreConvVal_of_geom x4 w4 tvB? [1, cout, 1, rc.wout]
                  { c := cin, h := 1, w := win } { c := cout, h := 1, w := rc.wout }
                  1 k 1 rc.sx rc.pads rc.groups pt' pl' isDw hInD4 hOutD4 hPair4 hGeom hWB
              obtain ⟨yOnnx, hUnlY, hRshY, hYSh, hYNNImp⟩ :=
                evalReshape_1D_unlift cout rc.wout hCout hWoutPos y4 hY4Sh
              have hYNN : ∀ idx, isF16NaN (yOnnx.data idx) = false := hYNNImp hY4NN
              have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
                liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYSh]; rfl)
              have hEvalConv1DNd : evalOnnxConv1D inits envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) := by
                unfold evalOnnxConv1D
                simp only [hArity, outName, hOutNe, hNotDupOnnx, Bool.false_eq_true, ↓reduceIte,
                  hOnnxX, hWSpec, Option.isNone_some, hOnnxW, bind, Except.bind, pure, Except.pure]
                have hRcO : resolveOnnxConv1D attrs [1, cin, win] [cout, cinW, k] (tvB?.map TensorVal.shape) = .ok rc := by
                  rw [hBShEq]; exact hFast
                rcases hBiasRel with ⟨hOptN, _, rfl⟩ | ⟨bn, bSpec, _, _, tvB, hOptS, hBSp, _, rfl, hOnnxB, _, _, _⟩ <;>
                (first
                  | (dsimp only [optionalInputName] at hOptN; rw [hOptN]; dsimp only; simp only [hAttrs])
                  | (dsimp only [optionalInputName] at hOptS; rw [hOptS]; dsimp only
                     simp only [hBSp, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hOnnxB, hAttrs])) <;>
                (split
                 · rename_i cin1 win1 cout1 cinW1 k1 hX1 hW1
                   have h1 : [1, cin, win] = [1, cin1, win1] := hTvXSh.symm.trans hX1
                   have h2 : [cout, cinW, k] = [cout1, cinW1, k1] := hTvWSh.symm.trans hW1
                   injection h1 with _ h1'; injection h1' with hCinE h1''; injection h1'' with hWinE _
                   injection h2 with hCoutE h2'; injection h2' with hCinWE h2''; injection h2'' with hKE _
                   subst hCinE; subst hWinE; subst hCoutE; subst hCinWE; subst hKE
                   simp only [hTvXSh, hTvWSh, hRcO, hRcK]
                   have hEqC : evalCoreConvVal 1 k 1 rc.sx rc.pads rc.groups .none
                       (liftOnnxTensorVal1DTo4D cin win tvX hX1)
                       (liftOnnxWeight1DTo4D cout cinW k tvW hW1) _
                       { shape := #[1, cout, 1, rc.wout], dtype := .fp16 } = some [y4] := hEvalConv4
                   rw [hEqC]; dsimp only
                   rw [hUnlY]
                 · rename_i hNe
                   exact absurd hTvWSh (hNe cin win cout cinW k hTvXSh))
              have hEvalNd := mkEvalNd yOnnx hEvalConv1DNd
              let x4Node : IRNode CoreOp := {
                name := s!"{baseName}_x4d"
                op := .reshape #[1, cin, 1, win]
                inputs := #[xVid]
                outputs := #[(nextVid, { shape := #[1, cin, 1, win], dtype := .fp16 })]
              }
              let w4Node : IRNode CoreOp := {
                name := s!"{baseName}_w4d"
                op := .const (.fp16 wSpec.fp16Bytes)
                inputs := #[]
                outputs := #[(nextVid + 1, { shape := #[cout, cinW, 1, k], dtype := .fp16 })]
              }
              let convNode : IRNode CoreOp := {
                name := s!"{baseName}_conv"
                op := .conv 1 rc.k 1 rc.sx rc.pads rc.groups bInfo?.isSome .none
                inputs := match bInfo? with
                  | none => #[nextVid, nextVid + 1]
                  | some (bVid, _) => #[nextVid, nextVid + 1, bVid]
                outputs := #[(nextVid + 2, { shape := #[1, cout, 1, rc.wout], dtype := .fp16 })]
              }
              let outNode : IRNode CoreOp := {
                name := baseName
                op := .reshape #[1, cout, rc.wout]
                inputs := #[nextVid + 2]
                outputs := #[(nextVid + 3, { shape := #[1, cout, rc.wout], dtype := .fp16 })]
              }
              have hSt0 := CoreMacroState.init hRel
              have hNd1 : evalNode onnxCoreQuantSem envCore x4Node =
                  some (Env.set envCore nextVid (liftFp16Tensor x4)) :=
                evalSingleOutputNode_sem onnxCoreQuantSem envCore x4Node [liftFp16Tensor tvX] nextVid _ x4 rfl
                  (by simp [x4Node, lookupAll, hCoreX])
                  (by simp [x4Node, x4, onnxCoreQuantSem, mkCoreSemantics,
                        evalReshape_liftFp16Tensor _ _ _ (evalReshape_1D_lift cin win hCin hWin tvX hTvXSh)])
                  rfl
              have hSt1 := hSt0.stepNoLut x4Node (liftFp16Tensor x4) (fun _ h => by cases h) hNd1
              let env1 := Env.set envCore nextVid (liftFp16Tensor x4)
              have hNd2 : evalNode onnxCoreQuantSem env1 w4Node =
                  some (Env.set env1 (nextVid + 1) (liftFp16Tensor w4)) :=
                evalSingleOutputNode_sem onnxCoreQuantSem env1 w4Node [] (nextVid + 1) _ w4 rfl
                  (by simp [w4Node, lookupAll])
                  (by simp [w4Node, w4, tvW, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
                        coreFp16QuantEvalCompute, unliftFp16Tensors?,
                        evalCoreConstVal_weight1D hWSh3 ⟨hCout, hCinW, hKPos⟩ rfl])
                  rfl
              have hSt2 := hSt1.stepNoLut w4Node (liftFp16Tensor w4) (fun _ h => by cases h) hNd2
              let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor w4)
              have hEnv2X4 : env2 nextVid = some (liftFp16Tensor x4) := by
                simp [env2, env1, Env.set, beq_false_of_ne (by omega : nextVid ≠ nextVid + 1)]
              have hEnv2W4 : env2 (nextVid + 1) = some (liftFp16Tensor w4) := by
                simp [env2, Env.set]
              have hNd3 : evalNode onnxCoreQuantSem env2 convNode =
                  some (Env.set env2 (nextVid + 2) (liftFp16Tensor y4)) := by
                rcases hBiasRel with ⟨_, rfl, rfl⟩ | ⟨_, _, bVid, bSh, tvB, _, _, rfl, rfl, _, hBLt, hCoreB, _⟩
                · exact evalSingleOutputNode_sem onnxCoreQuantSem env2 convNode
                    [liftFp16Tensor x4, liftFp16Tensor w4] (nextVid + 2) _ y4 rfl
                    (by simp [convNode, lookupAll, hEnv2X4, hEnv2W4])
                    (by simp [convNode, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
                          coreFp16QuantEvalCompute, unliftFp16Tensor_liftFp16Tensor,
                          coreFp16EvalCompute, hRcK, hEvalConv4])
                    (by simpa using hY4Sh)
                · have hEnv2B : env2 bVid = some (liftFp16Tensor tvB) := by
                    simp [env2, env1, Env.set,
                      beq_false_of_ne (Nat.ne_of_lt (Nat.lt_trans hBLt (Nat.lt_succ_self _))),
                      beq_false_of_ne (Nat.ne_of_lt hBLt), hCoreB]
                  exact evalSingleOutputNode_sem onnxCoreQuantSem env2 convNode
                    [liftFp16Tensor x4, liftFp16Tensor w4, liftFp16Tensor tvB] (nextVid + 2) _ y4 rfl
                    (by simp [convNode, lookupAll, hEnv2X4, hEnv2W4, hEnv2B])
                    (by simp [convNode, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
                          coreFp16QuantEvalCompute, unliftFp16Tensor_liftFp16Tensor,
                          coreFp16EvalCompute, hRcK, hEvalConv4])
                    (by simpa using hY4Sh)
              have hSt3 := hSt2.stepNoLut convNode (liftFp16Tensor y4) (fun _ h => by cases h) hNd3
              let env3 := Env.set env2 (nextVid + 2) (liftFp16Tensor y4)
              have hEnv3Y4 : env3 (nextVid + 2) = some (liftFp16Tensor y4) := by
                simp [env3, Env.set]
              have hNd4 : evalNode onnxCoreQuantSem env3 outNode =
                  some (Env.set env3 (nextVid + 3) (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
                rw [hLiftY]
                exact evalSingleOutputNode_sem onnxCoreQuantSem env3 outNode [liftFp16Tensor y4] (nextVid + 3) _ yOnnx rfl
                  (by simp [outNode, lookupAll, hEnv3Y4])
                  (by simp [outNode, onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRshY])
                  (by simpa using hYSh)
              have hEvalOnnx4 : evalNodes onnxCoreQuantSem envCore [x4Node, w4Node, convNode, outNode] =
                  some (Env.set env3 (nextVid + 3) (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
                have hSeq := hSt3.hOnnx
                simp only [List.nil_append, List.cons_append] at hSeq
                have hApp : [x4Node, w4Node, convNode, outNode] = [x4Node, w4Node, convNode] ++ [outNode] := rfl
                rw [hApp, evalNodes_append, hSeq]
                dsimp only [env3, env2, env1] at hNd4 ⊢
                simp only [evalNodes, Option.bind_some, hNd4]
              have hNoLut : ∀ n ∈ [x4Node, w4Node, convNode, outNode], ∀ a, n.op ≠ .lut a := by
                intro n hn a hEq
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
                rcases hn with rfl | rfl | rfl | rfl <;> cases hEq
              have hRes := lowerOnnxNodeResult_single
                (emitted := [x4Node, w4Node, convNode, outNode]) (envMid := env3) (nvMid := nextVid + 3)
                hRel (by omega) hSt3.hFrameLow
                (fun v hv => (hSt3.hFrameHigh v hv).trans (hRel.2.2 v (by omega)).symm)
                (hYSh.trans hOutShEq.symm)
                (by rw [hOutShEq, onnxShapeToDims?_of_logicalToDims? hOutD3]; rfl)
                hNotDupOnnx hEvalNd hEvalOnnx4
                (fun _ => ⟨by rw [evalNodes_onnx_eq_core_of_no_lut _ _ hNoLut]; exact hEvalOnnx4, hYNN⟩)
              cases bInfo? <;> exact hRes
            | error fastErr =>
              rw [hFast] at hStep; dsimp only at hStep
              by_cases hExtCond : ((9 <= k && k <= 16) || attrs.stride?.getD 1 >= 3) = true
              · simp only [hExtCond, ↓reduceIte] at hStep
                unfold lowerConv1DExtended at hStep
                rw [hWSh3] at hStep
                obtain ⟨rc, hRc, hStep⟩ := except_bind_ok hStep
                obtain ⟨hCin, hWin, hCout, hCinW, hKPos, _, hSPos, hRcK, hOutShEq, hHoutPos,
                  hHfullProps, hInDT, hOutDT, hOutD3, ⟨pt', pl', isDw, hGeom, hCinWEq⟩, hBiasShOk⟩ :=
                  resolveOnnxConv1DExtended_props hRc
                have hRshX4 : evalReshape #[1, cin, 1, win] tvX = some x4 :=
                  evalReshape_1D_lift cin win hCin hWin tvX hTvXSh
                obtain ⟨xT, hTrX, hXTSh, _⟩ := evalTranspose_0132_h1w hCin hWin x4 rfl
                obtain ⟨hRshW4, hConstW4⟩ := evalCoreConstVal_weight1D_H hWSh3 ⟨hCout, hCinW, hKPos⟩
                let w4 : TensorVal UInt16 := {
                  shape := [cout, cinW, k, 1]
                  data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000
                }
                have hWB : coreConvWBShapeOk w4 tvB? cin cout k 1 isDw = true := by
                  unfold coreConvWBShapeOk
                  have hW4Sh : w4.shape = [cout, if isDw then 1 else cin, k, 1] := by
                    simp [w4, hCinWEq]
                  simp only [hW4Sh, beq_self_eq_true, Bool.true_and]
                  rcases hBiasRel with ⟨_, _, rfl⟩ | ⟨_, _, _, bSh, tvB, _, _, hBInf, rfl, _, _, _, hShB⟩
                  · rfl
                  · simp [hShB, hBiasShOk bSh (by simp [hBInf])]
                let convSy := if rc.stride == 1 || rc.stride == 2 then rc.stride else 1
                let convH := if rc.stride == 1 || rc.stride == 2 then rc.hout else rc.hfull
                have hSyHEq :
                    convSy = (if rc.stride ≥ 3 then 1 else rc.stride) ∧
                    convH = (if rc.stride ≥ 3 then rc.hfull else rc.hout) := by
                  dsimp only [convSy, convH]
                  by_cases h12 : (rc.stride == 1 || rc.stride == 2) = true
                  · simp only [Bool.or_eq_true, beq_iff_eq] at h12
                    have hGe3 : ¬ (rc.stride ≥ 3) := by omega
                    simp [h12, hGe3]
                  · have h12F : (rc.stride == 1 || rc.stride == 2) = false := Bool.eq_false_iff.mpr h12
                    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h12F
                    have hGe3 : rc.stride ≥ 3 := by omega
                    simp [h12F, hGe3]
                obtain ⟨hSyEq, hHEq⟩ := hSyHEq
                have hOutDT' : logicalToDims? [1, cout, convH, 1] = some { c := cout, h := convH, w := 1 } := by
                  rw [hHEq]; exact hOutDT
                have hGeom' : checkCoreConvGeom? { c := cin, h := win, w := 1 } { c := cout, h := convH, w := 1 }
                    k 1 convSy 1 #[rc.pl, 0, rc.pr, 0] rc.groups = some (pt', pl', isDw) := by
                  rw [hHEq, hSyEq]; exact hGeom
                have hPairT : convShapePairOk xT.shape [1, cout, convH, 1] k 1 convSy 1 #[rc.pl, 0, rc.pr, 0] rc.groups = true := by
                  rw [hXTSh]; rfl
                obtain ⟨_, yConv, hEvalConvT, hYConvSh, hYConvNN⟩ :=
                  evalCoreConvVal_of_geom xT w4 tvB? [1, cout, convH, 1]
                    { c := cin, h := win, w := 1 } { c := cout, h := convH, w := 1 }
                    k 1 convSy 1 #[rc.pl, 0, rc.pr, 0] rc.groups pt' pl' isDw (hXTSh.symm ▸ hInDT) hOutDT' hPairT hGeom' hWB
                let x4Node : IRNode CoreOp := {
                  name := s!"{baseName}_x4d"
                  op := .reshape #[1, cin, 1, win]
                  inputs := #[xVid]
                  outputs := #[(nextVid, { shape := #[1, cin, 1, win], dtype := .fp16 })]
                }
                let xTNode : IRNode CoreOp := {
                  name := s!"{baseName}_xt"
                  op := .transpose #[0, 1, 3, 2]
                  inputs := #[nextVid]
                  outputs := #[(nextVid + 1, { shape := #[1, cin, win, 1], dtype := .fp16 })]
                }
                let w4Node : IRNode CoreOp := {
                  name := s!"{baseName}_w4d"
                  op := .const (.fp16 wSpec.fp16Bytes)
                  inputs := #[]
                  outputs := #[(nextVid + 2, { shape := #[cout, cinW, rc.k, 1], dtype := .fp16 })]
                }
                let convNode : IRNode CoreOp := {
                  name := s!"{baseName}_conv"
                  op := .conv rc.k 1 convSy 1 #[rc.pl, 0, rc.pr, 0] rc.groups bInfo?.isSome .none
                  inputs := match bInfo? with
                    | none => #[nextVid + 1, nextVid + 2]
                    | some (bVid, _) => #[nextVid + 1, nextVid + 2, bVid]
                  outputs := #[(nextVid + 3, { shape := #[1, cout, convH, 1], dtype := .fp16 })]
                }
                have hSt0 := CoreMacroState.init hRel
                have hNd1 : evalNode onnxCoreQuantSem envCore x4Node =
                    some (Env.set envCore nextVid (liftFp16Tensor x4)) :=
                  evalSingleOutputNode_sem onnxCoreQuantSem envCore x4Node [liftFp16Tensor tvX] nextVid _ x4 rfl
                    (by simp [x4Node, lookupAll, hCoreX])
                    (by simp [x4Node, onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRshX4])
                    rfl
                have hSt1 := hSt0.stepNoLut x4Node (liftFp16Tensor x4) (fun _ h => by cases h) hNd1
                let env1 := Env.set envCore nextVid (liftFp16Tensor x4)
                have hNd2 : evalNode onnxCoreQuantSem env1 xTNode =
                    some (Env.set env1 (nextVid + 1) (liftFp16Tensor xT)) :=
                  evalSingleOutputNode_sem onnxCoreQuantSem env1 xTNode [liftFp16Tensor x4] (nextVid + 1) _ xT rfl
                    (by simp [xTNode, env1, Env.set, lookupAll])
                    (by simp [xTNode, onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hTrX])
                    (by simpa using hXTSh)
                have hSt2 := hSt1.stepNoLut xTNode (liftFp16Tensor xT) (fun _ h => by cases h) hNd2
                let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor xT)
                have hNd3 : evalNode onnxCoreQuantSem env2 w4Node =
                    some (Env.set env2 (nextVid + 2) (liftFp16Tensor w4)) :=
                  evalSingleOutputNode_sem onnxCoreQuantSem env2 w4Node [] (nextVid + 2) _ w4 rfl
                    (by simp [w4Node, lookupAll])
                    (by simp [w4Node, w4, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
                          coreFp16QuantEvalCompute, unliftFp16Tensors?, hRcK, hConstW4])
                    (by simp [w4, hRcK])
                have hSt3 := hSt2.stepNoLut w4Node (liftFp16Tensor w4) (fun _ h => by cases h) hNd3
                let env3 := Env.set env2 (nextVid + 2) (liftFp16Tensor w4)
                have hEnv3XT : env3 (nextVid + 1) = some (liftFp16Tensor xT) := by
                  simp [env3, env2, Env.set, beq_false_of_ne (by omega : nextVid + 1 ≠ nextVid + 2)]
                have hEnv3W4 : env3 (nextVid + 2) = some (liftFp16Tensor w4) := by
                  simp [env3, Env.set]
                have hNd4 : evalNode onnxCoreQuantSem env3 convNode =
                    some (Env.set env3 (nextVid + 3) (liftFp16Tensor yConv)) := by
                  rcases hBiasRel with ⟨_, rfl, rfl⟩ | ⟨_, _, bVid, bSh, tvB, _, _, rfl, rfl, _, hBLt, hCoreB, _⟩
                  · exact evalSingleOutputNode_sem onnxCoreQuantSem env3 convNode
                      [liftFp16Tensor xT, liftFp16Tensor w4] (nextVid + 3) _ yConv rfl
                      (by simp [convNode, lookupAll, hEnv3XT, hEnv3W4])
                      (by simp [convNode, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
                            coreFp16QuantEvalCompute, unliftFp16Tensor_liftFp16Tensor,
                            coreFp16EvalCompute, hRcK, hEvalConvT])
                      (by simpa using hYConvSh)
                  · have hEnv3B : env3 bVid = some (liftFp16Tensor tvB) := by
                      simp [env3, env2, env1, Env.set,
                        beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hBLt (Nat.le_add_right _ 2))),
                        beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hBLt (Nat.le_add_right _ 1))),
                        beq_false_of_ne (Nat.ne_of_lt hBLt), hCoreB]
                    exact evalSingleOutputNode_sem onnxCoreQuantSem env3 convNode
                      [liftFp16Tensor xT, liftFp16Tensor w4, liftFp16Tensor tvB] (nextVid + 3) _ yConv rfl
                      (by simp [convNode, lookupAll, hEnv3XT, hEnv3W4, hEnv3B])
                      (by simp [convNode, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
                            coreFp16QuantEvalCompute, unliftFp16Tensor_liftFp16Tensor,
                            coreFp16EvalCompute, hRcK, hEvalConvT])
                      (by simpa using hYConvSh)
                have hSt4 := hSt3.stepNoLut convNode (liftFp16Tensor yConv) (fun _ h => by cases h) hNd4
                let env4 := Env.set env3 (nextVid + 3) (liftFp16Tensor yConv)
                -- Handle optional stride >= 3 slice
                have hPreTrBranch :
                    ∃ (nvAfterConv yTVid : Nat) (preTrNodes : List (IRNode CoreOp))
                      (yT : TensorVal UInt16) (envPreTr : Env CoreQuantScalar),
                      (let (nvAfterTr, y4Vid, trNodes) :=
                         emitChunkedTransposeHW s!"{baseName}_yt" yTVid cout rc.hout 1 nvAfterConv
                       let outNode : IRNode CoreOp := {
                         name := baseName
                         op := .reshape #[1, cout, rc.hout]
                         inputs := #[y4Vid]
                         outputs := #[(nvAfterTr, { shape := #[1, cout, rc.hout], dtype := .fp16 })]
                       }
                       (Except.ok (nvAfterTr + 1, (outName, nvAfterTr, rc.outShape, false) :: mp,
                         preTrNodes ++ trNodes ++ [outNode]) :
                         Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)))) =
                        Except.ok (nv1, mp1, coreNds) ∧
                      yTVid < nvAfterConv ∧
                      yT.shape = [1, cout, rc.hout, 1] ∧
                      (∀ idx, isF16NaN (yT.data idx) = false) ∧
                      envPreTr yTVid = some (liftFp16Tensor yT) ∧
                      CoreMacroState nextVid mp envOnnx envCore nvAfterConv envPreTr preTrNodes ∧
                      (if rc.stride == 1 || rc.stride == 2 then
                        evalCoreConvVal rc.k 1 rc.stride 1 #[rc.pl, 0, rc.pr, 0] rc.groups .none xT w4 tvB?
                          { shape := #[1, cout, rc.hout, 1], dtype := .fp16 } = some [yT]
                      else
                        evalCoreConvVal rc.k 1 1 1 #[rc.pl, 0, rc.pr, 0] rc.groups .none xT w4 tvB?
                          { shape := #[1, cout, rc.hfull, 1], dtype := .fp16 } = some [yConv] ∧
                        evalSlice #[0, 0, 0, 0] #[1, cout, (rc.hout - 1) * rc.stride + 1, 1] #[1, 1, rc.stride, 1] yConv =
                          some yT) := by
                  by_cases h12 : (rc.stride == 1 || rc.stride == 2) = true
                  · simp only [h12, ↓reduceIte] at hStep ⊢
                    have hSy12 : convSy = rc.stride := by simp [convSy, h12]
                    have hH12 : convH = rc.hout := by simp [convH, h12]
                    refine ⟨nextVid + 4, nextVid + 3, [x4Node, xTNode, w4Node, convNode], yConv, env4,
                      by cases bInfo? <;> simpa [x4Node, xTNode, w4Node, convNode, convSy, convH, baseName, outName, h12, pure, Except.pure] using hStep,
                      by omega, hH12 ▸ hYConvSh, hYConvNN, by simp [env4, Env.set], ?_, ?_⟩
                    · simpa [List.append_assoc] using hSt4
                    · simpa [hRcK, hSy12, hH12] using hEvalConvT
                  · have h12F : (rc.stride == 1 || rc.stride == 2) = false := Bool.eq_false_iff.mpr h12
                    simp only [h12F, Bool.false_eq_true, ↓reduceIte] at hStep ⊢
                    have hGe3 : rc.stride ≥ 3 := by
                      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h12F; omega
                    obtain ⟨hHfullPos, hSliceLe⟩ := hHfullProps hGe3
                    have hSy1 : convSy = 1 := by simp [convSy, h12F]
                    have hHF : convH = rc.hfull := by simp [convH, h12F]
                    have hYConvShF : yConv.shape = [1, cout, rc.hfull, 1] := hHF ▸ hYConvSh
                    obtain ⟨hValSl, hSlSh⟩ := validSliceParams_conv1d_ext hCout hHoutPos hSPos hSliceLe
                    have hPosYConv : yConv.shape.all (· > 0) = true := by
                      rw [hYConvShF]; simp [hCout, hHfullPos]
                    obtain ⟨yT, hEvalSl, hYTSh, hYTNNImp⟩ :=
                      evalSlice_exists_of_valid hPosYConv (hYConvShF.symm ▸ hValSl)
                    have hYTSh' : yT.shape = [1, cout, rc.hout, 1] := by
                      rw [hYTSh, hYConvShF, hSlSh]
                    let slNode : IRNode CoreOp := {
                      name := s!"{baseName}_sl"
                      op := .slice #[0, 0, 0, 0] #[1, cout, (rc.hout - 1) * rc.stride + 1, 1] #[1, 1, rc.stride, 1]
                      inputs := #[nextVid + 3]
                      outputs := #[(nextVid + 4, { shape := #[1, cout, rc.hout, 1], dtype := .fp16 })]
                    }
                    have hNdSl : evalNode onnxCoreQuantSem env4 slNode =
                        some (Env.set env4 (nextVid + 4) (liftFp16Tensor yT)) :=
                      evalSingleOutputNode_sem onnxCoreQuantSem env4 slNode [liftFp16Tensor yConv] (nextVid + 4) _ yT rfl
                        (by simp [slNode, env4, Env.set, lookupAll])
                        (by simp [slNode, onnxCoreQuantSem, mkCoreSemantics, evalSlice_liftFp16Tensor _ _ _ _ _ hEvalSl])
                        (by simpa using hYTSh')
                    have hSt5 := hSt4.stepNoLut slNode (liftFp16Tensor yT) (fun _ h => by cases h) hNdSl
                    refine ⟨nextVid + 5, nextVid + 4, [x4Node, xTNode, w4Node, convNode, slNode], yT,
                      Env.set env4 (nextVid + 4) (liftFp16Tensor yT),
                      by cases bInfo? <;> simpa [x4Node, xTNode, w4Node, convNode, slNode, convSy, convH, baseName, outName, h12F, pure, Except.pure] using hStep,
                      by omega, hYTSh',
                      hYTNNImp hYConvNN, by simp [Env.set], ?_, ?_, hEvalSl⟩
                    · simpa [List.append_assoc] using hSt5
                    · simpa [hRcK, hSy1, hHF] using hEvalConvT
                obtain ⟨nvAfterConv, yTVid, preTrNodes, yT, envPreTr, hStepPost, hYTLt, hYTSh, hYTNN,
                  hEnvPreTr, stPreTr, hEvalConvBranch⟩ := hPreTrBranch
                cases hEmitTr : emitChunkedTransposeHW s!"{baseName}_yt" yTVid cout rc.hout 1 nvAfterConv with
                | mk nvAfterTr pairTr =>
                  cases pairTr with
                  | mk y4Vid trNodes =>
                    rw [hEmitTr] at hStepPost
                    cases hStepPost
                    obtain ⟨y4, hTrY, hY4Sh, hY4Data⟩ := evalTranspose_0132_hw1 hCout hHoutPos yT hYTSh
                    have hY4NN : ∀ idx, isF16NaN (y4.data idx) = false := fun idx => by
                      have hProdEq : shapeProd yT.shape = shapeProd y4.shape := by
                        rw [hYTSh, hY4Sh]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
                      have hiT : idx.val < shapeProd yT.shape := Nat.lt_of_lt_of_eq idx.isLt hProdEq.symm
                      rw [← hY4Data idx.val hiT idx.isLt]
                      exact hYTNN ⟨idx.val, hiT⟩
                    obtain ⟨envTrMid, hNvTrEq, hLeTr, hNoLutTr, hEvalTrNds, hFrLoTr, hFrHiTr⟩ :=
                      emitChunkedTransposeHW_sim hEmitTr hCout hHoutPos (by decide) hYTLt hEnvPreTr hYTSh hTrY
                    let envAfterTr := Env.set envTrMid y4Vid (liftFp16Tensor y4)
                    have hStTr : CoreMacroState nextVid mp envOnnx envCore nvAfterTr envAfterTr
                        (preTrNodes ++ trNodes) :=
                      stPreTr.appendNoLut (by omega) hNoLutTr hEvalTrNds
                        (fun v hv => by
                          simp only [envAfterTr, Env.set, beq_false_of_ne (by omega : v ≠ y4Vid)]
                          exact hFrLoTr v hv)
                        (fun v hv => by
                          simp only [envAfterTr, Env.set, beq_false_of_ne (by omega : v ≠ y4Vid)]
                          exact hFrHiTr v (by omega))
                    obtain ⟨yOnnx, _, hRshY, hYSh, hYNNImp⟩ :=
                      evalReshape_1D_unlift cout rc.hout hCout hHoutPos y4 hY4Sh
                    have hYNN : ∀ idx, isF16NaN (yOnnx.data idx) = false := hYNNImp hY4NN
                    have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
                      liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYSh]; rfl)
                    let outNode : IRNode CoreOp := {
                      name := baseName
                      op := .reshape #[1, cout, rc.hout]
                      inputs := #[y4Vid]
                      outputs := #[(nvAfterTr, { shape := #[1, cout, rc.hout], dtype := .fp16 })]
                    }
                    have hNdOut : evalNode onnxCoreQuantSem envAfterTr outNode =
                        some (Env.set envAfterTr nvAfterTr (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
                      rw [hLiftY]
                      exact evalSingleOutputNode_sem onnxCoreQuantSem envAfterTr outNode [liftFp16Tensor y4]
                        nvAfterTr _ yOnnx rfl
                        (by simp [outNode, envAfterTr, Env.set, lookupAll])
                        (by simp [outNode, onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRshY])
                        (by simpa using hYSh)
                    have hEvalExt : evalOnnxConv1DExtended attrs cin win cout cinW tvX tvW tvB? outName envOnnx =
                        .ok ((outName, yOnnx) :: envOnnx) := by
                      unfold evalOnnxConv1DExtended
                      have hRcO : resolveOnnxConv1DExtended attrs tvX.shape tvW.shape (tvB?.map TensorVal.shape) = .ok rc := by
                        rw [hTvXSh, hTvWSh, hBShEq]; exact hRc
                      simp only [hRcO, bind, Except.bind, pure, Except.pure, hRshX4, hTrX, hRcK]
                      have hRshW4' : evalReshape #[cout, cinW, k, 1] tvW = some w4 := hRshW4
                      rw [hRshW4']; dsimp only
                      by_cases h12 : (rc.stride == 1 || rc.stride == 2) = true
                      · simp only [h12, ↓reduceIte] at hEvalConvBranch ⊢
                        have hEqC : evalCoreConvVal k 1 rc.stride 1 #[rc.pl, 0, rc.pr, 0] rc.groups .none xT w4 tvB?
                            { shape := #[1, cout, rc.hout, 1], dtype := .fp16 } = some [yT] := by
                          rw [← hRcK]; exact hEvalConvBranch
                        rw [hEqC]; dsimp only
                        rw [hTrY]; dsimp only
                        rw [hRshY]
                      · have h12F : (rc.stride == 1 || rc.stride == 2) = false := Bool.eq_false_iff.mpr h12
                        simp only [h12F, Bool.false_eq_true, ↓reduceIte] at hEvalConvBranch ⊢
                        rcases hEvalConvBranch with ⟨hEvC, hEvS⟩
                        have hEqC : evalCoreConvVal k 1 1 1 #[rc.pl, 0, rc.pr, 0] rc.groups .none xT w4 tvB?
                            { shape := #[1, cout, rc.hfull, 1], dtype := .fp16 } = some [yConv] := by
                          rw [← hRcK]; exact hEvC
                        rw [hEqC]; dsimp only
                        rw [hEvS]; dsimp only
                        rw [hTrY]; dsimp only
                        rw [hRshY]
                    have hEvalConv1DNd : evalOnnxConv1D inits envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) := by
                      unfold evalOnnxConv1D
                      simp only [hArity, outName, hOutNe, hNotDupOnnx, Bool.false_eq_true, ↓reduceIte,
                        hOnnxX, hWSpec, Option.isNone_some, hOnnxW, bind, Except.bind, pure, Except.pure]
                      have hFastO : resolveOnnxConv1D attrs [1, cin, win] [cout, cinW, k] (tvB?.map TensorVal.shape) = .error fastErr := by
                        rw [hBShEq]; exact hFast
                      dsimp only [outName] at hEvalExt
                      rcases hBiasRel with ⟨hOptN, _, rfl⟩ | ⟨bn, bSpec, _, _, tvB, hOptS, hBSp, _, rfl, hOnnxB, _, _, _⟩ <;>
                      (first
                        | (dsimp only [optionalInputName] at hOptN; rw [hOptN]; dsimp only; simp only [hAttrs])
                        | (dsimp only [optionalInputName] at hOptS; rw [hOptS]; dsimp only
                           simp only [hBSp, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hOnnxB, hAttrs])) <;>
                      (split
                       · rename_i cin1 win1 cout1 cinW1 k1 hX1 hW1
                         have h1 : [1, cin, win] = [1, cin1, win1] := hTvXSh.symm.trans hX1
                         have h2 : [cout, cinW, k] = [cout1, cinW1, k1] := hTvWSh.symm.trans hW1
                         injection h1 with _ h1'; injection h1' with hCinE h1''; injection h1'' with hWinE _
                         injection h2 with hCoutE h2'; injection h2' with hCinWE h2''; injection h2'' with hKE _
                         subst hCinE; subst hWinE; subst hCoutE; subst hCinWE; subst hKE
                         simp only [hTvXSh, hTvWSh, hFastO, hExtCond, ↓reduceIte, hEvalExt]
                       · rename_i hNe
                         exact absurd hTvWSh (hNe cin win cout cinW k hTvXSh))
                    have hEvalNd := mkEvalNd yOnnx hEvalConv1DNd
                    have hFin := hStTr.finishSingleNoLut hRel (hYSh.trans hOutShEq.symm)
                      (by rw [hOutShEq, onnxShapeToDims?_of_logicalToDims? hOutD3]; rfl)
                      hNotDupOnnx hEvalNd outNode (fun _ h => by cases h) hNdOut (fun _ => hYNN)
                    simpa [List.append_assoc, outNode, baseName, outName] using hFin
              · have hExtF : ((9 <= k && k <= 16) || attrs.stride?.getD 1 >= 3) = false :=
                  Bool.eq_false_iff.mpr hExtCond
                simp only [hExtF, Bool.false_eq_true, ↓reduceIte] at hStep
                cases hStep
          · simp [hXSh3, hWSh3] at hStep
    · simp [hXSh3] at hStep

-- ============================================================================
-- 2. Quantized / Palettized 3D 1D-`Conv` (`lowerConvQuant1D_sim`)
-- ============================================================================

theorem lowerConvQuant1D_sim
    {opset : Int} {inits : List OnnxInitSpec} {int64Inits int64Inits' : OnnxInt64InitMap}
    {quantInits : OnnxQuantInitMap} {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nextVid' : Nat} {mp mp1 mp' : OnnxLowerMap}
    {deqMp deqMp' : OnnxDeqLowerMap}
    {acc coreNds coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {deqEnv : OnnxDeqWeightMap} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeqLower deqMp nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Conv")
    (hIsQuantW : (nd.inputs.size >= 2 && (lookupDeqLowerMap deqMp nd.inputs[1]!).isSome) = true)
    (hIs3D : ∃ wEntry, lookupDeqLowerMap deqMp nd.inputs[1]! = some wEntry ∧ wEntry.shape.length = 3)
    (hStep : lowerConvQuant inits nextVid mp deqMp nd = .ok (nv1, mp1, coreNds))
    (hTail : lowerOnnxNodes opset inits int64Inits quantInits nv1 mp1 deqMp rest
      (coreNds.reverse ++ acc) = .ok (nextVid', mp', int64Inits', deqMp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hDeqRel : DeqEnvRel nextVid deqMp deqEnv envCore)
    (hInit : InitEnvMatch inits envOnnx)
    (ih : ∀ int64Inits nextVid mp deqMp acc envOnnx deqEnv envCore,
      lowerOnnxNodes opset inits int64Inits quantInits nextVid mp deqMp rest acc =
        .ok (nextVid', mp', int64Inits', deqMp', coreNodes) →
      LowerEnvRel nextVid mp envOnnx envCore →
      DeqEnvRel nextVid deqMp deqEnv envCore →
      InitEnvMatch inits envOnnx →
      LowerNodesQuantSimResult opset inits int64Inits int64Inits' quantInits rest
        nextVid' mp mp' deqMp' acc coreNodes envOnnx deqEnv envCore) :
    LowerNodesQuantSimResult opset inits int64Inits int64Inits' quantInits (nd :: rest)
      nextVid' mp mp' deqMp' acc coreNodes envOnnx deqEnv envCore := by
  unfold lowerConvQuant at hStep
  obtain ⟨hArity, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨⟨⟩, hFresh, hStep⟩ := except_bind_ok hStep
  obtain ⟨hOutNe, hNotDupMp⟩ := checkOutFresh_ok hFresh
  obtain ⟨hNotDupDeqMp, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨⟨xVid, xShape⟩, hXAct, hStep⟩ := except_bind_ok hStep
  rcases hIs3D with ⟨wEntry, hWLu, hWLen3⟩
  simp only [hWLu] at hStep
  obtain ⟨hWLt, hWOnnx, coutE, cinE, khE, kwE, wDeq, hWShCase, hcoE, hciE, hkhE, hkwE,
    hQWV, hDeqVal, hCoreW, hUnliftW⟩ := hDeqRel.2 nd.inputs[1]! wEntry hWLu
  have hWSh3 : wEntry.shape = [coutE, cinE, 1] ∧ khE = 1 ∧ kwE = 1 := by
    rcases hWShCase with ⟨h4, _⟩ | h3 | ⟨h2, _, _⟩
    · rw [h4] at hWLen3; cases hWLen3
    · exact h3
    · rw [h2] at hWLen3; cases hWLen3
  rcases hWSh3 with ⟨hWSh, rfl, rfl⟩
  simp only [hWSh] at hStep
  rcases hXSh3 : xShape with _ | ⟨b0, _ | ⟨cin, _ | ⟨win, _ | _⟩⟩⟩
  · simp [hXSh3] at hStep
  · simp [hXSh3] at hStep
  · simp [hXSh3] at hStep
  · cases b0 with
    | zero => simp [hXSh3] at hStep
    | succ b0' =>
      cases b0' with
      | succ _ => simp [hXSh3] at hStep
      | zero =>
        simp only [hXSh3, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hStep
        obtain ⟨⟨bInfo?, bWords?⟩, hBRes, hStep⟩ := except_bind_ok hStep
        obtain ⟨attrs, hAttrs, hStep⟩ := except_bind_ok hStep
        obtain ⟨rc, hRc, hStep⟩ := except_bind_ok hStep
        obtain ⟨hGrpNe, hStep⟩ := except_ite_throw_ok hStep
        obtain ⟨hSxNe, hStep⟩ := except_ite_throw_ok hStep
        obtain ⟨hPadsNe, hStep⟩ := except_ite_throw_ok hStep
        obtain ⟨hBiasNeg, hStep⟩ := except_ite_throw_ok hStep
        cases hStep
        have hGrp1 : rc.groups = 1 := by simpa [bne_eq_false_iff_eq] using hGrpNe
        have hSx1 : rc.sx = 1 := by simpa [bne_eq_false_iff_eq] using hSxNe
        have hPads0 : rc.pads = #[0, 0, 0, 0] := by simpa [bne_eq_false_iff_eq] using hPadsNe
        have hBiasOk : neConvQuantBiasOk wEntry.qWeights coutE bWords? = true := by
          simpa [Bool.not_eq_false'] using hBiasNeg
        obtain ⟨hCin, hWin, _, _, _, _, _, hOutShEq, hWoutPos,
          hInD4, hOutD4, hOutD3, ⟨pt', pl', isDw, hGeom, _, hGrp1Imp⟩, hBiasShOk⟩ :=
          resolveOnnxConv1D_props hRc
        obtain ⟨hNotDw, hCinEq⟩ := hGrp1Imp hGrp1
        subst hNotDw; subst hCinEq
        rw [hGrp1, hSx1, hPads0] at hGeom
        have hLuX := lookupActivation_ok hXAct
        obtain ⟨_, tvX, hOnnxX, hCoreX, hShX, _⟩ := hRel.2.1 nd.inputs[0]! xVid xShape false hLuX
        simp only [Bool.false_eq_true, ↓reduceIte] at hCoreX
        have hLiftX : liftOnnxToCoreTensorVal tvX = tvX :=
          liftOnnxToCoreTensorVal_eq_self tvX (by rw [hShX, hXSh3]; rfl)
        rw [hLiftX] at hCoreX
        have hTvXSh : tvX.shape = [1, cinE, win] := hShX.trans hXSh3
        obtain ⟨tvB?, hBiasRel, hBMatch, hBiasCore⟩ :=
          resolveQuantBias_extract hBRes hRel hInit (fun _ bSh h => hBiasShOk bSh (by simp [h]))
        have hBShEq : tvB?.map TensorVal.shape = bInfo?.map Prod.snd := by
          rcases hBiasRel with ⟨_, rfl, rfl, _⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl, _, _, _, _, hSh, _⟩
          · rfl
          · simp [hSh]
        have hBiasLt : ∀ bVid bSh, bInfo? = some (bVid, bSh) → bVid < nextVid := by
          intro bVid bSh hB
          unfold resolveQuantBias at hBRes
          cases hBN : optionalInputName nd with
          | none => rw [hBN] at hBRes; cases hBRes; cases hB
          | some bn =>
            rw [hBN] at hBRes; dsimp only at hBRes
            cases hBSp : onnxFp16InitLookup inits bn with
            | none => simp [hBSp] at hBRes
            | some bSpec =>
              simp only [hBSp] at hBRes
              obtain ⟨⟨v', s'⟩, hBC, hBP⟩ := except_bind_ok hBRes
              cases hBP; cases hB
              exact (hRel.2.1 bn v' s' true (lookupConstTensor_ok hBC)).1
        let x4 := liftOnnxTensorVal1DTo4D cinE win tvX hTvXSh
        have hPair4 : convShapePairOk x4.shape [1, coutE, 1, rc.wout] 1 1 1 1 #[0, 0, 0, 0] 1 = true := rfl
        obtain ⟨y4, hEvalConv4, hY4Sh, hY4NN⟩ :=
          evalCoreConvQuantVal_exists_of_geom hInD4 hOutD4 hPair4 (by decide) hGeom
            ⟨hcoE, hciE, Nat.zero_lt_one, Nat.zero_lt_one⟩ hQWV hDeqVal hBMatch hBiasOk
        obtain ⟨yOnnx, hUnlY, hRshY, hYSh, hYNNImp⟩ :=
          evalReshape_1D_unlift coutE rc.wout hcoE hWoutPos y4 hY4Sh
        have hYNN : ∀ idx, isF16NaN (yOnnx.data idx) = false := hYNNImp hY4NN
        have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
          liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYSh]; rfl)
        let outName := nd.outputs[0]!
        let baseName := if nd.name.isEmpty then outName else nd.name
        have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
          rw [← hRel.1 outName]; exact hNotDupMp
        have hNotDupDeq : (onnxDeqWeightLookup deqEnv outName).isSome = false := by
          rw [← hDeqRel.1 outName]; exact hNotDupDeqMp
        have hDisjDeq := checkOutputsDisjointFromDeq_of_lower hDeqRel hDisjD
        have hInGe1 : nd.inputs.size >= 1 := by
          simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hArity
          rcases hArity.1 with h2 | h3 <;> omega
        have hIsQuantOnnx : (nd.inputs.size >= 2 && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome) = true := by
          rw [← hDeqRel.1]; exact hIsQuantW
        have hEvalConvQ1DNd : evalOnnxConvQuant1D inits envOnnx deqEnv nd = .ok ((outName, yOnnx) :: envOnnx) := by
          have hRcO : resolveOnnxConv1D attrs [1, cinE, win] [coutE, cinE, 1] (tvB?.map TensorVal.shape) = .ok rc := by
            rw [hBShEq]; exact hRc
          have hDeqVal' : deqEntryToCoreTensorVal coutE cinE 1 1
              { shape := [coutE, cinE, 1], qSpec := wEntry.qSpec, qWeights := wEntry.qWeights } = some wDeq := by
            rw [← hWSh]; exact hDeqVal
          unfold evalOnnxConvQuant1D
          simp only [hArity, outName, hOutNe, hNotDupOnnx, hNotDupDeq, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte, hOnnxX, hWOnnx, hWSh,
            bind, Except.bind, pure, Except.pure]
          split
          · rename_i cin1 win1 cout1 cinW1 k1 hX1 hW1
            have h1 : [1, cinE, win] = [1, cin1, win1] := hTvXSh.symm.trans hX1
            have h2 : [coutE, cinE, 1] = [cout1, cinW1, k1] := hW1
            injection h1 with _ h1'; injection h1' with hCinE h1''; injection h1'' with hWinE _
            injection h2 with hCoutE h2'; injection h2' with hCinWE h2''; injection h2'' with hKE _
            subst hCinE; subst hWinE; subst hCoutE; subst hCinWE; subst hKE
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            rcases hBiasRel with ⟨hBN, _, rfl, rfl⟩ | ⟨bn, bSpec, _, _, tvB, hBS, hBSp, _, rfl, rfl, hOnnxB, _, _, _, _⟩ <;>
            (first
              | (dsimp only [optionalInputName] at hBN; rw [hBN]; dsimp only)
              | (dsimp only [optionalInputName] at hBS; rw [hBS]; dsimp only
                 rw [hBSp]; dsimp only; rw [hOnnxB]; dsimp only)) <;>
            (simp only [hAttrs, hTvXSh, hRcO, hGrp1, hSx1, hPads0, hBiasOk, bne_self_eq_false,
               Bool.not_true, Bool.false_eq_true, ↓reduceIte, hDeqVal']
             have hEqC : evalCoreConvQuantVal 1 1 1 1 #[0, 0, 0, 0] 1 .none
                 (liftOnnxTensorVal1DTo4D cinE win tvX hX1) wDeq _
                 { shape := #[1, coutE, 1, rc.wout], dtype := .fp16 } =
                 some [liftFp16Tensor y4] := hEvalConv4
             rw [hEqC]; dsimp only
             simp only [unliftFp16Tensor_liftFp16Tensor, hUnlY])
          · rename_i hNe
            exact absurd rfl (hNe cinE win coutE cinE 1 hTvXSh)
        have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
            .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv) := by
          unfold evalOnnxNode
          simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ,
            hDisjDeq, hOp, hInGe1, hOnnxX, hTvXSh, List.length_cons, List.length_nil,
            beq_self_eq_true, hIsQuantOnnx, hEvalConvQ1DNd, pure, Except.pure]
        let x4Node : IRNode CoreOp := {
          name := s!"{baseName}_x4d"
          op := .reshape #[1, cinE, 1, win]
          inputs := #[xVid]
          outputs := #[(nextVid, { shape := #[1, cinE, 1, win], dtype := .fp16 })]
        }
        let convNode : IRNode CoreOp := {
          name := s!"{baseName}_conv"
          op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 bInfo?.isSome .none
          inputs := match bInfo? with
            | none => #[nextVid, wEntry.vid]
            | some (bVid, _) => #[nextVid, wEntry.vid, bVid]
          outputs := #[(nextVid + 1, { shape := #[1, coutE, 1, rc.wout], dtype := .fp16 })]
        }
        let outNode : IRNode CoreOp := {
          name := baseName
          op := .reshape #[1, coutE, rc.wout]
          inputs := #[nextVid + 1]
          outputs := #[(nextVid + 2, { shape := #[1, coutE, rc.wout], dtype := .fp16 })]
        }
        have hSt0 := CoreMacroState.init hRel
        have hNd1 : evalNode onnxCoreQuantSem envCore x4Node =
            some (Env.set envCore nextVid (liftFp16Tensor x4)) :=
          evalSingleOutputNode_sem onnxCoreQuantSem envCore x4Node [liftFp16Tensor tvX] nextVid _ x4 rfl
            (by simp [x4Node, lookupAll, hCoreX])
            (by simp [x4Node, x4, onnxCoreQuantSem, mkCoreSemantics,
                  evalReshape_liftFp16Tensor _ _ _ (evalReshape_1D_lift cinE win hCin hWin tvX hTvXSh)])
            rfl
        have hSt1 := hSt0.stepNoLut x4Node (liftFp16Tensor x4) (fun _ h => by cases h) hNd1
        let env1 := Env.set envCore nextVid (liftFp16Tensor x4)
        have hEnv1X4 : env1 nextVid = some (liftFp16Tensor x4) := by simp [env1, Env.set]
        have hEnv1W : env1 wEntry.vid = some wDeq := by
          simp [env1, Env.set, beq_false_of_ne (Nat.ne_of_lt hWLt), hCoreW]
        have hNd2 : evalNode onnxCoreQuantSem env1 convNode =
            some (Env.set env1 (nextVid + 1) (liftFp16Tensor y4)) := by
          rcases hBiasCore with ⟨rfl, rfl⟩ | ⟨bVid, bSh, tvB, rfl, rfl, hCoreB⟩
          · exact evalSingleOutputNode_sem onnxCoreQuantSem env1 convNode
              [liftFp16Tensor x4, wDeq] (nextVid + 1) _ y4 rfl
              (by simp [convNode, lookupAll, hEnv1X4, hEnv1W])
              (by simp [convNode, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
                    coreFp16QuantEvalCompute, unliftFp16Tensor_liftFp16Tensor, hUnliftW, hEvalConv4])
              (by simpa using hY4Sh)
          · have hBLt := hBiasLt bVid bSh rfl
            have hEnv1B : env1 bVid = some (liftFp16Tensor tvB) := by
              simp [env1, Env.set, beq_false_of_ne (Nat.ne_of_lt hBLt), hCoreB]
            exact evalSingleOutputNode_sem onnxCoreQuantSem env1 convNode
              [liftFp16Tensor x4, wDeq, liftFp16Tensor tvB] (nextVid + 1) _ y4 rfl
              (by simp [convNode, lookupAll, hEnv1X4, hEnv1W, hEnv1B])
              (by simp [convNode, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
                    coreFp16QuantEvalCompute, unliftFp16Tensor_liftFp16Tensor, hUnliftW, hEvalConv4])
              (by simpa using hY4Sh)
        have hSt2 := hSt1.stepNoLut convNode (liftFp16Tensor y4) (fun _ h => by cases h) hNd2
        let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor y4)
        have hEnv2Y4 : env2 (nextVid + 1) = some (liftFp16Tensor y4) := by simp [env2, Env.set]
        have hNd3 : evalNode onnxCoreQuantSem env2 outNode =
            some (Env.set env2 (nextVid + 2) (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
          rw [hLiftY]
          exact evalSingleOutputNode_sem onnxCoreQuantSem env2 outNode [liftFp16Tensor y4] (nextVid + 2) _ yOnnx rfl
            (by simp [outNode, lookupAll, hEnv2Y4])
            (by simp [outNode, onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRshY])
            (by simpa using hYSh)
        have hEvalOnnx3 : evalNodes onnxCoreQuantSem envCore [x4Node, convNode, outNode] =
            some (Env.set env2 (nextVid + 2) (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
          have hSeq := hSt2.hOnnx
          simp only [List.nil_append, List.cons_append] at hSeq
          have hApp : [x4Node, convNode, outNode] = [x4Node, convNode] ++ [outNode] := rfl
          rw [hApp, evalNodes_append, hSeq]
          dsimp only [env2, env1] at hNd3 ⊢
          simp only [evalNodes, Option.bind_some, hNd3]
        have hNoLut : ∀ n ∈ [x4Node, convNode, outNode], ∀ a, n.op ≠ .lut a := by
          intro n hn a hEq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
          rcases hn with rfl | rfl | rfl <;> cases hEq
        have hStepRes : LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid
            (nextVid + 3) mp ((outName, nextVid + 2, rc.outShape, false) :: mp)
            [x4Node, convNode, outNode] deqEnv envOnnx envCore :=
          lowerOnnxNodeResult_single
            (emitted := [x4Node, convNode, outNode]) (envMid := env2) (nvMid := nextVid + 2)
            hRel (by omega) hSt2.hFrameLow
            (fun v hv => (hSt2.hFrameHigh v hv).trans (hRel.2.2 v (by omega)).symm)
            (hYSh.trans hOutShEq.symm)
            (by rw [hOutShEq, onnxShapeToDims?_of_logicalToDims? hOutD3]; rfl)
            hNotDupOnnx hEvalNd hEvalOnnx3
            (fun _ => ⟨by rw [evalNodes_onnx_eq_core_of_no_lut _ _ hNoLut]; exact hEvalOnnx3, hYNN⟩)
        exact lowerNodesQuantSim_of_step hStepRes hDeqRel hInit
          (by cases bInfo? <;> exact hTail) ih
  · simp [hXSh3] at hStep

-- ============================================================================
-- 4. Multi-Output `Split` (`lowerSplit_sim`)
-- ============================================================================

private theorem checkSplitOutputsFresh_of_lower
    {int64Inits : OnnxInt64InitMap} {quantInits : OnnxQuantInitMap}
    {nextVid : Nat} {deqMp : OnnxDeqLowerMap} {deqEnv : OnnxDeqWeightMap}
    {mp : OnnxLowerMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    {seen outs : List String}
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hDeqRel : DeqEnvRel nextVid deqMp deqEnv envCore)
    (hFresh : checkSplitOutputsFreshLower int64Inits quantInits deqMp mp seen outs = .ok ()) :
    checkSplitOutputsFresh int64Inits quantInits deqEnv envOnnx seen outs = .ok () ∧
    outs.Nodup ∧
    (∀ nm ∈ outs, nm ∉ seen) ∧
    ∀ nm ∈ outs, (onnxValEnvLookup envOnnx nm).isSome = false := by
  induction outs generalizing seen with
  | nil =>
    exact ⟨rfl, List.nodup_nil, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | cons name rest ih =>
    unfold checkSplitOutputsFreshLower at hFresh
    unfold checkSplitOutputsFresh
    cases hEmpty : name.isEmpty with
    | true => simp [hEmpty] at hFresh
    | false =>
      simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at hFresh ⊢
      by_cases hDup : (seen.contains name || (lookupLowerMap mp name).isSome ||
          (onnxInt64EnvLookup int64Inits name).isSome ||
          (onnxQuantInitLookup quantInits name).isSome ||
          (lookupDeqLowerMap deqMp name).isSome) = true
      · simp only [hDup, ↓reduceIte] at hFresh; cases hFresh
      · have hNotDupF : (seen.contains name || (lookupLowerMap mp name).isSome ||
            (onnxInt64EnvLookup int64Inits name).isSome ||
            (onnxQuantInitLookup quantInits name).isSome ||
            (lookupDeqLowerMap deqMp name).isSome) = false := Bool.eq_false_iff.mpr hDup
        simp only [hNotDupF, Bool.false_eq_true, ↓reduceIte] at hFresh
        have hNotDupOnnx : (seen.contains name || (onnxValEnvLookup envOnnx name).isSome ||
            (onnxInt64EnvLookup int64Inits name).isSome ||
            (onnxQuantInitLookup quantInits name).isSome ||
            (onnxDeqWeightLookup deqEnv name).isSome) = false := by
          rw [← hRel.1 name, ← hDeqRel.1 name]; exact hNotDupF
        simp only [hNotDupOnnx, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.or_eq_false_iff] at hNotDupOnnx
        have hNotSeen : name ∉ seen := by
          intro hIn
          have hC : seen.contains name = true := List.contains_iff_mem.mpr hIn
          rw [hC] at hNotDupOnnx
          cases hNotDupOnnx.1.1.1.1
        have hNotEnv : (onnxValEnvLookup envOnnx name).isSome = false := hNotDupOnnx.1.1.1.2
        obtain ⟨hRest, hRestNodup, hRestNotSeen, hRestFresh⟩ := ih hFresh
        have hNameNotRest : name ∉ rest := fun hMem =>
          hRestNotSeen name hMem List.mem_cons_self
        refine ⟨hRest, List.nodup_cons.mpr ⟨hNameNotRest, hRestNodup⟩, fun nm hMem => ?_, fun nm hMem => ?_⟩
        · rcases List.mem_cons.mp hMem with rfl | hM
          · exact hNotSeen
          · exact fun hIn => hRestNotSeen nm hM (List.mem_cons_of_mem _ hIn)
        · rcases List.mem_cons.mp hMem with rfl | hM
          · exact hNotEnv
          · exact hRestFresh nm hM

private theorem lowerSplitOutputsAux_sim
    {inits : List OnnxInitSpec} {baseName : String} {inVid : ValueId} {inShape : List Nat}
    {ax : Nat} {tvX : TensorVal UInt16}
    {outNames : List String} {sizes : List Nat}
    {offset nextVid nvF : Nat} {mp mpF : OnnxLowerMap} {coreNds : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hInLt : inVid < nextVid)
    (hCoreX : envCore inVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal tvX)))
    (hTvXSh : tvX.shape = inShape)
    (hPos : inShape.all (· > 0) = true)
    (hNodup : outNames.Nodup)
    (hFreshAll : ∀ nm ∈ outNames, (onnxValEnvLookup envOnnx nm).isSome = false)
    (hStep : lowerSplitOutputsAux baseName inVid inShape ax offset nextVid mp outNames sizes =
      .ok (nvF, mpF, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    ∃ (envOnnxF : OnnxValEnv) (envCoreF : Env CoreQuantScalar),
      nextVid ≤ nvF ∧
      (∀ v, v < nextVid → envCoreF v = envCore v) ∧
      (InitEnvMatch inits envOnnx → InitEnvMatch inits envOnnxF) ∧
      evalOnnxSplitOutputsAux tvX ax offset envOnnx outNames sizes = .ok envOnnxF ∧
      evalNodes onnxCoreQuantSem envCore coreNds = some envCoreF ∧
      LowerEnvRel nvF mpF envOnnxF envCoreF ∧
      (AllNonNaN mp envOnnx →
        (∀ idx, isF16NaN (tvX.data idx) = false) →
        evalNodes coreFp16QuantSem envCore coreNds = some envCoreF ∧
        AllNonNaN mpF envOnnxF) := by
  induction outNames generalizing sizes offset nextVid mp coreNds envOnnx envCore with
  | nil =>
    cases sizes with
    | cons _ _ => unfold lowerSplitOutputsAux at hStep; cases hStep
    | nil =>
      unfold lowerSplitOutputsAux at hStep; cases hStep
      exact ⟨envOnnx, envCore, Nat.le_refl _, fun _ _ => rfl, id, rfl, rfl, hRel, fun hNN _ => ⟨rfl, hNN⟩⟩
  | cons outName restNames ih =>
    cases sizes with
    | nil => unfold lowerSplitOutputsAux at hStep; cases hStep
    | cons sz restSizes =>
      unfold lowerSplitOutputsAux at hStep
      obtain ⟨hValNeg, hS1⟩ := except_ite_throw_ok hStep
      have hVal : validSliceParams inShape ((Array.replicate inShape.length 0).set! ax offset)
          (inShape.toArray.set! ax (offset + sz)) (Array.replicate inShape.length 1) = true := by
        simpa only [Bool.not_eq_false'] using hValNeg
      obtain ⟨hOutDimsNone, hS2⟩ := except_ite_throw_ok hS1
      let beg := (Array.replicate inShape.length 0).set! ax offset
      let en := inShape.toArray.set! ax (offset + sz)
      let st := Array.replicate inShape.length 1
      let outShape := sliceShape inShape beg en st
      let outBase := s!"{baseName}_{outName}"
      have hOutDims : (onnxShapeToDims? outShape).isSome = true := by
        cases h : onnxShapeToDims? outShape with
        | none => rw [h] at hOutDimsNone; cases hOutDimsNone
        | some _ => rfl
      obtain ⟨yOnnx, hEvalSl, hYSh0, hYNN⟩ :=
        evalSlice_exists_of_valid (hTvXSh.symm ▸ hPos) (hTvXSh.symm ▸ hVal)
      have hYOutSh : yOnnx.shape = outShape := hYSh0.trans (by rw [hTvXSh])
      obtain ⟨hNotInRest, hRestNodup⟩ := List.nodup_cons.mp hNodup
      have hNotDup0 : (onnxValEnvLookup envOnnx outName).isSome = false :=
        hFreshAll outName List.mem_cons_self
      have hOneStep :
          ∃ (nv1 : Nat) (outVid : ValueId) (nds1 : List (IRNode CoreOp)) (envCore1 : Env CoreQuantScalar),
            (nv1, outVid, nds1) =
              (if inShape.length == 2 && inShape.getD 0 0 >= 2 then
                let beg3 := #[0, beg.getD 0 0, beg.getD 1 0]
                let en3 := #[1, en.getD 0 0, en.getD 1 0]
                let st3 := #[1, st.getD 0 0, st.getD 1 0]
                let o0 := outShape.getD 0 0
                let o1 := outShape.getD 1 0
                let slVid := nextVid
                let slNode : IRNode CoreOp := {
                  name := if o0 == 1 then s!"{outBase}_sl3" else outBase
                  op := .slice beg3 en3 st3
                  inputs := #[inVid]
                  outputs := #[(slVid, { shape := #[1, o0, o1], dtype := .fp16 })]
                }
                if o0 == 1 then
                  let (nv2, rVid, rshNds) := emitReshapeBridged outBase slVid [1, 1, o1] [1, o1] (nextVid + 1)
                  (nv2, rVid, slNode :: rshNds)
                else
                  (nextVid + 1, slVid, [slNode])
              else
                let slNode : IRNode CoreOp := {
                  name := outBase
                  op := .slice beg en st
                  inputs := #[inVid]
                  outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
                }
                (nextVid + 1, nextVid, [slNode])) ∧
            nextVid ≤ nv1 ∧
            (∀ v, v < nextVid → envCore1 v = envCore v) ∧
            evalNodes onnxCoreQuantSem envCore nds1 = some envCore1 ∧
            evalNodes coreFp16QuantSem envCore nds1 = some envCore1 ∧
            LowerEnvRel nv1 ((outName, outVid, outShape, false) :: mp) ((outName, yOnnx) :: envOnnx) envCore1 := by
        have hOutLen : outShape.length = inShape.length := by simp [outShape, sliceShape]
        by_cases hLift2D : (inShape.length == 2 && inShape.getD 0 0 >= 2) = true
        · simp only [hLift2D, ↓reduceIte]
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hLift2D
          obtain ⟨hLen2, hMGe2⟩ := hLift2D
          rcases hIn2 : inShape with _ | ⟨mIn, _ | ⟨kIn, _ | _⟩⟩ <;> simp [hIn2] at hLen2
          rw [hIn2] at hMGe2 hPos hTvXSh hVal
          simp only [List.getD_cons_zero] at hMGe2
          have hPos2 : 0 < mIn ∧ 0 < kIn := by simp at hPos; exact hPos
          obtain ⟨hY2Sh, hO0Pos, hO1Pos, y3, hEvalSl3, hY3Sh, hEq1, hNe1⟩ :=
            evalSlice_2d_lift hTvXSh hMGe2 hPos2.2 (hTvXSh.symm ▸ hVal) hEvalSl
          let o0 := outShape.getD 0 0
          let o1 := outShape.getD 1 0
          have hO0Eq : yOnnx.shape.getD 0 0 = o0 := by rw [hYOutSh]
          have hO1Eq : yOnnx.shape.getD 1 0 = o1 := by rw [hYOutSh]
          rw [hO0Eq] at hY2Sh hO0Pos hY3Sh hEq1 hNe1
          rw [hO1Eq] at hY2Sh hO1Pos hY3Sh hEq1
          let beg3 := #[0, beg.getD 0 0, beg.getD 1 0]
          let en3 := #[1, en.getD 0 0, en.getD 1 0]
          let st3 := #[1, st.getD 0 0, st.getD 1 0]
          by_cases hO01 : (o0 == 1) = true
          · simp only [o0, hO01, ↓reduceIte]
            cases hEmit : emitReshapeBridged outBase nextVid [1, 1, o1] [1, o1] (nextVid + 1) with
            | mk nvR pairR =>
              cases pairR with
              | mk outVidR rshNds =>
                have hO01' : o0 = 1 := beq_iff_eq.mp hO01
                have hRsh := hEq1 hO01'
                let slNode : IRNode CoreOp := {
                  name := s!"{outBase}_sl3"
                  op := .slice beg3 en3 st3
                  inputs := #[inVid]
                  outputs := #[(nextVid, { shape := #[1, o0, o1], dtype := .fp16 })]
                }
                let envMid1 := Env.set envCore nextVid (liftFp16Tensor y3)
                have hNd1 : evalNode onnxCoreQuantSem envCore slNode = some envMid1 :=
                  evalSingleOutputNode_sem onnxCoreQuantSem envCore slNode
                    [liftFp16Tensor (liftOnnxToCoreTensorVal tvX)] nextVid _ y3 rfl
                    (by simp [slNode, lookupAll, hCoreX])
                    (by simp only [slNode, onnxCoreQuantSem, mkCoreSemantics, beg3, en3, st3, beg, en, st, hIn2]
                        rw [hTvXSh] at hEvalSl3
                        exact congrArg (Option.map fun r => [r]) (evalSlice_liftFp16Tensor _ _ _ _ _ hEvalSl3))
                    (by simpa using hY3Sh)
                obtain ⟨envMid2, hNvEq, hLeOut, hNoLutRsh, hEvalRshNds, hFrLoRsh, hFrHiRsh⟩ :=
                  emitReshapeBridged_sim (envCore := envMid1) hEmit (by omega)
                    (by simp [envMid1, Env.set]) (hO01' ▸ hY3Sh) hRsh
                have hEvalStep : evalNodes onnxCoreQuantSem envCore (slNode :: rshNds) =
                    some (Env.set envMid2 outVidR (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
                  simp only [evalNodes, hNd1]; exact hEvalRshNds
                have hNoLutAll : ∀ x ∈ slNode :: rshNds, ∀ a, x.op ≠ .lut a := by
                  intro x hx a hOp
                  rcases List.mem_cons.mp hx with rfl | hx2
                  · cases hOp
                  · exact hNoLutRsh x hx2 a hOp
                have hRel1 : LowerEnvRel nvR ((outName, outVidR, outShape, false) :: mp)
                    ((outName, yOnnx) :: envOnnx)
                    (Env.set envMid2 outVidR (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
                  rw [hNvEq]
                  exact lowerEnvRel_step_mid (outName := outName) (yOnnx := yOnnx) false
                    hRel (by omega)
                    (fun v hv => by
                      rw [hFrLoRsh v (by omega)]
                      simp [envMid1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid)])
                    (fun v hv => by
                      rw [hFrHiRsh v hv]
                      simp [envMid1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid)])
                    hYOutSh (fun _ => hOutDims)
                refine ⟨nvR, outVidR, slNode :: rshNds,
                  Env.set envMid2 outVidR (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx)),
                  by simp [slNode, beg3, en3, st3, beg, en, st, outShape, o0, o1],
                  by omega, ?_, hEvalStep,
                  by rw [evalNodes_onnx_eq_core_of_no_lut _ _ hNoLutAll]; exact hEvalStep,
                  hRel1⟩
                intro v hv
                simp only [Env.set, beq_false_of_ne (by omega : v ≠ outVidR), Bool.false_eq_true, ↓reduceIte]
                rw [hFrLoRsh v (by omega)]
                simp [envMid1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid)]
          · have hO01F : (o0 == 1) = false := Bool.eq_false_iff.mpr hO01
            simp only [o0, hO01F, Bool.false_eq_true, ↓reduceIte]
            have hY3Eq : y3 = liftOnnxToCoreTensorVal yOnnx := hNe1 (beq_eq_false_iff_ne.mp hO01F)
            let slNode : IRNode CoreOp := {
              name := outBase
              op := .slice beg3 en3 st3
              inputs := #[inVid]
              outputs := #[(nextVid, { shape := #[1, o0, o1], dtype := .fp16 })]
            }
            have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore slNode
              [liftFp16Tensor (liftOnnxToCoreTensorVal tvX)] nextVid _ y3 rfl
              (by simp [slNode, lookupAll, hCoreX])
              (by simp only [slNode, onnxCoreQuantSem, mkCoreSemantics, beg3, en3, st3, beg, en, st, hIn2]
                  rw [hTvXSh] at hEvalSl3
                  exact congrArg (Option.map fun r => [r]) (evalSlice_liftFp16Tensor _ _ _ _ _ hEvalSl3))
              (by simpa using hY3Sh)
            have hEvalStep : evalNodes onnxCoreQuantSem envCore [slNode] =
                some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
              rw [← hY3Eq]; simp [evalNodes, hNd]
            have hRel1 := lowerEnvRel_step_mid (envMid := envCore) (outName := outName) (yOnnx := yOnnx) false
              hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl) hYOutSh (fun _ => hOutDims)
            refine ⟨nextVid + 1, nextVid, [slNode],
              Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx)),
              by simp [slNode, beg3, en3, st3, beg, en, st, outShape, o0, o1],
              Nat.le_succ _,
              fun v hv => by simp [Env.set, beq_false_of_ne (Nat.ne_of_lt hv)],
              hEvalStep,
              by rw [evalNodes_onnx_eq_core_of_no_lut _ _ (fun x hx a hEq => by
                    simp only [List.mem_singleton] at hx; subst hx; cases hEq)]
                 exact hEvalStep,
              hRel1⟩
        · have hLift2DF : (inShape.length == 2 && inShape.getD 0 0 >= 2) = false := Bool.eq_false_iff.mpr hLift2D
          simp only [hLift2DF, Bool.false_eq_true, ↓reduceIte]
          have hInOutNL : onnxShapeToCoreShape inShape = inShape ∧ onnxShapeToCoreShape outShape = outShape := by
            rcases inShape with _ | ⟨mIn, _ | ⟨kIn, _ | _⟩⟩
            · exact ⟨rfl, by rw [List.eq_nil_of_length_eq_zero hOutLen]; rfl⟩
            · rcases hO : outShape with _ | ⟨a, _ | _⟩
              · rw [hO] at hOutLen; cases hOutLen
              · exact ⟨rfl, rfl⟩
              · rw [hO] at hOutLen; cases hOutLen
            · simp only [List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and,
                List.getD_cons_zero, decide_eq_false_iff_not, Nat.not_le] at hLift2DF
              have hPos2 : 0 < mIn ∧ 0 < kIn := by simp at hPos; exact hPos
              have hM1 : mIn = 1 := by omega
              subst hM1
              have hOut1 : outShape = [1, sliceAxisDim (beg.getD 1 0) (en.getD 1 0) (st.getD 1 0)] := by
                have hVal' : validSliceParams [1, kIn] beg en st = true := hVal
                unfold validSliceParams at hVal'
                simp only [List.length_cons, List.length_nil, List.range, List.range.loop,
                  List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                  decide_eq_true_eq, beq_iff_eq, List.getD_cons_zero] at hVal'
                obtain ⟨_, ⟨⟨⟨hs0, hb0⟩, he0⟩, _⟩⟩ := hVal'
                have hb0z : beg.getD 0 0 = 0 := by omega
                have he01 : en.getD 0 0 = 1 := by omega
                have hDim0 : sliceAxisDim (beg.getD 0 0) (en.getD 0 0) (st.getD 0 0) = 1 := by
                  rw [hb0z, he01]; unfold sliceAxisDim
                  have hF : (st.getD 0 0 == 0 || decide (1 ≤ 0)) = false := by
                    rw [beq_false_of_ne (by omega)]; rfl
                  simp only [hF, Bool.false_eq_true, ↓reduceIte]
                  have : (1 - 0 + st.getD 0 0 - 1) / st.getD 0 0 = st.getD 0 0 / st.getD 0 0 := by
                    rw [show 1 - 0 + st.getD 0 0 - 1 = st.getD 0 0 by omega]
                  rw [this, Nat.div_self hs0]
                simp only [outShape, sliceShape, List.length_cons, List.length_nil,
                  List.range, List.range.loop, List.map_cons, List.map_nil, hDim0]
              exact ⟨by simp [onnxShapeToCoreShape], by simp [hOut1, onnxShapeToCoreShape]⟩
            · rcases hO : outShape with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
              · rw [hO] at hOutLen; cases hOutLen
              · rw [hO] at hOutLen; cases hOutLen
              · rw [hO] at hOutLen; cases hOutLen
              · exact ⟨rfl, rfl⟩
          have hLiftIn : liftOnnxToCoreTensorVal tvX = tvX :=
            liftOnnxToCoreTensorVal_eq_self tvX (by rw [hTvXSh, hInOutNL.1])
          have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
            liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYOutSh, hInOutNL.2])
          have hCoreX' : envCore inVid = some (liftFp16Tensor tvX) := by rwa [hLiftIn] at hCoreX
          let slNode : IRNode CoreOp := {
            name := outBase
            op := .slice beg en st
            inputs := #[inVid]
            outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
          }
          have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore slNode
            [liftFp16Tensor tvX] nextVid _ yOnnx rfl
            (by simp [slNode, lookupAll, hCoreX'])
            (by simp only [slNode, onnxCoreQuantSem, mkCoreSemantics, beg, en, st]
                rw [← hTvXSh]
                exact congrArg (Option.map fun r => [r]) (evalSlice_liftFp16Tensor _ _ _ _ _ hEvalSl))
            (by simpa using hYOutSh)
          have hEvalStep : evalNodes onnxCoreQuantSem envCore [slNode] =
              some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
            rw [hLiftY]; simp [evalNodes, hNd]
          have hRel1 := lowerEnvRel_step_mid (envMid := envCore) (outName := outName) (yOnnx := yOnnx) false
            hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl) hYOutSh (fun _ => hOutDims)
          refine ⟨nextVid + 1, nextVid, [slNode],
            Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx)),
            rfl, Nat.le_succ _,
            fun v hv => by simp [Env.set, beq_false_of_ne (Nat.ne_of_lt hv)],
            hEvalStep,
            by rw [evalNodes_onnx_eq_core_of_no_lut _ _ (fun x hx a hEq => by
                  simp only [List.mem_singleton] at hx; subst hx; cases hEq)]
               exact hEvalStep,
            hRel1⟩
      obtain ⟨nv1, outVid, nds1, envCore1, hTriEq, hLe1, hPres1, hEval1Onnx, hEval1Core, hRel1⟩ := hOneStep
      have hS2' :
          (let (nv1', outVid', nds1') := (nv1, outVid, nds1)
           do
             let (nvRest, mpRest, ndsRest) ←
               lowerSplitOutputsAux baseName inVid inShape ax (offset + sz) nv1'
                 ((outName, outVid', outShape, false) :: mp) restNames restSizes
             pure (nvRest, mpRest, nds1' ++ ndsRest)) = .ok (nvF, mpF, coreNds) := by
        rw [hTriEq]; exact hS2
      dsimp only at hS2'
      obtain ⟨⟨nvRest, mpRest, ndsRest⟩, hRestStep, hRestPure⟩ := except_bind_ok hS2'
      cases hRestPure
      have hRestFresh : ∀ nm ∈ restNames, (onnxValEnvLookup ((outName, yOnnx) :: envOnnx) nm).isSome = false := by
        intro nm hMem
        have hNe : (outName == nm) = false := beq_false_of_ne (fun hEq => hNotInRest (hEq ▸ hMem))
        unfold onnxValEnvLookup
        simp only [hNe, Bool.false_eq_true, ↓reduceIte]
        exact hFreshAll nm (List.mem_cons_of_mem _ hMem)
      obtain ⟨envOnnxF, envCoreF, hLeRest, hPresRest, hInitRest, hEvalRestOnnx, hEvalRestCoreOnnx, hRelF, hNNRest⟩ :=
        ih (Nat.lt_of_lt_of_le hInLt hLe1) ((hPres1 inVid hInLt).trans hCoreX)
          hRestNodup hRestFresh hRestStep hRel1
      refine ⟨envOnnxF, envCoreF, Nat.le_trans hLe1 hLeRest,
        fun v hv => (hPresRest v (Nat.lt_of_lt_of_le hv hLe1)).trans (hPres1 v hv),
        fun hInit => hInitRest (initEnvMatch_cons hInit hNotDup0), ?_, ?_, hRelF, ?_⟩
      · unfold evalOnnxSplitOutputsAux
        dsimp only
        rw [hEvalSl]
        have hOutDimsNoneY : (onnxShapeToDims? yOnnx.shape).isNone = false := by
          rw [hYOutSh]; exact hOutDimsNone
        simp only [hOutDimsNoneY, Bool.false_eq_true, ↓reduceIte]
        exact hEvalRestOnnx
      · rw [evalNodes_append, hEval1Onnx]; exact hEvalRestCoreOnnx
      · intro hNN hXNN
        have hAllNN1 : AllNonNaN ((outName, outVid, outShape, false) :: mp) ((outName, yOnnx) :: envOnnx) :=
          allNonNaN_step false hNN (fun _ => hYNN hXNN)
        obtain ⟨hCoreRest, hAllNNF⟩ := hNNRest hAllNN1 hXNN
        exact ⟨by rw [evalNodes_append, hEval1Core]; exact hCoreRest, hAllNNF⟩

theorem lowerSplit_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {int64Inits : OnnxInt64InitMap} {quantInits : OnnxQuantInitMap}
    {nd : OnnxNode} {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {deqMp : OnnxDeqLowerMap} {coreNds : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {deqEnv : OnnxDeqWeightMap} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeqLower deqMp nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Split")
    (hStep : lowerSplit opset int64Inits quantInits nextVid mp deqMp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hDeqRel : DeqEnvRel nextVid deqMp deqEnv envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
      deqEnv envOnnx envCore := by
  unfold lowerSplit at hStep
  obtain ⟨hOpset13, hStep⟩ := except_ite_prop_throw_ok hStep
  obtain ⟨hArityIn, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨hOutsNe, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨attrs, hAttrs, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨⟩, hFreshL, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨inVid, inShape⟩, hXAct, hStep⟩ := except_bind_ok hStep
  obtain ⟨hInDimsNone, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨hAxRange, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨hBatch4D, hStep⟩ := except_ite_throw_ok hStep
  have hSplitBranch :
      ∃ splitVals? : Option (Array Int),
        (((nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = false ∧ splitVals? = none) ∨
         ∃ splitSpec,
           (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = true ∧
           onnxInt64EnvLookup int64Inits nd.inputs[1]! = some splitSpec ∧
           (splitSpec.shape.length != 1) = false ∧
           splitVals? = some splitSpec.values) ∧
        (do
          let dim := inShape.getD (if attrs.axis < 0 then attrs.axis + (inShape.length : Int) else attrs.axis).toNat 0
          let sizes ← resolveOnnxSplitSizes opset dim nd.outputs.size attrs.numOutputs? splitVals?
          let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
          lowerSplitOutputsAux baseName inVid inShape
            (if attrs.axis < 0 then attrs.axis + (inShape.length : Int) else attrs.axis).toNat 0 nextVid mp
            nd.outputs.toList sizes) = .ok (nv1, mp1, coreNds) := by
    by_cases hHasSplit : (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = true
    · simp only [hHasSplit, ↓reduceIte] at hStep
      cases hSp : onnxInt64EnvLookup int64Inits nd.inputs[1]! with
      | none =>
        simp only [hSp, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hStep
        cases hStep
      | some splitSpec =>
        simp only [hSp] at hStep
        obtain ⟨h1D, hStep⟩ := except_ite_throw_ok hStep
        exact ⟨some splitSpec.values, Or.inr ⟨splitSpec, hHasSplit, rfl, h1D, rfl⟩,
          by simpa [bind, Except.bind, pure, Except.pure] using hStep⟩
    · have hHasSplitF : (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = false :=
        Bool.eq_false_iff.mpr hHasSplit
      simp only [hHasSplitF, Bool.false_eq_true, ↓reduceIte] at hStep
      exact ⟨none, Or.inl ⟨hHasSplitF, rfl⟩,
        by simpa [bind, Except.bind, pure, Except.pure] using hStep⟩
  obtain ⟨splitVals?, hSplitCases, hStep⟩ := hSplitBranch
  obtain ⟨sizes, hSizes, hStep⟩ := except_bind_ok hStep
  have hLuX := lookupActivation_ok hXAct
  obtain ⟨hInLt, tvX, hOnnxX, hCoreX, hTvXSh, _⟩ := hRel.2.1 nd.inputs[0]! inVid inShape false hLuX
  simp only [Bool.false_eq_true, ↓reduceIte] at hCoreX
  obtain ⟨dIn, hDIn⟩ : ∃ d, onnxShapeToDims? inShape = some d := by
    cases h : onnxShapeToDims? inShape with
    | none => rw [h] at hInDimsNone; cases hInDimsNone
    | some d => exact ⟨d, rfl⟩
  have hPos : inShape.all (· > 0) = true := onnxShapeToDims?_all_pos hDIn
  obtain ⟨hFreshOnnx, hNodup, _, hFreshAll⟩ := checkSplitOutputsFresh_of_lower hRel hDeqRel hFreshL
  obtain ⟨envOnnxF, envCoreF, hLeF, hPresF, hInitF, hEvalOuts, hEvalCoreOnnx, hRelF, hNNF⟩ :=
    lowerSplitOutputsAux_sim (inits := inits) hInLt hCoreX hTvXSh hPos hNodup hFreshAll hStep hRel
  have hDisjDeq := checkOutputsDisjointFromDeq_of_lower hDeqRel hDisjD
  have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok (envOnnxF, int64Inits, deqEnv) := by
    unfold evalOnnxNode
    simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ,
      hDisjDeq, hOp]
    unfold evalOnnxSplit
    simp only [hOpset13, hArityIn, hOutsNe, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
      hAttrs, hFreshOnnx, hOnnxX, hTvXSh, hInDimsNone, hAxRange, hBatch4D]
    rcases hSplitCases with ⟨hF, rfl⟩ | ⟨splitSpec, hT, hSp, h1D, rfl⟩
    · simp only [hF, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, hSizes, hEvalOuts]
    · simp only [hT, ↓reduceIte, hSp, h1D, Bool.false_eq_true, pure, Except.pure, hSizes, hEvalOuts]
  exact ⟨envOnnxF, envCoreF, hLeF, hPresF, hInitF, hEvalNd, hEvalCoreOnnx, hRelF,
    fun hNN => hNNF hNN (allNonNaN_val hNN hLuX hOnnxX)⟩

-- ============================================================================
-- 5. `Unsqueeze` (`lowerUnsqueeze_sim`) & `Squeeze` (`lowerSqueeze_sim`)
-- ============================================================================

private theorem insertSortedNat_mem (x a : Nat) (xs : List Nat) :
    a ∈ insertSortedNat x xs ↔ a = x ∨ a ∈ xs := by
  induction xs with
  | nil => simp [insertSortedNat]
  | cons y ys ih =>
    unfold insertSortedNat
    split
    · simp
    · simp only [List.mem_cons, ih]
      exact ⟨fun h => by rcases h with rfl | rfl | h <;> simp [*],
             fun h => by rcases h with rfl | rfl | h <;> simp [*]⟩

private theorem insertSortedNat_length (x : Nat) (xs : List Nat) :
    (insertSortedNat x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    unfold insertSortedNat
    split
    · rfl
    · simp [ih]

private theorem insertSortedNat_nodup {x : Nat} {xs : List Nat}
    (hx : x ∉ xs) (hNd : xs.Nodup) : (insertSortedNat x xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | cons y ys ih =>
    obtain ⟨hyNot, hYsNd⟩ := List.nodup_cons.mp hNd
    have hxNeY : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
    have hxNotYs : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
    unfold insertSortedNat
    split
    · exact List.nodup_cons.mpr ⟨hx, hNd⟩
    · refine List.nodup_cons.mpr ⟨fun hIn => ?_, ih hxNotYs hYsNd⟩
      rcases (insertSortedNat_mem x y ys).mp hIn with hEq | hInYs
      · exact hxNeY hEq.symm
      · exact hyNot hInYs

private theorem normalizeSortUniqueAxesAux_props {opName : String} {rank : Nat}
    {seen res : List Nat} {raw : List Int}
    (hSeenNd : seen.Nodup)
    (hSeenLt : ∀ a ∈ seen, a < rank)
    (hOk : normalizeSortUniqueAxesAux opName rank seen raw = .ok res) :
    res.Nodup ∧ (∀ a ∈ res, a < rank) ∧ res.length = seen.length + raw.length := by
  induction raw generalizing seen with
  | nil =>
    unfold normalizeSortUniqueAxesAux at hOk
    cases hOk
    exact ⟨hSeenNd, hSeenLt, by simp⟩
  | cons aRaw rest ih =>
    unfold normalizeSortUniqueAxesAux at hOk
    dsimp only at hOk
    by_cases hBad : ((if aRaw < 0 then aRaw + (rank : Int) else aRaw) < 0 ||
        (if aRaw < 0 then aRaw + (rank : Int) else aRaw) >= (rank : Int)) = true
    · simp [hBad] at hOk
    · have hBadF : (decide ((if aRaw < 0 then aRaw + (rank : Int) else aRaw) < 0) ||
          decide ((if aRaw < 0 then aRaw + (rank : Int) else aRaw) ≥ (rank : Int))) = false :=
        Bool.eq_false_iff.mpr hBad
      simp only [hBadF, Bool.false_eq_true, ↓reduceIte] at hOk
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hBadF
      by_cases hDup : seen.contains (if aRaw < 0 then aRaw + (rank : Int) else aRaw).toNat = true
      · simp only [hDup, ↓reduceIte] at hOk; cases hOk
      · have hDupF : seen.contains (if aRaw < 0 then aRaw + (rank : Int) else aRaw).toNat = false :=
          Bool.eq_false_iff.mpr hDup
        simp only [hDupF, Bool.false_eq_true, ↓reduceIte] at hOk
        have hNotMem : (if aRaw < 0 then aRaw + ↑rank else aRaw).toNat ∉ seen := fun hIn =>
          hDup (List.contains_iff_mem.mpr hIn)
        have hAxLt : (if aRaw < 0 then aRaw + ↑rank else aRaw).toNat < rank := by omega
        have hInsNd := insertSortedNat_nodup hNotMem hSeenNd
        have hInsLt : ∀ a ∈ insertSortedNat (if aRaw < 0 then aRaw + ↑rank else aRaw).toNat seen, a < rank := by
          intro a ha
          rcases (insertSortedNat_mem _ _ _).mp ha with rfl | hM
          · exact hAxLt
          · exact hSeenLt a hM
        obtain ⟨hNd, hLt, hLen⟩ := ih hInsNd hInsLt hOk
        refine ⟨hNd, hLt, ?_⟩
        rw [hLen, insertSortedNat_length]
        simp; omega

private theorem filter_range_step_mem {idx rem : Nat} {axes : List Nat}
    (hNd : axes.Nodup) (hMem : idx ∈ axes) :
    (axes.filter (fun a => decide (idx ≤ a) && decide (a < idx + (rem + 1)))).length =
      (axes.filter (fun a => decide (idx + 1 ≤ a) && decide (a < idx + 1 + rem))).length + 1 := by
  induction axes with
  | nil => cases hMem
  | cons hd tl ih =>
    obtain ⟨hHdNot, hTlNd⟩ := List.nodup_cons.mp hNd
    rcases List.mem_cons.mp hMem with rfl | hInTl
    · have hEqTail : tl.filter (fun a => decide (idx ≤ a) && decide (a < idx + (rem + 1))) =
          tl.filter (fun a => decide (idx + 1 ≤ a) && decide (a < idx + 1 + rem)) := by
        apply List.filter_congr
        intro a ha
        have hNe : a ≠ idx := fun h => hHdNot (h ▸ ha)
        by_cases h1 : idx + 1 ≤ a <;> by_cases h2 : a < idx + 1 + rem <;> simp [h1, h2] <;> omega
      have hT : (decide (idx ≤ idx) && decide (idx < idx + (rem + 1))) = true := by
        simp
      have hF : (decide (idx + 1 ≤ idx) && decide (idx < idx + 1 + rem)) = false := by
        have hN : ¬(idx + 1 ≤ idx) := by omega
        simp [hN]
      simp only [List.filter_cons, hT, hF, ↓reduceIte, Bool.false_eq_true, List.length_cons, hEqTail]
    · have hNe : hd ≠ idx := fun h => hHdNot (h ▸ hInTl)
      have hSame : (decide (idx ≤ hd) && decide (hd < idx + (rem + 1))) =
          (decide (idx + 1 ≤ hd) && decide (hd < idx + 1 + rem)) := by
        by_cases h1 : idx + 1 ≤ hd <;> by_cases h2 : hd < idx + 1 + rem <;> simp [h1, h2] <;> omega
      simp only [List.filter_cons, hSame]
      split
      · simp only [List.length_cons, ih hTlNd hInTl]
      · exact ih hTlNd hInTl

private theorem filter_nodup_range_le (l : List Nat) (lo n : Nat) (hNd : l.Nodup) :
    (l.filter (fun a => decide (lo ≤ a) && decide (a < lo + n))).length ≤ n := by
  induction n generalizing lo with
  | zero =>
    have hEmpty : l.filter (fun a => decide (lo ≤ a) && decide (a < lo + 0)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro a _; simp
    rw [hEmpty]; exact Nat.zero_le 0
  | succ n' ihn =>
    by_cases hLo : lo ∈ l
    · rw [filter_range_step_mem (rem := n') hNd hLo]
      exact Nat.succ_le_succ (ihn (lo + 1))
    · have hEq : l.filter (fun a => decide (lo ≤ a) && decide (a < lo + (n' + 1))) =
          l.filter (fun a => decide (lo + 1 ≤ a) && decide (a < lo + 1 + n')) := by
        apply List.filter_congr
        intro a ha
        have hNe : a ≠ lo := fun h => hLo (h ▸ ha)
        by_cases h1 : lo + 1 ≤ a <;> by_cases h2 : a < lo + 1 + n' <;> simp [h1, h2] <;> omega
      rw [hEq]
      exact Nat.le_trans (ihn (lo + 1)) (Nat.le_succ _)

private theorem shapeProd_insertUnitAxesAux (idx : Nat) (axes : List Nat) (rem : Nat)
    (inDims : List Nat) (hNd : axes.Nodup)
    (hCnt : (axes.filter (fun a => decide (idx ≤ a) && decide (a < idx + rem))).length + inDims.length = rem) :
    shapeProd (insertUnitAxesAux idx axes rem inDims) = shapeProd inDims := by
  induction rem generalizing idx inDims with
  | zero =>
    have hNil : inDims = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hNil; rfl
  | succ rem ih =>
    unfold insertUnitAxesAux
    by_cases hCont : axes.contains idx = true
    · simp only [hCont, ↓reduceIte]
      have hMem : idx ∈ axes := List.contains_iff_mem.mp hCont
      have hStep := filter_range_step_mem (rem := rem) hNd hMem
      have hCnt' : (axes.filter (fun a => decide (idx + 1 ≤ a) && decide (a < idx + 1 + rem))).length +
          inDims.length = rem := by omega
      simp only [shapeProd, Nat.one_mul]
      exact ih (idx + 1) inDims hCnt'
    · have hContF : axes.contains idx = false := Bool.eq_false_iff.mpr hCont
      simp only [hContF, Bool.false_eq_true, ↓reduceIte]
      have hNotMem : idx ∉ axes := fun h => hCont (List.contains_iff_mem.mpr h)
      have hFiltEq : axes.filter (fun a => decide (idx ≤ a) && decide (a < idx + (rem + 1))) =
          axes.filter (fun a => decide (idx + 1 ≤ a) && decide (a < idx + 1 + rem)) := by
        apply List.filter_congr
        intro a ha
        have hNe : a ≠ idx := fun h => hNotMem (h ▸ ha)
        by_cases h1 : idx + 1 ≤ a <;> by_cases h2 : a < idx + 1 + rem <;> simp [h1, h2] <;> omega
      rw [hFiltEq] at hCnt
      have hLenLe := filter_nodup_range_le axes (idx + 1) rem hNd
      cases inDims with
      | nil => simp at hCnt; omega
      | cons d ds =>
        simp only [List.length_cons] at hCnt
        simp only [shapeProd]
        rw [ih (idx + 1) ds (by omega)]

private theorem shapeProd_dropAxesFromShapeAux_units (idx : Nat) (axes sh : List Nat)
    (hUnits : ∀ a ∈ axes, idx ≤ a → sh.getD (a - idx) 0 = 1) :
    shapeProd (dropAxesFromShapeAux idx axes sh) = shapeProd sh := by
  induction sh generalizing idx with
  | nil => rfl
  | cons d ds ih =>
    unfold dropAxesFromShapeAux
    have hNext : ∀ a ∈ axes, idx + 1 ≤ a → ds.getD (a - (idx + 1)) 0 = 1 := by
      intro a ha hLe
      have hCur := hUnits a ha (by omega)
      have hSub : a - idx = (a - (idx + 1)) + 1 := by omega
      rw [hSub] at hCur
      exact hCur
    by_cases hCont : axes.contains idx = true
    · simp only [hCont, ↓reduceIte]
      have hD1 : d = 1 := by
        have hCur := hUnits idx (List.contains_iff_mem.mp hCont) (Nat.le_refl _)
        simpa using hCur
      rw [ih (idx + 1) hNext, hD1]; simp [shapeProd]
    · have hContF : axes.contains idx = false := Bool.eq_false_iff.mpr hCont
      simp only [hContF, Bool.false_eq_true, ↓reduceIte, shapeProd]
      rw [ih (idx + 1) hNext]

private theorem shapeProd_filter_ne_one (sh : List Nat) :
    shapeProd (sh.filter (· != 1)) = shapeProd sh := by
  induction sh with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.filter_cons]
    by_cases h1 : (d != 1) = true
    · simp only [h1, ↓reduceIte, shapeProd, ih]
    · have h1F : (d != 1) = false := Bool.eq_false_iff.mpr h1
      have hEq1 : d = 1 := by simpa [bne_eq_false_iff_eq] using h1F
      rw [h1F]; simp only [Bool.false_eq_true, ↓reduceIte, ih, hEq1, shapeProd, Nat.one_mul]

private theorem evalReshape_of_shapeProd
    {x : TensorVal UInt16} {outShape : List Nat}
    (hOutPos : outShape.all (· > 0) = true)
    (hProd : shapeProd outShape = shapeProd x.shape) :
    ∃ y : TensorVal UInt16,
      evalReshape outShape.toArray x = some y ∧
      y.shape = outShape ∧
      evalReshape (onnxShapeToCoreShape outShape).toArray (liftOnnxToCoreTensorVal x) =
        some (liftOnnxToCoreTensorVal y) ∧
      ((∀ idx, isF16NaN (x.data idx) = false) → ∀ idx, isF16NaN (y.data idx) = false) := by
  let y : TensorVal UInt16 := {
    shape := outShape
    data := fun idx => x.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProd⟩
  }
  have hEval : evalReshape outShape.toArray x = some y := by
    unfold evalReshape
    have hProdA : shapeProd outShape.toArray.toList = shapeProd x.shape := by simpa using hProd
    simp only [dite_eq_left hProdA, array_all_pos_of_list hOutPos, ↓reduceIte]
    rfl
  have hCorePos : (onnxShapeToCoreShape outShape).all (· > 0) = true :=
    onnxShapeToCoreShape_all_pos hOutPos
  have hCoreProd : shapeProd (onnxShapeToCoreShape outShape).toArray.toList =
      shapeProd (liftOnnxToCoreTensorVal x).shape := by
    simp only [liftOnnxToCoreTensorVal_shape, shapeProd_onnxShapeToCoreShape, hProd]
  have hEvalCore : evalReshape (onnxShapeToCoreShape outShape).toArray (liftOnnxToCoreTensorVal x) =
      some (liftOnnxToCoreTensorVal y) := by
    unfold evalReshape
    simp only [dite_eq_left hCoreProd, array_all_pos_of_list hCorePos, ↓reduceIte]
    rfl
  exact ⟨y, hEval, rfl, hEvalCore, fun hNN idx => hNN _⟩

private theorem resolveOnnxUnsqueezeShape_props {inShape outShape : List Nat} {axesVals : Array Int}
    (h : resolveOnnxUnsqueezeShape inShape axesVals = .ok outShape) :
    (onnxShapeToDims? outShape).isSome = true ∧
    outShape.all (· > 0) = true ∧
    shapeProd outShape = shapeProd inShape := by
  unfold resolveOnnxUnsqueezeShape at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨_, h2⟩ := except_ite_throw_ok h1
  obtain ⟨_, h3⟩ := except_ite_throw_ok h2
  obtain ⟨sortedAxes, hSort, h4⟩ := except_bind_ok h3
  obtain ⟨hOutDimsNone, hPure⟩ := except_ite_throw_ok h4
  cases hPure
  obtain ⟨dOut, hDOut⟩ : ∃ d, onnxShapeToDims? (insertUnitAxesAux 0 sortedAxes (inShape.length + axesVals.size) inShape) = some d := by
    cases hD : onnxShapeToDims? (insertUnitAxesAux 0 sortedAxes (inShape.length + axesVals.size) inShape) with
    | none => rw [hD] at hOutDimsNone; cases hOutDimsNone
    | some d => exact ⟨d, rfl⟩
  obtain ⟨hNd, hLt, hLen⟩ :=
    normalizeSortUniqueAxesAux_props List.nodup_nil (fun _ h => by cases h) hSort
  have hFiltAll : sortedAxes.filter (fun a => decide (0 ≤ a) && decide (a < 0 + (inShape.length + axesVals.size))) = sortedAxes := by
    rw [List.filter_eq_self]
    intro a ha
    have := hLt a ha
    simp; omega
  have hProd : shapeProd (insertUnitAxesAux 0 sortedAxes (inShape.length + axesVals.size) inShape) = shapeProd inShape := by
    apply shapeProd_insertUnitAxesAux 0 sortedAxes (inShape.length + axesVals.size) inShape hNd
    rw [hFiltAll, hLen]
    simp; omega
  exact ⟨by rw [hDOut]; rfl, onnxShapeToDims?_all_pos hDOut, hProd⟩

private theorem resolveOnnxSqueezeShape_props {inShape outShape : List Nat}
    {axesVals? : Option (Array Int)}
    (h : resolveOnnxSqueezeShape inShape axesVals? = .ok outShape) :
    (onnxShapeToDims? outShape).isSome = true ∧
    outShape.all (· > 0) = true ∧
    shapeProd outShape = shapeProd inShape := by
  unfold resolveOnnxSqueezeShape at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  have hFinish : ∀ cand : List Nat,
      (do
        if cand.length < 2 || cand.length > 4 then
          throw s!"Squeeze: output rank {cand.length} out of supported range [2, 4] for shape {cand}"
        if (onnxShapeToDims? cand).isNone then
          throw s!"Squeeze: unsupported output shape {cand}"
        pure cand) = Except.ok outShape →
      cand = outShape ∧ (onnxShapeToDims? outShape).isSome = true ∧ outShape.all (· > 0) = true := by
    intro cand hc
    obtain ⟨_, hc⟩ := except_ite_throw_ok hc
    obtain ⟨hNone, hP⟩ := except_ite_throw_ok hc
    cases hP
    obtain ⟨dOut, hDOut⟩ : ∃ d, onnxShapeToDims? outShape = some d := by
      cases hD : onnxShapeToDims? outShape with
      | none => rw [hD] at hNone; cases hNone
      | some d => exact ⟨d, rfl⟩
    exact ⟨rfl, by rw [hDOut]; rfl, onnxShapeToDims?_all_pos hDOut⟩
  cases axesVals? with
  | none =>
    dsimp only at h1
    obtain ⟨rfl, hDims, hPos⟩ := hFinish (inShape.filter (· != 1)) (by simpa [bind, Except.bind, pure, Except.pure] using h1)
    exact ⟨hDims, hPos, shapeProd_filter_ne_one inShape⟩
  | some axesVals =>
    dsimp only at h1
    obtain ⟨_, h2⟩ := except_ite_throw_ok h1
    obtain ⟨sortedAxes, hSort, h3⟩ := except_bind_ok h2
    obtain ⟨hAll1Neg, h4⟩ := except_ite_throw_ok h3
    obtain ⟨rfl, hDims, hPos⟩ := hFinish (dropAxesFromShapeAux 0 sortedAxes inShape)
      (by simpa [bind, Except.bind, pure, Except.pure] using h4)
    have hAll1 : sortedAxes.all (fun a => inShape.getD a 0 == 1) = true := by
      simpa only [Bool.not_eq_false'] using hAll1Neg
    have hUnits : ∀ a ∈ sortedAxes, 0 ≤ a → inShape.getD (a - 0) 0 = 1 := by
      intro a ha _
      simpa [Nat.sub_zero] using List.all_eq_true.mp hAll1 a ha
    exact ⟨hDims, hPos, shapeProd_dropAxesFromShapeAux_units 0 sortedAxes inShape hUnits⟩

/-- Shared `emitReshapeBridged` + `lowerOnnxNodeResult_single` tail for single-input shape-only
    ops (`Unsqueeze`, `Squeeze`). -/
private theorem lowerReshapeBridged_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {opName : String} {nd : OnnxNode} {inVid : ValueId} {inShape outShape : List Nat}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap} {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hInAct : lookupActivation opName mp nd.inputs[0]! = .ok (inVid, inShape))
    (hNotDupMp : (lookupLowerMap mp nd.outputs[0]!).isSome = false)
    (hOutProps : (onnxShapeToDims? outShape).isSome = true ∧
      outShape.all (· > 0) = true ∧ shapeProd outShape = shapeProd inShape)
    (hTail :
      (let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
       let coreInSh := onnxShapeToCoreShape inShape
       let coreOutSh := onnxShapeToCoreShape outShape
       let (nvR, outVidR, ndsR) := emitReshapeBridged baseName inVid coreInSh coreOutSh nextVid
       pure (nvR, (nd.outputs[0]!, outVidR, outShape, false) :: mp, ndsR) :
         Except String (Nat × OnnxLowerMap × List (IRNode CoreOp))) = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hEvalNode : ∀ (tvIn yOnnx : TensorVal UInt16),
      onnxValEnvLookup envOnnx nd.inputs[0]! = some tvIn →
      tvIn.shape = inShape →
      evalReshape outShape.toArray tvIn = some yOnnx →
      (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false →
      evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
        .ok (((nd.outputs[0]!, yOnnx) :: envOnnx), int64Inits, deqEnv)) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
      deqEnv envOnnx envCore := by
  let outName := nd.outputs[0]!
  let baseName := if nd.name.isEmpty then outName else nd.name
  let coreInSh := onnxShapeToCoreShape inShape
  let coreOutSh := onnxShapeToCoreShape outShape
  cases hEmit : emitReshapeBridged baseName inVid coreInSh coreOutSh nextVid with
  | mk nvR pairR =>
    cases pairR with
    | mk outVidR ndsR =>
      dsimp only at hTail
      rw [show (if nd.name.isEmpty then nd.outputs[0]! else nd.name) = baseName from rfl,
          show onnxShapeToCoreShape inShape = coreInSh from rfl,
          show onnxShapeToCoreShape outShape = coreOutSh from rfl, hEmit] at hTail
      dsimp only at hTail
      cases hTail
      have hLu := lookupActivation_ok hInAct
      obtain ⟨hInLt, tvIn, hOnnxIn, hCoreIn, hTvSh, _⟩ := hRel.2.1 nd.inputs[0]! inVid inShape false hLu
      simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
      obtain ⟨hOutDims, hOutPos, hProdIn⟩ := hOutProps
      obtain ⟨yOnnx, hEvalRsh, hYSh, hEvalRshCore, hYNN⟩ :=
        evalReshape_of_shapeProd hOutPos (hProdIn.trans (congrArg shapeProd hTvSh.symm))
      have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
        rw [← hRel.1 outName]; exact hNotDupMp
      have hEvalOnnxNd := hEvalNode tvIn yOnnx hOnnxIn hTvSh hEvalRsh hNotDupOnnx
      have hCoreInSh : (liftOnnxToCoreTensorVal tvIn).shape = coreInSh := by
        rw [liftOnnxToCoreTensorVal_shape, hTvSh]
      obtain ⟨envMid, hNvEq, hLeOut, hNoLut, hEvalOnnxStep, hFrLo, hFrHi⟩ :=
        emitReshapeBridged_sim hEmit hInLt hCoreIn hCoreInSh hEvalRshCore
      rw [hNvEq]
      exact lowerOnnxNodeResult_single (emitted := coreNds) (envMid := envMid) (nvMid := outVidR)
        hRel hLeOut hFrLo hFrHi hYSh hOutDims hNotDupOnnx hEvalOnnxNd hEvalOnnxStep
        (fun hNN =>
          ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore coreNds hNoLut]; exact hEvalOnnxStep,
           hYNN (allNonNaN_val hNN hLu hOnnxIn)⟩)

theorem lowerUnsqueeze_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode} {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {deqMp : OnnxDeqLowerMap} {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeqLower deqMp nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Unsqueeze")
    (hStep : lowerUnsqueeze opset int64Inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hDeqRel : DeqEnvRel nextVid deqMp deqEnv envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
      deqEnv envOnnx envCore := by
  unfold lowerUnsqueeze at hStep
  obtain ⟨hOpset13, hStep⟩ := except_ite_prop_throw_ok hStep
  obtain ⟨hArity, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨hAttrs, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨⟨⟩, hFresh, hStep⟩ := except_bind_ok hStep
  obtain ⟨hOutNe, hNotDupMp⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨inVid, inShape⟩, hInAct, hStep⟩ := except_bind_ok hStep
  cases hAxSpec : onnxInt64EnvLookup int64Inits nd.inputs[1]! with
  | none => simp [hAxSpec] at hStep
  | some axesSpec =>
    simp only [hAxSpec] at hStep
    obtain ⟨h1D, hStep⟩ := except_ite_throw_ok hStep
    obtain ⟨outShape, hResSh, hStep⟩ := except_bind_ok hStep
    obtain ⟨_, hStep⟩ := except_ite_throw_ok hStep
    have hOutSz1 : nd.outputs.size = 1 := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hArity; exact hArity.2
    have hNotI64 : (onnxInt64EnvLookup int64Inits nd.outputs[0]!).isSome = false :=
      checkOutputsDisjoint_single hOutSz1 hOutNe hDisjI64
    have hDisjDeq := checkOutputsDisjointFromDeq_of_lower hDeqRel hDisjD
    exact lowerReshapeBridged_sim hInAct hNotDupMp
      (resolveOnnxUnsqueezeShape_props hResSh) hStep hRel fun tvIn yOnnx hOnnxIn hTvSh hEvalRsh hNotDupOnnx => by
        unfold evalOnnxNode
        simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ,
          hDisjDeq, hOp]
        unfold evalOnnxUnsqueeze
        simp only [bind, Except.bind, pure, Except.pure, hOpset13, hArity, hAttrs,
          hOutNe, hNotDupOnnx, hNotI64, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          hOnnxIn, hAxSpec, h1D, hTvSh, hResSh, hEvalRsh]

theorem lowerSqueeze_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode} {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {deqMp : OnnxDeqLowerMap} {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeqLower deqMp nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Squeeze")
    (hStep : lowerSqueeze opset int64Inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hDeqRel : DeqEnvRel nextVid deqMp deqEnv envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
      deqEnv envOnnx envCore := by
  unfold lowerSqueeze at hStep
  obtain ⟨hOpset13, hStep⟩ := except_ite_prop_throw_ok hStep
  obtain ⟨hArity, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨hAttrs, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨⟨⟩, hFresh, hStep⟩ := except_bind_ok hStep
  obtain ⟨hOutNe, hNotDupMp⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨inVid, inShape⟩, hInAct, hStep⟩ := except_bind_ok hStep
  have hAxBranch :
      ∃ axesVals? : Option (Array Int),
        (((nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = false ∧ axesVals? = none) ∨
         ∃ axesSpec,
           (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = true ∧
           onnxInt64EnvLookup int64Inits nd.inputs[1]! = some axesSpec ∧
           (axesSpec.shape.length != 1) = false ∧
           axesVals? = some axesSpec.values) ∧
        (do
          let outShape ← resolveOnnxSqueezeShape inShape axesVals?
          if (onnxShapeToDims? outShape).isNone then
            throw s!"lowerOnnxToCore: Squeeze unsupported output shape {outShape}"
          let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
          let coreInSh := onnxShapeToCoreShape inShape
          let coreOutSh := onnxShapeToCoreShape outShape
          let (nv1, outVid, nds) := emitReshapeBridged baseName inVid coreInSh coreOutSh nextVid
          pure (nv1, (nd.outputs[0]!, outVid, outShape, false) :: mp, nds)) = .ok (nv1, mp1, coreNds) := by
    by_cases hHasAx : (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = true
    · simp only [hHasAx, ↓reduceIte] at hStep
      cases hSp : onnxInt64EnvLookup int64Inits nd.inputs[1]! with
      | none =>
        simp only [hSp, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hStep
        cases hStep
      | some axesSpec =>
        simp only [hSp] at hStep
        obtain ⟨h1D, hStep⟩ := except_ite_throw_ok hStep
        exact ⟨some axesSpec.values, Or.inr ⟨axesSpec, hHasAx, rfl, h1D, rfl⟩,
          by simpa [bind, Except.bind, pure, Except.pure] using hStep⟩
    · have hHasAxF : (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = false :=
        Bool.eq_false_iff.mpr hHasAx
      simp only [hHasAxF, Bool.false_eq_true, ↓reduceIte] at hStep
      exact ⟨none, Or.inl ⟨hHasAxF, rfl⟩,
        by simpa [bind, Except.bind, pure, Except.pure] using hStep⟩
  obtain ⟨axesVals?, hAxCases, hStep⟩ := hAxBranch
  obtain ⟨outShape, hResSh, hStep⟩ := except_bind_ok hStep
  obtain ⟨_, hStep⟩ := except_ite_throw_ok hStep
  dsimp only at hStep
  have hOutSz1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hArity; exact hArity.2
  have hNotI64 : (onnxInt64EnvLookup int64Inits nd.outputs[0]!).isSome = false :=
    checkOutputsDisjoint_single hOutSz1 hOutNe hDisjI64
  have hDisjDeq := checkOutputsDisjointFromDeq_of_lower hDeqRel hDisjD
  exact lowerReshapeBridged_sim hInAct hNotDupMp
    (resolveOnnxSqueezeShape_props hResSh) hStep hRel fun tvIn yOnnx hOnnxIn hTvSh hEvalRsh hNotDupOnnx => by
      unfold evalOnnxNode
      simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ,
        hDisjDeq, hOp]
      unfold evalOnnxSqueeze
      simp only [bind, Except.bind, pure, Except.pure, hOpset13, hArity, hAttrs,
        hOutNe, hNotDupOnnx, hNotI64, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hOnnxIn]
      rcases hAxCases with ⟨hF, rfl⟩ | ⟨axesSpec, hT, hSp, h1D, rfl⟩
      · simp only [hF, Bool.false_eq_true, ↓reduceIte, hTvSh, hResSh, hEvalRsh]
      · simp only [hT, ↓reduceIte, hSp, h1D, Bool.false_eq_true, hTvSh, hResSh, hEvalRsh]

-- ============================================================================
-- 5. Constant `Pad` (opset ≥ 11)
-- ============================================================================

private theorem resolveOnnxConcatGeneralShape_padAxis {axis c h w p0 p1 : Nat}
    (hAxis : axis = 1 ∨ axis = 2 ∨ axis = 3)
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) (hAny : (p0 > 0 || p1 > 0) = true) :
    let sh := [1, c, h, w]
    resolveOnnxConcatGeneralShape axis
      ((if p0 > 0 then [sh.set axis p0] else []) ++ [sh] ++
       (if p1 > 0 then [sh.set axis p1] else [])) =
      .ok (sh.set axis (sh.getD axis 0 + p0 + p1)) := by
  rcases hAxis with rfl | rfl | rfl <;>
  · by_cases h0 : p0 > 0 <;> by_cases h1 : p1 > 0
    · simp [resolveOnnxConcatGeneralShape, h0, h1, hc, hh, hw, List.range, List.range.loop]
      omega
    · have h10 : p1 = 0 := by omega
      simp [resolveOnnxConcatGeneralShape, h0, h10, hc, hh, hw, List.range, List.range.loop]
      omega
    · have h00 : p0 = 0 := by omega
      simp [resolveOnnxConcatGeneralShape, h1, h00, hc, hh, hw, List.range, List.range.loop]
    · simp [h0, h1] at hAny

private theorem mkConstFp16TensorVal_eq_constEval (sh : List Nat) (fillWord : UInt16) :
    ({ shape := sh
       data := fun idx => (f16BytesToWords (repeatFillBytes fillWord (shapeProd sh))).getD idx.val 0x0000 } :
        TensorVal UInt16) = mkConstFp16TensorVal sh fillWord := by
  unfold mkConstFp16TensorVal
  congr 1
  funext idx
  exact f16BytesToWords_repeatFillBytes_getD fillWord (shapeProd sh) idx.val idx.isLt

private theorem emitPadAxis_sim
    {baseNextVid curNextVid : Nat}
    {mp : OnnxLowerMap} {emitted : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore envCur : Env CoreQuantScalar}
    {baseName tag : String} {axis : Nat} {curVid : ValueId}
    {shIn shPre shPost shOut : List Nat} {p0 p1 : Nat} {fillWord : UInt16}
    {curVal : TensorVal UInt16}
    (st : CoreMacroState baseNextVid mp envOnnx envCore curNextVid envCur emitted)
    (hCurLt : curVid < curNextVid)
    (hCurEnv : envCur curVid = some (liftFp16Tensor curVal))
    (hCurSh : curVal.shape = shIn)
    (hFillNN : isF16NaN fillWord = false)
    (hPrePos : p0 > 0 → shPre.all (· > 0) = true)
    (hPostPos : p1 > 0 → shPost.all (· > 0) = true)
    (hZeroSh : (p0 > 0 || p1 > 0) = false → shOut = shIn)
    (hResCat : (p0 > 0 || p1 > 0) = true →
      resolveOnnxConcatGeneralShape axis
        ((if p0 > 0 then [shPre] else []) ++ [shIn] ++ (if p1 > 0 then [shPost] else [])) = .ok shOut) :
    let res := emitPadAxis baseName tag axis curVid shPre shPost shOut p0 p1 fillWord curNextVid
    ∃ (outVal : TensorVal UInt16) (envOut : Env CoreQuantScalar),
      (if p0 > 0 || p1 > 0 then
        evalConcat axis
          ((if p0 > 0 then [mkConstFp16TensorVal shPre fillWord] else []) ++
           [curVal] ++
           (if p1 > 0 then [mkConstFp16TensorVal shPost fillWord] else [])) = some outVal
       else outVal = curVal) ∧
      outVal.shape = shOut ∧
      res.2.1 < res.1 ∧
      envOut res.2.1 = some (liftFp16Tensor outVal) ∧
      ((∀ idx, isF16NaN (curVal.data idx) = false) → ∀ idx, isF16NaN (outVal.data idx) = false) ∧
      CoreMacroState baseNextVid mp envOnnx envCore res.1 envOut (emitted ++ res.2.2) := by
  dsimp only [emitPadAxis]
  by_cases hAny : (p0 > 0 || p1 > 0) = true
  · simp only [hAny, ↓reduceIte]
    let chunks : List (TensorVal UInt16) :=
      (if p0 > 0 then [mkConstFp16TensorVal shPre fillWord] else []) ++
      [curVal] ++
      (if p1 > 0 then [mkConstFp16TensorVal shPost fillWord] else [])
    have hChunksSh : chunks.map (·.shape) =
        (if p0 > 0 then [shPre] else []) ++ [shIn] ++ (if p1 > 0 then [shPost] else []) := by
      dsimp only [chunks]
      by_cases h0 : p0 > 0 <;> by_cases h1 : p1 > 0 <;> simp [h0, h1, hCurSh, mkConstFp16TensorVal]
    obtain ⟨outVal, hEvalCat, hOutSh, hOutNNImp⟩ :=
      evalConcat_general_exists (hChunksSh.symm ▸ hResCat hAny)
    have hOutNN : (∀ idx, isF16NaN (curVal.data idx) = false) →
        ∀ idx, isF16NaN (outVal.data idx) = false := fun hCurNN =>
      hOutNNImp fun t hMem idx => by
        dsimp only [chunks] at hMem
        by_cases h0 : p0 > 0 <;> by_cases h1 : p1 > 0 <;>
          simp only [h0, h1, ↓reduceIte, List.nil_append, List.append_nil, List.cons_append,
            List.mem_cons, List.not_mem_nil, or_false] at hMem
        · rcases hMem with rfl | rfl | rfl
          · exact hFillNN
          · exact hCurNN idx
          · exact hFillNN
        · rcases hMem with rfl | rfl
          · exact hFillNN
          · exact hCurNN idx
        · rcases hMem with rfl | rfl
          · exact hCurNN idx
          · exact hFillNN
        · rcases hMem with rfl
          exact hCurNN idx
    -- Step 1: optional pre fill const
    let preRes :=
      if p0 > 0 then
        let preNd : IRNode CoreOp := {
          name := s!"{baseName}_{tag}_pre"
          op := .const (.fp16 (repeatFillBytes fillWord (shapeProd shPre)))
          inputs := #[]
          outputs := #[(curNextVid, { shape := shPre.toArray, dtype := .fp16 })]
        }
        (curNextVid + 1, [curNextVid], [preNd])
      else (curNextVid, [], [])
    have hPreStep :
        ∃ env1 : Env CoreQuantScalar,
          curNextVid ≤ preRes.1 ∧
          env1 curVid = some (liftFp16Tensor curVal) ∧
          lookupAll env1 preRes.2.1 =
            some ((if p0 > 0 then [mkConstFp16TensorVal shPre fillWord] else []).map liftFp16Tensor) ∧
          (∀ v ∈ preRes.2.1, v < preRes.1) ∧
          CoreMacroState baseNextVid mp envOnnx envCore preRes.1 env1 (emitted ++ preRes.2.2) := by
      dsimp only [preRes]
      by_cases h0 : p0 > 0
      · simp only [h0, ↓reduceIte]
        have hNd := evalCoreConstNode_sim envCur s!"{baseName}_{tag}_pre"
          (repeatFillBytes fillWord (shapeProd shPre)) shPre curNextVid (hPrePos h0)
          (repeatFillBytes_size fillWord (shapeProd shPre))
        rw [mkConstFp16TensorVal_eq_constEval] at hNd
        let env1 := Env.set envCur curNextVid (liftFp16Tensor (mkConstFp16TensorVal shPre fillWord))
        refine ⟨env1, Nat.le_succ _,
          by simp [env1, Env.set, beq_false_of_ne (Nat.ne_of_lt hCurLt), hCurEnv],
          by simp [lookupAll, env1, Env.set],
          fun v hv => by simp at hv; omega,
          st.stepNoLut _ _ (fun _ h => by cases h) hNd⟩
      · simp only [h0, ↓reduceIte, List.append_nil]
        exact ⟨envCur, Nat.le_refl _, hCurEnv, rfl, (fun _ hv => by cases hv), st⟩
    obtain ⟨env1, hLe1, hEnv1Cur, hLuPre1, hPreLt1, st1⟩ := hPreStep
    -- Step 2: optional post fill const
    let postRes :=
      if p1 > 0 then
        let postNd : IRNode CoreOp := {
          name := s!"{baseName}_{tag}_post"
          op := .const (.fp16 (repeatFillBytes fillWord (shapeProd shPost)))
          inputs := #[]
          outputs := #[(preRes.1, { shape := shPost.toArray, dtype := .fp16 })]
        }
        (preRes.1 + 1, [preRes.1], [postNd])
      else (preRes.1, [], [])
    have hPostStep :
        ∃ env2 : Env CoreQuantScalar,
          env2 curVid = some (liftFp16Tensor curVal) ∧
          lookupAll env2 preRes.2.1 =
            some ((if p0 > 0 then [mkConstFp16TensorVal shPre fillWord] else []).map liftFp16Tensor) ∧
          lookupAll env2 postRes.2.1 =
            some ((if p1 > 0 then [mkConstFp16TensorVal shPost fillWord] else []).map liftFp16Tensor) ∧
          CoreMacroState baseNextVid mp envOnnx envCore postRes.1 env2
            (emitted ++ preRes.2.2 ++ postRes.2.2) := by
      dsimp only [postRes]
      by_cases h1 : p1 > 0
      · simp only [h1, ↓reduceIte]
        have hNd := evalCoreConstNode_sim env1 s!"{baseName}_{tag}_post"
          (repeatFillBytes fillWord (shapeProd shPost)) shPost preRes.1 (hPostPos h1)
          (repeatFillBytes_size fillWord (shapeProd shPost))
        rw [mkConstFp16TensorVal_eq_constEval] at hNd
        let env2 := Env.set env1 preRes.1 (liftFp16Tensor (mkConstFp16TensorVal shPost fillWord))
        have hPresPre : lookupAll env2 preRes.2.1 = lookupAll env1 preRes.2.1 := by
          have hAux : ∀ vs, (∀ v ∈ vs, v < preRes.1) → lookupAll env2 vs = lookupAll env1 vs := by
            intro vs hVs
            induction vs with
            | nil => rfl
            | cons v rs ih =>
              have hvLt : v < preRes.1 := hVs v List.mem_cons_self
              have hEqV : env2 v = env1 v := by
                simp [env2, Env.set, beq_false_of_ne (Nat.ne_of_lt hvLt)]
              simp [lookupAll, hEqV, ih (fun u hu => hVs u (List.mem_cons_of_mem v hu))]
          exact hAux preRes.2.1 hPreLt1
        refine ⟨env2,
          by simp [env2, Env.set, beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hCurLt hLe1)), hEnv1Cur],
          hPresPre.trans hLuPre1,
          by simp [lookupAll, env2, Env.set],
          st1.stepNoLut _ _ (fun _ h => by cases h) hNd⟩
      · simp only [h1, ↓reduceIte, List.append_nil]
        exact ⟨env1, hEnv1Cur, hLuPre1, rfl, st1⟩
    obtain ⟨env2, hEnv2Cur, hLuPre2, hLuPost2, st2⟩ := hPostStep
    -- Step 3: concat node
    have hLookupAllAppend : ∀ {env : Env CoreQuantScalar} {xs ys : List ValueId} {vx vy : List (TensorVal CoreQuantScalar)},
        lookupAll env xs = some vx → lookupAll env ys = some vy →
        lookupAll env (xs ++ ys) = some (vx ++ vy) := by
      intro env xs ys vx vy hx hy
      induction xs generalizing vx with
      | nil => cases hx; simpa using hy
      | cons x rs ih =>
        unfold lookupAll at hx
        cases hEx : env x with
        | none => simp [hEx] at hx
        | some v =>
          simp only [hEx] at hx
          cases hR : lookupAll env rs with
          | none => simp [hR] at hx
          | some vr =>
            simp only [hR, Option.some.injEq] at hx
            subst hx
            simp only [List.cons_append, lookupAll, hEx, ih hR]
    have hLuAll : lookupAll env2 (preRes.2.1 ++ [curVid] ++ postRes.2.1) =
        some (chunks.map liftFp16Tensor) := by
      have hMid : lookupAll env2 [curVid] = some [liftFp16Tensor curVal] := by
        simp [lookupAll, hEnv2Cur]
      have h12 := hLookupAllAppend hLuPre2 hMid
      have h123 := hLookupAllAppend h12 hLuPost2
      simpa [chunks, List.map_append] using h123
    let catNd : IRNode CoreOp := {
      name := s!"{baseName}_{tag}"
      op := .concat axis
      inputs := (preRes.2.1 ++ [curVid] ++ postRes.2.1).toArray
      outputs := #[(postRes.1, { shape := shOut.toArray, dtype := .fp16 })]
    }
    have hCatNd : evalNode onnxCoreQuantSem env2 catNd =
        some (Env.set env2 postRes.1 (liftFp16Tensor outVal)) :=
      evalSingleOutputNode_sem onnxCoreQuantSem env2 catNd (chunks.map liftFp16Tensor)
        postRes.1 _ outVal rfl
        (by simpa [catNd] using hLuAll)
        (by simp [catNd, onnxCoreQuantSem, mkCoreSemantics, evalConcat_liftFp16Tensor hEvalCat])
        (by simpa using hOutSh)
    let envOut := Env.set env2 postRes.1 (liftFp16Tensor outVal)
    let stOut := st2.stepNoLut catNd (liftFp16Tensor outVal) (fun _ h => by cases h) hCatNd
    refine ⟨outVal, envOut, hEvalCat, hOutSh, Nat.lt_succ_self _,
      by simp [envOut, Env.set, preRes, postRes], hOutNN, ?_⟩
    simpa [List.append_assoc, preRes, postRes, catNd] using stOut
  · have hAnyF : (p0 > 0 || p1 > 0) = false := Bool.eq_false_iff.mpr hAny
    simp only [hAnyF, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    exact ⟨curVal, envCur, rfl, hCurSh.trans (hZeroSh hAnyF).symm, hCurLt, hCurEnv, id, st⟩

private theorem except_bind_eq_of_ok {α β : Type} {x : Except String α} {a : α}
    {f : α → Except String β} {r : Except String β}
    (hx : x = .ok a) (hf : f a = r) : (x >>= f) = r := by
  rw [hx]; exact hf

private theorem ite_prop_false_eq {α : Type} {p : Prop} [Decidable p] {a b r : α}
    (hp : ¬ p) (hb : b = r) : (if p then a else b) = r := by
  rw [ite_eq_right (fun h => absurd h hp)]; exact hb

private theorem ite_bool_false_eq {α : Type} {c : Bool} {a b r : α}
    (hc : c = false) (hb : b = r) : (if c = true then a else b) = r := by
  rw [hc]; exact hb

private theorem ite_bool_true_eq {α : Type} {c : Bool} {a b r : α}
    (hc : c = true) (ha : a = r) : (if c = true then a else b) = r := by
  rw [hc]; exact ha

private def PadFillSpec (inits : List OnnxInitSpec) (envOnnx : OnnxValEnv) (nd : OnnxNode)
    (fillWord : UInt16) : Prop :=
  let constValName? : Option String :=
    if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none
  (constValName? = none ∧ fillWord = 0x0000) ∨
  (∃ (cvName : String) (cvSpec : OnnxInitSpec),
    constValName? = some cvName ∧
    onnxFp16InitLookup inits cvName = some cvSpec ∧
    onnxValEnvLookup envOnnx cvName =
      some { shape := cvSpec.shape, data := fun idx => (f16BytesToWords cvSpec.fp16Bytes).getD idx.val 0x0000 } ∧
    (cvSpec.shape = [] ∨ cvSpec.shape = [1]) ∧
    isF16NaN ((f16BytesToWords cvSpec.fp16Bytes).getD 0 0x0000) = false ∧
    fillWord = canonicalZeroF16 ((f16BytesToWords cvSpec.fp16Bytes).getD 0 0x0000))

private def PadBodySpec (xOnnx yOnnx : TensorVal UInt16) (is3D : Bool)
    (c h w pC0 pH0 pW0 pC1 pH1 pW1 : Nat) (fillWord : UInt16) : Prop :=
  let allZero := pC0 == 0 && pH0 == 0 && pW0 == 0 && pC1 == 0 && pH1 == 0 && pW1 == 0
  (allZero = true ∧ yOnnx = xOnnx) ∨
  (allZero = false ∧
    ∃ x4 curC curH curW : TensorVal UInt16,
      (if is3D then evalReshape #[1, c, 1, w] xOnnx = some x4 else x4 = xOnnx) ∧
      (if pC0 > 0 || pC1 > 0 then
        evalConcat 1 ((if pC0 > 0 then [mkConstFp16TensorVal [1, pC0, h, w] fillWord] else []) ++
          [x4] ++ (if pC1 > 0 then [mkConstFp16TensorVal [1, pC1, h, w] fillWord] else [])) = some curC
       else curC = x4) ∧
      (if pH0 > 0 || pH1 > 0 then
        evalConcat 2 ((if pH0 > 0 then [mkConstFp16TensorVal [1, c + pC0 + pC1, pH0, w] fillWord] else []) ++
          [curC] ++ (if pH1 > 0 then [mkConstFp16TensorVal [1, c + pC0 + pC1, pH1, w] fillWord] else [])) = some curH
       else curH = curC) ∧
      (if pW0 > 0 || pW1 > 0 then
        evalConcat 3 ((if pW0 > 0 then [mkConstFp16TensorVal [1, c + pC0 + pC1, h + pH0 + pH1, pW0] fillWord] else []) ++
          [curH] ++ (if pW1 > 0 then [mkConstFp16TensorVal [1, c + pC0 + pC1, h + pH0 + pH1, pW1] fillWord] else [])) = some curW
       else curW = curH) ∧
      (if is3D then evalReshape #[1, c + pC0 + pC1, w + pW0 + pW1] curW = some yOnnx else yOnnx = curW))

private theorem padOptStep_cps {cond : Bool} {step : Option (TensorVal UInt16)}
    {x y : TensorVal UInt16} {err : String}
    {k : TensorVal UInt16 → Except String OnnxValEnv} {r : Except String OnnxValEnv} :
    (if cond then step = some y else y = x) →
    k y = r →
    (if cond then
      match step with
      | some t => pure t >>= k
      | none => throw err >>= k
     else pure x >>= k) = r := by
  intro h hk
  cases cond
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢; subst h; exact hk
  · cases step with
    | none => simp at h
    | some t => simp only [↓reduceIte, Option.some.injEq] at h ⊢; subst h; exact hk

private theorem evalOnnxPad_eval_ok
    {opset : Int} {inits : List OnnxInitSpec} {int64Inits : OnnxInt64InitMap}
    {envOnnx : OnnxValEnv} {nd : OnnxNode}
    {padAttrs : OnnxPadAttrs} {xOnnx yOnnx : TensorVal UInt16} {padsSpec : OnnxInt64InitSpec}
    {is3D : Bool} {c h w pC0 pH0 pW0 pC1 pH1 pW1 : Nat}
    {padsNat : List Nat} {fillWord : UInt16}
    (hOpset11 : ¬ (opset < 11))
    (hArity : ((nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1) = false)
    (hPadAttrs : parseOnnxPadAttrs nd.attributes.toList = .ok padAttrs)
    (hOutNe : nd.outputs[0]!.isEmpty = false)
    (hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false)
    (hNotI64 : (onnxInt64EnvLookup int64Inits nd.outputs[0]!).isSome = false)
    (hXOnnx : onnxValEnvLookup envOnnx nd.inputs[0]! = some xOnnx)
    (hPadsSp : onnxInt64EnvLookup int64Inits nd.inputs[1]! = some padsSpec)
    (hPads1D : (padsSpec.shape.length != 1) = false)
    (hcB : 0 < c ∧ c ≤ 65535) (hhB : 0 < h ∧ h ≤ 65535) (hwB : 0 < w ∧ w ≤ 65535)
    (hShCase : (is3D = false ∧ xOnnx.shape = [1, c, h, w]) ∨ (is3D = true ∧ h = 1 ∧ xOnnx.shape = [1, c, w]))
    (hPadsNat : parseNonNegPadList padsSpec.values.toList = .ok padsNat)
    (hUnpackPads : unpackPadTuple is3D nd.inputs[1]! padsNat = .ok (pC0, pH0, pW0, pC1, pH1, pW1))
    (hFillCase : PadFillSpec inits envOnnx nd fillWord)
    (hOutBnd : (c + pC0 + pC1 == 0 || h + pH0 + pH1 == 0 || w + pW0 + pW1 == 0 ||
        c + pC0 + pC1 > 65535 || h + pH0 + pH1 > 65535 || w + pW0 + pW1 > 65535) = false)
    (hAlignL : (pW0 > 0 && pW0 % 32 != 0) = false)
    (hAlignR : (pW1 > 0 && (pW0 + w) % 32 != 0) = false)
    (hBody : PadBodySpec xOnnx yOnnx is3D c h w pC0 pH0 pW0 pC1 pH1 pW1 fillWord) :
    evalOnnxPad opset inits int64Inits envOnnx nd =
      Except.ok ((nd.outputs[0]!, yOnnx) :: envOnnx) := by
  have hPadsList :
      (is3D = false ∧ padsNat = [0, pC0, pH0, pW0, 0, pC1, pH1, pW1]) ∨
      (is3D = true ∧ pH0 = 0 ∧ pH1 = 0 ∧ padsNat = [0, pC0, pW0, 0, pC1, pW1]) := by
    unfold unpackPadTuple at hUnpackPads
    cases is3D <;>
    · simp only [Bool.false_eq_true, ↓reduceIte] at hUnpackPads
      split at hUnpackPads
      · split at hUnpackPads
        · cases hUnpackPads
        · rename_i hB0
          cases hUnpackPads
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hB0
          rcases hB0 with ⟨rfl, rfl⟩
          first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
      · cases hUnpackPads
  cases xOnnx with
  | mk xSh xData =>
    rcases hShCase with ⟨rfl, hXSh⟩ | ⟨rfl, rfl, hXSh⟩ <;>
    · dsimp only at hXSh; subst hXSh
      rcases hPadsList with ⟨hEq, rfl⟩ | ⟨hEq, rfl, rfl, rfl⟩ <;> first | cases hEq | skip
      unfold evalOnnxPad
      refine ite_prop_false_eq hOpset11 ?_
      refine ite_bool_false_eq hArity ?_
      refine except_bind_eq_of_ok hPadAttrs ?_
      refine ite_bool_false_eq hOutNe ?_
      refine ite_bool_false_eq (by rw [hNotDupOnnx, hNotI64]; rfl) ?_
      rw [hXOnnx, hPadsSp]
      dsimp only
      refine ite_bool_false_eq hPads1D ?_
      refine ite_bool_false_eq (by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega) ?_
      refine except_bind_eq_of_ok rfl ?_
      dsimp only
      refine except_bind_eq_of_ok hPadsNat ?_
      dsimp only
      first | refine ite_bool_false_eq (by decide) ?_ | refine ite_bool_true_eq rfl ?_
      refine except_bind_eq_of_ok rfl ?_
      dsimp only
      (rcases hFillCase with ⟨hCvN, rfl⟩ | ⟨cvName, cvSpec, hCvN, hCvFp16, hCvOnnx, hCvSh, hNotNan, rfl⟩ <;>
       (rw [hCvN]; dsimp only
        first
        | refine ite_bool_false_eq hOutBnd ?_
        | (refine ite_bool_false_eq (by rw [hCvFp16]; rfl) ?_
           rw [hCvOnnx]
           rcases cvSpec with ⟨cvN, cvS, cvB, cvBs⟩
           dsimp only at hCvSh hNotNan ⊢
           rcases hCvSh with rfl | rfl <;>
           (try dsimp only
            refine ite_bool_false_eq hNotNan ?_
            refine except_bind_eq_of_ok rfl ?_
            refine ite_bool_false_eq hOutBnd ?_)))) <;>
      (refine ite_bool_false_eq hAlignL ?_
       refine ite_bool_false_eq hAlignR ?_
       rcases hBody with ⟨hAZ, rfl⟩ | ⟨hAZF, x4, curC, curH, curW, hX4, hC, hH, hW, hY⟩
       · exact ite_bool_true_eq hAZ rfl
       · refine ite_bool_false_eq hAZF ?_
         refine padOptStep_cps hX4 ?_
         refine padOptStep_cps hC ?_
         refine padOptStep_cps hH ?_
         refine padOptStep_cps hW ?_
         exact padOptStep_cps hY rfl)

/-- Simulation for ONNX constant `Pad` (opset ≥ 11, 2 or 3 inputs `[data, pads, constant_value?]`,
    1 output) over 4D `[1, C, H, W]` or 3D `[1, C, T]` inputs. -/
theorem lowerPad_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode} {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {deqMp : OnnxDeqLowerMap} {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeqLower deqMp nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Pad")
    (hStep : lowerPad opset inits int64Inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hDeqRel : DeqEnvRel nextVid deqMp deqEnv envCore)
    (hInit : InitEnvMatch inits envOnnx) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
      deqEnv envOnnx envCore := by
  unfold lowerPad at hStep
  obtain ⟨hOpset11, hS1⟩ := except_ite_prop_throw_ok hStep
  obtain ⟨hArity, hS2⟩ := except_ite_throw_ok hS1
  obtain ⟨padAttrs, hPadAttrs, hS3⟩ := except_bind_ok hS2
  obtain ⟨⟨⟩, hFresh, hS4⟩ := except_bind_ok hS3
  obtain ⟨hOutNe, hNotDupMp⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨xVid, xShape⟩, hXAct, hS5⟩ := except_bind_ok hS4
  cases hPadsSp : onnxInt64EnvLookup int64Inits nd.inputs[1]! with
  | none => simp [hPadsSp] at hS5
  | some padsSpec =>
    simp only [hPadsSp] at hS5
    obtain ⟨hPads1D, hS6⟩ := except_ite_throw_ok hS5
    obtain ⟨⟨is3D, c, h, w⟩, hShapeRes, hS7⟩ := except_bind_ok hS6
    obtain ⟨padsNat, hPadsNat, hS8⟩ := except_bind_ok hS7
    obtain ⟨⟨pC0, pH0, pW0, pC1, pH1, pW1⟩, hUnpackPads, hS9⟩ := except_bind_ok hS8
    obtain ⟨fillWord, hFillRes, hS10⟩ := except_bind_ok hS9
    dsimp only at hS10
    obtain ⟨hOutBnd, hS11⟩ := except_ite_throw_ok hS10
    obtain ⟨hAlignL, hS12⟩ := except_ite_throw_ok hS11
    obtain ⟨hAlignR, hBodyStep⟩ := except_ite_throw_ok hS12
    obtain ⟨hcB, hhB, hwB, hShCase⟩ :=
      resolveShape1CHWOr1CT_ok (by unfold resolvePadInputShape at hShapeRes; exact hShapeRes)
    have hOutBounds : (0 < c + pC0 + pC1 ∧ c + pC0 + pC1 ≤ 65535) ∧
        (0 < h + pH0 + pH1 ∧ h + pH0 + pH1 ≤ 65535) ∧
        (0 < w + pW0 + pW1 ∧ w + pW0 + pW1 ≤ 65535) := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hOutBnd
      omega
    have hOutSz1 : nd.outputs.size = 1 := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hArity; exact hArity.2
    have hNotI64 : (onnxInt64EnvLookup int64Inits nd.outputs[0]!).isSome = false :=
      checkOutputsDisjoint_single hOutSz1 hOutNe hDisjI64
    have hDisjDeq := checkOutputsDisjointFromDeq_of_lower hDeqRel hDisjD
    have hXLu := lookupActivation_ok hXAct
    obtain ⟨hXLt, xOnnx, hXOnnx, hXCore, hXSh, _⟩ := hRel.2.1 nd.inputs[0]! xVid xShape false hXLu
    simp only [Bool.false_eq_true, ↓reduceIte] at hXCore
    have hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false := by
      rw [← hRel.1]; exact hNotDupMp
    have hLiftX : liftOnnxToCoreTensorVal xOnnx = xOnnx :=
      liftOnnxToCoreTensorVal_eq_self xOnnx (by
        rw [hXSh]; rcases hShCase with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    rw [hLiftX] at hXCore
    -- Extract fillWord properties (non-NaN + spec agreement)
    have hFillProps : isF16NaN fillWord = false ∧ PadFillSpec inits envOnnx nd fillWord := by
      let constValName? : Option String :=
        if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none
      cases hCvN : constValName? with
      | none =>
        unfold resolvePadFillWord at hFillRes
        rw [show (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) = constValName? from rfl, hCvN] at hFillRes
        cases hFillRes
        exact ⟨by decide, Or.inl ⟨hCvN, rfl⟩⟩
      | some cvName =>
        unfold resolvePadFillWord at hFillRes
        rw [show (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) = constValName? from rfl, hCvN] at hFillRes
        dsimp only at hFillRes
        cases hCvSp : lookupOnnxInitSpec inits cvName with
        | none => rw [hCvSp] at hFillRes; cases hFillRes
        | some cvSpec =>
          rw [hCvSp] at hFillRes; dsimp only at hFillRes
          split at hFillRes
          · cases hFillRes
          · rename_i hScalarNeg
            have hScalar : (cvSpec.shape != [] && cvSpec.shape != [1]) = false :=
              Bool.eq_false_iff.mpr hScalarNeg
            split at hFillRes
            · cases hFillRes
            · rename_i hNanNeg
              have hNotNan : isF16NaN ((f16BytesToWords cvSpec.fp16Bytes).getD 0 0x0000) = false :=
                Bool.eq_false_iff.mpr hNanNeg
              cases hFillRes
              have hCvFp16 : onnxFp16InitLookup inits cvName = some cvSpec := by
                rw [onnxFp16InitLookup_eq_lookupOnnxInitSpec]; exact hCvSp
              have hCvOnnx := hInit cvName cvSpec hCvSp
              have hCanonNN : isF16NaN (canonicalZeroF16 ((f16BytesToWords cvSpec.fp16Bytes).getD 0 0x0000)) = false := by
                unfold canonicalZeroF16
                split
                · decide
                · exact hNotNan
              simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hScalar
              exact ⟨hCanonNN, Or.inr ⟨cvName, cvSpec, hCvN, hCvFp16, hCvOnnx, hScalar, hNotNan, rfl⟩⟩
    rcases hFillProps with ⟨hFillNN, hFillCase⟩
    -- Helper to discharge evalOnnxNode from the body of evalOnnxPad after validation
    have hMkEvalNd : ∀ (yOnnx : TensorVal UInt16),
        PadBodySpec xOnnx yOnnx is3D c h w pC0 pH0 pW0 pC1 pH1 pW1 fillWord →
        evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
          .ok (((nd.outputs[0]!, yOnnx) :: envOnnx), int64Inits, deqEnv) := by
      intro yOnnx hBody
      have hShOnnxCase : (is3D = false ∧ xOnnx.shape = [1, c, h, w]) ∨ (is3D = true ∧ h = 1 ∧ xOnnx.shape = [1, c, w]) := by
        rw [hXSh]; exact hShCase
      have hPadOk := evalOnnxPad_eval_ok hOpset11 hArity hPadAttrs hOutNe hNotDupOnnx hNotI64
        hXOnnx hPadsSp hPads1D hcB hhB hwB hShOnnxCase hPadsNat hUnpackPads hFillCase
        hOutBnd hAlignL hAlignR hBody
      unfold evalOnnxNode
      simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ,
        hDisjDeq, hOp, hPadOk, pure, Except.pure]
    -- Branch on all-zero fast path vs non-zero pads
    by_cases hAllZero : (pC0 == 0 && pH0 == 0 && pW0 == 0 && pC1 == 0 && pH1 == 0 && pW1 == 0) = true
    · simp only [hAllZero, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hBodyStep
      rcases hBodyStep with ⟨rfl, rfl, rfl⟩
      have hOutDims : (onnxShapeToDims? xShape).isSome = true := by
        rcases hShCase with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
        · simp [onnxShapeToDims?, logicalToDims?, hcB.1, hhB.1, hwB.1]
        · simp [onnxShapeToDims?, logicalToDims?, hcB.1, hwB.1]
      have hEvalNd := hMkEvalNd xOnnx (Or.inl ⟨hAllZero, rfl⟩)
      exact (CoreMacroState.init hRel).finishExisting hRel hXLt (by rw [hLiftX]; exact hXCore)
        hXSh hOutDims hNotDupOnnx hEvalNd (fun hNN => allNonNaN_val hNN hXLu hXOnnx)
    · have hAllZeroF : (pC0 == 0 && pH0 == 0 && pW0 == 0 && pC1 == 0 && pH1 == 0 && pW1 == 0) = false :=
        Bool.eq_false_iff.mpr hAllZero
      simp only [hAllZeroF, Bool.false_eq_true, ↓reduceIte] at hBodyStep
      let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
      let cOut := c + pC0 + pC1
      let hOut := h + pH0 + pH1
      let wOut := w + pW0 + pW1
      -- Step 0: optional 3D -> 4D lift
      let stInit := CoreMacroState.init hRel
      let liftRes :=
        if is3D then
          let liftNd : IRNode CoreOp := {
            name := s!"{baseName}_x4d"
            op := .reshape #[1, c, 1, w]
            inputs := #[xVid]
            outputs := #[(nextVid, { shape := #[1, c, 1, w], dtype := .fp16 })]
          }
          (nextVid + 1, nextVid, [liftNd])
        else (nextVid, xVid, [])
      have hLiftStep :
          ∃ (x4 : TensorVal UInt16) (env0 : Env CoreQuantScalar),
            x4.shape = [1, c, h, w] ∧
            (is3D = false → x4 = xOnnx) ∧
            (is3D = true → evalReshape #[1, c, 1, w] xOnnx = some x4) ∧
            liftRes.2.1 < liftRes.1 ∧
            env0 liftRes.2.1 = some (liftFp16Tensor x4) ∧
            ((∀ idx, isF16NaN (xOnnx.data idx) = false) → ∀ idx, isF16NaN (x4.data idx) = false) ∧
            CoreMacroState nextVid mp envOnnx envCore liftRes.1 env0 liftRes.2.2 := by
        dsimp only [liftRes]
        rcases hShCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨xOnnx, envCore, hXSh, (fun _ => rfl), (fun hF => by cases hF), hXLt, hXCore, id, stInit⟩
        · simp only [↓reduceIte]
          have hProd4 : shapeProd [1, c, 1, w] = shapeProd xOnnx.shape := by
            rw [hXSh]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
          obtain ⟨x4, hRsh4, hX4Sh, _, hX4NN⟩ :=
            evalReshape_of_shapeProd (by simp [hcB.1, hwB.1]) hProd4
          have hLiftNd : evalNode onnxCoreQuantSem envCore {
              name := s!"{baseName}_x4d", op := .reshape #[1, c, 1, w],
              inputs := #[xVid], outputs := #[(nextVid, { shape := #[1, c, 1, w], dtype := .fp16 })]
            } = some (Env.set envCore nextVid (liftFp16Tensor x4)) :=
            evalSingleOutputNode_sem onnxCoreQuantSem envCore _ [liftFp16Tensor xOnnx] nextVid _ x4 rfl
              (by simp [lookupAll, hXCore])
              (by simp [onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRsh4])
              (by simpa using hX4Sh)
          refine ⟨x4, Env.set envCore nextVid (liftFp16Tensor x4), hX4Sh,
            (fun hF => by cases hF), (fun _ => hRsh4), Nat.lt_succ_self _,
            by simp [Env.set], hX4NN,
            by simpa using stInit.stepNoLut _ _ (fun _ h => by cases h) hLiftNd⟩
      obtain ⟨x4, env0, hX4Sh, hX4_4D, hX4_3D, hX4Lt, hEnv0, hX4NN, st0⟩ := hLiftStep
      -- Step 1: C-axis pad
      let resC := emitPadAxis baseName "pad_c" 1 liftRes.2.1 [1, pC0, h, w] [1, pC1, h, w]
        [1, cOut, h, w] pC0 pC1 fillWord liftRes.1
      obtain ⟨curC, envC, hCatC, hCurCSh, hCLt, hEnvC, hCurCNN, stC⟩ :=
        emitPadAxis_sim (baseName := baseName) (tag := "pad_c") (axis := 1)
          (shPre := [1, pC0, h, w]) (shPost := [1, pC1, h, w]) (shOut := [1, cOut, h, w])
          st0 hX4Lt hEnv0 hX4Sh hFillNN
          (fun hp0 => by simp [hp0, hhB.1, hwB.1])
          (fun hp1 => by simp [hp1, hhB.1, hwB.1])
          (fun hZ => by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hZ
            have : cOut = c := by dsimp only [cOut]; omega
            rw [this])
          (fun hAny => resolveOnnxConcatGeneralShape_padAxis (Or.inl rfl) hcB.1 hhB.1 hwB.1 hAny)
      -- Step 2: H-axis pad
      let resH := emitPadAxis baseName "pad_h" 2 resC.2.1 [1, cOut, pH0, w] [1, cOut, pH1, w]
        [1, cOut, hOut, w] pH0 pH1 fillWord resC.1
      obtain ⟨curH, envH, hCatH, hCurHSh, hHLt, hEnvH, hCurHNN, stH⟩ :=
        emitPadAxis_sim (baseName := baseName) (tag := "pad_h") (axis := 2)
          (shPre := [1, cOut, pH0, w]) (shPost := [1, cOut, pH1, w]) (shOut := [1, cOut, hOut, w])
          stC hCLt hEnvC hCurCSh hFillNN
          (fun hp0 => by simp [cOut, hOutBounds.1.1, hp0, hwB.1])
          (fun hp1 => by simp [cOut, hOutBounds.1.1, hp1, hwB.1])
          (fun hZ => by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hZ
            have : hOut = h := by dsimp only [hOut]; omega
            rw [this])
          (fun hAny => resolveOnnxConcatGeneralShape_padAxis (Or.inr (Or.inl rfl)) hOutBounds.1.1 hhB.1 hwB.1 hAny)
      -- Step 3: W-axis pad
      let resW := emitPadAxis baseName "pad_w" 3 resH.2.1 [1, cOut, hOut, pW0] [1, cOut, hOut, pW1]
        [1, cOut, hOut, wOut] pW0 pW1 fillWord resH.1
      obtain ⟨curW, envW, hCatW, hCurWSh, hWLt, hEnvW, hCurWNN, stW⟩ :=
        emitPadAxis_sim (baseName := baseName) (tag := "pad_w") (axis := 3)
          (shPre := [1, cOut, hOut, pW0]) (shPost := [1, cOut, hOut, pW1]) (shOut := [1, cOut, hOut, wOut])
          stH hHLt hEnvH hCurHSh hFillNN
          (fun hp0 => by simp [cOut, hOut, hOutBounds.1.1, hOutBounds.2.1.1, hp0])
          (fun hp1 => by simp [cOut, hOut, hOutBounds.1.1, hOutBounds.2.1.1, hp1])
          (fun hZ => by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hZ
            have : wOut = w := by dsimp only [wOut]; omega
            rw [this])
          (fun hAny => resolveOnnxConcatGeneralShape_padAxis (Or.inr (Or.inr rfl)) hOutBounds.1.1 hOutBounds.2.1.1 hwB.1 hAny)
      -- Close 4D vs 3D
      rcases hShCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at hBodyStep
        obtain ⟨hNvEq, hMpEq, hNdsEq⟩ :
            resW.1 = nv1 ∧
            ((nd.outputs[0]!, resW.2.1, [1, cOut, hOut, wOut], false) :: mp) = mp1 ∧
            (liftRes.2.2 ++ resC.2.2 ++ resH.2.2 ++ resW.2.2) = coreNds := by
          simpa [baseName, liftRes, resC, resH, resW, cOut, hOut, wOut,
            Except.ok.injEq, Prod.mk.injEq] using hBodyStep
        subst hNvEq; subst hMpEq; subst hNdsEq
        have hLiftY : liftOnnxToCoreTensorVal curW = curW :=
          liftOnnxToCoreTensorVal_eq_self curW (by rw [hCurWSh]; rfl)
        have hOutDims : (onnxShapeToDims? [1, cOut, hOut, wOut]).isSome = true := by
          simp [onnxShapeToDims?, logicalToDims?, cOut, hOut, wOut,
            hOutBounds.1.1, hOutBounds.2.1.1, hOutBounds.2.2.1]
        have hEvalNd := hMkEvalNd curW
          (Or.inr ⟨hAllZeroF, x4, curC, curH, curW, hX4_4D rfl, hCatC, hCatH, hCatW, rfl⟩)
        have hFin := stW.finishExisting hRel hWLt (by rw [hLiftY]; exact hEnvW)
          hCurWSh hOutDims hNotDupOnnx hEvalNd
          (fun hNN => hCurWNN (hCurHNN (hCurCNN (hX4NN (allNonNaN_val hNN hXLu hXOnnx)))))
        simpa [List.append_assoc, baseName, liftRes, resC, resH, resW, cOut, hOut, wOut] using hFin
      · simp only [↓reduceIte, pure, Except.pure] at hBodyStep
        obtain ⟨hNvEq, hMpEq, hNdsEq⟩ :
            resW.1 + 1 = nv1 ∧
            ((nd.outputs[0]!, resW.1, [1, cOut, wOut], false) :: mp) = mp1 ∧
            (liftRes.2.2 ++ resC.2.2 ++ resH.2.2 ++ resW.2.2 ++ [{
              name := baseName
              op := .reshape #[1, cOut, wOut]
              inputs := #[resW.2.1]
              outputs := #[(resW.1, { shape := #[1, cOut, wOut], dtype := .fp16 })]
            }]) = coreNds := by
          simpa [baseName, liftRes, resC, resH, resW, cOut, hOut, wOut,
            Except.ok.injEq, Prod.mk.injEq] using hBodyStep
        subst hNvEq; subst hMpEq; subst hNdsEq
        -- For 3D, pH0 = 0 and pH1 = 0, so hOut = 1
        have hH01 : pH0 = 0 ∧ pH1 = 0 := by
          unfold unpackPadTuple at hUnpackPads
          simp only [↓reduceIte] at hUnpackPads
          split at hUnpackPads
          · split at hUnpackPads
            · cases hUnpackPads
            · cases hUnpackPads; exact ⟨rfl, rfl⟩
          · cases hUnpackPads
        have hHOut1 : hOut = 1 := by dsimp only [hOut]; omega
        have hProd3 : shapeProd [1, cOut, wOut] = shapeProd curW.shape := by
          rw [hCurWSh, hHOut1]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
        obtain ⟨y3, hRsh3, hY3Sh, _, hY3NNImp⟩ :=
          evalReshape_of_shapeProd (by simp [cOut, wOut, hOutBounds.1.1, hOutBounds.2.2.1]) hProd3
        have hLiftY : liftOnnxToCoreTensorVal y3 = y3 :=
          liftOnnxToCoreTensorVal_eq_self y3 (by rw [hY3Sh]; rfl)
        have hOutDims : (onnxShapeToDims? [1, cOut, wOut]).isSome = true := by
          simp [onnxShapeToDims?, logicalToDims?, cOut, wOut, hOutBounds.1.1, hOutBounds.2.2.1]
        have hUnliftNd : evalNode onnxCoreQuantSem envW {
            name := baseName, op := .reshape #[1, cOut, wOut],
            inputs := #[resW.2.1],
            outputs := #[(resW.1, { shape := #[1, cOut, wOut], dtype := .fp16 })]
          } = some (Env.set envW resW.1 (liftFp16Tensor (liftOnnxToCoreTensorVal y3))) := by
          rw [hLiftY]
          exact evalSingleOutputNode_sem onnxCoreQuantSem envW _ [liftFp16Tensor curW] resW.1 _ y3 rfl
            (by simp only [lookupAll]; rw [hEnvW])
            (by simp [onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRsh3])
            (by simpa using hY3Sh)
        have hEvalNd := hMkEvalNd y3
          (Or.inr ⟨hAllZeroF, x4, curC, curH, curW, hX4_3D rfl, hCatC, hCatH, hCatW, hRsh3⟩)
        have hY3NN : AllNonNaN mp envOnnx → ∀ idx, isF16NaN (y3.data idx) = false := fun hNN =>
          hY3NNImp (hCurWNN (hCurHNN (hCurCNN (hX4NN (allNonNaN_val hNN hXLu hXOnnx)))))
        have hFin := stW.finishSingleNoLut hRel hY3Sh hOutDims hNotDupOnnx hEvalNd _
          (fun _ h => by cases h) hUnliftNd hY3NN
        simpa [List.append_assoc, baseName, liftRes, resC, resH, resW, cOut, hOut, wOut] using hFin

end Vane.Proofs.E2E
