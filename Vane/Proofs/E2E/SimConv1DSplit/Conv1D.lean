module

import all Vane.Frontend.Lower
import Vane.Proofs.E2E.SimTensorOpsHelpers
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimConv1DSplit.Shared
public import Vane.Proofs.E2E.SimHelpers.LookupConcat
import Vane.Proofs.E2E.SimHelpers
import Vane.Proofs.E2E.SimQuant.Core

public section

/-!
# SimConv1DSplit.Conv1D (`Vane.Proofs.E2E.SimConv1DSplit.Conv1D`)

1D-`Conv` geometry, lift/unlift helpers, and `lowerConv1D_sim`, split from `SimConv1DSplit`.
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

theorem resolveOnnxConv1D_props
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

theorem evalReshape_1D_lift (cin win : Nat) (hCin : 0 < cin) (hWin : 0 < win)
    (x : TensorVal UInt16) (hSh : x.shape = [1, cin, win]) :
    evalReshape #[1, cin, 1, win] x = some (liftOnnxTensorVal1DTo4D cin win x hSh) := by
  unfold evalReshape
  have hProd : shapeProd (#[1, cin, 1, win] : Array Nat).toList = shapeProd x.shape := by
    rw [hSh]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
  have hPos : (#[1, cin, 1, win] : Array Nat).all (· > 0) = true :=
    array_all_pos_of_list (sh := [1, cin, 1, win]) (by simp [hCin, hWin])
  simp only [dite_eq_left hProd, hPos, ↓reduceIte]
  rfl

theorem evalReshape_1D_unlift (cout wout : Nat) (hCout : 0 < cout) (hWout : 0 < wout)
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

end Vane.Proofs.E2E
