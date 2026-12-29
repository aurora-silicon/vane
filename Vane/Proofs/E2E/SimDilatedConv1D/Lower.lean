module

import all Vane.Frontend.Lower
public import Vane.Frontend.Lower
import Vane.Proofs.E2E.SimTensorOpsHelpers.Const

public section

/-!
# Dilated 1D Conv Lowering Helpers (`Vane.Proofs.E2E.SimDilatedConv1D.Lower`)
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec

theorem except_jp_ite {α : Type} {P : Prop} [Decidable P] {msg : String} {jp : Unit → Except String α}
    {r : α} (h : (if P then (do let __r ← throw msg; jp __r) else jp ()) = .ok r) :
    ¬P ∧ jp () = .ok r := by
  by_cases hP : P
  · simp only [hP, ↓reduceIte] at h; cases h
  · simp only [hP, ↓reduceIte] at h; exact ⟨hP, h⟩

theorem evalOnnxConv1DDilated_of_lower
    {fp16Inits : List OnnxInitSpec} {env : OnnxValEnv} {nd : OnnxNode}
    {attrs : OnnxConv1DAttrs} {xTv ySpec : TensorVal UInt16}
    {wSpec : OnnxInitSpec} {bSpec? : Option OnnxInitSpec}
    {cin win cout cinW k pl pr : Nat}
    (hIO : ((nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1) = false)
    (hOutNotEmpty : nd.outputs[0]!.isEmpty = false)
    (hOutFreshEval : (onnxValEnvLookup env nd.outputs[0]!).isSome = false)
    (hXOnnx : onnxValEnvLookup env nd.inputs[0]! = some xTv)
    (hWSpecEval : onnxFp16InitLookup fp16Inits nd.inputs[1]! = some wSpec)
    (hWOnnx : onnxValEnvLookup env nd.inputs[1]! = some {
        shape := wSpec.shape
        data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000
      })
    (hAttrs : parseOnnxConv1DDilatedAttrs nd.attributes.toList = .ok attrs)
    (hDGe2N : ¬(attrs.dilation?.getD 1 < 2))
    (hXSh3 : xTv.shape = [1, cin, win])
    (hW3 : wSpec.shape = [cout, cinW, k])
    (hPosB : (cin == 0 || win == 0 || cout == 0 || cinW == 0 || k == 0 || decide (k > 16)) = false)
    (hLimB : (decide (cin > 65535) || decide (win > 65535) || decide (cout > 65535)) = false)
    (hKA : ∀ kA, attrs.kernelShape? = some kA → kA = k)
    (hGrpB : ((!(attrs.group?.getD 1 == 1 || (attrs.group?.getD 1 == cin && cout == cin && decide (cin > 1)))) ||
        cin % attrs.group?.getD 1 != 0 || cout % attrs.group?.getD 1 != 0 ||
        cinW != cin / attrs.group?.getD 1) = false)
    (hBiasOk : ∀ bs, bSpec? = some bs → bs.shape = [cout])
    (hBSpecNone : (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) = none →
        bSpec? = none)
    (hBSpecEval : ∀ bn, (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) = some bn →
        ∃ bs, bSpec? = some bs ∧ onnxFp16InitLookup fp16Inits bn = some bs ∧
          onnxValEnvLookup env bn = some {
            shape := bs.shape
            data := fun idx => (f16BytesToWords bs.fp16Bytes).getD idx.val 0x0000
          })
    (hS1 : attrs.stride?.getD 1 = 1)
    (hPads : computeDilatedConv1DPads attrs win ((k - 1) * attrs.dilation?.getD 1 + 1) = .ok (pl, pr))
    (hEffGeN : ¬(win + pl + pr < (k - 1) * attrs.dilation?.getD 1 + 1))
    (hWoutLimB : ((win + pl + pr - ((k - 1) * attrs.dilation?.getD 1 + 1)) / attrs.stride?.getD 1 + 1 == 0 ||
        decide ((win + pl + pr - ((k - 1) * attrs.dilation?.getD 1 + 1)) / attrs.stride?.getD 1 + 1 > 65535)) = false)
    (hPlEq : pl = pl / attrs.dilation?.getD 1 * attrs.dilation?.getD 1)
    (hYSpecEq :
      let d := attrs.dilation?.getD 1
      let groups := attrs.group?.getD 1
      let effK := (k - 1) * d + 1
      let wout := (win + pl + pr - effK) / 1 + 1
      let pLSub := pl / d
      let wOnnx : TensorVal UInt16 := { shape := wSpec.shape, data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000 }
      let bOnnx? : Option (TensorVal UInt16) := bSpec?.map fun bs =>
        { shape := bs.shape, data := fun idx => (f16BytesToWords bs.fp16Bytes).getD idx.val 0x0000 }
      let isDw : Bool := groups == cin && cout == cin && cin > 1
      ySpec = {
        shape := [1, cout, wout]
        data := fun idx =>
          let oc := idx.val / wout; let ox := idx.val % wout
          let acc0 := Machine.biasToQ15 (match bOnnx? with
            | none => 0x0000 | some b => if hB : oc < shapeProd b.shape then b.data ⟨oc, hB⟩ else 0x0000)
          let acc := (List.range cinW).foldl (fun accCi ci =>
            let inCh := if isDw then oc else ci
            (List.range k).foldl (fun accKx kx =>
              let ixSigned : Int := (ox * 1 + kx * d : Nat) - ((pLSub * d : Nat) : Int)
              let xv : UInt16 :=
                if 0 ≤ ixSigned ∧ ixSigned < (win : Int) then
                  let flat := inCh * win + ixSigned.toNat
                  if hFlat : flat < shapeProd xTv.shape then xTv.data ⟨flat, hFlat⟩ else 0x0000
                else 0x0000
              let wFlat := (oc * cinW + ci) * k + kx
              let wv : UInt16 := if hW : wFlat < shapeProd wOnnx.shape then wOnnx.data ⟨wFlat, hW⟩ else 0x0000
              Machine.macAdd accKx (Machine.macProd xv wv)) accCi) acc0
          Machine.q15ToFp16 acc
      }) :
    evalOnnxConv1DDilated fp16Inits env nd = .ok ((nd.outputs[0]!, ySpec) :: env) := by
  have hS1' : (attrs.stride?.getD 1 == 0) = false := by rw [hS1]; rfl
  have hWoutLimB' : ((win + pl + pr - ((k - 1) * attrs.dilation?.getD 1 + 1)) / 1 + 1 == 0 ||
      decide ((win + pl + pr - ((k - 1) * attrs.dilation?.getD 1 + 1)) / 1 + 1 > 65535)) = false := by
    simpa only [hS1] using hWoutLimB
  let ow0 := (win + attrs.stride?.getD 1 - 1) / attrs.stride?.getD 1
  let needed0 := (ow0 - 1) * attrs.stride?.getD 1 + ((k - 1) * attrs.dilation?.getD 1 + 1)
  let padW0 := if needed0 > win then needed0 - win else 0
  have hAP :
      ((attrs.autoPad == "NOTSET") = true ∧ (attrs.pads?.getD (0, 0)).1 = pl ∧ (attrs.pads?.getD (0, 0)).2 = pr) ∨
      ((attrs.autoPad == "NOTSET") = false ∧ attrs.pads?.isSome = false ∧ (attrs.autoPad == "VALID") = true ∧ pl = 0 ∧ pr = 0) ∨
      ((attrs.autoPad == "NOTSET") = false ∧ attrs.pads?.isSome = false ∧ (attrs.autoPad == "VALID") = false ∧
        (attrs.autoPad == "SAME_UPPER") = true ∧ padW0 / 2 = pl ∧ padW0 - padW0 / 2 = pr) ∨
      ((attrs.autoPad == "NOTSET") = false ∧ attrs.pads?.isSome = false ∧ (attrs.autoPad == "VALID") = false ∧
        (attrs.autoPad == "SAME_UPPER") = false ∧ padW0 - padW0 / 2 = pl ∧ padW0 / 2 = pr) := by
    unfold computeDilatedConv1DPads at hPads
    by_cases h1' : (attrs.autoPad == "NOTSET") = true
    · simp only [h1', ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hPads
      exact Or.inl ⟨h1', by rw [hPads], by rw [hPads]⟩
    · have h1F := Bool.eq_false_iff.mpr h1'; simp only [h1F, Bool.false_eq_true, ↓reduceIte] at hPads
      by_cases h2' : attrs.pads?.isSome = true
      · simp [h2'] at hPads
      · have h2F := Bool.eq_false_iff.mpr h2'; simp only [h2F, Bool.false_eq_true, ↓reduceIte] at hPads
        by_cases h3' : (attrs.autoPad == "VALID") = true
        · simp only [h3', ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPads
          exact Or.inr (Or.inl ⟨h1F, h2F, h3', hPads.1.symm, hPads.2.symm⟩)
        · have h3F := Bool.eq_false_iff.mpr h3'; simp only [h3F, Bool.false_eq_true, ↓reduceIte] at hPads
          by_cases h4' : (attrs.autoPad == "SAME_UPPER") = true
          · simp only [h4', ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPads
            exact Or.inr (Or.inr (Or.inl ⟨h1F, h2F, h3F, h4', hPads.1, hPads.2⟩))
          · have h4F := Bool.eq_false_iff.mpr h4'
            simp only [h4F, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPads
            exact Or.inr (Or.inr (Or.inr ⟨h1F, h2F, h3F, h4F, hPads.1, hPads.2⟩))
  subst hYSpecEq
  cases hBn : (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) with
  | none =>
    have hBS := hBSpecNone hBn
    cases hKOpt : attrs.kernelShape? <;>
    · unfold evalOnnxConv1DDilated
      simp only [hIO, hOutNotEmpty, hOutFreshEval, hXOnnx, hWSpecEval, Option.isNone_some, hWOnnx, hBn,
        hAttrs, hDGe2N, hXSh3, hW3, hPosB, hLimB, hKOpt, hGrpB, hS1',
        bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte]
      try (rename_i kA; simp only [hKA kA hKOpt, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte])
      rcases hAP with ⟨hA1, hP1, hP2⟩ | ⟨hA1, hA2, hA3, hV1, hV2⟩ | ⟨hA1, hA2, hA3, hA4, hU1, hU2⟩ | ⟨hA1, hA2, hA3, hA4, hL1, hL2⟩
      · simp only [hA1, ↓reduceIte, hP1, hP2, hS1, hEffGeN, hWoutLimB', Bool.false_eq_true]
        congr 2; congr 1; apply tensorVal_ext_u16 (by simp only [hP1, hP2, hS1])
        intro i _ _; dsimp only; simp only [hBS, Option.map_none, ← hPlEq]
      · simp only [hV1, hV2] at hEffGeN hWoutLimB' hPlEq
        simp only [hA1, hA2, hA3, hS1, hEffGeN, hWoutLimB', Bool.false_eq_true, ↓reduceIte]
        congr 2; congr 1; apply tensorVal_ext_u16 (by simp only [hS1, hV1, hV2])
        intro i _ _; dsimp only; simp only [hV1, hV2, hBS, Option.map_none, ← hPlEq]
      · simp only [hA1, hA2, hA3, hA4, Bool.false_eq_true, ↓reduceIte]; dsimp only [padW0, needed0, ow0] at hU1 hU2
        simp only [hU2]; simp only [hU1]; simp only [hS1, hEffGeN, hWoutLimB', Bool.false_eq_true, ↓reduceIte]
        congr 2; congr 1; apply tensorVal_ext_u16 (by simp only [hU2]; simp only [hU1]; simp only [hS1])
        intro i _ _; dsimp only; simp only [hBS, Option.map_none, ← hPlEq]
      · simp only [hA1, hA2, hA3, hA4, Bool.false_eq_true, ↓reduceIte]; dsimp only [padW0, needed0, ow0] at hL1 hL2
        simp only [hL1]; simp only [hL2]; simp only [hS1, hEffGeN, hWoutLimB', Bool.false_eq_true, ↓reduceIte]
        congr 2; congr 1; apply tensorVal_ext_u16 (by simp only [hL1]; simp only [hL2]; simp only [hS1])
        intro i _ _; dsimp only; simp only [hBS, Option.map_none, ← hPlEq]
  | some bn =>
    obtain ⟨bs, hBS, hBLuE, hBEnvE⟩ := hBSpecEval bn hBn
    cases hKOpt : attrs.kernelShape? <;>
    · unfold evalOnnxConv1DDilated
      simp only [hIO, hOutNotEmpty, hOutFreshEval, hXOnnx, hWSpecEval, Option.isNone_some, hWOnnx, hBn,
        hBLuE, hBEnvE, hAttrs, hDGe2N, hXSh3, hW3, hPosB, hLimB, hKOpt, hGrpB, hBiasOk bs hBS,
        bne_self_eq_false, hS1', bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte]
      try (rename_i kA; simp only [hKA kA hKOpt, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte])
      rcases hAP with ⟨hA1, hP1, hP2⟩ | ⟨hA1, hA2, hA3, hV1, hV2⟩ | ⟨hA1, hA2, hA3, hA4, hU1, hU2⟩ | ⟨hA1, hA2, hA3, hA4, hL1, hL2⟩
      · simp only [hA1, ↓reduceIte, hP1, hP2, hS1, hEffGeN, hWoutLimB', Bool.false_eq_true]
        congr 2; congr 1; apply tensorVal_ext_u16 (by simp only [hP1, hP2, hS1])
        intro i _ _; dsimp only; simp only [hBS, Option.map_some, ← hPlEq, hBiasOk bs hBS]
      · simp only [hV1, hV2] at hEffGeN hWoutLimB' hPlEq
        simp only [hA1, hA2, hA3, hS1, hEffGeN, hWoutLimB', Bool.false_eq_true, ↓reduceIte]
        congr 2; congr 1; apply tensorVal_ext_u16 (by simp only [hS1, hV1, hV2])
        intro i _ _; dsimp only; simp only [hV1, hV2, hBS, Option.map_some, ← hPlEq, hBiasOk bs hBS]
      · simp only [hA1, hA2, hA3, hA4, Bool.false_eq_true, ↓reduceIte]; dsimp only [padW0, needed0, ow0] at hU1 hU2
        simp only [hU2]; simp only [hU1]; simp only [hS1, hEffGeN, hWoutLimB', Bool.false_eq_true, ↓reduceIte]
        congr 2; congr 1; apply tensorVal_ext_u16 (by simp only [hU2]; simp only [hU1]; simp only [hS1])
        intro i _ _; dsimp only; simp only [hBS, Option.map_some, ← hPlEq, hBiasOk bs hBS]
      · simp only [hA1, hA2, hA3, hA4, Bool.false_eq_true, ↓reduceIte]; dsimp only [padW0, needed0, ow0] at hL1 hL2
        simp only [hL1]; simp only [hL2]; simp only [hS1, hEffGeN, hWoutLimB', Bool.false_eq_true, ↓reduceIte]
        congr 2; congr 1; apply tensorVal_ext_u16 (by simp only [hL1]; simp only [hL2]; simp only [hS1])
        intro i _ _; dsimp only; simp only [hBS, Option.map_some, ← hPlEq, hBiasOk bs hBS]


end Vane.Proofs.E2E
