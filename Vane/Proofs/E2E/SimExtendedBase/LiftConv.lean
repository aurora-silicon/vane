module
public import Vane.Spec.OnnxGraphSem
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimExtendedBase
import Vane.Proofs.E2E.SimExtendedBase.Lift

public section

/-!
# Split submodule of `SimExtendedBase`/`SimDenseConvT1D` (Vane/Proofs/E2E/SimExtendedBaseLiftConv.lean)

Content moved verbatim from the original monolithic module.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Spec
open Vane.Proofs.ProofHelpers

private theorem except_ite_else_throw {ε β : Type} {c : Bool} {e : ε}
    {k : Except ε β} {r : β}
    (h : (if c = true then k else throw e) = .ok r) :
    c = true ∧ k = .ok r := by
  cases c with | true => exact ⟨rfl, h⟩ | false => cases h

theorem evalOnnxConv1D_lift {fp16Sub fp16Full : List OnnxInitSpec}
    {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hFp : ∀ nm sp, onnxFp16InitLookup fp16Sub nm = some sp → onnxFp16InitLookup fp16Full nm = some sp)
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hC : evalOnnxConv1D fp16Sub envSub nd = .ok envSub') :
    ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxConv1D fp16Full envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxConv1D at hC ⊢
  ((try dsimp only at hC); obtain ⟨hIO, h5⟩ := except_ite_throw_any hC); ((try dsimp only at h5); obtain ⟨hNe, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨_, h7⟩ := except_ite_throw_any h6)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false :=
    hFrOut _ (by rw [array_toList_singleton hOut]; simp)
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h7 | some x =>
  simp only [hX] at h7
  ((try dsimp only at h7); obtain ⟨hWF, h7b⟩ := except_ite_throw_any h7)
  have hWFf : (onnxFp16InitLookup fp16Full nd.inputs[1]!).isNone = false := by
    cases hW0 : onnxFp16InitLookup fp16Sub nd.inputs[1]! with
    | none => simp [hW0] at hWF
    | some sp => simp [hFp _ _ hW0]
  cases hW : onnxValEnvLookup envSub nd.inputs[1]! with | none => simp [hW] at h7b | some w =>
  simp only [hW] at h7b
  simp only [hIO, hNe, hFr0, hWFf, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hX, hEnv _ _ hW]
  rcases x with ⟨xSh, xData⟩; rcases w with ⟨wSh, wData⟩; dsimp only at h7b ⊢
  cases hBOpt : (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) with
  | none =>
    simp only [hBOpt, except_bind_pure] at h7b ⊢
    ((try dsimp only at h7b); obtain ⟨a, hA, h8⟩ := except_bind_ok h7b); rw [hA]; simp only [except_bind_ok_eq]
    split at h8
    · split at h8
      · split at h8
        · split at h8
          · cases h8; exact ⟨_, rfl, rfl⟩
          · cases h8
        · cases h8
      · obtain ⟨hExt, h8b⟩ := except_ite_else_throw h8
        simp only [hExt, ↓reduceIte]
        exact evalOnnxConv1DExtended_lift h8b
    · cases h8
  | some bn =>
    simp only [hBOpt] at h7b ⊢
    ((try dsimp only at h7b); obtain ⟨hBF, h7c⟩ := except_ite_throw_any h7b)
    have hBFf : (onnxFp16InitLookup fp16Full bn).isNone = false := by
      cases hB0 : onnxFp16InitLookup fp16Sub bn with
      | none => simp [hB0] at hBF
      | some sp => simp [hFp _ _ hB0]
    cases hBv : onnxValEnvLookup envSub bn with
    | none => simp [hBv, throw, MonadExcept.throw, bind, Except.bind] at h7c
    | some b =>
      simp only [hBv, except_bind_pure] at h7c
      simp only [hBFf, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hBv, except_bind_pure]
      ((try dsimp only at h7c); obtain ⟨a, hA, h8⟩ := except_bind_ok h7c); rw [hA]; simp only [except_bind_ok_eq]
      split at h8
      · split at h8
        · split at h8
          · split at h8
            · cases h8; exact ⟨_, rfl, rfl⟩
            · cases h8
          · cases h8
        · obtain ⟨hExt, h8b⟩ := except_ite_else_throw h8
          simp only [hExt, ↓reduceIte]
          exact evalOnnxConv1DExtended_lift h8b
      · cases h8

theorem evalOnnxConvQuant_lift {fp16Sub fp16Full : List OnnxInitSpec}
    {envSub envSub' envFull : OnnxValEnv} {deq : OnnxDeqWeightMap} {nd : OnnxNode}
    (hFp : ∀ nm sp, onnxFp16InitLookup fp16Sub nm = some sp → onnxFp16InitLookup fp16Full nm = some sp)
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hC : evalOnnxConvQuant fp16Sub envSub deq nd = .ok envSub') :
    ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxConvQuant fp16Full envFull deq nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxConvQuant at hC ⊢
  ((try dsimp only at hC); obtain ⟨hIO, h5⟩ := except_ite_throw_any hC); ((try dsimp only at h5); obtain ⟨hNe, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hND, h7⟩ := except_ite_throw_any h6)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false :=
    hFrOut _ (by rw [array_toList_singleton hOut]; simp)
  have hNDf : ((onnxValEnvLookup envFull nd.outputs[0]!).isSome || (onnxDeqWeightLookup deq nd.outputs[0]!).isSome) = false := by
    simp only [Bool.or_eq_false_iff] at hND ⊢; exact ⟨hFr0, hND.2⟩
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h7 | some x =>
  simp only [hX] at h7
  cases hW : onnxDeqWeightLookup deq nd.inputs[1]! with | none => simp [hW] at h7 | some w =>
  simp only [hW] at h7
  simp only [hIO, hNe, hNDf, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hX, hW]
  split at h7
  · rename_i cout cinW kh kw hWSh; simp only [hWSh]
    ((try dsimp only at h7); obtain ⟨hK, h8⟩ := except_ite_throw_any h7); simp only [hK, Bool.false_eq_true, ↓reduceIte]
    cases hBOpt : (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) with
    | none =>
      simp only [hBOpt, except_bind_pure] at h8 ⊢
      ((try dsimp only at h8); obtain ⟨a, hA, h9⟩ := except_bind_ok h8); ((try dsimp only at h9); obtain ⟨rc, hRc, h10⟩ := except_bind_ok h9)
      ((try dsimp only at h10); obtain ⟨h1, h11⟩ := except_ite_throw_any h10); ((try dsimp only at h11); obtain ⟨h2, h12⟩ := except_ite_throw_any h11); ((try dsimp only at h12); obtain ⟨h3, h13⟩ := except_ite_throw_any h12)
      rw [hA]; simp only [except_bind_ok_eq]
      rw [hWSh] at hRc; rw [hRc]; simp only [except_bind_ok_eq, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
      cases hWd : deqEntryToCoreTensorVal cout cinW kh kw w with | none => simp [hWd] at h13 | some wd =>
      simp only [hWd] at h13 ⊢
      cases hEv : evalCoreConvQuantVal rc.kh rc.kw 1 1 rc.pads 1 .none x wd none { shape := rc.outShape.toArray, dtype := .fp16 } with
      | none => simp [hEv] at h13
      | some ys =>
        cases ys with
        | nil => simp [hEv] at h13
        | cons yQ rest =>
          cases rest with
          | nil =>
            simp only [hEv] at h13 ⊢
            cases hU : unliftFp16Tensor? yQ with | none => simp [hU] at h13 | some y =>
            simp only [hU, pure, Except.pure, Except.ok.injEq] at h13 ⊢; exact ⟨y, h13.symm, rfl⟩
          | cons _ _ => simp [hEv] at h13
    | some bn =>
      simp only [hBOpt] at h8 ⊢
      cases hBs : onnxFp16InitLookup fp16Sub bn with
      | none => simp [hBs, throw, MonadExcept.throw, bind, Except.bind] at h8
      | some bSp =>
        simp only [hBs] at h8
        cases hBv : onnxValEnvLookup envSub bn with
        | none => simp [hBv, throw, MonadExcept.throw, bind, Except.bind] at h8
        | some b =>
          simp only [hBv, except_bind_pure] at h8
          simp only [hFp _ _ hBs, hEnv _ _ hBv, except_bind_pure]
          ((try dsimp only at h8); obtain ⟨a, hA, h9⟩ := except_bind_ok h8); ((try dsimp only at h9); obtain ⟨rc, hRc, h10⟩ := except_bind_ok h9)
          ((try dsimp only at h10); obtain ⟨h1, h11⟩ := except_ite_throw_any h10); ((try dsimp only at h11); obtain ⟨h2, h12⟩ := except_ite_throw_any h11); ((try dsimp only at h12); obtain ⟨h3, h13⟩ := except_ite_throw_any h12)
          rw [hA]; simp only [except_bind_ok_eq]
          rw [hWSh] at hRc; rw [hRc]; simp only [except_bind_ok_eq, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
          cases hWd : deqEntryToCoreTensorVal cout cinW kh kw w with | none => simp [hWd] at h13 | some wd =>
          simp only [hWd] at h13 ⊢
          cases hEv : evalCoreConvQuantVal rc.kh rc.kw 1 1 rc.pads 1 .none x wd (some b) { shape := rc.outShape.toArray, dtype := .fp16 } with
          | none => simp [hEv] at h13
          | some ys =>
            cases ys with
            | nil => simp [hEv] at h13
            | cons yQ rest =>
              cases rest with
              | nil =>
                simp only [hEv] at h13 ⊢
                cases hU : unliftFp16Tensor? yQ with | none => simp [hU] at h13 | some y =>
                simp only [hU, pure, Except.pure, Except.ok.injEq] at h13 ⊢; exact ⟨y, h13.symm, rfl⟩
              | cons _ _ => simp [hEv] at h13
  · cases h7

theorem evalOnnxConv2D_lift {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hC : evalOnnxConv2D envSub nd = .ok envSub') :
    ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxConv2D envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxConv2D at hC ⊢
  ((try dsimp only at hC); obtain ⟨hIO, h5⟩ := except_ite_throw_any hC); ((try dsimp only at h5); obtain ⟨hNe, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨_, h7⟩ := except_ite_throw_any h6)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false :=
    hFrOut _ (by rw [array_toList_singleton hOut]; simp)
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h7 | some x =>
  simp only [hX] at h7
  cases hW : onnxValEnvLookup envSub nd.inputs[1]! with | none => simp [hW] at h7 | some w =>
  simp only [hW] at h7
  simp only [hIO, hNe, hFr0, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hX, hEnv _ _ hW]
  cases hBOpt : (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) with
  | none =>
    simp only [hBOpt, except_bind_pure] at h7 ⊢
    ((try dsimp only at h7); obtain ⟨a, hA, h8⟩ := except_bind_ok h7); ((try dsimp only at h8); obtain ⟨rc, hRc, h9⟩ := except_bind_ok h8)
    rw [hA]; simp only [except_bind_ok_eq]
    rw [hRc]; simp only [except_bind_ok_eq]
    cases hEv : evalCoreConvVal rc.kh rc.kw rc.sy rc.sx rc.pads rc.groups .none x w none { shape := rc.outShape.toArray, dtype := .fp16 } with
    | none => simp [hEv] at h9
    | some ys =>
      cases ys with
      | nil => simp [hEv] at h9
      | cons y rest =>
        cases rest with
        | nil => simp only [hEv, pure, Except.pure, Except.ok.injEq] at h9; exact ⟨y, h9.symm, rfl⟩
        | cons _ _ => simp [hEv] at h9
  | some bn =>
    simp only [hBOpt] at h7 ⊢
    cases hBv : onnxValEnvLookup envSub bn with
    | none => simp [hBv, throw, MonadExcept.throw, bind, Except.bind] at h7
    | some b =>
      simp only [hBv, except_bind_pure] at h7
      simp only [hEnv _ _ hBv, except_bind_pure]
      ((try dsimp only at h7); obtain ⟨a, hA, h8⟩ := except_bind_ok h7); ((try dsimp only at h8); obtain ⟨rc, hRc, h9⟩ := except_bind_ok h8)
      rw [hA]; simp only [except_bind_ok_eq]
      rw [hRc]; simp only [except_bind_ok_eq]
      cases hEv : evalCoreConvVal rc.kh rc.kw rc.sy rc.sx rc.pads rc.groups .none x w (some b) { shape := rc.outShape.toArray, dtype := .fp16 } with
      | none => simp [hEv] at h9
      | some ys =>
        cases ys with
        | nil => simp [hEv] at h9
        | cons y rest =>
          cases rest with
          | nil => simp only [hEv, pure, Except.pure, Except.ok.injEq] at h9; exact ⟨y, h9.symm, rfl⟩
          | cons _ _ => simp [hEv] at h9

theorem evalOnnxGemmQuant_lift {fp16Sub fp16Full : List OnnxInitSpec}
    {envSub envSub' envFull : OnnxValEnv} {deq : OnnxDeqWeightMap} {nd : OnnxNode}
    (hFp : ∀ nm sp, onnxFp16InitLookup fp16Sub nm = some sp → onnxFp16InitLookup fp16Full nm = some sp)
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hG : evalOnnxGemmQuant fp16Sub envSub deq nd = .ok envSub') :
    ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxGemmQuant fp16Full envFull deq nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxGemmQuant at hG ⊢
  ((try dsimp only at hG); obtain ⟨hIO, h5⟩ := except_ite_throw_any hG); ((try dsimp only at h5); obtain ⟨_, hAt, h6⟩ := except_bind_ok h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨hND, h8⟩ := except_ite_throw_any h7)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false :=
    hFrOut _ (by rw [array_toList_singleton hOut]; simp)
  have hNDf : ((onnxValEnvLookup envFull nd.outputs[0]!).isSome || (onnxDeqWeightLookup deq nd.outputs[0]!).isSome) = false := by
    simp only [Bool.or_eq_false_iff] at hND ⊢; exact ⟨hFr0, hND.2⟩
  cases hA : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hA] at h8 | some a =>
  simp only [hA] at h8
  cases hB : onnxDeqWeightLookup deq nd.inputs[1]! with | none => simp [hB] at h8 | some b =>
  simp only [hB] at h8
  simp only [hIO, hAt, hNe, hNDf, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hA, hB, bind, Except.bind, pure, Except.pure]
  rcases a with ⟨aSh, aData⟩; rcases b with ⟨bSh, bQ, bW⟩; dsimp only at h8 ⊢
  cases hBOpt : (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) with
  | none =>
    simp only [hBOpt, except_bind_pure] at h8 ⊢
    split at h8
    · ((try dsimp only at h8); obtain ⟨h1, h9⟩ := except_ite_throw_any h8); ((try dsimp only at h9); obtain ⟨h2, h10⟩ := except_ite_throw_any h9); ((try dsimp only at h10); obtain ⟨h3, h11⟩ := except_ite_throw_any h10)
      simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
      split at h11
      · split at h11
        · split at h11
          · rename_i y _; cases h11; exact ⟨y, rfl, rfl⟩
          · cases h11
        · cases h11
      · cases h11
    · cases h8
  | some cn =>
    simp only [hBOpt] at h8 ⊢
    cases hCs : onnxFp16InitLookup fp16Sub cn with
    | none => simp [hCs, throw, MonadExcept.throw, bind, Except.bind] at h8
    | some cSp =>
      simp only [hCs] at h8
      cases hCv : onnxValEnvLookup envSub cn with
      | none => simp [hCv, throw, MonadExcept.throw, bind, Except.bind] at h8
      | some c =>
        simp only [hCv, except_bind_pure] at h8
        simp only [hFp _ _ hCs, hEnv _ _ hCv]
        split at h8
        · ((try dsimp only at h8); obtain ⟨h1, h9⟩ := except_ite_throw_any h8); ((try dsimp only at h9); obtain ⟨h2, h10⟩ := except_ite_throw_any h9); ((try dsimp only at h10); obtain ⟨h3b, h10b⟩ := except_ite_throw_any h10)
          ((try dsimp only at h10b); obtain ⟨h3, h11⟩ := except_ite_throw_any h10b); simp only [h1, h2, h3b, h3, Bool.false_eq_true, ↓reduceIte]
          split at h11
          · split at h11
            · split at h11
              · rename_i y _; cases h11; exact ⟨y, rfl, rfl⟩
              · cases h11
            · cases h11
          · cases h11
        · cases h8

theorem evalOnnxGemm_lift {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hG : evalOnnxGemm envSub nd = .ok envSub') :
    ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxGemm envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxGemm at hG ⊢
  ((try dsimp only at hG); obtain ⟨hIO, h5⟩ := except_ite_throw_any hG)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false :=
    hFrOut _ (by rw [array_toList_singleton hOut]; simp)
  simp only [hIO, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
  cases hGA : parseOnnxGemmAttrs nd.attributes.toList with
  | ok _ =>
    simp only [hGA] at h5 ⊢
    ((try dsimp only at h5); obtain ⟨hNe, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨_, h7⟩ := except_ite_throw_any h6)
    cases hA : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hA] at h7 | some a =>
    simp only [hA] at h7
    cases hB : onnxValEnvLookup envSub nd.inputs[1]! with | none => simp [hB] at h7 | some b =>
    simp only [hB] at h7
    simp only [hNe, hFr0, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hA, hEnv _ _ hB]
    rcases a with ⟨aSh, aData⟩; rcases b with ⟨bSh, bData⟩; dsimp only at h7 ⊢
    cases hBOpt : (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) with
    | none =>
      simp only [hBOpt, except_bind_pure] at h7 ⊢
      split at h7
      · split at h7
        · cases h7
        · rename_i hCin; simp only [hCin]
          ((try dsimp only at h7); obtain ⟨hC2, h8⟩ := except_ite_throw_any h7); simp only [hC2, Bool.false_eq_true, ↓reduceIte]
          split at h8
          · rename_i y hEv; cases h8; exact ⟨y, rfl, by simp [hEv]⟩
          · cases h8
      · cases h7
    | some cn =>
      simp only [hBOpt] at h7 ⊢
      cases hCv : onnxValEnvLookup envSub cn with
      | none => simp [hCv, throw, MonadExcept.throw, bind, Except.bind] at h7
      | some c =>
        simp only [hCv, except_bind_pure] at h7
        simp only [hEnv _ _ hCv]
        split at h7
        · split at h7
          · cases h7
          · rename_i hCin; simp only [hCin]
            ((try dsimp only at h7); obtain ⟨hC2, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨hC3, h9⟩ := except_ite_throw_any h8)
            simp only [hC2, hC3, Bool.false_eq_true, ↓reduceIte]
            split at h9
            · rename_i y hEv; cases h9; exact ⟨y, rfl, by simp [hEv]⟩
            · cases h9
        · cases h7
  | error _ =>
    simp only [hGA] at h5 ⊢
    cases hGM : parseOnnxGemmMode nd.attributes.toList with
    | error _ => simp [hGM] at h5
    | ok mode =>
      simp only [hGM] at h5 ⊢
      cases mode with
      | staticMatVec => simp at h5
      | dynamicMatMul sc =>
        ((try dsimp only at h5); obtain ⟨hNoC, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7)
        cases hA : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hA] at h8 | some a =>
        simp only [hA] at h8
        cases hB : onnxValEnvLookup envSub nd.inputs[1]! with | none => simp [hB] at h8 | some b =>
        simp only [hB] at h8
        simp only [hNoC, hNe, hFr0, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hA, hEnv _ _ hB]
        rcases a with ⟨aSh, aData⟩; rcases b with ⟨bSh, bData⟩; dsimp only at h8 ⊢
        split at h8
        · split at h8
          · rename_i hGuard; simp only [hGuard, ↓reduceDIte]
            split at h8
            · rename_i y3 hEv; rw [hEv]; dsimp only
              split at h8
              · rename_i hYSh; cases h8
                exact ⟨_, rfl, by simp [hYSh]⟩
              · cases h8
            · cases h8
          · cases h8
        · cases h8


end Vane.Proofs.E2E
