module

import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimExtendedBase
import Vane.Proofs.E2E.SimExtendedRuntime.State
import Vane.Proofs.E2E.SimTensorOpsHelpers.Const
import Vane.Proofs.E2E.SimExtendedHelpers
public import Vane.Proofs.E2E.SimExtendedOps.Core

public section

/-!
# SimExtendedRuntime.Conv2DPatchify (`Vane.Proofs.E2E.SimExtendedRuntime.Conv2DPatchify`)

Power-of-two patchify 2D `Conv` simulation (`lowerConv2DPatchify_sim`), split from `SimExtendedRuntime`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 6. `lowerConv2DPatchify_sim`
-- ============================================================================

private theorem have_elim {α β : Type} {a : α} {f : α → β} {r : β}
    (h : (have x := a; f x) = r) : f a = r := h

private theorem ite_bool_false_eq {α : Type} {c : Bool} {a b r : α}
    (hc : c = false) (hb : b = r) : (if c = true then a else b) = r := by rw [hc]; exact hb

private theorem except_ite_branch_ok {ε α : Type} {c : Bool} {t e : Except ε α} {r : α} {P : Prop}
    (h : (if c = true then t else e) = .ok r)
    (ht : t = .ok r → P) (he : e = .ok r → P) : P := by
  cases c with | true => exact ht h | false => exact he h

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
    have h1 := (except_ite_throw_any hEv).2; clear hEv; dsimp -zeta only at h1
    have h2 := (except_ite_throw_any (have_elim (have_elim (have_elim (have_elim h1))))).2; clear h1; dsimp -zeta only at h2
    have h3 := (except_ite_throw_any h2).2; clear h2; dsimp -zeta only at h3
    rw [hX] at h3; dsimp -zeta only at h3
    rw [hW] at h3; dsimp -zeta only at h3
    extract_lets -underBinder +onlyGivenNames jpB at h3
    have ⟨b?, h4⟩ : ∃ b?, jpB b? = .ok env' := by
      clear_value jpB
      cases hOpt : (if (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true then some nd.inputs[2]! else none) with
      | none => rw [hOpt] at h3; exact ⟨none, except_bind_pure_ok h3⟩
      | some bn =>
        rw [hOpt] at h3; dsimp -zeta only at h3
        cases hBL : onnxValEnvLookup env bn with
        | none => rw [hBL] at h3; cases h3
        | some b => rw [hBL] at h3; exact ⟨some b, except_bind_pure_ok h3⟩
    clear h3; dsimp -zeta only [jpB] at h4; clear jpB
    rw [hAttrs, except_bind_ok_eq] at h4
    obtain ⟨rc, hRc, _⟩ := except_bind_ok h4; clear h4
    unfold resolveOnnxConv at hRc
    rw [hXSh, hWSh] at hRc; dsimp -zeta only at hRc
    have hR1 := (except_ite_throw_any hRc).2; clear hRc; dsimp -zeta only at hR1
    extract_lets -underBinder +onlyGivenNames jpK at hR1
    have hR2 : jpK () = .ok rc := by
      clear_value jpK
      cases hKS : attrs.kernelShape? with
      | none => rw [hKS] at hR1; exact hR1
      | some p => rcases p with ⟨khA, kwA⟩; rw [hKS] at hR1; exact (except_ite_throw_any hR1).2
    clear hR1; dsimp -zeta only [jpK] at hR2; clear jpK
    have hR3 := (except_ite_throw_any (have_elim hR2)).2; clear hR2; dsimp -zeta only at hR3
    extract_lets -underBinder +onlyGivenNames jpBi at hR3
    have hR4 : jpBi () = .ok rc := by
      clear_value jpBi
      cases hBO : Option.map TensorVal.shape b? with
      | none => rw [hBO] at hR3; exact hR3
      | some bSh => rw [hBO] at hR3; exact (except_ite_throw_any hR3).2
    clear hR3; dsimp -zeta only [jpBi] at hR4; clear jpBi
    extract_lets -underBinder +onlyGivenNames jpPad at hR4
    have ⟨⟨pt, pl, pb, pr⟩, hP⟩ : ∃ p, jpPad p = .ok rc := by
      clear_value jpPad
      refine except_ite_branch_ok hR4 (fun hT => ⟨_, except_bind_pure_ok hT⟩) fun hF => ?_
      refine except_ite_branch_ok hF (fun hErr => by cases hErr) fun hF2 => ?_
      refine except_ite_branch_ok hF2 (fun hV => ⟨_, except_bind_pure_ok hV⟩) fun hF3 => ?_
      replace hF3 := have_elim (have_elim (have_elim (have_elim hF3)))
      refine except_ite_branch_ok hF3
        (fun hSU => ⟨_, except_bind_pure_ok (have_elim (have_elim hSU))⟩)
        (fun hSL => ⟨_, except_bind_pure_ok (have_elim (have_elim hSL))⟩)
    clear hR4; dsimp -zeta only [jpPad] at hP; clear jpPad
    have hP1 := (except_ite_throw_any hP).2; clear hP; dsimp -zeta only at hP1
    replace hP1 := have_elim (have_elim (have_elim (have_elim hP1)))
    cases hInD : logicalToDims? [1, cin, hin, win] with
    | none => rw [hInD] at hP1; cases hP1
    | some inD =>
      rw [hInD] at hP1; dsimp -zeta only at hP1
      cases hOutD : logicalToDims? [1, cout, (hin + pt + pb - kh) / (attrs.strides?.getD (1, 1)).1 + 1,
          (win + pl + pr - kw) / (attrs.strides?.getD (1, 1)).2 + 1] with
      | none => rw [hOutD] at hP1; cases hP1
      | some outD =>
        rw [hOutD] at hP1; dsimp -zeta only at hP1
        have hGeomNone : checkCoreConvGeom? inD outD kh kw
            (attrs.strides?.getD (1, 1)).1 (attrs.strides?.getD (1, 1)).2
            #[pt, pl, pb, pr] (attrs.group?.getD 1) = none := by
          unfold checkCoreConvGeom?; rw [hStr]
          have hS1 : (kh == 1) = false := beq_false_of_ne (by omega)
          have hS2 : (kh == 2) = false := beq_false_of_ne (by omega)
          simp [hS1, hS2]
        rw [hGeomNone] at hP1; cases hP1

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
  rcases w with ⟨wSh, wData⟩; subst hWSh
  unfold evalOnnxConv2DPatchify
  refine ite_bool_false_eq hIO ?_; dsimp -zeta only
  refine ite_bool_false_eq hOutNe ?_; dsimp -zeta only
  refine ite_bool_false_eq (by rw [hFresh]; rfl) ?_; dsimp -zeta only
  rw [hOnnxX]; dsimp -zeta only
  rw [hOnnxW]; dsimp -zeta only
  extract_lets -underBinder +onlyGivenNames jpB
  have hTailB : jpB tvB? = .ok ((nd.outputs[0]!, yFinal) :: env) := by
    dsimp -zeta only [jpB]; clear jpB
    refine except_bind_eq_ok hAttrs ?_
    rcases x with ⟨xSh, xData⟩; subst hXSh; dsimp -zeta only
    refine ite_bool_false_eq hDimNz ?_; dsimp -zeta only
    extract_lets -underBinder +onlyGivenNames jpK
    have hTailK : jpK () = .ok ((nd.outputs[0]!, yFinal) :: env) := by
      dsimp -zeta only [jpK]; clear jpK
      refine ite_bool_false_eq hGrp ?_; dsimp -zeta only
      extract_lets -underBinder +onlyGivenNames jpBi
      have hTailBi : jpBi () = .ok ((nd.outputs[0]!, yFinal) :: env) := by
        dsimp -zeta only [jpBi]; clear jpBi
        refine ite_bool_false_eq hStr ?_; dsimp -zeta only
        rw [hM]; dsimp -zeta only
        refine ite_bool_false_eq hDiv ?_; dsimp -zeta only
        extract_lets -underBinder +onlyGivenNames jpPad
        have hTailPad : jpPad (pt, pl, pb, pr) = .ok ((nd.outputs[0]!, yFinal) :: env) := by
          dsimp -zeta only [jpPad]; clear jpPad
          refine ite_bool_false_eq hPadsZero ?_; dsimp -zeta only
          refine ite_bool_false_eq hChMax ?_; dsimp -zeta only
          rw [dite_eq_left hWPos]
          refine except_bind_eq_ok hRunPack ?_
          dsimp only; rw [hFinalConv]; rfl
        clear_value jpPad
        by_cases hNS : (attrs.autoPad == "NOTSET") = true
        · rw [ite_eq_left hNS] at hPads ⊢
          have hEq : attrs.pads?.getD (0, 0, 0, 0) = (pt, pl, pb, pr) := Except.ok.inj hPads
          rw [hEq]; exact hTailPad
        · have hNSF := Bool.eq_false_iff.mpr hNS
          simp only [hNSF, Bool.false_eq_true, ↓reduceIte] at hPads ⊢
          by_cases hPS : attrs.pads?.isSome = true
          · rw [ite_eq_left hPS] at hPads; cases hPads
          · have hPSF := Bool.eq_false_iff.mpr hPS
            simp only [hPSF, Bool.false_eq_true, ↓reduceIte] at hPads ⊢
            cases hPads; exact hTailPad
      clear_value jpBi
      cases tvB? with
      | none => exact hTailBi
      | some b =>
        have hBShB : (b.shape != [cout]) = false := by rw [hBSh b rfl]; simp
        exact ite_bool_false_eq hBShB hTailBi
    clear_value jpK
    cases hK : attrs.kernelShape? with
    | none => exact hTailK
    | some p =>
      rcases p with ⟨khA, kwA⟩
      exact ite_bool_false_eq (hKS khA kwA hK) hTailK
  clear_value jpB
  cases hOpt : (if (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true then some nd.inputs[2]! else none) with
  | none => rw [hOpt] at hBSpec; cases hBSpec; exact hTailB
  | some bn =>
    rw [hOpt] at hBSpec; dsimp -zeta only at hBSpec
    cases hBL : onnxValEnvLookup env bn with
    | none => rw [hBL] at hBSpec; cases hBSpec
    | some b => rw [hBL] at hBSpec; cases hBSpec; dsimp -zeta only; rw [hBL]; exact hTailB

private theorem lowerConv2DPatchify_inv {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    (hStep : lowerConv2DPatchify st nd = .ok (st', nds)) :
    ∃ (xVid : ValueId) (wTv : TensorVal UInt16) (bInfo? : Option (ValueId × List Nat))
      (attrs : OnnxConvAttrs) (cin hin win cout cinW kh kw m pt pl pb pr : Nat)
      (hWPos : 0 < shapeProd wTv.shape) (nv1 packedVid : ValueId) (cE hE wE : Nat)
      (packNds : List (IRNode CoreOp)),
      ((nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1) = false ∧
      lookupActivation "Conv" st.mp nd.inputs[0]! = .ok (xVid, [1, cin, hin, win]) ∧
      lookupStaticFp16TensorVal? st nd.inputs[1]! = some wTv ∧
      wTv.shape = [cout, cinW, kh, kw] ∧
      (match optionalInputName nd with
        | none => (pure none : Except String (Option (ValueId × List Nat)))
        | some bn => lookupConstTensor "Conv" st.mp bn >>= fun p => pure (some p)) = .ok bInfo? ∧
      parseOnnxConvAttrs nd.attributes.toList = .ok attrs ∧
      (cin == 0 || hin == 0 || win == 0 || cout == 0 || cinW == 0) = false ∧
      (∀ khA kwA, attrs.kernelShape? = some (khA, kwA) → (khA != kh || kwA != kw) = false) ∧
      (attrs.group?.getD 1 != 1 || cinW != cin) = false ∧
      (∀ bVid bSh, bInfo? = some (bVid, bSh) → (bSh != [cout]) = false) ∧
      (kh != kw || (attrs.strides?.getD (1, 1)).1 != kh || (attrs.strides?.getD (1, 1)).2 != kh) = false ∧
      patchifyStagesOfKernel? kh = some m ∧
      (hin % kh != 0 || win % kw != 0) = false ∧
      (if attrs.autoPad == "NOTSET" then pure (attrs.pads?.getD (0, 0, 0, 0))
       else if attrs.pads?.isSome then throw s!"lowerOnnxToCore: Conv cannot specify both auto_pad and explicit pads"
       else pure (0, 0, 0, 0) : Except String (Nat × Nat × Nat × Nat)) = .ok (pt, pl, pb, pr) ∧
      (pt != 0 || pl != 0 || pb != 0 || pr != 0) = false ∧
      (decide (cin * (4 ^ (m - 1)) > 65535) || decide (cout > 65535)) = false ∧
      emitPatchifyPackStages (if nd.name.isEmpty then nd.outputs[0]! else nd.name) (m - 1) xVid cin hin win st.nextVid =
        .ok (nv1, packedVid, cE, hE, wE, packNds) ∧
      st' = { st with nextVid := nv1 + 2, mp := (nd.outputs[0]!, nv1 + 1, [1, cout, hin / kh, win / kw], false) :: st.mp } ∧
      (let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
       let wFinal := mkPatchifyFinalWeight (m - 1) cout cin kh wTv hWPos
       let wfWords := Array.ofFn (n := shapeProd wFinal.shape) fun idx => wFinal.data idx
       let wfBytes := f16WordsToBytes wfWords
       let wfNd : IRNode CoreOp := {
         name := s!"{baseName}_wfinal"
         op := .const (.fp16 wfBytes)
         inputs := #[]
         outputs := #[(nv1, { shape := #[cout, cin * (4 ^ (m - 1)), 2, 2], dtype := .fp16 })]
       }
       let inHasB := match bInfo? with | some (bVid, _) => (#[packedVid, nv1, bVid], true) | none => (#[packedVid, nv1], false)
       let finalNd : IRNode CoreOp := {
         name := baseName
         op := .conv 2 2 2 2 #[0, 0, 0, 0] 1 inHasB.2 .none
         inputs := inHasB.1
         outputs := #[(nv1 + 1, { shape := #[1, cout, hin / kh, win / kw], dtype := .fp16 })]
       }
       nds = packNds ++ [wfNd, finalNd]) := by
  unfold lowerConv2DPatchify at hStep
  obtain ⟨hIO, h1⟩ := except_ite_throw_any hStep; clear hStep; dsimp -zeta only at h1
  obtain ⟨⟨xVid, xShape⟩, hXAct, h2⟩ := except_bind_ok (have_elim (have_elim (have_elim (have_elim h1)))); clear h1
  cases hWLu : lookupStaticFp16TensorVal? st nd.inputs[1]! with | none => rw [hWLu] at h2; cases h2 | some wTv =>
  rw [hWLu] at h2; dsimp -zeta only at h2
  extract_lets -underBinder +onlyGivenNames jpB at h2
  have ⟨bInfo?, hBRes, h3⟩ : ∃ bInfo?,
      (match optionalInputName nd with
        | none => (pure none : Except String (Option (ValueId × List Nat)))
        | some bn => lookupConstTensor "Conv" st.mp bn >>= fun p => pure (some p)) = .ok bInfo? ∧
      jpB bInfo? = .ok (st', nds) := by
    clear_value jpB
    cases hOpt : optionalInputName nd with
    | none => rw [hOpt] at h2; exact ⟨none, rfl, except_bind_pure_ok h2⟩
    | some bn =>
      rw [hOpt] at h2; obtain ⟨⟨bVid, bShape⟩, hBC, h3⟩ := except_bind_ok h2
      exact ⟨some (bVid, bShape), by simp [hBC]; rfl, except_bind_pure_ok h3⟩
  clear h2; dsimp -zeta only [jpB] at h3; clear jpB
  obtain ⟨attrs, hAttrs, h4⟩ := except_bind_ok h3; clear h3
  rcases wTv with ⟨wSh, wData⟩; dsimp -zeta only at h4
  split at h4
  · rename_i cin hin win cout cinW kh kw
    obtain ⟨hDimNz, h5⟩ := except_ite_throw_any h4; clear h4; dsimp -zeta only at h5
    extract_lets -underBinder +onlyGivenNames jpK at h5
    have ⟨hKS, h6⟩ : (∀ khA kwA, attrs.kernelShape? = some (khA, kwA) → (khA != kh || kwA != kw) = false) ∧
        jpK () = .ok (st', nds) := by
      clear_value jpK
      cases hK : attrs.kernelShape? with
      | none => rw [hK] at h5; exact ⟨(fun _ _ h => by cases h), h5⟩
      | some p =>
        rcases p with ⟨khA, kwA⟩; rw [hK] at h5
        obtain ⟨hKNe, h6⟩ := except_ite_throw_any h5
        exact ⟨(fun _ _ h => by cases h; exact hKNe), h6⟩
    clear h5; dsimp -zeta only [jpK] at h6; clear jpK
    obtain ⟨hGrp, h7⟩ := except_ite_throw_any (have_elim h6); clear h6; dsimp -zeta only at h7
    extract_lets -underBinder +onlyGivenNames jpBi at h7
    have ⟨hBAll, h8⟩ : (∀ bVid bSh, bInfo? = some (bVid, bSh) → (bSh != [cout]) = false) ∧
        jpBi () = .ok (st', nds) := by
      clear_value jpBi
      cases bInfo? with
      | none => exact ⟨(fun _ _ h => by cases h), h7⟩
      | some p =>
        rcases p with ⟨bVid, bSh⟩
        obtain ⟨hBF, h8⟩ := except_ite_throw_any h7
        exact ⟨(fun _ _ h => by cases h; exact hBF), h8⟩
    clear h7; dsimp -zeta only [jpBi] at h8; clear jpBi
    obtain ⟨hStrEq, h9⟩ := except_ite_throw_any (have_elim h8); clear h8; dsimp -zeta only at h9
    cases hM : patchifyStagesOfKernel? kh with | none => rw [hM] at h9; cases h9 | some m =>
    rw [hM] at h9; dsimp -zeta only at h9
    obtain ⟨hDiv, h10⟩ := except_ite_throw_any h9; clear h9; dsimp -zeta only at h10
    extract_lets -underBinder +onlyGivenNames jpPad at h10
    have ⟨pt, pl, pb, pr, hPadsRes, h11⟩ : ∃ pt pl pb pr,
        (if attrs.autoPad == "NOTSET" then pure (attrs.pads?.getD (0, 0, 0, 0))
         else if attrs.pads?.isSome then throw s!"lowerOnnxToCore: Conv cannot specify both auto_pad and explicit pads"
         else pure (0, 0, 0, 0) : Except String (Nat × Nat × Nat × Nat)) = .ok (pt, pl, pb, pr) ∧
        jpPad (pt, pl, pb, pr) = .ok (st', nds) := by
      clear_value jpPad
      by_cases hNS : (attrs.autoPad == "NOTSET") = true
      · rw [ite_eq_left hNS] at h10 ⊢
        rcases hEq : attrs.pads?.getD (0, 0, 0, 0) with ⟨pt, pl, pb, pr⟩
        rw [hEq] at h10; exact ⟨pt, pl, pb, pr, rfl, except_bind_pure_ok h10⟩
      · have hNSF := Bool.eq_false_iff.mpr hNS
        simp only [hNSF, Bool.false_eq_true, ↓reduceIte] at h10 ⊢
        by_cases hPS : attrs.pads?.isSome = true
        · rw [ite_eq_left hPS] at h10; cases h10
        · have hPSF := Bool.eq_false_iff.mpr hPS
          simp only [hPSF, Bool.false_eq_true, ↓reduceIte] at h10 ⊢
          exact ⟨0, 0, 0, 0, rfl, except_bind_pure_ok h10⟩
    clear h10; dsimp -zeta only [jpPad] at h11; clear jpPad
    obtain ⟨hPadsZero, h12⟩ := except_ite_throw_any h11; clear h11; dsimp -zeta only at h12
    obtain ⟨hChMax, h13⟩ := except_ite_throw_any (have_elim (have_elim h12)); clear h12; dsimp -zeta only at h13
    split at h13
    · rename_i hWPos
      obtain ⟨⟨nv1, packedVid, cE, hE, wE, packNds⟩, hEmPack, hPure⟩ := except_bind_ok (have_elim h13)
      rcases Prod.mk.inj (except_pure_ok hPure) with ⟨rfl, rfl⟩
      exact ⟨xVid, ⟨[cout, cinW, kh, kw], wData⟩, bInfo?, attrs, cin, hin, win, cout, cinW, kh, kw,
        m, pt, pl, pb, pr, hWPos, nv1, packedVid, cE, hE, wE, packNds,
        hIO, hXAct, rfl, rfl, hBRes, hAttrs, hDimNz, hKS, hGrp, hBAll, hStrEq, hM, hDiv,
        hPadsRes, hPadsZero, hChMax, hEmPack, rfl, rfl⟩
    · cases h13
  · cases h4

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
  obtain ⟨xVid, wTv, bInfo?, attrs, cin, hin, win, cout, cinW, kh, kw, m, pt, pl, pb, pr,
    hWPos, nv1, packedVid, cE, hE, wE, packNds,
    hIO, hXAct, hWLu, hWSh, hBRes, hAttrs, hDimNz, hKS, hGrp, hBAll, hStrEq, hM, hDiv,
    hPadsRes, hPadsZero, hChMax, hEmPack, rfl, rfl⟩ := lowerConv2DPatchify_inv hStep
  have hOut1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hOutProp := hOutProps nd.outputs[0]! (by rw [array_toList_singleton hOut1]; simp)
  have hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
    (isNameBoundInState_false_parts hOutProp.2).1
  have hOnnxW := hRel.lookupStaticFp16TensorVal_eq hWLu
  have hLuX := lookupActivation_ok hXAct
  obtain ⟨hXLt, tvX, hOnnxX, hCoreX, hTvXSh, hXDimsFn⟩ := hRel.mpValid nd.inputs[0]! xVid [1, cin, hin, win] false hLuX
  simp only [Bool.false_eq_true, ↓reduceIte] at hCoreX
  -- Bias check
  have ⟨tvB?, hBSpec, hBShOk, hBCoreOk⟩ : ∃ tvB? : Option (TensorVal UInt16),
      (match optionalInputName nd with
       | none => pure none
       | some bn => match onnxValEnvLookup evalSt.env bn with | some b => pure (some b) | none => throw s!"evalOnnxNode: unknown Conv bias tensor '{bn}'") = Except.ok tvB? ∧
      (∀ b, tvB? = some b → b.shape = [cout]) ∧
      (match (generalizing := false) bInfo?, tvB? with
       | none, none => True
       | some (bVid, _), some b => bVid < st.nextVid ∧ envCore bVid = some (liftFp16Tensor b)
       | _, _ => False) := by
    cases hOpt : optionalInputName nd with
    | none =>
      rw [hOpt] at hBRes; cases hBRes
      exact ⟨none, rfl, (fun _ h => by cases h), trivial⟩
    | some bn =>
      rw [hOpt] at hBRes
      obtain ⟨⟨bVid, bSh⟩, hBC, hP⟩ := except_bind_ok hBRes; cases hP
      obtain ⟨hBLt, tvB, hOnnxB, hCoreB, hTvBSh, _⟩ := hRel.mpValid bn bVid bSh true (lookupConstTensor_ok hBC)
      simp only [↓reduceIte] at hCoreB
      have hBShEq : bSh = [cout] := by simpa [bne_eq_false_iff_eq] using hBAll bVid bSh rfl
      exact ⟨some tvB, by simp [hOnnxB]; rfl, (fun b hb => by cases hb; exact hTvBSh.trans hBShEq), ⟨hBLt, hCoreB⟩⟩
  -- Basic bounds
  obtain ⟨dX, hDXOnnx⟩ := Option.isSome_iff_exists.mp (hXDimsFn rfl)
  have hXBounds : 0 < cin ∧ 0 < hin ∧ 0 < win := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hDimNz; omega
  have hKW : kh = kw ∧ (attrs.strides?.getD (1, 1)).1 = kh ∧ (attrs.strides?.getD (1, 1)).2 = kh := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hStrEq; exact ⟨hStrEq.1.1, hStrEq.1.2, hStrEq.2⟩
  have hCoutPos : 0 < cout := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hDimNz; omega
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
  let wFinal := mkPatchifyFinalWeight (m - 1) cout cin kh wTv hWPos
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
  obtain ⟨_, hC2DErr⟩ := evalOnnxConv2D_err_of_patchify_stride hOnnxX hOnnxW hTvXSh hWSh hAttrs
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
      hTvXSh hWSh hDimNz hKS hGrp hBShOk hStrEq hM hDiv hPadsSpec hPadsZero hChMax hWPos hRunPack hFinalConv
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

end Vane.Proofs.E2E
