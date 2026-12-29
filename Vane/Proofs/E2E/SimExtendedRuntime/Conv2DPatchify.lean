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
    obtain ⟨_, h1⟩ := except_ite_throw_any hEv
    obtain ⟨_, h2⟩ := except_ite_throw_any h1
    obtain ⟨_, h3⟩ := except_ite_throw_any h2
    rw [hX, hW] at h3
    have hAfterB : ∀ (b? : Option (TensorVal UInt16)),
        (do
          let attrs ← parseOnnxConvAttrs nd.attributes.toList
          let rc ← resolveOnnxConv attrs x.shape w.shape (Option.map TensorVal.shape b?)
          match evalCoreConvVal rc.kh rc.kw rc.sy rc.sx rc.pads rc.groups .none x w b? { shape := rc.outShape.toArray } with
          | some [y] => pure ((nd.outputs[0]!, y) :: env)
          | _ => throw s!"evalOnnxNode: Conv evaluation failed for geometry {x.shape} * {w.shape} -> {rc.outShape}") = .ok env' →
        False := by
      intro b? h4
      rw [hAttrs] at h4; rw [except_bind_ok_eq] at h4
      obtain ⟨rc, hRc, _⟩ := except_bind_ok h4
      unfold resolveOnnxConv at hRc
      rw [hXSh, hWSh] at hRc
      have hGeomNone : ∀ inD outD pt pl pb pr g,
          checkCoreConvGeom? inD outD kh kw (attrs.strides?.getD (1, 1)).1 (attrs.strides?.getD (1, 1)).2
            #[pt, pl, pb, pr] g = none := by
        intro inD outD pt pl pb pr g
        unfold checkCoreConvGeom?
        rw [hStr]
        have hS1 : (kh == 1) = false := beq_false_of_ne (by omega)
        have hS2 : (kh == 2) = false := beq_false_of_ne (by omega)
        simp [hS1, hS2]
      obtain ⟨_, hR1⟩ := except_ite_throw_any hRc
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
        obtain ⟨_, hG1⟩ := except_ite_throw_any hG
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
            obtain ⟨_, hP1⟩ := except_ite_throw_any hP
            cases hInD : logicalToDims? [1, cin, hin, win] with
            | none => simp [hInD] at hP1
            | some inD =>
              rw [hInD] at hP1
              cases hOutD : logicalToDims? [1, cout, (hin + pt + pb - kh) / (attrs.strides?.getD (1, 1)).1 + 1, (win + pl + pr - kw) / (attrs.strides?.getD (1, 1)).2 + 1] with
              | none => simp [hOutD] at hP1
              | some outD =>
                simp only [hOutD, hGeomNone inD outD pt pl pb pr (attrs.group?.getD 1)] at hP1
                cases hP1
          by_cases hNS : (attrs.autoPad == "NOTSET") = true
          · simp only [hNS, ↓reduceIte] at hB
            obtain ⟨pP, _, hP⟩ := except_bind_ok hB; rcases pP with ⟨pt, pl, pb, pr⟩
            exact hAfterPads pt pl pb pr hP
          · simp only [Bool.eq_false_iff.mpr hNS, Bool.false_eq_true, ↓reduceIte] at hB
            by_cases hPS : attrs.pads?.isSome = true
            · simp only [hPS, ↓reduceIte, bind, Except.bind] at hB; cases hB
            · simp only [Bool.eq_false_iff.mpr hPS, Bool.false_eq_true, ↓reduceIte] at hB
              by_cases hV : (attrs.autoPad == "VALID") = true
              · simp only [hV, ↓reduceIte] at hB
                obtain ⟨pP, _, hP⟩ := except_bind_ok hB; rcases pP with ⟨pt, pl, pb, pr⟩
                exact hAfterPads pt pl pb pr hP
              · simp only [Bool.eq_false_iff.mpr hV, Bool.false_eq_true, ↓reduceIte] at hB
                by_cases hSU : (attrs.autoPad == "SAME_UPPER") = true
                · simp only [hSU, ↓reduceIte] at hB
                  obtain ⟨pP, _, hP⟩ := except_bind_ok hB; rcases pP with ⟨pt, pl, pb, pr⟩
                  exact hAfterPads pt pl pb pr hP
                · simp only [Bool.eq_false_iff.mpr hSU, Bool.false_eq_true, ↓reduceIte] at hB
                  obtain ⟨pP, _, hP⟩ := except_bind_ok hB; rcases pP with ⟨pt, pl, pb, pr⟩
                  exact hAfterPads pt pl pb pr hP
        cases hBO : Option.map TensorVal.shape b? with
        | none => rw [hBO] at hG1; exact hAfterBias hG1
        | some bSh =>
          rw [hBO] at hG1
          obtain ⟨_, hG2⟩ := except_ite_throw_any hG1
          exact hAfterBias hG2
      cases hKS : attrs.kernelShape? with
      | none => rw [hKS] at hR1; exact hAfterK hR1
      | some ks =>
        rcases ks with ⟨khA, kwA⟩
        rw [hKS] at hR1
        obtain ⟨_, hR2⟩ := except_ite_throw_any hR1
        exact hAfterK hR2
    by_cases hBias : (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true
    · simp only [hBias, ↓reduceIte] at h3
      cases hBLu : onnxValEnvLookup env nd.inputs[2]! with
      | none => simp [hBLu, bind, Except.bind] at h3
      | some b =>
        rw [hBLu] at h3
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
  rcases w with ⟨wSh, wData⟩; subst hWSh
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
  obtain ⟨hIO, h1⟩ := except_ite_throw_any hStep
  obtain ⟨⟨xVid, xShape⟩, hXAct, h2⟩ := except_bind_ok h1
  have hOut1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hOutProp := hOutProps nd.outputs[0]! (by rw [array_toList_singleton hOut1]; simp)
  have hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
    (isNameBoundInState_false_parts hOutProp.2).1
  cases hWLu : lookupStaticFp16TensorVal? st nd.inputs[1]! with
  | none => simp [hWLu] at h2
  | some wTv =>
    rw [hWLu] at h2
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
      | none => rw [hOpt] at h2; obtain ⟨_, hEqB, h3⟩ := except_bind_ok h2; cases hEqB; exact ⟨none, rfl, h3⟩
      | some bn =>
        rw [hOpt] at h2
        obtain ⟨pB, hBC, h3⟩ := except_bind_ok h2
        rcases pB with ⟨bVid, bShape⟩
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
      obtain ⟨hDimNz, h5⟩ := except_ite_throw_any h4
      have hKSspec : (match attrs.kernelShape? with
          | some (khA, kwA) => if (khA != kh || kwA != kw) = true then throw s!"evalOnnxNode: Conv kernel_shape [{khA}, {kwA}] != weight spatial dims [{kh}, {kw}]" else pure ()
          | none => pure ()) = Except.ok () := by
        cases hKS : attrs.kernelShape? with
        | none => rfl
        | some p =>
          rcases p with ⟨khA, kwA⟩
          have h5' := h5; rw [hKS] at h5'
          have hKNe := (except_ite_throw_any h5').1
          simp only [hKNe, Bool.false_eq_true, ↓reduceIte]; rfl
      have h6 := by
        cases hKS : attrs.kernelShape? with
        | none => rw [hKS] at h5; exact h5
        | some p => rcases p with ⟨khA, kwA⟩; rw [hKS] at h5; exact (except_ite_throw_any h5).2
      obtain ⟨hGrp, h7⟩ := except_ite_throw_any h6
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
          obtain ⟨hF, hk⟩ := except_ite_throw_any hM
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
      obtain ⟨hStrEq, h9⟩ := except_ite_throw_any h8
      cases hM : patchifyStagesOfKernel? kh with
      | none => rw [hM] at h9; cases h9
      | some m =>
        rw [hM] at h9
        obtain ⟨hDiv, h10⟩ := except_ite_throw_any h9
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
            rcases pPad with ⟨pt, pl, pb, pr⟩
            exact ⟨pt, pl, pb, pr, hEqP, h11⟩
          · have hNSF := Bool.eq_false_iff.mpr hNS
            simp only [hNSF, Bool.false_eq_true, ↓reduceIte] at h10 ⊢
            by_cases hPS : attrs.pads?.isSome = true
            · simp only [hPS, ↓reduceIte, bind, Except.bind] at h10; cases h10
            · have hPSF := Bool.eq_false_iff.mpr hPS
              simp only [hPSF, Bool.false_eq_true, ↓reduceIte] at h10 ⊢
              obtain ⟨pPad, hEqP, h11⟩ := except_bind_ok h10
              rcases pPad with ⟨pt, pl, pb, pr⟩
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
                have h5' := h5; rw [hK] at h5'
                exact (except_ite_throw_any h5').1)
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
