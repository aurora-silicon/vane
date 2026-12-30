module

import all Vane.Frontend.Lower
import Vane.Proofs.E2E.SimQuant
import Vane.Proofs.ProofHelpers
public import Vane.Proofs.E2E.SimConv1DSplit.Conv1D
import Vane.Proofs.E2E.SimExtendedBase
import Vane.Proofs.E2E.SimConv1DSplit.SplitHelpers
import Vane.Proofs.E2E.SimConv1DSplit.UnsqueezeHelpers
import Vane.Proofs.E2E.SimConv1DSplit.PadHelpers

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
-- 0. Lightweight root-only peelers and node-evaluation helpers
-- ============================================================================

private theorem have_elim {α β : Type} {a : α} {f : α → β} {r : β} {P : Prop}
    (hk : f a = r → P) : (have x := a; f x) = r → P := hk

private theorem except_throw_cps {ε α β : Type} {e : ε} {k : α → Except ε β} {r : β} {P : Prop} :
    (throw e >>= k) = .ok r → P :=
  fun h => nomatch h

private theorem except_ite_throw_jp {ε β : Type} {c : Bool} {e : ε}
    {k : Unit → Except ε β} {r : β} {P : Prop}
    (hk : c = false → k () = .ok r → P) :
    (have __do_jp := k; if c = true then (throw e : Except ε Unit) >>= __do_jp else __do_jp ()) = .ok r → P := by
  cases c with | true => exact except_throw_cps | false => exact hk rfl

private theorem except_ite_prop_throw_jp {ε β : Type} {p : Prop} [Decidable p] {e : ε}
    {k : Unit → Except ε β} {r : β} {P : Prop}
    (hk : ¬p → k () = .ok r → P) :
    (have __do_jp := k; if p then (throw e : Except ε Unit) >>= __do_jp else __do_jp ()) = .ok r → P := by
  intro h
  by_cases hp : p
  · rw [ite_eq_left hp] at h; cases h
  · rw [ite_eq_right hp] at h; exact hk hp h

private theorem except_bind_cps {ε α β : Type} {m : Except ε α}
    {k : α → Except ε β} {r : β} {P : Prop}
    (hk : ∀ a, m = .ok a → k a = .ok r → P) :
    (m >>= k) = .ok r → P := by
  cases m with | error _ => exact fun h => nomatch h | ok a => exact hk a rfl

private theorem except_have_eq {α β : Type} {a : α} {f : α → β} {r : β}
    (h : f a = r) : (have x := a; f x) = r := h

private theorem except_ite_throw_false_eq {ε β : Type} {c : Bool} {e : ε}
    {k : Unit → Except ε β} {r : Except ε β}
    (hc : c = false) (hk : k () = r) :
    (have __do_jp := k; if c = true then (throw e : Except ε Unit) >>= __do_jp else __do_jp ()) = r := by
  rw [hc]; exact hk

private theorem except_bind_ok_r {ε α β : Type} {m : Except ε α} {a : α}
    {k : α → Except ε β} {r : Except ε β} (hm : m = .ok a) (hk : k a = r) :
    (m >>= k) = r := by
  rw [hm]; exact hk

private theorem env_set_same {α : Type} (env : Env α) (k : Nat) (v : TensorVal α) :
    Env.set env k v k = some v := by
  simp [Env.set]

private theorem env_set_ne {α : Type} (env : Env α) (k k' : Nat) (v : TensorVal α) (hne : k' ≠ k) :
    Env.set env k v k' = env k' := by
  simp [Env.set, beq_false_of_ne hne]

private def convQuantInputs (xVid wVid : ValueId) (bInfo? : Option (ValueId × List Nat)) : Array ValueId :=
  match bInfo? with | none => #[xVid, wVid] | some (bVid, _) => #[xVid, wVid, bVid]

private theorem evalReshape_node_sim {env : Env CoreQuantScalar} {nodeName : String}
    {inVid outVid : ValueId} {target : Array Nat} {x y : TensorVal UInt16}
    (hIn : env inVid = some (liftFp16Tensor x))
    (hRsh : evalReshape target x = some y) (hYSh : y.shape = target.toList) :
    evalNode onnxCoreQuantSem env {
        name := nodeName, op := .reshape target,
        inputs := #[inVid], outputs := #[(outVid, { shape := target, dtype := .fp16 })]
      } = some (Env.set env outVid (liftFp16Tensor y)) :=
  evalSingleOutputNode_sem onnxCoreQuantSem env _ [liftFp16Tensor x] outVid _ y rfl
    (by simp [lookupAll, hIn])
    (by dsimp only [onnxCoreQuantSem, mkCoreSemantics]; rw [evalReshape_liftFp16Tensor target x y hRsh]; rfl)
    hYSh

private theorem evalConvQuant1x1_node_sim {env : Env CoreQuantScalar} {nodeName : String}
    {outArr : Array Nat} {xVid wVid outVid : ValueId} {bInfo? : Option (ValueId × List Nat)}
    {x y : TensorVal UInt16} {wDeq : TensorVal CoreQuantScalar} {b? : Option (TensorVal UInt16)}
    (hX : env xVid = some (liftFp16Tensor x))
    (hW : env wVid = some wDeq)
    (hUnliftW : unliftFp16Tensor? wDeq = none)
    (hB : (bInfo? = none ∧ b? = none) ∨
      ∃ bVid bSh tvB, bInfo? = some (bVid, bSh) ∧ b? = some tvB ∧ env bVid = some (liftFp16Tensor tvB))
    (hEv : evalCoreConvQuantVal 1 1 1 1 #[0, 0, 0, 0] 1 .none x wDeq b? { shape := outArr, dtype := .fp16 } =
      some [liftFp16Tensor y])
    (hYSh : y.shape = outArr.toList) :
    evalNode onnxCoreQuantSem env {
        name := nodeName, op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 bInfo?.isSome .none,
        inputs := convQuantInputs xVid wVid bInfo?,
        outputs := #[(outVid, { shape := outArr, dtype := .fp16 })]
      } = some (Env.set env outVid (liftFp16Tensor y)) := by
  rcases hB with ⟨rfl, rfl⟩ | ⟨bVid, bSh, tvB, rfl, rfl, hEnvB⟩
  · exact evalSingleOutputNode_sem onnxCoreQuantSem env _ [liftFp16Tensor x, wDeq] outVid _ y rfl
      (by simp [convQuantInputs, lookupAll, hX, hW])
      (by
        dsimp only [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute]
        rw [unliftFp16Tensor_liftFp16Tensor, hUnliftW]
        dsimp only; rw [hEv]; rfl)
      hYSh
  · exact evalSingleOutputNode_sem onnxCoreQuantSem env _
      [liftFp16Tensor x, wDeq, liftFp16Tensor tvB] outVid _ y rfl
      (by simp [convQuantInputs, lookupAll, hX, hW, hEnvB])
      (by
        dsimp only [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute]
        rw [unliftFp16Tensor_liftFp16Tensor, hUnliftW, unliftFp16Tensor_liftFp16Tensor]
        dsimp only; rw [hEv]; rfl)
      hYSh

private theorem convq1d_xshape_cps {β : Type} {xSh : List Nat}
    {f : Nat → Nat → Except String β} {e : String} {r : β} {P : Prop}
    (hk : ∀ cin win, xSh = [1, cin, win] → f cin win = .ok r → P) :
    (match xSh with | [1, cin, win] => f cin win | _ => throw e) = .ok r → P := by
  rcases xSh with _ | ⟨b0, _ | ⟨cin, _ | ⟨win, _ | _⟩⟩⟩
  · exact fun h => nomatch h
  · intro h; simp at h
  · intro h; simp at h
  · cases b0 with
    | zero => exact fun h => nomatch h
    | succ b0' =>
      cases b0' with
      | succ _ => exact fun h => nomatch h
      | zero => exact hk cin win rfl
  · intro h; simp at h

-- ============================================================================
-- 2. Quantized / Palettized 3D 1D-`Conv` (`lowerConvQuant1D_sim`)
-- ============================================================================

private theorem evalOnnxConvQuant1D_ok
    {inits : List OnnxInitSpec} {envOnnx : OnnxValEnv} {deqEnv : OnnxDeqWeightMap}
    {nd : OnnxNode} {wEntry : OnnxDeqLowerEntry} {attrs : OnnxConv1DAttrs}
    {rc : ResolvedOnnxConv1D} {coutE cinE win : Nat}
    {bWords? : Option (Array UInt16)}
    {tvX y4 yOnnx : TensorVal UInt16} {tvB? : Option (TensorVal UInt16)}
    {wDeq : TensorVal CoreQuantScalar}
    (hArity : ((nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1) = false)
    (hOutNe : nd.outputs[0]!.isEmpty = false)
    (hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false)
    (hNotDupDeq : (onnxDeqWeightLookup deqEnv nd.outputs[0]!).isSome = false)
    (hOnnxX : onnxValEnvLookup envOnnx nd.inputs[0]! = some tvX)
    (hWOnnx : onnxDeqWeightLookup deqEnv nd.inputs[1]! =
      some { shape := wEntry.shape, qSpec := wEntry.qSpec, qWeights := wEntry.qWeights })
    (hWSh : wEntry.shape = [coutE, cinE, 1])
    (hTvXSh : tvX.shape = [1, cinE, win])
    (hBiasRel :
      (optionalInputName nd = none ∧ tvB? = none ∧ bWords? = none) ∨
      ∃ bn bSpec tvB,
        optionalInputName nd = some bn ∧
        onnxFp16InitLookup inits bn = some bSpec ∧
        tvB? = some tvB ∧
        bWords? = some (f16BytesToWords bSpec.fp16Bytes) ∧
        onnxValEnvLookup envOnnx bn = some tvB)
    (hAttrs : parseOnnxConv1DAttrs nd.attributes.toList = .ok attrs)
    (hRcO : resolveOnnxConv1D attrs [1, cinE, win] [coutE, cinE, 1] (tvB?.map TensorVal.shape) = .ok rc)
    (hGrp1 : rc.groups = 1) (hSx1 : rc.sx = 1) (hPads0 : rc.pads = #[0, 0, 0, 0])
    (hBiasOk : neConvQuantBiasOk wEntry.qWeights coutE bWords? = true)
    (hDeqVal : deqEntryToCoreTensorVal coutE cinE 1 1
      { shape := [coutE, cinE, 1], qSpec := wEntry.qSpec, qWeights := wEntry.qWeights } = some wDeq)
    (hEvalConv4 : evalCoreConvQuantVal 1 1 1 1 #[0, 0, 0, 0] 1 .none
      (liftOnnxTensorVal1DTo4D cinE win tvX hTvXSh) wDeq tvB?
      { shape := #[1, coutE, 1, rc.wout], dtype := .fp16 } = some [liftFp16Tensor y4])
    (hUnlY : unliftOnnxTensorVal4DTo1D coutE rc.wout y4 = some yOnnx) :
    evalOnnxConvQuant1D inits envOnnx deqEnv nd = .ok ((nd.outputs[0]!, yOnnx) :: envOnnx) := by
  unfold evalOnnxConvQuant1D
  refine except_ite_throw_false_eq hArity
    (except_have_eq (except_have_eq (except_have_eq (except_have_eq
      (except_ite_throw_false_eq hOutNe
        (except_ite_throw_false_eq (by rw [hNotDupOnnx, hNotDupDeq]; rfl) ?_))))))
  rw [hOnnxX]; dsimp -zetaHave only
  rw [hWOnnx]; dsimp -zetaHave only
  cases tvX with | mk xSh xData =>
  dsimp only at hTvXSh; subst hTvXSh
  rw [hWSh]; dsimp -zetaHave only
  refine except_ite_throw_false_eq (by decide) ?_
  dsimp -zetaHave only
  extract_lets -underBinder +onlyGivenNames jpBias
  refine Eq.trans (b := jpBias (tvB?, bWords?)) ?_ ?_
  · clear_value jpBias
    rcases hBiasRel with ⟨hBN, rfl, rfl⟩ | ⟨bn, bSpec, tvB, hBS, hBSp, rfl, rfl, hOnnxB⟩
    · dsimp only [optionalInputName] at hBN; rw [hBN]; rfl
    · dsimp only [optionalInputName] at hBS; rw [hBS]; dsimp -zetaHave only
      rw [hBSp]; dsimp -zetaHave only; rw [hOnnxB]; rfl
  dsimp -zetaHave only [jpBias]; clear jpBias
  refine except_bind_ok_r hAttrs (except_bind_ok_r hRcO ?_)
  refine except_ite_throw_false_eq (by rw [hGrp1]; rfl)
    (except_ite_throw_false_eq (by rw [hSx1]; rfl)
      (except_ite_throw_false_eq (by rw [hPads0]; rfl)
        (except_ite_throw_false_eq (by rw [hBiasOk]; rfl) ?_)))
  dsimp -zetaHave only
  rw [hDeqVal]; dsimp -zetaHave only
  refine except_have_eq (except_have_eq ?_)
  rw [hEvalConv4]; dsimp -zetaHave only
  rw [unliftFp16Tensor_liftFp16Tensor]; dsimp -zetaHave only
  rw [hUnlY]; rfl

private theorem evalOnnxNode_convQuant1D_ok
    {opset : Int} {inits : List OnnxInitSpec} {quantInits : OnnxQuantInitMap}
    {int64Inits : OnnxInt64InitMap} {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv}
    {nd : OnnxNode} {tvX yOnnx : TensorVal UInt16} {cinE win : Nat}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Conv")
    (hInGe1 : nd.inputs.size >= 1)
    (hOnnxX : onnxValEnvLookup envOnnx nd.inputs[0]! = some tvX)
    (hTvXSh : tvX.shape = [1, cinE, win])
    (hIsQuantOnnx : (nd.inputs.size >= 2 && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome) = true)
    (hEv : evalOnnxConvQuant1D inits envOnnx deqEnv nd = .ok ((nd.outputs[0]!, yOnnx) :: envOnnx)) :
    evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok (((nd.outputs[0]!, yOnnx) :: envOnnx), int64Inits, deqEnv) := by
  unfold evalOnnxNode
  refine except_ite_throw_false_eq hDomOk
    (except_bind_ok_r hDisjI64 (except_bind_ok_r hDisjQ (except_bind_ok_r hDisjD ?_)))
  rw [hOp]
  change (let is3D := if nd.inputs.size >= 1 then match onnxValEnvLookup envOnnx nd.inputs[0]! with
      | some x => x.shape.length == 3 | none => false else false
    if is3D = true then
      if (nd.inputs.size >= 2 && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome) = true then
        evalOnnxConvQuant1D inits envOnnx deqEnv nd >>= fun env' => pure (env', int64Inits, deqEnv)
      else
        evalOnnxConv1D inits envOnnx nd >>= fun env' => pure (env', int64Inits, deqEnv)
    else if (nd.inputs.size >= 2 && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome) = true then
      evalOnnxConvQuant inits envOnnx deqEnv nd >>= fun env' => pure (env', int64Inits, deqEnv)
    else
      evalOnnxConv2D envOnnx nd >>= fun env' => pure (env', int64Inits, deqEnv)) = _
  have hIs3D : (if nd.inputs.size >= 1 then match onnxValEnvLookup envOnnx nd.inputs[0]! with
      | some x => x.shape.length == 3 | none => false else false) = true := by
    rw [ite_eq_left hInGe1, hOnnxX]; dsimp only; rw [hTvXSh]; rfl
  dsimp only
  rw [hIs3D, ite_eq_left rfl, hIsQuantOnnx, ite_eq_left rfl]
  exact except_bind_ok_r hEv rfl

private theorem lowerConvQuant1D_body_sim
    {opset : Int} {inits : List OnnxInitSpec} {int64Inits : OnnxInt64InitMap}
    {quantInits : OnnxQuantInitMap} {nd : OnnxNode}
    {nextVid : Nat} {mp : OnnxLowerMap} {deqMp : OnnxDeqLowerMap}
    {envOnnx : OnnxValEnv} {deqEnv : OnnxDeqWeightMap} {envCore : Env CoreQuantScalar}
    {xVid : ValueId} {coutE cinE cin win : Nat} {wEntry : OnnxDeqLowerEntry}
    {bInfo? : Option (ValueId × List Nat)} {bWords? : Option (Array UInt16)}
    {attrs : OnnxConv1DAttrs} {rc : ResolvedOnnxConv1D}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeqLower deqMp nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Conv")
    (hIsQuantW : (nd.inputs.size >= 2 && (lookupDeqLowerMap deqMp nd.inputs[1]!).isSome) = true)
    (hArity : ((nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1) = false)
    (hFresh : checkOutFresh "quantized Conv" mp nd.outputs[0]! = .ok ())
    (hNotDupDeqMp : (lookupDeqLowerMap deqMp nd.outputs[0]!).isSome = false)
    (hXAct : lookupActivation "quantized Conv" mp nd.inputs[0]! = .ok (xVid, [1, cin, win]))
    (hWLu : lookupDeqLowerMap deqMp nd.inputs[1]! = some wEntry)
    (hWSh : wEntry.shape = [coutE, cinE, 1])
    (hBRes : resolveQuantBias "quantized Conv1D" inits mp (optionalInputName nd) = .ok (bInfo?, bWords?))
    (hAttrs : parseOnnxConv1DAttrs nd.attributes.toList = .ok attrs)
    (hRc : resolveOnnxConv1D attrs [1, cin, win] [coutE, cinE, 1] (bInfo?.map Prod.snd) = .ok rc)
    (hGrpNe : (rc.groups != 1) = false)
    (hSxNe : (rc.sx != 1) = false)
    (hPadsNe : (rc.pads != #[0, 0, 0, 0]) = false)
    (hBiasNeg : (!neConvQuantBiasOk wEntry.qWeights coutE bWords?) = false)
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hDeqRel : DeqEnvRel nextVid deqMp deqEnv envCore)
    (hInit : InitEnvMatch inits envOnnx) :
    let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid (nextVid + 3) mp
      ((nd.outputs[0]!, nextVid + 2, rc.outShape, false) :: mp)
      [ { name := s!"{baseName}_x4d", op := .reshape #[1, cin, 1, win],
          inputs := #[xVid], outputs := #[(nextVid, { shape := #[1, cin, 1, win], dtype := .fp16 })] },
        { name := s!"{baseName}_conv", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 bInfo?.isSome .none,
          inputs := convQuantInputs nextVid wEntry.vid bInfo?,
          outputs := #[(nextVid + 1, { shape := #[1, coutE, 1, rc.wout], dtype := .fp16 })] },
        { name := baseName, op := .reshape #[1, coutE, rc.wout],
          inputs := #[nextVid + 1], outputs := #[(nextVid + 2, { shape := #[1, coutE, rc.wout], dtype := .fp16 })] } ]
      deqEnv envOnnx envCore := by
  intro baseName
  obtain ⟨hOutNe, hNotDupMp⟩ := checkOutFresh_ok hFresh
  obtain ⟨hWLt, hWOnnx, coutE', cinE', khE, kwE, wDeq, hWShCase, hcoE, hciE, _, _,
    hQWV, hDeqVal, hCoreW, hUnliftW⟩ := hDeqRel.2 nd.inputs[1]! wEntry hWLu
  have hEqE : coutE' = coutE ∧ cinE' = cinE ∧ khE = 1 ∧ kwE = 1 := by
    rcases hWShCase with ⟨h4, _⟩ | ⟨h3, hkh, hkw⟩ | ⟨h2, _, _⟩
    · rw [hWSh] at h4; cases h4
    · rw [hWSh] at h3; injection h3 with h1 h3'; injection h3' with h2 _; exact ⟨h1.symm, h2.symm, hkh, hkw⟩
    · rw [hWSh] at h2; cases h2
  rcases hEqE with ⟨rfl, rfl, rfl, rfl⟩
  have hGrp1 : rc.groups = 1 := by simpa [bne_eq_false_iff_eq] using hGrpNe
  have hSx1 : rc.sx = 1 := by simpa [bne_eq_false_iff_eq] using hSxNe
  have hPads0 : rc.pads = #[0, 0, 0, 0] := by simpa [bne_eq_false_iff_eq] using hPadsNe
  have hBiasOk : neConvQuantBiasOk wEntry.qWeights coutE' bWords? = true := by
    simpa [Bool.not_eq_false'] using hBiasNeg
  obtain ⟨hCin, hWin, _, _, _, _, _, hOutShEq, hWoutPos,
    hInD4, hOutD4, hOutD3, ⟨pt', pl', isDw, hGeom, _, hGrp1Imp⟩, hBiasShOk⟩ :=
    resolveOnnxConv1D_props hRc
  obtain ⟨hNotDw, hCinEq⟩ := hGrp1Imp hGrp1
  subst hNotDw; subst hCinEq
  rw [hGrp1, hSx1, hPads0] at hGeom
  obtain ⟨_, tvX, hOnnxX, hCoreX, hShX, _⟩ :=
    hRel.2.1 nd.inputs[0]! xVid [1, cinE', win] false (lookupActivation_ok hXAct)
  simp only [Bool.false_eq_true, ↓reduceIte] at hCoreX
  rw [liftOnnxToCoreTensorVal_eq_self tvX (by rw [hShX]; rfl)] at hCoreX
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
        rw [hBSp] at hBRes
        obtain ⟨⟨v', s'⟩, hBC, hBP⟩ := except_bind_ok hBRes
        cases hBP; cases hB
        exact (hRel.2.1 bn v' s' true (lookupConstTensor_ok hBC)).1
  let x4 := liftOnnxTensorVal1DTo4D cinE' win tvX hShX
  have hPair4 : convShapePairOk x4.shape [1, coutE', 1, rc.wout] 1 1 1 1 #[0, 0, 0, 0] 1 = true := rfl
  obtain ⟨y4, hEvalConv4, hY4Sh, hY4NN⟩ :=
    evalCoreConvQuantVal_exists_of_geom hInD4 hOutD4 hPair4 (by decide) hGeom
      ⟨hcoE, hciE, Nat.zero_lt_one, Nat.zero_lt_one⟩ hQWV hDeqVal hBMatch hBiasOk
  obtain ⟨yOnnx, hUnlY, hRshY, hYSh, hYNNImp⟩ :=
    evalReshape_1D_unlift coutE' rc.wout hcoE hWoutPos y4 hY4Sh
  have hYNN : ∀ idx, isF16NaN (yOnnx.data idx) = false := hYNNImp hY4NN
  have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
    liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYSh]; rfl)
  have hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false := by
    rw [← hRel.1]; exact hNotDupMp
  have hNotDupDeq : (onnxDeqWeightLookup deqEnv nd.outputs[0]!).isSome = false := by
    rw [← hDeqRel.1]; exact hNotDupDeqMp
  have hDisjDeq := checkOutputsDisjointFromDeq_of_lower hDeqRel hDisjD
  have hInGe1 : nd.inputs.size >= 1 := by
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hArity
    rcases hArity.1 with h2 | h3 <;> omega
  have hIsQuantOnnx : (nd.inputs.size >= 2 && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome) = true := by
    rw [← hDeqRel.1]; exact hIsQuantW
  have hBiasRel' : (optionalInputName nd = none ∧ tvB? = none ∧ bWords? = none) ∨
      ∃ bn bSpec tvB, optionalInputName nd = some bn ∧ onnxFp16InitLookup inits bn = some bSpec ∧
        tvB? = some tvB ∧ bWords? = some (f16BytesToWords bSpec.fp16Bytes) ∧
        onnxValEnvLookup envOnnx bn = some tvB := by
    rcases hBiasRel with ⟨h1, _, h2, h3⟩ | ⟨bn, bSpec, _, _, tvB, h1, h2, _, h3, h4, h5, _⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr ⟨bn, bSpec, tvB, h1, h2, h3, h4, h5⟩
  have hEvalConvQ1DNd := evalOnnxConvQuant1D_ok hArity hOutNe hNotDupOnnx hNotDupDeq
    hOnnxX hWOnnx hWSh hShX hBiasRel' hAttrs (hBShEq.symm ▸ hRc) hGrp1 hSx1 hPads0 hBiasOk
    (hWSh ▸ hDeqVal) hEvalConv4 hUnlY
  have hEvalNd := evalOnnxNode_convQuant1D_ok (opset := opset) hDomOk hDisjI64 hDisjQ hDisjDeq hOp hInGe1
    hOnnxX hShX hIsQuantOnnx hEvalConvQ1DNd
  have st0 := CoreMacroState.init hRel
  have hNd1 := evalReshape_node_sim (nodeName := s!"{baseName}_x4d") (outVid := nextVid)
    hCoreX (evalReshape_1D_lift cinE' win hCin hWin tvX hShX) rfl
  let env1 := Env.set envCore nextVid (liftFp16Tensor x4)
  have st1 := st0.stepNoLut _ _ (fun _ h => by cases h) hNd1
  have hEnv1W : env1 wEntry.vid = some wDeq := by
    dsimp only [env1]; rw [env_set_ne]; exact hCoreW; exact Nat.ne_of_lt hWLt
  have hEnv1B : (bInfo? = none ∧ tvB? = none) ∨
      ∃ bVid bSh tvB, bInfo? = some (bVid, bSh) ∧ tvB? = some tvB ∧ env1 bVid = some (liftFp16Tensor tvB) := by
    rcases hBiasCore with ⟨h1, h2⟩ | ⟨bVid, bSh, tvB, h1, h2, hCoreB⟩
    · exact Or.inl ⟨h1, h2⟩
    · refine Or.inr ⟨bVid, bSh, tvB, h1, h2, ?_⟩
      dsimp only [env1]; rw [env_set_ne]; exact hCoreB; exact Nat.ne_of_lt (hBiasLt bVid bSh h1)
  have hNd2 := evalConvQuant1x1_node_sim (nodeName := s!"{baseName}_conv") (outVid := nextVid + 1)
    (env_set_same envCore nextVid _) hEnv1W hUnliftW hEnv1B hEvalConv4 (by simpa using hY4Sh)
  let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor y4)
  have st2 := st1.stepNoLut _ _ (fun _ h => by cases h) hNd2
  have hNd3 : evalNode onnxCoreQuantSem env2 {
      name := baseName, op := .reshape #[1, coutE', rc.wout],
      inputs := #[nextVid + 1], outputs := #[(nextVid + 2, { shape := #[1, coutE', rc.wout], dtype := .fp16 })]
    } = some (Env.set env2 (nextVid + 2) (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
    rw [hLiftY]
    exact evalReshape_node_sim (env_set_same env1 (nextVid + 1) _) hRshY (by simpa using hYSh)
  exact st2.finishSingleNoLut hRel (hYSh.trans hOutShEq.symm)
    (by rw [hOutShEq, onnxShapeToDims?_of_logicalToDims? hOutD3]; rfl)
    hNotDupOnnx hEvalNd _ (fun _ h => by cases h) hNd3 (fun _ => hYNN)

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
  rcases hIs3D with ⟨wEntry, hWLu, hWLen3⟩
  obtain ⟨_, _, coutE, cinE, _, _, _, hWShCase, _, _, _, _, _, _, _, _⟩ :=
    hDeqRel.2 nd.inputs[1]! wEntry hWLu
  have hWSh : wEntry.shape = [coutE, cinE, 1] := by
    rcases hWShCase with ⟨h4, _⟩ | ⟨h3, _, _⟩ | ⟨h2, _, _⟩
    · rw [h4] at hWLen3; cases hWLen3
    · exact h3
    · rw [h2] at hWLen3; cases hWLen3
  revert hStep; unfold lowerConvQuant
  refine except_ite_throw_jp fun hArity => have_elim (except_bind_cps fun _ hFresh =>
    except_ite_throw_jp fun hNotDupDeqMp => except_bind_cps fun pX hXAct => ?_)
  rcases pX with ⟨xVid, xShape⟩; dsimp -zetaHave only
  refine have_elim ?_
  rw [hWLu]; dsimp -zetaHave only
  rw [hWSh]; dsimp -zetaHave only
  refine convq1d_xshape_cps fun cin win hXSh3 => ?_
  subst hXSh3
  refine except_ite_throw_jp fun _ => except_bind_cps fun pB hBRes => ?_
  rcases pB with ⟨bInfo?, bWords?⟩; dsimp -zetaHave only
  refine except_bind_cps fun attrs hAttrs =>
    except_bind_cps fun rc hRc => except_ite_throw_jp fun hGrpNe =>
    except_ite_throw_jp fun hSxNe => except_ite_throw_jp fun hPadsNe =>
      except_ite_throw_jp fun hBiasNeg => ?_
  intro hPure; cases hPure
  have hStepRes := lowerConvQuant1D_body_sim (opset := opset) (int64Inits := int64Inits)
    (quantInits := quantInits) hDomOk hDisjI64 hDisjQ hDisjD hOp hIsQuantW hArity hFresh
    hNotDupDeqMp hXAct hWLu hWSh hBRes hAttrs hRc hGrpNe hSxNe hPadsNe hBiasNeg hRel hDeqRel hInit
  exact lowerNodesQuantSim_of_step hStepRes hDeqRel hInit (by cases bInfo? <;> exact hTail) ih

-- ============================================================================
-- 3. `lowerSplit_sim`, `lowerUnsqueeze_sim`, `lowerSqueeze_sim`
-- ============================================================================

private theorem evalOnnxNode_split_ok
    {opset : Int} {inits : List OnnxInitSpec} {quantInits : OnnxQuantInitMap}
    {int64Inits : OnnxInt64InitMap} {deqEnv : OnnxDeqWeightMap} {envOnnx envOnnxF : OnnxValEnv}
    {nd : OnnxNode}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Split")
    (hEv : evalOnnxSplit opset int64Inits quantInits deqEnv envOnnx nd = .ok envOnnxF) :
    evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok (envOnnxF, int64Inits, deqEnv) := by
  unfold evalOnnxNode
  refine except_ite_throw_false_eq hDomOk
    (except_bind_ok_r hDisjI64 (except_bind_ok_r hDisjQ (except_bind_ok_r hDisjD ?_)))
  rw [hOp]; dsimp only
  exact except_bind_ok_r hEv rfl

private theorem evalOnnxNode_unsqueeze_ok
    {opset : Int} {inits : List OnnxInitSpec} {quantInits : OnnxQuantInitMap}
    {int64Inits : OnnxInt64InitMap} {deqEnv : OnnxDeqWeightMap} {envOnnx envOnnxF : OnnxValEnv}
    {nd : OnnxNode}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Unsqueeze")
    (hEv : evalOnnxUnsqueeze opset int64Inits envOnnx nd = .ok envOnnxF) :
    evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok (envOnnxF, int64Inits, deqEnv) := by
  unfold evalOnnxNode
  refine except_ite_throw_false_eq hDomOk
    (except_bind_ok_r hDisjI64 (except_bind_ok_r hDisjQ (except_bind_ok_r hDisjD ?_)))
  rw [hOp]; dsimp only
  exact except_bind_ok_r hEv rfl

private theorem evalOnnxNode_squeeze_ok
    {opset : Int} {inits : List OnnxInitSpec} {quantInits : OnnxQuantInitMap}
    {int64Inits : OnnxInt64InitMap} {deqEnv : OnnxDeqWeightMap} {envOnnx envOnnxF : OnnxValEnv}
    {nd : OnnxNode}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Squeeze")
    (hEv : evalOnnxSqueeze opset int64Inits envOnnx nd = .ok envOnnxF) :
    evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok (envOnnxF, int64Inits, deqEnv) := by
  unfold evalOnnxNode
  refine except_ite_throw_false_eq hDomOk
    (except_bind_ok_r hDisjI64 (except_bind_ok_r hDisjQ (except_bind_ok_r hDisjD ?_)))
  rw [hOp]; dsimp only
  exact except_bind_ok_r hEv rfl

private theorem evalOnnxNode_pad_ok
    {opset : Int} {inits : List OnnxInitSpec} {quantInits : OnnxQuantInitMap}
    {int64Inits : OnnxInt64InitMap} {deqEnv : OnnxDeqWeightMap} {envOnnx envOnnxF : OnnxValEnv}
    {nd : OnnxNode}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Pad")
    (hEv : evalOnnxPad opset inits int64Inits envOnnx nd = .ok envOnnxF) :
    evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok (envOnnxF, int64Inits, deqEnv) := by
  unfold evalOnnxNode
  refine except_ite_throw_false_eq hDomOk
    (except_bind_ok_r hDisjI64 (except_bind_ok_r hDisjQ (except_bind_ok_r hDisjD ?_)))
  rw [hOp]; dsimp only
  exact except_bind_ok_r hEv rfl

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
  revert hStep; unfold lowerSplit
  refine except_ite_prop_throw_jp fun hOpset13 => except_ite_throw_jp fun hArityIn =>
    except_ite_throw_jp fun hOutsNe => except_bind_cps fun attrs hAttrs =>
      except_bind_cps fun _ hFreshL => except_bind_cps fun pIn hXAct => ?_
  rcases pIn with ⟨inVid, inShape⟩; dsimp -zetaHave only
  refine except_ite_throw_jp fun hInDimsNone => have_elim (have_elim (
    except_ite_throw_jp fun hAxRange => have_elim (have_elim (
      except_ite_throw_jp fun hBatch4D => ?_))))
  dsimp -zetaHave only
  extract_lets -underBinder +onlyGivenNames jpSp
  have hCont : ∀ splitVals? : Option (Array Int),
      (((nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = false ∧ splitVals? = none) ∨
       ∃ splitSpec,
         (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = true ∧
         onnxInt64EnvLookup int64Inits nd.inputs[1]! = some splitSpec ∧
         (splitSpec.shape.length != 1) = false ∧
         splitVals? = some splitSpec.values) →
      jpSp splitVals? = .ok (nv1, mp1, coreNds) →
      LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
        deqEnv envOnnx envCore := by
    intro splitVals? hSplitCases hJp
    dsimp -zetaHave only [jpSp] at hJp
    revert hJp
    refine have_elim (except_bind_cps fun sizes hSizes => have_elim ?_)
    intro hAux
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
      lowerSplitOutputsAux_sim (inits := inits) hInLt hCoreX hTvXSh hPos hNodup hFreshAll hAux hRel
    have hDisjDeq := checkOutputsDisjointFromDeq_of_lower hDeqRel hDisjD
    have hEvalSplit : evalOnnxSplit opset int64Inits quantInits deqEnv envOnnx nd = .ok envOnnxF := by
      unfold evalOnnxSplit
      simp only [hOpset13, hArityIn, hOutsNe, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
        hAttrs, hFreshOnnx, hOnnxX, hTvXSh, hInDimsNone, hAxRange, hBatch4D]
      rcases hSplitCases with ⟨hF, rfl⟩ | ⟨splitSpec, hT, hSp, h1D, rfl⟩
      · simp only [hF, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, hSizes, hEvalOuts]
      · simp only [hT, ↓reduceIte, hSp, h1D, Bool.false_eq_true, pure, Except.pure, hSizes, hEvalOuts]
    have hEvalNd := evalOnnxNode_split_ok (inits := inits) hDomOk hDisjI64 hDisjQ hDisjDeq hOp hEvalSplit
    exact ⟨envOnnxF, envCoreF, hLeF, hPresF, hInitF, hEvalNd, hEvalCoreOnnx, hRelF,
      fun hNN => hNNF hNN (allNonNaN_val hNN hLuX hOnnxX)⟩
  clear_value jpSp
  by_cases hHasSplit : (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = true
  · rw [ite_eq_left hHasSplit]; refine have_elim ?_
    generalize hSp : onnxInt64EnvLookup int64Inits nd.inputs[1]! = sp?
    cases sp? with
    | none => exact except_throw_cps
    | some splitSpec =>
      dsimp -zetaHave only
      refine except_ite_throw_jp fun h1D => ?_
      exact hCont (some splitSpec.values) (Or.inr ⟨splitSpec, hHasSplit, hSp, h1D, rfl⟩)
  · have hHasSplitF : (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = false := Bool.eq_false_iff.mpr hHasSplit
    rw [ite_eq_right hHasSplit]
    exact hCont none (Or.inl ⟨hHasSplitF, rfl⟩)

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
  revert hStep; unfold lowerUnsqueeze
  refine except_ite_prop_throw_jp fun hOpset13 => except_ite_throw_jp fun hArity =>
    except_ite_throw_jp fun hAttrs => have_elim (except_bind_cps fun _ hFresh =>
      except_bind_cps fun pIn hInAct => ?_)
  rcases pIn with ⟨inVid, inShape⟩; dsimp -zetaHave only
  refine have_elim ?_
  generalize hAxSpec : onnxInt64EnvLookup int64Inits nd.inputs[1]! = ax?
  cases ax? with
  | none => exact fun h => nomatch h
  | some axesSpec =>
    dsimp -zetaHave only
    refine except_ite_throw_jp fun h1D => except_bind_cps fun outShape hResSh =>
      except_ite_throw_jp fun _ => ?_
    intro hStep
    obtain ⟨hOutNe, hNotDupMp⟩ := checkOutFresh_ok hFresh
    have hOutSz1 : nd.outputs.size = 1 := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hArity; exact hArity.2
    have hNotI64 : (onnxInt64EnvLookup int64Inits nd.outputs[0]!).isSome = false :=
      checkOutputsDisjoint_single hOutSz1 hOutNe hDisjI64
    have hDisjDeq := checkOutputsDisjointFromDeq_of_lower hDeqRel hDisjD
    exact lowerReshapeBridged_sim hInAct hNotDupMp
      (resolveOnnxUnsqueezeShape_props hResSh) hStep hRel fun tvIn yOnnx hOnnxIn hTvSh hEvalRsh hNotDupOnnx =>
      evalOnnxNode_unsqueeze_ok hDomOk hDisjI64 hDisjQ hDisjDeq hOp (by
        unfold evalOnnxUnsqueeze
        simp only [bind, Except.bind, pure, Except.pure, hOpset13, hArity, hAttrs,
          hOutNe, hNotDupOnnx, hNotI64, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          hOnnxIn, hAxSpec, h1D, hTvSh, hResSh, hEvalRsh])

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
  revert hStep; unfold lowerSqueeze
  refine except_ite_prop_throw_jp fun hOpset13 => except_ite_throw_jp fun hArity =>
    except_ite_throw_jp fun hAttrs => have_elim (except_bind_cps fun _ hFresh =>
      except_bind_cps fun pIn hInAct => ?_)
  rcases pIn with ⟨inVid, inShape⟩; dsimp -zetaHave only
  extract_lets -underBinder +onlyGivenNames jpAx
  have hCont : ∀ axesVals? : Option (Array Int),
      (((nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = false ∧ axesVals? = none) ∨
       ∃ axesSpec,
         (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = true ∧
         onnxInt64EnvLookup int64Inits nd.inputs[1]! = some axesSpec ∧
         (axesSpec.shape.length != 1) = false ∧
         axesVals? = some axesSpec.values) →
      jpAx axesVals? = .ok (nv1, mp1, coreNds) →
      LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
        deqEnv envOnnx envCore := by
    intro axesVals? hAxCases hJp
    dsimp -zetaHave only [jpAx] at hJp
    revert hJp
    refine except_bind_cps fun outShape hResSh => except_ite_throw_jp fun _ => ?_
    intro hStep
    obtain ⟨hOutNe, hNotDupMp⟩ := checkOutFresh_ok hFresh
    have hOutSz1 : nd.outputs.size = 1 := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hArity; exact hArity.2
    have hNotI64 : (onnxInt64EnvLookup int64Inits nd.outputs[0]!).isSome = false :=
      checkOutputsDisjoint_single hOutSz1 hOutNe hDisjI64
    have hDisjDeq := checkOutputsDisjointFromDeq_of_lower hDeqRel hDisjD
    exact lowerReshapeBridged_sim hInAct hNotDupMp
      (resolveOnnxSqueezeShape_props hResSh) hStep hRel fun tvIn yOnnx hOnnxIn hTvSh hEvalRsh hNotDupOnnx =>
      evalOnnxNode_squeeze_ok hDomOk hDisjI64 hDisjQ hDisjDeq hOp (by
        unfold evalOnnxSqueeze
        simp only [bind, Except.bind, pure, Except.pure, hOpset13, hArity, hAttrs,
          hOutNe, hNotDupOnnx, hNotI64, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hOnnxIn]
        rcases hAxCases with ⟨hF, rfl⟩ | ⟨axesSpec, hT, hSp, h1D, rfl⟩
        · simp only [hF, Bool.false_eq_true, ↓reduceIte, hTvSh, hResSh, hEvalRsh]
        · simp only [hT, ↓reduceIte, hSp, h1D, Bool.false_eq_true, hTvSh, hResSh, hEvalRsh])
  clear_value jpAx
  by_cases hHasAx : (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = true
  · rw [ite_eq_left hHasAx]; refine have_elim ?_
    generalize hSp : onnxInt64EnvLookup int64Inits nd.inputs[1]! = sp?
    cases sp? with
    | none => exact except_throw_cps
    | some axesSpec =>
      dsimp -zetaHave only
      refine except_ite_throw_jp fun h1D => ?_
      exact hCont (some axesSpec.values) (Or.inr ⟨axesSpec, hHasAx, hSp, h1D, rfl⟩)
  · have hHasAxF : (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = false := Bool.eq_false_iff.mpr hHasAx
    rw [ite_eq_right hHasAx]
    exact hCont none (Or.inl ⟨hHasAxF, rfl⟩)

-- ============================================================================
-- 4. Constant `Pad` (`lowerPad_sim`)
-- ============================================================================

private theorem resolvePadFillWord_props
    {inits : List OnnxInitSpec} {envOnnx : OnnxValEnv} {nd : OnnxNode} {fillWord : UInt16}
    (hFillRes : resolvePadFillWord inits
      (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) = .ok fillWord)
    (hInit : InitEnvMatch inits envOnnx) :
    isF16NaN fillWord = false ∧ PadFillSpec inits envOnnx nd fillWord := by
  let constValName? : Option String :=
    if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none
  change resolvePadFillWord inits constValName? = .ok fillWord at hFillRes
  unfold resolvePadFillWord at hFillRes
  cases hCvN : constValName? with
  | none =>
    rw [hCvN] at hFillRes; cases hFillRes
    exact ⟨by decide, Or.inl ⟨hCvN, rfl⟩⟩
  | some cvName =>
    rw [hCvN] at hFillRes; dsimp only at hFillRes
    cases hCvSp : lookupOnnxInitSpec inits cvName with
    | none => rw [hCvSp] at hFillRes; cases hFillRes
    | some cvSpec =>
      rw [hCvSp] at hFillRes; dsimp only at hFillRes
      by_cases hSc : (cvSpec.shape != [] && cvSpec.shape != [1]) = true
      · rw [ite_eq_left hSc] at hFillRes; cases hFillRes
      · have hScalar : (cvSpec.shape != [] && cvSpec.shape != [1]) = false := Bool.eq_false_iff.mpr hSc
        rw [ite_eq_right hSc] at hFillRes
        by_cases hNan : isF16NaN ((f16BytesToWords cvSpec.fp16Bytes).getD 0 0x0000) = true
        · rw [ite_eq_left hNan] at hFillRes; cases hFillRes
        · have hNotNan : isF16NaN ((f16BytesToWords cvSpec.fp16Bytes).getD 0 0x0000) = false :=
            Bool.eq_false_iff.mpr hNan
          rw [ite_eq_right hNan] at hFillRes; cases hFillRes
          have hCvFp16 : onnxFp16InitLookup inits cvName = some cvSpec := by
            rw [onnxFp16InitLookup_eq_lookupOnnxInitSpec]; exact hCvSp
          have hCanonNN : isF16NaN (canonicalZeroF16 ((f16BytesToWords cvSpec.fp16Bytes).getD 0 0x0000)) = false := by
            unfold canonicalZeroF16
            split
            · decide
            · exact hNotNan
          simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hScalar
          exact ⟨hCanonNN, Or.inr ⟨cvName, cvSpec, hCvN, hCvFp16, hInit cvName cvSpec hCvSp, hScalar, hNotNan, rfl⟩⟩

private theorem lowerPad_nonzero_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode} {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    {xVid : ValueId} {xShape : List Nat} {is3D : Bool}
    {c h w pC0 pH0 pW0 pC1 pH1 pW1 : Nat} {padsNat : List Nat} {fillWord : UInt16}
    {xOnnx : TensorVal UInt16}
    (hXLu : lookupLowerMap mp nd.inputs[0]! = some (xVid, xShape, false))
    (hXLt : xVid < nextVid) (hXOnnx : onnxValEnvLookup envOnnx nd.inputs[0]! = some xOnnx)
    (hXCore : envCore xVid = some (liftFp16Tensor xOnnx))
    (hXSh : xOnnx.shape = xShape)
    (hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false)
    (hcB : 0 < c ∧ c ≤ 65535) (hhB : 0 < h ∧ h ≤ 65535) (hwB : 0 < w ∧ w ≤ 65535)
    (hShCase : (is3D = false ∧ xShape = [1, c, h, w]) ∨ (is3D = true ∧ h = 1 ∧ xShape = [1, c, w]))
    (hUnpackPads : unpackPadTuple is3D nd.inputs[1]! padsNat = .ok (pC0, pH0, pW0, pC1, pH1, pW1))
    (hOutBnd : (c + pC0 + pC1 == 0 || h + pH0 + pH1 == 0 || w + pW0 + pW1 == 0 ||
      c + pC0 + pC1 > 65535 || h + pH0 + pH1 > 65535 || w + pW0 + pW1 > 65535) = false)
    (hFillNN : isF16NaN fillWord = false)
    (hAllZeroF : (pC0 == 0 && pH0 == 0 && pW0 == 0 && pC1 == 0 && pH1 == 0 && pW1 == 0) = false)
    (hMkEvalNd : ∀ yOnnx : TensorVal UInt16,
      PadBodySpec xOnnx yOnnx is3D c h w pC0 pH0 pW0 pC1 pH1 pW1 fillWord →
      evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
        .ok (((nd.outputs[0]!, yOnnx) :: envOnnx), int64Inits, deqEnv))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hBody :
      let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
      let cOut := c + pC0 + pC1
      let hOut := h + pH0 + pH1
      let wOut := w + pW0 + pW1
      let (nv0, x4Vid, liftNds) :=
        if is3D then
          (nextVid + 1, nextVid,
            [{ name := s!"{baseName}_x4d", op := .reshape #[1, c, 1, w], inputs := #[xVid], outputs := #[(nextVid, { shape := #[1, c, 1, w], dtype := .fp16 })] }])
        else (nextVid, xVid, [])
      let (nvC, cVid, cNds) := emitPadAxis baseName "pad_c" 1 x4Vid [1, pC0, h, w] [1, pC1, h, w] [1, cOut, h, w] pC0 pC1 fillWord nv0
      let (nvH, hVid, hNds) := emitPadAxis baseName "pad_h" 2 cVid [1, cOut, pH0, w] [1, cOut, pH1, w] [1, cOut, hOut, w] pH0 pH1 fillWord nvC
      let (nvW, wVid, wNds) := emitPadAxis baseName "pad_w" 3 hVid [1, cOut, hOut, pW0] [1, cOut, hOut, pW1] [1, cOut, hOut, wOut] pW0 pW1 fillWord nvH
      (if is3D then
        (Except.ok (nvW + 1, (nd.outputs[0]!, nvW, [1, cOut, wOut], false) :: mp,
          liftNds ++ cNds ++ hNds ++ wNds ++
            [{ name := baseName, op := .reshape #[1, cOut, wOut], inputs := #[wVid], outputs := #[(nvW, { shape := #[1, cOut, wOut], dtype := .fp16 })] }]) :
          Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)))
      else
        .ok (nvW, (nd.outputs[0]!, wVid, [1, cOut, hOut, wOut], false) :: mp,
          liftNds ++ cNds ++ hNds ++ wNds)) = .ok (nv1, mp1, coreNds)) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
      deqEnv envOnnx envCore := by
  have hOutBounds : (0 < c + pC0 + pC1 ∧ c + pC0 + pC1 ≤ 65535) ∧
      (0 < h + pH0 + pH1 ∧ h + pH0 + pH1 ≤ 65535) ∧
      (0 < w + pW0 + pW1 ∧ w + pW0 + pW1 ≤ 65535) := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hOutBnd; omega
  let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
  let cOut := c + pC0 + pC1
  let hOut := h + pH0 + pH1
  let wOut := w + pW0 + pW1
  let liftRes : Nat × ValueId × List (IRNode CoreOp) :=
    if is3D then
      (nextVid + 1, nextVid,
        [{ name := s!"{baseName}_x4d", op := .reshape #[1, c, 1, w], inputs := #[xVid], outputs := #[(nextVid, { shape := #[1, c, 1, w], dtype := .fp16 })] }])
    else (nextVid, xVid, [])
  have hLiftStep :
      ∃ (x4 : TensorVal UInt16) (env0 : Env CoreQuantScalar),
        x4.shape = [1, c, h, w] ∧ (is3D = false → x4 = xOnnx) ∧
        (is3D = true → evalReshape #[1, c, 1, w] xOnnx = some x4) ∧
        liftRes.2.1 < liftRes.1 ∧ env0 liftRes.2.1 = some (liftFp16Tensor x4) ∧
        ((∀ idx, isF16NaN (xOnnx.data idx) = false) → ∀ idx, isF16NaN (x4.data idx) = false) ∧
        CoreMacroState nextVid mp envOnnx envCore liftRes.1 env0 liftRes.2.2 := by
    dsimp only [liftRes]
    rcases hShCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨xOnnx, envCore, hXSh, (fun _ => rfl), (fun hF => by cases hF), hXLt, hXCore, id, CoreMacroState.init hRel⟩
    · simp only [↓reduceIte]
      have hProd4 : shapeProd [1, c, 1, w] = shapeProd xOnnx.shape := by
        rw [hXSh]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
      obtain ⟨x4, hRsh4, hX4Sh, _, hX4NN⟩ := evalReshape_of_shapeProd (by simp [hcB.1, hwB.1]) hProd4
      have hLiftNd := evalReshape_node_sim (nodeName := s!"{baseName}_x4d") (outVid := nextVid)
        hXCore hRsh4 (by simpa using hX4Sh)
      exact ⟨x4, Env.set envCore nextVid (liftFp16Tensor x4), hX4Sh,
        (fun hF => by cases hF), (fun _ => hRsh4), Nat.lt_succ_self _, env_set_same _ _ _, hX4NN,
        by simpa using (CoreMacroState.init hRel).stepNoLut _ _ (fun _ h => by cases h) hLiftNd⟩
  obtain ⟨x4, env0, hX4Sh, hX4_4D, hX4_3D, hX4Lt, hEnv0, hX4NN, st0⟩ := hLiftStep
  generalize hLiftEq : liftRes = pLift at hX4Lt hEnv0 st0
  rcases pLift with ⟨nv0, x4Vid, liftNds⟩; dsimp only at hX4Lt hEnv0 st0
  obtain ⟨curC, envC, hCatC, hCurCSh, hCLt, hEnvC, hCurCNN, stC⟩ :=
    emitPadAxis_sim (baseName := baseName) (tag := "pad_c") (axis := 1)
      (shPre := [1, pC0, h, w]) (shPost := [1, pC1, h, w]) (shOut := [1, cOut, h, w])
      st0 hX4Lt hEnv0 hX4Sh hFillNN
      (fun hp0 => by simp [hp0, hhB.1, hwB.1]) (fun hp1 => by simp [hp1, hhB.1, hwB.1])
      (fun hZ => by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hZ
        have : cOut = c := by dsimp only [cOut]; omega
        rw [this])
      (fun hAny => resolveOnnxConcatGeneralShape_padAxis (Or.inl rfl) hcB.1 hhB.1 hwB.1 hAny)
  generalize hCEq : emitPadAxis baseName "pad_c" 1 x4Vid [1, pC0, h, w] [1, pC1, h, w] [1, cOut, h, w] pC0 pC1 fillWord nv0 = pC at hCLt hEnvC stC
  rcases pC with ⟨nvC, cVid, cNds⟩; dsimp only at hCLt hEnvC stC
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
  generalize hHEq : emitPadAxis baseName "pad_h" 2 cVid [1, cOut, pH0, w] [1, cOut, pH1, w] [1, cOut, hOut, w] pH0 pH1 fillWord nvC = pH at hHLt hEnvH stH
  rcases pH with ⟨nvH, hVid, hNds⟩; dsimp only at hHLt hEnvH stH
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
  generalize hWEq : emitPadAxis baseName "pad_w" 3 hVid [1, cOut, hOut, pW0] [1, cOut, hOut, pW1] [1, cOut, hOut, wOut] pW0 pW1 fillWord nvH = pW at hWLt hEnvW stW
  rcases pW with ⟨nvW, wVid, wNds⟩; dsimp only at hWLt hEnvW stW
  dsimp only [liftRes, baseName, cOut, hOut, wOut] at hLiftEq hCEq hHEq hWEq
  dsimp only at hBody
  rw [hLiftEq] at hBody; dsimp only at hBody
  rw [hCEq] at hBody; dsimp only at hBody
  rw [hHEq] at hBody; dsimp only at hBody
  rw [hWEq] at hBody; dsimp only at hBody
  rcases hShCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [ite_eq_right Bool.false_ne_true] at hBody
    cases hBody
    have hLiftY : liftOnnxToCoreTensorVal curW = curW :=
      liftOnnxToCoreTensorVal_eq_self curW (by rw [hCurWSh]; rfl)
    have hOutDims : (onnxShapeToDims? [1, cOut, hOut, wOut]).isSome = true := by
      simp [onnxShapeToDims?, logicalToDims?, cOut, hOut, wOut,
        hOutBounds.1.1, hOutBounds.2.1.1, hOutBounds.2.2.1]
    have hEvalNd := hMkEvalNd curW
      (Or.inr ⟨hAllZeroF, x4, curC, curH, curW, hX4_4D rfl, hCatC, hCatH, hCatW, rfl⟩)
    exact stW.finishExisting hRel hWLt (by rw [hLiftY]; exact hEnvW)
      hCurWSh hOutDims hNotDupOnnx hEvalNd
      (fun hNN => hCurWNN (hCurHNN (hCurCNN (hX4NN (allNonNaN_val hNN hXLu hXOnnx)))))
  · rw [ite_eq_left rfl] at hBody
    cases hBody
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
        inputs := #[wVid],
        outputs := #[(nvW, { shape := #[1, cOut, wOut], dtype := .fp16 })]
      } = some (Env.set envW nvW (liftFp16Tensor (liftOnnxToCoreTensorVal y3))) := by
      rw [hLiftY]
      exact evalReshape_node_sim hEnvW hRsh3 (by simpa using hY3Sh)
    have hEvalNd := hMkEvalNd y3
      (Or.inr ⟨hAllZeroF, x4, curC, curH, curW, hX4_3D rfl, hCatC, hCatH, hCatW, hRsh3⟩)
    have hY3NN : AllNonNaN mp envOnnx → ∀ idx, isF16NaN (y3.data idx) = false := fun hNN =>
      hY3NNImp (hCurWNN (hCurHNN (hCurCNN (hX4NN (allNonNaN_val hNN hXLu hXOnnx)))))
    exact stW.finishSingleNoLut hRel hY3Sh hOutDims hNotDupOnnx hEvalNd _
      (fun _ h => by cases h) hUnliftNd hY3NN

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
  revert hStep; unfold lowerPad
  refine except_ite_prop_throw_jp fun hOpset11 => except_ite_throw_jp fun hArity =>
    except_bind_cps fun _ hPadAttrs =>
      have_elim (have_elim (have_elim (have_elim (except_bind_cps fun _ hFresh =>
        except_bind_cps fun pX hXAct => ?_))))
  rcases pX with ⟨xVid, xShape⟩; dsimp -zetaHave only
  generalize hPadsSp : onnxInt64EnvLookup int64Inits nd.inputs[1]! = pSp?
  cases pSp? with
  | none => exact fun h => nomatch h
  | some padsSpec =>
    dsimp -zetaHave only
    refine except_ite_throw_jp fun hPads1D => except_bind_cps fun pSh hShapeRes => ?_
    rcases pSh with ⟨is3D, c, h, w⟩; dsimp -zetaHave only
    refine except_bind_cps fun padsNat hPadsNat => except_bind_cps fun pTup hUnpackPads => ?_
    rcases pTup with ⟨pC0, pH0, pW0, pC1, pH1, pW1⟩; dsimp -zetaHave only
    refine except_bind_cps fun fillWord hFillRes =>
      have_elim (have_elim (have_elim (
        except_ite_throw_jp fun hOutBnd => except_ite_throw_jp fun hAlignL =>
          except_ite_throw_jp fun hAlignR => ?_)))
    obtain ⟨hOutNe, hNotDupMp⟩ := checkOutFresh_ok hFresh
    obtain ⟨hcB, hhB, hwB, hShCase⟩ :=
      resolveShape1CHWOr1CT_ok (by unfold resolvePadInputShape at hShapeRes; exact hShapeRes)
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
      liftOnnxToCoreTensorVal_eq_self xOnnx (by rw [hXSh]; rcases hShCase with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    rw [hLiftX] at hXCore
    obtain ⟨hFillNN, hFillCase⟩ := resolvePadFillWord_props hFillRes hInit
    have hMkEvalNd : ∀ (yOnnx : TensorVal UInt16),
        PadBodySpec xOnnx yOnnx is3D c h w pC0 pH0 pW0 pC1 pH1 pW1 fillWord →
        evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
          .ok (((nd.outputs[0]!, yOnnx) :: envOnnx), int64Inits, deqEnv) := fun yOnnx hBody =>
      evalOnnxNode_pad_ok hDomOk hDisjI64 hDisjQ hDisjDeq hOp
        (evalOnnxPad_eval_ok hOpset11 hArity hPadAttrs hOutNe hNotDupOnnx hNotI64
          hXOnnx hPadsSp hPads1D hcB hhB hwB (hXSh.symm ▸ hShCase) hPadsNat hUnpackPads hFillCase
          hOutBnd hAlignL hAlignR hBody)
    by_cases hAllZero : (pC0 == 0 && pH0 == 0 && pW0 == 0 && pC1 == 0 && pH1 == 0 && pW1 == 0) = true
    · rw [ite_eq_left hAllZero]; intro hPure; cases hPure
      have hOutDims : (onnxShapeToDims? xShape).isSome = true := by
        rcases hShCase with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
        · simp [onnxShapeToDims?, logicalToDims?, hcB.1, hhB.1, hwB.1]
        · simp [onnxShapeToDims?, logicalToDims?, hcB.1, hwB.1]
      exact (CoreMacroState.init hRel).finishExisting hRel hXLt (by rw [hLiftX]; exact hXCore)
        hXSh hOutDims hNotDupOnnx (hMkEvalNd xOnnx (Or.inl ⟨hAllZero, rfl⟩))
        (fun hNN => allNonNaN_val hNN hXLu hXOnnx)
    · have hAllZeroF : (pC0 == 0 && pH0 == 0 && pW0 == 0 && pC1 == 0 && pH1 == 0 && pW1 == 0) = false :=
        Bool.eq_false_iff.mpr hAllZero
      rw [ite_eq_right hAllZero]; intro hBody
      exact lowerPad_nonzero_sim hXLu hXLt hXOnnx hXCore hXSh hNotDupOnnx hcB hhB hwB hShCase
        hUnpackPads hOutBnd hFillNN hAllZeroF hMkEvalNd hRel hBody

end Vane.Proofs.E2E
