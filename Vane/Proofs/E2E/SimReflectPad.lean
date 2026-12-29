module

import Vane.Proofs.E2E.SimDenseAct
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimReflectPad.Rows
import Vane.Proofs.E2E.SimReflectPad.Concat
import Vane.Proofs.E2E.SimReflectPad.H
import Vane.Proofs.E2E.SimReflectPad.W
import Vane.Proofs.E2E.SimReflectPad.Attrs
import Vane.Proofs.E2E.SimExtendedBase
import Vane.Proofs.E2E.SimExtendedRuntime.State
import Vane.Proofs.E2E.SimTensorOpsHelpers.Const
import Vane.Proofs.E2E.SimDenseResize.StepHelpers
public import Vane.Proofs.E2E.SimExtendedOps.Core
import Vane.Proofs.E2E.SimViewHelpers.SliceConcat

public section

/-!
# Extended ONNX Reflect-Mode Pad Simulation (`Vane.Proofs.E2E.SimReflectPad`)

Proves 0-ULP simulation against `evalOnnxNodeExtended` for `Pad(mode="reflect")` across
3D `[1, C, W]` and 4D `[1, C, H, W]` FP16 tensors using pure bit-exact CoreIR view ops.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Proofs.ProofHelpers

/-- 0-ULP simulation of `lowerPadReflect` against `evalOnnxNodeExtended`. -/
theorem lowerPadReflect_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Pad")
    (hStep : lowerPadReflect opset st nd = .ok (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerPadReflect at hStep
  obtain ⟨hOps, h1⟩ := except_ite_prop_throw_any hStep
  obtain ⟨hIO, h2⟩ := except_ite_throw_any h1
  obtain ⟨hNoCv, h3⟩ := except_ite_throw_any h2
  obtain ⟨pAttr, hRefAttr, h4⟩ := except_bind_ok h3
  obtain ⟨⟨xVid, xShape⟩, hAct, h5⟩ := except_bind_ok h4
  dsimp only at h5
  cases hPadSpec : onnxInt64EnvLookup st.int64Inits nd.inputs[1]! with
  | none => simp [hPadSpec] at h5
  | some padsSpec =>
    simp only [hPadSpec] at h5
    obtain ⟨hPadRank, h6⟩ := except_ite_throw_any h5
    obtain ⟨padsNat, hPadsNat, h7⟩ := except_bind_ok h6
    have hOut1 : nd.outputs.size = 1 := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    have hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
      (isNameBoundInState_false_parts (hOutProps nd.outputs[0]! (by rw [array_toList_singleton hOut1]; simp)).2).1
    have hLu := lookupActivation_ok hAct
    obtain ⟨hXLt, xOnnx, hXOnnx, hXCore, hXSh, hDimsFn⟩ := hRel.mpValid nd.inputs[0]! xVid xShape false hLu
    clear hDimsFn
    simp only [Bool.false_eq_true, ↓reduceIte] at hXCore
    have hPadSpecE : onnxInt64EnvLookup evalSt.int64Inits nd.inputs[1]! = some padsSpec := by
      rw [← hRel.int64InitsEq]; exact hPadSpec
    obtain ⟨errBase, hLegacyErr⟩ := evalOnnxNode_pad_error_of_reflect
      (opset := opset) (fp16 := evalSt.fp16Inits) (q := evalSt.quantInits)
      (i64 := evalSt.int64Inits) (deq := evalSt.deqEnv) (env := evalSt.env) hOp hRefAttr
    let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
    split at h7
    · rename_i c w
      obtain ⟨hDimsOk, h8⟩ := except_ite_throw_any h7
      have hc : 0 < c := by simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hDimsOk; omega
      have hw : 0 < w := by simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hDimsOk; omega
      split at h8
      · rename_i pN0 pC0 pL pN1 pC1 pR
        obtain ⟨hNonSp, h9⟩ := except_ite_throw_any h8
        obtain ⟨hBound, h10⟩ := except_ite_throw_any h9
        obtain ⟨hOutRange, h11⟩ := except_ite_throw_any h10
        have hpL : pL < w := by simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hBound; omega
        have hpR : pR < w := by simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hBound; omega
        have hwOutPos : 0 < w + pL + pR := by omega
        have hLiftX : liftOnnxToCoreTensorVal xOnnx = xOnnx := by
          apply liftOnnxToCoreTensorVal_eq_self; rw [hXSh]; rfl
        have hXCore' : envCore xVid = some (liftFp16Tensor xOnnx) := hLiftX ▸ hXCore
        let ySpec : TensorVal UInt16 := {
          shape := [1, c, w + pL + pR]
          data := fun idx =>
            let ch := idx.val / (w + pL + pR)
            let ow := idx.val % (w + pL + pR)
            let iw := reflectIdx w pL ow
            let srcIdx := ch * w + iw
            if hSrc : srcIdx < shapeProd xOnnx.shape then xOnnx.data ⟨srcIdx, hSrc⟩ else 0x0000
        }
        have hEvExt : evalOnnxNodeExtended opset evalSt nd =
            .ok { evalSt with env := (nd.outputs[0]!, ySpec) :: evalSt.env } := by
          unfold evalOnnxNodeExtended
          simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
            hFreshEval, hOp, hLegacyErr]
          unfold evalOnnxPadReflect
          simp only [bind, Except.bind, pure, Except.pure, hOps, hIO, hNoCv, Bool.false_eq_true, ↓reduceIte,
            hRefAttr, hXOnnx, hPadSpecE, hPadRank, hPadsNat, hXSh, hDimsOk, hNonSp, hBound, hOutRange]
          dsimp only [ySpec]; simp only [hXSh]
        have hYDims : (onnxShapeToDims? [1, c, w + pL + pR]).isSome = true := by
          unfold onnxShapeToDims? logicalToDims?; simp [hc, hwOutPos]
        have hYNN : (∀ idx, isF16NaN (xOnnx.data idx) = false) → ∀ idx, isF16NaN (ySpec.data idx) = false := by
          intro hNN idx; dsimp only [ySpec]
          split
          · exact hNN _
          · decide
        have hXNonNaN : ∀ (hNN : AllNonNaNExt st evalSt), ∀ idx, isF16NaN (xOnnx.data idx) = false := by
          intro hNN
          obtain ⟨tv', hTv', hTVNN⟩ := hNN.1 _ _ _ hLu
          have hEqTv : tv' = xOnnx := Option.some.inj (hTv'.symm.trans hXOnnx)
          subst hEqTv; exact hTVNN
        have hLiftY : liftOnnxToCoreTensorVal ySpec = ySpec := by
          apply liftOnnxToCoreTensorVal_eq_self; rfl
        by_cases hZero : (pL == 0 && pR == 0) = true
        · simp only [hZero, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h11
          rcases h11 with ⟨rfl, rfl⟩
          have hpL0 : pL = 0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hZero; exact hZero.1
          have hpR0 : pR = 0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hZero; exact hZero.2
          have hYEqX : ySpec = xOnnx := by
            apply tensorVal_ext_u16 (by dsimp only [ySpec]; rw [hXSh, hpL0, hpR0]; simp)
            intro i hi1 hi2
            dsimp only [ySpec]
            have hWOut : w + pL + pR = w := by omega
            have hMod : i % w < w := Nat.mod_lt i hw
            have hRef : reflectIdx w pL (i % (w + pL + pR)) = i % w := by
              rw [hWOut, hpL0]; unfold reflectIdx; simp [hMod]
            have hSrc : i / (w + pL + pR) * w + reflectIdx w pL (i % (w + pL + pR)) = i := by
              rw [hRef, hWOut, Nat.mul_comm]; exact Nat.div_add_mod i w
            simp only [hSrc, hi2, ↓reduceDIte]
          have hYSh : ySpec.shape = [1, c, w] := by rw [hYEqX]; exact hXSh
          refine ⟨_, envCore, hEvExt, rfl, ?_, fun hNN => ⟨rfl, ?_⟩⟩
          · exact lowerStateRel_add_mp_act hRel hFreshEnv (Nat.le_refl _) hXLt hYSh
              (by unfold onnxShapeToDims? logicalToDims?; simp [hc, hw])
              (by rw [hYEqX]; exact hXCore) (fun _ _ => rfl) (fun v hv => hRel.freshCore v hv)
          · exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN (hYNN (hXNonNaN hNN))
        · have hZeroF := Bool.eq_false_iff.mpr hZero
          simp only [hZeroF, Bool.false_eq_true, ↓reduceIte] at h11
          have hProd4 : shapeProd [1, c, 1, w] = shapeProd xOnnx.shape := by rw [hXSh]; simp [shapeProd]
          let x4 : TensorVal UInt16 := { shape := [1, c, 1, w], data := fun idx => xOnnx.data ⟨idx.val, hProd4 ▸ idx.isLt⟩ }
          have hEvR0 : evalReshape #[1, c, 1, w] xOnnx = some x4 := evalReshape_exact (by simp [hc, hw]) hProd4
          have hR0Nd := evalNode_reshape_step (nodeName := s!"{baseName}_in4d")
            (inVid := xVid) (outVid := st.nextVid) hXCore' hEvR0 rfl
          let env0 := Env.set envCore st.nextVid (liftFp16Tensor x4)
          have hRefW := emitReflectW_sim (baseName := s!"{baseName}_rw")
            hc (by decide : 0 < 1) hw hpL hpR (Nat.lt_succ_self _) (rfl : x4.shape = [1, c, 1, w])
            (Env.set_eq envCore st.nextVid _)
          cases hEW : emitReflectW s!"{baseName}_rw" st.nextVid c 1 w pL pR (st.nextVid + 1) with
          | mk nv1 pair1 =>
            cases pair1 with
            | mk v4Out refNds =>
              rw [hEW] at h11 hRefW
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h11
              rcases h11 with ⟨rfl, rfl⟩
              obtain ⟨y4, env1, hNv1, hLe1, hNoLutW, hEvW, hY4Env, hY4Sh, hY4At, hPresW, hHiW⟩ := hRefW
              have hProd3 : shapeProd [1, c, w + pL + pR] = shapeProd y4.shape := by rw [hY4Sh]; simp [shapeProd]
              let y3 : TensorVal UInt16 := { shape := [1, c, w + pL + pR], data := fun idx => y4.data ⟨idx.val, hProd3 ▸ idx.isLt⟩ }
              have hEvR1 : evalReshape #[1, c, w + pL + pR] y4 = some y3 := evalReshape_exact (by simp [hc, hwOutPos]) hProd3
              have hY3Eq : y3 = ySpec := by
                apply tensorVal_ext_u16 (show y3.shape = ySpec.shape from rfl)
                intro i hi3 hiS
                have hProd3' : shapeProd y3.shape = c * (w + pL + pR) := by dsimp only [y3]; simp [shapeProd]
                have hiCW : i < c * (w + pL + pR) := hProd3' ▸ hi3
                let ch := i / (w + pL + pR)
                let ow := i % (w + pL + pR)
                have hCh : ch < c := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hiCW)
                have hOw : ow < w + pL + pR := Nat.mod_lt i hwOutPos
                have hRefLt : reflectIdx w pL ow < w := by
                  unfold reflectIdx; split; · omega
                  split <;> omega
                have hFlat4 : flatIndex [1, c, 1, w + pL + pR] [0, ch, 0, ow] = i := by
                  simp only [flatIndex, shapeProd, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
                  rw [Nat.mul_comm ch (w + pL + pR)]; exact Nat.div_add_mod i (w + pL + pR)
                have hFlatIn : flatIndex [1, c, 1, w] [0, ch, 0, reflectIdx w pL ow] = ch * w + reflectIdx w pL ow := by
                  simp only [flatIndex, shapeProd, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
                have hSrcLt : ch * w + reflectIdx w pL ow < shapeProd xOnnx.shape := by
                  rw [hXSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
                  have hS1 : ch * w + reflectIdx w pL ow < (ch + 1) * w := by rw [Nat.add_mul, Nat.one_mul]; omega
                  exact Nat.lt_of_lt_of_le hS1 (Nat.mul_le_mul_right w (by omega))
                have hY4Step := hY4At ch 0 ow hCh (by decide : 0 < 1) hOw
                  (by rw [hFlat4]; exact hProd3 ▸ hi3)
                  (by rw [hFlatIn]; exact hProd4.symm ▸ hSrcLt)
                dsimp only [y3]
                have hFin4 : (⟨i, hProd3 ▸ hi3⟩ : Fin (shapeProd y4.shape)) =
                    ⟨flatIndex [1, c, 1, w + pL + pR] [0, ch, 0, ow], by rw [hFlat4]; exact hProd3 ▸ hi3⟩ :=
                  Fin.ext hFlat4.symm
                rw [hFin4, hY4Step]
                dsimp only [x4, ySpec]
                rw [dite_eq_left hSrcLt]
                apply congrArg xOnnx.data; apply Fin.ext; exact hFlatIn
              have hR1Nd := evalNode_reshape_step (nodeName := baseName)
                (inVid := v4Out) (outVid := nv1) hY4Env hEvR1 rfl
              let envOut := Env.set env1 nv1 (liftFp16Tensor y3)
              let rInNd : IRNode CoreOp := {
                name := s!"{baseName}_in4d", op := .reshape #[1, c, 1, w],
                inputs := #[xVid], outputs := #[(st.nextVid, { shape := #[1, c, 1, w], dtype := .fp16 })]
              }
              let rOutNd : IRNode CoreOp := {
                name := baseName, op := .reshape #[1, c, w + pL + pR],
                inputs := #[v4Out], outputs := #[(nv1, { shape := #[1, c, w + pL + pR], dtype := .fp16 })]
              }
              have hNoLutAll : ∀ nd0 ∈ rInNd :: refNds ++ [rOutNd], ∀ a, nd0.op ≠ .lut a := by
                intro nd0 hnd a
                simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hnd
                rcases hnd with hEq | hm | hEq
                · rw [hEq]; intro h; cases h
                · exact hNoLutW nd0 hm a
                · rw [hEq]; intro h; cases h
              have hEvAll : evalNodes onnxCoreQuantSem envCore (rInNd :: refNds ++ [rOutNd]) = some envOut := by
                simp only [List.cons_append]
                dsimp only [evalNodes]; rw [hR0Nd]; dsimp only
                rw [evalNodes_append, hEvW]; simp only [Option.bind_some]; dsimp only [evalNodes]; rw [hR1Nd]
              refine ⟨_, envOut, hEvExt, hEvAll, ?_, fun hNN => ⟨?_, ?_⟩⟩
              · exact lowerStateRel_add_mp_act hRel hFreshEnv (by omega) (Nat.lt_succ_self _) rfl hYDims
                  (by rw [hLiftY, ← hY3Eq]; exact Env.set_eq _ _ _)
                  (fun v hv => by
                    have hvN : (v : Nat) < st.nextVid := hv
                    dsimp only [envOut]
                    rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), hPresW v (by omega)]
                    exact Env.set_ne _ _ _ v (Nat.ne_of_lt hvN))
                  (fun v hv => by
                    have hvN : nv1 + 1 ≤ (v : Nat) := hv
                    dsimp only [envOut]
                    rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), hHiW v (by omega)]
                    exact (Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))).trans (hRel.freshCore v (by omega)))
              · rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLutAll]; exact hEvAll
              · exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN (hYNN (hXNonNaN hNN))
      · cases h8
    · rename_i c h w
      obtain ⟨hDimsOk, h8⟩ := except_ite_throw_any h7
      have hc : 0 < c := by simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hDimsOk; omega
      have hh : 0 < h := by simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hDimsOk; omega
      have hw : 0 < w := by simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hDimsOk; omega
      split at h8
      · rename_i pN0 pC0 pT pL pN1 pC1 pB pR
        obtain ⟨hNonSp, h9⟩ := except_ite_throw_any h8
        obtain ⟨hBound, h10⟩ := except_ite_throw_any h9
        obtain ⟨hOutRange, h11⟩ := except_ite_throw_any h10
        have hpT : pT < h := by simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hBound; omega
        have hpB : pB < h := by simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hBound; omega
        have hpL : pL < w := by simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hBound; omega
        have hpR : pR < w := by simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hBound; omega
        have hhOutPos : 0 < h + pT + pB := by omega
        have hwOutPos : 0 < w + pL + pR := by omega
        have hLiftX : liftOnnxToCoreTensorVal xOnnx = xOnnx := by
          apply liftOnnxToCoreTensorVal_eq_self; rw [hXSh]; rfl
        have hXCore' : envCore xVid = some (liftFp16Tensor xOnnx) := hLiftX ▸ hXCore
        let hOut := h + pT + pB
        let wOut := w + pL + pR
        let hwOut := hOut * wOut
        let ySpec : TensorVal UInt16 := {
          shape := [1, c, hOut, wOut]
          data := fun idx =>
            let ch := idx.val / hwOut
            let rem := idx.val % hwOut
            let oh := rem / wOut
            let ow := rem % wOut
            let ih := reflectIdx h pT oh
            let iw := reflectIdx w pL ow
            let srcIdx := (ch * h + ih) * w + iw
            if hSrc : srcIdx < shapeProd xOnnx.shape then xOnnx.data ⟨srcIdx, hSrc⟩ else 0x0000
        }
        have hEvExt : evalOnnxNodeExtended opset evalSt nd =
            .ok { evalSt with env := (nd.outputs[0]!, ySpec) :: evalSt.env } := by
          unfold evalOnnxNodeExtended
          simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
            hFreshEval, hOp, hLegacyErr]
          unfold evalOnnxPadReflect
          simp only [bind, Except.bind, pure, Except.pure, hOps, hIO, hNoCv, Bool.false_eq_true, ↓reduceIte,
            hRefAttr, hXOnnx, hPadSpecE, hPadRank, hPadsNat, hXSh, hDimsOk, hNonSp, hBound, hOutRange]
          dsimp only [ySpec, hOut, wOut, hwOut]; simp only [hXSh]
        have hYDims : (onnxShapeToDims? [1, c, hOut, wOut]).isSome = true := by
          dsimp only [hOut, wOut]
          unfold onnxShapeToDims? logicalToDims?
          simp only [hc, hhOutPos, hwOutPos, Bool.and_self, decide_true, ↓reduceIte]; rfl
        have hYNN : (∀ idx, isF16NaN (xOnnx.data idx) = false) → ∀ idx, isF16NaN (ySpec.data idx) = false := by
          intro hNN idx; dsimp only [ySpec]
          split
          · exact hNN _
          · decide
        have hXNonNaN : ∀ (hNN : AllNonNaNExt st evalSt), ∀ idx, isF16NaN (xOnnx.data idx) = false := by
          intro hNN
          obtain ⟨tv', hTv', hTVNN⟩ := hNN.1 _ _ _ hLu
          have hEqTv : tv' = xOnnx := Option.some.inj (hTv'.symm.trans hXOnnx)
          subst hEqTv; exact hTVNN
        have hLiftY : liftOnnxToCoreTensorVal ySpec = ySpec := by
          apply liftOnnxToCoreTensorVal_eq_self; rfl
        have hYSpecAt : ∀ ci oh ow, ci < c → oh < hOut → ow < wOut →
            ∀ (h1 : flatIndex [1, c, hOut, wOut] [0, ci, oh, ow] < shapeProd ySpec.shape)
              (h2 : flatIndex [1, c, h, w] [0, ci, reflectIdx h pT oh, reflectIdx w pL ow] < shapeProd xOnnx.shape),
              ySpec.data ⟨flatIndex [1, c, hOut, wOut] [0, ci, oh, ow], h1⟩ =
                xOnnx.data ⟨flatIndex [1, c, h, w] [0, ci, reflectIdx h pT oh, reflectIdx w pL ow], h2⟩ := by
          intro ci oh ow hCi hOh hOw h1 h2
          dsimp only [ySpec]
          have hIdx : flatIndex [1, c, hOut, wOut] [0, ci, oh, ow] = ci * hwOut + (oh * wOut + ow) := by
            simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add, hwOut]; omega
          have hRemLt : oh * wOut + ow < hwOut := by
            dsimp only [hwOut]
            have h1' : oh * wOut + ow < (oh + 1) * wOut := by rw [Nat.add_mul, Nat.one_mul]; omega
            exact Nat.lt_of_lt_of_le h1' (Nat.mul_le_mul_right wOut (by omega))
          have hDiv : (ci * hwOut + (oh * wOut + ow)) / hwOut = ci := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.mul_pos hhOutPos hwOutPos),
              Nat.div_eq_of_lt hRemLt, Nat.zero_add]
          have hMod : (ci * hwOut + (oh * wOut + ow)) % hwOut = oh * wOut + ow := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hRemLt]
          have hDiv2 : (oh * wOut + ow) / wOut = oh := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hwOutPos, Nat.div_eq_of_lt hOw, Nat.zero_add]
          have hMod2 : (oh * wOut + ow) % wOut = ow := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hOw]
          have hSrcEq : (ci * h + reflectIdx h pT oh) * w + reflectIdx w pL ow =
              flatIndex [1, c, h, w] [0, ci, reflectIdx h pT oh, reflectIdx w pL ow] := by
            simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add]
            rw [Nat.add_mul, Nat.mul_assoc]; omega
          simp only [hIdx, hDiv, hMod, hDiv2, hMod2, hSrcEq, h2, ↓reduceDIte]
        by_cases hZero : (pT == 0 && pB == 0 && pL == 0 && pR == 0) = true
        · simp only [hZero, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h11
          rcases h11 with ⟨rfl, rfl⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hZero
          rcases hZero with ⟨⟨⟨hpT0, hpB0⟩, hpL0⟩, hpR0⟩
          have hHEq : hOut = h := by omega
          have hWEq : wOut = w := by omega
          have hYEqX : ySpec = xOnnx := by
            apply tensorVal_eq_of_4d_ext (c := c) (h := h) (w := w)
              (by dsimp only [ySpec]; rw [hHEq, hWEq]) hXSh
            intro ci hi wi hCi hHi hWi ha hb
            have hRefH : reflectIdx h pT hi = hi := by unfold reflectIdx; simp [hpT0, hHi]
            have hRefW : reflectIdx w pL wi = wi := by unfold reflectIdx; simp [hpL0, hWi]
            have h1' : flatIndex [1, c, hOut, wOut] [0, ci, hi, wi] < shapeProd ySpec.shape := by
              rw [hHEq, hWEq]; exact ha
            have h2' : flatIndex [1, c, h, w] [0, ci, reflectIdx h pT hi, reflectIdx w pL wi] < shapeProd xOnnx.shape := by
              rw [hRefH, hRefW]; exact hb
            have hEq := hYSpecAt ci hi wi hCi (hHEq.symm ▸ hHi) (hWEq.symm ▸ hWi) h1' h2'
            have hFinA : (⟨flatIndex [1, c, h, w] [0, ci, hi, wi], ha⟩ : Fin (shapeProd ySpec.shape)) =
                ⟨flatIndex [1, c, hOut, wOut] [0, ci, hi, wi], h1'⟩ := by
              apply Fin.ext; dsimp only; rw [hHEq, hWEq]
            have hFinB : (⟨flatIndex [1, c, h, w] [0, ci, reflectIdx h pT hi, reflectIdx w pL wi], h2'⟩ : Fin (shapeProd xOnnx.shape)) =
                ⟨flatIndex [1, c, h, w] [0, ci, hi, wi], hb⟩ := by
              apply Fin.ext; dsimp only; rw [hRefH, hRefW]
            rw [hFinA, hEq, hFinB]
          have hYSh : ySpec.shape = [1, c, h, w] := by rw [hYEqX]; exact hXSh
          refine ⟨_, envCore, hEvExt, rfl, ?_, fun hNN => ⟨rfl, ?_⟩⟩
          · exact lowerStateRel_add_mp_act hRel hFreshEnv (Nat.le_refl _) hXLt hYSh
              (by unfold onnxShapeToDims? logicalToDims?; simp [hc, hh, hw])
              (by rw [hYEqX]; exact hXCore) (fun _ _ => rfl) (fun v hv => hRel.freshCore v hv)
          · exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN (hYNN (hXNonNaN hNN))
        · have hZeroF := Bool.eq_false_iff.mpr hZero
          simp only [hZeroF, Bool.false_eq_true, ↓reduceIte] at h11
          -- Stage 1: H-axis reflect (identity if pT == 0 && pB == 0)
          have hStageH :
              ∃ (nv1 vH : Nat) (hNds : List (IRNode CoreOp)) (yH : TensorVal UInt16) (env1 : Env CoreQuantScalar),
                (if (pT == 0 && pB == 0) = true then (st.nextVid, xVid, [])
                 else emitReflectH (if (pL == 0 && pR == 0) = true then baseName else s!"{baseName}_rh")
                   xVid c h w pT pB st.nextVid) = (nv1, vH, hNds) ∧
                st.nextVid ≤ nv1 ∧ vH < nv1 ∧
                (∀ nd0 ∈ hNds, ∀ a, nd0.op ≠ .lut a) ∧
                evalNodes onnxCoreQuantSem envCore hNds = some env1 ∧
                env1 vH = some (liftFp16Tensor yH) ∧
                yH.shape = [1, c, hOut, w] ∧
                (∀ ci oh wi, ci < c → oh < hOut → wi < w →
                  ∀ (h1 : flatIndex [1, c, hOut, w] [0, ci, oh, wi] < shapeProd yH.shape)
                    (h2 : flatIndex [1, c, h, w] [0, ci, reflectIdx h pT oh, wi] < shapeProd xOnnx.shape),
                    yH.data ⟨flatIndex [1, c, hOut, w] [0, ci, oh, wi], h1⟩ =
                      xOnnx.data ⟨flatIndex [1, c, h, w] [0, ci, reflectIdx h pT oh, wi], h2⟩) ∧
                (∀ v, v < st.nextVid → env1 v = envCore v) ∧
                (∀ v, nv1 ≤ v → env1 v = envCore v) := by
            by_cases hH0 : (pT == 0 && pB == 0) = true
            · simp only [Bool.and_eq_true, beq_iff_eq] at hH0
              have hHEq : hOut = h := by omega
              refine ⟨st.nextVid, xVid, [], xOnnx, envCore, by simp [hH0], Nat.le_refl _, hXLt,
                (fun _ h => by cases h), rfl, hXCore', by rw [hXSh, hHEq], ?_, (fun _ _ => rfl), (fun _ _ => rfl)⟩
              intro ci oh wi hCi hOh hWi h1 h2
              have hRef : reflectIdx h pT oh = oh := by unfold reflectIdx; simp [hH0.1, hHEq ▸ hOh]
              apply congrArg xOnnx.data; apply Fin.ext; dsimp only; rw [hHEq, hRef]
            · have hH0F := Bool.eq_false_iff.mpr hH0
              have hRH := emitReflectH_sim (baseName := if (pL == 0 && pR == 0) = true then baseName else s!"{baseName}_rh")
                hc hh hw hpT hpB hXLt hXSh hXCore'
              cases hEH : emitReflectH (if (pL == 0 && pR == 0) = true then baseName else s!"{baseName}_rh")
                  xVid c h w pT pB st.nextVid with
              | mk nv1 pair1 =>
                cases pair1 with
                | mk vH hNds =>
                  rw [hEH] at hRH
                  obtain ⟨yH, env1, hNv1, hLe1, hNoLutH, hEvH, hYHEnv, hYHSh, hYHAt, hPresH, hHiH⟩ := hRH
                  exact ⟨nv1, vH, hNds, yH, env1, by simp [hH0F], by omega, by omega,
                    hNoLutH, hEvH, hYHEnv, hYHSh, hYHAt, hPresH, hHiH⟩
          obtain ⟨nv1, vH, hNds, yH, env1, hHRes, hLeH, hVHLt, hNoLutH, hEvH, hYHEnv, hYHSh, hYHAt, hPresH, hHiH⟩ := hStageH
          rw [hHRes] at h11
          -- Stage 2: W-axis reflect (identity if pL == 0 && pR == 0)
          have hStageW :
              ∃ (nv2 vOut : Nat) (wNds : List (IRNode CoreOp)) (yW : TensorVal UInt16) (env2 : Env CoreQuantScalar),
                (if (pL == 0 && pR == 0) = true then (nv1, vH, [])
                 else emitReflectW baseName vH c hOut w pL pR nv1) = (nv2, vOut, wNds) ∧
                nv1 ≤ nv2 ∧ vOut < nv2 ∧
                (∀ nd0 ∈ wNds, ∀ a, nd0.op ≠ .lut a) ∧
                evalNodes onnxCoreQuantSem env1 wNds = some env2 ∧
                env2 vOut = some (liftFp16Tensor yW) ∧
                yW = ySpec ∧
                (∀ v, v < nv1 → env2 v = env1 v) ∧
                (∀ v, nv2 ≤ v → env2 v = env1 v) := by
            by_cases hW0 : (pL == 0 && pR == 0) = true
            · simp only [Bool.and_eq_true, beq_iff_eq] at hW0
              have hWEq : wOut = w := by omega
              have hYHEq : yH = ySpec := by
                apply tensorVal_eq_of_4d_ext (c := c) (h := hOut) (w := wOut) (by rw [hYHSh, hWEq]) rfl
                intro ci oh ow hCi hOh hOw ha hb
                have hRefW : reflectIdx w pL ow = ow := by unfold reflectIdx; simp [hW0.1, hWEq ▸ hOw]
                have hRefH : reflectIdx h pT oh < h := by
                  unfold reflectIdx; split; · omega
                  split <;> omega
                have h2 : flatIndex [1, c, h, w] [0, ci, reflectIdx h pT oh, reflectIdx w pL ow] < shapeProd xOnnx.shape := by
                  rw [hXSh, hRefW]; exact flatIndex_4d_lt hCi hRefH (hWEq ▸ hOw)
                have hS := hYSpecAt ci oh ow hCi hOh hOw hb h2
                have hH := hYHAt ci oh ow hCi hOh (hWEq ▸ hOw) (by rw [← hWEq]; exact ha) (by rw [← hRefW]; exact h2)
                rw [hS]
                have hFinA : (⟨flatIndex [1, c, hOut, wOut] [0, ci, oh, ow], ha⟩ : Fin (shapeProd yH.shape)) =
                    ⟨flatIndex [1, c, hOut, w] [0, ci, oh, ow], by rw [← hWEq]; exact ha⟩ := by
                  apply Fin.ext; dsimp only; rw [hWEq]
                rw [hFinA, hH]
                apply congrArg xOnnx.data; apply Fin.ext; dsimp only; rw [hRefW]
              exact ⟨nv1, vH, [], yH, env1, by simp [hW0], Nat.le_refl _, hVHLt,
                (fun _ h => by cases h), rfl, hYHEnv, hYHEq, (fun _ _ => rfl), (fun _ _ => rfl)⟩
            · have hW0F := Bool.eq_false_iff.mpr hW0
              have hRW := emitReflectW_sim (baseName := baseName) hc hhOutPos hw hpL hpR hVHLt hYHSh hYHEnv
              cases hEW : emitReflectW baseName vH c hOut w pL pR nv1 with
              | mk nv2 pair2 =>
                cases pair2 with
                | mk vOut wNds =>
                  rw [hEW] at hRW
                  obtain ⟨yW, env2, hNv2, hLe2, hNoLutW, hEvW, hYWEnv, hYWSh, hYWAt, hPresW, hHiW⟩ := hRW
                  have hYWEq : yW = ySpec := by
                    apply tensorVal_eq_of_4d_ext (c := c) (h := hOut) (w := wOut) hYWSh rfl
                    intro ci oh ow hCi hOh hOw ha hb
                    have hRefW : reflectIdx w pL ow < w := by
                      unfold reflectIdx; split; · omega
                      split <;> omega
                    have hRefH : reflectIdx h pT oh < h := by
                      unfold reflectIdx; split; · omega
                      split <;> omega
                    have hMid : flatIndex [1, c, hOut, w] [0, ci, oh, reflectIdx w pL ow] < shapeProd yH.shape := by
                      rw [hYHSh]; exact flatIndex_4d_lt hCi hOh hRefW
                    have hSrc : flatIndex [1, c, h, w] [0, ci, reflectIdx h pT oh, reflectIdx w pL ow] < shapeProd xOnnx.shape := by
                      rw [hXSh]; exact flatIndex_4d_lt hCi hRefH hRefW
                    rw [hYWAt ci oh ow hCi hOh hOw ha hMid, hYHAt ci oh (reflectIdx w pL ow) hCi hOh hRefW hMid hSrc,
                      hYSpecAt ci oh ow hCi hOh hOw hb hSrc]
                  exact ⟨nv2, vOut, wNds, yW, env2, by simp [hW0F], by omega, by omega,
                    hNoLutW, hEvW, hYWEnv, hYWEq, hPresW, hHiW⟩
          obtain ⟨nv2, vOut, wNds, yW, env2, hWRes, hLeW, hVOutLt, hNoLutW, hEvW, hYWEnv, hYWEq, hPresW, hHiW⟩ := hStageW
          rw [hWRes] at h11
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h11
          rcases h11 with ⟨rfl, rfl⟩
          subst hYWEq
          have hNoLutAll : ∀ nd0 ∈ hNds ++ wNds, ∀ a, nd0.op ≠ .lut a := by
            intro nd0 hnd a
            rcases List.mem_append.mp hnd with hm | hm
            · exact hNoLutH nd0 hm a
            · exact hNoLutW nd0 hm a
          have hEvAll : evalNodes onnxCoreQuantSem envCore (hNds ++ wNds) = some env2 := by
            rw [evalNodes_append, hEvH]; simp only [Option.bind_some]; exact hEvW
          refine ⟨_, env2, hEvExt, hEvAll, ?_, fun hNN => ⟨?_, ?_⟩⟩
          · exact lowerStateRel_add_mp_act hRel hFreshEnv (by omega) hVOutLt rfl hYDims
              (by rw [hLiftY]; exact hYWEnv)
              (fun v hv => (hPresW v (by omega)).trans (hPresH v hv))
              (fun v hv => (hHiW v hv).trans ((hHiH v (Nat.le_trans hLeW hv)).trans (hRel.freshCore v (Nat.le_trans hLeH (Nat.le_trans hLeW hv)))))
          · rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLutAll]; exact hEvAll
          · exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN (hYNN (hXNonNaN hNN))
      · cases h8
    · cases h7

end Vane.Proofs.E2E
