module
public import Vane.Frontend.Lower.Helpers
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimExtendedBase
import Vane.Proofs.E2E.SimHelpers.LookupConcat

public section

/-!
# Split submodule of `SimExtendedBase`/`SimDenseConvT1D` (Vane/Proofs/E2E/SimExtendedBaseLift.lean)

Content moved verbatim from the original monolithic module.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 3. Environment restriction & `evalOnnxNode` lifting
-- ============================================================================

/-- Restrict `env` to only those bindings whose names appear in `mp`. -/
def restrictOnnxValEnv (mp : OnnxLowerMap) (env : OnnxValEnv) : OnnxValEnv :=
  env.filter fun p => (lookupLowerMap mp p.1).isSome

theorem onnxValEnvLookup_restrictOnnxValEnv (mp : OnnxLowerMap) (env : OnnxValEnv) (nm : String) :
    onnxValEnvLookup (restrictOnnxValEnv mp env) nm =
      if (lookupLowerMap mp nm).isSome then onnxValEnvLookup env nm else none := by
  induction env with
  | nil => simp [restrictOnnxValEnv, onnxValEnvLookup]
  | cons p rest ih =>
    unfold restrictOnnxValEnv
    by_cases hp : (lookupLowerMap mp p.1).isSome = true
    · simp only [List.filter_cons, hp, ↓reduceIte, onnxValEnvLookup]
      by_cases hEq : (p.1 == nm) = true
      · have hNm := beq_iff_eq.mp hEq; subst hNm; simp [hp]
      · simp only [Bool.eq_false_iff.mpr hEq, Bool.false_eq_true, ↓reduceIte]
        exact ih
    · have hpF := Bool.eq_false_iff.mpr hp
      simp only [List.filter_cons, hpF, Bool.false_eq_true, ↓reduceIte]
      change onnxValEnvLookup (restrictOnnxValEnv mp rest) nm = _
      rw [ih]
      by_cases hEq : (p.1 == nm) = true
      · have hNm := beq_iff_eq.mp hEq; subst hNm; simp [hpF]
      · simp [onnxValEnvLookup, Bool.eq_false_iff.mpr hEq]

/-- Agreement predicate for lifting a successful `evalOnnxNode` step from a restricted
    `(fp16Sub, envSub)` to the full `(fp16Full, envFull)`. -/
@[expose]
def OnnxNodeEnvExtends (fp16Sub fp16Full : List OnnxInitSpec) (envSub envFull : OnnxValEnv)
    (outs : List String) : Prop :=
  (∀ nm sp, onnxFp16InitLookup fp16Sub nm = some sp → onnxFp16InitLookup fp16Full nm = some sp) ∧
  (∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv) ∧
  (∀ nm ∈ outs, (onnxValEnvLookup envFull nm).isSome = false)

theorem lookupOnnxInputs_lift {opName : String} {envSub envFull : OnnxValEnv}
    (hSub : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (names : List String) {ts : List (TensorVal UInt16)}
    (hOk : lookupOnnxInputs opName envSub names = .ok ts) :
    lookupOnnxInputs opName envFull names = .ok ts := by
  induction names generalizing ts with
  | nil => cases hOk; rfl
  | cons nm rest ih =>
    unfold lookupOnnxInputs at hOk ⊢
    cases hL : onnxValEnvLookup envSub nm with
    | none => simp [hL] at hOk
    | some tv =>
      simp only [hL] at hOk
      rw [hSub nm tv hL]
      ((try dsimp only at hOk); obtain ⟨tl, hRec, hPure⟩ := except_bind_ok hOk)
      cases hPure
      simp [bind, Except.bind, pure, Except.pure, ih hRec]

theorem checkSplitOutputsFresh_lift
    {i64 : OnnxInt64InitMap} {q : OnnxQuantInitMap} {deq : OnnxDeqWeightMap}
    {envSub envFull : OnnxValEnv} (seen names : List String)
    (hFr : ∀ nm ∈ names, (onnxValEnvLookup envFull nm).isSome = false)
    (hOk : checkSplitOutputsFresh i64 q deq envSub seen names = .ok ()) :
    checkSplitOutputsFresh i64 q deq envFull seen names = .ok () := by
  induction names generalizing seen with
  | nil => rfl
  | cons o rest ih =>
    unfold checkSplitOutputsFresh at hOk ⊢
    by_cases hE : o.isEmpty = true
    · simp [hE] at hOk
    · have hEF := Bool.eq_false_iff.mpr hE
      simp only [hEF, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
      by_cases hB : (seen.contains o || (onnxValEnvLookup envSub o).isSome ||
          (onnxInt64EnvLookup i64 o).isSome || (onnxQuantInitLookup q o).isSome ||
          (onnxDeqWeightLookup deq o).isSome) = true
      · simp only [hB, ↓reduceIte] at hOk; cases hOk
      · have hBF := Bool.eq_false_iff.mpr hB
        simp only [hBF, Bool.false_eq_true, ↓reduceIte] at hOk
        simp only [Bool.or_eq_false_iff] at hBF
        obtain ⟨⟨⟨⟨hS, _⟩, hI⟩, hQ⟩, hD⟩ := hBF
        have hEnvO : (onnxValEnvLookup envFull o).isSome = false := hFr o (by simp)
        simp only [hS, hEnvO, hI, hQ, hD, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        exact ih (o :: seen) (fun nm hM => hFr nm (List.mem_cons_of_mem _ hM)) hOk

theorem evalOnnxSplitOutputsAux_lift (x : TensorVal UInt16) (ax offset : Nat)
    (envSub envFull : OnnxValEnv) (names : List String) (sizes : List Nat)
    {envSub' : OnnxValEnv}
    (hOk : evalOnnxSplitOutputsAux x ax offset envSub names sizes = .ok envSub') :
    ∃ added : OnnxValEnv,
      envSub' = added ++ envSub ∧
      (∀ p ∈ added, p.1 ∈ names) ∧
      evalOnnxSplitOutputsAux x ax offset envFull names sizes = .ok (added ++ envFull) := by
  induction names generalizing offset envSub envFull sizes envSub' with
  | nil =>
    cases sizes with
    | nil => cases hOk; exact ⟨[], rfl, (fun _ hm => by cases hm), rfl⟩
    | cons _ _ => cases hOk
  | cons o rest ih =>
    cases sizes with
    | nil => cases hOk
    | cons sz restSz =>
      unfold evalOnnxSplitOutputsAux at hOk
      dsimp only at hOk
      cases hSl : evalSlice ((Array.replicate x.shape.length 0).set! ax offset)
          (x.shape.toArray.set! ax (offset + sz)) (Array.replicate x.shape.length 1) x with
      | none => rw [hSl] at hOk; cases hOk
      | some y =>
        rw [hSl] at hOk; dsimp only at hOk
        ((try dsimp only at hOk); obtain ⟨hDims, h1⟩ := except_ite_throw_any hOk)
        obtain ⟨added, hEqSub, hMem, hFullRec⟩ := ih (offset + sz) ((o, y) :: envSub) ((o, y) :: envFull) restSz h1
        refine ⟨added ++ [(o, y)], by simpa [List.append_assoc] using hEqSub, fun p hp => ?_, ?_⟩
        · rcases List.mem_append.mp hp with hp1 | hp2
          · exact List.mem_cons_of_mem _ (hMem p hp1)
          · simp only [List.mem_singleton] at hp2; subst hp2; exact List.mem_cons_self
        · unfold evalOnnxSplitOutputsAux
          have hSl' : evalSlice ((Array.replicate x.shape.length 0).setIfInBounds ax offset)
              (x.shape.set ax (offset + sz)).toArray (Array.replicate x.shape.length 1) x = some y := by
            simpa [Array.set!_eq_setIfInBounds, split_slice_args_eq] using hSl
          simpa [hSl', hDims, List.append_assoc] using hFullRec

theorem evalOnnxPeBinary_lift {opName : String} {op : ElemBinaryOp}
    {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hBin : evalOnnxPeBinary opName op envSub nd = .ok envSub') :
    ∃ y, envSub' = (nd.outputs[0]!, y) :: envSub ∧
      evalOnnxPeBinary opName op envFull nd = .ok ((nd.outputs[0]!, y) :: envFull) := by
  unfold evalOnnxPeBinary at hBin ⊢
  ((try dsimp only at hBin); obtain ⟨hIO, h5⟩ := except_ite_throw_any hBin); ((try dsimp only at h5); obtain ⟨hAt, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7)
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h8 | some x =>
  simp only [hX] at h8
  cases hY : onnxValEnvLookup envSub nd.inputs[1]! with | none => simp [hY] at h8 | some y =>
  simp only [hY] at h8
  cases hB : onnxBroadcastShape? x.shape y.shape with | none => simp [hB] at h8 | some bs =>
  simp only [hB] at h8
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false := by
    have hList := array_toList_singleton hOut
    exact hFrOut _ (by rw [hList]; simp)
  cases hEv : evalCoreBinaryVal op x y { shape := bs.toArray, dtype := .fp16 } with
  | some ys =>
    cases ys with
    | cons z zs =>
      cases zs with
      | nil =>
        simp only [hEv, pure, Except.pure, Except.ok.injEq] at h8
        exact ⟨z, h8.symm, by simp [hIO, hAt, hNe, hFr0, hEnv _ _ hX, hEnv _ _ hY, hB, hEv]; rfl⟩
      | cons _ _ =>
        simp only [hEv] at h8
        cases hFb : evalOnnxPeBinary2DFallback op x y bs with
        | none => simp [hFb] at h8
        | some z =>
          simp only [hFb, pure, Except.pure, Except.ok.injEq] at h8
          exact ⟨z, h8.symm, by simp [hIO, hAt, hNe, hFr0, hEnv _ _ hX, hEnv _ _ hY, hB, hEv, hFb]; rfl⟩
    | nil =>
      simp only [hEv] at h8
      cases hFb : evalOnnxPeBinary2DFallback op x y bs with
      | none => simp [hFb] at h8
      | some z =>
        simp only [hFb, pure, Except.pure, Except.ok.injEq] at h8
        exact ⟨z, h8.symm, by simp [hIO, hAt, hNe, hFr0, hEnv _ _ hX, hEnv _ _ hY, hB, hEv, hFb]; rfl⟩
  | none =>
    simp only [hEv] at h8
    cases hFb : evalOnnxPeBinary2DFallback op x y bs with
    | none => simp [hFb] at h8
    | some z =>
      simp only [hFb, pure, Except.pure, Except.ok.injEq] at h8
      exact ⟨z, h8.symm, by simp [hIO, hAt, hNe, hFr0, hEnv _ _ hX, hEnv _ _ hY, hB, hEv, hFb]; rfl⟩

theorem evalOnnxConv1DExtended_lift {attrs : OnnxConv1DAttrs} {cin win cout cinW : Nat}
    {x w : TensorVal UInt16} {b? : Option (TensorVal UInt16)} {outName : String}
    {envSub envSub' envFull : OnnxValEnv}
    (h : evalOnnxConv1DExtended attrs cin win cout cinW x w b? outName envSub = .ok envSub') :
    ∃ y, envSub' = [(outName, y)] ++ envSub ∧
      evalOnnxConv1DExtended attrs cin win cout cinW x w b? outName envFull = .ok ([(outName, y)] ++ envFull) := by
  unfold evalOnnxConv1DExtended at h ⊢
  ((try dsimp only at h); obtain ⟨rc, hRc, h1⟩ := except_bind_ok h)
  rw [hRc]; simp only [except_bind_ok_eq]
  cases hx4 : evalReshape #[1, cin, 1, win] x with | none => simp [hx4] at h1 | some x4 =>
  simp only [hx4] at h1 ⊢
  cases hxT : evalTranspose #[0, 1, 3, 2] x4 with | none => simp [hxT] at h1 | some xT =>
  simp only [hxT] at h1 ⊢
  cases hw4 : evalReshape #[cout, cinW, rc.k, 1] w with | none => simp [hw4] at h1 | some w4 =>
  simp only [hw4] at h1 ⊢
  by_cases hSt : (rc.stride == 1 || rc.stride == 2) = true
  · simp only [hSt, ↓reduceIte] at h1 ⊢
    cases hEv : evalCoreConvVal rc.k 1 rc.stride 1 #[rc.pl, 0, rc.pr, 0] rc.groups .none xT w4 b? { shape := #[1, cout, rc.hout, 1], dtype := .fp16 } with
    | none => simp [hEv, throw, MonadExcept.throw, bind, Except.bind] at h1
    | some ys =>
      cases ys with
      | nil => simp [hEv, throw, MonadExcept.throw, bind, Except.bind] at h1
      | cons yT rest =>
        cases rest with
        | nil =>
          simp only [hEv, except_bind_pure] at h1 ⊢
          cases hy4 : evalTranspose #[0, 1, 3, 2] yT with | none => simp [hy4] at h1 | some y4 =>
          simp only [hy4] at h1 ⊢
          cases hy : evalReshape #[1, cout, rc.hout] y4 with | none => simp [hy] at h1 | some y =>
          simp only [hy, pure, Except.pure, Except.ok.injEq] at h1 ⊢; exact ⟨y, h1.symm, rfl⟩
        | cons _ _ => simp [hEv, throw, MonadExcept.throw, bind, Except.bind] at h1
  · simp only [hSt, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    cases hEv : evalCoreConvVal rc.k 1 1 1 #[rc.pl, 0, rc.pr, 0] rc.groups .none xT w4 b? { shape := #[1, cout, rc.hfull, 1], dtype := .fp16 } with
    | none => simp [hEv, throw, MonadExcept.throw, bind, Except.bind] at h1
    | some ys =>
      cases ys with
      | nil => simp [hEv, throw, MonadExcept.throw, bind, Except.bind] at h1
      | cons yFull rest =>
        cases rest with
        | nil =>
          simp only [hEv] at h1 ⊢
          cases hSl : evalSlice #[0, 0, 0, 0] #[1, cout, (rc.hout - 1) * rc.stride + 1, 1] #[1, 1, rc.stride, 1] yFull with
          | none => simp [hSl, throw, MonadExcept.throw, bind, Except.bind] at h1
          | some yT =>
            simp only [hSl, except_bind_pure] at h1 ⊢
            cases hy4 : evalTranspose #[0, 1, 3, 2] yT with | none => simp [hy4] at h1 | some y4 =>
            simp only [hy4] at h1 ⊢
            cases hy : evalReshape #[1, cout, rc.hout] y4 with | none => simp [hy] at h1 | some y =>
            simp only [hy, pure, Except.pure, Except.ok.injEq] at h1 ⊢; exact ⟨y, h1.symm, rfl⟩
        | cons _ _ => simp [hEv, throw, MonadExcept.throw, bind, Except.bind] at h1

theorem evalOnnxConvQuant1D_lift {fp16Sub fp16Full : List OnnxInitSpec}
    {envSub envSub' envFull : OnnxValEnv} {deq : OnnxDeqWeightMap} {nd : OnnxNode}
    (hFp : ∀ nm sp, onnxFp16InitLookup fp16Sub nm = some sp → onnxFp16InitLookup fp16Full nm = some sp)
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hC : evalOnnxConvQuant1D fp16Sub envSub deq nd = .ok envSub') :
    ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxConvQuant1D fp16Full envFull deq nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxConvQuant1D at hC ⊢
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
  rcases x with ⟨xSh, xData⟩; rcases w with ⟨wSh, wQ, wW⟩; dsimp only at h7 ⊢
  split at h7
  · ((try dsimp only at h7); obtain ⟨hK, h8⟩ := except_ite_throw_any h7); simp only [hK, Bool.false_eq_true, ↓reduceIte]
    cases hBOpt : (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) with
    | none =>
      simp only [hBOpt, except_bind_pure] at h8 ⊢
      ((try dsimp only at h8); obtain ⟨a, hA, h9⟩ := except_bind_ok h8); ((try dsimp only at h9); obtain ⟨rc, hRc, h10⟩ := except_bind_ok h9)
      ((try dsimp only at h10); obtain ⟨h1, h11⟩ := except_ite_throw_any h10); ((try dsimp only at h11); obtain ⟨h2, h12⟩ := except_ite_throw_any h11); ((try dsimp only at h12); obtain ⟨h3, h13⟩ := except_ite_throw_any h12); ((try dsimp only at h13); obtain ⟨h4b, h14⟩ := except_ite_throw_any h13)
      rw [hA]; simp only [except_bind_ok_eq]
      rw [hRc]; simp only [except_bind_ok_eq, h1, h2, h3, h4b, Bool.false_eq_true, ↓reduceIte]
      split at h14
      · split at h14
        · split at h14
          · split at h14
            · rename_i y _; cases h14; exact ⟨y, rfl, rfl⟩
            · cases h14
          · cases h14
        · cases h14
      · cases h14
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
          ((try dsimp only at h10); obtain ⟨h1, h11⟩ := except_ite_throw_any h10); ((try dsimp only at h11); obtain ⟨h2, h12⟩ := except_ite_throw_any h11); ((try dsimp only at h12); obtain ⟨h3, h13⟩ := except_ite_throw_any h12); ((try dsimp only at h13); obtain ⟨h4b, h14⟩ := except_ite_throw_any h13)
          rw [hA]; simp only [except_bind_ok_eq]
          rw [hRc]; simp only [except_bind_ok_eq, h1, h2, h3, h4b, Bool.false_eq_true, ↓reduceIte]
          split at h14
          · split at h14
            · split at h14
              · split at h14
                · rename_i y _; cases h14; exact ⟨y, rfl, rfl⟩
                · cases h14
              · cases h14
            · cases h14
          · cases h14
  · cases h7


end Vane.Proofs.E2E
