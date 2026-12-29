module

public import Vane.Proofs.E2E.OnnxCoreSem
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.Surface
import Vane.Proofs.BackendDag.Matmul
import Vane.Proofs.CoreToHwx.Common.Fp16Lift

public section

/-!
# ONNX → CoreIR Simulation Helpers — `Lowering` (`Vane.Proofs.E2E.SimHelpers.Lowering`)

Frontend lowering validation & shape-inversion helpers, ONNX/GEMM parsing, and CoreIR binary/matmul evaluation helpers; first submodule of `Vane.Proofs.E2E.SimHelpers`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Pool
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- Frontend Lowering Validation & Shape Inversion Helpers
-- ============================================================================

@[expose] def IsSupportedPeBin (bop : ElemBinaryOp) : Prop :=
  bop = .sub ∨ bop = .add ∨ bop = .mul ∨ bop = .div

theorem checkUnshiftedGeneralLut_ok {opName : String} {lspec : Lut.LutSpec}
    (h : checkUnshiftedGeneralLut opName lspec = .ok ()) :
    ∃ tbl preScale, extractNeActOp? (.lut lspec) = some (.generalLut tbl preScale none) := by
  unfold checkUnshiftedGeneralLut at h
  cases hEx : extractNeActOp? (.lut lspec) with
  | none => simp [hEx] at h
  | some desc =>
    rw [hEx] at h
    cases desc with
    | generalLut tbl preScale shift? =>
      cases shift? with
      | none => exact ⟨tbl, preScale, rfl⟩
      | some _ => simp at h
    | _ => simp at h

theorem validateOnnxActShape_ok {opName : String} {sh : List Nat} {d : TensorDims}
    (h : validateOnnxActShape opName sh = .ok d) :
    logicalToDims? sh = some d ∧ (sh.length = 4 ∨ sh.length = 2) := by
  unfold validateOnnxActShape at h
  obtain ⟨hLen, h1⟩ := except_ite_throw_ok h
  cases hD : logicalToDims? sh with
  | none => simp [hD] at h1
  | some d' =>
    simp only [hD] at h1
    obtain ⟨⟨⟩, _, h2⟩ := except_bind_ok h1
    cases h2
    simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hLen
    exact ⟨rfl, hLen⟩

theorem resolveOnnxClip_props {loWord hiWord : UInt16}
    {actSpec : Lut.NeActSpec} {lo hi : UInt16}
    (h : resolveOnnxClip loWord hiWord = .ok (actSpec, lo, hi)) :
    isFiniteNormF16 lo = true ∧
    isFiniteNormF16 hi = true ∧
    ∃ desc, extractNeActOp? actSpec = some desc ∧
      (∀ u, onnxFp16Clip lo hi u = onnxNeActEval desc u) ∧
      (∀ u, isF16NaN u = false → onnxFp16Clip lo hi u = desc.eval u) := by
  unfold resolveOnnxClip at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨hNormOk, h2⟩ := except_ite_throw_ok h1
  obtain ⟨_, h3⟩ := except_ite_throw_ok h2
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hNormOk
  obtain ⟨hLoN, hHiN⟩ := hNormOk
  by_cases hR6 : (neNorm loWord == 0x0000 && neNorm hiWord == 0x4600) = true
  · simp only [hR6, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3
    rcases h3 with ⟨rfl, rfl, rfl⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hR6
    refine ⟨hLoN, hHiN, .relu6, rfl, fun u => ?_, fun u hU => ?_⟩
    · simp only [onnxNeActEval, hR6.1, hR6.2]
    · unfold onnxFp16Clip NeActOpDesc.eval; rw [hU, hR6.1, hR6.2]; rfl
  · have hR6F : (neNorm loWord == 0x0000 && neNorm hiWord == 0x4600) = false :=
      Bool.eq_false_iff.mpr hR6
    simp only [hR6F, Bool.false_eq_true, ↓reduceIte] at h3
    cases hEx : extractNeActOp? (.lut (.clip (Float16.f16ToFloat (neNorm loWord)) (Float16.f16ToFloat (neNorm hiWord)))) with
    | none => simp [hEx] at h3
    | some desc =>
      rw [hEx] at h3
      cases desc with
      | clip lo' hi' =>
        dsimp only at h3
        by_cases hEq : (lo' == neNorm loWord && hi' == neNorm hiWord) = true
        · simp only [hEq, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3
          rcases h3 with ⟨rfl, rfl, rfl⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hEq
          rw [hEq.1, hEq.2] at hEx
          refine ⟨hLoN, hHiN, .clip (neNorm loWord) (neNorm hiWord), hEx, fun _ => rfl, fun u hU => ?_⟩
          unfold onnxFp16Clip NeActOpDesc.eval; rw [hU]; rfl
        · have hEqF : (lo' == neNorm loWord && hi' == neNorm hiWord) = false :=
            Bool.eq_false_iff.mpr hEq
          simp only [hEqF, Bool.false_eq_true, ↓reduceIte] at h3
          cases h3
      | copy | relu | relu6 | abs | sign | threshold _ | thresholdedRelu _
      | clampMax _ | clampMin _ | generalLut _ _ _ =>
        cases h3

theorem checkOutFresh_ok {opName : String} {mp : OnnxLowerMap} {outName : String}
    (h : checkOutFresh opName mp outName = .ok ()) :
    outName.isEmpty = false ∧ (lookupLowerMap mp outName).isSome = false := by
  unfold checkOutFresh at h
  obtain ⟨hNe, h1⟩ := except_ite_throw_ok h
  obtain ⟨hNotDup, _⟩ := except_ite_throw_ok h1
  exact ⟨hNe, hNotDup⟩

theorem lookupActivation_ok {opName : String} {mp : OnnxLowerMap} {name : String}
    {vid : ValueId} {sh : List Nat}
    (h : lookupActivation opName mp name = .ok (vid, sh)) :
    lookupLowerMap mp name = some (vid, sh, false) := by
  unfold lookupActivation at h
  cases hLu : lookupLowerMap mp name with
  | none => simp [hLu] at h
  | some triple =>
    rcases triple with ⟨v, s, isC⟩
    simp only [hLu] at h
    obtain ⟨hNotC, hPure⟩ := except_ite_throw_ok h
    cases hPure
    simp [hNotC]

theorem lookupConstTensor_ok {opName : String} {mp : OnnxLowerMap} {name : String}
    {vid : ValueId} {sh : List Nat}
    (h : lookupConstTensor opName mp name = .ok (vid, sh)) :
    lookupLowerMap mp name = some (vid, sh, true) := by
  unfold lookupConstTensor at h
  cases hLu : lookupLowerMap mp name with
  | none => simp [hLu] at h
  | some triple =>
    rcases triple with ⟨v, s, isC⟩
    simp only [hLu] at h
    obtain ⟨hNotNotC, hPure⟩ := except_ite_throw_ok h
    cases hPure
    have hIsC : isC = true := by cases isC <;> simp at hNotNotC ⊢
    simp [hIsC]

theorem lookupOptionalConstInit_ok {opName : String} {mp : OnnxLowerMap}
    {name? : Option String} {info? : Option (ValueId × List Nat)}
    (h : lookupOptionalConstInit opName mp name? = .ok info?) :
    (name? = none ∧ info? = none) ∨
    (∃ nm vid sh, name? = some nm ∧ info? = some (vid, sh) ∧
      lookupLowerMap mp nm = some (vid, sh, true)) := by
  unfold lookupOptionalConstInit at h
  cases name? with
  | none => cases h; exact Or.inl ⟨rfl, rfl⟩
  | some nm =>
    obtain ⟨⟨vid, sh⟩, hConst, hPure⟩ := except_bind_ok h
    cases hPure
    exact Or.inr ⟨nm, vid, sh, rfl, rfl, lookupConstTensor_ok hConst⟩

theorem expectShape1CHW_ok {opName : String} {sh : List Nat} {c h w : Nat}
    (hOk : expectShape1CHW opName sh = .ok (c, h, w)) :
    sh = [1, c, h, w] := by
  unfold expectShape1CHW at hOk
  split at hOk
  · cases hOk; rfl
  · cases hOk

theorem expectShape1C11_ok {opName : String} {sh : List Nat} {c : Nat}
    (hOk : expectShape1C11 opName sh = .ok c) :
    sh = [1, c, 1, 1] := by
  unfold expectShape1C11 at hOk
  split at hOk
  · cases hOk; rfl
  · cases hOk

theorem expectShape1C_ok {opName : String} {sh : List Nat} {c : Nat}
    (hOk : expectShape1C opName sh = .ok c) :
    sh = [1, c] := by
  unfold expectShape1C at hOk
  split at hOk
  · cases hOk; rfl
  · cases hOk

theorem expectShape2D_ok {opName : String} {sh : List Nat} {r c : Nat}
    (hOk : expectShape2D opName sh = .ok (r, c)) :
    sh = [r, c] := by
  unfold expectShape2D at hOk
  split at hOk
  · cases hOk; rfl
  · cases hOk

/-- Shared shape-inversion helper for 4D `[1, C, H, W]` or 3D `[1, C, T]` input resolvers
    (such as `resolveBatchNormInputShape` and `resolvePadInputShape`). -/
theorem resolveShape1CHWOr1CT_ok
    {err4 : Nat → Nat → Nat → String} {err3 : Nat → Nat → String} {errOther : List Nat → String}
    {xShape : List Nat} {is3D : Bool} {c h w : Nat}
    (hOk : (match xShape with
      | [1, c, h, w] =>
        if c == 0 || h == 0 || w == 0 || c > 65535 || h > 65535 || w > 65535 then
          throw (err4 c h w)
        else
          pure (false, c, h, w)
      | [1, c, t] =>
        if c == 0 || t == 0 || c > 65535 || t > 65535 then
          throw (err3 c t)
        else
          pure (true, c, 1, t)
      | other =>
        throw (errOther other) : Except String (Bool × Nat × Nat × Nat)) = .ok (is3D, c, h, w)) :
    (0 < c ∧ c ≤ 65535) ∧ (0 < h ∧ h ≤ 65535) ∧ (0 < w ∧ w ≤ 65535) ∧
    ((is3D = false ∧ xShape = [1, c, h, w]) ∨ (is3D = true ∧ h = 1 ∧ xShape = [1, c, w])) := by
  split at hOk
  · rename_i c0 h0 w0
    split at hOk
    · cases hOk
    · rename_i hBnd
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hOk
      rcases hOk with ⟨rfl, rfl, rfl, rfl⟩
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hBnd
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        Or.inl ⟨rfl, rfl⟩⟩
  · rename_i c0 t0
    split at hOk
    · cases hOk
    · rename_i hBnd
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hOk
      rcases hOk with ⟨rfl, rfl, rfl, rfl⟩
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hBnd
      exact ⟨⟨by omega, by omega⟩, ⟨by decide, by decide⟩, ⟨by omega, by omega⟩,
        Or.inr ⟨rfl, rfl, rfl⟩⟩
  · cases hOk

theorem checkGemmBiasShape_ok {cInfo? : Option (ValueId × List Nat)} {cout : Nat}
    (hOk : checkGemmBiasShape cInfo? cout = .ok ()) :
    ∀ c, cInfo? = some c → c.2 = [cout] := by
  intro c hc
  unfold checkGemmBiasShape at hOk
  rw [hc] at hOk
  rcases c with ⟨cVid, cSh⟩
  dsimp only at hOk
  split at hOk
  · cases hOk
  · rename_i hF; simpa [bne_eq_false_iff_eq] using hF

/-- Lift an ONNX `TensorVal UInt16` to its canonical CoreIR shape via `onnxShapeToCoreShape`
    (wrapping 2D `[M, K]` with `M ≥ 2, K ≥ 1` as `[1, M, K]` while preserving flat data order). -/
@[expose] def liftOnnxToCoreTensorVal (tv : TensorVal UInt16) : TensorVal UInt16 where
  shape := onnxShapeToCoreShape tv.shape
  data := fun idx => tv.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt (shapeProd_onnxShapeToCoreShape tv.shape)⟩

theorem liftOnnxToCoreTensorVal_shape (tv : TensorVal UInt16) :
    (liftOnnxToCoreTensorVal tv).shape = onnxShapeToCoreShape tv.shape := rfl

theorem tensorVal_mk_eq_lift {α : Type} {s1 s2 : List Nat}
    (hs : s1 = s2) (d1 : Fin (shapeProd s1) → α) (d2 : Fin (shapeProd s2) → α)
    (hd : ∀ (i : Fin (shapeProd s1)), d1 i = d2 ⟨i.val, hs ▸ i.isLt⟩) :
    (⟨s1, d1⟩ : TensorVal α) = ⟨s2, d2⟩ := by
  subst hs
  congr 1
  funext i
  exact hd i

theorem liftOnnxToCoreTensorVal_eq_self (tv : TensorVal UInt16)
    (h : onnxShapeToCoreShape tv.shape = tv.shape) :
    liftOnnxToCoreTensorVal tv = tv := by
  cases tv with
  | mk sh data =>
    exact tensorVal_mk_eq_lift h _ _ (fun _ => rfl)

theorem liftOnnxToCoreTensorVal_of_logicalToDims {tv : TensorVal UInt16} {d : TensorDims}
    (h : logicalToDims? tv.shape = some d) :
    liftOnnxToCoreTensorVal tv = tv :=
  liftOnnxToCoreTensorVal_eq_self tv (onnxShapeToCoreShape_of_logicalToDims? h)

theorem alignToLogical_onnxShapeToCoreShape {sh outSh : List Nat} {outD d : TensorDims}
    (hOut : logicalToDims? outSh = some outD)
    (hAlign : alignToLogical? sh outSh = some d) :
    alignToLogical? (onnxShapeToCoreShape sh) outSh = some d ∧
    (onnxShapeToCoreShape sh).length ≤ outSh.length := by
  cases hSh : sh with
  | nil => simp [onnxShapeToCoreShape, hSh] at hAlign ⊢; exact hAlign
  | cons a r1 =>
    cases r1 with
    | nil =>
      rw [hSh] at hAlign
      have hLen : [a].length ≤ outSh.length := by
        unfold alignToLogical? at hAlign
        split at hAlign
        · cases hAlign
        · rename_i hCond
          simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, Nat.not_lt] at hCond
          exact hCond.2
      simpa [onnxShapeToCoreShape] using And.intro hAlign hLen
    | cons b r2 =>
      cases r2 with
      | cons c r3 =>
        rw [hSh] at hAlign
        have hLen : (a :: b :: c :: r3).length ≤ outSh.length := by
          unfold alignToLogical? at hAlign
          split at hAlign
          · cases hAlign
          · rename_i hCond
            simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, Nat.not_lt] at hCond
            exact hCond.2
        simpa [onnxShapeToCoreShape] using And.intro hAlign hLen
      | nil =>
        rw [hSh] at hAlign
        by_cases hLift : (a >= 2 && b >= 1) = true
        · have hLiftProps : 2 ≤ a ∧ 1 ≤ b := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hLift; exact hLift
          have hCore : onnxShapeToCoreShape [a, b] = [1, a, b] := by
            simp [onnxShapeToCoreShape, hLift]
          rw [hCore]
          unfold logicalToDims? at hOut
          split at hOut
          · rename_i cO hO wO
            have hOutLen : ([1, cO, hO, wO] : List Nat).length = 4 := rfl
            refine ⟨?_, by simp⟩
            unfold alignToLogical? at hAlign ⊢
            simp only [List.all_cons, List.all_nil, Bool.and_true,
              List.length_cons, List.length_nil] at hAlign ⊢
            have hPos2 : (a > 0 && b > 0) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
            simp only [hPos2, Bool.not_true, Bool.false_or, Nat.not_lt.mpr (by omega : 2 ≤ 4),
              Nat.not_lt.mpr (by omega : 3 ≤ 4), decide_false, Bool.false_eq_true, ↓reduceIte] at hAlign ⊢
            simpa [List.replicate] using hAlign
          · rename_i hO mO kO
            refine ⟨?_, by simp⟩
            unfold alignToLogical? at hAlign ⊢
            simp only [List.all_cons, List.all_nil, Bool.and_true,
              List.length_cons, List.length_nil] at hAlign ⊢
            have hPos2 : (a > 0 && b > 0) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
            simp only [hPos2, Bool.not_true, Bool.false_or, Nat.not_lt.mpr (by omega : 2 ≤ 3),
              Nat.not_lt.mpr (by omega : 3 ≤ 3), decide_false, Bool.false_eq_true, ↓reduceIte] at hAlign ⊢
            simpa [List.replicate] using hAlign
          · rename_i cO
            unfold alignToLogical? at hAlign
            simp only [List.all_cons, List.all_nil, Bool.and_true, List.length_cons, List.length_nil] at hAlign
            split at hAlign
            · cases hAlign
            · simp only [Nat.sub_self, List.replicate_zero, List.nil_append] at hAlign
              split at hAlign
              · rename_i hEq; cases hEq
              · rename_i hEq; cases hEq
              · rename_i cX _ hEq _
                injection hEq with h1 _
                omega
              · cases hAlign
          · cases hOut
        · have hF : (a >= 2 && b >= 1) = false := Bool.eq_false_iff.mpr hLift
          have hCore : onnxShapeToCoreShape [a, b] = [a, b] := by
            simp [onnxShapeToCoreShape, hF]
          rw [hCore]
          have hLen : [a, b].length ≤ outSh.length := by
            unfold alignToLogical? at hAlign
            split at hAlign
            · cases hAlign
            · rename_i hCond
              simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, Nat.not_lt] at hCond
              exact hCond.2
          exact ⟨hAlign, hLen⟩

theorem evalCoreBinaryVal_liftOnnxToCore
    (bop : ElemBinaryOp) (hBop : IsSupportedPeBin bop)
    (hDiv : bop = .div → (extractNeActOp? (.lut .inverse)).isSome = true)
    (lhs rhs : TensorVal UInt16) (lhsIsC rhsIsC : Bool)
    (outSh : List Nat) (outD lhsD rhsD : TensorDims)
    (hOutD : logicalToDims? outSh = some outD)
    (hAlignL : alignToLogical? lhs.shape outSh = some lhsD)
    (hAlignR : alignToLogical? rhs.shape outSh = some rhsD)
    (hRank : max lhs.shape.length rhs.shape.length = outSh.length)
    (hBc : bcastCompatible lhsD rhsD outD = true) :
    evalCoreBinaryVal bop
      (if lhsIsC then lhs else liftOnnxToCoreTensorVal lhs)
      (if rhsIsC then rhs else liftOnnxToCoreTensorVal rhs)
      { shape := outSh.toArray, dtype := .fp16 } =
    evalCoreBinaryVal bop lhs rhs { shape := outSh.toArray, dtype := .fp16 } := by
  have hLPos := alignToLogical_pos hAlignL
  have hRPos := alignToLogical_pos hAlignR
  obtain ⟨hOutBcast, hBxL, hBxR⟩ := bcastCompatible_props hLPos hRPos hBc
  have hProdL := shapeProd_of_alignToLogical hAlignL
  have hProdR := shapeProd_of_alignToLogical hAlignR
  obtain ⟨hAlignLCore, hLenLCore⟩ := alignToLogical_onnxShapeToCoreShape hOutD hAlignL
  obtain ⟨hAlignRCore, hLenRCore⟩ := alignToLogical_onnxShapeToCoreShape hOutD hAlignR
  let a : TensorVal UInt16 := if lhsIsC then lhs else liftOnnxToCoreTensorVal lhs
  let b : TensorVal UInt16 := if rhsIsC then rhs else liftOnnxToCoreTensorVal rhs
  have hAlignL'' : alignToLogical? a.shape outSh = some lhsD := by
    cases lhsIsC <;> simpa [a, liftOnnxToCoreTensorVal_shape] using
      (by first | exact hAlignL | exact hAlignLCore)
  have hAlignR'' : alignToLogical? b.shape outSh = some rhsD := by
    cases rhsIsC <;> simpa [b, liftOnnxToCoreTensorVal_shape] using
      (by first | exact hAlignR | exact hAlignRCore)
  have hProdL'' := shapeProd_of_alignToLogical hAlignL''
  have hProdR'' := shapeProd_of_alignToLogical hAlignR''
  have hLenGeL : lhs.shape.length ≤ a.shape.length ∧ a.shape.length ≤ outSh.length := by
    cases lhsIsC
    · refine ⟨?_, hLenLCore⟩
      change lhs.shape.length ≤ (onnxShapeToCoreShape lhs.shape).length
      unfold onnxShapeToCoreShape; split
      · split <;> simp [*]
      · exact Nat.le_refl _
    · dsimp only [a]; exact ⟨Nat.le_refl _, hRank ▸ Nat.le_max_left _ _⟩
  have hLenGeR : rhs.shape.length ≤ b.shape.length ∧ b.shape.length ≤ outSh.length := by
    cases rhsIsC
    · refine ⟨?_, hLenRCore⟩
      change rhs.shape.length ≤ (onnxShapeToCoreShape rhs.shape).length
      unfold onnxShapeToCoreShape; split
      · split <;> simp [*]
      · exact Nat.le_refl _
    · dsimp only [b]; exact ⟨Nat.le_refl _, hRank ▸ Nat.le_max_right _ _⟩
  have hRankB : (max lhs.shape.length rhs.shape.length != outSh.length) = false := by simp [hRank]
  have hRankB' : (max a.shape.length b.shape.length != outSh.length) = false := by
    have : max a.shape.length b.shape.length = outSh.length := by omega
    simp [this]
  have hFp : (DType.fp16 != DType.fp16) = false := rfl
  have hTenL : tensorValToTensorAligned lhsD a hProdL'' =
      tensorValToTensorAligned lhsD lhs hProdL := by
    cases lhsIsC <;> (funext ch r col; rfl)
  have hTenR : tensorValToTensorAligned rhsD b hProdR'' =
      tensorValToTensorAligned rhsD rhs hProdR := by
    cases rhsIsC <;> (funext ch r col; rfl)
  have hEvalPe : ∀ (u v : TensorVal UInt16)
      (hAL : alignToLogical? u.shape outSh = some lhsD)
      (hAR : alignToLogical? v.shape outSh = some rhsD)
      (hRB : (max u.shape.length v.shape.length != outSh.length) = false)
      (hPL : shapeProd u.shape = lhsD.c * (lhsD.h * lhsD.w))
      (hPR : shapeProd v.shape = rhsD.c * (rhsD.h * rhsD.w))
      (peBin : PeBinOp),
      coreBinaryToPeBinOp? bop = some peBin →
      evalCoreBinaryVal bop u v { shape := outSh.toArray, dtype := .fp16 } =
        some [tensorToTensorValLogical outSh outD hOutD fun ch r col =>
          peF16Binary (peBinOpToMachine peBin)
            ((tensorValToTensorAligned lhsD u hPL).bget hBxL ch r col)
            ((tensorValToTensorAligned rhsD v hPR).bget hBxR ch r col)] := by
    intro u v hAL hAR hRB hPL hPR peBin hPe
    unfold evalCoreBinaryVal
    simp only [hFp, Bool.false_eq_true, ↓reduceIte, List.toList_toArray, hRB, hAL, hAR]
    split
    · rename_i hOutN; rw [hOutD] at hOutN; cases hOutN
    · rename_i outD' hOut'
      have hEq := Option.some.inj (hOut'.symm.trans hOutD)
      subst hEq
      rw [dite_eq_left ⟨hPL, hPR, hOutBcast⟩, dite_eq_left ⟨hBxL, hBxR⟩, hPe]
  have hEvalDiv : ∀ (u v : TensorVal UInt16)
      (hAL : alignToLogical? u.shape outSh = some lhsD)
      (hAR : alignToLogical? v.shape outSh = some rhsD)
      (hRB : (max u.shape.length v.shape.length != outSh.length) = false)
      (hPL : shapeProd u.shape = lhsD.c * (lhsD.h * lhsD.w))
      (hPR : shapeProd v.shape = rhsD.c * (rhsD.h * rhsD.w))
      (invAct : NeActOpDesc),
      coreBinaryToPeBinOp? bop = none →
      extractNeActOp? (.lut .inverse) = some invAct →
      evalCoreBinaryVal bop u v { shape := outSh.toArray, dtype := .fp16 } =
        some [tensorToTensorValLogical outSh outD hOutD fun ch r col =>
          peF16Binary .mul
            ((tensorValToTensorAligned lhsD u hPL).bget hBxL ch r col)
            (invAct.eval ((tensorValToTensorAligned rhsD v hPR).bget hBxR ch r col))] := by
    intro u v hAL hAR hRB hPL hPR invAct hPe hInv
    unfold evalCoreBinaryVal
    simp only [hFp, Bool.false_eq_true, ↓reduceIte, List.toList_toArray, hRB, hAL, hAR]
    split
    · rename_i hOutN; rw [hOutD] at hOutN; cases hOutN
    · rename_i outD' hOut'
      have hEq := Option.some.inj (hOut'.symm.trans hOutD)
      subst hEq
      rw [dite_eq_left ⟨hPL, hPR, hOutBcast⟩, dite_eq_left ⟨hBxL, hBxR⟩, hPe, hInv]
  change evalCoreBinaryVal bop a b _ = _
  rcases hBop with rfl | rfl | rfl | rfl
  · rw [hEvalPe a b hAlignL'' hAlignR'' hRankB' hProdL'' hProdR'' .sub rfl,
        hEvalPe lhs rhs hAlignL hAlignR hRankB hProdL hProdR .sub rfl, hTenL, hTenR]
  · rw [hEvalPe a b hAlignL'' hAlignR'' hRankB' hProdL'' hProdR'' .add rfl,
        hEvalPe lhs rhs hAlignL hAlignR hRankB hProdL hProdR .add rfl, hTenL, hTenR]
  · rw [hEvalPe a b hAlignL'' hAlignR'' hRankB' hProdL'' hProdR'' .mul rfl,
        hEvalPe lhs rhs hAlignL hAlignR hRankB hProdL hProdR .mul rfl, hTenL, hTenR]
  · obtain ⟨invAct, hInv⟩ := Option.isSome_iff_exists.mp (hDiv rfl)
    rw [hEvalDiv a b hAlignL'' hAlignR'' hRankB' hProdL'' hProdR'' invAct rfl hInv,
        hEvalDiv lhs rhs hAlignL hAlignR hRankB hProdL hProdR invAct rfl hInv, hTenL, hTenR]

theorem parseOnnxGemmMode_dynamicMatMul_scale_ok {attrs : List OnnxAttribute} {scaleBits : UInt16}
    (h : parseOnnxGemmMode attrs = .ok (.dynamicMatMul scaleBits)) :
    Float16.f16IsFinite scaleBits = true ∧ (scaleBits &&& 0x7fff != 0) = true := by
  unfold parseOnnxGemmMode at h
  obtain ⟨g, _, h1⟩ := except_bind_ok h
  obtain ⟨_, h2⟩ := except_ite_throw_ok h1
  obtain ⟨_, h3⟩ := except_ite_throw_ok h2
  split at h3
  · obtain ⟨_, h4⟩ := except_ite_throw_ok h3; cases h4
  · split at h3
    · cases hA : onnxAlphaToF16Exact? g.alpha with
      | none => simp [hA] at h3
      | some sb =>
        simp only [hA] at h3
        have hEq : sb = scaleBits := by
          injection (Except.ok.inj h3)
        subst hEq
        unfold onnxAlphaToF16Exact? at hA
        dsimp only at hA
        split at hA
        · rename_i hCond
          have hSb := Option.some.inj hA
          subst hSb
          simp only [Bool.and_eq_true] at hCond
          exact ⟨hCond.1.1, hCond.1.2⟩
        · cases hA
    · cases h3

theorem parseOnnxGemmAttrs_of_parseOnnxGemmMode_staticMatVec {attrs : List OnnxAttribute}
    (h : parseOnnxGemmMode attrs = .ok .staticMatVec) :
    parseOnnxGemmAttrs attrs = .ok () := by
  unfold parseOnnxGemmMode at h
  obtain ⟨g, hAux, h1⟩ := except_bind_ok h
  obtain ⟨hTA, h2⟩ := except_ite_throw_ok h1
  obtain ⟨hBeta, h3⟩ := except_ite_throw_ok h2
  split at h3
  · rename_i hTB
    obtain ⟨hAlpha, _⟩ := except_ite_throw_ok h3
    have hTBNe : (g.transB != 1) = false := by
      simp only [bne_eq_false_iff_eq]; exact beq_iff_eq.mp hTB
    unfold parseOnnxGemmAttrs
    simp only [bind, Except.bind, hAux, hAlpha, hBeta, hTA, hTBNe, Bool.false_eq_true, ↓reduceIte,
      pure, Except.pure]
  · split at h3
    · cases hA : onnxAlphaToF16Exact? g.alpha <;> simp [hA, pure, Except.pure] at h3
    · cases h3

theorem parseOnnxGemmAttrs_err_of_parseOnnxGemmMode_dynamicMatMul {attrs : List OnnxAttribute}
    {scaleBits : UInt16}
    (h : parseOnnxGemmMode attrs = .ok (.dynamicMatMul scaleBits)) :
    ∃ e, parseOnnxGemmAttrs attrs = .error e := by
  unfold parseOnnxGemmMode at h
  obtain ⟨g, hAux, h1⟩ := except_bind_ok h
  obtain ⟨hTA, h2⟩ := except_ite_throw_ok h1
  obtain ⟨hBeta, h3⟩ := except_ite_throw_ok h2
  split at h3
  · obtain ⟨_, h4⟩ := except_ite_throw_ok h3; cases h4
  · rename_i hTBNot1
    have hTBNe : (g.transB != 1) = true := by
      cases hEq : (g.transB == 1)
      · simp [bne, hEq]
      · exact False.elim (hTBNot1 hEq)
    unfold parseOnnxGemmAttrs
    simp only [bind, Except.bind, hAux, hBeta, hTA, hTBNe, Bool.false_eq_true, ↓reduceIte]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem evalCoreMatmulVal_exists_2d
    (scaleBits : UInt16) (a b : TensorVal UInt16) (m k n : Nat)
    (hASh : a.shape = [1, m, k]) (hBSh : b.shape = [1, k, n])
    (hM : 2 ≤ m ∧ m ≤ 2048) (hK : 2 ≤ k ∧ k ≤ 32768) (hN : 1 ≤ n ∧ n ≤ 65535)
    (hFin : Float16.f16IsFinite scaleBits = true)
    (hNz : (scaleBits &&& 0x7fff != 0) = true) :
    ∃ y : TensorVal UInt16,
      evalCoreMatmulVal false false scaleBits a b { shape := #[1, m, n], dtype := .fp16 } = some [y] ∧
      y.shape = [1, m, n] ∧
      ∀ idx, isF16NaN (y.data idx) = false := by
  have hAD : logicalToDims? a.shape = some { c := 1 * m, h := 1, w := k } := by
    rw [hASh]; unfold logicalToDims?; simp [show 0 < m by omega, show 0 < k by omega]
  have hBD : logicalToDims? b.shape = some { c := 1 * k, h := 1, w := n } := by
    rw [hBSh]; unfold logicalToDims?; simp [show 0 < k by omega, show 0 < n by omega]
  have hOutD : logicalToDims? [1, m, n] = some { c := 1 * m, h := 1, w := n } := by
    unfold logicalToDims?; simp [show 0 < m by omega, show 0 < n by omega]
  have hAlignK : Vane.Binary.alignUp (2 * k) 64 ≤ 0x10000 := by
    unfold Vane.Binary.alignUp
    simp only [show (64 == 0) = false by rfl, Bool.false_eq_true, ↓reduceIte]
    split
    · omega
    · rename_i hRem
      simp only [beq_iff_eq] at hRem
      omega
  have hZeroF : ((scaleBits &&& 0x7fff) == 0) = false := by
    simpa [bne] using hNz
  have hMode : parseCoreMatmulModeLogical? false false scaleBits a.shape b.shape [1, m, n]
      { c := 1 * m, h := 1, w := k } { c := 1 * k, h := 1, w := n } { c := 1 * m, h := 1, w := n } =
      some (false, 1, m, k, n) := by
    rw [hASh, hBSh]
    unfold parseCoreMatmulModeLogical?
    have hBeqDims : ∀ d : TensorDims, (d == d) = true := fun ⟨c, h, w⟩ => by
      simp only [BEq.beq, instBEqTensorDims.beq, Bool.and_self, decide_true]
    simp only [hFin, Bool.not_true, hZeroF, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true, hBeqDims, Bool.not_false, Bool.true_or, Bool.and_true,
      decide_true, show 1 > 0 by omega, show 1 ≤ 65535 by omega,
      show m > 0 by omega, show m ≤ 2048 by omega, show k > 0 by omega,
      show k ≤ 65535 by omega, show n > 0 by omega, show n ≤ 65535 by omega, hAlignK]
  unfold evalCoreMatmulVal
  have hFp : (DType.fp16 != DType.fp16) = false := rfl
  simp only [hFp, Bool.false_eq_true, ↓reduceIte, List.toList_toArray]
  split
  · rename_i aD' bD' outD' hA' hB' hOut'
    have hAEq : aD' = { c := 1 * m, h := 1, w := k } := Option.some.inj (hA'.symm.trans hAD)
    have hBEq : bD' = { c := 1 * k, h := 1, w := n } := Option.some.inj (hB'.symm.trans hBD)
    have hOEq : outD' = { c := 1 * m, h := 1, w := n } := Option.some.inj (hOut'.symm.trans hOutD)
    subst hAEq; subst hBEq; subst hOEq
    rw [hMode]
    refine ⟨_, rfl, rfl, fun idx => ?_⟩
    dsimp only [tensorToTensorValLogical]
    exact isF16NaN_false_of_neNorm (Vane.Proofs.neNorm_evalNeMatmulCell k scaleBits _ _)
  · rename_i hContra
    exact False.elim (hContra { c := 1 * m, h := 1, w := k } { c := 1 * k, h := 1, w := n }
      { c := 1 * m, h := 1, w := n } hAD hBD hOutD)

theorem evalCoreMatmulVal_exists_of_parse
    (scaleBits : UInt16) (a b : TensorVal UInt16) (outSh : List Nat)
    (aD bD outD : TensorDims)
    (hAD : logicalToDims? a.shape = some aD)
    (hBD : logicalToDims? b.shape = some bD)
    (hOutD : logicalToDims? outSh = some outD)
    (hMode : (parseCoreMatmulModeLogical? false false scaleBits a.shape b.shape outSh aD bD outD).isSome = true) :
    ∃ y : TensorVal UInt16,
      evalCoreMatmulVal false false scaleBits a b { shape := outSh.toArray, dtype := .fp16 } = some [y] ∧
      y.shape = outSh ∧
      ∀ idx, isF16NaN (y.data idx) = false := by
  obtain ⟨⟨is4D, hCnt, m, k, n⟩, hM⟩ := Option.isSome_iff_exists.mp hMode
  unfold evalCoreMatmulVal
  have hFp : (DType.fp16 != DType.fp16) = false := rfl
  simp only [hFp, Bool.false_eq_true, ↓reduceIte, List.toList_toArray]
  split
  · rename_i aD' bD' outD' hA' hB' hOut'
    have hAEq : aD' = aD := Option.some.inj (hA'.symm.trans hAD)
    have hBEq : bD' = bD := Option.some.inj (hB'.symm.trans hBD)
    have hOEq : outD' = outD := Option.some.inj (hOut'.symm.trans hOutD)
    subst hAEq; subst hBEq; subst hOEq
    rw [hM]
    refine ⟨_, rfl, rfl, fun idx => ?_⟩
    dsimp only [tensorToTensorValLogical]
    exact isF16NaN_false_of_neNorm (Vane.Proofs.neNorm_evalNeMatmulCell k scaleBits _ _)
  · rename_i hContra
    exact False.elim (hContra aD bD outD hAD hBD hOutD)

end Vane.Proofs.E2E
