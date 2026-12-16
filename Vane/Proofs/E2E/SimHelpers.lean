module

public import Vane.Proofs.E2E.OnnxCoreSem
import all Vane.Frontend.Lower
import Vane.Proofs.Emit
import Vane.Proofs.ProofHelpers
import Vane.Proofs.CoreToHwx.Extract
import Vane.Proofs.E2E.Surface
import Vane.Proofs.BackendDag.Matmul

public section

/-!
# ONNX → CoreIR Per-Op & Step Simulation Helpers (`Vane.Proofs.E2E.SimHelpers`)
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

private theorem tensorVal_mk_eq_lift {α : Type} {s1 s2 : List Nat}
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

/-- Exact environment relation between ONNX values and `onnxCoreQuantSem` CoreIR values
    (modulo canonical 2D `[M, K] → [1, M, K]` activation lifting), valid on all inputs
    including NaNs. -/
@[expose] def LowerEnvRel (nextVid : Nat) (mp : OnnxLowerMap)
    (envOnnx : OnnxValEnv) (envCore : Env CoreQuantScalar) : Prop :=
  (∀ name, (lookupLowerMap mp name).isSome = (onnxValEnvLookup envOnnx name).isSome) ∧
  (∀ name vid sh isC, lookupLowerMap mp name = some (vid, sh, isC) →
    vid < nextVid ∧
    ∃ tv : TensorVal UInt16,
      onnxValEnvLookup envOnnx name = some tv ∧
      envCore vid = some (liftFp16Tensor (if isC then tv else liftOnnxToCoreTensorVal tv)) ∧
      tv.shape = sh ∧
      (isC = false → (onnxShapeToDims? sh).isSome = true)) ∧
  (∀ v, nextVid ≤ v → envCore v = none)

/-- Whole-environment non-NaN closure on non-const activations
    (used when `InputsNonNaN` holds). -/
@[expose] def AllNonNaN (mp : OnnxLowerMap) (envOnnx : OnnxValEnv) : Prop :=
  ∀ name vid sh isC, lookupLowerMap mp name = some (vid, sh, isC) →
    isC = false →
    ∃ tv : TensorVal UInt16,
      onnxValEnvLookup envOnnx name = some tv ∧
      ∀ idx, isF16NaN (tv.data idx) = false

/-- Exact side-environment relation between lowered `DequantizeLinear` entries (`deqMp`),
    ONNX spec dequantized weight entries (`deqEnv`), and CoreIR dequantized weight tensors
    in `envCore`. -/
@[expose] def DeqEnvRel (nextVid : Nat) (deqMp : OnnxDeqLowerMap)
    (deqEnv : OnnxDeqWeightMap) (envCore : Env CoreQuantScalar) : Prop :=
  (∀ name, (lookupDeqLowerMap deqMp name).isSome = (onnxDeqWeightLookup deqEnv name).isSome) ∧
  (∀ name entry, lookupDeqLowerMap deqMp name = some entry →
    entry.vid < nextVid ∧
    onnxDeqWeightLookup deqEnv name =
      some { shape := entry.shape, qSpec := entry.qSpec, qWeights := entry.qWeights } ∧
    ∃ cout cin kh kw wDeq,
      ((entry.shape = [cout, cin, kh, kw] ∧ ((kh = 1 ∧ kw = 1) ∨ (kh = 3 ∧ kw = 3))) ∨
       (entry.shape = [cout, cin, 1] ∧ kh = 1 ∧ kw = 1) ∨
       (entry.shape = [cout, cin] ∧ kh = 1 ∧ kw = 1)) ∧
      0 < cout ∧ 0 < cin ∧ 0 < kh ∧ 0 < kw ∧
      entry.qWeights.Valid cout cin (kh * kw) ∧
      deqEntryToCoreTensorVal cout cin kh kw
        { shape := entry.shape, qSpec := entry.qSpec, qWeights := entry.qWeights } = some wDeq ∧
      envCore entry.vid = some wDeq ∧
      unliftFp16Tensor? wDeq = none)

theorem DeqEnvRel.mono {nextVid nextVid' : Nat} {deqMp : OnnxDeqLowerMap}
    {deqEnv : OnnxDeqWeightMap} {envCore envCore' : Env CoreQuantScalar}
    (hRel : DeqEnvRel nextVid deqMp deqEnv envCore)
    (hLe : nextVid ≤ nextVid')
    (hPres : ∀ v, v < nextVid → envCore' v = envCore v) :
    DeqEnvRel nextVid' deqMp deqEnv envCore' := by
  refine ⟨hRel.1, fun name entry hLu => ?_⟩
  obtain ⟨hLt, hOnnx, cout, cin, kh, kw, wDeq, hSh, hco, hci, hkh, hkw, hVal, hDeq, hCore, hUnlift⟩ :=
    hRel.2 name entry hLu
  exact ⟨Nat.lt_of_lt_of_le hLt hLe, hOnnx, cout, cin, kh, kw, wDeq, hSh, hco, hci, hkh, hkw,
    hVal, hDeq, (hPres entry.vid hLt).trans hCore, hUnlift⟩

theorem evalNodes_append {Op Val : Type} (sem : OpSemantics Op Val)
    (env : Env Val) (ns1 ns2 : List (IRNode Op)) :
    evalNodes sem env (ns1 ++ ns2) = (evalNodes sem env ns1).bind (fun env' => evalNodes sem env' ns2) := by
  induction ns1 generalizing env with
  | nil => rfl
  | cons nd rest ih =>
    simp only [List.cons_append, evalNodes]
    cases h : evalNode sem env nd with
    | none => rfl
    | some env1 => exact ih env1

theorem evalNode_onnx_eq_core_of_ne_lut
    (env : Env CoreQuantScalar) (nd : IRNode CoreOp)
    (hNeLut : ∀ a, nd.op ≠ .lut a) :
    evalNode coreFp16QuantSem env nd = evalNode onnxCoreQuantSem env nd := by
  unfold evalNode
  cases lookupAll env nd.inputs.toList with
  | none => rfl
  | some inVals =>
    dsimp only
    rw [onnxCoreQuantSem_evalOp_ne_lut nd.op inVals _ hNeLut]

theorem evalNodes_onnx_eq_core_of_no_lut
    (env : Env CoreQuantScalar) (ns : List (IRNode CoreOp))
    (hNoLut : ∀ nd ∈ ns, ∀ a, nd.op ≠ .lut a) :
    evalNodes coreFp16QuantSem env ns = evalNodes onnxCoreQuantSem env ns := by
  induction ns generalizing env with
  | nil => rfl
  | cons nd rest ih =>
    unfold evalNodes
    rw [evalNode_onnx_eq_core_of_ne_lut env nd (hNoLut nd List.mem_cons_self)]
    cases evalNode onnxCoreQuantSem env nd with
    | none => rfl
    | some env1 => exact ih env1 (fun x hx => hNoLut x (List.mem_cons_of_mem _ hx))

theorem unliftFp16Tensor_liftFp16Tensor (tv : TensorVal UInt16) :
    unliftFp16Tensor? (liftFp16Tensor tv) = some tv := by
  unfold unliftFp16Tensor? liftFp16Tensor
  have hAll : isAllFp16Tensor { shape := tv.shape, data := fun i => CoreQuantScalar.fp16 (tv.data i) } = true := by
    unfold isAllFp16Tensor
    simp only [List.all_eq_true, List.mem_range]
    intro i hi
    simp [hi]
  rw [hAll]; simp

theorem evalSingleOutputNode_sem
    (sem : OpSemantics CoreOp CoreQuantScalar)
    (envCore : Env CoreQuantScalar) (nd : IRNode CoreOp)
    (inVals : List (TensorVal CoreQuantScalar))
    (outVid : ValueId) (outTy : TensorType) (y : TensorVal UInt16)
    (hOut : nd.outputs = #[(outVid, outTy)])
    (hIns : lookupAll envCore nd.inputs.toList = some inVals)
    (hEval : sem.evalOp nd.op inVals [outTy] = some [liftFp16Tensor y])
    (hYSh : y.shape = outTy.shape.toList) :
    evalNode sem envCore nd =
      some (Env.set envCore outVid (liftFp16Tensor y)) := by
  unfold evalNode
  rw [hOut, hIns]
  dsimp only
  simp only [List.map_cons, List.map_nil, hEval]
  have hSm : shapesMatch [(outVid, outTy)] [liftFp16Tensor y] = true := by
    unfold shapesMatch
    change ((y.shape == outTy.shape.toList) && true) = true
    rw [hYSh, beq_self_eq_true]; rfl
  simp [hSm, bindOutputs]

theorem evalCoreLutVal_any
    (actSpec : Lut.NeActSpec) (actOp : NeActOpDesc) (hAct : extractNeActOp? actSpec = some actOp)
    (sh : List Nat) (d : TensorDims) (hsh : logicalToDims? sh = some d)
    (tv : TensorVal UInt16) (hTvSh : tv.shape = sh) :
    let yCore : TensorVal UInt16 := tensorToTensorValLogical sh d hsh
      (fun ch r col => actOp.eval (tensorValToTensorLogical d tv (hTvSh ▸ hsh) ch r col))
    coreFp16EvalCompute (.lut actSpec) [tv] [{ shape := sh.toArray, dtype := .fp16 }] = some [yCore] := by
  intro yCore
  dsimp only [coreFp16EvalCompute]
  have hFp : (DType.fp16 != DType.fp16) = false := rfl
  rw [hFp]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i actOp' outD hAct' hOut
    have hActEq : actOp' = actOp := Option.some.inj (hAct'.symm.trans hAct)
    have hD : outD = d := Option.some.inj (hOut.symm.trans hsh)
    subst hActEq; subst hD
    simp only [hTvSh, ↓reduceDIte]
    rfl
  · rename_i hContra
    exact False.elim (hContra actOp d hAct hsh)

theorem evalCoreLutVal_onnx
    (actSpec : Lut.NeActSpec) (actOp : NeActOpDesc) (hAct : extractNeActOp? actSpec = some actOp)
    (sh : List Nat) (d : TensorDims) (hsh : logicalToDims? sh = some d)
    (tv : TensorVal UInt16) (hTvSh : tv.shape = sh) :
    let yOnnx : TensorVal UInt16 := tensorToTensorValLogical sh d hsh
      (fun ch r col => onnxNeActEval actOp (tensorValToTensorLogical d tv (hTvSh ▸ hsh) ch r col))
    onnxCoreEvalCompute (.lut actSpec) [tv] [{ shape := sh.toArray, dtype := .fp16 }] = some [yOnnx] := by
  intro yOnnx
  dsimp only [onnxCoreEvalCompute]
  have hFp : (DType.fp16 != DType.fp16) = false := rfl
  rw [hFp]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i actOp' outD hAct' hOut
    have hActEq : actOp' = actOp := Option.some.inj (hAct'.symm.trans hAct)
    have hD : outD = d := Option.some.inj (hOut.symm.trans hsh)
    subst hActEq; subst hD
    simp only [hTvSh, ↓reduceDIte]
    rfl
  · rename_i hContra
    exact False.elim (hContra actOp d hAct hsh)

theorem evalCoreBinaryVal_pe_exists
    (bop : ElemBinaryOp) (hBop : IsSupportedPeBin bop)
    (hDiv : bop = .div → (extractNeActOp? (.lut .inverse)).isSome = true)
    (lhs rhs : TensorVal UInt16) (outSh : List Nat) (outD lhsD rhsD : TensorDims)
    (hOutD : logicalToDims? outSh = some outD)
    (hAlignL : alignToLogical? lhs.shape outSh = some lhsD)
    (hAlignR : alignToLogical? rhs.shape outSh = some rhsD)
    (hRank : max lhs.shape.length rhs.shape.length = outSh.length)
    (hBc : bcastCompatible lhsD rhsD outD = true) :
    ∃ y : TensorVal UInt16,
      evalCoreBinaryVal bop lhs rhs { shape := outSh.toArray, dtype := .fp16 } = some [y] ∧
      y.shape = outSh ∧
      ∀ idx, isF16NaN (y.data idx) = false := by
  have hLPos := alignToLogical_pos hAlignL
  have hRPos := alignToLogical_pos hAlignR
  obtain ⟨hOutBcast, hBxL, hBxR⟩ := bcastCompatible_props hLPos hRPos hBc
  have hProdL := shapeProd_of_alignToLogical hAlignL
  have hProdR := shapeProd_of_alignToLogical hAlignR
  have hRankB : (max lhs.shape.length rhs.shape.length != outSh.length) = false := by
    simp [hRank]
  let peOp : BinaryOp := match bop with | .sub => .sub | .add => .add | _ => .mul
  rcases hBop with rfl | rfl | rfl | rfl
  · let outT : Tensor UInt16 outD := fun ch r col =>
      peF16Binary .sub
        ((tensorValToTensorAligned lhsD lhs hProdL).bget hBxL ch r col)
        ((tensorValToTensorAligned rhsD rhs hProdR).bget hBxR ch r col)
    let y : TensorVal UInt16 := tensorToTensorValLogical outSh outD hOutD outT
    refine ⟨y, ?_, rfl, fun idx => isF16NaN_peF16Binary .sub _ _⟩
    unfold evalCoreBinaryVal
    have hFp : (DType.fp16 != DType.fp16) = false := rfl
    simp only [hFp, Bool.false_eq_true, ↓reduceIte, List.toList_toArray, hRankB]
    split
    · rename_i hN; rw [hOutD] at hN; cases hN
    · rename_i outD' hOutD'
      have hEqD : outD' = outD := Option.some.inj (hOutD'.symm.trans hOutD)
      rcases hEqD with rfl
      rw [hAlignL, hAlignR]; dsimp only
      rw [dite_eq_left ⟨hProdL, hProdR, hOutBcast⟩, dite_eq_left ⟨hBxL, hBxR⟩]; rfl
  · let outT : Tensor UInt16 outD := fun ch r col =>
      peF16Binary .add
        ((tensorValToTensorAligned lhsD lhs hProdL).bget hBxL ch r col)
        ((tensorValToTensorAligned rhsD rhs hProdR).bget hBxR ch r col)
    let y : TensorVal UInt16 := tensorToTensorValLogical outSh outD hOutD outT
    refine ⟨y, ?_, rfl, fun idx => isF16NaN_peF16Binary .add _ _⟩
    unfold evalCoreBinaryVal
    have hFp : (DType.fp16 != DType.fp16) = false := rfl
    simp only [hFp, Bool.false_eq_true, ↓reduceIte, List.toList_toArray, hRankB]
    split
    · rename_i hN; rw [hOutD] at hN; cases hN
    · rename_i outD' hOutD'
      have hEqD : outD' = outD := Option.some.inj (hOutD'.symm.trans hOutD)
      rcases hEqD with rfl
      rw [hAlignL, hAlignR]; dsimp only
      rw [dite_eq_left ⟨hProdL, hProdR, hOutBcast⟩, dite_eq_left ⟨hBxL, hBxR⟩]; rfl
  · let outT : Tensor UInt16 outD := fun ch r col =>
      peF16Binary .mul
        ((tensorValToTensorAligned lhsD lhs hProdL).bget hBxL ch r col)
        ((tensorValToTensorAligned rhsD rhs hProdR).bget hBxR ch r col)
    let y : TensorVal UInt16 := tensorToTensorValLogical outSh outD hOutD outT
    refine ⟨y, ?_, rfl, fun idx => isF16NaN_peF16Binary .mul _ _⟩
    unfold evalCoreBinaryVal
    have hFp : (DType.fp16 != DType.fp16) = false := rfl
    simp only [hFp, Bool.false_eq_true, ↓reduceIte, List.toList_toArray, hRankB]
    split
    · rename_i hN; rw [hOutD] at hN; cases hN
    · rename_i outD' hOutD'
      have hEqD : outD' = outD := Option.some.inj (hOutD'.symm.trans hOutD)
      rcases hEqD with rfl
      rw [hAlignL, hAlignR]; dsimp only
      rw [dite_eq_left ⟨hProdL, hProdR, hOutBcast⟩, dite_eq_left ⟨hBxL, hBxR⟩]; rfl
  · obtain ⟨invAct, hInv⟩ := Option.isSome_iff_exists.mp (hDiv rfl)
    let outT : Tensor UInt16 outD := fun ch r col =>
      peF16Binary .mul
        ((tensorValToTensorAligned lhsD lhs hProdL).bget hBxL ch r col)
        (invAct.eval ((tensorValToTensorAligned rhsD rhs hProdR).bget hBxR ch r col))
    let y : TensorVal UInt16 := tensorToTensorValLogical outSh outD hOutD outT
    refine ⟨y, ?_, rfl, fun idx => isF16NaN_peF16Binary .mul _ _⟩
    unfold evalCoreBinaryVal
    have hFp : (DType.fp16 != DType.fp16) = false := rfl
    simp only [hFp, Bool.false_eq_true, ↓reduceIte, List.toList_toArray, hRankB]
    split
    · rename_i hN; rw [hOutD] at hN; cases hN
    · rename_i outD' hOutD'
      have hEqD : outD' = outD := Option.some.inj (hOutD'.symm.trans hOutD)
      rcases hEqD with rfl
      rw [hAlignL, hAlignR]; dsimp only
      rw [dite_eq_left ⟨hProdL, hProdR, hOutBcast⟩, dite_eq_left ⟨hBxL, hBxR⟩]
      simp [coreBinaryToPeBinOp?, hInv]; rfl

theorem evalCoreReduceVal_meanHW_eq
    (x : TensorVal UInt16) (c h w : Nat)
    (hxSh : x.shape = [1, c, h, w])
    (hC : 0 < c ∧ c ≤ 65535) (hH : 0 < h ∧ h ≤ 65535) (hW : 0 < w ∧ w ≤ 65535)
    (hInD : logicalToDims? x.shape = some { c := c, h := h, w := w })
    (hOutD : logicalToDims? [1, c, 1, 1] = some { c := c, h := 1, w := 1 }) :
    evalCoreReduceVal .mean #[2, 3] true 0 x { shape := #[1, c, 1, 1], dtype := .fp16 } =
      some [tensorToTensorValLogical [1, c, 1, 1] { c := c, h := 1, w := 1 } hOutD
        (peReduceEvalTensor { c := c, h := h, w := w } { c := c, h := 1, w := 1 } false true
          (peReduceKindOf .mean (1 * h * w) 0)
          (tensorValToTensorLogical { c := c, h := h, w := w } x hInD))] := by
  unfold evalCoreReduceVal
  have hCond : (!true || DType.fp16 != DType.fp16) = false := rfl
  rw [hCond]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hLen : x.shape.length = 4 := by rw [hxSh]; rfl
  have hAx : parseCoreReduceAxesLogical? x.shape.length #[2, 3] = some (false, true, true) := by
    rw [hLen]; decide
  have hArr : (#[1, c, 1, 1] : Array Nat).toList = [1, c, 1, 1] := rfl
  split
  · rename_i inD' outD' rc rh rw' hIn' hOut' hAx'
    have hInEq : inD' = { c := c, h := h, w := w } := Option.some.inj (hIn'.symm.trans hInD)
    have hOutEq : outD' = { c := c, h := 1, w := 1 } := Option.some.inj (hOut'.symm.trans (hArr ▸ hOutD))
    have hAxEq := Option.some.inj (hAx'.symm.trans hAx)
    rcases Prod.mk.inj hAxEq with ⟨rfl, hAx2⟩
    rcases Prod.mk.inj hAx2 with ⟨rfl, rfl⟩
    subst hInEq; subst hOutEq
    have hExp : (expectedReduceLogicalShape? x.shape false true true == some [1, c, 1, 1]) = true := by
      rw [hxSh]; simp [expectedReduceLogicalShape?]
    simp only [hExp, ↓reduceIte]
    unfold evalCoreReduceTensor?
    have hNe : (c != c || 1 != 1 || 1 != 1) = false := by simp
    have hEps : (!Pool.ReduceOp.mean.usesEps ||
        (Float16.f16IsFinite 0 && !((0 : UInt16) &&& 0x8000 != 0 && (0 : UInt16) &&& 0x7fff != 0))) = true := by
      have h0 : Float16.f16IsFinite 0 = true := by decide
      simp [h0]
    simp only [hC.2, hH.2, hW.2, decide_true, Bool.true_and, Bool.true_or, hNe, hEps,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  · rename_i hContra
    exact False.elim (hContra { c := c, h := h, w := w } { c := c, h := 1, w := 1 } false true true hInD (hArr ▸ hOutD) hAx)

theorem evalCoreReduceVal_meanHW_exists
    (x : TensorVal UInt16) (c h w : Nat)
    (hxSh : x.shape = [1, c, h, w])
    (hC : 0 < c ∧ c ≤ 65535) (hH : 0 < h ∧ h ≤ 65535) (hW : 0 < w ∧ w ≤ 65535) :
    ∃ y : TensorVal UInt16,
      evalCoreReduceVal .mean #[2, 3] true 0 x { shape := #[1, c, 1, 1], dtype := .fp16 } = some [y] ∧
      y.shape = [1, c, 1, 1] ∧
      ∀ idx, isF16NaN (y.data idx) = false := by
  have hInD : logicalToDims? x.shape = some { c := c, h := h, w := w } := by
    rw [hxSh]; unfold logicalToDims?; simp [hC.1, hH.1, hW.1]
  have hOutD : logicalToDims? [1, c, 1, 1] = some { c := c, h := 1, w := 1 } := by
    unfold logicalToDims?; simp [hC.1]
  exact ⟨_, evalCoreReduceVal_meanHW_eq x c h w hxSh hC hH hW hInD hOutD,
    rfl, fun _ => isF16NaN_evalPeReduceCell _ _ _ _ _⟩

theorem foldl_add_shift {α : Type} (f : α → Nat) (ls : List α) (init : Nat) :
    ls.foldl (fun acc x => acc + f x) init = init + ls.foldl (fun acc x => acc + f x) 0 := by
  induction ls generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f a), ih (f a)]
    omega

theorem evalSlice_cSlice_liftFp16
    (x : TensorVal UInt16) (c h w c0 c1 : Nat)
    (hxSh : x.shape = [1, c, h, w])
    (hHPos : 0 < h) (hWPos : 0 < w) (hLt : c0 < c1) (hLe : c1 ≤ c) :
    let dc := c1 - c0
    let sVal : TensorVal UInt16 := {
      shape := [1, dc, h, w]
      data := fun idx =>
        x.data ⟨c0 * (h * w) + idx.val, by
          have hIdx : idx.val < dc * (h * w) := by
            have := idx.isLt
            simp only [shapeProd, Nat.one_mul, Nat.mul_one] at this
            exact this
          have hXProd : shapeProd x.shape = c * (h * w) := by
            rw [hxSh]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
          rw [hXProd]
          have h1 : c0 * (h * w) + dc * (h * w) = c1 * (h * w) := by
            rw [← Nat.add_mul]; congr 1; omega
          have h2 : c1 * (h * w) ≤ c * (h * w) := Nat.mul_le_mul_right (h * w) hLe
          omega⟩
    }
    evalSlice #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1] (liftFp16Tensor x) =
      some (liftFp16Tensor sVal) := by
  intro dc sVal
  have hCPos : 0 < c := by omega
  have hDcPos : 0 < dc := by omega
  have hTSh : (liftFp16Tensor x).shape = [1, c, h, w] := hxSh
  have hValid : validSliceParams (liftFp16Tensor x).shape #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1] = true := by
    rw [hTSh]
    unfold validSliceParams
    simp [List.range_succ, hLt, hLe, hHPos, hWPos]
  have hAllPos : (liftFp16Tensor x).shape.all (· > 0) = true := by
    rw [hTSh]; simp [hCPos, hHPos, hWPos]
  have hOutSh : sliceShape (liftFp16Tensor x).shape #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1] = [1, dc, h, w] := by
    rw [hTSh]
    unfold sliceShape sliceAxisDim
    simp [List.range_succ, dc, Nat.not_le.mpr hLt, Nat.not_le.mpr hHPos, Nat.not_le.mpr hWPos]
  have hNIn : shapeProd (liftFp16Tensor x).shape = c * (h * w) := by
    rw [hTSh]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
  have hNInPos : 0 < shapeProd (liftFp16Tensor x).shape := by
    rw [hNIn]; exact Nat.mul_pos hCPos (Nat.mul_pos hHPos hWPos)
  unfold evalSlice
  simp only [hValid, hAllPos, Bool.and_self, ↓reduceIte, hNInPos, ↓reduceDIte]
  apply congrArg some
  have hShEq : sliceShape (liftFp16Tensor x).shape #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1] =
      (liftFp16Tensor sVal).shape := hOutSh
  have hMk : ∀ (sh1 sh2 : List Nat) (d1 : Fin (shapeProd sh1) → CoreQuantScalar)
      (d2 : Fin (shapeProd sh2) → CoreQuantScalar) (hS : sh1 = sh2),
      (∀ (i : Nat) (h1 : i < shapeProd sh1) (h2 : i < shapeProd sh2), d1 ⟨i, h1⟩ = d2 ⟨i, h2⟩) →
      (⟨sh1, d1⟩ : TensorVal CoreQuantScalar) = ⟨sh2, d2⟩ := by
    intro sh1 sh2 d1 d2 hS hD
    subst hS
    congr 1
    funext idx
    exact hD idx.val idx.isLt idx.isLt
  apply hMk _ _ _ _ hShEq
  intro i h1 h2
  have hiLt : i < dc * (h * w) := by
    simpa [liftFp16Tensor, sVal, shapeProd, Nat.one_mul, Nat.mul_one, Nat.mul_assoc] using h2
  have hLen4 : (liftFp16Tensor x).shape.length = 4 := by rw [hTSh]; rfl
  have hUnf : unflatten (sliceShape (liftFp16Tensor x).shape #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1]) i =
      [0, i / (h * w), (i % (h * w)) / w, (i % (h * w)) % w] := by
    rw [hOutSh]
    simp only [unflatten, shapeProd, Nat.mul_one, Nat.div_eq_of_lt hiLt, Nat.mod_eq_of_lt hiLt, Nat.div_one]
  have hFIdx :
      flatIndex (liftFp16Tensor x).shape
        ((List.range (liftFp16Tensor x).shape.length).map fun j =>
          (#[0, c0, 0, 0] : Array Nat).getD j 0 +
            (unflatten (sliceShape (liftFp16Tensor x).shape #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1]) i).getD j 0 *
            (#[1, 1, 1, 1] : Array Nat).getD j 0) =
      c0 * (h * w) + i := by
    rw [hLen4, hUnf, hTSh]
    have hCoords :
        ((List.range 4).map fun j =>
          (#[0, c0, 0, 0] : Array Nat).getD j 0 +
            ([0, i / (h * w), (i % (h * w)) / w, (i % (h * w)) % w] : List Nat).getD j 0 *
            (#[1, 1, 1, 1] : Array Nat).getD j 0) =
        [0, c0 + i / (h * w), (i % (h * w)) / w, (i % (h * w)) % w] := by
      simp [List.range_succ]
    rw [hCoords]
    simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    have hDivMod1 : (i / (h * w)) * (h * w) + i % (h * w) = i := by
      have := Nat.div_add_mod i (h * w); rw [Nat.mul_comm] at this; exact this
    have hDivMod2 : ((i % (h * w)) / w) * w + (i % (h * w)) % w = i % (h * w) := by
      have := Nat.div_add_mod (i % (h * w)) w; rw [Nat.mul_comm] at this; exact this
    have hAddM : (c0 + i / (h * w)) * (h * w) = c0 * (h * w) + (i / (h * w)) * (h * w) := Nat.add_mul _ _ _
    omega
  have hFLt : c0 * (h * w) + i < shapeProd (liftFp16Tensor x).shape := by
    rw [hNIn]
    have h1 : c0 * (h * w) + dc * (h * w) = c1 * (h * w) := by
      rw [← Nat.add_mul]; congr 1; omega
    have h2 : c1 * (h * w) ≤ c * (h * w) := Nat.mul_le_mul_right (h * w) hLe
    omega
  dsimp only
  split
  · rename_i hlt
    have hIdxEq : (⟨flatIndex (liftFp16Tensor x).shape
        ((List.range (liftFp16Tensor x).shape.length).map fun j =>
          (#[0, c0, 0, 0] : Array Nat).getD j 0 +
            (unflatten (sliceShape (liftFp16Tensor x).shape #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1]) i).getD j 0 *
            (#[1, 1, 1, 1] : Array Nat).getD j 0), hlt⟩ : Fin (shapeProd (liftFp16Tensor x).shape)) =
        ⟨c0 * (h * w) + i, hFLt⟩ := Fin.ext hFIdx
    rw [hIdxEq]
    rfl
  · rename_i hNlt
    exact absurd (hFIdx ▸ hFLt) hNlt

theorem peReduceEvalTensor_meanHW_cSlice
    (dc c h w c0 : Nat) (kind : PeReduceKind)
    (tC : Tensor UInt16 { c := dc, h := h, w := w })
    (tF : Tensor UInt16 { c := c, h := h, w := w })
    (hData : ∀ (i : Nat) (hiC : i < dc) (hiF : c0 + i < c) (hh : Fin h) (xx : Fin w),
      tC ⟨i, hiC⟩ hh xx = tF ⟨c0 + i, hiF⟩ hh xx)
    (i : Nat) (hiC : i < dc) (hiF : c0 + i < c)
    (rC : Fin 1) (wC : Fin 1) :
    peReduceEvalTensor { c := dc, h := h, w := w } { c := dc, h := 1, w := 1 } false true kind tC ⟨i, hiC⟩ rC wC =
    peReduceEvalTensor { c := c, h := h, w := w } { c := c, h := 1, w := 1 } false true kind tF ⟨c0 + i, hiF⟩ rC wC := by
  simp only [peReduceEvalTensor]
  rw [(Emit.peReduceAxes_false_true dc h).1, (Emit.peReduceAxes_false_true dc h).2,
      (Emit.peReduceAxes_false_true c h).1, (Emit.peReduceAxes_false_true c h).2]
  apply congrArg (evalPeReduceCell h 1 w kind)
  funext hh dd xx
  by_cases hHxx : hh < h ∧ xx < w
  · have hC1 : i < dc ∧ hh < h ∧ xx < w := ⟨hiC, hHxx.1, hHxx.2⟩
    have hC2 : c0 + i < c ∧ hh < h ∧ xx < w := ⟨hiF, hHxx.1, hHxx.2⟩
    simp only [hC1, hC2]
    exact hData i hiC hiF ⟨hh, hHxx.1⟩ ⟨xx, hHxx.2⟩
  · have hN1 : ¬(i < dc ∧ hh < h ∧ xx < w) := fun hc => hHxx ⟨hc.2.1, hc.2.2⟩
    have hN2 : ¬(c0 + i < c ∧ hh < h ∧ xx < w) := fun hc => hHxx ⟨hc.2.1, hc.2.2⟩
    simp only [hN1, hN2, ↓reduceDIte]

theorem evalCoreReduceVal_meanHW_cSlice
    (x sVal yFull : TensorVal UInt16) (c h w c0 c1 : Nat)
    (hxSh : x.shape = [1, c, h, w])
    (hC : 0 < c ∧ c ≤ 65535) (hH : 0 < h ∧ h ≤ 65535) (hW : 0 < w ∧ w ≤ 65535)
    (hLt : c0 < c1) (hLe : c1 ≤ c)
    (hsSh : sVal.shape = [1, c1 - c0, h, w])
    (hsData : ∀ (i : Nat) (hi : i < shapeProd sVal.shape) (hiX : c0 * (h * w) + i < shapeProd x.shape),
      sVal.data ⟨i, hi⟩ = x.data ⟨c0 * (h * w) + i, hiX⟩)
    (hEvalFull : evalCoreReduceVal .mean #[2, 3] true 0 x { shape := #[1, c, 1, 1], dtype := .fp16 } = some [yFull]) :
    ∃ yChunk : TensorVal UInt16,
      evalCoreReduceVal .mean #[2, 3] true 0 sVal { shape := #[1, c1 - c0, 1, 1], dtype := .fp16 } = some [yChunk] ∧
      yChunk.shape = [1, c1 - c0, 1, 1] ∧
      ∀ (i : Nat) (hi : i < shapeProd yChunk.shape) (hiF : c0 + i < shapeProd yFull.shape),
        yChunk.data ⟨i, hi⟩ = yFull.data ⟨c0 + i, hiF⟩ := by
  let dc := c1 - c0
  have hDcB : 0 < dc ∧ dc ≤ 65535 := ⟨by omega, by omega⟩
  have hInDFull : logicalToDims? x.shape = some { c := c, h := h, w := w } := by
    rw [hxSh]; unfold logicalToDims?; simp [hC.1, hH.1, hW.1]
  have hOutDFull : logicalToDims? [1, c, 1, 1] = some { c := c, h := 1, w := 1 } := by
    unfold logicalToDims?; simp [hC.1]
  have hInDChunk : logicalToDims? sVal.shape = some { c := dc, h := h, w := w } := by
    rw [hsSh]; unfold logicalToDims?; dsimp only [dc] at hDcB ⊢; simp [hDcB.1, hH.1, hW.1]
  have hOutDChunk : logicalToDims? [1, dc, 1, 1] = some { c := dc, h := 1, w := 1 } := by
    unfold logicalToDims?; simp [hDcB.1]
  let inDF : TensorDims := { c := c, h := h, w := w }
  let outDF : TensorDims := { c := c, h := 1, w := 1 }
  let inDC : TensorDims := { c := dc, h := h, w := w }
  let outDC : TensorDims := { c := dc, h := 1, w := 1 }
  let rKind := peReduceKindOf .mean (1 * h * w) 0
  let tFull : Tensor UInt16 outDF :=
    peReduceEvalTensor inDF outDF false true rKind (tensorValToTensorLogical inDF x hInDFull)
  let tChunk : Tensor UInt16 outDC :=
    peReduceEvalTensor inDC outDC false true rKind (tensorValToTensorLogical inDC sVal hInDChunk)
  let yFullCanon : TensorVal UInt16 := tensorToTensorValLogical [1, c, 1, 1] outDF hOutDFull tFull
  let yChunk : TensorVal UInt16 := tensorToTensorValLogical [1, dc, 1, 1] outDC hOutDChunk tChunk
  have hYFullEq : yFull = yFullCanon := by
    have hE := evalCoreReduceVal_meanHW_eq x c h w hxSh hC hH hW hInDFull hOutDFull
    have hL := Option.some.inj (hEvalFull.symm.trans hE)
    exact (List.cons.inj hL).1
  refine ⟨yChunk, evalCoreReduceVal_meanHW_eq sVal dc h w hsSh hDcB hH hW hInDChunk hOutDChunk, rfl, ?_⟩
  subst hYFullEq
  intro i hi hiF
  have hiLt : i < dc := by
    simpa [yChunk, tensorToTensorValLogical, shapeProd] using hi
  have hiFLt : c0 + i < c := by omega
  have hAtC : yChunk.data ⟨i, hi⟩ = tChunk ⟨i, hiLt⟩ ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ := by
    have h := tensorToTensorValLogical_data_flatIdx4D [1, dc, 1, 1] outDC hOutDChunk tChunk ⟨i, hiLt⟩ ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
    have hFl : flatIdx4D outDC i 0 0 = i := by
      simp [flatIdx4D, outDC]
    rw [← h]
    congr 1; exact Fin.ext hFl.symm
  have hAtF : yFullCanon.data ⟨c0 + i, hiF⟩ = tFull ⟨c0 + i, hiFLt⟩ ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ := by
    have h := tensorToTensorValLogical_data_flatIdx4D [1, c, 1, 1] outDF hOutDFull tFull ⟨c0 + i, hiFLt⟩ ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
    have hFl : flatIdx4D outDF (c0 + i) 0 0 = c0 + i := by
      simp [flatIdx4D, outDF]
    rw [← h]
    congr 1; exact Fin.ext hFl.symm
  rw [hAtC, hAtF]
  refine peReduceEvalTensor_meanHW_cSlice dc c h w c0 rKind
    (tensorValToTensorLogical inDC sVal hInDChunk)
    (tensorValToTensorLogical inDF x hInDFull) ?_ i hiLt hiFLt ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
  intro j hjC hjF hh xx
  dsimp only [tensorValToTensorLogical, flatIdx4D, inDC, inDF]
  have hIdxEq : c0 * (h * w) + (j * (h * w) + hh.val * w + xx.val) = (c0 + j) * (h * w) + hh.val * w + xx.val := by
    rw [Nat.add_mul]; omega
  have h1 := hsData (j * (h * w) + hh.val * w + xx.val)
    (flatIdx4D_lt_of_logicalToDims hInDChunk ⟨j, hjC⟩ hh xx)
    (hIdxEq ▸ flatIdx4D_lt_of_logicalToDims hInDFull ⟨c0 + j, hjF⟩ hh xx)
  rw [h1]
  congr 1
  exact Fin.ext hIdxEq

theorem lookupAll_eq_of_agree {α : Type} (env1 env2 : Env α) (vs : List ValueId)
    (hAgree : ∀ v ∈ vs, env1 v = env2 v) :
    lookupAll env1 vs = lookupAll env2 vs := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    unfold lookupAll
    rw [hAgree v List.mem_cons_self, ih (fun w hw => hAgree w (List.mem_cons_of_mem _ hw))]

theorem buildGapSplitChunks_sim
    (baseName : String) (inVid : ValueId) (c h w c0 nextVid : Nat)
    (envCore : Env CoreQuantScalar) (tvIn yFull : TensorVal UInt16)
    (hC0Le : c0 ≤ c) (hC : 0 < c ∧ c ≤ 65535) (hH : 0 < h ∧ h ≤ 65535) (hW : 0 < w ∧ w ≤ 65535)
    (hInLt : inVid < nextVid)
    (hIn : envCore inVid = some (liftFp16Tensor tvIn))
    (hInSh : tvIn.shape = [1, c, h, w])
    (hEvalFull : evalCoreReduceVal .mean #[2, 3] true 0 tvIn { shape := #[1, c, 1, 1], dtype := .fp16 } = some [yFull]) :
    let res := buildGapSplitChunks baseName inVid c h w c0 nextVid
    ∃ (envMid : Env CoreQuantScalar) (chunkYs : List (TensorVal UInt16)),
      nextVid ≤ res.1 ∧
      (∀ nd ∈ res.2.1, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore res.2.1 = some envMid ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, res.1 ≤ v → envMid v = envCore v) ∧
      lookupAll envMid res.2.2 = some (chunkYs.map liftFp16Tensor) ∧
      (∀ t ∈ chunkYs, ∃ dc, 0 < dc ∧ t.shape = [1, dc, 1, 1]) ∧
      chunkYs.foldl (fun acc t => acc + t.shape.getD 1 0) 0 = c - c0 ∧
      (∀ (k : Nat), k < c - c0 →
        ∃ (srcT : TensorVal CoreQuantScalar) (localAx dc : Nat),
          concatLookup 1 (chunkYs.map liftFp16Tensor) k = some (srcT, localAx) ∧
          srcT.shape = [1, dc, 1, 1] ∧
          localAx < dc ∧
          ∃ (hlt : localAx < shapeProd srcT.shape) (hltF : c0 + k < shapeProd yFull.shape),
            srcT.data ⟨localAx, hlt⟩ = CoreQuantScalar.fp16 (yFull.data ⟨c0 + k, hltF⟩)) ∧
      (c0 < c → chunkYs ≠ []) := by
  unfold buildGapSplitChunks
  by_cases hLt : c0 < c
  · simp only [hLt, ↓reduceIte]
    let dc := min maxMultiPassPeReduceChannels (c - c0)
    let c1 := c0 + dc
    have hDcPos : 0 < dc := by simp only [dc, maxMultiPassPeReduceChannels]; omega
    have hC0LtC1 : c0 < c1 := by omega
    have hC1LeC : c1 ≤ c := by simp only [c1, dc]; omega
    have hDcEq : c1 - c0 = dc := by omega
    have hSub : c - c1 < c - c0 := by omega
    let sVal : TensorVal UInt16 := {
      shape := [1, dc, h, w]
      data := fun idx =>
        tvIn.data ⟨c0 * (h * w) + idx.val, by
          have hIdx : idx.val < dc * (h * w) := by
            have := idx.isLt
            simp only [shapeProd, Nat.one_mul, Nat.mul_one] at this
            exact this
          have hXProd : shapeProd tvIn.shape = c * (h * w) := by
            rw [hInSh]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
          rw [hXProd]
          have h1 : c0 * (h * w) + dc * (h * w) = c1 * (h * w) := by
            rw [← Nat.add_mul]
          have h2 : c1 * (h * w) ≤ c * (h * w) := Nat.mul_le_mul_right (h * w) hC1LeC
          omega⟩
    }
    have hEvalSl : evalSlice #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1] (liftFp16Tensor tvIn) =
        some (liftFp16Tensor sVal) := by
      have hSl := evalSlice_cSlice_liftFp16 tvIn c h w c0 c1 hInSh hH.1 hW.1 hC0LtC1 hC1LeC
      dsimp only at hSl
      rw [hSl]
      have hMkS : ∀ (n1 n2 : Nat) (hn : n1 = n2)
          (d1 : Fin (shapeProd [1, n1, h, w]) → UInt16)
          (d2 : Fin (shapeProd [1, n2, h, w]) → UInt16),
          (∀ (i : Nat) (h1 : i < shapeProd [1, n1, h, w]) (h2 : i < shapeProd [1, n2, h, w]), d1 ⟨i, h1⟩ = d2 ⟨i, h2⟩) →
          (⟨[1, n1, h, w], d1⟩ : TensorVal UInt16) = ⟨[1, n2, h, w], d2⟩ := by
        intro n1 n2 hn; subst hn; intro d1 d2 hd; congr 1; funext ⟨i, hi⟩; exact hd i hi hi
      exact congrArg (fun t => some (liftFp16Tensor t)) (hMkS (c1 - c0) dc hDcEq _ _ (fun _ _ _ => rfl))
    let sliceNode : IRNode CoreOp := {
      name := s!"{baseName}_cslice_{c0}"
      op := .slice #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1]
      inputs := #[inVid]
      outputs := #[(nextVid, { shape := #[1, dc, h, w], dtype := .fp16 })]
    }
    let env1 := Env.set envCore nextVid (liftFp16Tensor sVal)
    have hEvalSliceNd : evalNode onnxCoreQuantSem envCore sliceNode = some env1 :=
      evalSingleOutputNode_sem onnxCoreQuantSem envCore sliceNode [liftFp16Tensor tvIn] nextVid _ sVal
        rfl (by simp [sliceNode, lookupAll, hIn])
        (by simp [sliceNode, onnxCoreQuantSem, mkCoreSemantics, hEvalSl]) rfl
    obtain ⟨yChunk, hEvalChunk, hYChunkSh, hYChunkData⟩ :=
      evalCoreReduceVal_meanHW_cSlice tvIn sVal yFull c h w c0 c1 hInSh hC hH hW hC0LtC1 hC1LeC
        (by simp [sVal, hDcEq]) (fun i hi hiX => rfl) hEvalFull
    let redNode : IRNode CoreOp := {
      name := s!"{baseName}_red_{c0}"
      op := .reduce .mean #[2, 3] true 0
      inputs := #[nextVid]
      outputs := #[(nextVid + 1, { shape := #[1, dc, 1, 1], dtype := .fp16 })]
    }
    let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor yChunk)
    have hEnv1AtS : env1 nextVid = some (liftFp16Tensor sVal) := by simp [env1, Env.set]
    have hEvalRedNd : evalNode onnxCoreQuantSem env1 redNode = some env2 :=
      evalSingleOutputNode_sem onnxCoreQuantSem env1 redNode [liftFp16Tensor sVal] (nextVid + 1) _ yChunk
        rfl (by simp [redNode, lookupAll, hEnv1AtS])
        (by
          have hEC : evalCoreReduceVal .mean #[2, 3] true 0 sVal { shape := #[1, dc, 1, 1], dtype := .fp16 } = some [yChunk] := by
            simpa [hDcEq] using hEvalChunk
          simp [redNode, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
            coreFp16QuantEvalCompute, unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor,
            coreFp16EvalCompute, hEC])
        (by simpa [hDcEq] using hYChunkSh)
    have hEnv2In : env2 inVid = some (liftFp16Tensor tvIn) := by
      simp only [env2, env1, Env.set]
      have hNe1 : (inVid == nextVid + 1) = false := beq_false_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_lt hInLt))
      have hNe2 : (inVid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hInLt)
      rw [hNe1, hNe2]; exact hIn
    obtain ⟨envMid, restYs, hLeRest, hNoLutRest, hEvalRest, hPresLo, hPresHi, hLookupRest, hShapesRest,
      hSumRest, hConcatRest, _⟩ :=
      buildGapSplitChunks_sim baseName inVid c h w c1 (nextVid + 2) env2 tvIn yFull
        hC1LeC hC hH hW (Nat.lt_trans hInLt (by omega)) hEnv2In hInSh hEvalFull
    refine ⟨envMid, yChunk :: restYs, Nat.le_trans (Nat.le_add_right _ 2) hLeRest, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ hNil => by cases hNil⟩
    · intro x hx a hOp
      rcases List.mem_cons.mp hx with rfl | hx'
      · cases hOp
      · rcases List.mem_cons.mp hx' with rfl | hx''
        · cases hOp
        · exact hNoLutRest x hx'' a hOp
    · unfold evalNodes
      rw [hEvalSliceNd]
      dsimp only
      unfold evalNodes
      rw [hEvalRedNd]
      exact hEvalRest
    · intro v hv
      rw [hPresLo v (by omega)]
      simp only [env2, env1, Env.set]
      have hNe1 : (v == nextVid + 1) = false := beq_false_of_ne (by omega)
      have hNe2 : (v == nextVid) = false := beq_false_of_ne (by omega)
      rw [hNe1, hNe2]; rfl
    · intro v hv
      rw [hPresHi v hv]
      have hGe : nextVid + 2 ≤ v := Nat.le_trans hLeRest hv
      simp only [env2, env1, Env.set]
      have hNe1 : (v == nextVid + 1) = false := beq_false_of_ne (by omega)
      have hNe2 : (v == nextVid) = false := beq_false_of_ne (by omega)
      rw [hNe1, hNe2]; rfl
    · unfold lookupAll
      have hAtR : envMid (nextVid + 1) = some (liftFp16Tensor yChunk) := by
        rw [hPresLo (nextVid + 1) (by omega)]
        simp [env2, Env.set]
      rw [hAtR, hLookupRest]
      rfl
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | hMemR
      · exact ⟨dc, hDcPos, by simpa [hDcEq] using hYChunkSh⟩
      · exact hShapesRest t hMemR
    · simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift, hSumRest]
      have hGet1 : yChunk.shape.getD 1 0 = dc := by
        rw [hYChunkSh, hDcEq]; rfl
      rw [hGet1]; omega
    · intro k hk
      simp only [List.map_cons, concatLookup]
      have hGet1 : (liftFp16Tensor yChunk).shape.getD 1 0 = dc := by
        change yChunk.shape.getD 1 0 = dc
        rw [hYChunkSh, hDcEq]; rfl
      rw [hGet1]
      by_cases hKLt : k < dc
      · simp only [hKLt, ↓reduceIte]
        have hYSh : (liftFp16Tensor yChunk).shape = [1, dc, 1, 1] := by
          change yChunk.shape = [1, dc, 1, 1]; rw [hYChunkSh, hDcEq]
        have hProdChunk : shapeProd (liftFp16Tensor yChunk).shape = dc := by
          rw [hYSh]; simp [shapeProd]
        have hProdFull : shapeProd yFull.shape = c := by
          have hYFC := evalCoreReduceVal_meanHW_exists tvIn c h w hInSh hC hH hW
          rcases hYFC with ⟨y', hE', hSh', _⟩
          have hEq : yFull = y' := (List.cons.inj (Option.some.inj (hEvalFull.symm.trans hE'))).1
          rw [hEq, hSh']; simp [shapeProd]
        have hProdYChunk : shapeProd yChunk.shape = dc := hProdChunk
        refine ⟨liftFp16Tensor yChunk, k, dc, rfl, hYSh, hKLt, by omega, by omega, ?_⟩
        change CoreQuantScalar.fp16 (yChunk.data ⟨k, _⟩) = CoreQuantScalar.fp16 (yFull.data ⟨c0 + k, _⟩)
        exact congrArg CoreQuantScalar.fp16 (hYChunkData k (by omega) (by omega))
      · simp only [hKLt, ↓reduceIte]
        obtain ⟨srcT, localAx, dc', hCL, hSrcSh, hLocLt, hlt1, hlt2, hDat⟩ :=
          hConcatRest (k - dc) (by omega)
        have hAddEq : c1 + (k - dc) = c0 + k := by omega
        refine ⟨srcT, localAx, dc', hCL, hSrcSh, hLocLt, hlt1, hAddEq ▸ hlt2, ?_⟩
        rw [hDat]
        congr 1; congr 1; exact Fin.ext hAddEq
  · simp only [hLt, ↓reduceIte]
    refine ⟨envCore, [], Nat.le_refl _, (fun _ h => by cases h), rfl, fun _ _ => rfl, fun _ _ => rfl, rfl,
      (fun _ h => by cases h), (by simp only [List.foldl_nil]; omega), (fun k hk => by omega), fun h => False.elim h⟩
termination_by c - c0
decreasing_by
  exact hSub

theorem evalConcat_cGap_liftFp16
    (chunkYs : List (TensorVal UInt16)) (yFull : TensorVal UInt16) (c : Nat)
    (_hCPos : 0 < c) (hNonEmpty : chunkYs ≠ [])
    (hYFullSh : yFull.shape = [1, c, 1, 1])
    (hShapes : ∀ t ∈ chunkYs, ∃ dc, 0 < dc ∧ t.shape = [1, dc, 1, 1])
    (hSum : chunkYs.foldl (fun acc t => acc + t.shape.getD 1 0) 0 = c)
    (hConcat : ∀ (k : Nat), k < c →
      ∃ (srcT : TensorVal CoreQuantScalar) (localAx dc : Nat),
        concatLookup 1 (chunkYs.map liftFp16Tensor) k = some (srcT, localAx) ∧
        srcT.shape = [1, dc, 1, 1] ∧
        localAx < dc ∧
        ∃ (hlt : localAx < shapeProd srcT.shape) (hltF : 0 + k < shapeProd yFull.shape),
          srcT.data ⟨localAx, hlt⟩ = CoreQuantScalar.fp16 (yFull.data ⟨0 + k, hltF⟩)) :
    evalConcat 1 (chunkYs.map liftFp16Tensor) = some (liftFp16Tensor yFull) := by
  cases chunkYs with
  | nil => exact absurd rfl hNonEmpty
  | cons y0 rest =>
    obtain ⟨dc0, hDc0Pos, hY0Sh⟩ := hShapes y0 List.mem_cons_self
    let ts := (y0 :: rest).map liftFp16Tensor
    have hT0Sh : (liftFp16Tensor y0).shape = [1, dc0, 1, 1] := hY0Sh
    have hR : (liftFp16Tensor y0).shape.length = 4 := by rw [hT0Sh]; rfl
    have hAllPos0 : (liftFp16Tensor y0).shape.all (· > 0) = true := by
      rw [hT0Sh]; simp [hDc0Pos]
    have hCompat : (ts.all fun t =>
        t.shape.length == 4 &&
        t.shape.all (· > 0) &&
        (List.range 4).all fun i => i == 1 || t.shape.getD i 0 == (liftFp16Tensor y0).shape.getD i 0) = true := by
      rw [List.all_eq_true]
      intro t ht
      rw [List.mem_map] at ht
      rcases ht with ⟨u, huMem, rfl⟩
      obtain ⟨dcu, hDcuPos, hUSh⟩ := hShapes u huMem
      change (u.shape.length == 4 && u.shape.all (· > 0) &&
        (List.range 4).all fun i => i == 1 || u.shape.getD i 0 == (liftFp16Tensor y0).shape.getD i 0) = true
      rw [hUSh, hT0Sh]
      simp [List.range_succ, hDcuPos]
    have hSumTs : ts.foldl (fun acc t => acc + t.shape.getD 1 0) 0 = c := by
      simpa [ts, List.foldl_map, liftFp16Tensor] using hSum
    have hOutSh : ((List.range 4).map fun i =>
        if i == 1 then ts.foldl (fun acc t => acc + t.shape.getD 1 0) 0
        else (liftFp16Tensor y0).shape.getD i 0) = [1, c, 1, 1] := by
      rw [hSumTs, hT0Sh]
      simp [List.range_succ]
    have hN0Pos : 0 < shapeProd (liftFp16Tensor y0).shape := by
      rw [hT0Sh]; simp [shapeProd, hDc0Pos]
    have hCompat' : ((liftFp16Tensor y0 :: rest.map liftFp16Tensor).all fun t =>
        t.shape.length == 4 &&
        t.shape.all (· > 0) &&
        (List.range 4).all fun i => i == 1 || t.shape.getD i 0 == (liftFp16Tensor y0).shape.getD i 0) = true := hCompat
    unfold evalConcat
    simp only [List.map_cons, hR, hAllPos0, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, hCompat', hN0Pos, ↓reduceDIte]
    apply congrArg some
    have hShEq : ((List.range (liftFp16Tensor y0).shape.length).map fun i =>
        if i == 1 then ts.foldl (fun acc t => acc + t.shape.getD 1 0) 0
        else (liftFp16Tensor y0).shape.getD i 0) = yFull.shape := by
      rw [hR, hOutSh]; exact hYFullSh.symm
    have hMk : ∀ (sh1 sh2 : List Nat) (d1 : Fin (shapeProd sh1) → CoreQuantScalar)
        (d2 : Fin (shapeProd sh2) → CoreQuantScalar) (hS : sh1 = sh2),
        (∀ (i : Nat) (h1 : i < shapeProd sh1) (h2 : i < shapeProd sh2), d1 ⟨i, h1⟩ = d2 ⟨i, h2⟩) →
        (⟨sh1, d1⟩ : TensorVal CoreQuantScalar) = ⟨sh2, d2⟩ := by
      intro sh1 sh2 d1 d2 hS hD
      subst hS
      congr 1
      funext idx
      exact hD idx.val idx.isLt idx.isLt
    change _ = ({ shape := yFull.shape, data := fun idx => CoreQuantScalar.fp16 (yFull.data idx) } : TensorVal CoreQuantScalar)
    apply hMk _ _ _ _ hShEq
    intro i h1 h2
    have hiLt : i < c := by
      have : shapeProd yFull.shape = c := by
        rw [hYFullSh]; simp [shapeProd]
      omega
    have hOutSh' : ((List.range 4).map fun j =>
        if j == 1 then (liftFp16Tensor y0 :: rest.map liftFp16Tensor).foldl (fun acc t => acc + t.shape.getD 1 0) 0
        else (liftFp16Tensor y0).shape.getD j 0) = [1, c, 1, 1] := hOutSh
    have hUnf : unflatten ((List.range 4).map fun j =>
        if j == 1 then (liftFp16Tensor y0 :: rest.map liftFp16Tensor).foldl (fun acc t => acc + t.shape.getD 1 0) 0
        else (liftFp16Tensor y0).shape.getD j 0) i = [0, i, 0, 0] := by
      rw [hOutSh']
      simp only [unflatten, shapeProd, Nat.mul_one, Nat.div_eq_of_lt hiLt, Nat.mod_eq_of_lt hiLt,
        Nat.div_one, Nat.mod_one]
    obtain ⟨srcT, localAx, dcSrc, hCL, hSrcSh, hLocLt, hlt1, hlt2, hDat⟩ := hConcat i hiLt
    have hCL' : concatLookup 1 (liftFp16Tensor y0 :: rest.map liftFp16Tensor) i = some (srcT, localAx) := hCL
    dsimp only
    simp only [hUnf]
    have hAx : ([0, i, 0, 0] : List Nat).getD 1 0 = i := rfl
    rw [hAx, hCL']
    have hFIdx : flatIndex srcT.shape ((List.range 4).map fun j =>
        if j == 1 then localAx else ([0, i, 0, 0] : List Nat).getD j 0) = localAx := by
      rw [hSrcSh]
      simp [List.range_succ, flatIndex, shapeProd]
    dsimp only
    split
    · rename_i hlt'
      have hEqFin : (⟨flatIndex srcT.shape ((List.range 4).map fun j =>
          if j == 1 then localAx else ([0, i, 0, 0] : List Nat).getD j 0), hlt'⟩ : Fin (shapeProd srcT.shape)) =
          ⟨localAx, hlt1⟩ := Fin.ext hFIdx
      rw [hEqFin, hDat]
      change CoreQuantScalar.fp16 (yFull.data ⟨0 + i, hlt2⟩) = CoreQuantScalar.fp16 (yFull.data ⟨i, h2⟩)
      congr 1; congr 1; exact Fin.ext (Nat.zero_add i)
    · rename_i hNlt
      rw [hFIdx] at hNlt
      exact absurd hlt1 hNlt

theorem evalReshape_flatten_exists
    (x : TensorVal UInt16) (c : Nat)
    (hxSh : x.shape = [1, c, 1, 1]) (hC : 0 < c) :
    ∃ y : TensorVal UInt16,
      evalReshape #[1, c] x = some y ∧
      y.shape = [1, c] ∧
      ∀ idx, ∃ idx', y.data idx = x.data idx' := by
  have hProd : shapeProd (#[1, c] : Array Nat).toList = shapeProd x.shape := by
    rw [hxSh]; simp [shapeProd]
  have hAllPos : (#[1, c] : Array Nat).all (· > 0) = true := by
    rw [Array.all_eq_true]
    intro i hi
    have hi2 : i < 2 := hi
    cases i with
    | zero => simp
    | succ i' =>
      cases i' with
      | zero => simp [hC]
      | succ _ => omega
  refine ⟨{ shape := [1, c], data := fun idx => x.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProd⟩ }, ?_, rfl,
    fun idx => ⟨⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProd⟩, rfl⟩⟩
  simp only [evalReshape, hProd, ↓reduceDIte, hAllPos, ↓reduceIte]

theorem evalReshape_liftFp16Tensor (targetShape : Array Nat) (x y : TensorVal UInt16)
    (h : evalReshape targetShape x = some y) :
    evalReshape targetShape (liftFp16Tensor x) = some (liftFp16Tensor y) := by
  unfold evalReshape at h ⊢
  split at h
  · rename_i hProd
    split
    · split at h
      · rename_i hPos
        simp only [hPos, ↓reduceIte]
        cases h; rfl
      · cases h
    · rename_i hNot; exact absurd hProd hNot
  · cases h

theorem evalCoreConstVal_initSpec (spec : OnnxInitSpec) :
    let words := f16BytesToWords spec.fp16Bytes
    let tv : TensorVal UInt16 := {
      shape := spec.shape
      data := fun idx => words.getD idx.val 0x0000
    }
    coreFp16EvalCompute (.const (.fp16 spec.fp16Bytes)) [] [{ shape := spec.shape.toArray, dtype := .fp16 }] =
      some [tv] := by
  intro words tv
  have hPos : TensorType.hasPositiveDims { shape := spec.shape.toArray, dtype := .fp16 } = true := by
    unfold TensorType.hasPositiveDims
    have hAll := spec.posDims
    simp only [Array.all_eq_true, List.all_eq_true] at hAll ⊢
    intro i hi
    have hMem : spec.shape.toArray[i]'hi ∈ spec.shape := by simp
    exact hAll _ hMem
  have hWords : constPayloadToF16Words? (.fp16 spec.fp16Bytes) .fp16 (shapeProd spec.shape) = some words := by
    unfold constPayloadToF16Words?; simp [spec.bytesSize, words]
  simp only [coreFp16EvalCompute, List.toList_toArray, hPos, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, hWords]
  rfl

theorem evalCoreConvVal_of_geom
    (x w : TensorVal UInt16) (b? : Option (TensorVal UInt16))
    (outSh : List Nat) (inD outD : TensorDims)
    (kh kw sy sx : Nat) (pads : Array Nat) (groups : Nat)
    (pt' pl' : Nat) (isDw : Bool)
    (hInD : logicalToDims? x.shape = some inD)
    (hOutD : logicalToDims? outSh = some outD)
    (hPair : convShapePairOk x.shape outSh kh kw sy sx pads groups = true)
    (hGeom : checkCoreConvGeom? inD outD kh kw sy sx pads groups = some (pt', pl', isDw))
    (hWB : coreConvWBShapeOk w b? inD.c outD.c kh kw isDw = true) :
    (logicalToDims? outSh).isSome = true ∧
    ∃ y : TensorVal UInt16,
      evalCoreConvVal kh kw sy sx pads groups .none x w b?
        { shape := outSh.toArray, dtype := .fp16 } = some [y] ∧
      y.shape = outSh ∧
      ∀ idx, isF16NaN (y.data idx) = false := by
  refine ⟨by rw [hOutD]; rfl, ?_⟩
  let cinW' := if isDw then 1 else inD.c
  let tx := tensorValToTensorLogical inD x hInD
  let readIn (ch y0 x0 : Nat) : UInt16 :=
    if hc : ch < inD.c ∧ y0 < inD.h ∧ x0 < inD.w then
      tx ⟨ch, hc.1⟩ ⟨y0, hc.2.1⟩ ⟨x0, hc.2.2⟩
    else 0x0000
  let weightAt (oc ci tp : Nat) : UInt16 :=
    let idx := (oc * cinW' + ci) * (kh * kw) + tp
    if hi : idx < shapeProd w.shape then w.data ⟨idx, hi⟩ else 0x0000
  let bWords? : Option (Array UInt16) :=
    b?.map fun b =>
      Array.ofFn (n := outD.c) fun i =>
        if hi : i.val < shapeProd b.shape then b.data ⟨i.val, hi⟩ else 0x0000
  let biasAt (oc : Nat) : UInt16 :=
    match bWords? with
    | none => 0x0000
    | some b => b.getD oc 0x0000
  let outT : Tensor UInt16 outD := fun ch r col =>
    ConvActDesc.none.eval (evalNeConvPixel inD.h inD.w cinW' kh kw
      sy sx pt' pl' isDw readIn weightAt biasAt ch.val r.val col.val)
  let y : TensorVal UInt16 := tensorToTensorValLogical outSh outD hOutD outT
  refine ⟨y, ?_, rfl, fun idx => isF16NaN_q15ToFp16 _⟩
  unfold evalCoreConvVal
  have hFp : (DType.fp16 != DType.fp16) = false := rfl
  simp only [hFp, List.toList_toArray, hPair, Bool.not_true, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, extractConvAct?]
  split
  · rename_i inD2 outD2 actDesc hIn2 hOut2 hAct2
    have hEqIn : inD2 = inD := Option.some.inj (hIn2.symm.trans hInD)
    have hEqOut : outD2 = outD := Option.some.inj (hOut2.symm.trans hOutD)
    cases hAct2
    rcases hEqIn with rfl
    rcases hEqOut with rfl
    rw [hGeom]
    dsimp only
    rw [hWB]
    simp only [↓reduceIte, effectiveConvBias?, ConvActDesc.inputShift?]
    rfl
  · rename_i hContra
    exact False.elim (hContra inD outD .none hInD hOutD rfl)

private theorem except_ite_throw_jp {β : Type} {c : Bool} {e : String}
    {jp : Unit → Except String β} {r : β}
    (h : (if c = true then (throw e >>= jp) else jp ()) = .ok r) :
    c = false ∧ jp () = .ok r := by
  cases c with
  | true => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | false => exact ⟨rfl, by simpa using h⟩

theorem resolveOnnxConv_props
    {attrs : OnnxConvAttrs} {xSh wSh : List Nat} {bSh? : Option (List Nat)}
    {rc : ResolvedOnnxConv}
    (hRes : resolveOnnxConv attrs xSh wSh bSh? = .ok rc) :
    ∃ (cin hin win cout cinW kh kw pt pl pb pr pt' pl' : Nat)
      (isDw : Bool) (outD : TensorDims),
      xSh = [1, cin, hin, win] ∧
      wSh = [cout, cinW, kh, kw] ∧
      0 < cin ∧ 0 < hin ∧ 0 < win ∧ 0 < cout ∧
      rc.kh = kh ∧ rc.kw = kw ∧ rc.pads = #[pt, pl, pb, pr] ∧
      logicalToDims? xSh = some { c := cin, h := hin, w := win } ∧
      logicalToDims? rc.outShape = some outD ∧
      outD.c = cout ∧
      convShapePairOk xSh rc.outShape kh kw rc.sy rc.sx rc.pads rc.groups = true ∧
      checkCoreConvGeom? { c := cin, h := hin, w := win } outD kh kw rc.sy rc.sx rc.pads rc.groups =
        some (pt', pl', isDw) ∧
      cinW = (if isDw then 1 else cin) ∧
      (rc.groups = 1 → isDw = false ∧ cinW = cin) ∧
      (∀ bSh, bSh? = some bSh → bSh = [cout]) := by
  unfold resolveOnnxConv at hRes
  split at hRes
  · rename_i cin hin win cout cinW kh kw
    extract_lets groups jpBias jpGrp jpKS jp0 at hRes
    obtain ⟨_, hRes⟩ := except_ite_throw_jp hRes
    dsimp only [jp0] at hRes
    have hRes : jpKS () = .ok rc := by
      cases hKS : attrs.kernelShape? with
      | none => rw [hKS] at hRes; exact hRes
      | some ks => rcases ks with ⟨khA, kwA⟩; rw [hKS] at hRes; exact (except_ite_throw_jp hRes).2
    dsimp only [jpKS] at hRes
    obtain ⟨_, hRes⟩ := except_ite_throw_jp hRes
    dsimp only [jpGrp] at hRes
    have hBiasRes : (∀ bSh, bSh? = some bSh → bSh = [cout]) ∧ jpBias () = .ok rc := by
      cases bSh? with
      | none => exact ⟨(fun _ h => by cases h), hRes⟩
      | some bSh =>
        obtain ⟨hBNe, hNext⟩ := except_ite_throw_jp hRes
        exact ⟨(fun bSh' hEq => by cases hEq; simpa [bne_eq_false_iff_eq] using hBNe), hNext⟩
    obtain ⟨hBiasShape, hRes⟩ := hBiasRes
    dsimp -zeta -zetaHave only [jpBias] at hRes
    rcases hSt : attrs.strides?.getD (1, 1) with ⟨sy, sx⟩
    rw [hSt] at hRes
    dsimp -zeta -zetaHave only at hRes
    extract_lets jpPad at hRes
    have hPadRes : ∃ pt pl pb pr, jpPad (pt, pl, pb, pr) = .ok rc := by
      split at hRes
      · rcases hP : attrs.pads?.getD (0, 0, 0, 0) with ⟨pt, pl, pb, pr⟩
        rw [hP] at hRes
        exact ⟨pt, pl, pb, pr, by simpa [bind, Except.bind, pure, Except.pure] using hRes⟩
      · split at hRes
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hRes
        · split at hRes
          · exact ⟨0, 0, 0, 0, by simpa [bind, Except.bind, pure, Except.pure] using hRes⟩
          · split at hRes <;> exact ⟨_, _, _, _, by simpa [bind, Except.bind, pure, Except.pure] using hRes⟩
    obtain ⟨pt, pl, pb, pr, hRes⟩ := hPadRes
    dsimp -zeta -zetaHave only [jpPad] at hRes
    extract_lets hout wout outSh pads jpEnd jpPadChk at hRes
    obtain ⟨_, hRes⟩ := except_ite_throw_jp hRes
    dsimp -zeta -zetaHave only [jpPadChk] at hRes
    cases hInD : logicalToDims? [1, cin, hin, win] with
    | none => rw [hInD] at hRes; simp [throw, throwThe, MonadExceptOf.throw] at hRes
    | some inD =>
      rw [hInD] at hRes; dsimp -zeta -zetaHave only at hRes
      cases hOutD : logicalToDims? outSh with
      | none => rw [hOutD] at hRes; simp [throw, throwThe, MonadExceptOf.throw] at hRes
      | some outD =>
        rw [hOutD] at hRes; dsimp -zeta -zetaHave only at hRes
        cases hGeom : checkCoreConvGeom? inD outD kh kw sy sx pads groups with
        | none => rw [hGeom] at hRes; simp [throw, throwThe, MonadExceptOf.throw] at hRes
        | some cg =>
          rcases cg with ⟨pt', pl', isDw⟩
          rw [hGeom] at hRes; dsimp -zeta -zetaHave only at hRes
          extract_lets expectedCinW at hRes
          obtain ⟨hCinW, hPure⟩ := except_ite_throw_jp hRes
          dsimp -zeta -zetaHave only [jpEnd] at hPure
          cases hPure
          have hInDEq : inD = { c := cin, h := hin, w := win } := by
            simp only [logicalToDims?] at hInD
            split at hInD
            · exact (Option.some.inj hInD).symm
            · cases hInD
          subst hInDEq
          have hInPos := logicalToDims_pos hInD
          have hOutDC : outD.c = cout := by
            simp only [logicalToDims?, outSh] at hOutD
            split at hOutD
            · rw [← Option.some.inj hOutD]
            · cases hOutD
          have hOutPos : 0 < cout := hOutDC ▸ (logicalToDims_pos hOutD).1
          have hCinWEq : cinW = if isDw then 1 else cin := by
            simpa [expectedCinW, bne_eq_false_iff_eq] using hCinW
          have hGrp1Imp : groups = 1 → isDw = false ∧ cinW = cin := by
            intro hGrp1
            have hNotDw : isDw = false := by
              have hG := hGeom
              rw [hGrp1] at hG
              unfold checkCoreConvGeom? at hG
              have hL : pads.toList = [pt, pl, pb, pr] := rfl
              rw [hL] at hG; dsimp only at hG
              split at hG <;> split at hG <;> (cases hG) <;>
                (by_cases hc : cin > 1
                 · simp [beq_false_of_ne (by omega : 1 ≠ cin)]
                 · simp [decide_eq_false hc])
            exact ⟨hNotDw, by simpa [hNotDw] using hCinWEq⟩
          exact ⟨cin, hin, win, cout, cinW, kh, kw, pt, pl, pb, pr, pt', pl', isDw, outD,
            rfl, rfl, hInPos.1, hInPos.2.1, hInPos.2.2, hOutPos, rfl, rfl, rfl,
            rfl, hOutD, hOutDC, rfl, hGeom, hCinWEq, hGrp1Imp, hBiasShape⟩
  · simp [throw, throwThe, MonadExceptOf.throw] at hRes

theorem evalCoreConvVal_exists
    (attrs : OnnxConvAttrs) (x w : TensorVal UInt16) (b? : Option (TensorVal UInt16))
    (rc : ResolvedOnnxConv)
    (hRes : resolveOnnxConv attrs x.shape w.shape (b?.map (·.shape)) = .ok rc) :
    (logicalToDims? rc.outShape).isSome = true ∧
    ∃ y : TensorVal UInt16,
      evalCoreConvVal rc.kh rc.kw rc.sy rc.sx rc.pads rc.groups .none x w b?
        { shape := rc.outShape.toArray, dtype := .fp16 } = some [y] ∧
      y.shape = rc.outShape ∧
      ∀ idx, isF16NaN (y.data idx) = false := by
  obtain ⟨cin, hin, win, cout, cinW, kh, kw, pt, pl, pb, pr, pt', pl', isDw, outD,
    hX, hW, _, _, _, _, hKh, hKw, _, hInD, hOutD, hOutDC, hPair, hGeom, hCinWEq, _, hBiasSh⟩ :=
    resolveOnnxConv_props hRes
  have hWB : coreConvWBShapeOk w b? cin outD.c kh kw isDw = true := by
    unfold coreConvWBShapeOk
    rw [hW, hOutDC, hCinWEq]
    cases hB : b? with
    | none => simp
    | some b => simp [hBiasSh b.shape (by simp [hB])]
  rw [hKh, hKw]
  exact evalCoreConvVal_of_geom x w b? rc.outShape { c := cin, h := hin, w := win } outD
    kh kw rc.sy rc.sx rc.pads rc.groups pt' pl' isDw hInD hOutD hPair hGeom hWB

theorem evalCoreConvVal_exists_gemm
    (x w : TensorVal UInt16) (b? : Option (TensorVal UInt16)) (cin cout : Nat)
    (hXSh : x.shape = [1, cin]) (hWSh : w.shape = [cout, cin, 1, 1])
    (hBSh : ∀ b, b? = some b → b.shape = [cout])
    (hCinPos : 0 < cin) (hCoutPos : 0 < cout) :
    (logicalToDims? [1, cout]).isSome = true ∧
    ∃ y : TensorVal UInt16,
      evalCoreConvVal 1 1 1 1 #[0, 0, 0, 0] 1 .none x w b?
        { shape := #[1, cout], dtype := .fp16 } = some [y] ∧
      y.shape = [1, cout] ∧
      ∀ idx, isF16NaN (y.data idx) = false := by
  let inD : TensorDims := { c := cin, h := 1, w := 1 }
  let outD : TensorDims := { c := cout, h := 1, w := 1 }
  have hInD : logicalToDims? x.shape = some inD := by
    rw [hXSh]; unfold logicalToDims?; simp [hCinPos, inD]
  have hOutD : logicalToDims? [1, cout] = some outD := by
    unfold logicalToDims?; simp [hCoutPos, outD]
  have hGeom : checkCoreConvGeom? inD outD 1 1 1 1 #[0, 0, 0, 0] 1 = some (0, 0, false) := by
    unfold checkCoreConvGeom?; simp [inD, outD]
  have hWB : coreConvWBShapeOk w b? inD.c outD.c 1 1 false = true := by
    unfold coreConvWBShapeOk
    rw [hWSh]
    cases hB : b? with
    | none => simp [inD, outD]
    | some b =>
      have hb := hBSh b hB
      simp [inD, outD, hb]
  exact evalCoreConvVal_of_geom x w b? [1, cout] inD outD 1 1 1 1 #[0, 0, 0, 0] 1 0 0 false
    hInD hOutD (by rw [hXSh]; rfl) hGeom hWB

-- ============================================================================
-- Shared Single-Step Environment & Simulation Helpers
-- ============================================================================

theorem outNe_of_notDup {mp : OnnxLowerMap} {outName nm : String}
    {vid : ValueId} {sh : List Nat} {isC : Bool}
    (hNotDup : (lookupLowerMap mp outName).isSome = false)
    (hM : lookupLowerMap mp nm = some (vid, sh, isC)) :
    (outName == nm) = false := by
  cases hEq : (outName == nm) with
  | false => rfl
  | true =>
    have hNmEq : outName = nm := beq_iff_eq.mp hEq
    rw [hNmEq, hM] at hNotDup; simp at hNotDup

theorem liftFp16Tensor_inj {a b : TensorVal UInt16}
    (h : liftFp16Tensor a = liftFp16Tensor b) : a = b := by
  have hUn := congrArg unliftFp16Tensor? h
  rw [unliftFp16Tensor_liftFp16Tensor, unliftFp16Tensor_liftFp16Tensor] at hUn
  exact Option.some.inj hUn

theorem allNonNaN_val {mp : OnnxLowerMap} {envOnnx : OnnxValEnv}
    {nm : String} {vid : ValueId} {sh : List Nat} {tv : TensorVal UInt16}
    (hNN : AllNonNaN mp envOnnx)
    (hLu : lookupLowerMap mp nm = some (vid, sh, false))
    (hO : onnxValEnvLookup envOnnx nm = some tv) :
    ∀ idx, isF16NaN (tv.data idx) = false := by
  obtain ⟨tvEq, hOEq, hNNFn⟩ := hNN nm vid sh false hLu rfl
  have h1 : tv = tvEq := Option.some.inj (hO.symm.trans hOEq)
  subst h1
  exact hNNFn

theorem lowerEnvRel_step_mid {nextVid nvMid : Nat} {mp : OnnxLowerMap}
    {envOnnx : OnnxValEnv} {envCore envMid : Env CoreQuantScalar}
    {outName : String} {outShape : List Nat} (isC : Bool) {yOnnx : TensorVal UInt16}
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hNvLe : nextVid ≤ nvMid)
    (hMidPresLo : ∀ v, v < nextVid → envMid v = envCore v)
    (hMidPresHi : ∀ v, nvMid ≤ v → envMid v = envCore v)
    (hYOnnxSh : yOnnx.shape = outShape)
    (hOutDims : isC = false → (onnxShapeToDims? outShape).isSome = true) :
    LowerEnvRel (nvMid + 1) ((outName, nvMid, outShape, isC) :: mp)
      ((outName, yOnnx) :: envOnnx)
      (Env.set envMid nvMid (liftFp16Tensor (if isC then yOnnx else liftOnnxToCoreTensorVal yOnnx))) := by
  refine ⟨fun nm => ?_, fun nm vid sh isC' hLu1 => ?_, fun v hv => ?_⟩
  · unfold lookupLowerMap onnxValEnvLookup
    by_cases hEq : (outName == nm) = true
    · simp [hEq]
    · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
      simp [hF, hRel.1 nm]
  · unfold lookupLowerMap at hLu1
    by_cases hEq : (outName == nm) = true
    · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
      rcases hLu1 with ⟨rfl, rfl, rfl⟩
      refine ⟨Nat.lt_succ_self _, yOnnx, ?_, ?_, hYOnnxSh, hOutDims⟩
      · unfold onnxValEnvLookup; simp [hEq]
      · simp [Env.set]
    · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
      rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
      obtain ⟨hLt, tv, hO, hC, hS, hD⟩ := hRel.2.1 nm vid sh isC' hLu1
      refine ⟨Nat.lt_of_lt_of_le hLt (Nat.le_succ_of_le hNvLe), tv, ?_, ?_, hS, hD⟩
      · unfold onnxValEnvLookup; simp [hF, hO]
      · simp only [Env.set]
        have hNe : (vid == nvMid) = false := beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hLt hNvLe))
        simp only [hNe, Bool.false_eq_true, ↓reduceIte]
        rw [hMidPresLo vid hLt]; exact hC
  · simp only [Env.set]
    have hNe : (v == nvMid) = false := beq_false_of_ne (by omega)
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    rw [hMidPresHi v (by omega)]
    exact hRel.2.2 v (by omega)

theorem allNonNaN_step {mp : OnnxLowerMap} {envOnnx : OnnxValEnv}
    {outName : String} {nvMid : Nat} {outShape : List Nat} (isC : Bool) {yOnnx : TensorVal UInt16}
    (hNN : AllNonNaN mp envOnnx)
    (hYNN : isC = false → ∀ idx, isF16NaN (yOnnx.data idx) = false) :
    AllNonNaN ((outName, nvMid, outShape, isC) :: mp) ((outName, yOnnx) :: envOnnx) := by
  intro nm vid sh isC' hLu1 hIsCF
  unfold lookupLowerMap at hLu1
  by_cases hEq : (outName == nm) = true
  · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
    rcases hLu1 with ⟨rfl, rfl, rfl⟩
    refine ⟨yOnnx, ?_, hYNN hIsCF⟩
    unfold onnxValEnvLookup; simp [hEq]
  · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
    rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
    obtain ⟨tv, hO, hN⟩ := hNN nm vid sh isC' hLu1 hIsCF
    refine ⟨tv, ?_, hN⟩
    unfold onnxValEnvLookup; simp [hF, hO]

theorem registerOnnxInputs_rel
    (specs : List OnnxInputSpec) (surfs : List (Machine.Surface UInt16))
    (nextVid : Nat) (mp : OnnxLowerMap) (accIn : List (ValueId × String × TensorType))
    (envOnnx : OnnxValEnv) (envCore : Env CoreQuantScalar)
    (hLen : surfs.length = specs.length)
    (hSurfs : ∀ (i : Fin specs.length),
      ∃ t : Tensor UInt16 (specs[i]'i.isLt).dims,
        surfs[i.val]'(hLen.symm ▸ i.isLt) = surfaceOf (specs[i]'i.isLt).dims t)
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    let res := registerOnnxInputs specs nextVid mp accIn
    ∃ (envOnnx' : OnnxValEnv) (envCore' : Env CoreQuantScalar),
      buildOnnxInputEnv specs surfs envOnnx = .ok envOnnx' ∧
      LowerEnvRel res.1 res.2.1 envOnnx' envCore' ∧
      ((AllNonNaN mp envOnnx ∧
        ∀ (i : Fin specs.length) (t : Tensor UInt16 (specs[i]'i.isLt).dims),
          surfs[i.val]'(hLen.symm ▸ i.isLt) = surfaceOf (specs[i]'i.isLt).dims t →
          ∀ ch r col, isF16NaN (t ch r col) = false) →
       AllNonNaN res.2.1 envOnnx') ∧
      (∀ v, v < nextVid → envCore' v = envCore v) ∧
      (∀ (i : Fin specs.length),
        ∃ t : Tensor UInt16 (specs[i]'i.isLt).dims,
          surfs[i.val]'(hLen.symm ▸ i.isLt) = surfaceOf (specs[i]'i.isLt).dims t ∧
          envCore' (nextVid + i.val) =
            some (liftFp16Tensor (tensorToTensorValLogical (onnxShapeToCoreShape (specs[i]'i.isLt).shape)
              (specs[i]'i.isLt).dims
              ((onnxShapeToDims?_eq_logicalToDims?_core (specs[i]'i.isLt).shape).symm.trans (specs[i]'i.isLt).shapeValid)
              t))) := by
  induction specs generalizing surfs nextVid mp accIn envOnnx envCore with
  | nil =>
    cases surfs with
    | cons _ _ => simp at hLen
    | nil =>
      refine ⟨envOnnx, envCore, rfl, hRel, fun h => h.1, fun _ _ => rfl, fun i => by cases i.isLt⟩
  | cons spec rest ih =>
    cases surfs with
    | nil => simp at hLen
    | cons surf srest =>
      have hCore0 : logicalToDims? (onnxShapeToCoreShape spec.shape) = some spec.dims :=
        (onnxShapeToDims?_eq_logicalToDims?_core spec.shape).symm.trans spec.shapeValid
      obtain ⟨t0, hSurf0⟩ := hSurfs ⟨0, Nat.zero_lt_succ _⟩
      dsimp only [List.getElem_cons_zero] at hSurf0
      have hPresent : surfaceAllActivePresent spec.dims surf = true := by
        rw [hSurf0]; exact surfaceAllActivePresent_surfaceOf spec.dims t0
      have hRead : surfaceReadTensor spec.dims surf = t0 := by
        rw [hSurf0]; exact surfaceReadTensor_surfaceOf spec.dims t0
      let tvCore0 : TensorVal UInt16 := tensorToTensorValLogical (onnxShapeToCoreShape spec.shape) spec.dims hCore0 t0
      let tvOnnx0 : TensorVal UInt16 :=
        if hlog : logicalToDims? spec.shape = some spec.dims then
          tensorToTensorValLogical spec.shape spec.dims hlog t0
        else
          { shape := spec.shape
            data := fun idx =>
              tvCore0.data ⟨idx.val,
                Nat.lt_of_lt_of_eq idx.isLt (shapeProd_onnxShapeToCoreShape spec.shape).symm⟩ }
      have hTvOnnx0Sh : tvOnnx0.shape = spec.shape := by
        dsimp only [tvOnnx0]; split <;> rfl
      have hLift0 : tvCore0 = liftOnnxToCoreTensorVal tvOnnx0 := by
        dsimp only [tvOnnx0]
        split
        · rename_i hlog
          rw [liftOnnxToCoreTensorVal_of_logicalToDims (by simpa [tensorToTensorValLogical] using hlog)]
          have hSame : onnxShapeToCoreShape spec.shape = spec.shape :=
            onnxShapeToCoreShape_of_logicalToDims? hlog
          exact tensorVal_mk_eq_lift hSame _ _ (fun _ => rfl)
        · dsimp only [liftOnnxToCoreTensorVal, tvCore0]
          rfl
      let envOnnx1 : OnnxValEnv := (spec.name, tvOnnx0) :: envOnnx
      let envCore1 : Env CoreQuantScalar := Env.set envCore nextVid (liftFp16Tensor tvCore0)
      let mp1 : OnnxLowerMap := (spec.name, nextVid, spec.shape, false) :: mp
      have hRel1 : LowerEnvRel (nextVid + 1) mp1 envOnnx1 envCore1 := by
        have hR := lowerEnvRel_step_mid (envMid := envCore) (outName := spec.name) (yOnnx := tvOnnx0)
          false hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl)
          hTvOnnx0Sh (fun _ => by rw [spec.shapeValid]; rfl)
        simpa [mp1, envOnnx1, envCore1, hLift0] using hR
      have hLen' : srest.length = rest.length := by simpa using hLen
      have hSurfs' : ∀ (i : Fin rest.length),
          ∃ t : Tensor UInt16 (rest[i]'i.isLt).dims,
            srest[i.val]'(hLen'.symm ▸ i.isLt) = surfaceOf (rest[i]'i.isLt).dims t :=
        fun i => hSurfs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      obtain ⟨envOnnx', envCore', hBuildRest, hRel', hNNRest, hPres', hAtRest⟩ :=
        ih srest (nextVid + 1) mp1
          ((nextVid, spec.name, { shape := (onnxShapeToCoreShape spec.shape).toArray, dtype := .fp16 }) :: accIn)
          envOnnx1 envCore1 hLen' hSurfs' hRel1
      refine ⟨envOnnx', envCore', ?_, hRel', fun hNN => ?_, fun v hv => ?_, fun i => ?_⟩
      · unfold buildOnnxInputEnv
        simp only [hPresent, ↓reduceIte]
        have hTvEq : (if hlog : logicalToDims? spec.shape = some spec.dims then
            tensorToTensorValLogical spec.shape spec.dims hlog (surfaceReadTensor spec.dims surf)
          else
            { shape := spec.shape
              data := fun idx =>
                (tensorToTensorValLogical (onnxShapeToCoreShape spec.shape) spec.dims
                  ((onnxShapeToDims?_eq_logicalToDims?_core spec.shape).symm.trans spec.shapeValid)
                  (surfaceReadTensor spec.dims surf)).data
                  ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt (shapeProd_onnxShapeToCoreShape spec.shape).symm⟩ }) =
          tvOnnx0 := by
          rw [hRead]
        rw [hTvEq]
        exact hBuildRest
      · exact hNNRest
          ⟨allNonNaN_step false hNN.1
             (fun _ idx => by
               by_cases hlog : logicalToDims? spec.shape = some spec.dims
               · have hData : tvOnnx0 = tensorToTensorValLogical spec.shape spec.dims hlog t0 := by
                   simp [tvOnnx0, hlog]
                 rcases idx with ⟨k, hk⟩
                 have hEqVal : tvOnnx0.data ⟨k, hk⟩ =
                     (tensorToTensorValLogical spec.shape spec.dims hlog t0).data ⟨k, hData ▸ hk⟩ := by
                   generalize hTv : tvOnnx0 = tv at hData hk ⊢; subst hData; rfl
                 rw [hEqVal]
                 exact hNN.2 ⟨0, Nat.zero_lt_succ _⟩ t0 hSurf0 _ _ _
               · have hData : tvOnnx0 = { shape := spec.shape, data := fun i => tvCore0.data ⟨i.val,
                     Nat.lt_of_lt_of_eq i.isLt (shapeProd_onnxShapeToCoreShape spec.shape).symm⟩ } := by
                   simp [tvOnnx0, hlog]
                 rcases idx with ⟨k, hk⟩
                 have hk' : k < shapeProd spec.shape := hTvOnnx0Sh ▸ hk
                 have hEqVal : tvOnnx0.data ⟨k, hk⟩ =
                     tvCore0.data ⟨k, Nat.lt_of_lt_of_eq hk' (shapeProd_onnxShapeToCoreShape spec.shape).symm⟩ := by
                   generalize hTv : tvOnnx0 = tv at hData hk ⊢; subst hData; rfl
                 rw [hEqVal]
                 exact hNN.2 ⟨0, Nat.zero_lt_succ _⟩ t0 hSurf0 _ _ _),
           fun i t hSt => hNN.2 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ t hSt⟩
      · rw [hPres' v (Nat.lt_succ_of_lt hv)]
        simp only [envCore1, Env.set]
        have hNe : (v == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hv)
        simp [hNe]
      · cases i with
        | mk k hk =>
          cases k with
          | zero =>
            refine ⟨t0, hSurf0, ?_⟩
            rw [Nat.add_zero, hPres' nextVid (Nat.lt_succ_self _)]
            simp only [envCore1, Env.set, beq_self_eq_true, ↓reduceIte]
            rfl
          | succ k' =>
            obtain ⟨tk, hSk, hCk⟩ := hAtRest ⟨k', Nat.lt_of_succ_lt_succ hk⟩
            refine ⟨tk, hSk, ?_⟩
            have hIdxEq : nextVid + (k' + 1) = (nextVid + 1) + k' := by omega
            rw [hIdxEq]
            exact hCk

theorem registerOnnxInitializers_sim
    (inits : List OnnxInitSpec) (nextVid : Nat) (mp : OnnxLowerMap)
    (acc : List (IRNode CoreOp))
    (envOnnx : OnnxValEnv) (envCore : Env CoreQuantScalar)
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    let res := registerOnnxInitializers inits nextVid mp acc
    res.1 = nextVid + inits.length ∧
    ∃ (initNodes : List (IRNode CoreOp)) (envCore' : Env CoreQuantScalar),
      res.2.2.reverse = acc.reverse ++ initNodes ∧
      (∀ nd ∈ initNodes, ∃ bytes, nd.op = .const (.fp16 bytes)) ∧
      evalNodes onnxCoreQuantSem envCore initNodes = some envCore' ∧
      evalNodes coreFp16QuantSem envCore initNodes = some envCore' ∧
      LowerEnvRel res.1 res.2.1 (buildOnnxInitEnv inits envOnnx) envCore' ∧
      (AllNonNaN mp envOnnx →
        AllNonNaN res.2.1 (buildOnnxInitEnv inits envOnnx)) := by
  induction inits generalizing nextVid mp acc envOnnx envCore with
  | nil =>
    refine ⟨by simp [registerOnnxInitializers], [], envCore,
      by simp [registerOnnxInitializers], (fun _ hm => by cases hm), rfl, rfl, hRel, id⟩
  | cons spec rest ih =>
    let words := f16BytesToWords spec.fp16Bytes
    let tv0 : TensorVal UInt16 := {
      shape := spec.shape
      data := fun idx => words.getD idx.val 0x0000
    }
    let coreNd : IRNode CoreOp := {
      name := spec.name
      op := .const (.fp16 spec.fp16Bytes)
      inputs := #[]
      outputs := #[(nextVid, { shape := spec.shape.toArray, dtype := .fp16 })]
    }
    let mp1 : OnnxLowerMap := (spec.name, nextVid, spec.shape, true) :: mp
    let envOnnx1 : OnnxValEnv := (spec.name, tv0) :: envOnnx
    let envCore1 : Env CoreQuantScalar := Env.set envCore nextVid (liftFp16Tensor tv0)
    have hEval0Onnx : evalNode onnxCoreQuantSem envCore coreNd = some envCore1 :=
      evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNd [] nextVid _ tv0 rfl rfl
        (by simp [coreNd, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
              coreFp16QuantEvalCompute, unliftFp16Tensors?, evalCoreConstVal_initSpec spec, words, tv0])
        rfl
    have hEval0Core : evalNode coreFp16QuantSem envCore coreNd = some envCore1 := by
      rw [evalNode_onnx_eq_core_of_ne_lut envCore coreNd (fun _ h => by cases h)]
      exact hEval0Onnx
    have hRel1 : LowerEnvRel (nextVid + 1) mp1 envOnnx1 envCore1 :=
      lowerEnvRel_step_mid true hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl)
        rfl (fun hF => by cases hF)
    obtain ⟨hNxtRest, restNodes, envCore', hRevEq, hNoSubRest, hEvalOnnxRest, hEvalCoreRest, hRel', hNNRest⟩ :=
      ih (nextVid + 1) mp1 (coreNd :: acc) envOnnx1 envCore1 hRel1
    refine ⟨by unfold registerOnnxInitializers; rw [hNxtRest]; simp; omega,
      coreNd :: restNodes, envCore', ?_, ?_, ?_, ?_, hRel', ?_⟩
    · simpa [registerOnnxInitializers, List.reverse_cons, List.append_assoc] using hRevEq
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hM
      · exact ⟨spec.fp16Bytes, rfl⟩
      · exact hNoSubRest x hM
    · unfold evalNodes; rw [hEval0Onnx]; exact hEvalOnnxRest
    · unfold evalNodes; rw [hEval0Core]; exact hEvalCoreRest
    · intro hNN
      exact hNNRest (allNonNaN_step true hNN (fun hF => by cases hF))

@[expose] def InitEnvMatch (inits : List OnnxInitSpec) (envOnnx : OnnxValEnv) : Prop :=
  ∀ name spec, lookupOnnxInitSpec inits name = some spec →
    onnxValEnvLookup envOnnx name = some {
      shape := spec.shape
      data := fun idx => (f16BytesToWords spec.fp16Bytes).getD idx.val 0x0000
    }

theorem initEnvMatch_cons {inits : List OnnxInitSpec} {envOnnx : OnnxValEnv}
    {outName : String} {y : TensorVal UInt16}
    (hInit : InitEnvMatch inits envOnnx)
    (hFresh : (onnxValEnvLookup envOnnx outName).isSome = false) :
    InitEnvMatch inits ((outName, y) :: envOnnx) := by
  intro nm spec hLu
  have hOld := hInit nm spec hLu
  unfold onnxValEnvLookup
  by_cases hEq : (outName == nm) = true
  · have hNm : outName = nm := beq_iff_eq.mp hEq
    rw [hNm, hOld] at hFresh; simp at hFresh
  · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
    simp [hF, hOld]

theorem extractOnnxInitSpecsAux_not_in_seen
    {ts : List OnnxTensor} {seen : List String} {specs : List OnnxInitSpec}
    (h : extractOnnxInitSpecsAux ts seen = .ok specs) :
    ∀ s ∈ specs, ¬ (s.name ∈ seen) := by
  induction ts generalizing seen specs with
  | nil => unfold extractOnnxInitSpecsAux at h; cases h; intro _ hm; cases hm
  | cons t rest ih =>
    unfold extractOnnxInitSpecsAux at h
    obtain ⟨spec, _, h1⟩ := except_bind_ok h
    obtain ⟨hNotSeen, h2⟩ := except_ite_throw_ok h1
    obtain ⟨tail, hTail, hPure⟩ := except_bind_ok h2
    cases hPure
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hMemTail
    · simpa [List.contains_eq_mem] using hNotSeen
    · have hN := ih hTail s hMemTail
      exact fun hm => hN (List.mem_cons_of_mem _ hm)

theorem extractOnnxInitSpecsAux_nodup
    {ts : List OnnxTensor} {seen : List String} {specs : List OnnxInitSpec}
    (h : extractOnnxInitSpecsAux ts seen = .ok specs) :
    (specs.map (·.name)).Nodup := by
  induction ts generalizing seen specs with
  | nil => unfold extractOnnxInitSpecsAux at h; cases h; exact List.nodup_nil
  | cons t rest ih =>
    unfold extractOnnxInitSpecsAux at h
    obtain ⟨spec, _, h1⟩ := except_bind_ok h
    obtain ⟨_, h2⟩ := except_ite_throw_ok h1
    obtain ⟨tail, hTail, hPure⟩ := except_bind_ok h2
    cases hPure
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hTail⟩
    intro hIn
    rw [List.mem_map] at hIn
    rcases hIn with ⟨s, hsMem, hsEq⟩
    have hNotIn := extractOnnxInitSpecsAux_not_in_seen hTail s hsMem
    exact hNotIn (by rw [hsEq]; exact List.mem_cons_self)

theorem onnxValEnvLookup_buildOnnxInitEnv_pres
    (inits : List OnnxInitSpec) (acc : OnnxValEnv) (nm : String)
    (hNotIn : nm ∉ inits.map (·.name)) :
    onnxValEnvLookup (buildOnnxInitEnv inits acc) nm = onnxValEnvLookup acc nm := by
  induction inits generalizing acc with
  | nil => rfl
  | cons spec rest ih =>
    have hNe : spec.name ≠ nm := fun heq => hNotIn (by simp [heq])
    have hNotRest : nm ∉ rest.map (·.name) := fun hm => hNotIn (List.mem_cons_of_mem _ hm)
    unfold buildOnnxInitEnv
    rw [ih _ hNotRest]
    have hF : (spec.name == nm) = false := beq_false_of_ne hNe
    simp only [onnxValEnvLookup, hF, Bool.false_eq_true, ↓reduceIte]

theorem buildOnnxInitEnv_initEnvMatch
    (inits : List OnnxInitSpec) (acc : OnnxValEnv)
    (hNodup : (inits.map (·.name)).Nodup) :
    InitEnvMatch inits (buildOnnxInitEnv inits acc) := by
  induction inits generalizing acc with
  | nil => intro _ _ h; cases h
  | cons spec rest ih =>
    rw [List.map_cons, List.nodup_cons] at hNodup
    intro nm sp hLu
    unfold lookupOnnxInitSpec at hLu
    by_cases hEq : (spec.name == nm) = true
    · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq] at hLu
      subst hLu
      have hNmEq : spec.name = nm := beq_iff_eq.mp hEq
      unfold buildOnnxInitEnv
      rw [onnxValEnvLookup_buildOnnxInitEnv_pres rest _ nm (hNmEq ▸ hNodup.1)]
      unfold onnxValEnvLookup
      simp [hEq]
    · have hF : (spec.name == nm) = false := Bool.eq_false_iff.mpr hEq
      rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
      unfold buildOnnxInitEnv
      exact ih _ hNodup.2 nm sp hLu

theorem extractDefaultOnnxOpsetGo_implies_check
    {ops : List OnnxOpsetImport} {found? : Option Int} {v : Int}
    (h : extractDefaultOnnxOpsetGo found? ops = .ok v) :
    checkOnnxOpsetImportsGo found?.isSome ops = .ok () := by
  induction ops generalizing found? with
  | nil =>
    unfold extractDefaultOnnxOpsetGo at h
    cases found? with
    | none => cases h
    | some _ => rfl
  | cons op rest ih =>
    unfold extractDefaultOnnxOpsetGo at h
    unfold checkOnnxOpsetImportsGo
    by_cases hDom : (op.domain.isEmpty || op.domain == "ai.onnx") = true
    · simp only [hDom, ↓reduceIte] at h ⊢
      cases hF : found?.isSome with
      | true => simp [hF] at h
      | false =>
        simp only [hF, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hLt : op.version < 7
        · simp [hLt] at h
        · simp only [hLt, ↓reduceIte] at h ⊢
          exact ih h
    · have hDomF : (op.domain.isEmpty || op.domain == "ai.onnx") = false := Bool.eq_false_iff.mpr hDom
      simp only [hDomF, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact ih h

theorem extractDefaultOnnxOpset_implies_check
    {ops : List OnnxOpsetImport} {v : Int}
    (h : extractDefaultOnnxOpset ops = .ok v) :
    checkOnnxOpsetImports ops = .ok () :=
  extractDefaultOnnxOpsetGo_implies_check h

theorem extractOnnxAllInitSpecsWithQuantAux_not_in_seen
    {ts : List OnnxTensor} {seen : List String}
    {fp16s : List OnnxInitSpec} {i64s : OnnxInt64InitMap} {qs : OnnxQuantInitMap}
    (h : extractOnnxAllInitSpecsWithQuantAux ts seen = .ok (fp16s, i64s, qs)) :
    ∀ s ∈ fp16s, ¬ (s.name ∈ seen) := by
  induction ts generalizing seen fp16s i64s qs with
  | nil => unfold extractOnnxAllInitSpecsWithQuantAux at h; cases h; intro _ hm; cases hm
  | cons t rest ih =>
    unfold extractOnnxAllInitSpecsWithQuantAux at h
    by_cases h16 : (t.dataType == onnxFloat16) = true
    · simp only [h16, ↓reduceIte] at h
      obtain ⟨spec, _, h1⟩ := except_bind_ok h
      obtain ⟨hNotSeen, h2⟩ := except_ite_throw_ok h1
      obtain ⟨⟨fp16Tail, i64Tail, qTail⟩, hTail, hPure⟩ := except_bind_ok h2
      cases hPure
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hMemTail
      · simpa [List.contains_eq_mem] using hNotSeen
      · exact fun hm => ih hTail s hMemTail (List.mem_cons_of_mem _ hm)
    · have h16F : (t.dataType == onnxFloat16) = false := Bool.eq_false_iff.mpr h16
      simp only [h16F, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h64 : (t.dataType == onnxInt64) = true
      · simp only [h64, ↓reduceIte] at h
        obtain ⟨spec, _, h1⟩ := except_bind_ok h
        obtain ⟨_, h2⟩ := except_ite_throw_ok h1
        obtain ⟨⟨fp16Tail, i64Tail, qTail⟩, hTail, hPure⟩ := except_bind_ok h2
        cases hPure
        intro s hs hm
        exact ih hTail s hs (List.mem_cons_of_mem _ hm)
      · have h64F : (t.dataType == onnxInt64) = false := Bool.eq_false_iff.mpr h64
        simp only [h64F, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hQ : isOnnxQuantDataType t.dataType = true
        · simp only [hQ, ↓reduceIte] at h
          obtain ⟨spec, _, h1⟩ := except_bind_ok h
          obtain ⟨_, h2⟩ := except_ite_throw_ok h1
          obtain ⟨⟨fp16Tail, i64Tail, qTail⟩, hTail, hPure⟩ := except_bind_ok h2
          cases hPure
          intro s hs hm
          exact ih hTail s hs (List.mem_cons_of_mem _ hm)
        · have hQF : isOnnxQuantDataType t.dataType = false := Bool.eq_false_iff.mpr hQ
          simp [hQF] at h

theorem extractOnnxAllInitSpecsWithQuantAux_nodup
    {ts : List OnnxTensor} {seen : List String}
    {fp16s : List OnnxInitSpec} {i64s : OnnxInt64InitMap} {qs : OnnxQuantInitMap}
    (h : extractOnnxAllInitSpecsWithQuantAux ts seen = .ok (fp16s, i64s, qs)) :
    (fp16s.map (·.name)).Nodup := by
  induction ts generalizing seen fp16s i64s qs with
  | nil => unfold extractOnnxAllInitSpecsWithQuantAux at h; cases h; exact List.nodup_nil
  | cons t rest ih =>
    unfold extractOnnxAllInitSpecsWithQuantAux at h
    by_cases h16 : (t.dataType == onnxFloat16) = true
    · simp only [h16, ↓reduceIte] at h
      obtain ⟨spec, _, h1⟩ := except_bind_ok h
      obtain ⟨_, h2⟩ := except_ite_throw_ok h1
      obtain ⟨⟨fp16Tail, i64Tail, qTail⟩, hTail, hPure⟩ := except_bind_ok h2
      cases hPure
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hTail⟩
      intro hIn
      rw [List.mem_map] at hIn
      rcases hIn with ⟨s, hsMem, hsEq⟩
      exact extractOnnxAllInitSpecsWithQuantAux_not_in_seen hTail s hsMem
        (by rw [hsEq]; exact List.mem_cons_self)
    · have h16F : (t.dataType == onnxFloat16) = false := Bool.eq_false_iff.mpr h16
      simp only [h16F, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h64 : (t.dataType == onnxInt64) = true
      · simp only [h64, ↓reduceIte] at h
        obtain ⟨spec, _, h1⟩ := except_bind_ok h
        obtain ⟨_, h2⟩ := except_ite_throw_ok h1
        obtain ⟨⟨fp16Tail, i64Tail, qTail⟩, hTail, hPure⟩ := except_bind_ok h2
        cases hPure
        exact ih hTail
      · have h64F : (t.dataType == onnxInt64) = false := Bool.eq_false_iff.mpr h64
        simp only [h64F, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hQ : isOnnxQuantDataType t.dataType = true
        · simp only [hQ, ↓reduceIte] at h
          obtain ⟨spec, _, h1⟩ := except_bind_ok h
          obtain ⟨_, h2⟩ := except_ite_throw_ok h1
          obtain ⟨⟨fp16Tail, i64Tail, qTail⟩, hTail, hPure⟩ := except_bind_ok h2
          cases hPure
          exact ih hTail
        · have hQF : isOnnxQuantDataType t.dataType = false := Bool.eq_false_iff.mpr hQ
          simp [hQF] at h

theorem extractOnnxAllInitSpecsWithQuant_nodup
    {g : OnnxGraph} {fp16s : Array OnnxInitSpec} {i64s : OnnxInt64InitMap} {qs : OnnxQuantInitMap}
    (h : extractOnnxAllInitSpecsWithQuant g = .ok (fp16s, i64s, qs)) :
    (fp16s.toList.map (·.name)).Nodup := by
  unfold extractOnnxAllInitSpecsWithQuant at h
  obtain ⟨⟨fp16List, i64Map, qMap⟩, hAux, hPure⟩ := except_bind_ok h
  cases hPure
  simpa using extractOnnxAllInitSpecsWithQuantAux_nodup hAux

private theorem parseOnnxInitSpec_dataType {t : OnnxTensor} {spec : OnnxInitSpec}
    (h : parseOnnxInitSpec t = .ok spec) :
    (t.dataType == onnxFloat16) = true := by
  unfold parseOnnxInitSpec at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨_, h2⟩ := except_ite_throw_ok h1
  obtain ⟨hDtNe, _⟩ := except_ite_throw_ok h2
  simpa [bne_eq_false_iff_eq] using hDtNe

private theorem extractOnnxInitSpecsAux_imp_all
    {ts : List OnnxTensor} {seen : List String} {specs : List OnnxInitSpec}
    (h : extractOnnxInitSpecsAux ts seen = .ok specs) :
    extractOnnxAllInitSpecsAux ts seen = .ok (specs, []) := by
  induction ts generalizing seen specs with
  | nil => unfold extractOnnxInitSpecsAux at h; cases h; rfl
  | cons t rest ih =>
    unfold extractOnnxInitSpecsAux at h
    obtain ⟨spec, hSp, h1⟩ := except_bind_ok h
    obtain ⟨hNs, h2⟩ := except_ite_throw_ok h1
    obtain ⟨tail, hT, hP⟩ := except_bind_ok h2
    cases hP
    unfold extractOnnxAllInitSpecsAux
    simp only [parseOnnxInitSpec_dataType hSp, ↓reduceIte, bind, Except.bind, hSp, hNs,
      Bool.false_eq_true, ih hT, pure, Except.pure]

theorem extractOnnxAllInitSpecsAux_imp_withQuant
    {ts : List OnnxTensor} {seen : List String}
    {fp16s : List OnnxInitSpec} {i64s : OnnxInt64InitMap}
    (hOld : extractOnnxAllInitSpecsAux ts seen = .ok (fp16s, i64s)) :
    extractOnnxAllInitSpecsWithQuantAux ts seen = .ok (fp16s, i64s, []) := by
  induction ts generalizing seen fp16s i64s with
  | nil =>
    unfold extractOnnxAllInitSpecsAux at hOld
    cases hOld; rfl
  | cons t rest ih =>
    unfold extractOnnxAllInitSpecsAux at hOld
    unfold extractOnnxAllInitSpecsWithQuantAux
    by_cases h16 : (t.dataType == onnxFloat16) = true
    · simp only [h16, ↓reduceIte] at hOld ⊢
      obtain ⟨spec, hSpec, h1⟩ := except_bind_ok hOld
      obtain ⟨hNotSeen, h2⟩ := except_ite_throw_ok h1
      obtain ⟨⟨f1, i1⟩, hT1, hP1⟩ := except_bind_ok h2
      cases hP1
      simp only [bind, Except.bind, hSpec, hNotSeen, Bool.false_eq_true, ↓reduceIte,
        ih hT1, pure, Except.pure]
    · have h16F : (t.dataType == onnxFloat16) = false := Bool.eq_false_iff.mpr h16
      simp only [h16F, Bool.false_eq_true, ↓reduceIte] at hOld ⊢
      by_cases h64 : (t.dataType == onnxInt64) = true
      · simp only [h64, ↓reduceIte] at hOld ⊢
        obtain ⟨spec, hSpec, h1⟩ := except_bind_ok hOld
        obtain ⟨hNotSeen, h2⟩ := except_ite_throw_ok h1
        obtain ⟨⟨f1, i1⟩, hT1, hP1⟩ := except_bind_ok h2
        cases hP1
        simp only [bind, Except.bind, hSpec, hNotSeen, Bool.false_eq_true, ↓reduceIte,
          ih hT1, pure, Except.pure]
      · have h64F : (t.dataType == onnxInt64) = false := Bool.eq_false_iff.mpr h64
        simp [h64F] at hOld

theorem checkOutputsDisjointFromInt64_nil (outs : List String) :
    checkOutputsDisjointFromInt64 [] outs = .ok () := by
  induction outs with
  | nil => rfl
  | cons _ rest ih => simpa [checkOutputsDisjointFromInt64, onnxInt64EnvLookup] using ih

theorem checkOutputsDisjointFromQuant_nil (outs : List String) :
    checkOutputsDisjointFromQuant [] outs = .ok () := by
  induction outs with
  | nil => rfl
  | cons _ rest ih => simpa [checkOutputsDisjointFromQuant, onnxQuantInitLookup] using ih

theorem checkOutputsDisjointFromDeq_nil (outs : List String) :
    checkOutputsDisjointFromDeq [] outs = .ok () := by
  induction outs with
  | nil => rfl
  | cons _ rest ih => simpa [checkOutputsDisjointFromDeq, onnxDeqWeightLookup] using ih

theorem evalOnnxNodes_eq_withContext_nil (opset : Int)
    {env env1 : OnnxValEnv} {nodes : List OnnxNode}
    (h : evalOnnxNodes env nodes = .ok env1) :
    evalOnnxNodesWithContext opset [] env nodes = .ok env1 := by
  induction nodes generalizing env with
  | nil =>
    unfold evalOnnxNodes at h; cases h; rfl
  | cons nd rest ih =>
    unfold evalOnnxNodes at h
    obtain ⟨envMid, hNd, hRest⟩ := except_bind_ok h
    have hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false := by
      unfold evalOnnxNode at hNd
      exact (except_ite_throw_ok hNd).1
    have hNotRsh : nd.opType ≠ "Reshape" := by
      intro hEq; unfold evalOnnxNode at hNd; simp [hDom, hEq] at hNd
    have hNotSl : nd.opType ≠ "Slice" := by
      intro hEq; unfold evalOnnxNode at hNd; simp [hDom, hEq] at hNd
    have hCtxNd : evalOnnxNodeWithContext opset [] env nd = .ok envMid := by
      unfold evalOnnxNodeWithContext
      simp only [hDom, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
        checkOutputsDisjointFromInt64_nil]
      exact hNd
    unfold evalOnnxNodesWithContext
    simp only [bind, Except.bind, hCtxNd]
    exact ih hRest

theorem evalOnnxNodeWithContext_imp_extended {opset : Int} {int64Inits : OnnxInt64InitMap}
    {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxNodeWithContext opset int64Inits env nd = .ok env') :
    evalOnnxNodeExtended opset int64Inits env nd = .ok env' := by
  have hUnf := h
  unfold evalOnnxNodeWithContext at hUnf
  obtain ⟨hDom, h1⟩ := except_ite_throw_ok hUnf
  obtain ⟨⟨⟩, hDisj, h2⟩ := except_bind_ok h1
  unfold evalOnnxNodeExtended
  simp only [hDom, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisj]
  split <;> first
    | exact h
    | (rename_i hOp; exfalso; rw [hOp] at h2; unfold evalOnnxNode at h2; simp [hDom, hOp] at h2)

theorem evalOnnxNodesWithContext_imp_extended {opset : Int} {int64Inits : OnnxInt64InitMap}
    {env env' : OnnxValEnv} {nodes : List OnnxNode}
    (h : evalOnnxNodesWithContext opset int64Inits env nodes = .ok env') :
    evalOnnxNodesExtended opset int64Inits env nodes = .ok env' := by
  induction nodes generalizing env with
  | nil =>
    unfold evalOnnxNodesWithContext at h; cases h; rfl
  | cons nd rest ih =>
    unfold evalOnnxNodesWithContext at h
    obtain ⟨envMid, hNd, hRest⟩ := except_bind_ok h
    unfold evalOnnxNodesExtended
    simp only [bind, Except.bind, evalOnnxNodeWithContext_imp_extended hNd]
    exact ih hRest

theorem evalOnnxNodeExtended_imp_quant_nil {opset : Int} {fp16Inits : List OnnxInitSpec}
    {int64Inits : OnnxInt64InitMap} {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxNodeExtended opset int64Inits env nd = .ok env') :
    evalOnnxNodeQuant opset fp16Inits int64Inits [] env [] nd = .ok (env', []) := by
  have hUnf := h
  unfold evalOnnxNodeExtended at hUnf
  obtain ⟨hDom, h1⟩ := except_ite_throw_ok hUnf
  obtain ⟨⟨⟩, hDisj, h2⟩ := except_bind_ok h1
  unfold evalOnnxNodeQuant
  simp only [hDom, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisj,
    checkOutputsDisjointFromQuant_nil, checkOutputsDisjointFromDeq_nil]
  split
  · rename_i hOp; exfalso
    rw [hOp] at h2
    unfold evalOnnxNodeWithContext at h2
    simp only [hDom, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisj, hOp] at h2
    unfold evalOnnxNode at h2
    simp [hDom, hOp] at h2
  · simp only [onnxDeqWeightLookup, Option.isSome_none, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, h, pure, Except.pure]
  · simp only [onnxDeqWeightLookup, Option.isSome_none, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, h, pure, Except.pure]
  · simp only [h, pure, Except.pure]

theorem evalOnnxNodesExtended_imp_quant_nil {opset : Int} {fp16Inits : List OnnxInitSpec}
    {int64Inits : OnnxInt64InitMap} {env env' : OnnxValEnv} {nodes : List OnnxNode}
    (h : evalOnnxNodesExtended opset int64Inits env nodes = .ok env') :
    evalOnnxNodesQuant opset fp16Inits int64Inits [] env [] nodes = .ok (env', []) := by
  induction nodes generalizing env with
  | nil =>
    unfold evalOnnxNodesExtended at h; cases h; rfl
  | cons nd rest ih =>
    unfold evalOnnxNodesExtended at h
    obtain ⟨envMid, hNd, hRest⟩ := except_bind_ok h
    unfold evalOnnxNodesQuant
    simp only [bind, Except.bind, evalOnnxNodeExtended_imp_quant_nil (fp16Inits := fp16Inits) hNd]
    exact ih hRest

theorem evalOnnxNodeQuant_imp_quantPal {opset : Int} {fp16Inits : List OnnxInitSpec}
    {int64Inits : OnnxInt64InitMap} {quantInits : OnnxQuantInitMap}
    {env env' : OnnxValEnv} {deqEnv deqEnv' : OnnxDeqWeightMap} {nd : OnnxNode}
    (h : evalOnnxNodeQuant opset fp16Inits int64Inits quantInits env deqEnv nd = .ok (env', deqEnv')) :
    evalOnnxNodeQuantPal opset fp16Inits int64Inits quantInits env deqEnv nd =
      .ok (env', int64Inits, deqEnv') := by
  have hUnf := h
  unfold evalOnnxNodeQuant at hUnf
  obtain ⟨hDom, h1⟩ := except_ite_throw_ok hUnf
  obtain ⟨⟨⟩, hDisjI64, h2⟩ := except_bind_ok h1
  obtain ⟨⟨⟩, hDisjQ, h3⟩ := except_bind_ok h2
  obtain ⟨⟨⟩, hDisjD, h4⟩ := except_bind_ok h3
  unfold evalOnnxNodeQuantPal
  simp only [hDom, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD]
  split <;> first
    | (simp only [h, pure, Except.pure]; done)
    | (rename_i hOp; exfalso
       rw [hOp] at h4
       unfold evalOnnxNodeExtended at h4
       simp only [hDom, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hOp] at h4
       unfold evalOnnxNodeWithContext at h4
       simp only [hDom, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hOp] at h4
       unfold evalOnnxNode at h4
       simp [hDom, hOp] at h4)

theorem evalOnnxNodesQuant_imp_quantPal {opset : Int} {fp16Inits : List OnnxInitSpec}
    {int64Inits : OnnxInt64InitMap} {quantInits : OnnxQuantInitMap}
    {env env' : OnnxValEnv} {deqEnv deqEnv' : OnnxDeqWeightMap} {nodes : List OnnxNode}
    (h : evalOnnxNodesQuant opset fp16Inits int64Inits quantInits env deqEnv nodes = .ok (env', deqEnv')) :
    evalOnnxNodesQuantPal opset fp16Inits int64Inits quantInits env deqEnv nodes =
      .ok (env', int64Inits, deqEnv') := by
  induction nodes generalizing env deqEnv with
  | nil =>
    unfold evalOnnxNodesQuant at h; cases h; rfl
  | cons nd rest ih =>
    unfold evalOnnxNodesQuant at h
    obtain ⟨⟨envMid, deqMid⟩, hNd, hRest⟩ := except_bind_ok h
    unfold evalOnnxNodesQuantPal
    simp only [bind, Except.bind, evalOnnxNodeQuant_imp_quantPal hNd]
    exact ih hRest

theorem evalOnnxNodeQuantPal_imp_llm {opset : Int} {fp16Inits : List OnnxInitSpec}
    {int64Inits int64Inits' : OnnxInt64InitMap} {quantInits : OnnxQuantInitMap}
    {env env' : OnnxValEnv} {deqEnv deqEnv' : OnnxDeqWeightMap} {nd : OnnxNode}
    (h : evalOnnxNodeQuantPal opset fp16Inits int64Inits quantInits env deqEnv nd =
      .ok (env', int64Inits', deqEnv')) :
    evalOnnxNodeLlm opset fp16Inits int64Inits quantInits env deqEnv nd =
      .ok (env', int64Inits', deqEnv') := by
  have hUnf := h
  unfold evalOnnxNodeQuantPal at hUnf
  obtain ⟨hDom, h1⟩ := except_ite_throw_ok hUnf
  obtain ⟨⟨⟩, hDisjI64, h2⟩ := except_bind_ok h1
  obtain ⟨⟨⟩, hDisjQ, h3⟩ := except_bind_ok h2
  obtain ⟨⟨⟩, hDisjD, h4⟩ := except_bind_ok h3
  unfold evalOnnxNodeLlm
  simp only [hDom, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD]
  split <;> first
    | exact h
    | (rename_i hOp; exfalso
       rw [hOp] at h4
       obtain ⟨_, hQ, _⟩ := except_bind_ok h4
       unfold evalOnnxNodeQuant at hQ
       simp only [hDom, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD, hOp] at hQ
       obtain ⟨_, hExt, _⟩ := except_bind_ok hQ
       unfold evalOnnxNodeExtended at hExt
       simp only [hDom, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hOp] at hExt
       unfold evalOnnxNodeWithContext at hExt
       simp only [hDom, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hOp] at hExt
       unfold evalOnnxNode at hExt
       simp [hDom, hOp] at hExt)

theorem evalOnnxNodesQuantPal_imp_llm {opset : Int} {fp16Inits : List OnnxInitSpec}
    {int64Inits int64Inits' : OnnxInt64InitMap} {quantInits : OnnxQuantInitMap}
    {env env' : OnnxValEnv} {deqEnv deqEnv' : OnnxDeqWeightMap} {nodes : List OnnxNode}
    (h : evalOnnxNodesQuantPal opset fp16Inits int64Inits quantInits env deqEnv nodes =
      .ok (env', int64Inits', deqEnv')) :
    evalOnnxNodesLlm opset fp16Inits int64Inits quantInits env deqEnv nodes =
      .ok (env', int64Inits', deqEnv') := by
  induction nodes generalizing int64Inits env deqEnv with
  | nil =>
    unfold evalOnnxNodesQuantPal at h; cases h; rfl
  | cons nd rest ih =>
    unfold evalOnnxNodesQuantPal at h
    obtain ⟨⟨envMid, i64Mid, deqMid⟩, hNd, hRest⟩ := except_bind_ok h
    unfold evalOnnxNodesLlm
    simp only [bind, Except.bind, evalOnnxNodeQuantPal_imp_llm hNd]
    exact ih hRest

theorem evalOnnxNodeLlm_imp_audio {opset : Int} {fp16Inits : List OnnxInitSpec}
    {int64Inits int64Inits' : OnnxInt64InitMap} {quantInits : OnnxQuantInitMap}
    {env env' : OnnxValEnv} {deqEnv deqEnv' : OnnxDeqWeightMap} {nd : OnnxNode}
    (h : evalOnnxNodeLlm opset fp16Inits int64Inits quantInits env deqEnv nd =
      .ok (env', int64Inits', deqEnv')) :
    evalOnnxNodeAudio opset fp16Inits int64Inits quantInits env deqEnv nd =
      .ok (env', int64Inits', deqEnv') := by
  have hUnf := h
  unfold evalOnnxNodeLlm at hUnf
  obtain ⟨hDom, h1⟩ := except_ite_throw_ok hUnf
  obtain ⟨⟨⟩, hDisjI64, h2⟩ := except_bind_ok h1
  obtain ⟨⟨⟩, hDisjQ, h3⟩ := except_bind_ok h2
  obtain ⟨⟨⟩, hDisjD, h4⟩ := except_bind_ok h3
  unfold evalOnnxNodeAudio
  simp only [hDom, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD]
  split
  · rename_i hOp
    by_cases hIn1 : nd.inputs.size >= 1
    · simp only [hIn1, ↓reduceIte]
      cases hX : onnxQuantInitLookup quantInits nd.inputs[0]! with
      | none => exact h
      | some xSpec =>
        dsimp only
        by_cases hLen3 : (xSpec.shape.length == 3) = true
        · exfalso
          rw [hOp] at h4
          unfold evalOnnxNodeQuantPal at h4
          simp only [hDom, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD, hOp] at h4
          obtain ⟨_, hQ, _⟩ := except_bind_ok h4
          unfold evalOnnxNodeQuant at hQ
          simp only [hDom, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD, hOp] at hQ
          obtain ⟨_, hDeq, _⟩ := except_bind_ok hQ
          unfold evalOnnxDequantizeLinear at hDeq
          obtain ⟨_, hDeq⟩ := except_ite_prop_throw_ok hDeq
          obtain ⟨_, hDeq⟩ := except_ite_throw_ok hDeq
          obtain ⟨_, _, hDeq⟩ := except_bind_ok hDeq
          obtain ⟨_, hDeq⟩ := except_ite_throw_ok hDeq
          obtain ⟨_, hDeq⟩ := except_ite_throw_ok hDeq
          simp only [hX] at hDeq
          obtain ⟨_, hDeq⟩ := except_ite_throw_ok hDeq
          cases hXSh : xSpec.shape with
          | nil => rw [hXSh] at hLen3; cases hLen3
          | cons a r1 =>
            cases r1 with
            | nil => rw [hXSh] at hLen3; cases hLen3
            | cons b r2 =>
              cases r2 with
              | nil => rw [hXSh] at hLen3; cases hLen3
              | cons c r3 =>
                cases r3 with
                | nil =>
                  simp [hXSh, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hDeq
                | cons d r4 => rw [hXSh] at hLen3; cases hLen3
        · have hLen3F : (xSpec.shape.length == 3) = false := Bool.eq_false_iff.mpr hLen3
          simp only [hLen3F, Bool.false_eq_true, ↓reduceIte]; exact h
    · simp only [hIn1, ↓reduceIte]; exact h
  · rename_i hOp
    by_cases hIn2 : nd.inputs.size >= 2
    · simp only [hIn2, ↓reduceIte]
      cases hIdx : onnxInt64EnvLookup int64Inits nd.inputs[1]! with
      | none => exact h
      | some idxSpec =>
        dsimp only
        by_cases hLen3 : (idxSpec.shape.length == 3) = true
        · exfalso
          have hISh3 : ∃ a b c, idxSpec.shape = [a, b, c] := by
            rcases hE : idxSpec.shape with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp [hE] at hLen3
            exact ⟨a, b, c, rfl⟩
          rcases hISh3 with ⟨a, b, c, hISh⟩
          rw [hOp] at h4
          unfold evalOnnxNodeQuantPal at h4
          simp only [hDom, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD, hOp] at h4
          obtain ⟨_, hG, _⟩ := except_bind_ok h4
          unfold evalOnnxGatherPal at hG
          obtain ⟨_, hG⟩ := except_ite_throw_ok hG
          obtain ⟨_, _, hG⟩ := except_bind_ok hG
          obtain ⟨_, hG⟩ := except_ite_throw_ok hG
          obtain ⟨_, hG⟩ := except_ite_throw_ok hG
          cases hD : onnxFp16InitLookup fp16Inits nd.inputs[0]! with
          | none => simp [hD] at hG
          | some dataSpec =>
            simp only [hD] at hG
            cases hDSh : dataSpec.shape with
            | nil => simp [hDSh, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hG
            | cons n ds =>
              cases ds with
              | cons _ _ => simp [hDSh, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hG
              | nil =>
                simp only [hDSh] at hG
                cases hPB : palBitsOfCodebookLen? n with
                | none => simp [hPB, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hG
                | some b =>
                  simp only [hPB] at hG
                  obtain ⟨⟨numE, wb⟩, hP, hG⟩ := except_bind_ok hG
                  obtain ⟨_, hG⟩ := except_ite_throw_ok hG
                  obtain ⟨_, hG⟩ := except_ite_throw_ok hG
                  simp [hIdx, hISh, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hG
        · have hLen3F : (idxSpec.shape.length == 3) = false := Bool.eq_false_iff.mpr hLen3
          simp only [hLen3F, Bool.false_eq_true, ↓reduceIte]; exact h
    · simp only [hIn2, ↓reduceIte]; exact h
  · rename_i hOp
    by_cases hIn1 : nd.inputs.size >= 1
    · simp only [hIn1, ↓reduceIte]
      cases hX : onnxValEnvLookup env nd.inputs[0]! with
      | none => exact h
      | some x =>
        dsimp only
        by_cases hLen3 : (x.shape.length == 3) = true
        · exfalso
          have hX3 : ∃ p1 p2 p3, x.shape = [p1, p2, p3] := by
            rcases hE : x.shape with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | _⟩⟩⟩ <;> simp [hE] at hLen3
            exact ⟨p1, p2, p3, rfl⟩
          rcases hX3 with ⟨p1, p2, p3, hXSh⟩
          rw [hOp] at h4
          unfold evalOnnxNodeQuantPal at h4
          simp only [hDom, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD, hOp] at h4
          obtain ⟨_, hQ, _⟩ := except_bind_ok h4
          unfold evalOnnxNodeQuant at hQ
          simp only [hDom, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD, hOp] at hQ
          by_cases hDeqW : (nd.inputs.size >= 2 && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome) = true
          · simp only [hDeqW, ↓reduceIte] at hQ
            obtain ⟨_, hCQ, _⟩ := except_bind_ok hQ
            unfold evalOnnxConvQuant at hCQ
            obtain ⟨_, hCQ⟩ := except_ite_throw_ok hCQ
            obtain ⟨_, hCQ⟩ := except_ite_throw_ok hCQ
            obtain ⟨_, hCQ⟩ := except_ite_throw_ok hCQ
            simp only [hX] at hCQ
            cases hW : onnxDeqWeightLookup deqEnv nd.inputs[1]! with
            | none => simp [hW] at hCQ
            | some wEntry =>
              simp only [hW] at hCQ
              cases hWSh : wEntry.shape with
              | nil => simp [hWSh] at hCQ
              | cons a r1 =>
                cases r1 with
                | nil => simp [hWSh] at hCQ
                | cons b r2 =>
                  cases r2 with
                  | nil => simp [hWSh] at hCQ
                  | cons c r3 =>
                    cases r3 with
                    | nil => simp [hWSh] at hCQ
                    | cons d r4 =>
                      cases r4 with
                      | cons _ _ => simp [hWSh] at hCQ
                      | nil =>
                        simp only [hWSh] at hCQ
                        obtain ⟨_, hCQ⟩ := except_ite_throw_ok hCQ
                        rw [hXSh] at hCQ
                        cases hParse : parseOnnxConvAttrs nd.attributes.toList with
                        | error _ =>
                          split at hCQ <;> (try split at hCQ) <;> (try split at hCQ) <;>
                            simp [hParse, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hCQ
                        | ok attrs =>
                          split at hCQ <;> (try split at hCQ) <;> (try split at hCQ) <;>
                            simp [hParse, resolveOnnxConv, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hCQ
          · have hDeqWF : (nd.inputs.size >= 2 && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome) = false :=
              Bool.eq_false_iff.mpr hDeqW
            simp only [hDeqWF, Bool.false_eq_true, ↓reduceIte] at hQ
            obtain ⟨_, hExt, _⟩ := except_bind_ok hQ
            unfold evalOnnxNodeExtended at hExt
            simp only [hDom, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hOp] at hExt
            unfold evalOnnxNodeWithContext at hExt
            simp only [hDom, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hOp] at hExt
            unfold evalOnnxNode at hExt
            simp only [hDom, Bool.false_eq_true, ↓reduceIte, hOp] at hExt
            obtain ⟨_, hExt⟩ := except_ite_throw_ok hExt
            obtain ⟨_, hExt⟩ := except_ite_throw_ok hExt
            obtain ⟨_, hExt⟩ := except_ite_throw_ok hExt
            simp only [hX] at hExt
            cases hW : onnxValEnvLookup env nd.inputs[1]! with
            | none => simp [hW] at hExt
            | some w =>
              simp only [hW] at hExt
              rw [hXSh] at hExt
              cases hParse : parseOnnxConvAttrs nd.attributes.toList with
              | error _ =>
                split at hExt <;> (try split at hExt) <;>
                  simp [hParse, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hExt
              | ok attrs =>
                split at hExt <;> (try split at hExt) <;>
                  simp [hParse, resolveOnnxConv, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hExt
        · have hLen3F : (x.shape.length == 3) = false := Bool.eq_false_iff.mpr hLen3
          simp only [hLen3F, Bool.false_eq_true, ↓reduceIte]; exact h
    · simp only [hIn1, ↓reduceIte]; exact h
  all_goals first
    | exact h
    | (rename_i hOp; exfalso
       rw [hOp] at h4
       unfold evalOnnxNodeQuantPal at h4
       simp only [hDom, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD, hOp] at h4
       obtain ⟨_, hQ, _⟩ := except_bind_ok h4
       unfold evalOnnxNodeQuant at hQ
       simp only [hDom, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD, hOp] at hQ
       obtain ⟨_, hExt, _⟩ := except_bind_ok hQ
       unfold evalOnnxNodeExtended at hExt
       simp only [hDom, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hOp] at hExt
       unfold evalOnnxNodeWithContext at hExt
       simp only [hDom, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hOp] at hExt
       unfold evalOnnxNode at hExt
       simp [hDom, hOp] at hExt)

theorem evalOnnxNodesLlm_imp_audio {opset : Int} {fp16Inits : List OnnxInitSpec}
    {int64Inits int64Inits' : OnnxInt64InitMap} {quantInits : OnnxQuantInitMap}
    {env env' : OnnxValEnv} {deqEnv deqEnv' : OnnxDeqWeightMap} {nodes : List OnnxNode}
    (h : evalOnnxNodesLlm opset fp16Inits int64Inits quantInits env deqEnv nodes =
      .ok (env', int64Inits', deqEnv')) :
    evalOnnxNodesAudio opset fp16Inits int64Inits quantInits env deqEnv nodes =
      .ok (env', int64Inits', deqEnv') := by
  induction nodes generalizing int64Inits env deqEnv with
  | nil =>
    unfold evalOnnxNodesLlm at h; cases h; rfl
  | cons nd rest ih =>
    unfold evalOnnxNodesLlm at h
    obtain ⟨⟨envMid, i64Mid, deqMid⟩, hNd, hRest⟩ := except_bind_ok h
    unfold evalOnnxNodesAudio
    simp only [bind, Except.bind, evalOnnxNodeLlm_imp_audio hNd]
    exact ih hRest

theorem evalOnnxGraph_imp_withOpset {opset : Int} {g : OnnxGraph}
    {inputs outs : Array (Machine.Surface UInt16)}
    (h : evalOnnxGraph g inputs = .ok outs) :
    evalOnnxGraphWithOpset opset g inputs = .ok outs := by
  unfold evalOnnxGraph at h
  obtain ⟨initSpecs, hInit, h⟩ := except_bind_ok h
  unfold extractOnnxInitSpecs at hInit
  obtain ⟨s1, hs1, hp1⟩ := except_bind_ok hInit
  cases hp1
  have hInitAll : extractOnnxAllInitSpecs g = .ok (s1.toArray, []) := by
    unfold extractOnnxAllInitSpecs
    simp only [bind, Except.bind, extractOnnxInitSpecsAux_imp_all hs1, pure, Except.pure]
  obtain ⟨inSpecs, hIn, h⟩ := except_bind_ok h
  obtain ⟨hNotEmpty, h⟩ := except_ite_throw_ok h
  obtain ⟨envIn, hBuild, h⟩ := except_bind_ok h
  obtain ⟨envFinal, hNodes, h⟩ := except_bind_ok h
  unfold evalOnnxGraphWithOpset
  simp only [bind, Except.bind, hInitAll, hIn, hNotEmpty, Bool.false_eq_true, ↓reduceIte,
    hBuild, evalOnnxNodes_eq_withContext_nil opset hNodes]
  exact h

theorem evalOnnxGraphWithOpset_imp_extended {opset : Int} {g : OnnxGraph}
    {inputs outs : Array (Machine.Surface UInt16)}
    (h : evalOnnxGraphWithOpset opset g inputs = .ok outs) :
    evalOnnxGraphExtended opset g inputs = .ok outs := by
  unfold evalOnnxGraphWithOpset at h
  obtain ⟨⟨fp16Inits, i64Inits⟩, hInit, h⟩ := except_bind_ok h
  obtain ⟨inSpecs, hIn, h⟩ := except_bind_ok h
  obtain ⟨hNotEmpty, h⟩ := except_ite_throw_ok h
  obtain ⟨envIn, hBuild, h⟩ := except_bind_ok h
  obtain ⟨envFinal, hNodes, h⟩ := except_bind_ok h
  unfold evalOnnxGraphExtended
  simp only [bind, Except.bind, hInit, hIn, hNotEmpty, Bool.false_eq_true, ↓reduceIte,
    hBuild, evalOnnxNodesWithContext_imp_extended hNodes]
  exact h

theorem evalOnnxGraphExtended_imp_quant {opset : Int} {g : OnnxGraph}
    {inputs outs : Array (Machine.Surface UInt16)}
    (h : evalOnnxGraphExtended opset g inputs = .ok outs) :
    evalOnnxGraphQuant opset g inputs = .ok outs := by
  unfold evalOnnxGraphExtended at h
  obtain ⟨⟨fp16Inits, i64Inits⟩, hInit, h⟩ := except_bind_ok h
  unfold extractOnnxAllInitSpecs at hInit
  obtain ⟨⟨f1, i1⟩, hs1, hp1⟩ := except_bind_ok hInit
  cases hp1
  have hInitQ : extractOnnxAllInitSpecsWithQuant g = .ok (f1.toArray, i64Inits, []) := by
    unfold extractOnnxAllInitSpecsWithQuant
    simp only [bind, Except.bind, extractOnnxAllInitSpecsAux_imp_withQuant hs1, pure, Except.pure]
  obtain ⟨inSpecs, hIn, h⟩ := except_bind_ok h
  obtain ⟨hNotEmpty, h⟩ := except_ite_throw_ok h
  obtain ⟨envIn, hBuild, h⟩ := except_bind_ok h
  obtain ⟨envFinal, hNodes, h⟩ := except_bind_ok h
  unfold evalOnnxGraphQuant
  simp only [bind, Except.bind, hInitQ, hIn, hNotEmpty, Bool.false_eq_true, ↓reduceIte,
    hBuild, evalOnnxNodesExtended_imp_quant_nil (fp16Inits := f1.toArray.toList) hNodes]
  exact h

theorem evalOnnxGraphQuant_imp_quantPal {opset : Int} {g : OnnxGraph}
    {inputs outs : Array (Machine.Surface UInt16)}
    (h : evalOnnxGraphQuant opset g inputs = .ok outs) :
    evalOnnxGraphQuantPal opset g inputs = .ok outs := by
  unfold evalOnnxGraphQuant at h
  obtain ⟨⟨fp16Inits, i64Inits, qInits⟩, hInit, h⟩ := except_bind_ok h
  obtain ⟨inSpecs, hIn, h⟩ := except_bind_ok h
  obtain ⟨hNotEmpty, h⟩ := except_ite_throw_ok h
  obtain ⟨envIn, hBuild, h⟩ := except_bind_ok h
  obtain ⟨⟨envFinal, deqFinal⟩, hNodes, h⟩ := except_bind_ok h
  unfold evalOnnxGraphQuantPal
  simp only [bind, Except.bind, hInit, hIn, hNotEmpty, Bool.false_eq_true, ↓reduceIte,
    hBuild, evalOnnxNodesQuant_imp_quantPal hNodes]
  exact h

theorem evalOnnxGraphQuantPal_imp_llm {opset : Int} {g : OnnxGraph}
    {inputs outs : Array (Machine.Surface UInt16)}
    (h : evalOnnxGraphQuantPal opset g inputs = .ok outs) :
    evalOnnxGraphLlm opset g inputs = .ok outs := by
  unfold evalOnnxGraphQuantPal at h
  unfold evalOnnxGraphLlm
  obtain ⟨⟨fp16Inits, i64Inits, qInits⟩, hInit, h⟩ := except_bind_ok h
  obtain ⟨inSpecs, hIn, h⟩ := except_bind_ok h
  obtain ⟨hNotEmpty, h⟩ := except_ite_throw_ok h
  obtain ⟨envIn, hBuild, h⟩ := except_bind_ok h
  obtain ⟨⟨envFinal, i64Final, deqFinal⟩, hNodes, h⟩ := except_bind_ok h
  simp only [bind, Except.bind, hInit, hIn, hNotEmpty, Bool.false_eq_true, ↓reduceIte, hBuild,
    evalOnnxNodesQuantPal_imp_llm hNodes]
  exact h

theorem evalOnnxGraphLlm_imp_audio {opset : Int} {g : OnnxGraph}
    {inputs outs : Array (Machine.Surface UInt16)}
    (h : evalOnnxGraphLlm opset g inputs = .ok outs) :
    evalOnnxGraphAudio opset g inputs = .ok outs := by
  unfold evalOnnxGraphLlm at h
  unfold evalOnnxGraphAudio
  obtain ⟨⟨fp16Inits, i64Inits, qInits⟩, hInit, h⟩ := except_bind_ok h
  obtain ⟨inSpecs, hIn, h⟩ := except_bind_ok h
  obtain ⟨hNotEmpty, h⟩ := except_ite_throw_ok h
  obtain ⟨envIn, hBuild, h⟩ := except_bind_ok h
  obtain ⟨⟨envFinal, i64Final, deqFinal⟩, hNodes, h⟩ := except_bind_ok h
  simp only [bind, Except.bind, hInit, hIn, hNotEmpty, Bool.false_eq_true, ↓reduceIte, hBuild,
    evalOnnxNodesLlm_imp_audio hNodes]
  exact h

theorem evalOnnxGraphLlm_ok_eq_audio {opset : Int} {g : OnnxGraph}
    {inputs outs1 outs2 : Array (Machine.Surface UInt16)}
    (h1 : evalOnnxGraphLlm opset g inputs = .ok outs1)
    (h2 : evalOnnxGraphAudio opset g inputs = .ok outs2) :
    outs1 = outs2 :=
  Except.ok.inj ((evalOnnxGraphLlm_imp_audio h1).symm.trans h2)

theorem evalOnnxGraphQuantPal_ok_eq_audio {opset : Int} {g : OnnxGraph}
    {inputs outs1 outs2 : Array (Machine.Surface UInt16)}
    (h1 : evalOnnxGraphQuantPal opset g inputs = .ok outs1)
    (h2 : evalOnnxGraphAudio opset g inputs = .ok outs2) :
    outs1 = outs2 :=
  evalOnnxGraphLlm_ok_eq_audio (evalOnnxGraphQuantPal_imp_llm h1) h2

theorem evalOnnxGraphQuant_ok_eq_audio {opset : Int} {g : OnnxGraph}
    {inputs outs1 outs2 : Array (Machine.Surface UInt16)}
    (h1 : evalOnnxGraphQuant opset g inputs = .ok outs1)
    (h2 : evalOnnxGraphAudio opset g inputs = .ok outs2) :
    outs1 = outs2 :=
  evalOnnxGraphQuantPal_ok_eq_audio (evalOnnxGraphQuant_imp_quantPal h1) h2

theorem evalOnnxGraphExtended_ok_eq_audio {opset : Int} {g : OnnxGraph}
    {inputs outs1 outs2 : Array (Machine.Surface UInt16)}
    (h1 : evalOnnxGraphExtended opset g inputs = .ok outs1)
    (h2 : evalOnnxGraphAudio opset g inputs = .ok outs2) :
    outs1 = outs2 :=
  evalOnnxGraphQuant_ok_eq_audio (evalOnnxGraphExtended_imp_quant h1) h2

theorem evalOnnxGraphWithOpset_ok_eq_audio {opset : Int} {g : OnnxGraph}
    {inputs outs1 outs2 : Array (Machine.Surface UInt16)}
    (h1 : evalOnnxGraphWithOpset opset g inputs = .ok outs1)
    (h2 : evalOnnxGraphAudio opset g inputs = .ok outs2) :
    outs1 = outs2 :=
  evalOnnxGraphExtended_ok_eq_audio (evalOnnxGraphWithOpset_imp_extended h1) h2

theorem evalOnnxGraph_ok_eq_audio {opset : Int} {g : OnnxGraph}
    {inputs outs1 outs2 : Array (Machine.Surface UInt16)}
    (h1 : evalOnnxGraph g inputs = .ok outs1)
    (h2 : evalOnnxGraphAudio opset g inputs = .ok outs2) :
    outs1 = outs2 :=
  evalOnnxGraphWithOpset_ok_eq_audio (evalOnnxGraph_imp_withOpset h1) h2

theorem evalOnnxBytes_of_audio {rawOnnx : ByteArray} {opts : CompileOnnxOpts}
    {inputs outs : Array (Machine.Surface UInt16)}
    {model : OnnxModel} {opset : Int}
    (hParse : parseOnnx rawOnnx = .ok model)
    (hOpset : extractDefaultOnnxOpset model.opsetImports.toList = .ok opset)
    (hEval : evalOnnxGraphAudio opset model.graph inputs = .ok outs) :
    evalOnnxBytes rawOnnx opts inputs = .ok outs := by
  unfold evalOnnxBytes
  simp only [bind, Except.bind, hParse, extractDefaultOnnxOpset_implies_check hOpset]
  cases hOld : evalOnnxGraph model.graph inputs with
  | ok outs1 =>
    exact congrArg Except.ok (evalOnnxGraph_ok_eq_audio hOld hEval)
  | error _ =>
    simp only [hOpset]
    cases hCtx : evalOnnxGraphWithOpset opset model.graph inputs with
    | ok outs2 =>
      exact congrArg Except.ok (evalOnnxGraphWithOpset_ok_eq_audio hCtx hEval)
    | error _ =>
      cases hExt : evalOnnxGraphExtended opset model.graph inputs with
      | ok outs3 =>
        exact congrArg Except.ok (evalOnnxGraphExtended_ok_eq_audio hExt hEval)
      | error _ =>
        cases hQ : evalOnnxGraphQuant opset model.graph inputs with
        | ok outs4 =>
          exact congrArg Except.ok (evalOnnxGraphQuant_ok_eq_audio hQ hEval)
        | error _ =>
          cases hPal : evalOnnxGraphQuantPal opset model.graph inputs with
          | ok outs5 =>
            exact congrArg Except.ok (evalOnnxGraphQuantPal_ok_eq_audio hPal hEval)
          | error _ =>
            cases hLlm : evalOnnxGraphLlm opset model.graph inputs with
            | ok outs6 =>
              exact congrArg Except.ok (evalOnnxGraphLlm_ok_eq_audio hLlm hEval)
            | error _ =>
              simp [hEval]

-- ============================================================================
-- Shared Step Composition Helpers
-- ============================================================================

theorem alignToLogical_self_of_logicalToDims {sh : List Nat} {d : TensorDims}
    (h : logicalToDims? sh = some d) :
    alignToLogical? sh sh = some d ∧ bcastCompatible d d d = true := by
  have hBcast : bcastCompatible d d d = true := by
    unfold bcastCompatible; simp
  refine ⟨?_, hBcast⟩
  unfold logicalToDims? at h
  split at h
  · split at h
    · rename_i hPos
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hPos
      unfold alignToLogical?
      simp [hPos.1.1, hPos.1.2, hPos.2]
    · cases h
  · split at h
    · rename_i hPos
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hPos
      unfold alignToLogical?
      simp [hPos.1.1, hPos.1.2, hPos.2]
    · cases h
  · split at h
    · rename_i hPos
      cases h
      unfold alignToLogical?
      simp [hPos]
    · cases h
  · cases h

theorem resolveOnnxPool_props {opName : String} {kind : PoolKind}
    {attrs : OnnxPoolAttrs} {c hin win : Nat} {rp : ResolvedOnnxPool}
    (h : resolveOnnxPool opName kind attrs [1, c, hin, win] = .ok rp) :
    0 < c ∧ 0 < hin ∧ 0 < win ∧
    ∃ (backend : PoolBackend) (gh gw : PoolAxisGeom),
      resolvePoolBackend {
        target := .h16, op := kind, dims := { c := c, h := hin, w := win },
        kh := rp.kh, kw := rp.kw, sh := rp.sh, sw := rp.sw,
        pad := rp.pad, excludePad := rp.excludePad
      } = .ok (backend, gh, gw) ∧
      rp.outShape = [1, c, gh.out, gw.out] ∧
      0 < gh.out ∧ 0 < gw.out ∧
      (logicalToDims? rp.outShape).isSome = true := by
  unfold resolveOnnxPool at h
  dsimp only at h
  obtain ⟨hPosF, h1⟩ := except_ite_throw_ok h
  have hPos : 0 < c ∧ 0 < hin ∧ 0 < win := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hPosF
    exact ⟨Nat.pos_of_ne_zero hPosF.1.1, Nat.pos_of_ne_zero hPosF.1.2, Nat.pos_of_ne_zero hPosF.2⟩
  cases hK : attrs.kernelShape? with
  | none => simp [hK] at h1
  | some kwPair =>
    rcases kwPair with ⟨kh, kw⟩
    simp only [hK] at h1
    obtain ⟨_, h2⟩ := except_ite_throw_ok h1
    obtain ⟨_, h3⟩ := except_ite_throw_ok h2
    have hInD : logicalToDims? [1, c, hin, win] = some { c := c, h := hin, w := win } := by
      simp [logicalToDims?, hPos.1, hPos.2.1, hPos.2.2]
    have hDone : ∀ (excl : Bool) (pad : PoolPad) (backend : PoolBackend) (gh gw : PoolAxisGeom) (outD : TensorDims),
        resolvePoolBackend {
          target := .h16, op := kind, dims := { c := c, h := hin, w := win },
          kh := kh, kw := kw,
          sh := (attrs.strides?.getD (1, 1)).1, sw := (attrs.strides?.getD (1, 1)).2,
          pad := pad, excludePad := excl
        } = .ok (backend, gh, gw) →
        ResolvedOnnxPool.mk kh kw
          (attrs.strides?.getD (1, 1)).1 (attrs.strides?.getD (1, 1)).2
          pad excl [1, c, gh.out, gw.out] = rp →
        logicalToDims? [1, c, gh.out, gw.out] = some outD →
        0 < c ∧ 0 < hin ∧ 0 < win ∧
        ∃ backend gh gw,
          resolvePoolBackend {
            target := .h16, op := kind, dims := { c := c, h := hin, w := win },
            kh := rp.kh, kw := rp.kw, sh := rp.sh, sw := rp.sw, pad := rp.pad, excludePad := rp.excludePad
          } = .ok (backend, gh, gw) ∧
          rp.outShape = [1, c, gh.out, gw.out] ∧
          0 < gh.out ∧ 0 < gw.out ∧
          (logicalToDims? rp.outShape).isSome = true := by
      intro excl pad backend gh gw outD hRes hRpEq hOutD
      rw [← hRpEq]
      have hOutPos : 0 < gh.out ∧ 0 < gw.out := by
        unfold logicalToDims? at hOutD
        by_cases hOk : (c > 0 && gh.out > 0 && gw.out > 0) = true
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
          exact ⟨hOk.1.2, hOk.2⟩
        · have hF : (c > 0 && gh.out > 0 && gw.out > 0) = false := Bool.eq_false_iff.mpr hOk
          simp [hF] at hOutD
      exact ⟨hPos.1, hPos.2.1, hPos.2.2, backend, gh, gw, hRes, rfl, hOutPos.1, hOutPos.2, by simp [hOutD]⟩
    split at h3
    · obtain ⟨pad, _, h4⟩ := except_bind_ok h3
      simp only [hInD] at h4
      obtain ⟨⟨backend, gh, gw⟩, hRes, h5⟩ := except_bind_ok h4
      cases hOutD : logicalToDims? [1, c, gh.out, gw.out] with
      | none => simp [hOutD] at h5
      | some outD => simp only [hOutD] at h5; exact hDone _ pad backend gh gw outD hRes (Except.ok.inj h5) hOutD
    · split at h3
      · cases h3
      · split at h3
        · obtain ⟨pad, _, h4⟩ := except_bind_ok h3
          simp only [hInD] at h4
          obtain ⟨⟨backend, gh, gw⟩, hRes, h5⟩ := except_bind_ok h4
          cases hOutD : logicalToDims? [1, c, gh.out, gw.out] with
          | none => simp [hOutD] at h5
          | some outD => simp only [hOutD] at h5; exact hDone _ pad backend gh gw outD hRes (Except.ok.inj h5) hOutD
        · split at h3
          · obtain ⟨pad, _, h4⟩ := except_bind_ok h3
            simp only [hInD] at h4
            obtain ⟨⟨backend, gh, gw⟩, hRes, h5⟩ := except_bind_ok h4
            cases hOutD : logicalToDims? [1, c, gh.out, gw.out] with
            | none => simp [hOutD] at h5
            | some outD => simp only [hOutD] at h5; exact hDone _ pad backend gh gw outD hRes (Except.ok.inj h5) hOutD
          · split at h3
            · obtain ⟨pad, _, h4⟩ := except_bind_ok h3
              simp only [hInD] at h4
              obtain ⟨⟨backend, gh, gw⟩, hRes, h5⟩ := except_bind_ok h4
              cases hOutD : logicalToDims? [1, c, gh.out, gw.out] with
              | none => simp [hOutD] at h5
              | some outD => simp only [hOutD] at h5; exact hDone _ pad backend gh gw outD hRes (Except.ok.inj h5) hOutD
            · cases h3

theorem evalCorePoolVal_exists
    (kind : PoolKind) (kh kw sh sw : Nat) (pad : PoolPad) (excl : Bool)
    (tv : TensorVal UInt16) (c hin win : Nat)
    (backend : PoolBackend) (gh gw : PoolAxisGeom)
    (hSh : tv.shape = [1, c, hin, win])
    (hPos : 0 < c ∧ 0 < hin ∧ 0 < win)
    (hOutPos : 0 < gh.out ∧ 0 < gw.out)
    (hRes : resolvePoolBackend {
        target := .h16, op := kind, dims := { c := c, h := hin, w := win },
        kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl
      } = .ok (backend, gh, gw))
    (hGuard : poolBackendGuardOk kind { c := c, h := hin, w := win } kh kw excl backend gh gw = true) :
    ∃ y : TensorVal UInt16,
      evalCorePoolVal kind kh kw sh sw pad excl tv
        { shape := #[1, c, gh.out, gw.out], dtype := .fp16 } = some [y] ∧
      y.shape = [1, c, gh.out, gw.out] ∧
      ∀ idx, isF16NaN (y.data idx) = false := by
  have hParseIn : parseDims4DList? tv.shape = some { c := c, h := hin, w := win } := by
    rw [hSh]; simp [parseDims4DList?, hPos.1, hPos.2.1, hPos.2.2]
  have hParseOut : parseDims4D? #[1, c, gh.out, gw.out] = some { c := c, h := gh.out, w := gw.out } := by
    simp [parseDims4D?, hPos.1, hOutPos.1, hOutPos.2]
  unfold evalCorePoolVal
  have hDtF : (DType.fp16 != DType.fp16) = false := rfl
  simp only [hDtF, Bool.false_eq_true, ↓reduceIte, hParseIn, hParseOut]
  simp only [hSh, ↓reduceDIte, hRes]
  have hDimsMatch : (c == c && gh.out == gh.out && gw.out == gw.out) = true := by simp
  simp only [hDimsMatch, ↓reduceIte]
  unfold poolBackendGuardOk at hGuard
  cases backend with
  | pePool =>
    dsimp only at hGuard ⊢
    simp only [hGuard, ↓reduceIte]
    refine ⟨_, rfl, rfl, fun idx => ?_⟩
    dsimp only [tensorToTensorVal]
    exact isF16NaN_evalPePoolPixel _ _ _ _ _ _ _ _ _ _ _ _ _
  | nePool =>
    cases kind <;> (
      dsimp only at hGuard ⊢
      simp only [hGuard, ↓reduceIte]
      refine ⟨_, rfl, rfl, fun idx => ?_⟩
      dsimp only [tensorToTensorVal]
      exact isF16NaN_evalNePoolPixel _ _ _ _ _ _ _ _ _ _ _ _ _)
  | peReduceGlobal =>
    dsimp only at hGuard ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hGuard
    have hCond : (decide (c ≤ 65535) && decide (hin ≤ 65535) && decide (win ≤ 65535) &&
        c == c && gh.out == 1 && gw.out == 1) = true := by
      simp [hGuard.1.1.1.1, hGuard.1.1.1.2, hGuard.1.1.2, hGuard.1.2, hGuard.2]
    simp only [hCond, ↓reduceIte]
    refine ⟨_, rfl, rfl, fun idx => ?_⟩
    dsimp only [tensorToTensorVal, peReduceEvalTensor]
    exact isF16NaN_evalPeReduceCell _ _ _ _ _

/-- Single-node simulation result for any standard/extended ONNX op (evaluated by
    `evalOnnxNodeExtended`, leaving `deqMp` / `deqEnv` unchanged). -/
abbrev LowerExtNodeResult (opset : Int) (int64Inits : OnnxInt64InitMap) (nd : OnnxNode)
    (nextVid nv1 : Nat) (mp mp1 : OnnxLowerMap) (coreNds : List (IRNode CoreOp))
    (envOnnx : OnnxValEnv) (envCore : Env CoreQuantScalar) : Prop :=
  ∃ (outName : String) (yOnnx : TensorVal UInt16) (envCore1 : Env CoreQuantScalar),
    nextVid ≤ nv1 ∧
    (∀ v, v < nextVid → envCore1 v = envCore v) ∧
    (onnxValEnvLookup envOnnx outName).isSome = false ∧
    evalOnnxNodeExtended opset int64Inits envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) ∧
    evalNodes onnxCoreQuantSem envCore coreNds = some envCore1 ∧
    LowerEnvRel nv1 mp1 ((outName, yOnnx) :: envOnnx) envCore1 ∧
    (AllNonNaN mp envOnnx →
      evalNodes coreFp16QuantSem envCore coreNds = some envCore1 ∧
      AllNonNaN mp1 ((outName, yOnnx) :: envOnnx))

/-- Single-node simulation result for LLM-layer ONNX ops (`Neg`, `RMSNormalization`, evaluated by
    `evalOnnxNodeLlm`, leaving `int64Inits` and `deqMp` / `deqEnv` unchanged). -/
abbrev LowerLlmNodeResult (opset : Int) (nd : OnnxNode)
    (nextVid nv1 : Nat) (mp mp1 : OnnxLowerMap) (coreNds : List (IRNode CoreOp))
    (envOnnx : OnnxValEnv) (envCore : Env CoreQuantScalar) : Prop :=
  ∃ (outName : String) (yOnnx : TensorVal UInt16) (envCore1 : Env CoreQuantScalar),
    nextVid ≤ nv1 ∧
    (∀ v, v < nextVid → envCore1 v = envCore v) ∧
    (onnxValEnvLookup envOnnx outName).isSome = false ∧
    (∀ (inits : List OnnxInitSpec) (int64Inits : OnnxInt64InitMap)
       (quantInits : OnnxQuantInitMap) (deqEnv : OnnxDeqWeightMap),
      checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok () →
      checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok () →
      checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok () →
      evalOnnxNodeLlm opset inits int64Inits quantInits envOnnx deqEnv nd =
        .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv)) ∧
    evalNodes onnxCoreQuantSem envCore coreNds = some envCore1 ∧
    LowerEnvRel nv1 mp1 ((outName, yOnnx) :: envOnnx) envCore1 ∧
    (AllNonNaN mp envOnnx →
      evalNodes coreFp16QuantSem envCore coreNds = some envCore1 ∧
      AllNonNaN mp1 ((outName, yOnnx) :: envOnnx))

/-- Single-node simulation result for Audio-layer ONNX ops (1D `Conv`, quantized 1D `Conv`,
    multi-output `Split`, `Unsqueeze`, `Squeeze`, evaluated by `evalOnnxNodeAudio`, leaving
    `int64Inits` and `deqMp` / `deqEnv` unchanged). Supports both single-output and multi-output
    (`Split`) nodes. -/
abbrev LowerAudioNodeResult (opset : Int) (inits : List OnnxInitSpec)
    (int64Inits : OnnxInt64InitMap) (quantInits : OnnxQuantInitMap) (nd : OnnxNode)
    (nextVid nv1 : Nat) (mp mp1 : OnnxLowerMap) (coreNds : List (IRNode CoreOp))
    (envOnnx : OnnxValEnv) (deqEnv : OnnxDeqWeightMap) (envCore : Env CoreQuantScalar) : Prop :=
  ∃ (envOnnx1 : OnnxValEnv) (envCore1 : Env CoreQuantScalar),
    nextVid ≤ nv1 ∧
    (∀ v, v < nextVid → envCore1 v = envCore v) ∧
    (InitEnvMatch inits envOnnx → InitEnvMatch inits envOnnx1) ∧
    evalOnnxNodeAudio opset inits int64Inits quantInits envOnnx deqEnv nd =
      .ok (envOnnx1, int64Inits, deqEnv) ∧
    evalNodes onnxCoreQuantSem envCore coreNds = some envCore1 ∧
    LowerEnvRel nv1 mp1 envOnnx1 envCore1 ∧
    (AllNonNaN mp envOnnx →
      evalNodes coreFp16QuantSem envCore coreNds = some envCore1 ∧
      AllNonNaN mp1 envOnnx1)

/-- Unified simulation conclusion for `lowerOnnxNodes_sim` across all FP16, quantized,
    palettized, LLM, and Audio ONNX ops. -/
abbrev LowerNodesQuantSimResult (opset : Int) (inits : List OnnxInitSpec)
    (int64Inits int64Inits' : OnnxInt64InitMap) (quantInits : OnnxQuantInitMap) (nodes : List OnnxNode)
    (nextVid' : Nat) (mp mp' : OnnxLowerMap) (deqMp' : OnnxDeqLowerMap)
    (acc coreNodes : List (IRNode CoreOp))
    (envOnnx : OnnxValEnv) (deqEnv : OnnxDeqWeightMap) (envCore : Env CoreQuantScalar) : Prop :=
  ∃ (envOnnx' : OnnxValEnv) (deqEnv' : OnnxDeqWeightMap)
    (envCore' : Env CoreQuantScalar) (newNodes : List (IRNode CoreOp)),
    coreNodes = acc.reverse ++ newNodes ∧
    evalOnnxNodesAudio opset inits int64Inits quantInits envOnnx deqEnv nodes =
      .ok (envOnnx', int64Inits', deqEnv') ∧
    evalNodes onnxCoreQuantSem envCore newNodes = some envCore' ∧
    LowerEnvRel nextVid' mp' envOnnx' envCore' ∧
    DeqEnvRel nextVid' deqMp' deqEnv' envCore' ∧
    (AllNonNaN mp envOnnx →
      evalNodes coreFp16QuantSem envCore newNodes = some envCore' ∧
      AllNonNaN mp' envOnnx')

/-- Lift a standard `evalOnnxNode` step (for any op other than `Reshape` and `Slice`) into
    `evalOnnxNodeWithContext`. -/
theorem evalOnnxNodeWithContext_of_node
    {opset : Int} {int64Inits : OnnxInt64InitMap} {env env' : OnnxValEnv} {nd : OnnxNode}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisj : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hNotRsh : nd.opType ≠ "Reshape") (hNotSl : nd.opType ≠ "Slice")
    (hNode : evalOnnxNode env nd = .ok env') :
    evalOnnxNodeWithContext opset int64Inits env nd = .ok env' := by
  unfold evalOnnxNodeWithContext
  simp only [hDom, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisj]
  exact hNode

/-- Build a `LowerExtNodeResult` for a single lowered ONNX node evaluated under
    `evalOnnxNodeExtended` (emitting 1 or more CoreIR nodes). -/
theorem lowerExtNodeResult_ext
    {opset : Int} {int64Inits : OnnxInt64InitMap} {nd : OnnxNode}
    {nextVid nvMid : Nat} {mp : OnnxLowerMap}
    {emitted : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore envMid : Env CoreQuantScalar}
    {outName : String} {outShape : List Nat} {yOnnx : TensorVal UInt16}
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hNvLe : nextVid ≤ nvMid)
    (hMidPresLo : ∀ v, v < nextVid → envMid v = envCore v)
    (hMidPresHi : ∀ v, nvMid ≤ v → envMid v = envCore v)
    (hYSh : yOnnx.shape = outShape)
    (hOutDims : (onnxShapeToDims? outShape).isSome = true)
    (hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false)
    (hEvalNd : evalOnnxNodeExtended opset int64Inits envOnnx nd = .ok ((outName, yOnnx) :: envOnnx))
    (hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore emitted =
      some (Env.set envMid nvMid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))))
    (hStepNN : AllNonNaN mp envOnnx →
      evalNodes coreFp16QuantSem envCore emitted =
        some (Env.set envMid nvMid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) ∧
      ∀ idx, isF16NaN (yOnnx.data idx) = false) :
    LowerExtNodeResult opset int64Inits nd nextVid (nvMid + 1) mp
      ((outName, nvMid, outShape, false) :: mp) emitted envOnnx envCore := by
  refine ⟨outName, yOnnx, Env.set envMid nvMid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx)),
    Nat.le_succ_of_le hNvLe, ?_, hNotDupOnnx, hEvalNd, hEvalOnnxStep,
    lowerEnvRel_step_mid (outName := outName) (yOnnx := yOnnx) false
      hRel hNvLe hMidPresLo hMidPresHi hYSh (fun _ => hOutDims),
    fun hNN => ⟨(hStepNN hNN).1, allNonNaN_step false hNN (fun _ => (hStepNN hNN).2)⟩⟩
  intro v hv
  simp only [Env.set, beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv hNvLe)),
    Bool.false_eq_true, ↓reduceIte]
  exact hMidPresLo v hv

/-- Build a `LowerExtNodeResult` for a single lowered ONNX node evaluated under
    `evalOnnxNodeWithContext`. -/
theorem lowerExtNodeResult_ctx
    {opset : Int} {int64Inits : OnnxInt64InitMap} {nd : OnnxNode}
    {nextVid nvMid : Nat} {mp : OnnxLowerMap}
    {emitted : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore envMid : Env CoreQuantScalar}
    {outName : String} {outShape : List Nat} {yOnnx : TensorVal UInt16}
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hNvLe : nextVid ≤ nvMid)
    (hMidPresLo : ∀ v, v < nextVid → envMid v = envCore v)
    (hMidPresHi : ∀ v, nvMid ≤ v → envMid v = envCore v)
    (hYSh : yOnnx.shape = outShape)
    (hOutDims : (onnxShapeToDims? outShape).isSome = true)
    (hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false)
    (hEvalNd : evalOnnxNodeWithContext opset int64Inits envOnnx nd = .ok ((outName, yOnnx) :: envOnnx))
    (hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore emitted =
      some (Env.set envMid nvMid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))))
    (hStepNN : AllNonNaN mp envOnnx →
      evalNodes coreFp16QuantSem envCore emitted =
        some (Env.set envMid nvMid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) ∧
      ∀ idx, isF16NaN (yOnnx.data idx) = false) :
    LowerExtNodeResult opset int64Inits nd nextVid (nvMid + 1) mp
      ((outName, nvMid, outShape, false) :: mp) emitted envOnnx envCore :=
  lowerExtNodeResult_ext hRel hNvLe hMidPresLo hMidPresHi hYSh hOutDims hNotDupOnnx
    (evalOnnxNodeWithContext_imp_extended hEvalNd) hEvalOnnxStep hStepNN

-- ============================================================================
-- Pool `ceil_mode` & 4D Channel-Axis `Concat` Simulation Helpers
-- ============================================================================

private theorem except_ite_err_ok {α : Type} {c : Bool} {msg : String} {k : Except String α} {a : α}
    (h : (if c = true then Except.error msg else k) = Except.ok a) :
    c = false ∧ k = Except.ok a := by
  cases c
  · exact ⟨rfl, h⟩
  · cases h

theorem parseOnnxPoolAttrsAux_false_imp_true {opName : String} {kind : PoolKind}
    {attrs : List OnnxAttribute} {acc a : OnnxPoolAttrs}
    (h : parseOnnxPoolAttrsAux false opName kind attrs acc = .ok a) :
    parseOnnxPoolAttrsAux true opName kind attrs acc = .ok a := by
  induction attrs generalizing acc with
  | nil => exact h
  | cons hd tl ih =>
    unfold parseOnnxPoolAttrsAux at h ⊢
    generalize hd.name = nm at h ⊢
    split
    · obtain ⟨h1, h⟩ := except_ite_err_ok h; simp only [h1, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h2, h⟩ := except_ite_err_ok h; simp only [h2, Bool.false_eq_true, ↓reduceIte]
      cases h3 : String.fromUTF8? hd.s with
      | none => simp [h3] at h
      | some s =>
        simp only [h3] at h ⊢
        obtain ⟨h4, h⟩ := except_ite_err_ok h; simp only [h4, Bool.false_eq_true, ↓reduceIte]
        exact ih h
    · obtain ⟨h1, h⟩ := except_ite_err_ok h; simp only [h1, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h2, h⟩ := except_ite_err_ok h; simp only [h2, Bool.false_eq_true, ↓reduceIte]
      cases h3 : hd.ints.toList with
      | nil => simp [h3] at h
      | cons kh r1 =>
        cases r1 with
        | nil => simp [h3] at h
        | cons kw r2 =>
          cases r2 with
          | cons _ _ => simp [h3] at h
          | nil =>
            simp only [h3] at h ⊢
            obtain ⟨h4, h⟩ := except_ite_err_ok h; simp only [h4, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨h5, h⟩ := except_ite_err_ok h; simp only [h5, Bool.false_eq_true, ↓reduceIte]
            exact ih h
    · obtain ⟨h1, h⟩ := except_ite_err_ok h; simp only [h1, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h2, h⟩ := except_ite_err_ok h; simp only [h2, Bool.false_eq_true, ↓reduceIte]
      cases h3 : hd.ints.toList with
      | nil => simp [h3] at h
      | cons sh r1 =>
        cases r1 with
        | nil => simp [h3] at h
        | cons sw r2 =>
          cases r2 with
          | cons _ _ => simp [h3] at h
          | nil =>
            simp only [h3] at h ⊢
            obtain ⟨h4, h⟩ := except_ite_err_ok h; simp only [h4, Bool.false_eq_true, ↓reduceIte]
            exact ih h
    · obtain ⟨h1, h⟩ := except_ite_err_ok h; simp only [h1, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h2, h⟩ := except_ite_err_ok h; simp only [h2, Bool.false_eq_true, ↓reduceIte]
      cases h3 : hd.ints.toList with
      | nil => simp [h3] at h
      | cons pt r1 =>
        cases r1 with
        | nil => simp [h3] at h
        | cons pl r2 =>
          cases r2 with
          | nil => simp [h3] at h
          | cons pb r3 =>
            cases r3 with
            | nil => simp [h3] at h
            | cons pr r4 =>
              cases r4 with
              | cons _ _ => simp [h3] at h
              | nil =>
                simp only [h3] at h ⊢
                obtain ⟨h4, h⟩ := except_ite_err_ok h; simp only [h4, Bool.false_eq_true, ↓reduceIte]
                exact ih h
    · obtain ⟨h1, h⟩ := except_ite_err_ok h; simp only [h1, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h2, h⟩ := except_ite_err_ok h; simp only [h2, Bool.false_eq_true, ↓reduceIte]
      cases h3 : hd.ints.toList with
      | nil => simp [h3] at h
      | cons dy r1 =>
        cases r1 with
        | nil => simp [h3] at h
        | cons dx r2 =>
          cases r2 with
          | cons _ _ => simp [h3] at h
          | nil =>
            simp only [h3] at h ⊢
            obtain ⟨h4, h⟩ := except_ite_err_ok h; simp only [h4, Bool.false_eq_true, ↓reduceIte]
            exact ih h
    · -- ceil_mode
      obtain ⟨h1, h⟩ := except_ite_err_ok h; simp only [h1, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h2, h⟩ := except_ite_err_ok h; simp only [h2, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨h3, h⟩ := except_ite_err_ok h
      have hZero : hd.i = 0 := by simpa [bne_eq_false_iff_eq] using h3
      simp only [↓reduceIte, hZero, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, Int.toNat_zero]
      exact ih h
    · cases kind
      · dsimp only at h ⊢
        obtain ⟨h1, h⟩ := except_ite_err_ok h; simp only [h1, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨h2, h⟩ := except_ite_err_ok h; simp only [h2, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨h3, h⟩ := except_ite_err_ok h; simp only [h3, Bool.false_eq_true, ↓reduceIte]
        exact ih h
      · cases h
    · cases kind
      · cases h
      · dsimp only at h ⊢
        obtain ⟨h1, h⟩ := except_ite_err_ok h; simp only [h1, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨h2, h⟩ := except_ite_err_ok h; simp only [h2, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨h3, h⟩ := except_ite_err_ok h; simp only [h3, Bool.false_eq_true, ↓reduceIte]
        exact ih h
    · split at h <;> first | contradiction | cases h

theorem parseOnnxConcatAxis_eq_one {attrs : List OnnxAttribute} {ax : Nat}
    (h : parseOnnxConcatAxis attrs = .ok ax) : ax = 1 := by
  unfold parseOnnxConcatAxis at h
  obtain ⟨_, _, h1⟩ := except_bind_ok h
  obtain ⟨_, h2⟩ := except_ite_throw_ok h1
  exact (Except.ok.inj h2).symm

theorem lookupAnyTensor_ok {opName : String} {mp : OnnxLowerMap} {name : String}
    {vid : ValueId} {sh : List Nat} {isC : Bool}
    (h : lookupAnyTensor opName mp name = .ok (vid, sh, isC)) :
    lookupLowerMap mp name = some (vid, sh, isC) := by
  unfold lookupAnyTensor at h
  cases hLu : lookupLowerMap mp name with
  | none => simp [hLu] at h
  | some triple =>
    simp only [hLu, pure, Except.pure, Except.ok.injEq] at h
    rw [h]

theorem lookupAnyTensors_sim {opName : String} {nextVid : Nat} {mp : OnnxLowerMap}
    {inits : List OnnxInitSpec}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    {names : List String} {inInfos : List (ValueId × List Nat × Bool)}
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hLu : lookupAnyTensors opName mp names = .ok inInfos) :
    ∃ tsO : List (TensorVal UInt16),
      lookupOnnxInputs opName envOnnx names = .ok tsO ∧
      tsO.length = names.length ∧
      inInfos.length = names.length ∧
      lookupAll envCore (inInfos.map Prod.fst) =
        some ((tsO.zip inInfos).map fun p =>
          liftFp16Tensor (if p.2.2.2 then p.1 else liftOnnxToCoreTensorVal p.1)) ∧
      tsO.map (·.shape) = inInfos.map (·.2.1) ∧
      (∀ (i : Nat) (h1 : i < names.length) (h2 : i < tsO.length) (h3 : i < inInfos.length),
        lookupLowerMap mp names[i] = some inInfos[i] ∧
        onnxValEnvLookup envOnnx names[i] = some tsO[i] ∧
        envCore inInfos[i].1 =
          some (liftFp16Tensor (if inInfos[i].2.2 then tsO[i] else liftOnnxToCoreTensorVal tsO[i])) ∧
        tsO[i].shape = inInfos[i].2.1 ∧
        inInfos[i].1 < nextVid) ∧
      (AllNonNaN mp envOnnx →
        InitEnvMatch inits envOnnx →
        checkConcatConstsNonNaN inits
          ((names.zip inInfos).map fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2)) = .ok () →
        ∀ t ∈ tsO, ∀ idx, isF16NaN (t.data idx) = false) := by
  induction names generalizing inInfos with
  | nil =>
    unfold lookupAnyTensors at hLu
    cases hLu
    refine ⟨[], rfl, rfl, rfl, rfl, rfl, (fun i hi _ _ => by cases hi), (fun _ _ _ _ hm => by cases hm)⟩
  | cons name rest ih =>
    unfold lookupAnyTensors at hLu
    obtain ⟨⟨vid, sh, isC⟩, hAny, h1⟩ := except_bind_ok hLu
    obtain ⟨tail, hTail, h2⟩ := except_bind_ok h1
    cases h2
    have hMap := lookupAnyTensor_ok hAny
    obtain ⟨hVidLt, tvO, hOnnx, hCore, hShO, _⟩ := hRel.2.1 name vid sh isC hMap
    obtain ⟨tsO, hOnnxT, hLenTs, hLenInf, hCoreT, hShOT, hIdxT, hNNT⟩ := ih hTail
    refine ⟨tvO :: tsO, ?_, by simp [hLenTs], by simp [hLenInf], ?_, ?_, ?_, ?_⟩
    · unfold lookupOnnxInputs
      simp only [hOnnx, bind, Except.bind, hOnnxT, pure, Except.pure]
    · simp only [List.map_cons, List.zip_cons_cons, lookupAll, hCore, hCoreT]
    · simp only [List.map_cons, hShO, hShOT]
    · intro i h1 h2 h3
      cases i with
      | zero => exact ⟨hMap, hOnnx, hCore, hShO, hVidLt⟩
      | succ j => exact hIdxT j (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2) (Nat.lt_of_succ_lt_succ h3)
    · intro hNN hInit hChk t ht
      simp only [List.zip_cons_cons, List.map_cons, checkConcatConstsNonNaN] at hChk
      have hChkRest :
          checkConcatConstsNonNaN inits
            ((rest.zip tail).map fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2)) = .ok () := by
        cases isC
        · simpa using hChk
        · simp only [↓reduceIte] at hChk
          cases hSp : lookupOnnxInitSpec inits name with
          | none => simp [hSp, throw, bind, Except.bind] at hChk
          | some spec =>
            simp only [hSp] at hChk
            cases hB : (!(f16BytesToWords spec.fp16Bytes).all fun w => !isF16NaN w)
            · simp only [hB, Bool.false_eq_true, ↓reduceIte] at hChk
              exact hChk
            · simp [hB, throw, bind, Except.bind] at hChk
      rcases List.mem_cons.mp ht with rfl | hMem
      · cases hC : isC with
        | false =>
          rw [hC] at hMap
          exact allNonNaN_val hNN hMap hOnnx
        | true =>
          rw [hC] at hChk
          simp only [↓reduceIte] at hChk
          cases hSp : lookupOnnxInitSpec inits name with
          | none => simp [hSp, throw, bind, Except.bind] at hChk
          | some spec =>
            simp only [hSp] at hChk
            have hAllNN : (f16BytesToWords spec.fp16Bytes).all (fun w => !isF16NaN w) = true := by
              cases hB : (f16BytesToWords spec.fp16Bytes).all (fun w => !isF16NaN w)
              · simp [hB, throw, bind, Except.bind] at hChk
              · rfl
            have hSpecOnnx := hInit name spec hSp
            have hTvEq : t = { shape := spec.shape, data := fun idx => (f16BytesToWords spec.fp16Bytes).getD idx.val 0x0000 } :=
              Option.some.inj (hOnnx.symm.trans hSpecOnnx)
            subst hTvEq
            intro idx
            have hSzWords : (f16BytesToWords spec.fp16Bytes).size = shapeProd spec.shape := by
              simp [f16BytesToWords, spec.bytesSize]
            have hLt : idx.val < (f16BytesToWords spec.fp16Bytes).size := hSzWords.symm ▸ idx.isLt
            have hGetD : (f16BytesToWords spec.fp16Bytes).getD idx.val 0x0000 =
                (f16BytesToWords spec.fp16Bytes)[idx.val]'hLt := by
              simp [Array.getD, hLt]
            change isF16NaN ((f16BytesToWords spec.fp16Bytes).getD idx.val 0x0000) = false
            rw [hGetD]
            have hEl := (Array.all_eq_true.mp hAllNN) idx.val hLt
            simpa using hEl
      · exact hNNT hNN hInit hChkRest t hMem

private theorem resolveOnnxConcatShapesAux_props {h0 w0 accC totalC : Nat} {shs : List (List Nat)}
    (h : resolveOnnxConcatShapesAux h0 w0 accC shs = .ok totalC) :
    totalC = shs.foldl (fun acc sh => acc + sh.getD 1 0) accC ∧
    ∀ sh ∈ shs, ∃ ci, sh = [1, ci, h0, w0] ∧ 0 < ci := by
  induction shs generalizing accC with
  | nil =>
    unfold resolveOnnxConcatShapesAux at h
    cases h
    exact ⟨rfl, fun _ hm => by cases hm⟩
  | cons sh rest ih =>
    unfold resolveOnnxConcatShapesAux at h
    split at h
    · rename_i ci hi wi
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i hCiNe hHwOk
          have hCiPos : 0 < ci := by
            have hNe : ci ≠ 0 := by simpa using hCiNe
            exact Nat.pos_of_ne_zero hNe
          have hHwEq : hi = h0 ∧ wi = w0 := by
            simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hHwOk
            exact hHwOk
          rcases hHwEq with ⟨rfl, rfl⟩
          obtain ⟨hTot, hAll⟩ := ih h
          refine ⟨?_, ?_⟩
          · simpa [List.foldl, List.getD] using hTot
          · intro s hs
            rcases List.mem_cons.mp hs with rfl | hMem
            · exact ⟨ci, rfl, hCiPos⟩
            · exact hAll s hMem
    · cases h

theorem concatLookup_mem {α : Type} {axis coord : Nat} {ts : List (TensorVal α)}
    {srcT : TensorVal α} {localAx : Nat}
    (h : concatLookup axis ts coord = some (srcT, localAx)) :
    srcT ∈ ts := by
  induction ts generalizing coord with
  | nil => cases h
  | cons t rest ih =>
    unfold concatLookup at h
    dsimp only at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem concatLookup_map_liftFp16Tensor (axis coord : Nat) (ts : List (TensorVal UInt16)) :
    concatLookup axis (ts.map liftFp16Tensor) coord =
      (concatLookup axis ts coord).map (fun p => (liftFp16Tensor p.1, p.2)) := by
  induction ts generalizing coord with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.map_cons, concatLookup, liftFp16Tensor]
    split
    · rfl
    · exact ih _

private theorem tensorVal_mk_eq {α : Type} {sh1 sh2 : List Nat}
    {d1 : Fin (shapeProd sh1) → α} {d2 : Fin (shapeProd sh2) → α}
    (hSh : sh1 = sh2)
    (hData : ∀ (i : Nat) (h1 : i < shapeProd sh1) (h2 : i < shapeProd sh2),
      d1 ⟨i, h1⟩ = d2 ⟨i, h2⟩) :
    TensorVal.mk sh1 d1 = TensorVal.mk sh2 d2 := by
  subst hSh; congr 1; funext ⟨i, hi⟩; exact hData i hi hi

theorem evalConcat_liftFp16Tensor {ax : Nat} {ts : List (TensorVal UInt16)} {y : TensorVal UInt16}
    (h : evalConcat ax ts = some y) :
    evalConcat ax (ts.map liftFp16Tensor) = some (liftFp16Tensor y) := by
  cases ts with
  | nil => unfold evalConcat at h; cases h
  | cons t0 rest =>
    unfold evalConcat at h ⊢
    simp only [List.map_cons]
    dsimp only at h ⊢
    have hSh0 : (liftFp16Tensor t0).shape = t0.shape := rfl
    have hCompatEq : (liftFp16Tensor t0 :: rest.map liftFp16Tensor).all (fun t =>
        t.shape.length == (liftFp16Tensor t0).shape.length &&
        t.shape.all (· > 0) &&
        (List.range (liftFp16Tensor t0).shape.length).all fun i =>
          i == ax || t.shape.getD i 0 == (liftFp16Tensor t0).shape.getD i 0) =
      (t0 :: rest).all (fun t =>
        t.shape.length == t0.shape.length &&
        t.shape.all (· > 0) &&
        (List.range t0.shape.length).all fun i =>
          i == ax || t.shape.getD i 0 == t0.shape.getD i 0) := by
      change ((t0 :: rest).map liftFp16Tensor).all _ = _
      rw [List.all_map]
      rfl
    have hSumEq : (liftFp16Tensor t0 :: rest.map liftFp16Tensor).foldl
        (fun acc t => acc + t.shape.getD ax 0) 0 =
      (t0 :: rest).foldl (fun acc t => acc + t.shape.getD ax 0) 0 := by
      change ((t0 :: rest).map liftFp16Tensor).foldl _ 0 = _
      rw [List.foldl_map]
      rfl
    split at h
    · cases h
    · rename_i hCond1
      have hCond1' : (ax ≥ (liftFp16Tensor t0).shape.length || !(liftFp16Tensor t0).shape.all (· > 0)) = false := by
        simpa [hSh0] using Bool.eq_false_iff.mpr hCond1
      simp only [hCond1', Bool.false_eq_true, ↓reduceIte]
      split at h
      · cases h
      · rename_i hCond2
        have hCond2' : (!(liftFp16Tensor t0 :: rest.map liftFp16Tensor).all fun t =>
            t.shape.length == (liftFp16Tensor t0).shape.length &&
            t.shape.all (· > 0) &&
            (List.range (liftFp16Tensor t0).shape.length).all fun i =>
              i == ax || t.shape.getD i 0 == (liftFp16Tensor t0).shape.getD i 0) = false := by
          rw [hCompatEq]; exact Bool.eq_false_iff.mpr hCond2
        simp only [hCond2', Bool.false_eq_true, ↓reduceIte]
        split at h
        · rename_i hn0
          have hn0' : 0 < shapeProd (liftFp16Tensor t0).shape := by simpa [hSh0] using hn0
          rw [dite_eq_left hn0']
          cases h
          congr 1
          have hOutShEq :
              (List.range (liftFp16Tensor t0).shape.length).map (fun i =>
                if i == ax then (liftFp16Tensor t0 :: rest.map liftFp16Tensor).foldl
                  (fun acc t => acc + t.shape.getD ax 0) 0
                else (liftFp16Tensor t0).shape.getD i 0) =
              (List.range t0.shape.length).map (fun i =>
                if i == ax then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD ax 0) 0
                else t0.shape.getD i 0) := by
            simp only [hSh0, hSumEq]
          apply tensorVal_mk_eq hOutShEq
          intro i _ _
          dsimp only
          simp only [hSumEq, hSh0]
          have hLu := concatLookup_map_liftFp16Tensor ax
            ((unflatten ((List.range t0.shape.length).map fun k =>
              if k == ax then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD ax 0) 0
              else t0.shape.getD k 0) i).getD ax 0)
            (t0 :: rest)
          simp only [List.map_cons] at hLu
          rw [hLu]
          cases concatLookup ax (t0 :: rest)
              ((unflatten ((List.range t0.shape.length).map fun k =>
                if k == ax then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD ax 0) 0
                else t0.shape.getD k 0) i).getD ax 0) with
          | none => rfl
          | some p =>
            rcases p with ⟨srcT, localAx⟩
            simp only [Option.map_some]
            dsimp only [liftFp16Tensor]
            split <;> (rename_i hlt; simp only [hlt, ↓reduceDIte])
        · cases h

-- ============================================================================
-- Shared Lift, Shape, Disjointness & Multi-Step Macro Helpers
-- ============================================================================

theorem logicalToDims?_all_pos {sh : List Nat} {d : TensorDims}
    (h : logicalToDims? sh = some d) : sh.all (· > 0) = true := by
  unfold logicalToDims? at h
  split at h
  · split at h
    · rename_i hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      simp [hp.1.1, hp.1.2, hp.2]
    · cases h
  · split at h
    · rename_i hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      simp [hp.1.1, hp.1.2, hp.2]
    · cases h
  · split at h
    · rename_i hp; simp [hp]
    · cases h
  · cases h

theorem checkOutputsDisjoint_single {int64Inits : OnnxInt64InitMap}
    {outs : Array String} (hSz : outs.size = 1) (hOutNe : outs[0]!.isEmpty = false)
    (hDisj : checkOutputsDisjointFromInt64 int64Inits outs.toList = .ok ()) :
    (onnxInt64EnvLookup int64Inits outs[0]!).isSome = false := by
  have hList : outs.toList = [outs[0]!] := by
    cases outs with
    | mk l =>
      dsimp only [Array.size, Array.toList] at hSz ⊢
      match l with
      | [a] => rfl
      | [] | _ :: _ :: _ => simp at hSz
  rw [hList] at hDisj
  unfold checkOutputsDisjointFromInt64 at hDisj
  obtain ⟨hNot, _⟩ := except_ite_throw_ok hDisj
  simp [hOutNe] at hNot
  simp [hNot]

theorem evalTranspose_liftFp16Tensor (perm : Array Nat) (x y : TensorVal UInt16)
    (h : evalTranspose perm x = some y) :
    evalTranspose perm (liftFp16Tensor x) = some (liftFp16Tensor y) := by
  unfold evalTranspose at h ⊢
  split at h
  · rename_i hCond
    have hCond' : (isValidPerm perm && perm.size == (liftFp16Tensor x).shape.length &&
        (liftFp16Tensor x).shape.all (· > 0)) = true := hCond
    simp only [hCond', ↓reduceIte]
    dsimp only at h ⊢
    split at h
    · rename_i hn
      have hn' : 0 < shapeProd (liftFp16Tensor x).shape := hn
      rw [dite_eq_left hn']
      cases h
      apply congrArg some
      congr 1; funext outIdx; dsimp only [liftFp16Tensor]
      split <;> (rename_i hlt; simp only [hlt, ↓reduceDIte])
    · cases h
  · cases h

theorem evalSlice_liftFp16Tensor (beg en st : Array Nat) (x y : TensorVal UInt16)
    (h : evalSlice beg en st x = some y) :
    evalSlice beg en st (liftFp16Tensor x) = some (liftFp16Tensor y) := by
  unfold evalSlice at h ⊢
  split at h
  · rename_i hCond
    have hCond' : (validSliceParams (liftFp16Tensor x).shape beg en st &&
        (liftFp16Tensor x).shape.all (· > 0)) = true := hCond
    simp only [hCond', ↓reduceIte]
    dsimp only at h ⊢
    split at h
    · rename_i hn
      have hn' : 0 < shapeProd (liftFp16Tensor x).shape := hn
      rw [dite_eq_left hn']
      cases h
      apply congrArg some
      congr 1; funext outIdx; dsimp only [liftFp16Tensor]
      split <;> (rename_i hlt; simp only [hlt, ↓reduceDIte])
    · cases h
  · cases h

/-- Running state for composing a multi-node CoreIR lowering macro emitted from a single ONNX
    node, tracking SSA `nextVid` monotonicity, `onnxCoreQuantSem` evaluation, low/high frame
    preservation, and `coreFp16QuantSem` agreement under `AllNonNaN`. -/
structure CoreMacroState (baseNextVid : Nat) (mp : OnnxLowerMap)
    (envOnnx : OnnxValEnv) (envCore : Env CoreQuantScalar)
    (curNextVid : Nat) (envCur : Env CoreQuantScalar)
    (emitted : List (IRNode CoreOp)) : Prop where
  hLe : baseNextVid ≤ curNextVid
  hOnnx : evalNodes onnxCoreQuantSem envCore emitted = some envCur
  hFrameLow : ∀ v, v < baseNextVid → envCur v = envCore v
  hFrameHigh : ∀ v, curNextVid ≤ v → envCur v = none
  hCoreNN : AllNonNaN mp envOnnx → evalNodes coreFp16QuantSem envCore emitted = some envCur

theorem CoreMacroState.init {nextVid : Nat} {mp : OnnxLowerMap}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    CoreMacroState nextVid mp envOnnx envCore nextVid envCore [] where
  hLe := Nat.le_refl _
  hOnnx := rfl
  hFrameLow := fun _ _ => rfl
  hFrameHigh := fun v hv => hRel.2.2 v hv
  hCoreNN := fun _ => rfl

/-- Append an arbitrary sub-sequence of CoreIR nodes with explicit frame/evaluation witnesses. -/
theorem CoreMacroState.appendSub {baseNextVid curNextVid nvNext : Nat}
    {mp : OnnxLowerMap} {envOnnx : OnnxValEnv}
    {envCore envCur envNext : Env CoreQuantScalar}
    {emitted subNds : List (IRNode CoreOp)}
    (st : CoreMacroState baseNextVid mp envOnnx envCore curNextVid envCur emitted)
    (hLeSub : curNextVid ≤ nvNext)
    (hOnnxSub : evalNodes onnxCoreQuantSem envCur subNds = some envNext)
    (hCoreSub : AllNonNaN mp envOnnx → evalNodes coreFp16QuantSem envCur subNds = some envNext)
    (hLowSub : ∀ v, v < curNextVid → envNext v = envCur v)
    (hHighSub : ∀ v, nvNext ≤ v → envNext v = envCur v) :
    CoreMacroState baseNextVid mp envOnnx envCore nvNext envNext (emitted ++ subNds) where
  hLe := Nat.le_trans st.hLe hLeSub
  hOnnx := by rw [evalNodes_append, st.hOnnx]; exact hOnnxSub
  hFrameLow := fun v hv => (hLowSub v (Nat.lt_of_lt_of_le hv st.hLe)).trans (st.hFrameLow v hv)
  hFrameHigh := fun v hv => (hHighSub v hv).trans (st.hFrameHigh v (Nat.le_trans hLeSub hv))
  hCoreNN := fun hNN => by rw [evalNodes_append, st.hCoreNN hNN]; exact hCoreSub hNN

/-- Append a non-`.lut` sub-sequence of CoreIR nodes (where `onnxCoreQuantSem` and
    `coreFp16QuantSem` agree unconditionally). -/
theorem CoreMacroState.appendNoLut {baseNextVid curNextVid nvNext : Nat}
    {mp : OnnxLowerMap} {envOnnx : OnnxValEnv}
    {envCore envCur envNext : Env CoreQuantScalar}
    {emitted subNds : List (IRNode CoreOp)}
    (st : CoreMacroState baseNextVid mp envOnnx envCore curNextVid envCur emitted)
    (hLeSub : curNextVid ≤ nvNext)
    (hNoLut : ∀ n ∈ subNds, ∀ a, n.op ≠ .lut a)
    (hOnnxSub : evalNodes onnxCoreQuantSem envCur subNds = some envNext)
    (hLowSub : ∀ v, v < curNextVid → envNext v = envCur v)
    (hHighSub : ∀ v, nvNext ≤ v → envNext v = envCur v) :
    CoreMacroState baseNextVid mp envOnnx envCore nvNext envNext (emitted ++ subNds) :=
  st.appendSub hLeSub hOnnxSub
    (fun _ => by rw [evalNodes_onnx_eq_core_of_no_lut _ _ hNoLut]; exact hOnnxSub)
    hLowSub hHighSub

/-- Append a single-output CoreIR node writing fresh `ValueId` `curNextVid`. -/
theorem CoreMacroState.stepSingle {baseNextVid curNextVid : Nat}
    {mp : OnnxLowerMap} {envOnnx : OnnxValEnv}
    {envCore envCur : Env CoreQuantScalar}
    {emitted : List (IRNode CoreOp)}
    (st : CoreMacroState baseNextVid mp envOnnx envCore curNextVid envCur emitted)
    (nd : IRNode CoreOp) (vVal : TensorVal CoreQuantScalar)
    (hOnnxNd : evalNode onnxCoreQuantSem envCur nd = some (Env.set envCur curNextVid vVal))
    (hCoreNd : AllNonNaN mp envOnnx →
      evalNode coreFp16QuantSem envCur nd = some (Env.set envCur curNextVid vVal)) :
    CoreMacroState baseNextVid mp envOnnx envCore (curNextVid + 1)
      (Env.set envCur curNextVid vVal) (emitted ++ [nd]) :=
  st.appendSub (Nat.le_succ _)
    (by simp [evalNodes, hOnnxNd])
    (fun hNN => by simp [evalNodes, hCoreNd hNN])
    (fun v hv => by simp [Env.set, beq_false_of_ne (Nat.ne_of_lt hv)])
    (fun v hv => by simp [Env.set, beq_false_of_ne (by omega : v ≠ curNextVid)])

/-- Append a single-output non-`.lut` CoreIR node (where `onnxCoreQuantSem` and `coreFp16QuantSem`
    agree unconditionally). -/
theorem CoreMacroState.stepNoLut {baseNextVid curNextVid : Nat}
    {mp : OnnxLowerMap} {envOnnx : OnnxValEnv}
    {envCore envCur : Env CoreQuantScalar}
    {emitted : List (IRNode CoreOp)}
    (st : CoreMacroState baseNextVid mp envOnnx envCore curNextVid envCur emitted)
    (nd : IRNode CoreOp) (vVal : TensorVal CoreQuantScalar)
    (hNeLut : ∀ a, nd.op ≠ .lut a)
    (hOnnxNd : evalNode onnxCoreQuantSem envCur nd = some (Env.set envCur curNextVid vVal)) :
    CoreMacroState baseNextVid mp envOnnx envCore (curNextVid + 1)
      (Env.set envCur curNextVid vVal) (emitted ++ [nd]) :=
  st.stepSingle nd vVal hOnnxNd (fun _ => by
    rw [evalNode_onnx_eq_core_of_ne_lut _ _ hNeLut]; exact hOnnxNd)

/-- Close a multi-step macro whose final node writes `outVid = curNextVid` with
    `liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx)`, returning `LowerExtNodeResult`. -/
theorem CoreMacroState.finishSingle
    {opset : Int} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {baseNextVid curNextVid : Nat} {mp : OnnxLowerMap}
    {emitted : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore envCur : Env CoreQuantScalar}
    {outName : String} {outShape : List Nat} {yOnnx : TensorVal UInt16}
    (st : CoreMacroState baseNextVid mp envOnnx envCore curNextVid envCur emitted)
    (hRel : LowerEnvRel baseNextVid mp envOnnx envCore)
    (hYSh : yOnnx.shape = outShape)
    (hOutDims : (onnxShapeToDims? outShape).isSome = true)
    (hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false)
    (hEvalNd : evalOnnxNodeExtended opset int64Inits envOnnx nd = .ok ((outName, yOnnx) :: envOnnx))
    (lastNd : IRNode CoreOp)
    (hOnnxLast : evalNode onnxCoreQuantSem envCur lastNd =
      some (Env.set envCur curNextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))))
    (hCoreLast : AllNonNaN mp envOnnx →
      evalNode coreFp16QuantSem envCur lastNd =
        some (Env.set envCur curNextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))))
    (hYNN : AllNonNaN mp envOnnx → ∀ idx, isF16NaN (yOnnx.data idx) = false) :
    LowerExtNodeResult opset int64Inits nd baseNextVid (curNextVid + 1) mp
      ((outName, curNextVid, outShape, false) :: mp) (emitted ++ [lastNd]) envOnnx envCore :=
  lowerExtNodeResult_ext hRel st.hLe st.hFrameLow
    (fun v hv => (st.hFrameHigh v hv).trans (hRel.2.2 v (Nat.le_trans st.hLe hv)).symm)
    hYSh hOutDims hNotDupOnnx hEvalNd
    (by rw [evalNodes_append, st.hOnnx]; simp [evalNodes, hOnnxLast])
    (fun hNN => ⟨by rw [evalNodes_append, st.hCoreNN hNN]; simp [evalNodes, hCoreLast hNN], hYNN hNN⟩)

/-- Close a multi-step macro whose final node is non-`.lut` and whose ONNX semantics are witnessed
    by `evalOnnxNodeWithContext`. -/
theorem CoreMacroState.finishSingleNoLutCtx
    {opset : Int} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {baseNextVid curNextVid : Nat} {mp : OnnxLowerMap}
    {emitted : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore envCur : Env CoreQuantScalar}
    {outName : String} {outShape : List Nat} {yOnnx : TensorVal UInt16}
    (st : CoreMacroState baseNextVid mp envOnnx envCore curNextVid envCur emitted)
    (hRel : LowerEnvRel baseNextVid mp envOnnx envCore)
    (hYSh : yOnnx.shape = outShape)
    (hOutDims : (onnxShapeToDims? outShape).isSome = true)
    (hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false)
    (hEvalNd : evalOnnxNodeWithContext opset int64Inits envOnnx nd = .ok ((outName, yOnnx) :: envOnnx))
    (lastNd : IRNode CoreOp)
    (hNeLut : ∀ a, lastNd.op ≠ .lut a)
    (hOnnxLast : evalNode onnxCoreQuantSem envCur lastNd =
      some (Env.set envCur curNextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))))
    (hYNN : AllNonNaN mp envOnnx → ∀ idx, isF16NaN (yOnnx.data idx) = false) :
    LowerExtNodeResult opset int64Inits nd baseNextVid (curNextVid + 1) mp
      ((outName, curNextVid, outShape, false) :: mp) (emitted ++ [lastNd]) envOnnx envCore :=
  st.finishSingle hRel hYSh hOutDims hNotDupOnnx (evalOnnxNodeWithContext_imp_extended hEvalNd)
    lastNd hOnnxLast
    (fun _ => by rw [evalNode_onnx_eq_core_of_ne_lut _ _ hNeLut]; exact hOnnxLast) hYNN

/-- Build a `LowerLlmNodeResult` for a single lowered ONNX node evaluated under `evalOnnxNodeLlm`. -/
theorem lowerLlmNodeResult_ext
    {opset : Int} {nd : OnnxNode}
    {nextVid nvMid : Nat} {mp : OnnxLowerMap}
    {emitted : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore envMid : Env CoreQuantScalar}
    {outName : String} {outShape : List Nat} {yOnnx : TensorVal UInt16}
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hNvLe : nextVid ≤ nvMid)
    (hMidPresLo : ∀ v, v < nextVid → envMid v = envCore v)
    (hMidPresHi : ∀ v, nvMid ≤ v → envMid v = envCore v)
    (hYSh : yOnnx.shape = outShape)
    (hOutDims : (onnxShapeToDims? outShape).isSome = true)
    (hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false)
    (hEvalNd : ∀ (inits : List OnnxInitSpec) (int64Inits : OnnxInt64InitMap)
       (quantInits : OnnxQuantInitMap) (deqEnv : OnnxDeqWeightMap),
      checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok () →
      checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok () →
      checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok () →
      evalOnnxNodeLlm opset inits int64Inits quantInits envOnnx deqEnv nd =
        .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv))
    (hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore emitted =
      some (Env.set envMid nvMid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))))
    (hStepNN : AllNonNaN mp envOnnx →
      evalNodes coreFp16QuantSem envCore emitted =
        some (Env.set envMid nvMid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) ∧
      ∀ idx, isF16NaN (yOnnx.data idx) = false) :
    LowerLlmNodeResult opset nd nextVid (nvMid + 1) mp
      ((outName, nvMid, outShape, false) :: mp) emitted envOnnx envCore := by
  refine ⟨outName, yOnnx, Env.set envMid nvMid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx)),
    Nat.le_succ_of_le hNvLe, ?_, hNotDupOnnx, hEvalNd, hEvalOnnxStep,
    lowerEnvRel_step_mid (outName := outName) (yOnnx := yOnnx) false
      hRel hNvLe hMidPresLo hMidPresHi hYSh (fun _ => hOutDims),
    fun hNN => ⟨(hStepNN hNN).1, allNonNaN_step false hNN (fun _ => (hStepNN hNN).2)⟩⟩
  intro v hv
  simp only [Env.set, beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv hNvLe)),
    Bool.false_eq_true, ↓reduceIte]
  exact hMidPresLo v hv

/-- Close a multi-step macro whose final node writes `outVid = curNextVid` with
    `liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx)`, returning `LowerLlmNodeResult`. -/
theorem CoreMacroState.finishSingleLlm
    {opset : Int} {nd : OnnxNode}
    {baseNextVid curNextVid : Nat} {mp : OnnxLowerMap}
    {emitted : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore envCur : Env CoreQuantScalar}
    {outName : String} {outShape : List Nat} {yOnnx : TensorVal UInt16}
    (st : CoreMacroState baseNextVid mp envOnnx envCore curNextVid envCur emitted)
    (hRel : LowerEnvRel baseNextVid mp envOnnx envCore)
    (hYSh : yOnnx.shape = outShape)
    (hOutDims : (onnxShapeToDims? outShape).isSome = true)
    (hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false)
    (hEvalNd : ∀ (inits : List OnnxInitSpec) (int64Inits : OnnxInt64InitMap)
       (quantInits : OnnxQuantInitMap) (deqEnv : OnnxDeqWeightMap),
      checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok () →
      checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok () →
      checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok () →
      evalOnnxNodeLlm opset inits int64Inits quantInits envOnnx deqEnv nd =
        .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv))
    (lastNd : IRNode CoreOp)
    (hOnnxLast : evalNode onnxCoreQuantSem envCur lastNd =
      some (Env.set envCur curNextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))))
    (hCoreLast : AllNonNaN mp envOnnx →
      evalNode coreFp16QuantSem envCur lastNd =
        some (Env.set envCur curNextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))))
    (hYNN : AllNonNaN mp envOnnx → ∀ idx, isF16NaN (yOnnx.data idx) = false) :
    LowerLlmNodeResult opset nd baseNextVid (curNextVid + 1) mp
      ((outName, curNextVid, outShape, false) :: mp) (emitted ++ [lastNd]) envOnnx envCore :=
  lowerLlmNodeResult_ext hRel st.hLe st.hFrameLow
    (fun v hv => (st.hFrameHigh v hv).trans (hRel.2.2 v (Nat.le_trans st.hLe hv)).symm)
    hYSh hOutDims hNotDupOnnx hEvalNd
    (by rw [evalNodes_append, st.hOnnx]; simp [evalNodes, hOnnxLast])
    (fun hNN => ⟨by rw [evalNodes_append, st.hCoreNN hNN]; simp [evalNodes, hCoreLast hNN], hYNN hNN⟩)

/-- `onnxFp16InitLookup` (Lower) agrees pointwise with `lookupOnnxInitSpec` (Spec). -/
theorem onnxFp16InitLookup_eq_lookupOnnxInitSpec (inits : List OnnxInitSpec) (name : String) :
    onnxFp16InitLookup inits name = lookupOnnxInitSpec inits name := by
  induction inits with
  | nil => rfl
  | cons sp rest ih =>
    unfold onnxFp16InitLookup lookupOnnxInitSpec
    split <;> simp [ih]

/-- Build a `LowerAudioNodeResult` for a single-output Audio-layer ONNX node evaluated under
    `evalOnnxNodeAudio`. -/
theorem lowerAudioNodeResult_single
    {opset : Int} {inits : List OnnxInitSpec}
    {int64Inits : OnnxInt64InitMap} {quantInits : OnnxQuantInitMap} {nd : OnnxNode}
    {nextVid nvMid : Nat} {mp : OnnxLowerMap}
    {emitted : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {deqEnv : OnnxDeqWeightMap} {envCore envMid : Env CoreQuantScalar}
    {outName : String} {outShape : List Nat} {yOnnx : TensorVal UInt16}
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hNvLe : nextVid ≤ nvMid)
    (hMidPresLo : ∀ v, v < nextVid → envMid v = envCore v)
    (hMidPresHi : ∀ v, nvMid ≤ v → envMid v = envCore v)
    (hYSh : yOnnx.shape = outShape)
    (hOutDims : (onnxShapeToDims? outShape).isSome = true)
    (hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false)
    (hEvalNd : evalOnnxNodeAudio opset inits int64Inits quantInits envOnnx deqEnv nd =
      .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv))
    (hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore emitted =
      some (Env.set envMid nvMid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))))
    (hStepNN : AllNonNaN mp envOnnx →
      evalNodes coreFp16QuantSem envCore emitted =
        some (Env.set envMid nvMid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) ∧
      ∀ idx, isF16NaN (yOnnx.data idx) = false) :
    LowerAudioNodeResult opset inits int64Inits quantInits nd nextVid (nvMid + 1) mp
      ((outName, nvMid, outShape, false) :: mp) emitted envOnnx deqEnv envCore := by
  refine ⟨(outName, yOnnx) :: envOnnx,
    Env.set envMid nvMid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx)),
    Nat.le_succ_of_le hNvLe, ?_, fun hInit => initEnvMatch_cons hInit hNotDupOnnx,
    hEvalNd, hEvalOnnxStep,
    lowerEnvRel_step_mid (outName := outName) (yOnnx := yOnnx) false
      hRel hNvLe hMidPresLo hMidPresHi hYSh (fun _ => hOutDims),
    fun hNN => ⟨(hStepNN hNN).1, allNonNaN_step false hNN (fun _ => (hStepNN hNN).2)⟩⟩
  intro v hv
  simp only [Env.set, beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv hNvLe)),
    Bool.false_eq_true, ↓reduceIte]
  exact hMidPresLo v hv

end Vane.Proofs.E2E
