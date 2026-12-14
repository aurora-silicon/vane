module

public import Vane.Proofs.E2E.OnnxCoreSem
import all Vane.Proofs.CoreToHwx
import all Vane.Proofs.VerifyChain
import all Vane.UnifiedChain
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.Surface
import Vane.Proofs.CoreIR

public section

/-!
# Generic CoreIR → ANE Validator Bridge (`Vane.Proofs.E2E.ValidateBridge`)

Proves `validateCoreToAne_noNeNorm_onnxCore_eq` generically over all 13 `CoreOp`s and all 18
`DagAneNode`s: whenever a well-formed CoreIR graph `g` is validated against an `AneProgram` with
`aneProgHasNeNormOp ane = false` (every node in `ane` is a pure PE op), evaluating `g` under
ONNX-exact NaN semantics (`onnxCoreQuantSem`) produces the exact same outputs as hardware-exact
`coreFp16QuantSem` on every fp16 input (including arbitrary NaNs), with no per-op whitelist and
no restrictions on `viewSimplify`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Ane
open Vane.Lut
open Vane.Pool
open Vane.Backend.LayoutSelect
open Vane.Backend.ValidateCoreToAne
open Vane.UnifiedChain
open Vane.Spec
open Vane.Float16
open Vane.Tiling
open Vane.Proofs.ProofHelpers


-- ============================================================================
-- 1. Shape & Constant Preservation Between `onnxCoreQuantSem` and `coreFp16QuantSem`
-- ============================================================================

private theorem ite_eq_then {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  simp [h]

private theorem ite_eq_else {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by
  simp [h]

/-- Every scalar entry of `t` is an `.fp16` word (equivalently `unliftFp16Tensor? t` succeeds). -/
def IsFp16Val (t : TensorVal CoreQuantScalar) : Prop :=
  ∀ i : Fin (shapeProd t.shape), ∃ u : UInt16, t.data i = .fp16 u

private theorem isAllFp16Tensor_eq_true_iff (t : TensorVal CoreQuantScalar) :
    isAllFp16Tensor t = true ↔ IsFp16Val t := by
  unfold isAllFp16Tensor IsFp16Val
  rw [List.all_eq_true]
  constructor
  · intro h i
    have hi := h i.val (List.mem_range.mpr i.isLt)
    simp only [i.isLt, ↓reduceDIte] at hi
    cases hd : t.data i with
    | fp16 u => exact ⟨u, rfl⟩
    | quantPal _ _ _ => rw [hd] at hi; cases hi
    | quantInt _ _ _ _ _ _ => rw [hd] at hi; cases hi
    | deqPal _ _ _ => rw [hd] at hi; cases hi
    | deqInt _ _ _ _ _ _ => rw [hd] at hi; cases hi
  · intro h n hn
    have hlt : n < shapeProd t.shape := List.mem_range.mp hn
    simp only [hlt, ↓reduceDIte]
    obtain ⟨u, hu⟩ := h ⟨n, hlt⟩
    rw [hu]

theorem isFp16Val_liftFp16Tensor (t : TensorVal UInt16) :
    IsFp16Val (liftFp16Tensor t) :=
  fun i => ⟨t.data i, rfl⟩

private theorem unliftFp16Tensor_some_of_isFp16 {t : TensorVal CoreQuantScalar}
    (h : IsFp16Val t) : ∃ tF, unliftFp16Tensor? t = some tF ∧ tF.shape = t.shape := by
  unfold unliftFp16Tensor?
  simp only [(isAllFp16Tensor_eq_true_iff t).mpr h, ↓reduceIte]
  exact ⟨_, rfl, rfl⟩

private theorem unliftFp16Tensor_some_elim {t : TensorVal CoreQuantScalar} {tF : TensorVal UInt16}
    (h : unliftFp16Tensor? t = some tF) : IsFp16Val t ∧ tF.shape = t.shape := by
  unfold unliftFp16Tensor? at h
  split at h
  · rename_i hall
    cases h
    exact ⟨(isAllFp16Tensor_eq_true_iff t).mp hall, rfl⟩
  · cases h

private theorem evalReshape_sameShape {targetShape : Array Nat}
    {xO xC yO : TensorVal CoreQuantScalar}
    (hSh : xO.shape = xC.shape) (hFpO : IsFp16Val xO) (hFpC : IsFp16Val xC)
    (hEval : evalReshape targetShape xO = some yO) :
    ∃ yC, evalReshape targetShape xC = some yC ∧ yO.shape = yC.shape ∧
      IsFp16Val yO ∧ IsFp16Val yC := by
  rcases xO with ⟨sh, dO⟩; rcases xC with ⟨sh', dC⟩
  dsimp only at hSh; subst hSh
  unfold evalReshape at hEval ⊢
  dsimp only at hEval ⊢
  split at hEval
  · rename_i hP
    simp only [hP, ↓reduceDIte]
    split at hEval
    · rename_i hPos
      simp only [hPos, ↓reduceIte]
      cases hEval
      exact ⟨_, rfl, rfl, fun i => hFpO ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hP⟩,
        fun i => hFpC ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hP⟩⟩
    · cases hEval
  · cases hEval

private theorem evalTranspose_sameShape {perm : Array Nat}
    {xO xC yO : TensorVal CoreQuantScalar}
    (hSh : xO.shape = xC.shape) (hFpO : IsFp16Val xO) (hFpC : IsFp16Val xC)
    (hEval : evalTranspose perm xO = some yO) :
    ∃ yC, evalTranspose perm xC = some yC ∧ yO.shape = yC.shape ∧
      IsFp16Val yO ∧ IsFp16Val yC := by
  rcases xO with ⟨sh, dO⟩; rcases xC with ⟨sh', dC⟩
  dsimp only at hSh; subst hSh
  unfold evalTranspose at hEval ⊢
  dsimp only at hEval ⊢
  split at hEval
  · rename_i hCond
    simp only [hCond, ↓reduceIte]
    split at hEval
    · rename_i hn
      simp only [hn, ↓reduceDIte]
      cases hEval
      refine ⟨_, rfl, rfl, ?_, ?_⟩
      · intro i; dsimp only; split <;> exact hFpO _
      · intro i; dsimp only; split <;> exact hFpC _
    · cases hEval
  · cases hEval

private theorem evalSlice_sameShape {beg en st : Array Nat}
    {xO xC yO : TensorVal CoreQuantScalar}
    (hSh : xO.shape = xC.shape) (hFpO : IsFp16Val xO) (hFpC : IsFp16Val xC)
    (hEval : evalSlice beg en st xO = some yO) :
    ∃ yC, evalSlice beg en st xC = some yC ∧ yO.shape = yC.shape ∧
      IsFp16Val yO ∧ IsFp16Val yC := by
  rcases xO with ⟨sh, dO⟩; rcases xC with ⟨sh', dC⟩
  dsimp only at hSh; subst hSh
  unfold evalSlice at hEval ⊢
  dsimp only at hEval ⊢
  split at hEval
  · rename_i hCond
    simp only [hCond, ↓reduceIte]
    split at hEval
    · rename_i hn
      simp only [hn, ↓reduceDIte]
      cases hEval
      refine ⟨_, rfl, rfl, ?_, ?_⟩
      · intro i; dsimp only; split <;> exact hFpO _
      · intro i; dsimp only; split <;> exact hFpC _
    · cases hEval
  · cases hEval

private theorem concatLookup_mem {α : Type} (axis : Nat)
    (ts : List (TensorVal α)) (coord : Nat) (t : TensorVal α) (loc : Nat)
    (h : concatLookup axis ts coord = some (t, loc)) : t ∈ ts := by
  induction ts generalizing coord with
  | nil => cases h
  | cons a rest ih =>
    unfold concatLookup at h
    dsimp only at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih _ h)

private theorem evalConcat_sameShape {axis : Nat}
    {xsO xsC : List (TensorVal CoreQuantScalar)} {yO : TensorVal CoreQuantScalar}
    (hSh : xsO.map (·.shape) = xsC.map (·.shape))
    (hFpO : ∀ t ∈ xsO, IsFp16Val t) (hFpC : ∀ t ∈ xsC, IsFp16Val t)
    (hEval : evalConcat axis xsO = some yO) :
    ∃ yC, evalConcat axis xsC = some yC ∧ yO.shape = yC.shape ∧
      IsFp16Val yO ∧ IsFp16Val yC := by
  cases xsO with
  | nil => cases hEval
  | cons aO restO =>
    cases xsC with
    | nil => cases hSh
    | cons aC restC =>
      rcases aO with ⟨sh0, dO0⟩; rcases aC with ⟨sh0', dC0⟩
      have hHeadSh : sh0 = sh0' := (List.cons.inj hSh).1
      subst hHeadSh
      have hAllCompat : ∀ f : List Nat → Bool,
          (TensorVal.mk sh0 dO0 :: restO).all (fun t => f t.shape) =
          (TensorVal.mk sh0 dC0 :: restC).all (fun t => f t.shape) := by
        intro f
        have h0 := congrArg (List.all · f) hSh
        simp only [List.all_map] at h0
        exact h0
      have hFoldSum :
          (TensorVal.mk sh0 dO0 :: restO).foldl (fun acc t => acc + t.shape.getD axis 0) 0 =
          (TensorVal.mk sh0 dC0 :: restC).foldl (fun acc t => acc + t.shape.getD axis 0) 0 := by
        have hGen : ∀ (init : Nat) (l1 l2 : List (TensorVal CoreQuantScalar)),
            l1.map (·.shape) = l2.map (·.shape) →
            l1.foldl (fun acc t => acc + t.shape.getD axis 0) init =
            l2.foldl (fun acc t => acc + t.shape.getD axis 0) init := by
          intro init l1; induction l1 generalizing init with
          | nil => intro l2 hm; cases l2 with | nil => rfl | cons _ _ => cases hm
          | cons x1 r1 ih =>
            intro l2 hm; cases l2 with
            | nil => cases hm
            | cons x2 r2 =>
              obtain ⟨hx, hr⟩ := List.cons.inj hm
              simp only [List.foldl_cons, hx]
              exact ih _ r2 hr
        exact hGen 0 _ _ hSh
      unfold evalConcat at hEval ⊢
      dsimp only at hEval ⊢
      split at hEval
      · cases hEval
      · rename_i hAxisOk
        rw [ite_eq_else hAxisOk]
        have hCompatEq := hAllCompat (fun sh =>
          sh.length == sh0.length && sh.all (· > 0) &&
          (List.range sh0.length).all fun i => i == axis || sh.getD i 0 == sh0.getD i 0)
        rw [hCompatEq] at hEval
        split at hEval
        · cases hEval
        · rename_i hCompOk
          rw [ite_eq_else hCompOk]
          split at hEval
          · rename_i hn0
            simp only [hn0, ↓reduceDIte]
            cases hEval
            refine ⟨_, rfl, by rw [hFoldSum], ?_, ?_⟩
            · intro i; dsimp only
              split
              · rename_i t _ hLu
                have hMem := concatLookup_mem axis (TensorVal.mk sh0 dO0 :: restO) _ _ _ hLu
                split
                · exact hFpO t hMem _
                · exact hFpO ⟨sh0, dO0⟩ List.mem_cons_self _
              · exact hFpO ⟨sh0, dO0⟩ List.mem_cons_self _
            · intro i; dsimp only
              split
              · rename_i t _ hLu
                have hMem := concatLookup_mem axis (TensorVal.mk sh0 dC0 :: restC) _ _ _ hLu
                split
                · exact hFpC t hMem _
                · exact hFpC ⟨sh0, dC0⟩ List.mem_cons_self _
              · exact hFpC ⟨sh0, dC0⟩ List.mem_cons_self _
          · cases hEval

private theorem evalCoreUnaryVal_sameShape {uop : ElemUnaryOp}
    {xO xC yO : TensorVal UInt16} {outTy : TensorType}
    (hSh : xO.shape = xC.shape)
    (hEval : evalCoreUnaryVal uop xO outTy = some [yO]) :
    ∃ yC, evalCoreUnaryVal uop xC outTy = some [yC] ∧ yO.shape = yC.shape := by
  rcases xO with ⟨sh, dO⟩; rcases xC with ⟨sh', dC⟩
  dsimp only at hSh; subst hSh
  unfold evalCoreUnaryVal at hEval ⊢
  dsimp only at hEval ⊢
  split at hEval
  · cases hEval
  · rename_i hDt; rw [ite_eq_else hDt]
    split at hEval
    · cases hEval
    · rename_i outD hOut
      split at hEval
      · rename_i hsh
        simp only [hsh, ↓reduceDIte]
        have hShL : ∀ (sh : List Nat) (d : TensorDims) (hd : logicalToDims? sh = some d)
            (t : Tensor UInt16 d), (tensorToTensorValLogical sh d hd t).shape = sh :=
          fun _ _ _ _ => rfl
        cases hC : coreUnaryToDagOp? uop with
        | some dagOp => rw [hC] at hEval; cases hEval; exact ⟨_, rfl, by rw [hShL, hShL]⟩
        | none =>
          rw [hC] at hEval
          cases uop <;> try cases hEval
          · cases h1 : extractNeActOp? (.lut .log2) with
            | none => rw [h1] at hEval; cases hEval
            | some _ => rw [h1] at hEval; cases hEval; exact ⟨_, rfl, by rw [hShL, hShL]⟩
          · cases h1 : extractNeActOp? (.lut .exp) with
            | none => rw [h1] at hEval; cases hEval
            | some _ =>
              cases h2 : extractNeActOp? (.lut .log2) with
              | none => rw [h1, h2] at hEval; cases hEval
              | some _ => rw [h1, h2] at hEval; cases hEval; exact ⟨_, rfl, by rw [hShL, hShL]⟩
      · cases hEval

private theorem evalCoreBinaryVal_sameShape {bop : ElemBinaryOp}
    {xO zO xC zC yO : TensorVal UInt16} {outTy : TensorType}
    (hShX : xO.shape = xC.shape) (hShZ : zO.shape = zC.shape)
    (hEval : evalCoreBinaryVal bop xO zO outTy = some [yO]) :
    ∃ yC, evalCoreBinaryVal bop xC zC outTy = some [yC] ∧ yO.shape = yC.shape := by
  rcases xO with ⟨shX, dXO⟩; rcases xC with ⟨shX', dXC⟩
  rcases zO with ⟨shZ, dZO⟩; rcases zC with ⟨shZ', dZC⟩
  dsimp only at hShX hShZ; subst hShX; subst hShZ
  unfold evalCoreBinaryVal at hEval ⊢
  dsimp only at hEval ⊢
  split at hEval
  · cases hEval
  · rename_i hDt; rw [ite_eq_else hDt]
    split at hEval
    · cases hEval
    · rename_i hRank; rw [ite_eq_else hRank]
      split at hEval
      · cases hEval
      · rename_i outD hOut
        cases hAlX : alignToLogical? shX outTy.shape.toList with
        | none => simp [hAlX] at hEval
        | some dx =>
          cases hAlZ : alignToLogical? shZ outTy.shape.toList with
          | none => simp [hAlX, hAlZ] at hEval
          | some dz =>
            simp only [hAlX, hAlZ] at hEval
            split at hEval
            · rename_i hSp
              split at hEval
              · rename_i hBc
                dsimp only
                rw [dite_eq_left hSp, dite_eq_left hBc]
                cases hPe : coreBinaryToPeBinOp? bop with
                | some _ => rw [hPe] at hEval; cases hEval; exact ⟨_, rfl, rfl⟩
                | none =>
                  rw [hPe] at hEval
                  cases hInv : extractNeActOp? (.lut .inverse) with
                  | none => rw [hInv] at hEval; cases hEval
                  | some _ => rw [hInv] at hEval; cases hEval; exact ⟨_, rfl, rfl⟩
              · cases hEval
            · cases hEval

private theorem onnxLut_to_coreLut_sameShape {act : NeActSpec}
    {xO xC yO : TensorVal UInt16} {outTy : TensorType}
    (hSh : xO.shape = xC.shape)
    (hEval : onnxCoreEvalCompute (.lut act) [xO] [outTy] = some [yO]) :
    ∃ yC, coreFp16EvalCompute (.lut act) [xC] [outTy] = some [yC] ∧ yO.shape = yC.shape := by
  rcases xO with ⟨sh, dO⟩; rcases xC with ⟨sh', dC⟩
  dsimp only at hSh; subst hSh
  unfold onnxCoreEvalCompute at hEval
  unfold coreFp16EvalCompute
  dsimp only at hEval ⊢
  split at hEval
  · cases hEval
  · rename_i hDt; rw [ite_eq_else hDt]
    split at hEval
    · rename_i actOp outD hExt hOut
      split
      · rename_i actOp' outD' hExt' hOut'
        have hEqA : actOp' = actOp := by simp [hExt] at hExt'; exact hExt'.symm
        have hEqD : outD' = outD := by simp [hOut] at hOut'; exact hOut'.symm
        subst hEqA; subst hEqD
        split at hEval
        · rename_i hsh
          simp only [hsh, ↓reduceDIte]
          cases hEval
          exact ⟨_, rfl, rfl⟩
        · cases hEval
      · simp_all
    · cases hEval

private theorem evalCorePoolVal_sameShape {kind : PoolKind} {kh kw sh sw : Nat}
    {pad : PoolPad} {excl : Bool}
    {xO xC yO : TensorVal UInt16} {outTy : TensorType}
    (hSh : xO.shape = xC.shape)
    (hEval : evalCorePoolVal kind kh kw sh sw pad excl xO outTy = some [yO]) :
    ∃ yC, evalCorePoolVal kind kh kw sh sw pad excl xC outTy = some [yC] ∧ yO.shape = yC.shape := by
  rcases xO with ⟨xSh, dO⟩; rcases xC with ⟨xSh', dC⟩
  dsimp only at hSh; subst hSh
  unfold evalCorePoolVal at hEval ⊢
  dsimp only at hEval ⊢
  split at hEval
  · cases hEval
  · rename_i hDt; rw [ite_eq_else hDt]
    cases h1 : parseDims4DList? xSh with
    | none => simp [h1] at hEval
    | some inD =>
      cases h2 : parseDims4D? outTy.shape with
      | none => simp [h1, h2] at hEval
      | some outD =>
        simp only [h1, h2] at hEval ⊢
        split at hEval
        · rename_i hx; simp only [hx, ↓reduceDIte]
          cases hR : resolvePoolBackend {
              target := .h16, op := kind, dims := inD,
              kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl } with
          | error _ => simp only [hR] at hEval; cases hEval
          | ok res =>
            rcases res with ⟨bk, gh, gw⟩
            simp only [hR] at hEval ⊢
            split at hEval
            · rename_i hDimOk; rw [ite_eq_then hDimOk]
              cases bk with
              | pePool =>
                dsimp only at hEval ⊢
                split at hEval
                · rename_i hc; rw [ite_eq_then hc]
                  have h1 := (List.cons.inj (Option.some.inj hEval)).1
                  have hShT : ∀ (d : TensorDims) (t : Tensor UInt16 d),
                      (tensorToTensorVal d t).shape = [1, d.c, d.h, d.w] := fun _ _ => rfl
                  exact ⟨_, rfl, by rw [← h1, hShT, hShT]⟩
                · cases hEval
              | nePool =>
                cases kind <;> (
                  dsimp only at hEval ⊢
                  split at hEval
                  · rename_i hc; rw [ite_eq_then hc]
                    have h1 := (List.cons.inj (Option.some.inj hEval)).1
                    have hShT : ∀ (d : TensorDims) (t : Tensor UInt16 d),
                        (tensorToTensorVal d t).shape = [1, d.c, d.h, d.w] := fun _ _ => rfl
                    exact ⟨_, rfl, by rw [← h1, hShT, hShT]⟩
                  · cases hEval)
              | peReduceGlobal =>
                dsimp only at hEval ⊢
                split at hEval
                · rename_i hc; rw [ite_eq_then hc]
                  have h1 := (List.cons.inj (Option.some.inj hEval)).1
                  have hShT : ∀ (d : TensorDims) (t : Tensor UInt16 d),
                      (tensorToTensorVal d t).shape = [1, d.c, d.h, d.w] := fun _ _ => rfl
                  exact ⟨_, rfl, by rw [← h1, hShT, hShT]⟩
                · cases hEval
            · cases hEval
        · cases hEval

private theorem evalCoreReduceTensor_sameShape {op : ReduceOp} {rc rh rw : Bool}
    {eps : UInt16} {inD outD : TensorDims} {txO txC : Tensor UInt16 inD} {tO : Tensor UInt16 outD}
    (hEval : evalCoreReduceTensor? op rc rh rw eps inD outD txO = some tO) :
    ∃ tC, evalCoreReduceTensor? op rc rh rw eps inD outD txC = some tC := by
  unfold evalCoreReduceTensor? at hEval ⊢
  dsimp only at hEval ⊢
  by_cases h1 : (outD.c != (if rc then 1 else inD.c) || outD.h != (if rh then 1 else inD.h) || outD.w != (if rw then 1 else inD.w)) = true
  · rw [ite_eq_then h1] at hEval; cases hEval
  · rw [ite_eq_else h1] at hEval ⊢
    by_cases h2 : (rw || inD.w == 1) = true
    · rw [ite_eq_then h2] at hEval ⊢
      by_cases h3 : (inD.c <= 65535 && inD.h <= 65535 && inD.w <= 65535 &&
          (!op.usesEps || (Vane.Float16.f16IsFinite eps && !((eps &&& 0x8000) != 0 && (eps &&& 0x7fff) != 0)))) = true
      · rw [ite_eq_then h3]; exact ⟨_, rfl⟩
      · rw [ite_eq_else h3] at hEval; cases hEval
    · rw [ite_eq_else h2] at hEval ⊢
      by_cases h3 : (rc && !rh && !rw && inD.w > 1) = true
      · rw [ite_eq_then h3] at hEval ⊢
        by_cases h4 : op.isNeChannelSupported = true
        · rw [ite_eq_then h4] at hEval ⊢
          cases op with
          | max | min | sum =>
            dsimp only at hEval ⊢
            by_cases h5 : inD.c ≤ 65535
            · rw [ite_eq_then h5]; exact ⟨_, rfl⟩
            · rw [ite_eq_else h5] at hEval; cases hEval
          | mean =>
            dsimp only at hEval ⊢
            by_cases h5 : inD.c ≤ 16384
            · rw [ite_eq_then h5] at hEval ⊢
              dsimp only at hEval ⊢
              by_cases h6 : inD.c ≤ 65535
              · rw [ite_eq_then h6]; exact ⟨_, rfl⟩
              · rw [ite_eq_else h6] at hEval; cases hEval
            · rw [ite_eq_else h5] at hEval; cases hEval
          | _ => dsimp only at hEval; cases hEval
        · rw [ite_eq_else h4] at hEval ⊢
          by_cases h5 : inD.c ≤ 65535
          · rw [ite_eq_then h5] at hEval ⊢
            cases op with
            | rsqrtMeanSquare | rsqrtSumSquare =>
              dsimp only at hEval ⊢
              split at hEval
              · cases hEval
              · rename_i h6; rw [ite_eq_else h6]
                cases hA : extractNeActOp? (.lut (.rsqrt 0.0)) with
                | none => rw [hA] at hEval; cases hEval
                | some _ => exact ⟨_, rfl⟩
            | sumSquare => dsimp only at hEval ⊢; exact ⟨_, rfl⟩
            | l2 =>
              dsimp only at hEval ⊢
              cases hA : extractNeActOp? (.lut .sqrt) with
              | none => rw [hA] at hEval; cases hEval
              | some _ => exact ⟨_, rfl⟩
            | invSum =>
              dsimp only at hEval ⊢
              cases hA : extractNeActOp? (.lut .inverse) with
              | none => rw [hA] at hEval; cases hEval
              | some _ => exact ⟨_, rfl⟩
            | _ => dsimp only at hEval; cases hEval
          · rw [ite_eq_else h5] at hEval; cases hEval
      · rw [ite_eq_else h3] at hEval; cases hEval

private theorem evalCoreReduceVal_sameShape {op : ReduceOp} {axes : Array Nat}
    {keepDims : Bool} {eps : UInt16}
    {xO xC yO : TensorVal UInt16} {outTy : TensorType}
    (hSh : xO.shape = xC.shape)
    (hEval : evalCoreReduceVal op axes keepDims eps xO outTy = some [yO]) :
    ∃ yC, evalCoreReduceVal op axes keepDims eps xC outTy = some [yC] ∧ yO.shape = yC.shape := by
  rcases xO with ⟨sh, dO⟩; rcases xC with ⟨sh', dC⟩
  dsimp only at hSh; subst hSh
  unfold evalCoreReduceVal at hEval ⊢
  dsimp only at hEval ⊢
  split at hEval
  · cases hEval
  · rename_i h1; rw [ite_eq_else h1]
    split at hEval
    · rename_i inD outD rc rh rw hIn hOut hAx
      split at hEval
      · rename_i hExp
        simp only [Option.map_eq_some_iff] at hEval
        rcases hEval with ⟨tO, htO, hCons⟩
        obtain ⟨tC, htC⟩ := evalCoreReduceTensor_sameShape
          (txC := tensorValToTensorLogical inD ⟨sh, dC⟩ hIn) htO
        rw [ite_eq_then hExp, htC]
        cases hCons
        exact ⟨_, rfl, rfl⟩
      · cases hEval
    · cases hEval

private theorem evalCoreMatmulVal_sameShape {trA trB : Bool} {scaleBits : UInt16}
    {aO bO aC bC yO : TensorVal UInt16} {outTy : TensorType}
    (hShA : aO.shape = aC.shape) (hShB : bO.shape = bC.shape)
    (hEval : evalCoreMatmulVal trA trB scaleBits aO bO outTy = some [yO]) :
    ∃ yC, evalCoreMatmulVal trA trB scaleBits aC bC outTy = some [yC] ∧ yO.shape = yC.shape := by
  rcases aO with ⟨shA, dAO⟩; rcases aC with ⟨shA', dAC⟩
  rcases bO with ⟨shB, dBO⟩; rcases bC with ⟨shB', dBC⟩
  dsimp only at hShA hShB; subst hShA; subst hShB
  unfold evalCoreMatmulVal at hEval ⊢
  dsimp only at hEval ⊢
  split at hEval
  · cases hEval
  · rename_i hDt; rw [ite_eq_else hDt]
    split at hEval
    · rename_i aD bD outD hA hB hOut
      cases hM : parseCoreMatmulModeLogical? trA trB scaleBits shA shB outTy.shape.toList aD bD outD with
      | none => simp only [hM] at hEval; cases hEval
      | some mm =>
        rcases mm with ⟨is4D, hds, m, k, n⟩
        simp only [hM] at hEval ⊢
        have hShL : ∀ (sh : List Nat) (d : TensorDims) (hd : logicalToDims? sh = some d)
            (t : Tensor UInt16 d), (tensorToTensorValLogical sh d hd t).shape = sh :=
          fun _ _ _ _ => rfl
        cases hEval; exact ⟨_, rfl, by rw [hShL, hShL]⟩
    · cases hEval

private theorem evalCoreConvVal_sameShape {kh kw sy sx : Nat} {pads : Array Nat}
    {groups : Nat} {act : Vane.Conv.ConvActivation}
    {xO xC w yO : TensorVal UInt16} {b? : Option (TensorVal UInt16)} {outTy : TensorType}
    (hShX : xO.shape = xC.shape)
    (hEval : evalCoreConvVal kh kw sy sx pads groups act xO w b? outTy = some [yO]) :
    ∃ yC, evalCoreConvVal kh kw sy sx pads groups act xC w b? outTy = some [yC] ∧
      yO.shape = yC.shape := by
  rcases xO with ⟨shX, dXO⟩; rcases xC with ⟨shX', dXC⟩
  dsimp only at hShX; subst hShX
  unfold evalCoreConvVal at hEval ⊢
  dsimp only at hEval ⊢
  split at hEval
  · cases hEval
  · rename_i h1; rw [ite_eq_else h1]
    split at hEval
    · rename_i inD outD actDesc hIn hOut hAct
      cases hG : checkCoreConvGeom? inD outD kh kw sy sx pads groups with
      | none => rw [hG] at hEval; cases hEval
      | some pr =>
        rcases pr with ⟨pt, pl, isDw⟩
        rw [hG] at hEval
        dsimp only at hEval ⊢
        by_cases hWB : coreConvWBShapeOk w b? inD.c outD.c kh kw isDw = true
        · rw [ite_eq_then hWB] at hEval ⊢
          cases hEB : effectiveConvBias? outD.c
              (b?.map fun b => Array.ofFn (n := outD.c) fun i =>
                if hi : i.val < shapeProd b.shape then b.data ⟨i.val, hi⟩ else 0x0000) actDesc with
          | none => simp [hEB] at hEval
          | some effB =>
            simp only [hEB] at hEval ⊢
            have hShL : ∀ (sh : List Nat) (d : TensorDims) (hd : logicalToDims? sh = some d)
                (t : Tensor UInt16 d), (tensorToTensorValLogical sh d hd t).shape = sh :=
              fun _ _ _ _ => rfl
            cases hEval; exact ⟨_, rfl, by rw [hShL, hShL]⟩
        · rw [ite_eq_else hWB] at hEval; cases hEval
    · cases hEval

private theorem ite_none_else_eq {α : Type} {c : Bool} {f : Option α} {x : α}
    (h : (if c = true then none else f) = some x) : f = some x := by
  cases c with
  | true => cases h
  | false => exact h

private theorem ite_none_else_exists {α : Type} {c : Bool} {f1 f2 : Option α} {x : α}
    (h : (if c = true then none else f1) = some x)
    (hElse : f1 = some x → ∃ z, f2 = some z) :
    ∃ z, (if c = true then none else f2) = some z := by
  cases c with
  | true => cases h
  | false => exact hElse h

private theorem evalNeConvQuantTensor_sameShape {inD outD : TensorDims} {kh kw pt pl : Nat}
    {qW : QuantConvWeights} {bWords? : Option (Array UInt16)} {act : ConvActDesc}
    {txO txC : Tensor UInt16 inD} {tO : Tensor UInt16 outD}
    (h : evalNeConvQuantTensor inD outD kh kw pt pl qW bWords? act txO = some tO) :
    ∃ tC, evalNeConvQuantTensor inD outD kh kw pt pl qW bWords? act txC = some tC := by
  unfold evalNeConvQuantTensor at h ⊢
  cases qW with
  | pal _ _ _ => cases h; exact ⟨_, rfl⟩
  | int _ _ _ _ _ _ =>
    dsimp only at h ⊢
    cases bWords? with
    | none => cases h; exact ⟨_, rfl⟩
    | some b =>
      dsimp only at h ⊢
      split
      · rename_i hF; rw [hF] at h; cases h
      · exact ⟨_, rfl⟩

private theorem evalCoreConvQuantOutTensor_sameShape {kh kw pt pl : Nat} {act : ConvActDesc}
    {inD outD : TensorDims} {txO txC : Tensor UInt16 inD} {w : TensorVal CoreQuantScalar}
    {bWords? : Option (Array UInt16)} {tO : Tensor UInt16 outD}
    (hEval : evalCoreConvQuantOutTensor? kh kw pt pl act inD outD txO w bWords? = some tO) :
    ∃ tC, evalCoreConvQuantOutTensor? kh kw pt pl act inD outD txC w bWords? = some tC := by
  unfold evalCoreConvQuantOutTensor? at hEval ⊢
  apply ite_none_else_exists hEval
  intro h1
  by_cases hPos : 0 < shapeProd w.shape
  · rw [dite_eq_left hPos] at h1 ⊢
    cases hw0 : w.data ⟨0, hPos⟩ with
    | fp16 _ => rw [hw0] at h1; cases h1
    | quantPal _ _ _ => rw [hw0] at h1; cases h1
    | quantInt _ _ _ _ _ _ => rw [hw0] at h1; cases h1
    | deqPal wWidth c v =>
      rw [hw0] at h1; dsimp only at h1 ⊢
      exact ite_none_else_exists h1 (fun _ => ⟨_, rfl⟩)
    | deqInt wKind c zp0? sc scalePexp fbs? =>
      rw [hw0] at h1; dsimp only at h1 ⊢
      exact ite_none_else_exists h1 (fun h2 => evalNeConvQuantTensor_sameShape h2)
  · rw [dite_eq_right hPos] at h1; cases h1

private theorem evalCoreConvQuantVal_sameShape {kh kw sy sx : Nat} {pads : Array Nat}
    {groups : Nat} {act : Vane.Conv.ConvActivation}
    {xO xC : TensorVal UInt16} {w : TensorVal CoreQuantScalar}
    {b? : Option (TensorVal UInt16)} {outTy : TensorType} {yO : TensorVal CoreQuantScalar}
    (hShX : xO.shape = xC.shape)
    (hEval : evalCoreConvQuantVal kh kw sy sx pads groups act xO w b? outTy = some [yO]) :
    ∃ yC, evalCoreConvQuantVal kh kw sy sx pads groups act xC w b? outTy = some [yC] ∧
      yO.shape = yC.shape ∧ IsFp16Val yO ∧ IsFp16Val yC := by
  rcases xO with ⟨shX, dXO⟩; rcases xC with ⟨shX', dXC⟩
  dsimp only at hShX; subst hShX
  unfold evalCoreConvQuantVal at hEval ⊢
  dsimp only at hEval ⊢
  split at hEval
  · cases hEval
  · rename_i h1; rw [ite_eq_else h1]
    split at hEval
    · rename_i inD outD actDesc hIn hOut hAct
      cases hG : checkCoreConvGeom? inD outD kh kw 1 1 pads 1 with
      | none => rw [hG] at hEval; cases hEval
      | some pr =>
        rcases pr with ⟨pt, pl, isDw⟩
        cases isDw with
        | true => rw [hG] at hEval; cases hEval
        | false =>
          rw [hG] at hEval; dsimp only at hEval ⊢
          cases b? with
          | none =>
            dsimp only at hEval ⊢
            split at hEval
            · rename_i hWB; rw [ite_eq_then hWB]
              simp only [Option.map_eq_some_iff] at hEval
              rcases hEval with ⟨tO, htO, hCons⟩
              obtain ⟨tC, htC⟩ := evalCoreConvQuantOutTensor_sameShape
                (txC := tensorValToTensorLogical inD ⟨shX, dXC⟩ hIn) htO
              rw [htC]; cases hCons
              exact ⟨_, rfl, rfl, isFp16Val_liftFp16Tensor _, isFp16Val_liftFp16Tensor _⟩
            · cases hEval
          | some b =>
            dsimp only at hEval ⊢
            split at hEval
            · rename_i hWB; rw [ite_eq_then hWB]
              simp only [Option.map_eq_some_iff] at hEval
              rcases hEval with ⟨tO, htO, hCons⟩
              obtain ⟨tC, htC⟩ := evalCoreConvQuantOutTensor_sameShape
                (txC := tensorValToTensorLogical inD ⟨shX, dXC⟩ hIn) htO
              rw [htC]; cases hCons
              exact ⟨_, rfl, rfl, isFp16Val_liftFp16Tensor _, isFp16Val_liftFp16Tensor _⟩
            · cases hEval
    · cases hEval

/-- Shape, fp16-tag, and constant-equality invariant linking `onnxCoreQuantSem` and
    `coreFp16QuantSem` environments along any `extractCoreDagNodes`-accepted graph. -/
def SameShapeAndConst (envS : CoreShapeEnv) (cEnv : CoreConstEnv) (qEnv : CoreQuantEnv)
    (envO envC : Env CoreQuantScalar) : Prop :=
  ∀ v,
    (envO v = none ∧ envC v = none) ∨
    ∃ tO tC, envO v = some tO ∧ envC v = some tC ∧
      tO.shape = tC.shape ∧
      ((lookupLogicalShape envS v).isSome = true → IsFp16Val tO ∧ IsFp16Val tC) ∧
      (((lookupCoreConst cEnv v).isSome = true ∨ (lookupCoreQuant qEnv v).isSome = true) → tO = tC)

private theorem sameShapeAndConst_lookup {envS : CoreShapeEnv} {cEnv : CoreConstEnv}
    {qEnv : CoreQuantEnv} {envO envC : Env CoreQuantScalar}
    (hInv : SameShapeAndConst envS cEnv qEnv envO envC) {v : ValueId} {tO : TensorVal CoreQuantScalar}
    (hO : envO v = some tO) :
    ∃ tC, envC v = some tC ∧ tO.shape = tC.shape ∧
      ((lookupLogicalShape envS v).isSome = true → IsFp16Val tO ∧ IsFp16Val tC) ∧
      (((lookupCoreConst cEnv v).isSome = true ∨ (lookupCoreQuant qEnv v).isSome = true) → tO = tC) := by
  rcases hInv v with ⟨hN, _⟩ | ⟨tO', tC, hO', hC, hSh, hFp, hEq⟩
  · rw [hN] at hO; cases hO
  · rw [hO] at hO'; cases hO'; exact ⟨tC, hC, hSh, hFp, hEq⟩

private theorem sameShapeAndConst_set_fp16 {envS : CoreShapeEnv} {cEnv : CoreConstEnv}
    {qEnv : CoreQuantEnv} {envO envC : Env CoreQuantScalar}
    (hInv : SameShapeAndConst envS cEnv qEnv envO envC)
    {outId : ValueId} {outLog : List Nat} {outD : TensorDims}
    {yO yC : TensorVal CoreQuantScalar}
    (hFreshC : (lookupCoreConst cEnv outId).isSome = false)
    (hFreshQ : (lookupCoreQuant qEnv outId).isSome = false)
    (hSh : yO.shape = yC.shape) (hFpO : IsFp16Val yO) (hFpC : IsFp16Val yC) :
    SameShapeAndConst ((outId, outLog, outD) :: envS) cEnv qEnv
      (Env.set envO outId yO) (Env.set envC outId yC) := by
  intro v
  by_cases hEq : v = outId
  · subst hEq
    refine Or.inr ⟨yO, yC, by simp [Env.set], by simp [Env.set], hSh, fun _ => ⟨hFpO, hFpC⟩, fun h => ?_⟩
    rcases h with hc | hq
    · rw [hFreshC] at hc; cases hc
    · rw [hFreshQ] at hq; cases hq
  · have hNe : (outId == v) = false := beq_false_of_ne (Ne.symm hEq)
    rcases hInv v with ⟨hNO, hNC⟩ | ⟨tO, tC, hO, hC, hS, hF, hE⟩
    · exact Or.inl ⟨by simp [Env.set, hEq, hNO], by simp [Env.set, hEq, hNC]⟩
    · refine Or.inr ⟨tO, tC, by simp [Env.set, hEq, hO], by simp [Env.set, hEq, hC], hS, ?_, hE⟩
      intro hl; unfold lookupLogicalShape at hl; rw [hNe] at hl; exact hF hl

private theorem sameShapeAndConst_set_eq {envS : CoreShapeEnv} {cEnv : CoreConstEnv}
    {qEnv : CoreQuantEnv} {envO envC : Env CoreQuantScalar}
    (hInv : SameShapeAndConst envS cEnv qEnv envO envC)
    {outId : ValueId} {y : TensorVal CoreQuantScalar}
    {cEnv' : CoreConstEnv} {qEnv' : CoreQuantEnv}
    (hFreshS : (lookupLogicalShape envS outId).isSome = false)
    (hC' : ∀ v, v ≠ outId → (lookupCoreConst cEnv' v).isSome = (lookupCoreConst cEnv v).isSome)
    (hQ' : ∀ v, v ≠ outId → (lookupCoreQuant qEnv' v).isSome = (lookupCoreQuant qEnv v).isSome) :
    SameShapeAndConst envS cEnv' qEnv' (Env.set envO outId y) (Env.set envC outId y) := by
  intro v
  by_cases hEq : v = outId
  · subst hEq
    refine Or.inr ⟨y, y, by simp [Env.set], by simp [Env.set], rfl, fun hl => ?_, fun _ => rfl⟩
    rw [hFreshS] at hl; cases hl
  · rcases hInv v with ⟨hNO, hNC⟩ | ⟨tO, tC, hO, hC, hS, hF, hE⟩
    · exact Or.inl ⟨by simp [Env.set, hEq, hNO], by simp [Env.set, hEq, hNC]⟩
    · refine Or.inr ⟨tO, tC, by simp [Env.set, hEq, hO], by simp [Env.set, hEq, hC], hS, hF, ?_⟩
      rw [hC' v hEq, hQ' v hEq]; exact hE

private theorem lookupAll_sameShape_fp16 {envS : CoreShapeEnv} {cEnv : CoreConstEnv}
    {qEnv : CoreQuantEnv} {envO envC : Env CoreQuantScalar}
    (hInv : SameShapeAndConst envS cEnv qEnv envO envC)
    {ids : List ValueId} {tsO : List (TensorVal CoreQuantScalar)}
    (hAllS : ∀ v ∈ ids, (lookupLogicalShape envS v).isSome = true)
    (hLu : lookupAll envO ids = some tsO) :
    ∃ tsC, lookupAll envC ids = some tsC ∧
      tsO.map (·.shape) = tsC.map (·.shape) ∧
      (∀ t ∈ tsO, IsFp16Val t) ∧ (∀ t ∈ tsC, IsFp16Val t) := by
  induction ids generalizing tsO with
  | nil =>
    unfold lookupAll at hLu; cases hLu
    exact ⟨[], rfl, rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | cons v rest ih =>
    unfold lookupAll at hLu ⊢
    cases hv : envO v with
    | none => rw [hv] at hLu; cases hLu
    | some tO =>
      rw [hv] at hLu
      cases hr : lookupAll envO rest with
      | none => rw [hr] at hLu; cases hLu
      | some restO =>
        rw [hr] at hLu; cases hLu
        obtain ⟨tC, htC, hSh, hFp, _⟩ := sameShapeAndConst_lookup hInv hv
        obtain ⟨hFpO, hFpC⟩ := hFp (hAllS v List.mem_cons_self)
        obtain ⟨restC, hRestC, hRestSh, hRFpO, hRFpC⟩ :=
          ih (fun u hu => hAllS u (List.mem_cons_of_mem _ hu)) hr
        rw [htC, hRestC]
        refine ⟨tC :: restC, rfl, by simp [hSh, hRestSh], ?_, ?_⟩
        · intro t ht; rcases List.mem_cons.mp ht with rfl | hm; exact hFpO; exact hRFpO t hm
        · intro t ht; rcases List.mem_cons.mp ht with rfl | hm; exact hFpC; exact hRFpC t hm

private theorem lookupLogicalShapeList_mem {envS : CoreShapeEnv} {ids : List ValueId}
    {ps : List (List Nat × TensorDims)}
    (h : lookupLogicalShapeList envS ids = some ps) :
    ∀ v ∈ ids, (lookupLogicalShape envS v).isSome = true := by
  induction ids generalizing ps with
  | nil => intro _ hm; cases hm
  | cons v rest ih =>
    unfold lookupLogicalShapeList at h
    cases hv : lookupLogicalShape envS v with
    | none => rw [hv] at h; cases h
    | some p =>
      cases hr : lookupLogicalShapeList envS rest with
      | none => rw [hv, hr] at h; cases h
      | some rs =>
        rw [hv, hr] at h; cases h
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hm
        · simp [hv]
        · exact ih hr u hm

private theorem evalNode_single_elim {α : Type} {sem : OpSemantics CoreOp α}
    {env env' : Env α} {nd : IRNode CoreOp} {outId : ValueId} {outTy : TensorType}
    (hOut : nd.outputs.toList = [(outId, outTy)])
    (hEval : evalNode sem env nd = some env') :
    ∃ ins y, lookupAll env nd.inputs.toList = some ins ∧
      sem.evalOp nd.op ins [outTy] = some [y] ∧
      y.shape = outTy.shape.toList ∧
      env' = Env.set env outId y := by
  unfold evalNode at hEval
  cases hIn : lookupAll env nd.inputs.toList with
  | none => rw [hIn] at hEval; cases hEval
  | some ins =>
    rw [hIn] at hEval; dsimp only at hEval
    have hMap : nd.outputs.toList.map Prod.snd = [outTy] := by rw [hOut]; rfl
    rw [hMap] at hEval
    cases hOp : sem.evalOp nd.op ins [outTy] with
    | none => rw [hOp] at hEval; cases hEval
    | some ys =>
      rw [hOp] at hEval; dsimp only at hEval
      have hLen := sem.evalOp_len nd.op ins [outTy] ys hOp
      cases ys with
      | nil => cases hLen
      | cons y rest =>
        cases rest with
        | cons _ _ => cases hLen
        | nil =>
          rw [hOut] at hEval
          simp only [shapesMatch, Bool.and_true] at hEval
          split at hEval
          · rename_i hSh
            simp only [bindOutputs, Option.some.injEq] at hEval
            exact ⟨ins, y, rfl, hOp, beq_iff_eq.mp hSh, hEval.symm⟩
          · cases hEval

private theorem evalNode_single_intro {α : Type} {sem : OpSemantics CoreOp α}
    {env : Env α} {nd : IRNode CoreOp} {outId : ValueId} {outTy : TensorType}
    {ins : List (TensorVal α)} {y : TensorVal α}
    (hOut : nd.outputs.toList = [(outId, outTy)])
    (hIn : lookupAll env nd.inputs.toList = some ins)
    (hOp : sem.evalOp nd.op ins [outTy] = some [y])
    (hSh : y.shape = outTy.shape.toList) :
    evalNode sem env nd = some (Env.set env outId y) := by
  unfold evalNode
  rw [hIn]; dsimp only
  have hMap : nd.outputs.toList.map Prod.snd = [outTy] := by rw [hOut]; rfl
  rw [hMap, hOp]; dsimp only; rw [hOut]
  simp only [shapesMatch, hSh, beq_self_eq_true, Bool.and_true, ↓reduceIte, bindOutputs]

private theorem evalNodes_lookup_single {α : Type} {env : Env α} {v : ValueId}
    {ins : List (TensorVal α)} (h : lookupAll env [v] = some ins) :
    ∃ t, env v = some t ∧ ins = [t] := by
  unfold lookupAll at h
  cases hv : env v with
  | none => rw [hv] at h; cases h
  | some t => rw [hv] at h; cases h; exact ⟨t, rfl, rfl⟩

private theorem evalNodes_lookup_pair {α : Type} {env : Env α} {v1 v2 : ValueId}
    {ins : List (TensorVal α)} (h : lookupAll env [v1, v2] = some ins) :
    ∃ t1 t2, env v1 = some t1 ∧ env v2 = some t2 ∧ ins = [t1, t2] := by
  unfold lookupAll at h
  cases h1 : env v1 with
  | none => rw [h1] at h; cases h
  | some t1 =>
    rw [h1] at h
    unfold lookupAll at h
    cases h2 : env v2 with
    | none => rw [h2] at h; cases h
    | some t2 => rw [h2] at h; cases h; exact ⟨t1, t2, rfl, rfl, rfl⟩

private theorem evalNodes_lookup_triple {α : Type} {env : Env α} {v1 v2 v3 : ValueId}
    {ins : List (TensorVal α)} (h : lookupAll env [v1, v2, v3] = some ins) :
    ∃ t1 t2 t3, env v1 = some t1 ∧ env v2 = some t2 ∧ env v3 = some t3 ∧ ins = [t1, t2, t3] := by
  unfold lookupAll at h
  cases h1 : env v1 with
  | none => rw [h1] at h; cases h
  | some t1 =>
    rw [h1] at h
    unfold lookupAll at h
    cases h2 : env v2 with
    | none => rw [h2] at h; cases h
    | some t2 =>
      rw [h2] at h
      unfold lookupAll at h
      cases h3 : env v3 with
      | none => rw [h3] at h; cases h
      | some t3 => rw [h3] at h; cases h; exact ⟨t1, t2, t3, rfl, rfl, rfl, rfl⟩

private theorem unliftFp16Tensors_single {t : TensorVal CoreQuantScalar} {tF : TensorVal UInt16}
    (h : unliftFp16Tensor? t = some tF) :
    unliftFp16Tensors? [t] = some [tF] := by
  simp [unliftFp16Tensors?, h]

private theorem unliftFp16Tensors_pair {t1 t2 : TensorVal CoreQuantScalar}
    {t1F t2F : TensorVal UInt16}
    (h1 : unliftFp16Tensor? t1 = some t1F) (h2 : unliftFp16Tensor? t2 = some t2F) :
    unliftFp16Tensors? [t1, t2] = some [t1F, t2F] := by
  simp [unliftFp16Tensors?, h1, h2]

private theorem unliftFp16Tensors_single_elim {t : TensorVal CoreQuantScalar}
    {tsF : List (TensorVal UInt16)} (h : unliftFp16Tensors? [t] = some tsF) :
    ∃ tF, unliftFp16Tensor? t = some tF ∧ tsF = [tF] := by
  unfold unliftFp16Tensors? at h
  cases h1 : unliftFp16Tensor? t with
  | none => rw [h1] at h; cases h
  | some tF => rw [h1] at h; cases h; exact ⟨tF, rfl, rfl⟩

private theorem unliftFp16Tensors_pair_elim {t1 t2 : TensorVal CoreQuantScalar}
    {tsF : List (TensorVal UInt16)} (h : unliftFp16Tensors? [t1, t2] = some tsF) :
    ∃ t1F t2F, unliftFp16Tensor? t1 = some t1F ∧ unliftFp16Tensor? t2 = some t2F ∧
      tsF = [t1F, t2F] := by
  unfold unliftFp16Tensors? at h
  cases h1 : unliftFp16Tensor? t1 with
  | none => rw [h1] at h; cases h
  | some t1F =>
    rw [h1] at h
    unfold unliftFp16Tensors? at h
    cases h2 : unliftFp16Tensor? t2 with
    | none => rw [h2] at h; cases h
    | some t2F => rw [h2] at h; cases h; exact ⟨t1F, t2F, rfl, rfl, rfl⟩

private theorem eval_single_compute_step
    {name : String} {op : CoreOp} {inputs : Array ValueId} {outputs : Array (ValueId × TensorType)}
    {outId : ValueId} {outTy : TensorType} {inId : ValueId}
    {outLog : List Nat} {outD : TensorDims}
    {envS : CoreShapeEnv} {cEnv : CoreConstEnv} {qEnv : CoreQuantEnv}
    {envO envC : Env CoreQuantScalar} {yO : TensorVal CoreQuantScalar}
    (hOutList : outputs.toList = [(outId, outTy)])
    (hInList : inputs.toList = [inId])
    (hInS : (lookupLogicalShape envS inId).isSome = true)
    (hFreshC : (lookupCoreConst cEnv outId).isSome = false)
    (hFreshQ : (lookupCoreQuant qEnv outId).isSome = false)
    (hInv : SameShapeAndConst envS cEnv qEnv envO envC)
    (hLuO : lookupAll envO inputs.toList = some insO)
    (hOpO : onnxCoreQuantSem.evalOp op insO [outTy] = some [yO])
    (hYShTy : yO.shape = outTy.shape.toList)
    (hStep : ∀ (xO xC yOF : TensorVal UInt16),
      xO.shape = xC.shape →
      onnxCoreEvalCompute op [xO] [outTy] = some [yOF] →
      ∃ yCF, coreFp16EvalCompute op [xC] [outTy] = some [yCF] ∧ yOF.shape = yCF.shape)
    (hIsComp : ∀ (xO : TensorVal CoreQuantScalar) (xOF : TensorVal UInt16),
      unliftFp16Tensor? xO = some xOF →
      onnxCoreQuantSem.evalOp op [xO] [outTy] =
        (onnxCoreEvalCompute op [xOF] [outTy]).map (·.map liftFp16Tensor) ∧
      coreFp16QuantSem.evalOp op [xO] [outTy] =
        (coreFp16EvalCompute op [xOF] [outTy]).map (·.map liftFp16Tensor)) :
    ∃ envC', evalNode coreFp16QuantSem envC ⟨name, op, inputs, outputs⟩ = some envC' ∧
      SameShapeAndConst ((outId, outLog, outD) :: envS) cEnv qEnv
        (Env.set envO outId yO) envC' := by
  rw [hInList] at hLuO
  obtain ⟨xO, hxO, rfl⟩ := evalNodes_lookup_single hLuO
  obtain ⟨xC, hxC, hShX, hFp, _⟩ := sameShapeAndConst_lookup hInv hxO
  obtain ⟨hFpXO, hFpXC⟩ := hFp hInS
  obtain ⟨xOF, hUnO, hShO⟩ := unliftFp16Tensor_some_of_isFp16 hFpXO
  obtain ⟨xCF, hUnC, hShC⟩ := unliftFp16Tensor_some_of_isFp16 hFpXC
  rw [(hIsComp xO xOF hUnO).1] at hOpO
  simp only [Option.map_eq_some_iff] at hOpO
  rcases hOpO with ⟨ysOF, hCompO, hMapO⟩
  cases ysOF with
  | nil => cases hMapO
  | cons yOF rest =>
    cases rest with
    | cons _ _ => cases hMapO
    | nil =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hMapO
      subst hMapO
      obtain ⟨yCF, hCompC, hYSh⟩ := hStep xOF xCF yOF (by rw [hShO, hShX, hShC]) hCompO
      have hLuC : lookupAll envC inputs.toList = some [xC] := by
        rw [hInList]; simp [lookupAll, hxC]
      have hOpC : coreFp16QuantSem.evalOp op [xC] [outTy] = some [liftFp16Tensor yCF] := by
        rw [(hIsComp xC xCF hUnC).2, hCompC]; rfl
      refine ⟨Env.set envC outId (liftFp16Tensor yCF),
        evalNode_single_intro hOutList hLuC hOpC (by simpa [liftFp16Tensor, hYSh] using hYShTy),
        sameShapeAndConst_set_fp16 hInv hFreshC hFreshQ (by simpa [liftFp16Tensor] using hYSh)
          (isFp16Val_liftFp16Tensor _) (isFp16Val_liftFp16Tensor _)⟩

private theorem lookupCoreConst_cons_ne {cEnv : CoreConstEnv} {k v : ValueId}
    {sh : List Nat} {ws : Array UInt16} (hne : v ≠ k) :
    lookupCoreConst ((k, sh, ws) :: cEnv) v = lookupCoreConst cEnv v := by
  simp [lookupCoreConst, beq_false_of_ne (Ne.symm hne)]

private theorem lookupCoreQuant_cons_ne {qEnv : CoreQuantEnv} {k v : ValueId}
    {isD : Bool} {sh : List Nat} {qw : QuantConvWeights} (hne : v ≠ k) :
    lookupCoreQuant ((k, isD, sh, qw) :: qEnv) v = lookupCoreQuant qEnv v := by
  simp [lookupCoreQuant, beq_false_of_ne (Ne.symm hne)]

private theorem extractCoreConstBinary_qEnv
    {bop : ElemBinaryOp} {outId xId cId : ValueId} {outLog xLog cSh : List Nat}
    {outDims xDims : TensorDims} {cWords : Array UInt16} {constOnLeft : Bool}
    {mat mat1 : CoreMatState} {nid nid1 : ValueId} {nds : List DagAneNode}
    (hCB : extractCoreConstBinary? bop outId outLog outDims xId xLog xDims cId cSh cWords
      constOnLeft mat nid = some (nds, mat1, nid1)) :
    mat1.qEnv = mat.qEnv := by
  unfold extractCoreConstBinary? at hCB
  dsimp only at hCB
  split at hCB; · cases hCB
  split at hCB; · cases hCB
  cases hA1 : alignToLogical? xLog outLog with
  | none => rw [hA1] at hCB; cases hCB
  | some xAlDims =>
    cases hA2 : alignToLogical? cSh outLog with
    | none => rw [hA1, hA2] at hCB; cases hCB
    | some cDims =>
      rw [hA1, hA2] at hCB; dsimp only at hCB
      by_cases h1 : (xAlDims != xDims) = true
      · rw [ite_eq_then h1] at hCB; cases hCB
      · rw [ite_eq_else h1] at hCB
        by_cases h2 : (cWords.size != cDims.c * (cDims.h * cDims.w) ||
            !bcastCompatible (if constOnLeft then cDims else xDims)
              (if constOnLeft then xDims else cDims) outDims) = true
        · rw [ite_eq_then h2] at hCB; cases hCB
        · rw [ite_eq_else h2] at hCB
          cases hU : (if (outDims == xDims && (bop == ElemBinaryOp.add || bop == ElemBinaryOp.sub ||
              bop == ElemBinaryOp.mul || bop == ElemBinaryOp.div)) = true then uniformFiniteF16? cWords else none) with
          | some scBits =>
            rw [hU] at hCB; dsimp only at hCB
            cases bop with
            | add | mul =>
              dsimp only at hCB
              split at hCB
              · exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj hCB)).2).1.symm ▸ rfl
              · cases hCB
            | sub =>
              dsimp only at hCB
              cases constOnLeft with
              | true =>
                by_cases hC1 : (Vane.Spec.Machine.f32ToF16 (f16ToF32Bits scBits) == scBits) = true
                · rw [ite_eq_then hC1] at hCB
                  exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj hCB)).2).1.symm ▸ rfl
                · rw [ite_eq_else hC1] at hCB; cases hCB
              | false =>
                by_cases hC1 : (Vane.Float16.f16IsFinite (Vane.Float16.negF16CanonicalZero scBits) &&
                    Vane.Spec.Machine.f32ToF16 (f16ToF32Bits (Vane.Float16.negF16CanonicalZero scBits)) == Vane.Float16.negF16CanonicalZero scBits) = true
                · rw [ite_eq_then hC1] at hCB
                  exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj hCB)).2).1.symm ▸ rfl
                · rw [ite_eq_else hC1] at hCB; cases hCB
            | div =>
              dsimp only at hCB
              cases hInv : extractNeActOp? (.lut .inverse) with
              | none => rw [hInv] at hCB; cases hCB
              | some invAct =>
                rw [hInv] at hCB; dsimp only at hCB
                cases constOnLeft with
                | false =>
                  by_cases hC1 : ((scBits &&& 0x7fff) != 0 && Vane.Float16.f16IsFinite (invAct.eval scBits) &&
                      Vane.Spec.Machine.f32ToF16 (f16ToF32Bits (invAct.eval scBits)) == invAct.eval scBits) = true
                  · rw [ite_eq_then hC1] at hCB
                    exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj hCB)).2).1.symm ▸ rfl
                  · rw [ite_eq_else hC1] at hCB; cases hCB
                | true =>
                  by_cases hC1 : (Vane.Spec.Machine.f32ToF16 (f16ToF32Bits scBits) == scBits) = true
                  · rw [ite_eq_then hC1] at hCB
                    exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj hCB)).2).1.symm ▸ rfl
                  · rw [ite_eq_else hC1] at hCB; cases hCB
            | min | max => dsimp only at hCB; cases hCB
          | none =>
            rw [hU] at hCB; dsimp only at hCB
            by_cases hQ : (!q15BiasRoundtripOk cWords) = true
            · rw [ite_eq_then hQ] at hCB; cases hCB
            · rw [ite_eq_else hQ] at hCB
              cases hL : lookupMatConst mat.matCache cId cDims with
              | some existingVid =>
                rw [hL] at hCB; dsimp only at hCB
                cases hP : coreBinaryToPeBinOp? bop with
                | some peBin =>
                  rw [hP] at hCB
                  exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj hCB)).2).1.symm ▸ rfl
                | none =>
                  rw [hP] at hCB; dsimp only at hCB
                  cases hInv : extractNeActOp? (.lut .inverse) with
                  | none => rw [hInv] at hCB; cases hCB
                  | some invAct =>
                    rw [hInv] at hCB
                    exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj hCB)).2).1.symm ▸ rfl
              | none =>
                rw [hL] at hCB; dsimp only at hCB
                cases hP : coreBinaryToPeBinOp? bop with
                | some peBin =>
                  rw [hP] at hCB
                  have hM := (Prod.mk.inj (Prod.mk.inj (Option.some.inj hCB)).2).1
                  rw [← hM]
                | none =>
                  rw [hP] at hCB; dsimp only at hCB
                  cases hInv : extractNeActOp? (.lut .inverse) with
                  | none => rw [hInv] at hCB; cases hCB
                  | some invAct =>
                    rw [hInv] at hCB
                    have hM := (Prod.mk.inj (Prod.mk.inj (Option.some.inj hCB)).2).1
                    rw [← hM]

set_option maxHeartbeats 800000 in
private theorem evalNode_onnx_to_core_of_extracted
    {allowLogical : Bool} {envS envS' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nid nid' : ValueId}
    {nd : IRNode CoreOp} {cNodes1 : List DagAneNode}
    {envO envO' envC : Env CoreQuantScalar}
    (hExt : extractCoreDagNode allowLogical envS cEnv aEnv mat nid nd =
      some (cNodes1, envS', cEnv', aEnv', mat', nid'))
    (hInv : SameShapeAndConst envS cEnv mat.qEnv envO envC)
    (hEvalO : evalNode onnxCoreQuantSem envO nd = some envO') :
    ∃ envC', evalNode coreFp16QuantSem envC nd = some envC' ∧
      SameShapeAndConst envS' cEnv' mat'.qEnv envO' envC' := by
  rcases nd with ⟨name, op, inputs, outputs⟩
  cases hOutList : outputs.toList with
  | nil => unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; cases hExt
  | cons o restO =>
    cases restO with
    | cons _ _ => unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; cases hExt
    | nil =>
      rcases o with ⟨outId, outTy⟩
      cases hDup : ((lookupLogicalShape envS outId).isSome ||
          (lookupCoreConst cEnv outId).isSome || (lookupCoreQuant mat.qEnv outId).isSome) with
      | true =>
        unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; dsimp only at hExt
        rw [hDup] at hExt; cases hExt
      | false =>
        have hDup' := hDup
        simp only [Bool.or_eq_false_iff] at hDup'
        have hFreshS : (lookupLogicalShape envS outId).isSome = false := hDup'.1.1
        have hFreshC : (lookupCoreConst cEnv outId).isSome = false := hDup'.1.2
        have hFreshQ : (lookupCoreQuant mat.qEnv outId).isSome = false := hDup'.2
        obtain ⟨insO, yO, hLuO, hOpO, hYShTy, rfl⟩ := evalNode_single_elim hOutList hEvalO
        cases op with
        | const payload =>
          have hNeLut : ∀ act, CoreOp.const payload ≠ .lut act := fun _ h => by cases h
          rw [onnxCoreQuantSem_evalOp_ne_lut _ _ _ hNeLut] at hOpO
          unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; dsimp only at hExt
          simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hExt
          cases payload with
          | quant q =>
            dsimp only at hExt
            split at hExt
            · cases hExt
            · rename_i hCnd
              have hEmpty : inputs.toList = [] := by
                cases hIL : inputs.toList with
                | nil => rfl
                | cons _ _ =>
                  have : inputs.isEmpty = false := by
                    simp [Array.isEmpty, ← Array.length_toList, hIL]
                  simp [this] at hCnd
              rw [hEmpty] at hLuO; unfold lookupAll at hLuO; cases hLuO
              split at hExt
              · split at hExt
                · cases hExt
                  refine ⟨Env.set envC outId yO,
                    evalNode_single_intro hOutList (by rw [hEmpty]; rfl) hOpO hYShTy,
                    sameShapeAndConst_set_eq hInv hFreshS (fun _ _ => rfl)
                      (fun v hne => by dsimp only; rw [lookupCoreQuant_cons_ne hne])⟩
                · cases hExt
              · cases hExt
          | _ =>
            dsimp only at hExt
            split at hExt
            · cases hExt
            · rename_i hCnd
              have hEmpty : inputs.toList = [] := by
                cases hIL : inputs.toList with
                | nil => rfl
                | cons _ _ =>
                  have : inputs.isEmpty = false := by
                    simp [Array.isEmpty, ← Array.length_toList, hIL]
                  simp [this] at hCnd
              rw [hEmpty] at hLuO; unfold lookupAll at hLuO; cases hLuO
              split at hExt
              · cases hExt
                refine ⟨Env.set envC outId yO,
                  evalNode_single_intro hOutList (by rw [hEmpty]; rfl) hOpO hYShTy,
                  sameShapeAndConst_set_eq hInv hFreshS
                    (fun v hne => by rw [lookupCoreConst_cons_ne hne]) (fun _ _ => rfl)⟩
              · cases hExt
        | dequantize fmt =>
          have hNeLut : ∀ act, CoreOp.dequantize fmt ≠ .lut act := fun _ h => by cases h
          rw [onnxCoreQuantSem_evalOp_ne_lut _ _ _ hNeLut] at hOpO
          unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; dsimp only at hExt
          simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hExt
          split at hExt
          · cases hExt
          · cases hInList : inputs.toList with
            | nil => rw [hInList] at hExt; cases hExt
            | cons qId restI =>
              cases restI with
              | cons _ _ => rw [hInList] at hExt; cases hExt
              | nil =>
                rw [hInList] at hExt hLuO; dsimp only at hExt
                cases hQ : lookupCoreQuant mat.qEnv qId with
                | none => rw [hQ] at hExt; cases hExt
                | some qEnt =>
                  rcases qEnt with ⟨isD, qSh, qW⟩
                  cases isD with
                  | true => rw [hQ] at hExt; cases hExt
                  | false =>
                    rw [hQ] at hExt; dsimp only at hExt
                    split at hExt
                    · cases hExt
                      obtain ⟨xO, hxO, rfl⟩ := evalNodes_lookup_single hLuO
                      obtain ⟨xC, hxC, _, _, hEq⟩ := sameShapeAndConst_lookup hInv hxO
                      have hxEq : xO = xC := hEq (Or.inr (by simp [hQ]))
                      subst hxEq
                      refine ⟨Env.set envC outId yO,
                        evalNode_single_intro hOutList (by rw [hInList]; simp [lookupAll, hxC]) hOpO hYShTy,
                        sameShapeAndConst_set_eq hInv hFreshS (fun _ _ => rfl)
                          (fun v hne => by dsimp only; rw [lookupCoreQuant_cons_ne hne])⟩
                    · cases hExt
        | elemUnary uop =>
          unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; dsimp only at hExt
          simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hExt
          split at hExt; · cases hExt
          cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
          | none => rw [hOD] at hExt; cases hExt
          | some outD =>
            rw [hOD] at hExt; dsimp only at hExt
            cases hInList : inputs.toList with
            | nil => rw [hInList] at hExt; cases hExt
            | cons inId restI =>
              cases restI with
              | cons _ _ => rw [hInList] at hExt; cases hExt
              | nil =>
                rw [hInList] at hExt; dsimp only at hExt
                cases hInS : lookupLogicalShape envS inId with
                | none => rw [hInS] at hExt; cases hExt
                | some p =>
                  rw [hInS] at hExt; dsimp only at hExt
                  have hEnvEq : envS' = (outId, outTy.shape.toList, outD) :: envS ∧
                      cEnv' = cEnv ∧ mat'.qEnv = mat.qEnv := by
                    split at hExt; · cases hExt
                    split at hExt
                    · cases hExt; exact ⟨rfl, rfl, rfl⟩
                    · split at hExt
                      · split at hExt <;> cases hExt; exact ⟨rfl, rfl, rfl⟩
                      · split at hExt <;> cases hExt; exact ⟨rfl, rfl, rfl⟩
                      · cases hExt
                  rcases hEnvEq with ⟨rfl, rfl, hQEq⟩
                  rw [hQEq]
                  exact eval_single_compute_step hOutList hInList (by simp [hInS])
                    hFreshC hFreshQ hInv hLuO hOpO hYShTy
                    (fun _ _ _ hSh hE => evalCoreUnaryVal_sameShape hSh hE)
                    (fun xO xOF hUn => by
                      unfold onnxCoreQuantSem coreFp16QuantSem mkCoreSemantics
                        onnxCoreQuantEvalCompute coreFp16QuantEvalCompute
                      dsimp only; rw [unliftFp16Tensors_single hUn]; exact ⟨rfl, rfl⟩)
        | lut act =>
          unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; dsimp only at hExt
          simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hExt
          split at hExt; · cases hExt
          cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
          | none => rw [hOD] at hExt; cases hExt
          | some outD =>
            rw [hOD] at hExt; dsimp only at hExt
            cases hInList : inputs.toList with
            | nil => rw [hInList] at hExt; cases hExt
            | cons inId restI =>
              cases restI with
              | cons _ _ => rw [hInList] at hExt; cases hExt
              | nil =>
                rw [hInList] at hExt; dsimp only at hExt
                cases hInS : lookupLogicalShape envS inId with
                | none => rw [hInS] at hExt; cases hExt
                | some p =>
                  rw [hInS] at hExt
                  cases hAct : extractNeActOp? act with
                  | none => rw [hAct] at hExt; cases hExt
                  | some actOp =>
                    rw [hAct] at hExt; dsimp only at hExt
                    split at hExt; · cases hExt
                    cases hExt
                    exact eval_single_compute_step hOutList hInList (by simp [hInS])
                      hFreshC hFreshQ hInv hLuO hOpO hYShTy
                      (fun _ _ _ hSh hE => onnxLut_to_coreLut_sameShape hSh hE)
                      (fun xO xOF hUn => by
                        simp [onnxCoreQuantSem, coreFp16QuantSem, mkCoreSemantics,
                          onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
                          unliftFp16Tensors_single hUn])
        | pool kind kh kw sh sw pad excl =>
          unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; dsimp only at hExt
          simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hExt
          split at hExt; · cases hExt
          cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
          | none => rw [hOD] at hExt; cases hExt
          | some outD =>
            rw [hOD] at hExt; dsimp only at hExt
            split at hExt; · cases hExt
            cases hInList : inputs.toList with
            | nil => rw [hInList] at hExt; cases hExt
            | cons inId restI =>
              cases restI with
              | cons _ _ => rw [hInList] at hExt; cases hExt
              | nil =>
                rw [hInList] at hExt; dsimp only at hExt
                cases hInS : lookupLogicalShape envS inId with
                | none => rw [hInS] at hExt; cases hExt
                | some p =>
                  rw [hInS] at hExt; dsimp only at hExt
                  have hEnvEq : envS' = (outId, outTy.shape.toList, outD) :: envS ∧
                      cEnv' = cEnv ∧ mat'.qEnv = mat.qEnv := by
                    split at hExt; · cases hExt
                    split at hExt
                    · split at hExt
                      · cases kind <;> split at hExt <;> (dsimp only at hExt; split at hExt <;> cases hExt; exact ⟨rfl, rfl, rfl⟩)
                      · cases hExt
                    · cases hExt
                  rcases hEnvEq with ⟨rfl, rfl, hQEq⟩
                  rw [hQEq]
                  exact eval_single_compute_step hOutList hInList (by rw [hInS]; rfl)
                    hFreshC hFreshQ hInv hLuO hOpO hYShTy
                    (fun _ _ _ hSh hE => evalCorePoolVal_sameShape hSh hE)
                    (fun xO xOF hUn => by
                      unfold onnxCoreQuantSem coreFp16QuantSem mkCoreSemantics
                        onnxCoreQuantEvalCompute coreFp16QuantEvalCompute
                      dsimp only; rw [unliftFp16Tensors_single hUn]; exact ⟨rfl, rfl⟩)
        | reduce rop axes keepDims eps =>
          unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; dsimp only at hExt
          rw [hDup] at hExt; rw [ite_eq_else Bool.false_ne_true] at hExt
          by_cases hDt : (outTy.dtype != .fp16) = true
          · rw [ite_eq_then hDt] at hExt; cases hExt
          · rw [ite_eq_else hDt] at hExt
            cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
            | none => rw [hOD] at hExt; cases hExt
            | some outD =>
              rw [hOD] at hExt; dsimp only at hExt
              by_cases hKD : (!keepDims) = true
              · rw [ite_eq_then hKD] at hExt; cases hExt
              · rw [ite_eq_else hKD] at hExt
                cases hInList : inputs.toList with
            | nil => rw [hInList] at hExt; cases hExt
            | cons inId restI =>
              cases restI with
              | cons _ _ => rw [hInList] at hExt; cases hExt
              | nil =>
                rw [hInList] at hExt; dsimp only at hExt
                cases hInS : lookupLogicalShape envS inId with
                | none => rw [hInS] at hExt; cases hExt
                | some p =>
                  rw [hInS] at hExt; dsimp only at hExt
                  have hEnvEq : envS' = (outId, outTy.shape.toList, outD) :: envS ∧
                      cEnv' = cEnv ∧ mat'.qEnv = mat.qEnv := by
                    cases hAx : parseCoreReduceAxesLogical? p.1.length axes with
                    | none => rw [hAx] at hExt; cases hExt
                    | some ax =>
                      rcases ax with ⟨rc, rh, rw_⟩
                      rw [hAx] at hExt; dsimp only at hExt
                      by_cases hExp : (expectedReduceLogicalShape? p.1 rc rh rw_ != some outTy.shape.toList) = true
                      · rw [ite_eq_then hExp] at hExt; cases hExt
                      · rw [ite_eq_else hExp] at hExt
                        by_cases hDimBad : (outD.c != (if rc then 1 else p.2.c) ||
                            outD.h != (if rh then 1 else p.2.h) || outD.w != (if rw_ then 1 else p.2.w)) = true
                        · rw [ite_eq_then hDimBad] at hExt; cases hExt
                        · rw [ite_eq_else hDimBad] at hExt
                          by_cases hW : (rw_ || p.2.w == 1) = true
                          · rw [ite_eq_then hW] at hExt
                            split at hExt
                            · cases hExt; exact ⟨rfl, rfl, rfl⟩
                            · cases hExt
                          · rw [ite_eq_else hW] at hExt
                            by_cases hCh : (rc && !rh && !rw_ && p.2.w > 1) = true
                            · rw [ite_eq_then hCh] at hExt
                              by_cases hSup : rop.isNeChannelSupported = true
                              · rw [ite_eq_then hSup] at hExt
                                split at hExt
                                · split at hExt
                                  · cases hExt; exact ⟨rfl, rfl, rfl⟩
                                  · cases hExt
                                · cases hExt
                              · rw [ite_eq_else hSup] at hExt
                                by_cases hCLe : p.2.c ≤ 65535
                                · rw [ite_eq_then hCLe] at hExt
                                  cases rop with
                                  | rsqrtMeanSquare | rsqrtSumSquare =>
                                    dsimp only at hExt
                                    split at hExt; · cases hExt
                                    split at hExt; · cases hExt
                                    · split at hExt <;> cases hExt <;> exact ⟨rfl, rfl, rfl⟩
                                  | sumSquare =>
                                    dsimp only at hExt; cases hExt; exact ⟨rfl, rfl, rfl⟩
                                  | l2 | invSum =>
                                    dsimp only at hExt
                                    split at hExt; · cases hExt
                                    · cases hExt; exact ⟨rfl, rfl, rfl⟩
                                  | _ => dsimp only at hExt; cases hExt
                                · rw [ite_eq_else hCLe] at hExt; cases hExt
                            · rw [ite_eq_else hCh] at hExt; cases hExt
                  rcases hEnvEq with ⟨rfl, rfl, hQEq⟩
                  rw [hQEq]
                  exact eval_single_compute_step hOutList hInList (by simp [hInS])
                    hFreshC hFreshQ hInv hLuO hOpO hYShTy
                    (fun _ _ _ hSh hE => evalCoreReduceVal_sameShape hSh hE)
                    (fun xO xOF hUn => by
                      unfold onnxCoreQuantSem coreFp16QuantSem mkCoreSemantics
                        onnxCoreQuantEvalCompute coreFp16QuantEvalCompute
                      dsimp only; rw [unliftFp16Tensors_single hUn]; exact ⟨rfl, rfl⟩)
        | slice beg en st =>
          unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; dsimp only at hExt
          simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hExt
          split at hExt; · cases hExt
          cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
          | none => rw [hOD] at hExt; cases hExt
          | some outD =>
            rw [hOD] at hExt; dsimp only at hExt
            cases hInList : inputs.toList with
            | nil => rw [hInList] at hExt; cases hExt
            | cons inId restI =>
              cases restI with
              | cons _ _ => rw [hInList] at hExt; cases hExt
              | nil =>
                rw [hInList] at hExt; dsimp only at hExt
                cases hInS : lookupLogicalShape envS inId with
                | none => rw [hInS] at hExt; cases hExt
                | some p =>
                  rw [hInS] at hExt; dsimp only at hExt
                  have hEnvEq : envS' = (outId, outTy.shape.toList, outD) :: envS ∧
                      cEnv' = cEnv ∧ mat'.qEnv = mat.qEnv := by
                    repeat (first | cases hExt | exact ⟨rfl, rfl, rfl⟩ | split at hExt)
                  rcases hEnvEq with ⟨rfl, rfl, hQEq⟩
                  rw [hQEq]; rw [hInList] at hLuO
                  obtain ⟨xO, hxO, rfl⟩ := evalNodes_lookup_single hLuO
                  obtain ⟨xC, hxC, hShX, hFp, _⟩ := sameShapeAndConst_lookup hInv hxO
                  obtain ⟨hFpXO, hFpXC⟩ := hFp (by rw [hInS]; rfl)
                  unfold onnxCoreQuantSem mkCoreSemantics at hOpO; dsimp only at hOpO
                  simp only [Option.map_eq_some_iff] at hOpO
                  rcases hOpO with ⟨yO', hyO', hCons⟩; cases hCons
                  obtain ⟨yC, hyC, hYSh, hFpYO, hFpYC⟩ := evalSlice_sameShape hShX hFpXO hFpXC hyO'
                  refine ⟨Env.set envC outId yC,
                    evalNode_single_intro hOutList (ins := [xC]) (by dsimp only; rw [hInList]; simp [lookupAll, hxC])
                      (by dsimp only; unfold coreFp16QuantSem mkCoreSemantics; dsimp only; rw [hyC]; rfl)
                      (hYSh.symm.trans hYShTy),
                    sameShapeAndConst_set_fp16 hInv hFreshC hFreshQ hYSh hFpYO hFpYC⟩
        | reshape targetShape =>
          unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; dsimp only at hExt
          simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hExt
          split at hExt; · cases hExt
          cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
          | none => rw [hOD] at hExt; cases hExt
          | some outD =>
            rw [hOD] at hExt; dsimp only at hExt
            cases hInList : inputs.toList with
            | nil => rw [hInList] at hExt; cases hExt
            | cons inId restI =>
              cases restI with
              | cons _ _ => rw [hInList] at hExt; cases hExt
              | nil =>
                rw [hInList] at hExt; dsimp only at hExt
                cases hInS : lookupLogicalShape envS inId with
                | none => rw [hInS] at hExt; cases hExt
                | some p =>
                  rw [hInS] at hExt; dsimp only at hExt
                  have hEnvEq : envS' = (outId, outTy.shape.toList, outD) :: envS ∧
                      cEnv' = cEnv ∧ mat'.qEnv = mat.qEnv := by
                    repeat (first | cases hExt | exact ⟨rfl, rfl, rfl⟩ | split at hExt)
                  rcases hEnvEq with ⟨rfl, rfl, hQEq⟩
                  rw [hQEq]; rw [hInList] at hLuO
                  obtain ⟨xO, hxO, rfl⟩ := evalNodes_lookup_single hLuO
                  obtain ⟨xC, hxC, hShX, hFp, _⟩ := sameShapeAndConst_lookup hInv hxO
                  obtain ⟨hFpXO, hFpXC⟩ := hFp (by rw [hInS]; rfl)
                  unfold onnxCoreQuantSem mkCoreSemantics at hOpO; dsimp only at hOpO
                  simp only [Option.map_eq_some_iff] at hOpO
                  rcases hOpO with ⟨yO', hyO', hCons⟩; cases hCons
                  obtain ⟨yC, hyC, hYSh, hFpYO, hFpYC⟩ := evalReshape_sameShape hShX hFpXO hFpXC hyO'
                  refine ⟨Env.set envC outId yC,
                    evalNode_single_intro hOutList (ins := [xC]) (by dsimp only; rw [hInList]; simp [lookupAll, hxC])
                      (by dsimp only; unfold coreFp16QuantSem mkCoreSemantics; dsimp only; rw [hyC]; rfl)
                      (hYSh.symm.trans hYShTy),
                    sameShapeAndConst_set_fp16 hInv hFreshC hFreshQ hYSh hFpYO hFpYC⟩
        | transpose perm =>
          unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; dsimp only at hExt
          simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hExt
          split at hExt; · cases hExt
          cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
          | none => rw [hOD] at hExt; cases hExt
          | some outD =>
            rw [hOD] at hExt; dsimp only at hExt
            cases hInList : inputs.toList with
            | nil => rw [hInList] at hExt; cases hExt
            | cons inId restI =>
              cases restI with
              | cons _ _ => rw [hInList] at hExt; cases hExt
              | nil =>
                rw [hInList] at hExt; dsimp only at hExt
                cases hInS : lookupLogicalShape envS inId with
                | none => rw [hInS] at hExt; cases hExt
                | some p =>
                  rw [hInS] at hExt; dsimp only at hExt
                  have hEnvEq : envS' = (outId, outTy.shape.toList, outD) :: envS ∧
                      cEnv' = cEnv ∧ mat'.qEnv = mat.qEnv := by
                    repeat (first | cases hExt | exact ⟨rfl, rfl, rfl⟩ | split at hExt)
                  rcases hEnvEq with ⟨rfl, rfl, hQEq⟩
                  rw [hQEq]; rw [hInList] at hLuO
                  obtain ⟨xO, hxO, rfl⟩ := evalNodes_lookup_single hLuO
                  obtain ⟨xC, hxC, hShX, hFp, _⟩ := sameShapeAndConst_lookup hInv hxO
                  obtain ⟨hFpXO, hFpXC⟩ := hFp (by rw [hInS]; rfl)
                  unfold onnxCoreQuantSem mkCoreSemantics at hOpO; dsimp only at hOpO
                  simp only [Option.map_eq_some_iff] at hOpO
                  rcases hOpO with ⟨yO', hyO', hCons⟩; cases hCons
                  obtain ⟨yC, hyC, hYSh, hFpYO, hFpYC⟩ := evalTranspose_sameShape hShX hFpXO hFpXC hyO'
                  refine ⟨Env.set envC outId yC,
                    evalNode_single_intro hOutList (ins := [xC]) (by dsimp only; rw [hInList]; simp [lookupAll, hxC])
                      (by dsimp only; unfold coreFp16QuantSem mkCoreSemantics; dsimp only; rw [hyC]; rfl)
                      (hYSh.symm.trans hYShTy),
                    sameShapeAndConst_set_fp16 hInv hFreshC hFreshQ hYSh hFpYO hFpYC⟩
        | concat axis =>
          unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; dsimp only at hExt
          simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hExt
          split at hExt; · cases hExt
          cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
          | none => rw [hOD] at hExt; cases hExt
          | some outD =>
            rw [hOD] at hExt; dsimp only at hExt
            split at hExt; · cases hExt
            cases hLs : lookupLogicalShapeList envS inputs.toList with
            | none => rw [hLs] at hExt; cases hExt
            | some inPairs =>
              rw [hLs] at hExt; dsimp only at hExt
              have hEnvEq : envS' = (outId, outTy.shape.toList, outD) :: envS ∧
                  cEnv' = cEnv ∧ mat'.qEnv = mat.qEnv := by
                repeat (first | cases hExt | exact ⟨rfl, rfl, rfl⟩ | split at hExt)
              rcases hEnvEq with ⟨rfl, rfl, hQEq⟩
              rw [hQEq]
              obtain ⟨insC, hLuC, hShIns, hFpO, hFpC⟩ :=
                lookupAll_sameShape_fp16 hInv (lookupLogicalShapeList_mem hLs) hLuO
              unfold onnxCoreQuantSem mkCoreSemantics at hOpO; dsimp only at hOpO
              simp only [Option.map_eq_some_iff] at hOpO
              rcases hOpO with ⟨yO', hyO', hCons⟩; cases hCons
              obtain ⟨yC, hyC, hYSh, hFpYO, hFpYC⟩ := evalConcat_sameShape hShIns hFpO hFpC hyO'
              refine ⟨Env.set envC outId yC,
                evalNode_single_intro hOutList hLuC
                  (by unfold coreFp16QuantSem mkCoreSemantics; dsimp only; rw [hyC]; rfl)
                  (hYSh.symm.trans hYShTy),
                sameShapeAndConst_set_fp16 hInv hFreshC hFreshQ hYSh hFpYO hFpYC⟩
        | matmul trA trB scaleBits =>
          unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; dsimp only at hExt
          simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hExt
          split at hExt; · cases hExt
          cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
          | none => rw [hOD] at hExt; cases hExt
          | some outD =>
            rw [hOD] at hExt; dsimp only at hExt
            cases hInList : inputs.toList with
            | nil => rw [hInList] at hExt; cases hExt
            | cons aId restI =>
              cases restI with
              | nil => rw [hInList] at hExt; cases hExt
              | cons bId restI2 =>
                cases restI2 with
                | cons _ _ => rw [hInList] at hExt; cases hExt
                | nil =>
                  rw [hInList] at hExt hLuO; dsimp only at hExt
                  cases hAS : lookupLogicalShape envS aId with
                  | none => rw [hAS] at hExt; cases hExt
                  | some pA =>
                    cases hBS : lookupLogicalShape envS bId with
                    | none => rw [hAS, hBS] at hExt; cases hExt
                    | some pB =>
                      rw [hAS, hBS] at hExt; dsimp only at hExt
                      split at hExt
                      · cases hExt
                        obtain ⟨aO, bO, haO, hbO, rfl⟩ := evalNodes_lookup_pair hLuO
                        obtain ⟨aC, haC, hShA, hFpA, _⟩ := sameShapeAndConst_lookup hInv haO
                        obtain ⟨bC, hbC, hShB, hFpB, _⟩ := sameShapeAndConst_lookup hInv hbO
                        obtain ⟨hFpAO, hFpAC⟩ := hFpA (by simp [hAS])
                        obtain ⟨hFpBO, hFpBC⟩ := hFpB (by simp [hBS])
                        obtain ⟨aOF, hUnAO, hShAO⟩ := unliftFp16Tensor_some_of_isFp16 hFpAO
                        obtain ⟨aCF, hUnAC, hShAC⟩ := unliftFp16Tensor_some_of_isFp16 hFpAC
                        obtain ⟨bOF, hUnBO, hShBO⟩ := unliftFp16Tensor_some_of_isFp16 hFpBO
                        obtain ⟨bCF, hUnBC, hShBC⟩ := unliftFp16Tensor_some_of_isFp16 hFpBC
                        dsimp only at hOpO
                        unfold onnxCoreQuantSem mkCoreSemantics onnxCoreQuantEvalCompute coreFp16QuantEvalCompute at hOpO
                        dsimp only at hOpO
                        rw [unliftFp16Tensors_pair hUnAO hUnBO] at hOpO
                        simp only [Option.map_eq_some_iff] at hOpO
                        rcases hOpO with ⟨ysOF, hCompO, hMapO⟩
                        cases ysOF with
                        | nil => cases hMapO
                        | cons yOF rest =>
                          cases rest with
                          | cons _ _ => cases hMapO
                          | nil =>
                            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hMapO
                            subst hMapO
                            obtain ⟨yCF, hCompC, hYSh⟩ := evalCoreMatmulVal_sameShape (aC := aCF) (bC := bCF)
                              (by rw [hShAO, hShA, hShAC.symm]) (by rw [hShBO, hShB, hShBC.symm]) hCompO
                            refine ⟨Env.set envC outId (liftFp16Tensor yCF),
                              evalNode_single_intro hOutList (ins := [aC, bC]) (by dsimp only; rw [hInList]; simp [lookupAll, haC, hbC])
                                (by dsimp only; unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute coreFp16EvalCompute; dsimp only
                                    rw [unliftFp16Tensors_pair hUnAC hUnBC]; dsimp only; rw [hCompC]; rfl)
                                (by simpa [liftFp16Tensor, hYSh] using hYShTy),
                              sameShapeAndConst_set_fp16 hInv hFreshC hFreshQ
                                (by simpa [liftFp16Tensor] using hYSh)
                                (isFp16Val_liftFp16Tensor _) (isFp16Val_liftFp16Tensor _)⟩
                      · cases hExt
        | elemBinary bop =>
          unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; dsimp only at hExt
          simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hExt
          split at hExt; · cases hExt
          cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
          | none => rw [hOD] at hExt; cases hExt
          | some outD =>
            rw [hOD] at hExt; dsimp only at hExt
            cases hInList : inputs.toList with
            | nil => rw [hInList] at hExt; cases hExt
            | cons xId restI =>
              cases restI with
              | nil => rw [hInList] at hExt; cases hExt
              | cons zId restI2 =>
                cases restI2 with
                | cons _ _ => rw [hInList] at hExt; cases hExt
                | nil =>
                  rw [hInList] at hExt hLuO; dsimp only at hExt
                  have hInfo :
                      ((lookupLogicalShape envS xId).isSome = true ∨ (lookupCoreConst cEnv xId).isSome = true) ∧
                      ((lookupLogicalShape envS zId).isSome = true ∨ (lookupCoreConst cEnv zId).isSome = true) ∧
                      envS' = (outId, outTy.shape.toList, outD) :: envS ∧
                      cEnv' = cEnv ∧ mat'.qEnv = mat.qEnv := by
                    cases hX : lookupLogicalShape envS xId with
                    | some pX =>
                      rcases pX with ⟨xLog, xDims⟩
                      cases hZ : lookupLogicalShape envS zId with
                      | some pZ =>
                        rcases pZ with ⟨zLog, zDims⟩
                        rw [hX, hZ] at hExt; dsimp only at hExt
                        split at hExt; · cases hExt
                        split at hExt
                        · cases hExt; exact ⟨Or.inl rfl, Or.inl rfl, rfl, rfl, rfl⟩
                        · split at hExt; · cases hExt
                          · cases hExt; exact ⟨Or.inl rfl, Or.inl rfl, rfl, rfl, rfl⟩
                      | none =>
                        rw [hX, hZ] at hExt; dsimp only at hExt
                        cases hCZ : lookupCoreConst cEnv zId with
                        | none => rw [hCZ] at hExt; cases hExt
                        | some cZ =>
                          rcases cZ with ⟨cSh, cWords⟩
                          rw [hCZ] at hExt; dsimp only at hExt
                          simp only [Option.map_eq_some_iff] at hExt
                          rcases hExt with ⟨⟨nds, mat1, nid1⟩, hCB, hEq⟩
                          cases hEq
                          exact ⟨Or.inl rfl, Or.inr rfl, rfl, rfl,
                            extractCoreConstBinary_qEnv hCB⟩
                    | none =>
                      cases hZ : lookupLogicalShape envS zId with
                      | none => rw [hX, hZ] at hExt; cases hExt
                      | some pZ =>
                        rcases pZ with ⟨zLog, zDims⟩
                        rw [hX, hZ] at hExt; dsimp only at hExt
                        cases hCX : lookupCoreConst cEnv xId with
                        | none => rw [hCX] at hExt; cases hExt
                        | some cX =>
                          rcases cX with ⟨cSh, cWords⟩
                          rw [hCX] at hExt; dsimp only at hExt
                          simp only [Option.map_eq_some_iff] at hExt
                          rcases hExt with ⟨⟨nds, mat1, nid1⟩, hCB, hEq⟩
                          cases hEq
                          exact ⟨Or.inr rfl, Or.inl rfl, rfl, rfl,
                            extractCoreConstBinary_qEnv hCB⟩
                  rcases hInfo with ⟨hXOk, hZOk, rfl, rfl, hQEq⟩
                  rw [hQEq]
                  obtain ⟨xO, zO, hxO, hzO, rfl⟩ := evalNodes_lookup_pair hLuO
                  obtain ⟨xC, hxC, hShX, hFpX, hEqX⟩ := sameShapeAndConst_lookup hInv hxO
                  obtain ⟨zC, hzC, hShZ, hFpZ, hEqZ⟩ := sameShapeAndConst_lookup hInv hzO
                  dsimp only at hOpO
                  unfold onnxCoreQuantSem mkCoreSemantics onnxCoreQuantEvalCompute coreFp16QuantEvalCompute at hOpO
                  dsimp only at hOpO
                  cases hUn : unliftFp16Tensors? [xO, zO] with
                  | none => rw [hUn] at hOpO; cases hOpO
                  | some insF =>
                    rw [hUn] at hOpO
                    obtain ⟨xOF, zOF, hUnXO, hUnZO, rfl⟩ := unliftFp16Tensors_pair_elim hUn
                    obtain ⟨_, hShXO⟩ := unliftFp16Tensor_some_elim hUnXO
                    obtain ⟨_, hShZO⟩ := unliftFp16Tensor_some_elim hUnZO
                    have hxCF : ∃ xCF, unliftFp16Tensor? xC = some xCF ∧ xOF.shape = xCF.shape := by
                      rcases hXOk with hS | hC
                      · obtain ⟨_, hFpXC⟩ := hFpX hS
                        obtain ⟨xCF, hUnXC, hShXC⟩ := unliftFp16Tensor_some_of_isFp16 hFpXC
                        exact ⟨xCF, hUnXC, by rw [hShXO, hShX, hShXC]⟩
                      · rw [← hEqX (Or.inl hC)]; exact ⟨xOF, hUnXO, rfl⟩
                    have hzCF : ∃ zCF, unliftFp16Tensor? zC = some zCF ∧ zOF.shape = zCF.shape := by
                      rcases hZOk with hS | hC
                      · obtain ⟨_, hFpZC⟩ := hFpZ hS
                        obtain ⟨zCF, hUnZC, hShZC⟩ := unliftFp16Tensor_some_of_isFp16 hFpZC
                        exact ⟨zCF, hUnZC, by rw [hShZO, hShZ, hShZC]⟩
                      · rw [← hEqZ (Or.inl hC)]; exact ⟨zOF, hUnZO, rfl⟩
                    obtain ⟨xCF, hUnXC, hShX'⟩ := hxCF
                    obtain ⟨zCF, hUnZC, hShZ'⟩ := hzCF
                    simp only [Option.map_eq_some_iff] at hOpO
                    rcases hOpO with ⟨ysOF, hCompO, hMapO⟩
                    cases ysOF with
                    | nil => cases hMapO
                    | cons yOF rest =>
                      cases rest with
                      | cons _ _ => cases hMapO
                      | nil =>
                        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hMapO
                        subst hMapO
                        obtain ⟨yCF, hCompC, hYSh⟩ := evalCoreBinaryVal_sameShape hShX' hShZ' hCompO
                        refine ⟨Env.set envC outId (liftFp16Tensor yCF),
                          evalNode_single_intro hOutList (ins := [xC, zC]) (by dsimp only; rw [hInList]; simp [lookupAll, hxC, hzC])
                            (by dsimp only; unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute coreFp16EvalCompute; dsimp only
                                rw [unliftFp16Tensors_pair hUnXC hUnZC]; dsimp only; rw [hCompC]; rfl)
                            (by simpa [liftFp16Tensor, hYSh] using hYShTy),
                          sameShapeAndConst_set_fp16 hInv hFreshC hFreshQ
                            (by simpa [liftFp16Tensor] using hYSh)
                            (isFp16Val_liftFp16Tensor _) (isFp16Val_liftFp16Tensor _)⟩
        | conv kh kw sh sw pads groups hasBias act =>
          unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; dsimp only at hExt
          simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hExt
          split at hExt; · cases hExt
          cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
          | none => rw [hOD] at hExt; cases hExt
          | some outD =>
            rw [hOD] at hExt; dsimp only at hExt
            have hInfo :
                ∃ xId wId bId?,
                  (inputs.toList = match bId? with | none => [xId, wId] | some bId => [xId, wId, bId]) ∧
                  (bId? = none → hasBias = false) ∧
                  (∀ bId, bId? = some bId → hasBias = true) ∧
                  (lookupLogicalShape envS xId).isSome = true ∧
                  ((lookupCoreConst cEnv wId).isSome = true ∨ (lookupCoreQuant mat.qEnv wId).isSome = true) ∧
                  (∀ bId, bId? = some bId → (lookupCoreConst cEnv bId).isSome = true) ∧
                  envS' = (outId, outTy.shape.toList, outD) :: envS ∧
                  cEnv' = cEnv ∧ mat'.qEnv = mat.qEnv := by
              have hStepParsed : ∀ (xId wId : ValueId) (bId? : Option ValueId),
                  (inputs.toList = match bId? with | none => [xId, wId] | some bId => [xId, wId, bId]) →
                  (bId? = none → hasBias = false) →
                  (∀ bId, bId? = some bId → hasBias = true) →
                  (match lookupLogicalShape envS xId with
                    | none => none
                    | some (inLog, inDims) =>
                      match lookupCoreConst cEnv wId with
                      | some (wShape, wWords) =>
                        match extractConvAct? act with
                        | none => none
                        | some actDesc =>
                          if !convShapePairOk inLog outTy.shape.toList kh kw sh sw pads groups then none
                          else match checkCoreConvGeom? inDims outD kh kw sh sw pads groups with
                          | none => none
                          | some (pt, pl, isDw) =>
                            let rX := resolveAlias aEnv xId
                            let cinW := if isDw then 1 else inDims.c
                            if wShape != [outD.c, cinW, kh, kw] then none
                            else match bId? with
                              | none =>
                                if (effectiveConvBias? outD.c none actDesc).isSome then
                                  some ([.neConv rX outId inDims outD kh kw sh sw pt pl isDw
                                    wWords none actDesc], (outId, outTy.shape.toList, outD) :: envS, cEnv, aEnv, mat, nid)
                                else none
                              | some bId =>
                                match lookupCoreConst cEnv bId with
                                | some (bShape, bWords) =>
                                  if bShape != [outD.c] then none
                                  else if (effectiveConvBias? outD.c (some bWords) actDesc).isSome then
                                    some ([.neConv rX outId inDims outD kh kw sh sw pt pl isDw
                                      wWords (some bWords) actDesc], (outId, outTy.shape.toList, outD) :: envS, cEnv, aEnv, mat, nid)
                                  else none
                                | none => none
                      | none =>
                        match lookupCoreQuant mat.qEnv wId, extractConvAct? act with
                        | some (true, wShape, qWeights), some actDesc =>
                          if groups != 1 || sh != 1 || sw != 1 ||
                             !((kh == 1 && kw == 1) || (kh == 3 && kw == 3)) ||
                             !actDesc.quantSupported qWeights.isPalette ||
                             !convShapePairOk inLog outTy.shape.toList kh kw 1 1 pads 1 ||
                             wShape != [outD.c, inDims.c, kh, kw] then none
                          else match checkCoreConvGeom? inDims outD kh kw 1 1 pads 1 with
                            | some (pt, pl, false) =>
                              let rX := resolveAlias aEnv xId
                              match bId? with
                              | none =>
                                some ([.neConvQuant rX outId inDims outD kh kw pt pl qWeights none actDesc],
                                  (outId, outTy.shape.toList, outD) :: envS, cEnv, aEnv, mat, nid)
                              | some bId =>
                                match lookupCoreConst cEnv bId with
                                | some (bShape, bWords) =>
                                  if bShape == [outD.c] && neConvQuantBiasOk qWeights outD.c (some bWords) then
                                    some ([.neConvQuant rX outId inDims outD kh kw pt pl qWeights (some bWords) actDesc],
                                      (outId, outTy.shape.toList, outD) :: envS, cEnv, aEnv, mat, nid)
                                  else none
                                | none => none
                            | _ => none
                        | _, _ => none) = some (cNodes1, envS', cEnv', aEnv', mat', nid') →
                  ∃ xId wId bId?,
                    (inputs.toList = match bId? with | none => [xId, wId] | some bId => [xId, wId, bId]) ∧
                    (bId? = none → hasBias = false) ∧
                    (∀ bId, bId? = some bId → hasBias = true) ∧
                    (lookupLogicalShape envS xId).isSome = true ∧
                    ((lookupCoreConst cEnv wId).isSome = true ∨ (lookupCoreQuant mat.qEnv wId).isSome = true) ∧
                    (∀ bId, bId? = some bId → (lookupCoreConst cEnv bId).isSome = true) ∧
                    envS' = (outId, outTy.shape.toList, outD) :: envS ∧
                    cEnv' = cEnv ∧ mat'.qEnv = mat.qEnv := by
                intro xId wId bId? hIL hHB0 hHB1 hBody
                cases hXS : lookupLogicalShape envS xId with
                | none => rw [hXS] at hBody; cases hBody
                | some pX =>
                  rw [hXS] at hBody; dsimp only at hBody
                  cases hCW : lookupCoreConst cEnv wId with
                  | some wEnt =>
                    rw [hCW] at hBody; dsimp only at hBody
                    split at hBody; · cases hBody
                    split at hBody; · cases hBody
                    split at hBody; · cases hBody
                    split at hBody
                    · split at hBody; · cases hBody
                      cases bId? with
                      | none =>
                        dsimp only at hBody
                        split at hBody
                        · cases hBody
                          exact ⟨xId, wId, none, hIL, hHB0, hHB1, by simp [hXS], Or.inl (by simp [hCW]),
                            (fun _ h => by cases h), rfl, rfl, rfl⟩
                        · cases hBody
                      | some bId =>
                        dsimp only at hBody
                        cases hCB : lookupCoreConst cEnv bId with
                        | none => rw [hCB] at hBody; cases hBody
                        | some bEnt =>
                          rw [hCB] at hBody; dsimp only at hBody
                          split at hBody; · cases hBody
                          split at hBody
                          · cases hBody
                            exact ⟨xId, wId, some bId, hIL, hHB0, hHB1, by simp [hXS], Or.inl (by simp [hCW]),
                              (fun _ h => by cases h; simp [hCB]), rfl, rfl, rfl⟩
                          · cases hBody
                    · split at hBody; · cases hBody
                      cases bId? with
                      | none =>
                        dsimp only at hBody
                        split at hBody
                        · cases hBody
                          exact ⟨xId, wId, none, hIL, hHB0, hHB1, by simp [hXS], Or.inl (by simp [hCW]),
                            (fun _ h => by cases h), rfl, rfl, rfl⟩
                        · cases hBody
                      | some bId =>
                        dsimp only at hBody
                        cases hCB : lookupCoreConst cEnv bId with
                        | none => rw [hCB] at hBody; cases hBody
                        | some bEnt =>
                          rw [hCB] at hBody; dsimp only at hBody
                          split at hBody; · cases hBody
                          split at hBody
                          · cases hBody
                            exact ⟨xId, wId, some bId, hIL, hHB0, hHB1, by simp [hXS], Or.inl (by simp [hCW]),
                              (fun _ h => by cases h; simp [hCB]), rfl, rfl, rfl⟩
                          · cases hBody
                  | none =>
                    rw [hCW] at hBody; dsimp only at hBody
                    cases hQW : lookupCoreQuant mat.qEnv wId with
                    | none => rw [hQW] at hBody; cases hBody
                    | some qEnt =>
                      rcases qEnt with ⟨isD, wSh, qW⟩
                      cases isD with
                      | false => rw [hQW] at hBody; cases hBody
                      | true =>
                        rw [hQW] at hBody
                        split at hBody
                        · split at hBody; · cases hBody
                          split at hBody
                          · cases bId? with
                            | none =>
                              dsimp only at hBody; cases hBody
                              exact ⟨xId, wId, none, hIL, hHB0, hHB1, by simp [hXS], Or.inr (by simp [hQW]),
                                (fun _ h => by cases h), rfl, rfl, rfl⟩
                            | some bId =>
                              dsimp only at hBody
                              cases hCB : lookupCoreConst cEnv bId with
                              | none => rw [hCB] at hBody; cases hBody
                              | some bEnt =>
                                rw [hCB] at hBody; dsimp only at hBody
                                split at hBody
                                · cases hBody
                                  exact ⟨xId, wId, some bId, hIL, hHB0, hHB1, by simp [hXS], Or.inr (by simp [hQW]),
                                    (fun _ h => by cases h; simp [hCB]), rfl, rfl, rfl⟩
                                · cases hBody
                          · cases hBody
                        · cases hBody
              cases hIL : inputs.toList with
              | nil => rw [hIL] at hExt; cases hExt
              | cons x r1 =>
                cases r1 with
                | nil => rw [hIL] at hExt; cases hExt
                | cons w r2 =>
                  cases r2 with
                  | nil =>
                    cases hasBias with
                    | true => rw [hIL] at hExt; cases hExt
                    | false =>
                      rw [hIL] at hExt; dsimp only at hExt
                      rw [← hIL]
                      exact hStepParsed x w none hIL (fun _ => rfl) (fun _ h => by cases h) hExt
                  | cons b r3 =>
                    cases r3 with
                    | nil =>
                      cases hasBias with
                      | false => rw [hIL] at hExt; cases hExt
                      | true =>
                        rw [hIL] at hExt; dsimp only at hExt
                        rw [← hIL]
                        exact hStepParsed x w (some b) hIL (fun h => by cases h) (fun _ _ => rfl) hExt
                    | cons _ _ => rw [hIL] at hExt; cases hExt
            rcases hInfo with ⟨xId, wId, bId?, hIL, hHB0, hHB1, hXS, hWOk, hBOk, rfl, rfl, hQEq⟩
            rw [hQEq]
            have hConvStep :
                ∀ (xO xC w b? : TensorVal CoreQuantScalar) (insO insC : List (TensorVal CoreQuantScalar)),
                  (bId? = none → insO = [xO, w] ∧ insC = [xC, w]) →
                  (∀ bId, bId? = some bId → insO = [xO, w, b?] ∧ insC = [xC, w, b?]) →
                  xO.shape = xC.shape → IsFp16Val xO → IsFp16Val xC →
                  onnxCoreQuantSem.evalOp (.conv kh kw sh sw pads groups hasBias act) insO [outTy] = some [yO] →
                  ∃ yC, coreFp16QuantSem.evalOp (.conv kh kw sh sw pads groups hasBias act) insC [outTy] = some [yC] ∧
                    yO.shape = yC.shape ∧ IsFp16Val yO ∧ IsFp16Val yC := by
              intro xO xC w bVal insO insC hNone hSome hShX hFpXO hFpXC hOpO'
              obtain ⟨xOF, hUnXO, hShXO⟩ := unliftFp16Tensor_some_of_isFp16 hFpXO
              obtain ⟨xCF, hUnXC, hShXC⟩ := unliftFp16Tensor_some_of_isFp16 hFpXC
              have hShXF : xOF.shape = xCF.shape := by rw [hShXO, hShX, hShXC]
              cases bId? with
              | none =>
                obtain ⟨rfl, rfl⟩ := hNone rfl
                have hHB : hasBias = false := hHB0 rfl
                unfold onnxCoreQuantSem mkCoreSemantics onnxCoreQuantEvalCompute
                  coreFp16QuantEvalCompute at hOpO'
                unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute
                simp only [hHB, Bool.false_eq_true, ↓reduceIte, hUnXO, hUnXC] at hOpO' ⊢
                cases hUnW : unliftFp16Tensor? w with
                | some wF =>
                  simp only [hUnW, Option.map_eq_some_iff] at hOpO' ⊢
                  rcases hOpO' with ⟨ysOF, hCompO, hMapO⟩
                  cases ysOF with
                  | nil => cases hMapO
                  | cons yOF rest =>
                    cases rest with
                    | cons _ _ => cases hMapO
                    | nil =>
                      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hMapO
                      subst hMapO
                      obtain ⟨yCF, hCompC, hYSh⟩ := evalCoreConvVal_sameShape hShXF hCompO
                      rw [hCompC]
                      exact ⟨liftFp16Tensor yCF, ⟨[yCF], rfl, rfl⟩, by simpa [liftFp16Tensor] using hYSh,
                        isFp16Val_liftFp16Tensor _, isFp16Val_liftFp16Tensor _⟩
                | none =>
                  simp only [hUnW] at hOpO' ⊢
                  exact evalCoreConvQuantVal_sameShape hShXF hOpO'
              | some bId =>
                obtain ⟨rfl, rfl⟩ := hSome bId rfl
                have hHB : hasBias = true := hHB1 bId rfl
                unfold onnxCoreQuantSem mkCoreSemantics onnxCoreQuantEvalCompute
                  coreFp16QuantEvalCompute at hOpO'
                unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute
                simp only [hHB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hUnXO, hUnXC] at hOpO' ⊢
                cases hUnW : unliftFp16Tensor? w with
                | some wF =>
                  cases hUnB : unliftFp16Tensor? bVal with
                  | some bF =>
                    simp only [hUnW, hUnB, Option.map_eq_some_iff] at hOpO' ⊢
                    rcases hOpO' with ⟨ysOF, hCompO, hMapO⟩
                    cases ysOF with
                    | nil => cases hMapO
                    | cons yOF rest =>
                      cases rest with
                      | cons _ _ => cases hMapO
                      | nil =>
                        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hMapO
                        subst hMapO
                        obtain ⟨yCF, hCompC, hYSh⟩ := evalCoreConvVal_sameShape hShXF hCompO
                        rw [hCompC]
                        exact ⟨liftFp16Tensor yCF, ⟨[yCF], rfl, rfl⟩, by simpa [liftFp16Tensor] using hYSh,
                          isFp16Val_liftFp16Tensor _, isFp16Val_liftFp16Tensor _⟩
                  | none => simp only [hUnB] at hOpO'; cases hOpO'
                | none =>
                  cases hUnB : unliftFp16Tensor? bVal with
                  | some bF =>
                    simp only [hUnW, hUnB] at hOpO' ⊢
                    exact evalCoreConvQuantVal_sameShape hShXF hOpO'
                  | none => simp only [hUnB] at hOpO'; cases hOpO'
            cases hB : bId? with
            | none =>
              rw [hB] at hIL hConvStep
              rw [hIL] at hLuO
              obtain ⟨xO, wO, hxO, hwO, rfl⟩ := evalNodes_lookup_pair hLuO
              obtain ⟨xC, hxC, hShX, hFpX, _⟩ := sameShapeAndConst_lookup hInv hxO
              obtain ⟨wC, hwC, _, _, hEqW⟩ := sameShapeAndConst_lookup hInv hwO
              obtain ⟨hFpXO, hFpXC⟩ := hFpX hXS
              have hwEq : wO = wC := hEqW hWOk
              subst hwEq
              obtain ⟨yC, hOpC, hYSh, hFpYO, hFpYC⟩ :=
                hConvStep xO xC wO wO [xO, wO] [xC, wO] (fun _ => ⟨rfl, rfl⟩)
                  (fun _ h => by cases h) hShX hFpXO hFpXC hOpO
              refine ⟨Env.set envC outId yC,
                evalNode_single_intro hOutList (by rw [hIL]; simp [lookupAll, hxC, hwC])
                  hOpC (hYSh.symm.trans hYShTy),
                sameShapeAndConst_set_fp16 hInv hFreshC hFreshQ hYSh hFpYO hFpYC⟩
            | some bId =>
              rw [hB] at hIL hConvStep
              rw [hIL] at hLuO
              obtain ⟨xO, wO, bO, hxO, hwO, hbO, rfl⟩ := evalNodes_lookup_triple hLuO
              obtain ⟨xC, hxC, hShX, hFpX, _⟩ := sameShapeAndConst_lookup hInv hxO
              obtain ⟨wC, hwC, _, _, hEqW⟩ := sameShapeAndConst_lookup hInv hwO
              obtain ⟨bC, hbC, _, _, hEqB⟩ := sameShapeAndConst_lookup hInv hbO
              obtain ⟨hFpXO, hFpXC⟩ := hFpX hXS
              have hwEq : wO = wC := hEqW hWOk
              have hbEq : bO = bC := hEqB (Or.inl (hBOk bId hB))
              subst hwEq; subst hbEq
              obtain ⟨yC, hOpC, hYSh, hFpYO, hFpYC⟩ :=
                hConvStep xO xC wO bO [xO, wO, bO] [xC, wO, bO]
                  (fun h => by cases h) (fun _ _ => ⟨rfl, rfl⟩) hShX hFpXO hFpXC hOpO
              refine ⟨Env.set envC outId yC,
                evalNode_single_intro hOutList (by rw [hIL]; simp [lookupAll, hxC, hwC, hbC])
                  hOpC (hYSh.symm.trans hYShTy),
                sameShapeAndConst_set_fp16 hInv hFreshC hFreshQ hYSh hFpYO hFpYC⟩

private theorem evalNodes_onnx_to_core_of_extracted
    {allowLogical : Bool} {envS envSF : CoreShapeEnv} {cEnv cEnvF : CoreConstEnv}
    {aEnv aEnvF : CoreAliasEnv} {mat matF : CoreMatState} {nid nidF : ValueId}
    {nodes : List (IRNode CoreOp)} {cNodes : List DagAneNode}
    {envO envOF envC : Env CoreQuantScalar}
    (hExt : extractCoreDagNodes allowLogical envS cEnv aEnv mat nid nodes =
      some (cNodes, envSF, cEnvF, aEnvF, matF, nidF))
    (hInv : SameShapeAndConst envS cEnv mat.qEnv envO envC)
    (hEvalO : evalNodes onnxCoreQuantSem envO nodes = some envOF) :
    ∃ envCF, evalNodes coreFp16QuantSem envC nodes = some envCF ∧
      SameShapeAndConst envSF cEnvF matF.qEnv envOF envCF := by
  induction nodes generalizing envS cEnv aEnv mat nid cNodes envO envC with
  | nil =>
    unfold extractCoreDagNodes at hExt; cases hExt
    unfold evalNodes at hEvalO; cases hEvalO
    exact ⟨envC, rfl, hInv⟩
  | cons nd rest ih =>
    unfold extractCoreDagNodes at hExt
    cases h1 : extractCoreDagNode allowLogical envS cEnv aEnv mat nid nd with
    | none => rw [h1] at hExt; cases hExt
    | some r1 =>
      rcases r1 with ⟨cN1, envS1, cEnv1, aEnv1, mat1, nid1⟩
      rw [h1] at hExt; dsimp only at hExt
      cases h2 : extractCoreDagNodes allowLogical envS1 cEnv1 aEnv1 mat1 nid1 rest with
      | none => rw [h2] at hExt; cases hExt
      | some r2 =>
        rcases r2 with ⟨cNR, envS2, cEnv2, aEnv2, mat2, nid2⟩
        rw [h2] at hExt; cases hExt
        unfold evalNodes at hEvalO
        cases hEO1 : evalNode onnxCoreQuantSem envO nd with
        | none => rw [hEO1] at hEvalO; cases hEvalO
        | some envO1 =>
          rw [hEO1] at hEvalO; dsimp only at hEvalO
          obtain ⟨envC1, hEC1, hInv1⟩ := evalNode_onnx_to_core_of_extracted h1 hInv hEO1
          obtain ⟨envCF, hECF, hInvF⟩ := ih h2 hInv1 hEvalO
          exact ⟨envCF, by unfold evalNodes; rw [hEC1]; exact hECF, hInvF⟩

-- ============================================================================
-- 2. SSA Evaluation Preservation & Node-Level Semantic Agreement
-- ============================================================================

private theorem evalNodes_append_vb {Op Val : Type} (sem : OpSemantics Op Val)
    (env : Env Val) (ns1 ns2 : List (IRNode Op)) :
    evalNodes sem env (ns1 ++ ns2) =
      (evalNodes sem env ns1).bind (fun env' => evalNodes sem env' ns2) := by
  induction ns1 generalizing env with
  | nil => rfl
  | cons nd rest ih =>
    simp only [List.cons_append, evalNodes]
    cases h : evalNode sem env nd with
    | none => rfl
    | some env1 => exact ih env1

private theorem bindOutputs_unaffected {Val : Type}
    (env : Env Val) (outs : List (ValueId × TensorType)) (vals : List (TensorVal Val))
    {v : ValueId} (hv : v ∉ outs.map Prod.fst) :
    bindOutputs env outs vals v = env v := by
  induction outs generalizing env vals with
  | nil => rfl
  | cons o rest ih =>
    cases vals with
    | nil => rfl
    | cons val vrest =>
      unfold bindOutputs
      have hNe : o.1 ≠ v := fun hEq => hv (by simp [hEq])
      have hNotRest : v ∉ rest.map Prod.fst := fun hM => hv (List.mem_cons_of_mem _ hM)
      rw [ih _ _ hNotRest]
      simp only [Env.set, beq_iff_eq]
      rw [ite_eq_else (Ne.symm hNe)]

private theorem evalNode_unaffected {Op Val : Type} (sem : OpSemantics Op Val)
    {env env' : Env Val} {nd : IRNode Op}
    (hEval : evalNode sem env nd = some env')
    {v : ValueId} (hv : v ∉ nd.outputIds) :
    env' v = env v := by
  unfold evalNode at hEval
  cases hLu : lookupAll env nd.inputs.toList with
  | none => rw [hLu] at hEval; cases hEval
  | some ins =>
    rw [hLu] at hEval; dsimp only at hEval
    cases hOp : sem.evalOp nd.op ins (nd.outputs.toList.map Prod.snd) with
    | none => rw [hOp] at hEval; cases hEval
    | some vals =>
      rw [hOp] at hEval; dsimp only at hEval
      split at hEval
      · cases hEval
        exact bindOutputs_unaffected env nd.outputs.toList vals (by simpa [IRNode.outputIds] using hv)
      · cases hEval

private theorem evalNodes_unaffected {Op Val : Type} (sem : OpSemantics Op Val)
    {env env' : Env Val} {ns : List (IRNode Op)}
    (hEval : evalNodes sem env ns = some env')
    {v : ValueId} (hv : v ∉ ns.flatMap IRNode.outputIds) :
    env' v = env v := by
  induction ns generalizing env with
  | nil => unfold evalNodes at hEval; cases hEval; rfl
  | cons nd rest ih =>
    unfold evalNodes at hEval
    cases h1 : evalNode sem env nd with
    | none => rw [h1] at hEval; cases hEval
    | some env1 =>
      rw [h1] at hEval
      have hvNd : v ∉ nd.outputIds := fun hm => hv (List.mem_flatMap.mpr ⟨nd, List.mem_cons_self, hm⟩)
      have hvRest : v ∉ rest.flatMap IRNode.outputIds := fun hm => by
        obtain ⟨x, hx, hvx⟩ := List.mem_flatMap.mp hm
        exact hv (List.mem_flatMap.mpr ⟨x, List.mem_cons_of_mem _ hx, hvx⟩)
      exact (ih hEval hvRest).trans (evalNode_unaffected sem h1 hvNd)

private theorem lookupAll_congr_env {Val : Type} {env1 env2 : Env Val} {vs : List ValueId}
    (hEq : ∀ v ∈ vs, env1 v = env2 v) :
    lookupAll env1 vs = lookupAll env2 vs := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    unfold lookupAll
    rw [hEq v List.mem_cons_self, ih (fun u hu => hEq u (List.mem_cons_of_mem _ hu))]

private theorem evalNodes_agree_at_node
    {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {envInit envOF envCF : Env CoreQuantScalar}
    (hEvalO : evalNodes onnxCoreQuantSem envInit g.nodes.toList = some envOF)
    (hEvalC : evalNodes coreFp16QuantSem envInit g.nodes.toList = some envCF)
    {k : Nat} (hk : k < g.nodes.size)
    {outId : ValueId} {outTy : TensorType}
    (hOut : g.nodes[k].outputs.toList = [(outId, outTy)])
    (hNotLut : ∀ a, g.nodes[k].op ≠ .lut a)
    (hInEq : ∀ u ∈ g.nodes[k].inputs.toList, envOF u = envCF u) :
    envOF outId = envCF outId := by
  have hkLen : k < g.nodes.toList.length := by rw [Array.length_toList]; exact hk
  have hSplit : g.nodes.toList =
      g.nodes.toList.take k ++ g.nodes[k] :: g.nodes.toList.drop (k + 1) := by
    have hDrop : g.nodes.toList.drop k = g.nodes[k] :: g.nodes.toList.drop (k + 1) := by
      rw [← Array.getElem_toList hk]; exact List.drop_eq_getElem_cons hkLen
    rw [← hDrop, List.take_append_drop]
  have hO := hEvalO
  rw [hSplit, evalNodes_append_vb] at hO
  cases hOTk : evalNodes onnxCoreQuantSem envInit (g.nodes.toList.take k) with
  | none => rw [hOTk] at hO; cases hO
  | some envOK =>
    rw [hOTk] at hO; dsimp only [Option.bind] at hO
    unfold evalNodes at hO
    cases hONd : evalNode onnxCoreQuantSem envOK g.nodes[k] with
    | none => rw [hONd] at hO; cases hO
    | some envOK1 =>
      rw [hONd] at hO
      have hC := hEvalC
      rw [hSplit, evalNodes_append_vb] at hC
      cases hCTk : evalNodes coreFp16QuantSem envInit (g.nodes.toList.take k) with
      | none => rw [hCTk] at hC; cases hC
      | some envCK =>
        rw [hCTk] at hC; dsimp only [Option.bind] at hC
        unfold evalNodes at hC
        cases hCNd : evalNode coreFp16QuantSem envCK g.nodes[k] with
        | none => rw [hCNd] at hC; cases hC
        | some envCK1 =>
          rw [hCNd] at hC
          have hDropK : g.nodes.toList.drop k = g.nodes[k] :: g.nodes.toList.drop (k + 1) := by
            rw [← Array.getElem_toList hk]; exact List.drop_eq_getElem_cons hkLen
          have hODropK : evalNodes onnxCoreQuantSem envOK (g.nodes.toList.drop k) = some envOF := by
            rw [hDropK]; unfold evalNodes; rw [hONd]; exact hO
          have hCDropK : evalNodes coreFp16QuantSem envCK (g.nodes.toList.drop k) = some envCF := by
            rw [hDropK]; unfold evalNodes; rw [hCNd]; exact hC
          have hInEqK : ∀ u ∈ g.nodes[k].inputs.toList, envOK u = envCK u := by
            intro u hu
            have hDef := hwf.defBeforeUse k hk u hu
            have hNotDr := Vane.Proofs.wellFormed_not_in_drop hwf hDef
            rw [← evalNodes_unaffected onnxCoreQuantSem hODropK hNotDr,
                ← evalNodes_unaffected coreFp16QuantSem hCDropK hNotDr]
            exact hInEq u hu
          have hLuEq : lookupAll envOK g.nodes[k].inputs.toList =
              lookupAll envCK g.nodes[k].inputs.toList := lookupAll_congr_env hInEqK
          have hOutK1 : envOK1 outId = envCK1 outId := by
            unfold evalNode at hONd hCNd
            rw [hLuEq] at hONd
            cases hLu : lookupAll envCK g.nodes[k].inputs.toList with
            | none => rw [hLu] at hONd; cases hONd
            | some ins =>
              rw [hLu] at hONd hCNd; dsimp only at hONd hCNd
              rw [onnxCoreQuantSem_evalOp_ne_lut g.nodes[k].op ins
                (g.nodes[k].outputs.toList.map Prod.snd) hNotLut] at hONd
              cases hOp : coreFp16QuantSem.evalOp g.nodes[k].op ins
                  (g.nodes[k].outputs.toList.map Prod.snd) with
              | none => rw [hOp] at hONd; cases hONd
              | some vals =>
                rw [hOp] at hONd hCNd; dsimp only at hONd hCNd
                split at hONd
                · rename_i hSm
                  rw [ite_eq_then hSm] at hCNd
                  cases hONd; cases hCNd
                  rw [hOut]
                  cases vals with
                  | nil => simp [hOut, shapesMatch] at hSm
                  | cons y r =>
                    cases r with
                    | cons _ _ => simp [hOut, shapesMatch] at hSm
                    | nil => simp [bindOutputs, Env.set]
                · cases hONd
          have hOutDef : outId ∈ g.allDefinedIdsBefore (k + 1) :=
            Vane.Proofs.mem_allDefinedIdsBefore_of_output (Nat.lt_succ_self k) hk
              (by simp [IRNode.outputIds, hOut])
          have hNotDr1 := Vane.Proofs.wellFormed_not_in_drop hwf hOutDef
          rw [evalNodes_unaffected onnxCoreQuantSem hO hNotDr1,
              evalNodes_unaffected coreFp16QuantSem hC hNotDr1]
          exact hOutK1

-- ============================================================================
-- 3. `maxGraphValueId` Bounds & Pure-PE Validator Invariants
-- ============================================================================

private theorem le_maxValIdList {v : ValueId} {vs : List ValueId} (h : v ∈ vs) :
    v ≤ maxValIdList vs := by
  induction vs with
  | nil => cases h
  | cons a rest ih =>
    unfold maxValIdList
    rcases List.mem_cons.mp h with rfl | hr
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hr) (Nat.le_max_right _ _)

private theorem maxGraphNodeValueId_le_nodes {nd : IRNode CoreOp} {ns : List (IRNode CoreOp)}
    (h : nd ∈ ns) : maxGraphNodeValueId nd ≤ maxGraphNodesValueId ns := by
  induction ns with
  | nil => cases h
  | cons a rest ih =>
    unfold maxGraphNodesValueId
    rcases List.mem_cons.mp h with rfl | hr
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hr) (Nat.le_max_right _ _)

private theorem input_le_maxGraphValueId {g : SSAGraph CoreOp} {v : ValueId}
    (h : v ∈ g.inputs.toList.map Prod.fst) : v ≤ maxGraphValueId g :=
  Nat.le_trans (le_maxValIdList h) (Nat.le_max_left _ _)

private theorem node_in_le_maxGraphValueId {g : SSAGraph CoreOp} {nd : IRNode CoreOp}
    (hNd : nd ∈ g.nodes.toList) {v : ValueId} (hIn : v ∈ nd.inputs.toList) :
    v ≤ maxGraphValueId g :=
  Nat.le_trans (le_maxValIdList hIn)
    (Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (maxGraphNodeValueId_le_nodes hNd)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))

private theorem node_out_le_maxGraphValueId {g : SSAGraph CoreOp} {nd : IRNode CoreOp}
    (hNd : nd ∈ g.nodes.toList) {v : ValueId} (hOut : v ∈ nd.outputs.toList.map Prod.fst) :
    v ≤ maxGraphValueId g :=
  Nat.le_trans (le_maxValIdList hOut)
    (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (maxGraphNodeValueId_le_nodes hNd)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))

private theorem output_le_maxGraphValueId {g : SSAGraph CoreOp} {v : ValueId}
    (h : v ∈ g.outputs.toList) : v ≤ maxGraphValueId g :=
  Nat.le_trans (le_maxValIdList h)
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

/-- Pure-PE `DagAneNode` constructors (the only constructors `extractDagNode` can emit
    when `aneProgHasNeNormOp ane = false`). -/
private def IsPurePeDagNode : DagAneNode → Prop
  | .unary _ _ _ .peAbs => True
  | .unary _ _ _ .peSquare => True
  | .unary _ _ _ (.peChain _ _ _) => True
  | .binary _ _ _ _ _ _ _ _ => True
  | .pePool _ _ _ _ _ _ _ _ _ _ _ => True
  | .peReduce _ _ _ _ _ _ _ => True
  | _ => False

/-- Identity view `DagAneNode` constructors elided by `closeIdentitySlices`. -/
private def IsIdentityViewDagNode : DagAneNode → Prop
  | .cSlice _ _ inD outD cStart => cStart = 0 ∧ outD = inD
  | .reshape _ _ inD outD false => outD = inD
  | .transpose _ _ inD outD perm => perm = #[0, 1, 2, 3] ∧ outD = inD
  | _ => False

/-- All input `ValueId`s of a `DagAneNode`. -/
private def dagNodeInIds : DagAneNode → List ValueId
  | .unary inId _ _ _ => [inId]
  | .binary xId zId _ _ _ _ _ _ => [xId, zId]
  | .neConv inId _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => [inId]
  | .neConvQuant inId _ _ _ _ _ _ _ _ _ _ => [inId]
  | .pePool inId _ _ _ _ _ _ _ _ _ _ => [inId]
  | .nePool inId _ _ _ _ _ _ _ _ _ _ => [inId]
  | .cSlice inId _ _ _ _ => [inId]
  | .cConcat inIds _ _ _ => inIds
  | .peReduce inId _ _ _ _ _ _ => [inId]
  | .neChannelReduce inId _ _ _ _ => [inId]
  | .reshape inId _ _ _ _ => [inId]
  | .transpose inId _ _ _ _ => [inId]
  | .matmulTr inId _ _ _ _ => [inId]
  | .neMatmul aId bId _ _ _ _ _ _ _ _ => [aId, bId]
  | .matmulJoin inIds _ _ _ _ _ => inIds
  | .constAnchor inId _ _ => [inId]
  | .slice4D inId _ _ _ _ _ _ _ _ => [inId]
  | .hwConcat inIds _ _ _ _ => inIds

/-- A CoreIR `ValueId` is valid in `validateCoreToAne`'s relation `rel` when either:
    - it is a real graph `ValueId` (`≤ maxGraphValueId g`) where ONNX-exact and hardware-exact
      evaluations agree (`envOF v = envCF v`), or
    - it is a transient synthetic `ValueId` (`maxGraphValueId g < v < nextSynthFinal`) that
      is never consumed by any pure-PE or identity-view node in `allCNodes`. -/
private def ValidRelVid (g : SSAGraph CoreOp) (allCNodes : List DagAneNode)
    (nextSynthFinal : ValueId) (envOF envCF : Env CoreQuantScalar) (v : ValueId) : Prop :=
  (v ≤ maxGraphValueId g ∧ envOF v = envCF v) ∨
  (maxGraphValueId g < v ∧ v < nextSynthFinal ∧
    ∀ cNd ∈ allCNodes, (IsPurePeDagNode cNd ∨ IsIdentityViewDagNode cNd) → v ∉ dagNodeInIds cNd)

private def AliasBound (g : SSAGraph CoreOp) (aEnv : CoreAliasEnv) : Prop :=
  ∀ v, v ≤ maxGraphValueId g → resolveAlias aEnv v ≤ maxGraphValueId g

private def AliasImpliesEq (aEnv : CoreAliasEnv) (envOF envCF : Env CoreQuantScalar) : Prop :=
  ∀ v, envOF (resolveAlias aEnv v) = envCF (resolveAlias aEnv v) → envOF v = envCF v

private def ConstEqFinal (cEnv : CoreConstEnv) (envOF envCF : Env CoreQuantScalar) : Prop :=
  ∀ v, (lookupCoreConst cEnv v).isSome = true → envOF v = envCF v

private def MatStateAbove (g : SSAGraph CoreOp) (nid : ValueId) (mat : CoreMatState) : Prop :=
  (∀ av, mat.anchor? = some av → maxGraphValueId g < av ∧ av < nid) ∧
  (∀ p ∈ mat.matCache, maxGraphValueId g < p.2.2 ∧ p.2.2 < nid)

private def NodesIdsLt (bound : ValueId) (ns : List DagAneNode) : Prop :=
  ∀ cNd ∈ ns, (∀ u ∈ dagNodeInIds cNd, u < bound) ∧ cNd.outId < bound

private def InIdsAllowed (g : SSAGraph CoreOp) (nid : ValueId) (mat : CoreMatState)
    (ns : List DagAneNode) : Prop :=
  ∀ cNd ∈ ns, ∀ u ∈ dagNodeInIds cNd,
    u ≤ maxGraphValueId g ∨ mat.anchor? = some u ∨
    (∃ cId d, (cId, d, u) ∈ mat.matCache) ∨ nid ≤ u

/-- Local soundness condition on each emitted `DagAneNode` `cNd` inside a step `cNodes1`. -/
private def LocalPeStepOk (g : SSAGraph CoreOp) (nid nid' : ValueId) (mat mat' : CoreMatState)
    (envOF envCF : Env CoreQuantScalar) (cNodes1 : List DagAneNode) (cNd : DagAneNode) : Prop :=
  (IsPurePeDagNode cNd ∨ IsIdentityViewDagNode cNd) →
    (cNd.outId ≤ maxGraphValueId g ∧
      ((∀ u ∈ dagNodeInIds cNd, u ≤ maxGraphValueId g ∧ envOF u = envCF u) →
        envOF cNd.outId = envCF cNd.outId)) ∨
    (∃ u ∈ dagNodeInIds cNd, maxGraphValueId g < u) ∨
    (nid ≤ cNd.outId ∧ cNd.outId < nid' ∧ mat' = mat ∧
      ∀ cNd2 ∈ cNodes1, (IsPurePeDagNode cNd2 ∨ IsIdentityViewDagNode cNd2) →
        cNd.outId ∉ dagNodeInIds cNd2)

private theorem matStateAbove_mono {g : SSAGraph CoreOp} {nid nid' : ValueId} {mat : CoreMatState}
    (h : MatStateAbove g nid mat) (hle : nid ≤ nid') : MatStateAbove g nid' mat :=
  ⟨fun av hav => ⟨(h.1 av hav).1, Nat.lt_of_lt_of_le (h.1 av hav).2 hle⟩,
   fun p hp => ⟨(h.2 p hp).1, Nat.lt_of_lt_of_le (h.2 p hp).2 hle⟩⟩

private theorem nodesIdsLt_mono {b1 b2 : ValueId} {ns : List DagAneNode}
    (h : NodesIdsLt b1 ns) (hle : b1 ≤ b2) : NodesIdsLt b2 ns :=
  fun cNd hc => ⟨fun u hu => Nat.lt_of_lt_of_le ((h cNd hc).1 u hu) hle,
    Nat.lt_of_lt_of_le (h cNd hc).2 hle⟩

private theorem aliasBound_cons {g : SSAGraph CoreOp} {aEnv : CoreAliasEnv}
    {outId rIn : ValueId} (hB : AliasBound g aEnv) (hR : rIn ≤ maxGraphValueId g) :
    AliasBound g ((outId, rIn) :: aEnv) := by
  intro v hv
  unfold resolveAlias
  by_cases hEq : (outId == v) = true
  · rw [ite_eq_then hEq]; exact hR
  · rw [ite_eq_else hEq]; exact hB v hv

private theorem aliasImpliesEq_cons {aEnv : CoreAliasEnv} {envOF envCF : Env CoreQuantScalar}
    {outId rIn : ValueId} (hE : AliasImpliesEq aEnv envOF envCF)
    (hStep : envOF rIn = envCF rIn → envOF outId = envCF outId) :
    AliasImpliesEq ((outId, rIn) :: aEnv) envOF envCF := by
  intro v hv
  unfold resolveAlias at hv
  by_cases hEq : (outId == v) = true
  · rw [ite_eq_then hEq] at hv
    have hV : outId = v := beq_iff_eq.mp hEq
    subst hV; exact hStep hv
  · rw [ite_eq_else hEq] at hv; exact hE v hv

private theorem constEqFinal_cons {cEnv : CoreConstEnv} {envOF envCF : Env CoreQuantScalar}
    {outId : ValueId} {sh : List Nat} {ws : Array UInt16}
    (hC : ConstEqFinal cEnv envOF envCF) (hOut : envOF outId = envCF outId) :
    ConstEqFinal ((outId, sh, ws) :: cEnv) envOF envCF := by
  intro v hv
  unfold lookupCoreConst at hv
  by_cases hEq : (outId == v) = true
  · have hV : outId = v := beq_iff_eq.mp hEq
    subst hV; exact hOut
  · rw [ite_eq_else hEq] at hv; exact hC v hv

private theorem lookupMatConst_mem {cache : List (ValueId × TensorDims × ValueId)}
    {cId mv : ValueId} {d : TensorDims}
    (h : lookupMatConst cache cId d = some mv) : (cId, d, mv) ∈ cache := by
  induction cache with
  | nil => cases h
  | cons hd rest ih =>
    rcases hd with ⟨k, dk, v⟩
    unfold lookupMatConst at h
    split at h
    · rename_i hCond
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hCond
      rcases hCond with ⟨hK, hD⟩
      have hDEq : dk = d := by cases dk; cases d; simp_all [BEq.beq, instBEqTensorDims.beq]
      rw [← hK, ← hDEq]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

-- ============================================================================
-- 4. Helper Bounds for Materialization & Matmul Builders, and All-13-CoreOp Step Theorem
-- ============================================================================

private theorem buildMaterializeConstDagNodes_props
    (g : SSAGraph CoreOp) (ancVid : ValueId) (cDims : TensorDims) (words : Array UInt16)
    (nid : ValueId) (hAncLt : ancVid < nid)
    (hAncAllowed : ancVid ≤ maxGraphValueId g ∨ True) :
    let r := buildMaterializeConstDagNodes ancVid cDims words nid
    nid ≤ r.2.2 ∧ nid ≤ r.2.1 ∧ r.2.1 < r.2.2 ∧
    NodesIdsLt r.2.2 r.1 ∧
    (∀ cNd ∈ r.1, ∀ u ∈ dagNodeInIds cNd, u = ancVid ∨ nid ≤ u) ∧
    (∀ cNd ∈ r.1, ¬IsPurePeDagNode cNd ∧ ¬IsIdentityViewDagNode cNd) := by
  dsimp only
  unfold buildMaterializeConstDagNodes
  dsimp only
  by_cases h1 : (cDims.h == 1 && cDims.w == 1) = true
  · rw [ite_eq_then h1]; dsimp only
    refine ⟨by (try dsimp only [ValueId] at *; omega), by (try dsimp only [ValueId] at *; omega), by (try dsimp only [ValueId] at *; omega), ?_, ?_, ?_⟩
    · intro cNd hc; simp only [List.mem_singleton] at hc; subst hc
      refine ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
        by simp [DagAneNode.outId]⟩
    · intro cNd hc u hu; simp only [List.mem_singleton] at hc; subst hc
      simp only [dagNodeInIds, List.mem_singleton] at hu; exact Or.inl hu
    · intro cNd hc; simp only [List.mem_singleton] at hc; subst hc
      exact ⟨id, id⟩
  · rw [ite_eq_else h1]
    by_cases h2 : (cDims.w == 1) = true
    · rw [ite_eq_then h2]; dsimp only
      have hHNe1 : cDims.h ≠ 1 := by
        intro hEq; apply h1; simp [hEq, h2]
      refine ⟨by (try dsimp only [ValueId] at *; omega), by (try dsimp only [ValueId] at *; omega), by (try dsimp only [ValueId] at *; omega), ?_, ?_, ?_⟩
      · intro cNd hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · refine ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
            by simp [DagAneNode.outId]⟩
        · simp only [List.mem_singleton] at hc'; subst hc'
          refine ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
            by simp [DagAneNode.outId]⟩
      · intro cNd hc u hu
        rcases List.mem_cons.mp hc with rfl | hc'
        · simp only [dagNodeInIds, List.mem_singleton] at hu; exact Or.inl hu
        · simp only [List.mem_singleton] at hc'; subst hc'
          simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inr (Nat.le_refl _)
      · intro cNd hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact ⟨id, id⟩
        · simp only [List.mem_singleton] at hc'; subst hc'
          refine ⟨id, fun hId => ?_⟩
          have hH := congrArg TensorDims.h hId
          exact hHNe1 hH
    · rw [ite_eq_else h2]; dsimp only
      by_cases hCh : cDims.c * cDims.h > 1 <;> by_cases hCc : cDims.c > 1
      · simp only [hCh, hCc, ↓reduceIte]
        refine ⟨by (try dsimp only [ValueId] at *; omega), by (try dsimp only [ValueId] at *; omega), by (try dsimp only [ValueId] at *; omega), ?_, ?_, ?_⟩
        · intro cNd hc
          simp only [List.mem_append, List.mem_singleton] at hc
          rcases hc with ((rfl | rfl) | rfl) | rfl
          · exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
              by simp [DagAneNode.outId]; (try dsimp only [ValueId] at *; omega)⟩
          · exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
              by simp [DagAneNode.outId]; (try dsimp only [ValueId] at *; omega)⟩
          · exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
              by simp [DagAneNode.outId]; (try dsimp only [ValueId] at *; omega)⟩
          · exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
              by simp [DagAneNode.outId]⟩
        · intro cNd hc u hu
          simp only [List.mem_append, List.mem_singleton] at hc
          rcases hc with ((rfl | rfl) | rfl) | rfl <;>
            (simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega))
        · intro cNd hc
          simp only [List.mem_append, List.mem_singleton] at hc
          rcases hc with ((rfl | rfl) | rfl) | rfl
          · exact ⟨id, id⟩
          · exact ⟨id, fun hId => by have hH := congrArg TensorDims.h hId; dsimp only at hH; (try dsimp only [ValueId] at *; omega)⟩
          · exact ⟨id, fun hId => by have hP := hId.1; simp at hP⟩
          · exact ⟨id, fun hId => by have hC := congrArg TensorDims.c hId; dsimp only at hC; (try dsimp only [ValueId] at *; omega)⟩
      · simp only [hCh, hCc, ↓reduceIte]
        refine ⟨by (try dsimp only [ValueId] at *; omega), by (try dsimp only [ValueId] at *; omega), by (try dsimp only [ValueId] at *; omega), ?_, ?_, ?_⟩
        · intro cNd hc
          simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hc
          rcases hc with (rfl | rfl) | rfl
          · exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
              by simp [DagAneNode.outId]; (try dsimp only [ValueId] at *; omega)⟩
          · exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
              by simp [DagAneNode.outId]; (try dsimp only [ValueId] at *; omega)⟩
          · exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
              by simp [DagAneNode.outId]⟩
        · intro cNd hc u hu
          simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hc
          rcases hc with (rfl | rfl) | rfl <;>
            (simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega))
        · intro cNd hc
          simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hc
          rcases hc with (rfl | rfl) | rfl
          · exact ⟨id, id⟩
          · exact ⟨id, fun hId => by have hH := congrArg TensorDims.h hId; dsimp only at hH; (try dsimp only [ValueId] at *; omega)⟩
          · exact ⟨id, fun hId => by have hP := hId.1; simp at hP⟩
      · simp only [hCh, hCc, ↓reduceIte]
        refine ⟨by (try dsimp only [ValueId] at *; omega), by (try dsimp only [ValueId] at *; omega), by (try dsimp only [ValueId] at *; omega), ?_, ?_, ?_⟩
        · intro cNd hc
          simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hc
          rcases hc with (rfl | rfl) | rfl
          · exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
              by simp [DagAneNode.outId]; (try dsimp only [ValueId] at *; omega)⟩
          · exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
              by simp [DagAneNode.outId]; (try dsimp only [ValueId] at *; omega)⟩
          · exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
              by simp [DagAneNode.outId]⟩
        · intro cNd hc u hu
          simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hc
          rcases hc with (rfl | rfl) | rfl <;>
            (simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega))
        · intro cNd hc
          simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hc
          rcases hc with (rfl | rfl) | rfl
          · exact ⟨id, id⟩
          · exact ⟨id, fun hId => by have hP := hId.1; simp at hP⟩
          · exact ⟨id, fun hId => by have hC := congrArg TensorDims.c hId; dsimp only at hC; (try dsimp only [ValueId] at *; omega)⟩
      · simp only [hCh, hCc, ↓reduceIte]
        refine ⟨by (try dsimp only [ValueId] at *; omega), by (try dsimp only [ValueId] at *; omega), by (try dsimp only [ValueId] at *; omega), ?_, ?_, ?_⟩
        · intro cNd hc
          simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
              by simp [DagAneNode.outId]; (try dsimp only [ValueId] at *; omega)⟩
          · exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
              by simp [DagAneNode.outId]⟩
        · intro cNd hc u hu
          simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;>
            (simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega))
        · intro cNd hc
          simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact ⟨id, id⟩
          · exact ⟨id, fun hId => by have hP := hId.1; simp at hP⟩

private theorem buildWideConstChunks_props
    (g : SSAGraph CoreOp) (ancVid : ValueId) (cDims : TensorDims) (words : Array UInt16)
    (ci rem : Nat) (nid : ValueId) (hAncLt : ancVid < nid) :
    let r := buildWideConstChunks ancVid cDims words ci rem nid
    nid ≤ r.2.2.2 ∧
    (∀ id ∈ r.2.1, nid ≤ id ∧ id < r.2.2.2) ∧
    NodesIdsLt r.2.2.2 r.1 ∧
    (∀ cNd ∈ r.1, ∀ u ∈ dagNodeInIds cNd, u = ancVid ∨ nid ≤ u) ∧
    (∀ cNd ∈ r.1, ¬IsPurePeDagNode cNd ∧ ¬IsIdentityViewDagNode cNd) := by
  induction rem generalizing ci nid with
  | zero =>
    unfold buildWideConstChunks
    exact ⟨Nat.le_refl _, (fun _ h => by cases h), (fun _ h => by cases h),
      (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | succ rem ih =>
    unfold buildWideConstChunks
    dsimp only
    have hC := buildMaterializeConstDagNodes_props g ancVid
      { cDims with w := min 128 (cDims.w - ci * 128) }
      (extractConstWChunk cDims words (ci * 128) (min 128 (cDims.w - ci * 128))) nid hAncLt (Or.inr trivial)
    rcases hC with ⟨hLe1, hCvGe, hCvLt, hLt1, hIn1, hNoPe1⟩
    let r1 := buildMaterializeConstDagNodes ancVid
      { cDims with w := min 128 (cDims.w - ci * 128) }
      (extractConstWChunk cDims words (ci * 128) (min 128 (cDims.w - ci * 128))) nid
    have hR := ih (ci + 1) r1.2.2 (Nat.lt_of_lt_of_le hAncLt hLe1)
    rcases hR with ⟨hLe2, hIds2, hLt2, hIn2, hNoPe2⟩
    refine ⟨Nat.le_trans hLe1 hLe2, ?_, ?_, ?_, ?_⟩
    · intro id hid
      rcases List.mem_cons.mp hid with rfl | hid'
      · exact ⟨hCvGe, Nat.lt_of_lt_of_le hCvLt hLe2⟩
      · exact ⟨Nat.le_trans hLe1 (hIds2 id hid').1, (hIds2 id hid').2⟩
    · intro cNd hc
      rcases List.mem_append.mp hc with hc1 | hc2
      · exact nodesIdsLt_mono hLt1 hLe2 cNd hc1
      · exact hLt2 cNd hc2
    · intro cNd hc u hu
      rcases List.mem_append.mp hc with hc1 | hc2
      · exact hIn1 cNd hc1 u hu
      · rcases hIn2 cNd hc2 u hu with hEq | hGe
        · exact Or.inl hEq
        · exact Or.inr (Nat.le_trans hLe1 hGe)
    · intro cNd hc
      rcases List.mem_append.mp hc with hc1 | hc2
      · exact hNoPe1 cNd hc1
      · exact hNoPe2 cNd hc2

private theorem buildMaterializeConst4DDagNodes_props
    (g : SSAGraph CoreOp) (ancVid : ValueId) (cDims : TensorDims) (words : Array UInt16)
    (nid : ValueId) (hAncLt : ancVid < nid) :
    let r := buildMaterializeConst4DDagNodes ancVid cDims words nid
    nid ≤ r.2.2 ∧ nid ≤ r.2.1 ∧ r.2.1 < r.2.2 ∧
    NodesIdsLt r.2.2 r.1 ∧
    (∀ cNd ∈ r.1, ∀ u ∈ dagNodeInIds cNd, u = ancVid ∨ nid ≤ u) ∧
    (∀ cNd ∈ r.1, ¬IsPurePeDagNode cNd ∧ ¬IsIdentityViewDagNode cNd) := by
  unfold buildMaterializeConst4DDagNodes
  by_cases hW : cDims.w ≤ 128
  · rw [ite_eq_then hW]
    exact buildMaterializeConstDagNodes_props g ancVid cDims words nid hAncLt (Or.inr trivial)
  · rw [ite_eq_else hW]; dsimp only
    have hCh := buildWideConstChunks_props g ancVid cDims words 0 (ceilDiv cDims.w 128) nid hAncLt
    rcases hCh with ⟨hLe1, hIds1, hLt1, hIn1, hNoPe1⟩
    let r1 := buildWideConstChunks ancVid cDims words 0 (ceilDiv cDims.w 128) nid
    refine ⟨Nat.le_trans hLe1 (Nat.le_succ _), hLe1, Nat.lt_succ_self _, ?_, ?_, ?_⟩
    · intro cNd hc
      rcases List.mem_append.mp hc with hc1 | hc2
      · exact nodesIdsLt_mono hLt1 (Nat.le_succ _) cNd hc1
      · simp only [List.mem_singleton] at hc2; subst hc2
        refine ⟨fun u hu => Nat.lt_succ_of_lt (hIds1 u hu).2, Nat.lt_succ_self _⟩
    · intro cNd hc u hu
      rcases List.mem_append.mp hc with hc1 | hc2
      · exact hIn1 cNd hc1 u hu
      · simp only [List.mem_singleton] at hc2; subst hc2
        exact Or.inr (hIds1 u hu).1
    · intro cNd hc
      rcases List.mem_append.mp hc with hc1 | hc2
      · exact hNoPe1 cNd hc1
      · simp only [List.mem_singleton] at hc2; subst hc2; exact ⟨id, id⟩

private theorem buildMatmulSliceNodes_props
    (curA curB : ValueId) (heads totalM k n : Nat) (scaleBits : UInt16)
    (si rem : Nat) (nid : ValueId) (hALt : curA < nid) (hBLt : curB < nid) :
    let r := buildMatmulSliceNodes curA curB heads totalM k n scaleBits si rem nid
    nid ≤ r.2.2.2 ∧
    (∀ id ∈ r.2.1, nid ≤ id ∧ id < r.2.2.2) ∧
    NodesIdsLt r.2.2.2 r.1 ∧
    (∀ cNd ∈ r.1, ∀ u ∈ dagNodeInIds cNd, u = curA ∨ u = curB) ∧
    (∀ cNd ∈ r.1, ¬IsPurePeDagNode cNd ∧ ¬IsIdentityViewDagNode cNd) := by
  induction rem generalizing si nid with
  | zero =>
    unfold buildMatmulSliceNodes
    exact ⟨Nat.le_refl _, (fun _ h => by cases h), (fun _ h => by cases h),
      (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | succ rem ih =>
    unfold buildMatmulSliceNodes; dsimp only
    have hR := ih (si + 1) (nid + 1) (Nat.lt_succ_of_lt hALt) (Nat.lt_succ_of_lt hBLt)
    rcases hR with ⟨hLe, hIds, hLt, hIn, hNoPe⟩
    refine ⟨Nat.le_trans (Nat.le_succ _) hLe, ?_, ?_, ?_, ?_⟩
    · intro id hid
      rcases List.mem_cons.mp hid with rfl | hid'
      · exact ⟨Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hLe⟩
      · exact ⟨Nat.le_trans (Nat.le_succ _) (hIds id hid').1, (hIds id hid').2⟩
    · intro cNd hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · refine ⟨fun u hu => ?_, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hLe⟩
        simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hALt) hLe
        · exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hBLt) hLe
      · exact hLt cNd hc'
    · intro cNd hc u hu
      rcases List.mem_cons.mp hc with rfl | hc'
      · simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu; exact hu
      · exact hIn cNd hc' u hu
    · intro cNd hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact ⟨id, id⟩
      · exact hNoPe cNd hc'

private theorem buildCoreMatmulDagNodes_props
    (g : SSAGraph CoreOp) (aId bId outId : ValueId) (aDims bDims outDims : TensorDims)
    (is4D trA trB : Bool) (heads m k n : Nat) (scaleBits : UInt16) (nid : ValueId)
    (hALe : aId ≤ maxGraphValueId g) (hBLe : bId ≤ maxGraphValueId g)
    (hOutLe : outId ≤ maxGraphValueId g) (hNidGt : maxGraphValueId g < nid) :
    let r := buildCoreMatmulDagNodes aId bId outId aDims bDims outDims is4D trA trB heads m k n scaleBits nid
    nid ≤ r.2 ∧
    NodesIdsLt r.2 r.1 ∧
    (∀ cNd ∈ r.1, ∀ u ∈ dagNodeInIds cNd, u ≤ maxGraphValueId g ∨ nid ≤ u) ∧
    (∀ cNd ∈ r.1, (IsPurePeDagNode cNd ∨ IsIdentityViewDagNode cNd) →
      ∃ u ∈ dagNodeInIds cNd, maxGraphValueId g < u) := by
  unfold buildCoreMatmulDagNodes
  dsimp only
  let rA := if trA then k else m
  let cA := if trA then m else k
  let rB := if trB then n else k
  let cB := if trB then k else n
  let pA := if (is4D && rA != 1) = true then
      ([DagAneNode.reshape aId nid aDims { c := heads * rA, h := 1, w := cA } true], nid, nid + 1)
    else ([], aId, nid)
  have hpA : nid ≤ pA.2.2 ∧ (pA.2.1 ≤ maxGraphValueId g ∨ nid ≤ pA.2.1) ∧ pA.2.1 < pA.2.2 ∧
      NodesIdsLt pA.2.2 pA.1 ∧
      (∀ cNd ∈ pA.1, ∀ u ∈ dagNodeInIds cNd, u ≤ maxGraphValueId g ∨ nid ≤ u) ∧
      (∀ cNd ∈ pA.1, ¬IsPurePeDagNode cNd ∧ ¬IsIdentityViewDagNode cNd) := by
    by_cases h : (is4D && rA != 1) = true
    · dsimp only [pA]; rw [ite_eq_then h]
      refine ⟨by (try dsimp only [ValueId] at *; omega), Or.inr (Nat.le_refl _), Nat.lt_succ_self _, ?_, ?_, ?_⟩
      · intro cNd hc; simp only [List.mem_singleton] at hc; subst hc
        exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
          Nat.lt_succ_self _⟩
      · intro cNd hc u hu; simp only [List.mem_singleton] at hc; subst hc
        simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inl hALe
      · intro cNd hc; simp only [List.mem_singleton] at hc; subst hc; exact ⟨id, id⟩
    · dsimp only [pA]; rw [ite_eq_else h]
      exact ⟨Nat.le_refl _, Or.inl hALe, by (try dsimp only [ValueId] at *; omega),
        (fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩
  rcases hpA with ⟨hLe1, hCurA1All, hCurA1Lt, hLtA, hInA, hNoPeA⟩
  let pB := if (is4D && rB != 1) = true then
      ([DagAneNode.reshape bId pA.2.2 bDims { c := heads * rB, h := 1, w := cB } true], pA.2.2, pA.2.2 + 1)
    else ([], bId, pA.2.2)
  have hpB : pA.2.2 ≤ pB.2.2 ∧ (pB.2.1 ≤ maxGraphValueId g ∨ nid ≤ pB.2.1) ∧ pB.2.1 < pB.2.2 ∧
      NodesIdsLt pB.2.2 pB.1 ∧
      (∀ cNd ∈ pB.1, ∀ u ∈ dagNodeInIds cNd, u ≤ maxGraphValueId g ∨ nid ≤ u) ∧
      (∀ cNd ∈ pB.1, ¬IsPurePeDagNode cNd ∧ ¬IsIdentityViewDagNode cNd) := by
    by_cases h : (is4D && rB != 1) = true
    · dsimp only [pB]; rw [ite_eq_then h]
      refine ⟨by (try dsimp only [ValueId] at *; omega), Or.inr hLe1, Nat.lt_succ_self _, ?_, ?_, ?_⟩
      · intro cNd hc; simp only [List.mem_singleton] at hc; subst hc
        exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
          Nat.lt_succ_self _⟩
      · intro cNd hc u hu; simp only [List.mem_singleton] at hc; subst hc
        simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inl hBLe
      · intro cNd hc; simp only [List.mem_singleton] at hc; subst hc; exact ⟨id, id⟩
    · dsimp only [pB]; rw [ite_eq_else h]
      exact ⟨Nat.le_refl _, Or.inl hBLe, by (try dsimp only [ValueId] at *; omega),
        (fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩
  rcases hpB with ⟨hLe2, hCurB1All, hCurB1Lt, hLtB, hInB, hNoPeB⟩
  let tA := if trA = true then
      ([DagAneNode.matmulTr pA.2.1 pB.2.2 heads k m], pB.2.2, pB.2.2 + 1)
    else ([], pA.2.1, pB.2.2)
  have htA : pB.2.2 ≤ tA.2.2 ∧ (tA.2.1 ≤ maxGraphValueId g ∨ nid ≤ tA.2.1) ∧ tA.2.1 < tA.2.2 ∧
      NodesIdsLt tA.2.2 tA.1 ∧
      (∀ cNd ∈ tA.1, ∀ u ∈ dagNodeInIds cNd, u ≤ maxGraphValueId g ∨ nid ≤ u) ∧
      (∀ cNd ∈ tA.1, ¬IsPurePeDagNode cNd ∧ ¬IsIdentityViewDagNode cNd) := by
    cases trA
    · simp only [tA, Bool.false_eq_true, ↓reduceIte]
      exact ⟨Nat.le_refl _, hCurA1All, Nat.lt_of_lt_of_le hCurA1Lt hLe2,
        (fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩
    · simp only [tA, ↓reduceIte]
      refine ⟨by (try dsimp only [ValueId] at *; omega), Or.inr (Nat.le_trans hLe1 hLe2), Nat.lt_succ_self _, ?_, ?_, ?_⟩
      · intro cNd hc; simp only [List.mem_singleton] at hc; subst hc
        exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
          Nat.lt_succ_self _⟩
      · intro cNd hc u hu; simp only [List.mem_singleton] at hc; subst hc
        simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact hCurA1All
      · intro cNd hc; simp only [List.mem_singleton] at hc; subst hc; exact ⟨id, id⟩
  rcases htA with ⟨hLe3, hCurA2All, hCurA2Lt, hLtTA, hInTA, hNoPeTA⟩
  let tB := if trB = true then
      ([DagAneNode.matmulTr pB.2.1 tA.2.2 heads n k], tA.2.2, tA.2.2 + 1)
    else ([], pB.2.1, tA.2.2)
  have htB : tA.2.2 ≤ tB.2.2 ∧ (tB.2.1 ≤ maxGraphValueId g ∨ nid ≤ tB.2.1) ∧ tB.2.1 < tB.2.2 ∧
      NodesIdsLt tB.2.2 tB.1 ∧
      (∀ cNd ∈ tB.1, ∀ u ∈ dagNodeInIds cNd, u ≤ maxGraphValueId g ∨ nid ≤ u) ∧
      (∀ cNd ∈ tB.1, ¬IsPurePeDagNode cNd ∧ ¬IsIdentityViewDagNode cNd) := by
    cases trB
    · simp only [tB, Bool.false_eq_true, ↓reduceIte]
      exact ⟨Nat.le_refl _, hCurB1All, Nat.lt_of_lt_of_le hCurB1Lt hLe3,
        (fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩
    · simp only [tB, ↓reduceIte]
      refine ⟨by (try dsimp only [ValueId] at *; omega), Or.inr (Nat.le_trans hLe1 (Nat.le_trans hLe2 hLe3)), Nat.lt_succ_self _, ?_, ?_, ?_⟩
      · intro cNd hc; simp only [List.mem_singleton] at hc; subst hc
        exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
          Nat.lt_succ_self _⟩
      · intro cNd hc u hu; simp only [List.mem_singleton] at hc; subst hc
        simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact hCurB1All
      · intro cNd hc; simp only [List.mem_singleton] at hc; subst hc; exact ⟨id, id⟩
  rcases htB with ⟨hLe4, hCurB2All, hCurB2Lt, hLtTB, hInTB, hNoPeTB⟩
  let needUnpack := is4D && m != 1
  let mm := if m ≤ 16 then
      let mmId := if needUnpack = true then tB.2.2 else outId
      let nidNext := if needUnpack = true then tB.2.2 + 1 else tB.2.2
      ([DagAneNode.neMatmul tA.2.1 tB.2.1 mmId heads m k n 0 m scaleBits], mmId, nidNext)
    else
      let sl := buildMatmulSliceNodes tA.2.1 tB.2.1 heads m k n scaleBits 0 (ceilDiv m 16) tB.2.2
      let mmId := if needUnpack = true then sl.2.2.2 else outId
      let nidNext := if needUnpack = true then sl.2.2.2 + 1 else sl.2.2.2
      (sl.1 ++ [DagAneNode.matmulJoin sl.2.1 mmId heads m n sl.2.2.1], mmId, nidNext)
  have hMm : tB.2.2 ≤ mm.2.2 ∧
      (needUnpack = true → nid ≤ mm.2.1 ∧ mm.2.1 < mm.2.2) ∧
      NodesIdsLt mm.2.2 mm.1 ∧
      (∀ cNd ∈ mm.1, ∀ u ∈ dagNodeInIds cNd, u ≤ maxGraphValueId g ∨ nid ≤ u) ∧
      (∀ cNd ∈ mm.1, ¬IsPurePeDagNode cNd ∧ ¬IsIdentityViewDagNode cNd) := by
    by_cases hM : m ≤ 16
    · dsimp only [mm]; rw [ite_eq_then hM]
      by_cases hU : needUnpack = true
      · rw [ite_eq_then hU, ite_eq_then hU]
        refine ⟨by (try dsimp only [ValueId] at *; omega), fun _ => ⟨by (try dsimp only [ValueId] at *; omega), Nat.lt_succ_self _⟩, ?_, ?_, ?_⟩
        · intro cNd hc; simp only [List.mem_singleton] at hc; subst hc
          refine ⟨fun u hu => ?_, Nat.lt_succ_self _⟩
          simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl <;> (try dsimp only [ValueId] at *; omega)
        · intro cNd hc u hu; simp only [List.mem_singleton] at hc; subst hc
          simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl; exact hCurA2All; exact hCurB2All
        · intro cNd hc; simp only [List.mem_singleton] at hc; subst hc; exact ⟨id, id⟩
      · rw [ite_eq_else hU, ite_eq_else hU]
        refine ⟨Nat.le_refl _, fun hc => absurd hc hU, ?_, ?_, ?_⟩
        · intro cNd hc; simp only [List.mem_singleton] at hc; subst hc
          refine ⟨fun u hu => ?_, by simp [DagAneNode.outId]; (try dsimp only [ValueId] at *; omega)⟩
          simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl <;> (try dsimp only [ValueId] at *; omega)
        · intro cNd hc u hu; simp only [List.mem_singleton] at hc; subst hc
          simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl; exact hCurA2All; exact hCurB2All
        · intro cNd hc; simp only [List.mem_singleton] at hc; subst hc; exact ⟨id, id⟩
    · dsimp only [mm]; rw [ite_eq_else hM]
      have hSl := buildMatmulSliceNodes_props tA.2.1 tB.2.1 heads m k n scaleBits 0 (ceilDiv m 16)
        tB.2.2 (Nat.lt_of_lt_of_le hCurA2Lt hLe4) hCurB2Lt
      rcases hSl with ⟨hSlLe, hSlIds, hSlLt, hSlIn, hSlNoPe⟩
      let sl := buildMatmulSliceNodes tA.2.1 tB.2.1 heads m k n scaleBits 0 (ceilDiv m 16) tB.2.2
      by_cases hU : needUnpack = true
      · rw [ite_eq_then hU, ite_eq_then hU]
        refine ⟨by (try dsimp only [ValueId] at *; omega), fun _ => ⟨by (try dsimp only [ValueId] at *; omega), Nat.lt_succ_self _⟩, ?_, ?_, ?_⟩
        · intro cNd hc
          rcases List.mem_append.mp hc with hc1 | hc2
          · exact nodesIdsLt_mono hSlLt (Nat.le_succ _) cNd hc1
          · simp only [List.mem_singleton] at hc2; subst hc2
            exact ⟨fun u hu => Nat.lt_succ_of_lt (hSlIds u hu).2, Nat.lt_succ_self _⟩
        · intro cNd hc u hu
          rcases List.mem_append.mp hc with hc1 | hc2
          · rcases hSlIn cNd hc1 u hu with rfl | rfl; exact hCurA2All; exact hCurB2All
          · simp only [List.mem_singleton] at hc2; subst hc2
            exact Or.inr (by have := (hSlIds u hu).1; (try dsimp only [ValueId] at *; omega))
        · intro cNd hc
          rcases List.mem_append.mp hc with hc1 | hc2
          · exact hSlNoPe cNd hc1
          · simp only [List.mem_singleton] at hc2; subst hc2; exact ⟨id, id⟩
      · rw [ite_eq_else hU, ite_eq_else hU]
        refine ⟨hSlLe, fun hc => absurd hc hU, ?_, ?_, ?_⟩
        · intro cNd hc
          rcases List.mem_append.mp hc with hc1 | hc2
          · exact hSlLt cNd hc1
          · simp only [List.mem_singleton] at hc2; subst hc2
            exact ⟨fun u hu => (hSlIds u hu).2, by simp [DagAneNode.outId]; (try dsimp only [ValueId] at *; omega)⟩
        · intro cNd hc u hu
          rcases List.mem_append.mp hc with hc1 | hc2
          · rcases hSlIn cNd hc1 u hu with rfl | rfl; exact hCurA2All; exact hCurB2All
          · simp only [List.mem_singleton] at hc2; subst hc2
            exact Or.inr (by have := (hSlIds u hu).1; (try dsimp only [ValueId] at *; omega))
        · intro cNd hc
          rcases List.mem_append.mp hc with hc1 | hc2
          · exact hSlNoPe cNd hc1
          · simp only [List.mem_singleton] at hc2; subst hc2; exact ⟨id, id⟩
  rcases hMm with ⟨hLe5, hMmUnp, hLtMm, hInMm, hNoPeMm⟩
  have hLeTB_end : tB.2.2 ≤ mm.2.2 := hLe5
  have hLeTA_end : tA.2.2 ≤ mm.2.2 := Nat.le_trans hLe4 hLeTB_end
  have hLeB_end : pB.2.2 ≤ mm.2.2 := Nat.le_trans hLe3 hLeTA_end
  have hLeA_end : pA.2.2 ≤ mm.2.2 := Nat.le_trans hLe2 hLeB_end
  have hLeTot : nid ≤ mm.2.2 := Nat.le_trans hLe1 hLeA_end
  refine ⟨hLeTot, ?_, ?_, ?_⟩
  · intro cNd hc
    simp only [List.mem_append] at hc
    rcases hc with ((((hc | hc) | hc) | hc) | hc) | hc
    · exact nodesIdsLt_mono hLtA hLeA_end cNd hc
    · exact nodesIdsLt_mono hLtB hLeB_end cNd hc
    · exact nodesIdsLt_mono hLtTA hLeTA_end cNd hc
    · exact nodesIdsLt_mono hLtTB hLeTB_end cNd hc
    · exact hLtMm cNd hc
    · by_cases hU : (is4D && m != 1) = true
      · rw [ite_eq_then hU] at hc; simp only [List.mem_singleton] at hc; subst hc
        exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact (hMmUnp hU).2,
          Nat.lt_of_le_of_lt hOutLe (Nat.lt_of_lt_of_le hNidGt hLeTot)⟩
      · rw [ite_eq_else hU] at hc; cases hc
  · intro cNd hc u hu
    simp only [List.mem_append] at hc
    rcases hc with ((((hc | hc) | hc) | hc) | hc) | hc
    · exact hInA cNd hc u hu
    · exact hInB cNd hc u hu
    · exact hInTA cNd hc u hu
    · exact hInTB cNd hc u hu
    · exact hInMm cNd hc u hu
    · by_cases hU : (is4D && m != 1) = true
      · rw [ite_eq_then hU] at hc; simp only [List.mem_singleton] at hc; subst hc
        simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu
        exact Or.inr (hMmUnp hU).1
      · rw [ite_eq_else hU] at hc; cases hc
  · intro cNd hc hPe
    simp only [List.mem_append] at hc
    rcases hc with ((((hc | hc) | hc) | hc) | hc) | hc
    · exact absurd hPe (by intro h; rcases h with h1 | h2; exact (hNoPeA cNd hc).1 h1; exact (hNoPeA cNd hc).2 h2)
    · exact absurd hPe (by intro h; rcases h with h1 | h2; exact (hNoPeB cNd hc).1 h1; exact (hNoPeB cNd hc).2 h2)
    · exact absurd hPe (by intro h; rcases h with h1 | h2; exact (hNoPeTA cNd hc).1 h1; exact (hNoPeTA cNd hc).2 h2)
    · exact absurd hPe (by intro h; rcases h with h1 | h2; exact (hNoPeTB cNd hc).1 h1; exact (hNoPeTB cNd hc).2 h2)
    · exact absurd hPe (by intro h; rcases h with h1 | h2; exact (hNoPeMm cNd hc).1 h1; exact (hNoPeMm cNd hc).2 h2)
    · by_cases hU : (is4D && m != 1) = true
      · rw [ite_eq_then hU] at hc; simp only [List.mem_singleton] at hc; subst hc
        exact ⟨mm.2.1, List.mem_singleton.mpr rfl, Nat.lt_of_lt_of_le hNidGt (hMmUnp hU).1⟩
      · rw [ite_eq_else hU] at hc; cases hc

private def MatOnlyAddsGe (nid : ValueId) (mat mat' : CoreMatState) : Prop :=
  (∀ av, mat'.anchor? = some av → mat.anchor? = some av ∨ nid ≤ av) ∧
  (∀ p ∈ mat'.matCache, p ∈ mat.matCache ∨ nid ≤ p.2.2)

private theorem matOnlyAddsGe_refl (nid : ValueId) (mat : CoreMatState) :
    MatOnlyAddsGe nid mat mat :=
  ⟨fun _ h => Or.inl h, fun _ h => Or.inl h⟩

private theorem extractCoreConstBinary_pe_invariants
    {g : SSAGraph CoreOp} {envOF envCF : Env CoreQuantScalar}
    {bop : ElemBinaryOp} {outId rX cId : ValueId} {outLog xLog cSh : List Nat}
    {outDims xDims : TensorDims} {cWords : Array UInt16} {constOnLeft : Bool}
    {mat mat' : CoreMatState} {nid nid' : ValueId} {cNodes1 : List DagAneNode}
    (hCB : extractCoreConstBinary? bop outId outLog outDims rX xLog xDims cId cSh cWords
      constOnLeft mat nid = some (cNodes1, mat', nid'))
    (hNidGt : maxGraphValueId g < nid)
    (hMatAbove : MatStateAbove g nid mat)
    (hIn0Le : mat.in0Id ≤ maxGraphValueId g)
    (hRXLe : rX ≤ maxGraphValueId g)
    (hOutLe : outId ≤ maxGraphValueId g)
    (hOutEqOfX : envOF rX = envCF rX → envOF outId = envCF outId) :
    nid ≤ nid' ∧
    MatStateAbove g nid' mat' ∧
    mat'.in0Id = mat.in0Id ∧
    MatOnlyAddsGe nid mat mat' ∧
    NodesIdsLt nid' cNodes1 ∧
    InIdsAllowed g nid mat cNodes1 ∧
    ∀ cNd ∈ cNodes1, LocalPeStepOk g nid nid' mat mat' envOF envCF cNodes1 cNd := by
  unfold extractCoreConstBinary? at hCB
  split at hCB; · cases hCB
  split at hCB; · cases hCB
  split at hCB
  · rename_i xAlDims cDims hAlX hAlC
    split at hCB; · cases hCB
    replace hCB := ite_none_else_eq hCB
    cases hU : (if (outDims == xDims && (bop == .add || bop == .sub || bop == .mul || bop == .div)) = true
        then uniformFiniteF16? cWords else none) with
    | some scBits =>
      rw [hU] at hCB; dsimp only at hCB
      have hSinglePe : ∀ op, cNodes1 = [.unary rX outId outDims op] → mat' = mat → nid' = nid →
          nid ≤ nid' ∧ MatStateAbove g nid' mat' ∧ mat'.in0Id = mat.in0Id ∧
          MatOnlyAddsGe nid mat mat' ∧
          NodesIdsLt nid' cNodes1 ∧ InIdsAllowed g nid mat cNodes1 ∧
          ∀ cNd ∈ cNodes1, LocalPeStepOk g nid nid' mat mat' envOF envCF cNodes1 cNd := by
        intro op hN hM hId; subst hN; subst hM; subst hId
        refine ⟨Nat.le_refl _, hMatAbove, rfl, matOnlyAddsGe_refl _ _, ?_, ?_, ?_⟩
        · intro cNd hc; simp only [List.mem_singleton] at hc; subst hc
          exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
            by simp [DagAneNode.outId]; (try dsimp only [ValueId] at *; omega)⟩
        · intro cNd hc u hu; simp only [List.mem_singleton] at hc; subst hc
          simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inl hRXLe
        · intro cNd hc _; simp only [List.mem_singleton] at hc; subst hc
          exact Or.inl ⟨hOutLe, fun hIn => hOutEqOfX (hIn rX List.mem_cons_self).2⟩
      cases bop with
      | add | mul =>
        dsimp only at hCB
        split at hCB
        · cases hCB; exact hSinglePe _ rfl rfl rfl
        · cases hCB
      | sub =>
        dsimp only at hCB
        cases constOnLeft with
        | true =>
          by_cases hC1 : (Vane.Spec.Machine.f32ToF16 (f16ToF32Bits scBits) == scBits) = true
          · rw [ite_eq_then hC1] at hCB; cases hCB; exact hSinglePe _ rfl rfl rfl
          · rw [ite_eq_else hC1] at hCB; cases hCB
        | false =>
          by_cases hC1 : (Vane.Float16.f16IsFinite (Vane.Float16.negF16CanonicalZero scBits) &&
              Vane.Spec.Machine.f32ToF16 (f16ToF32Bits (Vane.Float16.negF16CanonicalZero scBits)) ==
              Vane.Float16.negF16CanonicalZero scBits) = true
          · rw [ite_eq_then hC1] at hCB; cases hCB; exact hSinglePe _ rfl rfl rfl
          · rw [ite_eq_else hC1] at hCB; cases hCB
      | div =>
        dsimp only at hCB
        cases hInv : extractNeActOp? (.lut .inverse) with
        | none => rw [hInv] at hCB; cases hCB
        | some invAct =>
          rw [hInv] at hCB; dsimp only at hCB
          cases constOnLeft with
          | false =>
            by_cases hC1 : ((scBits &&& 0x7fff) != 0 && Vane.Float16.f16IsFinite (invAct.eval scBits) &&
                Vane.Spec.Machine.f32ToF16 (f16ToF32Bits (invAct.eval scBits)) == invAct.eval scBits) = true
            · rw [ite_eq_then hC1] at hCB; cases hCB; exact hSinglePe _ rfl rfl rfl
            · rw [ite_eq_else hC1] at hCB; cases hCB
          | true =>
            by_cases hC1 : (Vane.Spec.Machine.f32ToF16 (f16ToF32Bits scBits) == scBits) = true
            · rw [ite_eq_then hC1] at hCB; cases hCB
              refine ⟨Nat.le_succ _, matStateAbove_mono hMatAbove (Nat.le_succ _), rfl,
                matOnlyAddsGe_refl nid mat, ?_, ?_, ?_⟩
              · intro cNd hc
                rcases List.mem_cons.mp hc with rfl | hc'
                · exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
                    Nat.lt_succ_self _⟩
                · simp only [List.mem_singleton] at hc'; subst hc'
                  exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
                    by simp [DagAneNode.outId]; (try dsimp only [ValueId] at *; omega)⟩
              · intro cNd hc u hu
                rcases List.mem_cons.mp hc with rfl | hc'
                · simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inl hRXLe
                · simp only [List.mem_singleton] at hc'; subst hc'
                  simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inr (Or.inr (Or.inr (Nat.le_refl _)))
              · intro cNd hc hPe
                rcases List.mem_cons.mp hc with rfl | hc'
                · exact absurd hPe (by rintro (h | h) <;> cases h)
                · simp only [List.mem_singleton] at hc'; subst hc'
                  exact Or.inr (Or.inl ⟨nid, List.mem_singleton.mpr rfl, hNidGt⟩)
            · rw [ite_eq_else hC1] at hCB; cases hCB
      | min | max => dsimp only at hCB; cases hCB
    | none =>
      rw [hU] at hCB; dsimp only at hCB
      by_cases hQ : (!q15BiasRoundtripOk cWords) = true
      · rw [ite_eq_then hQ] at hCB; cases hCB
      · rw [ite_eq_else hQ] at hCB
        have hMatStep :
            let r := match lookupMatConst mat.matCache cId cDims with
              | some existingVid => ([], existingVid, mat, nid)
              | none =>
                let (ancNodes, ancVid, ancOpt, nid0) :=
                  match mat.anchor? with
                  | some av => ([], av, some av, nid)
                  | none =>
                    let av := nid
                    ([DagAneNode.constAnchor mat.in0Id av mat.in0Dims], av, some av, nid + 1)
                let (chunkNodes, mv, nidC) := buildMaterializeConst4DDagNodes ancVid cDims cWords nid0
                (ancNodes ++ chunkNodes, mv,
                 { mat with anchor? := ancOpt, matCache := (cId, cDims, mv) :: mat.matCache }, nidC)
            nid ≤ r.2.2.2 ∧ maxGraphValueId g < r.2.1 ∧ r.2.1 < r.2.2.2 ∧
            MatStateAbove g r.2.2.2 r.2.2.1 ∧ r.2.2.1.in0Id = mat.in0Id ∧
            MatOnlyAddsGe nid mat r.2.2.1 ∧
            NodesIdsLt r.2.2.2 r.1 ∧ InIdsAllowed g nid mat r.1 ∧
            (∀ cNd ∈ r.1, ¬IsPurePeDagNode cNd ∧ ¬IsIdentityViewDagNode cNd) := by
          cases hL : lookupMatConst mat.matCache cId cDims with
          | some ev =>
            dsimp only
            have hMem := lookupMatConst_mem hL
            have hEvB := hMatAbove.2 _ hMem
            exact ⟨Nat.le_refl _, hEvB.1, hEvB.2, hMatAbove, rfl, matOnlyAddsGe_refl nid mat,
              (fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩
          | none =>
            dsimp only
            cases hA : mat.anchor? with
            | some av =>
              dsimp only
              have hAvB := hMatAbove.1 av hA
              have h4D := buildMaterializeConst4DDagNodes_props g av cDims cWords nid hAvB.2
              rcases h4D with ⟨hLeC, hMvGe, hMvLt, hLt4, hIn4, hNoPe4⟩
              let r4 := buildMaterializeConst4DDagNodes av cDims cWords nid
              refine ⟨hLeC, Nat.lt_of_lt_of_le hNidGt hMvGe, hMvLt, ?_, rfl, ?_, hLt4, ?_, hNoPe4⟩
              · refine ⟨fun av' hav' => by
                    cases hav'; exact ⟨hAvB.1, Nat.lt_of_lt_of_le hAvB.2 hLeC⟩,
                  fun p hp => by
                    rcases List.mem_cons.mp hp with rfl | hp'
                    · exact ⟨Nat.lt_of_lt_of_le hNidGt hMvGe, hMvLt⟩
                    · exact ⟨(hMatAbove.2 p hp').1, Nat.lt_of_lt_of_le (hMatAbove.2 p hp').2 hLeC⟩⟩
              · refine ⟨fun av' hav' => Or.inl (by rw [hA]; exact hav'), fun p hp => ?_⟩
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact Or.inr hMvGe
                · exact Or.inl hp'
              · intro cNd hc u hu
                rcases hIn4 cNd hc u hu with rfl | hGe
                · exact Or.inr (Or.inl hA)
                · exact Or.inr (Or.inr (Or.inr hGe))
            | none =>
              dsimp only
              have h4D := buildMaterializeConst4DDagNodes_props g nid cDims cWords (nid + 1) (Nat.lt_succ_self nid)
              rcases h4D with ⟨hLeC, hMvGe, hMvLt, hLt4, hIn4, hNoPe4⟩
              have hLeTot4 : nid ≤ (buildMaterializeConst4DDagNodes nid cDims cWords (nid + 1)).2.2 :=
                Nat.le_trans (Nat.le_succ _) hLeC
              have hMvGe0 : nid ≤ (buildMaterializeConst4DDagNodes nid cDims cWords (nid + 1)).2.1 :=
                Nat.le_trans (Nat.le_succ _) hMvGe
              refine ⟨hLeTot4, Nat.lt_of_lt_of_le hNidGt hMvGe0, hMvLt, ?_, rfl, ?_, ?_, ?_, ?_⟩
              · refine ⟨fun av' hav' => by cases hav'; exact ⟨hNidGt, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hLeC⟩,
                  fun p hp => by
                    rcases List.mem_cons.mp hp with rfl | hp'
                    · exact ⟨Nat.lt_of_lt_of_le hNidGt hMvGe0, hMvLt⟩
                    · exact ⟨(hMatAbove.2 p hp').1, Nat.lt_of_lt_of_le (hMatAbove.2 p hp').2 hLeTot4⟩⟩
              · refine ⟨fun av' hav' => Or.inr (by cases hav'; exact Nat.le_refl _), fun p hp => ?_⟩
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact Or.inr hMvGe0
                · exact Or.inl hp'
              · intro cNd hc
                rcases List.mem_cons.mp hc with rfl | hc'
                · exact ⟨fun u hu => by
                      simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu
                      exact Nat.lt_of_le_of_lt hIn0Le (Nat.lt_of_lt_of_le hNidGt hLeTot4),
                    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hLeC⟩
                · exact hLt4 cNd hc'
              · intro cNd hc u hu
                rcases List.mem_cons.mp hc with rfl | hc'
                · simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inl hIn0Le
                · rcases hIn4 cNd hc' u hu with rfl | hGe
                  · exact Or.inr (Or.inr (Or.inr (Nat.le_refl _)))
                  · exact Or.inr (Or.inr (Or.inr (Nat.le_trans (Nat.le_succ _) hGe)))
              · intro cNd hc
                rcases List.mem_cons.mp hc with rfl | hc'
                · exact ⟨id, id⟩
                · exact hNoPe4 cNd hc'
        rcases hMatStep with ⟨hLe1, hMvGt, hMvLt, hMat1, hIn01, hMatGe1, hLt1, hIn1, hNoPe1⟩
        let rm := match lookupMatConst mat.matCache cId cDims with
          | some existingVid => ([], existingVid, mat, nid)
          | none =>
            let (ancNodes, ancVid, ancOpt, nid0) :=
              match mat.anchor? with
              | some av => ([], av, some av, nid)
              | none =>
                let av := nid
                ([DagAneNode.constAnchor mat.in0Id av mat.in0Dims], av, some av, nid + 1)
            let (chunkNodes, mv, nidC) := buildMaterializeConst4DDagNodes ancVid cDims cWords nid0
            (ancNodes ++ chunkNodes, mv,
             { mat with anchor? := ancOpt, matCache := (cId, cDims, mv) :: mat.matCache }, nidC)
        have hMvAllowed : rm.2.1 ≤ maxGraphValueId g ∨ mat.anchor? = some rm.2.1 ∨
            (∃ cId d, (cId, d, rm.2.1) ∈ mat.matCache) ∨ nid ≤ rm.2.1 := by
          cases hL : lookupMatConst mat.matCache cId cDims with
          | some ev =>
            have hEq : rm.2.1 = ev := by simp [rm, hL]
            rw [hEq]; exact Or.inr (Or.inr (Or.inl ⟨cId, cDims, lookupMatConst_mem hL⟩))
          | none =>
            cases hA : mat.anchor? with
            | some av =>
              have hEq : rm.2.1 = (buildMaterializeConst4DDagNodes av cDims cWords nid).2.1 := by
                simp [rm, hL, hA]
              rw [hEq]
              exact Or.inr (Or.inr (Or.inr (buildMaterializeConst4DDagNodes_props g av cDims cWords nid (hMatAbove.1 av hA).2).2.1))
            | none =>
              have hEq : rm.2.1 = (buildMaterializeConst4DDagNodes nid cDims cWords (nid + 1)).2.1 := by
                simp [rm, hL, hA]
              rw [hEq]
              have hGe := (buildMaterializeConst4DDagNodes_props g nid cDims cWords (nid + 1) (Nat.lt_succ_self nid)).2.1
              exact Or.inr (Or.inr (Or.inr (Nat.le_trans (Nat.le_succ _) hGe)))
        have hRX_lt_rm : rX < rm.2.2.2 := Nat.lt_of_le_of_lt hRXLe (Nat.lt_of_lt_of_le hNidGt hLe1)
        have hOut_lt_rm : outId < rm.2.2.2 := Nat.lt_of_le_of_lt hOutLe (Nat.lt_of_lt_of_le hNidGt hLe1)
        cases hBop : coreBinaryToPeBinOp? bop with
        | some peBin =>
          rw [hBop] at hCB; cases hCB
          refine ⟨hLe1, hMat1, hIn01, hMatGe1, ?_, ?_, ?_⟩
          · intro cNd hc
            rcases List.mem_append.mp hc with hc1 | hc2
            · exact hLt1 cNd hc1
            · simp only [List.mem_singleton] at hc2; subst hc2
              refine ⟨fun u hu => ?_, hOut_lt_rm⟩
              simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu
              cases constOnLeft
              · rcases hu with rfl | rfl; exact hRX_lt_rm; exact hMvLt
              · rcases hu with rfl | rfl; exact hMvLt; exact hRX_lt_rm
          · intro cNd hc u hu
            rcases List.mem_append.mp hc with hc1 | hc2
            · exact hIn1 cNd hc1 u hu
            · simp only [List.mem_singleton] at hc2; subst hc2
              simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu
              cases constOnLeft
              · rcases hu with rfl | rfl; exact Or.inl hRXLe; exact hMvAllowed
              · rcases hu with rfl | rfl; exact hMvAllowed; exact Or.inl hRXLe
          · intro cNd hc hPe
            rcases List.mem_append.mp hc with hc1 | hc2
            · exact absurd hPe (by intro h; rcases h with h1 | h2; exact (hNoPe1 cNd hc1).1 h1; exact (hNoPe1 cNd hc1).2 h2)
            · simp only [List.mem_singleton] at hc2; subst hc2
              cases constOnLeft
              · exact Or.inr (Or.inl ⟨rm.2.1, List.mem_cons_of_mem _ List.mem_cons_self, hMvGt⟩)
              · exact Or.inr (Or.inl ⟨rm.2.1, List.mem_cons_self, hMvGt⟩)
        | none =>
          rw [hBop] at hCB; dsimp only at hCB
          cases hInv : extractNeActOp? (.lut .inverse) with
          | none => rw [hInv] at hCB; cases hCB
          | some invAct =>
            rw [hInv] at hCB; cases hCB
            refine ⟨Nat.le_trans hLe1 (Nat.le_succ _), matStateAbove_mono hMat1 (Nat.le_succ _), hIn01, hMatGe1, ?_, ?_, ?_⟩
            · intro cNd hc
              rcases List.mem_append.mp hc with hc1 | hc2
              · exact nodesIdsLt_mono hLt1 (Nat.le_succ _) cNd hc1
              · rcases List.mem_cons.mp hc2 with rfl | hc3
                · refine ⟨fun u hu => ?_, Nat.lt_succ_self _⟩
                  simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu
                  cases constOnLeft
                  · exact Nat.lt_succ_of_lt hMvLt
                  · exact Nat.lt_succ_of_lt hRX_lt_rm
                · simp only [List.mem_singleton] at hc3; subst hc3
                  refine ⟨fun u hu => ?_, Nat.lt_succ_of_lt hOut_lt_rm⟩
                  simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu
                  cases constOnLeft
                  · rcases hu with rfl | rfl; exact Nat.lt_succ_of_lt hRX_lt_rm; exact Nat.lt_succ_self _
                  · rcases hu with rfl | rfl; exact Nat.lt_succ_of_lt hMvLt; exact Nat.lt_succ_self _
            · intro cNd hc u hu
              rcases List.mem_append.mp hc with hc1 | hc2
              · exact hIn1 cNd hc1 u hu
              · rcases List.mem_cons.mp hc2 with rfl | hc3
                · simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu
                  cases constOnLeft; exact hMvAllowed; exact Or.inl hRXLe
                · simp only [List.mem_singleton] at hc3; subst hc3
                  simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu
                  cases constOnLeft
                  · rcases hu with rfl | rfl; exact Or.inl hRXLe; exact Or.inr (Or.inr (Or.inr hLe1))
                  · rcases hu with rfl | rfl; exact hMvAllowed; exact Or.inr (Or.inr (Or.inr hLe1))
            · intro cNd hc hPe
              rcases List.mem_append.mp hc with hc1 | hc2
              · exact absurd hPe (by intro h; rcases h with h1 | h2; exact (hNoPe1 cNd hc1).1 h1; exact (hNoPe1 cNd hc1).2 h2)
              · rcases List.mem_cons.mp hc2 with rfl | hc3
                · exact absurd hPe (by rintro (h | h) <;> cases h)
                · simp only [List.mem_singleton] at hc3; subst hc3
                  cases constOnLeft
                  · exact Or.inr (Or.inl ⟨rm.2.2.2, List.mem_cons_of_mem _ List.mem_cons_self, Nat.lt_of_lt_of_le hNidGt hLe1⟩)
                  · exact Or.inr (Or.inl ⟨rm.2.2.2, List.mem_cons_of_mem _ List.mem_cons_self, Nat.lt_of_lt_of_le hNidGt hLe1⟩)
  · cases hCB

private def CoreStepInv (g : SSAGraph CoreOp) (envOF envCF : Env CoreQuantScalar)
    (mat mat' : CoreMatState) (aEnv' : CoreAliasEnv) (cEnv' : CoreConstEnv)
    (nid nid' : ValueId) (cNodes1 : List DagAneNode) : Prop :=
  nid ≤ nid' ∧
  MatStateAbove g nid' mat' ∧
  mat'.in0Id = mat.in0Id ∧
  MatOnlyAddsGe nid mat mat' ∧
  AliasBound g aEnv' ∧
  AliasImpliesEq aEnv' envOF envCF ∧
  ConstEqFinal cEnv' envOF envCF ∧
  NodesIdsLt nid' cNodes1 ∧
  InIdsAllowed g nid mat cNodes1 ∧
  ∀ cNd ∈ cNodes1, LocalPeStepOk g nid nid' mat mat' envOF envCF cNodes1 cNd

private theorem slice_match_elim
    {rIn outId : ValueId} {inD outD : TensorDims} {outLog : List Nat}
    {envS envS' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nid nid' : ValueId}
    {cNodes1 : List DagAneNode} {P : Prop}
    (hAlias : cNodes1 = [] → aEnv' = (outId, rIn) :: aEnv → cEnv' = cEnv → mat' = mat → nid' = nid → P)
    (hSingle : ∀ cNd, cNodes1 = [cNd] → dagNodeInIds cNd = [rIn] → cNd.outId = outId →
      aEnv' = aEnv → cEnv' = cEnv → mat' = mat → nid' = nid → P) :
    ∀ (inL outL bL eL sL : List Nat),
      (match inL, outL, bL, eL, sL with
        | [1, _, _, _], [1, _, _, _], [0, c0, h0, w0], [1, c1, h1, w1], [1, sC, sH, 1] =>
          if sC >= 1 && sH >= 1 && w0 % 32 == 0 &&
             c0 < c1 && c1 <= inD.c &&
             h0 < h1 && h1 <= inD.h &&
             w0 < w1 && w1 <= inD.w &&
             outD.c == ceilDiv (c1 - c0) sC &&
             outD.h == ceilDiv (h1 - h0) sH &&
             outD.w == w1 - w0 then
            if c0 == 0 && h0 == 0 && w0 == 0 &&
               c1 == inD.c && h1 == inD.h && w1 == inD.w &&
               sC == 1 && sH == 1 then
              some ([], (outId, outLog, outD) :: envS, cEnv, (outId, rIn) :: aEnv, mat, nid)
            else
              let cStep := if outD.c == 1 then 1 else sC
              let hStep := if outD.h == 1 then 1 else sH
              if h0 == 0 && w0 == 0 && outD.h == inD.h && outD.w == inD.w &&
                 cStep == 1 && hStep == 1 then
                some ([DagAneNode.cSlice rIn outId inD outD c0], (outId, outLog, outD) :: envS, cEnv, aEnv, mat, nid)
              else
                some ([DagAneNode.slice4D rIn outId inD outD c0 h0 w0 cStep hStep], (outId, outLog, outD) :: envS, cEnv, aEnv, mat, nid)
          else none
        | [hIn, mIn, kIn], [hOut, mOut, kOut], [b0, b1, b2], [e0, e1, e2], [1, 1, 1] =>
          if b0 < e0 && e0 <= hIn && b1 < e1 && e1 <= mIn && b2 < e2 && e2 <= kIn &&
             hOut == e0 - b0 && mOut == e1 - b1 && kOut == e2 - b2 then
            if b0 == 0 && b1 == 0 && b2 == 0 && e0 == hIn && e1 == mIn && e2 == kIn then
              some ([], (outId, outLog, outD) :: envS, cEnv, (outId, rIn) :: aEnv, mat, nid)
            else if b0 == 0 && e0 == hIn && b1 == 0 && e1 == mIn && b2 % 32 == 0 then
              some ([DagAneNode.slice4D rIn outId inD outD 0 0 b2 1 1], (outId, outLog, outD) :: envS, cEnv, aEnv, mat, nid)
            else if b1 == 0 && e1 == mIn && b2 == 0 && e2 == kIn then
              some ([DagAneNode.cSlice rIn outId inD outD (b0 * mIn)], (outId, outLog, outD) :: envS, cEnv, aEnv, mat, nid)
            else none
          else none
        | [1, cIn], [1, cOut], [0, c0], [1, c1], [1, sC] =>
          if sC >= 1 && c0 < c1 && c1 <= cIn && cOut == ceilDiv (c1 - c0) sC then
            if c0 == 0 && c1 == cIn && sC == 1 then
              some ([], (outId, outLog, outD) :: envS, cEnv, (outId, rIn) :: aEnv, mat, nid)
            else
              let cStep := if cOut == 1 then 1 else sC
              if cStep == 1 then
                some ([DagAneNode.cSlice rIn outId inD outD c0], (outId, outLog, outD) :: envS, cEnv, aEnv, mat, nid)
              else
                some ([DagAneNode.slice4D rIn outId inD outD c0 0 0 cStep 1], (outId, outLog, outD) :: envS, cEnv, aEnv, mat, nid)
          else none
        | _, _, _, _, _ => none) = some (cNodes1, envS', cEnv', aEnv', mat', nid') → P := by
  intro inL outL bL eL sL hM
  split at hM
  · split at hM
    · split at hM
      · cases hM; exact hAlias rfl rfl rfl rfl rfl
      · dsimp only at hM; split at hM <;> split at hM <;> split at hM <;>
          (cases hM; exact hSingle _ rfl rfl rfl rfl rfl rfl rfl)
    · cases hM
  · split at hM
    · split at hM
      · cases hM; exact hAlias rfl rfl rfl rfl rfl
      · split at hM
        · cases hM; exact hSingle _ rfl rfl rfl rfl rfl rfl rfl
        · split at hM
          · cases hM; exact hSingle _ rfl rfl rfl rfl rfl rfl rfl
          · cases hM
    · cases hM
  · split at hM
    · split at hM
      · cases hM; exact hAlias rfl rfl rfl rfl rfl
      · dsimp only at hM; split at hM <;> split at hM <;>
          (cases hM; exact hSingle _ rfl rfl rfl rfl rfl rfl rfl)
    · cases hM
  · cases hM

private theorem if_none_eq_some {α : Type} {c : Bool} {e : Option α} {v : α}
    (h : (if c = true then none else e) = some v) : c = false ∧ e = some v := by
  cases c <;> simp at h ⊢; exact h

private theorem if_some_none_eq_some {α : Type} {c : Bool} {e : Option α} {v : α}
    (h : (if c = true then e else none) = some v) : c = true ∧ e = some v := by
  cases c <;> simp at h ⊢; exact h

private theorem extractCoreDagNode_pe_invariants
    {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {envInit envOF envCF : Env CoreQuantScalar}
    (hEvalO : evalNodes onnxCoreQuantSem envInit g.nodes.toList = some envOF)
    (hEvalC : evalNodes coreFp16QuantSem envInit g.nodes.toList = some envCF)
    {k : Nat} (hk : k < g.nodes.size)
    {allowLogical : Bool} {envS envS' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState} {nid nid' : ValueId}
    {cNodes1 : List DagAneNode}
    (hExt : extractCoreDagNode allowLogical envS cEnv aEnv mat nid g.nodes[k] =
      some (cNodes1, envS', cEnv', aEnv', mat', nid'))
    (hNidGt : maxGraphValueId g < nid)
    (hMatAbove : MatStateAbove g nid mat)
    (hIn0Le : mat.in0Id ≤ maxGraphValueId g)
    (hAliasB : AliasBound g aEnv)
    (hAliasEq : AliasImpliesEq aEnv envOF envCF)
    (hConstEq : ConstEqFinal cEnv envOF envCF) :
    CoreStepInv g envOF envCF mat mat' aEnv' cEnv' nid nid' cNodes1 := by
  have hNdMem : g.nodes[k] ∈ g.nodes.toList := by
    rw [← Array.getElem_toList hk]; exact List.getElem_mem _
  cases hOutList : g.nodes[k].outputs.toList with
  | nil => unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; cases hExt
  | cons o restO =>
    cases restO with
    | cons _ _ => unfold extractCoreDagNode at hExt; rw [hOutList] at hExt; cases hExt
    | nil =>
      rcases o with ⟨outId, outTy⟩
      have hOutLe : outId ≤ maxGraphValueId g :=
        node_out_le_maxGraphValueId hNdMem (by simp [hOutList])
      have hInLe : ∀ u ∈ g.nodes[k].inputs.toList, u ≤ maxGraphValueId g :=
        fun u hu => node_in_le_maxGraphValueId hNdMem hu
      have hAgreeNd : (∀ a, g.nodes[k].op ≠ .lut a) →
          (∀ u ∈ g.nodes[k].inputs.toList, envOF u = envCF u) →
          envOF outId = envCF outId :=
        fun hNL hIE => evalNodes_agree_at_node hwf hEvalO hEvalC hk hOutList hNL hIE
      have hNoOp : cNodes1 = [] → aEnv' = aEnv → cEnv' = cEnv → mat' = mat → nid' = nid →
          CoreStepInv g envOF envCF mat mat' aEnv' cEnv' nid nid' cNodes1 := by
        intro hN hA hC hM hI; subst hN; subst hA; subst hC; subst hM; subst hI
        exact ⟨Nat.le_refl _, hMatAbove, rfl, matOnlyAddsGe_refl _ _, hAliasB, hAliasEq, hConstEq,
          (fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩
      have hSingleGraph : ∀ (inId : ValueId) (cNd : DagAneNode),
          inId ∈ g.nodes[k].inputs.toList →
          cNodes1 = [cNd] →
          dagNodeInIds cNd = [resolveAlias aEnv inId] →
          cNd.outId = outId →
          (envOF inId = envCF inId → envOF outId = envCF outId) →
          aEnv' = aEnv → cEnv' = cEnv → mat' = mat → nid' = nid →
          CoreStepInv g envOF envCF mat mat' aEnv' cEnv' nid nid' cNodes1 := by
        intro inId cNd hInM hN hInIds hOutC hStep hA hC hM hI
        have hRLe : resolveAlias aEnv inId ≤ maxGraphValueId g := hAliasB inId (hInLe inId hInM)
        subst hN; subst hA; subst hC; subst hM; subst hI
        refine ⟨Nat.le_refl _, hMatAbove, rfl, matOnlyAddsGe_refl _ _, hAliasB, hAliasEq, hConstEq, ?_, ?_, ?_⟩
        · intro x hx; simp only [List.mem_singleton] at hx; subst hx
          exact ⟨fun u hu => by rw [hInIds] at hu; simp only [List.mem_singleton] at hu; subst hu; exact Nat.lt_of_le_of_lt hRLe hNidGt,
            by rw [hOutC]; exact Nat.lt_of_le_of_lt hOutLe hNidGt⟩
        · intro x hx u hu; simp only [List.mem_singleton] at hx; subst hx
          rw [hInIds] at hu; simp only [List.mem_singleton] at hu; subst hu; exact Or.inl hRLe
        · intro x hx _; simp only [List.mem_singleton] at hx; subst hx
          rw [hOutC, hInIds]
          exact Or.inl ⟨hOutLe, fun hIn => hStep (hAliasEq inId (hIn _ List.mem_cons_self).2)⟩
      have hNonPeList : ∀ (cNd : DagAneNode),
          cNodes1 = [cNd] →
          (∀ u ∈ dagNodeInIds cNd, u ≤ maxGraphValueId g) →
          cNd.outId = outId →
          ¬IsPurePeDagNode cNd → ¬IsIdentityViewDagNode cNd →
          aEnv' = aEnv → cEnv' = cEnv → mat' = mat → nid' = nid →
          CoreStepInv g envOF envCF mat mat' aEnv' cEnv' nid nid' cNodes1 := by
        intro cNd hN hInAll hOutC hNP1 hNP2 hA hC hM hI
        subst hN; subst hA; subst hC; subst hM; subst hI
        refine ⟨Nat.le_refl _, hMatAbove, rfl, matOnlyAddsGe_refl _ _, hAliasB, hAliasEq, hConstEq, ?_, ?_, ?_⟩
        · intro x hx; simp only [List.mem_singleton] at hx; subst hx
          exact ⟨fun u hu => Nat.lt_of_le_of_lt (hInAll u hu) hNidGt, by rw [hOutC]; exact Nat.lt_of_le_of_lt hOutLe hNidGt⟩
        · intro x hx u hu; simp only [List.mem_singleton] at hx; subst hx; exact Or.inl (hInAll u hu)
        · intro x hx hPe; simp only [List.mem_singleton] at hx; subst hx
          rcases hPe with h1 | h2; exact absurd h1 hNP1; exact absurd h2 hNP2
      cases hOp : g.nodes[k].op with
      | const payload =>
        unfold extractCoreDagNode at hExt; rw [hOutList, hOp] at hExt; dsimp only at hExt
        split at hExt; · cases hExt
        cases payload with
        | quant q =>
          dsimp only at hExt
          split at hExt; · cases hExt
          split at hExt
          · split at hExt
            · cases hExt
              exact ⟨Nat.le_refl _, ⟨hMatAbove.1, hMatAbove.2⟩, rfl,
                ⟨fun _ h => Or.inl h, fun _ h => Or.inl h⟩,
                hAliasB, hAliasEq, hConstEq,
                (fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩
            · cases hExt
          · cases hExt
        | fp16 _ | f32 _ =>
          dsimp only at hExt
          split at hExt
          · cases hExt
          · rename_i hNotBad
            have hInE : g.nodes[k].inputs.isEmpty = true := by
              cases hE : g.nodes[k].inputs.isEmpty with
              | true => rfl
              | false =>
                exfalso; apply hNotBad
                simp [hE]
            have hInNil : g.nodes[k].inputs.toList = [] := by
              have hSz : g.nodes[k].inputs.size = 0 := by
                simpa [Array.isEmpty_iff] using hInE
              exact List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; exact hSz)
            split at hExt
            · cases hExt
              have hOutEq : envOF outId = envCF outId :=
                hAgreeNd (fun _ h => by rw [hOp] at h; cases h) (fun u hu => by rw [hInNil] at hu; cases hu)
              exact ⟨Nat.le_refl _, hMatAbove, rfl, matOnlyAddsGe_refl _ _, hAliasB, hAliasEq,
                constEqFinal_cons hConstEq hOutEq,
                (fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩
            · cases hExt
      | dequantize fmt =>
        unfold extractCoreDagNode at hExt; rw [hOutList, hOp] at hExt; dsimp only at hExt
        split at hExt; · cases hExt
        split at hExt; · cases hExt
        split at hExt
        · split at hExt
          · split at hExt
            · cases hExt
              exact ⟨Nat.le_refl _, ⟨hMatAbove.1, hMatAbove.2⟩, rfl,
                ⟨fun _ h => Or.inl h, fun _ h => Or.inl h⟩, hAliasB, hAliasEq, hConstEq,
                (fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩
            · cases hExt
          · cases hExt
        · cases hExt
      | elemUnary uop =>
        unfold extractCoreDagNode at hExt; rw [hOutList, hOp] at hExt; dsimp only at hExt
        split at hExt; · cases hExt
        split at hExt; · cases hExt
        cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
        | none => rw [hOD] at hExt; cases hExt
        | some outD =>
          rw [hOD] at hExt; dsimp only at hExt
          cases hIL : g.nodes[k].inputs.toList with
          | nil => rw [hIL] at hExt; cases hExt
          | cons inId restI =>
            cases restI with
            | cons _ _ => rw [hIL] at hExt; cases hExt
            | nil =>
              rw [hIL] at hExt; dsimp only at hExt
              cases hInS : lookupLogicalShape envS inId with
              | none => rw [hInS] at hExt; cases hExt
              | some p =>
                rw [hInS] at hExt; dsimp only at hExt
                split at hExt; · cases hExt
                cases hC : coreUnaryToDagOp? uop with
                | some dagOp =>
                  rw [hC] at hExt; cases hExt
                  exact hSingleGraph inId _ (by rw [hIL]; simp) rfl rfl rfl
                    (fun hIE => hAgreeNd (fun _ h => by rw [hOp] at h; cases h)
                      (fun u hu => by rw [hIL] at hu; simp only [List.mem_singleton] at hu; subst hu; exact hIE))
                    rfl rfl rfl rfl
                | none =>
                  rw [hC] at hExt; dsimp only at hExt
                  have hRLe : resolveAlias aEnv inId ≤ maxGraphValueId g :=
                    hAliasB inId (hInLe inId (by rw [hIL]; simp))
                  cases uop with
                  | log =>
                    dsimp only at hExt
                    split at hExt
                    · cases hExt
                      refine ⟨Nat.le_succ _, matStateAbove_mono hMatAbove (Nat.le_succ _), rfl,
                        matOnlyAddsGe_refl nid mat, hAliasB, hAliasEq, hConstEq, ?_, ?_, ?_⟩
                      · intro cNd hc
                        rcases List.mem_cons.mp hc with rfl | hc'
                        · exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
                            Nat.lt_succ_self _⟩
                        · simp only [List.mem_singleton] at hc'; subst hc'
                          exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
                            by simp [DagAneNode.outId]; (try dsimp only [ValueId] at *; omega)⟩
                      · intro cNd hc u hu
                        rcases List.mem_cons.mp hc with rfl | hc'
                        · simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inl hRLe
                        · simp only [List.mem_singleton] at hc'; subst hc'
                          simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu
                          exact Or.inr (Or.inr (Or.inr (Nat.le_refl _)))
                      · intro cNd hc hPe
                        rcases List.mem_cons.mp hc with rfl | hc'
                        · exact absurd hPe (by rintro (h | h) <;> cases h)
                        · simp only [List.mem_singleton] at hc'; subst hc'
                          exact Or.inr (Or.inl ⟨nid, List.mem_singleton.mpr rfl, hNidGt⟩)
                    · cases hExt
                  | softplus =>
                    dsimp only at hExt
                    split at hExt
                    · cases hExt
                      refine ⟨by (try dsimp only [ValueId] at *; omega), matStateAbove_mono hMatAbove (by (try dsimp only [ValueId] at *; omega)), rfl,
                        matOnlyAddsGe_refl nid mat, hAliasB, hAliasEq, hConstEq, ?_, ?_, ?_⟩
                      · intro cNd hc
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                        rcases hc with rfl | rfl | rfl | rfl <;>
                          exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
                            by simp [DagAneNode.outId]; (try dsimp only [ValueId] at *; omega)⟩
                      · intro cNd hc u hu
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                        rcases hc with rfl | rfl | rfl | rfl
                        · simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inl hRLe
                        · simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inr (Or.inr (Or.inr (by (try dsimp only [ValueId] at *; omega))))
                        · simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inr (Or.inr (Or.inr (by (try dsimp only [ValueId] at *; omega))))
                        · simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inr (Or.inr (Or.inr (by (try dsimp only [ValueId] at *; omega))))
                      · intro cNd hc hPe
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                        rcases hc with rfl | rfl | rfl | rfl
                        · exact absurd hPe (by rintro (h | h) <;> cases h)
                        · exact Or.inr (Or.inl ⟨nid, List.mem_singleton.mpr rfl, hNidGt⟩)
                        · exact absurd hPe (by rintro (h | h) <;> cases h)
                        · exact Or.inr (Or.inl ⟨nid + 2, List.mem_singleton.mpr rfl, by (try dsimp only [ValueId] at *; omega)⟩)
                    · cases hExt
                  | _ => dsimp only at hExt; cases hExt
      | elemBinary bop =>
        unfold extractCoreDagNode at hExt; rw [hOutList, hOp] at hExt; dsimp only at hExt
        split at hExt; · cases hExt
        split at hExt; · cases hExt
        cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
        | none => rw [hOD] at hExt; cases hExt
        | some outD =>
          rw [hOD] at hExt; dsimp only at hExt
          cases hIL : g.nodes[k].inputs.toList with
          | nil => rw [hIL] at hExt; cases hExt
          | cons xId r1 =>
            cases r1 with
            | nil => rw [hIL] at hExt; cases hExt
            | cons zId r2 =>
              cases r2 with
              | cons _ _ => rw [hIL] at hExt; cases hExt
              | nil =>
                rw [hIL] at hExt; dsimp only at hExt
                have hXLe : xId ≤ maxGraphValueId g := hInLe xId (by rw [hIL]; simp)
                have hZLe : zId ≤ maxGraphValueId g := hInLe zId (by rw [hIL]; simp)
                have hRXLe : resolveAlias aEnv xId ≤ maxGraphValueId g := hAliasB xId hXLe
                have hRZLe : resolveAlias aEnv zId ≤ maxGraphValueId g := hAliasB zId hZLe
                cases hXS : lookupLogicalShape envS xId with
                | some pX =>
                  cases hZS : lookupLogicalShape envS zId with
                  | some pZ =>
                    rw [hXS, hZS] at hExt; dsimp only at hExt
                    split at hExt; · cases hExt
                    cases hB : coreBinaryToPeBinOp? bop with
                    | some peBin =>
                      rw [hB] at hExt; cases hExt
                      refine ⟨Nat.le_refl _, hMatAbove, rfl, matOnlyAddsGe_refl nid mat, hAliasB, hAliasEq, hConstEq, ?_, ?_, ?_⟩
                      · intro cNd hc; simp only [List.mem_singleton] at hc; subst hc
                        refine ⟨fun u hu => ?_, by simp [DagAneNode.outId]; (try dsimp only [ValueId] at *; omega)⟩
                        simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu
                        rcases hu with rfl | rfl <;> (try dsimp only [ValueId] at *; omega)
                      · intro cNd hc u hu; simp only [List.mem_singleton] at hc; subst hc
                        simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu
                        rcases hu with rfl | rfl; exact Or.inl hRXLe; exact Or.inl hRZLe
                      · intro cNd hc _; simp only [List.mem_singleton] at hc; subst hc
                        refine Or.inl ⟨hOutLe, fun hIn => ?_⟩
                        have hXE := hAliasEq xId (hIn _ List.mem_cons_self).2
                        have hZE := hAliasEq zId (hIn _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
                        exact hAgreeNd (fun _ h => by rw [hOp] at h; cases h) (fun u hu => by
                          rw [hIL] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                          rcases hu with rfl | rfl; exact hXE; exact hZE)
                    | none =>
                      rw [hB] at hExt; dsimp only at hExt
                      cases bop with
                      | div =>
                        split at hExt
                        · cases hExt
                        · cases hExt
                          refine ⟨Nat.le_succ _, matStateAbove_mono hMatAbove (Nat.le_succ _), rfl,
                            matOnlyAddsGe_refl nid mat, hAliasB, hAliasEq, hConstEq, ?_, ?_, ?_⟩
                          · intro cNd hc
                            rcases List.mem_cons.mp hc with rfl | hc'
                            · exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
                                Nat.lt_succ_self _⟩
                            · simp only [List.mem_singleton] at hc'; subst hc'
                              refine ⟨fun u hu => ?_, by simp [DagAneNode.outId]; (try dsimp only [ValueId] at *; omega)⟩
                              simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu
                              rcases hu with rfl | rfl <;> (try dsimp only [ValueId] at *; omega)
                          · intro cNd hc u hu
                            rcases List.mem_cons.mp hc with rfl | hc'
                            · simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inl hRZLe
                            · simp only [List.mem_singleton] at hc'; subst hc'
                              simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu
                              rcases hu with rfl | rfl; exact Or.inl hRXLe; exact Or.inr (Or.inr (Or.inr (Nat.le_refl _)))
                          · intro cNd hc hPe
                            rcases List.mem_cons.mp hc with rfl | hc'
                            · exact absurd hPe (by rintro (h | h) <;> cases h)
                            · simp only [List.mem_singleton] at hc'; subst hc'
                              exact Or.inr (Or.inl ⟨nid, by simp [dagNodeInIds], hNidGt⟩)
                      | _ => cases hB
                  | none =>
                    rw [hXS, hZS] at hExt; dsimp only at hExt
                    cases hCZ : lookupCoreConst cEnv zId with
                    | none => rw [hCZ] at hExt; cases hExt
                    | some cEnt =>
                      rw [hCZ] at hExt; dsimp only at hExt
                      cases hCB : extractCoreConstBinary? bop outId outTy.shape.toList outD
                          (resolveAlias aEnv xId) pX.1 pX.2 zId cEnt.1 cEnt.2 false mat nid with
                      | none => rw [hCB] at hExt; cases hExt
                      | some res =>
                        rw [hCB] at hExt; cases hExt
                        have hZE : envOF zId = envCF zId := hConstEq zId (by simp [hCZ])
                        obtain ⟨h1, h2, h3, h3m, h4, h5, h6⟩ := extractCoreConstBinary_pe_invariants
                          hCB hNidGt hMatAbove hIn0Le hRXLe hOutLe
                          (fun hRXE => hAgreeNd (fun _ h => by rw [hOp] at h; cases h) (fun u hu => by
                            rw [hIL] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                            rcases hu with hU | hU
                            · rw [hU]; exact hAliasEq xId hRXE
                            · rw [hU]; exact hZE))
                        exact ⟨h1, h2, h3, h3m, hAliasB, hAliasEq, hConstEq, h4, h5, h6⟩
                | none =>
                  cases hZS : lookupLogicalShape envS zId with
                  | none => rw [hXS, hZS] at hExt; cases hExt
                  | some pZ =>
                    rw [hXS, hZS] at hExt; dsimp only at hExt
                    cases hCX : lookupCoreConst cEnv xId with
                    | none => rw [hCX] at hExt; cases hExt
                    | some cEnt =>
                      rw [hCX] at hExt; dsimp only at hExt
                      cases hCB : extractCoreConstBinary? bop outId outTy.shape.toList outD
                          (resolveAlias aEnv zId) pZ.1 pZ.2 xId cEnt.1 cEnt.2 true mat nid with
                      | none => rw [hCB] at hExt; cases hExt
                      | some res =>
                        rw [hCB] at hExt; cases hExt
                        have hXE : envOF xId = envCF xId := hConstEq xId (by simp [hCX])
                        obtain ⟨h1, h2, h3, h3m, h4, h5, h6⟩ := extractCoreConstBinary_pe_invariants
                          hCB hNidGt hMatAbove hIn0Le hRZLe hOutLe
                          (fun hRZE => hAgreeNd (fun _ h => by rw [hOp] at h; cases h) (fun u hu => by
                            rw [hIL] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                            rcases hu with hU | hU
                            · rw [hU]; exact hXE
                            · rw [hU]; exact hAliasEq zId hRZE))
                        exact ⟨h1, h2, h3, h3m, hAliasB, hAliasEq, hConstEq, h4, h5, h6⟩
      | lut actSpec =>
        unfold extractCoreDagNode at hExt; rw [hOutList, hOp] at hExt; dsimp only at hExt
        split at hExt; · cases hExt
        split at hExt; · cases hExt
        cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
        | none => rw [hOD] at hExt; cases hExt
        | some outD =>
          rw [hOD] at hExt; dsimp only at hExt
          cases hIL : g.nodes[k].inputs.toList with
          | nil => rw [hIL] at hExt; cases hExt
          | cons inId r1 =>
            cases r1 with
            | cons _ _ => rw [hIL] at hExt; cases hExt
            | nil =>
              rw [hIL] at hExt; dsimp only at hExt
              split at hExt
              · split at hExt; · cases hExt
                cases hExt
                exact hNonPeList _ rfl
                  (fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu
                                  exact hAliasB inId (hInLe inId (by rw [hIL]; simp)))
                  rfl id id rfl rfl rfl rfl
              · cases hExt
      | conv kh kw sh sw pads groups hasBias act =>
        unfold extractCoreDagNode at hExt; rw [hOutList, hOp] at hExt; dsimp only at hExt
        obtain ⟨_, hExt⟩ := if_none_eq_some hExt
        obtain ⟨_, hExt⟩ := if_none_eq_some hExt
        cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
        | none => rw [hOD] at hExt; cases hExt
        | some outD =>
          rw [hOD] at hExt; dsimp only at hExt
          split at hExt; · cases hExt
          rename_i xId wId bId? hParsed
          have hxM : xId ∈ g.nodes[k].inputs.toList := by
            cases hIL : g.nodes[k].inputs.toList with
            | nil => rw [hIL] at hParsed; cases hParsed
            | cons a r1 =>
              cases r1 with
              | nil => rw [hIL] at hParsed; cases hParsed
              | cons b r2 =>
                cases r2 with
                | nil =>
                  rw [hIL] at hParsed; cases hasBias <;> simp at hParsed
                  rcases hParsed with ⟨rfl, _, _⟩; exact List.mem_cons_self
                | cons c r3 =>
                  cases r3 with
                  | nil =>
                    rw [hIL] at hParsed; cases hasBias <;> simp at hParsed
                    rcases hParsed with ⟨rfl, _, _⟩; exact List.mem_cons_self
                  | cons _ _ => rw [hIL] at hParsed; cases hParsed
          have hRLe : resolveAlias aEnv xId ≤ maxGraphValueId g := hAliasB xId (hInLe xId hxM)
          cases hXS : lookupLogicalShape envS xId with
          | none => rw [hXS] at hExt; cases hExt
          | some pX =>
            rw [hXS] at hExt; dsimp only at hExt
            cases hCW : lookupCoreConst cEnv wId with
            | some wEnt =>
              rw [hCW] at hExt; dsimp only at hExt
              cases hAct : extractConvAct? act with
              | none => rw [hAct] at hExt; cases hExt
              | some actDesc =>
                rw [hAct] at hExt; dsimp only at hExt
                obtain ⟨_, hExt⟩ := if_none_eq_some hExt
                cases hGeom : checkCoreConvGeom? pX.2 outD kh kw sh sw pads groups with
                | none => rw [hGeom] at hExt; cases hExt
                | some geom =>
                  rw [hGeom] at hExt; dsimp only at hExt
                  obtain ⟨_, hExt⟩ := if_none_eq_some hExt
                  cases bId? with
                  | none =>
                    dsimp only at hExt
                    obtain ⟨_, hExt⟩ := if_some_none_eq_some hExt
                    cases hExt
                    exact hNonPeList _ rfl
                      (fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact hRLe)
                      rfl id id rfl rfl rfl rfl
                  | some bId =>
                    dsimp only at hExt
                    cases hCB : lookupCoreConst cEnv bId with
                    | none => rw [hCB] at hExt; cases hExt
                    | some bEnt =>
                      rw [hCB] at hExt; dsimp only at hExt
                      obtain ⟨_, hExt⟩ := if_none_eq_some hExt
                      obtain ⟨_, hExt⟩ := if_some_none_eq_some hExt
                      cases hExt
                      exact hNonPeList _ rfl
                        (fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact hRLe)
                        rfl id id rfl rfl rfl rfl
            | none =>
              rw [hCW] at hExt; dsimp only at hExt
              cases hQW : lookupCoreQuant mat.qEnv wId with
              | none => rw [hQW] at hExt; cases hExt
              | some qEnt =>
                rcases qEnt with ⟨isD, wSh, qW⟩
                cases isD with
                | false => rw [hQW] at hExt; cases hExt
                | true =>
                  rw [hQW] at hExt
                  cases hAct : extractConvAct? act with
                  | none => rw [hAct] at hExt; cases hExt
                  | some actDesc =>
                    rw [hAct] at hExt; dsimp only at hExt
                    obtain ⟨_, hExt⟩ := if_none_eq_some hExt
                    cases hGeom : checkCoreConvGeom? pX.2 outD kh kw 1 1 pads 1 with
                    | none => rw [hGeom] at hExt; cases hExt
                    | some geom =>
                      rcases geom with ⟨pt, pl, isDw⟩
                      cases isDw with
                      | true => rw [hGeom] at hExt; cases hExt
                      | false =>
                        rw [hGeom] at hExt; dsimp only at hExt
                        cases bId? with
                        | none =>
                          dsimp only at hExt; cases hExt
                          exact hNonPeList _ rfl
                            (fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact hRLe)
                            rfl id id rfl rfl rfl rfl
                        | some bId =>
                          dsimp only at hExt
                          cases hCB : lookupCoreConst cEnv bId with
                          | none => rw [hCB] at hExt; cases hExt
                          | some bEnt =>
                            rw [hCB] at hExt; dsimp only at hExt
                            obtain ⟨_, hExt⟩ := if_some_none_eq_some hExt
                            cases hExt
                            exact hNonPeList _ rfl
                              (fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact hRLe)
                              rfl id id rfl rfl rfl rfl
      | pool kind kh kw sh sw pad excl =>
        unfold extractCoreDagNode at hExt; rw [hOutList, hOp] at hExt; dsimp only at hExt
        obtain ⟨_, hExt⟩ := if_none_eq_some hExt
        obtain ⟨_, hExt⟩ := if_none_eq_some hExt
        cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
        | none => rw [hOD] at hExt; cases hExt
        | some outD =>
          rw [hOD] at hExt; dsimp only at hExt
          obtain ⟨_, hExt⟩ := if_none_eq_some hExt
          cases hIL : g.nodes[k].inputs.toList with
          | nil => rw [hIL] at hExt; cases hExt
          | cons inId r1 =>
            cases r1 with
            | cons _ _ => rw [hIL] at hExt; cases hExt
            | nil =>
              rw [hIL] at hExt; dsimp only at hExt
              cases hInS : lookupLogicalShape envS inId with
              | none => rw [hInS] at hExt; cases hExt
              | some p =>
                rw [hInS] at hExt; dsimp only at hExt
                obtain ⟨_, hExt⟩ := if_none_eq_some hExt
                cases hRP : resolvePoolBackend { target := .h16, op := kind, dims := p.2, kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl } with
                | error _ => rw [hRP] at hExt; cases hExt
                | ok bkPair =>
                  rcases bkPair with ⟨bk, gh, gw⟩
                  rw [hRP] at hExt; dsimp only at hExt
                  obtain ⟨_, hExt⟩ := if_some_none_eq_some hExt
                  cases bk with
                  | pePool | nePool | peReduceGlobal =>
                    dsimp only at hExt
                    obtain ⟨_, hExt⟩ := if_some_none_eq_some hExt
                    cases hExt
                    exact hSingleGraph inId _ (by rw [hIL]; exact List.mem_cons_self) rfl rfl rfl
                      (fun hIE => hAgreeNd (fun _ h => by rw [hOp] at h; cases h)
                        (fun u hu => by rw [hIL] at hu; simp only [List.mem_singleton] at hu; subst hu; exact hIE))
                      rfl rfl rfl rfl
      | reduce rop axes keepDims eps =>
        unfold extractCoreDagNode at hExt; rw [hOutList, hOp] at hExt; dsimp only at hExt
        obtain ⟨_, hExt⟩ := if_none_eq_some hExt
        obtain ⟨_, hExt⟩ := if_none_eq_some hExt
        cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
        | none => rw [hOD] at hExt; cases hExt
        | some outD =>
          rw [hOD] at hExt; dsimp only at hExt
          by_cases hKD : (!keepDims) = true
          · rw [ite_eq_then hKD] at hExt; cases hExt
          · rw [ite_eq_else hKD] at hExt
            cases hIL : g.nodes[k].inputs.toList with
            | nil => rw [hIL] at hExt; cases hExt
            | cons inId r1 =>
              cases r1 with
              | cons _ _ => rw [hIL] at hExt; cases hExt
              | nil =>
                rw [hIL] at hExt; dsimp only at hExt
                cases hInS : lookupLogicalShape envS inId with
                | none => rw [hInS] at hExt; cases hExt
                | some p =>
                  rw [hInS] at hExt; dsimp only at hExt
                  have hRLe : resolveAlias aEnv inId ≤ maxGraphValueId g :=
                    hAliasB inId (hInLe inId (by rw [hIL]; simp))
                  cases hAx : parseCoreReduceAxesLogical? p.1.length axes with
                  | none => rw [hAx] at hExt; cases hExt
                  | some ax =>
                    rcases ax with ⟨rc, rh, rw_⟩
                    rw [hAx] at hExt; dsimp only at hExt
                    by_cases hExp : (expectedReduceLogicalShape? p.1 rc rh rw_ != some outTy.shape.toList) = true
                    · rw [ite_eq_then hExp] at hExt; cases hExt
                    · rw [ite_eq_else hExp] at hExt
                      by_cases hDimBad : (outD.c != (if rc then 1 else p.2.c) ||
                          outD.h != (if rh then 1 else p.2.h) || outD.w != (if rw_ then 1 else p.2.w)) = true
                      · rw [ite_eq_then hDimBad] at hExt; cases hExt
                      · rw [ite_eq_else hDimBad] at hExt
                        by_cases hW : (rw_ || p.2.w == 1) = true
                        · rw [ite_eq_then hW] at hExt
                          split at hExt
                          · cases hExt
                            exact hSingleGraph inId _ (by rw [hIL]; simp) rfl rfl rfl
                              (fun hIE => hAgreeNd (fun _ h => by rw [hOp] at h; cases h)
                                (fun u hu => by rw [hIL] at hu; simp only [List.mem_singleton] at hu; subst hu; exact hIE))
                              rfl rfl rfl rfl
                          · cases hExt
                        · rw [ite_eq_else hW] at hExt
                          by_cases hCh : (rc && !rh && !rw_ && p.2.w > 1) = true
                          · rw [ite_eq_then hCh] at hExt
                            by_cases hSup : rop.isNeChannelSupported = true
                            · rw [ite_eq_then hSup] at hExt
                              cases rop with
                              | max | min | sum =>
                                dsimp only at hExt
                                split at hExt
                                · cases hExt
                                  exact hNonPeList _ rfl
                                    (fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact hRLe)
                                    rfl id id rfl rfl rfl rfl
                                · cases hExt
                              | mean =>
                                dsimp only at hExt
                                split at hExt
                                · split at hExt
                                  · cases hExt
                                    exact hNonPeList _ rfl
                                      (fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact hRLe)
                                      rfl id id rfl rfl rfl rfl
                                  · cases hExt
                                · cases hExt
                              | _ => dsimp only at hExt; cases hExt
                            · rw [ite_eq_else hSup] at hExt
                              by_cases hCLe : p.2.c ≤ 65535
                              · rw [ite_eq_then hCLe] at hExt
                                cases rop with
                                | rsqrtMeanSquare | rsqrtSumSquare =>
                                  dsimp only at hExt
                                  split at hExt; · cases hExt
                                  split at hExt; · cases hExt
                                  · split at hExt
                                    · cases hExt
                                      refine ⟨by (try dsimp only [ValueId] at *; omega), matStateAbove_mono hMatAbove (by (try dsimp only [ValueId] at *; omega)), rfl,
                                        matOnlyAddsGe_refl nid mat, hAliasB, hAliasEq, hConstEq, ?_, ?_, ?_⟩
                                      · intro cNd hc
                                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                                        rcases hc with rfl | rfl | rfl <;>
                                          exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
                                            by simp [DagAneNode.outId]; (try dsimp only [ValueId] at *; omega)⟩
                                      · intro cNd hc u hu
                                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                                        rcases hc with rfl | rfl | rfl
                                        · simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inl hRLe
                                        · simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inr (Or.inr (Or.inr (by (try dsimp only [ValueId] at *; omega))))
                                        · simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inr (Or.inr (Or.inr (by (try dsimp only [ValueId] at *; omega))))
                                      · intro cNd hc hPe
                                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                                        rcases hc with rfl | rfl | rfl
                                        · refine Or.inr (Or.inr ⟨Nat.le_refl _, by simp only [DagAneNode.outId]; (try dsimp only [ValueId] at *; omega), rfl, fun cNd2 hc2 hPe2 => ?_⟩)
                                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc2
                                          rcases hc2 with rfl | rfl | rfl
                                          · simp only [DagAneNode.outId, dagNodeInIds, List.mem_singleton]; (try dsimp only [ValueId] at *; omega)
                                          · exact absurd hPe2 (by rintro (h | h) <;> cases h)
                                          · exact absurd hPe2 (by rintro (h | h) <;> cases h)
                                        · exact absurd hPe (by rintro (h | h) <;> cases h)
                                        · exact absurd hPe (by rintro (h | h) <;> cases h)
                                    · cases hExt
                                      refine ⟨by (try dsimp only [ValueId] at *; omega), matStateAbove_mono hMatAbove (by (try dsimp only [ValueId] at *; omega)), rfl,
                                        matOnlyAddsGe_refl nid mat, hAliasB, hAliasEq, hConstEq, ?_, ?_, ?_⟩
                                      · intro cNd hc
                                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                                        rcases hc with rfl | rfl | rfl | rfl <;>
                                          exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
                                            by simp [DagAneNode.outId]; (try dsimp only [ValueId] at *; omega)⟩
                                      · intro cNd hc u hu
                                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                                        rcases hc with rfl | rfl | rfl | rfl
                                        · simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inl hRLe
                                        · simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inr (Or.inr (Or.inr (by (try dsimp only [ValueId] at *; omega))))
                                        · simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inr (Or.inr (Or.inr (by (try dsimp only [ValueId] at *; omega))))
                                        · simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inr (Or.inr (Or.inr (by (try dsimp only [ValueId] at *; omega))))
                                      · intro cNd hc hPe
                                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                                        rcases hc with rfl | rfl | rfl | rfl
                                        · refine Or.inr (Or.inr ⟨Nat.le_refl _, by simp only [DagAneNode.outId]; (try dsimp only [ValueId] at *; omega), rfl, fun cNd2 hc2 hPe2 => ?_⟩)
                                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc2
                                          rcases hc2 with rfl | rfl | rfl | rfl
                                          · simp only [DagAneNode.outId, dagNodeInIds, List.mem_singleton]; (try dsimp only [ValueId] at *; omega)
                                          · exact absurd hPe2 (by rintro (h | h) <;> cases h)
                                          · simp only [DagAneNode.outId, dagNodeInIds, List.mem_singleton]; (try dsimp only [ValueId] at *; omega)
                                          · exact absurd hPe2 (by rintro (h | h) <;> cases h)
                                        · exact absurd hPe (by rintro (h | h) <;> cases h)
                                        · exact Or.inr (Or.inl ⟨nid + 1, List.mem_singleton.mpr rfl, by (try dsimp only [ValueId] at *; omega)⟩)
                                        · exact absurd hPe (by rintro (h | h) <;> cases h)
                                | sumSquare =>
                                  dsimp only at hExt; cases hExt
                                  refine ⟨Nat.le_succ _, matStateAbove_mono hMatAbove (Nat.le_succ _), rfl,
                                    matOnlyAddsGe_refl nid mat, hAliasB, hAliasEq, hConstEq, ?_, ?_, ?_⟩
                                  · intro cNd hc
                                    rcases List.mem_cons.mp hc with rfl | hc'
                                    · exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
                                        Nat.lt_succ_self _⟩
                                    · simp only [List.mem_singleton] at hc'; subst hc'
                                      exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
                                        by simp [DagAneNode.outId]; (try dsimp only [ValueId] at *; omega)⟩
                                  · intro cNd hc u hu
                                    rcases List.mem_cons.mp hc with rfl | hc'
                                    · simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inl hRLe
                                    · simp only [List.mem_singleton] at hc'; subst hc'
                                      simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu
                                      exact Or.inr (Or.inr (Or.inr (Nat.le_refl _)))
                                  · intro cNd hc hPe
                                    rcases List.mem_cons.mp hc with rfl | hc'
                                    · refine Or.inr (Or.inr ⟨Nat.le_refl _, Nat.lt_succ_self _, rfl, fun cNd2 hc2 hPe2 => ?_⟩)
                                      rcases List.mem_cons.mp hc2 with rfl | hc2'
                                      · simp only [DagAneNode.outId, dagNodeInIds, List.mem_singleton]; (try dsimp only [ValueId] at *; omega)
                                      · simp only [List.mem_singleton] at hc2'; subst hc2'
                                        exact absurd hPe2 (by rintro (h | h) <;> cases h)
                                    · simp only [List.mem_singleton] at hc'; subst hc'
                                      exact absurd hPe (by rintro (h | h) <;> cases h)
                                | l2 =>
                                  dsimp only at hExt
                                  split at hExt; · cases hExt
                                  · cases hExt
                                    refine ⟨by (try dsimp only [ValueId] at *; omega), matStateAbove_mono hMatAbove (by (try dsimp only [ValueId] at *; omega)), rfl,
                                      matOnlyAddsGe_refl nid mat, hAliasB, hAliasEq, hConstEq, ?_, ?_, ?_⟩
                                    · intro cNd hc
                                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                                      rcases hc with rfl | rfl | rfl <;>
                                        exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
                                          by simp [DagAneNode.outId]; (try dsimp only [ValueId] at *; omega)⟩
                                    · intro cNd hc u hu
                                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                                      rcases hc with rfl | rfl | rfl
                                      · simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inl hRLe
                                      · simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inr (Or.inr (Or.inr (by (try dsimp only [ValueId] at *; omega))))
                                      · simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inr (Or.inr (Or.inr (by (try dsimp only [ValueId] at *; omega))))
                                    · intro cNd hc hPe
                                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                                      rcases hc with rfl | rfl | rfl
                                      · refine Or.inr (Or.inr ⟨Nat.le_refl _, by simp only [DagAneNode.outId]; (try dsimp only [ValueId] at *; omega), rfl, fun cNd2 hc2 hPe2 => ?_⟩)
                                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc2
                                        rcases hc2 with rfl | rfl | rfl
                                        · simp only [DagAneNode.outId, dagNodeInIds, List.mem_singleton]; (try dsimp only [ValueId] at *; omega)
                                        · exact absurd hPe2 (by rintro (h | h) <;> cases h)
                                        · exact absurd hPe2 (by rintro (h | h) <;> cases h)
                                      · exact absurd hPe (by rintro (h | h) <;> cases h)
                                      · exact absurd hPe (by rintro (h | h) <;> cases h)
                                | invSum =>
                                  dsimp only at hExt
                                  split at hExt; · cases hExt
                                  · cases hExt
                                    refine ⟨Nat.le_succ _, matStateAbove_mono hMatAbove (Nat.le_succ _), rfl,
                                      matOnlyAddsGe_refl nid mat, hAliasB, hAliasEq, hConstEq, ?_, ?_, ?_⟩
                                    · intro cNd hc
                                      rcases List.mem_cons.mp hc with rfl | hc'
                                      · exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
                                          Nat.lt_succ_self _⟩
                                      · simp only [List.mem_singleton] at hc'; subst hc'
                                        exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
                                          by simp [DagAneNode.outId]; (try dsimp only [ValueId] at *; omega)⟩
                                    · intro cNd hc u hu
                                      rcases List.mem_cons.mp hc with rfl | hc'
                                      · simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inl hRLe
                                      · simp only [List.mem_singleton] at hc'; subst hc'
                                        simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu
                                        exact Or.inr (Or.inr (Or.inr (Nat.le_refl _)))
                                    · intro cNd hc hPe
                                      rcases List.mem_cons.mp hc with rfl | hc'
                                      · exact absurd hPe (by rintro (h | h) <;> cases h)
                                      · simp only [List.mem_singleton] at hc'; subst hc'
                                        exact absurd hPe (by rintro (h | h) <;> cases h)
                                | _ => dsimp only at hExt; cases hExt
                              · rw [ite_eq_else hCLe] at hExt; cases hExt
                          · rw [ite_eq_else hCh] at hExt; cases hExt
      | slice beg en st =>
        unfold extractCoreDagNode at hExt; rw [hOutList, hOp] at hExt; dsimp only at hExt
        obtain ⟨_, hExt⟩ := if_none_eq_some hExt
        obtain ⟨_, hExt⟩ := if_none_eq_some hExt
        cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
        | none => rw [hOD] at hExt; cases hExt
        | some outD =>
          rw [hOD] at hExt; dsimp only at hExt
          cases hIL : g.nodes[k].inputs.toList with
          | nil => rw [hIL] at hExt; cases hExt
          | cons inId r1 =>
            cases r1 with
            | cons _ _ => rw [hIL] at hExt; cases hExt
            | nil =>
              rw [hIL] at hExt; dsimp only at hExt
              cases hInS : lookupLogicalShape envS inId with
              | none => rw [hInS] at hExt; cases hExt
              | some p =>
                rw [hInS] at hExt; dsimp only at hExt
                have hRLe : resolveAlias aEnv inId ≤ maxGraphValueId g :=
                  hAliasB inId (hInLe inId (by rw [hIL]; simp))
                have hStepAgree : envOF inId = envCF inId → envOF outId = envCF outId :=
                  fun hIE => hAgreeNd (fun _ h => by rw [hOp] at h; cases h)
                    (fun u hu => by rw [hIL] at hu; simp only [List.mem_singleton] at hu; subst hu; exact hIE)
                have hAliasOk : cNodes1 = [] → aEnv' = (outId, resolveAlias aEnv inId) :: aEnv →
                    cEnv' = cEnv → mat' = mat → nid' = nid →
                    CoreStepInv g envOF envCF mat mat' aEnv' cEnv' nid nid' cNodes1 := by
                  intro hN hA hC hM hI; subst hN; subst hA; subst hC; subst hM; subst hI
                  exact ⟨Nat.le_refl _, hMatAbove, rfl, matOnlyAddsGe_refl _ _, aliasBound_cons hAliasB hRLe,
                    aliasImpliesEq_cons hAliasEq (fun hR => hStepAgree (hAliasEq inId hR)), hConstEq,
                    (fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩
                exact slice_match_elim hAliasOk
                  (fun cNd hN hInIds hOutC hA hC hM hI =>
                    hSingleGraph inId cNd (by rw [hIL]; exact List.mem_cons_self) hN hInIds hOutC hStepAgree hA hC hM hI)
                  p.1 outTy.shape.toList beg.toList en.toList st.toList hExt
      | concat axis =>
        unfold extractCoreDagNode at hExt; rw [hOutList, hOp] at hExt; dsimp only at hExt
        obtain ⟨_, hExt⟩ := if_none_eq_some hExt
        obtain ⟨_, hExt⟩ := if_none_eq_some hExt
        cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
        | none => rw [hOD] at hExt; cases hExt
        | some outD =>
          rw [hOD] at hExt; dsimp only at hExt
          split at hExt; · cases hExt
          cases hInS : lookupLogicalShapeList envS g.nodes[k].inputs.toList with
          | none => rw [hInS] at hExt; cases hExt
          | some inPairs =>
            rw [hInS] at hExt; dsimp only at hExt
            have hRInsLe : ∀ u ∈ g.nodes[k].inputs.toList.map (resolveAlias aEnv), u ≤ maxGraphValueId g := by
              intro u hu
              obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
              exact hAliasB v (hInLe v hv)
            have hConcatCases :
                ∀ (outL : List Nat),
                  (match outL with
                    | [1, _, _, _] =>
                      if !inPairs.all (fun p => p.1.length == 4) then none
                      else if axis == 1 then
                        if (inPairs.map Prod.snd).all (fun d => d.h == outD.h && d.w == outD.w) &&
                           cConcatSumC (inPairs.map Prod.snd) == outD.c then
                          some ([DagAneNode.cConcat (g.nodes[k].inputs.toList.map (resolveAlias aEnv)) outId (inPairs.map Prod.snd) outD],
                            (outId, outTy.shape.toList, outD) :: envS, cEnv, aEnv, mat, nid)
                        else none
                      else if axis == 2 || axis == 3 then
                        let compatOk :=
                          if axis == 2 then (inPairs.map Prod.snd).all (fun d => d.c == outD.c && d.w == outD.w)
                          else (inPairs.map Prod.snd).all (fun d => d.c == outD.c && d.h == outD.h) && wConcatPrefixAligned 0 (inPairs.map Prod.snd)
                        let sumOk := hwConcatSumAxis axis (inPairs.map Prod.snd) == (if axis == 2 then outD.h else outD.w)
                        if compatOk && sumOk then
                          some ([DagAneNode.hwConcat (g.nodes[k].inputs.toList.map (resolveAlias aEnv)) outId (inPairs.map Prod.snd) outD axis],
                            (outId, outTy.shape.toList, outD) :: envS, cEnv, aEnv, mat, nid)
                        else none
                      else none
                    | [hO, mO, kO] =>
                      if axis == 2 &&
                         inPairs.all (fun p => match p.1 with | [hI, mI, _] => hI == hO && mI == mO | _ => false) &&
                         wConcatPrefixAligned 0 (inPairs.map Prod.snd) &&
                         hwConcatSumAxis 3 (inPairs.map Prod.snd) == kO then
                        some ([DagAneNode.hwConcat (g.nodes[k].inputs.toList.map (resolveAlias aEnv)) outId (inPairs.map Prod.snd) outD 3],
                          (outId, outTy.shape.toList, outD) :: envS, cEnv, aEnv, mat, nid)
                      else none
                    | [1, cO] =>
                      if axis == 1 &&
                         inPairs.all (fun p => p.1.length == 2) &&
                         cConcatSumC (inPairs.map Prod.snd) == cO then
                        some ([DagAneNode.cConcat (g.nodes[k].inputs.toList.map (resolveAlias aEnv)) outId (inPairs.map Prod.snd) outD],
                          (outId, outTy.shape.toList, outD) :: envS, cEnv, aEnv, mat, nid)
                      else none
                    | _ => none) = some (cNodes1, envS', cEnv', aEnv', mat', nid') →
                  CoreStepInv g envOF envCF mat mat' aEnv' cEnv' nid nid' cNodes1 := by
              intro outL hM
              split at hM
              · obtain ⟨_, hM⟩ := if_none_eq_some hM
                split at hM
                · obtain ⟨_, hM⟩ := if_some_none_eq_some hM; cases hM
                  exact hNonPeList _ rfl hRInsLe rfl id id rfl rfl rfl rfl
                · split at hM
                  · obtain ⟨_, hM⟩ := if_some_none_eq_some hM; cases hM
                    exact hNonPeList _ rfl hRInsLe rfl id id rfl rfl rfl rfl
                  · cases hM
              · obtain ⟨_, hM⟩ := if_some_none_eq_some hM; cases hM
                exact hNonPeList _ rfl hRInsLe rfl id id rfl rfl rfl rfl
              · obtain ⟨_, hM⟩ := if_some_none_eq_some hM; cases hM
                exact hNonPeList _ rfl hRInsLe rfl id id rfl rfl rfl rfl
              · cases hM
            exact hConcatCases outTy.shape.toList hExt
      | reshape targetShape =>
        unfold extractCoreDagNode at hExt; rw [hOutList, hOp] at hExt; dsimp only at hExt
        split at hExt; · cases hExt
        split at hExt; · cases hExt
        cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
        | none => rw [hOD] at hExt; cases hExt
        | some outD =>
          rw [hOD] at hExt; dsimp only at hExt
          cases hIL : g.nodes[k].inputs.toList with
          | nil => rw [hIL] at hExt; cases hExt
          | cons inId r1 =>
            cases r1 with
            | cons _ _ => rw [hIL] at hExt; cases hExt
            | nil =>
              rw [hIL] at hExt; dsimp only at hExt
              cases hInS : lookupLogicalShape envS inId with
              | none => rw [hInS] at hExt; cases hExt
              | some p =>
                rw [hInS] at hExt; dsimp only at hExt
                have hRLe : resolveAlias aEnv inId ≤ maxGraphValueId g :=
                  hAliasB inId (hInLe inId (by rw [hIL]; simp))
                have hStepAgree : envOF inId = envCF inId → envOF outId = envCF outId :=
                  fun hIE => hAgreeNd (fun _ h => by rw [hOp] at h; cases h)
                    (fun u hu => by rw [hIL] at hu; simp only [List.mem_singleton] at hu; subst hu; exact hIE)
                split at hExt
                · split at hExt
                  · cases hExt
                    exact ⟨Nat.le_refl _, hMatAbove, rfl, matOnlyAddsGe_refl nid mat, aliasBound_cons hAliasB hRLe,
                      aliasImpliesEq_cons hAliasEq (fun hR => hStepAgree (hAliasEq inId hR)), hConstEq,
                      (fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩
                  · cases hExt
                    exact hSingleGraph inId _ (by rw [hIL]; simp) rfl rfl rfl hStepAgree rfl rfl rfl rfl
                · cases hExt
      | transpose perm =>
        unfold extractCoreDagNode at hExt; rw [hOutList, hOp] at hExt; dsimp only at hExt
        split at hExt; · cases hExt
        split at hExt; · cases hExt
        cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
        | none => rw [hOD] at hExt; cases hExt
        | some outD =>
          rw [hOD] at hExt; dsimp only at hExt
          cases hIL : g.nodes[k].inputs.toList with
          | nil => rw [hIL] at hExt; cases hExt
          | cons inId r1 =>
            cases r1 with
            | cons _ _ => rw [hIL] at hExt; cases hExt
            | nil =>
              rw [hIL] at hExt; dsimp only at hExt
              cases hInS : lookupLogicalShape envS inId with
              | none => rw [hInS] at hExt; cases hExt
              | some p =>
                rw [hInS] at hExt; dsimp only at hExt
                have hRLe : resolveAlias aEnv inId ≤ maxGraphValueId g :=
                  hAliasB inId (hInLe inId (by rw [hIL]; simp))
                have hStepAgree : envOF inId = envCF inId → envOF outId = envCF outId :=
                  fun hIE => hAgreeNd (fun _ h => by rw [hOp] at h; cases h)
                    (fun u hu => by rw [hIL] at hu; simp only [List.mem_singleton] at hu; subst hu; exact hIE)
                have hAliasOk : cNodes1 = [] → aEnv' = (outId, resolveAlias aEnv inId) :: aEnv →
                    cEnv' = cEnv → mat' = mat → nid' = nid →
                    CoreStepInv g envOF envCF mat mat' aEnv' cEnv' nid nid' cNodes1 := by
                  intro hN hA hC hM hI; subst hN; subst hA; subst hC; subst hM; subst hI
                  exact ⟨Nat.le_refl _, hMatAbove, rfl, matOnlyAddsGe_refl _ _, aliasBound_cons hAliasB hRLe,
                    aliasImpliesEq_cons hAliasEq (fun hR => hStepAgree (hAliasEq inId hR)), hConstEq,
                    (fun _ hc => by cases hc), (fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩
                split at hExt
                · split at hExt
                  · cases hExt; exact hAliasOk rfl rfl rfl rfl rfl
                  · cases hExt
                · split at hExt
                  · cases hExt; exact hAliasOk rfl rfl rfl rfl rfl
                  · split at hExt
                    · split at hExt
                      · split at hExt
                        · cases hExt; exact hSingleGraph inId _ (by rw [hIL]; simp) rfl rfl rfl hStepAgree rfl rfl rfl rfl
                        · cases hExt
                      · split at hExt
                        · cases hExt
                          refine ⟨by (try dsimp only [ValueId] at *; omega), matStateAbove_mono hMatAbove (by (try dsimp only [ValueId] at *; omega)), rfl,
                            matOnlyAddsGe_refl nid mat, hAliasB, hAliasEq, hConstEq, ?_, ?_, ?_⟩
                          · intro cNd hc
                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                            rcases hc with rfl | rfl | rfl <;>
                              exact ⟨fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; (try dsimp only [ValueId] at *; omega),
                                by simp [DagAneNode.outId]; (try dsimp only [ValueId] at *; omega)⟩
                          · intro cNd hc u hu
                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                            rcases hc with rfl | rfl | rfl
                            · simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inl hRLe
                            · simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inr (Or.inr (Or.inr (by (try dsimp only [ValueId] at *; omega))))
                            · simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact Or.inr (Or.inr (Or.inr (by (try dsimp only [ValueId] at *; omega))))
                          · intro cNd hc hPe
                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                            rcases hc with rfl | rfl | rfl
                            · refine Or.inr (Or.inr ⟨Nat.le_refl _, by simp only [DagAneNode.outId]; (try dsimp only [ValueId] at *; omega), rfl, fun cNd2 hc2 hPe2 => ?_⟩)
                              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc2
                              rcases hc2 with rfl | rfl | rfl
                              · simp only [DagAneNode.outId, dagNodeInIds, List.mem_singleton]; (try dsimp only [ValueId] at *; omega)
                              · rcases hPe2 with h1 | h2
                                · cases h1
                                · have hP := h2.1; simp at hP
                              · simp only [DagAneNode.outId, dagNodeInIds, List.mem_singleton]; (try dsimp only [ValueId] at *; omega)
                            · exact Or.inr (Or.inl ⟨nid, List.mem_singleton.mpr rfl, hNidGt⟩)
                            · exact Or.inr (Or.inl ⟨nid + 1, List.mem_singleton.mpr rfl, by (try dsimp only [ValueId] at *; omega)⟩)
                        · cases hExt
                    · cases hExt
                · split at hExt
                  · split at hExt
                    · cases hExt; exact hAliasOk rfl rfl rfl rfl rfl
                    · cases hExt; exact hSingleGraph inId _ (by rw [hIL]; simp) rfl rfl rfl hStepAgree rfl rfl rfl rfl
                  · cases hExt
                · cases hExt
      | matmul trA trB scaleBits =>
        unfold extractCoreDagNode at hExt; rw [hOutList, hOp] at hExt; dsimp only at hExt
        split at hExt; · cases hExt
        split at hExt; · cases hExt
        cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
        | none => rw [hOD] at hExt; cases hExt
        | some outD =>
          rw [hOD] at hExt; dsimp only at hExt
          cases hIL : g.nodes[k].inputs.toList with
          | nil => rw [hIL] at hExt; cases hExt
          | cons aId r1 =>
            cases r1 with
            | nil => rw [hIL] at hExt; cases hExt
            | cons bId r2 =>
              cases r2 with
              | cons _ _ => rw [hIL] at hExt; cases hExt
              | nil =>
                rw [hIL] at hExt; dsimp only at hExt
                cases hSA : lookupLogicalShape envS aId with
                | none => rw [hSA] at hExt; cases hExt
                | some pA =>
                  cases hSB : lookupLogicalShape envS bId with
                  | none => rw [hSA, hSB] at hExt; cases hExt
                  | some pB =>
                    rw [hSA, hSB] at hExt; dsimp only at hExt
                    cases hMM : parseCoreMatmulModeLogical? trA trB scaleBits pA.1 pB.1 outTy.shape.toList pA.2 pB.2 outD with
                    | none => rw [hMM] at hExt; cases hExt
                    | some mmSpec =>
                      rcases mmSpec with ⟨is4D, heads, m, k', n⟩
                      rw [hMM] at hExt; cases hExt
                      have hRALe : resolveAlias aEnv aId ≤ maxGraphValueId g :=
                        hAliasB aId (hInLe aId (by rw [hIL]; simp))
                      have hRBLe : resolveAlias aEnv bId ≤ maxGraphValueId g :=
                        hAliasB bId (hInLe bId (by rw [hIL]; simp))
                      have hMP := buildCoreMatmulDagNodes_props g (resolveAlias aEnv aId)
                        (resolveAlias aEnv bId) outId pA.2 pB.2 outD is4D trA trB heads m k' n
                        scaleBits nid hRALe hRBLe hOutLe hNidGt
                      rcases hMP with ⟨hLe, hLt, hIn, hPe⟩
                      refine ⟨hLe, matStateAbove_mono hMatAbove hLe, rfl, matOnlyAddsGe_refl nid mat,
                        hAliasB, hAliasEq, hConstEq, hLt, ?_, ?_⟩
                      · intro cNd hc u hu
                        rcases hIn cNd hc u hu with hL | hG
                        · exact Or.inl hL
                        · exact Or.inr (Or.inr (Or.inr hG))
                      · intro cNd hc hP
                        exact Or.inr (Or.inl (hPe cNd hc hP))

private theorem extractCoreDagNodes_pe_invariants
    {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {envInit envOF envCF : Env CoreQuantScalar}
    (hEvalO : evalNodes onnxCoreQuantSem envInit g.nodes.toList = some envOF)
    (hEvalC : evalNodes coreFp16QuantSem envInit g.nodes.toList = some envCF)
    {allowLogical : Bool} {k : Nat} {envS envSF : CoreShapeEnv} {cEnv cEnvF : CoreConstEnv}
    {aEnv aEnvF : CoreAliasEnv} {mat matF : CoreMatState} {nid nidF : ValueId}
    {cNodes : List DagAneNode}
    (hExt : extractCoreDagNodes allowLogical envS cEnv aEnv mat nid (g.nodes.toList.drop k) =
      some (cNodes, envSF, cEnvF, aEnvF, matF, nidF))
    (hNidGt : maxGraphValueId g < nid)
    (hMatAbove : MatStateAbove g nid mat)
    (hIn0Le : mat.in0Id ≤ maxGraphValueId g)
    (hAliasB : AliasBound g aEnv)
    (hAliasEq : AliasImpliesEq aEnv envOF envCF)
    (hConstEq : ConstEqFinal cEnv envOF envCF) :
    nid ≤ nidF ∧
    AliasBound g aEnvF ∧
    AliasImpliesEq aEnvF envOF envCF ∧
    NodesIdsLt nidF cNodes ∧
    InIdsAllowed g nid mat cNodes ∧
    ∀ cNd ∈ cNodes,
      (IsPurePeDagNode cNd ∨ IsIdentityViewDagNode cNd) →
        (cNd.outId ≤ maxGraphValueId g ∧
          ((∀ u ∈ dagNodeInIds cNd, u ≤ maxGraphValueId g ∧ envOF u = envCF u) →
            envOF cNd.outId = envCF cNd.outId)) ∨
        (∃ u ∈ dagNodeInIds cNd, maxGraphValueId g < u) ∨
        (nid ≤ cNd.outId ∧ cNd.outId < nidF ∧
          ∀ cNd2 ∈ cNodes, (IsPurePeDagNode cNd2 ∨ IsIdentityViewDagNode cNd2) →
            cNd.outId ∉ dagNodeInIds cNd2) := by
  have hAux : ∀ (n : Nat) (k : Nat) (envS : CoreShapeEnv) (cEnv : CoreConstEnv)
      (aEnv : CoreAliasEnv) (mat : CoreMatState) (nid : ValueId) (cNodes : List DagAneNode),
      g.nodes.size - k = n →
      extractCoreDagNodes allowLogical envS cEnv aEnv mat nid (g.nodes.toList.drop k) =
        some (cNodes, envSF, cEnvF, aEnvF, matF, nidF) →
      maxGraphValueId g < nid →
      MatStateAbove g nid mat →
      mat.in0Id ≤ maxGraphValueId g →
      AliasBound g aEnv →
      AliasImpliesEq aEnv envOF envCF →
      ConstEqFinal cEnv envOF envCF →
      nid ≤ nidF ∧
      AliasBound g aEnvF ∧
      AliasImpliesEq aEnvF envOF envCF ∧
      NodesIdsLt nidF cNodes ∧
      InIdsAllowed g nid mat cNodes ∧
      ∀ cNd ∈ cNodes,
        (IsPurePeDagNode cNd ∨ IsIdentityViewDagNode cNd) →
          (cNd.outId ≤ maxGraphValueId g ∧
            ((∀ u ∈ dagNodeInIds cNd, u ≤ maxGraphValueId g ∧ envOF u = envCF u) →
              envOF cNd.outId = envCF cNd.outId)) ∨
          (∃ u ∈ dagNodeInIds cNd, maxGraphValueId g < u) ∨
          (nid ≤ cNd.outId ∧ cNd.outId < nidF ∧
            ∀ cNd2 ∈ cNodes, (IsPurePeDagNode cNd2 ∨ IsIdentityViewDagNode cNd2) →
              cNd.outId ∉ dagNodeInIds cNd2) := by
    intro n
    induction n with
    | zero =>
      intro k envS cEnv aEnv mat nid cNodes hDiff hE _ _ _ hAB hAE _
      have hGe : g.nodes.toList.length ≤ k := by rw [Array.length_toList]; (try dsimp only [ValueId] at *; omega)
      rw [List.drop_eq_nil_of_le hGe] at hE
      unfold extractCoreDagNodes at hE; cases hE
      exact ⟨Nat.le_refl _, hAB, hAE, (fun _ hc => by cases hc), (fun _ hc => by cases hc),
        (fun _ hc => by cases hc)⟩
    | succ m ih =>
      intro k envS cEnv aEnv mat nid cNodes hDiff hE hNG hMA hI0 hAB hAE hCE
      have hk : k < g.nodes.size := by (try dsimp only [ValueId] at *; omega)
      have hkL : k < g.nodes.toList.length := by rw [Array.length_toList]; exact hk
      have hDrop : g.nodes.toList.drop k = g.nodes[k] :: g.nodes.toList.drop (k + 1) := by
        rw [← Array.getElem_toList hk]; exact List.drop_eq_getElem_cons hkL
      rw [hDrop] at hE
      unfold extractCoreDagNodes at hE
      cases h1 : extractCoreDagNode allowLogical envS cEnv aEnv mat nid g.nodes[k] with
      | none => rw [h1] at hE; cases hE
      | some r1 =>
        rcases r1 with ⟨cN1, envS1, cEnv1, aEnv1, mat1, nid1⟩
        rw [h1] at hE; dsimp only at hE
        cases h2 : extractCoreDagNodes allowLogical envS1 cEnv1 aEnv1 mat1 nid1 (g.nodes.toList.drop (k + 1)) with
        | none => rw [h2] at hE; cases hE
        | some r2 =>
          rcases r2 with ⟨cNR, envS2, cEnv2, aEnv2, mat2, nid2⟩
          rw [h2] at hE; cases hE
          obtain ⟨hLe1, hMA1, hI01, hMatGe, hAB1, hAE1, hCE1, hLt1, hIn1, hLoc1⟩ :=
            extractCoreDagNode_pe_invariants hwf hEvalO hEvalC hk h1 hNG hMA hI0 hAB hAE hCE
          obtain ⟨hLeR, hABF, hAEF, hLtR, hInR, hLocR⟩ :=
            ih (k + 1) envS1 cEnv1 aEnv1 mat1 nid1 cNR (by (try dsimp only [ValueId] at *; omega)) h2
              (Nat.lt_of_lt_of_le hNG hLe1) hMA1 (hI01.symm ▸ hI0) hAB1 hAE1 hCE1
          refine ⟨Nat.le_trans hLe1 hLeR, hABF, hAEF, ?_, ?_, ?_⟩
          · intro cNd hc
            rcases List.mem_append.mp hc with hc1 | hcR
            · exact nodesIdsLt_mono hLt1 hLeR cNd hc1
            · exact hLtR cNd hcR
          · intro cNd hc u hu
            rcases List.mem_append.mp hc with hc1 | hcR
            · exact hIn1 cNd hc1 u hu
            · rcases hInR cNd hcR u hu with hU1 | hU2 | ⟨cId, d, hU3⟩ | hU4
              · exact Or.inl hU1
              · rcases hMatGe.1 u hU2 with hOld | hGe
                · exact Or.inr (Or.inl hOld)
                · exact Or.inr (Or.inr (Or.inr hGe))
              · rcases hMatGe.2 (cId, d, u) hU3 with hOld | hGe
                · exact Or.inr (Or.inr (Or.inl ⟨cId, d, hOld⟩))
                · exact Or.inr (Or.inr (Or.inr hGe))
              · exact Or.inr (Or.inr (Or.inr (Nat.le_trans hLe1 hU4)))
          · intro cNd hc hPe
            rcases List.mem_append.mp hc with hc1 | hcR
            · rcases hLoc1 cNd hc1 hPe with h1' | h2' | ⟨hGe, hLt, hMatEq, hNotIn1⟩
              · exact Or.inl h1'
              · exact Or.inr (Or.inl h2')
              · refine Or.inr (Or.inr ⟨hGe, Nat.lt_of_lt_of_le hLt hLeR, fun cNd2 hc2 hPe2 => ?_⟩)
                rcases List.mem_append.mp hc2 with hc21 | hc2R
                · exact hNotIn1 cNd2 hc21 hPe2
                · intro hMem
                  rcases hInR cNd2 hc2R cNd.outId hMem with hU1 | hU2 | ⟨cId, d, hU3⟩ | hU4
                  · (try dsimp only [ValueId] at *; omega)
                  · rw [hMatEq] at hU2; have := (hMA.1 _ hU2).2; (try dsimp only [ValueId] at *; omega)
                  · rw [hMatEq] at hU3; have := (hMA.2 _ hU3).2; (try dsimp only [ValueId] at *; omega)
                  · (try dsimp only [ValueId] at *; omega)
            · rcases hLocR cNd hcR hPe with h1' | h2' | ⟨hGe, hLt, hNotInR⟩
              · exact Or.inl h1'
              · exact Or.inr (Or.inl h2')
              · refine Or.inr (Or.inr ⟨Nat.le_trans hLe1 hGe, hLt, fun cNd2 hc2 hPe2 => ?_⟩)
                rcases List.mem_append.mp hc2 with hc21 | hc2R
                · intro hMem; have := (hLt1 cNd2 hc21).1 cNd.outId hMem; (try dsimp only [ValueId] at *; omega)
                · exact hNotInR cNd2 hc2R hPe2
  exact hAux (g.nodes.size - k) k envS cEnv aEnv mat nid cNodes rfl hExt hNidGt hMatAbove hIn0Le hAliasB hAliasEq hConstEq

-- ============================================================================
-- 5. Validator Preservation & Top-Level Bridge Theorems
-- ============================================================================

private def GlobalPeOk (g : SSAGraph CoreOp) (allCNodes : List DagAneNode)
    (nextSynthF : ValueId) (envOF envCF : Env CoreQuantScalar) (cNd : DagAneNode) : Prop :=
  (IsPurePeDagNode cNd ∨ IsIdentityViewDagNode cNd) →
    (cNd.outId ≤ maxGraphValueId g ∧
      ((∀ u ∈ dagNodeInIds cNd, u ≤ maxGraphValueId g ∧ envOF u = envCF u) →
        envOF cNd.outId = envCF cNd.outId)) ∨
    (∃ u ∈ dagNodeInIds cNd, maxGraphValueId g < u) ∨
    (maxGraphValueId g < cNd.outId ∧ cNd.outId < nextSynthF ∧
      ∀ cNd2 ∈ allCNodes, (IsPurePeDagNode cNd2 ∨ IsIdentityViewDagNode cNd2) →
        cNd.outId ∉ dagNodeInIds cNd2)

private theorem globalPeOk_step_valid {g : SSAGraph CoreOp} {allCNodes : List DagAneNode}
    {nextSynthF : ValueId} {envOF envCF : Env CoreQuantScalar} {cNd : DagAneNode}
    (hMem : cNd ∈ allCNodes)
    (hOk : GlobalPeOk g allCNodes nextSynthF envOF envCF cNd)
    (hPe : IsPurePeDagNode cNd ∨ IsIdentityViewDagNode cNd)
    (hInsValid : ∀ u ∈ dagNodeInIds cNd, ValidRelVid g allCNodes nextSynthF envOF envCF u) :
    ValidRelVid g allCNodes nextSynthF envOF envCF cNd.outId := by
  have hInsGraph : ∀ u ∈ dagNodeInIds cNd, u ≤ maxGraphValueId g ∧ envOF u = envCF u := by
    intro u hu
    rcases hInsValid u hu with hL | ⟨_, _, hNotIn⟩
    · exact hL
    · exact absurd hu (hNotIn cNd hMem hPe)
  rcases hOk hPe with ⟨hLe, hEq⟩ | ⟨u, hu, hGt⟩ | ⟨hGt, hLt, hNotIn⟩
  · exact Or.inl ⟨hLe, hEq hInsGraph⟩
  · have := (hInsGraph u hu).1; (try dsimp only [ValueId] at *; omega)
  · exact Or.inr ⟨hGt, hLt, hNotIn⟩

private theorem extractDagInputsLogical_ids :
    ∀ {ins : List (ValueId × String × TensorType)} {inps : List DagAneInput} {shs : List (List Nat)},
      extractDagInputsLogical ins = some (inps, shs) →
      inps.map (·.id) = ins.map Prod.fst
  | [], _, _, h => by unfold extractDagInputsLogical at h; cases h; rfl
  | (vid, nm, ty) :: rest, inps, shs, h => by
    unfold extractDagInputsLogical at h
    split at h; · cases h
    cases hD : logicalToDims? ty.shape.toList with
    | none => rw [hD] at h; cases h
    | some dims =>
      cases hR : extractDagInputsLogical rest with
      | none => rw [hD, hR] at h; cases h
      | some p =>
        rw [hD, hR] at h; dsimp only at h
        split at h; · cases h
        cases h
        simp only [List.map_cons, extractDagInputsLogical_ids hR]

private theorem resolveCoreOutputs_pe_invariants
    {env0 envFinal : CoreShapeEnv} {aEnv : CoreAliasEnv} {cNodes : List DagAneNode} :
    ∀ {nextId : ValueId} {outIds : List ValueId} {copyNodes : List DagAneNode}
      {outs : List DagAneOutput} {nextIdF : ValueId},
      resolveCoreOutputs env0 envFinal aEnv cNodes nextId outIds = some (copyNodes, outs, nextIdF) →
      (∀ cNd ∈ copyNodes, ¬IsPurePeDagNode cNd ∧ ¬IsIdentityViewDagNode cNd) ∧
      (∀ outId ∈ outIds, ∃ outSpec ∈ outs, outSpec.id = resolveAlias aEnv outId ∨ nextId ≤ outSpec.id)
  | _, [], _, _, _, h => by
    unfold resolveCoreOutputs at h; cases h
    exact ⟨(fun _ hc => by cases hc), (fun _ hm => by cases hm)⟩
  | nextId, outId :: rest, copyNodes, outs, nextIdF, h => by
    unfold resolveCoreOutputs at h
    cases hL : lookupLogicalShape envFinal outId with
    | none => rw [hL] at h; cases h
    | some p =>
      rw [hL] at h; dsimp only at h
      split at h; · cases h
      cases hNC : isOversizedTransposeProducer cNodes (resolveAlias aEnv outId) with
      | true =>
        simp only [hNC, ↓reduceIte] at h
        cases hR : resolveCoreOutputs env0 envFinal aEnv cNodes (nextId + 1) rest with
        | none => rw [hR] at h; cases h
        | some r =>
          rcases r with ⟨copyRest, outsRest, nextIdF'⟩
          rw [hR] at h; cases h
          obtain ⟨hCopyR, hOutsR⟩ := resolveCoreOutputs_pe_invariants hR
          refine ⟨?_, ?_⟩
          · intro cNd hc
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact ⟨id, id⟩
            · exact hCopyR cNd hc'
          · intro oid hoid
            rcases List.mem_cons.mp hoid with rfl | hoid'
            · exact ⟨{ id := nextId, dims := p.2 }, List.mem_cons_self, Or.inr (Nat.le_refl _)⟩
            · obtain ⟨os, hos, hCond⟩ := hOutsR oid hoid'
              refine ⟨os, List.mem_cons_of_mem _ hos, ?_⟩
              rcases hCond with hEq | hGe
              · exact Or.inl hEq
              · exact Or.inr (Nat.le_trans (Nat.le_succ _) hGe)
      | false =>
        simp only [hNC, Bool.false_eq_true, ↓reduceIte] at h
        cases hR : resolveCoreOutputs env0 envFinal aEnv cNodes nextId rest with
        | none => rw [hR] at h; cases h
        | some r =>
          rcases r with ⟨copyRest, outsRest, nextIdF'⟩
          rw [hR] at h; cases h
          obtain ⟨hCopyR, hOutsR⟩ := resolveCoreOutputs_pe_invariants hR
          refine ⟨hCopyR, ?_⟩
          intro oid hoid
          rcases List.mem_cons.mp hoid with rfl | hoid'
          · exact ⟨{ id := resolveAlias aEnv oid, dims := p.2 }, List.mem_cons_self, Or.inl rfl⟩
          · obtain ⟨os, hos, hCond⟩ := hOutsR oid hoid'
            exact ⟨os, List.mem_cons_of_mem _ hos, hCond⟩

private theorem extractDagNode_pe_isPurePe
    {env env' : List (ValueId × TensorDims)} {nd : IRNode AneOp} {dNd : DagAneNode}
    (hPe : ∃ peOp tp, nd.op = .pe peOp tp)
    (hExt : extractDagNode env nd = some (dNd, env')) :
    IsPurePeDagNode dNd := by
  rcases hPe with ⟨peOp, tp, hOp⟩
  unfold extractDagNode at hExt
  cases hOut : nd.outputs.toList with
  | nil => rw [hOut] at hExt; cases hExt
  | cons o restO =>
    cases restO with
    | cons _ _ => rw [hOut] at hExt; cases hExt
    | nil =>
      rw [hOut] at hExt; dsimp only at hExt
      split at hExt; · cases hExt
      split at hExt; · cases hExt
      cases hPD : parseDims4D? o.2.shape with
      | none => rw [hPD] at hExt; cases hExt
      | some outDims =>
        rw [hPD, hOp] at hExt; dsimp only at hExt
        cases peOp with
        | unary uop =>
          dsimp only at hExt
          cases hIL : nd.inputs.toList with
          | nil => rw [hIL] at hExt; cases hExt
          | cons inId r1 =>
            cases r1 with
            | cons _ _ => rw [hIL] at hExt; cases hExt
            | nil =>
              rw [hIL] at hExt; dsimp only at hExt
              cases hIS : lookupShape env inId with
              | none => rw [hIS] at hExt; cases hExt
              | some inDims =>
                rw [hIS] at hExt; dsimp only at hExt
                split at hExt; · cases hExt
                cases uop with
                | abs => cases hExt; trivial
                | square => cases hExt; trivial
                | chain _ _ _ =>
                  dsimp only at hExt
                  split at hExt
                  · cases hExt; trivial
                  · cases hExt
                | binary _ _ _ _ => cases hExt
        | binary _ _ =>
          dsimp only at hExt
          cases hIL : nd.inputs.toList with
          | nil => rw [hIL] at hExt; cases hExt
          | cons xId r1 =>
            cases r1 with
            | nil => rw [hIL] at hExt; cases hExt
            | cons zId r2 =>
              cases r2 with
              | cons _ _ => rw [hIL] at hExt; cases hExt
              | nil =>
                rw [hIL] at hExt; dsimp only at hExt
                cases hXS : lookupShape env xId with
                | none => rw [hXS] at hExt; cases hExt
                | some xD =>
                  cases hZS : lookupShape env zId with
                  | none => rw [hXS, hZS] at hExt; cases hExt
                  | some zD =>
                    rw [hXS, hZS] at hExt; dsimp only at hExt
                    split at hExt
                    · cases hExt; trivial
                    · cases hExt
        | pool _ _ _ _ _ _ _ =>
          dsimp only at hExt
          cases hIL : nd.inputs.toList with
          | nil => rw [hIL] at hExt; cases hExt
          | cons inId r1 =>
            cases r1 with
            | cons _ _ => rw [hIL] at hExt; cases hExt
            | nil =>
              rw [hIL] at hExt; dsimp only at hExt
              cases hIS : lookupShape env inId with
              | none => rw [hIS] at hExt; cases hExt
              | some inD =>
                rw [hIS] at hExt; dsimp only at hExt
                split at hExt
                · split at hExt
                  · cases hExt; trivial
                  · cases hExt
                · cases hExt
        | reduce _ _ _ =>
          dsimp only at hExt
          cases hIL : nd.inputs.toList with
          | nil => rw [hIL] at hExt; cases hExt
          | cons inId r1 =>
            cases r1 with
            | cons _ _ => rw [hIL] at hExt; cases hExt
            | nil =>
              rw [hIL] at hExt; dsimp only at hExt
              cases hIS : lookupShape env inId with
              | none => rw [hIS] at hExt; cases hExt
              | some inD =>
                rw [hIS] at hExt; dsimp only at hExt
                split at hExt
                · split at hExt
                  · obtain ⟨_, hExt⟩ := if_some_none_eq_some hExt; cases hExt; trivial
                  · obtain ⟨_, hExt⟩ := if_some_none_eq_some hExt; cases hExt; trivial
                · split at hExt
                  · obtain ⟨_, hExt⟩ := if_some_none_eq_some hExt; cases hExt; trivial
                  · obtain ⟨_, hExt⟩ := if_some_none_eq_some hExt; cases hExt; trivial

private theorem extractDagNodes_allPe_isPurePe :
    ∀ {env envF : List (ValueId × TensorDims)} {nds : List (IRNode AneOp)} {dNds : List DagAneNode},
      (∀ nd ∈ nds, ∃ peOp tp, nd.op = .pe peOp tp) →
      extractDagNodes env nds = some (dNds, envF) →
      ∀ dNd ∈ dNds, IsPurePeDagNode dNd
  | _, _, [], _, _, hExt => by
    unfold extractDagNodes at hExt; cases hExt; intro _ hc; cases hc
  | env, envF, nd :: rest, dNds, hAll, hExt => by
    unfold extractDagNodes at hExt
    cases h1 : extractDagNode env nd with
    | none => rw [h1] at hExt; cases hExt
    | some p1 =>
      rcases p1 with ⟨d1, env1⟩
      rw [h1] at hExt; dsimp only at hExt
      cases h2 : extractDagNodes env1 rest with
      | none => rw [h2] at hExt; cases hExt
      | some p2 =>
        rcases p2 with ⟨dRest, envF'⟩
        rw [h2] at hExt; cases hExt
        intro dNd hd
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact extractDagNode_pe_isPurePe (hAll nd List.mem_cons_self) h1
        · exact extractDagNodes_allPe_isPurePe (fun x hx => hAll x (List.mem_cons_of_mem _ hx)) h2 dNd hd'

private theorem aneProgHasNeNormOp_false_allPe {aneProg : AneProgram}
    (hNoNe : aneProgHasNeNormOp aneProg = false) :
    ∀ nd ∈ aneProg.graph.nodes.toList, ∃ peOp tp, nd.op = .pe peOp tp := by
  intro nd hMem
  have hAnyFalse : ∀ (i : Nat) (hi : i < aneProg.graph.nodes.size),
      (match (aneProg.graph.nodes[i]'hi).op with
       | .neAct _ _ _ | .neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
       | .neMatmul _ _ _ _ _ _ _ _ _ | .dmaView _ _ => true
       | .pe _ _ => false) = false := by
    intro i hi
    cases hM : (match (aneProg.graph.nodes[i]'hi).op with
        | .neAct _ _ _ | .neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        | .neMatmul _ _ _ _ _ _ _ _ _ | .dmaView _ _ => true
        | .pe _ _ => false) with
    | false => rfl
    | true =>
      have hTrue : aneProgHasNeNormOp aneProg = true := by
        unfold aneProgHasNeNormOp
        exact Array.any_eq_true.mpr ⟨i, hi, hM⟩
      rw [hTrue] at hNoNe; cases hNoNe
  obtain ⟨i, hi, hEqNd⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hMem)
  have hF := hAnyFalse i hi
  rw [hEqNd] at hF
  cases hOp : nd.op with
  | pe peOp tp => exact ⟨peOp, tp, rfl⟩
  | neAct _ _ _ => rw [hOp] at hF; cases hF
  | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hOp] at hF; cases hF
  | neMatmul _ _ _ _ _ _ _ _ _ => rw [hOp] at hF; cases hF
  | dmaView _ _ => rw [hOp] at hF; cases hF

private theorem isRelated_mem {rel : List (ValueId × ValueId)} {a c : ValueId}
    (h : isRelated rel a c = true) : (a, c) ∈ rel := by
  unfold isRelated at h
  obtain ⟨p, hp, hEq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at hEq
  rcases p with ⟨pa, pc⟩
  dsimp only at hEq
  rcases hEq with ⟨rfl, rfl⟩
  exact hp

private theorem matchInputs_mem_right :
    ∀ {aInps cInps : List DagAneInput} {rel : List (ValueId × ValueId)},
      matchInputs aInps cInps = .ok rel →
      ∀ p ∈ rel, p.2 ∈ cInps.map (·.id)
  | [], [], _, h => by unfold matchInputs at h; cases h; intro _ hp; cases hp
  | _ :: _, [], _, h => by unfold matchInputs at h; cases h
  | [], _ :: _, _, h => by unfold matchInputs at h; cases h
  | a :: as, c :: cs, rel, h => by
    unfold matchInputs at h
    split at h; · cases h
    cases hR : matchInputs as cs with
    | error _ => rw [hR] at h; cases h
    | ok rest =>
      rw [hR] at h; dsimp only [Bind.bind, Except.bind] at h; cases h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (matchInputs_mem_right hR p hp')

private theorem tensorDims_beq_eq {a b : TensorDims} (h : (a == b) = true) : a = b := by
  cases a; cases b; simp_all [BEq.beq, instBEqTensorDims.beq]

private theorem closeIdentitySlices_preserves_valid
    {g : SSAGraph CoreOp} {allCNodes : List DagAneNode} {nextSynthF : ValueId}
    {envOF envCF : Env CoreQuantScalar}
    (hAllOk : ∀ cNd ∈ allCNodes, GlobalPeOk g allCNodes nextSynthF envOF envCF cNd) :
    ∀ (ns : List DagAneNode) (rel : List (ValueId × ValueId)),
      (∀ cNd ∈ ns, cNd ∈ allCNodes) →
      (∀ p ∈ rel, ValidRelVid g allCNodes nextSynthF envOF envCF p.2) →
      ∀ p ∈ closeIdentitySlices ns rel, ValidRelVid g allCNodes nextSynthF envOF envCF p.2
  | [], rel, _, hRel => hRel
  | cNd :: rest, rel, hSub, hRel => by
    have hSubR : ∀ c ∈ rest, c ∈ allCNodes := fun c hc => hSub c (List.mem_cons_of_mem _ hc)
    have hMem0 : cNd ∈ allCNodes := hSub cNd List.mem_cons_self
    cases cNd with
    | cSlice cIn cOut cInD cOutD cStart =>
      unfold closeIdentitySlices
      apply closeIdentitySlices_preserves_valid hAllOk rest _ hSubR
      intro p hp
      by_cases hId : (cStart == 0 && cOutD == cInD) = true
      · rw [ite_eq_then hId] at hp
        rcases List.mem_append.mp hp with hpAdd | hpOld
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpAdd
          obtain ⟨hqRel, hqEq⟩ := List.mem_filter.mp hq
          have hCInEq : q.2 = cIn := beq_iff_eq.mp hqEq
          have ⟨hS0, hDEq⟩ := Bool.and_eq_true _ _ |>.mp hId
          exact globalPeOk_step_valid hMem0 (hAllOk _ hMem0)
            (Or.inr ⟨beq_iff_eq.mp hS0, tensorDims_beq_eq hDEq⟩)
            (fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact hCInEq ▸ hRel q hqRel)
        · exact hRel p hpOld
      · rw [ite_eq_else hId] at hp; exact hRel p hp
    | reshape cIn cOut cInD cOutD applyNorm =>
      cases applyNorm with
      | true =>
        unfold closeIdentitySlices
        exact closeIdentitySlices_preserves_valid hAllOk rest rel hSubR hRel
      | false =>
        unfold closeIdentitySlices
        apply closeIdentitySlices_preserves_valid hAllOk rest _ hSubR
        intro p hp
        by_cases hId : (cOutD == cInD) = true
        · rw [ite_eq_then hId] at hp
          rcases List.mem_append.mp hp with hpAdd | hpOld
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpAdd
            obtain ⟨hqRel, hqEq⟩ := List.mem_filter.mp hq
            have hCInEq : q.2 = cIn := beq_iff_eq.mp hqEq
            exact globalPeOk_step_valid hMem0 (hAllOk _ hMem0) (Or.inr (tensorDims_beq_eq hId))
              (fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact hCInEq ▸ hRel q hqRel)
          · exact hRel p hpOld
        · rw [ite_eq_else hId] at hp; exact hRel p hp
    | transpose cIn cOut cInD cOutD perm =>
      unfold closeIdentitySlices
      apply closeIdentitySlices_preserves_valid hAllOk rest _ hSubR
      intro p hp
      by_cases hId : (perm == #[0, 1, 2, 3] && cOutD == cInD) = true
      · rw [ite_eq_then hId] at hp
        rcases List.mem_append.mp hp with hpAdd | hpOld
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpAdd
          obtain ⟨hqRel, hqEq⟩ := List.mem_filter.mp hq
          have hCInEq : q.2 = cIn := beq_iff_eq.mp hqEq
          have ⟨hP, hDEq⟩ := Bool.and_eq_true _ _ |>.mp hId
          exact globalPeOk_step_valid hMem0 (hAllOk _ hMem0)
            (Or.inr ⟨beq_iff_eq.mp hP, tensorDims_beq_eq hDEq⟩)
            (fun u hu => by simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu; exact hCInEq ▸ hRel q hqRel)
        · exact hRel p hpOld
      · rw [ite_eq_else hId] at hp; exact hRel p hp
    | _ =>
      unfold closeIdentitySlices
      exact closeIdentitySlices_preserves_valid hAllOk rest rel hSubR hRel

private theorem isPurePe_of_dagNodeOp_beq {cIn cOut aIn aOut : ValueId} {cDims aDims : TensorDims}
    {cOp aOp : DagNodeOp} (hEq : (cOp == aOp) = true)
    (hPe : IsPurePeDagNode (.unary aIn aOut aDims aOp)) :
    IsPurePeDagNode (.unary cIn cOut cDims cOp) := by
  cases cOp <;> cases aOp <;> first | trivial | exact absurd hPe id | (simp [BEq.beq, instBEqDagNodeOp.beq] at hEq)

private theorem findMatchingCoreNodes_purePe_valid
    {g : SSAGraph CoreOp} {allCNodes : List DagAneNode} {nextSynthF : ValueId}
    {envOF envCF : Env CoreQuantScalar}
    (hAllOk : ∀ cNd ∈ allCNodes, GlobalPeOk g allCNodes nextSynthF envOF envCF cNd)
    {an : DagAneNode} (hAnPe : IsPurePeDagNode an)
    {rel : List (ValueId × ValueId)}
    (hRel : ∀ p ∈ rel, ValidRelVid g allCNodes nextSynthF envOF envCF p.2)
    {cOutIds : List ValueId}
    (hFind : findMatchingCoreNodes allCNodes an rel = .ok cOutIds) :
    ∀ cOut ∈ cOutIds, ValidRelVid g allCNodes nextSynthF envOF envCF cOut := by
  cases an with
  | unary aIn aOut aDims aOp =>
    unfold findMatchingCoreNodes at hFind; dsimp only at hFind
    split at hFind; · cases hFind
    cases hFind
    intro cOut hcOut
    obtain ⟨cNd, hcNdF, rfl⟩ := List.mem_map.mp hcOut
    obtain ⟨hcNdMem, hMatch⟩ := List.mem_filter.mp hcNdF
    cases cNd with
    | unary cIn' cOut' cDims cOp =>
      unfold matchesCoreUnary at hMatch
      simp only [Bool.and_eq_true] at hMatch
      rcases hMatch with ⟨⟨hRelIn, _⟩, hOpEq⟩
      exact globalPeOk_step_valid hcNdMem (hAllOk _ hcNdMem)
        (Or.inl (isPurePe_of_dagNodeOp_beq hOpEq hAnPe))
        (fun u hu => by
          simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu
          exact hRel (aIn, u) (isRelated_mem hRelIn))
    | _ => unfold matchesCoreUnary at hMatch; cases hMatch
  | binary aX aZ aOut aXDims aZDims aOutDims aOp rev =>
    unfold findMatchingCoreNodes at hFind; dsimp only at hFind
    split at hFind; · cases hFind
    split at hFind; · cases hFind
    cases hFind
    intro cOut hcOut
    obtain ⟨cNd, hcNdF, rfl⟩ := List.mem_map.mp hcOut
    obtain ⟨hcNdMem, hMatch⟩ := List.mem_filter.mp hcNdF
    cases cNd with
    | binary cX' cZ' cOut' cXDims cZDims cOutDims cOp cRev =>
      unfold matchesCoreBinary at hMatch
      simp only [Bool.and_eq_true] at hMatch
      rcases hMatch with ⟨⟨⟨⟨⟨⟨_, hRelX⟩, hRelZ⟩, _⟩, _⟩, _⟩, _⟩
      exact globalPeOk_step_valid hcNdMem (hAllOk _ hcNdMem) (Or.inl trivial)
        (fun u hu => by
          simp only [dagNodeInIds, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact hRel (aX, u) (isRelated_mem hRelX)
          · exact hRel (aZ, u) (isRelated_mem hRelZ))
    | _ => unfold matchesCoreBinary at hMatch; cases hMatch
  | pePool aIn aOut aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind =>
    unfold findMatchingCoreNodes at hFind; dsimp only at hFind
    split at hFind; · cases hFind
    cases hFind
    intro cOut hcOut
    obtain ⟨cNd, hcNdF, rfl⟩ := List.mem_map.mp hcOut
    obtain ⟨hcNdMem, hMatch⟩ := List.mem_filter.mp hcNdF
    cases cNd with
    | pePool cIn' cOut' _ _ _ _ _ _ _ _ _ =>
      unfold matchesCorePePool at hMatch
      simp only [Bool.and_eq_true] at hMatch
      exact globalPeOk_step_valid hcNdMem (hAllOk _ hcNdMem) (Or.inl trivial)
        (fun u hu => by
          simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu
          exact hRel (aIn, u) (isRelated_mem hMatch.1.1.1.1.1.1.1.1.1))
    | _ => unfold matchesCorePePool at hMatch; cases hMatch
  | peReduce aIn aOut aInDims aOutDims aRc aRh aKind =>
    unfold findMatchingCoreNodes at hFind; dsimp only at hFind
    split at hFind; · cases hFind
    cases hFind
    intro cOut hcOut
    obtain ⟨cNd, hcNdF, rfl⟩ := List.mem_map.mp hcOut
    obtain ⟨hcNdMem, hMatch⟩ := List.mem_filter.mp hcNdF
    cases cNd with
    | peReduce cIn' cOut' _ _ _ _ _ =>
      unfold matchesCorePeReduce at hMatch
      simp only [Bool.and_eq_true] at hMatch
      exact globalPeOk_step_valid hcNdMem (hAllOk _ hcNdMem) (Or.inl trivial)
        (fun u hu => by
          simp only [dagNodeInIds, List.mem_singleton] at hu; subst hu
          exact hRel (aIn, u) (isRelated_mem hMatch.1.1.1.1.1))
    | _ => unfold matchesCorePeReduce at hMatch; cases hMatch
  | _ => exact absurd hAnPe id

private theorem validateDagNodes_preserves_valid
    {g : SSAGraph CoreOp} {allCNodes : List DagAneNode} {nextSynthF : ValueId}
    {envOF envCF : Env CoreQuantScalar}
    (hAllOk : ∀ cNd ∈ allCNodes, GlobalPeOk g allCNodes nextSynthF envOF envCF cNd) :
    ∀ (aNodes : List DagAneNode) (rel relF : List (ValueId × ValueId)),
      (∀ aNd ∈ aNodes, IsPurePeDagNode aNd) →
      (∀ p ∈ rel, ValidRelVid g allCNodes nextSynthF envOF envCF p.2) →
      validateDagNodes allCNodes rel aNodes = .ok relF →
      ∀ p ∈ relF, ValidRelVid g allCNodes nextSynthF envOF envCF p.2
  | [], rel, relF, _, hRel, hVal => by
    unfold validateDagNodes at hVal; cases hVal; exact hRel
  | an :: rest, rel, relF, hAnAll, hRel, hVal => by
    unfold validateDagNodes at hVal
    cases hF : findMatchingCoreNodes allCNodes an rel with
    | error _ => rw [hF] at hVal; cases hVal
    | ok cOutIds =>
      rw [hF] at hVal; dsimp only [Bind.bind, Except.bind] at hVal
      have hNewValid := findMatchingCoreNodes_purePe_valid hAllOk
        (hAnAll an List.mem_cons_self) hRel hF
      have hStepRel : ∀ p ∈ cOutIds.map (fun cOut => (an.outId, cOut)) ++ rel,
          ValidRelVid g allCNodes nextSynthF envOF envCF p.2 := by
        intro p hp
        rcases List.mem_append.mp hp with hpN | hpO
        · obtain ⟨cOut, hcOut, rfl⟩ := List.mem_map.mp hpN
          exact hNewValid cOut hcOut
        · exact hRel p hpO
      have hClosed := closeIdentitySlices_preserves_valid hAllOk allCNodes _ (fun _ h => h) hStepRel
      exact validateDagNodes_preserves_valid hAllOk rest _ relF
        (fun a ha => hAnAll a (List.mem_cons_of_mem _ ha)) hClosed hVal

private theorem checkOutputsRelated_mem :
    ∀ {rel : List (ValueId × ValueId)} {idx : Nat} {aOuts cOuts : List DagAneOutput},
      checkOutputsRelated rel idx aOuts cOuts = .ok () →
      ∀ cOut ∈ cOuts, ∃ aId, (aId, cOut.id) ∈ rel
  | _, _, [], [], _, _, hc => by cases hc
  | _, _, _ :: _, [], h, _, hc => by cases hc
  | _, _, [], _ :: _, h, _, _ => by unfold checkOutputsRelated at h; cases h
  | rel, idx, a :: as, c :: cs, h, cOut, hc => by
    unfold checkOutputsRelated at h
    cases hR : isRelated rel a.id c.id with
    | false => rw [hR] at h; cases h
    | true =>
      rw [hR] at h
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      split at h; · cases h
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact ⟨a.id, isRelated_mem hR⟩
      · exact checkOutputsRelated_mem h cOut hc'

/-- **Generic pure-PE validator bridge** (covers all 13 `CoreOp`s, all 18 `DagAneNode`s,
    and arbitrary `viewSimplify` outputs without per-op whitelists):
    whenever a well-formed CoreIR graph `g` validates against an `AneProgram` whose nodes
    are all PE ops (`aneProgHasNeNormOp aneProg = false`), evaluating `g` under ONNX-exact
    NaN semantics (`onnxCoreQuantSem`) yields the exact same output tensors as hardware-exact
    `coreFp16QuantSem` on every fp16 input (including arbitrary NaNs). -/
theorem validateCoreToAne_noNeNorm_onnxCore_eq
    {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {aneProg : AneProgram}
    (hVal : validateCoreToAne g aneProg = .ok ())
    (hNoNe : aneProgHasNeNormOp aneProg = false)
    (env : Env UInt16) {ys : List (TensorVal CoreQuantScalar)}
    (hEvalOnnx : evalGraphOutputs onnxCoreQuantSem g (liftFp16Env env) = some ys) :
    evalGraphOutputs coreFp16QuantSem g (liftFp16Env env) = some ys := by
  let envInit := liftFp16Env env
  change evalGraphOutputs onnxCoreQuantSem g envInit = some ys at hEvalOnnx
  change evalGraphOutputs coreFp16QuantSem g envInit = some ys
  unfold evalGraphOutputs evalGraph at hEvalOnnx ⊢
  have hInM : inputShapesMatch envInit g.inputs.toList = true := by
    cases h : inputShapesMatch envInit g.inputs.toList with
    | true => rfl
    | false => simp [h] at hEvalOnnx
  simp only [hInM, ↓reduceIte] at hEvalOnnx ⊢
  cases hNodesO : evalNodes onnxCoreQuantSem envInit g.nodes.toList with
  | none => rw [hNodesO] at hEvalOnnx; cases hEvalOnnx
  | some envOF =>
    rw [hNodesO] at hEvalOnnx; dsimp only at hEvalOnnx
    unfold validateCoreToAne at hVal
    cases hCoreExt : extractMultiCoreDag? g with
    | none => rw [hCoreExt] at hVal; cases hVal
    | some cdesc =>
      rw [hCoreExt] at hVal; dsimp only at hVal
      cases hAneExt : extractMultiDagAne? aneProg with
      | none => rw [hAneExt] at hVal; cases hVal
      | some adesc =>
        rw [hAneExt] at hVal; dsimp only at hVal
        split at hVal; · cases hVal
        cases hMatchIn : matchInputs adesc.inputs.toList cdesc.inputs.toList with
        | error _ => rw [hMatchIn] at hVal; cases hVal
        | ok rel0 =>
          rw [hMatchIn] at hVal; dsimp only [Bind.bind, Except.bind] at hVal
          cases hValNds : validateDagNodes cdesc.nodes.toList
              (closeIdentitySlices cdesc.nodes.toList rel0) adesc.nodes.toList with
          | error _ => rw [hValNds] at hVal; cases hVal
          | ok relF =>
            rw [hValNds] at hVal; dsimp only [Bind.bind, Except.bind] at hVal
            -- Unpack `extractMultiCoreDag? g = some cdesc`
            unfold extractMultiCoreDag? at hCoreExt
            split at hCoreExt; · cases hCoreExt
            cases hInL : extractDagInputsLogical g.inputs.toList with
            | none => rw [hInL] at hCoreExt; cases hCoreExt
            | some inPair =>
              rcases inPair with ⟨inps, shs⟩
              rw [hInL] at hCoreExt; dsimp only at hCoreExt
              cases inps with
              | nil => cases hCoreExt
              | cons in0 restInps =>
                cases shs with
                | nil => cases hCoreExt
                | cons sh0 restShs =>
                  dsimp only at hCoreExt
                  let env0 := dagInputLogicalShapeEnv (in0 :: restInps) (sh0 :: restShs)
                  let mat0 : CoreMatState := { in0Id := in0.id, in0Dims := in0.dims }
                  let nextSynth0 := maxGraphValueId g + 1
                  cases hExtNds : extractCoreDagNodes true env0 [] [] mat0 nextSynth0 g.nodes.toList with
                  | none => rw [hExtNds] at hCoreExt; cases hCoreExt
                  | some rExt =>
                    rcases rExt with ⟨cNodes, envFinal, cEnvF, aEnvF, matF, nextSynthF⟩
                    rw [hExtNds] at hCoreExt; dsimp only at hCoreExt
                    split at hCoreExt; · cases hCoreExt
                    cases hResOuts : resolveCoreOutputs env0 envFinal aEnvF cNodes nextSynthF g.outputs.toList with
                    | none => rw [hResOuts] at hCoreExt; cases hCoreExt
                    | some rOuts =>
                      rcases rOuts with ⟨copyNodes, outs, nextIdF⟩
                      rw [hResOuts] at hCoreExt; cases hCoreExt
                      -- Part 1: `evalNodes coreFp16QuantSem` succeeds with `envCF`
                      have hExtNdsDrop : extractCoreDagNodes true env0 [] [] mat0 nextSynth0 (g.nodes.toList.drop 0) =
                          some (cNodes, envFinal, cEnvF, aEnvF, matF, nextSynthF) := by
                        simpa using hExtNds
                      have hInv0 : SameShapeAndConst env0 [] mat0.qEnv envInit envInit := by
                        intro v
                        cases hV : envInit v with
                        | none => exact Or.inl ⟨rfl, rfl⟩
                        | some tv =>
                          refine Or.inr ⟨tv, tv, rfl, rfl, rfl, fun _ => ?_, fun _ => rfl⟩
                          have hFp : IsFp16Val tv := by
                            cases hE : env v with
                            | none => simp [envInit, liftFp16Env, hE] at hV
                            | some x => simp [envInit, liftFp16Env, hE] at hV; subst hV; exact fun i => ⟨x.data i, rfl⟩
                          exact ⟨hFp, hFp⟩
                      obtain ⟨envCF, hNodesC, _⟩ := evalNodes_onnx_to_core_of_extracted hExtNds hInv0 hNodesO
                      rw [hNodesC]; dsimp only
                      -- Part 4: All-13-CoreOp PE invariants on `cNodes`
                      have hInIds := extractDagInputsLogical_ids hInL
                      have hIn0Le : in0.id ≤ maxGraphValueId g := by
                        have hMem : in0.id ∈ g.inputs.toList.map Prod.fst := by
                          rw [← hInIds]; exact List.mem_cons_self
                        exact input_le_maxGraphValueId hMem
                      have hInitAgree : ∀ u, u ≤ maxGraphValueId g →
                          ¬ u ∈ g.nodes.toList.flatMap IRNode.outputIds →
                          envOF u = envCF u := by
                        intro u _ hNoOut
                        rw [evalNodes_unaffected onnxCoreQuantSem hNodesO hNoOut,
                          evalNodes_unaffected coreFp16QuantSem hNodesC hNoOut]
                      obtain ⟨hLeSynth, hAliasBF, hAliasEqF, _, _, hLocAll⟩ :=
                        extractCoreDagNodes_pe_invariants hwf hNodesO hNodesC hExtNdsDrop
                          (Nat.lt_succ_self _)
                          ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
                          hIn0Le
                          (fun _ hv => hv)
                          (fun _ h => h)
                          (fun _ h => by cases h)
                      obtain ⟨hCopyNoPe, hResOutsSpec⟩ := resolveCoreOutputs_pe_invariants hResOuts
                      -- Lift `LocalPeStepOk` on `cNodes` to `GlobalPeOk` on `cNodes ++ copyNodes`
                      have hGlobalOk : ∀ cNd ∈ cNodes ++ copyNodes,
                          GlobalPeOk g (cNodes ++ copyNodes) nextSynthF envOF envCF cNd := by
                        intro cNd hc hPe
                        rcases List.mem_append.mp hc with hc1 | hc2
                        · rcases hLocAll cNd hc1 hPe with h1 | h2 | ⟨hGe, hLt, hNotInC⟩
                          · exact Or.inl h1
                          · exact Or.inr (Or.inl h2)
                          · refine Or.inr (Or.inr ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hGe, hLt, fun cNd2 hc2' hPe2 => ?_⟩)
                            rcases List.mem_append.mp hc2' with hc21 | hc22
                            · exact hNotInC cNd2 hc21 hPe2
                            · exfalso; rcases hPe2 with hp1 | hp2
                              · exact (hCopyNoPe cNd2 hc22).1 hp1
                              · exact (hCopyNoPe cNd2 hc22).2 hp2
                        · exfalso; rcases hPe with hp1 | hp2
                          · exact (hCopyNoPe cNd hc2).1 hp1
                          · exact (hCopyNoPe cNd hc2).2 hp2
                      -- Part 5: Validator preserves `ValidRelVid` on all pure-PE ANE nodes
                      have hAneAllPe := aneProgHasNeNormOp_false_allPe hNoNe
                      obtain ⟨_, fullDNodes, _, _, _, hFullNds, _, _, hFullNdsArr, _⟩ :=
                        extractMultiDagAne_components hAneExt
                      have hAPurePe : ∀ aNd ∈ adesc.nodes.toList, IsPurePeDagNode aNd := by
                        have hD := extractDagNodes_allPe_isPurePe hAneAllPe hFullNds
                        simpa [hFullNdsArr] using hD
                      have hRel0Valid : ∀ p ∈ rel0,
                          ValidRelVid g (cNodes ++ copyNodes) nextSynthF envOF envCF p.2 := by
                        intro p hp
                        have hMem : p.2 ∈ (in0 :: restInps).map (·.id) := by
                          simpa using matchInputs_mem_right hMatchIn p hp
                        rw [hInIds] at hMem
                        have hLe : p.2 ≤ maxGraphValueId g := input_le_maxGraphValueId hMem
                        have hNotOut : ¬ p.2 ∈ g.nodes.toList.flatMap IRNode.outputIds := by
                          have hDef0 : p.2 ∈ g.allDefinedIdsBefore 0 := by
                            unfold SSAGraph.allDefinedIdsBefore
                            simp only [List.take_zero, List.flatMap_nil, List.append_nil]
                            exact hMem
                          have hDrop := Vane.Proofs.wellFormed_not_in_drop hwf hDef0
                          simpa using hDrop
                        exact Or.inl ⟨hLe, hInitAgree p.2 hLe hNotOut⟩
                      have hRel0Closed := closeIdentitySlices_preserves_valid hGlobalOk (cNodes ++ copyNodes)
                        rel0 (fun _ h => h) hRel0Valid
                      have hRelFValid := validateDagNodes_preserves_valid hGlobalOk adesc.nodes.toList
                        (closeIdentitySlices (cNodes ++ copyNodes) rel0) relF hAPurePe hRel0Closed
                        (by simpa using hValNds)
                      -- Conclude `envOF outId = envCF outId` for every `outId ∈ g.outputs.toList`
                      have hOutAgree : ∀ outId ∈ g.outputs.toList, envOF outId = envCF outId := by
                        intro outId hOutMem
                        obtain ⟨outSpec, hOutSpecMem, hSpecEqOrGe⟩ := hResOutsSpec outId hOutMem
                        obtain ⟨aId, hPairMem⟩ := checkOutputsRelated_mem hVal outSpec (by simpa using hOutSpecMem)
                        have hSpecValid := hRelFValid (aId, outSpec.id) hPairMem
                        have hSpecEq : outSpec.id = resolveAlias aEnvF outId := by
                          rcases hSpecEqOrGe with hEq | hGe
                          · exact hEq
                          · exfalso
                            rcases hSpecValid with ⟨hLe, _⟩ | ⟨_, hLt, _⟩
                            · (try dsimp only [ValueId] at *; omega)
                            · (try dsimp only [ValueId] at *; omega)
                        rw [hSpecEq] at hSpecValid
                        have hRaLe : resolveAlias aEnvF outId ≤ maxGraphValueId g :=
                          hAliasBF outId (output_le_maxGraphValueId hOutMem)
                        have hRaEq : envOF (resolveAlias aEnvF outId) = envCF (resolveAlias aEnvF outId) := by
                          rcases hSpecValid with ⟨_, hEq⟩ | ⟨hGt, _, _⟩
                          · exact hEq
                          · (try dsimp only [ValueId] at *; omega)
                        exact hAliasEqF outId hRaEq
                      rw [← lookupAll_congr_env hOutAgree]
                      exact hEvalOnnx

theorem lowerCoreToAne_needsInputNeNorm_eq
    (g2 : SSAGraph CoreOp) (opts : LayoutSelectOptions) (aneProg : AneProgram)
    (hCore : MultiCoreDagGraph g2) (hDag : MultiDagAneProgram aneProg)
    (hLower : lowerCoreToAne g2 opts = .ok aneProg) :
    (multiCoreDagDesc g2 hCore).needsInputNeNorm = (multiDagAneDesc aneProg hDag).needsInputNeNorm := by
  have hVal := lowerCoreToAne_validated g2 opts aneProg hLower
  unfold validateCoreToAne at hVal
  rw [extractMultiCoreDag_eq_some_desc hCore, extractMultiDagAne_eq_some_desc hDag] at hVal
  dsimp only at hVal
  cases hNe : ((multiCoreDagDesc g2 hCore).needsInputNeNorm != (multiDagAneDesc aneProg hDag).needsInputNeNorm) with
  | true => rw [hNe] at hVal; cases hVal
  | false => exact bne_eq_false_iff_eq.mp hNe

end Vane.Proofs.E2E
