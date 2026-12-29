module

public import Vane.Proofs.E2E.OnnxCoreSem

public section

/-!
# Shape & constant preservation between `onnxCoreQuantSem` and `coreFp16QuantSem`. (`Vane.Proofs.E2E.ValidateBridge.ShapePreservation`)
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

theorem ite_eq_then {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  simp [h]

theorem ite_eq_else {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by
  simp [h]

/-- Every scalar entry of `t` is an `.fp16` word (equivalently `unliftFp16Tensor? t` succeeds). -/
@[expose]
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

theorem unliftFp16Tensor_some_of_isFp16 {t : TensorVal CoreQuantScalar}
    (h : IsFp16Val t) : ∃ tF, unliftFp16Tensor? t = some tF ∧ tF.shape = t.shape := by
  unfold unliftFp16Tensor?
  simp only [(isAllFp16Tensor_eq_true_iff t).mpr h, ↓reduceIte]
  exact ⟨_, rfl, rfl⟩

theorem unliftFp16Tensor_some_elim {t : TensorVal CoreQuantScalar} {tF : TensorVal UInt16}
    (h : unliftFp16Tensor? t = some tF) : IsFp16Val t ∧ tF.shape = t.shape := by
  unfold unliftFp16Tensor? at h
  split at h
  · rename_i hall
    cases h
    exact ⟨(isAllFp16Tensor_eq_true_iff t).mp hall, rfl⟩
  · cases h

theorem evalReshape_sameShape {targetShape : Array Nat}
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

theorem evalTranspose_sameShape {perm : Array Nat}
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

theorem evalSlice_sameShape {beg en st : Array Nat}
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

theorem evalConcat_sameShape {axis : Nat}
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

theorem evalCoreUnaryVal_sameShape {uop : ElemUnaryOp}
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

theorem evalCoreBinaryVal_sameShape {bop : ElemBinaryOp}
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

theorem onnxLut_to_coreLut_sameShape {act : NeActSpec}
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

theorem evalCorePoolVal_sameShape {kind : PoolKind} {kh kw sh sw : Nat}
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

theorem evalCoreReduceVal_sameShape {op : ReduceOp} {axes : Array Nat}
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

theorem evalCoreMatmulVal_sameShape {trA trB : Bool} {scaleBits : UInt16}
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

theorem evalCoreConvVal_sameShape {kh kw sy sx : Nat} {pads : Array Nat}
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

theorem evalCorePhaseConvVal_sameShape {kh kw sy sx : Nat} {pads : Array Nat}
    {groups hx vy : Nat} {edgePad : Bool} {act : Vane.Conv.ConvActivation}
    {xO xC w yO : TensorVal UInt16} {b? : Option (TensorVal UInt16)} {outTy : TensorType}
    (hShX : xO.shape = xC.shape)
    (hEval : evalCorePhaseConvVal kh kw sy sx pads groups hx vy edgePad act xO w b? outTy = some [yO]) :
    ∃ yC, evalCorePhaseConvVal kh kw sy sx pads groups hx vy edgePad act xC w b? outTy = some [yC] ∧
      yO.shape = yC.shape := by
  rcases xO with ⟨shX, dXO⟩; rcases xC with ⟨shX', dXC⟩
  dsimp only at hShX; subst hShX
  unfold evalCorePhaseConvVal at hEval ⊢
  dsimp only at hEval ⊢
  split at hEval
  · cases hEval
  · rename_i h1; rw [ite_eq_else h1]
    split at hEval
    · rename_i inD outD actDesc hIn hOut hAct
      cases hG : checkCorePhaseConvGeom? inD outD kh kw sy sx pads groups hx vy with
      | none => rw [hG] at hEval; cases hEval
      | some pr =>
        rcases pr with ⟨pt, pl, isDw⟩
        rw [hG] at hEval
        dsimp only at hEval ⊢
        by_cases hWB : corePhaseConvWBShapeOk w b? inD.c outD.c kh kw hx vy isDw = true
        · rw [ite_eq_then hWB] at hEval ⊢
          cases hEB : effectiveConvBias? (outD.c * (hx * vy))
              (b?.map fun b => Array.ofFn (n := outD.c * (hx * vy)) fun i =>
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

theorem ite_none_else_eq {α : Type} {c : Bool} {f : Option α} {x : α}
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

theorem evalCoreConvQuantVal_sameShape {kh kw sy sx : Nat} {pads : Array Nat}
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

end Vane.Proofs.E2E
