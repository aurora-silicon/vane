module

import all Vane.Frontend.Lower
import Vane.Proofs.E2E.SimTensorOpsHelpers
import Vane.Proofs.E2E.SimConv1DSplit.Shared
public import Vane.Proofs.E2E.SimHelpers.LookupConcat
import Vane.Proofs.E2E.SimHelpers
import Vane.Proofs.E2E.SimQuant.Core

public section

/-!
# SimConv1DSplit.Conv1D (`Vane.Proofs.E2E.SimConv1DSplit.Conv1D`)

1D-`Conv` geometry, lift/unlift helpers, and `lowerConv1D_sim`, split from `SimConv1DSplit`.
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

-- ============================================================================
-- 0. Lightweight root-only peelers and CoreIR node evaluation helpers
-- ============================================================================

private theorem cps_trans {A B P : Prop} (hAB : A → B) (hBP : B → P) : A → P := fun a => hBP (hAB a)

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

private theorem except_bind_ok_eq {ε α β : Type} {m : Except ε α} {a : α}
    {k : α → Except ε β} {r : Except ε β} (hm : m = .ok a) (hk : k a = r) :
    (m >>= k) = r := by
  rw [hm]; exact hk

private theorem env_set_same {α : Type} (env : Env α) (k : Nat) (v : TensorVal α) :
    Env.set env k v k = some v := by
  simp [Env.set]

private theorem env_set_ne {α : Type} (env : Env α) (k k' : Nat) (v : TensorVal α) (hne : k' ≠ k) :
    Env.set env k v k' = env k' := by
  simp [Env.set, beq_false_of_ne hne]

private theorem logicalToDims?_4d {c h w : Nat} (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) :
    logicalToDims? [1, c, h, w] = some { c := c, h := h, w := w } := by
  change (if (decide (c > 0) && decide (h > 0) && decide (w > 0)) = true
    then some ({ c := c, h := h, w := w } : TensorDims) else none) = _
  rw [ite_eq_left (by simp [hc, hh, hw])]

private theorem logicalToDims?_3d {c t : Nat} (hc : 0 < c) (ht : 0 < t) :
    logicalToDims? [1, c, t] = some { c := c, h := 1, w := t } := by
  change (if (decide (1 > 0) && decide (c > 0) && decide (t > 0)) = true
    then some ({ c := 1 * c, h := 1, w := t } : TensorDims) else none) = _
  rw [ite_eq_left (by simp [hc, ht]), Nat.one_mul]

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

private theorem evalTranspose_node_sim {env : Env CoreQuantScalar} {nodeName : String}
    {inVid outVid : ValueId} {perm outArr : Array Nat} {x y : TensorVal UInt16}
    (hIn : env inVid = some (liftFp16Tensor x))
    (hTr : evalTranspose perm x = some y) (hYSh : y.shape = outArr.toList) :
    evalNode onnxCoreQuantSem env {
        name := nodeName, op := .transpose perm,
        inputs := #[inVid], outputs := #[(outVid, { shape := outArr, dtype := .fp16 })]
      } = some (Env.set env outVid (liftFp16Tensor y)) :=
  evalSingleOutputNode_sem onnxCoreQuantSem env _ [liftFp16Tensor x] outVid _ y rfl
    (by simp [lookupAll, hIn])
    (by dsimp only [onnxCoreQuantSem, mkCoreSemantics]; rw [evalTranspose_liftFp16Tensor perm x y hTr]; rfl)
    hYSh

private theorem evalSlice_node_sim {env : Env CoreQuantScalar} {nodeName : String}
    {inVid outVid : ValueId} {beg en st outArr : Array Nat} {x y : TensorVal UInt16}
    (hIn : env inVid = some (liftFp16Tensor x))
    (hSl : evalSlice beg en st x = some y) (hYSh : y.shape = outArr.toList) :
    evalNode onnxCoreQuantSem env {
        name := nodeName, op := .slice beg en st,
        inputs := #[inVid], outputs := #[(outVid, { shape := outArr, dtype := .fp16 })]
      } = some (Env.set env outVid (liftFp16Tensor y)) :=
  evalSingleOutputNode_sem onnxCoreQuantSem env _ [liftFp16Tensor x] outVid _ y rfl
    (by simp [lookupAll, hIn])
    (by dsimp only [onnxCoreQuantSem, mkCoreSemantics]; rw [evalSlice_liftFp16Tensor beg en st x y hSl]; rfl)
    hYSh

private theorem evalConst_node_sim {env : Env CoreQuantScalar} {nodeName : String}
    {bytes : ByteArray} {outVid : ValueId} {outArr : Array Nat} {w : TensorVal UInt16}
    (hEv : coreFp16EvalCompute (.const (.fp16 bytes)) [] [{ shape := outArr, dtype := .fp16 }] = some [w])
    (hWSh : w.shape = outArr.toList) :
    evalNode onnxCoreQuantSem env {
        name := nodeName, op := .const (.fp16 bytes),
        inputs := #[], outputs := #[(outVid, { shape := outArr, dtype := .fp16 })]
      } = some (Env.set env outVid (liftFp16Tensor w)) :=
  evalSingleOutputNode_sem onnxCoreQuantSem env _ [] outVid _ w rfl
    (by simp [lookupAll])
    (by
      dsimp only [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
        unliftFp16Tensors?]
      rw [hEv]; rfl)
    hWSh

private def convInputs (xVid wVid : ValueId) (bInfo? : Option (ValueId × List Nat)) : Array ValueId :=
  match bInfo? with | none => #[xVid, wVid] | some (bVid, _) => #[xVid, wVid, bVid]

private theorem evalConv_node_sim {env : Env CoreQuantScalar} {nodeName : String}
    {kh kw sy sx groups : Nat} {pads outArr : Array Nat}
    {xVid wVid outVid : ValueId} {bInfo? : Option (ValueId × List Nat)}
    {x w y : TensorVal UInt16} {b? : Option (TensorVal UInt16)}
    (hX : env xVid = some (liftFp16Tensor x))
    (hW : env wVid = some (liftFp16Tensor w))
    (hB : (bInfo? = none ∧ b? = none) ∨
      ∃ bVid bSh tvB, bInfo? = some (bVid, bSh) ∧ b? = some tvB ∧ env bVid = some (liftFp16Tensor tvB))
    (hEv : evalCoreConvVal kh kw sy sx pads groups .none x w b? { shape := outArr, dtype := .fp16 } = some [y])
    (hYSh : y.shape = outArr.toList) :
    evalNode onnxCoreQuantSem env {
        name := nodeName, op := .conv kh kw sy sx pads groups bInfo?.isSome .none,
        inputs := convInputs xVid wVid bInfo?,
        outputs := #[(outVid, { shape := outArr, dtype := .fp16 })]
      } = some (Env.set env outVid (liftFp16Tensor y)) := by
  rcases hB with ⟨rfl, rfl⟩ | ⟨bVid, bSh, tvB, rfl, rfl, hEnvB⟩
  · exact evalSingleOutputNode_sem onnxCoreQuantSem env _ [liftFp16Tensor x, liftFp16Tensor w] outVid _ y rfl
      (by simp [convInputs, lookupAll, hX, hW])
      (by
        dsimp only [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
          unliftFp16Tensors?, coreFp16EvalCompute]
        rw [unliftFp16Tensor_liftFp16Tensor, unliftFp16Tensor_liftFp16Tensor]
        dsimp only; rw [hEv]; rfl)
      hYSh
  · exact evalSingleOutputNode_sem onnxCoreQuantSem env _
      [liftFp16Tensor x, liftFp16Tensor w, liftFp16Tensor tvB] outVid _ y rfl
      (by simp [convInputs, lookupAll, hX, hW, hEnvB])
      (by
        dsimp only [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
          unliftFp16Tensors?, coreFp16EvalCompute]
        rw [unliftFp16Tensor_liftFp16Tensor, unliftFp16Tensor_liftFp16Tensor, unliftFp16Tensor_liftFp16Tensor]
        dsimp only; rw [hEv]; rfl)
      hYSh

-- ============================================================================
-- 1. 1D-`Conv` Geometry, Lift/Unlift Helpers, and `lowerConv1D_sim`
-- ============================================================================

private theorem except_conv1d_autopad_cps {β : Type} {attrs : OnnxConv1DAttrs} {win s k : Nat}
    {cont : Nat × Nat → Except String β} {r : β} {P : Prop}
    (hk : ∀ pl pr, cont (pl, pr) = .ok r → P) :
    (have __do_jp := cont;
      if (attrs.autoPad == "NOTSET") = true then pure (attrs.pads?.getD (0, 0)) >>= __do_jp
      else if attrs.pads?.isSome = true then
        (throw s!"Conv1D: cannot specify both auto_pad='{attrs.autoPad}' and explicit pads" :
          Except String (Nat × Nat)) >>= __do_jp
      else if (attrs.autoPad == "VALID") = true then pure (0, 0) >>= __do_jp
      else
        let ow := (win + s - 1) / s
        let padW := ((ow - 1) * s + k) - win
        if (attrs.autoPad == "SAME_UPPER") = true then
          let pl := padW / 2
          pure (pl, padW - pl) >>= __do_jp
        else
          let pr := padW / 2
          pure (padW - pr, pr) >>= __do_jp) = .ok r → P := by
  intro h
  by_cases h1 : (attrs.autoPad == "NOTSET") = true
  · rw [ite_eq_left h1] at h; exact hk (attrs.pads?.getD (0, 0)).1 (attrs.pads?.getD (0, 0)).2 h
  · rw [ite_eq_right h1] at h
    by_cases h2 : attrs.pads?.isSome = true
    · rw [ite_eq_left h2] at h; exact except_throw_cps h
    · rw [ite_eq_right h2] at h
      by_cases h3 : (attrs.autoPad == "VALID") = true
      · rw [ite_eq_left h3] at h; exact hk 0 0 h
      · rw [ite_eq_right h3] at h
        let padW := (((win + s - 1) / s - 1) * s + k) - win
        by_cases h4 : (attrs.autoPad == "SAME_UPPER") = true
        · rw [ite_eq_left h4] at h; exact hk (padW / 2) (padW - padW / 2) h
        · rw [ite_eq_right h4] at h; exact hk (padW - padW / 2) (padW / 2) h

theorem resolveOnnxConv1D_props
    {attrs : OnnxConv1DAttrs} {cin win cout cinW k : Nat} {bSh? : Option (List Nat)}
    {rc : ResolvedOnnxConv1D}
    (hRes : resolveOnnxConv1D attrs [1, cin, win] [cout, cinW, k] bSh? = .ok rc) :
    0 < cin ∧ 0 < win ∧ 0 < cout ∧ 0 < cinW ∧ 0 < k ∧ k ≤ 8 ∧
    rc.k = k ∧ rc.outShape = [1, cout, rc.wout] ∧ 0 < rc.wout ∧
    logicalToDims? [1, cin, 1, win] = some { c := cin, h := 1, w := win } ∧
    logicalToDims? [1, cout, 1, rc.wout] = some { c := cout, h := 1, w := rc.wout } ∧
    logicalToDims? [1, cout, rc.wout] = some { c := cout, h := 1, w := rc.wout } ∧
    (∃ pt' pl' isDw,
      checkCoreConvGeom? { c := cin, h := 1, w := win } { c := cout, h := 1, w := rc.wout }
        1 k 1 rc.sx rc.pads rc.groups = some (pt', pl', isDw) ∧
      cinW = (if isDw then 1 else cin) ∧
      (rc.groups = 1 → isDw = false ∧ cinW = cin)) ∧
    (∀ bSh, bSh? = some bSh → bSh = [cout]) := by
  revert hRes; unfold resolveOnnxConv1D
  dsimp -zetaHave only
  refine except_ite_throw_jp fun hPosNeg => ?_; dsimp -zetaHave only
  extract_lets -underBinder +onlyGivenNames jpK
  refine cps_trans (B := jpK () = .ok rc) ?_ ?_
  · clear_value jpK
    cases attrs.kernelShape? with
    | none => exact id
    | some kA =>
      dsimp only
      cases (kA != k) with
      | true => exact except_throw_cps
      | false => exact id
  · intro hJpK; dsimp -zetaHave only [jpK] at hJpK; clear jpK; revert hJpK
    refine have_elim (except_ite_throw_jp fun _ => ?_); dsimp -zetaHave only
    extract_lets -underBinder +onlyGivenNames jpB
    refine cps_trans (B := (∀ bSh, bSh? = some bSh → bSh = [cout]) ∧ jpB () = .ok rc) ?_ ?_
    · clear_value jpB
      cases hBOpt : bSh? with
      | none => exact fun h => ⟨(fun _ heq => nomatch heq), h⟩
      | some bSh =>
        dsimp only
        cases hEq : (bSh != [cout]) with
        | true => exact except_throw_cps
        | false => exact fun h => ⟨(fun _ heq => by cases heq; simpa [bne_eq_false_iff_eq] using hEq), h⟩
    · rintro ⟨hBiasOk, hJpB⟩; dsimp -zetaHave only [jpB] at hJpB; clear jpB; revert hJpB
      refine have_elim (except_ite_throw_jp fun _ => ?_); dsimp -zetaHave only
      refine except_conv1d_autopad_cps fun pl pr => ?_; dsimp -zetaHave only
      refine except_ite_throw_jp fun _ => except_ite_prop_throw_jp fun _ =>
        have_elim (have_elim (have_elim (have_elim (have_elim ?_))))
      have hPos : 0 < cin ∧ 0 < win ∧ 0 < cout ∧ 0 < cinW ∧ 0 < k ∧ k ≤ 8 := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, Nat.not_lt] at hPosNeg
        omega
      let wout := (win + pl + pr - k) / (attrs.stride?.getD 1) + 1
      have hWoutPos : 0 < wout := Nat.succ_pos _
      have hInD := logicalToDims?_4d hPos.1 (h := 1) (by decide) hPos.2.1
      have hOutD := logicalToDims?_4d hPos.2.2.1 (h := 1) (by decide) hWoutPos
      have hOutD3 := logicalToDims?_3d hPos.2.2.1 hWoutPos
      rw [hInD, hOutD]; dsimp -zetaHave only
      generalize hGeom : checkCoreConvGeom? { c := cin, h := 1, w := win } { c := cout, h := 1, w := wout }
        1 k 1 (attrs.stride?.getD 1) #[0, pl, 0, pr] (attrs.group?.getD 1) = gRes?
      cases gRes? with
      | none => exact fun h => nomatch h
      | some gRes =>
        rcases gRes with ⟨pt', pl', isDw⟩
        dsimp -zetaHave only
        refine have_elim (except_ite_throw_jp fun hCinWNe => ?_)
        intro hPure; cases hPure
        have hCinWEq : cinW = (if isDw then 1 else cin) := by simpa [bne_eq_false_iff_eq] using hCinWNe
        have hGrp1Imp : attrs.group?.getD 1 = 1 → isDw = false ∧ cinW = cin := by
          intro hG1
          rw [hG1] at hGeom
          unfold checkCoreConvGeom? at hGeom
          dsimp only at hGeom
          have hDwFalse : isDw = false := by
            split at hGeom <;> (
              split at hGeom
              · simp only [Option.some.injEq, Prod.mk.injEq] at hGeom
                rw [← hGeom.2.2]
                by_cases hC1 : cin = 1
                · subst hC1; simp
                · simp [beq_false_of_ne (Ne.symm hC1)]
              · cases hGeom)
          subst hDwFalse
          exact ⟨rfl, by simpa using hCinWEq⟩
        exact ⟨hPos.1, hPos.2.1, hPos.2.2.1, hPos.2.2.2.1, hPos.2.2.2.2.1, hPos.2.2.2.2.2,
          rfl, rfl, hWoutPos, rfl, hOutD, hOutD3,
          ⟨pt', pl', isDw, hGeom, hCinWEq, hGrp1Imp⟩, hBiasOk⟩

theorem evalReshape_1D_lift (cin win : Nat) (hCin : 0 < cin) (hWin : 0 < win)
    (x : TensorVal UInt16) (hSh : x.shape = [1, cin, win]) :
    evalReshape #[1, cin, 1, win] x = some (liftOnnxTensorVal1DTo4D cin win x hSh) := by
  unfold evalReshape
  have hProd : shapeProd (#[1, cin, 1, win] : Array Nat).toList = shapeProd x.shape := by
    rw [hSh]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
  have hPos : (#[1, cin, 1, win] : Array Nat).all (· > 0) = true :=
    array_all_pos_of_list (sh := [1, cin, 1, win]) (by simp [hCin, hWin])
  simp only [dite_eq_left hProd, hPos, ↓reduceIte]
  rfl

theorem evalReshape_1D_unlift (cout wout : Nat) (hCout : 0 < cout) (hWout : 0 < wout)
    (y4 : TensorVal UInt16) (hSh : y4.shape = [1, cout, 1, wout]) :
    ∃ y : TensorVal UInt16,
      unliftOnnxTensorVal4DTo1D cout wout y4 = some y ∧
      evalReshape #[1, cout, wout] y4 = some y ∧
      y.shape = [1, cout, wout] ∧
      ((∀ idx, isF16NaN (y4.data idx) = false) → ∀ idx, isF16NaN (y.data idx) = false) := by
  have hProd : shapeProd (#[1, cout, wout] : Array Nat).toList = shapeProd y4.shape := by
    rw [hSh]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
  let y : TensorVal UInt16 := {
    shape := [1, cout, wout]
    data := fun idx => y4.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProd⟩
  }
  have hUnl : unliftOnnxTensorVal4DTo1D cout wout y4 = some y := by
    unfold unliftOnnxTensorVal4DTo1D; simp only [hSh, ↓reduceDIte]; rfl
  have hRsh : evalReshape #[1, cout, wout] y4 = some y := by
    unfold evalReshape
    have hPos : (#[1, cout, wout] : Array Nat).all (· > 0) = true :=
      array_all_pos_of_list (sh := [1, cout, wout]) (by simp [hCout, hWout])
    simp only [dite_eq_left hProd, hPos, ↓reduceIte]; rfl
  exact ⟨y, hUnl, hRsh, rfl, fun hNN idx => hNN _⟩

private theorem evalCoreConstVal_weight1D
    {wSpec : OnnxInitSpec} {cout cinW k : Nat} {w : TensorVal UInt16}
    (hSpecSh : wSpec.shape = [cout, cinW, k])
    (hPos : 0 < cout ∧ 0 < cinW ∧ 0 < k)
    (hW : w = { shape := wSpec.shape, data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000 }) :
    coreFp16EvalCompute (.const (.fp16 wSpec.fp16Bytes)) []
      [{ shape := #[cout, cinW, 1, k], dtype := .fp16 }] =
      some [liftOnnxWeight1DTo4D cout cinW k w (by rw [hW, hSpecSh])] := by
  have hPos4 : ([cout, cinW, 1, k] : List Nat).all (· > 0) = true := by
    simp [hPos.1, hPos.2.1, hPos.2.2]
  have hSz4 : wSpec.fp16Bytes.size = 2 * shapeProd [cout, cinW, 1, k] := by
    have hB := wSpec.bytesSize; rw [hSpecSh] at hB
    simpa [shapeProd, Nat.one_mul, Nat.mul_one] using hB
  rw [evalCoreConstVal_fp16 wSpec.fp16Bytes [cout, cinW, 1, k] hPos4 hSz4]
  simp only [Option.some.injEq, List.cons.injEq, and_true]
  refine tensorVal_ext_u16 rfl fun _ _ _ => ?_
  subst hW; rfl

private theorem evalCoreConstVal_weight1D_H
    {wSpec : OnnxInitSpec} {cout cinW k : Nat}
    (hSpecSh : wSpec.shape = [cout, cinW, k])
    (hPos : 0 < cout ∧ 0 < cinW ∧ 0 < k) :
    let w : TensorVal UInt16 := {
      shape := wSpec.shape
      data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000
    }
    let w4 : TensorVal UInt16 := {
      shape := [cout, cinW, k, 1]
      data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000
    }
    evalReshape #[cout, cinW, k, 1] w = some w4 ∧
    coreFp16EvalCompute (.const (.fp16 wSpec.fp16Bytes)) []
      [{ shape := #[cout, cinW, k, 1], dtype := .fp16 }] = some [w4] := by
  intro w w4
  have hPos4 : ([cout, cinW, k, 1] : List Nat).all (· > 0) = true := by
    simp [hPos.1, hPos.2.1, hPos.2.2]
  have hProd : shapeProd (#[cout, cinW, k, 1] : Array Nat).toList = shapeProd w.shape := by
    simp [w, hSpecSh, shapeProd, Nat.mul_one]
  have hPosArr : (#[cout, cinW, k, 1] : Array Nat).all (· > 0) = true :=
    array_all_pos_of_list hPos4
  have hSz4 : wSpec.fp16Bytes.size = 2 * shapeProd [cout, cinW, k, 1] := by
    have hB := wSpec.bytesSize; rw [hSpecSh] at hB
    simpa [shapeProd, Nat.one_mul, Nat.mul_one] using hB
  refine ⟨?_, evalCoreConstVal_fp16 wSpec.fp16Bytes [cout, cinW, k, 1] hPos4 hSz4⟩
  unfold evalReshape
  simp only [dite_eq_left hProd, hPosArr, ↓reduceIte, Option.some.injEq]
  exact tensorVal_ext_u16 rfl fun _ _ _ => rfl

private theorem resolveOnnxConv1DExtended_props
    {attrs : OnnxConv1DAttrs} {cin win cout cinW k : Nat} {bSh? : Option (List Nat)}
    {rc : ResolvedOnnxConv1DExtended}
    (hRes : resolveOnnxConv1DExtended attrs [1, cin, win] [cout, cinW, k] bSh? = .ok rc) :
    0 < cin ∧ 0 < win ∧ 0 < cout ∧ 0 < cinW ∧ 0 < k ∧ k ≤ 16 ∧ 0 < rc.stride ∧
    rc.k = k ∧ rc.outShape = [1, cout, rc.hout] ∧ 0 < rc.hout ∧
    (rc.stride ≥ 3 → 0 < rc.hfull ∧ (rc.hout - 1) * rc.stride + 1 ≤ rc.hfull) ∧
    logicalToDims? [1, cin, win, 1] = some { c := cin, h := win, w := 1 } ∧
    logicalToDims? [1, cout, if rc.stride ≥ 3 then rc.hfull else rc.hout, 1] =
      some { c := cout, h := if rc.stride ≥ 3 then rc.hfull else rc.hout, w := 1 } ∧
    logicalToDims? [1, cout, rc.hout] = some { c := cout, h := 1, w := rc.hout } ∧
    (∃ pt' pl' isDw,
      checkCoreConvGeom? { c := cin, h := win, w := 1 }
        { c := cout, h := if rc.stride ≥ 3 then rc.hfull else rc.hout, w := 1 }
        k 1 (if rc.stride ≥ 3 then 1 else rc.stride) 1 #[rc.pl, 0, rc.pr, 0] rc.groups =
          some (pt', pl', isDw) ∧
      cinW = (if isDw then 1 else cin)) ∧
    (∀ bSh, bSh? = some bSh → bSh = [cout]) := by
  revert hRes; unfold resolveOnnxConv1DExtended
  dsimp -zetaHave only
  refine except_ite_throw_jp fun hPosNeg => except_ite_throw_jp fun _ => ?_; dsimp -zetaHave only
  extract_lets -underBinder +onlyGivenNames jpK
  refine cps_trans (B := jpK () = .ok rc) ?_ ?_
  · clear_value jpK
    cases attrs.kernelShape? with
    | none => exact id
    | some kA =>
      dsimp only
      cases (kA != k) with
      | true => exact except_throw_cps
      | false => exact id
  · intro hJpK; dsimp -zetaHave only [jpK] at hJpK; clear jpK; revert hJpK
    refine have_elim (except_ite_throw_jp fun _ => ?_); dsimp -zetaHave only
    extract_lets -underBinder +onlyGivenNames jpB
    refine cps_trans (B := (∀ bSh, bSh? = some bSh → bSh = [cout]) ∧ jpB () = .ok rc) ?_ ?_
    · clear_value jpB
      cases hBOpt : bSh? with
      | none => exact fun h => ⟨(fun _ heq => nomatch heq), h⟩
      | some bSh =>
        dsimp only
        cases hEq : (bSh != [cout]) with
        | true => exact except_throw_cps
        | false => exact fun h => ⟨(fun _ heq => by cases heq; simpa [bne_eq_false_iff_eq] using hEq), h⟩
    · rintro ⟨hBiasOk, hJpB⟩; dsimp -zetaHave only [jpB] at hJpB; clear jpB; revert hJpB
      refine have_elim (except_ite_throw_jp fun hSZero => except_ite_throw_jp fun _ => ?_); dsimp -zetaHave only
      refine except_conv1d_autopad_cps fun pl pr => ?_; dsimp -zetaHave only
      refine except_ite_throw_jp fun _ => except_ite_prop_throw_jp fun _ =>
        have_elim (have_elim (except_ite_throw_jp fun _ => except_ite_throw_jp fun _ =>
          have_elim (have_elim (have_elim (have_elim (have_elim (have_elim ?_)))))))
      have hPos : 0 < cin ∧ 0 < win ∧ 0 < cout ∧ 0 < cinW ∧ 0 < k ∧ k ≤ 16 := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, Nat.not_lt] at hPosNeg
        omega
      have hSPos : 0 < attrs.stride?.getD 1 := by simp only [beq_eq_false_iff_ne] at hSZero; omega
      let s := attrs.stride?.getD 1
      let hout := (win + pl + pr - k) / s + 1
      let hfull := win + pl + pr - k + 1
      let convH := if s ≥ 3 then hfull else hout
      let convSy := if s ≥ 3 then 1 else s
      have hHoutPos : 0 < hout := Nat.succ_pos _
      have hHfullPos : 0 < hfull := Nat.succ_pos _
      have hConvHPos : 0 < convH := by dsimp only [convH]; split <;> omega
      have hInDT := logicalToDims?_4d hPos.1 hPos.2.1 (w := 1) (by decide)
      have hOutDT := logicalToDims?_4d hPos.2.2.1 hConvHPos (w := 1) (by decide)
      have hOutD3 := logicalToDims?_3d hPos.2.2.1 hHoutPos
      rw [hInDT, hOutDT]; dsimp -zetaHave only
      generalize hGeom : checkCoreConvGeom? { c := cin, h := win, w := 1 } { c := cout, h := convH, w := 1 }
        k 1 convSy 1 #[pl, 0, pr, 0] (attrs.group?.getD 1) = gRes?
      cases gRes? with
      | none => exact fun h => nomatch h
      | some gRes =>
        rcases gRes with ⟨pt', pl', isDw⟩
        dsimp -zetaHave only
        refine have_elim (except_ite_throw_jp fun hCinWNe => ?_)
        intro hPure; cases hPure
        have hCinWEq : cinW = (if isDw then 1 else cin) := by simpa [bne_eq_false_iff_eq] using hCinWNe
        have hSliceLe : (hout - 1) * s + 1 ≤ hfull := by
          have hDiv : (win + pl + pr - k) / s * s ≤ win + pl + pr - k := Nat.div_mul_le_self _ _
          dsimp only [hout, hfull]; rw [Nat.add_sub_cancel]; omega
        exact ⟨hPos.1, hPos.2.1, hPos.2.2.1, hPos.2.2.2.1, hPos.2.2.2.2.1, hPos.2.2.2.2.2, hSPos,
          rfl, rfl, hHoutPos, fun _ => ⟨hHfullPos, hSliceLe⟩,
          rfl, hOutDT, hOutD3, ⟨pt', pl', isDw, hGeom, hCinWEq⟩, hBiasOk⟩

private theorem validSliceParams_conv1d_ext {cout hfull hout s : Nat}
    (hCout : 0 < cout) (hHout : 0 < hout) (hS : 0 < s) (hLe : (hout - 1) * s + 1 ≤ hfull) :
    let beg := #[0, 0, 0, 0]
    let en := #[1, cout, (hout - 1) * s + 1, 1]
    let st := #[1, 1, s, 1]
    validSliceParams [1, cout, hfull, 1] beg en st = true ∧
    sliceShape [1, cout, hfull, 1] beg en st = [1, cout, hout, 1] := by
  intro beg en st
  have hStep : ((hout - 1) * s + 1 + s - 1) / s = hout := by
    have hEq : (hout - 1) * s + 1 + s - 1 = hout * s := by
      cases hout with | zero => omega | succ h' => simp [Nat.succ_mul]
    rw [hEq, Nat.mul_div_cancel hout hS]
  refine ⟨?_, ?_⟩
  · unfold validSliceParams
    simp [beg, en, st]
    intro i hi
    match i with
    | 0 => simp
    | 1 => simp [hCout]
    | 2 => simp [hS, hLe]
    | 3 => simp
    | n + 4 => omega
  · unfold sliceShape sliceAxisDim
    simp [beg, en, st, List.range, List.range.loop]
    refine ⟨fun h => absurd h (by omega), ?_⟩
    simp only [show s ≠ 0 by omega, ↓reduceIte]
    have hEq : (hout - 1) * s + 1 + s - 1 = (hout - 1) * s + s := by omega
    rw [← hEq]; exact hStep

-- ============================================================================
-- 2. Forward ONNX Semantics Helpers for `evalOnnxConv1D` & `evalOnnxNode`
-- ============================================================================

private def Conv1DBiasRel (inits : List OnnxInitSpec) (nextVid : Nat) (envOnnx : OnnxValEnv)
    (envCore : Env CoreQuantScalar) (nd : OnnxNode)
    (bInfo? : Option (ValueId × List Nat)) (tvB? : Option (TensorVal UInt16)) : Prop :=
  (optionalInputName nd = none ∧ bInfo? = none ∧ tvB? = none) ∨
  ∃ bn bSpec bVid bSh tvB,
    optionalInputName nd = some bn ∧
    onnxFp16InitLookup inits bn = some bSpec ∧
    bInfo? = some (bVid, bSh) ∧
    tvB? = some tvB ∧
    onnxValEnvLookup envOnnx bn = some tvB ∧
    bVid < nextVid ∧
    envCore bVid = some (liftFp16Tensor tvB) ∧
    tvB.shape = bSh

private theorem evalOnnxConv1DExtended_ok
    {attrs : OnnxConv1DAttrs} {cin win cout cinW : Nat}
    {tvX tvW x4 xT w4 yT y4 yOnnx : TensorVal UInt16} {tvB? : Option (TensorVal UInt16)}
    {outName : String} {envOnnx : OnnxValEnv} {rc : ResolvedOnnxConv1DExtended}
    (hRc : resolveOnnxConv1DExtended attrs tvX.shape tvW.shape (tvB?.map (·.shape)) = .ok rc)
    (hRshX4 : evalReshape #[1, cin, 1, win] tvX = some x4)
    (hTrX : evalTranspose #[0, 1, 3, 2] x4 = some xT)
    (hRshW4 : evalReshape #[cout, cinW, rc.k, 1] tvW = some w4)
    (hConvBranch :
      (rc.stride == 1 || rc.stride == 2) = true ∧
        evalCoreConvVal rc.k 1 rc.stride 1 #[rc.pl, 0, rc.pr, 0] rc.groups .none xT w4 tvB?
          { shape := #[1, cout, rc.hout, 1], dtype := .fp16 } = some [yT] ∨
      (rc.stride == 1 || rc.stride == 2) = false ∧
        ∃ yFull,
          evalCoreConvVal rc.k 1 1 1 #[rc.pl, 0, rc.pr, 0] rc.groups .none xT w4 tvB?
            { shape := #[1, cout, rc.hfull, 1], dtype := .fp16 } = some [yFull] ∧
          evalSlice #[0, 0, 0, 0] #[1, cout, (rc.hout - 1) * rc.stride + 1, 1] #[1, 1, rc.stride, 1] yFull =
            some yT)
    (hTrY : evalTranspose #[0, 1, 3, 2] yT = some y4)
    (hRshY : evalReshape #[1, cout, rc.hout] y4 = some yOnnx) :
    evalOnnxConv1DExtended attrs cin win cout cinW tvX tvW tvB? outName envOnnx =
      .ok ((outName, yOnnx) :: envOnnx) := by
  unfold evalOnnxConv1DExtended
  refine except_bind_ok_eq hRc ?_
  rw [hRshX4]; dsimp -zetaHave only
  rw [hTrX]; dsimp -zetaHave only
  rw [hRshW4]; dsimp -zetaHave only
  extract_lets -underBinder +onlyGivenNames jpYT
  refine Eq.trans (b := jpYT yT) ?_ ?_
  · clear_value jpYT
    rcases hConvBranch with ⟨h12, hEvC⟩ | ⟨h12F, yFull, hEvC, hEvS⟩
    · rw [h12, ite_eq_left rfl]; refine except_have_eq ?_; rw [hEvC]; rfl
    · rw [h12F, ite_eq_right Bool.false_ne_true]; refine except_have_eq ?_
      rw [hEvC]; dsimp -zetaHave only
      refine except_have_eq (except_have_eq (except_have_eq ?_))
      rw [hEvS]; rfl
  dsimp -zetaHave only [jpYT]; clear jpYT
  rw [hTrY]; dsimp -zetaHave only
  rw [hRshY]; rfl

private theorem evalOnnxConv1D_ok
    {inits : List OnnxInitSpec} {nextVid : Nat} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    {nd : OnnxNode} {wSpec : OnnxInitSpec} {attrs : OnnxConv1DAttrs}
    {cin win cout cinW k : Nat} {tvX tvW yOnnx : TensorVal UInt16}
    {bInfo? : Option (ValueId × List Nat)} {tvB? : Option (TensorVal UInt16)}
    (hArity : ((nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1) = false)
    (hOutNe : nd.outputs[0]!.isEmpty = false)
    (hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false)
    (hOnnxX : onnxValEnvLookup envOnnx nd.inputs[0]! = some tvX)
    (hWSpec : onnxFp16InitLookup inits nd.inputs[1]! = some wSpec)
    (hOnnxW : onnxValEnvLookup envOnnx nd.inputs[1]! = some tvW)
    (hBiasRel : Conv1DBiasRel inits nextVid envOnnx envCore nd bInfo? tvB?)
    (hAttrs : parseOnnxConv1DAttrs nd.attributes.toList = .ok attrs)
    (hTvXSh : tvX.shape = [1, cin, win]) (hTvWSh : tvW.shape = [cout, cinW, k])
    (hBody :
      (∃ rc y4,
        resolveOnnxConv1D attrs [1, cin, win] [cout, cinW, k] (tvB?.map (·.shape)) = .ok rc ∧
        evalCoreConvVal 1 rc.k 1 rc.sx rc.pads rc.groups .none
          (liftOnnxTensorVal1DTo4D cin win tvX hTvXSh)
          (liftOnnxWeight1DTo4D cout cinW k tvW hTvWSh) tvB?
          { shape := #[1, cout, 1, rc.wout], dtype := .fp16 } = some [y4] ∧
        unliftOnnxTensorVal4DTo1D cout rc.wout y4 = some yOnnx) ∨
      (∃ fastErr,
        resolveOnnxConv1D attrs [1, cin, win] [cout, cinW, k] (tvB?.map (·.shape)) = .error fastErr ∧
        ((9 <= k && k <= 16) || attrs.stride?.getD 1 >= 3) = true ∧
        evalOnnxConv1DExtended attrs cin win cout cinW tvX tvW tvB? nd.outputs[0]! envOnnx =
          .ok ((nd.outputs[0]!, yOnnx) :: envOnnx))) :
    evalOnnxConv1D inits envOnnx nd = .ok ((nd.outputs[0]!, yOnnx) :: envOnnx) := by
  unfold evalOnnxConv1D
  refine except_ite_throw_false_eq hArity
    (except_have_eq (except_have_eq (except_have_eq (except_have_eq
      (except_ite_throw_false_eq hOutNe (except_ite_throw_false_eq hNotDupOnnx ?_))))))
  rw [hOnnxX]; dsimp -zetaHave only
  refine except_ite_throw_false_eq (by rw [hWSpec]; rfl) ?_
  rw [hOnnxW]; dsimp -zetaHave only
  extract_lets -underBinder +onlyGivenNames jpBias
  refine Eq.trans (b := jpBias tvB?) ?_ ?_
  · clear_value jpBias
    rcases hBiasRel with ⟨hOptN, _, rfl⟩ | ⟨bn, bSpec, _, _, tvB, hOptS, hBSp, _, rfl, hOnnxB, _, _, _⟩
    · dsimp only [optionalInputName] at hOptN; rw [hOptN]; rfl
    · dsimp only [optionalInputName] at hOptS; rw [hOptS]; dsimp -zetaHave only
      refine except_ite_throw_false_eq (by rw [hBSp]; rfl) ?_
      rw [hOnnxB]; rfl
  dsimp -zetaHave only [jpBias]; clear jpBias
  refine except_bind_ok_eq hAttrs ?_
  cases tvX with | mk xSh xData =>
  cases tvW with | mk wSh wData =>
  dsimp only at hTvXSh hTvWSh
  subst hTvXSh; subst hTvWSh
  dsimp -zetaHave only
  rcases hBody with ⟨rc, y4, hFastO, hEvC, hUnl⟩ | ⟨fastErr, hFastO, hExtCond, hEvalExt⟩
  · rw [hFastO]; dsimp -zetaHave only
    refine except_have_eq (except_have_eq (except_have_eq ?_))
    rw [hEvC]; dsimp -zetaHave only; rw [hUnl]; rfl
  · rw [hFastO]; dsimp -zetaHave only
    refine except_have_eq ?_
    rw [hExtCond, ite_eq_left rfl]; exact hEvalExt

private theorem evalOnnxNode_conv1D_ok
    {opset : Int} {inits : List OnnxInitSpec} {quantInits : OnnxQuantInitMap}
    {int64Inits : OnnxInt64InitMap} {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv}
    {nd : OnnxNode} {tvX yOnnx : TensorVal UInt16} {cin win : Nat}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Conv")
    (hInGe1 : nd.inputs.size >= 1)
    (hOnnxX : onnxValEnvLookup envOnnx nd.inputs[0]! = some tvX)
    (hTvXSh : tvX.shape = [1, cin, win])
    (hNotQuantOnnx : (nd.inputs.size >= 2 && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome) = false)
    (hEv : evalOnnxConv1D inits envOnnx nd = .ok ((nd.outputs[0]!, yOnnx) :: envOnnx)) :
    evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok (((nd.outputs[0]!, yOnnx) :: envOnnx), int64Inits, deqEnv) := by
  unfold evalOnnxNode
  refine except_ite_throw_false_eq hDomOk
    (except_bind_ok_eq hDisjI64 (except_bind_ok_eq hDisjQ (except_bind_ok_eq hDisjD ?_)))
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
  rw [hIs3D, ite_eq_left rfl, hNotQuantOnnx, ite_eq_right Bool.false_ne_true]
  exact except_bind_ok_eq hEv rfl

-- ============================================================================
-- 3. Fast and Extended 1D-`Conv` Branch Simulation Lemmas
-- ============================================================================

private theorem lowerConv1D_fast_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {int64Inits : OnnxInt64InitMap} {quantInits : OnnxQuantInitMap}
    {nd : OnnxNode}
    {nextVid : Nat} {mp : OnnxLowerMap}
    {envOnnx : OnnxValEnv} {deqEnv : OnnxDeqWeightMap} {envCore : Env CoreQuantScalar}
    {xVid : ValueId} {cin win cout cinW k : Nat} {wSpec : OnnxInitSpec}
    {bInfo? : Option (ValueId × List Nat)} {attrs : OnnxConv1DAttrs}
    {rc : ResolvedOnnxConv1D} {tvX tvW : TensorVal UInt16} {tvB? : Option (TensorVal UInt16)}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjDeq : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Conv")
    (hArity : ((nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1) = false)
    (hOutNe : nd.outputs[0]!.isEmpty = false)
    (hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false)
    (hInGe1 : nd.inputs.size >= 1)
    (hNotQuantOnnx : (nd.inputs.size >= 2 && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome) = false)
    (hOnnxX : onnxValEnvLookup envOnnx nd.inputs[0]! = some tvX)
    (hCoreX : envCore xVid = some (liftFp16Tensor tvX))
    (hTvXSh : tvX.shape = [1, cin, win])
    (hWSpec : onnxFp16InitLookup inits nd.inputs[1]! = some wSpec)
    (hWSh3 : wSpec.shape = [cout, cinW, k])
    (hOnnxW : onnxValEnvLookup envOnnx nd.inputs[1]! = some tvW)
    (hTvWDef : tvW = { shape := wSpec.shape, data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000 })
    (hBiasRel : Conv1DBiasRel inits nextVid envOnnx envCore nd bInfo? tvB?)
    (hBShEq : tvB?.map TensorVal.shape = bInfo?.map Prod.snd)
    (hAttrs : parseOnnxConv1DAttrs nd.attributes.toList = .ok attrs)
    (hFast : resolveOnnxConv1D attrs [1, cin, win] [cout, cinW, k] (bInfo?.map Prod.snd) = .ok rc)
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid (nextVid + 4) mp
      ((nd.outputs[0]!, nextVid + 3, rc.outShape, false) :: mp)
      [ { name := s!"{baseName}_x4d", op := .reshape #[1, cin, 1, win],
          inputs := #[xVid], outputs := #[(nextVid, { shape := #[1, cin, 1, win], dtype := .fp16 })] },
        { name := s!"{baseName}_w4d", op := .const (.fp16 wSpec.fp16Bytes),
          inputs := #[], outputs := #[(nextVid + 1, { shape := #[cout, cinW, 1, k], dtype := .fp16 })] },
        { name := s!"{baseName}_conv", op := .conv 1 rc.k 1 rc.sx rc.pads rc.groups bInfo?.isSome .none,
          inputs := convInputs nextVid (nextVid + 1) bInfo?,
          outputs := #[(nextVid + 2, { shape := #[1, cout, 1, rc.wout], dtype := .fp16 })] },
        { name := baseName, op := .reshape #[1, cout, rc.wout],
          inputs := #[nextVid + 2], outputs := #[(nextVid + 3, { shape := #[1, cout, rc.wout], dtype := .fp16 })] } ]
      deqEnv envOnnx envCore := by
  intro baseName
  obtain ⟨hCin, hWin, hCout, hCinW, hKPos, _, hRcK, hOutShEq, hWoutPos,
    hInD4, hOutD4, hOutD3, ⟨pt', pl', isDw, hGeom, hCinWEq, _⟩, hBiasShOk⟩ :=
    resolveOnnxConv1D_props hFast
  have hTvWSh : tvW.shape = [cout, cinW, k] := by rw [hTvWDef]; exact hWSh3
  let x4 := liftOnnxTensorVal1DTo4D cin win tvX hTvXSh
  let w4 := liftOnnxWeight1DTo4D cout cinW k tvW hTvWSh
  have hWB : coreConvWBShapeOk w4 tvB? cin cout 1 k isDw = true := by
    unfold coreConvWBShapeOk
    have hW4Sh : w4.shape = [cout, if isDw then 1 else cin, 1, k] := by simp [w4, liftOnnxWeight1DTo4D, hCinWEq]
    simp only [hW4Sh, beq_self_eq_true, Bool.true_and]
    rcases hBiasRel with ⟨_, _, rfl⟩ | ⟨_, _, _, bSh, tvB, _, _, hBInf, rfl, _, _, _, hShB⟩
    · rfl
    · simp [hShB, hBiasShOk bSh (by simp [hBInf])]
  have hPair4 : convShapePairOk x4.shape [1, cout, 1, rc.wout] 1 k 1 rc.sx rc.pads rc.groups = true := rfl
  obtain ⟨_, y4, hEvalConv4, hY4Sh, hY4NN⟩ :=
    evalCoreConvVal_of_geom x4 w4 tvB? [1, cout, 1, rc.wout]
      { c := cin, h := 1, w := win } { c := cout, h := 1, w := rc.wout }
      1 k 1 rc.sx rc.pads rc.groups pt' pl' isDw hInD4 hOutD4 hPair4 hGeom hWB
  obtain ⟨yOnnx, hUnlY, hRshY, hYSh, hYNNImp⟩ :=
    evalReshape_1D_unlift cout rc.wout hCout hWoutPos y4 hY4Sh
  have hYNN : ∀ idx, isF16NaN (yOnnx.data idx) = false := hYNNImp hY4NN
  have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
    liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYSh]; rfl)
  have hEvalConv1DNd := evalOnnxConv1D_ok hArity hOutNe hNotDupOnnx hOnnxX hWSpec hOnnxW
    hBiasRel hAttrs hTvXSh hTvWSh (Or.inl ⟨rc, y4, hBShEq.symm ▸ hFast, hRcK.symm ▸ hEvalConv4, hUnlY⟩)
  have hEvalNd := evalOnnxNode_conv1D_ok (opset := opset) hDomOk hDisjI64 hDisjQ hDisjDeq hOp hInGe1
    hOnnxX hTvXSh hNotQuantOnnx hEvalConv1DNd
  have st0 := CoreMacroState.init hRel
  have hNd1 := evalReshape_node_sim (nodeName := s!"{baseName}_x4d") (outVid := nextVid)
    hCoreX (evalReshape_1D_lift cin win hCin hWin tvX hTvXSh) rfl
  let env1 := Env.set envCore nextVid (liftFp16Tensor x4)
  have st1 := st0.stepNoLut _ _ (fun _ h => by cases h) hNd1
  have hNd2 := evalConst_node_sim (env := env1) (nodeName := s!"{baseName}_w4d") (outVid := nextVid + 1)
    (evalCoreConstVal_weight1D hWSh3 ⟨hCout, hCinW, hKPos⟩ hTvWDef) rfl
  let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor w4)
  have st2 := st1.stepNoLut _ _ (fun _ h => by cases h) hNd2
  have hEnv2X4 : env2 nextVid = some (liftFp16Tensor x4) := by
    dsimp only [env2, env1]; rw [env_set_ne, env_set_same]; omega
  have hEnv2B : (bInfo? = none ∧ tvB? = none) ∨
      ∃ bVid bSh tvB, bInfo? = some (bVid, bSh) ∧ tvB? = some tvB ∧ env2 bVid = some (liftFp16Tensor tvB) := by
    rcases hBiasRel with ⟨_, h1, h2⟩ | ⟨_, _, bVid, bSh, tvB, _, _, h1, h2, _, hBLt, hCoreB, _⟩
    · exact Or.inl ⟨h1, h2⟩
    · refine Or.inr ⟨bVid, bSh, tvB, h1, h2, ?_⟩
      dsimp only [env2, env1]
      rw [env_set_ne, env_set_ne]; exact hCoreB
      · exact Nat.ne_of_lt hBLt
      · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hBLt (Nat.le_add_right _ 1))
  have hNd3 := evalConv_node_sim (nodeName := s!"{baseName}_conv") (outVid := nextVid + 2)
    hEnv2X4 (env_set_same env1 (nextVid + 1) _) hEnv2B (hRcK.symm ▸ hEvalConv4) (by simpa using hY4Sh)
  let env3 := Env.set env2 (nextVid + 2) (liftFp16Tensor y4)
  have st3 := st2.stepNoLut _ _ (fun _ h => by cases h) hNd3
  have hNd4 : evalNode onnxCoreQuantSem env3 {
      name := baseName, op := .reshape #[1, cout, rc.wout],
      inputs := #[nextVid + 2], outputs := #[(nextVid + 3, { shape := #[1, cout, rc.wout], dtype := .fp16 })]
    } = some (Env.set env3 (nextVid + 3) (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
    rw [hLiftY]
    exact evalReshape_node_sim (env_set_same env2 (nextVid + 2) _) hRshY (by simpa using hYSh)
  exact st3.finishSingleNoLut hRel (hYSh.trans hOutShEq.symm)
    (by rw [hOutShEq, onnxShapeToDims?_of_logicalToDims? hOutD3]; rfl)
    hNotDupOnnx hEvalNd _ (fun _ h => by cases h) hNd4 (fun _ => hYNN)

private theorem lowerConv1D_ext_post_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {int64Inits : OnnxInt64InitMap} {quantInits : OnnxQuantInitMap}
    {nd : OnnxNode} {nextVid nvAfterConv nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {preTrNodes coreNds : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {deqEnv : OnnxDeqWeightMap} {envCore envPreTr : Env CoreQuantScalar}
    {cin win cout cinW k : Nat} {yTVid : ValueId} {wSpec : OnnxInitSpec}
    {bInfo? : Option (ValueId × List Nat)} {attrs : OnnxConv1DAttrs}
    {rc : ResolvedOnnxConv1DExtended} {fastErr : String}
    {tvX tvW x4 xT w4 yT : TensorVal UInt16} {tvB? : Option (TensorVal UInt16)}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjDeq : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Conv")
    (hArity : ((nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1) = false)
    (hOutNe : nd.outputs[0]!.isEmpty = false)
    (hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false)
    (hInGe1 : nd.inputs.size >= 1)
    (hNotQuantOnnx : (nd.inputs.size >= 2 && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome) = false)
    (hOnnxX : onnxValEnvLookup envOnnx nd.inputs[0]! = some tvX)
    (hTvXSh : tvX.shape = [1, cin, win])
    (hWSpec : onnxFp16InitLookup inits nd.inputs[1]! = some wSpec)
    (hOnnxW : onnxValEnvLookup envOnnx nd.inputs[1]! = some tvW)
    (hTvWSh : tvW.shape = [cout, cinW, k])
    (hBiasRel : Conv1DBiasRel inits nextVid envOnnx envCore nd bInfo? tvB?)
    (hBShEq : tvB?.map TensorVal.shape = bInfo?.map Prod.snd)
    (hAttrs : parseOnnxConv1DAttrs nd.attributes.toList = .ok attrs)
    (hFast : resolveOnnxConv1D attrs [1, cin, win] [cout, cinW, k] (bInfo?.map Prod.snd) = .error fastErr)
    (hExtCond : ((9 <= k && k <= 16) || attrs.stride?.getD 1 >= 3) = true)
    (hRc : resolveOnnxConv1DExtended attrs [1, cin, win] [cout, cinW, k] (bInfo?.map Prod.snd) = .ok rc)
    (hCout : 0 < cout) (hHoutPos : 0 < rc.hout)
    (hOutShEq : rc.outShape = [1, cout, rc.hout])
    (hOutD3 : logicalToDims? [1, cout, rc.hout] = some { c := cout, h := 1, w := rc.hout })
    (hRshX4 : evalReshape #[1, cin, 1, win] tvX = some x4)
    (hTrX : evalTranspose #[0, 1, 3, 2] x4 = some xT)
    (hRshW4 : evalReshape #[cout, cinW, rc.k, 1] tvW = some w4)
    (hConvBranch :
      (rc.stride == 1 || rc.stride == 2) = true ∧
        evalCoreConvVal rc.k 1 rc.stride 1 #[rc.pl, 0, rc.pr, 0] rc.groups .none xT w4 tvB?
          { shape := #[1, cout, rc.hout, 1], dtype := .fp16 } = some [yT] ∨
      (rc.stride == 1 || rc.stride == 2) = false ∧
        ∃ yFull,
          evalCoreConvVal rc.k 1 1 1 #[rc.pl, 0, rc.pr, 0] rc.groups .none xT w4 tvB?
            { shape := #[1, cout, rc.hfull, 1], dtype := .fp16 } = some [yFull] ∧
          evalSlice #[0, 0, 0, 0] #[1, cout, (rc.hout - 1) * rc.stride + 1, 1] #[1, 1, rc.stride, 1] yFull =
            some yT)
    (hYTLt : yTVid < nvAfterConv) (hYTSh : yT.shape = [1, cout, rc.hout, 1])
    (hYTNN : ∀ idx, isF16NaN (yT.data idx) = false)
    (hEnvPreTr : envPreTr yTVid = some (liftFp16Tensor yT))
    (stPreTr : CoreMacroState nextVid mp envOnnx envCore nvAfterConv envPreTr preTrNodes)
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hPost :
      let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
      let p := emitChunkedTransposeHW s!"{baseName}_yt" yTVid cout rc.hout 1 nvAfterConv
      (nv1, mp1, coreNds) =
        (p.1 + 1, (nd.outputs[0]!, p.1, rc.outShape, false) :: mp,
          preTrNodes ++ p.2.2 ++
            [{ name := baseName, op := .reshape #[1, cout, rc.hout],
               inputs := #[p.2.1], outputs := #[(p.1, { shape := #[1, cout, rc.hout], dtype := .fp16 })] }])) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
      deqEnv envOnnx envCore := by
  let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
  generalize hEmitTr : emitChunkedTransposeHW s!"{baseName}_yt" yTVid cout rc.hout 1 nvAfterConv = pTr at hPost
  rcases pTr with ⟨nvAfterTr, y4Vid, trNodes⟩
  dsimp only at hPost
  injection hPost with hNv1 hPost'; injection hPost' with hMp1 hNds
  subst hNv1; subst hMp1; subst hNds
  dsimp only [baseName] at hEmitTr
  obtain ⟨y4, hTrY, hY4Sh, hY4Data⟩ := evalTranspose_0132_hw1 hCout hHoutPos yT hYTSh
  have hY4NN : ∀ idx, isF16NaN (y4.data idx) = false := fun idx => by
    have hProdEq : shapeProd yT.shape = shapeProd y4.shape := by
      rw [hYTSh, hY4Sh]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
    have hiT : idx.val < shapeProd yT.shape := Nat.lt_of_lt_of_eq idx.isLt hProdEq.symm
    rw [← hY4Data idx.val hiT idx.isLt]; exact hYTNN ⟨idx.val, hiT⟩
  obtain ⟨envTrMid, hNvTrEq, hLeTr, hNoLutTr, hEvalTrNds, hFrLoTr, hFrHiTr⟩ :=
    emitChunkedTransposeHW_sim hEmitTr hCout hHoutPos (by decide) hYTLt hEnvPreTr hYTSh hTrY
  let envAfterTr := Env.set envTrMid y4Vid (liftFp16Tensor y4)
  have hStTr : CoreMacroState nextVid mp envOnnx envCore nvAfterTr envAfterTr (preTrNodes ++ trNodes) :=
    stPreTr.appendNoLut (by omega) hNoLutTr hEvalTrNds
      (fun v hv => by dsimp only [envAfterTr]; rw [env_set_ne]; exact hFrLoTr v hv; omega)
      (fun v hv => by dsimp only [envAfterTr]; rw [env_set_ne]; exact hFrHiTr v (by omega); omega)
  obtain ⟨yOnnx, _, hRshY, hYSh, hYNNImp⟩ := evalReshape_1D_unlift cout rc.hout hCout hHoutPos y4 hY4Sh
  have hYNN : ∀ idx, isF16NaN (yOnnx.data idx) = false := hYNNImp hY4NN
  have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
    liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYSh]; rfl)
  have hNdOut : evalNode onnxCoreQuantSem envAfterTr {
      name := baseName, op := .reshape #[1, cout, rc.hout],
      inputs := #[y4Vid], outputs := #[(nvAfterTr, { shape := #[1, cout, rc.hout], dtype := .fp16 })]
    } = some (Env.set envAfterTr nvAfterTr (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
    rw [hLiftY]
    exact evalReshape_node_sim (env_set_same envTrMid y4Vid _) hRshY (by simpa using hYSh)
  have hRcO : resolveOnnxConv1DExtended attrs tvX.shape tvW.shape (tvB?.map (·.shape)) = .ok rc := by
    rw [hTvXSh, hTvWSh, hBShEq]; exact hRc
  have hEvalExt := evalOnnxConv1DExtended_ok (outName := nd.outputs[0]!) (envOnnx := envOnnx)
    hRcO hRshX4 hTrX hRshW4 hConvBranch hTrY hRshY
  have hEvalConv1DNd := evalOnnxConv1D_ok hArity hOutNe hNotDupOnnx hOnnxX hWSpec hOnnxW
    hBiasRel hAttrs hTvXSh hTvWSh (Or.inr ⟨fastErr, hBShEq.symm ▸ hFast, hExtCond, hEvalExt⟩)
  have hEvalNd := evalOnnxNode_conv1D_ok (opset := opset) hDomOk hDisjI64 hDisjQ hDisjDeq hOp hInGe1
    hOnnxX hTvXSh hNotQuantOnnx hEvalConv1DNd
  rw [hEmitTr]
  simpa [baseName, List.append_assoc] using hStTr.finishSingleNoLut hRel (hYSh.trans hOutShEq.symm)
    (by rw [hOutShEq, onnxShapeToDims?_of_logicalToDims? hOutD3]; rfl)
    hNotDupOnnx hEvalNd _ (fun _ h => by cases h) hNdOut (fun _ => hYNN)

private theorem lowerConv1D_ext_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {int64Inits : OnnxInt64InitMap} {quantInits : OnnxQuantInitMap}
    {nd : OnnxNode} {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {deqEnv : OnnxDeqWeightMap} {envCore : Env CoreQuantScalar}
    {xVid : ValueId} {cin win cout cinW k : Nat} {wSpec : OnnxInitSpec}
    {bInfo? : Option (ValueId × List Nat)} {attrs : OnnxConv1DAttrs} {fastErr : String}
    {tvX tvW : TensorVal UInt16} {tvB? : Option (TensorVal UInt16)}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjDeq : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Conv")
    (hArity : ((nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1) = false)
    (hOutNe : nd.outputs[0]!.isEmpty = false)
    (hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false)
    (hInGe1 : nd.inputs.size >= 1)
    (hNotQuantOnnx : (nd.inputs.size >= 2 && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome) = false)
    (hOnnxX : onnxValEnvLookup envOnnx nd.inputs[0]! = some tvX)
    (hCoreX : envCore xVid = some (liftFp16Tensor tvX))
    (hTvXSh : tvX.shape = [1, cin, win])
    (hWSpec : onnxFp16InitLookup inits nd.inputs[1]! = some wSpec)
    (hWSh3 : wSpec.shape = [cout, cinW, k])
    (hOnnxW : onnxValEnvLookup envOnnx nd.inputs[1]! = some tvW)
    (hTvWDef : tvW = { shape := wSpec.shape, data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000 })
    (hBiasRel : Conv1DBiasRel inits nextVid envOnnx envCore nd bInfo? tvB?)
    (hBShEq : tvB?.map TensorVal.shape = bInfo?.map Prod.snd)
    (hAttrs : parseOnnxConv1DAttrs nd.attributes.toList = .ok attrs)
    (hFast : resolveOnnxConv1D attrs [1, cin, win] [cout, cinW, k] (bInfo?.map Prod.snd) = .error fastErr)
    (hExtCond : ((9 <= k && k <= 16) || attrs.stride?.getD 1 >= 3) = true)
    (hStep : lowerConv1DExtended attrs cin win cout cinW wSpec bInfo? nextVid mp
      (if nd.name.isEmpty then nd.outputs[0]! else nd.name) nd.outputs[0]! xVid = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
      deqEnv envOnnx envCore := by
  let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
  revert hStep; unfold lowerConv1DExtended; rw [hWSh3]
  refine except_bind_cps fun rc hRc => ?_
  intro hStep
  obtain ⟨hCin, hWin, hCout, hCinW, hKPos, _, hSPos, hRcK, hOutShEq, hHoutPos,
    hHfullProps, hInDT, hOutDT, hOutD3, ⟨pt', pl', isDw, hGeom, hCinWEq⟩, hBiasShOk⟩ :=
    resolveOnnxConv1DExtended_props hRc
  have hTvWSh : tvW.shape = [cout, cinW, k] := by rw [hTvWDef]; exact hWSh3
  let x4 := liftOnnxTensorVal1DTo4D cin win tvX hTvXSh
  have hRshX4 := evalReshape_1D_lift cin win hCin hWin tvX hTvXSh
  obtain ⟨xT, hTrX, hXTSh, _⟩ := evalTranspose_0132_h1w hCin hWin x4 rfl
  obtain ⟨hRshW4, hConstW4⟩ := evalCoreConstVal_weight1D_H hWSh3 ⟨hCout, hCinW, hKPos⟩
  let w4 : TensorVal UInt16 := {
    shape := [cout, cinW, k, 1]
    data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000
  }
  have hWB : coreConvWBShapeOk w4 tvB? cin cout k 1 isDw = true := by
    unfold coreConvWBShapeOk
    have hW4Sh : w4.shape = [cout, if isDw then 1 else cin, k, 1] := by simp [w4, hCinWEq]
    simp only [hW4Sh, beq_self_eq_true, Bool.true_and]
    rcases hBiasRel with ⟨_, _, rfl⟩ | ⟨_, _, _, bSh, tvB, _, _, hBInf, rfl, _, _, _, hShB⟩
    · rfl
    · simp [hShB, hBiasShOk bSh (by simp [hBInf])]
  let convSy := if rc.stride == 1 || rc.stride == 2 then rc.stride else 1
  let convH := if rc.stride == 1 || rc.stride == 2 then rc.hout else rc.hfull
  have hSyHEq : convSy = (if rc.stride ≥ 3 then 1 else rc.stride) ∧
      convH = (if rc.stride ≥ 3 then rc.hfull else rc.hout) := by
    dsimp only [convSy, convH]
    by_cases h12 : (rc.stride == 1 || rc.stride == 2) = true
    · simp only [Bool.or_eq_true, beq_iff_eq] at h12
      have hGe3 : ¬ (rc.stride ≥ 3) := by omega
      simp [h12, hGe3]
    · have h12F : (rc.stride == 1 || rc.stride == 2) = false := Bool.eq_false_iff.mpr h12
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h12F
      have hGe3 : rc.stride ≥ 3 := by omega
      simp [h12F, hGe3]
  obtain ⟨hSyEq, hHEq⟩ := hSyHEq
  have hPairT : convShapePairOk xT.shape [1, cout, convH, 1] k 1 convSy 1 #[rc.pl, 0, rc.pr, 0] rc.groups = true := by
    rw [hXTSh]; rfl
  obtain ⟨_, yConv, hEvalConvT, hYConvSh, hYConvNN⟩ :=
    evalCoreConvVal_of_geom xT w4 tvB? [1, cout, convH, 1]
      { c := cin, h := win, w := 1 } { c := cout, h := convH, w := 1 }
      k 1 convSy 1 #[rc.pl, 0, rc.pr, 0] rc.groups pt' pl' isDw
      (hXTSh.symm ▸ hInDT) (hHEq.symm ▸ hOutDT) hPairT (hHEq.symm ▸ hSyEq.symm ▸ hGeom) hWB
  have st0 := CoreMacroState.init hRel
  have hNd1 := evalReshape_node_sim (nodeName := s!"{baseName}_x4d") (outVid := nextVid) hCoreX hRshX4 rfl
  let env1 := Env.set envCore nextVid (liftFp16Tensor x4)
  have st1 := st0.stepNoLut _ _ (fun _ h => by cases h) hNd1
  have hNd2 := evalTranspose_node_sim (nodeName := s!"{baseName}_xt") (outVid := nextVid + 1)
    (env_set_same envCore nextVid _) hTrX (by simpa using hXTSh)
  let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor xT)
  have st2 := st1.stepNoLut _ _ (fun _ h => by cases h) hNd2
  have hConstW4' : coreFp16EvalCompute (.const (.fp16 wSpec.fp16Bytes)) []
      [{ shape := #[cout, cinW, rc.k, 1], dtype := .fp16 }] = some [w4] := by
    rw [hRcK]; exact hConstW4
  have hNd3 := evalConst_node_sim (env := env2) (nodeName := s!"{baseName}_w4d") (outVid := nextVid + 2)
    hConstW4' (by simp [w4, hRcK])
  let env3 := Env.set env2 (nextVid + 2) (liftFp16Tensor w4)
  have st3 := st2.stepNoLut _ _ (fun _ h => by cases h) hNd3
  have hEnv3XT : env3 (nextVid + 1) = some (liftFp16Tensor xT) := by
    dsimp only [env3, env2]; rw [env_set_ne, env_set_same]; omega
  have hEnv3B : (bInfo? = none ∧ tvB? = none) ∨
      ∃ bVid bSh tvB, bInfo? = some (bVid, bSh) ∧ tvB? = some tvB ∧ env3 bVid = some (liftFp16Tensor tvB) := by
    rcases hBiasRel with ⟨_, h1, h2⟩ | ⟨_, _, bVid, bSh, tvB, _, _, h1, h2, _, hBLt, hCoreB, _⟩
    · exact Or.inl ⟨h1, h2⟩
    · refine Or.inr ⟨bVid, bSh, tvB, h1, h2, ?_⟩
      dsimp only [env3, env2, env1]
      rw [env_set_ne, env_set_ne, env_set_ne]; exact hCoreB
      · exact Nat.ne_of_lt hBLt
      · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hBLt (Nat.le_add_right _ 1))
      · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hBLt (Nat.le_add_right _ 2))
  have hNd4 := evalConv_node_sim (nodeName := s!"{baseName}_conv") (outVid := nextVid + 3)
    hEnv3XT (env_set_same env2 (nextVid + 2) _) hEnv3B (hRcK.symm ▸ hEvalConvT) (by simpa using hYConvSh)
  let env4 := Env.set env3 (nextVid + 3) (liftFp16Tensor yConv)
  have st4 := st3.stepNoLut _ _ (fun _ h => by cases h) hNd4
  have hRshW4' : evalReshape #[cout, cinW, rc.k, 1] tvW = some w4 := by
    rw [hRcK, hTvWDef]; exact hRshW4
  by_cases h12 : (rc.stride == 1 || rc.stride == 2) = true
  · have hSy12 : convSy = rc.stride := by simp [convSy, h12]
    have hH12 : convH = rc.hout := by simp [convH, h12]
    dsimp only at hStep; rw [ite_eq_left h12] at hStep; cases hStep
    exact lowerConv1D_ext_post_sim (nvAfterConv := nextVid + 4) (yTVid := nextVid + 3)
      hDomOk hDisjI64 hDisjQ hDisjDeq hOp hArity hOutNe hNotDupOnnx
      hInGe1 hNotQuantOnnx hOnnxX hTvXSh hWSpec hOnnxW hTvWSh hBiasRel hBShEq hAttrs hFast hExtCond
      hRc hCout hHoutPos hOutShEq hOutD3 hRshX4 hTrX hRshW4'
      (Or.inl ⟨h12, by simpa [hRcK, hSy12, hH12] using hEvalConvT⟩)
      (Nat.lt_succ_self _) (hH12 ▸ hYConvSh) hYConvNN (env_set_same env3 (nextVid + 3) _)
      (by simpa [convInputs, convSy, convH, List.append_assoc, h12] using st4) hRel (by cases bInfo? <;> simp [baseName, h12])
  · have h12F : (rc.stride == 1 || rc.stride == 2) = false := Bool.eq_false_iff.mpr h12
    have hGe3 : rc.stride ≥ 3 := by simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h12F; omega
    obtain ⟨hHfullPos, hSliceLe⟩ := hHfullProps hGe3
    have hSy1 : convSy = 1 := by simp [convSy, h12F]
    have hHF : convH = rc.hfull := by simp [convH, h12F]
    have hYConvShF : yConv.shape = [1, cout, rc.hfull, 1] := hHF ▸ hYConvSh
    obtain ⟨hValSl, hSlSh⟩ := validSliceParams_conv1d_ext hCout hHoutPos hSPos hSliceLe
    have hPosYConv : yConv.shape.all (· > 0) = true := by rw [hYConvShF]; simp [hCout, hHfullPos]
    obtain ⟨yT, hEvalSl, hYTSh, hYTNNImp⟩ := evalSlice_exists_of_valid hPosYConv (hYConvShF.symm ▸ hValSl)
    have hYTSh' : yT.shape = [1, cout, rc.hout, 1] := by rw [hYTSh, hYConvShF, hSlSh]
    have hNdSl := evalSlice_node_sim (nodeName := s!"{baseName}_sl") (outVid := nextVid + 4)
      (env_set_same env3 (nextVid + 3) _) hEvalSl (by simpa using hYTSh')
    have st5 := st4.stepNoLut _ _ (fun _ h => by cases h) hNdSl
    dsimp only at hStep; rw [ite_eq_right h12] at hStep; cases hStep
    exact lowerConv1D_ext_post_sim (nvAfterConv := nextVid + 5) (yTVid := nextVid + 4)
      hDomOk hDisjI64 hDisjQ hDisjDeq hOp hArity hOutNe hNotDupOnnx
      hInGe1 hNotQuantOnnx hOnnxX hTvXSh hWSpec hOnnxW hTvWSh hBiasRel hBShEq hAttrs hFast hExtCond
      hRc hCout hHoutPos hOutShEq hOutD3 hRshX4 hTrX hRshW4'
      (Or.inr ⟨h12F, yConv, by simpa [hRcK, hSy1, hHF] using hEvalConvT, hEvalSl⟩)
      (Nat.lt_succ_self _) hYTSh' (hYTNNImp hYConvNN) (env_set_same env4 (nextVid + 4) _)
      (by simpa [convInputs, convSy, convH, List.append_assoc, h12F] using st5) hRel (by cases bInfo? <;> simp [baseName, h12F])

-- ============================================================================
-- 4. Public Entry Point: `lowerConv1D_sim`
-- ============================================================================

private theorem conv1d_shape_match_cps {β : Type} {xSh wSh : List Nat}
    {f : Nat → Nat → Nat → Nat → Nat → Except String β} {e : String} {r : β} {P : Prop}
    (hk : ∀ cin win cout cinW k, xSh = [1, cin, win] → wSh = [cout, cinW, k] →
      f cin win cout cinW k = .ok r → P) :
    (match xSh, wSh with
      | [1, cin, win], [cout, cinW, k] => f cin win cout cinW k
      | _, _ => throw e) = .ok r → P := by
  rcases xSh with _ | ⟨b0, _ | ⟨cin, _ | ⟨win, _ | _⟩⟩⟩
  · exact fun h => nomatch h
  · intro h; simp at h
  · intro h; simp at h
  · cases b0 with
    | zero => exact fun h => nomatch h
    | succ b0' =>
      cases b0' with
      | succ _ => exact fun h => nomatch h
      | zero =>
        rcases wSh with _ | ⟨cout, _ | ⟨cinW, _ | ⟨k, _ | _⟩⟩⟩
        · exact fun h => nomatch h
        · intro h; cases h
        · intro h; cases h
        · exact hk cin win cout cinW k rfl rfl
        · intro h; cases h
  · intro h; simp at h

theorem lowerConv1D_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {int64Inits : OnnxInt64InitMap} {quantInits : OnnxQuantInitMap}
    {nd : OnnxNode} {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {deqEnv : OnnxDeqWeightMap} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeqLower deqMp nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Conv")
    (hNotQuantW : (nd.inputs.size >= 2 && (lookupDeqLowerMap deqMp nd.inputs[1]!).isSome) = false)
    (hStep : lowerConv1D inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hDeqRel : DeqEnvRel nextVid deqMp deqEnv envCore)
    (hInit : InitEnvMatch inits envOnnx) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
      deqEnv envOnnx envCore := by
  revert hStep; unfold lowerConv1D
  refine except_ite_throw_jp fun hArity => have_elim (except_bind_cps fun _ hFresh =>
    except_bind_cps fun pX hXAct => ?_)
  rcases pX with ⟨xVid, xShape⟩; dsimp -zetaHave only
  refine have_elim ?_
  generalize hWSpec : onnxFp16InitLookup inits nd.inputs[1]! = wSp?
  cases wSp? with
  | none => exact fun h => nomatch h
  | some wSpec =>
    dsimp -zetaHave only
    extract_lets -underBinder +onlyGivenNames jpB
    have hBiasCont : ∀ bInfo? tvB?,
        Conv1DBiasRel inits nextVid envOnnx envCore nd bInfo? tvB? →
        jpB bInfo? = .ok (nv1, mp1, coreNds) →
        LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
          deqEnv envOnnx envCore := by
      intro bInfo? tvB? hBiasRel hJp
      dsimp -zetaHave only [jpB] at hJp
      revert hJp
      refine except_bind_cps fun attrs hAttrs =>
        conv1d_shape_match_cps fun cin win cout cinW k hXSh3 hWShEq => ?_
      refine have_elim ?_
      obtain ⟨hOutNe, hNotDupMp⟩ := checkOutFresh_ok hFresh
      obtain ⟨_, tvX, hOnnxX, hCoreX, hShX, _⟩ :=
        hRel.2.1 nd.inputs[0]! xVid xShape false (lookupActivation_ok hXAct)
      simp only [Bool.false_eq_true, ↓reduceIte] at hCoreX
      have hTvXSh : tvX.shape = [1, cin, win] := hShX.trans hXSh3
      rw [liftOnnxToCoreTensorVal_eq_self tvX (by rw [hTvXSh]; rfl)] at hCoreX
      let tvW : TensorVal UInt16 := {
        shape := wSpec.shape
        data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000
      }
      have hOnnxW : onnxValEnvLookup envOnnx nd.inputs[1]! = some tvW :=
        hInit nd.inputs[1]! wSpec ((onnxFp16InitLookup_eq_lookupOnnxInitSpec inits nd.inputs[1]!).symm.trans hWSpec)
      have hBShEq : tvB?.map TensorVal.shape = bInfo?.map Prod.snd := by
        rcases hBiasRel with ⟨_, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl, _, _, _, hShB⟩
        · rfl
        · simp [hShB]
      have hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false := by
        rw [← hRel.1]; exact hNotDupMp
      have hDisjDeq := checkOutputsDisjointFromDeq_of_lower hDeqRel hDisjD
      have hInGe1 : nd.inputs.size >= 1 := by
        simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hArity
        rcases hArity.1 with h2 | h3 <;> omega
      have hNotQuantOnnx : (nd.inputs.size >= 2 && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome) = false := by
        rw [← hDeqRel.1]; exact hNotQuantW
      rw [hXSh3, hWShEq]
      generalize hFast : resolveOnnxConv1D attrs [1, cin, win] [cout, cinW, k] (bInfo?.map Prod.snd) = fastRes
      cases fastRes with
      | ok rc =>
        dsimp -zetaHave only
        intro hPure; cases hPure
        exact lowerConv1D_fast_sim hDomOk hDisjI64 hDisjQ hDisjDeq hOp hArity
          hOutNe hNotDupOnnx hInGe1 hNotQuantOnnx hOnnxX hCoreX hTvXSh hWSpec hWShEq hOnnxW rfl
          hBiasRel hBShEq hAttrs hFast hRel
      | error fastErr =>
        dsimp -zetaHave only
        refine have_elim ?_
        by_cases hExtCond : ((9 <= k && k <= 16) || attrs.stride?.getD 1 >= 3) = true
        · rw [ite_eq_left hExtCond]; intro hExt
          exact lowerConv1D_ext_sim hDomOk hDisjI64 hDisjQ hDisjDeq hOp hArity hOutNe hNotDupOnnx
            hInGe1 hNotQuantOnnx hOnnxX hCoreX hTvXSh hWSpec hWShEq hOnnxW rfl
            hBiasRel hBShEq hAttrs hFast hExtCond hExt hRel
        · rw [ite_eq_right hExtCond]; intro h; cases h
    clear_value jpB
    generalize hOpt : optionalInputName nd = optB
    cases optB with
    | none => exact hBiasCont none none (Or.inl ⟨hOpt, rfl, rfl⟩)
    | some bn =>
      dsimp -zetaHave only
      refine except_ite_throw_jp fun hBInitSome => except_bind_cps fun pB hBC => ?_
      rcases pB with ⟨bVid, bSh⟩
      obtain ⟨bSpec, hBSp⟩ : ∃ s, onnxFp16InitLookup inits bn = some s := by
        cases h : onnxFp16InitLookup inits bn with
        | none => rw [h] at hBInitSome; cases hBInitSome
        | some s => exact ⟨s, rfl⟩
      obtain ⟨hBLt, tvB, hOnnxB, hCoreB, hShB, _⟩ :=
        hRel.2.1 bn bVid bSh true (lookupConstTensor_ok hBC)
      simp only [↓reduceIte] at hCoreB
      exact hBiasCont (some (bVid, bSh)) (some tvB)
        (Or.inr ⟨bn, bSpec, bVid, bSh, tvB, hOpt, hBSp, rfl, rfl, hOnnxB, hBLt, hCoreB, hShB⟩)

end Vane.Proofs.E2E
