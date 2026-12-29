module

import Vane.Proofs.ProofHelpers
import Vane.Proofs.CoreToHwx.Common.Fp16Lift
public import Vane.Proofs.CoreToHwx.MatmulView.Basic
import Vane.Proofs.CoreToHwx.MatmulView.Matmul

public section

/-!
# CoreIR Evaluation Invariant vs `MultiCoreDagDesc` (`Vane.Proofs.CoreToHwx.Common.DagInvariants`)

CoreIR evaluation invariant vs `MultiCoreDagDesc`, concat/indexing helpers, and value-ID monotonicity lemmas. Split from `Vane.Proofs.CoreToHwx.Common`.
-/

namespace Vane.Proofs

open Vane.Float16
open Vane.Pe
open Vane.Lut
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidateCoreToAne
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 3. CoreIR Evaluation Invariant vs `MultiCoreDagDesc`
-- ============================================================================

@[expose] def CoreEnvTyped (sEnv : CoreShapeEnv) (cEnv : Env UInt16) : Prop :=
  ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
    ∃ t, cEnv v = some t ∧ t.shape = logSh ∧ logicalToDims? t.shape = some d

@[expose] def CoreConstEnvTyped (constEnv : CoreConstEnv) (cEnv : Env UInt16) : Prop :=
  ∀ v sh ws, lookupCoreConst constEnv v = some (sh, ws) →
    ws.size = shapeProd sh ∧
    ∃ t, cEnv v = some t ∧ t.shape = sh ∧
      ∀ (idx : Fin (shapeProd t.shape)), t.data idx = ws.getD idx.val 0x0000

@[expose] def CoreConcatInputs (cEnv : Env UInt16) :
    List ValueId → List TensorDims → List ((d : TensorDims) × Tensor UInt16 d) → Prop
  | [], [], [] => True
  | v :: vs, d :: ds, ⟨d', t⟩ :: ts =>
    d' = d ∧
    (∃ (tVal : TensorVal UInt16) (hsh : logicalToDims? tVal.shape = some d'),
      cEnv v = some tVal ∧ ∀ ch r col, t ch r col = tensorValToTensorLogical d' tVal hsh ch r col) ∧
    CoreConcatInputs cEnv vs ds ts
  | _, _, _ => False

@[expose] def CoreNodeSatisfied (cEnvFinal : Env UInt16) : DagAneNode → Prop
  | .unary cIn cOut dims dagOp =>
    ∃ (txVal tyVal : TensorVal UInt16)
      (hx : logicalToDims? txVal.shape = some dims)
      (hy : logicalToDims? tyVal.shape = some dims),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin dims.c) (r : Fin dims.h) (col : Fin dims.w),
        tensorValToTensorLogical dims tyVal hy ch r col =
          evalDagUnaryOp dagOp (tensorValToTensorLogical dims txVal hx ch r col)
  | .binary cX cZ cOut xDims zDims outDims peBin rev =>
    rev = false ∧
    ∃ (txVal tzVal tyVal : TensorVal UInt16)
      (hx : logicalToDims? txVal.shape = some xDims)
      (hz : logicalToDims? tzVal.shape = some zDims)
      (hy : logicalToDims? tyVal.shape = some outDims)
      (hbx : BcastValid xDims outDims)
      (hbz : BcastValid zDims outDims),
      cEnvFinal cX = some txVal ∧
      cEnvFinal cZ = some tzVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        tensorValToTensorLogical outDims tyVal hy ch r col =
          peF16Binary (peBinOpToMachine peBin)
            ((tensorValToTensorLogical xDims txVal hx).bget hbx ch r col)
            ((tensorValToTensorLogical zDims tzVal hz).bget hbz ch r col)
  | .neConv cIn cOut inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
    ∃ (effBias? : Option (Array UInt16)),
      effectiveConvBias? (outDims.c * (hx * vy)) bias? act = some effBias? ∧
      ∃ (txVal tyVal : TensorVal UInt16)
        (hxSh : logicalToDims? txVal.shape = some inDims)
        (hySh : logicalToDims? tyVal.shape = some outDims),
        cEnvFinal cIn = some txVal ∧
        cEnvFinal cOut = some tyVal ∧
        ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
          let cinW := if isDw then 1 else inDims.c
          let taps := kh * kw
          let tx := tensorValToTensorLogical inDims txVal hxSh
          let readIn (c y x : Nat) : UInt16 :=
            if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
              tx ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
            else 0x0000
          let weightAt (lane ci tp : Nat) : UInt16 :=
            weights.getD ((lane * cinW + ci) * taps + tp) 0x0000
          let biasAt (lane : Nat) : UInt16 :=
            match effBias? with
            | none => 0x0000
            | some b => b.getD lane 0x0000
          let qy := r.val / vy
          let py := r.val % vy
          let qx := col.val / hx
          let px := col.val % hx
          let lane := (ch.val * vy + py) * hx + px
          tensorValToTensorLogical outDims tyVal hySh ch r col =
            act.eval (evalNeConvPixel inDims.h inDims.w cinW kh kw sy sx pt pl isDw
              readIn (fun _ ci tp => weightAt lane ci tp) (fun _ => biasAt lane)
              ch.val qy qx edgePad)
  | .neConvQuant cIn cOut inDims outDims kh kw pt pl qWeights bias? act =>
    ∃ (txVal tyVal : TensorVal UInt16)
      (hx : logicalToDims? txVal.shape = some inDims)
      (hy : logicalToDims? tyVal.shape = some outDims),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      evalNeConvQuantTensor inDims outDims kh kw pt pl qWeights bias? act
        (tensorValToTensorLogical inDims txVal hx) =
        some (tensorValToTensorLogical outDims tyVal hy)
  | .pePool cIn cOut inDims outDims kh kw sy sx pt pl kind =>
    ∃ (txVal tyVal : TensorVal UInt16)
      (hx : logicalToDims? txVal.shape = some inDims)
      (hy : logicalToDims? tyVal.shape = some outDims),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        let tx := tensorValToTensorLogical inDims txVal hx
        let readIn (c y x : Nat) : UInt16 :=
          if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
            tx ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
          else 0x0000
        tensorValToTensorLogical outDims tyVal hy ch r col =
          evalPePoolPixel inDims.h inDims.w kh kw sy sx pt pl kind readIn ch.val r.val col.val
  | .nePool cIn cOut inDims outDims kh kw sy sx pt pl kind =>
    ∃ (txVal tyVal : TensorVal UInt16)
      (hx : logicalToDims? txVal.shape = some inDims)
      (hy : logicalToDims? tyVal.shape = some outDims),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        let tx := tensorValToTensorLogical inDims txVal hx
        let readIn (c y x : Nat) : UInt16 :=
          if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
            tx ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
          else 0x0000
        tensorValToTensorLogical outDims tyVal hy ch r col =
          evalNePoolPixel inDims.h inDims.w kh kw sy sx pt pl kind readIn ch.val r.val col.val
  | .cSlice cIn cOut inDims outDims cStart =>
    ∃ (hH : outDims.h = inDims.h) (hW : outDims.w = inDims.w) (hCB : cStart + outDims.c ≤ inDims.c)
      (txVal tyVal : TensorVal UInt16)
      (hx : logicalToDims? txVal.shape = some inDims)
      (hy : logicalToDims? tyVal.shape = some outDims),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        tensorValToTensorLogical outDims tyVal hy ch r col =
          tensorValToTensorLogical inDims txVal hx
            ⟨cStart + ch.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left ch.isLt cStart) hCB⟩
            ⟨r.val, hH ▸ r.isLt⟩ ⟨col.val, hW ▸ col.isLt⟩
  | .cConcat cInIds cOut cInDims outDims =>
    ∃ (tyVal : TensorVal UInt16)
      (hy : logicalToDims? tyVal.shape = some outDims)
      (ts : List ((d : TensorDims) × Tensor UInt16 d)),
      cEnvFinal cOut = some tyVal ∧
      CoreConcatInputs cEnvFinal cInIds cInDims ts ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        tensorValToTensorLogical outDims tyVal hy ch r col =
          evalConcatPixel outDims.h outDims.w ts ch.val r col
  | .peReduce cIn cOut inDims outDims rc rh kind =>
    ∃ (txVal tyVal : TensorVal UInt16)
      (hx : logicalToDims? txVal.shape = some inDims)
      (hy : logicalToDims? tyVal.shape = some outDims),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        tensorValToTensorLogical outDims tyVal hy ch r col =
          peReduceEvalTensor inDims outDims rc rh kind (tensorValToTensorLogical inDims txVal hx) ch r col
  | .neChannelReduce cIn cOut inDims outDims kind =>
    ∃ (txVal tyVal : TensorVal UInt16)
      (hx : logicalToDims? txVal.shape = some inDims)
      (hy : logicalToDims? tyVal.shape = some outDims),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        let tx := tensorValToTensorLogical inDims txVal hx
        let readIn (c y x : Nat) : UInt16 :=
          if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
            tx ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
          else 0x0000
        tensorValToTensorLogical outDims tyVal hy ch r col =
          evalNeChannelReducePixel inDims.c kind readIn r.val col.val
  | .reshape cIn cOut inDims outDims applyNorm =>
    ReshapeSatisfied cEnvFinal cIn cOut inDims outDims applyNorm
  | .transpose cIn cOut inDims outDims perm =>
    TransposeSatisfied cEnvFinal cIn cOut inDims outDims perm
  | .matmulTr cIn cOut heads rows cols =>
    MatmulTrSatisfied cEnvFinal cIn cOut heads rows cols
  | .neMatmul cA cB cOut heads m k n m0 totalM scaleBits =>
    NeMatmulSatisfied cEnvFinal cA cB cOut heads m k n m0 totalM scaleBits
  | .matmulJoin cIns cOut heads totalM n sliceMs =>
    MatmulJoinSatisfied cEnvFinal cIns cOut heads totalM n sliceMs
  | .constAnchor cIn cOut inDims =>
    ∃ (hc : 0 < inDims.c) (hh : 0 < inDims.h) (hw : 0 < inDims.w)
      (txVal tyVal : TensorVal UInt16)
      (hx : logicalToDims? txVal.shape = some inDims)
      (hy : logicalToDims? tyVal.shape = some { c := 1, h := 1, w := 1 }),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin 1) (r : Fin 1) (col : Fin 1),
        tensorValToTensorLogical { c := 1, h := 1, w := 1 } tyVal hy ch r col =
          neNorm (tensorValToTensorLogical inDims txVal hx ⟨0, hc⟩ ⟨0, hh⟩ ⟨0, hw⟩)
  | .slice4D cIn cOut inDims outDims c0 h0 w0 cStep hStep =>
    ∃ (hCB : c0 + (outDims.c - 1) * cStep < inDims.c)
      (hHB : h0 + (outDims.h - 1) * hStep < inDims.h)
      (hWB : w0 + outDims.w ≤ inDims.w)
      (txVal tyVal : TensorVal UInt16)
      (hx : logicalToDims? txVal.shape = some inDims)
      (hy : logicalToDims? tyVal.shape = some outDims),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        have hch : c0 + ch.val * cStep < inDims.c :=
          Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right cStep (Nat.le_sub_one_of_lt ch.isLt)) c0) hCB
        have hr : h0 + r.val * hStep < inDims.h :=
          Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right hStep (Nat.le_sub_one_of_lt r.isLt)) h0) hHB
        tensorValToTensorLogical outDims tyVal hy ch r col =
          tensorValToTensorLogical inDims txVal hx ⟨c0 + ch.val * cStep, hch⟩
            ⟨h0 + r.val * hStep, hr⟩
            ⟨w0 + col.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left col.isLt w0) hWB⟩
  | .hwConcat cInIds cOut cInDims outDims axis =>
    ∃ (tyVal : TensorVal UInt16)
      (hy : logicalToDims? tyVal.shape = some outDims)
      (ts : List ((d : TensorDims) × Tensor UInt16 d)),
      cEnvFinal cOut = some tyVal ∧
      CoreConcatInputs cEnvFinal cInIds cInDims ts ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        tensorValToTensorLogical outDims tyVal hy ch r col =
          evalHwConcatPixel axis outDims ts ch r col (if axis == 2 then r.val else col.val)

theorem flatIndex_4d (d : TensorDims) (ch r col : Nat) :
    flatIndex [1, d.c, d.h, d.w] [0, ch, r, col] = flatIdx4D d ch r col := by
  simp only [flatIndex, shapeProd, flatIdx4D, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  rw [Nat.add_assoc]

theorem unflatten_flatIdx4D (d : TensorDims) (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    unflatten [1, d.c, d.h, d.w] (flatIdx4D d ch.val r.val col.val) = [0, ch.val, r.val, col.val] := by
  have hremLt : r.val * d.w + col.val < d.h * d.w := mul_add_lt_mul r.isLt col.isLt
  have hflatEq : flatIdx4D d ch.val r.val col.val = ch.val * (d.h * d.w) + (r.val * d.w + col.val) := by
    unfold flatIdx4D; rw [Nat.add_assoc]
  have hidxLt : flatIdx4D d ch.val r.val col.val < d.c * (d.h * d.w) :=
    hflatEq ▸ mul_add_lt_mul ch.isLt hremLt
  simp only [unflatten, shapeProd, Nat.mul_one, Nat.div_one]
  rw [Nat.div_eq_of_lt hidxLt, Nat.mod_eq_of_lt hidxLt, hflatEq,
    mul_add_div hremLt, mul_add_mod hremLt, mul_add_div col.isLt, mul_add_mod col.isLt]

theorem flatIndex_2d (c ch : Nat) :
    flatIndex [1, c] [0, ch] = flatIdx4D { c := c, h := 1, w := 1 } ch 0 0 := by
  simp only [flatIndex, shapeProd, flatIdx4D, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]

theorem flatIndex_3d (h0 m0 k0 bi mi ki : Nat) :
    flatIndex [h0, m0, k0] [bi, mi, ki] = flatIdx4D { c := h0 * m0, h := 1, w := k0 } (bi * m0 + mi) 0 ki := by
  simp only [flatIndex, shapeProd, flatIdx4D, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rw [← Nat.add_assoc, ← Nat.mul_assoc, ← Nat.add_mul]

theorem unflatten_flatIdx4D_2d (c : Nat) (ch : Fin c) :
    unflatten [1, c] (flatIdx4D { c := c, h := 1, w := 1 } ch.val 0 0) = [0, ch.val] := by
  simp only [flatIdx4D, Nat.mul_one, Nat.add_zero, unflatten, shapeProd, Nat.div_one,
    Nat.div_eq_of_lt ch.isLt, Nat.mod_eq_of_lt ch.isLt]

theorem unflatten_flatIdx4D_3d (h0 m0 k0 : Nat) (ch : Fin (h0 * m0)) (col : Fin k0) :
    unflatten [h0, m0, k0] (flatIdx4D { c := h0 * m0, h := 1, w := k0 } ch.val 0 col.val) =
      [ch.val / m0, ch.val % m0, col.val] := by
  have hm0Pos : 0 < m0 := Nat.pos_of_ne_zero fun h =>
    Nat.not_lt_zero ch.val (Nat.lt_of_lt_of_eq ch.isLt (by rw [h, Nat.mul_zero]))
  have hremLt : ch.val % m0 * k0 + col.val < m0 * k0 := mul_add_lt_mul (Nat.mod_lt _ hm0Pos) col.isLt
  have hRec : ch.val / m0 * m0 + ch.val % m0 = ch.val := by rw [Nat.mul_comm, Nat.div_add_mod]
  have hFlat : flatIdx4D { c := h0 * m0, h := 1, w := k0 } ch.val 0 col.val =
      (ch.val / m0) * (m0 * k0) + (ch.val % m0 * k0 + col.val) := by
    unfold flatIdx4D; simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
    conv => lhs; rw [← hRec]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  simp only [unflatten, shapeProd, Nat.mul_one, Nat.div_one, hFlat,
    mul_add_div hremLt, mul_add_mod hremLt, mul_add_div col.isLt, mul_add_mod col.isLt]

/-- Pointwise correspondence between evaluated concat input `TensorVal`s, logical shape entries,
    and physical `Tensor`s. -/
@[expose] def ConcatValsMatch :
    List (TensorVal UInt16) → List (List Nat × TensorDims) → List ((d : TensorDims) × Tensor UInt16 d) → Prop
  | [], [], [] => True
  | tVal :: vals, (logSh, d) :: entries, ⟨d', t⟩ :: ts =>
    d' = d ∧ tVal.shape = logSh ∧
    (∃ hsh : logicalToDims? tVal.shape = some d',
      ∀ (ch : Fin d'.c) (r : Fin d'.h) (col : Fin d'.w),
        t ch r col = tensorValToTensorLogical d' tVal hsh ch r col) ∧
    ConcatValsMatch vals entries ts
  | _, _, _ => False

theorem lookupLogicalShapeList_base {sEnv : CoreShapeEnv} {cEnv : Env UInt16}
    (htyped : CoreEnvTyped sEnv cEnv) :
    ∀ {vs : List ValueId} {entries : List (List Nat × TensorDims)},
      lookupLogicalShapeList sEnv vs = some entries →
      (∀ v ∈ vs, (lookupLogicalShape sEnv v).isSome = true) ∧
      ∃ (vals : List (TensorVal UInt16)) (ts : List ((d : TensorDims) × Tensor UInt16 d)),
        lookupAll cEnv vs = some vals ∧
        CoreConcatInputs cEnv vs (entries.map Prod.snd) ts ∧
        ConcatValsMatch vals entries ts ∧
        vals.length = entries.length ∧
        (∀ (i : Nat) (hi1 : i < vals.length) (hi2 : i < entries.length),
          vals[i].shape = entries[i].1) := by
  intro vs; induction vs with
  | nil =>
    intro _ hl; cases hl
    exact ⟨(fun _ hm => by cases hm), [], [], rfl, trivial, trivial, rfl, (fun _ h1 _ => by cases h1)⟩
  | cons v vs ih =>
    intro _ hl; dsimp only [lookupLogicalShapeList] at hl
    cases hv : lookupLogicalShape sEnv v with | none => rw [hv] at hl; cases hl | some entry0 =>
    cases hrest : lookupLogicalShapeList sEnv vs with | none => rw [hv, hrest] at hl; cases hl | some _ =>
    rw [hv, hrest] at hl; cases hl; rcases entry0 with ⟨logSh0, d0⟩
    obtain ⟨tVal0, htEnv0, htSh0, htLog0⟩ := htyped v logSh0 d0 hv
    obtain ⟨hMemRest, valsRest, tsRest, hLuRest, hCciRest, hMatchRest, hLenRest, hShRest⟩ := ih hrest
    refine ⟨fun x hx => (List.mem_cons.mp hx).elim (fun e => by rw [e, hv]; rfl) (hMemRest x),
      tVal0 :: valsRest, ⟨d0, tensorValToTensorLogical d0 tVal0 htLog0⟩ :: tsRest,
      by dsimp only [lookupAll]; rw [htEnv0, hLuRest],
      ⟨rfl, ⟨tVal0, htLog0, htEnv0, fun _ _ _ => rfl⟩, hCciRest⟩,
      ⟨rfl, htSh0, ⟨htLog0, fun _ _ _ => rfl⟩, hMatchRest⟩,
      congrArg Nat.succ hLenRest,
      fun i hi1 hi2 => by
        cases i with | zero => exact htSh0 | succ k => exact hShRest k (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)⟩

private theorem logicalToDims_len4 {sh : List Nat} {d : TensorDims} (hlog : logicalToDims? sh = some d) (hlen : sh.length = 4) :
    sh = [1, d.c, d.h, d.w] := by
  cases sh with | nil => cases hlen | cons a l1 => cases l1 with | nil => cases hlen | cons c l2 =>
  cases l2 with | nil => cases hlen | cons h l3 => cases l3 with | nil => cases hlen | cons w l4 =>
  cases l4 with | cons _ _ => cases hlen | nil => cases a with | zero => cases hlog | succ a' => cases a' with | succ _ => cases hlog | zero =>
  change (if (decide (c > 0) && decide (h > 0) && decide (w > 0)) = true then some { c := c, h := h, w := w } else none) = some d at hlog
  have ⟨_, hd⟩ := option_ite_some_none hlog; cases hd; rfl

private theorem logicalToDims_len2 {sh : List Nat} {d : TensorDims} (hlog : logicalToDims? sh = some d) (hlen : sh.length = 2) :
    sh = [1, d.c] ∧ d.h = 1 ∧ d.w = 1 := by
  cases sh with | nil => cases hlen | cons a l1 => cases l1 with | nil => cases hlen | cons c l2 =>
  cases l2 with | cons _ _ => cases hlen | nil => cases a with | zero => cases hlog | succ a' => cases a' with | succ _ => cases hlog | zero =>
  change (if c > 0 then some { c := c, h := 1, w := 1 } else none) = some d at hlog
  by_cases hc : c > 0 <;> simp only [hc, ↓reduceIte, Option.some.injEq] at hlog
  · cases hlog; exact ⟨rfl, rfl, rfl⟩
  · cases hlog

private theorem concat_hit {d : TensorDims} {tVal : TensorVal UInt16} {t : Tensor UInt16 d}
    {hsh : logicalToDims? tVal.shape = some d} (htEq : ∀ ch r col, t ch r col = tensorValToTensorLogical d tVal hsh ch r col)
    {coords : List Nat} {ch : Fin d.c} {r : Fin d.h} {col : Fin d.w}
    (hFlat : flatIndex tVal.shape coords = flatIdx4D d ch.val r.val col.val) :
    ∃ hlt : flatIndex tVal.shape coords < shapeProd tVal.shape, tVal.data ⟨flatIndex tVal.shape coords, hlt⟩ = t ch r col :=
  ⟨hFlat ▸ flatIdx4D_lt_of_logicalToDims hsh ch r col, by rw [htEq]; dsimp only [tensorValToTensorLogical]; congr 1; exact Fin.ext hFlat⟩

private theorem three_ne_two : (3 : Nat) ≠ 2 := fun h => nomatch h

theorem concatValsMatch_4d_c :
    ∀ {vals : List (TensorVal UInt16)} {entries : List (List Nat × TensorDims)}
      {ts : List ((d : TensorDims) × Tensor UInt16 d)},
      ConcatValsMatch vals entries ts →
      ∀ (hOut wOut ch : Nat) (r : Fin hOut) (col : Fin wOut),
        (∀ p ∈ entries, p.1.length = 4 ∧ p.2.h = hOut ∧ p.2.w = wOut) →
        ch < cConcatSumC (entries.map Prod.snd) →
        ∃ (srcT : TensorVal UInt16) (localAx : Nat)
          (hlt : flatIndex srcT.shape [0, localAx, r.val, col.val] < shapeProd srcT.shape),
          concatLookup 1 vals ch = some (srcT, localAx) ∧
          srcT.data ⟨flatIndex srcT.shape [0, localAx, r.val, col.val], hlt⟩ =
            evalConcatPixel hOut wOut ts ch r col := by
  intro vals; induction vals with
  | nil => intro entries ts hm _ _ _ _ _ _ hch; cases entries with | cons _ _ => exact False.elim hm | nil => cases ts with | cons _ _ => exact False.elim hm | nil => exact absurd hch (Nat.not_lt_zero _)
  | cons tVal0 _ ih =>
    intro entries ts hm hOut wOut ch r col hAll hch
    cases entries with | nil => exact False.elim hm | cons entry0 entriesRest =>
    rcases entry0 with ⟨logSh0, d0⟩
    cases ts with | nil => exact False.elim hm | cons elem0 tsRest =>
    rcases elem0 with ⟨d0', t0⟩
    rcases hm with ⟨rfl, htSh0, ⟨htLog0, htEq0⟩, hMatchRest⟩
    have ⟨hLen0, hh0, hw0⟩ := hAll (logSh0, d0') (List.mem_cons_self ..); dsimp only at hLen0 hh0 hw0
    have htSh4D : tVal0.shape = [1, d0'.c, d0'.h, d0'.w] := logicalToDims_len4 htLog0 (htSh0 ▸ hLen0)
    dsimp only [concatLookup]; rw [htSh4D]; dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    by_cases hlt0 : ch < d0'.c
    · simp only [hlt0, ↓reduceIte]
      obtain ⟨hFlt, hData⟩ := concat_hit htEq0 (ch := ⟨ch, hlt0⟩) (r := ⟨r.val, hh0.symm ▸ r.isLt⟩) (col := ⟨col.val, hw0.symm ▸ col.isLt⟩) (by rw [htSh4D, flatIndex_4d])
      exact ⟨tVal0, ch, hFlt, rfl, by dsimp only [evalConcatPixel]; simp only [hlt0, hh0, hw0, and_self, ↓reduceDIte]; exact hData⟩
    · simp only [hlt0, ↓reduceIte]
      obtain ⟨srcT, localAx, hlt, hCL, hEq⟩ := ih hMatchRest hOut wOut (ch - d0'.c) r col
        (fun p hp => hAll p (List.mem_cons_of_mem _ hp)) (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt0) hch)
      exact ⟨srcT, localAx, hlt, hCL, by rw [hEq]; dsimp only [evalConcatPixel]; simp only [hlt0, false_and, ↓reduceDIte]⟩

theorem concatValsMatch_2d_c :
    ∀ {vals : List (TensorVal UInt16)} {entries : List (List Nat × TensorDims)}
      {ts : List ((d : TensorDims) × Tensor UInt16 d)},
      ConcatValsMatch vals entries ts →
      ∀ (ch : Nat) (r : Fin 1) (col : Fin 1),
        (∀ p ∈ entries, p.1.length = 2) →
        ch < cConcatSumC (entries.map Prod.snd) →
        ∃ (srcT : TensorVal UInt16) (localAx : Nat)
          (hlt : flatIndex srcT.shape [0, localAx] < shapeProd srcT.shape),
          concatLookup 1 vals ch = some (srcT, localAx) ∧
          srcT.data ⟨flatIndex srcT.shape [0, localAx], hlt⟩ =
            evalConcatPixel 1 1 ts ch r col := by
  intro vals; induction vals with
  | nil => intro entries ts hm _ _ _ _ hch; cases entries with | cons _ _ => exact False.elim hm | nil => cases ts with | cons _ _ => exact False.elim hm | nil => exact absurd hch (Nat.not_lt_zero _)
  | cons tVal0 _ ih =>
    intro entries ts hm ch r col hAll hch
    cases entries with | nil => exact False.elim hm | cons entry0 entriesRest =>
    rcases entry0 with ⟨logSh0, d0⟩
    cases ts with | nil => exact False.elim hm | cons elem0 tsRest =>
    rcases elem0 with ⟨d0', t0⟩
    rcases hm with ⟨rfl, htSh0, ⟨htLog0, htEq0⟩, hMatchRest⟩
    obtain ⟨htSh2D, hh0, hw0⟩ := logicalToDims_len2 htLog0 (htSh0 ▸ hAll (logSh0, d0') (List.mem_cons_self ..))
    dsimp only [concatLookup]; rw [htSh2D]; dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    by_cases hlt0 : ch < d0'.c
    · simp only [hlt0, ↓reduceIte]
      obtain ⟨hFlt, hData⟩ := concat_hit htEq0 (ch := ⟨ch, hlt0⟩) (r := ⟨r.val, hh0.symm ▸ r.isLt⟩) (col := ⟨col.val, hw0.symm ▸ col.isLt⟩)
        (by rw [htSh2D, Nat.lt_one_iff.mp r.isLt, Nat.lt_one_iff.mp col.isLt, flatIndex_2d d0'.c ch]; simp only [flatIdx4D, hh0, hw0])
      exact ⟨tVal0, ch, hFlt, rfl, by dsimp only [evalConcatPixel]; simp only [hlt0, hh0, hw0, and_self, ↓reduceDIte]; exact hData⟩
    · simp only [hlt0, ↓reduceIte]
      obtain ⟨srcT, localAx, hlt, hCL, hEq⟩ := ih hMatchRest (ch - d0'.c) r col
        (fun p hp => hAll p (List.mem_cons_of_mem _ hp)) (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt0) hch)
      exact ⟨srcT, localAx, hlt, hCL, by rw [hEq]; dsimp only [evalConcatPixel]; simp only [hlt0, false_and, ↓reduceDIte]⟩

theorem concatValsMatch_4d_hw :
    ∀ {vals : List (TensorVal UInt16)} {entries : List (List Nat × TensorDims)}
      {ts : List ((d : TensorDims) × Tensor UInt16 d)},
      ConcatValsMatch vals entries ts →
      ∀ (axis : Nat) (outDims : TensorDims) (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w)
        (coord : Nat),
        (axis = 2 ∨ axis = 3) →
        (∀ p ∈ entries, p.1.length = 4 ∧ p.2.c = outDims.c ∧ (axis = 2 → p.2.w = outDims.w) ∧ (axis = 3 → p.2.h = outDims.h)) →
        coord < hwConcatSumAxis axis (entries.map Prod.snd) →
        ∃ (srcT : TensorVal UInt16) (localAx : Nat)
          (hlt : flatIndex srcT.shape (if axis == 2 then [0, ch.val, localAx, col.val] else [0, ch.val, r.val, localAx]) < shapeProd srcT.shape),
          concatLookup axis vals coord = some (srcT, localAx) ∧
          srcT.data ⟨flatIndex srcT.shape (if axis == 2 then [0, ch.val, localAx, col.val] else [0, ch.val, r.val, localAx]), hlt⟩ =
            evalHwConcatPixel axis outDims ts ch r col coord := by
  intro vals; induction vals with
  | nil => intro entries ts hm _ _ _ _ _ _ _ _ hcoord; cases entries with | cons _ _ => exact False.elim hm | nil => cases ts with | cons _ _ => exact False.elim hm | nil => exact absurd hcoord (Nat.not_lt_zero _)
  | cons tVal0 _ ih =>
    intro entries ts hm axis outDims ch r col coord hAxis hAll hcoord
    cases entries with | nil => exact False.elim hm | cons entry0 entriesRest =>
    rcases entry0 with ⟨logSh0, d0⟩
    cases ts with | nil => exact False.elim hm | cons elem0 tsRest =>
    rcases elem0 with ⟨d0', t0⟩
    rcases hm with ⟨rfl, htSh0, ⟨htLog0, htEq0⟩, hMatchRest⟩
    have ⟨hLen0, hc0, hw2, hh3⟩ := hAll (logSh0, d0') (List.mem_cons_self ..); dsimp only at hLen0 hc0 hw2 hh3
    have htSh4D : tVal0.shape = [1, d0'.c, d0'.h, d0'.w] := logicalToDims_len4 htLog0 (htSh0 ▸ hLen0)
    rcases hAxis with rfl | rfl
    · have hw0 := hw2 rfl; dsimp only [concatLookup]
      rw [htSh4D]; simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, beq_self_eq_true, ↓reduceIte]
      by_cases hlt0 : coord < d0'.h
      · simp only [hlt0, ↓reduceIte]
        obtain ⟨hFlt, hData⟩ := concat_hit htEq0 (ch := ⟨ch.val, hc0.symm ▸ ch.isLt⟩) (r := ⟨coord, hlt0⟩) (col := ⟨col.val, hw0.symm ▸ col.isLt⟩) (by rw [htSh4D, flatIndex_4d])
        exact ⟨tVal0, coord, hFlt, rfl, by dsimp only [evalHwConcatPixel]; simp only [hlt0, hc0, hw0, and_self, ↓reduceIte, ↓reduceDIte]; exact hData⟩
      · simp only [hlt0, ↓reduceIte]
        obtain ⟨srcT, localAx, hlt, hCL, hEq⟩ := ih hMatchRest 2 outDims ch r col (coord - d0'.h) (Or.inl rfl)
          (fun p hp => hAll p (List.mem_cons_of_mem _ hp)) (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt0) hcoord)
        simp only [beq_self_eq_true, ↓reduceIte] at hlt hEq
        exact ⟨srcT, localAx, hlt, hCL, by rw [hEq]; dsimp only [evalHwConcatPixel]; simp only [hlt0, false_and, ↓reduceIte, ↓reduceDIte]⟩
    · have hh0 := hh3 rfl; dsimp only [concatLookup]
      rw [htSh4D]; simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt0 : coord < d0'.w
      · simp only [hlt0, ↓reduceIte]
        obtain ⟨hFlt, hData⟩ := concat_hit htEq0 (ch := ⟨ch.val, hc0.symm ▸ ch.isLt⟩) (r := ⟨r.val, hh0.symm ▸ r.isLt⟩) (col := ⟨coord, hlt0⟩) (by rw [htSh4D, flatIndex_4d])
        exact ⟨tVal0, coord, hFlt, rfl, by dsimp only [evalHwConcatPixel]; simp only [three_ne_two, hlt0, hc0, hh0, and_self, ↓reduceIte, ↓reduceDIte]; exact hData⟩
      · simp only [hlt0, ↓reduceIte]
        obtain ⟨srcT, localAx, hlt, hCL, hEq⟩ := ih hMatchRest 3 outDims ch r col (coord - d0'.w) (Or.inr rfl)
          (fun p hp => hAll p (List.mem_cons_of_mem _ hp)) (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt0) hcoord)
        simp only [show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hlt hEq
        exact ⟨srcT, localAx, hlt, hCL, by rw [hEq]; dsimp only [evalHwConcatPixel]; simp only [three_ne_two, hlt0, false_and, ↓reduceIte, ↓reduceDIte]⟩

theorem concatValsMatch_3d_w :
    ∀ {vals : List (TensorVal UInt16)} {entries : List (List Nat × TensorDims)}
      {ts : List ((d : TensorDims) × Tensor UInt16 d)},
      ConcatValsMatch vals entries ts →
      ∀ (hO mO kO : Nat) (ch : Fin (hO * mO)) (r : Fin 1) (col : Fin kO) (coord : Nat),
        (∀ p ∈ entries, ∃ kI, p.1 = [hO, mO, kI] ∧ p.2 = { c := hO * mO, h := 1, w := kI }) →
        coord < hwConcatSumAxis 3 (entries.map Prod.snd) →
        ∃ (srcT : TensorVal UInt16) (localAx : Nat)
          (hlt : flatIndex srcT.shape [ch.val / mO, ch.val % mO, localAx] < shapeProd srcT.shape),
          concatLookup 2 vals coord = some (srcT, localAx) ∧
          srcT.data ⟨flatIndex srcT.shape [ch.val / mO, ch.val % mO, localAx], hlt⟩ =
            evalHwConcatPixel 3 { c := hO * mO, h := 1, w := kO } ts ch r col coord := by
  intro vals; induction vals with
  | nil => intro entries ts hm _ _ _ _ _ _ _ _ hcoord; cases entries with | cons _ _ => exact False.elim hm | nil => cases ts with | cons _ _ => exact False.elim hm | nil => exact absurd hcoord (Nat.not_lt_zero _)
  | cons tVal0 _ ih =>
    intro entries ts hm hO mO kO ch r col coord hAll hcoord
    cases entries with | nil => exact False.elim hm | cons entry0 entriesRest =>
    rcases entry0 with ⟨logSh0, d0⟩
    cases ts with | nil => exact False.elim hm | cons elem0 tsRest =>
    rcases elem0 with ⟨d0', t0⟩
    rcases hm with ⟨rfl, htSh0, ⟨htLog0, htEq0⟩, hMatchRest⟩
    obtain ⟨k0, hLog0, hd0Eq⟩ := hAll (logSh0, d0') (List.mem_cons_self ..); dsimp only at hLog0 hd0Eq
    have htSh3D : tVal0.shape = [hO, mO, k0] := htSh0.trans hLog0
    have hRec : ch.val / mO * mO + ch.val % mO = ch.val := by rw [Nat.mul_comm, Nat.div_add_mod]
    dsimp only [concatLookup]; rw [htSh3D]; dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    by_cases hlt0 : coord < k0
    · simp only [hlt0, ↓reduceIte]
      obtain ⟨hFlt, hData⟩ := concat_hit htEq0 (ch := ⟨ch.val, hd0Eq ▸ ch.isLt⟩) (r := ⟨r.val, hd0Eq ▸ r.isLt⟩) (col := ⟨coord, hd0Eq ▸ hlt0⟩)
        (by dsimp only; rw [htSh3D, flatIndex_3d, hRec, Nat.lt_one_iff.mp r.isLt, hd0Eq])
      exact ⟨tVal0, coord, hFlt, rfl, by dsimp only [evalHwConcatPixel]; simp only [three_ne_two, hd0Eq, hlt0, and_self, ↓reduceIte, ↓reduceDIte]; exact hData⟩
    · simp only [hlt0, ↓reduceIte]
      have hcoord' : coord - k0 < hwConcatSumAxis 3 (entriesRest.map Prod.snd) := by
        simp only [List.map_cons, hwConcatSumAxis, hd0Eq] at hcoord; exact Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt0) hcoord
      obtain ⟨srcT, localAx, hlt, hCL, hEq⟩ := ih hMatchRest hO mO kO ch r col (coord - k0) (fun p hp => hAll p (List.mem_cons_of_mem _ hp)) hcoord'
      exact ⟨srcT, localAx, hlt, hCL, by rw [hEq]; dsimp only [evalHwConcatPixel]; simp only [three_ne_two, hd0Eq, hlt0, false_and, ↓reduceIte, ↓reduceDIte]⟩

theorem concatValsMatch_3d_h1_m :
    ∀ {vals : List (TensorVal UInt16)} {entries : List (List Nat × TensorDims)}
      {ts : List ((d : TensorDims) × Tensor UInt16 d)},
      ConcatValsMatch vals entries ts →
      ∀ (kO ch : Nat) (r : Fin 1) (col : Fin kO),
        (∀ p ∈ entries, ∃ mI, p.1 = [1, mI, kO] ∧ p.2 = { c := mI, h := 1, w := kO }) →
        ch < cConcatSumC (entries.map Prod.snd) →
        ∃ (srcT : TensorVal UInt16) (localAx : Nat)
          (hlt : flatIndex srcT.shape [0, localAx, col.val] < shapeProd srcT.shape),
          concatLookup 1 vals ch = some (srcT, localAx) ∧
          srcT.data ⟨flatIndex srcT.shape [0, localAx, col.val], hlt⟩ =
            evalConcatPixel 1 kO ts ch r col := by
  intro vals; induction vals with
  | nil => intro entries ts hm _ _ _ _ _ hch; cases entries with | cons _ _ => exact False.elim hm | nil => cases ts with | cons _ _ => exact False.elim hm | nil => exact absurd hch (Nat.not_lt_zero _)
  | cons tVal0 _ ih =>
    intro entries ts hm kO ch r col hAll hch
    cases entries with | nil => exact False.elim hm | cons entry0 entriesRest =>
    rcases entry0 with ⟨logSh0, d0⟩
    cases ts with | nil => exact False.elim hm | cons elem0 tsRest =>
    rcases elem0 with ⟨d0', t0⟩
    rcases hm with ⟨rfl, htSh0, ⟨htLog0, htEq0⟩, hMatchRest⟩
    obtain ⟨m0, hLog0, hd0Eq⟩ := hAll (logSh0, d0') (List.mem_cons_self ..); dsimp only at hLog0 hd0Eq
    have htSh3D : tVal0.shape = [1, m0, kO] := htSh0.trans hLog0
    dsimp only [concatLookup]; rw [htSh3D]; dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    by_cases hlt0 : ch < m0
    · simp only [hlt0, ↓reduceIte]
      obtain ⟨hFlt, hData⟩ := concat_hit htEq0 (ch := ⟨ch, hd0Eq ▸ hlt0⟩) (r := ⟨r.val, hd0Eq ▸ r.isLt⟩) (col := ⟨col.val, hd0Eq ▸ col.isLt⟩)
        (by dsimp only; rw [htSh3D, flatIndex_3d, Nat.zero_mul, Nat.zero_add, Nat.one_mul, Nat.lt_one_iff.mp r.isLt, hd0Eq])
      exact ⟨tVal0, ch, hFlt, rfl, by dsimp only [evalConcatPixel]; simp only [hd0Eq, hlt0, and_self, ↓reduceDIte]; exact hData⟩
    · simp only [hlt0, ↓reduceIte]
      have hch' : ch - m0 < cConcatSumC (entriesRest.map Prod.snd) := by
        simp only [List.map_cons, cConcatSumC, hd0Eq] at hch; exact Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt0) hch
      obtain ⟨srcT, localAx, hlt, hCL, hEq⟩ := ih hMatchRest kO (ch - m0) r col
        (fun p hp => hAll p (List.mem_cons_of_mem _ hp)) hch'
      exact ⟨srcT, localAx, hlt, hCL, by rw [hEq]; dsimp only [evalConcatPixel]; simp only [hd0Eq, hlt0, false_and, ↓reduceDIte]⟩

theorem coreConcatInputs_of_agree {cEnv1 cEnv2 : Env UInt16} :
    ∀ {vs : List ValueId} {ds : List TensorDims} {ts : List ((d : TensorDims) × Tensor UInt16 d)},
      CoreConcatInputs cEnv1 vs ds ts →
      (∀ v ∈ vs, cEnv2 v = cEnv1 v) →
      CoreConcatInputs cEnv2 vs ds ts := by
  intro vs; induction vs with
  | nil => intro ds ts h _; cases ds with | cons _ _ => exact False.elim h | nil => cases ts with | cons _ _ => exact False.elim h | nil => exact trivial
  | cons v _ ih =>
    intro ds ts h hAgree
    cases ds with | nil => exact False.elim h | cons _ _ =>
    cases ts with | nil => exact False.elim h | cons elem _ =>
    rcases elem with ⟨_, _⟩
    rcases h with ⟨hd, ⟨tVal, hsh, h1, hEq⟩, hRest⟩
    exact ⟨hd, ⟨tVal, hsh, (hAgree v (List.mem_cons_self ..)).trans h1, hEq⟩, ih hRest (fun x hx => hAgree x (List.mem_cons_of_mem _ hx))⟩

private theorem shapeProd_4d_eq (a b c d : Nat) : shapeProd [a, b, c, d] = a * (b * (c * d)) := by simp only [shapeProd, Nat.mul_one]

theorem shapeProd_1d_eq (a : Nat) : shapeProd [a] = a := by simp only [shapeProd, Nat.mul_one]

theorem conv_weight_idx_lt {cout cinW kh kw oc ci tp : Nat}
    (hoc : oc < cout) (hci : ci < cinW) (htp : tp < kh * kw) :
    (oc * cinW + ci) * (kh * kw) + tp < shapeProd [cout, cinW, kh, kw] := by
  rw [shapeProd_4d_eq, ← Nat.mul_assoc cout]; exact mul_add_lt_mul (mul_add_lt_mul hoc hci) htp

theorem constPayloadToF16Words?_size {p : ConstPayload} {dt : DType} {nElems : Nat}
    {ws : Array UInt16} (h : constPayloadToF16Words? p dt nElems = some ws) :
    ws.size = nElems := by
  unfold constPayloadToF16Words? at h
  cases p with
  | quant _ => cases dt <;> cases h
  | fp16 _ => cases dt with
    | fp16 => have ⟨hsz, hws⟩ := option_ite_some_none h; cases hws; dsimp only [f16BytesToWords]; rw [Array.size_ofFn, beq_iff_eq.mp hsz, Nat.mul_div_cancel_left _ Nat.zero_lt_two]
    | _ => cases h
  | f32 vals => cases dt with
    | f32 =>
      have ⟨_, h⟩ := option_ite_none_some h
      cases hto : (ConstPayload.f32 vals).toFp16Bytes "const" with | error _ => rw [hto] at h; cases h | ok _ =>
      rw [hto] at h; have ⟨hsz, hws⟩ := option_ite_some_none h; cases hws
      dsimp only [f16BytesToWords]; rw [Array.size_ofFn, beq_iff_eq.mp hsz, Nat.mul_div_cancel_left _ Nat.zero_lt_two]
    | _ => cases h

theorem tensorValToTensor_tensorToTensorVal (d : TensorDims) (t : Tensor UInt16 d) :
    tensorValToTensor d (tensorToTensorVal d t) rfl = t := by
  funext ch r col; exact tensorToTensorVal_data_flatIdx4D d t ch r col

private theorem maxValIdList_ge : ∀ {vs : List ValueId} {v : ValueId}, v ∈ vs → v ≤ maxValIdList vs := by
  intro vs; induction vs with
  | nil => intro _ h; cases h
  | cons _ _ ih => intro _ h; exact (List.mem_cons.mp h).elim (fun e => e ▸ Nat.le_max_left _ _) (fun hm => Nat.le_trans (ih hm) (Nat.le_max_right _ _))

theorem maxGraphNodeValueId_ge_out {nd : IRNode CoreOp} {v : ValueId} {ty : TensorType}
    (h : (v, ty) ∈ nd.outputs.toList) : v ≤ maxGraphNodeValueId nd :=
  Nat.le_trans (maxValIdList_ge (List.mem_map.mpr ⟨(v, ty), h, rfl⟩)) (Nat.le_max_right _ _)

private theorem maxGraphNodesValueId_ge :
    ∀ {nds : List (IRNode CoreOp)} {nd : IRNode CoreOp}, nd ∈ nds → maxGraphNodeValueId nd ≤ maxGraphNodesValueId nds := by
  intro nds; induction nds with
  | nil => intro _ h; cases h
  | cons _ _ ih => intro _ h; exact (List.mem_cons.mp h).elim (fun e => e ▸ Nat.le_max_left _ _) (fun hm => Nat.le_trans (ih hm) (Nat.le_max_right _ _))

theorem maxGraphValueId_ge_input {g : SSAGraph CoreOp} {v : ValueId} {nm : String} {ty : TensorType}
    (h : (v, nm, ty) ∈ g.inputs.toList) : v ≤ maxGraphValueId g :=
  Nat.le_trans (maxValIdList_ge (List.mem_map.mpr ⟨(v, nm, ty), h, rfl⟩)) (Nat.le_max_left _ _)

theorem maxGraphValueId_ge_node {g : SSAGraph CoreOp} {nd : IRNode CoreOp}
    (h : nd ∈ g.nodes.toList) : maxGraphNodeValueId nd ≤ maxGraphValueId g :=
  Nat.le_trans (maxGraphNodesValueId_ge h) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))

theorem maxGraphValueId_ge_output {g : SSAGraph CoreOp} {v : ValueId}
    (h : v ∈ g.outputs.toList) : v ≤ maxGraphValueId g :=
  Nat.le_trans (maxValIdList_ge h) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

theorem lookupShape_mem_id :
    ∀ {env : List (ValueId × TensorDims)} {v : ValueId} {d : TensorDims},
      lookupShape env v = some d → ∃ p ∈ env, p.1 = v
  | _, _, _, h => ⟨(_, _), lookupShape_mem h, rfl⟩

theorem extractDagInputs_mem_raw :
    ∀ {raw : List (ValueId × String × TensorType)} {inps : List DagAneInput},
      extractDagInputs raw = some inps →
      ∀ inp ∈ inps, ∃ nm ty, (inp.id, nm, ty) ∈ raw := by
  intro raw; induction raw with
  | nil => intro _ h _ hm; cases h; cases hm
  | cons entry _ ih =>
    rcases entry with ⟨_, nm, ty⟩; intro _ h inp hm
    obtain ⟨_, _, _, _, hr, _, rfl⟩ := extractDagInputs_cons_inv h
    exact (List.mem_cons.mp hm).elim (fun e => e ▸ ⟨nm, ty, List.mem_cons_self ..⟩) (fun hm' => let ⟨nm', ty', hm''⟩ := ih hr inp hm'; ⟨nm', ty', List.mem_cons_of_mem _ hm''⟩)

theorem extractDagInputsLogical_mem_raw :
    ∀ {raw : List (ValueId × String × TensorType)} {inps : List DagAneInput} {shs : List (List Nat)},
      extractDagInputsLogical raw = some (inps, shs) →
      ∀ inp ∈ inps, ∃ nm ty, (inp.id, nm, ty) ∈ raw := by
  intro raw; induction raw with
  | nil => intro _ _ h _ hm; cases h; cases hm
  | cons entry _ ih =>
    rcases entry with ⟨_, nm, ty⟩; intro _ _ h inp hm
    obtain ⟨_, _, _, _, _, hr, _, rfl, rfl⟩ := extractDagInputsLogical_cons_inv h
    exact (List.mem_cons.mp hm).elim (fun e => e ▸ ⟨nm, ty, List.mem_cons_self ..⟩) (fun hm' => let ⟨nm', ty', hm''⟩ := ih hr inp hm'; ⟨nm', ty', List.mem_cons_of_mem _ hm''⟩)

theorem coreNodeSatisfied_of_agree {cEnv1 cEnv2 : Env UInt16} {cn : DagAneNode}
    (hsat : CoreNodeSatisfied cEnv1 cn)
    (hOut : cEnv2 cn.outId = cEnv1 cn.outId)
    (hIn : ∀ v ∈ cn.inIds, cEnv2 v = cEnv1 v) :
    CoreNodeSatisfied cEnv2 cn := by
  cases cn with
  | unary cIn _ _ _ | neConvQuant cIn _ _ _ _ _ _ _ _ _ _ | pePool cIn _ _ _ _ _ _ _ _ _ _ | nePool cIn _ _ _ _ _ _ _ _ _ _
  | peReduce cIn _ _ _ _ _ _ | neChannelReduce cIn _ _ _ _ | transpose cIn _ _ _ _ =>
    rcases hsat with ⟨txVal, tyVal, hx, hy, h1, h2, heq⟩; exact ⟨txVal, tyVal, hx, hy, (hIn cIn List.mem_cons_self).trans h1, hOut.trans h2, heq⟩
  | binary cX cZ _ _ _ _ _ _ =>
    rcases hsat with ⟨hrev, txVal, tzVal, tyVal, hx, hz, hy, hbx, hbz, h1, h2, h3, heq⟩
    exact ⟨hrev, txVal, tzVal, tyVal, hx, hz, hy, hbx, hbz, (hIn cX List.mem_cons_self).trans h1, (hIn cZ (List.mem_cons_of_mem _ List.mem_cons_self)).trans h2, hOut.trans h3, heq⟩
  | neConv cIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    rcases hsat with ⟨effBias?, hEff, txVal, tyVal, hx, hy, h1, h2, heq⟩; exact ⟨effBias?, hEff, txVal, tyVal, hx, hy, (hIn cIn List.mem_cons_self).trans h1, hOut.trans h2, heq⟩
  | cSlice cIn _ _ _ _ | constAnchor cIn _ _ | slice4D cIn _ _ _ _ _ _ _ _ =>
    rcases hsat with ⟨p1, p2, p3, txVal, tyVal, hx, hy, h1, h2, heq⟩; exact ⟨p1, p2, p3, txVal, tyVal, hx, hy, (hIn cIn List.mem_cons_self).trans h1, hOut.trans h2, heq⟩
  | cConcat _ _ _ _ | hwConcat _ _ _ _ _ =>
    rcases hsat with ⟨tyVal, hy, ts, hOut1, hCci, heq⟩; exact ⟨tyVal, hy, ts, hOut.trans hOut1, coreConcatInputs_of_agree hCci (fun v hv => hIn v hv), heq⟩
  | reshape cIn cOut inDims outDims applyNorm =>
    exact matmulSubNodeSatisfied_of_agree (cn := .reshape cIn cOut inDims outDims applyNorm) hsat hOut hIn
  | matmulTr cIn cOut heads rows cols =>
    exact matmulSubNodeSatisfied_of_agree (cn := .matmulTr cIn cOut heads rows cols) hsat hOut hIn
  | neMatmul cA cB cOut heads m k n m0 totalM scaleBits =>
    exact matmulSubNodeSatisfied_of_agree (cn := .neMatmul cA cB cOut heads m k n m0 totalM scaleBits) hsat hOut hIn
  | matmulJoin cIns cOut heads totalM n sliceMs =>
    exact matmulSubNodeSatisfied_of_agree (cn := .matmulJoin cIns cOut heads totalM n sliceMs) hsat hOut hIn


end Vane.Proofs
