module
import Vane.Proofs.BackendWStripDag.Helpers
import Vane.Proofs.BackendDag.Conv

public import Vane.Backend.ValidateWStripDag
public import Vane.Spec.CoreFp16Sem
import Vane.Proofs.BackendNeAct
import Vane.Proofs.Fp16Helpers
import Vane.Proofs.ProofHelpers

public section

/-!
# BackendWStripDag — `neNorm` Invariance
-/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify
open Vane.Lut Vane.Pe Vane.Tiling Vane.IR Vane.Ane
open Vane.Backend.Cascade Vane.Backend.ValidatePe Vane.Backend.ValidateNeAct
open Vane.Backend.ValidateDag Vane.Backend.ValidateWStripDag
open Vane.Spec Vane.Spec.Machine Vane.Proofs Vane.Proofs.ProofHelpers

-- ============================================================================
-- 3. Non-NaN `neNorm` Invariance Across All W-Strip-Eligible Ops
-- ============================================================================

private theorem uint16_and_fc00_eq_of_low10_zero {u : UInt16} (h : (u &&& 0x03ff) = 0) :
    u &&& 0xfc00 = u := by
  apply UInt16.eq_of_toBitVec_eq
  have hbv : u.toBitVec &&& (0x03ff : BitVec 16) = (0 : BitVec 16) :=
    UInt16.toBitVec_and u 0x03ff ▸ congrArg UInt16.toBitVec h
  calc (u &&& 0xfc00).toBitVec = (u.toBitVec &&& (0xfc00 : BitVec 16)) ||| (0 : BitVec 16) :=
        BitVec.or_zero.symm ▸ UInt16.toBitVec_and u 0xfc00
    _ = u.toBitVec &&& ((0xfc00 : BitVec 16) ||| (0x03ff : BitVec 16)) := by rw [← hbv, ← BitVec.and_or_distrib_left]
    _ = u.toBitVec := by rw [show (0xfc00 : BitVec 16) ||| (0x03ff : BitVec 16) = BitVec.allOnes 16 from rfl, BitVec.and_allOnes]

/-- For every non-NaN fp16 word `u`, `neNorm u` only maps `-0.0` (`0x8000`) to `+0.0` (`0x0000`)
    and leaves every other bit pattern untouched. -/
theorem neNorm_eq_of_not_nan {u : UInt16} (h : isF16NaN u = false) :
    neNorm u = if u == 0x8000 then 0x0000 else u := by
  unfold neNorm
  cases hNeg0 : (u == 0x8000)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hExp : ((u &&& 0x7c00) == 0x7c00)
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]
      unfold isF16NaN at h; simp only [hExp, Bool.true_and, bne_eq_false_iff_eq] at h
      exact uint16_and_fc00_eq_of_low10_zero h
  · simp only [↓reduceIte]

private theorem neNorm_congr_of_neg0 {α : Type} (f : UInt16 → α) {u : UInt16}
    (h : isF16NaN u = false) (h0 : f 0x0000 = f 0x8000) : f (neNorm u) = f u :=
  neNorm_eq_of_not_nan h ▸ Fp16Helpers.ite_negZero_congr f h0

private theorem f16_mag_zero : (((0x0000 : UInt16) &&& 0x7fff) == 0) = true := rfl
private theorem f16_mag_negZero : (((0x8000 : UInt16) &&& 0x7fff) == 0) = true := rfl

theorem peF16Unary_neNorm (op : UnaryOp) {u : UInt16} (h : isF16NaN u = false) :
    peF16Unary op (neNorm u) = peF16Unary op u :=
  neNorm_congr_of_neg0 (peF16Unary op) h (Fp16Helpers.peF16Unary_negZero op)

theorem peF16Chain_neNorm (inScale bias scale : Option F16Exact) {u : UInt16}
    (h : isF16NaN u = false) :
    peF16Chain inScale bias scale (neNorm u) = peF16Chain inScale bias scale u :=
  neNorm_congr_of_neg0 (peF16Chain inScale bias scale) h (Fp16Helpers.peF16Chain_negZero inScale bias scale)

theorem neActOpDesc_eval_neNorm (op : NeActOpDesc) {u : UInt16} (h : isF16NaN u = false) :
    op.eval (neNorm u) = op.eval u := by
  cases op with
  | generalLut tbl preScale shift? => exact lutTable_eval_neNorm tbl preScale shift? (neNorm_eq_of_not_nan h) false
  | _ => simp only [NeActOpDesc.eval, neRelu, neNorm_neNorm]

theorem evalDagUnaryOp_neNorm (op : DagNodeOp) {u : UInt16} (h : isF16NaN u = false) :
    evalDagUnaryOp op (neNorm u) = evalDagUnaryOp op u := by
  cases op with
  | peAbs => exact peF16Unary_neNorm .abs h
  | peSquare => exact peF16Unary_neNorm .square h
  | peChain inScale bias scale => exact peF16Chain_neNorm _ _ _ h
  | neAct actOp => exact neActOpDesc_eval_neNorm actOp h

theorem peF16Binary_neNorm_left (op : Machine.BinaryOp) {a : UInt16} (b : UInt16)
    (ha : isF16NaN a = false) : peF16Binary op (neNorm a) b = peF16Binary op a b :=
  neNorm_congr_of_neg0 (peF16Binary op · b) ha (Fp16Helpers.peF16Binary_negZero_left op b)

theorem peF16Binary_neNorm_right (op : Machine.BinaryOp) (a : UInt16) {b : UInt16}
    (hb : isF16NaN b = false) : peF16Binary op a (neNorm b) = peF16Binary op a b :=
  neNorm_congr_of_neg0 (peF16Binary op a ·) hb (Fp16Helpers.peF16Binary_negZero_right op a)

theorem macProd_neNorm {x : UInt16} (w : UInt16) (hx : isF16NaN x = false) :
    macProd (neNorm x) w = macProd x w :=
  neNorm_congr_of_neg0 (macProd · w) hx (by unfold macProd; simp only [f16_mag_zero, f16_mag_negZero, Bool.true_or, ↓reduceIte])

theorem macProdQuant_neNorm {x : UInt16} (qz : Int) (hx : isF16NaN x = false) :
    macProdQuant (neNorm x) qz = macProdQuant x qz :=
  neNorm_congr_of_neg0 (macProdQuant · qz) hx (by unfold macProdQuant; simp only [f16_mag_zero, f16_mag_negZero, Bool.true_or, ↓reduceIte])

@[expose] def NormRel16 (u1 u2 : UInt16) : Prop :=
  u2 = u1 ∨ (isF16NaN u1 = false ∧ u2 = neNorm u1)

private theorem NormRel16.congr {α : Type} (f : UInt16 → α) {u1 u2 : UInt16}
    (h : NormRel16 u1 u2) (hf : ∀ u, isF16NaN u = false → f (neNorm u) = f u) : f u2 = f u1 :=
  h.elim (· ▸ rfl) fun ⟨hN, hEq⟩ => hEq ▸ hf u1 hN

private theorem evalNeConvPixel_neNorm
    {hin win cinW kh kw sy sx pt pl : Nat} {isDw edgePad : Bool}
    {read1 read2 : Nat → Nat → Nat → UInt16} {weightAt : Nat → Nat → Nat → UInt16} {biasAt : Nat → UInt16}
    (hRel : ∀ c y x, NormRel16 (read1 c y x) (read2 c y x)) (oc oy ox : Nat) :
    evalNeConvPixel hin win cinW kh kw sy sx pt pl isDw read2 weightAt biasAt oc oy ox edgePad =
      evalNeConvPixel hin win cinW kh kw sy sx pt pl isDw read1 weightAt biasAt oc oy ox edgePad := by
  unfold evalNeConvPixel; dsimp only; apply congrArg q15ToFp16
  apply list_foldl_congr; intro _ ci _
  apply array_foldl_congr; intro _ tpOpt _
  cases tpOpt with
  | none => rfl
  | some tp =>
    dsimp only; apply congrArg (macAdd _)
    cases edgePad
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ite_prop_map_congr_then (macProd · _) ((hRel _ _ _).congr (macProd · _) (fun _ h => macProd_neNorm _ h))
    · simp only [↓reduceIte]
      cases (hin == 0 || win == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (hRel _ _ _).congr (macProd · _) (fun _ h => macProd_neNorm _ h)
      · simp only [↓reduceIte]

private theorem evalNeConvQuantIntPixel_neNorm
    {hin win cin kh kw pt pl : Nat} {wKind : UInt32} {hasZP biasInKernel : Bool}
    {scalePexp biasShift : Nat} {relu : Bool}
    {read1 read2 : Nat → Nat → Nat → UInt16} {codeAt : Nat → Nat → Nat → UInt8}
    {zpAt : Nat → UInt8} {scAt biasAt : Nat → UInt16}
    (hRel : ∀ c y x, NormRel16 (read1 c y x) (read2 c y x)) (oc oy ox : Nat) :
    evalNeConvQuantIntPixel hin win cin kh kw pt pl wKind hasZP biasInKernel scalePexp biasShift relu
      read2 codeAt zpAt scAt biasAt oc oy ox =
    evalNeConvQuantIntPixel hin win cin kh kw pt pl wKind hasZP biasInKernel scalePexp biasShift relu
      read1 codeAt zpAt scAt biasAt oc oy ox :=
  evalNeConvQuantIntPixel_congr (fun _ => rfl) rfl (fun _ _ _ _ => Iff.rfl)
    fun ci _ _ _ _ _ _ _ => (hRel ci _ _).congr (macProdQuant · _) (fun _ h => macProdQuant_neNorm _ h)

theorem checkWStripNodeEligible_cases {wFull : Nat} {nd : DagAneNode}
    (h : checkWStripNodeEligible wFull nd = .ok ()) :
    (∃ inId outId dims op, nd = .unary inId outId dims op ∧ dims.h = 1 ∧ (dims.w = wFull ∨ dims.w = 1)) ∨
    (∃ xId zId outId xDims zDims outDims binOp rev,
      nd = .binary xId zId outId xDims zDims outDims binOp rev ∧
      xDims.h = 1 ∧ (xDims.w = wFull ∨ xDims.w = 1) ∧
      zDims.h = 1 ∧ (zDims.w = wFull ∨ zDims.w = 1) ∧
      outDims.h = 1 ∧ (outDims.w = wFull ∨ outDims.w = 1)) ∨
    (∃ inId outId inDims outDims weights bias? act,
      nd = .neConv inId outId inDims outDims 1 1 1 1 0 0 false weights bias? act 1 1 false ∧
      inDims.h = 1 ∧ outDims.h = 1 ∧
      ((inDims.w = wFull ∧ outDims.w = wFull) ∨ (inDims.w = 1 ∧ outDims.w = 1))) ∨
    (∃ inId outId inDims outDims qWeights bias? act,
      nd = .neConvQuant inId outId inDims outDims 1 1 0 0 qWeights bias? act ∧
      inDims.h = 1 ∧ outDims.h = 1 ∧
      ((inDims.w = wFull ∧ outDims.w = wFull) ∨ (inDims.w = 1 ∧ outDims.w = 1))) := by
  cases nd with
  | unary inId outId dims op =>
    have hE := guardOk_ok_dag h; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hE
    exact Or.inl ⟨inId, outId, dims, op, rfl, hE.1, hE.2⟩
  | binary xId zId outId xDims zDims outDims binOp rev =>
    have hE := guardOk_ok_dag h; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hE
    rcases hE with ⟨⟨⟨⟨⟨hXh, hXw⟩, hZh⟩, hZw⟩, hOh⟩, hOw⟩
    exact Or.inr (Or.inl ⟨xId, zId, outId, xDims, zDims, outDims, binOp, rev, rfl, hXh, hXw, hZh, hZw, hOh, hOw⟩)
  | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
    have hE := guardOk_ok_dag h; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hE
    rcases hE with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hInH, hOutH⟩, hWs⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact Or.inr (Or.inr (Or.inl ⟨inId, outId, inDims, outDims, weights, bias?, act, rfl, hInH, hOutH, hWs⟩))
  | neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act =>
    have hE := guardOk_ok_dag h; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hE
    rcases hE with ⟨⟨⟨⟨⟨⟨hInH, hOutH⟩, hWs⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact Or.inr (Or.inr (Or.inr ⟨inId, outId, inDims, outDims, qWeights, bias?, act, rfl, hInH, hOutH, hWs⟩))
  | _ => cases h

@[expose] def readTensorW {d : TensorDims} (t : Tensor UInt16 d) (ch y x : Nat) : UInt16 :=
  if hc : ch < d.c ∧ y < d.h ∧ x < d.w then t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000

theorem evalNeConvQuantTensor_pointwise_eq
    {c h1 w1 h2 w2 : Nat} {outD1 outD2 : TensorDims} {kh kw pt1 pt2 pl : Nat}
    {qWeights : QuantConvWeights} {bias? : Option (Array UInt16)} {act : ConvActDesc}
    {t1 : Tensor UInt16 ⟨c, h1, w1⟩} {t2 : Tensor UInt16 ⟨c, h2, w2⟩}
    {outT1 : Tensor UInt16 outD1} {outT2 : Tensor UInt16 outD2}
    {fCh : Fin outD2.c → Fin outD1.c} {fRow : Fin outD2.h → Fin outD1.h} {fCol : Fin outD2.w → Fin outD1.w}
    (hOutT2 : ∀ oc oy ox, outT2 oc oy ox = outT1 (fCh oc) (fRow oy) (fCol ox))
    (hPal : ∀ weightAt biasAt (oc : Fin outD2.c) (oy : Fin outD2.h) (ox : Fin outD2.w),
      evalNeConvPixel h2 w2 c kh kw 1 1 pt2 pl false
        (fun ch y x => if hc : ch < c ∧ y < h2 ∧ x < w2 then t2 ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
        weightAt biasAt oc.val oy.val ox.val =
      evalNeConvPixel h1 w1 c kh kw 1 1 pt1 pl false
        (fun ch y x => if hc : ch < c ∧ y < h1 ∧ x < w1 then t1 ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
        weightAt biasAt (fCh oc).val (fRow oy).val (fCol ox).val)
    (hInt : ∀ wKind hasZP biasInKernel scalePexp biasShift relu codeAt zpAt scAt biasAt
      (oc : Fin outD2.c) (oy : Fin outD2.h) (ox : Fin outD2.w),
      evalNeConvQuantIntPixel h2 w2 c kh kw pt2 pl wKind hasZP biasInKernel scalePexp biasShift relu
        (fun ch y x => if hc : ch < c ∧ y < h2 ∧ x < w2 then t2 ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
        codeAt zpAt scAt biasAt oc.val oy.val ox.val =
      evalNeConvQuantIntPixel h1 w1 c kh kw pt1 pl wKind hasZP biasInKernel scalePexp biasShift relu
        (fun ch y x => if hc : ch < c ∧ y < h1 ∧ x < w1 then t1 ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
        codeAt zpAt scAt biasAt (fCh oc).val (fRow oy).val (fCol ox).val)
    (hEq1 : evalNeConvQuantTensor ⟨c, h1, w1⟩ outD1 kh kw pt1 pl qWeights bias? act t1 = some outT1) :
    evalNeConvQuantTensor ⟨c, h2, w2⟩ outD2 kh kw pt2 pl qWeights bias? act t2 = some outT2 := by
  unfold evalNeConvQuantTensor at hEq1 ⊢
  cases hQW : qWeights with
  | pal wWidth pal codes =>
    simp only [hQW, Option.some.injEq] at hEq1 ⊢; funext oc oy ox
    rw [hOutT2, ← hEq1]; exact congrArg act.eval (hPal _ _ oc oy ox)
  | int wKind codes storedScales scalePexp zeroPoints? fbs? =>
    simp only [hQW] at hEq1 ⊢
    cases hbi : bias? with
    | none =>
      simp only [hbi, Option.some.injEq] at hEq1 ⊢; funext oc oy ox
      rw [hOutT2, ← hEq1]; exact congrArg act.eval (hInt _ _ _ _ _ _ _ _ _ _ oc oy ox)
    | some b =>
      simp only [hbi] at hEq1 ⊢
      cases hf : Vane.Quant.foldQuantBiasesExact storedScales scalePexp b fbs? with
      | error _ => simp only [hf] at hEq1; cases hEq1
      | ok p =>
        simp only [hf, Option.some.injEq] at hEq1 ⊢; funext oc oy ox
        rw [hOutT2, ← hEq1]; exact congrArg act.eval (hInt _ _ _ _ _ _ _ _ _ _ oc oy ox)

private theorem readTensor_normRel {d : TensorDims} {t1 t2 : Tensor UInt16 d}
    (hEl : ∀ ch r col, NormRel16 (t1 ch r col) (t2 ch r col)) (c y x : Nat) :
    NormRel16 (readTensorW t1 c y x) (readTensorW t2 c y x) := by
  unfold readTensorW
  by_cases hc : c < d.c ∧ y < d.h ∧ x < d.w
  · simp only [hc]; exact hEl _ _ _
  · simp only [hc]; exact Or.inl rfl

theorem evalDagNodes_rel_pres {R : DagEnv → DagEnv → Prop}
    {P : DagAneNode → Prop} {f : DagAneNode → DagAneNode}
    (hStep : ∀ {v1 v2 v1' nd}, P nd → R v1 v2 → evalDagNode v1 nd = some v1' →
      ∃ v2', evalDagNode v2 (f nd) = some v2' ∧ R v1' v2') :
    ∀ {v1 v2 v1F : DagEnv} {nodes : List DagAneNode},
      (∀ nd ∈ nodes, P nd) → R v1 v2 → evalDagNodes v1 nodes = some v1F →
      ∃ v2F, evalDagNodes v2 (nodes.map f) = some v2F ∧ R v1F v2F
  | _, v2, _, [], _, hR, hEv => by cases hEv; exact ⟨v2, rfl, hR⟩
  | v1, v2, _, nd :: rest, hP, hR, hEv => by
    unfold evalDagNodes at hEv
    cases h1 : evalDagNode v1 nd with
    | none => simp only [h1] at hEv; cases hEv
    | some v1' =>
      simp only [h1] at hEv
      obtain ⟨v2', h2, hR'⟩ := hStep (hP nd (List.mem_cons_self ..)) hR h1
      obtain ⟨v2F, hRest2, hRF⟩ := evalDagNodes_rel_pres hStep
        (fun x hx => hP x (List.mem_cons_of_mem _ hx)) hR' hEv
      exact ⟨v2F, by simp only [List.map_cons, evalDagNodes, h2, hRest2], hRF⟩

/-- Relation between full-width `vEnv1` (raw non-NaN inputs) and `vEnv2` (`neNorm`-ed inputs):
    graph inputs are `neNorm`-ed non-NaN copies, while all non-input (computed) values are
    bit-for-bit identical. -/
@[expose] def WEnvNormRel (env0 : List (ValueId × TensorDims)) (vEnv1 vEnv2 : DagEnv) : Prop :=
  ∀ v d t1, lookupDagVal vEnv1 v = some ⟨d, t1⟩ →
    ∃ t2, lookupDagVal vEnv2 v = some ⟨d, t2⟩ ∧
      (lookupShape env0 v = none → t2 = t1) ∧
      (∀ ch r col, NormRel16 (t1 ch r col) (t2 ch r col))

private theorem WEnvNormRel.cons_eq {env0 : List (ValueId × TensorDims)} {vEnv1 vEnv2 : DagEnv}
    (hRel : WEnvNormRel env0 vEnv1 vEnv2) (outId : ValueId) (outDims : TensorDims)
    (outT : Tensor UInt16 outDims) :
    WEnvNormRel env0 ((outId, ⟨outDims, outT⟩) :: vEnv1) ((outId, ⟨outDims, outT⟩) :: vEnv2) := by
  intro v d tv1 hlv1; unfold lookupDagVal at hlv1 ⊢
  by_cases hk : outId == v
  · simp only [hk, ↓reduceIte, Option.some.injEq] at hlv1 ⊢; cases hlv1
    exact ⟨_, rfl, fun _ => rfl, fun _ _ _ => Or.inl rfl⟩
  · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hlv1 ⊢; exact hRel v d tv1 hlv1

theorem evalDagNode_unary_elim {vEnv vEnv' : DagEnv} {inId outId : ValueId} {dims : TensorDims} {op : DagNodeOp} {P : Prop}
    (hEv : evalDagNode vEnv (.unary inId outId dims op) = some vEnv')
    (k : ∀ (t : Tensor UInt16 dims), lookupDagVal vEnv inId = some ⟨dims, t⟩ →
      vEnv' = (outId, ⟨dims, fun ch r col => evalDagUnaryOp op (t ch r col)⟩) :: vEnv → P) : P := by
  dsimp only [evalDagNode] at hEv
  cases hlu : lookupDagVal vEnv inId with
  | none => rw [hlu] at hEv; cases hEv
  | some dv => rcases dv with ⟨d, t⟩; rw [hlu] at hEv; obtain ⟨rfl, hEv⟩ := option_dite_some hEv; cases hEv; exact k t hlu rfl

theorem evalDagNode_binary_elim {vEnv vEnv' : DagEnv} {xId zId outId : ValueId}
    {xDims zDims outDims : TensorDims} {binOp : PeBinOp} {rev : Bool} {P : Prop}
    (hEv : evalDagNode vEnv (.binary xId zId outId xDims zDims outDims binOp rev) = some vEnv')
    (k : ∀ (tx : Tensor UInt16 xDims) (tz : Tensor UInt16 zDims) (_ : outDims = bcastDims xDims zDims)
      (hb : BcastValid xDims outDims ∧ BcastValid zDims outDims),
      lookupDagVal vEnv xId = some ⟨xDims, tx⟩ → lookupDagVal vEnv zId = some ⟨zDims, tz⟩ →
      vEnv' = (outId, ⟨outDims, fun ch r col =>
        let a := tx.bget hb.1 ch r col; let b := tz.bget hb.2 ch r col
        if rev then peF16Binary (peBinOpToMachine binOp) b a else peF16Binary (peBinOpToMachine binOp) a b⟩) :: vEnv → P) : P := by
  dsimp only [evalDagNode] at hEv
  cases hluX : lookupDagVal vEnv xId with
  | none => rw [hluX] at hEv; cases hEv
  | some dvX =>
    cases hluZ : lookupDagVal vEnv zId with
    | none => rw [hluX, hluZ] at hEv; cases hEv
    | some dvZ =>
      rcases dvX with ⟨dx, tx⟩; rcases dvZ with ⟨dz, tz⟩; rw [hluX, hluZ] at hEv; dsimp only at hEv
      obtain ⟨⟨hdx, hdz, houtEq⟩, hEv⟩ := option_dite_some hEv; subst dx; subst dz
      obtain ⟨hb, hEv⟩ := option_dite_some hEv; cases hEv; exact k tx tz houtEq hb hluX hluZ rfl

theorem evalDagNode_neConv1x1_elim {vEnv vEnv' : DagEnv} {inId outId : ValueId} {inDims outDims : TensorDims}
    {weights : Array UInt16} {bias? : Option (Array UInt16)} {act : ConvActDesc} {P : Prop}
    (hEv : evalDagNode vEnv (.neConv inId outId inDims outDims 1 1 1 1 0 0 false weights bias? act 1 1 false) = some vEnv')
    (k : ∀ (t : Tensor UInt16 inDims) (effBias? : Option (Array UInt16)),
      lookupDagVal vEnv inId = some ⟨inDims, t⟩ → effectiveConvBias? outDims.c bias? act = some effBias? →
      vEnv' = (outId, ⟨outDims, fun ch r col =>
        let lane := (ch.val * 1 + r.val % 1) * 1 + col.val % 1
        act.eval (evalNeConvPixel inDims.h inDims.w (if false then 1 else inDims.c) 1 1 1 1 0 0 false
          (fun c y x => if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then t ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
          (fun _ ci tp => weights.getD ((lane * (if false then 1 else inDims.c) + ci) * (1 * 1) + tp) 0x0000)
          (fun _ => match effBias? with | none => 0x0000 | some b => b.getD lane 0x0000)
          ch.val (r.val / 1) (col.val / 1) false)⟩) :: vEnv → P) : P := by
  dsimp only [evalDagNode] at hEv
  cases hlu : lookupDagVal vEnv inId with
  | none => rw [hlu] at hEv; cases hEv
  | some dv =>
    rcases dv with ⟨d, t⟩; rw [hlu] at hEv
    cases hEff : effectiveConvBias? (outDims.c * (1 * 1)) bias? act with
    | none => rw [hEff] at hEv; cases hEv
    | some effBias? =>
      rw [hEff] at hEv; dsimp only at hEv; obtain ⟨rfl, hEv⟩ := option_dite_some hEv; cases hEv
      exact k t effBias? hlu (Nat.mul_one outDims.c ▸ hEff) rfl

theorem evalDagNode_neConvQuant1x1_elim {vEnv vEnv' : DagEnv} {inId outId : ValueId} {inDims outDims : TensorDims}
    {qWeights : QuantConvWeights} {bias? : Option (Array UInt16)} {act : ConvActDesc} {P : Prop}
    (hEv : evalDagNode vEnv (.neConvQuant inId outId inDims outDims 1 1 0 0 qWeights bias? act) = some vEnv')
    (k : ∀ (t : Tensor UInt16 inDims) (outT : Tensor UInt16 outDims),
      lookupDagVal vEnv inId = some ⟨inDims, t⟩ →
      evalNeConvQuantTensor inDims outDims 1 1 0 0 qWeights bias? act t = some outT →
      vEnv' = (outId, ⟨outDims, outT⟩) :: vEnv → P) : P := by
  dsimp only [evalDagNode] at hEv
  cases hlu : lookupDagVal vEnv inId with
  | none => rw [hlu] at hEv; cases hEv
  | some dv =>
    rcases dv with ⟨d, t⟩; rw [hlu] at hEv; dsimp only at hEv
    obtain ⟨rfl, hEv⟩ := option_dite_some hEv; dsimp only at hEv
    cases hEq : evalNeConvQuantTensor d outDims 1 1 0 0 qWeights bias? act t with
    | none => rw [hEq] at hEv; cases hEv
    | some outT => rw [hEq] at hEv; exact k t outT hlu hEq (Option.some.inj hEv).symm

private theorem evalDagNode_wStrip_neNorm
    {env0 : List (ValueId × TensorDims)} {vEnv1 vEnv2 vEnv1' : DagEnv} {wFull : Nat} {nd : DagAneNode}
    (hElig : checkWStripNodeEligible wFull nd = .ok ()) (hRel : WEnvNormRel env0 vEnv1 vEnv2)
    (hEv1 : evalDagNode vEnv1 nd = some vEnv1') :
    ∃ vEnv2', evalDagNode vEnv2 nd = some vEnv2' ∧ WEnvNormRel env0 vEnv1' vEnv2' := by
  rcases checkWStripNodeEligible_cases hElig with
    ⟨inId, outId, dims, op, rfl, _, _⟩ |
    ⟨xId, zId, outId, xDims, zDims, outDims, binOp, rev, rfl, _, _, _, _, _, _⟩ |
    ⟨inId, outId, inDims, outDims, weights, bias?, act, rfl, _, _, _⟩ |
    ⟨inId, outId, inDims, outDims, qWeights, bias?, act, rfl, _, _, _⟩
  · exact evalDagNode_unary_elim hEv1 fun t1 hlu1 hv1 => by
      subst hv1; obtain ⟨t2, hlu2, _, hEl⟩ := hRel inId dims t1 hlu1
      have hOutEq : (fun ch r col => evalDagUnaryOp op (t2 ch r col)) = (fun ch r col => evalDagUnaryOp op (t1 ch r col)) :=
        funext fun ch => funext fun r => funext fun col => (hEl ch r col).congr (evalDagUnaryOp op) (fun _ => evalDagUnaryOp_neNorm op)
      exact ⟨_, by dsimp only [evalDagNode]; rw [hlu2]; simp only [↓reduceDIte, hOutEq], hRel.cons_eq outId dims _⟩
  · exact evalDagNode_binary_elim hEv1 fun tx1 tz1 houtEq hb hluX1 hluZ1 hv1 => by
      subst hv1; obtain ⟨tx2, hluX2, _, hElX⟩ := hRel xId xDims tx1 hluX1
      obtain ⟨tz2, hluZ2, _, hElZ⟩ := hRel zId zDims tz1 hluZ1
      have hStep : ∀ (opM : Machine.BinaryOp) {u1 u2 v1 v2 : UInt16},
          NormRel16 u1 u2 → NormRel16 v1 v2 → peF16Binary opM u2 v2 = peF16Binary opM u1 v1 := fun opM _ _ _ _ hu hv =>
        (hu.congr (peF16Binary opM · _) (fun _ h => peF16Binary_neNorm_left opM _ h)).trans
          (hv.congr (peF16Binary opM _ ·) (fun _ h => peF16Binary_neNorm_right opM _ h))
      refine ⟨_, ?_, hRel.cons_eq outId outDims _⟩
      dsimp only [evalDagNode]; rw [hluX2, hluZ2]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl, houtEq⟩), dite_eq_left_of_eq_true (eq_true hb)]
      refine congrArg (fun f => some ((outId, ⟨outDims, f⟩) :: vEnv2)) (funext fun ch => funext fun r => funext fun col => ?_)
      dsimp only [Tensor.bget]; cases rev <;> exact hStep _ (by first | exact hElX _ _ _ | exact hElZ _ _ _) (by first | exact hElZ _ _ _ | exact hElX _ _ _)
  · exact evalDagNode_neConv1x1_elim hEv1 fun t1 effBias? hlu1 hEff hv1 => by
      subst hv1; obtain ⟨t2, hlu2, _, hEl⟩ := hRel inId inDims t1 hlu1
      refine ⟨_, ?_, hRel.cons_eq outId outDims _⟩
      dsimp only [evalDagNode]; rw [hlu2]; simp only [Nat.mul_one, hEff, ↓reduceDIte]
      refine congrArg (fun f => some ((outId, ⟨outDims, f⟩) :: vEnv2)) (funext fun ch => funext fun r => funext fun col => ?_)
      exact congrArg act.eval (evalNeConvPixel_neNorm (readTensor_normRel hEl) ch.val (r.val / 1) (col.val / 1))
  · exact evalDagNode_neConvQuant1x1_elim hEv1 fun t1 outT1 hlu1 hEq1 hv1 => by
      subst hv1; obtain ⟨t2, hlu2, _, hEl⟩ := hRel inId inDims t1 hlu1
      have hReadRel := readTensor_normRel hEl
      have hEq2 := evalNeConvQuantTensor_pointwise_eq (c := inDims.c) (h1 := inDims.h) (w1 := inDims.w) (h2 := inDims.h) (w2 := inDims.w)
        (fCh := id) (fRow := id) (fCol := id) (outT2 := outT1) (t2 := t2) (fun _ _ _ => rfl)
        (fun _ _ oc oy ox => evalNeConvPixel_neNorm hReadRel oc.val oy.val ox.val)
        (fun _ _ _ _ _ _ _ _ _ _ oc oy ox => evalNeConvQuantIntPixel_neNorm hReadRel oc.val oy.val ox.val) hEq1
      exact ⟨_, by dsimp only [evalDagNode]; rw [hlu2]; simp only [hEq2, ↓reduceDIte], hRel.cons_eq outId outDims outT1⟩

theorem evalDagNodes_wStrip_neNorm {env0 : List (ValueId × TensorDims)} {wFull : Nat}
    {vEnv1 vEnv2 vEnv1F : DagEnv} {nodes : List DagAneNode}
    (hElig : ∀ nd ∈ nodes, checkWStripNodeEligible wFull nd = .ok ())
    (hRel : WEnvNormRel env0 vEnv1 vEnv2)
    (hEv1 : evalDagNodes vEnv1 nodes = some vEnv1F) :
    ∃ vEnv2F, evalDagNodes vEnv2 nodes = some vEnv2F ∧ WEnvNormRel env0 vEnv1F vEnv2F := by
  simpa only [List.map_id] using
    evalDagNodes_rel_pres (f := id) (fun hE hR h => evalDagNode_wStrip_neNorm hE hR h) hElig hRel hEv1


end Vane.Proofs
