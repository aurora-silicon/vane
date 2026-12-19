module

public import Vane.Backend.ValidateWStripDag
public import Vane.Spec.CoreFp16Sem
public import Vane.Proofs.BackendDag.Core
import Vane.Proofs.BackendDag
import Vane.Proofs.BackendNeAct
import Vane.Proofs.BackendPe
import Vane.Proofs.Fp16Helpers
import Vane.Proofs.ProofHelpers
import Vane.Proofs.StripHelpers
import Vane.Proofs.WordLayout

public section

/-!
# Verified W/Sequence-Strip (`stripAxis == 3`) Multi-Output DAG Soundness Proof

Proves:
1. Non-NaN `neNorm` invariance (`neNorm_eq_of_not_nan`, `evalDagUnaryOp_neNorm`,
   `peF16Binary_neNorm_left`, `peF16Binary_neNorm_right`, `macProd_neNorm`,
   `evalDagNodes_wStrip_neNorm`): for every non-NaN fp16 input, `w_slice`'s `neNorm`
   normalization produces the exact same output tensor across all W-strip-eligible
   `DagAneNode`s (`unary`, non-broadcast `binary`, dense `1x1` `s=(1,1)` `pad=(0,0)` `neConv`).
2. Pointwise W-strip evaluation equivalence (`evalDagNodes_stripNodeW`).
3. `outputWStripSurfRegionAt` column-band & packed-slot disjointness preservation under
   `memRegionEquiv` (`outputWStrip_outside_slot`, `outputWStrip_outside_col`).
4. Strip-level and full-program soundness:
   - `validateWSliceTasks_sound`
   - `validateWStitchTasks_sound`
   - `validateWStripLoop_sound`
   - `validateWStripDagHwx_sound`
   - `validateWStripDagHwx_strict_extract`
-/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify
open Vane.Lut Vane.Pe Vane.Tiling Vane.IR Vane.Ane
open Vane.Backend.Cascade Vane.Backend.ValidatePe Vane.Backend.ValidateNeAct
open Vane.Backend.ValidateDag Vane.Backend.ValidateWStripDag
open Vane.Spec Vane.Spec.Machine Vane.Proofs Vane.Proofs.ProofHelpers

-- ============================================================================
-- 0. Compact Zero-Omega Arithmetic & Monadic Helpers
-- ============================================================================

private theorem mod64_of_two_mul_mod32 {n : Nat} (h : n % 32 = 0) : (2 * n) % 64 = 0 := by
  have hdm := Nat.div_add_mod n 32; rw [h, Nat.add_zero] at hdm
  rw [← hdm, ← Nat.mul_assoc, Nat.mul_comm 64]; exact Nat.mul_mod_left _ 64

private theorem lt_two_mul_of_div2_lt {x n : Nat} (h : x / 2 < n) : x < 2 * n := by
  rw [← Nat.div_add_mod x 2, Nat.mul_comm 2 (x / 2), Nat.mul_comm 2 n]
  exact mul_add_lt_mul h (Nat.mod_lt x Nat.two_pos)

private theorem add_succ_eq_succ_add (a b : Nat) : a + (b + 1) = (a + 1) + b := by
  rw [Nat.add_assoc, Nat.add_comm b 1, ← Nat.add_assoc]

private theorem ebind {α β : Type} {P : Prop} {m : Except String α} {f : α → Except String β} {r : β}
    (h : (m >>= f) = .ok r) (k : ∀ a, m = .ok a → f a = .ok r → P) : P := by
  cases hm : m with | error _ => rw [hm] at h; cases h | ok a => rw [hm] at h; exact k a hm h

private theorem ebind3 {α β γ δ : Type} {P : Prop} {m1 : Except String α} {m2 : α → Except String β}
    {m3 : α → β → Except String γ} {f : α → β → γ → Except String δ} {r : δ}
    (h : (m1 >>= fun a => m2 a >>= fun b => m3 a b >>= fun c => f a b c) = .ok r)
    (k : ∀ a b c, m1 = .ok a → m2 a = .ok b → m3 a b = .ok c → f a b c = .ok r → P) : P :=
  ebind h fun a h1 h => ebind h fun b h2 h => ebind h fun c h3 h => k a b c h1 h2 h3 h

private theorem ebind4 {α β γ δ ε : Type} {P : Prop} {m1 : Except String α} {m2 : α → Except String β}
    {m3 : α → β → Except String γ} {m4 : α → β → γ → Except String δ} {f : α → β → γ → δ → Except String ε} {r : ε}
    (h : (m1 >>= fun a => m2 a >>= fun b => m3 a b >>= fun c => m4 a b c >>= fun d => f a b c d) = .ok r)
    (k : ∀ a b c d, m1 = .ok a → m2 a = .ok b → m3 a b = .ok c → m4 a b c = .ok d → f a b c d = .ok r → P) : P :=
  ebind h fun a h1 h => ebind3 h fun b c d h2 h3 h4 h => k a b c d h1 h2 h3 h4 h

private theorem ebind5 {α β γ δ ε ζ : Type} {P : Prop} {m1 : Except String α} {m2 : α → Except String β}
    {m3 : α → β → Except String γ} {m4 : α → β → γ → Except String δ} {m5 : α → β → γ → δ → Except String ε}
    {f : α → β → γ → δ → ε → Except String ζ} {r : ζ}
    (h : (m1 >>= fun a => m2 a >>= fun b => m3 a b >>= fun c => m4 a b c >>= fun d => m5 a b c d >>= fun e => f a b c d e) = .ok r)
    (k : ∀ a b c d e, m1 = .ok a → m2 a = .ok b → m3 a b = .ok c → m4 a b c = .ok d → m5 a b c d = .ok e → f a b c d e = .ok r → P) : P :=
  ebind h fun a h1 h => ebind4 h fun b c d e h2 h3 h4 h5 h => k a b c d e h1 h2 h3 h4 h5 h

private theorem ite_prop_map_congr_then {p : Prop} [Decidable p] {α β : Type} (f : α → β) {a b c : α} (h : f a = f b) :
    f (if p then a else c) = f (if p then b else c) := by
  by_cases hp : p <;> simp only [hp, ↓reduceIte, h]

theorem bind_guard_ok_2 {β : Type} {c1 c2 : Bool} {m1 m2 : String} {k : Except String β} {r : β}
    (h : (guardOk c1 m1 >>= fun _ => guardOk c2 m2 >>= fun _ => k) = .ok r) :
    c1 = true ∧ c2 = true ∧ k = .ok r :=
  let p1 := bind_guard_ok h; let p2 := bind_guard_ok p1.2; ⟨p1.1, p2.1, p2.2⟩

theorem bind_guard_ok_4 {β : Type} {c1 c2 c3 c4 : Bool} {m1 m2 m3 m4 : String} {k : Except String β} {r : β}
    (h : (guardOk c1 m1 >>= fun _ => guardOk c2 m2 >>= fun _ => guardOk c3 m3 >>= fun _ => guardOk c4 m4 >>= fun _ => k) = .ok r) :
    c1 = true ∧ c2 = true ∧ c3 = true ∧ c4 = true ∧ k = .ok r :=
  let p1 := bind_guard_ok_2 h; let p2 := bind_guard_ok_2 p1.2.2; ⟨p1.1, p1.2.1, p2.1, p2.2.1, p2.2.2⟩

theorem alignUp64_add_mul64 (a b : Nat) (ha : a % 64 = 0) :
    alignUp (a + b) 64 = a + alignUp b 64 :=
  Nat.add_comm a b ▸ Nat.add_comm (alignUp b 64) a ▸ alignUp_add_dvd b a 64 ha

-- ============================================================================
-- 1. `packedOutOffset` Arithmetic & Disjointness Lemmas
-- ============================================================================

theorem packedOutOffset_go_shift (outs : Array DagAneOutput) (oi : Nat) :
    ∀ (rem j acc : Nat), rem = min oi outs.size - j →
      packedOutOffset.go outs oi j acc = acc + packedOutOffset.go outs oi j 0
  | 0, j, acc, hrem => by
    unfold packedOutOffset.go; simp only [Nat.not_lt.mpr (Nat.le_of_sub_eq_zero hrem.symm), ↓reduceDIte, Nat.add_zero]
  | r + 1, j, acc, hrem => by
    obtain ⟨hlt, hr⟩ := StripHelpers.sub_eq_succ_lt hrem; unfold packedOutOffset.go; simp only [hlt, ↓reduceDIte]
    have hjLt : j < outs.size := Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _)
    rw [packedOutOffset_go_shift outs oi r (j + 1) (acc + surfSpan (outs[j]'hjLt).dims) hr,
        packedOutOffset_go_shift outs oi r (j + 1) (0 + surfSpan (outs[j]'hjLt).dims) hr, Nat.zero_add, Nat.add_assoc]

theorem packedOutOffset_succ {outs : Array DagAneOutput} {oi : Nat} (hoi : oi < outs.size) :
    packedOutOffset outs (oi + 1) = packedOutOffset outs oi + surfSpan outs[oi].dims := by
  have hMin1 : min (oi + 1) outs.size = oi + 1 := Nat.min_eq_left hoi
  have hMin0 : min oi outs.size = oi := Nat.min_eq_left (Nat.le_of_lt hoi)
  have hGo : ∀ (rem j : Nat), rem = oi - j → j ≤ oi →
      packedOutOffset.go outs (oi + 1) j 0 = packedOutOffset.go outs oi j 0 + surfSpan (outs[oi]'hoi).dims := by
    intro rem; induction rem with
    | zero =>
      intro j hrem hj; obtain rfl : j = oi := Nat.le_antisymm hj (Nat.le_of_sub_eq_zero hrem.symm)
      conv => lhs; unfold packedOutOffset.go
      simp only [hMin1, Nat.lt_succ_self, ↓reduceDIte]
      conv => lhs; unfold packedOutOffset.go
      conv => rhs; arg 1; unfold packedOutOffset.go
      simp only [hMin1, hMin0, Nat.lt_irrefl, ↓reduceDIte]
    | succ r ih =>
      intro j hrem hj; obtain ⟨hlt, hr⟩ := StripHelpers.sub_eq_succ_lt hrem
      conv => lhs; unfold packedOutOffset.go
      conv => rhs; arg 1; unfold packedOutOffset.go
      simp only [hMin1, hMin0, Nat.lt_succ_of_lt hlt, hlt, ↓reduceDIte]
      rw [packedOutOffset_go_shift outs (oi + 1) (min (oi + 1) outs.size - (j + 1)) (j + 1) _ rfl,
          packedOutOffset_go_shift outs oi (min oi outs.size - (j + 1)) (j + 1) _ rfl, ih (j + 1) hr hlt]
      simp only [Nat.zero_add, Nat.add_assoc]
  exact hGo oi 0 (Nat.sub_zero oi).symm (Nat.zero_le _)

theorem packedOutOffset_mono {outs : Array DagAneOutput} {a b : Nat}
    (hab : a ≤ b) (hb : b ≤ outs.size) : packedOutOffset outs a ≤ packedOutOffset outs b := by
  induction b with
  | zero => rw [Nat.le_zero.mp hab]; exact Nat.le_refl _
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact Nat.le_refl _
    · rw [packedOutOffset_succ hb]
      exact Nat.le_trans (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_lt hb)) (Nat.le_add_right _ _)

theorem packedOutOffset_slot_le {outs : Array DagAneOutput} {oj oi : Nat}
    (hlt : oj < oi) (hoi : oi ≤ outs.size) :
    packedOutOffset outs oj + surfSpan (outs[oj]'(Nat.lt_of_lt_of_le hlt hoi)).dims ≤ packedOutOffset outs oi := by
  rw [← packedOutOffset_succ (Nat.lt_of_lt_of_le hlt hoi)]; exact packedOutOffset_mono hlt hoi

theorem surfOffset_lt_surfSpan {d : TensorDims} {ch r col : Nat}
    (hch : ch < d.c) (hr : r < d.h) (hcol : col < d.w) : surfOffset d ch r col < surfSpan d :=
  surfOffset_lt_span hch hr hcol

theorem packedOutOffset_outside_slot {outs : Array DagAneOutput} {j : Fin outs.size} {oi : Nat}
    (hOiLt : oi < outs.size) (hjNe : j.val ≠ oi)
    {ch : Fin (outs[j]'j.isLt).dims.c} {r : Fin (outs[j]'j.isLt).dims.h} {col : Fin (outs[j]'j.isLt).dims.w} :
    packedOutOffset outs j.val + surfOffset (outs[j]'j.isLt).dims ch.val r.val col.val < packedOutOffset outs oi ∨
    packedOutOffset outs oi + surfSpan (outs[oi]'hOiLt).dims ≤
      packedOutOffset outs j.val + surfOffset (outs[j]'j.isLt).dims ch.val r.val col.val := by
  have hOffLt := surfOffset_lt_surfSpan ch.isLt r.isLt col.isLt
  rcases Nat.lt_or_gt_of_ne hjNe with hjLt | hoiLt
  · exact Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hOffLt _)
      (packedOutOffset_slot_le (outs := outs) hjLt (Nat.le_of_lt hOiLt)))
  · exact Or.inr (Nat.le_trans (packedOutOffset_slot_le (outs := outs) hoiLt (Nat.le_of_lt j.isLt)) (Nat.le_add_right _ _))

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

private def NormRel16 (u1 u2 : UInt16) : Prop :=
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

private theorem checkWStripNodeEligible_cases {wFull : Nat} {nd : DagAneNode}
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

private def readTensorW {d : TensorDims} (t : Tensor UInt16 d) (ch y x : Nat) : UInt16 :=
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

private theorem evalDagNodes_rel_pres {R : DagEnv → DagEnv → Prop}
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
private def WEnvNormRel (env0 : List (ValueId × TensorDims)) (vEnv1 vEnv2 : DagEnv) : Prop :=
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

private theorem evalDagNode_unary_elim {vEnv vEnv' : DagEnv} {inId outId : ValueId} {dims : TensorDims} {op : DagNodeOp} {P : Prop}
    (hEv : evalDagNode vEnv (.unary inId outId dims op) = some vEnv')
    (k : ∀ (t : Tensor UInt16 dims), lookupDagVal vEnv inId = some ⟨dims, t⟩ →
      vEnv' = (outId, ⟨dims, fun ch r col => evalDagUnaryOp op (t ch r col)⟩) :: vEnv → P) : P := by
  dsimp only [evalDagNode] at hEv
  cases hlu : lookupDagVal vEnv inId with
  | none => rw [hlu] at hEv; cases hEv
  | some dv => rcases dv with ⟨d, t⟩; rw [hlu] at hEv; obtain ⟨rfl, hEv⟩ := option_dite_some hEv; cases hEv; exact k t hlu rfl

private theorem evalDagNode_binary_elim {vEnv vEnv' : DagEnv} {xId zId outId : ValueId}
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

private theorem evalDagNode_neConv1x1_elim {vEnv vEnv' : DagEnv} {inId outId : ValueId} {inDims outDims : TensorDims}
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

private theorem evalDagNode_neConvQuant1x1_elim {vEnv vEnv' : DagEnv} {inId outId : ValueId} {inDims outDims : TensorDims}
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

private theorem evalDagNodes_wStrip_neNorm {env0 : List (ValueId × TensorDims)} {wFull : Nat}
    {vEnv1 vEnv2 vEnv1F : DagEnv} {nodes : List DagAneNode}
    (hElig : ∀ nd ∈ nodes, checkWStripNodeEligible wFull nd = .ok ())
    (hRel : WEnvNormRel env0 vEnv1 vEnv2)
    (hEv1 : evalDagNodes vEnv1 nodes = some vEnv1F) :
    ∃ vEnv2F, evalDagNodes vEnv2 nodes = some vEnv2F ∧ WEnvNormRel env0 vEnv1F vEnv2F := by
  simpa only [List.map_id] using
    evalDagNodes_rel_pres (f := id) (fun hE hR h => evalDagNode_wStrip_neNorm hE hR h) hElig hRel hEv1

-- ============================================================================
-- 4. Pointwise W-Strip Evaluation Equivalence (`stripNodeW`)
-- ============================================================================

/-- Slice columns `[w0, w1)` out of a global fp16 tensor `t : Tensor UInt16 fullD`. -/
def sliceTensorW (fullD : TensorDims) (t : Tensor UInt16 fullD) (w0 w1 : Nat)
    (hW1 : w1 ≤ fullD.w) : Tensor UInt16 { fullD with w := w1 - w0 } :=
  fun ch r dx => t ch r ⟨w0 + dx.val, StripHelpers.add_lt_of_sub_lt dx.isLt hW1⟩

private theorem stripDimsW_of_full {wFull curW : Nat} {d : TensorDims} (h : d.w = wFull) :
    stripDimsW wFull curW d = { d with w := curW } := by
  unfold stripDimsW; rw [h, beq_self_eq_true]; rfl

private theorem stripDimsW_of_one {wFull curW : Nat} {d : TensorDims}
    (hNe1 : wFull ≠ 1) (h : d.w = 1) :
    stripDimsW wFull curW d = d := by
  unfold stripDimsW; rw [h, beq_eq_false_iff_ne.mpr (Ne.symm hNe1)]; rfl

private theorem stripDimsW_c (wFull curW : Nat) (d : TensorDims) :
    (stripDimsW wFull curW d).c = d.c := by
  unfold stripDimsW; split <;> rfl

private theorem stripDimsW_h (wFull curW : Nat) (d : TensorDims) :
    (stripDimsW wFull curW d).h = d.h := by
  unfold stripDimsW; split <;> rfl

private theorem stripDimsW_w_pos {wFull curW : Nat} {d : TensorDims}
    (hCurW : 0 < curW) (hW : d.w = wFull ∨ d.w = 1) (hNe1 : wFull ≠ 1) :
    0 < (stripDimsW wFull curW d).w := by
  rcases hW with hF | h1
  · rw [stripDimsW_of_full hF]; exact hCurW
  · rw [stripDimsW_of_one hNe1 h1, h1]; exact Nat.zero_lt_one

private theorem bcastDims_stripDimsW {wFull curW : Nat} {dx dz : TensorDims}
    (hGt1 : 1 < wFull) (hCurW : 0 < curW)
    (hWx : dx.w = wFull ∨ dx.w = 1) (hWz : dz.w = wFull ∨ dz.w = 1) :
    stripDimsW wFull curW (bcastDims dx dz) =
      bcastDims (stripDimsW wFull curW dx) (stripDimsW wFull curW dz) := by
  have hNe1 : wFull ≠ 1 := Nat.ne_of_gt hGt1
  have hGe1 : 1 ≤ wFull := Nat.le_of_lt hGt1
  rcases hWx with hxf | hx1 <;> rcases hWz with hzf | hz1
  · rw [stripDimsW_of_full hxf, stripDimsW_of_full hzf,
        stripDimsW_of_full (by simp only [bcastDims, hxf, hzf, Nat.max_self])]
    simp only [bcastDims, Nat.max_self]
  · rw [stripDimsW_of_full hxf, stripDimsW_of_one hNe1 hz1,
        stripDimsW_of_full (by simp only [bcastDims, hxf, hz1, Nat.max_eq_left hGe1])]
    simp only [bcastDims, hz1, Nat.max_eq_left hCurW]
  · rw [stripDimsW_of_one hNe1 hx1, stripDimsW_of_full hzf,
        stripDimsW_of_full (by simp only [bcastDims, hx1, hzf, Nat.max_eq_right hGe1])]
    simp only [bcastDims, hx1, Nat.max_eq_right hCurW]
  · rw [stripDimsW_of_one hNe1 hx1, stripDimsW_of_one hNe1 hz1,
        stripDimsW_of_one hNe1 (by simp only [bcastDims, hx1, hz1, Nat.max_self])]

private theorem bcastValid_stripDimsW {wFull curW : Nat} {d outD : TensorDims}
    (hGt1 : 1 < wFull) (hCurW : 0 < curW)
    (hWd : d.w = wFull ∨ d.w = 1)
    (hb : BcastValid d outD) :
    BcastValid (stripDimsW wFull curW d) (stripDimsW wFull curW outD) := by
  have hNe1 : wFull ≠ 1 := Nat.ne_of_gt hGt1
  rcases hb with ⟨hc, hh, _, hbc, hbh, hbw⟩
  refine ⟨by rw [stripDimsW_c]; exact hc, by rw [stripDimsW_h]; exact hh,
    stripDimsW_w_pos hCurW hWd hNe1,
    by rw [stripDimsW_c, stripDimsW_c]; exact hbc,
    by rw [stripDimsW_h, stripDimsW_h]; exact hbh, ?_⟩
  rcases hWd with hdf | hd1
  · rw [stripDimsW_of_full hdf]
    rcases hbw with h1 | hEq
    · exact absurd (hdf.symm.trans h1) hNe1
    · rw [stripDimsW_of_full (hEq.symm.trans hdf)]; exact Or.inr rfl
  · rw [stripDimsW_of_one hNe1 hd1]; exact Or.inl hd1

private def stripShapeEnvW (wFull curW : Nat) (sEnv : List (ValueId × TensorDims)) :
    List (ValueId × TensorDims) :=
  sEnv.map fun p => (p.1, stripDimsW wFull curW p.2)

private theorem lookupShape_stripShapeEnvW (wFull curW : Nat) (sEnv : List (ValueId × TensorDims))
    (v : ValueId) :
    lookupShape (stripShapeEnvW wFull curW sEnv) v =
      (lookupShape sEnv v).map (stripDimsW wFull curW) := by
  induction sEnv with
  | nil => rfl
  | cons p rest ih =>
    unfold stripShapeEnvW; simp only [List.map_cons, lookupShape]
    by_cases hEq : p.1 == v
    · simp only [hEq, ↓reduceIte, Option.map_some]
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact ih

private theorem dagNodeValid_stripNodeW {sEnv : List (ValueId × TensorDims)}
    {wFull curW : Nat} {nd : DagAneNode}
    (hGt1 : 1 < wFull) (hCurW : 0 < curW) (hNdV : nd.Valid sEnv)
    (hElig : checkWStripNodeEligible wFull nd = .ok ()) :
    (stripNodeW wFull curW nd).Valid (stripShapeEnvW wFull curW sEnv) := by
  have hNe1 : wFull ≠ 1 := Nat.ne_of_gt hGt1
  rcases checkWStripNodeEligible_cases hElig with
    ⟨_, _, dims, _, rfl, _, hDw⟩ |
    ⟨_, _, _, xDims, zDims, outDims, _, _, rfl, _, hXw, _, hZw, _, hOw⟩ |
    ⟨_, _, inDims, outDims, _, _, _, rfl, _, _, hWs⟩ |
    ⟨_, _, inDims, outDims, _, _, _, rfl, _, _, hWs⟩
  · rcases hNdV with ⟨hc0, hh0, _, hFresh, hIn, hOpV⟩
    exact ⟨by rw [stripDimsW_c]; exact hc0, by rw [stripDimsW_h]; exact hh0,
      stripDimsW_w_pos hCurW hDw hNe1,
      by simp only [lookupShape_stripShapeEnvW, hFresh, Option.map_none],
      by simp only [lookupShape_stripShapeEnvW, hIn, Option.map_some], hOpV⟩
  · rcases hNdV with ⟨hc0, hh0, _, hFresh, hX, hZ, hBcast, hBx, hBz⟩
    exact ⟨by rw [stripDimsW_c]; exact hc0, by rw [stripDimsW_h]; exact hh0,
      stripDimsW_w_pos hCurW hOw hNe1,
      by simp only [lookupShape_stripShapeEnvW, hFresh, Option.map_none],
      by simp only [lookupShape_stripShapeEnvW, hX, Option.map_some],
      by simp only [lookupShape_stripShapeEnvW, hZ, Option.map_some],
      hBcast ▸ bcastDims_stripDimsW hGt1 hCurW hXw hZw,
      bcastValid_stripDimsW hGt1 hCurW hXw hBx,
      bcastValid_stripDimsW hGt1 hCurW hZw hBz⟩
  · rcases hNdV with ⟨hc0, hh0, _, hFresh, hIn, hic0, hih0, _, hkh1, hkh16, hkw1, hkw8,
      hsy, hsx, hhx, hvy, _, _, hpt, hpl, hDwC, _, _, hwSz, hbSz, hActV, hEff⟩
    have hInW : inDims.w = wFull ∨ inDims.w = 1 := hWs.imp And.left And.left
    have hOutW : outDims.w = wFull ∨ outDims.w = 1 := hWs.imp And.right And.right
    exact ⟨by rw [stripDimsW_c]; exact hc0, by rw [stripDimsW_h]; exact hh0,
      stripDimsW_w_pos hCurW hOutW hNe1,
      by simp only [lookupShape_stripShapeEnvW, hFresh, Option.map_none],
      by simp only [lookupShape_stripShapeEnvW, hIn, Option.map_some],
      by rw [stripDimsW_c]; exact hic0, by rw [stripDimsW_h]; exact hih0,
      stripDimsW_w_pos hCurW hInW hNe1,
      hkh1, hkh16, hkw1, hkw8, hsy, hsx, hhx, hvy, Nat.mod_one _, Nat.mod_one _, hpt, hpl,
      by rw [stripDimsW_c, stripDimsW_c]; exact hDwC,
      (fun hc => by cases hc), (fun hc => by cases hc),
      by rw [stripDimsW_c, stripDimsW_c]; exact hwSz,
      by rw [stripDimsW_c]; exact hbSz, hActV, by rw [stripDimsW_c]; exact hEff⟩
  · rcases hNdV with ⟨hc0, hh0, _, hFresh, hIn, hic0, hih0, _, hK, hPt, hPl, hQW, hBiasOk, hActV, hActQ⟩
    have hInW : inDims.w = wFull ∨ inDims.w = 1 := hWs.imp And.left And.left
    have hOutW : outDims.w = wFull ∨ outDims.w = 1 := hWs.imp And.right And.right
    exact ⟨by rw [stripDimsW_c]; exact hc0, by rw [stripDimsW_h]; exact hh0,
      stripDimsW_w_pos hCurW hOutW hNe1,
      by simp only [lookupShape_stripShapeEnvW, hFresh, Option.map_none],
      by simp only [lookupShape_stripShapeEnvW, hIn, Option.map_some],
      by rw [stripDimsW_c]; exact hic0, by rw [stripDimsW_h]; exact hih0,
      stripDimsW_w_pos hCurW hInW hNe1,
      hK, hPt, hPl, by rw [stripDimsW_c, stripDimsW_c]; exact hQW,
      by rw [stripDimsW_c]; exact hBiasOk, hActV, hActQ⟩

private theorem dagNodesValid_stripNodeW {wFull curW : Nat} (hGt1 : 1 < wFull) (hCurW : 0 < curW) :
    ∀ {sEnv sEnvOut : List (ValueId × TensorDims)} {nodes : List DagAneNode},
      DagNodesValid sEnv nodes sEnvOut →
      (∀ nd ∈ nodes, checkWStripNodeEligible wFull nd = .ok ()) →
      DagNodesValid (stripShapeEnvW wFull curW sEnv) (nodes.map (stripNodeW wFull curW))
        (stripShapeEnvW wFull curW sEnvOut)
  | _, _, [], hV, _ => by subst hV; rfl
  | _, _, nd :: rest, ⟨hNdV, hRestV⟩, hEligAll => by
    have hEligNd := hEligAll nd (List.mem_cons_self ..)
    obtain ⟨hOutId, hOutDims⟩ : (stripNodeW wFull curW nd).outId = nd.outId ∧
        (stripNodeW wFull curW nd).outDims = stripDimsW wFull curW nd.outDims := by
      rcases checkWStripNodeEligible_cases hEligNd with
        ⟨_, _, _, _, rfl, _, _⟩ | ⟨_, _, _, _, _, _, _, _, rfl, _, _, _, _, _, _⟩ |
        ⟨_, _, _, _, _, _, _, rfl, _, _, _⟩ | ⟨_, _, _, _, _, _, _, rfl, _, _, _⟩ <;> exact ⟨rfl, rfl⟩
    refine ⟨dagNodeValid_stripNodeW hGt1 hCurW hNdV hEligNd, ?_⟩
    rw [hOutId, hOutDims]
    exact dagNodesValid_stripNodeW hGt1 hCurW hRestV (fun x hx => hEligAll x (List.mem_cons_of_mem _ hx))

/-- Invariant relating full-width `vEnvFull` and W-sliced `vEnvStrip` on column band `[w0, w1)`:
    full-width (`w = wFull`) tensors are W-sliced to `[w0, w1)`, while W-broadcast (`w = 1`)
    tensors are identical. -/
private def WEnvSliceMatch (wFull w0 w1 : Nat) (hW1 : w1 ≤ wFull) (vEnvFull vEnvStrip : DagEnv) : Prop :=
  ∀ v d tFull, lookupDagVal vEnvFull v = some ⟨d, tFull⟩ →
    d.h = 1 ∧
    ((∃ hW : d.w = wFull,
        lookupDagVal vEnvStrip v =
          some ⟨{ d with w := w1 - w0 }, sliceTensorW d tFull w0 w1 (hW.symm ▸ hW1)⟩) ∨
     (d.w = 1 ∧ lookupDagVal vEnvStrip v = some ⟨d, tFull⟩))

private theorem WEnvSliceMatch.cons_full {wFull w0 w1 : Nat} {hW1 : w1 ≤ wFull}
    {vEnvFull vEnvStrip : DagEnv} (hMatch : WEnvSliceMatch wFull w0 w1 hW1 vEnvFull vEnvStrip)
    (outId : ValueId) {outDims : TensorDims} (hOutH : outDims.h = 1) (hOutW : outDims.w = wFull)
    (outT : Tensor UInt16 outDims) :
    WEnvSliceMatch wFull w0 w1 hW1
      ((outId, ⟨outDims, outT⟩) :: vEnvFull)
      ((outId, ⟨{ outDims with w := w1 - w0 }, sliceTensorW outDims outT w0 w1 (hOutW.symm ▸ hW1)⟩) :: vEnvStrip) := by
  intro v dv1 tv1 hlv1; unfold lookupDagVal at hlv1 ⊢
  by_cases hk : outId == v
  · simp only [hk, ↓reduceIte, Option.some.injEq] at hlv1 ⊢; cases hlv1; exact ⟨hOutH, Or.inl ⟨hOutW, rfl⟩⟩
  · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hlv1 ⊢; exact hMatch v dv1 tv1 hlv1

private theorem WEnvSliceMatch.cons_one {wFull w0 w1 : Nat} {hW1 : w1 ≤ wFull}
    {vEnvFull vEnvStrip : DagEnv} (hMatch : WEnvSliceMatch wFull w0 w1 hW1 vEnvFull vEnvStrip)
    (outId : ValueId) {outDims : TensorDims} (hOutH : outDims.h = 1) (hOutW : outDims.w = 1)
    (outT : Tensor UInt16 outDims) :
    WEnvSliceMatch wFull w0 w1 hW1
      ((outId, ⟨outDims, outT⟩) :: vEnvFull)
      ((outId, ⟨outDims, outT⟩) :: vEnvStrip) := by
  intro v dv1 tv1 hlv1; unfold lookupDagVal at hlv1 ⊢
  by_cases hk : outId == v
  · simp only [hk, ↓reduceIte, Option.some.injEq] at hlv1 ⊢; cases hlv1; exact ⟨hOutH, Or.inr ⟨hOutW, rfl⟩⟩
  · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hlv1 ⊢; exact hMatch v dv1 tv1 hlv1

private theorem bcastIdx_of_lt {n i : Nat} (h : i < n) : bcastIdx n i = i := by
  unfold bcastIdx
  by_cases h1 : (n == 1) = true
  · rw [ite_eq_left h1]; exact (Nat.lt_one_iff.mp (beq_iff_eq.mp h1 ▸ h)).symm
  · exact ite_eq_right h1

private theorem bcastIdx_one (i : Nat) : bcastIdx 1 i = 0 := rfl

private theorem wEnvSliceMatch_lookup_full {wFull w0 w1 : Nat} {hW1 : w1 ≤ wFull}
    {vEnvFull vEnvStrip : DagEnv} {v : ValueId} {d : TensorDims} {t : Tensor UInt16 d}
    (hGt1 : 1 < wFull) (hW : d.w = wFull)
    (hMatch : WEnvSliceMatch wFull w0 w1 hW1 vEnvFull vEnvStrip)
    (hlu : lookupDagVal vEnvFull v = some ⟨d, t⟩) :
    lookupDagVal vEnvStrip v =
      some ⟨{ d with w := w1 - w0 }, sliceTensorW d t w0 w1 (hW.symm ▸ hW1)⟩ := by
  rcases (hMatch v d t hlu).2 with ⟨_, hS⟩ | ⟨h1, _⟩
  · exact hS
  · exact absurd (hW.symm.trans h1) (Nat.ne_of_gt hGt1)

private theorem wEnvSliceMatch_lookup_one {wFull w0 w1 : Nat} {hW1 : w1 ≤ wFull}
    {vEnvFull vEnvStrip : DagEnv} {v : ValueId} {d : TensorDims} {t : Tensor UInt16 d}
    (hGt1 : 1 < wFull) (hW : d.w = 1)
    (hMatch : WEnvSliceMatch wFull w0 w1 hW1 vEnvFull vEnvStrip)
    (hlu : lookupDagVal vEnvFull v = some ⟨d, t⟩) :
    lookupDagVal vEnvStrip v = some ⟨d, t⟩ := by
  rcases (hMatch v d t hlu).2 with ⟨hF, _⟩ | ⟨_, hS⟩
  · exact absurd (hF.symm.trans hW) (Nat.ne_of_gt hGt1)
  · exact hS

private theorem stripW_neConv1x1_eval_eq
    {inDims : TensorDims} {w0 w1 : Nat} (t : Tensor UInt16 inDims)
    {weightAt : Nat → Nat → Nat → UInt16} {biasAt : Nat → UInt16}
    (hW1 : w1 ≤ inDims.w) (oc oy dx : Nat) (hdx : dx < w1 - w0) :
    evalNeConvPixel inDims.h (w1 - w0) inDims.c 1 1 1 1 0 0 false
      (readTensorW (sliceTensorW inDims t w0 w1 hW1)) weightAt biasAt oc oy dx =
    evalNeConvPixel inDims.h inDims.w inDims.c 1 1 1 1 0 0 false
      (readTensorW t) weightAt biasAt oc oy (w0 + dx) := by
  have hwdx : w0 + dx < inDims.w := StripHelpers.add_lt_of_sub_lt hdx hW1
  unfold evalNeConvPixel; dsimp only; apply congrArg q15ToFp16
  apply list_foldl_congr; intro _ ci _
  apply array_foldl_congr; intro _ tpOpt htpMem
  cases tpOpt with
  | none => rfl
  | some tp =>
    rcases convPhaseTapSlots_mem_lt htpMem with ⟨hky, _, _⟩
    have htp0 : tp = 0 := Nat.lt_one_iff.mp (Nat.div_one tp ▸ hky)
    subst htp0; dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_one, Nat.zero_div, Nat.zero_mod,
      Nat.add_zero, Int.ofNat_zero, Int.sub_zero, Int.toNat_natCast, Int.natCast_nonneg, true_and,
      Int.ofNat_lt, hdx, hwdx, and_true]
    by_cases hy : oy < inDims.h
    · simp only [hy, ↓reduceIte, readTensorW, sliceTensorW]
      by_cases hch : ci < inDims.c
      · simp only [hch, hdx, hwdx, and_self, ↓reduceDIte]
      · simp only [hch, false_and, ↓reduceDIte]
    · simp only [hy, ↓reduceIte]

private theorem stripW_neConvQuantInt1x1_eval_eq
    {inDims : TensorDims} {w0 w1 : Nat}
    {wKind : UInt32} {hasZP biasInKernel : Bool} {scalePexp biasShift : Nat} {relu : Bool}
    (t : Tensor UInt16 inDims) {codeAt : Nat → Nat → Nat → UInt8}
    {zpAt : Nat → UInt8} {scAt biasAt : Nat → UInt16}
    (hW1 : w1 ≤ inDims.w) (oc oy dx : Nat) (hdx : dx < w1 - w0) :
    evalNeConvQuantIntPixel inDims.h (w1 - w0) inDims.c 1 1 0 0
      wKind hasZP biasInKernel scalePexp biasShift relu
      (readTensorW (sliceTensorW inDims t w0 w1 hW1)) codeAt zpAt scAt biasAt oc oy dx =
    evalNeConvQuantIntPixel inDims.h inDims.w inDims.c 1 1 0 0
      wKind hasZP biasInKernel scalePexp biasShift relu
      (readTensorW t) codeAt zpAt scAt biasAt oc oy (w0 + dx) := by
  have hwdx : w0 + dx < inDims.w := StripHelpers.add_lt_of_sub_lt hdx hW1
  apply evalNeConvQuantIntPixel_congr (fun _ => rfl) rfl
  · intro ky hky kx hkx
    rw [Nat.lt_one_iff.mp hky, Nat.lt_one_iff.mp hkx]
    simp only [Nat.add_zero, Int.ofNat_zero, Int.sub_zero, Int.natCast_nonneg, Int.ofNat_lt,
      true_and, hdx, hwdx, and_true]
  · intro ci hci ky hky kx hkx h1 _
    rw [Nat.lt_one_iff.mp hky, Nat.lt_one_iff.mp hkx] at h1 ⊢
    simp only [Nat.add_zero, Int.ofNat_zero, Int.sub_zero, Int.natCast_nonneg, Int.ofNat_lt, true_and] at h1
    have hReadEq : readTensorW (sliceTensorW inDims t w0 w1 hW1) ci
        (((oy + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat (((dx + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat =
      readTensorW t ci
        (((oy + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat ((((w0 + dx) + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat := by
      simp only [Nat.add_zero, Int.ofNat_zero, Int.sub_zero, Int.toNat_natCast,
        readTensorW, sliceTensorW, hci, h1.1, hdx, hwdx, and_self, ↓reduceDIte]
    rw [hReadEq]

private theorem bget_strip_full {wFull w0 w1 : Nat} {vEnvFull vEnvStrip : DagEnv}
    {v : ValueId} {d outDims : TensorDims} {t : Tensor UInt16 d}
    (hGt1 : 1 < wFull) (hW1 : w1 ≤ wFull) (hOutW : outDims.w = wFull)
    (hDw : d.w = wFull ∨ d.w = 1) (hbF : BcastValid d outDims)
    (hMatch : WEnvSliceMatch wFull w0 w1 hW1 vEnvFull vEnvStrip)
    (hlu : lookupDagVal vEnvFull v = some ⟨d, t⟩) :
    ∃ tS : Tensor UInt16 (stripDimsW wFull (w1 - w0) d),
      lookupDagVal vEnvStrip v = some ⟨stripDimsW wFull (w1 - w0) d, tS⟩ ∧
      ∀ (hbS : BcastValid (stripDimsW wFull (w1 - w0) d) { outDims with w := w1 - w0 })
        (ch : Fin outDims.c) (r : Fin outDims.h) (dx : Fin (w1 - w0)),
        tS.bget hbS ch r dx =
          t.bget hbF ch r ⟨w0 + dx.val, StripHelpers.add_lt_of_sub_lt dx.isLt (hOutW.symm ▸ hW1)⟩ := by
  have hNe1 : wFull ≠ 1 := Nat.ne_of_gt hGt1
  rcases hDw with hF | h1
  · have hSD : stripDimsW wFull (w1 - w0) d = { d with w := w1 - w0 } := stripDimsW_of_full hF
    have hluS := wEnvSliceMatch_lookup_full hGt1 hF hMatch hlu
    rw [hSD]
    refine ⟨sliceTensorW d t w0 w1 (hF.symm ▸ hW1), hluS, fun hbS ch r dx => ?_⟩
    unfold Tensor.bget sliceTensorW; apply congrArg (t _ _); apply Fin.ext; dsimp only
    rw [bcastIdx_of_lt dx.isLt, bcastIdx_of_lt (hF.symm ▸ StripHelpers.add_lt_of_sub_lt dx.isLt (hOutW.symm ▸ hW1))]
  · have hSD : stripDimsW wFull (w1 - w0) d = d := stripDimsW_of_one hNe1 h1
    have hluS := wEnvSliceMatch_lookup_one hGt1 h1 hMatch hlu
    rw [hSD]
    refine ⟨t, hluS, fun hbS ch r dx => ?_⟩
    unfold Tensor.bget; apply congrArg (t _ _); apply Fin.ext; dsimp only
    rw [h1, bcastIdx_one, bcastIdx_one]

private theorem evalDagNode_stripNodeW
    {wFull w0 w1 : Nat} (hGt1 : 1 < wFull) (hW01 : w0 < w1) (hW1 : w1 ≤ wFull)
    {vEnvFull vEnvStrip vEnvFull' : DagEnv} {nd : DagAneNode}
    (hElig : checkWStripNodeEligible wFull nd = .ok ())
    (hMatch : WEnvSliceMatch wFull w0 w1 hW1 vEnvFull vEnvStrip)
    (hEvFull : evalDagNode vEnvFull nd = some vEnvFull') :
    ∃ vEnvStrip', evalDagNode vEnvStrip (stripNodeW wFull (w1 - w0) nd) = some vEnvStrip' ∧
      WEnvSliceMatch wFull w0 w1 hW1 vEnvFull' vEnvStrip' := by
  have hNe1 : wFull ≠ 1 := Nat.ne_of_gt hGt1
  have hCurW : 0 < w1 - w0 := Nat.sub_pos_of_lt hW01
  rcases checkWStripNodeEligible_cases hElig with
    ⟨inId, outId, dims, op, rfl, hH1, hDw⟩ |
    ⟨xId, zId, outId, xDims, zDims, outDims, binOp, rev, rfl, _, hXw, _, hZw, hOutH, hOutW⟩ |
    ⟨inId, outId, inDims, outDims, weights, bias?, act, rfl, _, hOutH, hWs⟩ |
    ⟨inId, outId, inDims, outDims, qWeights, bias?, act, rfl, _, hOutH, hWs⟩
  · exact evalDagNode_unary_elim hEvFull fun t hlu hv => by
      subst hv
      rcases hDw with hWF | hW1d
      · have hluS := wEnvSliceMatch_lookup_full hGt1 hWF hMatch hlu
        exact ⟨_, by dsimp only [stripNodeW, evalDagNode]; rw [stripDimsW_of_full hWF, hluS]; simp only [↓reduceDIte]; rfl,
          hMatch.cons_full outId hH1 hWF _⟩
      · have hluS := wEnvSliceMatch_lookup_one hGt1 hW1d hMatch hlu
        exact ⟨_, by dsimp only [stripNodeW, evalDagNode]; rw [stripDimsW_of_one hNe1 hW1d, hluS]; simp only [↓reduceDIte],
          hMatch.cons_one outId hH1 hW1d _⟩
  · exact evalDagNode_binary_elim hEvFull fun tx tz hBcast hb hluX hluZ hv => by
      subst hv
      rcases hOutW with hOWF | hOW1
      · obtain ⟨txS, hluXS, hBgetX⟩ := bget_strip_full hGt1 hW1 hOWF hXw hb.1 hMatch hluX
        obtain ⟨tzS, hluZS, hBgetZ⟩ := bget_strip_full hGt1 hW1 hOWF hZw hb.2 hMatch hluZ
        have hOutSD : stripDimsW wFull (w1 - w0) outDims = { outDims with w := w1 - w0 } :=
          stripDimsW_of_full hOWF
        have hBcastS : { outDims with w := w1 - w0 } =
            bcastDims (stripDimsW wFull (w1 - w0) xDims) (stripDimsW wFull (w1 - w0) zDims) := by
          rw [← hOutSD, hBcast]; exact bcastDims_stripDimsW hGt1 hCurW hXw hZw
        have hBxS : BcastValid (stripDimsW wFull (w1 - w0) xDims) { outDims with w := w1 - w0 } :=
          hOutSD ▸ bcastValid_stripDimsW hGt1 hCurW hXw hb.1
        have hBzS : BcastValid (stripDimsW wFull (w1 - w0) zDims) { outDims with w := w1 - w0 } :=
          hOutSD ▸ bcastValid_stripDimsW hGt1 hCurW hZw hb.2
        refine ⟨_, ?_, hMatch.cons_full outId hOutH hOWF _⟩
        dsimp only [stripNodeW, evalDagNode]; rw [hOutSD, hluXS, hluZS]; dsimp only
        rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl, hBcastS⟩),
            dite_eq_left_of_eq_true (eq_true ⟨hBxS, hBzS⟩)]
        refine congrArg (fun f => some ((outId, ⟨{ outDims with w := w1 - w0 }, f⟩) :: vEnvStrip)) ?_
        funext ch r dx; dsimp only [sliceTensorW]; rw [hBgetX hBxS ch r dx, hBgetZ hBzS ch r dx]
      · have hXW1 : xDims.w = 1 := hb.1.2.2.2.2.2.elim id (·.trans hOW1)
        have hZW1 : zDims.w = 1 := hb.2.2.2.2.2.2.elim id (·.trans hOW1)
        have hluXS := wEnvSliceMatch_lookup_one hGt1 hXW1 hMatch hluX
        have hluZS := wEnvSliceMatch_lookup_one hGt1 hZW1 hMatch hluZ
        refine ⟨_, ?_, hMatch.cons_one outId hOutH hOW1 _⟩
        dsimp only [stripNodeW, evalDagNode]
        rw [stripDimsW_of_one hNe1 hXW1, stripDimsW_of_one hNe1 hZW1, stripDimsW_of_one hNe1 hOW1,
            hluXS, hluZS]; dsimp only
        rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl, hBcast⟩),
            dite_eq_left_of_eq_true (eq_true hb)]
  · exact evalDagNode_neConv1x1_elim hEvFull fun t effBias? hlu hEff hv => by
      subst hv
      rcases hWs with ⟨hInW, hOutW⟩ | ⟨hInW1, hOutW1⟩
      · have hluS := wEnvSliceMatch_lookup_full hGt1 hInW hMatch hlu
        refine ⟨_, ?_, hMatch.cons_full outId hOutH hOutW _⟩
        dsimp only [stripNodeW, evalDagNode]
        rw [stripDimsW_of_full hInW, stripDimsW_of_full hOutW, hluS]; simp only [Nat.mul_one, hEff, ↓reduceDIte]
        refine congrArg (fun f => some ((outId, ⟨{ outDims with w := w1 - w0 }, f⟩) :: vEnvStrip)) ?_
        funext ch r dx; dsimp only [sliceTensorW]; simp only [Nat.div_one, Nat.mod_one, Nat.add_zero]
        exact congrArg act.eval (stripW_neConv1x1_eval_eq t (hInW.symm ▸ hW1) ch.val r.val dx.val dx.isLt)
      · have hluS := wEnvSliceMatch_lookup_one hGt1 hInW1 hMatch hlu
        refine ⟨_, ?_, hMatch.cons_one outId hOutH hOutW1 _⟩
        dsimp only [stripNodeW, evalDagNode]
        rw [stripDimsW_of_one hNe1 hInW1, stripDimsW_of_one hNe1 hOutW1, hluS]
        simp only [Nat.mul_one, hEff, ↓reduceDIte]; rfl
  · exact evalDagNode_neConvQuant1x1_elim hEvFull fun t outTFull hlu hEqFull hv => by
      subst hv
      rcases hWs with ⟨hInW, hOutW⟩ | ⟨hInW1, hOutW1⟩
      · have hluS := wEnvSliceMatch_lookup_full hGt1 hInW hMatch hlu
        have hW1In : w1 ≤ inDims.w := hInW.symm ▸ hW1
        have hW1Out : w1 ≤ outDims.w := hOutW.symm ▸ hW1
        have hEqStrip := evalNeConvQuantTensor_pointwise_eq (c := inDims.c) (h1 := inDims.h) (w1 := inDims.w)
          (h2 := inDims.h) (w2 := w1 - w0) (outD1 := outDims) (outD2 := { outDims with w := w1 - w0 })
          (fCh := id) (fRow := id) (fCol := fun dx => ⟨w0 + dx.val, StripHelpers.add_lt_of_sub_lt dx.isLt hW1Out⟩)
          (outT2 := sliceTensorW outDims outTFull w0 w1 hW1Out) (t2 := sliceTensorW inDims t w0 w1 hW1In)
          (fun _ _ _ => rfl)
          (fun _ _ oc oy ox => stripW_neConv1x1_eval_eq t hW1In oc.val oy.val ox.val ox.isLt)
          (fun _ _ _ _ _ _ _ _ _ _ oc oy ox => stripW_neConvQuantInt1x1_eval_eq t hW1In oc.val oy.val ox.val ox.isLt)
          hEqFull
        exact ⟨_, by dsimp only [stripNodeW, evalDagNode]; rw [stripDimsW_of_full hInW, stripDimsW_of_full hOutW, hluS]; simp only [hEqStrip, ↓reduceDIte],
          hMatch.cons_full outId hOutH hOutW outTFull⟩
      · have hluS := wEnvSliceMatch_lookup_one hGt1 hInW1 hMatch hlu
        exact ⟨_, by dsimp only [stripNodeW, evalDagNode]; rw [stripDimsW_of_one hNe1 hInW1, stripDimsW_of_one hNe1 hOutW1, hluS]; simp only [hEqFull, ↓reduceDIte],
          hMatch.cons_one outId hOutH hOutW1 outTFull⟩

private theorem evalDagNodes_stripNodeW
    {wFull w0 w1 : Nat} (hGt1 : 1 < wFull) (hW01 : w0 < w1) (hW1 : w1 ≤ wFull)
    {vEnvFull vEnvStrip vEnvFullF : DagEnv} {nodes : List DagAneNode}
    (hElig : ∀ nd ∈ nodes, checkWStripNodeEligible wFull nd = .ok ())
    (hMatch : WEnvSliceMatch wFull w0 w1 hW1 vEnvFull vEnvStrip)
    (hEv : evalDagNodes vEnvFull nodes = some vEnvFullF) :
    ∃ vEnvStripF, evalDagNodes vEnvStrip (nodes.map (stripNodeW wFull (w1 - w0))) = some vEnvStripF ∧
      WEnvSliceMatch wFull w0 w1 hW1 vEnvFullF vEnvStripF :=
  evalDagNodes_rel_pres (fun hE hM h => evalDagNode_stripNodeW hGt1 hW01 hW1 hE hM h) hElig hMatch hEv

-- ============================================================================
-- 5. `outputWStripSurfRegionAt` Column-Band & Packed-Slot Preservation
-- ============================================================================

private theorem alignUp64_wStrip_le {d : TensorDims} {w0 w1 : Nat}
    (hw032 : w0 % 32 = 0) (hw01 : w0 ≤ w1) (hw1 : w1 ≤ d.w) :
    2 * w0 + alignUp (2 * (w1 - w0)) 64 ≤ surfRow d := by
  rw [← alignUp64_add_mul64 (2 * w0) (2 * (w1 - w0)) (mod64_of_two_mul_mod32 hw032),
      ← Nat.mul_add, Nat.add_sub_of_le hw01]
  exact alignUp_mono (Nat.mul_le_mul_left 2 hw1)

private theorem outputWStrip_extent_bound
    {out0 : ValidatedSurface} {d : TensorDims} {dst : MemRegion} {slotOff w0 w1 : Nat}
    (hH1 : d.h = 1) (hcPos : 0 < d.c)
    (hw032 : w0 % 32 = 0) (hw01 : w0 < w1) (hw1 : w1 ≤ d.w)
    (hEquiv : memRegionEquiv { d with w := w1 - w0 } dst (outputWStripSurfRegionAt out0 d slotOff w0) = true) :
    dst.port.base = slotOff + 2 * w0 ∧ dst.port.layout = .chw ∧
    (d.c > 1 → dst.port.chanStride = surfRow d) ∧
    dst.port.base + dst.port.extent d.c 1 (w1 - w0) ≤ slotOff + surfSpan d := by
  rcases memRegionEquiv_elim hEquiv with ⟨_, hLay, hBase, _, hChan⟩
  dsimp only [outputWStripSurfRegionAt] at hLay hBase hChan
  have hPlaneEq : surfPlane d = surfRow d := by unfold surfPlane; rw [hH1, Nat.one_mul]
  have hSpanEq : surfSpan d = d.c * surfRow d := by unfold surfSpan; rw [hPlaneEq]
  have hSumAlign := alignUp64_wStrip_le hw032 (Nat.le_of_lt hw01) hw1
  have hChanGt1 : d.c > 1 → dst.port.chanStride = surfRow d := fun hc1 =>
    (hChan.resolve_left (Nat.ne_of_gt hc1)).trans hPlaneEq
  refine ⟨hBase, hLay, hChanGt1, ?_⟩
  unfold MemPort.extent; rw [hLay, hBase]; dsimp only; simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero]
  by_cases hc1 : d.c = 1
  · rw [hSpanEq, hc1]; simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.one_mul, Nat.add_assoc]
    exact Nat.add_le_add_left hSumAlign slotOff
  · have hMulDvd : ((d.c - 1) * surfRow d) % 64 = 0 := mul_mod_zero_of_right (alignUp64_dvd _)
    rw [hChanGt1 (Nat.lt_of_le_of_ne hcPos (Ne.symm hc1)), hSpanEq,
        Nat.add_comm (2 * (w1 - w0)), alignUp64_add_mul64 _ _ hMulDvd,
        ← pred_mul_add hcPos, Nat.add_assoc, Nat.add_left_comm (2 * w0), ← Nat.add_assoc, Nat.add_assoc slotOff]
    exact Nat.add_le_add_left (Nat.add_le_add_left hSumAlign _) slotOff

theorem chw_outside_of_not_both {p : MemPort} {c h w b : Nat}
    (hLay : p.layout = .chw) (hltBase : ¬ b < p.base)
    (hNotBoth : let rem := (b - p.base) % p.chanStride
      ¬(rem / p.rowStride < h ∧ rem % p.rowStride < alignUp (2 * w) 64)) :
    p.coordOf c h w b = none ∧ p.inWrittenRow c h w (p.extent c h w) b = false := by
  let rem := (b - p.base) % p.chanStride
  constructor
  · unfold MemPort.coordOf; simp only [hltBase, ↓reduceIte, hLay]
    exact ite_eq_right fun ⟨_, hy, _, hx⟩ => hNotBoth ⟨hy, Nat.lt_of_lt_of_le (lt_two_mul_of_div2_lt hx) (alignUp64_ge _)⟩
  · unfold MemPort.inWrittenRow; rw [hLay]; dsimp only
    cases hOut : (b < p.base || b ≥ p.base + p.extent c h w)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hy : (b - p.base) % p.chanStride / p.rowStride < h
      · simp only [decide_eq_false (show ¬((b - p.base) % p.chanStride % p.rowStride < alignUp (2 * w) 64) from fun h => hNotBoth ⟨hy, h⟩), Bool.and_false]
      · simp only [decide_eq_false hy, Bool.and_false, Bool.false_and]
    · simp only [↓reduceIte]

theorem memPort_outside_of_slot_bounds {p : MemPort} {c h w slotOff slotEnd b : Nat}
    (hs : memPortStridesOk p c h w) (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hBase : slotOff ≤ p.base) (hEnd : p.base + p.extent c h w ≤ slotEnd)
    (hOut : b < slotOff ∨ slotEnd ≤ b) :
    p.coordOf c h w b = none ∧ p.inWrittenRow c h w (p.extent c h w) b = false :=
  let hDisj := hOut.imp (fun h => Nat.lt_of_lt_of_le h hBase) (Nat.le_trans hEnd)
  ⟨memPort_coordOf_disjoint hs hc hh hw hDisj,
   memPort_inWrittenRow_false_of_disjoint p c h w _ b hDisj⟩

/-- Writing W-strip `[w0, w1)` of output slot `slotOff` through any `dst` equivalent to
    `outputWStripSurfRegionAt out0 d slotOff w0` leaves every byte outside
    `[slotOff, slotOff + surfSpan d)` completely untouched. -/
theorem outputWStrip_outside_slot
    {out0 : ValidatedSurface} {d : TensorDims} {dst : MemRegion} {slotOff w0 w1 b : Nat}
    (hH1 : d.h = 1) (hw032 : w0 % 32 = 0) (hw01 : w0 < w1) (hw1 : w1 ≤ d.w)
    (hDstV : RegionValid dst { d with w := w1 - w0 })
    (hEquiv : memRegionEquiv { d with w := w1 - w0 } dst (outputWStripSurfRegionAt out0 d slotOff w0) = true)
    (hOutSlot : b < slotOff ∨ slotOff + surfSpan d ≤ b) :
    dst.port.coordOf d.c 1 (w1 - w0) b = none ∧
    dst.port.inWrittenRow d.c 1 (w1 - w0) (dst.port.extent d.c 1 (w1 - w0)) b = false := by
  rcases outputWStrip_extent_bound hH1 hDstV.1 hw032 hw01 hw1 hEquiv with ⟨hBase, _, _, hEndLe⟩
  exact memPort_outside_of_slot_bounds (hH1 ▸ hDstV.2.2.2) hDstV.1 Nat.zero_lt_one (Nat.sub_pos_of_lt hw01)
    (hBase ▸ Nat.le_add_right _ _) hEndLe hOutSlot

/-- Writing W-strip `[w0, w1)` of output slot `slotOff` preserves every column `col < w0`
    and (when `w1 < d.w → (w1 - w0) % 32 = 0`) every column `col ≥ w1` across all channels. -/
theorem outputWStrip_outside_col
    {out0 : ValidatedSurface} {d : TensorDims} {dst : MemRegion} {slotOff w0 w1 ch col : Nat}
    (hH1 : d.h = 1) (hw032 : w0 % 32 = 0) (hw01 : w0 < w1) (hw1 : w1 ≤ d.w)
    (hTail32 : w1 < d.w → (w1 - w0) % 32 = 0)
    (hDstV : RegionValid dst { d with w := w1 - w0 })
    (hEquiv : memRegionEquiv { d with w := w1 - w0 } dst (outputWStripSurfRegionAt out0 d slotOff w0) = true)
    (hch : ch < d.c) (hcol : col < d.w) (hOther : col < w0 ∨ w1 ≤ col) :
    let b := slotOff + surfOffset d ch 0 col
    dst.port.coordOf d.c 1 (w1 - w0) b = none ∧
    dst.port.inWrittenRow d.c 1 (w1 - w0) (dst.port.extent d.c 1 (w1 - w0)) b = false := by
  intro b
  rcases outputWStrip_extent_bound hH1 hDstV.1 hw032 hw01 hw1 hEquiv with ⟨hBase, hLay, hChanGt1, _⟩
  have hs : memPortStridesOk dst.port d.c 1 (w1 - w0) := hH1 ▸ hDstV.2.2.2
  have hPlaneEq : surfPlane d = surfRow d := by unfold surfPlane; rw [hH1, Nat.one_mul]
  have hbEq : b = slotOff + ch * surfRow d + 2 * col := by
    simp only [b, surfOffset, hPlaneEq, Nat.zero_mul, Nat.add_zero, Nat.add_assoc]
  have hSumAlign := alignUp64_wStrip_le hw032 (Nat.le_of_lt hw01) hw1
  have h2w0Le : 2 * w0 ≤ surfRow d := Nat.le_trans (Nat.le_add_right _ _) hSumAlign
  by_cases hltBase : b < dst.port.base
  · exact ⟨by unfold MemPort.coordOf; exact ite_eq_left hltBase,
      by unfold MemPort.inWrittenRow; rw [hLay]; simp only [hltBase, decide_true, Bool.true_or, ↓reduceIte]⟩
  · have hgeBase : dst.port.base ≤ b := Nat.le_of_not_lt hltBase
    by_cases hc1 : d.c = 1
    · obtain rfl : ch = 0 := Nat.lt_one_iff.mp (hc1 ▸ hch); rw [Nat.zero_mul, Nat.add_zero] at hbEq
      rcases hOther with hLt | hGe
      · exact absurd (hbEq.symm ▸ Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hLt Nat.two_pos) slotOff)
          (Nat.not_lt.mpr (hBase ▸ hgeBase))
      · have hAlignEq : alignUp (2 * (w1 - w0)) 64 = 2 * (w1 - w0) :=
          alignUp_of_dvd (mod64_of_two_mul_mod32 (hTail32 (Nat.lt_of_le_of_lt hGe hcol)))
        have hExtEq : dst.port.extent d.c 1 (w1 - w0) = 2 * (w1 - w0) := by
          unfold MemPort.extent; rw [hLay, hc1]; simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, hAlignEq]
        have hDisj : dst.port.base + dst.port.extent d.c 1 (w1 - w0) ≤ b := by
          rw [hBase, hExtEq, hbEq, Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt hw01)]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 hGe) slotOff
        exact ⟨memPort_coordOf_disjoint hs hDstV.1 Nat.zero_lt_one (Nat.sub_pos_of_lt hw01) (Or.inr hDisj),
          memPort_inWrittenRow_false_of_disjoint dst.port d.c 1 (w1 - w0) _ b (Or.inr hDisj)⟩
    · have hRemGe : alignUp (2 * (w1 - w0)) 64 ≤ (b - dst.port.base) % dst.port.chanStride := by
        rw [hChanGt1 (Nat.lt_of_le_of_ne hDstV.1 (Ne.symm hc1)), hBase, hbEq]
        rcases hOther with hLt | hGe
        · have hchPos : 0 < ch := Nat.pos_of_ne_zero fun hc0 => by
            subst hc0; rw [Nat.zero_mul, Nat.add_zero] at hbEq
            exact Nat.not_lt.mpr (hBase ▸ hgeBase) (hbEq.symm ▸ Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hLt Nat.two_pos) slotOff)
          have hDiff : slotOff + ch * surfRow d + 2 * col - (slotOff + 2 * w0) = (ch - 1) * surfRow d + (surfRow d - 2 * w0 + 2 * col) := by
            rw [Nat.add_assoc, Nat.add_sub_add_left, ← pred_mul_add hchPos, Nat.add_assoc,
                Nat.add_sub_assoc (Nat.le_trans h2w0Le (Nat.le_add_right _ _)), Nat.sub_add_comm h2w0Le]
          have hRemLt : surfRow d - 2 * w0 + 2 * col < surfRow d := by
            have h1 := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hLt Nat.two_pos) (surfRow d - 2 * w0)
            rwa [Nat.sub_add_cancel h2w0Le] at h1
          rw [hDiff, (div_mod_linear (a := ch - 1) hRemLt).2]
          exact Nat.le_trans (Nat.le_sub_of_add_le' hSumAlign) (Nat.le_add_right _ _)
        · have hDiff : slotOff + ch * surfRow d + 2 * col - (slotOff + 2 * w0) = ch * surfRow d + (2 * col - 2 * w0) := by
            rw [Nat.add_assoc, Nat.add_sub_add_left, Nat.add_sub_assoc (Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.le_of_lt hw01) hGe))]
          have hRemLt : 2 * col - 2 * w0 < surfRow d :=
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hcol Nat.two_pos) (alignUp64_ge _))
          rw [hDiff, (div_mod_linear (a := ch) hRemLt).2,
              alignUp_of_dvd (mod64_of_two_mul_mod32 (hTail32 (Nat.lt_of_le_of_lt hGe hcol))), ← Nat.mul_sub]
          exact Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right hGe w0)
      refine chw_outside_of_not_both hLay hltBase fun ⟨hy, hxb⟩ => ?_
      have hdm := Nat.div_add_mod ((b - dst.port.base) % dst.port.chanStride) dst.port.rowStride
      rw [Nat.lt_one_iff.mp hy, Nat.mul_zero, Nat.zero_add] at hdm
      rw [← hdm] at hRemGe; exact Nat.not_lt.mpr hRemGe hxb

-- ============================================================================
-- 6. Raw `validateDagViewCopy` Soundness (Producing `neNorm`-ed Output)
-- ============================================================================

private theorem validateDagViewCopy_sound_neNorm
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks taskId : Nat}
    {task : DecodedTask} {dims : TensorDims} {srcReg dst : MemRegion} {stages : List L2Range}
    {st : ProgState} {t : Tensor UInt16 dims}
    (hPos : 0 < dims.c ∧ 0 < dims.h ∧ 0 < dims.w)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg dims t)
    (hVal : validateDagViewCopy info out0 task dims srcReg taskId = .ok (dst, stages)) :
    RegionValid dst dims ∧
    ∃ st', Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst dims (fun ch r col => neNorm (t ch r col)) ∧
      OutputsPreservedOutside out0 dst dims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst dims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  unfold validateDagViewCopy at hVal
  obtain ⟨hNodupB, hVal⟩ := bind_guard_ok hVal
  by_cases hView : (classifyTask task == .neView) = true
  · simp only [hView, ↓reduceIte] at hVal
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNeViewCopy_sound hPos hOuts hSrcM hVal
    refine ⟨hDstV, st', ?_, hOuts', hDstM, hOutPres, hFrame⟩
    unfold Machine.stepTask
    simp only [hNodupB, taskKind_eq_of_beq hView, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hStep
  · simp only [hView] at hVal
    refine ebind4 hVal fun _ _ _ _ hCls hDwReg hDwDec hPgi hVal1 => ?_; clear hVal
    have hCls := taskKind_eq_of_beq (guardOk_ok_dag hCls); have hPgi := beq_iff_eq.mp (guardOk_ok_dag hPgi)
    refine ebind5 hVal1 fun _ _ _ _ _ hNcReg hKindDec hWideDec hNcOk hNtReg hVal2 => ?_; clear hVal1
    have hNcOk := guardOk_ok_dag hNcOk; simp only [Bool.and_eq_true, beq_iff_eq] at hNcOk
    refine ebind5 hVal2 fun _ _ _ _ _ hOcgDec hOcg hOpReg hNoShDec hReluDec hVal3 => ?_; clear hVal2
    have hOcg := beq_iff_eq.mp (guardOk_ok_dag hOcg)
    refine ebind5 hVal3 fun _ _ _ _ _ hLutDec hBits hScReg hScDec hSc hOne => ?_; clear hVal3
    have hBits := guardOk_ok_dag hBits; simp only [Bool.and_eq_true, beq_iff_eq] at hBits
    have hSc := beq_iff_eq.mp (guardOk_ok_dag hSc)
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagOneSrc_sound hPos hOuts hSrcM hOne neNorm
    refine ⟨hDstV, st', ?_, hOuts', hDstM, hOutPres, hFrame⟩
    unfold Machine.stepTask
    simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hWideDec,
      hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hBits.1.1, hReluDec,
      hLutDec, hBits.1.2, hBits.2, hScReg, hScDec, hSc, bne_self_eq_false, beq_self_eq_true,
      Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
      show ((0 : UInt32) == 1) = false from rfl, ↓reduceIte, bind, Except.bind]; exact hStep

-- ============================================================================
-- 7. `validateWSliceTasks_sound`, `validateWStitchTasks_sound`, & Loop Induction
-- ============================================================================

theorem surfaceOf_getD_subWindow (fullD : TensorDims) (t : Tensor UInt16 fullD)
    {y0 x0 : Nat} {ch : Fin fullD.c} {oy ox : Nat}
    (hy : y0 + oy < fullD.h) (hx : x0 + ox < fullD.w) :
    (surfaceOf fullD t).getD
      (({ layout := .chw, base := y0 * surfRow fullD + 2 * x0,
          chanStride := surfPlane fullD, rowStride := surfRow fullD } : MemPort).offset ch.val oy ox / 2) none =
    some (t ch ⟨y0 + oy, hy⟩ ⟨x0 + ox, hx⟩) := by
  let p : MemPort := { layout := .chw, base := y0 * surfRow fullD + 2 * x0, chanStride := surfPlane fullD, rowStride := surfRow fullD }
  have hOffEq : p.offset ch.val oy ox =
      ({ layout := .chw, base := 0, chanStride := surfPlane fullD, rowStride := surfRow fullD } : MemPort).offset
        ch.val (y0 + oy) (x0 + ox) := by
    simp only [p, MemPort.offset, Nat.zero_add, Nat.add_mul, Nat.mul_add,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  change (surfaceOf fullD t).getD (p.offset ch.val oy ox / 2) none = _
  rw [hOffEq]
  exact surfaceOf_getD_inputPort fullD t ch ⟨y0 + oy, hy⟩ ⟨x0 + ox, hx⟩

private theorem regionMatches_inputWStripRegionFromBase
    {st : ProgState} {reg : MemRegion} {fullD : TensorDims} {t : Tensor UInt16 fullD}
    {w0 w1 : Nat} (hLay : reg.port.layout = .chw) (hW1 : w1 ≤ fullD.w)
    (hM : RegionMatches st reg fullD t) :
    RegionMatches st (inputWStripRegionFromBase reg w0)
      { fullD with w := w1 - w0 } (sliceTensorW fullD t w0 w1 hW1) := by
  rcases hM with ⟨buf, hRead, hEl⟩
  refine ⟨buf, hRead, fun ch r dx => ?_⟩
  have hOff : (inputWStripRegionFromBase reg w0).port.offset ch.val r.val dx.val =
      reg.port.offset ch.val r.val (w0 + dx.val) := by
    simp only [inputWStripRegionFromBase, MemPort.offset, hLay, Nat.mul_add,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  rw [hOff]; exact hEl ch r ⟨w0 + dx.val, StripHelpers.add_lt_of_sub_lt dx.isLt hW1⟩

private theorem regionMatches_of_inputSurf_inputs_eq
    {st0 st : ProgState} {reg : MemRegion} {d : TensorDims} {t : Tensor UInt16 d}
    (hInp : st.inputs = st0.inputs)
    (hTgt : ∃ addr span, reg.target = .inputSurf addr span)
    (hM : RegionMatches st0 reg d t) :
    RegionMatches st reg d t := by
  rcases hTgt with ⟨addr, span, hTgtEq⟩
  rcases hM with ⟨buf, hRead, hEl⟩
  refine ⟨buf, ?_, hEl⟩
  simpa only [hTgtEq, ProgState.readBuf, hInp] using hRead

private theorem validateWSliceTasks_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks wFull w0 w1 : Nat} (hW01 : w0 < w1) (hW1 : w1 ≤ wFull)
    {vEnvFull vEnvStrip : DagEnv}
    (hSliceNorm : ∀ v d t, lookupDagVal vEnvFull v = some ⟨d, t⟩ →
      (hdw : d.w = wFull) →
      lookupDagVal vEnvStrip v =
        some ⟨{ d with w := w1 - w0 }, fun ch r dx => neNorm (sliceTensorW d t w0 w1 (hdw.symm ▸ hW1) ch r dx)⟩) :
    ∀ {slicedBase : LiveLocMap} {taskId : Nat}
      {tasks remTasks : List DecodedTask} {nextTaskId : Nat}
      {loc locFinal : LiveLocMap} {st : ProgState},
      (∀ v reg d n, (v, reg, d, n) ∈ slicedBase →
        RegionValid reg d ∧ d.h = 1 ∧ d.w = wFull ∧
        (∃ addr span, reg.target = .inputSurf addr span) ∧
        ∃ t : Tensor UInt16 d, lookupDagVal vEnvFull v = some ⟨d, t⟩ ∧ RegionMatches st reg d t) →
      LiveStateMatch out0 vEnvStrip loc st →
      validateWSliceTasks info out0 w0 (w1 - w0) slicedBase taskId tasks loc =
        .ok (locFinal, nextTaskId, remTasks) →
      ∃ stFinal tsConsumed,
        tasks = tsConsumed ++ remTasks ∧
        nextTaskId = taskId + tsConsumed.length ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        stFinal.inputs = st.inputs ∧
        stFinal.outputs = st.outputs ∧
        LiveStateMatch out0 vEnvStrip locFinal stFinal
  | [], _, _, _, _, _, _, st, _, hInv, hVal => by
    cases hVal; exact ⟨st, [], rfl, rfl, rfl, rfl, rfl, hInv⟩
  | (vIn, baseReg, fullDims, normedIn) :: restIns, taskId, task :: restTasks, remTasks, nextTaskId, loc, locFinal, st,
      hSlM, hInv, hVal => by
    unfold validateWSliceTasks at hVal
    refine ebind5 hVal fun _ p _ _ _ hLayB hCopy hNotOutB hDisjAll hStageAll hRestVal => ?_; clear hVal
    rcases p with ⟨dst, stages⟩; dsimp only at hCopy hNotOutB hDisjAll hStageAll hRestVal
    have hLay : baseReg.port.layout = .chw := by
      have hB := guardOk_ok_dag hLayB
      cases hL : baseReg.port.layout <;> rw [hL] at hB <;> first | rfl | cases hB
    have hNotOutB := guardOk_ok_dag hNotOutB
    have hNotOut : ∀ a sp, dst.target ≠ .outputSurf a sp := fun a sp hEq => by rw [hEq] at hNotOutB; cases hNotOutB
    obtain ⟨hRegV, hH1, hWF, _, t, htLookup, hRegM⟩ := hSlM vIn baseReg fullDims normedIn (List.mem_cons_self ..)
    have hSrcM : RegionMatches st (inputWStripRegionFromBase baseReg w0)
        { fullDims with w := w1 - w0 } (sliceTensorW fullDims t w0 w1 (hWF.symm ▸ hW1)) :=
      regionMatches_inputWStripRegionFromBase hLay (hWF.symm ▸ hW1) hRegM
    have hPosStrip : 0 < fullDims.c ∧ 0 < fullDims.h ∧ 0 < w1 - w0 :=
      ⟨hRegV.1, hH1.symm ▸ Nat.zero_lt_one, Nat.sub_pos_of_lt hW01⟩
    obtain ⟨hDstV, st1, hStep1, hOuts1, hDstM1, hOutPres1, hFrame1⟩ :=
      validateDagViewCopy_sound_neNorm (hwx := hwx) (totalTasks := totalTasks)
        hPosStrip hInv.1 hSrcM hCopy
    have hSlM1 : ∀ v' reg' d' n', (v', reg', d', n') ∈ restIns →
        RegionValid reg' d' ∧ d'.h = 1 ∧ d'.w = wFull ∧
        (∃ addr span, reg'.target = .inputSurf addr span) ∧
        ∃ t' : Tensor UInt16 d', lookupDagVal vEnvFull v' = some ⟨d', t'⟩ ∧ RegionMatches st1 reg' d' t' := by
      intro v' reg' d' n' hm
      obtain ⟨hrv, hh, hw, htgt, t', hl, hrm⟩ := hSlM v' reg' d' n' (List.mem_cons_of_mem _ hm)
      exact ⟨hrv, hh, hw, htgt, t', hl, regionMatches_of_inputSurf_inputs_eq hOutPres1.1 htgt hrm⟩
    have hInv1 : LiveStateMatch out0 vEnvStrip
        ((vIn, dst, { fullDims with w := w1 - w0 }, true) :: loc) st1 := by
      refine ⟨hOuts1, fun v reg d normed hm => ?_⟩
      rcases List.mem_cons.mp hm with hEq | hm'
      · cases hEq
        exact ⟨hDstV, _, hSliceNorm vIn fullDims t htLookup hWF, hDstM1, fun _ _ _ _ => neNorm_neNorm _⟩
      · obtain ⟨hRegV', tv, htvLu, hRegM', hRegN'⟩ := hInv.2 v reg d normed hm'
        exact ⟨hRegV', tv, htvLu,
          hFrame1 reg d tv hRegV' hRegM' (checkDisjointAll_elim hDisjAll v reg d normed hm')
            (checkStageDisjointAll_elim hStageAll v reg d normed hm'), hRegN'⟩
    obtain ⟨stFinal, tsRest, hSplitRest, hNextId, hRunRest, hInRest, hOutRest, hInvF⟩ :=
      validateWSliceTasks_sound (hwx := hwx) (totalTasks := totalTasks) hW01 hW1 hSliceNorm hSlM1 hInv1 hRestVal
    exact ⟨stFinal, task :: tsRest, by rw [hSplitRest]; rfl,
      by rw [hNextId, List.length_cons, ← add_succ_eq_succ_add],
      by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
      hInRest.trans hOutPres1.1, hOutRest.trans (hOutPres1.2.1 hNotOut), hInvF⟩
  | _ :: _, _, [], _, _, _, _, _, _, _, hVal => by cases hVal

/-- Multi-output W-strip progress invariant: every logical output `j` already matches on all
    columns `col < w0`, and every logical output `j < curOi` also matches on `[w0, w1)`. -/
private def WOutputsMatch (out0 : ValidatedSurface) (allOuts : Array DagAneOutput)
    (vEnvFull : DagEnv) (w0 w1 curOi : Nat) (st : ProgState) : Prop :=
  ∃ y, st.outputs = #[(out0, y)] ∧
    ∀ (j : Fin allOuts.size) (t : Tensor UInt16 (allOuts[j]'j.isLt).dims),
      lookupDagVal vEnvFull (allOuts[j]'j.isLt).id = some ⟨(allOuts[j]'j.isLt).dims, t⟩ →
      ∀ (ch : Fin (allOuts[j]'j.isLt).dims.c) (r : Fin (allOuts[j]'j.isLt).dims.h) (col : Fin (allOuts[j]'j.isLt).dims.w),
        (col.val < w0 ∨ (j.val < curOi ∧ col.val < w1)) →
        elemAt (allOuts[j]'j.isLt).dims (packedOutOffset allOuts j.val) y ch r col = some (t ch r col)

private theorem dagVal_sigma_app {d1 d2 : TensorDims} {curW : Nat} (hd : d1 = d2)
    {t1 : Tensor UInt16 { d1 with w := curW }} {t2 : Tensor UInt16 { d2 with w := curW }}
    (hS : (⟨{ d1 with w := curW }, t1⟩ : DagVal) = ⟨{ d2 with w := curW }, t2⟩)
    (c' : Fin d2.c) (r' : Fin d2.h) (x' : Fin curW) :
    t1 ⟨c'.val, hd ▸ c'.isLt⟩ ⟨r'.val, hd ▸ r'.isLt⟩ x' = t2 c' r' x' := by
  subst hd; have := eq_of_heq (Sigma.mk.inj hS).2; subst this; rfl

private theorem wOutputsMatch_after_stitch
    {out0 : ValidatedSurface} {allOuts : Array DagAneOutput}
    {vEnvFull vEnvStrip : DagEnv} {wFull w0 w1 oi : Nat}
    {outSpec : DagAneOutput} {dst : MemRegion} {st st1 : ProgState}
    {tStrip : Tensor UInt16 { outSpec.dims with w := w1 - w0 }}
    (hGt1 : 1 < wFull) (hw032 : w0 % 32 = 0) (hw01 : w0 < w1) (hw1 : w1 ≤ wFull)
    (hTail32 : w1 < wFull → (w1 - w0) % 32 = 0)
    (hAllOutsH : ∀ k : Fin allOuts.size, (allOuts[k]'k.isLt).dims.h = 1 ∧ (allOuts[k]'k.isLt).dims.w = wFull)
    (hSliceM : WEnvSliceMatch wFull w0 w1 hw1 vEnvFull vEnvStrip)
    (hOiLt : oi < allOuts.size) (hSpecEq : outSpec = allOuts[oi]'hOiLt)
    (htStripLu : lookupDagVal vEnvStrip outSpec.id = some ⟨{ outSpec.dims with w := w1 - w0 }, tStrip⟩)
    (hDstV : RegionValid dst { outSpec.dims with w := w1 - w0 })
    (hEquiv : memRegionEquiv { outSpec.dims with w := w1 - w0 } dst
      (outputWStripSurfRegionAt out0 outSpec.dims (packedOutOffset allOuts oi) w0) = true)
    (hOuts1 : ∃ y1, st1.outputs = #[(out0, y1)])
    (hDstM1 : RegionMatches st1 dst { outSpec.dims with w := w1 - w0 } tStrip)
    (hOutPres1 : OutputsPreservedOutside out0 dst { outSpec.dims with w := w1 - w0 } st st1)
    (hOutM : WOutputsMatch out0 allOuts vEnvFull w0 w1 oi st) :
    WOutputsMatch out0 allOuts vEnvFull w0 w1 (oi + 1) st1 := by
  obtain ⟨hOutH, hOutW⟩ : outSpec.dims.h = 1 ∧ outSpec.dims.w = wFull := hSpecEq ▸ hAllOutsH ⟨oi, hOiLt⟩
  rcases hOutM with ⟨y, hy, hOutCells⟩
  rcases hOuts1 with ⟨y1, hy1⟩
  refine ⟨y1, hy1, fun j tj htjLu ch r col hColCond => ?_⟩
  rcases hAllOutsH j with ⟨hjH, _⟩
  have hr0 : r.val = 0 := Nat.lt_one_iff.mp (hjH ▸ r.isLt)
  have hEvenB : (packedOutOffset allOuts j.val + surfOffset (allOuts[j]'j.isLt).dims ch.val r.val col.val) % 2 = 0 :=
    add_mod_zero_of_both (StripHelpers.mod2_of_mod64 (packedOutOffset_dvd_64 allOuts j.val))
      (surfOffset_even (allOuts[j]'j.isLt).dims ch.val r.val col.val)
  by_cases hjEq : j.val = oi
  · let oiFin : Fin allOuts.size := ⟨oi, hOiLt⟩
    obtain rfl : j = oiFin := Fin.ext hjEq
    have hDimEq : (allOuts[oiFin]'oiFin.isLt).dims = outSpec.dims := congrArg DagAneOutput.dims hSpecEq.symm
    by_cases hLt0 : col.val < w0
    · rcases outputWStrip_outside_col (out0 := out0) (d := outSpec.dims) (ch := ch.val) (col := col.val)
        hOutH hw032 hw01 (hOutW.symm ▸ hw1) (hOutW.symm ▸ hTail32) hDstV hEquiv (hDimEq ▸ ch.isLt) (hDimEq ▸ col.isLt) (Or.inl hLt0) with ⟨hCoord, hRow⟩
      have hBEq : packedOutOffset allOuts oi + surfOffset (allOuts[oiFin]'oiFin.isLt).dims ch.val r.val col.val =
          packedOutOffset allOuts oi + surfOffset outSpec.dims ch.val 0 col.val := by
        rw [hr0]; exact congrArg (fun d => packedOutOffset allOuts oi + surfOffset d ch.val 0 col.val) hDimEq
      have hPres := hOutPres1.2.2 y y1 hy hy1 _ hEvenB; rw [hBEq] at hPres
      unfold elemAt; rw [hBEq, hPres (by simpa only [hOutH] using hCoord) (by simpa only [hOutH] using hRow), ← hBEq]
      exact hOutCells oiFin tj htjLu ch r col (Or.inl hLt0)
    · have hGe0 : w0 ≤ col.val := Nat.le_of_not_lt hLt0
      rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hEquiv) hDstM1 with ⟨bufOut, hReadOut, hElemsOut⟩
      simp only [outputWStripSurfRegionAt, ProgState.readBuf, hy1, beq_self_eq_true, Array.find?_singleton, ↓reduceIte, Except.ok.injEq] at hReadOut
      subst hReadOut
      have hStripLu' := wEnvSliceMatch_lookup_full hGt1 ((congrArg TensorDims.w hDimEq).trans hOutW) hSliceM htjLu
      rw [congrArg DagAneOutput.id hSpecEq] at htStripLu
      have hOffEq : (outputWStripSurfRegionAt out0 outSpec.dims (packedOutOffset allOuts oi) w0).port.offset ch.val r.val (col.val - w0) =
          packedOutOffset allOuts oi + surfOffset (allOuts[oiFin]'oiFin.isLt).dims ch.val r.val col.val := by
        simp only [outputWStripSurfRegionAt, MemPort.offset, surfOffset, hDimEq, hr0, Nat.zero_mul, Nat.add_zero]
        rw [Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm (2 * w0), ← Nat.mul_add, Nat.add_sub_of_le hGe0]
      have hSubLt : col.val - w0 < w1 - w0 := StripHelpers.sub_lt_of_le_of_lt hGe0 (hColCond.elim (fun h => absurd h hLt0) And.right)
      unfold elemAt
      rw [← hOffEq, hElemsOut ⟨ch.val, hDimEq ▸ ch.isLt⟩ ⟨r.val, hDimEq ▸ r.isLt⟩ ⟨col.val - w0, hSubLt⟩,
          dagVal_sigma_app hDimEq.symm (Option.some.inj (htStripLu.symm.trans hStripLu')) ch r ⟨col.val - w0, hSubLt⟩]
      exact congrArg (fun x => some (tj ch r x)) (Fin.ext (Nat.add_sub_of_le hGe0))
  · have hOutSlot := hSpecEq.symm ▸ packedOutOffset_outside_slot (outs := allOuts) (j := j) hOiLt hjEq (ch := ch) (r := r) (col := col)
    rcases outputWStrip_outside_slot (out0 := out0) (d := outSpec.dims) hOutH hw032 hw01 (hOutW.symm ▸ hw1) hDstV hEquiv hOutSlot with ⟨hCoord, hRow⟩
    unfold elemAt; rw [hOutPres1.2.2 y y1 hy hy1 _ hEvenB (by simpa only [hOutH] using hCoord) (by simpa only [hOutH] using hRow)]
    exact hOutCells j tj htjLu ch r col (hColCond.imp id fun ⟨hLt, h1⟩ => ⟨Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hLt) hjEq, h1⟩)

private theorem validateWStitchTasks_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks wFull w0 w1 : Nat} (hGt1 : 1 < wFull) (hw032 : w0 % 32 = 0) (hw01 : w0 < w1) (hw1 : w1 ≤ wFull)
    (hTail32 : w1 < wFull → (w1 - w0) % 32 = 0)
    {allOuts : Array DagAneOutput} {vEnvFull vEnvStrip : DagEnv}
    (hAllOutsH : ∀ oi : Fin allOuts.size, (allOuts[oi]'oi.isLt).dims.h = 1 ∧ (allOuts[oi]'oi.isLt).dims.w = wFull)
    (hSliceM : WEnvSliceMatch wFull w0 w1 hw1 vEnvFull vEnvStrip) :
    ∀ {oi taskId nextTaskId : Nat} {remOuts : List DagAneOutput}
      {tasks remTasks : List DecodedTask} {loc : LiveLocMap} {st : ProgState}
      (hLen : oi + remOuts.length = allOuts.size),
      (∀ k (hk : k < remOuts.length), remOuts[k]'hk = allOuts[oi + k]'(hLen ▸ Nat.add_lt_add_left hk oi)) →
      LiveStateMatch out0 vEnvStrip loc st →
      WOutputsMatch out0 allOuts vEnvFull w0 w1 oi st →
      validateWStitchTasks info out0 allOuts w0 (w1 - w0) oi remOuts taskId tasks loc =
        .ok (nextTaskId, remTasks) →
      ∃ stFinal tsConsumed,
        tasks = tsConsumed ++ remTasks ∧
        nextTaskId = taskId + tsConsumed.length ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        stFinal.inputs = st.inputs ∧
        WOutputsMatch out0 allOuts vEnvFull w0 w1 allOuts.size stFinal
  | oi, _, _, [], _, _, _, st, hLen, _, _, hOutM, hVal => by
    cases hVal; obtain rfl : oi = allOuts.size := Nat.add_zero oi ▸ hLen
    exact ⟨st, [], rfl, rfl, rfl, rfl, hOutM⟩
  | oi, taskId, nextTaskId, outSpec :: restOuts, task :: restTasks, remTasks, loc, st,
      hLen, hIdxEq, hInv, hOutM, hVal => by
    unfold validateWStitchTasks at hVal
    refine ebind4 hVal fun locT _ _ p hLocOut hDimsB hNormOk hCopy hVal4 => ?_; clear hVal
    rcases locT with ⟨srcReg, srcD, srcNorm⟩; rcases p with ⟨dst, stages⟩
    dsimp only at hDimsB hNormOk hCopy hVal4
    have hLocOut := requireSome_ok_dag hLocOut
    obtain rfl : srcD = { outSpec.dims with w := w1 - w0 } := of_decide_eq_true (guardOk_ok_dag hDimsB)
    have hNormOk := guardOk_ok_dag hNormOk
    refine ebind3 hVal4 fun _ _ _ hEquiv hDisjAll hStageAll hRestVal => ?_; clear hVal4
    have hEquiv := guardOk_ok_dag hEquiv
    have hOiLt : oi < allOuts.size := hLen ▸ Nat.add_lt_add_left (Nat.zero_lt_succ restOuts.length) oi
    have hSpecEq : outSpec = allOuts[oi]'hOiLt := hIdxEq 0 (Nat.zero_lt_succ _)
    rcases hInv.2 outSpec.id srcReg { outSpec.dims with w := w1 - w0 } srcNorm (lookupLoc_mem hLocOut) with
      ⟨hSrcV, tStrip, htStripLu, hSrcM, hSrcN⟩
    obtain ⟨hDstV, st1, hStep1, hOuts1, hDstM1, hOutPres1, hFrame1⟩ :=
      validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks)
        ⟨hSrcV.1, hSrcV.2.1, hSrcV.2.2.1⟩ (hSrcN hNormOk) hInv.1 hSrcM hCopy
    let loc' := if restOuts.any (·.id == outSpec.id) then loc else loc.filter fun e => e.1 != outSpec.id
    have hInv1 : LiveStateMatch out0 vEnvStrip loc' st1 := by
      refine ⟨hOuts1, fun v r d n hm => ?_⟩
      have hmLoc : (v, r, d, n) ∈ loc := by
        dsimp only [loc'] at hm
        cases hAny : restOuts.any (·.id == outSpec.id)
        · simp only [hAny, Bool.false_eq_true, ↓reduceIte] at hm; exact (List.mem_filter.mp hm).1
        · simp only [hAny, ↓reduceIte] at hm; exact hm
      rcases hInv.2 v r d n hmLoc with ⟨hrv, tv, htvLu, hrm, hrn⟩
      exact ⟨hrv, tv, htvLu,
        hFrame1 r d tv hrv hrm (checkDisjointAll_elim hDisjAll v r d n hmLoc)
          (checkStageDisjointAll_elim hStageAll v r d n hmLoc), hrn⟩
    have hOutM1 := wOutputsMatch_after_stitch hGt1 hw032 hw01 hw1 hTail32 hAllOutsH hSliceM
      hOiLt hSpecEq htStripLu hDstV hEquiv hOuts1 hDstM1 hOutPres1 hOutM
    have hLen' : oi + 1 + restOuts.length = allOuts.size := by
      rw [← add_succ_eq_succ_add, ← List.length_cons]; exact hLen
    obtain ⟨stFinal, tsRest, hSplitRest, hNextId, hRunRest, hInRest, hOutF⟩ :=
      validateWStitchTasks_sound (hwx := hwx) (totalTasks := totalTasks)
        hGt1 hw032 hw01 hw1 hTail32 hAllOutsH hSliceM hLen'
        (fun k hk => by
          have hk1 := hIdxEq (k + 1) (Nat.succ_lt_succ hk)
          have hIdx : oi + (k + 1) = oi + 1 + k := add_succ_eq_succ_add oi k
          simpa only [List.getElem_cons_succ, hIdx] using hk1)
        hInv1 hOutM1 hRestVal
    exact ⟨stFinal, task :: tsRest, by rw [hSplitRest]; rfl,
      by rw [hNextId, List.length_cons, ← add_succ_eq_succ_add],
      by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
      hInRest.trans hOutPres1.1, hOutF⟩
  | _, _, _, _ :: _, [], _, _, _, _, _, _, _, hVal => by cases hVal

/-- Synchronized `lookupDagVal` / `lookupShape` characterization across `List.ofFn` tables
    sharing the same key sequence. -/
private theorem lookup_ofFn_sync {n : Nat} (k : Fin n → ValueId)
    (val1 val2 : Fin n → DagVal) (sh : Fin n → TensorDims) (v : ValueId) :
    (lookupDagVal (List.ofFn fun i => (k i, val1 i)) v = none ∧
     lookupDagVal (List.ofFn fun i => (k i, val2 i)) v = none ∧
     lookupShape (List.ofFn fun i => (k i, sh i)) v = none) ∨
    ∃ i : Fin n, k i = v ∧
     lookupDagVal (List.ofFn fun i => (k i, val1 i)) v = some (val1 i) ∧
     lookupDagVal (List.ofFn fun i => (k i, val2 i)) v = some (val2 i) ∧
     lookupShape (List.ofFn fun i => (k i, sh i)) v = some (sh i) := by
  induction n with
  | zero => exact Or.inl ⟨rfl, rfl, rfl⟩
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, lookupDagVal, lookupDagVal, lookupShape]
    by_cases hEq : k 0 == v
    · right; refine ⟨0, beq_iff_eq.mp hEq, ite_eq_left hEq, ite_eq_left hEq, ite_eq_left hEq⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
      rcases ih (fun i => k i.succ) (fun i => val1 i.succ) (fun i => val2 i.succ) (fun i => sh i.succ) with
        hNone | ⟨i, hki, h1, h2, h3⟩
      · exact Or.inl hNone
      · exact Or.inr ⟨i.succ, hki, h1, h2, h3⟩

private theorem f16NotNaN_iff {u : UInt16} : f16NotNaN u = true ↔ isF16NaN u = false := by
  unfold f16NotNaN isF16NaN; simp only [Bool.not_eq_true']

private theorem dagInputTensor_nonNaN {desc : MultiDagAneDesc} {xs : desc.Inputs}
    {wFull : Nat}
    (hNonNaN : ∀ (ii : Fin desc.runtimeInputs.size)
      (ch : Fin (desc.runtimeInputs[ii]'ii.isLt).dims.c) (r : Fin (desc.runtimeInputs[ii]'ii.isLt).dims.h)
      (col : Fin (desc.runtimeInputs[ii]'ii.isLt).dims.w), isF16NaN (xs ii ch r col) = false)
    (hStNonNaN : ∀ inp ∈ desc.inputs.toList, inp.isStatic = true → inp.dims.w = wFull →
      ∃ ws, inp.staticData? = some ws ∧ ws.all f16NotNaN = true)
    (i : Fin desc.inputs.size) (hW : (desc.inputs[i]'i.isLt).dims.w = wFull)
    (ch : Fin (desc.inputs[i]'i.isLt).dims.c) (r : Fin (desc.inputs[i]'i.isLt).dims.h)
    (col : Fin (desc.inputs[i]'i.isLt).dims.w) :
    isF16NaN (dagInputTensor desc.inputs xs i ch r col) = false := by
  have hAux : ∀ (t : Tensor UInt16 (desc.inputs[i]'i.isLt).dims),
      t = dagInputTensor desc.inputs xs i → isF16NaN (t ch r col) = false := by
    intro t ht
    unfold dagInputTensor at ht
    split at ht
    · rename_i ws hWs
      subst ht
      have hMem : desc.inputs[i]'i.isLt ∈ desc.inputs.toList := Array.getElem_mem_toList i.isLt
      have hSt : (desc.inputs[i]'i.isLt).isStatic = true := by simp only [DagAneInput.isStatic, hWs, Option.isSome_some]
      obtain ⟨ws', hWs', hAll⟩ := hStNonNaN _ hMem hSt hW
      obtain rfl : ws' = ws := Option.some.inj (hWs'.symm.trans hWs)
      unfold wordsToTensor Array.getD
      split
      · rename_i hLt
        exact f16NotNaN_iff.mp ((Array.all_eq_true.mp hAll) _ hLt)
      · rfl
    · subst ht
      dsimp only
      have hCast : ∀ {x y : DagAneInput} (he : x = y) (u : Tensor UInt16 x.dims)
          (c' : Fin y.dims.c) (r' : Fin y.dims.h) (col' : Fin y.dims.w),
          isF16NaN ((he ▸ u) c' r' col') = isF16NaN (u ⟨c'.val, he ▸ c'.isLt⟩ ⟨r'.val, he ▸ r'.isLt⟩ ⟨col'.val, he ▸ col'.isLt⟩) := by
        intro _ _ he _ _ _ _; subst he; rfl
      exact (hCast _ _ ch r col).trans (hNonNaN _ _ _ _)
  exact hAux _ rfl

/-- Full-width input environment where full-width (`w = wFull`) inputs are `neNorm`-normalized
    (matching `w_slice`), while W-broadcast (`w = 1`) inputs are kept exact (read directly). -/
private def wStripNormVal (desc : MultiDagAneDesc) (wFull : Nat) (xs : desc.Inputs)
    (i : Fin desc.inputs.size) : DagVal :=
  ⟨(desc.inputs[i]'i.isLt).dims,
    if (desc.inputs[i]'i.isLt).dims.w == wFull then
      fun ch r col => neNorm (dagInputTensor desc.inputs xs i ch r col)
    else
      dagInputTensor desc.inputs xs i⟩

private def wStripNormEnv (desc : MultiDagAneDesc) (wFull : Nat) (xs : desc.Inputs) : DagEnv :=
  List.ofFn fun i : Fin desc.inputs.size => ((desc.inputs[i]'i.isLt).id, wStripNormVal desc wFull xs i)

private theorem lookup_initMultiDagEnv_sync (desc : MultiDagAneDesc) (xs : desc.Inputs)
    (val2 : Fin desc.inputs.size → DagVal) {v : ValueId} {d : TensorDims} {t : Tensor UInt16 d}
    (hl : lookupDagVal (initMultiDagEnv desc xs) v = some ⟨d, t⟩) :
    ∃ i : Fin desc.inputs.size,
      (⟨(desc.inputs[i]'i.isLt).dims, dagInputTensor desc.inputs xs i⟩ : DagVal) = ⟨d, t⟩ ∧
      lookupDagVal (List.ofFn fun j : Fin desc.inputs.size => ((desc.inputs[j]'j.isLt).id, val2 j)) v = some (val2 i) ∧
      lookupShape (List.ofFn fun j : Fin desc.inputs.size => ((desc.inputs[j]'j.isLt).id, (desc.inputs[j]'j.isLt).dims)) v = some (desc.inputs[i]'i.isLt).dims := by
  rcases lookup_ofFn_sync (fun i : Fin desc.inputs.size => (desc.inputs[i]'i.isLt).id)
      (fun i => ⟨(desc.inputs[i]'i.isLt).dims, dagInputTensor desc.inputs xs i⟩) val2 (fun i => (desc.inputs[i]'i.isLt).dims) v with
      ⟨hN, _, _⟩ | ⟨i, _, h1, h2, h3⟩
  · rw [initMultiDagEnv, hN] at hl; cases hl
  · rw [initMultiDagEnv, h1, Option.some.injEq] at hl; exact ⟨i, hl, h2, h3⟩

private theorem dagInputShapeEnv_toList_ofFn (desc : MultiDagAneDesc) :
    dagInputShapeEnv desc.inputs.toList = List.ofFn fun i : Fin desc.inputs.size => ((desc.inputs[i]'i.isLt).id, (desc.inputs[i]'i.isLt).dims) := by
  have haux : ∀ (l : List DagAneInput), dagInputShapeEnv l = l.map fun inp => (inp.id, inp.dims) := by
    intro l; induction l with | nil => rfl | cons _ _ ih => exact congrArg _ ih
  rw [haux]
  exact List.ext_getElem (by rw [List.length_map, List.length_ofFn, Array.length_toList])
    fun i _ _ => by simp only [List.getElem_map, List.getElem_ofFn, Array.getElem_toList]; rfl

private theorem wStrip_init_norm_rel
    {desc : MultiDagAneDesc} {xs : desc.Inputs} {wFull : Nat}
    (hNonNaN : ∀ (ii : Fin desc.runtimeInputs.size)
      (ch : Fin (desc.runtimeInputs[ii]'ii.isLt).dims.c) (r : Fin (desc.runtimeInputs[ii]'ii.isLt).dims.h)
      (col : Fin (desc.runtimeInputs[ii]'ii.isLt).dims.w), isF16NaN (xs ii ch r col) = false)
    (hStNonNaN : ∀ inp ∈ desc.inputs.toList, inp.isStatic = true → inp.dims.w = wFull →
      ∃ ws, inp.staticData? = some ws ∧ ws.all f16NotNaN = true) :
    WEnvNormRel (dagInputShapeEnv desc.inputs.toList)
      (initMultiDagEnv desc xs)
      (wStripNormEnv desc wFull xs) := by
  intro v d t1 hl
  rw [dagInputShapeEnv_toList_ofFn]
  obtain ⟨i, hEq, h2, h3⟩ := lookup_initMultiDagEnv_sync desc xs (wStripNormVal desc wFull xs) hl
  cases hEq
  refine ⟨_, h2, (fun hContra => by rw [h3] at hContra; cases hContra), fun ch r col => ?_⟩
  cases hW : ((desc.inputs[i]'i.isLt).dims.w == wFull)
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact Or.inl rfl
  · simp only [↓reduceIte]
    exact Or.inr ⟨dagInputTensor_nonNaN hNonNaN hStNonNaN i (beq_iff_eq.mp hW) ch r col, rfl⟩

private theorem validateWStripLoop_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {desc : MultiDagAneDesc} {baseLoc : LiveLocMap}
    {lastUse : ValueId → Nat} {wFull stripW sCount totalTasks : Nat}
    {xs : desc.Inputs} {envFinal : List (ValueId × TensorDims)} {vEnvNormOut : DagEnv}
    {st0 : ProgState}
    (hGt1 : 1 < wFull) (hStripWPos : 0 < stripW) (hStripW32 : stripW % 32 = 0)
    (hSCountEq : sCount = ceilDiv wFull stripW)
    (hAllInsH : ∀ inp ∈ desc.inputs.toList, inp.dims.h = 1 ∧ (inp.dims.w = wFull ∨ inp.dims.w = 1))
    (hAllOutsH : ∀ oi : Fin desc.outputs.size, (desc.outputs[oi]'oi.isLt).dims.h = 1 ∧ (desc.outputs[oi]'oi.isLt).dims.w = wFull)
    (hEligAll : ∀ nd ∈ desc.nodes.toList, checkWStripNodeEligible wFull nd = .ok ())
    (hNodesV : DagNodesValid (dagInputShapeEnv desc.inputs.toList) desc.nodes.toList envFinal)
    (hBaseInputSurf : ∀ v reg d n, (v, reg, d, n) ∈ baseLoc → ∃ addr span, reg.target = .inputSurf addr span)
    (hBaseMatch0 : LiveStateMatch out0 (initMultiDagEnv desc xs) baseLoc st0)
    (hEvNorm : evalDagNodes (wStripNormEnv desc wFull xs) desc.nodes.toList = some vEnvNormOut) :
    ∀ (rem s taskId : Nat) (tasks : List DecodedTask) (st : ProgState),
      rem = sCount - s →
      st.inputs = st0.inputs →
      WOutputsMatch out0 desc.outputs vEnvNormOut (min wFull (s * stripW)) (min wFull (s * stripW)) 0 st →
      validateWStripLoop hwx info out0 desc
        (baseLoc.filter fun e => e.2.2.1.w == wFull)
        (baseLoc.filter fun e => e.2.2.1.w == 1)
        lastUse wFull stripW sCount totalTasks
        s taskId tasks = .ok () →
      ∃ stFinal,
        Machine.runTasksFrom hwx info totalTasks taskId tasks st = .ok stFinal ∧
        WOutputsMatch out0 desc.outputs vEnvNormOut
          (min wFull (sCount * stripW)) (min wFull (sCount * stripW)) 0 stFinal
  | 0, s, _, tasks, st, hRem, _, hOutM, hLoop => by
    have hsGe : sCount ≤ s := Nat.le_of_sub_eq_zero hRem.symm
    unfold validateWStripLoop at hLoop; simp only [hsGe, ↓reduceIte] at hLoop
    have hEmpty := guardOk_ok_dag hLoop
    obtain rfl : tasks = [] := by cases tasks with | nil => rfl | cons _ _ => cases hEmpty
    have hMinEq := StripHelpers.min_eq_of_ge_left (hSCountEq ▸ StripHelpers.ceilDiv_mul_ge hStripWPos) (Nat.mul_le_mul_right stripW hsGe)
    exact ⟨st, rfl, hMinEq ▸ hOutM⟩
  | rem + 1, s, taskId, tasks, st, hRem, hStIn, hOutM, hLoop => by
    obtain ⟨hsLt, hRemNext⟩ := StripHelpers.sub_eq_succ_lt hRem
    unfold validateWStripLoop at hLoop; simp only [Nat.not_le.mpr hsLt, ↓reduceIte] at hLoop
    obtain ⟨hBandOk, hLoop1⟩ := bind_guard_ok hLoop
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hBandOk
    obtain ⟨⟨locAfterSlice, afterSliceId, afterSliceTasks⟩, ⟨afterStitchId, remTasks⟩, hSliceVal, hStepsVal, hRestLoop⟩ :=
      except_bind_2 hLoop1
    dsimp only at hStepsVal hRestLoop
    let w0 := (stripOutBand wFull stripW s).1; let w1 := (stripOutBand wFull stripW s).2
    have hw01 : w0 < w1 := hBandOk.1; have hw1Le : w1 ≤ wFull := hBandOk.2
    have hNe1 : wFull ≠ 1 := Nat.ne_of_gt hGt1
    have hTail32 : w1 < wFull → (w1 - w0) % 32 = 0 := fun hlt => by
      have hLe : s * stripW + stripW ≤ wFull :=
        (Nat.le_total wFull (s * stripW + stripW)).elim (fun h => absurd (Nat.min_eq_left h ▸ hlt) (Nat.lt_irrefl _)) id
      change (min wFull (s * stripW + stripW) - s * stripW) % 32 = 0
      rw [Nat.min_eq_right hLe, Nat.add_sub_cancel_left]; exact hStripW32
    let hInHW : ∀ i : Fin desc.inputs.size,
        (desc.inputs[i]'i.isLt).dims.h = 1 ∧
        ((desc.inputs[i]'i.isLt).dims.w = wFull ∨ (desc.inputs[i]'i.isLt).dims.w = 1) :=
      fun i => hAllInsH (desc.inputs[i]'i.isLt) (Array.getElem_mem_toList i.isLt)
    let stripVal : Fin desc.inputs.size → DagVal := fun i =>
      if hWf : (desc.inputs[i]'i.isLt).dims.w = wFull then
        ⟨{ (desc.inputs[i]'i.isLt).dims with w := w1 - w0 },
          fun ch r dx => neNorm (sliceTensorW (desc.inputs[i]'i.isLt).dims
            (dagInputTensor desc.inputs xs i) w0 w1 (hWf.symm ▸ hw1Le) ch r dx)⟩
      else
        ⟨(desc.inputs[i]'i.isLt).dims, dagInputTensor desc.inputs xs i⟩
    let vEnvStrip0 : DagEnv := List.ofFn fun i : Fin desc.inputs.size => ((desc.inputs[i]'i.isLt).id, stripVal i)
    have hDomStrip0 : ∀ k, (lookupDagVal vEnvStrip0 k).isSome =
        (lookupShape (stripShapeEnvW wFull (w1 - w0) (dagInputShapeEnv desc.inputs.toList)) k).isSome := fun k => by
      rw [lookupShape_stripShapeEnvW, dagInputShapeEnv_toList_ofFn]
      rcases lookup_ofFn_sync (fun i : Fin desc.inputs.size => (desc.inputs[i]'i.isLt).id)
          stripVal stripVal (fun i => (desc.inputs[i]'i.isLt).dims) k with ⟨h1, _, h3⟩ | ⟨_, _, h1, _, h3⟩ <;>
        rw [h1, h3] <;> rfl
    have hSliceNorm : ∀ v d t, lookupDagVal (initMultiDagEnv desc xs) v = some ⟨d, t⟩ → (hdw : d.w = wFull) →
        lookupDagVal vEnvStrip0 v = some ⟨{ d with w := w1 - w0 }, fun ch r dx => neNorm (sliceTensorW d t w0 w1 (hdw.symm ▸ hw1Le) ch r dx)⟩ := by
      intro v d t hl hdw; obtain ⟨i, hEq, h2, _⟩ := lookup_initMultiDagEnv_sync desc xs stripVal hl; cases hEq
      rw [h2]; dsimp only [stripVal]; simp only [hdw, ↓reduceDIte]
    have hBcastInv : LiveStateMatch out0 vEnvStrip0 (baseLoc.filter fun e => e.2.2.1.w == 1) st := by
      refine ⟨⟨hOutM.choose, hOutM.choose_spec.1⟩, fun v reg d normed hm => ?_⟩
      rcases List.mem_filter.mp hm with ⟨hmBase, hdW1B⟩
      have hdW1 : d.w = 1 := beq_iff_eq.mp hdW1B
      obtain ⟨hRegV, t, htl, hRegM, hRegN⟩ := hBaseMatch0.2 v reg d normed hmBase
      obtain ⟨i, hEq, h2, _⟩ := lookup_initMultiDagEnv_sync desc xs stripVal htl
      cases hEq
      have hNotFull : ¬ (desc.inputs[i]'i.isLt).dims.w = wFull := fun hF => hNe1 (hF.symm.trans hdW1)
      refine ⟨hRegV, _, by rw [h2]; dsimp only [stripVal]; simp only [hNotFull, ↓reduceDIte],
        regionMatches_of_inputSurf_inputs_eq hStIn (hBaseInputSurf v reg _ normed hmBase) hRegM, hRegN⟩
    have hSlM : ∀ v reg d n, (v, reg, d, n) ∈ (baseLoc.filter fun e => e.2.2.1.w == wFull) →
        RegionValid reg d ∧ d.h = 1 ∧ d.w = wFull ∧
        (∃ addr span, reg.target = .inputSurf addr span) ∧
        ∃ t : Tensor UInt16 d, lookupDagVal (initMultiDagEnv desc xs) v = some ⟨d, t⟩ ∧ RegionMatches st reg d t := by
      intro v reg d n hm
      rcases List.mem_filter.mp hm with ⟨hmBase, hdWFB⟩
      obtain ⟨hRegV, t, htl, hRegM, _⟩ := hBaseMatch0.2 v reg d n hmBase
      obtain ⟨i, hEq, _, _⟩ := lookup_initMultiDagEnv_sync desc xs stripVal htl
      cases hEq
      have hTgt := hBaseInputSurf v reg _ n hmBase
      exact ⟨hRegV, (hInHW i).1, beq_iff_eq.mp hdWFB, hTgt, _, htl,
        regionMatches_of_inputSurf_inputs_eq hStIn hTgt hRegM⟩
    obtain ⟨stAfterSlice, tsSlice, hSplitSlice, hAfterSliceId, hRunSlice, hInSlice, hOutSlice, hInvAfterSlice⟩ :=
      validateWSliceTasks_sound (hwx := hwx) (totalTasks := totalTasks) hw01 hw1Le hSliceNorm hSlM hBcastInv hSliceVal
    obtain ⟨vEnvStripF, stAfterNodes, tsNodes, _, _, _,
        hSplitNodes, hAfterNodesId, hEvStrip, hRunNodes, hInvAfterNodes, hContVal, hInNodes, hOutNodes⟩ :=
      validateDagStepsWithCont_sound (forbidOutputSurf := true)
        (dagNodesValid_stripNodeW hGt1 (Nat.sub_pos_of_lt hw01) hNodesV hEligAll) hDomStrip0 hInvAfterSlice hStepsVal
    have hSliceMatch0 : WEnvSliceMatch wFull w0 w1 hw1Le (wStripNormEnv desc wFull xs) vEnvStrip0 := by
      intro v d t hl
      rcases lookup_ofFn_sync (fun i : Fin desc.inputs.size => (desc.inputs[i]'i.isLt).id)
          (wStripNormVal desc wFull xs) stripVal (fun i => (desc.inputs[i]'i.isLt).dims) v with
        ⟨hN, _, _⟩ | ⟨i, _, h1, h2, _⟩
      · rw [wStripNormEnv, hN] at hl; cases hl
      · rw [wStripNormEnv, h1, Option.some.injEq] at hl
        dsimp only [wStripNormVal] at hl; cases hl
        refine ⟨(hInHW i).1, ?_⟩
        rcases (hInHW i).2 with hWf | hW1
        · left
          refine ⟨hWf, ?_⟩
          rw [h2]; dsimp only [stripVal]
          simp only [hWf, beq_self_eq_true, ↓reduceDIte, ↓reduceIte]
          rfl
        · right
          refine ⟨hW1, ?_⟩
          have hNotFull : ¬ (desc.inputs[i]'i.isLt).dims.w = wFull := fun hF => hNe1 (hF.symm.trans hW1)
          rw [h2]; dsimp only [stripVal]
          simp only [hNotFull, beq_eq_false_iff_ne.mpr hNotFull, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
    obtain ⟨vEnvStripF', hEvStrip', hSliceMatchF⟩ := evalDagNodes_stripNodeW hGt1 hw01 hw1Le hEligAll hSliceMatch0 hEvNorm
    obtain rfl : vEnvStripF = vEnvStripF' := Option.some.inj (hEvStrip.symm.trans hEvStrip')
    obtain ⟨_, _, hStitchVal⟩ := except_bind_ok hContVal
    have hMinPrev : min wFull (s * stripW) = w0 :=
      Nat.min_eq_right (Nat.le_of_lt (StripHelpers.stripOutBand_lt_full hStripWPos (hSCountEq ▸ hsLt)))
    have hOutMNodes : WOutputsMatch out0 desc.outputs vEnvNormOut w0 w1 0 stAfterNodes := by
      rcases hOutM with ⟨y, hy, hCells⟩
      exact ⟨y, by rw [hOutNodes rfl, hOutSlice, hy], fun j tj hLu ch r col hCond =>
        hCond.elim (fun hLt0 => hCells j tj hLu ch r col (Or.inl (hMinPrev.symm ▸ hLt0))) (fun h => absurd h.1 (Nat.not_lt_zero _))⟩
    obtain ⟨stAfterStitch, tsStitch, hSplitStitch, hAfterStitchId, hRunStitch, hInStitch, hOutAfterStitch⟩ :=
      validateWStitchTasks_sound (hwx := hwx) (totalTasks := totalTasks)
        hGt1 (mul_mod_zero_of_right hStripW32) hw01 hw1Le hTail32 hAllOutsH hSliceMatchF
        (Nat.zero_add _ ▸ Array.length_toList) (fun _ _ => by simp only [Array.getElem_toList, Nat.zero_add])
        hInvAfterNodes hOutMNodes hStitchVal
    have hInNext : stAfterStitch.inputs = st0.inputs :=
      hInStitch.trans (hInNodes.trans (hInSlice.trans hStIn))
    have hMinNext : min wFull ((s + 1) * stripW) = w1 := by rw [Nat.add_mul, Nat.one_mul]; rfl
    have hOutNext : WOutputsMatch out0 desc.outputs vEnvNormOut
        (min wFull ((s + 1) * stripW)) (min wFull ((s + 1) * stripW)) 0 stAfterStitch := by
      rcases hOutAfterStitch with ⟨y', hy', hCells'⟩
      refine ⟨y', hy', fun j tj hLu ch r col hCond =>
        hCells' j tj hLu ch r col (Or.inr ⟨j.isLt, by rw [hMinNext] at hCond; exact hCond.elim id And.right⟩)⟩
    obtain ⟨stFinal, hRunRest, hOutFinal⟩ :=
      validateWStripLoop_sound hGt1 hStripWPos hStripW32 hSCountEq hAllInsH hAllOutsH hEligAll
        hNodesV hBaseInputSurf hBaseMatch0 hEvNorm rem (s + 1) afterStitchId remTasks stAfterStitch hRemNext hInNext hOutNext hRestLoop
    refine ⟨stFinal, ?_, hOutFinal⟩
    rw [show tasks = tsSlice ++ (tsNodes ++ (tsStitch ++ remTasks)) by rw [hSplitSlice, hSplitNodes, hSplitStitch],
        runTasksFrom_append_dag, hRunSlice]
    simp only [bind, Except.bind, ← hAfterSliceId]
    rw [runTasksFrom_append_dag, hRunNodes]
    simp only [bind, Except.bind, ← hAfterNodesId]
    rw [runTasksFrom_append_dag, hRunStitch]
    simp only [bind, Except.bind, ← hAfterStitchId]; exact hRunRest

-- ============================================================================
-- 8. Top-Level W-Strip Soundness Theorems
-- ============================================================================

private theorem ex_bind_ite_ws {ε α β : Type} {c : Prop} [Decidable c]
    {x y : Except ε α} {f : α → Except ε β} {b : β}
    (h : (if c then x >>= f else y >>= f) = .ok b) : ∃ a, f a = .ok b := by
  by_cases hc : c <;> (simp only [hc, ↓reduceIte] at h; obtain ⟨a, _, hf⟩ := ProofHelpers.except_bind_ok h; exact ⟨a, hf⟩)

/-- Reusable Translation Validator soundness theorem for W/sequence-stripped (`stripAxis = 3`)
    multi-output DAGs (`validateWStripDagHwx`), supporting `[1, C, 1, 1]` / `[1, 1, 1, 1]`
    broadcast inputs and bundled static constants under the non-NaN runtime input precondition
    required by `w_slice` (`neNorm`). -/
theorem validateWStripDagHwx_sound
    (aneIn aneOut : AneProgram) (hwx : ByteArray) (info : HwxInfo)
    (strict : Bool := false)
    (desc : MultiDagAneDesc)
    (hDesc : extractMultiDagAne? aneIn = some desc)
    (hVal : validateWStripDagHwx aneIn aneOut hwx info strict = .ok ())
    (xs : desc.Inputs)
    (hNonNaN : ∀ (ii : Fin desc.runtimeInputs.size)
      (ch : Fin desc.runtimeInputs[ii].dims.c) (r : Fin desc.runtimeInputs[ii].dims.h) (col : Fin desc.runtimeInputs[ii].dims.w),
      isF16NaN (xs ii ch r col) = false) :
    ∃ y, Machine.runProgram hwx info (desc.hwxInputSurfaces xs) = .ok #[y] ∧
      ∀ (oi : Fin desc.outputs.size)
        (ch : Fin desc.outputs[oi].dims.c) (r : Fin desc.outputs[oi].dims.h)
        (col : Fin desc.outputs[oi].dims.w),
        elemAt desc.outputs[oi].dims (packedOutOffset desc.outputs oi.val) y ch r col =
          some (desc.eval (extractMultiDagAne_valid hDesc) xs oi ch r col) := by
  unfold validateWStripDagHwx at hVal; rw [hDesc] at hVal
  refine ebind hVal fun _ _ hVal0 => ?_; clear hVal
  refine ebind5 hVal0 fun _ _ _ _ out0Spec _ _ hStripWOk _ _ hVal1 => ?_; clear hVal0
  have hStripWOk := guardOk_ok_dag hStripWOk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hStripWOk
  refine ebind5 hVal1 fun _ _ _ _ _ hOut0DimsB hSCountB hInsLoop hOutsLoop hNodesLoop hVal2 => ?_; clear hVal1
  have hOut0Dims := guardOk_ok_dag hOut0DimsB
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hOut0Dims
  have hGt1 : 1 < out0Spec.dims.w := Nat.lt_of_le_of_lt hStripWOk.1 hOut0Dims.2
  refine ebind5 hVal2 fun text tasks _ _ _ hSlice hDecode hTGe hInSzB hOutSzB hVal3 => ?_; clear hVal2
  refine ebind3 hVal3 fun _ _ out0 hInNdB hOutNdB hOut0 hVal4 => ?_; clear hVal3
  dsimp only at hVal4; obtain ⟨_, hVal5⟩ := ex_bind_ite_ws hVal4; clear hVal4
  refine ebind hVal5 fun baseLoc hBaseLoc hLoop => ?_; clear hVal5
  rw [← Array.forIn_toList] at hInsLoop hOutsLoop hNodesLoop
  have hSCountEq := beq_iff_eq.mp (guardOk_ok_dag hSCountB)
  have hInEach : ∀ inp ∈ desc.inputs.toList,
      (inp.dims.h = 1 ∧ (inp.dims.w = out0Spec.dims.w ∨ inp.dims.w = 1)) ∧
      (inp.isStatic = true → inp.dims.w = out0Spec.dims.w →
        ∃ ws, inp.staticData? = some ws ∧ ws.all f16NotNaN = true) := fun inp hm => by
    have hStep := forIn_list_except_unit hInsLoop inp hm
    unfold checkWStripInputEligible at hStep
    obtain ⟨hD, hRest⟩ := bind_guard_ok hStep
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hD
    refine ⟨hD, fun hSt hW => ?_⟩
    simp only [hSt, hW, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hRest
    obtain ⟨ws, hWs, hRest2⟩ := ProofHelpers.except_bind_ok hRest
    exact ⟨ws, requireSome_ok_dag hWs, guardOk_ok_dag hRest2⟩
  have hAllInsH : ∀ inp ∈ desc.inputs.toList, inp.dims.h = 1 ∧ (inp.dims.w = out0Spec.dims.w ∨ inp.dims.w = 1) :=
    fun inp hm => (hInEach inp hm).1
  have hStNonNaN : ∀ inp ∈ desc.inputs.toList, inp.isStatic = true → inp.dims.w = out0Spec.dims.w →
      ∃ ws, inp.staticData? = some ws ∧ ws.all f16NotNaN = true :=
    fun inp hm => (hInEach inp hm).2
  have hAllOutsH : ∀ oi : Fin desc.outputs.size, (desc.outputs[oi]'oi.isLt).dims.h = 1 ∧ (desc.outputs[oi]'oi.isLt).dims.w = out0Spec.dims.w := fun oi => by
    have := guardOk_ok_dag (forIn_list_except_unit hOutsLoop (desc.outputs[oi]'oi.isLt) (Array.getElem_mem_toList oi.isLt))
    simpa only [Bool.and_eq_true, beq_iff_eq] using this
  have hEligAll := forIn_list_except_unit hNodesLoop
  have hInSz := beq_iff_eq.mp (guardOk_ok_dag hInSzB)
  have hOutsEq := array_eq_singleton_of_size_one (beq_iff_eq.mp (guardOk_ok_dag hOutSzB)) (requireSome_ok_dag hOut0)
  have hInNdB := guardOk_ok_dag hInNdB; have hOutNdB := guardOk_ok_dag hOutNdB
  rcases extractMultiDagAne_valid hDesc with ⟨_, _, _, _, hIdNd, hInPos, envFinal, hNodesV, hOutsSpec⟩
  obtain ⟨hHwxSz, hHwxAllSz, hBaseMatch0⟩ :=
    init_dag_progState xs hInSz hOutsEq hInNdB hIdNd hInPos hBaseLoc (fun hc => by cases hc)
  let st0 : ProgState := {
    inputs := (info.surfaces.filter (·.direction == .input)).zip (desc.hwxInputSurfaces xs)
    outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
    l2 := #[], scratch := #[]
  }
  obtain ⟨vEnvRawOut, hEvRaw, hShapesRaw⟩ := evalDagNodes_valid (initMultiDagEnv_shapesMatch desc xs) hNodesV
  obtain ⟨vEnvNormOut, hEvNorm, hRelFinal⟩ :=
    evalDagNodes_wStrip_neNorm hEligAll (wStrip_init_norm_rel hNonNaN hStNonNaN) hEvRaw
  obtain ⟨stFinal, hRunAll, ⟨y, hyEq, hAllCols⟩⟩ :=
    validateWStripLoop_sound (st0 := st0) hGt1 hStripWOk.1 hStripWOk.2 hSCountEq hAllInsH hAllOutsH hEligAll
      hNodesV (initDagLoc_inputSurf hBaseLoc) hBaseMatch0 hEvNorm aneOut.stripCount 0 0 tasks.toList st0 (Nat.sub_zero _).symm rfl
      ⟨Array.replicate (out0.span.toNat / 2) none, by simp only [st0, hOutsEq, Array.map_singleton],
        fun _ _ _ _ _ _ hCond => by
          rcases hCond with h | ⟨h, _⟩
          · rw [Nat.zero_mul, Nat.min_zero] at h; exact absurd h (Nat.not_lt_zero _)
          · exact absurd h (Nat.not_lt_zero _)⟩ hLoop
  rw [Nat.min_eq_left (hSCountEq ▸ StripHelpers.ceilDiv_mul_ge hStripWOk.1)] at hAllCols
  refine ⟨y, runProgram_of_tasks hSlice hDecode (of_decide_eq_true (guardOk_ok_dag hTGe)) hInNdB hOutNdB
      hHwxSz hHwxAllSz hRunAll hyEq, fun oi ch r col => ?_⟩
  rcases hOutsSpec (desc.outputs[oi]'oi.isLt) (Array.getElem_mem_toList oi.isLt) with ⟨hOutNone0, hOutShape⟩
  obtain ⟨tRaw, htRawLu⟩ := hShapesRaw (desc.outputs[oi]'oi.isLt).id (desc.outputs[oi]'oi.isLt).dims hOutShape
  obtain ⟨tNorm, htNormLu, htEqOfNone, _⟩ := hRelFinal (desc.outputs[oi]'oi.isLt).id (desc.outputs[oi]'oi.isLt).dims tRaw htRawLu
  obtain rfl : tNorm = tRaw := htEqOfNone hOutNone0
  have hEvalEq : desc.evalTensor xs oi = some tNorm := by
    unfold MultiDagAneDesc.evalTensor; rw [hEvRaw]; dsimp only; rw [htRawLu]; simp only [↓reduceDIte]
  rw [show desc.eval (extractMultiDagAne_valid hDesc) xs oi = tNorm by unfold MultiDagAneDesc.eval; simp only [hEvalEq, Option.get_some]]
  exact hAllCols oi tNorm htNormLu ch r col (Or.inl ((hAllOutsH oi).2 ▸ col.isLt))

/-- When `validateWStripDagHwx` succeeds with `strict = true`, `aneIn` is guaranteed to be a
    `MultiDagAneProgram`. -/
theorem validateWStripDagHwx_strict_extract
    {aneIn aneOut : AneProgram} {hwx : ByteArray} {info : HwxInfo}
    (hVal : validateWStripDagHwx aneIn aneOut hwx info true = .ok ()) :
    MultiDagAneProgram aneIn := by
  unfold validateWStripDagHwx at hVal
  cases hExt : extractMultiDagAne? aneIn with
  | none => rw [hExt] at hVal; cases hVal
  | some _ => simp only [MultiDagAneProgram, hExt, Option.isSome_some]

end Vane.Proofs
