module

public import Vane.IR.Passes.LayoutLift
public import Vane.IR.Rewrite
public import Vane.Spec.CoreFp16Sem
import Vane.Proofs.CoreIR
import Vane.Proofs.Fp16Helpers
import Vane.Proofs.ProofHelpers
import Vane.Proofs.ViewSimplify

public section

/-!
# Formal 0-ULP Soundness of Selective Channels-First Layout Lifting (`Vane.Proofs.LayoutLift`)

Proves:
1. Unconditional scalar identity `nePoolScaleMul (q15ToFp16 acc) 0x3c00 = q15ToFp16 acc` and
   exact `1×1` Conv ↔ `MatMul` cell equality `evalNeConvPixel_1x1_eq_evalNeMatmulCell`;
2. `WellFormed` preservation (`wellFormed_layoutLiftCore`) and input preservation
   (`layoutLiftCore_inputs`);
3. Exact 0-ULP forward semantic refinement (`layoutLiftCore_sound`) for any `OpSemantics`
   satisfying `LayoutLiftSem` (covering both `coreFp16QuantSem` and `onnxCoreQuantSem`).
-/

namespace Vane.Proofs

open Vane.IR
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.Fp16Helpers
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. Exact Scalar Identity `nePoolScaleMul (q15ToFp16 acc) 0x3c00 = q15ToFp16 acc`
-- ============================================================================

private theorem log2_mul_1024 {f : Nat} (hf : 0 < f) :
    Nat.log2 (f * 1024) = Nat.log2 f + 10 := by
  have hne : f * 1024 ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hf (by decide))
  have hlo : 2 ^ (Nat.log2 f + 10) ≤ f * 1024 := by
    rw [Nat.pow_add, show (2 ^ 10 : Nat) = 1024 from rfl]
    exact Nat.mul_le_mul_right 1024 (Nat.log2_self_le (Nat.ne_of_gt hf))
  have hhi : f * 1024 < 2 ^ (Nat.log2 f + 10 + 1) := by
    rw [show Nat.log2 f + 10 + 1 = (Nat.log2 f + 1) + 10 by omega,
        Nat.pow_add, show (2 ^ 10 : Nat) = 1024 from rfl]
    exact Nat.mul_lt_mul_of_pos_right ((Nat.log2_lt (Nat.ne_of_gt hf)).mp (Nat.lt_succ_self _)) (by decide)
  have hge : Nat.log2 f + 10 ≤ Nat.log2 (f * 1024) := (Nat.le_log2 hne).mpr hlo
  have hlt : Nat.log2 (f * 1024) < Nat.log2 f + 10 + 1 := (Nat.log2_lt hne).mpr hhi
  omega

private theorem log2_lt_10_of_lt_1024 {f : Nat} (hf : f < 1024) : Nat.log2 f < 10 := by
  by_cases h0 : f = 0
  · subst h0; decide
  · exact (Nat.log2_lt h0).mpr (by simpa using hf)

private theorem scaleRna_mul_pow2_div (a k : Nat) :
    (a * 2 ^ k + 2 ^ k / 2) / 2 ^ k = a := by
  have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hhalf : 2 ^ k / 2 < 2 ^ k := Nat.div_lt_self hp (by decide)
  exact mul_add_div hhalf

private theorem f16Exact_ofBits_one : F16Exact.ofBits 0x3c00 = ⟨false, 1024, -10⟩ := rfl

private theorem u16_shr15_eq_one_iff (u : UInt16) :
    (u >>> 15 == 1) = decide (32768 ≤ u.toNat) := by
  have hnat : (u >>> 15).toNat = u.toNat / 32768 := by
    rw [UInt16.toNat_shiftRight, show (15 : UInt16).toNat % 16 = 15 from rfl,
        Nat.shiftRight_eq_div_pow]
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  by_cases h : 32768 ≤ u.toNat
  · have hq : u.toNat / 32768 = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have h1 : (u >>> 15) = 1 := u16_eq_of_toNat (hnat.trans hq)
    simp [h1, h]
  · have hq : u.toNat / 32768 = 0 := Nat.div_eq_of_lt (by omega)
    have h0 : (u >>> 15) = 0 := u16_eq_of_toNat (hnat.trans hq)
    simp [h0, h]

private theorem u16_reconstruct (u : UInt16) :
    let sign : Nat := if u >>> 15 == 1 then 0x8000 else 0
    let e := ((u >>> 10) &&& 0x1f).toNat
    let f := (u &&& 0x3ff).toNat
    (sign + e * 1024 + f).toUInt16 = u := by
  dsimp only
  apply u16_eq_of_toNat
  rw [u16_shr15_eq_one_iff, u16_expRaw_toNat, u16_and_3ff_toNat, nat_toUInt16_toNat]
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  have h1 : (u.toNat % 32768) / 1024 * 1024 + (u.toNat % 32768) % 1024 = u.toNat % 32768 := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod (u.toNat % 32768) 1024
  have hmod : (u.toNat % 32768) % 1024 = u.toNat % 1024 := by
    have : 1024 ∣ 32768 := ⟨32, rfl⟩
    exact Nat.mod_mod_of_dvd u.toNat this
  rw [hmod] at h1
  by_cases hs : 32768 ≤ u.toNat
  · simp only [decide_eq_true hs, ↓reduceIte]
    have hdecomp : u.toNat = 32768 + u.toNat % 32768 := by omega
    rw [Nat.add_assoc, h1, ← hdecomp, Nat.mod_eq_of_lt hlt]
  · simp only [decide_eq_false hs, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [h1, Nat.mod_eq_of_lt (by omega : u.toNat < 32768), Nat.mod_eq_of_lt hlt]

private theorem neNorm_eq_self_exp31 {u : UInt16} (h : neNorm u = u)
    (h31 : (u &&& 0x7c00) = 0x7c00) : u = 0x7c00 ∨ u = 0xfc00 := by
  unfold neNorm at h
  have hne : u ≠ 0x8000 := by
    intro heq; subst heq; cases h31
  rw [beq_false_of_ne hne, h31] at h
  simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at h
  have hge31 : 31744 ≤ u.toNat % 32768 := by
    have h7 := u16_and_7c00_eq_iff u
    rw [beq_iff_eq.mpr h31] at h7
    exact of_decide_eq_true h7.symm
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  have hfcNat : (u &&& 0xfc00).toNat = (u.toNat / 1024) * 1024 := by
    rw [UInt16.toNat_and, show (0xfc00 : UInt16).toNat = 63 * 1024 from rfl]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    have hq : u.toNat / 1024 < 64 := by omega
    have h1024 : 1024 = 2 ^ 10 := rfl
    have h63 : 63 = 2 ^ 6 - 1 := rfl
    rw [h1024, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    by_cases hi : 10 ≤ i
    · simp only [ge_iff_le, hi, decide_true, Bool.true_and]
      rw [h63, Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
      by_cases hi16 : i - 10 < 6
      · simp only [hi16, decide_true, Bool.and_true]
        congr 1; omega
      · simp only [hi16, decide_false, Bool.and_false]
        have hlt1 : u.toNat < 2 ^ i := Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 16 ≤ i))
        rw [show i - 10 + 10 = i by omega]
        exact (Nat.testBit_lt_two_pow hlt1).symm
    · simp [hi]
  by_cases hs : u.toNat < 32768
  · left
    apply u16_eq_of_toNat
    rw [← h, hfcNat]
    have hmod : u.toNat % 32768 = u.toNat := Nat.mod_eq_of_lt hs
    have hd : u.toNat / 1024 = 31 := by omega
    rw [hd]; rfl
  · right
    apply u16_eq_of_toNat
    rw [← h, hfcNat]
    have hd : u.toNat / 1024 = 63 := by omega
    rw [hd]; rfl

private theorem neNorm_eq_self_ne_negZero {u : UInt16} (h : neNorm u = u) : u ≠ 0x8000 := by
  intro heq; subst heq; cases h

private theorem round16_subnormal_mul1024 (neg : Bool) (f : Nat) (hf0 : f ≠ 0) (hfLt : f < 1024) :
    F16Exact.round16 ⟨neg, f * 1024, -34⟩ = ((if neg then 0x8000 else 0) + f).toUInt16 := by
  have hfPos : 0 < f := Nat.pos_of_ne_zero hf0
  have hmNe : f * 1024 ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hfPos (by decide))
  have hLog : Nat.log2 (f * 1024) = Nat.log2 f + 10 := log2_mul_1024 hfPos
  have hLogLt : Nat.log2 f < 10 := log2_lt_10_of_lt_1024 hfLt
  have hfBound : f < 2 ^ (Nat.log2 f + 1) := (Nat.log2_lt hf0).mp (Nat.lt_succ_self _)
  generalize Nat.log2 f = lf at hLog hLogLt hfBound
  have hSub1 : (10 : Int) - ((lf + 10 : Nat) : Int) = -(lf : Int) := by omega
  have hn1 : scaleRna (f * 1024) (10 - ((lf + 10 : Nat) : Int)) = f * 2 ^ (10 - lf) := by
    rw [hSub1]
    unfold scaleRna
    by_cases hlf0 : lf = 0
    · simp [hlf0]
    · have hng : ¬ (-(lf : Int) ≥ 0) := by omega
      simp only [hng, ↓reduceIte, Int.neg_neg, Int.toNat_natCast]
      have hfac : f * 1024 = (f * 2 ^ (10 - lf)) * 2 ^ lf := by
        rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hLogLt)]
      rw [hfac]
      exact scaleRna_mul_pow2_div _ _
  have hn1Lt : f * 2 ^ (10 - lf) < 2048 := by
    have hmul := Nat.mul_lt_mul_of_pos_right hfBound (Nat.pow_pos (a := 2) (n := 10 - lf) (by decide))
    rw [← Nat.pow_add, show lf + 1 + (10 - lf) = 11 by omega] at hmul
    exact hmul
  have hn1Ne : (f * 2 ^ (10 - lf) == 2048) = false := beq_false_of_ne (Nat.ne_of_lt hn1Lt)
  have heVal : ((lf + 10 : Nat) : Int) + (-34 : Int) = (lf : Int) - 24 := by omega
  have hNot16 : ¬ ((lf : Int) - 24 ≥ 16) := by omega
  have hNotM14 : ¬ ((lf : Int) - 24 ≥ -14) := by omega
  have hn2 : scaleRna (f * 2 ^ (10 - lf)) ((lf : Int) - 24 + 14) = f := by
    unfold scaleRna
    have hNeg : ¬ ((lf : Int) - 24 + 14 ≥ 0) := by omega
    have hToNat : (-((lf : Int) - 24 + 14)).toNat = 10 - lf := by omega
    simp only [hNeg, ↓reduceIte, hToNat]
    exact scaleRna_mul_pow2_div f (10 - lf)
  unfold F16Exact.round16
  dsimp only
  rw [beq_false_of_ne hmNe, hLog]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hn1, hn1Ne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [heVal]
  simp only [hNot16, hNotM14, ↓reduceIte]
  rw [hn2, beq_false_of_ne hf0]
  simp only [Bool.false_eq_true, ↓reduceIte]

private theorem round16_normal_mul1024 (neg : Bool) (e f : Nat) (hePos : 0 < e) (heLt : e < 31) (hfLt : f < 1024) :
    F16Exact.round16 ⟨neg, (1024 + f) * 1024, (e : Int) - 25 + -10⟩ =
    ((if neg then 0x8000 else 0) + e * 1024 + f).toUInt16 := by
  have hmNe : (1024 + f) * 1024 ≠ 0 := by omega
  have hLog : Nat.log2 ((1024 + f) * 1024) = 20 := by
    have hlo : 2 ^ 20 ≤ (1024 + f) * 1024 := by omega
    have hhi : (1024 + f) * 1024 < 2 ^ 21 := by omega
    have h1 : 20 ≤ Nat.log2 ((1024 + f) * 1024) := (Nat.le_log2 hmNe).mpr hlo
    have h2 : Nat.log2 ((1024 + f) * 1024) < 21 := (Nat.log2_lt hmNe).mpr hhi
    omega
  have hn1 : scaleRna ((1024 + f) * 1024) (10 - ((20 : Nat) : Int)) = 1024 + f := by
    unfold scaleRna
    have hng : ¬ ((10 : Int) - ((20 : Nat) : Int) ≥ 0) := by omega
    simp only [hng, ↓reduceIte]
    exact scaleRna_mul_pow2_div (1024 + f) 10
  have hn1Ne : (1024 + f == 2048) = false := beq_false_of_ne (by omega)
  have heVal : ((20 : Nat) : Int) + ((e : Int) - 25 + -10) = (e : Int) - 15 := by omega
  have hNot16 : ¬ ((e : Int) - 15 ≥ 16) := by omega
  have hGeM14 : (e : Int) - 15 ≥ -14 := by omega
  have hToNat : ((e : Int) - 15 + 15).toNat = e := by omega
  have hSubF : 1024 + f - 1024 = f := by omega
  unfold F16Exact.round16
  dsimp only
  rw [beq_false_of_ne hmNe, hLog]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hn1, hn1Ne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [heVal]
  simp only [hNot16, hGeM14, ↓reduceIte]
  rw [hToNat, hSubF]

/-- For every `neNorm`-invariant FP16 word `u`, `nePoolScaleMul u 0x3c00 = u`. -/
theorem nePoolScaleMul_one_of_neNorm (u : UInt16) (hNorm : neNorm u = u) :
    nePoolScaleMul u 0x3c00 = u := by
  unfold nePoolScaleMul
  by_cases h31 : (u &&& 0x7c00) = 0x7c00
  · simp only [h31, beq_self_eq_true, ↓reduceIte]
    rcases neNorm_eq_self_exp31 hNorm h31 with rfl | rfl <;> rfl
  · simp only [beq_false_of_ne h31, Bool.false_eq_true, ↓reduceIte]
    have hExpLt31 : ((u >>> 10) &&& 0x1f).toNat < 31 := by
      have h7 := u16_and_7c00_eq_iff u
      rw [beq_false_of_ne h31] at h7
      have hlt : ¬ (31744 ≤ u.toNat % 32768) := by
        intro hge; rw [decide_eq_true hge] at h7; cases h7
      rw [u16_expRaw_toNat]; omega
    rw [f16Exact_ofBits_one]
    unfold F16Exact.ofBits
    dsimp only [PeScalar.mul, Bool.bne_false]
    generalize heDef : ((u >>> 10) &&& 0x1f).toNat = e at hExpLt31 ⊢
    generalize hfDef : (u &&& 0x3ff).toNat = f
    have hfLt : f < 1024 := by
      rw [← hfDef, u16_and_3ff_toNat]; exact Nat.mod_lt _ (by decide)
    have hrec : ((if u >>> 15 == 1 then 0x8000 else 0) + e * 1024 + f).toUInt16 = u := by
      rw [← heDef, ← hfDef]; exact u16_reconstruct u
    by_cases he0 : e = 0
    · simp only [he0, beq_self_eq_true, ↓reduceIte]
      by_cases hf0 : f = 0
      · have hu0 : u = 0x0000 := by
          simp only [he0, hf0, Nat.zero_mul, Nat.add_zero] at hrec
          by_cases hs : (u >>> 15 == 1) = true
          · rw [ite_eq_left hs] at hrec
            exact absurd hrec.symm (neNorm_eq_self_ne_negZero hNorm)
          · rw [ite_eq_right hs] at hrec; exact hrec.symm
        subst hu0
        simp [hf0, F16Exact.round16]
      · rw [show (-24 : Int) + -10 = -34 from rfl, round16_subnormal_mul1024 _ f hf0 hfLt]
        simp only [Bool.bne_false]
        rw [he0, Nat.zero_mul, Nat.add_zero] at hrec
        exact hrec
    · simp only [beq_false_of_ne he0, Bool.false_eq_true, ↓reduceIte]
      rw [round16_normal_mul1024 _ e f (Nat.pos_of_ne_zero he0) hExpLt31 hfLt]
      simp only [Bool.bne_false]
      exact hrec

/-- Unconditional 0-ULP identity: scaling any `q15ToFp16 acc` by `1.0` (`0x3c00`) is the identity. -/
theorem nePoolScaleMul_q15ToFp16_one (acc : MacAcc) :
    nePoolScaleMul (q15ToFp16 acc) 0x3c00 = q15ToFp16 acc :=
  nePoolScaleMul_one_of_neNorm (q15ToFp16 acc) (neNorm_q15ToFp16 acc)

/-- Exact 0-ULP equality between a 1×1 bias-free `evalNeConvPixel` and `evalNeMatmulCell`
    with `scaleBits = 0x3c00` (1.0). -/
theorem evalNeConvPixel_1x1_eq_evalNeMatmulCell
    (s d : Nat) (readIn : Nat → Nat → Nat → UInt16) (weightAt : Nat → Nat → Nat → UInt16)
    (oc ox : Nat) (hox : ox < s) :
    evalNeConvPixel 1 s d 1 1 1 1 0 0 false readIn weightAt (fun _ => 0x0000) oc 0 ox =
    evalNeMatmulCell d 0x3c00 (fun ci => readIn ci 0 ox) (fun ci => weightAt oc ci 0) := by
  unfold evalNeConvPixel evalNeMatmulCell
  rw [nePoolScaleMul_q15ToFp16_one]
  apply congrArg q15ToFp16
  have hTaps : convPhaseTapSlots 1 1 1 1 = #[some 0] := rfl
  have hBias : biasToQ15 0x0000 = { val := 0, posInf := false, negInf := false } := rfl
  rw [hTaps, hBias]
  dsimp only
  apply list_foldl_congr
  intro acc ci _
  rw [← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_nil,
    Nat.mul_one, Nat.add_zero, Nat.zero_div, Nat.zero_mod,
    Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_left (by omega)]
  have h0 : (((0 : Nat) : Int) - ((0 : Nat) : Int)).toNat = 0 := by omega
  have h1 : ((ox : Int) - ((0 : Nat) : Int)).toNat = ox := by omega
  rw [h0, h1]

-- ============================================================================
-- 2. `vidMapGet`/`vidMapSet`, `maxVidInGraph`, and `transposeFp162D` Lemmas
-- ============================================================================

theorem vidMapSet_size {α : Type} (m : Array (Option α)) (v : ValueId) (x : α) :
    (vidMapSet m v x).size = m.size := by
  simp [vidMapSet]

theorem vidMapGet_set_eq {α : Type} (m : Array (Option α)) (v : ValueId) (x : α)
    (hv : v < m.size) :
    vidMapGet (vidMapSet m v x) v = some x := by
  unfold vidMapGet vidMapSet
  simp [hv]

theorem vidMapGet_set_ne {α : Type} (m : Array (Option α)) (v u : ValueId) (x : α)
    (hne : u ≠ v) :
    vidMapGet (vidMapSet m v x) u = vidMapGet m u := by
  unfold vidMapGet vidMapSet
  by_cases hu : u < m.size
  · simp [hu, hne.symm]
  · simp [hu]

theorem vidMapGet_replicate_none {α : Type} (n : Nat) (v : ValueId) :
    vidMapGet (Array.replicate n (none : Option α)) v = none := by
  unfold vidMapGet
  split <;> simp

private theorem array_foldl_max_ge_init {α : Type} (f : α → Nat) (a : Array α) (init : Nat) :
    init ≤ a.foldl (fun acc x => max acc (f x)) init := by
  rw [← Array.foldl_toList]
  exact list_foldl_max_ge_init f a.toList init

private theorem array_foldl_max_ge_mem {α : Type} (f : α → Nat) (a : Array α) (init : Nat)
    {x : α} (hx : x ∈ a.toList) :
    f x ≤ a.foldl (fun acc y => max acc (f y)) init := by
  rw [← Array.foldl_toList]
  exact list_foldl_max_ge_mem f a.toList init hx

theorem maxVidInGraph_gt_of_mem_allDefinedIds (g : SSAGraph CoreOp) {v : ValueId}
    (hv : v ∈ g.allDefinedIds) : v < maxVidInGraph g := by
  unfold maxVidInGraph
  unfold SSAGraph.allDefinedIds SSAGraph.inputIds at hv
  have hNodesStep : ∀ (nds : List (IRNode CoreOp)) (init : Nat),
      init ≤ nds.foldl (fun acc nd => nd.outputs.foldl (fun acc2 o => max acc2 (o.1 + 1)) acc) init := by
    intro nds
    induction nds with
    | nil => intro init; exact Nat.le_refl _
    | cons nd rest ih =>
      intro init
      exact Nat.le_trans (array_foldl_max_ge_init (fun o : ValueId × TensorType => o.1 + 1) nd.outputs init) (ih _)
  have hNodesMem : ∀ (nds : List (IRNode CoreOp)) (init : Nat) (nd : IRNode CoreOp) (o : ValueId × TensorType),
      nd ∈ nds → o ∈ nd.outputs.toList →
      o.1 + 1 ≤ nds.foldl (fun acc nd => nd.outputs.foldl (fun acc2 o => max acc2 (o.1 + 1)) acc) init := by
    intro nds
    induction nds with
    | nil => intro _ _ _ h; cases h
    | cons hd tl ih =>
      intro init nd o hnd ho
      rcases List.mem_cons.mp hnd with rfl | htl
      · exact Nat.le_trans (array_foldl_max_ge_mem (fun o : ValueId × TensorType => o.1 + 1) nd.outputs init ho)
          (hNodesStep tl _)
      · exact ih _ nd o htl ho
  rw [← Array.foldl_toList]
  rcases List.mem_append.mp hv with hIn | hNd
  · obtain ⟨e, heMem, rfl⟩ := List.mem_map.mp hIn
    have h1 := array_foldl_max_ge_mem (fun e : ValueId × String × TensorType => e.1 + 1) g.inputs 0 heMem
    exact Nat.le_trans h1 (hNodesStep g.nodes.toList _)
  · obtain ⟨nd, hndMem, hvOut⟩ := List.mem_flatMap.mp hNd
    obtain ⟨o, hoMem, rfl⟩ := List.mem_map.mp hvOut
    exact hNodesMem g.nodes.toList _ nd o hndMem hoMem

private theorem byteArray_getBang_eq (bs : ByteArray) (i : Nat) (hi : i < bs.size) :
    bs.get! i = bs[i]'hi := by
  change bs.data[i]! = bs.data[i]'hi
  exact getElem!_pos bs.data i hi

private theorem array_getD_of_lt {α : Type} (a : Array α) (i : Nat) (d : α) (hi : i < a.size) :
    a.getD i d = a[i]'hi := by
  simp [Array.getD, hi]

theorem transposeFp162D_size (bs : ByteArray) (rows cols : Nat)
    (hr : 0 < rows) (hc : 0 < cols) (hsz : bs.size = 2 * (rows * cols)) :
    (transposeFp162D bs rows cols).size = 2 * (cols * rows) := by
  unfold transposeFp162D
  have hCond : (rows == 0 || cols == 0 || bs.size != 2 * (rows * cols)) = false := by
    simp [Nat.ne_of_gt hr, Nat.ne_of_gt hc, hsz]
  rw [hCond]
  simp [ByteArray.size]

theorem f16BytesToWords_transposeFp162D (bs : ByteArray) (rows cols : Nat)
    (hr : 0 < rows) (hc : 0 < cols) (hsz : bs.size = 2 * (rows * cols))
    (co ci : Nat) (hco : co < cols) (hci : ci < rows) :
    (f16BytesToWords (transposeFp162D bs rows cols)).getD (co * rows + ci) 0x0000 =
    (f16BytesToWords bs).getD (ci * cols + co) 0x0000 := by
  have hDstSz : (transposeFp162D bs rows cols).size = 2 * (cols * rows) :=
    transposeFp162D_size bs rows cols hr hc hsz
  have hDstMul : co * rows + ci < cols * rows := mul_add_lt_mul hco hci
  have hSrcMul : ci * cols + co < rows * cols := mul_add_lt_mul hci hco
  have hDstIdx : co * rows + ci < (f16BytesToWords (transposeFp162D bs rows cols)).size := by
    simp only [f16BytesToWords, Array.size_ofFn, hDstSz]; omega
  have hSrcIdx : ci * cols + co < (f16BytesToWords bs).size := by
    simp only [f16BytesToWords, Array.size_ofFn, hsz]; omega
  rw [array_getD_of_lt _ _ _ hDstIdx, array_getD_of_lt _ _ _ hSrcIdx]
  simp only [f16BytesToWords, Array.getElem_ofFn]
  have hCond : (rows == 0 || cols == 0 || bs.size != 2 * (rows * cols)) = false := by
    simp [Nat.ne_of_gt hr, Nat.ne_of_gt hc, hsz]
  have hB0Dst : 2 * (co * rows + ci) < (transposeFp162D bs rows cols).size := by omega
  have hB1Dst : 2 * (co * rows + ci) + 1 < (transposeFp162D bs rows cols).size := by omega
  have hB0Src : 2 * (ci * cols + co) < bs.size := by omega
  have hB1Src : 2 * (ci * cols + co) + 1 < bs.size := by omega
  have hByte0 : (transposeFp162D bs rows cols)[2 * (co * rows + ci)]'hB0Dst =
      bs[2 * (ci * cols + co)]'hB0Src := by
    change (transposeFp162D bs rows cols).data[2 * (co * rows + ci)]'hB0Dst = bs[2 * (ci * cols + co)]'hB0Src
    simp only [transposeFp162D, hCond, Bool.false_eq_true, ↓reduceIte, Array.getElem_ofFn]
    have hDiv : (2 * (co * rows + ci)) / 2 = co * rows + ci := by omega
    have hMod : (2 * (co * rows + ci)) % 2 = 0 := by omega
    rw [hDiv, hMod, mul_add_div hci, mul_add_mod hci, Nat.add_zero]
    exact byteArray_getBang_eq bs _ hB0Src
  have hByte1 : (transposeFp162D bs rows cols)[2 * (co * rows + ci) + 1]'hB1Dst =
      bs[2 * (ci * cols + co) + 1]'hB1Src := by
    change (transposeFp162D bs rows cols).data[2 * (co * rows + ci) + 1]'hB1Dst = bs[2 * (ci * cols + co) + 1]'hB1Src
    simp only [transposeFp162D, hCond, Bool.false_eq_true, ↓reduceIte, Array.getElem_ofFn]
    have hDiv : (2 * (co * rows + ci) + 1) / 2 = co * rows + ci := by omega
    have hMod : (2 * (co * rows + ci) + 1) % 2 = 1 := by omega
    rw [hDiv, hMod, mul_add_div hci, mul_add_mod hci]
    exact byteArray_getBang_eq bs _ hB1Src
  rw [hByte0, hByte1]

theorem f16BytesToWords_append_left (a b : ByteArray) (na nb i : Nat)
    (ha : a.size = 2 * na) (hb : b.size = 2 * nb) (hi : i < na) :
    (f16BytesToWords (a ++ b)).getD i 0x0000 = (f16BytesToWords a).getD i 0x0000 := by
  have hSz : (a ++ b).size = 2 * (na + nb) := by rw [ByteArray.size_append, ha, hb]; omega
  rw [array_getD_of_lt _ _ _ (by simp [f16BytesToWords, hSz]; omega),
      array_getD_of_lt _ _ _ (by simp [f16BytesToWords, ha]; omega)]
  simp only [f16BytesToWords, Array.getElem_ofFn]
  rw [ByteArray.getElem_append_left (by omega : 2 * i < a.size),
      ByteArray.getElem_append_left (by omega : 2 * i + 1 < a.size)]

theorem f16BytesToWords_append_right (a b : ByteArray) (na nb i : Nat)
    (ha : a.size = 2 * na) (hb : b.size = 2 * nb) (hi : i < nb) :
    (f16BytesToWords (a ++ b)).getD (na + i) 0x0000 = (f16BytesToWords b).getD i 0x0000 := by
  have hSz : (a ++ b).size = 2 * (na + nb) := by rw [ByteArray.size_append, ha, hb]; omega
  rw [array_getD_of_lt _ _ _ (by simp [f16BytesToWords, hSz]; omega),
      array_getD_of_lt _ _ _ (by simp [f16BytesToWords, hb]; omega)]
  simp only [f16BytesToWords, Array.getElem_ofFn]
  have h1 : (a ++ b)[2 * (na + i)]'(by omega) = b[2 * i]'(by omega) := by
    rw [ByteArray.getElem_append_right (by omega : a.size ≤ 2 * (na + i))]
    congr 1; omega
  have h2 : (a ++ b)[2 * (na + i) + 1]'(by omega) = b[2 * i + 1]'(by omega) := by
    rw [ByteArray.getElem_append_right (by omega : a.size ≤ 2 * (na + i) + 1)]
    congr 1; omega
  rw [h1, h2]

theorem f16BytesToWords_extract_zero (bs : ByteArray) (k i : Nat)
    (hk : 2 * k ≤ bs.size) (hi : i < k) :
    (f16BytesToWords (bs.extract 0 (2 * k))).getD i 0x0000 = (f16BytesToWords bs).getD i 0x0000 := by
  have hSz : (bs.extract 0 (2 * k)).size = 2 * k := by
    rw [ByteArray.size_extract, Nat.min_eq_left hk]; omega
  rw [array_getD_of_lt _ _ _ (by simp [f16BytesToWords, hSz]; omega),
      array_getD_of_lt _ _ _ (by simp [f16BytesToWords]; omega)]
  simp only [f16BytesToWords, Array.getElem_ofFn]
  have h1 : (bs.extract 0 (2 * k))[2 * i]'(by omega) = bs[2 * i]'(by omega) := by
    rw [ByteArray.getElem_extract (by omega)]; simp
  have h2 : (bs.extract 0 (2 * k))[2 * i + 1]'(by omega) = bs[2 * i + 1]'(by omega) := by
    rw [ByteArray.getElem_extract (by omega)]; simp
  rw [h1, h2]

-- ============================================================================
-- 3. Semantic Relations, View Lemmas, & Compute Op Commutation
-- ============================================================================

/-- Unified semantic interface covering both `coreFp16QuantSem` and `onnxCoreQuantSem`. -/
structure LayoutLiftSem (sem : OpSemantics CoreOp CoreQuantScalar) : Prop where
  viewLaw : CoreViewLawful sem
  nonLut : ∀ op ins outTys, (∀ act, op ≠ .lut act) →
    sem.evalOp op ins outTys = coreFp16QuantSem.evalOp op ins outTys
  lutEval : ∃ f : NeActOpDesc → UInt16 → UInt16,
    ∀ act x outTy,
      sem.evalOp (.lut act) [liftFp16Tensor x] [outTy] =
        (if outTy.dtype != .fp16 then none
         else match extractNeActOp? act, hOut : logicalToDims? outTy.shape.toList with
          | some actOp, some outD =>
            if hsh : x.shape = outTy.shape.toList then
              some [tensorToTensorValLogical outTy.shape.toList outD hOut
                (fun ch r col => f actOp (tensorValToTensorLogical outD x (hsh ▸ hOut) ch r col))]
            else none
          | _, _ => none).map (·.map liftFp16Tensor)
  lutUnlift : ∀ act ins outTys outs,
    sem.evalOp (.lut act) ins outTys = some outs →
    ∃ insF, unliftFp16Tensors? ins = some insF

private theorem unliftFp16Tensor_lift_self (x : TensorVal UInt16) :
    unliftFp16Tensor? (liftFp16Tensor x) = some x := by
  have hall : isAllFp16Tensor (liftFp16Tensor x) = true := by
    unfold isAllFp16Tensor
    rw [List.all_eq_true]; intro i _
    dsimp only [liftFp16Tensor]
    by_cases h : i < shapeProd x.shape <;> simp [h]
  unfold unliftFp16Tensor?
  rw [hall]
  simp [liftFp16Tensor]

theorem coreFp16QuantSem_layoutLiftSem : LayoutLiftSem coreFp16QuantSem where
  viewLaw := mkCoreSemantics_lawful coreFp16QuantEvalCompute coreFp16QuantEvalCompute_len
  nonLut := fun _ _ _ _ => rfl
  lutEval := ⟨NeActOpDesc.eval, fun act x outTy => by
    unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute
    dsimp only
    have hu : unliftFp16Tensors? [liftFp16Tensor x] = some [x] := by
      simp [unliftFp16Tensors?, unliftFp16Tensor_lift_self]
    rw [hu]; rfl⟩
  lutUnlift := fun act ins outTys outs h => by
    unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute at h
    dsimp only at h
    cases hu : unliftFp16Tensors? ins with
    | none => rw [hu] at h; cases h
    | some insF => exact ⟨insF, rfl⟩

/-- Extensionality for `TensorVal α`. -/
private theorem tensorVal_ext {α : Type} {t1 t2 : TensorVal α}
    (hsh : t1.shape = t2.shape)
    (hdata : ∀ (i : Nat) (h1 : i < shapeProd t1.shape) (h2 : i < shapeProd t2.shape),
      t1.data ⟨i, h1⟩ = t2.data ⟨i, h2⟩) : t1 = t2 := by
  cases t1 with | mk s1 d1 =>
  cases t2 with | mk s2 d2 =>
  dsimp only at hsh hdata
  subst hsh
  congr 1; funext idx
  exact hdata idx.val idx.isLt idx.isLt

/-- Exact FP16 constant tensor semantics predicate for `staticMap`. -/
def StaticRel (sh : List Nat) (bs : ByteArray) (t : TensorVal CoreQuantScalar) : Prop :=
  bs.size = 2 * shapeProd sh ∧
  t.shape = sh ∧
  (∀ d ∈ sh, 0 < d) ∧
  ∀ (idx : Fin (shapeProd t.shape)),
    t.data idx = .fp16 ((f16BytesToWords bs).getD idx.val 0x0000)

/-- Exact tokens-first `[1, s, d]` ↔ channels-first `[1, d, 1, s]` transpose relation. -/
def SDCFRel {α : Type} (s d : Nat) (tSD tCF : TensorVal α) : Prop :=
  0 < s ∧ 0 < d ∧
  tSD.shape = [1, s, d] ∧
  tCF.shape = [1, d, 1, s] ∧
  ∀ (si di : Nat) (_hsi : si < s) (_hdi : di < d)
    (h1 : di * s + si < shapeProd tCF.shape)
    (h2 : si * d + di < shapeProd tSD.shape),
    tCF.data ⟨di * s + si, h1⟩ = tSD.data ⟨si * d + di, h2⟩

/-- Exact `[1, d, 1, s]` → `[1, s, 1, d]` (`perm = #[0, 3, 2, 1]`) relation. -/
def Tr0321Rel {α : Type} (s d : Nat) (t4 t4t : TensorVal α) : Prop :=
  0 < s ∧ 0 < d ∧
  t4.shape = [1, d, 1, s] ∧
  t4t.shape = [1, s, 1, d] ∧
  ∀ (si di : Nat) (_hsi : si < s) (_hdi : di < d)
    (h1 : si * d + di < shapeProd t4t.shape)
    (h2 : di * s + si < shapeProd t4.shape),
    t4t.data ⟨si * d + di, h1⟩ = t4.data ⟨di * s + si, h2⟩

/-- Exact axis-1 slice relation on `[1, d, 1, s]`. -/
def SliceC1Rel {α : Type} (off endOff d s : Nat) (t4 tSl : TensorVal α) : Prop :=
  0 < s ∧ 0 < d ∧ off < endOff ∧ endOff ≤ d ∧
  t4.shape = [1, d, 1, s] ∧
  tSl.shape = [1, endOff - off, 1, s] ∧
  ∀ (ci si : Nat) (_hci : ci < endOff - off) (_hsi : si < s)
    (h1 : ci * s + si < shapeProd tSl.shape)
    (h2 : (off + ci) * s + si < shapeProd t4.shape),
    tSl.data ⟨ci * s + si, h1⟩ = t4.data ⟨(off + ci) * s + si, h2⟩

/-- Exact transposed chunk relation on `[1, d, 1, s]` → `[1, s, 1, endOff - off]`. -/
def TrChunkRel {α : Type} (off endOff d s : Nat) (t4 tTr : TensorVal α) : Prop :=
  0 < s ∧ 0 < d ∧ off < endOff ∧ endOff ≤ d ∧
  t4.shape = [1, d, 1, s] ∧
  tTr.shape = [1, s, 1, endOff - off] ∧
  ∀ (si ci : Nat) (_hsi : si < s) (_hci : ci < endOff - off)
    (h1 : si * (endOff - off) + ci < shapeProd tTr.shape)
    (h2 : (off + ci) * s + si < shapeProd t4.shape),
    tTr.data ⟨si * (endOff - off) + ci, h1⟩ = t4.data ⟨(off + ci) * s + si, h2⟩

/-- Exact 4D tokens-first `[1, s, a, b]` view of contiguous channel slice `[off, off + a * b)`
    of channels-first `[1, f, 1, s]` tensor `tCF`:
    `t4[0, si, ai, bi] = tCF[0, off + ai * b + bi, 0, si]`. -/
def QkvViewRel {α : Type} (s f off a b : Nat) (tCF t4 : TensorVal α) : Prop :=
  0 < s ∧ 0 < f ∧ 0 < a ∧ 0 < b ∧ off + a * b ≤ f ∧
  tCF.shape = [1, f, 1, s] ∧
  t4.shape = [1, s, a, b] ∧
  ∀ (si ai bi : Nat) (_hsi : si < s) (_hai : ai < a) (_hbi : bi < b)
    (h1 : (si * a + ai) * b + bi < shapeProd t4.shape)
    (h2 : (off + (ai * b + bi)) * s + si < shapeProd tCF.shape),
    t4.data ⟨(si * a + ai) * b + bi, h1⟩ = tCF.data ⟨(off + (ai * b + bi)) * s + si, h2⟩

/-- Exact `[1, c, w, s]` → `[1, c, s, w]` (`perm = #[0, 1, 3, 2]`) transpose relation. -/
def Tr0132Rel {α : Type} (c w s : Nat) (tSrc tTr : TensorVal α) : Prop :=
  0 < c ∧ 0 < w ∧ 0 < s ∧
  tSrc.shape = [1, c, w, s] ∧
  tTr.shape = [1, c, s, w] ∧
  ∀ (ci si wi : Nat) (_hci : ci < c) (_hsi : si < s) (_hwi : wi < w)
    (h1 : (ci * s + si) * w + wi < shapeProd tTr.shape)
    (h2 : (ci * w + wi) * s + si < shapeProd tSrc.shape),
    tTr.data ⟨(ci * s + si) * w + wi, h1⟩ = tSrc.data ⟨(ci * w + wi) * s + si, h2⟩

/-- Exact axis-2 slice `[off, endOff)` of `transpose #[0, 1, 3, 2]` of `tSrc : [1, c, w, s]`. -/
def SliceH2Rel {α : Type} (c w s off endOff : Nat) (tSrc tSl : TensorVal α) : Prop :=
  0 < c ∧ 0 < w ∧ 0 < s ∧ off < endOff ∧ endOff ≤ s ∧
  tSrc.shape = [1, c, w, s] ∧
  tSl.shape = [1, c, endOff - off, w] ∧
  ∀ (ci ri wi : Nat) (_hci : ci < c) (_hri : ri < endOff - off) (_hwi : wi < w)
    (h1 : (ci * (endOff - off) + ri) * w + wi < shapeProd tSl.shape)
    (h2 : (ci * w + wi) * s + (off + ri) < shapeProd tSrc.shape),
    tSl.data ⟨(ci * (endOff - off) + ri) * w + wi, h1⟩ = tSrc.data ⟨(ci * w + wi) * s + (off + ri), h2⟩

/-- Exact axis-3 slice `[off, endOff)` of `tSrc : [1, c, w, s]` (produced by `transpose #[0, 1, 3, 2]`
    of a `SliceH2Rel` slice). -/
def TrHWChunkRel {α : Type} (c w s off endOff : Nat) (tSrc tCh : TensorVal α) : Prop :=
  0 < c ∧ 0 < w ∧ 0 < s ∧ off < endOff ∧ endOff ≤ s ∧
  tSrc.shape = [1, c, w, s] ∧
  tCh.shape = [1, c, w, endOff - off] ∧
  ∀ (ci wi ri : Nat) (_hci : ci < c) (_hwi : wi < w) (_hri : ri < endOff - off)
    (h1 : (ci * w + wi) * (endOff - off) + ri < shapeProd tCh.shape)
    (h2 : (ci * w + wi) * s + (off + ri) < shapeProd tSrc.shape),
    tCh.data ⟨(ci * w + wi) * (endOff - off) + ri, h1⟩ = tSrc.data ⟨(ci * w + wi) * s + (off + ri), h2⟩

private theorem shapeProd_1_a_b (a b : Nat) : shapeProd [1, a, b] = a * b := by
  simp [shapeProd]

private theorem shapeProd_1_a_1_b (a b : Nat) : shapeProd [1, a, 1, b] = a * b := by
  simp [shapeProd]

private theorem shapeProd_1_a_b_c (a b c : Nat) : shapeProd [1, a, b, c] = a * (b * c) := by
  simp [shapeProd]

private theorem qkvViewRel_of_sdcf_reshape {α : Type} {s f a b : Nat}
    {tSD tCF t4 : TensorVal α}
    (ha : 0 < a) (hb : 0 < b) (hf : f = a * b)
    (hRel : SDCFRel s f tSD tCF)
    (hRsh : evalReshape #[1, s, a, b] tSD = some t4) :
    QkvViewRel s f 0 a b tCF t4 := by
  obtain ⟨hs, hfPos, htSDSh, htCFSh, hData⟩ := hRel
  have hProd : shapeProd (#[1, s, a, b] : Array Nat).toList = shapeProd tSD.shape := by
    rw [htSDSh]; simp [shapeProd, hf]
  have hPos : (#[1, s, a, b] : Array Nat).all (· > 0) = true := by
    rw [← Array.all_toList]; simp [hs, ha, hb]
  unfold evalReshape at hRsh
  rw [dite_eq_left hProd, ite_eq_left hPos] at hRsh
  cases hRsh
  refine ⟨hs, hfPos, ha, hb, by omega, htCFSh, rfl, fun si ai bi hsi hai hbi h1 h2 => ?_⟩
  dsimp only
  have hdiLt : ai * b + bi < f := by rw [hf]; exact mul_add_lt_mul hai hbi
  have hIdxEq : (si * a + ai) * b + bi = si * f + (ai * b + bi) := by
    rw [hf, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have h2' : si * f + (ai * b + bi) < shapeProd tSD.shape := by
    rw [← hIdxEq]; exact hProd ▸ h1
  have hCF := hData si (ai * b + bi) hsi hdiLt (by simpa [Nat.zero_add] using h2) h2'
  have hL : tSD.data ⟨(si * a + ai) * b + bi, hProd ▸ h1⟩ = tSD.data ⟨si * f + (ai * b + bi), h2'⟩ := by
    congr 1; apply Fin.ext; exact hIdxEq
  rw [hL, ← hCF]
  congr 1; apply Fin.ext; simp

private theorem qkvViewRel_of_reshape {α : Type} {s f off a b h dh : Nat}
    {tCF tIn tOut : TensorVal α}
    (hh : 0 < h) (hdh : 0 < dh) (hEq : h * dh = a * b)
    (hRel : QkvViewRel s f off a b tCF tIn)
    (hRsh : evalReshape #[1, s, h, dh] tIn = some tOut) :
    QkvViewRel s f off h dh tCF tOut := by
  obtain ⟨hs, hfPos, ha, hb, hBound, htCFSh, htInSh, hData⟩ := hRel
  have hProd : shapeProd (#[1, s, h, dh] : Array Nat).toList = shapeProd tIn.shape := by
    rw [htInSh]; simp [shapeProd, hEq]
  have hPos : (#[1, s, h, dh] : Array Nat).all (· > 0) = true := by
    rw [← Array.all_toList]; simp [hs, hh, hdh]
  unfold evalReshape at hRsh
  rw [dite_eq_left hProd, ite_eq_left hPos] at hRsh
  cases hRsh
  refine ⟨hs, hfPos, hh, hdh, by omega, htCFSh, rfl, fun si hi ji hsi hhi hji h1 h2 => ?_⟩
  dsimp only
  let m := hi * dh + ji
  have hmLt : m < a * b := by rw [← hEq]; exact mul_add_lt_mul hhi hji
  let ai := m / b
  let bi := m % b
  have hai : ai < a := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hmLt)
  have hbi : bi < b := Nat.mod_lt m hb
  have hmEq : ai * b + bi = m := by
    have := Nat.div_add_mod m b
    rw [Nat.mul_comm] at this; exact this
  have hIdxEq : (si * h + hi) * dh + ji = (si * a + ai) * b + bi := by
    calc (si * h + hi) * dh + ji = si * (h * dh) + m := by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
      _ = si * (a * b) + (ai * b + bi) := by rw [hEq, hmEq]
      _ = (si * a + ai) * b + bi := by rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hInLt : (si * a + ai) * b + bi < shapeProd tIn.shape := by
    rw [← hIdxEq]; exact hProd ▸ h1
  have hStep := hData si ai bi hsi hai hbi hInLt (by simpa [hmEq] using h2)
  have hEqData : tIn.data ⟨(si * h + hi) * dh + ji, hProd ▸ h1⟩ = tIn.data ⟨(si * a + ai) * b + bi, hInLt⟩ := by
    congr 1; apply Fin.ext; exact hIdxEq
  rw [hEqData, hStep]
  congr 1; apply Fin.ext; simp [hmEq, m]

private theorem qkvViewRel_of_slice_axis2 {α : Type} {s f off a b idx : Nat}
    {tCF tIn tSl : TensorVal α}
    (hidx : idx < a)
    (hRel : QkvViewRel s f off a b tCF tIn)
    (hSl : evalSlice #[0, 0, idx, 0] #[1, s, idx + 1, b] #[1, 1, 1, 1] tIn = some tSl) :
    QkvViewRel s f (off + idx * b) 1 b tCF tSl := by
  obtain ⟨hs, hfPos, ha, hb, hBound, htCFSh, htInSh, hData⟩ := hRel
  have hOffBound : off + idx * b + 1 * b ≤ f := by
    have h1 : (idx + 1) * b ≤ a * b := Nat.mul_le_mul_right b hidx
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  cases tIn with | mk shIn dataIn =>
  dsimp only at htInSh hData; subst htInSh
  have hVal : validSliceParams [1, s, a, b] #[0, 0, idx, 0] #[1, s, idx + 1, b] #[1, 1, 1, 1] = true := by
    unfold validSliceParams
    have hR : List.range ([1, s, a, b] : List Nat).length = [0, 1, 2, 3] := rfl
    rw [hR]; simp [hs, hb]; omega
  have hPos : ([1, s, a, b] : List Nat).all (· > 0) = true := by simp [hs, ha, hb]
  have hNPos : 0 < shapeProd [1, s, a, b] := by
    rw [shapeProd_1_a_b_c]; exact Nat.mul_pos hs (Nat.mul_pos ha hb)
  have hOutSh : sliceShape [1, s, a, b] #[0, 0, idx, 0] #[1, s, idx + 1, b] #[1, 1, 1, 1] = [1, s, 1, b] := by
    unfold sliceShape
    have hR : List.range ([1, s, a, b] : List Nat).length = [0, 1, 2, 3] := rfl
    rw [hR]
    simp only [List.map_cons, List.map_nil, sliceAxisDim]
    have h1 : ¬ (s ≤ 0) := by omega
    have h2 : ¬ (idx + 1 ≤ idx) := by omega
    have h3 : ¬ (b ≤ 0) := by omega
    simp [h1, h2, h3]
  unfold evalSlice at hSl
  rw [ite_eq_left (by rw [hVal, hPos]; rfl), dite_eq_left hNPos] at hSl
  cases hSl
  refine ⟨hs, hfPos, Nat.zero_lt_one, hb, hOffBound, htCFSh, hOutSh, fun si ai bi hsi hai hbi h1 h2 => ?_⟩
  have hai0 : ai = 0 := by omega
  subst hai0
  dsimp only
  have hIdxLt : (si * 1 + 0) * b + bi < s * b := by simpa using mul_add_lt_mul hsi hbi
  have hUnf : unflatten (sliceShape [1, s, a, b] #[0, 0, idx, 0] #[1, s, idx + 1, b] #[1, 1, 1, 1]) ((si * 1 + 0) * b + bi) =
      [0, si, 0, bi] := by
    rw [hOutSh]
    simp only [unflatten, shapeProd, Nat.mul_one, Nat.one_mul, Nat.add_zero]
    rw [Nat.div_eq_of_lt (by simpa using hIdxLt), Nat.mod_eq_of_lt (by simpa using hIdxLt),
        mul_add_div hbi, mul_add_mod hbi,
        Nat.div_eq_of_lt hbi, Nat.mod_eq_of_lt hbi, Nat.div_one]
  rw [hUnf]
  have hInC : ((List.range ([1, s, a, b] : List Nat).length).map fun i =>
      (#[0, 0, idx, 0] : Array Nat).getD i 0 +
        ([0, si, 0, bi] : List Nat).getD i 0 * (#[1, 1, 1, 1] : Array Nat).getD i 0) =
      [0, si, idx, bi] := by
    have hR : List.range 4 = [0, 1, 2, 3] := rfl
    change ((List.range 4).map _) = _
    rw [hR]; simp
  rw [hInC]
  have hFl : flatIndex [1, s, a, b] [0, si, idx, bi] = (si * a + idx) * b + bi := by
    simp [flatIndex, shapeProd, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hFlLt : flatIndex [1, s, a, b] [0, si, idx, bi] < shapeProd [1, s, a, b] := by
    rw [hFl, shapeProd_1_a_b_c]
    have h1' : (si * a + idx) * b + bi = si * (a * b) + (idx * b + bi) := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    rw [h1']; exact mul_add_lt_mul hsi (mul_add_lt_mul hidx hbi)
  rw [dite_eq_left hFlLt]
  have hOffEq : off + (idx * b + bi) = off + idx * b + (0 * b + bi) := by omega
  have hStep := hData si idx bi hsi hidx hbi (hFl ▸ hFlLt) (by simpa [hOffEq] using h2)
  have hDataEq : dataIn ⟨flatIndex [1, s, a, b] [0, si, idx, bi], hFlLt⟩ =
      dataIn ⟨(si * a + idx) * b + bi, hFl ▸ hFlLt⟩ := by
    congr 1; apply Fin.ext; exact hFl
  rw [hDataEq, hStep]
  congr 1; apply Fin.ext; dsimp only; rw [hOffEq]

private theorem evalQkvCFExtract_eq_transpose0213 {α : Type} {s f off h dh : Nat}
    {tCF tIn tOrigOut : TensorVal α}
    (hRel : QkvViewRel s f off h dh tCF tIn)
    (hTrOrig : evalTranspose #[0, 2, 1, 3] tIn = some tOrigOut) :
    ∃ tSl tRsh,
      evalSlice #[0, off, 0, 0] #[1, off + h * dh, 1, s] #[1, 1, 1, 1] tCF = some tSl ∧
      tSl.shape = [1, h * dh, 1, s] ∧
      evalReshape #[1, h, dh, s] tSl = some tRsh ∧
      tRsh.shape = [1, h, dh, s] ∧
      evalTranspose #[0, 1, 3, 2] tRsh = some tOrigOut := by
  obtain ⟨hs, hfPos, hh, hdh, hBound, htCFSh, htInSh, hData⟩ := hRel
  have hdKPos : 0 < h * dh := Nat.mul_pos hh hdh
  have hValSl : validSliceParams [1, f, 1, s] #[0, off, 0, 0] #[1, off + h * dh, 1, s] #[1, 1, 1, 1] = true := by
    unfold validSliceParams
    have hR : List.range ([1, f, 1, s] : List Nat).length = [0, 1, 2, 3] := rfl
    rw [hR]; simp [hs, hBound]; omega
  have hPosCF : ([1, f, 1, s] : List Nat).all (· > 0) = true := by simp [hfPos, hs]
  have hNPosCF : 0 < shapeProd [1, f, 1, s] := by simp [shapeProd]; exact Nat.mul_pos hfPos hs
  have hSlSh : sliceShape [1, f, 1, s] #[0, off, 0, 0] #[1, off + h * dh, 1, s] #[1, 1, 1, 1] = [1, h * dh, 1, s] := by
    unfold sliceShape
    have hR : List.range ([1, f, 1, s] : List Nat).length = [0, 1, 2, 3] := rfl
    rw [hR]; simp only [List.map_cons, List.map_nil, sliceAxisDim]
    have h1 : ¬ (off + h * dh ≤ off) := by omega
    have h2 : ¬ (s ≤ 0) := by omega
    simp [h1, h2]
  have hEvSl : ∃ tSl, evalSlice #[0, off, 0, 0] #[1, off + h * dh, 1, s] #[1, 1, 1, 1] tCF = some tSl ∧
      tSl.shape = [1, h * dh, 1, s] ∧
      ∀ (ci si : Nat) (_hci : ci < h * dh) (_hsi : si < s)
        (h1 : ci * s + si < shapeProd tSl.shape) (h2 : (off + ci) * s + si < shapeProd tCF.shape),
        tSl.data ⟨ci * s + si, h1⟩ = tCF.data ⟨(off + ci) * s + si, h2⟩ := by
    cases tCF with | mk shCF dataCF =>
    dsimp only at htCFSh; subst htCFSh
    unfold evalSlice
    rw [ite_eq_left (by rw [hValSl, hPosCF]; rfl), dite_eq_left hNPosCF]
    refine ⟨_, rfl, hSlSh, fun ci si hci hsi h1 h2 => ?_⟩
    dsimp only
    have hIdxLt : ci * s + si < (h * dh) * s := mul_add_lt_mul hci hsi
    have hUnf : unflatten (sliceShape [1, f, 1, s] #[0, off, 0, 0] #[1, off + h * dh, 1, s] #[1, 1, 1, 1]) (ci * s + si) =
        [0, ci, 0, si] := by
      rw [hSlSh]
      simp only [unflatten, shapeProd, Nat.mul_one, Nat.one_mul]
      rw [Nat.div_eq_of_lt hIdxLt, Nat.mod_eq_of_lt hIdxLt,
          mul_add_div hsi, mul_add_mod hsi, Nat.div_eq_of_lt hsi, Nat.mod_eq_of_lt hsi, Nat.div_one]
    rw [hUnf]
    have hInC : ((List.range ([1, f, 1, s] : List Nat).length).map fun i =>
        (#[0, off, 0, 0] : Array Nat).getD i 0 +
          ([0, ci, 0, si] : List Nat).getD i 0 * (#[1, 1, 1, 1] : Array Nat).getD i 0) =
        [0, off + ci, 0, si] := by
      have hR : List.range 4 = [0, 1, 2, 3] := rfl
      change ((List.range 4).map _) = _
      rw [hR]; simp
    rw [hInC]
    have hFl : flatIndex [1, f, 1, s] [0, off + ci, 0, si] = (off + ci) * s + si := by
      simp [flatIndex, shapeProd]
    have hFlLt : flatIndex [1, f, 1, s] [0, off + ci, 0, si] < shapeProd [1, f, 1, s] := by
      rw [hFl]; simp [shapeProd]; exact mul_add_lt_mul (by omega) hsi
    rw [dite_eq_left hFlLt]; congr 1; apply Fin.ext; exact hFl
  obtain ⟨tSl, hSlEq, hSlShEq, hSlData⟩ := hEvSl
  have hRshProd : shapeProd (#[1, h, dh, s] : Array Nat).toList = shapeProd tSl.shape := by
    rw [hSlShEq]; simp [shapeProd, Nat.mul_assoc]
  have hRshPos : (#[1, h, dh, s] : Array Nat).all (· > 0) = true := by
    rw [← Array.all_toList]; simp [hh, hdh, hs]
  let tRsh : TensorVal α := {
    shape := [1, h, dh, s]
    data := fun idx => tSl.data ⟨idx.val, hRshProd ▸ idx.isLt⟩
  }
  have hEvRsh : evalReshape #[1, h, dh, s] tSl = some tRsh := by
    unfold evalReshape; rw [dite_eq_left hRshProd, ite_eq_left hRshPos]
  have hPermCF : isValidPerm #[0, 1, 3, 2] = true := by
    unfold isValidPerm; rw [← Array.all_toList]; rfl
  have hInvCF : invPerm #[0, 1, 3, 2] = #[0, 1, 3, 2] := by decide
  have hPosRsh : ([1, h, dh, s] : List Nat).all (· > 0) = true := by simp [hh, hdh, hs]
  have hNPosRsh : 0 < shapeProd [1, h, dh, s] := by
    rw [shapeProd_1_a_b_c]; exact Nat.mul_pos hh (Nat.mul_pos hdh hs)
  have hOutShCF : transposeShape [1, h, dh, s] #[0, 1, 3, 2] = [1, h, s, dh] := by
    simp [transposeShape]
  have hPermOrig : isValidPerm #[0, 2, 1, 3] = true := by
    unfold isValidPerm; rw [← Array.all_toList]; rfl
  have hInvOrig : invPerm #[0, 2, 1, 3] = #[0, 2, 1, 3] := by decide
  have hPosIn : ([1, s, h, dh] : List Nat).all (· > 0) = true := by simp [hs, hh, hdh]
  have hNPosIn : 0 < shapeProd [1, s, h, dh] := by
    rw [shapeProd_1_a_b_c]; exact Nat.mul_pos hs (Nat.mul_pos hh hdh)
  have hOutShOrig : transposeShape [1, s, h, dh] #[0, 2, 1, 3] = [1, h, s, dh] := by
    simp [transposeShape]
  cases tIn with | mk shIn dataIn =>
  dsimp only at htInSh hData; subst htInSh
  unfold evalTranspose at hTrOrig
  rw [ite_eq_left (by rw [hPermOrig, hPosIn]; rfl), dite_eq_left hNPosIn] at hTrOrig
  cases hTrOrig
  refine ⟨tSl, tRsh, hSlEq, hSlShEq, hEvRsh, rfl, ?_⟩
  unfold evalTranspose
  rw [ite_eq_left (by rw [hPermCF, hPosRsh]; rfl), dite_eq_left hNPosRsh]
  congr 1
  have hShEq : transposeShape [1, h, dh, s] #[0, 1, 3, 2] = transposeShape [1, s, h, dh] #[0, 2, 1, 3] := by
    rw [hOutShCF, hOutShOrig]
  apply tensorVal_ext hShEq
  intro idx hIdxCF hIdxOrig
  dsimp only
  have hIdxLt : idx < h * (s * dh) := by
    rw [hOutShCF, shapeProd_1_a_b_c] at hIdxCF; exact hIdxCF
  let hi := idx / (s * dh)
  let rem := idx % (s * dh)
  let si := rem / dh
  let ji := rem % dh
  have hhi : hi < h := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hIdxLt)
  have hrem : rem < s * dh := Nat.mod_lt idx (Nat.mul_pos hs hdh)
  have hsi : si < s := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hrem)
  have hji : ji < dh := Nat.mod_lt rem hdh
  have hUnf : unflatten [1, h, s, dh] idx = [0, hi, si, ji] := by
    simp only [unflatten, shapeProd, Nat.mul_one]
    rw [Nat.div_eq_of_lt hIdxLt, Nat.mod_eq_of_lt hIdxLt, Nat.div_one]
  have hUnfCF : unflatten (transposeShape tRsh.shape #[0, 1, 3, 2]) idx = [0, hi, si, ji] := by
    change unflatten (transposeShape [1, h, dh, s] #[0, 1, 3, 2]) idx = [0, hi, si, ji]
    rw [hOutShCF]; exact hUnf
  have hUnfOrig : unflatten (transposeShape [1, s, h, dh] #[0, 2, 1, 3]) idx = [0, hi, si, ji] := by
    rw [hOutShOrig]; exact hUnf
  rw [hUnfCF, hUnfOrig, hInvCF, hInvOrig]
  have hInCF : ((List.range tRsh.shape.length).map fun a =>
      ([0, hi, si, ji] : List Nat).getD ((#[0, 1, 3, 2] : Array Nat).getD a 0) 0) = [0, hi, ji, si] := rfl
  have hInOrig : ((List.range ([1, s, h, dh] : List Nat).length).map fun a =>
      ([0, hi, si, ji] : List Nat).getD ((#[0, 2, 1, 3] : Array Nat).getD a 0) 0) = [0, si, hi, ji] := rfl
  rw [hInCF, hInOrig]
  have hFlCF : flatIndex tRsh.shape [0, hi, ji, si] = (hi * dh + ji) * s + si := by
    change flatIndex [1, h, dh, s] [0, hi, ji, si] = _
    simp [flatIndex, shapeProd, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hFlOrig : flatIndex [1, s, h, dh] [0, si, hi, ji] = (si * h + hi) * dh + ji := by
    simp [flatIndex, shapeProd, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hciLt : hi * dh + ji < h * dh := mul_add_lt_mul hhi hji
  have hFlCFLt : flatIndex tRsh.shape [0, hi, ji, si] < shapeProd tRsh.shape := by
    rw [hFlCF]; change (hi * dh + ji) * s + si < shapeProd [1, h, dh, s]
    rw [shapeProd_1_a_b_c, ← Nat.mul_assoc]; exact mul_add_lt_mul hciLt hsi
  have hFlOrigLt : flatIndex [1, s, h, dh] [0, si, hi, ji] < shapeProd [1, s, h, dh] := by
    rw [hFlOrig, shapeProd_1_a_b_c]
    rw [show (si * h + hi) * dh + ji = si * (h * dh) + (hi * dh + ji) by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]]
    exact mul_add_lt_mul hsi hciLt
  rw [dite_eq_left hFlCFLt, dite_eq_left hFlOrigLt]
  dsimp only [tRsh]
  have hSlLt : (hi * dh + ji) * s + si < shapeProd tSl.shape := by
    rw [hSlShEq]; simp [shapeProd]; exact mul_add_lt_mul hciLt hsi
  have hCFLt : (off + (hi * dh + ji)) * s + si < shapeProd tCF.shape := by
    rw [htCFSh]; simp [shapeProd]; exact mul_add_lt_mul (by omega) hsi
  have h1 := hSlData (hi * dh + ji) si hciLt hsi hSlLt hCFLt
  have h2 := hData si hi ji hsi hhi hji (hFlOrig ▸ hFlOrigLt) hCFLt
  have hL : tSl.data ⟨flatIndex [1, h, dh, s] [0, hi, ji, si], hRshProd ▸ hFlCFLt⟩ =
      tSl.data ⟨(hi * dh + ji) * s + si, hSlLt⟩ := by
    congr 1; apply Fin.ext; exact hFlCF
  have hR : dataIn ⟨flatIndex [1, s, h, dh] [0, si, hi, ji], hFlOrigLt⟩ =
      dataIn ⟨(si * h + hi) * dh + ji, hFlOrig ▸ hFlOrigLt⟩ := by
    congr 1; apply Fin.ext; exact hFlOrig
  rw [hL, h1, hR, h2]

private theorem evalTranspose_0321_rel {α : Type} {d s : Nat} (hd : 0 < d) (hs : 0 < s)
    (t : TensorVal α) (hsh : t.shape = [1, d, 1, s]) :
    ∃ t', evalTranspose #[0, 3, 2, 1] t = some t' ∧ Tr0321Rel s d t t' := by
  cases t with | mk sh data =>
  dsimp only at hsh; subst hsh
  have hPerm : isValidPerm #[0, 3, 2, 1] = true := by
    unfold isValidPerm; rw [← Array.all_toList]; rfl
  have hInv : invPerm #[0, 3, 2, 1] = #[0, 3, 2, 1] := by decide
  have hPos : ([1, d, 1, s] : List Nat).all (· > 0) = true := by simp [hd, hs]
  have hNPos : 0 < shapeProd [1, d, 1, s] := by rw [shapeProd_1_a_1_b]; exact Nat.mul_pos hd hs
  have hCond : (isValidPerm #[0, 3, 2, 1] && (#[0, 3, 2, 1] : Array Nat).size == ([1, d, 1, s] : List Nat).length &&
      ([1, d, 1, s] : List Nat).all (· > 0)) = true := by rw [hPerm, hPos]; rfl
  have hOutSh : transposeShape [1, d, 1, s] #[0, 3, 2, 1] = [1, s, 1, d] := by
    simp [transposeShape]
  unfold evalTranspose
  rw [ite_eq_left hCond, dite_eq_left hNPos]
  refine ⟨_, rfl, hs, hd, rfl, hOutSh, fun si di hsi hdi h1 h2 => ?_⟩
  dsimp only
  have hIdxLt : si * d + di < s * d := mul_add_lt_mul hsi hdi
  have hUnf : unflatten (transposeShape [1, d, 1, s] #[0, 3, 2, 1]) (si * d + di) = [0, si, 0, di] := by
    rw [hOutSh]
    simp only [unflatten, shapeProd, Nat.mul_one, Nat.one_mul]
    rw [Nat.div_eq_of_lt hIdxLt, Nat.mod_eq_of_lt hIdxLt,
        mul_add_div hdi, mul_add_mod hdi,
        Nat.div_eq_of_lt hdi, Nat.mod_eq_of_lt hdi,
        Nat.div_one]
  rw [hUnf, hInv]
  have hInC : ((List.range ([1, d, 1, s] : List Nat).length).map fun a =>
      ([0, si, 0, di] : List Nat).getD ((#[0, 3, 2, 1] : Array Nat).getD a 0) 0) = [0, di, 0, si] := rfl
  rw [hInC]
  have hFl : flatIndex [1, d, 1, s] [0, di, 0, si] = di * s + si := by
    simp [flatIndex, shapeProd]
  have hFlLt : flatIndex [1, d, 1, s] [0, di, 0, si] < shapeProd [1, d, 1, s] := by
    rw [hFl, shapeProd_1_a_1_b]; exact mul_add_lt_mul hdi hsi
  rw [dite_eq_left hFlLt]
  congr 1; apply Fin.ext; exact hFl

private theorem evalTranspose_021_rel {α : Type} {d s : Nat} (hd : 0 < d) (hs : 0 < s)
    {t t' : TensorVal α} (hsh : t.shape = [1, d, s])
    (hTr : evalTranspose #[0, 2, 1] t = some t') :
    t'.shape = [1, s, d] ∧
    ∀ (si di : Nat) (_hsi : si < s) (_hdi : di < d)
      (h1 : si * d + di < shapeProd t'.shape)
      (h2 : di * s + si < shapeProd t.shape),
      t'.data ⟨si * d + di, h1⟩ = t.data ⟨di * s + si, h2⟩ := by
  cases t with | mk sh data =>
  dsimp only at hsh; subst hsh
  have hPerm : isValidPerm #[0, 2, 1] = true := by
    unfold isValidPerm; rw [← Array.all_toList]; rfl
  have hInv : invPerm #[0, 2, 1] = #[0, 2, 1] := by decide
  have hPos : ([1, d, s] : List Nat).all (· > 0) = true := by simp [hd, hs]
  have hNPos : 0 < shapeProd [1, d, s] := by rw [shapeProd_1_a_b]; exact Nat.mul_pos hd hs
  have hCond : (isValidPerm #[0, 2, 1] && (#[0, 2, 1] : Array Nat).size == ([1, d, s] : List Nat).length &&
      ([1, d, s] : List Nat).all (· > 0)) = true := by rw [hPerm, hPos]; rfl
  have hOutSh : transposeShape [1, d, s] #[0, 2, 1] = [1, s, d] := by
    simp [transposeShape]
  unfold evalTranspose at hTr
  rw [ite_eq_left hCond, dite_eq_left hNPos] at hTr
  cases hTr
  refine ⟨hOutSh, fun si di hsi hdi h1 h2 => ?_⟩
  dsimp only
  have hIdxLt : si * d + di < s * d := mul_add_lt_mul hsi hdi
  have hUnf : unflatten (transposeShape [1, d, s] #[0, 2, 1]) (si * d + di) = [0, si, di] := by
    rw [hOutSh]
    simp only [unflatten, shapeProd, Nat.mul_one]
    rw [Nat.div_eq_of_lt hIdxLt, Nat.mod_eq_of_lt hIdxLt,
        mul_add_div hdi, mul_add_mod hdi, Nat.div_one]
  rw [hUnf, hInv]
  have hInC : ((List.range ([1, d, s] : List Nat).length).map fun a =>
      ([0, si, di] : List Nat).getD ((#[0, 2, 1] : Array Nat).getD a 0) 0) = [0, di, si] := rfl
  rw [hInC]
  have hFl : flatIndex [1, d, s] [0, di, si] = di * s + si := by
    simp [flatIndex, shapeProd]
  have hFlLt : flatIndex [1, d, s] [0, di, si] < shapeProd [1, d, s] := by
    rw [hFl, shapeProd_1_a_b]; exact mul_add_lt_mul hdi hsi
  rw [dite_eq_left hFlLt]
  congr 1; apply Fin.ext; exact hFl

private theorem evalReshape_sd_of_tr0321 {α : Type} {s d : Nat} {t4 t4t tSD : TensorVal α}
    (hRel : Tr0321Rel s d t4 t4t)
    (hRsh : evalReshape #[1, s, d] t4t = some tSD) :
    SDCFRel s d tSD t4 := by
  obtain ⟨hs, hd, ht4Sh, ht4tSh, hData⟩ := hRel
  have hProd : shapeProd (#[1, s, d] : Array Nat).toList = shapeProd t4t.shape := by
    rw [ht4tSh]; simp [shapeProd]
  have hPos : (#[1, s, d] : Array Nat).all (· > 0) = true := by
    rw [← Array.all_toList]; simp [hs, hd]
  unfold evalReshape at hRsh
  rw [dite_eq_left hProd, ite_eq_left hPos] at hRsh
  cases hRsh
  refine ⟨hs, hd, rfl, ht4Sh, fun si di hsi hdi h1 h2 => ?_⟩
  exact (hData si di hsi hdi (hProd ▸ h2) h1).symm

private theorem evalSlice_c1_rel {α : Type} {off endOff d s : Nat}
    (hs : 0 < s) (hd : 0 < d) (hoff : off < endOff) (hend : endOff ≤ d)
    (t4 : TensorVal α) (hsh : t4.shape = [1, d, 1, s]) :
    ∃ tSl, evalSlice #[0, off, 0, 0] #[1, endOff, 1, s] #[1, 1, 1, 1] t4 = some tSl ∧
      SliceC1Rel off endOff d s t4 tSl := by
  cases t4 with | mk sh data =>
  dsimp only at hsh; subst hsh
  have hVal : validSliceParams [1, d, 1, s] #[0, off, 0, 0] #[1, endOff, 1, s] #[1, 1, 1, 1] = true := by
    unfold validSliceParams
    have hR : List.range ([1, d, 1, s] : List Nat).length = [0, 1, 2, 3] := rfl
    rw [hR]
    simp [hoff, hend, hs]
  have hPos : ([1, d, 1, s] : List Nat).all (· > 0) = true := by simp [hd, hs]
  have hNPos : 0 < shapeProd [1, d, 1, s] := by rw [shapeProd_1_a_1_b]; exact Nat.mul_pos hd hs
  have hOutSh : sliceShape [1, d, 1, s] #[0, off, 0, 0] #[1, endOff, 1, s] #[1, 1, 1, 1] = [1, endOff - off, 1, s] := by
    unfold sliceShape
    have hR : List.range ([1, d, 1, s] : List Nat).length = [0, 1, 2, 3] := rfl
    rw [hR]
    simp only [List.map_cons, List.map_nil, sliceAxisDim]
    have h1 : ¬ (endOff ≤ off) := by omega
    have h2 : ¬ (s ≤ 0) := by omega
    simp [h1, h2]
  unfold evalSlice
  rw [ite_eq_left (by rw [hVal, hPos]; rfl), dite_eq_left hNPos]
  refine ⟨_, rfl, hs, hd, hoff, hend, rfl, hOutSh, fun ci si hci hsi h1 h2 => ?_⟩
  dsimp only
  have hIdxLt : ci * s + si < (endOff - off) * s := mul_add_lt_mul hci hsi
  have hUnf : unflatten (sliceShape [1, d, 1, s] #[0, off, 0, 0] #[1, endOff, 1, s] #[1, 1, 1, 1]) (ci * s + si) =
      [0, ci, 0, si] := by
    rw [hOutSh]
    simp only [unflatten, shapeProd, Nat.mul_one, Nat.one_mul]
    rw [Nat.div_eq_of_lt hIdxLt, Nat.mod_eq_of_lt hIdxLt,
        mul_add_div hsi, mul_add_mod hsi,
        Nat.div_eq_of_lt hsi, Nat.mod_eq_of_lt hsi,
        Nat.div_one]
  rw [hUnf]
  have hInC : ((List.range ([1, d, 1, s] : List Nat).length).map fun i =>
      (#[0, off, 0, 0] : Array Nat).getD i 0 +
        ([0, ci, 0, si] : List Nat).getD i 0 * (#[1, 1, 1, 1] : Array Nat).getD i 0) =
      [0, off + ci, 0, si] := by
    have hR : List.range 4 = [0, 1, 2, 3] := rfl
    change ((List.range 4).map _) = _
    rw [hR]; simp
  rw [hInC]
  have hFl : flatIndex [1, d, 1, s] [0, off + ci, 0, si] = (off + ci) * s + si := by
    simp [flatIndex, shapeProd]
  have hFlLt : flatIndex [1, d, 1, s] [0, off + ci, 0, si] < shapeProd [1, d, 1, s] := by
    rw [hFl, shapeProd_1_a_1_b]; exact mul_add_lt_mul (by omega : off + ci < d) hsi
  rw [dite_eq_left hFlLt]
  congr 1; apply Fin.ext; exact hFl

private theorem trChunkRel_of_slice_tr {α : Type} {off endOff d s : Nat}
    {t4 tSl tTr : TensorVal α}
    (hSl : SliceC1Rel off endOff d s t4 tSl)
    (hTr : evalTranspose #[0, 3, 2, 1] tSl = some tTr) :
    TrChunkRel off endOff d s t4 tTr := by
  obtain ⟨hs, hd, hoff, hend, ht4Sh, htSlSh, hSlData⟩ := hSl
  have hChunkPos : 0 < endOff - off := Nat.sub_pos_of_lt hoff
  obtain ⟨tTr', hTr', hTrRel⟩ := evalTranspose_0321_rel hChunkPos hs tSl htSlSh
  obtain rfl := some_eq_of_eq_some hTr' hTr
  obtain ⟨_, _, _, htTrSh, hTrData⟩ := hTrRel
  refine ⟨hs, hd, hoff, hend, ht4Sh, htTrSh, fun si ci hsi hci h1 h2 => ?_⟩
  have hMid : ci * s + si < shapeProd tSl.shape := by
    rw [htSlSh, shapeProd_1_a_1_b]; exact mul_add_lt_mul hci hsi
  exact (hTrData si ci hsi hci h1 hMid).trans (hSlData ci si hci hsi hMid h2)

/-- Inductive predicate for a list of `TrChunkRel` chunks contiguously covering `[curOff, d)`. -/
private inductive ContigTrChunks {α : Type} (d s : Nat) (t4 : TensorVal α) :
    Nat → List (TensorVal α) → Prop where
  | nil : ContigTrChunks d s t4 d []
  | cons {off endOff : Nat} {tTr : TensorVal α} {rest : List (TensorVal α)} :
      TrChunkRel off endOff d s t4 tTr →
      ContigTrChunks d s t4 endOff rest →
      ContigTrChunks d s t4 off (tTr :: rest)

private theorem contigTrChunks_sum {α : Type} {d s off : Nat} {t4 : TensorVal α}
    {ts : List (TensorVal α)} (h : ContigTrChunks d s t4 off ts) :
    ∀ acc, ts.foldl (fun a t => a + t.shape.getD 3 0) acc = acc + (d - off) := by
  induction h with
  | nil => intro acc; simp
  | @cons off endOff tTr rest hHead hTail ih =>
    intro acc
    have hSh : tTr.shape = [1, s, 1, endOff - off] := hHead.2.2.2.2.2.1
    have hoff : off < endOff := hHead.2.2.1
    have hend : endOff ≤ d := hHead.2.2.2.1
    have hGet3 : tTr.shape.getD 3 0 = endOff - off := by rw [hSh]; rfl
    simp only [List.foldl_cons, hGet3]
    rw [ih (acc + (endOff - off))]
    omega

private theorem contigTrChunks_compat {α : Type} {d s off : Nat} {t4 : TensorVal α}
    {ts : List (TensorVal α)} (h : ContigTrChunks d s t4 off ts) :
    ∀ t ∈ ts, t.shape.length = 4 ∧ t.shape.all (· > 0) = true ∧
      t.shape.getD 0 0 = 1 ∧ t.shape.getD 1 0 = s ∧ t.shape.getD 2 0 = 1 := by
  induction h with
  | nil => intro _ hm; cases hm
  | @cons off endOff tTr rest hHead _ ih =>
    intro t hm
    rcases List.mem_cons.mp hm with rfl | hrest
    · obtain ⟨hs, _, hoff, _, _, htSh, _⟩ := hHead
      have hcp : 0 < endOff - off := Nat.sub_pos_of_lt hoff
      rw [htSh]
      exact ⟨rfl, by simp [hs, hcp], rfl, rfl, rfl⟩
    · exact ih t hrest

private theorem contigTrChunks_lookup {α : Type} {d s off : Nat} {t4 : TensorVal α}
    {ts : List (TensorVal α)} (h : ContigTrChunks d s t4 off ts) :
    ∀ (ci : Nat), ci < d - off →
      ∃ off' endOff' srcT,
        concatLookup 3 ts ci = some (srcT, off + ci - off') ∧
        TrChunkRel off' endOff' d s t4 srcT ∧
        off' ≤ off + ci ∧ off + ci < endOff' := by
  induction h with
  | nil => intro ci hci; omega
  | @cons off endOff tTr rest hHead hTail ih =>
    intro ci hci
    have hSh : tTr.shape = [1, s, 1, endOff - off] := hHead.2.2.2.2.2.1
    have hoff : off < endOff := hHead.2.2.1
    have hend : endOff ≤ d := hHead.2.2.2.1
    unfold concatLookup
    have hD : tTr.shape.getD 3 0 = endOff - off := by rw [hSh]; rfl
    rw [hD]
    by_cases hlt : ci < endOff - off
    · simp only [hlt, ↓reduceIte]
      refine ⟨off, endOff, tTr, ?_, hHead, by omega, by omega⟩
      congr 2; omega
    · simp only [hlt, ↓reduceIte]
      obtain ⟨off', endOff', srcT, hLu, hRel, hLe, hLt⟩ := ih (ci - (endOff - off)) (by omega)
      refine ⟨off', endOff', srcT, ?_, hRel, by omega, by omega⟩
      rw [hLu]; congr 2; omega

private theorem evalConcat_w3_contigTrChunks {α : Type} {d s : Nat} {t4 : TensorVal α}
    {t0 : TensorVal α} {rest : List (TensorVal α)}
    (hs : 0 < s) (hd : 0 < d) (ht4Sh : t4.shape = [1, d, 1, s])
    (hChunks : ContigTrChunks d s t4 0 (t0 :: rest)) :
    ∃ tCat, evalConcat 3 (t0 :: rest) = some tCat ∧ Tr0321Rel s d t4 tCat := by
  have hAll := contigTrChunks_compat hChunks
  have hT0 := hAll t0 (List.mem_cons_self ..)
  have hT0ShLen : t0.shape.length = 4 := hT0.1
  have hT0Pos : t0.shape.all (· > 0) = true := hT0.2.1
  have hSum := contigTrChunks_sum hChunks 0
  simp only [Nat.zero_add, Nat.sub_zero] at hSum
  have hCompat : (t0 :: rest).all (fun t =>
      t.shape.length == t0.shape.length &&
      t.shape.all (· > 0) &&
      (List.range t0.shape.length).all fun i => i == 3 || t.shape.getD i 0 == t0.shape.getD i 0) = true := by
    rw [List.all_eq_true]
    intro t ht
    have hT := hAll t ht
    rw [hT0ShLen, hT.1, hT.2.1]
    simp only [beq_self_eq_true, Bool.true_and]
    have hR : List.range 4 = [0, 1, 2, 3] := rfl
    rw [hR]
    simp only [List.all_cons, List.all_nil, Bool.and_true, beq_self_eq_true, Bool.true_or,
      hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2, hT0.2.2.1, hT0.2.2.2.1, hT0.2.2.2.2, Bool.or_true]
  have hN0Pos : 0 < shapeProd t0.shape := by
    cases hChunks with
    | @cons _ endOff _ _ hHead _ =>
      rw [hHead.2.2.2.2.2.1, shapeProd_1_a_1_b]
      exact Nat.mul_pos hs (Nat.sub_pos_of_lt hHead.2.2.1)
  have hOutSh : ((List.range t0.shape.length).map fun i =>
      if i == 3 then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD 3 0) 0
      else t0.shape.getD i 0) = [1, s, 1, d] := by
    rw [hT0ShLen, hSum]
    have hR : List.range 4 = [0, 1, 2, 3] := rfl
    rw [hR]
    simp only [List.map_cons, List.map_nil, beq_self_eq_true, ↓reduceIte,
      show (0 == 3) = false from rfl, show (1 == 3) = false from rfl, show (2 == 3) = false from rfl,
      Bool.false_eq_true, hT0.2.2.1, hT0.2.2.2.1, hT0.2.2.2.2]
  unfold evalConcat
  have hPre : (3 ≥ t0.shape.length || !t0.shape.all (· > 0)) = false := by
    rw [hT0ShLen, hT0Pos]; rfl
  simp only [hPre, Bool.false_eq_true, ↓reduceIte, hCompat, Bool.not_true, dite_eq_left hN0Pos]
  refine ⟨_, rfl, hs, hd, ht4Sh, hOutSh, fun si di hsi hdi h1 h2 => ?_⟩
  dsimp only
  have hIdxLt : si * d + di < s * d := mul_add_lt_mul hsi hdi
  have hUnf : unflatten ((List.range t0.shape.length).map fun i =>
      if i == 3 then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD 3 0) 0
      else t0.shape.getD i 0) (si * d + di) = [0, si, 0, di] := by
    rw [hOutSh]
    simp only [unflatten, shapeProd, Nat.mul_one, Nat.one_mul]
    rw [Nat.div_eq_of_lt hIdxLt, Nat.mod_eq_of_lt hIdxLt,
        mul_add_div hdi, mul_add_mod hdi,
        Nat.div_eq_of_lt hdi, Nat.mod_eq_of_lt hdi,
        Nat.div_one]
  rw [hUnf]
  have hAx : ([0, si, 0, di] : List Nat).getD 3 0 = di := rfl
  rw [hAx]
  obtain ⟨off', endOff', srcT, hLu, hRel, hLe, hLt⟩ :=
    contigTrChunks_lookup hChunks di (by omega)
  simp only [Nat.zero_add] at hLu hLe hLt
  rw [hLu]
  dsimp only
  rw [hT0ShLen]
  have hInC : ((List.range 4).map fun i =>
      if i == 3 then di - off' else ([0, si, 0, di] : List Nat).getD i 0) =
      [0, si, 0, di - off'] := rfl
  rw [hInC]
  obtain ⟨_, _, _, _, _, hSrcSh, hSrcData⟩ := hRel
  have hFl : flatIndex srcT.shape [0, si, 0, di - off'] = si * (endOff' - off') + (di - off') := by
    rw [hSrcSh]; simp [flatIndex, shapeProd]
  have hFlLt : flatIndex srcT.shape [0, si, 0, di - off'] < shapeProd srcT.shape := by
    rw [hFl, hSrcSh, shapeProd_1_a_1_b]; exact mul_add_lt_mul hsi (by omega)
  rw [dite_eq_left hFlLt]
  have hFinEq : (⟨flatIndex srcT.shape [0, si, 0, di - off'], hFlLt⟩ : Fin (shapeProd srcT.shape)) =
      ⟨si * (endOff' - off') + (di - off'), hFl ▸ hFlLt⟩ := Fin.ext hFl
  rw [hFinEq]
  have hArg2 : off' + (di - off') = di := by omega
  have h2' : (off' + (di - off')) * s + si < shapeProd t4.shape := by rwa [hArg2]
  rw [hSrcData si (di - off') hsi (by omega) (hFl ▸ hFlLt) h2']
  congr 1; apply Fin.ext; simp [hArg2]

private theorem unflatten_1_a_b_c {a b c ai bi ci : Nat}
    (ha : ai < a) (hb : bi < b) (hc : ci < c) :
    unflatten [1, a, b, c] ((ai * b + bi) * c + ci) = [0, ai, bi, ci] := by
  have hbc : bi * c + ci < b * c := mul_add_lt_mul hb hc
  have hEq : (ai * b + bi) * c + ci = ai * (b * c) + (bi * c + ci) := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hAll : (ai * b + bi) * c + ci < a * (b * c) := by
    rw [hEq]; exact mul_add_lt_mul ha hbc
  simp only [unflatten, shapeProd, Nat.mul_one]
  rw [Nat.div_eq_of_lt hAll, Nat.mod_eq_of_lt hAll, hEq,
      mul_add_div hbc, mul_add_mod hbc,
      mul_add_div hc, mul_add_mod hc, Nat.div_one]

private theorem evalTranspose_0132_rel {α : Type} {c w s : Nat}
    (hc : 0 < c) (hw : 0 < w) (hs : 0 < s)
    (t : TensorVal α) (hsh : t.shape = [1, c, w, s]) :
    ∃ t', evalTranspose #[0, 1, 3, 2] t = some t' ∧ Tr0132Rel c w s t t' := by
  cases t with | mk sh data =>
  dsimp only at hsh; subst hsh
  have hPerm : isValidPerm #[0, 1, 3, 2] = true := by
    unfold isValidPerm; rw [← Array.all_toList]; rfl
  have hInv : invPerm #[0, 1, 3, 2] = #[0, 1, 3, 2] := by decide
  have hPos : ([1, c, w, s] : List Nat).all (· > 0) = true := by simp [hc, hw, hs]
  have hNPos : 0 < shapeProd [1, c, w, s] := by
    rw [shapeProd_1_a_b_c]; exact Nat.mul_pos hc (Nat.mul_pos hw hs)
  have hCond : (isValidPerm #[0, 1, 3, 2] && (#[0, 1, 3, 2] : Array Nat).size == ([1, c, w, s] : List Nat).length &&
      ([1, c, w, s] : List Nat).all (· > 0)) = true := by rw [hPerm, hPos]; rfl
  have hOutSh : transposeShape [1, c, w, s] #[0, 1, 3, 2] = [1, c, s, w] := by
    simp [transposeShape]
  unfold evalTranspose
  rw [ite_eq_left hCond, dite_eq_left hNPos]
  refine ⟨_, rfl, hc, hw, hs, rfl, hOutSh, fun ci si wi hci hsi hwi h1 h2 => ?_⟩
  dsimp only
  have hUnf : unflatten (transposeShape [1, c, w, s] #[0, 1, 3, 2]) ((ci * s + si) * w + wi) = [0, ci, si, wi] := by
    rw [hOutSh]; exact unflatten_1_a_b_c hci hsi hwi
  rw [hUnf, hInv]
  have hInC : ((List.range ([1, c, w, s] : List Nat).length).map fun a =>
      ([0, ci, si, wi] : List Nat).getD ((#[0, 1, 3, 2] : Array Nat).getD a 0) 0) = [0, ci, wi, si] := rfl
  rw [hInC]
  have hFl : flatIndex [1, c, w, s] [0, ci, wi, si] = (ci * w + wi) * s + si := by
    simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hFlLt : flatIndex [1, c, w, s] [0, ci, wi, si] < shapeProd [1, c, w, s] := by
    rw [hFl]; exact h2
  rw [dite_eq_left hFlLt]
  congr 1; apply Fin.ext; exact hFl

private theorem evalSlice_h2_of_tr0132 {α : Type} {c w s off endOff : Nat}
    (hoff : off < endOff) (hend : endOff ≤ s)
    {tSrc tTr tSl : TensorVal α}
    (hTr : Tr0132Rel c w s tSrc tTr)
    (hSl : evalSlice #[0, 0, off, 0] #[1, c, endOff, w] #[1, 1, 1, 1] tTr = some tSl) :
    SliceH2Rel c w s off endOff tSrc tSl := by
  obtain ⟨hc, hw, hs, hSrcSh, hTrSh, hTrData⟩ := hTr
  cases tTr with | mk sh data =>
  dsimp only at hTrSh hTrData; subst hTrSh
  have hVal : validSliceParams [1, c, s, w] #[0, 0, off, 0] #[1, c, endOff, w] #[1, 1, 1, 1] = true := by
    unfold validSliceParams
    have hR : List.range ([1, c, s, w] : List Nat).length = [0, 1, 2, 3] := rfl
    rw [hR]; simp [hc, hw, hoff, hend]
  have hPos : ([1, c, s, w] : List Nat).all (· > 0) = true := by simp [hc, hs, hw]
  have hNPos : 0 < shapeProd [1, c, s, w] := by
    rw [shapeProd_1_a_b_c]; exact Nat.mul_pos hc (Nat.mul_pos hs hw)
  have hOutSh : sliceShape [1, c, s, w] #[0, 0, off, 0] #[1, c, endOff, w] #[1, 1, 1, 1] =
      [1, c, endOff - off, w] := by
    unfold sliceShape
    have hR : List.range ([1, c, s, w] : List Nat).length = [0, 1, 2, 3] := rfl
    rw [hR]; simp only [List.map_cons, List.map_nil, sliceAxisDim]
    have h1 : ¬ (c ≤ 0) := by omega
    have h2 : ¬ (endOff ≤ off) := by omega
    have h3 : ¬ (w ≤ 0) := by omega
    simp [h1, h2, h3]
  unfold evalSlice at hSl
  rw [ite_eq_left (by rw [hVal, hPos]; rfl), dite_eq_left hNPos] at hSl
  cases hSl
  refine ⟨hc, hw, hs, hoff, hend, hSrcSh, hOutSh, fun ci ri wi hci hri hwi h1 h2 => ?_⟩
  dsimp only
  have hUnf : unflatten (sliceShape [1, c, s, w] #[0, 0, off, 0] #[1, c, endOff, w] #[1, 1, 1, 1])
      ((ci * (endOff - off) + ri) * w + wi) = [0, ci, ri, wi] := by
    rw [hOutSh]; exact unflatten_1_a_b_c hci hri hwi
  rw [hUnf]
  have hInC : ((List.range ([1, c, s, w] : List Nat).length).map fun i =>
      (#[0, 0, off, 0] : Array Nat).getD i 0 +
        ([0, ci, ri, wi] : List Nat).getD i 0 * (#[1, 1, 1, 1] : Array Nat).getD i 0) =
      [0, ci, off + ri, wi] := by
    have hR : List.range 4 = [0, 1, 2, 3] := rfl
    change ((List.range 4).map _) = _
    rw [hR]; simp
  rw [hInC]
  have hFl : flatIndex [1, c, s, w] [0, ci, off + ri, wi] = (ci * s + (off + ri)) * w + wi := by
    simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    rw [Nat.add_mul (ci * s), Nat.mul_assoc, Nat.add_assoc]
  have hFlLt : flatIndex [1, c, s, w] [0, ci, off + ri, wi] < shapeProd [1, c, s, w] := by
    rw [hFl, shapeProd_1_a_b_c, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    exact mul_add_lt_mul hci (mul_add_lt_mul (by omega) hwi)
  rw [dite_eq_left hFlLt]
  have hMid : (ci * s + (off + ri)) * w + wi < shapeProd [1, c, s, w] := hFl ▸ hFlLt
  have hEqFin : (⟨flatIndex [1, c, s, w] [0, ci, off + ri, wi], hFlLt⟩ : Fin (shapeProd [1, c, s, w])) =
      ⟨(ci * s + (off + ri)) * w + wi, hMid⟩ := Fin.ext hFl
  rw [hEqFin]
  exact hTrData ci (off + ri) wi hci (by omega) hwi hMid h2

private theorem trHWChunkRel_of_sliceH2_tr {α : Type} {c w s off endOff : Nat}
    {tSrc tSl tCh : TensorVal α}
    (hSl : SliceH2Rel c w s off endOff tSrc tSl)
    (hTr : evalTranspose #[0, 1, 3, 2] tSl = some tCh) :
    TrHWChunkRel c w s off endOff tSrc tCh := by
  obtain ⟨hc, hw, hs, hoff, hend, hSrcSh, hSlSh, hSlData⟩ := hSl
  have hChunkPos : 0 < endOff - off := Nat.sub_pos_of_lt hoff
  obtain ⟨tCh', hTr', hRel⟩ := evalTranspose_0132_rel hc hChunkPos hw tSl hSlSh
  obtain rfl := some_eq_of_eq_some hTr' hTr
  obtain ⟨_, _, _, _, hChSh, hTrData⟩ := hRel
  refine ⟨hc, hw, hs, hoff, hend, hSrcSh, hChSh, fun ci wi ri hci hwi hri h1 h2 => ?_⟩
  have hMid : (ci * (endOff - off) + ri) * w + wi < shapeProd tSl.shape := by
    rw [hSlSh, shapeProd_1_a_b_c, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    exact mul_add_lt_mul hci (mul_add_lt_mul hri hwi)
  exact (hTrData ci wi ri hci hwi hri h1 hMid).trans (hSlData ci ri wi hci hri hwi hMid h2)

/-- Inductive predicate for a list of `TrHWChunkRel` chunks contiguously covering `[curOff, s)`. -/
private inductive ContigHWChunks {α : Type} (c w s : Nat) (tSrc : TensorVal α) :
    Nat → List (TensorVal α) → Prop where
  | nil : ContigHWChunks c w s tSrc s []
  | cons {off endOff : Nat} {tCh : TensorVal α} {rest : List (TensorVal α)} :
      TrHWChunkRel c w s off endOff tSrc tCh →
      ContigHWChunks c w s tSrc endOff rest →
      ContigHWChunks c w s tSrc off (tCh :: rest)

private theorem contigHWChunks_sum {α : Type} {c w s off : Nat} {tSrc : TensorVal α}
    {ts : List (TensorVal α)} (h : ContigHWChunks c w s tSrc off ts) :
    ∀ acc, ts.foldl (fun a t => a + t.shape.getD 3 0) acc = acc + (s - off) := by
  induction h with
  | nil => intro acc; simp
  | @cons off endOff tCh rest hHead _ ih =>
    intro acc
    have hSh : tCh.shape = [1, c, w, endOff - off] := hHead.2.2.2.2.2.2.1
    have hoff : off < endOff := hHead.2.2.2.1
    have hend : endOff ≤ s := hHead.2.2.2.2.1
    have hGet3 : tCh.shape.getD 3 0 = endOff - off := by rw [hSh]; rfl
    simp only [List.foldl_cons, hGet3]
    rw [ih (acc + (endOff - off))]
    omega

private theorem contigHWChunks_compat {α : Type} {c w s off : Nat} {tSrc : TensorVal α}
    {ts : List (TensorVal α)} (h : ContigHWChunks c w s tSrc off ts) :
    ∀ t ∈ ts, t.shape.length = 4 ∧ t.shape.all (· > 0) = true ∧
      t.shape.getD 0 0 = 1 ∧ t.shape.getD 1 0 = c ∧ t.shape.getD 2 0 = w := by
  induction h with
  | nil => intro _ hm; cases hm
  | @cons off endOff tCh rest hHead _ ih =>
    intro t hm
    rcases List.mem_cons.mp hm with rfl | hrest
    · obtain ⟨hc, hw, _, hoff, _, _, htSh, _⟩ := hHead
      have hcp : 0 < endOff - off := Nat.sub_pos_of_lt hoff
      rw [htSh]
      exact ⟨rfl, by simp [hc, hw, hcp], rfl, rfl, rfl⟩
    · exact ih t hrest

private theorem contigHWChunks_lookup {α : Type} {c w s off : Nat} {tSrc : TensorVal α}
    {ts : List (TensorVal α)} (h : ContigHWChunks c w s tSrc off ts) :
    ∀ (si : Nat), si < s - off →
      ∃ off' endOff' srcT,
        concatLookup 3 ts si = some (srcT, off + si - off') ∧
        TrHWChunkRel c w s off' endOff' tSrc srcT ∧
        off' ≤ off + si ∧ off + si < endOff' := by
  induction h with
  | nil => intro si hsi; omega
  | @cons off endOff tCh rest hHead _ ih =>
    intro si hsi
    have hSh : tCh.shape = [1, c, w, endOff - off] := hHead.2.2.2.2.2.2.1
    have hoff : off < endOff := hHead.2.2.2.1
    have hend : endOff ≤ s := hHead.2.2.2.2.1
    unfold concatLookup
    have hD : tCh.shape.getD 3 0 = endOff - off := by rw [hSh]; rfl
    rw [hD]
    by_cases hlt : si < endOff - off
    · simp only [hlt, ↓reduceIte]
      refine ⟨off, endOff, tCh, ?_, hHead, by omega, by omega⟩
      congr 2; omega
    · simp only [hlt, ↓reduceIte]
      obtain ⟨off', endOff', srcT, hLu, hRel, hLe, hLt⟩ := ih (si - (endOff - off)) (by omega)
      refine ⟨off', endOff', srcT, ?_, hRel, by omega, by omega⟩
      rw [hLu]; congr 2; omega

private theorem evalConcat_w3_contigHWChunks_eq_reshape {α : Type} {c w s : Nat} {tSrc : TensorVal α}
    {t0 : TensorVal α} {rest : List (TensorVal α)}
    (hc : 0 < c) (hw : 0 < w) (hs : 0 < s) (hSrcSh : tSrc.shape = [1, c, w, s])
    (hChunks : ContigHWChunks c w s tSrc 0 (t0 :: rest)) :
    evalConcat 3 (t0 :: rest) = evalReshape #[1, c, w, s] tSrc ∧
    evalReshape #[1, c, w, s] tSrc = some tSrc := by
  have hRsh : evalReshape #[1, c, w, s] tSrc = some tSrc := by
    have hProd : shapeProd (#[1, c, w, s] : Array Nat).toList = shapeProd tSrc.shape := by
      rw [hSrcSh]
    have hPos : (#[1, c, w, s] : Array Nat).all (· > 0) = true := by
      rw [← Array.all_toList]; simp [hc, hw, hs]
    unfold evalReshape
    rw [dite_eq_left hProd, ite_eq_left hPos]
    congr 1
    apply tensorVal_ext hSrcSh.symm
    intro i h1 h2; rfl
  refine ⟨?_, hRsh⟩
  rw [hRsh]
  have hAll := contigHWChunks_compat hChunks
  have hT0 := hAll t0 (List.mem_cons_self ..)
  have hT0ShLen : t0.shape.length = 4 := hT0.1
  have hT0Pos : t0.shape.all (· > 0) = true := hT0.2.1
  have hSum := contigHWChunks_sum hChunks 0
  simp only [Nat.zero_add, Nat.sub_zero] at hSum
  have hCompat : (t0 :: rest).all (fun t =>
      t.shape.length == t0.shape.length &&
      t.shape.all (· > 0) &&
      (List.range t0.shape.length).all fun i => i == 3 || t.shape.getD i 0 == t0.shape.getD i 0) = true := by
    rw [List.all_eq_true]
    intro t ht
    have hT := hAll t ht
    rw [hT0ShLen, hT.1, hT.2.1]
    simp only [beq_self_eq_true, Bool.true_and]
    have hR : List.range 4 = [0, 1, 2, 3] := rfl
    rw [hR]
    simp only [List.all_cons, List.all_nil, Bool.and_true, beq_self_eq_true, Bool.true_or,
      hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2, hT0.2.2.1, hT0.2.2.2.1, hT0.2.2.2.2, Bool.or_true]
  have hN0Pos : 0 < shapeProd t0.shape := by
    cases hChunks with
    | @cons _ endOff _ _ hHead _ =>
      rw [hHead.2.2.2.2.2.2.1, shapeProd_1_a_b_c]
      exact Nat.mul_pos hc (Nat.mul_pos hw (Nat.sub_pos_of_lt hHead.2.2.2.1))
  have hOutSh : ((List.range t0.shape.length).map fun i =>
      if i == 3 then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD 3 0) 0
      else t0.shape.getD i 0) = [1, c, w, s] := by
    rw [hT0ShLen, hSum]
    have hR : List.range 4 = [0, 1, 2, 3] := rfl
    rw [hR]
    simp only [List.map_cons, List.map_nil, beq_self_eq_true, ↓reduceIte,
      show (0 == 3) = false from rfl, show (1 == 3) = false from rfl, show (2 == 3) = false from rfl,
      Bool.false_eq_true, hT0.2.2.1, hT0.2.2.2.1, hT0.2.2.2.2]
  unfold evalConcat
  have hPre : (3 ≥ t0.shape.length || !t0.shape.all (· > 0)) = false := by
    rw [hT0ShLen, hT0Pos]; rfl
  simp only [hPre, Bool.false_eq_true, ↓reduceIte, hCompat, Bool.not_true, dite_eq_left hN0Pos]
  congr 1
  apply tensorVal_ext (by rw [hOutSh, hSrcSh])
  intro idx h1 h2
  dsimp only
  have hIdxLt : idx < c * (w * s) := by rw [hSrcSh, shapeProd_1_a_b_c] at h2; exact h2
  let ci := idx / (w * s)
  let rem := idx % (w * s)
  let wi := rem / s
  let si := rem % s
  have hwsPos : 0 < w * s := Nat.mul_pos hw hs
  have hci : ci < c := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hIdxLt)
  have hrem : rem < w * s := Nat.mod_lt idx hwsPos
  have hwi : wi < w := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hrem)
  have hsi : si < s := Nat.mod_lt rem hs
  have hIdxEq : idx = (ci * w + wi) * s + si := by
    have h1' : idx = ci * (w * s) + rem := by rw [Nat.mul_comm]; exact (Nat.div_add_mod idx (w * s)).symm
    have h2' : rem = wi * s + si := by rw [Nat.mul_comm]; exact (Nat.div_add_mod rem s).symm
    rw [h1', h2', Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hUnf : unflatten ((List.range t0.shape.length).map fun i =>
      if i == 3 then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD 3 0) 0
      else t0.shape.getD i 0) idx = [0, ci, wi, si] := by
    rw [hOutSh, hIdxEq]; exact unflatten_1_a_b_c hci hwi hsi
  rw [hUnf]
  have hAx : ([0, ci, wi, si] : List Nat).getD 3 0 = si := rfl
  rw [hAx]
  obtain ⟨off', endOff', srcT, hLu, hRel, hLe, hLt⟩ :=
    contigHWChunks_lookup hChunks si (by omega)
  simp only [Nat.zero_add] at hLu hLe hLt
  rw [hLu]
  dsimp only
  rw [hT0ShLen]
  have hInC : ((List.range 4).map fun i =>
      if i == 3 then si - off' else ([0, ci, wi, si] : List Nat).getD i 0) =
      [0, ci, wi, si - off'] := rfl
  rw [hInC]
  obtain ⟨_, _, _, _, _, _, hChSh, hChData⟩ := hRel
  have hFl : flatIndex srcT.shape [0, ci, wi, si - off'] =
      (ci * w + wi) * (endOff' - off') + (si - off') := by
    rw [hChSh]; simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hFlLt : flatIndex srcT.shape [0, ci, wi, si - off'] < shapeProd srcT.shape := by
    rw [hFl, hChSh, shapeProd_1_a_b_c, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    exact mul_add_lt_mul hci (mul_add_lt_mul hwi (by omega))
  rw [dite_eq_left hFlLt]
  have hFinEq : (⟨flatIndex srcT.shape [0, ci, wi, si - off'], hFlLt⟩ : Fin (shapeProd srcT.shape)) =
      ⟨(ci * w + wi) * (endOff' - off') + (si - off'), hFl ▸ hFlLt⟩ := Fin.ext hFl
  rw [hFinEq]
  have hArg2 : off' + (si - off') = si := by omega
  have h2' : (ci * w + wi) * s + (off' + (si - off')) < shapeProd tSrc.shape := by
    rw [hArg2, ← hIdxEq]; exact h2
  rw [hChData ci wi (si - off') hci hwi (by omega) (hFl ▸ hFlLt) h2']
  congr 1; apply Fin.ext; dsimp only; rw [hArg2, ← hIdxEq]

-- ============================================================================
-- 4. Compute Op Commutation Lemmas (`MatMul → Conv1×1`, `Unary`, `LUT`, `Binary`)
-- ============================================================================

private theorem tensorToTensorValLogical_data_eq (logSh : List Nat) (d : Vane.Pe.TensorDims)
    (hsh : logicalToDims? logSh = some d) (t : Tensor UInt16 d)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w)
    (i : Nat) (hi : i < shapeProd (tensorToTensorValLogical logSh d hsh t).shape)
    (hEq : i = flatIdx4D d ch.val r.val col.val) :
    (tensorToTensorValLogical logSh d hsh t).data ⟨i, hi⟩ = t ch r col := by
  subst hEq
  exact tensorToTensorValLogical_data_flatIdx4D logSh d hsh t ch r col

private theorem evalCoreMatmul_to_conv1x1
    {s d f : Nat} {aSD aCF b ySD : TensorVal UInt16} {bBytes : ByteArray}
    (hs : 0 < s) (hd : 0 < d) (hf : 0 < f)
    (hRelA : SDCFRel s d (liftFp16Tensor aSD) (liftFp16Tensor aCF))
    (hBBytes : bBytes.size = 2 * (d * f))
    (hBData : ∀ (di fi : Nat) (_hdi : di < d) (_hfi : fi < f)
      (hi : di * f + fi < shapeProd b.shape),
      b.data ⟨di * f + fi, hi⟩ = (f16BytesToWords bBytes).getD (di * f + fi) 0x0000)
    (hBSh : b.shape = [1, d, f])
    (hMm : evalCoreMatmulVal false false 0x3c00 aSD b { shape := #[1, s, f], dtype := .fp16 } = some [ySD]) :
    let wT : TensorVal UInt16 := {
      shape := [f, d, 1, 1]
      data := fun idx => (f16BytesToWords (transposeFp162D bBytes d f)).getD idx.val 0x0000
    }
    ∃ yCF : TensorVal UInt16,
      evalCoreConvVal 1 1 1 1 #[0, 0, 0, 0] 1 .none aCF wT none
        { shape := #[1, f, 1, s], dtype := .fp16 } = some [yCF] ∧
      SDCFRel s f (liftFp16Tensor ySD) (liftFp16Tensor yCF) := by
  intro wT
  obtain ⟨_, _, haSDSh, haCFSh, haData⟩ := hRelA
  have haSDSh' : aSD.shape = [1, s, d] := haSDSh
  have haCFSh' : aCF.shape = [1, d, 1, s] := haCFSh
  have hLogA : logicalToDims? aSD.shape = some { c := s, h := 1, w := d } := by
    rw [haSDSh']; simp [logicalToDims?, hs, hd]
  have hLogB : logicalToDims? b.shape = some { c := d, h := 1, w := f } := by
    rw [hBSh]; simp [logicalToDims?, hd, hf]
  have hLogOut : logicalToDims? [1, s, f] = some { c := s, h := 1, w := f } := by
    simp [logicalToDims?, hs, hf]
  have hLogACF : logicalToDims? aCF.shape = some { c := d, h := 1, w := s } := by
    rw [haCFSh']; simp [logicalToDims?, hd, hs]
  have hLogOutCF : logicalToDims? [1, f, 1, s] = some { c := f, h := 1, w := s } := by
    simp [logicalToDims?, hf, hs]
  unfold evalCoreMatmulVal at hMm
  simp only [show (DType.fp16 != DType.fp16) = false from rfl, List.toList_toArray,
    Bool.false_eq_true, ↓reduceIte] at hMm
  split at hMm
  · rename_i aD bD outD hA hB hOut
    have haD : aD = { c := s, h := 1, w := d } := Option.some.inj (hA.symm.trans hLogA)
    have hbD : bD = { c := d, h := 1, w := f } := Option.some.inj (hB.symm.trans hLogB)
    have hoD : outD = { c := s, h := 1, w := f } := Option.some.inj (hOut.symm.trans hLogOut)
    subst haD; subst hbD; subst hoD
    have hParse : ∀ mode,
        parseCoreMatmulModeLogical? false false 0x3c00 aSD.shape b.shape [1, s, f]
          { c := s, h := 1, w := d } { c := d, h := 1, w := f } { c := s, h := 1, w := f } = some mode →
        mode = (false, 1, s, d, f) := by
      intro mode hp
      unfold parseCoreMatmulModeLogical? at hp
      rw [haSDSh', hBSh] at hp
      simp only [show (!f16IsFinite 0x3c00 || (0x3c00 &&& 0x7fff) == 0) = false from rfl,
        Bool.false_eq_true, ↓reduceIte] at hp
      obtain ⟨_, heq⟩ := option_ite_some_none hp
      exact (Option.some.inj heq).symm
    cases hPm : parseCoreMatmulModeLogical? false false 0x3c00 aSD.shape b.shape [1, s, f]
        { c := s, h := 1, w := d } { c := d, h := 1, w := f } { c := s, h := 1, w := f } with
    | none => rw [hPm] at hMm; cases hMm
    | some mode =>
      rw [hPm] at hMm
      have hModeEq := hParse mode hPm
      subst hModeEq
      dsimp only at hMm
      cases hMm
      have hGeom : checkCoreConvGeom? { c := d, h := 1, w := s } { c := f, h := 1, w := s }
          1 1 1 1 #[0, 0, 0, 0] 1 = some (0, 0, false) := by
        unfold checkCoreConvGeom?
        simp; omega
      have hWB : coreConvWBShapeOk wT none d f 1 1 false = true := by
        simp [coreConvWBShapeOk, wT]
      have hPair : convShapePairOk aCF.shape [1, f, 1, s] 1 1 1 1 #[0, 0, 0, 0] 1 = true := by
        rw [haCFSh']; rfl
      unfold evalCoreConvVal
      simp only [show (DType.fp16 != DType.fp16) = false from rfl, List.toList_toArray,
        hPair, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i inD' outD' actD' hIn' hOut' hAct'
        have hinD : inD' = { c := d, h := 1, w := s } := Option.some.inj (hIn'.symm.trans hLogACF)
        have houtD : outD' = { c := f, h := 1, w := s } := Option.some.inj (hOut'.symm.trans hLogOutCF)
        have hactD : actD' = .none := Option.some.inj hAct'.symm
        subst hinD; subst houtD; subst hactD
        simp only [hGeom, hWB, ↓reduceIte, Option.map_none, effectiveConvBias?,
          ConvActDesc.inputShift?, ConvActDesc.eval]
        refine ⟨_, rfl, hs, hf, rfl, rfl, fun si fi hsi hfi h1 h2 => ?_⟩
        dsimp only [liftFp16Tensor]
        apply congrArg CoreQuantScalar.fp16
        rw [tensorToTensorValLogical_data_eq [1, f, 1, s] { c := f, h := 1, w := s } hOut' _
              ⟨fi, hfi⟩ ⟨0, Nat.zero_lt_one⟩ ⟨si, hsi⟩ (fi * s + si) h1 (by simp [flatIdx4D]),
            tensorToTensorValLogical_data_eq [1, s, f] { c := s, h := 1, w := f } hOut _
              ⟨si, hsi⟩ ⟨0, Nat.zero_lt_one⟩ ⟨fi, hfi⟩ (si * f + fi) h2 (by simp [flatIdx4D])]
        dsimp only
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [evalNeConvPixel_1x1_eq_evalNeMatmulCell s d _ _ fi si hsi]
        unfold evalNeMatmulCell
        apply congrArg (fun acc => nePoolScaleMul (q15ToFp16 acc) 0x3c00)
        apply list_foldl_congr
        intro acc ci hciMem
        have hci : ci < d := List.mem_range.mp hciMem
        have hSiDiv : si / s = 0 := Nat.div_eq_of_lt hsi
        have hSiMod : si % s = si := Nat.mod_eq_of_lt hsi
        have hReadA :
            (if hc : ci < d ∧ 0 < 1 ∧ si < s then
              tensorValToTensorLogical { c := d, h := 1, w := s } aCF hIn'
                ⟨ci, hc.1⟩ ⟨0, hc.2.1⟩ ⟨si, hc.2.2⟩
             else 0x0000) =
            (if hc : si / s * s + si % s < s ∧ 0 < 1 ∧ ci < d then
              tensorValToTensorLogical { c := s, h := 1, w := d } aSD hA
                ⟨si / s * s + si % s, hc.1⟩ ⟨0, hc.2.1⟩ ⟨ci, hc.2.2⟩
             else 0x0000) := by
          have hc1 : ci < d ∧ 0 < 1 ∧ si < s := ⟨hci, Nat.zero_lt_one, hsi⟩
          have hc2 : si / s * s + si % s < s ∧ 0 < 1 ∧ ci < d := by rw [hSiDiv, hSiMod]; exact ⟨by omega, Nat.zero_lt_one, hci⟩
          rw [dite_eq_left hc1, dite_eq_left hc2]
          unfold tensorValToTensorLogical
          have hA1 : flatIdx4D { c := d, h := 1, w := s } ci 0 si = ci * s + si := by simp [flatIdx4D]
          have hA2 : flatIdx4D { c := s, h := 1, w := d } (si / s * s + si % s) 0 ci = si * d + ci := by
            rw [hSiDiv, hSiMod]; simp [flatIdx4D]
          have hEqLift := haData si ci hsi hci
            (by rw [haCFSh, shapeProd_1_a_1_b]; exact mul_add_lt_mul hci hsi)
            (by rw [haSDSh, shapeProd_1_a_b]; exact mul_add_lt_mul hsi hci)
          dsimp only [liftFp16Tensor] at hEqLift
          have hEqU16 := CoreQuantScalar.fp16.inj hEqLift
          have hf1 : (⟨flatIdx4D { c := d, h := 1, w := s } ci 0 si,
              flatIdx4D_lt_of_logicalToDims hIn' ⟨ci, hci⟩ ⟨0, Nat.zero_lt_one⟩ ⟨si, hsi⟩⟩ : Fin (shapeProd aCF.shape)) =
              ⟨ci * s + si, by rw [haCFSh', shapeProd_1_a_1_b]; exact mul_add_lt_mul hci hsi⟩ := Fin.ext hA1
          have hf2 : (⟨flatIdx4D { c := s, h := 1, w := d } (si / s * s + si % s) 0 ci,
              flatIdx4D_lt_of_logicalToDims hA ⟨si / s * s + si % s, hc2.1⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ci, hci⟩⟩ : Fin (shapeProd aSD.shape)) =
              ⟨si * d + ci, by rw [haSDSh', shapeProd_1_a_b]; exact mul_add_lt_mul hsi hci⟩ := Fin.ext hA2
          rw [hf1, hf2]; exact hEqU16
        have hReadB :
            (if hi : (fi * d + ci) * (1 * 1) + 0 < shapeProd wT.shape then wT.data ⟨_, hi⟩ else 0x0000) =
            (if hc : si / s * d + ci < d ∧ 0 < 1 ∧ fi < f then
              tensorValToTensorLogical { c := d, h := 1, w := f } b hB
                ⟨si / s * d + ci, hc.1⟩ ⟨0, hc.2.1⟩ ⟨fi, hc.2.2⟩
             else 0x0000) := by
          have hwLt : (fi * d + ci) * (1 * 1) + 0 < shapeProd wT.shape := by
            simp only [wT, shapeProd, Nat.mul_one, Nat.add_zero]
            exact mul_add_lt_mul hfi hci
          have hbc : si / s * d + ci < d ∧ 0 < 1 ∧ fi < f := by rw [hSiDiv]; exact ⟨by omega, Nat.zero_lt_one, hfi⟩
          rw [dite_eq_left hwLt, dite_eq_left hbc]
          dsimp only [wT, tensorValToTensorLogical]
          simp only [Nat.mul_one, Nat.add_zero]
          rw [f16BytesToWords_transposeFp162D bBytes d f hd hf hBBytes fi ci hfi hci]
          have hBFl : flatIdx4D { c := d, h := 1, w := f } (si / s * d + ci) 0 fi = ci * f + fi := by
            rw [hSiDiv]; simp [flatIdx4D]
          have hBLt : ci * f + fi < shapeProd b.shape := by
            rw [hBSh, shapeProd_1_a_b]; exact mul_add_lt_mul hci hfi
          have hfB : (⟨flatIdx4D { c := d, h := 1, w := f } (si / s * d + ci) 0 fi,
              flatIdx4D_lt_of_logicalToDims hB ⟨si / s * d + ci, hbc.1⟩ ⟨0, Nat.zero_lt_one⟩ ⟨fi, hfi⟩⟩ : Fin (shapeProd b.shape)) =
              ⟨ci * f + fi, hBLt⟩ := Fin.ext hBFl
          rw [hfB, hBData ci fi hci hfi hBLt]
        simp only [Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        rw [hReadA, hReadB]
      · rename_i hN
        exact False.elim (hN { c := d, h := 1, w := s } { c := f, h := 1, w := s } .none hLogACF hLogOutCF rfl)
  · cases hMm

private theorem sdcfRel_u16_pixel {s d : Nat} {aSD aCF : TensorVal UInt16}
    (hRel : SDCFRel s d (liftFp16Tensor aSD) (liftFp16Tensor aCF))
    (hLogSD : logicalToDims? aSD.shape = some { c := s, h := 1, w := d })
    (hLogCF : logicalToDims? aCF.shape = some { c := d, h := 1, w := s })
    (si di : Nat) (hsi : si < s) (hdi : di < d) :
    tensorValToTensorLogical { c := d, h := 1, w := s } aCF hLogCF ⟨di, hdi⟩ ⟨0, Nat.zero_lt_one⟩ ⟨si, hsi⟩ =
    tensorValToTensorLogical { c := s, h := 1, w := d } aSD hLogSD ⟨si, hsi⟩ ⟨0, Nat.zero_lt_one⟩ ⟨di, hdi⟩ := by
  obtain ⟨_, _, hSDSh, hCFSh, hData⟩ := hRel
  have hSDSh' : aSD.shape = [1, s, d] := hSDSh
  have hCFSh' : aCF.shape = [1, d, 1, s] := hCFSh
  have h1 : di * s + si < shapeProd aCF.shape := by rw [hCFSh', shapeProd_1_a_1_b]; exact mul_add_lt_mul hdi hsi
  have h2 : si * d + di < shapeProd aSD.shape := by rw [hSDSh', shapeProd_1_a_b]; exact mul_add_lt_mul hsi hdi
  have hEq := CoreQuantScalar.fp16.inj (hData si di hsi hdi h1 h2)
  unfold tensorValToTensorLogical
  have hf1 : (⟨flatIdx4D { c := d, h := 1, w := s } di 0 si,
      flatIdx4D_lt_of_logicalToDims hLogCF ⟨di, hdi⟩ ⟨0, Nat.zero_lt_one⟩ ⟨si, hsi⟩⟩ : Fin (shapeProd aCF.shape)) =
      ⟨di * s + si, h1⟩ := Fin.ext (by simp [flatIdx4D])
  have hf2 : (⟨flatIdx4D { c := s, h := 1, w := d } si 0 di,
      flatIdx4D_lt_of_logicalToDims hLogSD ⟨si, hsi⟩ ⟨0, Nat.zero_lt_one⟩ ⟨di, hdi⟩⟩ : Fin (shapeProd aSD.shape)) =
      ⟨si * d + di, h2⟩ := Fin.ext (by simp [flatIdx4D])
  rw [hf1, hf2]; exact hEq

private theorem tensorToTensorValLogical_sdcf_of_pointwise
    {s d : Nat} (hs : 0 < s) (hd : 0 < d)
    (hLogSD : logicalToDims? [1, s, d] = some { c := s, h := 1, w := d })
    (hLogCF : logicalToDims? [1, d, 1, s] = some { c := d, h := 1, w := s })
    (tSD : Tensor UInt16 { c := s, h := 1, w := d })
    (tCF : Tensor UInt16 { c := d, h := 1, w := s })
    (hPt : ∀ (si : Fin s) (di : Fin d),
      tCF di ⟨0, Nat.zero_lt_one⟩ si = tSD si ⟨0, Nat.zero_lt_one⟩ di) :
    SDCFRel s d
      (liftFp16Tensor (tensorToTensorValLogical [1, s, d] { c := s, h := 1, w := d } hLogSD tSD))
      (liftFp16Tensor (tensorToTensorValLogical [1, d, 1, s] { c := d, h := 1, w := s } hLogCF tCF)) := by
  refine ⟨hs, hd, rfl, rfl, fun si di hsi hdi h1 h2 => ?_⟩
  dsimp only [liftFp16Tensor]
  apply congrArg CoreQuantScalar.fp16
  rw [tensorToTensorValLogical_data_eq [1, d, 1, s] { c := d, h := 1, w := s } hLogCF tCF
        ⟨di, hdi⟩ ⟨0, Nat.zero_lt_one⟩ ⟨si, hsi⟩ (di * s + si) h1 (by simp [flatIdx4D]),
      tensorToTensorValLogical_data_eq [1, s, d] { c := s, h := 1, w := d } hLogSD tSD
        ⟨si, hsi⟩ ⟨0, Nat.zero_lt_one⟩ ⟨di, hdi⟩ (si * d + di) h2 (by simp [flatIdx4D])]
  exact hPt ⟨si, hsi⟩ ⟨di, hdi⟩

private theorem evalCoreUnary_cf {s d : Nat} {uop : ElemUnaryOp} {xSD xCF ySD : TensorVal UInt16}
    (hRel : SDCFRel s d (liftFp16Tensor xSD) (liftFp16Tensor xCF))
    (hEv : evalCoreUnaryVal uop xSD { shape := #[1, s, d], dtype := .fp16 } = some [ySD]) :
    ∃ yCF : TensorVal UInt16,
      evalCoreUnaryVal uop xCF { shape := #[1, d, 1, s], dtype := .fp16 } = some [yCF] ∧
      SDCFRel s d (liftFp16Tensor ySD) (liftFp16Tensor yCF) := by
  have ⟨hs, hd, hxSDSh, hxCFSh, _⟩ := hRel
  have hxSDSh' : xSD.shape = [1, s, d] := hxSDSh
  have hxCFSh' : xCF.shape = [1, d, 1, s] := hxCFSh
  have hLogSD : logicalToDims? [1, s, d] = some { c := s, h := 1, w := d } := by
    simp [logicalToDims?, hs, hd]
  have hLogCF : logicalToDims? [1, d, 1, s] = some { c := d, h := 1, w := s } := by
    simp [logicalToDims?, hd, hs]
  unfold evalCoreUnaryVal at hEv ⊢
  simp only [show (DType.fp16 != DType.fp16) = false from rfl, List.toList_toArray,
    Bool.false_eq_true, ↓reduceIte] at hEv ⊢
  split at hEv
  · cases hEv
  · rename_i outD hOutSD
    have hoEq : outD = { c := s, h := 1, w := d } := Option.some.inj (hOutSD.symm.trans hLogSD)
    subst hoEq
    rw [dite_eq_left hxSDSh'] at hEv
    split
    · rename_i hN; rw [hLogCF] at hN; cases hN
    · rename_i outDCF hOutCF
      have hoCF : outDCF = { c := d, h := 1, w := s } := Option.some.inj (hOutCF.symm.trans hLogCF)
      subst hoCF
      rw [dite_eq_left hxCFSh']
      cases hDag : coreUnaryToDagOp? uop with
      | some dagOp =>
        rw [hDag] at hEv; cases hEv
        refine ⟨_, rfl, tensorToTensorValLogical_sdcf_of_pointwise hs hd hOutSD hOutCF _ _ fun si di => ?_⟩
        exact congrArg (evalDagUnaryOp dagOp) (sdcfRel_u16_pixel hRel (hxSDSh' ▸ hOutSD) (hxCFSh' ▸ hOutCF) si.val di.val si.isLt di.isLt)
      | none =>
        rw [hDag] at hEv
        cases uop with
        | log =>
          cases hL2 : extractNeActOp? (.lut .log2) with
          | none => rw [hL2] at hEv; cases hEv
          | some log2Act =>
            rw [hL2] at hEv; cases hEv
            refine ⟨_, rfl, tensorToTensorValLogical_sdcf_of_pointwise hs hd hOutSD hOutCF _ _ fun si di => ?_⟩
            rw [sdcfRel_u16_pixel hRel (hxSDSh' ▸ hOutSD) (hxCFSh' ▸ hOutCF) si.val di.val si.isLt di.isLt]
        | softplus =>
          cases hExp : extractNeActOp? (.lut .exp) with
          | none => rw [hExp] at hEv; cases hEv
          | some expAct =>
            cases hL2 : extractNeActOp? (.lut .log2) with
            | none => rw [hExp, hL2] at hEv; cases hEv
            | some log2Act =>
              rw [hExp, hL2] at hEv; cases hEv
              refine ⟨_, rfl, tensorToTensorValLogical_sdcf_of_pointwise hs hd hOutSD hOutCF _ _ fun si di => ?_⟩
              rw [sdcfRel_u16_pixel hRel (hxSDSh' ▸ hOutSD) (hxCFSh' ▸ hOutCF) si.val di.val si.isLt di.isLt]
        | abs | neg | square | scalarAdd _ | scalarSub _ | scalarRSub _ | scalarMul _ | scalarDiv _ | linearAct _ _ =>
          cases hEv

private theorem evalCoreLut_cf {sem : OpSemantics CoreOp CoreQuantScalar} (hsem : LayoutLiftSem sem)
    {s d : Nat} {act : Vane.Lut.NeActSpec} {xSD xCF : TensorVal UInt16} {ySD : TensorVal CoreQuantScalar}
    (hRel : SDCFRel s d (liftFp16Tensor xSD) (liftFp16Tensor xCF))
    (hEv : sem.evalOp (.lut act) [liftFp16Tensor xSD] [{ shape := #[1, s, d], dtype := .fp16 }] = some [ySD]) :
    ∃ yCF : TensorVal CoreQuantScalar,
      sem.evalOp (.lut act) [liftFp16Tensor xCF] [{ shape := #[1, d, 1, s], dtype := .fp16 }] = some [yCF] ∧
      SDCFRel s d ySD yCF := by
  obtain ⟨f, hf⟩ := hsem.lutEval
  have ⟨hs, hd, hxSDSh, hxCFSh, _⟩ := hRel
  have hxSDSh' : xSD.shape = [1, s, d] := hxSDSh
  have hxCFSh' : xCF.shape = [1, d, 1, s] := hxCFSh
  have hLogSD : logicalToDims? [1, s, d] = some { c := s, h := 1, w := d } := by
    simp [logicalToDims?, hs, hd]
  have hLogCF : logicalToDims? [1, d, 1, s] = some { c := d, h := 1, w := s } := by
    simp [logicalToDims?, hd, hs]
  rw [hf act xSD { shape := #[1, s, d], dtype := .fp16 }] at hEv
  rw [hf act xCF { shape := #[1, d, 1, s], dtype := .fp16 }]
  simp only [show (DType.fp16 != DType.fp16) = false from rfl, List.toList_toArray,
    Bool.false_eq_true, ↓reduceIte] at hEv ⊢
  split at hEv
  · rename_i actOp outD hExt hOutSD
    have ho1 : outD = { c := s, h := 1, w := d } := Option.some.inj (hOutSD.symm.trans hLogSD)
    subst ho1
    rw [dite_eq_left hxSDSh'] at hEv
    simp only [Option.map_some, List.map_cons, List.map_nil, Option.some.injEq, List.cons.injEq, and_true] at hEv
    subst hEv
    split
    · rename_i a2 outDCF hA2 hOutCF
      have ha2 : a2 = actOp := Option.some.inj (hA2.symm.trans hExt)
      have ho2 : outDCF = { c := d, h := 1, w := s } := Option.some.inj (hOutCF.symm.trans hLogCF)
      rcases ha2 with rfl
      rcases ho2 with rfl
      rw [dite_eq_left hxCFSh']
      refine ⟨_, rfl, tensorToTensorValLogical_sdcf_of_pointwise hs hd hOutSD hOutCF _ _ fun si di => ?_⟩
      exact congrArg (f a2) (sdcfRel_u16_pixel hRel (hxSDSh' ▸ hOutSD) (hxCFSh' ▸ hOutCF) si.val di.val si.isLt di.isLt)
    · rename_i hN
      exact False.elim (hN actOp { c := d, h := 1, w := s } hExt hLogCF)
  · cases hEv

private theorem evalCoreBinary_cf_gen
    {s d : Nat} {bop : ElemBinaryOp} {aSD bSD aCF bCF ySD : TensorVal UInt16}
    (hs : 0 < s) (hd : 0 < d)
    (hLenCF : max aCF.shape.length bCF.shape.length = 4)
    {daSD dbSD daCF dbCF : Vane.Pe.TensorDims}
    (hAlACF : alignToLogical? aCF.shape [1, d, 1, s] = some daCF)
    (hAlBCF : alignToLogical? bCF.shape [1, d, 1, s] = some dbCF)
    (hBcastCF : ({ c := d, h := 1, w := s } : Vane.Pe.TensorDims) = bcastDims daCF dbCF)
    (hBvACF : BcastValid daCF { c := d, h := 1, w := s })
    (hBvBCF : BcastValid dbCF { c := d, h := 1, w := s })
    (hAlASD : alignToLogical? aSD.shape [1, s, d] = some daSD)
    (hAlBSD : alignToLogical? bSD.shape [1, s, d] = some dbSD)
    (hPtA : ∀ (hpa : shapeProd aSD.shape = daSD.c * (daSD.h * daSD.w))
              (hpaCF : shapeProd aCF.shape = daCF.c * (daCF.h * daCF.w))
              (hbA : BcastValid daSD { c := s, h := 1, w := d })
              (si : Fin s) (di : Fin d),
              (tensorValToTensorAligned daCF aCF hpaCF).bget hBvACF di ⟨0, Nat.zero_lt_one⟩ si =
              (tensorValToTensorAligned daSD aSD hpa).bget hbA si ⟨0, Nat.zero_lt_one⟩ di)
    (hPtB : ∀ (hpb : shapeProd bSD.shape = dbSD.c * (dbSD.h * dbSD.w))
              (hpbCF : shapeProd bCF.shape = dbCF.c * (dbCF.h * dbCF.w))
              (hbB : BcastValid dbSD { c := s, h := 1, w := d })
              (si : Fin s) (di : Fin d),
              (tensorValToTensorAligned dbCF bCF hpbCF).bget hBvBCF di ⟨0, Nat.zero_lt_one⟩ si =
              (tensorValToTensorAligned dbSD bSD hpb).bget hbB si ⟨0, Nat.zero_lt_one⟩ di)
    (hEv : evalCoreBinaryVal bop aSD bSD { shape := #[1, s, d], dtype := .fp16 } = some [ySD]) :
    ∃ yCF : TensorVal UInt16,
      evalCoreBinaryVal bop aCF bCF { shape := #[1, d, 1, s], dtype := .fp16 } = some [yCF] ∧
      SDCFRel s d (liftFp16Tensor ySD) (liftFp16Tensor yCF) := by
  have hLogSD : logicalToDims? [1, s, d] = some { c := s, h := 1, w := d } := by
    simp [logicalToDims?, hs, hd]
  have hLogCF : logicalToDims? [1, d, 1, s] = some { c := d, h := 1, w := s } := by
    simp [logicalToDims?, hd, hs]
  have hpaCF : shapeProd aCF.shape = daCF.c * (daCF.h * daCF.w) := shapeProd_of_alignToLogical hAlACF
  have hpbCF : shapeProd bCF.shape = dbCF.c * (dbCF.h * dbCF.w) := shapeProd_of_alignToLogical hAlBCF
  unfold evalCoreBinaryVal at hEv ⊢
  simp only [show (DType.fp16 != DType.fp16) = false from rfl, List.toList_toArray,
    Bool.false_eq_true, ↓reduceIte] at hEv ⊢
  split at hEv
  · cases hEv
  · split at hEv
    · cases hEv
    · rename_i outD hOutSD
      have hoSD : outD = { c := s, h := 1, w := d } := Option.some.inj (hOutSD.symm.trans hLogSD)
      subst hoSD
      rw [hAlASD, hAlBSD] at hEv
      dsimp only at hEv
      split at hEv
      · rename_i hP0
        split at hEv
        · rename_i hb0
          have hLenNotNe : (max aCF.shape.length bCF.shape.length != ([1, d, 1, s] : List Nat).length) = false := by
            rw [hLenCF]; rfl
          rw [hLenNotNe]
          simp only [Bool.false_eq_true, ↓reduceIte]
          split
          · rename_i hN; rw [hLogCF] at hN; cases hN
          · rename_i outDCF hOutCF
            have hoCF : outDCF = { c := d, h := 1, w := s } := Option.some.inj (hOutCF.symm.trans hLogCF)
            subst hoCF
            rw [hAlACF, hAlBCF]
            dsimp only
            rw [dite_eq_left ⟨hpaCF, hpbCF, hBcastCF⟩, dite_eq_left ⟨hBvACF, hBvBCF⟩]
            cases hPe : coreBinaryToPeBinOp? bop with
            | some peBin =>
              rw [hPe] at hEv; cases hEv
              refine ⟨_, rfl, tensorToTensorValLogical_sdcf_of_pointwise hs hd hOutSD hOutCF _ _ fun si di => ?_⟩
              rw [hPtA hP0.1 hpaCF hb0.1 si di, hPtB hP0.2.1 hpbCF hb0.2 si di]
            | none =>
              rw [hPe] at hEv
              cases hInv : extractNeActOp? (.lut .inverse) with
              | none => rw [hInv] at hEv; cases hEv
              | some invAct =>
                rw [hInv] at hEv; cases hEv
                refine ⟨_, rfl, tensorToTensorValLogical_sdcf_of_pointwise hs hd hOutSD hOutCF _ _ fun si di => ?_⟩
                rw [hPtA hP0.1 hpaCF hb0.1 si di, hPtB hP0.2.1 hpbCF hb0.2 si di]
        · cases hEv
      · cases hEv

private theorem bget_same_dims {d : Vane.Pe.TensorDims} (t : Tensor UInt16 d)
    (hb : BcastValid d d) (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    t.bget hb ch r col = t ch r col := by
  unfold Tensor.bget bcastIdx
  congr 1
  · apply Fin.ext; dsimp only; split <;> simp_all <;> omega
  · apply Fin.ext; dsimp only; split <;> simp_all <;> omega
  · apply Fin.ext; dsimp only; split <;> simp_all <;> omega

private theorem bget_sdcf_eq {s d : Nat} {tSD tCF : TensorVal UInt16}
    (hRel : SDCFRel s d (liftFp16Tensor tSD) (liftFp16Tensor tCF))
    (hpSD : shapeProd tSD.shape = s * (1 * d))
    (hpCF : shapeProd tCF.shape = d * (1 * s))
    (hbSD : BcastValid { c := s, h := 1, w := d } { c := s, h := 1, w := d })
    (hbCF : BcastValid { c := d, h := 1, w := s } { c := d, h := 1, w := s })
    (si : Fin s) (di : Fin d) :
    (tensorValToTensorAligned { c := d, h := 1, w := s } tCF hpCF).bget hbCF di ⟨0, Nat.zero_lt_one⟩ si =
    (tensorValToTensorAligned { c := s, h := 1, w := d } tSD hpSD).bget hbSD si ⟨0, Nat.zero_lt_one⟩ di := by
  rw [bget_same_dims, bget_same_dims]
  obtain ⟨_, _, hSDSh, hCFSh, hData⟩ := hRel
  have hSDSh' : tSD.shape = [1, s, d] := hSDSh
  have hCFSh' : tCF.shape = [1, d, 1, s] := hCFSh
  unfold tensorValToTensorAligned
  have h1 : di.val * s + si.val < shapeProd tCF.shape := by rw [hCFSh', shapeProd_1_a_1_b]; exact mul_add_lt_mul di.isLt si.isLt
  have h2 : si.val * d + di.val < shapeProd tSD.shape := by rw [hSDSh', shapeProd_1_a_b]; exact mul_add_lt_mul si.isLt di.isLt
  have h1' : flatIdx4D { c := d, h := 1, w := s } di.val 0 si.val < shapeProd tCF.shape := by
    simpa [flatIdx4D] using h1
  have h2' : flatIdx4D { c := s, h := 1, w := d } si.val 0 di.val < shapeProd tSD.shape := by
    simpa [flatIdx4D] using h2
  have hf1 : (⟨flatIdx4D { c := d, h := 1, w := s } di.val 0 si.val, h1'⟩ : Fin (shapeProd tCF.shape)) = ⟨di.val * s + si.val, h1⟩ :=
    Fin.ext (by simp [flatIdx4D])
  have hf2 : (⟨flatIdx4D { c := s, h := 1, w := d } si.val 0 di.val, h2'⟩ : Fin (shapeProd tSD.shape)) = ⟨si.val * d + di.val, h2⟩ :=
    Fin.ext (by simp [flatIdx4D])
  dsimp only
  rw [hf1, hf2]
  exact CoreQuantScalar.fp16.inj (hData si.val di.val si.isLt di.isLt h1 h2)

private theorem evalCoreBinary_cf_both
    {s d : Nat} {bop : ElemBinaryOp} {aSD bSD aCF bCF ySD : TensorVal UInt16}
    (hRelA : SDCFRel s d (liftFp16Tensor aSD) (liftFp16Tensor aCF))
    (hRelB : SDCFRel s d (liftFp16Tensor bSD) (liftFp16Tensor bCF))
    (hEv : evalCoreBinaryVal bop aSD bSD { shape := #[1, s, d], dtype := .fp16 } = some [ySD]) :
    ∃ yCF : TensorVal UInt16,
      evalCoreBinaryVal bop aCF bCF { shape := #[1, d, 1, s], dtype := .fp16 } = some [yCF] ∧
      SDCFRel s d (liftFp16Tensor ySD) (liftFp16Tensor yCF) := by
  have ⟨hs, hd, haSDSh, haCFSh, _⟩ := hRelA
  have ⟨_, _, hbSDSh, hbCFSh, _⟩ := hRelB
  have haSDSh' : aSD.shape = [1, s, d] := haSDSh
  have haCFSh' : aCF.shape = [1, d, 1, s] := haCFSh
  have hbSDSh' : bSD.shape = [1, s, d] := hbSDSh
  have hbCFSh' : bCF.shape = [1, d, 1, s] := hbCFSh
  refine evalCoreBinary_cf_gen hs hd (by rw [haCFSh', hbCFSh']; rfl)
    (daSD := { c := s, h := 1, w := d }) (dbSD := { c := s, h := 1, w := d })
    (daCF := { c := d, h := 1, w := s }) (dbCF := { c := d, h := 1, w := s })
    (by rw [haCFSh']; simp [alignToLogical?, hs, hd])
    (by rw [hbCFSh']; simp [alignToLogical?, hs, hd])
    (by simp [bcastDims])
    ⟨hd, Nat.zero_lt_one, hs, Or.inr rfl, Or.inl rfl, Or.inr rfl⟩
    ⟨hd, Nat.zero_lt_one, hs, Or.inr rfl, Or.inl rfl, Or.inr rfl⟩
    (by rw [haSDSh']; simp [alignToLogical?, hs, hd])
    (by rw [hbSDSh']; simp [alignToLogical?, hs, hd])
    (fun hpa hpaCF hbA si di => bget_sdcf_eq hRelA hpa hpaCF hbA _ si di)
    (fun hpb hpbCF hbB si di => bget_sdcf_eq hRelB hpb hpbCF hbB _ si di)
    hEv

private def ClassifyBinaryConstResult (s d : Nat) (cSh : Array Nat) (cBytes : ByteArray)
    (cSD : TensorVal UInt16) : Prop :=
  0 < s ∧ 0 < d ∧
  cSh.all (· > 0) = true ∧
  cSh.size = 4 ∧
  cBytes.size = 2 * shapeProd cSh.toList ∧
  ∃ (dcSD dcCF : Vane.Pe.TensorDims) (_hAlSD : alignToLogical? cSD.shape [1, s, d] = some dcSD)
    (_hAlCF : alignToLogical? cSh.toList [1, d, 1, s] = some dcCF)
    (hBvCF : BcastValid dcCF { c := d, h := 1, w := s }),
    bcastDims { c := d, h := 1, w := s } dcCF = { c := d, h := 1, w := s } ∧
    bcastDims dcCF { c := d, h := 1, w := s } = { c := d, h := 1, w := s } ∧
    let cCF : TensorVal UInt16 := {
      shape := cSh.toList
      data := fun idx => (f16BytesToWords cBytes).getD idx.val 0x0000
    }
    ∀ (hpSD : shapeProd cSD.shape = dcSD.c * (dcSD.h * dcSD.w))
      (hpCF : shapeProd cCF.shape = dcCF.c * (dcCF.h * dcCF.w))
      (hbSD : BcastValid dcSD { c := s, h := 1, w := d })
      (si : Fin s) (di : Fin d),
      (tensorValToTensorAligned dcCF cCF hpCF).bget hBvCF di ⟨0, Nat.zero_lt_one⟩ si =
      (tensorValToTensorAligned dcSD cSD hpSD).bget hbSD si ⟨0, Nat.zero_lt_one⟩ di

private theorem classifyBinaryConstCF_cases {s d : Nat} {cInfo : StaticFp16Info}
    {kind : BinaryConstCFKind} {cSh : Array Nat} {cBytes : ByteArray}
    (hCls : classifyBinaryConstCF s d cInfo = some (kind, cSh, cBytes)) :
    0 < s ∧ 0 < d ∧
      (((cInfo.shape.toList = [] ∨ cInfo.shape.toList = [1] ∨
          cInfo.shape.toList = [1, 1] ∨ cInfo.shape.toList = [1, 1, 1]) ∧
          cInfo.bytes.size = 2 ∧ kind = .scalar ∧ cSh = #[1, 1, 1, 1] ∧ cBytes = cInfo.bytes) ∨
       ((cInfo.shape.toList = [d] ∨ cInfo.shape.toList = [1, d] ∨
          cInfo.shape.toList = [1, 1, d]) ∧
          cInfo.bytes.size = 2 * d ∧ kind = .channel ∧ cSh = #[1, d, 1, 1] ∧ cBytes = cInfo.bytes) ∨
       (cInfo.shape.toList = [1, s, d] ∧
          cInfo.bytes.size = 2 * (s * d) ∧ kind = .full ∧ cSh = #[1, d, 1, s] ∧
          cBytes = transposeFp162D cInfo.bytes s d)) := by
  unfold classifyBinaryConstCF at hCls
  by_cases hZero : (s == 0 || d == 0) = true
  · simp [hZero] at hCls
  · simp only [hZero, Bool.false_eq_true, ↓reduceIte] at hCls
    have hs : 0 < s := by
      cases hs0 : s with | zero => simp [hs0] at hZero | succ _ => omega
    have hd : 0 < d := by
      cases hd0 : d with | zero => simp [hd0] at hZero | succ _ => omega
    refine ⟨hs, hd, ?_⟩
    split at hCls <;> first
      | cases hCls
      | (rename_i hL
         obtain ⟨hCond, hEq⟩ := option_ite_some_none hCls
         simp only [Bool.and_eq_true, beq_iff_eq] at hCond
         rcases Prod.mk.inj (Option.some.inj hEq) with ⟨rfl, hEq2⟩
         rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
         first
           | exact Or.inl ⟨by simp [hL], hCond, rfl, rfl, rfl⟩
           | (rcases hCond with ⟨rfl, hBd⟩
              exact Or.inr (Or.inl ⟨by simp [hL], hBd, rfl, rfl, rfl⟩))
           | (rcases hCond with ⟨⟨hEqS, hEqD⟩, hBsd⟩
              rcases hEqS.symm with rfl; rcases hEqD.symm with rfl
              exact Or.inr (Or.inr ⟨hL, hBsd, rfl, rfl, rfl⟩)))

private theorem classifyBinaryConstCF_spec
    {s d : Nat} {cInfo : StaticFp16Info} {kind : BinaryConstCFKind} {cSh : Array Nat} {cBytes : ByteArray}
    {cSD : TensorVal UInt16}
    (hCls : classifyBinaryConstCF s d cInfo = some (kind, cSh, cBytes))
    (hSt : StaticRel cInfo.shape.toList cInfo.bytes (liftFp16Tensor cSD)) :
    ClassifyBinaryConstResult s d cSh cBytes cSD := by
  obtain ⟨hBSz, hcSh, _, hcData⟩ := hSt
  have hcSh' : cSD.shape = cInfo.shape.toList := hcSh
  have hcData' : ∀ (idx : Fin (shapeProd cSD.shape)),
      cSD.data idx = (f16BytesToWords cInfo.bytes).getD idx.val 0x0000 := fun idx =>
    CoreQuantScalar.fp16.inj (hcData idx)
  obtain ⟨hs, hd, hCases⟩ := classifyBinaryConstCF_cases hCls
  rcases hCases with ⟨hSh, hB2, rfl, rfl, rfl⟩ | ⟨hSh, hBd, rfl, rfl, rfl⟩ | ⟨hSh, hBsd, rfl, rfl, rfl⟩
  · have hAlSD : alignToLogical? cSD.shape [1, s, d] = some { c := 1, h := 1, w := 1 } := by
      rw [hcSh']; rcases hSh with h | h | h | h <;> (rw [h]; simp [alignToLogical?, hs, hd])
    have hPosSh : (#[1, 1, 1, 1] : Array Nat).all (· > 0) = true := by
      rw [← Array.all_toList]; decide
    refine ⟨hs, hd, hPosSh, rfl, by simp [shapeProd, hB2],
      { c := 1, h := 1, w := 1 }, { c := 1, h := 1, w := 1 }, hAlSD,
      by simp [alignToLogical?, hd, hs],
      ⟨Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩,
      by simp [bcastDims, Nat.max_eq_left hs, Nat.max_eq_left hd],
      by simp [bcastDims, Nat.max_eq_right hs, Nat.max_eq_right hd],
      fun hpSD hpCF hbSD si di => ?_⟩
    unfold Tensor.bget tensorValToTensorAligned
    dsimp only
    rw [hcData']
    simp [flatIdx4D, bcastIdx]
  · have hAlSD : alignToLogical? cSD.shape [1, s, d] = some { c := 1, h := 1, w := d } := by
      rw [hcSh']; rcases hSh with h | h | h <;> (rw [h]; simp [alignToLogical?, hs, hd])
    have hPosSh : (#[1, d, 1, 1] : Array Nat).all (· > 0) = true := by
      rw [← Array.all_toList]; simp [hd]
    refine ⟨hs, hd, hPosSh, rfl, by simp [shapeProd, hBd],
      { c := 1, h := 1, w := d }, { c := d, h := 1, w := 1 }, hAlSD,
      by simp [alignToLogical?, hd, hs],
      ⟨hd, Nat.zero_lt_one, Nat.zero_lt_one, Or.inr rfl, Or.inl rfl, Or.inl rfl⟩,
      by simp [bcastDims, Nat.max_eq_left hs],
      by simp [bcastDims, Nat.max_eq_right hs],
      fun hpSD hpCF hbSD si di => ?_⟩
    unfold Tensor.bget tensorValToTensorAligned
    dsimp only
    rw [hcData']
    simp [flatIdx4D, bcastIdx]
  · have hPosSh : (#[1, d, 1, s] : Array Nat).all (· > 0) = true := by
      rw [← Array.all_toList]; simp [hs, hd]
    have hTrSz : (transposeFp162D cInfo.bytes s d).size = 2 * shapeProd [1, d, 1, s] := by
      rw [shapeProd_1_a_1_b]
      exact transposeFp162D_size cInfo.bytes s d hs hd hBsd
    have hBvFull : BcastValid { c := d, h := 1, w := s } { c := d, h := 1, w := s } :=
      ⟨hd, Nat.zero_lt_one, hs, Or.inr rfl, Or.inl rfl, Or.inr rfl⟩
    refine ⟨hs, hd, hPosSh, rfl, hTrSz,
      { c := s, h := 1, w := d }, { c := d, h := 1, w := s },
      by rw [hcSh', hSh]; simp [alignToLogical?, hs, hd],
      by simp [alignToLogical?, hs, hd],
      hBvFull,
      by simp [bcastDims],
      by simp [bcastDims],
      fun hpSD hpCF hbSD si di => ?_⟩
    rw [bget_same_dims, bget_same_dims]
    unfold tensorValToTensorAligned
    dsimp only
    rw [hcData']
    simp only [flatIdx4D, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
    exact f16BytesToWords_transposeFp162D cInfo.bytes s d hs hd hBsd di.val si.val di.isLt si.isLt

private theorem evalCoreBinary_cf_constRight
    {s d : Nat} {bop : ElemBinaryOp} {aSD aCF bSD ySD : TensorVal UInt16}
    {bInfo : StaticFp16Info} {kind : BinaryConstCFKind} {cSh : Array Nat} {cBytes : ByteArray}
    (hRelA : SDCFRel s d (liftFp16Tensor aSD) (liftFp16Tensor aCF))
    (hStB : StaticRel bInfo.shape.toList bInfo.bytes (liftFp16Tensor bSD))
    (hCls : classifyBinaryConstCF s d bInfo = some (kind, cSh, cBytes))
    (hEv : evalCoreBinaryVal bop aSD bSD { shape := #[1, s, d], dtype := .fp16 } = some [ySD]) :
    let cCF : TensorVal UInt16 := {
      shape := cSh.toList
      data := fun idx => (f16BytesToWords cBytes).getD idx.val 0x0000
    }
    ∃ yCF : TensorVal UInt16,
      evalCoreBinaryVal bop aCF cCF { shape := #[1, d, 1, s], dtype := .fp16 } = some [yCF] ∧
      SDCFRel s d (liftFp16Tensor ySD) (liftFp16Tensor yCF) := by
  have ⟨hs, hd, haSDSh, haCFSh, _⟩ := hRelA
  obtain ⟨_, _, _, hcSz4, _, dcSD, dcCF, hAlBSD, hAlBCF, hBvBCF, hBcastR, _, hPtB⟩ :=
    classifyBinaryConstCF_spec hCls hStB
  have haSDSh' : aSD.shape = [1, s, d] := haSDSh
  have haCFSh' : aCF.shape = [1, d, 1, s] := haCFSh
  refine evalCoreBinary_cf_gen hs hd (by rw [haCFSh']; simp [hcSz4])
    (daSD := { c := s, h := 1, w := d }) (dbSD := dcSD)
    (daCF := { c := d, h := 1, w := s }) (dbCF := dcCF)
    (by rw [haCFSh']; simp [alignToLogical?, hs, hd])
    hAlBCF hBcastR.symm ⟨hd, Nat.zero_lt_one, hs, Or.inr rfl, Or.inl rfl, Or.inr rfl⟩ hBvBCF
    (by rw [haSDSh']; simp [alignToLogical?, hs, hd])
    hAlBSD
    (fun hpa hpaCF hbA si di => bget_sdcf_eq hRelA hpa hpaCF hbA _ si di)
    hPtB hEv

private theorem evalCoreBinary_cf_constLeft
    {s d : Nat} {bop : ElemBinaryOp} {aSD bSD bCF ySD : TensorVal UInt16}
    {aInfo : StaticFp16Info} {kind : BinaryConstCFKind} {cSh : Array Nat} {cBytes : ByteArray}
    (hRelB : SDCFRel s d (liftFp16Tensor bSD) (liftFp16Tensor bCF))
    (hStA : StaticRel aInfo.shape.toList aInfo.bytes (liftFp16Tensor aSD))
    (hCls : classifyBinaryConstCF s d aInfo = some (kind, cSh, cBytes))
    (hEv : evalCoreBinaryVal bop aSD bSD { shape := #[1, s, d], dtype := .fp16 } = some [ySD]) :
    let cCF : TensorVal UInt16 := {
      shape := cSh.toList
      data := fun idx => (f16BytesToWords cBytes).getD idx.val 0x0000
    }
    ∃ yCF : TensorVal UInt16,
      evalCoreBinaryVal bop cCF bCF { shape := #[1, d, 1, s], dtype := .fp16 } = some [yCF] ∧
      SDCFRel s d (liftFp16Tensor ySD) (liftFp16Tensor yCF) := by
  have ⟨hs, hd, hbSDSh, hbCFSh, _⟩ := hRelB
  obtain ⟨_, _, _, hcSz4, _, dcSD, dcCF, hAlASD, hAlACF, hBvACF, _, hBcastL, hPtA⟩ :=
    classifyBinaryConstCF_spec hCls hStA
  have hbSDSh' : bSD.shape = [1, s, d] := hbSDSh
  have hbCFSh' : bCF.shape = [1, d, 1, s] := hbCFSh
  refine evalCoreBinary_cf_gen hs hd (by rw [hbCFSh']; simp [hcSz4])
    (daSD := dcSD) (dbSD := { c := s, h := 1, w := d })
    (daCF := dcCF) (dbCF := { c := d, h := 1, w := s })
    hAlACF (by rw [hbCFSh']; simp [alignToLogical?, hs, hd])
    hBcastL.symm hBvACF ⟨hd, Nat.zero_lt_one, hs, Or.inr rfl, Or.inl rfl, Or.inr rfl⟩
    hAlASD (by rw [hbSDSh']; simp [alignToLogical?, hs, hd])
    hPtA
    (fun hpb hpbCF hbB si di => bget_sdcf_eq hRelB hpb hpbCF hbB _ si di)
    hEv

-- ============================================================================
-- 5. Static-Map, Helper-Emitter WF & Semantic Lemmas
-- ============================================================================

private theorem evalNode_single {Op α : Type} {sem : OpSemantics Op α} {env : Env α}
    {nd : IRNode Op} {inVals : List (TensorVal α)} {outId : ValueId} {outTy : TensorType}
    {outVal : TensorVal α}
    (hOut : nd.outputs.toList = [(outId, outTy)])
    (hLu : lookupAll env nd.inputs.toList = some inVals)
    (hOp : sem.evalOp nd.op inVals [outTy] = some [outVal])
    (hSh : outVal.shape = outTy.shape.toList) :
    evalNode sem env nd = some (bindOutputs env [(outId, outTy)] [outVal]) := by
  unfold evalNode
  rw [hLu, hOut]
  simp only [List.map_cons, List.map_nil, hOp, shapesMatch, hSh, beq_self_eq_true, Bool.and_true, ↓reduceIte]

private theorem bindOutputs_single {α : Type} (env : Env α) (outId : ValueId) (outTy : TensorType)
    (outVal : TensorVal α) (v : ValueId) :
    bindOutputs env [(outId, outTy)] [outVal] v = if v = outId then some outVal else env v := by
  unfold bindOutputs Env.set
  by_cases h : v = outId
  · subst h; simp [bindOutputs]
  · simp [bindOutputs, h]

private theorem bindOutputs_single_self {α : Type} (env : Env α) (outId : ValueId) (outTy : TensorType)
    (outVal : TensorVal α) :
    bindOutputs env [(outId, outTy)] [outVal] outId = some outVal := by
  rw [bindOutputs_single]; simp

private theorem bindOutputs_single_ne {α : Type} (env : Env α) (outId : Nat) (outTy : TensorType)
    (outVal : TensorVal α) {v : Nat} (hne : v ≠ outId) :
    bindOutputs env [(outId, outTy)] [outVal] v = env v := by
  rw [bindOutputs_single]; simp [hne]

private theorem unliftFp16Tensor_some_eq {t : TensorVal CoreQuantScalar} {x : TensorVal UInt16}
    (h : unliftFp16Tensor? t = some x) : t = liftFp16Tensor x := by
  unfold unliftFp16Tensor? at h
  obtain ⟨hall, heq⟩ := option_ite_some_none h
  cases heq
  refine tensorVal_ext rfl fun i h1 _ => ?_
  have hall' := List.all_eq_true.mp hall i (List.mem_range.mpr h1)
  dsimp only [liftFp16Tensor]
  rw [dite_eq_left h1] at hall'
  cases ht : t.data ⟨i, h1⟩ with
  | fp16 u => rfl
  | _ => rw [ht] at hall'; cases hall'

private theorem unliftFp16Tensors_single {t : TensorVal CoreQuantScalar} {xs : List (TensorVal UInt16)}
    (h : unliftFp16Tensors? [t] = some xs) : ∃ x, xs = [x] ∧ t = liftFp16Tensor x := by
  unfold unliftFp16Tensors? at h
  cases hu : unliftFp16Tensor? t with
  | none => rw [hu] at h; cases h
  | some x =>
    rw [hu] at h; simp [unliftFp16Tensors?] at h
    exact ⟨x, h.symm, unliftFp16Tensor_some_eq hu⟩

private theorem unliftFp16Tensors_pair {t1 t2 : TensorVal CoreQuantScalar} {xs : List (TensorVal UInt16)}
    (h : unliftFp16Tensors? [t1, t2] = some xs) :
    ∃ x1 x2, xs = [x1, x2] ∧ t1 = liftFp16Tensor x1 ∧ t2 = liftFp16Tensor x2 := by
  unfold unliftFp16Tensors? at h
  cases hu1 : unliftFp16Tensor? t1 with
  | none => rw [hu1] at h; cases h
  | some x1 =>
    rw [hu1] at h
    cases hu2 : unliftFp16Tensors? [t2] with
    | none => rw [hu2] at h; cases h
    | some xs2 =>
      rw [hu2] at h; dsimp only at h
      obtain ⟨x2, rfl, ht2⟩ := unliftFp16Tensors_single hu2
      cases h
      exact ⟨x1, x2, rfl, unliftFp16Tensor_some_eq hu1, ht2⟩

private theorem sdcfRel_left_unique {α : Type} {s d : Nat} {t1 t2 tCF : TensorVal α}
    (h1 : SDCFRel s d t1 tCF) (h2 : SDCFRel s d t2 tCF) : t1 = t2 := by
  obtain ⟨hs, hd, hsh1, hcfSh, hd1⟩ := h1
  obtain ⟨_, _, hsh2, _, hd2⟩ := h2
  refine tensorVal_ext (hsh1.trans hsh2.symm) fun i hi1 hi2 => ?_
  have hlt : i < s * d := by rw [hsh1, shapeProd_1_a_b] at hi1; exact hi1
  have hsi : i / d < s := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hdi : i % d < d := Nat.mod_lt i hd
  have hEq : (i / d) * d + i % d = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i d
  have hCFIdx : (i % d) * s + i / d < shapeProd tCF.shape := by
    rw [hcfSh, shapeProd_1_a_1_b]; exact mul_add_lt_mul hdi hsi
  have hi1' : (i / d) * d + i % d < shapeProd t1.shape := by rwa [hEq]
  have hi2' : (i / d) * d + i % d < shapeProd t2.shape := by rwa [hEq]
  have hA := hd1 (i / d) (i % d) hsi hdi hCFIdx hi1'
  have hB := hd2 (i / d) (i % d) hsi hdi hCFIdx hi2'
  have he : t1.data ⟨(i / d) * d + i % d, hi1'⟩ = t2.data ⟨(i / d) * d + i % d, hi2'⟩ :=
    hA.symm.trans hB
  have hf1 : (⟨i, hi1⟩ : Fin (shapeProd t1.shape)) = ⟨(i / d) * d + i % d, hi1'⟩ := Fin.ext hEq.symm
  have hf2 : (⟨i, hi2⟩ : Fin (shapeProd t2.shape)) = ⟨(i / d) * d + i % d, hi2'⟩ := Fin.ext hEq.symm
  rw [hf1, hf2]; exact he

private theorem sdcfRel_right_liftFp16 {s d : Nat} {tSD : TensorVal UInt16}
    {tCF : TensorVal CoreQuantScalar}
    (hRel : SDCFRel s d (liftFp16Tensor tSD) tCF) :
    ∃ tCFF : TensorVal UInt16, tCF = liftFp16Tensor tCFF := by
  obtain ⟨hs, hd, hSDSh, hCFSh, hData⟩ := hRel
  refine ⟨{ shape := tCF.shape, data := fun idx =>
      match tCF.data idx with | .fp16 u => u | _ => 0x0000 }, ?_⟩
  refine tensorVal_ext rfl fun i hi1 _ => ?_
  dsimp only [liftFp16Tensor]
  have hlt : i < d * s := by rw [hCFSh, shapeProd_1_a_1_b] at hi1; exact hi1
  have hdi : i / s < d := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hsi : i % s < s := Nat.mod_lt i hs
  have hEq : (i / s) * s + i % s = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i s
  have hCFIdx : (i / s) * s + i % s < shapeProd tCF.shape := by rwa [hEq]
  have hSDIdx : (i % s) * d + i / s < shapeProd (liftFp16Tensor tSD).shape := by
    rw [hSDSh, shapeProd_1_a_b]; exact mul_add_lt_mul hsi hdi
  have hD := hData (i % s) (i / s) hsi hdi hCFIdx hSDIdx
  have hf : (⟨i, hi1⟩ : Fin (shapeProd tCF.shape)) = ⟨(i / s) * s + i % s, hCFIdx⟩ := Fin.ext hEq.symm
  rw [hf, hD]; rfl

private theorem staticRel_liftFp16 {sh : List Nat} {bs : ByteArray} {t : TensorVal CoreQuantScalar}
    (hSt : StaticRel sh bs t) :
    ∃ tF : TensorVal UInt16, t = liftFp16Tensor tF := by
  obtain ⟨_, _, _, hData⟩ := hSt
  refine ⟨{ shape := t.shape, data := fun idx =>
      match t.data idx with | .fp16 u => u | _ => 0x0000 }, ?_⟩
  refine tensorVal_ext rfl fun i hi1 _ => ?_
  dsimp only [liftFp16Tensor]
  rw [hData ⟨i, hi1⟩]

private theorem staticRel_of_const_fp16 {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) {bs : ByteArray} {outTy : TensorType} {t : TensorVal CoreQuantScalar}
    (hDt : outTy.dtype = .fp16) (hPos : outTy.hasPositiveDims = true)
    (hSz : bs.size = 2 * shapeProd outTy.shape.toList)
    (hEv : sem.evalOp (.const (.fp16 bs)) [] [outTy] = some [t]) :
    StaticRel outTy.shape.toList bs t := by
  rw [hsem.nonLut _ _ _ (fun _ h => by cases h)] at hEv
  unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute coreFp16EvalCompute
    constPayloadToF16Words? at hEv
  dsimp only [unliftFp16Tensors?] at hEv
  rw [hPos, hDt] at hEv
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hSz, beq_self_eq_true,
    Option.map_some, List.map_cons, List.map_nil, Option.some.injEq, List.cons.injEq, and_true] at hEv
  subst hEv
  refine ⟨hSz, rfl, ?_, fun idx => rfl⟩
  intro d hd
  have hAll := Array.all_eq_true_iff_forall_mem.mp hPos d (Array.mem_def.mpr hd)
  exact decide_eq_true_eq.mp hAll

private theorem staticRel_of_concat1 {r0 r1 f : Nat} {bs0 bs1 : ByteArray}
    {t0 t1 tO : TensorVal CoreQuantScalar}
    (hr0 : 0 < r0) (hr1 : 0 < r1) (hf : 0 < f)
    (hSt0 : StaticRel [1, r0, f] bs0 t0)
    (hSt1 : StaticRel [1, r1, f] bs1 t1)
    (hCat : evalConcat 1 [t0, t1] = some tO) :
    StaticRel [1, r0 + r1, f] (bs0 ++ bs1) tO := by
  obtain ⟨hBs0, hSh0, _, hData0⟩ := hSt0
  obtain ⟨hBs1, hSh1, _, hData1⟩ := hSt1
  cases t0 with | mk sh0 d0 =>
  cases t1 with | mk sh1 d1 =>
  dsimp only at hSh0 hSh1 hData0 hData1
  subst hSh0; subst hSh1
  have hBs0' : bs0.size = 2 * (r0 * f) := by simpa [shapeProd_1_a_b] using hBs0
  have hBs1' : bs1.size = 2 * (r1 * f) := by simpa [shapeProd_1_a_b] using hBs1
  have hPos0 : ([1, r0, f] : List Nat).all (· > 0) = true := by simp [hr0, hf]
  have hPos1 : ([1, r1, f] : List Nat).all (· > 0) = true := by simp [hr1, hf]
  have hN0Pos : 0 < shapeProd [1, r0, f] := by rw [shapeProd_1_a_b]; exact Nat.mul_pos hr0 hf
  have hCompat : ([⟨[1, r0, f], d0⟩, ⟨[1, r1, f], d1⟩] : List (TensorVal CoreQuantScalar)).all (fun t =>
      t.shape.length == ([1, r0, f] : List Nat).length &&
      t.shape.all (· > 0) &&
      (List.range ([1, r0, f] : List Nat).length).all fun i => i == 1 || t.shape.getD i 0 == ([1, r0, f] : List Nat).getD i 0) = true := by
    have hR : List.range 3 = [0, 1, 2] := rfl
    simp [hPos0, hPos1, hR]
  unfold evalConcat at hCat
  have hPre : (1 ≥ ([1, r0, f] : List Nat).length || !([1, r0, f] : List Nat).all (· > 0)) = false := by
    rw [hPos0]; rfl
  simp only [hPre, Bool.false_eq_true, ↓reduceIte, hCompat, Bool.not_true, dite_eq_left hN0Pos] at hCat
  cases hCat
  have hOutSh : ((List.range ([1, r0, f] : List Nat).length).map fun i =>
      if i == 1 then ([⟨[1, r0, f], d0⟩, ⟨[1, r1, f], d1⟩] : List (TensorVal CoreQuantScalar)).foldl (fun acc t => acc + t.shape.getD 1 0) 0
      else ([1, r0, f] : List Nat).getD i 0) = [1, r0 + r1, f] := by
    have hR : List.range 3 = [0, 1, 2] := rfl
    change ((List.range 3).map _) = _
    rw [hR]; simp
  refine ⟨by rw [ByteArray.size_append, shapeProd_1_a_b, hBs0', hBs1', Nat.add_mul, Nat.mul_add],
    hOutSh, by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> omega,
    fun idx => ?_⟩
  dsimp only
  have hIdxLt : idx.val < (r0 + r1) * f :=
    shapeProd_1_a_b (r0 + r1) f ▸ congrArg shapeProd hOutSh ▸ idx.isLt
  have hri : idx.val / f < r0 + r1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hfi : idx.val % f < f := Nat.mod_lt idx.val hf
  have hEq : (idx.val / f) * f + idx.val % f = idx.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx.val f
  have hUnf : unflatten ((List.range ([1, r0, f] : List Nat).length).map fun i =>
      if i == 1 then ([⟨[1, r0, f], d0⟩, ⟨[1, r1, f], d1⟩] : List (TensorVal CoreQuantScalar)).foldl (fun acc t => acc + t.shape.getD 1 0) 0
      else ([1, r0, f] : List Nat).getD i 0) idx.val = [0, idx.val / f, idx.val % f] := by
    rw [congrArg (fun sh => unflatten sh idx.val) hOutSh]
    simp only [unflatten, shapeProd, Nat.mul_one]
    rw [Nat.div_eq_of_lt hIdxLt, Nat.mod_eq_of_lt hIdxLt, Nat.div_one]
  simp only [hUnf]
  have hAx : ([0, idx.val / f, idx.val % f] : List Nat).getD 1 0 = idx.val / f := rfl
  rw [hAx]
  unfold concatLookup
  simp only [show ({ shape := [1, r0, f], data := d0 } : TensorVal CoreQuantScalar).shape.getD 1 0 = r0 from rfl]
  by_cases hlt : idx.val / f < r0
  · simp only [hlt, ↓reduceIte]
    have hInC : ((List.range ([1, r0, f] : List Nat).length).map fun i =>
        if i == 1 then idx.val / f else ([0, idx.val / f, idx.val % f] : List Nat).getD i 0) =
        [0, idx.val / f, idx.val % f] := rfl
    simp only [hInC]
    have hFl : flatIndex [1, r0, f] [0, idx.val / f, idx.val % f] = idx.val := by
      simp [flatIndex, shapeProd, hEq]
    have hFlLt : flatIndex [1, r0, f] [0, idx.val / f, idx.val % f] < shapeProd [1, r0, f] := by
      rw [hFl]; exact Nat.lt_of_lt_of_eq (by rw [← hEq]; exact mul_add_lt_mul hlt hfi) (shapeProd_1_a_b r0 f).symm
    rw [dite_eq_left hFlLt, hData0]
    congr 1; dsimp only; rw [hFl]
    exact (f16BytesToWords_append_left bs0 bs1 (r0 * f) (r1 * f) idx.val hBs0' hBs1'
      (by rw [← hEq]; exact mul_add_lt_mul hlt hfi)).symm
  · simp only [hlt, ↓reduceIte]
    unfold concatLookup
    have hlt2 : idx.val / f - r0 < r1 := by omega
    simp only [show ({ shape := [1, r1, f], data := d1 } : TensorVal CoreQuantScalar).shape.getD 1 0 = r1 from rfl,
      hlt2, ↓reduceIte]
    have hInC : ((List.range ([1, r0, f] : List Nat).length).map fun i =>
        if i == 1 then idx.val / f - r0 else ([0, idx.val / f, idx.val % f] : List Nat).getD i 0) =
        [0, idx.val / f - r0, idx.val % f] := rfl
    simp only [hInC]
    have hGe : r0 * f ≤ (idx.val / f) * f := Nat.mul_le_mul_right f (by omega)
    have hFl : flatIndex [1, r1, f] [0, idx.val / f - r0, idx.val % f] = idx.val - r0 * f := by
      simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add]
      rw [Nat.sub_mul]; omega
    have hSubLt : idx.val - r0 * f < r1 * f := by rw [Nat.add_mul] at hIdxLt; omega
    have hFlLt : flatIndex [1, r1, f] [0, idx.val / f - r0, idx.val % f] < shapeProd [1, r1, f] := by
      rw [hFl]; exact (shapeProd_1_a_b r1 f).symm ▸ hSubLt
    rw [dite_eq_left hFlLt, hData1]
    congr 1; dsimp only; rw [hFl]
    have hIdxEq : r0 * f + (idx.val - r0 * f) = idx.val := by omega
    have hApp := f16BytesToWords_append_right bs0 bs1 (r0 * f) (r1 * f) (idx.val - r0 * f) hBs0' hBs1' hSubLt
    rw [hIdxEq] at hApp
    exact hApp.symm

private theorem staticRel_of_slice1 {f : Nat} {bs : ByteArray}
    {t0 tO : TensorVal CoreQuantScalar}
    (hf : 0 < f) (hSt0 : StaticRel [1, 2, f] bs t0)
    (hSl : evalSlice #[0, 0, 0] #[1, 1, f] #[1, 1, 1] t0 = some tO) :
    StaticRel [1, 1, f] (bs.extract 0 (2 * f)) tO := by
  obtain ⟨hBs, hSh0, _, hData0⟩ := hSt0
  cases t0 with | mk sh0 d0 =>
  dsimp only at hSh0 hData0
  subst hSh0
  have hBs' : bs.size = 2 * (2 * f) := by simpa [shapeProd_1_a_b] using hBs
  have hVal : validSliceParams [1, 2, f] #[0, 0, 0] #[1, 1, f] #[1, 1, 1] = true := by
    unfold validSliceParams
    have hR : List.range ([1, 2, f] : List Nat).length = [0, 1, 2] := rfl
    rw [hR]; simp [hf]
  have hPos0 : ([1, 2, f] : List Nat).all (· > 0) = true := by simp [hf]
  have hN0Pos : 0 < shapeProd [1, 2, f] := by rw [shapeProd_1_a_b]; omega
  have hOutSh : sliceShape [1, 2, f] #[0, 0, 0] #[1, 1, f] #[1, 1, 1] = [1, 1, f] := by
    unfold sliceShape
    have hR : List.range ([1, 2, f] : List Nat).length = [0, 1, 2] := rfl
    rw [hR]; simp only [List.map_cons, List.map_nil, sliceAxisDim]
    have hnf : ¬ (f ≤ 0) := by omega
    simp [hnf]
  unfold evalSlice at hSl
  rw [ite_eq_left (by rw [hVal, hPos0]; rfl), dite_eq_left hN0Pos] at hSl
  cases hSl
  refine ⟨by rw [ByteArray.size_extract, shapeProd_1_a_b, hBs', Nat.min_eq_left (by omega)]; omega,
    hOutSh, by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> omega,
    fun idx => ?_⟩
  dsimp only
  have hIdxLt : idx.val < f := by
    have h : idx.val < 1 * f := shapeProd_1_a_b 1 f ▸ congrArg shapeProd hOutSh ▸ idx.isLt
    omega
  have hUnf : unflatten (sliceShape [1, 2, f] #[0, 0, 0] #[1, 1, f] #[1, 1, 1]) idx.val = [0, 0, idx.val] := by
    rw [congrArg (fun sh => unflatten sh idx.val) hOutSh]
    simp only [unflatten, shapeProd, Nat.mul_one, Nat.one_mul]
    rw [Nat.div_eq_of_lt hIdxLt, Nat.mod_eq_of_lt hIdxLt, Nat.div_eq_of_lt hIdxLt, Nat.mod_eq_of_lt hIdxLt, Nat.div_one]
  generalize hCoords : unflatten _ idx.val = coords
  have hCoordsEq : coords = [0, 0, idx.val] := hCoords.symm.trans hUnf
  subst hCoordsEq
  have hInC : ((List.range ([1, 2, f] : List Nat).length).map fun i =>
      (#[0, 0, 0] : Array Nat).getD i 0 +
        ([0, 0, idx.val] : List Nat).getD i 0 * (#[1, 1, 1] : Array Nat).getD i 0) =
      [0, 0, idx.val] := by
    have hR : List.range 3 = [0, 1, 2] := rfl
    change ((List.range 3).map _) = _
    rw [hR]; simp
  generalize hInCDef : ((List.range ([1, 2, f] : List Nat).length).map _) = inCoords
  have hInCEq : inCoords = [0, 0, idx.val] := hInCDef.symm.trans hInC
  subst hInCEq
  have hFl : flatIndex [1, 2, f] [0, 0, idx.val] = idx.val := by
    simp [flatIndex, shapeProd]
  have hFlLt : flatIndex [1, 2, f] [0, 0, idx.val] < shapeProd [1, 2, f] := by
    rw [hFl]; exact Nat.lt_of_lt_of_le hIdxLt (by rw [shapeProd_1_a_b]; omega)
  rw [dite_eq_left hFlLt, hData0]
  congr 1; dsimp only; rw [hFl]
  exact (f16BytesToWords_extract_zero bs f idx.val (by omega) hIdxLt).symm

private theorem checkContigTrChunks_spec {α : Type}
    {trChunkMap : Array (Option (ValueId × Nat × Nat × Nat × Nat))}
    {env : Env α} {v4d d s : Nat} {t4 : TensorVal α}
    (hInv : ∀ vid v4' off endOff d' s',
      vidMapGet trChunkMap vid = some (v4', off, endOff, d', s') →
      ∃ t4' tTr, env v4' = some t4' ∧ env vid = some tTr ∧ TrChunkRel off endOff d' s' t4' tTr)
    (hV4 : env v4d = some t4)
    {vids : List ValueId} {curOff : Nat}
    (hChk : checkContigTrChunks trChunkMap v4d d s vids curOff = true) :
    ∃ ts, lookupAll env vids = some ts ∧ ContigTrChunks d s t4 curOff ts := by
  induction vids generalizing curOff with
  | nil =>
    unfold checkContigTrChunks at hChk
    have hEq : curOff = d := beq_iff_eq.mp hChk
    subst hEq
    exact ⟨[], rfl, .nil⟩
  | cons vid rest ih =>
    unfold checkContigTrChunks at hChk
    cases hGet : vidMapGet trChunkMap vid with
    | none => rw [hGet] at hChk; cases hChk
    | some entry =>
      rcases entry with ⟨v4d', off, endOff, d', s'⟩
      rw [hGet] at hChk
      dsimp only at hChk
      split at hChk
      · rename_i hCond
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
        rcases hCond with ⟨⟨⟨⟨⟨hV, hOff⟩, _⟩, _⟩, hD⟩, hS⟩
        rcases hV.symm with rfl
        rcases hOff.symm with rfl
        rcases hD.symm with rfl
        rcases hS.symm with rfl
        obtain ⟨t4', tTr, ht4', htTr, hRel⟩ := hInv vid v4d curOff endOff d s hGet
        have htEq : t4' = t4 := some_eq_of_eq_some ht4' hV4
        rcases htEq with rfl
        obtain ⟨tsRest, hLuRest, hContigRest⟩ := ih hChk
        refine ⟨tTr :: tsRest, ?_, .cons hRel hContigRest⟩
        simp [lookupAll, htTr, hLuRest]
      · cases hChk

private theorem checkContigHWChunks_spec {α : Type}
    {trHWChunkMap : Array (Option (ValueId × Nat × Nat × Nat × Nat × Nat))}
    {env : Env α} {vSrc c w s : Nat} {tSrc : TensorVal α}
    (hInv : ∀ vid vSrc' c' w' s' off endOff,
      vidMapGet trHWChunkMap vid = some (vSrc', c', w', s', off, endOff) →
      ∃ tSrc' tCh, env vSrc' = some tSrc' ∧ env vid = some tCh ∧ TrHWChunkRel c' w' s' off endOff tSrc' tCh)
    (hVSrc : env vSrc = some tSrc)
    {vids : List ValueId} {curOff : Nat}
    (hChk : checkContigHWChunks trHWChunkMap vSrc c w s vids curOff = true) :
    ∃ ts, lookupAll env vids = some ts ∧ ContigHWChunks c w s tSrc curOff ts := by
  induction vids generalizing curOff with
  | nil =>
    unfold checkContigHWChunks at hChk
    have hEq : curOff = s := beq_iff_eq.mp hChk
    subst hEq
    exact ⟨[], rfl, .nil⟩
  | cons vid rest ih =>
    unfold checkContigHWChunks at hChk
    cases hGet : vidMapGet trHWChunkMap vid with
    | none => rw [hGet] at hChk; cases hChk
    | some entry =>
      rcases entry with ⟨vSrc', c', w', s', off, endOff⟩
      rw [hGet] at hChk
      dsimp only at hChk
      split at hChk
      · rename_i hCond
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
        rcases hCond with ⟨⟨⟨⟨⟨⟨hV, hC⟩, hW⟩, hS⟩, hOff⟩, _⟩, _⟩
        rcases hV.symm with rfl
        rcases hC.symm with rfl
        rcases hW.symm with rfl
        rcases hS.symm with rfl
        rcases hOff.symm with rfl
        obtain ⟨tSrc', tCh, htSrc', htCh, hRel⟩ := hInv vid vSrc c w s curOff endOff hGet
        have htEq : tSrc' = tSrc := some_eq_of_eq_some htSrc' hVSrc
        rcases htEq with rfl
        obtain ⟨tsRest, hLuRest, hContigRest⟩ := ih hChk
        refine ⟨tCh :: tsRest, ?_, .cons hRel hContigRest⟩
        simp [lookupAll, htCh, hLuRest]
      · cases hChk

/-- Structural well-formedness predicate for a list of newly emitted CoreIR nodes
    appended after an already-defined prefix `avail`. -/
private def NodesValid (avail : List ValueId) (nds : List (IRNode CoreOp)) : Prop :=
  (nds.flatMap IRNode.outputIds).Nodup ∧
  (∀ v ∈ nds.flatMap IRNode.outputIds, v ∉ avail) ∧
  (∀ i (hi : i < nds.length), ∀ v ∈ nds[i].inputs.toList,
    v ∈ avail ++ (nds.take i).flatMap IRNode.outputIds) ∧
  (∀ nd ∈ nds, ∀ o ∈ nd.outputs.toList, ∀ d ∈ o.2.shape.toList, d > 0)

private theorem nodesValid_nil (avail : List ValueId) : NodesValid avail [] :=
  ⟨List.nodup_nil, (fun _ h => by cases h), (fun _ hi => absurd hi (Nat.not_lt_zero _)),
   (fun _ h => by cases h)⟩

private theorem nodesValid_single {avail : List ValueId} {nd : IRNode CoreOp}
    (hNdNodup : nd.outputIds.Nodup)
    (hDisj : ∀ v ∈ nd.outputIds, v ∉ avail)
    (hIn : ∀ v ∈ nd.inputs.toList, v ∈ avail)
    (hPos : ∀ o ∈ nd.outputs.toList, ∀ d ∈ o.2.shape.toList, d > 0) :
    NodesValid avail [nd] := by
  refine ⟨by simpa using hNdNodup, fun v hv => hDisj v (by simpa using hv), fun i hi v hv => ?_, fun nd' hnd' => ?_⟩
  · have hi0 : i = 0 := by simp at hi; exact hi
    subst hi0
    simpa using hIn v (by simpa using hv)
  · rcases List.mem_singleton.mp hnd' with rfl
    exact hPos

private theorem nodesValid_append {avail : List ValueId} {l1 l2 : List (IRNode CoreOp)}
    (h1 : NodesValid avail l1)
    (h2 : NodesValid (avail ++ l1.flatMap IRNode.outputIds) l2) :
    NodesValid avail (l1 ++ l2) := by
  obtain ⟨hnd1, hdisj1, hdef1, hpos1⟩ := h1
  obtain ⟨hnd2, hdisj2, hdef2, hpos2⟩ := h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append, List.nodup_append]
    refine ⟨hnd1, hnd2, fun a ha b hb hab => ?_⟩
    subst hab
    exact hdisj2 a hb (List.mem_append_right _ ha)
  · intro v hv
    rw [List.flatMap_append, List.mem_append] at hv
    rcases hv with hv1 | hv2
    · exact hdisj1 v hv1
    · exact fun hav => hdisj2 v hv2 (List.mem_append_left _ hav)
  · intro i hi v hv
    by_cases hlt : i < l1.length
    · rw [List.getElem_append_left hlt] at hv
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      exact hdef1 i hlt v hv
    · have hj : i - l1.length < l2.length := by rw [List.length_append] at hi; omega
      rw [List.getElem_append_right (Nat.le_of_not_lt hlt)] at hv
      have hTake : (l1 ++ l2).take i = l1 ++ l2.take (i - l1.length) := by
        rw [List.take_append, List.take_of_length_le (Nat.le_of_not_lt hlt)]
      rw [hTake, List.flatMap_append, ← List.append_assoc]
      exact hdef2 (i - l1.length) hj v hv
  · intro nd hnd
    rcases List.mem_append.mp hnd with h | h
    · exact hpos1 nd h
    · exact hpos2 nd h

private theorem emitChunkedTransposeC4DChunksCore_wf (baseName : String) (inVid c w : Nat)
    (_hc : 0 < c) (hw : 0 < w) :
    ∀ fuel off nextVid (avail : List Nat),
      (∀ u : Nat, u ∈ avail → u < nextVid) →
      inVid ∈ avail →
      let res := emitChunkedTransposeC4DChunksCore baseName inVid c w fuel off nextVid
      nextVid ≤ res.1 ∧
      (∀ v : Nat, v ∈ res.2.1 → nextVid ≤ v ∧ v < res.1 ∧ v ∈ res.2.2.flatMap IRNode.outputIds) ∧
      (∀ v : Nat, v ∈ res.2.2.flatMap IRNode.outputIds → nextVid ≤ v ∧ v < res.1) ∧
      NodesValid avail res.2.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro off nextVid avail _ _
    simp only [emitChunkedTransposeC4DChunksCore]
    exact ⟨Nat.le_refl _, (fun _ h => by cases h), (fun _ h => by cases h), nodesValid_nil avail⟩
  | succ fuel ih =>
    intro off nextVid avail hAvailLt hInMem
    unfold emitChunkedTransposeC4DChunksCore
    by_cases hge : off ≥ c
    · simp only [hge, ↓reduceIte]
      exact ⟨Nat.le_refl _, (fun _ h => by cases h), (fun _ h => by cases h), nodesValid_nil avail⟩
    · simp only [hge, ↓reduceIte]
      have hChunkPos : 0 < min 128 (c - off) := by omega
      let slNode : IRNode CoreOp := {
        name := s!"{baseName}_csl_{off}"
        op := .slice #[0, off, 0, 0] #[1, off + min 128 (c - off), 1, w] #[1, 1, 1, 1]
        inputs := #[inVid]
        outputs := #[(nextVid, { shape := #[1, min 128 (c - off), 1, w], dtype := .fp16 })]
      }
      let trNode : IRNode CoreOp := {
        name := s!"{baseName}_ctr_{off}"
        op := .transpose #[0, 3, 2, 1]
        inputs := #[nextVid]
        outputs := #[(nextVid + 1, { shape := #[1, w, 1, min 128 (c - off)], dtype := .fp16 })]
      }
      have hAvail2 : ∀ u : Nat, u ∈ avail ++ [slNode, trNode].flatMap IRNode.outputIds → u < nextVid + 2 := by
        intro u hu
        rcases List.mem_append.mp hu with hA | hB
        · exact Nat.lt_trans (hAvailLt u hA) (by omega)
        · simp [slNode, trNode, IRNode.outputIds] at hB
          rcases hB with rfl | rfl <;> omega
      have hRec := ih (off + min 128 (c - off)) (nextVid + 2)
        (avail ++ [slNode, trNode].flatMap IRNode.outputIds)
        hAvail2 (List.mem_append_left _ hInMem)
      cases hRecEq : emitChunkedTransposeC4DChunksCore baseName inVid c w fuel (off + min 128 (c - off)) (nextVid + 2) with
      | mk nv' rest =>
      cases rest with | mk vidsRest ndsRest =>
      rw [hRecEq] at hRec
      dsimp only at hRec
      rcases hRec with ⟨hLe, hVids, hOutRange, hValidRest⟩
      have hSlValid : NodesValid avail [slNode] := by
        refine nodesValid_single (by simp [slNode, IRNode.outputIds]) (fun v hv hav => ?_) (fun v hv => ?_) (fun o ho d hd => ?_)
        · simp [slNode, IRNode.outputIds] at hv; subst hv; exact absurd (hAvailLt _ hav) (Nat.lt_irrefl _)
        · simp [slNode] at hv; subst hv; exact hInMem
        · simp [slNode] at ho; subst ho
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl <;> omega
      have hTrValid : NodesValid (avail ++ [slNode].flatMap IRNode.outputIds) [trNode] := by
        refine nodesValid_single (by simp [trNode, IRNode.outputIds]) (fun v hv hav => ?_) (fun v hv => ?_) (fun o ho d hd => ?_)
        · simp [trNode, IRNode.outputIds] at hv; subst hv
          rcases List.mem_append.mp hav with hA | hS
          · have : nextVid + 1 < nextVid := hAvailLt (nextVid + 1) hA; omega
          · simp [slNode, IRNode.outputIds] at hS
        · simp [trNode] at hv; subst hv
          exact List.mem_append_right _ (by simp [slNode, IRNode.outputIds])
        · simp [trNode] at ho; subst ho
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl <;> omega
      have hPairValid : NodesValid avail [slNode, trNode] := nodesValid_append hSlValid hTrValid
      have hAllValid : NodesValid avail (slNode :: trNode :: ndsRest) := nodesValid_append hPairValid hValidRest
      dsimp only
      refine ⟨by omega, fun v hv => ?_, fun v hv => ?_, hAllValid⟩
      · rcases List.mem_cons.mp hv with rfl | hvRest
        · refine ⟨by omega, by omega, ?_⟩
          simp [IRNode.outputIds]
        · obtain ⟨h1, h2, h3⟩ := hVids v hvRest
          exact ⟨by omega, h2, by simp [h3]⟩
      · rw [List.flatMap_cons, List.flatMap_cons, List.mem_append] at hv
        rcases hv with hSl | hv2
        · simp [IRNode.outputIds] at hSl; subst hSl; exact ⟨by omega, by omega⟩
        · rw [List.mem_append] at hv2
          rcases hv2 with hTr | hvRest
          · simp [IRNode.outputIds] at hTr; subst hTr; exact ⟨by omega, by omega⟩
          · obtain ⟨h1, h2⟩ := hOutRange v hvRest
            exact ⟨by omega, h2⟩

private theorem emitChunkedTransposeC4DChunksCore_eval {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) (baseName : String) (inVid c w : Nat)
    (hc : 0 < c) (hw : 0 < w) {tIn : TensorVal CoreQuantScalar} (htSh : tIn.shape = [1, c, 1, w]) :
    ∀ fuel off nextVid (env : Env CoreQuantScalar),
      off ≤ c → c - off ≤ fuel → inVid < nextVid → env inVid = some tIn →
      let res := emitChunkedTransposeC4DChunksCore baseName inVid c w fuel off nextVid
      ∃ env' ts,
        evalNodes sem env res.2.2 = some env' ∧
        (∀ v : Nat, v < nextVid ∨ res.1 ≤ v → env' v = env v) ∧
        lookupAll env' res.2.1 = some ts ∧
        ContigTrChunks c w tIn off ts := by
  intro fuel
  induction fuel with
  | zero =>
    intro off nextVid env hoff hfuel _ _
    have hEq : off = c := by omega
    subst hEq
    exact ⟨env, [], rfl, fun _ _ => rfl, rfl, .nil⟩
  | succ fuel ih =>
    intro off nextVid env hoff hfuel hInLt hEnvIn
    unfold emitChunkedTransposeC4DChunksCore
    by_cases hge : off ≥ c
    · simp only [hge, ↓reduceIte]
      have hEq : off = c := by omega
      subst hEq
      exact ⟨env, [], rfl, fun _ _ => rfl, rfl, .nil⟩
    · simp only [hge, ↓reduceIte]
      have hoffLt : off < off + min 128 (c - off) := by omega
      have hendLe : off + min 128 (c - off) ≤ c := by omega
      obtain ⟨tSl, hSl, hSlRel⟩ := evalSlice_c1_rel hw hc hoffLt hendLe tIn htSh
      have hSlSh : tSl.shape = [1, min 128 (c - off), 1, w] := by
        simpa [Nat.add_sub_cancel_left] using hSlRel.2.2.2.2.2.1
      have hChunkPos : 0 < min 128 (c - off) := by omega
      obtain ⟨tTr, hTr, hTrRel⟩ := evalTranspose_0321_rel hChunkPos hw tSl hSlSh
      have hTrSh : tTr.shape = [1, w, 1, min 128 (c - off)] := hTrRel.2.2.2.1
      have hChunkRel : TrChunkRel off (off + min 128 (c - off)) c w tIn tTr :=
        trChunkRel_of_slice_tr hSlRel hTr
      let env1 := bindOutputs env [(nextVid, { shape := #[1, min 128 (c - off), 1, w], dtype := .fp16 })] [tSl]
      let env2 := bindOutputs env1 [(nextVid + 1, { shape := #[1, w, 1, min 128 (c - off)], dtype := .fp16 })] [tTr]
      have hEvSl : evalNode sem env {
          name := s!"{baseName}_csl_{off}"
          op := .slice #[0, off, 0, 0] #[1, off + min 128 (c - off), 1, w] #[1, 1, 1, 1]
          inputs := #[inVid]
          outputs := #[(nextVid, { shape := #[1, min 128 (c - off), 1, w], dtype := .fp16 })]
        } = some env1 := by
        refine evalNode_single (inVals := [tIn]) rfl (by simp [lookupAll, hEnvIn]) ?_ (by simpa using hSlSh)
        rw [hsem.viewLaw.slice_law _ _ _ _ _ _ rfl, hSl]; rfl
      have hEnv1Sl : env1 nextVid = some tSl := bindOutputs_single_self ..
      have hEvTr : evalNode sem env1 {
          name := s!"{baseName}_ctr_{off}"
          op := .transpose #[0, 3, 2, 1]
          inputs := #[nextVid]
          outputs := #[(nextVid + 1, { shape := #[1, w, 1, min 128 (c - off)], dtype := .fp16 })]
        } = some env2 := by
        refine evalNode_single (inVals := [tSl]) rfl (by simp [lookupAll, hEnv1Sl]) ?_ (by simpa using hTrSh)
        rw [hsem.viewLaw.transpose_law _ _ _ _ rfl, hTr]; rfl
      have hEnv2In : env2 inVid = some tIn := by
        dsimp only [env2, env1]
        rw [bindOutputs_single_ne _ (nextVid + 1) _ _ (by omega),
            bindOutputs_single_ne _ nextVid _ _ (by omega), hEnvIn]
      have hEnv2Tr : env2 (nextVid + 1) = some tTr := bindOutputs_single_self ..
      have hRec := ih (off + min 128 (c - off)) (nextVid + 2) env2 hendLe (by omega) (by omega) hEnv2In
      have hWfRec := emitChunkedTransposeC4DChunksCore_wf baseName inVid c w hc hw fuel
        (off + min 128 (c - off)) (nextVid + 2) [inVid]
        (fun u hu => by simp at hu; subst hu; omega) (List.mem_singleton.mpr rfl)
      cases hRecEq : emitChunkedTransposeC4DChunksCore baseName inVid c w fuel (off + min 128 (c - off)) (nextVid + 2) with
      | mk nv' rest =>
      cases rest with | mk vidsRest ndsRest =>
      rw [hRecEq] at hRec hWfRec
      dsimp only at hRec hWfRec
      obtain ⟨env', tsRest, hEvRest, hPresRest, hLuRest, hContigRest⟩ := hRec
      have hLeNv : nextVid + 2 ≤ nv' := hWfRec.1
      dsimp only
      refine ⟨env', tTr :: tsRest, ?_, ?_, ?_, .cons hChunkRel hContigRest⟩
      · simp only [evalNodes, hEvSl, hEvTr]; exact hEvRest
      · intro v hv
        rw [hPresRest v (by omega)]
        dsimp only [env2, env1]
        rw [bindOutputs_single_ne _ (nextVid + 1) _ _ (by omega),
            bindOutputs_single_ne _ nextVid _ _ (by omega)]
      · have hTrPres : env' (nextVid + 1) = some tTr := by
          rw [hPresRest (nextVid + 1) (Or.inl (by omega)), hEnv2Tr]
        simp [lookupAll, hTrPres, hLuRest]

private theorem emitChunkedTransposeC4DCore_wf (baseName : String) (inVid c w nextVid : Nat)
    (avail : List Nat) (hc : 0 < c) (hw : 0 < w)
    (hAvailLt : ∀ u : Nat, u ∈ avail → u < nextVid) (hInMem : inVid ∈ avail) :
    let res := emitChunkedTransposeC4DCore baseName inVid c w nextVid
    nextVid ≤ res.1 ∧
    nextVid ≤ res.2.1 ∧ res.2.1 < res.1 ∧
    res.2.1 ∈ res.2.2.flatMap IRNode.outputIds ∧
    (∀ v : Nat, v ∈ res.2.2.flatMap IRNode.outputIds → nextVid ≤ v ∧ v < res.1) ∧
    NodesValid avail res.2.2 := by
  unfold emitChunkedTransposeC4DCore
  by_cases hle : c ≤ 128
  · simp only [hle, ↓reduceIte]
    have hV : NodesValid avail [{
        name := baseName
        op := .transpose #[0, 3, 2, 1]
        inputs := #[inVid]
        outputs := #[(nextVid, { shape := #[1, w, 1, c], dtype := .fp16 })]
      }] := by
      refine nodesValid_single (by simp [IRNode.outputIds]) (fun v hv hav => ?_) (fun v hv => ?_) (fun o ho d hd => ?_)
      · simp [IRNode.outputIds] at hv; subst hv; exact absurd (hAvailLt _ hav) (Nat.lt_irrefl _)
      · simp at hv; subst hv; exact hInMem
      · simp at ho; subst ho
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> omega
    refine ⟨Nat.le_succ nextVid, Nat.le_refl nextVid, Nat.lt_succ_self nextVid, by simp [IRNode.outputIds], fun v hv => ?_, hV⟩
    simp [IRNode.outputIds] at hv
    subst hv; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  · simp only [hle, ↓reduceIte]
    have hCh := emitChunkedTransposeC4DChunksCore_wf baseName inVid c w hc hw c 0 nextVid avail hAvailLt hInMem
    cases hResEq : emitChunkedTransposeC4DChunksCore baseName inVid c w c 0 nextVid with
    | mk nv1 rest =>
    cases rest with | mk chunkVids chunkNds =>
    rw [hResEq] at hCh
    dsimp only at hCh ⊢
    rcases hCh with ⟨hLe1, hVids, hOutRange, hValidCh⟩
    have hCatValid : NodesValid (avail ++ chunkNds.flatMap IRNode.outputIds) [{
        name := baseName
        op := .concat 3
        inputs := chunkVids.toArray
        outputs := #[(nv1, { shape := #[1, w, 1, c], dtype := .fp16 })]
      }] := by
      refine nodesValid_single (by simp [IRNode.outputIds]) (fun v hv hav => ?_) (fun v hv => ?_) (fun o ho d hd => ?_)
      · simp [IRNode.outputIds] at hv; subst hv
        rcases List.mem_append.mp hav with hA | hB
        · have := hAvailLt _ hA; omega
        · have := (hOutRange _ hB).2; omega
      · exact List.mem_append_right _ (hVids v hv).2.2
      · simp at ho; subst ho
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> omega
    refine ⟨by omega, hLe1, Nat.lt_succ_self nv1, ?_, fun v hv => ?_, nodesValid_append hValidCh hCatValid⟩
    · simp [List.flatMap_append, IRNode.outputIds]
    · rw [List.flatMap_append, List.mem_append] at hv
      rcases hv with h1 | h2
      · have := hOutRange v h1; exact ⟨by omega, by omega⟩
      · simp [IRNode.outputIds] at h2
        subst h2; exact ⟨by omega, by omega⟩

private theorem emitChunkedTransposeC4DCore_eval {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) (baseName : String) (inVid c w nextVid : Nat)
    (env : Env CoreQuantScalar) {tIn : TensorVal CoreQuantScalar}
    (hc : 0 < c) (hw : 0 < w) (htSh : tIn.shape = [1, c, 1, w])
    (hInLt : inVid < nextVid) (hEnvIn : env inVid = some tIn) :
    let res := emitChunkedTransposeC4DCore baseName inVid c w nextVid
    ∃ env' tOut,
      evalNodes sem env res.2.2 = some env' ∧
      (∀ v : Nat, v < nextVid ∨ res.1 ≤ v → env' v = env v) ∧
      env' res.2.1 = some tOut ∧
      Tr0321Rel w c tIn tOut := by
  unfold emitChunkedTransposeC4DCore
  by_cases hle : c ≤ 128
  · simp only [hle, ↓reduceIte]
    obtain ⟨tOut, hTr, hRel⟩ := evalTranspose_0321_rel hc hw tIn htSh
    let env' := bindOutputs env [(nextVid, { shape := #[1, w, 1, c], dtype := .fp16 })] [tOut]
    have hEv : evalNode sem env {
        name := baseName
        op := .transpose #[0, 3, 2, 1]
        inputs := #[inVid]
        outputs := #[(nextVid, { shape := #[1, w, 1, c], dtype := .fp16 })]
      } = some env' := by
      refine evalNode_single (inVals := [tIn]) rfl (by simp [lookupAll, hEnvIn]) ?_ (by simpa using hRel.2.2.2.1)
      rw [hsem.viewLaw.transpose_law _ _ _ _ rfl, hTr]; rfl
    refine ⟨env', tOut, by simp [evalNodes, hEv], fun v hv => ?_, bindOutputs_single_self .., hRel⟩
    dsimp only [env']
    exact bindOutputs_single_ne _ nextVid _ _ (by omega)
  · simp only [hle, ↓reduceIte]
    have hCh := emitChunkedTransposeC4DChunksCore_eval hsem baseName inVid c w hc hw htSh c 0 nextVid env
      (Nat.zero_le c) (by omega) hInLt hEnvIn
    have hWfCh := emitChunkedTransposeC4DChunksCore_wf baseName inVid c w hc hw c 0 nextVid [inVid]
      (fun u hu => by simp at hu; subst hu; omega) (List.mem_singleton.mpr rfl)
    cases hResEq : emitChunkedTransposeC4DChunksCore baseName inVid c w c 0 nextVid with
    | mk nv1 rest =>
    cases rest with | mk chunkVids chunkNds =>
    rw [hResEq] at hCh hWfCh
    dsimp only at hCh hWfCh ⊢
    obtain ⟨env1, ts, hEvCh, hPresCh, hLuCh, hContig⟩ := hCh
    have hLe1 : nextVid ≤ nv1 := hWfCh.1
    cases hts : ts with
    | nil =>
      rw [hts] at hContig
      cases hContig; omega
    | cons t0 rest =>
      rw [hts] at hContig hLuCh
      obtain ⟨tCat, hCat, hRel⟩ := evalConcat_w3_contigTrChunks hw hc htSh hContig
      let env' := bindOutputs env1 [(nv1, { shape := #[1, w, 1, c], dtype := .fp16 })] [tCat]
      have hEvCat : evalNode sem env1 {
          name := baseName
          op := .concat 3
          inputs := chunkVids.toArray
          outputs := #[(nv1, { shape := #[1, w, 1, c], dtype := .fp16 })]
        } = some env' := by
        refine evalNode_single (inVals := t0 :: rest) rfl (by simpa using hLuCh) ?_ (by simpa using hRel.2.2.2.1)
        rw [hsem.viewLaw.concat_law _ _ _ _ rfl, hCat]; rfl
      refine ⟨env', tCat, ?_, fun v hv => ?_, bindOutputs_single_self .., hRel⟩
      · rw [evalNodes_append, hEvCh]; simp [evalNodes, hEvCat]
      · dsimp only [env']
        rw [bindOutputs_single_ne _ nv1 _ _ (by omega)]
        exact hPresCh v (by omega)

private theorem emit3DToCF_wf (baseName : String) (inVid s d nextVid : Nat)
    (avail : List Nat) (hs : 0 < s) (hd : 0 < d)
    (hAvailLt : ∀ u : Nat, u ∈ avail → u < nextVid) (hInMem : inVid ∈ avail) :
    let res := emit3DToCF baseName inVid s d nextVid
    nextVid ≤ res.1 ∧
    nextVid ≤ res.2.1 ∧ res.2.1 < res.1 ∧
    res.2.1 ∈ res.2.2.flatMap IRNode.outputIds ∧
    (∀ v : Nat, v ∈ res.2.2.flatMap IRNode.outputIds → nextVid ≤ v ∧ v < res.1) ∧
    NodesValid avail res.2.2 := by
  unfold emit3DToCF
  let rNode : IRNode CoreOp := {
    name := s!"{baseName}_in4d"
    op := .reshape #[1, s, 1, d]
    inputs := #[inVid]
    outputs := #[(nextVid, { shape := #[1, s, 1, d], dtype := .fp16 })]
  }
  have hRValid : NodesValid avail [rNode] := by
    refine nodesValid_single (by simp [rNode, IRNode.outputIds]) (fun v hv hav => ?_) (fun v hv => ?_) (fun o ho d' hd' => ?_)
    · simp [rNode, IRNode.outputIds] at hv; subst hv; exact absurd (hAvailLt _ hav) (Nat.lt_irrefl _)
    · simp [rNode] at hv; subst hv; exact hInMem
    · simp [rNode] at ho; subst ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
      rcases hd' with rfl | rfl | rfl | rfl <;> omega
  have hAvail1 : ∀ u : Nat, u ∈ avail ++ [rNode].flatMap IRNode.outputIds → u < nextVid + 1 := by
    intro u hu
    rcases List.mem_append.mp hu with hA | hR
    · exact Nat.lt_trans (hAvailLt u hA) (by omega)
    · simp [rNode, IRNode.outputIds] at hR; subst hR; omega
  have hTr := emitChunkedTransposeC4DCore_wf s!"{baseName}_intr" nextVid s d (nextVid + 1)
    (avail ++ [rNode].flatMap IRNode.outputIds) hs hd hAvail1
    (List.mem_append_right _ (by simp [rNode, IRNode.outputIds]))
  dsimp only
  cases hTrEq : emitChunkedTransposeC4DCore s!"{baseName}_intr" nextVid s d (nextVid + 1) with
  | mk nv1 rest =>
  cases rest with | mk vCF trNds =>
  rw [hTrEq] at hTr
  dsimp only at hTr ⊢
  rcases hTr with ⟨hLe1, hCfLo, hCfHi, hCfMem, hOutRange, hTrValid⟩
  refine ⟨by omega, by omega, hCfHi, ?_, fun v hv => ?_, nodesValid_append hRValid hTrValid⟩
  · rw [List.flatMap_cons, List.mem_append]; exact Or.inr hCfMem
  · rw [List.flatMap_cons, List.mem_append] at hv
    rcases hv with hR | hvRest
    · simp [IRNode.outputIds] at hR; subst hR; exact ⟨by omega, by omega⟩
    · have := hOutRange v hvRest; exact ⟨by omega, by omega⟩

private theorem emit3DToCF_eval {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) (baseName : String) (inVid s d nextVid : Nat)
    (env : Env CoreQuantScalar) {tIn : TensorVal CoreQuantScalar}
    (hs : 0 < s) (hd : 0 < d) (htSh : tIn.shape = [1, s, d])
    (hInLt : inVid < nextVid) (hEnvIn : env inVid = some tIn) :
    let res := emit3DToCF baseName inVid s d nextVid
    ∃ env' tCF,
      evalNodes sem env res.2.2 = some env' ∧
      (∀ v : Nat, v < nextVid ∨ res.1 ≤ v → env' v = env v) ∧
      env' res.2.1 = some tCF ∧
      SDCFRel s d tIn tCF := by
  unfold emit3DToCF
  have hProd : shapeProd (#[1, s, 1, d] : Array Nat).toList = shapeProd tIn.shape := by
    rw [htSh]; simp [shapeProd]
  have hPos : (#[1, s, 1, d] : Array Nat).all (· > 0) = true := by
    rw [← Array.all_toList]; simp [hs, hd]
  let t4d : TensorVal CoreQuantScalar :=
    { shape := [1, s, 1, d], data := fun i => tIn.data ⟨i.val, hProd ▸ i.isLt⟩ }
  have hRsh : evalReshape #[1, s, 1, d] tIn = some t4d := by
    unfold evalReshape
    rw [dite_eq_left hProd, ite_eq_left hPos]
  let env1 := bindOutputs env [(nextVid, { shape := #[1, s, 1, d], dtype := .fp16 })] [t4d]
  have hEvR : evalNode sem env {
      name := s!"{baseName}_in4d"
      op := .reshape #[1, s, 1, d]
      inputs := #[inVid]
      outputs := #[(nextVid, { shape := #[1, s, 1, d], dtype := .fp16 })]
    } = some env1 := by
    refine evalNode_single (inVals := [tIn]) rfl (by simp [lookupAll, hEnvIn]) ?_ rfl
    rw [hsem.viewLaw.reshape_law _ _ _ _ rfl, hRsh]; rfl
  have hTr := emitChunkedTransposeC4DCore_eval hsem s!"{baseName}_intr" nextVid s d (nextVid + 1)
    env1 hs hd rfl (by omega) (bindOutputs_single_self ..)
  have hWfTr := emitChunkedTransposeC4DCore_wf s!"{baseName}_intr" nextVid s d (nextVid + 1) [nextVid]
    hs hd (fun u hu => by simp at hu; subst hu; omega) (List.mem_singleton.mpr rfl)
  dsimp only
  cases hTrEq : emitChunkedTransposeC4DCore s!"{baseName}_intr" nextVid s d (nextVid + 1) with
  | mk nv1 rest =>
  cases rest with | mk vCF trNds =>
  rw [hTrEq] at hTr hWfTr
  dsimp only at hTr hWfTr ⊢
  obtain ⟨env', tCF, hEvTr, hPresTr, hEnvCf, hTrRel⟩ := hTr
  have hLe1 : nextVid + 1 ≤ nv1 := hWfTr.1
  refine ⟨env', tCF, by simp only [evalNodes, hEvR]; exact hEvTr, fun v hv => ?_, hEnvCf, ?_⟩
  · rw [hPresTr v (by omega)]
    dsimp only [env1]
    exact bindOutputs_single_ne _ nextVid _ _ (by omega)
  · obtain ⟨_, _, _, hCFSh, hTrData⟩ := hTrRel
    refine ⟨hs, hd, htSh, hCFSh, fun si di hsi hdi h1 h2 => ?_⟩
    have h4Idx : si * d + di < shapeProd t4d.shape := by
      rw [show t4d.shape = [1, s, 1, d] from rfl, shapeProd_1_a_1_b]; exact mul_add_lt_mul hsi hdi
    have hEq := hTrData di si hdi hsi h1 h4Idx
    simpa [t4d] using hEq

private theorem emitCFTo3D_wf (baseName : String) (inCFVid f s outVid nextVid : Nat)
    (avail : List Nat) (hf : 0 < f) (hs : 0 < s)
    (hAvailLt : ∀ u : Nat, u ∈ avail → u < nextVid) (hInMem : inCFVid ∈ avail)
    (hOutNotAvail : outVid ∉ avail) (hOutLt : outVid < nextVid) :
    let res := emitCFTo3D baseName inCFVid f s outVid nextVid
    nextVid ≤ res.1 ∧
    outVid ∈ res.2.flatMap IRNode.outputIds ∧
    (∀ v : Nat, v ∈ res.2.flatMap IRNode.outputIds → v = outVid ∨ (nextVid ≤ v ∧ v < res.1)) ∧
    NodesValid avail res.2 := by
  unfold emitCFTo3D
  have hTr := emitChunkedTransposeC4DCore_wf s!"{baseName}_outtr" inCFVid f s nextVid avail hf hs hAvailLt hInMem
  dsimp only
  cases hTrEq : emitChunkedTransposeC4DCore s!"{baseName}_outtr" inCFVid f s nextVid with
  | mk nv1 rest =>
  cases rest with | mk vTr trNds =>
  rw [hTrEq] at hTr
  dsimp only at hTr ⊢
  rcases hTr with ⟨hLe1, hVTrLo, hVTrHi, hVTrMem, hOutRange, hTrValid⟩
  have hRValid : NodesValid (avail ++ trNds.flatMap IRNode.outputIds) [{
      name := baseName
      op := .reshape #[1, s, f]
      inputs := #[vTr]
      outputs := #[(outVid, { shape := #[1, s, f], dtype := .fp16 })]
    }] := by
    refine nodesValid_single (by simp [IRNode.outputIds]) (fun v hv hav => ?_) (fun v hv => ?_) (fun o ho d hd => ?_)
    · simp [IRNode.outputIds] at hv; subst hv
      rcases List.mem_append.mp hav with hA | hB
      · exact hOutNotAvail hA
      · have := (hOutRange _ hB).1; omega
    · simp at hv; subst hv
      exact List.mem_append_right _ hVTrMem
    · simp at ho; subst ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> omega
  refine ⟨hLe1, ?_, fun v hv => ?_, nodesValid_append hTrValid hRValid⟩
  · simp [List.flatMap_append, IRNode.outputIds]
  · rw [List.flatMap_append, List.mem_append] at hv
    rcases hv with h1 | h2
    · exact Or.inr (hOutRange v h1)
    · simp [IRNode.outputIds] at h2
      exact Or.inl h2

private theorem emitCFTo3D_eval {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) (baseName : String) (inCFVid f s outVid nextVid : Nat)
    (env : Env CoreQuantScalar) {tCF : TensorVal CoreQuantScalar}
    (hf : 0 < f) (hs : 0 < s) (htSh : tCF.shape = [1, f, 1, s])
    (hInLt : inCFVid < nextVid) (hEnvIn : env inCFVid = some tCF) :
    let res := emitCFTo3D baseName inCFVid f s outVid nextVid
    ∃ env' tOut,
      evalNodes sem env res.2 = some env' ∧
      (∀ v : Nat, (v < nextVid ∨ res.1 ≤ v) → v ≠ outVid → env' v = env v) ∧
      env' outVid = some tOut ∧
      SDCFRel s f tOut tCF := by
  unfold emitCFTo3D
  have hTr := emitChunkedTransposeC4DCore_eval hsem s!"{baseName}_outtr" inCFVid f s nextVid env hf hs htSh hInLt hEnvIn
  dsimp only
  cases hTrEq : emitChunkedTransposeC4DCore s!"{baseName}_outtr" inCFVid f s nextVid with
  | mk nv1 rest =>
  cases rest with | mk vTr trNds =>
  rw [hTrEq] at hTr
  dsimp only at hTr ⊢
  obtain ⟨env1, t4t, hEvTr, hPresTr, hEnvTr, hTrRel⟩ := hTr
  have hProd : shapeProd (#[1, s, f] : Array Nat).toList = shapeProd t4t.shape := by
    rw [hTrRel.2.2.2.1]; simp [shapeProd]
  have hPos : (#[1, s, f] : Array Nat).all (· > 0) = true := by
    rw [← Array.all_toList]; simp [hs, hf]
  let tOut : TensorVal CoreQuantScalar :=
    { shape := [1, s, f], data := fun i => t4t.data ⟨i.val, hProd ▸ i.isLt⟩ }
  have hRsh : evalReshape #[1, s, f] t4t = some tOut := by
    unfold evalReshape
    rw [dite_eq_left hProd, ite_eq_left hPos]
  let env' := bindOutputs env1 [(outVid, { shape := #[1, s, f], dtype := .fp16 })] [tOut]
  have hEvR : evalNode sem env1 {
      name := baseName
      op := .reshape #[1, s, f]
      inputs := #[vTr]
      outputs := #[(outVid, { shape := #[1, s, f], dtype := .fp16 })]
    } = some env' := by
    refine evalNode_single (inVals := [t4t]) rfl (by simp [lookupAll, hEnvTr]) ?_ rfl
    rw [hsem.viewLaw.reshape_law _ _ _ _ rfl, hRsh]; rfl
  refine ⟨env', tOut, ?_, fun v hv hne => ?_, bindOutputs_single_self .., evalReshape_sd_of_tr0321 hTrRel hRsh⟩
  · rw [evalNodes_append, hEvTr]; simp [evalNodes, hEvR]
  · dsimp only [env']
    rw [bindOutputs_single_ne _ _ _ _ hne]
    exact hPresTr v hv

-- ============================================================================
-- 6. Well-Formedness Preservation (`wellFormed_layoutLiftCore`)
-- ============================================================================

private theorem classifyBinaryConstCF_pos {s d : Nat} {cInfo : StaticFp16Info}
    {kind : BinaryConstCFKind} {cSh : Array Nat} {cBytes : ByteArray}
    (hCls : classifyBinaryConstCF s d cInfo = some (kind, cSh, cBytes)) :
    0 < s ∧ 0 < d ∧ ∀ dim ∈ cSh.toList, dim > 0 := by
  obtain ⟨hs, hd, hCases⟩ := classifyBinaryConstCF_cases hCls
  refine ⟨hs, hd, ?_⟩
  rcases hCases with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;>
    (intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> omega)

private structure LiftWFInv (inIds : List Nat) (maxId : Nat) (origAvail : List Nat)
    (st : LayoutLiftState) : Prop where
  nextGe : maxId ≤ st.nextVid
  valid : NodesValid inIds st.revNodes.reverse
  allLt : ∀ v : Nat, v ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds → v < st.nextVid
  ltMaxInOrig : ∀ v : Nat, v ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds → v < maxId → v ∈ origAvail
  origInAll : ∀ v : Nat, v ∈ origAvail → v ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds
  cfMem : ∀ k vCF s d, vidMapGet st.cfTwin k = some (vCF, s, d) →
    vCF ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds
  tr0321Mem : ∀ k v4 s d, vidMapGet st.tr0321Map k = some (v4, s, d) →
    v4 ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds
  sliceMem : ∀ k v4 off endOff d s, vidMapGet st.sliceC1Map k = some (v4, off, endOff, d, s) →
    v4 ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds
  trChunkMem : ∀ k v4 off endOff d s, vidMapGet st.trChunkMap k = some (v4, off, endOff, d, s) →
    v4 ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds
  qkvViewMem : ∀ k vCF s f off a b, vidMapGet st.qkvViewMap k = some (vCF, s, f, off, a, b) →
    vCF ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds
  tr0132Mem : ∀ k vSrc c w s, vidMapGet st.tr0132Map k = some (vSrc, c, w, s) →
    vSrc ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds
  sliceH2Mem : ∀ k vSrc c w s off endOff, vidMapGet st.sliceH2Map k = some (vSrc, c, w, s, off, endOff) →
    vSrc ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds
  trHWChunkMem : ∀ k vSrc c w s off endOff, vidMapGet st.trHWChunkMap k = some (vSrc, c, w, s, off, endOff) →
    vSrc ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds

private theorem liftWFInv_extend {inIds : List Nat} {maxId : Nat} {origAvail origOut : List Nat}
    {st st' : LayoutLiftState} {newNds : List (IRNode CoreOp)}
    (hInv : LiftWFInv inIds maxId origAvail st)
    (hRev : st'.revNodes.reverse = st.revNodes.reverse ++ newNds)
    (hNextLe : st.nextVid ≤ st'.nextVid)
    (hNewValid : NodesValid (inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds) newNds)
    (hOrigCov : ∀ v : Nat, v ∈ origOut → v ∈ newNds.flatMap IRNode.outputIds)
    (hNewRange : ∀ v : Nat, v ∈ newNds.flatMap IRNode.outputIds → v ∈ origOut ∨ (st.nextVid ≤ v ∧ v < st'.nextVid))
    (hOrigLt : ∀ v : Nat, v ∈ origOut → v < maxId)
    (hCf : ∀ k vCF s d, vidMapGet st'.cfTwin k = some (vCF, s, d) →
      vCF ∈ inIds ++ st'.revNodes.reverse.flatMap IRNode.outputIds)
    (hTr : ∀ k v4 s d, vidMapGet st'.tr0321Map k = some (v4, s, d) →
      v4 ∈ inIds ++ st'.revNodes.reverse.flatMap IRNode.outputIds)
    (hSl : ∀ k v4 off endOff d s, vidMapGet st'.sliceC1Map k = some (v4, off, endOff, d, s) →
      v4 ∈ inIds ++ st'.revNodes.reverse.flatMap IRNode.outputIds)
    (hTc : ∀ k v4 off endOff d s, vidMapGet st'.trChunkMap k = some (v4, off, endOff, d, s) →
      v4 ∈ inIds ++ st'.revNodes.reverse.flatMap IRNode.outputIds)
    (hQv : ∀ k vCF s f off a b, vidMapGet st'.qkvViewMap k = some (vCF, s, f, off, a, b) →
      vCF ∈ inIds ++ st'.revNodes.reverse.flatMap IRNode.outputIds)
    (hTr0132 : ∀ k vSrc c w s, vidMapGet st'.tr0132Map k = some (vSrc, c, w, s) →
      vSrc ∈ inIds ++ st'.revNodes.reverse.flatMap IRNode.outputIds)
    (hSlH2 : ∀ k vSrc c w s off endOff, vidMapGet st'.sliceH2Map k = some (vSrc, c, w, s, off, endOff) →
      vSrc ∈ inIds ++ st'.revNodes.reverse.flatMap IRNode.outputIds)
    (hTrHW : ∀ k vSrc c w s off endOff, vidMapGet st'.trHWChunkMap k = some (vSrc, c, w, s, off, endOff) →
      vSrc ∈ inIds ++ st'.revNodes.reverse.flatMap IRNode.outputIds) :
    LiftWFInv inIds maxId (origAvail ++ origOut) st' := by
  have hAllEq : inIds ++ st'.revNodes.reverse.flatMap IRNode.outputIds =
      (inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds) ++ newNds.flatMap IRNode.outputIds := by
    rw [hRev, List.flatMap_append, List.append_assoc]
  refine {
    nextGe := Nat.le_trans hInv.nextGe hNextLe
    valid := hRev ▸ nodesValid_append hInv.valid hNewValid
    allLt := fun v hv => by
      rw [hAllEq, List.mem_append] at hv
      rcases hv with hOld | hNew
      · exact Nat.lt_of_lt_of_le (hInv.allLt v hOld) hNextLe
      · rcases hNewRange v hNew with hO | hF
        · exact Nat.lt_of_lt_of_le (hOrigLt v hO) (Nat.le_trans hInv.nextGe hNextLe)
        · exact hF.2
    ltMaxInOrig := fun v hv hlt => by
      rw [hAllEq, List.mem_append] at hv
      rcases hv with hOld | hNew
      · exact List.mem_append_left _ (hInv.ltMaxInOrig v hOld hlt)
      · rcases hNewRange v hNew with hO | hF
        · exact List.mem_append_right _ hO
        · have := hInv.nextGe; omega
    origInAll := fun v hv => by
      rw [hAllEq, List.mem_append]
      rcases List.mem_append.mp hv with hO | hN
      · exact Or.inl (hInv.origInAll v hO)
      · exact Or.inr (hOrigCov v hN)
    cfMem := hCf
    tr0321Mem := hTr
    sliceMem := hSl
    trChunkMem := hTc
    qkvViewMem := hQv
    tr0132Mem := hTr0132
    sliceH2Mem := hSlH2
    trHWChunkMem := hTrHW
  }

private theorem vidMapSet_mem_range {α : Type} {m : Array (Option α)} {k v : ValueId} {x y : α}
    (h : vidMapGet (vidMapSet m k x) v = some y) :
    y = x ∨ vidMapGet m v = some y := by
  by_cases heq : v = k
  · subst heq
    by_cases hlt : v < m.size
    · rw [vidMapGet_set_eq m v x hlt] at h
      exact Or.inl (Option.some.inj h).symm
    · unfold vidMapGet vidMapSet at h
      simp [hlt] at h
  · rw [vidMapGet_set_ne m k v x heq] at h
    exact Or.inr h

private theorem liftWFInv_keep_node {inIds : List Nat} {maxId : Nat} {origAvail : List Nat}
    {st : LayoutLiftState} {nd : IRNode CoreOp}
    (hInv : LiftWFInv inIds maxId origAvail st)
    (hNdNodup : nd.outputIds.Nodup)
    (hNdDisj : ∀ v : Nat, v ∈ nd.outputIds → v ∉ origAvail)
    (hNdLt : ∀ v : Nat, v ∈ nd.outputIds → v < maxId)
    (hNdIn : ∀ v : Nat, v ∈ nd.inputs.toList → v ∈ origAvail)
    (hNdPos : ∀ o ∈ nd.outputs.toList, ∀ d ∈ o.2.shape.toList, d > 0) :
    let stBase : LayoutLiftState := {
      st with
      tyMap := recordNodeTypes st.tyMap nd.outputs.toList
      staticMap := updateStaticMap st.staticMap nd
      revNodes := nd :: st.revNodes
    }
    LiftWFInv inIds maxId (origAvail ++ nd.outputIds) stBase := by
  dsimp only
  have hRev : (nd :: st.revNodes).reverse = st.revNodes.reverse ++ [nd] := by simp
  have hDisjAll : ∀ v : Nat, v ∈ nd.outputIds → v ∉ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds :=
    fun v hv hmem => hNdDisj v hv (hInv.ltMaxInOrig v hmem (hNdLt v hv))
  have hNewV : NodesValid (inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds) [nd] :=
    nodesValid_single hNdNodup hDisjAll (fun v hv => hInv.origInAll v (hNdIn v hv)) hNdPos
  have hSub : ∀ v : Nat, v ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds →
      v ∈ inIds ++ (nd :: st.revNodes).reverse.flatMap IRNode.outputIds := by
    intro v hv
    rw [hRev, List.flatMap_append, ← List.append_assoc]
    exact List.mem_append_left _ hv
  exact liftWFInv_extend hInv hRev (Nat.le_refl _) hNewV
    (fun v hv => by simpa using hv)
    (fun v hv => Or.inl (by simpa using hv))
    hNdLt
    (fun k vCF s d h => hSub _ (hInv.cfMem k vCF s d h))
    (fun k v4 s d h => hSub _ (hInv.tr0321Mem k v4 s d h))
    (fun k v4 off endOff d s h => hSub _ (hInv.sliceMem k v4 off endOff d s h))
    (fun k v4 off endOff d s h => hSub _ (hInv.trChunkMem k v4 off endOff d s h))
    (fun k vCF s f off a b h => hSub _ (hInv.qkvViewMem k vCF s f off a b h))
    (fun k vSrc c w s h => hSub _ (hInv.tr0132Mem k vSrc c w s h))
    (fun k vSrc c w s off endOff h => hSub _ (hInv.sliceH2Mem k vSrc c w s off endOff h))
    (fun k vSrc c w s off endOff h => hSub _ (hInv.trHWChunkMem k vSrc c w s off endOff h))

private theorem liftWFInv_add_fresh_node {inIds : List Nat} {maxId : Nat} {origAvail : List Nat}
    {st : LayoutLiftState} {fnd : IRNode CoreOp} {fVid : Nat} {fTy : TensorType}
    (hInv : LiftWFInv inIds maxId origAvail st)
    (hFOut : fnd.outputs.toList = [(fVid, fTy)])
    (hFVid : fVid = st.nextVid)
    (hFIn : ∀ v : Nat, v ∈ fnd.inputs.toList → v ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds)
    (hFPos : ∀ d ∈ fTy.shape.toList, d > 0)
    {cfTwin' : Array (Option (ValueId × Nat × Nat))}
    (hCf : ∀ k vCF s d, vidMapGet cfTwin' k = some (vCF, s, d) →
      vCF = fVid ∨ vidMapGet st.cfTwin k = some (vCF, s, d)) :
    LiftWFInv inIds maxId origAvail {
      st with
      nextVid := st.nextVid + 1
      cfTwin := cfTwin'
      revNodes := fnd :: st.revNodes
    } := by
  have hRev : (fnd :: st.revNodes).reverse = st.revNodes.reverse ++ [fnd] := by simp
  have hOutIds : fnd.outputIds = [fVid] := by simp [IRNode.outputIds, hFOut]
  have hNewV : NodesValid (inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds) [fnd] :=
    nodesValid_single (by rw [hOutIds]; simp)
      (fun v hv hav => by
        rw [hOutIds, List.mem_singleton] at hv; subst hv
        have := hInv.allLt st.nextVid (hFVid ▸ hav); omega)
      hFIn
      (fun o ho d hd => by rw [hFOut, List.mem_singleton] at ho; subst ho; exact hFPos d hd)
  have hSub : ∀ v : Nat, v ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds →
      v ∈ inIds ++ (fnd :: st.revNodes).reverse.flatMap IRNode.outputIds := by
    intro v hv
    rw [hRev, List.flatMap_append, ← List.append_assoc]
    exact List.mem_append_left _ hv
  have hFMem : fVid ∈ inIds ++ (fnd :: st.revNodes).reverse.flatMap IRNode.outputIds := by
    rw [hRev, List.flatMap_append, ← List.append_assoc]
    exact List.mem_append_right _ (by simp [hOutIds])
  have hExt := liftWFInv_extend (origOut := [])
    (st' := { st with nextVid := st.nextVid + 1, cfTwin := cfTwin', revNodes := fnd :: st.revNodes })
    hInv hRev (Nat.le_succ _) hNewV
    (fun _ h => by cases h)
    (fun v hv => by simp [hOutIds] at hv; subst hv; dsimp only; exact Or.inr ⟨by omega, by omega⟩)
    (fun _ h => by cases h)
    (fun k vCF s d h => by
      rcases hCf k vCF s d h with rfl | hOld
      · exact hFMem
      · exact hSub _ (hInv.cfMem k vCF s d hOld))
    (fun k v4 s d h => hSub _ (hInv.tr0321Mem k v4 s d h))
    (fun k v4 off endOff d s h => hSub _ (hInv.sliceMem k v4 off endOff d s h))
    (fun k v4 off endOff d s h => hSub _ (hInv.trChunkMem k v4 off endOff d s h))
    (fun k vCF s f off a b h => hSub _ (hInv.qkvViewMem k vCF s f off a b h))
    (fun k vSrc c w s h => hSub _ (hInv.tr0132Mem k vSrc c w s h))
    (fun k vSrc c w s off endOff h => hSub _ (hInv.sliceH2Mem k vSrc c w s off endOff h))
    (fun k vSrc c w s off endOff h => hSub _ (hInv.trHWChunkMem k vSrc c w s off endOff h))
  simpa using hExt

private theorem liftWFInv_add_two_fresh_nodes {inIds : List Nat} {maxId : Nat} {origAvail : List Nat}
    {st : LayoutLiftState} {cnd fnd : IRNode CoreOp} {cVid fVid : Nat} {cTy fTy : TensorType}
    (hInv : LiftWFInv inIds maxId origAvail st)
    (hCOut : cnd.outputs.toList = [(cVid, cTy)])
    (hFOut : fnd.outputs.toList = [(fVid, fTy)])
    (hCVid : cVid = st.nextVid)
    (hFVid : fVid = st.nextVid + 1)
    (hCIn : cnd.inputs.toList = [])
    (hFIn : ∀ v : Nat, v ∈ fnd.inputs.toList →
      v = cVid ∨ v ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds)
    (hCPos : ∀ d ∈ cTy.shape.toList, d > 0)
    (hFPos : ∀ d ∈ fTy.shape.toList, d > 0)
    {cfTwin' : Array (Option (ValueId × Nat × Nat))}
    (hCf : ∀ k vCF s d, vidMapGet cfTwin' k = some (vCF, s, d) →
      vCF = fVid ∨ vidMapGet st.cfTwin k = some (vCF, s, d)) :
    LiftWFInv inIds maxId origAvail {
      st with
      nextVid := st.nextVid + 2
      cfTwin := cfTwin'
      revNodes := fnd :: cnd :: st.revNodes
    } := by
  have hSt1 := liftWFInv_add_fresh_node hInv hCOut hCVid (fun v hv => by rw [hCIn] at hv; cases hv) hCPos
    (cfTwin' := st.cfTwin) (fun _ _ _ _ h => Or.inr h)
  have hCMem1 : cVid ∈ inIds ++ (cnd :: st.revNodes).reverse.flatMap IRNode.outputIds := by
    simp [IRNode.outputIds, hCOut]
  have hSt2 := liftWFInv_add_fresh_node hSt1 hFOut hFVid
    (fun v hv => by
      rcases hFIn v hv with rfl | hOld
      · exact hCMem1
      · simp only [List.reverse_cons, List.flatMap_append, ← List.append_assoc]
        exact List.mem_append_left _ hOld)
    hFPos hCf
  simpa [Nat.add_assoc] using hSt2

private theorem matchLiftableMatmul_spec {tyMap : Array (Option TensorType)}
    {staticMap : Array (Option StaticFp16Info)} {nd : IRNode CoreOp}
    {aId outId s d f : Nat} {bBytes : ByteArray}
    (hM : matchLiftableMatmul tyMap staticMap nd = some (aId, outId, s, d, f, bBytes)) :
    ∃ bId aTy bInfo outTy,
      nd.op = .matmul false false 0x3c00 ∧
      nd.inputs.toList = [aId, bId] ∧
      nd.outputs.toList = [(outId, outTy)] ∧
      outTy.dtype = .fp16 ∧
      outTy.shape.toList = [1, s, f] ∧
      vidMapGet tyMap aId = some aTy ∧
      aTy.dtype = .fp16 ∧
      aTy.shape.toList = [1, s, d] ∧
      vidMapGet staticMap bId = some bInfo ∧
      bInfo.shape.toList = [1, d, f] ∧
      bInfo.bytes = bBytes ∧
      0 < s ∧ 0 < d ∧ 0 < f ∧
      bBytes.size = 2 * (d * f) := by
  unfold matchLiftableMatmul at hM
  split at hM
  · rename_i aId0 bId0 outId0 outTy hOp hIn hOut
    by_cases hODt : (outTy.dtype != .fp16) = true
    · simp [hODt] at hM
    · simp only [hODt, Bool.false_eq_true, ↓reduceIte] at hM
      have hOutDt : outTy.dtype = .fp16 := by
        cases hd0 : outTy.dtype with | fp16 => rfl | _ => exact absurd (by rw [hd0]; rfl) hODt
      split at hM
      · cases hM
      · cases hATy : vidMapGet tyMap aId0 with
        | none => rw [hATy] at hM; cases hM
        | some aTy =>
          rw [hATy] at hM
          cases hBSt : vidMapGet staticMap bId0 with
          | none => rw [hBSt] at hM; cases hM
          | some bInfo =>
            rw [hBSt] at hM; dsimp only at hM
            by_cases hADtB : (aTy.dtype != .fp16) = true
            · simp [hADtB] at hM
            · simp only [hADtB, Bool.false_eq_true, ↓reduceIte] at hM
              have hADt : aTy.dtype = .fp16 := by
                cases hd0 : aTy.dtype with | fp16 => rfl | _ => exact absurd (by rw [hd0]; rfl) hADtB
              split at hM
              · rename_i s0 d0 dB f0 sO fO hASh hBSh hOSh
                obtain ⟨hCond, hEq⟩ := option_ite_some_none hM
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
                rcases hCond with ⟨⟨⟨⟨⟨⟨hs0, hd0⟩, hf0⟩, hdB⟩, hsO⟩, hfO⟩, hBSz⟩
                have hTup := Option.some.inj hEq
                rcases Prod.mk.inj hTup with ⟨rfl, hT2⟩
                rcases Prod.mk.inj hT2 with ⟨rfl, hT3⟩
                rcases Prod.mk.inj hT3 with ⟨rfl, hT4⟩
                rcases Prod.mk.inj hT4 with ⟨rfl, hT5⟩
                rcases Prod.mk.inj hT5 with ⟨rfl, rfl⟩
                subst hdB; subst hsO; subst hfO
                exact ⟨bId0, aTy, bInfo, outTy, hOp, hIn, hOut, hOutDt, hOSh, hATy, hADt, hASh, hBSt, hBSh, rfl, hs0, hd0, hf0, hBSz⟩
              · cases hM
  · cases hM

private theorem layoutLiftStep_wf (wantsCF : Array Bool) {inIds : List Nat} {maxId : Nat}
    {origAvail : List Nat} {st : LayoutLiftState} {nd : IRNode CoreOp}
    (hInv : LiftWFInv inIds maxId origAvail st)
    (hNdNodup : nd.outputIds.Nodup)
    (hNdDisj : ∀ v : Nat, v ∈ nd.outputIds → v ∉ origAvail)
    (hNdLt : ∀ v : Nat, v ∈ nd.outputIds → v < maxId)
    (hNdIn : ∀ v : Nat, v ∈ nd.inputs.toList → v ∈ origAvail)
    (hNdPos : ∀ o ∈ nd.outputs.toList, ∀ d ∈ o.2.shape.toList, d > 0) :
    LiftWFInv inIds maxId (origAvail ++ nd.outputIds) (layoutLiftStep wantsCF st nd) := by
  unfold layoutLiftStep
  cases hMm : matchLiftableMatmul st.tyMap st.staticMap nd with
  | some mm =>
    rcases mm with ⟨aId, outId, s, d, f, bBytes⟩
    dsimp only
    obtain ⟨bId, _, _, outTy, _, hInL, hOutL, _, _, _, _, _, _, _, _, hs, hd, hf, _⟩ :=
      matchLiftableMatmul_spec hMm
    have hNdOutIds : nd.outputIds = [outId] := by simp [IRNode.outputIds, hOutL]
    have hOutLt : (outId : Nat) < maxId := hNdLt outId (by simp [hNdOutIds])
    have hOutNotOrig : outId ∉ origAvail := hNdDisj outId (by simp [hNdOutIds])
    have hAInOrig : aId ∈ origAvail := hNdIn aId (by simp [hInL])
    have hAInAll : aId ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds := hInv.origInAll aId hAInOrig
    -- Step 1: factor the post-(nv1, aCFUse, inNds) body cleanly over any valid input conversion
    have hAfterIn : ∀ (nv1 : Nat) (aCFUse : ValueId) (inNds : List (IRNode CoreOp)),
        st.nextVid ≤ nv1 →
        aCFUse ∈ (inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds) ++ inNds.flatMap IRNode.outputIds →
        (∀ v : Nat, v ∈ inNds.flatMap IRNode.outputIds → st.nextVid ≤ v ∧ v < nv1) →
        NodesValid (inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds) inNds →
        LiftWFInv inIds maxId (origAvail ++ nd.outputIds)
          (let wVid := nv1
           let y4Vid := nv1 + 1
           let wNode : IRNode CoreOp := {
             name := s!"{nd.name}_w"
             op := .const (.fp16 (transposeFp162D bBytes d f))
             inputs := #[]
             outputs := #[(wVid, { shape := #[f, d, 1, 1], dtype := .fp16 })]
           }
           let convNode : IRNode CoreOp := {
             name := s!"{nd.name}_conv"
             op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none
             inputs := #[aCFUse, wVid]
             outputs := #[(y4Vid, { shape := #[1, f, 1, s], dtype := .fp16 })]
           }
           let (nv2, outNds) := emitCFTo3D nd.name y4Vid f s outId (nv1 + 2)
           let emitted := inNds ++ [wNode, convNode] ++ outNds
           { st with
             nextVid := nv2
             tyMap := recordNodeTypes st.tyMap nd.outputs.toList
             staticMap := updateStaticMap st.staticMap nd
             cfTwin := vidMapSet st.cfTwin outId (y4Vid, s, f)
             revNodes := emitted.reverse ++ st.revNodes }) := by
      intro nv1 aCFUse inNds hNv1Le hACFMem hInRange hInValid
      let avail0 := inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds
      let avail1 := avail0 ++ inNds.flatMap IRNode.outputIds
      have hAvail1Lt : ∀ u : Nat, u ∈ avail1 → u < nv1 := by
        intro u hu
        rcases List.mem_append.mp hu with h0 | h1
        · exact Nat.lt_of_lt_of_le (hInv.allLt u h0) hNv1Le
        · exact (hInRange u h1).2
      let wNode : IRNode CoreOp := {
        name := s!"{nd.name}_w"
        op := .const (.fp16 (transposeFp162D bBytes d f))
        inputs := #[]
        outputs := #[(nv1, { shape := #[f, d, 1, 1], dtype := .fp16 })]
      }
      let convNode : IRNode CoreOp := {
        name := s!"{nd.name}_conv"
        op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none
        inputs := #[aCFUse, nv1]
        outputs := #[(nv1 + 1, { shape := #[1, f, 1, s], dtype := .fp16 })]
      }
      have hWValid : NodesValid avail1 [wNode] := by
        refine nodesValid_single (by simp [wNode, IRNode.outputIds]) (fun v hv hav => ?_) (fun v hv => by simp [wNode] at hv) (fun o ho dim hdim => ?_)
        · simp [wNode, IRNode.outputIds] at hv; subst hv; exact absurd (hAvail1Lt _ hav) (Nat.lt_irrefl _)
        · simp [wNode] at ho; subst ho
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hdim
          rcases hdim with rfl | rfl | rfl | rfl <;> omega
      have hCValid : NodesValid (avail1 ++ [wNode].flatMap IRNode.outputIds) [convNode] := by
        refine nodesValid_single (by simp [convNode, IRNode.outputIds]) (fun v hv hav => ?_) (fun v hv => ?_) (fun o ho dim hdim => ?_)
        · simp [convNode, IRNode.outputIds] at hv; subst hv
          rcases List.mem_append.mp hav with h1 | hW
          · have := hAvail1Lt _ h1; omega
          · simp [wNode, IRNode.outputIds] at hW
        · simp [convNode] at hv
          rcases hv with rfl | rfl
          · exact List.mem_append_left _ hACFMem
          · exact List.mem_append_right _ (by simp [wNode, IRNode.outputIds])
        · simp [convNode] at ho; subst ho
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hdim
          rcases hdim with rfl | rfl | rfl | rfl <;> omega
      have hWCValid : NodesValid avail1 [wNode, convNode] := nodesValid_append hWValid hCValid
      have hPreValid : NodesValid avail0 (inNds ++ [wNode, convNode]) := nodesValid_append hInValid hWCValid
      let avail2 := avail0 ++ (inNds ++ [wNode, convNode]).flatMap IRNode.outputIds
      have hAvail2Lt : ∀ u : Nat, u ∈ avail2 → u < nv1 + 2 := by
        intro u hu
        dsimp only [avail2] at hu
        rw [List.flatMap_append, ← List.append_assoc, List.mem_append] at hu
        rcases hu with h1 | hWC
        · exact Nat.lt_trans (hAvail1Lt u h1) (by omega)
        · simp [wNode, convNode, IRNode.outputIds] at hWC
          rcases hWC with rfl | rfl <;> omega
      have hY4Mem2 : nv1 + 1 ∈ avail2 := by
        dsimp only [avail2]; rw [List.flatMap_append, ← List.append_assoc]
        exact List.mem_append_right _ (by simp [wNode, convNode, IRNode.outputIds])
      have hOutNotAvail2 : outId ∉ avail2 := by
        intro hav
        dsimp only [avail2] at hav
        rw [List.flatMap_append, ← List.append_assoc, List.mem_append] at hav
        rcases hav with h1 | hWC
        · rcases List.mem_append.mp h1 with h0 | hIn
          · exact hOutNotOrig (hInv.ltMaxInOrig outId h0 hOutLt)
          · have h1' : st.nextVid ≤ (outId : Nat) := (hInRange outId hIn).1
            have h2' : maxId ≤ st.nextVid := hInv.nextGe
            exact absurd (Nat.lt_of_lt_of_le hOutLt (Nat.le_trans h2' h1')) (Nat.lt_irrefl _)
        · simp [wNode, convNode, IRNode.outputIds] at hWC
          have h2' : maxId ≤ st.nextVid := hInv.nextGe
          rcases hWC with hEq | hEq
          · have hEq' : (outId : Nat) = nv1 := hEq
            have hLt' : nv1 < maxId := hEq' ▸ hOutLt
            exact absurd (Nat.lt_of_lt_of_le hLt' (Nat.le_trans h2' hNv1Le)) (Nat.lt_irrefl _)
          · have hEq' : (outId : Nat) = nv1 + 1 := hEq
            have hLt' : nv1 + 1 < maxId := hEq' ▸ hOutLt
            exact absurd (Nat.lt_of_lt_of_le hLt' (Nat.le_trans h2' (Nat.le_trans hNv1Le (Nat.le_succ _)))) (Nat.lt_irrefl _)
      have hOutLtNv : (outId : Nat) < nv1 + 2 :=
        Nat.lt_of_lt_of_le hOutLt (Nat.le_trans hInv.nextGe (by omega))
      have hOutWF := emitCFTo3D_wf nd.name (nv1 + 1) f s outId (nv1 + 2) avail2 hf hs hAvail2Lt hY4Mem2
        hOutNotAvail2 hOutLtNv
      dsimp only
      cases hOutEq : emitCFTo3D nd.name (nv1 + 1) f s outId (nv1 + 2) with
      | mk nv2 outNds =>
      rw [hOutEq] at hOutWF
      dsimp only at hOutWF ⊢
      rcases hOutWF with ⟨hNv2Le, hOutInOutNds, hOutRange, hOutValid⟩
      let emitted := inNds ++ [wNode, convNode] ++ outNds
      have hEmitValid : NodesValid avail0 emitted := nodesValid_append hPreValid hOutValid
      have hRevEq : (emitted.reverse ++ st.revNodes).reverse = st.revNodes.reverse ++ emitted := by
        simp [List.reverse_append]
      refine liftWFInv_extend hInv hRevEq (by dsimp only; omega) hEmitValid ?_ ?_ hNdLt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro v hv
        rw [hNdOutIds, List.mem_singleton] at hv; subst hv
        dsimp only [emitted]; rw [List.flatMap_append]
        exact List.mem_append_right _ hOutInOutNds
      · intro v hv
        dsimp only [emitted] at hv
        rw [List.flatMap_append, List.flatMap_append, List.mem_append, List.mem_append] at hv
        rcases hv with (h1 | hWC) | hO
        · have := hInRange v h1; dsimp only; exact Or.inr ⟨this.1, by omega⟩
        · simp [wNode, convNode, IRNode.outputIds] at hWC
          dsimp only; rcases hWC with rfl | rfl <;> exact Or.inr ⟨by omega, by omega⟩
        · rcases hOutRange v hO with rfl | hR
          · exact Or.inl (by simp [hNdOutIds])
          · exact Or.inr ⟨by omega, hR.2⟩
      · intro k vCF s' d' hGet
        rw [hRevEq, List.flatMap_append, ← List.append_assoc]
        rcases vidMapSet_mem_range hGet with hEq | hOld
        · rcases Prod.mk.inj hEq with ⟨rfl, _⟩
          exact List.mem_append_right _ (by dsimp only [emitted]; simp [List.flatMap_append, wNode, convNode, IRNode.outputIds])
        · exact List.mem_append_left _ (hInv.cfMem k vCF s' d' hOld)
      · intro k v4 s' d' hGet
        rw [hRevEq, List.flatMap_append, ← List.append_assoc]
        exact List.mem_append_left _ (hInv.tr0321Mem k v4 s' d' hGet)
      · intro k v4 off endOff d' s' hGet
        rw [hRevEq, List.flatMap_append, ← List.append_assoc]
        exact List.mem_append_left _ (hInv.sliceMem k v4 off endOff d' s' hGet)
      · intro k v4 off endOff d' s' hGet
        rw [hRevEq, List.flatMap_append, ← List.append_assoc]
        exact List.mem_append_left _ (hInv.trChunkMem k v4 off endOff d' s' hGet)
      · intro k vCF s' f' off' a' b' hGet
        rw [hRevEq, List.flatMap_append, ← List.append_assoc]
        exact List.mem_append_left _ (hInv.qkvViewMem k vCF s' f' off' a' b' hGet)
      · intro k vSrc c w s' hGet
        rw [hRevEq, List.flatMap_append, ← List.append_assoc]
        exact List.mem_append_left _ (hInv.tr0132Mem k vSrc c w s' hGet)
      · intro k vSrc c w s' off endOff hGet
        rw [hRevEq, List.flatMap_append, ← List.append_assoc]
        exact List.mem_append_left _ (hInv.sliceH2Mem k vSrc c w s' off endOff hGet)
      · intro k vSrc c w s' off endOff hGet
        rw [hRevEq, List.flatMap_append, ← List.append_assoc]
        exact List.mem_append_left _ (hInv.trHWChunkMem k vSrc c w s' off endOff hGet)
    have hEmit := emit3DToCF_wf nd.name aId s d st.nextVid
      (inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds) hs hd hInv.allLt hAInAll
    cases hCf : vidMapGet st.cfTwin aId with
    | none =>
      dsimp only
      cases hEmEq : emit3DToCF nd.name aId s d st.nextVid with
      | mk nv1 rest =>
      cases rest with | mk aCFUse inNds =>
      rw [hEmEq] at hEmit; dsimp only at hEmit ⊢
      exact hAfterIn nv1 aCFUse inNds hEmit.1 (List.mem_append_right _ hEmit.2.2.2.1) hEmit.2.2.2.2.1 hEmit.2.2.2.2.2
    | some entry =>
      rcases entry with ⟨aCF, s', d'⟩
      dsimp only
      by_cases hCond : (s' == s && d' == d) = true
      · simp only [hCond, ↓reduceIte]
        exact hAfterIn st.nextVid aCF [] (Nat.le_refl _) (List.mem_append_left _ (hInv.cfMem aId aCF s' d' hCf))
          (fun _ h => by cases h) (nodesValid_nil _)
      · rw [ite_eq_right (fun h => absurd h hCond)]
        cases hEmEq : emit3DToCF nd.name aId s d st.nextVid with
        | mk nv1 rest =>
        cases rest with | mk aCFUse inNds =>
        rw [hEmEq] at hEmit; dsimp only at hEmit ⊢
        exact hAfterIn nv1 aCFUse inNds hEmit.1 (List.mem_append_right _ hEmit.2.2.2.1) hEmit.2.2.2.2.1 hEmit.2.2.2.2.2
  | none =>
    dsimp only
    have hBase0 := liftWFInv_keep_node hInv hNdNodup hNdDisj hNdLt hNdIn hNdPos
    dsimp only at hBase0
    generalize hTyM : recordNodeTypes st.tyMap nd.outputs.toList = tyM at hBase0 ⊢
    generalize hStM : updateStaticMap st.staticMap nd = stM at hBase0 ⊢
    let stBase : LayoutLiftState := { st with tyMap := tyM, staticMap := stM, revNodes := nd :: st.revNodes }
    have hBase : LiftWFInv inIds maxId (origAvail ++ nd.outputIds) stBase := hBase0
    have hAllSub : ∀ v : Nat, v ∈ inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds →
        v ∈ inIds ++ stBase.revNodes.reverse.flatMap IRNode.outputIds := by
      intro v hv
      simp only [stBase, List.reverse_cons, List.flatMap_append, ← List.append_assoc]
      exact List.mem_append_left _ hv
    cases hOp : nd.op with
    | slice beg en step =>
      cases hInL : nd.inputs.toList with
      | nil => exact hBase
      | cons inId restIn =>
        cases restIn with
        | cons _ _ => exact hBase
        | nil =>
          cases hOutL : nd.outputs.toList with
          | nil => exact hBase
          | cons out0 restOut =>
            cases restOut with
            | cons _ _ => exact hBase
            | nil =>
              rcases out0 with ⟨outId, outTy⟩
              dsimp only
              have hAfterSlSt2 : ∀ (st2 : LayoutLiftState),
                  LiftWFInv inIds maxId (origAvail ++ nd.outputIds) st2 →
                  st2.revNodes = stBase.revNodes →
                  LiftWFInv inIds maxId (origAvail ++ nd.outputIds)
                    (match vidMapGet st.tr0132Map inId with
                     | some (vSrc, c, w, s) =>
                       match beg.toList, en.toList, step.toList, outTy.shape.toList with
                       | [0, 0, off, 0], [1, cE, endOff, wE], [1, 1, 1, 1], [1, cO, chunk, wO] =>
                         if outTy.dtype == DType.fp16 && c > 0 && w > 0 && s > 0 &&
                            cE == c && cO == c && wE == w && wO == w &&
                            off < endOff && endOff <= s && chunk == endOff - off then
                           { st2 with sliceH2Map := vidMapSet st2.sliceH2Map outId (vSrc, c, w, s, off, endOff) }
                         else st2
                       | _, _, _, _ => st2
                     | none => st2) := by
                intro st2 hSt2Wf hSt2Rev
                cases hTr : vidMapGet st.tr0132Map inId with
                | none => exact hSt2Wf
                | some tEntry =>
                  rcases tEntry with ⟨vSrc, c, w, s⟩
                  dsimp only
                  split
                  · split
                    · refine { hSt2Wf with sliceH2Mem := fun k vSrc' c' w' s' off' endOff' hGet => ?_ }
                      rcases vidMapSet_mem_range hGet with hEq | hOld
                      · rcases Prod.mk.inj hEq with ⟨rfl, _⟩
                        rw [hSt2Rev]
                        exact hAllSub _ (hInv.tr0132Mem inId vSrc' c w s hTr)
                      · exact hSt2Wf.sliceH2Mem k vSrc' c' w' s' off' endOff' hOld
                    · exact hSt2Wf
                  · exact hSt2Wf
              have hAfterSlSt1 : ∀ (st1 : LayoutLiftState),
                  LiftWFInv inIds maxId (origAvail ++ nd.outputIds) st1 →
                  st1.revNodes = stBase.revNodes →
                  LiftWFInv inIds maxId (origAvail ++ nd.outputIds)
                    (let st2 :=
                      match vidMapGet st.qkvViewMap inId with
                      | some (vCF, s, f, off, a, b) =>
                        match beg.toList, en.toList, step.toList, outTy.shape.toList with
                        | [0, 0, idx, 0], [1, sE, endIdx, bE], [1, 1, 1, 1], [1, sO, 1, bO] =>
                          if outTy.dtype == DType.fp16 && sE == s && sO == s && bE == b && bO == b &&
                             idx < a && endIdx == idx + 1 then
                            { st1 with qkvViewMap := vidMapSet st1.qkvViewMap outId (vCF, s, f, off + idx * b, 1, b) }
                          else st1
                        | _, _, _, _ => st1
                      | none => st1
                    match vidMapGet st.tr0132Map inId with
                    | some (vSrc, c, w, s) =>
                      match beg.toList, en.toList, step.toList, outTy.shape.toList with
                      | [0, 0, off, 0], [1, cE, endOff, wE], [1, 1, 1, 1], [1, cO, chunk, wO] =>
                        if outTy.dtype == DType.fp16 && c > 0 && w > 0 && s > 0 &&
                           cE == c && cO == c && wE == w && wO == w &&
                           off < endOff && endOff <= s && chunk == endOff - off then
                          { st2 with sliceH2Map := vidMapSet st2.sliceH2Map outId (vSrc, c, w, s, off, endOff) }
                        else st2
                      | _, _, _, _ => st2
                    | none => st2) := by
                intro st1 hSt1Wf hSt1Rev
                dsimp only
                apply hAfterSlSt2
                · cases hQv : vidMapGet st.qkvViewMap inId with
                  | none => exact hSt1Wf
                  | some qEntry =>
                    rcases qEntry with ⟨vCF, s, f, off, a, b⟩
                    dsimp only
                    split
                    · split
                      · refine { hSt1Wf with qkvViewMem := fun k vCF' s' f' off' a' b' hGet => ?_ }
                        rcases vidMapSet_mem_range hGet with hEq | hOld
                        · rcases Prod.mk.inj hEq with ⟨rfl, _⟩
                          rw [hSt1Rev]
                          exact hAllSub _ (hInv.qkvViewMem inId vCF' s f off a b hQv)
                        · exact hSt1Wf.qkvViewMem k vCF' s' f' off' a' b' hOld
                      · exact hSt1Wf
                    · exact hSt1Wf
                · cases hQv : vidMapGet st.qkvViewMap inId with
                  | none => exact hSt1Rev
                  | some qEntry =>
                    rcases qEntry with ⟨vCF, s, f, off, a, b⟩
                    dsimp only; split
                    · split <;> exact hSt1Rev
                    · exact hSt1Rev
              apply hAfterSlSt1
              · cases hInTy : vidMapGet st.tyMap inId with
                | none => exact hBase
                | some inTy =>
                  dsimp only
                  split
                  · split
                    · refine { hBase with sliceMem := fun k v4 off endOff d s hGet => ?_ }
                      rcases vidMapSet_mem_range hGet with hEq | hOld
                      · rcases Prod.mk.inj hEq with ⟨rfl, _⟩
                        exact hAllSub _ (hInv.origInAll v4 (hNdIn v4 (by simp [hInL])))
                      · exact hBase.sliceMem k v4 off endOff d s hOld
                    · exact hBase
                  · exact hBase
              · cases hInTy : vidMapGet st.tyMap inId with
                | none => rfl
                | some inTy =>
                  dsimp only; split
                  · split <;> rfl
                  · rfl
    | transpose perm =>
      cases hInL : nd.inputs.toList with
      | nil => exact hBase
      | cons inId restIn =>
        cases restIn with
        | cons _ _ => exact hBase
        | nil =>
          cases hOutL : nd.outputs.toList with
          | nil => exact hBase
          | cons out0 restOut =>
            cases restOut with
            | cons _ _ => exact hBase
            | nil =>
              rcases out0 with ⟨outId, outTy⟩
              dsimp only
              by_cases hP1 : (perm == #[0, 3, 2, 1]) = true
              · simp only [hP1, ↓reduceIte]
                have hAfterSt1 : ∀ (st1 : LayoutLiftState),
                    LiftWFInv inIds maxId (origAvail ++ nd.outputIds) st1 →
                    st1.revNodes = stBase.revNodes →
                    LiftWFInv inIds maxId (origAvail ++ nd.outputIds)
                      (match vidMapGet st.sliceC1Map inId with
                       | some (v4d, off, endOff, d, s) =>
                         match outTy.shape.toList with
                         | [1, sO, 1, chunk] =>
                           if outTy.dtype == DType.fp16 && sO == s && chunk == endOff - off then
                             { st1 with trChunkMap := vidMapSet st1.trChunkMap outId (v4d, off, endOff, d, s) }
                           else st1
                         | _ => st1
                       | none => st1) := by
                  intro st1 hSt1Wf hSt1Rev
                  cases hSl : vidMapGet st.sliceC1Map inId with
                  | none => exact hSt1Wf
                  | some slEntry =>
                    rcases slEntry with ⟨v4d, off, endOff, d, s⟩
                    dsimp only
                    split
                    · split
                      · refine { hSt1Wf with trChunkMem := fun k v4 off' endOff' d' s' hGet => ?_ }
                        rcases vidMapSet_mem_range hGet with hEq | hOld
                        · rcases Prod.mk.inj hEq with ⟨rfl, _⟩
                          rw [hSt1Rev]
                          exact hAllSub _ (hInv.sliceMem inId v4 off endOff d s hSl)
                        · exact hSt1Wf.trChunkMem k v4 off' endOff' d' s' hOld
                      · exact hSt1Wf
                    · exact hSt1Wf
                apply hAfterSt1
                · cases hInTy : vidMapGet st.tyMap inId with
                  | none => exact hBase
                  | some inTy =>
                    dsimp only
                    split
                    · split
                      · refine { hBase with tr0321Mem := fun k v4 s d hGet => ?_ }
                        rcases vidMapSet_mem_range hGet with hEq | hOld
                        · rcases Prod.mk.inj hEq with ⟨rfl, _⟩
                          exact hAllSub _ (hInv.origInAll v4 (hNdIn v4 (by simp [hInL])))
                        · exact hBase.tr0321Mem k v4 s d hOld
                      · exact hBase
                    · exact hBase
                · cases hInTy : vidMapGet st.tyMap inId with
                  | none => rfl
                  | some inTy =>
                    dsimp only
                    split
                    · split <;> rfl
                    · rfl
              · rw [ite_eq_right (fun h => absurd h hP1)]
                by_cases hP2 : (perm == #[0, 2, 1] && vidFlagGet wantsCF outId) = true
                · simp only [hP2, ↓reduceIte]
                  cases hInTy : vidMapGet st.tyMap inId with
                  | none => exact hBase
                  | some inTy =>
                    dsimp only
                    split
                    · split
                      · rename_i hCond
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
                        have hs := hCond.1.1.1.2
                        have hd := hCond.1.1.2
                        exact liftWFInv_add_fresh_node hBase rfl rfl
                          (fun v hv => by simp at hv; subst hv; exact hAllSub _ (hInv.origInAll v (hNdIn v (by simp [hInL]))))
                          (fun dim hdim => by simp at hdim; rcases hdim with rfl | rfl | rfl | rfl <;> omega)
                          (fun k vCF s' d' hGet => by
                            rcases vidMapSet_mem_range hGet with hEq | hOld
                            · exact Or.inl (Prod.mk.inj hEq).1
                            · exact Or.inr hOld)
                      · exact hBase
                    · exact hBase
                · rw [ite_eq_right (fun h => absurd h hP2)]
                  by_cases hP3 : (perm == #[0, 2, 1, 3]) = true
                  · simp only [hP3, ↓reduceIte]
                    cases hQv : vidMapGet st.qkvViewMap inId with
                    | none => exact hBase
                    | some qEntry =>
                      rcases qEntry with ⟨vCF, s, f, off, h, dh⟩
                      dsimp only
                      split
                      · rename_i hO sO dhO hOSh
                        split
                        · rename_i hCond
                          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
                          rcases hCond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hs⟩, hf⟩, hh⟩, hdh⟩, _⟩, _⟩, _⟩, _⟩, _⟩
                          have hdKPos : 0 < h * dh := Nat.mul_pos hh hdh
                          let avail0 := inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds
                          have hVCFMem : vCF ∈ avail0 := hInv.qkvViewMem inId vCF s f off h dh hQv
                          have hOutNotOrig : outId ∉ origAvail := hNdDisj outId (by simp [IRNode.outputIds, hOutL])
                          have hOutLt : outId < maxId := hNdLt outId (by simp [IRNode.outputIds, hOutL])
                          have hOutNotAvail0 : outId ∉ avail0 := fun hav => hOutNotOrig (hInv.ltMaxInOrig outId hav hOutLt)
                          let slNode : IRNode CoreOp := {
                            name := s!"{nd.name}_cfsl"
                            op := .slice #[0, off, 0, 0] #[1, off + h * dh, 1, s] #[1, 1, 1, 1]
                            inputs := #[vCF]
                            outputs := #[(st.nextVid, { shape := #[1, h * dh, 1, s], dtype := .fp16 })]
                          }
                          let rshNode : IRNode CoreOp := {
                            name := s!"{nd.name}_cfrsh"
                            op := .reshape #[1, h, dh, s]
                            inputs := #[st.nextVid]
                            outputs := #[(st.nextVid + 1, { shape := #[1, h, dh, s], dtype := .fp16 })]
                          }
                          let trNode : IRNode CoreOp := {
                            name := nd.name
                            op := .transpose #[0, 1, 3, 2]
                            inputs := #[st.nextVid + 1]
                            outputs := #[(outId, outTy)]
                          }
                          have hSlValid : NodesValid avail0 [slNode] :=
                            nodesValid_single (by simp [slNode, IRNode.outputIds])
                              (fun v hv hav => by
                                simp [slNode, IRNode.outputIds] at hv; subst hv
                                exact absurd (hInv.allLt _ hav) (Nat.lt_irrefl _))
                              (fun v hv => by simp [slNode] at hv; subst hv; exact hVCFMem)
                              (fun o ho d hd => by
                                simp [slNode] at ho; subst ho
                                simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
                                rcases hd with rfl | rfl | rfl | rfl <;> omega)
                          have hRshValid : NodesValid (avail0 ++ [slNode].flatMap IRNode.outputIds) [rshNode] :=
                            nodesValid_single (by simp [rshNode, IRNode.outputIds])
                              (fun v hv hav => by
                                simp [rshNode, IRNode.outputIds] at hv; subst hv
                                rcases List.mem_append.mp hav with h0 | h1
                                · have := hInv.allLt _ h0; omega
                                · simp [slNode, IRNode.outputIds] at h1)
                              (fun v hv => by
                                simp [rshNode] at hv; subst hv
                                exact List.mem_append_right _ (by simp [slNode, IRNode.outputIds]))
                              (fun o ho d hd => by
                                simp [rshNode] at ho; subst ho
                                simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
                                rcases hd with rfl | rfl | rfl | rfl <;> omega)
                          have hTrValid : NodesValid ((avail0 ++ [slNode].flatMap IRNode.outputIds) ++ [rshNode].flatMap IRNode.outputIds) [trNode] :=
                            nodesValid_single (by simp [trNode, IRNode.outputIds])
                              (fun v hv hav => by
                                simp [trNode, IRNode.outputIds] at hv; subst hv
                                have hGe := hInv.nextGe
                                have hVLt : (v : Nat) < maxId := hOutLt
                                rcases List.mem_append.mp hav with h01 | h2
                                · rcases List.mem_append.mp h01 with h0 | h1
                                  · exact hOutNotAvail0 h0
                                  · simp [slNode, IRNode.outputIds] at h1
                                    have h1' : (v : Nat) = st.nextVid := h1
                                    exact absurd (Nat.lt_of_lt_of_le (h1' ▸ hVLt) hGe) (Nat.lt_irrefl _)
                                · simp [rshNode, IRNode.outputIds] at h2
                                  have h2' : (v : Nat) = st.nextVid + 1 := h2
                                  have hLt2 : st.nextVid + 1 < maxId := h2' ▸ hVLt
                                  exact absurd (Nat.lt_of_lt_of_le hLt2 (Nat.le_trans hGe (Nat.le_succ _))) (Nat.lt_irrefl _))
                              (fun v hv => by
                                simp [trNode] at hv; subst hv
                                exact List.mem_append_right _ (by simp [rshNode, IRNode.outputIds]))
                              (fun o ho d hd => by
                                simp [trNode] at ho; subst ho
                                exact hNdPos (outId, outTy) (by simp [hOutL]) d hd)
                          have hNewValid : NodesValid avail0 [slNode, rshNode, trNode] :=
                            nodesValid_append (nodesValid_append hSlValid hRshValid)
                              (by simpa [List.flatMap_append, List.append_assoc] using hTrValid)
                          have hRevEq : (trNode :: rshNode :: slNode :: st.revNodes).reverse =
                              st.revNodes.reverse ++ [slNode, rshNode, trNode] := by
                            simp [List.reverse_cons, List.append_assoc]
                          have hSub3 : ∀ v : Nat, v ∈ avail0 →
                              v ∈ inIds ++ (trNode :: rshNode :: slNode :: st.revNodes).reverse.flatMap IRNode.outputIds := by
                            intro v hv
                            rw [hRevEq, List.flatMap_append, ← List.append_assoc]
                            exact List.mem_append_left _ hv
                          refine liftWFInv_extend hInv hRevEq (by dsimp only; omega) hNewValid ?_ ?_ hNdLt
                            (fun k vCF' s' d' hG => hSub3 _ (hInv.cfMem k vCF' s' d' hG))
                            (fun k v4 s' d' hG => hSub3 _ (hInv.tr0321Mem k v4 s' d' hG))
                            (fun k v4 off' endOff' d' s' hG => hSub3 _ (hInv.sliceMem k v4 off' endOff' d' s' hG))
                            (fun k v4 off' endOff' d' s' hG => hSub3 _ (hInv.trChunkMem k v4 off' endOff' d' s' hG))
                            (fun k vCF' s' f' off' a' b' hG => hSub3 _ (hInv.qkvViewMem k vCF' s' f' off' a' b' hG))
                            (fun k vSrc' c' w' s' hG => by
                              rcases vidMapSet_mem_range hG with hEq | hOld
                              · rcases Prod.mk.inj hEq with ⟨rfl, _⟩
                                rw [hRevEq, List.flatMap_append, ← List.append_assoc]
                                exact List.mem_append_right _ (by simp [slNode, rshNode, trNode, IRNode.outputIds])
                              · exact hSub3 _ (hInv.tr0132Mem k vSrc' c' w' s' hOld))
                            (fun k vSrc' c' w' s' off' endOff' hG => hSub3 _ (hInv.sliceH2Mem k vSrc' c' w' s' off' endOff' hG))
                            (fun k vSrc' c' w' s' off' endOff' hG => hSub3 _ (hInv.trHWChunkMem k vSrc' c' w' s' off' endOff' hG))
                          · intro v hv
                            simp [IRNode.outputIds, hOutL] at hv; subst hv
                            simp [slNode, rshNode, trNode, IRNode.outputIds]
                          · intro v hv
                            simp [slNode, rshNode, trNode, IRNode.outputIds] at hv
                            rcases hv with rfl | rfl | rfl
                            · exact Or.inr ⟨by omega, by dsimp only; omega⟩
                            · exact Or.inr ⟨by omega, by dsimp only; omega⟩
                            · exact Or.inl (by simp [IRNode.outputIds, hOutL])
                        · exact hBase
                      · exact hBase
                  · rw [ite_eq_right (fun h => absurd h hP3)]
                    by_cases hP4 : (perm == #[0, 1, 3, 2]) = true
                    · simp only [hP4, ↓reduceIte]
                      have hAfterTr4 : ∀ (st1 : LayoutLiftState),
                          LiftWFInv inIds maxId (origAvail ++ nd.outputIds) st1 →
                          st1.revNodes = stBase.revNodes →
                          LiftWFInv inIds maxId (origAvail ++ nd.outputIds)
                            (match vidMapGet st.sliceH2Map inId with
                             | some (vSrc, c, w, s, off, endOff) =>
                               match outTy.shape.toList with
                               | [1, cO, wO, chunk] =>
                                 if outTy.dtype == DType.fp16 && cO == c && wO == w && chunk == endOff - off then
                                   { st1 with trHWChunkMap := vidMapSet st1.trHWChunkMap outId (vSrc, c, w, s, off, endOff) }
                                 else st1
                               | _ => st1
                             | none => st1) := by
                        intro st1 hSt1Wf hSt1Rev
                        cases hSl : vidMapGet st.sliceH2Map inId with
                        | none => exact hSt1Wf
                        | some slEntry =>
                          rcases slEntry with ⟨vSrc, c, w, s, off, endOff⟩
                          dsimp only
                          split
                          · split
                            · refine { hSt1Wf with trHWChunkMem := fun k vSrc' c' w' s' off' endOff' hGet => ?_ }
                              rcases vidMapSet_mem_range hGet with hEq | hOld
                              · rcases Prod.mk.inj hEq with ⟨rfl, _⟩
                                rw [hSt1Rev]
                                exact hAllSub _ (hInv.sliceH2Mem inId vSrc' c w s off endOff hSl)
                              · exact hSt1Wf.trHWChunkMem k vSrc' c' w' s' off' endOff' hOld
                            · exact hSt1Wf
                          · exact hSt1Wf
                      apply hAfterTr4
                      · cases hInTy : vidMapGet st.tyMap inId with
                        | none => exact hBase
                        | some inTy =>
                          dsimp only
                          split
                          · split
                            · refine { hBase with tr0132Mem := fun k vSrc c w s hGet => ?_ }
                              rcases vidMapSet_mem_range hGet with hEq | hOld
                              · rcases Prod.mk.inj hEq with ⟨rfl, _⟩
                                exact hAllSub _ (hInv.origInAll vSrc (hNdIn vSrc (by simp [hInL])))
                              · exact hBase.tr0132Mem k vSrc c w s hOld
                            · exact hBase
                          · exact hBase
                      · cases hInTy : vidMapGet st.tyMap inId with
                        | none => rfl
                        | some inTy =>
                          dsimp only; split
                          · split <;> rfl
                          · rfl
                    · rw [ite_eq_right (fun h => absurd h hP4)]; exact hBase
    | concat axis =>
      cases axis with
      | zero => exact hBase
      | succ a1 => cases a1 with
        | zero => exact hBase
        | succ a2 => cases a2 with
          | zero => exact hBase
          | succ a3 => cases a3 with
            | succ _ => exact hBase
            | zero =>
              cases hInL : nd.inputs.toList with
              | nil => exact hBase
              | cons firstId restIds =>
                cases hOutL : nd.outputs.toList with
                | nil => exact hBase
                | cons out0 restOut =>
                  cases restOut with
                  | cons _ _ => exact hBase
                  | nil =>
                    rcases out0 with ⟨outId, outTy⟩
                    simp only [Nat.zero_add, Nat.reduceAdd]
                    split
                    · rename_i v4d endOff0 d s hTc
                      split
                      · split
                        · refine { hBase with tr0321Mem := fun k v4 s' d' hGet => ?_ }
                          rcases vidMapSet_mem_range hGet with hEq | hOld
                          · rcases Prod.mk.inj hEq with ⟨rfl, _⟩
                            exact hAllSub _ (hInv.trChunkMem firstId v4 0 endOff0 d s hTc)
                          · exact hBase.tr0321Mem k v4 s' d' hOld
                        · exact hBase
                      · exact hBase
                    · split
                      · rename_i vSrc c w s endOff0 hHw
                        split
                        · split
                          · let avail0 := inIds ++ st.revNodes.reverse.flatMap IRNode.outputIds
                            have hVSrcMem : vSrc ∈ avail0 :=
                              hInv.trHWChunkMem firstId vSrc c w s 0 endOff0 hHw
                            have hOutNotOrig : outId ∉ origAvail :=
                              hNdDisj outId (by simp [IRNode.outputIds, hOutL])
                            have hOutLt : outId < maxId :=
                              hNdLt outId (by simp [IRNode.outputIds, hOutL])
                            have hOutNotAvail0 : outId ∉ avail0 :=
                              fun hav => hOutNotOrig (hInv.ltMaxInOrig outId hav hOutLt)
                            let idNode : IRNode CoreOp := {
                              name := s!"{nd.name}_id"
                              op := .reshape #[1, c, w, s]
                              inputs := #[vSrc]
                              outputs := #[(outId, outTy)]
                            }
                            have hIdValid : NodesValid avail0 [idNode] :=
                              nodesValid_single (by simp [idNode, IRNode.outputIds])
                                (fun v hv hav => by
                                  simp [idNode, IRNode.outputIds] at hv; subst hv
                                  exact hOutNotAvail0 hav)
                                (fun v hv => by simp [idNode] at hv; subst hv; exact hVSrcMem)
                                (fun o ho d hd => by
                                  simp [idNode] at ho; subst ho
                                  exact hNdPos (outId, outTy) (by simp [hOutL]) d hd)
                            have hRevEq : (idNode :: st.revNodes).reverse = st.revNodes.reverse ++ [idNode] := by
                              simp
                            have hSub1 : ∀ v : Nat, v ∈ avail0 →
                                v ∈ inIds ++ (idNode :: st.revNodes).reverse.flatMap IRNode.outputIds := by
                              intro v hv
                              rw [hRevEq, List.flatMap_append, ← List.append_assoc]
                              exact List.mem_append_left _ hv
                            refine liftWFInv_extend hInv hRevEq (Nat.le_refl _) hIdValid ?_ ?_ hNdLt
                              (fun k vCF' s' d' hG => hSub1 _ (hInv.cfMem k vCF' s' d' hG))
                              (fun k v4 s' d' hG => hSub1 _ (hInv.tr0321Mem k v4 s' d' hG))
                              (fun k v4 off' endOff' d' s' hG => hSub1 _ (hInv.sliceMem k v4 off' endOff' d' s' hG))
                              (fun k v4 off' endOff' d' s' hG => hSub1 _ (hInv.trChunkMem k v4 off' endOff' d' s' hG))
                              (fun k vCF' s' f' off' a' b' hG => hSub1 _ (hInv.qkvViewMem k vCF' s' f' off' a' b' hG))
                              (fun k vSrc' c' w' s' hG => hSub1 _ (hInv.tr0132Mem k vSrc' c' w' s' hG))
                              (fun k vSrc' c' w' s' off' endOff' hG => hSub1 _ (hInv.sliceH2Mem k vSrc' c' w' s' off' endOff' hG))
                              (fun k vSrc' c' w' s' off' endOff' hG => hSub1 _ (hInv.trHWChunkMem k vSrc' c' w' s' off' endOff' hG))
                            · intro v hv
                              simp [IRNode.outputIds, hOutL] at hv; subst hv
                              simp [idNode, IRNode.outputIds]
                            · intro v hv
                              simp [idNode, IRNode.outputIds] at hv; subst hv
                              exact Or.inl (by simp [IRNode.outputIds, hOutL])
                          · exact hBase
                        · exact hBase
                      · exact hBase
    | reshape targetSh =>
      cases hInL : nd.inputs.toList with
      | nil => exact hBase
      | cons inId restIn =>
        cases restIn with
        | cons _ _ => exact hBase
        | nil =>
          cases hOutL : nd.outputs.toList with
          | nil => exact hBase
          | cons out0 restOut =>
            cases restOut with
            | cons _ _ => exact hBase
            | nil =>
              rcases out0 with ⟨outId, outTy⟩
              dsimp only
              have hAfterRshSt1 : ∀ (st1 : LayoutLiftState),
                  LiftWFInv inIds maxId (origAvail ++ nd.outputIds) st1 →
                  st1.revNodes = stBase.revNodes →
                  LiftWFInv inIds maxId (origAvail ++ nd.outputIds)
                    (match targetSh.toList, outTy.shape.toList with
                     | [1, s, a, b], [1, sO, aO, bO] =>
                       if outTy.dtype == DType.fp16 && s > 0 && a > 0 && b > 0 && sO == s && aO == a && bO == b then
                         match vidMapGet st.cfTwin inId with
                         | some (vCF, s', f) =>
                           if s' == s && f == a * b then
                             { st1 with qkvViewMap := vidMapSet st1.qkvViewMap outId (vCF, s, f, 0, a, b) }
                           else st1
                         | none =>
                           match vidMapGet st.qkvViewMap inId with
                           | some (vCF, s', f, off, a', b') =>
                             if s' == s && a' * b' == a * b then
                               { st1 with qkvViewMap := vidMapSet st1.qkvViewMap outId (vCF, s, f, off, a, b) }
                             else st1
                           | none => st1
                       else st1
                     | _, _ => st1) := by
                intro st1 hSt1Wf hSt1Rev
                split
                · split
                  · cases hCf : vidMapGet st.cfTwin inId with
                    | some cEntry =>
                      rcases cEntry with ⟨vCF, s', f⟩
                      dsimp only
                      split
                      · refine { hSt1Wf with qkvViewMem := fun k vCF' s'' f'' off'' a'' b'' hGet => ?_ }
                        rcases vidMapSet_mem_range hGet with hEq | hOld
                        · rcases Prod.mk.inj hEq with ⟨rfl, _⟩
                          rw [hSt1Rev]
                          exact hAllSub _ (hInv.cfMem inId vCF' s' f hCf)
                        · exact hSt1Wf.qkvViewMem k vCF' s'' f'' off'' a'' b'' hOld
                      · exact hSt1Wf
                    | none =>
                      dsimp only
                      cases hQv : vidMapGet st.qkvViewMap inId with
                      | none => exact hSt1Wf
                      | some qEntry =>
                        rcases qEntry with ⟨vCF, s', f, off, a', b'⟩
                        dsimp only
                        split
                        · refine { hSt1Wf with qkvViewMem := fun k vCF' s'' f'' off'' a'' b'' hGet => ?_ }
                          rcases vidMapSet_mem_range hGet with hEq | hOld
                          · rcases Prod.mk.inj hEq with ⟨rfl, _⟩
                            rw [hSt1Rev]
                            exact hAllSub _ (hInv.qkvViewMem inId vCF' s' f off a' b' hQv)
                          · exact hSt1Wf.qkvViewMem k vCF' s'' f'' off'' a'' b'' hOld
                        · exact hSt1Wf
                  · exact hSt1Wf
                · exact hSt1Wf
              apply hAfterRshSt1
              · cases hTr : vidMapGet st.tr0321Map inId with
                | none => exact hBase
                | some entry =>
                  rcases entry with ⟨v4, s, d⟩
                  dsimp only
                  split
                  · refine { hBase with cfMem := fun k vCF s' d' hGet => ?_ }
                    rcases vidMapSet_mem_range hGet with hEq | hOld
                    · rcases Prod.mk.inj hEq with ⟨rfl, _⟩
                      exact hAllSub _ (hInv.tr0321Mem inId vCF s d hTr)
                    · exact hBase.cfMem k vCF s' d' hOld
                  · exact hBase
              · cases hTr : vidMapGet st.tr0321Map inId with
                | none => rfl
                | some entry =>
                  rcases entry with ⟨v4, s, d⟩
                  dsimp only; split <;> rfl
    | elemUnary _ =>
      cases hInL : nd.inputs.toList with
      | nil => exact hBase
      | cons inId restIn =>
        cases restIn with
        | cons _ _ => exact hBase
        | nil =>
          cases hOutL : nd.outputs.toList with
          | nil => exact hBase
          | cons out0 restOut =>
            cases restOut with
            | cons _ _ => exact hBase
            | nil =>
              rcases out0 with ⟨outId, outTy⟩
              dsimp only
              split
              · cases hOSh : outTy.shape.toList with
                | nil => exact hBase
                | cons d0 r0 => cases d0 with
                  | zero => exact hBase
                  | succ d0' => cases d0' with
                    | succ _ => exact hBase
                    | zero => cases r0 with
                      | nil => exact hBase
                      | cons s r1 => cases r1 with
                        | nil => exact hBase
                        | cons d r2 => cases r2 with
                          | cons _ _ => exact hBase
                          | nil =>
                            cases hCf : vidMapGet st.cfTwin inId with
                            | none => exact hBase
                            | some entry =>
                              rcases entry with ⟨inCF, s', d'⟩
                              by_cases hCond : (s > 0 && d > 0 && s' == s && d' == d) = true
                              · simp only [hCond, ↓reduceIte]
                                simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
                                have hs : 0 < s := hCond.1.1.1
                                have hd : 0 < d := hCond.1.1.2
                                exact liftWFInv_add_fresh_node hBase rfl rfl
                                  (fun v hv => by simp at hv; subst hv; exact hAllSub _ (hInv.cfMem inId v s' d' hCf))
                                  (fun dim hdim => by simp at hdim; rcases hdim with rfl | rfl | rfl | rfl <;> omega)
                                  (fun k vCF s0 d0 hGet => by
                                    rcases vidMapSet_mem_range hGet with hEq | hOld
                                    · exact Or.inl (Prod.mk.inj hEq).1
                                    · exact Or.inr hOld)
                              · simp only [hCond]; exact hBase
              · exact hBase
    | lut _ =>
      cases hInL : nd.inputs.toList with
      | nil => exact hBase
      | cons inId restIn =>
        cases restIn with
        | cons _ _ => exact hBase
        | nil =>
          cases hOutL : nd.outputs.toList with
          | nil => exact hBase
          | cons out0 restOut =>
            cases restOut with
            | cons _ _ => exact hBase
            | nil =>
              rcases out0 with ⟨outId, outTy⟩
              dsimp only
              split
              · cases hOSh : outTy.shape.toList with
                | nil => exact hBase
                | cons d0 r0 => cases d0 with
                  | zero => exact hBase
                  | succ d0' => cases d0' with
                    | succ _ => exact hBase
                    | zero => cases r0 with
                      | nil => exact hBase
                      | cons s r1 => cases r1 with
                        | nil => exact hBase
                        | cons d r2 => cases r2 with
                          | cons _ _ => exact hBase
                          | nil =>
                            cases hCf : vidMapGet st.cfTwin inId with
                            | none => exact hBase
                            | some entry =>
                              rcases entry with ⟨inCF, s', d'⟩
                              by_cases hCond : (s > 0 && d > 0 && s' == s && d' == d) = true
                              · simp only [hCond, ↓reduceIte]
                                simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
                                have hs : 0 < s := hCond.1.1.1
                                have hd : 0 < d := hCond.1.1.2
                                exact liftWFInv_add_fresh_node hBase rfl rfl
                                  (fun v hv => by simp at hv; subst hv; exact hAllSub _ (hInv.cfMem inId v s' d' hCf))
                                  (fun dim hdim => by simp at hdim; rcases hdim with rfl | rfl | rfl | rfl <;> omega)
                                  (fun k vCF s0 d0 hGet => by
                                    rcases vidMapSet_mem_range hGet with hEq | hOld
                                    · exact Or.inl (Prod.mk.inj hEq).1
                                    · exact Or.inr hOld)
                              · simp only [hCond]; exact hBase
              · exact hBase
    | elemBinary bop =>
      cases hInL : nd.inputs.toList with
      | nil => exact hBase
      | cons aId restIn =>
        cases restIn with
        | nil => exact hBase
        | cons bId restIn2 =>
          cases restIn2 with
          | cons _ _ => exact hBase
          | nil =>
            cases hOutL : nd.outputs.toList with
            | nil => exact hBase
            | cons out0 restOut =>
              cases restOut with
              | cons _ _ => exact hBase
              | nil =>
                rcases out0 with ⟨outId, outTy⟩
                dsimp only
                split
                · cases hOSh : outTy.shape.toList with
                  | nil => exact hBase
                  | cons d0 r0 => cases d0 with
                    | zero => exact hBase
                    | succ d0' => cases d0' with
                      | succ _ => exact hBase
                      | zero => cases r0 with
                        | nil => exact hBase
                        | cons s r1 => cases r1 with
                          | nil => exact hBase
                          | cons d r2 => cases r2 with
                            | cons _ _ => exact hBase
                            | nil =>
                              by_cases hPosSD : (s > 0 && d > 0) = true
                              · simp only [hPosSD, ↓reduceIte]
                                simp only [Bool.and_eq_true, decide_eq_true_eq] at hPosSD
                                rcases hPosSD with ⟨hs, hd⟩
                                cases hCfA : vidMapGet st.cfTwin aId with
                                | some eA =>
                                  rcases eA with ⟨aCF, sA, dA⟩
                                  cases hCfB : vidMapGet st.cfTwin bId with
                                  | some eB =>
                                    rcases eB with ⟨bCF, sB, dB⟩
                                    dsimp only
                                    split
                                    · exact liftWFInv_add_fresh_node hBase rfl rfl
                                        (fun v hv => by
                                          simp at hv
                                          rcases hv with rfl | rfl
                                          · exact hAllSub _ (hInv.cfMem aId v sA dA hCfA)
                                          · exact hAllSub _ (hInv.cfMem bId v sB dB hCfB))
                                        (fun dim hdim => by simp at hdim; rcases hdim with rfl | rfl | rfl | rfl <;> omega)
                                        (fun k vCF s0 d0 hGet => by
                                          rcases vidMapSet_mem_range hGet with hEq | hOld
                                          · exact Or.inl (Prod.mk.inj hEq).1
                                          · exact Or.inr hOld)
                                    · exact hBase
                                  | none =>
                                    dsimp only
                                    split
                                    · cases hStB : vidMapGet st.staticMap bId with
                                      | none => exact hBase
                                      | some bInfo =>
                                        dsimp only
                                        cases hCls : classifyBinaryConstCF s d bInfo with
                                        | none => exact hBase
                                        | some clsRes =>
                                          rcases clsRes with ⟨kind, cSh, cBytes⟩
                                          dsimp only
                                          have ⟨_, _, hCPos⟩ := classifyBinaryConstCF_pos hCls
                                          exact liftWFInv_add_two_fresh_nodes hBase rfl rfl rfl rfl rfl
                                            (fun v hv => by
                                              simp at hv
                                              rcases hv with rfl | rfl
                                              · exact Or.inr (hAllSub _ (hInv.cfMem aId v sA dA hCfA))
                                              · exact Or.inl rfl)
                                            hCPos
                                            (fun dim hdim => by simp at hdim; rcases hdim with rfl | rfl | rfl | rfl <;> omega)
                                            (fun k vCF s0 d0 hGet => by
                                              rcases vidMapSet_mem_range hGet with hEq | hOld
                                              · exact Or.inl (Prod.mk.inj hEq).1
                                              · exact Or.inr hOld)
                                    · exact hBase
                                | none =>
                                  cases hCfB : vidMapGet st.cfTwin bId with
                                  | none => exact hBase
                                  | some eB =>
                                    rcases eB with ⟨bCF, sB, dB⟩
                                    dsimp only
                                    split
                                    · cases hStA : vidMapGet st.staticMap aId with
                                      | none => exact hBase
                                      | some aInfo =>
                                        dsimp only
                                        cases hCls : classifyBinaryConstCF s d aInfo with
                                        | none => exact hBase
                                        | some clsRes =>
                                          rcases clsRes with ⟨kind, cSh, cBytes⟩
                                          dsimp only
                                          have ⟨_, _, hCPos⟩ := classifyBinaryConstCF_pos hCls
                                          exact liftWFInv_add_two_fresh_nodes hBase rfl rfl rfl rfl rfl
                                            (fun v hv => by
                                              simp at hv
                                              rcases hv with rfl | rfl
                                              · exact Or.inl rfl
                                              · exact Or.inr (hAllSub _ (hInv.cfMem bId v sB dB hCfB)))
                                            hCPos
                                            (fun dim hdim => by simp at hdim; rcases hdim with rfl | rfl | rfl | rfl <;> omega)
                                            (fun k vCF s0 d0 hGet => by
                                              rcases vidMapSet_mem_range hGet with hEq | hOld
                                              · exact Or.inl (Prod.mk.inj hEq).1
                                              · exact Or.inr hOld)
                                    · exact hBase
                              · simp only [hPosSD]; exact hBase
                · exact hBase
    | _ => exact hBase

private theorem layoutLiftNodes_wf (wantsCF : Array Bool) {inIds : List Nat} {maxId : Nat} :
    ∀ (nodes : List (IRNode CoreOp)) (origAvail : List Nat) (st : LayoutLiftState),
      LiftWFInv inIds maxId origAvail st →
      (origAvail ++ nodes.flatMap IRNode.outputIds).Nodup →
      (∀ v : Nat, v ∈ nodes.flatMap IRNode.outputIds → v < maxId) →
      (∀ i (hi : i < nodes.length), ∀ v : Nat, v ∈ nodes[i].inputs.toList →
        v ∈ origAvail ++ (nodes.take i).flatMap IRNode.outputIds) →
      (∀ nd ∈ nodes, ∀ o ∈ nd.outputs.toList, ∀ d ∈ o.2.shape.toList, d > 0) →
      LiftWFInv inIds maxId (origAvail ++ nodes.flatMap IRNode.outputIds) (layoutLiftNodes wantsCF st nodes) := by
  intro nodes
  induction nodes with
  | nil =>
    intro origAvail st hInv _ _ _ _
    simpa [layoutLiftNodes] using hInv
  | cons nd rest ih =>
    intro origAvail st hInv hNodup hLt hDef hPos
    rw [List.flatMap_cons, ← List.append_assoc] at hNodup
    have hNdSplit := List.nodup_append.mp hNodup
    have hPreSplit := List.nodup_append.mp hNdSplit.1
    have hNdNodup : nd.outputIds.Nodup := hPreSplit.2.1
    have hNdDisj : ∀ v : Nat, v ∈ nd.outputIds → v ∉ origAvail :=
      fun v hv hO => hPreSplit.2.2 v hO v hv rfl
    have hNdLt : ∀ v : Nat, v ∈ nd.outputIds → v < maxId :=
      fun v hv => hLt v (List.mem_append_left _ hv)
    have hNdIn : ∀ v : Nat, v ∈ nd.inputs.toList → v ∈ origAvail := fun v hv => by
      simpa using hDef 0 (Nat.zero_lt_succ _) v (by simpa using hv)
    have hNdPos : ∀ o ∈ nd.outputs.toList, ∀ d ∈ o.2.shape.toList, d > 0 :=
      hPos nd (List.mem_cons_self ..)
    have hInv1 := layoutLiftStep_wf wantsCF hInv hNdNodup hNdDisj hNdLt hNdIn hNdPos
    have hRec := ih (origAvail ++ nd.outputIds) (layoutLiftStep wantsCF st nd) hInv1 hNodup
      (fun v hv => hLt v (List.mem_append_right _ hv))
      (fun i hi v hv => by
        simpa [List.take_succ_cons, List.flatMap_cons, List.append_assoc] using
          hDef (i + 1) (Nat.succ_lt_succ hi) v (by simpa using hv))
      (fun nd' hnd' => hPos nd' (List.mem_cons_of_mem _ hnd'))
    simpa [layoutLiftNodes, List.flatMap_cons, List.append_assoc] using hRec

private theorem wellFormed_layoutLiftRawWith (g : SSAGraph CoreOp) (wantsCF : Array Bool)
    (hwf : WellFormed g) : WellFormed (layoutLiftRawWith g wantsCF) := by
  let maxId := maxVidInGraph g
  have hInNodup : g.inputIds.Nodup := (List.nodup_append.mp hwf.uniqueIds).1
  have hAllLtMax : ∀ v : Nat, v ∈ g.allDefinedIds → v < maxId :=
    fun _ hv => maxVidInGraph_gt_of_mem_allDefinedIds g hv
  have hInit : LiftWFInv g.inputIds maxId g.inputIds {
      nextVid := maxId
      tyMap := initInputTypes maxId g.inputs.toList
      staticMap := Array.replicate maxId none
      cfTwin := Array.replicate maxId none
      tr0321Map := Array.replicate maxId none
      sliceC1Map := Array.replicate maxId none
      trChunkMap := Array.replicate maxId none
      qkvViewMap := Array.replicate maxId none
      tr0132Map := Array.replicate maxId none
      sliceH2Map := Array.replicate maxId none
      trHWChunkMap := Array.replicate maxId none
      revNodes := []
    } := {
      nextGe := Nat.le_refl _
      valid := nodesValid_nil _
      allLt := fun v hv => hAllLtMax v (List.mem_append_left _ (by simpa using hv))
      ltMaxInOrig := fun v hv _ => by simpa using hv
      origInAll := fun v hv => by simpa using hv
      cfMem := fun k _ _ _ h => by simp [vidMapGet] at h
      tr0321Mem := fun k _ _ _ h => by simp [vidMapGet] at h
      sliceMem := fun k _ _ _ _ _ h => by simp [vidMapGet] at h
      trChunkMem := fun k _ _ _ _ _ h => by simp [vidMapGet] at h
      qkvViewMem := fun k _ _ _ _ _ _ h => by simp [vidMapGet] at h
      tr0132Mem := fun k _ _ _ _ h => by simp [vidMapGet] at h
      sliceH2Mem := fun k _ _ _ _ _ _ h => by simp [vidMapGet] at h
      trHWChunkMem := fun k _ _ _ _ _ _ h => by simp [vidMapGet] at h
    }
  have hFinal := layoutLiftNodes_wf wantsCF g.nodes.toList g.inputIds _ hInit
    hwf.uniqueIds
    (fun v hv => hAllLtMax v (List.mem_append_right _ hv))
    (fun i hi v hv => hwf.defBeforeUse i (Array.length_toList ▸ hi) v hv)
    (fun nd hnd o ho d hd => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hnd
      have hi' : i < g.nodes.size := Array.length_toList ▸ hi
      exact hwf.nodeOutputsPositive i hi' o (by simpa [Array.getElem_toList] using ho) d hd)
  obtain ⟨hOutNodup, hOutDisj, hDef, hPos⟩ := hFinal.valid
  unfold layoutLiftRawWith
  refine {
    inputsDense := hwf.inputsDense
    inputsPositive := hwf.inputsPositive
    uniqueIds := ?_
    defBeforeUse := fun i hi v hv => ?_
    nodeOutputsPositive := fun i hi o ho d hd => ?_
    outputsValid := fun v hv => ?_
  }
  · unfold SSAGraph.allDefinedIds
    rw [List.nodup_append]
    exact ⟨hInNodup, hOutNodup, fun a ha b hb hab => hOutDisj b hb (hab ▸ ha)⟩
  · unfold SSAGraph.allDefinedIdsBefore
    simp only [List.size_toArray] at hi
    dsimp only [SSAGraph.inputIds, maxId] at hDef ⊢
    exact hDef i hi v (by simpa [List.getElem_toArray] using hv)
  · simp only [List.size_toArray] at hi
    have hMem : (layoutLiftNodes wantsCF _ g.nodes.toList).revNodes.reverse[i] ∈
        (layoutLiftNodes wantsCF _ g.nodes.toList).revNodes.reverse := List.getElem_mem hi
    exact hPos _ hMem o (by simpa [List.getElem_toArray] using ho) d hd
  · unfold SSAGraph.allDefinedIds
    exact hFinal.origInAll v (hwf.outputsValid v hv)

/-- `layoutLiftCore` preserves graph well-formedness (`WellFormed`). -/
theorem wellFormed_layoutLiftCore : PreservesWF layoutLiftCore := fun g hwf =>
  wellFormed_dce _ (wellFormed_layoutLiftRawWith g _ hwf)

/-- `layoutLiftCore` preserves the graph's input signature verbatim. -/
theorem layoutLiftCore_inputs (g : SSAGraph CoreOp) : (layoutLiftCore g).inputs = g.inputs := rfl

-- ============================================================================
-- 7. Exact 0-ULP Semantic Preservation (`layoutLiftCore_sound`)
-- ============================================================================

private def ValidLiftId (maxId : Nat) (origAvail : List Nat) (nextVid : Nat) (v : Nat) : Prop :=
  v < nextVid ∧ (v < maxId → v ∈ origAvail)

private theorem validLiftId_of_mem_orig {maxId : Nat} {origAvail : List Nat} {nextVid v : Nat}
    (hOrigLt : ∀ u : Nat, u ∈ origAvail → u < maxId) (hGe : maxId ≤ nextVid) (hv : v ∈ origAvail) :
    ValidLiftId maxId origAvail nextVid v :=
  ⟨Nat.lt_of_lt_of_le (hOrigLt v hv) hGe, fun _ => hv⟩

private theorem validLiftId_of_fresh {maxId : Nat} {origAvail : List Nat} {nextVid v : Nat}
    (hLo : maxId ≤ v) (hHi : v < nextVid) :
    ValidLiftId maxId origAvail nextVid v :=
  ⟨hHi, fun hlt => absurd (Nat.lt_of_lt_of_le hlt hLo) (Nat.lt_irrefl _)⟩

private theorem validLiftId_mono {maxId : Nat} {origAvail extra : List Nat} {nv1 nv2 v : Nat}
    (h : ValidLiftId maxId origAvail nv1 v) (hle : nv1 ≤ nv2) :
    ValidLiftId maxId (origAvail ++ extra) nv2 v :=
  ⟨Nat.lt_of_lt_of_le h.1 hle, fun hlt => List.mem_append_left _ (h.2 hlt)⟩

private theorem validLiftId_ne_new_orig {maxId : Nat} {origAvail : List Nat} {nextVid v o : Nat}
    (hv : ValidLiftId maxId origAvail nextVid v) (hoLt : o < maxId) (hoNot : o ∉ origAvail) :
    v ≠ o := by
  intro heq; subst heq; exact hoNot (hv.2 hoLt)

private theorem validLiftId_ne_fresh {maxId : Nat} {origAvail : List Nat} {nextVid v fv : Nat}
    (hv : ValidLiftId maxId origAvail nextVid v) (hfv : nextVid ≤ fv) :
    v ≠ fv := by
  have := hv.1; omega

private structure LiftSemInv (maxId : Nat) (origAvail : List Nat)
    (envOrig envLift : Env CoreQuantScalar) (st : LayoutLiftState) : Prop where
  nextGe : maxId ≤ st.nextVid
  origLt : ∀ v : Nat, v ∈ origAvail → v < maxId
  agreeOrig : ∀ v : Nat, v ∈ origAvail → envLift v = envOrig v
  tySound : ∀ (v : Nat) (ty : TensorType), vidMapGet st.tyMap v = some ty →
    v ∈ origAvail ∧ ∃ t, envLift v = some t ∧ t.shape = ty.shape.toList
  staticSound : ∀ (v : Nat) (info : StaticFp16Info), vidMapGet st.staticMap v = some info →
    v ∈ origAvail ∧ ∃ t, envLift v = some t ∧ StaticRel info.shape.toList info.bytes t
  cfSound : ∀ (v vCF s d : Nat), vidMapGet st.cfTwin v = some (vCF, s, d) →
    v ∈ origAvail ∧ ValidLiftId maxId origAvail st.nextVid vCF ∧
    ∃ tSD tCF, envLift v = some tSD ∧ envLift vCF = some tCF ∧ SDCFRel s d tSD tCF
  tr0321Sound : ∀ (v v4 s d : Nat), vidMapGet st.tr0321Map v = some (v4, s, d) →
    v ∈ origAvail ∧ ValidLiftId maxId origAvail st.nextVid v4 ∧
    ∃ t4 t4t, envLift v4 = some t4 ∧ envLift v = some t4t ∧ Tr0321Rel s d t4 t4t
  sliceSound : ∀ (v v4 off endOff d s : Nat), vidMapGet st.sliceC1Map v = some (v4, off, endOff, d, s) →
    v ∈ origAvail ∧ ValidLiftId maxId origAvail st.nextVid v4 ∧
    ∃ t4 tSl, envLift v4 = some t4 ∧ envLift v = some tSl ∧ SliceC1Rel off endOff d s t4 tSl
  trChunkSound : ∀ (v v4 off endOff d s : Nat), vidMapGet st.trChunkMap v = some (v4, off, endOff, d, s) →
    v ∈ origAvail ∧ ValidLiftId maxId origAvail st.nextVid v4 ∧
    ∃ t4 tTr, envLift v4 = some t4 ∧ envLift v = some tTr ∧ TrChunkRel off endOff d s t4 tTr
  qkvViewSound : ∀ (v vCF s f off a b : Nat), vidMapGet st.qkvViewMap v = some (vCF, s, f, off, a, b) →
    v ∈ origAvail ∧ ValidLiftId maxId origAvail st.nextVid vCF ∧
    ∃ tCF t4, envLift vCF = some tCF ∧ envLift v = some t4 ∧ QkvViewRel s f off a b tCF t4
  tr0132Sound : ∀ (v vSrc c w s : Nat), vidMapGet st.tr0132Map v = some (vSrc, c, w, s) →
    v ∈ origAvail ∧ ValidLiftId maxId origAvail st.nextVid vSrc ∧
    ∃ tSrc tTr, envLift vSrc = some tSrc ∧ envLift v = some tTr ∧ Tr0132Rel c w s tSrc tTr
  sliceH2Sound : ∀ (v vSrc c w s off endOff : Nat), vidMapGet st.sliceH2Map v = some (vSrc, c, w, s, off, endOff) →
    v ∈ origAvail ∧ ValidLiftId maxId origAvail st.nextVid vSrc ∧
    ∃ tSrc tSl, envLift vSrc = some tSrc ∧ envLift v = some tSl ∧ SliceH2Rel c w s off endOff tSrc tSl
  trHWChunkSound : ∀ (v vSrc c w s off endOff : Nat), vidMapGet st.trHWChunkMap v = some (vSrc, c, w, s, off, endOff) →
    v ∈ origAvail ∧ ValidLiftId maxId origAvail st.nextVid vSrc ∧
    ∃ tSrc tCh, envLift vSrc = some tSrc ∧ envLift v = some tCh ∧ TrHWChunkRel c w s off endOff tSrc tCh

private theorem shapesMatch_bindOutputs_mem {α : Type} (env : Env α)
    (outs : List (ValueId × TensorType)) (vals : List (TensorVal α))
    (hsm : shapesMatch outs vals = true) (hnd : (outs.map Prod.fst).Nodup) :
    ∀ v ty, (v, ty) ∈ outs → ∃ t, bindOutputs env outs vals v = some t ∧ t.shape = ty.shape.toList := by
  induction outs generalizing env vals with
  | nil => intro _ _ h; cases h
  | cons o rest ih =>
    rcases o with ⟨oid, oty⟩
    cases vals with
    | nil => simp [shapesMatch] at hsm
    | cons val vrest =>
      simp only [shapesMatch, Bool.and_eq_true, beq_iff_eq] at hsm
      simp only [List.map_cons, List.nodup_cons] at hnd
      intro v ty hv
      rcases List.mem_cons.mp hv with hEq | hMem
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        have hNotIn : ∀ p ∈ rest, p.1 ≠ v := fun p hp heq =>
          hnd.1 (List.mem_map.mpr ⟨p, hp, heq⟩)
        refine ⟨val, ?_, hsm.1⟩
        unfold bindOutputs
        rw [bindOutputs_not_mem (env.set v val) rest vrest v hNotIn]
        simp [Env.set]
      · exact ih (env.set oid val) vrest hsm.2 hnd.2 v ty hMem

private theorem recordNodeTypes_sound {origAvail : List Nat}
    {envLift : Env CoreQuantScalar} {tyMap : Array (Option TensorType)}
    {outs : List (ValueId × TensorType)} {vals : List (TensorVal CoreQuantScalar)}
    (hTyPrev : ∀ (v : Nat) (ty : TensorType), vidMapGet tyMap v = some ty →
      v ∈ origAvail ∧ ∃ t, envLift v = some t ∧ t.shape = ty.shape.toList)
    (hDisj : ∀ o ∈ outs, o.1 ∉ origAvail)
    (hSm : shapesMatch outs vals = true)
    (hNodup : (outs.map Prod.fst).Nodup) :
    ∀ (v : Nat) (ty : TensorType), vidMapGet (recordNodeTypes tyMap outs) v = some ty →
      v ∈ origAvail ++ outs.map Prod.fst ∧
      ∃ t, bindOutputs envLift outs vals v = some t ∧ t.shape = ty.shape.toList := by
  induction outs generalizing tyMap envLift vals origAvail with
  | nil =>
    intro v ty hGet
    cases vals with
    | nil =>
      obtain ⟨hMem, t, hEv, hSh⟩ := hTyPrev v ty hGet
      exact ⟨by simpa using hMem, t, hEv, hSh⟩
    | cons _ _ => simp [shapesMatch] at hSm
  | cons o rest ih =>
    rcases o with ⟨oid, oty⟩
    cases vals with
    | nil => simp [shapesMatch] at hSm
    | cons val vrest =>
      simp only [shapesMatch, Bool.and_eq_true, beq_iff_eq] at hSm
      simp only [List.map_cons, List.nodup_cons] at hNodup
      unfold recordNodeTypes bindOutputs
      have hStep : ∀ (v : Nat) (ty : TensorType), vidMapGet (vidMapSet tyMap oid oty) v = some ty →
          v ∈ origAvail ++ [oid] ∧ ∃ t, (envLift.set oid val) v = some t ∧ t.shape = ty.shape.toList := by
        intro v ty hGet
        by_cases heq : v = oid
        · subst heq
          by_cases hlt : v < tyMap.size
          · rw [vidMapGet_set_eq tyMap v oty hlt] at hGet
            obtain rfl := Option.some.inj hGet
            exact ⟨List.mem_append_right _ (List.mem_singleton.mpr rfl), val, by simp [Env.set], hSm.1⟩
          · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
        · rw [vidMapGet_set_ne tyMap oid v oty heq] at hGet
          obtain ⟨hMem, t, hEv, hSh⟩ := hTyPrev v ty hGet
          exact ⟨List.mem_append_left _ hMem, t, by simp [Env.set, heq, hEv], hSh⟩
      have hDisjRest : ∀ p ∈ rest, p.1 ∉ origAvail ++ [oid] := by
        intro p hp hm
        rcases List.mem_append.mp hm with hO | hS
        · exact hDisj p (List.mem_cons_of_mem _ hp) hO
        · simp only [List.mem_singleton] at hS
          exact hNodup.1 (List.mem_map.mpr ⟨p, hp, hS⟩)
      intro v ty hGet
      have hRec := ih (origAvail := origAvail ++ [oid]) hStep hDisjRest hSm.2 hNodup.2 v ty hGet
      simpa [List.append_assoc] using hRec

private theorem initInputTypes_sound {env : Env CoreQuantScalar} {maxId : Nat} :
    ∀ (ins : List (ValueId × String × TensorType)),
      inputShapesMatch env ins = true →
      (ins.map Prod.fst).Nodup →
      ∀ (v : Nat) (ty : TensorType), vidMapGet (initInputTypes maxId ins) v = some ty →
        v ∈ ins.map Prod.fst ∧ ∃ t, env v = some t ∧ t.shape = ty.shape.toList := by
  intro ins
  induction ins with
  | nil =>
    intro _ _ v ty hGet
    simp [initInputTypes, vidMapGet_replicate_none] at hGet
  | cons entry rest ih =>
    rcases entry with ⟨vid, nm, ty0⟩
    intro hMatch hNodup v ty hGet
    unfold inputShapesMatch at hMatch
    cases hv : env vid with
    | none => rw [hv] at hMatch; cases hMatch
    | some t0 =>
      rw [hv] at hMatch
      simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
      simp only [List.map_cons, List.nodup_cons] at hNodup
      unfold initInputTypes at hGet
      by_cases heq : v = vid
      · subst heq
        by_cases hlt : v < (initInputTypes maxId rest).size
        · rw [vidMapGet_set_eq _ v ty0 hlt] at hGet
          obtain rfl := Option.some.inj hGet
          exact ⟨List.mem_cons_self .., t0, hv, hMatch.1⟩
        · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
      · rw [vidMapGet_set_ne _ vid v ty0 heq] at hGet
        obtain ⟨hMem, t, hEv, hSh⟩ := ih hMatch.2 hNodup.2 v ty hGet
        exact ⟨List.mem_cons_of_mem _ hMem, t, hEv, hSh⟩

private theorem updateStaticMap_sound {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) {origAvail : List Nat}
    {envLift envLift1 : Env CoreQuantScalar} {staticMap : Array (Option StaticFp16Info)}
    {nd : IRNode CoreOp}
    (hStPrev : ∀ (v : Nat) (info : StaticFp16Info), vidMapGet staticMap v = some info →
      v ∈ origAvail ∧ ∃ t, envLift v = some t ∧ StaticRel info.shape.toList info.bytes t)
    (hNdDisj : ∀ v : Nat, v ∈ nd.outputIds → v ∉ origAvail)
    (hEv : evalNode sem envLift nd = some envLift1) :
    ∀ (v : Nat) (info : StaticFp16Info), vidMapGet (updateStaticMap staticMap nd) v = some info →
      v ∈ origAvail ++ nd.outputIds ∧ ∃ t, envLift1 v = some t ∧ StaticRel info.shape.toList info.bytes t := by
  obtain ⟨inVals, outVals, hLu, hOpEv, hSm, rfl⟩ := evalNode_some hEv
  have hOldPres : ∀ (v : Nat) (info : StaticFp16Info), vidMapGet staticMap v = some info →
      v ∈ origAvail ++ nd.outputIds ∧
      ∃ t, bindOutputs envLift nd.outputs.toList outVals v = some t ∧ StaticRel info.shape.toList info.bytes t := by
    intro v info hGet
    obtain ⟨hMem, t, hEvV, hRel⟩ := hStPrev v info hGet
    refine ⟨List.mem_append_left _ hMem, t, ?_, hRel⟩
    rw [bindOutputs_not_mem envLift nd.outputs.toList outVals v (fun o ho heq =>
      hNdDisj v (List.mem_map.mpr ⟨o, ho, heq⟩) hMem), hEvV]
  have hSetCase : ∀ (outId : ValueId) (outTy : TensorType) (newInfo : StaticFp16Info) (outT : TensorVal CoreQuantScalar),
      nd.outputs.toList = [(outId, outTy)] →
      outVals = [outT] →
      StaticRel newInfo.shape.toList newInfo.bytes outT →
      ∀ (v : Nat) (info : StaticFp16Info), vidMapGet (vidMapSet staticMap outId newInfo) v = some info →
        v ∈ origAvail ++ nd.outputIds ∧
        ∃ t, bindOutputs envLift nd.outputs.toList outVals v = some t ∧ StaticRel info.shape.toList info.bytes t := by
    intro outId outTy newInfo outT hOutL hOV hRel v info hGet
    by_cases heq : v = outId
    · subst heq
      by_cases hlt : v < staticMap.size
      · rw [vidMapGet_set_eq staticMap v newInfo hlt] at hGet
        obtain rfl := Option.some.inj hGet
        rw [hOutL, hOV]
        exact ⟨List.mem_append_right _ (by simp [IRNode.outputIds, hOutL]), outT, bindOutputs_single_self .., hRel⟩
      · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
    · rw [vidMapGet_set_ne staticMap outId v newInfo heq] at hGet
      exact hOldPres v info hGet
  unfold updateStaticMap
  split
  · rename_i bs outId outTy hOp hInL hOutL
    split
    · rename_i hCond
      simp only [Bool.and_eq_true, beq_iff_eq] at hCond
      rcases hCond with ⟨⟨hDt, hPos⟩, hSz⟩
      rw [hInL] at hLu; cases hLu
      rw [hOutL] at hOpEv hSm
      cases outVals with
      | nil => simp [shapesMatch] at hSm
      | cons outT restO =>
        cases restO with
        | cons _ _ => simp [shapesMatch] at hSm
        | nil =>
          rw [hOp] at hOpEv
          simp only [List.map_cons, List.map_nil] at hOpEv
          have hDtEq : outTy.dtype = .fp16 := by
            cases hd0 : outTy.dtype with | fp16 => rfl | _ => rw [hd0] at hDt; cases hDt
          have hRel := staticRel_of_const_fp16 hsem hDtEq hPos hSz hOpEv
          exact hSetCase outId outTy { shape := outTy.shape, bytes := bs } outT hOutL rfl hRel
    · exact hOldPres
  · rename_i c0 c1 outId outTy hOp hInL hOutL
    split
    · rename_i i0 i1 hG0 hG1
      split
      · rename_i r0 f0 r1 f1 rO fO hSh0 hSh1 hShO
        split
        · rename_i hCond
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
          rcases hCond with ⟨⟨⟨⟨⟨⟨⟨⟨_, hr0⟩, hr1⟩, hf0⟩, hf01⟩, hfO⟩, hrO⟩, _⟩, _⟩
          rcases hf01 with rfl; rcases hfO.symm with rfl; rcases hrO.symm with rfl
          obtain ⟨_, t0, ht0, hSt0⟩ := hStPrev c0 i0 hG0
          obtain ⟨_, t1, ht1, hSt1⟩ := hStPrev c1 i1 hG1
          rw [hSh0] at hSt0; rw [hSh1] at hSt1
          rw [hInL] at hLu; simp [lookupAll, ht0, ht1] at hLu; subst hLu
          rw [hOutL] at hOpEv hSm
          cases outVals with
          | nil => simp [shapesMatch] at hSm
          | cons outT restO =>
            cases restO with
            | cons _ _ => simp [shapesMatch] at hSm
            | nil =>
              simp only [List.map_cons, List.map_nil] at hOpEv
              rw [hOp, hsem.viewLaw.concat_law _ _ _ _ rfl] at hOpEv
              cases hCat : evalConcat 1 [t0, t1] with
              | none => rw [hCat] at hOpEv; cases hOpEv
              | some tO =>
                rw [hCat] at hOpEv; simp at hOpEv; subst hOpEv
                have hRel := staticRel_of_concat1 hr0 hr1 hf0 hSt0 hSt1 hCat
                exact hSetCase outId outTy { shape := #[1, r0 + r1, f0], bytes := i0.bytes ++ i1.bytes } tO hOutL rfl hRel
        · exact hOldPres
      · exact hOldPres
    · exact hOldPres
  · rename_i beg en stp srcId outId outTy hOp hInL hOutL
    split
    · rename_i srcInfo hGSrc
      split
      · rename_i fS fO hSrcSh hOSh
        split
        · rename_i hCond
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
          rcases hCond with ⟨⟨⟨⟨⟨⟨_, hfS⟩, hfO⟩, hBeg⟩, hEn⟩, hStp⟩, _⟩
          rcases hfO.symm with rfl; subst hBeg; subst hEn; subst hStp
          obtain ⟨_, tSrc, htSrc, hStSrc⟩ := hStPrev srcId srcInfo hGSrc
          rw [hSrcSh] at hStSrc
          rw [hInL] at hLu; simp [lookupAll, htSrc] at hLu; subst hLu
          rw [hOutL] at hOpEv hSm
          cases outVals with
          | nil => simp [shapesMatch] at hSm
          | cons outT restO =>
            cases restO with
            | cons _ _ => simp [shapesMatch] at hSm
            | nil =>
              simp only [List.map_cons, List.map_nil] at hOpEv
              rw [hOp, hsem.viewLaw.slice_law _ _ _ _ _ _ rfl] at hOpEv
              cases hSl : evalSlice #[0, 0, 0] #[1, 1, fS] #[1, 1, 1] tSrc with
              | none => rw [hSl] at hOpEv; cases hOpEv
              | some tO =>
                rw [hSl] at hOpEv; simp at hOpEv; subst hOpEv
                have hRel := staticRel_of_slice1 hfS hStSrc hSl
                exact hSetCase outId outTy { shape := #[1, 1, fS], bytes := srcInfo.bytes.extract 0 (2 * fS) } tO hOutL rfl hRel
        · exact hOldPres
      · exact hOldPres
    · exact hOldPres
  · exact hOldPres

private theorem lookupAll_congr_mem {α : Type} {env1 env2 : Env α} {ids : List ValueId}
    (h : ∀ v ∈ ids, env1 v = env2 v) :
    lookupAll env1 ids = lookupAll env2 ids := by
  induction ids with
  | nil => rfl
  | cons x rest ih =>
    simp only [lookupAll, h x (List.mem_cons_self ..), ih (fun v hv => h v (List.mem_cons_of_mem _ hv))]

private theorem shapesMatch_length {α : Type} :
    ∀ (os : List (ValueId × TensorType)) (vs : List (TensorVal α)),
      shapesMatch os vs = true → os.length = vs.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [shapesMatch] at h
  | _ :: _, [], h => by simp [shapesMatch] at h
  | _ :: os, _ :: vs, h => by
    simp only [shapesMatch, Bool.and_eq_true] at h
    exact congrArg Nat.succ (shapesMatch_length os vs h.2)

private theorem bindOutputs_mem_eq {α : Type} :
    ∀ (os : List (ValueId × TensorType)) (vs : List (TensorVal α)) (e1 e2 : Env α) (v : ValueId),
      os.length = vs.length → v ∈ os.map Prod.fst →
      bindOutputs e1 os vs v = bindOutputs e2 os vs v
  | [], _, _, _, _, _, hm => by cases hm
  | _ :: _, [], _, _, _, hlen, _ => by cases hlen
  | o :: rest, val :: vrest, e1, e2, v, hlen, hm => by
    unfold bindOutputs
    by_cases hRest : v ∈ rest.map Prod.fst
    · exact bindOutputs_mem_eq rest vrest (e1.set o.1 val) (e2.set o.1 val) v (Nat.succ.inj hlen) hRest
    · have hEqV : v = o.1 := by
        simp only [List.map_cons, List.mem_cons] at hm
        rcases hm with rfl | h2
        · rfl
        · exact absurd h2 hRest
      rw [hEqV]
      rw [bindOutputs_not_mem (e1.set o.1 val) rest vrest o.1 (fun p hp heq => hRest (List.mem_map.mpr ⟨p, hp, hEqV ▸ heq⟩)),
          bindOutputs_not_mem (e2.set o.1 val) rest vrest o.1 (fun p hp heq => hRest (List.mem_map.mpr ⟨p, hp, hEqV ▸ heq⟩))]
      simp [Env.set]

private theorem liftSemInv_keep_node {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) {maxId : Nat} {origAvail : List Nat}
    {envOrig envOrig1 envLift : Env CoreQuantScalar} {st : LayoutLiftState} {nd : IRNode CoreOp}
    (hInv : LiftSemInv maxId origAvail envOrig envLift st)
    (hNdNodup : nd.outputIds.Nodup)
    (hNdDisj : ∀ v : Nat, v ∈ nd.outputIds → v ∉ origAvail)
    (hNdLt : ∀ v : Nat, v ∈ nd.outputIds → v < maxId)
    (hNdIn : ∀ v : Nat, v ∈ nd.inputs.toList → v ∈ origAvail)
    (hEvOrig : evalNode sem envOrig nd = some envOrig1) :
    ∃ envLift1,
      evalNode sem envLift nd = some envLift1 ∧
      LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift1 {
        st with
        tyMap := recordNodeTypes st.tyMap nd.outputs.toList
        staticMap := updateStaticMap st.staticMap nd
        revNodes := nd :: st.revNodes
      } := by
  obtain ⟨inVals, outVals, hLu, hOpEv, hSm, rfl⟩ := evalNode_some hEvOrig
  have hLuLift : lookupAll envLift nd.inputs.toList = some inVals := by
    rw [lookupAll_congr_mem (fun v hv => hInv.agreeOrig v (hNdIn v hv))]; exact hLu
  have hEvLift : evalNode sem envLift nd = some (bindOutputs envLift nd.outputs.toList outVals) := by
    unfold evalNode
    rw [hLuLift]; dsimp only; rw [hOpEv]; dsimp only; rw [hSm]; rfl
  have hPresValid : ∀ v : Nat, ValidLiftId maxId origAvail st.nextVid v →
      bindOutputs envLift nd.outputs.toList outVals v = envLift v := by
    intro v hv
    exact bindOutputs_not_mem envLift nd.outputs.toList outVals v (fun o ho heq =>
      validLiftId_ne_new_orig hv (hNdLt o.1 (List.mem_map.mpr ⟨o, ho, rfl⟩))
        (hNdDisj o.1 (List.mem_map.mpr ⟨o, ho, rfl⟩)) heq.symm)
  have hPresOrig : ∀ v : Nat, v ∈ origAvail →
      bindOutputs envLift nd.outputs.toList outVals v = envLift v :=
    fun v hv => hPresValid v (validLiftId_of_mem_orig hInv.origLt hInv.nextGe hv)
  refine ⟨bindOutputs envLift nd.outputs.toList outVals, hEvLift, {
    nextGe := hInv.nextGe
    origLt := fun v hv => by
      rcases List.mem_append.mp hv with h1 | h2
      · exact hInv.origLt v h1
      · exact hNdLt v h2
    agreeOrig := fun v hv => by
      rcases List.mem_append.mp hv with hOld | hNew
      · rw [hPresOrig v hOld,
            bindOutputs_not_mem envOrig nd.outputs.toList outVals v (fun o ho heq =>
              hNdDisj o.1 (List.mem_map.mpr ⟨o, ho, rfl⟩) (heq ▸ hOld))]
        exact hInv.agreeOrig v hOld
      · exact bindOutputs_mem_eq nd.outputs.toList outVals envLift envOrig v (shapesMatch_length _ _ hSm) hNew
    tySound := recordNodeTypes_sound hInv.tySound
      (fun o ho => hNdDisj o.1 (List.mem_map.mpr ⟨o, ho, rfl⟩)) hSm hNdNodup
    staticSound := updateStaticMap_sound hsem hInv.staticSound hNdDisj hEvLift
    cfSound := fun v vCF s d hGet => by
      obtain ⟨hMem, hValCF, tSD, tCF, hEvSD, hEvCF, hRel⟩ := hInv.cfSound v vCF s d hGet
      exact ⟨List.mem_append_left _ hMem, validLiftId_mono hValCF (Nat.le_refl _),
        tSD, tCF, by rw [hPresOrig v hMem, hEvSD], by rw [hPresValid vCF hValCF, hEvCF], hRel⟩
    tr0321Sound := fun v v4 s d hGet => by
      obtain ⟨hMem, hVal4, t4, t4t, hEv4, hEvT, hRel⟩ := hInv.tr0321Sound v v4 s d hGet
      exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal4 (Nat.le_refl _),
        t4, t4t, by rw [hPresValid v4 hVal4, hEv4], by rw [hPresOrig v hMem, hEvT], hRel⟩
    sliceSound := fun v v4 off endOff d s hGet => by
      obtain ⟨hMem, hVal4, t4, tSl, hEv4, hEvSl, hRel⟩ := hInv.sliceSound v v4 off endOff d s hGet
      exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal4 (Nat.le_refl _),
        t4, tSl, by rw [hPresValid v4 hVal4, hEv4], by rw [hPresOrig v hMem, hEvSl], hRel⟩
    trChunkSound := fun v v4 off endOff d s hGet => by
      obtain ⟨hMem, hVal4, t4, tTr, hEv4, hEvTr, hRel⟩ := hInv.trChunkSound v v4 off endOff d s hGet
      exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal4 (Nat.le_refl _),
        t4, tTr, by rw [hPresValid v4 hVal4, hEv4], by rw [hPresOrig v hMem, hEvTr], hRel⟩
    qkvViewSound := fun v vCF s f off a b hGet => by
      obtain ⟨hMem, hValCF, tCF, t4, hEvCF, hEv4, hRel⟩ := hInv.qkvViewSound v vCF s f off a b hGet
      exact ⟨List.mem_append_left _ hMem, validLiftId_mono hValCF (Nat.le_refl _),
        tCF, t4, by rw [hPresValid vCF hValCF, hEvCF], by rw [hPresOrig v hMem, hEv4], hRel⟩
    tr0132Sound := fun v vSrc c w s hGet => by
      obtain ⟨hMem, hValSrc, tSrc, tTr, hEvSrc, hEvTr, hRel⟩ := hInv.tr0132Sound v vSrc c w s hGet
      exact ⟨List.mem_append_left _ hMem, validLiftId_mono hValSrc (Nat.le_refl _),
        tSrc, tTr, by rw [hPresValid vSrc hValSrc, hEvSrc], by rw [hPresOrig v hMem, hEvTr], hRel⟩
    sliceH2Sound := fun v vSrc c w s off endOff hGet => by
      obtain ⟨hMem, hValSrc, tSrc, tSl, hEvSrc, hEvSl, hRel⟩ := hInv.sliceH2Sound v vSrc c w s off endOff hGet
      exact ⟨List.mem_append_left _ hMem, validLiftId_mono hValSrc (Nat.le_refl _),
        tSrc, tSl, by rw [hPresValid vSrc hValSrc, hEvSrc], by rw [hPresOrig v hMem, hEvSl], hRel⟩
    trHWChunkSound := fun v vSrc c w s off endOff hGet => by
      obtain ⟨hMem, hValSrc, tSrc, tCh, hEvSrc, hEvCh, hRel⟩ := hInv.trHWChunkSound v vSrc c w s off endOff hGet
      exact ⟨List.mem_append_left _ hMem, validLiftId_mono hValSrc (Nat.le_refl _),
        tSrc, tCh, by rw [hPresValid vSrc hValSrc, hEvSrc], by rw [hPresOrig v hMem, hEvCh], hRel⟩
  }⟩

private theorem liftSemInv_add_fresh_cf {maxId : Nat} {origAvail : List Nat}
    {envOrig envLift envLift' : Env CoreQuantScalar} {st : LayoutLiftState}
    {outId : ValueId} {s d : Nat} {tSD tCF : TensorVal CoreQuantScalar}
    {newRev : List (IRNode CoreOp)} {nv' : Nat}
    (hInv : LiftSemInv maxId origAvail envOrig envLift st)
    (hNvLe : st.nextVid ≤ nv')
    (hPres : ∀ v : Nat, v < st.nextVid → envLift' v = envLift v)
    (hOutMem : outId ∈ origAvail)
    {cfVid : Nat} (hCfRange : maxId ≤ cfVid ∧ cfVid < nv')
    (hEvSD : envLift' outId = some tSD)
    (hEvCF : envLift' cfVid = some tCF)
    (hRel : SDCFRel s d tSD tCF) :
    LiftSemInv maxId origAvail envOrig envLift' {
      st with
      nextVid := nv'
      cfTwin := vidMapSet st.cfTwin outId (cfVid, s, d)
      revNodes := newRev
    } := by
  have hPresOrig : ∀ v : Nat, v ∈ origAvail → envLift' v = envLift v :=
    fun v hv => hPres v (Nat.lt_of_lt_of_le (hInv.origLt v hv) hInv.nextGe)
  have hPresVal : ∀ v : Nat, ValidLiftId maxId origAvail st.nextVid v → envLift' v = envLift v :=
    fun v hv => hPres v hv.1
  have hMono : ∀ v : Nat, ValidLiftId maxId origAvail st.nextVid v → ValidLiftId maxId origAvail nv' v :=
    fun v hv => ⟨Nat.lt_of_lt_of_le hv.1 hNvLe, hv.2⟩
  refine {
    nextGe := Nat.le_trans hInv.nextGe hNvLe
    origLt := hInv.origLt
    agreeOrig := fun v hv => (hPresOrig v hv).trans (hInv.agreeOrig v hv)
    tySound := fun v ty hGet => by
      obtain ⟨hMem, t, hEv, hSh⟩ := hInv.tySound v ty hGet
      exact ⟨hMem, t, (hPresOrig v hMem).trans hEv, hSh⟩
    staticSound := fun v info hGet => by
      obtain ⟨hMem, t, hEv, hRelS⟩ := hInv.staticSound v info hGet
      exact ⟨hMem, t, (hPresOrig v hMem).trans hEv, hRelS⟩
    cfSound := fun v vCF s' d' hGet => by
      by_cases heq : v = outId
      · subst heq
        by_cases hlt : v < st.cfTwin.size
        · rw [vidMapGet_set_eq st.cfTwin v (cfVid, s, d) hlt] at hGet
          have hTup := Option.some.inj hGet
          rcases Prod.mk.inj hTup with ⟨rfl, hT2⟩
          rcases Prod.mk.inj hT2 with ⟨rfl, rfl⟩
          exact ⟨hOutMem, validLiftId_of_fresh hCfRange.1 hCfRange.2, tSD, tCF, hEvSD, hEvCF, hRel⟩
        · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
      · rw [vidMapGet_set_ne st.cfTwin outId v (cfVid, s, d) heq] at hGet
        obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.cfSound v vCF s' d' hGet
        exact ⟨hMem, hMono vCF hVal, t1, t2, (hPresOrig v hMem).trans h1, (hPresVal vCF hVal).trans h2, hR⟩
    tr0321Sound := fun v v4 s' d' hGet => by
      obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.tr0321Sound v v4 s' d' hGet
      exact ⟨hMem, hMono v4 hVal, t1, t2, (hPresVal v4 hVal).trans h1, (hPresOrig v hMem).trans h2, hR⟩
    sliceSound := fun v v4 off endOff d' s' hGet => by
      obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.sliceSound v v4 off endOff d' s' hGet
      exact ⟨hMem, hMono v4 hVal, t1, t2, (hPresVal v4 hVal).trans h1, (hPresOrig v hMem).trans h2, hR⟩
    trChunkSound := fun v v4 off endOff d' s' hGet => by
      obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.trChunkSound v v4 off endOff d' s' hGet
      exact ⟨hMem, hMono v4 hVal, t1, t2, (hPresVal v4 hVal).trans h1, (hPresOrig v hMem).trans h2, hR⟩
    qkvViewSound := fun v vCF s' f' off' a' b' hGet => by
      obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.qkvViewSound v vCF s' f' off' a' b' hGet
      exact ⟨hMem, hMono vCF hVal, t1, t2, (hPresVal vCF hVal).trans h1, (hPresOrig v hMem).trans h2, hR⟩
    tr0132Sound := fun v vSrc c w s' hGet => by
      obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.tr0132Sound v vSrc c w s' hGet
      exact ⟨hMem, hMono vSrc hVal, t1, t2, (hPresVal vSrc hVal).trans h1, (hPresOrig v hMem).trans h2, hR⟩
    sliceH2Sound := fun v vSrc c w s' off endOff hGet => by
      obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.sliceH2Sound v vSrc c w s' off endOff hGet
      exact ⟨hMem, hMono vSrc hVal, t1, t2, (hPresVal vSrc hVal).trans h1, (hPresOrig v hMem).trans h2, hR⟩
    trHWChunkSound := fun v vSrc c w s' off endOff hGet => by
      obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.trHWChunkSound v vSrc c w s' off endOff hGet
      exact ⟨hMem, hMono vSrc hVal, t1, t2, (hPresVal vSrc hVal).trans h1, (hPresOrig v hMem).trans h2, hR⟩
  }

private theorem tensorType_eq_of_toList {ty : TensorType} {l : List Nat} {dt : DType}
    (hSh : ty.shape.toList = l) (hDt : ty.dtype = dt) :
    ty = { shape := l.toArray, dtype := dt } := by
  cases ty with | mk sh d =>
  dsimp only at hSh hDt
  subst hDt
  congr 1
  exact Array.toList_inj.mp (by simpa using hSh)

private theorem unliftFp16Tensors_liftFp16_single (x : TensorVal UInt16) :
    unliftFp16Tensors? [liftFp16Tensor x] = some [x] := by
  simp [unliftFp16Tensors?, unliftFp16Tensor_lift_self]

private theorem unliftFp16Tensors_liftFp16_pair (x1 x2 : TensorVal UInt16) :
    unliftFp16Tensors? [liftFp16Tensor x1, liftFp16Tensor x2] = some [x1, x2] := by
  simp [unliftFp16Tensors?, unliftFp16Tensor_lift_self]

private theorem sem_evalOp_const_fp16 {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) (bs : ByteArray) (sh : Array Nat)
    (hPos : ∀ d ∈ sh.toList, d > 0) (hSz : bs.size = 2 * shapeProd sh.toList) :
    sem.evalOp (.const (.fp16 bs)) [] [{ shape := sh, dtype := .fp16 }] =
      some [liftFp16Tensor {
        shape := sh.toList
        data := fun idx => (f16BytesToWords bs).getD idx.val 0x0000
      }] := by
  rw [hsem.nonLut _ _ _ (fun _ h => by cases h)]
  have hAllPos : ({ shape := sh, dtype := .fp16 } : TensorType).hasPositiveDims = true := by
    unfold TensorType.hasPositiveDims
    rw [← Array.all_toList]; exact List.all_eq_true.mpr (fun d hd => decide_eq_true (hPos d hd))
  unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute
  dsimp only
  rw [show unliftFp16Tensors? [] = some [] from rfl]
  dsimp only [coreFp16EvalCompute, constPayloadToF16Words?]
  simp only [hAllPos, hSz, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Option.map_some, List.map_cons, List.map_nil]

private theorem sem_evalOp_conv_1x1 {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) {aCF wT yCF : TensorVal UInt16} {outTy : TensorType}
    (hConv : evalCoreConvVal 1 1 1 1 #[0, 0, 0, 0] 1 .none aCF wT none outTy = some [yCF]) :
    sem.evalOp (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none)
      [liftFp16Tensor aCF, liftFp16Tensor wT] [outTy] = some [liftFp16Tensor yCF] := by
  rw [hsem.nonLut _ _ _ (fun _ h => by cases h)]
  unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute
  simp only [unliftFp16Tensor_lift_self, hConv, Bool.false_eq_true, ↓reduceIte,
    Option.map_some, List.map_cons, List.map_nil]

private theorem sem_evalOp_matmul_extract {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) {tA tB tY : TensorVal CoreQuantScalar} {outTy : TensorType}
    (hEv : sem.evalOp (.matmul false false 0x3c00) [tA, tB] [outTy] = some [tY]) :
    ∃ aF bF yF : TensorVal UInt16,
      tA = liftFp16Tensor aF ∧ tB = liftFp16Tensor bF ∧ tY = liftFp16Tensor yF ∧
      evalCoreMatmulVal false false 0x3c00 aF bF outTy = some [yF] := by
  rw [hsem.nonLut _ _ _ (fun _ h => by cases h)] at hEv
  unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute at hEv
  dsimp only at hEv
  cases hu : unliftFp16Tensors? [tA, tB] with
  | none => rw [hu] at hEv; cases hEv
  | some xs =>
    rw [hu] at hEv
    obtain ⟨aF, bF, rfl, htA, htB⟩ := unliftFp16Tensors_pair hu
    dsimp only [coreFp16EvalCompute] at hEv
    cases hm : evalCoreMatmulVal false false 0x3c00 aF bF outTy with
    | none => rw [hm] at hEv; cases hEv
    | some ys =>
      rw [hm] at hEv
      cases ys with
      | nil => simp at hEv
      | cons yF rest =>
        cases rest with
        | cons _ _ => simp at hEv
        | nil =>
          simp only [Option.map_some, List.map_cons, List.map_nil, Option.some.injEq,
            List.cons.injEq, and_true] at hEv
          exact ⟨aF, bF, yF, htA, htB, hEv.symm, hm⟩

private theorem sem_evalOp_elemUnary_extract {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) {uop : ElemUnaryOp} {tIn tOut : TensorVal CoreQuantScalar}
    {outTy : TensorType}
    (hEv : sem.evalOp (.elemUnary uop) [tIn] [outTy] = some [tOut]) :
    ∃ xF yF : TensorVal UInt16,
      tIn = liftFp16Tensor xF ∧ tOut = liftFp16Tensor yF ∧
      evalCoreUnaryVal uop xF outTy = some [yF] := by
  rw [hsem.nonLut _ _ _ (fun _ h => by cases h)] at hEv
  unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute at hEv
  dsimp only at hEv
  cases hu : unliftFp16Tensors? [tIn] with
  | none => rw [hu] at hEv; cases hEv
  | some xs =>
    rw [hu] at hEv
    obtain ⟨xF, rfl, htIn⟩ := unliftFp16Tensors_single hu
    dsimp only [coreFp16EvalCompute] at hEv
    cases hm : evalCoreUnaryVal uop xF outTy with
    | none => rw [hm] at hEv; cases hEv
    | some ys =>
      rw [hm] at hEv
      cases ys with
      | nil => simp at hEv
      | cons yF rest =>
        cases rest with
        | cons _ _ => simp at hEv
        | nil =>
          simp only [Option.map_some, List.map_cons, List.map_nil, Option.some.injEq,
            List.cons.injEq, and_true] at hEv
          exact ⟨xF, yF, htIn, hEv.symm, hm⟩

private theorem sem_evalOp_elemUnary_mk {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) {uop : ElemUnaryOp} {xF yF : TensorVal UInt16} {outTy : TensorType}
    (hU : evalCoreUnaryVal uop xF outTy = some [yF]) :
    sem.evalOp (.elemUnary uop) [liftFp16Tensor xF] [outTy] = some [liftFp16Tensor yF] := by
  rw [hsem.nonLut _ _ _ (fun _ h => by cases h)]
  unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute
  dsimp only
  rw [unliftFp16Tensors_liftFp16_single]
  dsimp only [coreFp16EvalCompute]
  rw [hU]; rfl

private theorem sem_evalOp_elemBinary_extract {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) {bop : ElemBinaryOp} {tA tB tOut : TensorVal CoreQuantScalar}
    {outTy : TensorType}
    (hEv : sem.evalOp (.elemBinary bop) [tA, tB] [outTy] = some [tOut]) :
    ∃ aF bF yF : TensorVal UInt16,
      tA = liftFp16Tensor aF ∧ tB = liftFp16Tensor bF ∧ tOut = liftFp16Tensor yF ∧
      evalCoreBinaryVal bop aF bF outTy = some [yF] := by
  rw [hsem.nonLut _ _ _ (fun _ h => by cases h)] at hEv
  unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute at hEv
  dsimp only at hEv
  cases hu : unliftFp16Tensors? [tA, tB] with
  | none => rw [hu] at hEv; cases hEv
  | some xs =>
    rw [hu] at hEv
    obtain ⟨aF, bF, rfl, htA, htB⟩ := unliftFp16Tensors_pair hu
    dsimp only [coreFp16EvalCompute] at hEv
    cases hm : evalCoreBinaryVal bop aF bF outTy with
    | none => rw [hm] at hEv; cases hEv
    | some ys =>
      rw [hm] at hEv
      cases ys with
      | nil => simp at hEv
      | cons yF rest =>
        cases rest with
        | cons _ _ => simp at hEv
        | nil =>
          simp only [Option.map_some, List.map_cons, List.map_nil, Option.some.injEq,
            List.cons.injEq, and_true] at hEv
          exact ⟨aF, bF, yF, htA, htB, hEv.symm, hm⟩

private theorem sem_evalOp_elemBinary_mk {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) {bop : ElemBinaryOp} {aF bF yF : TensorVal UInt16}
    {outTy : TensorType}
    (hB : evalCoreBinaryVal bop aF bF outTy = some [yF]) :
    sem.evalOp (.elemBinary bop) [liftFp16Tensor aF, liftFp16Tensor bF] [outTy] =
      some [liftFp16Tensor yF] := by
  rw [hsem.nonLut _ _ _ (fun _ h => by cases h)]
  unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute
  dsimp only
  rw [unliftFp16Tensors_liftFp16_pair]
  dsimp only [coreFp16EvalCompute]
  rw [hB]; rfl

private theorem sem_evalOp_lut_extract_fp16 {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) {act : Vane.Lut.NeActSpec} {tIn tOut : TensorVal CoreQuantScalar}
    {outTy : TensorType}
    (hEv : sem.evalOp (.lut act) [tIn] [outTy] = some [tOut]) :
    ∃ xF : TensorVal UInt16, tIn = liftFp16Tensor xF := by
  obtain ⟨insF, hu⟩ := hsem.lutUnlift act [tIn] [outTy] [tOut] hEv
  obtain ⟨xF, _, htIn⟩ := unliftFp16Tensors_single hu
  exact ⟨xF, htIn⟩

private theorem evalNode_single_extract {sem : OpSemantics CoreOp CoreQuantScalar}
    {env env1 : Env CoreQuantScalar} {nd : IRNode CoreOp}
    {outId : ValueId} {outTy : TensorType}
    (hOutL : nd.outputs.toList = [(outId, outTy)])
    (hEv : evalNode sem env nd = some env1) :
    ∃ inVals outVal,
      lookupAll env nd.inputs.toList = some inVals ∧
      sem.evalOp nd.op inVals [outTy] = some [outVal] ∧
      outVal.shape = outTy.shape.toList ∧
      env1 = bindOutputs env [(outId, outTy)] [outVal] := by
  obtain ⟨inVals, outVals, hLu, hOpEv, hSm, rfl⟩ := evalNode_some hEv
  rw [hOutL] at hOpEv hSm
  cases outVals with
  | nil => simp [shapesMatch] at hSm
  | cons outVal restO =>
    cases restO with
    | cons _ _ => simp [shapesMatch] at hSm
    | nil =>
      simp only [shapesMatch, Bool.and_true, beq_iff_eq] at hSm
      simp only [List.map_cons, List.map_nil] at hOpEv
      exact ⟨inVals, outVal, hLu, hOpEv, hSm, by rw [hOutL]⟩

private theorem layoutLiftStep_sound {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) (wantsCF : Array Bool) {maxId : Nat} {origAvail : List Nat}
    {envOrig envOrig1 envLift : Env CoreQuantScalar} {st : LayoutLiftState} {nd : IRNode CoreOp}
    (hInv : LiftSemInv maxId origAvail envOrig envLift st)
    (hNdNodup : nd.outputIds.Nodup)
    (hNdDisj : ∀ v : Nat, v ∈ nd.outputIds → v ∉ origAvail)
    (hNdLt : ∀ v : Nat, v ∈ nd.outputIds → v < maxId)
    (hNdIn : ∀ v : Nat, v ∈ nd.inputs.toList → v ∈ origAvail)
    (hEvOrig : evalNode sem envOrig nd = some envOrig1) :
    let st' := layoutLiftStep wantsCF st nd
    ∃ newNds envLift',
      st'.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
      evalNodes sem envLift newNds = some envLift' ∧
      LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift' st' := by
  dsimp only
  unfold layoutLiftStep
  cases hMatch : matchLiftableMatmul st.tyMap st.staticMap nd with
  | some tup =>
    rcases tup with ⟨aId, outId, s, d, f, bBytes⟩
    obtain ⟨bId, aTy, bInfo, outTy, hOp, hInL, hOutL, hOutDt, hOSh, hATy, _, hASh,
            hBInfo, hBSh, hBBytesEq, hs, hd, hf, hBSize⟩ := matchLiftableMatmul_spec hMatch
    rcases hBBytesEq with rfl
    have hOutIds : nd.outputIds = [outId] := by simp [IRNode.outputIds, hOutL]
    have hOutDisj : outId ∉ origAvail := hNdDisj outId (by simp [hOutIds])
    have hOutLt : outId < maxId := hNdLt outId (by simp [hOutIds])
    have hAMem : aId ∈ origAvail := hNdIn aId (by simp [hInL])
    have hBMem : bId ∈ origAvail := hNdIn bId (by simp [hInL])
    have hALt : aId < maxId := hInv.origLt aId hAMem
    have hOutTyEq : outTy = { shape := #[1, s, f], dtype := .fp16 } :=
      tensorType_eq_of_toList hOSh hOutDt
    obtain ⟨inVals, tY, hLuOrig, hOpEv, hYSh, hEnvOrig1⟩ := evalNode_single_extract hOutL hEvOrig
    rw [hInL] at hLuOrig
    cases hAEvO : envOrig aId with
    | none => simp [lookupAll, hAEvO] at hLuOrig
    | some tA =>
      cases hBEvO : envOrig bId with
      | none => simp [lookupAll, hAEvO, hBEvO] at hLuOrig
      | some tB =>
        simp [lookupAll, hAEvO, hBEvO] at hLuOrig
        rcases hLuOrig with rfl
        have hAEvL : envLift aId = some tA := (hInv.agreeOrig aId hAMem).trans hAEvO
        have hBEvL : envLift bId = some tB := (hInv.agreeOrig bId hBMem).trans hBEvO
        obtain ⟨_, tA', hAEvL', hATSh⟩ := hInv.tySound aId aTy hATy
        have htAEq : tA' = tA := some_eq_of_eq_some hAEvL' hAEvL
        rcases htAEq with rfl
        obtain ⟨_, tB', hBEvL', hStB⟩ := hInv.staticSound bId bInfo hBInfo
        have htBEq : tB' = tB := some_eq_of_eq_some hBEvL' hBEvL
        rcases htBEq with rfl
        rw [hOp, hOutTyEq] at hOpEv
        obtain ⟨aF, bF, yF, htA, htB, htY, hMm⟩ := sem_evalOp_matmul_extract hsem hOpEv
        rcases htA with rfl; rcases htB with rfl; rcases htY with rfl
        have hAFSh : (liftFp16Tensor aF).shape = [1, s, d] := hATSh.trans hASh
        have hBFSh : bF.shape = [1, d, f] := by
          have h1 : bF.shape = bInfo.shape.toList := hStB.2.1
          rw [h1]; exact hBSh
        have hBData : ∀ (di fi : Nat) (_hdi : di < d) (_hfi : fi < f)
            (hi : di * f + fi < shapeProd bF.shape),
            bF.data ⟨di * f + fi, hi⟩ = (f16BytesToWords bInfo.bytes).getD (di * f + fi) 0x0000 := by
          intro di fi _ _ hi
          exact CoreQuantScalar.fp16.inj (hStB.2.2.2 ⟨di * f + fi, hi⟩)
        have hStaticUnch : updateStaticMap st.staticMap nd = st.staticMap := by
          unfold updateStaticMap
          rw [hOp]
        have hAfterIn : ∀ (nv1 aCFUse : Nat) (inNds : List (IRNode CoreOp))
            (env1 : Env CoreQuantScalar) (tACF : TensorVal CoreQuantScalar),
            st.nextVid ≤ nv1 →
            ValidLiftId maxId origAvail nv1 aCFUse →
            evalNodes sem envLift inNds = some env1 →
            (∀ v : Nat, v < st.nextVid → env1 v = envLift v) →
            env1 aCFUse = some tACF →
            SDCFRel s d (liftFp16Tensor aF) tACF →
            let wVid := nv1
            let y4Vid := nv1 + 1
            let wNode : IRNode CoreOp := {
              name := s!"{nd.name}_w"
              op := .const (.fp16 (transposeFp162D bInfo.bytes d f))
              inputs := #[]
              outputs := #[(wVid, { shape := #[f, d, 1, 1], dtype := .fp16 })]
            }
            let convNode : IRNode CoreOp := {
              name := s!"{nd.name}_conv"
              op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none
              inputs := #[aCFUse, wVid]
              outputs := #[(y4Vid, { shape := #[1, f, 1, s], dtype := .fp16 })]
            }
            let outRes := emitCFTo3D nd.name y4Vid f s outId (nv1 + 2)
            let emitted := inNds ++ [wNode, convNode] ++ outRes.2
            let st' : LayoutLiftState := {
              st with
              nextVid := outRes.1
              tyMap := recordNodeTypes st.tyMap nd.outputs.toList
              staticMap := updateStaticMap st.staticMap nd
              cfTwin := vidMapSet st.cfTwin outId (y4Vid, s, f)
              revNodes := emitted.reverse ++ st.revNodes
            }
            ∃ newNds envLift',
              st'.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
              evalNodes sem envLift newNds = some envLift' ∧
              LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift' st' := by
          intro nv1 aCFUse inNds env1 tACF hNv1Ge hValCF hEvIn hPresIn hEnv1CF hRelA
          dsimp only
          obtain ⟨aCFF, rfl⟩ := sdcfRel_right_liftFp16 hRelA
          let wT : TensorVal UInt16 := {
            shape := [f, d, 1, 1]
            data := fun idx => (f16BytesToWords (transposeFp162D bInfo.bytes d f)).getD idx.val 0x0000
          }
          have hWSz : (transposeFp162D bInfo.bytes d f).size = 2 * shapeProd (#[f, d, 1, 1] : Array Nat).toList := by
            rw [transposeFp162D_size bInfo.bytes d f hd hf hBSize]; simp [shapeProd]
          have hWPos : ∀ dim ∈ (#[f, d, 1, 1] : Array Nat).toList, dim > 0 := by
            intro dim hdim; simp at hdim; rcases hdim with rfl | rfl | rfl | rfl <;> omega
          let wNode : IRNode CoreOp := {
            name := s!"{nd.name}_w"
            op := .const (.fp16 (transposeFp162D bInfo.bytes d f))
            inputs := #[]
            outputs := #[(nv1, { shape := #[f, d, 1, 1], dtype := .fp16 })]
          }
          let envW := bindOutputs env1 [(nv1, { shape := #[f, d, 1, 1], dtype := .fp16 })] [liftFp16Tensor wT]
          have hEvW : evalNode sem env1 wNode = some envW :=
            evalNode_single (inVals := []) rfl rfl (sem_evalOp_const_fp16 hsem _ _ hWPos hWSz) rfl
          obtain ⟨yCF, hConv, hRelY⟩ := evalCoreMatmul_to_conv1x1 hs hd hf hRelA hBSize hBData hBFSh hMm
          let convNode : IRNode CoreOp := {
            name := s!"{nd.name}_conv"
            op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none
            inputs := #[aCFUse, nv1]
            outputs := #[(nv1 + 1, { shape := #[1, f, 1, s], dtype := .fp16 })]
          }
          let envC := bindOutputs envW [(nv1 + 1, { shape := #[1, f, 1, s], dtype := .fp16 })] [liftFp16Tensor yCF]
          have hACFNeW : aCFUse ≠ nv1 := by have := hValCF.1; omega
          have hEnvW_CF : envW aCFUse = some (liftFp16Tensor aCFF) := by
            dsimp only [envW]; rw [bindOutputs_single_ne _ nv1 _ _ hACFNeW]; exact hEnv1CF
          have hEnvW_W : envW nv1 = some (liftFp16Tensor wT) := bindOutputs_single_self ..
          have hEvC : evalNode sem envW convNode = some envC :=
            evalNode_single (inVals := [liftFp16Tensor aCFF, liftFp16Tensor wT]) rfl
              (by dsimp only [convNode]; simp [lookupAll, hEnvW_CF, hEnvW_W])
              (sem_evalOp_conv_1x1 hsem hConv) hRelY.2.2.2.1
          have hEnvC_Y4 : envC (nv1 + 1) = some (liftFp16Tensor yCF) := bindOutputs_single_self ..
          have hOutLtNv1 : (outId : Nat) < nv1 := Nat.lt_of_lt_of_le hOutLt (Nat.le_trans hInv.nextGe hNv1Ge)
          have hOutEv := emitCFTo3D_eval hsem nd.name (nv1 + 1) f s outId (nv1 + 2) envC hf hs
            hRelY.2.2.2.1 (by omega) hEnvC_Y4
          have hOutWf := emitCFTo3D_wf nd.name (nv1 + 1) f s outId (nv1 + 2) [nv1 + 1] hf hs
            (fun u hu => by simp at hu; subst hu; omega) (List.mem_singleton.mpr rfl)
            (fun hm => by simp at hm; exact Nat.ne_of_lt (Nat.lt_trans hOutLtNv1 (Nat.lt_succ_self nv1)) hm)
            (Nat.lt_trans hOutLtNv1 (by omega))
          cases hOutEq : emitCFTo3D nd.name (nv1 + 1) f s outId (nv1 + 2) with
          | mk nv2 outNds =>
          rw [hOutEq] at hOutEv hOutWf
          dsimp only at hOutEv hOutWf ⊢
          obtain ⟨env2, tOut, hEvOut, hPresOut, hEnv2Out, hRelOut⟩ := hOutEv
          have hNv2Ge : nv1 + 2 ≤ nv2 := hOutWf.1
          have htOutEq : tOut = liftFp16Tensor yF := sdcfRel_left_unique hRelOut hRelY
          rcases htOutEq with rfl
          have hPresPre : ∀ v : Nat, v < st.nextVid → v ≠ outId → env2 v = envLift v := by
            intro v hlt hne
            have h1 : env2 v = envC v := hPresOut v (Or.inl (by omega)) hne
            have h2 : envC v = envW v := bindOutputs_single_ne envW (nv1 + 1) _ _ (by omega)
            have h3 : envW v = env1 v := bindOutputs_single_ne env1 nv1 _ _ (by omega)
            exact h1.trans (h2.trans (h3.trans (hPresIn v hlt)))
          have hPresOrig : ∀ v : Nat, v ∈ origAvail → env2 v = envLift v := fun v hv =>
            hPresPre v (Nat.lt_of_lt_of_le (hInv.origLt v hv) hInv.nextGe) (fun h => hOutDisj (h ▸ hv))
          have hPresVal : ∀ v : Nat, ValidLiftId maxId origAvail st.nextVid v → env2 v = envLift v :=
            fun v hv => hPresPre v hv.1 (validLiftId_ne_new_orig hv hOutLt hOutDisj)
          have hEnv2Y4 : env2 (nv1 + 1) = some (liftFp16Tensor yCF) := by
            have hNe : nv1 + 1 ≠ outId := Nat.ne_of_gt (Nat.lt_trans hOutLtNv1 (Nat.lt_succ_self nv1))
            rw [hPresOut (nv1 + 1) (Or.inl (by omega)) hNe, hEnvC_Y4]
          have hEvalEmitted : evalNodes sem envLift (inNds ++ [wNode, convNode] ++ outNds) = some env2 := by
            rw [evalNodes_append, evalNodes_append, hEvIn]
            simp only [evalNodes, hEvW, hEvC, hEvOut]
          refine ⟨inNds ++ [wNode, convNode] ++ outNds, env2, ?_, hEvalEmitted, {
            nextGe := by dsimp only; have := hInv.nextGe; omega
            origLt := fun v hv => by
              rw [hOutIds] at hv
              rcases List.mem_append.mp hv with h1 | h2
              · exact hInv.origLt v h1
              · simp at h2; subst h2; exact hOutLt
            agreeOrig := fun v hv => by
              rw [hOutIds] at hv
              rcases List.mem_append.mp hv with hOld | hNew
              · have hNe : v ≠ outId := fun h => hOutDisj (h ▸ hOld)
                rw [hPresOrig v hOld, hEnvOrig1, bindOutputs_single_ne envOrig outId _ _ hNe]
                exact hInv.agreeOrig v hOld
              · simp at hNew; subst hNew
                rw [hEnv2Out, hEnvOrig1, bindOutputs_single_self]
            tySound := fun v ty hGet => by
              rw [hOutL] at hGet
              simp only [recordNodeTypes] at hGet
              by_cases heq : v = outId
              · subst heq
                by_cases hlt : v < st.tyMap.size
                · rw [vidMapGet_set_eq st.tyMap v outTy hlt] at hGet
                  obtain rfl := Option.some.inj hGet
                  exact ⟨by rw [hOutIds]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl),
                    liftFp16Tensor yF, hEnv2Out, hYSh⟩
                · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
              · rw [vidMapGet_set_ne st.tyMap outId v outTy heq] at hGet
                obtain ⟨hMem, t, hEv, hSh⟩ := hInv.tySound v ty hGet
                exact ⟨List.mem_append_left _ hMem, t, (hPresOrig v hMem).trans hEv, hSh⟩
            staticSound := fun v info hGet => by
              rw [hStaticUnch] at hGet
              obtain ⟨hMem, t, hEv, hRelS⟩ := hInv.staticSound v info hGet
              exact ⟨List.mem_append_left _ hMem, t, (hPresOrig v hMem).trans hEv, hRelS⟩
            cfSound := fun v vCF s' d' hGet => by
              by_cases heq : v = outId
              · subst heq
                by_cases hlt : v < st.cfTwin.size
                · rw [vidMapGet_set_eq st.cfTwin v (nv1 + 1, s, f) hlt] at hGet
                  have hTup := Option.some.inj hGet
                  rcases Prod.mk.inj hTup with ⟨rfl, hT2⟩
                  rcases Prod.mk.inj hT2 with ⟨rfl, rfl⟩
                  exact ⟨by rw [hOutIds]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl),
                    validLiftId_of_fresh (by have := hInv.nextGe; omega) (by dsimp only; omega),
                    liftFp16Tensor yF, liftFp16Tensor yCF, hEnv2Out, hEnv2Y4, hRelY⟩
                · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
              · rw [vidMapGet_set_ne st.cfTwin outId v (nv1 + 1, s, f) heq] at hGet
                obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.cfSound v vCF s' d' hGet
                exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal (by dsimp only; omega),
                  t1, t2, (hPresOrig v hMem).trans h1, (hPresVal vCF hVal).trans h2, hR⟩
            tr0321Sound := fun v v4 s' d' hGet => by
              obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.tr0321Sound v v4 s' d' hGet
              exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal (by dsimp only; omega),
                t1, t2, (hPresVal v4 hVal).trans h1, (hPresOrig v hMem).trans h2, hR⟩
            sliceSound := fun v v4 off endOff d' s' hGet => by
              obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.sliceSound v v4 off endOff d' s' hGet
              exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal (by dsimp only; omega),
                t1, t2, (hPresVal v4 hVal).trans h1, (hPresOrig v hMem).trans h2, hR⟩
            trChunkSound := fun v v4 off endOff d' s' hGet => by
              obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.trChunkSound v v4 off endOff d' s' hGet
              exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal (by dsimp only; omega),
                t1, t2, (hPresVal v4 hVal).trans h1, (hPresOrig v hMem).trans h2, hR⟩
            qkvViewSound := fun v vCF s' f' off' a' b' hGet => by
              obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.qkvViewSound v vCF s' f' off' a' b' hGet
              exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal (by dsimp only; omega),
                t1, t2, (hPresVal vCF hVal).trans h1, (hPresOrig v hMem).trans h2, hR⟩
            tr0132Sound := fun v vSrc c w s' hGet => by
              obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.tr0132Sound v vSrc c w s' hGet
              exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal (by dsimp only; omega),
                t1, t2, (hPresVal vSrc hVal).trans h1, (hPresOrig v hMem).trans h2, hR⟩
            sliceH2Sound := fun v vSrc c w s' off endOff hGet => by
              obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.sliceH2Sound v vSrc c w s' off endOff hGet
              exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal (by dsimp only; omega),
                t1, t2, (hPresVal vSrc hVal).trans h1, (hPresOrig v hMem).trans h2, hR⟩
            trHWChunkSound := fun v vSrc c w s' off endOff hGet => by
              obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.trHWChunkSound v vSrc c w s' off endOff hGet
              exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal (by dsimp only; omega),
                t1, t2, (hPresVal vSrc hVal).trans h1, (hPresOrig v hMem).trans h2, hR⟩
          }⟩
          · simp [List.reverse_append, List.append_assoc, wNode, convNode]
        have hEmitInCase :
            let inRes := emit3DToCF nd.name aId s d st.nextVid
            let wVid := inRes.1
            let y4Vid := inRes.1 + 1
            let wNode : IRNode CoreOp := {
              name := s!"{nd.name}_w"
              op := .const (.fp16 (transposeFp162D bInfo.bytes d f))
              inputs := #[]
              outputs := #[(wVid, { shape := #[f, d, 1, 1], dtype := .fp16 })]
            }
            let convNode : IRNode CoreOp := {
              name := s!"{nd.name}_conv"
              op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none
              inputs := #[inRes.2.1, wVid]
              outputs := #[(y4Vid, { shape := #[1, f, 1, s], dtype := .fp16 })]
            }
            let outRes := emitCFTo3D nd.name y4Vid f s outId (inRes.1 + 2)
            let emitted := inRes.2.2 ++ [wNode, convNode] ++ outRes.2
            let st' : LayoutLiftState := {
              st with
              nextVid := outRes.1
              tyMap := recordNodeTypes st.tyMap nd.outputs.toList
              staticMap := updateStaticMap st.staticMap nd
              cfTwin := vidMapSet st.cfTwin outId (y4Vid, s, f)
              revNodes := emitted.reverse ++ st.revNodes
            }
            ∃ newNds envLift',
              st'.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
              evalNodes sem envLift newNds = some envLift' ∧
              LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift' st' := by
          have hInEv := emit3DToCF_eval hsem nd.name aId s d st.nextVid envLift hs hd hAFSh
            (Nat.lt_of_lt_of_le hALt hInv.nextGe) hAEvL
          have hInWf := emit3DToCF_wf nd.name aId s d st.nextVid [aId] hs hd
            (fun u hu => by simp at hu; subst hu; exact Nat.lt_of_lt_of_le hALt hInv.nextGe)
            (List.mem_singleton.mpr rfl)
          dsimp only
          cases hInEq : emit3DToCF nd.name aId s d st.nextVid with
          | mk nv1 rest =>
          cases rest with | mk aCFUse inNds =>
          rw [hInEq] at hInEv hInWf
          dsimp only at hInEv hInWf ⊢
          obtain ⟨env1, tACF, hEvIn, hPresIn, hEnv1CF, hRelA⟩ := hInEv
          exact hAfterIn nv1 aCFUse inNds env1 tACF hInWf.1
            (validLiftId_of_fresh (Nat.le_trans hInv.nextGe hInWf.2.1) hInWf.2.2.1)
            hEvIn (fun v hlt => hPresIn v (Or.inl hlt)) hEnv1CF hRelA
        dsimp only
        cases hCf : vidMapGet st.cfTwin aId with
        | none =>
          dsimp only; exact hEmitInCase
        | some entry =>
          rcases entry with ⟨aCF, s', d'⟩
          dsimp only
          by_cases hSD : (s' == s && d' == d) = true
          · simp only [hSD, ↓reduceIte]
            simp only [Bool.and_eq_true, beq_iff_eq] at hSD
            rcases hSD with ⟨rfl, rfl⟩
            obtain ⟨_, hValCF, tSD, tACF, hEvSD, hEvCF, hRelA⟩ := hInv.cfSound aId aCF s' d' hCf
            have hTSEq : tSD = liftFp16Tensor aF := some_eq_of_eq_some hEvSD hAEvL
            rcases hTSEq with rfl
            exact hAfterIn st.nextVid aCF [] envLift tACF (Nat.le_refl _) hValCF rfl (fun _ _ => rfl) hEvCF hRelA
          · simp only [ite_eq_right (fun h => absurd h hSD)]
            exact hEmitInCase
  | none =>
    obtain ⟨envLift1, hEvNdLift, hBase⟩ := liftSemInv_keep_node hsem hInv hNdNodup hNdDisj hNdLt hNdIn hEvOrig
    have hKeepOnly : ∀ (stFinal : LayoutLiftState),
        stFinal.revNodes = nd :: st.revNodes →
        LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift1 stFinal →
        ∃ newNds envLift',
          stFinal.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
          evalNodes sem envLift newNds = some envLift' ∧
          LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift' stFinal :=
      fun _ hRev hI => ⟨[nd], envLift1, by rw [hRev]; simp, by simp [evalNodes, hEvNdLift], hI⟩
    have hBaseDone := hKeepOnly _ rfl hBase
    generalize hTyM : recordNodeTypes st.tyMap nd.outputs.toList = tyM at hBase hBaseDone ⊢
    generalize hStM : updateStaticMap st.staticMap nd = stM at hBase hBaseDone ⊢
    let stBase : LayoutLiftState := {
      st with tyMap := tyM, staticMap := stM, revNodes := nd :: st.revNodes
    }
    have hBase' : LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift1 stBase := hBase
    have hPresVal1 : ∀ v : Nat, ValidLiftId maxId origAvail st.nextVid v → envLift1 v = envLift v := by
      intro v hv
      obtain ⟨inVals, outVals, _, _, _, rfl⟩ := evalNode_some hEvNdLift
      exact bindOutputs_not_mem envLift nd.outputs.toList outVals v (fun o ho heq =>
        validLiftId_ne_new_orig hv (hNdLt o.1 (List.mem_map.mpr ⟨o, ho, rfl⟩))
          (hNdDisj o.1 (List.mem_map.mpr ⟨o, ho, rfl⟩)) heq.symm)
    have hPresOrig1 : ∀ v : Nat, v ∈ origAvail → envLift1 v = envLift v :=
      fun v hv => hPresVal1 v (validLiftId_of_mem_orig hInv.origLt hInv.nextGe hv)
    cases hOp : nd.op with
    | slice beg en step =>
      cases hInL : nd.inputs.toList with
      | nil => exact hBaseDone
      | cons inId restIn =>
        cases restIn with
        | cons _ _ => exact hBaseDone
        | nil =>
          cases hOutL : nd.outputs.toList with
          | nil => exact hBaseDone
          | cons out0 restOut =>
            cases restOut with
            | cons _ _ => exact hBaseDone
            | nil =>
              rcases out0 with ⟨outId, outTy⟩
              dsimp only
              have hAfterSlSt2 : ∀ (st2 : LayoutLiftState),
                  st2.revNodes = nd :: st.revNodes →
                  st2.nextVid = st.nextVid →
                  LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift1 st2 →
                  let stFin := match vidMapGet st.tr0132Map inId with
                    | some (vSrc, c, w, s) =>
                      match beg.toList, en.toList, step.toList, outTy.shape.toList with
                      | [0, 0, off, 0], [1, cE, endOff, wE], [1, 1, 1, 1], [1, cO, chunk, wO] =>
                        if outTy.dtype == .fp16 && c > 0 && w > 0 && s > 0 &&
                           cE == c && cO == c && wE == w && wO == w &&
                           off < endOff && endOff <= s && chunk == endOff - off then
                          { st2 with sliceH2Map := vidMapSet st2.sliceH2Map outId (vSrc, c, w, s, off, endOff) }
                        else st2
                      | _, _, _, _ => st2
                    | none => st2
                  ∃ newNds envLift',
                    stFin.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
                    evalNodes sem envLift newNds = some envLift' ∧
                    LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift' stFin := by
                intro st2 hSt2Rev hSt2Nv hSt2Inv
                dsimp only
                cases hTr : vidMapGet st.tr0132Map inId with
                | none => exact hKeepOnly st2 hSt2Rev hSt2Inv
                | some tEntry =>
                  rcases tEntry with ⟨vSrc, c, w, s⟩
                  dsimp only
                  split
                  · rename_i off cE endOff wE cO chunk wO hBegL hEnL hStpL hOSh
                    split
                    · rename_i hCond
                      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
                      rcases hCond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hcE⟩, _⟩, hwE⟩, _⟩, hOffLt⟩, hEndLe⟩, _⟩
                      rcases hcE.symm with rfl; rcases hwE.symm with rfl
                      have hBegEq : beg = #[0, 0, off, 0] := Array.toList_inj.mp (by simpa using hBegL)
                      have hEnEq : en = #[1, c, endOff, w] := Array.toList_inj.mp (by simpa using hEnL)
                      have hStpEq : step = #[1, 1, 1, 1] := Array.toList_inj.mp (by simpa using hStpL)
                      obtain ⟨_, hValSrc, tSrc, tIn, hEnvSrc, hEnvIn, hTrRel⟩ := hInv.tr0132Sound inId vSrc c w s hTr
                      obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                      rw [hInL] at hLuL; simp [lookupAll, hEnvIn] at hLuL; rcases hLuL with rfl
                      rw [hOp, hBegEq, hEnEq, hStpEq, hsem.viewLaw.slice_law _ _ _ _ _ _ rfl] at hOpEv
                      cases hSlEv : evalSlice #[0, 0, off, 0] #[1, c, endOff, w] #[1, 1, 1, 1] tIn with
                      | none => rw [hSlEv] at hOpEv; cases hOpEv
                      | some tSl =>
                        rw [hSlEv] at hOpEv; simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hOpEv
                        rcases hOpEv with rfl
                        have hSlRel := evalSlice_h2_of_tr0132 hOffLt hEndLe hTrRel hSlEv
                        refine hKeepOnly _ hSt2Rev { hSt2Inv with sliceH2Sound := fun v vSrc' c' w' s' off' endOff' hGet => ?_ }
                        by_cases heq : v = outId
                        · subst heq
                          by_cases hlt : v < st2.sliceH2Map.size
                          · rw [vidMapGet_set_eq st2.sliceH2Map v (vSrc, c, w, s, off, endOff) hlt] at hGet
                            have hT := Option.some.inj hGet
                            rcases Prod.mk.inj hT with ⟨rfl, hT2⟩
                            rcases Prod.mk.inj hT2 with ⟨rfl, hT3⟩
                            rcases Prod.mk.inj hT3 with ⟨rfl, hT4⟩
                            rcases Prod.mk.inj hT4 with ⟨rfl, hT5⟩
                            rcases Prod.mk.inj hT5 with ⟨rfl, rfl⟩
                            refine ⟨by simp [IRNode.outputIds, hOutL],
                              hSt2Nv.symm ▸ validLiftId_mono hValSrc (Nat.le_refl _),
                              tSrc, tSl, (hPresVal1 vSrc hValSrc).trans hEnvSrc, ?_, hSlRel⟩
                            rw [hEnvL1, bindOutputs_single_self]
                          · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
                        · rw [vidMapGet_set_ne st2.sliceH2Map outId v (vSrc, c, w, s, off, endOff) heq] at hGet
                          exact hSt2Inv.sliceH2Sound v vSrc' c' w' s' off' endOff' hGet
                    · exact hKeepOnly st2 hSt2Rev hSt2Inv
                  · exact hKeepOnly st2 hSt2Rev hSt2Inv
              have hAfterSlSt1 : ∀ (st1 : LayoutLiftState),
                  st1.revNodes = nd :: st.revNodes →
                  st1.nextVid = st.nextVid →
                  LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift1 st1 →
                  let st2 := match vidMapGet st.qkvViewMap inId with
                    | some (vCF, s, f, off, a, b) =>
                      match beg.toList, en.toList, step.toList, outTy.shape.toList with
                      | [0, 0, idx, 0], [1, sE, endIdx, bE], [1, 1, 1, 1], [1, sO, 1, bO] =>
                        if outTy.dtype == .fp16 && sE == s && sO == s && bE == b && bO == b &&
                           idx < a && endIdx == idx + 1 then
                          { st1 with qkvViewMap := vidMapSet st1.qkvViewMap outId (vCF, s, f, off + idx * b, 1, b) }
                        else st1
                      | _, _, _, _ => st1
                    | none => st1
                  let stFin := match vidMapGet st.tr0132Map inId with
                    | some (vSrc, c, w, s) =>
                      match beg.toList, en.toList, step.toList, outTy.shape.toList with
                      | [0, 0, off, 0], [1, cE, endOff, wE], [1, 1, 1, 1], [1, cO, chunk, wO] =>
                        if outTy.dtype == .fp16 && c > 0 && w > 0 && s > 0 &&
                           cE == c && cO == c && wE == w && wO == w &&
                           off < endOff && endOff <= s && chunk == endOff - off then
                          { st2 with sliceH2Map := vidMapSet st2.sliceH2Map outId (vSrc, c, w, s, off, endOff) }
                        else st2
                      | _, _, _, _ => st2
                    | none => st2
                  ∃ newNds envLift',
                    stFin.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
                    evalNodes sem envLift newNds = some envLift' ∧
                    LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift' stFin := by
                intro st1 hSt1Rev hSt1Nv hSt1Inv
                dsimp only
                apply hAfterSlSt2
                · cases hQv : vidMapGet st.qkvViewMap inId with
                  | none => exact hSt1Rev
                  | some qEntry =>
                    rcases qEntry with ⟨vCF, s, f, off, a, b⟩
                    dsimp only; split
                    · split <;> exact hSt1Rev
                    · exact hSt1Rev
                · cases hQv : vidMapGet st.qkvViewMap inId with
                  | none => exact hSt1Nv
                  | some qEntry =>
                    rcases qEntry with ⟨vCF, s, f, off, a, b⟩
                    dsimp only; split
                    · split <;> exact hSt1Nv
                    · exact hSt1Nv
                · cases hQv : vidMapGet st.qkvViewMap inId with
                  | none => exact hSt1Inv
                  | some qEntry =>
                    rcases qEntry with ⟨vCF, s, f, off, a, b⟩
                    dsimp only
                    split
                    · rename_i idx sE endIdx bE sO bO hBegL hEnL hStpL hOSh
                      split
                      · rename_i hCond
                        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
                        rcases hCond with ⟨⟨⟨⟨⟨⟨_, hsE⟩, hsO⟩, hbE⟩, hbO⟩, hIdxLt⟩, hEndEq⟩
                        rcases hsE.symm with rfl; rcases hbE.symm with rfl; rcases hEndEq.symm with rfl
                        have hBegEq : beg = #[0, 0, idx, 0] := Array.toList_inj.mp (by simpa using hBegL)
                        have hEnEq : en = #[1, s, idx + 1, b] := Array.toList_inj.mp (by simpa using hEnL)
                        have hStpEq : step = #[1, 1, 1, 1] := Array.toList_inj.mp (by simpa using hStpL)
                        obtain ⟨_, hValCF, tCF, tIn, hEnvCF, hEnvIn, hQvRel⟩ := hInv.qkvViewSound inId vCF s f off a b hQv
                        obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                        rw [hInL] at hLuL; simp [lookupAll, hEnvIn] at hLuL; rcases hLuL with rfl
                        rw [hOp, hBegEq, hEnEq, hStpEq, hsem.viewLaw.slice_law _ _ _ _ _ _ rfl] at hOpEv
                        cases hSlEv : evalSlice #[0, 0, idx, 0] #[1, s, idx + 1, b] #[1, 1, 1, 1] tIn with
                        | none => rw [hSlEv] at hOpEv; cases hOpEv
                        | some tSl =>
                          rw [hSlEv] at hOpEv; simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hOpEv
                          rcases hOpEv with rfl
                          have hQvRel' := qkvViewRel_of_slice_axis2 hIdxLt hQvRel hSlEv
                          refine { hSt1Inv with qkvViewSound := fun v vCF' s' f' off' a' b' hGet => ?_ }
                          by_cases heq : v = outId
                          · subst heq
                            by_cases hlt : v < st1.qkvViewMap.size
                            · rw [vidMapGet_set_eq st1.qkvViewMap v (vCF, s, f, off + idx * b, 1, b) hlt] at hGet
                              have hT := Option.some.inj hGet
                              rcases Prod.mk.inj hT with ⟨rfl, hT2⟩
                              rcases Prod.mk.inj hT2 with ⟨rfl, hT3⟩
                              rcases Prod.mk.inj hT3 with ⟨rfl, hT4⟩
                              rcases Prod.mk.inj hT4 with ⟨rfl, hT5⟩
                              rcases Prod.mk.inj hT5 with ⟨rfl, rfl⟩
                              refine ⟨by simp [IRNode.outputIds, hOutL],
                                hSt1Nv.symm ▸ validLiftId_mono hValCF (Nat.le_refl _),
                                tCF, tSl, (hPresVal1 vCF hValCF).trans hEnvCF, ?_, hQvRel'⟩
                              rw [hEnvL1, bindOutputs_single_self]
                            · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
                          · rw [vidMapGet_set_ne st1.qkvViewMap outId v (vCF, s, f, off + idx * b, 1, b) heq] at hGet
                            exact hSt1Inv.qkvViewSound v vCF' s' f' off' a' b' hGet
                      · exact hSt1Inv
                    · exact hSt1Inv
              apply hAfterSlSt1
              · cases hInTy : vidMapGet st.tyMap inId with
                | none => rfl
                | some inTy =>
                  dsimp only; split
                  · split <;> rfl
                  · rfl
              · cases hInTy : vidMapGet st.tyMap inId with
                | none => rfl
                | some inTy =>
                  dsimp only; split
                  · split <;> rfl
                  · rfl
              · cases hInTy : vidMapGet st.tyMap inId with
                | none => exact hBase'
                | some inTy =>
                  dsimp only
                  split
                  · rename_i d s chunk sO off endOff sE hInSh hOSh hBegL hEnL hStpL
                    split
                    · rename_i hCond
                      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
                      rcases hCond with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hs⟩, hd⟩, hsO⟩, hsE⟩, hOffLt⟩, hEndLe⟩, hChunkEq⟩
                      rcases hsO.symm with rfl; rcases hsE.symm with rfl; rcases hChunkEq.symm with rfl
                      have hBegEq : beg = #[0, off, 0, 0] := Array.toList_inj.mp (by simpa using hBegL)
                      have hEnEq : en = #[1, endOff, 1, s] := Array.toList_inj.mp (by simpa using hEnL)
                      have hStpEq : step = #[1, 1, 1, 1] := Array.toList_inj.mp (by simpa using hStpL)
                      obtain ⟨hInMem, tIn, hEnvIn, hTInSh⟩ := hInv.tySound inId inTy hInTy
                      obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                      rw [hInL] at hLuL; simp [lookupAll, hEnvIn] at hLuL; rcases hLuL with rfl
                      rw [hOp, hBegEq, hEnEq, hStpEq, hsem.viewLaw.slice_law _ _ _ _ _ _ rfl] at hOpEv
                      obtain ⟨tSl, hSlEv, hSlRel⟩ := evalSlice_c1_rel hs hd hOffLt hEndLe tIn (hTInSh.trans hInSh)
                      rw [hSlEv] at hOpEv; simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hOpEv
                      rcases hOpEv with rfl
                      refine { hBase' with sliceSound := fun v v4 off' endOff' d' s' hGet => ?_ }
                      by_cases heq : v = outId
                      · subst heq
                        by_cases hlt : v < st.sliceC1Map.size
                        · rw [vidMapGet_set_eq st.sliceC1Map v (inId, off, endOff, d, s) hlt] at hGet
                          have hT := Option.some.inj hGet
                          rcases Prod.mk.inj hT with ⟨rfl, hT2⟩
                          rcases Prod.mk.inj hT2 with ⟨rfl, hT3⟩
                          rcases Prod.mk.inj hT3 with ⟨rfl, hT4⟩
                          rcases Prod.mk.inj hT4 with ⟨rfl, rfl⟩
                          refine ⟨by simp [IRNode.outputIds, hOutL],
                            validLiftId_mono (validLiftId_of_mem_orig hInv.origLt hInv.nextGe hInMem) (Nat.le_refl _),
                            tIn, tSl, (hPresOrig1 inId hInMem).trans hEnvIn, ?_, hSlRel⟩
                          rw [hEnvL1, bindOutputs_single_self]
                        · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
                      · rw [vidMapGet_set_ne st.sliceC1Map outId v (inId, off, endOff, d, s) heq] at hGet
                        exact hBase'.sliceSound v v4 off' endOff' d' s' hGet
                    · exact hBase'
                  · exact hBase'
    | transpose perm =>
      cases hInL : nd.inputs.toList with
      | nil => exact hBaseDone
      | cons inId restIn =>
        cases restIn with
        | cons _ _ => exact hBaseDone
        | nil =>
          cases hOutL : nd.outputs.toList with
          | nil => exact hBaseDone
          | cons out0 restOut =>
            cases restOut with
            | cons _ _ => exact hBaseDone
            | nil =>
              rcases out0 with ⟨outId, outTy⟩
              dsimp only
              by_cases hP1 : (perm == #[0, 3, 2, 1]) = true
              · simp only [hP1, ↓reduceIte]
                have hPermEq : perm = #[0, 3, 2, 1] := beq_iff_eq.mp hP1
                have hAfterSt1 : ∀ (st1 : LayoutLiftState),
                    st1.revNodes = nd :: st.revNodes →
                    st1.nextVid = st.nextVid →
                    LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift1 st1 →
                    let stFin := match vidMapGet st.sliceC1Map inId with
                      | some (v4d, off, endOff, d, s) =>
                        match outTy.shape.toList with
                        | [1, sO, 1, chunk] =>
                          if outTy.dtype == .fp16 && sO == s && chunk == endOff - off then
                            { st1 with trChunkMap := vidMapSet st1.trChunkMap outId (v4d, off, endOff, d, s) }
                          else st1
                        | _ => st1
                      | none => st1
                    ∃ newNds envLift',
                      stFin.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
                      evalNodes sem envLift newNds = some envLift' ∧
                      LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift' stFin := by
                  intro st1 hSt1Rev hSt1Nv hSt1Inv
                  dsimp only
                  cases hSl : vidMapGet st.sliceC1Map inId with
                  | none => exact hKeepOnly st1 hSt1Rev hSt1Inv
                  | some entry =>
                    rcases entry with ⟨v4d, off, endOff, d, s⟩
                    dsimp only
                    split
                    · rename_i sO chunk hOSh
                      split
                      · rename_i hCond
                        simp only [Bool.and_eq_true, beq_iff_eq] at hCond
                        obtain ⟨hInMem, hVal4, t4, tSl, hEnv4, hEnvSl, hSlRel⟩ := hInv.sliceSound inId v4d off endOff d s hSl
                        obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                        rw [hInL] at hLuL; simp [lookupAll, hEnvSl] at hLuL; rcases hLuL with rfl
                        rw [hOp, hPermEq, hsem.viewLaw.transpose_law _ _ _ _ rfl] at hOpEv
                        obtain ⟨tTr, hTrEv, hTrRel⟩ := evalTranspose_0321_rel (Nat.sub_pos_of_lt hSlRel.2.2.1) hSlRel.1 tSl hSlRel.2.2.2.2.2.1
                        rw [hTrEv] at hOpEv; simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hOpEv
                        rcases hOpEv with rfl
                        have hTcRel := trChunkRel_of_slice_tr hSlRel hTrEv
                        refine hKeepOnly _ hSt1Rev { hSt1Inv with trChunkSound := fun v v4' off' endOff' d' s' hGet => ?_ }
                        by_cases heq : v = outId
                        · subst heq
                          by_cases hlt : v < st1.trChunkMap.size
                          · rw [vidMapGet_set_eq st1.trChunkMap v (v4d, off, endOff, d, s) hlt] at hGet
                            have hT := Option.some.inj hGet
                            rcases Prod.mk.inj hT with ⟨rfl, hT2⟩
                            rcases Prod.mk.inj hT2 with ⟨rfl, hT3⟩
                            rcases Prod.mk.inj hT3 with ⟨rfl, hT4⟩
                            rcases Prod.mk.inj hT4 with ⟨rfl, rfl⟩
                            refine ⟨by simp [IRNode.outputIds, hOutL],
                              hSt1Nv.symm ▸ validLiftId_mono hVal4 (Nat.le_refl _),
                              t4, tTr, (hPresVal1 v4d hVal4).trans hEnv4, ?_, hTcRel⟩
                            rw [hEnvL1, bindOutputs_single_self]
                          · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
                        · rw [vidMapGet_set_ne st1.trChunkMap outId v (v4d, off, endOff, d, s) heq] at hGet
                          exact hSt1Inv.trChunkSound v v4' off' endOff' d' s' hGet
                      · exact hKeepOnly st1 hSt1Rev hSt1Inv
                    · exact hKeepOnly st1 hSt1Rev hSt1Inv
                apply hAfterSt1
                · cases hInTy : vidMapGet st.tyMap inId with
                  | none => rfl
                  | some inTy =>
                    dsimp only; split
                    · split <;> rfl
                    · rfl
                · cases hInTy : vidMapGet st.tyMap inId with
                  | none => rfl
                  | some inTy =>
                    dsimp only; split
                    · split <;> rfl
                    · rfl
                · cases hInTy : vidMapGet st.tyMap inId with
                  | none => exact hBase'
                  | some inTy =>
                    dsimp only
                    split
                    · rename_i d s sO dO hInSh hOSh
                      split
                      · rename_i hCond
                        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
                        rcases hCond with ⟨⟨⟨⟨⟨_, _⟩, hs⟩, hd⟩, hsO⟩, hdO⟩
                        obtain ⟨hInMem, tIn, hEnvIn, hTInSh⟩ := hInv.tySound inId inTy hInTy
                        obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                        rw [hInL] at hLuL; simp [lookupAll, hEnvIn] at hLuL; rcases hLuL with rfl
                        rw [hOp, hPermEq, hsem.viewLaw.transpose_law _ _ _ _ rfl] at hOpEv
                        obtain ⟨t4t, hTrEv, hTrRel⟩ := evalTranspose_0321_rel hd hs tIn (hTInSh.trans hInSh)
                        rw [hTrEv] at hOpEv; simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hOpEv
                        rcases hOpEv with rfl
                        refine { hBase' with tr0321Sound := fun v v4 s' d' hGet => ?_ }
                        by_cases heq : v = outId
                        · subst heq
                          by_cases hlt : v < st.tr0321Map.size
                          · rw [vidMapGet_set_eq st.tr0321Map v (inId, s, d) hlt] at hGet
                            have hT := Option.some.inj hGet
                            rcases Prod.mk.inj hT with ⟨rfl, hT2⟩
                            rcases Prod.mk.inj hT2 with ⟨rfl, rfl⟩
                            refine ⟨by simp [IRNode.outputIds, hOutL],
                              validLiftId_mono (validLiftId_of_mem_orig hInv.origLt hInv.nextGe hInMem) (Nat.le_refl _),
                              tIn, t4t, (hPresOrig1 inId hInMem).trans hEnvIn, ?_, hTrRel⟩
                            rw [hEnvL1, bindOutputs_single_self]
                          · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
                        · rw [vidMapGet_set_ne st.tr0321Map outId v (inId, s, d) heq] at hGet
                          exact hBase'.tr0321Sound v v4 s' d' hGet
                      · exact hBase'
                    · exact hBase'
              · rw [ite_eq_right (fun h => absurd h hP1)]
                by_cases hP2 : (perm == #[0, 2, 1] && vidFlagGet wantsCF outId) = true
                · simp only [hP2, ↓reduceIte]
                  have hPermEq : perm = #[0, 2, 1] := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hP2).1
                  cases hInTy : vidMapGet st.tyMap inId with
                  | none => exact hBaseDone
                  | some inTy =>
                    dsimp only
                    split
                    · rename_i d s sO dO hInSh hOSh
                      split
                      · rename_i hCond
                        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
                        rcases hCond with ⟨⟨⟨⟨⟨_, _⟩, hs⟩, hd⟩, hsO⟩, hdO⟩
                        obtain ⟨hInMem, tIn, hEnvIn, hTInSh⟩ := hInv.tySound inId inTy hInTy
                        obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                        rw [hInL] at hLuL; simp [lookupAll, hEnvIn] at hLuL; rcases hLuL with rfl
                        rw [hOp, hPermEq, hsem.viewLaw.transpose_law _ _ _ _ rfl] at hOpEv
                        cases hTrEv : evalTranspose #[0, 2, 1] tIn with
                        | none => rw [hTrEv] at hOpEv; cases hOpEv
                        | some tSD =>
                          rw [hTrEv] at hOpEv; simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hOpEv
                          rcases hOpEv with rfl
                          have hTr21 := evalTranspose_021_rel hd hs (hTInSh.trans hInSh) hTrEv
                          have hProd : shapeProd (#[1, d, 1, s] : Array Nat).toList = shapeProd tIn.shape := by
                            rw [hTInSh, hInSh]; simp [shapeProd]
                          have hPos : (#[1, d, 1, s] : Array Nat).all (· > 0) = true := by
                            rw [← Array.all_toList]; simp [hd, hs]
                          let tCF : TensorVal CoreQuantScalar :=
                            { shape := [1, d, 1, s], data := fun i => tIn.data ⟨i.val, hProd ▸ i.isLt⟩ }
                          have hRsh : evalReshape #[1, d, 1, s] tIn = some tCF := by
                            unfold evalReshape; rw [dite_eq_left hProd, ite_eq_left hPos]
                          let rNode : IRNode CoreOp := {
                            name := s!"{nd.name}_cf"
                            op := .reshape #[1, d, 1, s]
                            inputs := #[inId]
                            outputs := #[(st.nextVid, { shape := #[1, d, 1, s], dtype := .fp16 })]
                          }
                          let envLift2 := bindOutputs envLift1 [(st.nextVid, { shape := #[1, d, 1, s], dtype := .fp16 })] [tCF]
                          have hEnvL1_In : envLift1 inId = some tIn := (hPresOrig1 inId hInMem).trans hEnvIn
                          have hEvR : evalNode sem envLift1 rNode = some envLift2 := by
                            refine evalNode_single (inVals := [tIn]) rfl (by dsimp only [rNode]; simp [lookupAll, hEnvL1_In]) ?_ rfl
                            rw [hsem.viewLaw.reshape_law _ _ _ _ rfl, hRsh]; rfl
                          have hRel : SDCFRel s d tSD tCF := by
                            refine ⟨hs, hd, hTr21.1, rfl, fun si di hsi hdi h1 h2 => ?_⟩
                            have hInIdx : di * s + si < shapeProd tIn.shape := by
                              rw [hTInSh, hInSh, shapeProd_1_a_b]; exact mul_add_lt_mul hdi hsi
                            exact (hTr21.2 si di hsi hdi h2 hInIdx).symm
                          have hOutLtNv : outId < st.nextVid :=
                            Nat.lt_of_lt_of_le (hNdLt outId (by simp [IRNode.outputIds, hOutL])) hInv.nextGe
                          refine ⟨[nd, rNode], envLift2, by simp [rNode], by simp [evalNodes, hEvNdLift, hEvR], ?_⟩
                          exact liftSemInv_add_fresh_cf hBase' (by dsimp only [stBase]; omega)
                            (fun v hlt => bindOutputs_single_ne envLift1 st.nextVid _ _ (by dsimp only [stBase] at hlt; omega))
                            (by simp [IRNode.outputIds, hOutL])
                            ⟨hInv.nextGe, by omega⟩
                            (by rw [bindOutputs_single_ne envLift1 st.nextVid _ _ (Nat.ne_of_lt hOutLtNv), hEnvL1, bindOutputs_single_self])
                            (bindOutputs_single_self ..) hRel
                      · exact hBaseDone
                    · exact hBaseDone
                · rw [ite_eq_right (fun h => absurd h hP2)]
                  by_cases hP3 : (perm == #[0, 2, 1, 3]) = true
                  · simp only [hP3, ↓reduceIte]
                    have hPermEq : perm = #[0, 2, 1, 3] := beq_iff_eq.mp hP3
                    cases hQv : vidMapGet st.qkvViewMap inId with
                    | none => exact hBaseDone
                    | some qEntry =>
                      rcases qEntry with ⟨vCF, s, f, off, h, dh⟩
                      dsimp only
                      split
                      · rename_i hO sO dhO hOSh
                        split
                        · rename_i hCond
                          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
                          rcases hCond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hs⟩, hf⟩, hh⟩, hdh⟩, _⟩, _⟩, _⟩, _⟩, _⟩
                          obtain ⟨_, hValCF, tCF, tIn, hEnvCF, hEnvIn, hQvRel⟩ := hInv.qkvViewSound inId vCF s f off h dh hQv
                          obtain ⟨inVals, tOut, hLuL, hOpEv, hSmOut, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                          rw [hInL] at hLuL; simp [lookupAll, hEnvIn] at hLuL; rcases hLuL with rfl
                          rw [hOp, hPermEq, hsem.viewLaw.transpose_law _ _ _ _ rfl] at hOpEv
                          cases hTrOrig : evalTranspose #[0, 2, 1, 3] tIn with
                          | none => rw [hTrOrig] at hOpEv; cases hOpEv
                          | some tOrigOut =>
                            rw [hTrOrig] at hOpEv; simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hOpEv
                            rcases hOpEv with rfl
                            obtain ⟨tSl, tRsh, hSlEv, hSlSh, hRshEv, hRshSh, hTrCF⟩ :=
                              evalQkvCFExtract_eq_transpose0213 hQvRel hTrOrig
                            let slNode : IRNode CoreOp := {
                              name := s!"{nd.name}_cfsl"
                              op := .slice #[0, off, 0, 0] #[1, off + h * dh, 1, s] #[1, 1, 1, 1]
                              inputs := #[vCF]
                              outputs := #[(st.nextVid, { shape := #[1, h * dh, 1, s], dtype := .fp16 })]
                            }
                            let rshNode : IRNode CoreOp := {
                              name := s!"{nd.name}_cfrsh"
                              op := .reshape #[1, h, dh, s]
                              inputs := #[st.nextVid]
                              outputs := #[(st.nextVid + 1, { shape := #[1, h, dh, s], dtype := .fp16 })]
                            }
                            let trNode : IRNode CoreOp := {
                              name := nd.name
                              op := .transpose #[0, 1, 3, 2]
                              inputs := #[st.nextVid + 1]
                              outputs := #[(outId, outTy)]
                            }
                            let env1 := bindOutputs envLift [(st.nextVid, { shape := #[1, h * dh, 1, s], dtype := .fp16 })] [tSl]
                            let env2 := bindOutputs env1 [(st.nextVid + 1, { shape := #[1, h, dh, s], dtype := .fp16 })] [tRsh]
                            let env3 := bindOutputs env2 [(outId, outTy)] [tOrigOut]
                            have hEvSlNd : evalNode sem envLift slNode = some env1 :=
                              evalNode_single (inVals := [tCF]) rfl (by dsimp only [slNode]; simp [lookupAll, hEnvCF])
                                (by rw [hsem.viewLaw.slice_law _ _ _ _ _ _ rfl, hSlEv]; rfl) (by simpa using hSlSh)
                            have hEvRshNd : evalNode sem env1 rshNode = some env2 :=
                              evalNode_single (inVals := [tSl]) rfl (by dsimp only [rshNode, env1]; simp [lookupAll, bindOutputs_single_self])
                                (by rw [hsem.viewLaw.reshape_law _ _ _ _ rfl, hRshEv]; rfl) (by simpa using hRshSh)
                            have hEvTrNd : evalNode sem env2 trNode = some env3 :=
                              evalNode_single (inVals := [tRsh]) rfl (by dsimp only [trNode, env2]; simp [lookupAll, bindOutputs_single_self])
                                (by rw [hsem.viewLaw.transpose_law _ _ _ _ rfl, hTrCF]; rfl) (by simpa [shapesMatch] using hSmOut)
                            have hOutLt : outId < maxId := hNdLt outId (by simp [IRNode.outputIds, hOutL])
                            have hOutNotOrig : outId ∉ origAvail := hNdDisj outId (by simp [IRNode.outputIds, hOutL])
                            have hPresVal3 : ∀ v : Nat, ValidLiftId maxId origAvail st.nextVid v → env3 v = envLift v := by
                              intro v hv
                              have hNeOut : v ≠ outId := validLiftId_ne_new_orig hv hOutLt hOutNotOrig
                              have hNe1 : v ≠ st.nextVid := validLiftId_ne_fresh hv (Nat.le_refl _)
                              have hNe2 : v ≠ st.nextVid + 1 := validLiftId_ne_fresh hv (Nat.le_succ _)
                              dsimp only [env3, env2, env1]
                              rw [bindOutputs_single_ne _ _ _ _ hNeOut, bindOutputs_single_ne _ _ _ _ hNe2,
                                  bindOutputs_single_ne _ _ _ _ hNe1]
                            have hPresOrig3 : ∀ v : Nat, v ∈ origAvail → env3 v = envLift v :=
                              fun v hv => hPresVal3 v (validLiftId_of_mem_orig hInv.origLt hInv.nextGe hv)
                            have hOrigEq3 : ∀ v : Nat, v ∈ origAvail ++ nd.outputIds → env3 v = envLift1 v := by
                              intro v hv
                              rcases List.mem_append.mp hv with hOld | hNew
                              · rw [hPresOrig3 v hOld, hPresOrig1 v hOld]
                              · simp [IRNode.outputIds, hOutL] at hNew; subst hNew
                                rw [hEnvL1]; dsimp only [env3]; rw [bindOutputs_single_self, bindOutputs_single_self]
                            refine ⟨[slNode, rshNode, trNode], env3,
                              by dsimp only; simp [slNode, rshNode, trNode, List.reverse_cons, List.append_assoc],
                              by simp [evalNodes, hEvSlNd, hEvRshNd, hEvTrNd], ?_⟩
                            refine {
                              nextGe := Nat.le_trans hInv.nextGe (by dsimp only; omega)
                              origLt := hBase'.origLt
                              agreeOrig := fun v hv => (hOrigEq3 v hv).trans (hBase'.agreeOrig v hv)
                              tySound := fun v ty hGet => by
                                obtain ⟨hMem, t, hEv, hSh⟩ := hBase'.tySound v ty hGet
                                exact ⟨hMem, t, (hOrigEq3 v hMem).trans hEv, hSh⟩
                              staticSound := fun v info hGet => by
                                obtain ⟨hMem, t, hEv, hRelS⟩ := hBase'.staticSound v info hGet
                                exact ⟨hMem, t, (hOrigEq3 v hMem).trans hEv, hRelS⟩
                              cfSound := fun v vCF' s' d' hGet => by
                                obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.cfSound v vCF' s' d' hGet
                                exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal (by dsimp only; omega),
                                  t1, t2, (hPresOrig3 v hMem).trans h1, (hPresVal3 vCF' hVal).trans h2, hR⟩
                              tr0321Sound := fun v v4 s' d' hGet => by
                                obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.tr0321Sound v v4 s' d' hGet
                                exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal (by dsimp only; omega),
                                  t1, t2, (hPresVal3 v4 hVal).trans h1, (hPresOrig3 v hMem).trans h2, hR⟩
                              sliceSound := fun v v4 off' endOff' d' s' hGet => by
                                obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.sliceSound v v4 off' endOff' d' s' hGet
                                exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal (by dsimp only; omega),
                                  t1, t2, (hPresVal3 v4 hVal).trans h1, (hPresOrig3 v hMem).trans h2, hR⟩
                              trChunkSound := fun v v4 off' endOff' d' s' hGet => by
                                obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.trChunkSound v v4 off' endOff' d' s' hGet
                                exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal (by dsimp only; omega),
                                  t1, t2, (hPresVal3 v4 hVal).trans h1, (hPresOrig3 v hMem).trans h2, hR⟩
                              qkvViewSound := fun v vCF' s' f' off' a' b' hGet => by
                                obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.qkvViewSound v vCF' s' f' off' a' b' hGet
                                exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal (by dsimp only; omega),
                                  t1, t2, (hPresVal3 vCF' hVal).trans h1, (hPresOrig3 v hMem).trans h2, hR⟩
                              tr0132Sound := fun v vSrc' c' w' s' hGet => by
                                by_cases heq : v = outId
                                · subst heq
                                  by_cases hlt : v < st.tr0132Map.size
                                  · rw [vidMapGet_set_eq st.tr0132Map v (st.nextVid + 1, h, dh, s) hlt] at hGet
                                    have hT := Option.some.inj hGet
                                    rcases Prod.mk.inj hT with ⟨rfl, hT2⟩
                                    rcases Prod.mk.inj hT2 with ⟨rfl, hT3⟩
                                    rcases Prod.mk.inj hT3 with ⟨rfl, rfl⟩
                                    obtain ⟨tTr', hTrEv', hTrRel'⟩ := evalTranspose_0132_rel hh hdh hs tRsh hRshSh
                                    obtain rfl := some_eq_of_eq_some hTrEv' hTrCF
                                    have hNeRshOut : st.nextVid + 1 ≠ v := by
                                      have hGe := hInv.nextGe; have hVLt : v < maxId := hOutLt; omega
                                    have hEnv3Rsh : env3 (st.nextVid + 1) = some tRsh := by
                                      dsimp only [env3, env2]
                                      rw [bindOutputs_single_ne _ _ _ _ hNeRshOut, bindOutputs_single_self]
                                    have hEnv3Out : env3 v = some tTr' := by
                                      dsimp only [env3]; rw [bindOutputs_single_self]
                                    exact ⟨by simp [IRNode.outputIds, hOutL],
                                      validLiftId_of_fresh (by have := hInv.nextGe; omega) (by dsimp only; omega),
                                      tRsh, tTr', hEnv3Rsh, hEnv3Out, hTrRel'⟩
                                  · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
                                · rw [vidMapGet_set_ne st.tr0132Map outId v (st.nextVid + 1, h, dh, s) heq] at hGet
                                  obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.tr0132Sound v vSrc' c' w' s' hGet
                                  exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal (by dsimp only; omega),
                                    t1, t2, (hPresVal3 vSrc' hVal).trans h1, (hPresOrig3 v hMem).trans h2, hR⟩
                              sliceH2Sound := fun v vSrc' c' w' s' off' endOff' hGet => by
                                obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.sliceH2Sound v vSrc' c' w' s' off' endOff' hGet
                                exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal (by dsimp only; omega),
                                  t1, t2, (hPresVal3 vSrc' hVal).trans h1, (hPresOrig3 v hMem).trans h2, hR⟩
                              trHWChunkSound := fun v vSrc' c' w' s' off' endOff' hGet => by
                                obtain ⟨hMem, hVal, t1, t2, h1, h2, hR⟩ := hInv.trHWChunkSound v vSrc' c' w' s' off' endOff' hGet
                                exact ⟨List.mem_append_left _ hMem, validLiftId_mono hVal (by dsimp only; omega),
                                  t1, t2, (hPresVal3 vSrc' hVal).trans h1, (hPresOrig3 v hMem).trans h2, hR⟩
                            }
                        · exact hBaseDone
                      · exact hBaseDone
                  · rw [ite_eq_right (fun h => absurd h hP3)]
                    by_cases hP4 : (perm == #[0, 1, 3, 2]) = true
                    · simp only [hP4, ↓reduceIte]
                      have hPermEq : perm = #[0, 1, 3, 2] := beq_iff_eq.mp hP4
                      have hAfterTr4 : ∀ (st1 : LayoutLiftState),
                          st1.revNodes = nd :: st.revNodes →
                          st1.nextVid = st.nextVid →
                          LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift1 st1 →
                          let stFin := match vidMapGet st.sliceH2Map inId with
                            | some (vSrc, c, w, s, off, endOff) =>
                              match outTy.shape.toList with
                              | [1, cO, wO, chunk] =>
                                if outTy.dtype == .fp16 && cO == c && wO == w && chunk == endOff - off then
                                  { st1 with trHWChunkMap := vidMapSet st1.trHWChunkMap outId (vSrc, c, w, s, off, endOff) }
                                else st1
                              | _ => st1
                            | none => st1
                          ∃ newNds envLift',
                            stFin.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
                            evalNodes sem envLift newNds = some envLift' ∧
                            LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift' stFin := by
                        intro st1 hSt1Rev hSt1Nv hSt1Inv
                        dsimp only
                        cases hSl : vidMapGet st.sliceH2Map inId with
                        | none => exact hKeepOnly st1 hSt1Rev hSt1Inv
                        | some slEntry =>
                          rcases slEntry with ⟨vSrc, c, w, s, off, endOff⟩
                          dsimp only
                          split
                          · rename_i cO wO chunk hOSh
                            split
                            · obtain ⟨_, hValSrc, tSrc, tSl, hEnvSrc, hEnvSl, hSlRel⟩ :=
                                hInv.sliceH2Sound inId vSrc c w s off endOff hSl
                              obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                              rw [hInL] at hLuL; simp [lookupAll, hEnvSl] at hLuL; rcases hLuL with rfl
                              rw [hOp, hPermEq, hsem.viewLaw.transpose_law _ _ _ _ rfl] at hOpEv
                              cases hTrEv : evalTranspose #[0, 1, 3, 2] tSl with
                              | none => rw [hTrEv] at hOpEv; cases hOpEv
                              | some tCh =>
                                rw [hTrEv] at hOpEv
                                simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hOpEv
                                rcases hOpEv with rfl
                                have hChRel := trHWChunkRel_of_sliceH2_tr hSlRel hTrEv
                                refine hKeepOnly _ hSt1Rev { hSt1Inv with trHWChunkSound := fun v vSrc' c' w' s' off' endOff' hGet => ?_ }
                                by_cases heq : v = outId
                                · subst heq
                                  by_cases hlt : v < st1.trHWChunkMap.size
                                  · rw [vidMapGet_set_eq st1.trHWChunkMap v (vSrc, c, w, s, off, endOff) hlt] at hGet
                                    have hT := Option.some.inj hGet
                                    rcases Prod.mk.inj hT with ⟨rfl, hT2⟩
                                    rcases Prod.mk.inj hT2 with ⟨rfl, hT3⟩
                                    rcases Prod.mk.inj hT3 with ⟨rfl, hT4⟩
                                    rcases Prod.mk.inj hT4 with ⟨rfl, hT5⟩
                                    rcases Prod.mk.inj hT5 with ⟨rfl, rfl⟩
                                    refine ⟨by simp [IRNode.outputIds, hOutL],
                                      hSt1Nv.symm ▸ validLiftId_mono hValSrc (Nat.le_refl _),
                                      tSrc, tCh, (hPresVal1 vSrc hValSrc).trans hEnvSrc, ?_, hChRel⟩
                                    rw [hEnvL1, bindOutputs_single_self]
                                  · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
                                · rw [vidMapGet_set_ne st1.trHWChunkMap outId v (vSrc, c, w, s, off, endOff) heq] at hGet
                                  exact hSt1Inv.trHWChunkSound v vSrc' c' w' s' off' endOff' hGet
                            · exact hKeepOnly st1 hSt1Rev hSt1Inv
                          · exact hKeepOnly st1 hSt1Rev hSt1Inv
                      apply hAfterTr4
                      · cases hInTy : vidMapGet st.tyMap inId with
                        | none => rfl
                        | some inTy =>
                          dsimp only; split
                          · split <;> rfl
                          · rfl
                      · cases hInTy : vidMapGet st.tyMap inId with
                        | none => rfl
                        | some inTy =>
                          dsimp only; split
                          · split <;> rfl
                          · rfl
                      · cases hInTy : vidMapGet st.tyMap inId with
                        | none => exact hBase'
                        | some inTy =>
                          dsimp only
                          split
                          · rename_i c w s cO sO wO hInSh hOSh
                            split
                            · rename_i hCond
                              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
                              rcases hCond with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hc⟩, hw⟩, hs⟩, _⟩, _⟩, _⟩
                              obtain ⟨hInMem, tIn, hEnvIn, hTInSh⟩ := hInv.tySound inId inTy hInTy
                              rw [hInSh] at hTInSh
                              obtain ⟨tTr, hTrEv, hTrRel⟩ := evalTranspose_0132_rel hc hw hs tIn hTInSh
                              obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                              rw [hInL] at hLuL; simp [lookupAll, hEnvIn] at hLuL; rcases hLuL with rfl
                              rw [hOp, hPermEq, hsem.viewLaw.transpose_law _ _ _ _ rfl, hTrEv] at hOpEv
                              simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hOpEv
                              rcases hOpEv with rfl
                              refine { hBase' with tr0132Sound := fun v vSrc' c' w' s' hGet => ?_ }
                              by_cases heq : v = outId
                              · subst heq
                                by_cases hlt : v < st.tr0132Map.size
                                · rw [vidMapGet_set_eq st.tr0132Map v (inId, c, w, s) hlt] at hGet
                                  have hT := Option.some.inj hGet
                                  rcases Prod.mk.inj hT with ⟨rfl, hT2⟩
                                  rcases Prod.mk.inj hT2 with ⟨rfl, hT3⟩
                                  rcases Prod.mk.inj hT3 with ⟨rfl, rfl⟩
                                  refine ⟨by simp [IRNode.outputIds, hOutL],
                                    validLiftId_mono (validLiftId_of_mem_orig hInv.origLt hInv.nextGe hInMem) (Nat.le_refl _),
                                    tIn, tTr, (hPresOrig1 inId hInMem).trans hEnvIn, ?_, hTrRel⟩
                                  rw [hEnvL1, bindOutputs_single_self]
                                · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
                              · rw [vidMapGet_set_ne st.tr0132Map outId v (inId, c, w, s) heq] at hGet
                                exact hBase'.tr0132Sound v vSrc' c' w' s' hGet
                            · exact hBase'
                          · exact hBase'
                    · rw [ite_eq_right (fun h => absurd h hP4)]; exact hBaseDone
    | concat axis =>
      cases axis with
      | zero => exact hBaseDone
      | succ a1 => cases a1 with
        | zero => exact hBaseDone
        | succ a2 => cases a2 with
          | zero => exact hBaseDone
          | succ a3 => cases a3 with
            | succ _ => exact hBaseDone
            | zero =>
              cases hInL : nd.inputs.toList with
              | nil => exact hBaseDone
              | cons firstId restIds =>
                cases hOutL : nd.outputs.toList with
                | nil => exact hBaseDone
                | cons out0 restOut =>
                  cases restOut with
                  | cons _ _ => exact hBaseDone
                  | nil =>
                    rcases out0 with ⟨outId, outTy⟩
                    simp only [Nat.zero_add, Nat.reduceAdd]
                    have hHwFallback :
                        let stFin := match vidMapGet stBase.trHWChunkMap firstId with
                          | some (vSrc, c, w, s, 0, endOff0) =>
                            match outTy.shape.toList with
                            | [1, cO, wO, sO] =>
                              if outTy.dtype == .fp16 && c > 0 && w > 0 && s > 0 &&
                                 cO == c && wO == w && sO == s &&
                                 0 < endOff0 && endOff0 <= s &&
                                 checkContigHWChunks stBase.trHWChunkMap vSrc c w s restIds endOff0 then
                                let idNode : IRNode CoreOp := {
                                  name := s!"{nd.name}_id"
                                  op := .reshape #[1, c, w, s]
                                  inputs := #[vSrc]
                                  outputs := #[(outId, outTy)]
                                }
                                { st with tyMap := tyM, staticMap := stM, revNodes := idNode :: st.revNodes }
                              else stBase
                            | _ => stBase
                          | _ => stBase
                        ∃ newNds envLift',
                          stFin.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
                          evalNodes sem envLift newNds = some envLift' ∧
                          LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift' stFin := by
                      dsimp only [stBase]
                      split
                      · rename_i vSrc c w s endOff0 hHw
                        split
                        · rename_i cO wO sO hOSh
                          split
                          · rename_i hCond
                            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
                            rcases hCond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hc⟩, hw⟩, hs⟩, hcO⟩, hwO⟩, hsO⟩, _⟩, _⟩, hChk⟩
                            obtain ⟨_, hValSrc, tSrc, tCh0, hEnvSrc, hEnvCh0, hChRel0⟩ :=
                              hInv.trHWChunkSound firstId vSrc c w s 0 endOff0 hHw
                            obtain ⟨tsRest, hLuRest, hContigRest⟩ :=
                              checkContigHWChunks_spec (fun vid vSrc' c' w' s' o' e' hG =>
                                let ⟨_, _, t1, t2, h1, h2, hR⟩ := hInv.trHWChunkSound vid vSrc' c' w' s' o' e' hG
                                ⟨t1, t2, h1, h2, hR⟩) hEnvSrc hChk
                            have hContig : ContigHWChunks c w s tSrc 0 (tCh0 :: tsRest) := .cons hChRel0 hContigRest
                            obtain ⟨hCatEqRsh, hRshSome⟩ :=
                              evalConcat_w3_contigHWChunks_eq_reshape hc hw hs hChRel0.2.2.2.2.2.1 hContig
                            obtain ⟨inVals, tOut, hLuL, hOpEv, hSmOut, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                            rw [hInL] at hLuL
                            have hLuAll : lookupAll envLift (firstId :: restIds) = some (tCh0 :: tsRest) := by
                              simp [lookupAll, hEnvCh0, hLuRest]
                            have hInValsEq : inVals = tCh0 :: tsRest := some_eq_of_eq_some hLuL hLuAll
                            rcases hInValsEq with rfl
                            rw [hOp, hsem.viewLaw.concat_law _ _ _ _ rfl, hCatEqRsh, hRshSome] at hOpEv
                            simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hOpEv
                            rcases hOpEv with rfl
                            let idNode : IRNode CoreOp := {
                              name := s!"{nd.name}_id"
                              op := .reshape #[1, c, w, s]
                              inputs := #[vSrc]
                              outputs := #[(outId, outTy)]
                            }
                            have hEvIdNd : evalNode sem envLift idNode = some envLift1 := by
                              rw [hEnvL1]
                              exact evalNode_single (inVals := [tSrc]) rfl
                                (by dsimp only [idNode]; simp [lookupAll, hEnvSrc])
                                (by rw [hsem.viewLaw.reshape_law _ _ _ _ rfl, hRshSome]; rfl)
                                (by simpa [shapesMatch] using hSmOut)
                            refine ⟨[idNode], envLift1, by simp [idNode], by simp [evalNodes, hEvIdNd], ?_⟩
                            exact {
                              nextGe := hBase'.nextGe
                              origLt := hBase'.origLt
                              agreeOrig := hBase'.agreeOrig
                              tySound := hBase'.tySound
                              staticSound := hBase'.staticSound
                              cfSound := hBase'.cfSound
                              tr0321Sound := hBase'.tr0321Sound
                              sliceSound := hBase'.sliceSound
                              trChunkSound := hBase'.trChunkSound
                              qkvViewSound := hBase'.qkvViewSound
                              tr0132Sound := hBase'.tr0132Sound
                              sliceH2Sound := hBase'.sliceH2Sound
                              trHWChunkSound := hBase'.trHWChunkSound
                            }
                          · exact hBaseDone
                        · exact hBaseDone
                      · exact hBaseDone
                    cases hTc : vidMapGet st.trChunkMap firstId with
                    | none => exact hHwFallback
                    | some entry =>
                      rcases entry with ⟨v4d, off0, endOff0, d, s⟩
                      cases off0 with
                      | succ _ => exact hHwFallback
                      | zero =>
                        cases hOSh : outTy.shape.toList with
                        | nil => exact hBaseDone
                        | cons d0 r0 => cases d0 with
                          | zero => exact hBaseDone
                          | succ d0' => cases d0' with
                            | succ _ => exact hBaseDone
                            | zero => cases r0 with
                              | nil => exact hBaseDone
                              | cons sO r1 => cases r1 with
                                | nil => exact hBaseDone
                                | cons d2 r2 => cases d2 with
                                  | zero => exact hBaseDone
                                  | succ d2' => cases d2' with
                                    | succ _ => exact hBaseDone
                                    | zero => cases r2 with
                                      | nil => exact hBaseDone
                                      | cons dO r3 => cases r3 with
                                        | cons _ _ => exact hBaseDone
                                        | nil =>
                                          by_cases hCond : (outTy.dtype == .fp16 && s > 0 && d > 0 && sO == s && dO == d &&
                                              0 < endOff0 && endOff0 <= d &&
                                              checkContigTrChunks st.trChunkMap v4d d s restIds endOff0) = true
                                          · simp only [hCond, ↓reduceIte]
                                            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
                                            rcases hCond with ⟨⟨⟨⟨⟨⟨⟨_, hs⟩, hd⟩, hsO⟩, hdO⟩, _⟩, _⟩, hChk⟩
                                            obtain ⟨_, hVal4, t4, tTr0, hEnv4, hEnvTr0, hTcRel0⟩ :=
                                              hInv.trChunkSound firstId v4d 0 endOff0 d s hTc
                                            obtain ⟨tsRest, hLuRest, hContigRest⟩ :=
                                              checkContigTrChunks_spec (fun vid v4' o' e' d' s' hG =>
                                                let ⟨_, _, t1, t2, h1, h2, hR⟩ := hInv.trChunkSound vid v4' o' e' d' s' hG
                                                ⟨t1, t2, h1, h2, hR⟩) hEnv4 hChk
                                            have hContig : ContigTrChunks d s t4 0 (tTr0 :: tsRest) := .cons hTcRel0 hContigRest
                                            obtain ⟨tCat, hCatEv, hTrRel⟩ := evalConcat_w3_contigTrChunks hs hd hTcRel0.2.2.2.2.1 hContig
                                            obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                                            rw [hInL] at hLuL
                                            have hLuAll : lookupAll envLift (firstId :: restIds) = some (tTr0 :: tsRest) := by
                                              simp [lookupAll, hEnvTr0, hLuRest]
                                            have hInValsEq : inVals = tTr0 :: tsRest := some_eq_of_eq_some hLuL hLuAll
                                            rcases hInValsEq with rfl
                                            rw [hOp, hsem.viewLaw.concat_law _ _ _ _ rfl, hCatEv] at hOpEv
                                            simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hOpEv
                                            rcases hOpEv with rfl
                                            refine hKeepOnly { stBase with tr0321Map := vidMapSet st.tr0321Map outId (v4d, s, d) } rfl
                                              { hBase' with tr0321Sound := fun v v4 s' d' hGet => ?_ }
                                            by_cases heq : v = outId
                                            · subst heq
                                              by_cases hlt : v < st.tr0321Map.size
                                              · rw [vidMapGet_set_eq st.tr0321Map v (v4d, s, d) hlt] at hGet
                                                have hT := Option.some.inj hGet
                                                rcases Prod.mk.inj hT with ⟨rfl, hT2⟩
                                                rcases Prod.mk.inj hT2 with ⟨rfl, rfl⟩
                                                refine ⟨by simp [IRNode.outputIds, hOutL],
                                                  validLiftId_mono hVal4 (Nat.le_refl _),
                                                  t4, tCat, (hPresVal1 v4d hVal4).trans hEnv4, ?_, hTrRel⟩
                                                rw [hEnvL1, bindOutputs_single_self]
                                              · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
                                            · rw [vidMapGet_set_ne st.tr0321Map outId v (v4d, s, d) heq] at hGet
                                              exact hBase'.tr0321Sound v v4 s' d' hGet
                                          · simp only [ite_eq_right (fun h => absurd h hCond)]; exact hBaseDone
    | reshape targetSh =>
      cases hInL : nd.inputs.toList with
      | nil => exact hBaseDone
      | cons inId restIn =>
        cases restIn with
        | cons _ _ => exact hBaseDone
        | nil =>
          cases hOutL : nd.outputs.toList with
          | nil => exact hBaseDone
          | cons out0 restOut =>
            cases restOut with
            | cons _ _ => exact hBaseDone
            | nil =>
              rcases out0 with ⟨outId, outTy⟩
              dsimp only
              have hAfterRshSt1 : ∀ (st1 : LayoutLiftState),
                  st1.revNodes = nd :: st.revNodes →
                  st1.nextVid = st.nextVid →
                  LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift1 st1 →
                  let stFin := match targetSh.toList, outTy.shape.toList with
                    | [1, s, a, b], [1, sO, aO, bO] =>
                      if outTy.dtype == .fp16 && s > 0 && a > 0 && b > 0 && sO == s && aO == a && bO == b then
                        match vidMapGet st.cfTwin inId with
                        | some (vCF, s', f) =>
                          if s' == s && f == a * b then
                            { st1 with qkvViewMap := vidMapSet st1.qkvViewMap outId (vCF, s, f, 0, a, b) }
                          else st1
                        | none =>
                          match vidMapGet st.qkvViewMap inId with
                          | some (vCF, s', f, off, a', b') =>
                            if s' == s && a' * b' == a * b then
                              { st1 with qkvViewMap := vidMapSet st1.qkvViewMap outId (vCF, s, f, off, a, b) }
                            else st1
                          | none => st1
                      else st1
                    | _, _ => st1
                  ∃ newNds envLift',
                    stFin.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
                    evalNodes sem envLift newNds = some envLift' ∧
                    LiftSemInv maxId (origAvail ++ nd.outputIds) envOrig1 envLift' stFin := by
                intro st1 hSt1Rev hSt1Nv hSt1Inv
                dsimp only
                split
                · rename_i s a b sO aO bO hTShL hOShL
                  split
                  · rename_i hCond
                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
                    rcases hCond with ⟨⟨⟨⟨⟨⟨_, hs⟩, ha⟩, hb⟩, _⟩, _⟩, _⟩
                    have hTShEq : targetSh = #[1, s, a, b] := Array.toList_inj.mp (by simpa using hTShL)
                    cases hCf : vidMapGet st.cfTwin inId with
                    | some cEntry =>
                      rcases cEntry with ⟨vCF, s', f⟩
                      dsimp only
                      split
                      · rename_i hCfCond
                        simp only [Bool.and_eq_true, beq_iff_eq] at hCfCond
                        rcases hCfCond with ⟨rfl, hfEq⟩
                        obtain ⟨_, hValCF, tSD, tCF, hEnvSD, hEnvCF, hSdRel⟩ := hInv.cfSound inId vCF s' f hCf
                        obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                        rw [hInL] at hLuL; simp [lookupAll, hEnvSD] at hLuL; rcases hLuL with rfl
                        rw [hOp, hTShEq, hsem.viewLaw.reshape_law _ _ _ _ rfl] at hOpEv
                        cases hRshEv : evalReshape #[1, s', a, b] tSD with
                        | none => rw [hRshEv] at hOpEv; cases hOpEv
                        | some t4 =>
                          rw [hRshEv] at hOpEv; simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hOpEv
                          rcases hOpEv with rfl
                          have hQvRel := qkvViewRel_of_sdcf_reshape ha hb hfEq hSdRel hRshEv
                          refine hKeepOnly _ hSt1Rev { hSt1Inv with qkvViewSound := fun v vCF' s'' f'' off'' a'' b'' hGet => ?_ }
                          by_cases heq : v = outId
                          · subst heq
                            by_cases hlt : v < st1.qkvViewMap.size
                            · rw [vidMapGet_set_eq st1.qkvViewMap v (vCF, s', f, 0, a, b) hlt] at hGet
                              have hT := Option.some.inj hGet
                              rcases Prod.mk.inj hT with ⟨rfl, hT2⟩
                              rcases Prod.mk.inj hT2 with ⟨rfl, hT3⟩
                              rcases Prod.mk.inj hT3 with ⟨rfl, hT4⟩
                              rcases Prod.mk.inj hT4 with ⟨rfl, hT5⟩
                              rcases Prod.mk.inj hT5 with ⟨rfl, rfl⟩
                              refine ⟨by simp [IRNode.outputIds, hOutL],
                                hSt1Nv.symm ▸ validLiftId_mono hValCF (Nat.le_refl _),
                                tCF, t4, (hPresVal1 vCF hValCF).trans hEnvCF, ?_, hQvRel⟩
                              rw [hEnvL1, bindOutputs_single_self]
                            · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
                          · rw [vidMapGet_set_ne st1.qkvViewMap outId v (vCF, s', f, 0, a, b) heq] at hGet
                            exact hSt1Inv.qkvViewSound v vCF' s'' f'' off'' a'' b'' hGet
                      · exact hKeepOnly st1 hSt1Rev hSt1Inv
                    | none =>
                      dsimp only
                      cases hQv : vidMapGet st.qkvViewMap inId with
                      | none => exact hKeepOnly st1 hSt1Rev hSt1Inv
                      | some qEntry =>
                        rcases qEntry with ⟨vCF, s', f, off, a', b'⟩
                        dsimp only
                        split
                        · rename_i hQvCond
                          simp only [Bool.and_eq_true, beq_iff_eq] at hQvCond
                          rcases hQvCond with ⟨rfl, hProdEq⟩
                          obtain ⟨_, hValCF, tCF, tIn, hEnvCF, hEnvIn, hQvRel0⟩ := hInv.qkvViewSound inId vCF s' f off a' b' hQv
                          obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                          rw [hInL] at hLuL; simp [lookupAll, hEnvIn] at hLuL; rcases hLuL with rfl
                          rw [hOp, hTShEq, hsem.viewLaw.reshape_law _ _ _ _ rfl] at hOpEv
                          cases hRshEv : evalReshape #[1, s', a, b] tIn with
                          | none => rw [hRshEv] at hOpEv; cases hOpEv
                          | some t4 =>
                            rw [hRshEv] at hOpEv; simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hOpEv
                            rcases hOpEv with rfl
                            have hQvRel := qkvViewRel_of_reshape ha hb hProdEq.symm hQvRel0 hRshEv
                            refine hKeepOnly _ hSt1Rev { hSt1Inv with qkvViewSound := fun v vCF' s'' f'' off'' a'' b'' hGet => ?_ }
                            by_cases heq : v = outId
                            · subst heq
                              by_cases hlt : v < st1.qkvViewMap.size
                              · rw [vidMapGet_set_eq st1.qkvViewMap v (vCF, s', f, off, a, b) hlt] at hGet
                                have hT := Option.some.inj hGet
                                rcases Prod.mk.inj hT with ⟨rfl, hT2⟩
                                rcases Prod.mk.inj hT2 with ⟨rfl, hT3⟩
                                rcases Prod.mk.inj hT3 with ⟨rfl, hT4⟩
                                rcases Prod.mk.inj hT4 with ⟨rfl, hT5⟩
                                rcases Prod.mk.inj hT5 with ⟨rfl, rfl⟩
                                refine ⟨by simp [IRNode.outputIds, hOutL],
                                  hSt1Nv.symm ▸ validLiftId_mono hValCF (Nat.le_refl _),
                                  tCF, t4, (hPresVal1 vCF hValCF).trans hEnvCF, ?_, hQvRel⟩
                                rw [hEnvL1, bindOutputs_single_self]
                              · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
                            · rw [vidMapGet_set_ne st1.qkvViewMap outId v (vCF, s', f, off, a, b) heq] at hGet
                              exact hSt1Inv.qkvViewSound v vCF' s'' f'' off'' a'' b'' hGet
                        · exact hKeepOnly st1 hSt1Rev hSt1Inv
                  · exact hKeepOnly st1 hSt1Rev hSt1Inv
                · exact hKeepOnly st1 hSt1Rev hSt1Inv
              apply hAfterRshSt1
              · cases hTr : vidMapGet st.tr0321Map inId with
                | none => rfl
                | some entry =>
                  rcases entry with ⟨v4, s, d⟩
                  dsimp only; split <;> rfl
              · cases hTr : vidMapGet st.tr0321Map inId with
                | none => rfl
                | some entry =>
                  rcases entry with ⟨v4, s, d⟩
                  dsimp only; split <;> rfl
              · cases hTr : vidMapGet st.tr0321Map inId with
                | none => exact hBase'
                | some entry =>
                  rcases entry with ⟨v4, s, d⟩
                  dsimp only
                  split
                  · rename_i hCond
                    simp only [Bool.and_eq_true, beq_iff_eq] at hCond
                    rcases hCond with ⟨⟨_, hTSh⟩, _⟩
                    rcases hTSh with rfl
                    obtain ⟨_, hVal4, t4, t4t, hEnv4, hEnv4t, hTrRel⟩ := hInv.tr0321Sound inId v4 s d hTr
                    obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                    rw [hInL] at hLuL; simp [lookupAll, hEnv4t] at hLuL; rcases hLuL with rfl
                    rw [hOp, hsem.viewLaw.reshape_law _ _ _ _ rfl] at hOpEv
                    cases hRsh : evalReshape #[1, s, d] t4t with
                    | none => rw [hRsh] at hOpEv; cases hOpEv
                    | some tSD =>
                      rw [hRsh] at hOpEv; simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hOpEv
                      rcases hOpEv with rfl
                      have hRel := evalReshape_sd_of_tr0321 hTrRel hRsh
                      refine { hBase' with cfSound := fun v vCF s' d' hGet => ?_ }
                      by_cases heq : v = outId
                      · subst heq
                        by_cases hlt : v < st.cfTwin.size
                        · rw [vidMapGet_set_eq st.cfTwin v (v4, s, d) hlt] at hGet
                          have hT := Option.some.inj hGet
                          rcases Prod.mk.inj hT with ⟨rfl, hT2⟩
                          rcases Prod.mk.inj hT2 with ⟨rfl, rfl⟩
                          refine ⟨by simp [IRNode.outputIds, hOutL],
                            validLiftId_mono hVal4 (Nat.le_refl _),
                            tSD, t4, ?_, (hPresVal1 v4 hVal4).trans hEnv4, hRel⟩
                          rw [hEnvL1, bindOutputs_single_self]
                        · unfold vidMapGet vidMapSet at hGet; simp [hlt] at hGet
                      · rw [vidMapGet_set_ne st.cfTwin outId v (v4, s, d) heq] at hGet
                        exact hBase'.cfSound v vCF s' d' hGet
                  · exact hBase'
    | elemUnary uop =>
      cases hInL : nd.inputs.toList with
      | nil => exact hBaseDone
      | cons inId restIn =>
        cases restIn with
        | cons _ _ => exact hBaseDone
        | nil =>
          cases hOutL : nd.outputs.toList with
          | nil => exact hBaseDone
          | cons out0 restOut =>
            cases restOut with
            | cons _ _ => exact hBaseDone
            | nil =>
              rcases out0 with ⟨outId, outTy⟩
              dsimp only
              by_cases hWants : (vidFlagGet wantsCF outId && outTy.dtype == .fp16) = true
              · simp only [hWants, ↓reduceIte]
                have hOutDt : outTy.dtype = .fp16 := by
                  have h2 := (Bool.and_eq_true _ _ |>.mp hWants).2
                  cases hd0 : outTy.dtype with | fp16 => rfl | _ => rw [hd0] at h2; cases h2
                cases hOSh : outTy.shape.toList with
                | nil => exact hBaseDone
                | cons d0 r0 => cases d0 with
                  | zero => exact hBaseDone
                  | succ d0' => cases d0' with
                    | succ _ => exact hBaseDone
                    | zero => cases r0 with
                      | nil => exact hBaseDone
                      | cons s r1 => cases r1 with
                        | nil => exact hBaseDone
                        | cons d r2 => cases r2 with
                          | cons _ _ => exact hBaseDone
                          | nil =>
                            cases hCf : vidMapGet st.cfTwin inId with
                            | none => exact hBaseDone
                            | some entry =>
                              rcases entry with ⟨inCF, s', d'⟩
                              by_cases hCond : (s > 0 && d > 0 && s' == s && d' == d) = true
                              · simp only [hCond, ↓reduceIte]
                                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
                                rcases hCond with ⟨⟨⟨hs, hd⟩, hsEq⟩, hdEq⟩
                                rcases hsEq.symm with rfl; rcases hdEq.symm with rfl
                                obtain ⟨_, hValCF, tSD, tCF, hEnvSD, hEnvCF, hRelIn⟩ := hInv.cfSound inId inCF s d hCf
                                obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                                rw [hInL] at hLuL; simp [lookupAll, hEnvSD] at hLuL; rcases hLuL with rfl
                                have hOutTyEq : outTy = { shape := #[1, s, d], dtype := .fp16 } :=
                                  tensorType_eq_of_toList hOSh hOutDt
                                rw [hOp, hOutTyEq] at hOpEv
                                obtain ⟨xF, yF, rfl, rfl, hUEv⟩ := sem_evalOp_elemUnary_extract hsem hOpEv
                                obtain ⟨xCFF, rfl⟩ := sdcfRel_right_liftFp16 hRelIn
                                obtain ⟨yCF, hUCF, hRelOut⟩ := evalCoreUnary_cf hRelIn hUEv
                                let cfNode : IRNode CoreOp := {
                                  name := s!"{nd.name}_cf"
                                  op := .elemUnary uop
                                  inputs := #[inCF]
                                  outputs := #[(st.nextVid, { shape := #[1, d, 1, s], dtype := .fp16 })]
                                }
                                let envLift2 := bindOutputs envLift1
                                  [(st.nextVid, { shape := #[1, d, 1, s], dtype := .fp16 })] [liftFp16Tensor yCF]
                                have hEnvL1_CF : envLift1 inCF = some (liftFp16Tensor xCFF) :=
                                  (hPresVal1 inCF hValCF).trans hEnvCF
                                have hEvCF : evalNode sem envLift1 cfNode = some envLift2 :=
                                  evalNode_single (inVals := [liftFp16Tensor xCFF]) rfl
                                    (by dsimp only [cfNode]; simp [lookupAll, hEnvL1_CF])
                                    (sem_evalOp_elemUnary_mk hsem hUCF) hRelOut.2.2.2.1
                                have hOutLtNv : outId < st.nextVid :=
                                  Nat.lt_of_lt_of_le (hNdLt outId (by simp [IRNode.outputIds, hOutL])) hInv.nextGe
                                refine ⟨[nd, cfNode], envLift2, by simp [cfNode], by simp [evalNodes, hEvNdLift, hEvCF], ?_⟩
                                simpa only [hOp] using liftSemInv_add_fresh_cf hBase' (by dsimp only [stBase]; omega)
                                  (fun v hlt => bindOutputs_single_ne envLift1 st.nextVid _ _ (by dsimp only [stBase] at hlt; omega))
                                  (by simp [IRNode.outputIds, hOutL])
                                  ⟨hInv.nextGe, by omega⟩
                                  (by rw [bindOutputs_single_ne envLift1 st.nextVid _ _ (Nat.ne_of_lt hOutLtNv), hEnvL1, bindOutputs_single_self])
                                  (bindOutputs_single_self ..) hRelOut
                              · simp only [ite_eq_right (fun h => absurd h hCond)]; exact hBaseDone
              · simp only [ite_eq_right (fun h => absurd h hWants)]; exact hBaseDone
    | lut act =>
      cases hInL : nd.inputs.toList with
      | nil => exact hBaseDone
      | cons inId restIn =>
        cases restIn with
        | cons _ _ => exact hBaseDone
        | nil =>
          cases hOutL : nd.outputs.toList with
          | nil => exact hBaseDone
          | cons out0 restOut =>
            cases restOut with
            | cons _ _ => exact hBaseDone
            | nil =>
              rcases out0 with ⟨outId, outTy⟩
              dsimp only
              by_cases hWants : (vidFlagGet wantsCF outId && outTy.dtype == .fp16) = true
              · simp only [hWants, ↓reduceIte]
                have hOutDt : outTy.dtype = .fp16 := by
                  have h2 := (Bool.and_eq_true _ _ |>.mp hWants).2
                  cases hd0 : outTy.dtype with | fp16 => rfl | _ => rw [hd0] at h2; cases h2
                cases hOSh : outTy.shape.toList with
                | nil => exact hBaseDone
                | cons d0 r0 => cases d0 with
                  | zero => exact hBaseDone
                  | succ d0' => cases d0' with
                    | succ _ => exact hBaseDone
                    | zero => cases r0 with
                      | nil => exact hBaseDone
                      | cons s r1 => cases r1 with
                        | nil => exact hBaseDone
                        | cons d r2 => cases r2 with
                          | cons _ _ => exact hBaseDone
                          | nil =>
                            cases hCf : vidMapGet st.cfTwin inId with
                            | none => exact hBaseDone
                            | some entry =>
                              rcases entry with ⟨inCF, s', d'⟩
                              by_cases hCond : (s > 0 && d > 0 && s' == s && d' == d) = true
                              · simp only [hCond, ↓reduceIte]
                                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
                                rcases hCond with ⟨⟨⟨hs, hd⟩, hsEq⟩, hdEq⟩
                                rcases hsEq.symm with rfl; rcases hdEq.symm with rfl
                                obtain ⟨_, hValCF, tSD, tCF, hEnvSD, hEnvCF, hRelIn⟩ := hInv.cfSound inId inCF s d hCf
                                obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                                rw [hInL] at hLuL; simp [lookupAll, hEnvSD] at hLuL; rcases hLuL with rfl
                                have hOutTyEq : outTy = { shape := #[1, s, d], dtype := .fp16 } :=
                                  tensorType_eq_of_toList hOSh hOutDt
                                rw [hOp, hOutTyEq] at hOpEv
                                obtain ⟨xF, rfl⟩ := sem_evalOp_lut_extract_fp16 hsem hOpEv
                                obtain ⟨xCFF, rfl⟩ := sdcfRel_right_liftFp16 hRelIn
                                obtain ⟨yCF, hLutCF, hRelOut⟩ := evalCoreLut_cf hsem hRelIn hOpEv
                                let cfNode : IRNode CoreOp := {
                                  name := s!"{nd.name}_cf"
                                  op := .lut act
                                  inputs := #[inCF]
                                  outputs := #[(st.nextVid, { shape := #[1, d, 1, s], dtype := .fp16 })]
                                }
                                let envLift2 := bindOutputs envLift1
                                  [(st.nextVid, { shape := #[1, d, 1, s], dtype := .fp16 })] [yCF]
                                have hEnvL1_CF : envLift1 inCF = some (liftFp16Tensor xCFF) :=
                                  (hPresVal1 inCF hValCF).trans hEnvCF
                                have hEvCF : evalNode sem envLift1 cfNode = some envLift2 :=
                                  evalNode_single (inVals := [liftFp16Tensor xCFF]) rfl
                                    (by dsimp only [cfNode]; simp [lookupAll, hEnvL1_CF])
                                    hLutCF hRelOut.2.2.2.1
                                have hOutLtNv : outId < st.nextVid :=
                                  Nat.lt_of_lt_of_le (hNdLt outId (by simp [IRNode.outputIds, hOutL])) hInv.nextGe
                                refine ⟨[nd, cfNode], envLift2, by simp [cfNode], by simp [evalNodes, hEvNdLift, hEvCF], ?_⟩
                                simpa only [hOp] using liftSemInv_add_fresh_cf hBase' (by dsimp only [stBase]; omega)
                                  (fun v hlt => bindOutputs_single_ne envLift1 st.nextVid _ _ (by dsimp only [stBase] at hlt; omega))
                                  (by simp [IRNode.outputIds, hOutL])
                                  ⟨hInv.nextGe, by omega⟩
                                  (by rw [bindOutputs_single_ne envLift1 st.nextVid _ _ (Nat.ne_of_lt hOutLtNv), hEnvL1, bindOutputs_single_self])
                                  (bindOutputs_single_self ..) hRelOut
                              · simp only [ite_eq_right (fun h => absurd h hCond)]; exact hBaseDone
              · simp only [ite_eq_right (fun h => absurd h hWants)]; exact hBaseDone
    | elemBinary bop =>
      cases hInL : nd.inputs.toList with
      | nil => exact hBaseDone
      | cons aId rIn1 => cases rIn1 with
        | nil => exact hBaseDone
        | cons bId rIn2 => cases rIn2 with
          | cons _ _ => exact hBaseDone
          | nil =>
            cases hOutL : nd.outputs.toList with
            | nil => exact hBaseDone
            | cons out0 restOut => cases restOut with
              | cons _ _ => exact hBaseDone
              | nil =>
                rcases out0 with ⟨outId, outTy⟩
                dsimp only
                by_cases hWants : (vidFlagGet wantsCF outId && outTy.dtype == .fp16) = true
                · simp only [hWants, ↓reduceIte]
                  have hOutDt : outTy.dtype = .fp16 := by
                    have h2 := (Bool.and_eq_true _ _ |>.mp hWants).2
                    cases hd0 : outTy.dtype with | fp16 => rfl | _ => rw [hd0] at h2; cases h2
                  cases hOSh : outTy.shape.toList with
                  | nil => exact hBaseDone
                  | cons d0 r0 => cases d0 with
                    | zero => exact hBaseDone
                    | succ d0' => cases d0' with
                      | succ _ => exact hBaseDone
                      | zero => cases r0 with
                        | nil => exact hBaseDone
                        | cons s r1 => cases r1 with
                          | nil => exact hBaseDone
                          | cons d r2 => cases r2 with
                            | cons _ _ => exact hBaseDone
                            | nil =>
                              by_cases hPosSD : (s > 0 && d > 0) = true
                              · simp only [hPosSD, ↓reduceIte]
                                have hOutTyEq : outTy = { shape := #[1, s, d], dtype := .fp16 } :=
                                  tensorType_eq_of_toList hOSh hOutDt
                                have hOutLtNv : outId < st.nextVid :=
                                  Nat.lt_of_lt_of_le (hNdLt outId (by simp [IRNode.outputIds, hOutL])) hInv.nextGe
                                cases hCfA : vidMapGet st.cfTwin aId with
                                | some eA =>
                                  rcases eA with ⟨aCF, sA, dA⟩
                                  cases hCfB : vidMapGet st.cfTwin bId with
                                  | some eB =>
                                    rcases eB with ⟨bCF, sB, dB⟩
                                    by_cases hEqAB : (sA == s && dA == d && sB == s && dB == d) = true
                                    · simp only [hEqAB, ↓reduceIte]
                                      simp only [Bool.and_eq_true, beq_iff_eq] at hEqAB
                                      rcases hEqAB with ⟨⟨⟨hSA, hDA⟩, hSB⟩, hDB⟩
                                      rcases hSA.symm with rfl; rcases hDA.symm with rfl
                                      rcases hSB.symm with rfl; rcases hDB.symm with rfl
                                      obtain ⟨_, hValA, tASD, tACF, hEnvASD, hEnvACF, hRelA⟩ := hInv.cfSound aId aCF s d hCfA
                                      obtain ⟨_, hValB, tBSD, tBCF, hEnvBSD, hEnvBCF, hRelB⟩ := hInv.cfSound bId bCF s d hCfB
                                      obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                                      rw [hInL] at hLuL; simp [lookupAll, hEnvASD, hEnvBSD] at hLuL; rcases hLuL with rfl
                                      rw [hOp, hOutTyEq] at hOpEv
                                      obtain ⟨aF, bF, yF, rfl, rfl, rfl, hBEv⟩ := sem_evalOp_elemBinary_extract hsem hOpEv
                                      obtain ⟨aCFF, rfl⟩ := sdcfRel_right_liftFp16 hRelA
                                      obtain ⟨bCFF, rfl⟩ := sdcfRel_right_liftFp16 hRelB
                                      obtain ⟨yCF, hBCF, hRelOut⟩ := evalCoreBinary_cf_both hRelA hRelB hBEv
                                      let cfNode : IRNode CoreOp := {
                                        name := s!"{nd.name}_cf"
                                        op := .elemBinary bop
                                        inputs := #[aCF, bCF]
                                        outputs := #[(st.nextVid, { shape := #[1, d, 1, s], dtype := .fp16 })]
                                      }
                                      let envLift2 := bindOutputs envLift1
                                        [(st.nextVid, { shape := #[1, d, 1, s], dtype := .fp16 })] [liftFp16Tensor yCF]
                                      have hEnvL1_A : envLift1 aCF = some (liftFp16Tensor aCFF) :=
                                        (hPresVal1 aCF hValA).trans hEnvACF
                                      have hEnvL1_B : envLift1 bCF = some (liftFp16Tensor bCFF) :=
                                        (hPresVal1 bCF hValB).trans hEnvBCF
                                      have hEvCF : evalNode sem envLift1 cfNode = some envLift2 :=
                                        evalNode_single (inVals := [liftFp16Tensor aCFF, liftFp16Tensor bCFF]) rfl
                                          (by dsimp only [cfNode]; simp [lookupAll, hEnvL1_A, hEnvL1_B])
                                          (sem_evalOp_elemBinary_mk hsem hBCF) hRelOut.2.2.2.1
                                      refine ⟨[nd, cfNode], envLift2, by simp [cfNode], by simp [evalNodes, hEvNdLift, hEvCF], ?_⟩
                                      exact liftSemInv_add_fresh_cf hBase' (by dsimp only [stBase]; omega)
                                        (fun v hlt => bindOutputs_single_ne envLift1 st.nextVid _ _ (by dsimp only [stBase] at hlt; omega))
                                        (by simp [IRNode.outputIds, hOutL])
                                        ⟨hInv.nextGe, by omega⟩
                                        (by rw [bindOutputs_single_ne envLift1 st.nextVid _ _ (Nat.ne_of_lt hOutLtNv), hEnvL1, bindOutputs_single_self])
                                        (bindOutputs_single_self ..) hRelOut
                                    · simp only [ite_eq_right (fun h => absurd h hEqAB)]; exact hBaseDone
                                  | none =>
                                    by_cases hEqA : (sA == s && dA == d) = true
                                    · simp only [hEqA, ↓reduceIte]
                                      simp only [Bool.and_eq_true, beq_iff_eq] at hEqA
                                      rcases hEqA with ⟨hSA, hDA⟩
                                      rcases hSA.symm with rfl; rcases hDA.symm with rfl
                                      cases hStB : vidMapGet st.staticMap bId with
                                      | none => exact hBaseDone
                                      | some bInfo =>
                                        dsimp only
                                        cases hCls : classifyBinaryConstCF s d bInfo with
                                        | none => exact hBaseDone
                                        | some clsRes =>
                                          rcases clsRes with ⟨kind, cSh, cBytes⟩
                                          dsimp only
                                          obtain ⟨_, hValA, tASD, tACF, hEnvASD, hEnvACF, hRelA⟩ := hInv.cfSound aId aCF s d hCfA
                                          obtain ⟨_, tBSD, hEnvBSD, hRelStB⟩ := hInv.staticSound bId bInfo hStB
                                          obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                                          rw [hInL] at hLuL; simp [lookupAll, hEnvASD, hEnvBSD] at hLuL; rcases hLuL with rfl
                                          rw [hOp, hOutTyEq] at hOpEv
                                          obtain ⟨aF, bF, yF, rfl, rfl, rfl, hBEv⟩ := sem_evalOp_elemBinary_extract hsem hOpEv
                                          obtain ⟨aCFF, rfl⟩ := sdcfRel_right_liftFp16 hRelA
                                          obtain ⟨_, _, hCPos⟩ := classifyBinaryConstCF_pos hCls
                                          obtain ⟨_, _, _, _, hCSz, _⟩ := classifyBinaryConstCF_spec hCls hRelStB
                                          obtain ⟨yCF, hBCF, hRelOut⟩ := evalCoreBinary_cf_constRight hRelA hRelStB hCls hBEv
                                          let cCF : TensorVal UInt16 := {
                                            shape := cSh.toList
                                            data := fun idx => (f16BytesToWords cBytes).getD idx.val 0x0000
                                          }
                                          let cNode : IRNode CoreOp := {
                                            name := s!"{nd.name}_cfb"
                                            op := .const (.fp16 cBytes)
                                            inputs := #[]
                                            outputs := #[(st.nextVid, { shape := cSh, dtype := .fp16 })]
                                          }
                                          let cfNode : IRNode CoreOp := {
                                            name := s!"{nd.name}_cf"
                                            op := .elemBinary bop
                                            inputs := #[aCF, st.nextVid]
                                            outputs := #[(st.nextVid + 1, { shape := #[1, d, 1, s], dtype := .fp16 })]
                                          }
                                          let envLift2 := bindOutputs envLift1 [(st.nextVid, { shape := cSh, dtype := .fp16 })] [liftFp16Tensor cCF]
                                          let envLift3 := bindOutputs envLift2 [(st.nextVid + 1, { shape := #[1, d, 1, s], dtype := .fp16 })] [liftFp16Tensor yCF]
                                          have hEvC : evalNode sem envLift1 cNode = some envLift2 :=
                                            evalNode_single rfl rfl (sem_evalOp_const_fp16 hsem cBytes cSh hCPos hCSz) rfl
                                          have hACFNe : aCF ≠ st.nextVid := Nat.ne_of_lt hValA.1
                                          have hEnv2_A : envLift2 aCF = some (liftFp16Tensor aCFF) := by
                                            dsimp only [envLift2]
                                            rw [bindOutputs_single_ne _ st.nextVid _ _ hACFNe, hPresVal1 aCF hValA, hEnvACF]
                                          have hEnv2_C : envLift2 st.nextVid = some (liftFp16Tensor cCF) := bindOutputs_single_self ..
                                          have hEvCF : evalNode sem envLift2 cfNode = some envLift3 :=
                                            evalNode_single (inVals := [liftFp16Tensor aCFF, liftFp16Tensor cCF]) rfl
                                              (by dsimp only [cfNode]; simp [lookupAll, hEnv2_A, hEnv2_C])
                                              (sem_evalOp_elemBinary_mk hsem hBCF) hRelOut.2.2.2.1
                                          have hPres3 : ∀ v : Nat, v < stBase.nextVid → envLift3 v = envLift1 v := fun v hlt => by
                                            dsimp only [stBase] at hlt
                                            dsimp only [envLift3, envLift2]
                                            rw [bindOutputs_single_ne _ (st.nextVid + 1) _ _ (by omega),
                                                bindOutputs_single_ne _ st.nextVid _ _ (by omega)]
                                          refine ⟨[nd, cNode, cfNode], envLift3, by simp [cNode, cfNode],
                                            by simp [evalNodes, hEvNdLift, hEvC, hEvCF], ?_⟩
                                          exact liftSemInv_add_fresh_cf hBase' (by dsimp only [stBase]; omega) hPres3
                                            (by simp [IRNode.outputIds, hOutL])
                                            ⟨by have := hInv.nextGe; omega, by omega⟩
                                            (by rw [hPres3 outId hOutLtNv, hEnvL1, bindOutputs_single_self])
                                            (bindOutputs_single_self ..) hRelOut
                                    · simp only [ite_eq_right (fun h => absurd h hEqA)]; exact hBaseDone
                                | none =>
                                  cases hCfB : vidMapGet st.cfTwin bId with
                                  | none => exact hBaseDone
                                  | some eB =>
                                    rcases eB with ⟨bCF, sB, dB⟩
                                    by_cases hEqB : (sB == s && dB == d) = true
                                    · simp only [hEqB, ↓reduceIte]
                                      simp only [Bool.and_eq_true, beq_iff_eq] at hEqB
                                      rcases hEqB with ⟨hSB, hDB⟩
                                      rcases hSB.symm with rfl; rcases hDB.symm with rfl
                                      cases hStA : vidMapGet st.staticMap aId with
                                      | none => exact hBaseDone
                                      | some aInfo =>
                                        dsimp only
                                        cases hCls : classifyBinaryConstCF s d aInfo with
                                        | none => exact hBaseDone
                                        | some clsRes =>
                                          rcases clsRes with ⟨kind, cSh, cBytes⟩
                                          dsimp only
                                          obtain ⟨_, hValB, tBSD, tBCF, hEnvBSD, hEnvBCF, hRelB⟩ := hInv.cfSound bId bCF s d hCfB
                                          obtain ⟨_, tASD, hEnvASD, hRelStA⟩ := hInv.staticSound aId aInfo hStA
                                          obtain ⟨inVals, tOut, hLuL, hOpEv, _, hEnvL1⟩ := evalNode_single_extract hOutL hEvNdLift
                                          rw [hInL] at hLuL; simp [lookupAll, hEnvASD, hEnvBSD] at hLuL; rcases hLuL with rfl
                                          rw [hOp, hOutTyEq] at hOpEv
                                          obtain ⟨aF, bF, yF, rfl, rfl, rfl, hBEv⟩ := sem_evalOp_elemBinary_extract hsem hOpEv
                                          obtain ⟨bCFF, rfl⟩ := sdcfRel_right_liftFp16 hRelB
                                          obtain ⟨_, _, hCPos⟩ := classifyBinaryConstCF_pos hCls
                                          obtain ⟨_, _, _, _, hCSz, _⟩ := classifyBinaryConstCF_spec hCls hRelStA
                                          obtain ⟨yCF, hBCF, hRelOut⟩ := evalCoreBinary_cf_constLeft hRelB hRelStA hCls hBEv
                                          let cCF : TensorVal UInt16 := {
                                            shape := cSh.toList
                                            data := fun idx => (f16BytesToWords cBytes).getD idx.val 0x0000
                                          }
                                          let cNode : IRNode CoreOp := {
                                            name := s!"{nd.name}_cfa"
                                            op := .const (.fp16 cBytes)
                                            inputs := #[]
                                            outputs := #[(st.nextVid, { shape := cSh, dtype := .fp16 })]
                                          }
                                          let cfNode : IRNode CoreOp := {
                                            name := s!"{nd.name}_cf"
                                            op := .elemBinary bop
                                            inputs := #[st.nextVid, bCF]
                                            outputs := #[(st.nextVid + 1, { shape := #[1, d, 1, s], dtype := .fp16 })]
                                          }
                                          let envLift2 := bindOutputs envLift1 [(st.nextVid, { shape := cSh, dtype := .fp16 })] [liftFp16Tensor cCF]
                                          let envLift3 := bindOutputs envLift2 [(st.nextVid + 1, { shape := #[1, d, 1, s], dtype := .fp16 })] [liftFp16Tensor yCF]
                                          have hEvC : evalNode sem envLift1 cNode = some envLift2 :=
                                            evalNode_single rfl rfl (sem_evalOp_const_fp16 hsem cBytes cSh hCPos hCSz) rfl
                                          have hBCFNe : bCF ≠ st.nextVid := Nat.ne_of_lt hValB.1
                                          have hEnv2_B : envLift2 bCF = some (liftFp16Tensor bCFF) := by
                                            dsimp only [envLift2]
                                            rw [bindOutputs_single_ne _ st.nextVid _ _ hBCFNe, hPresVal1 bCF hValB, hEnvBCF]
                                          have hEnv2_C : envLift2 st.nextVid = some (liftFp16Tensor cCF) := bindOutputs_single_self ..
                                          have hEvCF : evalNode sem envLift2 cfNode = some envLift3 :=
                                            evalNode_single (inVals := [liftFp16Tensor cCF, liftFp16Tensor bCFF]) rfl
                                              (by dsimp only [cfNode]; simp [lookupAll, hEnv2_C, hEnv2_B])
                                              (sem_evalOp_elemBinary_mk hsem hBCF) hRelOut.2.2.2.1
                                          have hPres3 : ∀ v : Nat, v < stBase.nextVid → envLift3 v = envLift1 v := fun v hlt => by
                                            dsimp only [stBase] at hlt
                                            dsimp only [envLift3, envLift2]
                                            rw [bindOutputs_single_ne _ (st.nextVid + 1) _ _ (by omega),
                                                bindOutputs_single_ne _ st.nextVid _ _ (by omega)]
                                          refine ⟨[nd, cNode, cfNode], envLift3, by simp [cNode, cfNode],
                                            by simp [evalNodes, hEvNdLift, hEvC, hEvCF], ?_⟩
                                          exact liftSemInv_add_fresh_cf hBase' (by dsimp only [stBase]; omega) hPres3
                                            (by simp [IRNode.outputIds, hOutL])
                                            ⟨by have := hInv.nextGe; omega, by omega⟩
                                            (by rw [hPres3 outId hOutLtNv, hEnvL1, bindOutputs_single_self])
                                            (bindOutputs_single_self ..) hRelOut
                                    · simp only [ite_eq_right (fun h => absurd h hEqB)]; exact hBaseDone
                              · simp only [ite_eq_right (fun h => absurd h hPosSD)]; exact hBaseDone
                · simp only [ite_eq_right (fun h => absurd h hWants)]; exact hBaseDone
    | _ => exact hBaseDone

private theorem layoutLiftNodes_sound {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) (wantsCF : Array Bool) (maxId : Nat) :
    ∀ (nds : List (IRNode CoreOp)) (origAvail : List Nat)
      (envOrig envOrigFinal envLift : Env CoreQuantScalar) (st : LayoutLiftState),
      LiftSemInv maxId origAvail envOrig envLift st →
      (origAvail ++ nds.flatMap IRNode.outputIds).Nodup →
      (∀ v : Nat, v ∈ nds.flatMap IRNode.outputIds → v < maxId) →
      (∀ i (hi : i < nds.length), ∀ v : Nat, v ∈ nds[i].inputs.toList →
        v ∈ origAvail ++ (nds.take i).flatMap IRNode.outputIds) →
      evalNodes sem envOrig nds = some envOrigFinal →
      let stFinal := layoutLiftNodes wantsCF st nds
      ∃ newNds envLiftFinal,
        stFinal.revNodes.reverse = st.revNodes.reverse ++ newNds ∧
        evalNodes sem envLift newNds = some envLiftFinal ∧
        LiftSemInv maxId (origAvail ++ nds.flatMap IRNode.outputIds) envOrigFinal envLiftFinal stFinal := by
  intro nds
  induction nds with
  | nil =>
    intro origAvail envOrig envOrigFinal envLift st hInv _ _ _ hEv
    simp only [evalNodes, Option.some.injEq] at hEv
    rcases hEv with rfl
    exact ⟨[], envLift, by simp [layoutLiftNodes], rfl, by simpa [layoutLiftNodes] using hInv⟩
  | cons nd rest ih =>
    intro origAvail envOrig envOrigFinal envLift st hInv hNodup hLt hDef hEv
    unfold evalNodes at hEv
    cases hEvNd : evalNode sem envOrig nd with
    | none => rw [hEvNd] at hEv; cases hEv
    | some envOrig1 =>
      rw [hEvNd] at hEv
      have hNodup' : ((origAvail ++ nd.outputIds) ++ rest.flatMap IRNode.outputIds).Nodup := by
        simpa [List.flatMap_cons, List.append_assoc] using hNodup
      have hNdNodup : nd.outputIds.Nodup :=
        ((List.nodup_append.mp (List.nodup_append.mp hNodup').1).2.1)
      have hNdDisj : ∀ v : Nat, v ∈ nd.outputIds → v ∉ origAvail := fun v hv hAv =>
        (List.nodup_append.mp (List.nodup_append.mp hNodup').1).2.2 v hAv v hv rfl
      have hNdLt : ∀ v : Nat, v ∈ nd.outputIds → v < maxId := fun v hv =>
        hLt v (List.mem_append_left _ hv)
      have hNdIn : ∀ v : Nat, v ∈ nd.inputs.toList → v ∈ origAvail := fun v hv => by
        have h0 := hDef 0 (Nat.zero_lt_succ _) v hv
        simpa using h0
      obtain ⟨new1, envLift1, hRev1, hEv1, hInv1⟩ :=
        layoutLiftStep_sound hsem wantsCF hInv hNdNodup hNdDisj hNdLt hNdIn hEvNd
      have hLtRest : ∀ v : Nat, v ∈ rest.flatMap IRNode.outputIds → v < maxId := fun v hv =>
        hLt v (List.mem_append_right _ hv)
      have hDefRest : ∀ i (hi : i < rest.length), ∀ v : Nat, v ∈ rest[i].inputs.toList →
          v ∈ (origAvail ++ nd.outputIds) ++ (rest.take i).flatMap IRNode.outputIds := by
        intro i hi v hv
        have h := hDef (i + 1) (Nat.succ_lt_succ hi) v hv
        simpa [List.take_succ_cons, List.flatMap_cons, List.append_assoc] using h
      obtain ⟨new2, envLiftFinal, hRev2, hEv2, hInvFinal⟩ :=
        ih (origAvail ++ nd.outputIds) envOrig1 envOrigFinal envLift1
          (layoutLiftStep wantsCF st nd) hInv1 hNodup' hLtRest hDefRest hEv
      refine ⟨new1 ++ new2, envLiftFinal, ?_, ?_, ?_⟩
      · rw [layoutLiftNodes, hRev2, hRev1, List.append_assoc]
      · rw [evalNodes_append, hEv1]; exact hEv2
      · simpa [layoutLiftNodes, List.flatMap_cons, List.append_assoc] using hInvFinal

/-- Raw `layoutLiftRawWith` forward semantic refinement (`SemRefines`) for any semantics
    satisfying `LayoutLiftSem`. -/
theorem layoutLiftRawWith_sound {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) (g : SSAGraph CoreOp) (wantsCF : Array Bool) (hwf : WellFormed g) :
    SemRefines sem g (layoutLiftRawWith g wantsCF) := by
  refine semRefines_of_same_inputs rfl fun env finalOrig hInMatch hEvOrig => ?_
  let maxId := maxVidInGraph g
  let initSt : LayoutLiftState := {
    nextVid := maxId
    tyMap := initInputTypes maxId g.inputs.toList
    staticMap := Array.replicate maxId none
    cfTwin := Array.replicate maxId none
    tr0321Map := Array.replicate maxId none
    sliceC1Map := Array.replicate maxId none
    trChunkMap := Array.replicate maxId none
    qkvViewMap := Array.replicate maxId none
    tr0132Map := Array.replicate maxId none
    sliceH2Map := Array.replicate maxId none
    trHWChunkMap := Array.replicate maxId none
    revNodes := []
  }
  have hInNodup : g.inputIds.Nodup := (List.nodup_append.mp hwf.uniqueIds).1
  have hInitInv : LiftSemInv maxId g.inputIds env env initSt := {
    nextGe := Nat.le_refl _
    origLt := fun v hv => maxVidInGraph_gt_of_mem_allDefinedIds g (List.mem_append_left _ hv)
    agreeOrig := fun _ _ => rfl
    tySound := initInputTypes_sound g.inputs.toList hInMatch hInNodup
    staticSound := fun _ _ h => by simp [initSt, vidMapGet_replicate_none] at h
    cfSound := fun _ _ _ _ h => by simp [initSt, vidMapGet_replicate_none] at h
    tr0321Sound := fun _ _ _ _ h => by simp [initSt, vidMapGet_replicate_none] at h
    sliceSound := fun _ _ _ _ _ _ h => by simp [initSt, vidMapGet_replicate_none] at h
    trChunkSound := fun _ _ _ _ _ _ h => by simp [initSt, vidMapGet_replicate_none] at h
    qkvViewSound := fun _ _ _ _ _ _ _ h => by simp [initSt, vidMapGet_replicate_none] at h
    tr0132Sound := fun _ _ _ _ _ h => by simp [initSt, vidMapGet_replicate_none] at h
    sliceH2Sound := fun _ _ _ _ _ _ _ h => by simp [initSt, vidMapGet_replicate_none] at h
    trHWChunkSound := fun _ _ _ _ _ _ _ h => by simp [initSt, vidMapGet_replicate_none] at h
  }
  have hLtNodes : ∀ v : Nat, v ∈ g.nodes.toList.flatMap IRNode.outputIds → v < maxId := fun v hv =>
    maxVidInGraph_gt_of_mem_allDefinedIds g (List.mem_append_right _ hv)
  have hDefNodes : ∀ i (hi : i < g.nodes.toList.length), ∀ v : Nat, v ∈ g.nodes.toList[i].inputs.toList →
      v ∈ g.inputIds ++ (g.nodes.toList.take i).flatMap IRNode.outputIds := by
    intro i hi v hv
    have hi' : i < g.nodes.size := Array.length_toList ▸ hi
    have hv' : v ∈ g.nodes[i].inputs.toList := by simpa [Array.getElem_toList] using hv
    have h := hwf.defBeforeUse i hi' v hv'
    simpa [SSAGraph.allDefinedIdsBefore, SSAGraph.inputIds] using h
  obtain ⟨newNds, envLiftFinal, hRev, hEvLift, hInvFinal⟩ :=
    layoutLiftNodes_sound hsem wantsCF maxId g.nodes.toList g.inputIds env finalOrig env initSt
      hInitInv hwf.uniqueIds hLtNodes hDefNodes hEvOrig
  have hNodesEq : (layoutLiftRawWith g wantsCF).nodes.toList = newNds := by
    dsimp only [layoutLiftRawWith]
    rw [List.toList_toArray]
    have hRev' : (layoutLiftNodes wantsCF initSt g.nodes.toList).revNodes.reverse = newNds := by
      simpa [initSt] using hRev
    exact hRev'
  refine ⟨envLiftFinal, hNodesEq ▸ hEvLift, ?_⟩
  exact lookupAll_congr_mem fun v hv =>
    hInvFinal.agreeOrig v (hwf.outputsValid v hv)

/-- Exact 0-ULP forward semantic preservation (`PreservesSem`) of `layoutLiftCore`
    for any CoreIR semantics satisfying `LayoutLiftSem` (covering both `coreFp16QuantSem`
    and `onnxCoreQuantSem`). -/
theorem layoutLiftCore_sound {sem : OpSemantics CoreOp CoreQuantScalar}
    (hsem : LayoutLiftSem sem) :
    PreservesSem sem layoutLiftCore := by
  intro g hwf env outs hEv
  have hRaw := layoutLiftRawWith_sound hsem g (buildWantsCF g (maxVidInGraph g)) hwf env outs hEv
  have hWfRaw := wellFormed_layoutLiftRawWith g (buildWantsCF g (maxVidInGraph g)) hwf
  exact evalGraph_dce sem _ hWfRaw env outs hRaw

/-- Exact 0-ULP forward semantic preservation of `layoutLiftCore` under `coreFp16QuantSem`. -/
theorem layoutLiftCore_sound_coreFp16QuantSem :
    PreservesSem coreFp16QuantSem layoutLiftCore :=
  layoutLiftCore_sound coreFp16QuantSem_layoutLiftSem

end Vane.Proofs

