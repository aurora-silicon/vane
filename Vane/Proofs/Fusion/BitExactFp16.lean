module

public import Vane.Spec.FrozenFusion
import all Vane.IR.Passes.CoreFuse
import Vane.Proofs.Fp16Helpers
import Vane.Proofs.ProofHelpers
import Vane.Proofs.CoreIR
import Vane.Proofs.ViewSimplify
import Vane.Proofs.CoreFuse
import Vane.Proofs.Fusion.Helpers
import Vane.Proofs.Fusion.MatmulCore

public section

namespace Vane.Proofs

open Vane.Float16
open Vane.Conv
open Vane.Lut
open Vane.IR
open Vane.Ane
open Vane.Verify
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs
open Vane.Proofs.Fp16Helpers
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 6. Bit-Exact `coreFp16Sem` Proofs (Group 1) & E2E Concurrent HWX Composition
-- ============================================================================

-- 6a. `q15ToFp16` normalization & non-NaN properties

theorem uint16_exp_ne_31_of_and_ne {v : UInt16} (hfin : (v &&& 0x7c00) ≠ 0x7c00) :
    ((v >>> 10) &&& 0x1f).toNat ≠ 31 := by
  rw [u16_expRaw_toNat]; intro h31
  have hiff := u16_and_7c00_eq_iff v
  rw [beq_eq_false_iff_ne.mpr hfin] at hiff
  have hge : 31744 ≤ v.toNat % 32768 := by
    rw [show (31744 : Nat) = 31 * 1024 from rfl, ← h31]; exact Nat.div_mul_le_self _ 1024
  exact absurd hge (of_decide_eq_false hiff.symm)

theorem f16ToExtRaw_eq_f16ToExt_of_fin_norm {v : UInt16}
    (hfin : (v &&& 0x7c00) ≠ 0x7c00) (hneNeg0 : v ≠ 0x8000) :
    f16ToExtRaw v = f16ToExt v := by
  have hnorm : neNorm v = v := neNorm_of_fin_ne_negZero hfin hneNeg0
  unfold f16ToExtRaw f16ToExt; rw [hnorm]
  have hZeroIff : ((v &&& 0x7fff) == 0) = (v == 0) := by
    by_cases hv0 : v = 0
    · subst hv0; rfl
    · have h2 : ((v &&& 0x7fff) == 0) = false :=
        beq_eq_false_iff_ne.mpr fun hand =>
          (u16_and_7fff_eq_zero hand).elim hv0 hneNeg0
      rw [beq_eq_false_iff_ne.mpr hv0, h2]
  rw [hZeroIff]; dsimp only
  by_cases hv0 : (v == 0) = true
  · simp only [hv0, ↓reduceIte]
  · simp only [hv0, beq_eq_false_iff_ne.mpr (uint16_exp_ne_31_of_and_ne hfin), Bool.false_eq_true, ↓reduceIte]

theorem preScale_ge_one_props {p : UInt16}
    (hfin : isFiniteNormF16 p = true) (hge : (p &&& 0x7fff) ≥ 0x3c00) :
    (p &&& 0x7c00) ≠ 0x7c00 ∧ p ≠ 0x8000 ∧
    (f16ToExt p).isInf = false ∧ 1024 ≤ (f16ToExt p).mant ∧ (-10 : Int) ≤ (f16ToExt p).exp := by
  unfold isFiniteNormF16 f16IsFinite at hfin
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hfin
  obtain ⟨hneInf, hnorm⟩ := hfin
  have hneNeg0 : p ≠ 0x8000 := fun heq => by subst heq; cases hnorm
  have hpNe0 : p ≠ 0 := fun heq => by
    subst heq; exact Nat.not_le_of_gt (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)) hge
  have hexpGe15 : 15 ≤ ((p >>> 10) &&& 0x1f).toNat := by
    rw [u16_expRaw_toNat]
    have hmagGe : 15 * 1024 ≤ p.toNat % 32768 := u16_and_7fff_toNat p ▸ hge
    exact (Nat.le_div_iff_mul_le (Nat.zero_lt_succ 1023)).mpr hmagGe
  have hexpNe31 : ((p >>> 10) &&& 0x1f).toNat ≠ 31 := uint16_exp_ne_31_of_and_ne hneInf
  have hexpNe0 : ((p >>> 10) &&& 0x1f).toNat ≠ 0 :=
    Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 14) hexpGe15)
  have hf16 : f16ToExt p =
      { sign := (p &&& 0x8000) != 0, isInf := false,
        mant := 1024 + (p &&& 0x3ff).toNat, exp := (((p >>> 10) &&& 0x1f).toNat : Int) - 25 } := by
    unfold f16ToExt; rw [hnorm]
    simp only [beq_eq_false_iff_ne.mpr hpNe0, beq_eq_false_iff_ne.mpr hexpNe31,
      beq_eq_false_iff_ne.mpr hexpNe0, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hneInf, hneNeg0, by rw [hf16], by rw [hf16]; exact Nat.le_add_right 1024 _, ?_⟩
  rw [hf16]; exact Int.sub_le_sub_right (Int.ofNat_le.mpr hexpGe15) 25

theorem clampExt_extMul_inf_raw_eq (s : Bool) {p : ExtF16}
    (hfin : p.isInf = false) (hmant : 1024 ≤ p.mant) (hexp : (-10 : Int) ≤ p.exp) :
    clampExt (extMul (extInf s) p) =
      clampExt (extMul { sign := s, isInf := false, mant := 1024, exp := 6 } p) := by
  have hmNe0 : p.mant ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1023) hmant)
  rw [show clampExt (extMul (extInf s) p) = extInf (s != p.sign) by
    simp only [extMul, extInf, clampExt, hfin, beq_eq_false_iff_ne.mpr hmNe0,
      Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_false, Bool.or_self,
      Bool.false_eq_true, Bool.true_or, ↓reduceIte]]
  unfold extMul
  simp only [hfin, Bool.false_eq_true, ↓reduceIte, show (1024 == 0) = false from rfl,
    beq_eq_false_iff_ne.mpr hmNe0, Bool.or_false]
  unfold normRtaz
  let m := 1024 * p.mant
  have hprodGe : 2 ^ 20 ≤ m := Nat.mul_le_mul_left 1024 hmant
  have hmNe : m ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos 20) hprodGe)
  simp only [show (1024 * p.mant == 0) = false from beq_eq_false_iff_ne.mpr hmNe, Bool.false_eq_true, ↓reduceIte]
  let msb := Nat.log2 m
  have hmsbGe20 : 20 ≤ msb := (Nat.le_log2 hmNe).mpr hprodGe
  have hmsbGt10 : 10 < msb := Nat.lt_of_lt_of_le (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)) hmsbGe20
  simp only [show ¬(Nat.log2 (1024 * p.mant) ≤ 10) from Nat.not_le_of_gt hmsbGt10, ↓reduceIte]
  obtain ⟨hqGe, _⟩ := round_shift_bounds (m := m) (k := msb) hmsbGt10
    (Nat.log2_self_le hmNe) ((Nat.log2_lt hmNe).mp (Nat.lt_succ_self _))
  have hge6 : (6 : Int) ≤ 6 + p.exp + ((msb - 10 : Nat) : Int) := by
    have hsubGe10 : 10 ≤ msb - 10 := Nat.le_sub_of_add_le (show 10 + 10 ≤ msb from hmsbGe20)
    have h1 : (0 : Int) ≤ p.exp + ((msb - 10 : Nat) : Int) :=
      Int.add_le_add hexp (Int.ofNat_le.mpr hsubGe10)
    rw [Int.add_assoc]; exact Int.le_add_of_nonneg_right h1
  by_cases hov : (m + (1 <<< (msb - 10 - 1))) >>> (msb - 10) ≥ 2048
  · simp only [show ((1024 * p.mant + (1 <<< (Nat.log2 (1024 * p.mant) - 10 - 1))) >>> (Nat.log2 (1024 * p.mant) - 10) ≥ 2048) from hov, ↓reduceIte]
    have hqShiftNe : ((m + (1 <<< (msb - 10 - 1))) >>> (msb - 10) >>> 1) ≠ 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 511) ((Nat.le_div_iff_mul_le Nat.zero_lt_two).mpr hqGe))
    have hge6' : (6 : Int) ≤ 6 + p.exp + ((msb - 10 : Nat) : Int) + 1 :=
      Int.le_trans hge6 (Int.le_add_of_nonneg_right (Int.le_of_lt Int.zero_lt_one))
    dsimp only [msb, m] at hqShiftNe hge6'
    unfold clampExt
    simp only [beq_eq_false_iff_ne.mpr hqShiftNe, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hge6']
  · simp only [show ¬((1024 * p.mant + (1 <<< (Nat.log2 (1024 * p.mant) - 10 - 1))) >>> (Nat.log2 (1024 * p.mant) - 10) ≥ 2048) from hov, ↓reduceIte]
    have hqNe : (m + (1 <<< (msb - 10 - 1))) >>> (msb - 10) ≠ 0 :=
      Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1023) hqGe)
    dsimp only [msb, m] at hqNe hge6
    unfold clampExt
    simp only [beq_eq_false_iff_ne.mpr hqNe, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hge6]

theorem lutTable_eval_fromConv_eq_of_valid (tbl : LutTable) (preScale u : UInt16)
    (hu : neNorm u = u)
    (hSc : (preScale == 0x3c00 || (isFiniteNormF16 preScale && (preScale &&& 0x7fff) >= 0x3c00)) = true) :
    tbl.eval preScale none u true = tbl.eval preScale none u false := by
  have hxEq :
      (let x0 := f16ToExt (neNorm u); if preScale == 0x3c00 then x0 else clampExt (extMul x0 (f16ToExt preScale))) =
      (if preScale == 0x3c00 then f16ToExt u else clampExt (extMul (f16ToExtRaw u) (f16ToExtRaw preScale))) := by
    dsimp only; rw [hu]
    by_cases h1 : (preScale == 0x3c00) = true
    · simp only [h1, ↓reduceIte]
    · have h1f : (preScale == 0x3c00) = false := Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hSc
      simp only [h1f, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hpFin, hpNeNeg0, hpNotInf, hpMant, hpExp⟩ := preScale_ge_one_props hSc.1 hSc.2
      rw [f16ToExtRaw_eq_f16ToExt_of_fin_norm hpFin hpNeNeg0]
      rcases neNorm_cases hu with rfl | rfl | rfl | ⟨huFin, huNeNeg0⟩
      · rw [show f16ToExtRaw 0x0000 = f16ToExt 0x0000 from rfl]
      · rw [show f16ToExt 0x7c00 = extInf false from rfl,
            show f16ToExtRaw 0x7c00 = { sign := false, isInf := false, mant := 1024, exp := 6 } from rfl]
        exact clampExt_extMul_inf_raw_eq false hpNotInf hpMant hpExp
      · rw [show f16ToExt 0xfc00 = extInf true from rfl,
            show f16ToExtRaw 0xfc00 = { sign := true, isInf := false, mant := 1024, exp := 6 } from rfl]
        exact clampExt_extMul_inf_raw_eq true hpNotInf hpMant hpExp
      · rw [f16ToExtRaw_eq_f16ToExt_of_fin_norm huFin huNeNeg0]
  unfold LutTable.eval; rw [hxEq]; rfl

-- 6b. `convAct_bitExact_coreFp16Sem`

theorem extractNeActOp?_lut_body {lspec : LutSpec} {actOp : NeActOpDesc}
    (h : (match buildLutTable lspec with
      | .error _ => none
      | .ok lp =>
        if !isFiniteNormF16 lp.preScaleBits then none
        else if !(match lp.inputShiftBits with | none => true | some sh => isFiniteNormF16 sh) then none
        else match decodeLutBytes lp.bytes 0 with
          | .error _ => none
          | .ok tbl => some (.generalLut tbl lp.preScaleBits lp.inputShiftBits)) = some actOp) :
    ∃ lp tbl, buildLutTable lspec = .ok lp ∧ actOp = .generalLut tbl lp.preScaleBits lp.inputShiftBits := by
  cases hB : buildLutTable lspec with
  | error _ => rw [hB] at h; cases h
  | ok lp =>
    rw [hB] at h; dsimp only at h
    obtain ⟨_, h⟩ := option_ite_none_some h
    obtain ⟨_, h⟩ := option_ite_none_some h
    cases h3 : decodeLutBytes lp.bytes 0 with
    | error _ => rw [h3] at h; cases h
    | ok tbl => rw [h3] at h; cases h; exact ⟨lp, tbl, rfl, rfl⟩

theorem extractNeActOp?_lut_elim {lspec : LutSpec} {actOp : NeActOpDesc}
    (h : extractNeActOp? (.lut lspec) = some actOp) :
    actOp ≠ .relu ∧ actOp ≠ .copy ∧
    (∀ tbl preSc sh?, actOp = .generalLut tbl preSc sh? →
      ∃ lp, buildLutTable lspec = .ok lp ∧ preSc = lp.preScaleBits ∧ sh? = lp.inputShiftBits) := by
  cases lspec with
  | relu6 | abs | sign =>
    simp only [extractNeActOp?, Option.some.injEq] at h; subst h
    exact ⟨(fun hc => by cases hc), (fun hc => by cases hc), (fun _ _ _ he => by cases he)⟩
  | clip lo hi =>
    unfold extractNeActOp? at h
    obtain ⟨_, h⟩ := option_ite_none_some h
    cases hlo : floatToFiniteNormF16? lo "clip.lo" with
    | none => rw [hlo] at h; cases h
    | some loH =>
      cases hhi : floatToFiniteNormF16? hi "clip.hi" with
      | none => rw [hlo, hhi] at h; cases h
      | some hiH =>
        rw [hlo, hhi] at h; dsimp only at h
        obtain ⟨_, h⟩ := option_ite_some_none h; cases h
        exact ⟨(fun hc => by cases hc), (fun hc => by cases hc), (fun _ _ _ he => by cases he)⟩
  | threshold a | thresholdedRelu a | clampMax a | clampMin a =>
    unfold extractNeActOp? at h; rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩
    exact ⟨(fun hc => by cases hc), (fun hc => by cases hc), (fun _ _ _ he => by cases he)⟩
  | _ =>
    obtain ⟨lp, _, hB, rfl⟩ := extractNeActOp?_lut_body h
    exact ⟨(fun hc => by cases hc), (fun hc => by cases hc), fun _ _ _ he => by
      injection he with _ h1 h2; exact ⟨lp, hB, h1.symm, h2.symm⟩⟩

theorem bitExact_convAct_desc_valid {neAct : NeActSpec} {convAct : ConvActivation} {actOp : NeActOpDesc}
    (hAct : neActToConvAct neAct = some convAct)
    (hBit : isBitExactConvAct neAct = true)
    (hExt : extractNeActOp? neAct = some actOp) :
    ∃ actDesc : ConvActDesc,
      extractConvAct? convAct = some actDesc ∧
      actDesc.inputShift? = none ∧
      ∀ u : UInt16, neNorm u = u → actDesc.eval u = actOp.eval u := by
  unfold isBitExactConvAct at hBit; rw [hExt] at hBit
  cases neAct with
  | copy => cases hAct
  | relu =>
    simp only [neActToConvAct, Option.some.injEq] at hAct; subst hAct
    simp only [extractNeActOp?, Option.some.injEq] at hExt; subst hExt
    exact ⟨.relu, rfl, rfl, fun _ _ => rfl⟩
  | lut lspec =>
    simp only [neActToConvAct, Option.some.injEq] at hAct; subst hAct
    obtain ⟨hNeRelu, _, _⟩ := extractNeActOp?_lut_elim hExt
    cases hOp : actOp with
    | copy => rw [hOp] at hBit; cases hBit
    | relu => exact absurd hOp hNeRelu
    | relu6 | clip _ _ | abs | sign | threshold _ | thresholdedRelu _ | clampMax _ | clampMin _ =>
      exact ⟨.lut actOp, by dsimp only [extractConvAct?]; rw [hExt, hOp], by rw [hOp]; rfl, fun _ _ => by rw [hOp]; rfl⟩
    | generalLut tbl preScale shift? =>
      rw [hOp] at hBit; cases shift? with
      | some _ => cases hBit
      | none =>
        exact ⟨.lut (.generalLut tbl preScale none), by dsimp only [extractConvAct?]; rw [hExt, hOp], rfl,
          fun u hu => lutTable_eval_fromConv_eq_of_valid tbl preScale u hu hBit⟩

theorem coreFp16EvalCompute_lut_of_logical
    {neAct : NeActSpec} {outTy : TensorType} {outD : Vane.Pe.TensorDims}
    (hdt : (outTy.dtype != .fp16) = false) (hOut : logicalToDims? outTy.shape.toList = some outD)
    (f : Tensor UInt16 outD) {y : TensorVal UInt16}
    (hLut : coreFp16EvalCompute (.lut neAct) [tensorToTensorValLogical outTy.shape.toList outD hOut f] [outTy] = some [y]) :
    ∃ actOp, extractNeActOp? neAct = some actOp ∧
      y = tensorToTensorValLogical outTy.shape.toList outD hOut (fun ch r col => actOp.eval (f ch r col)) := by
  dsimp only [coreFp16EvalCompute] at hLut
  simp only [hdt, Bool.false_eq_true, ↓reduceIte] at hLut
  obtain ⟨actOp, outD1, hOut1, hExt, hLut⟩ := coreFp16EvalCompute_match5_some hLut
  obtain rfl := Option.some.inj (hOut.symm.trans hOut1)
  simp only [show (tensorToTensorValLogical outTy.shape.toList outD hOut f).shape = outTy.shape.toList from rfl,
    ↓reduceDIte, Option.some.injEq, List.cons.injEq, and_true] at hLut
  subst hLut
  exact ⟨actOp, hExt, by congr 1; funext ch r col; rw [tensorValToTensorLogical_tensorToTensorValLogical]⟩

theorem evalCoreConvVal_bitExact_act
    (kh kw sy sx : Nat) (pads : Array Nat) (groups : Nat)
    (neAct : NeActSpec) (convAct : ConvActivation)
    (x w : TensorVal UInt16) (b? : Option (TensorVal UInt16))
    (c y : TensorVal UInt16) (outTy : TensorType)
    (hAct : neActToConvAct neAct = some convAct)
    (hBit : isBitExactConvAct neAct = true)
    (hConv : evalCoreConvVal kh kw sy sx pads groups .none x w b? outTy = some [c])
    (hLut : coreFp16EvalCompute (.lut neAct) [c] [outTy] = some [y]) :
    evalCoreConvVal kh kw sy sx pads groups convAct x w b? outTy = some [y] := by
  unfold evalCoreConvVal at hConv ⊢
  cases hdt : outTy.dtype != .fp16 with
  | true => rw [hdt] at hConv; cases hConv
  | false =>
    cases hPair : convShapePairOk x.shape outTy.shape.toList kh kw sy sx pads groups with
    | false => rw [hdt, hPair] at hConv; cases hConv
    | true =>
      simp only [hdt, hPair, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hConv ⊢
      obtain ⟨inD, outD, act0, hIn, hOut, hAct0, hConv⟩ := evalCoreConvVal_match7_some hConv
      simp only [extractConvAct?, Option.some.injEq] at hAct0; subst hAct0
      cases hGeom : checkCoreConvGeom? inD outD kh kw sy sx pads groups with
      | none => rw [hGeom] at hConv; cases hConv
      | some geom =>
        rcases geom with ⟨pt, pl, isDw⟩
        rw [hGeom] at hConv; dsimp only at hConv
        obtain ⟨hWB, hConv⟩ := option_ite_some_none hConv
        simp only [effectiveConvBias?, ConvActDesc.inputShift?, ConvActDesc.eval,
          Option.some.injEq, List.cons.injEq, and_true] at hConv
        obtain ⟨actOp, hExt, hyEq⟩ := coreFp16EvalCompute_lut_of_logical hdt hOut _ (hConv ▸ hLut)
        obtain ⟨actDesc, hExtC, hNoShift, hEvalEq⟩ := bitExact_convAct_desc_valid hAct hBit hExt
        rw [evalCoreConvVal_match7_eq hIn hOut hExtC, hyEq]
        simp only [hGeom, hWB, ↓reduceIte, effectiveConvBias?, hNoShift]
        congr 2; congr 1; funext ch r col
        exact hEvalEq _ (Fp16Helpers.neNorm_q15ToFp16 _)

theorem convAct_bitExact_coreFp16Sem : S_convAct_bitExact_coreFp16Sem := by
  intro kh kw sh sw pads groups hasBias neAct convAct convIns c y convTy outTy hAct hBit hTyEq hConv hLut
  subst hTyEq
  change coreFp16EvalCompute (.conv kh kw sh sw pads groups hasBias .none) convIns [convTy] = some [c] at hConv
  change coreFp16EvalCompute (.lut neAct) [c] [convTy] = some [y] at hLut
  change coreFp16EvalCompute (.conv kh kw sh sw pads groups hasBias convAct) convIns [convTy] = some [y]
  unfold coreFp16EvalCompute at hConv ⊢
  cases hasBias with
  | false =>
    rcases convIns with _ | ⟨x, _ | ⟨w, _ | ⟨b, _ | _⟩⟩⟩
    · cases hConv
    · cases hConv
    · exact evalCoreConvVal_bitExact_act kh kw sh sw pads groups neAct convAct x w none c y convTy hAct hBit hConv hLut
    · cases hConv
    · cases hConv
  | true =>
    rcases convIns with _ | ⟨x, _ | ⟨w, _ | ⟨b, _ | _⟩⟩⟩
    · cases hConv
    · cases hConv
    · cases hConv
    · exact evalCoreConvVal_bitExact_act kh kw sh sw pads groups neAct convAct x w (some b) c y convTy hAct hBit hConv hLut
    · cases hConv

-- 6c. `fuseConvActCore_bitExact_coreFp16Sem` (narrowed `GraphBitExactConvActs`)

inductive RuleFuseConvActMatch1 {β : Type}
    (k : Nat → Nat → Nat → Nat → Array Nat → Nat → Bool → ValueId → TensorType → Option β)
    (op : CoreOp) (outs : List (ValueId × TensorType)) (r : β) : Prop where
  | mk (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (hasBias : Bool) (o : ValueId) (ty : TensorType)
      (h1 : op = .conv kh kw sh sw pads groups hasBias .none) (h2 : outs = [(o, ty)]) (hk : k kh kw sh sw pads groups hasBias o ty = some r) :
      RuleFuseConvActMatch1 k op outs r

private theorem ruleFuseConvAct_match5_some {β : Type} {op : CoreOp} {ins : List ValueId} {outs : List (ValueId × TensorType)}
    {k : NeActSpec → ValueId → ValueId → TensorType → Option β} {r : β}
    (h : Vane.IR.ruleFuseConvAct.match_5 (fun _ _ _ => Option β) op ins outs k (fun _ _ _ => none) = some r) :
    ∃ neAct inId o ty, op = .lut neAct ∧ ins = [inId] ∧ outs = [(o, ty)] ∧ k neAct inId o ty = some r := by
  cases op with
  | lut neAct =>
    rcases ins with _ | ⟨inId, _ | _⟩ <;> try exact (none_ne_some h).elim
    rcases outs with _ | ⟨⟨o, ty⟩, _ | _⟩ <;> try exact (none_ne_some h).elim
    exact ⟨neAct, inId, o, ty, rfl, rfl, rfl, h⟩
  | _ => exact (none_ne_some h).elim

private theorem ruleFuseConvAct_match1_some {β : Type} {op : CoreOp} {outs : List (ValueId × TensorType)}
    {k : Nat → Nat → Nat → Nat → Array Nat → Nat → Bool → ValueId → TensorType → Option β} {r : β}
    (h : Vane.IR.ruleFuseConvAct.match_1 (fun _ _ => Option β) op outs k (fun _ _ => none) = some r) :
    RuleFuseConvActMatch1 k op outs r := by
  cases op with
  | conv kh kw sh sw pads groups hasBias act =>
    cases act with
    | none =>
      rcases outs with _ | ⟨⟨o, ty⟩, _ | _⟩ <;> try exact (none_ne_some h).elim
      exact .mk kh kw sh sw pads groups hasBias o ty rfl rfl h
    | _ => exact (none_ne_some h).elim
  | _ => exact (none_ne_some h).elim

inductive RuleFuseConvActData (g g' : SSAGraph CoreOp) : Prop where
  | mk (idx : Nat) (hidx : idx < g.nodes.size) (j : Nat) (hjLt : j < idx) (hjSz : j < g.nodes.size)
      (neAct : NeActSpec) (convAct : ConvActivation) (inId actOutId : ValueId) (actOutTy : TensorType)
      (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (hasBias : Bool)
      (hIOp : (g.nodes[idx]'hidx).op = .lut neAct) (hIIn : (g.nodes[idx]'hidx).inputs.toList = [inId]) (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(actOutId, actOutTy)])
      (hna : neActToConvAct neAct = some convAct) (hNeNone : convAct ≠ .none)
      (hfp : findSoleProducerBefore g.nodes.toList idx inId = some (g.nodes[j]'hjSz))
      (hJOp : (g.nodes[j]'hjSz).op = .conv kh kw sh sw pads groups hasBias .none) (hJOut : (g.nodes[j]'hjSz).outputs.toList = [(inId, actOutTy)])
      (hLegal : isConvActQuantLegalCore g (g.nodes[j]'hjSz) convAct = true)
      (hgEq : g' = rewriteNodeInPlace g idx (.conv kh kw sh sw pads groups hasBias convAct) (g.nodes[j]'hjSz).inputs (some (g.nodes[j]'hjSz).name)) :
      RuleFuseConvActData g g'

theorem ruleFuseConvAct_elim {g g' : SSAGraph CoreOp}
    (happ : ruleFuseConvAct.apply g = some g') : RuleFuseConvActData g g' := by
  unfold ruleFuseConvAct at happ
  obtain ⟨idx, hidx', hmatch⟩ := findFirstNodeMatch_graph_some happ
  obtain ⟨neAct, inId, actOutId, actOutTy, hIOp, hIIn, hIOut, hmatch⟩ := ruleFuseConvAct_match5_some hmatch
  generalize hna : neActToConvAct neAct = oa at hmatch
  rcases oa with _ | convAct; · exact (none_ne_some hmatch).elim
  dsimp only at hmatch
  have hNeNone : convAct ≠ .none := by
    cases neAct with
    | copy => cases hna
    | relu => cases hna; intro h; cases h
    | lut _ => cases hna; intro h; cases h
  obtain ⟨_, hmatch⟩ := option_ite_some_none hmatch
  generalize hfp : findSoleProducerBefore g.nodes.toList idx inId = oc at hmatch
  rcases oc with _ | convNd; · exact (none_ne_some hmatch).elim
  dsimp only at hmatch
  obtain ⟨j, hjLt, hjSz, midTy, hgetJ', hJOut0⟩ := findSoleProducerBefore_some_idx hfp
  obtain ⟨kh, kw, sh, sw, pads, groups, hasBias, _, midTy', hJOp, hJOut, hmatch⟩ := ruleFuseConvAct_match1_some hmatch
  obtain ⟨hcond, hmatch⟩ := option_ite_some_none hmatch
  cases hmatch
  have hm : midTy' = midTy := by rw [hJOut0] at hJOut; cases hJOut; rfl
  simp only [Bool.and_eq_true] at hcond
  have hTyEq : midTy = actOutTy := hm ▸ tensorType_eq_of_beq_f hcond.1
  exact .mk idx hidx' j hjLt hjSz neAct convAct inId actOutId actOutTy
    kh kw sh sw pads groups hasBias hIOp hIIn hIOut hna hNeNone
    (hgetJ'.symm ▸ hfp) (hgetJ'.symm ▸ hJOp) (hgetJ'.symm ▸ hTyEq ▸ hJOut0)
    (hgetJ'.symm ▸ hcond.2) (by rw [hgetJ'])

theorem ruleFuseConvAct_preserves_bitExact {g g' : SSAGraph CoreOp}
    (hwf : WellFormed g) (hBit : GraphBitExactConvActs g)
    (happ : ruleFuseConvAct.apply g = some g') :
    GraphBitExactConvActs g' := by
  obtain ⟨fIdx, _, j0, _, hj0Sz, _, convAct0, _, _, _, kh0, kw0, sh0, sw0, pads0, groups0, hasBias0,
    _, _, _, _, hConvActNeNone, _, _, _, _, hgEq⟩ := ruleFuseConvAct_elim happ
  rw [hgEq]
  intro k hk neAct inId convNd kh kw sh sw pads groups hasBias hOp hIn hFus hProd hConvOp
  have hkSz : k < g.nodes.size := rewriteNodeInPlace_size g fIdx _ _ _ ▸ hk
  have hgetK := rewriteNodeInPlace_getElem g fIdx (.conv kh0 kw0 sh0 sw0 pads0 groups0 hasBias0 convAct0)
    (g.nodes[j0]'hj0Sz).inputs (some (g.nodes[j0]'hj0Sz).name) hk
  by_cases hke : fIdx = k
  · subst hke; simp only [↓reduceIte] at hgetK; rw [hgetK] at hOp; cases hOp
  · simp only [hke, ↓reduceIte] at hgetK
    have hProdG := findSoleProducerBefore_rewriteNodeInPlace_of_ne hwf hProd fun _ hEq => by
      rw [hEq] at hConvOp; exact hConvActNeNone (by injection hConvOp)
    exact hBit k hkSz neAct inId convNd kh kw sh sw pads groups hasBias
      (hgetK ▸ hOp) (hgetK ▸ hIn) hFus hProdG hConvOp

theorem ruleFuseConvAct_bitExact_sem {g g' : SSAGraph CoreOp}
    (hwf : WellFormed g) (hBit : GraphBitExactConvActs g)
    (happ : ruleFuseConvAct.apply g = some g') :
    SemRefines coreFp16Sem g g' := by
  obtain ⟨idx, hidx, j, hjLt, hjSz, neAct, convAct, inId, actOutId, actOutTy,
    kh, kw, sh, sw, pads, groups, hasBias, hIOp, hIIn, hIOut, hna, _, hfp, hJOp, hJOut, _, hgEq⟩ :=
    ruleFuseConvAct_elim happ
  rw [hgEq]
  have hBitAct : isBitExactConvAct neAct = true :=
    hBit idx hidx neAct inId (g.nodes[j]'hjSz) kh kw sh sw pads groups hasBias
      hIOp hIIn (by rw [hna]; exact Option.some_ne_none _) hfp hJOp
  apply rewriteNodeInPlace_preservesSem coreFp16Sem hidx
    (.conv kh kw sh sw pads groups hasBias convAct) (g.nodes[j]'hjSz).inputs (some (g.nodes[j]'hjSz).name)
  intro env envIdx envAfter _ hevPre hevI
  obtain ⟨convIns, c, hluJ, hEnvIn, hopJ⟩ :=
    evalNodes_take_node_at_j coreFp16Sem hwf hjLt hidx hJOut hevPre
  rw [hJOp] at hopJ
  obtain ⟨lutIns, y, hluI, hopI, hsmI, rfl⟩ := evalNode_singleOut_elim hIOut hevI
  rw [hIIn] at hluI; rw [hIOp] at hopI
  simp only [lookupAll, hEnvIn, Option.some.injEq] at hluI; subst hluI
  exact evalNode_singleOut_intro hIOut hluJ
    (convAct_bitExact_coreFp16Sem kh kw sh sw pads groups hasBias
      neAct convAct convIns c y actOutTy actOutTy hna hBitAct rfl hopJ hopI) hsmI

theorem fuseConvActCore_bitExact_coreFp16Sem : S_fuseConvActCore_bitExact_coreFp16Sem := by
  intro g hwf hBit
  rw [fuseConvActCore_fst_eq]
  obtain ⟨⟨hwf1, _⟩, hsem1⟩ := applyRewrites_single_ind ruleFuseConvAct
    (fun g => WellFormed g ∧ GraphBitExactConvActs g) (SemRefines coreFp16Sem)
    (semRefines_refl coreFp16Sem) (fun _ _ _ => semRefines_trans coreFp16Sem)
    (fun g0 g1 hP happ => ⟨ruleFuseConvAct_preservesWF g0 g1 hP.1 happ, ruleFuseConvAct_preserves_bitExact hP.1 hP.2 happ⟩)
    (fun _ _ hP happ => ruleFuseConvAct_bitExact_sem hP.1 hP.2 happ)
    (g.nodes.size + 1) g ⟨hwf, hBit⟩
  exact semRefines_trans coreFp16Sem hsem1 (evalGraph_dce coreFp16Sem _ hwf1)

-- 6d. `matmulTranspose4D_bitExact_coreFp16Sem`

theorem evalTranspose_0132_pos_4D {α : Type} {h r c : Nat} {orig tT : TensorVal α}
    (hSh : orig.shape = [1, h, r, c]) (hTr : evalTranspose #[0, 1, 3, 2] orig = some tT) :
    0 < h ∧ 0 < r ∧ 0 < c := by
  obtain ⟨_, _, hAll⟩ := evalTranspose_shape_eq hTr
  simp only [hSh, List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hAll
  exact ⟨hAll.2.1, hAll.2.2.1, hAll.2.2.2⟩

theorem parseCoreMatmulModeLogical_4D (trA trB : Bool) (scaleBits : UInt16)
    (aD bD outD : Vane.Pe.TensorDims) :
    parseCoreMatmulModeLogical? trA trB scaleBits
      [1, aD.c, aD.h, aD.w] [1, bD.c, bD.h, bD.w] [1, outD.c, outD.h, outD.w] aD bD outD =
    parseCoreMatmulMode? trA trB scaleBits aD bD outD := by
  unfold parseCoreMatmulModeLogical? parseCoreMatmulMode?
  cases (!f16IsFinite scaleBits || (scaleBits &&& 0x7fff) == 0) with
  | true => rfl
  | false =>
    dsimp only
    cases (decide (aD.c == bD.c) && decide (bD.c == outD.c) &&
      decide ((if trA then aD.w else aD.h) == outD.h) &&
      decide ((if trA then aD.h else aD.w) == (if trB then bD.w else bD.h)) &&
      decide ((if trB then bD.h else bD.w) == outD.w)) <;> rfl

theorem parseCoreMatmulMode?_4D_exact (trA trB : Bool) (scaleBits : UInt16) (h m k n : Nat) :
    parseCoreMatmulMode? trA trB scaleBits
      (if trA then { c := h, h := k, w := m } else { c := h, h := m, w := k })
      (if trB then { c := h, h := n, w := k } else { c := h, h := k, w := n })
      { c := h, h := m, w := n } =
    if !f16IsFinite scaleBits || (scaleBits &&& 0x7fff) == 0 then none
    else if (decide (h > 0) && decide (h ≤ 65535) && decide (m > 0) && decide (m ≤ 2048) &&
             decide (k > 0) && decide (k ≤ 65535) && decide (n > 0) && decide (n ≤ 65535) &&
             decide (Vane.Binary.alignUp (2 * k) 64 ≤ 0x10000) &&
             (!trA || decide (k ≤ 128)) && (!trB || decide (n ≤ 128))) then
      some (true, h, m, k, n)
    else none := by
  unfold parseCoreMatmulMode?
  cases (!f16IsFinite scaleBits || (scaleBits &&& 0x7fff) == 0) with
  | true => rfl
  | false =>
    cases trA <;> cases trB <;>
      simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self, Bool.or_true,
        Bool.true_and, Bool.not_false, Bool.not_true, Bool.false_or, Bool.true_or]

theorem evalCoreMatmulVal_4D_eq_none_of_out {trA trB : Bool} {scaleBits : UInt16}
    {a b : TensorVal UInt16} {outTy : TensorType}
    (ho : logicalToDims? outTy.shape.toList = none) :
    evalCoreMatmulVal trA trB scaleBits a b outTy = none := by
  unfold evalCoreMatmulVal
  cases (outTy.dtype != .fp16) with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact evalCoreMatmulVal_match3_none3 ho _

def evalCoreMatmul4DCell (trA trB : Bool) (k : Nat) (scaleBits : UInt16)
    (aD bD : Vane.Pe.TensorDims) (a b : TensorVal UInt16)
    (haD : logicalToDims? a.shape = some aD) (hbD : logicalToDims? b.shape = some bD)
    (ch r col : Nat) : UInt16 :=
  evalNeMatmulCell k scaleBits
    (fun ki =>
      let rr := if trA then ki else r; let cc := if trA then r else ki
      let v := if hc : ch < aD.c ∧ rr < aD.h ∧ cc < aD.w then tensorValToTensorLogical aD a haD ⟨ch, hc.1⟩ ⟨rr, hc.2.1⟩ ⟨cc, hc.2.2⟩ else 0
      if (true && aD.h != 1) || trA then neNorm v else v)
    (fun ki =>
      let rr := if trB then col else ki; let cc := if trB then ki else col
      let v := if hc : ch < bD.c ∧ rr < bD.h ∧ cc < bD.w then tensorValToTensorLogical bD b hbD ⟨ch, hc.1⟩ ⟨rr, hc.2.1⟩ ⟨cc, hc.2.2⟩ else 0
      if (true && bD.h != 1) || trB then neNorm v else v)

theorem evalCoreMatmulVal_4D_eq {trA trB : Bool} {scaleBits : UInt16}
    {a b : TensorVal UInt16} {outTy : TensorType}
    (hdt : (outTy.dtype != .fp16) = false)
    {aD bD outD : Vane.Pe.TensorDims}
    (haD : logicalToDims? a.shape = some aD) (hbD : logicalToDims? b.shape = some bD)
    (hoD : logicalToDims? outTy.shape.toList = some outD)
    (haSh : a.shape = [1, aD.c, aD.h, aD.w]) (hbSh : b.shape = [1, bD.c, bD.h, bD.w])
    (hoSh : outTy.shape.toList = [1, outD.c, outD.h, outD.w])
    {opt : Option (Nat × Nat × Nat × Nat)}
    (hMode : parseCoreMatmulMode? trA trB scaleBits aD bD outD =
      opt.map fun p => (true, p.1, p.2.1, p.2.2.1, p.2.2.2)) :
    evalCoreMatmulVal trA trB scaleBits a b outTy =
      opt.map fun p => [tensorToTensorValLogical outTy.shape.toList outD hoD fun ch r col =>
        evalCoreMatmul4DCell trA trB p.2.2.1 scaleBits aD bD a b haD hbD ch.val r.val col.val] := by
  unfold evalCoreMatmulVal; simp only [hdt, Bool.false_eq_true, ↓reduceIte]
  rw [evalCoreMatmulVal_match3_eq haD hbD hoD]
  have hML : parseCoreMatmulModeLogical? trA trB scaleBits a.shape b.shape outTy.shape.toList aD bD outD =
      parseCoreMatmulMode? trA trB scaleBits aD bD outD :=
    haSh.symm ▸ hbSh.symm ▸ hoSh.symm ▸ parseCoreMatmulModeLogical_4D trA trB scaleBits aD bD outD
  rw [hML, hMode]
  cases opt with
  | none => rfl
  | some p => simp only [Option.map_some, ↓reduceIte]; rfl

theorem parseCoreMatmulMode?_4D_some {trA trB : Bool} {scaleBits : UInt16} {h m k n : Nat}
    {res : Bool × Nat × Nat × Nat × Nat}
    (hMode : parseCoreMatmulMode? trA trB scaleBits
      (if trA then { c := h, h := k, w := m } else { c := h, h := m, w := k })
      (if trB then { c := h, h := n, w := k } else { c := h, h := k, w := n })
      { c := h, h := m, w := n } = some res) :
    res = (true, h, m, k, n) := by
  rw [parseCoreMatmulMode?_4D_exact] at hMode
  obtain ⟨_, hMode⟩ := option_ite_none_some hMode
  obtain ⟨_, hMode⟩ := option_ite_some_none hMode
  exact (Option.some.inj hMode).symm

theorem evalCoreMatmulVal_4D_congr {trA1 trB1 trA2 trB2 : Bool} {scaleBits : UInt16}
    {h m k n : Nat} {a1 b1 a2 b2 : TensorVal UInt16} {outTy : TensorType}
    (hhPos : 0 < h) (hkPos : 0 < k)
    (haSh1 : a1.shape = if trA1 then [1, h, k, m] else [1, h, m, k]) (hbSh1 : b1.shape = if trB1 then [1, h, n, k] else [1, h, k, n])
    (haSh2 : a2.shape = if trA2 then [1, h, k, m] else [1, h, m, k]) (hbSh2 : b2.shape = if trB2 then [1, h, n, k] else [1, h, k, n])
    (houtSh : outTy.shape = #[1, h, m, n])
    (hModeEq : parseCoreMatmulMode? trA1 trB1 scaleBits
        (if trA1 then { c := h, h := k, w := m } else { c := h, h := m, w := k })
        (if trB1 then { c := h, h := n, w := k } else { c := h, h := k, w := n }) { c := h, h := m, w := n } =
      parseCoreMatmulMode? trA2 trB2 scaleBits
        (if trA2 then { c := h, h := k, w := m } else { c := h, h := m, w := k })
        (if trB2 then { c := h, h := n, w := k } else { c := h, h := k, w := n }) { c := h, h := m, w := n })
    (hCell : ∀ {haD1 : logicalToDims? a1.shape = some (if trA1 then { c := h, h := k, w := m } else { c := h, h := m, w := k })}
      {hbD1 : logicalToDims? b1.shape = some (if trB1 then { c := h, h := n, w := k } else { c := h, h := k, w := n })}
      {haD2 : logicalToDims? a2.shape = some (if trA2 then { c := h, h := k, w := m } else { c := h, h := m, w := k })}
      {hbD2 : logicalToDims? b2.shape = some (if trB2 then { c := h, h := n, w := k } else { c := h, h := k, w := n })}
      (ch : Fin h) (r : Fin m) (col : Fin n),
      evalCoreMatmul4DCell trA1 trB1 k scaleBits _ _ a1 b1 haD1 hbD1 ch.val r.val col.val =
      evalCoreMatmul4DCell trA2 trB2 k scaleBits _ _ a2 b2 haD2 hbD2 ch.val r.val col.val) :
    evalCoreMatmulVal trA1 trB1 scaleBits a1 b1 outTy = evalCoreMatmulVal trA2 trB2 scaleBits a2 b2 outTy := by
  have hoShL : outTy.shape.toList = [1, h, m, n] := by rw [houtSh]
  cases hdt : outTy.dtype != .fp16 with
  | true => unfold evalCoreMatmulVal; simp only [hdt, ↓reduceIte]
  | false =>
    by_cases hmn : 0 < m ∧ 0 < n
    · obtain ⟨hmPos, hnPos⟩ := hmn
      have hDim : ∀ (tr : Bool) {d1 d2 : Nat} {t : TensorVal UInt16}, 0 < d1 → 0 < d2 →
          t.shape = (if tr then [1, h, d2, d1] else [1, h, d1, d2]) →
          let d : Vane.Pe.TensorDims := if tr then { c := h, h := d2, w := d1 } else { c := h, h := d1, w := d2 }
          t.shape = [1, d.c, d.h, d.w] ∧ logicalToDims? t.shape = some d := by
        intro tr d1 d2 t h1 h2 hSh
        have hEq : t.shape = [1, (if tr then ({ c := h, h := d2, w := d1 } : Vane.Pe.TensorDims) else { c := h, h := d1, w := d2 }).c,
          (if tr then ({ c := h, h := d2, w := d1 } : Vane.Pe.TensorDims) else { c := h, h := d1, w := d2 }).h,
          (if tr then ({ c := h, h := d2, w := d1 } : Vane.Pe.TensorDims) else { c := h, h := d1, w := d2 }).w] := by rw [hSh]; cases tr <;> rfl
        exact ⟨hEq, hEq ▸ logicalToDims_of_4D (by cases tr <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> first | exact ⟨hhPos, h2, h1⟩ | exact ⟨hhPos, h1, h2⟩)⟩
      obtain ⟨haEq1, haD1⟩ := hDim trA1 hmPos hkPos haSh1; obtain ⟨hbEq1, hbD1⟩ := hDim trB1 hkPos hnPos hbSh1
      obtain ⟨haEq2, haD2⟩ := hDim trA2 hmPos hkPos haSh2; obtain ⟨hbEq2, hbD2⟩ := hDim trB2 hkPos hnPos hbSh2
      have hoD : logicalToDims? outTy.shape.toList = some { c := h, h := m, w := n } := hoShL ▸ logicalToDims_of_4D (d := { c := h, h := m, w := n }) ⟨hhPos, hmPos, hnPos⟩
      cases hMode : parseCoreMatmulMode? trA2 trB2 scaleBits (if trA2 then { c := h, h := k, w := m } else { c := h, h := m, w := k })
          (if trB2 then { c := h, h := n, w := k } else { c := h, h := k, w := n }) { c := h, h := m, w := n } with
      | none =>
        rw [evalCoreMatmulVal_4D_eq hdt haD1 hbD1 hoD haEq1 hbEq1 hoShL (opt := none) (hModeEq.trans hMode),
            evalCoreMatmulVal_4D_eq hdt haD2 hbD2 hoD haEq2 hbEq2 hoShL (opt := none) hMode]
        simp only [Option.map_none]
      | some res =>
        obtain rfl := parseCoreMatmulMode?_4D_some hMode
        rw [evalCoreMatmulVal_4D_eq hdt haD1 hbD1 hoD haEq1 hbEq1 hoShL (opt := some (h, m, k, n)) (hModeEq.trans hMode),
            evalCoreMatmulVal_4D_eq hdt haD2 hbD2 hoD haEq2 hbEq2 hoShL (opt := some (h, m, k, n)) hMode]
        simp only [Option.map_some]
        exact congrArg (fun t => some [tensorToTensorValLogical outTy.shape.toList { c := h, h := m, w := n } hoD t]) (funext fun ch => funext fun r => funext fun col => hCell ch r col)
    · have hoNone : logicalToDims? outTy.shape.toList = none := by
        rw [hoShL]; unfold logicalToDims?
        by_cases hm : 0 < m
        · simp only [decide_eq_false (fun hn => hmn ⟨hm, hn⟩), Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        · simp only [decide_eq_false hm, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [evalCoreMatmulVal_4D_eq_none_of_out hoNone, evalCoreMatmulVal_4D_eq_none_of_out hoNone]

theorem matmulTranspose4D_bitExact_coreFp16Sem : S_matmulTranspose4D_bitExact_coreFp16Sem := by
  constructor
  · intro trA scaleBits h m k n a origB bT outTy hkGt1 hnLe128 haSh hbSh houtSh hTr
    obtain ⟨bT', hTr', hEqT⟩ := Option.map_eq_some_iff.mp hTr; cases (List.cons.inj hEqT).1
    obtain ⟨hhPos, hnPos, hkPos⟩ := evalTranspose_0132_pos_4D hbSh hTr'
    obtain ⟨hbTSh, hbTData⟩ := evalTranspose_0132_data_poly hhPos hnPos hkPos hbSh hTr'
    refine evalCoreMatmulVal_4D_congr hhPos hkPos haSh hbTSh haSh hbSh houtSh
      (by rw [parseCoreMatmulMode?_4D_exact, parseCoreMatmulMode?_4D_exact]
          simp only [Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or, hnLe128, decide_true]) fun ch r col => ?_
    unfold evalCoreMatmul4DCell; congr 1; funext ki
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show ((true && k != 1) || false) = ((true && n != 1) || true) by
      simp only [Bool.true_and, bne_iff_ne.mpr (Nat.ne_of_gt hkGt1), Bool.true_or, Bool.or_true]]
    by_cases hc : ch.val < h ∧ ki < k ∧ col.val < n
    · simp only [hc, and_self, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, tensorValToTensorLogical]; rw [hbTData ⟨ch.val, hc.1⟩ ⟨ki, hc.2.1⟩ ⟨col.val, hc.2.2⟩]
    · simp only [hc, show ¬(ch.val < h ∧ col.val < n ∧ ki < k) from fun h2 => hc ⟨h2.1, h2.2.2, h2.2.1⟩, ↓reduceDIte]
  · intro trB scaleBits h m k n origA aT b outTy hmGt1 hkLe128 haSh hbSh houtSh hTr
    obtain ⟨aT', hTr', hEqT⟩ := Option.map_eq_some_iff.mp hTr; cases (List.cons.inj hEqT).1
    obtain ⟨hhPos, hkPos, hmPos⟩ := evalTranspose_0132_pos_4D haSh hTr'
    obtain ⟨haTSh, haTData⟩ := evalTranspose_0132_data_poly hhPos hkPos hmPos haSh hTr'
    refine evalCoreMatmulVal_4D_congr hhPos hkPos haTSh hbSh haSh hbSh houtSh
      (by rw [parseCoreMatmulMode?_4D_exact, parseCoreMatmulMode?_4D_exact]
          simp only [Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or, hkLe128, decide_true]) fun ch r col => ?_
    unfold evalCoreMatmul4DCell; congr 2; funext ki
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show ((true && m != 1) || false) = ((true && k != 1) || true) by
      simp only [Bool.true_and, bne_iff_ne.mpr (Nat.ne_of_gt hmGt1), Bool.true_or, Bool.or_true]]
    by_cases hc : ch.val < h ∧ r.val < m ∧ ki < k
    · simp only [hc, and_self, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, tensorValToTensorLogical]; rw [haTData ⟨ch.val, hc.1⟩ ⟨r.val, hc.2.1⟩ ⟨ki, hc.2.2⟩]
    · simp only [hc, show ¬(ch.val < h ∧ ki < k ∧ r.val < m) from fun h2 => hc ⟨h2.1, h2.2.2, h2.2.1⟩, ↓reduceDIte]

-- 6e. Whole-Graph `fuseMatmulTranspose4D_bitExact_coreFp16Sem` & Upgraded E2E Concurrent HWX Composition

theorem valueType?_rewriteNodeInPlace {Op : Type} (g : SSAGraph Op) (fIdx : Nat)
    (newOp : Op) (newInputs : Array ValueId) (newName? : Option String) (v : ValueId) :
    (rewriteNodeInPlace g fIdx newOp newInputs newName?).valueType? v = g.valueType? v := by
  unfold SSAGraph.valueType? rewriteNodeInPlace; dsimp only
  cases g.inputs.find? (fun e => e.1 == v) with
  | some _ => rfl
  | none =>
    rw [← Array.findSome?_toList, ← Array.findSome?_toList]
    have haux : ∀ (l1 l2 : List (IRNode Op)), l1.length = l2.length →
        (∀ i (h1 : i < l1.length) (h2 : i < l2.length), l1[i].outputs = l2[i].outputs) →
        l1.findSome? (fun nd => (nd.outputs.find? fun o => o.1 == v).map Prod.snd) =
        l2.findSome? (fun nd => (nd.outputs.find? fun o => o.1 == v).map Prod.snd) := by
      intro l1; induction l1 with
      | nil => intro l2 hlen _; cases l2 with | nil => rfl | cons _ _ => cases hlen
      | cons a1 r1 ih =>
        intro l2 hlen hall; cases l2 with
        | nil => cases hlen
        | cons a2 r2 =>
          have h0 : a1.outputs = a2.outputs := hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
          simp only [List.findSome?_cons]; rw [h0]
          cases (a2.outputs.find? fun o => o.1 == v).map Prod.snd with
          | some _ => rfl
          | none => exact ih r2 (Nat.succ.inj hlen) (fun i h1 h2 => hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
    apply haux _ _ (by rw [Array.length_toList, Array.length_toList, Array.size_modify])
    intro i _ h2
    have hiSz : i < g.nodes.size := Array.length_toList (xs := g.nodes) ▸ h2
    change ((g.nodes.modify fIdx _)[i]'(Array.size_modify.symm ▸ hiSz)).outputs = g.nodes[i].outputs
    rw [Array.getElem_modify]
    by_cases hfi : fIdx = i <;> simp only [hfi, ↓reduceIte]

theorem dce_preserves_bitExactMatmul4D {g : SSAGraph CoreOp} (hwf : WellFormed g)
    (hBit : GraphBitExactMatmul4D g) : GraphBitExactMatmul4D (dce g) := by
  intro k hk trA trB scaleBits aId bId outId outTy aTy bTy hOp hIn hOut haTy hbTy
  have hsub : (dce g).nodes.toList.Sublist g.nodes.toList := dceNodes_sublist_f _ _
  have haTyG := valueType?_dce_eq hwf haTy
  have hbTyG := valueType?_dce_eq hwf hbTy
  have hLift : ∀ {vId : ValueId} {trNd : IRNode CoreOp},
      findSoleProducerBefore (dce g).nodes.toList k vId = some trNd →
      ∃ (k' : Nat) (hk'Sz : k' < g.nodes.size), g.nodes[k']'hk'Sz = (dce g).nodes[k]'hk ∧
        findSoleProducerBefore g.nodes.toList k' vId = some trNd := by
    intro vId trNd hfp
    obtain ⟨j, hjLt, _, _, hgetJ, hJOut⟩ := findSoleProducerBefore_some hfp
    obtain ⟨j', k', hjk', hk'Len, heqJ, heqK⟩ := sublist_lift_pair hsub hjLt (Array.length_toList (xs := (dce g).nodes) ▸ hk)
    have hk'Sz : k' < g.nodes.size := Array.length_toList (xs := g.nodes) ▸ hk'Len
    have hj'Sz : j' < g.nodes.size := Nat.lt_trans hjk' hk'Sz
    have hndJ : g.nodes[j']'hj'Sz = trNd := heqJ.trans hgetJ
    exact ⟨k', hk'Sz, heqK, by rw [← hndJ]; exact findSoleProducerBefore_of_unique hwf hjk' hj'Sz (hndJ.symm ▸ hJOut)⟩
  constructor
  · intro trNd perm origAId origATy hTrAF hfp hTrOp hTrIn hOrigTy
    obtain ⟨k', hk'Sz, hndK, hfpG⟩ := hLift hfp
    exact (hBit k' hk'Sz trA trB scaleBits aId bId outId outTy aTy bTy
      (hndK.symm ▸ hOp) (hndK.symm ▸ hIn) (hndK.symm ▸ hOut) haTyG hbTyG).1
      trNd perm origAId origATy hTrAF hfpG hTrOp hTrIn (valueType?_dce_eq hwf hOrigTy)
  · intro trNd perm origBId origBTy hTrBF hfp hTrOp hTrIn hOrigTy
    obtain ⟨k', hk'Sz, hndK, hfpG⟩ := hLift hfp
    exact (hBit k' hk'Sz trA trB scaleBits aId bId outId outTy aTy bTy
      (hndK.symm ▸ hOp) (hndK.symm ▸ hIn) (hndK.symm ▸ hOut) haTyG hbTyG).2
      trNd perm origBId origBTy hTrBF hfpG hTrOp hTrIn (valueType?_dce_eq hwf hOrigTy)

def Matmul4DNodeBitExact (g : SSAGraph CoreOp) (k : Nat) (trA trB : Bool)
    (aId bId : ValueId) (outTy aTy bTy : TensorType) : Prop :=
  (∀ trNd perm origAId origATy, trA = false →
    findSoleProducerBefore g.nodes.toList k aId = some trNd →
    trNd.op = .transpose perm → trNd.inputs.toList = [origAId] →
    g.valueType? origAId = some origATy →
    perm = #[0, 1, 3, 2] ∧ ∃ h m k' n, m > 1 ∧ k' ≤ 128 ∧ origATy.shape = #[1, h, k', m] ∧
      aTy.shape = #[1, h, m, k'] ∧ bTy.shape = (if trB then #[1, h, n, k'] else #[1, h, k', n]) ∧ outTy.shape = #[1, h, m, n]) ∧
  (∀ trNd perm origBId origBTy, trB = false →
    findSoleProducerBefore g.nodes.toList k bId = some trNd →
    trNd.op = .transpose perm → trNd.inputs.toList = [origBId] →
    g.valueType? origBId = some origBTy →
    perm = #[0, 1, 3, 2] ∧ ∃ h m k' n, k' > 1 ∧ n ≤ 128 ∧
      aTy.shape = (if trA then #[1, h, k', m] else #[1, h, m, k']) ∧ origBTy.shape = #[1, h, n, k'] ∧
      bTy.shape = #[1, h, k', n] ∧ outTy.shape = #[1, h, m, n])

theorem rewriteNodeInPlace_bitExactMatmul4D_ne {g : SSAGraph CoreOp} (hwf : WellFormed g)
    (hBit : GraphBitExactMatmul4D g) {fIdx : Nat} {newOp : CoreOp} {newIns : Array ValueId}
    {newName? : Option String} (hNotTr : ∀ p, newOp ≠ .transpose p)
    {k : Nat} (hk : k < (rewriteNodeInPlace g fIdx newOp newIns newName?).nodes.size)
    (hne : fIdx ≠ k) {trA trB scaleBits aId bId outId outTy aTy bTy}
    (hOp : ((rewriteNodeInPlace g fIdx newOp newIns newName?).nodes[k]'hk).op = .matmul trA trB scaleBits)
    (hIn : ((rewriteNodeInPlace g fIdx newOp newIns newName?).nodes[k]'hk).inputs.toList = [aId, bId])
    (hOut : ((rewriteNodeInPlace g fIdx newOp newIns newName?).nodes[k]'hk).outputs.toList = [(outId, outTy)])
    (haTy : (rewriteNodeInPlace g fIdx newOp newIns newName?).valueType? aId = some aTy)
    (hbTy : (rewriteNodeInPlace g fIdx newOp newIns newName?).valueType? bId = some bTy) :
    Matmul4DNodeBitExact (rewriteNodeInPlace g fIdx newOp newIns newName?) k trA trB aId bId outTy aTy bTy := by
  have hkSz : k < g.nodes.size := rewriteNodeInPlace_size g fIdx newOp newIns newName? ▸ hk
  rw [valueType?_rewriteNodeInPlace] at haTy hbTy
  have hgetK := rewriteNodeInPlace_getElem g fIdx newOp newIns newName? hk
  simp only [hne, ↓reduceIte] at hgetK
  have hK := hBit k hkSz trA trB scaleBits aId bId outId outTy aTy bTy (hgetK ▸ hOp) (hgetK ▸ hIn) (hgetK ▸ hOut) haTy hbTy
  exact ⟨fun trNd perm origAId origATy hTrAF hfp hTrOp hTrIn hOrigTy =>
      hK.1 trNd perm origAId origATy hTrAF
        (findSoleProducerBefore_rewriteNodeInPlace_of_ne hwf hfp fun _ hEq => hNotTr perm (by rw [hEq] at hTrOp; exact hTrOp))
        hTrOp hTrIn (valueType?_rewriteNodeInPlace .. ▸ hOrigTy),
    fun trNd perm origBId origBTy hTrBF hfp hTrOp hTrIn hOrigTy =>
      hK.2 trNd perm origBId origBTy hTrBF
        (findSoleProducerBefore_rewriteNodeInPlace_of_ne hwf hfp fun _ hEq => hNotTr perm (by rw [hEq] at hTrOp; exact hTrOp))
        hTrOp hTrIn (valueType?_rewriteNodeInPlace .. ▸ hOrigTy)⟩

theorem ruleFuseConvAct_preserves_bitExactMatmul4D {g g' : SSAGraph CoreOp}
    (hwf : WellFormed g) (hBit : GraphBitExactMatmul4D g)
    (happ : ruleFuseConvAct.apply g = some g') : GraphBitExactMatmul4D g' := by
  obtain ⟨fIdx, _, j0, _, hj0Sz, _, convAct0, _, _, _, kh0, kw0, sh0, sw0, pads0, groups0, hasBias0,
    _, _, _, _, _, _, _, _, _, hgEq⟩ := ruleFuseConvAct_elim happ
  rw [hgEq]
  intro k hk trA trB scaleBits aId bId outId outTy aTy bTy hOp hIn hOut haTy hbTy
  by_cases hke : fIdx = k
  · subst hke
    have hgetK := rewriteNodeInPlace_getElem g fIdx (.conv kh0 kw0 sh0 sw0 pads0 groups0 hasBias0 convAct0)
      (g.nodes[j0]'hj0Sz).inputs (some (g.nodes[j0]'hj0Sz).name) hk
    simp only [↓reduceIte] at hgetK; rw [hgetK] at hOp; cases hOp
  · exact rewriteNodeInPlace_bitExactMatmul4D_ne hwf hBit (fun _ hc => by cases hc) hk hke hOp hIn hOut haTy hbTy

theorem fuseConvActCore_preserves_bitExactMatmul4D (g : SSAGraph CoreOp)
    (hwf : WellFormed g) (hBit : GraphBitExactMatmul4D g) :
    GraphBitExactMatmul4D (fuseConvActCore g).1 := by
  rw [fuseConvActCore_fst_eq]
  obtain ⟨⟨hwf1, hBit1⟩, _⟩ := applyRewrites_single_ind ruleFuseConvAct
    (fun g => WellFormed g ∧ GraphBitExactMatmul4D g) (fun _ _ => True)
    (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun g0 g1 hP happ => ⟨ruleFuseConvAct_preservesWF g0 g1 hP.1 happ, ruleFuseConvAct_preserves_bitExactMatmul4D hP.1 hP.2 happ⟩)
    (fun _ _ _ _ => trivial) (g.nodes.size + 1) g ⟨hwf, hBit⟩
  exact dce_preserves_bitExactMatmul4D hwf1 hBit1

theorem dce_rewriteNodeInPlace_matmul_bitExactMatmul4D {g : SSAGraph CoreOp}
    (hwf : WellFormed g) (hBit : GraphBitExactMatmul4D g)
    {fIdx : Nat} (hfIdx : fIdx < g.nodes.size) {trA1 trB1 : Bool} {scaleBits : UInt16}
    {inA1 inB1 outId0 : ValueId} {outTy0 : TensorType}
    (hIOut : (g.nodes[fIdx]'hfIdx).outputs.toList = [(outId0, outTy0)])
    (hwfR : WellFormed (rewriteNodeInPlace g fIdx (.matmul trA1 trB1 scaleBits) #[inA1, inB1]))
    (hAt : ∀ aTy bTy, g.valueType? inA1 = some aTy → g.valueType? inB1 = some bTy →
      Matmul4DNodeBitExact g fIdx trA1 trB1 inA1 inB1 outTy0 aTy bTy) :
    GraphBitExactMatmul4D (dce (rewriteNodeInPlace g fIdx (.matmul trA1 trB1 scaleBits) #[inA1, inB1])) := by
  apply dce_preserves_bitExactMatmul4D hwfR
  intro k hk trA trB sb aId bId outId outTy aTy bTy hOp hIn hOut haTy hbTy
  by_cases hke : fIdx = k
  · subst hke
    rw [valueType?_rewriteNodeInPlace] at haTy hbTy
    have hgetK := rewriteNodeInPlace_getElem g fIdx (.matmul trA1 trB1 scaleBits) #[inA1, inB1] none hk
    simp only [↓reduceIte] at hgetK; rw [hgetK] at hOp hIn hOut
    injection hOp with h1 h2 h3; subst h1 h2 h3
    simp only [List.cons.injEq, and_true] at hIn; rcases hIn with ⟨rfl, rfl⟩
    rw [hIOut] at hOut; simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hOut; rcases hOut with ⟨rfl, rfl⟩
    have hLift := hAt aTy bTy haTy hbTy
    have hfpG : ∀ {v trNd p}, findSoleProducerBefore (rewriteNodeInPlace g fIdx (.matmul trA1 trB1 scaleBits) #[inA1, inB1]).nodes.toList fIdx v = some trNd →
        trNd.op = .transpose p → findSoleProducerBefore g.nodes.toList fIdx v = some trNd := fun hfp hTrOp =>
      findSoleProducerBefore_rewriteNodeInPlace_of_ne hwf hfp fun _ hEq => by rw [hEq] at hTrOp; cases hTrOp
    exact ⟨fun trNd perm origAId origATy hF hfp hTrOp hTrIn hOrigTy =>
        hLift.1 trNd perm origAId origATy hF (hfpG hfp hTrOp) hTrOp hTrIn (valueType?_rewriteNodeInPlace .. ▸ hOrigTy),
      fun trNd perm origBId origBTy hF hfp hTrOp hTrIn hOrigTy =>
        hLift.2 trNd perm origBId origBTy hF (hfpG hfp hTrOp) hTrOp hTrIn (valueType?_rewriteNodeInPlace .. ▸ hOrigTy)⟩
  · exact rewriteNodeInPlace_bitExactMatmul4D_ne hwf hBit (fun _ hc => by cases hc) hk hke hOp hIn hOut haTy hbTy

theorem fuseMatmulTransposeStep_preserves_bitExactMatmul4D {g g' : SSAGraph CoreOp}
    (hwf : WellFormed g) (hBit : GraphBitExactMatmul4D g)
    (h : fuseMatmulTransposeStep g = .ok (some g')) : GraphBitExactMatmul4D g' := by
  cases fuseMatmulTransposeStep_elim hwf h with
  | lhs fIdx hfIdx trB0 scaleBits0 aId0 bId0 outId0 outTy0 aTy0 bTy0 j0 hj0Lt hj0Sz perm0 newA
      hIOp hIIn hIOut haTy0 hbTy0 hJ0Op hJ0In hJ0Out _ hgEq =>
    rw [hgEq]
    have hB0 := hBit fIdx hfIdx false trB0 scaleBits0 aId0 bId0 outId0 outTy0 aTy0 bTy0 hIOp hIIn hIOut haTy0 hbTy0
    refine dce_rewriteNodeInPlace_matmul_bitExactMatmul4D hwf hBit hfIdx hIOut
      (matmulTranspose_rewrite_wf hwf hfIdx hj0Lt hj0Sz (.matmul true trB0 scaleBits0) newA bId0
        (Or.inr (hJ0In.symm ▸ List.mem_cons_self ..)) (Or.inl (hIIn.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      fun aTy bTy haTy hbTy => ?_
    obtain rfl := some_eq_of_eq_some hbTy0 hbTy
    refine ⟨(fun _ _ _ _ hF => by cases hF), fun trNd perm origBId origBTy hTrBF hfpBG hTrOp hTrIn hOrigTy => ?_⟩
    rcases hB0.1 (g.nodes[j0]'hj0Sz) perm0 newA aTy rfl (findSoleProducerBefore_of_unique hwf hj0Lt hj0Sz hJ0Out) hJ0Op hJ0In haTy with
      ⟨_, h1, m1, k1, n1, _, _, hOrigASh, hATy1, _, _⟩
    rcases hB0.2 trNd perm origBId origBTy hTrBF hfpBG hTrOp hTrIn hOrigTy with
      ⟨hPermB, h2, m2, k2, n2, hk2Gt, hn2Le, hATy2, hOrigBSh, hBTy2, hOut2⟩
    have hListA : [1, h1, m1, k1] = [1, h2, m2, k2] := congrArg Array.toList (hATy1.symm.trans hATy2)
    cases hListA
    exact ⟨hPermB, h1, m1, k1, n2, hk2Gt, hn2Le, hOrigASh, hOrigBSh, hBTy2, hOut2⟩
  | rhs fIdx hfIdx trA0 scaleBits0 aId0 bId0 outId0 outTy0 aTy0 bTy0 j0 hj0Lt hj0Sz perm0 newB
      hIOp hIIn hIOut haTy0 hbTy0 hJ0Op hJ0In hJ0Out _ hgEq =>
    rw [hgEq]
    have hB0 := hBit fIdx hfIdx trA0 false scaleBits0 aId0 bId0 outId0 outTy0 aTy0 bTy0 hIOp hIIn hIOut haTy0 hbTy0
    refine dce_rewriteNodeInPlace_matmul_bitExactMatmul4D hwf hBit hfIdx hIOut
      (matmulTranspose_rewrite_wf hwf hfIdx hj0Lt hj0Sz (.matmul trA0 true scaleBits0) aId0 newB
        (Or.inl (hIIn.symm ▸ List.mem_cons_self ..)) (Or.inr (hJ0In.symm ▸ List.mem_cons_self ..)))
      fun aTy bTy haTy hbTy => ?_
    obtain rfl := some_eq_of_eq_some haTy0 haTy
    refine ⟨fun trNd perm origAId origATy hTrAF hfpAG hTrOp hTrIn hOrigTy => ?_, fun _ _ _ _ hF => by cases hF⟩
    rcases hB0.1 trNd perm origAId origATy hTrAF hfpAG hTrOp hTrIn hOrigTy with
      ⟨hPermA, h1, m1, k1, n1, hm1Gt, hk1Le, hOrigASh, hATy1, hBTy1, hOut1⟩
    rcases hB0.2 (g.nodes[j0]'hj0Sz) perm0 newB bTy rfl (findSoleProducerBefore_of_unique hwf hj0Lt hj0Sz hJ0Out) hJ0Op hJ0In hbTy with
      ⟨_, h2, m2, k2, n2, _, _, _, hOrigBSh, hBTy2, _⟩
    have hListB : [1, h1, k1, n1] = [1, h2, k2, n2] := congrArg Array.toList (hBTy1.symm.trans hBTy2)
    cases hListB
    exact ⟨hPermA, h1, m1, k1, n1, hm1Gt, hk1Le, hOrigASh, hATy1, hOrigBSh, hOut1⟩

theorem fuseMatmulTransposeStep_bitExact_of_laws {α : Type} (sem : OpSemantics CoreOp α)
    (hLHS : ∀ (trB : Bool) (scaleBits : UInt16) (h m k n : Nat) (origA aT b y : TensorVal α) (aTy outTy : TensorType),
      m > 1 → k ≤ 128 → origA.shape = [1, h, k, m] →
      b.shape = (if trB then [1, h, n, k] else [1, h, k, n]) → outTy.shape = #[1, h, m, n] →
      sem.evalOp (.transpose #[0, 1, 3, 2]) [origA] [aTy] = some [aT] →
      sem.evalOp (.matmul false trB scaleBits) [aT, b] [outTy] = some [y] →
      sem.evalOp (.matmul true trB scaleBits) [origA, b] [outTy] = some [y])
    (hRHS : ∀ (trA : Bool) (scaleBits : UInt16) (h m k n : Nat) (a origB bT y : TensorVal α) (bTy outTy : TensorType),
      k > 1 → n ≤ 128 → a.shape = (if trA then [1, h, k, m] else [1, h, m, k]) →
      origB.shape = [1, h, n, k] → outTy.shape = #[1, h, m, n] →
      sem.evalOp (.transpose #[0, 1, 3, 2]) [origB] [bTy] = some [bT] →
      sem.evalOp (.matmul trA false scaleBits) [a, bT] [outTy] = some [y] →
      sem.evalOp (.matmul trA true scaleBits) [a, origB] [outTy] = some [y])
    {g g' : SSAGraph CoreOp} (hwf : WellFormed g) (hBit : GraphBitExactMatmul4D g)
    (h : fuseMatmulTransposeStep g = .ok (some g')) : SemRefines sem g g' :=
  fuseMatmulTransposeStep_sem_gen sem hwf h
    (fun hidx hjLt hjSz hIOp hIIn hIOut haTy hbTy hOrigTy hJOp hJIn hJOut _ hOrigSh _ hbSh hTr hMm => by
      obtain ⟨rfl, hH, m, k, n, hmGt1, hkLe128, hOrigASh, _, hbTySh, houtSh⟩ :=
        (hBit _ hidx false _ _ _ _ _ _ _ _ hIOp hIIn hIOut haTy hbTy).1
          (g.nodes[_]'hjSz) _ _ _ rfl (findSoleProducerBefore_of_unique hwf hjLt hjSz hJOut) hJOp hJIn hOrigTy
      exact hLHS _ _ hH m k n _ _ _ _ _ _ hmGt1 hkLe128 (hOrigSh.trans (by rw [hOrigASh]))
        (by rw [hbSh, hbTySh]; cases ‹Bool› <;> rfl) houtSh hTr hMm)
    (fun hidx hjLt hjSz hIOp hIIn hIOut haTy hbTy hOrigTy hJOp hJIn hJOut _ haSh hOrigSh _ hTr hMm => by
      obtain ⟨rfl, hH, m, k, n, hkGt1, hnLe128, haTySh, hOrigBSh, _, houtSh⟩ :=
        (hBit _ hidx _ false _ _ _ _ _ _ _ hIOp hIIn hIOut haTy hbTy).2
          (g.nodes[_]'hjSz) _ _ _ rfl (findSoleProducerBefore_of_unique hwf hjLt hjSz hJOut) hJOp hJIn hOrigTy
      exact hRHS _ _ hH m k n _ _ _ _ _ _ hkGt1 hnLe128 (by rw [haSh, haTySh]; cases ‹Bool› <;> rfl)
        (hOrigSh.trans (by rw [hOrigBSh])) houtSh hTr hMm)

theorem fuseMatmulTransposeLoop_bitExact_of_laws {α : Type} (sem : OpSemantics CoreOp α)
    (hStep : ∀ g g', WellFormed g → GraphBitExactMatmul4D g →
      fuseMatmulTransposeStep g = .ok (some g') → SemRefines sem g g')
    (fuel : Nat) (g g' : SSAGraph CoreOp) (acc cnt : Nat)
    (hwf : WellFormed g) (hBit : GraphBitExactMatmul4D g)
    (h : fuseMatmulTransposeLoop fuel g acc = .ok (g', cnt)) : SemRefines sem g g' :=
  (exceptFuelLoop_ind fuseMatmulTransposeStep fuseMatmulTransposeLoop
    (fun _ _ => rfl) fuseMatmulTransposeLoop_succ
    (fun g => WellFormed g ∧ GraphBitExactMatmul4D g) (fun _ _ => True) (SemRefines sem)
    (semRefines_refl sem) (fun _ _ _ => semRefines_trans sem)
    (fun _ _ hP hs => ⟨fuseMatmulTransposeStep_wf hP.1 hs, fuseMatmulTransposeStep_preserves_bitExactMatmul4D hP.1 hP.2 hs⟩)
    (fun _ _ _ _ _ => trivial)
    (fun _ g0 g1 hP _ hs => hStep g0 g1 hP.1 hP.2 hs) fuel g g' acc cnt ⟨hwf, hBit⟩ trivial h).2

theorem fuseMatmulTranspose4D_bitExact_coreFp16Sem : S_fuseMatmulTranspose4D_bitExact_coreFp16Sem :=
  fun g g' cnt hwf hBit h =>
    fuseMatmulTransposeLoop_bitExact_of_laws coreFp16Sem
      (fun _ _ hwf0 hBit0 hs => fuseMatmulTransposeStep_bitExact_of_laws coreFp16Sem
        (fun trB sb hh m k n origA aT b _ _ outTy hm hk hO hB hOut hTr hMm =>
          matmulTranspose4D_bitExact_coreFp16Sem.2 trB sb hh m k n origA aT b outTy hm hk hO hB hOut hTr ▸ hMm)
        (fun trA sb hh m k n a origB bT _ _ outTy hk hn hA hO hOut hTr hMm =>
          matmulTranspose4D_bitExact_coreFp16Sem.1 trA sb hh m k n a origB bT outTy hk hn hA hO hOut hTr ▸ hMm)
        hwf0 hBit0 hs)
      _ g g' 0 cnt hwf hBit h

end Vane.Proofs
