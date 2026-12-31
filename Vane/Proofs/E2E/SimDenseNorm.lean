module

import Vane.Proofs.E2E.SimDenseAct
import Vane.Proofs.LayoutLift.Scalar
import Vane.Proofs.CoreToHwx.ConstBinary
import all Vane.Pe
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimExtendedBase
import Vane.Proofs.E2E.SimExtendedRuntime.State
public import Vane.Proofs.E2E.SimExtendedOps.Core
import Vane.Proofs.E2E.SimHelpers.ConcatReshape
import Vane.Proofs.E2E.SimNormActHelpers.BroadcastBinary
import Vane.Proofs.E2E.SimNormActHelpers.ShapeSteps
import Vane.Proofs.BackendDag.Core.NeNorm

public section

/-!
# Extended ONNX InstanceNormalization Simulation (`Vane.Proofs.E2E.SimDenseNorm`)

Proves 0-ULP simulation against `evalOnnxNodeExtended` for `InstanceNormalization`
(opset ≥ 6, 4D `[1, C, H, W]` and 3D `[1, C, W]` inputs), including 0-ULP elision of
identity `scale = 1.0` (`0x3c00`) and/or `bias = +0.0` (`0x0000`) affine PE tasks.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs
open Vane.Proofs.ProofHelpers

private theorem finAllEqAux_spec {n : Nat} {f : Fin n → UInt16} {target : UInt16} :
    ∀ k, finAllEqAux n f target k = true → ∀ i (hi : i < n), i < k → f ⟨i, hi⟩ = target
  | 0, _, _, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | k + 1, h, i, hi, hlt => by
    unfold finAllEqAux at h
    by_cases hk : k < n
    · rw [dite_eq_left hk] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      by_cases heq : i = k
      · subst heq; exact h.1
      · exact finAllEqAux_spec k h.2 i hi (by omega)
    · rw [dite_eq_right hk] at h
      exact finAllEqAux_spec k h i hi (by omega)

private theorem tensorValAllEq_spec {tv : TensorVal UInt16} {target : UInt16}
    (h : tensorValAllEq tv target = true) (idx : Fin (shapeProd tv.shape)) :
    tv.data idx = target :=
  finAllEqAux_spec (shapeProd tv.shape) h idx.val idx.isLt idx.isLt

private theorem round16_ofBits_of_neNorm (u : UInt16) (hNorm : neNorm u = u) :
    F16Exact.round16 (F16Exact.ofBits u) = u := by
  by_cases h31 : (u &&& 0x7c00) = 0x7c00
  · have hcases : u = 0x7c00 ∨ u = 0xfc00 := by
      have hne : u ≠ 0x8000 := by intro h; subst h; cases h31
      unfold neNorm at hNorm
      rw [beq_false_of_ne hne, h31] at hNorm
      simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hNorm
      have h31Nat : (u.toNat &&& 0x7c00) = 0x7c00 := by
        simpa [UInt16.toNat_and] using congrArg UInt16.toNat h31
      have hfcNat : (u.toNat &&& 0xfc00) = u.toNat := by
        simpa [UInt16.toNat_and] using congrArg UInt16.toNat hNorm
      have hlt := u.toNat_lt
      by_cases hs : u.toNat < 32768
      · left; apply UInt16.toNat_inj.mp
        change u.toNat = 0x7c00
        apply Nat.eq_of_testBit_eq; intro i
        have h1 := congrArg (fun x => x.testBit i) h31Nat
        have h2 := congrArg (fun x => x.testBit i) hfcNat
        rw [Nat.testBit_and] at h1 h2
        by_cases hi10 : i < 10
        · have hf : (0xfc00 : Nat).testBit i = false := by
            have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have h7 : (0x7c00 : Nat).testBit i = false := by
            have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [hf, Bool.and_false] at h2; rw [← h2, h7]
        · by_cases hi15 : i < 15
          · have h7 : (0x7c00 : Nat).testBit i = true := by
              have : i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
              rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
            rw [h7, Bool.and_true] at h1; rw [h1, h7]
          · have h15le : 15 ≤ i := by omega
            have hpow : 2 ^ 15 ≤ 2 ^ i := Nat.pow_le_pow_right (n := 2) (by decide) h15le
            have hu0 : u.toNat.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs hpow)
            have h70 : (0x7c00 : Nat).testBit i = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x7c00 < 2 ^ 15) hpow)
            rw [hu0, h70]
      · right; apply UInt16.toNat_inj.mp
        change u.toNat = 0xfc00
        apply Nat.eq_of_testBit_eq; intro i
        have h1 := congrArg (fun x => x.testBit i) h31Nat
        have h2 := congrArg (fun x => x.testBit i) hfcNat
        rw [Nat.testBit_and] at h1 h2
        by_cases hi10 : i < 10
        · have hf : (0xfc00 : Nat).testBit i = false := by
            have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [hf, Bool.and_false] at h2; rw [← h2, hf]
        · by_cases hi15 : i < 15
          · have h7 : (0x7c00 : Nat).testBit i = true := by
              have : i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
              rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
            have hf : (0xfc00 : Nat).testBit i = true := by
              have : i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
              rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
            rw [h7, Bool.and_true] at h1; rw [h1, hf]
          · by_cases hi16 : i = 15
            · subst hi16
              have hu1 : u.toNat.testBit 15 = true := by
                simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
              rw [hu1]; rfl
            · have h16le : 16 ≤ i := by omega
              have hpow : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (n := 2) (by decide) h16le
              have hu0 : u.toNat.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt hpow)
              have hf0 : (0xfc00 : Nat).testBit i = false :=
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0xfc00 < 2 ^ 16) hpow)
              rw [hu0, hf0]
    rcases hcases with rfl | rfl <;> rfl
  · have h := nePoolScaleMul_one_of_neNorm u hNorm
    unfold nePoolScaleMul at h
    rw [beq_false_of_ne h31] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have h1 : F16Exact.ofBits 0x3c00 = ⟨false, 1024, -10⟩ := rfl
    rw [h1] at h
    dsimp only [PeScalar.mul] at h
    have hsc := Vane.Proofs.round16_scale2 (F16Exact.ofBits u).neg (F16Exact.ofBits u).mag (F16Exact.ofBits u).exp 10
    have hmulEq : (⟨(F16Exact.ofBits u).neg != false, (F16Exact.ofBits u).mag * 1024, (F16Exact.ofBits u).exp + (-10 : Int)⟩ : F16Exact) =
        ⟨(F16Exact.ofBits u).neg, (F16Exact.ofBits u).mag * 2 ^ 10, (F16Exact.ofBits u).exp - (10 : Nat)⟩ := by
      simp [Bool.bne_false]; rfl
    rw [hmulEq, hsc] at h
    exact h

private theorem peF16Binary_mul_one_of_neNorm (u : UInt16) (hNorm : neNorm u = u) :
    peF16Binary .mul u 0x3c00 = u := by
  have h1 : F16Exact.ofBits 0x3c00 = ⟨false, 1024, -10⟩ := rfl
  have hInner : F16Exact.round16 (PeScalar.mul (F16Exact.ofBits u) (F16Exact.ofBits 0x3c00)) = u := by
    rw [h1]; dsimp only [PeScalar.mul]
    have hmulEq : (⟨(F16Exact.ofBits u).neg != false, (F16Exact.ofBits u).mag * 1024, (F16Exact.ofBits u).exp + (-10 : Int)⟩ : F16Exact) =
        ⟨(F16Exact.ofBits u).neg, (F16Exact.ofBits u).mag * 2 ^ 10, (F16Exact.ofBits u).exp - (10 : Nat)⟩ := by
      simp [Bool.bne_false]; rfl
    rw [hmulEq, Vane.Proofs.round16_scale2]
    exact round16_ofBits_of_neNorm u hNorm
  unfold peF16Binary BinaryOp.apply
  change F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 (PeScalar.mul (F16Exact.ofBits u) (F16Exact.ofBits 0x3c00)))) = u
  rw [hInner, round16_ofBits_of_neNorm u hNorm]

private theorem peF16Binary_add_zero_of_neNorm (u : UInt16) (hNorm : neNorm u = u) :
    peF16Binary .add u 0x0000 = u := by
  have hInner : F16Exact.round16 (F16Exact.add (F16Exact.ofBits u) (F16Exact.ofBits 0x0000)) = u := by
    have h0 : F16Exact.ofBits 0x0000 = ⟨false, 0, -24⟩ := rfl
    rw [h0]
    unfold F16Exact.add
    dsimp only
    let a := F16Exact.ofBits u
    let e := min a.exp (-24)
    change F16Exact.round16 ⟨decide (a.sigAt e + ({ neg := false, mag := 0, exp := -24 } : F16Exact).sigAt e < 0),
      (a.sigAt e + ({ neg := false, mag := 0, exp := -24 } : F16Exact).sigAt e).natAbs, e⟩ = u
    have hz : ({ neg := false, mag := 0, exp := -24 } : F16Exact).sigAt e = 0 := by simp [F16Exact.sigAt]
    rw [hz, Int.add_zero]
    have hle : e ≤ a.exp := Int.min_le_left _ _
    let k := (a.exp - e).toNat
    have heqExp : e = a.exp - (k : Int) := by omega
    by_cases hmag : a.mag = 0
    · have hs0 : a.sigAt e = 0 := by simp [F16Exact.sigAt, hmag]
      rw [hs0]; simp only [Int.lt_irrefl, decide_false, Int.natAbs_zero]
      have ha0 : F16Exact.round16 a = 0 := by unfold F16Exact.round16; simp [hmag]
      rw [← round16_ofBits_of_neNorm u hNorm]
      change F16Exact.round16 ⟨false, 0, e⟩ = F16Exact.round16 a
      rw [ha0]; rfl
    · have hpos : 0 < (a.mag * 2 ^ k : Nat) := Nat.mul_pos (Nat.pos_of_ne_zero hmag) (Nat.pow_pos (by decide))
      have hCast : ((a.mag : Int) * (2 : Int) ^ k) = ((a.mag * 2 ^ k : Nat) : Int) := by
        rw [Int.natCast_mul, Int.natCast_pow]; rfl
      have hNeg : decide (a.sigAt e < 0) = a.neg := by
        unfold F16Exact.sigAt
        change decide ((if a.neg = true then -((a.mag : Int) * (2 : Int) ^ k) else ((a.mag : Int) * (2 : Int) ^ k)) < 0) = a.neg
        rw [hCast]
        cases hna : a.neg <;> simp only [↓reduceIte, Bool.false_eq_true]
        · exact decide_eq_false (by omega)
        · exact decide_eq_true (by omega)
      have hAbs : (a.sigAt e).natAbs = a.mag * 2 ^ k := by
        unfold F16Exact.sigAt
        change (if a.neg = true then -((a.mag : Int) * (2 : Int) ^ k) else ((a.mag : Int) * (2 : Int) ^ k)).natAbs = a.mag * 2 ^ k
        rw [hCast]
        cases hna : a.neg <;> simp only [↓reduceIte, Bool.false_eq_true, Int.natAbs_neg, Int.natAbs_natCast]
      rw [hNeg, hAbs, heqExp, Vane.Proofs.round16_scale2]
      exact round16_ofBits_of_neNorm u hNorm
  unfold peF16Binary BinaryOp.apply
  change F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 (F16Exact.add (F16Exact.ofBits u) (F16Exact.ofBits 0x0000)))) = u
  rw [hInner, round16_ofBits_of_neNorm u hNorm]

private theorem evalCoreBinaryVal_eq_self_of_const {bop : ElemBinaryOp} {peBin : PeBinOp}
    (hPe : coreBinaryToPeBinOp? bop = some peBin)
    {x z y : TensorVal UInt16} {target : UInt16}
    (hZConst : ∀ idx, z.data idx = target)
    (hId : ∀ idx, peF16Binary (peBinOpToMachine peBin) (x.data idx) target = x.data idx)
    (hEv : evalCoreBinaryVal bop x z { shape := x.shape.toArray, dtype := .fp16 } = some [y]) :
    y = x := by
  unfold evalCoreBinaryVal at hEv
  simp only [List.toList_toArray] at hEv
  split at hEv
  · cases hEv
  · split at hEv
    · cases hEv
    · split at hEv
      · cases hEv
      · rename_i outD hOut
        split at hEv
        · rename_i dx dz hL hR
          split at hEv
          · rename_i hP
            split at hEv
            · rename_i hb
              rw [hPe] at hEv
              simp only [Option.some.injEq, List.cons.injEq, and_true] at hEv
              subst hEv
              have hDxEq : dx = outD := by
                unfold logicalToDims? at hOut
                unfold alignToLogical? at hL
                split at hOut
                · rename_i c h w hEq
                  rw [hEq] at hL
                  split at hOut
                  · cases hOut; simp_all
                  · cases hOut
                · rename_i h m k hEq
                  rw [hEq] at hL
                  split at hOut
                  · cases hOut; simp_all
                  · cases hOut
                · rename_i c hEq
                  rw [hEq] at hL
                  split at hOut
                  · cases hOut; simp_all
                  · cases hOut
                · cases hOut
              subst hDxEq
              cases x with | mk xSh xData =>
              dsimp only [tensorToTensorValLogical, tensorValToTensorAligned] at hId ⊢
              congr 1
              funext idx
              have hBgetL : ∀ ch r col,
                  (tensorValToTensorAligned dx { shape := xSh, data := xData } hP.1).bget hb.1 ch r col =
                    xData ⟨(ch.val * dx.h + r.val) * dx.w + col.val, by
                      have h1 := mul_add_lt_mul ch.isLt r.isLt
                      have h2 := mul_add_lt_mul h1 col.isLt
                      rw [hP.1]; simpa [Nat.mul_assoc] using h2⟩ := by
                intro ch r col
                unfold Tensor.bget tensorValToTensorAligned
                have hC : (if (dx.c == 1) = true then (0 : Nat) else ch.val) = ch.val := by
                  by_cases hc : dx.c = 1
                  · simp [hc]; omega
                  · simp [hc]
                have hH : (if (dx.h == 1) = true then (0 : Nat) else r.val) = r.val := by
                  by_cases hh : dx.h = 1
                  · simp [hh]; omega
                  · simp [hh]
                have hW : (if (dx.w == 1) = true then (0 : Nat) else col.val) = col.val := by
                  by_cases hw : dx.w = 1
                  · simp [hw]; omega
                  · simp [hw]
                congr 1; apply Fin.ext
                simp only [flatIdx4D, bcastIdx, hC, hH, hW, Nat.add_mul, Nat.mul_assoc]
              have hBgetR : ∀ ch r col,
                  (tensorValToTensorAligned dz z hP.2.1).bget hb.2 ch r col = target := by
                intro ch r col
                unfold Tensor.bget tensorValToTensorAligned
                exact hZConst _
              rw [hBgetL, hBgetR, hId]
              congr 1; apply Fin.ext
              have h1 := Nat.div_add_mod idx.val (dx.h * dx.w)
              have h2 := Nat.div_add_mod (idx.val % (dx.h * dx.w)) dx.w
              calc ((idx.val / (dx.h * dx.w) * dx.h + idx.val % (dx.h * dx.w) / dx.w) * dx.w +
                    idx.val % (dx.h * dx.w) % dx.w)
                  = idx.val / (dx.h * dx.w) * (dx.h * dx.w) +
                    (idx.val % (dx.h * dx.w) / dx.w * dx.w + idx.val % (dx.h * dx.w) % dx.w) := by
                      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
                _ = idx.val / (dx.h * dx.w) * (dx.h * dx.w) + idx.val % (dx.h * dx.w) := by
                      rw [Nat.mul_comm (idx.val % (dx.h * dx.w) / dx.w) dx.w, h2]
                _ = idx.val := by rw [Nat.mul_comm (idx.val / (dx.h * dx.w)) (dx.h * dx.w), h1]
            · cases hEv
          · cases hEv
        · cases hEv

private theorem evalCoreBinaryVal_neNorm_of_pe {bop : ElemBinaryOp} {peBin : PeBinOp}
    (hPe : coreBinaryToPeBinOp? bop = some peBin)
    {x z y : TensorVal UInt16} {outTy : TensorType}
    (hEv : evalCoreBinaryVal bop x z outTy = some [y]) :
    ∀ idx, neNorm (y.data idx) = y.data idx := by
  unfold evalCoreBinaryVal at hEv
  dsimp only at hEv
  split at hEv
  · cases hEv
  · split at hEv
    · cases hEv
    · split at hEv
      · cases hEv
      · split at hEv
        · split at hEv
          · split at hEv
            · rw [hPe] at hEv
              simp only [Option.some.injEq, List.cons.injEq, and_true] at hEv
              subst hEv
              intro idx
              exact neNorm_round16 _
            · cases hEv
          · cases hEv
        · cases hEv

private theorem emitInstanceNormCore7_sim
    {baseName : String} {inVid nv : Nat}
    {c h w : Nat} {epsBits : UInt16}
    {envCur : Env CoreQuantScalar} {x4 : TensorVal UInt16}
    (hc : 0 < c ∧ c ≤ 65535) (hh : 0 < h ∧ h ≤ 65535) (hw : 0 < w ∧ w ≤ 65535)
    (hRsqrtLut : checkUnshiftedGeneralLut "InstanceNormalization" (.rsqrt 0.0) = .ok ())
    (hInLt : inVid < nv)
    (hInEnv : envCur inVid = some (liftFp16Tensor x4))
    (hXSh : x4.shape = [1, c, h, w]) :
    let res := emitGroupNormCore7 baseName inVid [1, c, h, w] [1, c, 1, 1] #[2, 3] epsBits nv
    ∃ (muVal diffVal sqVal varVal varEpsVal invStdVal normVal : TensorVal UInt16)
      (envOut : Env CoreQuantScalar),
      evalOnnxCoreReduceTensor "InstanceNormalization" .mean #[2, 3] 0 x4 = .ok muVal ∧
      evalOnnxCoreBinaryTensor "InstanceNormalization" .sub x4 muVal = .ok diffVal ∧
      evalOnnxCoreUnaryTensor "InstanceNormalization" .square diffVal = .ok sqVal ∧
      evalOnnxCoreReduceTensor "InstanceNormalization" .mean #[2, 3] 0 sqVal = .ok varVal ∧
      evalOnnxCoreUnaryTensor "InstanceNormalization" (.scalarAdd epsBits) varVal = .ok varEpsVal ∧
      evalOnnxCoreLutTensor "InstanceNormalization" (.lut (.rsqrt 0.0)) varEpsVal = .ok invStdVal ∧
      evalOnnxCoreBinaryTensor "InstanceNormalization" .mul diffVal invStdVal = .ok normVal ∧
      normVal.shape = [1, c, h, w] ∧
      (∀ idx, neNorm (normVal.data idx) = normVal.data idx) ∧
      res.1 = nv + 7 ∧
      res.2.1 = nv + 6 ∧
      evalNodes onnxCoreQuantSem envCur res.2.2 = some envOut ∧
      evalNodes coreFp16QuantSem envCur res.2.2 = some envOut ∧
      envOut (nv + 6) = some (liftFp16Tensor normVal) ∧
      (∀ v, v < nv → envOut v = envCur v) ∧
      (∀ v, nv + 7 ≤ v → envOut v = envCur v) := by
  dsimp only [emitGroupNormCore7]
  have hValTD : ∀ a b d0, 0 < a ∧ a ≤ 65535 → 0 < b ∧ b ≤ 65535 → 0 < d0 ∧ d0 ≤ 65535 →
      validateTensorDims { c := a, h := b, w := d0 } "InstanceNormalization" = .ok () := by
    intro a b d0 ha hb hd; unfold Vane.Pe.validateTensorDims
    have h1 : (a == 0 || a > 65535) = false := by simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
    have h2 : (b == 0 || b > 65535) = false := by simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
    have h3 : (d0 == 0 || d0 > 65535) = false := by simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
    simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
  have hVal4D : ∀ a b d0, 0 < a ∧ a ≤ 65535 → 0 < b ∧ b ≤ 65535 → 0 < d0 ∧ d0 ≤ 65535 →
      validateCoreLutShape "InstanceNormalization" [1, a, b, d0] = .ok [1, a, b, d0] := by
    intro a b d0 ha hb hd; unfold validateCoreLutShape
    have hL : logicalToDims? [1, a, b, d0] = some { c := a, h := b, w := d0 } := by unfold logicalToDims?; simp [ha.1, hb.1, hd.1]
    rw [hL]; simp [bind, Except.bind, pure, Except.pure, hValTD a b d0 ha hb hd]
  have hValWork := hVal4D c h w hc hh hw
  have hValRed := hVal4D c 1 1 hc ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
  have hResRed : resolveCoreReduceStep "InstanceNormalization" .mean [1, c, h, w] #[2, 3] =
      .ok ([1, c, 1, 1], [1, c, 1, 1], #[2, 3]) := by
    unfold resolveCoreReduceStep
    have hRed : onnxReduceKeepDimsShape [1, c, h, w] #[2, 3] = [1, c, 1, 1] := rfl
    have hLogIn : logicalToDims? [1, c, h, w] = some { c := c, h := h, w := w } := by unfold logicalToDims?; simp [hc.1, hh.1, hw.1]
    have hLogOut : logicalToDims? [1, c, 1, 1] = some { c := c, h := 1, w := 1 } := by unfold logicalToDims?; simp [hc.1]
    have hParse : parseCoreReduceAxesLogical? 4 #[2, 3] = some (false, true, true) := by decide
    rw [hRed, hLogIn]
    simp only [bind, Except.bind, pure, Except.pure, hValTD c h w hc hh hw, hLogOut,
      List.length_cons, List.length_nil, hParse, expectedReduceLogicalShape?,
      bne_self_eq_false, Bool.or_false, Bool.true_or, ↓reduceIte, Bool.false_eq_true]
  have hBcastRed : onnxBroadcastShape? [1, c, h, w] [1, c, 1, 1] = some [1, c, h, w] := by
    unfold onnxBroadcastShape?
    simp [onnxBroadcastShapeAux, show c ≠ 0 by omega, show h ≠ 0 by omega, show w ≠ 0 by omega]
    by_cases h2 : h = 1 <;> by_cases h3 : w = 1 <;> simp [h2, h3]
  have hBinChk : checkCoreBinaryBroadcast "InstanceNormalization" [1, c, h, w] [1, c, 1, 1] [1, c, h, w] = .ok () := by
    unfold checkCoreBinaryBroadcast
    have hO : logicalToDims? [1, c, h, w] = some { c := c, h := h, w := w } := by unfold logicalToDims?; simp [hc.1, hh.1, hw.1]
    have hL : alignToLogical? [1, c, h, w] [1, c, h, w] = some { c := c, h := h, w := w } := by unfold alignToLogical?; simp; omega
    have hR : alignToLogical? [1, c, 1, 1] [1, c, h, w] = some { c := c, h := 1, w := 1 } := by unfold alignToLogical?; simp; omega
    have hBc : bcastCompatible { c := c, h := h, w := w } { c := c, h := 1, w := 1 } { c := c, h := h, w := w } = true := by
      unfold bcastCompatible; simp; omega
    simp [hO, hL, hR, hBc, pure, Except.pure]
  have hLiftX : liftOnnxToCoreTensorVal x4 = x4 := liftOnnxToCoreTensorVal_eq_self x4 (by rw [hXSh]; rfl)
  -- Step 1: mean
  obtain ⟨muVal, hEvMean, hMuSh, _, hMeanNd⟩ :=
    evalOnnxCoreReduceTensor_step (nodeName := s!"{baseName}_mean") (outVid := nv)
      (Or.inl rfl) hResRed hXSh (by rw [hLiftX]; exact hInEnv)
  have hLiftMu : liftOnnxToCoreTensorVal muVal = muVal := liftOnnxToCoreTensorVal_eq_self muVal (by rw [hMuSh]; rfl)
  rw [hLiftMu] at hMeanNd
  let env1 := Env.set envCur nv (liftFp16Tensor muVal)
  -- Step 2: diff = sub x4 muVal
  have hEnv1X : env1 inVid = some (liftFp16Tensor x4) := by
    dsimp only [env1]; rw [Env.set_ne _ _ _ _ (Nat.ne_of_lt hInLt)]; exact hInEnv
  have hEnv1Mu : env1 nv = some (liftFp16Tensor muVal) := Env.set_eq _ _ _
  have hChkSub : checkCoreBinaryBroadcast "InstanceNormalization" x4.shape muVal.shape [1, c, h, w] = .ok () := by
    rw [hXSh, hMuSh]; exact hBinChk
  obtain ⟨diffVal, hEvSubCore, hDiffSh, _⟩ :=
    evalCoreBinaryVal_of_check (bop := .sub) (Or.inr (Or.inl rfl)) hChkSub
  have hEvSub : evalOnnxCoreBinaryTensor "InstanceNormalization" .sub x4 muVal = .ok diffVal := by
    unfold evalOnnxCoreBinaryTensor; rw [hXSh, hMuSh, hBcastRed]; simp only [hEvSubCore, pure, Except.pure]
  have hSubNd : evalNode onnxCoreQuantSem env1 {
      name := s!"{baseName}_sub", op := .elemBinary .sub, inputs := #[inVid, nv],
      outputs := #[(nv + 1, { shape := #[1, c, h, w], dtype := .fp16 })]
    } = some (Env.set env1 (nv + 1) (liftFp16Tensor diffVal)) :=
    evalSingleOutputNode_sem onnxCoreQuantSem env1 _ [liftFp16Tensor x4, liftFp16Tensor muVal]
      (nv + 1) _ diffVal rfl (by simp [lookupAll, hEnv1X, hEnv1Mu])
      (by simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
            unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor, coreFp16EvalCompute, hEvSubCore])
      (by simpa using hDiffSh)
  let env2 := Env.set env1 (nv + 1) (liftFp16Tensor diffVal)
  -- Step 3: sq = square diffVal
  have hLiftDiff : liftOnnxToCoreTensorVal diffVal = diffVal := liftOnnxToCoreTensorVal_eq_self diffVal (by rw [hDiffSh]; rfl)
  obtain ⟨sqVal, hEvSq, hSqSh, hSqNd⟩ :=
    evalOnnxCoreUnaryTensor_step (uop := .square) (nodeName := s!"{baseName}_sq")
      (inVid := nv + 1) (outVid := nv + 2) (envCur := env2)
      (dagOp := .peSquare) rfl hValWork hDiffSh (by rw [hLiftDiff]; exact Env.set_eq env1 (nv + 1) _)
  have hLiftSq : liftOnnxToCoreTensorVal sqVal = sqVal := liftOnnxToCoreTensorVal_eq_self sqVal (by rw [hSqSh]; rfl)
  rw [hLiftSq] at hSqNd
  let env3 := Env.set env2 (nv + 2) (liftFp16Tensor sqVal)
  -- Step 4: var = mean sqVal
  obtain ⟨varVal, hEvVar, hVarSh, _, hVarNd⟩ :=
    evalOnnxCoreReduceTensor_step (nodeName := s!"{baseName}_var")
      (inVid := nv + 2) (outVid := nv + 3) (envCur := env3)
      (Or.inl rfl) hResRed hSqSh (by rw [hLiftSq]; exact Env.set_eq env2 (nv + 2) _)
  have hLiftVar : liftOnnxToCoreTensorVal varVal = varVal := liftOnnxToCoreTensorVal_eq_self varVal (by rw [hVarSh]; rfl)
  rw [hLiftVar] at hVarNd
  let env4 := Env.set env3 (nv + 3) (liftFp16Tensor varVal)
  -- Step 5: varEps = scalarAdd epsBits varVal
  obtain ⟨varEpsVal, hEvEps, hVarEpsSh, hEpsNd⟩ :=
    evalOnnxCoreUnaryTensor_step (uop := .scalarAdd epsBits) (nodeName := s!"{baseName}_eps")
      (inVid := nv + 3) (outVid := nv + 4) (envCur := env4)
      (dagOp := .peChain none (some epsBits) none) rfl hValRed hVarSh (by rw [hLiftVar]; exact Env.set_eq env3 (nv + 3) _)
  have hLiftEps : liftOnnxToCoreTensorVal varEpsVal = varEpsVal := liftOnnxToCoreTensorVal_eq_self varEpsVal (by rw [hVarEpsSh]; rfl)
  rw [hLiftEps] at hEpsNd
  let env5 := Env.set env4 (nv + 4) (liftFp16Tensor varEpsVal)
  -- Step 6: invStd = rsqrt varEpsVal
  obtain ⟨invStdVal, hEvRsqrt, hInvStdSh, _, hRsqrtOnnx, hRsqrtCore⟩ :=
    evalOnnxCoreLutTensor_step (nodeName := s!"{baseName}_rsqrt")
      (inVid := nv + 4) (outVid := nv + 5) (envCur := env5)
      hValRed hRsqrtLut hVarEpsSh (by rw [hLiftEps]; exact Env.set_eq env4 (nv + 4) _)
  have hLiftInv : liftOnnxToCoreTensorVal invStdVal = invStdVal := liftOnnxToCoreTensorVal_eq_self invStdVal (by rw [hInvStdSh]; rfl)
  rw [hLiftInv] at hRsqrtOnnx hRsqrtCore
  let env6 := Env.set env5 (nv + 5) (liftFp16Tensor invStdVal)
  -- Step 7: norm = mul diffVal invStdVal
  have hEnv6Diff : env6 (nv + 1) = some (liftFp16Tensor diffVal) := by
    dsimp only [env6, env5, env4, env3, env2]
    rw [Env.set_ne _ _ _ _ (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ _ (Nat.ne_of_lt (by omega)),
      Env.set_ne _ _ _ _ (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ _ (Nat.ne_of_lt (by omega)), Env.set_eq]
  have hEnv6Inv : env6 (nv + 5) = some (liftFp16Tensor invStdVal) := Env.set_eq _ _ _
  have hChkMul : checkCoreBinaryBroadcast "InstanceNormalization" diffVal.shape invStdVal.shape [1, c, h, w] = .ok () := by
    rw [hDiffSh, hInvStdSh]; exact hBinChk
  obtain ⟨normVal, hEvNormCore, hNormSh, _⟩ :=
    evalCoreBinaryVal_of_check (bop := .mul) (Or.inr (Or.inr rfl)) hChkMul
  have hEvNorm : evalOnnxCoreBinaryTensor "InstanceNormalization" .mul diffVal invStdVal = .ok normVal := by
    unfold evalOnnxCoreBinaryTensor; rw [hDiffSh, hInvStdSh, hBcastRed]; simp only [hEvNormCore, pure, Except.pure]
  have hNormNd : evalNode onnxCoreQuantSem env6 {
      name := s!"{baseName}_norm", op := .elemBinary .mul, inputs := #[nv + 1, nv + 5],
      outputs := #[(nv + 6, { shape := #[1, c, h, w], dtype := .fp16 })]
    } = some (Env.set env6 (nv + 6) (liftFp16Tensor normVal)) :=
    evalSingleOutputNode_sem onnxCoreQuantSem env6 _ [liftFp16Tensor diffVal, liftFp16Tensor invStdVal]
      (nv + 6) _ normVal rfl (by simp [lookupAll, hEnv6Diff, hEnv6Inv])
      (by simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
            unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor, coreFp16EvalCompute, hEvNormCore])
      (by simpa using hNormSh)
  let env7 := Env.set env6 (nv + 6) (liftFp16Tensor normVal)
  refine ⟨muVal, diffVal, sqVal, varVal, varEpsVal, invStdVal, normVal, env7,
    hEvMean, hEvSub, hEvSq, hEvVar, hEvEps, hEvRsqrt, hEvNorm, hNormSh,
    evalCoreBinaryVal_neNorm_of_pe rfl hEvNormCore, rfl, rfl,
    ?_, ?_, Env.set_eq _ _ _, fun v hv => ?_, fun v hv => ?_⟩
  · dsimp only [evalNodes]
    rw [hMeanNd]; dsimp only
    rw [hSubNd]; dsimp only
    rw [hSqNd]; dsimp only
    rw [hVarNd]; dsimp only
    rw [hEpsNd]; dsimp only
    rw [hRsqrtOnnx]; dsimp only
    rw [hNormNd]
  · dsimp only [evalNodes]
    rw [(evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hMeanNd]; dsimp only
    rw [(evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hSubNd]; dsimp only
    rw [(evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hSqNd]; dsimp only
    rw [(evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hVarNd]; dsimp only
    rw [(evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hEpsNd]; dsimp only
    rw [hRsqrtCore]; dsimp only
    rw [(evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hNormNd]
  · have hvN : (v : Nat) < nv := hv; dsimp only [env7, env6, env5, env4, env3, env2, env1]
    rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)),
      Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)),
      Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)),
      Env.set_ne _ _ _ v (Nat.ne_of_lt hvN)]
  · have hvN : nv + 7 ≤ (v : Nat) := hv; dsimp only [env7, env6, env5, env4, env3, env2, env1]
    rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)),
      Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)),
      Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)),
      Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))]

theorem lowerInstanceNorm_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "InstanceNormalization")
    (hStep : lowerInstanceNorm opset st nd = .ok (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerInstanceNorm at hStep
  obtain ⟨hOps, h1⟩ := except_ite_prop_throw_any hStep
  obtain ⟨hIO, h2⟩ := except_ite_throw_any h1
  obtain ⟨epsBits32, hAttr, h3⟩ := except_bind_ok h2
  obtain ⟨hEps32Pos, h4⟩ := except_ite_throw_any h3
  obtain ⟨hEps16Fin, h5⟩ := except_ite_throw_any h4
  obtain ⟨⟨xVid, xShape⟩, hXAct, h6⟩ := except_bind_ok h5
  dsimp only at h6
  cases hScaleLu : lookupStaticFp16TensorVal? st nd.inputs[1]! with | none => simp [hScaleLu] at h6 | some scaleTv =>
  simp only [hScaleLu] at h6
  cases hBiasLu : lookupStaticFp16TensorVal? st nd.inputs[2]! with | none => simp [hBiasLu] at h6 | some biasTv =>
  simp only [hBiasLu] at h6
  have hOut1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
    (isNameBoundInState_false_parts (hOutProps nd.outputs[0]! (by rw [array_toList_singleton hOut1]; simp)).2).1
  have hXLu := lookupActivation_ok hXAct
  obtain ⟨hXLt, xOnnx, hXOnnx, hXCore, hXSh, hXDims⟩ := hRel.mpValid nd.inputs[0]! xVid xShape false hXLu
  simp only [Bool.false_eq_true, ↓reduceIte] at hXCore
  have hScaleOnnx := hRel.lookupStaticFp16TensorVal_eq hScaleLu
  have hBiasOnnx := hRel.lookupStaticFp16TensorVal_eq hBiasLu
  let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
  let epsBits := canonicalZeroF16 (f32BitsToF16 epsBits32)
  let scaleIsOne := tensorValAllEq scaleTv 0x3c00
  let biasIsZero := tensorValAllEq biasTv 0x0000
  let scaleStep (pSh : Array Nat) (nvN vN : Nat) : Nat × Nat × List (IRNode CoreOp) :=
    if scaleIsOne then (nvN, vN, [])
    else
      (nvN + 2, nvN + 1,
        [{ name := s!"{baseName}_scale_c", op := .const (.fp16 (tensorValToFp16Bytes scaleTv)),
           inputs := #[], outputs := #[(nvN, { shape := pSh, dtype := .fp16 })] },
         { name := if biasIsZero then baseName else s!"{baseName}_scale", op := .elemBinary .mul,
           inputs := #[vN, nvN], outputs := #[(nvN + 1, { shape := xShape.toArray, dtype := .fp16 })] }])
  let biasStep (pSh : Array Nat) (nvS vS : Nat) : Nat × Nat × List (IRNode CoreOp) :=
    if biasIsZero then (nvS, vS, [])
    else
      (nvS + 2, nvS + 1,
        [{ name := s!"{baseName}_bias_c", op := .const (.fp16 (tensorValToFp16Bytes biasTv)),
           inputs := #[], outputs := #[(nvS, { shape := pSh, dtype := .fp16 })] },
         { name := baseName, op := .elemBinary .add,
           inputs := #[vS, nvS], outputs := #[(nvS + 1, { shape := xShape.toArray, dtype := .fp16 })] }])
  have hShapeCase : ∃ (is3D : Bool) (c h w : Nat),
      scaleTv.shape = [c] ∧ biasTv.shape = [c] ∧
      checkUnshiftedGeneralLut "InstanceNormalization" (.rsqrt 0.0) = .ok () ∧
      ((is3D = false ∧ xShape = [1, c, h, w] ∧ 0 < c ∧ c ≤ 65535 ∧ 0 < h ∧ h ≤ 65535 ∧ 0 < w ∧ w ≤ 65535 ∧
        let (nvCore, vNorm4, core7Nds) := emitGroupNormCore7 baseName xVid [1, c, h, w] [1, c, 1, 1] #[2, 3] epsBits st.nextVid
        let (nvS, vS, sNds) := scaleStep #[1, c, 1, 1] nvCore vNorm4
        let (nvO, vO, bNds) := biasStep #[1, c, 1, 1] nvS vS
        st' = { st with nextVid := nvO, mp := (nd.outputs[0]!, vO, xShape, false) :: st.mp } ∧
        nds = core7Nds ++ sNds ++ bNds) ∨
       (is3D = true ∧ h = 1 ∧ xShape = [1, c, w] ∧ 0 < c ∧ c ≤ 65535 ∧ 0 < w ∧ w ≤ 65535 ∧
        let (nvCore, vNorm4, core7Nds) := emitGroupNormCore7 baseName st.nextVid [1, c, 1, w] [1, c, 1, 1] #[2, 3] epsBits (st.nextVid + 1)
        let (nvS, vS, sNds) := scaleStep #[1, c, 1] (nvCore + 1) nvCore
        let (nvO, vO, bNds) := biasStep #[1, c, 1] nvS vS
        st' = { st with nextVid := nvO, mp := (nd.outputs[0]!, vO, xShape, false) :: st.mp } ∧
        nds = ([{ name := s!"{baseName}_x4d", op := .reshape #[1, c, 1, w], inputs := #[xVid],
                  outputs := #[(st.nextVid, { shape := #[1, c, 1, w], dtype := .fp16 })] }] ++ core7Nds ++
               [{ name := s!"{baseName}_unlift", op := .reshape #[1, c, w], inputs := #[vNorm4],
                  outputs := #[(nvCore, { shape := #[1, c, w], dtype := .fp16 })] }]) ++ sNds ++ bNds)) := by
    split at h6
    · rename_i c h w
      obtain ⟨hB, h6a⟩ := except_ite_throw_any h6
      obtain ⟨hScF, h6b⟩ := except_ite_throw_any h6a
      obtain ⟨hBiF, h6c⟩ := except_ite_throw_any h6b
      obtain ⟨⟨⟩, hRsq, h6d⟩ := except_bind_ok h6c; cases h6d
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hB
      exact ⟨false, c, h, w, by simpa [bne_eq_false_iff_eq] using hScF, by simpa [bne_eq_false_iff_eq] using hBiF, hRsq,
        Or.inl ⟨rfl, rfl, by omega, by omega, by omega, by omega, by omega, by omega, rfl, rfl⟩⟩
    · rename_i c w
      obtain ⟨hB, h6a⟩ := except_ite_throw_any h6
      obtain ⟨hScF, h6b⟩ := except_ite_throw_any h6a
      obtain ⟨hBiF, h6c⟩ := except_ite_throw_any h6b
      obtain ⟨⟨⟩, hRsq, h6d⟩ := except_bind_ok h6c; cases h6d
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hB
      exact ⟨true, c, 1, w, by simpa [bne_eq_false_iff_eq] using hScF, by simpa [bne_eq_false_iff_eq] using hBiF, hRsq,
        Or.inr ⟨rfl, rfl, rfl, by omega, by omega, by omega, by omega, rfl, rfl⟩⟩
    · cases h6
  obtain ⟨is3D, c, h, w, hScaleSh, hBiasSh, hRsqrtLut, hShCases⟩ := hShapeCase
  have hLiftX : liftOnnxToCoreTensorVal xOnnx = xOnnx := by
    rcases hShCases with ⟨_, hSh, _⟩ | ⟨_, _, hSh, _⟩ <;>
      exact liftOnnxToCoreTensorVal_eq_self xOnnx (by rw [hXSh, hSh]; rfl)
  rw [hLiftX] at hXCore
  have hBounds : (0 < c ∧ c ≤ 65535) ∧ (0 < h ∧ h ≤ 65535) ∧ (0 < w ∧ w ≤ 65535) := by
    rcases hShCases with ⟨_, _, hc1, hc2, hh1, hh2, hw1, hw2, _⟩ | ⟨_, rfl, _, hc1, hc2, hw1, hw2, _⟩
    · exact ⟨⟨hc1, hc2⟩, ⟨hh1, hh2⟩, ⟨hw1, hw2⟩⟩
    · exact ⟨⟨hc1, hc2⟩, ⟨by decide, by decide⟩, ⟨hw1, hw2⟩⟩
  let paramSh : List Nat := if is3D then [1, c, 1] else [1, c, 1, 1]
  have hParamPos : paramSh.all (· > 0) = true := by
    rcases hShCases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [paramSh, hBounds.1.1]
  have hScaleProd : shapeProd paramSh = shapeProd scaleTv.shape := by
    rcases hShCases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [paramSh, hScaleSh, shapeProd, Nat.one_mul, Nat.mul_one]
  have hBiasProd : shapeProd paramSh = shapeProd biasTv.shape := by
    rcases hShCases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [paramSh, hBiasSh, shapeProd, Nat.one_mul, Nat.mul_one]
  let scaleReshaped : TensorVal UInt16 := {
    shape := paramSh, data := fun idx => scaleTv.data ⟨idx.val, hScaleProd ▸ idx.isLt⟩
  }
  let biasReshaped : TensorVal UInt16 := {
    shape := paramSh, data := fun idx => biasTv.data ⟨idx.val, hBiasProd ▸ idx.isLt⟩
  }
  have hEvScaleR : evalReshape paramSh.toArray scaleTv = some scaleReshaped :=
    evalReshape_exact hParamPos hScaleProd
  have hEvBiasR : evalReshape paramSh.toArray biasTv = some biasReshaped :=
    evalReshape_exact hParamPos hBiasProd
  have hBcastAff : onnxBroadcastShape? xShape paramSh = some xShape := by
    rcases hShCases with ⟨rfl, hSh, hc1, _, hh1, _, hw1, _⟩ | ⟨rfl, _, hSh, hc1, _, hw1, _⟩
    · rw [hSh]; unfold onnxBroadcastShape?
      simp [paramSh, onnxBroadcastShapeAux, show c ≠ 0 by omega, show h ≠ 0 by omega, show w ≠ 0 by omega]
      by_cases h2 : h = 1 <;> by_cases h3 : w = 1 <;> simp [h2, h3]
    · rw [hSh]; unfold onnxBroadcastShape?
      simp [paramSh, onnxBroadcastShapeAux, show c ≠ 0 by omega, show w ≠ 0 by omega]
      by_cases h2 : w = 1 <;> simp [h2]
  have hChkAff : checkCoreBinaryBroadcast "InstanceNormalization" xShape paramSh xShape = .ok () := by
    rcases hShCases with ⟨rfl, hSh, hc1, _, hh1, _, hw1, _⟩ | ⟨rfl, _, hSh, hc1, _, hw1, _⟩
    · rw [hSh]; unfold checkCoreBinaryBroadcast
      have hO : logicalToDims? [1, c, h, w] = some { c := c, h := h, w := w } := by unfold logicalToDims?; simp [hc1, hh1, hw1]
      have hL : alignToLogical? [1, c, h, w] [1, c, h, w] = some { c := c, h := h, w := w } := by unfold alignToLogical?; simp; omega
      have hR : alignToLogical? [1, c, 1, 1] [1, c, h, w] = some { c := c, h := 1, w := 1 } := by unfold alignToLogical?; simp; omega
      have hBc : bcastCompatible { c := c, h := h, w := w } { c := c, h := 1, w := 1 } { c := c, h := h, w := w } = true := by
        unfold bcastCompatible; simp; omega
      simp [paramSh, hO, hL, hR, hBc, pure, Except.pure]
    · rw [hSh]; unfold checkCoreBinaryBroadcast
      have hO : logicalToDims? [1, c, w] = some { c := c, h := 1, w := w } := by unfold logicalToDims?; simp [hc1, hw1]
      have hL : alignToLogical? [1, c, w] [1, c, w] = some { c := c, h := 1, w := w } := by unfold alignToLogical?; simp; omega
      have hR : alignToLogical? [1, c, 1] [1, c, w] = some { c := c, h := 1, w := 1 } := by unfold alignToLogical?; simp; omega
      have hBc : bcastCompatible { c := c, h := 1, w := w } { c := c, h := 1, w := 1 } { c := c, h := 1, w := w } = true := by
        unfold bcastCompatible; simp; omega
      simp [paramSh, hO, hL, hR, hBc, pure, Except.pure]
  have hAffTail : ∀ (nvN vN : Nat) (normNds : List (IRNode CoreOp))
      (envN : Env CoreQuantScalar) (normVal : TensorVal UInt16),
      st.nextVid ≤ nvN → vN < nvN → normVal.shape = xShape →
      (∀ idx, neNorm (normVal.data idx) = normVal.data idx) →
      evalNodes onnxCoreQuantSem envCore normNds = some envN →
      evalNodes coreFp16QuantSem envCore normNds = some envN →
      envN vN = some (liftFp16Tensor normVal) →
      (∀ v, v < st.nextVid → envN v = envCore v) →
      (∀ v, nvN ≤ v → envN v = envCore v) →
      let (nvS, vS, sNds) := scaleStep paramSh.toArray nvN vN
      let (nvO, vO, bNds) := biasStep paramSh.toArray nvS vS
      ∃ (scaledVal yVal : TensorVal UInt16) (envOut : Env CoreQuantScalar),
        evalOnnxCoreBinaryTensor "InstanceNormalization" .mul normVal scaleReshaped = .ok scaledVal ∧
        evalOnnxCoreBinaryTensor "InstanceNormalization" .add scaledVal biasReshaped = .ok yVal ∧
        evalNodes onnxCoreQuantSem envCore (normNds ++ sNds ++ bNds) = some envOut ∧
        evalNodes coreFp16QuantSem envCore (normNds ++ sNds ++ bNds) = some envOut ∧
        LowerStateRel { st with nextVid := nvO, mp := (nd.outputs[0]!, vO, xShape, false) :: st.mp }
          { evalSt with env := (nd.outputs[0]!, yVal) :: evalSt.env } envOut ∧
        (AllNonNaNExt st evalSt →
          AllNonNaNExt { st with nextVid := nvO, mp := (nd.outputs[0]!, vO, xShape, false) :: st.mp }
            { evalSt with env := (nd.outputs[0]!, yVal) :: evalSt.env }) := by
    intro nvN vN normNds envN normVal hLeN hVN hNormSh hNormNe hEvNO hEvNC hEnvN hPresN hHiN
    -- Stage A: Scale step (elided when scaleIsOne = true, else 2 CoreIR nodes)
    have hChkMul1 : checkCoreBinaryBroadcast "InstanceNormalization" normVal.shape scaleReshaped.shape xShape = .ok () := by
      rw [hNormSh]; exact hChkAff
    obtain ⟨scaledVal, hEvMulCore, hScaledSh, _⟩ :=
      evalCoreBinaryVal_of_check (bop := .mul) (Or.inr (Or.inr rfl)) hChkMul1
    have hEvMul : evalOnnxCoreBinaryTensor "InstanceNormalization" .mul normVal scaleReshaped = .ok scaledVal := by
      unfold evalOnnxCoreBinaryTensor; rw [hNormSh]; simp only [scaleReshaped, hBcastAff, hEvMulCore, pure, Except.pure]
    have hScaledNe : ∀ idx, neNorm (scaledVal.data idx) = scaledVal.data idx :=
      evalCoreBinaryVal_neNorm_of_pe rfl hEvMulCore
    have hStageA :
        let (nvS, vS, sNds) := scaleStep paramSh.toArray nvN vN
        ∃ envS : Env CoreQuantScalar,
          nvN ≤ nvS ∧ vS < nvS ∧
          evalNodes onnxCoreQuantSem envN sNds = some envS ∧
          evalNodes coreFp16QuantSem envN sNds = some envS ∧
          envS vS = some (liftFp16Tensor scaledVal) ∧
          (∀ v, v < st.nextVid → envS v = envCore v) ∧
          (∀ v, nvS ≤ v → envS v = envCore v) := by
      dsimp only [scaleStep]
      by_cases hSc1 : scaleIsOne = true
      · simp only [hSc1, ↓reduceIte]
        have hScEq : scaledVal = normVal := by
          have hEvM' : evalCoreBinaryVal .mul normVal scaleReshaped { shape := normVal.shape.toArray, dtype := .fp16 } = some [scaledVal] := by
            simpa [hNormSh] using hEvMulCore
          exact evalCoreBinaryVal_eq_self_of_const (peBin := .mul) (z := scaleReshaped) rfl
            (fun idx => tensorValAllEq_spec hSc1 ⟨idx.val, hScaleProd ▸ idx.isLt⟩)
            (fun idx => peF16Binary_mul_one_of_neNorm _ (hNormNe idx)) hEvM'
        refine ⟨envN, Nat.le_refl _, hVN, rfl, rfl, hScEq ▸ hEnvN, hPresN, hHiN⟩
      · simp only [hSc1, Bool.false_eq_true, ↓reduceIte]
        have hScNd := evalNode_const_tensorValToFp16Bytes (nodeName := s!"{baseName}_scale_c")
          (outVid := nvN) (envCur := envN) hParamPos hScaleProd
        let envS1 := Env.set envN nvN (liftFp16Tensor scaleReshaped)
        have hEnvS1N : envS1 vN = some (liftFp16Tensor normVal) := by
          dsimp only [envS1]; rw [Env.set_ne _ _ _ _ (Nat.ne_of_lt hVN)]; exact hEnvN
        have hEnvS1Sc : envS1 nvN = some (liftFp16Tensor scaleReshaped) := Env.set_eq _ _ _
        have hMulNd : evalNode onnxCoreQuantSem envS1 {
            name := if biasIsZero then baseName else s!"{baseName}_scale",
            op := .elemBinary .mul, inputs := #[vN, nvN],
            outputs := #[(nvN + 1, { shape := xShape.toArray, dtype := .fp16 })]
          } = some (Env.set envS1 (nvN + 1) (liftFp16Tensor scaledVal)) :=
          evalSingleOutputNode_sem onnxCoreQuantSem envS1 _ [liftFp16Tensor normVal, liftFp16Tensor scaleReshaped]
            (nvN + 1) _ scaledVal rfl (by simp [lookupAll, hEnvS1N, hEnvS1Sc])
            (by simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
                  unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor, coreFp16EvalCompute, hEvMulCore])
            (by simpa using hScaledSh)
        let envS := Env.set envS1 (nvN + 1) (liftFp16Tensor scaledVal)
        refine ⟨envS, by omega, by omega, ?_, ?_, Env.set_eq _ _ _, ?_, ?_⟩
        · dsimp only [envS1, scaleReshaped] at hMulNd
          dsimp only [evalNodes]; rw [hScNd]; dsimp only; rw [hMulNd]
        · dsimp only [envS1, scaleReshaped] at hMulNd
          dsimp only [evalNodes]
          rw [(evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hScNd]; dsimp only
          rw [(evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hMulNd]
        · intro v hv
          have hvN : (v : Nat) < nvN := Nat.lt_of_lt_of_le hv hLeN
          dsimp only [envS, envS1]
          rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_lt hvN)]
          exact hPresN v hv
        · intro v hv
          have hvN : nvN + 2 ≤ (v : Nat) := hv
          dsimp only [envS, envS1]
          rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))]
          exact hHiN v (by omega)
    -- Stage B: Bias step (elided when biasIsZero = true, else 2 CoreIR nodes)
    have hChkAdd1 : checkCoreBinaryBroadcast "InstanceNormalization" scaledVal.shape biasReshaped.shape xShape = .ok () := by
      rw [hScaledSh]; exact hChkAff
    obtain ⟨yVal, hEvAddCore, hYSh, hYNN⟩ :=
      evalCoreBinaryVal_of_check (bop := .add) (Or.inl rfl) hChkAdd1
    have hEvAdd : evalOnnxCoreBinaryTensor "InstanceNormalization" .add scaledVal biasReshaped = .ok yVal := by
      unfold evalOnnxCoreBinaryTensor; rw [hScaledSh]; simp only [biasReshaped, hBcastAff, hEvAddCore, pure, Except.pure]
    have hLiftY : liftOnnxToCoreTensorVal yVal = yVal := by
      rcases hShCases with ⟨_, hSh, _⟩ | ⟨_, _, hSh, _⟩ <;>
        exact liftOnnxToCoreTensorVal_eq_self yVal (by rw [hYSh, hSh]; rfl)
    rcases hScaleRes : scaleStep paramSh.toArray nvN vN with ⟨nvS, vS, sNds⟩
    rw [hScaleRes] at hStageA
    obtain ⟨envS, hLeS, hVS, hEvSO, hEvSC, hEnvS, hPresS, hHiS⟩ := hStageA
    have hStageB :
        let (nvO, vO, bNds) := biasStep paramSh.toArray nvS vS
        ∃ envOut : Env CoreQuantScalar,
          nvS ≤ nvO ∧ vO < nvO ∧
          evalNodes onnxCoreQuantSem envS bNds = some envOut ∧
          evalNodes coreFp16QuantSem envS bNds = some envOut ∧
          envOut vO = some (liftFp16Tensor yVal) ∧
          (∀ v, v < st.nextVid → envOut v = envCore v) ∧
          (∀ v, nvO ≤ v → envOut v = envCore v) := by
      dsimp only [biasStep]
      by_cases hBi0 : biasIsZero = true
      · simp only [hBi0, ↓reduceIte]
        have hYEq : yVal = scaledVal := by
          have hEvA' : evalCoreBinaryVal .add scaledVal biasReshaped { shape := scaledVal.shape.toArray, dtype := .fp16 } = some [yVal] := by
            simpa [hScaledSh] using hEvAddCore
          exact evalCoreBinaryVal_eq_self_of_const (peBin := .add) (z := biasReshaped) rfl
            (fun idx => tensorValAllEq_spec hBi0 ⟨idx.val, hBiasProd ▸ idx.isLt⟩)
            (fun idx => peF16Binary_add_zero_of_neNorm _ (hScaledNe idx)) hEvA'
        refine ⟨envS, Nat.le_refl _, hVS, rfl, rfl, hYEq ▸ hEnvS, hPresS, hHiS⟩
      · simp only [hBi0, Bool.false_eq_true, ↓reduceIte]
        have hBiNd := evalNode_const_tensorValToFp16Bytes (nodeName := s!"{baseName}_bias_c")
          (outVid := nvS) (envCur := envS) hParamPos hBiasProd
        let envB1 := Env.set envS nvS (liftFp16Tensor biasReshaped)
        have hEnvB1S : envB1 vS = some (liftFp16Tensor scaledVal) := by
          dsimp only [envB1]; rw [Env.set_ne _ _ _ _ (Nat.ne_of_lt hVS)]; exact hEnvS
        have hEnvB1Bi : envB1 nvS = some (liftFp16Tensor biasReshaped) := Env.set_eq _ _ _
        have hAddNd : evalNode onnxCoreQuantSem envB1 {
            name := baseName, op := .elemBinary .add, inputs := #[vS, nvS],
            outputs := #[(nvS + 1, { shape := xShape.toArray, dtype := .fp16 })]
          } = some (Env.set envB1 (nvS + 1) (liftFp16Tensor yVal)) :=
          evalSingleOutputNode_sem onnxCoreQuantSem envB1 _ [liftFp16Tensor scaledVal, liftFp16Tensor biasReshaped]
            (nvS + 1) _ yVal rfl (by simp [lookupAll, hEnvB1S, hEnvB1Bi])
            (by simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
                  unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor, coreFp16EvalCompute, hEvAddCore])
            (by simpa using hYSh)
        let envOut := Env.set envB1 (nvS + 1) (liftFp16Tensor yVal)
        refine ⟨envOut, by omega, by omega, ?_, ?_, Env.set_eq _ _ _, ?_, ?_⟩
        · dsimp only [envB1, biasReshaped] at hAddNd
          dsimp only [evalNodes]; rw [hBiNd]; dsimp only; rw [hAddNd]
        · dsimp only [envB1, biasReshaped] at hAddNd
          dsimp only [evalNodes]
          rw [(evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hBiNd]; dsimp only
          rw [(evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hAddNd]
        · intro v hv
          have hvS : (v : Nat) < nvS := Nat.lt_of_lt_of_le hv (Nat.le_trans hLeN hLeS)
          dsimp only [envOut, envB1]
          rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_lt hvS)]
          exact hPresS v hv
        · intro v hv
          have hvS : nvS + 2 ≤ (v : Nat) := hv
          dsimp only [envOut, envB1]
          rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))]
          exact hHiS v (by omega)
    rcases hBiasRes : biasStep paramSh.toArray nvS vS with ⟨nvO, vO, bNds⟩
    rw [hBiasRes] at hStageB
    obtain ⟨envOut, hLeO, hVO, hEvBO, hEvBC, hEnvO, hPresO, hHiO⟩ := hStageB
    dsimp only
    rw [hBiasRes]
    dsimp only
    refine ⟨scaledVal, yVal, envOut, hEvMul, hEvAdd, ?_, ?_, ?_, fun hNN => allNonNaNExt_add_mp_act hRel hFreshEnv hNN hYNN⟩
    · rw [evalNodes_append, evalNodes_append, hEvNO]; simp only [Option.bind_some, hEvSO, hEvBO]
    · rw [evalNodes_append, evalNodes_append, hEvNC]; simp only [Option.bind_some, hEvSC, hEvBC]
    · exact lowerStateRel_add_mp_act hRel hFreshEnv (Nat.le_trans hLeN (Nat.le_trans hLeS hLeO)) hVO
        hYSh (hXDims rfl) (by rw [hLiftY]; exact hEnvO) hPresO
        (fun v hv => by rw [hHiO v hv]; exact hRel.freshCore v (Nat.le_trans (Nat.le_trans hLeN (Nat.le_trans hLeS hLeO)) hv))
  rcases hShCases with ⟨rfl, hSh4, hc1, hc2, hh1, hh2, hw1, hw2, hStEq, hNdsEq⟩ | ⟨rfl, rfl, hSh3, hc1, hc2, hw1, hw2, hStEq, hNdsEq⟩
  · -- 4D case
    obtain ⟨muV, diffV, sqV, varV, varEpsV, invStdV, normV, envN,
      hMean, hSub, hSq, hVar, hEps, hRsq, hNorm, hNormSh, hNormNe, _, _, hEvNO, hEvNC, hEnvN, hPresN, hHiN⟩ :=
      emitInstanceNormCore7_sim (baseName := baseName) (inVid := xVid) (nv := st.nextVid)
        (epsBits := canonicalZeroF16 (f32BitsToF16 epsBits32))
        hBounds.1 hBounds.2.1 hBounds.2.2 hRsqrtLut hXLt hXCore (hXSh.trans hSh4)
    obtain ⟨scV, yV, envOut, hMul, hAdd, hAllO, hAllC, hRel', hNN'⟩ :=
      hAffTail (st.nextVid + 7) (st.nextVid + 6) _ envN normV
        (by omega) (by omega) (hNormSh.trans hSh4.symm) hNormNe hEvNO hEvNC hEnvN hPresN hHiN
    have hEvScaleR4 : evalReshape #[1, c, 1, 1] scaleTv = some scaleReshaped := by
      simpa [paramSh] using hEvScaleR
    have hEvBiasR4 : evalReshape #[1, c, 1, 1] biasTv = some biasReshaped := by
      simpa [paramSh] using hEvBiasR
    have hEval : evalOnnxNodeExtended opset evalSt nd =
        .ok { evalSt with env := (nd.outputs[0]!, yV) :: evalSt.env } := by
      unfold evalOnnxNodeExtended evalOnnxNodeExtendedDense evalOnnxInstanceNorm
      have hB4 : (c == 0 || h == 0 || w == 0 || c > 65535 || h > 65535 || w > 65535) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
      simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
        hFreshEval, hOp, hOps, hIO, hAttr, hEps32Pos, hEps16Fin, hXOnnx, hScaleOnnx, hBiasOnnx,
        hXSh, hSh4, hB4, hScaleSh, hBiasSh, bne_self_eq_false,
        hMean, hSub, hSq, hVar, hEps, hRsq, hNorm, hEvScaleR4, hEvBiasR4, hMul, hAdd]
    dsimp only [emitGroupNormCore7, epsBits, paramSh] at hStEq hNdsEq hAllO hAllC hRel' hNN'
    rw [hStEq, hNdsEq]
    refine ⟨_, envOut, hEval, ?_, hRel', fun hNN => ⟨?_, hNN' hNN⟩⟩
    · simpa [baseName, scaleStep, biasStep, scaleIsOne, biasIsZero] using hAllO
    · simpa [baseName, scaleStep, biasStep, scaleIsOne, biasIsZero] using hAllC
  · -- 3D case
    have hPos4 : ([1, c, 1, w] : List Nat).all (· > 0) = true := by simp [hc1, hw1]
    have hProd4 : shapeProd [1, c, 1, w] = shapeProd xOnnx.shape := by
      rw [hXSh, hSh3]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
    let x4 : TensorVal UInt16 := { shape := [1, c, 1, w], data := fun idx => xOnnx.data ⟨idx.val, hProd4 ▸ idx.isLt⟩ }
    have hEvLift : evalReshape #[1, c, 1, w] xOnnx = some x4 := evalReshape_exact hPos4 hProd4
    have hLiftNd : evalNode onnxCoreQuantSem envCore {
        name := s!"{baseName}_x4d", op := .reshape #[1, c, 1, w], inputs := #[xVid],
        outputs := #[(st.nextVid, { shape := #[1, c, 1, w], dtype := .fp16 })]
      } = some (Env.set envCore st.nextVid (liftFp16Tensor x4)) :=
      evalSingleOutputNode_sem onnxCoreQuantSem envCore _ [liftFp16Tensor xOnnx]
        st.nextVid _ x4 rfl (by simp [lookupAll, hXCore])
        (by simp [onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor #[1, c, 1, w] xOnnx x4 hEvLift])
        rfl
    let envL := Env.set envCore st.nextVid (liftFp16Tensor x4)
    obtain ⟨muV, diffV, sqV, varV, varEpsV, invStdV, norm4V, envC7,
      hMean, hSub, hSq, hVar, hEps, hRsq, hNorm4, hNorm4Sh, hNorm4Ne, _, _, hEvC7O, hEvC7C, hEnvC7, hPresC7, hHiC7⟩ :=
      emitInstanceNormCore7_sim (baseName := baseName) (inVid := st.nextVid) (nv := st.nextVid + 1)
        (epsBits := canonicalZeroF16 (f32BitsToF16 epsBits32)) (envCur := envL) (x4 := x4)
        hBounds.1 hBounds.2.1 hBounds.2.2 hRsqrtLut (Nat.lt_succ_self _) (Env.set_eq envCore st.nextVid _) rfl
    have hPos3 : ([1, c, w] : List Nat).all (· > 0) = true := by simp [hc1, hw1]
    have hProd3 : shapeProd [1, c, w] = shapeProd norm4V.shape := by
      rw [hNorm4Sh]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
    let norm3V : TensorVal UInt16 := { shape := [1, c, w], data := fun idx => norm4V.data ⟨idx.val, hProd3 ▸ idx.isLt⟩ }
    have hNorm3Ne : ∀ idx, neNorm (norm3V.data idx) = norm3V.data idx :=
      fun idx => hNorm4Ne ⟨idx.val, hProd3 ▸ idx.isLt⟩
    have hEvUnlift : evalReshape #[1, c, w] norm4V = some norm3V := evalReshape_exact hPos3 hProd3
    have hUnliftNd : evalNode onnxCoreQuantSem envC7 {
        name := s!"{baseName}_unlift", op := .reshape #[1, c, w], inputs := #[st.nextVid + 1 + 6],
        outputs := #[(st.nextVid + 1 + 7, { shape := #[1, c, w], dtype := .fp16 })]
      } = some (Env.set envC7 (st.nextVid + 1 + 7) (liftFp16Tensor norm3V)) :=
      evalSingleOutputNode_sem onnxCoreQuantSem envC7 _ [liftFp16Tensor norm4V]
        (st.nextVid + 1 + 7) _ norm3V rfl (by simp [lookupAll, hEnvC7])
        (by simp [onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor #[1, c, w] norm4V norm3V hEvUnlift])
        rfl
    let envN := Env.set envC7 (st.nextVid + 1 + 7) (liftFp16Tensor norm3V)
    let norm3Nds :=
      [{ name := s!"{baseName}_x4d", op := .reshape #[1, c, 1, w], inputs := #[xVid],
          outputs := #[(st.nextVid, { shape := #[1, c, 1, w], dtype := .fp16 })] }] ++
       (emitGroupNormCore7 baseName st.nextVid [1, c, 1, w] [1, c, 1, 1] #[2, 3]
         (canonicalZeroF16 (f32BitsToF16 epsBits32)) (st.nextVid + 1)).2.2 ++
       [{ name := s!"{baseName}_unlift", op := .reshape #[1, c, w], inputs := #[st.nextVid + 1 + 6],
          outputs := #[(st.nextVid + 1 + 7, { shape := #[1, c, w], dtype := .fp16 })] }]
    have hEvNO : evalNodes onnxCoreQuantSem envCore norm3Nds = some envN := by
      dsimp only [norm3Nds]; rw [evalNodes_append, evalNodes_append]
      dsimp only [evalNodes]; rw [hLiftNd]; simp only [Option.bind_some]
      dsimp only [envL] at hEvC7O; rw [hEvC7O]; simp only [Option.bind_some]; rw [hUnliftNd]
    have hEvNC : evalNodes coreFp16QuantSem envCore norm3Nds = some envN := by
      dsimp only [norm3Nds]; rw [evalNodes_append, evalNodes_append]
      dsimp only [evalNodes]
      rw [(evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hLiftNd]; simp only [Option.bind_some]
      dsimp only [envL] at hEvC7C; rw [hEvC7C]; simp only [Option.bind_some]
      rw [(evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hUnliftNd]
    obtain ⟨scV, yV, envOut, hMul, hAdd, hAllO, hAllC, hRel', hNN'⟩ :=
      hAffTail (st.nextVid + 1 + 7 + 1) (st.nextVid + 1 + 7) norm3Nds envN norm3V
        (by omega) (by omega) hSh3.symm hNorm3Ne hEvNO hEvNC (Env.set_eq _ _ _)
        (fun v hv => by
          have hvN : (v : Nat) < st.nextVid := hv; dsimp only [envN]
          rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), hPresC7 v (by omega)]
          exact Env.set_ne _ _ _ v (Nat.ne_of_lt hvN))
        (fun v hv => by
          have hvN : st.nextVid + 1 + 7 + 1 ≤ (v : Nat) := hv; dsimp only [envN]
          rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), hHiC7 v (by omega)]
          exact Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)))
    have hEvScaleR3 : evalReshape #[1, c, 1] scaleTv = some scaleReshaped := by
      simpa [paramSh] using hEvScaleR
    have hEvBiasR3 : evalReshape #[1, c, 1] biasTv = some biasReshaped := by
      simpa [paramSh] using hEvBiasR
    have hEval : evalOnnxNodeExtended opset evalSt nd =
        .ok { evalSt with env := (nd.outputs[0]!, yV) :: evalSt.env } := by
      unfold evalOnnxNodeExtended evalOnnxNodeExtendedDense evalOnnxInstanceNorm
      have hB3 : (c == 0 || w == 0 || c > 65535 || w > 65535) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
      simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
        hFreshEval, hOp, hOps, hIO, hAttr, hEps32Pos, hEps16Fin, hXOnnx, hScaleOnnx, hBiasOnnx,
        hXSh, hSh3, hB3, hEvLift, hScaleSh, hBiasSh, bne_self_eq_false,
        hMean, hSub, hSq, hVar, hEps, hRsq, hNorm4, hEvUnlift, hEvScaleR3, hEvBiasR3, hMul, hAdd]
    dsimp only [emitGroupNormCore7, epsBits, paramSh] at hStEq hNdsEq hAllO hAllC hRel' hNN'
    rw [hStEq, hNdsEq]
    refine ⟨_, envOut, hEval, ?_, hRel', fun hNN => ⟨?_, hNN' hNN⟩⟩
    · simpa [baseName, scaleStep, biasStep, scaleIsOne, biasIsZero, norm3Nds, emitGroupNormCore7] using hAllO
    · simpa [baseName, scaleStep, biasStep, scaleIsOne, biasIsZero, norm3Nds, emitGroupNormCore7] using hAllC

end Vane.Proofs.E2E
