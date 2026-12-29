module

import Vane.Proofs.E2E.SimDenseAct
import Vane.Proofs.E2E.SimDenseResize
import Vane.Proofs.E2E.SimDilatedConv1D.Basic
public import Vane.Spec.OnnxGraphSem
import Vane.Proofs.E2E.SimTensorOpsHelpers.Const
import Vane.Proofs.E2E.SimViewHelpers.SliceConcat

public section

/-!
# Dilated 1D Conv Core Equivalence (`Vane.Proofs.E2E.SimDilatedConv1D.Core`)
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec

-- 2. Core-Conv Pixel Equivalence (`evalCoreConvVal_dilated_eq_spec`)
-- ============================================================================

theorem evalCoreConvVal_dilated_eq_spec
    {cin cout cinW k q d pLSub pRSub qOut groups : Nat}
    (hc : 0 < cin) (hcout : 0 < cout) (hq : 0 < q) (hd : 0 < d)
    (hkPos : 0 < k) (hkLe : k ≤ 16)
    (hCinLe : cin ≤ 65535) (_hCoutLe : cout ≤ 65535) (hWinLe : q * d ≤ 65535) (hWoutLe : qOut * d ≤ 65535)
    (hGrp : groups = 1 ∨ (groups = cin ∧ cout = cin ∧ 1 < cin))
    (hCinW : cinW = cin / groups)
    (hPLLt : pLSub < k) (hPRLt : pRSub < k)
    (hPadGe : q + pLSub + pRSub ≥ k)
    (hQOut : qOut = q + pLSub + pRSub - k + 1)
    (hK1Grp : ¬(k = 1 ∧ groups ≠ 1))
    (hK2Edge : ¬(k = 2 ∧ pLSub = 0 ∧ (qOut - 1) + 2 > q))
    {x xDeint : TensorVal UInt16} {wSpec : OnnxInitSpec} {bSpec? : Option OnnxInitSpec}
    (hXSh : x.shape = [1, cin, q * d])
    (hXDeintSh : xDeint.shape = [1, cin, d, q])
    (hXDeintAt : ∀ (ci r ji : Nat), ci < cin → r < d → ji < q →
      ∀ (h1 : flatIndex [1, cin, d, q] [0, ci, r, ji] < shapeProd xDeint.shape)
        (h2 : flatIndex [1, cin, q * d] [0, ci, ji * d + r] < shapeProd x.shape),
        xDeint.data ⟨flatIndex [1, cin, d, q] [0, ci, r, ji], h1⟩ =
          x.data ⟨flatIndex [1, cin, q * d] [0, ci, ji * d + r], h2⟩)
    (hWSpecSh : wSpec.shape = [cout, cinW, k])
    (hBSpecSh : ∀ bs, bSpec? = some bs → bs.shape = [cout]) :
    let wOnnx : TensorVal UInt16 := {
      shape := wSpec.shape
      data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000
    }
    let bOnnx? : Option (TensorVal UInt16) := bSpec?.map fun bs => {
      shape := bs.shape
      data := fun idx => (f16BytesToWords bs.fp16Bytes).getD idx.val 0x0000
    }
    let isDw : Bool := groups == cin && cout == cin && cin > 1
    let ySpec : TensorVal UInt16 := {
      shape := [1, cout, qOut * d]
      data := fun idx =>
        let oc := idx.val / (qOut * d)
        let ox := idx.val % (qOut * d)
        let acc0 := Machine.biasToQ15 (match bOnnx? with
          | none => 0x0000
          | some b => if hB : oc < shapeProd b.shape then b.data ⟨oc, hB⟩ else 0x0000)
        let acc := (List.range cinW).foldl (fun accCi ci =>
          let inCh := if isDw then oc else ci
          (List.range k).foldl (fun accKx kx =>
            let ixSigned : Int := (ox * 1 + kx * d : Nat) - ((pLSub * d : Nat) : Int)
            let xv : UInt16 :=
              if 0 ≤ ixSigned ∧ ixSigned < ((q * d : Nat) : Int) then
                let flat := inCh * (q * d) + ixSigned.toNat
                if hFlat : flat < shapeProd x.shape then x.data ⟨flat, hFlat⟩ else 0x0000
              else 0x0000
            let wFlat := (oc * cinW + ci) * k + kx
            let wv : UInt16 := if hW : wFlat < shapeProd wOnnx.shape then wOnnx.data ⟨wFlat, hW⟩ else 0x0000
            Machine.macAdd accKx (Machine.macProd xv wv)
          ) accCi
        ) acc0
        Machine.q15ToFp16 acc
    }
    ∃ y4Tr : TensorVal UInt16,
      y4Tr.shape = [1, cout, qOut, d] ∧
      (∀ idx, isF16NaN (y4Tr.data idx) = false) ∧
      evalReshape #[1, cout, qOut * d] y4Tr = some ySpec ∧
      (if k ≤ 8 then
        let w4 : TensorVal UInt16 := {
          shape := [cout, cinW, 1, k]
          data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000
        }
        ∃ yc : TensorVal UInt16,
          evalCoreConvVal 1 k 1 1 #[0, pLSub, 0, pRSub] groups .none xDeint w4 bOnnx?
            { shape := #[1, cout, d, qOut], dtype := .fp16 } = some [yc] ∧
          yc.shape = [1, cout, d, qOut] ∧
          evalTranspose #[0, 1, 3, 2] yc = some y4Tr
      else
        let w4 : TensorVal UInt16 := {
          shape := [cout, cinW, k, 1]
          data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000
        }
        ∃ xT : TensorVal UInt16,
          evalTranspose #[0, 1, 3, 2] xDeint = some xT ∧
          xT.shape = [1, cin, q, d] ∧
          evalCoreConvVal k 1 1 1 #[pLSub, 0, pRSub, 0] groups .none xT w4 bOnnx?
            { shape := #[1, cout, qOut, d], dtype := .fp16 } = some [y4Tr]) := by
  intro wOnnx bOnnx? isDw ySpec
  have hQOutPos : 0 < qOut := by omega
  have hQLe : q ≤ 65535 := by have := Nat.le_mul_of_pos_right q hd; omega
  have hDLe : d ≤ 65535 := by have := Nat.le_mul_of_pos_left d hQOutPos; omega
  have hQOutLe : qOut ≤ 65535 := by have := Nat.le_mul_of_pos_right qOut hd; omega
  have hIsDwEq : isDw = (!(1 == 1 && k == 1 && 1 == 1 && 1 == 1) && groups == cin && cout == cin && cin > 1) := by
    dsimp only [isDw]
    cases hK1 : (k == 1)
    · simp
    · have hk1 : k = 1 := beq_iff_eq.mp hK1
      have hg1 : groups = 1 := by
        by_cases hG : groups = 1
        · exact hG
        · exact False.elim (hK1Grp ⟨hk1, hG⟩)
      subst hg1
      by_cases hC1 : cin = 1
      · subst hC1; simp
      · have hNe : (1 == cin) = false := beq_false_of_ne (Ne.symm hC1)
        simp [hNe]
  have hCinWEq : cinW = if isDw then 1 else cin := by
    dsimp only [isDw]
    rcases hGrp with rfl | ⟨rfl, rfl, hCinGt1⟩
    · by_cases hC1 : cin = 1
      · subst hC1; simp [hCinW]
      · have hNe : (1 == cin) = false := beq_false_of_ne (Ne.symm hC1)
        simp [hNe, hCinW]
    · simp [hCinGt1, hCinW, Nat.div_self hc]
  have hBiasMatch : ∀ oc, oc < cout →
      (match bOnnx?.map (fun b => Array.ofFn (n := cout) fun i =>
          if hi : i.val < shapeProd b.shape then b.data ⟨i.val, hi⟩ else 0x0000) with
        | none => 0x0000
        | some arr => arr.getD oc 0x0000) =
      (match bOnnx? with
        | none => 0x0000
        | some b => if hB : oc < shapeProd b.shape then b.data ⟨oc, hB⟩ else 0x0000) := by
    intro oc hOc
    dsimp only [bOnnx?]
    cases hBS : bSpec? with
    | none => rfl
    | some bs => simp [hOc]
  have hProdY : shapeProd [1, cout, qOut * d] = shapeProd [1, cout, qOut, d] := by
    simp only [shapeProd, Nat.one_mul, Nat.mul_one]
  have hPosY3 : ([1, cout, qOut * d] : List Nat).all (· > 0) = true := by
    simp [hcout, Nat.mul_pos hQOutPos hd]
  have hInChLtFn : ∀ (oc ci : Nat), oc < cout → ci < cinW → (if isDw = true then oc else ci) < cin := by
    intro oc ci hOc hCiLt
    by_cases hDw : isDw = true
    · simp only [hDw, ↓reduceIte]
      dsimp only [isDw] at hDw
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hDw
      rcases hDw with ⟨⟨_, hEqC⟩, _⟩; omega
    · simp only [Bool.eq_false_iff.mpr hDw, Bool.false_eq_true, ↓reduceIte]
      have : cinW ≤ cin := by rw [hCinW]; exact Nat.div_le_self cin groups
      omega
  by_cases hK8 : k ≤ 8
  · simp only [hK8, ↓reduceIte]
    let w4 : TensorVal UInt16 := {
      shape := [cout, cinW, 1, k]
      data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000
    }
    let inD : TensorDims := { c := cin, h := d, w := q }
    let outD : TensorDims := { c := cout, h := d, w := qOut }
    have hInD : logicalToDims? xDeint.shape = some inD := by
      rw [hXDeintSh]; unfold logicalToDims?; simp [hc, hd, hq, inD]
    have hOutD : logicalToDims? [1, cout, d, qOut] = some outD := by
      unfold logicalToDims?; simp [hcout, hd, hQOutPos, outD]
    have hGeom : checkCoreConvGeom? inD outD 1 k 1 1 #[0, pLSub, 0, pRSub] groups = some (0, pLSub, isDw) := by
      unfold checkCoreConvGeom?
      dsimp only [inD, outD]
      have hIs1 : (1 == 1 && k == 1 && 1 == 1 && 1 == 1) = (k == 1) := by simp
      have hGrpOk : (if (1 == 1 && k == 1 && 1 == 1 && 1 == 1) = true then
          groups == 1 && 0 == 0 && pLSub == 0 && 0 == 0 && pRSub == 0
        else groups == 1 || (groups == cin && cout == cin)) = true := by
        rw [hIs1]
        by_cases hk1 : k = 1
        · subst hk1
          have hg1 : groups = 1 := by
            by_cases hG : groups = 1
            · exact hG
            · exact False.elim (hK1Grp ⟨rfl, hG⟩)
          subst hg1; simp [show pLSub = 0 by omega, show pRSub = 0 by omega]
        · simp only [beq_false_of_ne hk1, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
          rcases hGrp with rfl | ⟨rfl, rfl, _⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨rfl, rfl⟩
      have hK2Bool : (!(k == 2 && pLSub == 0 && decide ((qOut - 1) * 1 + 2 > q))) = true := by
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
        by_cases h1 : k = 2
        · by_cases h2 : pLSub = 0
          · right; intro hGt; exact hK2Edge ⟨h1, h2, by omega⟩
          · left; right; exact h2
        · left; left; exact h1
      have hD1No2 : (!(1 == 2 && 0 == 0 && decide ((d - 1) * 1 + 2 > d))) = true := by simp
      rw [hGrpOk, hK2Bool, hD1No2, ← hIsDwEq]
      simp only [show (1 ≤ 1) from Nat.le_refl 1, show (1 ≤ 16) from by decide,
        show (1 ≤ k) from hkPos, hK8, hPLLt, hPRLt, hPadGe, show d + 0 + 0 ≥ 1 from by omega,
        show (d + 0 + 0 - 1) / 1 + 1 = d from by omega, show (q + pLSub + pRSub - k) / 1 + 1 = qOut from by omega,
        decide_true, Bool.true_and, Bool.and_true, Bool.true_or, beq_self_eq_true]
      rfl
    have hWB : coreConvWBShapeOk w4 bOnnx? inD.c outD.c 1 k isDw = true := by
      unfold coreConvWBShapeOk; dsimp only [inD, outD, w4, bOnnx?]; rw [← hCinWEq]
      cases hBS : bSpec? with
      | none => simp
      | some bs => simp [hBSpecSh bs hBS]
    obtain ⟨yc, hEvC, hYCSh, hYCNN⟩ :=
      evalCoreConvVal_exists_none (by rw [hXDeintSh]; rfl) hInD hOutD hGeom hWB
    obtain ⟨y4Tr, hEvTr, hY4TrSh, hY4TrAt⟩ := evalTranspose_0132_4d_ext hcout hd hQOutPos yc hYCSh
    have hY4TrNN : ∀ idx, isF16NaN (y4Tr.data idx) = false := by
      intro idx
      have hProd4 : shapeProd y4Tr.shape = cout * (qOut * d) := by rw [hY4TrSh]; simp [shapeProd]
      have hi : idx.val < cout * (qOut * d) := hProd4 ▸ idx.isLt
      have hQDPos : 0 < qOut * d := Nat.mul_pos hQOutPos hd
      let ci := idx.val / (qOut * d); let rem := idx.val % (qOut * d)
      let ji := rem / d; let ri := rem % d
      have hCi : ci < cout := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
      have hRem : rem < qOut * d := Nat.mod_lt _ hQDPos
      have hJi : ji < qOut := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hRem)
      have hRi : ri < d := Nat.mod_lt _ hd
      have hFlat : flatIndex [1, cout, qOut, d] [0, ci, ji, ri] = idx.val := by
        simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add]
        have h1 : ji * d + ri = rem := by rw [Nat.mul_comm]; exact Nat.div_add_mod rem d
        have h2 : ci * (qOut * d) + rem = idx.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx.val (qOut * d)
        have h3 : (ci * qOut + ji) * d + ri = ci * (qOut * d) + (ji * d + ri) := by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
        omega
      have h1 : flatIndex [1, cout, qOut, d] [0, ci, ji, ri] < shapeProd y4Tr.shape := hFlat.symm ▸ idx.isLt
      have h2 : flatIndex [1, cout, d, qOut] [0, ci, ri, ji] < shapeProd yc.shape := by
        rw [hYCSh]; exact flatIndex_4d_lt hCi hRi hJi
      rw [show idx = ⟨flatIndex [1, cout, qOut, d] [0, ci, ji, ri], h1⟩ from Fin.ext hFlat.symm,
        hY4TrAt ci ji ri hCi hJi hRi h1 h2]
      exact hYCNN _
    have hY4EqSpec : evalReshape #[1, cout, qOut * d] y4Tr = some ySpec := by
      have hProd' : shapeProd [1, cout, qOut * d] = shapeProd y4Tr.shape := by rw [hY4TrSh]; exact hProdY
      rw [evalReshape_exact hPosY3 hProd']
      congr 1
      apply tensorVal_ext_u16 (by rfl)
      intro idx h1 h2
      have hProd3 : shapeProd [1, cout, qOut * d] = cout * (qOut * d) := by simp [shapeProd]
      have hQDPos : 0 < qOut * d := Nat.mul_pos hQOutPos hd
      have hi : idx < cout * (qOut * d) := hProd3 ▸ h1
      obtain ⟨oc, hOcEq⟩ : ∃ oc, oc = idx / (qOut * d) := ⟨_, rfl⟩
      obtain ⟨ox, hOxEq⟩ : ∃ ox, ox = idx % (qOut * d) := ⟨_, rfl⟩
      obtain ⟨ji, hJiEq⟩ : ∃ ji, ji = ox / d := ⟨_, rfl⟩
      obtain ⟨ri, hRiEq⟩ : ∃ ri, ri = ox % d := ⟨_, rfl⟩
      have hOc : oc < cout := by rw [hOcEq]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
      have hOx : ox < qOut * d := by rw [hOxEq]; exact Nat.mod_lt _ hQDPos
      have hJi : ji < qOut := by rw [hJiEq]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hOx)
      have hRi : ri < d := by rw [hRiEq]; exact Nat.mod_lt _ hd
      have hOxDecomp : ji * d + ri = ox := by rw [hJiEq, hRiEq, Nat.mul_comm]; exact Nat.div_add_mod ox d
      have hFlat4 : flatIndex [1, cout, qOut, d] [0, oc, ji, ri] = idx := by
        simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add]
        have h2' : oc * (qOut * d) + ox = idx := by rw [hOcEq, hOxEq, Nat.mul_comm]; exact Nat.div_add_mod idx (qOut * d)
        have h3 : (oc * qOut + ji) * d + ri = oc * (qOut * d) + (ji * d + ri) := by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
        omega
      have hLt4 : flatIndex [1, cout, qOut, d] [0, oc, ji, ri] < shapeProd y4Tr.shape := hFlat4.symm ▸ (hProd' ▸ h1)
      have hLtC : flatIndex [1, cout, d, qOut] [0, oc, ri, ji] < shapeProd yc.shape := by
        rw [hYCSh]; exact flatIndex_4d_lt hOc hRi hJi
      have hFin4 : (⟨idx, hProd' ▸ h1⟩ : Fin (shapeProd y4Tr.shape)) =
          ⟨flatIndex [1, cout, qOut, d] [0, oc, ji, ri], hLt4⟩ := Fin.ext hFlat4.symm
      dsimp only
      rw [hFin4, hY4TrAt oc ji ri hOc hJi hRi hLt4 hLtC]
      have hYCEq : yc = tensorToTensorValLogical [1, cout, d, qOut] outD hOutD (fun ch r col =>
          ConvActDesc.none.eval (Machine.evalNeConvPixel inD.h inD.w (if isDw then 1 else inD.c) 1 k 1 1 0 pLSub isDw
            (fun ch y x => if hc : ch < inD.c ∧ y < inD.h ∧ x < inD.w then tensorValToTensorLogical inD xDeint hInD ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
            (fun oc ci tp => let idx := (oc * (if isDw then 1 else inD.c) + ci) * (1 * k) + tp; if hi : idx < shapeProd w4.shape then w4.data ⟨idx, hi⟩ else 0x0000)
            (fun oc => match bOnnx?.map (fun b => Array.ofFn (n := outD.c) fun i => if hi : i.val < shapeProd b.shape then b.data ⟨i.val, hi⟩ else 0x0000) with | none => 0x0000 | some b => b.getD oc 0x0000)
            ch.val r.val col.val)) := by
        have hEvCUnf := hEvC
        unfold evalCoreConvVal at hEvCUnf
        have hPairC : convShapePairOk xDeint.shape [1, cout, d, qOut] 1 k 1 1 #[0, pLSub, 0, pRSub] groups = true := by
          rw [hXDeintSh]; rfl
        simp only [show (DType.fp16 != DType.fp16) = false from rfl, List.toList_toArray, hPairC,
          Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hEvCUnf
        split at hEvCUnf
        · rename_i inD' outD' actDesc hI hO hA
          have hEq1 : inD' = inD := Option.some.inj (hI.symm.trans hInD)
          have hEq2 : outD' = outD := Option.some.inj (hO.symm.trans hOutD)
          have hEq3 : actDesc = .none := Option.some.inj (hA.symm.trans (show extractConvAct? .none = some .none from rfl))
          subst hEq1; subst hEq2; subst hEq3
          rw [hGeom] at hEvCUnf; dsimp only at hEvCUnf; rw [hWB] at hEvCUnf
          simp only [↓reduceIte, effectiveConvBias?, ConvActDesc.inputShift?, Option.some.injEq, List.cons.injEq, and_true] at hEvCUnf
          exact hEvCUnf.symm
        · rename_i hContra
          exact False.elim (hContra _ _ _ hInD hOutD rfl)
      subst hYCEq
      dsimp only [tensorToTensorValLogical, ConvActDesc.eval, ySpec]
      have hFlatCVal : flatIndex [1, cout, d, qOut] [0, oc, ri, ji] = oc * (d * qOut) + (ri * qOut + ji) := by
        simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add]; omega
      have hRemLt : ri * qOut + ji < d * qOut := by
        have h1' : (ri + 1) * qOut ≤ d * qOut := Nat.mul_le_mul_right qOut (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1'; omega
      have hIdxDiv1 : flatIndex [1, cout, d, qOut] [0, oc, ri, ji] / (d * qOut) = oc := by
        rw [hFlatCVal, Nat.mul_comm oc (d * qOut),
          Nat.mul_add_div (Nat.mul_pos hd hQOutPos), Nat.div_eq_of_lt hRemLt, Nat.add_zero]
      have hIdxRem1 : flatIndex [1, cout, d, qOut] [0, oc, ri, ji] % (d * qOut) = ri * qOut + ji := by
        rw [hFlatCVal, Nat.mul_comm oc (d * qOut), Nat.mul_add_mod, Nat.mod_eq_of_lt hRemLt]
      have hIdxDiv2 : (ri * qOut + ji) / qOut = ri := by
        rw [Nat.mul_comm ri qOut, Nat.mul_add_div hQOutPos, Nat.div_eq_of_lt hJi, Nat.add_zero]
      have hIdxRem2 : (ri * qOut + ji) % qOut = ji := by
        rw [Nat.mul_comm ri qOut, Nat.mul_add_mod, Nat.mod_eq_of_lt hJi]
      dsimp only [inD, outD]
      simp only [hIdxDiv1, hIdxRem1, hIdxDiv2, hIdxRem2, ← hOcEq, ← hOxEq]
      unfold Machine.evalNeConvPixel
      simp only [array_foldl_toList_eq, convPhaseTapSlots_1_k]
      congr 1
      rw [← hCinWEq, show Machine.biasToQ15 _ = Machine.biasToQ15 _ from congrArg Machine.biasToQ15 (hBiasMatch oc hOc)]
      apply foldl_congr_mem
      intro ci hCiMem accCi
      have hCiLt : ci < cinW := List.mem_range.mp hCiMem
      rw [List.foldl_map]; dsimp only
      apply foldl_congr_mem
      intro kx hKxMem accKx
      have hKxLt : kx < k := List.mem_range.mp hKxMem
      simp only [Nat.div_eq_of_lt hKxLt, Nat.mod_eq_of_lt hKxLt, Nat.mul_one, Nat.add_zero,
        Int.ofNat_zero, Int.sub_zero, Bool.false_eq_true, ↓reduceIte]
      have hInChLt := hInChLtFn oc ci hOc hCiLt
      have hWValEq : (if hi : (oc * cinW + ci) * (1 * k) + kx < shapeProd w4.shape then
            w4.data ⟨(oc * cinW + ci) * (1 * k) + kx, hi⟩ else 0x0000) =
          (if hW : (oc * cinW + ci) * k + kx < shapeProd wOnnx.shape then
            wOnnx.data ⟨(oc * cinW + ci) * k + kx, hW⟩ else 0x0000) := by
        have hWProdEq : shapeProd w4.shape = shapeProd wOnnx.shape := by
          dsimp only [w4, wOnnx]; rw [hWSpecSh]; simp [shapeProd]
        simp only [Nat.one_mul, hWProdEq]
        by_cases hIn : (oc * cinW + ci) * k + kx < shapeProd wOnnx.shape <;> simp [hIn, w4, wOnnx]
      rw [hWValEq]; congr 2
      have hRI : (0 : Int) ≤ (ri : Int) ∧ (ri : Int) < (d : Int) := ⟨Int.natCast_nonneg ri, Int.ofNat_lt.mpr hRi⟩
      have hIff := dilated_signed_bounds_iff (q := q) (d := d) (r := ri) (j := ji) (kx := kx) (pLSub := pLSub) hd hRi
      dsimp only at hIff
      have hCondIff : (0 ≤ ((ri : Nat) : Int) ∧ ((ri : Nat) : Int) < (d : Int) ∧
          0 ≤ ((ji + kx : Nat) : Int) - (pLSub : Int) ∧ ((ji + kx : Nat) : Int) - (pLSub : Int) < (q : Int)) ↔
          (0 ≤ ((ox + kx * d : Nat) : Int) - ((pLSub * d : Nat) : Int) ∧
           ((ox + kx * d : Nat) : Int) - ((pLSub * d : Nat) : Int) < ((q * d : Nat) : Int)) := by
        have hMul1 : ox + kx * d = (ji * d + ri) * 1 + kx * d := by omega
        rw [hMul1, ← hIff]
        exact ⟨fun ⟨_, _, h3, h4⟩ => ⟨h3, h4⟩, fun ⟨h3, h4⟩ => ⟨hRI.1, hRI.2, h3, h4⟩⟩
      by_cases hSub : 0 ≤ ((ji + kx : Nat) : Int) - (pLSub : Int) ∧ ((ji + kx : Nat) : Int) - (pLSub : Int) < (q : Int)
      · have hL : 0 ≤ ((ri : Nat) : Int) ∧ ((ri : Nat) : Int) < (d : Int) ∧
            0 ≤ ((ji + kx : Nat) : Int) - (pLSub : Int) ∧ ((ji + kx : Nat) : Int) - (pLSub : Int) < (q : Int) :=
          ⟨hRI.1, hRI.2, hSub.1, hSub.2⟩
        have hR := hCondIff.mp hL
        have hIxSubLt : (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat < q := by omega
        have hInBounds : (if isDw = true then oc else ci) < cin ∧ ri < d ∧
            (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat < q := ⟨hInChLt, hRi, hIxSubLt⟩
        have hToNat : (((ox + kx * d : Nat) : Int) - ((pLSub * d : Nat) : Int)).toNat =
            (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat * d + ri := by
          have hMul1 : ox + kx * d = (ji * d + ri) * 1 + kx * d := by omega
          rw [hMul1]; exact dilated_signed_toNat hSub.1
        simp only [hL, hR, and_self, ↓reduceIte, Int.toNat_natCast, hInBounds, ↓reduceDIte, hToNat]
        dsimp only [tensorValToTensorLogical, flatIdx4D]
        have hDeintIdxEq : (if isDw = true then oc else ci) * (d * q) + ri * q +
            (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat =
            flatIndex [1, cin, d, q] [0, if isDw = true then oc else ci, ri,
              (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat] := by
          simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.add_assoc]
        have hXIdxEq : (if isDw = true then oc else ci) * (q * d) +
            ((((ji + kx : Nat) : Int) - (pLSub : Int)).toNat * d + ri) =
            flatIndex [1, cin, q * d] [0, if isDw = true then oc else ci,
              (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat * d + ri] := by
          simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
        have hXLt : flatIndex [1, cin, q * d] [0, if isDw = true then oc else ci,
            (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat * d + ri] < shapeProd x.shape := by
          rw [hXSh]; simp only [flatIndex, shapeProd, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.zero_add]
          have h1' : ((((ji + kx : Nat) : Int) - (pLSub : Int)).toNat + 1) * d ≤ q * d :=
            Nat.mul_le_mul_right d (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1'
          have h2' : ((if isDw = true then oc else ci) + 1) * (q * d) ≤ cin * (q * d) :=
            Nat.mul_le_mul_right (q * d) (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h2'; omega
        have hDeintLt : flatIndex [1, cin, d, q] [0, if isDw = true then oc else ci, ri,
            (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat] < shapeProd xDeint.shape := by
          rw [hXDeintSh]; exact flatIndex_4d_lt hInChLt hRi hIxSubLt
        simp only [hDeintIdxEq, hXIdxEq, hXLt, ↓reduceDIte]
        exact hXDeintAt _ ri _ hInChLt hRi hIxSubLt hDeintLt hXLt
      · have hNotL : ¬(0 ≤ ((ri : Nat) : Int) ∧ ((ri : Nat) : Int) < (d : Int) ∧
            0 ≤ ((ji + kx : Nat) : Int) - (pLSub : Int) ∧ ((ji + kx : Nat) : Int) - (pLSub : Int) < (q : Int)) :=
          fun h => hSub ⟨h.2.2.1, h.2.2.2⟩
        have hNotR : ¬(0 ≤ ((ox + kx * d : Nat) : Int) - ((pLSub * d : Nat) : Int) ∧
            ((ox + kx * d : Nat) : Int) - ((pLSub * d : Nat) : Int) < ((q * d : Nat) : Int)) :=
          fun h => hNotL (hCondIff.mpr h)
        simp only [hNotL, hNotR, ↓reduceIte]
    exact ⟨y4Tr, hY4TrSh, hY4TrNN, hY4EqSpec, yc, hEvC, hYCSh, hEvTr⟩
  · -- Case 9 ≤ k ≤ 16: transpose xDeint [1, cin, d, q] → xT [1, cin, q, d], run K×1 conv!
    simp only [hK8, ↓reduceIte]
    let w4 : TensorVal UInt16 := {
      shape := [cout, cinW, k, 1]
      data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000
    }
    obtain ⟨xT, hEvXT, hXTSh, hXTAt⟩ := evalTranspose_0132_4d_ext hc hd hq xDeint hXDeintSh
    let inD : TensorDims := { c := cin, h := q, w := d }
    let outD : TensorDims := { c := cout, h := qOut, w := d }
    have hInD : logicalToDims? xT.shape = some inD := by
      rw [hXTSh]; unfold logicalToDims?; simp [hc, hq, hd, inD]
    have hOutD : logicalToDims? [1, cout, qOut, d] = some outD := by
      unfold logicalToDims?; simp [hcout, hQOutPos, hd, outD]
    have hGeom : checkCoreConvGeom? inD outD k 1 1 1 #[pLSub, 0, pRSub, 0] groups = some (pLSub, 0, isDw) := by
      unfold checkCoreConvGeom?
      dsimp only [inD, outD]
      have hk1F : (k == 1) = false := beq_false_of_ne (by omega)
      have hk2F : (k == 2) = false := beq_false_of_ne (by omega)
      have hIs1F : (k == 1 && 1 == 1 && 1 == 1 && 1 == 1) = false := by simp [hk1F]
      have hGrpOk : (groups == 1 || (groups == cin && cout == cin)) = true := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        rcases hGrp with rfl | ⟨rfl, rfl, _⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨rfl, rfl⟩
      have hD1No2 : (!(1 == 2 && 0 == 0 && decide ((d - 1) * 1 + 2 > d))) = true := by simp
      rw [hIs1F, hGrpOk, hk2F, hD1No2]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, Bool.false_and,
        show (1 ≤ k) from hkPos, hkLe, show (1 ≤ 1) from Nat.le_refl 1, show (1 ≤ 8) from by decide,
        hPLLt, hPRLt, hPadGe, show (0 < 1) from by decide, show d + 0 + 0 ≥ 1 from by omega,
        show (d + 0 + 0 - 1) / 1 + 1 = d from by omega, show (q + pLSub + pRSub - k) / 1 + 1 = qOut from by omega,
        decide_true, Bool.and_true, beq_self_eq_true]
      rfl
    have hWB : coreConvWBShapeOk w4 bOnnx? inD.c outD.c k 1 isDw = true := by
      unfold coreConvWBShapeOk; dsimp only [inD, outD, w4, bOnnx?]; rw [← hCinWEq]
      cases hBS : bSpec? with
      | none => simp
      | some bs => simp [hBSpecSh bs hBS]
    obtain ⟨y4Tr, hEvC, hY4TrSh, hY4TrNN⟩ :=
      evalCoreConvVal_exists_none (by rw [hXTSh]; rfl) hInD hOutD hGeom hWB
    have hY4EqSpec : evalReshape #[1, cout, qOut * d] y4Tr = some ySpec := by
      have hProd' : shapeProd [1, cout, qOut * d] = shapeProd y4Tr.shape := by rw [hY4TrSh]; exact hProdY
      rw [evalReshape_exact hPosY3 hProd']
      congr 1
      apply tensorVal_ext_u16 (by rfl)
      intro idx h1 h2
      have hProd3 : shapeProd [1, cout, qOut * d] = cout * (qOut * d) := by simp [shapeProd]
      have hQDPos : 0 < qOut * d := Nat.mul_pos hQOutPos hd
      have hi : idx < cout * (qOut * d) := hProd3 ▸ h1
      obtain ⟨oc, hOcEq⟩ : ∃ oc, oc = idx / (qOut * d) := ⟨_, rfl⟩
      obtain ⟨ox, hOxEq⟩ : ∃ ox, ox = idx % (qOut * d) := ⟨_, rfl⟩
      obtain ⟨ji, hJiEq⟩ : ∃ ji, ji = ox / d := ⟨_, rfl⟩
      obtain ⟨ri, hRiEq⟩ : ∃ ri, ri = ox % d := ⟨_, rfl⟩
      have hOc : oc < cout := by rw [hOcEq]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
      have hOx : ox < qOut * d := by rw [hOxEq]; exact Nat.mod_lt _ hQDPos
      have hJi : ji < qOut := by rw [hJiEq]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hOx)
      have hRi : ri < d := by rw [hRiEq]; exact Nat.mod_lt _ hd
      have hOxDecomp : ji * d + ri = ox := by rw [hJiEq, hRiEq, Nat.mul_comm]; exact Nat.div_add_mod ox d
      have hY4Eq : y4Tr = tensorToTensorValLogical [1, cout, qOut, d] outD hOutD (fun ch r col =>
          ConvActDesc.none.eval (Machine.evalNeConvPixel inD.h inD.w (if isDw then 1 else inD.c) k 1 1 1 pLSub 0 isDw
            (fun ch y x => if hc : ch < inD.c ∧ y < inD.h ∧ x < inD.w then tensorValToTensorLogical inD xT hInD ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
            (fun oc ci tp => let idx := (oc * (if isDw then 1 else inD.c) + ci) * (k * 1) + tp; if hi : idx < shapeProd w4.shape then w4.data ⟨idx, hi⟩ else 0x0000)
            (fun oc => match bOnnx?.map (fun b => Array.ofFn (n := outD.c) fun i => if hi : i.val < shapeProd b.shape then b.data ⟨i.val, hi⟩ else 0x0000) with | none => 0x0000 | some b => b.getD oc 0x0000)
            ch.val r.val col.val)) := by
        have hEvCUnf := hEvC
        unfold evalCoreConvVal at hEvCUnf
        have hPairC : convShapePairOk xT.shape [1, cout, qOut, d] k 1 1 1 #[pLSub, 0, pRSub, 0] groups = true := by
          rw [hXTSh]; rfl
        simp only [show (DType.fp16 != DType.fp16) = false from rfl, List.toList_toArray, hPairC,
          Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hEvCUnf
        split at hEvCUnf
        · rename_i inD' outD' actDesc hI hO hA
          have hEq1 : inD' = inD := Option.some.inj (hI.symm.trans hInD)
          have hEq2 : outD' = outD := Option.some.inj (hO.symm.trans hOutD)
          have hEq3 : actDesc = .none := Option.some.inj (hA.symm.trans (show extractConvAct? .none = some .none from rfl))
          subst hEq1; subst hEq2; subst hEq3
          rw [hGeom] at hEvCUnf; dsimp only at hEvCUnf; rw [hWB] at hEvCUnf
          simp only [↓reduceIte, effectiveConvBias?, ConvActDesc.inputShift?, Option.some.injEq, List.cons.injEq, and_true] at hEvCUnf
          exact hEvCUnf.symm
        · rename_i hContra
          exact False.elim (hContra _ _ _ hInD hOutD rfl)
      subst hY4Eq
      dsimp only [tensorToTensorValLogical, ConvActDesc.eval, ySpec, inD, outD]
      simp only [← hOcEq, ← hOxEq, ← hJiEq, ← hRiEq]
      unfold Machine.evalNeConvPixel
      simp only [array_foldl_toList_eq, convPhaseTapSlots_k_1]
      congr 1
      rw [← hCinWEq, show Machine.biasToQ15 _ = Machine.biasToQ15 _ from congrArg Machine.biasToQ15 (hBiasMatch oc hOc)]
      apply foldl_congr_mem
      intro ci hCiMem accCi
      have hCiLt : ci < cinW := List.mem_range.mp hCiMem
      rw [List.foldl_map]; dsimp only
      apply foldl_congr_mem
      intro kx hKxMem accKx
      simp only [Nat.div_one, Nat.mod_one, Nat.mul_one, Nat.add_zero, Int.ofNat_zero, Int.sub_zero,
        Bool.false_eq_true, ↓reduceIte]
      have hInChLt := hInChLtFn oc ci hOc hCiLt
      have hWValEq : (if hi : (oc * cinW + ci) * k + kx < shapeProd w4.shape then
            w4.data ⟨(oc * cinW + ci) * k + kx, hi⟩ else 0x0000) =
          (if hW : (oc * cinW + ci) * k + kx < shapeProd wOnnx.shape then
            wOnnx.data ⟨(oc * cinW + ci) * k + kx, hW⟩ else 0x0000) := by
        have hWProdEq : shapeProd w4.shape = shapeProd wOnnx.shape := by
          dsimp only [w4, wOnnx]; rw [hWSpecSh]; simp [shapeProd]
        simp only [hWProdEq]
        by_cases hIn : (oc * cinW + ci) * k + kx < shapeProd wOnnx.shape <;> simp [hIn, w4, wOnnx]
      rw [hWValEq]; congr 2
      have hRI : (0 : Int) ≤ (ri : Int) ∧ (ri : Int) < (d : Int) := ⟨Int.natCast_nonneg ri, Int.ofNat_lt.mpr hRi⟩
      have hIff := dilated_signed_bounds_iff (q := q) (d := d) (r := ri) (j := ji) (kx := kx) (pLSub := pLSub) hd hRi
      dsimp only at hIff
      have hCondIff : (0 ≤ ((ji + kx : Nat) : Int) - (pLSub : Int) ∧ ((ji + kx : Nat) : Int) - (pLSub : Int) < (q : Int) ∧
          0 ≤ ((ri : Nat) : Int) ∧ ((ri : Nat) : Int) < (d : Int)) ↔
          (0 ≤ ((ox + kx * d : Nat) : Int) - ((pLSub * d : Nat) : Int) ∧
           ((ox + kx * d : Nat) : Int) - ((pLSub * d : Nat) : Int) < ((q * d : Nat) : Int)) := by
        have hMul1 : ox + kx * d = (ji * d + ri) * 1 + kx * d := by omega
        rw [hMul1, ← hIff]
        exact ⟨fun ⟨h1, h2, _, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hRI.1, hRI.2⟩⟩
      by_cases hSub : 0 ≤ ((ji + kx : Nat) : Int) - (pLSub : Int) ∧ ((ji + kx : Nat) : Int) - (pLSub : Int) < (q : Int)
      · have hL : 0 ≤ ((ji + kx : Nat) : Int) - (pLSub : Int) ∧ ((ji + kx : Nat) : Int) - (pLSub : Int) < (q : Int) ∧
            0 ≤ ((ri : Nat) : Int) ∧ ((ri : Nat) : Int) < (d : Int) :=
          ⟨hSub.1, hSub.2, hRI.1, hRI.2⟩
        have hR := hCondIff.mp hL
        have hIxSubLt : (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat < q := by omega
        have hInBounds : (if isDw = true then oc else ci) < cin ∧
            (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat < q ∧ ri < d := ⟨hInChLt, hIxSubLt, hRi⟩
        have hToNat : (((ox + kx * d : Nat) : Int) - ((pLSub * d : Nat) : Int)).toNat =
            (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat * d + ri := by
          have hMul1 : ox + kx * d = (ji * d + ri) * 1 + kx * d := by omega
          rw [hMul1]; exact dilated_signed_toNat hSub.1
        simp only [hL, hR, and_self, ↓reduceIte, Int.toNat_natCast, hInBounds, ↓reduceDIte, hToNat]
        dsimp only [tensorValToTensorLogical, flatIdx4D]
        have hXTIdxEq : (if isDw = true then oc else ci) * (q * d) +
            (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat * d + ri =
            flatIndex [1, cin, q, d] [0, if isDw = true then oc else ci,
              (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat, ri] := by
          simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.add_assoc]
        have hXIdxEq : (if isDw = true then oc else ci) * (q * d) +
            ((((ji + kx : Nat) : Int) - (pLSub : Int)).toNat * d + ri) =
            flatIndex [1, cin, q * d] [0, if isDw = true then oc else ci,
              (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat * d + ri] := by
          simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
        have hXTLt : flatIndex [1, cin, q, d] [0, if isDw = true then oc else ci,
            (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat, ri] < shapeProd xT.shape := by
          rw [hXTSh]; exact flatIndex_4d_lt hInChLt hIxSubLt hRi
        have hDeintLt : flatIndex [1, cin, d, q] [0, if isDw = true then oc else ci, ri,
            (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat] < shapeProd xDeint.shape := by
          rw [hXDeintSh]; exact flatIndex_4d_lt hInChLt hRi hIxSubLt
        have hXLt : flatIndex [1, cin, q * d] [0, if isDw = true then oc else ci,
            (((ji + kx : Nat) : Int) - (pLSub : Int)).toNat * d + ri] < shapeProd x.shape := by
          rw [hXSh]; simp only [flatIndex, shapeProd, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.zero_add]
          have h1' : ((((ji + kx : Nat) : Int) - (pLSub : Int)).toNat + 1) * d ≤ q * d :=
            Nat.mul_le_mul_right d (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1'
          have h2' : ((if isDw = true then oc else ci) + 1) * (q * d) ≤ cin * (q * d) :=
            Nat.mul_le_mul_right (q * d) (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h2'; omega
        simp only [hXTIdxEq, hXIdxEq, hXLt, ↓reduceDIte]
        exact (hXTAt _ _ ri hInChLt hIxSubLt hRi hXTLt hDeintLt).trans
          (hXDeintAt _ ri _ hInChLt hRi hIxSubLt hDeintLt hXLt)
      · have hNotL : ¬(0 ≤ ((ji + kx : Nat) : Int) - (pLSub : Int) ∧ ((ji + kx : Nat) : Int) - (pLSub : Int) < (q : Int) ∧
            0 ≤ ((ri : Nat) : Int) ∧ ((ri : Nat) : Int) < (d : Int)) :=
          fun h => hSub ⟨h.1, h.2.1⟩
        have hNotR : ¬(0 ≤ ((ox + kx * d : Nat) : Int) - ((pLSub * d : Nat) : Int) ∧
            ((ox + kx * d : Nat) : Int) - ((pLSub * d : Nat) : Int) < ((q * d : Nat) : Int)) :=
          fun h => hNotL (hCondIff.mpr h)
        simp only [hNotL, hNotR, ↓reduceIte]
    exact ⟨y4Tr, hY4TrSh, hY4TrNN, hY4EqSpec, xT, hEvXT, hXTSh, hEvC⟩
end Vane.Proofs.E2E
