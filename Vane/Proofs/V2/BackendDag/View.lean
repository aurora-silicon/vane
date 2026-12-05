module

import Vane.Backend.SyncAndEmit -- shake: keep
public import Vane.Proofs.V2.BackendDag.Core

@[expose] public section

/-!
# Soundness of Verified View Validators (`validateDagReshape`, `validateDagTranspose`, `validateDagMatmulTr`)

Proves single-task soundness of the three new `.neView` translation validators against
`Vane.Spec.Machine.stepNeView`:
- `validateDagReshape_sound` (both `applyNorm = false` requiring `srcNorm = true` and `applyNorm = true`)
- `validateDagTranspose_sound` (all 4D batch-1 permutations, both plain mode and T-mode including
  `planTransposeScratch`)
- `validateDagMatmulTr_sound` (batched `[heads, rows, cols] -> [heads, cols, rows]` in head-stacked CHW)
-/

namespace Vane.Proofs.V2

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.Lut
open Vane.Pe
open Vane.Pool
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidatePe
open Vane.Backend.ValidateNeAct
open Vane.Backend.ValidateDag
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine

-- ============================================================================
-- 1. General 4D DMA `NeViewDstPort` Geometry & Write Lemmas
-- ============================================================================

private theorem alignUp64_add_mul64 (a m : Nat) (hm : m % 64 = 0) :
    alignUp (a + m) 64 = alignUp a 64 + m := by
  unfold alignUp
  simp only [show (64 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  have hmod : (a + m) % 64 = a % 64 := by omega
  rw [hmod]
  split
  · rfl
  · omega

private theorem alignUp64_eq_self_of_dvd {a : Nat} (hd : a % 64 = 0) :
    alignUp a 64 = a := by
  unfold alignUp
  simp only [show (64 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hd,
    ↓reduceIte]

private theorem neViewFindAxisOrder_ok {rowW n nSt outC cSt h hSt : Nat} {ord : NeViewAxisOrder}
    (hFind : neViewFindAxisOrder rowW n nSt outC cSt h hSt = some ord) :
    let (da, sa, db, sb, dc, sc) :=
      ({ target := .l2, base := 0, nStride := nSt, cStride := cSt, hStride := hSt,
         isL2 := false, axisOrder := ord } : NeViewDstPort).orderedAxes n outC h
    neViewAxisOrderOk rowW da sa db sb dc sc = true := by
  unfold neViewFindAxisOrder at hFind
  repeat' (split at hFind; · (cases hFind; simpa [NeViewDstPort.orderedAxes]))
  cases hFind

private theorem decodeNeViewDstPort_dma_props {info : HwxInfo} {ws : Array DecodedWrite}
    {batchN c h w : Nat} {transposeCW : Bool} {dst : NeViewDstPort}
    (hOk : decodeNeViewDstPort info ws batchN c h w transposeCW = .ok dst)
    (hDma : dst.isL2 = false) :
    let (outC, outW) := if transposeCW then (w, c) else (c, w)
    let (da, sa, db, sb, dc, sc) := dst.orderedAxes batchN outC h
    dst.base % 64 = 0 ∧
    dst.hStride % 64 = 0 ∧ dst.cStride % 64 = 0 ∧ dst.nStride % 64 = 0 ∧
    dst.target ≠ .l2 ∧
    (∀ a sp, dst.target ≠ .inputSurf a sp) ∧
    neViewAxisOrderOk (alignUp (2 * outW) 64) da sa db sb dc sc = true := by
  unfold decodeNeViewDstPort at hOk
  obtain ⟨_, _, hOk1⟩ := except_bind_ok_dag hOk
  obtain ⟨mode, _, hOk2⟩ := except_bind_ok_dag hOk1
  obtain ⟨_, _, hOk3⟩ := except_bind_ok_dag hOk2
  have ⟨_, hOk4⟩ := ex_ite_bind_err_dag hOk3
  cases hModeL2 : (mode == portModeL2) with
  | true =>
    simp only [hModeL2, ↓reduceIte] at hOk4
    have ⟨_, hOk5⟩ := ex_ite_bind_err_dag hOk4
    have ⟨_, hOk6⟩ := ex_ite_bind_err_dag hOk5
    obtain ⟨_, _, hOk7⟩ := except_bind_ok_dag hOk6
    have ⟨_, hOk8⟩ := ex_ite_bind_err_dag hOk7
    obtain ⟨_, _, hOk9⟩ := except_bind_ok_dag hOk8
    obtain ⟨_, _, hOk10⟩ := except_bind_ok_dag hOk9
    have ⟨_, hOk11⟩ := ex_ite_bind_err_dag hOk10
    have ⟨_, hOk12⟩ := ex_ite_bind_err_dag hOk11
    have ⟨_, hOk13⟩ := ex_ite_prop_bind_err_dag hOk12
    cases hOk13; simp at hDma
  | false =>
    simp only [hModeL2, Bool.false_eq_true, ↓reduceIte] at hOk4
    cases hModeDma : (mode == portModeDma) with
    | false => simp only [hModeDma, Bool.false_eq_true, ↓reduceIte, unsupported] at hOk4; cases hOk4
    | true =>
      simp only [hModeDma, ↓reduceIte] at hOk4
      obtain ⟨_, _, hOk5⟩ := except_bind_ok_dag hOk4
      have ⟨_, hOk6⟩ := ex_ite_bind_err_dag hOk5
      cases hLo : ws.find? (·.byteAddr == regResBaseLo) with
      | none => simp only [hLo] at hOk6; cases hOk6
      | some wLo =>
        simp only [hLo] at hOk6
        cases hHi : ws.find? (·.byteAddr == regResBaseHi) with
        | none => simp only [hHi] at hOk6; cases hOk6
        | some wHi =>
          simp only [hHi] at hOk6
          cases hSl : wLo.barSlot with
          | none => simp only [hSl] at hOk6; cases hOk6
          | some slot =>
            simp only [hSl] at hOk6
            have ⟨_, hOk7⟩ := ex_ite_bind_err_dag hOk6
            have ⟨hBaseModB, hOk8⟩ := ex_ite_bind_err_dag hOk7
            have hBaseMod : ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) % 64 = 0 := by
              simpa [bne_iff_ne] using hBaseModB
            obtain ⟨hSt, hHStOk, hOk9⟩ := except_bind_ok_dag hOk8
            obtain ⟨cSt, hCStOk, hOk10⟩ := except_bind_ok_dag hOk9
            obtain ⟨_, _, hOk11⟩ := except_bind_ok_dag hOk10
            obtain ⟨nSt, hNStOk, hOk12⟩ := except_bind_ok_dag hOk11
            have hHStDvd := decodeNeViewDmaStride_dvd_dag hHStOk
            have hCStDvd := decodeNeViewDmaStride_dvd_dag hCStOk
            have hNStDvd := decodeNeViewDmaStride_dvd_dag hNStOk
            cases hFind : neViewFindAxisOrder
                (alignUp (2 * (if transposeCW = true then (c, w) else (w, c)).1) 64)
                batchN nSt (if transposeCW = true then (c, w) else (w, c)).2 cSt h hSt with
            | none => simp only [hFind] at hOk12; cases hOk12
            | some ord =>
              simp only [hFind] at hOk12
              obtain ⟨bt, _, hOk13⟩ := except_bind_ok_dag hOk12
              have hAx := neViewFindAxisOrder_ok hFind
              have hSwap : (if transposeCW = true then (w, c) else (c, w)).1 =
                  (if transposeCW = true then (c, w) else (w, c)).2 ∧
                  (if transposeCW = true then (w, c) else (c, w)).2 =
                  (if transposeCW = true then (c, w) else (w, c)).1 := by
                cases transposeCW <;> exact ⟨rfl, rfl⟩
              have hDstEq : dst.base = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) ∧
                  dst.hStride = hSt ∧ dst.cStride = cSt ∧ dst.nStride = nSt ∧
                  dst.axisOrder = ord ∧ dst.target ≠ .l2 ∧
                  (∀ a sp, dst.target ≠ .inputSurf a sp) := by
                cases bt with
                | surface s =>
                  simp only [unsupported] at hOk13
                  have ⟨_, hOk14⟩ := ex_ite_bind_err_dag hOk13
                  have ⟨_, hOk15⟩ := ex_ite_prop_bind_err_dag hOk14
                  have ⟨_, hOk16⟩ := ex_ite_prop_bind_err_dag hOk15
                  cases hOk16
                  exact ⟨rfl, rfl, rfl, rfl, rfl, by simp, fun _ _ => by simp⟩
                | scratch sc =>
                  have ⟨_, hOk14⟩ := ex_ite_bind_err_dag hOk13
                  have ⟨_, hOk15⟩ := ex_ite_prop_bind_err_dag hOk14
                  have ⟨_, hOk16⟩ := ex_ite_prop_bind_err_dag hOk15
                  cases hOk16
                  exact ⟨rfl, rfl, rfl, rfl, rfl, by simp, fun _ _ => by simp⟩
                | kernel _ => simp only [unsupported] at hOk13; cases hOk13
                | configZero => cases hOk13
              rcases hDstEq with ⟨hB, hH, hC, hN, hO, hNL2, hNIn⟩
              refine ⟨by rw [hB]; exact hBaseMod, by rw [hH]; exact hHStDvd,
                by rw [hC]; exact hCStDvd, by rw [hN]; exact hNStDvd, hNL2, hNIn, ?_⟩
              have hOrdEq : dst.orderedAxes batchN
                  (if transposeCW = true then (w, c) else (c, w)).1 h =
                  ({ target := .l2, base := 0, nStride := nSt, cStride := cSt, hStride := hSt,
                     isL2 := false, axisOrder := ord } : NeViewDstPort).orderedAxes batchN
                    (if transposeCW = true then (c, w) else (w, c)).2 h := by
                rw [hSwap.1]
                unfold NeViewDstPort.orderedAxes
                rw [hO, hH, hC, hN]
              change neViewAxisOrderOk (alignUp (2 * (if transposeCW = true then (w, c) else (c, w)).2) 64)
                (dst.orderedAxes batchN (if transposeCW = true then (w, c) else (c, w)).1 h).1
                (dst.orderedAxes batchN (if transposeCW = true then (w, c) else (c, w)).1 h).2.1
                (dst.orderedAxes batchN (if transposeCW = true then (w, c) else (c, w)).1 h).2.2.1
                (dst.orderedAxes batchN (if transposeCW = true then (w, c) else (c, w)).1 h).2.2.2.1
                (dst.orderedAxes batchN (if transposeCW = true then (w, c) else (c, w)).1 h).2.2.2.2.1
                (dst.orderedAxes batchN (if transposeCW = true then (w, c) else (c, w)).1 h).2.2.2.2.2 = true
              rw [hOrdEq, hSwap.2]
              exact hAx

private theorem decode3Axes_encode {rowW da sa db sb dc sc va vb vc xb : Nat}
    (hAx : neViewAxisOrderOk rowW da sa db sb dc sc = true)
    (hva : va < da) (hvb : vb < db) (hvc : vc < dc) (hxb : xb < rowW) :
    decode3Axes da sa db sb dc sc (vc * sc + vb * sb + va * sa + xb) = (vc, vb, va, xb) := by
  unfold neViewAxisOrderOk at hAx
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hAx
  rcases hAx with ⟨⟨hOkA, hOkB⟩, hOkC⟩
  have h1 : va * sa + xb < (if da > 1 then da * sa else rowW) := by
    by_cases ha : da > 1
    · simp only [ha, ↓reduceIte]
      have hsa : rowW ≤ sa := hOkA.resolve_left (by omega)
      have hmul : (va + 1) * sa ≤ da * sa := Nat.mul_le_mul_right sa hva
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    · simp only [ha, ↓reduceIte]
      have hva0 : va = 0 := by omega
      simp [hva0, hxb]
  have h2 : vb * sb + va * sa + xb <
      (if db > 1 then db * sb else if da > 1 then da * sa else rowW) := by
    by_cases hb : db > 1
    · simp only [hb, ↓reduceIte]
      have hsb : (if da > 1 then da * sa else rowW) ≤ sb := hOkB.resolve_left (by omega)
      have hmul : (vb + 1) * sb ≤ db * sb := Nat.mul_le_mul_right sb hvb
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    · simp only [hb, ↓reduceIte]
      have hvb0 : vb = 0 := by omega
      simp only [hvb0, Nat.zero_mul, Nat.zero_add]; exact h1
  unfold decode3Axes decodeAxis
  have hStepC :
      (if dc > 1 then ((vc * sc + vb * sb + va * sa + xb) / sc, (vc * sc + vb * sb + va * sa + xb) % sc)
       else (0, vc * sc + vb * sb + va * sa + xb)) = (vc, vb * sb + va * sa + xb) := by
    by_cases hc : dc > 1
    · simp only [hc, ↓reduceIte]
      have hsc : (if db > 1 then db * sb else if da > 1 then da * sa else rowW) ≤ sc :=
        hOkC.resolve_left (by omega)
      have hremLt : vb * sb + va * sa + xb < sc := Nat.lt_of_lt_of_le h2 hsc
      have hscPos : 0 < sc := Nat.lt_of_le_of_lt (Nat.zero_le _) hremLt
      have hrew : vc * sc + vb * sb + va * sa + xb = (vb * sb + va * sa + xb) + vc * sc := by omega
      rw [hrew, Nat.add_mul_div_right _ _ hscPos, Nat.div_eq_of_lt hremLt, Nat.zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hremLt]
    · simp only [hc, ↓reduceIte]
      have hvc0 : vc = 0 := by omega
      simp [hvc0]
  rw [hStepC]; dsimp only
  have hStepB :
      (if db > 1 then ((vb * sb + va * sa + xb) / sb, (vb * sb + va * sa + xb) % sb)
       else (0, vb * sb + va * sa + xb)) = (vb, va * sa + xb) := by
    by_cases hb : db > 1
    · simp only [hb, ↓reduceIte]
      have hsb : (if da > 1 then da * sa else rowW) ≤ sb := hOkB.resolve_left (by omega)
      have hremLt : va * sa + xb < sb := Nat.lt_of_lt_of_le h1 hsb
      have hsbPos : 0 < sb := Nat.lt_of_le_of_lt (Nat.zero_le _) hremLt
      have hrew : vb * sb + va * sa + xb = (va * sa + xb) + vb * sb := by omega
      rw [hrew, Nat.add_mul_div_right _ _ hsbPos, Nat.div_eq_of_lt hremLt, Nat.zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hremLt]
    · simp only [hb, ↓reduceIte]
      have hvb0 : vb = 0 := by omega
      simp [hvb0]
  rw [hStepB]; dsimp only
  have hStepA :
      (if da > 1 then ((va * sa + xb) / sa, (va * sa + xb) % sa) else (0, va * sa + xb)) = (va, xb) := by
    by_cases ha : da > 1
    · simp only [ha, ↓reduceIte]
      have hsa : rowW ≤ sa := hOkA.resolve_left (by omega)
      have hremLt : xb < sa := Nat.lt_of_lt_of_le hxb hsa
      have hsaPos : 0 < sa := Nat.lt_of_le_of_lt (Nat.zero_le _) hremLt
      have hrew : va * sa + xb = xb + va * sa := by omega
      rw [hrew, Nat.add_mul_div_right _ _ hsaPos, Nat.div_eq_of_lt hremLt, Nat.zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hremLt]
    · simp only [ha, ↓reduceIte]
      have hva0 : va = 0 := by omega
      simp [hva0]
  rw [hStepA]

private theorem decodeAxis_reconstruct (d s rem : Nat) (_hv : (decodeAxis d s rem).1 < d) :
    (decodeAxis d s rem).1 * s + (decodeAxis d s rem).2 = rem := by
  unfold decodeAxis
  by_cases hd : d > 1
  · simp only [hd, ↓reduceIte]
    rw [Nat.mul_comm, Nat.div_add_mod]
  · simp only [hd, ↓reduceIte, Nat.zero_mul, Nat.zero_add]

private theorem decode3Axes_reconstruct (da sa db sb dc sc j : Nat)
    (hvc : (decode3Axes da sa db sb dc sc j).1 < dc)
    (hvb : (decode3Axes da sa db sb dc sc j).2.1 < db)
    (hva : (decode3Axes da sa db sb dc sc j).2.2.1 < da) :
    let d := decode3Axes da sa db sb dc sc j
    d.1 * sc + d.2.1 * sb + d.2.2.1 * sa + d.2.2.2 = j := by
  unfold decode3Axes at hvc hvb hva ⊢
  dsimp only at hvc hvb hva ⊢
  have h1 := decodeAxis_reconstruct dc sc j hvc
  have h2 := decodeAxis_reconstruct db sb (decodeAxis dc sc j).2 hvb
  have h3 := decodeAxis_reconstruct da sa (decodeAxis db sb (decodeAxis dc sc j).2).2 hva
  omega

private theorem neViewDstPort_coordOf_offset_dma {dst : NeViewDstPort}
    {batchN outC h outW ni oc y ox : Nat}
    (hDma : dst.isL2 = false)
    (hBase : dst.base % 64 = 0)
    (hHSt : dst.hStride % 64 = 0) (hCSt : dst.cStride % 64 = 0) (hNSt : dst.nStride % 64 = 0)
    (hAx : let (da, sa, db, sb, dc, sc) := dst.orderedAxes batchN outC h
      neViewAxisOrderOk (alignUp (2 * outW) 64) da sa db sb dc sc = true)
    (hni : ni < batchN) (hoc : oc < outC) (hy : y < h) (hox : ox < outW) :
    dst.offset ni oc y ox % 2 = 0 ∧
    dst.offset ni oc y ox + 1 < dst.base + dst.extent batchN outC h outW ∧
    dst.coordOf batchN outC h outW (dst.offset ni oc y ox) = some (ni, oc, y, ox) := by
  have hOffEv : dst.offset ni oc y ox % 2 = 0 := by
    unfold NeViewDstPort.offset
    have hn2 : dst.nStride % 2 = 0 := by omega
    have hc2 : dst.cStride % 2 = 0 := by omega
    have hh2 : dst.hStride % 2 = 0 := by omega
    have h1 : (ni * dst.nStride) % 2 = 0 := by rw [Nat.mul_mod, hn2]; simp
    have h2 : (oc * dst.cStride) % 2 = 0 := by rw [Nat.mul_mod, hc2]; simp
    have h3 : (y * dst.hStride) % 2 = 0 := by rw [Nat.mul_mod, hh2]; simp
    omega
  have hOffLt : dst.offset ni oc y ox + 1 < dst.base + dst.extent batchN outC h outW := by
    unfold NeViewDstPort.offset NeViewDstPort.extent
    simp only [hDma, Bool.false_eq_true, ↓reduceIte]
    have h1 : ni * dst.nStride ≤ (batchN - 1) * dst.nStride := Nat.mul_le_mul_right _ (by omega)
    have h2 : oc * dst.cStride ≤ (outC - 1) * dst.cStride := Nat.mul_le_mul_right _ (by omega)
    have h3 : y * dst.hStride ≤ (h - 1) * dst.hStride := Nat.mul_le_mul_right _ (by omega)
    have hGe := alignUp64_ge (2 * outW + (h - 1) * dst.hStride + (outC - 1) * dst.cStride + (batchN - 1) * dst.nStride)
    omega
  refine ⟨hOffEv, hOffLt, ?_⟩
  unfold NeViewDstPort.coordOf NeViewDstPort.offset
  have hNotLt : ¬(dst.base + ni * dst.nStride + oc * dst.cStride + y * dst.hStride + 2 * ox < dst.base) := by omega
  simp only [hNotLt, ↓reduceIte]
  have hSub : dst.base + ni * dst.nStride + oc * dst.cStride + y * dst.hStride + 2 * ox - dst.base =
      ni * dst.nStride + oc * dst.cStride + y * dst.hStride + 2 * ox := by omega
  rw [hSub]
  have hxb : 2 * ox < alignUp (2 * outW) 64 := Nat.lt_of_lt_of_le (by omega) (alignUp64_ge _)
  cases hOrd : dst.axisOrder <;>
    simp only [NeViewDstPort.orderedAxes, NeViewAxisOrder.unpack, hOrd] at hAx ⊢
  · rw [show ni * dst.nStride + oc * dst.cStride + y * dst.hStride + 2 * ox =
          ni * dst.nStride + oc * dst.cStride + y * dst.hStride + 2 * ox from rfl,
        decode3Axes_encode hAx hy hoc hni hxb]
    simp [hni, hoc, hy, hox]
  · rw [show ni * dst.nStride + oc * dst.cStride + y * dst.hStride + 2 * ox =
          ni * dst.nStride + y * dst.hStride + oc * dst.cStride + 2 * ox by omega,
        decode3Axes_encode hAx hoc hy hni hxb]
    simp [hni, hoc, hy, hox]
  · rw [show ni * dst.nStride + oc * dst.cStride + y * dst.hStride + 2 * ox =
          oc * dst.cStride + ni * dst.nStride + y * dst.hStride + 2 * ox by omega,
        decode3Axes_encode hAx hy hni hoc hxb]
    simp [hni, hoc, hy, hox]
  · rw [show ni * dst.nStride + oc * dst.cStride + y * dst.hStride + 2 * ox =
          oc * dst.cStride + y * dst.hStride + ni * dst.nStride + 2 * ox by omega,
        decode3Axes_encode hAx hni hy hoc hxb]
    simp [hni, hoc, hy, hox]
  · rw [show ni * dst.nStride + oc * dst.cStride + y * dst.hStride + 2 * ox =
          y * dst.hStride + ni * dst.nStride + oc * dst.cStride + 2 * ox by omega,
        decode3Axes_encode hAx hoc hni hy hxb]
    simp [hni, hoc, hy, hox]
  · rw [show ni * dst.nStride + oc * dst.cStride + y * dst.hStride + 2 * ox =
          y * dst.hStride + oc * dst.cStride + ni * dst.nStride + 2 * ox by omega,
        decode3Axes_encode hAx hni hoc hy hxb]
    simp [hni, hoc, hy, hox]

private theorem neViewDstPort_disjoint_outside_dma {dst : NeViewDstPort}
    {batchN outC h outW b : Nat}
    (hDma : dst.isL2 = false)
    (hHSt : dst.hStride % 64 = 0) (hCSt : dst.cStride % 64 = 0) (hNSt : dst.nStride % 64 = 0)
    (hDisj : b < dst.base ∨ dst.base + dst.extent batchN outC h outW ≤ b) :
    dst.coordOf batchN outC h outW b = none ∧
    dst.inWrittenRow batchN outC h outW b = false := by
  by_cases hlt : b < dst.base
  · simp [NeViewDstPort.coordOf, NeViewDstPort.inWrittenRow, hlt]
  · have hge : dst.base + dst.extent batchN outC h outW ≤ b := hDisj.resolve_left hlt
    have hExtEq : dst.extent batchN outC h outW =
        alignUp (2 * outW) 64 + ((h - 1) * dst.hStride + (outC - 1) * dst.cStride + (batchN - 1) * dst.nStride) := by
      unfold NeViewDstPort.extent
      simp only [hDma, Bool.false_eq_true, ↓reduceIte]
      have hM64 : ((h - 1) * dst.hStride + (outC - 1) * dst.cStride + (batchN - 1) * dst.nStride) % 64 = 0 := by
        have h1 : ((h - 1) * dst.hStride) % 64 = 0 := by rw [Nat.mul_mod, hHSt]; simp
        have h2 : ((outC - 1) * dst.cStride) % 64 = 0 := by rw [Nat.mul_mod, hCSt]; simp
        have h3 : ((batchN - 1) * dst.nStride) % 64 = 0 := by rw [Nat.mul_mod, hNSt]; simp
        omega
      rw [show 2 * outW + (h - 1) * dst.hStride + (outC - 1) * dst.cStride + (batchN - 1) * dst.nStride =
          2 * outW + ((h - 1) * dst.hStride + (outC - 1) * dst.cStride + (batchN - 1) * dst.nStride) by omega]
      exact alignUp64_add_mul64 _ _ hM64
    have hImp : ∀ (da sa db sb dc sc : Nat),
        (da - 1) * sa + (db - 1) * sb + (dc - 1) * sc =
          (h - 1) * dst.hStride + (outC - 1) * dst.cStride + (batchN - 1) * dst.nStride →
        ¬((decode3Axes da sa db sb dc sc (b - dst.base)).1 < dc ∧
          (decode3Axes da sa db sb dc sc (b - dst.base)).2.1 < db ∧
          (decode3Axes da sa db sb dc sc (b - dst.base)).2.2.1 < da ∧
          (decode3Axes da sa db sb dc sc (b - dst.base)).2.2.2 < alignUp (2 * outW) 64) := by
      intro da sa db sb dc sc hSum ⟨hvc, hvb, hva, hxb⟩
      have hrec := decode3Axes_reconstruct da sa db sb dc sc (b - dst.base) hvc hvb hva
      dsimp only at hrec
      have h1 : (decode3Axes da sa db sb dc sc (b - dst.base)).1 * sc ≤ (dc - 1) * sc :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (decode3Axes da sa db sb dc sc (b - dst.base)).2.1 * sb ≤ (db - 1) * sb :=
        Nat.mul_le_mul_right _ (by omega)
      have h3 : (decode3Axes da sa db sb dc sc (b - dst.base)).2.2.1 * sa ≤ (da - 1) * sa :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hNo :
        let (da, sa, db, sb, dc, sc) := dst.orderedAxes batchN outC h
        let d := decode3Axes da sa db sb dc sc (b - dst.base)
        ¬(d.1 < dc ∧ d.2.1 < db ∧ d.2.2.1 < da ∧ d.2.2.2 < alignUp (2 * outW) 64) := by
      cases hOrd : dst.axisOrder <;> simp only [NeViewDstPort.orderedAxes, hOrd] <;>
        exact hImp _ _ _ _ _ _ (by omega)
    constructor
    · unfold NeViewDstPort.coordOf
      simp only [hlt, ↓reduceIte]
      split
      · rename_i hc
        rcases hc with ⟨h1, h2, h3, h4, h5⟩
        have hxb2 : (decode3Axes (dst.orderedAxes batchN outC h).1 (dst.orderedAxes batchN outC h).2.1
            (dst.orderedAxes batchN outC h).2.2.1 (dst.orderedAxes batchN outC h).2.2.2.1
            (dst.orderedAxes batchN outC h).2.2.2.2.1 (dst.orderedAxes batchN outC h).2.2.2.2.2
            (b - dst.base)).2.2.2 < 2 * outW := by
          generalize (decode3Axes (dst.orderedAxes batchN outC h).1 (dst.orderedAxes batchN outC h).2.1
            (dst.orderedAxes batchN outC h).2.2.1 (dst.orderedAxes batchN outC h).2.2.2.1
            (dst.orderedAxes batchN outC h).2.2.2.2.1 (dst.orderedAxes batchN outC h).2.2.2.2.2
            (b - dst.base)).2.2.2 = xb at h4 h5 ⊢
          omega
        have hxb : (decode3Axes (dst.orderedAxes batchN outC h).1 (dst.orderedAxes batchN outC h).2.1
            (dst.orderedAxes batchN outC h).2.2.1 (dst.orderedAxes batchN outC h).2.2.2.1
            (dst.orderedAxes batchN outC h).2.2.2.2.1 (dst.orderedAxes batchN outC h).2.2.2.2.2
            (b - dst.base)).2.2.2 < alignUp (2 * outW) 64 :=
          Nat.lt_of_lt_of_le hxb2 (alignUp64_ge _)
        exact absurd ⟨h1, h2, h3, hxb⟩ hNo
      · rfl
    · unfold NeViewDstPort.inWrittenRow
      simp only [hlt, hDma, Bool.false_eq_true, ↓reduceIte]
      cases hB : (decide ((decode3Axes (dst.orderedAxes batchN outC h).1 (dst.orderedAxes batchN outC h).2.1
            (dst.orderedAxes batchN outC h).2.2.1 (dst.orderedAxes batchN outC h).2.2.2.1
            (dst.orderedAxes batchN outC h).2.2.2.2.1 (dst.orderedAxes batchN outC h).2.2.2.2.2
            (b - dst.base)).1 < (dst.orderedAxes batchN outC h).2.2.2.2.1) &&
          decide ((decode3Axes (dst.orderedAxes batchN outC h).1 (dst.orderedAxes batchN outC h).2.1
            (dst.orderedAxes batchN outC h).2.2.1 (dst.orderedAxes batchN outC h).2.2.2.1
            (dst.orderedAxes batchN outC h).2.2.2.2.1 (dst.orderedAxes batchN outC h).2.2.2.2.2
            (b - dst.base)).2.1 < (dst.orderedAxes batchN outC h).2.2.1) &&
          decide ((decode3Axes (dst.orderedAxes batchN outC h).1 (dst.orderedAxes batchN outC h).2.1
            (dst.orderedAxes batchN outC h).2.2.1 (dst.orderedAxes batchN outC h).2.2.2.1
            (dst.orderedAxes batchN outC h).2.2.2.2.1 (dst.orderedAxes batchN outC h).2.2.2.2.2
            (b - dst.base)).2.2.1 < (dst.orderedAxes batchN outC h).1) &&
          decide ((decode3Axes (dst.orderedAxes batchN outC h).1 (dst.orderedAxes batchN outC h).2.1
            (dst.orderedAxes batchN outC h).2.2.1 (dst.orderedAxes batchN outC h).2.2.2.1
            (dst.orderedAxes batchN outC h).2.2.2.2.1 (dst.orderedAxes batchN outC h).2.2.2.2.2
            (b - dst.base)).2.2.2 < alignUp (2 * outW) 64)) with
      | false => rfl
      | true =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
        exact absurd ⟨hB.1.1.1, hB.1.1.2, hB.1.2, hB.2⟩ hNo

private theorem read_writeNeViewDstRegion_same (buf : Surface UInt16) {dst : NeViewDstPort}
    {batchN outC h outW ni oc y ox : Nat}
    (hDma : dst.isL2 = false)
    (hBase : dst.base % 64 = 0)
    (hHSt : dst.hStride % 64 = 0) (hCSt : dst.cStride % 64 = 0) (hNSt : dst.nStride % 64 = 0)
    (hAx : let (da, sa, db, sb, dc, sc) := dst.orderedAxes batchN outC h
      neViewAxisOrderOk (alignUp (2 * outW) 64) da sa db sb dc sc = true)
    (hni : ni < batchN) (hoc : oc < outC) (hy : y < h) (hox : ox < outW)
    (val : Nat → Nat → Nat → Nat → Option UInt16) :
    (writeNeViewDstRegion buf dst batchN outC h outW (dst.extent batchN outC h outW) val).getD
      (dst.offset ni oc y ox / 2) none = val ni oc y ox := by
  have ⟨hEv, hLt, hCo⟩ := neViewDstPort_coordOf_offset_dma hDma hBase hHSt hCSt hNSt hAx hni hoc hy hox
  have hExtEv : (dst.base + dst.extent batchN outC h outW) % 2 = 0 := by
    have he : dst.extent batchN outC h outW % 64 = 0 := by
      unfold NeViewDstPort.extent; simp [hDma]; exact alignUp64_dvd _
    omega
  have hIdxLt : dst.offset ni oc y ox / 2 <
      max buf.size ((dst.base + dst.extent batchN outC h outW) / 2) := by omega
  have hMul : 2 * (dst.offset ni oc y ox / 2) = dst.offset ni oc y ox := by omega
  rw [Array.getD_eq_getD_getElem?]
  simp only [writeNeViewDstRegion, Array.getElem?_ofFn, hIdxLt, ↓reduceDIte, Option.getD_some,
    hMul, hCo]

private theorem read_writeNeViewDstRegion_disjoint (buf : Surface UInt16) {dst : NeViewDstPort}
    {batchN outC h outW b : Nat}
    (hDma : dst.isL2 = false)
    (hHSt : dst.hStride % 64 = 0) (hCSt : dst.cStride % 64 = 0) (hNSt : dst.nStride % 64 = 0)
    (hbEv : b % 2 = 0)
    (hDisj : b < dst.base ∨ dst.base + dst.extent batchN outC h outW ≤ b)
    (val : Nat → Nat → Nat → Nat → Option UInt16) :
    (writeNeViewDstRegion buf dst batchN outC h outW (dst.extent batchN outC h outW) val).getD (b / 2) none =
      buf.getD (b / 2) none := by
  have ⟨hCo, hRow⟩ := neViewDstPort_disjoint_outside_dma hDma hHSt hCSt hNSt hDisj
  have hMul : 2 * (b / 2) = b := by omega
  rw [Array.getD_eq_getD_getElem?]
  by_cases hlt : b / 2 < max buf.size ((dst.base + dst.extent batchN outC h outW) / 2)
  · simp only [writeNeViewDstRegion, Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some,
      hMul, hCo, hRow, Bool.false_eq_true, ↓reduceIte]
  · simp only [writeNeViewDstRegion, Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_none]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl

private theorem canonChw_inWrittenRow_false_imp_disjoint {base : Nat} {d : TensorDims} {b : Nat}
    (hdPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w)
    (hRowF : (MemPort.mk .chw base (surfPlane d) (surfRow d)).inWrittenRow
      d.c d.h d.w ((MemPort.mk .chw base (surfPlane d) (surfRow d)).extent d.c d.h d.w) b = false) :
    b < base ∨ base + (MemPort.mk .chw base (surfPlane d) (surfRow d)).extent d.c d.h d.w ≤ b := by
  by_cases hlt : b < base
  · exact Or.inl hlt
  · right
    by_cases hGe : base + (MemPort.mk .chw base (surfPlane d) (surfRow d)).extent d.c d.h d.w ≤ b
    · exact hGe
    · exfalso
      have hRowW : surfRow d = alignUp (2 * d.w) 64 := rfl
      have hRowDvd : surfRow d % 64 = 0 := alignUp64_dvd _
      have hRowPos : 0 < surfRow d := Nat.lt_of_lt_of_le (by omega) (alignUp64_ge _)
      have hPlanePos : 0 < surfPlane d := Nat.mul_pos hdPos.2.1 hRowPos
      have hExtEq : (MemPort.mk .chw base (surfPlane d) (surfRow d)).extent d.c d.h d.w =
          d.c * surfPlane d := by
        unfold MemPort.extent
        dsimp only
        have hM64 : ((d.h - 1) * surfRow d + (d.c - 1) * surfPlane d) % 64 = 0 := by
          have h1 : ((d.h - 1) * surfRow d) % 64 = 0 := by rw [Nat.mul_mod, hRowDvd]; simp
          have h2 : ((d.c - 1) * surfPlane d) % 64 = 0 := by
            unfold surfPlane; rw [Nat.mul_mod, Nat.mul_mod d.h, hRowDvd]; simp
          omega
        rw [show 2 * d.w + (d.h - 1) * surfRow d + (d.c - 1) * surfPlane d =
            2 * d.w + ((d.h - 1) * surfRow d + (d.c - 1) * surfPlane d) by omega,
          alignUp64_add_mul64 _ _ hM64, ← hRowW]
        have hH : surfRow d + (d.h - 1) * surfRow d = d.h * surfRow d := by
          cases hh : d.h with
          | zero => omega
          | succ h' => simp [Nat.succ_mul, Nat.add_comm]
        have hC : d.h * surfRow d + (d.c - 1) * (d.h * surfRow d) = d.c * (d.h * surfRow d) := by
          cases hc : d.c with
          | zero => omega
          | succ c' => simp [Nat.succ_mul, Nat.add_comm]
        unfold surfPlane; omega
      have hjLt : b - base < d.c * surfPlane d := by omega
      have hchLt : (b - base) / surfPlane d < d.c := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hremLt : (b - base) % surfPlane d < surfPlane d := Nat.mod_lt _ hPlanePos
      have hyLt : (b - base) % surfPlane d / surfRow d < d.h :=
        Nat.div_lt_of_lt_mul (by unfold surfPlane at hremLt; rwa [Nat.mul_comm])
      have hxbLt : (b - base) % surfPlane d % surfRow d < alignUp (2 * d.w) 64 :=
        Nat.mod_lt _ hRowPos
      have hNotGe : ¬(b ≥ base + (MemPort.mk .chw base (surfPlane d) (surfRow d)).extent d.c d.h d.w) := by omega
      unfold MemPort.inWrittenRow at hRowF
      simp only [hlt, hNotGe, hchLt, hyLt, hxbLt, decide_true, Bool.and_self] at hRowF
      cases hRowF

/-- General DMA `writeNeViewBuf` step lemma into a canonical CHW `dstReg` (`outDims`). -/
private theorem writeNeViewBuf_step_canonChw
    {st : ProgState} {out0 : ValidatedSurface}
    {dst : NeViewDstPort} {batchN outC h outW : Nat} {outDims : TensorDims}
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hDma : dst.isL2 = false)
    (hBase : dst.base % 64 = 0)
    (hHSt : dst.hStride % 64 = 0) (hCSt : dst.cStride % 64 = 0) (hNSt : dst.nStride % 64 = 0)
    (hNotL2 : dst.target ≠ .l2)
    (hNotIn : ∀ a sp, dst.target ≠ .inputSurf a sp)
    (hOutMatch : (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true) = true)
    (hAx : let (da, sa, db, sb, dc, sc) := dst.orderedAxes batchN outC h
      neViewAxisOrderOk (alignUp (2 * outW) 64) da sa db sb dc sc = true)
    (hExtEq : dst.extent batchN outC h outW =
      (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)).extent
        outDims.c outDims.h outDims.w)
    (outT : Tensor UInt16 outDims)
    (val : Nat → Nat → Nat → Nat → Option UInt16)
    (hMatch : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ ni oc y ox, ni < batchN ∧ oc < outC ∧ y < h ∧ ox < outW ∧
        dst.offset ni oc y ox =
          (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)).offset
            ch.val r.val col.val ∧
        val ni oc y ox = some (outT ch r col)) :
    let dstReg : MemRegion :=
      MemRegion.mk dst.target (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims))
    RegionValid dstReg outDims ∧
    ∃ st', st.writeNeViewBuf dst batchN outC h outW val = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dstReg outDims outT ∧
      OutputsPreservedOutside out0 dstReg outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dstReg outDims liveReg liveD = true →
        RegionMatches st' liveReg liveD liveT) := by
  intro dstReg
  have hr64 : surfRow outDims % 64 = 0 := alignUp64_dvd _
  have hp64 : surfPlane outDims % 64 = 0 := by unfold surfPlane; rw [Nat.mul_mod, hr64]; simp
  have hDstV : RegionValid dstReg outDims :=
    ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, ⟨hBase, hr64, hp64, alignUp64_ge _, Nat.le_refl _⟩⟩
  have hReadSame : ∀ buf (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      (writeNeViewDstRegion buf dst batchN outC h outW (dst.extent batchN outC h outW) val).getD
        (dstReg.port.offset ch.val r.val col.val / 2) none = some (outT ch r col) := by
    intro buf ch r col
    obtain ⟨ni, oc, y, ox, hni, hoc, hy, hox, hOff, hVal⟩ := hMatch ch r col
    rw [← hOff, read_writeNeViewDstRegion_same buf hDma hBase hHSt hCSt hNSt hAx hni hoc hy hox val, hVal]
  have hReadLive : ∀ buf (liveReg : MemRegion) (liveD : TensorDims) (liveT : Tensor UInt16 liveD),
      RegionValid liveReg liveD →
      (∀ (ch : Fin liveD.c) (r : Fin liveD.h) (col : Fin liveD.w),
        buf.getD (liveReg.port.offset ch.val r.val col.val / 2) none = some (liveT ch r col)) →
      (dstReg.port.base + dstReg.port.extent outDims.c outDims.h outDims.w ≤ liveReg.port.base ∨
        liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w ≤ dstReg.port.base) →
      ∀ (ch : Fin liveD.c) (r : Fin liveD.h) (col : Fin liveD.w),
        (writeNeViewDstRegion buf dst batchN outC h outW (dst.extent batchN outC h outW) val).getD
          (liveReg.port.offset ch.val r.val col.val / 2) none = some (liveT ch r col) := by
    intro buf liveReg liveD liveT hLiveV hLiveElem hRange ch r col
    have hbEv := memPort_offset_even hLiveV.2.2.2 ch.val r.val col.val
    have ⟨hbLo, hbHi⟩ := memPort_offset_bounds hLiveV.2.2.2 ch.isLt r.isLt col.isLt
    have hDisj : liveReg.port.offset ch.val r.val col.val < dst.base ∨
        dst.base + dst.extent batchN outC h outW ≤ liveReg.port.offset ch.val r.val col.val := by
      have hBaseEq : dstReg.port.base = dst.base := rfl
      rw [hBaseEq, ← hExtEq] at hRange
      omega
    rw [read_writeNeViewDstRegion_disjoint buf hDma hHSt hCSt hNSt hbEv hDisj val]
    exact hLiveElem ch r col
  rcases hOuts with ⟨y0, hy0⟩
  refine ⟨hDstV, ?_⟩
  cases ht : dst.target with
  | inputSurf a sp => exact absurd ht (hNotIn a sp)
  | l2 => exact absurd ht hNotL2
  | outputSurf addr sp =>
    simp only [ht, beq_iff_eq] at hOutMatch; subst hOutMatch
    let y' := writeNeViewDstRegion y0 dst batchN outC h outW (dst.extent batchN outC h outW) val
    let st' : ProgState := { st with outputs := #[(out0, y')] }
    refine ⟨st', by unfold ProgState.writeNeViewBuf; rw [ht, hy0]; simp [st', y'], ⟨y', rfl⟩,
      ⟨y', by simp [dstReg, ProgState.readBuf, ht, st'], hReadSame y0⟩,
      ⟨rfl, fun hne => absurd ht (hne _ _), fun y1 y2 hy1 hy2 b hbEv _ hRowF => by
        rw [hy0] at hy1
        have hy1' : y0 = y1 := by simpa using hy1
        have hy2' : y' = y2 := by simpa [st'] using hy2
        rw [← hy1', ← hy2']
        have hDisj0 := canonChw_inWrittenRow_false_imp_disjoint hOutPos hRowF
        have hDisj : b < dst.base ∨ dst.base + dst.extent batchN outC h outW ≤ b := by
          rw [← hExtEq] at hDisj0; exact hDisj0
        exact read_writeNeViewDstRegion_disjoint y0 hDma hHSt hCSt hNSt hbEv hDisj val⟩, ?_⟩
    intro liveReg liveD liveT hLiveV ⟨buf, hRead, hElem⟩ hDisj
    cases hlt : liveReg.target with
    | inputSurf _ _ | l2 | scratch _ =>
      exact ⟨buf, by simpa [ProgState.readBuf, hlt, st'] using hRead, hElem⟩
    | outputSurf a2 sp2 =>
      by_cases ha : a2 = out0.sect.addr
      · subst ha
        simp only [ProgState.readBuf, hlt, hy0, beq_self_eq_true, Array.find?_singleton, ↓reduceIte,
          Except.ok.injEq] at hRead; subst hRead
        unfold regionDisjointFromWrite at hDisj
        simp only [dstReg, ht, hlt, targetsAlias, beq_self_eq_true, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hDisj
        exact ⟨y', by simp [ProgState.readBuf, hlt, st'],
          hReadLive y0 liveReg liveD liveT hLiveV hElem hDisj⟩
      · simp only [ProgState.readBuf, hlt, hy0, Array.find?_singleton,
          beq_eq_false_iff_ne.mpr (Ne.symm ha)] at hRead
        cases hRead
  | scratch scSz =>
    let sc' := writeNeViewDstRegion st.scratch dst batchN outC h outW (dst.extent batchN outC h outW) val
    let st' : ProgState := { st with scratch := sc' }
    refine ⟨st', by unfold ProgState.writeNeViewBuf; rw [ht], ⟨y0, by simp [st', hy0]⟩,
      ⟨sc', by simp [dstReg, ProgState.readBuf, ht, st'], hReadSame st.scratch⟩,
      ⟨rfl, fun _ => rfl, fun y1 y2 hy1 hy2 _ _ _ _ => by
        rw [hy0] at hy1; simp only [st', hy0] at hy2
        have h1 : y0 = y1 := by simpa using hy1
        have h2 : y0 = y2 := by simpa using hy2
        rw [← h1, ← h2]⟩, ?_⟩
    intro liveReg liveD liveT hLiveV ⟨buf, hRead, hElem⟩ hDisj
    cases hlt : liveReg.target with
    | inputSurf _ _ | outputSurf _ _ | l2 =>
      exact ⟨buf, by simpa [ProgState.readBuf, hlt, st'] using hRead, hElem⟩
    | scratch sc2 =>
      simp only [ProgState.readBuf, hlt, Except.ok.injEq] at hRead; subst hRead
      unfold regionDisjointFromWrite at hDisj
      simp only [dstReg, ht, hlt, targetsAlias, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.or_eq_true, decide_eq_true_eq] at hDisj
      exact ⟨sc', by simp [ProgState.readBuf, hlt, st'],
        hReadLive st.scratch liveReg liveD liveT hLiveV hElem hDisj⟩

-- ============================================================================
-- 2. `validateDagReshape_sound`
-- ============================================================================

private theorem reshape_offset_match {base : Nat} {inDims outDims : TensorDims} {src : NeViewSrcPort}
    (hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hCount : inDims.c * inDims.h * inDims.w = outDims.c * outDims.h * outDims.w)
    (hBase : src.base = base)
    (hLayout :
      (outDims.w = inDims.w ∧
        (outDims.h = 1 ∨ src.hStride = surfRow inDims) ∧
        (outDims.c = 1 ∨ src.cStride = outDims.h * surfRow inDims)) ∨
      ((inDims.w % 32 = 0 ∨ (inDims.c = 1 ∧ inDims.h = 1)) ∧
        (outDims.h = 1 ∨ src.hStride = 2 * outDims.w) ∧
        (outDims.c = 1 ∨ src.cStride = 2 * outDims.h * outDims.w)))
    (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) :
    let flat := (ch.val * outDims.h + r.val) * outDims.w + col.val
    let inHw := inDims.h * inDims.w
    src.offset 0 ch.val r.val col.val =
      (MemPort.mk .chw base (surfPlane inDims) (surfRow inDims)).offset
        (flat / inHw) ((flat % inHw) / inDims.w) ((flat % inHw) % inDims.w) := by
  intro flat inHw
  have hInHwPos : 0 < inHw := Nat.mul_pos hInPos.2.1 hInPos.2.2
  have hFlatLt : flat < inDims.c * inHw := by
    have hA : ch.val * outDims.h + r.val < outDims.c * outDims.h := by
      have h2 : (ch.val + 1) * outDims.h ≤ outDims.c * outDims.h := Nat.mul_le_mul_right _ ch.isLt
      rw [Nat.add_mul, Nat.one_mul] at h2; omega
    have hB : (ch.val * outDims.h + r.val + 1) * outDims.w ≤ outDims.c * outDims.h * outDims.w :=
      Nat.mul_le_mul_right _ hA
    rw [Nat.add_mul, Nat.one_mul] at hB
    have hcol := col.isLt
    have hAssoc : inDims.c * inHw = inDims.c * inDims.h * inDims.w := (Nat.mul_assoc ..).symm
    omega
  rcases hLayout with ⟨hwEq, hhSt, hcSt⟩ | ⟨hDense, hhSt, hcSt⟩
  · -- Row-preserving reshape (`outDims.w = inDims.w`)
    have hFlatW : flat = (ch.val * outDims.h + r.val) * inDims.w + col.val := by
      simp [flat, hwEq]
    have hColLt : col.val < inDims.w := hwEq ▸ col.isLt
    have hDivW : flat / inDims.w = ch.val * outDims.h + r.val := by
      rw [hFlatW, Nat.add_comm, Nat.add_mul_div_right _ _ hInPos.2.2,
        Nat.div_eq_of_lt hColLt, Nat.zero_add]
    have hModW : flat % inDims.w = col.val := by
      rw [hFlatW, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hColLt]
    have hInC : flat / inHw = (ch.val * outDims.h + r.val) / inDims.h := by
      rw [show inHw = inDims.w * inDims.h from Nat.mul_comm _ _, ← Nat.div_div_eq_div_mul, hDivW]
    have hInW : (flat % inHw) % inDims.w = col.val := by
      have hdm := Nat.div_add_mod flat inHw
      have : flat % inDims.w = (inHw * (flat / inHw) + flat % inHw) % inDims.w := by rw [hdm]
      rw [hModW] at this
      rw [show inHw * (flat / inHw) = (inDims.h * (flat / inHw)) * inDims.w by
        dsimp only [inHw]; rw [Nat.mul_assoc, Nat.mul_comm inDims.w, ← Nat.mul_assoc],
        Nat.mul_add_mod_self_right] at this
      exact this.symm
    have hInH : (flat % inHw) / inDims.w = (ch.val * outDims.h + r.val) % inDims.h := by
      have h1 : flat = (flat / inHw) * inHw + flat % inHw := by
        rw [Nat.mul_comm, Nat.div_add_mod]
      have h4 : (flat % inHw) = ((flat % inHw) / inDims.w) * inDims.w + (flat % inHw) % inDims.w := by
        rw [Nat.mul_comm, Nat.div_add_mod]
      have h5 : (flat / inHw) * inDims.h + (flat % inHw) / inDims.w = ch.val * outDims.h + r.val := by
        have hEq : ((flat / inHw) * inDims.h + (flat % inHw) / inDims.w) * inDims.w + col.val =
            (ch.val * outDims.h + r.val) * inDims.w + col.val := by
          rw [Nat.add_mul, Nat.mul_assoc]
          have : inDims.h * inDims.w = inHw := rfl
          rw [this, ← hInW]
          omega
        have hEq2 : ((flat / inHw) * inDims.h + (flat % inHw) / inDims.w) * inDims.w =
            (ch.val * outDims.h + r.val) * inDims.w := by omega
        exact Nat.eq_of_mul_eq_mul_right hInPos.2.2 hEq2
      have hModH : (flat % inHw) / inDims.w < inDims.h :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ hInHwPos)
      rw [← h5, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hModH]
    have hCterm : ch.val * src.cStride = ch.val * (outDims.h * surfRow inDims) := by
      rcases hcSt with h1 | h2
      · have : ch.val = 0 := by omega
        simp [this]
      · rw [h2]
    have hHterm : r.val * src.hStride = r.val * surfRow inDims := by
      rcases hhSt with h1 | h2
      · have : r.val = 0 := by omega
        simp [this]
      · rw [h2]
    unfold NeViewSrcPort.offset MemPort.offset
    rw [hBase, hCterm, hHterm, hInC, hInH, hInW]
    simp only [Nat.zero_mul, Nat.add_zero, surfPlane]
    have hRecomb : (ch.val * outDims.h + r.val) / inDims.h * inDims.h +
        (ch.val * outDims.h + r.val) % inDims.h = ch.val * outDims.h + r.val := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    calc base + ch.val * (outDims.h * surfRow inDims) + r.val * surfRow inDims + 2 * col.val
        = base + (ch.val * outDims.h + r.val) * surfRow inDims + 2 * col.val := by
          rw [Nat.add_mul, Nat.mul_assoc]; omega
      _ = base + ((ch.val * outDims.h + r.val) / inDims.h * inDims.h +
            (ch.val * outDims.h + r.val) % inDims.h) * surfRow inDims + 2 * col.val := by
          rw [hRecomb]
      _ = base + (ch.val * outDims.h + r.val) / inDims.h * (inDims.h * surfRow inDims) +
            (ch.val * outDims.h + r.val) % inDims.h * surfRow inDims + 2 * col.val := by
          rw [Nat.add_mul, Nat.mul_assoc]; omega
  · -- Flat dense reshape
    have hCterm : ch.val * src.cStride = ch.val * (2 * outDims.h * outDims.w) := by
      rcases hcSt with h1 | h2
      · have : ch.val = 0 := by omega
        simp [this]
      · rw [h2]
    have hHterm : r.val * src.hStride = r.val * (2 * outDims.w) := by
      rcases hhSt with h1 | h2
      · have : r.val = 0 := by omega
        simp [this]
      · rw [h2]
    have hLhs : src.offset 0 ch.val r.val col.val = base + 2 * flat := by
      unfold NeViewSrcPort.offset
      rw [hBase, hCterm, hHterm]
      simp only [Nat.zero_mul, Nat.add_zero, flat]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have h1 : ch.val * (2 * outDims.h * outDims.w) = 2 * (ch.val * outDims.h * outDims.w) := by
        calc ch.val * (2 * outDims.h * outDims.w)
            = ch.val * (2 * (outDims.h * outDims.w)) := by rw [Nat.mul_assoc]
          _ = 2 * (ch.val * (outDims.h * outDims.w)) := by rw [Nat.mul_left_comm]
          _ = 2 * (ch.val * outDims.h * outDims.w) := by rw [Nat.mul_assoc]
      have h2 : r.val * (2 * outDims.w) = 2 * (r.val * outDims.w) := by
        rw [Nat.mul_left_comm]
      rw [h1, h2]
      omega
    rw [hLhs]
    unfold MemPort.offset
    have hFlatRecomb : (flat / inHw) * inHw + ((flat % inHw) / inDims.w) * inDims.w +
        (flat % inHw) % inDims.w = flat := by
      have h1 : (flat / inHw) * inHw + flat % inHw = flat := by rw [Nat.mul_comm, Nat.div_add_mod]
      have h2 : ((flat % inHw) / inDims.w) * inDims.w + (flat % inHw) % inDims.w = flat % inHw := by
        rw [Nat.mul_comm, Nat.div_add_mod]
      omega
    rcases hDense with hw32 | ⟨hc1, hh1⟩
    · have hRowEq : surfRow inDims = 2 * inDims.w :=
        alignUp64_eq_self_of_dvd (by omega)
      have hPlaneEq : surfPlane inDims = 2 * inHw := by
        unfold surfPlane; rw [hRowEq]; simp only [inHw]; rw [Nat.mul_left_comm]
      rw [hRowEq, hPlaneEq]
      have h1 : flat / inHw * (2 * inHw) = 2 * ((flat / inHw) * inHw) := by rw [Nat.mul_left_comm]
      have h2 : flat % inHw / inDims.w * (2 * inDims.w) = 2 * ((flat % inHw / inDims.w) * inDims.w) := by
        rw [Nat.mul_left_comm]
      calc base + 2 * flat
          = base + 2 * ((flat / inHw) * inHw + ((flat % inHw) / inDims.w) * inDims.w +
              (flat % inHw) % inDims.w) := by rw [hFlatRecomb]
        _ = base + flat / inHw * (2 * inHw) + flat % inHw / inDims.w * (2 * inDims.w) +
              2 * (flat % inHw % inDims.w) := by rw [Nat.mul_add, Nat.mul_add, ← h1, ← h2]; omega
    · have hInC0 : flat / inHw = 0 := by
        have : flat < inHw := by rw [hc1, Nat.one_mul] at hFlatLt; exact hFlatLt
        exact Nat.div_eq_of_lt this
      have hModHw : flat % inHw = flat := by
        have : flat < inHw := by rw [hc1, Nat.one_mul] at hFlatLt; exact hFlatLt
        exact Nat.mod_eq_of_lt this
      have hInWPos : flat < inDims.w := by
        have : inHw = inDims.w := by simp [inHw, hh1]
        rw [hc1, Nat.one_mul, this] at hFlatLt; exact hFlatLt
      rw [hInC0, hModHw, Nat.div_eq_of_lt hInWPos, Nat.mod_eq_of_lt hInWPos]
      simp

theorem validateDagReshape_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {ws : Array DecodedWrite}
    {inDims outDims : TensorDims} {applyNorm : Bool}
    {srcReg dstReg : MemRegion} {stages : List L2Range} {taskId : Nat}
    {st : ProgState} {t : Tensor UInt16 inDims}
    (hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hCount : inDims.c * inDims.h * inDims.w = outDims.c * outDims.h * outDims.w)
    (hNormReq : applyNorm = false → TensorNormed inDims t)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg inDims t)
    (hVal : validateDagReshape info out0 ws inDims outDims srcReg taskId = .ok (dstReg, stages)) :
    let outT : Tensor UInt16 outDims := fun ch r col =>
      let flat := (ch.val * outDims.h + r.val) * outDims.w + col.val
      let inHw := inDims.h * inDims.w
      have hInHwPos : 0 < inHw := Nat.mul_pos hInPos.2.1 hInPos.2.2
      have hFlatLt : flat < inDims.c * inHw := by
        have hA : ch.val * outDims.h + r.val < outDims.c * outDims.h := by
          have h2 : (ch.val + 1) * outDims.h ≤ outDims.c * outDims.h := Nat.mul_le_mul_right _ ch.isLt
          rw [Nat.add_mul, Nat.one_mul] at h2; omega
        have hB : (ch.val * outDims.h + r.val + 1) * outDims.w ≤ outDims.c * outDims.h * outDims.w :=
          Nat.mul_le_mul_right _ hA
        rw [Nat.add_mul, Nat.one_mul] at hB
        have hcol := col.isLt
        have hAssoc : inDims.c * inHw = inDims.c * inDims.h * inDims.w := (Nat.mul_assoc ..).symm
        omega
      let v := t ⟨flat / inHw, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
        ⟨(flat % inHw) / inDims.w, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ hInHwPos)⟩
        ⟨(flat % inHw) % inDims.w, Nat.mod_lt _ hInPos.2.2⟩
      if applyNorm then neNorm v else v
    RegionValid dstReg outDims ∧
    TensorNormed outDims outT ∧
    ∃ st', Machine.stepNeView info ws st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dstReg outDims outT ∧
      OutputsPreservedOutside out0 dstReg outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dstReg outDims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  intro outT
  unfold validateDagReshape at hVal
  obtain ⟨_, hKnown, hVal1⟩ := except_bind_ok_dag hVal; have hKnown := requireNone_ok_dag hKnown
  obtain ⟨⟨batchN, c, h, w⟩, hDims, hVal2⟩ := except_bind_ok_dag hVal1; dsimp only at hVal2
  obtain ⟨_, hDimsEq, hVal3⟩ := except_bind_ok_dag hVal2
  have hDimsEq := guardOk_ok_dag hDimsEq
  simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq
  rcases hDimsEq with ⟨⟨⟨hbEq, hcEq⟩, hhEq⟩, hwEq⟩
  subst batchN c h w
  obtain ⟨th, hTh, hVal4⟩ := except_bind_ok_dag hVal3
  obtain ⟨ctrl, hCtrl, hVal5⟩ := except_bind_ok_dag hVal4
  obtain ⟨_, hNotT, hVal6⟩ := except_bind_ok_dag hVal5
  have hNotT : ctrl.transposeCW = false := by have h1 := guardOk_ok_dag hNotT; simpa using h1
  obtain ⟨_, hSrc2, hVal7⟩ := except_bind_ok_dag hVal6
  have hSrc2Val : ∀ s2, ws.find? (·.byteAddr == regSrc2Cfg) = some s2 → s2.value = src2CfgValue := by
    intro s2 hs2; unfold checkDisabledSrc2 at hSrc2; simp only [hs2] at hSrc2
    exact beq_iff_eq.mp (guardOk_ok_dag hSrc2)
  obtain ⟨src, hDecSrc, hVal8⟩ := except_bind_ok_dag hVal7
  obtain ⟨_, _, hVal9⟩ := except_bind_ok_dag hVal8
  obtain ⟨_, hCanonEq, hVal10⟩ := except_bind_ok_dag hVal9; have hCanonEq := guardOk_ok_dag hCanonEq
  obtain ⟨_, hSrcTB, hVal11⟩ := except_bind_ok_dag hVal10
  have hSrcTB := guardOk_ok_dag hSrcTB
  simp only [Bool.and_eq_true, beq_iff_eq] at hSrcTB
  have hSrcTgt : src.target = srcReg.target := memTarget_eq_of_beq (by simpa using hSrcTB.1)
  have hSrcBase : src.base = srcReg.port.base := hSrcTB.2
  obtain ⟨_, _, hVal12⟩ := except_bind_ok_dag hVal11
  obtain ⟨_, hLayB, hVal13⟩ := except_bind_ok_dag hVal12
  have hLayOk := guardOk_ok_dag hLayB
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hLayOk
  obtain ⟨dst, hDecDst, hVal14⟩ := except_bind_ok_dag hVal13
  obtain ⟨_, hOrd, hVal15⟩ := except_bind_ok_dag hVal14; have hOrd := guardOk_ok_dag hOrd
  obtain ⟨_, hOutMatch, hVal16⟩ := except_bind_ok_dag hVal15; have hOutMatch := guardOk_ok_dag hOutMatch
  obtain ⟨_, hSrcDstDisj, hVal17⟩ := except_bind_ok_dag hVal16
  obtain ⟨srcStage?, hDecSrcSt, hVal18⟩ := except_bind_ok_dag hVal17
  obtain ⟨dstStage?, hDecDstSt, hVal19⟩ := except_bind_ok_dag hVal18
  obtain ⟨_, hL2Ok, hPure⟩ := except_bind_ok_dag hVal19
  cases hPure
  have hLayProp :
      (outDims.w = inDims.w ∧
        (outDims.h = 1 ∨ src.hStride = surfRow inDims) ∧
        (outDims.c = 1 ∨ src.cStride = outDims.h * surfRow inDims)) ∨
      ((inDims.w % 32 = 0 ∨ (inDims.c = 1 ∧ inDims.h = 1)) ∧
        (outDims.h = 1 ∨ src.hStride = 2 * outDims.w) ∧
        (outDims.c = 1 ∨ src.cStride = 2 * outDims.h * outDims.w)) := by
    rcases hLayOk with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h1, h2, h3⟩
  have ⟨hDstStr, hDstTgt, hNotIn, hDstExt, hDstCoord, hDstInRow⟩ :=
    decodeNeViewDstPort_toMemRegion3D_props hOutPos hDecDst hOrd
  have hDstV : RegionValid (dst.toMemRegion3D outDims.c outDims.h outDims.w) outDims :=
    ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, hDstStr⟩
  have hOutNorm : TensorNormed outDims outT := by
    intro ch r col
    dsimp only [outT]
    cases hAN : applyNorm with
    | true => simp only [↓reduceIte]; exact neNorm_neNorm _
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hNormReq hAN _ _ _
  rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hCanonEq) hSrcM with ⟨srcBuf, hReadSrc0, hSrcElem0⟩
  have hReadSrc : st.readBuf src.target = .ok srcBuf := by rw [hSrcTgt]; exact hReadSrc0
  have hSrcElem : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      (srcBuf.getD (src.offset 0 ch.val r.val col.val / 2) none).map neNorm = some (outT ch r col) := by
    intro ch r col
    have hOff := reshape_offset_match hInPos hCount hSrcBase hLayProp ch r col
    dsimp only at hOff
    let flat := (ch.val * outDims.h + r.val) * outDims.w + col.val
    let inHw := inDims.h * inDims.w
    have hInHwPos : 0 < inHw := Nat.mul_pos hInPos.2.1 hInPos.2.2
    have hFlatLt : flat < inDims.c * inHw := by
      have hA : ch.val * outDims.h + r.val < outDims.c * outDims.h := by
        have h2 : (ch.val + 1) * outDims.h ≤ outDims.c * outDims.h := Nat.mul_le_mul_right _ ch.isLt
        rw [Nat.add_mul, Nat.one_mul] at h2; omega
      have hB : (ch.val * outDims.h + r.val + 1) * outDims.w ≤ outDims.c * outDims.h * outDims.w :=
        Nat.mul_le_mul_right _ hA
      rw [Nat.add_mul, Nat.one_mul] at hB
      have hcol := col.isLt
      have hAssoc : inDims.c * inHw = inDims.c * inDims.h * inDims.w := (Nat.mul_assoc ..).symm
      omega
    have hEl := hSrcElem0
      ⟨flat / inHw, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      ⟨(flat % inHw) / inDims.w, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ hInHwPos)⟩
      ⟨(flat % inHw) % inDims.w, Nat.mod_lt _ hInPos.2.2⟩
    rw [hOff]; rw [hEl]
    dsimp only [outT, flat, inHw, Option.map]
    cases hAN : applyNorm with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
      exact hNormReq hAN _ _ _
  have hAllRead :
      ((List.range 1).all fun ni => (List.range outDims.c).all fun ch =>
        (List.range outDims.h).all fun y => (List.range outDims.w).all fun x =>
          (srcBuf.getD (src.offset ni ch y x / 2) none).isSome) = true := by
    simp only [List.all_eq_true, List.mem_range]
    intro ni hni ch hch y hy x hx
    have : ni = 0 := by omega
    subst this
    have h := hSrcElem ⟨ch, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩
    cases hg : srcBuf.getD (src.offset 0 ch y x / 2) none with
    | none => simp [hg] at h
    | some _ => rfl
  have hNotIn3 : ∀ a sp, (dst.toMemRegion3D outDims.c outDims.h outDims.w).target ≠ .inputSurf a sp := by
    rw [hDstTgt]; exact hNotIn
  obtain ⟨st', hWb3, hOuts', hDstM, hOutPres, hFrame⟩ := writeBuf_step hOuts hDstV hNotIn3 hOutMatch
    outT (fun ch y x => (srcBuf.getD (src.offset 0 ch y x / 2) none).map neNorm) hSrcElem
  have hWb : st.writeNeViewBuf dst 1 outDims.c outDims.h outDims.w
      (fun ni oc y ox => (srcBuf.getD (src.offset ni oc y ox / 2) none).map neNorm) = .ok st' := by
    have hEq := writeNeViewBuf_eq_writeBuf (st := st)
      (val := fun ch y x => (srcBuf.getD (src.offset 0 ch y x / 2) none).map neNorm)
      hDstTgt hDstExt hDstCoord hDstInRow
    have hNi0 :
        st.writeNeViewBuf dst 1 outDims.c outDims.h outDims.w
          (fun ni oc y ox => (srcBuf.getD (src.offset ni oc y ox / 2) none).map neNorm) =
        st.writeNeViewBuf dst 1 outDims.c outDims.h outDims.w
          (fun _ oc y ox => (srcBuf.getD (src.offset 0 oc y ox / 2) none).map neNorm) := by
      have hReg0 : ∀ buf,
          writeNeViewDstRegion buf dst 1 outDims.c outDims.h outDims.w (dst.extent 1 outDims.c outDims.h outDims.w)
            (fun ni oc y ox => (srcBuf.getD (src.offset ni oc y ox / 2) none).map neNorm) =
          writeNeViewDstRegion buf dst 1 outDims.c outDims.h outDims.w (dst.extent 1 outDims.c outDims.h outDims.w)
            (fun _ oc y ox => (srcBuf.getD (src.offset 0 oc y ox / 2) none).map neNorm) := by
        intro buf; unfold writeNeViewDstRegion; congr 1; funext i
        rw [hDstCoord (2 * i.val)]
        cases (dst.toMemRegion3D outDims.c outDims.h outDims.w).port.coordOf outDims.c outDims.h outDims.w (2 * i.val) <;> rfl
      unfold ProgState.writeNeViewBuf
      cases dst.target with
      | inputSurf _ _ => rfl
      | outputSurf _ _ => simp only [hReg0]
      | l2 => simp only [hReg0]
      | scratch _ => simp only [hReg0]
    rw [hNi0, hEq]; exact hWb3
  let stages' := srcStage?.toList ++ dstStage?.toList
  have hDstStageDisj : (dst.toMemRegion3D outDims.c outDims.h outDims.w).target = .l2 →
      ∀ r ∈ stages',
        r.disjoint
          (L2Range.mk (dst.toMemRegion3D outDims.c outDims.h outDims.w).port.base
            ((dst.toMemRegion3D outDims.c outDims.h outDims.w).port.base +
              (dst.toMemRegion3D outDims.c outDims.h outDims.w).port.extent outDims.c outDims.h outDims.w)) = true := by
    intro hL23 r hr
    have hL2 : dst.target = .l2 := by rw [← hDstTgt]; exact hL23
    have hDstNone := decodeNeViewDstStage_none_of_l2 hDecDstSt hL2
    subst hDstNone
    simp only [stages', Option.toList_none, List.append_nil] at hr
    cases hss : srcStage? with
    | none => simp [hss] at hr
    | some s =>
      simp only [hss, Option.toList_some, List.mem_singleton] at hr; subst hr
      have hBase3 : (dst.toMemRegion3D outDims.c outDims.h outDims.w).port.base = dst.base := by
        unfold NeViewDstPort.toMemRegion3D; split <;> rfl
      have hSplit :
          neViewL2Accesses src dst 1 outDims.c outDims.h outDims.w outDims.c outDims.w (some r) none =
          ((match src.target with
            | .l2 => [{ range := { lo := src.base, hi := src.base + src.extent 1 outDims.c outDims.h outDims.w }, isWrite := false }]
            | _ => []) ++ [L2Access.mk r true]) ++
          [{ range := { lo := dst.base, hi := dst.base + dst.extent 1 outDims.c outDims.h outDims.w }, isWrite := true }] := by
        simp [neViewL2Accesses, hL2, List.append_assoc]; rfl
      rw [hss, hSplit] at hL2Ok
      rw [hBase3, ← hDstExt]
      exact checkIntraTaskL2_append hL2Ok (List.mem_append_right _ (List.mem_singleton_self _))
        (List.mem_singleton_self _) (Or.inl rfl)
  refine ⟨hDstV, hOutNorm, { st' with l2 := poisonRanges st'.l2 stages' }, ?_, hOuts',
    regionMatches_poisonL2 hDstV hDstM hDstStageDisj, hOutPres, ?_⟩
  · unfold Machine.stepNeView
    cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
    | none =>
      simp only [hKnown, hDims, hTh, hCtrl, hNotT, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt,
        hDecDstSt, hL2Ok, hReadSrc, hAllRead, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        bind, Except.bind, pure, Except.pure, hWb, stages']
    | some s2 =>
      have hv := hSrc2Val s2 hs2
      simp only [hKnown, hDims, hTh, hCtrl, hNotT, hv, bne_self_eq_false, hDecSrc, hDecDst,
        hSrcDstDisj, hDecSrcSt, hDecDstSt, hL2Ok, hReadSrc, hAllRead, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, hWb, stages']
  · intro liveReg liveD liveT hLiveV hLiveM hDisj hStDisj
    exact regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj

-- ============================================================================
-- 3. `validateDagTranspose_sound`
-- ============================================================================

theorem validPerm4_cases {perm : Array Nat}
    (hSz : perm.size = 4) (h0 : perm[0]! = 0) (hV : isValidPerm perm = true) :
    perm = #[0, 1, 2, 3] ∨ perm = #[0, 1, 3, 2] ∨ perm = #[0, 2, 1, 3] ∨
    perm = #[0, 2, 3, 1] ∨ perm = #[0, 3, 1, 2] ∨ perm = #[0, 3, 2, 1] := by
  cases perm with
  | mk l =>
    cases l with
    | nil => simp at hSz
    | cons a l1 =>
      cases l1 with
      | nil => simp at hSz
      | cons b l2 =>
        cases l2 with
        | nil => simp at hSz
        | cons c l3 =>
          cases l3 with
          | nil => simp at hSz
          | cons d l4 =>
            cases l4 with
            | cons _ _ => simp at hSz
            | nil =>
              have ha0 : a = 0 := by simpa using h0
              subst ha0
              unfold isValidPerm at hV
              simp only [Bool.and_eq_true, Array.all_eq_true, decide_eq_true_eq] at hV
              have hb : b < 4 := by have := hV.1 1 (by simp); simpa using this
              have hc : c < 4 := by have := hV.1 2 (by simp); simpa using this
              have hd : d < 4 := by have := hV.1 3 (by simp); simpa using this
              have hnd : listNodupB [0, b, c, d] = true := hV.2
              have hFin : ∀ b c d : Nat, b < 4 → c < 4 → d < 4 → listNodupB [0, b, c, d] = true →
                  (b = 1 ∧ c = 2 ∧ d = 3) ∨ (b = 1 ∧ c = 3 ∧ d = 2) ∨
                  (b = 2 ∧ c = 1 ∧ d = 3) ∨ (b = 2 ∧ c = 3 ∧ d = 1) ∨
                  (b = 3 ∧ c = 1 ∧ d = 2) ∨ (b = 3 ∧ c = 2 ∧ d = 1) := by
                intro b c d hb hc hd hnd
                match b, c, d with
                | 1, 2, 3 => exact Or.inl ⟨rfl, rfl, rfl⟩
                | 1, 3, 2 => exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
                | 2, 1, 3 => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
                | 2, 3, 1 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
                | 3, 1, 2 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
                | 3, 2, 1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))
                | 0, _, _ => simp [listNodupB] at hnd
                | _, 0, _ => simp [listNodupB] at hnd
                | _, _, 0 => simp [listNodupB] at hnd
                | 1, 1, _ => simp [listNodupB] at hnd
                | 1, _, 1 => simp [listNodupB] at hnd
                | 2, 2, _ => simp [listNodupB] at hnd
                | 2, _, 2 => simp [listNodupB] at hnd
                | 3, 3, _ => simp [listNodupB] at hnd
                | 3, _, 3 => simp [listNodupB] at hnd
                | 1, 2, 2 => simp [listNodupB] at hnd
                | 1, 3, 3 => simp [listNodupB] at hnd
                | 2, 1, 1 => simp [listNodupB] at hnd
                | 2, 3, 3 => simp [listNodupB] at hnd
                | 3, 1, 1 => simp [listNodupB] at hnd
                | 3, 2, 2 => simp [listNodupB] at hnd
                | _ + 4, _, _ => omega
                | _, _ + 4, _ => omega
                | _, _, _ + 4 => omega
              rcases hFin b c d hb hc hd hnd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private theorem mul_eq_of_eq_one_or {n a b : Nat} (h : n = 1 ∨ a = b) :
    (n - 1) * a = (n - 1) * b := by
  rcases h with rfl | rfl <;> simp

private theorem coord_mul_eq_of_eq_one_or {i n a b : Nat} (hi : i < n) (h : n = 1 ∨ a = b) :
    i * a = i * b := by
  rcases h with rfl | rfl
  · have : i = 0 := by omega
    simp [this]
  · rfl

private theorem arr4_idx1 (a b c d : Nat) : (#[a, b, c, d])[1]! = b := rfl
private theorem arr4_idx2 (a b c d : Nat) : (#[a, b, c, d])[2]! = c := rfl
private theorem arr4_idx3 (a b c d : Nat) : (#[a, b, c, d])[3]! = d := rfl
private theorem arr4_getD1 (a b c d : Nat) : (#[a, b, c, d]).getD 1 0 = b := rfl
private theorem arr4_getD2 (a b c d : Nat) : (#[a, b, c, d]).getD 2 0 = c := rfl
private theorem arr4_getD3 (a b c d : Nat) : (#[a, b, c, d]).getD 3 0 = d := rfl

theorem validateDagTranspose_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {ws : Array DecodedWrite}
    {inDims outDims : TensorDims} {perm : Array Nat}
    {srcReg dstReg : MemRegion} {stages : List L2Range} {taskId : Nat}
    {st : ProgState} {t : Tensor UInt16 inDims}
    (hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hNorm : TensorNormed inDims t)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg inDims t)
    (hVal : validateDagTranspose info out0 ws inDims outDims perm srcReg taskId = .ok (dstReg, stages)) :
    let outT : Tensor UInt16 outDims := fun ch r col =>
      let inC := transposeReadCoord perm ch.val r.val col.val 1
      let inH := transposeReadCoord perm ch.val r.val col.val 2
      let inW := transposeReadCoord perm ch.val r.val col.val 3
      if hc : inC < inDims.c ∧ inH < inDims.h ∧ inW < inDims.w then
        t ⟨inC, hc.1⟩ ⟨inH, hc.2.1⟩ ⟨inW, hc.2.2⟩
      else 0x0000
    RegionValid dstReg outDims ∧
    TensorNormed outDims outT ∧
    ∃ st', Machine.stepNeView info ws st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dstReg outDims outT ∧
      OutputsPreservedOutside out0 dstReg outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dstReg outDims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  intro outT
  unfold validateDagTranspose at hVal
  obtain ⟨_, hKnown, hVal1⟩ := except_bind_ok_dag hVal; have hKnown := requireNone_ok_dag hKnown
  obtain ⟨_, hPermOk, hVal2⟩ := except_bind_ok_dag hVal1
  have hPermOk := guardOk_ok_dag hPermOk
  simp only [Bool.and_eq_true, beq_iff_eq] at hPermOk
  rcases hPermOk with ⟨⟨hPermSz, hPerm0⟩, hPermV⟩
  obtain ⟨_, hOutD, hVal3⟩ := except_bind_ok_dag hVal2
  have hOutD := guardOk_ok_dag hOutD
  simp only [Bool.and_eq_true, beq_iff_eq] at hOutD
  rcases hOutD with ⟨⟨hOutC, hOutH⟩, hOutW⟩
  obtain ⟨⟨batchN, c, h, w⟩, hDims, hVal4⟩ := except_bind_ok_dag hVal3; dsimp only at hVal4
  obtain ⟨th, hTh, hVal5⟩ := except_bind_ok_dag hVal4
  obtain ⟨ctrl, hCtrl, hVal6⟩ := except_bind_ok_dag hVal5
  obtain ⟨_, hSrc2, hVal7⟩ := except_bind_ok_dag hVal6
  have hSrc2Val : ∀ s2, ws.find? (·.byteAddr == regSrc2Cfg) = some s2 → s2.value = src2CfgValue := by
    intro s2 hs2; unfold checkDisabledSrc2 at hSrc2; simp only [hs2] at hSrc2
    exact beq_iff_eq.mp (guardOk_ok_dag hSrc2)
  obtain ⟨src, hDecSrc, hVal8⟩ := except_bind_ok_dag hVal7
  obtain ⟨dst, hDecDst, hVal9⟩ := except_bind_ok_dag hVal8
  obtain ⟨_, hDmaB, hVal10⟩ := except_bind_ok_dag hVal9
  have hDmaB := guardOk_ok_dag hDmaB
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hDmaB
  have hDstDma : dst.isL2 = false := hDmaB.1.1.2
  obtain ⟨_, hCanonEq, hVal11⟩ := except_bind_ok_dag hVal10; have hCanonEq := guardOk_ok_dag hCanonEq
  obtain ⟨_, hSrcTB, hVal12⟩ := except_bind_ok_dag hVal11
  have hSrcTB := guardOk_ok_dag hSrcTB
  simp only [Bool.and_eq_true, beq_iff_eq] at hSrcTB
  have hSrcTgt : src.target = srcReg.target := memTarget_eq_of_beq (by simpa using hSrcTB.1)
  have hSrcBase : src.base = srcReg.port.base := hSrcTB.2
  obtain ⟨_, hOutMatch, hVal13⟩ := except_bind_ok_dag hVal12; have hOutMatch := guardOk_ok_dag hOutMatch
  have hDmaProps := decodeNeViewDstPort_dma_props hDecDst hDstDma
  dsimp only at hDmaProps
  rcases hDmaProps with ⟨hDstBase64, hDstH64, hDstC64, hDstN64, hDstNotL2, hDstNotIn, hDstAx⟩
  rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hCanonEq) hSrcM with ⟨srcBuf, hReadSrc0, hSrcElem0⟩
  have hReadSrc : st.readBuf src.target = .ok srcBuf := by rw [hSrcTgt]; exact hReadSrc0
  have hOutNorm : TensorNormed outDims outT := by
    intro ch r col
    dsimp only [outT]
    split
    · exact hNorm _ _ _
    · rfl
  let outC' := if ctrl.transposeCW = true then w else c
  let outW' := if ctrl.transposeCW = true then c else w
  have hBranch :
      Machine.checkNeViewSrcDstDisjoint src batchN c h w dst outC' outW' = .ok () ∧
      (∃ srcStage? dstStage?,
        Machine.decodeNeViewSrcStage ws src c w th ctrl = .ok srcStage? ∧
        Machine.decodeNeViewDstStage info.target ws dst c w th ctrl = .ok dstStage? ∧
        Machine.checkIntraTaskL2 (Machine.neViewL2Accesses src dst batchN c h w outC' outW' srcStage? dstStage?) = .ok () ∧
        dstReg = MemRegion.mk dst.target (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)) ∧
        stages = srcStage?.toList ++ dstStage?.toList) ∧
      dst.extent batchN outC' h outW' =
        (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)).extent
          outDims.c outDims.h outDims.w ∧
      (∀ ni < batchN, ∀ ch' < c, ∀ y < h, ∀ x < w,
        (srcBuf.getD (src.offset ni ch' y x / 2) none).isSome = true) ∧
      (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        ∃ ni oc y ox, ni < batchN ∧ oc < outC' ∧ y < h ∧ ox < outW' ∧
          dst.offset ni oc y ox =
            (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)).offset
              ch.val r.val col.val ∧
          (let (ic, ix) := if ctrl.transposeCW = true then (ox, oc) else (oc, ox)
           (srcBuf.getD (src.offset ni ic y ix / 2) none).map neNorm = some (outT ch r col))) := by
    have hTailExtract : ∀ {hRest : (do
          Machine.checkNeViewSrcDstDisjoint src batchN c h w dst outC' outW'
          let srcStage? ← Machine.decodeNeViewSrcStage ws src c w th ctrl
          let dstStage? ← Machine.decodeNeViewDstStage info.target ws dst c w th ctrl
          Machine.checkIntraTaskL2 (Machine.neViewL2Accesses src dst batchN c h w outC' outW' srcStage? dstStage?)
          pure (MemRegion.mk dst.target (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)),
            srcStage?.toList ++ dstStage?.toList)) = .ok (dstReg, stages)},
        Machine.checkNeViewSrcDstDisjoint src batchN c h w dst outC' outW' = .ok () ∧
        (∃ srcStage? dstStage?,
          Machine.decodeNeViewSrcStage ws src c w th ctrl = .ok srcStage? ∧
          Machine.decodeNeViewDstStage info.target ws dst c w th ctrl = .ok dstStage? ∧
          Machine.checkIntraTaskL2 (Machine.neViewL2Accesses src dst batchN c h w outC' outW' srcStage? dstStage?) = .ok () ∧
          dstReg = MemRegion.mk dst.target (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)) ∧
          stages = srcStage?.toList ++ dstStage?.toList) := by
      intro hRest
      obtain ⟨_, hDisj, hRest1⟩ := except_bind_ok_dag hRest
      obtain ⟨ss, hSS, hRest2⟩ := except_bind_ok_dag hRest1
      obtain ⟨ds, hDS, hRest3⟩ := except_bind_ok_dag hRest2
      obtain ⟨_, hL2, hPure⟩ := except_bind_ok_dag hRest3
      cases hPure
      exact ⟨hDisj, ss, ds, hSS, hDS, hL2, rfl, rfl⟩
    have hCanonRead : ∀ (ic : Fin inDims.c) (iy : Fin inDims.h) (ix : Fin inDims.w),
        srcBuf.getD ((src.base + ic.val * surfPlane inDims + iy.val * surfRow inDims + 2 * ix.val) / 2) none =
          some (t ic iy ix) := by
      intro ic iy ix
      rw [hSrcBase]
      exact hSrcElem0 ic iy ix
    have hPermCases := validPerm4_cases hPermSz hPerm0 hPermV
    cases hT : ctrl.transposeCW with
    | false =>
      simp only [hT, Bool.not_false, ↓reduceIte] at hVal13
      obtain ⟨_, hWPres, hVal14⟩ := except_bind_ok_dag hVal13
      have hWPres := guardOk_ok_dag hWPres
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hWPres
      obtain ⟨_, hDimsP, hVal15⟩ := except_bind_ok_dag hVal14
      have hDimsP := guardOk_ok_dag hDimsP
      simp only [Bool.and_eq_true, beq_iff_eq] at hDimsP
      rcases hDimsP with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨_, hSrcSt, hVal16⟩ := except_bind_ok_dag hVal15
      have hSrcSt := guardOk_ok_dag hSrcSt
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hSrcSt
      obtain ⟨_, hDstSt, hTail⟩ := except_bind_ok_dag hVal16
      have hDstSt := guardOk_ok_dag hDstSt
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hDstSt
      have ⟨hDisj, hRestEx⟩ := hTailExtract (hRest := by simpa [outC', outW', hT] using hTail)
      have hExtEq : dst.extent 1 outDims.c outDims.h outDims.w =
          (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)).extent
            outDims.c outDims.h outDims.w := by
        unfold NeViewDstPort.extent MemPort.extent
        simp only [hDstDma, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
        rw [mul_eq_of_eq_one_or hDstSt.1, mul_eq_of_eq_one_or hDstSt.2]
      have hMapPlain : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
          ∃ (ic : Fin inDims.c) (iy : Fin inDims.h) (ix : Fin inDims.w),
            src.offset 0 ch.val r.val col.val =
              src.base + ic.val * surfPlane inDims + iy.val * surfRow inDims + 2 * ix.val ∧
            outT ch r col = t ic iy ix := by
        intro ch r col
        unfold NeViewSrcPort.offset
        simp only [Nat.zero_mul, Nat.add_zero]
        rw [coord_mul_eq_of_eq_one_or ch.isLt hSrcSt.1, coord_mul_eq_of_eq_one_or r.isLt hSrcSt.2]
        rcases hPermCases with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [dimAt, dims4DStride] at hOutC hOutH hOutW hWPres ⊢
        · -- #[0, 1, 2, 3]
          have h1 : ch.val < inDims.c := hOutC ▸ ch.isLt
          have h2 : r.val < inDims.h := hOutH ▸ r.isLt
          have h3 : col.val < inDims.w := hOutW ▸ col.isLt
          refine ⟨⟨ch.val, h1⟩, ⟨r.val, h2⟩, ⟨col.val, h3⟩, rfl, ?_⟩
          simp [outT, transposeReadCoord, h1, h2, h3]
        · -- #[0, 1, 3, 2]
          rcases hWPres with ⟨hInW1, hOutW1⟩
          have hcol0 : col.val = 0 := by have := col.isLt; omega
          have hr0 : r.val = 0 := by have := r.isLt; omega
          have h1 : ch.val < inDims.c := hOutC ▸ ch.isLt
          have h2 : col.val < inDims.h := hOutW ▸ col.isLt
          have h3 : r.val < inDims.w := hOutH ▸ r.isLt
          refine ⟨⟨ch.val, h1⟩, ⟨col.val, h2⟩, ⟨r.val, h3⟩, by simp [hcol0, hr0], ?_⟩
          simp [outT, transposeReadCoord, h1, h2, h3]
        · -- #[0, 2, 1, 3]
          have h1 : r.val < inDims.c := hOutH ▸ r.isLt
          have h2 : ch.val < inDims.h := hOutC ▸ ch.isLt
          have h3 : col.val < inDims.w := hOutW ▸ col.isLt
          refine ⟨⟨r.val, h1⟩, ⟨ch.val, h2⟩, ⟨col.val, h3⟩, by dsimp only; omega, ?_⟩
          simp [outT, transposeReadCoord, h1, h2, h3]
        · -- #[0, 2, 3, 1]
          rcases hWPres with ⟨hInW1, hOutW1⟩
          have hcol0 : col.val = 0 := by have := col.isLt; omega
          have hr0 : r.val = 0 := by have := r.isLt; omega
          have h1 : col.val < inDims.c := hOutW ▸ col.isLt
          have h2 : ch.val < inDims.h := hOutC ▸ ch.isLt
          have h3 : r.val < inDims.w := hOutH ▸ r.isLt
          refine ⟨⟨col.val, h1⟩, ⟨ch.val, h2⟩, ⟨r.val, h3⟩, by simp [hcol0, hr0], ?_⟩
          simp [outT, transposeReadCoord, h1, h2, h3]
        · -- #[0, 3, 1, 2]
          rcases hWPres with ⟨hInW1, hOutW1⟩
          have hcol0 : col.val = 0 := by have := col.isLt; omega
          have hch0 : ch.val = 0 := by have := ch.isLt; omega
          have h1 : r.val < inDims.c := hOutH ▸ r.isLt
          have h2 : col.val < inDims.h := hOutW ▸ col.isLt
          have h3 : ch.val < inDims.w := hOutC ▸ ch.isLt
          refine ⟨⟨r.val, h1⟩, ⟨col.val, h2⟩, ⟨ch.val, h3⟩, by simp [hcol0, hch0], ?_⟩
          simp [outT, transposeReadCoord, h1, h2, h3]
        · -- #[0, 3, 2, 1]
          rcases hWPres with ⟨hInW1, hOutW1⟩
          have hcol0 : col.val = 0 := by have := col.isLt; omega
          have hch0 : ch.val = 0 := by have := ch.isLt; omega
          have h1 : col.val < inDims.c := hOutW ▸ col.isLt
          have h2 : r.val < inDims.h := hOutH ▸ r.isLt
          have h3 : ch.val < inDims.w := hOutC ▸ ch.isLt
          refine ⟨⟨col.val, h1⟩, ⟨r.val, h2⟩, ⟨ch.val, h3⟩, by simp [hcol0, hch0], ?_⟩
          simp [outT, transposeReadCoord, h1, h2, h3]
      refine ⟨hDisj, hRestEx, by simpa [outC', outW', hT] using hExtEq, ?_, ?_⟩
      · intro ni hni ch hch y hy x hx
        have hni0 : ni = 0 := by omega
        subst hni0
        obtain ⟨ic, iy, ix, hOff, _⟩ := hMapPlain ⟨ch, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩
        rw [hOff, hCanonRead ic iy ix]; rfl
      · intro ch r col
        obtain ⟨ic, iy, ix, hOff, hOutEq⟩ := hMapPlain ch r col
        refine ⟨0, ch.val, r.val, col.val, Nat.zero_lt_one,
          by simp [outC', hT], r.isLt, by simp [outW', hT], ?_, ?_⟩
        · unfold NeViewDstPort.offset MemPort.offset
          simp only [Nat.zero_mul, Nat.add_zero]
          rw [coord_mul_eq_of_eq_one_or ch.isLt hDstSt.1, coord_mul_eq_of_eq_one_or r.isLt hDstSt.2]
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hOff, hCanonRead ic iy ix, hOutEq]
          simp only [Option.map_some, Option.some.injEq]
          exact hNorm ic iy ix
    | true =>
      simp only [hT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hVal13
      obtain ⟨_, hTGuard, hVal14⟩ := except_bind_ok_dag hVal13
      have hTGuard := guardOk_ok_dag hTGuard
      simp only [Bool.and_eq_true, bne_iff_ne] at hTGuard
      obtain ⟨_, hDimsT, hVal15⟩ := except_bind_ok_dag hVal14
      have hDimsT := guardOk_ok_dag hDimsT
      simp only [Bool.and_eq_true, beq_iff_eq] at hDimsT
      obtain ⟨_, hSrcSt, hVal16⟩ := except_bind_ok_dag hVal15
      have hSrcSt := guardOk_ok_dag hSrcSt
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hSrcSt
      obtain ⟨_, hDstSt, hTail⟩ := except_bind_ok_dag hVal16
      have hDstSt := guardOk_ok_dag hDstSt
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hDstSt
      have ⟨hDisj, hRestEx⟩ := hTailExtract (hRest := by simpa [outC', outW', hT] using hTail)
      refine ⟨hDisj, hRestEx, ?_⟩
      rcases hPermCases with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [dimAt, dims4DStride] at hOutC hOutH hOutW hTGuard hDimsT hSrcSt hDstSt
      · -- #[0,1,3,2]: aC=2, aOther=1, posOf 1 = 1 < posOf 3 = 2
        by_cases hcGt : inDims.c > 1
        · simp [hcGt] at hDimsT hSrcSt hDstSt
          rcases hDimsT with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
          have hExtEq : dst.extent inDims.c inDims.w 1 inDims.h =
              (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)).extent
                outDims.c outDims.h outDims.w := by
            unfold NeViewDstPort.extent MemPort.extent
            simp only [hDstDma, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
            rw [mul_eq_of_eq_one_or hDstSt.1.1, mul_eq_of_eq_one_or hDstSt.1.2, hOutC, hOutH, hOutW]
          refine ⟨by simpa [outC', outW', hT] using hExtEq, ?_, ?_⟩
          · intro ni hni ch' hch' y hy x hx
            have hy0 : y = 0 := by omega
            subst hy0
            have hOff : src.offset ni ch' 0 x =
                src.base + ni * surfPlane inDims + ch' * surfRow inDims + 2 * x := by
              unfold NeViewSrcPort.offset
              simp only [Nat.zero_mul, Nat.add_zero]
              rw [coord_mul_eq_of_eq_one_or hni hSrcSt.1.1, coord_mul_eq_of_eq_one_or hch' hSrcSt.1.2]
            rw [hOff, hCanonRead ⟨ni, hni⟩ ⟨ch', hch'⟩ ⟨x, hx⟩]; rfl
          · intro ch r col
            have h1 : ch.val < inDims.c := hOutC ▸ ch.isLt
            have h2 : col.val < inDims.h := hOutW ▸ col.isLt
            have h3 : r.val < inDims.w := hOutH ▸ r.isLt
            refine ⟨ch.val, r.val, 0, col.val, h1, by simpa [outC', hT] using h3,
              Nat.zero_lt_one, by simpa [outW', hT] using h2, ?_, ?_⟩
            · unfold NeViewDstPort.offset MemPort.offset
              simp only [Nat.zero_mul, Nat.add_zero]
              rw [coord_mul_eq_of_eq_one_or h1 hDstSt.1.1, coord_mul_eq_of_eq_one_or h3 hDstSt.1.2]
            · simp only [↓reduceIte]
              have hOff : src.offset ch.val col.val 0 r.val =
                  src.base + ch.val * surfPlane inDims + col.val * surfRow inDims + 2 * r.val := by
                unfold NeViewSrcPort.offset
                simp only [Nat.zero_mul, Nat.add_zero]
                rw [coord_mul_eq_of_eq_one_or h1 hSrcSt.1.1, coord_mul_eq_of_eq_one_or h2 hSrcSt.1.2]
              rw [hOff, hCanonRead ⟨ch.val, h1⟩ ⟨col.val, h2⟩ ⟨r.val, h3⟩]
              simp [outT, transposeReadCoord, h1, h2, h3]
              exact hNorm _ _ _
        · have hc1 : inDims.c = 1 := by omega
          simp [hcGt] at hDimsT hSrcSt hDstSt
          rcases hDimsT with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
          have hExtEq : dst.extent 1 inDims.w inDims.c inDims.h =
              (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)).extent
                outDims.c outDims.h outDims.w := by
            unfold NeViewDstPort.extent MemPort.extent
            simp only [hDstDma, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.add_zero,
              hOutC, hOutH, hOutW, hc1]
            rw [mul_eq_of_eq_one_or hDstSt.1.2]
          refine ⟨by simpa [outC', outW', hT] using hExtEq, ?_, ?_⟩
          · intro ni hni ch' hch' y hy x hx
            have hni0 : ni = 0 := by omega
            have hy0 : y = 0 := by omega
            subst hni0; subst hy0
            have hOff : src.offset 0 ch' 0 x =
                src.base + 0 * surfPlane inDims + ch' * surfRow inDims + 2 * x := by
              unfold NeViewSrcPort.offset
              simp only [Nat.zero_mul, Nat.add_zero]
              rw [coord_mul_eq_of_eq_one_or hch' hSrcSt.1.2]
            rw [hOff, hCanonRead ⟨0, hInPos.1⟩ ⟨ch', hch'⟩ ⟨x, hx⟩]; rfl
          · intro ch r col
            have hch0 : ch.val = 0 := by have := ch.isLt; omega
            have h2 : col.val < inDims.h := hOutW ▸ col.isLt
            have h3 : r.val < inDims.w := hOutH ▸ r.isLt
            refine ⟨0, r.val, 0, col.val, Nat.zero_lt_one, by simpa [outC', hT] using h3,
              hInPos.1, by simpa [outW', hT] using h2, ?_, ?_⟩
            · unfold NeViewDstPort.offset MemPort.offset
              simp only [hch0, Nat.zero_mul, Nat.add_zero]
              rw [coord_mul_eq_of_eq_one_or h3 hDstSt.1.2]
            · simp only [↓reduceIte]
              have hOff : src.offset 0 col.val 0 r.val =
                  src.base + 0 * surfPlane inDims + col.val * surfRow inDims + 2 * r.val := by
                unfold NeViewSrcPort.offset
                simp only [Nat.zero_mul, Nat.add_zero]
                rw [coord_mul_eq_of_eq_one_or h2 hSrcSt.1.2]
              rw [hOff, hCanonRead ⟨0, hInPos.1⟩ ⟨col.val, h2⟩ ⟨r.val, h3⟩]
              simp [outT, transposeReadCoord, hch0, hInPos.1, h2, h3]
              exact hNorm _ _ _
      · -- #[0,2,3,1]: aC=1, aOther=2, posOf 2 = 1 < posOf 3 = 2
        by_cases hhGt : inDims.h > 1
        · simp [hhGt] at hDimsT hSrcSt hDstSt
          rcases hDimsT with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
          have hExtEq : dst.extent inDims.h inDims.w 1 inDims.c =
              (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)).extent
                outDims.c outDims.h outDims.w := by
            unfold NeViewDstPort.extent MemPort.extent
            simp only [hDstDma, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
            rw [mul_eq_of_eq_one_or hDstSt.1.1, mul_eq_of_eq_one_or hDstSt.1.2, hOutC, hOutH, hOutW]
          refine ⟨by simpa [outC', outW', hT] using hExtEq, ?_, ?_⟩
          · intro ni hni ch' hch' y hy x hx
            have hy0 : y = 0 := by omega
            subst hy0
            have hOff : src.offset ni ch' 0 x =
                src.base + ch' * surfPlane inDims + ni * surfRow inDims + 2 * x := by
              unfold NeViewSrcPort.offset
              simp only [Nat.zero_mul, Nat.add_zero]
              rw [coord_mul_eq_of_eq_one_or hni hSrcSt.1.1, coord_mul_eq_of_eq_one_or hch' hSrcSt.1.2]
              omega
            rw [hOff, hCanonRead ⟨ch', hch'⟩ ⟨ni, hni⟩ ⟨x, hx⟩]; rfl
          · intro ch r col
            have h1 : col.val < inDims.c := hOutW ▸ col.isLt
            have h2 : ch.val < inDims.h := hOutC ▸ ch.isLt
            have h3 : r.val < inDims.w := hOutH ▸ r.isLt
            refine ⟨ch.val, r.val, 0, col.val, h2, by simpa [outC', hT] using h3,
              Nat.zero_lt_one, by simpa [outW', hT] using h1, ?_, ?_⟩
            · unfold NeViewDstPort.offset MemPort.offset
              simp only [Nat.zero_mul, Nat.add_zero]
              rw [coord_mul_eq_of_eq_one_or h2 hDstSt.1.1, coord_mul_eq_of_eq_one_or h3 hDstSt.1.2]
            · simp only [↓reduceIte]
              have hOff : src.offset ch.val col.val 0 r.val =
                  src.base + col.val * surfPlane inDims + ch.val * surfRow inDims + 2 * r.val := by
                unfold NeViewSrcPort.offset
                simp only [Nat.zero_mul, Nat.add_zero]
                rw [coord_mul_eq_of_eq_one_or h2 hSrcSt.1.1, coord_mul_eq_of_eq_one_or h1 hSrcSt.1.2]
                omega
              rw [hOff, hCanonRead ⟨col.val, h1⟩ ⟨ch.val, h2⟩ ⟨r.val, h3⟩]
              simp [outT, transposeReadCoord, h1, h2, h3]
              exact hNorm _ _ _
        · have hh1 : inDims.h = 1 := by omega
          simp [hhGt] at hDimsT hSrcSt hDstSt
          rcases hDimsT with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
          have hExtEq : dst.extent 1 inDims.w inDims.h inDims.c =
              (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)).extent
                outDims.c outDims.h outDims.w := by
            unfold NeViewDstPort.extent MemPort.extent
            simp only [hDstDma, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.add_zero,
              hOutC, hOutH, hOutW, hh1]
            rw [mul_eq_of_eq_one_or hDstSt.1.2]
          refine ⟨by simpa [outC', outW', hT] using hExtEq, ?_, ?_⟩
          · intro ni hni ch' hch' y hy x hx
            have hni0 : ni = 0 := by omega
            have hy0 : y = 0 := by omega
            subst hni0; subst hy0
            have hOff : src.offset 0 ch' 0 x =
                src.base + ch' * surfPlane inDims + 0 * surfRow inDims + 2 * x := by
              unfold NeViewSrcPort.offset
              simp only [Nat.zero_mul, Nat.add_zero]
              rw [coord_mul_eq_of_eq_one_or hch' hSrcSt.1.2]
            rw [hOff, hCanonRead ⟨ch', hch'⟩ ⟨0, hInPos.2.1⟩ ⟨x, hx⟩]; rfl
          · intro ch r col
            have hch0 : ch.val = 0 := by have := ch.isLt; omega
            have h1 : col.val < inDims.c := hOutW ▸ col.isLt
            have h3 : r.val < inDims.w := hOutH ▸ r.isLt
            refine ⟨0, r.val, 0, col.val, Nat.zero_lt_one, by simpa [outC', hT] using h3,
              hInPos.2.1, by simpa [outW', hT] using h1, ?_, ?_⟩
            · unfold NeViewDstPort.offset MemPort.offset
              simp only [hch0, Nat.zero_mul, Nat.add_zero]
              rw [coord_mul_eq_of_eq_one_or h3 hDstSt.1.2]
            · simp only [↓reduceIte]
              have hOff : src.offset 0 col.val 0 r.val =
                  src.base + col.val * surfPlane inDims + 0 * surfRow inDims + 2 * r.val := by
                unfold NeViewSrcPort.offset
                simp only [Nat.zero_mul, Nat.add_zero]
                rw [coord_mul_eq_of_eq_one_or h1 hSrcSt.1.2]
              rw [hOff, hCanonRead ⟨col.val, h1⟩ ⟨0, hInPos.2.1⟩ ⟨r.val, h3⟩]
              simp [outT, transposeReadCoord, hch0, h1, hInPos.2.1, h3]
              exact hNorm _ _ _
      · -- #[0,3,1,2]: aC=2, aOther=1, posOf 1 = 2 > posOf 3 = 1 -> (aN, aH) = (0, 1)
        rcases hDimsT with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
        have hExtEq : dst.extent 1 inDims.w inDims.c inDims.h =
            (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)).extent
              outDims.c outDims.h outDims.w := by
          unfold NeViewDstPort.extent MemPort.extent
          simp only [hDstDma, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
          rw [mul_eq_of_eq_one_or hDstSt.1.2, mul_eq_of_eq_one_or hDstSt.2, hOutC, hOutH, hOutW]
        refine ⟨by simpa [outC', outW', hT] using hExtEq, ?_, ?_⟩
        · intro ni hni ch' hch' y hy x hx
          have hni0 : ni = 0 := by omega
          subst hni0
          have hOff : src.offset 0 ch' y x =
              src.base + y * surfPlane inDims + ch' * surfRow inDims + 2 * x := by
            unfold NeViewSrcPort.offset
            simp only [Nat.zero_mul, Nat.add_zero]
            rw [coord_mul_eq_of_eq_one_or hch' hSrcSt.1.2, coord_mul_eq_of_eq_one_or hy hSrcSt.2]
            omega
          rw [hOff, hCanonRead ⟨y, hy⟩ ⟨ch', hch'⟩ ⟨x, hx⟩]; rfl
        · intro ch r col
          have h1 : r.val < inDims.c := hOutH ▸ r.isLt
          have h2 : col.val < inDims.h := hOutW ▸ col.isLt
          have h3 : ch.val < inDims.w := hOutC ▸ ch.isLt
          refine ⟨0, ch.val, r.val, col.val, Nat.zero_lt_one, by simpa [outC', hT] using h3,
            h1, by simpa [outW', hT] using h2, ?_, ?_⟩
          · unfold NeViewDstPort.offset MemPort.offset
            simp only [Nat.zero_mul, Nat.add_zero]
            rw [coord_mul_eq_of_eq_one_or h3 hDstSt.1.2, coord_mul_eq_of_eq_one_or h1 hDstSt.2]
          · simp only [↓reduceIte]
            have hOff : src.offset 0 col.val r.val ch.val =
                src.base + r.val * surfPlane inDims + col.val * surfRow inDims + 2 * ch.val := by
              unfold NeViewSrcPort.offset
              simp only [Nat.zero_mul, Nat.add_zero]
              rw [coord_mul_eq_of_eq_one_or h2 hSrcSt.1.2, coord_mul_eq_of_eq_one_or h1 hSrcSt.2]
              omega
            rw [hOff, hCanonRead ⟨r.val, h1⟩ ⟨col.val, h2⟩ ⟨ch.val, h3⟩]
            simp [outT, transposeReadCoord, h1, h2, h3]
            exact hNorm _ _ _
      · -- #[0,3,2,1]: aC=1, aOther=2, posOf 2 = 2 > posOf 3 = 1 -> (aN, aH) = (0, 2)
        rcases hDimsT with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
        have hExtEq : dst.extent 1 inDims.w inDims.h inDims.c =
            (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)).extent
              outDims.c outDims.h outDims.w := by
          unfold NeViewDstPort.extent MemPort.extent
          simp only [hDstDma, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
          rw [mul_eq_of_eq_one_or hDstSt.1.2, mul_eq_of_eq_one_or hDstSt.2, hOutC, hOutH, hOutW]
        refine ⟨by simpa [outC', outW', hT] using hExtEq, ?_, ?_⟩
        · intro ni hni ch' hch' y hy x hx
          have hni0 : ni = 0 := by omega
          subst hni0
          have hOff : src.offset 0 ch' y x =
              src.base + ch' * surfPlane inDims + y * surfRow inDims + 2 * x := by
            unfold NeViewSrcPort.offset
            simp only [Nat.zero_mul, Nat.add_zero]
            rw [coord_mul_eq_of_eq_one_or hch' hSrcSt.1.2, coord_mul_eq_of_eq_one_or hy hSrcSt.2]
          rw [hOff, hCanonRead ⟨ch', hch'⟩ ⟨y, hy⟩ ⟨x, hx⟩]; rfl
        · intro ch r col
          have h1 : col.val < inDims.c := hOutW ▸ col.isLt
          have h2 : r.val < inDims.h := hOutH ▸ r.isLt
          have h3 : ch.val < inDims.w := hOutC ▸ ch.isLt
          refine ⟨0, ch.val, r.val, col.val, Nat.zero_lt_one, by simpa [outC', hT] using h3,
            h2, by simpa [outW', hT] using h1, ?_, ?_⟩
          · unfold NeViewDstPort.offset MemPort.offset
            simp only [Nat.zero_mul, Nat.add_zero]
            rw [coord_mul_eq_of_eq_one_or h3 hDstSt.1.2, coord_mul_eq_of_eq_one_or h2 hDstSt.2]
          · simp only [↓reduceIte]
            have hOff : src.offset 0 col.val r.val ch.val =
                src.base + col.val * surfPlane inDims + r.val * surfRow inDims + 2 * ch.val := by
              unfold NeViewSrcPort.offset
              simp only [Nat.zero_mul, Nat.add_zero]
              rw [coord_mul_eq_of_eq_one_or h1 hSrcSt.1.2, coord_mul_eq_of_eq_one_or h2 hSrcSt.2]
            rw [hOff, hCanonRead ⟨col.val, h1⟩ ⟨r.val, h2⟩ ⟨ch.val, h3⟩]
            simp [outT, transposeReadCoord, h1, h2, h3]
            exact hNorm _ _ _
  rcases hBranch with ⟨hSrcDstDisj, ⟨srcStage?, dstStage?, hDecSrcSt, hDecDstSt, hL2Ok, rfl, rfl⟩,
    hExtEq, hAllReadProp, hMatchProp⟩
  have hOutC'Eq : (if ctrl.transposeCW = true then (w, c) else (c, w)).1 = outC' := by
    dsimp only [outC']; cases ctrl.transposeCW <;> rfl
  have hOutW'Eq : (if ctrl.transposeCW = true then (w, c) else (c, w)).2 = outW' := by
    dsimp only [outW']; cases ctrl.transposeCW <;> rfl
  rw [hOutC'Eq, hOutW'Eq] at hDstAx
  have hAllRead :
      ((List.range batchN).all fun ni => (List.range c).all fun ch =>
        (List.range h).all fun y => (List.range w).all fun x =>
          (srcBuf.getD (src.offset ni ch y x / 2) none).isSome) = true := by
    simp only [List.all_eq_true, List.mem_range]
    exact fun ni hni ch hch y hy x hx => hAllReadProp ni hni ch hch y hy x hx
  let valFn : Nat → Nat → Nat → Nat → Option UInt16 := fun ni oc y ox =>
    let (ic, ix) := if ctrl.transposeCW = true then (ox, oc) else (oc, ox)
    (srcBuf.getD (src.offset ni ic y ix / 2) none).map neNorm
  obtain ⟨hDstV, st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ :=
    writeNeViewBuf_step_canonChw hOuts hOutPos hDstDma hDstBase64 hDstH64 hDstC64 hDstN64
      hDstNotL2 hDstNotIn hOutMatch hDstAx hExtEq outT valFn hMatchProp
  let stages' := srcStage?.toList ++ dstStage?.toList
  refine ⟨hDstV, hOutNorm, { st' with l2 := poisonRanges st'.l2 stages' }, ?_, hOuts',
    regionMatches_poisonL2 hDstV hDstM (fun hL2 => absurd hL2 hDstNotL2), hOutPres, ?_⟩
  · unfold Machine.stepNeView
    cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
    | none =>
      simp only [hKnown, hDims, hTh, hCtrl, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt,
        hDecDstSt, hL2Ok, hReadSrc, hAllRead, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        bind, Except.bind, pure, Except.pure, hOutC'Eq, hOutW'Eq, valFn, hWb, stages']
    | some s2 =>
      have hv := hSrc2Val s2 hs2
      simp only [hKnown, hDims, hTh, hCtrl, hv, bne_self_eq_false, hDecSrc, hDecDst,
        hSrcDstDisj, hDecSrcSt, hDecDstSt, hL2Ok, hReadSrc, hAllRead, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, hOutC'Eq, hOutW'Eq,
        valFn, hWb, stages']
  · intro liveReg liveD liveT hLiveV hLiveM hDisj hStDisj
    exact regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj

-- ============================================================================
-- 4. `validateDagMatmulTr_sound`
-- ============================================================================

theorem validateDagMatmulTr_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {ws : Array DecodedWrite}
    {heads rows cols : Nat}
    {srcReg dstReg : MemRegion} {stages : List L2Range} {taskId : Nat}
    {st : ProgState} {t : Tensor UInt16 { c := heads * rows, h := 1, w := cols }}
    (hPos : 0 < heads ∧ 0 < rows ∧ 0 < cols)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg { c := heads * rows, h := 1, w := cols } t)
    (hVal : validateDagMatmulTr info out0 ws heads rows cols srcReg taskId = .ok (dstReg, stages)) :
    let outDims : TensorDims := { c := heads * cols, h := 1, w := rows }
    let outT : Tensor UInt16 outDims := fun outCh _ outW =>
      let bi := outCh.val / cols
      let ci := outCh.val % cols
      let ri := outW.val
      have hbi : bi < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact outCh.isLt)
      have hci : ci < cols := Nat.mod_lt _ hPos.2.2
      have hri : ri < rows := outW.isLt
      have hInCh : bi * rows + ri < heads * rows :=
        calc bi * rows + ri < bi * rows + rows := Nat.add_lt_add_left hri _
          _ = (bi + 1) * rows := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ heads * rows := Nat.mul_le_mul_right rows hbi
      neNorm (t ⟨bi * rows + ri, hInCh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ci, hci⟩)
    RegionValid dstReg outDims ∧
    TensorNormed outDims outT ∧
    ∃ st', Machine.stepNeView info ws st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dstReg outDims outT ∧
      OutputsPreservedOutside out0 dstReg outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dstReg outDims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  intro outDims outT
  have hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w :=
    ⟨Nat.mul_pos hPos.1 hPos.2.2, Nat.zero_lt_one, hPos.2.1⟩
  unfold validateDagMatmulTr at hVal
  obtain ⟨_, hKnown, hVal1⟩ := except_bind_ok_dag hVal; have hKnown := requireNone_ok_dag hKnown
  obtain ⟨⟨batchN, c, h, w⟩, hDims, hVal2⟩ := except_bind_ok_dag hVal1; dsimp only at hVal2
  obtain ⟨_, hDimsEq, hVal3⟩ := except_bind_ok_dag hVal2
  have hDimsEq := guardOk_ok_dag hDimsEq
  simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq
  rcases hDimsEq with ⟨⟨⟨hbEq, hcEq⟩, hhEq⟩, hwEq⟩
  subst batchN c h w
  obtain ⟨th, hTh, hVal4⟩ := except_bind_ok_dag hVal3
  obtain ⟨ctrl, hCtrl, hVal5⟩ := except_bind_ok_dag hVal4
  obtain ⟨_, hTMode, hVal6⟩ := except_bind_ok_dag hVal5
  have hTMode := guardOk_ok_dag hTMode
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hTMode
  obtain ⟨_, hSrc2, hVal7⟩ := except_bind_ok_dag hVal6
  have hSrc2Val : ∀ s2, ws.find? (·.byteAddr == regSrc2Cfg) = some s2 → s2.value = src2CfgValue := by
    intro s2 hs2; unfold checkDisabledSrc2 at hSrc2; simp only [hs2] at hSrc2
    exact beq_iff_eq.mp (guardOk_ok_dag hSrc2)
  obtain ⟨src, hDecSrc, hVal8⟩ := except_bind_ok_dag hVal7
  obtain ⟨dst, hDecDst, hVal9⟩ := except_bind_ok_dag hVal8
  obtain ⟨_, hDmaB, hVal10⟩ := except_bind_ok_dag hVal9
  have hDmaB := guardOk_ok_dag hDmaB
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hDmaB
  have hDstDma : dst.isL2 = false := hDmaB.1.1.2
  obtain ⟨_, hCanonEq, hVal11⟩ := except_bind_ok_dag hVal10; have hCanonEq := guardOk_ok_dag hCanonEq
  obtain ⟨_, hSrcTB, hVal12⟩ := except_bind_ok_dag hVal11
  have hSrcTB := guardOk_ok_dag hSrcTB
  simp only [Bool.and_eq_true, beq_iff_eq] at hSrcTB
  have hSrcTgt : src.target = srcReg.target := memTarget_eq_of_beq (by simpa using hSrcTB.1)
  have hSrcBase : src.base = srcReg.port.base := hSrcTB.2
  obtain ⟨_, hSrcSt, hVal13⟩ := except_bind_ok_dag hVal12
  have hSrcSt := guardOk_ok_dag hSrcSt
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hSrcSt
  obtain ⟨_, hDstSt, hVal14⟩ := except_bind_ok_dag hVal13
  have hDstSt := guardOk_ok_dag hDstSt
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hDstSt
  obtain ⟨_, hOutMatch, hVal15⟩ := except_bind_ok_dag hVal14; have hOutMatch := guardOk_ok_dag hOutMatch
  obtain ⟨_, hSrcDstDisj, hVal16⟩ := except_bind_ok_dag hVal15
  obtain ⟨srcStage?, hDecSrcSt, hVal17⟩ := except_bind_ok_dag hVal16
  obtain ⟨dstStage?, hDecDstSt, hVal18⟩ := except_bind_ok_dag hVal17
  obtain ⟨_, hL2Ok, hPure⟩ := except_bind_ok_dag hVal18
  cases hPure
  have hOutCVal : (if ctrl.transposeCW = true then cols else rows) = cols := by
    rcases hTMode with hT | ⟨rfl, rfl⟩
    · simp [hT]
    · split <;> rfl
  have hOutWVal : (if ctrl.transposeCW = true then rows else cols) = rows := by
    rcases hTMode with hT | ⟨rfl, rfl⟩
    · simp [hT]
    · split <;> rfl
  have hDmaProps := decodeNeViewDstPort_dma_props hDecDst hDstDma
  dsimp only at hDmaProps
  rcases hDmaProps with ⟨hDstBase64, hDstH64, hDstC64, hDstN64, hDstNotL2, hDstNotIn, hDstAx⟩
  rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hCanonEq) hSrcM with ⟨srcBuf, hReadSrc0, hSrcElem0⟩
  have hReadSrc : st.readBuf src.target = .ok srcBuf := by rw [hSrcTgt]; exact hReadSrc0
  have hOutPlane : surfPlane outDims = surfRow outDims := by simp [surfPlane, outDims]
  have hSrcOff : ∀ (ni : Fin heads) (ri : Fin rows) (ci : Fin cols),
      src.offset ni.val ri.val 0 ci.val =
        (MemPort.mk .chw srcReg.port.base
           (surfRow { c := heads * rows, h := 1, w := cols })
           (surfRow { c := heads * rows, h := 1, w := cols })).offset
          (ni.val * rows + ri.val) 0 ci.val := by
    intro ni ri ci
    unfold NeViewSrcPort.offset MemPort.offset
    rw [hSrcBase, coord_mul_eq_of_eq_one_or ni.isLt hSrcSt.2, coord_mul_eq_of_eq_one_or ri.isLt hSrcSt.1]
    simp only [Nat.zero_mul, Nat.add_zero, Nat.add_mul, Nat.mul_assoc]; omega
  have hSrcRead : ∀ (ni : Fin heads) (ri : Fin rows) (ci : Fin cols),
      srcBuf.getD (src.offset ni.val ri.val 0 ci.val / 2) none =
        some (t ⟨ni.val * rows + ri.val, by
          calc ni.val * rows + ri.val < ni.val * rows + rows := Nat.add_lt_add_left ri.isLt _
            _ = (ni.val + 1) * rows := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ heads * rows := Nat.mul_le_mul_right rows ni.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ci) := by
    intro ni ri ci
    rw [hSrcOff ni ri ci]
    exact hSrcElem0 ⟨ni.val * rows + ri.val, _⟩ ⟨0, Nat.zero_lt_one⟩ ci
  have hAllRead :
      ((List.range heads).all fun ni => (List.range rows).all fun ch =>
        (List.range 1).all fun y => (List.range cols).all fun x =>
          (srcBuf.getD (src.offset ni ch y x / 2) none).isSome) = true := by
    simp only [List.all_eq_true, List.mem_range]
    intro ni hni ch hch y hy x hx
    have hy0 : y = 0 := by omega
    subst hy0
    rw [hSrcRead ⟨ni, hni⟩ ⟨ch, hch⟩ ⟨x, hx⟩]; rfl
  have hExtEq : dst.extent heads (if ctrl.transposeCW = true then cols else rows) 1
        (if ctrl.transposeCW = true then rows else cols) =
      (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)).extent
        outDims.c outDims.h outDims.w := by
    rw [hOutCVal, hOutWVal]
    unfold NeViewDstPort.extent MemPort.extent
    simp only [hDstDma, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.add_zero,
      hOutPlane, outDims]
    rw [mul_eq_of_eq_one_or hDstSt.1, mul_eq_of_eq_one_or hDstSt.2]
    congr 1
    have hMul : (cols - 1) * surfRow { c := heads * cols, h := 1, w := rows } +
        (heads - 1) * (cols * surfRow { c := heads * cols, h := 1, w := rows }) =
        (heads * cols - 1) * surfRow { c := heads * cols, h := 1, w := rows } := by
      rw [← Nat.mul_assoc, ← Nat.add_mul]
      congr 1
      have h1 : (heads - 1) * cols + cols = heads * cols := by
        cases hh : heads with
        | zero => omega
        | succ h' => simp [Nat.succ_mul]
      have h2 : 1 ≤ cols := hPos.2.2
      omega
    omega
  let valFn : Nat → Nat → Nat → Nat → Option UInt16 := fun ni oc y ox =>
    let (ic, ix) := if ctrl.transposeCW = true then (ox, oc) else (oc, ox)
    (srcBuf.getD (src.offset ni ic y ix / 2) none).map neNorm
  have hMatchProp : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ ni oc y ox, ni < heads ∧ oc < (if ctrl.transposeCW = true then cols else rows) ∧
        y < 1 ∧ ox < (if ctrl.transposeCW = true then rows else cols) ∧
        dst.offset ni oc y ox =
          (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)).offset
            ch.val r.val col.val ∧
        valFn ni oc y ox = some (outT ch r col) := by
    intro ch r col
    have hr0 : r.val = 0 := by have := r.isLt; dsimp only [outDims] at this; omega
    let bi := ch.val / cols
    let ci := ch.val % cols
    have hbi : bi < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ch.isLt)
    have hci : ci < cols := Nat.mod_lt _ hPos.2.2
    have hri : col.val < rows := col.isLt
    refine ⟨bi, ci, 0, col.val, hbi, by rw [hOutCVal]; exact hci, Nat.zero_lt_one,
      by rw [hOutWVal]; exact hri, ?_, ?_⟩
    · unfold NeViewDstPort.offset MemPort.offset
      simp only [hr0, Nat.zero_mul, Nat.add_zero, hOutPlane]
      rw [coord_mul_eq_of_eq_one_or hbi hDstSt.2, coord_mul_eq_of_eq_one_or hci hDstSt.1]
      have hRecomb : bi * cols + ci = ch.val := by
        simp only [bi, ci]; rw [Nat.mul_comm, Nat.div_add_mod]
      rw [← hRecomb, Nat.add_mul, Nat.mul_assoc]; dsimp only [outDims]; omega
    · dsimp only [valFn, outT]
      rcases hTMode with hT | ⟨hR1, hC1⟩
      · simp only [hT, ↓reduceIte]
        rw [hSrcRead ⟨bi, hbi⟩ ⟨col.val, hri⟩ ⟨ci, hci⟩]; rfl
      · have hci0 : ci = 0 := by omega
        have hcol0 : col.val = 0 := by omega
        have hSwapEq : (if ctrl.transposeCW = true then (col.val, ci) else (ci, col.val)) = (col.val, ci) := by
          split <;> simp [hci0, hcol0]
        rw [hSwapEq]
        rw [hSrcRead ⟨bi, hbi⟩ ⟨col.val, hri⟩ ⟨ci, hci⟩]; rfl
  have hP1 : (if ctrl.transposeCW = true then (cols, rows) else (rows, cols)).1 =
      (if ctrl.transposeCW = true then cols else rows) := by cases ctrl.transposeCW <;> simp
  have hP2 : (if ctrl.transposeCW = true then (cols, rows) else (rows, cols)).2 =
      (if ctrl.transposeCW = true then rows else cols) := by cases ctrl.transposeCW <;> simp
  rw [hP1, hP2] at hDstAx hSrcDstDisj hL2Ok
  obtain ⟨hDstV, st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ :=
    writeNeViewBuf_step_canonChw hOuts hOutPos hDstDma hDstBase64 hDstH64 hDstC64 hDstN64
      hDstNotL2 hDstNotIn hOutMatch hDstAx hExtEq outT valFn hMatchProp
  have hOutNorm : TensorNormed outDims outT := fun _ _ _ => neNorm_neNorm _
  have hDstRegEq :
      MemRegion.mk dst.target (MemPort.mk .chw dst.base (surfRow outDims) (surfRow outDims)) =
      MemRegion.mk dst.target (MemPort.mk .chw dst.base (surfPlane outDims) (surfRow outDims)) := by
    rw [hOutPlane]
  rw [hDstRegEq]
  let stages' := srcStage?.toList ++ dstStage?.toList
  refine ⟨hDstV, hOutNorm, { st' with l2 := poisonRanges st'.l2 stages' }, ?_, hOuts',
    regionMatches_poisonL2 hDstV hDstM (fun hL2 => absurd hL2 hDstNotL2), hOutPres, ?_⟩
  · unfold Machine.stepNeView
    cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
    | none =>
      simp only [hKnown, hDims, hTh, hCtrl, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt,
        hDecDstSt, hL2Ok, hReadSrc, hAllRead, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        bind, Except.bind, pure, Except.pure, hP1, hP2, valFn, hWb, stages']
    | some s2 =>
      have hv := hSrc2Val s2 hs2
      simp only [hKnown, hDims, hTh, hCtrl, hv, bne_self_eq_false, hDecSrc, hDecDst,
        hSrcDstDisj, hDecSrcSt, hDecDstSt, hL2Ok, hReadSrc, hAllRead, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, hP1, hP2, valFn, hWb, stages']
  · intro liveReg liveD liveT hLiveV hLiveM hDisj hStDisj
    exact regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj

end Vane.Proofs.V2
