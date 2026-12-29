module

public import Vane.Backend.ValidateStripDag
import all Vane.Backend.ValidateDag
import Vane.Proofs.BackendDag.View
import Vane.Proofs.ProofHelpers
public import Vane.Proofs.Elf.OutputPaddingCore
import Vane.Proofs.Elf.OutputPaddingOps
import Vane.Proofs.BackendDag.Core
import Vane.Proofs.MachinePortHelpers.Arith
import Vane.Proofs.MachinePortHelpers.NeMatmul
import Vane.Proofs.MachinePortHelpers.NeView

public section

/-!
# HWX Output Row-Padding Cleanliness — View, MatMul & Task Dispatch (`Vane.Proofs.Elf.OutputPaddingTasks`)

Extracts `OutWriteStep` for `stepNeView` (copy, reshape, transpose, matmulTr) and `stepNeMatmul`
(single-slice and multi-slice), and composes the unified task-level dispatch lemmas:
- `stepTask_validateDagViewCopy`
- `stepTask_validateDagNodeTask`
- `stepTask_validateStripNodeTask`
- `stepTask_validate2DStripNodeTask`
-/

namespace Vane.Proofs.Elf.OutputPadding

open Vane.Binary
open Vane.Hwx
open Vane.Register
open Vane.TaskStream
open Vane.Verify
open Vane.Pe
open Vane.Pool
open Vane.IR
open Vane.Ane
open Vane.Spec
open Vane.Spec.Machine
open Vane.Backend.ValidatePe
open Vane.Backend.ValidateNeAct
open Vane.Backend.ValidateDag
open Vane.Backend.ValidateStripDag
open Vane.Backend.Validate2DStripDag
open Vane.Proofs
open Vane.Proofs.MachinePortHelpers
open Vane.Proofs.ProofHelpers


private theorem taskKind_eq_of_beq {a b : TaskKind} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

-- ============================================================================
-- 1. `stepNeView` Extractors (Copy, Reshape, Transpose, MatMulTr)
-- ============================================================================

private theorem stepNeView_extract_writeNeViewBuf {info : HwxInfo} {ws : Array DecodedWrite}
    {st st' : ProgState}
    (hRegOk : ws.find? (fun w => !neViewRegs.contains w.byteAddr) = none)
    (hStep : stepNeView info ws st = .ok st') :
    ∃ batchN c h w ctrl dst stW val l2',
      decodeNeViewDims ws = .ok (batchN, c, h, w) ∧
      decodeNeViewCtrl info.target ws c w = .ok ctrl ∧
      decodeNeViewDstPort info ws batchN c h w ctrl.transposeCW = .ok dst ∧
      st.writeNeViewBuf dst batchN (if ctrl.transposeCW then w else c) h
        (if ctrl.transposeCW then c else w) val = .ok stW ∧
      st' = { stW with l2 := l2' } := by
  unfold stepNeView at hStep
  rw [hRegOk] at hStep; dsimp only at hStep
  (try dsimp only [] at hStep); have ⟨d1, hD1, hStep⟩ := except_bind_ok hStep; rcases d1 with ⟨batchN, c, h, w⟩
  (try dsimp only [] at hStep); have ⟨_, _, hStep⟩ := except_bind_ok hStep; (try dsimp only [] at hStep); have ⟨ctrl, hCtrl, hStep⟩ := except_bind_ok hStep; (try dsimp only [] at hStep); have hStep := ex_src2_ok hStep
  (try dsimp only [] at hStep); have ⟨_, _, hStep⟩ := except_bind_ok hStep; (try dsimp only [] at hStep); have ⟨dst, hDst, hStep⟩ := except_bind_ok hStep
  (try dsimp only [] at hStep); have ⟨_, _, hStep⟩ := except_bind_ok hStep; (try dsimp only [] at hStep); have ⟨_, _, hStep⟩ := except_bind_ok hStep; (try dsimp only [] at hStep); have ⟨_, _, hStep⟩ := except_bind_ok hStep; (try dsimp only [] at hStep); have ⟨_, _, hStep⟩ := except_bind_ok hStep; (try dsimp only [] at hStep); have ⟨_, _, hStep⟩ := except_bind_ok hStep; (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep
  (try dsimp only [] at hStep); have ⟨stW, hW, hStep⟩ := except_bind_ok hStep; cases hStep
  cases hTr : ctrl.transposeCW <;> rw [hTr] at hW <;>
    exact ⟨batchN, c, h, w, ctrl, dst, stW, _, _, hD1, hCtrl, hDst, by simpa [hTr] using hW, rfl⟩

private theorem neViewDst_toMemRegion3D_outWriteStep {info : HwxInfo} {out0 : ValidatedSurface}
    {ws : Array DecodedWrite} {c h w : Nat} {dst : NeViewDstPort} {st stW : ProgState}
    {val : Nat → Nat → Nat → Nat → Option UInt16}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hDst : decodeNeViewDstPort info ws 1 c h w false = .ok dst)
    (hOrd : (dst.isL2 || dst.axisOrder == .hcn) = true)
    (hOut0 : (match (dst.toMemRegion3D c h w).target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true) = true)
    (hW : st.writeNeViewBuf dst 1 c h w val = .ok stW) :
    OutWriteStep out0 (dst.toMemRegion3D c h w) { c := c, h := h, w := w } st stW := by
  have hProps := decodeNeViewDstPort_toMemRegion3D_props ⟨hc, hh, hw⟩ hDst hOrd
  have hValid : RegionValid (dst.toMemRegion3D c h w) { c := c, h := h, w := w } :=
    ⟨hc, hh, hw, hProps.1⟩
  have hOut0' := out0_addr_of_guard hOut0
  cases hL2 : dst.isL2 with
  | true =>
    have hTgtL2 : dst.target = .l2 := by
      rcases (decodeNeViewDstPort_props hDst).1 with ⟨_, hM⟩
      simp only [hL2, ↓reduceIte] at hM; exact hM.1
    have hr3Tgt : (dst.toMemRegion3D c h w).target = .l2 := hProps.2.1.trans hTgtL2
    refine ⟨hValid, ?_, ?_⟩
    · intro _; unfold ProgState.writeNeViewBuf at hW; rw [hTgtL2] at hW; cases hW; rfl
    · intro sp ht; rw [hr3Tgt] at ht; cases ht
  | false =>
    rcases (decodeNeViewDstPort_props hDst).1 with ⟨_, hRest⟩
    simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hRest
    rcases hRest with ⟨_, _, _, _, hAx⟩
    have hr3Lay : (dst.toMemRegion3D c h w).port.layout = .chw := by
      unfold NeViewDstPort.toMemRegion3D; simp only [hL2, Bool.false_eq_true, ↓reduceIte]
    have hr3Base : (dst.toMemRegion3D c h w).port.base = dst.base := by
      unfold NeViewDstPort.toMemRegion3D; simp only [hL2, Bool.false_eq_true, ↓reduceIte]
    have hOut0Dst : ∀ addr sp, dst.target = .outputSurf addr sp → addr = out0.sect.addr :=
      fun addr sp ht => hOut0' addr sp (hProps.2.1.trans ht)
    have hRowEq : ∀ ch r, ch < c → r < h →
        dst.base + 0 * dst.nStride + ch * dst.cStride + r * dst.hStride =
        (dst.toMemRegion3D c h w).port.base + ch * (dst.toMemRegion3D c h w).port.chanStride +
          r * (dst.toMemRegion3D c h w).port.rowStride := by
      intro ch r hch hr
      unfold NeViewDstPort.toMemRegion3D
      simp only [hL2, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
      have h1 : ch * dst.cStride = ch * (if c == 1 then h * (if h == 1 then alignUp (2 * w) 64 else dst.hStride) else dst.cStride) := by
        by_cases hc1 : c = 1
        · subst hc1; have : ch = 0 := by omega
          subst this; simp
        · simp [beq_false_of_ne hc1]
      have h2 : r * dst.hStride = r * (if h == 1 then alignUp (2 * w) 64 else dst.hStride) := by
        by_cases hh1 : h = 1
        · subst hh1; have : r = 0 := by omega
          subst this; simp
        · simp [beq_false_of_ne hh1]
      rw [h1, h2]
    exact writeNeViewBuf_outWriteStep_of_rowBij hValid hProps.2.1 hr3Base hr3Lay hL2 rfl hOut0Dst hAx
      (fun ch r hch hr => ⟨0, ch, r, Nat.zero_lt_one, hch, hr, hRowEq ch r hch hr⟩)
      (fun ni oc y hni hoc hy => by
        have hni0 : ni = 0 := by omega
        subst hni0; exact ⟨oc, y, hoc, hy, hRowEq oc y hoc hy⟩)
      hW

theorem stepNeViewCopy_outWriteStep {info : HwxInfo} {out0 : ValidatedSurface}
    {ws : Array DecodedWrite} {dims : TensorDims} {expSrc dstReg : MemRegion}
    {stages : List L2Range} {tid : Nat} {st st' : ProgState}
    (hStep : stepNeView info ws st = .ok st')
    (hVal : validateDagNeViewCopy info out0 ws dims expSrc tid = .ok (dstReg, stages)) :
    OutWriteStep out0 dstReg dims st st' := by
  unfold validateDagNeViewCopy at hVal
  (try dsimp only [] at hVal); have ⟨hRegOk, hVal⟩ := ex_reqNone_ok hVal
  rcases stepNeView_extract_writeNeViewBuf hRegOk hStep with
    ⟨bn, c, h, w, ctrl, dst, stW, val, l2', hD1, hCtrl, hDst, hW, rfl⟩
  (try dsimp only [] at hVal); have ⟨dV, hDV, hVal⟩ := except_bind_ok hVal; rcases dV with ⟨bnV, cV, hV, wV⟩
  (try dsimp only [] at hVal); have ⟨hDims, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨ctrlV, hCtrlV, hVal⟩ := except_bind_ok hVal
  (try dsimp only [] at hVal); have ⟨hTr, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hSrc, hVal⟩ := ex_guard_ok hVal
  (try dsimp only [] at hVal); have ⟨dstV, hDstV, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨hOrd, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hOut0, hVal⟩ := ex_guard_ok hVal
  (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; cases hVal
  have hDEq := ok_eq_of_eq_ok hDV hD1; cases hDEq
  have hCEq := ok_eq_of_eq_ok hCtrlV hCtrl; subst hCEq
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hDims hTr
  rcases hDims with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  simp only [hTr, Bool.false_eq_true, ↓reduceIte] at hDst hW
  have hDstEq := ok_eq_of_eq_ok hDstV hDst; subst hDstEq
  rcases decodeNeViewDims_pos hD1 with ⟨_, hc, hh, hw⟩
  exact outWriteStep_with_l2 (neViewDst_toMemRegion3D_outWriteStep hc hh hw hDst hOrd hOut0 hW)

theorem stepReshape_outWriteStep {info : HwxInfo} {out0 : ValidatedSurface}
    {ws : Array DecodedWrite} {inDims outDims : TensorDims} {expSrc dstReg : MemRegion}
    {stages : List L2Range} {tid : Nat} {st st' : ProgState}
    (hStep : stepNeView info ws st = .ok st')
    (hVal : validateDagReshape info out0 ws inDims outDims expSrc tid = .ok (dstReg, stages)) :
    OutWriteStep out0 dstReg outDims st st' := by
  unfold validateDagReshape at hVal
  (try dsimp only [] at hVal); have ⟨hRegOk, hVal⟩ := ex_reqNone_ok hVal
  rcases stepNeView_extract_writeNeViewBuf hRegOk hStep with
    ⟨bn, c, h, w, ctrl, dst, stW, val, l2', hD1, hCtrl, hDst, hW, rfl⟩
  (try dsimp only [] at hVal); have ⟨dV, hDV, hVal⟩ := except_bind_ok hVal; rcases dV with ⟨bnV, cV, hV, wV⟩
  (try dsimp only [] at hVal); have ⟨hDims, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨ctrlV, hCtrlV, hVal⟩ := except_bind_ok hVal
  (try dsimp only [] at hVal); have ⟨hTr, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_h1, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_h2, hVal⟩ := ex_guard_ok hVal
  (try dsimp only [] at hVal); have ⟨_h3, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_h4, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_h5, hVal⟩ := ex_guard_ok hVal
  (try dsimp only [] at hVal); have ⟨dstV, hDstV, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨hOrd, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hOut0, hVal⟩ := ex_guard_ok hVal
  (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; cases hVal
  have hDEq := ok_eq_of_eq_ok hDV hD1; cases hDEq
  have hCEq := ok_eq_of_eq_ok hCtrlV hCtrl; subst hCEq
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hDims hTr
  rcases hDims with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  simp only [hTr, Bool.false_eq_true, ↓reduceIte] at hDst hW
  have hDstEq := ok_eq_of_eq_ok hDstV hDst; subst hDstEq
  rcases decodeNeViewDims_pos hD1 with ⟨_, hc, hh, hw⟩
  exact outWriteStep_with_l2 (neViewDst_toMemRegion3D_outWriteStep hc hh hw hDst hOrd hOut0 hW)

private theorem transpose_tmode_finish {out0 : ValidatedSurface}
    {dst : NeViewDstPort} {outDims : TensorDims} {bn c h w outRowSt : Nat}
    {st stW : ProgState} {val : Nat → Nat → Nat → Nat → Option UInt16} {l2' : Surface UInt16}
    (hDstDma : dst.isL2 = false) (hBase64 : dst.base % 64 = 0)
    (hRowStOk : surfRow outDims ≤ outRowSt ∧ outRowSt % 64 = 0)
    (hOut0' : ∀ addr sp, dst.target = .outputSurf addr sp → addr = out0.sect.addr)
    (hAx : let (da, sa, db, sb, dc, sc) := dst.orderedAxes bn w h
      neViewAxisOrderOk (alignUp (2 * c) 64) da sa db sb dc sc = true)
    (hW : st.writeNeViewBuf dst bn w h c val = .ok stW)
    (hcPos : 0 < c) (hhPos : 0 < h) (hwPos : 0 < w) (hbnPos : 0 < bn)
    (hCases4 :
        (bn = 1 ∧ c = outDims.w ∧ h = outDims.c ∧ w = outDims.h ∧
          (w = 1 ∨ dst.cStride = outRowSt) ∧ (h = 1 ∨ dst.hStride = outDims.h * outRowSt)) ∨
        (bn = outDims.c ∧ c = outDims.w ∧ h = 1 ∧ w = outDims.h ∧
          (bn = 1 ∨ dst.nStride = outDims.h * outRowSt) ∧ (w = 1 ∨ dst.cStride = outRowSt)) ∨
        (bn = 1 ∧ c = outDims.w ∧ h = outDims.h ∧ w = outDims.c ∧
          (w = 1 ∨ dst.cStride = outDims.h * outRowSt) ∧ (h = 1 ∨ dst.hStride = outRowSt))) :
    OutWriteStep out0
      { target := dst.target, port := { layout := .chw, base := dst.base, chanStride := outDims.h * outRowSt, rowStride := outRowSt } }
      outDims st { stW with l2 := l2' } := by
  have hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w := by
    rcases hCases4 with ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ <;> omega
  let regT : MemRegion := { target := dst.target, port := { layout := .chw, base := dst.base, chanStride := outDims.h * outRowSt, rowStride := outRowSt } }
  have hValid : RegionValid regT outDims := by
    refine ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, ?_⟩
    dsimp only [regT, memPortStridesOk]
    exact ⟨hBase64, hRowStOk.2, by rw [Nat.mul_mod, hRowStOk.2]; simp,
      Nat.le_trans (alignUp64_ge _) hRowStOk.1, Nat.le_refl _⟩
  rcases hCases4 with
    ⟨hBn1, hCw, hHc, hWh, hcSt, hhSt⟩ |
    ⟨hBnc, hCw, hH1, hWh, hnSt, hcSt⟩ |
    ⟨hBn1, hCw, hHh, hWc, hcSt, hhSt⟩
  · have hRow : ∀ ch r, ch < outDims.c → r < outDims.h →
        dst.base + 0 * dst.nStride + r * dst.cStride + ch * dst.hStride =
        dst.base + ch * (outDims.h * outRowSt) + r * outRowSt := by
      intro ch r hch hr
      have h1 : r * dst.cStride = r * outRowSt := by
        rcases hcSt with hw1 | hcs
        · have : r = 0 := by omega
          subst this; simp
        · exact congrArg (r * ·) hcs
      have h2 : ch * dst.hStride = ch * (outDims.h * outRowSt) := by
        rcases hhSt with hh1 | hhs
        · have : ch = 0 := by omega
          subst this; simp
        · exact congrArg (ch * ·) hhs
      simp only [Nat.zero_mul, Nat.add_zero]; rw [h1, h2]; omega
    exact outWriteStep_with_l2 (writeNeViewBuf_outWriteStep_of_rowBij hValid rfl rfl rfl hDstDma hCw
      hOut0' hAx
      (fun ch r hch hr => ⟨0, r, ch, by omega, by omega, by omega, hRow ch r hch hr⟩)
      (fun ni oc y hni hoc hy => by
        have hni0 : ni = 0 := by omega
        subst hni0; exact ⟨y, oc, by omega, by omega, hRow y oc (by omega) (by omega)⟩)
      hW)
  · have hRow : ∀ ch r, ch < outDims.c → r < outDims.h →
        dst.base + ch * dst.nStride + r * dst.cStride + 0 * dst.hStride =
        dst.base + ch * (outDims.h * outRowSt) + r * outRowSt := by
      intro ch r hch hr
      have h1 : ch * dst.nStride = ch * (outDims.h * outRowSt) := by
        rcases hnSt with hb1 | hns
        · have : ch = 0 := by omega
          subst this; simp
        · exact congrArg (ch * ·) hns
      have h2 : r * dst.cStride = r * outRowSt := by
        rcases hcSt with hw1 | hcs
        · have : r = 0 := by omega
          subst this; simp
        · exact congrArg (r * ·) hcs
      simp only [Nat.zero_mul, Nat.add_zero]; rw [h1, h2]
    exact outWriteStep_with_l2 (writeNeViewBuf_outWriteStep_of_rowBij hValid rfl rfl rfl hDstDma hCw
      hOut0' hAx
      (fun ch r hch hr => ⟨ch, r, 0, by omega, by omega, by omega, hRow ch r hch hr⟩)
      (fun ni oc y hni hoc hy => by
        have hy0 : y = 0 := by omega
        subst hy0; exact ⟨ni, oc, by omega, by omega, hRow ni oc (by omega) (by omega)⟩)
      hW)
  · have hRow : ∀ ch r, ch < outDims.c → r < outDims.h →
        dst.base + 0 * dst.nStride + ch * dst.cStride + r * dst.hStride =
        dst.base + ch * (outDims.h * outRowSt) + r * outRowSt := by
      intro ch r hch hr
      have h1 : ch * dst.cStride = ch * (outDims.h * outRowSt) := by
        rcases hcSt with hw1 | hcs
        · have : ch = 0 := by omega
          subst this; simp
        · exact congrArg (ch * ·) hcs
      have h2 : r * dst.hStride = r * outRowSt := by
        rcases hhSt with hh1 | hhs
        · have : r = 0 := by omega
          subst this; simp
        · exact congrArg (r * ·) hhs
      simp only [Nat.zero_mul, Nat.add_zero]; rw [h1, h2]
    exact outWriteStep_with_l2 (writeNeViewBuf_outWriteStep_of_rowBij hValid rfl rfl rfl hDstDma hCw
      hOut0' hAx
      (fun ch r hch hr => ⟨0, ch, r, by omega, by omega, by omega, hRow ch r hch hr⟩)
      (fun ni oc y hni hoc hy => by
        have hni0 : ni = 0 := by omega
        subst hni0; exact ⟨oc, y, by omega, by omega, hRow oc y (by omega) (by omega)⟩)
      hW)

private theorem transpose_tmode_cases {inDims outDims : TensorDims} {dst : NeViewDstPort}
    {bn c h w outRowSt p1 p2 p3 : Nat}
    (hP : (p1 = 1 ∧ p2 = 3 ∧ p3 = 2) ∨ (p1 = 2 ∧ p2 = 3 ∧ p3 = 1) ∨
          (p1 = 3 ∧ p2 = 1 ∧ p3 = 2) ∨ (p1 = 3 ∧ p2 = 2 ∧ p3 = 1))
    (hOutD : (outDims.c = dimAt inDims p1 ∧ outDims.h = dimAt inDims p2) ∧ outDims.w = dimAt inDims p3)
    (hDims :
      let aOther := 3 - p3
      let posOf (ax : Nat) : Nat := if p1 = ax then 1 else if p2 = ax then 2 else if p3 = ax then 3 else 0
      let pair := if dimAt inDims aOther > 1 ∧ posOf aOther < posOf 3 then (aOther, 0) else (0, aOther)
      ((bn = dimAt inDims pair.1 ∧ c = dimAt inDims p3) ∧ h = dimAt inDims pair.2) ∧ w = inDims.w)
    (hDstSt :
      let aOther := 3 - p3
      let posOf (ax : Nat) : Nat := if p1 = ax then 1 else if p2 = ax then 2 else if p3 = ax then 3 else 0
      let pair := if dimAt inDims aOther > 1 ∧ posOf aOther < posOf 3 then (aOther, 0) else (0, aOther)
      ((bn = 1 ∨ dst.nStride = dims4DStrideWithRow outDims outRowSt (posOf pair.1)) ∧
       (w = 1 ∨ dst.cStride = dims4DStrideWithRow outDims outRowSt (posOf 3))) ∧
      (h = 1 ∨ dst.hStride = dims4DStrideWithRow outDims outRowSt (posOf pair.2))) :
    (bn = 1 ∧ c = outDims.w ∧ h = outDims.c ∧ w = outDims.h ∧
      (w = 1 ∨ dst.cStride = outRowSt) ∧ (h = 1 ∨ dst.hStride = outDims.h * outRowSt)) ∨
    (bn = outDims.c ∧ c = outDims.w ∧ h = 1 ∧ w = outDims.h ∧
      (bn = 1 ∨ dst.nStride = outDims.h * outRowSt) ∧ (w = 1 ∨ dst.cStride = outRowSt)) ∨
    (bn = 1 ∧ c = outDims.w ∧ h = outDims.h ∧ w = outDims.c ∧
      (w = 1 ∨ dst.cStride = outDims.h * outRowSt) ∧ (h = 1 ∨ dst.hStride = outRowSt)) := by
  rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rcases hOutD with ⟨⟨hOc, hOh⟩, hOw⟩; simp [dimAt] at hOc hOh hOw
    by_cases hgt : inDims.c > 1
    · simp [dimAt, dims4DStrideWithRow, hgt] at hDims hDstSt
      exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, hDstSt.1.1, hDstSt.1.2⟩)
    · simp [dimAt, dims4DStrideWithRow, hgt] at hDims hDstSt
      exact Or.inl ⟨by omega, by omega, by omega, by omega, hDstSt.1.2, hDstSt.2⟩
  · rcases hOutD with ⟨⟨hOc, hOh⟩, hOw⟩; simp [dimAt] at hOc hOh hOw
    by_cases hgt : inDims.h > 1
    · simp [dimAt, dims4DStrideWithRow, hgt] at hDims hDstSt
      exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, hDstSt.1.1, hDstSt.1.2⟩)
    · simp [dimAt, dims4DStrideWithRow, hgt] at hDims hDstSt
      exact Or.inl ⟨by omega, by omega, by omega, by omega, hDstSt.1.2, hDstSt.2⟩
  · rcases hOutD with ⟨⟨hOc, hOh⟩, hOw⟩
    simp [dimAt, dims4DStrideWithRow] at hOc hOh hOw hDims hDstSt
    exact Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega, hDstSt.1.2, hDstSt.2⟩)
  · rcases hOutD with ⟨⟨hOc, hOh⟩, hOw⟩
    simp [dimAt, dims4DStrideWithRow] at hOc hOh hOw hDims hDstSt
    exact Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega, hDstSt.1.2, hDstSt.2⟩)

theorem stepTranspose_outWriteStep {info : HwxInfo} {out0 : ValidatedSurface}
    {ws : Array DecodedWrite} {inDims outDims : TensorDims} {perm : Array Nat}
    {expSrc dstReg : MemRegion} {stages : List L2Range} {tid : Nat} {st st' : ProgState}
    (hStep : stepNeView info ws st = .ok st')
    (hVal : validateDagTranspose info out0 ws inDims outDims perm expSrc tid = .ok (dstReg, stages)) :
    OutWriteStep out0 dstReg outDims st st' := by
  unfold validateDagTranspose at hVal
  (try dsimp only [] at hVal); have ⟨hRegOk, hVal⟩ := ex_reqNone_ok hVal; (try dsimp only [] at hVal); have ⟨hPerm, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hOutD, hVal⟩ := ex_guard_ok hVal
  rcases stepNeView_extract_writeNeViewBuf hRegOk hStep with
    ⟨bn, c, h, w, ctrl, dst, stW, val, l2', hD1, hCtrl, hDst, hW, rfl⟩
  (try dsimp only [] at hVal); have ⟨dV, hDV, hVal⟩ := except_bind_ok hVal; rcases dV with ⟨bnV, cV, hV, wV⟩
  have hDEq := ok_eq_of_eq_ok hD1 hDV; cases hDEq
  (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨ctrlV, hCtrlV, hVal⟩ := except_bind_ok hVal
  have hCEq := ok_eq_of_eq_ok hCtrl hCtrlV; subst hCEq
  (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨dstV, hDstV, hVal⟩ := except_bind_ok hVal
  have hDstEq := ok_eq_of_eq_ok hDst hDstV; subst hDstEq
  (try dsimp only [] at hVal); have ⟨hDmaG, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hCanon, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hSrcEq, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hOut0, hVal⟩ := ex_guard_ok hVal
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hPerm hOutD hDmaG
  rcases hPerm with ⟨⟨hPermSz, hPerm0⟩, hPermV⟩
  rcases hDmaG with ⟨⟨⟨_, hDstDma⟩, _⟩, _⟩
  rcases decodeNeViewDims_pos hD1 with ⟨hbnPos, hcPos, hhPos, hwPos⟩
  have hOut0' := out0_addr_of_guard hOut0
  cases hTr : ctrl.transposeCW with
  | false =>
    rw [hTr] at hDst
    have hDstP : neViewDstStridesOk dst bn c h w := (decodeNeViewDstPort_props hDst).1
    rcases hDstP with ⟨hBase64, hRest⟩
    simp only [hDstDma, Bool.false_eq_true, ↓reduceIte] at hRest
    rcases hRest with ⟨_, _, _, _, hAx⟩
    simp only [hTr, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hVal hW
    (try dsimp only [] at hVal); have ⟨_hWpres, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hDims, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hSrcSt, hVal⟩ := ex_guard_ok hVal
    (try dsimp only [] at hVal); have ⟨hDstSt, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨outRowSt, hRowEqP, hVal⟩ := except_bind_ok hVal
    (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; cases hVal
    have hRowEq : surfRow outDims = outRowSt := except_pure_ok hRowEqP
    subst hRowEq
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hDims hDstSt
    rcases hDims with ⟨⟨⟨hBn1, hCc⟩, hHh⟩, hWw⟩
    subst hBn1; subst hCc; subst hHh; subst hWw
    let regP : MemRegion := { target := dst.target, port := { layout := .chw, base := dst.base, chanStride := outDims.h * surfRow outDims, rowStride := surfRow outDims } }
    have hValid : RegionValid regP outDims := regionValid_canonChw dst.target dst.base outDims hBase64 hcPos hhPos hwPos
    have hRowEq : ∀ ch r, ch < outDims.c → r < outDims.h →
        dst.base + 0 * dst.nStride + ch * dst.cStride + r * dst.hStride =
        dst.base + ch * (outDims.h * surfRow outDims) + r * surfRow outDims := by
      intro ch r hch hr
      have h1 : ch * dst.cStride = ch * (outDims.h * surfRow outDims) := by
        rcases hDstSt.1 with hc1 | hcs
        · have : ch = 0 := by omega
          subst this; simp
        · exact congrArg (ch * ·) hcs
      have h2 : r * dst.hStride = r * surfRow outDims := by
        rcases hDstSt.2 with hh1 | hrs
        · have : r = 0 := by omega
          subst this; simp
        · exact congrArg (r * ·) hrs
      simp only [Nat.zero_mul, Nat.add_zero]; rw [h1, h2]
    exact outWriteStep_with_l2 (writeNeViewBuf_outWriteStep_of_rowBij hValid rfl rfl rfl hDstDma rfl
      hOut0' hAx
      (fun ch r hch hr => ⟨0, ch, r, Nat.zero_lt_one, hch, hr, hRowEq ch r hch hr⟩)
      (fun ni oc y hni hoc hy => by
        have hni0 : ni = 0 := by omega
        subst hni0; exact ⟨oc, y, hoc, hy, hRowEq oc y hoc hy⟩)
      hW)
  | true =>
    rw [hTr] at hDst
    have hDstP : neViewDstStridesOk dst bn w h c := (decodeNeViewDstPort_props hDst).1
    rcases hDstP with ⟨hBase64, hRest⟩
    simp only [hDstDma, Bool.false_eq_true, ↓reduceIte] at hRest
    rcases hRest with ⟨_, _, _, _, hAx⟩
    simp only [hTr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hVal hW
    (try dsimp only [] at hVal); have ⟨hNotWpres, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hDims, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hSrcSt, hVal⟩ := ex_guard_ok hVal
    (try dsimp only [] at hVal); have ⟨hRowStOk, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hDstSt, hVal⟩ := ex_guard_ok hVal
    (try dsimp only [] at hVal); have ⟨outRowSt, hRowEqP, hVal⟩ := except_bind_ok hVal
    (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; cases hVal
    have hRowDef := except_pure_ok hRowEqP
    rw [hRowDef] at hRowStOk hDstSt
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      bne_iff_ne, Bool.not_eq_true'] at hNotWpres hDims hRowStOk hDstSt
    have hPermCases := validPerm4_cases hPermSz hPerm0 hPermV
    have hP4 : (perm[1]! = 1 ∧ perm[2]! = 3 ∧ perm[3]! = 2) ∨
        (perm[1]! = 2 ∧ perm[2]! = 3 ∧ perm[3]! = 1) ∨
        (perm[1]! = 3 ∧ perm[2]! = 1 ∧ perm[3]! = 2) ∨
        (perm[1]! = 3 ∧ perm[2]! = 2 ∧ perm[3]! = 1) := by
      rcases hPermCases with hP | hP | hP | hP | hP | hP
      · rw [hP] at hNotWpres; exact absurd rfl hNotWpres.1
      · rw [hP]; exact Or.inl ⟨rfl, rfl, rfl⟩
      · rw [hP] at hNotWpres; exact absurd rfl hNotWpres.1
      · rw [hP]; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · rw [hP]; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      · rw [hP]; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
    have hCases4 := transpose_tmode_cases hP4 hOutD hDims hDstSt
    exact transpose_tmode_finish hDstDma hBase64 hRowStOk hOut0' hAx hW hcPos hhPos hwPos hbnPos hCases4

theorem stepMatmulTr_outWriteStep {info : HwxInfo} {out0 : ValidatedSurface}
    {ws : Array DecodedWrite} {heads rows cols : Nat}
    {expSrc dstReg : MemRegion} {stages : List L2Range} {tid : Nat} {st st' : ProgState}
    (hStep : stepNeView info ws st = .ok st')
    (hVal : validateDagMatmulTr info out0 ws heads rows cols expSrc tid = .ok (dstReg, stages)) :
    OutWriteStep out0 dstReg { c := heads * cols, h := 1, w := rows } st st' := by
  unfold validateDagMatmulTr at hVal
  (try dsimp only [] at hVal); have ⟨hRegOk, hVal⟩ := ex_reqNone_ok hVal
  rcases stepNeView_extract_writeNeViewBuf hRegOk hStep with
    ⟨bn, c, h, w, ctrl, dst, stW, val, l2', hD1, hCtrl, hDst, hW, rfl⟩
  (try dsimp only [] at hVal); have hVal := ex_bind_subst hD1 hVal; (try dsimp only [] at hVal)
  (try dsimp only [] at hVal); have ⟨hDims, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have hVal := ex_bind_subst hCtrl hVal; (try dsimp only [] at hVal)
  (try dsimp only [] at hVal); have ⟨hTrOr1, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have hVal := ex_bind_subst hDst hVal; (try dsimp only [] at hVal)
  (try dsimp only [] at hVal); have ⟨hDmaG, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hCanon, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hSrcEq, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hSrcSt, hVal⟩ := ex_guard_ok hVal
  (try dsimp only [] at hVal); have ⟨hDstSt, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hOut0, hVal⟩ := ex_guard_ok hVal
  (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; cases hVal
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hDims hTrOr1 hDmaG hDstSt
  rcases hDims with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  rcases hDmaG with ⟨⟨⟨_, hDstDma⟩, _⟩, _⟩
  rcases decodeNeViewDims_pos hD1 with ⟨hbnPos, hcPos, _, hwPos⟩
  have hBase64 : dst.base % 64 = 0 := (decodeNeViewDstPort_props hDst).1.1
  let outDims : TensorDims := { c := bn * w, h := 1, w := c }
  let regM : MemRegion := { target := dst.target, port := { layout := .chw, base := dst.base, chanStride := surfRow outDims, rowStride := surfRow outDims } }
  have hOutC : 0 < bn * w := Nat.mul_pos hbnPos hwPos
  have hValid : RegionValid regM outDims := by
    refine ⟨hOutC, Nat.zero_lt_one, hcPos, ?_⟩
    dsimp only [regM, memPortStridesOk]
    exact ⟨hBase64, alignUp64_dvd _, alignUp64_dvd _, alignUp64_ge _, by rw [Nat.one_mul]; exact Nat.le_refl _⟩
  have hOut0' := out0_addr_of_guard hOut0
  have hRow : ∀ hi ci, hi < bn → ci < w →
      dst.base + hi * dst.nStride + ci * dst.cStride + 0 * dst.hStride =
      dst.base + (hi * w + ci) * surfRow outDims + 0 * surfRow outDims := by
    intro hi ci hhi hci
    have h1 : ci * dst.cStride = ci * surfRow outDims := by
      rcases hDstSt.1 with hw1 | hcs
      · have : ci = 0 := by omega
        subst this; simp
      · exact congrArg (ci * ·) hcs
    have h2 : hi * dst.nStride = hi * (w * surfRow outDims) := by
      rcases hDstSt.2 with hb1 | hns
      · have : hi = 0 := by omega
        subst this; simp
      · exact congrArg (hi * ·) hns
    simp only [Nat.zero_mul, Nat.add_zero]; rw [h1, h2, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have ⟨hAx', hW'⟩ :
      (let (da, sa, db, sb, dc, sc) := dst.orderedAxes bn w 1
       neViewAxisOrderOk (alignUp (2 * c) 64) da sa db sb dc sc = true) ∧
      ∃ val', st.writeNeViewBuf dst bn w 1 c val' = .ok stW := by
    cases hTr : ctrl.transposeCW with
    | true =>
      rw [hTr] at hDst
      have hDstP : neViewDstStridesOk dst bn w 1 c := (decodeNeViewDstPort_props hDst).1
      rcases hDstP with ⟨_, hRest⟩
      simp only [hDstDma, Bool.false_eq_true, ↓reduceIte] at hRest
      exact ⟨hRest.2.2.2.2, _, by simpa [hTr] using hW⟩
    | false =>
      simp only [hTr, Bool.false_eq_true, false_or] at hTrOr1
      rcases hTrOr1 with ⟨hc1, hw1⟩
      rw [hTr] at hDst
      have hDstP : neViewDstStridesOk dst bn c 1 w := (decodeNeViewDstPort_props hDst).1
      rcases hDstP with ⟨_, hRest⟩
      simp only [hDstDma, Bool.false_eq_true, ↓reduceIte] at hRest
      have hRest' := hRest.2.2.2.2
      rw [hc1, hw1] at hRest'
      have hW1 : st.writeNeViewBuf dst bn c 1 w val = .ok stW := by simpa [hTr] using hW
      rw [hc1, hw1] at hW1
      exact ⟨by simpa [hc1, hw1] using hRest', val, by simpa [hc1, hw1] using hW1⟩
  rcases hW' with ⟨val', hW'⟩
  exact outWriteStep_with_l2 (writeNeViewBuf_outWriteStep_of_rowBij hValid rfl rfl rfl hDstDma rfl
    hOut0' hAx'
    (fun ch r hch hr => by
      dsimp only [outDims] at hch hr
      have hr0 : r = 0 := by omega
      subst hr0
      have hhi : ch / w < bn := Nat.div_lt_of_lt_mul (Nat.mul_comm bn w ▸ hch)
      have hci : ch % w < w := Nat.mod_lt ch hwPos
      have hdiv : ch / w * w + ch % w = ch := by rw [Nat.mul_comm]; exact Nat.div_add_mod ch w
      refine ⟨ch / w, ch % w, 0, hhi, hci, Nat.zero_lt_one, ?_⟩
      have hrEq := hRow (ch / w) (ch % w) hhi hci
      rw [hdiv] at hrEq; exact hrEq)
    (fun ni oc y hni hoc hy => by
      have hy0 : y = 0 := by omega
      subst hy0
      have hch : ni * w + oc < bn * w := mul_add_lt_mul hni hoc
      exact ⟨ni * w + oc, 0, hch, Nat.zero_lt_one, hRow ni oc hni hoc⟩)
    hW')

-- ============================================================================
-- 2. `stepNeMatmul` Extractors (Single-Slice & Multi-Slice)
-- ============================================================================

private theorem stepNeMatmul_raw_extract {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks taskId heads m k n m0 totalM : Nat} {ws : Array DecodedWrite}
    {scaleBits : UInt16} {aReg bReg : MemRegion} {dst : NeMatmulDstPort}
    {stages : List L2Range} {st st' : ProgState}
    (hStep : stepNeMatmul info totalTasks taskId ws st = .ok st')
    (hVal : validateDagNeMatmulRaw info out0 totalTasks taskId ws heads m k n m0 totalM scaleBits aReg bReg = .ok (dst, stages)) :
    0 < heads ∧ 0 < m ∧ 0 < k ∧ 0 < n ∧
    neMatmulDstStridesOk dst heads m n ∧
    (∀ addr sp, dst.target = .outputSurf addr sp → addr = out0.sect.addr) ∧
    ∃ stW val l2',
      st.writeNeMatmulBuf dst heads m n val = .ok stW ∧
      st' = { stW with l2 := l2' } := by
  unfold validateDagNeMatmulRaw at hVal
  (try dsimp only [] at hVal); have ⟨hRegOk, hVal⟩ := ex_reqNone_ok hVal; (try dsimp only [] at hVal); have ⟨hRelocOk, hVal⟩ := ex_reqNone_ok hVal
  (try dsimp only [] at hVal); have ⟨d1, hD1, hVal⟩ := except_bind_ok hVal; rcases d1 with ⟨db, dm, dk, dn⟩
  (try dsimp only [] at hVal); have ⟨hDims, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hSc, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal
  (try dsimp only [] at hVal); have ⟨src, _hSrc, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨dstV, hDstV, hVal⟩ := except_bind_ok hVal
  (try dsimp only [] at hVal); have ⟨_hA1, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hA2, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hA3, hVal⟩ := ex_guard_ok hVal
  have ⟨hOut0, hDstEq⟩ :
      (match dstV.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true) = true ∧ dstV = dst := by
    cases hsL2 : src.isL2 with
    | true =>
      simp only [hsL2, ↓reduceIte] at hVal
      (try dsimp only [] at hVal); have ⟨_hB, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hO, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; cases hVal
      exact ⟨hO, rfl⟩
    | false =>
      simp only [hsL2, Bool.false_eq_true, ↓reduceIte] at hVal
      (try dsimp only [] at hVal); have ⟨_hB1, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hB2, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hB3, hVal⟩ := ex_guard_ok hVal
      (try dsimp only [] at hVal); have ⟨hO, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; cases hVal
      exact ⟨hO, rfl⟩
  subst hDstEq
  simp only [Bool.and_eq_true, beq_iff_eq] at hDims
  rcases hDims with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  unfold stepNeMatmul at hStep
  rw [hRegOk] at hStep; dsimp only at hStep
  rw [hRelocOk] at hStep; dsimp only at hStep
  (try dsimp only [] at hStep); have hStep := ex_bind_subst hD1 hStep; (try dsimp only [] at hStep)
  (try dsimp only [] at hStep); have ⟨_, _, hStep⟩ := except_bind_ok hStep; (try dsimp only [] at hStep); have hStep := ex_src2_ok hStep; (try dsimp only [] at hStep); have ⟨_, _, hStep⟩ := except_bind_ok hStep; (try dsimp only [] at hStep); have ⟨_, _, hStep⟩ := except_bind_ok hStep
  (try dsimp only [] at hStep); have hStep := ex_bind_subst hDstV hStep; (try dsimp only [] at hStep)
  (try dsimp only [] at hStep); have ⟨_, _, hStep⟩ := except_bind_ok hStep; (try dsimp only [] at hStep); have ⟨_, _, hStep⟩ := except_bind_ok hStep; (try dsimp only [] at hStep); have ⟨_, _, hStep⟩ := except_bind_ok hStep; (try dsimp only [] at hStep); have ⟨_, _, hStep⟩ := except_bind_ok hStep; (try dsimp only [] at hStep); have ⟨_, _, hStep⟩ := except_bind_ok hStep; (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep
  (try dsimp only [] at hStep); have ⟨_, _, hStep⟩ := except_bind_ok hStep; (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep; (try dsimp only [] at hStep); have ⟨stW, hW, hStep⟩ := except_bind_ok hStep; cases hStep
  rcases decodeNeMatmulDims_pos hD1 with ⟨hbP, hmP, hkP, hnP⟩
  exact ⟨hbP, hmP, hkP, hnP, (decodeNeMatmulDstPort_props hDstV).1,
    out0_addr_of_guard hOut0, stW, _, _, hW, rfl⟩

theorem stepNeMatmulSingle_outWriteStep {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks taskId heads m k n : Nat} {ws : Array DecodedWrite}
    {scaleBits : UInt16} {aReg bReg dstReg : MemRegion} {stages : List L2Range}
    {st st' : ProgState}
    (hStep : stepNeMatmul info totalTasks taskId ws st = .ok st')
    (hVal : validateDagNeMatmulSingle info out0 totalTasks taskId ws heads m k n scaleBits aReg bReg = .ok (dstReg, stages)) :
    OutWriteStep out0 dstReg { c := heads * m, h := 1, w := n } st st' := by
  unfold validateDagNeMatmulSingle at hVal
  (try dsimp only [] at hVal); have ⟨pRaw, hRaw, hVal⟩ := except_bind_ok hVal; rcases pRaw with ⟨dst, stg⟩
  rcases stepNeMatmul_raw_extract hStep hRaw with
    ⟨hbP, hmP, _, hnP, ⟨hBase64, hMode⟩, hOut0, stW, val, l2', hW, rfl⟩
  cases hL2 : dst.isL2 with
  | true =>
    simp only [hL2, ↓reduceIte] at hVal hMode; cases hVal
    rcases hMode with ⟨hTgtL2, hmEq, _⟩
    let l2Reg : MemRegion := { target := .l2, port := { layout := .hcw, base := dst.base, chanStride := dst.mStride, rowStride := heads * m * dst.mStride } }
    have hValReg : RegionValid l2Reg { c := heads * m, h := 1, w := n } := by
      refine ⟨Nat.mul_pos hbP hmP, Nat.zero_lt_one, hnP, ?_⟩
      dsimp only [l2Reg, memPortStridesOk]
      have h16 : dst.mStride % 16 = 0 := by
        rw [hmEq]; have := alignUp8_dvd_dag n; omega
      have h2n : 2 * n ≤ dst.mStride := by
        rw [hmEq]; exact Nat.mul_le_mul_left 2 (alignUp8_ge_dag n)
      exact ⟨hBase64, h16, by rw [Nat.mul_mod, h16]; simp, h2n, Nat.le_refl _⟩
    refine outWriteStep_with_l2 ⟨hValReg, ?_, ?_⟩
    · intro _; unfold ProgState.writeNeMatmulBuf at hW; rw [hTgtL2] at hW; cases hW; rfl
    · intro sp ht; cases ht
  | false =>
    simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hVal hMode
    (try dsimp only [] at hVal); have ⟨hStEq, hVal⟩ := ex_guard_ok hVal; cases hVal
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hStEq
    rcases hMode with ⟨_, hmGe, _, hnGe, _⟩
    let outDims : TensorDims := { c := heads * m, h := 1, w := n }
    let rowBN := surfRow outDims
    let dmaReg : MemRegion := { target := dst.target, port := { layout := .chw, base := dst.base, chanStride := rowBN, rowStride := rowBN } }
    have hValReg : RegionValid dmaReg outDims := by
      refine ⟨Nat.mul_pos hbP hmP, Nat.zero_lt_one, hnP, ?_⟩
      dsimp only [dmaReg, memPortStridesOk, rowBN, surfRow, outDims]
      exact ⟨hBase64, alignUp64_dvd _, alignUp64_dvd _, alignUp64_ge _, by rw [Nat.one_mul]; exact Nat.le_refl _⟩
    have hSlice := neMatmul_dma_slice_props (parentBase := dst.base) (m0 := 0) (totalM := m)
      hL2 hbP hmP hnP (by omega) (by simp) hStEq.1 hStEq.2 hmGe hnGe
    refine outWriteStep_with_l2 ⟨hValReg, ?_, ?_⟩
    · intro hNe
      unfold ProgState.writeNeMatmulBuf at hW
      cases ht : dst.target with
      | inputSurf _ _ => rw [ht] at hW; cases hW
      | l2 => rw [ht] at hW; cases hW; rfl
      | scratch _ => rw [ht] at hW; cases hW; rfl
      | outputSurf addr sp => exact absurd (hOut0 addr sp ht ▸ ht) (hNe sp)
    · intro sp ht
      dsimp only at ht
      refine ⟨rfl, fun y hy => ?_⟩
      unfold ProgState.writeNeMatmulBuf at hW
      rw [ht, hy] at hW
      have hany : (#[(out0, y)] : Array (ValidatedSurface × Surface UInt16)).any
          (fun q => q.1.sect.addr == out0.sect.addr) = true := by simp
      simp only [hany, ↓reduceIte, Except.ok.injEq] at hW
      have hstW : stW.outputs = #[(out0, writeNeMatmulDstRegion y dst heads m n (dst.extent heads m n) val)] := by
        rw [← hW]; simp
      refine ⟨_, hstW, ?_, ?_⟩
      · intro ch r xb hch hr hxbLo hxbHi hxbEv
        dsimp only at hch hr hxbLo hxbHi
        have hr0 : r = 0 := by omega
        subst hr0
        have hbi : ch / m < heads := Nat.div_lt_of_lt_mul (Nat.mul_comm heads m ▸ hch)
        have hmi : ch % m < m := Nat.mod_lt ch hmP
        have hdiv : ch / m * m + ch % m = ch := by rw [Nat.mul_comm]; exact Nat.div_add_mod ch m
        have h1 := hSlice.1 (ch / m) (ch % m) xb hbi hmi hxbLo hxbHi
        simp only [Nat.zero_add, hdiv] at h1
        have hOffEq : dst.base + ch * rowBN + 0 * rowBN + xb = dst.base + ch * alignUp (2 * n) 64 + xb := by
          simp [rowBN, surfRow, outDims]
        have hbEv : (dst.base + ch * rowBN + 0 * rowBN + xb) % 2 = 0 := by
          have : (ch * rowBN) % 2 = 0 := by
            rw [Nat.mul_mod, show rowBN % 2 = 0 from mod2_of_mod64 (alignUp64_dvd _)]; simp
          omega
        rw [hOffEq] at hbEv ⊢
        exact writeNeMatmulDstRegion_pad_none y hbEv h1.1 h1.2 val
      · intro b hbEv hCoord
        have hPCoord : dst.coordOf heads m n b = none := by
          cases hEq : dst.coordOf heads m n b with
          | none => rfl
          | some q =>
            exfalso
            rcases hSlice.2 b (by rw [hEq]; simp) with ⟨bi, r, x, hbi, hr, hx, hbEq⟩
            simp only [Nat.zero_add] at hbEq
            have hch : bi * m + r < heads * m := mul_add_lt_mul hbi hr
            have hOff := memPort_coordOf_offset hValReg.2.2.2 hch Nat.zero_lt_one hx
            have hOffEq : dmaReg.port.offset (bi * m + r) 0 x = b := by
              unfold MemPort.offset; simp [dmaReg, hbEq, rowBN, surfRow, outDims]
            rw [hOffEq, hCoord] at hOff; cases hOff
        exact writeNeMatmulDstRegion_coordOf_none y hbEv hPCoord val

/-- Multi-slice `.neMatmul` slice cleanliness: writes clean padding on rows `[m0, m0 + mi)` of
    `parentReg` and preserves `none` at every non-slice byte. -/
theorem stepNeMatmul_slice_clean {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks taskId heads mi k n m0 totalM parentBase : Nat} {ws : Array DecodedWrite}
    {scaleBits : UInt16} {aReg bReg : MemRegion} {parentTgt : MemTarget}
    {dst : NeMatmulDstPort} {stages : List L2Range} {st st' : ProgState}
    (hStep : stepNeMatmul info totalTasks taskId ws st = .ok st')
    (hVal : validateDagNeMatmulRaw info out0 totalTasks taskId ws heads mi k n m0 totalM scaleBits aReg bReg = .ok (dst, stages))
    (hm0 : m0 + mi ≤ totalM)
    (hDma : dst.isL2 = false) (hTgt : dst.target = parentTgt)
    (hBase : dst.base = parentBase + m0 * alignUp (2 * n) 64)
    (hBase64 : parentBase % 64 = 0)
    (hmSt : mi = 1 ∨ dst.mStride = alignUp (2 * n) 64)
    (hnSt : heads = 1 ∨ dst.nStride = totalM * alignUp (2 * n) 64) :
    0 < heads ∧ 0 < mi ∧ 0 < n ∧
    ((∀ sp, parentTgt ≠ .outputSurf out0.sect.addr sp) → st'.outputs = st.outputs) ∧
    (∀ sp, parentTgt = .outputSurf out0.sect.addr sp → ∀ y, st.outputs = #[(out0, y)] →
      ∃ y', st'.outputs = #[(out0, y')] ∧
        (∀ bi r xb, bi < heads → r < mi → 2 * n ≤ xb → xb < alignUp (2 * n) 64 → xb % 2 = 0 →
          y'.getD ((parentBase + (bi * totalM + (m0 + r)) * alignUp (2 * n) 64 + xb) / 2) none = none) ∧
        (∀ b, b % 2 = 0 →
          (∀ bi r x, bi < heads → r < mi → x < n →
            b ≠ parentBase + (bi * totalM + (m0 + r)) * alignUp (2 * n) 64 + 2 * x) →
          y'.getD (b / 2) none = none ∨ y'.getD (b / 2) none = y.getD (b / 2) none)) := by
  rcases stepNeMatmul_raw_extract hStep hVal with
    ⟨hbP, hmP, _, hnP, ⟨_, hMode⟩, hOut0, stW, val, l2', hW, rfl⟩
  simp only [hDma, Bool.false_eq_true, ↓reduceIte] at hMode
  rcases hMode with ⟨_, hmGe, _, hnGe, _⟩
  have hSlice := neMatmul_dma_slice_props hDma hbP hmP hnP hm0 hBase hmSt hnSt hmGe hnGe
  refine ⟨hbP, hmP, hnP, ?_, ?_⟩
  · intro hNe
    unfold ProgState.writeNeMatmulBuf at hW
    rw [hTgt] at hW
    cases ht : parentTgt with
    | inputSurf _ _ => rw [ht] at hW; cases hW
    | l2 => rw [ht] at hW; cases hW; rfl
    | scratch _ => rw [ht] at hW; cases hW; rfl
    | outputSurf addr sp =>
      have ha := hOut0 addr sp (hTgt.trans ht)
      exact absurd (ha ▸ ht) (hNe sp)
  · intro sp hPt y hy
    unfold ProgState.writeNeMatmulBuf at hW
    rw [hTgt, hPt, hy] at hW
    have hany : (#[(out0, y)] : Array (ValidatedSurface × Surface UInt16)).any
        (fun q => q.1.sect.addr == out0.sect.addr) = true := by simp
    simp only [hany, ↓reduceIte, Except.ok.injEq] at hW
    have hstW : stW.outputs = #[(out0, writeNeMatmulDstRegion y dst heads mi n (dst.extent heads mi n) val)] := by
      rw [← hW]; simp
    refine ⟨_, hstW, ?_, ?_⟩
    · intro bi r xb hbi hr hxbLo hxbHi hxbEv
      have h1 := hSlice.1 bi r xb hbi hr hxbLo hxbHi
      have hbEv : (parentBase + (bi * totalM + (m0 + r)) * alignUp (2 * n) 64 + xb) % 2 = 0 := by
        have : ((bi * totalM + (m0 + r)) * alignUp (2 * n) 64) % 2 = 0 := by
          rw [Nat.mul_mod, show alignUp (2 * n) 64 % 2 = 0 from mod2_of_mod64 (alignUp64_dvd _)]; simp
        omega
      exact writeNeMatmulDstRegion_pad_none y hbEv h1.1 h1.2 val
    · intro b hbEv hNotIn
      have hPCoord : dst.coordOf heads mi n b = none := by
        cases hEq : dst.coordOf heads mi n b with
        | none => rfl
        | some q =>
          exfalso
          rcases hSlice.2 b (by rw [hEq]; simp) with ⟨bi, r, x, hbi, hr, hx, hbEq⟩
          exact hNotIn bi r x hbi hr hx hbEq
      exact writeNeMatmulDstRegion_coordOf_none y hbEv hPCoord val

-- ============================================================================
-- 3. Unified Task-Level Wrappers (`stepTask` + Validators)
-- ============================================================================

private theorem stepTask_neAct_extract {hwx : ByteArray} {info : HwxInfo}
    {totalTasks taskId : Nat} {task : DecodedTask} {st st' : ProgState}
    (hCls : classifyTask task = .neAct)
    (hStep : stepTask hwx info totalTasks taskId task st = .ok st') :
    ∃ noShift relu lut neScaleVal,
      (do let dwW ← reg task.writes regDwGroups "dwGroups"; decodeFieldChecked dwGroupsLayout dwW "perGroupIn") = .ok 1 ∧
      (do let neO ← reg task.writes regNeOp "neOp"; decodeFieldChecked neActOpLayout neO "noShift") = .ok noShift ∧
      (do let neO ← reg task.writes regNeOp "neOp"; decodeFieldChecked neActOpLayout neO "relu") = .ok relu ∧
      (do let neO ← reg task.writes regNeOp "neOp"; decodeFieldChecked neActOpLayout neO "lut") = .ok lut ∧
      (do let neS ← reg task.writes regNeScale "neScale"; decodeFieldChecked neScaleLayout neS "val") = .ok neScaleVal ∧
      ((lut = 0 ∧ relu = 0 ∧ stepOneSrc info task.writes neActRegs true neNorm st = .ok st') ∨
       (lut = 0 ∧ relu = 1 ∧ stepOneSrc info task.writes neActRegs true neRelu st = .ok st') ∨
       (lut = 1 ∧ relu = 0 ∧ noShift = 1 ∧ ∃ f, stepOneSrc info task.writes neActLutRegs true f st = .ok st') ∨
       (lut = 1 ∧ relu = 0 ∧ noShift ≠ 1 ∧ ∃ f, stepOneSrc info task.writes neActLutShiftRegs true f st = .ok st')) := by
  unfold stepTask at hStep
  (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep; rw [hCls] at hStep; dsimp only at hStep
  (try dsimp only [] at hStep); have ⟨dwW, hDw, hStep⟩ := except_bind_ok hStep; (try dsimp only [] at hStep); have ⟨pgi, hPgi, hStep⟩ := except_bind_ok hStep; obtain ⟨hPgi1, hStep⟩ := except_ite_throw_ok hStep
  (try dsimp only [] at hStep); have ⟨_, _, hStep⟩ := except_bind_ok hStep; (try dsimp only [] at hStep); have ⟨_, _, hStep⟩ := except_bind_ok hStep; (try dsimp only [] at hStep); have ⟨_, _, hStep⟩ := except_bind_ok hStep; (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep; (try dsimp only [] at hStep); have ⟨_, _, hStep⟩ := except_bind_ok hStep; (try dsimp only [] at hStep); have ⟨_, _, hStep⟩ := except_bind_ok hStep; (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep
  (try dsimp only [] at hStep); have ⟨neO, hNeO, hStep⟩ := except_bind_ok hStep; (try dsimp only [] at hStep); have ⟨noSh, hNoSh, hStep⟩ := except_bind_ok hStep; (try dsimp only [] at hStep); have ⟨relu, hRelu, hStep⟩ := except_bind_ok hStep; (try dsimp only [] at hStep); have ⟨lut, hLut, hStep⟩ := except_bind_ok hStep
  (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep
  (try dsimp only [] at hStep); have ⟨neS, hNeS, hStep⟩ := except_bind_ok hStep; (try dsimp only [] at hStep); have ⟨scV, hScV, hStep⟩ := except_bind_ok hStep
  have hPgiEq : pgi = 1 := by simp only [bne_eq_false_iff_eq] at hPgi1; exact hPgi1
  refine ⟨noSh, relu, lut, scV, by rw [hDw]; exact hPgiEq ▸ hPgi, by rw [hNeO]; exact hNoSh,
    by rw [hNeO]; exact hRelu, by rw [hNeO]; exact hLut, by rw [hNeS]; exact hScV, ?_⟩
  cases h1 : (lut == 0 && relu == 0) with
  | true =>
    simp only [h1, ↓reduceIte] at hStep
    (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep; (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact Or.inl ⟨h1.1, h1.2, hStep⟩
  | false =>
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hStep
    cases h2 : (lut == 0 && relu == 1) with
    | true =>
      simp only [h2, ↓reduceIte] at hStep
      (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep; (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      exact Or.inr (Or.inl ⟨h2.1, h2.2, hStep⟩)
    | false =>
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at hStep
      cases h3 : (lut == 1 && relu == 0) with
      | true =>
        simp only [h3, ↓reduceIte] at hStep
        (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep; (try dsimp only [] at hStep); have ⟨tbl, _hTbl, hStep⟩ := except_bind_ok hStep
        simp only [Bool.and_eq_true, beq_iff_eq] at h3
        cases h4 : (noSh == 1) with
        | true =>
          simp only [h4, ↓reduceIte] at hStep
          exact Or.inr (Or.inr (Or.inl ⟨h3.1, h3.2, beq_iff_eq.mp h4, _, hStep⟩))
        | false =>
          simp only [h4, Bool.false_eq_true, ↓reduceIte] at hStep
          (try dsimp only [] at hStep); have ⟨_, _, hStep⟩ := except_bind_ok hStep; (try dsimp only [] at hStep); have ⟨_, _, hStep⟩ := except_bind_ok hStep; (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep; (try dsimp only [] at hStep); have ⟨_, _, hStep⟩ := except_bind_ok hStep; (try dsimp only [] at hStep); have ⟨_, _, hStep⟩ := except_bind_ok hStep; (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep
          have hNe1 : noSh ≠ 1 := fun heq => by subst heq; cases h4
          exact Or.inr (Or.inr (Or.inr ⟨h3.1, h3.2, hNe1, _, hStep⟩))
      | false =>
        simp only [h3, Bool.false_eq_true, ↓reduceIte, unsupported] at hStep; cases hStep

private theorem stepNeActBody_outWriteStep {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks taskId : Nat} {task : DecodedTask} {dims : TensorDims} {srcReg dst : MemRegion}
    {stages : List L2Range} {st st' : ProgState} {neO noV relV lutV : UInt32}
    (hStep : stepTask hwx info totalTasks taskId task st = .ok st')
    (hCls : (classifyTask task == .neAct) = true)
    (hNeO : reg task.writes regNeOp "neOp" = .ok neO)
    (hNoV : decodeFieldChecked neActOpLayout neO "noShift" = .ok noV)
    (hRelV : decodeFieldChecked neActOpLayout neO "relu" = .ok relV)
    (hLutV : decodeFieldChecked neActOpLayout neO "lut" = .ok lutV)
    (hCases :
      (lutV = 0 ∧ validateDagOneSrc info out0 task.writes neActRegs true dims srcReg taskId = .ok (dst, stages)) ∨
      (lutV = 1 ∧ noV = 1 ∧ validateDagOneSrc info out0 task.writes neActLutRegs true dims srcReg taskId = .ok (dst, stages)) ∨
      (lutV = 1 ∧ noV = 0 ∧ validateDagOneSrc info out0 task.writes neActLutShiftRegs true dims srcReg taskId = .ok (dst, stages))) :
    OutWriteStep out0 dst dims st st' := by
  rcases stepTask_neAct_extract (taskKind_eq_of_beq hCls) hStep with
    ⟨noS, reluS, lutS, _, _, hNoS, hReluS, hLutS, _, hDisj⟩
  have hNoEq : noV = noS := ok_eq_of_eq_ok hNoV (by rw [hNeO] at hNoS; exact hNoS)
  have hRelEq : relV = reluS := ok_eq_of_eq_ok hRelV (by rw [hNeO] at hReluS; exact hReluS)
  have hLutEq : lutV = lutS := ok_eq_of_eq_ok hLutV (by rw [hNeO] at hLutS; exact hLutS)
  subst hNoEq; subst hRelEq; subst hLutEq
  rcases hCases with ⟨hL0, hOneV⟩ | ⟨hL1, hNS1, hOneV⟩ | ⟨hL1, hNS0, hOneV⟩
  · rcases hDisj with ⟨_, _, hOne⟩ | ⟨_, _, hOne⟩ | ⟨hL, _, _, _, _⟩ | ⟨hL, _, _, _, _⟩
    · exact stepOneSrc_outWriteStep hOne hOneV
    · exact stepOneSrc_outWriteStep hOne hOneV
    · rw [hL0] at hL; cases hL
    · rw [hL0] at hL; cases hL
  · rcases hDisj with ⟨hL0, _, _⟩ | ⟨hL0, _, _⟩ | ⟨_, _, _, _, hOne⟩ | ⟨_, _, hNe1, _, _⟩
    · rw [hL1] at hL0; cases hL0
    · rw [hL1] at hL0; cases hL0
    · exact stepOneSrc_outWriteStep hOne hOneV
    · exact absurd hNS1 hNe1
  · rcases hDisj with ⟨hL0, _, _⟩ | ⟨hL0, _, _⟩ | ⟨_, _, hN1, _, _⟩ | ⟨_, _, _, _, hOne⟩
    · rw [hL1] at hL0; cases hL0
    · rw [hL1] at hL0; cases hL0
    · rw [hNS0] at hN1; cases hN1
    · exact stepOneSrc_outWriteStep hOne hOneV

theorem stepTask_validateDagViewCopy {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks taskId : Nat} {task : DecodedTask} {dims : TensorDims} {expSrc dst : MemRegion}
    {stages : List L2Range} {st st' : ProgState}
    (hStep : stepTask hwx info totalTasks taskId task st = .ok st')
    (hVal : validateDagViewCopy info out0 task dims expSrc taskId = .ok (dst, stages)) :
    OutWriteStep out0 dst dims st st' := by
  unfold validateDagViewCopy at hVal
  (try dsimp only [] at hVal); have ⟨_hNd, hVal⟩ := ex_guard_ok hVal
  cases hCls : classifyTask task with
  | neView =>
    simp only [hCls, show (TaskKind.neView == .neView) = true by decide, ↓reduceIte] at hVal
    unfold stepTask at hStep; (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep; rw [hCls] at hStep
    exact stepNeViewCopy_outWriteStep hStep hVal
  | neAct =>
    simp only [hCls, show (TaskKind.neAct == .neView) = false by decide, Bool.false_eq_true, ↓reduceIte] at hVal
    (try dsimp only [] at hVal); have ⟨_hAct, hVal⟩ := ex_guard_ok hVal
    rcases stepTask_neAct_extract hCls hStep with ⟨_, _, lutS, _, _, _, _, hLutS, _, hDisj⟩
    (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_h1, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_h2, hVal⟩ := ex_guard_ok hVal
    (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_h3, hVal⟩ := ex_guard_ok hVal
    (try dsimp only [] at hVal); have ⟨neO, hNeO, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨lutV, hLutV, hVal⟩ := except_bind_ok hVal
    (try dsimp only [] at hVal); have ⟨hOp, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hSc, hVal⟩ := ex_guard_ok hVal
    simp only [Bool.and_eq_true, beq_iff_eq] at hOp
    have hLutEq : lutV = lutS := ok_eq_of_eq_ok hLutV (by rw [hNeO] at hLutS; exact hLutS)
    subst hLutEq
    rcases hDisj with ⟨_, _, hOne⟩ | ⟨_, _, hOne⟩ | ⟨hL1, _, _, _, _⟩ | ⟨hL1, _, _, _, _⟩
    · exact stepOneSrc_outWriteStep hOne hVal
    · exact stepOneSrc_outWriteStep hOne hVal
    · rw [hOp.1.2] at hL1; cases hL1
    · rw [hOp.1.2] at hL1; cases hL1
  | peOp | neConv | pePool | nePool | peReduce | neChannelReduce | neMatmul | unknown =>
    simp only [hCls] at hVal; (try dsimp only [] at hVal); have ⟨hc, hVal⟩ := ex_guard_ok hVal; cases hc

theorem stepTask_validateDagNodeTask {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks taskId : Nat} {nd : DagAneNode} {task : DecodedTask} {loc : LiveLocMap}
    {dst : MemRegion} {stages : List L2Range} {st st' : ProgState}
    (hStep : stepTask hwx info totalTasks taskId task st = .ok st')
    (hVal : validateDagNodeTask hwx info out0 totalTasks taskId nd task loc = .ok (dst, stages)) :
    OutWriteStep out0 dst nd.outDims st st' := by
  unfold validateDagNodeTask at hVal
  cases nd with
  | unary inId outId dims op =>
    dsimp only [DagAneNode.outDims]
    (try dsimp only [] at hVal); have ⟨pSrc, _hSrc, hVal⟩ := except_bind_ok hVal; rcases pSrc with ⟨srcReg, srcD, srcNorm⟩; (try dsimp only [] at hVal); have ⟨_hD, hVal⟩ := ex_guard_ok hVal
    cases op with
    | peAbs =>
      have ⟨hCls, hVal⟩ := ex_guard_ok hVal; have ⟨pcW, hPc, hVal⟩ := except_bind_ok hVal
      have ⟨mode, hMode, hVal⟩ := except_bind_ok hVal; have ⟨hM1, hVal⟩ := ex_guard_ok hVal
      have ⟨wOp, hOp, hVal⟩ := except_bind_ok hVal; have ⟨hAbs, hVal⟩ := ex_guard_ok hVal
      exact stepPeAbs_outWriteStep hStep (taskKind_eq_of_beq hCls) hPc hMode hM1 (Vane.Proofs.requireSome_ok_dag hOp) hAbs hVal
    | peSquare =>
      have ⟨hCls, hVal⟩ := ex_guard_ok hVal; have ⟨pcW, hPc, hVal⟩ := except_bind_ok hVal
      have ⟨mode, hMode, hVal⟩ := except_bind_ok hVal; have ⟨hM1, hVal⟩ := ex_guard_ok hVal
      have ⟨wOp, hOp, hVal⟩ := except_bind_ok hVal; have ⟨hSq, hVal⟩ := ex_guard_ok hVal
      exact stepPeSquare_outWriteStep hStep (taskKind_eq_of_beq hCls) hPc hMode hM1 (Vane.Proofs.requireSome_ok_dag hOp) hSq hVal
    | peChain inS bi sc =>
      have ⟨hCls, hVal⟩ := ex_guard_ok hVal; have ⟨pcW, hPc, hVal⟩ := except_bind_ok hVal
      have ⟨mode, hMode, hVal⟩ := except_bind_ok hVal; have ⟨hM1, hVal⟩ := ex_guard_ok hVal
      have ⟨hFind, hVal⟩ := ex_reqNone_ok hVal; have ⟨_, hVal⟩ := ex_guard_ok hVal
      have ⟨_, _, hVal⟩ := except_bind_ok hVal; have ⟨_, _, hVal⟩ := except_bind_ok hVal; have ⟨_, _, hVal⟩ := except_bind_ok hVal
      exact stepPeChain_outWriteStep hStep (taskKind_eq_of_beq hCls) hPc hMode hM1 hFind hVal
    | neAct actOp =>
      cases hCond : (actOp == .copy && classifyTask task == .neView) with
      | true =>
        simp only [hCond, ↓reduceIte] at hVal; simp only [Bool.and_eq_true] at hCond
        unfold stepTask at hStep; have ⟨_, hStep⟩ := except_ite_throw_ok hStep; rw [taskKind_eq_of_beq hCond.2] at hStep
        exact stepNeViewCopy_outWriteStep hStep hVal
      | false =>
        simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hVal
        have ⟨hCls, hVal⟩ := ex_guard_ok hVal
        have ⟨_, _, hVal⟩ := except_bind_ok hVal; have ⟨_, _, hVal⟩ := except_bind_ok hVal; have ⟨_, hVal⟩ := ex_guard_ok hVal
        have ⟨_, _, hVal⟩ := except_bind_ok hVal; have ⟨_, _, hVal⟩ := except_bind_ok hVal; have ⟨_, _, hVal⟩ := except_bind_ok hVal
        have ⟨_, hVal⟩ := ex_guard_ok hVal; have ⟨_, _, hVal⟩ := except_bind_ok hVal; have ⟨_, _, hVal⟩ := except_bind_ok hVal
        have ⟨_, hVal⟩ := ex_guard_ok hVal; have ⟨neO, hNeO, hVal⟩ := except_bind_ok hVal
        have ⟨noV, hNoV, hVal⟩ := except_bind_ok hVal; have ⟨relV, hRelV, hVal⟩ := except_bind_ok hVal
        have ⟨lutV, hLutV, hVal⟩ := except_bind_ok hVal; have ⟨_, _, hVal⟩ := except_bind_ok hVal; have ⟨_, _, hVal⟩ := except_bind_ok hVal
        refine stepNeActBody_outWriteStep (srcReg := srcReg) (stages := stages) hStep hCls hNeO hNoV hRelV hLutV ?_
        cases hCfg : Vane.Backend.ValidateNeAct.expectedLutConfig? actOp with
        | none =>
          rw [hCfg] at hVal; dsimp only at hVal
          have ⟨hOp, hVal⟩ := ex_guard_ok hVal; have ⟨_, hVal⟩ := ex_guard_ok hVal
          simp only [Bool.and_eq_true, beq_iff_eq] at hOp; exact Or.inl ⟨hOp.1.2, hVal⟩
        | some cfg =>
          rcases cfg with ⟨_, _, shift?⟩; rw [hCfg] at hVal; dsimp only at hVal
          have ⟨hLR, hVal⟩ := ex_guard_ok hVal; have ⟨_, hVal⟩ := ex_guard_ok hVal
          have ⟨_, _, hVal⟩ := except_bind_ok hVal; have ⟨_, hVal⟩ := ex_guard_ok hVal
          simp only [Bool.and_eq_true, beq_iff_eq] at hLR
          cases shift? with
          | none =>
            dsimp only at hVal; have ⟨hNS, hVal⟩ := ex_guard_ok hVal
            exact Or.inr (Or.inl ⟨hLR.1, beq_iff_eq.mp hNS, hVal⟩)
          | some _ =>
            dsimp only at hVal; have ⟨hNS, hVal⟩ := ex_guard_ok hVal
            have ⟨_, _, hVal⟩ := except_bind_ok hVal; have ⟨_, _, hVal⟩ := except_bind_ok hVal
            have ⟨_, hVal⟩ := ex_guard_ok hVal; have ⟨_, _, hVal⟩ := except_bind_ok hVal
            have ⟨_, _, hVal⟩ := except_bind_ok hVal; have ⟨_, hVal⟩ := ex_guard_ok hVal
            exact Or.inr (Or.inr ⟨hLR.1, beq_iff_eq.mp hNS, hVal⟩)
  | binary xId zId outId xDims zDims outDims binOp rev =>
    (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hD, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hCls, hVal⟩ := ex_guard_ok hVal
    (try dsimp only [] at hVal); have ⟨pcW, hPc, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨mode, hMode, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨hM2, hVal⟩ := ex_guard_ok hVal
    unfold stepTask at hStep; (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep; rw [taskKind_eq_of_beq hCls] at hStep; dsimp only at hStep
    (try dsimp only [] at hStep); have hStep := ex_bind_subst hPc hStep; (try dsimp only [] at hStep); (try dsimp only [] at hStep); have hStep := ex_bind_subst hMode hStep; (try dsimp only [] at hStep)
    rw [beq_iff_eq.mp hM2] at hStep; simp only [beq_self_eq_true, ↓reduceIte] at hStep
    exact stepTwoSrc_outWriteStep hStep hVal
  | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
    (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hD, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hCls, hVal⟩ := ex_guard_ok hVal
    unfold stepTask at hStep; (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep; rw [taskKind_eq_of_beq hCls] at hStep
    exact stepNeConv_outWriteStep hStep hVal
  | neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act =>
    (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hD, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hCls, hVal⟩ := ex_guard_ok hVal
    unfold stepTask at hStep; (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep; rw [taskKind_eq_of_beq hCls] at hStep
    exact stepNeConvQuant_outWriteStep hStep hVal
  | pePool inId outId inDims outDims kh kw sy sx pt pl kind =>
    (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hD, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hCls, hVal⟩ := ex_guard_ok hVal
    unfold stepTask at hStep; (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep; rw [taskKind_eq_of_beq hCls] at hStep
    exact stepPePool_outWriteStep hStep hVal
  | nePool inId outId inDims outDims kh kw sy sx pt pl kind =>
    (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hD, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hCls, hVal⟩ := ex_guard_ok hVal
    unfold stepTask at hStep; (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep; rw [taskKind_eq_of_beq hCls] at hStep
    exact stepNePool_outWriteStep hStep hVal
  | peReduce inId outId inDims outDims rc rh kind =>
    (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hD, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hCls, hVal⟩ := ex_guard_ok hVal
    unfold stepTask at hStep; (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep; rw [taskKind_eq_of_beq hCls] at hStep
    exact stepPeReduce_outWriteStep hStep hVal
  | neChannelReduce inId outId inDims outDims kind =>
    (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hD, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hCls, hVal⟩ := ex_guard_ok hVal
    unfold stepTask at hStep; (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep; rw [taskKind_eq_of_beq hCls] at hStep
    exact stepNeChannelReduce_outWriteStep hStep hVal
  | reshape inId outId inDims outDims applyNorm =>
    (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hD, hVal⟩ := ex_guard_ok hVal
    cases applyNorm with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hVal; (try dsimp only [] at hVal); have ⟨hCls, hVal⟩ := ex_guard_ok hVal
      unfold stepTask at hStep; (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep; rw [taskKind_eq_of_beq hCls] at hStep
      exact stepReshape_outWriteStep hStep hVal
    | false =>
      simp only [Bool.not_false, ↓reduceIte] at hVal; (try dsimp only [] at hVal); have ⟨_hN, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hCls, hVal⟩ := ex_guard_ok hVal
      unfold stepTask at hStep; (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep; rw [taskKind_eq_of_beq hCls] at hStep
      exact stepReshape_outWriteStep hStep hVal
  | transpose inId outId inDims outDims perm =>
    (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hD, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hN, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hCls, hVal⟩ := ex_guard_ok hVal
    unfold stepTask at hStep; (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep; rw [taskKind_eq_of_beq hCls] at hStep
    exact stepTranspose_outWriteStep hStep hVal
  | matmulTr inId outId heads rows cols =>
    (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hD, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hCls, hVal⟩ := ex_guard_ok hVal
    unfold stepTask at hStep; (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep; rw [taskKind_eq_of_beq hCls] at hStep
    exact stepMatmulTr_outWriteStep hStep hVal
  | neMatmul aId bId outId heads m k n m0 totalM scaleBits =>
    (try dsimp only [] at hVal); have ⟨_hSingle, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hD, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hCls, hVal⟩ := ex_guard_ok hVal
    unfold stepTask at hStep; (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep; rw [taskKind_eq_of_beq hCls] at hStep
    exact stepNeMatmulSingle_outWriteStep hStep hVal
  | constAnchor inId outId inDims =>
    (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hD, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hCls, hVal⟩ := ex_guard_ok hVal
    unfold stepTask at hStep; (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep; rw [taskKind_eq_of_beq hCls] at hStep
    exact stepNeViewCopy_outWriteStep hStep hVal
  | slice4D inId outId inDims outDims c0 h0 w0 cStep hStep' =>
    (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hD, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hN, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hL, hVal⟩ := ex_guard_ok hVal
    (try dsimp only [] at hVal); have ⟨_hT, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hC, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hCls, hVal⟩ := ex_guard_ok hVal
    unfold stepTask at hStep; (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep; rw [taskKind_eq_of_beq hCls] at hStep
    exact stepNeViewCopy_outWriteStep hStep hVal
  | _ => cases hVal

theorem stepTask_validateStripNodeTask {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {inMap : StripInputMap} {hFull wFull totalTasks taskId : Nat}
    {nd : DagAneNode} {task : DecodedTask} {outLo outHi inLo inHi : Nat}
    {stripLoc : StripLiveLocMap} {dst : MemRegion} {stages : List L2Range}
    {st st' : ProgState}
    (hStep : stepTask hwx info totalTasks taskId task st = .ok st')
    (hVal : validateStripNodeTask hwx info out0 inMap hFull wFull totalTasks taskId
      nd task outLo outHi inLo inHi stripLoc = .ok (dst, stages)) :
    OutWriteStep out0 dst { nd.outDims with h := outHi - outLo } st st' := by
  unfold validateStripNodeTask at hVal
  (try dsimp only [] at hVal); have ⟨_hO, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hI, hVal⟩ := ex_guard_ok hVal
  cases nd with
  | unary inId outId dims op =>
    dsimp only [DagAneNode.outDims]
    (try dsimp only [] at hVal); have ⟨_hD, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨srcReg, _hSrc, hVal⟩ := except_bind_ok hVal
    cases op with
    | peAbs =>
      have ⟨hCls, hVal⟩ := ex_guard_ok hVal; have ⟨pcW, hPc, hVal⟩ := except_bind_ok hVal
      have ⟨mode, hMode, hVal⟩ := except_bind_ok hVal; have ⟨hM1, hVal⟩ := ex_guard_ok hVal
      have ⟨wOp, hOp, hVal⟩ := except_bind_ok hVal; have ⟨hAbs, hVal⟩ := ex_guard_ok hVal
      exact stepPeAbs_outWriteStep hStep (taskKind_eq_of_beq hCls) hPc hMode hM1 (Vane.Proofs.requireSome_ok_dag hOp) hAbs hVal
    | peSquare =>
      have ⟨hCls, hVal⟩ := ex_guard_ok hVal; have ⟨pcW, hPc, hVal⟩ := except_bind_ok hVal
      have ⟨mode, hMode, hVal⟩ := except_bind_ok hVal; have ⟨hM1, hVal⟩ := ex_guard_ok hVal
      have ⟨wOp, hOp, hVal⟩ := except_bind_ok hVal; have ⟨hSq, hVal⟩ := ex_guard_ok hVal
      exact stepPeSquare_outWriteStep hStep (taskKind_eq_of_beq hCls) hPc hMode hM1 (Vane.Proofs.requireSome_ok_dag hOp) hSq hVal
    | peChain inS bi sc =>
      have ⟨hCls, hVal⟩ := ex_guard_ok hVal; have ⟨pcW, hPc, hVal⟩ := except_bind_ok hVal
      have ⟨mode, hMode, hVal⟩ := except_bind_ok hVal; have ⟨hM1, hVal⟩ := ex_guard_ok hVal
      have ⟨hFind, hVal⟩ := ex_reqNone_ok hVal; have ⟨_, hVal⟩ := ex_guard_ok hVal
      have ⟨_, _, hVal⟩ := except_bind_ok hVal; have ⟨_, _, hVal⟩ := except_bind_ok hVal; have ⟨_, _, hVal⟩ := except_bind_ok hVal
      exact stepPeChain_outWriteStep hStep (taskKind_eq_of_beq hCls) hPc hMode hM1 hFind hVal
    | neAct actOp =>
      cases hCond : (actOp == .copy && classifyTask task == .neView) with
      | true =>
        simp only [hCond, ↓reduceIte] at hVal; simp only [Bool.and_eq_true] at hCond
        unfold stepTask at hStep; have ⟨_, hStep⟩ := except_ite_throw_ok hStep; rw [taskKind_eq_of_beq hCond.2] at hStep
        exact stepNeViewCopy_outWriteStep hStep hVal
      | false =>
        simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hVal
        have ⟨hCls, hVal⟩ := ex_guard_ok hVal
        have ⟨_, _, hVal⟩ := except_bind_ok hVal; have ⟨_, _, hVal⟩ := except_bind_ok hVal; have ⟨_, hVal⟩ := ex_guard_ok hVal
        have ⟨_, _, hVal⟩ := except_bind_ok hVal; have ⟨_, _, hVal⟩ := except_bind_ok hVal; have ⟨_, _, hVal⟩ := except_bind_ok hVal
        have ⟨_, hVal⟩ := ex_guard_ok hVal; have ⟨_, _, hVal⟩ := except_bind_ok hVal; have ⟨_, _, hVal⟩ := except_bind_ok hVal
        have ⟨_, hVal⟩ := ex_guard_ok hVal; have ⟨neO, hNeO, hVal⟩ := except_bind_ok hVal
        have ⟨noV, hNoV, hVal⟩ := except_bind_ok hVal; have ⟨relV, hRelV, hVal⟩ := except_bind_ok hVal
        have ⟨lutV, hLutV, hVal⟩ := except_bind_ok hVal; have ⟨_, _, hVal⟩ := except_bind_ok hVal; have ⟨_, _, hVal⟩ := except_bind_ok hVal
        refine stepNeActBody_outWriteStep (srcReg := srcReg) (stages := stages) hStep hCls hNeO hNoV hRelV hLutV ?_
        cases hCfg : Vane.Backend.ValidateNeAct.expectedLutConfig? actOp with
        | none =>
          rw [hCfg] at hVal; dsimp only at hVal
          have ⟨hOp, hVal⟩ := ex_guard_ok hVal; have ⟨_, hVal⟩ := ex_guard_ok hVal
          simp only [Bool.and_eq_true, beq_iff_eq] at hOp; exact Or.inl ⟨hOp.1.2, hVal⟩
        | some cfg =>
          rcases cfg with ⟨_, _, shift?⟩; rw [hCfg] at hVal; dsimp only at hVal
          have ⟨hLR, hVal⟩ := ex_guard_ok hVal; have ⟨_, hVal⟩ := ex_guard_ok hVal
          have ⟨_, _, hVal⟩ := except_bind_ok hVal; have ⟨_, hVal⟩ := ex_guard_ok hVal
          simp only [Bool.and_eq_true, beq_iff_eq] at hLR
          cases shift? with
          | none =>
            dsimp only at hVal; have ⟨hNS, hVal⟩ := ex_guard_ok hVal
            exact Or.inr (Or.inl ⟨hLR.1, beq_iff_eq.mp hNS, hVal⟩)
          | some _ =>
            dsimp only at hVal; have ⟨hNS, hVal⟩ := ex_guard_ok hVal
            have ⟨_, _, hVal⟩ := except_bind_ok hVal; have ⟨_, _, hVal⟩ := except_bind_ok hVal
            have ⟨_, hVal⟩ := ex_guard_ok hVal; have ⟨_, _, hVal⟩ := except_bind_ok hVal
            have ⟨_, _, hVal⟩ := except_bind_ok hVal; have ⟨_, hVal⟩ := ex_guard_ok hVal
            exact Or.inr (Or.inr ⟨hLR.1, beq_iff_eq.mp hNS, hVal⟩)
  | binary xId zId outId xDims zDims outDims binOp rev =>
    (try dsimp only [] at hVal); have ⟨_hD, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨hCls, hVal⟩ := ex_guard_ok hVal
    (try dsimp only [] at hVal); have ⟨pcW, hPc, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨mode, hMode, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨hM2, hVal⟩ := ex_guard_ok hVal
    unfold stepTask at hStep; (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep; rw [taskKind_eq_of_beq hCls] at hStep; dsimp only at hStep
    (try dsimp only [] at hStep); have hStep := ex_bind_subst hPc hStep; (try dsimp only [] at hStep); (try dsimp only [] at hStep); have hStep := ex_bind_subst hMode hStep; (try dsimp only [] at hStep)
    rw [beq_iff_eq.mp hM2] at hStep; simp only [beq_self_eq_true, ↓reduceIte] at hStep
    exact stepTwoSrc_outWriteStep hStep hVal
  | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
    (try dsimp only [] at hVal); have ⟨_h1, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_h2, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_h3, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨hCls, hVal⟩ := ex_guard_ok hVal
    unfold stepTask at hStep; (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep; rw [taskKind_eq_of_beq hCls] at hStep
    exact stepNeConv_outWriteStep hStep hVal
  | neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act =>
    (try dsimp only [] at hVal); have ⟨_h1, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_h2, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_h3, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨hCls, hVal⟩ := ex_guard_ok hVal
    unfold stepTask at hStep; (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep; rw [taskKind_eq_of_beq hCls] at hStep
    exact stepNeConvQuant_outWriteStep hStep hVal
  | _ => cases hVal

theorem stepTask_validate2DStripNodeTask {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {inMap : Strip2DInputMap} {hFull wFull inX0 inX1 x0 x1 totalTasks taskId : Nat}
    {isCroppedOut : Bool} {nd : DagAneNode} {task : DecodedTask} {outLo outHi inLo inHi : Nat}
    {loc : Strip2DLiveLocMap} {dst : MemRegion} {stages : List L2Range} {cLo cHi : Nat}
    {st st' : ProgState}
    (hStep : stepTask hwx info totalTasks taskId task st = .ok st')
    (hVal : validate2DStripNodeTask hwx info out0 inMap hFull wFull inX0 inX1 x0 x1 totalTasks taskId
      isCroppedOut nd task outLo outHi inLo inHi loc = .ok (dst, stages, cLo, cHi)) :
    OutWriteStep out0 dst { nd.outDims with h := outHi - outLo, w := if isCroppedOut then x1 - x0 else inX1 - inX0 } st st' := by
  unfold validate2DStripNodeTask at hVal
  (try dsimp only [] at hVal); have ⟨_hO, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_hI, hVal⟩ := ex_guard_ok hVal
  cases nd with
  | unary inId outId dims op =>
    dsimp only [DagAneNode.outDims]
    (try dsimp only [] at hVal); have ⟨_hD, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨pSrc, _hSrc, hVal⟩ := except_bind_ok hVal; rcases pSrc with ⟨srcReg, cL, cH⟩
    (try dsimp only [] at hVal); have ⟨p, hU, hVal⟩ := except_bind_ok hVal; cases hVal
    unfold validate2DStripUnaryOp at hU
    cases op with
    | peAbs =>
      have ⟨hCls, hU⟩ := ex_guard_ok hU; have ⟨pcW, hPc, hU⟩ := except_bind_ok hU
      have ⟨mode, hMode, hU⟩ := except_bind_ok hU; have ⟨hM1, hU⟩ := ex_guard_ok hU
      have ⟨wOp, hOp, hU⟩ := except_bind_ok hU; have ⟨hAbs, hU⟩ := ex_guard_ok hU
      exact stepPeAbs_outWriteStep hStep (taskKind_eq_of_beq hCls) hPc hMode hM1 (Vane.Proofs.requireSome_ok_dag hOp) hAbs hU
    | peSquare =>
      have ⟨hCls, hU⟩ := ex_guard_ok hU; have ⟨pcW, hPc, hU⟩ := except_bind_ok hU
      have ⟨mode, hMode, hU⟩ := except_bind_ok hU; have ⟨hM1, hU⟩ := ex_guard_ok hU
      have ⟨wOp, hOp, hU⟩ := except_bind_ok hU; have ⟨hSq, hU⟩ := ex_guard_ok hU
      exact stepPeSquare_outWriteStep hStep (taskKind_eq_of_beq hCls) hPc hMode hM1 (Vane.Proofs.requireSome_ok_dag hOp) hSq hU
    | peChain inS bi sc =>
      have ⟨hCls, hU⟩ := ex_guard_ok hU; have ⟨pcW, hPc, hU⟩ := except_bind_ok hU
      have ⟨mode, hMode, hU⟩ := except_bind_ok hU; have ⟨hM1, hU⟩ := ex_guard_ok hU
      have ⟨hFind, hU⟩ := ex_reqNone_ok hU; have ⟨_, hU⟩ := ex_guard_ok hU
      have ⟨_, _, hU⟩ := except_bind_ok hU; have ⟨_, _, hU⟩ := except_bind_ok hU; have ⟨_, _, hU⟩ := except_bind_ok hU
      exact stepPeChain_outWriteStep hStep (taskKind_eq_of_beq hCls) hPc hMode hM1 hFind hU
    | neAct actOp =>
      cases hCond : (actOp == .copy && classifyTask task == .neView) with
      | true =>
        simp only [hCond, ↓reduceIte] at hU; simp only [Bool.and_eq_true] at hCond
        unfold stepTask at hStep; have ⟨_, hStep⟩ := except_ite_throw_ok hStep; rw [taskKind_eq_of_beq hCond.2] at hStep
        exact stepNeViewCopy_outWriteStep hStep hU
      | false =>
        simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hU
        have ⟨hCls, hU⟩ := ex_guard_ok hU
        have ⟨_, _, hU⟩ := except_bind_ok hU; have ⟨_, _, hU⟩ := except_bind_ok hU; have ⟨_, hU⟩ := ex_guard_ok hU
        have ⟨_, _, hU⟩ := except_bind_ok hU; have ⟨_, _, hU⟩ := except_bind_ok hU; have ⟨_, _, hU⟩ := except_bind_ok hU
        have ⟨_, hU⟩ := ex_guard_ok hU; have ⟨_, _, hU⟩ := except_bind_ok hU; have ⟨_, _, hU⟩ := except_bind_ok hU
        have ⟨_, hU⟩ := ex_guard_ok hU; have ⟨neO, hNeO, hU⟩ := except_bind_ok hU
        have ⟨noV, hNoV, hU⟩ := except_bind_ok hU; have ⟨relV, hRelV, hU⟩ := except_bind_ok hU
        have ⟨lutV, hLutV, hU⟩ := except_bind_ok hU; have ⟨_, _, hU⟩ := except_bind_ok hU; have ⟨_, _, hU⟩ := except_bind_ok hU
        refine stepNeActBody_outWriteStep (srcReg := srcReg) (stages := p.2) hStep hCls hNeO hNoV hRelV hLutV ?_
        cases hCfg : Vane.Backend.ValidateNeAct.expectedLutConfig? actOp with
        | none =>
          rw [hCfg] at hU; dsimp only at hU
          have ⟨hOp, hU⟩ := ex_guard_ok hU; have ⟨_, hU⟩ := ex_guard_ok hU
          simp only [Bool.and_eq_true, beq_iff_eq] at hOp; exact Or.inl ⟨hOp.1.2, hU⟩
        | some cfg =>
          rcases cfg with ⟨_, _, shift?⟩; rw [hCfg] at hU; dsimp only at hU
          have ⟨hLR, hU⟩ := ex_guard_ok hU; have ⟨_, hU⟩ := ex_guard_ok hU
          have ⟨_, _, hU⟩ := except_bind_ok hU; have ⟨_, hU⟩ := ex_guard_ok hU
          simp only [Bool.and_eq_true, beq_iff_eq] at hLR
          cases shift? with
          | none =>
            dsimp only at hU; have ⟨hNS, hU⟩ := ex_guard_ok hU
            exact Or.inr (Or.inl ⟨hLR.1, beq_iff_eq.mp hNS, hU⟩)
          | some _ =>
            dsimp only at hU; have ⟨hNS, hU⟩ := ex_guard_ok hU
            have ⟨_, _, hU⟩ := except_bind_ok hU; have ⟨_, _, hU⟩ := except_bind_ok hU
            have ⟨_, hU⟩ := ex_guard_ok hU; have ⟨_, _, hU⟩ := except_bind_ok hU
            have ⟨_, _, hU⟩ := except_bind_ok hU; have ⟨_, hU⟩ := ex_guard_ok hU
            exact Or.inr (Or.inr ⟨hLR.1, beq_iff_eq.mp hNS, hU⟩)
  | binary xId zId outId xDims zDims outDims binOp rev =>
    (try dsimp only [] at hVal); have ⟨_hD, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨_hC, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨hCls, hVal⟩ := ex_guard_ok hVal
    (try dsimp only [] at hVal); have ⟨pcW, hPc, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨mode, hMode, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨hM2, hVal⟩ := ex_guard_ok hVal
    (try dsimp only [] at hVal); have ⟨p, hTwo, hVal⟩ := except_bind_ok hVal; cases hVal
    unfold stepTask at hStep; (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep; rw [taskKind_eq_of_beq hCls] at hStep; dsimp only at hStep
    (try dsimp only [] at hStep); have hStep := ex_bind_subst hPc hStep; (try dsimp only [] at hStep); (try dsimp only [] at hStep); have hStep := ex_bind_subst hMode hStep; (try dsimp only [] at hStep)
    rw [beq_iff_eq.mp hM2] at hStep; simp only [beq_self_eq_true, ↓reduceIte] at hStep
    exact stepTwoSrc_outWriteStep hStep hTwo
  | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
    (try dsimp only [] at hVal); have ⟨_h1, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_h2, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_h3, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨hCls, hVal⟩ := ex_guard_ok hVal
    (try dsimp only [] at hVal); have ⟨p, hConv, hVal⟩ := except_bind_ok hVal
    have hDstEq : p = (dst, stages) := by
      split at hVal
      · (try dsimp only [] at hVal); have ⟨_hC, hVal⟩ := ex_guard_ok hVal; cases hVal; rfl
      · cases hVal; rfl
    subst hDstEq
    unfold stepTask at hStep; (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep; rw [taskKind_eq_of_beq hCls] at hStep
    exact stepNeConv_outWriteStep hStep hConv
  | neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act =>
    (try dsimp only [] at hVal); have ⟨_h1, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_h2, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_h3, hVal⟩ := ex_guard_ok hVal; (try dsimp only [] at hVal); have ⟨_, _, hVal⟩ := except_bind_ok hVal; (try dsimp only [] at hVal); have ⟨hCls, hVal⟩ := ex_guard_ok hVal
    (try dsimp only [] at hVal); have ⟨p, hConv, hVal⟩ := except_bind_ok hVal
    have hDstEq : p = (dst, stages) := by
      split at hVal
      · (try dsimp only [] at hVal); have ⟨_hC, hVal⟩ := ex_guard_ok hVal; cases hVal; rfl
      · cases hVal; rfl
    subst hDstEq
    unfold stepTask at hStep; (try dsimp only [] at hStep); have ⟨_, hStep⟩ := except_ite_throw_ok hStep; rw [taskKind_eq_of_beq hCls] at hStep
    exact stepNeConvQuant_outWriteStep hStep hConv
  | _ => cases hVal

end Vane.Proofs.Elf.OutputPadding
