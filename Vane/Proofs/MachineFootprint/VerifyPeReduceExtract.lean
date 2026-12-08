module

public import Vane.Spec.MachineMicroOp
import all Vane.Verify
import Vane.Proofs.MachineFootprint.Common
import Vane.Proofs.MachineFootprint.VerifyCommon
import Vane.Proofs.ProofHelpers

public section

/-!
# PE Reduce Verifier/Decoder Extraction Helpers

Extraction lemmas used exclusively by `VerifyPeReduce`.
-/

namespace Vane.Proofs

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.MachineMicroOp
open Vane.Proofs

theorem ex_ite_infer_cond {α : Type} {c b : Bool} {t e : Except String α} {r : α}
    (h : (if c = true then t else e) = .ok r)
    (hc : c = b) :
    c = b ∧ (if b = true then t else e) = .ok r :=
  ⟨hc, by rw [← hc]; exact h⟩

theorem decodePeReduceDims_extract {ws : Array DecodedWrite}
    {sN sC sH sD w : Nat}
    (hOk : decodePeReduceDims ws = .ok (sN, sC, sH, sD, w)) :
    ∃ wWin winU wHin hinU wCin wDin dinU wBatchN batchNU,
      ws.find? (fun x => x.byteAddr == regWin) = some wWin ∧
      decodeFieldChecked (dim16Layout "Win") wWin.value "val" = .ok winU ∧ w = winU.toNat ∧
      ws.find? (fun x => x.byteAddr == regHin) = some wHin ∧
      decodeFieldChecked (dim16Layout "Hin") wHin.value "val" = .ok hinU ∧ sH = hinU.toNat ∧
      ws.find? (fun x => x.byteAddr == regCin) = some wCin ∧ sC = wCin.value.toNat ∧
      ws.find? (fun x => x.byteAddr == regDin) = some wDin ∧
      decodeFieldChecked (dim16Layout "Din") wDin.value "val" = .ok dinU ∧ sD = dinU.toNat ∧
      ws.find? (fun x => x.byteAddr == regBatchN) = some wBatchN ∧
      decodeFieldChecked (dim16Layout "BatchN") wBatchN.value "val" = .ok batchNU ∧ sN = batchNU.toNat := by
  unfold decodePeReduceDims at hOk
  obtain ⟨vW, winU, vH, hinU, vC, vD, hW, hWin, hH, hHin, hC, hD, hOk⟩ := ProofHelpers.except_bind_6 hOk
  obtain ⟨dinU, vN, batchNU, _, _, _, hDin, hN, hBatchN, _, _, _, hOk⟩ := ProofHelpers.except_bind_6 hOk
  obtain ⟨_, _, _, _, _, _, _, _, hOk⟩ := ProofHelpers.except_bind_4 hOk
  have ⟨_, _, hOk⟩ := ProofHelpers.except_ite_throw_2 hOk
  cases hOk
  obtain ⟨wWin, hfWin, rfl⟩ := reg_eq_find hW
  obtain ⟨wHin, hfHin, rfl⟩ := reg_eq_find hH
  obtain ⟨wCin, hfCin, rfl⟩ := reg_eq_find hC
  obtain ⟨wDin, hfDin, rfl⟩ := reg_eq_find hD
  obtain ⟨wBatchN, hfBatchN, rfl⟩ := reg_eq_find hN
  exact ⟨wWin, winU, wHin, hinU, wCin, wDin, dinU, wBatchN, batchNU,
    hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl, hfDin, hDin, rfl, hfBatchN, hBatchN, rfl⟩

private theorem decode_peRed_axis_stride_elim {ws : Array DecodedWrite}
    {ext addr sv : Nat} {nm e2 : String} {check : UInt32 → Except String Nat}
    (hChk : ∀ v, check v = .ok sv → sv = v.toNat)
    (hA : (if ext > 1 then reg ws addr nm >>= check
      else
        if (ws.find? (fun x => x.byteAddr == addr)).isSome then .error e2 else pure 0) = .ok sv) :
    (ext > 1 → ∃ wx, ws.find? (fun x => x.byteAddr == addr) = some wx ∧ sv = wx.value.toNat) ∧
    (ext ≤ 1 → sv = 0) := by
  by_cases hgt : ext > 1
  · simp only [hgt, ↓reduceIte] at hA
    obtain ⟨v, hv, hC⟩ := ex_bind_mf hA
    obtain ⟨wx, hfw, rfl⟩ := reg_eq_find hv
    exact ⟨fun _ => ⟨wx, hfw, hChk _ hC⟩, fun hle => absurd hgt (Nat.not_lt.mpr hle)⟩
  · simp only [hgt, ↓reduceIte] at hA
    split at hA
    · cases hA
    · cases hA; exact ⟨fun h => absurd h hgt, fun _ => rfl⟩

private theorem decode_peRed_dst_stride_jp {α : Type} {ws : Array DecodedWrite} {ext addr : Nat}
    {nm : String} {cGt : UInt32 → Bool} {eGt : UInt32 → String} {eLe : String}
    {jp : Nat → Except String α} {r : α}
    (h : (if ext > 1 then
        reg ws addr nm >>= fun v =>
          if cGt v = true then Except.error (eGt v) >>= jp else pure v.toNat >>= jp
      else
        if (ws.find? (fun (x : DecodedWrite) => x.byteAddr == addr)).isSome = true then
          Except.error eLe >>= jp
        else pure 0 >>= jp) = .ok r) :
    ∃ sv,
      (ext > 1 → ∃ wx, ws.find? (fun x => x.byteAddr == addr) = some wx ∧ sv = wx.value.toNat) ∧
      (ext ≤ 1 → sv = 0) ∧ jp sv = .ok r := by
  by_cases hgt : ext > 1 <;> simp only [hgt, ↓reduceIte] at h
  · obtain ⟨v, hv, hC⟩ := ex_bind_mf h
    obtain ⟨wx, hfw, rfl⟩ := reg_eq_find hv
    split at hC
    · cases hC
    · obtain ⟨sv, hP, hJ⟩ := ex_bind_mf hC; cases hP
      exact ⟨wx.value.toNat, fun _ => ⟨wx, hfw, rfl⟩, fun hle => absurd hgt (Nat.not_lt.mpr hle), hJ⟩
  · split at h
    · cases h
    · obtain ⟨sv, hP, hJ⟩ := ex_bind_mf h; cases hP
      exact ⟨0, fun h => absurd h hgt, fun _ => rfl, hJ⟩

theorem decodePeRedSrcPort_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {sN sC sH sD w : Nat} {p : PeRedSrcPort}
    (hOk : decodePeRedSrcPort info ws sN sC sH sD w = .ok p) :
    ∃ cfgW mode,
      ws.find? (fun x => x.byteAddr == regSrc1Cfg) = some cfgW ∧
      decodeFieldChecked (portCfgMultiLayout "src1Cfg") cfgW.value "mode" = .ok mode ∧
      (mode = portModeL2 →
        p.target = .l2 ∧ p.isL2 = true ∧
        ∃ wB, ws.find? (fun x => x.byteAddr == regSrc1Base) = some wB ∧ p.base = wB.value.toNat ∧
        (sC > 1 → ∃ wC, ws.find? (fun x => x.byteAddr == regSrc1ChanStride) = some wC ∧ p.cStride = wC.value.toNat) ∧
        (sC ≤ 1 → p.cStride = 0) ∧
        (sH > 1 → ∃ wH, ws.find? (fun x => x.byteAddr == regSrc1RowStride) = some wH ∧ p.hStride = wH.value.toNat) ∧
        (sH ≤ 1 → p.hStride = 0) ∧
        (sD > 1 → ∃ wD, ws.find? (fun x => x.byteAddr == regSrc1RowBytesA) = some wD ∧ p.dStride = wD.value.toNat) ∧
        (sD ≤ 1 → p.dStride = 0) ∧
        (sN > 1 → ∃ wN, ws.find? (fun x => x.byteAddr == regSrc1RowBytesB) = some wN ∧ p.nStride = wN.value.toNat) ∧
        (sN ≤ 1 → p.nStride = 0)) ∧
      (mode ≠ portModeL2 →
        mode = portModeDma ∧ p.target ≠ .l2 ∧ p.isL2 = false ∧
        (sH > 1 → ∃ wH, ws.find? (fun x => x.byteAddr == regSrc1DmaRowStride) = some wH ∧ p.hStride = wH.value.toNat) ∧
        (sH ≤ 1 → p.hStride = 0) ∧
        (sC > 1 → ∃ wC, ws.find? (fun x => x.byteAddr == regSrc1DmaPlaneStride) = some wC ∧ p.cStride = wC.value.toNat) ∧
        (sC ≤ 1 → p.cStride = 0) ∧
        (sD > 1 → ∃ wD, ws.find? (fun x => x.byteAddr == regSrc1DmaDStride) = some wD ∧ p.dStride = wD.value.toNat) ∧
        (sD ≤ 1 → p.dStride = 0) ∧
        (sN > 1 → ∃ wN, ws.find? (fun x => x.byteAddr == regSrc1DmaNStride) = some wN ∧ p.nStride = wN.value.toNat) ∧
        (sN ≤ 1 → p.nStride = 0) ∧
        ∃ wLo wHi slot tgt,
          ws.find? (fun x => x.byteAddr == regSrc1BaseLo) = some wLo ∧
          ws.find? (fun x => x.byteAddr == regSrc1BaseHi) = some wHi ∧
          wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
          resolveBarTarget info slot = .ok tgt ∧
          p.base = (wHi.value.toNat <<< 32) ||| wLo.value.toNat ∧
          match tgt with
          | .surface s => p.target = .inputSurf s.sect.addr s.span.toNat
          | .scratch sc => p.target = .scratch sc.size.toNat
          | _ => False) := by
  unfold decodePeRedSrcPort at hOk
  obtain ⟨cfgVal, mode, _, hCfg, hMode, _, hOk⟩ := ProofHelpers.except_bind_3 hOk
  obtain ⟨cfgW, hfCfg, rfl⟩ := reg_eq_find hCfg
  have ⟨_, hOk⟩ := ex_ite_err hOk
  refine ⟨cfgW, mode, hfCfg, hMode, ?_, ?_⟩
  · intro hL2; subst hL2
    simp only [BEq.refl, ↓reduceIte] at hOk
    obtain ⟨bV, hB, hOk⟩ := ex_bind_mf hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    obtain ⟨cS, hS, dS, nS, hCS, hHS, hDS, hNS, hOk⟩ := ProofHelpers.except_bind_4 hOk
    have ⟨_, hOk⟩ := ex_ite_prop_err hOk
    cases hOk
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    have hC := decode_peRed_axis_stride_elim (fun _ h => by split at h; cases h; cases h; rfl) hCS
    have hH := decode_peRed_axis_stride_elim (fun _ h => by split at h; cases h; cases h; rfl) hHS
    have hD := decode_peRed_axis_stride_elim (fun _ h => by split at h; cases h; cases h; rfl) hDS
    have hN := decode_peRed_axis_stride_elim (fun _ h => by split at h; cases h; cases h; rfl) hNS
    exact ⟨rfl, rfl, wB, hfB, rfl, hC.1, hC.2, hH.1, hH.2, hD.1, hD.2, hN.1, hN.2⟩
  · intro hNe
    have hL2F : (mode == portModeL2) = false := beq_eq_false_iff_ne.mpr hNe
    simp only [hL2F, Bool.false_eq_true, ↓reduceIte] at hOk
    by_cases hDma : mode = portModeDma
    · subst hDma
      simp only [BEq.refl, ↓reduceIte] at hOk
      obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
      have ⟨_, hOk⟩ := ex_ite_err hOk
      obtain ⟨wLo, wHi, slot, hfLo, hfHi, hSLo, hOk⟩ := dmaBasePair_match_ok hOk
      have ⟨hSHiNe, _, hOk⟩ := ProofHelpers.except_ite_throw_2 hOk
      have hSHi : wHi.barSlot = some slot := bne_eq_false_iff_eq.mp hSHiNe
      obtain ⟨hS, cS, dS, nS, tgt, hHS, hCS, hDS, hNS, hRes, hOk⟩ := ProofHelpers.except_bind_5 hOk
      have hH := decode_peRed_axis_stride_elim (fun _ h => by split at h; cases h; cases h; rfl) hHS
      have hC := decode_peRed_axis_stride_elim (fun _ h => by split at h; cases h; cases h; rfl) hCS
      have hD := decode_peRed_axis_stride_elim (fun _ h => by split at h; cases h; cases h; rfl) hDS
      have hN := decode_peRed_axis_stride_elim (fun _ h => by split at h; cases h; cases h; rfl) hNS
      obtain ⟨mt, hEq, hNeL2, hTgtMatch⟩ :=
        dmaBarTarget_surfaceOrScratch_ok (isOutput := false)
          (P := fun mt => p = { target := mt, base := (wHi.value.toNat <<< 32) ||| wLo.value.toNat, nStride := nS, cStride := cS, hStride := hS, dStride := dS, isL2 := false }) hOk
          (fun _ h => by have ⟨_, h⟩ := ex_ite_err h; have ⟨_, h⟩ := ex_ite_prop_err h; cases h; rfl)
          (fun _ h => by have ⟨_, h⟩ := ex_ite_err h; have ⟨_, h⟩ := ex_ite_prop_err h; cases h; rfl)
      rw [hEq]
      exact ⟨rfl, hNeL2, rfl, hH.1, hH.2, hC.1, hC.2, hD.1, hD.2, hN.1, hN.2,
        wLo, wHi, slot, tgt, hfLo, hfHi, hSLo, hSHi, hRes, rfl, hTgtMatch⟩
    · have hDmaF : (mode == portModeDma) = false := beq_eq_false_iff_ne.mpr hDma
      simp [hDmaF, unsupported] at hOk

theorem decodePeRedDstPort_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {sN sC : Nat} {p : PeRedDstPort}
    (hOk : decodePeRedDstPort info ws sN sC = .ok p) :
    ∃ cfgW mode,
      ws.find? (fun x => x.byteAddr == regResCfg) = some cfgW ∧
      decodeFieldChecked resCfgMultiLayout cfgW.value "mode" = .ok mode ∧
      (mode = portModeL2 →
        p.target = .l2 ∧ p.isL2 = true ∧
        ∃ wB, ws.find? (fun x => x.byteAddr == regResBase) = some wB ∧ p.base = wB.value.toNat) ∧
      (mode ≠ portModeL2 →
        mode = portModeDma ∧ p.target ≠ .l2 ∧ p.isL2 = false ∧
        (sC > 1 → ∃ wC, ws.find? (fun x => x.byteAddr == regResDmaPlaneStride) = some wC ∧ p.cStride = wC.value.toNat) ∧
        (sC ≤ 1 → p.cStride = 0) ∧
        (sN > 1 → ∃ wN, ws.find? (fun x => x.byteAddr == regResDmaNStride) = some wN ∧ p.nStride = wN.value.toNat) ∧
        (sN ≤ 1 → p.nStride = 0) ∧
        ∃ wLo wHi slot tgt,
          ws.find? (fun x => x.byteAddr == regResBaseLo) = some wLo ∧
          ws.find? (fun x => x.byteAddr == regResBaseHi) = some wHi ∧
          wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
          resolveBarTarget info slot = .ok tgt ∧
          p.base = (wHi.value.toNat <<< 32) ||| wLo.value.toNat ∧
          match tgt with
          | .surface s => p.target = .outputSurf s.sect.addr s.span.toNat
          | .scratch sc => p.target = .scratch sc.size.toNat
          | _ => False) := by
  unfold decodePeRedDstPort at hOk
  obtain ⟨cfgVal, mode, _, hCfg, hMode, _, hOk⟩ := ProofHelpers.except_bind_3 hOk
  obtain ⟨cfgW, hfCfg, rfl⟩ := reg_eq_find hCfg
  have ⟨_, hOk⟩ := ex_ite_err hOk
  refine ⟨cfgW, mode, hfCfg, hMode, ?_, ?_⟩
  · intro hL2; subst hL2
    simp -zeta only [BEq.refl, ↓reduceIte] at hOk
    obtain ⟨bV, hB, hOk⟩ := ex_bind_mf hOk
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    extract_lets -underBinder +onlyGivenNames base jpB at hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    dsimp -zeta only [jpB] at hOk
    extract_lets -underBinder +onlyGivenNames jpOmit at hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    dsimp -zeta only [jpOmit] at hOk
    extract_lets -underBinder +onlyGivenNames jpC at hOk
    obtain ⟨cS, _, _, hOk⟩ := decode_peRed_dst_stride_jp hOk
    dsimp -zeta only [jpC] at hOk
    extract_lets -underBinder +onlyGivenNames jpN at hOk
    obtain ⟨nS, _, _, hOk⟩ := decode_peRed_dst_stride_jp hOk
    dsimp -zeta only [jpN] at hOk
    have ⟨_, hOk⟩ := ex_ite_prop_err hOk
    cases hOk
    exact ⟨rfl, rfl, wB, hfB, rfl⟩
  · intro hNe
    have hL2F : (mode == portModeL2) = false := beq_eq_false_iff_ne.mpr hNe
    simp -zeta only [hL2F, Bool.false_eq_true, ↓reduceIte] at hOk
    by_cases hDma : mode = portModeDma
    · subst hDma
      simp -zeta only [BEq.refl, ↓reduceIte] at hOk
      obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
      extract_lets -underBinder +onlyGivenNames jpDir at hOk
      have ⟨_, hOk⟩ := ex_ite_err hOk
      dsimp -zeta only [jpDir] at hOk
      obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
      extract_lets -underBinder +onlyGivenNames jpFmt at hOk
      have ⟨_, hOk⟩ := ex_ite_err hOk
      dsimp -zeta only [jpFmt] at hOk
      obtain ⟨wLo, wHi, slot, hfLo, hfHi, hSLo, hOk⟩ := dmaBasePair_match_ok hOk
      extract_lets -underBinder +onlyGivenNames jpSlot at hOk
      have ⟨hSHiNe, hOk⟩ := ex_ite_err hOk
      have hSHi : wHi.barSlot = some slot := bne_eq_false_iff_eq.mp hSHiNe
      dsimp -zeta only [jpSlot] at hOk
      extract_lets -underBinder +onlyGivenNames base jpB at hOk
      have ⟨_, hOk⟩ := ex_ite_err hOk
      dsimp -zeta only [jpB] at hOk
      extract_lets -underBinder +onlyGivenNames jpOmit at hOk
      have ⟨_, hOk⟩ := ex_ite_err hOk
      dsimp -zeta only [jpOmit] at hOk
      extract_lets -underBinder +onlyGivenNames jpC at hOk
      obtain ⟨cS, hC1, hC0, hOk⟩ := decode_peRed_dst_stride_jp hOk
      dsimp -zeta only [jpC] at hOk
      extract_lets -underBinder +onlyGivenNames jpN at hOk
      obtain ⟨nS, hN1, hN0, hOk⟩ := decode_peRed_dst_stride_jp hOk
      dsimp -zeta only [jpN] at hOk
      have ⟨_, hOk⟩ := ex_ite_err hOk
      obtain ⟨tgt, hRes, hOk⟩ := ex_bind_mf hOk
      obtain ⟨mt, hEq, hNeL2, hTgtMatch⟩ :=
        dmaBarTarget_surfaceOrScratch_ok (isOutput := true)
          (P := fun mt => p = { target := mt, base := (wHi.value.toNat <<< 32) ||| wLo.value.toNat, nStride := nS, cStride := cS, isL2 := false }) hOk
          (fun _ h => by have ⟨_, h⟩ := ex_ite_err h; have ⟨_, h⟩ := ex_ite_prop_err h; cases h; rfl)
          (fun _ h => by have ⟨_, h⟩ := ex_ite_err h; have ⟨_, h⟩ := ex_ite_prop_err h; cases h; rfl)
      rw [hEq]
      exact ⟨rfl, hNeL2, rfl, hC1, hC0, hN1, hN0, wLo, wHi, slot, tgt, hfLo, hfHi, hSLo, hSHi, hRes, rfl, hTgtMatch⟩
    · have hDmaF : (mode == portModeDma) = false := beq_eq_false_iff_ne.mpr hDma
      simp [hDmaF, unsupported] at hOk

theorem decodePeReduceOp_extract {info : HwxInfo}
    {ws : Array DecodedWrite} {op : DecodedTaskOp}
    (hOk : decodePeReduceOp info ws = .ok op) :
    ws.find? (fun w => !peReduceRegs.contains w.byteAddr) = none ∧
    ∃ sN sC sH sD w th kind src dst srcStage? dstStage?,
      decodePeReduceDims ws = .ok (sN, sC, sH, sD, w) ∧
      decodeTh ws sH = .ok th ∧
      decodePeRedSrcPort info ws sN sC sH sD w = .ok src ∧
      decodePeRedDstPort info ws sN sC = .ok dst ∧
      (src.target = .l2 → srcStage? = none) ∧
      (∀ r, srcStage? = some r →
        src.target ≠ .l2 ∧
        ∃ wB wR,
          ws.find? (fun x => x.byteAddr == regSrc1Base) = some wB ∧
          ws.find? (fun x => x.byteAddr == regSrc1RowStride) = some wR ∧
          r.lo = wB.value.toNat ∧
          r.hi = wB.value.toNat + alignUp (th * wR.value.toNat) 64) ∧
      (dst.target = .l2 → dstStage? = none) ∧
      (∀ r, dstStage? = some r →
        dst.target ≠ .l2 ∧
        ∃ wB,
          ws.find? (fun x => x.byteAddr == regResBase) = some wB ∧
          r.lo = wB.value.toNat ∧
          r.hi = wB.value.toNat + 2048) ∧
      op = .peReduce sN sC sH sD w kind src dst srcStage? dstStage? := by
  unfold decodePeReduceOp at hOk
  obtain ⟨hKn, hOk⟩ := checkKnownRegs_ok hOk
  obtain ⟨⟨sN, sC, sH, sD, w⟩, _, hDims, _, hOk⟩ := ProofHelpers.except_bind_2 hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨_, _, _, _, hOk⟩ := ProofHelpers.except_bind_2 hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨th, peK, hTh, _, hOk⟩ := ProofHelpers.except_bind_2 hOk
  have hOk1 := checkOptReg_ok hOk
  obtain ⟨kind, src, dst, _, hSrc, hDst, hOk1⟩ := ProofHelpers.except_bind_3 hOk1
  extract_lets -underBinder +onlyGivenNames jpDisj at hOk1
  have hOk2 : jpDisj () = .ok op := by
    split at hOk1
    · exact (ex_ite_err hOk1).2
    · exact hOk1
  dsimp -zeta only [jpDisj] at hOk2
  obtain ⟨srcStage?, hSS, hOk2⟩ := ex_bind_mf hOk2
  have hSSProps :
      (src.target = .l2 → srcStage? = none) ∧
      (∀ r : L2Range, srcStage? = some r → src.target ≠ .l2 ∧
        ∃ wB wR, ws.find? (fun x => x.byteAddr == regSrc1Base) = some wB ∧
          ws.find? (fun x => x.byteAddr == regSrc1RowStride) = some wR ∧
          r.lo = wB.value.toNat ∧ r.hi = wB.value.toNat + alignUp (th * wR.value.toNat) 64) := by
    unfold decodePeRedSrcStage at hSS
    cases ht : src.target with
    | l2 =>
      rw [ht] at hSS; cases hSS
      exact ⟨fun _ => rfl, fun _ hc => by cases hc⟩
    | inputSurf _ _ | outputSurf _ _ | scratch _ =>
      rw [ht] at hSS; dsimp only at hSS
      obtain ⟨bV, _, rV, _, _, hB, _, hR, _, _, hSS⟩ := ProofHelpers.except_bind_5 hSS
      have ⟨_, hRowNe, _, _, hSS⟩ := ex_throw_ite_4 hSS
      have hRowEq : rV.toNat = sC * sD * (2 * min (alignUp w 8) (max ((1 : Nat) <<< peK) 32)) :=
        bne_eq_false_iff_eq.mp hRowNe
      obtain ⟨r0, hChk, hEq⟩ := ex_map_ok hSS
      subst hEq
      have hR0 := checkStageRange_ok hChk; subst hR0
      obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
      obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
      exact ⟨(fun hc => by cases hc), (fun r hr => by
        cases hr
        refine ⟨(fun hc => by cases hc), wB, wR, hfB, hfR, rfl, ?_⟩
        rw [← hRowEq])⟩
  extract_lets -underBinder +onlyGivenNames jpDS at hOk2
  have hDSEx : ∃ dstStage?,
      (dst.target = .l2 → dstStage? = none) ∧
      (∀ r : L2Range, dstStage? = some r → dst.target ≠ .l2 ∧
        ∃ wB, ws.find? (fun x => x.byteAddr == regResBase) = some wB ∧
          r.lo = wB.value.toNat ∧ r.hi = wB.value.toNat + 2048) ∧
      jpDS dstStage? = .ok op := by
    cases ht : dst.target with
    | l2 =>
      rw [ht] at hOk2; dsimp only at hOk2
      obtain ⟨ds, hEq, hOk2⟩ := ex_bind_mf hOk2; cases hEq
      exact ⟨none, (fun _ => rfl), (fun _ hc => by cases hc), hOk2⟩
    | inputSurf _ _ | outputSurf _ _ | scratch _ =>
      rw [ht] at hOk2; dsimp only at hOk2
      obtain ⟨bV, ds, hB, hMap, hOk2⟩ := ProofHelpers.except_bind_2 hOk2
      obtain ⟨r0, hChk, hEq⟩ := ex_map_ok hMap; subst hEq
      have hR0 := checkStageRange_ok hChk; subst hR0
      obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
      exact ⟨some ⟨wB.value.toNat, wB.value.toNat + 2048⟩,
        (fun hc => by cases hc),
        (fun r hr => by cases hr; exact ⟨(fun hc => by cases hc), wB, hfB, rfl, rfl⟩),
        hOk2⟩
  obtain ⟨dstStage?, hDSL2, hDSSome, hOk2⟩ := hDSEx
  dsimp -zeta only [jpDS] at hOk2
  obtain ⟨⟨⟩, _, hPure⟩ := ex_bind_mf hOk2
  cases hPure
  exact ⟨hKn, sN, sC, sH, sD, w, th, kind, src, dst, srcStage?, dstStage?,
    hDims, hTh, hSrc, hDst, hSSProps.1, hSSProps.2, hDSL2, hDSSome, rfl⟩

/-- Elimination lemma for `Vane.Verify.vCheckExtentAxisStride`. -/
theorem vCheckExtentAxisStride_eq
    {ws : Array DecodedWrite} {ext minVal align addr sVal sv : Nat}
    {nm omitReason prefixMsg : String}
    (hGt : ext > 1 → ∃ wx, ws.find? (fun w => w.byteAddr == addr) = some wx ∧ sVal = wx.value.toNat)
    (hLe : ext ≤ 1 → sVal = 0)
    (hAx : vCheckExtentAxisStride ws ext minVal align addr nm omitReason prefixMsg = .ok sv) :
    sVal = sv := by
  unfold vCheckExtentAxisStride at hAx
  by_cases h : ext > 1
  · simp only [h, ↓reduceIte] at hAx
    obtain ⟨wr, hwr, hAx⟩ := ex_bind_mf hAx
    have ⟨_, hP⟩ := ex_throw_ite hAx
    cases hP
    obtain ⟨wx, hfwx, hval⟩ := hGt h
    rw [myRequireDecodedWrite_ok hwr] at hfwx; cases hfwx; exact hval
  · simp only [h, ↓reduceIte] at hAx
    obtain ⟨⟨⟩, _, hP⟩ := ex_bind_mf hAx
    cases hP
    exact hLe (Nat.le_of_not_lt h)

end Vane.Proofs
