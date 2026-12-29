module

import Vane.Proofs.MachineFootprint.VerifyCommon
import Vane.Proofs.ProofHelpers
import all Vane.Verify
public import Vane.Proofs.MachineFootprint.Common.ViewMatmul
public import Vane.Spec.MachineMicroOp
import Vane.Proofs.MachineFootprint.Common

public section

/-!
# NE View & NE MatMul Verifier/Decoder Extraction Helpers

Extraction lemmas used exclusively by `VerifyNeView` and `VerifyNeMatmul`.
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

-- ============================================================================
-- 1. Shared Helpers (`vDecodeOptDim16_ok`, `forIn_range_push_ok`)
-- ============================================================================

private theorem ite_bool_true {α : Type} {c : Bool} {t e : α} (h : c = true) : (if c = true then t else e) = t := by cases h; rfl
private theorem ite_bool_false {α : Type} {c : Bool} {t e : α} (h : c = false) : (if c = true then t else e) = e := by cases h; rfl
private theorem ex_ite1 {α : Type} {c : Bool} {msg : String} {k : Unit → Except String α} {r : α}
    (h : (if c = true then (throw msg >>= k) else k ()) = .ok r) : k () = .ok r := (ex_throw_ite h).2
private theorem ex_ite1p {α : Type} {p : Prop} [Decidable p] {msg : String} {k : Unit → Except String α} {r : α}
    (h : (if p then (throw msg >>= k) else k ()) = .ok r) : k () = .ok r := (ex_throw_ite_prop h).2
private theorem ite_prop_true {α : Type} {p : Prop} [Decidable p] {t e : α} (h : p) : (if p then t else e) = t := by simp only [h, ↓reduceIte]
private theorem ite_prop_false {α : Type} {p : Prop} [Decidable p] {t e : α} (h : ¬p) : (if p then t else e) = e := by simp only [h, ↓reduceIte]

/-- Elimination lemma for `Vane.Verify.vDecodeOptDim16`. -/
theorem vDecodeOptDim16_ok {ws : Array DecodedWrite} {addr v : Nat} {name : String}
    (h : vDecodeOptDim16 ws addr name = .ok v) :
    (ws.find? (fun x => x.byteAddr == addr) = none → v = 1) ∧
    (∀ w, ws.find? (fun x => x.byteAddr == addr) = some w →
      ∃ u, decodeFieldChecked (dim16Layout name) w.value "val" = .ok u ∧ v = u.toNat) := by
  unfold vDecodeOptDim16 at h
  change (match ws.find? (fun x => x.byteAddr == addr) with | some _ => _ | none => _) = Except.ok v at h
  cases hf : ws.find? (fun x => x.byteAddr == addr) with
  | none =>
    rw [hf] at h; cases h
    exact ⟨fun _ => rfl, fun _ h' => by cases h'⟩
  | some w =>
    rw [hf] at h; dsimp only at h
    obtain ⟨u, hu, hP⟩ := ex_bind_mf h; cases hP
    exact ⟨(fun h' => by cases h'), fun _ h' => by cases h'; exact ⟨u, hu, rfl⟩⟩

private theorem forIn_list_push_ok {α : Type} (f : Nat → α) :
    ∀ (l : List Nat) (d0 d1 : Array α),
      (forIn l d0 fun bIdx acc =>
        (pure (ForInStep.yield (acc.push (f bIdx))) : Except String (ForInStep (Array α)))) = .ok d1 →
      (∀ x ∈ d0.toList, x ∈ d1.toList) ∧ (∀ j ∈ l, f j ∈ d1.toList)
  | [], d0, d1, h => by
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨fun _ hx => hx, fun _ hj => by cases hj⟩
  | i :: rest, d0, d1, h => by
    simp only [List.forIn_cons, pure, Except.pure, bind, Except.bind] at h
    obtain ⟨hOld, hNew⟩ := forIn_list_push_ok f rest (d0.push (f i)) d1 h
    refine ⟨fun x hx => hOld x (mem_toList_push_left hx), fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact hOld (f j) (mem_toList_push_right d0 (f j))
    · exact hNew j hj'

theorem forIn_range_push_ok {α : Type} {b : Nat} {d0 d1 : Array α} {f : Nat → α}
    (h : (forIn ([:b] : Std.Legacy.Range) d0 fun bIdx acc =>
      (pure (ForInStep.yield (acc.push (f bIdx))) : Except String (ForInStep (Array α)))) = .ok d1) :
    (∀ x ∈ d0.toList, x ∈ d1.toList) ∧ (∀ bIdx < b, f bIdx ∈ d1.toList) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  obtain ⟨hOld, hNew⟩ := forIn_list_push_ok f _ d0 d1 h
  refine ⟨hOld, fun bIdx hlt => hNew bIdx ?_⟩
  rw [List.mem_range']
  refine ⟨bIdx, ?_, by rw [Nat.zero_add, Nat.one_mul]⟩
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  exact hlt

private theorem decode_opt_dim16_jp {ws : Array DecodedWrite} {addr : Nat} {name : String}
    {α : Type} {jp : Nat → Except String α} {r : α}
    (h : (match ws.find? (fun x => x.byteAddr == addr) with
      | some w => do
        let u ← decodeFieldChecked (dim16Layout name) w.value "val"
        let v ← pure u.toNat
        jp v
      | none => do
        let v ← pure 1
        jp v) = .ok r) :
    ∃ v,
      (ws.find? (fun x => x.byteAddr == addr) = none → v = 1) ∧
      (∀ w, ws.find? (fun x => x.byteAddr == addr) = some w →
        ∃ u, decodeFieldChecked (dim16Layout name) w.value "val" = .ok u ∧ v = u.toNat) ∧
      jp v = .ok r := by
  cases hf : ws.find? (fun x => x.byteAddr == addr) with
  | none =>
    rw [hf] at h; dsimp only at h
    obtain ⟨v, hP, h⟩ := ex_bind_mf h; cases hP
    exact ⟨1, (fun _ => rfl), (fun _ h' => by cases h'), h⟩
  | some w =>
    rw [hf] at h; dsimp only at h
    obtain ⟨u, v, hu, hP, h⟩ := ProofHelpers.except_bind_2 h; cases hP
    exact ⟨u.toNat, (fun h' => by cases h'), (fun _ h' => by cases h'; exact ⟨u, hu, rfl⟩), h⟩

private theorem checkStageRange_bind_some_ok {lo size : Nat} {label : String} {r : L2Range}
    (h : (checkStageRange lo size label >>= fun r' => pure (some r')) = .ok (some r)) :
    r = { lo := lo, hi := lo + size } := by
  obtain ⟨r', hSr, hMap⟩ := ex_bind_mf h
  cases hMap; exact checkStageRange_ok hSr

-- ============================================================================
-- 2. NE View Extraction Helpers
-- ============================================================================

theorem decodeNeViewDims_extract {ws : Array DecodedWrite} {batchN c h w : Nat}
    (hOk : decodeNeViewDims ws = .ok (batchN, c, h, w)) :
    ∃ wWin winU wHin hinU wCin,
      ws.find? (fun x => x.byteAddr == regWin) = some wWin ∧
      decodeFieldChecked (dim16Layout "Win") wWin.value "val" = .ok winU ∧
      w = winU.toNat ∧
      ws.find? (fun x => x.byteAddr == regHin) = some wHin ∧
      decodeFieldChecked (dim16Layout "Hin") wHin.value "val" = .ok hinU ∧
      h = hinU.toNat ∧
      ws.find? (fun x => x.byteAddr == regCin) = some wCin ∧
      c = wCin.value.toNat ∧
      (∀ wd, ws.find? (fun x => x.byteAddr == regDin) = some wd →
        ∃ u, decodeFieldChecked (dim16Layout "Din") wd.value "val" = .ok u ∧ u.toNat = 1) ∧
      (∀ wd, ws.find? (fun x => x.byteAddr == regDout) = some wd →
        ∃ u, decodeFieldChecked (dim16Layout "Dout") wd.value "val" = .ok u ∧ u.toNat = 1) ∧
      (ws.find? (fun x => x.byteAddr == regBatchN) = none → batchN = 1) ∧
      (∀ wn, ws.find? (fun x => x.byteAddr == regBatchN) = some wn →
        ∃ bnU, decodeFieldChecked (dim16Layout "BatchN") wn.value "val" = .ok bnU ∧ batchN = bnU.toNat) := by
  unfold decodeNeViewDims at hOk
  obtain ⟨vW, winU, vH, hinU, vC, _, hW, hWin, hH, hHin, hC, _, hOk⟩ := ProofHelpers.except_bind_6 hOk
  obtain ⟨woutU, _, houtU, vCout, _, _, _, _, hOk⟩ := ProofHelpers.except_bind_4 hOk
  extract_lets -underBinder +onlyGivenNames jpDIn at hOk
  obtain ⟨dIn, _, hDInSome, hOk⟩ := decode_opt_dim16_jp hOk
  dsimp -zeta only [jpDIn] at hOk
  extract_lets -underBinder +onlyGivenNames jpDOut at hOk
  obtain ⟨dOut, _, hDOutSome, hOk⟩ := decode_opt_dim16_jp hOk
  dsimp -zeta only [jpDOut] at hOk
  extract_lets -underBinder +onlyGivenNames jpBn at hOk
  obtain ⟨bn, hBnNone, hBnSome, hOk⟩ := decode_opt_dim16_jp hOk
  dsimp -zeta only [jpBn] at hOk
  obtain ⟨hD1, _, _, hOk⟩ := ProofHelpers.except_ite_throw_3 hOk
  cases hOk
  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hD1
  obtain ⟨wWin, hfWin, rfl⟩ := reg_eq_find hW
  obtain ⟨wHin, hfHin, rfl⟩ := reg_eq_find hH
  obtain ⟨wCin, hfCin, rfl⟩ := reg_eq_find hC
  exact ⟨wWin, winU, wHin, hinU, wCin, hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl,
    (fun wd hwd => by obtain ⟨u, hu, heq⟩ := hDInSome wd hwd; exact ⟨u, hu, heq.symm.trans hD1.1⟩),
    (fun wd hwd => by obtain ⟨u, hu, heq⟩ := hDOutSome wd hwd; exact ⟨u, hu, heq.symm.trans hD1.2⟩),
    hBnNone, hBnSome⟩

theorem decodeNeViewCtrl_extract {target : Target} {ws : Array DecodedWrite} {c w : Nat}
    {ctrl : NeViewCtrl} (hOk : decodeNeViewCtrl target ws c w = .ok ctrl) :
    ∃ wNC wNT fU tOutU ocgU fatU wuU,
      ws.find? (fun x => x.byteAddr == regNeCommon) = some wNC ∧
      decodeFieldChecked neViewCommonLayout wNC.value "F" = .ok fU ∧
      ctrl.f = fU.toNat ∧
      decodeFieldChecked neViewCommonLayout wNC.value "transposeOut" = .ok tOutU ∧
      ctrl.transposeCW = (tOutU.toNat == 1) ∧
      ws.find? (fun x => x.byteAddr == regNeTile) = some wNT ∧
      decodeFieldChecked neTileLayout wNT.value "ocg" = .ok ocgU ∧
      ctrl.ocg = ocgU.toNat ∧
      decodeFieldChecked neTileLayout wNT.value "fat" = .ok fatU ∧
      ctrl.fat = fatU.toNat ∧
      decodeFieldChecked neTileLayout wNT.value "WU" = .ok wuU ∧
      ctrl.wu = wuU.toNat := by
  unfold decodeNeViewCtrl at hOk
  obtain ⟨_, _, h1⟩ := ex_bind_mf hOk; clear hOk
  obtain ⟨vNC, _, _, _, _, fU, hNC, _, _, _, _, hFU, h2⟩ := ProofHelpers.except_bind_6 (ex_ite1 h1); clear h1
  obtain ⟨wNC, hfNC, rfl⟩ := reg_eq_find hNC
  obtain ⟨tOutU, _, hTOutU, _, h3⟩ := ProofHelpers.except_bind_2 h2; clear h2
  obtain ⟨_, _, _, _, h4⟩ := ProofHelpers.except_bind_2 (ex_ite1 (ex_ite1 h3)); clear h3
  obtain ⟨vNT, ocgU, fatU, wuU, hNT, hOcgU, hFatU, hWuU, h5⟩ :=
    ProofHelpers.except_bind_4 (ex_ite1 (ex_ite1 h4)); clear h4
  obtain ⟨wNT, hfNT, rfl⟩ := reg_eq_find hNT
  have h6 := ex_ite1 (ex_ite1 (ex_ite1 h5)); clear h5
  cases ht : (tOutU.toNat == 1) with
  | true =>
    rw [ite_bool_true ht] at h6
    obtain ⟨_, _, h7⟩ := ex_bind_mf (ex_ite1p (ex_ite1p (ex_ite1p h6))); clear h6
    obtain ⟨_, _, h8⟩ := ex_bind_mf (ex_ite1 h7); clear h7
    cases ex_ite1 h8
    exact ⟨wNC, wNT, fU, tOutU, ocgU, fatU, wuU, hfNC, hFU, rfl, hTOutU, rfl, hfNT, hOcgU, rfl, hFatU, rfl, hWuU, rfl⟩
  | false =>
    rw [ite_bool_false ht] at h6
    obtain ⟨_, _, h7⟩ := ex_bind_mf h6; clear h6
    obtain ⟨_, _, h8⟩ := ex_bind_mf (ex_ite1 h7); clear h7
    cases ex_ite1 h8
    exact ⟨wNC, wNT, fU, tOutU, ocgU, fatU, wuU, hfNC, hFU, rfl, hTOutU, rfl, hfNT, hOcgU, rfl, hFatU, rfl, hWuU, rfl⟩

private theorem decodeNeViewDmaStride_extract {ws : Array DecodedWrite} {dim addr sv : Nat}
    {nm dirLbl : String}
    (hOk : decodeNeViewDmaStride ws dim addr nm dirLbl = .ok sv) :
    sv % 64 = 0 ∧
    (∀ wr, ws.find? (fun x => x.byteAddr == addr) = some wr → sv = wr.value.toNat) ∧
    (ws.find? (fun x => x.byteAddr == addr) = none → sv = 0) := by
  unfold decodeNeViewDmaStride at hOk
  cases hf : ws.find? (fun x => x.byteAddr == addr) with
  | none =>
    rw [hf] at hOk; dsimp only at hOk
    by_cases hgt : dim > 1
    · simp only [hgt, ↓reduceIte] at hOk; cases hOk
    · simp only [hgt, ↓reduceIte] at hOk; cases hOk
      exact ⟨rfl, (fun _ h => by cases h), fun _ => rfl⟩
  | some wr =>
    rw [hf] at hOk; dsimp only at hOk
    cases hMod : (wr.value.toNat % 64 != 0) with
    | true => rw [ite_bool_true hMod] at hOk; cases hOk
    | false =>
      rw [ite_bool_false hMod] at hOk
      cases hZero : (decide (dim > 1) && wr.value.toNat == 0) with
      | true => rw [ite_bool_true hZero] at hOk; cases hOk
      | false =>
        rw [ite_bool_false hZero] at hOk; cases hOk
        exact ⟨bne_eq_false_iff_eq.mp hMod, (fun _ h => by cases h; rfl), (fun h => by cases h)⟩

theorem vCheckNeViewDmaStride_eq
    {ws : Array DecodedWrite} {dim addr sv sv' : Nat} {nm dirLbl prefixMsg : String}
    (hChk : vCheckNeViewDmaStride ws dim addr nm dirLbl prefixMsg = .ok sv)
    (hDec : decodeNeViewDmaStride ws dim addr nm dirLbl = .ok sv') :
    sv = sv' := by
  obtain ⟨_, hSome, hNone⟩ := decodeNeViewDmaStride_extract hDec
  unfold vCheckNeViewDmaStride at hChk
  change (match ws.find? (fun x => x.byteAddr == addr) with | some _ => _ | none => _) = Except.ok sv at hChk
  cases hf : ws.find? (fun x => x.byteAddr == addr) with
  | some wr =>
    rw [hf] at hChk; dsimp only at hChk
    cases (ProofHelpers.except_ite_throw_2 hChk).2.2
    exact (hSome wr hf).symm
  | none =>
    rw [hf] at hChk; dsimp only at hChk
    cases (ex_throw_ite_prop hChk).2
    exact (hNone hf).symm

private theorem decodeNeViewPort_extract_aux (isDst : Bool) {info : HwxInfo} {ws : Array DecodedWrite}
    {batchN c h w : Nat} {transposeCW : Bool} :
    let outC := if isDst then (if transposeCW then w else c) else c
    let (cfgA, cfgL, baseA, rowA, loA, hiA, dmaR, dmaP, dmaN) :=
      if isDst then (regResCfg, resCfgMultiLayout, regResBase, regResRowStride, regResBaseLo, regResBaseHi, regResDmaRowStride, regResDmaPlaneStride, regResDmaNStride)
      else (regSrc1Cfg, portCfgMultiLayout "src1Cfg", regSrc1Base, regSrc1RowStride, regSrc1BaseLo, regSrc1BaseHi, regSrc1DmaRowStride, regSrc1DmaPlaneStride, regSrc1DmaNStride)
    let (rNm, pNm, nNm, dirLbl) :=
      if isDst then ("resDmaRowStride", "resDmaPlaneStride", "resDmaNStride", "output DMA")
      else ("src1DmaRowStride", "src1DmaPlaneStride", "src1DmaNStride", "input DMA")
    ∀ {p : if isDst then NeViewDstPort else NeViewSrcPort},
      (match isDst, p with
       | true, dst => decodeNeViewDstPort info ws batchN c h w transposeCW = .ok dst
       | false, src => decodeNeViewSrcPort info ws batchN c h w = .ok src) →
      let (tgtP, isL2P, baseP, hStP, cStP, nStP) := match isDst, p with
        | true, dst => (dst.target, dst.isL2, dst.base, dst.hStride, dst.cStride, dst.nStride)
        | false, src => (src.target, src.isL2, src.base, src.hStride, src.cStride, src.nStride)
      ∃ cfgW mode, ws.find? (·.byteAddr == cfgA) = some cfgW ∧
        decodeFieldChecked cfgL cfgW.value "mode" = .ok mode ∧
        (mode = portModeL2 →
          tgtP = .l2 ∧ isL2P = true ∧ (isDst = true → transposeCW = false) ∧
          ∃ wB wR, ws.find? (·.byteAddr == baseA) = some wB ∧
            ws.find? (·.byteAddr == rowA) = some wR ∧ baseP = wB.value.toNat ∧ hStP = wR.value.toNat) ∧
        (mode ≠ portModeL2 →
          mode = portModeDma ∧ tgtP ≠ .l2 ∧ isL2P = false ∧
          ∃ wLo wHi slot tgt, ws.find? (·.byteAddr == loA) = some wLo ∧
            ws.find? (·.byteAddr == hiA) = some wHi ∧ wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
            resolveBarTarget info slot = .ok tgt ∧ baseP = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) ∧
            decodeNeViewDmaStride ws h dmaR rNm dirLbl = .ok hStP ∧
            decodeNeViewDmaStride ws outC dmaP pNm dirLbl = .ok cStP ∧
            decodeNeViewDmaStride ws batchN dmaN nNm dirLbl = .ok nStP ∧
            match tgt with
            | .surface s => tgtP = if isDst then .outputSurf s.sect.addr s.span.toNat else .inputSurf s.sect.addr s.span.toNat
            | .scratch sc => tgtP = .scratch sc.size.toNat
            | _ => False) := by
  cases isDst <;> dsimp only <;> intro p hOk <;> simp only [Bool.false_eq_true, ↓reduceIte] at hOk ⊢ <;>
  · first | unfold decodeNeViewSrcPort at hOk | unfold decodeNeViewDstPort at hOk
    obtain ⟨vCfg, mode, _, hCfg, hMode, _, hOk⟩ := ProofHelpers.except_bind_3 hOk
    obtain ⟨cfgW, hfCfg, rfl⟩ := reg_eq_find hCfg
    have hOk := (ex_ite_err hOk).2; dsimp -zeta only at hOk
    refine ⟨cfgW, mode, hfCfg, hMode, fun hL2Eq => ?_, fun hNe => ?_⟩
    · rw [ite_bool_true (beq_iff_eq.mpr hL2Eq)] at hOk
      obtain ⟨hGuard, _, hOk⟩ := ProofHelpers.except_ite_throw_2 hOk
      obtain ⟨vB, hB, hOk⟩ := ex_bind_mf hOk; obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
      obtain ⟨_, vR, _, hR, hOk⟩ := ProofHelpers.except_bind_2 (ex_ite_err hOk).2
      obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
      cases (ex_ite_prop_err (ProofHelpers.except_ite_throw_2 hOk).2.2).2
      exact ⟨rfl, rfl, (fun h => by first | exact (Bool.or_eq_false_iff.mp hGuard).1 | cases h), wB, wR, hfB, hfR, rfl, rfl⟩
    · rw [ite_bool_false (beq_eq_false_iff_ne.mpr hNe)] at hOk
      cases hDma : (mode == portModeDma) with
      | false => rw [ite_bool_false hDma] at hOk; cases hOk
      | true =>
        rw [ite_bool_true hDma] at hOk; have hDmaEq : mode = portModeDma := beq_iff_eq.mp hDma
        obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
        obtain ⟨wLo, wHi, slot, hfLo, hfHi, hSl, hOk⟩ := dmaBasePair_match_ok (ex_ite_err hOk).2
        obtain ⟨hHiSl, _, hOk⟩ := ProofHelpers.except_ite_throw_2 hOk
        have hHiSlEq : wHi.barSlot = some slot := bne_eq_false_iff_eq.mp hHiSl
        obtain ⟨hSt, cSt, _, nSt, hHSt, hCSt, _, hNSt, hOk⟩ := ProofHelpers.except_bind_4 hOk
        first
        | (obtain ⟨tgt, hRes, hOk⟩ := ex_bind_mf hOk
           obtain ⟨mt, hEq, hNeL2, hTgtMatch⟩ := dmaBarTarget_surfaceOrScratch_ok (isOutput := false)
             (P := fun mt => p = { target := mt, base := (wHi.value.toNat <<< 32) ||| wLo.value.toNat, nStride := nSt, cStride := cSt, hStride := hSt, isL2 := false }) hOk
             (fun _ h => by cases (ex_ite_prop_err (ex_ite_err h).2).2; rfl)
             (fun _ h => by cases (ex_ite_prop_err (ex_ite_err h).2).2; rfl)
           rw [hEq]
           exact ⟨hDmaEq, hNeL2, rfl, wLo, wHi, slot, tgt, hfLo, hfHi, hSl, hHiSlEq, hRes, rfl, hHSt, hCSt, hNSt, hTgtMatch⟩)
        | (have hOutCEq : (if transposeCW = true then (c, w) else (w, c)).2 = (if transposeCW = true then w else c) := by cases transposeCW <;> rfl
           rw [hOutCEq] at hCSt
           extract_lets -underBinder +onlyGivenNames rowW at hOk
           cases hOrd : neViewFindAxisOrder rowW batchN nSt (if transposeCW = true then (c, w) else (w, c)).2 cSt h hSt with
           | none => rw [hOrd] at hOk; cases hOk
           | some ord =>
             rw [hOrd] at hOk; dsimp -zeta only at hOk
             obtain ⟨tgt, hRes, hOk⟩ := ex_bind_mf hOk
             obtain ⟨mt, hEq, hNeL2, hTgtMatch⟩ := dmaBarTarget_surfaceOrScratch_ok (isOutput := true)
               (P := fun mt => p = { target := mt, base := (wHi.value.toNat <<< 32) ||| wLo.value.toNat, nStride := nSt, cStride := cSt, hStride := hSt, isL2 := false, axisOrder := ord }) hOk
               (fun _ h => by cases (ex_ite_prop_err (ex_ite_prop_err (ex_ite_err h).2).2).2; rfl)
               (fun _ h => by cases (ex_ite_prop_err (ex_ite_prop_err (ex_ite_err h).2).2).2; rfl)
             rw [hEq]
             exact ⟨hDmaEq, hNeL2, rfl, wLo, wHi, slot, tgt, hfLo, hfHi, hSl, hHiSlEq, hRes, rfl, hHSt, hCSt, hNSt, hTgtMatch⟩)

theorem decodeNeViewSrcPort_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {batchN c h w : Nat} {src : NeViewSrcPort}
    (hOk : decodeNeViewSrcPort info ws batchN c h w = .ok src) :
    ∃ cfgW mode,
      ws.find? (fun x => x.byteAddr == regSrc1Cfg) = some cfgW ∧
      decodeFieldChecked (portCfgMultiLayout "src1Cfg") cfgW.value "mode" = .ok mode ∧
      (mode = portModeL2 →
        src.target = .l2 ∧ src.isL2 = true ∧
        ∃ wB wR,
          ws.find? (fun x => x.byteAddr == regSrc1Base) = some wB ∧
          ws.find? (fun x => x.byteAddr == regSrc1RowStride) = some wR ∧
          src.base = wB.value.toNat ∧ src.hStride = wR.value.toNat) ∧
      (mode ≠ portModeL2 →
        mode = portModeDma ∧ src.target ≠ .l2 ∧ src.isL2 = false ∧
        ∃ wLo wHi slot tgt,
          ws.find? (fun x => x.byteAddr == regSrc1BaseLo) = some wLo ∧
          ws.find? (fun x => x.byteAddr == regSrc1BaseHi) = some wHi ∧
          wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
          resolveBarTarget info slot = .ok tgt ∧
          src.base = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) ∧
          decodeNeViewDmaStride ws h regSrc1DmaRowStride "src1DmaRowStride" "input DMA" = .ok src.hStride ∧
          decodeNeViewDmaStride ws c regSrc1DmaPlaneStride "src1DmaPlaneStride" "input DMA" = .ok src.cStride ∧
          decodeNeViewDmaStride ws batchN regSrc1DmaNStride "src1DmaNStride" "input DMA" = .ok src.nStride ∧
          match tgt with
          | .surface s => src.target = .inputSurf s.sect.addr s.span.toNat
          | .scratch sc => src.target = .scratch sc.size.toNat
          | _ => False) := by
  obtain ⟨cfgW, mode, hfCfg, hMode, hL2, hDma⟩ := decodeNeViewPort_extract_aux false (transposeCW := false) hOk
  exact ⟨cfgW, mode, hfCfg, hMode, fun h => let ⟨h1, h2, _, h3⟩ := hL2 h; ⟨h1, h2, h3⟩, hDma⟩

theorem decodeNeViewDstPort_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {batchN c h w : Nat} {transposeCW : Bool} {dst : NeViewDstPort}
    (hOk : decodeNeViewDstPort info ws batchN c h w transposeCW = .ok dst) :
    let outC := if transposeCW then w else c
    ∃ cfgW mode,
      ws.find? (fun x => x.byteAddr == regResCfg) = some cfgW ∧
      decodeFieldChecked resCfgMultiLayout cfgW.value "mode" = .ok mode ∧
      (mode = portModeL2 →
        dst.target = .l2 ∧ dst.isL2 = true ∧ transposeCW = false ∧
        ∃ wB wR,
          ws.find? (fun x => x.byteAddr == regResBase) = some wB ∧
          ws.find? (fun x => x.byteAddr == regResRowStride) = some wR ∧
          dst.base = wB.value.toNat ∧ dst.hStride = wR.value.toNat) ∧
      (mode ≠ portModeL2 →
        mode = portModeDma ∧ dst.target ≠ .l2 ∧ dst.isL2 = false ∧
        ∃ wLo wHi slot tgt,
          ws.find? (fun x => x.byteAddr == regResBaseLo) = some wLo ∧
          ws.find? (fun x => x.byteAddr == regResBaseHi) = some wHi ∧
          wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
          resolveBarTarget info slot = .ok tgt ∧
          dst.base = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) ∧
          decodeNeViewDmaStride ws h regResDmaRowStride "resDmaRowStride" "output DMA" = .ok dst.hStride ∧
          decodeNeViewDmaStride ws outC regResDmaPlaneStride "resDmaPlaneStride" "output DMA" = .ok dst.cStride ∧
          decodeNeViewDmaStride ws batchN regResDmaNStride "resDmaNStride" "output DMA" = .ok dst.nStride ∧
          match tgt with
          | .surface s => dst.target = .outputSurf s.sect.addr s.span.toNat
          | .scratch sc => dst.target = .scratch sc.size.toNat
          | _ => False) := by
  obtain ⟨cfgW, mode, hfCfg, hMode, hL2, hDma⟩ := decodeNeViewPort_extract_aux true hOk
  exact ⟨cfgW, mode, hfCfg, hMode, fun h => let ⟨h1, h2, hT, h3⟩ := hL2 h; ⟨h1, h2, hT rfl, h3⟩, hDma⟩

theorem decodeNeViewSrcStage_some_extract {ws : Array DecodedWrite} {src : NeViewSrcPort}
    {c w th : Nat} {ctrl : NeViewCtrl} {r : L2Range}
    (hOk : decodeNeViewSrcStage ws src c w th ctrl = .ok (some r)) :
    src.target ≠ .l2 ∧
    ∃ wB wR,
      ws.find? (fun x => x.byteAddr == regSrc1Base) = some wB ∧
      ws.find? (fun x => x.byteAddr == regSrc1RowStride) = some wR ∧
      r.lo = wB.value.toNat ∧ r.hi = r.lo + th * wR.value.toNat := by
  obtain ⟨hNe, hOk⟩ := decodeStage_nonL2_ok hOk
  obtain ⟨vB, _, vR, _, _, hB, _, hR, _, _, hOk⟩ := ProofHelpers.except_bind_5 hOk
  obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
  obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
  cases checkStageRange_bind_some_ok (ProofHelpers.except_ite_throw_3 hOk).2.2.2
  exact ⟨hNe, wB, wR, hfB, hfR, rfl, rfl⟩

theorem decodeNeViewDstStage_some_extract {target : Target} {ws : Array DecodedWrite}
    {dst : NeViewDstPort} {c w th : Nat} {ctrl : NeViewCtrl} {r : L2Range}
    (hOk : decodeNeViewDstStage target ws dst c w th ctrl = .ok (some r)) :
    dst.target ≠ .l2 ∧
    ∃ wCfg dirU wB,
      ws.find? (fun x => x.byteAddr == regResCfg) = some wCfg ∧
      decodeFieldChecked resCfgMultiLayout wCfg.value "direct" = .ok dirU ∧
      ws.find? (fun x => x.byteAddr == regResBase) = some wB ∧
      r.lo = wB.value.toNat ∧
      (dirU = 1 → r.hi = r.lo + neDirectResBytes ctrl.f ctrl.fat ctrl.wu ctrl.ocg) ∧
      (dirU ≠ 1 → ∃ wR, ws.find? (fun x => x.byteAddr == regResRowStride) = some wR ∧
        r.hi = r.lo + th * wR.value.toNat) := by
  obtain ⟨hNe, hOk⟩ := decodeStage_nonL2_ok hOk
  obtain ⟨vCfg, dirU, hCfg, hDir, hOk⟩ := ProofHelpers.except_bind_2 hOk
  obtain ⟨wCfg, hfCfg, rfl⟩ := reg_eq_find hCfg
  obtain ⟨vB, hB, hOk⟩ := ex_bind_mf (ex_ite_err hOk).2
  obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
  cases hD : (dirU == 1) with
  | true =>
    rw [ite_bool_true hD] at hOk
    cases checkStageRange_bind_some_ok hOk
    exact ⟨hNe, wCfg, dirU, wB, hfCfg, hDir, hfB, rfl, fun _ => rfl,
      fun hne => absurd (beq_iff_eq.mp hD) hne⟩
  | false =>
    rw [ite_bool_false hD] at hOk
    obtain ⟨_, vR, _, _, _, hR, _, _, hOk⟩ := ProofHelpers.except_bind_4 hOk
    obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
    cases checkStageRange_bind_some_ok (ProofHelpers.except_ite_throw_3 hOk).2.2.2
    exact ⟨hNe, wCfg, dirU, wB, hfCfg, hDir, hfB, rfl,
      fun h1 => Bool.noConfusion (hD.symm.trans (beq_iff_eq.mpr h1)),
      fun _ => ⟨wR, hfR, rfl⟩⟩

theorem decodeNeViewOp_extract {info : HwxInfo} {ws : Array DecodedWrite} {op : DecodedTaskOp}
    (hOk : decodeNeViewOp info ws = .ok op) :
    ∃ batchN c h w th ctrl src dst srcStage? dstStage?,
      decodeNeViewDims ws = .ok (batchN, c, h, w) ∧
      decodeTh ws h = .ok th ∧
      decodeNeViewCtrl info.target ws c w = .ok ctrl ∧
      decodeNeViewSrcPort info ws batchN c h w = .ok src ∧
      decodeNeViewDstPort info ws batchN c h w ctrl.transposeCW = .ok dst ∧
      decodeNeViewSrcStage ws src c w th ctrl = .ok srcStage? ∧
      decodeNeViewDstStage info.target ws dst c w th ctrl = .ok dstStage? ∧
      op = .neView batchN c h w ctrl.transposeCW src dst srcStage? dstStage? := by
  unfold decodeNeViewOp at hOk
  obtain ⟨⟨batchN, c, h, w⟩, th, ctrl, hDims, hTh, hCtrl, hOk0⟩ :=
    ProofHelpers.except_bind_3 (checkKnownRegs_ok hOk).2
  obtain ⟨src, dst, ⟨⟩, srcStage?, dstStage?, ⟨⟩, hSrc, hDst, _, hSS, hDS, _, hPure⟩ :=
    ProofHelpers.except_bind_6 (checkOptReg_ok hOk0)
  cases hPure
  exact ⟨batchN, c, h, w, th, ctrl, src, dst, srcStage?, dstStage?,
    hDims, hTh, hCtrl, hSrc, hDst, hSS, hDS, rfl⟩

-- ============================================================================
-- 3. NE MatMul Extraction Helpers
-- ============================================================================

theorem decodeNeMatmulDims_extract {ws : Array DecodedWrite} {b m k n : Nat}
    (hOk : decodeNeMatmulDims ws = .ok (b, m, k, n)) :
    ∃ wWin winU wCin wCout,
      ws.find? (fun x => x.byteAddr == regWin) = some wWin ∧
      decodeFieldChecked (dim16Layout "Win") wWin.value "val" = .ok winU ∧
      n = winU.toNat ∧
      ws.find? (fun x => x.byteAddr == regCin) = some wCin ∧
      k = wCin.value.toNat ∧
      ws.find? (fun x => x.byteAddr == regCout) = some wCout ∧
      m = wCout.value.toNat ∧
      (ws.find? (fun x => x.byteAddr == regBatchN) = none → b = 1) ∧
      (∀ wB, ws.find? (fun x => x.byteAddr == regBatchN) = some wB →
        ∃ bU, decodeFieldChecked (dim16Layout "BatchN") wB.value "val" = .ok bU ∧ b = bU.toNat) := by
  unfold decodeNeMatmulDims at hOk
  obtain ⟨vW, winU, _, _, vC, _, hW, hWin, _, _, hC, _, hOk⟩ := ProofHelpers.except_bind_6 hOk
  obtain ⟨_, _, _, vCo, _, _, _, _, _, hCo, _, _, hOk⟩ := ProofHelpers.except_bind_6 hOk
  extract_lets -underBinder +onlyGivenNames th jpBn at hOk
  obtain ⟨bn, hBnNone, hBnSome, hOk⟩ := decode_opt_dim16_jp hOk
  dsimp -zeta only [jpBn] at hOk
  cases (ex_ite_err (ex_ite_prop_err (ProofHelpers.except_ite_throw_3 hOk).2.2.2).2).2
  obtain ⟨wWin, hfWin, rfl⟩ := reg_eq_find hW
  obtain ⟨wCin, hfCin, rfl⟩ := reg_eq_find hC
  obtain ⟨wCout, hfCout, rfl⟩ := reg_eq_find hCo
  exact ⟨wWin, winU, wCin, wCout, hfWin, hWin, rfl, hfCin, rfl, hfCout, rfl, hBnNone, hBnSome⟩

theorem decodeNeMatmulCtrl_extract {target : Target} {ws : Array DecodedWrite}
    {taskId : Nat} {isLast : Bool} {b m n : Nat} {ctrl : NeMatmulCtrl}
    (hOk : decodeNeMatmulCtrl target ws taskId isLast b m n = .ok ctrl) :
    ∃ wNC wNT fU fatU wuU,
      ws.find? (fun x => x.byteAddr == regNeCommon) = some wNC ∧
      decodeFieldChecked neMatmulCommonLayout wNC.value "F" = .ok fU ∧
      ctrl.f = fU.toNat ∧
      ws.find? (fun x => x.byteAddr == regNeTile) = some wNT ∧
      decodeFieldChecked neTileLayout wNT.value "fat" = .ok fatU ∧
      ctrl.fat = fatU.toNat ∧
      decodeFieldChecked neTileLayout wNT.value "WU" = .ok wuU ∧
      ctrl.wu = wuU.toNat := by
  unfold decodeNeMatmulCtrl at hOk
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1⟩ := ProofHelpers.except_bind_6 hOk; clear hOk
  obtain ⟨_, _, _, _, _, _, h2⟩ := ProofHelpers.except_bind_3 h1; clear h1
  obtain ⟨_, _, h3⟩ := ex_bind_mf (ex_ite1 h2); clear h2
  obtain ⟨vNC, _, _, _, _, fU, hNC, _, _, _, _, hFU, h4⟩ := ProofHelpers.except_bind_6 (ex_ite1 h3); clear h3
  obtain ⟨wNC, hfNC, rfl⟩ := reg_eq_find hNC
  obtain ⟨_, _, h5⟩ := ex_bind_mf h4; clear h4
  obtain ⟨vNT, _, fatU, wuU, hNT, _, hFatU, hWuU, h6⟩ :=
    ProofHelpers.except_bind_4 (ex_ite1 (ex_ite1 (ex_ite1 h5))); clear h5
  obtain ⟨wNT, hfNT, rfl⟩ := reg_eq_find hNT
  obtain ⟨_, _, _, _, h7⟩ := ProofHelpers.except_bind_2 (ex_ite1p (ex_ite1 (ex_ite1 (ex_ite1 h6)))); clear h6
  obtain ⟨_, _, h8⟩ := ex_bind_mf (ex_ite1 h7); clear h7
  obtain ⟨_, _, _, _, h9⟩ := ProofHelpers.except_bind_2 (ex_ite1 h8); clear h8
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h10⟩ := ProofHelpers.except_bind_6 (ex_ite1 h9); clear h9
  obtain ⟨_, _, h11⟩ := ex_bind_mf h10; clear h10
  cases ex_ite1 (ex_ite1 (ex_ite1 (ex_ite1 h11)))
  exact ⟨wNC, wNT, fU, fatU, wuU, hfNC, hFU, rfl, hfNT, hFatU, rfl, hWuU, rfl⟩

theorem decodeNeMatmulKernPort_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {taskId : Nat} {isLast : Bool} {b m k : Nat} {kern : NeMatmulKernPort}
    (hOk : decodeNeMatmulKernPort info ws taskId isLast b m k = .ok kern) :
    neMatmulKernStridesOk kern b m k ∧
    ∃ wLo wHi slot tgt,
      ws.find? (fun x => x.byteAddr == regKernelBaseLo) = some wLo ∧
      ws.find? (fun x => x.byteAddr == regKernelBaseHi) = some wHi ∧
      wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
      resolveBarTarget info slot = .ok tgt ∧
      kern.base = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) ∧
      kern.chunkSize = alignUp (2 * k) 64 ∧
      (b > 1 → ∃ wBs, ws.find? (fun x => x.byteAddr == regKernelBatchStride) = some wBs ∧
        kern.batchStride = wBs.value.toNat) ∧
      (¬(b > 1) → kern.batchStride = m * kern.chunkSize) ∧
      match tgt with
      | .surface s => kern.target = .inputSurf s.sect.addr s.span.toNat
      | .scratch sc => kern.target = .scratch sc.size.toNat
      | _ => False := by
  refine ⟨(decodeNeMatmulKernPort_props hOk).1, ?_⟩
  unfold decodeNeMatmulKernPort at hOk
  obtain ⟨wLo, wHi, slot, hfLo, hfHi, hSl, hOk⟩ := dmaBasePair_match_ok hOk
  extract_lets -underBinder +onlyGivenNames jpSlot at hOk
  obtain ⟨hHiSl, hOk⟩ := ex_ite_err hOk
  have hHiSlEq : wHi.barSlot = some slot := bne_eq_false_iff_eq.mp hHiSl
  dsimp -zeta only [jpSlot] at hOk
  extract_lets -underBinder +onlyGivenNames kOff jpOff at hOk
  have hOk := (ex_ite_err hOk).2
  dsimp -zeta only [jpOff] at hOk
  obtain ⟨tgt, hRes, hOk⟩ := ex_bind_mf hOk
  extract_lets -underBinder +onlyGivenNames jpTgt at hOk
  obtain ⟨kTgt, ⟨produced, kCap, hOk⟩, _, hTgtSpec⟩ :=
    dmaBarTarget_surfaceOrScratch_ok (isOutput := false)
      (P := fun kTgt => ∃ produced kCap, jpTgt (produced, kTgt, kCap) = .ok kern) hOk
      (fun _ h => by
        obtain ⟨⟨_, _, _⟩, hP, h⟩ := ex_bind_mf (ex_ite_err h).2; cases hP; exact ⟨_, _, h⟩)
      (fun _ h => by
        obtain ⟨⟨_, _, _⟩, hP, h⟩ := ex_bind_mf (ex_ite_err h).2; cases hP; exact ⟨_, _, h⟩)
  dsimp -zeta only [jpTgt] at hOk
  extract_lets -underBinder +onlyGivenNames chunkSize jpCs at hOk
  have hOk := (ex_ite_err hOk).2
  dsimp -zeta only [jpCs] at hOk
  extract_lets -underBinder +onlyGivenNames jpBatch at hOk
  have hBatchEx : ∃ kBatchSt,
      (b > 1 → ∃ wBs, ws.find? (fun x => x.byteAddr == regKernelBatchStride) = some wBs ∧
        kBatchSt = wBs.value.toNat) ∧
      (¬(b > 1) → kBatchSt = m * alignUp (2 * k) 64) ∧
      jpBatch kBatchSt = .ok kern := by
    by_cases hbGt : b > 1
    · rw [ite_prop_true hbGt] at hOk
      obtain ⟨vBs, hBs, h1⟩ := ex_bind_mf hOk; clear hOk
      obtain ⟨wBs, hfBs, rfl⟩ := reg_eq_find hBs
      obtain ⟨_, hP, h2⟩ := ex_bind_mf (ex_ite1 h1); clear h1; cases hP
      exact ⟨wBs.value.toNat, fun _ => ⟨wBs, hfBs, rfl⟩, fun h => absurd hbGt h, h2⟩
    · rw [ite_prop_false hbGt] at hOk
      obtain ⟨_, hP, h1⟩ := ex_bind_mf (ex_ite1 hOk); clear hOk; cases hP
      exact ⟨m * alignUp (2 * k) 64, fun h => absurd h hbGt, fun _ => rfl, h1⟩
  obtain ⟨kBatchSt, hB1, hB0, hOk⟩ := hBatchEx
  dsimp -zeta only [jpBatch] at hOk
  extract_lets -underBinder +onlyGivenNames jpRnd at hOk
  have hOk1 : jpRnd () = .ok kern := by
    by_cases hmb : m * b > 1
    · rw [ite_prop_true hmb] at hOk
      obtain ⟨_, _, h1⟩ := ex_bind_mf hOk; clear hOk
      exact ex_ite1 h1
    · rw [ite_prop_false hmb] at hOk
      exact ex_ite1 hOk
  dsimp -zeta only [jpRnd] at hOk1
  obtain ⟨⟨⟩, _, hOk1⟩ := ex_bind_mf hOk1
  cases (ex_ite_prop_err hOk1).2
  exact ⟨wLo, wHi, slot, tgt, hfLo, hfHi, hSl, hHiSlEq, hRes, rfl, rfl, hB1, hB0, hTgtSpec⟩

private theorem decodeNeMatmul_optStride_jp {α : Type} {ws : Array DecodedWrite} {addr defVal : Nat}
    {cSome : DecodedWrite → Bool} {eSome : DecodedWrite → String}
    {pNone : Prop} [Decidable pNone] {eNone : String}
    {jp : Nat → Except String α} {r : α}
    (h : (match ws.find? (fun (x : DecodedWrite) => x.byteAddr == addr) with
      | some w => if cSome w = true then Except.error (eSome w) >>= jp else pure w.value.toNat >>= jp
      | none => if pNone then Except.error eNone >>= jp else pure defVal >>= jp) = .ok r) :
    ∃ sv,
      (match ws.find? (fun x => x.byteAddr == addr) with
       | some w => sv = w.value.toNat
       | none => sv = defVal) ∧
      jp sv = .ok r := by
  cases hf : ws.find? (fun x => x.byteAddr == addr) with
  | none =>
    rw [hf] at h; dsimp -zeta only at h
    by_cases hp : pNone
    · simp only [hp, ↓reduceIte] at h; cases h
    · simp only [hp, ↓reduceIte] at h
      obtain ⟨sv, hP, h⟩ := ex_bind_mf h; cases hP
      exact ⟨defVal, rfl, h⟩
  | some w =>
    rw [hf] at h; dsimp only at h
    cases hc : cSome w with
    | true => rw [ite_bool_true hc] at h; cases h
    | false =>
      rw [ite_bool_false hc] at h
      obtain ⟨sv, hP, h⟩ := ex_bind_mf h; cases hP
      exact ⟨w.value.toNat, rfl, h⟩

private theorem decodeNeMatmulPort_extract_aux (isDst : Bool)
    {info : HwxInfo} {ws : Array DecodedWrite} {b d n : Nat} :
    let (cfgA, cfgL, baseA, loA, hiA, plA, nA) :=
      if isDst then (regResCfg, resCfgMultiLayout, regResBase, regResBaseLo, regResBaseHi, regResDmaPlaneStride, regResDmaNStride)
      else (regSrc1Cfg, portCfgMultiLayout "src1Cfg", regSrc1Base, regSrc1BaseLo, regSrc1BaseHi, regSrc1DmaPlaneStride, regSrc1DmaNStride)
    ∀ {p : if isDst then NeMatmulDstPort else NeMatmulSrcPort},
      (match isDst, p with
       | true, dst => decodeNeMatmulDstPort info ws b d n = .ok dst
       | false, src => decodeNeMatmulSrcPort info ws b d n = .ok src) →
      let (tgtP, isL2P, baseP, plP, nP) := match isDst, p with
        | true, dst => (dst.target, dst.isL2, dst.base, dst.mStride, dst.nStride)
        | false, src => (src.target, src.isL2, src.base, src.kStride, src.nStride)
      ∃ cfgW mode, ws.find? (·.byteAddr == cfgA) = some cfgW ∧
        decodeFieldChecked cfgL cfgW.value "mode" = .ok mode ∧
        (mode = portModeL2 → tgtP = .l2 ∧ isL2P = true ∧
          ∃ wB, ws.find? (·.byteAddr == baseA) = some wB ∧ baseP = wB.value.toNat) ∧
        (mode ≠ portModeL2 → mode = portModeDma ∧ tgtP ≠ .l2 ∧ isL2P = false ∧
          ∃ wLo wHi slot tgt, ws.find? (·.byteAddr == loA) = some wLo ∧
            ws.find? (·.byteAddr == hiA) = some wHi ∧ wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
            resolveBarTarget info slot = .ok tgt ∧ baseP = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) ∧
            (match ws.find? (·.byteAddr == plA) with | some wp => plP = wp.value.toNat | none => plP = alignUp (2 * n) 64) ∧
            (match ws.find? (·.byteAddr == nA) with | some wn => nP = wn.value.toNat | none => nP = d * plP) ∧
            match tgt with | .surface s => tgtP = if isDst then .outputSurf s.sect.addr s.span.toNat else .inputSurf s.sect.addr s.span.toNat
                           | .scratch sc => tgtP = .scratch sc.size.toNat | _ => False) := by
  cases isDst <;> dsimp only <;> intro p hOk <;> simp only [Bool.false_eq_true, ↓reduceIte] at hOk ⊢ <;>
  · first | unfold decodeNeMatmulSrcPort at hOk | unfold decodeNeMatmulDstPort at hOk
    obtain ⟨vCfg, mode, _, hCfg, hMode, _, hOk⟩ := ProofHelpers.except_bind_3 hOk
    obtain ⟨cfgW, hfCfg, rfl⟩ := reg_eq_find hCfg; have hOk := (ex_ite_err hOk).2
    refine ⟨cfgW, mode, hfCfg, hMode, fun hL2Eq => ?_, fun hNe => ?_⟩
    · rw [ite_bool_true (beq_iff_eq.mpr hL2Eq)] at hOk
      obtain ⟨vB, hB, hOk⟩ := ex_bind_mf (ex_ite_prop_err hOk).2
      obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
      have hOk := (ex_ite_err hOk).2; dsimp -zeta only at hOk
      extract_lets -underBinder +onlyGivenNames expChs expBatch l2Bytes jpChs at hOk
      have hOk1 : jpChs () = .ok p := by
        first
        | (cases hC : ws.find? (fun x => x.byteAddr == regSrc1ChanStride) <;> rw [hC] at hOk)
        | (cases hC : ws.find? (fun x => x.byteAddr == regResChanStride) <;> rw [hC] at hOk)
        · exact (ex_ite_prop_err hOk).2
        · exact (ex_ite_err hOk).2
      dsimp -zeta only [jpChs] at hOk1
      cases (ex_ite_prop_err (ProofHelpers.except_ite_throw_2 (checkOptReg_ok hOk1)).2.2).2
      exact ⟨rfl, rfl, wB, hfB, rfl⟩
    · rw [ite_bool_false (beq_eq_false_iff_ne.mpr hNe)] at hOk
      cases hDma : (mode == portModeDma) with
      | false => rw [ite_bool_false hDma] at hOk; cases hOk
      | true =>
        rw [ite_bool_true hDma] at hOk; have hDmaEq : mode = portModeDma := beq_iff_eq.mp hDma
        obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
        obtain ⟨wLo, wHi, slot, hfLo, hfHi, hSl, hOk⟩ := dmaBasePair_match_ok (ex_ite_err hOk).2
        extract_lets -underBinder +onlyGivenNames jpSlot at hOk
        obtain ⟨hHiSl, hOk⟩ := ex_ite_err hOk; have hHiSlEq : wHi.barSlot = some slot := bne_eq_false_iff_eq.mp hHiSl
        dsimp -zeta only [jpSlot] at hOk; extract_lets -underBinder +onlyGivenNames base jpBase at hOk
        have hOk := (ex_ite_err hOk).2; dsimp -zeta only [jpBase] at hOk
        extract_lets -underBinder +onlyGivenNames rowBN at hOk
        have hOk1 := checkOptReg_ok hOk; dsimp -zeta only at hOk1
        extract_lets -underBinder +onlyGivenNames jpPl at hOk1
        obtain ⟨plSt, hPlSpec, hOk1⟩ := decodeNeMatmul_optStride_jp hOk1; dsimp -zeta only [jpPl] at hOk1
        extract_lets -underBinder +onlyGivenNames jpN at hOk1
        obtain ⟨nSt, hNSpec, hOk1⟩ := decodeNeMatmul_optStride_jp hOk1; dsimp -zeta only [jpN] at hOk1
        obtain ⟨tgt, hRes, hOk1⟩ := ex_bind_mf hOk1
        first
        | (obtain ⟨mt, hEq, hNeL2, hTgtMatch⟩ := dmaBarTarget_surfaceOrScratch_ok (isOutput := false)
             (P := fun mt => p = { target := mt, base := (wHi.value.toNat <<< 32) ||| wLo.value.toNat, nStride := nSt, kStride := plSt, isL2 := false }) hOk1
             (fun _ h => by cases (ex_ite_prop_err (ProofHelpers.except_ite_throw_2 h).2.2).2; rfl)
             (fun _ h => by cases (ex_ite_prop_err (ex_ite_err h).2).2; rfl)
           rw [hEq]
           exact ⟨hDmaEq, hNeL2, rfl, wLo, wHi, slot, tgt, hfLo, hfHi, hSl, hHiSlEq, hRes, rfl, hPlSpec, hNSpec, hTgtMatch⟩)
        | (obtain ⟨mt, hEq, hNeL2, hTgtMatch⟩ := dmaBarTarget_surfaceOrScratch_ok (isOutput := true)
             (P := fun mt => p = { target := mt, base := (wHi.value.toNat <<< 32) ||| wLo.value.toNat, nStride := nSt, mStride := plSt, isL2 := false }) hOk1
             (fun _ h => by cases (ex_ite_prop_err (ProofHelpers.except_ite_throw_2 h).2.2).2; rfl)
             (fun _ h => by cases (ex_ite_prop_err (ex_ite_err h).2).2; rfl)
           rw [hEq]
           exact ⟨hDmaEq, hNeL2, rfl, wLo, wHi, slot, tgt, hfLo, hfHi, hSl, hHiSlEq, hRes, rfl, hPlSpec, hNSpec, hTgtMatch⟩)

theorem decodeNeMatmulSrcPort_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {b k n : Nat} {src : NeMatmulSrcPort}
    (hOk : decodeNeMatmulSrcPort info ws b k n = .ok src) :
    ∃ cfgW mode,
      ws.find? (fun x => x.byteAddr == regSrc1Cfg) = some cfgW ∧
      decodeFieldChecked (portCfgMultiLayout "src1Cfg") cfgW.value "mode" = .ok mode ∧
      (mode = portModeL2 →
        src.target = .l2 ∧ src.isL2 = true ∧
        ∃ wB, ws.find? (fun x => x.byteAddr == regSrc1Base) = some wB ∧ src.base = wB.value.toNat) ∧
      (mode ≠ portModeL2 →
        mode = portModeDma ∧ src.target ≠ .l2 ∧ src.isL2 = false ∧
        ∃ wLo wHi slot tgt,
          ws.find? (fun x => x.byteAddr == regSrc1BaseLo) = some wLo ∧
          ws.find? (fun x => x.byteAddr == regSrc1BaseHi) = some wHi ∧
          wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
          resolveBarTarget info slot = .ok tgt ∧
          src.base = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) ∧
          (match ws.find? (fun x => x.byteAddr == regSrc1DmaPlaneStride) with
           | some wp => src.kStride = wp.value.toNat
           | none => src.kStride = alignUp (2 * n) 64) ∧
          (match ws.find? (fun x => x.byteAddr == regSrc1DmaNStride) with
           | some wn => src.nStride = wn.value.toNat
           | none => src.nStride = k * src.kStride) ∧
          match tgt with
          | .surface s => src.target = .inputSurf s.sect.addr s.span.toNat
          | .scratch sc => src.target = .scratch sc.size.toNat
          | _ => False) :=
  decodeNeMatmulPort_extract_aux false hOk

theorem decodeNeMatmulDstPort_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {b m n : Nat} {dst : NeMatmulDstPort}
    (hOk : decodeNeMatmulDstPort info ws b m n = .ok dst) :
    neMatmulDstStridesOk dst b m n ∧
    ∃ cfgW mode,
      ws.find? (fun x => x.byteAddr == regResCfg) = some cfgW ∧
      decodeFieldChecked resCfgMultiLayout cfgW.value "mode" = .ok mode ∧
      (mode = portModeL2 →
        dst.target = .l2 ∧ dst.isL2 = true ∧
        ∃ wB, ws.find? (fun x => x.byteAddr == regResBase) = some wB ∧ dst.base = wB.value.toNat) ∧
      (mode ≠ portModeL2 →
        mode = portModeDma ∧ dst.target ≠ .l2 ∧ dst.isL2 = false ∧
        ∃ wLo wHi slot tgt,
          ws.find? (fun x => x.byteAddr == regResBaseLo) = some wLo ∧
          ws.find? (fun x => x.byteAddr == regResBaseHi) = some wHi ∧
          wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
          resolveBarTarget info slot = .ok tgt ∧
          dst.base = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) ∧
          (match ws.find? (fun x => x.byteAddr == regResDmaPlaneStride) with
           | some wp => dst.mStride = wp.value.toNat
           | none => dst.mStride = alignUp (2 * n) 64) ∧
          (match ws.find? (fun x => x.byteAddr == regResDmaNStride) with
           | some wn => dst.nStride = wn.value.toNat
           | none => dst.nStride = m * dst.mStride) ∧
          match tgt with
          | .surface s => dst.target = .outputSurf s.sect.addr s.span.toNat
          | .scratch sc => dst.target = .scratch sc.size.toNat
          | _ => False) :=
  ⟨(decodeNeMatmulDstPort_props hOk).1, decodeNeMatmulPort_extract_aux true hOk⟩

theorem decodeNeMatmulSrcStage_some_extract {ws : Array DecodedWrite} {src : NeMatmulSrcPort}
    {k n stripW : Nat} {r : L2Range}
    (hOk : decodeNeMatmulSrcStage ws src k n stripW = .ok (some r)) :
    src.target ≠ .l2 ∧
    ∃ wB wR,
      ws.find? (fun x => x.byteAddr == regSrc1Base) = some wB ∧
      ws.find? (fun x => x.byteAddr == regSrc1RowStride) = some wR ∧
      r.lo = wB.value.toNat ∧ r.hi = r.lo + wR.value.toNat := by
  obtain ⟨hNe, hOk⟩ := decodeStage_nonL2_ok hOk
  obtain ⟨vB, _, vR, _, _, hB, _, hR, _, _, hOk⟩ := ProofHelpers.except_bind_5 hOk
  obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
  obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
  cases checkStageRange_bind_some_ok (ProofHelpers.except_ite_throw_3 hOk).2.2.2
  exact ⟨hNe, wB, wR, hfB, hfR, rfl, rfl⟩

theorem decodeNeMatmulDstStage_some_extract {target : Target} {ws : Array DecodedWrite}
    {dst : NeMatmulDstPort} {m n : Nat} {ctrl : NeMatmulCtrl} {r : L2Range}
    (hOk : decodeNeMatmulDstStage target ws dst m n ctrl = .ok (some r)) :
    dst.target ≠ .l2 ∧
    ∃ wCfg dirU wB,
      ws.find? (fun x => x.byteAddr == regResCfg) = some wCfg ∧
      decodeFieldChecked resCfgMultiLayout wCfg.value "direct" = .ok dirU ∧
      ws.find? (fun x => x.byteAddr == regResBase) = some wB ∧
      r.lo = wB.value.toNat ∧
      (dirU = 1 → r.hi = r.lo + neDirectResBytes ctrl.f ctrl.fat ctrl.wu 0) ∧
      (dirU ≠ 1 → ∃ wR, ws.find? (fun x => x.byteAddr == regResRowStride) = some wR ∧
        r.hi = r.lo + wR.value.toNat) := by
  obtain ⟨hNe, hOk⟩ := decodeStage_nonL2_ok hOk
  obtain ⟨vCfg, dirU, hCfg, hDir, hOk⟩ := ProofHelpers.except_bind_2 hOk
  obtain ⟨wCfg, hfCfg, rfl⟩ := reg_eq_find hCfg
  obtain ⟨hNotDirF, _, hOk⟩ := ProofHelpers.except_ite_throw_2 hOk
  have hD : (dirU == 1) = true := bne_eq_false_iff_eq.mp hNotDirF ▸ BEq.refl _
  obtain ⟨vB, hB, hOk⟩ := ex_bind_mf hOk
  obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
  cases checkStageRange_bind_some_ok hOk
  exact ⟨hNe, wCfg, dirU, wB, hfCfg, hDir, hfB, rfl, fun _ => rfl,
    fun hne => absurd (beq_iff_eq.mp hD) hne⟩

theorem decodeNeMatmulOp_extract {info : HwxInfo} {totalTasks taskId : Nat}
    {ws : Array DecodedWrite} {op : DecodedTaskOp}
    (hOk : decodeNeMatmulOp info totalTasks taskId ws = .ok op) :
    let isLast := taskId + 1 == totalTasks
    ∃ b m k n ctrl kern src dst srcStage? dstStage?,
      decodeNeMatmulDims ws = .ok (b, m, k, n) ∧
      decodeNeMatmulCtrl info.target ws taskId isLast b m n = .ok ctrl ∧
      decodeNeMatmulKernPort info ws taskId isLast b m k = .ok kern ∧
      decodeNeMatmulSrcPort info ws b k n = .ok src ∧
      decodeNeMatmulDstPort info ws b m n = .ok dst ∧
      decodeNeMatmulSrcStage ws src k n ctrl.stripW = .ok srcStage? ∧
      decodeNeMatmulDstStage info.target ws dst m n ctrl = .ok dstStage? ∧
      op = .neMatmul b m k n ctrl.scaleBits kern src dst srcStage? dstStage? := by
  intro isLast
  unfold decodeNeMatmulOp at hOk
  have hOk0 := (checkKnownRegs_ok hOk).2
  dsimp -zeta only at hOk0
  extract_lets -underBinder +onlyGivenNames jpRel at hOk0
  have hOk1 : jpRel () = .ok op := by
    cases hrel : ws.find? (fun w => info.relocPatchOffsets.contains w.payloadOffset.toUInt32) with
    | some _ => rw [hrel] at hOk0; cases hOk0
    | none => rw [hrel] at hOk0; exact hOk0
  dsimp -zeta only [jpRel] at hOk1
  obtain ⟨⟨b, m, k, n⟩, ctrl, hDims, hCtrl, hOk1⟩ := ProofHelpers.except_bind_2 hOk1
  obtain ⟨kern, src, dst, ⟨⟩, srcStage?, dstStage?, hKern, hSrc, hDst, _, hSS, hDS, hOk2⟩ :=
    ProofHelpers.except_bind_6 (checkOptReg_ok hOk1)
  obtain ⟨⟨⟩, _, hPure⟩ := ex_bind_mf hOk2
  cases hPure
  exact ⟨b, m, k, n, ctrl, kern, src, dst, srcStage?, dstStage?,
    hDims, hCtrl, hKern, hSrc, hDst, hSS, hDS, rfl⟩

/-- Soundness extraction for `Vane.Verify.vVerifyNeMatmulL2Resident`. -/
theorem vVerifyNeMatmulL2Resident_ok {ws : Array DecodedWrite} {b c n : Nat}
    {baseAddr chsAddr rowAddr rowAAddr rowBAddr : Nat}
    {baseName chsName rowName rowAName rowBName dimName l2Reason prefixMsg : String}
    {isWrite : Bool} {role : L2AccessRole} {acc : VerifiedL2Access}
    (hOk : vVerifyNeMatmulL2Resident ws b c n baseAddr chsAddr rowAddr rowAAddr rowBAddr
            baseName chsName rowName rowAName rowBName dimName l2Reason prefixMsg isWrite role = .ok acc) :
    ∃ wBase,
      ws.find? (fun x => x.byteAddr == baseAddr) = some wBase ∧
      acc = { lo := wBase.value.toNat
              hi := wBase.value.toNat + alignUp (b * (c * (2 * alignUp n 8))) 64
              isWrite := isWrite, role := role } := by
  unfold vVerifyNeMatmulL2Resident at hOk
  obtain ⟨wBase, hBW, hOk⟩ := ex_bind_mf hOk
  extract_lets -underBinder +onlyGivenNames l2B expChs expBatch l2Bytes jpChs at hOk
  have h1 : jpChs () = .ok acc := by
    cases hf : findDecodedWrite ws chsAddr with
    | some _ => rw [hf] at hOk; exact (ex_throw_ite hOk).2
    | none => rw [hf] at hOk; exact (ex_throw_ite_prop hOk).2
  dsimp -zeta only [jpChs] at h1
  extract_lets -underBinder +onlyGivenNames jpRow at h1
  have h2 : jpRow () = .ok acc := by
    cases hf : findDecodedWrite ws rowAddr with
    | some _ => rw [hf] at h1; exact (ex_throw_ite h1).2
    | none => rw [hf] at h1; exact h1
  dsimp -zeta only [jpRow] at h2
  obtain ⟨⟨⟩, _, hP⟩ := ex_bind_mf h2
  cases hP
  exact ⟨wBase, myRequireDecodedWrite_ok hBW, rfl⟩

private theorem vVerifyNeMatmulDmaStrides_opt_jp {α : Type} {ws : Array DecodedWrite} {addr defVal : Nat}
    {cSome : DecodedWrite → Bool} {eSome : DecodedWrite → String}
    {pNone : Prop} [Decidable pNone] {eNone : String}
    {jp : Nat → Except String α} {r : α}
    (h : (match ws.find? (fun (x : DecodedWrite) => x.byteAddr == addr) with
      | some w =>
        if cSome w = true then (throw (eSome w) : Except String Unit) >>= fun _ => pure w.value.toNat >>= jp
        else pure w.value.toNat >>= jp
      | none =>
        if pNone then (throw eNone : Except String Unit) >>= fun _ => pure defVal >>= jp
        else pure defVal >>= jp) = .ok r) :
    ∃ sv,
      (match ws.find? (fun x => x.byteAddr == addr) with
       | some w => sv = w.value.toNat
       | none => sv = defVal) ∧
      jp sv = .ok r := by
  cases hf : ws.find? (fun x => x.byteAddr == addr) with
  | some w =>
    rw [hf] at h; dsimp only at h
    obtain ⟨sv, hS, hJ⟩ := ex_bind_mf (ex_throw_ite h).2; cases hS
    exact ⟨w.value.toNat, rfl, hJ⟩
  | none =>
    rw [hf] at h; dsimp only at h
    obtain ⟨sv, hS, hJ⟩ := ex_bind_mf (ex_throw_ite_prop h).2; cases hS
    exact ⟨defVal, rfl, hJ⟩

/-- Elimination lemma for `Vane.Verify.vVerifyNeMatmulDmaStrides`. -/
theorem vVerifyNeMatmulDmaStrides_ok
    {ws : Array DecodedWrite} {b outerDim n off cap nAlign : Nat}
    {rowAddr planeAddr nAddr : Nat}
    {rowName planeName nName outerName dirLbl lbl prefixMsg : String}
    {planeSt nSt ext : Nat}
    (hOk : vVerifyNeMatmulDmaStrides ws b outerDim n off cap nAlign
            rowAddr planeAddr nAddr rowName planeName nName outerName dirLbl lbl prefixMsg =
          .ok (planeSt, nSt, ext)) :
    (match ws.find? (fun x => x.byteAddr == planeAddr) with
     | some wp => planeSt = wp.value.toNat
     | none => planeSt = alignUp (2 * n) 64) ∧
    (match ws.find? (fun x => x.byteAddr == nAddr) with
     | some wn => nSt = wn.value.toNat
     | none => nSt = outerDim * planeSt) ∧
    ext = (if b > 1 then (b - 1) * nSt else 0) + (outerDim - 1) * planeSt + alignUp (2 * n) 64 := by
  unfold vVerifyNeMatmulDmaStrides at hOk
  have hOk := (ex_throw_ite hOk).2
  dsimp -zeta only at hOk
  extract_lets -underBinder +onlyGivenNames rowBN jpR at hOk
  have h1 : jpR () = .ok (planeSt, nSt, ext) := by
    cases hf : findDecodedWrite ws rowAddr with
    | some _ => rw [hf] at hOk; exact (ex_throw_ite hOk).2
    | none => rw [hf] at hOk; exact hOk
  dsimp -zeta only [jpR] at h1
  extract_lets -underBinder +onlyGivenNames jpPl at h1
  obtain ⟨ps, hPsM, h2⟩ := vVerifyNeMatmulDmaStrides_opt_jp h1
  dsimp -zeta only [jpPl] at h2
  extract_lets -underBinder +onlyGivenNames jpN at h2
  obtain ⟨ns, hNsM, h3⟩ := vVerifyNeMatmulDmaStrides_opt_jp h2
  dsimp -zeta only [jpN] at h3
  cases (ex_throw_ite_prop h3).2
  exact ⟨hPsM, hNsM, rfl⟩

end Vane.Proofs
