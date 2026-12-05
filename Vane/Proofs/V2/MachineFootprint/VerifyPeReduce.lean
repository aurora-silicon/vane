module

public import Vane.Proofs.V2.MachineFootprint.VerifyCommon
import all Vane.Verify

public section

/-!
# PE Reduce Op-Family Footprint Containment (`verifyPeReduceTaskMulti_footprint`)
-/

namespace Vane.Proofs.V2

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs

private theorem peRed_axis_stride_eq
    {ws : Array DecodedWrite} {ext addr sVal sv : Nat}
    {mReq : Except String DecodedWrite}
    {cGt : DecodedWrite → Bool} {eGt : DecodedWrite → String}
    {cLe : Bool} {eLe : String}
    (hGt : ext > 1 → ∃ wx, ws.find? (fun w => w.byteAddr == addr) = some wx ∧ sVal = wx.value.toNat)
    (hLe : ext ≤ 1 → sVal = 0)
    (hAx :
      (if ext > 1 then do
         let wr ← mReq
         if cGt wr then throw (eGt wr)
         pure wr.value.toNat
       else do
         if cLe then throw eLe
         pure 0) = .ok sv)
    (hmReq : ∀ wr, mReq = .ok wr → ws.find? (fun w => w.byteAddr == addr) = some wr) :
    sVal = sv := by
  by_cases h : ext > 1
  · simp only [h, ↓reduceIte] at hAx
    obtain ⟨wr, hwr, hAx⟩ := ex_bind_mf hAx
    have ⟨_, hAx⟩ := ex_throw_ite hAx
    simp only [pure, Except.pure, Except.ok.injEq] at hAx; subst hAx
    obtain ⟨wx, hfwx, hval⟩ := hGt h
    have hfwr := hmReq wr hwr
    rw [hfwr] at hfwx; cases hfwx; exact hval
  · simp only [h, ↓reduceIte] at hAx
    have ⟨_, hAx⟩ := ex_throw_ite hAx
    simp only [pure, Except.pure, Except.ok.injEq] at hAx; subst hAx
    exact hLe (by omega)

private theorem peRed_resTgt_step
    {info : HwxInfo} {ws : Array DecodedWrite} {mResV : UInt32} {resIsL2 direct : Bool}
    {dst : PeRedDstPort} {fp : VerifiedTaskFootprint}
    {mOmit : Except String Unit}
    {eDir : String}
    {mBp : Except String (UInt8 × BarTarget × Nat × Nat)}
    {sC1 sC2 sC3 : ValidatedSurface → Bool}
    {sE1 sE2 sE3 : (UInt8 × BarTarget × Nat × Nat) → ValidatedSurface → String}
    {scC1 scC2 : (UInt8 × BarTarget × Nat × Nat) → Bool}
    {scE1 scE2 othE : (UInt8 × BarTarget × Nat × Nat) → String}
    {k : Option (UInt8 × BarTarget × Nat) → Except String VerifiedTaskFootprint}
    (hResIsL2 : resIsL2 = (mResV == portModeL2))
    (hResDma : mResV ≠ portModeL2 →
      ∃ wLo wHi slot tgt,
        ws.find? (fun w => w.byteAddr == regResBaseLo) = some wLo ∧
        ws.find? (fun w => w.byteAddr == regResBaseHi) = some wHi ∧
        wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
        resolveBarTarget info slot = .ok tgt ∧
        dst.base = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) ∧
        match tgt with
        | .surface s => dst.target = .outputSurf s.sect.addr s.span.toNat
        | .scratch sc => dst.target = .scratch sc.size.toNat
        | _ => False)
    (hVer :
      (if resIsL2 then do
         mOmit
         let r ← (pure none : Except String (Option (UInt8 × BarTarget × Nat)))
         k r
       else do
         if !direct then throw eDir
         let x ← mBp
         match x.2.1 with
         | .surface s =>
           if sC1 s then throw (sE1 x s)
           if sC2 s then throw (sE2 x s)
           if sC3 s then throw (sE3 x s)
           let r ← (pure (some (x.1, x.2.1, x.2.2.1)) : Except String (Option (UInt8 × BarTarget × Nat)))
           k r
         | .scratch _ =>
           if scC1 x then throw (scE1 x)
           if scC2 x then throw (scE2 x)
           let r ← (pure (some (x.1, x.2.1, x.2.2.1)) : Except String (Option (UInt8 × BarTarget × Nat)))
           k r
         | _ =>
           let r ← (throw (othE x) : Except String (Option (UInt8 × BarTarget × Nat)))
           k r) = .ok fp)
    (hBpOk : ∀ slot tgt off hi, mBp = .ok (slot, tgt, off, hi) →
      ∃ wLo wHi,
        ws.find? (fun w => w.byteAddr == regResBaseLo) = some wLo ∧
        ws.find? (fun w => w.byteAddr == regResBaseHi) = some wHi ∧
        wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
        resolveBarTarget info slot = .ok tgt ∧
        off = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat)) :
    ∃ rTgt,
      (resIsL2 = true → rTgt = none) ∧
      (resIsL2 = false → ∃ slot tgt off, rTgt = some (slot, tgt, off) ∧
        resolveBarTarget info slot = .ok tgt ∧
        dst.base = off ∧
        match tgt with
        | .surface s => dst.target = .outputSurf s.sect.addr s.span.toNat
        | .scratch sc => dst.target = .scratch sc.size.toNat
        | _ => False) ∧
      k rTgt = .ok fp := by
  cases hRL2 : resIsL2 with
  | true =>
    simp -zeta only [hRL2, ↓reduceIte] at hVer
    obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer
    obtain ⟨_, hP, hVer⟩ := ex_bind_mf hVer; cases hP
    exact ⟨none, fun _ => rfl, (fun hc => by cases hc), hVer⟩
  | false =>
    simp -zeta only [hRL2, Bool.false_eq_true, ↓reduceIte] at hVer
    have ⟨_, hVer⟩ := ex_throw_ite hVer
    obtain ⟨⟨slot, tgt, off, hi⟩, hBp, hVer⟩ := ex_bind_mf hVer
    obtain ⟨wLo, wHi, hfLo, hfHi, hSLo, hSHi, hResT, hOff⟩ := hBpOk slot tgt off hi hBp
    have hNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hRL2)
    obtain ⟨wLo', wHi', slot', tgt', hfLo', hfHi', hSLo', hSHi', hResT', hBR, hTgtMatch⟩ := hResDma hNe
    rw [hfLo] at hfLo'; cases hfLo'; rw [hfHi] at hfHi'; cases hfHi'
    rw [hSLo] at hSLo'; cases hSLo'; rw [hResT] at hResT'; cases hResT'
    cases tgt with
    | surface s =>
      dsimp -zeta only at hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      obtain ⟨_, hP, hVer⟩ := ex_bind_mf hVer; cases hP
      exact ⟨some (slot, .surface s, off), (fun hc => by cases hc),
        fun _ => ⟨slot, .surface s, off, rfl, hResT, hBR.trans hOff.symm, hTgtMatch⟩,
        hVer⟩
    | scratch sc =>
      dsimp -zeta only at hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      obtain ⟨_, hP, hVer⟩ := ex_bind_mf hVer; cases hP
      exact ⟨some (slot, .scratch sc, off), (fun hc => by cases hc),
        fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hBR.trans hOff.symm, hTgtMatch⟩,
        hVer⟩
    | kernel _ => exact False.elim hTgtMatch
    | configZero => exact False.elim hTgtMatch

theorem verifyPeReduceTaskMulti_footprint
    {n t : Nat} {hpNe hpPe : Bool} {info : HwxInfo}
    {task : DecodedTask} {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    (hVer : verifyPeReduceTaskMulti n hpNe hpPe info task = .ok fp)
    (hRed : decodePeReduceOp info task.writes = .ok op) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  obtain ⟨_, sN, sC, sH, sD, w, th, kind, src, dst, srcStage?, dstStage?,
    hDims, hTh, hSrc, hDst, hSSL2, hSSSome, hDSL2, hDSSome, rfl⟩ :=
    decodePeReduceOp_extract hRed
  unfold verifyPeReduceTaskMulti at hVer
  obtain ⟨⟨vTaskId, _, h7⟩, ⟨⟩, ⟨⟩, _, _, _, hVer⟩ := ex_bind_3 hVer
  obtain ⟨wWin, wHin, wCin, wDin, wBatchN, hWinW, hHinW, hCinW, hDinW, hBatchNW, hVer⟩ := ex_bind_5 hVer
  obtain ⟨wWout, wHout, wCout, wDout, wTH, _, _, _, _, hThW, hVer⟩ := ex_bind_5 hVer
  obtain ⟨wPeCommon, wPeTile, wTargetCfg, _, _, _, hVer⟩ := ex_bind_3 hVer
  have hfWin := myRequireDecodedWrite_ok hWinW
  have hfHin := myRequireDecodedWrite_ok hHinW
  have hfCin := myRequireDecodedWrite_ok hCinW
  have hfDin := myRequireDecodedWrite_ok hDinW
  have hfBatchN := myRequireDecodedWrite_ok hBatchNW
  have hfTh := myRequireDecodedWrite_ok hThW
  clear hWinW hHinW hCinW hDinW hBatchNW hThW
  obtain ⟨winU, hinU, dinU, batchNU, hWinU, hHinU, hDinU, hBatchNU, hVer⟩ := ex_bind_4 hVer
  obtain ⟨_, _, _, thU, _, _, _, hThU, hVer⟩ := ex_bind_4 hVer
  have ⟨_, hVer⟩ := ex_throw_ite hVer
  have ⟨_, hVer⟩ := ex_throw_ite hVer
  have ⟨_, hVer⟩ := ex_throw_ite hVer
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer -- peMode
  have ⟨_, hVer⟩ := ex_throw_ite hVer -- peMode != reduce
  obtain ⟨kU, _, hVer⟩ := ex_bind_mf hVer -- k
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer -- m
  have ⟨_, hVer⟩ := ex_throw_ite hVer
  have ⟨_, hVer⟩ := ex_throw_ite hVer
  have ⟨_, hVer⟩ := ex_throw_ite hVer
  dsimp -zeta only at hVer
  obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer -- validateWordBits
  extract_lets -underBinder +onlyGivenNames legalOp jpLeg at hVer
  have hVerL : jpLeg () = Except.ok fp := by
    split at hVer
    · obtain ⟨_, hE, _⟩ := ex_bind_mf hVer; cases hE
    · exact hVer
  dsimp -zeta only [jpLeg] at hVerL; clear hVer legalOp; try clear jpLeg
  extract_lets -underBinder +onlyGivenNames cmpW jpCmp at hVerL
  have hVerCmp : jpCmp () = Except.ok fp := by
    cases hcw : cmpW with
    | none =>
      simp -zeta only [hcw] at hVerL
      split at hVerL
      · split at hVerL
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVerL
        · split at hVerL
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVerL
          · exact hVerL
      · split at hVerL
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVerL
        · split at hVerL
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVerL
          · exact hVerL
    | some wc =>
      simp -zeta only [hcw] at hVerL
      split at hVerL
      · split at hVerL
        · exact (ex_throw_ite hVerL).2
        · split at hVerL
          · exact (ex_throw_ite hVerL).2
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVerL
      · split at hVerL
        · exact (ex_throw_ite hVerL).2
        · split at hVerL
          · exact (ex_throw_ite hVerL).2
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVerL
  dsimp -zeta only [jpCmp] at hVerCmp; clear hVerL; try clear cmpW jpCmp
  have ⟨_, hVerCmp⟩ := ex_throw_ite hVerCmp
  have ⟨_, hVerCmp⟩ := ex_throw_ite hVerCmp
  obtain ⟨wSrc1Cfg, hS1CfgW, hVerCmp⟩ := ex_bind_mf hVerCmp
  have hfS1Cfg := myRequireDecodedWrite_ok hS1CfgW; clear hS1CfgW
  obtain ⟨src1Cfg, hS1Cfg, hVerCmp⟩ := ex_bind_mf hVerCmp
  obtain ⟨m1V, _, _, _, _, hm1V, hS1CfgEq⟩ := myDecodeSrcPortCfgGen_eq hS1Cfg
  clear hS1Cfg
  extract_lets -underBinder +onlyGivenNames jpS2Cfg at hVerCmp
  have hVer1 : jpS2Cfg () = Except.ok fp := by
    cases hFirst : (task.taskIndex == 0) with
    | true =>
      simp -zeta only [hFirst, ↓reduceIte] at hVerCmp
      obtain ⟨_, _, hVerCmp⟩ := ex_bind_mf hVerCmp
      exact (ex_throw_ite hVerCmp).2
    | false =>
      simp -zeta only [hFirst, Bool.false_eq_true, ↓reduceIte] at hVerCmp
      obtain ⟨⟨⟩, _, hVerCmp⟩ := ex_bind_mf hVerCmp
      exact hVerCmp
  dsimp -zeta only [jpS2Cfg] at hVer1; clear hVerCmp; try clear jpS2Cfg
  obtain ⟨wResCfg, hResCfgW, hVer1⟩ := ex_bind_mf hVer1
  have hfResCfg := myRequireDecodedWrite_ok hResCfgW; clear hResCfgW
  obtain ⟨⟨resIsL2, direct⟩, hResCfg, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨mResV, dirU, hmResV, hDirU, hResIsL2, hDirectEq⟩ := myDecodeResPortCfg_ok hResCfg
  clear hResCfg
  -- Match decoded dims, th, ports
  obtain ⟨wW', winU', wH', hinU', wC', wD', dinU', wN', batchNU',
    hfW', hWin', rfl, hfH', hHin', rfl, hfC', rfl, hfD', hDin', rfl, hfN', hBatchN', rfl⟩ :=
    decodePeReduceDims_extract hDims
  obtain ⟨wT', thU', hfT', hThU', rfl⟩ := decodeTh_extract hTh
  rw [hfWin] at hfW'; cases hfW'; rw [hWinU] at hWin'; cases hWin'
  rw [hfHin] at hfH'; cases hfH'; rw [hHinU] at hHin'; cases hHin'
  rw [hfCin] at hfC'; cases hfC'
  rw [hfDin] at hfD'; cases hfD'; rw [hDinU] at hDin'; cases hDin'
  rw [hfBatchN] at hfN'; cases hfN'; rw [hBatchNU] at hBatchN'; cases hBatchN'
  rw [hfTh] at hfT'; cases hfT'; rw [hThU] at hThU'; cases hThU'
  obtain ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩ := decodePeRedSrcPort_extract hSrc
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  obtain ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩ := decodePeRedDstPort_extract hDst
  rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
  clear hDims hTh hSrc hDst hfWin hWinU hfHin hHinU hfCin hfDin hDinU hfBatchN hBatchNU hfTh hThU hfS1Cfg hm1V hfResCfg hmResV hDirU hDirectEq
  -- Resolve `src1DmaTarget?`
  extract_lets -underBinder +onlyGivenNames dramAccs0 sync0 jpS1Tgt at hVer1
  obtain ⟨hS1IsL2, hVer1⟩ := ex_ite_infer_cond hVer1 (b := (m1V == portModeL2)) (by subst hS1CfgEq; rfl)
  obtain ⟨src1DmaTgt?, hS1TgtL2, hS1TgtDma, hVer2⟩ :=
    vResolveDmaTarget32_step (isOut := false) (loAddr := regSrc1BaseLo) (hiAddr := regSrc1BaseHi) (k := jpS1Tgt)
      rfl (fun hne => (hS1DmaEx hne).2.2.2.2.2.2.2.2.2.2.2) hVer1 (by intro _ _ _ _ h; exact myResolveBasePair_ok h)
  dsimp -zeta only [jpS1Tgt] at hVer2; clear hVer1; try clear jpS1Tgt
  -- Resolve `resDmaTarget?`
  extract_lets -underBinder +onlyGivenNames jpResTgt at hVer2
  obtain ⟨resDmaTgt?, hResTgtL2, hResTgtDma, hVer3⟩ :=
    peRed_resTgt_step (k := jpResTgt) hResIsL2 (fun hne => (hResDmaEx hne).2.2.2.2.2.2.2) hVer2
      (by intro _ _ _ _ h; exact myResolveBasePair_ok h)
  dsimp -zeta only [jpResTgt] at hVer3; clear hVer2; try clear jpResTgt
  -- L2 accesses (`src1`, `res`)
  extract_lets -underBinder +onlyGivenNames l2Accs0 at hVer3
  obtain ⟨wSrc1Base, hS1BW, hVer3⟩ := ex_bind_mf hVer3
  have hfS1B := myRequireDecodedWrite_ok hS1BW; clear hS1BW
  extract_lets -underBinder +onlyGivenNames s1L2B jpL2_1 at hVer3
  have hVer3 := (ex_ite_infer_cond hVer3 hS1IsL2).2
  have hStepL2_1 :
      ∃ (l2_1 : Array VerifiedL2Access),
        (src.target = .l2 →
          ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.lo ≤ src.base ∧
            src.base + src.extent batchNU.toNat wCin.value.toNat hinU.toNat dinU.toNat winU.toNat ≤ a.hi) ∧
        (∀ r, srcStage? = some r →
          ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
        jpL2_1 () l2_1 = .ok fp := by
    cases hL2 : (m1V == portModeL2) with
    | true =>
      simp -zeta only [hL2, ↓reduceIte] at hVer3
      have hModeL2 : m1V = portModeL2 := beq_iff_eq.mp hL2
      obtain ⟨hTgtL2, hIsL2, wB', hfB', hB, hC1, hC0, hH1, hH0, hD1, hD0, hN1, hN0⟩ := hS1L2Ex hModeL2
      rw [hfS1B] at hfB'; cases hfB'
      extract_lets -underBinder +onlyGivenNames inCh checkL2Axis at hVer3
      obtain ⟨strC, strH, strD, strN, hSC, hSH, hSD, hSN, hVer3⟩ := ex_bind_4 hVer3
      have hEqC := peRed_axis_stride_eq hC1 hC0 hSC (by intro _ h; exact myRequireDecodedWrite_ok h)
      have hEqH := peRed_axis_stride_eq hH1 hH0 hSH (by intro _ h; exact myRequireDecodedWrite_ok h)
      have hEqD := peRed_axis_stride_eq hD1 hD0 hSD (by intro _ h; exact myRequireDecodedWrite_ok h)
      have hEqN := peRed_axis_stride_eq hN1 hN0 hSN (by intro _ h; exact myRequireDecodedWrite_ok h)
      refine ⟨_, ?_, ?_, hVer3⟩
      · intro _
        refine ⟨_, mem_toList_push_right _ _, trivial, by simp [s1L2B, hB], ?_⟩
        rw [PeRedSrcPort.extent, hIsL2, hB, hEqC, hEqH, hEqD, hEqN]
        exact Nat.le_refl _
      · intro r hr
        have hNone := hSSL2 hTgtL2; rw [hNone] at hr; cases hr
    | false =>
      simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer3
      obtain ⟨_, wSrc1Row, _, _, _, hS1RW, _, _, hVer3⟩ := ex_bind_4 hVer3
      have hfS1R := myRequireDecodedWrite_ok hS1RW
      have ⟨_, hVer3⟩ := ex_throw_ite hVer3
      have ⟨hRowEq, hVer3⟩ := ex_throw_ite hVer3
      have ⟨_, hVer3⟩ := ex_throw_ite hVer3
      have ⟨_, hVer3⟩ := ex_throw_ite hVer3
      have hRowVal : wSrc1Row.value.toNat =
          wCin.value.toNat * dinU.toNat * (2 * min (alignUp winU.toNat 8) (max ((1 : Nat) <<< kU.toNat) 32)) :=
        bne_eq_false_iff_eq.mp hRowEq
      have hModeNe : m1V ≠ portModeL2 := beq_eq_false_iff_ne.mp hL2
      have hTgtNe := (hS1DmaEx hModeNe).2.1
      refine ⟨_, ?_, ?_, hVer3⟩
      · intro hEq; exact absurd hEq hTgtNe
      · intro r hr
        obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ := hSSSome r hr
        rw [hfS1B] at hfB'; cases hfB'; rw [hfS1R] at hfR'; cases hfR'
        refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [s1L2B, hLo], ?_⟩
        rw [hHi, hRowVal]; exact Nat.le_refl _
  obtain ⟨l2_1, hL2_1_res, hL2_1_stg, hVer4⟩ := hStepL2_1
  dsimp -zeta only [jpL2_1] at hVer4; clear hVer3; try clear s1L2B l2Accs0 hfS1B hSSL2 hSSSome jpL2_1
  obtain ⟨wResBase, hResBW, hVer4⟩ := ex_bind_mf hVer4
  have hfResB := myRequireDecodedWrite_ok hResBW; clear hResBW
  extract_lets -underBinder +onlyGivenNames resL2B jpL2_2 at hVer4
  have hStepL2_2 :
      ∃ (l2_2 : Array VerifiedL2Access),
        (∀ x ∈ l2_1.toList, x ∈ l2_2.toList) ∧
        (dst.target = .l2 →
          ∃ a ∈ l2_2.toList, l2OpTouches (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ dst.base ∧
            dst.base + dst.extent batchNU.toNat wCin.value.toNat ≤ a.hi) ∧
        (∀ r, dstStage? = some r →
          ∃ a ∈ l2_2.toList, l2OpTouches (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
        jpL2_2 () l2_2 = .ok fp := by
    cases hL2 : resIsL2 with
    | true =>
      simp -zeta only [hL2, ↓reduceIte] at hVer4
      obtain ⟨⟨⟩, _, hVer4⟩ := ex_bind_mf hVer4
      extract_lets -underBinder +onlyGivenNames jpRC at hVer4
      have hVerA : jpRC () = .ok fp := by
        split at hVer4
        · obtain ⟨_, _, hVer4⟩ := ex_bind_mf hVer4
          exact (ex_throw_ite hVer4).2
        · obtain ⟨⟨⟩, _, hVer4⟩ := ex_bind_mf hVer4; exact hVer4
      dsimp -zeta only [jpRC] at hVerA; clear hVer4; try clear jpRC
      extract_lets -underBinder +onlyGivenNames jpRN at hVerA
      have hVerB : jpRN () = .ok fp := by
        split at hVerA
        · obtain ⟨_, _, hVerA⟩ := ex_bind_mf hVerA
          exact (ex_throw_ite hVerA).2
        · obtain ⟨⟨⟩, _, hVerA⟩ := ex_bind_mf hVerA; exact hVerA
      dsimp -zeta only [jpRN] at hVerB; clear hVerA; try clear jpRN
      have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hL2)
      obtain ⟨hTgtL2, hIsL2, wB', hfB', hB⟩ := hResL2Ex hModeL2
      rw [hfResB] at hfB'; cases hfB'
      refine ⟨_, fun _ hx => mem_toList_push_left hx, ?_, ?_, hVerB⟩
      · intro _
        refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hB], ?_⟩
        rw [PeRedDstPort.extent, hIsL2, hB]; exact Nat.le_refl _
      · intro r hr
        have hNone := hDSL2 hTgtL2; rw [hNone] at hr; cases hr
    | false =>
      simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer4
      obtain ⟨⟨⟩, _, hVer4⟩ := ex_bind_mf hVer4
      have hModeNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hL2)
      have hTgtNe := (hResDmaEx hModeNe).2.1
      refine ⟨_, fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer4⟩
      · intro hEq; exact absurd hEq hTgtNe
      · intro r hr
        obtain ⟨_, wB', hfB', hLo, hHi⟩ := hDSSome r hr
        rw [hfResB] at hfB'; cases hfB'
        refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hLo], ?_⟩
        rw [hHi]; exact Nat.le_refl _
  obtain ⟨l2_2, hL2_12, hL2_2_res, hL2_2_stg, hVer5⟩ := hStepL2_2
  dsimp -zeta only [jpL2_2] at hVer5; clear hVer4; try clear resL2B hfResB hDSL2 hDSSome jpL2_2
  obtain ⟨⟨⟩, _, hVer5⟩ := ex_bind_mf hVer5 -- vCheckTaskL2Accesses
  -- DRAM accesses (`src1Dma`, `resDma`)
  extract_lets -underBinder +onlyGivenNames jpD1 at hVer5
  have hStepD1 :
      ∃ (d1 : Array VerifiedDramAccess) (sy1 : TaskSyncInfo),
        (src.target ≠ .l2 →
          ∃ a ∈ d1.toList, (.s1 t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) src.target a.resource ∧
            a.isWrite = false ∧ a.lo ≤ src.base ∧
            src.base + src.extent batchNU.toNat wCin.value.toNat hinU.toNat dinU.toNat winU.toNat ≤ a.hi) ∧
        jpD1 () d1 sy1 = .ok fp := by
    by_cases hMode : m1V = portModeL2
    · have hNone := hS1TgtL2 (beq_iff_eq.mpr hMode)
      cases src1DmaTgt? with
      | none => exact ⟨dramAccs0, sync0, fun hne => absurd (hS1L2Ex hMode).1 hne, hVer5⟩
      | some _ => cases hNone
    · obtain ⟨slot, tgt, off, hSome, hResT, hB1, hTgtMatch⟩ := hS1TgtDma (beq_eq_false_iff_ne.mpr hMode)
      obtain ⟨_, _, hIsL2F, hH1, hH0, hC1, hC0, hD1, hD0, hN1, hN0, _⟩ := hS1DmaEx hMode
      cases src1DmaTgt? with
      | none => cases hSome
      | some v =>
        cases hSome; dsimp -zeta only at hVer5
        obtain ⟨⟨_, _⟩, _, hVer5⟩ := ex_bind_mf hVer5
        obtain ⟨_, _, hVer5⟩ := ex_bind_mf hVer5
        have ⟨_, hVer5⟩ := ex_throw_ite hVer5
        have ⟨_, hVer5⟩ := ex_throw_ite hVer5
        dsimp -zeta only at hVer5
        extract_lets -underBinder +onlyGivenNames rs checkDmaAxis at hVer5
        obtain ⟨dH, dC, dD, dN, hDH', hDC', hDD', hDN', hVer5⟩ := ex_bind_4 hVer5
        have ⟨_, hVer5⟩ := ex_throw_ite_prop hVer5
        have hEqH := peRed_axis_stride_eq hH1 hH0 hDH' (by intro _ h; exact myRequireDecodedWrite_ok h)
        have hEqC := peRed_axis_stride_eq hC1 hC0 hDC' (by intro _ h; exact myRequireDecodedWrite_ok h)
        have hEqD := peRed_axis_stride_eq hD1 hD0 hDD' (by intro _ h; exact myRequireDecodedWrite_ok h)
        have hEqN := peRed_axis_stride_eq hN1 hN0 hDN' (by intro _ h; exact myRequireDecodedWrite_ok h)
        have hExtEq : src.extent batchNU.toNat wCin.value.toNat hinU.toNat dinU.toNat winU.toNat =
            (hinU.toNat - 1) * dH + (wCin.value.toNat - 1) * dC + (dinU.toNat - 1) * dD +
              (batchNU.toNat - 1) * dN + alignUp (2 * winU.toNat) 64 := by
          rw [PeRedSrcPort.extent, hIsL2F, hEqH, hEqC, hEqD, hEqN]; rfl
        cases tgt with
        | surface s =>
          refine ⟨_, _, ?_, hVer5⟩
          intro _
          refine ⟨_, mem_toList_push_right _ _, rfl, ?_, rfl, ?_, ?_⟩
          · dsimp only; rw [hTgtMatch]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩
          · dsimp only; rw [hB1]; exact Nat.le_refl _
          · dsimp only; rw [hB1, hExtEq]; exact Nat.le_refl _
        | scratch sc =>
          refine ⟨_, _, ?_, hVer5⟩
          intro _
          refine ⟨_, mem_toList_push_right _ _, rfl, by dsimp only; rw [hTgtMatch]; rfl, rfl, ?_, ?_⟩
          · dsimp only; rw [hB1]; exact Nat.le_refl _
          · dsimp only; rw [hB1, hExtEq]; exact Nat.le_refl _
        | kernel _ => exact False.elim hTgtMatch
        | configZero => exact False.elim hTgtMatch
  obtain ⟨d1, _, hD1Cov, hVer6⟩ := hStepD1
  dsimp -zeta only [jpD1] at hVer6; clear hVer5; try clear dramAccs0 sync0 src1DmaTgt? hS1TgtL2 hS1TgtDma hS1L2Ex hS1DmaEx jpD1
  extract_lets -underBinder +onlyGivenNames jpD2 at hVer6
  have hStepD2 :
      ∃ (d2 : Array VerifiedDramAccess),
        (∀ x ∈ d1.toList, x ∈ d2.toList) ∧
        (dst.target ≠ .l2 →
          ∃ a ∈ d2.toList, (.r t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) dst.target a.resource ∧
            a.isWrite = true ∧ a.lo ≤ dst.base ∧
            dst.base + dst.extent batchNU.toNat wCin.value.toNat ≤ a.hi) ∧
        jpD2 () d2 = .ok fp := by
    cases hRL2 : resIsL2 with
    | true =>
      have hNone := hResTgtL2 hRL2
      have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hRL2)
      cases resDmaTgt? with
      | none => exact ⟨d1, fun _ hx => hx, fun hne => absurd (hResL2Ex hModeL2).1 hne, hVer6⟩
      | some _ => cases hNone
    | false =>
      obtain ⟨slot, tgt, off, hSome, hResT, hBR, hTgtMatch⟩ := hResTgtDma hRL2
      have hModeNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hRL2)
      obtain ⟨_, _, hIsL2F, hC1, hC0, hN1, hN0, _⟩ := hResDmaEx hModeNe
      cases resDmaTgt? with
      | none => cases hSome
      | some v =>
        cases hSome; dsimp -zeta only at hVer6
        obtain ⟨czTgt, _, hVer6⟩ := ex_bind_mf hVer6
        extract_lets -underBinder +onlyGivenNames jpCz at hVer6
        have hVerCz : jpCz () = Except.ok fp := by
          cases czTgt <;> first | exact hVer6 | simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer6
        dsimp -zeta only [jpCz] at hVerCz; clear hVer6; try clear jpCz
        obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVerCz
        have ⟨_, hVer6⟩ := ex_throw_ite hVer6
        obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6
        have ⟨_, hVer6⟩ := ex_throw_ite hVer6
        obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6
        have ⟨_, hVer6⟩ := ex_throw_ite hVer6
        obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6
        have ⟨_, hVer6⟩ := ex_throw_ite hVer6
        obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6
        have ⟨_, hVer6⟩ := ex_throw_ite hVer6
        have ⟨_, hVer6⟩ := ex_throw_ite hVer6
        obtain ⟨⟨⟩, _, hVer6⟩ := ex_bind_mf hVer6
        extract_lets -underBinder +onlyGivenNames jpOutC at hVer6
        have hOutCEx : ∃ outC, dst.cStride = outC ∧ jpOutC outC = Except.ok fp := by
          by_cases hgt : wCin.value.toNat > 1
          · simp -zeta only [hgt, ↓reduceIte] at hVer6
            obtain ⟨wr, hwr, hVer6⟩ := ex_bind_mf hVer6
            have hfwr := myRequireDecodedWrite_ok hwr
            have ⟨_, hVer6⟩ := ex_throw_ite hVer6
            obtain ⟨v, hv, hVer6⟩ := ex_bind_mf hVer6; cases hv
            obtain ⟨wx, hfwx, hval⟩ := hC1 hgt
            rw [hfwr] at hfwx; cases hfwx
            exact ⟨wr.value.toNat, hval, hVer6⟩
          · simp -zeta only [hgt, ↓reduceIte] at hVer6
            obtain ⟨⟨⟩, _, hVer6⟩ := ex_bind_mf hVer6
            obtain ⟨v, hv, hVer6⟩ := ex_bind_mf hVer6; cases hv
            exact ⟨0, hC0 (by omega), hVer6⟩
        obtain ⟨outC, hEqC, hVer6⟩ := hOutCEx
        dsimp -zeta only [jpOutC] at hVer6
        extract_lets -underBinder +onlyGivenNames jpOutN at hVer6
        have hOutNEx : ∃ outN, dst.nStride = outN ∧ jpOutN outN = Except.ok fp := by
          by_cases hgt : batchNU.toNat > 1
          · simp -zeta only [hgt, ↓reduceIte] at hVer6
            obtain ⟨wr, hwr, hVer6⟩ := ex_bind_mf hVer6
            have hfwr := myRequireDecodedWrite_ok hwr
            have ⟨_, hVer6⟩ := ex_throw_ite hVer6
            obtain ⟨v, hv, hVer6⟩ := ex_bind_mf hVer6; cases hv
            obtain ⟨wx, hfwx, hval⟩ := hN1 hgt
            rw [hfwr] at hfwx; cases hfwx
            exact ⟨wr.value.toNat, hval, hVer6⟩
          · simp -zeta only [hgt, ↓reduceIte] at hVer6
            obtain ⟨⟨⟩, _, hVer6⟩ := ex_bind_mf hVer6
            obtain ⟨v, hv, hVer6⟩ := ex_bind_mf hVer6; cases hv
            exact ⟨0, hN0 (by omega), hVer6⟩
        obtain ⟨outN, hEqN, hVer6⟩ := hOutNEx
        dsimp -zeta only [jpOutN] at hVer6
        have ⟨_, hVer6⟩ := ex_throw_ite_prop hVer6
        have hExtEq : dst.extent batchNU.toNat wCin.value.toNat = (wCin.value.toNat - 1) * outC + (batchNU.toNat - 1) * outN + 64 := by
          rw [PeRedDstPort.extent, hIsL2F, hEqC, hEqN]; rfl
        cases tgt with
        | surface s =>
          refine ⟨_, fun _ hx => mem_toList_push_left hx, ?_, hVer6⟩
          intro _
          refine ⟨_, mem_toList_push_right _ _, rfl, ?_, rfl, ?_, ?_⟩
          · dsimp only; rw [hTgtMatch]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩
          · dsimp only; rw [hBR]; exact Nat.le_refl _
          · dsimp only; rw [hBR, hExtEq]; exact Nat.le_refl _
        | scratch sc =>
          refine ⟨_, fun _ hx => mem_toList_push_left hx, ?_, hVer6⟩
          intro _
          refine ⟨_, mem_toList_push_right _ _, rfl, by dsimp only; rw [hTgtMatch]; rfl, rfl, ?_, ?_⟩
          · dsimp only; rw [hBR]; exact Nat.le_refl _
          · dsimp only; rw [hBR, hExtEq]; exact Nat.le_refl _
        | kernel _ => exact False.elim hTgtMatch
        | configZero => exact False.elim hTgtMatch
  obtain ⟨d2, hD12, hD2Cov, hVer7⟩ := hStepD2
  dsimp -zeta only [jpD2] at hVer7; clear hVer6; try clear resDmaTgt? hResTgtL2 hResTgtDma hResL2Ex hResDmaEx jpD2
  obtain ⟨⟨⟩, _, hVer7⟩ := ex_bind_mf hVer7 -- vVerifyKernelStageMulti
  obtain ⟨⟨⟩, _, hVer7⟩ := ex_bind_mf hVer7 -- vVerifyOutputStageMulti
  have hFpEq : fp.l2Accesses = l2_2 ∧ fp.dramAccesses = d2 := by
    extract_lets -underBinder +onlyGivenNames allow0 jpAl1 at hVer7
    have hAl1 : ∃ a, jpAl1 () a = Except.ok fp := by
      split at hVer7 <;> (first | exact ⟨_, hVer7⟩ | (split at hVer7 <;> exact ⟨_, hVer7⟩))
    obtain ⟨_, hVer7⟩ := hAl1; dsimp -zeta only [jpAl1] at hVer7
    extract_lets -underBinder +onlyGivenNames jpAl2 at hVer7
    have hAl2 : ∃ a, jpAl2 () a = Except.ok fp := by
      split at hVer7 <;> (first | exact ⟨_, hVer7⟩ | (split at hVer7 <;> exact ⟨_, hVer7⟩))
    obtain ⟨_, hVer7⟩ := hAl2; dsimp -zeta only [jpAl2] at hVer7
    extract_lets -underBinder +onlyGivenNames jpAl3 at hVer7
    have hAl3 : ∃ a, jpAl3 () a = Except.ok fp := by
      split at hVer7 <;> (first | exact ⟨_, hVer7⟩ | (split at hVer7 <;> exact ⟨_, hVer7⟩))
    obtain ⟨_, hVer7⟩ := hAl3; dsimp -zeta only [jpAl3] at hVer7
    extract_lets -underBinder +onlyGivenNames jpAl4 at hVer7
    have hAl4 : ∃ a, jpAl4 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
    obtain ⟨_, hVer7⟩ := hAl4; dsimp -zeta only [jpAl4] at hVer7
    extract_lets -underBinder +onlyGivenNames jpAl5 at hVer7
    have hAl5 : ∃ a, jpAl5 () a = Except.ok fp := by
      split at hVer7
      · extract_lets -underBinder +onlyGivenNames jp1 at hVer7
        have h1 : ∃ a, jp1 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
        obtain ⟨_, hVer7⟩ := h1; dsimp -zeta only [jp1] at hVer7
        extract_lets -underBinder +onlyGivenNames jp2 at hVer7
        have h2 : ∃ a, jp2 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
        obtain ⟨_, hVer7⟩ := h2; dsimp -zeta only [jp2] at hVer7
        extract_lets -underBinder +onlyGivenNames jp3 at hVer7
        have h3 : ∃ a, jp3 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
        obtain ⟨_, hVer7⟩ := h3; dsimp -zeta only [jp3] at hVer7
        split at hVer7 <;> exact ⟨_, hVer7⟩
      · extract_lets -underBinder +onlyGivenNames _a jp1 at hVer7
        have h1 : ∃ a, jp1 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
        obtain ⟨_, hVer7⟩ := h1; dsimp -zeta only [jp1] at hVer7
        extract_lets -underBinder +onlyGivenNames jp2 at hVer7
        have h2 : ∃ a, jp2 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
        obtain ⟨_, hVer7⟩ := h2; dsimp -zeta only [jp2] at hVer7
        extract_lets -underBinder +onlyGivenNames jp3 at hVer7
        have h3 : ∃ a, jp3 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
        obtain ⟨_, hVer7⟩ := h3; dsimp -zeta only [jp3] at hVer7
        split at hVer7 <;> exact ⟨_, hVer7⟩
    obtain ⟨_, hVer7⟩ := hAl5; dsimp -zeta only [jpAl5] at hVer7
    extract_lets -underBinder +onlyGivenNames jpAl6 at hVer7
    have hAl6 : ∃ a, jpAl6 () a = Except.ok fp := by
      split at hVer7
      · extract_lets -underBinder +onlyGivenNames jp1 at hVer7
        have h1 : ∃ a, jp1 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
        obtain ⟨_, hVer7⟩ := h1; dsimp -zeta only [jp1] at hVer7
        split at hVer7 <;> exact ⟨_, hVer7⟩
      · extract_lets -underBinder +onlyGivenNames _a jp1 at hVer7
        have h1 : ∃ a, jp1 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
        obtain ⟨_, hVer7⟩ := h1; dsimp -zeta only [jp1] at hVer7
        split at hVer7 <;> exact ⟨_, hVer7⟩
    obtain ⟨_, hVer7⟩ := hAl6; dsimp -zeta only [jpAl6] at hVer7
    extract_lets -underBinder +onlyGivenNames jpAl7 at hVer7
    have hAl7 : ∃ a, jpAl7 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
    obtain ⟨_, hVer7⟩ := hAl7; dsimp -zeta only [jpAl7] at hVer7
    obtain ⟨⟨⟩, _, hPureFp⟩ := ex_bind_mf hVer7
    cases hPureFp; exact ⟨rfl, rfl⟩
  rcases hFpEq with ⟨hFpL2, hFpD⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hEq; obtain ⟨a, ha, ht, hlo, hhi⟩ := hL2_1_res hEq
    exact ⟨a, hFpL2 ▸ hL2_12 _ ha, ht, Or.inl rfl, hlo, hhi⟩
  · intro hNe; obtain ⟨a, ha, hop, hres, hw, hlo, hhi⟩ := hD1Cov hNe
    exact ⟨a, hFpD ▸ hD12 _ ha, hop, hres, hw, hlo, hhi⟩
  · intro r hr; obtain ⟨a, ha, ht, hw, hlo, hhi⟩ := hL2_1_stg r hr
    exact ⟨a, hFpL2 ▸ hL2_12 _ ha, ht, Or.inr hw, hlo, hhi⟩
  · intro hEq; obtain ⟨a, ha, ht, hw, hlo, hhi⟩ := hL2_2_res hEq
    exact ⟨a, hFpL2 ▸ ha, ht, Or.inr hw, hlo, hhi⟩
  · intro hNe; obtain ⟨a, ha, hop, hres, hw, hlo, hhi⟩ := hD2Cov hNe
    exact ⟨a, hFpD ▸ ha, hop, hres, hw, hlo, hhi⟩
  · intro r hr; obtain ⟨a, ha, ht, hw, hlo, hhi⟩ := hL2_2_stg r hr
    exact ⟨a, hFpL2 ▸ ha, ht, Or.inr hw, hlo, hhi⟩

end Vane.Proofs.V2
