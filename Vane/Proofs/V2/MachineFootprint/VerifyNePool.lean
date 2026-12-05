module

public import Vane.Proofs.V2.MachineFootprint.VerifyCommon
import all Vane.Verify

public section

/-!
# NE Pool Op-Family Footprint Containment (`verifyNePoolTaskMulti_footprint`)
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

private theorem nePool_s1Tgt_step
    {info : HwxInfo} {ws : Array DecodedWrite} {m1V : UInt32} {hinReg winReg : Nat}
    {src : MemRegion} {fp : VerifiedTaskFootprint}
    {mOmit : Except String Unit}
    {mBp : Except String (UInt8 × BarTarget × Nat × Nat)}
    {sC1 sC2 sC3 : ValidatedSurface → Bool}
    {sE1 sE2 sE3 : (UInt8 × BarTarget × Nat × Nat) → ValidatedSurface → String}
    {scC1 scC2 : (UInt8 × BarTarget × Nat × Nat) → Bool}
    {scE1 scE2 othE : (UInt8 × BarTarget × Nat × Nat) → String}
    {k : Nat × Nat × Bool × Option (UInt8 × BarTarget × Nat) → Except String VerifiedTaskFootprint}
    (hS1Dma : m1V ≠ portModeL2 →
      ∃ wLo wHi slot tgt,
        ws.find? (fun w => w.byteAddr == regSrc1BaseLo) = some wLo ∧
        ws.find? (fun w => w.byteAddr == regSrc1BaseHi) = some wHi ∧
        wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
        resolveBarTarget info slot = .ok tgt ∧
        src.port.base = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) ∧
        match tgt with
        | .surface s => src.target = .inputSurf s.sect.addr s.span.toNat
        | .scratch sc => src.target = .scratch sc.size.toNat
        | _ => False)
    (hVer :
      (if (m1V == portModeL2) = true then do
         mOmit
         let r ← (pure (hinReg, winReg, false, none) : Except String (Nat × Nat × Bool × Option (UInt8 × BarTarget × Nat)))
         k r
       else do
         let x ← mBp
         match x.2.1 with
         | .surface s =>
           if sC1 s then throw (sE1 x s)
           if sC2 s then throw (sE2 x s)
           if sC3 s then throw (sE3 x s)
           let r ← (pure (s.height.toNat, s.width.toNat, true, some (x.1, x.2.1, x.2.2.1)) : Except String (Nat × Nat × Bool × Option (UInt8 × BarTarget × Nat)))
           k r
         | .scratch _ =>
           if scC1 x then throw (scE1 x)
           if scC2 x then throw (scE2 x)
           let r ← (pure (hinReg, winReg, false, some (x.1, x.2.1, x.2.2.1)) : Except String (Nat × Nat × Bool × Option (UInt8 × BarTarget × Nat)))
           k r
         | _ =>
           let r ← (throw (othE x) : Except String (Nat × Nat × Bool × Option (UInt8 × BarTarget × Nat)))
           k r) = .ok fp)
    (hBpOk : ∀ slot tgt off hi, mBp = .ok (slot, tgt, off, hi) →
      ∃ wLo wHi,
        ws.find? (fun w => w.byteAddr == regSrc1BaseLo) = some wLo ∧
        ws.find? (fun w => w.byteAddr == regSrc1BaseHi) = some wHi ∧
        wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
        resolveBarTarget info slot = .ok tgt ∧
        off = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat)) :
    ∃ fullH fullW hasExact s1Tgt,
      (hasExact = false → fullH = hinReg ∧ fullW = winReg) ∧
      (m1V = portModeL2 → s1Tgt = none) ∧
      (m1V ≠ portModeL2 → ∃ slot tgt off, s1Tgt = some (slot, tgt, off) ∧
        resolveBarTarget info slot = .ok tgt ∧
        src.port.base = off ∧
        match tgt with
        | .surface s => src.target = .inputSurf s.sect.addr s.span.toNat
        | .scratch sc => src.target = .scratch sc.size.toNat
        | _ => False) ∧
      k (fullH, fullW, hasExact, s1Tgt) = .ok fp := by
  cases hL2 : (m1V == portModeL2) with
  | true =>
    simp -zeta only [hL2, ↓reduceIte] at hVer
    obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer
    obtain ⟨_, hP, hVer⟩ := ex_bind_mf hVer; cases hP
    have hEq := beq_iff_eq.mp hL2
    exact ⟨hinReg, winReg, false, none, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun hne => absurd hEq hne, hVer⟩
  | false =>
    simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer
    obtain ⟨⟨slot, tgt, off, hi⟩, hBp, hVer⟩ := ex_bind_mf hVer
    obtain ⟨wLo, wHi, hfLo, hfHi, hSLo, hSHi, hResT, hOff⟩ := hBpOk slot tgt off hi hBp
    have hNe := beq_eq_false_iff_ne.mp hL2
    obtain ⟨wLo', wHi', slot', tgt', hfLo', hfHi', hSLo', hSHi', hResT', hB1, hTgtMatch⟩ := hS1Dma hNe
    rw [hfLo] at hfLo'; cases hfLo'; rw [hfHi] at hfHi'; cases hfHi'
    rw [hSLo] at hSLo'; cases hSLo'; rw [hResT] at hResT'; cases hResT'
    cases tgt with
    | surface s =>
      dsimp -zeta only at hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      obtain ⟨_, hP, hVer⟩ := ex_bind_mf hVer; cases hP
      exact ⟨s.height.toNat, s.width.toNat, true, some (slot, .surface s, off),
        (fun hc => by cases hc), fun heq => absurd heq hNe,
        fun _ => ⟨slot, .surface s, off, rfl, hResT, hB1.trans hOff.symm, hTgtMatch⟩,
        hVer⟩
    | scratch sc =>
      dsimp -zeta only at hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      obtain ⟨_, hP, hVer⟩ := ex_bind_mf hVer; cases hP
      exact ⟨hinReg, winReg, false, some (slot, .scratch sc, off),
        fun _ => ⟨rfl, rfl⟩, fun heq => absurd heq hNe,
        fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hB1.trans hOff.symm, hTgtMatch⟩,
        hVer⟩
    | kernel _ => exact False.elim hTgtMatch
    | configZero => exact False.elim hTgtMatch

theorem verifyNePoolTaskMulti_footprint
    {n t : Nat} {hpNe hpPe : Bool} {info : HwxInfo}
    {task : DecodedTask} {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    (hVer : verifyNePoolTaskMulti n hpNe hpPe info task = .ok fp)
    (hPool : decodeNePoolOp info task.writes = .ok op) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  obtain ⟨_, cin, hin, win, cout, hout, wout, kh, kw, sy, sx, pt, pl, th, kind,
    src, dst, srcStage?, dstStage?, hDims, hCfg, hTh, hSrc, hDst, hSS, hDS, rfl⟩ :=
    decodeNePoolOp_extract hPool
  have ⟨hcin0, hhin0, _, hcout0, hhout0, _, _⟩ := decodePePoolDims_pos hDims
  have ⟨hsSrc, _⟩ := decodeSrcMemPort_props hSrc
  have ⟨hsDst, _⟩ := decodeResMemPort_props hDst
  unfold verifyNePoolTaskMulti at hVer
  obtain ⟨⟨vTaskId, ene, h7⟩, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer -- vCheckNoDuplicateWrites
  obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer -- vCheckOmitted
  obtain ⟨wDw, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer -- perGroupIn
  have ⟨_, hVer⟩ := ex_throw_ite hVer
  obtain ⟨wWin, wHin, wCin, wWout, wHout, hWinW, hHinW, hCinW, hWoutW, hHoutW, hVer⟩ := ex_bind_5 hVer
  obtain ⟨wCout, wConvCfg, wTH, wNeCommon, wNeTile, hCoutW, hConvCfgW, hThW, hNCW, hNTW, hVer⟩ := ex_bind_5 hVer
  obtain ⟨wTargetCfg, _, hVer⟩ := ex_bind_mf hVer
  have hfWin := myRequireDecodedWrite_ok hWinW
  have hfHin := myRequireDecodedWrite_ok hHinW
  have hfCin := myRequireDecodedWrite_ok hCinW
  have hfWout := myRequireDecodedWrite_ok hWoutW
  have hfHout := myRequireDecodedWrite_ok hHoutW
  have hfCout := myRequireDecodedWrite_ok hCoutW
  have hfCC := myRequireDecodedWrite_ok hConvCfgW
  have hfTh := myRequireDecodedWrite_ok hThW
  have hfNC := myRequireDecodedWrite_ok hNCW
  have hfNT := myRequireDecodedWrite_ok hNTW
  clear hWinW hHinW hCinW hWoutW hHoutW hCoutW hConvCfgW hThW hNCW hNTW
  extract_lets -underBinder +onlyGivenNames jpBatch at hVer
  have hVerB : jpBatch () = Except.ok fp := by
    split at hVer
    · split at hVer
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer
      · exact hVer
    · exact hVer
  dsimp -zeta only [jpBatch] at hVerB; clear hVer; try clear jpBatch
  obtain ⟨winU, hinU, woutU, houtU, thU, hWinU, hHinU, hWoutU, hHoutU, hThU, hVerB⟩ := ex_bind_5 hVerB
  have ⟨_, _, _, hVerB⟩ := ex_throw_ite_3 hVerB
  obtain ⟨kwU, khU, sxU, syU, plU, hKwU, hKhU, hSxU, hSyU, hPlU, hVerB⟩ := ex_bind_5 hVerB
  obtain ⟨ptU, _, _, hPtU, _, _, hVerB⟩ := ex_bind_3 hVerB
  have ⟨_, _, _, _, hVerB⟩ := ex_throw_ite_4 hVerB
  obtain ⟨_, _, _, _, fU, _, _, _, _, _, hFU, _, hVerB⟩ := ex_bind_6 hVerB
  have ⟨_, _, hVerB⟩ := ex_throw_ite_2 hVerB
  obtain ⟨_, fatU, _, _, hFatU, _, hVerB⟩ := ex_bind_3 hVerB
  have ⟨_, _, _, hVerB⟩ := ex_throw_ite_3 hVerB
  obtain ⟨_, _, _, _, _, _, hVerB⟩ := ex_bind_3 hVerB
  extract_lets -underBinder +onlyGivenNames jpOp at hVerB
  have hOpEx : ∃ isMaxPool : Bool, jpOp isMaxPool = Except.ok fp := by
    split at hVerB
    · obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- wCmp
      have ⟨_, hVerB⟩ := ex_throw_ite hVerB
      obtain ⟨⟨⟩, _, hVerB⟩ := ex_bind_mf hVerB -- vCheckOmitted
      have ⟨_, hVerB⟩ := ex_throw_ite hVerB
      have ⟨_, hVerB⟩ := ex_throw_ite hVerB
      obtain ⟨b, hb, hVerB⟩ := ex_bind_mf hVerB; cases hb
      exact ⟨true, hVerB⟩
    · split at hVerB
      · obtain ⟨⟨⟩, _, hVerB⟩ := ex_bind_mf hVerB -- vCheckOmitted
        obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- wEn
        obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- enable
        have ⟨_, hVerB⟩ := ex_throw_ite hVerB
        have ⟨_, hVerB⟩ := ex_throw_ite hVerB
        obtain ⟨b, hb, hVerB⟩ := ex_bind_mf hVerB; cases hb
        exact ⟨false, hVerB⟩
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVerB
  obtain ⟨isMaxPool, hVerOp⟩ := hOpEx
  dsimp -zeta only [jpOp] at hVerOp; clear hVerB; try clear jpOp
  obtain ⟨wSrc1Cfg, hS1CfgW, hVerOp⟩ := ex_bind_mf hVerOp
  have hfS1Cfg := myRequireDecodedWrite_ok hS1CfgW; clear hS1CfgW
  obtain ⟨src1Cfg, hS1Cfg, hVerOp⟩ := ex_bind_mf hVerOp
  obtain ⟨m1V, _, _, _, _, hm1V, hS1CfgEq⟩ := myDecodeSrcPortCfgGen_eq hS1Cfg
  clear hS1Cfg
  extract_lets -underBinder +onlyGivenNames jpS2Cfg at hVerOp
  have hVer1 : jpS2Cfg () = Except.ok fp := by
    cases hFirst : (task.taskIndex == 0) with
    | true =>
      simp -zeta only [hFirst, ↓reduceIte] at hVerOp
      obtain ⟨_, _, hVerOp⟩ := ex_bind_mf hVerOp
      exact (ex_throw_ite hVerOp).2
    | false =>
      simp -zeta only [hFirst, Bool.false_eq_true, ↓reduceIte] at hVerOp
      obtain ⟨⟨⟩, _, hVerOp⟩ := ex_bind_mf hVerOp
      exact hVerOp
  dsimp -zeta only [jpS2Cfg] at hVer1; clear hVerOp; try clear jpS2Cfg
  obtain ⟨wResCfg, hResCfgW, hVer1⟩ := ex_bind_mf hVer1
  have hfResCfg := myRequireDecodedWrite_ok hResCfgW; clear hResCfgW
  obtain ⟨⟨resIsL2, direct⟩, hResCfg, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨mResV, dirU, hmResV, hDirU, hResIsL2, hDirectEq⟩ := myDecodeResPortCfg_ok hResCfg
  clear hResCfg
  -- Match decoded dims, cfg, th, ports
  obtain ⟨wW', winU', wH', hinU', wC', wWo', woutU', wHo', houtU', wCo',
    hfW', hWin', rfl, hfH', hHin', rfl, hfC', rfl, hfWo', hWout', rfl, hfHo', hHout', rfl, hfCo', rfl⟩ :=
    decodePePoolDims_extract hDims
  obtain ⟨wCfg', kwU', khU', sxU', syU', plU', ptU',
    hfCfg', hKw', rfl, hKh', rfl, hSx', rfl, hSy', rfl, hPl', rfl, hPt', rfl⟩ :=
    decodePoolConvCfg_extract hCfg
  obtain ⟨wT', thU', hfT', hThU', rfl⟩ := decodeTh_extract hTh
  rw [hfWin] at hfW'; cases hfW'; rw [hWinU] at hWin'; cases hWin'
  rw [hfHin] at hfH'; cases hfH'; rw [hHinU] at hHin'; cases hHin'
  rw [hfCin] at hfC'; cases hfC'
  rw [hfWout] at hfWo'; cases hfWo'; rw [hWoutU] at hWout'; cases hWout'
  rw [hfHout] at hfHo'; cases hfHo'; rw [hHoutU] at hHout'; cases hHout'
  rw [hfCout] at hfCo'; cases hfCo'
  rw [hfCC] at hfCfg'; cases hfCfg'
  rw [hKwU] at hKw'; cases hKw'; rw [hKhU] at hKh'; cases hKh'
  rw [hSxU] at hSx'; cases hSx'; rw [hSyU] at hSy'; cases hSy'
  rw [hPlU] at hPl'; cases hPl'; rw [hPtU] at hPt'; cases hPt'
  rw [hfTh] at hfT'; cases hfT'; rw [hThU] at hThU'; cases hThU'
  obtain ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩ := decodeSrcMemPort_extract hSrc
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  obtain ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩ := decodeResMemPort_extract hDst
  rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
  clear hDims hCfg hTh hSrc hDst hfWin hWinU hfHin hHinU hfCin hfWout hWoutU hfHout hHoutU hfCout hfCC
    hKwU hKhU hSxU hSyU hPlU hPtU hfTh hThU hfS1Cfg hm1V hmResV
  -- Resolve `src1DmaTarget?`
  extract_lets -underBinder +onlyGivenNames dramAccs0 sync0 jpS1Tgt at hVer1
  obtain ⟨hS1IsL2, hVer1⟩ := ex_ite_infer_cond hVer1 (b := (m1V == portModeL2)) (by subst hS1CfgEq; rfl)
  obtain ⟨fullH, fullW, hasExact, src1DmaTgt?, hExactF, hS1TgtL2, hS1TgtDma, hVer2⟩ :=
    nePool_s1Tgt_step (hinReg := hinU.toNat) (winReg := winU.toNat) (k := jpS1Tgt)
      (fun hne => (hS1DmaEx hne).2.2.2) hVer1 (by intro _ _ _ _ h; exact myResolveBasePair_ok h)
  dsimp -zeta only [jpS1Tgt] at hVer2; clear hVer1; try clear jpS1Tgt
  obtain ⟨⟨⟩, hGeomH, hVer2⟩ := ex_bind_mf hVer2
  obtain ⟨⟨⟩, hGeomW, hVer2⟩ := ex_bind_mf hVer2
  have hHinLe : hinU.toNat ≤ fullH := by
    cases hEx : hasExact with
    | true => exact myVerifyPoolAxisGeom_le hGeomH hEx
    | false => have := (hExactF hEx).1; omega
  have hWinLe : winU.toNat ≤ fullW := by
    cases hEx : hasExact with
    | true => exact myVerifyPoolAxisGeom_le hGeomW hEx
    | false => have := (hExactF hEx).2; omega
  clear hGeomH hGeomW hExactF
  -- Resolve `resDmaTarget?`
  extract_lets -underBinder +onlyGivenNames jpResTgt at hVer2
  obtain ⟨resDmaTgt?, hResTgtL2, hResTgtDma, hVer3⟩ :=
    vResolveDmaTarget32_step (isOut := true) (loAddr := regResBaseLo) (hiAddr := regResBaseHi) (k := jpResTgt)
      hResIsL2 (fun hne => (hResDmaEx hne).2.2.2) hVer2 (by intro _ _ _ _ h; exact myResolveBasePair_ok h)
  dsimp -zeta only [jpResTgt] at hVer3; clear hVer2; try clear jpResTgt
  -- L2 accesses (`src1`, `res`)
  extract_lets -underBinder +onlyGivenNames l2Accs0 at hVer3
  obtain ⟨wSrc1Base, hS1BW, hVer3⟩ := ex_bind_mf hVer3
  obtain ⟨wSrc1Chs, hS1CW, hVer3⟩ := ex_bind_mf hVer3
  obtain ⟨wSrc1Row, hS1RW, hVer3⟩ := ex_bind_mf hVer3
  have hfS1B := myRequireDecodedWrite_ok hS1BW
  have hfS1C := myRequireDecodedWrite_ok hS1CW
  have hfS1R := myRequireDecodedWrite_ok hS1RW
  clear hS1BW hS1CW hS1RW
  extract_lets -underBinder +onlyGivenNames s1L2B jpL2_1 at hVer3
  have hVer3 := (ex_ite_infer_cond hVer3 hS1IsL2).2
  obtain ⟨l2_1, hL2_1_res, hL2_1_stg, hVer4⟩ :=
    vL2Src1_step (t := t) (c := wCin.value.toNat) (h := hinU.toNat) (w := winU.toNat)
      (l2RowBytes := wCin.value.toNat * wSrc1Chs.value.toNat)
      (stgBytes := alignUp (myVPoolInRows hinU.toNat khU.toNat syU.toNat ptU.toNat houtU.toNat thU.toNat true * wSrc1Row.value.toNat) 64)
      (k := jpL2_1) hfS1B hfS1C hfS1R hS1L2Ex (fun hne => (hS1DmaEx hne).2.1)
      (decodePoolSrcStage_props hSS).1 (decodePoolSrcStage_l2_bounds hfS1B hfS1R hSS) hVer3
  dsimp -zeta only [jpL2_1] at hVer4; clear hVer3; try clear s1L2B l2Accs0 hfS1B hfS1C hfS1R hSS jpL2_1
  obtain ⟨wResBase, hResBW, hVer4⟩ := ex_bind_mf hVer4
  have hfResB := myRequireDecodedWrite_ok hResBW; clear hResBW
  extract_lets -underBinder +onlyGivenNames resL2B jpL2_2 at hVer4
  obtain ⟨l2_2, hL2_12, hL2_2_res, hL2_2_stg, hVer5⟩ :=
    vL2Res_step (t := t) (c := wCout.value.toNat) (h := houtU.toNat) (w := woutU.toNat)
      (directBytes := ((1 : Nat) <<< (fU.toNat + fatU.toNat)) * 512)
      (nonDirectBytes := fun wResRow => alignUp (thU.toNat * wResRow.value.toNat) 64)
      (k := jpL2_2) hResIsL2 hDirectEq hfResB
      hResL2Ex (fun hne => (hResDmaEx hne).2.1)
      (decodeResStage_props hDS).1
      (decodeResStage_l2_ne_dir_bounds hfResCfg hDirU hfResB hfNC hFU hfNT hFatU hDS)
      (decodeResStage_l2_nondir_bounds_align64 hfResCfg hDirU hfResB hDS)
      hVer4
      (by intro _ h; exact myRequireDecodedWrite_ok h)
      (by intro _ h; exact myRequireDecodedWrite_ok h)
      (by intro _ h; exact myRequireDecodedWrite_ok h)
  dsimp -zeta only [jpL2_2] at hVer5; clear hVer4; try clear resL2B hfResCfg hDirU hfResB hfNC hFU hfNT hFatU hDS jpL2_2
  obtain ⟨⟨⟩, _, hVer5⟩ := ex_bind_mf hVer5 -- vCheckTaskL2Accesses
  -- DRAM accesses (`src1Dma`, `resDma`)
  extract_lets -underBinder +onlyGivenNames jpD1 at hVer5
  obtain ⟨d1, _, _, hD1Cov, hVer6⟩ :=
    vDramSrc1MemPort_step (t := t) (c := wCin.value.toNat) (h := hinU.toNat) (w := winU.toNat) (k := jpD1)
      (fun h => (hS1L2Ex h).1)
      hS1TgtL2 hS1TgtDma hVer5
      (by intro h _ _ _ _ hExt; exact myVerifyDmaStridesAndBounds_extent_ge hExt (hS1DmaEx h).2.2.1 hsSrc hcin0 hhin0 (Nat.le_refl _) hHinLe hWinLe)
  dsimp -zeta only [jpD1] at hVer6; clear hVer5; try clear dramAccs0 sync0 src1DmaTgt? hS1TgtL2 hS1TgtDma hS1L2Ex hS1DmaEx hHinLe hWinLe jpD1
  extract_lets -underBinder +onlyGivenNames jpD2 at hVer6
  obtain ⟨d2, hD12, hD2Cov, hVer7⟩ :=
    vDramResMemPort5_step (t := t) (c := wCout.value.toNat) (h := houtU.toNat) (w := woutU.toNat) (k := jpD2)
      hResIsL2 (fun h => (hResL2Ex h).1) hResTgtL2 hResTgtDma hVer6
      (by intro h _ _ _ _ hExt; exact myVerifyDmaStridesAndBounds_extent_ge hExt (hResDmaEx h).2.2.1 hsDst hcout0 hhout0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
  dsimp -zeta only [jpD2] at hVer7; clear hVer6; try clear resDmaTgt? hResTgtL2 hResTgtDma hResL2Ex hResDmaEx jpD2
  obtain ⟨⟨⟩, _, hVer7⟩ := ex_bind_mf hVer7 -- vVerifyKernelStageMulti
  obtain ⟨⟨⟩, _, hVer7⟩ := ex_bind_mf hVer7 -- vVerifyOutputStageMulti
  have hFpEq : fp.l2Accesses = l2_2 ∧ fp.dramAccesses = d2 := by
    extract_lets -underBinder +onlyGivenNames allow0 jpAl1 at hVer7
    have hAl1 : ∃ a, jpAl1 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
    obtain ⟨_, hVer7⟩ := hAl1; dsimp -zeta only [jpAl1] at hVer7
    extract_lets -underBinder +onlyGivenNames jpAl2 at hVer7
    have hAl2 : ∃ a, jpAl2 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
    obtain ⟨_, hVer7⟩ := hAl2; dsimp -zeta only [jpAl2] at hVer7
    extract_lets -underBinder +onlyGivenNames jpAl3 at hVer7
    have hAl3 : ∃ a, jpAl3 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
    obtain ⟨_, hVer7⟩ := hAl3; dsimp -zeta only [jpAl3] at hVer7
    extract_lets -underBinder +onlyGivenNames jpAl4 at hVer7
    have hAl4 : ∃ a, jpAl4 () a = Except.ok fp := by
      split at hVer7
      · exact ⟨_, hVer7⟩
      · split at hVer7 <;> exact ⟨_, hVer7⟩
    obtain ⟨_, hVer7⟩ := hAl4; dsimp -zeta only [jpAl4] at hVer7
    extract_lets -underBinder +onlyGivenNames jpAl5 at hVer7
    have hAl5 : ∃ a, jpAl5 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
    obtain ⟨_, hVer7⟩ := hAl5; dsimp -zeta only [jpAl5] at hVer7
    obtain ⟨⟨⟩, _, hPureFp⟩ := ex_bind_mf hVer7 -- vCheckAllowedRegs
    simp only [pure, Except.pure, Except.ok.injEq] at hPureFp
    subst hPureFp; exact ⟨rfl, rfl⟩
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
