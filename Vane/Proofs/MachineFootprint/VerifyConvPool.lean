module

public import Vane.Spec.MachineMicroOp
import all Vane.Verify
import Vane.Proofs.MachineFootprint.Common
import Vane.Proofs.MachineFootprint.VerifyCommon
import Vane.Proofs.ProofHelpers

public section

/-!
# Conv & Pool Verifier/Decoder Extraction Helpers

Geometry, `convCfg`, `poolInRows`, and decoder extraction lemmas used exclusively by
`VerifyNeConv`, `VerifyNePool`, and `VerifyPePool`.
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
-- 1. Conv Geometry, Staging, and Decoder Extraction
-- ============================================================================

@[expose] def myVerifyConvGeometry
    (fullH fullW kh kw sy sx hout wout pt pl : Nat) (edgePad : Bool := false) : Except String (Nat × Nat) := do
  if hout == 0 || wout == 0 then
    throw s!"{kh}x{kw} spatial geometry mismatch: Hout={hout}, Wout={wout} must be >= 1"
  if pt >= kh || pl >= kw then
    throw s!"{kh}x{kw} spatial geometry mismatch: pad (pt={pt}, pl={pl}) must satisfy pt < {kh}, pl < {kw}"
  if kh == 2 && pt == 0 && (hout - 1) * sy + 2 > fullH then
    throw s!"{kh}x{kw} spatial geometry mismatch: kh=2 with pt=0 and bottom overhang ((Hout-1)*sy+2={(hout - 1) * sy + 2} > H={fullH}) is forbidden"
  if kw == 2 && pl == 0 && (wout - 1) * sx + 2 > fullW then
    throw s!"{kh}x{kw} spatial geometry mismatch: kw=2 with pl=0 and right overhang ((Wout-1)*sx+2={(wout - 1) * sx + 2} > W={fullW}) is forbidden"
  let mut hOk := false
  for pb in [:kh] do
    if fullH + pt + pb >= kh && (fullH + pt + pb - kh) / sy + 1 == hout then
      hOk := true
  let mut wOk := false
  for pr in [:kw] do
    if fullW + pl + pr >= kw && (fullW + pl + pr - kw) / sx + 1 == wout then
      wOk := true
  if !hOk || !wOk then
    throw s!"{kh}x{kw} spatial geometry mismatch: input=({fullH}x{fullW}), stride=({sy}x{sx}), output=({hout}x{wout}), pad=(pt={pt}, pl={pl}) has no valid pb < {kh}, pr < {kw}"
  let rkW := alignUp kw sx
  let rkH := alignUp kh sy
  let expWin := if sx == 1 || edgePad then fullW else min fullW ((wout - 1) * sx + rkW - pl)
  let expHin := if sy == 1 || edgePad then fullH else min fullH ((hout - 1) * sy + rkH - pt)
  pure (expWin, expHin)

theorem myVerifyConvGeometry_le
    {fullH fullW kh kw sy sx hout wout pt pl expWin expHin : Nat} {edgePad : Bool}
    (h : myVerifyConvGeometry fullH fullW kh kw sy sx hout wout pt pl edgePad = .ok (expWin, expHin)) :
    expWin ≤ fullW ∧ expHin ≤ fullH := by
  unfold myVerifyConvGeometry at h
  have ⟨_, _, _, _, h⟩ := ex_throw_ite_4 h
  obtain ⟨_, _, _, _, h⟩ := ProofHelpers.except_bind_2 h
  have ⟨_, h⟩ := ex_throw_ite h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨hW, hH⟩
  constructor
  · rw [← hW]; split
    · exact Nat.le_refl _
    · exact Nat.min_le_left _ _
  · rw [← hH]; split
    · exact Nat.le_refl _
    · exact Nat.min_le_left _ _

private theorem forIn_list_mono_max {α : Type} (f1 f2 : α → Nat)
    (hf : ∀ x, f1 x ≤ f2 x) :
    ∀ (l : List α) (b1 b2 : Nat), b1 ≤ b2 →
      (Id.run (forIn l b1 (fun x b => pure (ForInStep.yield (if f1 x > b then f1 x else b))))) ≤
      (Id.run (forIn l b2 (fun x b => pure (ForInStep.yield (if f2 x > b then f2 x else b)))))
  | [], b1, b2, hle => by simpa [Id.run, pure] using hle
  | x :: xs, b1, b2, hle => by
    simp only [Id.run, List.forIn_cons, pure, bind]
    have hx := hf x
    apply forIn_list_mono_max f1 f2 hf xs
    split
    · split
      · exact hx
      · exact Nat.le_trans hx (Nat.le_of_not_lt ‹_›)
    · split
      · exact Nat.le_trans hle (Nat.le_of_lt ‹_›)
      · exact hle

theorem convInRows_mono {kh kw h1 h2 sy sx pt hout th : Nat} (hle : h1 ≤ h2) :
    convInRows kh kw h1 sy sx pt hout th ≤ convInRows kh kw h2 sy sx pt hout th := by
  unfold convInRows
  simp only [Id.run]
  cases h0 : (th == 0 || hout == 0) with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases h11 : (kh == 1 && kw == 1 && sx == 1 && sy == 1) with
    | true =>
      simp only [↓reduceIte, pure]
      exact Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _) hle⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hStepEq : ∀ h,
          forIn [:convCeilDiv hout th] (0 : Nat)
            (fun i r =>
              let y0 := i * th
              let y1 := min hout (y0 + th)
              if y1 > y0 then
                let hi := min h ((y1 - 1) * sy + alignUp kh sy - pt)
                let lo := y0 * sy - pt
                let rows := hi - lo
                if rows > r then (pure (ForInStep.yield rows) : Id _) else pure (ForInStep.yield r)
              else pure (ForInStep.yield r)) =
          forIn (List.range' 0 (convCeilDiv hout th) 1) (0 : Nat)
            (fun i b =>
              let v := if min hout (i * th + th) > i * th then
                  min h ((min hout (i * th + th) - 1) * sy + alignUp kh sy - pt) - (i * th * sy - pt)
                else 0
              pure (ForInStep.yield (if v > b then v else b))) := by
        intro h
        rw [Std.Legacy.Range.forIn_eq_forIn_range']
        have hSz : [:convCeilDiv hout th].size = convCeilDiv hout th := by
          simp [Std.Legacy.Range.size]
        rw [hSz]
        congr 1; funext i b
        dsimp only
        by_cases hgt : min hout (i * th + th) > i * th
        · simp only [hgt, ↓reduceIte]; split <;> rfl
        · simp only [hgt, ↓reduceIte, Nat.not_lt_zero b]
      change (Id.run (forIn [:convCeilDiv hout th] (0 : Nat) _)) ≤
             (Id.run (forIn [:convCeilDiv hout th] (0 : Nat) _))
      rw [hStepEq h1, hStepEq h2]
      exact forIn_list_mono_max
        (fun i => if min hout (i * th + th) > i * th then
          min h1 ((min hout (i * th + th) - 1) * sy + alignUp kh sy - pt) - (i * th * sy - pt) else 0)
        (fun i => if min hout (i * th + th) > i * th then
          min h2 ((min hout (i * th + th) - 1) * sy + alignUp kh sy - pt) - (i * th * sy - pt) else 0)
        (fun i => by
          split
          · exact Nat.sub_le_sub_right
              (Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) hle, Nat.min_le_right _ _⟩) _
          · exact Nat.le_refl 0)
        _ 0 0 (Nat.le_refl 0)

theorem decodeNeConvSrcStage_some_extract {ws : Array DecodedWrite} {src : MemRegion}
    {kh kw hin sy sx pt hout th : Nat} {label : String} {r : L2Range}
    (hOk : decodeNeConvSrcStage ws src kh kw hin sy sx pt hout th label = .ok (some r)) :
    src.target ≠ .l2 ∧
    ∃ wB wR,
      ws.find? (fun w => w.byteAddr == regSrc1Base) = some wB ∧
      ws.find? (fun w => w.byteAddr == regSrc1RowStride) = some wR ∧
      r.lo = wB.value.toNat ∧
      r.hi = wB.value.toNat + convInRows kh kw hin sy sx pt hout th * wR.value.toNat :=
  decodeSrcStage_reg2_ok hOk

theorem decodeNeConvResStage_some_extract {ws : Array DecodedWrite} {dst : MemRegion}
    {f effOcg fat th hx vy : Nat} {label : String} {r : L2Range}
    (hOk : decodeNeConvResStage ws dst f effOcg fat th label hx vy = .ok (some r)) :
    dst.target ≠ .l2 ∧
    ∃ wCfg directU wB,
      ws.find? (fun w => w.byteAddr == regResCfg) = some wCfg ∧
      decodeFieldChecked resCfgMultiLayout wCfg.value "direct" = .ok directU ∧
      ws.find? (fun w => w.byteAddr == regResBase) = some wB ∧
      r.lo = wB.value.toNat ∧
      (directU = 1 →
        ∃ wNT wuU,
          ws.find? (fun w => w.byteAddr == regNeTile) = some wNT ∧
          decodeFieldChecked neTileLayout wNT.value "WU" = .ok wuU ∧
          r.hi = wB.value.toNat + neDirectResBytes f fat wuU.toNat effOcg * (hx * vy)) ∧
      (directU ≠ 1 → ∃ wR, ws.find? (fun w => w.byteAddr == regResRowStride) = some wR ∧
        r.hi = wB.value.toNat + th * vy * wR.value.toNat) := by
  obtain ⟨hNe, hOk⟩ := decodeStage_nonL2_ok hOk
  obtain ⟨cfgV, dirU, bV, hCfg, hDir, hB, hOk⟩ := ProofHelpers.except_bind_3 hOk
  obtain ⟨wCfg, hfCfg, rfl⟩ := reg_eq_find hCfg
  obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
  cases hD : (dirU == 1) with
  | true =>
    have hD1 : dirU = 1 := by simpa using hD
    simp only [hD, ↓reduceIte] at hOk
    obtain ⟨ntV, wuU, hNT, hWu, hOk⟩ := ProofHelpers.except_bind_2 hOk
    cases checkStageRange_map_some_ok hOk
    obtain ⟨wNT, hfNT, rfl⟩ := reg_eq_find hNT
    exact ⟨hNe, wCfg, dirU, wB, hfCfg, hDir, hfB, rfl,
      fun _ => ⟨wNT, wuU, hfNT, hWu, rfl⟩, fun hNe => absurd hD1 hNe⟩
  | false =>
    have hDNe : dirU ≠ 1 := by simpa using hD
    simp only [hD, Bool.false_eq_true, ↓reduceIte] at hOk
    obtain ⟨rV, hR, hOk⟩ := ex_bind_mf hOk
    cases checkStageRange_map_some_ok hOk
    obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
    exact ⟨hNe, wCfg, dirU, wB, hfCfg, hDir, hfB, rfl,
      fun hEq1 => absurd hEq1 hDNe, fun _ => ⟨wR, hfR, rfl⟩⟩

private theorem vDecodeCommonDims_match_6 {ws : Array DecodedWrite} {d : DecodedCommonDims}
    {cin hin win cout hout wout th : Nat}
    (hV : vDecodeCommonDims ws = .ok d)
    (hDims :
      ∃ wWin winU wHin hinU wCin wWout woutU wHout houtU wCout,
        ws.find? (fun x => x.byteAddr == regWin) = some wWin ∧
        decodeFieldChecked (dim16Layout "Win") wWin.value "val" = .ok winU ∧ win = winU.toNat ∧
        ws.find? (fun x => x.byteAddr == regHin) = some wHin ∧
        decodeFieldChecked (dim16Layout "Hin") wHin.value "val" = .ok hinU ∧ hin = hinU.toNat ∧
        ws.find? (fun x => x.byteAddr == regCin) = some wCin ∧ cin = wCin.value.toNat ∧
        ws.find? (fun x => x.byteAddr == regWout) = some wWout ∧
        decodeFieldChecked (dim16Layout "Wout") wWout.value "val" = .ok woutU ∧ wout = woutU.toNat ∧
        ws.find? (fun x => x.byteAddr == regHout) = some wHout ∧
        decodeFieldChecked (dim16Layout "Hout") wHout.value "val" = .ok houtU ∧ hout = houtU.toNat ∧
        ws.find? (fun x => x.byteAddr == regCout) = some wCout ∧ cout = wCout.value.toNat)
    (hTh : decodeTh ws hout = .ok th) :
    cin = d.cin ∧ hin = d.hin ∧ win = d.win ∧
    cout = d.cout ∧ hout = d.hout ∧ wout = d.wout ∧ th = d.th := by
  obtain ⟨wWin, winU, wHin, hinU, wCin, wWout, woutU, wHout, houtU, wCout, wTH, thU,
    hfWin, hWinU, hdW, hfHin, hHinU, hdH, hfCin, hdC, hfWout, hWoutU, hdWo, hfHout, hHoutU, hdHo,
    hfCout, hdCo, hfTh, hThU, hdTh⟩ := vDecodeCommonDims_ok hV
  obtain ⟨wW', winU', wH', hinU', wC', wWo', woutU', wHo', houtU', wCo',
    hfW', hWin', rfl, hfH', hHin', rfl, hfC', rfl, hfWo', hWout', rfl, hfHo', hHout', rfl, hfCo', rfl⟩ := hDims
  obtain ⟨wT', thU', hfT', hThU', rfl⟩ := decodeTh_extract hTh
  rw [hfWin] at hfW'; cases hfW'; rw [hWinU] at hWin'; cases hWin'
  rw [hfHin] at hfH'; cases hfH'; rw [hHinU] at hHin'; cases hHin'
  rw [hfCin] at hfC'; cases hfC'
  rw [hfWout] at hfWo'; cases hfWo'; rw [hWoutU] at hWout'; cases hWout'
  rw [hfHout] at hfHo'; cases hfHo'; rw [hHoutU] at hHout'; cases hHout'
  rw [hfCout] at hfCo'; cases hfCo'
  rw [hfTh] at hfT'; cases hfT'; rw [hThU] at hThU'; cases hThU'
  exact ⟨hdC.symm, hdH.symm, hdW.symm, hdCo.symm, hdHo.symm, hdWo.symm, hdTh.symm⟩

theorem decodeNeConvCfg_extract {ws : Array DecodedWrite}
    {hin win hout wout kh kw sy sx pt pl hx vy : Nat}
    (hOk : decodeNeConvCfg ws hin win hout wout = .ok (kh, kw, sy, sx, pt, pl, hx, vy)) :
    ∃ wCfg kwU khU sxU syU plU ptU hxU vyU,
      ws.find? (fun x => x.byteAddr == regConvCfg) = some wCfg ∧
      decodeFieldChecked convCfgLayout wCfg.value "kw" = .ok kwU ∧ kw = kwU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "kh" = .ok khU ∧ kh = khU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "sx" = .ok sxU ∧ sx = sxU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "sy" = .ok syU ∧ sy = syU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "pl" = .ok plU ∧ pl = plU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "pt" = .ok ptU ∧ pt = ptU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "hx" = .ok hxU ∧ hx = hxU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "vy" = .ok vyU ∧ vy = vyU.toNat ∧
      0 < hx ∧ 0 < vy := by
  unfold decodeNeConvCfg at hOk
  obtain ⟨vCfg, kwU, khU, sxU, syU, plU, hCfg, hKw, hKh, hSx, hSy, hPl, hOk⟩ := ProofHelpers.except_bind_6 hOk
  obtain ⟨ptU, hxU, vyU, hPt, hHx, hVy, hOk⟩ := ProofHelpers.except_bind_3 hOk
  have ⟨_, _, hhv, _, hOk⟩ := ex_throw_ite_4 hOk
  have ⟨_, _, _, hOk⟩ := ProofHelpers.except_ite_throw_3 hOk
  cases hOk
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hhv
  have hHxPos : 0 < hxU.toNat := by
    rcases hhv.1 with h1 | h2
    · rw [h1]; exact Nat.zero_lt_one
    · rw [h2]; exact Nat.zero_lt_two
  have hVyPos : 0 < vyU.toNat := by
    rcases hhv.2 with h1 | h2
    · rw [h1]; exact Nat.zero_lt_one
    · rw [h2]; exact Nat.zero_lt_two
  obtain ⟨wCfg, hfCfg, rfl⟩ := reg_eq_find hCfg
  exact ⟨wCfg, kwU, khU, sxU, syU, plU, ptU, hxU, vyU, hfCfg, hKw, rfl, hKh, rfl, hSx, rfl, hSy, rfl,
    hPl, rfl, hPt, rfl, hHx, rfl, hVy, rfl, hHxPos, hVyPos⟩

theorem decodeNeConvOp_extract {hwx : ByteArray} {info : HwxInfo}
    {totalTasks taskId : Nat} {ws : Array DecodedWrite} {op : DecodedTaskOp}
    (hOk : decodeNeConvOp hwx info totalTasks taskId ws = .ok op) :
    ws.find? (fun w => !neConvRegs.contains w.byteAddr) = none ∧
    ∃ cin hin win cout hout wout kh kw sy sx pt pl hx vy th neCom fU neTile ocgU fatU isDw kern src dst srcStage? dstStage?,
      decodeNeConvDims ws = .ok (cin, hin, win, cout, hout, wout) ∧
      decodeNeConvCfg ws hin win hout wout = .ok (kh, kw, sy, sx, pt, pl, hx, vy) ∧
      decodeTh ws hout = .ok th ∧
      reg ws regNeCommon "neCommon" = .ok neCom ∧
      decodeFieldChecked neCommonLayout neCom "F" = .ok fU ∧
      reg ws regNeTile "neTile" = .ok neTile ∧
      decodeFieldChecked neTileLayout neTile "ocg" = .ok ocgU ∧
      decodeFieldChecked neTileLayout neTile "fat" = .ok fatU ∧
      (isDw = true ↔ (ws.find? (fun w => w.byteAddr == regDwGroups)).isSome = true) ∧
      decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
        regSrc1Base regSrc1ChanStride regSrc1RowStride
        regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
        cin hin win "source port" = .ok src ∧
      decodeResMemPort info ws cout (hout * vy) (wout * hx) "result port" = .ok dst ∧
      decodeNeConvSrcStage ws src kh kw hin sy sx pt hout th "source port" = .ok srcStage? ∧
      decodeNeConvResStage ws dst fU.toNat (if isDw then 0 else ocgU.toNat) fatU.toNat th "result port" hx vy = .ok dstStage? ∧
      op = .neConv cin hin win cout (hout * vy) (wout * hx) kh kw sy sx pt pl isDw kern src dst srcStage? dstStage? hx vy := by
  unfold decodeNeConvOp at hOk
  obtain ⟨hKn, hOk⟩ := checkKnownRegs_ok hOk
  obtain ⟨⟨cin, hin, win, cout, hout, wout⟩, ⟨kh, kw, sy, sx, pt, pl, hx, vy⟩, th, hDims, hCfg, hTh, hOk⟩ :=
    ProofHelpers.except_bind_3 hOk
  have hOk1 := checkOptReg_ok hOk
  obtain ⟨neCom, _, _, hNeCom, _, _, hOk1⟩ := ProofHelpers.except_bind_3 hOk1
  have ⟨_, hOk1⟩ := ex_ite_err hOk1
  obtain ⟨fU, neTile, ocgU, fatU, _, hFU, hNeTile, hOcgU, hFatU, _, hOk1⟩ := ProofHelpers.except_bind_5 hOk1
  extract_lets -underBinder +onlyGivenNames wuV jpDw at hOk1
  have hDwEx : ∃ isDw, (isDw = true ↔ (ws.find? (fun w => w.byteAddr == regDwGroups)).isSome = true) ∧ jpDw isDw = .ok op := by
    cases hdw : ws.find? (fun w => w.byteAddr == regDwGroups) with
    | none =>
      simp only [hdw] at hOk1
      obtain ⟨b, hb, hOk1⟩ := ex_bind_mf hOk1; cases hb
      exact ⟨false, by simp, hOk1⟩
    | some wDw =>
      simp only [hdw] at hOk1
      obtain ⟨_, _, hOk1⟩ := ex_bind_mf hOk1
      have ⟨_, _, _, _, hOk1⟩ := ex_throw_ite_4 hOk1
      obtain ⟨b, hb, hOk1⟩ := ex_bind_mf hOk1; cases hb
      exact ⟨true, by simp, hOk1⟩
  obtain ⟨isDw, hDwIff, hOk1⟩ := hDwEx
  dsimp -zeta only [jpDw] at hOk1
  obtain ⟨kern, src, dst, ⟨⟩, srcStage?, dstStage?, _, hSrc, hDst, _, hSS, hDS, hOk1⟩ := ProofHelpers.except_bind_6 hOk1
  obtain ⟨⟨⟩, _, hPure⟩ := ex_bind_mf hOk1
  cases hPure
  exact ⟨hKn, cin, hin, win, cout, hout, wout, kh, kw, sy, sx, pt, pl, hx, vy, th, neCom, fU, neTile, ocgU, fatU,
    isDw, kern, src, dst, srcStage?, dstStage?, hDims, hCfg, hTh, hNeCom, hFU, hNeTile, hOcgU, hFatU,
    hDwIff, hSrc, hDst, hSS, hDS, rfl⟩

theorem vDecodeCommonDims_match_convDims {ws : Array DecodedWrite} {d : DecodedCommonDims}
    {cin hin win cout hout wout th : Nat}
    (hV : vDecodeCommonDims ws = .ok d)
    (hDims : decodeNeConvDims ws = .ok (cin, hin, win, cout, hout, wout))
    (hTh : decodeTh ws hout = .ok th) :
    cin = d.cin ∧ hin = d.hin ∧ win = d.win ∧
    cout = d.cout ∧ hout = d.hout ∧ wout = d.wout ∧ th = d.th := by
  refine vDecodeCommonDims_match_6 hV ?_ hTh
  unfold decodeNeConvDims at hDims
  obtain ⟨vW, winU, vH, hinU, vC, vWo, hW, hWin, hH, hHin, hC, hWo, hDims⟩ := ProofHelpers.except_bind_6 hDims
  obtain ⟨woutU, vHo, houtU, vCo, hWout, hHo, hHout, hCo, hDims⟩ := ProofHelpers.except_bind_4 hDims
  have ⟨_, hDims⟩ := ex_ite_err hDims
  have hPure := checkOptReg_ok hDims
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
  rcases hPure with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨wWin, hfWin, rfl⟩ := reg_eq_find hW; obtain ⟨wHin, hfHin, rfl⟩ := reg_eq_find hH
  obtain ⟨wCin, hfCin, rfl⟩ := reg_eq_find hC; obtain ⟨wWout, hfWout, rfl⟩ := reg_eq_find hWo
  obtain ⟨wHout, hfHout, rfl⟩ := reg_eq_find hHo; obtain ⟨wCout, hfCout, rfl⟩ := reg_eq_find hCo
  exact ⟨wWin, winU, wHin, hinU, wCin, wWout, woutU, wHout, houtU, wCout,
    hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl, hfWout, hWout, rfl, hfHout, hHout, rfl, hfCout, rfl⟩

/-- Elimination lemma for `Vane.Verify.vDecodeConvCfg`. -/
theorem vDecodeConvCfg_ok {ws : Array DecodedWrite} {cfg : DecodedConvCfg}
    (h : vDecodeConvCfg ws = .ok cfg) :
    ∃ wCfg kwU khU sxU syU plU ptU hxU vyU,
      ws.find? (fun x => x.byteAddr == regConvCfg) = some wCfg ∧
      decodeFieldChecked convCfgLayout wCfg.value "kw" = .ok kwU ∧ cfg.kw = kwU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "kh" = .ok khU ∧ cfg.kh = khU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "sx" = .ok sxU ∧ cfg.sx = sxU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "sy" = .ok syU ∧ cfg.sy = syU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "pl" = .ok plU ∧ cfg.pl = plU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "pt" = .ok ptU ∧ cfg.pt = ptU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "hx" = .ok hxU ∧ cfg.hx = hxU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "vy" = .ok vyU ∧ cfg.vy = vyU.toNat := by
  unfold vDecodeConvCfg at h
  obtain ⟨wCfg, kwU, khU, sxU, syU, plU, hCfgW, hKw, hKh, hSx, hSy, hPl, h⟩ := ProofHelpers.except_bind_6 h
  obtain ⟨ptU, hxU, vyU, hPt, hHx, hVy, hP⟩ := ProofHelpers.except_bind_3 h
  cases hP
  exact ⟨wCfg, kwU, khU, sxU, syU, plU, ptU, hxU, vyU, myRequireDecodedWrite_ok hCfgW,
    hKw, rfl, hKh, rfl, hSx, rfl, hSy, rfl, hPl, rfl, hPt, rfl, hHx, rfl, hVy, rfl⟩

-- ============================================================================
-- 2. Pool Geometry, `poolInRows`, and Pool Decoder Extraction
-- ============================================================================

@[expose] def myVPoolInRows (usedH kh sh pt oh th : Nat) (isNe : Bool) : Nat := Id.run do
  if th == 0 || oh == 0 then
    return 0
  let ke := if isNe then alignUp kh sh else max kh sh
  let nTiles := convCeilDiv oh th
  let mut best := 0
  for i in [:nTiles] do
    let o0 := i * th
    let o1 := min oh (o0 + th)
    if o1 > o0 then
      let lo := o0 * sh - pt
      let hi := min usedH ((o1 - 1) * sh + ke - pt)
      let rows := hi - lo
      if rows > best then
        best := rows
  return best

private theorem forIn_id_append {α β : Type} (l1 l2 : List α) (b : β)
    (f : α → β → Id (ForInStep β)) (hYield : ∀ x y, ∃ y', f x y = pure (.yield y')) :
    Id.run (forIn (l1 ++ l2) b f) = Id.run (forIn l2 (Id.run (forIn l1 b f)) f) := by
  induction l1 generalizing b with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b', hb'⟩ := hYield x b
    simp only [List.cons_append, Id.run, List.forIn_cons, hb', pure, bind]
    exact ih b'

private theorem poolInRowsAux_eq_forIn_range' (usedH kh sh pt oh th : Nat) (isNe : Bool) (n : Nat) :
    poolInRowsAux usedH kh sh pt oh th isNe n =
    Id.run (forIn (List.range' 0 n 1) (0 : Nat) (fun i b =>
      let v := poolTileRows usedH kh sh pt oh th isNe i
      pure (ForInStep.yield (if v > b then v else b)))) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold poolInRowsAux
    rw [ih, List.range'_concat, forIn_id_append _ _ _ _ (fun _ _ => ⟨_, rfl⟩)]
    simp only [Id.run, List.forIn_cons, List.forIn_nil, pure, bind, Nat.zero_add, Nat.one_mul]
    split
    · exact Nat.max_eq_right (Nat.le_of_lt ‹_›)
    · exact Nat.max_eq_left (Nat.le_of_not_lt ‹_›)

private theorem poolInRows_eq_myVPoolInRows (usedH kh sh pt oh th : Nat) (isNe : Bool) :
    poolInRows usedH kh sh pt oh th isNe = myVPoolInRows usedH kh sh pt oh th isNe := by
  unfold poolInRows myVPoolInRows
  simp only [Id.run]
  cases h0 : (th == 0 || oh == 0) with
  | true => simp [pure]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hStepEq :
        forIn [:convCeilDiv oh th] (0 : Nat)
          (fun i r =>
            let o0 := i * th
            let o1 := min oh (o0 + th)
            if o1 > o0 then
              let lo := o0 * sh - pt
              let hi := min usedH ((o1 - 1) * sh + (if isNe then alignUp kh sh else max kh sh) - pt)
              let rows := hi - lo
              if rows > r then (pure (ForInStep.yield rows) : Id _) else pure (ForInStep.yield r)
            else pure (ForInStep.yield r)) =
        forIn (List.range' 0 (convCeilDiv oh th) 1) (0 : Nat)
          (fun i b =>
            let v := poolTileRows usedH kh sh pt oh th isNe i
            pure (ForInStep.yield (if v > b then v else b))) := by
      rw [Std.Legacy.Range.forIn_eq_forIn_range']
      have hSz : [:convCeilDiv oh th].size = convCeilDiv oh th := by
        simp [Std.Legacy.Range.size]
      rw [hSz]
      congr 1; funext i b
      dsimp only [poolTileRows]
      by_cases hgt : min oh (i * th + th) > i * th
      · simp only [hgt, Nat.not_le_of_gt hgt, ↓reduceIte]
        cases isNe
        · simp only [Bool.false_eq_true, ↓reduceIte]; split <;> rfl
        · simp only [↓reduceIte]; split <;> rfl
      · simp only [hgt, Nat.le_of_not_lt hgt, ↓reduceIte, Nat.not_lt_zero b]
    change poolInRowsAux usedH kh sh pt oh th isNe (convCeilDiv oh th) =
      Id.run (forIn [:convCeilDiv oh th] (0 : Nat) _)
    rw [hStepEq]
    exact poolInRowsAux_eq_forIn_range' usedH kh sh pt oh th isNe (convCeilDiv oh th)

@[expose] def myVerifyPoolAxisGeom
    (fullExt k s padBefore usedExt outExt : Nat) (hasExactFull : Bool)
    (axisLabel prefixMsg : String) : Except String Unit := do
  if k == 0 then
    throw s!"{prefixMsg}: pool {axisLabel} kernel size must be >= 1"
  if s != 1 && s != 2 then
    throw s!"{prefixMsg}: pool {axisLabel} stride {s} must be 1 or 2"
  if padBefore >= k then
    throw s!"{prefixMsg}: pool {axisLabel} padBefore ({padBefore}) >= kernel ({k})"
  if usedExt == 0 || outExt == 0 then
    throw s!"{prefixMsg}: pool {axisLabel} used={usedExt}, out={outExt} must be >= 1"
  if hasExactFull then
    if usedExt > fullExt then
      throw s!"{prefixMsg}: pool {axisLabel} used={usedExt} exceeds input extent {fullExt}"
    if (outExt - 1) * s >= fullExt + padBefore then
      throw s!"{prefixMsg}: pool {axisLabel} output extent {outExt} out of bounds for input {fullExt}, stride {s}, pad {padBefore}"
    let expUsed := min fullExt ((outExt - 1) * s + k - padBefore)
    if usedExt != expUsed then
      throw s!"{prefixMsg}: pool {axisLabel} used={usedExt} != expected {expUsed}"
  else
    if usedExt > (outExt - 1) * s + k - padBefore then
      throw s!"{prefixMsg}: pool {axisLabel} used={usedExt} exceeds window reach {(outExt - 1) * s + k - padBefore}"
    if (outExt - 1) * s >= usedExt + padBefore then
      throw s!"{prefixMsg}: pool {axisLabel} output extent {outExt} out of bounds for used={usedExt}, stride={s}, pad={padBefore}"
  pure ()

private theorem myVerifyPoolAxisGeom_le
    {fullExt k s padBefore usedExt outExt : Nat} {hasExactFull : Bool}
    {axisLabel prefixMsg : String}
    (h : myVerifyPoolAxisGeom fullExt k s padBefore usedExt outExt hasExactFull axisLabel prefixMsg = .ok ()) :
    hasExactFull = true → usedExt ≤ fullExt := by
  intro hEx
  subst hEx
  unfold myVerifyPoolAxisGeom at h
  have ⟨_, _, h⟩ := ProofHelpers.except_ite_throw_2 h
  have ⟨_, h⟩ := ex_throw_ite_prop h
  have ⟨_, h⟩ := ex_throw_ite h
  simp only [↓reduceIte] at h
  have ⟨hNotGt, _⟩ := ex_throw_ite_prop h
  exact Nat.le_of_not_lt hNotGt

/-- Extract `hinReg ≤ fullH ∧ winReg ≤ fullW` from pooling geometry checks over resolved `src1DmaTgt?`. -/
theorem pool_fullDims_le
    {hinReg winReg kh kw sy sx pt pl hout wout : Nat}
    {src1DmaTgt? : Option (UInt8 × BarTarget × Nat)} {prefixMsg : String}
    (hGeomH :
      let d := match src1DmaTgt? with
        | some (_, .surface s, _) => (s.height.toNat, s.width.toNat, true)
        | _ => (hinReg, winReg, false)
      myVerifyPoolAxisGeom d.1 kh sy pt hinReg hout d.2.2 "H" prefixMsg = .ok ())
    (hGeomW :
      let d := match src1DmaTgt? with
        | some (_, .surface s, _) => (s.height.toNat, s.width.toNat, true)
        | _ => (hinReg, winReg, false)
      myVerifyPoolAxisGeom d.2.1 kw sx pl winReg wout d.2.2 "W" prefixMsg = .ok ()) :
    let d := match src1DmaTgt? with
      | some (_, .surface s, _) => (s.height.toNat, s.width.toNat, true)
      | _ => (hinReg, winReg, false)
    hinReg ≤ d.1 ∧ winReg ≤ d.2.1 := by
  cases src1DmaTgt? with
  | none => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | some p =>
    rcases p with ⟨_, tgt, _⟩
    cases tgt with
    | surface s => exact ⟨myVerifyPoolAxisGeom_le hGeomH rfl, myVerifyPoolAxisGeom_le hGeomW rfl⟩
    | scratch _ | kernel _ | configZero => exact ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- Stage-range bound for `decodePoolSrcStage` (64-byte aligned staging extent). -/
theorem decodePoolSrcStage_l2_bounds {ws : Array DecodedWrite} {isNe : Bool} {src : MemRegion}
    {hin kh sy pt hout th : Nat} {srcStage? : Option L2Range} {wB wR : DecodedWrite}
    (hfB : ws.find? (fun x => x.byteAddr == regSrc1Base) = some wB)
    (hfR : ws.find? (fun x => x.byteAddr == regSrc1RowStride) = some wR)
    (hSS : decodePoolSrcStage ws isNe src hin kh sy pt hout th "source port" = .ok srcStage?) :
    ∀ r, srcStage? = some r →
      r.lo = wB.value.toNat ∧
      r.hi ≤ wB.value.toNat + alignUp (myVPoolInRows hin kh sy pt hout th isNe * wR.value.toNat) 64 := by
  intro r hr
  obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ := decodeSrcStage_reg2_ok (hSS.trans (congrArg Except.ok hr))
  rw [hfB] at hfB'; cases hfB'; rw [hfR] at hfR'; cases hfR'
  exact ⟨hLo, by rw [hHi, poolInRows_eq_myVPoolInRows]; exact Nat.add_le_add_left (alignUp64_ge_mf _) _⟩

theorem vDecodeCommonDims_match_poolDims {ws : Array DecodedWrite} {d : DecodedCommonDims}
    {cin hin win cout hout wout th : Nat}
    (hV : vDecodeCommonDims ws = .ok d)
    (hDims : decodePePoolDims ws = .ok (cin, hin, win, cout, hout, wout))
    (hTh : decodeTh ws hout = .ok th) :
    cin = d.cin ∧ hin = d.hin ∧ win = d.win ∧
    cout = d.cout ∧ hout = d.hout ∧ wout = d.wout ∧ th = d.th := by
  refine vDecodeCommonDims_match_6 hV ?_ hTh
  unfold decodePePoolDims at hDims
  obtain ⟨vW, winU, vH, hinU, vC, vWo, hW, hWin, hH, hHin, hC, hWo, hDims⟩ := ProofHelpers.except_bind_6 hDims
  obtain ⟨woutU, vHo, houtU, vCo, hWout, hHo, hHout, hCo, hDims⟩ := ProofHelpers.except_bind_4 hDims
  have ⟨_, _, hDims⟩ := ProofHelpers.except_ite_throw_2 hDims
  have hPure := checkOptReg_ok hDims
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
  rcases hPure with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨wWin, hfWin, rfl⟩ := reg_eq_find hW; obtain ⟨wHin, hfHin, rfl⟩ := reg_eq_find hH
  obtain ⟨wCin, hfCin, rfl⟩ := reg_eq_find hC; obtain ⟨wWout, hfWout, rfl⟩ := reg_eq_find hWo
  obtain ⟨wHout, hfHout, rfl⟩ := reg_eq_find hHo; obtain ⟨wCout, hfCout, rfl⟩ := reg_eq_find hCo
  exact ⟨wWin, winU, wHin, hinU, wCin, wWout, woutU, wHout, houtU, wCout,
    hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl, hfWout, hWout, rfl, hfHout, hHout, rfl, hfCout, rfl⟩

private theorem decodePoolConvCfg_extract {ws : Array DecodedWrite}
    {maxKh maxKw : Nat} {label : String} {kh kw sy sx pt pl : Nat}
    (hOk : decodePoolConvCfg ws maxKh maxKw label = .ok (kh, kw, sy, sx, pt, pl)) :
    ∃ wCfg kwU khU sxU syU plU ptU,
      ws.find? (fun x => x.byteAddr == regConvCfg) = some wCfg ∧
      decodeFieldChecked convCfgLayout wCfg.value "kw" = .ok kwU ∧ kw = kwU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "kh" = .ok khU ∧ kh = khU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "sx" = .ok sxU ∧ sx = sxU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "sy" = .ok syU ∧ sy = syU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "pl" = .ok plU ∧ pl = plU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "pt" = .ok ptU ∧ pt = ptU.toNat := by
  unfold decodePoolConvCfg at hOk
  obtain ⟨vCfg, kwU, khU, sxU, syU, plU, hCfg, hKw, hKh, hSx, hSy, hPl, hOk⟩ := ProofHelpers.except_bind_6 hOk
  obtain ⟨ptU, _, _, hPt, _, _, hOk⟩ := ProofHelpers.except_bind_3 hOk
  have ⟨_, _, _, _, hOk⟩ := ex_throw_ite_4 hOk
  cases hOk
  obtain ⟨wCfg, hfCfg, rfl⟩ := reg_eq_find hCfg
  exact ⟨wCfg, kwU, khU, sxU, syU, plU, ptU, hfCfg, hKw, rfl, hKh, rfl, hSx, rfl, hSy, rfl, hPl, rfl, hPt, rfl⟩

theorem vVerifyPoolConvCfg_match {ws : Array DecodedWrite} {maxKh maxKw maxKh2 maxKw2 : Nat}
    {label label2 prefixMsg : String} {cfg : DecodedConvCfg} {kh kw sy sx pt pl : Nat}
    (hV : vVerifyPoolConvCfg ws maxKh maxKw label prefixMsg = .ok cfg)
    (hCfg : decodePoolConvCfg ws maxKh2 maxKw2 label2 = .ok (kh, kw, sy, sx, pt, pl)) :
    kh = cfg.kh ∧ kw = cfg.kw ∧ sy = cfg.sy ∧ sx = cfg.sx ∧ pt = cfg.pt ∧ pl = cfg.pl := by
  unfold vVerifyPoolConvCfg at hV
  obtain ⟨c0, hC0, hV⟩ := ex_bind_mf hV
  have ⟨_, _, _, _, hP⟩ := ex_throw_ite_4 hV
  cases hP
  obtain ⟨wCfg, kwU, khU, sxU, syU, plU, ptU, _, _, hfC, hKw, hEKw, hKh, hEKh, hSx, hESx, hSy, hESy, hPl, hEPl, hPt, hEPt, _, _, _, _⟩ :=
    vDecodeConvCfg_ok hC0
  obtain ⟨wCfg', kwU', khU', sxU', syU', plU', ptU', hfC', hKw', hKW2, hKh', hKH2, hSx', hSX2, hSy', hSY2, hPl', hPL2, hPt', hPT2⟩ :=
    decodePoolConvCfg_extract hCfg
  rw [hfC] at hfC'; cases hfC'
  rw [hKw] at hKw'; cases hKw'; rw [hKh] at hKh'; cases hKh'
  rw [hSx] at hSx'; cases hSx'; rw [hSy] at hSy'; cases hSy'
  rw [hPl] at hPl'; cases hPl'; rw [hPt] at hPt'; cases hPt'
  exact ⟨hKH2.trans hEKh.symm, hKW2.trans hEKw.symm, hSY2.trans hESy.symm,
    hSX2.trans hESx.symm, hPT2.trans hEPt.symm, hPL2.trans hEPl.symm⟩

theorem decodePePoolOp_extract {info : HwxInfo}
    {ws : Array DecodedWrite} {op : DecodedTaskOp}
    (hOk : decodePePoolOp info ws = .ok op) :
    ws.find? (fun w => !pePoolRegs.contains w.byteAddr) = none ∧
    ∃ cin hin win cout hout wout kh kw sy sx pt pl th kind src dst srcStage? dstStage?,
      decodePePoolDims ws = .ok (cin, hin, win, cout, hout, wout) ∧
      decodePoolConvCfg ws 5 5 "PE pool" = .ok (kh, kw, sy, sx, pt, pl) ∧
      decodeTh ws hout = .ok th ∧
      decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
        regSrc1Base regSrc1ChanStride regSrc1RowStride
        regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
        cin hin win "source port" = .ok src ∧
      decodeResMemPort info ws cout hout wout "result port" = .ok dst ∧
      decodePoolSrcStage ws false src hin kh sy pt hout th "source port" = .ok srcStage? ∧
      decodeResStage ws false dst cout wout th "result port" = .ok dstStage? ∧
      op = .pePool cin hin win cout hout wout kh kw sy sx pt pl kind src dst srcStage? dstStage? := by
  unfold decodePePoolOp at hOk
  obtain ⟨hKn, hOk⟩ := checkKnownRegs_ok hOk
  obtain ⟨⟨cin, hin, win, cout, hout, wout⟩, _, hDims, _, hOk⟩ := ProofHelpers.except_bind_2 hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨_, _, _, _, hOk⟩ := ProofHelpers.except_bind_2 hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨⟨kh, kw, sy, sx, pt, pl⟩, th, hCfg, hTh, hOk⟩ := ProofHelpers.except_bind_2 hOk
  have hOk1 := checkOptReg_ok hOk
  obtain ⟨kind, src, dst, ⟨⟩, srcStage?, dstStage?, _, hSrc, hDst, _, hSS, hDS, hOk1⟩ := ProofHelpers.except_bind_6 hOk1
  obtain ⟨⟨⟩, _, hPure⟩ := ex_bind_mf hOk1
  cases hPure
  exact ⟨hKn, cin, hin, win, cout, hout, wout, kh, kw, sy, sx, pt, pl, th, kind, src, dst, srcStage?, dstStage?,
    hDims, hCfg, hTh, hSrc, hDst, hSS, hDS, rfl⟩

theorem decodeNePoolOp_extract {info : HwxInfo}
    {ws : Array DecodedWrite} {op : DecodedTaskOp}
    (hOk : decodeNePoolOp info ws = .ok op) :
    ws.find? (fun w => !nePoolRegs.contains w.byteAddr) = none ∧
    ∃ cin hin win cout hout wout kh kw sy sx pt pl th kind src dst srcStage? dstStage?,
      decodePePoolDims ws = .ok (cin, hin, win, cout, hout, wout) ∧
      decodePoolConvCfg ws 15 8 "NE pool" = .ok (kh, kw, sy, sx, pt, pl) ∧
      decodeTh ws hout = .ok th ∧
      decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
        regSrc1Base regSrc1ChanStride regSrc1RowStride
        regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
        cin hin win "source port" = .ok src ∧
      decodeResMemPort info ws cout hout wout "result port" = .ok dst ∧
      decodePoolSrcStage ws true src hin kh sy pt hout th "source port" = .ok srcStage? ∧
      decodeResStage ws true dst cout wout th "result port" = .ok dstStage? ∧
      op = .nePool cin hin win cout hout wout kh kw sy sx pt pl kind src dst srcStage? dstStage? := by
  unfold decodeNePoolOp at hOk
  obtain ⟨hKn, hOk⟩ := checkKnownRegs_ok hOk
  obtain ⟨⟨cin, hin, win, cout, hout, wout⟩, ⟨kh, kw, sy, sx, pt, pl⟩, _, _, hDims, hCfg, _, _, hOk⟩ :=
    ProofHelpers.except_bind_4 hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨_, _, _, _, _, _, hOk⟩ := ProofHelpers.except_bind_3 hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨_, _, _, _, hOk⟩ := ProofHelpers.except_bind_2 hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨th, hTh, hOk⟩ := ex_bind_mf hOk
  have hOk1 := checkOptReg_ok hOk
  obtain ⟨kind, src, dst, ⟨⟩, srcStage?, dstStage?, _, hSrc, hDst, _, hSS, hDS, hOk1⟩ := ProofHelpers.except_bind_6 hOk1
  obtain ⟨⟨⟩, _, hPure⟩ := ex_bind_mf hOk1
  cases hPure
  exact ⟨hKn, cin, hin, win, cout, hout, wout, kh, kw, sy, sx, pt, pl, th, kind, src, dst, srcStage?, dstStage?,
    hDims, hCfg, hTh, hSrc, hDst, hSS, hDS, rfl⟩

end Vane.Proofs
