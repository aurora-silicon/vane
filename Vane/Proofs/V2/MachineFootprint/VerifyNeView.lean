module

public import Vane.Proofs.V2.MachineFootprint.VerifyCommon
import all Vane.Verify

public section

/-!
# NE View Op-Family Footprint Containment (`verifyNeViewTaskMulti_footprint`)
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

private theorem neView_l2_src1_step
    {ws : Array DecodedWrite} {t batchN c h w th : Nat} {ctrl : NeViewCtrl}
    {m1V : UInt32} {src : NeViewSrcPort} {srcStage? : Option L2Range}
    {wSrc1Base wSrc1Row : DecodedWrite}
    {l2Accs0 : Array VerifiedL2Access}
    {mL2B : Except String Unit} {mStage1 mStage2 : Except String DecodedWrite}
    {cL2_1 : Bool} {eL2_1 eL2_2 : String}
    {cStg1 cStg2 cStg3 : DecodedWrite → DecodedWrite → Bool}
    {eStg1 eStg2 eStg3 : DecodedWrite → DecodedWrite → String}
    {k : Unit → Array VerifiedL2Access → Except String VerifiedTaskFootprint}
    {fp : VerifiedTaskFootprint}
    (hfS1B : ws.find? (fun x => x.byteAddr == regSrc1Base) = some wSrc1Base)
    (hfS1R : ws.find? (fun x => x.byteAddr == regSrc1RowStride) = some wSrc1Row)
    (hS1L2Ex : m1V = portModeL2 →
      src.target = .l2 ∧ src.isL2 = true ∧
      ∃ wB wR,
        ws.find? (fun w => w.byteAddr == regSrc1Base) = some wB ∧
        ws.find? (fun w => w.byteAddr == regSrc1RowStride) = some wR ∧
        src.base = wB.value.toNat ∧ src.hStride = wR.value.toNat)
    (hS1DmaNe : m1V ≠ portModeL2 → src.target ≠ .l2)
    (hSS : decodeNeViewSrcStage ws src c w th ctrl = .ok srcStage?)
    (hVer :
      (let s1L2B := wSrc1Base.value.toNat
       if (m1V == portModeL2) = true then do
         let _ ← mL2B
         if cL2_1 then throw eL2_1
         if wSrc1Row.value.toNat != c * (2 * alignUp w 8) then throw eL2_2
         k () (l2Accs0.push
           { lo := s1L2B
             hi := s1L2B + alignUp (h * (c * (2 * alignUp w 8))) 64
             isWrite := false, role := .src1L2 })
       else do
         let w1 ← mStage1
         let w2 ← mStage2
         if cStg1 w1 w2 then throw (eStg1 w1 w2)
         if cStg2 w1 w2 then throw (eStg2 w1 w2)
         if cStg3 w1 w2 then throw (eStg3 w1 w2)
         k () (l2Accs0.push
           { lo := s1L2B
             hi := s1L2B + th * wSrc1Row.value.toNat
             isWrite := true, role := .src1Stage })) = .ok fp) :
    ∃ (l2_1 : Array VerifiedL2Access),
      (src.target = .l2 →
        ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.lo ≤ src.base ∧
          src.base + src.extent batchN c h w ≤ a.hi) ∧
      (∀ r, srcStage? = some r →
        ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
      k () l2_1 = .ok fp := by
  cases hL2 : (m1V == portModeL2) with
  | true =>
    simp -zeta only [hL2, ↓reduceIte] at hVer
    obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer
    have ⟨_, hVer⟩ := ex_throw_ite hVer
    have ⟨hRowEq, hVer⟩ := ex_throw_ite hVer
    have hModeL2 : m1V = portModeL2 := beq_iff_eq.mp hL2
    obtain ⟨hTgtL2, hIsL2, wB', wR', hfB', hfR', hB, hR⟩ := hS1L2Ex hModeL2
    rw [hfS1B] at hfB'; cases hfB'; rw [hfS1R] at hfR'; cases hfR'
    have hRowVal : wSrc1Row.value.toNat = c * (2 * alignUp w 8) := bne_eq_false_iff_eq.mp hRowEq
    refine ⟨_, ?_, ?_, hVer⟩
    · intro _
      refine ⟨_, mem_toList_push_right _ _, trivial, by simp [hB], ?_⟩
      rw [NeViewSrcPort.extent, hIsL2, hB, hR, hRowVal]; simp
    · intro r hr
      have hNone := (decodeNeViewSrcStage_props hSS).1 hTgtL2
      rw [hNone] at hr; cases hr
  | false =>
    simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer
    obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer
    obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer
    have ⟨_, hVer⟩ := ex_throw_ite hVer
    have ⟨_, hVer⟩ := ex_throw_ite hVer
    have ⟨_, hVer⟩ := ex_throw_ite hVer
    have hModeNe : m1V ≠ portModeL2 := beq_eq_false_iff_ne.mp hL2
    have hTgtNe := hS1DmaNe hModeNe
    refine ⟨_, ?_, ?_, hVer⟩
    · intro hEq; exact absurd hEq hTgtNe
    · intro r hr
      obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ :=
        decodeNeViewSrcStage_some_extract (hSS.trans (congrArg Except.ok hr))
      rw [hfS1B] at hfB'; cases hfB'; rw [hfS1R] at hfR'; cases hfR'
      refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [hLo], ?_⟩
      rw [hHi, hLo]; simp

private theorem neView_l2_res_step
    {target : Target} {ws : Array DecodedWrite} {t batchN c h w th : Nat}
    {ctrl : NeViewCtrl} {outC outW : Nat}
    {resIsL2 direct : Bool} {mResV dirU fU ocgU fatU : UInt32}
    {dst : NeViewDstPort} {dstStage? : Option L2Range}
    {wResCfg wResBase : DecodedWrite}
    {l2_1 : Array VerifiedL2Access}
    {mL2B : Except String Unit} {mResChs mResRow : Except String DecodedWrite}
    {cL2_1 : DecodedWrite → DecodedWrite → Bool} {eL2_1 eL2_2 : DecodedWrite → DecodedWrite → String}
    {cDma0 : Bool} {eDma0 : String}
    {mDirB : Except String Unit}
    {pDout : Prop} [Decidable pDout] {eDout : String}
    {mND1 mND2 mND3 mND4 : Except String DecodedWrite}
    {cND1 cND2 cND3 : DecodedWrite → DecodedWrite → DecodedWrite → DecodedWrite → Bool}
    {eND1 eND2 eND3 : DecodedWrite → DecodedWrite → DecodedWrite → DecodedWrite → String}
    {k : Unit → Array VerifiedL2Access → Except String VerifiedTaskFootprint}
    {fp : VerifiedTaskFootprint}
    (hResIsL2 : resIsL2 = (mResV == portModeL2))
    (hDirectEq : direct = (dirU == 1))
    (hfResCfg : ws.find? (fun x => x.byteAddr == regResCfg) = some wResCfg)
    (hDirU : decodeFieldChecked resCfgMultiLayout wResCfg.value "direct" = .ok dirU)
    (hfResB : ws.find? (fun x => x.byteAddr == regResBase) = some wResBase)
    (hCtrlF : ctrl.f = fU.toNat) (hCtrlOcg : ctrl.ocg = ocgU.toNat) (hCtrlFat : ctrl.fat = fatU.toNat)
    (hResL2Ex : mResV = portModeL2 →
      dst.target = .l2 ∧ dst.isL2 = true ∧ ctrl.transposeCW = false ∧
      ∃ wB wR,
        ws.find? (fun w => w.byteAddr == regResBase) = some wB ∧
        ws.find? (fun w => w.byteAddr == regResRowStride) = some wR ∧
        dst.base = wB.value.toNat ∧ dst.hStride = wR.value.toNat)
    (hResDmaNe : mResV ≠ portModeL2 → dst.target ≠ .l2)
    (hDS : decodeNeViewDstStage target ws dst c w th ctrl = .ok dstStage?)
    (hVer :
      (let resL2B := wResBase.value.toNat
       if resIsL2 = true then do
         let _ ← mL2B
         let wResChs ← mResChs
         let wResRow ← mResRow
         if cL2_1 wResChs wResRow then throw (eL2_1 wResChs wResRow)
         if wResRow.value.toNat != c * (2 * alignUp w 8) then throw (eL2_2 wResChs wResRow)
         k () (l2_1.push
           { lo := resL2B
             hi := resL2B + alignUp (h * (c * (2 * alignUp w 8))) 64
             isWrite := true, role := .resL2 })
       else do
         if cDma0 then throw eDma0
         if direct = true then do
           let _ ← mDirB
           k () (l2_1.push
             { lo := resL2B
               hi := resL2B + ((1 : Nat) <<< (fU.toNat + ocgU.toNat + fatU.toNat)) * 512
               isWrite := true, role := .resStage })
         else do
           if pDout then throw eDout
           let w1 ← mND1
           let wResRow ← mND2
           let w3 ← mND3
           let w4 ← mND4
           if cND1 w1 wResRow w3 w4 then throw (eND1 w1 wResRow w3 w4)
           if cND2 w1 wResRow w3 w4 then throw (eND2 w1 wResRow w3 w4)
           if cND3 w1 wResRow w3 w4 then throw (eND3 w1 wResRow w3 w4)
           k () (l2_1.push
             { lo := resL2B
               hi := resL2B + th * wResRow.value.toNat
               isWrite := true, role := .resStage })) = .ok fp)
    (hmResRow : ∀ x, mResRow = .ok x → ws.find? (fun w => w.byteAddr == regResRowStride) = some x)
    (hmND2 : ∀ x, mND2 = .ok x → ws.find? (fun w => w.byteAddr == regResRowStride) = some x) :
    ∃ (l2_2 : Array VerifiedL2Access),
      (∀ x ∈ l2_1.toList, x ∈ l2_2.toList) ∧
      (dst.target = .l2 →
        ∃ a ∈ l2_2.toList, l2OpTouches (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ dst.base ∧
          dst.base + dst.extent batchN outC h outW ≤ a.hi) ∧
      (∀ r, dstStage? = some r →
        ∃ a ∈ l2_2.toList, l2OpTouches (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
      k () l2_2 = .ok fp := by
  cases hL2 : resIsL2 with
  | true =>
    simp -zeta only [hL2, ↓reduceIte] at hVer
    obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer
    obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer
    obtain ⟨wResRow, hRRW, hVer⟩ := ex_bind_mf hVer
    have hfRR := hmResRow wResRow hRRW
    have ⟨_, hVer⟩ := ex_throw_ite hVer
    have ⟨hRowEq, hVer⟩ := ex_throw_ite hVer
    have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hL2)
    obtain ⟨hTgtL2, hIsL2, _, wB', wR', hfB', hfR', hB, hR⟩ := hResL2Ex hModeL2
    rw [hfResB] at hfB'; cases hfB'; rw [hfRR] at hfR'; cases hfR'
    have hRowVal : wResRow.value.toNat = c * (2 * alignUp w 8) := bne_eq_false_iff_eq.mp hRowEq
    refine ⟨_, fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer⟩
    · intro _
      refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [hB], ?_⟩
      rw [NeViewDstPort.extent, hIsL2, hB, hR, hRowVal]; simp
    · intro r hr
      have hNone := (decodeNeViewDstStage_props hDS).1 hTgtL2
      rw [hNone] at hr; cases hr
  | false =>
    simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer
    have ⟨_, hVer⟩ := ex_throw_ite hVer
    have hModeNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hL2)
    have hTgtNe := hResDmaNe hModeNe
    cases hDir : direct with
    | true =>
      simp -zeta only [hDir, ↓reduceIte] at hVer
      obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer
      have hDir1 : dirU = 1 := beq_iff_eq.mp (hDirectEq.symm.trans hDir)
      refine ⟨_, fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer⟩
      · intro hEq; exact absurd hEq hTgtNe
      · intro r hr
        obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, hD1, _⟩ :=
          decodeNeViewDstStage_some_extract (hDS.trans (congrArg Except.ok hr))
        rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'
        rw [hfResB] at hfB'; cases hfB'
        have hHi := hD1 hDir1
        refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [hLo], ?_⟩
        rw [hHi, hLo, hCtrlF, hCtrlOcg, hCtrlFat]; simp
    | false =>
      simp -zeta only [hDir, Bool.false_eq_true, ↓reduceIte] at hVer
      have ⟨_, hVer⟩ := ex_throw_ite_prop hVer
      dsimp -zeta only at hVer
      obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer
      obtain ⟨wResRow, hRRW, hVer⟩ := ex_bind_mf hVer
      obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer
      obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer
      have hfRR := hmND2 wResRow hRRW
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      have hDirNe1 : dirU ≠ 1 := beq_eq_false_iff_ne.mp (hDirectEq.symm.trans hDir)
      refine ⟨_, fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer⟩
      · intro hEq; exact absurd hEq hTgtNe
      · intro r hr
        obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, _, hDNe⟩ :=
          decodeNeViewDstStage_some_extract (hDS.trans (congrArg Except.ok hr))
        rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'
        rw [hfResB] at hfB'; cases hfB'
        obtain ⟨wR', hfR', hHi⟩ := hDNe hDirNe1
        rw [hfRR] at hfR'; cases hfR'
        refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [hLo], ?_⟩
        rw [hHi, hLo]; simp

private theorem neView_s1Tgt_step
    {info : HwxInfo} {ws : Array DecodedWrite} {m1V : UInt32}
    {src : NeViewSrcPort} {fp : VerifiedTaskFootprint}
    {cL2 : Bool} {eL2 : String} {mOmit : Except String Unit}
    {mBp : Except String (UInt8 × BarTarget × Nat × Nat)}
    {sC1 : ValidatedSurface → Bool} {sE1 : (UInt8 × BarTarget × Nat × Nat) → ValidatedSurface → String}
    {scC1 scC2 : (UInt8 × BarTarget × Nat × Nat) → Bool}
    {scE1 scE2 othE : (UInt8 × BarTarget × Nat × Nat) → String}
    {k : Option (UInt8 × BarTarget × Nat) → Except String VerifiedTaskFootprint}
    (hS1Dma : m1V ≠ portModeL2 →
      ∃ wLo wHi slot tgt,
        ws.find? (fun w => w.byteAddr == regSrc1BaseLo) = some wLo ∧
        ws.find? (fun w => w.byteAddr == regSrc1BaseHi) = some wHi ∧
        wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
        resolveBarTarget info slot = .ok tgt ∧
        src.base = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) ∧
        match tgt with
        | .surface s => src.target = .inputSurf s.sect.addr s.span.toNat
        | .scratch sc => src.target = .scratch sc.size.toNat
        | _ => False)
    (hVer :
      (if (m1V == portModeL2) = true then do
         if cL2 then throw eL2
         mOmit
         let r ← (pure none : Except String (Option (UInt8 × BarTarget × Nat)))
         k r
       else do
         let x ← mBp
         match x.2.1 with
         | .surface s =>
           if sC1 s then throw (sE1 x s)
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
        ws.find? (fun w => w.byteAddr == regSrc1BaseLo) = some wLo ∧
        ws.find? (fun w => w.byteAddr == regSrc1BaseHi) = some wHi ∧
        wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
        resolveBarTarget info slot = .ok tgt ∧
        off = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat)) :
    ∃ s1Tgt,
      (m1V = portModeL2 → s1Tgt = none) ∧
      (m1V ≠ portModeL2 → ∃ slot tgt off, s1Tgt = some (slot, tgt, off) ∧
        resolveBarTarget info slot = .ok tgt ∧
        src.base = off ∧
        match tgt with
        | .surface s => src.target = .inputSurf s.sect.addr s.span.toNat
        | .scratch sc => src.target = .scratch sc.size.toNat
        | _ => False) ∧
      k s1Tgt = .ok fp := by
  cases hL2 : (m1V == portModeL2) with
  | true =>
    simp -zeta only [hL2, ↓reduceIte] at hVer
    have ⟨_, hVer⟩ := ex_throw_ite hVer
    obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer
    obtain ⟨_, hP, hVer⟩ := ex_bind_mf hVer; cases hP
    have hEq := beq_iff_eq.mp hL2
    exact ⟨none, fun _ => rfl, fun hne => absurd hEq hne, hVer⟩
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
      obtain ⟨_, hP, hVer⟩ := ex_bind_mf hVer; cases hP
      exact ⟨some (slot, .surface s, off), fun heq => absurd heq hNe,
        fun _ => ⟨slot, .surface s, off, rfl, hResT, hB1.trans hOff.symm, hTgtMatch⟩, hVer⟩
    | scratch sc =>
      dsimp -zeta only at hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      obtain ⟨_, hP, hVer⟩ := ex_bind_mf hVer; cases hP
      exact ⟨some (slot, .scratch sc, off), fun heq => absurd heq hNe,
        fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hB1.trans hOff.symm, hTgtMatch⟩, hVer⟩
    | kernel _ => exact False.elim hTgtMatch
    | configZero => exact False.elim hTgtMatch

private theorem neView_resTgt_step
    {info : HwxInfo} {ws : Array DecodedWrite} {mResV : UInt32} {resIsL2 : Bool}
    {dst : NeViewDstPort} {fp : VerifiedTaskFootprint}
    {src1DmaTarget? : Option (UInt8 × BarTarget × Nat)}
    {cL2 : Bool} {eL2 : String} {mOmit : Except String Unit}
    {mBp : Except String (UInt8 × BarTarget × Nat × Nat)}
    {sC1 : ValidatedSurface → Bool} {sE1 : (UInt8 × BarTarget × Nat × Nat) → ValidatedSurface → String}
    {sA1 : (UInt8 × BarTarget × Nat × Nat) → String}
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
         if cL2 then throw eL2
         mOmit
         let r ← (pure none : Except String (Option (UInt8 × BarTarget × Nat)))
         k r
       else do
         let x ← mBp
         match x.2.1 with
         | .surface s =>
           if sC1 s then throw (sE1 x s)
           if let some (s1Slot, .surface _, _) := src1DmaTarget? then
             if x.1 == s1Slot then throw (sA1 x)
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
    have ⟨_, hVer⟩ := ex_throw_ite hVer
    obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer
    obtain ⟨_, hP, hVer⟩ := ex_bind_mf hVer; cases hP
    exact ⟨none, fun _ => rfl, (fun hc => by cases hc), hVer⟩
  | false =>
    simp -zeta only [hRL2, Bool.false_eq_true, ↓reduceIte] at hVer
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
      dsimp -zeta only at hVer
      extract_lets -underBinder +onlyGivenNames jpA1 at hVer
      have hVerA : jpA1 () = Except.ok fp := by
        split at hVer
        · exact (ex_throw_ite hVer).2
        · exact hVer
      dsimp -zeta only [jpA1] at hVerA
      obtain ⟨_, hP, hVerA⟩ := ex_bind_mf hVerA; cases hP
      exact ⟨some (slot, .surface s, off), (fun hc => by cases hc),
        fun _ => ⟨slot, .surface s, off, rfl, hResT, hBR.trans hOff.symm, hTgtMatch⟩, hVerA⟩
    | scratch sc =>
      dsimp -zeta only at hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      obtain ⟨_, hP, hVer⟩ := ex_bind_mf hVer; cases hP
      exact ⟨some (slot, .scratch sc, off), (fun hc => by cases hc),
        fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hBR.trans hOff.symm, hTgtMatch⟩, hVer⟩
    | kernel _ => exact False.elim hTgtMatch
    | configZero => exact False.elim hTgtMatch

private theorem neView_dram1_step
    {info : HwxInfo} {t batchN c h w : Nat} {m1V : UInt32}
    {src : NeViewSrcPort} {src1DmaTgt? : Option (UInt8 × BarTarget × Nat)}
    {dramAccs0 : Array VerifiedDramAccess} {sync0 : TaskSyncInfo}
    {fp : VerifiedTaskFootprint}
    {resOf : BarTarget → BarResource} {capOf : BarTarget → Nat}
    {mDep : Except String (Nat × Nat)} {mFmt : Except String DecodedWrite}
    {mkSync : Nat × Nat → TaskSyncInfo}
    {eFmt : DecodedWrite → String} {eOff : BarTarget → Nat → String}
    {mInR mInP mInD mInN : Except String Nat}
    {eCap : BarTarget → Nat → Nat → Nat → Nat → Nat → String}
    {k : Unit → Array VerifiedDramAccess → TaskSyncInfo → Except String VerifiedTaskFootprint}
    (hS1L2 : m1V = portModeL2 → src.target = .l2)
    (hS1IsL2F : m1V ≠ portModeL2 → src.isL2 = false)
    (hS1TgtL2 : m1V = portModeL2 → src1DmaTgt? = none)
    (hS1TgtDma : m1V ≠ portModeL2 → ∃ slot tgt off, src1DmaTgt? = some (slot, tgt, off) ∧
      resolveBarTarget info slot = .ok tgt ∧
      src.base = off ∧
      match tgt with
      | .surface s => src.target = .inputSurf s.sect.addr s.span.toNat
      | .scratch sc => src.target = .scratch sc.size.toNat
      | _ => False)
    (hVer :
      (if let some (_, tgt, off) := src1DmaTgt? then do
         let x ← mDep
         let sync := mkSync x
         let wFmt ← mFmt
         if wFmt.value != srcFmtWordP1 then throw (eFmt wFmt)
         if off % 64 != 0 then throw (eOff tgt off)
         let inR ← mInR
         let inP ← mInP
         let inD ← mInD
         let inN ← mInN
         let rawInExt := 2 * w + (h - 1) * inR + (c - 1) * inP + (1 - 1) * inD + (batchN - 1) * inN
         let alignedInEnd := alignUp (off + rawInExt) 64
         if alignedInEnd > capOf tgt then throw (eCap tgt off inR inP inD inN)
         k () (dramAccs0.push { resource := resOf tgt, lo := off, hi := alignedInEnd, isWrite := false, port := .src1Dma }) sync
       else k () dramAccs0 sync0) = .ok fp)
    (hInREq : m1V ≠ portModeL2 → ∀ v, mInR = .ok v → v = src.hStride)
    (hInPEq : m1V ≠ portModeL2 → ∀ v, mInP = .ok v → v = src.cStride)
    (hInNEq : m1V ≠ portModeL2 → ∀ v, mInN = .ok v → v = src.nStride)
    (hResSurf : ∀ s, resOf (.surface s) = mySurfRes info s := by intro _; rfl)
    (hResSc : ∀ sc, resOf (.scratch sc) = .scratch := by intro _; rfl) :
    ∃ (d1 : Array VerifiedDramAccess) (sy1 : TaskSyncInfo),
      (src.target ≠ .l2 →
        ∃ a ∈ d1.toList, (.s1 t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) src.target a.resource ∧
          a.isWrite = false ∧ a.lo ≤ src.base ∧ src.base + src.extent batchN c h w ≤ a.hi) ∧
      k () d1 sy1 = .ok fp := by
  by_cases hMode : m1V = portModeL2
  · have hNone := hS1TgtL2 hMode
    cases src1DmaTgt? with
    | none => exact ⟨dramAccs0, sync0, fun hne => absurd (hS1L2 hMode) hne, hVer⟩
    | some _ => cases hNone
  · obtain ⟨slot, tgt, off, hSome, hResT, hB1, hTgtMatch⟩ := hS1TgtDma hMode
    have hIsL2F := hS1IsL2F hMode
    cases src1DmaTgt? with
    | none => cases hSome
    | some v =>
      cases hSome; dsimp -zeta only at hVer
      obtain ⟨⟨_, _⟩, _, hVer⟩ := ex_bind_mf hVer
      obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      have ⟨hOffMod, hVer⟩ := ex_throw_ite hVer
      have hOff64 : off % 64 = 0 := bne_eq_false_iff_eq.mp hOffMod
      obtain ⟨inR, hInR, hVer⟩ := ex_bind_mf hVer
      obtain ⟨inP, hInP, hVer⟩ := ex_bind_mf hVer
      obtain ⟨inD, _, hVer⟩ := ex_bind_mf hVer
      obtain ⟨inN, hInN, hVer⟩ := ex_bind_mf hVer
      have ⟨_, hVer⟩ := ex_throw_ite_prop hVer
      have hEqR := hInREq hMode inR hInR
      have hEqP := hInPEq hMode inP hInP
      have hEqN := hInNEq hMode inN hInN
      have hEndEq : alignUp (off + (2 * w + (h - 1) * inR + (c - 1) * inP + (1 - 1) * inD + (batchN - 1) * inN)) 64 =
          off + src.extent batchN c h w := by
        rw [hEqR, hEqP, hEqN]
        rw [alignUp64_add_left hOff64, NeViewSrcPort.extent, hIsL2F]; simp
      cases tgt with
      | surface s =>
        refine ⟨_, _, ?_, hVer⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, ?_, rfl, ?_, ?_⟩
        · dsimp only; rw [hTgtMatch, hResSurf s]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩
        · dsimp only; rw [hB1]; exact Nat.le_refl _
        · dsimp only; rw [hB1, hEndEq]; exact Nat.le_refl _
      | scratch sc =>
        refine ⟨_, _, ?_, hVer⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, by dsimp only; rw [hTgtMatch, hResSc sc]; rfl, rfl, ?_, ?_⟩
        · dsimp only; rw [hB1]; exact Nat.le_refl _
        · dsimp only; rw [hB1, hEndEq]; exact Nat.le_refl _
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch

private theorem neView_dram2_step
    {info : HwxInfo} {t batchN c h w outC outW rw rch : Nat} {mResV : UInt32} {resIsL2 : Bool}
    {dst : NeViewDstPort} {resDmaTgt? : Option (UInt8 × BarTarget × Nat)}
    {d1 : Array VerifiedDramAccess} {fp : VerifiedTaskFootprint}
    {resOf : BarTarget → BarResource} {capOf : BarTarget → Nat}
    {mCz : Except String BarTarget} {eCz : String}
    {mResDep : Except String DecodedWrite}
    {cSlot : DecodedWrite → Bool} {eSlot : String}
    {mCode : DecodedWrite → Except String UInt32} {cCode : BarTarget → UInt32 → Bool} {eCode : String}
    {mTask : DecodedWrite → Except String UInt32} {cTask : UInt32 → Bool} {eTask : String}
    {mDir : DecodedWrite → Except String UInt32} {cDir : UInt32 → Bool} {eDir : String}
    {mResFmt : Except String DecodedWrite} {eFmt : DecodedWrite → String}
    {eOff : BarTarget → Nat → String}
    {mOutR mOutP mOutD mOutN : Except String Nat}
    {eKCap eACap : BarTarget → Nat → Nat → Nat → Nat → Nat → String}
    {mkCov : Nat → Nat → Nat → Nat → Nat → WriteCoverage}
    {k : Unit → Array VerifiedDramAccess → Except String VerifiedTaskFootprint}
    (hResIsL2 : resIsL2 = (mResV == portModeL2))
    (hResL2 : mResV = portModeL2 → dst.target = .l2)
    (hResIsL2F : mResV ≠ portModeL2 → dst.isL2 = false)
    (hResTgtL2 : resIsL2 = true → resDmaTgt? = none)
    (hResTgtDma : resIsL2 = false → ∃ slot tgt off, resDmaTgt? = some (slot, tgt, off) ∧
      resolveBarTarget info slot = .ok tgt ∧
      dst.base = off ∧
      match tgt with
      | .surface s => dst.target = .outputSurf s.sect.addr s.span.toNat
      | .scratch sc => dst.target = .scratch sc.size.toNat
      | _ => False)
    (hOutWEq : rw = outW) (hOutCEq : rch = outC)
    (hVer :
      (if let some (_, tgt, off) := resDmaTgt? then do
         match ← mCz with
         | .configZero => pure ()
         | _ => throw eCz
         let wResDep ← mResDep
         if cSlot wResDep then throw eSlot
         if cCode tgt (← mCode wResDep) then throw eCode
         if cTask (← mTask wResDep) then throw eTask
         if cDir (← mDir wResDep) then throw eDir
         let wResFmt ← mResFmt
         if wResFmt.value != resFmtWordP1 then throw (eFmt wResFmt)
         if off % 64 != 0 then throw (eOff tgt off)
         let outR ← mOutR
         let outP ← mOutP
         let outD ← mOutD
         let outN ← mOutN
         let rawK := 2 * w + (h - 1) * outR + (c - 1) * outP + (1 - 1) * outD + (batchN - 1) * outN
         let alK := alignUp (off + rawK) 64
         if alK > capOf tgt then throw (eKCap tgt off outR outP outD outN)
         let rawA := 2 * rw + (h - 1) * outR + (rch - 1) * outP + (1 - 1) * outD + (batchN - 1) * outN
         let alA := alignUp (off + rawA) 64
         if alA > capOf tgt then throw (eACap tgt off outR outP outD outN)
         k () (d1.push { resource := resOf tgt, lo := off, hi := alA, isWrite := true, port := .resDma, coverage := mkCov off outN outD outP outR })
       else k () d1) = .ok fp)
    (hOutREq : mResV ≠ portModeL2 → ∀ v, mOutR = .ok v → v = dst.hStride)
    (hOutPEq : mResV ≠ portModeL2 → ∀ v, mOutP = .ok v → v = dst.cStride)
    (hOutNEq : mResV ≠ portModeL2 → ∀ v, mOutN = .ok v → v = dst.nStride)
    (hResSurf : ∀ s, resOf (.surface s) = mySurfRes info s := by intro _; rfl)
    (hResSc : ∀ sc, resOf (.scratch sc) = .scratch := by intro _; rfl) :
    ∃ (d2 : Array VerifiedDramAccess),
      (∀ x ∈ d1.toList, x ∈ d2.toList) ∧
      (dst.target ≠ .l2 →
        ∃ a ∈ d2.toList, (.r t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) dst.target a.resource ∧
          a.isWrite = true ∧ a.lo ≤ dst.base ∧ dst.base + dst.extent batchN outC h outW ≤ a.hi) ∧
      k () d2 = .ok fp := by
  cases hRL2 : resIsL2 with
  | true =>
    have hNone := hResTgtL2 hRL2
    have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hRL2)
    cases resDmaTgt? with
    | none => exact ⟨d1, fun _ hx => hx, fun hne => absurd (hResL2 hModeL2) hne, hVer⟩
    | some _ => cases hNone
  | false =>
    obtain ⟨slot, tgt, off, hSome, hResT, hBR, hTgtMatch⟩ := hResTgtDma hRL2
    have hModeNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hRL2)
    have hIsL2F := hResIsL2F hModeNe
    cases resDmaTgt? with
    | none => cases hSome
    | some v =>
      cases hSome; dsimp -zeta only at hVer
      obtain ⟨czTgt, _, hVer⟩ := ex_bind_mf hVer
      extract_lets -underBinder +onlyGivenNames jpCz at hVer
      have hVerCz : jpCz () = Except.ok fp := by
        cases czTgt <;> first | exact hVer | simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer
      dsimp -zeta only [jpCz] at hVerCz; clear hVer; try clear jpCz
      obtain ⟨_, _, hVer⟩ := ex_bind_mf hVerCz
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer
      have ⟨_, hVer⟩ := ex_throw_ite hVer
      have ⟨hOffMod, hVer⟩ := ex_throw_ite hVer
      have hOff64 : off % 64 = 0 := bne_eq_false_iff_eq.mp hOffMod
      obtain ⟨outR, hOutR, hVer⟩ := ex_bind_mf hVer
      obtain ⟨outP, hOutP, hVer⟩ := ex_bind_mf hVer
      obtain ⟨outD, _, hVer⟩ := ex_bind_mf hVer
      obtain ⟨outN, hOutN, hVer⟩ := ex_bind_mf hVer
      have ⟨_, hVer⟩ := ex_throw_ite_prop hVer
      have ⟨_, hVer⟩ := ex_throw_ite_prop hVer
      have hEqR := hOutREq hModeNe outR hOutR
      have hEqP := hOutPEq hModeNe outP hOutP
      have hEqN := hOutNEq hModeNe outN hOutN
      have hEndEq : alignUp (off + (2 * rw + (h - 1) * outR + (rch - 1) * outP + (1 - 1) * outD + (batchN - 1) * outN)) 64 =
          off + dst.extent batchN outC h outW := by
        rw [hOutWEq, hOutCEq, hEqR, hEqP, hEqN]
        rw [alignUp64_add_left hOff64, NeViewDstPort.extent, hIsL2F]; simp
      cases tgt with
      | surface s =>
        refine ⟨_, fun _ hx => mem_toList_push_left hx, ?_, hVer⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, ?_, rfl, ?_, ?_⟩
        · dsimp only; rw [hTgtMatch, hResSurf s]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩
        · dsimp only; rw [hBR]; exact Nat.le_refl _
        · dsimp only; rw [hBR, hEndEq]; exact Nat.le_refl _
      | scratch sc =>
        refine ⟨_, fun _ hx => mem_toList_push_left hx, ?_, hVer⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, by dsimp only; rw [hTgtMatch, hResSc sc]; rfl, rfl, ?_, ?_⟩
        · dsimp only; rw [hBR]; exact Nat.le_refl _
        · dsimp only; rw [hBR, hEndEq]; exact Nat.le_refl _
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch

theorem verifyNeViewTaskMulti_footprint
    {n t : Nat} {hpNe hpPe : Bool} {info : HwxInfo} {task : DecodedTask}
    {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    (hVer : verifyNeViewTaskMulti n hpNe hpPe info task = .ok fp)
    (hDec : decodeNeViewOp info task.writes = .ok op) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  obtain ⟨batchN, c, h, w, th, ctrl, src, dst, srcStage?, dstStage?,
    hDims, hTh, hCtrl, hSrc, hDst, hSS, hDS, rfl⟩ := decodeNeViewOp_extract hDec
  unfold verifyNeViewTaskMulti at hVer
  obtain ⟨⟨taskId, _, h7⟩, ⟨⟩, ⟨⟩, ⟨⟩, _, _, _, _, hVer⟩ := ex_bind_4 hVer
  obtain ⟨wWin, wHin, wCin, wWout, wHout, hWinW, hHinW, hCinW, _, _, hVer⟩ := ex_bind_5 hVer
  obtain ⟨wCout, wDw, wTH, wNeCommon, wNeTile, wTargetCfg, _, _, hThW, hNCW, hNTW, _, hVer⟩ := ex_bind_6 hVer
  have hfWin := myRequireDecodedWrite_ok hWinW
  have hfHin := myRequireDecodedWrite_ok hHinW
  have hfCin := myRequireDecodedWrite_ok hCinW
  have hfTh := myRequireDecodedWrite_ok hThW
  have hfNC := myRequireDecodedWrite_ok hNCW
  have hfNT := myRequireDecodedWrite_ok hNTW
  clear hWinW hHinW hCinW hThW hNCW hNTW
  obtain ⟨wU, hU, woutU, houtU, hWU, hHU, _, _, hVer⟩ := ex_bind_4 hVer
  obtain ⟨wW', winU', wH', hinU', wC', hfW', hWin', rfl, hfH', hHin', rfl, hfC', rfl,
    hDin1, hDout1, hBnNone, hBnSome⟩ := decodeNeViewDims_extract hDims
  rw [hfWin] at hfW'; cases hfW'
  rw [hfHin] at hfH'; cases hfH'
  rw [hfCin] at hfC'; cases hfC'
  rw [hWU] at hWin'; cases hWin'
  rw [hHU] at hHin'; cases hHin'
  clear hDims hfWin hfHin hfCin hWU hHU
  -- `dIn` = 1, `dOut` = 1, `batchN` matches `decodeNeViewDims`
  extract_lets -underBinder +onlyGivenNames houtV coutV jpDin at hVer
  have hVer1 : jpDin 1 = Except.ok fp := by
    change (match task.writes.find? (fun x => x.byteAddr == regDin) with
      | some wd => _ | none => pure 1 >>= jpDin) = Except.ok fp at hVer
    cases hfd : task.writes.find? (fun x => x.byteAddr == regDin) with
    | none =>
      rw [hfd] at hVer
      obtain ⟨_, hP, hVer⟩ := ex_bind_mf hVer; cases hP; exact hVer
    | some wd =>
      rw [hfd] at hVer; dsimp -zeta only at hVer
      obtain ⟨u, hu, hVer⟩ := ex_bind_mf hVer
      obtain ⟨u', hu', hu1⟩ := hDin1 wd hfd
      rw [hu] at hu'; cases hu'
      obtain ⟨_, hP, hVer⟩ := ex_bind_mf hVer; cases hP
      rw [hu1] at hVer; exact hVer
  dsimp -zeta only [jpDin] at hVer1; clear hVer hDin1; try clear jpDin
  extract_lets -underBinder +onlyGivenNames jpDout at hVer1
  have hVer2 : jpDout 1 = Except.ok fp := by
    change (match task.writes.find? (fun x => x.byteAddr == regDout) with
      | some wd => _ | none => pure 1 >>= jpDout) = Except.ok fp at hVer1
    cases hfd : task.writes.find? (fun x => x.byteAddr == regDout) with
    | none =>
      rw [hfd] at hVer1
      obtain ⟨_, hP, hVer1⟩ := ex_bind_mf hVer1; cases hP; exact hVer1
    | some wd =>
      rw [hfd] at hVer1; dsimp -zeta only at hVer1
      obtain ⟨u, hu, hVer1⟩ := ex_bind_mf hVer1
      obtain ⟨u', hu', hu1⟩ := hDout1 wd hfd
      rw [hu] at hu'; cases hu'
      obtain ⟨_, hP, hVer1⟩ := ex_bind_mf hVer1; cases hP
      rw [hu1] at hVer1; exact hVer1
  dsimp -zeta only [jpDout] at hVer2; clear hVer1; try clear hDout1 jpDout
  extract_lets -underBinder +onlyGivenNames jpBN at hVer2
  have hVer3 : jpBN batchN = Except.ok fp := by
    change (match task.writes.find? (fun x => x.byteAddr == regBatchN) with
      | some wn => _ | none => pure 1 >>= jpBN) = Except.ok fp at hVer2
    cases hbn : task.writes.find? (fun x => x.byteAddr == regBatchN) with
    | none =>
      rw [hbn] at hVer2
      obtain ⟨_, hP, hVer2⟩ := ex_bind_mf hVer2; cases hP
      rw [hBnNone hbn]; exact hVer2
    | some wn =>
      rw [hbn] at hVer2; dsimp -zeta only at hVer2
      obtain ⟨u, hu, hVer2⟩ := ex_bind_mf hVer2
      obtain ⟨bnU, hbnU, hbnEq⟩ := hBnSome wn hbn
      rw [hu] at hbnU; cases hbnU
      obtain ⟨_, hP, hVer2⟩ := ex_bind_mf hVer2; cases hP
      rw [hbnEq]; exact hVer2
  dsimp -zeta only [jpBN] at hVer3; clear hVer2; try clear hBnNone hBnSome jpBN
  obtain ⟨thU, hThU, hVer3⟩ := ex_bind_mf hVer3
  obtain ⟨wT', thU', hfT', hThU', rfl⟩ := decodeTh_extract hTh
  rw [hfTh] at hfT'; cases hfT'
  rw [hThU] at hThU'; cases hThU'
  clear hTh hfTh hThU
  have ⟨_, _, _, _, hVer3⟩ := ex_throw_ite_4 hVer3
  obtain ⟨_, _, _, _, fU, tOutU, _, _, _, _, hFU, hTOutU, hVer3⟩ := ex_bind_6 hVer3
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- transposeWideGroup
  have ⟨_, _, hVer3⟩ := ex_throw_ite_2 hVer3
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- gotCode
  have ⟨_, _, hVer3⟩ := ex_throw_ite_2 hVer3
  obtain ⟨ocgU, fatU, _, hOcgU, hFatU, _, hVer3⟩ := ex_bind_3 hVer3
  obtain ⟨wNC', wNT', fU', tOutU', ocgU', fatU', hfNC', hF', hCtrlF, hTOut', hCtrlTcw,
    hfNT', hOcg', hCtrlOcg, hFat', hCtrlFat⟩ := decodeNeViewCtrl_extract hCtrl
  rw [hfNC] at hfNC'; cases hfNC'
  rw [hfNT] at hfNT'; cases hfNT'
  rw [hFU] at hF'; cases hF'
  rw [hTOutU] at hTOut'; cases hTOut'
  rw [hOcgU] at hOcg'; cases hOcg'
  rw [hFatU] at hFat'; cases hFat'
  clear hCtrl hfNC hfNT hFU hTOutU hOcgU hFatU
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3 -- ocg != expOcg
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3 -- fat/wu
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3 -- stripW
  dsimp -zeta only at hVer3
  extract_lets -underBinder +onlyGivenNames jpTCW at hVer3
  have hVer3t : jpTCW () = Except.ok fp := by
    split at hVer3
    · split at hVer3
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer3
      · dsimp only at hVer3
        split at hVer3
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer3
        · split at hVer3
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer3
          · exact hVer3
    · exact hVer3
  dsimp -zeta only [jpTCW] at hVer3t; clear hVer3; try clear jpTCW
  obtain ⟨_, _, hVer3t⟩ := ex_bind_mf hVer3t -- wNeOp
  have ⟨_, hVer3t⟩ := ex_throw_ite hVer3t
  obtain ⟨_, _, hVer3t⟩ := ex_bind_mf hVer3t -- wNeScale
  have ⟨_, hVer3t⟩ := ex_throw_ite hVer3t
  obtain ⟨wSrc1Cfg, hS1CfgW, hVer3t⟩ := ex_bind_mf hVer3t
  have hfS1Cfg := myRequireDecodedWrite_ok hS1CfgW; clear hS1CfgW
  obtain ⟨src1Cfg, hS1Cfg, hVer3t⟩ := ex_bind_mf hVer3t
  obtain ⟨m1V, _, _, _, _, hm1V, hS1CfgEq⟩ := myDecodeSrcPortCfgGen_eq hS1Cfg
  clear hS1Cfg
  extract_lets -underBinder +onlyGivenNames jpS2Cfg at hVer3t
  have hVer3s : jpS2Cfg () = Except.ok fp := by
    cases hFirst : (task.taskIndex == 0) with
    | true =>
      simp -zeta only [hFirst, ↓reduceIte] at hVer3t
      obtain ⟨_, _, hVer3t⟩ := ex_bind_mf hVer3t
      exact (ex_throw_ite hVer3t).2
    | false =>
      simp -zeta only [hFirst, Bool.false_eq_true, ↓reduceIte] at hVer3t
      obtain ⟨⟨⟩, _, hVer3t⟩ := ex_bind_mf hVer3t
      exact hVer3t
  dsimp -zeta only [jpS2Cfg] at hVer3s; clear hVer3t; try clear jpS2Cfg
  obtain ⟨wResCfg, hResCfgW, hVer3s⟩ := ex_bind_mf hVer3s
  have hfResCfg := myRequireDecodedWrite_ok hResCfgW; clear hResCfgW
  obtain ⟨⟨resIsL2, direct⟩, hResCfg, hVer3s⟩ := ex_bind_mf hVer3s
  obtain ⟨mResV, dirU, hmResV, hDirU, hResIsL2, hDirectEq⟩ := myDecodeResPortCfg_ok hResCfg
  clear hResCfg
  -- Match src/dst ports
  obtain ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩ := decodeNeViewSrcPort_extract hSrc
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  obtain ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩ := decodeNeViewDstPort_extract hDst
  rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
  clear hSrc hDst hfS1Cfg hm1V hmResV
  -- Step 5: resolve `src1DmaTarget?`, `resDmaTarget?`
  extract_lets -underBinder +onlyGivenNames dramAccs0 sync0 jpS1Tgt at hVer3s
  obtain ⟨hS1IsL2, hVer3s⟩ := ex_ite_infer_cond hVer3s (b := (m1V == portModeL2)) (by subst hS1CfgEq; rfl)
  obtain ⟨src1DmaTgt?, hS1TgtL2, hS1TgtDma, hVer4⟩ :=
    neView_s1Tgt_step (k := jpS1Tgt)
      (fun hne => by
        obtain ⟨_, _, _, wLo, wHi, slot, tgt, hfLo, hfHi, hSLo, hSHi, hResT, hB1, _, _, _, hTm⟩ := hS1DmaEx hne
        exact ⟨wLo, wHi, slot, tgt, hfLo, hfHi, hSLo, hSHi, hResT, hB1, hTm⟩)
      hVer3s (by intro _ _ _ _ h; exact myResolveBasePair_ok h)
  dsimp -zeta only [jpS1Tgt] at hVer4; clear hVer3s; try clear jpS1Tgt
  extract_lets -underBinder +onlyGivenNames jpResTgt at hVer4
  obtain ⟨resDmaTgt?, hResTgtL2, hResTgtDma, hVer5⟩ :=
    neView_resTgt_step (k := jpResTgt) hResIsL2
      (fun hne => by
        obtain ⟨_, _, _, wLo, wHi, slot, tgt, hfLo, hfHi, hSLo, hSHi, hResT, hBR, _, _, _, hTm⟩ := hResDmaEx hne
        exact ⟨wLo, wHi, slot, tgt, hfLo, hfHi, hSLo, hSHi, hResT, hBR, hTm⟩)
      hVer4 (by intro _ _ _ _ h; exact myResolveBasePair_ok h)
  dsimp -zeta only [jpResTgt] at hVer5; clear hVer4; try clear jpResTgt
  -- Step 6: L2 accesses (`src1`, `res`)
  extract_lets -underBinder +onlyGivenNames l2Accs0 at hVer5
  obtain ⟨wSrc1Base, hS1BW, hVer5⟩ := ex_bind_mf hVer5
  obtain ⟨wSrc1Chs, hS1CW, hVer5⟩ := ex_bind_mf hVer5
  obtain ⟨wSrc1Row, hS1RW, hVer5⟩ := ex_bind_mf hVer5
  have hfS1B := myRequireDecodedWrite_ok hS1BW
  have hfS1R := myRequireDecodedWrite_ok hS1RW
  clear hS1BW hS1CW hS1RW
  extract_lets -underBinder +onlyGivenNames s1L2B jpL2_1 at hVer5
  have hVer5 := (ex_ite_infer_cond hVer5 hS1IsL2).2
  obtain ⟨l2_1, hL2_1_res, hL2_1_stg, hVer6⟩ :=
    neView_l2_src1_step (t := t) (batchN := batchN) (c := wCin.value.toNat) (h := hU.toNat) (w := wU.toNat)
      (th := thU.toNat) (k := jpL2_1) hfS1B hfS1R hS1L2Ex (fun hne => (hS1DmaEx hne).2.1) hSS hVer5
  dsimp -zeta only [jpL2_1] at hVer6; clear hVer5; try clear s1L2B l2Accs0 hfS1B hfS1R hSS jpL2_1
  obtain ⟨wResBase, hResBW, hVer6⟩ := ex_bind_mf hVer6
  have hfResB := myRequireDecodedWrite_ok hResBW; clear hResBW
  extract_lets -underBinder +onlyGivenNames resL2B jpL2_2 at hVer6
  let outC := (if ctrl.transposeCW = true then (wU.toNat, wCin.value.toNat) else (wCin.value.toNat, wU.toNat)).1
  let outW := (if ctrl.transposeCW = true then (wU.toNat, wCin.value.toNat) else (wCin.value.toNat, wU.toNat)).2
  obtain ⟨l2_2, hL2_12, hL2_2_res, hL2_2_stg, hVer7⟩ :=
    neView_l2_res_step (t := t) (batchN := batchN) (c := wCin.value.toNat) (h := hU.toNat) (w := wU.toNat)
      (th := thU.toNat) (outC := outC) (outW := outW) (k := jpL2_2)
      hResIsL2 hDirectEq hfResCfg hDirU hfResB hCtrlF hCtrlOcg hCtrlFat
      hResL2Ex (fun hne => (hResDmaEx hne).2.1) hDS hVer6
      (by intro _ h; exact myRequireDecodedWrite_ok h)
      (by intro _ h; exact myRequireDecodedWrite_ok h)
  dsimp -zeta only [jpL2_2] at hVer7; clear hVer6; try clear resL2B hfResCfg hDirU hfResB hCtrlF hCtrlOcg hCtrlFat hDS jpL2_2
  obtain ⟨⟨⟩, _, hVer7⟩ := ex_bind_mf hVer7 -- vCheckTaskL2Accesses
  -- Step 7: DMA accesses (`src1Dma`, `resDma`) with exact `ane_hx_dma_tile` bounds
  extract_lets -underBinder +onlyGivenNames chkStride jpD1 at hVer7
  have hChkEq : ∀ (dim addr : Nat) (nm dirLbl : String) (sv sv' : Nat),
      chkStride dim addr nm dirLbl = .ok sv →
      decodeNeViewDmaStride task.writes dim addr nm dirLbl = .ok sv' →
      sv = sv' := by
    intro dim addr nm dirLbl sv sv' hchk hdec
    obtain ⟨_, hSome, hNone⟩ := decodeNeViewDmaStride_extract hdec
    change (match task.writes.find? (fun x => x.byteAddr == addr) with
      | some wr =>
        if wr.value.toNat % 64 != 0 then throw _
        else if dim > 1 && wr.value.toNat == 0 then throw _
        else pure wr.value.toNat
      | none =>
        if dim > 1 then throw _ else pure 0) = Except.ok sv at hchk
    cases hfind : task.writes.find? (fun x => x.byteAddr == addr) with
    | some wr =>
      rw [hfind] at hchk; dsimp only at hchk
      split at hchk
      · simp [throw, throwThe, MonadExceptOf.throw] at hchk
      · split at hchk
        · simp [throw, throwThe, MonadExceptOf.throw] at hchk
        · simp only [pure, Except.pure, Except.ok.injEq] at hchk
          rw [← hchk, hSome wr hfind]
    | none =>
      rw [hfind] at hchk; dsimp only at hchk
      split at hchk
      · simp [throw, throwThe, MonadExceptOf.throw] at hchk
      · simp only [pure, Except.pure, Except.ok.injEq] at hchk
        rw [← hchk, hNone hfind]
  obtain ⟨d1, _, hD1Cov, hVer8⟩ :=
    neView_dram1_step (t := t) (batchN := batchN) (c := wCin.value.toNat) (h := hU.toNat) (w := wU.toNat)
      (k := jpD1) (fun h => (hS1L2Ex h).1) (fun h => (hS1DmaEx h).2.2.1) hS1TgtL2 hS1TgtDma hVer7
      (by intro hm _ hInR; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hDecR, _, _, _⟩ := hS1DmaEx hm; exact hChkEq _ _ _ _ _ _ hInR hDecR)
      (by intro hm _ hInP; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hDecP, _, _⟩ := hS1DmaEx hm; exact hChkEq _ _ _ _ _ _ hInP hDecP)
      (by intro hm _ hInN; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hDecN, _⟩ := hS1DmaEx hm; exact hChkEq _ _ _ _ _ _ hInN hDecN)
  dsimp -zeta only [jpD1] at hVer8; clear hVer7; try clear dramAccs0 sync0 src1DmaTgt? hS1TgtL2 hS1TgtDma hS1L2Ex hS1DmaEx jpD1
  extract_lets -underBinder +onlyGivenNames jpD2 at hVer8
  have hOutCEq : (if (tOutU.toNat == 1) = true then (wCin.value.toNat, wU.toNat) else (wU.toNat, wCin.value.toNat)).2 = outC := by
    dsimp only [outC]; rw [hCtrlTcw]; cases (tOutU.toNat == 1) <;> rfl
  have hOutWEq : (if (tOutU.toNat == 1) = true then (wCin.value.toNat, wU.toNat) else (wU.toNat, wCin.value.toNat)).1 = outW := by
    dsimp only [outW]; rw [hCtrlTcw]; cases (tOutU.toNat == 1) <;> rfl
  obtain ⟨d2, hD12, hD2Cov, hVer9⟩ :=
    neView_dram2_step (t := t) (batchN := batchN) (c := wCin.value.toNat) (h := hU.toNat) (w := wU.toNat)
      (outC := outC) (outW := outW) (k := jpD2)
      hResIsL2 (fun h => (hResL2Ex h).1) (fun h => (hResDmaEx h).2.2.1) hResTgtL2 hResTgtDma
      hOutWEq hOutCEq hVer8
      (by intro hm _ hOutR; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hDecR, _, _, _⟩ := hResDmaEx hm; exact hChkEq _ _ _ _ _ _ hOutR hDecR)
      (by intro hm _ hOutP; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hDecP, _, _⟩ := hResDmaEx hm; rw [hCtrlTcw] at hDecP; exact hChkEq _ _ _ _ _ _ hOutP hDecP)
      (by intro hm _ hOutN; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hDecN, _⟩ := hResDmaEx hm; exact hChkEq _ _ _ _ _ _ hOutN hDecN)
  dsimp -zeta only [jpD2] at hVer9; clear hVer8; try clear chkStride hChkEq resDmaTgt? hResTgtL2 hResTgtDma hResL2Ex hResDmaEx jpD2
  obtain ⟨⟨⟩, _, hVer9⟩ := ex_bind_mf hVer9 -- vVerifyKernelStageMulti
  obtain ⟨⟨⟩, _, hVer9⟩ := ex_bind_mf hVer9 -- vVerifyOutputStageMulti
  have hFpEq : fp.l2Accesses = l2_2 ∧ fp.dramAccesses = d2 := by
    extract_lets -underBinder +onlyGivenNames allow0 jpAl1 at hVer9
    have hAl1 : ∃ a, jpAl1 () a = Except.ok fp := by split at hVer9 <;> exact ⟨_, hVer9⟩
    obtain ⟨_, hVer9⟩ := hAl1; dsimp -zeta only [jpAl1] at hVer9
    extract_lets -underBinder +onlyGivenNames jpAl2 at hVer9
    have hAl2 : ∃ a, jpAl2 () a = Except.ok fp := by split at hVer9 <;> exact ⟨_, hVer9⟩
    obtain ⟨_, hVer9⟩ := hAl2; dsimp -zeta only [jpAl2] at hVer9
    extract_lets -underBinder +onlyGivenNames jpAl3 at hVer9
    have hAl3 : ∃ a, jpAl3 () a = Except.ok fp := by
      split at hVer9
      · exact ⟨_, hVer9⟩
      · split at hVer9 <;> exact ⟨_, hVer9⟩
    obtain ⟨_, hVer9⟩ := hAl3; dsimp -zeta only [jpAl3] at hVer9
    extract_lets -underBinder +onlyGivenNames jpAl4 at hVer9
    have hAl4 : ∃ a, jpAl4 () a = Except.ok fp := by split at hVer9 <;> exact ⟨_, hVer9⟩
    obtain ⟨_, hVer9⟩ := hAl4; dsimp -zeta only [jpAl4] at hVer9
    obtain ⟨⟨⟩, _, hPureFp⟩ := ex_bind_mf hVer9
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
