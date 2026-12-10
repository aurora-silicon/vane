module

public import Vane.Verify
import Vane.Proofs.ProofHelpers
import Vane.Proofs.Verify
import all Vane.Binary
import all Vane.Hwx
import all Vane.Reach
import all Vane.Register
import all Vane.TaskStream
import all Vane.Verify

public section

/-!
# Silicon Hang / Race / Corruption Zoo (`Vane.Proofs.HangZoo`)

Kernel-checked theorems over concrete synthetic `DecodedTask` / `HwxInfo` /
`VerifiedTaskFootprint` witnesses proving that `Vane.Verify` accepts valid
positive controls and rejects every real ANE silicon hang, race, and corruption
class on single-fault mutation (zero `sorry`, standard axioms only):

1. `hangWu_rejected` — `0x0040 = 0x40` (bit 6 set / `WU = 4`).
2. `hangOcg_rejected` — `F=0, fat=1, ocg=5` (`0x0040 = 0x3d`) and H17 3×3 `ocg=4`.
3. `hang4114_rejected` — `0x4114 = 0x200 < 0x400` PE DMA-staged `src1ChanStride` undercut.
4. `hangKslot_rejected` — disabled chunk slot `0x5524 = 0x20` with `0x55a4` written,
   plus `taskId > 0` omitted chunk slot carry-over.
5. `wrongDL_rejected` — `[DL]` PE direct DRAM multi-strip write (`k=4`, `W=32 > 16`).
6. `wrongDR_rejected` — `[DR]` NE direct multi-round `F=4, OCG=3, Cout=213, P=3` guard
   plus `verifyConvTaskMulti` rejection.
7. `stagingPos_rejected` — within-task `src1Stage` overlapping `resStage` / `resL2`.
8. `war5104_rejected` — unmodelled `0x5104` register and unordered DRAM WAR without bit 5/22.
9. `raceXE_neAfterPe_rejected` & `raceXE_peAfterNe_rejected` — cross-engine L2 overwrites
   without bit 5/22, plus weak wait bits 4/20 and `0x4148` wait-bit rejection.
10. `raceT13_rejected`, `t13fix_accepted`, and `raceT13_h16_src2KindOnly_rejected` —
    PE→PE `src2Stage` over `resStage` without `0x4108` bit 22 / `0x4d04` kind, positive
    control with `0x4108` bit 22, and H16 `src2Kind`-only rejection vs H17 acceptance.
-/

namespace Vane.Proofs.HangZoo

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Reach
open Vane.Verify

-- ============================================================================
-- Shared Synthetic Witness Builders
-- ============================================================================

/-- Return `true` iff an `Except` result is `.error _`. -/
def isError {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

/-- Return `true` iff an `Except` result is `.ok _`. -/
def isOk {α : Type} : Except String α → Bool
  | .ok _ => true
  | .error _ => false

/-- Minimal 160-byte literal program descriptor binding BAR slots:
    slot 3 = scratch (`0x4000`), slot 4 = configZero (`0`),
    slot 6 = input surface (`0x10000`), slot 7 = output surface (`0x20000`),
    slot 8 = kernel section (`0x30000`). -/
def hzProgDescBytes : ByteArray := ByteArray.mk #[
  0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,
  0x00,0x40,0x00,0x00,0,0,0,0, 0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,
  0x00,0x00,0x01,0x00,0,0,0,0, 0,0,0,0,0,0,0,0,
  0x00,0x00,0x02,0x00,0,0,0,0, 0,0,0,0,0,0,0,0,
  0x00,0x00,0x03,0x00,0,0,0,0, 0,0,0,0,0,0,0,0
]

def hzSect (name seg : String) (addr size : UInt64) : SectionInfo := {
  ordinal := 0
  sectName := name
  segName := seg
  addr := addr
  size := size
  offset := 0
  align := 0
  reloff := 0
  nreloc := 0
  flags := 0
}

def hzSurf (name : String) (dir : SurfaceDirection) (addr : UInt64)
    (c h w : UInt32) : ValidatedSurface :=
  let rs : UInt64 := (alignUp (2 * w.toNat) 64).toUInt64
  let ps : UInt64 := h.toUInt64 * rs
  let bs : UInt64 := c.toUInt64 * ps
  {
    shortName := name
    symbolName := name
    direction := dir
    n := 1
    channels := c
    height := h
    width := w
    rowStride := rs
    planeStride := ps
    batchStride := bs
    span := 0x100000
    sect := hzSect name "__DATA" addr 0x100000
    vmSize := 0x100000
  }

def hzInfo (target : Target) (inC inH inW outC outH outW : UInt32)
    (relocs : Array UInt32 := #[]) : HwxInfo := {
  target := target
  textSection := hzSect "__text" "__TEXT" 0x1000 0x1000
  constSection := hzSect "__const" "__DATA" 0x2000 0x1000
  kernelSection := some (hzSect "__KERN_0" "__KERN" 0x30000 0x80000)
  scratchSection := some (hzSect "__bss" "__DATA" 0x4000 0x80000)
  scratchVmSize := some 0x80000
  scratchUsable := some 0x80000
  surfaces := #[
    hzSurf "in0" .input 0x10000 inC inH inW,
    hzSurf "out0" .output 0x20000 outC outH outW
  ]
  programDescOffset := 0
  programDescSize := 0xa0
  programDescBytes := hzProgDescBytes
  barTableOffset := 0x70
  taskStream := {
    prologue := 1
    taskCount := 1
    recordCount := 1
    recordLimit := 64
    barSlots := #[3, 4, 6, 7, 8]
    payloadSites := #[]
  }
  records := 1
  workHint := 0
  relocCount := relocs.size
  relocPatchOffsets := relocs
  ident := none
  noteVersion := none
}

def mkW (addr : Nat) (val : UInt32) (bar : Option UInt8 := none)
    (off : Nat := 0) : DecodedWrite :=
  { byteAddr := addr, value := val, barSlot := bar, payloadOffset := off }

/-- Replace the value of an existing decoded register write at `addr`. -/
def patchW (t : DecodedTask) (addr : Nat) (val : UInt32) : DecodedTask :=
  { t with writes := (t.writes.toList.map fun w => if w.byteAddr == addr then { w with value := val } else w).toArray }

/-- Append a decoded register write to a task. -/
def addW (t : DecodedTask) (w : DecodedWrite) : DecodedTask :=
  { t with writes := (t.writes.toList ++ [w]).toArray }

/-- Drop any decoded register write at `addr`. -/
def dropW (t : DecodedTask) (addr : Nat) : DecodedTask :=
  { t with writes := (t.writes.toList.filter fun w => w.byteAddr != addr).toArray }

def hzTaskHeader (target : Target) (taskId : Nat) (isFirst isLast : Bool)
    (ene : UInt32) (liveL2Mask : UInt32 := 0) : Array UInt32 :=
  let h0 : UInt32 := (taskId.toUInt32 &&& (0xffff : UInt32)) ||| ((64 : UInt32) <<< 16)
  let h2 : UInt32 :=
    (if isFirst then taskHeader2FirstFlags else 0) |||
    (if isLast then (1 : UInt32) <<< 26 else 0)
  let h4 : UInt32 := taskHeaderWord4Multi target isFirst isLast
  let h8 : UInt32 := (1 : UInt32) ||| (if isLast then (1 : UInt32) <<< 3 else 0) ||| (ene <<< 16)
  #[h0, 0, h2, 0, h4, 0, 0, liveL2Mask, h8]

def hzOutStageWrites (taskId : Nat) : Array DecodedWrite :=
  let out2 : UInt32 := out2FormValue ||| (taskId.toUInt32 <<< 16)
  #[
    mkW regOut0 out0Value,
    mkW regOut1 out1Value,
    mkW regOut2 out2,
    mkW regOut3 out3Value,
    mkW regOut4 out4Value,
    mkW regOut5 out5Value
  ]

def hzResDepWord (target : Target) (taskId : Nat) (direct : Bool) : UInt32 :=
  resDepCode target ||| (taskId.toUInt32 <<< 16) ||| (if direct then (1 : UInt32) <<< 24 else 0)

def hzSrcDepWord (taskId : Nat) (depKind depDist : Nat) : UInt32 :=
  srcDepCodeDma ||| (taskId.toUInt32 <<< 16) ||| (depDist.toUInt32 <<< 24) ||| (depKind.toUInt32 <<< 28)

def hzKernelStageWord (taskId : Nat) (isLast : Bool) : UInt32 :=
  ((1 : UInt32) <<< 6) |||
  (if isLast then (1 : UInt32) <<< 7 else 0) |||
  ((1 : UInt32) <<< 9) |||
  ((taskId + 1).toUInt32 <<< 16)

def hzChunkSlotWord (taskId : Nat) (enabled : Bool) : UInt32 :=
  (if enabled then (1 : UInt32) else 0) ||| ((1 : UInt32) <<< 5) ||| (taskId.toUInt32 <<< 16)

/-- Structurally recursive kernel chunk write builder (for `s = 0..15`, active on `0..activeSlots-1`). -/
def mkConvChunkList (taskId activeSlots : Nat) (sz : UInt32) (writeDisabled : Bool) :
    Nat → Nat → List DecodedWrite
  | 0, _ => []
  | rem + 1, off =>
    let s := 15 - rem
    if s < activeSlots then
      mkW (regChunkSlot s) (hzChunkSlotWord taskId true) ::
      mkW (regChunkOffset s) off.toUInt32 ::
      mkW (regChunkSize s) sz ::
      mkConvChunkList taskId activeSlots sz writeDisabled rem (off + sz.toNat)
    else if writeDisabled then
      mkW (regChunkSlot s) (hzChunkSlotWord taskId false) ::
      mkConvChunkList taskId activeSlots sz writeDisabled rem off
    else
      mkConvChunkList taskId activeSlots sz writeDisabled rem off

/-- Build a clean, fast-reducing fp16 dense NE conv `DecodedTask` (stride 1, `w ≤ 128`). -/
def mkValidConvTask
    (target : Target) (taskId : Nat) (isFirst isLast : Bool)
    (cin cout h w kh kw : Nat) (f fat wu ocg : Nat)
    (resIsL2 : Bool := false) (resBase : UInt32 := 0x10000)
    (writeDisabledSlots : Bool := false) : DecodedTask :=
  let ene : UInt32 := (f + fat + wu + 1).toUInt32
  let convCfg : UInt32 :=
    kw.toUInt32 ||| (kh.toUInt32 <<< 6) ||| ((1 : UInt32) <<< 13) ||| ((1 : UInt32) <<< 15) |||
    ((1 : UInt32) <<< 28) ||| ((1 : UInt32) <<< 30)
  let neCommon : UInt32 := f.toUInt32 <<< 19
  let neTile : UInt32 := ocg.toUInt32 ||| (fat.toUInt32 <<< 3) ||| (wu.toUInt32 <<< 4)
  let outH := h - kh + 1
  let outW := w - kw + 1
  let srcChs : Nat := 2 * alignUp w 8
  let srcRow : Nat := cin * srcChs
  let src1Cfg : UInt32 := if isFirst then 0x00500172 else 0x00000142
  let resCfg : UInt32 :=
    if resIsL2 then (if isFirst then 0x00500170 else 0x00000140)
    else (if isFirst then 0x0050017a else 0x0000014a)
  let srcDmaRow : UInt32 := (alignUp (2 * w) 64).toUInt32
  let srcDmaPlane : UInt32 := (h * alignUp (2 * w) 64).toUInt32
  let resDmaRow : UInt32 := (alignUp (2 * outW) 64).toUInt32
  let resDmaPlane : UInt32 := (outH * alignUp (2 * outW) 64).toUInt32
  let activeSlots : Nat := if f == 0 then 1 else 16
  let perSlotOuts : Nat := cout / activeSlots
  let slotSz : UInt32 := (alignUp (2 * perSlotOuts * cin * kh * kw) 64).toUInt32
  let chunkWrites : Array DecodedWrite :=
    (mkConvChunkList taskId activeSlots slotSz (!isFirst || writeDisabledSlots) 16 0).toArray
  let resL2Writes : Array DecodedWrite :=
    if resIsL2 then
      let resChs := 2 * alignUp outW 8
      #[mkW regResChanStride resChs.toUInt32, mkW regResRowStride (cout * resChs).toUInt32]
    else
      #[
        mkW regResDep (hzResDepWord target taskId true) (some barSlotConfigZero),
        mkW regResBaseLo 0 (some 7),
        mkW regResBaseHi 0 (some 7),
        mkW regResDmaRowStride resDmaRow,
        mkW regResDmaPlaneStride resDmaPlane,
        mkW regResFmt resFmtWordP1
      ]
  let liveMask : UInt32 :=
    if resIsL2 && !isLast then (1 : UInt32) <<< (resBase.toNat / 0x10000).toUInt32
    else 0
  let baseWrites : Array DecodedWrite := #[
    mkW regWin w.toUInt32,
    mkW regHin h.toUInt32,
    mkW regCin cin.toUInt32,
    mkW regWout outW.toUInt32,
    mkW regHout outH.toUInt32,
    mkW regCout cout.toUInt32,
    mkW regConvCfg convCfg,
    mkW regTH outH.toUInt32,
    mkW regNeCommon neCommon,
    mkW regNeTile neTile,
    mkW regTargetCfg (targetCfgValue target),
    mkW regSrc1Cfg src1Cfg,
    mkW regSrc1Base 0,
    mkW regSrc1ChanStride srcChs.toUInt32,
    mkW regSrc1RowStride srcRow.toUInt32,
    mkW regSrc1RowBytesA srcRow.toUInt32,
    mkW regSrc1RowBytesB srcRow.toUInt32,
    mkW regResCfg resCfg,
    mkW regResBase resBase,
    mkW regNeCfg (neCfgValue target),
    mkW regNeOp 0x00103c00,
    mkW regNeScale neScaleOne,
    mkW regKernelStage (hzKernelStageWord taskId isLast),
    mkW regKernelBaseLo 0 (some 8) 0x100,
    mkW regKernelBaseHi 0 (some 8),
    mkW regSrc1Dep (hzSrcDepWord taskId 0 0) (some barSlotConfigZero),
    mkW regSrc1DmaCfg src1DmaCfgValue,
    mkW regSrc1BaseLo 0 (some 6),
    mkW regSrc1BaseHi 0 (some 6),
    mkW regSrc1DmaRowStride srcDmaRow,
    mkW regSrc1DmaPlaneStride srcDmaPlane,
    mkW regSrc1Fmt srcFmtWordP1
  ] ++ resL2Writes ++
    (if isFirst then #[mkW regSrc2Cfg src2CfgValue] else #[]) ++
    chunkWrites ++
    (if isLast then hzOutStageWrites taskId else #[])
  {
    taskIndex := taskId
    startOffset := 0
    header := hzTaskHeader target taskId isFirst isLast ene liveMask
    writes := baseWrites
  }

/-- Build a verified, legal 1-source PE unary (`abs`) `DecodedTask`. -/
def mkValidPeTask (target : Target) (c h w k : Nat) (direct : Bool) : DecodedTask :=
  let stripW : Nat := (1 : Nat) <<< k
  let effStripW := max stripW 32
  let srcChs : Nat := 2 * min (alignUp w 8) effStripW
  let srcRow : Nat := c * srcChs
  let dmaRow : UInt32 := (alignUp (2 * w) 64).toUInt32
  let dmaPlane : UInt32 := (h * alignUp (2 * w) 64).toUInt32
  let peTile : UInt32 := k.toUInt32
  let resCfg : UInt32 := if direct then 0x0050017a else 0x00500172
  let resStagedWrites : Array DecodedWrite :=
    if direct then #[]
    else #[
      mkW regResChanStride srcChs.toUInt32,
      mkW regResRowStride srcRow.toUInt32,
      mkW regResRowBytesA srcRow.toUInt32,
      mkW regResRowBytesB srcRow.toUInt32
    ]
  let writes : Array DecodedWrite := #[
    mkW regWin w.toUInt32,
    mkW regHin h.toUInt32,
    mkW regCin c.toUInt32,
    mkW regWout w.toUInt32,
    mkW regHout h.toUInt32,
    mkW regCout c.toUInt32,
    mkW regTH h.toUInt32,
    mkW regPeCommon peCommonOneSrcValue,
    mkW regPeTile peTile,
    mkW regTargetCfg 0,
    mkW regPeOp peOpAbsValue,
    mkW regSrc1Cfg 0x00500172,
    mkW regSrc2Cfg src2CfgValue,
    mkW regSrc1Base 0,
    mkW regSrc1ChanStride srcChs.toUInt32,
    mkW regSrc1RowStride srcRow.toUInt32,
    mkW regSrc1RowBytesA srcRow.toUInt32,
    mkW regSrc1RowBytesB srcRow.toUInt32,
    mkW regResCfg resCfg,
    mkW regResBase 0x20000,
    mkW regSrc1Dep (hzSrcDepWord 0 0 0) (some barSlotConfigZero),
    mkW regSrc1DmaCfg src1DmaCfgValue,
    mkW regSrc1BaseLo 0 (some 6),
    mkW regSrc1BaseHi 0 (some 6),
    mkW regSrc1DmaRowStride dmaRow,
    mkW regSrc1DmaPlaneStride dmaPlane,
    mkW regSrc1Fmt srcFmtWordP1,
    mkW regResDep (hzResDepWord target 0 direct) (some barSlotConfigZero),
    mkW regResBaseLo 0 (some 7),
    mkW regResBaseHi 0 (some 7),
    mkW regResDmaRowStride dmaRow,
    mkW regResDmaPlaneStride dmaPlane,
    mkW regResFmt resFmtWordP1,
    mkW regKernelStage kernelStageNoKernValue
  ] ++ resStagedWrites ++ hzOutStageWrites 0
  {
    taskIndex := 0
    startOffset := 0
    header := hzTaskHeader target 0 true true 0
    writes := writes
  }

-- ============================================================================
-- Private Abstract Verifier Extractors & Loop/Reach Helpers
-- (Abstract over `info`/`task` so zero concrete ByteArrays are unfolded in `whnf`)
-- ============================================================================

private theorem isError_of_ne_ok {α : Type} {e : Except String α}
    (h : ∀ a, e ≠ .ok a) : isError e = true := by
  cases he : e with
  | error _ => rfl
  | ok a => exact absurd he (h a)

private theorem ex_bind {α β : Type} {x : Except String α} {f : α → Except String β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error e => rw [hx] at h; cases h
  | ok a => rw [hx] at h; exact ⟨a, rfl, h⟩

private theorem ex_ite {α : Type} {c : Bool} {msg : String} {k : Unit → Except String α} {r : α}
    (h : (if c = true then (throw msg >>= k) else k ()) = .ok r) :
    c = false ∧ k () = .ok r := by
  cases hc : c with
  | true => rw [hc] at h; cases h
  | false => rw [hc] at h; exact ⟨rfl, h⟩

private theorem ex_ite1 {α : Type} {c : Bool} {msg : String} {k : Unit → Except String α} {r : α}
    (h : (if c = true then (throw msg >>= k) else k ()) = .ok r) : k () = .ok r :=
  (ex_ite h).2

private theorem ex_ite_p {α : Type} {P : Prop} [Decidable P] {msg : String}
    {k : Unit → Except String α} {r : α}
    (h : (if P then (throw msg >>= k) else k ()) = .ok r) :
    ¬ P ∧ k () = .ok r := by
  by_cases hp : P
  · rw [ite_eq_left hp] at h; cases h
  · rw [ite_eq_right hp] at h; exact ⟨hp, h⟩

private theorem ex_ite1_p {α : Type} {P : Prop} [Decidable P] {msg : String}
    {k : Unit → Except String α} {r : α}
    (h : (if P then (throw msg >>= k) else k ()) = .ok r) : k () = .ok r :=
  (ex_ite_p h).2

private theorem bind_ok_eq {α β : Type} {x : Except String α} {a : α} {f : α → Except String β}
    (hx : x = .ok a) : (x >>= f) = f a := by
  rw [hx]; rfl

private theorem bind_err_eq {α β : Type} {x : Except String α} {f : α → Except String β}
    (hx : isError x = true) : isError (x >>= f) = true := by
  cases x with
  | error _ => rfl
  | ok _ => cases hx

private theorem checkRange_eq_ok {lo hi : Nat} {f : Nat → Except String Unit}
    (h : ∀ i, lo ≤ i → i < hi → f i = .ok ()) : checkRange lo hi f = .ok () := by
  have aux : ∀ r lo, r = hi - lo → (∀ i, lo ≤ i → i < hi → f i = .ok ()) → checkRange lo hi f = .ok () := by
    intro r
    induction r with
    | zero => intro lo hd _; rw [checkRange]; rw [dite_eq_right (by omega)]
    | succ r ih =>
      intro lo hd hf
      have hlt : lo < hi := by omega
      rw [checkRange]; rw [dite_eq_left hlt]
      rw [hf lo (Nat.le_refl _) hlt]
      exact ih (lo + 1) (by omega) fun i h1 h2 => hf i (by omega) h2
  exact aux (hi - lo) lo rfl h

private theorem checkRange_err_at {lo hi k : Nat} {f : Nat → Except String Unit}
    (hlo : lo ≤ k) (hhi : k < hi)
    (hprev : ∀ i, lo ≤ i → i < k → f i = .ok ())
    (herr : isError (f k) = true) : isError (checkRange lo hi f) = true := by
  have aux : ∀ r lo, r = k - lo → lo ≤ k →
      (∀ i, lo ≤ i → i < k → f i = .ok ()) → isError (checkRange lo hi f) = true := by
    intro r
    induction r with
    | zero =>
      intro lo hd hle _
      have heq : lo = k := by omega
      subst heq
      rw [checkRange]; rw [dite_eq_left hhi]
      cases hfk : f lo with
      | error _ => rfl
      | ok _ => rw [hfk] at herr; cases herr
    | succ r ih =>
      intro lo hd hle hpr
      have hlt : lo < hi := by omega
      rw [checkRange]; rw [dite_eq_left hlt]
      rw [hpr lo (Nat.le_refl _) (by omega)]
      exact ih (lo + 1) (by omega) (by omega) fun i h1 h2 => hpr i (by omega) h2
  exact aux (k - lo) lo rfl hlo hprev

private theorem arr_contains_eq {α : Type} [BEq α] (a : Array α) (x : α) :
    a.contains x = a.toList.contains x :=
  Bool.eq_iff_iff.mpr (by simp)

private theorem hzReadSlot6 : readU64LE hzProgDescBytes 0x70 = .ok 0x10000 := by
  simp [readU64LE, readU32LE, hzProgDescBytes, ByteArray.size, ByteArray.get!]; rfl

private theorem hzReadSlot8 : readU64LE hzProgDescBytes 0x90 = .ok 0x30000 := by
  simp [readU64LE, readU32LE, hzProgDescBytes, ByteArray.size, ByteArray.get!]; rfl

private theorem hzResolveBar6 (t : Target) (ic ih iw oc oh ow : UInt32) (rel : Array UInt32) :
    resolveBarTarget (hzInfo t ic ih iw oc oh ow rel) 6 = .ok (.surface (hzSurf "in0" .input 0x10000 ic ih iw)) := by
  unfold resolveBarTarget resolveBarSlotVmBase hzInfo
  dsimp only; rw [ite_eq_right (by decide)]
  have h0 : readU64LE hzProgDescBytes (0x10 * ((6 : UInt8).toNat + 1)) = .ok 0x10000 := hzReadSlot6
  rw [bind_ok_eq h0]; rfl

private theorem hzResolveBar8 (t : Target) (ic ih iw oc oh ow : UInt32) (rel : Array UInt32) :
    resolveBarTarget (hzInfo t ic ih iw oc oh ow rel) 8 = .ok (.kernel (hzSect "__KERN_0" "__KERN" 0x30000 0x80000)) := by
  unfold resolveBarTarget resolveBarSlotVmBase hzInfo
  dsimp only; rw [ite_eq_right (by decide)]
  have h0 : readU64LE hzProgDescBytes (0x10 * ((8 : UInt8).toNat + 1)) = .ok 0x30000 := hzReadSlot8
  rw [bind_ok_eq h0]; rfl

private theorem hzResolveSrc1Ok (t : Target) (ic ih iw oc oh ow : UInt32) (rel : Array UInt32)
    (ws : Array DecodedWrite) (isFirst reqSB hasD hasN : Bool) (l2R msg : String)
    (chk : UInt8 → ValidatedSurface → Except String Unit)
    (hLo : findDecodedWrite ws regSrc1BaseLo = some (mkW regSrc1BaseLo 0 (some 6)))
    (hHi : findDecodedWrite ws regSrc1BaseHi = some (mkW regSrc1BaseHi 0 (some 6)))
    (hChk : chk 6 (hzSurf "in0" .input 0x10000 ic ih iw) = .ok ()) :
    vResolveSrc1Port (hzInfo t ic ih iw oc oh ow rel) ws false isFirst reqSB hasD hasN l2R msg chk =
    .ok (some (6, .surface (hzSurf "in0" .input 0x10000 ic ih iw), 0)) := by
  unfold vResolveSrc1Port vResolveDmaPort resolveBasePair requireDecodedWrite
  simp only [Bool.false_eq_true, ↓reduceIte, hLo, hHi, mkW]
  dsimp only [Bind.bind, Except.bind, pure, Except.pure]
  rw [hzResolveBar6]
  dsimp only [Bind.bind, Except.bind, pure, Except.pure, hzSurf]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.and_false]
  exact bind_ok_eq hChk

private theorem hzResolveKernOk (t : Target) (ic ih iw oc oh ow : UInt32) (rel : Array UInt32)
    (ws : Array DecodedWrite) (msg : String)
    (hLo : findDecodedWrite ws regKernelBaseLo = some (mkW regKernelBaseLo 0 (some 8) 0x100))
    (hHi : findDecodedWrite ws regKernelBaseHi = some (mkW regKernelBaseHi 0 (some 8))) :
    resolveBasePair (hzInfo t ic ih iw oc oh ow rel) ws regKernelBaseLo regKernelBaseHi "kernelBaseLo" "kernelBaseHi" msg =
    .ok (8, .kernel (hzSect "__KERN_0" "__KERN" 0x30000 0x80000), 0, 0x100) := by
  unfold resolveBasePair requireDecodedWrite
  simp only [hLo, hHi, mkW]
  dsimp only [Bind.bind, Except.bind, pure, Except.pure]
  rw [hzResolveBar8]; rfl

private theorem hzCheckAllowed_unmod_ne_ok {ws : Array DecodedWrite}
    {allowed barAllowed : Array Nat} {info : HwxInfo} {allowedRelocs : Array UInt32} {msg : String}
    (hHas : ws.toList.any (fun w => w.byteAddr == regSrc1DmaCrop || w.byteAddr == regResDmaViewOff || w.byteAddr == regResDmaWarWait) = true)
    (hOk : vCheckAllowedRegsAndBars info ws allowed barAllowed allowedRelocs msg = .ok ()) : False := by
  unfold vCheckAllowedRegsAndBars at hOk
  obtain ⟨⟨⟩, hUnmod, _⟩ := ex_bind hOk
  unfold vCheckNoUnmodelledDmaRegs at hUnmod
  obtain ⟨⟨⟩, hLoop, _⟩ := ex_bind hUnmod
  rw [← Array.forIn_toList] at hLoop
  have aux : ∀ (l : List DecodedWrite),
      l.any (fun w => w.byteAddr == regSrc1DmaCrop || w.byteAddr == regResDmaViewOff || w.byteAddr == regResDmaWarWait) = true →
      forIn (m := Except String) l () (fun w _ => do
        if (w.byteAddr == regSrc1DmaCrop || w.byteAddr == regResDmaViewOff || w.byteAddr == regResDmaWarWait) = true then
          throw s!"{msg}: forbidden unmodelled DMA register {toHex w.byteAddr} (rejected by ane_hx_dma_modelled)"
        pure (ForInStep.yield ())) = .ok () → False := by
    intro l
    induction l with
    | nil => intro h _; simp at h
    | cons w rest ih =>
      intro h hL
      simp only [List.any_cons, Bool.or_eq_true] at h
      cases hHit : (w.byteAddr == regSrc1DmaCrop || w.byteAddr == regResDmaViewOff || w.byteAddr == regResDmaWarWait) with
      | true =>
        simp only [List.forIn_cons, hHit, ↓reduceIte] at hL; cases hL
      | false =>
        simp only [List.forIn_cons, hHit, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind] at hL
        have hNot : ¬ (((w.byteAddr == regSrc1DmaCrop) = true ∨ (w.byteAddr == regResDmaViewOff) = true) ∨
            (w.byteAddr == regResDmaWarWait) = true) := fun hc => by
          rcases hc with (h1 | h2) | h3
          · rw [h1] at hHit; cases hHit
          · rw [h2] at hHit; simp at hHit
          · rw [h3] at hHit; simp at hHit
        exact ih (h.resolve_left hNot) hL
  exact aux ws.toList hHas hLoop

/-- Abstract extractor: `verifyConvTaskMulti = .ok fp` implies `vVerifyTaskHeader`,
    `vDecodeCommonDims`, `vDecodeConvCfg`, `vDecodeNeCtrl`, and `vDecodeStdPortCfgs` all succeed. -/
private theorem verifyConv_extract_ctrl_ports
    {n : Nat} {hpNe hpPe : Bool} {info : HwxInfo} {task : DecodedTask}
    {kBytes? : Option ByteArray} {fp : VerifiedTaskFootprint}
    (hVer : verifyConvTaskMulti n hpNe hpPe info task kBytes? = .ok fp) :
    ∃ taskId ene h7 extProd dims cfg neCtrl ports,
      vVerifyTaskHeader info.target task n false false false s!"task {task.taskIndex}" = .ok (taskId, ene, h7, extProd) ∧
      vDecodeCommonDims task.writes = .ok dims ∧
      vDecodeConvCfg task.writes = .ok cfg ∧
      vDecodeNeCtrl info.target task.writes (ene - 1) 4 true none s!"task {task.taskIndex}" = .ok neCtrl ∧
      vDecodeStdPortCfgs task.writes (task.taskIndex == 0) (task.taskIndex + 1 == n) hpNe hpPe "NE conv" s!"task {task.taskIndex}" = .ok ports := by
  unfold verifyConvTaskMulti at hVer
  obtain ⟨⟨taskId, ene, h7, extProd⟩, ⟨⟩, dims, cfg, hHdr, _, hDims, hCfg, hV1⟩ := ProofHelpers.except_bind_4 hVer
  obtain ⟨neCtrl, hCtrl, hV3⟩ := ex_bind (ex_ite1_p (ex_ite1 hV1))
  obtain ⟨ports, hPorts, _⟩ := ex_bind (ex_ite1 hV3)
  exact ⟨taskId, ene, h7, extProd, dims, cfg, neCtrl, ports, hHdr, hDims, hCfg, hCtrl, hPorts⟩

/-- Abstract extractor: `verifyConvTaskMulti = .ok fp` on a 1x1 stride-1 conv implies `neCtrl.ocg ≤ 4`,
    and on a non-depthwise 3x3 stride-1 H17 conv implies `neCtrl.ocg ≤ 3`. -/
private theorem verifyConv_extract_ocg
    {n : Nat} {hpNe hpPe : Bool} {info : HwxInfo} {task : DecodedTask}
    {kBytes? : Option ByteArray} {fp : VerifiedTaskFootprint}
    (hTgt : info.target = .h17)
    (hVer : verifyConvTaskMulti n hpNe hpPe info task kBytes? = .ok fp) :
    ∃ taskId ene h7 extProd dims cfg neCtrl,
      vVerifyTaskHeader .h17 task n false false false s!"task {task.taskIndex}" = .ok (taskId, ene, h7, extProd) ∧
      vDecodeCommonDims task.writes = .ok dims ∧
      vDecodeConvCfg task.writes = .ok cfg ∧
      vDecodeNeCtrl .h17 task.writes (ene - 1) 4 true none s!"task {task.taskIndex}" = .ok neCtrl ∧
      (cfg.kw = 1 → cfg.kh = 1 → cfg.sx = 1 → cfg.sy = 1 → neCtrl.ocg ≤ 4) ∧
      (cfg.kw = 3 → cfg.kh = 3 → cfg.sx = 1 → cfg.sy = 1 →
        findDecodedWrite task.writes regDwGroups = none → neCtrl.ocg ≤ 3) := by
  unfold verifyConvTaskMulti at hVer
  rw [hTgt] at hVer
  obtain ⟨⟨taskId, ene, h7, extProd⟩, ⟨⟩, dims, cfg, hHdr, _, hDims, hCfg, hV1⟩ := ProofHelpers.except_bind_4 hVer
  obtain ⟨neCtrl, hCtrl, hV3⟩ := ex_bind (ex_ite1_p (ex_ite1 hV1))
  obtain ⟨_, _, hV4⟩ := ex_bind (ex_ite1 hV3)
  obtain ⟨_, _, hV5⟩ := ex_bind hV4
  obtain ⟨_, _, hV6⟩ := ex_bind hV5
  obtain ⟨_, wKind, _, _, _, _, _, _, _, _, _, _, hV7⟩ := ProofHelpers.except_bind_6 hV6
  obtain ⟨_, _, hV8⟩ := ex_bind hV7
  have hV9 := ex_ite1 (ex_ite1 (ex_ite1 (ex_ite1 hV8)))
  dsimp -zeta only at hV9
  extract_lets -underBinder +onlyGivenNames jpTgt at hV9
  have hV10 : jpTgt () = .ok fp := by
    cases hFp : (wKind == wKindFp16) with
    | true => rw [hFp] at hV9; exact ex_ite1 hV9
    | false => rw [hFp] at hV9; exact ex_ite1 hV9
  dsimp -zeta only [jpTgt] at hV10
  obtain ⟨_, _, _, _, hV11⟩ := ProofHelpers.except_bind_2 hV10
  have hV12 := ex_ite1 (ex_ite1 hV11)
  refine ⟨taskId, ene, h7, extProd, dims, cfg, neCtrl, hHdr, hDims, hCfg, hCtrl, ?_, ?_⟩
  · intro hkw hkh hsx hsy
    have h11 : (cfg.kw == 1 && cfg.kh == 1 && cfg.sx == 1 && cfg.sy == 1) = true := by
      simp [hkw, hkh, hsx, hsy]
    rw [h11, ite_eq_left rfl] at hV12
    have hLe := (ex_ite_p (ex_ite1 (ex_ite1 (ex_ite1 (ex_ite1 hV12))))).1
    omega
  · intro hkw hkh hsx hsy hNoDw
    have h11 : (cfg.kw == 1 && cfg.kh == 1 && cfg.sx == 1 && cfg.sy == 1) = false := by
      simp [hkw]
    rw [h11, ite_eq_right Bool.false_ne_true] at hV12
    obtain ⟨_, _, hV13⟩ := ex_bind hV12
    dsimp -zeta only at hV13
    rw [hNoDw] at hV13
    obtain ⟨isDw, hDwP, hV14⟩ := ex_bind hV13
    cases hDwP
    have hV15 := ex_ite1 (ex_ite1 hV14)
    rw [ite_eq_right Bool.false_ne_true] at hV15
    have hLe := (ex_ite_p hV15).1
    simp only [hsx, hsy, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hLe
    change ¬ neCtrl.ocg > 3 at hLe
    omega

/-- Abstract extractor: `verifyConvTaskMulti = .ok fp` on a stride-1 1x1 fp16 H17 conv implies
    `vCheckTaskL2Accesses #[src1L2Acc, resL2Acc] = .ok ()`. -/
private theorem verifyConv_extract_l2Check_1x1
    {n : Nat} {hpNe hpPe : Bool} {info : HwxInfo} {task : DecodedTask}
    {kBytes? : Option ByteArray} {fp : VerifiedTaskFootprint}
    (hTgt : info.target = .h17)
    (hVer : verifyConvTaskMulti n hpNe hpPe info task kBytes? = .ok fp) :
    ∃ taskId ene h7 extProd dims cfg neCtrl src1Cfg resIsL2 direct resP src1DmaTgt? src1L2Acc resL2Acc,
      vVerifyTaskHeader .h17 task n false false false s!"task {task.taskIndex}" = Except.ok (taskId, ene, h7, extProd) ∧
      vDecodeCommonDims task.writes = .ok dims ∧
      vDecodeConvCfg task.writes = .ok cfg ∧
      vDecodeNeCtrl .h17 task.writes (ene - 1) 4 true none s!"task {task.taskIndex}" = .ok neCtrl ∧
      vDecodeStdPortCfgs task.writes (task.taskIndex == 0) (task.taskIndex + 1 == n) hpNe hpPe "NE conv" s!"task {task.taskIndex}" =
        .ok (src1Cfg, resIsL2, direct, resP) ∧
      (cfg.kw = 1 → cfg.kh = 1 → cfg.sx = 1 → cfg.sy = 1 → cfg.hx = 1 → cfg.vy = 1 →
        vResolveSrc1Port info task.writes src1Cfg.isL2 (task.taskIndex == 0) true false false
          "L2-resident src1" s!"task {task.taskIndex}" (fun _ s => do
            let sfh := s.height.toNat; let sfw := s.width.toNat
            if sfh == 0 || sfh > 65535 || sfw == 0 || sfw > 65535 then
              throw s!"task {task.taskIndex}: bound input surface dims ({sfh}x{sfw}) outside 1..65535"
            if (cfg.kw == 1 || (cfg.kw == 3 && cfg.sx == 1)) && dims.hin > sfh then
              throw s!"task {task.taskIndex}: Hin={dims.hin} exceeds bound input surface height {sfh}") = .ok src1DmaTgt? ∧
        vVerifySrc1L2Port task.writes src1Cfg.isL2 false false
          dims.cin dims.hin dims.win (vChs 1 1 1 1 dims.win cfg.pl neCtrl.stripW)
          (dims.cin * vChs 1 1 1 1 dims.win cfg.pl neCtrl.stripW)
          (dims.cin * vChs 1 1 1 1 dims.win cfg.pl neCtrl.stripW)
          (vInRows 1 1 dims.hin 1 1 cfg.pt dims.hout dims.th)
          "L2-resident src1" s!"task {task.taskIndex}" (stgChsDetail := "(srcPx, 64B DMA line floor)") = .ok src1L2Acc ∧
        vVerifyResL2Port task.writes resIsL2 direct (vIsDirect .h17 neCtrl.fat neCtrl.shMax dims.wout) false false false
          dims.cout dims.hout dims.wout dims.cout (vDchs dims.wout neCtrl.stripW)
          (vNeDirectResBytes neCtrl.f neCtrl.fat neCtrl.wu neCtrl.ocg) dims.th
          "L2-resident res" s!"task {task.taskIndex}" = .ok resL2Acc ∧
        vCheckTaskL2Accesses #[src1L2Acc, resL2Acc] s!"task {task.taskIndex}" = .ok ()) := by
  unfold verifyConvTaskMulti at hVer
  rw [hTgt] at hVer
  obtain ⟨⟨taskId, ene, h7, extProd⟩, ⟨⟩, dims, cfg, hHdr, _, hDims, hCfg, hV1⟩ := ProofHelpers.except_bind_4 hVer
  obtain ⟨neCtrl, hCtrl, hV3⟩ := ex_bind (ex_ite1_p (ex_ite1 hV1))
  obtain ⟨⟨src1Cfg, resIsL2, direct, resP⟩, hPorts, hV4⟩ := ex_bind (ex_ite1 hV3)
  obtain ⟨src1DmaTgt?, hS1Tgt, hV5⟩ := ex_bind hV4
  obtain ⟨_, _, hV6⟩ := ex_bind hV5
  obtain ⟨_, wKind, _, _, _, _, _, _, _, _, _, _, hV7⟩ := ProofHelpers.except_bind_6 hV6
  obtain ⟨_, _, hV8⟩ := ex_bind hV7
  have hV9 := ex_ite1 (ex_ite1 (ex_ite1 (ex_ite1 hV8)))
  dsimp -zeta only at hV9
  extract_lets -underBinder +onlyGivenNames jpTgt at hV9
  have hV10 : jpTgt () = .ok fp := by
    cases hFp : (wKind == wKindFp16) with
    | true => rw [hFp] at hV9; exact ex_ite1 hV9
    | false => rw [hFp] at hV9; exact ex_ite1 hV9
  dsimp -zeta only [jpTgt] at hV10
  obtain ⟨_, _, _, _, hV11⟩ := ProofHelpers.except_bind_2 hV10
  have hV12 := ex_ite1 (ex_ite1 hV11)
  dsimp -zeta only at hV12
  extract_lets -underBinder +onlyGivenNames is1x1 jpDw at hV12
  have hStepDw : (cfg.kw = 1 → cfg.kh = 1 → cfg.sx = 1 → cfg.sy = 1 → jpDw false = .ok fp) := by
    intro hkw hkh hsx hsy
    have h11 : is1x1 = true := by simp [is1x1, hkw, hkh, hsx, hsy]
    rw [h11, ite_eq_left rfl] at hV12
    have hA := ex_ite1_p (ex_ite1_p (ex_ite1 (ex_ite1 (ex_ite1 (ex_ite1 hV12)))))
    obtain ⟨_, hP, hB⟩ := ex_bind hA; cases hP; exact hB
  clear hV12 is1x1
  have hBody : cfg.kw = 1 → cfg.kh = 1 → cfg.sx = 1 → cfg.sy = 1 → cfg.hx = 1 → cfg.vy = 1 →
      ∃ src1L2Acc resL2Acc,
        vVerifySrc1L2Port task.writes src1Cfg.isL2 false false
          dims.cin dims.hin dims.win (vChs 1 1 1 1 dims.win cfg.pl neCtrl.stripW)
          (dims.cin * vChs 1 1 1 1 dims.win cfg.pl neCtrl.stripW)
          (dims.cin * vChs 1 1 1 1 dims.win cfg.pl neCtrl.stripW)
          (vInRows 1 1 dims.hin 1 1 cfg.pt dims.hout dims.th)
          "L2-resident src1" s!"task {task.taskIndex}" (stgChsDetail := "(srcPx, 64B DMA line floor)") = .ok src1L2Acc ∧
        vVerifyResL2Port task.writes resIsL2 direct (vIsDirect .h17 neCtrl.fat neCtrl.shMax dims.wout) false false false
          dims.cout dims.hout dims.wout dims.cout (vDchs dims.wout neCtrl.stripW)
          (vNeDirectResBytes neCtrl.f neCtrl.fat neCtrl.wu neCtrl.ocg) dims.th
          "L2-resident res" s!"task {task.taskIndex}" = .ok resL2Acc ∧
        vCheckTaskL2Accesses #[src1L2Acc, resL2Acc] s!"task {task.taskIndex}" = .ok () := by
    intro hkw hkh hsx hsy hhx hvy
    have hV13 := hStepDw hkw hkh hsx hsy
    dsimp -zeta only [jpDw] at hV13
    obtain ⟨⟨⟩, _, hV14⟩ := ex_bind hV13
    have hV15 := ex_ite1 hV14
    have hPhF : ¬ (cfg.hx * cfg.vy > 1) := by simp [hhx, hvy]
    rw [ite_eq_right hPhF] at hV15
    dsimp -zeta only at hV15
    extract_lets -underBinder +onlyGivenNames jpQuant at hV15
    have hV16 : jpQuant () = .ok fp := by
      cases hQ : !(wKind == wKindFp16) with
      | false => rw [hQ, ite_eq_right Bool.false_ne_true] at hV15; exact hV15
      | true => rw [hQ, ite_eq_left rfl] at hV15; exact ex_ite1 (ex_ite1 (ex_ite1 (ex_ite1 hV15)))
    dsimp -zeta only [jpQuant] at hV16
    extract_lets -underBinder +onlyGivenNames jpWide at hV16
    have hV17 : jpWide () = .ok fp := by
      cases hW : (neCtrl.wide3x3 == 1) with
      | false => rw [hW, ite_eq_right Bool.false_ne_true] at hV16; exact hV16
      | true => rw [hW, ite_eq_left rfl] at hV16; exact ex_ite1_p (ex_ite1 (ex_ite1 (ex_ite1 (ex_ite1 hV16))))
    dsimp -zeta only [jpWide] at hV17
    obtain ⟨s1Acc, rAcc, ⟨⟩, hS1L2, hRL2, hChkL2, _⟩ := ProofHelpers.except_bind_3 (ex_ite1 hV17)
    have hMulW : neCtrl.stripW * 1 = neCtrl.stripW := Nat.mul_one _
    have hMulD : vNeDirectResBytes neCtrl.f neCtrl.fat neCtrl.wu neCtrl.ocg * (1 * 1) =
        vNeDirectResBytes neCtrl.f neCtrl.fat neCtrl.wu neCtrl.ocg := Nat.mul_one _
    have hMulT : dims.th * 1 = dims.th := Nat.mul_one _
    have hMulHo : dims.hout * 1 = dims.hout := Nat.mul_one _
    have hMulWo : dims.wout * 1 = dims.wout := Nat.mul_one _
    rw [hhx, hvy, hMulW, hMulT, hMulHo, hMulWo] at hRL2
    rw [show (if false = true then 0 else neCtrl.ocg) = neCtrl.ocg from rfl, hMulD] at hRL2
    have hS1L2' : vVerifySrc1L2Port task.writes src1Cfg.isL2 false false
        dims.cin dims.hin dims.win (vChs 1 1 1 1 dims.win cfg.pl neCtrl.stripW)
        (dims.cin * vChs 1 1 1 1 dims.win cfg.pl neCtrl.stripW)
        (dims.cin * vChs 1 1 1 1 dims.win cfg.pl neCtrl.stripW)
        (vInRows 1 1 dims.hin 1 1 cfg.pt dims.hout dims.th)
        "L2-resident src1" s!"task {task.taskIndex}" (stgChsDetail := "(srcPx, 64B DMA line floor)") = .ok s1Acc := by
      rw [hkw, hkh, hsx, hsy] at hS1L2
      cases src1DmaTgt? with
      | none => exact hS1L2
      | some x => rcases x with ⟨_, tgt, _⟩; cases tgt <;> exact hS1L2
    exact ⟨s1Acc, rAcc, hS1L2', hRL2, hChkL2⟩
  by_cases hC : cfg.kw = 1 ∧ cfg.kh = 1 ∧ cfg.sx = 1 ∧ cfg.sy = 1 ∧ cfg.hx = 1 ∧ cfg.vy = 1
  · obtain ⟨s1Acc, rAcc, hS1L2, hRL2, hChkL2⟩ := hBody hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1 hC.2.2.2.2.1 hC.2.2.2.2.2
    exact ⟨taskId, ene, h7, extProd, dims, cfg, neCtrl, src1Cfg, resIsL2, direct, resP, src1DmaTgt?, s1Acc, rAcc,
      hHdr, hDims, hCfg, hCtrl, hPorts, fun _ _ _ _ _ _ => ⟨hS1Tgt, hS1L2, hRL2, hChkL2⟩⟩
  · exact ⟨taskId, ene, h7, extProd, dims, cfg, neCtrl, src1Cfg, resIsL2, direct, resP, src1DmaTgt?, default, default,
      hHdr, hDims, hCfg, hCtrl, hPorts, fun a b c d e f => absurd ⟨a, b, c, d, e, f⟩ hC⟩

private theorem vDecodePeCtrl_oneSrc_ok {ws : Array DecodedWrite} {k : Nat} {msg : String}
    (h1 : requireDecodedWrite ws regPeCommon "peCommon" = .ok (mkW regPeCommon peCommonOneSrcValue))
    (h2 : requireDecodedWrite ws regPeTile "peTile" = .ok (mkW regPeTile k.toUInt32))
    (h3 : requireDecodedWrite ws regTargetCfg "targetCfg" = .ok (mkW regTargetCfg 0))
    (hk : (decodeFieldChecked peTileLayout k.toUInt32 "k").map UInt32.toNat = .ok k)
    (hm : decodeFieldChecked peTileLayout k.toUInt32 "m" = .ok 0) :
    vDecodePeCtrl ws #[peCommonOneSrcValue, peCommonTwoSrcValue] msg = .ok (peCommonOneSrcValue, k, 0) := by
  unfold vDecodePeCtrl
  rw [bind_ok_eq h1, bind_ok_eq h2, bind_ok_eq h3]
  have hTgt0 : ((mkW regTargetCfg 0).value != 0) = false := rfl
  rw [hTgt0, ite_eq_right Bool.false_ne_true]
  have hMode0 : decodeFieldChecked peCommonLayout (mkW regPeCommon peCommonOneSrcValue).value "mode" = .ok peCommonOneSrcValue := rfl
  rw [bind_ok_eq hMode0]
  have hCont : (!#[peCommonOneSrcValue, peCommonTwoSrcValue].contains peCommonOneSrcValue) = false := by
    rw [arr_contains_eq]; rfl
  rw [hCont, ite_eq_right Bool.false_ne_true]
  have hTileV : (mkW regPeTile k.toUInt32).value = k.toUInt32 := rfl
  rw [hTileV]
  cases hdk : decodeFieldChecked peTileLayout k.toUInt32 "k" with
  | error e => rw [hdk] at hk; cases hk
  | ok ku =>
    rw [hdk] at hk; simp only [Except.map, Except.ok.injEq] at hk
    dsimp only [Bind.bind, Except.bind, pure, Except.pure]
    rw [hm, hk]; rfl

/-- Abstract extractor for 1-source PE tasks (`peCommonOneSrcValue`): extracts `vDecodeCommonDims`,
    `src1Cfg`, `resIsL2`, `direct`, `src1L2Acc`, `[DL]` condition, and `vCheckAllowedRegsAndBars`. -/
private theorem verifyPe_extract_1src
    {n : Nat} {hpNe hpPe : Bool} {info : HwxInfo} {task : DecodedTask} {fp : VerifiedTaskFootprint}
    {k m : Nat}
    (hPe : vDecodePeCtrl task.writes #[peCommonOneSrcValue, peCommonTwoSrcValue] s!"task {task.taskIndex} (PE)" =
      .ok (peCommonOneSrcValue, k, m))
    (hVer : verifyPeTaskMulti n hpNe hpPe info task = .ok fp) :
    ∃ dims wS1 s1Cfg wR resIsL2 direct resP s1Acc allowed barAllowed,
      vDecodeCommonDims task.writes = .ok dims ∧
      requireDecodedWrite task.writes regSrc1Cfg "src1Cfg" = .ok wS1 ∧
      vDecodeSrcPortCfg "src1Cfg" wS1.value (task.taskIndex == 0) hpNe hpPe s!"task {task.taskIndex} (PE)" = .ok s1Cfg ∧
      requireDecodedWrite task.writes regResCfg "resCfg" = .ok wR ∧
      vDecodeResPortCfg wR.value (task.taskIndex == 0) (task.taskIndex + 1 == n) s!"task {task.taskIndex} (PE)" = .ok (resIsL2, direct, resP) ∧
      vVerifySrc1L2Port task.writes s1Cfg.isL2 false false
        dims.cin dims.hin dims.win
        (2 * min (alignUp dims.win 8) (max ((1 : Nat) <<< k) 32))
        (dims.cin * (2 * min (alignUp dims.win 8) (max ((1 : Nat) <<< k) 32)))
        (dims.cin * (2 * min (alignUp dims.win 8) (max ((1 : Nat) <<< k) 32)))
        (if dims.hin > 1 then dims.th else 1)
        "L2-resident PE src1" s!"task {task.taskIndex} (PE)"
        (some (2 * min (alignUp dims.win 8) (max ((1 : Nat) <<< k) 32)))
        s!"(whole1={false}, 64B DMA line floor)" = .ok s1Acc ∧
      (!resIsL2 && direct && decide (dims.win > (1 : Nat) <<< k) && ((1 : Nat) <<< k) % 32 != 0) = false ∧
      vCheckAllowedRegsAndBars info task.writes allowed barAllowed #[] s!"task {task.taskIndex} (PE)" = .ok () := by
  unfold verifyPeTaskMulti at hVer
  obtain ⟨⟨_, _, _, _⟩, ⟨⟩, ⟨⟩, ⟨⟩, dims, _, _, _, _, hDims, hV0⟩ := ProofHelpers.except_bind_5 hVer
  obtain ⟨⟨peMode, k', m'⟩, hPeCtrl, hV1⟩ := ex_bind (ex_ite1 (ex_ite1 hV0))
  rw [hPe] at hPeCtrl; cases hPeCtrl
  have hTwo : (peCommonOneSrcValue == peCommonTwoSrcValue) = false := rfl
  have hV2 := ex_ite1 (ex_ite1 (ex_ite1 hV1))
  obtain ⟨wS1, s1Cfg, hS1W, hS1Cfg, hV3⟩ := ProofHelpers.except_bind_2 hV2
  extract_lets -underBinder +onlyGivenNames jpS2Cfg at hV3
  rw [hTwo, ite_eq_right Bool.false_ne_true] at hV3
  obtain ⟨⟨⟩, _, hV4⟩ := ex_bind hV3
  obtain ⟨_, hS2P, hV5⟩ := ex_bind hV4; cases hS2P
  dsimp -zeta only [jpS2Cfg] at hV5
  obtain ⟨wR, ⟨resIsL2, direct, resP⟩, hRW, hRCfg, hV6⟩ := ProofHelpers.except_bind_2 hV5
  extract_lets -underBinder +onlyGivenNames jpBcast at hV6
  rw [hTwo, ite_eq_right Bool.false_ne_true] at hV6
  extract_lets -underBinder +onlyGivenNames jpBcOpt at hV6
  have hV6' : jpBcOpt () = .ok fp := by
    cases hwb : findDecodedWrite task.writes regPeBcast with
    | none => rw [hwb] at hV6; exact hV6
    | some _ => rw [hwb] at hV6; exact ex_ite1 hV6
  dsimp -zeta only [jpBcOpt] at hV6'
  obtain ⟨⟨⟩, _, hV7⟩ := ex_bind hV6'
  obtain ⟨_, hDimsP, hV8⟩ := ex_bind hV7; cases hDimsP
  dsimp -zeta only [jpBcast] at hV8
  obtain ⟨_, _, _, _, _, _, hV9⟩ := ProofHelpers.except_bind_3 hV8
  extract_lets -underBinder +onlyGivenNames peOpW peBiasW peScaleW peInScaleW jpS7 at hV9
  have hV10 : jpS7 () = .ok fp := by
    rw [hTwo, ite_eq_right Bool.false_ne_true] at hV9
    cases hOp : peOpW with
    | some _ => rw [hOp] at hV9; exact ex_ite1 (ex_ite1 hV9)
    | none => rw [hOp] at hV9; exact ex_ite1 hV9
  dsimp -zeta only [jpS7] at hV10
  obtain ⟨s1Acc, hS1L2, hV11⟩ := ex_bind hV10
  obtain ⟨hDL, hV12⟩ := ex_ite hV11
  obtain ⟨_, ⟨⟩, _, _, _, _, _, _, _, _, _, _, hV13⟩ := ProofHelpers.except_bind_6 hV12
  obtain ⟨⟨⟩, ⟨⟩, _, hAllow, _⟩ := ProofHelpers.except_bind_2 hV13
  exact ⟨dims, wS1, s1Cfg, wR, resIsL2, direct, resP, s1Acc, _, _, hDims, hS1W, hS1Cfg, hRW, hRCfg,
    by simpa [hTwo] using hS1L2, hDL, hAllow⟩

private theorem reachB_hb_of_step {fps : Array VerifiedTaskFootprint} {k i : Nat}
    (hi : i < fps.size) (hs : stepHB fps k i = true) :
    reachB (buildHBReachTables fps).1 k i = true :=
  (Vane.Proofs.buildHBReachTables_hb_iff fps k i hi).mpr (Relation.TransGen.single hs)

private theorem reachB_hb_of_step2 {fps : Array VerifiedTaskFootprint} {a b c : Nat}
    (hc : c < fps.size) (h1 : stepHB fps a b = true) (h2 : stepHB fps b c = true) :
    reachB (buildHBReachTables fps).1 a c = true :=
  (Vane.Proofs.buildHBReachTables_hb_iff fps a c hc).mpr
    (Relation.TransGen.tail (Relation.TransGen.single h1) h2)

private theorem reachB_hb_false_succ {fps : Array VerifiedTaskFootprint} {k : Nat}
    (hk1 : k + 1 < fps.size) (hs : stepHB fps k (k + 1) = false) :
    reachB (buildHBReachTables fps).1 k (k + 1) = false := by
  cases h : reachB (buildHBReachTables fps).1 k (k + 1) with
  | false => rfl
  | true =>
    have hhb := (Vane.Proofs.buildHBReachTables_hb_iff fps k (k + 1) hk1).mp h
    cases hhb with
    | single hst => rw [hs] at hst; cases hst
    | tail h1 h2 =>
      have hlt1 := Vane.Proofs.happensBefore_lt fps h1
      have hlt2 := Vane.Proofs.happensBefore_lt fps (Relation.TransGen.single h2)
      omega

-- ============================================================================
-- Class 1: `hangWu` (`0x0040 = 0x40`, bit 6 set / `WU = 4`)
-- ============================================================================

def hangWuBaseInfo : HwxInfo := hzInfo .h17 16 4 16 16 4 16 #[0x100]
def hangWuControl : DecodedTask := mkValidConvTask .h17 0 true true 16 16 4 16 1 1 4 0 0 0
def hangWuWitness : DecodedTask := patchW hangWuControl regNeTile 0x40

theorem hangWu_control_neCtrl_accepted :
    isOk (vDecodeNeCtrl .h17 hangWuControl.writes 4 4 true none "task 0") = true := by
  rfl

theorem hangWu_rejected :
    isError (verifyConvTaskMulti 1 false false hangWuBaseInfo hangWuWitness none) = true ∧
    isError (vDecodeNeCtrl .h17 hangWuWitness.writes 4 4 true none "task 0") = true := by
  refine ⟨isError_of_ne_ok fun fp hVer => ?_, by rfl⟩
  obtain ⟨_, ene, _, _, _, _, neCtrl, _, hHdr, _, _, hCtrl, _⟩ := verifyConv_extract_ctrl_ports hVer
  rw [show hangWuBaseInfo.target = .h17 from rfl, show hangWuWitness.taskIndex = 0 from rfl] at hHdr hCtrl
  have hHdr0 : vVerifyTaskHeader .h17 hangWuWitness 1 false false false s!"task {0}" = .ok (0, 5, 0, none) := rfl
  rw [hHdr0] at hHdr; cases hHdr
  have hErr : isError (vDecodeNeCtrl .h17 hangWuWitness.writes 4 4 true none s!"task {0}") = true := rfl
  rw [hCtrl] at hErr; cases hErr

-- ============================================================================
-- Class 2: `hangOcg` (`F=0, fat=1, ocg=5` i.e. `0x0040 = 0x3d`, AND H17 3x3 `ocg=4`)
-- ============================================================================

def hangOcg1x1Info : HwxInfo := hzInfo .h17 16 4 16 16 4 16 #[0x100]
def hangOcg1x1Control : DecodedTask := mkValidConvTask .h17 0 true true 16 16 4 16 1 1 0 1 3 4
def hangOcg1x1Witness : DecodedTask := patchW hangOcg1x1Control regNeTile 0x3d

def hangOcg3x3Info : HwxInfo := hzInfo .h17 16 6 16 16 4 14 #[0x100]
def hangOcg3x3Control : DecodedTask := mkValidConvTask .h17 0 true true 16 16 6 16 3 3 4 0 0 3
def hangOcg3x3Witness : DecodedTask := patchW hangOcg3x3Control regNeTile 0x04

theorem hangOcg_controls_neCtrl_accepted :
    isOk (vDecodeNeCtrl .h17 hangOcg1x1Control.writes 4 4 true none "task 0") = true ∧
    isOk (vDecodeNeCtrl .h17 hangOcg3x3Control.writes 4 4 true none "task 0") = true := by
  exact ⟨rfl, rfl⟩

theorem hangOcg_rejected :
    isError (verifyConvTaskMulti 1 false false hangOcg1x1Info hangOcg1x1Witness none) = true ∧
    isError (verifyConvTaskMulti 1 false false hangOcg3x3Info hangOcg3x3Witness none) = true := by
  constructor
  · refine isError_of_ne_ok fun fp hVer => ?_
    obtain ⟨_, _, _, _, _, cfg, neCtrl, hHdr, _, hCfg, hCtrl, h1x1, _⟩ := verifyConv_extract_ocg rfl hVer
    rw [show hangOcg1x1Witness.taskIndex = 0 from rfl] at hHdr hCtrl
    have hHdr0 : vVerifyTaskHeader .h17 hangOcg1x1Witness 1 false false false s!"task {0}" = .ok (0, 5, 0, none) := rfl
    have hCfg0 : vDecodeConvCfg hangOcg1x1Witness.writes = .ok { kw := 1, kh := 1, sx := 1, sy := 1, pl := 0, pt := 0, hx := 1, vy := 1, raw := 0x5000a041 } := rfl
    rw [hHdr0] at hHdr; cases hHdr; rw [hCfg0] at hCfg; cases hCfg
    have hCtrl0 : vDecodeNeCtrl .h17 hangOcg1x1Witness.writes 4 4 true none s!"task {0}" =
        .ok { shPref := 0, shMin := 0, shMax := 0, f := 0, wide3x3 := 0, ocg := 5, fat := 1, wu := 3, stripW := 256 } := rfl
    rw [hCtrl0] at hCtrl; cases hCtrl
    exact absurd (h1x1 rfl rfl rfl rfl) (by decide)
  · refine isError_of_ne_ok fun fp hVer => ?_
    obtain ⟨_, _, _, _, _, cfg, neCtrl, hHdr, _, hCfg, hCtrl, _, h3x3⟩ := verifyConv_extract_ocg rfl hVer
    rw [show hangOcg3x3Witness.taskIndex = 0 from rfl] at hHdr hCtrl
    have hHdr0 : vVerifyTaskHeader .h17 hangOcg3x3Witness 1 false false false s!"task {0}" = .ok (0, 5, 0, none) := rfl
    have hCfg0 : vDecodeConvCfg hangOcg3x3Witness.writes = .ok { kw := 3, kh := 3, sx := 1, sy := 1, pl := 0, pt := 0, hx := 1, vy := 1, raw := 0x5000a0c3 } := rfl
    rw [hHdr0] at hHdr; cases hHdr; rw [hCfg0] at hCfg; cases hCfg
    have hCtrl0 : vDecodeNeCtrl .h17 hangOcg3x3Witness.writes 4 4 true none s!"task {0}" =
        .ok { shPref := 0, shMin := 0, shMax := 0, f := 4, wide3x3 := 0, ocg := 4, fat := 0, wu := 0, stripW := 128 } := rfl
    rw [hCtrl0] at hCtrl; cases hCtrl
    exact absurd (h3x3 rfl rfl rfl rfl rfl) (by decide)

-- ============================================================================
-- Class 3: `hang4114` (`0x4114 = 0x200 < 0x400` PE DMA-staged `src1ChanStride` undercut)
-- ============================================================================

def hang4114Info : HwxInfo := hzInfo .h17 1 1 512 1 1 512
def hang4114Control : DecodedTask := mkValidPeTask .h17 1 1 512 9 true
def hang4114Witness : DecodedTask := patchW hang4114Control regSrc1ChanStride 0x200

theorem hang4114_control_src1L2_accepted :
    isOk (vVerifySrcL2Port hang4114Control.writes false false false 1 1 512 1024 1024 1024 1
      regSrc1Base regSrc1ChanStride regSrc1RowStride regSrc1RowBytesA regSrc1RowBytesB
      "src1Base" "src1ChanStride" "src1RowStride" "src1RowBytesA" "src1RowBytesB"
      "L2-resident PE src1" "task 0 (PE)" .src1L2 .src1Stage (some 1024)
      "(whole1=false, 64B DMA line floor)") = true := by
  rfl

theorem hang4114_rejected :
    isError (verifyPeTaskMulti 1 false false hang4114Info hang4114Witness) = true := by
  refine isError_of_ne_ok fun fp hVer => ?_
  have hPe0 : vDecodePeCtrl hang4114Witness.writes #[peCommonOneSrcValue, peCommonTwoSrcValue] s!"task {hang4114Witness.taskIndex} (PE)" = .ok (peCommonOneSrcValue, 9, 0) :=
    vDecodePeCtrl_oneSrc_ok rfl rfl rfl rfl rfl
  obtain ⟨dims, wS1, s1Cfg, _, _, _, _, _, _, _, hDims, hS1W, hS1Cfg, _, _, hS1L2, _, _⟩ :=
    verifyPe_extract_1src hPe0 hVer
  rw [show hang4114Witness.taskIndex = 0 from rfl] at hS1Cfg hS1L2
  have hDims0 : vDecodeCommonDims hang4114Witness.writes = .ok { win := 512, hin := 1, cin := 1, wout := 512, hout := 1, cout := 1, th := 1 } := rfl
  rw [hDims0] at hDims; cases hDims
  have hS1W0 : requireDecodedWrite hang4114Witness.writes regSrc1Cfg "src1Cfg" = .ok (mkW regSrc1Cfg 0x00500172) := rfl
  rw [hS1W0] at hS1W; cases hS1W
  have hS1C0 : vDecodeSrcPortCfg "src1Cfg" 0x00500172 true false false s!"task {0} (PE)" =
      .ok { isL2 := false, waitNe5 := false, waitPe22 := false, handoffNe := false, handoffPe := false } := rfl
  dsimp only [mkW] at hS1Cfg
  rw [show (0 == 0) = true from rfl, hS1C0] at hS1Cfg; cases hS1Cfg
  change vVerifySrc1L2Port hang4114Witness.writes false false false 1 1 512 1024 1024 1024 1
      "L2-resident PE src1" s!"task {0} (PE)" (some 1024) s!"(whole1={false}, 64B DMA line floor)" = .ok _ at hS1L2
  have hErr : isError (vVerifySrc1L2Port hang4114Witness.writes false false false 1 1 512 1024 1024 1024 1
      "L2-resident PE src1" s!"task {0} (PE)" (some 1024) s!"(whole1={false}, 64B DMA line floor)") = true := rfl
  rw [hS1L2] at hErr; cases hErr

-- ============================================================================
-- Class 4: `hangKslot` (disabled slot `0x5524 = 0x20` with `0x55a4`, plus `taskId > 0` carry-over)
-- ============================================================================

def hangKslotDisabledControl : DecodedTask :=
  mkValidConvTask .h17 0 true true 16 16 4 16 1 1 0 1 3 4 (writeDisabledSlots := true)

def hangKslotDisabledWitness : DecodedTask :=
  addW hangKslotDisabledControl (mkW (regChunkSize 1) 0x40)

def hangKslotCarryOverControl : DecodedTask :=
  mkValidConvTask .h17 1 false true 16 16 4 16 1 1 0 1 3 4

def hangKslotCarryOverWitness : DecodedTask :=
  dropW hangKslotCarryOverControl (regChunkSlot 1)

private theorem hzConvChunkSlot1_ne_ok
    {taskCount : Nat} {hasPriorNe : Bool} {info : HwxInfo} {task : DecodedTask} {fp : VerifiedTaskFootprint}
    (hTgt : info.target = .h17)
    (hHdr0 : vVerifyTaskHeader .h17 task taskCount false false false s!"task {task.taskIndex}" = .ok (task.taskIndex, 5, 0, none))
    (hDims0 : vDecodeCommonDims task.writes = .ok { win := 16, hin := 4, cin := 16, wout := 16, hout := 4, cout := 16, th := 4 })
    (hCfg0 : vDecodeConvCfg task.writes = .ok { kw := 1, kh := 1, sx := 1, sy := 1, pl := 0, pt := 0, hx := 1, vy := 1, raw := 0x5000a041 })
    (hCtrl0 : vDecodeNeCtrl .h17 task.writes 4 4 true none s!"task {task.taskIndex}" =
      .ok { shPref := 0, shMin := 0, shMax := 0, f := 0, wide3x3 := 0, ocg := 4, fat := 1, wu := 3, stripW := 256 })
    (hNeCfg0 : requireDecodedWrite task.writes regNeCfg "neCfg" = .ok (mkW regNeCfg (neCfgValue .h17)))
    (hNeOp0 : requireDecodedWrite task.writes regNeOp "neOp" = .ok (mkW regNeOp 0x00103c00))
    (hNoDw : findDecodedWrite task.writes regDwGroups = none)
    (hNoCmp : findDecodedWrite task.writes regCmpFlags = none)
    (hNoSB : findDecodedWrite task.writes regScalarBias = none)
    (hKern0 : resolveBasePair info task.writes regKernelBaseLo regKernelBaseHi "kernelBaseLo" "kernelBaseHi" s!"task {task.taskIndex}" =
      .ok (8, .kernel (hzSect "__KERN_0" "__KERN" 0x30000 0x80000), 0, 0x100))
    (hTidSmall : task.taskIndex = 0 ∨ task.taskIndex = 1)
    (hS1Bad : (findDecodedWrite task.writes (regChunkSlot 1) = some (mkW (regChunkSlot 1) (hzChunkSlotWord task.taskIndex false)) ∧
               findDecodedWrite task.writes (regChunkSize 1) = some (mkW (regChunkSize 1) 0x40)) ∨
              (task.taskIndex = 1 ∧ findDecodedWrite task.writes (regChunkSlot 1) = none))
    (hVer : verifyConvTaskMulti taskCount hasPriorNe false info task none = .ok fp) : False := by
  unfold verifyConvTaskMulti at hVer
  rw [hTgt] at hVer
  obtain ⟨⟨tid, ene, _, _⟩, ⟨⟩, dims, cfg, hHdr, _, hDims, hCfg, hV1⟩ := ProofHelpers.except_bind_4 hVer
  rw [hHdr0] at hHdr; cases hHdr
  rw [hDims0] at hDims; cases hDims
  rw [hCfg0] at hCfg; cases hCfg
  obtain ⟨neCtrl, hCtrl, hV3⟩ := ex_bind (ex_ite1_p (ex_ite1 hV1))
  dsimp only at hCtrl
  rw [hCtrl0] at hCtrl; cases hCtrl
  obtain ⟨⟨_, _, _⟩, _, hV4⟩ := ex_bind (ex_ite1 hV3)
  obtain ⟨_, _, hV5⟩ := ex_bind hV4
  obtain ⟨_, _, hV6⟩ := ex_bind hV5
  obtain ⟨wNC, wK, wW, sp, dK, hZP, hNC, hWK, hWW, hSp, hDK, hZP', hV7⟩ := ProofHelpers.except_bind_6 hV6
  rw [hNeCfg0] at hNC; cases hNC
  obtain ⟨h17F, hH17, hV8⟩ := ex_bind hV7
  have hWK0 : decodeFieldChecked neCfgQuantLayout (neCfgValue .h17) "wKind" = .ok wKindFp16 := rfl
  have hWW0 : decodeFieldChecked neCfgQuantLayout (neCfgValue .h17) "wWidth" = .ok 8 := rfl
  have hSp0 : decodeFieldChecked neCfgQuantLayout (neCfgValue .h17) "sparse" = .ok 0 := rfl
  have hDK0 : decodeFieldChecked neCfgQuantLayout (neCfgValue .h17) "dynKern" = .ok 0 := rfl
  have hZP0 : decodeFieldChecked neCfgQuantLayout (neCfgValue .h17) "hasZP" = .ok 0 := rfl
  have hH170 : decodeFieldChecked neCfgQuantLayout (neCfgValue .h17) "h17Flag" = .ok 1 := rfl
  dsimp only [mkW] at hWK hWW hSp hDK hZP' hH17
  rw [hWK0] at hWK; cases hWK; rw [hWW0] at hWW; cases hWW; rw [hSp0] at hSp; cases hSp
  rw [hDK0] at hDK; cases hDK; rw [hZP0] at hZP'; cases hZP'; rw [hH170] at hH17; cases hH17
  have hV9 := ex_ite1 (ex_ite1 (ex_ite1 (ex_ite1 hV8)))
  dsimp -zeta only at hV9
  rw [ite_eq_left (by decide)] at hV9
  have hV10 := ex_ite1 hV9
  obtain ⟨wOpE, epB, hOpE, hEpB, hV11⟩ := ProofHelpers.except_bind_2 hV10
  rw [hNeOp0] at hOpE; cases hOpE
  have hEp0 : decodeFieldChecked neOpQuantLayout 0x00103c00 "edgePad" = .ok 0 := rfl
  dsimp only [mkW] at hEpB
  rw [hEp0] at hEpB; cases hEpB
  have hV12 := ex_ite1 (ex_ite1 hV11)
  rw [ite_eq_left (by decide)] at hV12
  have hV13 := ex_ite1 (ex_ite1 (ex_ite1 hV12))
  change (if (findDecodedWrite task.writes regDwGroups).isSome = true then _ else _) = Except.ok fp at hV13
  rw [hNoDw] at hV13
  have hV14 := ex_ite1_p (ex_ite1_p (ex_ite1 hV13))
  obtain ⟨isDw, hDwP, hV15⟩ := ex_bind hV14
  cases hDwP
  obtain ⟨⟨⟩, _, hV16⟩ := ex_bind hV15
  have hV17 := ex_ite1 hV16
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)] at hV17
  have hV18 := ex_ite1 hV17
  obtain ⟨_, _, ⟨⟩, _, _, _, hV19⟩ := ProofHelpers.except_bind_3 hV18
  obtain ⟨⟨⟩, wOp, bik, uns, pls, rl, _, hOp2, hBik, hUns, hPls, hRl, hV20⟩ := ProofHelpers.except_bind_6 hV19
  rw [hNeOp0] at hOp2; cases hOp2
  obtain ⟨lutB, b20B, hLut, hB20, hV21⟩ := ProofHelpers.except_bind_2 hV20
  have hBik0 : decodeFieldChecked neOpQuantLayout 0x00103c00 "biasInKernel" = .ok 0 := rfl
  have hUns0 : decodeFieldChecked neOpQuantLayout 0x00103c00 "unscaled" = .ok neOpUnscaledBits := rfl
  have hPls0 : decodeFieldChecked neOpQuantLayout 0x00103c00 "perLaneScale" = .ok 0 := rfl
  have hRl0 : decodeFieldChecked neOpQuantLayout 0x00103c00 "relu" = .ok 0 := rfl
  have hLut0 : decodeFieldChecked neOpQuantLayout 0x00103c00 "lut" = .ok 0 := rfl
  have hB200 : decodeFieldChecked neOpQuantLayout 0x00103c00 "base20" = .ok 1 := rfl
  dsimp only [mkW] at hBik hUns hPls hRl hLut hB20
  rw [hBik0] at hBik; cases hBik; rw [hUns0] at hUns; cases hUns; rw [hPls0] at hPls; cases hPls
  rw [hRl0] at hRl; cases hRl; rw [hLut0] at hLut; cases hLut; rw [hB200] at hB20; cases hB20
  have hV22 := ex_ite1 (ex_ite1 hV21)
  rw [ite_eq_right (by decide)] at hV22
  change (if (findDecodedWrite task.writes regCmpFlags).isSome = true then _ else _) = Except.ok fp at hV22
  rw [hNoCmp] at hV22
  have hV23 := ex_ite1 hV22
  rw [ite_eq_left (by decide)] at hV23
  have hV24 := ex_ite1 (ex_ite1 (ex_ite1 hV23))
  dsimp -zeta only at hV24
  extract_lets -underBinder +onlyGivenNames scalarBiasMode jpSB at hV24
  rw [ite_eq_left (by decide), ite_eq_right (by decide)] at hV24
  change (if (findDecodedWrite task.writes regScalarBias).isSome = true then _ else _) = Except.ok fp at hV24
  rw [hNoSB] at hV24
  have hV25 := ex_ite1 hV24
  dsimp -zeta only [jpSB] at hV25
  obtain ⟨_, _, _, _, _, _, hV26⟩ := ProofHelpers.except_bind_3 hV25
  extract_lets -underBinder +onlyGivenNames jpSc at hV26
  rw [ite_eq_left (by decide)] at hV26
  have hV27 := ex_ite1 hV26
  rw [ite_eq_left (by decide)] at hV27
  have hV28 := ex_ite1 hV27
  dsimp -zeta only [jpSc] at hV28
  obtain ⟨⟨kSlot, kTgt, kOff, kLo⟩, hKern, hV29⟩ := ex_bind hV28
  rw [hKern0] at hKern; cases hKern
  dsimp -zeta only at hV29
  obtain ⟨_, hKSecP, hV29'⟩ := ex_bind hV29; cases hKSecP
  have hV30 := ex_ite1 (ex_ite1 (ex_ite1 hV29'))
  obtain ⟨expMap, _, hV31⟩ := ex_bind hV30
  obtain ⟨_, hLoop, _⟩ := ex_bind hV31
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hLoop
  change forIn (m := Except String) (0 :: 1 :: List.range' 2 14) _ _ = Except.ok _ at hLoop
  rw [List.forIn_cons] at hLoop
  obtain ⟨st0, hSt0, hRest⟩ := ex_bind hLoop
  cases st0 with
  | done a =>
    -- Every branch of the `for s in [:16]` loop body ends in `ForInStep.yield` (never `.done`).
    dsimp -zeta only at hSt0
    extract_lets -underBinder +onlyGivenNames d0 s0 a0 s0' p0 l0 sw0 ow0 sz0 eb0 jp0 at hSt0
    have hYield : ∀ se, jp0 se ≠ .ok (.done a) := by
      intro se hJ
      dsimp -zeta only [jp0] at hJ
      have hJ1 := ex_ite1 hJ
      dsimp -zeta only at hJ1
      cases se with
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at hJ1
        have hJ2 := ex_ite1 hJ1
        dsimp -zeta only at hJ2
        cases hEb : eb0.isSome with
        | true => rw [hEb, ite_eq_left rfl] at hJ2; cases hJ2
        | false => rw [hEb, ite_eq_right Bool.false_ne_true] at hJ2; cases hJ2
      | true =>
        rw [ite_eq_left rfl] at hJ1
        cases hOw : ow0 with
        | none => rw [hOw] at hJ1; cases hJ1
        | some ow =>
          rw [hOw] at hJ1
          cases hSz : sz0 with
          | none => rw [hSz] at hJ1; cases hJ1
          | some szw =>
            rw [hSz] at hJ1
            cases hEb : eb0 with
            | none => rw [hEb] at hJ1; cases hJ1
            | some blocks =>
              rw [hEb] at hJ1
              have hJ2a := ex_ite1 hJ1; dsimp -zeta only at hJ2a
              have hJ2b := ex_ite1 hJ2a; dsimp -zeta only at hJ2b
              have hJ2c := ex_ite1_p hJ2b; dsimp -zeta only at hJ2c
              have hJ2 := ex_ite1_p hJ2c; dsimp -zeta only at hJ2
              extract_lets -underBinder +onlyGivenNames jpLut at hJ2
              have hJ3 : jpLut () = .ok (.done a) := by
                rw [ite_eq_right (by decide)] at hJ2
                have hJ2x := ex_ite1 hJ2; dsimp -zeta only at hJ2x
                rw [ite_eq_right (by decide)] at hJ2x
                dsimp -zeta only at hJ2x
                rw [ite_eq_left (by decide)] at hJ2x
                exact ex_ite1 hJ2x
              dsimp -zeta only [jpLut] at hJ3
              rw [ite_eq_right (by decide)] at hJ3
              dsimp -zeta only at hJ3
              rw [ite_eq_right (by decide)] at hJ3
              cases hJ3
    cases hSw : sw0 with
    | none =>
      rw [hSw] at hSt0
      have hA := ex_ite1 hSt0
      obtain ⟨se, _, hB⟩ := ex_bind hA
      exact hYield se hB
    | some sw =>
      rw [hSw] at hSt0
      obtain ⟨_, _, _, _, _, _, hA⟩ := ProofHelpers.except_bind_3 hSt0
      have hB := ex_ite1 (ex_ite1 hA)
      obtain ⟨se, _, hC⟩ := ex_bind hB
      exact hYield se hC
  | yield st1 =>
    dsimp -zeta only at hRest
    rw [List.forIn_cons] at hRest
    obtain ⟨r1, hSt1, _⟩ := ex_bind hRest
    rcases hS1Bad with ⟨hS1S, hS1Sz⟩ | ⟨hT1, hS1None⟩
    · rw [hS1S] at hSt1
      obtain ⟨en, on20, slotTask, hEn, hOn, hSt, hA⟩ := ProofHelpers.except_bind_3 hSt1
      have hEn0 : en = 0 := by
        rcases hTidSmall with hT | hT <;>
          (rw [hT] at hEn; dsimp only [hzChunkSlotWord, mkW] at hEn;
           exact Except.ok.inj (hEn.symm.trans (by rfl)))
      have hB := ex_ite1 (ex_ite1 hA)
      obtain ⟨se, hSeP, hC⟩ := ex_bind hB; cases hSeP
      rw [hEn0, hS1Sz] at hC
      have hBad := (ex_ite hC).1
      cases hBad
    · rw [hS1None, hT1] at hSt1
      have hBad := (ex_ite hSt1).1
      cases hBad

theorem hangKslot_rejected :
    isError (verifyConvTaskMulti 1 false false hangOcg1x1Info hangKslotDisabledWitness none) = true ∧
    isError (verifyConvTaskMulti 2 true false hangOcg1x1Info hangKslotCarryOverWitness none) = true := by
  constructor
  · refine isError_of_ne_ok fun fp hVer =>
      hzConvChunkSlot1_ne_ok (info := hangOcg1x1Info) (task := hangKslotDisabledWitness)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hzResolveKernOk .h17 16 4 16 16 4 16 #[0x100] hangKslotDisabledWitness.writes s!"task {0}" rfl rfl)
        (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩) hVer
  · refine isError_of_ne_ok fun fp hVer =>
      hzConvChunkSlot1_ne_ok (info := hangOcg1x1Info) (task := hangKslotCarryOverWitness)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hzResolveKernOk .h17 16 4 16 16 4 16 #[0x100] hangKslotCarryOverWitness.writes s!"task {1}" rfl rfl)
        (Or.inr rfl) (Or.inr ⟨rfl, rfl⟩) hVer

-- ============================================================================
-- Class 5: `wrongDL` (`[DL]` PE direct DRAM multi-strip write with `k = 4`, `W = 32 > 16`)
-- ============================================================================

def wrongDLInfo : HwxInfo := hzInfo .h17 1 1 32 1 1 32
def wrongDLControl : DecodedTask := mkValidPeTask .h17 1 1 32 4 false
def wrongDLWitness : DecodedTask := patchW wrongDLControl regResCfg 0x0050017a

theorem wrongDL_control_resCfg_accepted :
    vDecodeResPortCfg 0x00500172 true true "task 0 (PE)" = .ok (false, false, 1) ∧
    vDecodeResPortCfg 0x0050017a true true "task 0 (PE)" = .ok (false, true, 1) := by
  exact ⟨rfl, rfl⟩

theorem wrongDL_rejected :
    isError (verifyPeTaskMulti 1 false false wrongDLInfo wrongDLWitness) = true := by
  refine isError_of_ne_ok fun fp hVer => ?_
  have hPe0 : vDecodePeCtrl wrongDLWitness.writes #[peCommonOneSrcValue, peCommonTwoSrcValue] s!"task {wrongDLWitness.taskIndex} (PE)" = .ok (peCommonOneSrcValue, 4, 0) :=
    vDecodePeCtrl_oneSrc_ok rfl rfl rfl rfl rfl
  obtain ⟨dims, _, _, wR, resIsL2, direct, _, _, _, _, hDims, _, _, hRW, hRCfg, _, hDL, _⟩ :=
    verifyPe_extract_1src hPe0 hVer
  rw [show wrongDLWitness.taskIndex = 0 from rfl] at hRCfg
  have hDims0 : vDecodeCommonDims wrongDLWitness.writes = .ok { win := 32, hin := 1, cin := 1, wout := 32, hout := 1, cout := 1, th := 1 } := rfl
  rw [hDims0] at hDims; cases hDims
  have hRW0 : requireDecodedWrite wrongDLWitness.writes regResCfg "resCfg" = .ok (mkW regResCfg 0x0050017a) := rfl
  rw [hRW0] at hRW; cases hRW
  have hRC0 : vDecodeResPortCfg 0x0050017a true true s!"task {0} (PE)" = .ok (false, true, 1) := rfl
  dsimp only [mkW] at hRCfg
  rw [show (0 == 0) = true from rfl, show (0 + 1 == 1) = true from rfl, hRC0] at hRCfg; cases hRCfg
  cases hDL

-- ============================================================================
-- Class 6: `wrongDR` (`[DR]` NE direct multi-round `F=4, OCG=3, Cout=213, P=3` guard)
-- ============================================================================

def wrongDRInfo : HwxInfo := hzInfo .h17 4 6 16 213 4 14 #[0x100]
def wrongDRControl : DecodedTask := mkValidConvTask .h17 0 true true 4 213 6 16 3 3 4 0 0 3
def wrongDRWitness : DecodedTask := patchW wrongDRControl regResCfg 0x0050037a

theorem wrongDR_control_accepted :
    vCheckNeDirectMultiRound false true 4 3 213 1 "task 0" = .ok () ∧
    vCheckNeDirectMultiRound false true 4 3 213 2 "task 0" = .ok () := by
  exact ⟨rfl, rfl⟩

theorem wrongDR_rejected :
    isError (vCheckNeDirectMultiRound false true 4 3 213 3 "task 0") = true ∧
    isError (verifyConvTaskMulti 1 false false wrongDRInfo wrongDRWitness none) = true := by
  refine ⟨rfl, isError_of_ne_ok fun fp hVer => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, ports, _, _, _, _, hPorts⟩ := verifyConv_extract_ctrl_ports hVer
  rw [show wrongDRWitness.taskIndex = 0 from rfl, show (0 == 0) = true from rfl, show (0 + 1 == 1) = true from rfl] at hPorts
  have hErr : isError (vDecodeStdPortCfgs wrongDRWitness.writes true true false false "NE conv" s!"task {0}") = true := rfl
  rw [hPorts] at hErr; cases hErr

-- ============================================================================
-- Class 7: `stagingPos` (within-task `src1Stage` overlapping `resStage` / `resL2`)
-- ============================================================================

def stagingPosResStageControl : DecodedTask := hangWuControl
def stagingPosResStageWitness : DecodedTask := patchW stagingPosResStageControl regResBase 0x0

def stagingPosResL2Control : DecodedTask :=
  mkValidConvTask .h17 0 true false 16 16 4 16 1 1 4 0 0 0 (resIsL2 := true) (resBase := 0x10000)
def stagingPosResL2Witness : DecodedTask := patchW stagingPosResL2Control regResBase 0x0

theorem stagingPos_rejected :
    isError (verifyConvTaskMulti 1 false false hangWuBaseInfo stagingPosResStageWitness none) = true ∧
    isError (verifyConvTaskMulti 2 false false hangWuBaseInfo stagingPosResL2Witness none) = true := by
  constructor
  · refine isError_of_ne_ok fun fp hVer => ?_
    obtain ⟨_, _, _, _, dims, cfg, neCtrl, src1Cfg, resIsL2, direct, _, _, s1Acc, rAcc, hHdr, hDims, hCfg, hCtrl, hPorts, hL2⟩ :=
      verifyConv_extract_l2Check_1x1 rfl hVer
    rw [show stagingPosResStageWitness.taskIndex = 0 from rfl] at hHdr hCtrl hPorts hL2
    rw [show (0 == 0) = true from rfl, show (0 + 1 == 1) = true from rfl] at hPorts
    have hHdr0 : vVerifyTaskHeader .h17 stagingPosResStageWitness 1 false false false s!"task {0}" = .ok (0, 5, 0, none) := rfl
    have hDims0 : vDecodeCommonDims stagingPosResStageWitness.writes = .ok { win := 16, hin := 4, cin := 16, wout := 16, hout := 4, cout := 16, th := 4 } := rfl
    have hCfg0 : vDecodeConvCfg stagingPosResStageWitness.writes = .ok { kw := 1, kh := 1, sx := 1, sy := 1, pl := 0, pt := 0, hx := 1, vy := 1, raw := 0x5000a041 } := rfl
    rw [hHdr0] at hHdr; cases hHdr; rw [hDims0] at hDims; cases hDims; rw [hCfg0] at hCfg; cases hCfg
    have hCtrl0 : vDecodeNeCtrl .h17 stagingPosResStageWitness.writes 4 4 true none s!"task {0}" =
        .ok { shPref := 0, shMin := 0, shMax := 0, f := 4, wide3x3 := 0, ocg := 0, fat := 0, wu := 0, stripW := 128 } := rfl
    rw [hCtrl0] at hCtrl; cases hCtrl
    have hPorts0 : vDecodeStdPortCfgs stagingPosResStageWitness.writes true true false false "NE conv" s!"task {0}" =
        .ok ({ isL2 := false, waitNe5 := false, waitPe22 := false, handoffNe := false, handoffPe := false }, false, true, 1) := rfl
    rw [hPorts0] at hPorts; cases hPorts
    obtain ⟨_, hS1L2, hRL2, hChkL2⟩ := hL2 rfl rfl rfl rfl rfl rfl
    have hS1L2_0 : vVerifySrc1L2Port stagingPosResStageWitness.writes false false false 16 4 16
        (vChs 1 1 1 1 16 0 128) (16 * vChs 1 1 1 1 16 0 128) (16 * vChs 1 1 1 1 16 0 128)
        (vInRows 1 1 4 1 1 0 4 4) "L2-resident src1" s!"task {0}" (stgChsDetail := "(srcPx, 64B DMA line floor)") =
        .ok { lo := 0, hi := 2048, isWrite := true, role := .src1Stage } := rfl
    have hRL2_0 : vVerifyResL2Port stagingPosResStageWitness.writes false true (vIsDirect .h17 0 0 16) false false false
        16 4 16 16 (vDchs 16 128) (vNeDirectResBytes 4 0 0 0) 4 "L2-resident res" s!"task {0}" =
        .ok { lo := 0, hi := 8192, isWrite := true, role := .resStage } := rfl
    rw [hS1L2_0] at hS1L2; cases hS1L2; rw [hRL2_0] at hRL2; cases hRL2
    have hErr : isError (vCheckTaskL2Accesses #[{ lo := 0, hi := 2048, isWrite := true, role := .src1Stage },
        { lo := 0, hi := 8192, isWrite := true, role := .resStage }] s!"task {0}") = true := by
      unfold vCheckTaskL2Accesses; simp [Std.Legacy.Range.forIn_eq_forIn_range', List.range']; rfl
    rw [hChkL2] at hErr; cases hErr
  · refine isError_of_ne_ok fun fp hVer => ?_
    obtain ⟨_, _, _, _, dims, cfg, neCtrl, src1Cfg, resIsL2, direct, _, _, s1Acc, rAcc, hHdr, hDims, hCfg, hCtrl, hPorts, hL2⟩ :=
      verifyConv_extract_l2Check_1x1 rfl hVer
    rw [show stagingPosResL2Witness.taskIndex = 0 from rfl] at hHdr hCtrl hPorts hL2
    rw [show (0 == 0) = true from rfl, show (0 + 1 == 2) = false from rfl] at hPorts
    have hHdr0 : vVerifyTaskHeader .h17 stagingPosResL2Witness 2 false false false s!"task {0}" = .ok (0, 5, 2, none) := rfl
    have hDims0 : vDecodeCommonDims stagingPosResL2Witness.writes = .ok { win := 16, hin := 4, cin := 16, wout := 16, hout := 4, cout := 16, th := 4 } := rfl
    have hCfg0 : vDecodeConvCfg stagingPosResL2Witness.writes = .ok { kw := 1, kh := 1, sx := 1, sy := 1, pl := 0, pt := 0, hx := 1, vy := 1, raw := 0x5000a041 } := rfl
    rw [hHdr0] at hHdr; cases hHdr; rw [hDims0] at hDims; cases hDims; rw [hCfg0] at hCfg; cases hCfg
    have hCtrl0 : vDecodeNeCtrl .h17 stagingPosResL2Witness.writes 4 4 true none s!"task {0}" =
        .ok { shPref := 0, shMin := 0, shMax := 0, f := 4, wide3x3 := 0, ocg := 0, fat := 0, wu := 0, stripW := 128 } := rfl
    rw [hCtrl0] at hCtrl; cases hCtrl
    have hPorts0 : vDecodeStdPortCfgs stagingPosResL2Witness.writes true false false false "NE conv" s!"task {0}" =
        .ok ({ isL2 := false, waitNe5 := false, waitPe22 := false, handoffNe := false, handoffPe := false }, true, false, 1) := rfl
    rw [hPorts0] at hPorts; cases hPorts
    obtain ⟨_, hS1L2, hRL2, hChkL2⟩ := hL2 rfl rfl rfl rfl rfl rfl
    have hS1L2_0 : vVerifySrc1L2Port stagingPosResL2Witness.writes false false false 16 4 16
        (vChs 1 1 1 1 16 0 128) (16 * vChs 1 1 1 1 16 0 128) (16 * vChs 1 1 1 1 16 0 128)
        (vInRows 1 1 4 1 1 0 4 4) "L2-resident src1" s!"task {0}" (stgChsDetail := "(srcPx, 64B DMA line floor)") =
        .ok { lo := 0, hi := 2048, isWrite := true, role := .src1Stage } := rfl
    have hRL2_0 : vVerifyResL2Port stagingPosResL2Witness.writes true false (vIsDirect .h17 0 0 16) false false false
        16 4 16 16 (vDchs 16 128) (vNeDirectResBytes 4 0 0 0) 4 "L2-resident res" s!"task {0}" =
        .ok { lo := 0, hi := 2048, isWrite := true, role := .resL2 } := by
      unfold vVerifyResL2Port vCheckOmitted; rw [← Array.forIn_toList]; rfl
    rw [hS1L2_0] at hS1L2; cases hS1L2; rw [hRL2_0] at hRL2; cases hRL2
    have hErr : isError (vCheckTaskL2Accesses #[{ lo := 0, hi := 2048, isWrite := true, role := .src1Stage },
        { lo := 0, hi := 2048, isWrite := true, role := .resL2 }] s!"task {0}") = true := by
      unfold vCheckTaskL2Accesses; simp [Std.Legacy.Range.forIn_eq_forIn_range', List.range']; rfl
    rw [hChkL2] at hErr; cases hErr

-- ============================================================================
-- Class 8: `war5104` (unmodelled `0x5104` register + unordered DRAM WAR without bit 5/22)
-- ============================================================================

def war5104RegWitness : DecodedTask := addW hang4114Control (mkW regResDmaWarWait 0)

def mkWar5104Footprints (hasWaitPe22 : Bool) : Array VerifiedTaskFootprint := #[
  { taskIndex := 0, kind := .neConv, engine := .ne, isNeCompute := true
    l2Accesses := #[]
    dramAccesses := #[{ resource := .scratch, lo := 0, hi := 1024, isWrite := true,
                        port := .resDma, coverage := .dense 0 1024 }]
    sync := {} },
  { taskIndex := 1, kind := .peOp, engine := .pe, isNeCompute := false
    l2Accesses := #[]
    dramAccesses := #[
      { resource := .scratch, lo := 0, hi := 1024, isWrite := false, port := .src1Dma },
      { resource := .scratch, lo := 1024, hi := 2048, isWrite := true,
        port := .resDma, coverage := .dense 1024 2048 }
    ]
    sync := { src1WaitNe5 := true, src1DepKind := 2, src1DepDist := 0, hasSrc1Dma := true } },
  { taskIndex := 2, kind := .neConv, engine := .ne, isNeCompute := true
    l2Accesses := #[]
    dramAccesses := #[
      { resource := .scratch, lo := 1024, hi := 2048, isWrite := false, port := .src1Dma },
      { resource := .scratch, lo := 0, hi := 1024, isWrite := true,
        port := .resDma, coverage := .dense 0 1024 }
    ]
    sync := { src1WaitNe5 := true, src1WaitPe22 := hasWaitPe22, src1DepKind := 2, src1DepDist := 0, hasSrc1Dma := true } }
]

private theorem war5104_l2_ok (w : Bool) : verifyL2LiveIntegrity (mkWar5104Footprints w) = .ok () := by
  unfold verifyL2LiveIntegrity
  simp [mkWar5104Footprints, Std.Legacy.Range.forIn_eq_forIn_range', List.range']; rfl

theorem war5104_control_accepted :
    verifyProgramHazards (mkWar5104Footprints true) .h16 = .ok () ∧
    verifyProgramHazards (mkWar5104Footprints true) .h17 = .ok () := by
  have hHb01 : reachB (buildHBReachTables (mkWar5104Footprints true)).1 0 1 = true :=
    reachB_hb_of_step (by decide) rfl
  have hHb12 : reachB (buildHBReachTables (mkWar5104Footprints true)).1 1 2 = true :=
    reachB_hb_of_step (by decide) rfl
  have hHb02 : reachB (buildHBReachTables (mkWar5104Footprints true)).1 0 2 = true :=
    reachB_hb_of_step2 (b := 1) (by decide) rfl rfl
  have hBoth : ∀ tgt, verifyProgramHazards (mkWar5104Footprints true) tgt = .ok () := fun tgt => by
    unfold verifyProgramHazards; dsimp only
    rw [bind_ok_eq (war5104_l2_ok true)]
    have hPair : verifyPairwiseHazards (mkWar5104Footprints true)
        (buildHBReachTables (mkWar5104Footprints true)).1
        (buildHBReachTables (mkWar5104Footprints true)).2
        (vLatestEngArrays (mkWar5104Footprints true)).1
        (vLatestEngArrays (mkWar5104Footprints true)).2 tgt = .ok () := by
      unfold verifyPairwiseHazards
      apply checkRange_eq_ok; intro i hi1 hi2
      have hi : i = 1 ∨ i = 2 := by simp [mkWar5104Footprints] at hi2; omega
      rcases hi with rfl | rfl
      · apply checkRange_eq_ok; intro k _ hk1
        have hk : k = 0 := by omega
        subst hk; dsimp only
        rw [bind_ok_eq (checkRange_eq_ok fun _ _ h => by simp [mkWar5104Footprints] at h)]
        apply checkRange_eq_ok; intro ia _ hia
        have hia0 : ia = 0 := by simp [mkWar5104Footprints] at hia; omega
        subst hia0
        apply checkRange_eq_ok; intro ib _ hib
        have hib' : ib = 0 ∨ ib = 1 := by simp [mkWar5104Footprints] at hib; omega
        rcases hib' with rfl | rfl
        · have hO : vDramPairOrdered (mkWar5104Footprints true) (buildHBReachTables (mkWar5104Footprints true)).1
              (vLatestEngArrays (mkWar5104Footprints true)).2[1]! 0 1
              (mkWar5104Footprints true)[0]!.dramAccesses[0]! (mkWar5104Footprints true)[1]!.dramAccesses[0]! tgt = true := by
            unfold vDramPairOrdered; dsimp only; rw [hHb01]; cases tgt <;> rfl
          rw [hO]; rfl
        · rfl
      · apply checkRange_eq_ok; intro k _ hk2
        have hk : k = 0 ∨ k = 1 := by omega
        rcases hk with rfl | rfl
        · dsimp only
          rw [bind_ok_eq (checkRange_eq_ok fun _ _ h => by simp [mkWar5104Footprints] at h)]
          apply checkRange_eq_ok; intro ia _ hia
          have hia0 : ia = 0 := by simp [mkWar5104Footprints] at hia; omega
          subst hia0
          apply checkRange_eq_ok; intro ib _ hib
          have hib' : ib = 0 ∨ ib = 1 := by simp [mkWar5104Footprints] at hib; omega
          rcases hib' with rfl | rfl
          · rfl
          · have hO : vDramPairOrdered (mkWar5104Footprints true) (buildHBReachTables (mkWar5104Footprints true)).1
                (vLatestEngArrays (mkWar5104Footprints true)).2[2]! 0 2
                (mkWar5104Footprints true)[0]!.dramAccesses[0]! (mkWar5104Footprints true)[2]!.dramAccesses[1]! tgt = true := by
              unfold vDramPairOrdered; dsimp only; rw [hHb02]; cases tgt <;> rfl
            rw [hO]; rfl
        · dsimp only
          rw [bind_ok_eq (checkRange_eq_ok fun _ _ h => by simp [mkWar5104Footprints] at h)]
          apply checkRange_eq_ok; intro ia _ hia
          have hia' : ia = 0 ∨ ia = 1 := by simp [mkWar5104Footprints] at hia; omega
          rcases hia' with rfl | rfl
          · apply checkRange_eq_ok; intro ib _ hib
            have hib' : ib = 0 ∨ ib = 1 := by simp [mkWar5104Footprints] at hib; omega
            rcases hib' with rfl | rfl
            · rfl
            · have hO : vDramPairOrdered (mkWar5104Footprints true) (buildHBReachTables (mkWar5104Footprints true)).1
                  (vLatestEngArrays (mkWar5104Footprints true)).2[2]! 1 2
                  (mkWar5104Footprints true)[1]!.dramAccesses[0]! (mkWar5104Footprints true)[2]!.dramAccesses[1]! tgt = true := by
                unfold vDramPairOrdered; dsimp only; rw [hHb12]; cases tgt <;> rfl
              rw [hO]; rfl
          · apply checkRange_eq_ok; intro ib _ hib
            have hib' : ib = 0 ∨ ib = 1 := by simp [mkWar5104Footprints] at hib; omega
            rcases hib' with rfl | rfl
            · have hO : vDramPairOrdered (mkWar5104Footprints true) (buildHBReachTables (mkWar5104Footprints true)).1
                  (vLatestEngArrays (mkWar5104Footprints true)).2[2]! 1 2
                  (mkWar5104Footprints true)[1]!.dramAccesses[1]! (mkWar5104Footprints true)[2]!.dramAccesses[0]! tgt = true := by
                unfold vDramPairOrdered; dsimp only; rw [hHb12]; cases tgt <;> rfl
              rw [hO]; rfl
            · rfl
    rw [bind_ok_eq hPair]
    have hScr : verifyScratchReadIntegrity (mkWar5104Footprints true) = .ok () := by
      unfold verifyScratchReadIntegrity
      apply checkRange_eq_ok; intro i _ hi
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by simp [mkWar5104Footprints] at hi; omega
      rcases hi' with rfl | rfl | rfl
      · apply checkRange_eq_ok; intro ib _ hib
        have hib0 : ib = 0 := by simp [mkWar5104Footprints] at hib; omega
        subst hib0; rfl
      · apply checkRange_eq_ok; intro ib _ hib
        have hib' : ib = 0 ∨ ib = 1 := by simp [mkWar5104Footprints] at hib; omega
        rcases hib' with rfl | rfl
        · have hCol : collectPriorScratchWriters (mkWar5104Footprints true)
              (mkWar5104Footprints true)[1]!.dramAccesses[0]! 0 1 #[] =
              #[(0, { resource := .scratch, lo := 0, hi := 1024, isWrite := true, port := .resDma, coverage := .dense 0 1024 })] := by
            rw [collectPriorScratchWriters]; rw [dite_eq_left (by decide)]
            rw [collectTaskScratchWriters]; rw [dite_eq_left (by decide)]
            rw [collectTaskScratchWriters]; rw [dite_eq_right (by decide)]
            rw [collectPriorScratchWriters]; rw [dite_eq_right (by decide)]; rfl
          dsimp only; rw [hCol]
          have hCov : intervalsCover (effectiveCoveredIntervals [.dense 0 1024]) 0 1024 = true := by decide
          rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
              ite_eq_right (by decide)]
          change (if (!intervalsCover (effectiveCoveredIntervals [.dense 0 1024]) 0 1024) = true then _ else _) = Except.ok ()
          rw [hCov, ite_eq_right (by decide), ite_eq_right (by decide)]
          refine (bind_ok_eq (checkRange_eq_ok fun idx _ hidx => by have h0 : idx = 0 := (by simpa using hidx); subst h0; rfl)).trans ?_
          simp [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
        · rfl
      · apply checkRange_eq_ok; intro ib _ hib
        have hib' : ib = 0 ∨ ib = 1 := by simp [mkWar5104Footprints] at hib; omega
        rcases hib' with rfl | rfl
        · have hCol : collectPriorScratchWriters (mkWar5104Footprints true)
              (mkWar5104Footprints true)[2]!.dramAccesses[0]! 0 2 #[] =
              #[(1, { resource := .scratch, lo := 1024, hi := 2048, isWrite := true, port := .resDma, coverage := .dense 1024 2048 })] := by
            rw [collectPriorScratchWriters]; rw [dite_eq_left (by decide)]
            rw [collectTaskScratchWriters]; rw [dite_eq_left (by decide)]
            rw [collectTaskScratchWriters]; rw [dite_eq_right (by decide)]
            rw [collectPriorScratchWriters]; rw [dite_eq_left (by decide)]
            rw [collectTaskScratchWriters]; rw [dite_eq_left (by decide)]
            rw [collectTaskScratchWriters]; rw [dite_eq_left (by decide)]
            rw [collectTaskScratchWriters]; rw [dite_eq_right (by decide)]
            rw [collectPriorScratchWriters]; rw [dite_eq_right (by decide)]; rfl
          dsimp only; rw [hCol]
          have hCov : intervalsCover (effectiveCoveredIntervals [.dense 1024 2048]) 1024 2048 = true := by decide
          rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
              ite_eq_right (by decide)]
          change (if (!intervalsCover (effectiveCoveredIntervals [.dense 1024 2048]) 1024 2048) = true then _ else _) = Except.ok ()
          rw [hCov, ite_eq_right (by decide), ite_eq_right (by decide)]
          refine (bind_ok_eq (checkRange_eq_ok fun idx _ hidx => by have h0 : idx = 0 := (by simpa using hidx); subst h0; rfl)).trans ?_
          simp [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
        · rfl
    rw [bind_ok_eq hScr]
    have hIntra : verifyIntraTaskScratch (mkWar5104Footprints true) = .ok () := by
      unfold verifyIntraTaskScratch
      apply checkRange_eq_ok; intro i _ hi
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by simp [mkWar5104Footprints] at hi; omega
      rcases hi' with rfl | rfl | rfl
      · apply checkRange_eq_ok; intro i1 _ hi1
        apply checkRange_eq_ok; intro i2 h12 hi2; simp [mkWar5104Footprints] at hi1 hi2; omega
      · apply checkRange_eq_ok; intro i1 _ hi1
        apply checkRange_eq_ok; intro i2 h12 hi2
        have h10 : i1 = 0 := by simp [mkWar5104Footprints] at hi1 hi2; omega
        have h21 : i2 = 1 := by simp [mkWar5104Footprints] at hi2; omega
        subst h10 h21; rfl
      · apply checkRange_eq_ok; intro i1 _ hi1
        apply checkRange_eq_ok; intro i2 h12 hi2
        have h10 : i1 = 0 := by simp [mkWar5104Footprints] at hi1 hi2; omega
        have h21 : i2 = 1 := by simp [mkWar5104Footprints] at hi2; omega
        subst h10 h21; rfl
    rw [bind_ok_eq hIntra]
    unfold verifyNeMatmulKeepLive
    apply checkRange_eq_ok; intro i _ hi
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by simp [mkWar5104Footprints] at hi; omega
    rcases hi' with rfl | rfl | rfl <;> rfl
  exact ⟨hBoth .h16, hBoth .h17⟩

theorem war5104_rejected :
    isError (verifyPeTaskMulti 1 false false hang4114Info war5104RegWitness) = true ∧
    isError (verifyProgramHazards (mkWar5104Footprints false) .h16) = true ∧
    isError (verifyProgramHazards (mkWar5104Footprints false) .h17) = true := by
  have hReg : isError (verifyPeTaskMulti 1 false false hang4114Info war5104RegWitness) = true := by
    refine isError_of_ne_ok fun fp hVer => ?_
    have hPe0 : vDecodePeCtrl war5104RegWitness.writes #[peCommonOneSrcValue, peCommonTwoSrcValue] s!"task {war5104RegWitness.taskIndex} (PE)" = .ok (peCommonOneSrcValue, 9, 0) :=
      vDecodePeCtrl_oneSrc_ok rfl rfl rfl rfl rfl
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hAllow⟩ :=
      verifyPe_extract_1src hPe0 hVer
    exact hzCheckAllowed_unmod_ne_ok (by decide) hAllow
  have hHb01f : reachB (buildHBReachTables (mkWar5104Footprints false)).1 0 1 = true :=
    reachB_hb_of_step (by decide) rfl
  have hHb02f : reachB (buildHBReachTables (mkWar5104Footprints false)).1 0 2 = true :=
    reachB_hb_of_step (by decide) rfl
  have hHb12f : reachB (buildHBReachTables (mkWar5104Footprints false)).1 1 2 = false :=
    reachB_hb_false_succ (by decide) rfl
  have hWar : ∀ tgt, isError (verifyProgramHazards (mkWar5104Footprints false) tgt) = true := fun tgt => by
    unfold verifyProgramHazards; dsimp only
    rw [bind_ok_eq (war5104_l2_ok false)]
    apply bind_err_eq
    unfold verifyPairwiseHazards
    apply checkRange_err_at (k := 2) (by omega) (by decide)
    · intro i hi1 hi2
      have hi : i = 1 := by omega
      subst hi
      apply checkRange_eq_ok; intro k _ hk1
      have hk : k = 0 := by omega
      subst hk; dsimp only
      rw [bind_ok_eq (checkRange_eq_ok fun _ _ h => by simp [mkWar5104Footprints] at h)]
      apply checkRange_eq_ok; intro ia _ hia
      have hia0 : ia = 0 := by simp [mkWar5104Footprints] at hia; omega
      subst hia0
      apply checkRange_eq_ok; intro ib _ hib
      have hib' : ib = 0 ∨ ib = 1 := by simp [mkWar5104Footprints] at hib; omega
      rcases hib' with rfl | rfl
      · have hO : vDramPairOrdered (mkWar5104Footprints false) (buildHBReachTables (mkWar5104Footprints false)).1
            (vLatestEngArrays (mkWar5104Footprints false)).2[1]! 0 1
            (mkWar5104Footprints false)[0]!.dramAccesses[0]! (mkWar5104Footprints false)[1]!.dramAccesses[0]! tgt = true := by
          unfold vDramPairOrdered; dsimp only; rw [hHb01f]; cases tgt <;> rfl
        rw [hO]; rfl
      · rfl
    · apply checkRange_err_at (k := 1) (by omega) (by decide)
      · intro k _ hk1
        have hk : k = 0 := by omega
        subst hk; dsimp only
        rw [bind_ok_eq (checkRange_eq_ok fun _ _ h => by simp [mkWar5104Footprints] at h)]
        apply checkRange_eq_ok; intro ia _ hia
        have hia0 : ia = 0 := by simp [mkWar5104Footprints] at hia; omega
        subst hia0
        apply checkRange_eq_ok; intro ib _ hib
        have hib' : ib = 0 ∨ ib = 1 := by simp [mkWar5104Footprints] at hib; omega
        rcases hib' with rfl | rfl
        · rfl
        · have hO : vDramPairOrdered (mkWar5104Footprints false) (buildHBReachTables (mkWar5104Footprints false)).1
              (vLatestEngArrays (mkWar5104Footprints false)).2[2]! 0 2
              (mkWar5104Footprints false)[0]!.dramAccesses[0]! (mkWar5104Footprints false)[2]!.dramAccesses[1]! tgt = true := by
            unfold vDramPairOrdered; dsimp only; rw [hHb02f]; cases tgt <;> rfl
          rw [hO]; rfl
      · dsimp only
        rw [bind_ok_eq (checkRange_eq_ok fun _ _ h => by simp [mkWar5104Footprints] at h)]
        apply checkRange_err_at (k := 0) (by omega) (by decide) (fun _ h1 h2 => by omega)
        apply checkRange_err_at (k := 1) (by omega) (by decide)
        · intro ib _ hib; have : ib = 0 := by omega
          subst this; rfl
        · have hF : vDramPairOrdered (mkWar5104Footprints false) (buildHBReachTables (mkWar5104Footprints false)).1
              (vLatestEngArrays (mkWar5104Footprints false)).2[2]! 1 2
              (mkWar5104Footprints false)[1]!.dramAccesses[0]! (mkWar5104Footprints false)[2]!.dramAccesses[1]! tgt = false := by
            unfold vDramPairOrdered; dsimp only; rw [hHb12f]; cases tgt <;> rfl
          rw [hF]; rfl
  exact ⟨hReg, hWar .h16, hWar .h17⟩

-- ============================================================================
-- Class 9: `raceXE` (NE-after-PE & PE-after-NE cross-engine L2 overwrites,
--           plus weak wait bits 4/20 and `0x4148` wait-bit rejection)
-- ============================================================================

def mkRaceXeNeAfterPe (hasWaitPe22 : Bool) : Array VerifiedTaskFootprint := #[
  { taskIndex := 0, kind := .peOp, engine := .pe, isNeCompute := false
    l2Accesses := #[{ lo := 0, hi := 1024, isWrite := true, role := .resStage }]
    dramAccesses := #[]
    sync := {} },
  { taskIndex := 1, kind := .neConv, engine := .ne, isNeCompute := true
    l2Accesses := #[{ lo := 0, hi := 1024, isWrite := true, role := .src1Stage }]
    dramAccesses := #[]
    sync := { src1WaitPe22 := hasWaitPe22 } }
]

def mkRaceXePeAfterNe (hasWaitNe5 : Bool) : Array VerifiedTaskFootprint := #[
  { taskIndex := 0, kind := .neConv, engine := .ne, isNeCompute := true
    l2Accesses := #[{ lo := 0, hi := 1024, isWrite := true, role := .resStage }]
    dramAccesses := #[]
    sync := {} },
  { taskIndex := 1, kind := .peOp, engine := .pe, isNeCompute := false
    l2Accesses := #[{ lo := 0, hi := 1024, isWrite := true, role := .src1Stage }]
    dramAccesses := #[]
    sync := { src1WaitNe5 := hasWaitNe5 } }
]

private theorem twoTaskNoDram_hazOk (fps : Array VerifiedTaskFootprint) (tgt : Target)
    (hSz : fps.size = 2)
    (hL2Int : verifyL2LiveIntegrity fps = .ok ())
    (hNoDram0 : fps[0]!.dramAccesses.size = 0)
    (hNoDram1 : fps[1]!.dramAccesses.size = 0)
    (hNotMm0 : (fps[0]!.kind == .neMatmul) = false)
    (hNotMm1 : (fps[1]!.kind == .neMatmul) = false)
    (hL2Pair : ∀ ia < fps[0]!.l2Accesses.size, ∀ ib < fps[1]!.l2Accesses.size,
      let a := fps[0]!.l2Accesses[ia]!
      let b := fps[1]!.l2Accesses[ib]!
      ((a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi) = true →
      vL2PairOrdered fps (buildHBReachTables fps).1 (buildHBReachTables fps).2
        (vLatestEngArrays fps).1[1]! (vLatestEngArrays fps).2[1]! 0 1 a b tgt = true) :
    verifyProgramHazards fps tgt = .ok () := by
  unfold verifyProgramHazards; dsimp only
  rw [bind_ok_eq hL2Int]
  have hPair : verifyPairwiseHazards fps (buildHBReachTables fps).1 (buildHBReachTables fps).2
      (vLatestEngArrays fps).1 (vLatestEngArrays fps).2 tgt = .ok () := by
    unfold verifyPairwiseHazards
    apply checkRange_eq_ok; intro i hi1 hi2
    have hi : i = 1 := by omega
    subst hi
    apply checkRange_eq_ok; intro k _ hk1
    have hk : k = 0 := by omega
    subst hk; dsimp only
    have hL2Ok : checkRange 0 fps[0]!.l2Accesses.size (fun ia =>
        let a := fps[0]!.l2Accesses[ia]!
        checkRange 0 fps[1]!.l2Accesses.size fun ib =>
          let b := fps[1]!.l2Accesses[ib]!
          if (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi then
            if !vL2PairOrdered fps (buildHBReachTables fps).1 (buildHBReachTables fps).2
                (vLatestEngArrays fps).1[1]! (vLatestEngArrays fps).2[1]! 0 1 a b tgt then
              let xeTag := if fps[0]!.engine != fps[1]!.engine then " [XE cross-engine]" else ""
              let src2Tag := if fps[1]!.engine == .pe && (b.role == .src2Stage || b.role == .src2L2) then " [src2AheadPE]" else ""
              let stageAheadTag := if b.role == .src1Stage && a.role == .resStage then " [srcStageAhead]" else ""
              let mbL2Tag := if fps[0]!.isMultiBatch && a.role == .resL2 then " [multiBatchL2]" else ""
              .error s!"S5 L2 hazard{xeTag}{src2Tag}{stageAheadTag}{mbL2Tag}: unordered conflict between task {0} ({a.role.name} [{toHex a.lo}, {toHex a.hi})) and task {1} ({b.role.name} [{toHex b.lo}, {toHex b.hi}))"
            else .ok ()
          else .ok ()) = .ok () := by
      apply checkRange_eq_ok; intro ia _ hia
      apply checkRange_eq_ok; intro ib _ hib
      dsimp only
      cases hOv : ((fps[0]!.l2Accesses[ia]!.isWrite || fps[1]!.l2Accesses[ib]!.isWrite) &&
          vIntervalsOverlap fps[0]!.l2Accesses[ia]!.lo fps[0]!.l2Accesses[ia]!.hi
            fps[1]!.l2Accesses[ib]!.lo fps[1]!.l2Accesses[ib]!.hi) with
      | false => rfl
      | true => rw [hL2Pair ia hia ib hib hOv]; rfl
    rw [bind_ok_eq hL2Ok]
    apply checkRange_eq_ok; intro ia _ hia; omega
  rw [bind_ok_eq hPair]
  have hScr : verifyScratchReadIntegrity fps = .ok () := by
    unfold verifyScratchReadIntegrity
    apply checkRange_eq_ok; intro i _ hi
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl <;> (apply checkRange_eq_ok; intro ib _ hib; omega)
  rw [bind_ok_eq hScr]
  have hIntra : verifyIntraTaskScratch fps = .ok () := by
    unfold verifyIntraTaskScratch
    apply checkRange_eq_ok; intro i _ hi
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl <;> (apply checkRange_eq_ok; intro i1 _ hi1; omega)
  rw [bind_ok_eq hIntra]
  unfold verifyNeMatmulKeepLive
  apply checkRange_eq_ok; intro i _ hi
  have hi' : i = 0 ∨ i = 1 := by omega
  rcases hi' with rfl | rfl
  · dsimp only; rw [hNotMm0]; rfl
  · dsimp only; rw [hNotMm1]; rfl

private theorem xeNeAfterPe_l2_ok (w : Bool) : verifyL2LiveIntegrity (mkRaceXeNeAfterPe w) = .ok () := by
  unfold verifyL2LiveIntegrity; simp [mkRaceXeNeAfterPe, Std.Legacy.Range.forIn_eq_forIn_range', List.range']; rfl

private theorem xePeAfterNe_l2_ok (w : Bool) : verifyL2LiveIntegrity (mkRaceXePeAfterNe w) = .ok () := by
  unfold verifyL2LiveIntegrity; simp [mkRaceXePeAfterNe, Std.Legacy.Range.forIn_eq_forIn_range', List.range']; rfl

theorem raceXE_controls_accepted :
    verifyProgramHazards (mkRaceXeNeAfterPe true) .h16 = .ok () ∧
    verifyProgramHazards (mkRaceXeNeAfterPe true) .h17 = .ok () ∧
    verifyProgramHazards (mkRaceXePeAfterNe true) .h16 = .ok () ∧
    verifyProgramHazards (mkRaceXePeAfterNe true) .h17 = .ok () ∧
    isOk (vDecodeSrcPortCfg "src1Cfg" 0x00400142 false false true "task 1") = true ∧
    isOk (vDecodeSrcPortCfg "src1Cfg" 0x00000162 false true false "task 1") = true ∧
    isOk (vDecodeResPortCfg 0x0000014a false true "task 1") = true := by
  have h1 : ∀ tgt, verifyProgramHazards (mkRaceXeNeAfterPe true) tgt = .ok () := fun tgt =>
    twoTaskNoDram_hazOk _ tgt rfl (xeNeAfterPe_l2_ok true) rfl rfl rfl rfl
      fun ia hia ib hib _ => by
        have ha0 : ia = 0 := by simp [mkRaceXeNeAfterPe] at hia; omega
        have hb0 : ib = 0 := by simp [mkRaceXeNeAfterPe] at hib; omega
        subst ha0 hb0
        rw [(Vane.Proofs.vLatestEngArrays_eq _).2.2.2 1 (by decide)]
        unfold vL2PairOrdered vSrc1Wait22 vSrc1Wait5; cases tgt <;> rfl
  have h2 : ∀ tgt, verifyProgramHazards (mkRaceXePeAfterNe true) tgt = .ok () := fun tgt =>
    twoTaskNoDram_hazOk _ tgt rfl (xePeAfterNe_l2_ok true) rfl rfl rfl rfl
      fun ia hia ib hib _ => by
        have ha0 : ia = 0 := by simp [mkRaceXePeAfterNe] at hia; omega
        have hb0 : ib = 0 := by simp [mkRaceXePeAfterNe] at hib; omega
        subst ha0 hb0
        unfold vL2PairOrdered vSrc1Wait5; cases tgt <;> rfl
  exact ⟨h1 .h16, h1 .h17, h2 .h16, h2 .h17, rfl, rfl, rfl⟩

theorem raceXE_neAfterPe_rejected :
    isError (verifyProgramHazards (mkRaceXeNeAfterPe false) .h16) = true ∧
    isError (verifyProgramHazards (mkRaceXeNeAfterPe false) .h17) = true ∧
    isError (vDecodeSrcPortCfg "src1Cfg" 0x00100142 false false true "task 1") = true ∧
    isError (vDecodeResPortCfg 0x0040014a false true "task 1") = true := by
  have hErr : ∀ tgt, isError (verifyProgramHazards (mkRaceXeNeAfterPe false) tgt) = true := fun tgt => by
    unfold verifyProgramHazards; dsimp only
    rw [bind_ok_eq (xeNeAfterPe_l2_ok false)]
    apply bind_err_eq
    unfold verifyPairwiseHazards
    apply checkRange_err_at (k := 1) (by omega) (by decide) (fun _ h1 h2 => by omega)
    apply checkRange_err_at (k := 0) (by omega) (by decide) (fun _ h1 h2 => by omega)
    apply bind_err_eq
    apply checkRange_err_at (k := 0) (by omega) (by decide) (fun _ h1 h2 => by omega)
    apply checkRange_err_at (k := 0) (by omega) (by decide) (fun _ h1 h2 => by omega)
    cases tgt <;> rfl
  exact ⟨hErr .h16, hErr .h17, rfl, rfl⟩

theorem raceXE_peAfterNe_rejected :
    isError (verifyProgramHazards (mkRaceXePeAfterNe false) .h16) = true ∧
    isError (verifyProgramHazards (mkRaceXePeAfterNe false) .h17) = true ∧
    isError (vDecodeSrcPortCfg "src1Cfg" 0x00000152 false true false "task 1") = true ∧
    isError (vDecodeResPortCfg 0x0000016a false true "task 1") = true := by
  have hErr : ∀ tgt, isError (verifyProgramHazards (mkRaceXePeAfterNe false) tgt) = true := fun tgt => by
    unfold verifyProgramHazards; dsimp only
    rw [bind_ok_eq (xePeAfterNe_l2_ok false)]
    apply bind_err_eq
    unfold verifyPairwiseHazards
    apply checkRange_err_at (k := 1) (by omega) (by decide) (fun _ h1 h2 => by omega)
    apply checkRange_err_at (k := 0) (by omega) (by decide) (fun _ h1 h2 => by omega)
    apply bind_err_eq
    apply checkRange_err_at (k := 0) (by omega) (by decide) (fun _ h1 h2 => by omega)
    apply checkRange_err_at (k := 0) (by omega) (by decide) (fun _ h1 h2 => by omega)
    cases tgt <;> rfl
  exact ⟨hErr .h16, hErr .h17, rfl, rfl⟩

-- ============================================================================
-- Class 10: `raceT13` (PE->PE `src2Stage` over `resStage` without `0x4108` bit 22 / `0x4d04` kind,
--            positive `t13fix_accepted`, and H16 `src2Kind`-only rejection)
-- ============================================================================

def mkRaceT13 (src2WaitPe22 : Bool) (src2DepKind : Nat) : Array VerifiedTaskFootprint := #[
  { taskIndex := 0, kind := .peOp, engine := .pe, isNeCompute := false
    l2Accesses := #[{ lo := 0, hi := 1024, isWrite := true, role := .resStage }]
    dramAccesses := #[]
    sync := {} },
  { taskIndex := 1, kind := .peOp, engine := .pe, isNeCompute := false
    l2Accesses := #[
      { lo := 1024, hi := 2048, isWrite := true, role := .src1Stage },
      { lo := 0, hi := 1024, isWrite := true, role := .src2Stage }
    ]
    dramAccesses := #[]
    sync := {
      src1WaitPe22 := true
      src2WaitPe22 := src2WaitPe22
      src2DepKind := src2DepKind
      src2DepDist := 0
      hasSrc2Dma := true
    } }
]

private theorem t13_l2_ok (w : Bool) (dk : Nat) : verifyL2LiveIntegrity (mkRaceT13 w dk) = .ok () := by
  unfold verifyL2LiveIntegrity; simp [mkRaceT13, Std.Legacy.Range.forIn_eq_forIn_range', List.range']; rfl

theorem raceT13_rejected :
    isError (verifyProgramHazards (mkRaceT13 false 0) .h16) = true ∧
    isError (verifyProgramHazards (mkRaceT13 false 0) .h17) = true := by
  have hErr : ∀ tgt, isError (verifyProgramHazards (mkRaceT13 false 0) tgt) = true := fun tgt => by
    unfold verifyProgramHazards; dsimp only
    rw [bind_ok_eq (t13_l2_ok false 0)]
    apply bind_err_eq
    unfold verifyPairwiseHazards
    apply checkRange_err_at (k := 1) (by omega) (by decide) (fun _ h1 h2 => by omega)
    apply checkRange_err_at (k := 0) (by omega) (by decide) (fun _ h1 h2 => by omega)
    apply bind_err_eq
    apply checkRange_err_at (k := 0) (by omega) (by decide) (fun _ h1 h2 => by omega)
    apply checkRange_err_at (k := 1) (by omega) (by decide)
    · intro ib _ hib; have : ib = 0 := by omega
      subst this; rfl
    · cases tgt <;> rfl
  exact ⟨hErr .h16, hErr .h17⟩

theorem t13fix_accepted :
    verifyProgramHazards (mkRaceT13 true 0) .h16 = .ok () ∧
    verifyProgramHazards (mkRaceT13 true 0) .h17 = .ok () := by
  have hOk : ∀ tgt, verifyProgramHazards (mkRaceT13 true 0) tgt = .ok () := fun tgt =>
    twoTaskNoDram_hazOk _ tgt rfl (t13_l2_ok true 0) rfl rfl rfl rfl
      fun ia hia ib hib hOv => by
        have ha0 : ia = 0 := by simp [mkRaceT13] at hia; omega
        have hb' : ib = 0 ∨ ib = 1 := by simp [mkRaceT13] at hib; omega
        subst ha0
        rcases hb' with rfl | rfl
        · simp [mkRaceT13, vIntervalsOverlap] at hOv
        · rw [(Vane.Proofs.vLatestEngArrays_eq _).2.2.2 1 (by decide)]
          unfold vL2PairOrdered vSrc2Wait22; cases tgt <;> rfl
  exact ⟨hOk .h16, hOk .h17⟩

theorem raceT13_h16_src2KindOnly_rejected :
    isError (verifyProgramHazards (mkRaceT13 false 2) .h16) = true ∧
    verifyProgramHazards (mkRaceT13 false 2) .h17 = .ok () := by
  constructor
  · unfold verifyProgramHazards; dsimp only
    rw [bind_ok_eq (t13_l2_ok false 2)]
    apply bind_err_eq
    unfold verifyPairwiseHazards
    apply checkRange_err_at (k := 1) (by omega) (by decide) (fun _ h1 h2 => by omega)
    apply checkRange_err_at (k := 0) (by omega) (by decide) (fun _ h1 h2 => by omega)
    apply bind_err_eq
    apply checkRange_err_at (k := 0) (by omega) (by decide) (fun _ h1 h2 => by omega)
    apply checkRange_err_at (k := 1) (by omega) (by decide)
    · intro ib _ hib; have : ib = 0 := by omega
      subst this; rfl
    · rfl
  · exact twoTaskNoDram_hazOk _ .h17 rfl (t13_l2_ok false 2) rfl rfl rfl rfl
      fun ia hia ib hib hOv => by
        have ha0 : ia = 0 := by simp [mkRaceT13] at hia; omega
        have hb' : ib = 0 ∨ ib = 1 := by simp [mkRaceT13] at hib; omega
        subst ha0
        rcases hb' with rfl | rfl
        · simp [mkRaceT13, vIntervalsOverlap] at hOv
        · unfold vL2PairOrdered vSrc2Kind; rfl

end Vane.Proofs.HangZoo
