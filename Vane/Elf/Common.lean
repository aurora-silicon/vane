module

public import Vane.VerifyChain
public import Vane.VerifiedHwx

@[expose] public section

/-!
# Shared Pure-Lean ELF64 & ANE DAG Layout Helpers (`Vane.Elf.Common`)

Shared layout constants, little-endian byte serializers, Linux AArch64 / ANE ABI v3 constants,
and pure structural-recursion DAG/stage planning and `.rodata` serialization helpers used by
`Vane.Elf.ServerEmit` (persistent `VaneServer`).
-/

namespace Vane.Elf

open Vane.Hwx
open Vane.Sections
open Vane.Backend.Partition
open Vane.VerifyChain
open Vane.VerifiedHwx

-- ============================================================================
-- 1. ELF64 Layout Constants & Pure Byte Serialization Helpers
-- ============================================================================

def SEG0_VADDR : Nat := 0x400000
def ENTRY_OFFSET : Nat := 0x100
def ENTRY_VADDR : Nat := SEG0_VADDR + ENTRY_OFFSET
def CFG_OFFSET : Nat := 0x800
def CFG_VADDR : Nat := SEG0_VADDR + CFG_OFFSET
def PAGE_ALIGN : Nat := 0x10000
def MAX_USER_END : Nat := 1 <<< 37
def MAX_RW_BYTES : Nat := 0x7ffff000

-- Linux AArch64 ABI syscall numbers, openat(2) flags, and ANE ABI v3 ioctl / section constants.
abbrev ABI_ANE_DEV_PATH : String := "/dev/accel/accel0"
abbrev ABI_SYS_IOCTL : BitVec 16 := 29#16
abbrev ABI_SYS_OPENAT : BitVec 16 := 56#16
abbrev ABI_SYS_CLOSE : BitVec 16 := 57#16
abbrev ABI_SYS_READ : BitVec 16 := 63#16
abbrev ABI_SYS_WRITE : BitVec 16 := 64#16
abbrev ABI_SYS_EXIT_GROUP : BitVec 16 := 94#16
abbrev ABI_SYS_MUNMAP : BitVec 16 := 215#16
abbrev ABI_SYS_MMAP : BitVec 16 := 222#16
abbrev ABI_AT_FDCWD_NOT : BitVec 16 := 99#16            -- `~99 = -100 = AT_FDCWD`
abbrev ABI_O_RDWR_CLOEXEC : Nat := 0x80002              -- `O_RDWR (0x2) | O_CLOEXEC (0x80000)`
abbrev ABI_IOCTL_H16_LOAD_EXT : Nat := 0xc0f86447
abbrev ABI_IOCTL_H16_EXEC : Nat := 0x40106448
abbrev ABI_SEC_KIND_GENERIC : Nat := 1
abbrev ABI_SEC_KIND_OPERATION : Nat := 2
abbrev ABI_SEC_KIND_PROCEDURE : Nat := 3
abbrev ABI_SEC_KIND_TEXT_PROPERTIES : Nat := 4

abbrev lo16 (n : Nat) : BitVec 16 := BitVec.ofNat 16 (n &&& 0xffff)
abbrev hi16 (n : Nat) : BitVec 16 := BitVec.ofNat 16 ((n >>> 16) &&& 0xffff)

def alignUpNat (n align : Nat) : Nat :=
  if align == 0 then n
  else ((n + align - 1) / align) * align

def pushZeroBytes (buf : ByteArray) : Nat → ByteArray
  | 0 => buf
  | n + 1 => pushZeroBytes (buf.push 0) n

def padToAlign (buf : ByteArray) (align : Nat) : ByteArray :=
  let target := alignUpNat buf.size align
  pushZeroBytes buf (target - buf.size)

def pushU16LE (buf : ByteArray) (v : Nat) : ByteArray :=
  (buf.push (v &&& 0xff).toUInt8).push ((v >>> 8) &&& 0xff).toUInt8

def pushU32NatLE (buf : ByteArray) (v : Nat) : ByteArray :=
  (((buf.push (v &&& 0xff).toUInt8).push ((v >>> 8) &&& 0xff).toUInt8).push
    ((v >>> 16) &&& 0xff).toUInt8).push ((v >>> 24) &&& 0xff).toUInt8

def pushU64LE (buf : ByteArray) (v : Nat) : ByteArray :=
  let b0 := (v &&& 0xff).toUInt8
  let b1 := ((v >>> 8) &&& 0xff).toUInt8
  let b2 := ((v >>> 16) &&& 0xff).toUInt8
  let b3 := ((v >>> 24) &&& 0xff).toUInt8
  let b4 := ((v >>> 32) &&& 0xff).toUInt8
  let b5 := ((v >>> 40) &&& 0xff).toUInt8
  let b6 := ((v >>> 48) &&& 0xff).toUInt8
  let b7 := ((v >>> 56) &&& 0xff).toUInt8
  (((((((buf.push b0).push b1).push b2).push b3).push b4).push b5).push b6).push b7

def pushCString (buf : ByteArray) (s : String) : ByteArray :=
  (buf ++ s.toUTF8).push 0

-- ============================================================================
-- 2. Validated DAG Plan & Two-Phase Layout (.rodata + .bss)
-- ============================================================================

structure BufSpec where
  /-- `true` if pointer is in Segment 0 (`.rodata`), `false` if relative to `seg1Vaddr` (`.bss`). -/
  inRodata : Bool
  offset : Nat
  size : Nat

structure CopyOpSpec where
  dstBssOff : Nat
  srcBssOff : Nat
  byteLen : Nat

structure StepSpec where
  slotIdx : Nat
  bufs : List BufSpec
  copies : List CopyOpSpec

structure SlotRodataLayout where
  hwxOff : Nat
  hwxSize : Nat
  genOff : Nat
  genSize : Nat
  opOff : Nat
  opSize : Nat
  procOff : Nat
  procSize : Nat
  tpropOff : Nat
  tpropSize : Nat
  secTableOff : Nat

structure StepRodataLayout where
  slotIdx : Nat
  bufTableOff : Nat
  bufCount : Nat
  copyTableOff : Nat
  copyCount : Nat
  bufs : List BufSpec
  copies : List CopyOpSpec

def validateGraphInputsAux (inputs : List ChainInputInfo) (curOff : Nat)
    (acc : List (Nat × Nat)) : Except String (List (Nat × Nat) × Nat) :=
  match inputs with
  | [] => .ok (acc.reverse, curOff)
  | inp :: rest =>
    if inp.bytes == 0 || inp.bytes % 64 != 0 then
      .error s!"compile-elf: graph input '{inp.name}' has invalid byte size {inp.bytes} (must be positive multiple of 64)"
    else
      validateGraphInputsAux rest (curOff + inp.bytes) ((curOff, inp.bytes) :: acc)

def resolveLeafBss
    (inLayout : List (Nat × Nat))
    (stages : Array CompiledStage)
    (stageOutBss : List (Nat × Nat))
    (curStage : Nat) : StageInputLeafRef → Except String (Nat × Nat)
  | .graphInput gi =>
    match inLayout[gi]? with
    | some p => .ok p
    | none => .error s!"compile-elf: graphInput index {gi} out of range"
  | .stageOutput srcStage srcOut =>
    if srcStage >= curStage then
      .error s!"compile-elf: stage_{curStage} references non-earlier stage_{srcStage}"
    else
      match stages[srcStage]?, stageOutBss[srcStage]? with
      | some stSrc, some (outBaseOff, outSpan) =>
        match stSrc.outputs[srcOut]? with
        | some outInfo =>
          let relOff := stagePackedOutOffset stSrc.outputs srcOut
          let sz := alignedSurfaceBytes4D outInfo.shape
          if relOff % 64 != 0 || sz == 0 || sz % 64 != 0 || relOff + sz > outSpan then
            .error s!"compile-elf: stage_{srcStage} output[{srcOut}] slice [{relOff}, {relOff + sz}) out of bounds ({outSpan})"
          else
            .ok (outBaseOff + relOff, sz)
        | none => .error s!"compile-elf: stage_{srcStage} output index {srcOut} out of range"
      | _, _ => .error s!"compile-elf: missing stage_{srcStage} output layout"

def resolvePackedSlotsAux
    (inLayout : List (Nat × Nat))
    (stages : Array CompiledStage)
    (stageOutBss : List (Nat × Nat))
    (curStage : Nat)
    (packBssOff : Nat)
    (physBytes : Nat)
    (prevEnd : Nat)
    (slots : List StageInputSlot)
    (acc : List CopyOpSpec) : Except String (List CopyOpSpec) :=
  match slots with
  | [] => .ok acc.reverse
  | sl :: rest =>
    if sl.offsetBytes % 64 != 0 || sl.byteSize == 0 || sl.byteSize % 8 != 0 ||
       prevEnd > sl.offsetBytes || sl.offsetBytes + sl.byteSize > physBytes then
      .error s!"compile-elf: stage_{curStage} packed input slot [{sl.offsetBytes}, {sl.offsetBytes + sl.byteSize}) invalid for physBytes={physBytes}"
    else
      match resolveLeafBss inLayout stages stageOutBss curStage sl.src with
      | .error e => .error e
      | .ok (srcBssOff, srcSize) =>
        if srcSize != sl.byteSize then
          .error s!"compile-elf: stage_{curStage} packed slot byte size {sl.byteSize} != source size {srcSize}"
        else
          let op : CopyOpSpec := {
            dstBssOff := packBssOff + sl.offsetBytes
            srcBssOff := srcBssOff
            byteLen := sl.byteSize
          }
          resolvePackedSlotsAux inLayout stages stageOutBss curStage packBssOff physBytes
            (sl.offsetBytes + sl.byteSize) rest (op :: acc)

def resolveStageSurfacesAux
    (constRodataOff : Nat)
    (constBlobSize : Nat)
    (inLayout : List (Nat × Nat))
    (stages : Array CompiledStage)
    (stageOutBss : List (Nat × Nat))
    (curStage : Nat)
    (stageOutOff : Nat)
    (stageOutSpan : Nat)
    (inRefs : Array StageInputRef)
    (surfs : List ValidatedSurface)
    (inIdx : Nat)
    (outCount : Nat)
    (curBssOff : Nat)
    (accBufs : List BufSpec)
    (accCopies : List CopyOpSpec) :
    Except String (List BufSpec × List CopyOpSpec × Nat × Nat × Nat) :=
  match surfs with
  | [] => .ok (accBufs.reverse, accCopies.reverse, inIdx, outCount, curBssOff)
  | sf :: rest =>
    let span := sf.span.toNat
    if span == 0 || span % 64 != 0 then
      .error s!"compile-elf: stage_{curStage} surface '{sf.shortName}' has invalid span {span}"
    else
      match sf.direction with
      | .output =>
        if outCount != 0 then
          .error s!"compile-elf: stage_{curStage} has multiple HWX output surfaces (expected 1)"
        else if span != stageOutSpan then
          .error s!"compile-elf: stage_{curStage} output surface span {span} != allocated {stageOutSpan}"
        else
          let buf : BufSpec := { inRodata := false, offset := stageOutOff, size := span }
          resolveStageSurfacesAux constRodataOff constBlobSize inLayout stages stageOutBss
            curStage stageOutOff stageOutSpan inRefs rest inIdx (outCount + 1) curBssOff
            (buf :: accBufs) accCopies
      | .input =>
        match inRefs[inIdx]? with
        | none =>
          .error s!"compile-elf: stage_{curStage} input surface #{inIdx} exceeds inputRefs ({inRefs.size})"
        | some (.graphInput gi) =>
          match resolveLeafBss inLayout stages stageOutBss curStage (.graphInput gi) with
          | .error e => .error e
          | .ok (bssOff, sz) =>
            if sz != span then
              .error s!"compile-elf: stage_{curStage} input #{inIdx} graphInput({gi}) size {sz} != HWX span {span}"
            else
              let buf : BufSpec := { inRodata := false, offset := bssOff, size := span }
              resolveStageSurfacesAux constRodataOff constBlobSize inLayout stages stageOutBss
                curStage stageOutOff stageOutSpan inRefs rest (inIdx + 1) outCount curBssOff
                (buf :: accBufs) accCopies
        | some (.stageOutput srcStage srcOut) =>
          match resolveLeafBss inLayout stages stageOutBss curStage (.stageOutput srcStage srcOut) with
          | .error e => .error e
          | .ok (bssOff, sz) =>
            if sz != span then
              .error s!"compile-elf: stage_{curStage} input #{inIdx} stageOutput({srcStage},{srcOut}) size {sz} != HWX span {span}"
            else
              let buf : BufSpec := { inRodata := false, offset := bssOff, size := span }
              resolveStageSurfacesAux constRodataOff constBlobSize inLayout stages stageOutBss
                curStage stageOutOff stageOutSpan inRefs rest (inIdx + 1) outCount curBssOff
                (buf :: accBufs) accCopies
        | some (.staticConst off bytes) =>
          if off % 64 != 0 || bytes != span || off + bytes > constBlobSize then
            .error s!"compile-elf: stage_{curStage} input #{inIdx} staticConst [{off}, {off + bytes}) invalid (blob={constBlobSize}, span={span})"
          else
            let buf : BufSpec := { inRodata := true, offset := constRodataOff + off, size := span }
            resolveStageSurfacesAux constRodataOff constBlobSize inLayout stages stageOutBss
              curStage stageOutOff stageOutSpan inRefs rest (inIdx + 1) outCount curBssOff
              (buf :: accBufs) accCopies
        | some (.packed physBytes slots) =>
          if physBytes != span || slots.isEmpty then
            .error s!"compile-elf: stage_{curStage} input #{inIdx} packed physBytes={physBytes} invalid for span={span}"
          else
            let packBssOff := alignUpNat curBssOff 64
            match resolvePackedSlotsAux inLayout stages stageOutBss curStage packBssOff physBytes 0 slots.toList [] with
            | .error e => .error e
            | .ok slotCopies =>
              let buf : BufSpec := { inRodata := false, offset := packBssOff, size := span }
              resolveStageSurfacesAux constRodataOff constBlobSize inLayout stages stageOutBss
                curStage stageOutOff stageOutSpan inRefs rest (inIdx + 1) outCount (packBssOff + physBytes)
                (buf :: accBufs) (accCopies ++ slotCopies)

def findSingleOutSpan (surfs : List ValidatedSurface) (found : Option Nat) : Except String Nat :=
  match surfs with
  | [] =>
    match found with
    | some sz => .ok sz
    | none => .error "compile-elf: stage has 0 HWX output surfaces (expected 1)"
  | sf :: rest =>
    match sf.direction with
    | .output =>
      match found with
      | some _ => .error "compile-elf: stage has >1 HWX output surfaces (expected 1)"
      | none => findSingleOutSpan rest (some sf.span.toNat)
    | .input => findSingleOutSpan rest found

def checkSectionValid (label : String) (bs : ByteArray) : Except String Unit :=
  if bs.size < minSectionSize || bs.size > maxSectionSize || bs.size % 4 != 0 then
    .error s!"compile-elf: section '{label}' has invalid size {bs.size}"
  else
    .ok ()

def planStagesAux
    (constRodataOff : Nat)
    (constBlobSize : Nat)
    (inLayout : List (Nat × Nat))
    (stages : Array CompiledStage)
    (stageHwx : Array VerifiedHwx)
    (idx : Nat)
    (curBssOff : Nat)
    (stageOutBss : List (Nat × Nat))
    (accSteps : List StepSpec) :
    Except String (List (Nat × Nat) × List StepSpec × Nat) :=
  if h : idx < stageHwx.size then
    match stages[idx]? with
    | none => .error s!"compile-elf: stage index {idx} out of bounds"
    | some st =>
      let vh := stageHwx[idx]
      let info := vh.info
      if info.surfaces.size < 2 || info.surfaces.size > 4 then
        .error s!"compile-elf: stage_{idx} has {info.surfaces.size} surfaces (supported: 2..4)"
      else if vh.hwx.isEmpty || vh.hwx.size > maxFileSize then
        .error s!"compile-elf: stage_{idx} HWX size {vh.hwx.size} out of bounds"
      else do
        checkSectionValid "generic" vh.sections.generic
        checkSectionValid "operation" vh.sections.operation
        checkSectionValid "procedure" vh.sections.procedure
        checkSectionValid "textProperties" vh.sections.textProperties
        let outSpan ← findSingleOutSpan info.surfaces.toList none
        if outSpan == 0 || outSpan % 64 != 0 then
          .error s!"compile-elf: stage_{idx} output span {outSpan} is not a positive multiple of 64"
        else
          let outBssOff := alignUpNat curBssOff 64
          let nextBss0 := outBssOff + outSpan
          let (bufs, copies, inIdx, outCount, nextBss1) ←
            resolveStageSurfacesAux constRodataOff constBlobSize inLayout stages stageOutBss
              idx outBssOff outSpan st.inputRefs info.surfaces.toList 0 0 nextBss0 [] []
          if outCount != 1 then
            .error s!"compile-elf: stage_{idx} expected 1 output surface, got {outCount}"
          else if inIdx != st.inputRefs.size then
            .error s!"compile-elf: stage_{idx} has {inIdx} HWX input surfaces != {st.inputRefs.size} inputRefs"
          else
            let step : StepSpec := { slotIdx := idx, bufs := bufs, copies := copies }
            planStagesAux constRodataOff constBlobSize inLayout stages stageHwx (idx + 1)
              nextBss1 (stageOutBss ++ [(outBssOff, outSpan)]) (step :: accSteps)
  else
    .ok (stageOutBss, accSteps.reverse, curBssOff)
termination_by stageHwx.size - idx

def resolveGraphOutputBss
    (stages : Array CompiledStage)
    (stageOutBss : List (Nat × Nat))
    (o : ChainOutputRef) : Except String (Nat × Nat) :=
  match stages[o.stageIdx]?, stageOutBss[o.stageIdx]? with
  | some st, some (outBaseOff, outSpan) =>
    match st.outputs[o.outputIdx]? with
    | some outInfo =>
      let relOff := stagePackedOutOffset st.outputs o.outputIdx
      let sz := alignedSurfaceBytes4D outInfo.shape
      if relOff % 64 != 0 || sz == 0 || sz % 64 != 0 || relOff + sz > outSpan then
        .error s!"compile-elf: graph output '{o.name}' slice [{relOff}, {relOff + sz}) out of bounds ({outSpan})"
      else
        .ok (outBaseOff + relOff, sz)
    | none => .error s!"compile-elf: graph output '{o.name}' outputIdx {o.outputIdx} out of range"
  | _, _ => .error s!"compile-elf: graph output '{o.name}' stageIdx {o.stageIdx} out of range"

def planGraphOutputsAux
    (stages : Array CompiledStage)
    (stageOutBss : List (Nat × Nat))
    (outs : List ChainOutputRef)
    (dstBssOff : Nat)
    (accCopies : List CopyOpSpec)
    (accBytes : Nat) : Except String (List CopyOpSpec × Nat) :=
  match outs with
  | [] => .ok (accCopies.reverse, accBytes)
  | o :: rest =>
    match resolveGraphOutputBss stages stageOutBss o with
    | .error e => .error e
    | .ok (srcBssOff, sz) =>
      let cp : CopyOpSpec := {
        dstBssOff := dstBssOff + accBytes
        srcBssOff := srcBssOff
        byteLen := sz
      }
      planGraphOutputsAux stages stageOutBss rest dstBssOff (cp :: accCopies) (accBytes + sz)

def layoutSlotsRodataAux
    (stageHwx : Array VerifiedHwx) (idx : Nat) (curOff : Nat)
    (acc : List SlotRodataLayout) : List SlotRodataLayout × Nat :=
  if h : idx < stageHwx.size then
    let vh := stageHwx[idx]
    let hwxOff := alignUpNat curOff 64
    let genOff := alignUpNat (hwxOff + vh.hwx.size) 8
    let opOff := alignUpNat (genOff + vh.sections.generic.size) 8
    let procOff := alignUpNat (opOff + vh.sections.operation.size) 8
    let tpropOff := alignUpNat (procOff + vh.sections.procedure.size) 8
    let secTableOff := alignUpNat (tpropOff + vh.sections.textProperties.size) 8
    let nextOff := secTableOff + 64  -- 4 * 16B H16Section
    let lay : SlotRodataLayout := {
      hwxOff := hwxOff
      hwxSize := vh.hwx.size
      genOff := genOff
      genSize := vh.sections.generic.size
      opOff := opOff
      opSize := vh.sections.operation.size
      procOff := procOff
      procSize := vh.sections.procedure.size
      tpropOff := tpropOff
      tpropSize := vh.sections.textProperties.size
      secTableOff := secTableOff
    }
    layoutSlotsRodataAux stageHwx (idx + 1) nextOff (lay :: acc)
  else
    (acc.reverse, curOff)
termination_by stageHwx.size - idx

def layoutStepsRodataAux
    (steps : List StepSpec) (curOff : Nat) (acc : List StepRodataLayout) :
    List StepRodataLayout × Nat :=
  match steps with
  | [] => (acc.reverse, curOff)
  | st :: rest =>
    let bufTableOff := alignUpNat curOff 8
    let afterBufs := bufTableOff + st.bufs.length * 16
    let (copyTableOff, nextOff) :=
      if st.copies.isEmpty then (0, afterBufs)
      else
        let co := alignUpNat afterBufs 8
        (co, co + st.copies.length * 32)
    let lay : StepRodataLayout := {
      slotIdx := st.slotIdx
      bufTableOff := bufTableOff
      bufCount := st.bufs.length
      copyTableOff := copyTableOff
      copyCount := st.copies.length
      bufs := st.bufs
      copies := st.copies
    }
    layoutStepsRodataAux rest nextOff (lay :: acc)

-- ============================================================================
-- 3. Segment 0 Serialization Helpers (Pure Structural Recursion)
-- ============================================================================

def emitElfHeader (buf : ByteArray) : ByteArray :=
  -- e_ident (16 B): 7f 'E' 'L' 'F', ELFCLASS64(2), ELFDATA2LSB(1), EV_CURRENT(1), 9 zero bytes
  let buf := ((((((buf.push 0x7f).push 0x45).push 0x4c).push 0x46).push 2).push 1).push 1
  let buf := pushZeroBytes buf 9
  let buf := pushU16LE buf 2             -- e_type = ET_EXEC
  let buf := pushU16LE buf 183           -- e_machine = EM_AARCH64
  let buf := pushU32NatLE buf 1          -- e_version = EV_CURRENT
  let buf := pushU64LE buf ENTRY_VADDR   -- e_entry = 0x400100
  let buf := pushU64LE buf 64            -- e_phoff = 64
  let buf := pushU64LE buf 0             -- e_shoff = 0
  let buf := pushU32NatLE buf 0          -- e_flags = 0
  let buf := pushU16LE buf 64            -- e_ehsize = 64
  let buf := pushU16LE buf 56            -- e_phentsize = 56
  let buf := pushU16LE buf 2             -- e_phnum = 2
  let buf := pushU16LE buf 0             -- e_shentsize = 0
  let buf := pushU16LE buf 0             -- e_shnum = 0
  pushU16LE buf 0                        -- e_shstrndx = 0

def emitPhdr (buf : ByteArray) (flags pOffset pVaddr pFilesz pMemsz : Nat) : ByteArray :=
  let buf := pushU32NatLE buf 1          -- p_type = PT_LOAD
  let buf := pushU32NatLE buf flags      -- p_flags
  let buf := pushU64LE buf pOffset       -- p_offset
  let buf := pushU64LE buf pVaddr        -- p_vaddr
  let buf := pushU64LE buf pVaddr        -- p_paddr
  let buf := pushU64LE buf pFilesz       -- p_filesz
  let buf := pushU64LE buf pMemsz        -- p_memsz
  pushU64LE buf PAGE_ALIGN               -- p_align = 0x10000

def emitH16Section (buf : ByteArray) (kind size dataVaddr : Nat) : ByteArray :=
  let buf := pushU32NatLE buf kind
  let buf := pushU32NatLE buf size
  pushU64LE buf dataVaddr

def emitSlotBlobsAux (buf : ByteArray) (stageHwx : Array VerifiedHwx)
    (layouts : List SlotRodataLayout) (idx : Nat) : ByteArray :=
  match layouts with
  | [] => buf
  | lay :: rest =>
    match stageHwx[idx]? with
    | none => buf
    | some vh =>
      let buf := padToAlign buf 64
      let buf := buf ++ vh.hwx
      let buf := padToAlign buf 8
      let buf := buf ++ vh.sections.generic
      let buf := padToAlign buf 8
      let buf := buf ++ vh.sections.operation
      let buf := padToAlign buf 8
      let buf := buf ++ vh.sections.procedure
      let buf := padToAlign buf 8
      let buf := buf ++ vh.sections.textProperties
      let buf := padToAlign buf 8
      let buf := emitH16Section buf ABI_SEC_KIND_GENERIC lay.genSize (SEG0_VADDR + lay.genOff)
      let buf := emitH16Section buf ABI_SEC_KIND_OPERATION lay.opSize (SEG0_VADDR + lay.opOff)
      let buf := emitH16Section buf ABI_SEC_KIND_PROCEDURE lay.procSize (SEG0_VADDR + lay.procOff)
      let buf := emitH16Section buf ABI_SEC_KIND_TEXT_PROPERTIES lay.tpropSize (SEG0_VADDR + lay.tpropOff)
      emitSlotBlobsAux buf stageHwx rest (idx + 1)

def emitSlotTableAux (buf : ByteArray) : List SlotRodataLayout → ByteArray
  | [] => buf
  | lay :: rest =>
    let buf := pushU64LE buf (SEG0_VADDR + lay.hwxOff)
    let buf := pushU64LE buf lay.hwxSize
    let buf := pushU64LE buf (SEG0_VADDR + lay.secTableOff)
    let buf := pushU64LE buf 0
    emitSlotTableAux buf rest

def emitCopyOpsAux (buf : ByteArray) (seg1Vaddr : Nat) : List CopyOpSpec → ByteArray
  | [] => buf
  | cp :: rest =>
    let buf := pushU64LE buf (seg1Vaddr + cp.dstBssOff)
    let buf := pushU64LE buf (seg1Vaddr + cp.srcBssOff)
    let buf := pushU64LE buf cp.byteLen
    let buf := pushU64LE buf 0
    emitCopyOpsAux buf seg1Vaddr rest

def emitBufSpecsAux (buf : ByteArray) (seg1Vaddr : Nat) : List BufSpec → ByteArray
  | [] => buf
  | b :: rest =>
    let addr := if b.inRodata then SEG0_VADDR + b.offset else seg1Vaddr + b.offset
    let buf := pushU64LE buf addr
    let buf := pushU64LE buf b.size
    emitBufSpecsAux buf seg1Vaddr rest

def emitStepPayloadsAux (buf : ByteArray) (seg1Vaddr : Nat) : List StepRodataLayout → ByteArray
  | [] => buf
  | lay :: rest =>
    let buf := padToAlign buf 8
    let buf := emitBufSpecsAux buf seg1Vaddr lay.bufs
    let buf :=
      if lay.copies.isEmpty then buf
      else emitCopyOpsAux (padToAlign buf 8) seg1Vaddr lay.copies
    emitStepPayloadsAux buf seg1Vaddr rest

def emitStepTableAux (buf : ByteArray) : List StepRodataLayout → ByteArray
  | [] => buf
  | lay :: rest =>
    let buf := pushU64LE buf lay.slotIdx
    let buf := pushU64LE buf (SEG0_VADDR + lay.bufTableOff)
    let buf := pushU64LE buf lay.bufCount
    let buf := pushU64LE buf (if lay.copyCount == 0 then 0 else SEG0_VADDR + lay.copyTableOff)
    let buf := pushU64LE buf lay.copyCount
    let buf := pushU64LE buf 0
    emitStepTableAux buf rest

end Vane.Elf
