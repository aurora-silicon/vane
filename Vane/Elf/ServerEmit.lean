module

public import Vane.Elf.AArch64Emit
import Vane.Elf.ServerCommonAsm
import Vane.Elf.SpatialServerEmit
public import Vane.UnifiedChain
public import Vane.Spec.VaneServer
import Vane.Frontend.Lower

public section

/-!
# Persistent `VaneServer` Static `aarch64-linux` ELF64 Emitter (`Vane.Elf.ServerEmit`)

Compiles a semantically verified `VerifiedUnifiedChain` (or raw ONNX bytes via
`Vane.Frontend.Lower.compileOnnxBytes`) into a standalone 2-segment static `aarch64-linux`
ELF64 persistent server executable (`ET_EXEC`, `EM_AARCH64 = 183`, `p_align = 0x10000`,
Apple Silicon 16 KiB page-safe) implementing the framed binary protocol and ping-pong
`SHM_SLOT` (`fd 3`) contract of `Vane.Spec.VaneServer`:

- **Startup**:
  1. Opens `/dev/accel/accel0` and calls `IOCTL_ANE_H16_LOAD_EXT` once per program slot
     (failing closed on any device/load error by closing opened ANE fds and exiting with `3`).
  2. Maps inherited `SHM_SLOT` (`fd 3`) via `mmap(0, shmTotalSize, PROT_READ|PROT_WRITE, MAP_SHARED, 3, 0)`
     into `x28` (failing closed with `exit 3` on `mmap` failure).
- **Persistent Framed Request Loop (`req_loop`)**:
  - Reads exact 16-byte `VanePacketHeader` with partial-`read` and `-EINTR` (`-4`) retry.
    Clean `EOF` at byte 0 exits `0`; mid-header `EOF` or error exits `1`.
  - Unrecognized `tag ≠ TAG_RUN_SLOT (1)` responds in-band with 20-byte `TAG_ERR(reqId, ERR_BAD_TAG=5)`
    without reading payload bytes and stays alive.
  - Reads exact 4-byte `shmSlotIdx` with partial-`read` and `-EINTR` retry (`EOF`/error → `exit 1`).
  - Out-of-range `shmSlotIdx ≥ 2` responds in-band with `TAG_ERR(reqId, ERR_BAD_SLOT=3)` and stays alive.
  - Evaluates compile-time FP16 guards directly on `[inPtr, inPtr + inBytes)` BEFORE mutating BSS or
    dispatching ANE: Pass 1 checks `reqNonNaN` (`ERR_FP16_NAN = 1`); Pass 2 checks `reqNeNorm`
    (`ERR_FP16_NENORM = 2`). Rejections emit `TAG_ERR` in-band and keep the server alive.
  - Copies `[inPtr, inPtr + inBytes)` into `.bss` `inBase`, executes all stages via `H16_EXEC`
    (with optional pre-step packed copies), gathers multi-output graphs if needed, copies `.bss`
    `outBase` into `[outPtr, outPtr + outBytes)` inside `shmSlotIdx` (leaving the other ping-pong
    slot bit-for-bit untouched), and sends 20-byte `TAG_SLOT_DONE(reqId, shmSlotIdx)` with
    partial-`write` + `-EINTR` retry.
- **Clean Shutdown**: `munmap(shmBase, shmTotalSize)` (if mapped), `close` all opened ANE fds,
  `exit_group(code)`.

Pure Lean 4 stdlib (zero `Lean.Loop.forIn` / `while`, zero `partial`/`unsafe`).
-/

namespace Vane.Elf

open Vane.Elf.AArch64
open Vane.Hwx
open Vane.Sections
open Vane.Backend.Partition
open Vane.VerifyChain
open Vane.VerifiedHwx
open Vane.UnifiedChain
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Drivers.AneH17

/-- Maximum loaded ANE program slots for `VaneServer` (`fds 0,1,2` = stdio, `fd 3` = `SHM_SLOT`,
    so `4..1023` leaves at most `1020` open ANE descriptors). -/
def MAX_SERVER_PROGRAM_SLOTS : Nat := 1020

/-- Maximum `SHM_SLOT` backing size (256 MiB), ensuring `ValidMmapAddr16K` is always satisfiable. -/
def MAX_SHM_BYTES : Nat := 256 * 1024 * 1024

/-- Number of ping-pong `SHM_SLOT` slots in `VaneServer` (`0` and `1`). -/
def SERVER_NUM_SHM_SLOTS : Nat := 2

/-!
`ServerConfigHeader` layout at fixed `CFG_VADDR = 0x400800` (19 × `u64` = 152 bytes):
- `+0x00` (`imm12=0`):  `devPathAddr`      (u64) — `"/dev/accel/accel0\0"`
- `+0x08` (`imm12=1`):  `numSlots`         (u64) — number of stage HWX programs (`1..1020`)
- `+0x10` (`imm12=2`):  `slotTableAddr`    (u64) — `slotTable[numSlots]`, 32 B each
- `+0x18` (`imm12=3`):  `numSteps`         (u64) — number of execution steps per frame (`>= 1`)
- `+0x20` (`imm12=4`):  `stepTableAddr`    (u64) — `stepTable[numSteps]`, 48 B each
- `+0x28` (`imm12=5`):  `inBase`           (u64) — contiguous `.bss` graph input frame buffer
- `+0x30` (`imm12=6`):  `totalInputBytes`  (u64) — input frame byte length (`> 0`, multiple of 64)
- `+0x38` (`imm12=7`):  `outBase`          (u64) — contiguous `.bss` graph output frame buffer
- `+0x40` (`imm12=8`):  `totalOutputBytes` (u64) — output frame byte length (`> 0`, multiple of 64)
- `+0x48` (`imm12=9`):  `outCopyTableAddr` (u64) — optional output gather `CopyOp[]` (`32 B` each)
- `+0x50` (`imm12=10`): `outCopyCount`     (u64) — number of output gather copy entries (`0` for direct)
- `+0x58` (`imm12=11`): `reqNonNaN`        (u64) — `0` or `1` (`ERR_FP16_NAN` guard enabled)
- `+0x60` (`imm12=12`): `slotFdsAddr`      (u64) — `.bss` `u64 slotFds[numSlots]`
- `+0x68` (`imm12=13`): `loadArgsAddr`     (u64) — `.bss` `H16LoadExtArgs` (248 B), followed at `+256` by `H16ExecArgs`
- `+0x70` (`imm12=14`): `reqNeNorm`        (u64) — `0` or `1` (`ERR_FP16_NENORM` guard enabled)
- `+0x78` (`imm12=15`): `reqBufAddr`       (u64) — `.bss` 64 B scratch (`reqBuf[32]` + `respBuf[32]`)
- `+0x80` (`imm12=16`): `shmSlotStride`    (u64) — `shmSlotLayout.slotStride`
- `+0x88` (`imm12=17`): `shmOutOffset`     (u64) — `shmSlotLayout.outOffset`
- `+0x90` (`imm12=18`): `shmTotalSize`     (u64) — `shmSlotLayout.totalSize`
-/

/-- Symbolic AArch64 assembly of the fixed persistent `VaneServer` `_start` entrypoint. -/
def serverStartAsmItems : List AsmItem :=
  -- Phase 0: Load persistent pointers from ServerConfigHeader at CFG_VADDR = 0x400800
  onnxPhase0InitAsm ++ (
  -- Phase 1: Startup — open /dev/accel/accel0 and H16_LOAD_EXT each program slot once
  serverOpenAneFdAsm x10 ++ ([
    -- Zero 248 bytes (31 u64 words) of H16LoadExtArgs at x23
    .op (.movReg64 x9 x23),
    .op (.movz64 x11 31#16 0#2),
    .label "zero_load_args",
    .op (.str64Imm xzr x9 0#12),
    .op (.addImm64 x9 x9 8#12),
    .op (.subImm64 x11 x11 1#12),
    .cbnzTo x11 "zero_load_args"
  ] ++ (
  onnxLoadSlotIoctlAsm ++ (
  -- Phase 1b: mmap inherited SHM_SLOT (fd = 3)
  serverMmapShmAsm 18#12 ++ (
  -- Phase 2 + 2b: Persistent Framed Request Loop (`ServerInv`) & FP16 Input-Domain Guards
  onnxReqLoopAndGuardsAsm ++ ([
    -- Phase 2c: Copy [inPtr, inPtr + totalInputBytes) -> BSS inBase (8-byte bulk loop)
    .op (.ldr64Imm x11 x19 5#12),           -- dst = inBase
    .op (.movReg64 x12 x15),                -- src = inPtr
    .op (.ldr64Imm x13 x19 6#12)            -- rem = totalInputBytes (multiple of 64)
  ] ++ (
  inlineCopy8LoopAsm "shm_in_copy_loop" "shm_in_copy_done" ++ ([
    -- Phase 3: Execute all numSteps H16_EXEC steps (reusing exact Elf64Emit step loop)
    .op (.movz64 x26 0#16 0#2),             -- stepIdx = 0
    .op (.ldr64Imm x27 x19 4#12),           -- stepPtr = stepTableAddr

    .label "step_loop",
    .op (.cmpReg64 x26 x25),
    .bCondTo .hs "steps_done",

    -- Optional pre-step copies (for .packed physical input surfaces)
    .op (.ldr64Imm x9 x27 3#12),            -- copyPtr = step.copyTableAddr
    .op (.ldr64Imm x10 x27 4#12),           -- copyRem = step.copyCount
    .label "step_copy_outer",
    .cbzTo x10 "step_copy_done",
    .op (.ldr64Imm x11 x9 0#12),            -- dst
    .op (.ldr64Imm x12 x9 1#12),            -- src
    .op (.ldr64Imm x13 x9 2#12)             -- byteLen (multiple of 8)
  ] ++ (
  inlineCopy8LoopAsm "step_copy_inner" "step_copy_next" ++ ([
    .op (.addImm64 x9 x9 32#12),
    .op (.subImm64 x10 x10 1#12),
    .bTo "step_copy_outer",

    .label "step_copy_done",
    -- Populate H16ExecArgs at execArgsAddr = x23 + 256
    .op (.addImm64 x15 x23 256#12),
    .op (.ldr64Imm x9 x27 1#12),            -- buffersPtr
    .op (.str64Imm x9 x15 0#12),            -- execArgs.buffersPtr (+0x00)
    .op (.ldr64Imm x9 x27 2#12),            -- bufCount (lo32), flags = 0 (hi32)
    .op (.str64Imm x9 x15 1#12)             -- execArgs.count / flags (+0x08..+0x0f)
  ] ++ (
  onnxExecSlotIoctlAsm ++ ([
    .op (.addImm64 x26 x26 1#12),
    .op (.addImm64 x27 x27 48#12),
    .bTo "step_loop",

    -- Phase 4: Optional output gather + copy BSS outBase -> SHM [outPtr, outPtr + totalOutputBytes)
    .label "steps_done",
    .op (.ldr64Imm x9 x19 9#12),            -- outCopyTableAddr
    .op (.ldr64Imm x10 x19 10#12),          -- outCopyCount
    .label "out_copy_outer",
    .cbzTo x10 "out_copy_done",
    .op (.ldr64Imm x11 x9 0#12),            -- dst
    .op (.ldr64Imm x12 x9 1#12),            -- src
    .op (.ldr64Imm x13 x9 2#12)             -- byteLen (multiple of 8)
  ] ++ (
  inlineCopy8LoopAsm "out_copy_inner" "out_copy_next" ++ ([
    .op (.addImm64 x9 x9 32#12),
    .op (.subImm64 x10 x10 1#12),
    .bTo "out_copy_outer",

    .label "out_copy_done"
  ] ++ (
  onnxOutSlotPtrAsm x11 ++ ([
    .op (.ldr64Imm x12 x19 7#12),           -- src = outBase
    .op (.ldr64Imm x13 x19 8#12)            -- rem = totalOutputBytes (multiple of 64)
  ] ++ (
  inlineCopy8LoopAsm "shm_out_copy_loop" "shm_out_copy_done" ++ (
  -- Phase 4 tail + Phase 4b: TAG_SLOT_DONE / TAG_ERR builders & 20-byte response writer
  onnxBuildSlotDoneAndErrRespAsm ++
  -- Phase 5: Clean Shutdown — munmap SHM_SLOT (if mapped), close ANE fds [0 .. x21), exit_group
  serverShutdownAsm x22 18#12))))))))))))))))))

/-- Pure ping-pong `SHM_SLOT` layout constructor for `(inBytes, outBytes)`. -/
def mkShmSlotLayout (inBytes outBytes : Nat) : ShmSlotLayout :=
  let outOffset := alignUpNat inBytes 64
  let slotStride := alignUpNat (outOffset + outBytes) 64
  let totalSize := alignUp16K (SERVER_NUM_SHM_SLOTS * slotStride)
  { numSlots   := SERVER_NUM_SHM_SLOTS
    slotStride := slotStride
    inOffset   := 0
    inBytes    := inBytes
    outOffset  := outOffset
    outBytes   := outBytes
    totalSize  := totalSize }

/-- Pure raw server ELF64 builder from a sealed `VerifiedUnifiedChain`, returning raw ELF bytes
    paired with the static `(reqNonNaN, reqNeNorm, shmSlotLayout)` metadata. -/
def compileChainToServerElfRaw (chain : VerifiedUnifiedChain) :
    Except String (ByteArray × CompiledOnnxServer) := do
  match chain.kind with
  | .spatialTile vt =>
    compileSpatialTiledToServerElfRaw chain vt
  | .dag vc =>
    let part := vc.part
    let numSlots := chain.stageHwx.size
    if numSlots == 0 then
      .error "compile-server-elf: chain has 0 stages"
    else if numSlots > MAX_SERVER_PROGRAM_SLOTS then
      .error s!"compile-server-elf: {numSlots} stages exceeds Linux server fd limit ({MAX_SERVER_PROGRAM_SLOTS})"
    else if part.stages.size != numSlots then
      .error s!"compile-server-elf: stage count mismatch ({part.stages.size} != {numSlots})"
    else if part.target == .h16 && numSlots > 1 then
      .error "compile-server-elf: multi-stage H16 is unsupported (H16 enforces 1-program-per-boot caveat; use --target h17)"
    else if part.inputs.isEmpty then
      .error "compile-server-elf: graph has 0 runtime inputs"
    else if part.outputs.isEmpty then
      .error "compile-server-elf: graph has 0 outputs"
    else do
      -- 1. Assemble fixed persistent server `_start` and verify it fits before `CFG_OFFSET = 0x800`
      let startInsns ← assemble serverStartAsmItems
      let startBytes := encodeInstrs startInsns
      if ENTRY_OFFSET + startBytes.size > CFG_OFFSET then
        .error s!"compile-server-elf: internal error: _start ({startBytes.size}B) overflows CFG_OFFSET ({CFG_OFFSET})"

      -- 2. Lay out Segment 0 `.rodata` prefix (19-u64 header + devPath + constantsBlob)
      let hdrEnd := CFG_OFFSET + 19 * 8           -- 0x898
      let devPathOff := hdrEnd
      let afterDevPath := devPathOff + ABI_ANE_DEV_PATH.toUTF8.size + 1
      let constRodataOff := alignUpNat afterDevPath 64
      let afterConst := constRodataOff + part.constantsBlob.size

      -- 3. Plan `.bss` layout (relative to `seg1Vaddr`) & stage execution descriptors
      let slotFdsBssOff : Nat := 0
      let loadArgsBssOff := alignUpNat (numSlots * 8) 64
      let reqBufBssOff := alignUpNat (loadArgsBssOff + 320) 64
      let inBaseBssOff := alignUpNat (reqBufBssOff + 64) 64
      let (inLayout, afterInputsBss) ← validateGraphInputsAux part.inputs.toList inBaseBssOff []
      let totalInputBytes := afterInputsBss - inBaseBssOff
      if totalInputBytes == 0 || totalInputBytes > MAX_RW_BYTES then
        .error s!"compile-server-elf: totalInputBytes {totalInputBytes} out of range (1..{MAX_RW_BYTES})"

      let (stageOutBss, steps, afterStagesBss) ←
        planStagesAux constRodataOff part.constantsBlob.size inLayout part.stages chain.stageHwx
          0 afterInputsBss [] []
      if steps.isEmpty then
        .error "compile-server-elf: chain has 0 execution steps"

      let (outBaseBssOff, totalOutputBytes, outCopies, totalBssUsed) ←
        match part.outputs.toList with
        | [o] =>
          let (srcBssOff, sz) ← resolveGraphOutputBss part.stages stageOutBss o
          .ok (srcBssOff, sz, [], afterStagesBss)
        | outs =>
          let gatherBase := alignUpNat afterStagesBss 64
          let (cps, totOut) ← planGraphOutputsAux part.stages stageOutBss outs gatherBase [] 0
          .ok (gatherBase, totOut, cps, gatherBase + totOut)

      if totalOutputBytes == 0 || totalOutputBytes > MAX_RW_BYTES then
        .error s!"compile-server-elf: totalOutputBytes {totalOutputBytes} out of range (1..{MAX_RW_BYTES})"

      -- 4. Compute ping-pong `SHM_SLOT` layout and enforce 256 MiB ceiling
      let shmLayout := mkShmSlotLayout totalInputBytes totalOutputBytes
      if shmLayout.totalSize == 0 || shmLayout.totalSize > MAX_SHM_BYTES then
        .error s!"compile-server-elf: shmTotalSize {shmLayout.totalSize} out of range (1..{MAX_SHM_BYTES})"

      -- 5. Lay out remaining Segment 0 `.rodata` tables to determine exact `seg0Len` and `seg1Vaddr`
      let (slotLayouts, afterSlotBlobs) := layoutSlotsRodataAux chain.stageHwx 0 afterConst []
      let slotTableOff := alignUpNat afterSlotBlobs 8
      let afterSlotTable := slotTableOff + numSlots * 32
      let (stepLayouts, afterStepPayloads) := layoutStepsRodataAux steps afterSlotTable []
      let stepTableOff := alignUpNat afterStepPayloads 8
      let afterStepTable := stepTableOff + stepLayouts.length * 48
      let (outCopyTableOff, seg0Len) :=
        if outCopies.isEmpty then (0, afterStepTable)
        else
          let oco := alignUpNat afterStepTable 8
          (oco, oco + outCopies.length * 32)

      let seg1Vaddr := alignUpNat (SEG0_VADDR + seg0Len) PAGE_ALIGN
      let seg1MemSz := alignUpNat (Nat.max 1 totalBssUsed) PAGE_ALIGN
      if seg1Vaddr + seg1MemSz > MAX_USER_END then
        .error s!"compile-server-elf: virtual address end 0x{Nat.toDigits 16 (seg1Vaddr + seg1MemSz) |> String.ofList} exceeds limit"

      -- 6. Emit Segment 0 bytes
      let reqNonNaN := unifiedChainRequiresNonNaNInputs chain
      let reqNeNorm := unifiedChainRequiresNeNormInputs chain

      let buf := ByteArray.emptyWithCapacity seg0Len
      let buf := emitElfHeader buf
      let buf := emitPhdr buf 5 0 SEG0_VADDR seg0Len seg0Len        -- PT_LOAD RX
      let buf := emitPhdr buf 6 0 seg1Vaddr 0 seg1MemSz             -- PT_LOAD RW (.bss)
      let buf := pushZeroBytes buf (ENTRY_OFFSET - buf.size)
      let buf := buf ++ startBytes
      let buf := pushZeroBytes buf (CFG_OFFSET - buf.size)

      -- ServerConfigHeader (19 u64s at CFG_VADDR = 0x400800)
      let buf := pushU64LE buf (SEG0_VADDR + devPathOff)            -- +0x00 devPathAddr
      let buf := pushU64LE buf numSlots                             -- +0x08 numSlots
      let buf := pushU64LE buf (SEG0_VADDR + slotTableOff)          -- +0x10 slotTableAddr
      let buf := pushU64LE buf stepLayouts.length                   -- +0x18 numSteps
      let buf := pushU64LE buf (SEG0_VADDR + stepTableOff)          -- +0x20 stepTableAddr
      let buf := pushU64LE buf (seg1Vaddr + inBaseBssOff)           -- +0x28 inBase
      let buf := pushU64LE buf totalInputBytes                      -- +0x30 totalInputBytes
      let buf := pushU64LE buf (seg1Vaddr + outBaseBssOff)          -- +0x38 outBase
      let buf := pushU64LE buf totalOutputBytes                     -- +0x40 totalOutputBytes
      let buf := pushU64LE buf (if outCopies.isEmpty then 0 else SEG0_VADDR + outCopyTableOff)
      let buf := pushU64LE buf outCopies.length                     -- +0x50 outCopyCount
      let buf := pushU64LE buf (if reqNonNaN then 1 else 0)         -- +0x58 reqNonNaN
      let buf := pushU64LE buf (seg1Vaddr + slotFdsBssOff)          -- +0x60 slotFdsAddr
      let buf := pushU64LE buf (seg1Vaddr + loadArgsBssOff)         -- +0x68 loadArgsAddr
      let buf := pushU64LE buf (if reqNeNorm then 1 else 0)         -- +0x70 reqNeNorm
      let buf := pushU64LE buf (seg1Vaddr + reqBufBssOff)           -- +0x78 reqBufAddr
      let buf := pushU64LE buf shmLayout.slotStride                 -- +0x80 shmSlotStride
      let buf := pushU64LE buf shmLayout.outOffset                  -- +0x88 shmOutOffset
      let buf := pushU64LE buf shmLayout.totalSize                  -- +0x90 shmTotalSize

      -- .rodata payloads
      let buf := pushCString buf ABI_ANE_DEV_PATH
      let buf := padToAlign buf 64
      let buf := buf ++ part.constantsBlob
      let buf := emitSlotBlobsAux buf chain.stageHwx slotLayouts 0
      let buf := padToAlign buf 8
      let buf := emitSlotTableAux buf slotLayouts
      let buf := emitStepPayloadsAux buf seg1Vaddr stepLayouts
      let buf := padToAlign buf 8
      let buf := emitStepTableAux buf stepLayouts
      let buf :=
        if outCopies.isEmpty then buf
        else emitCopyOpsAux (padToAlign buf 8) seg1Vaddr outCopies

      if buf.size != seg0Len then
        .error s!"compile-server-elf: internal layout size mismatch ({buf.size} != {seg0Len})"
      else
        let srv : CompiledOnnxServer := {
          elfBytes      := buf.data.toList.map fun b => BitVec.ofNat 8 b.toNat
          reqNonNaN     := reqNonNaN
          reqNeNorm     := reqNeNorm
          shmSlotLayout := shmLayout
        }
        .ok (buf, srv)

/-- Top-level pure ONNX → persistent `VaneServer` static `aarch64-linux` ELF64 compiler
    matching the exact signature of `Vane.Spec.S_compileOnnxToServerElf_e2e_sound`. -/
def compileOnnxToServerElf (rawOnnx : ByteArray) (opts : CompileOnnxOpts := {}) :
    Except String Vane.Spec.CompiledOnnxServer := do
  let chain ← compileOnnxBytes rawOnnx opts
  let (_, srv) ← compileChainToServerElfRaw chain
  pure srv

end Vane.Elf
