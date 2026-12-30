module

public import Vane.Proofs.Elf.Core.Plan
public import Vane.Proofs.Elf.Server.Decode
import all Vane.Proofs.Elf.Core.Loader
import all Vane.Proofs.Elf.Core.Plan
import all Vane.Proofs.Elf.Server.Decode

public section

/-!
# Persistent `VaneServer` ELF64 Layout, Plan, Parse & 16 KiB Page Safety (`Vane.Proofs.Elf.ServerLayout`)

Proves:
1. `CompiledServerLayout` & `CompiledServerPlan` + `compileChainToServerElfRaw_plan` (reusing
   all shared `.rodata`/stage/output extraction theorems from `Layout.lean` and `Plan.lean`).
2. `serverSeg0Region`, `serverSeg1Region`, `serverElfImage`, `serverElfImage_wellFormed`, and
   `serverElfImage_parse` (`Arm64.Process.ElfImage.parse srv.elfBytes = .ok (serverElfImage L)`).
3. `serverElf_check16KPageSafe` and `compileChainToServerElfRaw_elf16KPageSafe`
   (`Elf16KPageSafe srv.elfBytes`).
-/

namespace Vane.Proofs.Elf.ServerLayout

open AsmCore
open AsmCore.Process
open Arm64
open Arm64.Process
open Vane.Hwx
open Vane.Sections
open Vane.Verify
open Vane.Backend.Partition
open Vane.VerifyChain
open Vane.VerifiedHwx
open Vane.UnifiedChain
open Vane.Elf
open Vane.Elf.AArch64
open Vane.Spec
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Proofs.Elf.Decode
open Vane.Proofs.Elf.ServerDecode
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Loader
open Vane.Proofs.Elf.Plan

-- ============================================================================
-- 1. `CompiledServerLayout` & `CompiledServerPlan`
-- ============================================================================

/-- Complete Segment 0 & Segment 1 layout witness for `compileChainToServerElfRaw chain = .ok (buf, srv)`. -/
structure CompiledServerLayout (chain : VerifiedUnifiedChain) (buf : ByteArray) (srv : CompiledOnnxServer) where
  numSlots : Nat
  numSlots_eq : numSlots = chain.stageHwx.size
  numSlots_pos : 0 < numSlots
  numSlots_le : numSlots ≤ MAX_SERVER_PROGRAM_SLOTS
  devPathOff : Nat
  devPathOff_eq : devPathOff = CFG_OFFSET + 19 * 8
  constRodataOff : Nat
  constantsBlob : ByteArray
  slotFdsBssOff : Nat
  loadArgsBssOff : Nat
  reqBufBssOff : Nat
  inBaseBssOff : Nat
  totalInputBytes : Nat
  totalInputBytes_pos : 0 < totalInputBytes
  totalInputBytes_le : totalInputBytes ≤ MAX_RW_BYTES
  outBaseBssOff : Nat
  totalOutputBytes : Nat
  totalOutputBytes_pos : 0 < totalOutputBytes
  totalOutputBytes_le : totalOutputBytes ≤ MAX_RW_BYTES
  reqNonNaN : Bool
  reqNeNorm : Bool
  shmLayout : ShmSlotLayout
  shmLayout_eq : srv.shmSlotLayout = shmLayout
  shmLayout_wf : shmSlotLayoutWellFormed shmLayout
  shmTotalSize_pos : 0 < shmLayout.totalSize
  shmTotalSize_le : shmLayout.totalSize ≤ MAX_SHM_BYTES
  slots : List ElfSlotLayout
  slots_len : slots.length = numSlots
  slotTableOff : Nat
  steps : List ElfStepLayout
  steps_nonempty : 0 < steps.length
  stepTableOff : Nat
  outCopies : List ElfCopyOp
  outCopyTableOff : Nat
  totalBssUsed : Nat
  seg0Len : Nat
  seg1Vaddr : Nat
  seg1MemSz : Nat
  buf_size : buf.size = seg0Len
  elfBytes_eq : srv.elfBytes = baBytes buf
  reqNonNaN_srv : srv.reqNonNaN = reqNonNaN
  reqNeNorm_srv : srv.reqNeNorm = reqNeNorm
  seg0Len_ge_hdr : CFG_OFFSET + 19 * 8 ≤ seg0Len
  seg1Vaddr_eq : seg1Vaddr = alignUp (SEG0_VADDR + seg0Len) PAGE_ALIGN
  seg1MemSz_eq : seg1MemSz = alignUp (Nat.max 1 totalBssUsed) PAGE_ALIGN
  userEnd_le : seg1Vaddr + seg1MemSz ≤ MAX_USER_END
  ehdr_at : BytesAt srv.elfBytes 0 elfHeaderBytes
  phdr0_at : BytesAt srv.elfBytes 64 (phdrBytes 5 0 SEG0_VADDR seg0Len seg0Len)
  phdr1_at : BytesAt srv.elfBytes 120 (phdrBytes 6 0 seg1Vaddr 0 seg1MemSz)
  text_at : BytesAt srv.elfBytes ENTRY_OFFSET (baBytes (encodeInstrs serverStartInstrs))
  cfg_fields : List Nat
  cfg_fields_eq : cfg_fields =
    [ SEG0_VADDR + devPathOff, numSlots, SEG0_VADDR + slotTableOff, steps.length,
      SEG0_VADDR + stepTableOff, seg1Vaddr + inBaseBssOff, totalInputBytes,
      seg1Vaddr + outBaseBssOff, totalOutputBytes,
      if outCopies.isEmpty then 0 else SEG0_VADDR + outCopyTableOff,
      outCopies.length, if reqNonNaN then 1 else 0,
      seg1Vaddr + slotFdsBssOff, seg1Vaddr + loadArgsBssOff,
      if reqNeNorm then 1 else 0, seg1Vaddr + reqBufBssOff,
      shmLayout.slotStride, shmLayout.outOffset, shmLayout.totalSize ]
  cfg_at : ∀ k (hk : k < cfg_fields.length),
    BytesAt srv.elfBytes (CFG_OFFSET + 8 * k) (u64BytesLE (cfg_fields[k]'hk))
  devPath_at : BytesAt srv.elfBytes devPathOff (baBytes ABI_ANE_DEV_PATH.toUTF8 ++ [0#8])
  constBlob_at : BytesAt srv.elfBytes constRodataOff (baBytes constantsBlob)
  slot_blobs_at : ∀ i (hi : i < slots.length) (hvh : i < chain.stageHwx.size),
    let lay := slots[i]'hi
    let vh := chain.stageHwx[i]'hvh
    lay.hwxSize = vh.hwx.size ∧
    lay.genSize = vh.sections.generic.size ∧
    lay.opSize = vh.sections.operation.size ∧
    lay.procSize = vh.sections.procedure.size ∧
    lay.tpropSize = vh.sections.textProperties.size ∧
    BytesAt srv.elfBytes lay.hwxOff (baBytes vh.hwx) ∧
    BytesAt srv.elfBytes lay.genOff (baBytes vh.sections.generic) ∧
    BytesAt srv.elfBytes lay.opOff (baBytes vh.sections.operation) ∧
    BytesAt srv.elfBytes lay.procOff (baBytes vh.sections.procedure) ∧
    BytesAt srv.elfBytes lay.tpropOff (baBytes vh.sections.textProperties) ∧
    BytesAt srv.elfBytes lay.secTableOff
      (h16SectionBytes 1 lay.genSize (SEG0_VADDR + lay.genOff) ++
       h16SectionBytes 2 lay.opSize (SEG0_VADDR + lay.opOff) ++
       h16SectionBytes 3 lay.procSize (SEG0_VADDR + lay.procOff) ++
       h16SectionBytes 4 lay.tpropSize (SEG0_VADDR + lay.tpropOff))
  slotTable_at : ∀ i (hi : i < slots.length),
    BytesAt srv.elfBytes (slotTableOff + 32 * i) (slotTableEntryBytes (slots[i]'hi))
  step_payloads_at : ∀ i (hi : i < steps.length),
    let lay := steps[i]'hi
    lay.bufCount = lay.bufs.length ∧
    lay.copyCount = lay.copies.length ∧
    (∀ j (hj : j < lay.bufs.length),
      BytesAt srv.elfBytes (lay.bufTableOff + 16 * j) (bufSpecEntryBytes seg1Vaddr (lay.bufs[j]'hj))) ∧
    (∀ j (hj : j < lay.copies.length),
      BytesAt srv.elfBytes (lay.copyTableOff + 32 * j) (copyOpEntryBytes seg1Vaddr (lay.copies[j]'hj)))
  stepTable_at : ∀ i (hi : i < steps.length),
    BytesAt srv.elfBytes (stepTableOff + 48 * i) (stepTableEntryBytes (steps[i]'hi))
  outCopyTable_at : ∀ i (hi : i < outCopies.length),
    BytesAt srv.elfBytes (outCopyTableOff + 32 * i) (copyOpEntryBytes seg1Vaddr (outCopies[i]'hi))

/-- Complete semantic DAG plan for a compiled persistent `VaneServer` ELF64. -/
structure CompiledServerPlan (chain : VerifiedUnifiedChain) (buf : ByteArray) (srv : CompiledOnnxServer) where
  vc : VerifiedChain
  kind_eq : chain.kind = .dag vc
  L : CompiledServerLayout chain buf srv
  stages_size : vc.part.stages.size = L.numSlots
  h16_single_stage : vc.part.target = .h16 → L.numSlots = 1
  constantsBlob_eq : L.constantsBlob = vc.part.constantsBlob
  slotFdsBssOff_eq : L.slotFdsBssOff = 0
  loadArgsBssOff_eq : L.loadArgsBssOff = alignUp (L.numSlots * 8) 64
  reqBufBssOff_eq : L.reqBufBssOff = alignUp (L.loadArgsBssOff + 320) 64
  inBaseBssOff_eq : L.inBaseBssOff = alignUp (L.reqBufBssOff + 64) 64
  reqNonNaN_eq : L.reqNonNaN = unifiedChainRequiresNonNaNInputs chain
  reqNeNorm_eq : L.reqNeNorm = unifiedChainRequiresNeNormInputs chain
  shmLayout_mk : L.shmLayout = mkShmSlotLayout L.totalInputBytes L.totalOutputBytes
  inLayout : List (Nat × Nat)
  inLayout_len : inLayout.length = vc.part.inputs.size
  inLayout_spec : ∀ i (hi : i < vc.part.inputs.size),
    let p := inLayout[i]'(inLayout_len ▸ hi)
    p.2 = (vc.part.inputs[i]'hi).bytes ∧ 0 < p.2 ∧ p.2 % 64 = 0 ∧
    p.1 = L.inBaseBssOff + ((inLayout.take i).map Prod.snd).sum
  totalInputBytes_eq : L.totalInputBytes = (inLayout.map Prod.snd).sum
  stageOutBss : List (Nat × Nat)
  stageOutBss_len : stageOutBss.length = L.numSlots
  stageEndBss : List Nat
  stageEndBss_len : stageEndBss.length = L.numSlots
  steps_len : L.steps.length = L.numSlots
  afterStagesBss : Nat
  afterInputs_le_afterStages : L.inBaseBssOff + L.totalInputBytes ≤ afterStagesBss
  afterStages_le_totalBss : afterStagesBss ≤ L.totalBssUsed
  stage_plan : ∀ i (hi : i < L.numSlots),
    let vh := chain.stageHwx[i]'(L.numSlots_eq ▸ hi)
    let st := vc.part.stages[i]'(stages_size ▸ hi)
    let lay := L.steps[i]'(steps_len ▸ hi)
    let (outOff, outSpan) := stageOutBss[i]'(stageOutBss_len ▸ hi)
    let endOff := stageEndBss[i]'(stageEndBss_len ▸ hi)
    let startOff := if i = 0 then L.inBaseBssOff + L.totalInputBytes
                    else stageEndBss[i - 1]'(by omega)
    2 ≤ vh.info.surfaces.size ∧ vh.info.surfaces.size ≤ 4 ∧
    0 < vh.hwx.size ∧ vh.hwx.size ≤ maxFileSize ∧
    SectionBytesValid vh.sections.generic ∧
    SectionBytesValid vh.sections.operation ∧
    SectionBytesValid vh.sections.procedure ∧
    SectionBytesValid vh.sections.textProperties ∧
    startOff ≤ outOff ∧ 0 < outSpan ∧ outSpan % 64 = 0 ∧ outOff + outSpan ≤ endOff ∧
    endOff ≤ afterStagesBss ∧
    lay.slotIdx = i ∧
    StageSurfsMatched L.constRodataOff vc.part.constantsBlob.size inLayout vc.part.stages
      stageOutBss i outOff outSpan st.inputRefs vh.info.surfaces.toList 0 0 (outOff + outSpan) endOff
      lay.bufs lay.copies
  out_plan : OutputBssPlan vc.part.stages stageOutBss afterStagesBss
    L.outBaseBssOff L.totalOutputBytes L.totalBssUsed vc.part.outputs.toList L.outCopies

/-- Segment 1 `.bss` virtual address at byte offset `off` inside a server ELF. -/
@[expose] def srvBssAddr {chain buf srv} (L : CompiledServerLayout chain buf srv) (off : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (L.seg1Vaddr + off)

theorem srvBssAddr_add {chain buf srv} (L : CompiledServerLayout chain buf srv) (off d : Nat) :
    srvBssAddr L off + BitVec.ofNat 64 d = srvBssAddr L (off + d) := by
  unfold srvBssAddr; rw [bv64_add_ofNat, Nat.add_assoc]

/-- `H16Buffer` descriptor decoded from an `ElfBufSpec` under server layout `L`. -/
@[expose] def srvBufSpecToH16Buffer {chain buf srv} (L : CompiledServerLayout chain buf srv) (b : ElfBufSpec) :
    H16Buffer :=
  { ptr := if b.inRodata then rodataAddr b.offset else srvBssAddr L b.offset
    size := BitVec.ofNat 64 b.size }

/-- Factored Segment 0 tail matching `compileChainToServerElfRaw` definitionally. -/
private def emitServerSeg0Tail (chain : VerifiedUnifiedChain) (part : PartitionedProgram)
    (startBytes : ByteArray) (inBaseBssOff totalInputBytes : Nat)
    (steps : List StepSpec) (outBaseBssOff totalOutputBytes : Nat)
    (outCopies : List CopyOpSpec) (totalBssUsed : Nat) :
    Except String (ByteArray × CompiledOnnxServer) :=
  let numSlots := chain.stageHwx.size
  let devPathOff := CFG_OFFSET + 19 * 8
  let afterConst := alignUpNat (devPathOff + ABI_ANE_DEV_PATH.toUTF8.size + 1) 64 + part.constantsBlob.size
  let loadArgsBssOff := alignUpNat (numSlots * 8) 64
  let reqBufBssOff := alignUpNat (loadArgsBssOff + 320) 64
  if totalOutputBytes == 0 || totalOutputBytes > MAX_RW_BYTES then
    .error s!"compile-server-elf: totalOutputBytes {totalOutputBytes} out of range (1..{MAX_RW_BYTES})"
  else
    let shmLayout := mkShmSlotLayout totalInputBytes totalOutputBytes
    if shmLayout.totalSize == 0 || shmLayout.totalSize > MAX_SHM_BYTES then
      .error s!"compile-server-elf: shmTotalSize {shmLayout.totalSize} out of range (1..{MAX_SHM_BYTES})"
    else
      let (slotLayouts, afterSlotBlobs) := layoutSlotsRodataAux chain.stageHwx 0 afterConst []
      let slotTableOff := alignUpNat afterSlotBlobs 8
      let afterSlotTable := slotTableOff + numSlots * 32
      let (stepLayouts, afterStepPayloads) := layoutStepsRodataAux steps afterSlotTable []
      let stepTableOff := alignUpNat afterStepPayloads 8
      let afterStepTable := stepTableOff + stepLayouts.length * 48
      let (outCopyTableOff, seg0Len) :=
        if outCopies.isEmpty then (0, afterStepTable)
        else let oco := alignUpNat afterStepTable 8; (oco, oco + outCopies.length * 32)
      let seg1Vaddr := alignUpNat (SEG0_VADDR + seg0Len) PAGE_ALIGN
      let seg1MemSz := alignUpNat (Nat.max 1 totalBssUsed) PAGE_ALIGN
      if seg1Vaddr + seg1MemSz > MAX_USER_END then
        .error s!"compile-server-elf: virtual address end 0x{Nat.toDigits 16 (seg1Vaddr + seg1MemSz) |> String.ofList} exceeds limit"
      else
        let reqNonNaN := unifiedChainRequiresNonNaNInputs chain
        let reqNeNorm := unifiedChainRequiresNeNormInputs chain
        let buf := emitElfHeader (ByteArray.emptyWithCapacity seg0Len)
        let buf := emitPhdr (emitPhdr buf 5 0 SEG0_VADDR seg0Len seg0Len) 6 0 seg1Vaddr 0 seg1MemSz
        let buf := pushZeroBytes buf (ENTRY_OFFSET - buf.size)
        let buf := buf ++ startBytes
        let buf := pushZeroBytes buf (CFG_OFFSET - buf.size)
        let buf := pushU64LE buf (SEG0_VADDR + devPathOff)
        let buf := pushU64LE buf numSlots
        let buf := pushU64LE buf (SEG0_VADDR + slotTableOff)
        let buf := pushU64LE buf stepLayouts.length
        let buf := pushU64LE buf (SEG0_VADDR + stepTableOff)
        let buf := pushU64LE buf (seg1Vaddr + inBaseBssOff)
        let buf := pushU64LE buf totalInputBytes
        let buf := pushU64LE buf (seg1Vaddr + outBaseBssOff)
        let buf := pushU64LE buf totalOutputBytes
        let buf := pushU64LE buf (if outCopies.isEmpty then 0 else SEG0_VADDR + outCopyTableOff)
        let buf := pushU64LE buf outCopies.length
        let buf := pushU64LE buf (if reqNonNaN then 1 else 0)
        let buf := pushU64LE buf (seg1Vaddr + 0)
        let buf := pushU64LE buf (seg1Vaddr + loadArgsBssOff)
        let buf := pushU64LE buf (if reqNeNorm then 1 else 0)
        let buf := pushU64LE buf (seg1Vaddr + reqBufBssOff)
        let buf := pushU64LE buf shmLayout.slotStride
        let buf := pushU64LE buf shmLayout.outOffset
        let buf := pushU64LE buf shmLayout.totalSize
        let buf := padToAlign (pushCString buf ABI_ANE_DEV_PATH) 64 ++ part.constantsBlob
        let buf := emitSlotTableAux (padToAlign (emitSlotBlobsAux buf chain.stageHwx slotLayouts 0) 8) slotLayouts
        let buf := emitStepTableAux (padToAlign (emitStepPayloadsAux buf seg1Vaddr stepLayouts) 8) stepLayouts
        let buf := if outCopies.isEmpty then buf else emitCopyOpsAux (padToAlign buf 8) seg1Vaddr outCopies
        if buf.size != seg0Len then
          .error s!"compile-server-elf: internal layout size mismatch ({buf.size} != {seg0Len})"
        else
          .ok (buf, { elfBytes := buf.data.toList.map fun b => BitVec.ofNat 8 b.toNat
                      reqNonNaN := reqNonNaN
                      reqNeNorm := reqNeNorm
                      shmSlotLayout := shmLayout })

private theorem emitServerSeg0Tail_layout {chain : VerifiedUnifiedChain}
    {part : PartitionedProgram} {bufOut : ByteArray} {srv : CompiledOnnxServer}
    {startBytes : ByteArray} {inBaseBssOff totalInputBytes : Nat}
    {steps : List StepSpec} {outBaseBssOff totalOutputBytes : Nat}
    {outCopies : List CopyOpSpec} {totalBssUsed : Nat}
    (hStartEq : startBytes = encodeInstrs serverStartInstrs)
    (hStartSz : startBytes.size = 1112)
    (hnsPos : 0 < chain.stageHwx.size) (hnsMax : chain.stageHwx.size ≤ MAX_SERVER_PROGRAM_SLOTS)
    (hInPos : 0 < totalInputBytes) (hInLe : totalInputBytes ≤ MAX_RW_BYTES)
    (hStepsNe : steps ≠ [])
    (h : emitServerSeg0Tail chain part startBytes inBaseBssOff totalInputBytes steps
      outBaseBssOff totalOutputBytes outCopies totalBssUsed = .ok (bufOut, srv)) :
    ∃ L : CompiledServerLayout chain bufOut srv,
      L.constRodataOff = alignUpNat (CFG_OFFSET + 19 * 8 + ABI_ANE_DEV_PATH.toUTF8.size + 1) 64 ∧
      L.constantsBlob = part.constantsBlob ∧ L.slotFdsBssOff = 0 ∧
      L.loadArgsBssOff = alignUp (chain.stageHwx.size * 8) 64 ∧
      L.reqBufBssOff = alignUp (alignUp (chain.stageHwx.size * 8) 64 + 320) 64 ∧
      L.inBaseBssOff = inBaseBssOff ∧ L.totalInputBytes = totalInputBytes ∧
      L.outBaseBssOff = outBaseBssOff ∧ L.totalOutputBytes = totalOutputBytes ∧
      L.totalBssUsed = totalBssUsed ∧
      L.reqNonNaN = unifiedChainRequiresNonNaNInputs chain ∧
      L.reqNeNorm = unifiedChainRequiresNeNormInputs chain ∧
      L.shmLayout = mkShmSlotLayout totalInputBytes totalOutputBytes ∧
      L.steps.map (fun l => (l.slotIdx, l.bufs, l.copies)) =
        steps.map (fun s => (s.slotIdx, s.bufs.map toElfBufSpec, s.copies.map toElfCopyOp)) ∧
      L.outCopies = outCopies.map toElfCopyOp := by
  unfold emitServerSeg0Tail at h; dsimp only [] at h
  let numSlots := chain.stageHwx.size; let devPathOff := CFG_OFFSET + 19 * 8
  let afterDevPath := devPathOff + ABI_ANE_DEV_PATH.toUTF8.size + 1
  let constRodataOff := alignUpNat afterDevPath 64; let afterConst := constRodataOff + part.constantsBlob.size
  let loadArgsBssOff := alignUpNat (numSlots * 8) 64
  let reqBufBssOff := alignUpNat (loadArgsBssOff + 320) 64
  rcases Layout.except_ite_ok h with ⟨hOutBounds, h⟩
  let shmLayout := mkShmSlotLayout totalInputBytes totalOutputBytes
  rcases Layout.except_ite_ok h with ⟨hShmBounds, h⟩
  let slotPair := layoutSlotsRodataAux chain.stageHwx 0 afterConst []
  let slotLayouts := slotPair.1; let afterSlotBlobs := slotPair.2
  let slotTableOff := alignUpNat afterSlotBlobs 8; let afterSlotTable := slotTableOff + numSlots * 32
  let stepPair := layoutStepsRodataAux steps afterSlotTable []
  let stepLayouts := stepPair.1; let afterStepPayloads := stepPair.2
  let stepTableOff := alignUpNat afterStepPayloads 8; let afterStepTable := stepTableOff + stepLayouts.length * 48
  let outCopyPair :=
    if outCopies.isEmpty then (0, afterStepTable)
    else (alignUpNat afterStepTable 8, alignUpNat afterStepTable 8 + outCopies.length * 32)
  let outCopyTableOff := outCopyPair.1; let seg0Len := outCopyPair.2
  let seg1Vaddr := alignUpNat (SEG0_VADDR + seg0Len) PAGE_ALIGN
  let seg1MemSz := alignUpNat (Nat.max 1 totalBssUsed) PAGE_ALIGN
  rcases Layout.except_ite_ok h with ⟨hEndLe, h⟩
  let reqNonNaN := unifiedChainRequiresNonNaNInputs chain
  let reqNeNorm := unifiedChainRequiresNeNormInputs chain
  let b1 := emitElfHeader (ByteArray.emptyWithCapacity seg0Len)
  let b2 := emitPhdr b1 5 0 SEG0_VADDR seg0Len seg0Len
  let b3 := emitPhdr b2 6 0 seg1Vaddr 0 seg1MemSz
  let b4 := pushZeroBytes b3 (ENTRY_OFFSET - b3.size)
  let b5 := b4 ++ startBytes; let b6 := pushZeroBytes b5 (CFG_OFFSET - b5.size)
  let cfgVals : List Nat :=
    [ SEG0_VADDR + devPathOff, numSlots, SEG0_VADDR + slotTableOff, stepLayouts.length,
      SEG0_VADDR + stepTableOff, seg1Vaddr + inBaseBssOff, totalInputBytes,
      seg1Vaddr + outBaseBssOff, totalOutputBytes,
      if outCopies.isEmpty then 0 else SEG0_VADDR + outCopyTableOff,
      outCopies.length, if reqNonNaN then 1 else 0,
      seg1Vaddr + 0, seg1Vaddr + loadArgsBssOff,
      if reqNeNorm then 1 else 0, seg1Vaddr + reqBufBssOff,
      shmLayout.slotStride, shmLayout.outOffset, shmLayout.totalSize ]
  let bCfg :=
    pushU64LE (pushU64LE (pushU64LE (pushU64LE (pushU64LE (pushU64LE (pushU64LE
    (pushU64LE (pushU64LE (pushU64LE (pushU64LE (pushU64LE (pushU64LE (pushU64LE
    (pushU64LE (pushU64LE (pushU64LE (pushU64LE (pushU64LE b6
      (SEG0_VADDR + devPathOff)) numSlots) (SEG0_VADDR + slotTableOff)) stepLayouts.length)
      (SEG0_VADDR + stepTableOff)) (seg1Vaddr + inBaseBssOff)) totalInputBytes)
      (seg1Vaddr + outBaseBssOff)) totalOutputBytes)
      (if outCopies.isEmpty then 0 else SEG0_VADDR + outCopyTableOff)) outCopies.length)
      (if reqNonNaN then 1 else 0)) (seg1Vaddr + 0)) (seg1Vaddr + loadArgsBssOff))
      (if reqNeNorm then 1 else 0)) (seg1Vaddr + reqBufBssOff))
      shmLayout.slotStride) shmLayout.outOffset) shmLayout.totalSize
  let bDev := pushCString bCfg ABI_ANE_DEV_PATH; let bConstPad := padToAlign bDev 64
  let bConst := bConstPad ++ part.constantsBlob
  let bSlots := emitSlotBlobsAux bConst chain.stageHwx slotLayouts 0
  let bSlotTblPad := padToAlign bSlots 8; let bSlotTbl := emitSlotTableAux bSlotTblPad slotLayouts
  let bSteps := emitStepPayloadsAux bSlotTbl seg1Vaddr stepLayouts
  let bStepTblPad := padToAlign bSteps 8; let bStepTbl := emitStepTableAux bStepTblPad stepLayouts
  let bFinal :=
    if outCopies.isEmpty then bStepTbl
    else emitCopyOpsAux (padToAlign bStepTbl 8) seg1Vaddr outCopies
  rcases Layout.except_ite_ok h with ⟨hFinalSz, h⟩
  have hBufEq : bufOut = bFinal := by cases h; rfl
  have hSrvEq : srv = { elfBytes := baBytes bFinal, reqNonNaN := reqNonNaN,
                        reqNeNorm := reqNeNorm, shmSlotLayout := shmLayout } := by cases h; rfl
  have hElfByteList : srv.elfBytes = baBytes bFinal := by rw [hSrvEq]
  have hb0 : baBytes (ByteArray.emptyWithCapacity seg0Len) = [] := by
    have hd : (ByteArray.emptyWithCapacity seg0Len).data = #[] := rfl; simp [baBytes, hd]
  have hb1 : baBytes b1 = elfHeaderBytes := by simp [b1, baBytes_emitElfHeader, hb0]
  have hb2 : baBytes b2 = elfHeaderBytes ++ phdrBytes 5 0 SEG0_VADDR seg0Len seg0Len := by simp [b2, baBytes_emitPhdr, hb1]
  have hb3 : baBytes b3 = elfHeaderBytes ++ phdrBytes 5 0 SEG0_VADDR seg0Len seg0Len ++ phdrBytes 6 0 seg1Vaddr 0 seg1MemSz := by
    simp [b3, baBytes_emitPhdr, hb2]
  have hs3 : b3.size = 176 := by
    rw [← baBytes_length, hb3, List.length_append, List.length_append]
    have : elfHeaderBytes.length = 64 := rfl
    have : (phdrBytes 5 0 SEG0_VADDR seg0Len seg0Len).length = 56 := by simp [phdrBytes, u32NatBytesLE, u64BytesLE]
    have : (phdrBytes 6 0 seg1Vaddr 0 seg1MemSz).length = 56 := by simp [phdrBytes, u32NatBytesLE, u64BytesLE]
    omega
  have hs4 : b4.size = ENTRY_OFFSET := by rw [pushZeroBytes_size, hs3]; decide
  have hs5 : b5.size = ENTRY_OFFSET + 1112 := by simp [b5, ByteArray.size_append, hs4, hStartSz]
  have hs6 : b6.size = CFG_OFFSET := by rw [pushZeroBytes_size, hs5]; decide
  have hsCfg : bCfg.size = devPathOff := by simp [bCfg, pushU64LE_size, hs6, devPathOff]
  have hsDev : bDev.size = afterDevPath := by
    have := congrArg List.length (baBytes_pushCString bCfg ABI_ANE_DEV_PATH)
    simp only [baBytes_length, List.length_append, List.length_singleton, hsCfg] at this; exact this
  have hsConstPad : bConstPad.size = constRodataOff := by simp [bConstPad, padToAlign_size, hsDev, constRodataOff]
  have hsConst : bConst.size = afterConst := by simp [bConst, ByteArray.size_append, hsConstPad, afterConst]
  have hSlotSpec : SlotLayoutInv chain.stageHwx 0 slotLayouts afterConst afterSlotBlobs :=
    layoutSlotsRodataAux_spec chain.stageHwx 0 afterConst
  have hSlotLen : slotLayouts.length = numSlots := by simpa [numSlots] using hSlotSpec.1
  rcases hSlotSpec.2 bConst hsConst with ⟨⟨sSlots, hsSlotsBa⟩, hsSlotsSz, hSlotAt⟩
  have hsSlotTblPad : bSlotTblPad.size = slotTableOff := by
    rw [padToAlign_size]; exact congrArg (alignUpNat · 8) hsSlotsSz
  have hSlotTblLen : (slotLayouts.flatMap (fun l => slotTableEntryBytes (toElfSlotLayout l))).length = 32 * slotLayouts.length :=
    flatMap_fixed_length _ _ 32 (fun _ _ => rfl)
  have hsSlotTbl : bSlotTbl.size = afterSlotTable := by
    have h := congrArg List.length (baBytes_emitSlotTableAux bSlotTblPad slotLayouts)
    simp only [baBytes_length, List.length_append, hSlotTblLen, hsSlotTblPad, hSlotLen] at h
    exact (show bSlotTbl.size = _ from h).trans (by omega)
  rcases layoutStepsRodataAux_spec seg1Vaddr steps afterSlotTable with ⟨hStepSpec, hStepLen, hStepMatch⟩
  rcases hStepSpec bSlotTbl hsSlotTbl with ⟨⟨sSteps, hsStepsBa⟩, hsStepsSz, hStepAt⟩
  have hsStepTblPad : bStepTblPad.size = stepTableOff := by
    rw [padToAlign_size]; exact congrArg (alignUpNat · 8) hsStepsSz
  have hStepTblLen : (stepLayouts.flatMap (fun l => stepTableEntryBytes (toElfStepLayout l))).length = 48 * stepLayouts.length :=
    flatMap_fixed_length _ _ 48 (fun _ _ => rfl)
  have hsStepTbl : bStepTbl.size = afterStepTable := by
    have h := congrArg List.length (baBytes_emitStepTableAux bStepTblPad stepLayouts)
    simp only [baBytes_length, List.length_append, hStepTblLen, hsStepTblPad] at h
    exact (show bStepTbl.size = _ from h).trans (by omega)
  have hStepTbl_to_Final : ∃ s, baBytes bFinal = baBytes bStepTbl ++ s := by
    by_cases hemp : outCopies.isEmpty = true
    · exact ⟨[], by simp [bFinal, hemp]⟩
    · have hne : outCopies.isEmpty = false := Bool.eq_false_iff.mpr hemp
      exact ⟨_, by simp only [bFinal, hne, Bool.false_eq_true, ↓reduceIte, baBytes_emitCopyOpsAux, baBytes_padToAlign, List.append_assoc]; rfl⟩
  rcases hStepTbl_to_Final with ⟨sOutFinal, hsOutFinal⟩
  have hSteps_to_Final : ∃ s, baBytes bFinal = baBytes bSteps ++ s :=
    ⟨_, by rw [hsOutFinal]; simp only [bStepTbl, bStepTblPad, baBytes_emitStepTableAux, baBytes_padToAlign, List.append_assoc]; rfl⟩
  have hSlotTbl_to_Final : ∃ s, baBytes bFinal = baBytes bSlotTbl ++ s := by
    rcases hSteps_to_Final with ⟨s, hs⟩; exact ⟨sSteps ++ s, by rw [hs, hsStepsBa, List.append_assoc]⟩
  have hSlots_to_Final : ∃ s, baBytes bFinal = baBytes bSlots ++ s := by
    rcases hSlotTbl_to_Final with ⟨s, hs⟩
    exact ⟨_, by rw [hs]; simp only [bSlotTbl, bSlotTblPad, baBytes_emitSlotTableAux, baBytes_padToAlign, List.append_assoc]; rfl⟩
  have hConst_to_Final : ∃ s, baBytes bFinal = baBytes bConst ++ s := by
    rcases hSlots_to_Final with ⟨s, hs⟩; exact ⟨sSlots ++ s, by rw [hs, hsSlotsBa, List.append_assoc]⟩
  have hDev_to_Final : ∃ s, baBytes bFinal = baBytes bDev ++ s := by
    rcases hConst_to_Final with ⟨s, hs⟩
    exact ⟨_, by rw [hs]; simp only [bConst, bConstPad, baBytes_append, baBytes_padToAlign, List.append_assoc]; rfl⟩
  have hCfg_to_Final : ∃ s, baBytes bFinal = baBytes bCfg ++ s := by
    rcases hDev_to_Final with ⟨s, hs⟩
    exact ⟨_, by rw [hs]; simp only [bDev, baBytes_pushCString, List.append_assoc]; rfl⟩
  have h5_to_Final : ∃ s, baBytes bFinal = baBytes b5 ++ s := by
    rcases hCfg_to_Final with ⟨s, hs⟩
    exact ⟨_, by rw [hs]; simp only [bCfg, b6, baBytes_pushU64LE, baBytes_pushZeroBytes, List.append_assoc]; rfl⟩
  have h3_to_Final : ∃ s, baBytes bFinal = baBytes b3 ++ s := by
    rcases h5_to_Final with ⟨s, hs⟩
    exact ⟨_, by rw [hs]; simp only [b5, b4, baBytes_append, baBytes_pushZeroBytes, List.append_assoc]; rfl⟩
  rcases h3_to_Final with ⟨s3F, hs3F⟩; rcases h5_to_Final with ⟨s5F, hs5F⟩
  rcases hCfg_to_Final with ⟨sCfgF, hsCfgF⟩; rcases hDev_to_Final with ⟨sDevF, hsDevF⟩
  rcases hConst_to_Final with ⟨sConstF, hsConstF⟩; rcases hSlots_to_Final with ⟨sSlotsF, hsSlotsF⟩
  rcases hSlotTbl_to_Final with ⟨sSlotTblF, hsSlotTblF⟩; rcases hSteps_to_Final with ⟨sStepsF, hsStepsF⟩
  have hFinalSizeEq : bFinal.size = seg0Len := by
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hFinalSz; exact hFinalSz
  have hSeg0Ge : CFG_OFFSET + 19 * 8 ≤ seg0Len := by
    have := congrArg List.length hsCfgF
    simp only [baBytes_length, List.length_append, hFinalSizeEq, hsCfg, devPathOff] at this; omega
  have hCfgBa : baBytes bCfg = baBytes b6 ++ cfgVals.flatMap u64BytesLE := by
    simp only [bCfg, cfgVals, baBytes_pushU64LE, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc]
  have hOutPos : 0 < totalOutputBytes := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hOutBounds; omega
  have hOutLe : totalOutputBytes ≤ MAX_RW_BYTES := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hOutBounds; omega
  have hShmPos : 0 < shmLayout.totalSize := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hShmBounds
    dsimp only [shmLayout]; omega
  have hShmLe : shmLayout.totalSize ≤ MAX_SHM_BYTES := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hShmBounds
    dsimp only [shmLayout]; omega
  have hUserEndLe : seg1Vaddr + seg1MemSz ≤ MAX_USER_END := Nat.le_of_not_lt hEndLe
  have hShmWf : shmSlotLayoutWellFormed shmLayout := by
    unfold shmSlotLayoutWellFormed shmLayout mkShmSlotLayout SERVER_NUM_SHM_SLOTS
    dsimp only
    have h1 : totalInputBytes ≤ alignUpNat totalInputBytes 64 := alignUp_ge totalInputBytes 64
    have h2 : alignUpNat totalInputBytes 64 + totalOutputBytes ≤
        alignUpNat (alignUpNat totalInputBytes 64 + totalOutputBytes) 64 := alignUp_ge _ 64
    have h3 : 2 * alignUpNat (alignUpNat totalInputBytes 64 + totalOutputBytes) 64 ≤
        alignUp16K (2 * alignUpNat (alignUpNat totalInputBytes 64 + totalOutputBytes) 64) := by
      unfold alignUp16K ANE_PAGE_SIZE_16K
      have hdiv := Nat.div_add_mod (2 * alignUpNat (alignUpNat totalInputBytes 64 + totalOutputBytes) 64 + 16384 - 1) 16384
      have hmod := Nat.mod_lt (2 * alignUpNat (alignUpNat totalInputBytes 64 + totalOutputBytes) 64 + 16384 - 1) (by omega : 0 < 16384)
      rw [Nat.mul_comm] at hdiv; omega
    have hmod16k : alignUp16K (2 * alignUpNat (alignUpNat totalInputBytes 64 + totalOutputBytes) 64) % ANE_PAGE_SIZE_16K = 0 := by
      unfold alignUp16K ANE_PAGE_SIZE_16K; exact Nat.mul_mod_left _ 16384
    exact ⟨by omega, hInPos, hOutPos, Or.inl (by omega), by omega, h2, h3, hmod16k⟩
  refine ⟨{
    numSlots := numSlots, numSlots_eq := rfl
    numSlots_pos := hnsPos, numSlots_le := hnsMax
    devPathOff := devPathOff, devPathOff_eq := rfl
    constRodataOff := constRodataOff, constantsBlob := part.constantsBlob
    slotFdsBssOff := 0, loadArgsBssOff := loadArgsBssOff, reqBufBssOff := reqBufBssOff
    inBaseBssOff := inBaseBssOff, totalInputBytes := totalInputBytes
    totalInputBytes_pos := hInPos, totalInputBytes_le := hInLe
    outBaseBssOff := outBaseBssOff, totalOutputBytes := totalOutputBytes
    totalOutputBytes_pos := hOutPos, totalOutputBytes_le := hOutLe
    reqNonNaN := reqNonNaN, reqNeNorm := reqNeNorm
    shmLayout := shmLayout, shmLayout_eq := by rw [hSrvEq]
    shmLayout_wf := hShmWf, shmTotalSize_pos := hShmPos, shmTotalSize_le := hShmLe
    slots := slotLayouts.map toElfSlotLayout, slots_len := by simp [hSlotLen]
    slotTableOff := slotTableOff
    steps := stepLayouts.map toElfStepLayout
    steps_nonempty := by
      cases hstNil : steps with
      | nil => exact absurd hstNil hStepsNe
      | cons _ _ => rw [List.length_map]; exact (show stepLayouts.length = steps.length from hStepLen) ▸ by simp [hstNil]
    stepTableOff := stepTableOff
    outCopies := outCopies.map toElfCopyOp, outCopyTableOff := outCopyTableOff
    totalBssUsed := totalBssUsed, seg0Len := seg0Len
    seg1Vaddr := seg1Vaddr, seg1MemSz := seg1MemSz
    buf_size := hBufEq ▸ hFinalSizeEq, elfBytes_eq := hBufEq ▸ hElfByteList
    reqNonNaN_srv := by rw [hSrvEq], reqNeNorm_srv := by rw [hSrvEq]
    seg0Len_ge_hdr := hSeg0Ge, seg1Vaddr_eq := rfl, seg1MemSz_eq := rfl, userEnd_le := hUserEndLe
    ehdr_at := by
      rw [hElfByteList, hs3F, hb3, List.append_assoc, List.append_assoc]
      exact (show BytesAt elfHeaderBytes 0 elfHeaderBytes from ⟨by simp, fun _ _ => by simp⟩).append_left
    phdr0_at := by
      rw [hElfByteList, hs3F, hb3]
      have h1 := BytesAt.self_right elfHeaderBytes (phdrBytes 5 0 SEG0_VADDR seg0Len seg0Len)
      rw [show elfHeaderBytes.length = 64 from rfl] at h1
      exact (h1.append_left).append_left
    phdr1_at := by
      rw [hElfByteList, hs3F, hb3]
      have h1 := BytesAt.self_right (elfHeaderBytes ++ phdrBytes 5 0 SEG0_VADDR seg0Len seg0Len)
        (phdrBytes 6 0 seg1Vaddr 0 seg1MemSz)
      have hlen : (elfHeaderBytes ++ phdrBytes 5 0 SEG0_VADDR seg0Len seg0Len).length = 120 := by
        rw [List.length_append]
        have : elfHeaderBytes.length = 64 := rfl
        have : (phdrBytes 5 0 SEG0_VADDR seg0Len seg0Len).length = 56 := by simp [phdrBytes, u32NatBytesLE, u64BytesLE]
        omega
      rw [hlen] at h1; exact h1.append_left
    text_at := by
      rw [hElfByteList, ← hStartEq]
      have h1 : BytesAt (baBytes b5) ENTRY_OFFSET (baBytes startBytes) := by
        rw [← hs4]; exact BytesAt.prefix_of_ba (baBytes_append b4 startBytes)
      exact h1.mono_ba hs5F
    cfg_fields := cfgVals, cfg_fields_eq := by simp [cfgVals]
    cfg_at := fun k hk => by
      rw [hElfByteList]
      have h1 := BytesAt.prefix_of_ba hCfgBa
      have h2 := flatMap_fixed_BytesAt cfgVals u64BytesLE 8 (fun _ _ => rfl) k hk
      rw [hs6] at h1; exact (h1.trans h2).mono_ba hsCfgF
    devPath_at := by
      rw [hElfByteList]
      have h1 : BytesAt (baBytes bDev) devPathOff (baBytes ABI_ANE_DEV_PATH.toUTF8 ++ [0#8]) := by
        rw [← hsCfg]
        exact BytesAt.prefix_of_ba (by simpa [List.append_assoc] using baBytes_pushCString bCfg ABI_ANE_DEV_PATH)
      exact h1.mono_ba hsDevF
    constBlob_at := by
      rw [hElfByteList]
      have h1 : BytesAt (baBytes bConst) constRodataOff (baBytes part.constantsBlob) := by
        rw [← hsConstPad]; exact BytesAt.prefix_of_ba (baBytes_append bConstPad part.constantsBlob)
      exact h1.mono_ba hsConstF
    slot_blobs_at := fun i hi hvh => by
      dsimp only []
      rw [hElfByteList, hsSlotsF, List.getElem_map]
      have hi' : i < slotLayouts.length := by simpa using hi
      have h0 := hSlotAt i hi' (by rw [Nat.zero_add]; exact hvh)
      have hvhEq : chain.stageHwx[0 + i]'(by rw [Nat.zero_add]; exact hvh) = chain.stageHwx[i]'hvh := by
        simp only [Nat.zero_add]
      dsimp only [toElfSlotLayout]
      have a1 := h0.1; have a2 := h0.2.1; have a3 := h0.2.2.1; have a4 := h0.2.2.2.1; have a5 := h0.2.2.2.2.1
      have b1a := h0.2.2.2.2.2.1; have b2a := h0.2.2.2.2.2.2.1; have b3a := h0.2.2.2.2.2.2.2.1
      have b4a := h0.2.2.2.2.2.2.2.2.1; have b5a := h0.2.2.2.2.2.2.2.2.2.1; have b6a := h0.2.2.2.2.2.2.2.2.2.2
      rw [hvhEq] at a1 a2 a3 a4 a5 b1a b2a b3a b4a b5a
      exact ⟨a1, a2, a3, a4, a5, b1a.append_left, b2a.append_left, b3a.append_left,
        b4a.append_left, b5a.append_left, b6a.append_left⟩
    slotTable_at := fun i hi => by
      rw [hElfByteList, hsSlotTblF, List.getElem_map]
      have hi' : i < slotLayouts.length := by simpa using hi
      have h1 := BytesAt.prefix_of_ba (baBytes_emitSlotTableAux bSlotTblPad slotLayouts)
      have h2 := flatMap_fixed_BytesAt slotLayouts (fun l => slotTableEntryBytes (toElfSlotLayout l)) 32 (fun _ _ => rfl) i hi'
      rw [hsSlotTblPad] at h1; exact (h1.trans h2).append_left
    step_payloads_at := fun i hi => by
      dsimp only []
      rw [hElfByteList, hsStepsF, List.getElem_map]
      have hi' : i < stepLayouts.length := by simpa using hi
      rcases hStepAt i hi' with ⟨hc1, hc2, hba, hca⟩
      dsimp only [toElfStepLayout]
      refine ⟨by simpa using hc1, by simpa using hc2, fun j hj => ?_, fun j hj => ?_⟩
      · rw [List.getElem_map]; exact (hba j (by simpa using hj)).append_left
      · rw [List.getElem_map]; exact (hca j (by simpa using hj)).append_left
    stepTable_at := fun i hi => by
      rw [hElfByteList, hsOutFinal, List.getElem_map]
      have hi' : i < stepLayouts.length := by simpa using hi
      have h1 := BytesAt.prefix_of_ba (baBytes_emitStepTableAux bStepTblPad stepLayouts)
      have h2 := flatMap_fixed_BytesAt stepLayouts (fun l => stepTableEntryBytes (toElfStepLayout l)) 48 (fun _ _ => rfl) i hi'
      rw [hsStepTblPad] at h1; exact (h1.trans h2).append_left
    outCopyTable_at := fun i hi => by
      rw [hElfByteList, List.getElem_map]
      have hi' : i < outCopies.length := by simpa using hi
      have hne : outCopies.isEmpty = false := by
        cases hco : outCopies with | nil => simp [hco] at hi' | cons _ _ => rfl
      have hoco : outCopyTableOff = alignUpNat afterStepTable 8 := by simp [outCopyTableOff, outCopyPair, hne]
      have hba : baBytes bFinal = baBytes (padToAlign bStepTbl 8) ++
          outCopies.flatMap (fun c => copyOpEntryBytes seg1Vaddr (toElfCopyOp c)) := by
        simp only [bFinal, hne, Bool.false_eq_true, ↓reduceIte, baBytes_emitCopyOpsAux]
      have h1 := BytesAt.prefix_of_ba hba
      have h2 := flatMap_fixed_BytesAt outCopies (fun c => copyOpEntryBytes seg1Vaddr (toElfCopyOp c)) 32 (fun _ _ => rfl) i hi'
      have hpadSz : (padToAlign bStepTbl 8).size = outCopyTableOff := by rw [padToAlign_size, hsStepTbl, hoco]
      rw [hpadSz] at h1; exact h1.trans h2
  }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  · have hm : (stepLayouts.map toElfStepLayout).map (fun l => (l.slotIdx, l.bufs, l.copies)) =
        (stepLayouts.map (fun l => (l.slotIdx, l.bufs, l.copies))).map
          (fun t => (t.1, t.2.1.map toElfBufSpec, t.2.2.map toElfCopyOp)) := by
      simp [List.map_map, Function.comp, toElfStepLayout]
    rw [hm, hStepMatch]; simp [List.map_map, Function.comp]

/-- Universal semantic plan extraction theorem for DAG chains under `Vane.Elf.compileChainToServerElfRaw`. -/
theorem compileChainToServerElfRaw_plan {chain : VerifiedUnifiedChain} {vc : VerifiedChain}
    {buf : ByteArray} {srv : CompiledOnnxServer}
    (hKind : chain.kind = .dag vc)
    (h : compileChainToServerElfRaw chain = .ok (buf, srv)) :
    Nonempty (CompiledServerPlan chain buf srv) := by
  unfold compileChainToServerElfRaw at h
  rw [hKind] at h; dsimp only [] at h
  have hkind : chain.kind = .dag vc := hKind
  · rcases Layout.except_ite_ok h with ⟨hns0, h⟩
    rcases Layout.except_ite_ok h with ⟨hnsMax, h⟩
    rcases Layout.except_ite_ok h with ⟨hStSzNe, h⟩
    rcases Layout.except_ite_ok h with ⟨hH16Ok, h⟩
    rcases Layout.except_ite_ok h with ⟨_, h⟩
    rcases Layout.except_ite_ok h with ⟨_, h⟩
    rcases Layout.except_bind_ok h with ⟨startInsns, hAsm, h⟩
    have hStartEq : startInsns = serverStartInstrs := by
      rw [assemble_serverStartAsmItems] at hAsm; cases hAsm; rfl
    subst hStartEq
    rcases Layout.except_ite_ok h with ⟨_, h⟩
    rcases Layout.except_bind_ok h with ⟨⟨inLayout, afterInputsBss⟩, hInVal, h⟩
    rcases Layout.except_ite_ok h with ⟨hInBounds, h⟩
    rcases Layout.except_bind_ok h with ⟨⟨stageOutBss, steps, afterStagesBss⟩, hPlanSt, h⟩
    rcases Layout.except_ite_ok h with ⟨hStepsNe, h⟩
    have hnsPos : 0 < chain.stageHwx.size := by simp only [beq_iff_eq] at hns0; omega
    have hnsMax' : chain.stageHwx.size ≤ MAX_SERVER_PROGRAM_SLOTS := by omega
    have hStSz : vc.part.stages.size = chain.stageHwx.size := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hStSzNe; exact hStSzNe
    have hH16 : vc.part.target = .h16 → chain.stageHwx.size = 1 := by
      intro ht
      rw [ht] at hH16Ok
      simp only [show (TaskStream.Target.h16 == TaskStream.Target.h16) = true from rfl,
        Bool.true_and, decide_eq_true_eq] at hH16Ok
      omega
    let loadArgsBssOff := alignUpNat (chain.stageHwx.size * 8) 64
    let reqBufBssOff := alignUpNat (loadArgsBssOff + 320) 64
    let inBaseBssOff := alignUpNat (reqBufBssOff + 64) 64
    have hInPos : 0 < afterInputsBss - inBaseBssOff := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hInBounds
      dsimp only [inBaseBssOff, reqBufBssOff, loadArgsBssOff]; omega
    have hInLe : afterInputsBss - inBaseBssOff ≤ MAX_RW_BYTES := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hInBounds
      dsimp only [inBaseBssOff, reqBufBssOff, loadArgsBssOff]; omega
    have hStepsNe' : steps ≠ [] := fun hn => hStepsNe (by simp [hn])
    rcases validateGraphInputsAux_spec vc.part.inputs.toList inBaseBssOff [] inLayout afterInputsBss hInVal with
      ⟨inTail, hInLen, hInEq, hAfterIn, hInAt⟩
    simp only [List.reverse_nil, List.nil_append] at hInEq
    cases hInEq
    have hTotInEq : afterInputsBss - inBaseBssOff = (inLayout.map Prod.snd).sum := by omega
    rcases planStagesAux_spec hStSz 0 afterInputsBss [] [] hPlanSt with
      ⟨hAfterStGe, tailOut, tailSteps, tailEnds, hTL1, hTL2, hTL3, hOutEq, hStpEq, hStAt⟩
    simp only [List.nil_append, List.reverse_nil, Nat.sub_zero] at hOutEq hStpEq hTL1 hTL2 hTL3 hStAt
    cases hOutEq
    cases hStpEq
    have mkPlan :
        ∀ (outBaseBssOff totalOutputBytes totalBssUsed : Nat) (outCopies : List CopyOpSpec),
        afterStagesBss ≤ totalBssUsed →
        OutputBssPlan vc.part.stages stageOutBss afterStagesBss outBaseBssOff totalOutputBytes
          totalBssUsed vc.part.outputs.toList (outCopies.map toElfCopyOp) →
        emitServerSeg0Tail chain vc.part (encodeInstrs serverStartInstrs) inBaseBssOff
          (afterInputsBss - inBaseBssOff) steps outBaseBssOff totalOutputBytes outCopies totalBssUsed =
          .ok (buf, srv) →
        Nonempty (CompiledServerPlan chain buf srv) := by
      intro outBaseBssOff totalOutputBytes totalBssUsed outCopies hTotGe hOutPlan hEmit
      rcases emitServerSeg0Tail_layout rfl encodeInstrs_serverStartInstrs_size hnsPos hnsMax' hInPos hInLe hStepsNe' hEmit with
        ⟨L, hConstOff, hConst, hFds, hLoadArgs, hReqBuf, hInBase, hTotIn, hOutBase, hTotOut, hTotBss,
         hRnn, hRne, hShmMk, hStepsMap, hOutCps⟩
      have hStepsLen : L.steps.length = L.numSlots := by
        have hlen := congrArg List.length hStepsMap
        simp only [List.length_map] at hlen
        rw [hlen, hTL2, L.numSlots_eq]
      have hStepMatch : ∀ i (hi : i < L.numSlots),
          let lay := L.steps[i]'(hStepsLen ▸ hi)
          let stp := steps[i]'(by rw [hTL2, ← L.numSlots_eq]; exact hi)
          lay.slotIdx = stp.slotIdx ∧ lay.bufs = stp.bufs.map toElfBufSpec ∧ lay.copies = stp.copies.map toElfCopyOp := by
        intro i hi
        have hiL : i < L.steps.length := hStepsLen ▸ hi
        have hiT : i < steps.length := by rw [hTL2, ← L.numSlots_eq]; exact hi
        have hget := congrArg (fun l => l[i]?) hStepsMap
        simp only [List.getElem?_map, List.getElem?_eq_getElem hiL, List.getElem?_eq_getElem hiT,
          Option.map_some, Option.some.injEq, Prod.mk.injEq] at hget
        exact ⟨hget.1, hget.2.1, hget.2.2⟩
      refine ⟨{
        vc := vc, kind_eq := hkind, L := L
        stages_size := hStSz.trans L.numSlots_eq.symm
        h16_single_stage := fun ht => L.numSlots_eq.trans (hH16 ht)
        constantsBlob_eq := hConst
        slotFdsBssOff_eq := hFds
        loadArgsBssOff_eq := by rw [hLoadArgs, L.numSlots_eq]
        reqBufBssOff_eq := by rw [hReqBuf, hLoadArgs]
        inBaseBssOff_eq := by rw [hInBase, hReqBuf]; rfl
        reqNonNaN_eq := hRnn, reqNeNorm_eq := hRne
        shmLayout_mk := by rw [hShmMk, hTotIn, hTotOut]
        inLayout := inLayout
        inLayout_len := by simpa using hInLen
        inLayout_spec := fun i hi => by
          have h0 := hInAt i (by simpa using hi)
          simpa [hInBase] using h0
        totalInputBytes_eq := hTotIn.trans hTotInEq
        stageOutBss := stageOutBss
        stageOutBss_len := hTL1.trans L.numSlots_eq.symm
        stageEndBss := tailEnds
        stageEndBss_len := hTL3.trans L.numSlots_eq.symm
        steps_len := hStepsLen
        afterStagesBss := afterStagesBss
        afterInputs_le_afterStages := by rw [hInBase, hTotIn]; omega
        afterStages_le_totalBss := by rw [hTotBss]; exact hTotGe
        stage_plan := fun i hi => by
          have hiH : i < chain.stageHwx.size := L.numSlots_eq ▸ hi
          have h0 := hStAt i hiH
          simp only [Nat.zero_add] at h0
          rcases h0 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩
          rcases hStepMatch i hi with ⟨hs1, hs2, hs3⟩
          refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, ?_, a10, a11, a12, a13, hs1.trans a14, ?_⟩
          · split
            · next h0 =>
              subst h0; rw [hInBase, hTotIn]
              simp only [↓reduceDIte, List.get_eq_getElem] at a9 ⊢; omega
            · next h0 => simp only [h0, ↓reduceDIte] at a9; exact a9
          · rw [hs2, hs3, hConstOff]; exact a15
        out_plan := by rw [hOutBase, hTotOut, hTotBss, hOutCps]; exact hOutPlan
      }⟩
    cases houts : vc.part.outputs.toList with
    | nil =>
      rw [houts] at h; rcases Layout.except_bind_ok h with ⟨⟨cps, totOut⟩, hPg, h⟩
      dsimp only [bind, Except.bind] at h
      rcases planGraphOutputsAux_spec hPg with ⟨tCps, hCpsEq, hGM⟩
      simp only [List.reverse_nil, List.nil_append] at hCpsEq
      rw [← hCpsEq] at hGM
      exact mkPlan (alignUpNat afterStagesBss 64) totOut (alignUpNat afterStagesBss 64 + totOut) cps
        (Nat.le_trans (alignUp_ge afterStagesBss 64) (Nat.le_add_right _ _))
        (.gather (alignUp_ge afterStagesBss 64) rfl (by rw [houts]; exact hGM)) h
    | cons o rest =>
      cases rest with
      | nil =>
        rw [houts] at h; dsimp only [] at h
        rcases Layout.except_bind_ok h with ⟨⟨srcBssOff, sz⟩, hRes, h⟩
        dsimp only [bind, Except.bind] at h
        rcases resolveGraphOutputBss_spec hRes with ⟨hsLt, hbLt, hoLt, hRel, hSzPos, hSz64, hFit, hSrc, hSzEq⟩
        exact mkPlan srcBssOff sz afterStagesBss [] (Nat.le_refl _)
          (.single o houts rfl hsLt hbLt hoLt hRel hSzPos hSz64 hFit hSrc hSzEq rfl) h
      | cons o2 rest2 =>
        rw [houts] at h; rcases Layout.except_bind_ok h with ⟨⟨cps, totOut⟩, hPg, h⟩
        dsimp only [bind, Except.bind] at h
        rcases planGraphOutputsAux_spec hPg with ⟨tCps, hCpsEq, hGM⟩
        simp only [List.reverse_nil, List.nil_append] at hCpsEq
        rw [← hCpsEq] at hGM
        exact mkPlan (alignUpNat afterStagesBss 64) totOut (alignUpNat afterStagesBss 64 + totOut) cps
          (Nat.le_trans (alignUp_ge afterStagesBss 64) (Nat.le_add_right _ _))
          (.gather (alignUp_ge afterStagesBss 64) rfl (by rw [houts]; exact hGM)) h

-- ============================================================================
-- 2. ELF64 Parse & Apple Silicon 16 KiB Page Safety (`Elf16KPageSafe`)
-- ============================================================================

def serverSeg0Region {chain buf srv} (L : CompiledServerLayout chain buf srv) : Snapshot.Region :=
  let pageEnd := pageAlignUp (SEG0_VADDR + L.seg0Len)
  let regionSize := pageEnd - SEG0_VADDR
  let padLen := regionSize - L.seg0Len
  { start := BitVec.ofNat 64 SEG0_VADDR
    perm := Perm.rx
    bytes := if padLen == 0 then srv.elfBytes else srv.elfBytes ++ List.replicate padLen 0#8
    nonAnonLen := regionSize }

def serverSeg1Region {chain buf srv} (L : CompiledServerLayout chain buf srv) : Snapshot.Region :=
  { start := BitVec.ofNat 64 L.seg1Vaddr
    perm := Perm.rw
    bytes := List.replicate L.seg1MemSz 0#8
    nonAnonLen := 0 }

def serverElfImage {chain buf srv} (L : CompiledServerLayout chain buf srv) : ElfImage :=
  { entry := BitVec.ofNat 64 ENTRY_VADDR
    phdrVaddr := BitVec.ofNat 64 (SEG0_VADDR + 64)
    phent := 56
    phnum := 2
    segments := [serverSeg0Region L, serverSeg1Region L]
    brkStart := BitVec.ofNat 64 (L.seg1Vaddr + L.seg1MemSz)
    symbols := [] }

theorem serverSeg0Region_length {chain buf srv} (L : CompiledServerLayout chain buf srv) :
    (serverSeg0Region L).bytes.length = pageAlignUp (SEG0_VADDR + L.seg0Len) - SEG0_VADDR := by
  dsimp only [serverSeg0Region]
  have hlen : srv.elfBytes.length = L.seg0Len := by
    rw [L.elfBytes_eq, baBytes_length, L.buf_size]
  have hge : SEG0_VADDR + L.seg0Len ≤ pageAlignUp (SEG0_VADDR + L.seg0Len) := by
    unfold pageAlignUp Obj.pageSize; omega
  split
  · next h0 => simp only [beq_iff_eq] at h0; omega
  · simp [hlen]; omega

theorem serverSeg0Region_bytes_at {chain buf srv} (L : CompiledServerLayout chain buf srv)
    {off : Nat} {sub : List (BitVec 8)} (h : BytesAt srv.elfBytes off sub) :
    BytesAt (serverSeg0Region L).bytes off sub := by
  dsimp only [serverSeg0Region]
  split
  · exact h
  · exact h.append_left

theorem serverElfImage_wellFormed {chain buf srv} (L : CompiledServerLayout chain buf srv) :
    (serverElfImage L).WellFormed = true := by
  have hSeg0EndLe : pageAlignUp (SEG0_VADDR + L.seg0Len) ≤ L.seg1Vaddr := by
    rw [L.seg1Vaddr_eq]; exact alignUp_pageAlignUp_le _
  have hSeg0LenGe : CFG_OFFSET + 19 * 8 ≤ L.seg0Len := L.seg0Len_ge_hdr
  have hSeg1VaddrMod : L.seg1Vaddr % 4096 = 0 := by
    rw [L.seg1Vaddr_eq]
    have h64 := alignUp_mod (SEG0_VADDR + L.seg0Len) PAGE_ALIGN (by decide)
    unfold PAGE_ALIGN at h64 ⊢; omega
  have hSeg1MemMod : L.seg1MemSz % 4096 = 0 := by
    rw [L.seg1MemSz_eq]
    have h64 := alignUp_mod (Nat.max 1 L.totalBssUsed) PAGE_ALIGN (by decide)
    unfold PAGE_ALIGN at h64 ⊢; omega
  have hSeg1MemPos : 0 < L.seg1MemSz := by
    rw [L.seg1MemSz_eq]; exact alignUp_pos _ _ (Nat.lt_of_lt_of_le (by omega) (Nat.le_max_left 1 _))
  have hEndLe : L.seg1Vaddr + L.seg1MemSz ≤ MAX_USER_END := L.userEnd_le
  have hMaxUser : MAX_USER_END = 2 ^ 37 := rfl
  have hSeg0PageEndGe : SEG0_VADDR + L.seg0Len ≤ pageAlignUp (SEG0_VADDR + L.seg0Len) := by
    unfold pageAlignUp Obj.pageSize; omega
  have hSeg0PageEndMod : pageAlignUp (SEG0_VADDR + L.seg0Len) % 4096 = 0 := by
    unfold pageAlignUp Obj.pageSize; exact Nat.mul_mod_left _ 4096
  have hR0Len := serverSeg0Region_length L
  have hSeg1VaddrGe : SEG0_VADDR + L.seg0Len ≤ L.seg1Vaddr := by
    rw [L.seg1Vaddr_eq]; exact alignUp_ge _ _
  have hSeg0Vaddr : SEG0_VADDR = 0x400000 := rfl
  have hEntryVaddr : ENTRY_VADDR = 0x400100 := rfl
  have hCfgOff : CFG_OFFSET = 0x800 := rfl
  unfold ElfImage.WellFormed ElfImage.WellFormedFor serverElfImage
    regionsDisjointAndAlignedFor regionAlignedValidFor entryInExecRegionFor
  simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, List.any_cons, List.all_cons,
    List.all_nil, Bool.and_true, hR0Len, serverSeg1Region, Perm.rx, Perm.rw,
    BitVec.toNat_ofNat, arm64ElfCfg, Obj.pageSize, List.length_replicate,
    show (serverSeg0Region L).start = BitVec.ofNat 64 SEG0_VADDR from rfl,
    show (serverSeg0Region L).perm = Perm.rx from rfl]
  simp only [Nat.mod_eq_of_lt (show L.seg1Vaddr < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show L.seg1Vaddr + L.seg1MemSz < 2 ^ 64 by omega)]
  have hR0Mod : (pageAlignUp (SEG0_VADDR + L.seg0Len) - SEG0_VADDR) % 4096 = 0 := by omega
  have hBrkMod : (L.seg1Vaddr + L.seg1MemSz) % 4096 = 0 := by omega
  simp only [hSeg0Vaddr, hEntryVaddr, hCfgOff] at hSeg0PageEndGe hSeg0EndLe hSeg0LenGe hEndLe hR0Mod hSeg1VaddrMod hSeg1MemMod hSeg1MemPos hBrkMod hSeg1VaddrGe ⊢
  simp [regionsDisjointAndAlignedFor, regionAlignedValidFor, Obj.pageSize, List.length_replicate,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show L.seg1Vaddr < 2 ^ 64 by omega),
    hR0Mod, hBrkMod, hSeg1VaddrMod, hSeg1MemMod]
  repeat' apply And.intro
  all_goals omega

private theorem listRead_phdr_align {ph : List (BitVec 8)} {flags pOff pVa pFsz pMsz : Nat}
    (h : BytesAt ph 0 (phdrBytes flags pOff pVa pFsz pMsz)) :
    listReadU64LE ph 48 = PAGE_ALIGN := by
  have h48 : BytesAt (phdrBytes flags pOff pVa pFsz pMsz) 48 (u64BytesLE PAGE_ALIGN) := by
    unfold phdrBytes; simp only [List.append_assoc]
    have := BytesAt.self_right
      (u32NatBytesLE 1 ++ u32NatBytesLE flags ++ u64BytesLE pOff ++ u64BytesLE pVa ++
        u64BytesLE pVa ++ u64BytesLE pFsz ++ u64BytesLE pMsz) (u64BytesLE PAGE_ALIGN)
    simpa [u32NatBytesLE, u64BytesLE, List.append_assoc] using this
  exact listReadU64LE_of_BytesAt (by decide) (by simpa using h.trans h48)

/-- Universal ELF64 parsing theorem for every server ELF produced by `compileChainToServerElfRaw`. -/
theorem serverElfImage_parse {chain buf srv} (L : CompiledServerLayout chain buf srv) :
    Arm64.Process.ElfImage.parse srv.elfBytes = .ok (serverElfImage L) := by
  have hFileSz : srv.elfBytes.length = L.seg0Len := by rw [L.elfBytes_eq, baBytes_length, L.buf_size]
  have hSeg0Ge : CFG_OFFSET + 19 * 8 ≤ L.seg0Len := L.seg0Len_ge_hdr
  have hSeg1VaddrGe : SEG0_VADDR + L.seg0Len ≤ L.seg1Vaddr := by rw [L.seg1Vaddr_eq]; exact alignUp_ge _ _
  have hSeg1MemPos : 0 < L.seg1MemSz := by
    rw [L.seg1MemSz_eq]; exact alignUp_pos _ _ (Nat.lt_of_lt_of_le (by omega) (Nat.le_max_left 1 _))
  have hEndLe : L.seg1Vaddr + L.seg1MemSz ≤ MAX_USER_END := L.userEnd_le
  have hMaxUser : MAX_USER_END = 2 ^ 37 := rfl
  have hSeg0EndLe : pageAlignUp (SEG0_VADDR + L.seg0Len) ≤ L.seg1Vaddr := by
    rw [L.seg1Vaddr_eq]; exact alignUp_pageAlignUp_le _
  have hSeg0PageEndGe : SEG0_VADDR + L.seg0Len ≤ pageAlignUp (SEG0_VADDR + L.seg0Len) := by
    unfold pageAlignUp Obj.pageSize; omega
  have hSeg1VaddrMod : L.seg1Vaddr % Obj.pageSize = 0 := by
    rw [L.seg1Vaddr_eq]
    have h64 := alignUp_mod (SEG0_VADDR + L.seg0Len) PAGE_ALIGN (by decide)
    unfold PAGE_ALIGN at h64 ⊢; unfold Obj.pageSize; omega
  have hSeg1MemMod : L.seg1MemSz % Obj.pageSize = 0 := by
    rw [L.seg1MemSz_eq]
    have h64 := alignUp_mod (Nat.max 1 L.totalBssUsed) PAGE_ALIGN (by decide)
    unfold PAGE_ALIGN at h64 ⊢; unfold Obj.pageSize; omega
  have hEhLen : elfHeaderBytes.length = 64 := rfl
  have hb0 : listGetByte srv.elfBytes 0 = 0x7f := by rw [listGetByte_prefix L.ehdr_at (by omega)]; rfl
  have hb1 : listGetByte srv.elfBytes 1 = 0x45 := by rw [listGetByte_prefix L.ehdr_at (by omega)]; rfl
  have hb2 : listGetByte srv.elfBytes 2 = 0x4c := by rw [listGetByte_prefix L.ehdr_at (by omega)]; rfl
  have hb3 : listGetByte srv.elfBytes 3 = 0x46 := by rw [listGetByte_prefix L.ehdr_at (by omega)]; rfl
  have hb4 : listGetByte srv.elfBytes 4 = 2 := by rw [listGetByte_prefix L.ehdr_at (by omega)]; rfl
  have hb5 : listGetByte srv.elfBytes 5 = 1 := by rw [listGetByte_prefix L.ehdr_at (by omega)]; rfl
  have hb6 : listGetByte srv.elfBytes 6 = 1 := by rw [listGetByte_prefix L.ehdr_at (by omega)]; rfl
  have hEType : listReadU16LE srv.elfBytes 16 = 2 := by rw [listReadU16LE_prefix L.ehdr_at (by omega)]; rfl
  have hEMach : listReadU16LE srv.elfBytes 18 = 183 := by rw [listReadU16LE_prefix L.ehdr_at (by omega)]; rfl
  have hEVer : listReadU32LE srv.elfBytes 20 = 1 := by rw [listReadU32LE_prefix L.ehdr_at (by omega)]; rfl
  have hEEntry : listReadU64LE srv.elfBytes 24 = ENTRY_VADDR := by rw [listReadU64LE_prefix L.ehdr_at (by omega)]; rfl
  have hEPhoff : listReadU64LE srv.elfBytes 32 = 64 := by rw [listReadU64LE_prefix L.ehdr_at (by omega)]; rfl
  have hEShoff : listReadU64LE srv.elfBytes 40 = 0 := by rw [listReadU64LE_prefix L.ehdr_at (by omega)]; rfl
  have hEPhent : listReadU16LE srv.elfBytes 54 = 56 := by rw [listReadU16LE_prefix L.ehdr_at (by omega)]; rfl
  have hEPhnum : listReadU16LE srv.elfBytes 56 = 2 := by rw [listReadU16LE_prefix L.ehdr_at (by omega)]; rfl
  have hPh0 := listRead_phdr_fields (bytesAt_drop (d := 64) (off := 0) (by simpa using L.phdr0_at))
    (by decide) (by decide) (by decide) (by omega) (by omega)
  have hPh1 := listRead_phdr_fields
    (by have := bytesAt_drop (d := 120) (off := 0) (by simpa using L.phdr1_at); simpa [List.drop_drop] using this)
    (by decide) (by decide) (by omega) (by decide) (by omega)
  have hVaLim : arm64ElfCfg.vaLimit.toNat = 2 ^ 48 := by decide
  have hParsePh0 : parseProgramHeaderFor arm64ElfCfg srv.elfBytes L.seg0Len (srv.elfBytes.drop 64)
      64 112 [] 0#64 0 =
      .ok ([serverSeg0Region L], BitVec.ofNat 64 (SEG0_VADDR + 64), pageAlignUp (SEG0_VADDR + L.seg0Len)) := by
    unfold parseProgramHeaderFor
    rcases hPh0 with ⟨f0, f4, f8, f16, f32, f40⟩
    rw [f0, f4, f8, f16, f32, f40]
    have hNot0 : (L.seg0Len == 0) = false := beq_false_of_ne (by unfold CFG_OFFSET at hSeg0Ge; omega)
    have hPageStart : pageAlignDown SEG0_VADDR = SEG0_VADDR := by decide
    have hPageEndLt : ¬ (pageAlignUp (SEG0_VADDR + L.seg0Len) > arm64ElfCfg.vaLimit.toNat) := by omega
    have hMin : Nat.min (pageAlignUp (SEG0_VADDR + L.seg0Len) - SEG0_VADDR) L.seg0Len = L.seg0Len := by
      apply Nat.min_eq_right; have : SEG0_VADDR = 0x400000 := rfl; omega
    have hTake : srv.elfBytes.take L.seg0Len = srv.elfBytes := by rw [← hFileSz]; exact List.take_length
    have hPos : L.seg0Len > 0 := by unfold CFG_OFFSET at hSeg0Ge; omega
    have hLe176 : 64 + 112 ≤ L.seg0Len := by unfold CFG_OFFSET at hSeg0Ge; omega
    simp only [hNot0, hPageStart, hPageEndLt, hMin, hTake, hPos, hLe176,
      show (1 == 0) = false from rfl, show (1 == 2) = false from rfl, show (1 == 3) = false from rfl,
      show (1 == 6) = false from rfl, show (1 == 1685382481) = false from rfl,
      show (1 == 4) = false from rfl, show (1 == 7) = false from rfl,
      show (1 == 1685382480) = false from rfl, show (1 == 1685382482) = false from rfl,
      show (1 == 1685382483) = false from rfl, show (1 == 1879048194) = false from rfl,
      show ¬(L.seg0Len > L.seg0Len) by omega,
      show ¬(SEG0_VADDR < Obj.pageSize) by decide,
      show (SEG0_VADDR % Obj.pageSize != 0 % Obj.pageSize) = false by decide,
      show (5 &&& 4 != 0) = true by decide, show (5 &&& 2 != 0) = false by decide,
      show (5 &&& 1 != 0) = true by decide, show (0#64 != 0#64) = false by decide,
      Nat.sub_self, Nat.sub_zero, Nat.zero_add, List.drop_zero,
      beq_self_eq_true, Bool.and_true, Bool.and_false, Bool.false_and, Bool.or_true, Bool.or_false,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_true, decide_false,
      pure, Except.pure, insertRegionSorted, Nat.zero_max]
    rfl
  have hParsePh1 : parseProgramHeaderFor arm64ElfCfg srv.elfBytes L.seg0Len ((srv.elfBytes.drop 64).drop 56)
      64 112 [serverSeg0Region L] (BitVec.ofNat 64 (SEG0_VADDR + 64)) (pageAlignUp (SEG0_VADDR + L.seg0Len)) =
      .ok ([serverSeg0Region L, serverSeg1Region L], BitVec.ofNat 64 (SEG0_VADDR + 64), L.seg1Vaddr + L.seg1MemSz) := by
    unfold parseProgramHeaderFor
    rw [List.drop_drop]
    rcases hPh1 with ⟨f0, f4, f8, f16, f32, f40⟩
    rw [f0, f4, f8, f16, f32, f40]
    have hNot0 : (L.seg1MemSz == 0) = false := beq_false_of_ne (by omega)
    have hPageStart : pageAlignDown L.seg1Vaddr = L.seg1Vaddr := by
      unfold pageAlignDown; rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hSeg1VaddrMod)]
    have hPageEnd : pageAlignUp (L.seg1Vaddr + L.seg1MemSz) = L.seg1Vaddr + L.seg1MemSz := by
      unfold pageAlignUp Obj.pageSize at hSeg1VaddrMod hSeg1MemMod ⊢; omega
    have hPageEndLt : ¬ (L.seg1Vaddr + L.seg1MemSz > arm64ElfCfg.vaLimit.toNat) := by omega
    have hVaddrGe : ¬ (L.seg1Vaddr < Obj.pageSize) := by
      have : SEG0_VADDR = 0x400000 := rfl; have : Obj.pageSize = 4096 := rfl; omega
    have hEqFsz : (0 == L.seg1MemSz) = false := beq_false_of_ne (by omega)
    have hPhdrNe : (BitVec.ofNat 64 (SEG0_VADDR + 64) != 0#64) = true := by decide
    have hIns : insertRegionSorted (serverSeg1Region L) [serverSeg0Region L] =
        [serverSeg0Region L, serverSeg1Region L] := by
      unfold insertRegionSorted
      have hnotle : ¬ ((serverSeg1Region L).start.toNat ≤ (serverSeg0Region L).start.toNat) := by
        change ¬ ((BitVec.ofNat 64 L.seg1Vaddr).toNat ≤ (BitVec.ofNat 64 SEG0_VADDR).toNat)
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show L.seg1Vaddr < 2 ^ 64 by omega)]
        have : SEG0_VADDR = 0x400000 := rfl; have : CFG_OFFSET = 0x800 := rfl; omega
      simp [hnotle, insertRegionSorted]
    have hMaxEnd : Nat.max (pageAlignUp (SEG0_VADDR + L.seg0Len)) (L.seg1Vaddr + L.seg1MemSz) =
        L.seg1Vaddr + L.seg1MemSz := Nat.max_eq_right (by omega)
    simp only [hNot0, hPageStart, hPageEnd, hPageEndLt, hVaddrGe, hSeg1VaddrMod, hEqFsz, hPhdrNe,
      show (1 == 0) = false from rfl, show (1 == 2) = false from rfl, show (1 == 3) = false from rfl,
      show (1 == 6) = false from rfl, show (1 == 1685382481) = false from rfl,
      show (1 == 4) = false from rfl, show (1 == 7) = false from rfl,
      show (1 == 1685382480) = false from rfl, show (1 == 1685382482) = false from rfl,
      show (1 == 1685382483) = false from rfl, show (1 == 1879048194) = false from rfl,
      show ¬(0 + 0 > L.seg0Len) by omega, show ¬(0 > L.seg1MemSz) by omega,
      show (0 % Obj.pageSize) = 0 by decide,
      show (6 &&& 4 != 0) = true by decide, show (6 &&& 2 != 0) = true by decide,
      show (6 &&& 1 != 0) = false by decide,
      Nat.add_sub_cancel_left, Nat.not_lt_zero, beq_self_eq_true, bne_self_eq_false,
      Bool.and_false, Bool.true_or, Bool.or_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, pure, Except.pure, hMaxEnd]
    change Except.ok (insertRegionSorted (serverSeg1Region L) [serverSeg0Region L],
      BitVec.ofNat 64 (SEG0_VADDR + 64), L.seg1Vaddr + L.seg1MemSz) = _
    rw [hIns]
  unfold ElfImage.parse ElfImage.parseFor
  rw [hFileSz, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hEType, hEMach, hEVer, hEEntry, hEPhoff, hEShoff,
      hEPhent, hEPhnum]
  have hNotShort : ¬ (L.seg0Len < 64) := by unfold CFG_OFFSET at hSeg0Ge; omega
  have hPhFits : ¬ (64 + 2 * 56 > L.seg0Len) := by unfold CFG_OFFSET at hSeg0Ge; omega
  simp only [hNotShort, hPhFits, arm64ElfCfg, BitVec.toNat_ofNat,
    show (0x7f != 0x7f) = false from rfl, show (0x45 != 0x45) = false from rfl,
    show (0x4c != 0x4c) = false from rfl, show (0x46 != 0x46) = false from rfl,
    show (2 != 2) = false from rfl, show (1 != 1) = false from rfl,
    show (183 != 183 % 65536) = false from rfl, show (56 != 56) = false from rfl,
    show (2 == 0) = false from rfl, show (2 == 0xffff) = false from rfl,
    show (64 == 0) = false from rfl, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, pure, Except.pure]
  change (parseProgramHeadersFor arm64ElfCfg srv.elfBytes L.seg0Len 64 112 2 (srv.elfBytes.drop 64) [] 0#64 0).bind _ = _
  simp only [parseProgramHeadersFor, hParsePh0, hParsePh1, bind, Except.bind, pure, Except.pure,
    parseSymtab, beq_self_eq_true, ↓reduceIte]
  have hwf : (serverElfImage L).WellFormedFor arm64ElfCfg = true := serverElfImage_wellFormed L
  change (if !(serverElfImage L).WellFormedFor arm64ElfCfg then _ else Except.ok (serverElfImage L)) = _
  rw [hwf]; simp

/-- Universal Apple Silicon 16 KiB page-safety check for every server ELF. -/
theorem serverElf_check16KPageSafe {chain buf srv} (L : CompiledServerLayout chain buf srv) :
    checkElf16KPageSafe srv.elfBytes = true := by
  have hFileSz : srv.elfBytes.length = L.seg0Len := by rw [L.elfBytes_eq, baBytes_length, L.buf_size]
  have hSeg0Ge : CFG_OFFSET + 19 * 8 ≤ L.seg0Len := L.seg0Len_ge_hdr
  have hSeg1VaddrGe : SEG0_VADDR + L.seg0Len ≤ L.seg1Vaddr := by rw [L.seg1Vaddr_eq]; exact alignUp_ge _ _
  have hSeg1MemPos : 0 < L.seg1MemSz := by
    rw [L.seg1MemSz_eq]; exact alignUp_pos _ _ (Nat.lt_of_lt_of_le (by omega) (Nat.le_max_left 1 _))
  have hEndLe : L.seg1Vaddr + L.seg1MemSz ≤ MAX_USER_END := L.userEnd_le
  have hMaxUser : MAX_USER_END = 2 ^ 37 := rfl
  have hEhLen : elfHeaderBytes.length = 64 := rfl
  have hEPhoff : listReadU64LE srv.elfBytes 32 = 64 := by rw [listReadU64LE_prefix L.ehdr_at (by omega)]; rfl
  have hEPhent : listReadU16LE srv.elfBytes 54 = 56 := by rw [listReadU16LE_prefix L.ehdr_at (by omega)]; rfl
  have hEPhnum : listReadU16LE srv.elfBytes 56 = 2 := by rw [listReadU16LE_prefix L.ehdr_at (by omega)]; rfl
  have hPh0Bytes : BytesAt (srv.elfBytes.drop 64) 0 (phdrBytes 5 0 SEG0_VADDR L.seg0Len L.seg0Len) :=
    bytesAt_drop (d := 64) (off := 0) (by simpa using L.phdr0_at)
  have hPh1Bytes : BytesAt ((srv.elfBytes.drop 64).drop 56) 0 (phdrBytes 6 0 L.seg1Vaddr 0 L.seg1MemSz) := by
    have := bytesAt_drop (d := 120) (off := 0) (by simpa using L.phdr1_at)
    simpa [List.drop_drop] using this
  have hPh0 := listRead_phdr_fields hPh0Bytes (by decide) (by decide) (by decide) (by omega) (by omega)
  have hPh0Al : listReadU64LE (srv.elfBytes.drop 64) 48 = PAGE_ALIGN := listRead_phdr_align hPh0Bytes
  have hPh1 := listRead_phdr_fields hPh1Bytes (by decide) (by decide) (by omega) (by decide) (by omega)
  have hPh1Al : listReadU64LE ((srv.elfBytes.drop 64).drop 56) 48 = PAGE_ALIGN := listRead_phdr_align hPh1Bytes
  have hSeg1Mod16K : L.seg1Vaddr % ANE_PAGE_SIZE_16K = 0 := by
    rw [L.seg1Vaddr_eq]
    have h64 := alignUp_mod (SEG0_VADDR + L.seg0Len) PAGE_ALIGN (by decide)
    have hPA : PAGE_ALIGN = 65536 := rfl
    have h16 : ANE_PAGE_SIZE_16K = 16384 := rfl
    rw [hPA] at h64 ⊢; rw [h16]; omega
  have hSeg1Start : (L.seg1Vaddr / ANE_PAGE_SIZE_16K) * ANE_PAGE_SIZE_16K = L.seg1Vaddr := by
    rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hSeg1Mod16K)]
  have hSeg0EndLe1 : alignUp16K (SEG0_VADDR + L.seg0Len) ≤ L.seg1Vaddr := by
    rw [L.seg1Vaddr_eq]
    have hge := alignUp_ge (SEG0_VADDR + L.seg0Len) PAGE_ALIGN
    have hmod := alignUp_mod (SEG0_VADDR + L.seg0Len) PAGE_ALIGN (by decide)
    have hPA : PAGE_ALIGN = 65536 := rfl
    rw [hPA] at hge hmod ⊢
    unfold alignUp16K ANE_PAGE_SIZE_16K; omega
  have hSeg0EndGt : SEG0_VADDR < alignUp16K (SEG0_VADDR + L.seg0Len) := by
    unfold alignUp16K ANE_PAGE_SIZE_16K
    have : CFG_OFFSET = 0x800 := rfl; omega
  have hSeg1EndGt : L.seg1Vaddr < alignUp16K (L.seg1Vaddr + L.seg1MemSz) := by
    unfold alignUp16K ANE_PAGE_SIZE_16K; omega
  have hSeg1GeMin : MMAP_MIN_ADDR_16K ≤ L.seg1Vaddr := by
    have : MMAP_MIN_ADDR_16K = 65536 := rfl
    have : SEG0_VADDR = 0x400000 := rfl; omega
  have hNotShort : ¬ (L.seg0Len < 64) := by unfold CFG_OFFSET at hSeg0Ge; omega
  have hPhFits : ¬ (64 + 2 * 56 > L.seg0Len) := by unfold CFG_OFFSET at hSeg0Ge; omega
  have hSeg0Pos : 0 < L.seg0Len := by unfold CFG_OFFSET at hSeg0Ge; omega
  unfold checkElf16KPageSafe
  rw [hFileSz, hEPhoff, hEPhent, hEPhnum]
  simp only [hNotShort, hPhFits, show (56 != 56) = false from rfl, show (2 == 0) = false from rfl,
    show (64 == 0) = false from rfl, Bool.or_false, ↓reduceIte]
  unfold collectPtLoad16KSpans
  rw [hPh0.1, hPh0.2.2.1, hPh0.2.2.2.1, hPh0.2.2.2.2.2, hPh0Al]
  dsimp only
  simp only [hSeg0Pos, show (1 == 1) = true from rfl, decide_true, Bool.and_true,
    show PAGE_ALIGN < ANE_PAGE_SIZE_16K ↔ False by decide,
    show (PAGE_ALIGN % ANE_PAGE_SIZE_16K != 0) = false by decide,
    show ((PAGE_ALIGN &&& (PAGE_ALIGN - 1)) != 0) = false by decide,
    show (SEG0_VADDR % ANE_PAGE_SIZE_16K != 0 % ANE_PAGE_SIZE_16K) = false by decide,
    show (SEG0_VADDR / ANE_PAGE_SIZE_16K) * ANE_PAGE_SIZE_16K = SEG0_VADDR by decide,
    show SEG0_VADDR < MMAP_MIN_ADDR_16K ↔ False by decide,
    show ¬ (alignUp16K (SEG0_VADDR + L.seg0Len) ≤ SEG0_VADDR) by omega,
    decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  unfold collectPtLoad16KSpans
  rw [hPh1.1, hPh1.2.2.1, hPh1.2.2.2.1, hPh1.2.2.2.2.2, hPh1Al]
  dsimp only
  rw [hSeg1Mod16K, hSeg1Start]
  simp only [hSeg1MemPos, show (1 == 1) = true from rfl, decide_true, Bool.and_true,
    show PAGE_ALIGN < ANE_PAGE_SIZE_16K ↔ False by decide,
    show (PAGE_ALIGN % ANE_PAGE_SIZE_16K != 0) = false by decide,
    show ((PAGE_ALIGN &&& (PAGE_ALIGN - 1)) != 0) = false by decide,
    show (0 % ANE_PAGE_SIZE_16K) = 0 by decide, bne_self_eq_false,
    show ¬ (L.seg1Vaddr < MMAP_MIN_ADDR_16K) by omega,
    show ¬ (alignUp16K (L.seg1Vaddr + L.seg1MemSz) ≤ L.seg1Vaddr) by omega,
    decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  simp only [collectPtLoad16KSpans, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.isEmpty_cons, Bool.not_false,
    allSpansPairwiseDisjoint, List.all_cons, List.all_nil, Bool.and_true,
    page16KSpansDisjoint, hSeg0EndLe1, decide_true, Bool.true_or]

theorem compileChainToServerElfRaw_elf16KPageSafe {chain buf srv} {vc : VerifiedChain}
    (hKind : chain.kind = .dag vc)
    (h : compileChainToServerElfRaw chain = .ok (buf, srv)) :
    Elf16KPageSafe srv.elfBytes := by
  rcases compileChainToServerElfRaw_plan hKind h with ⟨P⟩
  exact ⟨⟨serverElfImage P.L, serverElfImage_parse P.L⟩, serverElf_check16KPageSafe P.L⟩

end Vane.Proofs.Elf.ServerLayout
