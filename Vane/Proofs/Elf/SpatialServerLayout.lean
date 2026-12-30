module

public import Vane.Proofs.Elf.SpatialServerPlan
public import Vane.Proofs.Elf.SpatialServerDecode
import all Vane.Elf.SpatialServerEmit
import all Vane.TaskStream
import all Vane.Proofs.Elf.Layout
import all Vane.Proofs.Elf.Loader
import all Vane.Proofs.Elf.Plan
import all Vane.Proofs.Elf.SpatialServerDecode
import all Vane.Proofs.Elf.SpatialServerPlan

public section

/-!
# Spatially Tiled `VaneServer` ELF64 Layout, Plan, Parse & 16 KiB Page Safety (`Vane.Proofs.Elf.SpatialServerLayout`)

Proves:
1. `SpatialServerLayout`, `SpatialServerPlan`, and `compileSpatialTiledToServerElfRaw_plan`.
2. `spSeg0Region`, `spSeg1Region`, `spElfImage`, `spElfImage_wellFormed`, `spElfImage_parse`,
   `spElf_check16KPageSafe`, and `compileSpatialTiledToServerElfRaw_elf16KPageSafe`.
-/

namespace Vane.Proofs.Elf.SpatialServerLayout

open AsmCore
open AsmCore.Process
open Arm64
open Arm64.Process
open Vane.Hwx
open Vane.Sections
open Vane.Pe
open Vane.Backend.SpatialTile
open Vane.VerifyTileView
open Vane.VerifiedHwx
open Vane.UnifiedChain
open Vane.Elf
open Vane.Elf.AArch64
open Vane.Spec
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Proofs.Elf.Decode
open Vane.Proofs.Elf.SpatialServerDecode
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Loader
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.SpatialServerPlan

-- ============================================================================
-- 1. `SpatialServerLayout` & `SpatialServerPlan`
-- ============================================================================

/-- Complete Segment 0 & Segment 1 layout witness for `compileSpatialTiledToServerElfRaw chain vt = .ok (buf, srv)`. -/
structure SpatialServerLayout (chain : VerifiedUnifiedChain) (buf : ByteArray) (srv : CompiledOnnxServer) where
  numSlots : Nat
  numSlots_eq : numSlots = chain.stageHwx.size
  numSlots_pos : 0 < numSlots
  numSlots_le : numSlots ≤ SPATIAL_MAX_SERVER_SLOTS
  devPathOff : Nat
  devPathOff_eq : devPathOff = CFG_OFFSET + 24 * 8
  slotFdsBssOff : Nat
  loadArgsBssOff : Nat
  reqBufBssOff : Nat
  inBaseBssOff : Nat
  totalInputBytes : Nat
  totalInputBytes_pos : 0 < totalInputBytes
  totalInputBytes_mod64 : totalInputBytes % 64 = 0
  totalInputBytes_le : totalInputBytes ≤ MAX_RW_BYTES
  outBaseBssOff : Nat
  totalOutputBytes : Nat
  totalOutputBytes_pos : 0 < totalOutputBytes
  totalOutputBytes_mod64 : totalOutputBytes % 64 = 0
  totalOutputBytes_le : totalOutputBytes ≤ MAX_RW_BYTES
  tileInBufBssOff : Nat
  maxTileInBytes : Nat
  tileOutBufBssOff : Nat
  maxTileOutBytes : Nat
  fullInD : TensorDims
  totalOutC : Nat
  fullOutH : Nat
  fullOutW : Nat
  reqNonNaN : Bool
  reqNeNorm : Bool
  shmLayout : ShmSlotLayout
  shmLayout_eq : srv.shmSlotLayout = shmLayout
  shmLayout_wf : shmSlotLayoutWellFormed shmLayout
  shmTotalSize_pos : 0 < shmLayout.totalSize
  shmTotalSize_le : shmLayout.totalSize ≤ SPATIAL_MAX_SHM_BYTES
  slots : List ElfSlotLayout
  slots_len : slots.length = numSlots
  slotTableOff : Nat
  progSpecs : List SpatialProgSpec
  progSpecs_len : progSpecs.length = numSlots
  progBufTablesOff : Nat
  tileSteps : List SpatialTileStepSpec
  tileSteps_pos : 0 < tileSteps.length
  tileTableOff : Nat
  totalBssUsed : Nat
  seg0Len : Nat
  seg1Vaddr : Nat
  seg1MemSz : Nat
  buf_size : buf.size = seg0Len
  elfBytes_eq : srv.elfBytes = baBytes buf
  reqNonNaN_srv : srv.reqNonNaN = reqNonNaN
  reqNeNorm_srv : srv.reqNeNorm = reqNeNorm
  seg0Len_ge_hdr : CFG_OFFSET + 24 * 8 ≤ seg0Len
  seg1Vaddr_eq : seg1Vaddr = alignUp (SEG0_VADDR + seg0Len) PAGE_ALIGN
  seg1MemSz_eq : seg1MemSz = alignUp (Nat.max 1 totalBssUsed) PAGE_ALIGN
  userEnd_le : seg1Vaddr + seg1MemSz ≤ MAX_USER_END
  ehdr_at : BytesAt srv.elfBytes 0 elfHeaderBytes
  phdr0_at : BytesAt srv.elfBytes 64 (phdrBytes 5 0 SEG0_VADDR seg0Len seg0Len)
  phdr1_at : BytesAt srv.elfBytes 120 (phdrBytes 6 0 seg1Vaddr 0 seg1MemSz)
  text_at : BytesAt srv.elfBytes ENTRY_OFFSET (baBytes (encodeInstrs spatialServerStartInstrs))
  cfg_fields : List Nat
  cfg_fields_eq : cfg_fields =
    [ SEG0_VADDR + devPathOff, numSlots, SEG0_VADDR + slotTableOff, tileSteps.length,
      SEG0_VADDR + tileTableOff, seg1Vaddr + inBaseBssOff, totalInputBytes,
      seg1Vaddr + outBaseBssOff, totalOutputBytes, seg1Vaddr + tileInBufBssOff,
      fullInD.c, if reqNonNaN then 1 else 0,
      seg1Vaddr + slotFdsBssOff, seg1Vaddr + loadArgsBssOff,
      if reqNeNorm then 1 else 0, seg1Vaddr + reqBufBssOff,
      shmLayout.slotStride, shmLayout.outOffset, shmLayout.totalSize,
      surfPlane fullInD, surfRow fullInD,
      totalOutC, surfPlane { c := totalOutC, h := fullOutH, w := fullOutW },
      surfRow { c := totalOutC, h := fullOutH, w := fullOutW } ]
  cfg_at : ∀ k (hk : k < cfg_fields.length),
    BytesAt srv.elfBytes (CFG_OFFSET + 8 * k) (u64BytesLE (cfg_fields[k]'hk))
  devPath_at : BytesAt srv.elfBytes devPathOff (baBytes ABI_ANE_DEV_PATH.toUTF8 ++ [0#8])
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
  progBufTables_at : ∀ i (hi : i < progSpecs.length),
    BytesAt srv.elfBytes (progBufTablesOff + 32 * i)
      (progBufTableEntryBytes seg1Vaddr tileInBufBssOff tileOutBufBssOff (progSpecs[i]'hi))
  tileTable_at : ∀ i (hi : i < tileSteps.length),
    BytesAt srv.elfBytes (tileTableOff + 112 * i)
      (tileStepEntryBytes progBufTablesOff seg1Vaddr (tileSteps[i]'hi))

/-- Complete semantic spatially-tiled plan for `compileSpatialTiledToServerElfRaw chain vt = .ok (buf, srv)`. -/
structure SpatialServerPlan (chain : VerifiedUnifiedChain) (vt : VerifiedTiledWithViews)
    (buf : ByteArray) (srv : CompiledOnnxServer) where
  L : SpatialServerLayout chain buf srv
  fullDesc : MultiDagAneDesc
  fullDesc_eq : extractMultiDagAne? vt.prog = some fullDesc
  inputs_size : fullDesc.inputs.size = 1
  staticInputs_empty : fullDesc.staticInputs = #[]
  outputs_nonempty : 0 < fullDesc.outputs.size
  fullIn_dims : (fullDesc.inputs[0]'(by omega)).dims = L.fullInD
  fullIn_pos : 0 < L.fullInD.c ∧ 0 < L.fullInD.h ∧ 0 < L.fullInD.w
  fullOut_h : L.fullOutH = vt.tiled.output.h
  fullOut_w : L.fullOutW = vt.tiled.output.w
  fullOut_c : L.totalOutC = vt.tiled.output.c
  fullOut_pos : 0 < L.totalOutC ∧ 0 < L.fullOutH ∧ 0 < L.fullOutW
  outputs_c_sum : L.totalOutC = (fullDesc.outputs.toList.map (fun o => o.dims.c)).sum
  outputs_dims : ∀ o ∈ fullDesc.outputs.toList, 0 < o.dims.c ∧ o.dims.h = L.fullOutH ∧ o.dims.w = L.fullOutW
  totalInputBytes_eq : L.totalInputBytes = surfSpan L.fullInD
  totalOutputBytes_eq : L.totalOutputBytes = surfSpan { c := L.totalOutC, h := L.fullOutH, w := L.fullOutW }
  programs_size : vt.tiled.programs.size = L.numSlots
  h16_single_prog : vt.tiled.target = .h16 → L.numSlots = 1
  tiles_size : vt.tiled.tiles.size = L.tileSteps.length
  slotFdsBssOff_eq : L.slotFdsBssOff = 0
  loadArgsBssOff_eq : L.loadArgsBssOff = alignUp (L.numSlots * 8) 64
  reqBufBssOff_eq : L.reqBufBssOff = alignUp (L.loadArgsBssOff + 320) 64
  inBaseBssOff_eq : L.inBaseBssOff = alignUp (L.reqBufBssOff + 64) 64
  outBaseBssOff_eq : L.outBaseBssOff = alignUp (L.inBaseBssOff + L.totalInputBytes) 64
  tileInBufBssOff_eq : L.tileInBufBssOff = alignUp (L.outBaseBssOff + L.totalOutputBytes) 64
  tileOutBufBssOff_eq : L.tileOutBufBssOff = alignUp (L.tileInBufBssOff + L.maxTileInBytes) 64
  totalBssUsed_eq : L.totalBssUsed = L.tileOutBufBssOff + L.maxTileOutBytes
  maxTileIn_pos : 0 < L.maxTileInBytes
  maxTileOut_pos : 0 < L.maxTileOutBytes
  reqNonNaN_eq : L.reqNonNaN = unifiedChainRequiresNonNaNInputs chain
  reqNeNorm_eq : L.reqNeNorm = unifiedChainRequiresNeNormInputs chain
  shmLayout_mk : L.shmLayout = mkSpatialShmSlotLayout L.totalInputBytes L.totalOutputBytes
  prog_valid : ∀ i (hi : i < L.numSlots),
    let sp := L.progSpecs[i]'(L.progSpecs_len ▸ hi)
    SpatialProgValid vt.tiled.target L.fullInD.c L.totalOutC
      (vt.tiled.programs[i]'(programs_size ▸ hi)) (chain.stageHwx[i]'(L.numSlots_eq ▸ hi)) sp ∧
    sp.tileInBytes ≤ L.maxTileInBytes ∧ sp.tileOutBytes ≤ L.maxTileOutBytes
  tile_valid : ∀ i (hi : i < vt.tiled.tiles.size),
    SpatialTileStepValid L.fullInD L.totalOutC L.fullOutH L.fullOutW
      L.inBaseBssOff L.outBaseBssOff L.tileOutBufBssOff vt.tiled.programs
      (vt.tiled.tiles[i]'hi) (L.tileSteps[i]'(tiles_size ▸ hi))

/-- Segment 1 `.bss` virtual address at byte offset `off` inside a spatial server ELF. -/
@[expose] def spBssAddr {chain buf srv} (L : SpatialServerLayout chain buf srv) (off : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (L.seg1Vaddr + off)

theorem spBssAddr_add {chain buf srv} (L : SpatialServerLayout chain buf srv) (off d : Nat) :
    spBssAddr L off + BitVec.ofNat 64 d = spBssAddr L (off + d) := by
  unfold spBssAddr; rw [bv64_add_ofNat, Nat.add_assoc]

private theorem emitSpatialSeg0Tail_layout {chain : VerifiedUnifiedChain}
    {fullInD : TensorDims} {totalOutC fullOutH fullOutW totalInputBytes totalOutputBytes : Nat}
    {shmLayout : ShmSlotLayout} {startBytes bufOut : ByteArray} {srv : CompiledOnnxServer}
    {progSpecs : List SpatialProgSpec} {maxTileInBytes maxTileOutBytes : Nat}
    {inBaseBssOff outBaseBssOff tileInBufBssOff tileOutBufBssOff totalBssUsed : Nat}
    {tileSteps : List SpatialTileStepSpec}
    (hStartEq : startBytes = encodeInstrs spatialServerStartInstrs)
    (hStartSz : startBytes.size = 1180)
    (hnsPos : 0 < chain.stageHwx.size) (hnsMax : chain.stageHwx.size ≤ SPATIAL_MAX_SERVER_SLOTS)
    (hProgLen : progSpecs.length = chain.stageHwx.size)
    (hTilePos : 0 < tileSteps.length)
    (hInPos : 0 < totalInputBytes) (hInMod : totalInputBytes % 64 = 0) (hInLe : totalInputBytes ≤ MAX_RW_BYTES)
    (hOutPos : 0 < totalOutputBytes) (hOutMod : totalOutputBytes % 64 = 0) (hOutLe : totalOutputBytes ≤ MAX_RW_BYTES)
    (hShmMk : shmLayout = mkSpatialShmSlotLayout totalInputBytes totalOutputBytes)
    (hShmPos : 0 < shmLayout.totalSize) (hShmLe : shmLayout.totalSize ≤ SPATIAL_MAX_SHM_BYTES)
    (h : emitSpatialSeg0Tail chain fullInD totalOutC fullOutH fullOutW totalInputBytes totalOutputBytes
      shmLayout startBytes progSpecs maxTileInBytes maxTileOutBytes
      inBaseBssOff outBaseBssOff tileInBufBssOff tileOutBufBssOff totalBssUsed tileSteps =
      .ok (bufOut, srv)) :
    ∃ L : SpatialServerLayout chain bufOut srv,
      L.slotFdsBssOff = 0 ∧
      L.loadArgsBssOff = alignUp (chain.stageHwx.size * 8) 64 ∧
      L.reqBufBssOff = alignUp (alignUp (chain.stageHwx.size * 8) 64 + 320) 64 ∧
      L.inBaseBssOff = inBaseBssOff ∧ L.totalInputBytes = totalInputBytes ∧
      L.outBaseBssOff = outBaseBssOff ∧ L.totalOutputBytes = totalOutputBytes ∧
      L.tileInBufBssOff = tileInBufBssOff ∧ L.maxTileInBytes = maxTileInBytes ∧
      L.tileOutBufBssOff = tileOutBufBssOff ∧ L.maxTileOutBytes = maxTileOutBytes ∧
      L.fullInD = fullInD ∧ L.totalOutC = totalOutC ∧
      L.fullOutH = fullOutH ∧ L.fullOutW = fullOutW ∧
      L.totalBssUsed = totalBssUsed ∧
      L.reqNonNaN = unifiedChainRequiresNonNaNInputs chain ∧
      L.reqNeNorm = unifiedChainRequiresNeNormInputs chain ∧
      L.shmLayout = shmLayout ∧
      L.progSpecs = progSpecs ∧ L.tileSteps = tileSteps := by
  unfold emitSpatialSeg0Tail at h; dsimp only [] at h
  let numSlots := chain.stageHwx.size
  let fullOutD : TensorDims := { c := totalOutC, h := fullOutH, w := fullOutW }
  let loadArgsBssOff := alignUpNat (numSlots * 8) 64
  let reqBufBssOff := alignUpNat (loadArgsBssOff + 320) 64
  let devPathOff := CFG_OFFSET + 24 * 8
  let afterDevPath := devPathOff + ABI_ANE_DEV_PATH.toUTF8.size + 1
  let slotPair := layoutSlotsRodataAux chain.stageHwx 0 afterDevPath []
  let slotLayouts := slotPair.1; let afterSlotBlobs := slotPair.2
  let slotTableOff := alignUpNat afterSlotBlobs 8; let afterSlotTable := slotTableOff + numSlots * 32
  let progBufTablesOff := alignUpNat afterSlotTable 8; let afterProgBufTables := progBufTablesOff + numSlots * 32
  let tileTableOff := alignUpNat afterProgBufTables 8; let seg0Len := tileTableOff + tileSteps.length * 112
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
    [ SEG0_VADDR + devPathOff, numSlots, SEG0_VADDR + slotTableOff, tileSteps.length,
      SEG0_VADDR + tileTableOff, seg1Vaddr + inBaseBssOff, totalInputBytes,
      seg1Vaddr + outBaseBssOff, totalOutputBytes, seg1Vaddr + tileInBufBssOff,
      fullInD.c, if reqNonNaN then 1 else 0,
      seg1Vaddr + 0, seg1Vaddr + loadArgsBssOff,
      if reqNeNorm then 1 else 0, seg1Vaddr + reqBufBssOff,
      shmLayout.slotStride, shmLayout.outOffset, shmLayout.totalSize,
      surfPlane fullInD, surfRow fullInD,
      totalOutC, surfPlane fullOutD, surfRow fullOutD ]
  let bCfg :=
    pushU64LE (pushU64LE (pushU64LE (pushU64LE (pushU64LE (pushU64LE (pushU64LE (pushU64LE
    (pushU64LE (pushU64LE (pushU64LE (pushU64LE (pushU64LE (pushU64LE (pushU64LE (pushU64LE
    (pushU64LE (pushU64LE (pushU64LE (pushU64LE (pushU64LE (pushU64LE (pushU64LE (pushU64LE b6
      (SEG0_VADDR + devPathOff)) numSlots) (SEG0_VADDR + slotTableOff)) tileSteps.length)
      (SEG0_VADDR + tileTableOff)) (seg1Vaddr + inBaseBssOff)) totalInputBytes)
      (seg1Vaddr + outBaseBssOff)) totalOutputBytes) (seg1Vaddr + tileInBufBssOff))
      fullInD.c) (if reqNonNaN then 1 else 0)) (seg1Vaddr + 0)) (seg1Vaddr + loadArgsBssOff))
      (if reqNeNorm then 1 else 0)) (seg1Vaddr + reqBufBssOff))
      shmLayout.slotStride) shmLayout.outOffset) shmLayout.totalSize)
      (surfPlane fullInD)) (surfRow fullInD)) totalOutC) (surfPlane fullOutD)) (surfRow fullOutD)
  let bDev := pushCString bCfg ABI_ANE_DEV_PATH
  let bSlots := emitSlotBlobsAux bDev chain.stageHwx slotLayouts 0
  let bSlotTblPad := padToAlign bSlots 8; let bSlotTbl := emitSlotTableAux bSlotTblPad slotLayouts
  let bProgPad := padToAlign bSlotTbl 8
  let bProg := emitSpatialProgBufTablesAux bProgPad seg1Vaddr tileInBufBssOff tileOutBufBssOff progSpecs
  let bTilePad := padToAlign bProg 8
  let bFinal := emitSpatialTileTableAux bTilePad progBufTablesOff seg1Vaddr tileSteps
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
  have hs5 : b5.size = ENTRY_OFFSET + 1180 := by simp [b5, ByteArray.size_append, hs4, hStartSz]
  have hs6 : b6.size = CFG_OFFSET := by rw [pushZeroBytes_size, hs5]; decide
  have hsCfg : bCfg.size = devPathOff := by simp [bCfg, pushU64LE_size, hs6, devPathOff]
  have hsDev : bDev.size = afterDevPath := by
    have := congrArg List.length (baBytes_pushCString bCfg ABI_ANE_DEV_PATH)
    simp only [baBytes_length, List.length_append, List.length_singleton, hsCfg] at this; exact this
  have hSlotSpec : SlotLayoutInv chain.stageHwx 0 slotLayouts afterDevPath afterSlotBlobs :=
    layoutSlotsRodataAux_spec chain.stageHwx 0 afterDevPath
  have hSlotLen : slotLayouts.length = numSlots := by simpa [numSlots] using hSlotSpec.1
  rcases hSlotSpec.2 bDev hsDev with ⟨⟨sSlots, hsSlotsBa⟩, hsSlotsSz, hSlotAt⟩
  have hsSlotTblPad : bSlotTblPad.size = slotTableOff := by
    rw [padToAlign_size]; exact congrArg (alignUpNat · 8) hsSlotsSz
  have hSlotTblLen : (slotLayouts.flatMap (fun l => slotTableEntryBytes (toElfSlotLayout l))).length = 32 * slotLayouts.length :=
    flatMap_fixed_length _ _ 32 (fun _ _ => rfl)
  have hsSlotTbl : bSlotTbl.size = afterSlotTable := by
    have h := congrArg List.length (baBytes_emitSlotTableAux bSlotTblPad slotLayouts)
    simp only [baBytes_length, List.length_append, hSlotTblLen, hsSlotTblPad, hSlotLen] at h
    exact (show bSlotTbl.size = _ from h).trans (by omega)
  have hsProgPad : bProgPad.size = progBufTablesOff := by
    rw [padToAlign_size]; exact congrArg (alignUpNat · 8) hsSlotTbl
  have hProgFlatLen : (progSpecs.flatMap (progBufTableEntryBytes seg1Vaddr tileInBufBssOff tileOutBufBssOff)).length =
      32 * progSpecs.length :=
    flatMap_fixed_length _ _ 32 (fun sp _ => progBufTableEntryBytes_length seg1Vaddr tileInBufBssOff tileOutBufBssOff sp)
  have hsProg : bProg.size = afterProgBufTables := by
    have h := congrArg List.length (baBytes_emitSpatialProgBufTablesAux bProgPad seg1Vaddr tileInBufBssOff tileOutBufBssOff progSpecs)
    simp only [baBytes_length, List.length_append, hProgFlatLen, hsProgPad, hProgLen] at h
    exact (show bProg.size = _ from h).trans (by omega)
  have hsTilePad : bTilePad.size = tileTableOff := by
    rw [padToAlign_size]; exact congrArg (alignUpNat · 8) hsProg
  have hProg_to_Final : ∃ s, baBytes bFinal = baBytes bProg ++ s :=
    ⟨_, by simp only [bFinal, bTilePad, baBytes_emitSpatialTileTableAux, baBytes_padToAlign, List.append_assoc]; rfl⟩
  have hSlotTbl_to_Final : ∃ s, baBytes bFinal = baBytes bSlotTbl ++ s := by
    rcases hProg_to_Final with ⟨s, hs⟩
    exact ⟨_, by rw [hs]; simp only [bProg, bProgPad, baBytes_emitSpatialProgBufTablesAux, baBytes_padToAlign, List.append_assoc]; rfl⟩
  have hSlots_to_Final : ∃ s, baBytes bFinal = baBytes bSlots ++ s := by
    rcases hSlotTbl_to_Final with ⟨s, hs⟩
    exact ⟨_, by rw [hs]; simp only [bSlotTbl, bSlotTblPad, baBytes_emitSlotTableAux, baBytes_padToAlign, List.append_assoc]; rfl⟩
  have hDev_to_Final : ∃ s, baBytes bFinal = baBytes bDev ++ s := by
    rcases hSlots_to_Final with ⟨s, hs⟩; exact ⟨sSlots ++ s, by rw [hs, hsSlotsBa, List.append_assoc]⟩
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
  rcases hSlots_to_Final with ⟨sSlotsF, hsSlotsF⟩; rcases hSlotTbl_to_Final with ⟨sSlotTblF, hsSlotTblF⟩
  rcases hProg_to_Final with ⟨sProgF, hsProgF⟩
  have hFinalSizeEq : bFinal.size = seg0Len := by
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hFinalSz; exact hFinalSz
  have hSeg0Ge : CFG_OFFSET + 24 * 8 ≤ seg0Len := by
    have := congrArg List.length hsCfgF
    simp only [baBytes_length, List.length_append, hFinalSizeEq, hsCfg, devPathOff] at this; omega
  have hCfgBa : baBytes bCfg = baBytes b6 ++ cfgVals.flatMap u64BytesLE := by
    simp only [bCfg, cfgVals, baBytes_pushU64LE, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc]
  have hUserEndLe : seg1Vaddr + seg1MemSz ≤ MAX_USER_END := Nat.le_of_not_lt hEndLe
  have hShmWf : shmSlotLayoutWellFormed shmLayout := by
    rw [hShmMk]
    unfold shmSlotLayoutWellFormed mkSpatialShmSlotLayout SPATIAL_NUM_SHM_SLOTS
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
    slotFdsBssOff := 0, loadArgsBssOff := loadArgsBssOff, reqBufBssOff := reqBufBssOff
    inBaseBssOff := inBaseBssOff, totalInputBytes := totalInputBytes
    totalInputBytes_pos := hInPos, totalInputBytes_mod64 := hInMod, totalInputBytes_le := hInLe
    outBaseBssOff := outBaseBssOff, totalOutputBytes := totalOutputBytes
    totalOutputBytes_pos := hOutPos, totalOutputBytes_mod64 := hOutMod, totalOutputBytes_le := hOutLe
    tileInBufBssOff := tileInBufBssOff, maxTileInBytes := maxTileInBytes
    tileOutBufBssOff := tileOutBufBssOff, maxTileOutBytes := maxTileOutBytes
    fullInD := fullInD, totalOutC := totalOutC, fullOutH := fullOutH, fullOutW := fullOutW
    reqNonNaN := reqNonNaN, reqNeNorm := reqNeNorm
    shmLayout := shmLayout, shmLayout_eq := by rw [hSrvEq]
    shmLayout_wf := hShmWf, shmTotalSize_pos := hShmPos, shmTotalSize_le := hShmLe
    slots := slotLayouts.map toElfSlotLayout, slots_len := by simp [hSlotLen]
    slotTableOff := slotTableOff
    progSpecs := progSpecs, progSpecs_len := hProgLen
    progBufTablesOff := progBufTablesOff
    tileSteps := tileSteps, tileSteps_pos := hTilePos
    tileTableOff := tileTableOff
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
      rw [hElfByteList, hs5F, ← hStartEq]
      have h1 := BytesAt.self_right (baBytes b4) (baBytes startBytes)
      rw [baBytes_length, hs4] at h1
      have : baBytes b5 = baBytes b4 ++ baBytes startBytes := baBytes_append b4 startBytes
      rw [this]; exact h1.append_left
    cfg_fields := cfgVals, cfg_fields_eq := rfl
    cfg_at := fun k hk => by
      rw [hElfByteList, hsCfgF, hCfgBa]
      have h1 := BytesAt.self_right (baBytes b6) (cfgVals.flatMap u64BytesLE)
      rw [baBytes_length, hs6] at h1
      exact (h1.trans (flatMap_fixed_BytesAt cfgVals u64BytesLE 8 (fun _ _ => rfl) k hk)).append_left
    devPath_at := by
      rw [hElfByteList, hsDevF]
      have h1 := BytesAt.self_right (baBytes bCfg) (baBytes ABI_ANE_DEV_PATH.toUTF8 ++ [0#8])
      rw [baBytes_length, hsCfg] at h1
      have : baBytes bDev = baBytes bCfg ++ (baBytes ABI_ANE_DEV_PATH.toUTF8 ++ [0#8]) := by
        simp [bDev, baBytes_pushCString, List.append_assoc]
      rw [this]; exact h1.append_left
    slot_blobs_at := fun i hi hvh => by
      have hi' : i < slotLayouts.length := by simpa using hi
      have hAt := hSlotAt i hi' (by simpa using hvh)
      simp only [Nat.zero_add] at hAt
      simp only [List.getElem_map]
      rcases hAt with ⟨h1, h2, h3, h4, h5, ha1, ha2, ha3, ha4, ha5, ha6⟩
      rw [hElfByteList, hsSlotsF]
      exact ⟨h1, h2, h3, h4, h5, ha1.append_left, ha2.append_left, ha3.append_left,
        ha4.append_left, ha5.append_left, ha6.append_left⟩
    slotTable_at := fun i hi => by
      have hi' : i < slotLayouts.length := by simpa using hi
      rw [hElfByteList, hsSlotTblF, baBytes_emitSlotTableAux]
      have h1 := BytesAt.self_right (baBytes bSlotTblPad)
        (slotLayouts.flatMap (fun l => slotTableEntryBytes (toElfSlotLayout l)))
      rw [baBytes_length, hsSlotTblPad] at h1
      have h2 := flatMap_fixed_BytesAt slotLayouts (fun l => slotTableEntryBytes (toElfSlotLayout l)) 32
        (fun _ _ => rfl) i hi'
      simpa [List.getElem_map] using (h1.trans h2).append_left
    progBufTables_at := fun i hi => by
      rw [hElfByteList, hsProgF, baBytes_emitSpatialProgBufTablesAux]
      have h1 := BytesAt.self_right (baBytes bProgPad)
        (progSpecs.flatMap (progBufTableEntryBytes seg1Vaddr tileInBufBssOff tileOutBufBssOff))
      rw [baBytes_length, hsProgPad] at h1
      have h2 := flatMap_fixed_BytesAt progSpecs
        (progBufTableEntryBytes seg1Vaddr tileInBufBssOff tileOutBufBssOff) 32
        (fun sp _ => progBufTableEntryBytes_length seg1Vaddr tileInBufBssOff tileOutBufBssOff sp) i hi
      exact (h1.trans h2).append_left
    tileTable_at := fun i hi => by
      rw [hElfByteList, baBytes_emitSpatialTileTableAux]
      have h1 := BytesAt.self_right (baBytes bTilePad)
        (tileSteps.flatMap (tileStepEntryBytes progBufTablesOff seg1Vaddr))
      rw [baBytes_length, hsTilePad] at h1
      have h2 := flatMap_fixed_BytesAt tileSteps
        (tileStepEntryBytes progBufTablesOff seg1Vaddr) 112
        (fun st _ => tileStepEntryBytes_length progBufTablesOff seg1Vaddr st) i hi
      exact h1.trans h2
  }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Extract a full semantic `SpatialServerPlan` from `compileSpatialTiledToServerElfRaw chain vt = .ok (buf, srv)`. -/
theorem compileSpatialTiledToServerElfRaw_plan {chain : VerifiedUnifiedChain} {vt : VerifiedTiledWithViews}
    {buf : ByteArray} {srv : CompiledOnnxServer}
    (h : compileSpatialTiledToServerElfRaw chain vt = .ok (buf, srv)) :
    Nonempty (SpatialServerPlan chain vt buf srv) := by
  unfold compileSpatialTiledToServerElfRaw at h; dsimp only [] at h
  rcases Layout.except_ite_ok h with ⟨hNs0, h⟩
  rcases Layout.except_ite_ok h with ⟨hNsMax, h⟩
  rcases Layout.except_ite_ok h with ⟨hProgSz, h⟩
  rcases Layout.except_ite_ok h with ⟨hH16, h⟩
  rcases Layout.except_ite_ok h with ⟨hTilesNe, h⟩
  cases hDesc : extractMultiDagAne? vt.prog with
  | none => simp [hDesc, bind, Except.bind] at h
  | some fullDesc =>
    simp only [hDesc, bind, Except.bind] at h
    rcases Layout.except_ite_ok h with ⟨hInSz, h⟩
    rcases Layout.except_ite_ok h with ⟨hStatEmp, h⟩
    rcases Layout.except_ite_ok h with ⟨hOutNe, h⟩
    have hInSzEq : fullDesc.inputs.size = 1 := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hInSz; exact hInSz
    rw [Array.getElem?_eq_getElem (by omega)] at h
    dsimp only at h
    rcases Layout.except_ite_ok h with ⟨hInDims, h⟩
    rcases Layout.except_ite_ok h with ⟨hOutDims, h⟩
    cases hOuts : validateSpatialOutputsAux vt.tiled.output.h vt.tiled.output.w fullDesc.outputs.toList 0 with
    | error e => simp [hOuts] at h
    | ok totalOutC =>
      simp only [hOuts] at h
      rcases Layout.except_ite_ok h with ⟨hOutC, h⟩
      rcases Layout.except_ite_ok h with ⟨hTotInB, h⟩
      rcases Layout.except_ite_ok h with ⟨hTotOutB, h⟩
      rcases Layout.except_ite_ok h with ⟨hShmB, h⟩
      rw [assemble_spatialServerStartAsmItems] at h
      dsimp only at h
      rcases Layout.except_ite_ok h with ⟨_, h⟩
      cases hProgs : validateSpatialProgramsAux vt.tiled.target (fullDesc.inputs[0]'(by omega)).dims.c totalOutC
          vt.tiled.programs chain.stageHwx 0 0 0 [] with
      | error e => simp [hProgs] at h
      | ok pRes =>
        rcases pRes with ⟨progSpecs, maxTileInBytes, maxTileOutBytes⟩
        simp only [hProgs] at h
        rcases Layout.except_ite_ok h with ⟨hMaxB, h⟩
        cases hTiles : planSpatialTilesAux (fullDesc.inputs[0]'(by omega)).dims totalOutC
            vt.tiled.output.h vt.tiled.output.w
            (alignUpNat (alignUpNat (alignUpNat (chain.stageHwx.size * 8) 64 + 320) 64 + 64) 64)
            (alignUpNat (alignUpNat (alignUpNat (alignUpNat (chain.stageHwx.size * 8) 64 + 320) 64 + 64) 64 +
              surfSpan (fullDesc.inputs[0]'(by omega)).dims) 64)
            (alignUpNat (alignUpNat (alignUpNat (alignUpNat (alignUpNat (alignUpNat (chain.stageHwx.size * 8) 64 + 320) 64 + 64) 64 +
              surfSpan (fullDesc.inputs[0]'(by omega)).dims) 64 +
              surfSpan { c := totalOutC, h := vt.tiled.output.h, w := vt.tiled.output.w }) 64 + maxTileInBytes) 64)
            vt.tiled.programs vt.tiled.tiles 0 [] with
        | error e => simp [hTiles] at h
        | ok tileSteps =>
          simp only [hTiles] at h
          have hNsPos : 0 < chain.stageHwx.size := by simp only [beq_iff_eq] at hNs0; omega
          have hNsLe : chain.stageHwx.size ≤ SPATIAL_MAX_SERVER_SLOTS := Nat.le_of_not_lt hNsMax
          have hProgSzEq : vt.tiled.programs.size = chain.stageHwx.size := by
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hProgSz; exact hProgSz
          have hH16S : vt.tiled.target = .h16 → chain.stageHwx.size = 1 := by
            intro ht; rw [ht] at hH16
            have hbeq : (TaskStream.Target.h16 == TaskStream.Target.h16) = true := by decide
            rw [hbeq] at hH16
            simp only [Bool.true_and, decide_eq_true_eq] at hH16; omega
          have hTilesPos : 0 < vt.tiled.tiles.size := by
            simp only [Array.isEmpty, decide_eq_true_eq] at hTilesNe; omega
          have hStatEmpEq : fullDesc.staticInputs = #[] := by
            simp only [Bool.not_eq_true', Array.isEmpty, decide_eq_false_iff_not, Decidable.not_not] at hStatEmp
            exact Array.eq_empty_of_size_eq_zero hStatEmp
          have hOutNePos : 0 < fullDesc.outputs.size := by
            simp only [Array.isEmpty, decide_eq_true_eq] at hOutNe; omega
          have hInPos : 0 < (fullDesc.inputs[0]'(by omega)).dims.c ∧
              0 < (fullDesc.inputs[0]'(by omega)).dims.h ∧
              0 < (fullDesc.inputs[0]'(by omega)).dims.w := by
            simp only [Bool.or_eq_true, beq_iff_eq] at hInDims; omega
          have hOutHWPos : 0 < vt.tiled.output.h ∧ 0 < vt.tiled.output.w := by
            simp only [Bool.or_eq_true, beq_iff_eq] at hOutDims; omega
          have hOutCEq : 0 < totalOutC ∧ totalOutC = vt.tiled.output.c := by
            simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hOutC; omega
          have hTotInOk : 0 < surfSpan (fullDesc.inputs[0]'(by omega)).dims ∧
              surfSpan (fullDesc.inputs[0]'(by omega)).dims % 64 = 0 ∧
              surfSpan (fullDesc.inputs[0]'(by omega)).dims ≤ MAX_RW_BYTES := by
            simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hTotInB; omega
          have hTotOutOk : 0 < surfSpan { c := totalOutC, h := vt.tiled.output.h, w := vt.tiled.output.w } ∧
              surfSpan { c := totalOutC, h := vt.tiled.output.h, w := vt.tiled.output.w } % 64 = 0 ∧
              surfSpan { c := totalOutC, h := vt.tiled.output.h, w := vt.tiled.output.w } ≤ MAX_RW_BYTES := by
            simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hTotOutB; omega
          have hShmOk : 0 < (mkSpatialShmSlotLayout (surfSpan (fullDesc.inputs[0]'(by omega)).dims)
              (surfSpan { c := totalOutC, h := vt.tiled.output.h, w := vt.tiled.output.w })).totalSize ∧
              (mkSpatialShmSlotLayout (surfSpan (fullDesc.inputs[0]'(by omega)).dims)
              (surfSpan { c := totalOutC, h := vt.tiled.output.h, w := vt.tiled.output.w })).totalSize ≤ SPATIAL_MAX_SHM_BYTES := by
            simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hShmB; omega
          have hMaxOk : 0 < maxTileInBytes ∧ 0 < maxTileOutBytes := by
            simp only [Bool.or_eq_true, beq_iff_eq] at hMaxB; omega
          rcases validateSpatialOutputsAux_spec hOuts with ⟨hOutSum, hOutDimsAll⟩
          simp only [Nat.zero_add] at hOutSum
          rcases validateSpatialProgramsAux_spec (idx := 0) (acc := []) hProgSzEq rfl (Nat.zero_le _)
            (fun _ hi => absurd hi (Nat.not_lt_zero _)) hProgs with
            ⟨hProgSpecLen, _, _, hProgSpecAll⟩
          rcases planSpatialTilesAux_spec (idx := 0) (acc := []) rfl (Nat.zero_le _)
            (fun _ hi => absurd hi (Nat.not_lt_zero _)) hTiles with
            ⟨hTileStepLen, hTileStepAll⟩
          rcases emitSpatialSeg0Tail_layout rfl encodeInstrs_spatialServerStartInstrs_size
            hNsPos hNsLe hProgSpecLen (by omega)
            hTotInOk.1 hTotInOk.2.1 hTotInOk.2.2
            hTotOutOk.1 hTotOutOk.2.1 hTotOutOk.2.2
            rfl hShmOk.1 hShmOk.2 h with
            ⟨L, hSf, hLa, hRb, hInB, hTotIn, hOutB, hTotOut, hTiB, hMTi, hToB, hMTo,
             hFIn, hTOutC, hFOH, hFOW, hBssU, hRn, hRne, hShmL, hPS, hTS⟩
          refine ⟨{
            L := L, fullDesc := fullDesc, fullDesc_eq := hDesc
            inputs_size := hInSzEq, staticInputs_empty := hStatEmpEq
            outputs_nonempty := hOutNePos, fullIn_dims := hFIn.symm
            fullIn_pos := hFIn ▸ hInPos
            fullOut_h := hFOH, fullOut_w := hFOW, fullOut_c := hTOutC ▸ hOutCEq.2
            fullOut_pos := ⟨hTOutC ▸ hOutCEq.1, hFOH ▸ hOutHWPos.1, hFOW ▸ hOutHWPos.2⟩
            outputs_c_sum := hTOutC ▸ hOutSum
            outputs_dims := fun o ho => by
              rcases hOutDimsAll o ho with ⟨hc, hh, hw⟩
              exact ⟨hc, hh.trans hFOH.symm, hw.trans hFOW.symm⟩
            totalInputBytes_eq := by rw [hTotIn, hFIn]
            totalOutputBytes_eq := by rw [hTotOut, hTOutC, hFOH, hFOW]
            programs_size := hProgSzEq.trans L.numSlots_eq.symm
            h16_single_prog := fun ht => L.numSlots_eq.trans (hH16S ht)
            tiles_size := by rw [hTS, hTileStepLen]
            slotFdsBssOff_eq := hSf
            loadArgsBssOff_eq := by rw [hLa, L.numSlots_eq]
            reqBufBssOff_eq := by rw [hRb, hLa]
            inBaseBssOff_eq := by rw [hInB, hRb]; rfl
            outBaseBssOff_eq := by rw [hOutB, hInB, hTotIn]; rfl
            tileInBufBssOff_eq := by rw [hTiB, hOutB, hTotOut]; rfl
            tileOutBufBssOff_eq := by rw [hToB, hTiB, hMTi]; rfl
            totalBssUsed_eq := by rw [hBssU, hToB, hMTo]
            maxTileIn_pos := hMTi ▸ hMaxOk.1
            maxTileOut_pos := hMTo ▸ hMaxOk.2
            reqNonNaN_eq := hRn, reqNeNorm_eq := hRne
            shmLayout_mk := by rw [hShmL, hTotIn, hTotOut]
            prog_valid := fun i hi => by
              have hP := hProgSpecAll i (L.numSlots_eq ▸ hi)
              simpa only [hPS, hFIn, hTOutC, hMTi, hMTo] using hP
            tile_valid := fun i hi => by
              have hT := hTileStepAll i hi
              simpa only [hTS, hFIn, hTOutC, hFOH, hFOW, hInB, hOutB, hToB] using hT
          }⟩

-- ============================================================================
-- 2. ELF64 Parse & Apple Silicon 16 KiB Page Safety (`Elf16KPageSafe`)
-- ============================================================================

def spSeg0Region {chain buf srv} (L : SpatialServerLayout chain buf srv) : Snapshot.Region :=
  let pageEnd := pageAlignUp (SEG0_VADDR + L.seg0Len)
  let regionSize := pageEnd - SEG0_VADDR
  let padLen := regionSize - L.seg0Len
  { start := BitVec.ofNat 64 SEG0_VADDR
    perm := Perm.rx
    bytes := if padLen == 0 then srv.elfBytes else srv.elfBytes ++ List.replicate padLen 0#8
    nonAnonLen := regionSize }

def spSeg1Region {chain buf srv} (L : SpatialServerLayout chain buf srv) : Snapshot.Region :=
  { start := BitVec.ofNat 64 L.seg1Vaddr
    perm := Perm.rw
    bytes := List.replicate L.seg1MemSz 0#8
    nonAnonLen := 0 }

def spElfImage {chain buf srv} (L : SpatialServerLayout chain buf srv) : ElfImage :=
  { entry := BitVec.ofNat 64 ENTRY_VADDR
    phdrVaddr := BitVec.ofNat 64 (SEG0_VADDR + 64)
    phent := 56
    phnum := 2
    segments := [spSeg0Region L, spSeg1Region L]
    brkStart := BitVec.ofNat 64 (L.seg1Vaddr + L.seg1MemSz)
    symbols := [] }

theorem spSeg0Region_length {chain buf srv} (L : SpatialServerLayout chain buf srv) :
    (spSeg0Region L).bytes.length = pageAlignUp (SEG0_VADDR + L.seg0Len) - SEG0_VADDR := by
  dsimp only [spSeg0Region]
  have hlen : srv.elfBytes.length = L.seg0Len := by rw [L.elfBytes_eq, baBytes_length, L.buf_size]
  have hge : SEG0_VADDR + L.seg0Len ≤ pageAlignUp (SEG0_VADDR + L.seg0Len) := by
    unfold pageAlignUp Obj.pageSize; omega
  split
  · next h0 => simp only [beq_iff_eq] at h0; omega
  · simp [hlen]; omega

theorem spSeg0Region_bytes_at {chain buf srv} (L : SpatialServerLayout chain buf srv)
    {off : Nat} {sub : List (BitVec 8)} (h : BytesAt srv.elfBytes off sub) :
    BytesAt (spSeg0Region L).bytes off sub := by
  dsimp only [spSeg0Region]; split
  · exact h
  · exact h.append_left

theorem spElfImage_wellFormed {chain buf srv} (L : SpatialServerLayout chain buf srv) :
    (spElfImage L).WellFormed = true := by
  have hSeg0EndLe : pageAlignUp (SEG0_VADDR + L.seg0Len) ≤ L.seg1Vaddr := by
    rw [L.seg1Vaddr_eq]; exact alignUp_pageAlignUp_le _
  have hSeg0LenGe : CFG_OFFSET + 24 * 8 ≤ L.seg0Len := L.seg0Len_ge_hdr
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
  have hR0Len := spSeg0Region_length L
  have hSeg1VaddrGe : SEG0_VADDR + L.seg0Len ≤ L.seg1Vaddr := by rw [L.seg1Vaddr_eq]; exact alignUp_ge _ _
  have hSeg0Vaddr : SEG0_VADDR = 0x400000 := rfl
  have hEntryVaddr : ENTRY_VADDR = 0x400100 := rfl
  have hCfgOff : CFG_OFFSET = 0x800 := rfl
  unfold ElfImage.WellFormed ElfImage.WellFormedFor spElfImage
    regionsDisjointAndAlignedFor regionAlignedValidFor entryInExecRegionFor
  simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, List.any_cons, List.all_cons,
    List.all_nil, Bool.and_true, hR0Len, spSeg1Region, Perm.rx, Perm.rw,
    BitVec.toNat_ofNat, arm64ElfCfg, Obj.pageSize, List.length_replicate,
    show (spSeg0Region L).start = BitVec.ofNat 64 SEG0_VADDR from rfl,
    show (spSeg0Region L).perm = Perm.rx from rfl]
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

private theorem listRead_phdr_align_sp {ph : List (BitVec 8)} {flags pOff pVa pFsz pMsz : Nat}
    (h : BytesAt ph 0 (phdrBytes flags pOff pVa pFsz pMsz)) :
    listReadU64LE ph 48 = PAGE_ALIGN := by
  have h48 : BytesAt (phdrBytes flags pOff pVa pFsz pMsz) 48 (u64BytesLE PAGE_ALIGN) := by
    unfold phdrBytes; simp only [List.append_assoc]
    have := BytesAt.self_right
      (u32NatBytesLE 1 ++ u32NatBytesLE flags ++ u64BytesLE pOff ++ u64BytesLE pVa ++
        u64BytesLE pVa ++ u64BytesLE pFsz ++ u64BytesLE pMsz) (u64BytesLE PAGE_ALIGN)
    simpa [u32NatBytesLE, u64BytesLE, List.append_assoc] using this
  exact listReadU64LE_of_BytesAt (by decide) (by simpa using h.trans h48)

/-- Universal ELF64 parsing theorem for every spatially-tiled server ELF. -/
theorem spElfImage_parse {chain buf srv} (L : SpatialServerLayout chain buf srv) :
    Arm64.Process.ElfImage.parse srv.elfBytes = .ok (spElfImage L) := by
  have hFileSz : srv.elfBytes.length = L.seg0Len := by rw [L.elfBytes_eq, baBytes_length, L.buf_size]
  have hSeg0Ge : CFG_OFFSET + 24 * 8 ≤ L.seg0Len := L.seg0Len_ge_hdr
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
      .ok ([spSeg0Region L], BitVec.ofNat 64 (SEG0_VADDR + 64), pageAlignUp (SEG0_VADDR + L.seg0Len)) := by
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
      show ¬(L.seg0Len > L.seg0Len) by omega, show ¬(SEG0_VADDR < Obj.pageSize) by decide,
      show (SEG0_VADDR % Obj.pageSize != 0 % Obj.pageSize) = false by decide,
      show (5 &&& 4 != 0) = true by decide, show (5 &&& 2 != 0) = false by decide,
      show (5 &&& 1 != 0) = true by decide, show (0#64 != 0#64) = false by decide,
      Nat.sub_self, Nat.sub_zero, Nat.zero_add, List.drop_zero,
      beq_self_eq_true, Bool.and_true, Bool.and_false, Bool.false_and, Bool.or_true, Bool.or_false,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_true, decide_false,
      pure, Except.pure, insertRegionSorted, Nat.zero_max]
    rfl
  have hParsePh1 : parseProgramHeaderFor arm64ElfCfg srv.elfBytes L.seg0Len ((srv.elfBytes.drop 64).drop 56)
      64 112 [spSeg0Region L] (BitVec.ofNat 64 (SEG0_VADDR + 64)) (pageAlignUp (SEG0_VADDR + L.seg0Len)) =
      .ok ([spSeg0Region L, spSeg1Region L], BitVec.ofNat 64 (SEG0_VADDR + 64), L.seg1Vaddr + L.seg1MemSz) := by
    unfold parseProgramHeaderFor; rw [List.drop_drop]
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
    have hIns : insertRegionSorted (spSeg1Region L) [spSeg0Region L] =
        [spSeg0Region L, spSeg1Region L] := by
      unfold insertRegionSorted
      have hnotle : ¬ ((spSeg1Region L).start.toNat ≤ (spSeg0Region L).start.toNat) := by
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
    change Except.ok (insertRegionSorted (spSeg1Region L) [spSeg0Region L],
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
  have hwf : (spElfImage L).WellFormedFor arm64ElfCfg = true := spElfImage_wellFormed L
  change (if !(spElfImage L).WellFormedFor arm64ElfCfg then _ else Except.ok (spElfImage L)) = _
  rw [hwf]; simp

/-- Universal Apple Silicon 16 KiB page-safety check for every spatially-tiled server ELF. -/
theorem spElf_check16KPageSafe {chain buf srv} (L : SpatialServerLayout chain buf srv) :
    checkElf16KPageSafe srv.elfBytes = true := by
  have hFileSz : srv.elfBytes.length = L.seg0Len := by rw [L.elfBytes_eq, baBytes_length, L.buf_size]
  have hSeg0Ge : CFG_OFFSET + 24 * 8 ≤ L.seg0Len := L.seg0Len_ge_hdr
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
  have hPh0Al : listReadU64LE (srv.elfBytes.drop 64) 48 = PAGE_ALIGN := listRead_phdr_align_sp hPh0Bytes
  have hPh1 := listRead_phdr_fields hPh1Bytes (by decide) (by decide) (by omega) (by decide) (by omega)
  have hPh1Al : listReadU64LE ((srv.elfBytes.drop 64).drop 56) 48 = PAGE_ALIGN := listRead_phdr_align_sp hPh1Bytes
  have hSeg1Mod16K : L.seg1Vaddr % ANE_PAGE_SIZE_16K = 0 := by
    rw [L.seg1Vaddr_eq]
    have h64 := alignUp_mod (SEG0_VADDR + L.seg0Len) PAGE_ALIGN (by decide)
    have hPA : PAGE_ALIGN = 65536 := rfl; have h16 : ANE_PAGE_SIZE_16K = 16384 := rfl
    rw [hPA] at h64 ⊢; rw [h16]; omega
  have hSeg1Start : (L.seg1Vaddr / ANE_PAGE_SIZE_16K) * ANE_PAGE_SIZE_16K = L.seg1Vaddr := by
    rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hSeg1Mod16K)]
  have hSeg0EndLe1 : alignUp16K (SEG0_VADDR + L.seg0Len) ≤ L.seg1Vaddr := by
    rw [L.seg1Vaddr_eq]
    have hge := alignUp_ge (SEG0_VADDR + L.seg0Len) PAGE_ALIGN
    have hmod := alignUp_mod (SEG0_VADDR + L.seg0Len) PAGE_ALIGN (by decide)
    have hPA : PAGE_ALIGN = 65536 := rfl; rw [hPA] at hge hmod ⊢
    unfold alignUp16K ANE_PAGE_SIZE_16K; omega
  have hSeg0EndGt : SEG0_VADDR < alignUp16K (SEG0_VADDR + L.seg0Len) := by
    unfold alignUp16K ANE_PAGE_SIZE_16K; have : CFG_OFFSET = 0x800 := rfl; omega
  have hSeg1EndGt : L.seg1Vaddr < alignUp16K (L.seg1Vaddr + L.seg1MemSz) := by
    unfold alignUp16K ANE_PAGE_SIZE_16K; omega
  have hSeg1GeMin : MMAP_MIN_ADDR_16K ≤ L.seg1Vaddr := by
    have : MMAP_MIN_ADDR_16K = 65536 := rfl; have : SEG0_VADDR = 0x400000 := rfl; omega
  have hNotShort : ¬ (L.seg0Len < 64) := by unfold CFG_OFFSET at hSeg0Ge; omega
  have hPhFits : ¬ (64 + 2 * 56 > L.seg0Len) := by unfold CFG_OFFSET at hSeg0Ge; omega
  have hSeg0Pos : 0 < L.seg0Len := by unfold CFG_OFFSET at hSeg0Ge; omega
  unfold checkElf16KPageSafe
  rw [hFileSz, hEPhoff, hEPhent, hEPhnum]
  simp only [hNotShort, hPhFits, show (56 != 56) = false from rfl, show (2 == 0) = false from rfl,
    show (64 == 0) = false from rfl, Bool.or_false, ↓reduceIte]
  unfold collectPtLoad16KSpans
  rw [hPh0.1, hPh0.2.2.1, hPh0.2.2.2.1, hPh0.2.2.2.2.2, hPh0Al]; dsimp only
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
  rw [hPh1.1, hPh1.2.2.1, hPh1.2.2.2.1, hPh1.2.2.2.2.2, hPh1Al]; dsimp only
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

theorem compileSpatialTiledToServerElfRaw_elf16KPageSafe {chain vt buf srv}
    (h : compileSpatialTiledToServerElfRaw chain vt = .ok (buf, srv)) :
    Elf16KPageSafe srv.elfBytes := by
  rcases compileSpatialTiledToServerElfRaw_plan h with ⟨P⟩
  exact ⟨⟨spElfImage P.L, spElfImage_parse P.L⟩, spElf_check16KPageSafe P.L⟩

end Vane.Proofs.Elf.SpatialServerLayout
