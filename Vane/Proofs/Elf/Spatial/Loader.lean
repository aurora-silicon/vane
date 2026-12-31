module

public import Vane.Proofs.Elf.Spatial.Layout
import all Vane.Proofs.Elf.Spatial.Layout
import all Vane.Proofs.Elf.Spatial.Decode
import Vane.Proofs.Elf.Core.MemOk

public section

/-!
# Spatially Tiled `VaneServer` Initial Loader, `mmap` Witness & Memory Readouts (`Vane.Proofs.Elf.SpatialServerLoader`)

Delegates the shared 2-`PT_LOAD` loader, `mmap`, and memory-frame infrastructure to
`Vane.Proofs.Elf.Core.MemOk` and specializes it to `SpatialServerPlan`:
1. `SpatialLoadedCtx` and `initVaneServerState_spatial_valid`.
2. `spLoaded_unmapped_mid` and `exists_validMmapAddr16K_spatial`.
3. `SpatialMemOk` (yielding `SpCodeLoaded`), `SpatialShmMappedOk`, and `spatialMem_after_mmap_shm`.
4. `.rodata` readouts (`spRodata_read64`, `spCfg_read64_at`, `spRodata_readCString_devPath`,
   `spProgBufTable_read`, `spTileTable_read64`) and `.bss` region bounds (`spBss_bounds`).
-/

namespace Vane.Proofs.Elf.SpatialServerLoader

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
open Vane.Proofs.Elf.Core.LeafMem
open Vane.Proofs.Elf.Core.MemOk
open Vane.Proofs.Elf.SpatialServerPlan
open Vane.Proofs.Elf.SpatialServerLayout

-- ============================================================================
-- 1. `SpatialLoadedCtx`, `initVaneServerState`, & `ValidMmapAddr16K` Witness
-- ============================================================================

/-- Loaded initial CPU & stack context for a `SpatialServerPlan`. -/
structure SpatialLoadedCtx {chain vt buf srv} (P : SpatialServerPlan chain vt buf srv) where
  s0 : Arm64.State
  stackRegion : Snapshot.Region
  stackBase : BitVec 64
  stackSize : Nat
  stackTop : Nat
  hStackBaseVal : stackBase = BitVec.ofNat 64 (stackTop - stackSize)
  hStackSizeLe : stackSize ≤ stackTop
  hStackTopLt : stackTop ≤ USER_VA_LIMIT
  hStackBaseFloor : STACK_BASE_MIN ≤ stackTop - stackSize
  hStackRegStart : stackTop - stackSize ≤ stackRegion.start.toNat
  hStackRegEnd : stackRegion.start.toNat + stackRegion.bytes.length = stackTop
  hmem : s0.mem = (⟨Snapshot.loadCellAt [spSeg0Region P.L, spSeg1Region P.L, stackRegion]⟩ : Arm64.Memory).mapZero stackBase stackSize

private def SpatialLoadedCtx.toCore {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    (c : SpatialLoadedCtx P) : TwoSegLoadedCtx srv.elfBytes P.L.seg0Len P.L.seg1Vaddr P.L.seg1MemSz :=
  ⟨c.s0, c.stackRegion, c.stackBase, c.stackSize, c.stackTop, c.hStackBaseVal, c.hStackSizeLe,
    c.hStackTopLt, c.hStackBaseFloor, c.hStackRegStart, c.hStackRegEnd, c.hmem⟩

private def SpatialLoadedCtx.ofCore {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    (c : TwoSegLoadedCtx srv.elfBytes P.L.seg0Len P.L.seg1Vaddr P.L.seg1MemSz) : SpatialLoadedCtx P :=
  ⟨c.s0, c.stackRegion, c.stackBase, c.stackSize, c.stackTop, c.hStackBaseVal, c.hStackSizeLe,
    c.hStackTopLt, c.hStackBaseFloor, c.hStackRegStart, c.hStackRegEnd, c.hmem⟩

/-- Universal `initVaneServerState` success theorem for any parsed spatially-tiled server ELF. -/
theorem initVaneServerState_spatial_valid {chain vt buf srv} (P : SpatialServerPlan chain vt buf srv)
    {img : ElfImage} {inputs : ProcessInputs} {srvInit : VaneServerInit} {shm : ShmSlotState}
    (hParse : Arm64.Process.ElfImage.parse srv.elfBytes = .ok img)
    (hVal : ProcessInputs.Valid inputs)
    (hWt : srvInit.weights = none)
    (hShm : srvInit.shm = some shm)
    (hShmMatch : shmSlotMatchesLayout shm srv.shmSlotLayout) :
    ∃ (s0 : VaneState) (ctx : SpatialLoadedCtx P),
      initVaneServerState img inputs srvInit = .ok s0 ∧
      s0.cpu.pc = BitVec.ofNat 64 ENTRY_VADDR ∧
      s0.cpu.status = .Running ∧
      s0.cpu.mem = ctx.s0.mem ∧
      s0.cpu.os.trace = [] ∧
      s0.cpu.os.stdoutBytes = [] ∧
      s0.cpu.os.stderrBytes = [] ∧
      s0.cpu.os.fs.stdinPos = 0 ∧
      s0.cpu.os.fs.stdioClosed = 0#3 ∧
      s0.cpu.os.fs.stdinQueue = [] ∧
      s0.cpu.os.fs.stdin = inputs.stdin ∧
      (∃ d0, s0.cpu.os.fs.fds 0#64 = some d0 ∧ d0.kind = .stdio ∧ d0.accMode.canRead = true) ∧
      (∃ d1, s0.cpu.os.fs.fds 1#64 = some d1 ∧ d1.kind = .stdio ∧ d1.accMode.canWrite = true) ∧
      (∃ d3, s0.cpu.os.fs.fds 3#64 = some d3 ∧ d3.kind = .custom SHM_SLOT_TAG) ∧
      (∀ n, 4 ≤ n → n < AsmCore.FsState.maxOpenFds → s0.cpu.os.fs.fds (BitVec.ofNat 64 n) = none) ∧
      s0.dev.ane.slots = (fun _ => none) ∧
      s0.dev.ane.dmabufs = (fun _ => none) ∧
      s0.dev.ane.fences = (fun _ => none) ∧
      s0.dev.ane.shm = some shm ∧
      s0.dev.ane.weights = none ∧
      s0.dev.ane.deviceFault = srvInit.deviceFault ∧
      s0.dev.ane.loadsTotal = 0 ∧
      s0.dev.eintrBudget = srvInit.eintrBudget := by
  rcases initVaneServerState_twoSeg_shm_valid P.L.toTwoSeg hParse hVal hWt hShm hShmMatch.1 with
    ⟨s0, ctx, h⟩
  exact ⟨s0, SpatialLoadedCtx.ofCore ctx, h⟩

theorem spLoaded_unmapped_mid {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    (ctx : SpatialLoadedCtx P) {a : BitVec 64}
    (hLo : MAX_USER_END ≤ a.toNat) (hHi : a.toNat < STACK_BASE_MIN) :
    ctx.s0.mem.perm a = none :=
  twoSegLoaded_unmapped_mid P.L.toTwoSeg ctx.toCore hLo hHi

theorem exists_validMmapAddr16K_spatial {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    (ctx : SpatialLoadedCtx P) {m : Arm64.Memory} (hperm : ∀ a, m.perm a = ctx.s0.mem.perm a)
    {size : Nat} (hPos : 0 < size) (hLe : size ≤ SPATIAL_MAX_SHM_BYTES) (hMod : size % ANE_PAGE_SIZE_16K = 0) :
    ValidMmapAddr16K m (BitVec.ofNat 64 MAX_USER_END) size :=
  exists_validMmapAddr16K_twoSeg_at_maxUserEnd P.L.toTwoSeg ctx.toCore hperm hPos
    (Nat.le_trans hLe (by decide)) hMod

-- ============================================================================
-- 2. `SpatialMemOk`, `SpatialShmMappedOk`, & Memory Readouts
-- ============================================================================

/-- Memory invariant for spatially-tiled `VaneServer`: Segment 0 RX frozen cells preserved and
    all `.bss` bytes RW and meta-readable. -/
structure SpatialMemOk {chain vt buf srv} (P : SpatialServerPlan chain vt buf srv)
    (ctx : SpatialLoadedCtx P) (m : Arm64.Memory) : Prop where
  keepsFrozen : ctx.s0.mem.KeepsFrozen m
  bssPerm : ∀ off < P.L.seg1MemSz, m.perm (spBssAddr P.L off) = some Perm.rw
  bssMeta : ∀ off < P.L.seg1MemSz, m.metaReadable (spBssAddr P.L off) = true

/-- Live `SHM_SLOT` mapping invariant once `mmap` has succeeded at `shmBase` with `shmSize`. -/
structure SpatialShmMappedOk {chain vt buf srv} (P : SpatialServerPlan chain vt buf srv)
    (m : Arm64.Memory) (shmBase : BitVec 64) (shmSize : Nat) : Prop where
  minAddr : MMAP_MIN_ADDR_16K ≤ shmBase.toNat
  aligned16K : shmBase.toNat % ANE_PAGE_SIZE_16K = 0
  vaLimit : shmBase.toNat + shmSize ≤ USER_VA_LIMIT
  shmPerm : ∀ off < shmSize, m.perm (shmBase + BitVec.ofNat 64 off) = some Perm.rw
  shmMeta : ∀ off < shmSize, m.metaReadable (shmBase + BitVec.ofNat 64 off) = true
  disjBss : shmBase.toNat + shmSize ≤ P.L.seg1Vaddr ∨ P.L.seg1Vaddr + P.L.seg1MemSz ≤ shmBase.toNat
  disjSeg0 : shmBase.toNat + shmSize ≤ SEG0_VADDR ∨ pageAlignUp (SEG0_VADDR + P.L.seg0Len) ≤ shmBase.toNat

private theorem SpatialMemOk.toCore {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {m : Arm64.Memory} (h : SpatialMemOk P ctx m) :
    TwoSegMemOk (spBssAddr P.L) P.L.seg1MemSz ctx.s0.mem m :=
  ⟨h.keepsFrozen, h.bssPerm, h.bssMeta⟩

private theorem SpatialMemOk.ofCore {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {m : Arm64.Memory}
    (h : TwoSegMemOk (spBssAddr P.L) P.L.seg1MemSz ctx.s0.mem m) : SpatialMemOk P ctx m :=
  ⟨h.keepsFrozen, h.bssPerm, h.bssMeta⟩

private theorem SpatialShmMappedOk.toCore {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {m : Arm64.Memory} {base : BitVec 64} {size : Nat} (h : SpatialShmMappedOk P m base size) :
    TwoSegShmMappedOk P.L.seg0Len P.L.seg1Vaddr P.L.seg1MemSz m base size :=
  ⟨h.minAddr, h.aligned16K, h.vaLimit, h.shmPerm, h.shmMeta, h.disjBss, h.disjSeg0⟩

private theorem SpatialShmMappedOk.ofCore {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {m : Arm64.Memory} {base : BitVec 64} {size : Nat}
    (h : TwoSegShmMappedOk P.L.seg0Len P.L.seg1Vaddr P.L.seg1MemSz m base size) :
    SpatialShmMappedOk P m base size :=
  ⟨h.minAddr, h.aligned16K, h.vaLimit, h.shmPerm, h.shmMeta, h.disjBss, h.disjSeg0⟩

theorem spatialMemOk_init {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    (ctx : SpatialLoadedCtx P) : SpatialMemOk P ctx ctx.s0.mem :=
  SpatialMemOk.ofCore (twoSegMemOk_init P.L.toTwoSeg ctx.toCore (fun _ => rfl))

theorem SpatialMemOk.canRead_bss {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {m : Arm64.Memory} (hmem : SpatialMemOk P ctx m)
    {off len : Nat} (hfit : off + len ≤ P.L.seg1MemSz) :
    m.canRead (spBssAddr P.L off) len = true :=
  hmem.toCore.canRead_bss (fun o => spBssAddr_add P.L o 1) hfit

theorem SpatialMemOk.canWrite_bss {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {m : Arm64.Memory} (hmem : SpatialMemOk P ctx m)
    {off len : Nat} (hfit : off + len ≤ P.L.seg1MemSz) :
    m.canWrite (spBssAddr P.L off) len = true :=
  hmem.toCore.canWrite_bss (fun o => spBssAddr_add P.L o 1) hfit

theorem SpatialMemOk.write8 {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {m : Arm64.Memory} (hmem : SpatialMemOk P ctx m)
    {addr : BitVec 64} (b : BitVec 8) (hw : m.canWrite addr 1 = true) :
    SpatialMemOk P ctx (m.write8 addr b) :=
  SpatialMemOk.ofCore (hmem.toCore.of_frame (memFramePreserved_write8 b hw))

theorem SpatialMemOk.write16 {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {m : Arm64.Memory} (hmem : SpatialMemOk P ctx m)
    {addr : BitVec 64} (v : BitVec 16) (hw : m.canWrite addr 2 = true) :
    SpatialMemOk P ctx (m.write16 addr v) :=
  SpatialMemOk.ofCore (hmem.toCore.of_frame (memFramePreserved_write16 v hw))

theorem SpatialMemOk.write32 {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {m : Arm64.Memory} (hmem : SpatialMemOk P ctx m)
    {addr : BitVec 64} (v : BitVec 32) (hw : m.canWrite addr 4 = true) :
    SpatialMemOk P ctx (m.write32 addr v) :=
  SpatialMemOk.ofCore (hmem.toCore.of_frame (memFramePreserved_write32 v hw))

theorem SpatialMemOk.write64 {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {m : Arm64.Memory} (hmem : SpatialMemOk P ctx m)
    {addr : BitVec 64} (v : BitVec 64) (hw : m.canWrite addr 8 = true) :
    SpatialMemOk P ctx (m.write64 addr v) :=
  SpatialMemOk.ofCore (hmem.toCore.of_frame (memFramePreserved_write64 v hw))

theorem SpatialMemOk.writeBytes {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {m : Arm64.Memory} (hmem : SpatialMemOk P ctx m)
    {addr : BitVec 64} (bs : List (BitVec 8)) (hw : m.canWrite addr bs.length = true) :
    SpatialMemOk P ctx (m.writeBytes addr bs) :=
  SpatialMemOk.ofCore (hmem.toCore.of_frame (memFramePreserved_writeBytes bs hw))

theorem SpatialShmMappedOk.canRead_shm {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {m : Arm64.Memory} {base : BitVec 64} {size : Nat} (hs : SpatialShmMappedOk P m base size)
    {off len : Nat} (hfit : off + len ≤ size) :
    m.canRead (base + BitVec.ofNat 64 off) len = true :=
  hs.toCore.canRead_shm hfit

theorem SpatialShmMappedOk.canWrite_shm {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {m : Arm64.Memory} {base : BitVec 64} {size : Nat} (hs : SpatialShmMappedOk P m base size)
    {off len : Nat} (hfit : off + len ≤ size) :
    m.canWrite (base + BitVec.ofNat 64 off) len = true :=
  hs.toCore.canWrite_shm hfit

theorem SpatialShmMappedOk.write8 {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {m : Arm64.Memory} {base : BitVec 64} {size : Nat} (hs : SpatialShmMappedOk P m base size)
    {addr : BitVec 64} (b : BitVec 8) :
    SpatialShmMappedOk P (m.write8 addr b) base size :=
  SpatialShmMappedOk.ofCore (hs.toCore.of_perm_meta (permMetaPreserved_write8 m addr b))

theorem SpatialShmMappedOk.write16 {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {m : Arm64.Memory} {base : BitVec 64} {size : Nat} (hs : SpatialShmMappedOk P m base size)
    {addr : BitVec 64} (v : BitVec 16) :
    SpatialShmMappedOk P (m.write16 addr v) base size :=
  SpatialShmMappedOk.ofCore (hs.toCore.of_perm_meta (permMetaPreserved_write16 m addr v))

theorem SpatialShmMappedOk.write32 {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {m : Arm64.Memory} {base : BitVec 64} {size : Nat} (hs : SpatialShmMappedOk P m base size)
    {addr : BitVec 64} (v : BitVec 32) :
    SpatialShmMappedOk P (m.write32 addr v) base size :=
  SpatialShmMappedOk.ofCore (hs.toCore.of_perm_meta (permMetaPreserved_write32 m addr v))

theorem SpatialShmMappedOk.write64 {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {m : Arm64.Memory} {base : BitVec 64} {size : Nat} (hs : SpatialShmMappedOk P m base size)
    {addr : BitVec 64} (v : BitVec 64) :
    SpatialShmMappedOk P (m.write64 addr v) base size :=
  SpatialShmMappedOk.ofCore (hs.toCore.of_perm_meta (permMetaPreserved_write64 m addr v))

theorem SpatialShmMappedOk.writeBytes {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {m : Arm64.Memory} {base : BitVec 64} {size : Nat} (hs : SpatialShmMappedOk P m base size)
    {addr : BitVec 64} (bs : List (BitVec 8)) :
    SpatialShmMappedOk P (m.writeBytes addr bs) base size :=
  SpatialShmMappedOk.ofCore (hs.toCore.of_perm_meta (permMetaPreserved_writeBytes m addr bs))

theorem SpatialMemOk.of_perm_meta_frozen {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {m m' : Arm64.Memory} (hmem : SpatialMemOk P ctx m)
    (hk : m.KeepsFrozen m') (hp : ∀ a, m'.perm a = m.perm a)
    (hm : ∀ a, m.metaReadable a = true → m'.metaReadable a = true) :
    SpatialMemOk P ctx m' :=
  SpatialMemOk.ofCore (hmem.toCore.of_frame ⟨hk, hp, hm⟩)

theorem SpatialShmMappedOk.of_perm_meta {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {m m' : Arm64.Memory} {base : BitVec 64} {size : Nat} (hs : SpatialShmMappedOk P m base size)
    (hp : ∀ a, m'.perm a = m.perm a)
    (hm : ∀ a, m.metaReadable a = true → m'.metaReadable a = true) :
    SpatialShmMappedOk P m' base size :=
  SpatialShmMappedOk.ofCore (hs.toCore.of_perm_meta ⟨hp, hm⟩)

theorem sp_seg0_bytesAt_mem {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {m : Arm64.Memory} (hmem : SpatialMemOk P ctx m)
    {off : Nat} {sub : List (BitVec 8)} (h : BytesAt srv.elfBytes off sub) :
    let addr := BitVec.ofNat 64 (SEG0_VADDR + off)
    m.readBytes addr sub.length = sub ∧ m.canRead addr sub.length = true ∧ m.canExec addr sub.length = true :=
  twoSeg_seg0_bytesAt_mem P.L.toTwoSeg (ctx := ctx.toCore) hmem.toCore h

/-- Every `SpatialMemOk` memory satisfies `SpCodeLoaded m` (for all 295 instructions). -/
theorem SpatialMemOk.codeLoaded {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {m : Arm64.Memory} (hmem : SpatialMemOk P ctx m) :
    SpCodeLoaded m where
  fetch idx hidx := by
    have hidx' : idx < spatialServerStartInstrs.length := spatialServerStartInstrs_length ▸ hidx
    have h := twoSeg_fetch_encoded_instr_eq P.L.toTwoSeg (ctx := ctx.toCore) hmem.toCore spatialServerStartInstrs P.L.text_at hidx'
    rwa [spatialServerStartInstrs_getElem_eq_at idx hidx'] at h
  frozen off hoff := by
    have hSeg0Ge := P.L.seg0Len_ge_hdr
    refine twoSeg_seg0_frozen_entry P.L.toTwoSeg (ctx := ctx.toCore) hmem.toCore ?_
    change ENTRY_OFFSET + off < P.L.seg0Len
    unfold ENTRY_OFFSET CFG_OFFSET SP_START_INSTR_COUNT at *; omega

/-- General Segment 0 64-bit LE readout under `SpatialMemOk`. -/
theorem spRodata_read64 {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {m : Arm64.Memory} (hmem : SpatialMemOk P ctx m)
    {off v : Nat} (h : BytesAt srv.elfBytes off (u64BytesLE v)) :
    m.read64 (rodataAddr off) = BitVec.ofNat 64 v ∧ m.canRead (rodataAddr off) 8 = true :=
  twoSegRodata_read64 P.L.toTwoSeg (ctx := ctx.toCore) hmem.toCore h

/-- Read any of the 24 `SpatialServerConfigHeader` 64-bit fields at `CFG_VADDR + 8 * k`. -/
theorem spCfg_read64_at {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {m : Arm64.Memory} (hmem : SpatialMemOk P ctx m) (k : Nat) (v : Nat)
    (hk : k < 24 := by decide)
    (hv : ([SEG0_VADDR + P.L.devPathOff, P.L.numSlots, SEG0_VADDR + P.L.slotTableOff, P.L.tileSteps.length,
            SEG0_VADDR + P.L.tileTableOff, P.L.seg1Vaddr + P.L.inBaseBssOff, P.L.totalInputBytes,
            P.L.seg1Vaddr + P.L.outBaseBssOff, P.L.totalOutputBytes, P.L.seg1Vaddr + P.L.tileInBufBssOff,
            P.L.fullInD.c, if P.L.reqNonNaN then 1 else 0,
            P.L.seg1Vaddr + P.L.slotFdsBssOff, P.L.seg1Vaddr + P.L.loadArgsBssOff,
            if P.L.reqNeNorm then 1 else 0, P.L.seg1Vaddr + P.L.reqBufBssOff,
            P.L.shmLayout.slotStride, P.L.shmLayout.outOffset, P.L.shmLayout.totalSize,
            surfPlane P.L.fullInD, surfRow P.L.fullInD,
            P.L.totalOutC, surfPlane { c := P.L.totalOutC, h := P.L.fullOutH, w := P.L.fullOutW },
            surfRow { c := P.L.totalOutC, h := P.L.fullOutH, w := P.L.fullOutW }][k]'(by simp [hk])) = v := by rfl) :
    m.read64 (BitVec.ofNat 64 (CFG_VADDR + 8 * k)) = BitVec.ofNat 64 v ∧
    m.canRead (BitVec.ofNat 64 (CFG_VADDR + 8 * k)) 8 = true := by
  have hkLen : k < P.L.cfg_fields.length := by rw [P.L.cfg_fields_eq]; simp [hk]
  have h := spRodata_read64 hmem (P.L.cfg_at k hkLen)
  rw [List.getElem_of_eq P.L.cfg_fields_eq, hv] at h
  simpa [rodataAddr, CFG_VADDR, Nat.add_assoc] using h

/-- Reading `"/dev/accel/accel0\0"` via `readCString` succeeds under `SpatialMemOk`. -/
theorem spRodata_readCString_devPath {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {m : Arm64.Memory} (hmem : SpatialMemOk P ctx m) :
    readCString m (rodataAddr P.L.devPathOff) = .ok ANE_DEV_PATH :=
  twoSegRodata_readCString_devPath P.L.toTwoSeg (ctx := ctx.toCore) hmem.toCore P.L.devPath_at

/-- `.bss` region bounds & pairwise disjointness for `SpatialServerPlan`. -/
theorem spBss_bounds {chain vt buf srv} (P : SpatialServerPlan chain vt buf srv) :
    P.L.slotFdsBssOff = 0 ∧
    P.L.slotFdsBssOff + 8 * P.L.numSlots ≤ P.L.loadArgsBssOff ∧
    P.L.loadArgsBssOff + 320 ≤ P.L.reqBufBssOff ∧
    P.L.reqBufBssOff + 64 ≤ P.L.inBaseBssOff ∧
    P.L.inBaseBssOff + P.L.totalInputBytes ≤ P.L.outBaseBssOff ∧
    P.L.outBaseBssOff + P.L.totalOutputBytes ≤ P.L.tileInBufBssOff ∧
    P.L.tileInBufBssOff + P.L.maxTileInBytes ≤ P.L.tileOutBufBssOff ∧
    P.L.tileOutBufBssOff + P.L.maxTileOutBytes ≤ P.L.totalBssUsed ∧
    P.L.totalBssUsed ≤ P.L.seg1MemSz := by
  have h1 := P.slotFdsBssOff_eq; have h2 := P.loadArgsBssOff_eq
  have h3 := P.reqBufBssOff_eq; have h4 := P.inBaseBssOff_eq
  have h5 := P.outBaseBssOff_eq; have h6 := P.tileInBufBssOff_eq
  have h7 := P.tileOutBufBssOff_eq; have h8 := P.totalBssUsed_eq
  have ha1 := alignUp_ge (P.L.numSlots * 8) 64
  have ha2 := alignUp_ge (P.L.loadArgsBssOff + 320) 64
  have ha3 := alignUp_ge (P.L.reqBufBssOff + 64) 64
  have ha4 := alignUp_ge (P.L.inBaseBssOff + P.L.totalInputBytes) 64
  have ha5 := alignUp_ge (P.L.outBaseBssOff + P.L.totalOutputBytes) 64
  have ha6 := alignUp_ge (P.L.tileInBufBssOff + P.L.maxTileInBytes) 64
  have hSeg : P.L.totalBssUsed ≤ P.L.seg1MemSz := by
    rw [P.L.seg1MemSz_eq]; exact Nat.le_trans (Nat.le_max_right 1 _) (alignUp_ge _ _)
  exact ⟨h1, by omega, by omega, by omega, by omega, by omega, by omega, by omega, hSeg⟩

/-- Read any of the 14 `u64` fields of `tileTable[i]` from `.rodata` under `SpatialMemOk`. -/
theorem spTileTable_read64 {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {m : Arm64.Memory} (hmem : SpatialMemOk P ctx m)
    {i : Nat} (hi : i < P.L.tileSteps.length) (k : Nat) (hk : k < 14) :
    let st := P.L.tileSteps[i]'hi
    let vals : List Nat :=
      [ st.programIdx, SEG0_VADDR + P.L.progBufTablesOff + 32 * st.programIdx,
        st.tileInBytes, P.L.seg1Vaddr + st.inSrcBssOff,
        st.validInH, st.validInRowBytes, st.tileInPlane, st.tileInRow,
        P.L.seg1Vaddr + st.outSrcBssOff, P.L.seg1Vaddr + st.outDstBssOff,
        st.outH, st.outRowBytes, st.tileOutPlane, st.tileOutRow ]
    m.read64 (rodataAddr (P.L.tileTableOff + 112 * i + 8 * k)) = BitVec.ofNat 64 (vals[k]'(by simp [vals]; omega)) ∧
    m.canRead (rodataAddr (P.L.tileTableOff + 112 * i + 8 * k)) 8 = true := by
  intro st vals
  have hEq : tileStepEntryBytes P.L.progBufTablesOff P.L.seg1Vaddr st = vals.flatMap u64BytesLE := by
    simp only [tileStepEntryBytes, vals, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  have hAt := P.L.tileTable_at i hi
  rw [hEq] at hAt
  have hField := hAt.trans (flatMap_fixed_BytesAt vals u64BytesLE 8 (fun _ _ => rfl) k (by simp [vals]; omega))
  exact spRodata_read64 hmem hField

/-- Read the 2-entry `H16Buffer[2]` array for program `pIdx` from `.rodata` under `SpatialMemOk`. -/
theorem spProgBufTable_read {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {m : Arm64.Memory} (hmem : SpatialMemOk P ctx m)
    {pIdx : Nat} (hp : pIdx < P.L.numSlots) :
    let sp := P.L.progSpecs[pIdx]'(P.L.progSpecs_len ▸ hp)
    let bIn : H16Buffer := { ptr := spBssAddr P.L P.L.tileInBufBssOff, size := BitVec.ofNat 64 sp.tileInBytes }
    let bOut : H16Buffer := { ptr := spBssAddr P.L P.L.tileOutBufBssOff, size := BitVec.ofNat 64 sp.tileOutBytes }
    let exp : List H16Buffer := if sp.inputFirst then [bIn, bOut] else [bOut, bIn]
    readH16Buffers m (rodataAddr (P.L.progBufTablesOff + 32 * pIdx)) 2 = exp ∧
    m.canRead (rodataAddr (P.L.progBufTablesOff + 32 * pIdx)) 32 = true := by
  intro sp bIn bOut exp
  have hAt := P.L.progBufTables_at pIdx (P.L.progSpecs_len ▸ hp)
  have hPair : ∀ (a0 s0 a1 s1 : Nat),
      BytesAt srv.elfBytes (P.L.progBufTablesOff + 32 * pIdx)
        (u64BytesLE a0 ++ u64BytesLE s0 ++ u64BytesLE a1 ++ u64BytesLE s1) →
      readH16Buffers m (rodataAddr (P.L.progBufTablesOff + 32 * pIdx)) 2 =
        [{ ptr := BitVec.ofNat 64 a0, size := BitVec.ofNat 64 s0 },
         { ptr := BitVec.ofNat 64 a1, size := BitVec.ofNat 64 s1 }] ∧
      m.canRead (rodataAddr (P.L.progBufTablesOff + 32 * pIdx)) 32 = true := by
    intro a0 s0 a1 s1 hB
    have hcr32 : m.canRead (rodataAddr (P.L.progBufTablesOff + 32 * pIdx)) 32 = true := by
      have h32 := sp_seg0_bytesAt_mem hmem hB
      simpa [rodataAddr, u64BytesLE] using h32.2.1
    have hvals : u64BytesLE a0 ++ u64BytesLE s0 ++ u64BytesLE a1 ++ u64BytesLE s1 =
        [a0, s0, a1, s1].flatMap u64BytesLE := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    rw [hvals] at hB
    have hr0 := (spRodata_read64 hmem (hB.trans (flatMap_fixed_BytesAt [a0, s0, a1, s1] u64BytesLE 8 (fun _ _ => rfl) 0 (by simp)))).1
    have hr1 := (spRodata_read64 hmem (hB.trans (flatMap_fixed_BytesAt [a0, s0, a1, s1] u64BytesLE 8 (fun _ _ => rfl) 1 (by simp)))).1
    have hr2 := (spRodata_read64 hmem (hB.trans (flatMap_fixed_BytesAt [a0, s0, a1, s1] u64BytesLE 8 (fun _ _ => rfl) 2 (by simp)))).1
    have hr3 := (spRodata_read64 hmem (hB.trans (flatMap_fixed_BytesAt [a0, s0, a1, s1] u64BytesLE 8 (fun _ _ => rfl) 3 (by simp)))).1
    simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at hr0
    simp only [Nat.mul_one, List.getElem_cons_succ, List.getElem_cons_zero] at hr1
    simp only [show 8 * 2 = 16 from rfl, List.getElem_cons_succ, List.getElem_cons_zero] at hr2
    simp only [show 8 * 3 = 24 from rfl, List.getElem_cons_succ, List.getElem_cons_zero] at hr3
    simp only [Nat.add_assoc] at hr1 hr2 hr3
    refine ⟨?_, hcr32⟩
    simp only [readH16Buffers, readH16Buffer, rodataAddr_add, Nat.add_assoc, show 16 + 8 = 24 from rfl,
      hr0, hr1, hr2, hr3]
  cases hif : sp.inputFirst
  · dsimp only [exp, bIn, bOut]; simp only [hif, Bool.false_eq_true, ↓reduceIte]
    have hAt' : BytesAt srv.elfBytes (P.L.progBufTablesOff + 32 * pIdx)
        (progBufTableEntryBytes P.L.seg1Vaddr P.L.tileInBufBssOff P.L.tileOutBufBssOff sp) := hAt
    unfold progBufTableEntryBytes at hAt'; simp only [hif, Bool.false_eq_true, ↓reduceIte] at hAt'
    exact hPair _ _ _ _ hAt'
  · dsimp only [exp, bIn, bOut]; simp only [hif, ↓reduceIte]
    have hAt' : BytesAt srv.elfBytes (P.L.progBufTablesOff + 32 * pIdx)
        (progBufTableEntryBytes P.L.seg1Vaddr P.L.tileInBufBssOff P.L.tileOutBufBssOff sp) := hAt
    unfold progBufTableEntryBytes at hAt'; simp only [hif, ↓reduceIte] at hAt'
    exact hPair _ _ _ _ hAt'

/-- `mapBytesWithPerm` into a `ValidMmapAddr16K` region preserves `SpatialMemOk` and establishes
    `SpatialShmMappedOk`, leaving `.bss` untouched and initializing `[base, base + size)` with `bs`. -/
theorem spatialMem_after_mmap_shm {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {m : Arm64.Memory} (hmem : SpatialMemOk P ctx m)
    {base : BitVec 64} {size : Nat} {bs : List (BitVec 8)}
    (hv : ValidMmapAddr16K m base size) (hbsLen : bs.length = size) :
    let m' := mapBytesWithPerm m base size Perm.rw bs
    SpatialMemOk P ctx m' ∧
    SpatialShmMappedOk P m' base size ∧
    (∀ a, m.Frozen a → m'.cells a = m.cells a) ∧
    (∀ off < P.L.seg1MemSz, m'.read8 (spBssAddr P.L off) = m.read8 (spBssAddr P.L off)) ∧
    m'.readBytes base size = bs := by
  rcases twoSegMem_after_mmap_shm P.L.toTwoSeg (ctx := ctx.toCore) (fun _ => rfl) hmem.toCore hv hbsLen with
    ⟨h1, h2, h3, h4, h5⟩
  exact ⟨SpatialMemOk.ofCore h1, SpatialShmMappedOk.ofCore h2, h3, h4, h5⟩

end Vane.Proofs.Elf.SpatialServerLoader
