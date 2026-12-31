module

public import Vane.Proofs.Elf.Server.Layout
public import Vane.Proofs.Elf.Core.Decode
import all Vane.Proofs.Elf.Server.Layout
import Vane.Proofs.Elf.Core.MemOk
import all Vane.VerifiedHwx
import all Vane.Verify

public section

/-!
# Persistent `VaneServer` Initial Loader, `mmap` Witness & Memory Readouts (`Vane.Proofs.Elf.ServerLoader`)

Delegates the shared 2-`PT_LOAD` loader, `mmap`, and memory-frame infrastructure to
`Vane.Proofs.Elf.Core.MemOk` and specializes it to `CompiledServerPlan`:
1. `ServerLoadedCtx` and `initVaneServerState_server_valid`.
2. `exists_validMmapAddr16K_of_perm_eq`, `validMmap_bounds`, `validMmap_perm_none`, and
   `validMmap_disjoint_of_mapped`.
3. `ServerMemOk`, `ShmMappedOk`, `serverMem_after_mmap_shm`, and Segment 0 / `.rodata` readouts
   (`fetch_serverStart_eq`, `srvCfg_read64_at`, `srvRodata_readCString_devPath`, `srvRodata_read64`).
4. `srvBss_bounds`, `srvStageBounds_mono`, `SrvPackedGapsZero`, and `sealHwxWithTarget_parts`.
-/

namespace Vane.Proofs.Elf.ServerLoader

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
open Vane.Proofs.Elf.Core.LeafMem
open Vane.Proofs.Elf.Core.MemOk
open Vane.Proofs.Elf.ServerLayout

-- ============================================================================
-- 1. `ServerLoadedCtx`, `initVaneServerState`, & `ValidMmapAddr16K` Witness
-- ============================================================================

/-- Loaded initial CPU & stack context for a `CompiledServerPlan`. -/
structure ServerLoadedCtx {chain buf srv} (P : CompiledServerPlan chain buf srv) where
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
  hmem : s0.mem = (⟨Snapshot.loadCellAt [serverSeg0Region P.L, serverSeg1Region P.L, stackRegion]⟩ : Arm64.Memory).mapZero stackBase stackSize

private def ServerLoadedCtx.toCore {chain buf srv} {P : CompiledServerPlan chain buf srv}
    (c : ServerLoadedCtx P) : TwoSegLoadedCtx srv.elfBytes P.L.seg0Len P.L.seg1Vaddr P.L.seg1MemSz :=
  ⟨c.s0, c.stackRegion, c.stackBase, c.stackSize, c.stackTop, c.hStackBaseVal, c.hStackSizeLe,
    c.hStackTopLt, c.hStackBaseFloor, c.hStackRegStart, c.hStackRegEnd, c.hmem⟩

private def ServerLoadedCtx.ofCore {chain buf srv} {P : CompiledServerPlan chain buf srv}
    (c : TwoSegLoadedCtx srv.elfBytes P.L.seg0Len P.L.seg1Vaddr P.L.seg1MemSz) : ServerLoadedCtx P :=
  ⟨c.s0, c.stackRegion, c.stackBase, c.stackSize, c.stackTop, c.hStackBaseVal, c.hStackSizeLe,
    c.hStackTopLt, c.hStackBaseFloor, c.hStackRegStart, c.hStackRegEnd, c.hmem⟩

/-- Universal `initVaneServerState` success theorem for any parsed server ELF, valid Linux inputs,
    `weights = none`, and matching `SHM_SLOT` on `fd 3`. -/
theorem initVaneServerState_server_valid {chain buf srv} (P : CompiledServerPlan chain buf srv)
    {img : ElfImage} {inputs : ProcessInputs} {srvInit : VaneServerInit} {shm : ShmSlotState}
    (hParse : Arm64.Process.ElfImage.parse srv.elfBytes = .ok img)
    (hVal : ProcessInputs.Valid inputs)
    (hWt : srvInit.weights = none)
    (hShm : srvInit.shm = some shm)
    (hShmMatch : shmSlotMatchesLayout shm srv.shmSlotLayout) :
    ∃ (s0 : VaneState) (ctx : ServerLoadedCtx P),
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
  exact ⟨s0, ServerLoadedCtx.ofCore ctx, h⟩

/-- Every address in `[MAX_USER_END, STACK_BASE_MIN)` (`[2^37, 2^38)`) is unmapped in `ctx.s0.mem`. -/
theorem serverLoaded_unmapped_mid {chain buf srv} {P : CompiledServerPlan chain buf srv}
    (ctx : ServerLoadedCtx P) {a : BitVec 64}
    (hLo : MAX_USER_END ≤ a.toNat) (hHi : a.toNat < STACK_BASE_MIN) :
    ctx.s0.mem.perm a = none :=
  twoSegLoaded_unmapped_mid P.L.toTwoSeg ctx.toCore hLo hHi

/-- Concrete `ValidMmapAddr16K` witness at `base = 2^37` (`MAX_USER_END`) eliminating OOM in `mmap`. -/
theorem exists_validMmapAddr16K_of_perm_eq {chain buf srv} {P : CompiledServerPlan chain buf srv}
    (ctx : ServerLoadedCtx P) {m : Arm64.Memory} (hperm : ∀ a, m.perm a = ctx.s0.mem.perm a)
    {size : Nat} (hPos : 0 < size) (hLe : size ≤ MAX_SHM_BYTES) (hMod : size % ANE_PAGE_SIZE_16K = 0) :
    ValidMmapAddr16K m (BitVec.ofNat 64 MAX_USER_END) size :=
  exists_validMmapAddr16K_twoSeg_at_maxUserEnd P.L.toTwoSeg ctx.toCore hperm hPos
    (Nat.le_trans hLe (by decide)) hMod

/-- Any `base` satisfying `ValidMmapAddr16K m base size` is strictly positive and `< 2^63` (non-negative signed). -/
theorem validMmap_bounds {m : Arm64.Memory} {base : BitVec 64} {size : Nat}
    (hv : ValidMmapAddr16K m base size) :
    0 < base.toNat ∧ base.toNat < 2 ^ 63 :=
  validMmap_bounds_core hv

/-- Any `base` satisfying `ValidMmapAddr16K m base size` has `m.perm (base + off) = none` for all `off < size`. -/
theorem validMmap_perm_none {m : Arm64.Memory} {base : BitVec 64} {size : Nat}
    (hv : ValidMmapAddr16K m base size) {off : Nat} (hoff : off < size) :
    m.perm (base + BitVec.ofNat 64 off) = none :=
  validMmap_perm_none_core hv hoff

/-- Any `[base, base + size)` satisfying `ValidMmapAddr16K` is disjoint from every mapped interval
    `[start, start + len)` (in particular Segment 0 and Segment 1 `.bss`). -/
theorem validMmap_disjoint_of_mapped {m : Arm64.Memory} {base : BitVec 64} {size start len : Nat}
    (hv : ValidMmapAddr16K m base size) (hlen : 0 < len) (hFit : start + len ≤ USER_VA_LIMIT)
    (hmapped : ∀ off < len, m.perm (BitVec.ofNat 64 (start + off)) ≠ none) :
    base.toNat + size ≤ start ∨ start + len ≤ base.toNat :=
  validMmap_disjoint_of_mapped_core hv hlen hFit hmapped

-- ============================================================================
-- 2. `ServerMemOk`, `ShmMappedOk`, Memory Readouts & BSS Bounds
-- ============================================================================

/-- Memory invariant for `VaneServer`: Segment 0 RX frozen cells are preserved and all `.bss` bytes
    remain RW and meta-readable. -/
structure ServerMemOk {chain buf srv} (P : CompiledServerPlan chain buf srv)
    (ctx : ServerLoadedCtx P) (m : Arm64.Memory) : Prop where
  keepsFrozen : ctx.s0.mem.KeepsFrozen m
  bssPerm : ∀ off < P.L.seg1MemSz, m.perm (srvBssAddr P.L off) = some Perm.rw
  bssMeta : ∀ off < P.L.seg1MemSz, m.metaReadable (srvBssAddr P.L off) = true

/-- Live `SHM_SLOT` mapping invariant once `mmap` has succeeded at `shmBase` with `shmSize`. -/
structure ShmMappedOk {chain buf srv} (P : CompiledServerPlan chain buf srv)
    (m : Arm64.Memory) (shmBase : BitVec 64) (shmSize : Nat) : Prop where
  minAddr : MMAP_MIN_ADDR_16K ≤ shmBase.toNat
  aligned16K : shmBase.toNat % ANE_PAGE_SIZE_16K = 0
  vaLimit : shmBase.toNat + shmSize ≤ USER_VA_LIMIT
  shmPerm : ∀ off < shmSize, m.perm (shmBase + BitVec.ofNat 64 off) = some Perm.rw
  shmMeta : ∀ off < shmSize, m.metaReadable (shmBase + BitVec.ofNat 64 off) = true
  disjBss : shmBase.toNat + shmSize ≤ P.L.seg1Vaddr ∨ P.L.seg1Vaddr + P.L.seg1MemSz ≤ shmBase.toNat
  disjSeg0 : shmBase.toNat + shmSize ≤ SEG0_VADDR ∨ pageAlignUp (SEG0_VADDR + P.L.seg0Len) ≤ shmBase.toNat

private theorem ServerMemOk.toCore {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (h : ServerMemOk P ctx m) :
    TwoSegMemOk (srvBssAddr P.L) P.L.seg1MemSz ctx.s0.mem m :=
  ⟨h.keepsFrozen, h.bssPerm, h.bssMeta⟩

private theorem ServerMemOk.ofCore {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory}
    (h : TwoSegMemOk (srvBssAddr P.L) P.L.seg1MemSz ctx.s0.mem m) : ServerMemOk P ctx m :=
  ⟨h.keepsFrozen, h.bssPerm, h.bssMeta⟩

private theorem ShmMappedOk.toCore {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {m : Arm64.Memory} {base : BitVec 64} {size : Nat} (h : ShmMappedOk P m base size) :
    TwoSegShmMappedOk P.L.seg0Len P.L.seg1Vaddr P.L.seg1MemSz m base size :=
  ⟨h.minAddr, h.aligned16K, h.vaLimit, h.shmPerm, h.shmMeta, h.disjBss, h.disjSeg0⟩

private theorem ShmMappedOk.ofCore {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {m : Arm64.Memory} {base : BitVec 64} {size : Nat}
    (h : TwoSegShmMappedOk P.L.seg0Len P.L.seg1Vaddr P.L.seg1MemSz m base size) :
    ShmMappedOk P m base size :=
  ⟨h.minAddr, h.aligned16K, h.vaLimit, h.shmPerm, h.shmMeta, h.disjBss, h.disjSeg0⟩

theorem serverMemOk_init {chain buf srv} {P : CompiledServerPlan chain buf srv}
    (ctx : ServerLoadedCtx P) :
    ServerMemOk P ctx ctx.s0.mem :=
  ServerMemOk.ofCore (twoSegMemOk_init P.L.toTwoSeg ctx.toCore (fun _ => rfl))

theorem server_bss_zero_init {chain buf srv} {P : CompiledServerPlan chain buf srv}
    (ctx : ServerLoadedCtx P) {off : Nat} (hoff : off < P.L.seg1MemSz) :
    ctx.s0.mem.read8 (srvBssAddr P.L off) = 0#8 :=
  twoSeg_bss_zero_init P.L.toTwoSeg ctx.toCore hoff

theorem ServerMemOk.canRead_bss {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m)
    {off len : Nat} (hfit : off + len ≤ P.L.seg1MemSz) :
    m.canRead (srvBssAddr P.L off) len = true :=
  hmem.toCore.canRead_bss (fun o => srvBssAddr_add P.L o 1) hfit

theorem ServerMemOk.canWrite_bss {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m)
    {off len : Nat} (hfit : off + len ≤ P.L.seg1MemSz) :
    m.canWrite (srvBssAddr P.L off) len = true :=
  hmem.toCore.canWrite_bss (fun o => srvBssAddr_add P.L o 1) hfit

theorem ServerMemOk.write8 {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m)
    {addr : BitVec 64} (b : BitVec 8) (hw : m.canWrite addr 1 = true) :
    ServerMemOk P ctx (m.write8 addr b) :=
  ServerMemOk.ofCore (hmem.toCore.of_frame (memFramePreserved_write8 b hw))

theorem ServerMemOk.write32 {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m)
    {addr : BitVec 64} (v : BitVec 32) (hw : m.canWrite addr 4 = true) :
    ServerMemOk P ctx (m.write32 addr v) :=
  ServerMemOk.ofCore (hmem.toCore.of_frame (memFramePreserved_write32 v hw))

theorem ServerMemOk.write64 {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m)
    {addr : BitVec 64} (v : BitVec 64) (hw : m.canWrite addr 8 = true) :
    ServerMemOk P ctx (m.write64 addr v) :=
  ServerMemOk.ofCore (hmem.toCore.of_frame (memFramePreserved_write64 v hw))

theorem ServerMemOk.writeBytes {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m)
    {addr : BitVec 64} (bs : List (BitVec 8)) (hw : m.canWrite addr bs.length = true) :
    ServerMemOk P ctx (m.writeBytes addr bs) :=
  ServerMemOk.ofCore (hmem.toCore.of_frame (memFramePreserved_writeBytes bs hw))

theorem ShmMappedOk.canRead_shm {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {m : Arm64.Memory} {base : BitVec 64} {size : Nat} (hs : ShmMappedOk P m base size)
    {off len : Nat} (hfit : off + len ≤ size) :
    m.canRead (base + BitVec.ofNat 64 off) len = true :=
  hs.toCore.canRead_shm hfit

theorem ShmMappedOk.canWrite_shm {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {m : Arm64.Memory} {base : BitVec 64} {size : Nat} (hs : ShmMappedOk P m base size)
    {off len : Nat} (hfit : off + len ≤ size) :
    m.canWrite (base + BitVec.ofNat 64 off) len = true :=
  hs.toCore.canWrite_shm hfit

theorem ShmMappedOk.write8 {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {m : Arm64.Memory} {base : BitVec 64} {size : Nat} (hs : ShmMappedOk P m base size)
    {addr : BitVec 64} (b : BitVec 8) :
    ShmMappedOk P (m.write8 addr b) base size :=
  ShmMappedOk.ofCore (hs.toCore.of_perm_meta (permMetaPreserved_write8 m addr b))

theorem ShmMappedOk.write64 {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {m : Arm64.Memory} {base : BitVec 64} {size : Nat} (hs : ShmMappedOk P m base size)
    {addr : BitVec 64} (v : BitVec 64) :
    ShmMappedOk P (m.write64 addr v) base size :=
  ShmMappedOk.ofCore (hs.toCore.of_perm_meta (permMetaPreserved_write64 m addr v))

theorem ShmMappedOk.writeBytes {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {m : Arm64.Memory} {base : BitVec 64} {size : Nat} (hs : ShmMappedOk P m base size)
    {addr : BitVec 64} (bs : List (BitVec 8)) :
    ShmMappedOk P (m.writeBytes addr bs) base size :=
  ShmMappedOk.ofCore (hs.toCore.of_perm_meta (permMetaPreserved_writeBytes m addr bs))

theorem srv_seg0_bytesAt_mem {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m)
    {off : Nat} {sub : List (BitVec 8)} (h : BytesAt srv.elfBytes off sub) :
    let addr := BitVec.ofNat 64 (SEG0_VADDR + off)
    m.readBytes addr sub.length = sub ∧ m.canRead addr sub.length = true ∧ m.canExec addr sub.length = true :=
  twoSeg_seg0_bytesAt_mem P.L.toTwoSeg (ctx := ctx.toCore) hmem.toCore h

/-- Every instruction in `serverStartInstrs` (`idx < 278`) fetches and decodes from `m` under `ServerMemOk`. -/
theorem fetch_serverStart_eq {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m)
    {idx : Nat} (hidx : idx < 278) {inst : Arm64.Instr}
    (heq : asmInstrToArm64 (serverStartInstrAt idx) = inst) :
    baseCpuProgram.fetchMem m (pcAt idx) = some inst := by
  have h := twoSeg_fetch_encoded_instr_eq P.L.toTwoSeg (ctx := ctx.toCore) hmem.toCore serverStartInstrs P.L.text_at (serverStartInstrs_length ▸ hidx)
  rw [serverStartInstrs_getElem_eq_at idx hidx, heq] at h
  exact h

/-- General Segment 0 64-bit LE readout under `ServerMemOk`. -/
theorem srvRodata_read64 {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m)
    {off v : Nat} (h : BytesAt srv.elfBytes off (u64BytesLE v)) :
    m.read64 (rodataAddr off) = BitVec.ofNat 64 v ∧ m.canRead (rodataAddr off) 8 = true :=
  twoSegRodata_read64 P.L.toTwoSeg (ctx := ctx.toCore) hmem.toCore h

/-- Read any of the 19 `ServerConfigHeader` 64-bit fields at `CFG_VADDR + 8 * k`. -/
theorem srvCfg_read64_at {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m) (k : Nat) (v : Nat)
    (hk : k < 19 := by decide)
    (hv : ([SEG0_VADDR + P.L.devPathOff, P.L.numSlots, SEG0_VADDR + P.L.slotTableOff, P.L.steps.length,
            SEG0_VADDR + P.L.stepTableOff, P.L.seg1Vaddr + P.L.inBaseBssOff, P.L.totalInputBytes,
            P.L.seg1Vaddr + P.L.outBaseBssOff, P.L.totalOutputBytes,
            if P.L.outCopies.isEmpty then 0 else SEG0_VADDR + P.L.outCopyTableOff,
            P.L.outCopies.length, if P.L.reqNonNaN then 1 else 0,
            P.L.seg1Vaddr + P.L.slotFdsBssOff, P.L.seg1Vaddr + P.L.loadArgsBssOff,
            if P.L.reqNeNorm then 1 else 0, P.L.seg1Vaddr + P.L.reqBufBssOff,
            P.L.shmLayout.slotStride, P.L.shmLayout.outOffset, P.L.shmLayout.totalSize][k]'(by simp [hk])) = v := by rfl) :
    m.read64 (BitVec.ofNat 64 (CFG_VADDR + 8 * k)) = BitVec.ofNat 64 v ∧
    m.canRead (BitVec.ofNat 64 (CFG_VADDR + 8 * k)) 8 = true := by
  have hkLen : k < P.L.cfg_fields.length := by rw [P.L.cfg_fields_eq]; simp [hk]
  have h := srvRodata_read64 hmem (P.L.cfg_at k hkLen)
  rw [List.getElem_of_eq P.L.cfg_fields_eq, hv] at h
  simpa [rodataAddr, CFG_VADDR, Nat.add_assoc] using h

/-- Reading `"/dev/accel/accel0\0"` via `readCString` succeeds under `ServerMemOk`. -/
theorem srvRodata_readCString_devPath {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m) :
    readCString m (rodataAddr P.L.devPathOff) = .ok ANE_DEV_PATH :=
  twoSegRodata_readCString_devPath P.L.toTwoSeg (ctx := ctx.toCore) hmem.toCore P.L.devPath_at

/-- `.bss` region disjointness and bounds for `CompiledServerPlan`. -/
theorem srvBss_bounds {chain buf srv} (P : CompiledServerPlan chain buf srv) :
    P.L.slotFdsBssOff = 0 ∧
    P.L.slotFdsBssOff + 8 * P.L.numSlots ≤ P.L.loadArgsBssOff ∧
    P.L.loadArgsBssOff + 320 ≤ P.L.reqBufBssOff ∧
    P.L.reqBufBssOff + 64 ≤ P.L.inBaseBssOff ∧
    P.L.inBaseBssOff + P.L.totalInputBytes ≤ P.afterStagesBss ∧
    P.afterStagesBss ≤ P.L.totalBssUsed ∧
    P.L.totalBssUsed ≤ P.L.seg1MemSz := by
  have h1 := P.slotFdsBssOff_eq
  have h2 := P.loadArgsBssOff_eq
  have h3 := P.reqBufBssOff_eq
  have h4 := P.inBaseBssOff_eq
  have h5 := alignUp_ge (P.L.numSlots * 8) 64
  have h6 := alignUp_ge (P.L.loadArgsBssOff + 320) 64
  have h7 := alignUp_ge (P.L.reqBufBssOff + 64) 64
  have h8 : P.L.totalBssUsed ≤ P.L.seg1MemSz := by
    rw [P.L.seg1MemSz_eq]; exact Nat.le_trans (Nat.le_max_right 1 _) (alignUp_ge _ _)
  refine ⟨h1, ?_, ?_, ?_, P.afterInputs_le_afterStages, P.afterStages_le_totalBss, h8⟩
  · rw [h1, h2]; omega
  · rw [h3]; omega
  · rw [h4]; omega

/-- All `.bss` padding gaps inside packed physical input buffers remain zero across execution. -/
@[expose] def SrvPackedGapsZero {chain buf srv} (P : CompiledServerPlan chain buf srv) (m : Arm64.Memory) : Prop :=
  ∀ i (hi : i < P.L.numSlots),
    let outOff := (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).1
    let outSpan := (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).2
    let endOff := P.stageEndBss[i]'(P.stageEndBss_len ▸ hi)
    ∀ off, outOff + outSpan ≤ off → off < endOff →
      (∀ cp ∈ (P.L.steps[i]'(P.steps_len ▸ hi)).copies,
        off < cp.dstBssOff ∨ cp.dstBssOff + cp.byteLen ≤ off) →
      m.read8 (srvBssAddr P.L off) = 0#8

theorem srvStageBounds_mono {chain buf srv} (P : CompiledServerPlan chain buf srv) :
    (∀ i (hi : i < P.L.numSlots),
      P.L.inBaseBssOff + P.L.totalInputBytes ≤ (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).1 ∧
      (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).1 + (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).2 ≤
        P.stageEndBss[i]'(P.stageEndBss_len ▸ hi) ∧
      P.stageEndBss[i]'(P.stageEndBss_len ▸ hi) ≤ P.afterStagesBss) ∧
    (∀ i j (hi : i < P.L.numSlots) (hj : j < P.L.numSlots), i < j →
      P.stageEndBss[i]'(P.stageEndBss_len ▸ hi) ≤ (P.stageOutBss[j]'(P.stageOutBss_len ▸ hj)).1) := by
  have hMono : ∀ k (hk : k < P.L.numSlots),
      P.L.inBaseBssOff + P.L.totalInputBytes ≤ (P.stageOutBss[k]'(P.stageOutBss_len ▸ hk)).1 ∧
      (P.stageOutBss[k]'(P.stageOutBss_len ▸ hk)).1 + (P.stageOutBss[k]'(P.stageOutBss_len ▸ hk)).2 ≤
        P.stageEndBss[k]'(P.stageEndBss_len ▸ hk) ∧
      P.stageEndBss[k]'(P.stageEndBss_len ▸ hk) ≤ P.afterStagesBss ∧
      (∀ i (hi : i < k), P.stageEndBss[i]'(P.stageEndBss_len ▸ Nat.lt_trans hi hk) ≤
        (P.stageOutBss[k]'(P.stageOutBss_len ▸ hk)).1) := by
    intro k
    induction k with
    | zero =>
      intro hk
      rcases P.stage_plan 0 hk with ⟨_, _, _, _, _, _, _, _, hStart, _, _, hOutEnd, hEndAfter, _, _⟩
      simp only [↓reduceIte, List.get_eq_getElem] at hStart hOutEnd hEndAfter
      exact ⟨hStart, hOutEnd, hEndAfter, fun _ hi => by omega⟩
    | succ k' ih =>
      intro hk
      rcases ih (by omega) with ⟨hInK, hOutK, _, hPrevK⟩
      rcases P.stage_plan (k' + 1) hk with ⟨_, _, _, _, _, _, _, _, hStart, _, _, hOutEnd, hEndAfter, _, _⟩
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.get_eq_getElem] at hStart hOutEnd hEndAfter
      refine ⟨by omega, hOutEnd, hEndAfter, fun i hi => ?_⟩
      by_cases heq : i = k'
      · subst heq; exact hStart
      · have hlt : i < k' := by omega
        have := hPrevK i hlt; omega
  exact ⟨fun i hi => ⟨(hMono i hi).1, (hMono i hi).2.1, (hMono i hi).2.2.1⟩,
    fun i j hi hj hij => (hMono j hj).2.2.2 i hij⟩

theorem srvPackedGapsZero_writeBelowInEnd {chain buf srv} (P : CompiledServerPlan chain buf srv)
    {m m' : Arm64.Memory} (hgap : SrvPackedGapsZero P m)
    (hagree : ∀ off, P.L.inBaseBssOff + P.L.totalInputBytes ≤ off → off < P.L.seg1MemSz →
      m'.read8 (srvBssAddr P.L off) = m.read8 (srvBssAddr P.L off)) :
    SrvPackedGapsZero P m' := by
  intro i hi; dsimp only; intro off hlo hhi hnotcp
  have hBnd := (srvStageBounds_mono P).1 i hi
  have hTot := (srvBss_bounds P).2.2.2.2.2
  rw [hagree off (by omega) (by omega)]
  exact hgap i hi off hlo hhi hnotcp

/-- `mapBytesWithPerm` into a `ValidMmapAddr16K` region preserves `ServerMemOk` and establishes `ShmMappedOk`
    while leaving all `.bss` bytes unchanged and initializing `[base, base + size)` with `bs`. -/
theorem serverMem_after_mmap_shm {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m)
    {base : BitVec 64} {size : Nat} {bs : List (BitVec 8)}
    (hv : ValidMmapAddr16K m base size) (hbsLen : bs.length = size) :
    let m' := mapBytesWithPerm m base size Perm.rw bs
    ServerMemOk P ctx m' ∧
    ShmMappedOk P m' base size ∧
    (∀ a, m.Frozen a → m'.cells a = m.cells a) ∧
    (∀ off < P.L.seg1MemSz, m'.read8 (srvBssAddr P.L off) = m.read8 (srvBssAddr P.L off)) ∧
    m'.readBytes base size = bs := by
  rcases twoSegMem_after_mmap_shm P.L.toTwoSeg (ctx := ctx.toCore) (fun _ => rfl) hmem.toCore hv hbsLen with
    ⟨h1, h2, h3, h4, h5⟩
  exact ⟨ServerMemOk.ofCore h1, ShmMappedOk.ofCore h2, h3, h4, h5⟩

theorem sealHwxWithTarget_parts {t : Vane.TaskStream.Target} {vh : VerifiedHwx}
    (h : sealHwxWithTarget t vh.hwx vh.sections = .ok vh) :
    validateHwx vh.hwx = .ok vh.info ∧
    (∃ fps, verifyHwxTasksWithFootprints vh.hwx vh.info true = .ok (vh.summary, fps)) ∧
    validateSectionsWithInfo vh.info vh.sections = .ok () := by
  unfold sealHwxWithTarget sealHwx at h
  cases hv : validateHwx vh.hwx with
  | error e => simp [hv, bind, Except.bind] at h
  | ok info =>
    simp only [hv, bind, Except.bind] at h
    cases hf : verifyHwxTasksWithFootprints vh.hwx info true with
    | error e => simp [verifyHwxTasksSummary, hf, Except.map] at h
    | ok pair =>
      rcases pair with ⟨summary, fps⟩
      simp only [verifyHwxTasksSummary, hf, Except.map] at h
      cases hs : validateSectionsWithInfo info vh.sections with
      | error e => simp [hs] at h
      | ok u =>
        simp only [hs, pure, Except.pure] at h
        split at h
        · cases h
        · simp only [Except.ok.injEq] at h
          have hinfo : info = vh.info := congrArg VerifiedHwx.info h
          have hsum : summary = vh.summary := congrArg VerifiedHwx.summary h
          subst hinfo; subst hsum; cases u
          exact ⟨rfl, ⟨fps, hf⟩, hs⟩

end Vane.Proofs.Elf.ServerLoader
