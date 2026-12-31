module

public import Vane.Proofs.Elf.Spatial.Inv
public import Vane.Proofs.Elf.Core.GuardBridge
import all Vane.Proofs.Elf.Spatial.Decode
import Vane.Proofs.Elf.Core.OnnxFramingComb
import Vane.Proofs.Elf.ServerStepComb

public section

/-!
# Spatial-Tile `VaneServer` FP16 Guards & SHM Copies (`Vane.Proofs.Elf.SpatialServerGuard`)

Proves:
1. Two-pass FP16 input-domain guard (`sp_check_nan_loop_run` at `110`, `sp_check_nenorm_loop_run`
   at `125`, and `sp_fp16_guard_run` at `104`) via `Core.OnnxFramingComb`.
2. `sp_shm_in_copy_run` (`135 → 139`, via `bl fn_memcpy8` + `Core.LeafMem.fn_memcpy8_twoBuf_slice`)
   and `sp_shm_out_copy_run` (`187 → 198`, via `bl fn_memcpy8` + `Core.LeafMem.fn_memcpy8_pingpong_out`
   with automatic ping-pong slot isolation `otherShmSlotsUnchanged`).
-/

namespace Vane.Proofs.Elf.SpatialServerGuard

open AsmCore
open Arm64
open Vane.Elf
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Proofs.Elf.Decode
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.GuardBridge
open Vane.Proofs.Elf.Core.OnnxFramingComb
open Vane.Proofs.Elf.Core.LeafMem
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.SpatialServerDecode
open Vane.Proofs.Elf.SpatialServerLayout
open Vane.Proofs.Elf.SpatialServerLoader
open Vane.Proofs.Elf.SpatialServerInv

-- ============================================================================
-- 1. Two-Pass FP16 Input-Domain Guard (`pcAt 104 .. 135`)
-- ============================================================================

private theorem spFp16GuardFetches {m : Arm64.Memory} (hc : SpCodeLoaded m) :
    Fp16GuardFetches m 104 205 207 0x16c#64 0x13c#64 0x130#64 :=
  { fetch := fun k hk => by
      match k with
      | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30 =>
        exact hc.fetch_eq (by decide) rfl
      | _ + 31 => omega
    hErrNan := by unfold pcAt; decide
    hErrNeEq := by unfold pcAt; decide
    hErrNeHi := by unfold pcAt; decide }

theorem sp_check_nan_loop_run {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop}
    {loaded : Nat} {shmBase inPtr : BitVec 64} {frameBytes : List (BitVec 8)}
    (k : Nat) {s : VaneState} {tr : List VaneEffect} {i : Nat}
    (hsum : 2 * i + 2 * k = P.L.totalInputBytes)
    (hinv : SpatialExecInv P ctx s loaded shmBase)
    (hpc : s.cpu.pc = pcAt 110)
    (hx15 : s.cpu.readReg64 Reg.x15 = inPtr)
    (hx9 : s.cpu.readReg64 Reg.x9 = inPtr + BitVec.ofNat 64 (2 * i))
    (hx10 : s.cpu.readReg64 Reg.x10 = BitVec.ofNat 64 (2 * k))
    (hx12 : s.cpu.readReg64 Reg.x12 = 0x7fff#64)
    (hx13 : s.cpu.readReg64 Reg.x13 = 0x7c00#64)
    (hread : s.cpu.mem.canRead inPtr P.L.totalInputBytes = true)
    (hfb : s.cpu.mem.readBytes inPtr P.L.totalInputBytes = frameBytes)
    (hcont : ∀ s',
      SpatialExecInv P ctx s' loaded shmBase →
      s'.cpu.mem = s.cpu.mem → s'.cpu.os = s.cpu.os → s'.dev = s.dev →
      s'.cpu.readReg64 Reg.x15 = inPtr →
      ((s'.cpu.pc = pcAt 118 ∧ ∀ j, i ≤ j → 2 * j + 1 < frameBytes.length → isF16NaN (readHalfwordLE frameBytes j) = false) ∨
       (s'.cpu.pc = pcAt 205 ∧ ¬(∀ j, i ≤ j → 2 * j + 1 < frameBytes.length → isF16NaN (readHalfwordLE frameBytes j) = false))) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hB := spBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  exact check_nan_loop_core k (by omega) hsum hinv.running hpc (spFp16GuardFetches hinv.memOk.codeLoaded)
    hx15 hx9 hx10 hx12 hx13 hread hfb fun s' hrun' hmem' hos' hdev' hcs' hx15' hres' =>
      hcont s' (spatialExecInv_of_unchanged hinv hrun' hmem' (by rw [hos']) (by rw [hdev']) hcs') hmem' hos' hdev' hx15' hres'

theorem sp_check_nenorm_loop_run {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop}
    {loaded : Nat} {shmBase inPtr : BitVec 64} {frameBytes : List (BitVec 8)}
    (k : Nat) {s : VaneState} {tr : List VaneEffect} {i : Nat}
    (hsum : 2 * i + 2 * k = P.L.totalInputBytes)
    (hinv : SpatialExecInv P ctx s loaded shmBase)
    (hpc : s.cpu.pc = pcAt 125)
    (hx15 : s.cpu.readReg64 Reg.x15 = inPtr)
    (hx9 : s.cpu.readReg64 Reg.x9 = inPtr + BitVec.ofNat 64 (2 * i))
    (hx10 : s.cpu.readReg64 Reg.x10 = BitVec.ofNat 64 (2 * k))
    (hx12 : s.cpu.readReg64 Reg.x12 = 0x7fff#64)
    (hx13 : s.cpu.readReg64 Reg.x13 = 0x7c00#64)
    (hx14 : s.cpu.readReg64 Reg.x14 = 0x8000#64)
    (hread : s.cpu.mem.canRead inPtr P.L.totalInputBytes = true)
    (hfb : s.cpu.mem.readBytes inPtr P.L.totalInputBytes = frameBytes)
    (hcont : ∀ s',
      SpatialExecInv P ctx s' loaded shmBase →
      s'.cpu.mem = s.cpu.mem → s'.cpu.os = s.cpu.os → s'.dev = s.dev →
      s'.cpu.readReg64 Reg.x15 = inPtr →
      ((s'.cpu.pc = pcAt 135 ∧ ∀ j, i ≤ j → 2 * j + 1 < frameBytes.length → neNorm (readHalfwordLE frameBytes j) = readHalfwordLE frameBytes j) ∨
       (s'.cpu.pc = pcAt 207 ∧ ¬(∀ j, i ≤ j → 2 * j + 1 < frameBytes.length → neNorm (readHalfwordLE frameBytes j) = readHalfwordLE frameBytes j))) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hB := spBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  exact check_nenorm_loop_core k (by omega) hsum hinv.running hpc (spFp16GuardFetches hinv.memOk.codeLoaded)
    hx15 hx9 hx10 hx12 hx13 hx14 hread hfb fun s' hrun' hmem' hos' hdev' hcs' hx15' hres' =>
      hcont s' (spatialExecInv_of_unchanged hinv hrun' hmem' (by rw [hos']) (by rw [hdev']) hcs') hmem' hos' hdev' hx15' hres'

theorem sp_fp16_guard_run {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop}
    {loaded : Nat} {shmBase inPtr : BitVec 64}
    {s : VaneState} {tr : List VaneEffect} {frame : Array (Surface UInt16)}
    (hinv : SpatialExecInv P ctx s loaded shmBase)
    (hpc : s.cpu.pc = pcAt 104)
    (hx15 : s.cpu.readReg64 Reg.x15 = inPtr)
    (hread : s.cpu.mem.canRead inPtr P.L.totalInputBytes = true)
    (hfb : s.cpu.mem.readBytes inPtr P.L.totalInputBytes = surfacesToBytes frame)
    (hcont : ∀ s',
      SpatialExecInv P ctx s' loaded shmBase →
      s'.cpu.mem = s.cpu.mem → s'.cpu.os = s.cpu.os → s'.dev = s.dev →
      s'.cpu.readReg64 Reg.x15 = inPtr →
      ((s'.cpu.pc = pcAt 205 ∧ P.L.reqNonNaN = true ∧ ¬ InputsNonNaN frame) ∨
       (s'.cpu.pc = pcAt 207 ∧ (P.L.reqNonNaN = false ∨ InputsNonNaN frame) ∧ P.L.reqNeNorm = true ∧ ¬ InputsNeNorm frame) ∨
       (s'.cpu.pc = pcAt 135 ∧ FramePreconditionsOk P.L.reqNonNaN P.L.reqNeNorm frame)) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hB := spBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hMod64 := P.L.totalInputBytes_mod64
  exact fp16_guard_core (by omega) (by omega) hinv.running hpc (spFp16GuardFetches hinv.memOk.codeLoaded)
    hx15 hinv.x19_eq
    (spCfg_read64_at hinv.memOk 6 P.L.totalInputBytes)
    (spCfg_read64_at hinv.memOk 11 (if P.L.reqNonNaN then 1 else 0))
    (spCfg_read64_at hinv.memOk 14 (if P.L.reqNeNorm then 1 else 0))
    hread hfb fun s' hrun' hmem' hos' hdev' hcs' hx15' hres' =>
      hcont s' (spatialExecInv_of_unchanged hinv hrun' hmem' (by rw [hos']) (by rw [hdev']) hcs') hmem' hos' hdev' hx15' hres'

-- ============================================================================
-- 2. SHM↔BSS Bulk Copies via `bl fn_memcpy8` & `Core.LeafMem` (`135 → 139`, `187 → 198`)
-- ============================================================================

private theorem spCodeLoaded_fnMemcpy8Fetches {m : Arm64.Memory} (hc : SpCodeLoaded m) :
    ∀ m', m.KeepsFrozen m' → FnMemcpy8Fetches m' 263 3#5 :=
  fun _ hkf =>
    let hc' := hc.of_keepsFrozen hkf
    ⟨hc'.fetch_eq (by decide) rfl, hc'.fetch_eq (by decide) rfl, hc'.fetch_eq (by decide) rfl,
     hc'.fetch_eq (by decide) rfl, hc'.fetch_eq (by decide) rfl, hc'.fetch_eq (by decide) rfl,
     hc'.fetch_eq (by decide) rfl, hc'.fetch_eq (by decide) rfl⟩

private theorem spExecInv_of_copy8 {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {loaded : Nat} {shmBase : BitVec 64} {sPre s' : VaneState}
    (hPre : SpatialExecInv P ctx sPre loaded shmBase)
    (hrun' : s'.cpu.status = .Running) (hfr' : MemFramePreserved sPre.cpu.mem s'.cpu.mem)
    (hos' : s'.cpu.os = sPre.cpu.os) (hdev' : s'.dev = sPre.dev)
    (hreg' : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 →
      s'.cpu.readReg64 (.gpr r) = sPre.cpu.readReg64 (.gpr r))
    (hfds' : ∀ j < loaded, s'.cpu.mem.read64 (spBssAddr P.L (P.L.slotFdsBssOff + 8 * j)) = BitVec.ofNat 64 (4 + j)) :
    SpatialExecInv P ctx s' loaded shmBase :=
  spatialExecInv_of_mem_change hPre hrun'
    (hPre.memOk.of_perm_meta_frozen hfr'.1 hfr'.2.1 hfr'.2.2)
    (hPre.shmMapped.of_perm_meta hfr'.2.1 hfr'.2.2) hfds' hos' hdev'
    fun r hr => hreg' r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)

private theorem sp_bss_shm_region_facts {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {loaded : Nat} {shmBase : BitVec 64} {s : VaneState}
    (hinv : SpatialExecInv P ctx s loaded shmBase) :
    let bssBase := spBssAddr P.L 0
    bssBase.toNat + P.L.seg1MemSz ≤ USER_VA_LIMIT ∧ shmBase.toNat + P.L.shmLayout.totalSize ≤ USER_VA_LIMIT ∧
    s.cpu.mem.canRead bssBase P.L.seg1MemSz = true ∧ s.cpu.mem.canWrite bssBase P.L.seg1MemSz = true ∧
    s.cpu.mem.canRead shmBase P.L.shmLayout.totalSize = true ∧ s.cpu.mem.canWrite shmBase P.L.shmLayout.totalSize = true ∧
    (bssBase.toNat + P.L.seg1MemSz ≤ shmBase.toNat ∨ shmBase.toNat + P.L.shmLayout.totalSize ≤ bssBase.toNat) := by
  have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl; have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have htn : (spBssAddr P.L 0).toNat = P.L.seg1Vaddr := by
    unfold spBssAddr; rw [Nat.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hDisj := hinv.shmMapped.disjBss
  refine ⟨by omega, hinv.shmMapped.vaLimit,
    by simpa [spBssAddr] using hinv.memOk.canRead_bss (off := 0) (len := P.L.seg1MemSz) (by omega),
    by simpa [spBssAddr] using hinv.memOk.canWrite_bss (off := 0) (len := P.L.seg1MemSz) (by omega),
    by have h1 := hinv.shmMapped.canRead_shm (off := 0) (len := P.L.shmLayout.totalSize) (by omega); rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1,
    by have h1 := hinv.shmMapped.canWrite_shm (off := 0) (len := P.L.shmLayout.totalSize) (by omega); rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1,
    by rcases hDisj with h1 | h2 <;> omega⟩

theorem sp_shm_in_copy_run {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {loaded : Nat} {shmBase : BitVec 64}
    {s : VaneState} {tr : List VaneEffect} {shmSlotIdx : Nat}
    (hslot : shmSlotIdx < 2)
    (hinv : SpatialExecInv P ctx s loaded shmBase)
    (hpc : s.cpu.pc = pcAt 135)
    (hx15 : s.cpu.readReg64 Reg.x15 = shmBase + BitVec.ofNat 64 (shmSlotIdx * P.L.shmLayout.slotStride))
    (hcont : ∀ s',
      SpatialExecInv P ctx s' loaded shmBase →
      s'.cpu.pc = pcAt 139 → s'.cpu.os = s.cpu.os → s'.dev = s.dev →
      s'.cpu.mem.readBytes (spBssAddr P.L P.L.inBaseBssOff) P.L.totalInputBytes =
        s.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 (shmSlotIdx * P.L.shmLayout.slotStride)) P.L.totalInputBytes →
      (∀ off < P.L.seg1MemSz, (off < P.L.inBaseBssOff ∨ P.L.inBaseBssOff + P.L.totalInputBytes ≤ off) →
        s'.cpu.mem.read8 (spBssAddr P.L off) = s.cpu.mem.read8 (spBssAddr P.L off)) →
      shmUnchanged s s' →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hB := spBss_bounds P; have hMod64 := P.L.totalInputBytes_mod64
  have hShmF := spShmLayout_fields P; have hWf := P.L.shmLayout_wf
  have hInFit : shmSlotIdx * P.L.shmLayout.slotStride + P.L.totalInputBytes ≤ P.L.shmLayout.totalSize := by
    have hInLe := hWf.2.2.2.2.1; have hTotGe := hWf.2.2.2.2.2.2.1
    have h1 := Nat.mul_le_mul_right P.L.shmLayout.slotStride (show shmSlotIdx + 1 ≤ P.L.shmLayout.numSlots by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hcfg5 := spCfg_read64_at hinv.memOk 5 (P.L.seg1Vaddr + P.L.inBaseBssOff)
  have hcfg6 := spCfg_read64_at hinv.memOk 6 P.L.totalInputBytes
  refine sp_ldr64 135 .x0 .x19 0x28#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 5)) (spBssAddr P.L P.L.inBaseBssOff)
    hinv.running hpc hinv.memOk.codeLoaded (by rw [hinv.x19_eq]; unfold CFG_VADDR; decide) hcfg5.2 hcfg5.1 ?_
  refine sp_movReg 136 .x1 .x15 (shmBase + BitVec.ofNat 64 (shmSlotIdx * P.L.shmLayout.slotStride))
    hinv.running rfl hinv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hx15]) ?_
  refine sp_ldr64 137 .x2 .x19 0x30#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 6)) (BitVec.ofNat 64 P.L.totalInputBytes)
    hinv.running rfl hinv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hinv.x19_eq]; unfold CFG_VADDR; decide)
    hcfg6.2 hcfg6.1 ?_
  refine sp_bl 138 263 0x1f4#64 hinv.running rfl hinv.memOk.codeLoaded ?_
  apply srv_with_state; intro sPre hsPre
  have hPre_inv : SpatialExecInv P ctx sPre loaded shmBase :=
    spatialExecInv_of_unchanged hinv (by rw [hsPre]; exact hinv.running) (by rw [hsPre]; rfl) (by rw [hsPre]; rfl)
      (by rw [hsPre]) fun r hr => by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hsPre, readReg64_writeReg64_gpr]
  have hPre_mem : sPre.cpu.mem = s.cpu.mem := by rw [hsPre]; rfl
  let q := P.L.totalInputBytes / 8; have hqEq : 8 * q = P.L.totalInputBytes := by omega
  have hBssAdd : ∀ off : Nat, spBssAddr P.L 0 + BitVec.ofNat 64 off = spBssAddr P.L off := fun off => by
    rw [spBssAddr_add, Nat.zero_add]
  rcases sp_bss_shm_region_facts hPre_inv with ⟨hva1, hva2, hr1, hw1, hr2, hw2, hdisj⟩
  refine fn_memcpy8_twoBuf_slice (pcBase := 263) (scratch := 3#5) (retPc := pcAt 139)
    (base1 := spBssAddr P.L 0) (base2 := shmBase) (n1 := P.L.seg1MemSz) (n2 := P.L.shmLayout.totalSize)
    (dstOff := P.L.inBaseBssOff) (srcOff := shmSlotIdx * P.L.shmLayout.slotStride) (q := q)
    hva1 hva2 hr1 hw1 hr2 hw2 hdisj (by omega) (by omega)
    hPre_inv.running (by rw [hsPre]; rfl) (spCodeLoaded_fnMemcpy8Fetches hPre_inv.memOk.codeLoaded)
    (by rw [hsPre, hBssAdd]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPre, hqEq]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
    fun s' hrun' hpc' hfr' hos' hdev' hreg' hInEq hBssOut hShmSame => ?_
  rw [hBssAdd, hqEq, hPre_mem] at hInEq
  have hBssOut' : ∀ off < P.L.seg1MemSz, (off < P.L.inBaseBssOff ∨ P.L.inBaseBssOff + P.L.totalInputBytes ≤ off) →
      s'.cpu.mem.read8 (spBssAddr P.L off) = s.cpu.mem.read8 (spBssAddr P.L off) := fun off hoff hout => by
    have h1 := hBssOut off hoff (by omega); rwa [hBssAdd off, hPre_mem] at h1
  have hLoadedLe := hinv.loadedLe
  have hInv' : SpatialExecInv P ctx s' loaded shmBase :=
    spExecInv_of_copy8 hPre_inv hrun' hfr' hos' hdev' hreg' fun k hk => by
      rw [← hinv.slotFdsMem k hk]; apply read64_eq_of_read8; intro b hb
      rw [spBssAddr_add]; exact hBssOut' (P.L.slotFdsBssOff + 8 * k + b) (by omega) (Or.inl (by omega))
  exact hcont s' hInv' hpc' (hos'.trans (by rw [hsPre]; rfl)) (hdev'.trans (by rw [hsPre])) hInEq hBssOut'
    (sp_shmUnchanged_of_readBytes hinv hInv' fun k hk => by have h1 := hShmSame k hk; rwa [hPre_mem] at h1)

theorem sp_shm_out_copy_run {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {loaded : Nat} {shmBase : BitVec 64}
    {s : VaneState} {tr : List VaneEffect} {shmSlotIdx : Nat}
    (hslot : shmSlotIdx < 2)
    (hinv : SpatialExecInv P ctx s loaded shmBase)
    (hpc : s.cpu.pc = pcAt 187)
    (hslotMem : s.cpu.mem.read32 (spBssAddr P.L (P.L.reqBufBssOff + 16)) = BitVec.ofNat 32 shmSlotIdx)
    (hcont : ∀ s',
      SpatialExecInv P ctx s' loaded shmBase →
      s'.cpu.pc = pcAt 198 →
      s'.cpu.readReg64 Reg.x15 = spBssAddr P.L P.L.reqBufBssOff →
      s'.cpu.readReg64 Reg.x9 = BitVec.ofNat 64 shmSlotIdx →
      s'.cpu.os = s.cpu.os → s'.dev = s.dev →
      (∀ off < P.L.seg1MemSz, s'.cpu.mem.read8 (spBssAddr P.L off) = s.cpu.mem.read8 (spBssAddr P.L off)) →
      readShmSlice s' P.L.shmLayout shmSlotIdx P.L.shmLayout.outOffset P.L.totalOutputBytes =
        some (s.cpu.mem.readBytes (spBssAddr P.L P.L.outBaseBssOff) P.L.totalOutputBytes) →
      otherShmSlotsUnchanged s s' P.L.shmLayout shmSlotIdx →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hB := spBss_bounds P; have hMod64 := P.L.totalOutputBytes_mod64
  have hShmF := spShmLayout_fields P; have hWf := P.L.shmLayout_wf
  have hTwoSlotsFit : 2 * P.L.shmLayout.slotStride ≤ P.L.shmLayout.totalSize := by
    have hTotGe := hWf.2.2.2.2.2.2.1; rw [hShmF.1] at hTotGe; omega
  have hOutLe : P.L.shmLayout.outOffset + P.L.totalOutputBytes ≤ P.L.shmLayout.slotStride := by
    have := hWf.2.2.2.2.2.1; omega
  have hcfg15 := spCfg_read64_at hinv.memOk 15 (P.L.seg1Vaddr + P.L.reqBufBssOff)
  have hcfg16 := spCfg_read64_at hinv.memOk 16 P.L.shmLayout.slotStride
  have hcfg17 := spCfg_read64_at hinv.memOk 17 P.L.shmLayout.outOffset
  have hcfg7 := spCfg_read64_at hinv.memOk 7 (P.L.seg1Vaddr + P.L.outBaseBssOff)
  have hcfg8 := spCfg_read64_at hinv.memOk 8 P.L.totalOutputBytes
  have hSlotZE : (BitVec.ofNat 32 shmSlotIdx).zeroExtend 64 = BitVec.ofNat 64 shmSlotIdx := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (show shmSlotIdx < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show shmSlotIdx < 2 ^ 64 by omega)]
  refine sp_ldr64 187 .x15 .x19 0x78#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 15)) (spBssAddr P.L P.L.reqBufBssOff)
    hinv.running hpc hinv.memOk.codeLoaded (by rw [hinv.x19_eq]; unfold CFG_VADDR; decide) hcfg15.2 hcfg15.1 ?_
  refine sp_ldr32 188 .x9 .x15 0x10#64 (spBssAddr P.L (P.L.reqBufBssOff + 16)) (BitVec.ofNat 32 shmSlotIdx)
    hinv.running rfl hinv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr]; exact spBssAddr_add P.L P.L.reqBufBssOff 16)
    (hinv.memOk.canRead_bss (by omega)) hslotMem ?_
  refine sp_movReg 189 .x0 .x28 shmBase hinv.running rfl hinv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hinv.x28_eq]) ?_
  have hFrom193 : ∀ s193 : VaneState,
      SpatialExecInv P ctx s193 loaded shmBase →
      s193.cpu.pc = pcAt 193 → s193.cpu.mem = s.cpu.mem → s193.cpu.os = s.cpu.os → s193.dev = s.dev →
      s193.cpu.readReg64 Reg.x15 = spBssAddr P.L P.L.reqBufBssOff →
      s193.cpu.readReg64 Reg.x9 = BitVec.ofNat 64 shmSlotIdx →
      s193.cpu.readReg64 Reg.x0 = shmBase + BitVec.ofNat 64 (shmSlotIdx * P.L.shmLayout.slotStride) →
      VaneServerStepReachesTrace target done s193 tr := by
    intro s193 hinv193 hpc193 hmem193 hos193 hdev193 hx15_193 hx9_193 hx0_193
    refine sp_ldr64 193 .x10 .x19 0x88#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 17)) (BitVec.ofNat 64 P.L.shmLayout.outOffset)
      hinv193.running hpc193 hinv193.memOk.codeLoaded (by rw [hinv193.x19_eq]; unfold CFG_VADDR; decide)
      (by rw [hmem193]; exact hcfg17.2) (by rw [hmem193]; exact hcfg17.1) ?_
    refine sp_addRegLsl 194 .x0 .x0 .x10 0 (shmBase + BitVec.ofNat 64 (shmSlotIdx * P.L.shmLayout.slotStride + P.L.shmLayout.outOffset))
      hinv193.running rfl hinv193.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hx0_193, bv64_add_add_ofNat]) ?_
    refine sp_ldr64 195 .x1 .x19 0x38#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 7)) (spBssAddr P.L P.L.outBaseBssOff)
      hinv193.running rfl hinv193.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hinv193.x19_eq]; unfold CFG_VADDR; decide)
      (by simpa [hmem193] using hcfg7.2) (by simpa [hmem193, spBssAddr] using hcfg7.1) ?_
    refine sp_ldr64 196 .x2 .x19 0x40#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 8)) (BitVec.ofNat 64 P.L.totalOutputBytes)
      hinv193.running rfl hinv193.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hinv193.x19_eq]; unfold CFG_VADDR; decide)
      (by simpa [hmem193] using hcfg8.2) (by simpa [hmem193] using hcfg8.1) ?_
    refine sp_bl 197 263 0x108#64 hinv193.running rfl hinv193.memOk.codeLoaded ?_
    apply srv_with_state; intro sPre hsPre
    have hPre_inv : SpatialExecInv P ctx sPre loaded shmBase :=
      spatialExecInv_of_unchanged hinv193 (by rw [hsPre]; exact hinv193.running) (by rw [hsPre]; rfl) (by rw [hsPre]; rfl)
        (by rw [hsPre]) fun r hr => by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hsPre, readReg64_writeReg64_gpr]
    have hPre_mem : sPre.cpu.mem = s.cpu.mem := by rw [hsPre]; exact hmem193
    let q := P.L.totalOutputBytes / 8; have hqEq : 8 * q = P.L.totalOutputBytes := by omega
    have hBssAdd : ∀ off : Nat, spBssAddr P.L 0 + BitVec.ofNat 64 off = spBssAddr P.L off := fun off => by
      rw [spBssAddr_add, Nat.zero_add]
    rcases sp_bss_shm_region_facts hPre_inv with ⟨hva1, hva2, hr1, hw1, hr2, hw2, hdisj⟩
    refine fn_memcpy8_pingpong_out (pcBase := 263) (scratch := 3#5) (retPc := pcAt 198)
      (bssBase := spBssAddr P.L 0) (shmBase := shmBase) (bssLen := P.L.seg1MemSz) (shmLen := P.L.shmLayout.totalSize)
      (slotStride := P.L.shmLayout.slotStride) (srcOff := P.L.outBaseBssOff) (outOff := P.L.shmLayout.outOffset)
      (slotIdx := shmSlotIdx) (q := q)
      hva1 hva2 hr1 hw1 hr2 hw2 hdisj hslot hTwoSlotsFit (by omega) (by omega)
      hPre_inv.running (by rw [hsPre]; rfl) (spCodeLoaded_fnMemcpy8Fetches hPre_inv.memOk.codeLoaded)
      (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre, hBssAdd]; simp [readReg64_writeReg64_gpr])
      (by rw [hsPre, hqEq]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
      fun s' hrun' hpc' hfr' hos' hdev' hreg' hBssSame hOutBytes hOtherBytes => ?_
    have hBssSame' : ∀ off < P.L.seg1MemSz, s'.cpu.mem.read8 (spBssAddr P.L off) = s.cpu.mem.read8 (spBssAddr P.L off) := fun off hoff => by
      have h1 := hBssSame off hoff; rwa [hBssAdd off, hPre_mem] at h1
    have hLoadedLe := hinv.loadedLe
    have hInv' : SpatialExecInv P ctx s' loaded shmBase :=
      spExecInv_of_copy8 hPre_inv hrun' hfr' hos' hdev' hreg' fun k hk => by
        rw [← hinv.slotFdsMem k hk]; apply read64_eq_of_read8; intro b hb
        rw [spBssAddr_add]; exact hBssSame' (P.L.slotFdsBssOff + 8 * k + b) (by omega)
    have hOutSlice : readShmSlice s' P.L.shmLayout shmSlotIdx P.L.shmLayout.outOffset P.L.totalOutputBytes =
        some (s.cpu.mem.readBytes (spBssAddr P.L P.L.outBaseBssOff) P.L.totalOutputBytes) := by
      rw [sp_readShmSlice_mapped hInv' (by omega) (by omega)]; congr 1; rwa [hqEq, hBssAdd, hPre_mem] at hOutBytes
    have hOtherSlots : otherShmSlotsUnchanged s s' P.L.shmLayout shmSlotIdx := by
      intro j hj hne; have hjEq : j = 1 - shmSlotIdx := by omega
      rw [sp_readShmSlice_mapped hInv' hj (by omega), sp_readShmSlice_mapped hinv hj (by omega), Nat.add_zero, hjEq]
      congr 1; rwa [hPre_mem] at hOtherBytes
    exact hcont s' hInv' hpc'
      ((hreg' 15#5 (by decide) (by decide) (by decide) (by decide)).trans (by rw [hsPre]; simp [readReg64_writeReg64_gpr, hx15_193]))
      ((hreg' 9#5 (by decide) (by decide) (by decide) (by decide)).trans (by rw [hsPre]; simp [readReg64_writeReg64_gpr, hx9_193]))
      (hos'.trans (by rw [hsPre]; exact hos193)) (hdev'.trans (by rw [hsPre]; exact hdev193))
      hBssSame' hOutSlice hOtherSlots
  rcases (show shmSlotIdx = 0 ∨ shmSlotIdx = 1 by omega) with rfl | rfl
  · refine sp_cbz_true 190 193 .x9 0xc#64 hinv.running rfl hinv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hSlotZE]) ?_
    apply srv_with_state; intro s193 hs193
    exact hFrom193 s193
      (spatialExecInv_of_unchanged hinv (by rw [hs193]; exact hinv.running) (by rw [hs193]; rfl) (by rw [hs193]; rfl)
        (by rw [hs193]) fun r hr => by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hs193, readReg64_writeReg64_gpr])
      (by rw [hs193]; rfl) (by rw [hs193]; rfl) (by rw [hs193]; rfl) (by rw [hs193])
      (by rw [hs193]; simp [readReg64_writeReg64_gpr]) (by rw [hs193]; simp [readReg64_writeReg64_gpr, hSlotZE])
      (by rw [hs193]; simp [readReg64_writeReg64_gpr])
  · refine sp_cbz_false 190 .x9 0xc#64 hinv.running rfl hinv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hSlotZE]) ?_
    refine sp_ldr64 191 .x10 .x19 0x80#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 16)) (BitVec.ofNat 64 P.L.shmLayout.slotStride)
      hinv.running rfl hinv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hinv.x19_eq]; unfold CFG_VADDR; decide)
      hcfg16.2 hcfg16.1 ?_
    refine sp_addRegLsl 192 .x0 .x0 .x10 0 (shmBase + BitVec.ofNat 64 P.L.shmLayout.slotStride)
      hinv.running rfl hinv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr]) ?_
    apply srv_with_state; intro s193 hs193
    exact hFrom193 s193
      (spatialExecInv_of_unchanged hinv (by rw [hs193]; exact hinv.running) (by rw [hs193]; rfl) (by rw [hs193]; rfl)
        (by rw [hs193]) fun r hr => by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hs193, readReg64_writeReg64_gpr])
      (by rw [hs193]; rfl) (by rw [hs193]; rfl) (by rw [hs193]; rfl) (by rw [hs193])
      (by rw [hs193]; simp [readReg64_writeReg64_gpr]) (by rw [hs193]; simp [readReg64_writeReg64_gpr, hSlotZE])
      (by rw [hs193]; simp [readReg64_writeReg64_gpr])

end Vane.Proofs.Elf.SpatialServerGuard
