module


import all Vane.Proofs.Elf.LlmStepRules
public import Vane.Proofs.Elf.LlmInv
import Vane.Proofs.Elf.LlmSurfaceBridge
import Vane.Proofs.Elf.ServerLoadLoop
import Vane.Proofs.Elf.ServerResp
import Vane.Proofs.Elf.LlmDecodeCoreHelpers
import Vane.Proofs.Elf.LlmLeafLoopsIo

public section

/-!
# Persistent LLM `VaneServer` Request Helpers (`Vane.Proofs.Elf.LlmRequestHelpers`)

Shared helpers for the persistent LLM request loop:
1. Trace-prefix monotonicity & effect-count algebra.
2. Wire-encoding readback helpers (request decode & response encode).
3. Shared I/O helpers: `llm_read_reqBuf_full`, `llm_read_hdr_from_96`,
   `llm_send_resp_and_loop`, `llm_send_err_resp`.
-/

namespace Vane.Proofs.Elf.LlmRequest

open AsmCore
open AsmCore.Process
open Arm64
open Vane.Hwx
open Vane.Verify
open Vane.Sections
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Elf
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerLoader
open Vane.Proofs.Elf.ServerLoadLoop
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmLayout
open Vane.Proofs.Elf.LlmLoader
open Vane.Proofs.Elf.LlmPlan
open Vane.Proofs.Elf.LlmLeafLoops
open Vane.Proofs.Elf.LlmHostPack
open Vane.Proofs.Elf.LlmInv
open Vane.Proofs.Elf.LlmDecodeCore
open Vane.Proofs.Elf.LlmSurfaceBridge


-- ============================================================================
-- 1. Trace-Prefix Monotonicity & Effect-Count Algebra
-- ============================================================================

theorem srv_reaches_with_prefix {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect}
    (h : VaneServerStepReachesTrace target (fun s' tr' => (∃ extra, tr' = tr ++ extra) → done s' tr') s tr) :
    VaneServerStepReachesTrace target done s tr := by
  have aux : ∀ {s0 : VaneState} {tr0 : List VaneEffect} {P : VaneState → List VaneEffect → Prop},
      VaneServerStepReachesTrace target P s0 tr0 →
      VaneServerStepReachesTrace target (fun s' tr' => P s' tr' ∧ ∃ extra, tr' = tr0 ++ extra) s0 tr0 := by
    intro s0 tr0 P h0
    induction h0 with
    | here hd => exact .here ⟨hd, [], by simp⟩
    | step hrun hprog _ ih =>
      exact .step hrun hprog fun s' effs hst =>
        srv_reaches_mono (ih s' effs hst) fun sf trf ⟨hp, ex, htr⟩ =>
          ⟨hp, effs ++ ex, by rw [htr, List.append_assoc]⟩
  exact srv_reaches_mono (aux h) fun _ _ ⟨hf, hex⟩ => hf hex

theorem trace_drop_counts {tr0 tr1 : List VaneEffect} {n : Nat}
    (hPref : ∃ extra, tr1 = tr0 ++ extra)
    (hLd : aneLoadCount tr1 = aneLoadCount tr0)
    (hEx : accelExecCount tr1 = accelExecCount tr0 + n) :
    aneLoadCount (tr1.drop tr0.length) = 0 ∧ accelExecCount (tr1.drop tr0.length) = n := by
  rcases hPref with ⟨extra, rfl⟩
  rw [List.drop_left]
  rw [aneLoadCount_append] at hLd
  rw [accelExecCount_append] at hEx
  exact ⟨by omega, by omega⟩

-- ============================================================================
-- 2. Wire-Encoding Readback Helpers (Request Decode & Response Encode)
-- ============================================================================

theorem readBytes_split_left {m : Arm64.Memory} {addr : BitVec 64} {a b : Nat}
    {xs ys : List (BitVec 8)}
    (hxs : xs.length = a) (h : m.readBytes addr (a + b) = xs ++ ys) :
    m.readBytes addr a = xs ∧ m.readBytes (addr + BitVec.ofNat 64 a) b = ys := by
  rw [readBytes_add] at h
  have h1 : m.readBytes addr a = xs := by
    have ht := congrArg (List.take a) h
    rw [List.take_left' (readBytes_len m addr a), List.take_left' hxs] at ht; exact ht
  have h2 : m.readBytes (addr + BitVec.ofNat 64 a) b = ys := by
    have hd := congrArg (List.drop a) h
    rw [List.drop_left' (readBytes_len m addr a), List.drop_left' hxs] at hd; exact hd
  exact ⟨h1, h2⟩

theorem read32_of_readBytes_u32 {m : Arm64.Memory} {addr : BitVec 64} {v : UInt32}
    (h : m.readBytes addr 4 = encodeU32LE v) :
    m.read32 addr = v.toBitVec := by
  have hAt : ∀ k (hk : k < 4), m.read8 (addr + BitVec.ofNat 64 k) = (encodeU32LE v)[k]'(by simp [encodeU32LE]; omega) := fun k hk => by
    have hg := congrArg (fun l => l[k]?) h
    rw [List.getElem?_eq_getElem (by rw [readBytes_len]; exact hk),
        List.getElem?_eq_getElem (by simp [encodeU32LE]; exact hk), Option.some.injEq,
        readBytes_getElem m addr 4 k hk] at hg
    exact hg
  unfold Mem.read32
  rw [hAt 0 (by decide), hAt 1 (by decide), hAt 2 (by decide), hAt 3 (by decide)]
  unfold encodeU32LE; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_ofNat, Nat.testBit_and, Nat.testBit_shiftRight]
  have hmask : ∀ j < 8, (0xff : Nat).testBit j = true := fun j hj => by
    match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
  by_cases h1 : i < 8
  · simp [h1, hmask i h1, BitVec.getLsbD]
  · by_cases h2 : i < 16
    · simp [h1, show i - 8 < 8 by omega, hmask (i - 8) (by omega), show 8 + (i - 8) = i by omega, BitVec.getLsbD]
    · by_cases h3 : i < 24
      · simp [h1, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega,
          hmask (i - 8 - 8) (by omega), show 16 + (i - 8 - 8) = i by omega, BitVec.getLsbD]
      · simp [h1, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
          show i - 8 - 8 - 8 < 8 by omega, hmask (i - 8 - 8 - 8) (by omega),
          show 24 + (i - 8 - 8 - 8) = i by omega, BitVec.getLsbD]

private theorem read64_of_readBytes_u64 {m : Arm64.Memory} {addr : BitVec 64} {v : UInt64}
    (h : m.readBytes addr 8 = encodeU64LE v) :
    m.read64 addr = v.toBitVec :=
  Vane.Proofs.Elf.ServerResp.read64_of_encodeU64LE h

private theorem readBytes_header_decode {m : Arm64.Memory} {addr : BitVec 64} {hdr : VanePacketHeader}
    (h : m.readBytes addr 16 = encodePacketHeader hdr) :
    m.read32 addr = hdr.tag.toBitVec ∧ m.read64 (addr + 8#64) = hdr.reqId.toBitVec := by
  unfold encodePacketHeader at h
  rw [List.append_assoc] at h
  obtain ⟨hTag, hRest⟩ := readBytes_split_left (a := 4) (b := 12) (by simp [encodeU32LE]) h
  obtain ⟨_, hReqId⟩ := readBytes_split_left (a := 4) (b := 8) (by simp [encodeU32LE]) hRest
  rw [bv64_add_ofNat_eq] at hReqId
  exact ⟨read32_of_readBytes_u32 hTag, read64_of_readBytes_u64 hReqId⟩

theorem readBytes_u32List_decode {m : Arm64.Memory} {addr : BitVec 64} (xs : List UInt32)
    (h : m.readBytes addr (4 * xs.length) = xs.flatMap encodeU32LE) :
    ∀ i (hi : i < xs.length), m.read32 (addr + BitVec.ofNat 64 (4 * i)) = (xs[i]'hi).toBitVec := by
  induction xs generalizing addr with
  | nil => intro i hi; simp at hi
  | cons x rest ih =>
    rw [List.flatMap_cons] at h
    have hLen : 4 * (x :: rest).length = 4 + 4 * rest.length := by simp; omega
    rw [hLen] at h
    obtain ⟨hHead, hTail⟩ := readBytes_split_left (a := 4) (b := 4 * rest.length) (by simp [encodeU32LE]) h
    intro i hi
    cases i with
    | zero => simpa using read32_of_readBytes_u32 hHead
    | succ k =>
      have hk := ih (addr := addr + BitVec.ofNat 64 4) hTail k (by simpa using hi)
      rw [bv64_add_ofNat_eq] at hk
      simpa [show 4 + 4 * k = 4 * (k + 1) by omega] using hk

private theorem encodeDecodeBatchItem_len (it : DecodeBatchItem) :
    (encodeDecodeBatchItem it).length = 16 := by
  simp [encodeDecodeBatchItem, encodeU32LE]

theorem flatMap_encodeDecodeBatchItem_len (items : List DecodeBatchItem) :
    (items.flatMap encodeDecodeBatchItem).length = 16 * items.length := by
  induction items with
  | nil => rfl
  | cons it rest ih =>
    rw [List.flatMap_cons, List.length_append, encodeDecodeBatchItem_len, ih]; simp; omega

theorem flatMap_encodeU32LE_len (xs : List UInt32) :
    (xs.flatMap encodeU32LE).length = 4 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [List.flatMap_cons, List.length_append, ih]; simp [encodeU32LE]; omega

theorem readBytes_decodeItems_decode {m : Arm64.Memory} {addr : BitVec 64} (items : List DecodeBatchItem)
    (h : m.readBytes addr (16 * items.length) = items.flatMap encodeDecodeBatchItem) :
    ∀ i (hi : i < items.length),
      m.read32 (addr + BitVec.ofNat 64 (16 * i)) = (items[i]'hi).kvSlot.toBitVec ∧
      m.read32 (addr + BitVec.ofNat 64 (16 * i + 4)) = (items[i]'hi).pos.toBitVec ∧
      m.read32 (addr + BitVec.ofNat 64 (16 * i + 8)) = (items[i]'hi).token.toBitVec ∧
      m.read32 (addr + BitVec.ofNat 64 (16 * i + 12)) = (items[i]'hi).flags.toBitVec := by
  induction items generalizing addr with
  | nil => intro i hi; simp at hi
  | cons it rest ih =>
    rw [List.flatMap_cons] at h
    have hLen : 16 * (it :: rest).length = 16 + 16 * rest.length := by simp; omega
    rw [hLen] at h
    obtain ⟨hHead, hTail⟩ := readBytes_split_left (a := 16) (b := 16 * rest.length) (encodeDecodeBatchItem_len it) h
    intro i hi
    cases i with
    | zero =>
      unfold encodeDecodeBatchItem at hHead
      simp only [List.append_assoc] at hHead
      obtain ⟨h0, r1⟩ := readBytes_split_left (a := 4) (b := 12) (by simp [encodeU32LE]) hHead
      obtain ⟨h4, r2⟩ := readBytes_split_left (a := 4) (b := 8) (by simp [encodeU32LE]) r1
      obtain ⟨h8, h12⟩ := readBytes_split_left (a := 4) (b := 4) (by simp [encodeU32LE]) r2
      rw [bv64_add_ofNat_eq] at h8 h12
      rw [bv64_add_ofNat_eq] at h12
      exact ⟨by simpa using read32_of_readBytes_u32 h0,
             by simpa using read32_of_readBytes_u32 h4,
             by simpa using read32_of_readBytes_u32 h8,
             by simpa using read32_of_readBytes_u32 h12⟩
    | succ k =>
      have hk := ih (addr := addr + BitVec.ofNat 64 16) hTail k (by simpa using hi)
      simp only [bv64_add_ofNat_eq] at hk
      exact ⟨by simpa [show 16 + 16 * k = 16 * (k + 1) by omega] using hk.1,
             by simpa [show 16 + (16 * k + 4) = 16 * (k + 1) + 4 by omega] using hk.2.1,
             by simpa [show 16 + (16 * k + 8) = 16 * (k + 1) + 8 by omega] using hk.2.2.1,
             by simpa [show 16 + (16 * k + 12) = 16 * (k + 1) + 12 by omega] using hk.2.2.2⟩

theorem readBytes_20b_resp_eq {m : Arm64.Memory} {respBuf : BitVec 64}
    {tag val : UInt32} {reqId : UInt64}
    (h0 : m.read32 respBuf = tag.toBitVec)
    (h4 : m.read32 (respBuf + 4#64) = 0#32)
    (h8 : m.read64 (respBuf + 8#64) = reqId.toBitVec)
    (h16 : m.read32 (respBuf + 16#64) = val.toBitVec) :
    m.readBytes respBuf 20 = encodePacketHeader { tag := tag, reqId := reqId } ++ encodeU32LE val := by
  unfold encodePacketHeader
  have h20 : (20 : Nat) = 4 + (4 + (8 + 4)) := rfl
  rw [h20, readBytes_add, readBytes_add, readBytes_add]
  simp only [List.append_assoc]
  rw [readBytes4_eq_encodeU32LE m respBuf tag h0,
      readBytes4_eq_encodeU32LE m (respBuf + BitVec.ofNat 64 4) 0 h4,
      bv64_add_ofNat_eq,
      readBytes8_eq_encodeU64LE m (respBuf + BitVec.ofNat 64 (4 + 4)) reqId h8,
      bv64_add_ofNat_eq,
      readBytes4_eq_encodeU32LE m (respBuf + BitVec.ofNat 64 (4 + 4 + 8)) val h16]

-- ============================================================================
-- 3. Shared I/O Helpers: `llm_read_reqBuf_full`, `llm_read_hdr_from_96`,
--    `llm_send_resp_and_loop`, `llm_send_err_resp`
-- ============================================================================

theorem llmExecInv_of_read_reqBuf {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {σ : LlmServerState} {s s' : VaneState}
    {wBase shmBase : BitVec 64} {off len : Nat}
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hFit : off + len ≤ P.L.bssBounds.reqBufBytes)
    (hrun' : s'.cpu.status = .Running)
    (hf : MemFramePreserved s.cpu.mem s'.cpu.mem)
    (hOut : ∀ a, (∀ j < len, a ≠ llmBssAddr P.L (P.L.bundle.bss.reqBufOff + off) + BitVec.ofNat 64 j) →
      s'.cpu.mem.read8 a = s.cpu.mem.read8 a)
    (hQueue : s'.cpu.os.fs.stdinQueue = s.cpu.os.fs.stdinQueue)
    (hStdio : s'.cpu.os.fs.stdioClosed = s.cpu.os.fs.stdioClosed)
    (hFd0 : ∃ d0', s'.cpu.os.fs.fds 0#64 = some d0' ∧ d0'.kind = .stdio ∧ d0'.accMode.canRead = true)
    (hFdsOther : ∀ fd : BitVec 64, fd ≠ 0#64 → s'.cpu.os.fs.fds fd = s.cpu.os.fs.fds fd)
    (hane : s'.dev.ane = s.dev.ane)
    (hregs : ∀ r : BitVec 5,
      r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
      s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) :
    LlmExecInv P ctx σ s' P.L.bundle.numProgs wBase shmBase ∧ shmUnchanged s s' := by
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have hSlotPosGe := P.L.bssBounds.slotPos_ge
  have hOutBss : ∀ a, (∀ k < P.L.bssBounds.reqBufBytes, a ≠ llmBssAddr P.L (P.L.bundle.bss.reqBufOff + k)) →
      s'.cpu.mem.read8 a = s.cpu.mem.read8 a := fun a ha =>
    hOut a fun j hj => by rw [llmBssAddr_add, Nat.add_assoc]; exact ha (off + j) (by omega)
  have hinv' : LlmExecInv P ctx σ s' P.L.bundle.numProgs wBase shmBase := {
    running := hrun'
    memOk := llmMemOk_of_frame hinv.memOk hf
    wtMapped := weightsMappedOk_of_frame hinv.wtMapped hf
    wtState := by rw [hane]; exact hinv.wtState
    shmMapped := llmShmMappedOk_of_frame hinv.shmMapped hf
    shmState := by rw [hane]; exact hinv.shmState
    loadedLe := hinv.loadedLe
    x19_eq := by rw [hregs 19#5 (by simp), hinv.x19_eq]
    x20_eq := by rw [hregs 20#5 (by simp), hinv.x20_eq]
    x21_eq := by rw [hregs 21#5 (by simp), hinv.x21_eq]
    x22_eq := by rw [hregs 22#5 (by simp), hinv.x22_eq]
    x23_eq := by rw [hregs 23#5 (by simp), hinv.x23_eq]
    x28_eq := by rw [hregs 28#5 (by simp), hinv.x28_eq]
    stdioClosed0 := by rw [hStdio, hinv.stdioClosed0]
    stdinQueueNil := by rw [hQueue, hinv.stdinQueueNil]
    fd0 := hFd0
    fd1 := by rw [hFdsOther 1#64 (by decide)]; exact hinv.fd1
    fd3 := by rw [hFdsOther 3#64 (by decide)]; exact hinv.fd3
    fd4 := by rw [hFdsOther 4#64 (by decide)]; exact hinv.fd4
    aneOpen := fun j hj => by
      have hne0 : BitVec.ofNat 64 (5 + j) ≠ 0#64 := by
        have hMaxP : P.L.bundle.numProgs ≤ LLM_MAX_PROGRAM_SLOTS := P.L.numProgs_eq ▸ P.L.numProgs_le
        have hMV : LLM_MAX_PROGRAM_SLOTS = 1019 := rfl
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; simp at this
      unfold isAneFd; rw [hFdsOther _ hne0]; exact hinv.aneOpen j hj
    fdsFree := fun n h1 h2 => by
      have hne0 : BitVec.ofNat 64 n ≠ 0#64 := by
        have hMO : AsmCore.FsState.maxOpenFds = 1024 := rfl
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
      rw [hFdsOther _ hne0]; exact hinv.fdsFree n h1 h2
    slotFdsMem := fun j hj => by
      rw [← hinv.slotFdsMem j hj]
      refine read64_eq_of_read8 fun k hk => ?_
      rw [llmBssAddr_add]; exact hOutBss _ fun m hm => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)
    aneSlots := by rw [hane]; exact hinv.aneSlots
    dmabufsNone := by rw [hane]; exact hinv.dmabufsNone
    fencesNone := by rw [hane]; exact hinv.fencesNone
    deviceFaultNone := by rw [hane]; exact hinv.deviceFaultNone
    loadsTotalEq := by rw [hane]; exact hinv.loadsTotalEq
    slotsSize := hinv.slotsSize
    slotsMatch := fun slotIdx hs => by
      have hSlotFit := llmBss_kvSlot_fit P.L hs
      exact llmSlotMatchesMem_of_eq (hinv.slotsMatch slotIdx hs)
        (fun k hk => hOutBss _ fun m hm => (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm)
        (fun o ho => hOutBss _ fun m hm => (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm)
  }
  refine ⟨hinv', llmShmUnchanged_of_readBytes hinv hinv' fun shmOff hShmOff => ?_⟩
  exact hOutBss _ fun m hm => (llmBss_addr_ne_shm hinv.shmMapped (by omega) hShmOff).symm

/-- Read 16-byte `VanePacketHeader` at `req_loop` (`pcAt 96..103`). -/
theorem llm_read_hdr_from_96 {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {σ : LlmServerState} {s : VaneState} {tr : List VaneEffect}
    {wBase shmBase : BitVec 64} {hdr : VanePacketHeader} {rest : List (BitVec 8)}
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hpc : s.cpu.pc = pcAt 96)
    (hDrop : s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = encodePacketHeader hdr ++ rest)
    (hcont : ∀ s1,
      LlmExecInv P ctx σ s1 P.L.bundle.numProgs wBase shmBase →
      s1.cpu.pc = pcAt 103 →
      s1.cpu.mem.read32 (llmBssAddr P.L P.L.bundle.bss.reqBufOff) = hdr.tag.toBitVec →
      s1.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) = hdr.reqId.toBitVec →
      s1.cpu.os.fs.stdin.drop s1.cpu.os.fs.stdinPos = rest →
      s1.dev.ane = s.dev.ane →
      shmUnchanged s s1 →
      (∃ ev, s1.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
      VaneServerStepReachesTrace .h17 done s1 tr) :
    VaneServerStepReachesTrace .h17 done s tr := by
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl; have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hReqGe := P.L.bssBounds.reqBuf_ge_decode
  have hmem := hinv.memOk; have hcode := hmem.codeLoaded
  have hCfg6 := llmCfg_bss_at hmem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  rcases hinv.fd0 with ⟨d0, hfd0, hdk0, hdr0⟩
  refine ls_ldr64 96 .x0 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
    (llmBssAddr P.L P.L.bundle.bss.reqBufOff) hinv.running hpc hcode (by rw [hinv.x19_eq]) hCfg6.1 hCfg6.2.1 ?_
  refine ls_movz 97 .x1 16#16 0 16#64 (by simp [hinv.running]) rfl hcode ?_
  refine ls_movz 98 .x2 1#16 0 1#64 (by simp [hinv.running]) rfl hcode ?_
  refine ls_bl 99 541 0x6e8#64 (by simp [hinv.running]) rfl hcode ?_
  apply srv_with_state; intro s0 hs0
  have h0_mem : s0.cpu.mem = s.cpu.mem := by rw [hs0]; rfl
  have h0_os : s0.cpu.os = s.cpu.os := by rw [hs0]; rfl
  have h0_dev : s0.dev = s.dev := by rw [hs0]
  have hva : (llmBssAddr P.L P.L.bundle.bss.reqBufOff).toNat + 16 ≤ USER_VA_LIMIT := by
    unfold llmBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  refine fn_read_exact_full (dst := llmBssAddr P.L P.L.bundle.bss.reqBufOff) (retPc := pcAt 100)
    (allowClean := 1#64) (len := 16) (chunk := encodePacketHeader hdr) (rest := rest) (d0 := d0)
    hva (by simp [encodePacketHeader, encodeU32LE, encodeU64LE])
    (by rw [hs0]; simp [hinv.running]) (by rw [hs0]; rfl) (h0_mem ▸ hcode)
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [h0_mem]; exact llmBss_canWrite hmem (by omega))
    (by rw [h0_os]; exact hfd0) hdk0 hdr0 (by rw [h0_os]; exact hDrop) ?_
  intro s1 h1r h1pc h1x0 hf1' h1Bytes h1Out' h1Drop h1Q h1SC h1Fd0 h1Fds h1Ane h1Tr h1Reg
  have hf1 : MemFramePreserved s.cpu.mem s1.cpu.mem := h0_mem ▸ hf1'
  have h1mem := llmMemOk_of_frame hmem hf1
  have h1code := h1mem.codeLoaded
  have h1Hdr := readBytes_header_decode h1Bytes
  have h1_inv_shm := llmExecInv_of_read_reqBuf (off := 0) (len := 16) hinv (by omega) h1r hf1
    (fun a ha => (h1Out' a (by simpa using ha)).trans (by rw [h0_mem]))
    (h1Q.trans (by rw [h0_os])) (h1SC.trans (by rw [h0_os])) h1Fd0
    (fun fd hfd => (h1Fds fd hfd).trans (by rw [h0_os]))
    (h1Ane.trans (by rw [h0_dev]))
    (fun r hr => by
      have hne : ∀ k < 15, r ≠ BitVec.ofNat 5 k := fun k hk heq => by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (have := congrArg BitVec.toNat heq; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega)
      rw [h1Reg r (hne 0 (by omega)) (hne 1 (by omega)) (hne 2 (by omega)) (hne 8 (by omega))
          (hne 9 (by omega)) (hne 10 (by omega)) (hne 11 (by omega)) (hne 12 (by omega)) (hne 14 (by omega)), hs0]
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readReg64_writeReg64_gpr])
  -- Steps 100..102: `cmp x0, #1; b.eq 505; cbnz x0, 507` (both false since `x0 = 0`)
  refine ls_cmpImm 100 .x0 1#12 false h1r h1pc h1code ?_
  refine ls_bCond_false 101 .EQ 0x650#64 (by simp [h1r]) rfl h1code
    (by simp only [setPC_pstate, setPState_pstate, h1x0, show BitVec.zeroExtend 64 1#12 = 1#64 from rfl]
        rw [(condHolds_after_cmp64 _ _).1]; decide) ?_
  refine ls_cbnz_false 102 .x0 0x654#64 (by simp [h1r]) rfl h1code (by simp [h1x0]) ?_
  refine hcont _ (llmExecInv_of_unchanged h1_inv_shm.1 (by simp [h1r]) rfl rfl rfl (fun _ _ => rfl))
    rfl h1Hdr.1 (by rw [← llmBssAddr_add]; exact h1Hdr.2) h1Drop (h1Ane.trans (by rw [h0_dev]))
    h1_inv_shm.2 (by rw [h0_os] at h1Tr; exact h1Tr)

/-- Common response writer (`pcAt 502..504 → 96`): calls `fn_write_exact` and loops back to `req_loop`. -/
theorem llm_send_resp_and_loop {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {σ : LlmServerState} {s : VaneState} {tr : List VaneEffect}
    {wBase shmBase : BitVec 64} {len : Nat}
    (hLenFit : len ≤ P.L.bssBounds.respBufBytes)
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hpc : s.cpu.pc = pcAt 502)
    (hx0 : s.cpu.readReg64 .x0 = llmBssAddr P.L P.L.bundle.bss.respBufOff)
    (hx1 : s.cpu.readReg64 .x1 = BitVec.ofNat 64 len)
    (hcont : ∀ s1,
      LlmExecInv P ctx σ s1 P.L.bundle.numProgs wBase shmBase →
      s1.cpu.pc = pcAt 96 →
      s1.cpu.mem = s.cpu.mem →
      s1.cpu.os.fs = s.cpu.os.fs →
      s1.dev.ane = s.dev.ane →
      (∃ ev, s1.cpu.os.trace = s.cpu.os.trace ++ ev ∧
        stdoutBytesOfTrace ev = s.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.respBufOff) len ∧
        stderrBytesOfTrace ev = []) →
      VaneServerStepReachesTrace .h17 done s1 tr) :
    VaneServerStepReachesTrace .h17 done s tr := by
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl; have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hmem := hinv.memOk; have hcode := hmem.codeLoaded
  rcases hinv.fd1 with ⟨d1, hfd1, hdk1, hdw1⟩
  have hopen1 : s.cpu.os.fs.isStdioClosed 1#64 = false := by
    unfold AsmCore.FsState.isStdioClosed; rw [hinv.stdioClosed0]; decide
  have hva : (llmBssAddr P.L P.L.bundle.bss.respBufOff).toNat + len ≤ USER_VA_LIMIT := by
    unfold llmBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  refine ls_bl 502 569 0x10c#64 hinv.running hpc hcode ?_
  apply srv_with_state; intro s0 hs0
  have h0_mem : s0.cpu.mem = s.cpu.mem := by rw [hs0]; rfl
  have h0_os : s0.cpu.os = s.cpu.os := by rw [hs0]; rfl
  have h0_dev : s0.dev = s.dev := by rw [hs0]
  refine fn_write_exact_spec (src := llmBssAddr P.L P.L.bundle.bss.respBufOff) (retPc := pcAt 503) (len := len) (d1 := d1)
    hva (by rw [hs0]; simp [hinv.running]) (by rw [hs0]; rfl) (h0_mem ▸ hcode)
    (by rw [hs0]; simp [readReg64_writeReg64_gpr, hx0])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr, hx1])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [h0_mem]; exact llmBss_canRead hmem (by omega))
    (by rw [h0_os]; exact hfd1) hdk1 hdw1 (by rw [h0_os]; exact hopen1) ?_
  intro s1 h1r h1pc h1x0 h1mem' h1fs' h1ane' h1tr' h1reg
  have h1mem : s1.cpu.mem = s.cpu.mem := h1mem'.trans h0_mem
  have h1fs : s1.cpu.os.fs = s.cpu.os.fs := h1fs'.trans (by rw [h0_os])
  have h1ane : s1.dev.ane = s.dev.ane := h1ane'.trans (by rw [h0_dev])
  have h1_inv : LlmExecInv P ctx σ s1 P.L.bundle.numProgs wBase shmBase :=
    llmExecInv_of_unchanged hinv h1r h1mem h1fs h1ane fun r hr => by
      have hne : ∀ k < 15, r ≠ BitVec.ofNat 5 k := fun k hk heq => by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (have := congrArg BitVec.toNat heq; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega)
      rw [h1reg r (hne 0 (by omega)) (hne 1 (by omega)) (hne 2 (by omega)) (hne 8 (by omega))
          (hne 9 (by omega)) (hne 10 (by omega)) (hne 14 (by omega)), hs0]
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readReg64_writeReg64_gpr]
  refine ls_cbnz_false 503 .x0 0x18#64 h1r h1pc (h1mem ▸ hcode) h1x0 ?_
  refine ls_b 504 96 0xfffffffffffff9a0#64 (by simp [h1r]) rfl (h1mem ▸ hcode) ?_
  refine hcont _ (llmExecInv_of_unchanged h1_inv (by simp [h1r]) rfl rfl rfl (fun _ _ => rfl))
    rfl h1mem h1fs h1ane (by rw [h0_os, h0_mem] at h1tr'; exact h1tr')

set_option maxHeartbeats 800000 in
/-- Common in-band `TAG_ERR` builder (`pcAt 492..501 → 502 → 96`). -/
theorem llm_send_err_from_492 {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {σ : LlmServerState} {s : VaneState} {tr : List VaneEffect}
    {wBase shmBase : BitVec 64} {reqId : UInt64} {errCode : UInt32}
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hpc : s.cpu.pc = pcAt 492)
    (hx11 : (s.cpu.readReg64 .x11).truncate 32 = errCode.toBitVec)
    (hReqId : s.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) = reqId.toBitVec)
    (hcont : ∀ s1,
      LlmExecInv P ctx σ s1 P.L.bundle.numProgs wBase shmBase →
      s1.cpu.pc = pcAt 96 →
      s1.cpu.os.fs = s.cpu.os.fs →
      s1.dev.ane = s.dev.ane →
      shmUnchanged s s1 →
      (∃ ev, s1.cpu.os.trace = s.cpu.os.trace ++ ev ∧
        stdoutBytesOfTrace ev = encodeErrResponse reqId errCode ∧
        stderrBytesOfTrace ev = []) →
      VaneServerStepReachesTrace .h17 done s1 tr) :
    VaneServerStepReachesTrace .h17 done s tr := by
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have hRespGe := P.L.bssBounds.respBuf_ge
  have hReqGe := P.L.bssBounds.reqBuf_ge_decode
  have hSlotPosGe := P.L.bssBounds.slotPos_ge
  have hmem := hinv.memOk; have hcode := hmem.codeLoaded
  have hCfg6 := llmCfg_bss_at hmem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg7 := llmCfg_bss_at hmem 7 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  let respBase := llmBssAddr P.L P.L.bundle.bss.respBufOff
  refine ls_ldr64 492 .x9 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
    (llmBssAddr P.L P.L.bundle.bss.reqBufOff) hinv.running hpc hcode (by rw [hinv.x19_eq]) hCfg6.1 hCfg6.2.1 ?_
  refine ls_ldr64 493 .x10 (.gpr 19#5) 0x38#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x38#64)
    respBase (by simp [hinv.running]) rfl hcode (by simp [readReg64_writeReg64_gpr, hinv.x19_eq]) hCfg7.1 hCfg7.2.1 ?_
  refine ls_movz 494 .x12 0xff#16 0 0xff#64 (by simp [hinv.running]) rfl hcode ?_
  have hcw0 : s.cpu.mem.canWrite respBase 4 = true := llmBss_canWrite hmem (by omega)
  refine ls_str32 495 .x12 .x10 0#64 respBase TAG_ERR.toBitVec (by simp [hinv.running]) rfl hcode
    (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr]; rfl) hcw0 ?_
  apply srv_with_state; intro sa hsa
  have ha_mem : sa.cpu.mem = s.cpu.mem.write32 respBase TAG_ERR.toBitVec := by rw [hsa]; rfl
  have ha_os : sa.cpu.os = s.cpu.os := by rw [hsa]; rfl
  have ha_dev : sa.dev = s.dev := by rw [hsa]
  have har : sa.cpu.status = .Running := by rw [hsa]; simp [hinv.running]
  have ha_x9 : sa.cpu.readReg64 .x9 = llmBssAddr P.L P.L.bundle.bss.reqBufOff := by rw [hsa]; simp [readReg64_writeReg64_gpr]
  have ha_x10 : sa.cpu.readReg64 .x10 = respBase := by rw [hsa]; simp [readReg64_writeReg64_gpr]
  have ha_x11 : (sa.cpu.readReg64 .x11).truncate 32 = errCode.toBitVec := by rw [hsa]; simp [readReg64_writeReg64_gpr, hx11]
  have ha_regs : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
      sa.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr => by
    rw [hsa]; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readReg64_writeReg64_gpr]
  have hfw1 := memFramePreserved_write32 TAG_ERR.toBitVec hcw0
  have hcw4 : (s.cpu.mem.write32 respBase TAG_ERR.toBitVec).canWrite (respBase + 4#64) 4 = true := by
    have h := hfw1.canWrite (llmBss_canWrite hmem (off := P.L.bundle.bss.respBufOff + 4) (len := 4) (by omega))
    rwa [show respBase + 4#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 4) by
      dsimp only [respBase]; rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, llmBssAddr_add]]
  refine ls_str32 496 .xzr .x10 4#64 (respBase + 4#64) 0#32 har (by rw [hsa]; rfl) (ha_mem ▸ hfw1.codeLoaded hcode)
    (by simp [ha_x10]) rfl (ha_mem ▸ hcw4) ?_
  apply srv_with_state; intro sb hsb
  have hb_mem : sb.cpu.mem = (s.cpu.mem.write32 respBase TAG_ERR.toBitVec).write32 (respBase + 4#64) 0#32 := by rw [hsb, ← ha_mem]; rfl
  have hb_os : sb.cpu.os = s.cpu.os := by rw [hsb]; exact ha_os
  have hb_dev : sb.dev = s.dev := by rw [hsb]; exact ha_dev
  have hbr : sb.cpu.status = .Running := by rw [hsb]; simp [har]
  have hb_x9 : sb.cpu.readReg64 .x9 = llmBssAddr P.L P.L.bundle.bss.reqBufOff := by rw [hsb]; exact ha_x9
  have hb_x10 : sb.cpu.readReg64 .x10 = respBase := by rw [hsb]; exact ha_x10
  have hb_x11 : (sb.cpu.readReg64 .x11).truncate 32 = errCode.toBitVec := by rw [hsb]; exact ha_x11
  have hb_regs : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
      sb.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr => by rw [hsb]; exact ha_regs r hr
  have hfw2 := hfw1.trans (memFramePreserved_write32 0#32 hcw4)
  have hReqId_w2 : ((s.cpu.mem.write32 respBase TAG_ERR.toBitVec).write32 (respBase + 4#64) 0#32).read64
      (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) = reqId.toBitVec := by
    rw [← hReqId]; refine read64_eq_of_read8 fun k hk => ?_
    have h4p : respBase + 4#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 4) := by
      dsimp only [respBase]; rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, llmBssAddr_add]
    rw [h4p, llmBssAddr_add,
        read8_write32_ne _ _ (fun j hj => by rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)),
        read8_write32_ne _ _ (fun j hj => by dsimp only [respBase]; rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))]
  refine ls_ldr64 497 .x12 .x9 8#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) reqId.toBitVec
    hbr (by rw [hsb]; rfl) (hb_mem ▸ hfw2.codeLoaded hcode) (by simp [hb_x9, llmBssAddr_add])
    (hb_mem ▸ hfw2.canRead (llmBss_canRead hmem (by omega))) (hb_mem ▸ hReqId_w2) ?_
  have hcw8 : ((s.cpu.mem.write32 respBase TAG_ERR.toBitVec).write32 (respBase + 4#64) 0#32).canWrite (respBase + 8#64) 8 = true := by
    have h := hfw2.canWrite (llmBss_canWrite hmem (off := P.L.bundle.bss.respBufOff + 8) (len := 8) (by omega))
    rwa [show respBase + 8#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 8) by
      dsimp only [respBase]; rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, llmBssAddr_add]]
  refine ls_str64 498 .x12 .x10 8#64 (respBase + 8#64) reqId.toBitVec
    (by simp [hbr]) rfl (hb_mem ▸ hfw2.codeLoaded hcode) (by simp [readReg64_writeReg64_gpr, hb_x10])
    (by simp [readReg64_writeReg64_gpr]) (hb_mem ▸ hcw8) ?_
  apply srv_with_state; intro sc hsc
  have hc_mem : sc.cpu.mem = ((s.cpu.mem.write32 respBase TAG_ERR.toBitVec).write32 (respBase + 4#64) 0#32).write64 (respBase + 8#64) reqId.toBitVec := by
    rw [hsc, ← hb_mem]; rfl
  have hc_os : sc.cpu.os = s.cpu.os := by rw [hsc]; exact hb_os
  have hc_dev : sc.dev = s.dev := by rw [hsc]; exact hb_dev
  have hcr : sc.cpu.status = .Running := by rw [hsc]; simp [hbr]
  have hc_x10 : sc.cpu.readReg64 .x10 = respBase := by rw [hsc]; simp [readReg64_writeReg64_gpr, hb_x10]
  have hc_x11 : (sc.cpu.readReg64 .x11).truncate 32 = errCode.toBitVec := by rw [hsc]; simp [readReg64_writeReg64_gpr, hb_x11]
  have hc_regs : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
      sc.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr => by
    rw [hsc]; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp [readReg64_writeReg64_gpr]; exact hb_regs _ (by simp)
  have hfw3 := hfw2.trans (memFramePreserved_write64 reqId.toBitVec hcw8)
  have hcw16 : (((s.cpu.mem.write32 respBase TAG_ERR.toBitVec).write32 (respBase + 4#64) 0#32).write64 (respBase + 8#64) reqId.toBitVec).canWrite (respBase + 16#64) 4 = true := by
    have h := hfw3.canWrite (llmBss_canWrite hmem (off := P.L.bundle.bss.respBufOff + 16) (len := 4) (by omega))
    rwa [show respBase + 16#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 16) by
      dsimp only [respBase]; rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, llmBssAddr_add]]
  refine ls_str32 499 .x11 .x10 16#64 (respBase + 16#64) errCode.toBitVec
    hcr (by rw [hsc]; rfl) (hc_mem ▸ hfw3.codeLoaded hcode) (by simp [hc_x10])
    (by simp [hc_x11]) (hc_mem ▸ hcw16) ?_
  have hfw4 := hfw3.trans (memFramePreserved_write32 errCode.toBitVec hcw16)
  refine ls_movReg 500 .x0 .x10 respBase (by simp [hcr]) rfl (hc_mem ▸ hfw4.codeLoaded hcode)
    (by simp [hc_x10]) ?_
  refine ls_movz 501 .x1 20#16 0 20#64 (by simp [hcr]) rfl (hc_mem ▸ hfw4.codeLoaded hcode) ?_
  apply srv_with_state; intro s0 hs0
  have h0_mem : s0.cpu.mem =
      ((((s.cpu.mem.write32 respBase TAG_ERR.toBitVec).write32 (respBase + 4#64) 0#32).write64
        (respBase + 8#64) reqId.toBitVec).write32 (respBase + 16#64) errCode.toBitVec) := by rw [hs0, ← hc_mem]; rfl
  have h0_unch : ∀ a, (∀ k < 20, a ≠ llmBssAddr P.L (P.L.bundle.bss.respBufOff + k)) →
      s0.cpu.mem.read8 a = s.cpu.mem.read8 a := fun a ha => by
    rw [h0_mem,
        read8_write32_ne _ _ (fun j hj => by dsimp only [respBase]; rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, llmBssAddr_add, llmBssAddr_add, Nat.add_assoc]; exact ha (16 + j) (by omega)),
        read8_write64_ne _ _ (fun j hj => by dsimp only [respBase]; rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, llmBssAddr_add, llmBssAddr_add, Nat.add_assoc]; exact ha (8 + j) (by omega)),
        read8_write32_ne _ _ (fun j hj => by dsimp only [respBase]; rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, llmBssAddr_add, llmBssAddr_add, Nat.add_assoc]; exact ha (4 + j) (by omega)),
        read8_write32_ne _ _ (fun j hj => by dsimp only [respBase]; rw [llmBssAddr_add]; exact ha j (by omega))]
  have h0_inv : LlmExecInv P ctx σ s0 P.L.bundle.numProgs wBase shmBase :=
    llmExecInv_of_frame hinv (by rw [hs0]; simp [hcr]) (h0_mem ▸ hfw4)
      (by rw [hs0]; exact congrArg (·.fs) hc_os)
      (by rw [hs0]; exact congrArg VaneDeviceState.ane hc_dev)
      (fun r hr => by
        rw [hs0]; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
          · simp [readReg64_writeReg64_gpr]; exact hc_regs _ (by simp))
      (fun j hj => by
        rw [← hinv.slotFdsMem j hj]; refine read64_eq_of_read8 fun k hk => ?_
        rw [llmBssAddr_add]; exact h0_unch _ fun m hm => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      hinv.slotsSize
      (fun slotIdx hs => by
        have hSlotMul := llmBss_kvSlot_fit P.L hs
        exact llmSlotMatchesMem_of_eq (hinv.slotsMatch slotIdx hs)
          (fun k hk => h0_unch _ fun m hm => (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm)
          (fun o ho => h0_unch _ fun m hm => (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm))
  have h0_bytes : s0.cpu.mem.readBytes respBase 20 = encodeErrResponse reqId errCode := by
    unfold encodeErrResponse encodeVaneResponse
    refine readBytes_20b_resp_eq ?_ ?_ ?_ ?_
    · rw [h0_mem]
      refine (read32_eq_of_read8 (m2 := s.cpu.mem.write32 respBase TAG_ERR.toBitVec) fun k hk => ?_).trans (read32_write32_self _ _ _)
      rw [read8_write32_ne _ _ (fun j hj => by dsimp only [respBase]; rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, llmBssAddr_add, llmBssAddr_add, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)),
          read8_write64_ne _ _ (fun j hj => by dsimp only [respBase]; rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, llmBssAddr_add, llmBssAddr_add, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)),
          read8_write32_ne _ _ (fun j hj => by dsimp only [respBase]; rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, llmBssAddr_add, llmBssAddr_add, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))]
    · rw [h0_mem]
      refine (read32_eq_of_read8 (m2 := (s.cpu.mem.write32 respBase TAG_ERR.toBitVec).write32 (respBase + 4#64) 0#32) fun k hk => ?_).trans (read32_write32_self _ _ _)
      rw [read8_write32_ne _ _ (fun j hj => by dsimp only [respBase]; rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, llmBssAddr_add, llmBssAddr_add, llmBssAddr_add, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)),
          read8_write64_ne _ _ (fun j hj => by dsimp only [respBase]; rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, llmBssAddr_add, llmBssAddr_add, llmBssAddr_add, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))]
    · rw [h0_mem]
      refine (read64_eq_of_read8 (m2 := ((s.cpu.mem.write32 respBase TAG_ERR.toBitVec).write32 (respBase + 4#64) 0#32).write64 (respBase + 8#64) reqId.toBitVec) fun k hk => ?_).trans (read64_write64_self _ _ _)
      exact read8_write32_ne _ _ (fun j hj => by dsimp only [respBase]; rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, llmBssAddr_add, llmBssAddr_add, llmBssAddr_add, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
    · rw [h0_mem, read32_write32_self]
  refine llm_send_resp_and_loop (len := 20) (by omega) h0_inv (by rw [hs0]; rfl)
    (by rw [hs0]; simp [readReg64_writeReg64_gpr]; rfl) (by rw [hs0]; simp [readReg64_writeReg64_gpr]) ?_
  intro s1 h1_inv h1pc h1mem h1fs h1ane ⟨ev, h1tr, h1out, h1err⟩
  refine hcont s1 h1_inv h1pc (h1fs.trans (by rw [hs0]; exact congrArg (·.fs) hc_os))
    (h1ane.trans (by rw [hs0]; exact congrArg VaneDeviceState.ane hc_dev))
    (llmShmUnchanged_of_readBytes hinv h1_inv fun shmOff hShmOff => by
      rw [h1mem]; exact h0_unch _ fun m hm => (llmBss_addr_ne_shm hinv.shmMapped (by omega) hShmOff).symm)
    ⟨ev, by rw [h1tr, hs0]; exact congrArg (· ++ ev) (congrArg (·.trace) hc_os), by rw [h0_bytes] at h1out; exact h1out, h1err⟩

theorem llm_send_err_bad_slot {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {σ : LlmServerState} {s : VaneState} {tr : List VaneEffect}
    {wBase shmBase : BitVec 64} {reqId : UInt64}
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hpc : s.cpu.pc = pcAt 489)
    (hReqId : s.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) = reqId.toBitVec)
    (hcont : ∀ s1,
      LlmExecInv P ctx σ s1 P.L.bundle.numProgs wBase shmBase →
      s1.cpu.pc = pcAt 96 →
      s1.cpu.os.fs = s.cpu.os.fs →
      s1.dev.ane = s.dev.ane →
      shmUnchanged s s1 →
      (∃ ev, s1.cpu.os.trace = s.cpu.os.trace ++ ev ∧
        stdoutBytesOfTrace ev = encodeErrResponse reqId ERR_BAD_SLOT ∧
        stderrBytesOfTrace ev = []) →
      VaneServerStepReachesTrace .h17 done s1 tr) :
    VaneServerStepReachesTrace .h17 done s tr := by
  refine ls_movz 489 .x11 3#16 0 3#64 hinv.running hpc hinv.memOk.codeLoaded ?_
  refine ls_b 490 492 0x8#64 (by simp [hinv.running]) rfl hinv.memOk.codeLoaded ?_
  refine llm_send_err_from_492 (errCode := ERR_BAD_SLOT)
    (llmExecInv_of_unchanged hinv (by simp [hinv.running]) rfl rfl rfl (fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readReg64_writeReg64_gpr]))
    rfl (by simp [readReg64_writeReg64_gpr]; rfl) hReqId ?_
  intro s1 h1_inv h1pc h1fs h1ane h1shm h1tr
  exact hcont s1 h1_inv h1pc h1fs h1ane h1shm h1tr

theorem llm_send_err_bad_pos {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {σ : LlmServerState} {s : VaneState} {tr : List VaneEffect}
    {wBase shmBase : BitVec 64} {reqId : UInt64}
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hpc : s.cpu.pc = pcAt 491)
    (hReqId : s.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) = reqId.toBitVec)
    (hcont : ∀ s1,
      LlmExecInv P ctx σ s1 P.L.bundle.numProgs wBase shmBase →
      s1.cpu.pc = pcAt 96 →
      s1.cpu.os.fs = s.cpu.os.fs →
      s1.dev.ane = s.dev.ane →
      shmUnchanged s s1 →
      (∃ ev, s1.cpu.os.trace = s.cpu.os.trace ++ ev ∧
        stdoutBytesOfTrace ev = encodeErrResponse reqId ERR_BAD_POS ∧
        stderrBytesOfTrace ev = []) →
      VaneServerStepReachesTrace .h17 done s1 tr) :
    VaneServerStepReachesTrace .h17 done s tr := by
  refine ls_movz 491 .x11 4#16 0 4#64 hinv.running hpc hinv.memOk.codeLoaded ?_
  refine llm_send_err_from_492 (errCode := ERR_BAD_POS)
    (llmExecInv_of_unchanged hinv (by simp [hinv.running]) rfl rfl rfl (fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readReg64_writeReg64_gpr]))
    rfl (by simp [readReg64_writeReg64_gpr]; rfl) hReqId ?_
  intro s1 h1_inv h1pc h1fs h1ane h1shm h1tr
  exact hcont s1 h1_inv h1pc h1fs h1ane h1shm h1tr

theorem llm_shmUnchanged_trans {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {σ0 σ1 σ2 : LlmServerState} {s0 s1 s2 : VaneState}
    {wBase shmBase : BitVec 64}
    (h0 : LlmExecInv P ctx σ0 s0 P.L.bundle.numProgs wBase shmBase)
    (h1 : LlmExecInv P ctx σ1 s1 P.L.bundle.numProgs wBase shmBase)
    (_h2 : LlmExecInv P ctx σ2 s2 P.L.bundle.numProgs wBase shmBase)
    (hu01 : shmUnchanged s0 s1) (hu12 : shmUnchanged s1 s2) :
    shmUnchanged s0 s2 := by
  rcases h0.shmState with ⟨shm0, hshm0, _, htot0, _, _, _, _, _⟩
  rcases h1.shmState with ⟨shm1, hshm1, _, htot1, _, _, _, _, _⟩
  unfold shmUnchanged at hu01 hu12 ⊢
  rw [hshm0] at hu01 ⊢; rw [hshm1] at hu12; dsimp only [] at hu01 hu12 ⊢
  rw [htot0] at hu01 ⊢; rw [htot1] at hu12
  exact hu12.trans hu01


end Vane.Proofs.Elf.LlmRequest
