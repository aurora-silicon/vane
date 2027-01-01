module


import all Vane.Proofs.Elf.Llm.StepRules
public import Vane.Proofs.Elf.Llm.Inv
import Vane.Proofs.Elf.Llm.SurfaceBridge
import Vane.Proofs.Elf.Server.LoadLoop
import Vane.Proofs.Elf.Server.Inv
import Vane.Proofs.Elf.Core.OnnxFramingComb
import Vane.Proofs.Elf.Core.VaneSep.StructPack
import Vane.Proofs.Elf.Llm.Decode.CoreHelpers
import Vane.Proofs.Elf.Llm.LeafLoops.Io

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
open Vane.Proofs.Elf.Decode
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
open Vane.Proofs.Elf.Core.VaneSep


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
  exact ⟨by have ht := congrArg (List.take a) h; rwa [List.take_left' (readBytes_len m addr a), List.take_left' hxs] at ht,
         by have hd := congrArg (List.drop a) h; rwa [List.drop_left' (readBytes_len m addr a), List.drop_left' hxs] at hd⟩

theorem read32_of_readBytes_u32 {m : Arm64.Memory} {addr : BitVec 64} {v : UInt32}
    (h : m.readBytes addr 4 = encodeU32LE v) :
    m.read32 addr = v.toBitVec :=
  Vane.Proofs.Elf.Core.OnnxFramingComb.read32_of_encodeU32LE h

private theorem readBytes_header_decode {m : Arm64.Memory} {addr : BitVec 64} {hdr : VanePacketHeader}
    (h : m.readBytes addr 16 = encodePacketHeader hdr) :
    m.read32 addr = hdr.tag.toBitVec ∧ m.read64 (addr + 8#64) = hdr.reqId.toBitVec :=
  Vane.Proofs.Elf.Core.OnnxFramingComb.readBytes16_parts h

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
    m.readBytes respBuf 20 = encodePacketHeader { tag := tag, reqId := reqId } ++ encodeU32LE val :=
  Vane.Proofs.Elf.Core.OnnxFramingComb.readBytes_20b_resp_eq h0 h4 h8 h16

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
  have hOrd := llmBss_chain_order P.L; have hSegLt := llmBss_seg1MemSz_lt64 P.L; have hSlotPosGe := P.L.bssBounds.slotPos_ge
  have hOutBss : ∀ a, (∀ k < P.L.bssBounds.reqBufBytes, a ≠ llmBssAddr P.L (P.L.bundle.bss.reqBufOff + k)) →
      s'.cpu.mem.read8 a = s.cpu.mem.read8 a := fun a ha =>
    hOut a fun j hj => by rw [llmBssAddr_add, Nat.add_assoc]; exact ha (off + j) (by omega)
  have hNe0 : ∀ n, 0 < n → n < 2 ^ 64 → BitVec.ofNat 64 n ≠ 0#64 := fun n h1 h2 heq => by
    have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2] at this; simp at this; omega
  have hinv' : LlmExecInv P ctx σ s' P.L.bundle.numProgs wBase shmBase := {
    running := hrun', memOk := llmMemOk_of_frame hinv.memOk hf
    wtMapped := weightsMappedOk_of_frame hinv.wtMapped hf, wtState := hane ▸ hinv.wtState
    shmMapped := llmShmMappedOk_of_frame hinv.shmMapped hf, shmState := hane ▸ hinv.shmState
    loadedLe := hinv.loadedLe
    x19_eq := by rw [hregs 19#5 (by simp), hinv.x19_eq]
    x20_eq := by rw [hregs 20#5 (by simp), hinv.x20_eq]
    x21_eq := by rw [hregs 21#5 (by simp), hinv.x21_eq]
    x22_eq := by rw [hregs 22#5 (by simp), hinv.x22_eq]
    x23_eq := by rw [hregs 23#5 (by simp), hinv.x23_eq]
    x28_eq := by rw [hregs 28#5 (by simp), hinv.x28_eq]
    stdioClosed0 := hStdio ▸ hinv.stdioClosed0, stdinQueueNil := hQueue ▸ hinv.stdinQueueNil
    fd0 := hFd0
    fd1 := by rw [hFdsOther 1#64 (by decide)]; exact hinv.fd1
    fd3 := by rw [hFdsOther 3#64 (by decide)]; exact hinv.fd3
    fd4 := by rw [hFdsOther 4#64 (by decide)]; exact hinv.fd4
    aneOpen := fun j hj => by
      have hMaxP : P.L.bundle.numProgs ≤ LLM_MAX_PROGRAM_SLOTS := P.L.numProgs_eq ▸ P.L.numProgs_le
      have hMV : LLM_MAX_PROGRAM_SLOTS = 1019 := rfl
      unfold isAneFd; rw [hFdsOther _ (hNe0 (5 + j) (by omega) (by omega))]; exact hinv.aneOpen j hj
    fdsFree := fun n h1 h2 => by
      have hMO : AsmCore.FsState.maxOpenFds = 1024 := rfl
      rw [hFdsOther _ (hNe0 n (by omega) (by omega))]; exact hinv.fdsFree n h1 h2
    slotFdsMem := fun j hj => by
      rw [← hinv.slotFdsMem j hj]
      exact read64_eq_of_read8 fun k hk => by
        rw [llmBssAddr_add]; exact hOutBss _ fun m hm => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)
    aneSlots := hane ▸ hinv.aneSlots, dmabufsNone := hane ▸ hinv.dmabufsNone
    fencesNone := hane ▸ hinv.fencesNone, deviceFaultNone := hane ▸ hinv.deviceFaultNone
    loadsTotalEq := hane ▸ hinv.loadsTotalEq, slotsSize := hinv.slotsSize
    slotsMatch := fun slotIdx hs => by
      have hSlotFit := llmBss_kvSlot_fit P.L hs
      exact llmSlotMatchesMem_of_eq (hinv.slotsMatch slotIdx hs)
        (fun k hk => hOutBss _ fun m hm => (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm)
        (fun o ho => hOutBss _ fun m hm => (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm)
  }
  exact ⟨hinv', llmShmUnchanged_of_readBytes hinv hinv' fun shmOff hShmOff =>
    hOutBss _ fun m hm => (llmBss_addr_ne_shm hinv.shmMapped (by omega) hShmOff).symm⟩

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

/-- Restore `LlmExecInv` and `shmUnchanged` across a memory update confined to `respBuf[0..n)`. -/
theorem llmExecInv_of_write_respBuf {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {σ : LlmServerState} {s s' : VaneState}
    {wBase shmBase : BitVec 64} {n : Nat}
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hFit : n ≤ P.L.bssBounds.respBufBytes)
    (hrun' : s'.cpu.status = .Running)
    (hf : MemFramePreserved s.cpu.mem s'.cpu.mem)
    (hOut : ∀ a, (∀ k < n, a ≠ llmBssAddr P.L (P.L.bundle.bss.respBufOff + k)) →
      s'.cpu.mem.read8 a = s.cpu.mem.read8 a)
    (hfs : s'.cpu.os.fs = s.cpu.os.fs)
    (hane : s'.dev.ane = s.dev.ane)
    (hregs : ∀ r : BitVec 5,
      r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
      s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) :
    LlmExecInv P ctx σ s' P.L.bundle.numProgs wBase shmBase ∧ shmUnchanged s s' := by
  have hOrd := llmBss_chain_order P.L
  have hSlotPosGe := P.L.bssBounds.slotPos_ge
  have hinv' : LlmExecInv P ctx σ s' P.L.bundle.numProgs wBase shmBase :=
    llmExecInv_of_frame hinv hrun' hf hfs hane hregs
      (fun j hj => by
        rw [← hinv.slotFdsMem j hj]; refine read64_eq_of_read8 fun k hk => ?_
        rw [llmBssAddr_add]; exact hOut _ fun m hm => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      hinv.slotsSize
      (fun slotIdx hs => by
        have hSlotFit := llmBss_kvSlot_fit P.L hs
        exact llmSlotMatchesMem_of_eq (hinv.slotsMatch slotIdx hs)
          (fun k hk => hOut _ fun m hm => (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm)
          (fun o ho => hOut _ fun m hm => (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm))
  refine ⟨hinv', llmShmUnchanged_of_readBytes hinv hinv' fun shmOff hShmOff => ?_⟩
  exact hOut _ fun m hm => (llmBss_addr_ne_shm hinv.shmMapped (by omega) hShmOff).symm

/-- Shared 8-instruction 20-byte response packet packer (`idx0..idx0+7`): loads `reqBuf`/`respBuf`,
    writes `[tag, 0, reqId, v16Val]` into `respBuf[0..20)` backed by `VaneSep.packResp20_mem`.
    Reused across `TAG_ERR` (`492`), `TAG_FREE_OK` (`129`), `TAG_PREFILL_OK` (`264`), and
    `TAG_DECODE_TOKENS` (`477`). -/
theorem llm_pack_resp20_hdr {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect}
    {idx0 : Nat} {tmp v16 : BitVec 5} {imm : BitVec 16}
    {tag v16Val : UInt32} {reqId : UInt64}
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt idx0)
    (hmem : LlmMemOk P.L ctx s.cpu.mem)
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR)
    (hReqId : s.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) = reqId.toBitVec)
    (hv16 : (s.cpu.readReg64 (.gpr v16)).truncate 32 = v16Val.toBitVec)
    (hcont : ∀ s',
      s'.cpu.status = .Running → s'.cpu.pc = pcAt (idx0 + 8) →
      s'.cpu.mem =
        (((s.cpu.mem.write32 (llmBssAddr P.L P.L.bundle.bss.respBufOff) tag.toBitVec).write32
            (llmBssAddr P.L P.L.bundle.bss.respBufOff + 4#64) 0#32).write64
            (llmBssAddr P.L P.L.bundle.bss.respBufOff + 8#64) reqId.toBitVec).write32
            (llmBssAddr P.L P.L.bundle.bss.respBufOff + 16#64) v16Val.toBitVec →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      s'.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.respBufOff) 20 =
        encodePacketHeader { tag := tag, reqId := reqId } ++ encodeU32LE v16Val →
      (∀ a, (∀ k < 20, a ≠ llmBssAddr P.L (P.L.bundle.bss.respBufOff + k)) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s'.cpu.os = s.cpu.os → s'.dev = s.dev →
      s'.cpu.readReg64 .x10 = llmBssAddr P.L P.L.bundle.bss.respBufOff →
      (∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ tmp → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done s' tr)
    (htmp9 : tmp ≠ 9#5 := by decide) (htmp10 : tmp ≠ 10#5 := by decide) (htmp31 : tmp ≠ 31#5 := by decide)
    (hv16_9 : v16 ≠ 9#5 := by decide) (hv16_10 : v16 ≠ 10#5 := by decide)
    (hv16_tmp : v16 ≠ tmp := by decide) (hv16_31 : v16 ≠ 31#5 := by decide)
    (hImmTag : imm.setWidth 32 = tag.toBitVec := by decide)
    (h0lt : idx0 < LLM_START_INSTR_COUNT := by decide) (h0e : asmInstrToArm64 (llmServerStartInstrAt idx0) = .ldr .W64 .X64 false .x9 (.Offset (.gpr 19#5) 0x30#64) := by rfl)
    (h1lt : idx0 + 1 < LLM_START_INSTR_COUNT := by decide) (h1e : asmInstrToArm64 (llmServerStartInstrAt (idx0 + 1)) = .ldr .W64 .X64 false .x10 (.Offset (.gpr 19#5) 0x38#64) := by rfl)
    (h2lt : idx0 + 2 < LLM_START_INSTR_COUNT := by decide) (h2e : asmInstrToArm64 (llmServerStartInstrAt (idx0 + 2)) = .moveWide .W64 .MOVZ (.gpr tmp) imm 0 := by rfl)
    (h3lt : idx0 + 3 < LLM_START_INSTR_COUNT := by decide) (h3e : asmInstrToArm64 (llmServerStartInstrAt (idx0 + 3)) = .str .W32 (.gpr tmp) (.Offset .x10 0#64) := by rfl)
    (h4lt : idx0 + 4 < LLM_START_INSTR_COUNT := by decide) (h4e : asmInstrToArm64 (llmServerStartInstrAt (idx0 + 4)) = .str .W32 .xzr (.Offset .x10 4#64) := by rfl)
    (h5lt : idx0 + 5 < LLM_START_INSTR_COUNT := by decide) (h5e : asmInstrToArm64 (llmServerStartInstrAt (idx0 + 5)) = .ldr .W64 .X64 false (.gpr tmp) (.Offset .x9 8#64) := by rfl)
    (h6lt : idx0 + 6 < LLM_START_INSTR_COUNT := by decide) (h6e : asmInstrToArm64 (llmServerStartInstrAt (idx0 + 6)) = .str .X64 (.gpr tmp) (.Offset .x10 8#64) := by rfl)
    (h7lt : idx0 + 7 < LLM_START_INSTR_COUNT := by decide) (h7e : asmInstrToArm64 (llmServerStartInstrAt (idx0 + 7)) = .str .W32 (.gpr v16) (.Offset .x10 16#64) := by rfl) :
    VaneServerStepReachesTrace .h17 done s tr := by
  have hOrd := llmBss_chain_order P.L; have hRespGe := P.L.bssBounds.respBuf_ge; have hReqGe := P.L.bssBounds.reqBuf_ge_decode
  have hcode := hmem.codeLoaded
  have hCfg6 := llmCfg_bss_at hmem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg7 := llmCfg_bss_at hmem 7 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  let respBase := llmBssAddr P.L P.L.bundle.bss.respBufOff
  have hcw20 : s.cpu.mem.canWrite respBase 20 = true := llmBss_canWrite hmem (by omega)
  have hcw0 : s.cpu.mem.canWrite respBase 4 = true := by simpa using canWrite_subrange hcw20 (off := 0) (sub := 4) (by omega)
  obtain ⟨hfwAll, hBytesAll, hOutAll⟩ := packResp20_mem s.cpu.mem respBase tag v16Val reqId hcw20
  refine ls_ldr64 idx0 .x9 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
    (llmBssAddr P.L P.L.bundle.bss.reqBufOff) hrun hpc hcode (by rw [hx19]) hCfg6.1 hCfg6.2.1 ?_ h0lt h0e
  refine ls_ldr64 (idx0 + 1) .x10 (.gpr 19#5) 0x38#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x38#64)
    respBase (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx19]) hCfg7.1 hCfg7.2.1 ?_ h1lt h1e
  refine ls_movz (idx0 + 2) (.gpr tmp) imm 0 (imm.zeroExtend 64 <<< 0) (by simp [hrun]) rfl hcode ?_ h2lt h2e rfl
  refine ls_str32 (idx0 + 3) (.gpr tmp) .x10 0#64 respBase tag.toBitVec (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, beq_false_of_ne htmp10.symm])
    (by simp [readReg64_writeReg64_gpr, beq_false_of_ne htmp31, hImmTag]) hcw0 ?_ h3lt h3e
  have hfw1 := memFramePreserved_write32 tag.toBitVec hcw0
  have hcw4 := hfw1.canWrite (canWrite_subrange hcw20 (off := 4) (sub := 4) (by omega))
  refine ls_str32 (idx0 + 4) .xzr .x10 4#64 (respBase + 4#64) 0#32 (by simp [hrun]) rfl (hfw1.codeLoaded hcode)
    (by simp [readReg64_writeReg64_gpr, beq_false_of_ne htmp10.symm]) rfl hcw4 ?_ h4lt h4e
  apply srv_with_state; intro sM hsM
  have hM_mem : sM.cpu.mem = (s.cpu.mem.write32 respBase tag.toBitVec).write32 (respBase + 4#64) 0#32 := by rw [hsM]; rfl
  have hMr : sM.cpu.status = .Running := by rw [hsM]; simp [hrun]
  have hM_x10 : sM.cpu.readReg64 .x10 = respBase := by rw [hsM]; simp [readReg64_writeReg64_gpr, beq_false_of_ne htmp10.symm]
  have hM_regs : ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ tmp → sM.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr9 hr10 hrtmp => by
    rw [hsM]; by_cases hr31 : r = 31#5
    · subst hr31; rfl
    · simp [readReg64_writeReg64_gpr, beq_false_of_ne hr31, beq_false_of_ne hrtmp, beq_false_of_ne hr10, beq_false_of_ne hr9]
  have hfw2 := hfw1.trans (memFramePreserved_write32 0#32 hcw4)
  have hReqId_w2 : sM.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) = reqId.toBitVec := by
    rw [hM_mem, ← hReqId]
    have hOut8 := pack2xU32_out s.cpu.mem respBase tag.toBitVec 0#32 (by simpa using canWrite_subrange hcw20 (off := 0) (sub := 8) (by omega))
    exact read64_eq_of_read8 fun k hk => by
      have hkAddr := llmBssAddr_add P.L (P.L.bundle.bss.reqBufOff + 8) k
      rw [hkAddr]; exact hOut8 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8 + k)) fun j hj => by
        dsimp only [respBase]; rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)
  refine ls_ldr64 (idx0 + 5) (.gpr tmp) .x9 8#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) reqId.toBitVec
    hMr (by rw [hsM]; simp [Nat.add_assoc]) (hM_mem ▸ hfw2.codeLoaded hcode)
    (by rw [hsM]; simp [readReg64_writeReg64_gpr, beq_false_of_ne htmp9.symm, llmBssAddr_add])
    (hM_mem ▸ hfw2.canRead (llmBss_canRead hmem (by omega))) hReqId_w2 ?_ h5lt h5e
  have hcw8 := hfw2.canWrite (canWrite_subrange hcw20 (off := 8) (sub := 8) (by omega))
  refine ls_str64 (idx0 + 6) (.gpr tmp) .x10 8#64 (respBase + 8#64) reqId.toBitVec
    (by simp [hMr]) (by simp [Nat.add_assoc]) (hM_mem ▸ hfw2.codeLoaded hcode)
    (by simp [readReg64_writeReg64_gpr, beq_false_of_ne htmp10.symm, hM_x10])
    (by simp [readReg64_writeReg64_gpr, beq_false_of_ne htmp31]) (hM_mem ▸ hcw8) ?_ h6lt h6e
  have hfw3 := hfw2.trans (memFramePreserved_write64 reqId.toBitVec hcw8)
  have hcw16 := hfw3.canWrite (canWrite_subrange hcw20 (off := 16) (sub := 4) (by omega))
  refine ls_str32 (idx0 + 7) (.gpr v16) .x10 16#64 (respBase + 16#64) v16Val.toBitVec
    (by simp [hMr]) (by simp [Nat.add_assoc]) (hM_mem ▸ hfw3.codeLoaded hcode)
    (by simp [readReg64_writeReg64_gpr, beq_false_of_ne htmp10.symm, hM_x10])
    (by simp [readReg64_writeReg64_gpr, beq_false_of_ne hv16_31, beq_false_of_ne hv16_tmp, hM_regs v16 hv16_9 hv16_10 hv16_tmp, hv16])
    (hM_mem ▸ hcw16) ?_ h7lt h7e
  apply srv_with_state; intro sF hsF
  have hF_mem : sF.cpu.mem =
      (((s.cpu.mem.write32 respBase tag.toBitVec).write32 (respBase + 4#64) 0#32).write64
        (respBase + 8#64) reqId.toBitVec).write32 (respBase + 16#64) v16Val.toBitVec := by
    rw [hsF]; change (sM.cpu.mem.write64 _ _).write32 _ _ = _; rw [hM_mem]
  refine hcont sF (by rw [hsF]; simp [hMr]) (by rw [hsF]; simp [Nat.add_assoc]) hF_mem
    (hF_mem ▸ hfwAll) (by rw [hF_mem]; exact hBytesAll)
    (fun a ha => by rw [hF_mem]; exact hOutAll a fun j hj => by dsimp only [respBase]; rw [llmBssAddr_add]; exact ha j hj)
    (by rw [hsF, hsM]; rfl) (by rw [hsF, hsM])
    (by rw [hsF]; simp [readReg64_writeReg64_gpr, beq_false_of_ne htmp10.symm, hM_x10]; rfl)
    (fun r hr9 hr10 hrtmp => by
      rw [hsF]; by_cases hr31 : r = 31#5
      · subst hr31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne hr31, beq_false_of_ne hrtmp, hM_regs r hr9 hr10 hrtmp])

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
  have hRespGe := P.L.bssBounds.respBuf_ge
  refine llm_pack_resp20_hdr (idx0 := 492) (tmp := 12#5) (v16 := 11#5) (imm := 0xff#16)
    (tag := TAG_ERR) (v16Val := errCode) (reqId := reqId)
    hinv.running hpc hinv.memOk hinv.x19_eq hReqId hx11 ?_
  intro s0 h0r h0pc _ hfw4 h0Bytes h0Unch h0os h0dev h0_x10 h0_regs
  have h0code := hfw4.codeLoaded hinv.memOk.codeLoaded
  refine ls_movReg 500 .x0 .x10 (llmBssAddr P.L P.L.bundle.bss.respBufOff) h0r h0pc h0code h0_x10 ?_
  refine ls_movz 501 .x1 20#16 0 20#64 (by simp [h0r]) rfl h0code ?_
  apply srv_with_state; intro s0b hs0b
  have h0b_mem : s0b.cpu.mem = s0.cpu.mem := by rw [hs0b]; rfl
  have h0b_os : s0b.cpu.os = s.cpu.os := by rw [hs0b]; exact h0os
  have h0b_dev : s0b.dev = s.dev := by rw [hs0b]; exact h0dev
  have ⟨h0b_inv, _⟩ := llmExecInv_of_write_respBuf (n := 20) hinv (by omega)
    (by rw [hs0b]; simp [h0r]) (h0b_mem ▸ hfw4) (fun a ha => by rw [h0b_mem]; exact h0Unch a ha)
    (congrArg (·.fs) h0b_os) (congrArg VaneDeviceState.ane h0b_dev)
    (fun r hr => by
      rw [hs0b]; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
        · simp [readReg64_writeReg64_gpr]; exact h0_regs _ (by decide) (by decide) (by decide))
  refine llm_send_resp_and_loop (len := 20) (by omega) h0b_inv (by rw [hs0b]; rfl)
    (by rw [hs0b]; simp [readReg64_writeReg64_gpr]) (by rw [hs0b]; simp [readReg64_writeReg64_gpr]) ?_
  intro s1 h1_inv h1pc h1mem h1fs h1ane ⟨ev, h1tr, h1out, h1err⟩
  exact hcont s1 h1_inv h1pc (h1fs.trans (congrArg (·.fs) h0b_os)) (h1ane.trans (congrArg VaneDeviceState.ane h0b_dev))
    (llmShmUnchanged_of_readBytes hinv h1_inv fun shmOff hShmOff => by
      have hOrd := llmBss_chain_order P.L
      rw [h1mem, h0b_mem]; exact h0Unch _ fun m hm => (llmBss_addr_ne_shm hinv.shmMapped (by omega) hShmOff).symm)
    ⟨ev, by rw [h1tr, h0b_os], by rw [h0b_mem, h0Bytes] at h1out; exact h1out, h1err⟩

theorem llm_send_err_bad_slot {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {σ : LlmServerState} {s : VaneState} {tr : List VaneEffect}
    {wBase shmBase : BitVec 64} {reqId : UInt64}
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hpc : s.cpu.pc = pcAt 489)
    (hReqId : s.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) = reqId.toBitVec)
    (hcont : ∀ s1, LlmExecInv P ctx σ s1 P.L.bundle.numProgs wBase shmBase → s1.cpu.pc = pcAt 96 →
      s1.cpu.os.fs = s.cpu.os.fs → s1.dev.ane = s.dev.ane → shmUnchanged s s1 →
      (∃ ev, s1.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = encodeErrResponse reqId ERR_BAD_SLOT ∧
        stderrBytesOfTrace ev = []) → VaneServerStepReachesTrace .h17 done s1 tr) :
    VaneServerStepReachesTrace .h17 done s tr := by
  refine ls_movz 489 .x11 3#16 0 3#64 hinv.running hpc hinv.memOk.codeLoaded ?_
  refine ls_b 490 492 0x8#64 (by simp [hinv.running]) rfl hinv.memOk.codeLoaded ?_
  exact llm_send_err_from_492 (errCode := ERR_BAD_SLOT)
    (llmExecInv_of_unchanged hinv (by simp [hinv.running]) rfl rfl rfl (fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readReg64_writeReg64_gpr]))
    rfl (by simp [readReg64_writeReg64_gpr]; rfl) hReqId hcont

theorem llm_send_err_bad_pos {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {σ : LlmServerState} {s : VaneState} {tr : List VaneEffect}
    {wBase shmBase : BitVec 64} {reqId : UInt64}
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hpc : s.cpu.pc = pcAt 491)
    (hReqId : s.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) = reqId.toBitVec)
    (hcont : ∀ s1, LlmExecInv P ctx σ s1 P.L.bundle.numProgs wBase shmBase → s1.cpu.pc = pcAt 96 →
      s1.cpu.os.fs = s.cpu.os.fs → s1.dev.ane = s.dev.ane → shmUnchanged s s1 →
      (∃ ev, s1.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = encodeErrResponse reqId ERR_BAD_POS ∧
        stderrBytesOfTrace ev = []) → VaneServerStepReachesTrace .h17 done s1 tr) :
    VaneServerStepReachesTrace .h17 done s tr := by
  refine ls_movz 491 .x11 4#16 0 4#64 hinv.running hpc hinv.memOk.codeLoaded ?_
  exact llm_send_err_from_492 (errCode := ERR_BAD_POS)
    (llmExecInv_of_unchanged hinv (by simp [hinv.running]) rfl rfl rfl (fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readReg64_writeReg64_gpr]))
    rfl (by simp [readReg64_writeReg64_gpr]; rfl) hReqId hcont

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

/-- Restore `LlmExecInv` after updating `σ.setSlot slotIdx slot'` when `slotFds`, other `slotPos`,
    and other KV slots are byte-unchanged. -/
theorem llmExecInv_setSlot_of_frame {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {σ : LlmServerState} {s s' : VaneState}
    {wBase shmBase : BitVec 64} {slotIdx : Nat} {slot' : LlmKvSlotState}
    (hSlotLt : slotIdx < spec.maxSlots)
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hrun' : s'.cpu.status = .Running) (hf : MemFramePreserved s.cpu.mem s'.cpu.mem)
    (hfs : s'.cpu.os.fs = s.cpu.os.fs) (hane : s'.dev.ane = s.dev.ane)
    (hregs : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
      s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r))
    (hFds : ∀ j < P.L.bundle.numProgs, ∀ k < 8,
      s'.cpu.mem.read8 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * j + k)) =
      s.cpu.mem.read8 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * j + k)))
    (hOtherPos : ∀ other < spec.maxSlots, other ≠ slotIdx → ∀ k < 8,
      s'.cpu.mem.read8 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * other + k)) =
      s.cpu.mem.read8 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * other + k)))
    (hOtherKv : ∀ other < spec.maxSlots, other ≠ slotIdx → ∀ o < P.L.bundle.bss.kvSlotStride,
      s'.cpu.mem.read8 (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + other * P.L.bundle.bss.kvSlotStride + o)) =
      s.cpu.mem.read8 (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + other * P.L.bundle.bss.kvSlotStride + o)))
    (hSlotMatch' : LlmSlotMatchesMem P.L s'.cpu.mem slotIdx slot') :
    LlmExecInv P ctx (σ.setSlot slotIdx slot') s' P.L.bundle.numProgs wBase shmBase := by
  have hSz' : (σ.setSlot slotIdx slot').slots.size = spec.maxSlots := by
    unfold LlmServerState.setSlot; split <;> simp [hinv.slotsSize]
  refine llmExecInv_of_frame hinv hrun' hf hfs hane hregs
    (fun j hj => by rw [← hinv.slotFdsMem j hj]; exact read64_eq_of_read8 fun k hk => by rw [llmBssAddr_add]; exact hFds j hj k hk)
    hSz' (fun other hOther => ?_)
  by_cases heq : other = slotIdx
  · subst other
    have hSetEq : (σ.setSlot slotIdx slot').slots[slotIdx]'(hSz'.symm ▸ hOther) = slot' := by
      unfold LlmServerState.setSlot; simp [hinv.slotsSize.symm ▸ hOther]
    rw [hSetEq]; exact hSlotMatch'
  · have hSetNe : (σ.setSlot slotIdx slot').slots[other]'(hSz'.symm ▸ hOther) =
        σ.slots[other]'(hinv.slotsSize.symm ▸ hOther) := by
      unfold LlmServerState.setSlot
      have hlt : slotIdx < σ.slots.size := hinv.slotsSize.symm ▸ hSlotLt
      simp only [hlt, ↓reduceDIte]; exact Array.getElem_set_ne hlt (hinv.slotsSize.symm ▸ hOther) (Ne.symm heq)
    rw [hSetNe]
    exact llmSlotMatchesMem_of_eq (hinv.slotsMatch other hOther) (hOtherPos other hOther heq) (hOtherKv other hOther heq)

/-- Shared 2-instruction KV-slot zeroing call (`mov x0, slotReg; bl 748`), reused across
    `freeSlot` (`124`), `prefill_nan_poison` (`249`), and `dec_item_nan` (`452`). -/
theorem llm_zero_kv_slot_at {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {slotIdx idx0 : Nat} {slotReg : BitVec 5} {blImm : BitVec 64} {s : VaneState} {tr : List VaneEffect}
    (hs : slotIdx < spec.maxSlots) (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt idx0)
    (hmem : LlmMemOk P.L ctx s.cpu.mem)
    (hSlotReg : s.cpu.readReg64 (.gpr slotReg) = BitVec.ofNat 64 slotIdx)
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR)
    (hcont : ∀ s1,
      s1.cpu.status = .Running → s1.cpu.pc = pcAt (idx0 + 2) → MemFramePreserved s.cpu.mem s1.cpu.mem →
      (∀ o < P.L.bundle.bss.kvSlotStride,
        s1.cpu.mem.read8 (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + o)) = 0#8) →
      (∀ a, (∀ o < P.L.bundle.bss.kvSlotStride,
        a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + o)) →
        s1.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s1.cpu.os = s.cpu.os → s1.dev = s.dev →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done s1 tr)
    (h0lt : idx0 < LLM_START_INSTR_COUNT := by decide)
    (h0e : asmInstrToArm64 (llmServerStartInstrAt idx0) = .logicalShift .W64 .ORR .x0 .xzr (.gpr slotReg) .LSL 0 := by rfl)
    (h1lt : idx0 + 1 < LLM_START_INSTR_COUNT := by decide)
    (h1e : asmInstrToArm64 (llmServerStartInstrAt (idx0 + 1)) = .bl blImm := by rfl)
    (hBlPc : pcAt (idx0 + 1) + blImm = pcAt 748 := by rfl) :
    VaneServerStepReachesTrace .h17 done s tr := by
  have hSegLt := llmBss_seg1MemSz_lt64 P.L; have hSlotFit := llmBss_kvSlot_fit P.L hs
  have hStrideMod8 : P.L.bundle.bss.kvSlotStride % 8 = 0 := by
    rw [P.L.bssBounds.kvSlotStride_eq, P.hBssFields.2.1]
    have h64 := llmSurfSpan_mod64 spec.numKVHeads (spec.ctxLen - 1) spec.headDim
    have h8 : llmSurfSpan spec.numKVHeads (spec.ctxLen - 1) spec.headDim % 8 = 0 := by omega
    rw [Nat.mul_mod, h8]; simp
  have hcode := hmem.codeLoaded
  have hCfg37 := llmCfg_bss_at hmem 37 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg38 := llmCfg_at hmem 38 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  refine ls_movReg idx0 .x0 (.gpr slotReg) (BitVec.ofNat 64 slotIdx) hrun hpc hcode (by rw [hSlotReg]) ?_ h0lt h0e
  refine ls_bl (idx0 + 1) 748 blImm (by simp [hrun]) rfl hcode ?_ h1lt h1e hBlPc
  apply srv_with_state; intro sb hsb
  have hb_mem : sb.cpu.mem = s.cpu.mem := by rw [hsb]; rfl
  refine fn_zero_kv_slot_spec (cfgPtr := BitVec.ofNat 64 LLM_CFG_VADDR)
    (kvBaseAddr := llmBssAddr P.L P.L.bundle.bss.kvBaseOff) (retPc := pcAt (idx0 + 2))
    (kvSlot := slotIdx) (kvSlotStride := P.L.bundle.bss.kvSlotStride)
    hStrideMod8 (by omega) (by omega) (by rw [hsb]; simp [hrun]) (by rw [hsb]; rfl) (hb_mem ▸ hcode)
    (by rw [hsb]; simp [readReg64_writeReg64_gpr]) (by rw [hsb]; simp [readReg64_writeReg64_gpr, hx19])
    (by rw [hsb]; simp [readReg64_writeReg64_gpr, Nat.add_assoc]) (hb_mem ▸ hCfg38) (hb_mem ▸ hCfg37)
    (by rw [hb_mem, llmBssAddr_add]; exact llmBss_canWrite hmem hSlotFit) ?_
  intro s1 h1r h1pc hf1' hZ1 hOut1' hos1' hdev1' h1reg
  refine hcont s1 h1r h1pc (hb_mem ▸ hf1')
    (fun o ho => by have h0 := hZ1 o ho; rwa [llmBssAddr_add, llmBssAddr_add] at h0)
    (fun a ha => (hOut1' a fun o ho => by rw [llmBssAddr_add, llmBssAddr_add]; exact ha o ho).trans (by rw [hb_mem]))
    (hos1'.trans (by rw [hsb]; rfl)) (hdev1'.trans (by rw [hsb])) (fun r hr1 hr2 => by
      rw [h1reg r hr1 hr2, hsb]
      simp [readReg64_writeReg64_gpr, beq_false_of_ne (show r ≠ 31#5 from fun h => by subst h; simp at hr2),
            beq_false_of_ne (show r ≠ 30#5 from fun h => by subst h; simp at hr2),
            beq_false_of_ne (show r ≠ 0#5 from fun h => by subst h; simp at hr1)])

private theorem bv64_shl_small {a k : Nat} (hlt : a * 2 ^ k < 2 ^ 64) :
    (BitVec.ofNat 64 a) <<< k = BitVec.ofNat 64 (2 ^ k * a) := by
  have ha : a < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right a (Nat.pow_pos (by omega))) hlt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
      Nat.shiftLeft_eq, Nat.mul_comm a (2 ^ k), Nat.mod_eq_of_lt (by rwa [Nat.mul_comm])]

/-- Shared 3-instruction `slotPos[slotIdx] := val` store (`ldr tmp, [x19,#0x48]; add tmp, tmp, slotReg, lsl #3; str valReg, [tmp]`),
    backed by `VaneSep.packU64_mem`. -/
theorem llm_write_slotPos_at {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {slotIdx idx0 : Nat} {tmpReg slotReg : BitVec 5} {valReg : Reg} {val : BitVec 64}
    {s : VaneState} {tr : List VaneEffect}
    (hs : slotIdx < spec.maxSlots) (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt idx0)
    (hmem : LlmMemOk P.L ctx s.cpu.mem)
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR)
    (hSlotReg : s.cpu.readReg64 (.gpr slotReg) = BitVec.ofNat 64 slotIdx)
    (hValReg : s.cpu.readReg64 valReg = val)
    (hcont : ∀ s',
      s'.cpu.status = .Running → s'.cpu.pc = pcAt (idx0 + 3) → MemFramePreserved s.cpu.mem s'.cpu.mem →
      s'.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx)) = val →
      (∀ a, (∀ k < 8, a ≠ llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx + k)) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s'.cpu.os = s.cpu.os → s'.dev = s.dev →
      (∀ r : BitVec 5, r ≠ tmpReg → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done s' tr)
    (htmpSlot : tmpReg ≠ slotReg := by decide) (htmpVal : valReg ≠ .gpr tmpReg := by decide)
    (htmp31 : tmpReg ≠ 31#5 := by decide) (hslot31 : slotReg ≠ 31#5 := by decide)
    (h0lt : idx0 < LLM_START_INSTR_COUNT := by decide) (h0e : asmInstrToArm64 (llmServerStartInstrAt idx0) = .ldr .W64 .X64 false (.gpr tmpReg) (.Offset (.gpr 19#5) 0x48#64) := by rfl)
    (h1lt : idx0 + 1 < LLM_START_INSTR_COUNT := by decide) (h1e : asmInstrToArm64 (llmServerStartInstrAt (idx0 + 1)) = .addSubShift .W64 .ADD (.gpr tmpReg) (.gpr tmpReg) (.gpr slotReg) .LSL 3 := by rfl)
    (h2lt : idx0 + 2 < LLM_START_INSTR_COUNT := by decide) (h2e : asmInstrToArm64 (llmServerStartInstrAt (idx0 + 2)) = .str .X64 valReg (.Offset (.gpr tmpReg) 0#64) := by rfl) :
    VaneServerStepReachesTrace .h17 done s tr := by
  have hOrd := llmBss_chain_order P.L; have hSlotPosGe := P.L.bssBounds.slotPos_ge
  have hMaxLt := specValid_maxSlotsLt P.specValid; have hTIV : TOKEN_INVALID.toNat = 2 ^ 32 - 1 := rfl
  have hShl3 : (BitVec.ofNat 64 slotIdx) <<< 3 = BitVec.ofNat 64 (8 * slotIdx) := bv64_shl_small (by omega)
  have hcode := hmem.codeLoaded; have hCfg9 := llmCfg_bss_at hmem 9 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  let posAddr := llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx)
  have hcw : s.cpu.mem.canWrite posAddr 8 = true := llmBss_canWrite hmem (by omega)
  obtain ⟨hf, hRd, hOut⟩ := packU64_mem s.cpu.mem posAddr val hcw
  have hValPres : ∀ cpu : Arm64.State, ∀ w : BitVec 64, (cpu.writeReg64 (.gpr tmpReg) w).readReg64 valReg = cpu.readReg64 valReg := fun cpu w => by
    cases valReg with
    | xzr | sp => rfl
    | gpr rv =>
      by_cases h31 : rv = 31#5
      · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne (show rv ≠ tmpReg from fun h => htmpVal (by subst h; rfl))]
  refine ls_ldr64 idx0 (.gpr tmpReg) (.gpr 19#5) 0x48#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x48#64)
    (llmBssAddr P.L P.L.bundle.bss.slotPosOff) hrun hpc hcode (by rw [hx19]) hCfg9.1 hCfg9.2.1 ?_ h0lt h0e
  refine ls_addRegLsl (idx0 + 1) (.gpr tmpReg) (.gpr tmpReg) (.gpr slotReg) 3 posAddr (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, beq_false_of_ne htmp31, beq_false_of_ne hslot31, beq_false_of_ne htmpSlot.symm, hSlotReg, hShl3, llmBssAddr_add, posAddr]) ?_ h1lt h1e
  refine ls_str64 (idx0 + 2) valReg (.gpr tmpReg) 0#64 posAddr val (by simp [hrun]) (by simp [Nat.add_assoc]) hcode
    (by simp [readReg64_writeReg64_gpr, beq_false_of_ne htmp31]) (by simp only [setPC_readReg64, hValPres, hValReg]) hcw ?_ h2lt h2e
  refine hcont _ (by simp [hrun]) (by simp [Nat.add_assoc]) hf hRd
    (fun a ha => hOut a fun k hk => by dsimp only [posAddr]; rw [llmBssAddr_add]; exact ha k hk) rfl rfl
    (fun r hr => by by_cases hr31 : r = 31#5; (subst hr31; rfl); simp [readReg64_writeReg64_gpr, beq_false_of_ne hr31, beq_false_of_ne hr])

/-- Shared 4-instruction `respBuf[20 + 4 * itemIdx] := tok` store (`ldr x12, [x19,#0x38]; add x12, #20; add x12, x12, x24, lsl #2; str valReg, [x12]`),
    backed by `VaneSep.packU32_mem`. -/
theorem llm_write_respTok_at {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {itemIdx idx0 : Nat} {valReg : BitVec 5} {tok : BitVec 32}
    {s : VaneState} {tr : List VaneEffect}
    (hItemLt : itemIdx < spec.maxSlots) (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt idx0)
    (hmem : LlmMemOk P.L ctx s.cpu.mem)
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR)
    (hx24 : s.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 itemIdx)
    (hValReg : (s.cpu.readReg64 (.gpr valReg)).truncate 32 = tok)
    (hcont : ∀ s',
      s'.cpu.status = .Running → s'.cpu.pc = pcAt (idx0 + 4) → MemFramePreserved s.cpu.mem s'.cpu.mem →
      s'.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx)) = tok →
      (∀ a, (∀ k < 4, a ≠ llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx + k)) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s'.cpu.os = s.cpu.os → s'.dev = s.dev →
      (∀ r : BitVec 5, r ≠ 12#5 → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done s' tr)
    (hVal12 : valReg ≠ 12#5 := by decide) (hVal31 : valReg ≠ 31#5 := by decide)
    (h0lt : idx0 < LLM_START_INSTR_COUNT := by decide) (h0e : asmInstrToArm64 (llmServerStartInstrAt idx0) = .ldr .W64 .X64 false .x12 (.Offset (.gpr 19#5) 0x38#64) := by rfl)
    (h1lt : idx0 + 1 < LLM_START_INSTR_COUNT := by decide) (h1e : asmInstrToArm64 (llmServerStartInstrAt (idx0 + 1)) = .addSubImm .W64 .ADD .x12 .x12 20#12 false := by rfl)
    (h2lt : idx0 + 2 < LLM_START_INSTR_COUNT := by decide) (h2e : asmInstrToArm64 (llmServerStartInstrAt (idx0 + 2)) = .addSubShift .W64 .ADD .x12 .x12 (.gpr 24#5) .LSL 2 := by rfl)
    (h3lt : idx0 + 3 < LLM_START_INSTR_COUNT := by decide) (h3e : asmInstrToArm64 (llmServerStartInstrAt (idx0 + 3)) = .str .W32 (.gpr valReg) (.Offset .x12 0#64) := by rfl) :
    VaneServerStepReachesTrace .h17 done s tr := by
  have hOrd := llmBss_chain_order P.L; have hRespGe := P.L.bssBounds.respBuf_ge
  have hMaxLt := specValid_maxSlotsLt P.specValid; have hTIV : TOKEN_INVALID.toNat = 2 ^ 32 - 1 := rfl
  have hShl2 : (BitVec.ofNat 64 itemIdx) <<< 2 = BitVec.ofNat 64 (4 * itemIdx) := bv64_shl_small (by omega)
  have hcode := hmem.codeLoaded; have hCfg7 := llmCfg_bss_at hmem 7 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  let dst := llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx)
  have hcw : s.cpu.mem.canWrite dst 4 = true := llmBss_canWrite hmem (by omega)
  obtain ⟨hf, hRd, hOut⟩ := packU32_mem s.cpu.mem dst tok hcw
  refine ls_ldr64 idx0 .x12 (.gpr 19#5) 0x38#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x38#64)
    (llmBssAddr P.L P.L.bundle.bss.respBufOff) hrun hpc hcode (by rw [hx19]) hCfg7.1 hCfg7.2.1 ?_ h0lt h0e
  refine ls_addImm (idx0 + 1) .x12 .x12 20#12 false (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20)) (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, show BitVec.zeroExtend 64 20#12 = BitVec.ofNat 64 20 from rfl, llmBssAddr_add]) ?_ h1lt h1e
  refine ls_addRegLsl (idx0 + 2) .x12 .x12 (.gpr 24#5) 2 dst (by simp [hrun]) (by simp [Nat.add_assoc]) hcode
    (by simp [readReg64_writeReg64_gpr, hx24, hShl2, llmBssAddr_add, dst]) ?_ h2lt h2e
  refine ls_str32 (idx0 + 3) (.gpr valReg) .x12 0#64 dst tok (by simp [hrun]) (by simp [Nat.add_assoc]) hcode
    (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr, beq_false_of_ne hVal31, beq_false_of_ne hVal12, hValReg]) hcw ?_ h3lt h3e
  refine hcont _ (by simp [hrun]) (by simp [Nat.add_assoc]) hf hRd
    (fun a ha => hOut a fun k hk => by dsimp only [dst]; rw [llmBssAddr_add]; exact ha k hk) rfl rfl
    (fun r hr => by by_cases hr31 : r = 31#5; (subst hr31; rfl); simp [readReg64_writeReg64_gpr, beq_false_of_ne hr31, beq_false_of_ne hr])

end Vane.Proofs.Elf.LlmRequest
