module

public import Vane.Proofs.Elf.Core.OnnxFramingComb
import Vane.Proofs.Elf.Core.StepComb
import Vane.Proofs.Elf.Core.StepRules

public section

/-!
# Shared ONNX Request-Loop Dispatch & `Responsive` Combinator (`Vane.Proofs.Elf.Core.OnnxRequestComb`)

Server-agnostic Clause (3) `Responsive` proof shared by `Server/Request.lean` and
`Spatial/Request.lean`:
1. `readShmSlice_eq_of_shmUnchanged_core` & `otherShmSlotsUnchanged_trans`.
2. `reqDispatchInstr` & `ReqDispatchFetches` covering the tag/slot dispatch instructions plus
   `Resp20Fetches`.
3. `onnx_responsive_core`: proves `badTag`, `badSlot`, FP16 guard rejection (`ERR_FP16_NAN`,
   `ERR_FP16_NENORM`), and accepted `runSlot` handling via plugged-in invariant/execution hooks.
-/

namespace Vane.Proofs.Elf.Core.OnnxRequestComb

open AsmCore
open Arm64
open Vane.Elf
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.Core.StepComb
open Vane.Proofs.Elf.Core.LeafMem
open Vane.Proofs.Elf.Core.OnnxFramingComb

private theorem setPC_pstate_eq {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (p : BitVec 64) : (s.setPC p).pstate = s.pstate := rfl
private theorem setPState_pstate_eq {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (ps : PState) : (s.setPState ps).pstate = ps := rfl
private theorem cfgAddr16_eq : BitVec.ofNat 64 CFG_VADDR + BitVec.ofNat 64 (8 * 16) = BitVec.ofNat 64 (CFG_VADDR + 8 * 16) := bv64_add_ofNat CFG_VADDR (8 * 16)
private theorem unreadStdin_eq_drop_l {fs : AsmCore.FsState} (hq : fs.stdinQueue = []) : fs.unreadStdin = fs.stdin.drop fs.stdinPos := by
  unfold AsmCore.FsState.unreadStdin AsmCore.FsState.allStdin; rw [hq]; simp
private theorem stdoutBytes_app (a b : List TraceEvent) : stdoutBytesOfTrace (a ++ b) = stdoutBytesOfTrace a ++ stdoutBytesOfTrace b := by
  simp [stdoutBytesOfTrace]
private theorem stderrBytes_app (a b : List TraceEvent) : stderrBytesOfTrace (a ++ b) = stderrBytesOfTrace a ++ stderrBytesOfTrace b := by
  simp [stderrBytesOfTrace]
private theorem stdoutStderrDelta_app {before after : AsmCore.LinuxOsState} {ev : List TraceEvent} (h : after.trace = before.trace ++ ev) :
    stdoutDelta before after = stdoutBytesOfTrace ev ∧ stderrDelta before after = stderrBytesOfTrace ev := by
  unfold stdoutDelta stderrDelta; rw [h, List.drop_left]; exact ⟨rfl, rfl⟩

private theorem execOnly_counts {extra : List VaneEffect} (h : ∀ e ∈ extra, ∃ fd ins, e = .ane (.aneExec fd ins)) :
    aneOpenCount extra = 0 ∧ aneLoadCount extra = 0 ∧ aneCloseCount extra = 0 ∧ accelExecCount extra = extra.length := by
  induction extra with
  | nil => simp [aneOpenCount, aneLoadCount, aneCloseCount, accelExecCount]
  | cons e rest ih =>
    rcases h e (by simp) with ⟨_, _, rfl⟩
    rcases ih (fun e' he' => h e' (by simp [he'])) with ⟨h1, h2, h3, h4⟩
    simp [aneOpenCount, aneLoadCount, aneCloseCount, accelExecCount, h1, h2, h3, h4]; omega

theorem otherShmSlotsUnchanged_trans {lay : ShmSlotLayout} {s0 s1 s2 : VaneState} {activeSlot : Nat}
    (h1 : otherShmSlotsUnchanged s0 s1 lay activeSlot) (h2 : otherShmSlotsUnchanged s1 s2 lay activeSlot) :
    otherShmSlotsUnchanged s0 s2 lay activeSlot :=
  fun j hj hne => (h2 j hj hne).trans (h1 j hj hne)

theorem readShmSlice_eq_of_shmUnchanged_core {lay : ShmSlotLayout} {s0 s1 : VaneState}
    {shmBase : BitVec 64} {shmSlotIdx off len : Nat}
    (hwf : lay.numSlots * lay.slotStride ≤ lay.totalSize) (hslot : shmSlotIdx < lay.numSlots) (hfit : off + len ≤ lay.slotStride)
    (hshm0 : ∃ shm0, s0.dev.ane.shm = some shm0 ∧ shm0.totalSize = lay.totalSize)
    (hreg0 : readShmRegion s0 0 lay.totalSize = some (s0.cpu.mem.readBytes shmBase lay.totalSize))
    (hreg1 : readShmRegion s1 0 lay.totalSize = some (s1.cpu.mem.readBytes shmBase lay.totalSize))
    (hsl0 : readShmSlice s0 lay shmSlotIdx off len = some (s0.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 (shmSlotIdx * lay.slotStride + off)) len))
    (hsl1 : readShmSlice s1 lay shmSlotIdx off len = some (s1.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 (shmSlotIdx * lay.slotStride + off)) len))
    (hu : shmUnchanged s0 s1) :
    readShmSlice s1 lay shmSlotIdx off len = readShmSlice s0 lay shmSlotIdx off len := by
  rcases hshm0 with ⟨shm0, hs0, htot0⟩
  unfold shmUnchanged at hu; rw [hs0] at hu; dsimp only [] at hu
  rw [htot0, hreg0, hreg1, Option.some.injEq] at hu; rw [hsl0, hsl1]; congr 1
  have hmul : shmSlotIdx * lay.slotStride + off + len ≤ lay.totalSize := by
    have h1 := Nat.mul_le_mul_right lay.slotStride (show shmSlotIdx + 1 ≤ lay.numSlots by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  apply readBytes_eq_of_read8; intro k hk
  have hget := congrArg (fun l => l[shmSlotIdx * lay.slotStride + off + k]?) hu
  rw [List.getElem?_eq_getElem (by rw [readBytes_len]; omega), List.getElem?_eq_getElem (by rw [readBytes_len]; omega),
      Option.some.injEq, readBytes_getElem _ _ _ _ (by omega), readBytes_getElem _ _ _ _ (by omega)] at hget
  simpa [bv64_add_add_ofNat] using hget

/-- Instruction table for the 10 tag-check and slot-check/inPtr dispatch instructions. -/
@[expose] def reqDispatchInstr (offBadTag offBadSlot : BitVec 64) : Nat → Arm64.Instr
  | 0 => .ldr .W32 .W32 false .x9 (.Offset .x15 0#64)
  | 1 => .addSubImm .W64 .SUBS .xzr .x9 1#12 false
  | 2 => .bCond .NE offBadTag
  | 3 => .ldr .W32 .W32 false .x9 (.Offset .x15 0x10#64)
  | 4 => .addSubImm .W64 .SUBS .xzr .x9 2#12 false
  | 5 => .bCond .CS offBadSlot
  | 6 => .logicalShift .W64 .ORR .x15 .xzr .x28 .LSL 0
  | 7 => .cbz .W64 false .x9 0xc#64
  | 8 => .ldr .W64 .X64 false .x10 (.Offset .x19 0x80#64)
  | 9 => .addSubShift .W64 .ADD .x15 .x15 .x10 .LSL 0
  | _ => .b 0#64

/-- Compact fetch witness for request-dispatch instructions + `onnxBuildSlotDoneAndErrRespAsm`. -/
structure ReqDispatchFetches (m : Arm64.Memory) (pcTag pcSlot pcBase : Nat) (offBadTag offBadSlot : BitVec 64) : Prop where
  fetchTag  : ∀ k < 3, baseCpuProgram.fetchMem m (pcAt (pcTag + k)) = some (reqDispatchInstr offBadTag offBadSlot k)
  fetchSlot : ∀ k < 7, baseCpuProgram.fetchMem m (pcAt (pcSlot + k)) = some (reqDispatchInstr offBadTag offBadSlot (k + 3))
  resp20    : Resp20Fetches m pcBase
  hBadTag   : pcAt (pcTag + 2) + offBadTag = pcAt (pcBase + 13)
  hBadSlot  : pcAt (pcSlot + 2) + offBadSlot = pcAt (pcBase + 11)

private theorem u32_zeroExtend64_toNat (v : UInt32) : (v.toBitVec.zeroExtend 64).toNat = v.toNat := by
  have hlt : v.toBitVec.toNat < 2 ^ 64 := Nat.lt_trans v.toBitVec.isLt (by decide)
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]; rfl

private theorem u32_ofNat64_eq_zeroExtend (v : UInt32) : BitVec.ofNat 64 v.toNat = v.toBitVec.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  have hlt : v.toNat < 2 ^ 64 := Nat.lt_trans v.toBitVec.isLt (by decide)
  rw [BitVec.toNat_ofNat, u32_zeroExtend64_toNat, Nat.mod_eq_of_lt hlt]

private theorem req_bad_tag_core {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcTag pcSlot pcBase : Nat} {offBadTag offBadSlot reqBuf : BitVec 64} {tag : UInt32} {s : VaneState} {tr : List VaneEffect}
    (hTagNe : tag ≠ TAG_RUN_SLOT) (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt pcTag)
    (hF : ReqDispatchFetches s.cpu.mem pcTag pcSlot pcBase offBadTag offBadSlot)
    (hx15 : s.cpu.readReg64 .x15 = reqBuf) (hTagRd : s.cpu.mem.canRead reqBuf 4 = true) (hTag : s.cpu.mem.read32 reqBuf = tag.toBitVec)
    (hcont : ∀ s', s'.cpu.status = .Running → s'.cpu.pc = pcAt (pcBase + 14) → s'.cpu.mem = s.cpu.mem → s'.cpu.os = s.cpu.os → s'.dev = s.dev →
      s'.cpu.readReg64 .x11 = ERR_BAD_TAG.toBitVec.zeroExtend 64 → CalleeSavedEq s s' → VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hNe1 : (tag.toBitVec.zeroExtend 64 == 1#64) = false := beq_false_of_ne fun heq => hTagNe (by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; have h1 := congrArg BitVec.toNat heq; simpa [TAG_RUN_SLOT] using h1)
  refine step_ldr32 pcTag .x9 .x15 0#64 reqBuf tag.toBitVec hrun hpc (hF.fetchTag 0 (by omega)) (by rw [hx15, BitVec.add_zero]) hTagRd hTag ?_ rfl
  refine step_cmpImm (pcTag + 1) .x9 1#12 false hrun rfl (hF.fetchTag 1 (by omega)) ?_
  refine step_bCond_true (pcTag + 2) (pcBase + 13) .NE offBadTag hrun rfl (hF.fetchTag 2 (by omega))
    (by simp only [setPC_pstate_eq, setPState_pstate_eq, setPC_readReg64, readReg64_writeReg64_gpr,
          show (9#5 == 31#5) = false by decide, show (9#5 == 9#5) = true by decide,
          Bool.false_eq_true, ↓reduceIte, show BitVec.zeroExtend 64 1#12 = 1#64 by decide]
        rw [(condHolds_after_cmp64 _ _).2.1]; simp [bne, hNe1]) ?_ hF.hBadTag
  refine step_movz (pcBase + 13) .x11 5#16 0 5#64 hrun rfl (hF.resp20 13 (by omega)) ?_ rfl
  apply with_state; intro s' hs'
  exact hcont s' (by rw [hs']; exact hrun) (by rw [hs']; rfl) (by rw [hs']; rfl) (by rw [hs']; rfl) (by rw [hs'])
    (by rw [hs']; simp [readReg64_writeReg64_gpr]; rfl) (fun r hr => by rw [hs']; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [readReg64_writeReg64_gpr])

private theorem req_bad_slot_core {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcTag pcSlot pcBase : Nat} {offBadTag offBadSlot reqBuf : BitVec 64} {shmSlotIdx : UInt32} {s : VaneState} {tr : List VaneEffect}
    (hSlotGe2 : 2 ≤ shmSlotIdx.toNat) (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt pcSlot)
    (hF : ReqDispatchFetches s.cpu.mem pcTag pcSlot pcBase offBadTag offBadSlot)
    (hx15 : s.cpu.readReg64 .x15 = reqBuf) (hSlotRd : s.cpu.mem.canRead (reqBuf + 0x10#64) 4 = true) (hSlot : s.cpu.mem.read32 (reqBuf + 0x10#64) = shmSlotIdx.toBitVec)
    (hcont : ∀ s', s'.cpu.status = .Running → s'.cpu.pc = pcAt (pcBase + 14) → s'.cpu.mem = s.cpu.mem → s'.cpu.os = s.cpu.os → s'.dev = s.dev →
      s'.cpu.readReg64 .x11 = ERR_BAD_SLOT.toBitVec.zeroExtend 64 → CalleeSavedEq s s' → VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hCS : ConditionHolds .CS (AddWithCarry64 (shmSlotIdx.toBitVec.zeroExtend 64) (~~~2#64) true).2 = true := by
    rw [(condHolds_after_cmp64 _ _).2.2.1, u32_zeroExtend64_toNat]; simp only [BitVec.toNat_ofNat, decide_eq_true_eq]; omega
  refine step_ldr32 pcSlot .x9 .x15 0x10#64 (reqBuf + 0x10#64) shmSlotIdx.toBitVec hrun hpc (hF.fetchSlot 0 (by omega)) (by rw [hx15]) hSlotRd hSlot ?_ rfl
  refine step_cmpImm (pcSlot + 1) .x9 2#12 false hrun rfl (hF.fetchSlot 1 (by omega)) ?_
  refine step_bCond_true (pcSlot + 2) (pcBase + 11) .CS offBadSlot hrun rfl (hF.fetchSlot 2 (by omega))
    (by simp only [setPC_pstate_eq, setPState_pstate_eq, setPC_readReg64, readReg64_writeReg64_gpr,
          Bool.false_eq_true, ↓reduceIte, show (9#5 == 31#5) = false by decide,
          show (9#5 == 9#5) = true by decide, show BitVec.zeroExtend 64 2#12 = 2#64 by decide]; exact hCS) ?_ hF.hBadSlot
  refine step_movz (pcBase + 11) .x11 3#16 0 3#64 hrun rfl (hF.resp20 11 (by omega)) ?_ rfl
  refine step_b (pcBase + 12) (pcBase + 14) 0x8#64 hrun rfl (hF.resp20 12 (by omega)) ?_
    (by simpa [show pcBase + 12 + 2 = pcBase + 14 by omega] using pcAt_add_k (pcBase + 12) 2)
  apply with_state; intro s' hs'
  exact hcont s' (by rw [hs']; exact hrun) (by rw [hs']; rfl) (by rw [hs']; rfl) (by rw [hs']; rfl) (by rw [hs'])
    (by rw [hs']; simp [readReg64_writeReg64_gpr]; rfl) (fun r hr => by rw [hs']; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [readReg64_writeReg64_gpr])

private theorem req_valid_slot_inPtr_core {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcTag pcSlot pcBase slotStride : Nat} {offBadTag offBadSlot reqBuf shmBase : BitVec 64} {shmSlotIdx : UInt32} {s : VaneState} {tr : List VaneEffect}
    (hSlotLt2 : shmSlotIdx.toNat < 2) (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt pcSlot)
    (hF : ReqDispatchFetches s.cpu.mem pcTag pcSlot pcBase offBadTag offBadSlot)
    (hx15 : s.cpu.readReg64 .x15 = reqBuf) (hx19 : s.cpu.readReg64 .x19 = BitVec.ofNat 64 CFG_VADDR) (hx28 : s.cpu.readReg64 .x28 = shmBase)
    (hSlotRd : s.cpu.mem.canRead (reqBuf + 0x10#64) 4 = true) (hSlot : s.cpu.mem.read32 (reqBuf + 0x10#64) = shmSlotIdx.toBitVec)
    (hcfg16 : s.cpu.mem.read64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 16)) = BitVec.ofNat 64 slotStride ∧ s.cpu.mem.canRead (BitVec.ofNat 64 (CFG_VADDR + 8 * 16)) 8 = true)
    (hcont : ∀ s', s'.cpu.status = .Running → s'.cpu.pc = pcAt (pcSlot + 7) → s'.cpu.mem = s.cpu.mem → s'.cpu.os = s.cpu.os → s'.dev = s.dev →
      s'.cpu.readReg64 .x15 = shmBase + BitVec.ofNat 64 (shmSlotIdx.toNat * slotStride) → CalleeSavedEq s s' → VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hze := u32_zeroExtend64_toNat shmSlotIdx
  have hCSFalse : ConditionHolds .CS (AddWithCarry64 (shmSlotIdx.toBitVec.zeroExtend 64) (~~~2#64) true).2 = false := by
    rw [(condHolds_after_cmp64 _ _).2.2.1, hze]; simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  refine step_ldr32 pcSlot .x9 .x15 0x10#64 (reqBuf + 0x10#64) shmSlotIdx.toBitVec hrun hpc (hF.fetchSlot 0 (by omega)) (by rw [hx15]) hSlotRd hSlot ?_ rfl
  refine step_cmpImm (pcSlot + 1) .x9 2#12 false hrun rfl (hF.fetchSlot 1 (by omega)) ?_
  refine step_bCond_false (pcSlot + 2) .CS offBadSlot hrun rfl (hF.fetchSlot 2 (by omega))
    (by simp only [setPC_pstate_eq, setPState_pstate_eq, setPC_readReg64, readReg64_writeReg64_gpr,
          Bool.false_eq_true, ↓reduceIte, show (9#5 == 31#5) = false by decide,
          show (9#5 == 9#5) = true by decide, show BitVec.zeroExtend 64 2#12 = 2#64 by decide]; exact hCSFalse) ?_
  refine step_movReg (pcSlot + 3) .x15 .x28 shmBase hrun rfl (hF.fetchSlot 3 (by omega)) (by simp [readReg64_writeReg64_gpr, hx28]) ?_
  by_cases hSlot0 : shmSlotIdx.toNat = 0
  · refine step_cbz_true (pcSlot + 4) (pcSlot + 7) .x9 0xc#64 hrun rfl (hF.fetchSlot 4 (by omega))
      (by simp [readReg64_writeReg64_gpr, BitVec.eq_of_toNat_eq (by rw [hze, hSlot0]; rfl : (shmSlotIdx.toBitVec.zeroExtend 64).toNat = (0#64).toNat)]) ?_
      (by simpa [show pcSlot + 4 + 3 = pcSlot + 7 by omega] using pcAt_add_k (pcSlot + 4) 3)
    apply with_state; intro s' hs'
    exact hcont s' (by rw [hs']; exact hrun) (by rw [hs']; rfl) (by rw [hs']; rfl) (by rw [hs']; rfl) (by rw [hs'])
      (by rw [hs']; simp [readReg64_writeReg64_gpr, hSlot0]) (fun r hr => by rw [hs']; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [readReg64_writeReg64_gpr])
  · have hSlot1 : shmSlotIdx.toNat = 1 := by omega
    refine step_cbz_false (pcSlot + 4) .x9 0xc#64 hrun rfl (hF.fetchSlot 4 (by omega))
      (by simp [readReg64_writeReg64_gpr]; intro heq; have h1 := congrArg BitVec.toNat heq; rw [hze] at h1; exact hSlot0 h1) ?_
    refine step_ldr64 (pcSlot + 5) .x10 .x19 0x80#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 16)) (BitVec.ofNat 64 slotStride)
      hrun rfl (hF.fetchSlot 5 (by omega)) (by simp [readReg64_writeReg64_gpr, hx19]; exact cfgAddr16_eq) hcfg16.2 hcfg16.1 ?_ rfl
    refine step_addRegLsl (pcSlot + 6) .x15 .x15 .x10 0 (shmBase + BitVec.ofNat 64 (shmSlotIdx.toNat * slotStride))
      hrun rfl (hF.fetchSlot 6 (by omega)) (by simp [readReg64_writeReg64_gpr, hSlot1]) ?_
    apply with_state; intro s' hs'
    exact hcont s' (by rw [hs']; exact hrun) (by rw [hs']; rfl) (by rw [hs']; rfl) (by rw [hs']; rfl) (by rw [hs'])
      (by rw [hs']; simp [readReg64_writeReg64_gpr]) (fun r hr => by rw [hs']; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [readReg64_writeReg64_gpr])

/-- Server-agnostic Clause (3) `Responsive` proof shared by `Server/Request.lean` and `Spatial/Request.lean`. -/
theorem onnx_responsive_core {target : TaskStream.Target} {rawOnnx : ByteArray} {opts : CompileOnnxOpts}
    {lay : ShmSlotLayout} {reqNonNaN reqNeNorm : Bool} {nExecs pcReq pcTag pcSlot pcBase : Nat}
    {offBadTag offBadSlot reqBuf shmBase : BitVec 64}
    {ExecInv : VaneState → Prop} {SrvInv : Unit → VaneState → List VaneEffect → Prop}
    {σ : Unit} {s : VaneState} {tr : List VaneEffect} {req : OnnxServerReq} {trailing : List (BitVec 8)}
    (hLayNum : lay.numSlots = 2) (hLayInOff : lay.inOffset = 0)
    (hLayWf : lay.inOffset + lay.inBytes ≤ lay.slotStride ∧ lay.outOffset + lay.outBytes ≤ lay.slotStride)
    (hExec0 : ExecInv s) (hValidReq : validOnnxServerReq rawOnnx opts lay σ req)
    (hUnread : s.cpu.os.fs.unreadStdin = encodeOnnxServerReq req ++ trailing) (hShmPre : onnxServerShmPre lay σ req s)
    (hInvProps : ∀ s0, ExecInv s0 →
      s0.cpu.status = .Running ∧ s0.cpu.os.fs.stdinQueue = [] ∧
      s0.cpu.readReg64 .x19 = BitVec.ofNat 64 CFG_VADDR ∧ s0.cpu.readReg64 .x28 = shmBase ∧
      ReqDispatchFetches s0.cpu.mem pcTag pcSlot pcBase offBadTag offBadSlot ∧
      s0.cpu.mem.canRead reqBuf 4 = true ∧ s0.cpu.mem.canRead (reqBuf + 0x10#64) 4 = true ∧
      s0.cpu.mem.read64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 16)) = BitVec.ofNat 64 lay.slotStride ∧
      s0.cpu.mem.canRead (BitVec.ofNat 64 (CFG_VADDR + 8 * 16)) 8 = true)
    (hInvUnch : ∀ {s0 s1}, ExecInv s0 → s1.cpu.status = .Running → s1.cpu.mem = s0.cpu.mem →
      s1.cpu.os.fs = s0.cpu.os.fs → s1.dev.ane = s0.dev.ane → CalleeSavedEq s0 s1 → ExecInv s1)
    (hShmTrans : ∀ {s0 s1 s2}, ExecInv s0 → ExecInv s1 → ExecInv s2 → shmUnchanged s0 s1 → shmUnchanged s1 s2 → shmUnchanged s0 s2)
    (hShmMem : ∀ {s0 s1}, ExecInv s0 → ExecInv s1 → s1.cpu.mem = s0.cpu.mem → shmUnchanged s0 s1)
    (hShmSliceUnch : ∀ {s0 s1 slot off len}, ExecInv s0 → ExecInv s1 → shmUnchanged s0 s1 →
      slot < lay.numSlots → off + len ≤ lay.slotStride → readShmSlice s1 lay slot off len = readShmSlice s0 lay slot off len)
    (hShmInRead : ∀ {s0 slot}, ExecInv s0 → slot < 2 →
      s0.cpu.mem.canRead (shmBase + BitVec.ofNat 64 (slot * lay.slotStride)) lay.inBytes = true ∧
      readShmSlice s0 lay slot 0 lay.inBytes = some (s0.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 (slot * lay.slotStride)) lay.inBytes))
    (hMkSrvInv : ∀ {s1 tr1 extra}, ExecInv s1 → s1.cpu.pc = pcAt pcReq → s1.dev.ane = s.dev.ane →
      tr1 = tr ++ extra → aneOpenCount extra = 0 → aneCloseCount extra = 0 → SrvInv σ s1 tr1)
    (hReadHdr : ∀ {hdr : VanePacketHeader} {rest : List (BitVec 8)}, s.cpu.os.fs.unreadStdin = encodePacketHeader hdr ++ rest →
      ∀ done, (∀ sT, ExecInv sT → sT.cpu.pc = pcAt pcTag → sT.cpu.readReg64 .x15 = reqBuf →
        sT.cpu.mem.read32 reqBuf = hdr.tag.toBitVec → sT.cpu.mem.read64 (reqBuf + 8#64) = hdr.reqId.toBitVec →
        sT.cpu.os.fs.stdin.drop sT.cpu.os.fs.stdinPos = rest → sT.dev.ane = s.dev.ane → shmUnchanged s sT →
        (∃ ev, sT.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
        VaneServerStepReachesTrace target done sT tr) → VaneServerStepReachesTrace target done s tr)
    (hReadPay : ∀ {sT} {reqId : UInt64} {shmSlotIdx : UInt32} {rest : List (BitVec 8)}, ExecInv sT → sT.cpu.pc = pcAt pcTag →
      sT.cpu.readReg64 .x15 = reqBuf → sT.cpu.mem.read32 reqBuf = TAG_RUN_SLOT.toBitVec → sT.cpu.mem.read64 (reqBuf + 8#64) = reqId.toBitVec →
      sT.cpu.os.fs.stdin.drop sT.cpu.os.fs.stdinPos = encodeU32LE shmSlotIdx ++ rest →
      ∀ done, (∀ sS, ExecInv sS → sS.cpu.pc = pcAt pcSlot → sS.cpu.readReg64 .x15 = reqBuf →
        sS.cpu.mem.read64 (reqBuf + 8#64) = reqId.toBitVec → sS.cpu.mem.read32 (reqBuf + 0x10#64) = shmSlotIdx.toBitVec →
        sS.cpu.os.fs.stdin.drop sS.cpu.os.fs.stdinPos = rest → sS.dev.ane = sT.dev.ane → shmUnchanged sT sS →
        (∃ ev, sS.cpu.os.trace = sT.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
        VaneServerStepReachesTrace target done sS tr) → VaneServerStepReachesTrace target done sT tr)
    (hGuard : ∀ {sG inPtr} {frame : Array (Surface UInt16)}, ExecInv sG → sG.cpu.pc = pcAt (pcSlot + 7) → sG.cpu.readReg64 .x15 = inPtr →
      sG.cpu.mem.canRead inPtr lay.inBytes = true → sG.cpu.mem.readBytes inPtr lay.inBytes = surfacesToBytes frame →
      ∀ done, (∀ s', ExecInv s' → s'.cpu.mem = sG.cpu.mem → s'.cpu.os = sG.cpu.os → s'.dev = sG.dev → s'.cpu.readReg64 .x15 = inPtr →
        ((s'.cpu.pc = pcAt (pcBase + 7) ∧ reqNonNaN = true ∧ ¬ InputsNonNaN frame) ∨
         (s'.cpu.pc = pcAt (pcBase + 9) ∧ (reqNonNaN = false ∨ InputsNonNaN frame) ∧ reqNeNorm = true ∧ ¬ InputsNeNorm frame) ∨
         (s'.cpu.pc = pcAt (pcSlot + 38) ∧ FramePreconditionsOk reqNonNaN reqNeNorm frame)) →
        VaneServerStepReachesTrace target done s' tr) → VaneServerStepReachesTrace target done sG tr)
    (hBuildErr : ∀ {sE} {reqId : UInt64} {errCode : UInt32}, ExecInv sE → sE.cpu.pc = pcAt (pcBase + 14) →
      sE.cpu.readReg64 .x11 = errCode.toBitVec.zeroExtend 64 → sE.cpu.mem.read64 (reqBuf + 8#64) = reqId.toBitVec →
      ∀ done, (∀ s', ExecInv s' → s'.cpu.pc = pcAt pcReq → s'.cpu.os.fs = sE.cpu.os.fs → s'.dev.ane = sE.dev.ane → shmUnchanged sE s' →
        (∃ ev, s'.cpu.os.trace = sE.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = encodeErrResponse reqId errCode ∧ stderrBytesOfTrace ev = []) →
        VaneServerStepReachesTrace target done s' tr) → VaneServerStepReachesTrace target done sE tr)
    (hBuildSlotDone : ∀ {sD trD} {reqId : UInt64} {shmSlotIdx : UInt32}, ExecInv sD → sD.cpu.pc = pcAt pcBase →
      sD.cpu.readReg64 .x15 = reqBuf → sD.cpu.readReg64 .x9 = shmSlotIdx.toBitVec.zeroExtend 64 → sD.cpu.mem.read64 (reqBuf + 8#64) = reqId.toBitVec →
      ∀ done, (∀ s', ExecInv s' → s'.cpu.pc = pcAt pcReq → s'.cpu.os.fs = sD.cpu.os.fs → s'.dev.ane = sD.dev.ane → shmUnchanged sD s' →
        (∃ ev, s'.cpu.os.trace = sD.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = encodeVaneResponse (.slotDone reqId shmSlotIdx) ∧ stderrBytesOfTrace ev = []) →
        VaneServerStepReachesTrace target done s' trD) → VaneServerStepReachesTrace target done sD trD)
    (hExecFrame : ∀ {sG} {reqId : UInt64} {shmSlotIdx : UInt32} {frame : Array (Surface UInt16)}, ExecInv sG → sG.cpu.pc = pcAt (pcSlot + 38) →
      shmSlotIdx.toNat < 2 → ValidOnnxInputs rawOnnx opts frame → FramePreconditionsOk reqNonNaN reqNeNorm frame →
      sG.cpu.readReg64 .x15 = shmBase + BitVec.ofNat 64 (shmSlotIdx.toNat * lay.slotStride) →
      sG.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 (shmSlotIdx.toNat * lay.slotStride)) lay.inBytes = surfacesToBytes frame →
      sG.cpu.mem.read64 (reqBuf + 8#64) = reqId.toBitVec → sG.cpu.mem.read32 (reqBuf + 0x10#64) = shmSlotIdx.toBitVec →
      ∀ done, (∀ sD trD outSurfs, ExecInv sD → sD.cpu.pc = pcAt pcBase → sD.cpu.readReg64 .x15 = reqBuf →
        sD.cpu.readReg64 .x9 = BitVec.ofNat 64 shmSlotIdx.toNat → sD.cpu.mem.read64 (reqBuf + 8#64) = reqId.toBitVec →
        sD.cpu.os = sG.cpu.os → sD.dev = sG.dev → evalOnnxBytes rawOnnx opts frame = .ok outSurfs →
        (surfacesToBytes outSurfs).length = lay.outBytes →
        readShmSlice sD lay shmSlotIdx.toNat lay.outOffset lay.outBytes = some (surfacesToBytes outSurfs) →
        otherShmSlotsUnchanged sG sD lay shmSlotIdx.toNat →
        (∃ extra, trD = tr ++ extra ∧ extra.length = nExecs ∧ ∀ e ∈ extra, ∃ fd ins, e = .ane (.aneExec fd ins)) →
        VaneServerStepReachesTrace target done sD trD) → VaneServerStepReachesTrace target done sG tr) :
    VaneServerStepReachesTrace target (fun s1 tr1 =>
      s1.cpu.status = .Running ∧ s1.cpu.os.fs.unreadStdin = trailing ∧ stderrDelta s.cpu.os s1.cpu.os = [] ∧ aneLoadCount (tr1.drop tr.length) = 0 ∧
      match onnxServerSpecStep reqNonNaN reqNeNorm nExecs σ req with
      | .ok σ' resp expectedExecs =>
        SrvInv σ' s1 tr1 ∧ stdoutDelta s.cpu.os s1.cpu.os = encodeVaneResponse resp ∧
        accelExecCount (tr1.drop tr.length) = expectedExecs ∧ onnxServerShmPost rawOnnx opts lay σ req resp s s1
      | .reject errCode =>
        SrvInv σ s1 tr1 ∧ stdoutDelta s.cpu.os s1.cpu.os = encodeErrResponse (OnnxServerReq.reqId req) errCode ∧
        accelExecCount (tr1.drop tr.length) = 0 ∧ shmUnchanged s s1) s tr := by
  let doneReq : VaneState → List VaneEffect → Prop := fun s1 tr1 =>
    s1.cpu.status = .Running ∧ s1.cpu.os.fs.unreadStdin = trailing ∧ stderrDelta s.cpu.os s1.cpu.os = [] ∧ aneLoadCount (tr1.drop tr.length) = 0 ∧
    match onnxServerSpecStep reqNonNaN reqNeNorm nExecs σ req with
    | .ok σ' resp expectedExecs =>
      SrvInv σ' s1 tr1 ∧ stdoutDelta s.cpu.os s1.cpu.os = encodeVaneResponse resp ∧
      accelExecCount (tr1.drop tr.length) = expectedExecs ∧ onnxServerShmPost rawOnnx opts lay σ req resp s s1
    | .reject ec =>
      SrvInv σ s1 tr1 ∧ stdoutDelta s.cpu.os s1.cpu.os = encodeErrResponse (OnnxServerReq.reqId req) ec ∧
      accelExecCount (tr1.drop tr.length) = 0 ∧ shmUnchanged s s1
  have hFinishErr : ∀ {s' : VaneState} {errCode : UInt32} {ev : List TraceEvent},
      onnxServerSpecStep reqNonNaN reqNeNorm nExecs σ req = .reject errCode → ExecInv s' → s'.cpu.pc = pcAt pcReq →
      s'.cpu.os.fs.stdin.drop s'.cpu.os.fs.stdinPos = trailing → s'.dev.ane = s.dev.ane → shmUnchanged s s' →
      s'.cpu.os.trace = s.cpu.os.trace ++ ev → stdoutBytesOfTrace ev = encodeErrResponse (OnnxServerReq.reqId req) errCode →
      stderrBytesOfTrace ev = [] → VaneServerStepReachesTrace target doneReq s' tr := by
    intro s' errCode ev hStep hInv' hPc' hDrop' hAne' hShm' hTr' hOut' hErr'
    have hP := hInvProps s' hInv'; have hD := stdoutStderrDelta_app hTr'
    refine reaches_refl ⟨hP.1, by rw [unreadStdin_eq_drop_l hP.2.1, hDrop'], by simpa [hErr'] using hD.2, by simp [aneLoadCount], ?_⟩
    rw [hStep]; exact ⟨hMkSrvInv hInv' hPc' hAne' (List.append_nil tr).symm rfl rfl, by simpa [hOut'] using hD.1, by simp [accelExecCount], hShm'⟩
  cases req with
  | badTag hdr =>
    refine hReadHdr (hdr := hdr) (rest := trailing) hUnread doneReq ?_
    intro sT hInvT hPcT hx15T hTagT hReqIdT hDropT hAneT hShmT ⟨ev1, hTrT, hOutT, hErrT⟩
    have hPT := hInvProps sT hInvT
    refine req_bad_tag_core hValidReq hPT.1 hPcT hPT.2.2.2.2.1 hx15T hPT.2.2.2.2.2.1 hTagT fun sE hrunE hpcE hmemE hosE hdevE hx11E hcsE => ?_
    have hInvE := hInvUnch hInvT hrunE hmemE (by rw [hosE]) (by rw [hdevE]) hcsE
    refine hBuildErr hInvE hpcE hx11E (hmemE ▸ hReqIdT) doneReq ?_
    intro s' hInv' hPc' hFs' hAne' hShm' ⟨ev2, hTr', hOut', hErr'⟩
    exact hFinishErr (errCode := ERR_BAD_TAG) (ev := ev1 ++ ev2) rfl hInv' hPc'
      (by rw [hFs', hosE]; exact hDropT) (hAne'.trans (by rw [hdevE]; exact hAneT))
      (hShmTrans hExec0 hInvT hInv' hShmT (hShmTrans hInvT hInvE hInv' (hShmMem hInvT hInvE hmemE) hShm'))
      (by rw [hTr', hosE, hTrT, List.append_assoc]) (by rw [stdoutBytes_app, hOutT, hOut']; rfl) (by rw [stderrBytes_app, hErrT, hErr']; rfl)
  | badSlot reqId shmSlotIdx =>
    have hSlotGe2 : 2 ≤ shmSlotIdx.toNat := by simpa [validOnnxServerReq, hLayNum] using hValidReq
    have hEnc : encodeOnnxServerReq (.badSlot reqId shmSlotIdx) ++ trailing =
        encodePacketHeader { tag := TAG_RUN_SLOT, reqId := reqId } ++ (encodeU32LE shmSlotIdx ++ trailing) := by simp [encodeOnnxServerReq, encodeVaneRequest, List.append_assoc]
    refine hReadHdr (hdr := { tag := TAG_RUN_SLOT, reqId := reqId }) (rest := encodeU32LE shmSlotIdx ++ trailing) (hEnc ▸ hUnread) doneReq ?_
    intro sT hInvT hPcT hx15T hTagT hReqIdT hDropT hAneT hShmT ⟨ev1, hTrT, hOutT, hErrT⟩
    refine hReadPay hInvT hPcT hx15T hTagT hReqIdT hDropT doneReq ?_
    intro sS hInvS hPcS hx15S hReqIdS hSlotS hDropS hAneS hShmS ⟨ev2, hTrS, hOutS, hErrS⟩
    have hPS := hInvProps sS hInvS
    refine req_bad_slot_core hSlotGe2 hPS.1 hPcS hPS.2.2.2.2.1 hx15S hPS.2.2.2.2.2.2.1 hSlotS fun sE hrunE hpcE hmemE hosE hdevE hx11E hcsE => ?_
    have hInvE := hInvUnch hInvS hrunE hmemE (by rw [hosE]) (by rw [hdevE]) hcsE
    refine hBuildErr hInvE hpcE hx11E (hmemE ▸ hReqIdS) doneReq ?_
    intro s' hInv' hPc' hFs' hAne' hShm' ⟨ev3, hTr', hOut', hErr'⟩
    have hShm0S := hShmTrans hExec0 hInvT hInvS hShmT hShmS
    exact hFinishErr (errCode := ERR_BAD_SLOT) (ev := ev1 ++ ev2 ++ ev3) rfl hInv' hPc'
      (by rw [hFs', hosE]; exact hDropS) (hAne'.trans (by rw [hdevE]; exact hAneS.trans hAneT))
      (hShmTrans hExec0 hInvS hInv' hShm0S (hShmTrans hInvS hInvE hInv' (hShmMem hInvS hInvE hmemE) hShm'))
      (by rw [hTr', hosE, hTrS, hTrT]; simp [List.append_assoc])
      (by rw [stdoutBytes_app, stdoutBytes_app, hOutT, hOutS, hOut']; rfl) (by rw [stderrBytes_app, stderrBytes_app, hErrT, hErrS, hErr']; rfl)
  | runSlot reqId shmSlotIdx frame =>
    rcases hValidReq with ⟨hSlotLtN, hValidFrame, _⟩
    have hSlotLt2 : shmSlotIdx.toNat < 2 := by rw [hLayNum] at hSlotLtN; exact hSlotLtN
    have hEnc : encodeOnnxServerReq (.runSlot reqId shmSlotIdx frame) ++ trailing =
        encodePacketHeader { tag := TAG_RUN_SLOT, reqId := reqId } ++ (encodeU32LE shmSlotIdx ++ trailing) := by simp [encodeOnnxServerReq, encodeVaneRequest, List.append_assoc]
    refine hReadHdr (hdr := { tag := TAG_RUN_SLOT, reqId := reqId }) (rest := encodeU32LE shmSlotIdx ++ trailing) (hEnc ▸ hUnread) doneReq ?_
    intro sT hInvT hPcT hx15T hTagT hReqIdT hDropT hAneT hShmT ⟨ev1, hTrT, hOutT, hErrT⟩
    refine hReadPay hInvT hPcT hx15T hTagT hReqIdT hDropT doneReq ?_
    intro sS hInvS hPcS hx15S hReqIdS hSlotS hDropS hAneS hShmS ⟨ev2, hTrS, hOutS, hErrS⟩
    have hShm0S := hShmTrans hExec0 hInvT hInvS hShmT hShmS
    have hTr0S : sS.cpu.os.trace = s.cpu.os.trace ++ (ev1 ++ ev2) := by rw [hTrS, hTrT, List.append_assoc]
    have hOut0S : stdoutBytesOfTrace (ev1 ++ ev2) = [] := by rw [stdoutBytes_app, hOutT, hOutS]; rfl
    have hErr0S : stderrBytesOfTrace (ev1 ++ ev2) = [] := by rw [stderrBytes_app, hErrT, hErrS]; rfl
    have hAne0S : sS.dev.ane = s.dev.ane := hAneS.trans hAneT
    have hPS := hInvProps sS hInvS
    refine req_valid_slot_inPtr_core hSlotLt2 hPS.1 hPcS hPS.2.2.2.2.1 hx15S hPS.2.2.1 hPS.2.2.2.1 hPS.2.2.2.2.2.2.1 hSlotS hPS.2.2.2.2.2.2.2
      fun sG0 hrunG0 hPcG0 hMemG0 hOsG0 hDevG0 hx15G0 hcsG0 => ?_
    have hInvG0 := hInvUnch hInvS hrunG0 hMemG0 (by rw [hOsG0]) (by rw [hDevG0]) hcsG0
    have hInRead := hShmInRead hInvG0 hSlotLt2
    have hInBytesEq : sG0.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 (shmSlotIdx.toNat * lay.slotStride)) lay.inBytes = surfacesToBytes frame := by
      have hSl := hShmSliceUnch hExec0 hInvS hShm0S hSlotLtN hLayWf.1
      rw [hShmPre, hLayInOff, (hShmInRead hInvS hSlotLt2).2, Option.some.injEq] at hSl; rw [hMemG0]; exact hSl
    refine hGuard hInvG0 hPcG0 hx15G0 hInRead.1 hInBytesEq doneReq ?_
    intro sG hInvG hMemG hOsG hDevG hx15G hBranch
    have hMemGS : sG.cpu.mem = sS.cpu.mem := hMemG.trans hMemG0
    have hOsGS : sG.cpu.os = sS.cpu.os := hOsG.trans hOsG0
    have hDevGS : sG.dev = sS.dev := hDevG.trans hDevG0
    have hSendGuardErr : ∀ {kStub : Nat} {imm16 : BitVec 16} {offBr : BitVec 64} {errCode : UInt32},
        onnxServerSpecStep reqNonNaN reqNeNorm nExecs σ (.runSlot reqId shmSlotIdx frame) = .reject errCode → sG.cpu.pc = pcAt (pcBase + kStub) →
        baseCpuProgram.fetchMem sG.cpu.mem (pcAt (pcBase + kStub)) = some (.moveWide .W64 .MOVZ .x11 imm16 0) →
        baseCpuProgram.fetchMem sG.cpu.mem (pcAt (pcBase + kStub + 1)) = some (.b offBr) →
        imm16.zeroExtend 64 = errCode.toBitVec.zeroExtend 64 → pcAt (pcBase + kStub + 1) + offBr = pcAt (pcBase + 14) →
        VaneServerStepReachesTrace target doneReq sG tr := by
      intro kStub imm16 offBr errCode hStepEq hPcStub fMov fBr hImm hDst
      refine step_movz (pcBase + kStub) .x11 imm16 0 (errCode.toBitVec.zeroExtend 64) (hInvProps sG hInvG).1 hPcStub fMov ?_ (by simpa using hImm)
      refine step_b (pcBase + kStub + 1) (pcBase + 14) offBr (hInvProps sG hInvG).1 rfl fBr ?_ hDst
      apply with_state; intro sE hsE
      have hMemES : sE.cpu.mem = sS.cpu.mem := by rw [hsE]; exact hMemGS
      have hInvE : ExecInv sE := hInvUnch (s1 := sE) hInvG (by rw [hsE]; exact (hInvProps sG hInvG).1) (by rw [hsE]; rfl) (by rw [hsE]; rfl) (by rw [hsE])
        (fun r hr => by rw [hsE]; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [readReg64_writeReg64_gpr])
      refine hBuildErr (reqId := reqId) (errCode := errCode) hInvE (by rw [hsE]; rfl) (by rw [hsE]; simp [readReg64_writeReg64_gpr]) (hMemES ▸ hReqIdS) doneReq ?_
      intro s' hInv' hPc' hFs' hAne' hShm' ⟨ev3, hTr', hOut', hErr'⟩
      exact hFinishErr (errCode := errCode) (ev := (ev1 ++ ev2) ++ ev3) hStepEq hInv' hPc'
        (by rw [hFs', hsE]; change sG.cpu.os.fs.stdin.drop sG.cpu.os.fs.stdinPos = trailing; rw [hOsGS]; exact hDropS)
        (hAne'.trans (by rw [hsE]; exact (by rw [hDevGS]; exact hAne0S)))
        (hShmTrans hExec0 hInvS hInv' hShm0S (hShmTrans hInvS hInvE hInv' (hShmMem hInvS hInvE hMemES) hShm'))
        (by rw [hTr', hsE]; change sG.cpu.os.trace ++ ev3 = _; rw [hOsGS, hTr0S, List.append_assoc])
        (by rw [stdoutBytes_app, hOut0S, hOut']; rfl) (by rw [stderrBytes_app, hErr0S, hErr']; rfl)
    have hFG := (hInvProps sG hInvG).2.2.2.2.1.resp20
    rcases hBranch with ⟨hPcG, hReqNan, hNotNan⟩ | ⟨hPcG, hNanOk, hReqNe, hNotNe⟩ | ⟨hPcG, hFP⟩
    · have hStep : onnxServerSpecStep reqNonNaN reqNeNorm nExecs σ (.runSlot reqId shmSlotIdx frame) = .reject ERR_FP16_NAN := by
        have hf : inputsNonNaNBool frame = false := by cases hb : inputsNonNaNBool frame with | false => rfl | true => exact absurd ((inputsNonNaNBool_iff_inputsNonNaN frame).mp hb) hNotNan
        unfold onnxServerSpecStep; simp [hReqNan, hf]
      exact hSendGuardErr hStep hPcG (hFG 7 (by omega)) (by simpa [Nat.add_assoc, resp20Instr] using hFG 8 (by omega)) rfl
        (by simpa [show pcBase + 7 + 1 + 6 = pcBase + 14 by omega] using pcAt_add_k (pcBase + 7 + 1) 6)
    · have hStep : onnxServerSpecStep reqNonNaN reqNeNorm nExecs σ (.runSlot reqId shmSlotIdx frame) = .reject ERR_FP16_NENORM := by
        have hnc : (reqNonNaN && !inputsNonNaNBool frame) = false := hNanOk.elim (fun hf => by simp [hf]) (fun hok => by simp [(inputsNonNaNBool_iff_inputsNonNaN frame).mpr hok])
        have hf : inputsNeNormBool frame = false := by cases hb : inputsNeNormBool frame with | false => rfl | true => exact absurd ((inputsNeNormBool_iff_inputsNeNorm frame).mp hb) hNotNe
        unfold onnxServerSpecStep; simp [hnc, hReqNe, hf]
      exact hSendGuardErr hStep hPcG (hFG 9 (by omega)) (by simpa [Nat.add_assoc, resp20Instr] using hFG 10 (by omega)) rfl
        (by simpa [show pcBase + 9 + 1 + 4 = pcBase + 14 by omega] using pcAt_add_k (pcBase + 9 + 1) 4)
    · have hStepEq : onnxServerSpecStep reqNonNaN reqNeNorm nExecs σ (.runSlot reqId shmSlotIdx frame) = .ok () (.slotDone reqId shmSlotIdx) nExecs := by
        have h1 : (reqNonNaN && !inputsNonNaNBool frame) = false := by cases hnn : reqNonNaN with | false => rfl | true => simp [(inputsNonNaNBool_iff_inputsNonNaN frame).mpr (hFP.1 hnn)]
        have h2 : (reqNeNorm && !inputsNeNormBool frame) = false := by cases hne : reqNeNorm with | false => rfl | true => simp [(inputsNeNormBool_iff_inputsNeNorm frame).mpr (hFP.2 hne)]
        unfold onnxServerSpecStep; simp [h1, h2]
      refine hExecFrame hInvG hPcG hSlotLt2 hValidFrame hFP hx15G (by rw [hMemG]; exact hInBytesEq) (hMemGS ▸ hReqIdS) (hMemGS ▸ hSlotS) doneReq ?_
      intro sD trD outSurfs hInvD hPcD hx15D hx9D hReqIdD hOsD hDevD hEvalOk hOutLen hOutSliceD hOtherGD ⟨extra, hTrEq, hExLen, hExAll⟩
      refine hBuildSlotDone hInvD hPcD hx15D (hx9D.trans (u32_ofNat64_eq_zeroExtend shmSlotIdx)) hReqIdD doneReq ?_
      intro s' hInv' hPc' hFs' hAne' hShmD' ⟨ev3, hTr', hOut', hErr'⟩
      rcases execOnly_counts hExAll with ⟨hExOpen, hExLoad, hExClose, hExExec⟩
      have hP' := hInvProps s' hInv'
      have hTrFinal : s'.cpu.os.trace = s.cpu.os.trace ++ ((ev1 ++ ev2) ++ ev3) := by rw [hTr', hOsD, hOsGS, hTr0S, List.append_assoc]
      have hD := stdoutStderrDelta_app hTrFinal
      have hShm0G := hShmTrans hExec0 hInvS hInvG hShm0S (hShmMem hInvS hInvG hMemGS)
      have hOtherAll : otherShmSlotsUnchanged s s' lay shmSlotIdx.toNat :=
        otherShmSlotsUnchanged_trans (fun j hj _ => hShmSliceUnch hExec0 hInvG hShm0G hj (by omega))
          (otherShmSlotsUnchanged_trans hOtherGD (fun j hj _ => hShmSliceUnch hInvD hInv' hShmD' hj (by omega)))
      refine reaches_refl ⟨hP'.1, by rw [unreadStdin_eq_drop_l hP'.2.1, hFs', hOsD, hOsGS]; exact hDropS,
        by rw [hD.2, stderrBytes_app, hErr0S, hErr']; rfl,
        by rw [hTrEq]; change aneLoadCount ((tr ++ extra).drop tr.length) = 0; rw [List.drop_left]; exact hExLoad, ?_⟩
      rw [hStepEq]
      refine ⟨hMkSrvInv hInv' hPc' (by rw [hAne', hDevD, hDevGS]; exact hAne0S) hTrEq hExOpen hExClose,
        by rw [hD.1, stdoutBytes_app, hOut0S, hOut']; rfl,
        by rw [hTrEq]; change accelExecCount ((tr ++ extra).drop tr.length) = nExecs; rw [List.drop_left, hExExec, hExLen],
        ⟨outSurfs, hEvalOk, hOutLen, by rw [hShmSliceUnch hInvD hInv' hShmD' hSlotLtN hLayWf.2, hOutSliceD], hOtherAll⟩⟩

end Vane.Proofs.Elf.Core.OnnxRequestComb
