module

public import Vane.Proofs.Elf.SpatialServerInv
import all Vane.Proofs.Elf.SpatialServerDecode
import all Vane.Proofs.Elf.SpatialServerLayout
import all Vane.Proofs.Elf.Decode
import all Vane.Proofs.Elf.Plan
import Vane.Proofs.Elf.ServerStepComb
import Vane.Proofs.Elf.ServerSyscalls
import Vane.Proofs.Elf.ServerInv

public section

/-!
# Spatial-Tile `VaneServer` Relational Pipe I/O Loops (`Vane.Proofs.Elf.SpatialServerIo`)

Proves the three relational pipe I/O loops of `spatialServerStartAsmItems` under arbitrary partial
`read`/`write` splits and finite demonic `-EINTR` budgets:
1. `sp_read_hdr_loop_full` (`pcAt 61 → 78`), `sp_read_hdr_loop_eof` (`61 → 235`),
   `sp_read_hdr_loop_trunc` (`61 → 237`).
2. `sp_read_payload_loop_full` (`pcAt 84 → 97`), `sp_read_payload_loop_trunc` (`84 → 237`).
3. `sp_write_resp_loop_run` (`pcAt 222 → 56`).
-/

namespace Vane.Proofs.Elf.SpatialServerIo

open AsmCore
open AsmCore.Process
open Arm64
open Vane.Spec
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Elf
open Vane.Proofs.Elf.Decode
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerSyscalls
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.SpatialServerDecode
open Vane.Proofs.Elf.SpatialServerLayout
open Vane.Proofs.Elf.SpatialServerLoader
open Vane.Proofs.Elf.SpatialServerInv

private theorem fetch_sp_eq {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {m : Arm64.Memory} (hmem : SpatialMemOk P ctx m)
    {idx : Nat} (hidx : idx < SP_START_INSTR_COUNT) {i : Arm64.Instr}
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = i) :
    baseCpuProgram.fetchMem m (pcAt idx) = some i :=
  heq ▸ hmem.codeLoaded.fetch idx hidx

-- ============================================================================
-- 1. `read_hdr_loop` (`pcAt 61`): Complete 16B, Clean EOF, Truncated Header
-- ============================================================================

theorem sp_read_hdr_loop_full {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {loaded : Nat} {shmBase : BitVec 64}
    (n : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {got rem : Nat} {chunk rest : List (BitVec 8)},
      s.dev.eintrBudget + rem ≤ n →
      got + rem = 16 →
      chunk.length = rem →
      SpatialExecInv P ctx s loaded shmBase →
      s.cpu.pc = pcAt 61 →
      s.cpu.readReg64 Reg.x15 = spBssAddr P.L P.L.reqBufBssOff →
      s.cpu.readReg64 Reg.x9 = spBssAddr P.L (P.L.reqBufBssOff + got) →
      s.cpu.readReg64 Reg.x10 = BitVec.ofNat 64 rem →
      s.cpu.readReg64 Reg.x11 = BitVec.ofNat 64 got →
      s.cpu.readReg64 Reg.x14 = -EINTR →
      s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = chunk ++ rest →
      (∀ s',
        SpatialExecInv P ctx s' loaded shmBase →
        s'.cpu.pc = pcAt 78 →
        s'.cpu.readReg64 Reg.x15 = spBssAddr P.L P.L.reqBufBssOff →
        s'.cpu.mem.readBytes (spBssAddr P.L (P.L.reqBufBssOff + got)) rem = chunk →
        (∀ a, (∀ j < rem, a ≠ spBssAddr P.L (P.L.reqBufBssOff + got + j)) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os.fs.stdin.drop s'.cpu.os.fs.stdinPos = rest →
        s'.dev.ane = s.dev.ane →
        (∃ ev, s'.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s tr got rem chunk rest hmeas hsum hclen hinv hpc hx15 hx9 hx10 hx11 hx14 hdrop hcont
    cases rem with
    | zero =>
      have hcnil : chunk = [] := List.eq_nil_of_length_eq_zero hclen; subst hcnil
      refine sp_cbz_true 61 78 .x10 0x44#64 hinv.running hpc hinv.memOk.codeLoaded hx10 ?_
      exact hcont _ (spatialExecInv_of_unchanged hinv hinv.running rfl rfl rfl (fun _ _ => rfl)) rfl hx15 rfl (fun _ _ => rfl) (by simpa using hdrop) rfl ⟨[], by simp, rfl, rfl⟩
    | succ rem' =>
      have hB := spBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl; have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
      refine sp_cbz_false 61 .x10 0x44#64 hinv.running hpc hinv.memOk.codeLoaded
        (by rw [hx10]; exact bss_addr_ne_of_disjoint (a := rem' + 1) (b := 0) (by omega) (by omega) (by decide)) ?_
      refine sp_movz 62 .x0 0#16 0 0#64 hinv.running rfl hinv.memOk.codeLoaded ?_
      refine sp_movReg 63 .x1 .x9 (spBssAddr P.L (P.L.reqBufBssOff + got)) hinv.running rfl hinv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hx9]) ?_
      refine sp_movReg 64 .x2 .x10 (BitVec.ofNat 64 (rem' + 1)) hinv.running rfl hinv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hx10]) ?_
      refine sp_movz 65 .x8 63#16 0 SYS_READ hinv.running rfl hinv.memOk.codeLoaded ?_
      apply srv_with_state; intro sPre hsPre
      have hPre_run : sPre.cpu.status = .Running := by rw [hsPre]; simp [hinv.running]
      have hPre_pc : sPre.cpu.pc = pcAt 66 := by rw [hsPre]; simp
      have hPre_memEq : sPre.cpu.mem = s.cpu.mem := by rw [hsPre]; simp
      have hPre_mem : SpatialMemOk P ctx sPre.cpu.mem := by rw [hPre_memEq]; exact hinv.memOk
      have hPre_os : sPre.cpu.os = s.cpu.os := by rw [hsPre]; simp
      have hPre_dev : sPre.dev = s.dev := by rw [hsPre]
      have hPre_x1 : sPre.cpu.readReg64 Reg.x1 = spBssAddr P.L (P.L.reqBufBssOff + got) := by rw [hsPre]; simp [readReg64_writeReg64_gpr]
      have hPre_x2 : sPre.cpu.readReg64 Reg.x2 = BitVec.ofNat 64 (rem' + 1) := by rw [hsPre]; simp [readReg64_writeReg64_gpr]
      rcases hinv.fd0 with ⟨d0, hd0, hdk0, hdr0⟩
      have hNonEmpty : (sPre.cpu.os.fs.stdin.drop sPre.cpu.os.fs.stdinPos).isEmpty = false := by
        rw [hPre_os, hdrop]; cases hc : chunk with | nil => simp [hc] at hclen | cons _ _ => rfl
      refine step_srv_read_pipe_avail (idx := 66) (desc := d0) hPre_run hPre_pc
        (hPre_pc ▸ fetch_sp_eq hPre_mem (idx := 66) (by decide) rfl)
        (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
        (by rw [hPre_os]; exact hd0) hdk0 hdr0
        (by rw [hPre_x1, hPre_x2]; unfold spBssAddr; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
        (by rw [hPre_x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact Nat.lt_min.mpr ⟨Nat.succ_pos _, by decide⟩)
        hNonEmpty
        (fun k _ hk2 => by
          rw [hPre_x1, hPre_memEq]
          have hkle : k ≤ rem' + 1 := by
            rw [hPre_x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hk2
            exact Nat.le_trans hk2 (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _))
          exact hinv.memOk.canWrite_bss (by omega)) ?_ ?_
      · intro hbud sve' _
        apply srv_with_state; intro sE hsE
        have hE_run : sE.cpu.status = .Running := by rw [hsE]; simp [hPre_run]
        have hE_mem : SpatialMemOk P ctx sE.cpu.mem := by rw [hsE]; simp [hPre_memEq, hinv.memOk]
        have hE_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 →
            sE.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h8 => by
          rw [hsE, hsPre]; by_cases h31 : r = 31#5; · subst h31; rfl
          · simp [syscallRetState_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
              beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h8]
        have hE_x0 : sE.cpu.readReg64 .x0 = -EINTR := by rw [hsE]; simp [syscallRetState_readReg64]
        refine sp_cmpReg 67 .x0 .x14 hE_run (by rw [hsE]; rfl) hE_mem.codeLoaded ?_
        refine sp_bCond_true 68 61 .EQ 0xffffffffffffffe4#64 (by simp [hE_run]) rfl (by simpa using hE_mem.codeLoaded)
          (by simp [(condHolds_after_cmp64 _ _).1, hE_x0, hE_reg 14#5 (by decide) (by decide) (by decide) (by decide), hx14]) ?_
        apply srv_with_state; intro sL hsL
        have hL_mem : sL.cpu.mem = s.cpu.mem := by rw [hsL, hsE]; simp [hPre_memEq]
        have hL_os : sL.cpu.os = s.cpu.os := by rw [hsL, hsE]; simp [hPre_os]
        refine ih (sL.dev.eintrBudget + (rem' + 1))
          (by rw [hsL, hsE, hPre_dev]; rw [hPre_dev] at hbud; simp [VaneDeviceState.consumeEintr]; omega)
          (got := got) (rem := rem' + 1) (chunk := chunk) (rest := rest)
          (Nat.le_refl _) hsum hclen
          (spatialExecInv_of_unchanged hinv (by rw [hsL]; simp [hE_run]) hL_mem (by rw [hL_os])
            (by rw [hsL, hsE, hPre_dev]; rfl)
            (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsL, hE_reg]))
          (by rw [hsL]; simp)
          (by rw [hsL]; simp [hE_reg 15#5 (by decide) (by decide) (by decide) (by decide), hx15])
          (by rw [hsL]; simp [hE_reg 9#5 (by decide) (by decide) (by decide) (by decide), hx9])
          (by rw [hsL]; simp [hE_reg 10#5 (by decide) (by decide) (by decide) (by decide), hx10])
          (by rw [hsL]; simp [hE_reg 11#5 (by decide) (by decide) (by decide) (by decide), hx11])
          (by rw [hsL]; simp [hE_reg 14#5 (by decide) (by decide) (by decide) (by decide), hx14])
          (by rw [hL_os]; exact hdrop) ?_
        intro s' hinv' hpc' hx15' hrb' hdisj' hdrop' hane' ⟨ev, htr', ho', he'⟩
        exact hcont s' hinv' hpc' hx15' hrb' (fun a ha => (hdisj' a ha).trans (by rw [hL_mem]))
          hdrop' (hane'.trans (by rw [hsL, hsE, hPre_dev]; rfl)) ⟨ev, by rw [htr', hL_os], ho', he'⟩
      · intro k hk1 hk2 sve' _
        have hkle : k ≤ rem' + 1 := by
          rw [hPre_x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hk2
          exact Nat.le_trans hk2 (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _))
        have htakeEq : (sPre.cpu.os.fs.stdin.drop sPre.cpu.os.fs.stdinPos).take k = chunk.take k := by
          rw [hPre_os, hdrop, List.take_append_of_le_length (by omega)]
        have htkLen : (chunk.take k).length = k := List.length_take_of_le (by omega)
        apply srv_with_state; intro sR hsR
        have hR_run : sR.cpu.status = .Running := by rw [hsR]; simp [hPre_run]
        have hR_memEq : sR.cpu.mem = s.cpu.mem.writeBytes (spBssAddr P.L (P.L.reqBufBssOff + got)) (chunk.take k) := by
          rw [hsR]; simp [hPre_memEq, hPre_x1, htakeEq]
        have hR_mem : SpatialMemOk P ctx sR.cpu.mem := by
          rw [hR_memEq]; exact hinv.memOk.writeBytes (chunk.take k) (by rw [htkLen]; exact hinv.memOk.canWrite_bss (by omega))
        have hR_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 →
            sR.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h8 => by
          rw [hsR, hsPre]; by_cases h31 : r = 31#5; · subst h31; rfl
          · simp [syscallRetState_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
              beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h8]
        have hR_x0 : sR.cpu.readReg64 .x0 = BitVec.ofNat 64 k := by rw [hsR]; simp [syscallRetState_readReg64]
        have hkNeEintr : (BitVec.ofNat 64 k == -EINTR) = false := beq_false_of_ne fun heq => by
          have := congrArg BitVec.toNat heq; have hE : (-EINTR : BitVec 64).toNat = 2 ^ 64 - 4 := by decide
          rw [hE, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; omega
        have hkNe0 : BitVec.ofNat 64 k ≠ 0#64 := bss_addr_ne_of_disjoint (a := k) (b := 0) (by omega) (by omega) (by decide)
        refine sp_cmpReg 67 .x0 .x14 hR_run (by rw [hsR]; rfl) hR_mem.codeLoaded ?_
        refine sp_bCond_false 68 .EQ 0xffffffffffffffe4#64 (by simp [hR_run]) rfl (by simpa using hR_mem.codeLoaded)
          (by simp [(condHolds_after_cmp64 _ _).1, hR_x0, hR_reg 14#5 (by decide) (by decide) (by decide) (by decide), hx14, hkNeEintr]) ?_
        refine sp_cbz_false 69 .x0 0x1c#64 (by simp [hR_run]) rfl (by simpa using hR_mem.codeLoaded) (by simp [hR_x0, hkNe0]) ?_
        refine sp_cmpImm 70 .x0 0#12 false (by simp [hR_run]) rfl (by simpa using hR_mem.codeLoaded) ?_
        refine sp_bCond_false 71 .LT 0x298#64 (by simp [hR_run]) rfl (by simpa using hR_mem.codeLoaded)
          (by simpa [hR_x0] using condHolds_lt_of_lt_2_63 (v := BitVec.ofNat 64 k) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)) ?_
        refine sp_addRegLsl 72 .x9 .x9 .x0 0 (spBssAddr P.L (P.L.reqBufBssOff + (got + k)))
          (by simp [hR_run]) rfl (by simpa using hR_mem.codeLoaded)
          (by simp [hR_x0, hR_reg 9#5 (by decide) (by decide) (by decide) (by decide), hx9, spBssAddr_add, Nat.add_assoc]) ?_
        refine sp_addRegLsl 73 .x11 .x11 .x0 0 (BitVec.ofNat 64 (got + k))
          (by simp [hR_run]) rfl (by simpa using hR_mem.codeLoaded)
          (by simp [readReg64_writeReg64_gpr, hR_x0, hR_reg 11#5 (by decide) (by decide) (by decide) (by decide), hx11, bv64_add_ofNat]) ?_
        refine sp_subReg 74 .x10 .x10 .x0 (BitVec.ofNat 64 (rem' + 1 - k))
          (by simp [hR_run]) rfl (by simpa using hR_mem.codeLoaded)
          (by simp [readReg64_writeReg64_gpr, hR_x0, hR_reg 10#5 (by decide) (by decide) (by decide) (by decide), hx10, bv64_sub_ofNat hkle (by omega)]) ?_
        refine sp_b 75 61 0xffffffffffffffc8#64 (by simp [hR_run]) rfl (by simpa using hR_mem.codeLoaded) ?_
        apply srv_with_state; intro sNext hsNext
        have hNext_os : sNext.cpu.os = (s.cpu.os.setFs ({ s.cpu.os.fs with stdinPos := s.cpu.os.fs.stdinPos + k }.setFd 0#64 (some { d0 with offset := s.cpu.os.fs.stdinPos + k }))).appendTrace (TraceEvent.ofStdinBytes (chunk.take k)) := by
          rw [hsNext, hsR]; simp only [setPC_os, writeReg64_os, setPState_os, syscallRetState_os]; rw [htakeEq, hPre_os]
        have hNext_inv : SpatialExecInv P ctx sNext loaded shmBase :=
          spatialExecInv_after_reqBuf_write hinv (off := got) (chunk := chunk.take k) (desc := d0)
            (newPos := s.cpu.os.fs.stdinPos + k) (by omega)
            (by rw [hsNext]; simp [hR_run]) (by rw [hsNext]; simpa using hR_memEq) hNext_os (by rw [hsNext, hsR, hPre_dev]) hdk0 hdr0
            (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsNext, readReg64_writeReg64_gpr, hR_reg])
        have hNext_drop : sNext.cpu.os.fs.stdin.drop sNext.cpu.os.fs.stdinPos = chunk.drop k ++ rest := by
          rw [hNext_os]; simp only [appendTrace_fs, setFs_fs, FsState.setFd]
          rw [← List.drop_drop, hdrop, List.drop_append_of_le_length (by omega)]
        have hNext_outErr := traceBytes_ofStdinBytes (chunk.take k)
        refine ih (sNext.dev.eintrBudget + (rem' + 1 - k))
          (by rw [hsNext, hsR, hPre_dev]; omega)
          (got := got + k) (rem := rem' + 1 - k) (chunk := chunk.drop k) (rest := rest)
          (Nat.le_refl _) (by omega) (by simp [hclen]) hNext_inv (by rw [hsNext]; simp)
          (by rw [hsNext]; simp [readReg64_writeReg64_gpr, hR_reg 15#5 (by decide) (by decide) (by decide) (by decide), hx15])
          (by rw [hsNext]; simp [readReg64_writeReg64_gpr])
          (by rw [hsNext]; simp [readReg64_writeReg64_gpr])
          (by rw [hsNext]; simp [readReg64_writeReg64_gpr])
          (by rw [hsNext]; simp [readReg64_writeReg64_gpr, hR_reg 14#5 (by decide) (by decide) (by decide) (by decide), hx14])
          hNext_drop ?_
        intro s' hinv' hpc' hx15' hrb' hdisj' hdrop' hane' ⟨ev, htr', ho', he'⟩
        have hrbFull : s'.cpu.mem.readBytes (spBssAddr P.L (P.L.reqBufBssOff + got)) (rem' + 1) = chunk := by
          have hsp : rem' + 1 = k + (rem' + 1 - k) := by omega
          rw [hsp, readBytes_append_split, spBssAddr_add, show P.L.reqBufBssOff + got + k = P.L.reqBufBssOff + (got + k) by omega, hrb']
          have hfirst : s'.cpu.mem.readBytes (spBssAddr P.L (P.L.reqBufBssOff + got)) k = chunk.take k := by
            have hrb0 : sNext.cpu.mem.readBytes (spBssAddr P.L (P.L.reqBufBssOff + got)) k = chunk.take k := by
              rw [hsNext]; simp only [setPC_mem, writeReg64_mem, setPState_mem, hR_memEq]
              simpa [htkLen] using writeBytes_readBytes_eq s.cpu.mem (spBssAddr P.L (P.L.reqBufBssOff + got)) (chunk.take k) (by omega)
            rw [← hrb0]; apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
            intro i hi1 _; have hi : i < k := by rw [readBytes_len] at hi1; exact hi1
            rw [readBytes_getElem _ _ _ i hi, readBytes_getElem _ _ _ i hi, spBssAddr_add]
            exact hdisj' _ (fun j hj heq => by
              have := congrArg BitVec.toNat heq; unfold spBssAddr at this
              rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega)
          rw [hfirst, List.take_append_drop]
        refine hcont s' hinv' hpc' hx15' hrbFull ?_ hdrop'
          (hane'.trans (by rw [hsNext, hsR, hPre_dev]))
          ⟨TraceEvent.ofStdinBytes (chunk.take k) ++ ev, by rw [htr', hNext_os]; simp [List.append_assoc],
            by rw [stdoutBytesOfTrace_append, hNext_outErr.1, ho']; rfl,
            by rw [stderrBytesOfTrace_append, hNext_outErr.2, he']; rfl⟩
        intro a ha
        rw [hdisj' a (fun j hj => ha (k + j) (by omega) ∘ fun h => by rw [h]; congr 1; omega), hsNext]
        simp only [setPC_mem, writeReg64_mem, setPState_mem, hR_memEq]
        exact writeBytes_read8_disjoint s.cpu.mem _ fun j hj heq =>
          ha j (by rw [htkLen] at hj; omega) (by rw [heq, spBssAddr_add])

theorem sp_read_hdr_loop_eof {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {loaded : Nat} {shmBase : BitVec 64}
    (budget : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect},
      s.dev.eintrBudget ≤ budget →
      SpatialExecInv P ctx s loaded shmBase →
      s.cpu.pc = pcAt 61 →
      s.cpu.readReg64 Reg.x9 = spBssAddr P.L P.L.reqBufBssOff →
      s.cpu.readReg64 Reg.x10 = 16#64 →
      s.cpu.readReg64 Reg.x11 = 0#64 →
      s.cpu.readReg64 Reg.x14 = -EINTR →
      s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = [] →
      (∀ s',
        SpatialExecInv P ctx s' loaded shmBase →
        s'.cpu.pc = pcAt 235 →
        s'.cpu.mem = s.cpu.mem →
        s'.cpu.os = s.cpu.os →
        s'.dev.ane = s.dev.ane →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction budget using Nat.strongRecOn with
  | ind budget ih =>
    intro s tr hbud hinv hpc hx9 hx10 hx11 hx14 hdrop hcont
    have hB := spBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl; have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
    refine sp_cbz_false 61 .x10 0x44#64 hinv.running hpc hinv.memOk.codeLoaded (by rw [hx10]; decide) ?_
    refine sp_movz 62 .x0 0#16 0 0#64 hinv.running rfl hinv.memOk.codeLoaded ?_
    refine sp_movReg 63 .x1 .x9 (spBssAddr P.L P.L.reqBufBssOff) hinv.running rfl hinv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hx9]) ?_
    refine sp_movReg 64 .x2 .x10 16#64 hinv.running rfl hinv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hx10]) ?_
    refine sp_movz 65 .x8 63#16 0 SYS_READ hinv.running rfl hinv.memOk.codeLoaded ?_
    apply srv_with_state; intro sPre hsPre
    have hPre_run : sPre.cpu.status = .Running := by rw [hsPre]; simp [hinv.running]
    have hPre_pc : sPre.cpu.pc = pcAt 66 := by rw [hsPre]; simp
    have hPre_memEq : sPre.cpu.mem = s.cpu.mem := by rw [hsPre]; simp
    have hPre_mem : SpatialMemOk P ctx sPre.cpu.mem := by rw [hPre_memEq]; exact hinv.memOk
    have hPre_os : sPre.cpu.os = s.cpu.os := by rw [hsPre]; simp
    have hPre_dev : sPre.dev = s.dev := by rw [hsPre]
    rcases hinv.fd0 with ⟨d0, hd0, hdk0, hdr0⟩
    refine step_srv_read_pipe_eof (idx := 66) (desc := d0) hPre_run hPre_pc
      (hPre_pc ▸ fetch_sp_eq hPre_mem (idx := 66) (by decide) rfl)
      (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
      (by rw [hPre_os]; exact hd0) hdk0 hdr0
      (by have hx1' : sPre.cpu.readReg64 Reg.x1 = spBssAddr P.L P.L.reqBufBssOff := by rw [hsPre]; simp [readReg64_writeReg64_gpr]
          have hx2' : sPre.cpu.readReg64 Reg.x2 = 16#64 := by rw [hsPre]; simp [readReg64_writeReg64_gpr]
          rw [hx1', hx2']; unfold spBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp; omega)
      (by have hx2' : sPre.cpu.readReg64 Reg.x2 = 16#64 := by rw [hsPre]; simp [readReg64_writeReg64_gpr]
          rw [hx2']; unfold MAX_RW_COUNT; decide)
      (by rw [hPre_os, hdrop]; rfl) (by rw [hPre_os]; exact hinv.stdinQueueNil) ?_ ?_
    · intro hpos sve' _
      apply srv_with_state; intro sE hsE
      have hE_run : sE.cpu.status = .Running := by rw [hsE]; simp [hPre_run]
      have hE_mem : SpatialMemOk P ctx sE.cpu.mem := by rw [hsE]; simp [hPre_memEq, hinv.memOk]
      have hE_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 →
          sE.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h8 => by
        rw [hsE, hsPre]; by_cases h31 : r = 31#5; · subst h31; rfl
        · simp [syscallRetState_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
            beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h8]
      have hE_x0 : sE.cpu.readReg64 .x0 = -EINTR := by rw [hsE]; simp [syscallRetState_readReg64]
      refine sp_cmpReg 67 .x0 .x14 hE_run (by rw [hsE]; rfl) hE_mem.codeLoaded ?_
      refine sp_bCond_true 68 61 .EQ 0xffffffffffffffe4#64 (by simp [hE_run]) rfl (by simpa using hE_mem.codeLoaded)
        (by simp [(condHolds_after_cmp64 _ _).1, hE_x0, hE_reg 14#5 (by decide) (by decide) (by decide) (by decide), hx14]) ?_
      apply srv_with_state; intro sL hsL
      have hL_mem : sL.cpu.mem = s.cpu.mem := by rw [hsL, hsE]; simp [hPre_memEq]
      have hL_os : sL.cpu.os = s.cpu.os := by rw [hsL, hsE]; simp [hPre_os]
      refine ih sL.dev.eintrBudget
        (by rw [hsL, hsE, hPre_dev]; rw [hPre_dev] at hpos; simp [VaneDeviceState.consumeEintr]; omega)
        (Nat.le_refl _)
        (spatialExecInv_of_unchanged hinv (by rw [hsL]; simp [hE_run]) hL_mem (by rw [hL_os])
          (by rw [hsL, hsE, hPre_dev]; rfl)
          (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsL, hE_reg]))
        (by rw [hsL]; simp)
        (by rw [hsL]; simp [hE_reg 9#5 (by decide) (by decide) (by decide) (by decide), hx9])
        (by rw [hsL]; simp [hE_reg 10#5 (by decide) (by decide) (by decide) (by decide), hx10])
        (by rw [hsL]; simp [hE_reg 11#5 (by decide) (by decide) (by decide) (by decide), hx11])
        (by rw [hsL]; simp [hE_reg 14#5 (by decide) (by decide) (by decide) (by decide), hx14])
        (by rw [hL_os]; exact hdrop) ?_
      intro s' hinv' hpc' hmem' hos' hane'
      exact hcont s' hinv' hpc' (hmem'.trans hL_mem) (hos'.trans hL_os) (hane'.trans (by rw [hsL, hsE, hPre_dev]; rfl))
    · intro sve' _
      apply srv_with_state; intro sR hsR
      have hR_run : sR.cpu.status = .Running := by rw [hsR]; simp [hPre_run]
      have hR_mem : SpatialMemOk P ctx sR.cpu.mem := by rw [hsR]; simp [hPre_memEq, hinv.memOk]
      have hR_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 →
          sR.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h8 => by
        rw [hsR, hsPre]; by_cases h31 : r = 31#5; · subst h31; rfl
        · simp [syscallRetState_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
            beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h8]
      have hR_x0 : sR.cpu.readReg64 .x0 = 0#64 := by rw [hsR]; simp [syscallRetState_readReg64]
      refine sp_cmpReg 67 .x0 .x14 hR_run (by rw [hsR]; rfl) hR_mem.codeLoaded ?_
      refine sp_bCond_false 68 .EQ 0xffffffffffffffe4#64 (by simp [hR_run]) rfl (by simpa using hR_mem.codeLoaded)
        (by simp [(condHolds_after_cmp64 _ _).1, hR_x0, hR_reg 14#5 (by decide) (by decide) (by decide) (by decide), hx14]; decide) ?_
      refine sp_cbz_true 69 76 .x0 0x1c#64 (by simp [hR_run]) rfl (by simpa using hR_mem.codeLoaded) (by simp [hR_x0]) ?_
      refine sp_cbz_true 76 235 .x11 0x27c#64 (by simp [hR_run]) rfl (by simpa using hR_mem.codeLoaded)
        (by simp [hR_reg 11#5 (by decide) (by decide) (by decide) (by decide), hx11]) ?_
      apply srv_with_state; intro sEnd hsEnd
      have hEnd_mem : sEnd.cpu.mem = s.cpu.mem := by rw [hsEnd, hsR]; simp [hPre_memEq]
      have hEnd_os : sEnd.cpu.os = s.cpu.os := by rw [hsEnd, hsR]; simp [hPre_os]
      exact hcont sEnd
        (spatialExecInv_of_unchanged hinv (by rw [hsEnd]; simp [hR_run]) hEnd_mem (by rw [hEnd_os])
          (by rw [hsEnd, hsR, hPre_dev])
          (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsEnd, hR_reg]))
        (by rw [hsEnd]; simp) hEnd_mem hEnd_os (by rw [hsEnd, hsR, hPre_dev])

theorem sp_read_hdr_loop_trunc {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {loaded : Nat} {shmBase : BitVec 64}
    (n : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {got rem : Nat} {avail : List (BitVec 8)},
      s.dev.eintrBudget + avail.length ≤ n →
      got + rem = 16 →
      0 < got + avail.length →
      avail.length < rem →
      SpatialExecInv P ctx s loaded shmBase →
      s.cpu.pc = pcAt 61 →
      s.cpu.readReg64 Reg.x9 = spBssAddr P.L (P.L.reqBufBssOff + got) →
      s.cpu.readReg64 Reg.x10 = BitVec.ofNat 64 rem →
      s.cpu.readReg64 Reg.x11 = BitVec.ofNat 64 got →
      s.cpu.readReg64 Reg.x14 = -EINTR →
      s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = avail →
      (∀ s',
        SpatialExecInv P ctx s' loaded shmBase →
        s'.cpu.pc = pcAt 237 →
        (∀ off < P.L.shmLayout.totalSize, s'.cpu.mem.read8 (shmBase + BitVec.ofNat 64 off) = s.cpu.mem.read8 (shmBase + BitVec.ofNat 64 off)) →
        s'.dev.ane = s.dev.ane →
        (∃ ev, s'.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s tr got rem avail hmeas hsum hpos hlt hinv hpc hx9 hx10 hx11 hx14 hdrop hcont
    have hB := spBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl; have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
    refine sp_cbz_false 61 .x10 0x44#64 hinv.running hpc hinv.memOk.codeLoaded
      (by rw [hx10]; exact bss_addr_ne_of_disjoint (a := rem) (b := 0) (by omega) (by omega) (by decide)) ?_
    refine sp_movz 62 .x0 0#16 0 0#64 hinv.running rfl hinv.memOk.codeLoaded ?_
    refine sp_movReg 63 .x1 .x9 (spBssAddr P.L (P.L.reqBufBssOff + got)) hinv.running rfl hinv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hx9]) ?_
    refine sp_movReg 64 .x2 .x10 (BitVec.ofNat 64 rem) hinv.running rfl hinv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hx10]) ?_
    refine sp_movz 65 .x8 63#16 0 SYS_READ hinv.running rfl hinv.memOk.codeLoaded ?_
    apply srv_with_state; intro sPre hsPre
    have hPre_run : sPre.cpu.status = .Running := by rw [hsPre]; simp [hinv.running]
    have hPre_pc : sPre.cpu.pc = pcAt 66 := by rw [hsPre]; simp
    have hPre_memEq : sPre.cpu.mem = s.cpu.mem := by rw [hsPre]; simp
    have hPre_mem : SpatialMemOk P ctx sPre.cpu.mem := by rw [hPre_memEq]; exact hinv.memOk
    have hPre_os : sPre.cpu.os = s.cpu.os := by rw [hsPre]; simp
    have hPre_dev : sPre.dev = s.dev := by rw [hsPre]
    have hPre_x1 : sPre.cpu.readReg64 Reg.x1 = spBssAddr P.L (P.L.reqBufBssOff + got) := by rw [hsPre]; simp [readReg64_writeReg64_gpr]
    have hPre_x2 : sPre.cpu.readReg64 Reg.x2 = BitVec.ofNat 64 rem := by rw [hsPre]; simp [readReg64_writeReg64_gpr]
    rcases hinv.fd0 with ⟨d0, hd0, hdk0, hdr0⟩
    cases hav : avail with
    | nil =>
      have hgotPos : 0 < got := by rw [hav] at hpos; simp at hpos; omega
      have hremPos : 0 < rem := by rw [hav] at hlt; simp at hlt; omega
      refine step_srv_read_pipe_eof (idx := 66) (desc := d0) hPre_run hPre_pc
        (hPre_pc ▸ fetch_sp_eq hPre_mem (idx := 66) (by decide) rfl)
        (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
        (by rw [hPre_os]; exact hd0) hdk0 hdr0
        (by rw [hPre_x1, hPre_x2]; unfold spBssAddr; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
        (by rw [hPre_x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; unfold MAX_RW_COUNT; omega)
        (by rw [hPre_os, hdrop, hav]; rfl) (by rw [hPre_os]; exact hinv.stdinQueueNil) ?_ ?_
      · intro hbud sve' _
        apply srv_with_state; intro sE hsE
        have hE_run : sE.cpu.status = .Running := by rw [hsE]; simp [hPre_run]
        have hE_mem : SpatialMemOk P ctx sE.cpu.mem := by rw [hsE]; simp [hPre_memEq, hinv.memOk]
        have hE_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 →
            sE.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h8 => by
          rw [hsE, hsPre]; by_cases h31 : r = 31#5; · subst h31; rfl
          · simp [syscallRetState_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
              beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h8]
        have hE_x0 : sE.cpu.readReg64 .x0 = -EINTR := by rw [hsE]; simp [syscallRetState_readReg64]
        refine sp_cmpReg 67 .x0 .x14 hE_run (by rw [hsE]; rfl) hE_mem.codeLoaded ?_
        refine sp_bCond_true 68 61 .EQ 0xffffffffffffffe4#64 (by simp [hE_run]) rfl (by simpa using hE_mem.codeLoaded)
          (by simp [(condHolds_after_cmp64 _ _).1, hE_x0, hE_reg 14#5 (by decide) (by decide) (by decide) (by decide), hx14]) ?_
        apply srv_with_state; intro sL hsL
        have hL_mem : sL.cpu.mem = s.cpu.mem := by rw [hsL, hsE]; simp [hPre_memEq]
        have hL_os : sL.cpu.os = s.cpu.os := by rw [hsL, hsE]; simp [hPre_os]
        refine ih (sL.dev.eintrBudget + 0)
          (by rw [hsL, hsE, hPre_dev]; rw [hPre_dev] at hbud; simp [VaneDeviceState.consumeEintr]; simp [hav] at hmeas; omega)
          (got := got) (rem := rem) (avail := []) (Nat.le_refl _) hsum (by omega) (by omega)
          (spatialExecInv_of_unchanged hinv (by rw [hsL]; simp [hE_run]) hL_mem (by rw [hL_os])
            (by rw [hsL, hsE, hPre_dev]; rfl)
            (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsL, hE_reg]))
          (by rw [hsL]; simp)
          (by rw [hsL]; simp [hE_reg 9#5 (by decide) (by decide) (by decide) (by decide), hx9])
          (by rw [hsL]; simp [hE_reg 10#5 (by decide) (by decide) (by decide) (by decide), hx10])
          (by rw [hsL]; simp [hE_reg 11#5 (by decide) (by decide) (by decide) (by decide), hx11])
          (by rw [hsL]; simp [hE_reg 14#5 (by decide) (by decide) (by decide) (by decide), hx14])
          (by rw [hL_os, hdrop, hav]) ?_
        intro s' hinv' hpc' hshm' hane' ⟨ev, htr', ho', he'⟩
        exact hcont s' hinv' hpc' (fun off hoff => (hshm' off hoff).trans (by rw [hL_mem]))
          (hane'.trans (by rw [hsL, hsE, hPre_dev]; rfl)) ⟨ev, by rw [htr', hL_os], ho', he'⟩
      · intro sve' _
        apply srv_with_state; intro sR hsR
        have hR_run : sR.cpu.status = .Running := by rw [hsR]; simp [hPre_run]
        have hR_mem : SpatialMemOk P ctx sR.cpu.mem := by rw [hsR]; simp [hPre_memEq, hinv.memOk]
        have hR_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 →
            sR.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h8 => by
          rw [hsR, hsPre]; by_cases h31 : r = 31#5; · subst h31; rfl
          · simp [syscallRetState_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
              beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h8]
        have hR_x0 : sR.cpu.readReg64 .x0 = 0#64 := by rw [hsR]; simp [syscallRetState_readReg64]
        refine sp_cmpReg 67 .x0 .x14 hR_run (by rw [hsR]; rfl) hR_mem.codeLoaded ?_
        refine sp_bCond_false 68 .EQ 0xffffffffffffffe4#64 (by simp [hR_run]) rfl (by simpa using hR_mem.codeLoaded)
          (by simp [(condHolds_after_cmp64 _ _).1, hR_x0, hR_reg 14#5 (by decide) (by decide) (by decide) (by decide), hx14]; decide) ?_
        refine sp_cbz_true 69 76 .x0 0x1c#64 (by simp [hR_run]) rfl (by simpa using hR_mem.codeLoaded) (by simp [hR_x0]) ?_
        refine sp_cbz_false 76 .x11 0x27c#64 (by simp [hR_run]) rfl (by simpa using hR_mem.codeLoaded)
          (by simp [hR_reg 11#5 (by decide) (by decide) (by decide) (by decide), hx11]
              exact bss_addr_ne_of_disjoint (a := got) (b := 0) (by omega) (by omega) (by decide)) ?_
        refine sp_b 77 237 0x280#64 (by simp [hR_run]) rfl (by simpa using hR_mem.codeLoaded) ?_
        apply srv_with_state; intro sEnd hsEnd
        have hEnd_mem : sEnd.cpu.mem = s.cpu.mem := by rw [hsEnd, hsR]; simp [hPre_memEq]
        have hEnd_os : sEnd.cpu.os = s.cpu.os := by rw [hsEnd, hsR]; simp [hPre_os]
        exact hcont sEnd
          (spatialExecInv_of_unchanged hinv (by rw [hsEnd]; simp [hR_run]) hEnd_mem (by rw [hEnd_os])
            (by rw [hsEnd, hsR, hPre_dev])
            (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsEnd, hR_reg]))
          (by rw [hsEnd]; simp) (fun _ _ => by rw [hEnd_mem]) (by rw [hsEnd, hsR, hPre_dev])
          ⟨[], by rw [hEnd_os]; simp, rfl, rfl⟩
    | cons b bs =>
      refine step_srv_read_pipe_avail (idx := 66) (desc := d0) hPre_run hPre_pc
        (hPre_pc ▸ fetch_sp_eq hPre_mem (idx := 66) (by decide) rfl)
        (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
        (by rw [hPre_os]; exact hd0) hdk0 hdr0
        (by rw [hPre_x1, hPre_x2]; unfold spBssAddr; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
        (by rw [hPre_x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; unfold MAX_RW_COUNT; omega)
        (by rw [hPre_os, hdrop, hav]; rfl)
        (fun k _ hk2 => by
          rw [hPre_x1, hPre_memEq]
          have hkle : k ≤ rem := by rw [hPre_x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hk2; omega
          exact hinv.memOk.canWrite_bss (by omega)) ?_ ?_
      · intro hbud sve' _
        apply srv_with_state; intro sE hsE
        have hE_run : sE.cpu.status = .Running := by rw [hsE]; simp [hPre_run]
        have hE_mem : SpatialMemOk P ctx sE.cpu.mem := by rw [hsE]; simp [hPre_memEq, hinv.memOk]
        have hE_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 →
            sE.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h8 => by
          rw [hsE, hsPre]; by_cases h31 : r = 31#5; · subst h31; rfl
          · simp [syscallRetState_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
              beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h8]
        have hE_x0 : sE.cpu.readReg64 .x0 = -EINTR := by rw [hsE]; simp [syscallRetState_readReg64]
        refine sp_cmpReg 67 .x0 .x14 hE_run (by rw [hsE]; rfl) hE_mem.codeLoaded ?_
        refine sp_bCond_true 68 61 .EQ 0xffffffffffffffe4#64 (by simp [hE_run]) rfl (by simpa using hE_mem.codeLoaded)
          (by simp [(condHolds_after_cmp64 _ _).1, hE_x0, hE_reg 14#5 (by decide) (by decide) (by decide) (by decide), hx14]) ?_
        apply srv_with_state; intro sL hsL
        have hL_mem : sL.cpu.mem = s.cpu.mem := by rw [hsL, hsE]; simp [hPre_memEq]
        have hL_os : sL.cpu.os = s.cpu.os := by rw [hsL, hsE]; simp [hPre_os]
        refine ih (sL.dev.eintrBudget + (b :: bs).length)
          (by rw [hsL, hsE, hPre_dev]; rw [hPre_dev] at hbud; simp [VaneDeviceState.consumeEintr]; simp [hav] at hmeas; omega)
          (got := got) (rem := rem) (avail := b :: bs) (Nat.le_refl _) hsum (by simp [hav] at hpos; omega) (by simp [hav] at hlt; omega)
          (spatialExecInv_of_unchanged hinv (by rw [hsL]; simp [hE_run]) hL_mem (by rw [hL_os])
            (by rw [hsL, hsE, hPre_dev]; rfl)
            (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsL, hE_reg]))
          (by rw [hsL]; simp)
          (by rw [hsL]; simp [hE_reg 9#5 (by decide) (by decide) (by decide) (by decide), hx9])
          (by rw [hsL]; simp [hE_reg 10#5 (by decide) (by decide) (by decide) (by decide), hx10])
          (by rw [hsL]; simp [hE_reg 11#5 (by decide) (by decide) (by decide) (by decide), hx11])
          (by rw [hsL]; simp [hE_reg 14#5 (by decide) (by decide) (by decide) (by decide), hx14])
          (by rw [hL_os, hdrop, hav]) ?_
        intro s' hinv' hpc' hshm' hane' ⟨ev, htr', ho', he'⟩
        exact hcont s' hinv' hpc' (fun off hoff => (hshm' off hoff).trans (by rw [hL_mem]))
          (hane'.trans (by rw [hsL, hsE, hPre_dev]; rfl)) ⟨ev, by rw [htr', hL_os], ho', he'⟩
      · intro k hk1 hk2 sve' _
        have hkleAv : k ≤ (b :: bs).length := by rw [hPre_os, hdrop, hav] at hk2; omega
        have hkle : k ≤ rem := by rw [hav] at hlt; omega
        have htakeEq : (sPre.cpu.os.fs.stdin.drop sPre.cpu.os.fs.stdinPos).take k = (b :: bs).take k := by
          rw [hPre_os, hdrop, hav]
        have htkLen : ((b :: bs).take k).length = k := List.length_take_of_le hkleAv
        apply srv_with_state; intro sR hsR
        have hR_run : sR.cpu.status = .Running := by rw [hsR]; simp [hPre_run]
        have hR_memEq : sR.cpu.mem = s.cpu.mem.writeBytes (spBssAddr P.L (P.L.reqBufBssOff + got)) ((b :: bs).take k) := by
          rw [hsR]; simp [hPre_memEq, hPre_x1, htakeEq]
        have hR_mem : SpatialMemOk P ctx sR.cpu.mem := by
          rw [hR_memEq]; exact hinv.memOk.writeBytes ((b :: bs).take k) (by rw [htkLen]; exact hinv.memOk.canWrite_bss (by omega))
        have hR_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 →
            sR.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h8 => by
          rw [hsR, hsPre]; by_cases h31 : r = 31#5; · subst h31; rfl
          · simp [syscallRetState_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
              beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h8]
        have hR_x0 : sR.cpu.readReg64 .x0 = BitVec.ofNat 64 k := by rw [hsR]; simp [syscallRetState_readReg64]
        have hkNeEintr : (BitVec.ofNat 64 k == -EINTR) = false := beq_false_of_ne fun heq => by
          have := congrArg BitVec.toNat heq; have hE : (-EINTR : BitVec 64).toNat = 2 ^ 64 - 4 := by decide
          rw [hE, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; omega
        have hkNe0 : BitVec.ofNat 64 k ≠ 0#64 := bss_addr_ne_of_disjoint (a := k) (b := 0) (by omega) (by omega) (by decide)
        refine sp_cmpReg 67 .x0 .x14 hR_run (by rw [hsR]; rfl) hR_mem.codeLoaded ?_
        refine sp_bCond_false 68 .EQ 0xffffffffffffffe4#64 (by simp [hR_run]) rfl (by simpa using hR_mem.codeLoaded)
          (by simp [(condHolds_after_cmp64 _ _).1, hR_x0, hR_reg 14#5 (by decide) (by decide) (by decide) (by decide), hx14, hkNeEintr]) ?_
        refine sp_cbz_false 69 .x0 0x1c#64 (by simp [hR_run]) rfl (by simpa using hR_mem.codeLoaded) (by simp [hR_x0, hkNe0]) ?_
        refine sp_cmpImm 70 .x0 0#12 false (by simp [hR_run]) rfl (by simpa using hR_mem.codeLoaded) ?_
        refine sp_bCond_false 71 .LT 0x298#64 (by simp [hR_run]) rfl (by simpa using hR_mem.codeLoaded)
          (by simpa [hR_x0] using condHolds_lt_of_lt_2_63 (v := BitVec.ofNat 64 k) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)) ?_
        refine sp_addRegLsl 72 .x9 .x9 .x0 0 (spBssAddr P.L (P.L.reqBufBssOff + (got + k)))
          (by simp [hR_run]) rfl (by simpa using hR_mem.codeLoaded)
          (by simp [hR_x0, hR_reg 9#5 (by decide) (by decide) (by decide) (by decide), hx9, spBssAddr_add, Nat.add_assoc]) ?_
        refine sp_addRegLsl 73 .x11 .x11 .x0 0 (BitVec.ofNat 64 (got + k))
          (by simp [hR_run]) rfl (by simpa using hR_mem.codeLoaded)
          (by simp [readReg64_writeReg64_gpr, hR_x0, hR_reg 11#5 (by decide) (by decide) (by decide) (by decide), hx11, bv64_add_ofNat]) ?_
        refine sp_subReg 74 .x10 .x10 .x0 (BitVec.ofNat 64 (rem - k))
          (by simp [hR_run]) rfl (by simpa using hR_mem.codeLoaded)
          (by simp [readReg64_writeReg64_gpr, hR_x0, hR_reg 10#5 (by decide) (by decide) (by decide) (by decide), hx10, bv64_sub_ofNat hkle (by omega)]) ?_
        refine sp_b 75 61 0xffffffffffffffc8#64 (by simp [hR_run]) rfl (by simpa using hR_mem.codeLoaded) ?_
        apply srv_with_state; intro sNext hsNext
        have hNext_os : sNext.cpu.os = (s.cpu.os.setFs ({ s.cpu.os.fs with stdinPos := s.cpu.os.fs.stdinPos + k }.setFd 0#64 (some { d0 with offset := s.cpu.os.fs.stdinPos + k }))).appendTrace (TraceEvent.ofStdinBytes ((b :: bs).take k)) := by
          rw [hsNext, hsR]; simp only [setPC_os, writeReg64_os, setPState_os, syscallRetState_os]; rw [htakeEq, hPre_os]
        have hNext_inv : SpatialExecInv P ctx sNext loaded shmBase :=
          spatialExecInv_after_reqBuf_write hinv (off := got) (chunk := (b :: bs).take k) (desc := d0)
            (newPos := s.cpu.os.fs.stdinPos + k) (by omega)
            (by rw [hsNext]; simp [hR_run]) (by rw [hsNext]; simpa using hR_memEq) hNext_os (by rw [hsNext, hsR, hPre_dev]) hdk0 hdr0
            (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsNext, readReg64_writeReg64_gpr, hR_reg])
        have hNext_drop : sNext.cpu.os.fs.stdin.drop sNext.cpu.os.fs.stdinPos = (b :: bs).drop k := by
          rw [hNext_os]; simp only [appendTrace_fs, setFs_fs, FsState.setFd]
          rw [← List.drop_drop, hdrop, hav]
        have hNext_outErr := traceBytes_ofStdinBytes ((b :: bs).take k)
        refine ih (sNext.dev.eintrBudget + ((b :: bs).drop k).length)
          (by rw [hsNext, hsR, hPre_dev]; simp [hav] at hmeas; simp; omega)
          (got := got + k) (rem := rem - k) (avail := (b :: bs).drop k)
          (Nat.le_refl _) (by omega) (by omega) (by rw [hav] at hlt; simp only [List.length_drop, List.length_cons] at hlt hkleAv ⊢; omega)
          hNext_inv (by rw [hsNext]; simp)
          (by rw [hsNext]; simp [readReg64_writeReg64_gpr])
          (by rw [hsNext]; simp [readReg64_writeReg64_gpr])
          (by rw [hsNext]; simp [readReg64_writeReg64_gpr])
          (by rw [hsNext]; simp [readReg64_writeReg64_gpr, hR_reg 14#5 (by decide) (by decide) (by decide) (by decide), hx14])
          hNext_drop ?_
        intro s' hinv' hpc' hshm' hane' ⟨ev, htr', ho', he'⟩
        refine hcont s' hinv' hpc' ?_
          (hane'.trans (by rw [hsNext, hsR, hPre_dev]))
          ⟨TraceEvent.ofStdinBytes ((b :: bs).take k) ++ ev, by rw [htr', hNext_os]; simp [List.append_assoc],
            by rw [stdoutBytesOfTrace_append, hNext_outErr.1, ho']; rfl,
            by rw [stderrBytesOfTrace_append, hNext_outErr.2, he']; rfl⟩
        intro off hoff
        rw [hshm' off hoff, hsNext]; simp only [setPC_mem, writeReg64_mem, setPState_mem, hR_memEq]
        exact sp_writeBytes_bss_shm_unchanged hinv.shmMapped (by rw [htkLen]; omega) hoff

end Vane.Proofs.Elf.SpatialServerIo
