module

public import Vane.Proofs.Elf.ServerLoader
public import Vane.Proofs.Elf.StepRules

public section

/-!
# Persistent `VaneServer` Stepping & CPU Combinators (`Vane.Proofs.Elf.ServerStepComb`)

Provides:
1. Generic `VaneServerStepReachesTrace target` combinators (`srv_reaches_refl`, `srv_reaches_mono`,
   `srv_reaches_det_cpu`, `srv_reaches_svc`, `srv_with_state`) plus `srv_processRunsTo_of_reaches`
   bridging to `AsmCore.Process.ProcessRunsTo (vaneServerMachine target)`.
2. Signed/unsigned flag comparison helpers (`condHolds_cmp_zero_signed`, `condHolds_lt_neg_errno`,
   `condHolds_lt_of_lt_2_63`, `condHolds_le_zero_of_pos`, `condHolds_le_zero_of_zero`,
   `neg_eintr_eq_movn3`, `untaggedAddr_of_lt_user_va`).
3. Linear-size `pcAt`-indexed pure CPU instruction combinators (`ss_movz` .. `ss_cbnz_false`) over
   `serverStartInstrs` (`idx < 278`).
-/

namespace Vane.Proofs.Elf.ServerStepComb

open AsmCore
open AsmCore.Process
open Arm64
open Vane.Hwx
open Vane.Verify
open Vane.Sections
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Elf
open Vane.Proofs.Elf.Decode
open Vane.Proofs.Elf.ServerDecode
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.ServerLayout
open Vane.Proofs.Elf.ServerLoader

-- ============================================================================
-- 1. `VaneServerStepReachesTrace` Combinators & `ProcessRunsTo` Bridge
-- ============================================================================

theorem srv_reaches_refl {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} (h : done s tr) :
    VaneServerStepReachesTrace target done s tr :=
  .here h

theorem srv_reaches_mono {target : TaskStream.Target} {P Q : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect}
    (h : VaneServerStepReachesTrace target P s tr) (himp : ∀ s' tr', P s' tr' → Q s' tr') :
    VaneServerStepReachesTrace target Q s tr := by
  induction h with
  | here hd => exact .here (himp _ _ hd)
  | step hrun hprog _ ih => exact .step hrun hprog (fun s' effs hst => ih s' effs hst)

theorem srv_with_state {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect}
    (h : ∀ s', s' = s → VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr :=
  h s rfl

theorem srvStepEff_det_cpu {target : TaskStream.Target} {s s' : VaneState} {inst : Instr}
    {effs : List VaneEffect}
    (hfetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some inst)
    (hnotsvc : inst ≠ .system false 0#16)
    (hstep : VaneServerStepEff target s s' effs) :
    s' = { cpu := execInstPure inst s.cpu, dev := s.dev } ∧ effs = [] := by
  cases hstep with
  | exec_cpu _ hf _ hcpu =>
    rw [hfetch] at hf; injection hf with hi; subst hi
    cases hcpu with
    | exec _ hf' _ =>
      rw [hfetch] at hf'; injection hf' with hi'; subst hi'
      exact ⟨rfl, rfl⟩
    | exec_svc _ hf' _ =>
      rw [hfetch] at hf'; injection hf' with hi'; exact absurd hi' hnotsvc
    | halt_unmapped _ hf' => rw [hfetch] at hf'; cases hf'
  | exec_svc _ hf _ =>
    rw [hfetch] at hf; injection hf with hi; exact absurd hi hnotsvc
  | halt_unmapped _ hf => rw [hfetch] at hf; cases hf

theorem srv_reaches_det_cpu {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {inst : Instr}
    (hrun : s.cpu.status = .Running)
    (hfetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some inst)
    (hnotsvc : inst ≠ .system false 0#16)
    (hnext : VaneServerStepReachesTrace target done { cpu := execInstPure inst s.cpu, dev := s.dev } tr) :
    VaneServerStepReachesTrace target done s tr := by
  apply VaneServerStepReachesTrace.step hrun
  · exact ⟨{ cpu := execInstPure inst s.cpu, dev := s.dev }, [],
      .exec_cpu hrun hfetch hnotsvc (.exec hrun hfetch hnotsvc)⟩
  · intro s' effs hst
    rcases srvStepEff_det_cpu hfetch hnotsvc hst with ⟨rfl, rfl⟩
    simpa using hnext

theorem srvStepEff_svc_iff {target : TaskStream.Target} {s s' : VaneState} {effs : List VaneEffect}
    (hrun : s.cpu.status = .Running)
    (hfetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some (.system false 0#16)) :
    VaneServerStepEff target s s' effs ↔ evalVaneServerSvcRel target s s' effs := by
  constructor
  · intro h
    cases h with
    | exec_cpu _ hf hns _ => rw [hfetch] at hf; cases hf; exact absurd rfl hns
    | exec_svc _ _ hsvc => exact hsvc
    | halt_unmapped _ hf => rw [hfetch] at hf; cases hf
  · intro hsvc; exact .exec_svc hrun hfetch hsvc

theorem srv_reaches_svc {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect}
    (hrun : s.cpu.status = .Running)
    (hfetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some (.system false 0#16))
    (hprog : ∃ sRaw effs, vaneServerSvcRel target s sRaw effs)
    (hnext : ∀ sRaw sve' effs, vaneServerSvcRel target s sRaw effs → sve'.vlLen = s.cpu.sve.vlLen →
      VaneServerStepReachesTrace target done
        { cpu := { wrapSvcState s.cpu sRaw.cpu with sve := sve' }, dev := sRaw.dev }
        (tr ++ effs)) :
    VaneServerStepReachesTrace target done s tr := by
  apply VaneServerStepReachesTrace.step hrun
  · rcases hprog with ⟨sRaw, effs, hrel⟩
    exact ⟨{ cpu := { wrapSvcState s.cpu sRaw.cpu with sve := s.cpu.sve }, dev := sRaw.dev }, effs,
      (srvStepEff_svc_iff hrun hfetch).mpr ⟨sRaw, s.cpu.sve, hrel, rfl, rfl⟩⟩
  · intro s' effs hst
    rcases (srvStepEff_svc_iff hrun hfetch).mp hst with ⟨sRaw, sve', hrel, hvl, rfl⟩
    exact hnext sRaw sve' effs hrel hvl

/-- Construct `ProcessTerminatedOutcome (vaneServerMachine target)` from `.Exited code`. -/
theorem srv_processTerminatedOutcome_exited {target : TaskStream.Target} {s : VaneState} {code : BitVec 64}
    (hStat : s.cpu.status = .Exited code) :
    ProcessTerminatedOutcome (vaneServerMachine target) s (ProcessOutcome.ofOsState code s.cpu.os) :=
  Or.inl ⟨code, hStat, rfl⟩

/-- Lift `VaneServerStepReachesTrace` terminating in `.Exited code` to `ProcessRunsTo (vaneServerMachine target)`. -/
theorem srv_processRunsTo_of_reaches {target : TaskStream.Target} {s0 : VaneState}
    {post : ProcessOutcome → Prop} {tracePost : ProcessOutcome → List VaneEffect → Prop}
    (h : VaneServerStepReachesTrace target
      (fun s' tr' => ∃ code, s'.cpu.status = .Exited code ∧
        post (ProcessOutcome.ofOsState code s'.cpu.os) ∧
        tracePost (ProcessOutcome.ofOsState code s'.cpu.os) tr')
      s0 []) :
    ProcessRunsTo (vaneServerMachine target) () s0 (post := post) (tracePost := tracePost) :=
  srv_reaches_mono h fun _ _ ⟨code, hStat, hPost, hTr⟩ =>
    Or.inl ⟨ProcessOutcome.ofOsState code _, srv_processTerminatedOutcome_exited hStat, hPost, hTr⟩

-- ============================================================================
-- 2. Signed / Unsigned Comparison & Flag Helpers
-- ============================================================================

theorem condHolds_cmp_zero_signed (x : BitVec 64) :
    let ps := (AddWithCarry64 x (~~~0#64) true).2
    ConditionHolds .LT ps = x.msb ∧
    ConditionHolds .LE ps = (x == 0#64 || x.msb) := by
  have hres : (AddWithCarry64 x (~~~0#64) true).1 = x := by
    rw [addWithCarry64_res_sub]; simp
  have hresEq : (1#65 + ((~~~0#64).zeroExtend 65 + x.zeroExtend 65)).truncate 64 = x := by
    simpa [AddWithCarry64] using hres
  have hssum : 1#65 + ((~~~0#64).signExtend 65 + x.signExtend 65) = x.signExtend 65 := by
    have h1 : (~~~0#64 : BitVec 64).signExtend 65 = -1#65 := by decide
    rw [h1, ← BitVec.add_assoc]; simp
  have hmsb : (x.signExtend 65).msb = x.msb := by
    simp [BitVec.msb_eq_decide, BitVec.signExtend, BitVec.toInt_eq_toNat_cond]
    have hx := x.isLt
    by_cases h : 2 * x.toNat < 2 ^ 64 <;> simp [h] <;> omega
  dsimp only [AddWithCarry64, ConditionHolds]
  simp only [↓reduceIte, hresEq, hssum, hmsb, bne_self_eq_false, Bool.bne_false]
  refine ⟨trivial, ?_⟩
  cases h1 : (x == 0#64) <;> cases h2 : x.msb <;> rfl

theorem condHolds_lt_neg_errno {err : BitVec 64}
    (hLo : 1 ≤ err.toNat) (hHi : err.toNat ≤ LINUX_MAX_ERRNO) :
    ConditionHolds .LT (AddWithCarry64 (-err) (~~~0#64) true).2 = true := by
  rw [(condHolds_cmp_zero_signed (-err)).1, BitVec.msb_eq_decide]
  have hMax : LINUX_MAX_ERRNO = 4095 := rfl
  simp only [BitVec.toNat_neg, show (2 ^ 64 - err.toNat) % 2 ^ 64 = 2 ^ 64 - err.toNat by omega,
    decide_eq_true_eq]
  omega

theorem condHolds_lt_of_lt_2_63 {v : BitVec 64} (h : v.toNat < 2 ^ 63) :
    ConditionHolds .LT (AddWithCarry64 v (~~~0#64) true).2 = false := by
  rw [(condHolds_cmp_zero_signed v).1, BitVec.msb_eq_decide]
  simp only [decide_eq_false_iff_not]; omega

theorem condHolds_le_zero_of_pos {v : BitVec 64} (hPos : 0 < v.toNat) (hHi : v.toNat < 2 ^ 63) :
    ConditionHolds .LE (AddWithCarry64 v (~~~0#64) true).2 = false := by
  rw [(condHolds_cmp_zero_signed v).2]
  have hMsb : v.msb = false := by
    have := condHolds_lt_of_lt_2_63 hHi
    rwa [(condHolds_cmp_zero_signed v).1] at this
  have hNe : (v == 0#64) = false := beq_false_of_ne fun heq => by rw [heq] at hPos; simp at hPos
  simp [hMsb, hNe]

theorem condHolds_le_zero_of_zero :
    ConditionHolds .LE (AddWithCarry64 0#64 (~~~0#64) true).2 = true := by
  rw [(condHolds_cmp_zero_signed 0#64).2]; simp

theorem neg_eintr_eq_movn3 : (-EINTR : BitVec 64) = ~~~(3#16 : BitVec 16).zeroExtend 64 := by
  decide

theorem untaggedAddr_of_lt_user_va {addr : BitVec 64} (h : addr.toNat < USER_VA_LIMIT) :
    Arm64.untaggedAddr addr = addr := by
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  unfold Arm64.untaggedAddr
  have h55 : addr.getLsbD 55 = false := by
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
    exact Nat.testBit_lt_two_pow (by omega)
  simp only [h55, Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and]
  by_cases h56 : i < 56
  · have hm : (72057594037927935#64 : BitVec 64).getLsbD i = true := by
      rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
      have hmask : (72057594037927935#64 : BitVec 64).toNat = 2 ^ 56 - 1 := by decide
      rw [hmask, Nat.testBit_two_pow_sub_one]; exact decide_eq_true h56
    simp [hm]
  · have ha : addr.getLsbD i = false := by
      rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
      have hpow : 2 ^ 48 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.testBit_lt_two_pow (by omega)
    simp [ha]

-- ============================================================================
-- 3. Linear-Size `pcAt`-Indexed CPU Instruction Combinators (`serverStartInstrs`)
-- ============================================================================

theorem ss_movz {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd : Reg) (imm16 : BitVec 16) (hw : Nat) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hmem : ServerMemOk P ctx cpu.mem)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < 278 := by decide)
    (heq : asmInstrToArm64 (serverStartInstrAt idx) = .moveWide .W64 .MOVZ rd imm16 hw := by rfl)
    (hv : imm16.zeroExtend 64 <<< hw = v := by decide) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ fetch_serverStart_eq hmem hidx heq) (by intro h; cases h)
  simpa [execInstPure, execMoveWide, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hv] using hnext

theorem ss_movk {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd : Reg) (imm16 : BitVec 16) (hw : Nat) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hmem : ServerMemOk P ctx cpu.mem)
    (hval : (cpu.readReg64 rd &&& ~~~(0xffff#64 <<< hw)) ||| (imm16.zeroExtend 64 <<< hw) = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < 278 := by decide)
    (heq : asmInstrToArm64 (serverStartInstrAt idx) = .moveWide .W64 .MOVK rd imm16 hw := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ fetch_serverStart_eq hmem hidx heq) (by intro h; cases h)
  simpa [execInstPure, execMoveWide, CpuState.readReg, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hval] using hnext

theorem ss_movn {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd : Reg) (imm16 : BitVec 16) (hw : Nat) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hmem : ServerMemOk P ctx cpu.mem)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < 278 := by decide)
    (heq : asmInstrToArm64 (serverStartInstrAt idx) = .moveWide .W64 .MOVN rd imm16 hw := by rfl)
    (hv : ~~~(imm16.zeroExtend 64 <<< hw) = v := by decide) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ fetch_serverStart_eq hmem hidx heq) (by intro h; cases h)
  simpa [execInstPure, execMoveWide, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hv] using hnext

theorem ss_movReg {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rm : Reg) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hmem : ServerMemOk P ctx cpu.mem)
    (hrm : cpu.readReg64 rm = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < 278 := by decide)
    (heq : asmInstrToArm64 (serverStartInstrAt idx) = .logicalShift .W64 .ORR rd .xzr rm .LSL 0 := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ fetch_serverStart_eq hmem hidx heq) (by intro h; cases h)
  simpa [execInstPure, execLogicalShift, evalLogical, shiftVal, shift64,
    CpuState.readReg, show cpu.readReg64 .xzr = 0#64 from rfl, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hrm] using hnext

theorem ss_addImm {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rn : Reg) (imm12 : BitVec 12) (shift12 : Bool) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hmem : ServerMemOk P ctx cpu.mem)
    (hval : cpu.readReg64 rn + (if shift12 then imm12.zeroExtend 64 <<< 12 else imm12.zeroExtend 64) = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < 278 := by decide)
    (heq : asmInstrToArm64 (serverStartInstrAt idx) = .addSubImm .W64 .ADD rd rn imm12 shift12 := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ fetch_serverStart_eq hmem hidx heq) (by intro h; cases h)
  simpa [execInstPure, execAddSubImm, evalAddSub, addWithCarry64_res_add,
    CpuState.readReg, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hval] using hnext

theorem ss_subImm {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rn : Reg) (imm12 : BitVec 12) (shift12 : Bool) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hmem : ServerMemOk P ctx cpu.mem)
    (hval : cpu.readReg64 rn - (if shift12 then imm12.zeroExtend 64 <<< 12 else imm12.zeroExtend 64) = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < 278 := by decide)
    (heq : asmInstrToArm64 (serverStartInstrAt idx) = .addSubImm .W64 .SUB rd rn imm12 shift12 := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ fetch_serverStart_eq hmem hidx heq) (by intro h; cases h)
  simpa [execInstPure, execAddSubImm, evalAddSub, addWithCarry64_res_sub,
    CpuState.readReg, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hval] using hnext

theorem ss_addRegLsl {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rn rm : Reg) (sh : Nat) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hmem : ServerMemOk P ctx cpu.mem)
    (hval : cpu.readReg64 rn + (cpu.readReg64 rm <<< (sh % 64)) = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < 278 := by decide)
    (heq : asmInstrToArm64 (serverStartInstrAt idx) = .addSubShift .W64 .ADD rd rn rm .LSL sh := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ fetch_serverStart_eq hmem hidx heq) (by intro h; cases h)
  simpa [execInstPure, execAddSubShift, evalAddSub, shiftVal, shift64, addWithCarry64_res_add,
    CpuState.readReg, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hval] using hnext

theorem ss_subReg {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rn rm : Reg) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hmem : ServerMemOk P ctx cpu.mem)
    (hval : cpu.readReg64 rn - cpu.readReg64 rm = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < 278 := by decide)
    (heq : asmInstrToArm64 (serverStartInstrAt idx) = .addSubShift .W64 .SUB rd rn rm .LSL 0 := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ fetch_serverStart_eq hmem hidx heq) (by intro h; cases h)
  simpa [execInstPure, execAddSubShift, evalAddSub, shiftVal, shift64, addWithCarry64_res_sub,
    CpuState.readReg, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hval] using hnext

theorem ss_andReg {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rn rm : Reg) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hmem : ServerMemOk P ctx cpu.mem)
    (hval : cpu.readReg64 rn &&& cpu.readReg64 rm = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < 278 := by decide)
    (heq : asmInstrToArm64 (serverStartInstrAt idx) = .logicalShift .W64 .AND rd rn rm .LSL 0 := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ fetch_serverStart_eq hmem hidx heq) (by intro h; cases h)
  simpa [execInstPure, execLogicalShift, evalLogical, shiftVal, shift64,
    CpuState.readReg, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hval] using hnext

theorem ss_cmpImm {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rn : Reg) (imm12 : BitVec 12) (shift12 : Bool)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hmem : ServerMemOk P ctx cpu.mem)
    (hnext : VaneServerStepReachesTrace target done
      ⟨(cpu.setPState (AddWithCarry64 (cpu.readReg64 rn) (~~~(if shift12 then imm12.zeroExtend 64 <<< 12 else imm12.zeroExtend 64)) true).2).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < 278 := by decide)
    (heq : asmInstrToArm64 (serverStartInstrAt idx) = .addSubImm .W64 .SUBS .xzr rn imm12 shift12 := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ fetch_serverStart_eq hmem hidx heq) (by intro h; cases h)
  simpa [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.writeReg,
    CpuState.writeReg64, CpuState.setPState, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4] using hnext

theorem ss_cmpReg {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rn rm : Reg)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hmem : ServerMemOk P ctx cpu.mem)
    (hnext : VaneServerStepReachesTrace target done
      ⟨(cpu.setPState (AddWithCarry64 (cpu.readReg64 rn) (~~~(cpu.readReg64 rm)) true).2).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < 278 := by decide)
    (heq : asmInstrToArm64 (serverStartInstrAt idx) = .addSubShift .W64 .SUBS .xzr rn rm .LSL 0 := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ fetch_serverStart_eq hmem hidx heq) (by intro h; cases h)
  simpa [execInstPure, execAddSubShift, evalAddSub, shiftVal, shift64,
    CpuState.readReg, CpuState.writeReg, CpuState.writeReg64, CpuState.setPState, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4] using hnext

theorem ss_ldr64 {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt rn : Reg) (off addr v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hmem : ServerMemOk P ctx cpu.mem)
    (haddr : cpu.readReg64 rn + off = addr)
    (hrd : cpu.mem.canRead addr 8 = true) (hval : cpu.mem.read64 addr = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rt v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < 278 := by decide)
    (heq : asmInstrToArm64 (serverStartInstrAt idx) = .ldr .W64 .W64 false rt (.Offset rn off) := by rfl)
    (hsp : checkRegSPAligned cpu rn = true := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ fetch_serverStart_eq hmem hidx heq) (by intro h; cases h)
  simpa [execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Mem.readSized, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4,
    hsp, haddr, hrd, hval] using hnext

theorem ss_str64 {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt rn : Reg) (off addr v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hmem : ServerMemOk P ctx cpu.mem)
    (haddr : cpu.readReg64 rn + off = addr) (hval : cpu.readReg64 rt = v)
    (hwr : cpu.mem.canWrite addr 8 = true)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.setMem (cpu.mem.write64 addr v)).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < 278 := by decide)
    (heq : asmInstrToArm64 (serverStartInstrAt idx) = .str .W64 rt (.Offset rn off) := by rfl)
    (hsp : checkRegSPAligned cpu rn = true := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ fetch_serverStart_eq hmem hidx heq) (by intro h; cases h)
  simpa [execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Mem.writeSized, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hsp, haddr, hval, hwr] using hnext

theorem ss_ldr32 {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt rn : Reg) (off addr : BitVec 64) (v : BitVec 32)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hmem : ServerMemOk P ctx cpu.mem)
    (haddr : cpu.readReg64 rn + off = addr)
    (hrd : cpu.mem.canRead addr 4 = true) (hval : cpu.mem.read32 addr = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rt (v.zeroExtend 64)).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < 278 := by decide)
    (heq : asmInstrToArm64 (serverStartInstrAt idx) = .ldr .W32 .W32 false rt (.Offset rn off) := by rfl)
    (hsp : checkRegSPAligned cpu rn = true := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ fetch_serverStart_eq hmem hidx heq) (by intro h; cases h)
  have htrunc : ((v.zeroExtend 64).truncate 32).zeroExtend 64 = v.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq; simp
  simpa [execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Mem.readSized, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4,
    hsp, haddr, hrd, hval, htrunc] using hnext

theorem ss_str32 {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt rn : Reg) (off addr : BitVec 64) (v : BitVec 32)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hmem : ServerMemOk P ctx cpu.mem)
    (haddr : cpu.readReg64 rn + off = addr) (hval : (cpu.readReg64 rt).truncate 32 = v)
    (hwr : cpu.mem.canWrite addr 4 = true)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.setMem (cpu.mem.write32 addr v)).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < 278 := by decide)
    (heq : asmInstrToArm64 (serverStartInstrAt idx) = .str .W32 rt (.Offset rn off) := by rfl)
    (hsp : checkRegSPAligned cpu rn = true := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ fetch_serverStart_eq hmem hidx heq) (by intro h; cases h)
  simpa [execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Mem.writeSized, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hsp, haddr, hval, hwr] using hnext

theorem ss_ldrh {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt rn : Reg) (off addr : BitVec 64) (v : BitVec 16)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hmem : ServerMemOk P ctx cpu.mem)
    (haddr : cpu.readReg64 rn + off = addr)
    (hrd : cpu.mem.canRead addr 2 = true) (hval : cpu.mem.read16 addr = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rt (v.zeroExtend 64)).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < 278 := by decide)
    (heq : asmInstrToArm64 (serverStartInstrAt idx) = .ldr .W32 .H16 false rt (.Offset rn off) := by rfl)
    (hsp : checkRegSPAligned cpu rn = true := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ fetch_serverStart_eq hmem hidx heq) (by intro h; cases h)
  have htrunc : ((v.zeroExtend 64).truncate 32).zeroExtend 64 = v.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq; simp
  simpa [execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Mem.readSized, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4,
    hsp, haddr, hrd, hval, htrunc] using hnext

theorem ss_b {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx dst : Nat) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hmem : ServerMemOk P ctx cpu.mem)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC (pcAt dst), dev⟩ tr)
    (hidx : idx < 278 := by decide)
    (heq : asmInstrToArm64 (serverStartInstrAt idx) = .b off := by rfl)
    (hdst : pcAt idx + off = pcAt dst := by decide) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ fetch_serverStart_eq hmem hidx heq) (by intro h; cases h)
  simpa [execInstPure, hpc, hdst] using hnext

theorem ss_bCond_true {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx dst : Nat) (cond : CondCode) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hmem : ServerMemOk P ctx cpu.mem)
    (hcond : ConditionHolds cond cpu.pstate = true)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC (pcAt dst), dev⟩ tr)
    (hidx : idx < 278 := by decide)
    (heq : asmInstrToArm64 (serverStartInstrAt idx) = .bCond cond off := by rfl)
    (hdst : pcAt idx + off = pcAt dst := by decide) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ fetch_serverStart_eq hmem hidx heq) (by intro h; cases h)
  simpa [execInstPure, hcond, hpc, hdst] using hnext

theorem ss_bCond_false {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (cond : CondCode) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hmem : ServerMemOk P ctx cpu.mem)
    (hcond : ConditionHolds cond cpu.pstate = false)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < 278 := by decide)
    (heq : asmInstrToArm64 (serverStartInstrAt idx) = .bCond cond off := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ fetch_serverStart_eq hmem hidx heq) (by intro h; cases h)
  simpa [execInstPure, hcond, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4] using hnext

theorem ss_cbz_true {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx dst : Nat) (rt : Reg) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hmem : ServerMemOk P ctx cpu.mem)
    (hz : cpu.readReg64 rt = 0#64)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC (pcAt dst), dev⟩ tr)
    (hidx : idx < 278 := by decide)
    (heq : asmInstrToArm64 (serverStartInstrAt idx) = .cbz .W64 false rt off := by rfl)
    (hdst : pcAt idx + off = pcAt dst := by decide) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ fetch_serverStart_eq hmem hidx heq) (by intro h; cases h)
  simpa [execInstPure, CpuState.readReg, hz, hpc, hdst] using hnext

theorem ss_cbz_false {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt : Reg) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hmem : ServerMemOk P ctx cpu.mem)
    (hnz : cpu.readReg64 rt ≠ 0#64)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < 278 := by decide)
    (heq : asmInstrToArm64 (serverStartInstrAt idx) = .cbz .W64 false rt off := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ fetch_serverStart_eq hmem hidx heq) (by intro h; cases h)
  simpa [execInstPure, CpuState.readReg, beq_false_of_ne hnz, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4] using hnext

theorem ss_cbnz_true {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx dst : Nat) (rt : Reg) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hmem : ServerMemOk P ctx cpu.mem)
    (hnz : cpu.readReg64 rt ≠ 0#64)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC (pcAt dst), dev⟩ tr)
    (hidx : idx < 278 := by decide)
    (heq : asmInstrToArm64 (serverStartInstrAt idx) = .cbz .W64 true rt off := by rfl)
    (hdst : pcAt idx + off = pcAt dst := by decide) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ fetch_serverStart_eq hmem hidx heq) (by intro h; cases h)
  simpa [execInstPure, CpuState.readReg, hnz, hpc, hdst] using hnext

theorem ss_cbnz_false {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt : Reg) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hmem : ServerMemOk P ctx cpu.mem)
    (hz : cpu.readReg64 rt = 0#64)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < 278 := by decide)
    (heq : asmInstrToArm64 (serverStartInstrAt idx) = .cbz .W64 true rt off := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ fetch_serverStart_eq hmem hidx heq) (by intro h; cases h)
  simpa [execInstPure, CpuState.readReg, hz, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4] using hnext



theorem applySyscall_eq_syscallRetState {cpu : Arm64.State} {idx : Nat} (hpc : cpu.pc = pcAt idx)
    (m : Arm64.Memory) (os : AsmCore.LinuxOsState) (ret : BitVec 64) (sve' : SveState) :
    ({ applySyscallResult cpu (AsmCore.SyscallResult.retVal m os ret) with sve := sve' } : Arm64.State) =
      syscallRetState cpu m os ret sve' (pcAt (idx + 1)) := by
  cases cpu
  dsimp only at hpc
  simp only [AsmCore.SyscallResult.retVal, syscallRetState, hpc, pcAt_add4, ↓reduceIte]

end Vane.Proofs.Elf.ServerStepComb
