module

public import Vane.Proofs.Elf.Core.CodeTree
public import Vane.Proofs.Elf.Core.LeafMem
import Vane.Proofs.Elf.Core.StepComb
import Vane.Proofs.Elf.Core.StepRules

public section

/-!
# Flat `GprBank` & Reflective Straight-Line Block Stepper (`Vane.Proofs.Elf.Core.BlockStepper`)

Pure-Lean adaptation of the flat register-bank (`MachineRegs`) and straight-line block
functionalization (`FunctionalizeBlock`) patterns for AArch64 ELF server proofs:
1. `GprBank`: 4×8-register quadrant structure (`q0`..`q3 : Bank8`, slot 31 zeroed) with `O(1)`
   definitional field lookup (`GprBank.get`) and update (`GprBank.set`), eliminating quadratic
   `readReg64_writeReg64_diff_reg` peeling across straight-line basic blocks.
2. `BlockState`, `evalPureInstr`, `evalPureBlock`, `blockIsPure`, `blockMemPre`: total pure-Lean
   symbolic evaluator over all 22 straight-line non-branch, non-`svc0` `AsmInstr` constructors
   (`movz64`..`strbImm`), reducing by kernel WHNF with zero `Option` plumbing.
3. `reaches_of_evalPureBlock` & `reaches_of_evalPureBlock_ro`: one-shot soundness theorems
   discharging an entire straight-line `CodeSliceLoaded` basic block in a single step,
   automatically preserving `MemFramePreserved`, `os`, `dev`, and untouched registers via
   `blockDoesNotWrite` / `blockWritesOnlyScratch` / `blockWritesSubset`.
-/

namespace Vane.Proofs.Elf.Core.BlockStepper

open AsmCore
open Arm64
open Vane.Elf
open Vane.Elf.AArch64
open Vane.Spec
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Proofs.Elf.Decode
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.Core.StepComb
open Vane.Proofs.Elf.Core.LeafMem
open Vane.Proofs.Elf.Core.CodeTree

-- ============================================================================
-- 1. Flat 4×8-Register `GprBank` Representation
-- ============================================================================

/-- 8-register flat bank used as a 4-way quadrant of `GprBank` (keeps struct updates small). -/
structure Bank8 where
  r0 : BitVec 64
  r1 : BitVec 64
  r2 : BitVec 64
  r3 : BitVec 64
  r4 : BitVec 64
  r5 : BitVec 64
  r6 : BitVec 64
  r7 : BitVec 64

/-- Read slot `i < 8` from a `Bank8`. -/
@[expose] def Bank8.get (b : Bank8) (i : Nat) : BitVec 64 :=
  match i with
  | 0 => b.r0 | 1 => b.r1 | 2 => b.r2 | 3 => b.r3
  | 4 => b.r4 | 5 => b.r5 | 6 => b.r6 | _ => b.r7

/-- Update slot `i < 8` in a `Bank8`. -/
@[expose] def Bank8.set (b : Bank8) (i : Nat) (v : BitVec 64) : Bank8 :=
  match i with
  | 0 => { b with r0 := v } | 1 => { b with r1 := v }
  | 2 => { b with r2 := v } | 3 => { b with r3 := v }
  | 4 => { b with r4 := v } | 5 => { b with r5 := v }
  | 6 => { b with r6 := v } | _ => { b with r7 := v }

/-- Flat 4×8-register GPR bank (`x0`..`x30`, with slot 31 zeroed) for `O(1)` definitional projection. -/
structure GprBank where
  q0 : Bank8
  q1 : Bank8
  q2 : Bank8
  q3 : Bank8

/-- Snapshot all 31 GPRs from an `Arm64.State`. -/
@[expose] def GprBank.ofCpu (cpu : Arm64.State) : GprBank where
  q0 := ⟨cpu.readReg64 (.gpr 0#5),  cpu.readReg64 (.gpr 1#5),  cpu.readReg64 (.gpr 2#5),  cpu.readReg64 (.gpr 3#5),
         cpu.readReg64 (.gpr 4#5),  cpu.readReg64 (.gpr 5#5),  cpu.readReg64 (.gpr 6#5),  cpu.readReg64 (.gpr 7#5)⟩
  q1 := ⟨cpu.readReg64 (.gpr 8#5),  cpu.readReg64 (.gpr 9#5),  cpu.readReg64 (.gpr 10#5), cpu.readReg64 (.gpr 11#5),
         cpu.readReg64 (.gpr 12#5), cpu.readReg64 (.gpr 13#5), cpu.readReg64 (.gpr 14#5), cpu.readReg64 (.gpr 15#5)⟩
  q2 := ⟨cpu.readReg64 (.gpr 16#5), cpu.readReg64 (.gpr 17#5), cpu.readReg64 (.gpr 18#5), cpu.readReg64 (.gpr 19#5),
         cpu.readReg64 (.gpr 20#5), cpu.readReg64 (.gpr 21#5), cpu.readReg64 (.gpr 22#5), cpu.readReg64 (.gpr 23#5)⟩
  q3 := ⟨cpu.readReg64 (.gpr 24#5), cpu.readReg64 (.gpr 25#5), cpu.readReg64 (.gpr 26#5), cpu.readReg64 (.gpr 27#5),
         cpu.readReg64 (.gpr 28#5), cpu.readReg64 (.gpr 29#5), cpu.readReg64 (.gpr 30#5), 0#64⟩

/-- Read GPR `r` from a `GprBank` (`31#5` returns `0#64`). -/
@[expose] def GprBank.get (b : GprBank) (r : BitVec 5) : BitVec 64 :=
  match r.toNat / 8 with
  | 0 => b.q0.get (r.toNat % 8)
  | 1 => b.q1.get (r.toNat % 8)
  | 2 => b.q2.get (r.toNat % 8)
  | _ => if r.toNat % 8 == 7 then 0#64 else b.q3.get (r.toNat % 8)

/-- Update GPR `r` in a `GprBank` (`31#5` is a no-op). -/
@[expose] def GprBank.set (b : GprBank) (r : BitVec 5) (v : BitVec 64) : GprBank :=
  match r.toNat / 8 with
  | 0 => { b with q0 := b.q0.set (r.toNat % 8) v }
  | 1 => { b with q1 := b.q1.set (r.toNat % 8) v }
  | 2 => { b with q2 := b.q2.set (r.toNat % 8) v }
  | _ => if r.toNat % 8 == 7 then b else { b with q3 := b.q3.set (r.toNat % 8) v }

private theorem Bank8.ext {a b : Bank8} (h : ∀ i < 8, a.get i = b.get i) : a = b := by
  cases a; cases b
  congr 1
  · exact h 0 (by decide)
  · exact h 1 (by decide)
  · exact h 2 (by decide)
  · exact h 3 (by decide)
  · exact h 4 (by decide)
  · exact h 5 (by decide)
  · exact h 6 (by decide)
  · exact h 7 (by decide)

private theorem Bank8.get_set_self (b : Bank8) {i : Nat} (hi : i < 8) (v : BitVec 64) :
    (b.set i v).get i = v := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | _ + 8 => omega

private theorem Bank8.get_set_ne (b : Bank8) {i j : Nat} (hi : i < 8) (hj : j < 8) (hne : j ≠ i) (v : BitVec 64) :
    (b.set i v).get j = b.get j := by
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 | 7, 7 => exact absurd rfl hne
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, 7
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, 6 | 3, 7
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6 | 4, 7
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6 | 5, 7
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 7
  | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, 5 | 7, 6 => rfl
  | _ + 8, _ => omega
  | _, _ + 8 => omega

private theorem GprBank.ext_q3zero {a b : GprBank}
    (ha31 : a.q3.r7 = 0#64) (hb31 : b.q3.r7 = 0#64)
    (h : ∀ r : BitVec 5, a.get r = b.get r) : a = b := by
  cases a with | mk aq0 aq1 aq2 aq3 =>
  cases b with | mk bq0 bq1 bq2 bq3 =>
  congr 1
  · apply Bank8.ext; intro i hi
    match i with
    | 0 => exact h 0#5 | 1 => exact h 1#5 | 2 => exact h 2#5 | 3 => exact h 3#5
    | 4 => exact h 4#5 | 5 => exact h 5#5 | 6 => exact h 6#5 | 7 => exact h 7#5
    | _ + 8 => omega
  · apply Bank8.ext; intro i hi
    match i with
    | 0 => exact h 8#5 | 1 => exact h 9#5 | 2 => exact h 10#5 | 3 => exact h 11#5
    | 4 => exact h 12#5 | 5 => exact h 13#5 | 6 => exact h 14#5 | 7 => exact h 15#5
    | _ + 8 => omega
  · apply Bank8.ext; intro i hi
    match i with
    | 0 => exact h 16#5 | 1 => exact h 17#5 | 2 => exact h 18#5 | 3 => exact h 19#5
    | 4 => exact h 20#5 | 5 => exact h 21#5 | 6 => exact h 22#5 | 7 => exact h 23#5
    | _ + 8 => omega
  · apply Bank8.ext; intro i hi
    match i with
    | 0 => exact h 24#5 | 1 => exact h 25#5 | 2 => exact h 26#5 | 3 => exact h 27#5
    | 4 => exact h 28#5 | 5 => exact h 29#5 | 6 => exact h 30#5
    | 7 => exact ha31.trans hb31.symm
    | _ + 8 => omega

private theorem GprBank.q3_r7_set (b : GprBank) (rd : BitVec 5) (v : BitVec 64)
    (h : b.q3.r7 = 0#64) : (b.set rd v).q3.r7 = 0#64 := by
  have hlt := rd.isLt
  unfold GprBank.set
  match hq : rd.toNat / 8 with
  | 0 | 1 | 2 => exact h
  | 3 =>
    by_cases h7 : rd.toNat % 8 = 7
    · simp [h7, h]
    · simp only [beq_false_of_ne h7, Bool.false_eq_true, ↓reduceIte]
      have hne : (7 : Nat) ≠ rd.toNat % 8 := fun heq => h7 heq.symm
      exact (Bank8.get_set_ne b.q3 (by omega) (by decide) hne v).trans h
  | _ + 4 => omega

private theorem GprBank.get_ofCpu (cpu : Arm64.State) (r : BitVec 5) :
    (GprBank.ofCpu cpu).get r = cpu.readReg64 (.gpr r) := by
  have hlt := r.isLt
  have hof : ∀ n < 32, r.toNat = n → r = BitVec.ofNat 5 n := fun n hn h => by
    apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  match hn : r.toNat with
  | 0  => rw [hof 0  (by omega) hn]; rfl | 1  => rw [hof 1  (by omega) hn]; rfl
  | 2  => rw [hof 2  (by omega) hn]; rfl | 3  => rw [hof 3  (by omega) hn]; rfl
  | 4  => rw [hof 4  (by omega) hn]; rfl | 5  => rw [hof 5  (by omega) hn]; rfl
  | 6  => rw [hof 6  (by omega) hn]; rfl | 7  => rw [hof 7  (by omega) hn]; rfl
  | 8  => rw [hof 8  (by omega) hn]; rfl | 9  => rw [hof 9  (by omega) hn]; rfl
  | 10 => rw [hof 10 (by omega) hn]; rfl | 11 => rw [hof 11 (by omega) hn]; rfl
  | 12 => rw [hof 12 (by omega) hn]; rfl | 13 => rw [hof 13 (by omega) hn]; rfl
  | 14 => rw [hof 14 (by omega) hn]; rfl | 15 => rw [hof 15 (by omega) hn]; rfl
  | 16 => rw [hof 16 (by omega) hn]; rfl | 17 => rw [hof 17 (by omega) hn]; rfl
  | 18 => rw [hof 18 (by omega) hn]; rfl | 19 => rw [hof 19 (by omega) hn]; rfl
  | 20 => rw [hof 20 (by omega) hn]; rfl | 21 => rw [hof 21 (by omega) hn]; rfl
  | 22 => rw [hof 22 (by omega) hn]; rfl | 23 => rw [hof 23 (by omega) hn]; rfl
  | 24 => rw [hof 24 (by omega) hn]; rfl | 25 => rw [hof 25 (by omega) hn]; rfl
  | 26 => rw [hof 26 (by omega) hn]; rfl | 27 => rw [hof 27 (by omega) hn]; rfl
  | 28 => rw [hof 28 (by omega) hn]; rfl | 29 => rw [hof 29 (by omega) hn]; rfl
  | 30 => rw [hof 30 (by omega) hn]; rfl | 31 => rw [hof 31 (by omega) hn]; rfl
  | _ + 32 => omega

private theorem GprBank.get_set_ne (b : GprBank) {rd r : BitVec 5} (hne : r ≠ rd) (v : BitVec 64) :
    (b.set rd v).get r = b.get r := by
  have hlt1 := rd.isLt; have hlt2 := r.isLt
  have hneN : r.toNat ≠ rd.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
  unfold GprBank.set GprBank.get
  match hqd : rd.toNat / 8, hqr : r.toNat / 8 with
  | 0, 0 => exact Bank8.get_set_ne b.q0 (by omega) (by omega) (by omega) v
  | 1, 1 => exact Bank8.get_set_ne b.q1 (by omega) (by omega) (by omega) v
  | 2, 2 => exact Bank8.get_set_ne b.q2 (by omega) (by omega) (by omega) v
  | 3, 3 =>
    by_cases hd7 : rd.toNat % 8 = 7
    · simp [hd7]
    · by_cases hr7 : r.toNat % 8 = 7
      · simp [hr7]
      · simp only [beq_false_of_ne hd7, beq_false_of_ne hr7, Bool.false_eq_true, ↓reduceIte]
        exact Bank8.get_set_ne b.q3 (by omega) (by omega) (by omega) v
  | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3 => rfl
  | 3, 0 | 3, 1 | 3, 2 =>
    by_cases hd7 : rd.toNat % 8 = 7 <;> simp [hd7]
  | _ + 4, _ => omega
  | _, _ + 4 => omega

private theorem GprBank.get_set_self (b : GprBank) {rd : BitVec 5} (h31 : rd ≠ 31#5) (v : BitVec 64) :
    (b.set rd v).get rd = v := by
  have hlt := rd.isLt
  have hne31 : rd.toNat ≠ 31 := fun h => h31 (BitVec.eq_of_toNat_eq h)
  unfold GprBank.set GprBank.get
  match hq : rd.toNat / 8 with
  | 0 => exact Bank8.get_set_self b.q0 (by omega) v
  | 1 => exact Bank8.get_set_self b.q1 (by omega) v
  | 2 => exact Bank8.get_set_self b.q2 (by omega) v
  | 3 =>
    have hne7 : rd.toNat % 8 ≠ 7 := by omega
    simp only [beq_false_of_ne hne7, Bool.false_eq_true, ↓reduceIte]
    exact Bank8.get_set_self b.q3 (by omega) v
  | _ + 4 => omega

private theorem GprBank.get_31 (b : GprBank) : b.get 31#5 = 0#64 := rfl

private theorem GprBank.set_31 (b : GprBank) (v : BitVec 64) : b.set 31#5 v = b := rfl

private theorem readReg64_fromZRBits (cpu : Arm64.State) (r : BitVec 5) :
    cpu.readReg64 (Reg.fromZRBits r) = (GprBank.ofCpu cpu).get r := by
  unfold Reg.fromZRBits
  by_cases h : r = 31#5
  · subst h; rfl
  · simp [h, GprBank.get_ofCpu]

private theorem readReg64_fromSPBits (cpu : Arm64.State) {r : BitVec 5} (h : r ≠ 31#5) :
    cpu.readReg64 (Reg.fromSPBits r) = (GprBank.ofCpu cpu).get r := by
  unfold Reg.fromSPBits
  simp [h, GprBank.get_ofCpu]

private theorem checkRegSPAligned_fromSPBits (cpu : Arm64.State) {r : BitVec 5} (h : r ≠ 31#5) :
    checkRegSPAligned cpu (Reg.fromSPBits r) = true := by
  unfold Reg.fromSPBits
  simp [h, checkRegSPAligned]

private theorem ofCpu_writeReg64_gpr (cpu : Arm64.State) (rd : BitVec 5) (v : BitVec 64) :
    GprBank.ofCpu (cpu.writeReg64 (.gpr rd) v) = (GprBank.ofCpu cpu).set rd v := by
  apply GprBank.ext_q3zero rfl (GprBank.q3_r7_set _ rd v rfl); intro r
  rw [GprBank.get_ofCpu, readReg64_writeReg64_gpr]
  by_cases h31 : r = 31#5
  · subst h31; simp [GprBank.get_31]
  · by_cases hrd : r = rd
    · subst hrd; simp [h31, GprBank.get_set_self _ h31]
    · simp [h31, hrd, GprBank.get_set_ne _ hrd, GprBank.get_ofCpu]

private theorem ofCpu_writeReg64_fromZRBits (cpu : Arm64.State) (rd : BitVec 5) (v : BitVec 64) :
    GprBank.ofCpu (cpu.writeReg64 (Reg.fromZRBits rd) v) = (GprBank.ofCpu cpu).set rd v := by
  unfold Reg.fromZRBits
  by_cases h : rd = 31#5
  · subst h; simp [GprBank.set_31]; rfl
  · simp [h, ofCpu_writeReg64_gpr]

private theorem ofCpu_writeReg64_fromSPBits (cpu : Arm64.State) {rd : BitVec 5} (h : rd ≠ 31#5) (v : BitVec 64) :
    GprBank.ofCpu (cpu.writeReg64 (Reg.fromSPBits rd) v) = (GprBank.ofCpu cpu).set rd v := by
  unfold Reg.fromSPBits
  simp [h, ofCpu_writeReg64_gpr]

-- ============================================================================
-- 2. Symbolic `BlockState` & Pure-Lean Straight-Line Executor
-- ============================================================================

/-- Flat symbolic state threaded through a straight-line basic block. -/
structure BlockState where
  regs   : GprBank
  pstate : AsmCore.PState
  mem    : Arm64.Memory

/-- Snapshot `BlockState` from an `Arm64.State`. -/
@[expose] def BlockState.ofCpu (cpu : Arm64.State) : BlockState :=
  ⟨GprBank.ofCpu cpu, cpu.pstate, cpu.mem⟩

private theorem ofCpu_writeReg64_setPC_zr (cpu : Arm64.State) (rd : BitVec 5) (v p : BitVec 64) :
    BlockState.ofCpu ((cpu.writeReg64 (Reg.fromZRBits rd) v).setPC p) =
      { BlockState.ofCpu cpu with regs := (GprBank.ofCpu cpu).set rd v } := by
  unfold BlockState.ofCpu
  have hr : GprBank.ofCpu ((cpu.writeReg64 (Reg.fromZRBits rd) v).setPC p) = (GprBank.ofCpu cpu).set rd v :=
    ofCpu_writeReg64_fromZRBits cpu rd v
  rw [hr]
  cases Reg.fromZRBits rd <;> rfl

private theorem ofCpu_writeReg64_setPC_sp (cpu : Arm64.State) {rd : BitVec 5} (h : rd ≠ 31#5) (v p : BitVec 64) :
    BlockState.ofCpu ((cpu.writeReg64 (Reg.fromSPBits rd) v).setPC p) =
      { BlockState.ofCpu cpu with regs := (GprBank.ofCpu cpu).set rd v } := by
  unfold BlockState.ofCpu
  have hr : GprBank.ofCpu ((cpu.writeReg64 (Reg.fromSPBits rd) v).setPC p) = (GprBank.ofCpu cpu).set rd v :=
    ofCpu_writeReg64_fromSPBits cpu h v
  rw [hr]
  cases Reg.fromSPBits rd <;> rfl

private theorem ofCpu_setPState_setPC (cpu : Arm64.State) (ps : AsmCore.PState) (p : BitVec 64) :
    BlockState.ofCpu ((cpu.setPState ps).setPC p) = { BlockState.ofCpu cpu with pstate := ps } := rfl

/-- Total pure-Lean semantics for one straight-line non-branch, non-`svc0` `AsmInstr`
    (reduces directly by kernel WHNF without `Option` plumbing; memory/SP preconditions are
    factored out into `blockIsPure` and `blockMemPre`). -/
@[expose] def evalPureInstr (st : BlockState) : AsmInstr → BlockState
  | .movz64 rd imm16 hw =>
    { st with regs := st.regs.set rd (imm16.zeroExtend 64 <<< (hw.toNat * 16)) }
  | .movk64 rd imm16 hw =>
    let sh := hw.toNat * 16
    let v := (st.regs.get rd &&& ~~~(0xffff#64 <<< sh)) ||| (imm16.zeroExtend 64 <<< sh)
    { st with regs := st.regs.set rd v }
  | .movn64 rd imm16 hw =>
    { st with regs := st.regs.set rd (~~~(imm16.zeroExtend 64 <<< (hw.toNat * 16))) }
  | .movReg64 rd rm =>
    { st with regs := st.regs.set rd (st.regs.get rm) }
  | .addImm64 rd rn imm12 =>
    { st with regs := st.regs.set rd (st.regs.get rn + imm12.zeroExtend 64) }
  | .subImm64 rd rn imm12 =>
    { st with regs := st.regs.set rd (st.regs.get rn - imm12.zeroExtend 64) }
  | .addRegLsl64 rd rn rm sh =>
    if sh == 0#6 then { st with regs := st.regs.set rd (st.regs.get rn + st.regs.get rm) }
    else { st with regs := st.regs.set rd (st.regs.get rn + (st.regs.get rm <<< (sh.toNat % 64))) }
  | .subReg64 rd rn rm =>
    { st with regs := st.regs.set rd (st.regs.get rn - st.regs.get rm) }
  | .andReg64 rd rn rm =>
    { st with regs := st.regs.set rd (st.regs.get rn &&& st.regs.get rm) }
  | .eorReg64 rd rn rm =>
    { st with regs := st.regs.set rd (st.regs.get rn ^^^ st.regs.get rm) }
  | .mvn64 rd rm =>
    { st with regs := st.regs.set rd (~~~(st.regs.get rm)) }
  | .mul64 rd rn rm =>
    { st with regs := st.regs.set rd (st.regs.get rn * st.regs.get rm) }
  | .cmpImm64 rn imm12 =>
    { st with pstate := (AddWithCarry64 (st.regs.get rn) (~~~(imm12.zeroExtend 64)) true).2 }
  | .cmpReg64 rn rm =>
    { st with pstate := (AddWithCarry64 (st.regs.get rn) (~~~(st.regs.get rm)) true).2 }
  | .ldr64Imm rt rn imm12 =>
    let addr := st.regs.get rn + (imm12.zeroExtend 64 <<< 3)
    { st with regs := st.regs.set rt (st.mem.read64 addr) }
  | .str64Imm rt rn imm12 =>
    let addr := st.regs.get rn + (imm12.zeroExtend 64 <<< 3)
    { st with mem := st.mem.write64 addr (st.regs.get rt) }
  | .ldr32Imm rt rn imm12 =>
    let addr := st.regs.get rn + (imm12.zeroExtend 64 <<< 2)
    { st with regs := st.regs.set rt ((st.mem.read32 addr).zeroExtend 64) }
  | .str32Imm rt rn imm12 =>
    let addr := st.regs.get rn + (imm12.zeroExtend 64 <<< 2)
    { st with mem := st.mem.write32 addr ((st.regs.get rt).truncate 32) }
  | .ldrhImm rt rn imm12 =>
    let addr := st.regs.get rn + (imm12.zeroExtend 64 <<< 1)
    { st with regs := st.regs.set rt ((st.mem.read16 addr).zeroExtend 64) }
  | .strhImm rt rn imm12 =>
    let addr := st.regs.get rn + (imm12.zeroExtend 64 <<< 1)
    { st with mem := st.mem.write16 addr ((st.regs.get rt).truncate 16) }
  | .ldrbImm rt rn imm12 =>
    let addr := st.regs.get rn + imm12.zeroExtend 64
    { st with regs := st.regs.set rt ((st.mem.read8 addr).zeroExtend 64) }
  | .strbImm rt rn imm12 =>
    let addr := st.regs.get rn + imm12.zeroExtend 64
    { st with mem := st.mem.write8 addr ((st.regs.get rt).truncate 8) }
  | .b _ | .bl _ | .ret | .bCond _ _ | .cbz64 _ _ | .cbnz64 _ _ | .svc0 => st

/-- Total pure-Lean straight-line block evaluator over `List AsmInstr`. -/
@[expose] def evalPureBlock : List AsmInstr → BlockState → BlockState
  | [], st => st
  | ins :: rest, st => evalPureBlock rest (evalPureInstr st ins)

/-- True iff `ins` is a straight-line non-branch, non-`svc0` instruction without SP (`31#5`) in SP slots. -/
@[expose] def instrIsPure : AsmInstr → Bool
  | .movz64 _ _ _ | .movk64 _ _ _ | .movn64 _ _ _ | .movReg64 _ _
  | .addRegLsl64 _ _ _ _ | .subReg64 _ _ _ | .andReg64 _ _ _ | .eorReg64 _ _ _
  | .mvn64 _ _ | .mul64 _ _ _ | .cmpReg64 _ _ => true
  | .addImm64 rd rn _ | .subImm64 rd rn _ => rd != 31#5 && rn != 31#5
  | .cmpImm64 rn _ | .ldr64Imm _ rn _ | .str64Imm _ rn _
  | .ldr32Imm _ rn _ | .str32Imm _ rn _ | .ldrhImm _ rn _
  | .strhImm _ rn _ | .ldrbImm _ rn _ | .strbImm _ rn _ => rn != 31#5
  | .b _ | .bl _ | .ret | .bCond _ _ | .cbz64 _ _ | .cbnz64 _ _ | .svc0 => false

/-- True iff every instruction in `insns` satisfies `instrIsPure`. -/
@[expose] def blockIsPure (insns : List AsmInstr) : Bool :=
  insns.all instrIsPure

/-- Conjunction of `canRead`/`canWrite` memory preconditions along a straight-line block.
    Pure ALU/compare instructions emit zero proof obligations. -/
@[expose] def blockMemPre : List AsmInstr → BlockState → Prop
  | [], _ => True
  | ins :: rest, st =>
    match ins with
    | .ldr64Imm _ rn imm12 =>
      st.mem.canRead (st.regs.get rn + (imm12.zeroExtend 64 <<< 3)) 8 = true ∧
        blockMemPre rest (evalPureInstr st ins)
    | .str64Imm _ rn imm12 =>
      st.mem.canWrite (st.regs.get rn + (imm12.zeroExtend 64 <<< 3)) 8 = true ∧
        blockMemPre rest (evalPureInstr st ins)
    | .ldr32Imm _ rn imm12 =>
      st.mem.canRead (st.regs.get rn + (imm12.zeroExtend 64 <<< 2)) 4 = true ∧
        blockMemPre rest (evalPureInstr st ins)
    | .str32Imm _ rn imm12 =>
      st.mem.canWrite (st.regs.get rn + (imm12.zeroExtend 64 <<< 2)) 4 = true ∧
        blockMemPre rest (evalPureInstr st ins)
    | .ldrhImm _ rn imm12 =>
      st.mem.canRead (st.regs.get rn + (imm12.zeroExtend 64 <<< 1)) 2 = true ∧
        blockMemPre rest (evalPureInstr st ins)
    | .strhImm _ rn imm12 =>
      st.mem.canWrite (st.regs.get rn + (imm12.zeroExtend 64 <<< 1)) 2 = true ∧
        blockMemPre rest (evalPureInstr st ins)
    | .ldrbImm _ rn imm12 =>
      st.mem.canRead (st.regs.get rn + imm12.zeroExtend 64) 1 = true ∧
        blockMemPre rest (evalPureInstr st ins)
    | .strbImm _ rn imm12 =>
      st.mem.canWrite (st.regs.get rn + imm12.zeroExtend 64) 1 = true ∧
        blockMemPre rest (evalPureInstr st ins)
    | _ => blockMemPre rest (evalPureInstr st ins)

-- ============================================================================
-- 3. Decidable Register-Footprint & Read-Only Predicates
-- ============================================================================

/-- Destination GPR written by a straight-line `AsmInstr`, if any. -/
@[expose] def instrDestReg? : AsmInstr → Option (BitVec 5)
  | .movz64 rd _ _ | .movk64 rd _ _ | .movn64 rd _ _ | .movReg64 rd _
  | .addImm64 rd _ _ | .subImm64 rd _ _ | .addRegLsl64 rd _ _ _ | .subReg64 rd _ _
  | .andReg64 rd _ _ | .eorReg64 rd _ _ | .mvn64 rd _ | .mul64 rd _ _
  | .ldr64Imm rd _ _ | .ldr32Imm rd _ _ | .ldrhImm rd _ _ | .ldrbImm rd _ _ => some rd
  | _ => none

/-- True iff no instruction in `insns` writes GPR `r` (or `r == 31#5`). -/
@[expose] def blockDoesNotWrite (r : BitVec 5) (insns : List AsmInstr) : Bool :=
  insns.all fun ins =>
    match instrDestReg? ins with
    | none => true
    | some rd => rd == 31#5 || rd != r

/-- True iff every GPR written by `insns` is a scratch register (`< 16` or `≥ 29`),
    leaving callee-saved registers `x16..x28` untouched. -/
@[expose] def blockWritesOnlyScratch (insns : List AsmInstr) : Bool :=
  insns.all fun ins =>
    match instrDestReg? ins with
    | none => true
    | some rd => rd.toNat < 16 || 29 ≤ rd.toNat

/-- True iff every GPR written by `insns` is either `31#5` or in `allowed`. -/
@[expose] def blockWritesSubset (allowed : List (BitVec 5)) (insns : List AsmInstr) : Bool :=
  insns.all fun ins =>
    match instrDestReg? ins with
    | none => true
    | some rd => rd == 31#5 || allowed.contains rd

/-- True iff `ins` performs no memory write (`str*`). -/
@[expose] def instrIsReadOnly : AsmInstr → Bool
  | .str64Imm _ _ _ | .str32Imm _ _ _ | .strhImm _ _ _ | .strbImm _ _ _ => false
  | _ => true

/-- True iff `insns` performs no memory writes (`str*`). -/
@[expose] def blockIsReadOnly (insns : List AsmInstr) : Bool :=
  insns.all instrIsReadOnly

theorem blockDoesNotWrite_of_callee {insns : List AsmInstr} {r : BitVec 5}
    (hlo : 16 ≤ r.toNat) (hhi : r.toNat ≤ 28) (h : blockWritesOnlyScratch insns = true) :
    blockDoesNotWrite r insns = true := by
  simp only [blockDoesNotWrite, List.all_eq_true]
  intro ins hins
  have h1 := List.all_eq_true.mp h ins hins
  cases hd : instrDestReg? ins with
  | none => rfl
  | some rd =>
    simp only [hd, Bool.or_eq_true, decide_eq_true_eq] at h1
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
    right; intro heq; subst heq; omega

theorem blockDoesNotWrite_of_not_contains {allowed : List (BitVec 5)} {insns : List AsmInstr}
    {r : BitVec 5} (hnot : allowed.contains r = false) (h : blockWritesSubset allowed insns = true) :
    blockDoesNotWrite r insns = true := by
  simp only [blockDoesNotWrite, List.all_eq_true]
  intro ins hins
  have h1 := List.all_eq_true.mp h ins hins
  cases hd : instrDestReg? ins with
  | none => rfl
  | some rd =>
    simp only [hd, Bool.or_eq_true, beq_iff_eq] at h1
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
    rcases h1 with rfl | hc
    · exact Or.inl rfl
    · right; intro heq; subst heq; rw [hnot] at hc; cases hc

-- ============================================================================
-- 4. One-Shot Soundness Theorems (`reaches_of_evalPureBlock[_ro]`)
-- ============================================================================

private theorem memFramePreserved_write16 {m : Arm64.Memory} {addr : BitVec 64} (v : BitVec 16)
    (hw : m.canWrite addr 2 = true) :
    MemFramePreserved m (m.write16 addr v) := by
  unfold Mem.write16
  simp only [BitVec.add_zero]
  rcases canWrite_split hw with ⟨h0, h1⟩
  have hf0 := memFramePreserved_write8 (v.extractLsb' 0 8) h0
  exact hf0.trans (memFramePreserved_write8 (v.extractLsb' 8 8) (hf0.canWrite h1))

private theorem evalPureInstr_preserves_reg (st : BlockState) (ins : AsmInstr) (r : BitVec 5)
    (hnw : (match instrDestReg? ins with | none => true | some rd => rd == 31#5 || rd != r) = true) :
    (evalPureInstr st ins).regs.get r = st.regs.get r := by
  have hset : ∀ (rd : BitVec 5) (v : BitVec 64), (rd == 31#5 || rd != r) = true →
      (st.regs.set rd v).get r = st.regs.get r := fun rd v h => by
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
    rcases h with rfl | hne
    · rfl
    · exact GprBank.get_set_ne _ (Ne.symm hne) _
  cases ins <;> simp only [evalPureInstr, instrDestReg?] at hnw ⊢
  all_goals try split
  all_goals first | rfl | exact hset _ _ hnw

private theorem evalPureInstr_mem_ro (st : BlockState) (ins : AsmInstr)
    (hro : instrIsReadOnly ins = true) :
    (evalPureInstr st ins).mem = st.mem := by
  cases ins <;> simp only [evalPureInstr, instrIsReadOnly] at hro ⊢
  all_goals try (cases hro; done)
  all_goals try split
  all_goals rfl

private abbrev instrMemPre (ins : AsmInstr) (st : BlockState) : Prop :=
  match ins with
  | .ldr64Imm _ rn imm12 => st.mem.canRead (st.regs.get rn + (imm12.zeroExtend 64 <<< 3)) 8 = true
  | .str64Imm _ rn imm12 => st.mem.canWrite (st.regs.get rn + (imm12.zeroExtend 64 <<< 3)) 8 = true
  | .ldr32Imm _ rn imm12 => st.mem.canRead (st.regs.get rn + (imm12.zeroExtend 64 <<< 2)) 4 = true
  | .str32Imm _ rn imm12 => st.mem.canWrite (st.regs.get rn + (imm12.zeroExtend 64 <<< 2)) 4 = true
  | .ldrhImm _ rn imm12  => st.mem.canRead (st.regs.get rn + (imm12.zeroExtend 64 <<< 1)) 2 = true
  | .strhImm _ rn imm12  => st.mem.canWrite (st.regs.get rn + (imm12.zeroExtend 64 <<< 1)) 2 = true
  | .ldrbImm _ rn imm12  => st.mem.canRead (st.regs.get rn + imm12.zeroExtend 64) 1 = true
  | .strbImm _ rn imm12  => st.mem.canWrite (st.regs.get rn + imm12.zeroExtend 64) 1 = true
  | _ => True

private theorem blockMemPre_cons_split (ins : AsmInstr) (rest : List AsmInstr) (st : BlockState)
    (h : blockMemPre (ins :: rest) st) :
    instrMemPre ins st ∧ blockMemPre rest (evalPureInstr st ins) := by
  cases ins <;> first | exact h | exact ⟨trivial, h⟩

private theorem evalPureInstr_sound {target : TaskStream.Target}
    {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    {idx : Nat} {ins : AsmInstr}
    (hrun : cpu.status = .Running)
    (hpc : cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some (asmInstrToArm64 ins))
    (hpure : instrIsPure ins = true)
    (hmpre : instrMemPre ins (BlockState.ofCpu cpu))
    (hnext : ∀ cpu' : Arm64.State,
      cpu'.status = .Running →
      cpu'.pc = pcAt (idx + 1) →
      BlockState.ofCpu cpu' = evalPureInstr (BlockState.ofCpu cpu) ins →
      MemFramePreserved cpu.mem cpu'.mem →
      cpu'.os = cpu.os →
      VaneServerStepReachesTrace target done ⟨cpu', dev⟩ tr) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  cases ins with
  | movz64 rd imm16 hw =>
    refine step_movz idx (Reg.fromZRBits rd) imm16 (hw.toNat * 16) (imm16.zeroExtend 64 <<< (hw.toNat * 16))
      hrun hpc hfetch ?_ rfl
    exact hnext _ hrun rfl (ofCpu_writeReg64_setPC_zr cpu rd _ _) (MemFramePreserved.refl _) rfl
  | movk64 rd imm16 hw =>
    refine step_movk idx (Reg.fromZRBits rd) imm16 (hw.toNat * 16)
      (((GprBank.ofCpu cpu).get rd &&& ~~~(0xffff#64 <<< (hw.toNat * 16))) ||| (imm16.zeroExtend 64 <<< (hw.toNat * 16)))
      hrun hpc hfetch (by rw [readReg64_fromZRBits]) ?_
    exact hnext _ hrun rfl (ofCpu_writeReg64_setPC_zr cpu rd _ _) (MemFramePreserved.refl _) rfl
  | movn64 rd imm16 hw =>
    refine step_movn idx (Reg.fromZRBits rd) imm16 (hw.toNat * 16) (~~~(imm16.zeroExtend 64 <<< (hw.toNat * 16)))
      hrun hpc hfetch ?_ rfl
    exact hnext _ hrun rfl (ofCpu_writeReg64_setPC_zr cpu rd _ _) (MemFramePreserved.refl _) rfl
  | movReg64 rd rm =>
    refine step_movReg idx (Reg.fromZRBits rd) (Reg.fromZRBits rm) ((GprBank.ofCpu cpu).get rm)
      hrun hpc hfetch (readReg64_fromZRBits cpu rm) ?_
    exact hnext _ hrun rfl (ofCpu_writeReg64_setPC_zr cpu rd _ _) (MemFramePreserved.refl _) rfl
  | addImm64 rd rn imm12 =>
    simp only [instrIsPure, Bool.and_eq_true, bne_iff_ne] at hpure
    refine step_addImm idx (Reg.fromSPBits rd) (Reg.fromSPBits rn) imm12 false
      ((GprBank.ofCpu cpu).get rn + imm12.zeroExtend 64) hrun hpc hfetch
      (by simp [readReg64_fromSPBits cpu hpure.2]) ?_
    exact hnext _ hrun rfl (ofCpu_writeReg64_setPC_sp cpu hpure.1 _ _) (MemFramePreserved.refl _) rfl
  | subImm64 rd rn imm12 =>
    simp only [instrIsPure, Bool.and_eq_true, bne_iff_ne] at hpure
    refine step_subImm idx (Reg.fromSPBits rd) (Reg.fromSPBits rn) imm12 false
      ((GprBank.ofCpu cpu).get rn - imm12.zeroExtend 64) hrun hpc hfetch
      (by simp [readReg64_fromSPBits cpu hpure.2]) ?_
    exact hnext _ hrun rfl (ofCpu_writeReg64_setPC_sp cpu hpure.1 _ _) (MemFramePreserved.refl _) rfl
  | addRegLsl64 rd rn rm sh =>
    by_cases hsh : sh = 0#6
    · subst hsh
      refine step_addRegLsl idx (Reg.fromZRBits rd) (Reg.fromZRBits rn) (Reg.fromZRBits rm) 0
        ((GprBank.ofCpu cpu).get rn + (GprBank.ofCpu cpu).get rm)
        hrun hpc hfetch (by rw [readReg64_fromZRBits, readReg64_fromZRBits, Nat.zero_mod, BitVec.shiftLeft_zero]) ?_
      exact hnext _ hrun rfl (by simp only [evalPureInstr, beq_self_eq_true, ↓reduceIte]; exact ofCpu_writeReg64_setPC_zr cpu rd _ _) (MemFramePreserved.refl _) rfl
    · refine step_addRegLsl idx (Reg.fromZRBits rd) (Reg.fromZRBits rn) (Reg.fromZRBits rm) sh.toNat
        ((GprBank.ofCpu cpu).get rn + ((GprBank.ofCpu cpu).get rm <<< (sh.toNat % 64)))
        hrun hpc hfetch (by rw [readReg64_fromZRBits, readReg64_fromZRBits]) ?_
      exact hnext _ hrun rfl
        (by simp only [evalPureInstr, beq_false_of_ne hsh, Bool.false_eq_true, ↓reduceIte]; exact ofCpu_writeReg64_setPC_zr cpu rd _ _)
        (MemFramePreserved.refl _) rfl
  | subReg64 rd rn rm =>
    refine step_subReg idx (Reg.fromZRBits rd) (Reg.fromZRBits rn) (Reg.fromZRBits rm)
      ((GprBank.ofCpu cpu).get rn - (GprBank.ofCpu cpu).get rm)
      hrun hpc hfetch (by rw [readReg64_fromZRBits, readReg64_fromZRBits]) ?_
    exact hnext _ hrun rfl (ofCpu_writeReg64_setPC_zr cpu rd _ _) (MemFramePreserved.refl _) rfl
  | andReg64 rd rn rm =>
    refine step_andReg idx (Reg.fromZRBits rd) (Reg.fromZRBits rn) (Reg.fromZRBits rm)
      ((GprBank.ofCpu cpu).get rn &&& (GprBank.ofCpu cpu).get rm)
      hrun hpc hfetch (by rw [readReg64_fromZRBits, readReg64_fromZRBits]) ?_
    exact hnext _ hrun rfl (ofCpu_writeReg64_setPC_zr cpu rd _ _) (MemFramePreserved.refl _) rfl
  | eorReg64 rd rn rm =>
    refine step_eorReg idx (Reg.fromZRBits rd) (Reg.fromZRBits rn) (Reg.fromZRBits rm)
      ((GprBank.ofCpu cpu).get rn ^^^ (GprBank.ofCpu cpu).get rm)
      hrun hpc hfetch (by rw [readReg64_fromZRBits, readReg64_fromZRBits]) ?_
    exact hnext _ hrun rfl (ofCpu_writeReg64_setPC_zr cpu rd _ _) (MemFramePreserved.refl _) rfl
  | mvn64 rd rm =>
    refine step_mvn idx (Reg.fromZRBits rd) (Reg.fromZRBits rm)
      (~~~((GprBank.ofCpu cpu).get rm))
      hrun hpc hfetch (by rw [readReg64_fromZRBits]) ?_
    exact hnext _ hrun rfl (ofCpu_writeReg64_setPC_zr cpu rd _ _) (MemFramePreserved.refl _) rfl
  | mul64 rd rn rm =>
    refine step_mul idx (Reg.fromZRBits rd) (Reg.fromZRBits rn) (Reg.fromZRBits rm)
      ((GprBank.ofCpu cpu).get rn * (GprBank.ofCpu cpu).get rm)
      hrun hpc hfetch (by rw [readReg64_fromZRBits, readReg64_fromZRBits]) ?_
    exact hnext _ hrun rfl (ofCpu_writeReg64_setPC_zr cpu rd _ _) (MemFramePreserved.refl _) rfl
  | cmpImm64 rn imm12 =>
    simp only [instrIsPure, bne_iff_ne] at hpure
    refine step_cmpImm idx (Reg.fromSPBits rn) imm12 false hrun hpc hfetch ?_
    refine hnext _ hrun rfl ?_ (MemFramePreserved.refl _) rfl
    rw [ofCpu_setPState_setPC, readReg64_fromSPBits cpu hpure]; rfl
  | cmpReg64 rn rm =>
    refine step_cmpReg idx (Reg.fromZRBits rn) (Reg.fromZRBits rm) hrun hpc hfetch ?_
    refine hnext _ hrun rfl ?_ (MemFramePreserved.refl _) rfl
    rw [ofCpu_setPState_setPC, readReg64_fromZRBits, readReg64_fromZRBits]; rfl
  | ldr64Imm rt rn imm12 =>
    simp only [instrIsPure, bne_iff_ne] at hpure
    refine step_ldr64 idx (Reg.fromZRBits rt) (Reg.fromSPBits rn) (imm12.zeroExtend 64 <<< 3)
      ((GprBank.ofCpu cpu).get rn + (imm12.zeroExtend 64 <<< 3))
      (cpu.mem.read64 ((GprBank.ofCpu cpu).get rn + (imm12.zeroExtend 64 <<< 3)))
      hrun hpc hfetch (by rw [readReg64_fromSPBits cpu hpure]) hmpre rfl ?_ (checkRegSPAligned_fromSPBits cpu hpure)
    exact hnext _ hrun rfl (ofCpu_writeReg64_setPC_zr cpu rt _ _) (MemFramePreserved.refl _) rfl
  | str64Imm rt rn imm12 =>
    simp only [instrIsPure, bne_iff_ne] at hpure
    refine step_str64 idx (Reg.fromZRBits rt) (Reg.fromSPBits rn) (imm12.zeroExtend 64 <<< 3)
      ((GprBank.ofCpu cpu).get rn + (imm12.zeroExtend 64 <<< 3))
      ((GprBank.ofCpu cpu).get rt)
      hrun hpc hfetch (by rw [readReg64_fromSPBits cpu hpure]) (readReg64_fromZRBits cpu rt) hmpre ?_
      (checkRegSPAligned_fromSPBits cpu hpure)
    exact hnext _ hrun rfl (by unfold BlockState.ofCpu evalPureInstr; rfl) (memFramePreserved_write64 _ hmpre) rfl
  | ldr32Imm rt rn imm12 =>
    simp only [instrIsPure, bne_iff_ne] at hpure
    refine step_ldr32 idx (Reg.fromZRBits rt) (Reg.fromSPBits rn) (imm12.zeroExtend 64 <<< 2)
      ((GprBank.ofCpu cpu).get rn + (imm12.zeroExtend 64 <<< 2))
      (cpu.mem.read32 ((GprBank.ofCpu cpu).get rn + (imm12.zeroExtend 64 <<< 2)))
      hrun hpc hfetch (by rw [readReg64_fromSPBits cpu hpure]) hmpre rfl ?_ (checkRegSPAligned_fromSPBits cpu hpure)
    exact hnext _ hrun rfl (ofCpu_writeReg64_setPC_zr cpu rt _ _) (MemFramePreserved.refl _) rfl
  | str32Imm rt rn imm12 =>
    simp only [instrIsPure, bne_iff_ne] at hpure
    refine step_str32 idx (Reg.fromZRBits rt) (Reg.fromSPBits rn) (imm12.zeroExtend 64 <<< 2)
      ((GprBank.ofCpu cpu).get rn + (imm12.zeroExtend 64 <<< 2))
      (((GprBank.ofCpu cpu).get rt).truncate 32)
      hrun hpc hfetch (by rw [readReg64_fromSPBits cpu hpure]) (by rw [readReg64_fromZRBits cpu rt]) hmpre ?_
      (checkRegSPAligned_fromSPBits cpu hpure)
    exact hnext _ hrun rfl (by unfold BlockState.ofCpu evalPureInstr; rfl) (memFramePreserved_write32 _ hmpre) rfl
  | ldrhImm rt rn imm12 =>
    simp only [instrIsPure, bne_iff_ne] at hpure
    refine step_ldrh idx (Reg.fromZRBits rt) (Reg.fromSPBits rn) (imm12.zeroExtend 64 <<< 1)
      ((GprBank.ofCpu cpu).get rn + (imm12.zeroExtend 64 <<< 1))
      (cpu.mem.read16 ((GprBank.ofCpu cpu).get rn + (imm12.zeroExtend 64 <<< 1)))
      hrun hpc hfetch (by rw [readReg64_fromSPBits cpu hpure]) hmpre rfl ?_ (checkRegSPAligned_fromSPBits cpu hpure)
    exact hnext _ hrun rfl (ofCpu_writeReg64_setPC_zr cpu rt _ _) (MemFramePreserved.refl _) rfl
  | strhImm rt rn imm12 =>
    simp only [instrIsPure, bne_iff_ne] at hpure
    refine step_strh idx (Reg.fromZRBits rt) (Reg.fromSPBits rn) (imm12.zeroExtend 64 <<< 1)
      ((GprBank.ofCpu cpu).get rn + (imm12.zeroExtend 64 <<< 1))
      (((GprBank.ofCpu cpu).get rt).truncate 16)
      hrun hpc hfetch (by rw [readReg64_fromSPBits cpu hpure]) (by rw [readReg64_fromZRBits cpu rt]) hmpre ?_
      (checkRegSPAligned_fromSPBits cpu hpure)
    exact hnext _ hrun rfl (by unfold BlockState.ofCpu evalPureInstr; rfl) (memFramePreserved_write16 _ hmpre) rfl
  | ldrbImm rt rn imm12 =>
    simp only [instrIsPure, bne_iff_ne] at hpure
    refine step_ldrb idx (Reg.fromZRBits rt) (Reg.fromSPBits rn) (imm12.zeroExtend 64)
      ((GprBank.ofCpu cpu).get rn + imm12.zeroExtend 64)
      (cpu.mem.read8 ((GprBank.ofCpu cpu).get rn + imm12.zeroExtend 64))
      hrun hpc hfetch (by rw [readReg64_fromSPBits cpu hpure]) hmpre rfl ?_ (checkRegSPAligned_fromSPBits cpu hpure)
    exact hnext _ hrun rfl (ofCpu_writeReg64_setPC_zr cpu rt _ _) (MemFramePreserved.refl _) rfl
  | strbImm rt rn imm12 =>
    simp only [instrIsPure, bne_iff_ne] at hpure
    refine step_strb idx (Reg.fromZRBits rt) (Reg.fromSPBits rn) (imm12.zeroExtend 64)
      ((GprBank.ofCpu cpu).get rn + imm12.zeroExtend 64)
      (((GprBank.ofCpu cpu).get rt).truncate 8)
      hrun hpc hfetch (by rw [readReg64_fromSPBits cpu hpure]) (by rw [readReg64_fromZRBits cpu rt]) hmpre ?_
      (checkRegSPAligned_fromSPBits cpu hpure)
    exact hnext _ hrun rfl (by unfold BlockState.ofCpu evalPureInstr; rfl) (memFramePreserved_write8 _ hmpre) rfl
  | b _ | bl _ | ret | bCond _ _ | cbz64 _ _ | cbnz64 _ _ | svc0 =>
    simp [instrIsPure] at hpure

private theorem evalPureBlock_preserves_reg (insns : List AsmInstr) (st : BlockState) (r : BitVec 5)
    (hnw : blockDoesNotWrite r insns = true) :
    (evalPureBlock insns st).regs.get r = st.regs.get r := by
  induction insns generalizing st with
  | nil => rfl
  | cons ins rest ih =>
    simp only [blockDoesNotWrite, List.all_cons, Bool.and_eq_true] at hnw
    exact (ih (evalPureInstr st ins) hnw.2).trans (evalPureInstr_preserves_reg st ins r hnw.1)

/-- One-shot straight-line block stepping soundness (allowing stores with `KeepsFrozen` preservation). -/
theorem reaches_of_evalPureBlock {target : TaskStream.Target}
    {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect}
    {baseIdx : Nat} {insns : List AsmInstr}
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt baseIdx)
    (hslice : CodeSliceLoaded s.cpu.mem baseIdx insns)
    (hpure : blockIsPure insns = true)
    (hfrozen : ∀ k < insns.length, ∀ b < 4, s.cpu.mem.Frozen (pcAt (baseIdx + k) + BitVec.ofNat 64 b))
    (hpre : blockMemPre insns (BlockState.ofCpu s.cpu))
    (hnext : ∀ s' : VaneState,
      s'.cpu.status = .Running →
      s'.cpu.pc = pcAt (baseIdx + insns.length) →
      s'.cpu.mem = (evalPureBlock insns (BlockState.ofCpu s.cpu)).mem →
      s'.cpu.pstate = (evalPureBlock insns (BlockState.ofCpu s.cpu)).pstate →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      (∀ r : BitVec 5, s'.cpu.readReg64 (.gpr r) = (evalPureBlock insns (BlockState.ofCpu s.cpu)).regs.get r) →
      (∀ r : BitVec 5, blockDoesNotWrite r insns = true →
        s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hcore : ∀ (insns : List AsmInstr) (baseIdx : Nat) (s : VaneState),
      s.cpu.status = .Running →
      s.cpu.pc = pcAt baseIdx →
      CodeSliceLoaded s.cpu.mem baseIdx insns →
      blockIsPure insns = true →
      (∀ k < insns.length, ∀ b < 4, s.cpu.mem.Frozen (pcAt (baseIdx + k) + BitVec.ofNat 64 b)) →
      blockMemPre insns (BlockState.ofCpu s.cpu) →
      (∀ s' : VaneState,
        s'.cpu.status = .Running →
        s'.cpu.pc = pcAt (baseIdx + insns.length) →
        BlockState.ofCpu s'.cpu = evalPureBlock insns (BlockState.ofCpu s.cpu) →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
    intro insns
    induction insns with
    | nil =>
      intro baseIdx s hrun hpc _ _ _ _ hcont
      exact hcont s hrun (by simpa using hpc) rfl (MemFramePreserved.refl _) rfl rfl
    | cons ins rest ih =>
      intro baseIdx s hrun hpc hslice hpure hfr hpre hcont
      rcases s with ⟨cpu, dev⟩
      simp only [blockIsPure, List.all_cons, Bool.and_eq_true] at hpure
      rcases blockMemPre_cons_split ins rest (BlockState.ofCpu cpu) hpre with ⟨hmp1, hmpRest⟩
      refine evalPureInstr_sound hrun hpc hslice.head_fetch hpure.1 hmp1 ?_
      intro cpu1 hrun1 hpc1 hst1 hmf1 hos1
      have hslice1 : CodeSliceLoaded cpu1.mem (baseIdx + 1) rest :=
        hslice.tail.of_keepsFrozen hmf1.1 fun k hk b hb => by
          have heq : baseIdx + 1 + k = baseIdx + (k + 1) := by omega
          rw [heq]; exact hfr (k + 1) (Nat.succ_lt_succ hk) b hb
      have hfr1 : ∀ k < rest.length, ∀ b < 4, cpu1.mem.Frozen (pcAt (baseIdx + 1 + k) + BitVec.ofNat 64 b) :=
        fun k hk b hb => frozen_of_keepsFrozen hmf1.1 (by
          have heq : baseIdx + 1 + k = baseIdx + (k + 1) := by omega
          rw [heq]; exact hfr (k + 1) (Nat.succ_lt_succ hk) b hb)
      refine ih (baseIdx + 1) ⟨cpu1, dev⟩ hrun1 hpc1 hslice1 hpure.2 hfr1 (hst1.symm ▸ hmpRest) ?_
      intro s' hrun' hpc' hst' hmf' hos' hdev'
      have hlen : baseIdx + 1 + rest.length = baseIdx + (ins :: rest).length := by
        simp only [List.length_cons]; omega
      exact hcont s' hrun' (hlen ▸ hpc') (hst'.trans (congrArg (evalPureBlock rest) hst1))
        (hmf1.trans hmf') (hos'.trans hos1) hdev'
  refine hcore insns baseIdx s hrun hpc hslice hpure hfrozen hpre ?_
  intro s' hrun' hpc' hst' hmf' hos' hdev'
  have hreg : ∀ r : BitVec 5, s'.cpu.readReg64 (.gpr r) = (evalPureBlock insns (BlockState.ofCpu s.cpu)).regs.get r := fun r => by
    rw [← GprBank.get_ofCpu, show GprBank.ofCpu s'.cpu = (evalPureBlock insns (BlockState.ofCpu s.cpu)).regs from congrArg BlockState.regs hst']
  exact hnext s' hrun' hpc' (congrArg BlockState.mem hst') (congrArg BlockState.pstate hst')
    hmf' hos' hdev' hreg fun r hnw => by
      rw [hreg r, evalPureBlock_preserves_reg insns (BlockState.ofCpu s.cpu) r hnw, BlockState.ofCpu, GprBank.get_ofCpu]

/-- One-shot straight-line stepping soundness for read-only blocks (no stores, no `hfrozen` needed). -/
theorem reaches_of_evalPureBlock_ro {target : TaskStream.Target}
    {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect}
    {baseIdx : Nat} {insns : List AsmInstr}
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt baseIdx)
    (hslice : CodeSliceLoaded s.cpu.mem baseIdx insns)
    (hpure : blockIsPure insns = true)
    (hro : blockIsReadOnly insns = true)
    (hpre : blockMemPre insns (BlockState.ofCpu s.cpu))
    (hnext : ∀ s' : VaneState,
      s'.cpu.status = .Running →
      s'.cpu.pc = pcAt (baseIdx + insns.length) →
      s'.cpu.mem = s.cpu.mem →
      s'.cpu.pstate = (evalPureBlock insns (BlockState.ofCpu s.cpu)).pstate →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      (∀ r : BitVec 5, s'.cpu.readReg64 (.gpr r) = (evalPureBlock insns (BlockState.ofCpu s.cpu)).regs.get r) →
      (∀ r : BitVec 5, blockDoesNotWrite r insns = true →
        s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hcore : ∀ (insns : List AsmInstr) (baseIdx : Nat) (s : VaneState),
      s.cpu.status = .Running →
      s.cpu.pc = pcAt baseIdx →
      CodeSliceLoaded s.cpu.mem baseIdx insns →
      blockIsPure insns = true →
      blockIsReadOnly insns = true →
      blockMemPre insns (BlockState.ofCpu s.cpu) →
      (∀ s' : VaneState,
        s'.cpu.status = .Running →
        s'.cpu.pc = pcAt (baseIdx + insns.length) →
        BlockState.ofCpu s'.cpu = evalPureBlock insns (BlockState.ofCpu s.cpu) →
        s'.cpu.mem = s.cpu.mem →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
    intro insns
    induction insns with
    | nil =>
      intro baseIdx s hrun hpc _ _ _ _ hcont
      exact hcont s hrun (by simpa using hpc) rfl rfl rfl rfl
    | cons ins rest ih =>
      intro baseIdx s hrun hpc hslice hpure hro hpre hcont
      rcases s with ⟨cpu, dev⟩
      simp only [blockIsPure, List.all_cons, Bool.and_eq_true] at hpure
      simp only [blockIsReadOnly, List.all_cons, Bool.and_eq_true] at hro
      rcases blockMemPre_cons_split ins rest (BlockState.ofCpu cpu) hpre with ⟨hmp1, hmpRest⟩
      refine evalPureInstr_sound hrun hpc hslice.head_fetch hpure.1 hmp1 ?_
      intro cpu1 hrun1 hpc1 hst1 _ hos1
      have hcmem1 : cpu1.mem = cpu.mem :=
        (congrArg BlockState.mem hst1).trans (evalPureInstr_mem_ro (BlockState.ofCpu cpu) ins hro.1)
      refine ih (baseIdx + 1) ⟨cpu1, dev⟩ hrun1 hpc1 (hcmem1 ▸ hslice.tail) hpure.2 hro.2 (hst1.symm ▸ hmpRest) ?_
      intro s' hrun' hpc' hst' hmem' hos' hdev'
      have hlen : baseIdx + 1 + rest.length = baseIdx + (ins :: rest).length := by
        simp only [List.length_cons]; omega
      exact hcont s' hrun' (hlen ▸ hpc') (hst'.trans (congrArg (evalPureBlock rest) hst1))
        (hmem'.trans hcmem1) (hos'.trans hos1) hdev'
  refine hcore insns baseIdx s hrun hpc hslice hpure hro hpre ?_
  intro s' hrun' hpc' hst' hmem' hos' hdev'
  have hreg : ∀ r : BitVec 5, s'.cpu.readReg64 (.gpr r) = (evalPureBlock insns (BlockState.ofCpu s.cpu)).regs.get r := fun r => by
    rw [← GprBank.get_ofCpu, show GprBank.ofCpu s'.cpu = (evalPureBlock insns (BlockState.ofCpu s.cpu)).regs from congrArg BlockState.regs hst']
  exact hnext s' hrun' hpc' hmem' (congrArg BlockState.pstate hst') hos' hdev' hreg fun r hnw => by
    rw [hreg r, evalPureBlock_preserves_reg insns (BlockState.ofCpu s.cpu) r hnw, BlockState.ofCpu, GprBank.get_ofCpu]

end Vane.Proofs.Elf.Core.BlockStepper
