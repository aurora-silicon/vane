module

public import Vane.Proofs.Elf.Spatial.Inv
public import Vane.Proofs.Elf.Core.GuardBridge
import all Vane.Proofs.Elf.Spatial.Decode
import all Vane.Proofs.Elf.Core.GuardBridge
import Vane.Proofs.Elf.Core.VaneSep.Hoare
import Vane.Proofs.Elf.Core.LeafMem
import Vane.Proofs.Elf.ServerStepComb
import Vane.Proofs.Elf.Server.Inv

public section

/-!
# Spatial-Tile `VaneServer` FP16 Guards & SHM Copies (`Vane.Proofs.Elf.SpatialServerGuard`)

Proves:
1. Two-pass FP16 input-domain guard (`sp_check_nan_loop_run` at `110`, `sp_check_nenorm_loop_run`
   at `125`, and `sp_fp16_guard_run` at `104`).
2. `sp_shm_in_copy_run` (`135 → 139`, via `bl fn_memcpy8` + `Core.VaneSep.vaneSep_copy8_twoBuf_slice`)
   and `sp_shm_out_copy_run` (`187 → 198`, via `bl fn_memcpy8` + `Core.VaneSep.vaneSep_copy8_pingpong_out`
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
open Vane.Proofs.Elf.Core.VaneSep
open Vane.Proofs.Elf.Core.LeafMem
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.SpatialServerDecode
open Vane.Proofs.Elf.SpatialServerLayout
open Vane.Proofs.Elf.SpatialServerLoader
open Vane.Proofs.Elf.SpatialServerInv

-- ============================================================================
-- 1. Two-Pass FP16 Input-Domain Guard (`pcAt 104 .. 135`)
-- ============================================================================

private theorem condHolds_hi_cmp (a b : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 a (~~~b) true).2 = decide (a.toNat > b.toNat) :=
  (condHolds_after_cmp64 a b).2.2.2.2.1

private theorem condHolds_eq_cmp (a b : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 a (~~~b) true).2 = (a == b) :=
  (condHolds_after_cmp64 a b).1

private theorem canRead_halfword_at {m : Arm64.Memory} {inPtr : BitVec 64} {tot i k' : Nat}
    (hsum : 2 * i + 2 * (k' + 1) = tot) (hread : m.canRead inPtr tot = true) :
    m.canRead (inPtr + BitVec.ofNat 64 (2 * i)) 2 = true :=
  (vaneSep_canRead_split_add (vaneSep_canRead_split_add ((show tot = 2 * i + (2 + 2 * k') by omega) ▸ hread)).2).1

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
  have hLen : frameBytes.length = P.L.totalInputBytes := by rw [← hfb, readBytes_len]
  have hB := spBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  induction k generalizing s i with
  | zero =>
    refine sp_cbz_true 110 118 .x10 0x20#64 hinv.running hpc hinv.memOk.codeLoaded (by simpa using hx10) ?_
    exact hcont _ (spatialExecInv_of_unchanged hinv hinv.running rfl rfl rfl fun _ _ => rfl)
      rfl rfl rfl hx15 (Or.inl ⟨rfl, fun j hj1 hj2 => by omega⟩)
  | succ k' ih =>
    have hnz : s.cpu.readReg64 .x10 ≠ 0#64 := by
      rw [hx10]; exact bss_addr_ne_of_disjoint (a := 2 * (k' + 1)) (b := 0) (by omega) (by omega) (by decide)
    let u : BitVec 16 := s.cpu.mem.read16 (inPtr + BitVec.ofNat 64 (2 * i))
    have hHiIff : (u.zeroExtend 64 &&& 0x7fff#64).toNat > 0x7c00 ↔ isF16NaN (readHalfwordLE frameBytes i) = true := by
      rw [← read16_of_readBytes_bv hfb (i := i) (by omega)]; exact bv64_nan_check_iff u
    refine sp_cbz_false 110 .x10 0x20#64 hinv.running hpc hinv.memOk.codeLoaded hnz ?_
    refine sp_ldrh 111 .x0 .x9 0#64 (inPtr + BitVec.ofNat 64 (2 * i)) u hinv.running rfl hinv.memOk.codeLoaded
      (by simp [hx9]) (canRead_halfword_at hsum hread) rfl ?_
    refine sp_andReg 112 .x0 .x0 .x12 (u.zeroExtend 64 &&& 0x7fff#64) hinv.running rfl hinv.memOk.codeLoaded
      (by simp [readReg64_writeReg64_gpr, hx12]) ?_
    refine sp_cmpReg 113 .x0 .x13 hinv.running rfl hinv.memOk.codeLoaded ?_
    by_cases hBad : (u.zeroExtend 64 &&& 0x7fff#64).toNat > 0x7c00
    · refine sp_bCond_true 114 205 .HI 0x16c#64 hinv.running rfl hinv.memOk.codeLoaded
        (by simpa [readReg64_writeReg64_gpr, hx13] using (by rw [condHolds_hi_cmp, decide_eq_true_iff]; exact hBad : ConditionHolds .HI (AddWithCarry64 (u.zeroExtend 64 &&& 0x7fff#64) (~~~0x7c00#64) true).2 = true)) ?_
      apply srv_with_state; intro sE hsE
      exact hcont sE
        (spatialExecInv_of_unchanged hinv (by rw [hsE]; exact hinv.running) (by rw [hsE]; rfl) (by rw [hsE]; rfl)
          (by rw [hsE]) fun r hr => by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hsE, readReg64_writeReg64_gpr])
        (by rw [hsE]; rfl) (by rw [hsE]; rfl) (by rw [hsE]) (by rw [hsE]; simp [readReg64_writeReg64_gpr, hx15])
        (Or.inr ⟨by rw [hsE]; rfl, fun hall => by have h1 := hall i (Nat.le_refl _) (by omega); rw [hHiIff.mp hBad] at h1; cases h1⟩)
    · have hOkI : isF16NaN (readHalfwordLE frameBytes i) = false := by
        cases hc : isF16NaN (readHalfwordLE frameBytes i) with | false => rfl | true => exact absurd (hHiIff.mpr hc) hBad
      refine sp_bCond_false 114 .HI 0x16c#64 hinv.running rfl hinv.memOk.codeLoaded
        (by simpa [readReg64_writeReg64_gpr, hx13] using (by rw [condHolds_hi_cmp, decide_eq_false_iff_not]; exact hBad : ConditionHolds .HI (AddWithCarry64 (u.zeroExtend 64 &&& 0x7fff#64) (~~~0x7c00#64) true).2 = false)) ?_
      refine sp_addImm 115 .x9 .x9 2#12 false (inPtr + BitVec.ofNat 64 (2 * (i + 1))) hinv.running rfl hinv.memOk.codeLoaded
        (by simp [readReg64_writeReg64_gpr, hx9]; change inPtr + BitVec.ofNat 64 (2 * i) + BitVec.ofNat 64 2 = _; rw [bv64_add_add_ofNat, show 2 * i + 2 = 2 * (i + 1) by omega]) ?_
      refine sp_subImm 116 .x10 .x10 2#12 false (BitVec.ofNat 64 (2 * k')) hinv.running rfl hinv.memOk.codeLoaded
        (by simp [readReg64_writeReg64_gpr, hx10]; change BitVec.ofNat 64 (2 * (k' + 1)) - BitVec.ofNat 64 2 = _; rw [bv64_sub_ofNat (by omega) (by omega), show 2 * (k' + 1) - 2 = 2 * k' by omega]) ?_
      refine sp_b 117 110 0xffffffffffffffe4#64 hinv.running rfl hinv.memOk.codeLoaded ?_
      apply srv_with_state; intro s1 hs1
      refine ih (s := s1) (i := i + 1) (by omega)
        (spatialExecInv_of_unchanged hinv (by rw [hs1]; exact hinv.running) (by rw [hs1]; rfl) (by rw [hs1]; rfl)
          (by rw [hs1]) fun r hr => by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hs1, readReg64_writeReg64_gpr])
        (by rw [hs1]; rfl) (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx15])
        (by rw [hs1]; simp [readReg64_writeReg64_gpr]) (by rw [hs1]; simp [readReg64_writeReg64_gpr])
        (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx12]) (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx13])
        (by rw [hs1]; exact hread) (by rw [hs1]; exact hfb) fun s' hinv' hmem' hos' hdev' hx15' hres' => ?_
      rcases hres' with ⟨hpc', hall'⟩ | ⟨hpc', hnot'⟩
      · exact hcont s' hinv' (hmem'.trans (by rw [hs1]; rfl)) (hos'.trans (by rw [hs1]; rfl)) (hdev'.trans (by rw [hs1])) hx15'
          (Or.inl ⟨hpc', fun j hj1 hj2 => if hjeq : j = i then hjeq ▸ hOkI else hall' j (by omega) hj2⟩)
      · exact hcont s' hinv' (hmem'.trans (by rw [hs1]; rfl)) (hos'.trans (by rw [hs1]; rfl)) (hdev'.trans (by rw [hs1])) hx15'
          (Or.inr ⟨hpc', fun hall => hnot' fun j hj1 hj2 => hall j (by omega) hj2⟩)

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
  have hLen : frameBytes.length = P.L.totalInputBytes := by rw [← hfb, readBytes_len]
  have hB := spBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  induction k generalizing s i with
  | zero =>
    refine sp_cbz_true 125 135 .x10 0x28#64 hinv.running hpc hinv.memOk.codeLoaded (by simpa using hx10) ?_
    exact hcont _ (spatialExecInv_of_unchanged hinv hinv.running rfl rfl rfl fun _ _ => rfl)
      rfl rfl rfl hx15 (Or.inl ⟨rfl, fun j hj1 hj2 => by omega⟩)
  | succ k' ih =>
    have hnz : s.cpu.readReg64 .x10 ≠ 0#64 := by
      rw [hx10]; exact bss_addr_ne_of_disjoint (a := 2 * (k' + 1)) (b := 0) (by omega) (by omega) (by decide)
    let u : BitVec 16 := s.cpu.mem.read16 (inPtr + BitVec.ofNat 64 (2 * i))
    have hBadIff : (u.zeroExtend 64 = 0x8000#64 ∨ (u.zeroExtend 64 &&& 0x7fff#64).toNat > 0x7c00) ↔
        neNorm (readHalfwordLE frameBytes i) ≠ readHalfwordLE frameBytes i := by
      rw [← read16_of_readBytes_bv hfb (i := i) (by omega)]; exact bv64_nenorm_check_iff u
    refine sp_cbz_false 125 .x10 0x28#64 hinv.running hpc hinv.memOk.codeLoaded hnz ?_
    refine sp_ldrh 126 .x0 .x9 0#64 (inPtr + BitVec.ofNat 64 (2 * i)) u hinv.running rfl hinv.memOk.codeLoaded
      (by simp [hx9]) (canRead_halfword_at hsum hread) rfl ?_
    refine sp_cmpReg 127 .x0 .x14 hinv.running rfl hinv.memOk.codeLoaded ?_
    by_cases hNeg0 : u.zeroExtend 64 = 0x8000#64
    · refine sp_bCond_true 128 207 .EQ 0x13c#64 hinv.running rfl hinv.memOk.codeLoaded
        (by simpa [readReg64_writeReg64_gpr, hx14] using (by rw [condHolds_eq_cmp]; simp [hNeg0] : ConditionHolds .EQ (AddWithCarry64 (u.zeroExtend 64) (~~~0x8000#64) true).2 = true)) ?_
      apply srv_with_state; intro sE hsE
      exact hcont sE
        (spatialExecInv_of_unchanged hinv (by rw [hsE]; exact hinv.running) (by rw [hsE]; rfl) (by rw [hsE]; rfl)
          (by rw [hsE]) fun r hr => by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hsE, readReg64_writeReg64_gpr])
        (by rw [hsE]; rfl) (by rw [hsE]; rfl) (by rw [hsE]) (by rw [hsE]; simp [readReg64_writeReg64_gpr, hx15])
        (Or.inr ⟨by rw [hsE]; rfl, fun hall => hBadIff.mp (Or.inl hNeg0) (hall i (Nat.le_refl _) (by omega))⟩)
    · refine sp_bCond_false 128 .EQ 0x13c#64 hinv.running rfl hinv.memOk.codeLoaded
        (by simpa [readReg64_writeReg64_gpr, hx14] using (by rw [condHolds_eq_cmp]; exact beq_false_of_ne hNeg0 : ConditionHolds .EQ (AddWithCarry64 (u.zeroExtend 64) (~~~0x8000#64) true).2 = false)) ?_
      refine sp_andReg 129 .x0 .x0 .x12 (u.zeroExtend 64 &&& 0x7fff#64) hinv.running rfl hinv.memOk.codeLoaded
        (by simp [readReg64_writeReg64_gpr, hx12]) ?_
      refine sp_cmpReg 130 .x0 .x13 hinv.running rfl hinv.memOk.codeLoaded ?_
      by_cases hBad : (u.zeroExtend 64 &&& 0x7fff#64).toNat > 0x7c00
      · refine sp_bCond_true 131 207 .HI 0x130#64 hinv.running rfl hinv.memOk.codeLoaded
          (by simpa [readReg64_writeReg64_gpr, hx13] using (by rw [condHolds_hi_cmp, decide_eq_true_iff]; exact hBad : ConditionHolds .HI (AddWithCarry64 (u.zeroExtend 64 &&& 0x7fff#64) (~~~0x7c00#64) true).2 = true)) ?_
        apply srv_with_state; intro sE hsE
        exact hcont sE
          (spatialExecInv_of_unchanged hinv (by rw [hsE]; exact hinv.running) (by rw [hsE]; rfl) (by rw [hsE]; rfl)
            (by rw [hsE]) fun r hr => by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hsE, readReg64_writeReg64_gpr])
          (by rw [hsE]; rfl) (by rw [hsE]; rfl) (by rw [hsE]) (by rw [hsE]; simp [readReg64_writeReg64_gpr, hx15])
          (Or.inr ⟨by rw [hsE]; rfl, fun hall => hBadIff.mp (Or.inr hBad) (hall i (Nat.le_refl _) (by omega))⟩)
      · have hOkI : neNorm (readHalfwordLE frameBytes i) = readHalfwordLE frameBytes i :=
          Decidable.byContradiction fun hne => (hBadIff.mpr hne).elim hNeg0 hBad
        refine sp_bCond_false 131 .HI 0x130#64 hinv.running rfl hinv.memOk.codeLoaded
          (by simpa [readReg64_writeReg64_gpr, hx13] using (by rw [condHolds_hi_cmp, decide_eq_false_iff_not]; exact hBad : ConditionHolds .HI (AddWithCarry64 (u.zeroExtend 64 &&& 0x7fff#64) (~~~0x7c00#64) true).2 = false)) ?_
        refine sp_addImm 132 .x9 .x9 2#12 false (inPtr + BitVec.ofNat 64 (2 * (i + 1))) hinv.running rfl hinv.memOk.codeLoaded
          (by simp [readReg64_writeReg64_gpr, hx9]; change inPtr + BitVec.ofNat 64 (2 * i) + BitVec.ofNat 64 2 = _; rw [bv64_add_add_ofNat, show 2 * i + 2 = 2 * (i + 1) by omega]) ?_
        refine sp_subImm 133 .x10 .x10 2#12 false (BitVec.ofNat 64 (2 * k')) hinv.running rfl hinv.memOk.codeLoaded
          (by simp [readReg64_writeReg64_gpr, hx10]; change BitVec.ofNat 64 (2 * (k' + 1)) - BitVec.ofNat 64 2 = _; rw [bv64_sub_ofNat (by omega) (by omega), show 2 * (k' + 1) - 2 = 2 * k' by omega]) ?_
        refine sp_b 134 125 0xffffffffffffffdc#64 hinv.running rfl hinv.memOk.codeLoaded ?_
        apply srv_with_state; intro s1 hs1
        refine ih (s := s1) (i := i + 1) (by omega)
          (spatialExecInv_of_unchanged hinv (by rw [hs1]; exact hinv.running) (by rw [hs1]; rfl) (by rw [hs1]; rfl)
            (by rw [hs1]) fun r hr => by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hs1, readReg64_writeReg64_gpr])
          (by rw [hs1]; rfl) (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx15])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr]) (by rw [hs1]; simp [readReg64_writeReg64_gpr])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx12]) (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx13])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx14])
          (by rw [hs1]; exact hread) (by rw [hs1]; exact hfb) fun s' hinv' hmem' hos' hdev' hx15' hres' => ?_
        rcases hres' with ⟨hpc', hall'⟩ | ⟨hpc', hnot'⟩
        · exact hcont s' hinv' (hmem'.trans (by rw [hs1]; rfl)) (hos'.trans (by rw [hs1]; rfl)) (hdev'.trans (by rw [hs1])) hx15'
            (Or.inl ⟨hpc', fun j hj1 hj2 => if hjeq : j = i then hjeq ▸ hOkI else hall' j (by omega) hj2⟩)
        · exact hcont s' hinv' (hmem'.trans (by rw [hs1]; rfl)) (hos'.trans (by rw [hs1]; rfl)) (hdev'.trans (by rw [hs1])) hx15'
            (Or.inr ⟨hpc', fun hall => hnot' fun j hj1 hj2 => hall j (by omega) hj2⟩)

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
  have hMod64 := P.L.totalInputBytes_mod64
  have hcfg6 := spCfg_read64_at hinv.memOk 6 P.L.totalInputBytes
  have hcfg11 := spCfg_read64_at hinv.memOk 11 (if P.L.reqNonNaN then 1 else 0)
  have hcfg14 := spCfg_read64_at hinv.memOk 14 (if P.L.reqNeNorm then 1 else 0)
  have hPass2 : ∀ s118 : VaneState,
      SpatialExecInv P ctx s118 loaded shmBase →
      s118.cpu.pc = pcAt 118 → s118.cpu.mem = s.cpu.mem → s118.cpu.os = s.cpu.os → s118.dev = s.dev →
      s118.cpu.readReg64 Reg.x15 = inPtr → (P.L.reqNonNaN = false ∨ InputsNonNaN frame) →
      VaneServerStepReachesTrace target done s118 tr := by
    intro s118 hinv118 hpc118 hmem118 hos118 hdev118 hx15_118 hNanOk
    refine sp_ldr64 118 .x11 .x19 0x70#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 14))
      (BitVec.ofNat 64 (if P.L.reqNeNorm then 1 else 0)) hinv118.running hpc118 hinv118.memOk.codeLoaded
      (by rw [hinv118.x19_eq]; unfold CFG_VADDR; decide) (by rw [hmem118]; exact hcfg14.2) (by rw [hmem118]; exact hcfg14.1) ?_
    cases hNe : P.L.reqNeNorm with
    | false =>
      refine sp_cbz_true 119 135 .x11 0x40#64 hinv118.running rfl hinv118.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr]) ?_
      apply srv_with_state; intro s' hs'
      exact hcont s'
        (spatialExecInv_of_unchanged hinv118 (by rw [hs']; exact hinv118.running) (by rw [hs']; rfl) (by rw [hs']; rfl)
          (by rw [hs']) fun r hr => by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hs', readReg64_writeReg64_gpr])
        (by rw [hs']; exact hmem118) (by rw [hs']; exact hos118) (by rw [hs']; exact hdev118)
        (by rw [hs']; simp [readReg64_writeReg64_gpr, hx15_118])
        (Or.inr (Or.inr ⟨by rw [hs']; rfl,
          ⟨fun h => hNanOk.elim (fun hf => by rw [hf] at h; cases h) id, fun h => by rw [hNe] at h; cases h⟩⟩))
    | true =>
      refine sp_cbz_false 119 .x11 0x40#64 hinv118.running rfl hinv118.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr]) ?_
      refine sp_movReg 120 .x9 .x15 inPtr hinv118.running rfl hinv118.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hx15_118]) ?_
      refine sp_ldr64 121 .x10 .x19 0x30#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 6)) (BitVec.ofNat 64 P.L.totalInputBytes)
        hinv118.running rfl hinv118.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hinv118.x19_eq]; unfold CFG_VADDR; decide)
        (by simpa [hmem118] using hcfg6.2) (by simpa [hmem118] using hcfg6.1) ?_
      refine sp_movz 122 .x12 0x7fff#16 0 0x7fff#64 hinv118.running rfl hinv118.memOk.codeLoaded ?_
      refine sp_movz 123 .x13 0x7c00#16 0 0x7c00#64 hinv118.running rfl hinv118.memOk.codeLoaded ?_
      refine sp_movz 124 .x14 0x8000#16 0 0x8000#64 hinv118.running rfl hinv118.memOk.codeLoaded ?_
      apply srv_with_state; intro sL hsL
      refine sp_check_nenorm_loop_run (inPtr := inPtr) (frameBytes := surfacesToBytes frame)
        (P.L.totalInputBytes / 2) (i := 0) (by omega)
        (spatialExecInv_of_unchanged hinv118 (by rw [hsL]; exact hinv118.running) (by rw [hsL]; rfl) (by rw [hsL]; rfl)
          (by rw [hsL]) fun r hr => by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hsL, readReg64_writeReg64_gpr])
        (by rw [hsL]; rfl) (by rw [hsL]; simp [readReg64_writeReg64_gpr, hx15_118])
        (by rw [hsL]; simp [readReg64_writeReg64_gpr])
        (by rw [hsL, show 2 * (P.L.totalInputBytes / 2) = P.L.totalInputBytes by omega]; simp [readReg64_writeReg64_gpr])
        (by rw [hsL]; simp [readReg64_writeReg64_gpr]) (by rw [hsL]; simp [readReg64_writeReg64_gpr])
        (by rw [hsL]; simp [readReg64_writeReg64_gpr]) (by simpa [hsL, hmem118] using hread) (by simpa [hsL, hmem118] using hfb) ?_
      intro s' hinv' hmem' hos' hdev' hx15' hres'
      have hNeIff := bytesPassCheckMode_two_iff_inputsNeNorm frame
      unfold bytesPassCheckMode at hNeIff; simp only [show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceIte] at hNeIff
      rcases hres' with ⟨hpc', hall⟩ | ⟨hpc', hnot⟩
      · exact hcont s' hinv' (hmem'.trans (by rw [hsL]; exact hmem118)) (hos'.trans (by rw [hsL]; exact hos118))
          (hdev'.trans (by rw [hsL]; exact hdev118)) hx15'
          (Or.inr (Or.inr ⟨hpc', ⟨fun h => hNanOk.elim (fun hf => by rw [hf] at h; cases h) id, fun _ => hNeIff.mp fun j hj => hall j (Nat.zero_le _) hj⟩⟩))
      · exact hcont s' hinv' (hmem'.trans (by rw [hsL]; exact hmem118)) (hos'.trans (by rw [hsL]; exact hos118))
          (hdev'.trans (by rw [hsL]; exact hdev118)) hx15'
          (Or.inr (Or.inl ⟨hpc', hNanOk, hNe, fun h => hnot fun j _ hj => hNeIff.mpr h j hj⟩))
  refine sp_ldr64 104 .x11 .x19 0x58#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 11))
    (BitVec.ofNat 64 (if P.L.reqNonNaN then 1 else 0)) hinv.running hpc hinv.memOk.codeLoaded
    (by rw [hinv.x19_eq]; unfold CFG_VADDR; decide) hcfg11.2 hcfg11.1 ?_
  cases hNan : P.L.reqNonNaN with
  | false =>
    refine sp_cbz_true 105 118 .x11 0x34#64 hinv.running rfl hinv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr]) ?_
    apply srv_with_state; intro s118 hs118
    exact hPass2 s118
      (spatialExecInv_of_unchanged hinv (by rw [hs118]; exact hinv.running) (by rw [hs118]; rfl) (by rw [hs118]; rfl)
        (by rw [hs118]) fun r hr => by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hs118, readReg64_writeReg64_gpr])
      (by rw [hs118]; rfl) (by rw [hs118]; rfl) (by rw [hs118]; rfl) (by rw [hs118])
      (by rw [hs118]; simp [readReg64_writeReg64_gpr, hx15]) (Or.inl hNan)
  | true =>
    refine sp_cbz_false 105 .x11 0x34#64 hinv.running rfl hinv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr]) ?_
    refine sp_movReg 106 .x9 .x15 inPtr hinv.running rfl hinv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hx15]) ?_
    refine sp_ldr64 107 .x10 .x19 0x30#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 6)) (BitVec.ofNat 64 P.L.totalInputBytes)
      hinv.running rfl hinv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hinv.x19_eq]; unfold CFG_VADDR; decide)
      hcfg6.2 hcfg6.1 ?_
    refine sp_movz 108 .x12 0x7fff#16 0 0x7fff#64 hinv.running rfl hinv.memOk.codeLoaded ?_
    refine sp_movz 109 .x13 0x7c00#16 0 0x7c00#64 hinv.running rfl hinv.memOk.codeLoaded ?_
    apply srv_with_state; intro sL hsL
    refine sp_check_nan_loop_run (inPtr := inPtr) (frameBytes := surfacesToBytes frame)
      (P.L.totalInputBytes / 2) (i := 0) (by omega)
      (spatialExecInv_of_unchanged hinv (by rw [hsL]; exact hinv.running) (by rw [hsL]; rfl) (by rw [hsL]; rfl)
        (by rw [hsL]) fun r hr => by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hsL, readReg64_writeReg64_gpr])
      (by rw [hsL]; rfl) (by rw [hsL]; simp [readReg64_writeReg64_gpr, hx15])
      (by rw [hsL]; simp [readReg64_writeReg64_gpr])
      (by rw [hsL, show 2 * (P.L.totalInputBytes / 2) = P.L.totalInputBytes by omega]; simp [readReg64_writeReg64_gpr])
      (by rw [hsL]; simp [readReg64_writeReg64_gpr]) (by rw [hsL]; simp [readReg64_writeReg64_gpr])
      (by simpa [hsL] using hread) (by simpa [hsL] using hfb) ?_
    intro s' hinv' hmem' hos' hdev' hx15' hres'
    have hNanIff := bytesPassCheckMode_one_iff_inputsNonNaN frame
    unfold bytesPassCheckMode at hNanIff; simp only [show ¬(1 = 0) by decide, ↓reduceIte] at hNanIff
    rcases hres' with ⟨hpc', hall⟩ | ⟨hpc', hnot⟩
    · exact hPass2 s' hinv' hpc' (hmem'.trans (by rw [hsL]; rfl)) (hos'.trans (by rw [hsL]; rfl))
        (hdev'.trans (by rw [hsL])) hx15' (Or.inr (hNanIff.mp fun j hj => hall j (Nat.zero_le _) hj))
    · exact hcont s' hinv' (hmem'.trans (by rw [hsL]; rfl)) (hos'.trans (by rw [hsL]; rfl))
        (hdev'.trans (by rw [hsL])) hx15' (Or.inl ⟨hpc', hNan, fun h => hnot fun j _ hj => hNanIff.mpr h j hj⟩)

-- ============================================================================
-- 2. SHM↔BSS Bulk Copies via `bl fn_memcpy8` & `Core.VaneSep` (`135 → 139`, `187 → 198`)
-- ============================================================================

private abbrev SpCopy8Pre (retPc : BitVec 64) (k : Nat) (dst src : BitVec 64) (s : VaneState) : Prop :=
  s.cpu.status = .Running ∧ s.cpu.pc = pcAt 263 ∧ SpCodeLoaded s.cpu.mem ∧
  s.cpu.readReg64 .x0 = dst ∧ s.cpu.readReg64 .x1 = src ∧
  s.cpu.readReg64 .x2 = BitVec.ofNat 64 (8 * k) ∧ s.cpu.readReg64 (.gpr 30#5) = retPc

private abbrev SpCopy8Post (retPc : BitVec 64) (s0 s1 : VaneState) : Prop :=
  s1.cpu.status = .Running ∧ s1.cpu.pc = retPc ∧ MemFramePreserved s0.cpu.mem s1.cpu.mem ∧
  s1.cpu.os = s0.cpu.os ∧
  (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 →
    s1.cpu.readReg64 (.gpr r) = s0.cpu.readReg64 (.gpr r))

private abbrev SpCopy8StepPost (retPc : BitVec 64) (k : Nat) (dst src : BitVec 64) (s0 s1 : VaneState) : Prop :=
  SpCopy8Pre retPc k (dst + 8#64) (src + 8#64) s1 ∧ MemFramePreserved s0.cpu.mem s1.cpu.mem ∧
  s1.cpu.os = s0.cpu.os ∧
  (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 →
    s1.cpu.readReg64 (.gpr r) = s0.cpu.readReg64 (.gpr r))

private theorem sp_copy8_base {target : TaskStream.Target} (retPc : BitVec 64)
    (done : VaneState → List VaneEffect → Prop) (s : VaneState) (tr : List VaneEffect) (dst src : BitVec 64)
    (hpre : SpCopy8Pre retPc 0 dst src s)
    (hnext : ∀ s', SpCopy8Post retPc s s' → s'.cpu.mem = s.cpu.mem → s'.dev = s.dev →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  rcases hpre with ⟨hr, hp, hc, _, _, h2, h30⟩
  refine sp_cbz_true 263 270 .x2 0x1c#64 hr hp hc (by simpa using h2) ?_
  refine sp_ret 270 retPc (by simp [hr]) rfl hc (by simp [h30]) ?_
  exact hnext _ ⟨by simp [hr], rfl, MemFramePreserved.refl _, rfl, fun _ _ _ _ _ => rfl⟩ rfl rfl

private theorem sp_copy8_iter {target : TaskStream.Target} (retPc : BitVec 64)
    (done : VaneState → List VaneEffect → Prop) (s : VaneState) (tr : List VaneEffect)
    (k : Nat) (dst src : BitVec 64) (hkLt : 8 * (k + 1) < 2 ^ 64)
    (hpre : SpCopy8Pre retPc (k + 1) dst src s)
    (hcr8 : s.cpu.mem.canRead src 8 = true) (hcw8 : s.cpu.mem.canWrite dst 8 = true)
    (hnext : ∀ s1, SpCopy8StepPost retPc k dst src s s1 →
      s1.cpu.mem = s.cpu.mem.write64 dst (s.cpu.mem.read64 src) → s1.dev = s.dev →
      VaneServerStepReachesTrace target done s1 tr) :
    VaneServerStepReachesTrace target done s tr := by
  rcases hpre with ⟨hr, hp, hc, h0, h1, h2, h30⟩
  have hnz : s.cpu.readReg64 .x2 ≠ 0#64 := by
    rw [h2]; intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt] at this; omega
  refine sp_cbz_false 263 .x2 0x1c#64 hr hp hc hnz ?_
  refine sp_ldr64 264 .x3 .x1 0#64 src (s.cpu.mem.read64 src) (by simp [hr]) rfl hc (by simp [h1]) hcr8 rfl ?_
  refine sp_str64 265 .x3 .x0 0#64 dst (s.cpu.mem.read64 src) (by simp [hr]) rfl hc
    (by simp [readReg64_writeReg64_gpr, h0]) (by simp [readReg64_writeReg64_gpr]) hcw8 ?_
  have hf1 := memFramePreserved_write64 (m := s.cpu.mem) (addr := dst) (s.cpu.mem.read64 src) hcw8
  have hc1 := hc.of_keepsFrozen hf1.1
  refine sp_addImm 266 .x0 .x0 8#12 false (dst + 8#64) (by simp [hr]) rfl hc1 (by simp [readReg64_writeReg64_gpr, h0]) ?_
  refine sp_addImm 267 .x1 .x1 8#12 false (src + 8#64) (by simp [hr]) rfl hc1 (by simp [readReg64_writeReg64_gpr, h1]) ?_
  refine sp_subImm 268 .x2 .x2 8#12 false (BitVec.ofNat 64 (8 * k)) (by simp [hr]) rfl hc1
    (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
          show (2#5 == 31#5) = false by decide, show (2#5 == 1#5) = false by decide,
          show (2#5 == 0#5) = false by decide, show (2#5 == 3#5) = false by decide,
          Bool.false_eq_true, ↓reduceIte, setMem_readReg64, h2, show BitVec.zeroExtend 64 8#12 = BitVec.ofNat 64 8 from rfl]
        rw [bv64_sub_ofNat (by omega) hkLt]; congr 1) ?_
  refine sp_b 269 263 0xffffffffffffffe8#64 (by simp [hr]) rfl hc1 ?_
  apply srv_with_state; intro s1 hs1
  refine hnext s1 ⟨⟨by rw [hs1]; simp [hr], by rw [hs1]; rfl, by rw [hs1]; exact hc1,
    by rw [hs1]; simp [readReg64_writeReg64_gpr], by rw [hs1]; simp [readReg64_writeReg64_gpr],
    by rw [hs1]; simp [readReg64_writeReg64_gpr], by rw [hs1]; simp [readReg64_writeReg64_gpr, h30]⟩,
    by rw [hs1]; exact hf1, by rw [hs1]; rfl, fun r hr0 hr1 hr2 hr3 => by
      rw [hs1]; by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne hr0,
          beq_false_of_ne hr1, beq_false_of_ne hr2, beq_false_of_ne hr3]⟩
    (by rw [hs1]; rfl) (by rw [hs1])

private theorem sp_copy8_post_trans {retPc : BitVec 64} {k : Nat} {dst src : BitVec 64} {s s1 s2 : VaneState}
    (hsp : SpCopy8StepPost retPc k dst src s s1) (hp : SpCopy8Post retPc s1 s2) :
    SpCopy8Post retPc s s2 :=
  ⟨hp.1, hp.2.1, hsp.2.1.trans hp.2.2.1, hp.2.2.2.1.trans hsp.2.2.1,
   fun r h0 h1 h2 h3 => (hp.2.2.2.2 r h0 h1 h2 h3).trans (hsp.2.2.2 r h0 h1 h2 h3)⟩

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
  refine vaneSep_copy8_twoBuf_slice (SpCopy8Pre (pcAt 139)) (SpCopy8Post (pcAt 139)) (SpCopy8StepPost (pcAt 139))
    (sp_copy8_base (pcAt 139)) (sp_copy8_iter (pcAt 139))
    (fun _ _ _ _ _ _ hsp => hsp.1) (fun _ _ _ _ _ _ _ hsp hp => sp_copy8_post_trans hsp hp)
    (base1 := spBssAddr P.L 0) (base2 := shmBase) (n1 := P.L.seg1MemSz) (n2 := P.L.shmLayout.totalSize)
    (dstOff := P.L.inBaseBssOff) (srcOff := shmSlotIdx * P.L.shmLayout.slotStride) (q := q)
    hva1 hva2 hr1 hw1 hr2 hw2 hdisj (by omega) (by omega)
    ⟨hPre_inv.running, by rw [hsPre]; rfl, hPre_inv.memOk.codeLoaded,
     by rw [hsPre, hBssAdd]; simp [readReg64_writeReg64_gpr], by rw [hsPre]; simp [readReg64_writeReg64_gpr],
     by rw [hsPre, hqEq]; simp [readReg64_writeReg64_gpr], by rw [hsPre]; simp [readReg64_writeReg64_gpr]⟩
    fun s' ⟨hrun', hpc', hfr', hos', hreg'⟩ hdev' hInEq hBssOut hShmSame => ?_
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
    refine vaneSep_copy8_pingpong_out (SpCopy8Pre (pcAt 198)) (SpCopy8Post (pcAt 198)) (SpCopy8StepPost (pcAt 198))
      (sp_copy8_base (pcAt 198)) (sp_copy8_iter (pcAt 198))
      (fun _ _ _ _ _ _ hsp => hsp.1) (fun _ _ _ _ _ _ _ hsp hp => sp_copy8_post_trans hsp hp)
      (bssBase := spBssAddr P.L 0) (shmBase := shmBase) (bssLen := P.L.seg1MemSz) (shmLen := P.L.shmLayout.totalSize)
      (slotStride := P.L.shmLayout.slotStride) (srcOff := P.L.outBaseBssOff) (outOff := P.L.shmLayout.outOffset)
      (slotIdx := shmSlotIdx) (q := q)
      hva1 hva2 hr1 hw1 hr2 hw2 hdisj hslot hTwoSlotsFit (by omega) (by omega)
      ⟨hPre_inv.running, by rw [hsPre]; rfl, hPre_inv.memOk.codeLoaded,
       by rw [hsPre]; simp [readReg64_writeReg64_gpr], by rw [hsPre, hBssAdd]; simp [readReg64_writeReg64_gpr],
       by rw [hsPre, hqEq]; simp [readReg64_writeReg64_gpr], by rw [hsPre]; simp [readReg64_writeReg64_gpr]⟩
      fun s' ⟨hrun', hpc', hfr', hos', hreg'⟩ hdev' hBssSame hOutBytes hOtherBytes => ?_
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
