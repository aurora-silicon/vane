module

public import Vane.Proofs.Elf.Spatial.Inv
public import Vane.Proofs.Elf.Core.GuardBridge
import all Vane.Proofs.Elf.Spatial.Decode
import all Vane.Proofs.Elf.Spatial.Layout
import all Vane.Proofs.Elf.Core.Decode
import all Vane.Proofs.Elf.Core.Plan
import all Vane.Proofs.Elf.Core.GuardBridge
import Vane.Proofs.Elf.Spatial.Leaf
import Vane.Proofs.Elf.ServerStepComb
import Vane.Proofs.Elf.Server.Inv

public section

/-!
# Spatial-Tile `VaneServer` FP16 Guards, SHM Copies, & Packet Writers (`Vane.Proofs.Elf.SpatialServerGuard`)

Proves:
1. Two-pass FP16 input-domain guard (`sp_check_nan_loop_run` at `110`, `sp_check_nenorm_loop_run`
   at `125`, and `sp_fp16_guard_run` at `104`).
2. `sp_shm_in_copy_run` (`135 → 139`, via `bl fn_memcpy8`) and `sp_shm_out_copy_run`
   (`187 → 198`, via `bl fn_memcpy8`, with ping-pong slot isolation `otherShmSlotsUnchanged`).
3. Packet readers (`sp_read_hdr_from_56`, `sp_read_payload_from_78`) and 20-byte response builders
   (`sp_send_resp_20_run`, `sp_build_err_and_send_run`, `sp_build_slot_done_and_send_run`).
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
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.SpatialServerDecode
open Vane.Proofs.Elf.SpatialServerLayout
open Vane.Proofs.Elf.SpatialServerLoader
open Vane.Proofs.Elf.SpatialServerLeaf
open Vane.Proofs.Elf.SpatialServerInv

private theorem canRead_add_split {m : Arm64.Memory} {a : BitVec 64} {n1 n2 : Nat}
    (h : m.canRead a (n1 + n2) = true) :
    m.canRead a n1 = true ∧ m.canRead (a + BitVec.ofNat 64 n1) n2 = true := by
  induction n1 generalizing a with
  | zero => rw [Nat.zero_add] at h; simp [BitVec.add_zero]; exact ⟨rfl, h⟩
  | succ k ih =>
    rw [Nat.succ_add] at h
    unfold Mem.canRead Mem.allPerm Mem.allMetaReadable at h
    simp only [Bool.and_eq_true] at h
    have hrest : m.canRead (a + 1#64) (k + n2) = true := by
      unfold Mem.canRead; simp only [Bool.and_eq_true]; exact ⟨h.1.2, h.2.2⟩
    rcases ih hrest with ⟨hl, hr⟩
    unfold Mem.canRead at hl; simp only [Bool.and_eq_true] at hl
    refine ⟨?_, ?_⟩
    · unfold Mem.canRead Mem.allPerm Mem.allMetaReadable
      simp only [Bool.and_eq_true]; exact ⟨⟨h.1.1, hl.1⟩, ⟨h.2.1, hl.2⟩⟩
    · rwa [show a + 1#64 + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 1) by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_add_ofNat]; congr 2; omega] at hr

-- ============================================================================
-- 1. Two-Pass FP16 Input-Domain Guard (`pcAt 104 .. 135`)
-- ============================================================================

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
    exact hcont _ (spatialExecInv_of_unchanged hinv hinv.running rfl rfl rfl (fun _ _ => rfl))
      rfl rfl rfl hx15 (Or.inl ⟨rfl, fun j hj1 hj2 => by omega⟩)
  | succ k' ih =>
    have hnz : s.cpu.readReg64 Reg.x10 ≠ 0#64 := by
      rw [hx10]; exact bss_addr_ne_of_disjoint (a := 2 * (k' + 1)) (b := 0) (by omega) (by omega) (by decide)
    have hsplit : P.L.totalInputBytes = 2 * i + (2 + 2 * k') := by omega
    have hr2 : s.cpu.mem.canRead (inPtr + BitVec.ofNat 64 (2 * i)) 2 = true :=
      (canRead_add_split (canRead_add_split (hsplit ▸ hread)).2).1
    let u : BitVec 16 := s.cpu.mem.read16 (inPtr + BitVec.ofNat 64 (2 * i))
    have hHwEq : UInt16.ofBitVec u = readHalfwordLE frameBytes i := read16_of_readBytes_bv hfb (by omega)
    have hHiIff : (u.zeroExtend 64 &&& 0x7fff#64).toNat > 0x7c00 ↔ isF16NaN (readHalfwordLE frameBytes i) = true := by
      rw [← hHwEq]; exact bv64_nan_check_iff u
    refine sp_cbz_false 110 .x10 0x20#64 hinv.running hpc hinv.memOk.codeLoaded hnz ?_
    refine sp_ldrh 111 .x0 .x9 0#64 (inPtr + BitVec.ofNat 64 (2 * i)) u
      hinv.running rfl hinv.memOk.codeLoaded (by simp [hx9]) hr2 rfl ?_
    refine sp_andReg 112 .x0 .x0 .x12 (u.zeroExtend 64 &&& 0x7fff#64)
      hinv.running rfl hinv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hx12]) ?_
    refine sp_cmpReg 113 .x0 .x13 hinv.running rfl hinv.memOk.codeLoaded ?_
    by_cases hBad : (u.zeroExtend 64 &&& 0x7fff#64).toNat > 0x7c00
    · have hCondTrue : ConditionHolds .HI (AddWithCarry64 (u.zeroExtend 64 &&& 0x7fff#64) (~~~0x7c00#64) true).2 = true := by
        rw [(condHolds_after_cmp64 _ _).2.2.2.2.1, decide_eq_true_iff]; exact hBad
      refine sp_bCond_true 114 205 .HI 0x16c#64 hinv.running rfl hinv.memOk.codeLoaded
        (by simpa [readReg64_writeReg64_gpr, hx13] using hCondTrue) ?_
      apply srv_with_state; intro sE hsE
      refine hcont sE
        (spatialExecInv_of_unchanged hinv (by rw [hsE]; exact hinv.running) (by rw [hsE]; rfl) (by rw [hsE]; rfl)
          (by rw [hsE]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsE, readReg64_writeReg64_gpr]))
        (by rw [hsE]; rfl) (by rw [hsE]; rfl) (by rw [hsE])
        (by rw [hsE]; simp [readReg64_writeReg64_gpr, hx15])
        (Or.inr ⟨by rw [hsE]; rfl, fun hall => by
          have := hall i (Nat.le_refl _) (by omega); have htrue := hHiIff.mp hBad; rw [this] at htrue; cases htrue⟩)
    · have hCondFalse : ConditionHolds .HI (AddWithCarry64 (u.zeroExtend 64 &&& 0x7fff#64) (~~~0x7c00#64) true).2 = false := by
        rw [(condHolds_after_cmp64 _ _).2.2.2.2.1, decide_eq_false_iff_not]; exact hBad
      have hOkI : isF16NaN (readHalfwordLE frameBytes i) = false := by
        cases hc : isF16NaN (readHalfwordLE frameBytes i) with
        | false => rfl | true => exact False.elim (hBad (hHiIff.mpr hc))
      refine sp_bCond_false 114 .HI 0x16c#64 hinv.running rfl hinv.memOk.codeLoaded
        (by simpa [readReg64_writeReg64_gpr, hx13] using hCondFalse) ?_
      refine sp_addImm 115 .x9 .x9 2#12 false (inPtr + BitVec.ofNat 64 (2 * (i + 1)))
        hinv.running rfl hinv.memOk.codeLoaded
        (by simp [readReg64_writeReg64_gpr, hx9]; change inPtr + BitVec.ofNat 64 (2 * i) + BitVec.ofNat 64 2 = _; rw [bv64_add_add_ofNat, show 2 * i + 2 = 2 * (i + 1) by omega]) ?_
      refine sp_subImm 116 .x10 .x10 2#12 false (BitVec.ofNat 64 (2 * k'))
        hinv.running rfl hinv.memOk.codeLoaded
        (by simp [readReg64_writeReg64_gpr, hx10]; change BitVec.ofNat 64 (2 * (k' + 1)) - BitVec.ofNat 64 2 = _; rw [bv64_sub_ofNat (by omega) (by omega), show 2 * (k' + 1) - 2 = 2 * k' by omega]) ?_
      refine sp_b 117 110 0xffffffffffffffe4#64 hinv.running rfl hinv.memOk.codeLoaded ?_
      apply srv_with_state; intro s1 hs1
      refine ih (s := s1) (i := i + 1) (by omega)
        (spatialExecInv_of_unchanged hinv (by rw [hs1]; exact hinv.running) (by rw [hs1]; rfl) (by rw [hs1]; rfl)
          (by rw [hs1]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs1, readReg64_writeReg64_gpr]))
        (by rw [hs1]; rfl)
        (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx15])
        (by rw [hs1]; simp [readReg64_writeReg64_gpr])
        (by rw [hs1]; simp [readReg64_writeReg64_gpr])
        (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx12])
        (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx13])
        (by rw [hs1]; exact hread) (by rw [hs1]; exact hfb) ?_
      intro s' hinv' hmem' hos' hdev' hx15' hres'
      have hmemEq : s'.cpu.mem = s.cpu.mem := hmem'.trans (by rw [hs1]; rfl)
      have hosEq : s'.cpu.os = s.cpu.os := hos'.trans (by rw [hs1]; rfl)
      have hdevEq : s'.dev = s.dev := hdev'.trans (by rw [hs1])
      rcases hres' with ⟨hpc', hall'⟩ | ⟨hpc', hnot'⟩
      · exact hcont s' hinv' hmemEq hosEq hdevEq hx15' (Or.inl ⟨hpc', fun j hj1 hj2 => by
          by_cases hjeq : j = i; · subst hjeq; exact hOkI
          · exact hall' j (by omega) hj2⟩)
      · exact hcont s' hinv' hmemEq hosEq hdevEq hx15' (Or.inr ⟨hpc', fun hall => hnot' fun j hj1 hj2 => hall j (by omega) hj2⟩)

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
    exact hcont _ (spatialExecInv_of_unchanged hinv hinv.running rfl rfl rfl (fun _ _ => rfl))
      rfl rfl rfl hx15 (Or.inl ⟨rfl, fun j hj1 hj2 => by omega⟩)
  | succ k' ih =>
    have hnz : s.cpu.readReg64 Reg.x10 ≠ 0#64 := by
      rw [hx10]; exact bss_addr_ne_of_disjoint (a := 2 * (k' + 1)) (b := 0) (by omega) (by omega) (by decide)
    have hsplit : P.L.totalInputBytes = 2 * i + (2 + 2 * k') := by omega
    have hr2 : s.cpu.mem.canRead (inPtr + BitVec.ofNat 64 (2 * i)) 2 = true :=
      (canRead_add_split (canRead_add_split (hsplit ▸ hread)).2).1
    let u : BitVec 16 := s.cpu.mem.read16 (inPtr + BitVec.ofNat 64 (2 * i))
    have hHwEq : UInt16.ofBitVec u = readHalfwordLE frameBytes i := read16_of_readBytes_bv hfb (by omega)
    have hBadIff : (u.zeroExtend 64 = 0x8000#64 ∨ (u.zeroExtend 64 &&& 0x7fff#64).toNat > 0x7c00) ↔
        neNorm (readHalfwordLE frameBytes i) ≠ readHalfwordLE frameBytes i := by
      rw [← hHwEq]; exact bv64_nenorm_check_iff u
    refine sp_cbz_false 125 .x10 0x28#64 hinv.running hpc hinv.memOk.codeLoaded hnz ?_
    refine sp_ldrh 126 .x0 .x9 0#64 (inPtr + BitVec.ofNat 64 (2 * i)) u
      hinv.running rfl hinv.memOk.codeLoaded (by simp [hx9]) hr2 rfl ?_
    refine sp_cmpReg 127 .x0 .x14 hinv.running rfl hinv.memOk.codeLoaded ?_
    by_cases hNeg0 : u.zeroExtend 64 = 0x8000#64
    · have hEqT : ConditionHolds .EQ (AddWithCarry64 (u.zeroExtend 64) (~~~0x8000#64) true).2 = true := by
        rw [(condHolds_after_cmp64 _ _).1]; simp [hNeg0]
      refine sp_bCond_true 128 207 .EQ 0x13c#64 hinv.running rfl hinv.memOk.codeLoaded
        (by simpa [readReg64_writeReg64_gpr, hx14] using hEqT) ?_
      apply srv_with_state; intro sE hsE
      refine hcont sE
        (spatialExecInv_of_unchanged hinv (by rw [hsE]; exact hinv.running) (by rw [hsE]; rfl) (by rw [hsE]; rfl)
          (by rw [hsE]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsE, readReg64_writeReg64_gpr]))
        (by rw [hsE]; rfl) (by rw [hsE]; rfl) (by rw [hsE])
        (by rw [hsE]; simp [readReg64_writeReg64_gpr, hx15])
        (Or.inr ⟨by rw [hsE]; rfl, fun hall => hBadIff.mp (Or.inl hNeg0) (hall i (Nat.le_refl _) (by omega))⟩)
    · have hEqF : ConditionHolds .EQ (AddWithCarry64 (u.zeroExtend 64) (~~~0x8000#64) true).2 = false := by
        rw [(condHolds_after_cmp64 _ _).1]; exact beq_false_of_ne hNeg0
      refine sp_bCond_false 128 .EQ 0x13c#64 hinv.running rfl hinv.memOk.codeLoaded
        (by simpa [readReg64_writeReg64_gpr, hx14] using hEqF) ?_
      refine sp_andReg 129 .x0 .x0 .x12 (u.zeroExtend 64 &&& 0x7fff#64)
        hinv.running rfl hinv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hx12]) ?_
      refine sp_cmpReg 130 .x0 .x13 hinv.running rfl hinv.memOk.codeLoaded ?_
      by_cases hBad : (u.zeroExtend 64 &&& 0x7fff#64).toNat > 0x7c00
      · have hCondTrue : ConditionHolds .HI (AddWithCarry64 (u.zeroExtend 64 &&& 0x7fff#64) (~~~0x7c00#64) true).2 = true := by
          rw [(condHolds_after_cmp64 _ _).2.2.2.2.1, decide_eq_true_iff]; exact hBad
        refine sp_bCond_true 131 207 .HI 0x130#64 hinv.running rfl hinv.memOk.codeLoaded
          (by simpa [readReg64_writeReg64_gpr, hx13] using hCondTrue) ?_
        apply srv_with_state; intro sE hsE
        refine hcont sE
          (spatialExecInv_of_unchanged hinv (by rw [hsE]; exact hinv.running) (by rw [hsE]; rfl) (by rw [hsE]; rfl)
            (by rw [hsE]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsE, readReg64_writeReg64_gpr]))
          (by rw [hsE]; rfl) (by rw [hsE]; rfl) (by rw [hsE])
          (by rw [hsE]; simp [readReg64_writeReg64_gpr, hx15])
          (Or.inr ⟨by rw [hsE]; rfl, fun hall => hBadIff.mp (Or.inr hBad) (hall i (Nat.le_refl _) (by omega))⟩)
      · have hCondFalse : ConditionHolds .HI (AddWithCarry64 (u.zeroExtend 64 &&& 0x7fff#64) (~~~0x7c00#64) true).2 = false := by
          rw [(condHolds_after_cmp64 _ _).2.2.2.2.1, decide_eq_false_iff_not]; exact hBad
        have hOkI : neNorm (readHalfwordLE frameBytes i) = readHalfwordLE frameBytes i :=
          Decidable.byContradiction fun hne => by
            rcases hBadIff.mpr hne with h1 | h2
            · exact hNeg0 h1
            · exact hBad h2
        refine sp_bCond_false 131 .HI 0x130#64 hinv.running rfl hinv.memOk.codeLoaded
          (by simpa [readReg64_writeReg64_gpr, hx13] using hCondFalse) ?_
        refine sp_addImm 132 .x9 .x9 2#12 false (inPtr + BitVec.ofNat 64 (2 * (i + 1)))
          hinv.running rfl hinv.memOk.codeLoaded
          (by simp [readReg64_writeReg64_gpr, hx9]; change inPtr + BitVec.ofNat 64 (2 * i) + BitVec.ofNat 64 2 = _; rw [bv64_add_add_ofNat, show 2 * i + 2 = 2 * (i + 1) by omega]) ?_
        refine sp_subImm 133 .x10 .x10 2#12 false (BitVec.ofNat 64 (2 * k'))
          hinv.running rfl hinv.memOk.codeLoaded
          (by simp [readReg64_writeReg64_gpr, hx10]; change BitVec.ofNat 64 (2 * (k' + 1)) - BitVec.ofNat 64 2 = _; rw [bv64_sub_ofNat (by omega) (by omega), show 2 * (k' + 1) - 2 = 2 * k' by omega]) ?_
        refine sp_b 134 125 0xffffffffffffffdc#64 hinv.running rfl hinv.memOk.codeLoaded ?_
        apply srv_with_state; intro s1 hs1
        refine ih (s := s1) (i := i + 1) (by omega)
          (spatialExecInv_of_unchanged hinv (by rw [hs1]; exact hinv.running) (by rw [hs1]; rfl) (by rw [hs1]; rfl)
            (by rw [hs1]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs1, readReg64_writeReg64_gpr]))
          (by rw [hs1]; rfl)
          (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx15])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx12])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx13])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx14])
          (by rw [hs1]; exact hread) (by rw [hs1]; exact hfb) ?_
        intro s' hinv' hmem' hos' hdev' hx15' hres'
        have hmemEq : s'.cpu.mem = s.cpu.mem := hmem'.trans (by rw [hs1]; rfl)
        have hosEq : s'.cpu.os = s.cpu.os := hos'.trans (by rw [hs1]; rfl)
        have hdevEq : s'.dev = s.dev := hdev'.trans (by rw [hs1])
        rcases hres' with ⟨hpc', hall'⟩ | ⟨hpc', hnot'⟩
        · exact hcont s' hinv' hmemEq hosEq hdevEq hx15' (Or.inl ⟨hpc', fun j hj1 hj2 => by
            by_cases hjeq : j = i; · subst hjeq; exact hOkI
            · exact hall' j (by omega) hj2⟩)
        · exact hcont s' hinv' hmemEq hosEq hdevEq hx15' (Or.inr ⟨hpc', fun hall => hnot' fun j hj1 hj2 => hall j (by omega) hj2⟩)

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
      (BitVec.ofNat 64 (if P.L.reqNeNorm then 1 else 0))
      hinv118.running hpc118 hinv118.memOk.codeLoaded
      (by rw [hinv118.x19_eq]; unfold CFG_VADDR; decide)
      (by rw [hmem118]; exact hcfg14.2) (by rw [hmem118]; exact hcfg14.1) ?_
    cases hNe : P.L.reqNeNorm with
    | false =>
      refine sp_cbz_true 119 135 .x11 0x40#64 hinv118.running rfl hinv118.memOk.codeLoaded
        (by simp [readReg64_writeReg64_gpr]) ?_
      apply srv_with_state; intro s' hs'
      have hFP : FramePreconditionsOk P.L.reqNonNaN P.L.reqNeNorm frame := by
        unfold FramePreconditionsOk; refine ⟨fun h => ?_, fun h => by rw [hNe] at h; cases h⟩
        rcases hNanOk with hf | hok
        · rw [hf] at h; cases h
        · exact hok
      exact hcont s'
        (spatialExecInv_of_unchanged hinv118 (by rw [hs']; exact hinv118.running) (by rw [hs']; rfl) (by rw [hs']; rfl)
          (by rw [hs']) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs', readReg64_writeReg64_gpr]))
        (by rw [hs']; exact hmem118) (by rw [hs']; exact hos118) (by rw [hs']; exact hdev118)
        (by rw [hs']; simp [readReg64_writeReg64_gpr, hx15_118])
        (Or.inr (Or.inr ⟨by rw [hs']; rfl, hFP⟩))
    | true =>
      refine sp_cbz_false 119 .x11 0x40#64 hinv118.running rfl hinv118.memOk.codeLoaded
        (by simp [readReg64_writeReg64_gpr]) ?_
      refine sp_movReg 120 .x9 .x15 inPtr hinv118.running rfl hinv118.memOk.codeLoaded
        (by simp [readReg64_writeReg64_gpr, hx15_118]) ?_
      refine sp_ldr64 121 .x10 .x19 0x30#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 6)) (BitVec.ofNat 64 P.L.totalInputBytes)
        hinv118.running rfl hinv118.memOk.codeLoaded
        (by simp [readReg64_writeReg64_gpr, hinv118.x19_eq]; unfold CFG_VADDR; decide)
        (by simpa [hmem118] using hcfg6.2) (by simpa [hmem118] using hcfg6.1) ?_
      refine sp_movz 122 .x12 0x7fff#16 0 0x7fff#64 hinv118.running rfl hinv118.memOk.codeLoaded ?_
      refine sp_movz 123 .x13 0x7c00#16 0 0x7c00#64 hinv118.running rfl hinv118.memOk.codeLoaded ?_
      refine sp_movz 124 .x14 0x8000#16 0 0x8000#64 hinv118.running rfl hinv118.memOk.codeLoaded ?_
      apply srv_with_state; intro sL hsL
      refine sp_check_nenorm_loop_run (inPtr := inPtr) (frameBytes := surfacesToBytes frame)
        (P.L.totalInputBytes / 2) (i := 0) (by omega)
        (spatialExecInv_of_unchanged hinv118 (by rw [hsL]; exact hinv118.running) (by rw [hsL]; rfl) (by rw [hsL]; rfl)
          (by rw [hsL]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsL, readReg64_writeReg64_gpr]))
        (by rw [hsL]; rfl)
        (by rw [hsL]; simp [readReg64_writeReg64_gpr, hx15_118])
        (by rw [hsL]; simp [readReg64_writeReg64_gpr])
        (by rw [hsL, show 2 * (P.L.totalInputBytes / 2) = P.L.totalInputBytes by omega]; simp [readReg64_writeReg64_gpr])
        (by rw [hsL]; simp [readReg64_writeReg64_gpr])
        (by rw [hsL]; simp [readReg64_writeReg64_gpr])
        (by rw [hsL]; simp [readReg64_writeReg64_gpr])
        (by simpa [hsL, hmem118] using hread) (by simpa [hsL, hmem118] using hfb) ?_
      intro s' hinv' hmem' hos' hdev' hx15' hres'
      have hmemEq : s'.cpu.mem = s.cpu.mem := hmem'.trans (by rw [hsL]; exact hmem118)
      have hosEq : s'.cpu.os = s.cpu.os := hos'.trans (by rw [hsL]; exact hos118)
      have hdevEq : s'.dev = s.dev := hdev'.trans (by rw [hsL]; exact hdev118)
      have hNeIff := bytesPassCheckMode_two_iff_inputsNeNorm frame
      unfold bytesPassCheckMode at hNeIff
      simp only [show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceIte] at hNeIff
      rcases hres' with ⟨hpc', hall⟩ | ⟨hpc', hnot⟩
      · have hNeOk : InputsNeNorm frame := hNeIff.mp fun j hj => hall j (Nat.zero_le _) hj
        have hFP : FramePreconditionsOk P.L.reqNonNaN P.L.reqNeNorm frame := by
          unfold FramePreconditionsOk; refine ⟨fun h => ?_, fun _ => hNeOk⟩
          rcases hNanOk with hf | hok
          · rw [hf] at h; cases h
          · exact hok
        exact hcont s' hinv' hmemEq hosEq hdevEq hx15' (Or.inr (Or.inr ⟨hpc', hFP⟩))
      · have hNotNe : ¬ InputsNeNorm frame := fun h => hnot fun j _ hj => hNeIff.mpr h j hj
        exact hcont s' hinv' hmemEq hosEq hdevEq hx15' (Or.inr (Or.inl ⟨hpc', hNanOk, hNe, hNotNe⟩))
  refine sp_ldr64 104 .x11 .x19 0x58#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 11))
    (BitVec.ofNat 64 (if P.L.reqNonNaN then 1 else 0))
    hinv.running hpc hinv.memOk.codeLoaded (by rw [hinv.x19_eq]; unfold CFG_VADDR; decide)
    hcfg11.2 hcfg11.1 ?_
  cases hNan : P.L.reqNonNaN with
  | false =>
    refine sp_cbz_true 105 118 .x11 0x34#64 hinv.running rfl hinv.memOk.codeLoaded
      (by simp [readReg64_writeReg64_gpr]) ?_
    apply srv_with_state; intro s118 hs118
    exact hPass2 s118
      (spatialExecInv_of_unchanged hinv (by rw [hs118]; exact hinv.running) (by rw [hs118]; rfl) (by rw [hs118]; rfl)
        (by rw [hs118]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs118, readReg64_writeReg64_gpr]))
      (by rw [hs118]; rfl) (by rw [hs118]; rfl) (by rw [hs118]; rfl) (by rw [hs118])
      (by rw [hs118]; simp [readReg64_writeReg64_gpr, hx15]) (Or.inl hNan)
  | true =>
    refine sp_cbz_false 105 .x11 0x34#64 hinv.running rfl hinv.memOk.codeLoaded
      (by simp [readReg64_writeReg64_gpr]) ?_
    refine sp_movReg 106 .x9 .x15 inPtr hinv.running rfl hinv.memOk.codeLoaded
      (by simp [readReg64_writeReg64_gpr, hx15]) ?_
    refine sp_ldr64 107 .x10 .x19 0x30#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 6)) (BitVec.ofNat 64 P.L.totalInputBytes)
      hinv.running rfl hinv.memOk.codeLoaded
      (by simp [readReg64_writeReg64_gpr, hinv.x19_eq]; unfold CFG_VADDR; decide)
      hcfg6.2 hcfg6.1 ?_
    refine sp_movz 108 .x12 0x7fff#16 0 0x7fff#64 hinv.running rfl hinv.memOk.codeLoaded ?_
    refine sp_movz 109 .x13 0x7c00#16 0 0x7c00#64 hinv.running rfl hinv.memOk.codeLoaded ?_
    apply srv_with_state; intro sL hsL
    refine sp_check_nan_loop_run (inPtr := inPtr) (frameBytes := surfacesToBytes frame)
      (P.L.totalInputBytes / 2) (i := 0) (by omega)
      (spatialExecInv_of_unchanged hinv (by rw [hsL]; exact hinv.running) (by rw [hsL]; rfl) (by rw [hsL]; rfl)
        (by rw [hsL]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsL, readReg64_writeReg64_gpr]))
      (by rw [hsL]; rfl)
      (by rw [hsL]; simp [readReg64_writeReg64_gpr, hx15])
      (by rw [hsL]; simp [readReg64_writeReg64_gpr])
      (by rw [hsL, show 2 * (P.L.totalInputBytes / 2) = P.L.totalInputBytes by omega]; simp [readReg64_writeReg64_gpr])
      (by rw [hsL]; simp [readReg64_writeReg64_gpr])
      (by rw [hsL]; simp [readReg64_writeReg64_gpr])
      (by simpa [hsL] using hread) (by simpa [hsL] using hfb) ?_
    intro s' hinv' hmem' hos' hdev' hx15' hres'
    have hmemEq : s'.cpu.mem = s.cpu.mem := hmem'.trans (by rw [hsL]; rfl)
    have hosEq : s'.cpu.os = s.cpu.os := hos'.trans (by rw [hsL]; rfl)
    have hdevEq : s'.dev = s.dev := hdev'.trans (by rw [hsL])
    have hNanIff := bytesPassCheckMode_one_iff_inputsNonNaN frame
    unfold bytesPassCheckMode at hNanIff
    simp only [show ¬(1 = 0) by decide, ↓reduceIte] at hNanIff
    rcases hres' with ⟨hpc', hall⟩ | ⟨hpc', hnot⟩
    · exact hPass2 s' hinv' hpc' hmemEq hosEq hdevEq hx15' (Or.inr (hNanIff.mp fun j hj => hall j (Nat.zero_le _) hj))
    · exact hcont s' hinv' hmemEq hosEq hdevEq hx15' (Or.inl ⟨hpc', hNan, fun h => hnot fun j _ hj => hNanIff.mpr h j hj⟩)

-- ============================================================================
-- 2. SHM↔BSS Bulk Copies via `bl fn_memcpy8` (`135 → 139`, `187 → 198`)
-- ============================================================================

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
  have hB := spBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hMod64 := P.L.totalInputBytes_mod64; have hShmF := spShmLayout_fields P; have hWf := P.L.shmLayout_wf
  have hInFit : shmSlotIdx * P.L.shmLayout.slotStride + P.L.totalInputBytes ≤ P.L.shmLayout.totalSize := by
    have hInLe := hWf.2.2.2.2.1; have hTotGe := hWf.2.2.2.2.2.2.1
    have h1 : (shmSlotIdx + 1) * P.L.shmLayout.slotStride ≤ P.L.shmLayout.numSlots * P.L.shmLayout.slotStride :=
      Nat.mul_le_mul_right _ (by omega)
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
  have hPre_mem : sPre.cpu.mem = s.cpu.mem := by rw [hsPre]; rfl
  let q := P.L.totalInputBytes / 8
  have hqEq : 8 * q = P.L.totalInputBytes := by omega
  refine sp_memcpy8_spec q (dst := spBssAddr P.L P.L.inBaseBssOff)
    (src := shmBase + BitVec.ofNat 64 (shmSlotIdx * P.L.shmLayout.slotStride)) (retPc := pcAt 139)
    (by omega)
    (fun i hi j hj => by
      rw [spBssAddr_add, bv64_add_add_ofNat]
      exact (sp_shm_bss_addr_ne hinv.shmMapped (by omega) (by omega)).symm)
    (by rw [hsPre]; exact hinv.running) (by rw [hsPre]; rfl)
    (by rw [hPre_mem]; exact hinv.memOk.codeLoaded)
    (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPre, hqEq]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
    (by rw [hPre_mem, hqEq]; exact hinv.memOk.canWrite_bss (by omega))
    (by rw [hPre_mem, hqEq]; exact hinv.shmMapped.canRead_shm hInFit) ?_
  intro s' hrun' hpc' hfr' hcop' hoth' hos' hdev' hreg'
  have hLoadedLe := hinv.loadedLe
  have hInv' : SpatialExecInv P ctx s' loaded shmBase :=
    spatialExecInv_of_mem_change hinv hrun'
      (hinv.memOk.of_perm_meta_frozen (hPre_mem ▸ hfr'.1) (fun a => (hfr'.2.1 a).trans (by rw [hPre_mem]))
        (fun a ha => hfr'.2.2 a (by rw [hPre_mem]; exact ha)))
      (hinv.shmMapped.of_perm_meta (fun a => (hfr'.2.1 a).trans (by rw [hPre_mem]))
        (fun a ha => hfr'.2.2 a (by rw [hPre_mem]; exact ha)))
      (fun k hk => by
        rw [← hinv.slotFdsMem k hk]; apply read64_eq_of_read8; intro b hb
        rw [spBssAddr_add, hoth' _ (fun j hj => by
          rw [spBssAddr_add]; exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)), hPre_mem])
      (hos'.trans (by rw [hsPre]; rfl)) (hdev'.trans (by rw [hsPre]))
      (fun r hr => (hreg' r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hsPre, readReg64_writeReg64_gpr]))
  refine hcont s' hInv' hpc' (hos'.trans (by rw [hsPre]; rfl)) (hdev'.trans (by rw [hsPre])) ?_ ?_ ?_
  · apply readBytes_eq_of_read8_shifted; intro k hk
    rw [← hPre_mem]; exact hcop' k (by omega)
  · intro off hoff hout
    rw [← hPre_mem]; exact hoth' _ fun k hk => by
      rw [spBssAddr_add]; exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)
  · apply sp_shmUnchanged_of_readBytes hinv hInv'; intro k hk
    rw [← hPre_mem]; exact hoth' _ fun j hj => by
      rw [spBssAddr_add]; exact sp_shm_bss_addr_ne hinv.shmMapped hk (by omega)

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
  have hB := spBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hMod64 := P.L.totalOutputBytes_mod64; have hShmF := spShmLayout_fields P; have hWf := P.L.shmLayout_wf
  have hOutFit : shmSlotIdx * P.L.shmLayout.slotStride + P.L.shmLayout.outOffset + P.L.totalOutputBytes ≤ P.L.shmLayout.totalSize := by
    have hOutLe := hWf.2.2.2.2.2.1; have hTotGe := hWf.2.2.2.2.2.2.1
    have h1 : (shmSlotIdx + 1) * P.L.shmLayout.slotStride ≤ P.L.shmLayout.numSlots * P.L.shmLayout.slotStride :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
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
    have hPre_mem : sPre.cpu.mem = s.cpu.mem := by rw [hsPre]; exact hmem193
    let q := P.L.totalOutputBytes / 8
    have hqEq : 8 * q = P.L.totalOutputBytes := by omega
    refine sp_memcpy8_spec q
      (dst := shmBase + BitVec.ofNat 64 (shmSlotIdx * P.L.shmLayout.slotStride + P.L.shmLayout.outOffset))
      (src := spBssAddr P.L P.L.outBaseBssOff) (retPc := pcAt 198)
      (by omega)
      (fun i hi j hj => by
        rw [bv64_add_add_ofNat, spBssAddr_add]
        exact sp_shm_bss_addr_ne hinv.shmMapped (by omega) (by omega))
      (by rw [hsPre]; exact hinv193.running) (by rw [hsPre]; rfl)
      (by rw [hPre_mem]; exact hinv.memOk.codeLoaded)
      (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
      (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
      (by rw [hsPre, hqEq]; simp [readReg64_writeReg64_gpr])
      (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
      (by rw [hPre_mem, hqEq]; exact hinv.shmMapped.canWrite_shm hOutFit)
      (by rw [hPre_mem, hqEq]; exact hinv.memOk.canRead_bss (by omega)) ?_
    intro s' hrun' hpc' hfr' hcop' hoth' hos' hdev' hreg'
    have hLoadedLe := hinv.loadedLe
    have hBssSame : ∀ off < P.L.seg1MemSz, s'.cpu.mem.read8 (spBssAddr P.L off) = s.cpu.mem.read8 (spBssAddr P.L off) := fun off hoff => by
      rw [← hPre_mem]; exact hoth' _ fun k hk => by
        rw [bv64_add_add_ofNat]; exact (sp_shm_bss_addr_ne hinv.shmMapped (by omega) hoff).symm
    have hInv' : SpatialExecInv P ctx s' loaded shmBase :=
      spatialExecInv_of_mem_change hinv hrun'
        (hinv.memOk.of_perm_meta_frozen (hPre_mem ▸ hfr'.1) (fun a => (hfr'.2.1 a).trans (by rw [hPre_mem]))
          (fun a ha => hfr'.2.2 a (by rw [hPre_mem]; exact ha)))
        (hinv.shmMapped.of_perm_meta (fun a => (hfr'.2.1 a).trans (by rw [hPre_mem]))
          (fun a ha => hfr'.2.2 a (by rw [hPre_mem]; exact ha)))
        (fun k hk => by
          rw [← hinv.slotFdsMem k hk]; apply read64_eq_of_read8; intro b hb
          rw [spBssAddr_add]; exact hBssSame _ (by omega))
        (hos'.trans (by rw [hsPre]; exact hos193)) (hdev'.trans (by rw [hsPre]; exact hdev193))
        (fun r hr => (hreg' r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
          (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
          (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
          (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
          (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
            simp [hsPre, readReg64_writeReg64_gpr, hinv193.x19_eq, hinv193.x20_eq, hinv193.x21_eq,
                  hinv193.x23_eq, hinv193.x24_eq, hinv193.x25_eq, hinv193.x28_eq,
                  hinv.x19_eq, hinv.x20_eq, hinv.x21_eq, hinv.x23_eq, hinv.x24_eq, hinv.x25_eq, hinv.x28_eq]))
    have hOutSlice : readShmSlice s' P.L.shmLayout shmSlotIdx P.L.shmLayout.outOffset P.L.totalOutputBytes =
        some (s.cpu.mem.readBytes (spBssAddr P.L P.L.outBaseBssOff) P.L.totalOutputBytes) := by
      have hOutLe := hWf.2.2.2.2.2.1
      rw [sp_readShmSlice_mapped hInv' (by omega) (by omega)]; congr 1
      apply readBytes_eq_of_read8_shifted; intro k hk; rw [← hPre_mem]; exact hcop' k (by omega)
    have hOtherSlots : otherShmSlotsUnchanged s s' P.L.shmLayout shmSlotIdx := by
      intro j hj hne
      have hOutLe := hWf.2.2.2.2.2.1
      rw [sp_readShmSlice_mapped hInv' hj (by omega), sp_readShmSlice_mapped hinv hj (by omega)]; congr 1
      apply readBytes_eq_of_read8_shifted; intro k hk
      rw [← hPre_mem, bv64_add_add_ofNat]
      exact hoth' _ fun m hm => by
        rw [bv64_add_add_ofNat]
        have hLim := hinv.shmMapped.vaLimit; have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
        have hjTot : j * P.L.shmLayout.slotStride + 0 + k < P.L.shmLayout.totalSize := by
          have hTotGe := hWf.2.2.2.2.2.2.1
          have h1 : (j + 1) * P.L.shmLayout.slotStride ≤ P.L.shmLayout.numSlots * P.L.shmLayout.slotStride :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        have hneOff : j * P.L.shmLayout.slotStride + 0 + k ≠
            shmSlotIdx * P.L.shmLayout.slotStride + P.L.shmLayout.outOffset + m := by
          rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
            rcases (show shmSlotIdx = 0 ∨ shmSlotIdx = 1 by omega) with rfl | rfl <;> omega
        exact bv64_add_ofNat_ne (by omega) (by omega) hneOff
    exact hcont s' hInv' hpc'
      ((hreg' 15#5 (by decide) (by decide) (by decide) (by decide)).trans (by rw [hsPre]; simp [readReg64_writeReg64_gpr, hx15_193]))
      ((hreg' 9#5 (by decide) (by decide) (by decide) (by decide)).trans (by rw [hsPre]; simp [readReg64_writeReg64_gpr, hx9_193]))
      (hos'.trans (by rw [hsPre]; exact hos193)) (hdev'.trans (by rw [hsPre]; exact hdev193))
      hBssSame hOutSlice hOtherSlots
  rcases (show shmSlotIdx = 0 ∨ shmSlotIdx = 1 by omega) with rfl | rfl
  · refine sp_cbz_true 190 193 .x9 0xc#64 hinv.running rfl hinv.memOk.codeLoaded
      (by simp [readReg64_writeReg64_gpr, hSlotZE]) ?_
    apply srv_with_state; intro s193 hs193
    exact hFrom193 s193
      (spatialExecInv_of_unchanged hinv (by rw [hs193]; exact hinv.running) (by rw [hs193]; rfl) (by rw [hs193]; rfl)
        (by rw [hs193]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs193, readReg64_writeReg64_gpr]))
      (by rw [hs193]; rfl) (by rw [hs193]; rfl) (by rw [hs193]; rfl) (by rw [hs193])
      (by rw [hs193]; simp [readReg64_writeReg64_gpr])
      (by rw [hs193]; simp [readReg64_writeReg64_gpr, hSlotZE])
      (by rw [hs193]; simp [readReg64_writeReg64_gpr])
  · refine sp_cbz_false 190 .x9 0xc#64 hinv.running rfl hinv.memOk.codeLoaded
      (by simp [readReg64_writeReg64_gpr, hSlotZE]) ?_
    refine sp_ldr64 191 .x10 .x19 0x80#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 16)) (BitVec.ofNat 64 P.L.shmLayout.slotStride)
      hinv.running rfl hinv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hinv.x19_eq]; unfold CFG_VADDR; decide)
      hcfg16.2 hcfg16.1 ?_
    refine sp_addRegLsl 192 .x0 .x0 .x10 0 (shmBase + BitVec.ofNat 64 P.L.shmLayout.slotStride)
      hinv.running rfl hinv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr]) ?_
    apply srv_with_state; intro s193 hs193
    exact hFrom193 s193
      (spatialExecInv_of_unchanged hinv (by rw [hs193]; exact hinv.running) (by rw [hs193]; rfl) (by rw [hs193]; rfl)
        (by rw [hs193]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs193, readReg64_writeReg64_gpr]))
      (by rw [hs193]; rfl) (by rw [hs193]; rfl) (by rw [hs193]; rfl) (by rw [hs193])
      (by rw [hs193]; simp [readReg64_writeReg64_gpr])
      (by rw [hs193]; simp [readReg64_writeReg64_gpr, hSlotZE])
      (by rw [hs193]; simp [readReg64_writeReg64_gpr])

end Vane.Proofs.Elf.SpatialServerGuard
