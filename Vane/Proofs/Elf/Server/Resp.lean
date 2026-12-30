module

public import Vane.Proofs.Elf.Server.Inv
import Vane.Proofs.Elf.Server.StartupShutdown
import Vane.Proofs.Elf.ServerStepComb
import Vane.Proofs.Elf.Server.IoLoops
import all Vane.Proofs.Elf.Server.ShmGuard
import Vane.Proofs.Elf.Core.Padding

public section

/-!
# Persistent `VaneServer` Packet & Response Writers (`Vane.Proofs.Elf.ServerResp`)

Shared helpers for `Vane.Proofs.Elf.ServerRequest`:
1. FP16 Bool ↔ Prop guard equivalences (`inputsNonNaNBool_iff_inputsNonNaN`,
   `inputsNeNormBool_iff_inputsNeNorm`).
2. Wire serialization & memory helpers (`read64_of_encodeU64LE`, `write_resp20_readBytes`,
   `srv_inLayout_frame_props`).
3. Header/payload readers (`srv_read_hdr_from_59`, `srv_read_payload_from_81`) and 20-byte
   response builders/writers (`srv_build_err_and_send_run`, `srv_build_slot_done_and_send_run`).
-/

namespace Vane.Proofs.Elf.ServerResp

open AsmCore
open Arm64
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Elf
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.Padding
open Vane.Proofs.Elf.ServerDecode
open Vane.Proofs.Elf.ServerLayout
open Vane.Proofs.Elf.ServerLoader
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.ServerIoLoops
open Vane.Proofs.Elf.ServerShmGuard
open Vane.Proofs.Elf.ServerStartupShutdown

-- ============================================================================
-- 1. Small BitVec / Memory / FP16 Guard Helpers
-- ============================================================================

private theorem read8_write8_eq (m : Arm64.Memory) (a : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 a = v := by
  unfold Mem.read8 Mem.write8; simp

private theorem read8_write8_ne (m : Arm64.Memory) (a b : BitVec 64) (v : BitVec 8) (h : b ≠ a) :
    (m.write8 a v).read8 b = m.read8 b := by
  unfold Mem.read8 Mem.write8; simp [h]

private theorem write8_metaReadable_true (m : Arm64.Memory) (p a : BitVec 64) (v : BitVec 8)
    (h : m.metaReadable a = true) :
    (m.write8 p v).metaReadable a = true := by
  rw [write8_metaReadable_linux]; split
  · rfl
  · exact h

private theorem shmMappedOk_of_perm_meta {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {m m' : Arm64.Memory} {base : BitVec 64} {size : Nat}
    (h : ShmMappedOk P m base size)
    (hp : ∀ a, m'.perm a = m.perm a) (hm : ∀ a, m.metaReadable a = true → m'.metaReadable a = true) :
    ShmMappedOk P m' base size := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨h1, h2, h3, fun off hoff => (hp _).trans (h4 off hoff),
    fun off hoff => hm _ (h5 off hoff), h6, h7⟩

theorem inputsNonNaNBool_iff_inputsNonNaN (frame : Array (Surface UInt16)) :
    inputsNonNaNBool frame = true ↔ InputsNonNaN frame := by
  unfold inputsNonNaNBool InputsNonNaN
  simp only [Array.all_eq_true]
  constructor
  · intro h i j u hcell
    have h1 := h i.val i.isLt j.val j.isLt
    have hcell' : (frame[i.val]'i.isLt)[j.val]'j.isLt = some u := hcell
    rw [hcell'] at h1; simpa using h1
  · intro h i hi j hj
    cases hc : (frame[i]'hi)[j]'hj with
    | none => rfl
    | some u => simp [h ⟨i, hi⟩ ⟨j, hj⟩ u hc]

theorem inputsNeNormBool_iff_inputsNeNorm (frame : Array (Surface UInt16)) :
    inputsNeNormBool frame = true ↔ InputsNeNorm frame := by
  unfold inputsNeNormBool InputsNeNorm
  simp only [Array.all_eq_true]
  constructor
  · intro h i j u hcell
    have h1 := h i.val i.isLt j.val j.isLt
    have hcell' : (frame[i.val]'i.isLt)[j.val]'j.isLt = some u := hcell
    rw [hcell'] at h1; simpa [beq_iff_eq] using h1
  · intro h i hi j hj
    cases hc : (frame[i]'hi)[j]'hj with
    | none => rfl
    | some u => simp [h ⟨i, hi⟩ ⟨j, hj⟩ u hc]

theorem read64_of_encodeU64LE {m : Arm64.Memory} {base : BitVec 64} {v : UInt64}
    (hr : m.readBytes base 8 = encodeU64LE v) :
    m.read64 base = v.toBitVec := by
  have h8 : ∀ k (hk : k < 8), m.read8 (base + BitVec.ofNat 64 k) = (encodeU64LE v)[k]'(by rw [encodeU64LE_len]; exact hk) := by
    intro k hk
    have hget := congrArg (fun l => l[k]?) hr
    rw [List.getElem?_eq_getElem (by rw [readBytes_len]; exact hk),
        List.getElem?_eq_getElem (by rw [encodeU64LE_len]; exact hk), Option.some.injEq] at hget
    rw [← readBytes_getElem m base 8 k hk]; exact hget
  unfold Mem.read64
  rw [h8 0 (by omega), h8 1 (by omega), h8 2 (by omega), h8 3 (by omega),
      h8 4 (by omega), h8 5 (by omega), h8 6 (by omega), h8 7 (by omega)]
  unfold encodeU64LE; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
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
      · by_cases h4 : i < 32
        · simp [h1, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
            show i - 8 - 8 - 8 < 8 by omega, hmask (i - 8 - 8 - 8) (by omega),
            show 24 + (i - 8 - 8 - 8) = i by omega, BitVec.getLsbD]
        · by_cases h5 : i < 40
          · simp [h1, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
              show ¬(i - 8 - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 - 8 < 8 by omega,
              hmask (i - 8 - 8 - 8 - 8) (by omega), show 32 + (i - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD]
          · by_cases h6 : i < 48
            · simp [h1, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
                show ¬(i - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 < 8) by omega,
                show i - 8 - 8 - 8 - 8 - 8 < 8 by omega, hmask (i - 8 - 8 - 8 - 8 - 8) (by omega),
                show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD]
            · by_cases h7 : i < 56
              · simp [h1, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                  hmask (i - 8 - 8 - 8 - 8 - 8 - 8) (by omega), show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD]
              · simp [h1, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega,
                  show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                  hmask (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) (by omega), show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD]

private theorem extractLsb_eq_ofNat_u32 (v : UInt32) (k : Nat) :
    v.toBitVec.extractLsb' (8 * k) 8 = BitVec.ofNat 8 ((v.toNat >>> (8 * k)) &&& 0xff) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hmask : (0xff : Nat).testBit i = true := by match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, Nat.testBit_and, Nat.testBit_shiftRight, hmask, Bool.and_true]
  simp only [hi, decide_true, Bool.true_and]; rfl

private theorem extractLsb_eq_ofNat_u64 (v : UInt64) (k : Nat) :
    v.toBitVec.extractLsb' (8 * k) 8 = BitVec.ofNat 8 ((v.toNat >>> (8 * k)) &&& 0xff) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hmask : (0xff : Nat).testBit i = true := by match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, Nat.testBit_and, Nat.testBit_shiftRight, hmask, Bool.and_true]
  simp only [hi, decide_true, Bool.true_and]; rfl

private theorem write32_readBytes4 (m : Arm64.Memory) (base : BitVec 64) (v : UInt32) :
    (m.write32 base v.toBitVec).readBytes base 4 = encodeU32LE v := by
  apply List.ext_getElem (by rw [readBytes_len, encodeU32LE_len])
  intro k hk1 hk2
  have hk : k < 4 := by rw [readBytes_len] at hk1; exact hk1
  rw [readBytes_getElem _ base 4 k hk]
  have hne : ∀ i j : Nat, i < 4 → j < 4 → i ≠ j → base + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j :=
    fun i j hi hj h => bv64_add_ofNat_ne (by omega) (by omega) h
  unfold Mem.write32 encodeU32LE
  match k with
  | 0 =>
    rw [read8_write8_ne _ _ _ _ (hne 0 3 (by omega) (by omega) (by omega)),
        read8_write8_ne _ _ _ _ (hne 0 2 (by omega) (by omega) (by omega)),
        read8_write8_ne _ _ _ _ (hne 0 1 (by omega) (by omega) (by omega)),
        read8_write8_eq]; simpa using extractLsb_eq_ofNat_u32 v 0
  | 1 =>
    rw [read8_write8_ne _ _ _ _ (hne 1 3 (by omega) (by omega) (by omega)),
        read8_write8_ne _ _ _ _ (hne 1 2 (by omega) (by omega) (by omega)),
        read8_write8_eq]; simpa using extractLsb_eq_ofNat_u32 v 1
  | 2 =>
    rw [read8_write8_ne _ _ _ _ (hne 2 3 (by omega) (by omega) (by omega)),
        read8_write8_eq]; simpa using extractLsb_eq_ofNat_u32 v 2
  | 3 =>
    rw [read8_write8_eq]; simpa using extractLsb_eq_ofNat_u32 v 3
  | _ + 4 => omega

private theorem write64_readBytes8 (m : Arm64.Memory) (base : BitVec 64) (v : UInt64) :
    (m.write64 base v.toBitVec).readBytes base 8 = encodeU64LE v := by
  apply List.ext_getElem (by rw [readBytes_len, encodeU64LE_len])
  intro k hk1 hk2
  have hk : k < 8 := by rw [readBytes_len] at hk1; exact hk1
  rw [readBytes_getElem _ base 8 k hk, read8_write64_at _ _ _ hk, extractLsb_eq_ofNat_u64 v k]
  unfold encodeU64LE
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | _ + 8 => omega

private theorem write_resp20_readBytes (m : Arm64.Memory) (base : BitVec 64)
    (tag payload : UInt32) (reqId : UInt64) :
    let m1 := m.write32 base tag.toBitVec
    let m2 := m1.write32 (base + 4#64) 0#32
    let m3 := m2.write64 (base + 8#64) reqId.toBitVec
    let m4 := m3.write32 (base + 16#64) payload.toBitVec
    m4.readBytes base 20 = encodePacketHeader { tag := tag, flags := 0, reqId := reqId } ++ encodeU32LE payload := by
  intro m1 m2 m3 m4
  have ha8 : base + 4#64 + 4#64 = base + 8#64 := by rw [BitVec.add_assoc]; rfl
  have ha16 : base + 8#64 + 8#64 = base + 16#64 := by rw [BitVec.add_assoc]; rfl
  have hSplit : m4.readBytes base 20 =
      m4.readBytes base 4 ++ m4.readBytes (base + 4#64) 4 ++
      m4.readBytes (base + 8#64) 8 ++ m4.readBytes (base + 16#64) 4 := by
    rw [show (20 : Nat) = 4 + 16 by decide, readBytes_append_split,
        show (16 : Nat) = 4 + 12 by decide, readBytes_append_split,
        show (12 : Nat) = 8 + 4 by decide, readBytes_append_split,
        show (BitVec.ofNat 64 4) = 4#64 from rfl, show (BitVec.ofNat 64 8) = 8#64 from rfl,
        ha8, ha16, List.append_assoc, List.append_assoc]
  have hne : ∀ i j : Nat, i < 20 → j < 20 → i ≠ j → base + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j :=
    fun i j hi hj h => bv64_add_ofNat_ne (by omega) (by omega) h
  have h1 : m4.readBytes base 4 = encodeU32LE tag := by
    have heq : m4.readBytes base 4 = m1.readBytes base 4 := by
      apply readBytes_eq_of_read8; intro k hk
      rw [read8_write32_ne _ _ (fun j hj => by rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, bv64_add_add_ofNat]; exact hne k (16 + j) (by omega) (by omega) (by omega)),
          read8_write64_ne _ _ (fun j hj => by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_add_ofNat]; exact hne k (8 + j) (by omega) (by omega) (by omega)),
          read8_write32_ne _ _ (fun j hj => by rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_add_ofNat]; exact hne k (4 + j) (by omega) (by omega) (by omega))]
    rw [heq]; exact write32_readBytes4 m base tag
  have h2 : m4.readBytes (base + 4#64) 4 = encodeU32LE 0 := by
    have heq : m4.readBytes (base + 4#64) 4 = m2.readBytes (base + 4#64) 4 := by
      apply readBytes_eq_of_read8; intro k hk
      rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_add_ofNat,
          read8_write32_ne _ _ (fun j hj => by rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, bv64_add_add_ofNat]; exact hne (4 + k) (16 + j) (by omega) (by omega) (by omega)),
          read8_write64_ne _ _ (fun j hj => by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_add_ofNat]; exact hne (4 + k) (8 + j) (by omega) (by omega) (by omega))]
    rw [heq]; exact write32_readBytes4 m1 (base + 4#64) 0
  have h3 : m4.readBytes (base + 8#64) 8 = encodeU64LE reqId := by
    have heq : m4.readBytes (base + 8#64) 8 = m3.readBytes (base + 8#64) 8 := by
      apply readBytes_eq_of_read8; intro k hk
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_add_ofNat,
          read8_write32_ne _ _ (fun j hj => by rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, bv64_add_add_ofNat]; exact hne (8 + k) (16 + j) (by omega) (by omega) (by omega))]
    rw [heq]; exact write64_readBytes8 m2 (base + 8#64) reqId
  have h4 : m4.readBytes (base + 16#64) 4 = encodeU32LE payload := write32_readBytes4 m3 (base + 16#64) payload
  rw [hSplit, h1, h2, h3, h4]; simp [encodePacketHeader, List.append_assoc]

private theorem serverExecInv_writeResp32 {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {s : VaneState} {shmBase : BitVec 64} {off : Nat}
    (hInv : ServerExecInv P ctx s P.L.numSlots shmBase)
    (hoff : off + 4 ≤ 64) (v : BitVec 32) :
    let m' := s.cpu.mem.write32 (srvBssAddr P.L (P.L.reqBufBssOff + off)) v
    ServerMemOk P ctx m' ∧
    ShmMappedOk P m' shmBase P.L.shmLayout.totalSize ∧
    (∀ k < P.L.numSlots, m'.read64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * k)) = BitVec.ofNat 64 (4 + k)) ∧
    (∀ bOff < P.L.seg1MemSz, (bOff < P.L.reqBufBssOff + off ∨ P.L.reqBufBssOff + off + 4 ≤ bOff) →
      m'.read8 (srvBssAddr P.L bOff) = s.cpu.mem.read8 (srvBssAddr P.L bOff)) ∧
    (∀ k < P.L.shmLayout.totalSize, m'.read8 (shmBase + BitVec.ofNat 64 k) = s.cpu.mem.read8 (shmBase + BitVec.ofNat 64 k)) := by
  have hB := srvBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hw : s.cpu.mem.canWrite (srvBssAddr P.L (P.L.reqBufBssOff + off)) 4 = true := hInv.memOk.canWrite_bss (by omega)
  have hp : ∀ a, (s.cpu.mem.write32 (srvBssAddr P.L (P.L.reqBufBssOff + off)) v).perm a = s.cpu.mem.perm a :=
    fun _ => by unfold Mem.write32; simp only [write8_perm]
  have hm : ∀ a, s.cpu.mem.metaReadable a = true →
      (s.cpu.mem.write32 (srvBssAddr P.L (P.L.reqBufBssOff + off)) v).metaReadable a = true :=
    fun _ h => by
      unfold Mem.write32
      exact write8_metaReadable_true _ _ _ _ (write8_metaReadable_true _ _ _ _
        (write8_metaReadable_true _ _ _ _ (write8_metaReadable_true _ _ _ _ h)))
  refine ⟨hInv.memOk.write32 v hw, shmMappedOk_of_perm_meta hInv.shmMapped hp hm, ?_, ?_, ?_⟩
  · intro k hk; rw [← hInv.slotFdsMem k hk]; apply read64_eq_of_read8; intro b hb
    rw [srvBssAddr_add]
    exact read8_write32_ne _ _ fun j hj => by
      rw [srvBssAddr_add]; exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)
  · intro bOff hb hout
    exact read8_write32_ne _ _ fun j hj => by
      rw [srvBssAddr_add]; exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)
  · intro k hk
    exact read8_write32_ne _ _ fun j hj => by
      rw [srvBssAddr_add]; exact shm_bss_addr_ne hInv.shmMapped hk (by omega)

private theorem serverExecInv_writeResp64 {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {s : VaneState} {shmBase : BitVec 64} {off : Nat}
    (hInv : ServerExecInv P ctx s P.L.numSlots shmBase)
    (hoff : off + 8 ≤ 64) (v : BitVec 64) :
    let m' := s.cpu.mem.write64 (srvBssAddr P.L (P.L.reqBufBssOff + off)) v
    ServerMemOk P ctx m' ∧
    ShmMappedOk P m' shmBase P.L.shmLayout.totalSize ∧
    (∀ k < P.L.numSlots, m'.read64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * k)) = BitVec.ofNat 64 (4 + k)) ∧
    (∀ bOff < P.L.seg1MemSz, (bOff < P.L.reqBufBssOff + off ∨ P.L.reqBufBssOff + off + 8 ≤ bOff) →
      m'.read8 (srvBssAddr P.L bOff) = s.cpu.mem.read8 (srvBssAddr P.L bOff)) ∧
    (∀ k < P.L.shmLayout.totalSize, m'.read8 (shmBase + BitVec.ofNat 64 k) = s.cpu.mem.read8 (shmBase + BitVec.ofNat 64 k)) := by
  have hB := srvBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hw : s.cpu.mem.canWrite (srvBssAddr P.L (P.L.reqBufBssOff + off)) 8 = true := hInv.memOk.canWrite_bss (by omega)
  have hp : ∀ a, (s.cpu.mem.write64 (srvBssAddr P.L (P.L.reqBufBssOff + off)) v).perm a = s.cpu.mem.perm a :=
    fun _ => by unfold Mem.write64; simp only [write8_perm]
  have hm : ∀ a, s.cpu.mem.metaReadable a = true →
      (s.cpu.mem.write64 (srvBssAddr P.L (P.L.reqBufBssOff + off)) v).metaReadable a = true :=
    fun _ h => by
      unfold Mem.write64
      exact write8_metaReadable_true _ _ _ _ (write8_metaReadable_true _ _ _ _
        (write8_metaReadable_true _ _ _ _ (write8_metaReadable_true _ _ _ _
        (write8_metaReadable_true _ _ _ _ (write8_metaReadable_true _ _ _ _
        (write8_metaReadable_true _ _ _ _ (write8_metaReadable_true _ _ _ _ h)))))))
  refine ⟨hInv.memOk.write64 v hw, shmMappedOk_of_perm_meta hInv.shmMapped hp hm, ?_, ?_, ?_⟩
  · intro k hk; rw [← hInv.slotFdsMem k hk]; apply read64_eq_of_read8; intro b hb
    rw [srvBssAddr_add]
    exact read8_write64_ne _ _ fun j hj => by
      rw [srvBssAddr_add]; exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)
  · intro bOff hb hout
    exact read8_write64_ne _ _ fun j hj => by
      rw [srvBssAddr_add]; exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)
  · intro k hk
    exact read8_write64_ne _ _ fun j hj => by
      rw [srvBssAddr_add]; exact shm_bss_addr_ne hInv.shmMapped hk (by omega)

private theorem serverExecInv_of_mem_change {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {s s' : VaneState} {shmBase : BitVec 64}
    (hInv : ServerExecInv P ctx s P.L.numSlots shmBase)
    (hrun : s'.cpu.status = .Running)
    (hmem : ServerMemOk P ctx s'.cpu.mem)
    (hshm : ShmMappedOk P s'.cpu.mem shmBase P.L.shmLayout.totalSize)
    (hfds : ∀ k < P.L.numSlots, s'.cpu.mem.read64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * k)) = BitVec.ofNat 64 (4 + k))
    (hos : s'.cpu.os = s.cpu.os) (hdev : s'.dev = s.dev)
    (hreg : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 23#5 ∨ r = 24#5 ∨ r = 25#5 ∨ r = 28#5 →
      s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) :
    ServerExecInv P ctx s' P.L.numSlots shmBase := {
  running := hrun, memOk := hmem, shmMapped := hshm, slotFdsMem := hfds
  shmState := hdev ▸ hInv.shmState, loadedLe := hInv.loadedLe
  x19_eq := (hreg 19#5 (by simp)).trans hInv.x19_eq
  x20_eq := (hreg 20#5 (by simp)).trans hInv.x20_eq
  x21_eq := (hreg 21#5 (by simp)).trans hInv.x21_eq
  x23_eq := (hreg 23#5 (by simp)).trans hInv.x23_eq
  x24_eq := (hreg 24#5 (by simp)).trans hInv.x24_eq
  x25_eq := (hreg 25#5 (by simp)).trans hInv.x25_eq
  x28_eq := (hreg 28#5 (by simp)).trans hInv.x28_eq
  stdioClosed0 := hos ▸ hInv.stdioClosed0, stdinQueueNil := hos ▸ hInv.stdinQueueNil
  fd0 := hos ▸ hInv.fd0, fd1 := hos ▸ hInv.fd1, fd3 := hos ▸ hInv.fd3
  aneOpen := hos ▸ hInv.aneOpen, fdsFree := hos ▸ hInv.fdsFree
  aneSlots := hdev ▸ hInv.aneSlots, dmabufsNone := hdev ▸ hInv.dmabufsNone
  fencesNone := hdev ▸ hInv.fencesNone, weightsNone := hdev ▸ hInv.weightsNone
  deviceFaultNone := hdev ▸ hInv.deviceFaultNone, loadsTotalEq := hdev ▸ hInv.loadsTotalEq
}

-- ============================================================================
-- 2. Input-Frame `.bss` Slicing Helper
-- ============================================================================

theorem srv_inLayout_frame_props {chain buf srv} (P : CompiledServerPlan chain buf srv)
    {frame : Array (Surface UInt16)}
    (hSz : frame.size = P.vc.part.inputs.size)
    (hBytes : ∀ gi (hgi : gi < P.vc.part.inputs.size),
      (frame[gi]'(hSz.symm ▸ hgi)).size * 2 = (P.vc.part.inputs[gi]'hgi).bytes) :
    (surfacesToBytes frame).length = P.L.totalInputBytes ∧
    ∀ (m : Arm64.Memory),
      m.readBytes (srvBssAddr P.L P.L.inBaseBssOff) P.L.totalInputBytes = surfacesToBytes frame →
      ∀ gi (hgi : gi < P.vc.part.inputs.size),
        let p := P.inLayout[gi]'(P.inLayout_len ▸ hgi)
        m.readBytes (srvBssAddr P.L p.1) p.2 = surfaceToBytes (frame[gi]'(hSz.symm ▸ hgi)) := by
  have hLenEq : frame.toList.length = P.inLayout.length := by rw [Array.length_toList, hSz, P.inLayout_len]
  have hAtLen : ∀ k (hk : k < frame.toList.length),
      (surfaceToBytes (frame.toList[k]'hk)).length = (P.inLayout[k]'(hLenEq ▸ hk)).2 := by
    intro k hk
    have hkIn : k < P.vc.part.inputs.size := by rw [Array.length_toList] at hk; omega
    have hsp := P.inLayout_spec k hkIn
    rw [surfaceToBytes_length, Nat.mul_comm, Array.getElem_toList, hsp.1]; exact hBytes k hkIn
  obtain ⟨hTotLen, hSlice⟩ := flatMap_surfaceToBytes_props frame.toList P.inLayout hLenEq hAtLen
  refine ⟨by rw [surfacesToBytes, hTotLen, P.totalInputBytes_eq], fun m hRd gi hgi => ?_⟩
  have hsp := P.inLayout_spec gi hgi
  have hgiL : gi < frame.toList.length := by rw [Array.length_toList]; omega
  have hFit : ((P.inLayout.take gi).map Prod.snd).sum + (P.inLayout[gi]'(P.inLayout_len ▸ hgi)).2 ≤
      P.L.totalInputBytes := by
    rw [P.totalInputBytes_eq]; exact sum_take_add_getElem_le P.inLayout gi (P.inLayout_len ▸ hgi)
  dsimp only
  rw [hsp.2.2.2, ← srvBssAddr_add]
  have hsub : m.readBytes (srvBssAddr P.L P.L.inBaseBssOff + BitVec.ofNat 64 ((P.inLayout.take gi).map Prod.snd).sum)
      (P.inLayout[gi]'(P.inLayout_len ▸ hgi)).2 =
      ((m.readBytes (srvBssAddr P.L P.L.inBaseBssOff) P.L.totalInputBytes).drop
        ((P.inLayout.take gi).map Prod.snd).sum).take (P.inLayout[gi]'(P.inLayout_len ▸ hgi)).2 := by
    apply List.ext_getElem
    · rw [readBytes_len, List.length_take, List.length_drop, readBytes_len]; omega
    · intro k hk1 hk2
      have hk : k < (P.inLayout[gi]'(P.inLayout_len ▸ hgi)).2 := by rw [readBytes_len] at hk1; exact hk1
      rw [readBytes_getElem _ _ _ k hk, List.getElem_take, List.getElem_drop,
          readBytes_getElem _ _ _ _ (by omega), bv64_add_add_ofNat]
  rw [hsub, hRd]
  simpa [surfacesToBytes, Array.getElem_toList] using hSlice gi hgiL

-- ============================================================================
-- 3. Response Writers (`send_resp_20`, `build_err_resp`, `slot_done`) & Readers
-- ============================================================================

theorem srv_send_resp_20_run {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {shmBase : BitVec 64}
    {s : VaneState} {tr : List VaneEffect} {respBytes : List (BitVec 8)}
    (hInv : ServerExecInv P ctx s P.L.numSlots shmBase)
    (hGap : SrvPackedGapsZero P s.cpu.mem)
    (hPc : s.cpu.pc = pcAt 240)
    (hx15 : s.cpu.readReg64 .x15 = srvBssAddr P.L P.L.reqBufBssOff)
    (hResp : s.cpu.mem.readBytes (srvBssAddr P.L (P.L.reqBufBssOff + 32)) 20 = respBytes)
    (hcont : ∀ s',
      ServerExecInv P ctx s' P.L.numSlots shmBase →
      SrvPackedGapsZero P s'.cpu.mem →
      s'.cpu.pc = pcAt 59 →
      s'.cpu.mem = s.cpu.mem →
      s'.cpu.os.fs = s.cpu.os.fs →
      s'.dev.ane = s.dev.ane →
      (∃ ev, s'.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = respBytes ∧ stderrBytesOfTrace ev = []) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  refine ss_addImm 240 .x9 .x15 32#12 false (srvBssAddr P.L (P.L.reqBufBssOff + 32))
    hInv.running hPc hInv.memOk (by simp [hx15]; exact srvBssAddr_add P.L P.L.reqBufBssOff 32) ?_
  refine ss_movz 241 .x10 20#16 0 20#64 hInv.running rfl hInv.memOk ?_
  refine ss_movn 242 .x14 3#16 0 (-EINTR) hInv.running rfl hInv.memOk (hv := neg_eintr_eq_movn3.symm) ?_
  apply srv_with_state; intro sW hsW
  have hW_inv : ServerExecInv P ctx sW P.L.numSlots shmBase :=
    serverExecInv_of_unchanged hInv (by rw [hsW]; exact hInv.running) (by rw [hsW]; rfl) (by rw [hsW]; rfl)
      (by rw [hsW]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsW, readReg64_writeReg64_gpr])
  refine write_resp_loop_run (sW.dev.eintrBudget + 20) (written := 0) (rem := 20) (tail := respBytes)
    (Nat.le_refl _) (by omega) (by rw [hsW]; simpa using hResp) hW_inv
    (by rw [hsW]; rfl) (by rw [hsW]; simp [readReg64_writeReg64_gpr])
    (by rw [hsW]; simp [readReg64_writeReg64_gpr]) (by rw [hsW]; simp [readReg64_writeReg64_gpr]) ?_
  intro s' hInv' hPc' hMem' hFs' hAne' ⟨ev, hTr', hOut', hErr'⟩
  have hMemEq : s'.cpu.mem = s.cpu.mem := hMem'.trans (by rw [hsW]; rfl)
  exact hcont s' hInv' (hMemEq ▸ hGap) hPc' hMemEq (hFs'.trans (by rw [hsW]; rfl))
    (hAne'.trans (by rw [hsW])) ⟨ev, by rw [hTr', hsW]; rfl, hOut', hErr'⟩

theorem srv_build_err_and_send_run {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {shmBase : BitVec 64}
    {s : VaneState} {tr : List VaneEffect} {reqId : UInt64} {errCode : UInt32}
    (hInv : ServerExecInv P ctx s P.L.numSlots shmBase)
    (hGap : SrvPackedGapsZero P s.cpu.mem)
    (hPc : s.cpu.pc = pcAt 233)
    (hx11 : s.cpu.readReg64 .x11 = errCode.toBitVec.zeroExtend 64)
    (hReqId : s.cpu.mem.read64 (srvBssAddr P.L (P.L.reqBufBssOff + 8)) = reqId.toBitVec)
    (hcont : ∀ s',
      ServerExecInv P ctx s' P.L.numSlots shmBase →
      SrvPackedGapsZero P s'.cpu.mem →
      s'.cpu.pc = pcAt 59 →
      s'.cpu.os.fs = s.cpu.os.fs →
      s'.dev.ane = s.dev.ane →
      shmUnchanged s s' →
      (∃ ev, s'.cpu.os.trace = s.cpu.os.trace ++ ev ∧
        stdoutBytesOfTrace ev = encodeErrResponse reqId errCode ∧ stderrBytesOfTrace ev = []) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hB := srvBss_bounds P; have hcfg15 := srvCfg_read64_at hInv.memOk 15 (P.L.seg1Vaddr + P.L.reqBufBssOff)
  refine ss_ldr64 233 .x15 .x19 0x78#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 15)) (srvBssAddr P.L P.L.reqBufBssOff)
    hInv.running hPc hInv.memOk (by rw [hInv.x19_eq]; unfold CFG_VADDR; decide) hcfg15.2 hcfg15.1 ?_
  refine ss_movz 234 .x10 0xff#16 0 0xff#64 hInv.running rfl hInv.memOk ?_
  have hw32 : s.cpu.mem.canWrite (srvBssAddr P.L (P.L.reqBufBssOff + 32)) 4 = true := hInv.memOk.canWrite_bss (by omega)
  let m1 := s.cpu.mem.write32 (srvBssAddr P.L (P.L.reqBufBssOff + 32)) TAG_ERR.toBitVec
  rcases serverExecInv_writeResp32 hInv (off := 32) (by omega) TAG_ERR.toBitVec with ⟨hMem1, hShm1, hFds1, hBss1, hShmRd1⟩
  refine ss_str32 235 .x10 .x15 0x20#64 (srvBssAddr P.L (P.L.reqBufBssOff + 32)) TAG_ERR.toBitVec
    hInv.running rfl hInv.memOk (by simp [readReg64_writeReg64_gpr]; exact srvBssAddr_add P.L P.L.reqBufBssOff 32)
    (by simp [readReg64_writeReg64_gpr]; rfl) hw32 ?_
  apply srv_with_state; intro s236 hs236
  have h236_mem : s236.cpu.mem = m1 := by rw [hs236]; rfl
  have h236_x15 : s236.cpu.readReg64 .x15 = srvBssAddr P.L P.L.reqBufBssOff := by rw [hs236]; simp [readReg64_writeReg64_gpr]
  have h236_x11 : s236.cpu.readReg64 .x11 = errCode.toBitVec.zeroExtend 64 := by rw [hs236]; simp [readReg64_writeReg64_gpr, hx11]
  have hInv236 : ServerExecInv P ctx s236 P.L.numSlots shmBase :=
    serverExecInv_of_mem_change hInv (by rw [hs236]; exact hInv.running) (h236_mem ▸ hMem1) (h236_mem ▸ hShm1)
      (h236_mem ▸ hFds1) (by rw [hs236]; rfl) (by rw [hs236])
      (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs236, readReg64_writeReg64_gpr])
  have hw36 : s236.cpu.mem.canWrite (srvBssAddr P.L (P.L.reqBufBssOff + 36)) 4 = true := hInv236.memOk.canWrite_bss (by omega)
  let m2 := s236.cpu.mem.write32 (srvBssAddr P.L (P.L.reqBufBssOff + 36)) 0#32
  rcases serverExecInv_writeResp32 hInv236 (off := 36) (by omega) 0#32 with ⟨hMem2, hShm2, hFds2, hBss2, hShmRd2⟩
  refine ss_str32 236 .xzr .x15 0x24#64 (srvBssAddr P.L (P.L.reqBufBssOff + 36)) 0#32
    hInv236.running (by rw [hs236]; rfl) hInv236.memOk (by rw [h236_x15]; exact srvBssAddr_add P.L P.L.reqBufBssOff 36)
    (by rfl) hw36 ?_
  have hReqId2 : m2.read64 (srvBssAddr P.L (P.L.reqBufBssOff + 8)) = reqId.toBitVec := by
    rw [← hReqId]; apply read64_eq_of_read8; intro b hb
    rw [srvBssAddr_add, hBss2 _ (by omega) (Or.inl (by omega)), h236_mem, hBss1 _ (by omega) (Or.inl (by omega))]
  refine ss_ldr64 237 .x10 .x15 8#64 (srvBssAddr P.L (P.L.reqBufBssOff + 8)) reqId.toBitVec
    hInv236.running rfl hMem2 (by simp [h236_x15]; exact srvBssAddr_add P.L P.L.reqBufBssOff 8)
    (hMem2.canRead_bss (by omega)) hReqId2 ?_
  apply srv_with_state; intro s238 hs238
  have h238_mem : s238.cpu.mem = m2 := by rw [hs238]; rfl
  have hInv238 : ServerExecInv P ctx s238 P.L.numSlots shmBase :=
    serverExecInv_of_mem_change hInv236 (by rw [hs238]; exact hInv236.running) (h238_mem ▸ hMem2) (h238_mem ▸ hShm2)
      (h238_mem ▸ hFds2) (by rw [hs238]; rfl) (by rw [hs238])
      (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs238, readReg64_writeReg64_gpr])
  have hw40 : s238.cpu.mem.canWrite (srvBssAddr P.L (P.L.reqBufBssOff + 40)) 8 = true := hInv238.memOk.canWrite_bss (by omega)
  let m3 := s238.cpu.mem.write64 (srvBssAddr P.L (P.L.reqBufBssOff + 40)) reqId.toBitVec
  rcases serverExecInv_writeResp64 hInv238 (off := 40) (by omega) reqId.toBitVec with ⟨hMem3, hShm3, hFds3, hBss3, hShmRd3⟩
  refine ss_str64 238 .x10 .x15 0x28#64 (srvBssAddr P.L (P.L.reqBufBssOff + 40)) reqId.toBitVec
    hInv238.running (by rw [hs238]; rfl) hInv238.memOk
    (by rw [hs238]; simp [readReg64_writeReg64_gpr, h236_x15]; exact srvBssAddr_add P.L P.L.reqBufBssOff 40)
    (by rw [hs238]; simp [readReg64_writeReg64_gpr]) hw40 ?_
  apply srv_with_state; intro s239 hs239
  have h239_mem : s239.cpu.mem = m3 := by rw [hs239]; rfl
  have hInv239 : ServerExecInv P ctx s239 P.L.numSlots shmBase :=
    serverExecInv_of_mem_change hInv238 (by rw [hs239]; exact hInv238.running) (h239_mem ▸ hMem3) (h239_mem ▸ hShm3)
      (h239_mem ▸ hFds3) (by rw [hs239]; rfl) (by rw [hs239]) (fun _ _ => by rw [hs239]; rfl)
  have hw48 : s239.cpu.mem.canWrite (srvBssAddr P.L (P.L.reqBufBssOff + 48)) 4 = true := hInv239.memOk.canWrite_bss (by omega)
  let m4 := s239.cpu.mem.write32 (srvBssAddr P.L (P.L.reqBufBssOff + 48)) errCode.toBitVec
  rcases serverExecInv_writeResp32 hInv239 (off := 48) (by omega) errCode.toBitVec with ⟨hMem4, hShm4, hFds4, hBss4, hShmRd4⟩
  refine ss_str32 239 .x11 .x15 0x30#64 (srvBssAddr P.L (P.L.reqBufBssOff + 48)) errCode.toBitVec
    hInv239.running (by rw [hs239]; rfl) hInv239.memOk
    (by rw [hs239, hs238]; simp [readReg64_writeReg64_gpr, h236_x15]; exact srvBssAddr_add P.L P.L.reqBufBssOff 48)
    (by rw [hs239, hs238]; simp [readReg64_writeReg64_gpr, h236_x11]) hw48 ?_
  apply srv_with_state; intro s240 hs240
  have h240_mem : s240.cpu.mem = m4 := by rw [hs240]; rfl
  have h240_inv : ServerExecInv P ctx s240 P.L.numSlots shmBase :=
    serverExecInv_of_mem_change hInv239 (by rw [hs240]; exact hInv239.running) (h240_mem ▸ hMem4) (h240_mem ▸ hShm4)
      (h240_mem ▸ hFds4) (by rw [hs240]; rfl) (by rw [hs240]) (fun _ _ => by rw [hs240]; rfl)
  have h240_gap : SrvPackedGapsZero P s240.cpu.mem := by
    apply srvPackedGapsZero_writeBelowInEnd P hGap; intro off hlo hhi
    rw [h240_mem, hBss4 off hhi (Or.inr (by omega)), h239_mem, hBss3 off hhi (Or.inr (by omega)),
        h238_mem, hBss2 off hhi (Or.inr (by omega)), h236_mem, hBss1 off hhi (Or.inr (by omega))]
  have h240_resp : s240.cpu.mem.readBytes (srvBssAddr P.L (P.L.reqBufBssOff + 32)) 20 =
      encodeErrResponse reqId errCode := by
    rw [h240_mem]
    have h4 := write_resp20_readBytes s.cpu.mem (srvBssAddr P.L (P.L.reqBufBssOff + 32)) TAG_ERR errCode reqId
    simpa [m4, m3, m2, m1, h239_mem, h238_mem, h236_mem, srvBssAddr_add, encodeErrResponse, encodeVaneResponse] using h4
  refine srv_send_resp_20_run h240_inv h240_gap (by rw [hs240]; rfl)
    (by rw [hs240, hs239, hs238]; simp [readReg64_writeReg64_gpr, h236_x15]) h240_resp ?_
  intro s' hInv' hGap' hPc' hMem' hFs' hAne' ⟨ev, hTr', hOut', hErr'⟩
  have hShmUnch : shmUnchanged s s' :=
    shmUnchanged_of_readBytes hInv hInv' fun k hk => by
      rw [hMem', h240_mem, hShmRd4 k hk, h239_mem, hShmRd3 k hk, h238_mem, hShmRd2 k hk, h236_mem, hShmRd1 k hk]
  exact hcont s' hInv' hGap' hPc' (hFs'.trans (by rw [hs240, hs239, hs238, hs236]; rfl))
    (hAne'.trans (by rw [hs240, hs239, hs238, hs236]))
    hShmUnch ⟨ev, by rw [hTr', hs240, hs239, hs238, hs236]; rfl, hOut', hErr'⟩

theorem srv_build_slot_done_and_send_run {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {shmBase : BitVec 64}
    {s : VaneState} {tr : List VaneEffect} {reqId : UInt64} {shmSlotIdx : UInt32}
    (hInv : ServerExecInv P ctx s P.L.numSlots shmBase)
    (hGap : SrvPackedGapsZero P s.cpu.mem)
    (hPc : s.cpu.pc = pcAt 219)
    (hx15 : s.cpu.readReg64 .x15 = srvBssAddr P.L P.L.reqBufBssOff)
    (hx9 : s.cpu.readReg64 .x9 = shmSlotIdx.toBitVec.zeroExtend 64)
    (hReqId : s.cpu.mem.read64 (srvBssAddr P.L (P.L.reqBufBssOff + 8)) = reqId.toBitVec)
    (hcont : ∀ s',
      ServerExecInv P ctx s' P.L.numSlots shmBase →
      SrvPackedGapsZero P s'.cpu.mem →
      s'.cpu.pc = pcAt 59 →
      s'.cpu.os.fs = s.cpu.os.fs →
      s'.dev.ane = s.dev.ane →
      shmUnchanged s s' →
      (∃ ev, s'.cpu.os.trace = s.cpu.os.trace ++ ev ∧
        stdoutBytesOfTrace ev = encodeVaneResponse (.slotDone reqId shmSlotIdx) ∧ stderrBytesOfTrace ev = []) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hB := srvBss_bounds P
  refine ss_movz 219 .x10 0x81#16 0 0x81#64 hInv.running hPc hInv.memOk ?_
  have hw32 : s.cpu.mem.canWrite (srvBssAddr P.L (P.L.reqBufBssOff + 32)) 4 = true := hInv.memOk.canWrite_bss (by omega)
  let m1 := s.cpu.mem.write32 (srvBssAddr P.L (P.L.reqBufBssOff + 32)) TAG_SLOT_DONE.toBitVec
  rcases serverExecInv_writeResp32 hInv (off := 32) (by omega) TAG_SLOT_DONE.toBitVec with ⟨hMem1, hShm1, hFds1, hBss1, hShmRd1⟩
  refine ss_str32 220 .x10 .x15 0x20#64 (srvBssAddr P.L (P.L.reqBufBssOff + 32)) TAG_SLOT_DONE.toBitVec
    hInv.running rfl hInv.memOk (by simp [readReg64_writeReg64_gpr, hx15]; exact srvBssAddr_add P.L P.L.reqBufBssOff 32)
    (by simp [readReg64_writeReg64_gpr]; rfl) hw32 ?_
  apply srv_with_state; intro s221 hs221
  have h221_mem : s221.cpu.mem = m1 := by rw [hs221]; rfl
  have h221_x15 : s221.cpu.readReg64 .x15 = srvBssAddr P.L P.L.reqBufBssOff := by rw [hs221]; simp [readReg64_writeReg64_gpr, hx15]
  have h221_x9 : s221.cpu.readReg64 .x9 = shmSlotIdx.toBitVec.zeroExtend 64 := by rw [hs221]; simp [readReg64_writeReg64_gpr, hx9]
  have hInv221 : ServerExecInv P ctx s221 P.L.numSlots shmBase :=
    serverExecInv_of_mem_change hInv (by rw [hs221]; exact hInv.running) (h221_mem ▸ hMem1) (h221_mem ▸ hShm1)
      (h221_mem ▸ hFds1) (by rw [hs221]; rfl) (by rw [hs221])
      (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs221, readReg64_writeReg64_gpr])
  have hw36 : s221.cpu.mem.canWrite (srvBssAddr P.L (P.L.reqBufBssOff + 36)) 4 = true := hInv221.memOk.canWrite_bss (by omega)
  let m2 := s221.cpu.mem.write32 (srvBssAddr P.L (P.L.reqBufBssOff + 36)) 0#32
  rcases serverExecInv_writeResp32 hInv221 (off := 36) (by omega) 0#32 with ⟨hMem2, hShm2, hFds2, hBss2, hShmRd2⟩
  refine ss_str32 221 .xzr .x15 0x24#64 (srvBssAddr P.L (P.L.reqBufBssOff + 36)) 0#32
    hInv221.running (by rw [hs221]; rfl) hInv221.memOk (by rw [h221_x15]; exact srvBssAddr_add P.L P.L.reqBufBssOff 36)
    (by rfl) hw36 ?_
  have hReqId2 : m2.read64 (srvBssAddr P.L (P.L.reqBufBssOff + 8)) = reqId.toBitVec := by
    rw [← hReqId]; apply read64_eq_of_read8; intro b hb
    rw [srvBssAddr_add, hBss2 _ (by omega) (Or.inl (by omega)), h221_mem, hBss1 _ (by omega) (Or.inl (by omega))]
  refine ss_ldr64 222 .x10 .x15 8#64 (srvBssAddr P.L (P.L.reqBufBssOff + 8)) reqId.toBitVec
    hInv221.running rfl hMem2 (by simp [h221_x15]; exact srvBssAddr_add P.L P.L.reqBufBssOff 8)
    (hMem2.canRead_bss (by omega)) hReqId2 ?_
  apply srv_with_state; intro s223 hs223
  have h223_mem : s223.cpu.mem = m2 := by rw [hs223]; rfl
  have hInv223 : ServerExecInv P ctx s223 P.L.numSlots shmBase :=
    serverExecInv_of_mem_change hInv221 (by rw [hs223]; exact hInv221.running) (h223_mem ▸ hMem2) (h223_mem ▸ hShm2)
      (h223_mem ▸ hFds2) (by rw [hs223]; rfl) (by rw [hs223])
      (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs223, readReg64_writeReg64_gpr])
  have hw40 : s223.cpu.mem.canWrite (srvBssAddr P.L (P.L.reqBufBssOff + 40)) 8 = true := hInv223.memOk.canWrite_bss (by omega)
  let m3 := s223.cpu.mem.write64 (srvBssAddr P.L (P.L.reqBufBssOff + 40)) reqId.toBitVec
  rcases serverExecInv_writeResp64 hInv223 (off := 40) (by omega) reqId.toBitVec with ⟨hMem3, hShm3, hFds3, hBss3, hShmRd3⟩
  refine ss_str64 223 .x10 .x15 0x28#64 (srvBssAddr P.L (P.L.reqBufBssOff + 40)) reqId.toBitVec
    hInv223.running (by rw [hs223]; rfl) hInv223.memOk
    (by rw [hs223]; simp [readReg64_writeReg64_gpr, h221_x15]; exact srvBssAddr_add P.L P.L.reqBufBssOff 40)
    (by rw [hs223]; simp [readReg64_writeReg64_gpr]) hw40 ?_
  apply srv_with_state; intro s224 hs224
  have h224_mem : s224.cpu.mem = m3 := by rw [hs224]; rfl
  have hInv224 : ServerExecInv P ctx s224 P.L.numSlots shmBase :=
    serverExecInv_of_mem_change hInv223 (by rw [hs224]; exact hInv223.running) (h224_mem ▸ hMem3) (h224_mem ▸ hShm3)
      (h224_mem ▸ hFds3) (by rw [hs224]; rfl) (by rw [hs224]) (fun _ _ => by rw [hs224]; rfl)
  have hw48 : s224.cpu.mem.canWrite (srvBssAddr P.L (P.L.reqBufBssOff + 48)) 4 = true := hInv224.memOk.canWrite_bss (by omega)
  let m4 := s224.cpu.mem.write32 (srvBssAddr P.L (P.L.reqBufBssOff + 48)) shmSlotIdx.toBitVec
  rcases serverExecInv_writeResp32 hInv224 (off := 48) (by omega) shmSlotIdx.toBitVec with ⟨hMem4, hShm4, hFds4, hBss4, hShmRd4⟩
  refine ss_str32 224 .x9 .x15 0x30#64 (srvBssAddr P.L (P.L.reqBufBssOff + 48)) shmSlotIdx.toBitVec
    hInv224.running (by rw [hs224]; rfl) hInv224.memOk
    (by rw [hs224, hs223]; simp [readReg64_writeReg64_gpr, h221_x15]; exact srvBssAddr_add P.L P.L.reqBufBssOff 48)
    (by rw [hs224, hs223]; simp [readReg64_writeReg64_gpr, h221_x9]) hw48 ?_
  refine ss_b 225 240 0x3c#64 hInv224.running rfl hMem4 ?_
  apply srv_with_state; intro s240 hs240
  have h240_mem : s240.cpu.mem = m4 := by rw [hs240]; rfl
  have h240_inv : ServerExecInv P ctx s240 P.L.numSlots shmBase :=
    serverExecInv_of_mem_change hInv224 (by rw [hs240]; exact hInv224.running) (h240_mem ▸ hMem4) (h240_mem ▸ hShm4)
      (h240_mem ▸ hFds4) (by rw [hs240]; rfl) (by rw [hs240]) (fun _ _ => by rw [hs240]; rfl)
  have h240_gap : SrvPackedGapsZero P s240.cpu.mem := by
    apply srvPackedGapsZero_writeBelowInEnd P hGap; intro off hlo hhi
    rw [h240_mem, hBss4 off hhi (Or.inr (by omega)), h224_mem, hBss3 off hhi (Or.inr (by omega)),
        h223_mem, hBss2 off hhi (Or.inr (by omega)), h221_mem, hBss1 off hhi (Or.inr (by omega))]
  have h240_resp : s240.cpu.mem.readBytes (srvBssAddr P.L (P.L.reqBufBssOff + 32)) 20 =
      encodeVaneResponse (.slotDone reqId shmSlotIdx) := by
    rw [h240_mem]
    have h4 := write_resp20_readBytes s.cpu.mem (srvBssAddr P.L (P.L.reqBufBssOff + 32)) TAG_SLOT_DONE shmSlotIdx reqId
    simpa [m4, m3, m2, m1, h224_mem, h223_mem, h221_mem, srvBssAddr_add, encodeVaneResponse] using h4
  refine srv_send_resp_20_run h240_inv h240_gap (by rw [hs240]; rfl)
    (by rw [hs240, hs224, hs223]; simp [readReg64_writeReg64_gpr, h221_x15]) h240_resp ?_
  intro s' hInv' hGap' hPc' hMem' hFs' hAne' ⟨ev, hTr', hOut', hErr'⟩
  have hShmUnch : shmUnchanged s s' :=
    shmUnchanged_of_readBytes hInv hInv' fun k hk => by
      rw [hMem', h240_mem, hShmRd4 k hk, h224_mem, hShmRd3 k hk, h223_mem, hShmRd2 k hk, h221_mem, hShmRd1 k hk]
  exact hcont s' hInv' hGap' hPc' (hFs'.trans (by rw [hs240, hs224, hs223, hs221]; rfl))
    (hAne'.trans (by rw [hs240, hs224, hs223, hs221]))
    hShmUnch ⟨ev, by rw [hTr', hs240, hs224, hs223, hs221]; rfl, hOut', hErr'⟩

private theorem readBytes16_parts {m : Arm64.Memory} {base : BitVec 64} {hdr : VanePacketHeader}
    (hr : m.readBytes base 16 = encodePacketHeader hdr) :
    m.read32 base = hdr.tag.toBitVec ∧ m.read64 (base + 8#64) = hdr.reqId.toBitVec := by
  have ha8 : base + 4#64 + 4#64 = base + 8#64 := by rw [BitVec.add_assoc]; rfl
  have hsp : m.readBytes base 16 = (m.readBytes base 4 ++ m.readBytes (base + 4#64) 4) ++ m.readBytes (base + 8#64) 8 := by
    rw [show (16 : Nat) = 4 + 12 by decide, readBytes_append_split,
        show (12 : Nat) = 4 + 8 by decide, readBytes_append_split,
        show (BitVec.ofNat 64 4) = 4#64 from rfl, ha8, List.append_assoc]
  have htag4 : m.readBytes base 4 = encodeU32LE hdr.tag := by
    have h := congrArg (List.take 4) hr
    rw [hsp, List.append_assoc, List.take_append_of_le_length (by rw [readBytes_len]; omega),
        List.take_of_length_le (by rw [readBytes_len]; omega), encodePacketHeader, List.append_assoc,
        List.take_append_of_le_length (by rw [encodeU32LE_len]; omega),
        List.take_of_length_le (by rw [encodeU32LE_len]; omega)] at h
    exact h
  have hreq8 : m.readBytes (base + 8#64) 8 = encodeU64LE hdr.reqId := by
    have h := congrArg (List.drop 8) hr
    have h8 : (m.readBytes base 4 ++ m.readBytes (base + 4#64) 4).length = 8 := by simp [readBytes_len]
    have h8e : (encodeU32LE hdr.tag ++ encodeU32LE hdr.flags).length = 8 := by simp [encodeU32LE_len]
    rw [hsp, List.drop_append, h8, Nat.sub_self, List.drop_zero,
        show (m.readBytes base 4 ++ m.readBytes (base + 4#64) 4).drop 8 = [] by simp [List.drop_eq_nil_iff, h8],
        List.nil_append, encodePacketHeader, List.drop_append, h8e, Nat.sub_self, List.drop_zero,
        show (encodeU32LE hdr.tag ++ encodeU32LE hdr.flags).drop 8 = [] by simp [List.drop_eq_nil_iff, h8e],
        List.nil_append] at h
    exact h
  exact ⟨read32_of_encodeU32LE htag4, read64_of_encodeU64LE hreq8⟩

theorem srv_read_hdr_from_59 {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {shmBase : BitVec 64}
    {s : VaneState} {tr : List VaneEffect} {hdr : VanePacketHeader} {rest : List (BitVec 8)}
    (hInv : ServerExecInv P ctx s P.L.numSlots shmBase)
    (hGap : SrvPackedGapsZero P s.cpu.mem)
    (hPc : s.cpu.pc = pcAt 59)
    (hUnread : s.cpu.os.fs.unreadStdin = encodePacketHeader hdr ++ rest)
    (hcont : ∀ s81,
      ServerExecInv P ctx s81 P.L.numSlots shmBase →
      SrvPackedGapsZero P s81.cpu.mem →
      s81.cpu.pc = pcAt 81 →
      s81.cpu.readReg64 .x15 = srvBssAddr P.L P.L.reqBufBssOff →
      s81.cpu.mem.read32 (srvBssAddr P.L P.L.reqBufBssOff) = hdr.tag.toBitVec →
      s81.cpu.mem.read64 (srvBssAddr P.L (P.L.reqBufBssOff + 8)) = hdr.reqId.toBitVec →
      s81.cpu.os.fs.stdin.drop s81.cpu.os.fs.stdinPos = rest →
      s81.dev.ane = s.dev.ane →
      shmUnchanged s s81 →
      (∃ ev, s81.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
      VaneServerStepReachesTrace target done s81 tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hB := srvBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hDrop : s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = encodePacketHeader hdr ++ rest := by
    rw [← unreadStdin_eq_drop hInv.stdinQueueNil, hUnread]
  have hcfg15 := srvCfg_read64_at hInv.memOk 15 (P.L.seg1Vaddr + P.L.reqBufBssOff)
  refine ss_ldr64 59 .x15 .x19 0x78#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 15)) (srvBssAddr P.L P.L.reqBufBssOff)
    hInv.running hPc hInv.memOk (by rw [hInv.x19_eq]; unfold CFG_VADDR; decide) hcfg15.2 hcfg15.1 ?_
  refine ss_movReg 60 .x9 .x15 (srvBssAddr P.L P.L.reqBufBssOff) hInv.running rfl hInv.memOk (by simp [readReg64_writeReg64_gpr]) ?_
  refine ss_movz 61 .x10 16#16 0 16#64 hInv.running rfl hInv.memOk ?_
  refine ss_movz 62 .x11 0#16 0 0#64 hInv.running rfl hInv.memOk ?_
  refine ss_movn 63 .x14 3#16 0 (-EINTR) hInv.running rfl hInv.memOk (hv := neg_eintr_eq_movn3.symm) ?_
  apply srv_with_state; intro sPre hsPre
  have hPre_inv : ServerExecInv P ctx sPre P.L.numSlots shmBase :=
    serverExecInv_of_unchanged hInv (by rw [hsPre]; exact hInv.running) (by rw [hsPre]; rfl) (by rw [hsPre]; rfl)
      (by rw [hsPre]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsPre, readReg64_writeReg64_gpr])
  refine read_hdr_loop_full (sPre.dev.eintrBudget + 16) (got := 0) (rem := 16)
    (chunk := encodePacketHeader hdr) (rest := rest)
    (Nat.le_refl _) (by omega) (encodePacketHeader_len hdr) hPre_inv (by rw [hsPre]; rfl)
    (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; exact hDrop) ?_
  intro s81 hInv81 hPc81 hx15_81 hRb81 hPres81 hDrop81 hAne81 ⟨ev, hTr81, hOut81, hErr81⟩
  have hRb0 : s81.cpu.mem.readBytes (srvBssAddr P.L P.L.reqBufBssOff) 16 = encodePacketHeader hdr := by
    simpa [Nat.add_zero] using hRb81
  obtain ⟨hTag, hReqId⟩ := readBytes16_parts hRb0
  rw [srvBssAddr_add] at hReqId
  have hGap81 : SrvPackedGapsZero P s81.cpu.mem := by
    apply srvPackedGapsZero_writeBelowInEnd P hGap; intro off hlo hhi
    have h1 := hPres81 (srvBssAddr P.L off) (fun k hk => bss_addr_ne_of_disjoint (by omega) (by omega) (by omega))
    rw [h1, hsPre]; rfl
  have hShm81 : shmUnchanged s s81 :=
    shmUnchanged_of_readBytes hInv hInv81 fun k hk => by
      have h1 := hPres81 (shmBase + BitVec.ofNat 64 k) (fun j hj => shm_bss_addr_ne hInv.shmMapped hk (by omega))
      rw [h1, hsPre]; rfl
  exact hcont s81 hInv81 hGap81 hPc81 hx15_81 hTag hReqId hDrop81
    (hAne81.trans (by rw [hsPre])) hShm81 ⟨ev, by rw [hTr81, hsPre]; rfl, hOut81, hErr81⟩

theorem srv_read_payload_from_81 {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {shmBase : BitVec 64}
    {s81 : VaneState} {tr : List VaneEffect} {reqId : UInt64} {shmSlotIdx : UInt32} {trailing : List (BitVec 8)}
    (hInv : ServerExecInv P ctx s81 P.L.numSlots shmBase)
    (hGap : SrvPackedGapsZero P s81.cpu.mem)
    (hPc : s81.cpu.pc = pcAt 81)
    (hx15 : s81.cpu.readReg64 .x15 = srvBssAddr P.L P.L.reqBufBssOff)
    (hTag : s81.cpu.mem.read32 (srvBssAddr P.L P.L.reqBufBssOff) = TAG_RUN_SLOT.toBitVec)
    (hReqId : s81.cpu.mem.read64 (srvBssAddr P.L (P.L.reqBufBssOff + 8)) = reqId.toBitVec)
    (hDrop : s81.cpu.os.fs.stdin.drop s81.cpu.os.fs.stdinPos = encodeU32LE shmSlotIdx ++ trailing)
    (hcont : ∀ s100,
      ServerExecInv P ctx s100 P.L.numSlots shmBase →
      SrvPackedGapsZero P s100.cpu.mem →
      s100.cpu.pc = pcAt 100 →
      s100.cpu.readReg64 .x15 = srvBssAddr P.L P.L.reqBufBssOff →
      s100.cpu.mem.read64 (srvBssAddr P.L (P.L.reqBufBssOff + 8)) = reqId.toBitVec →
      s100.cpu.mem.read32 (srvBssAddr P.L (P.L.reqBufBssOff + 16)) = shmSlotIdx.toBitVec →
      s100.cpu.os.fs.stdin.drop s100.cpu.os.fs.stdinPos = trailing →
      s100.dev.ane = s81.dev.ane →
      shmUnchanged s81 s100 →
      (∃ ev, s100.cpu.os.trace = s81.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
      VaneServerStepReachesTrace target done s100 tr) :
    VaneServerStepReachesTrace target done s81 tr := by
  have hB := srvBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  refine ss_ldr32 81 .x9 .x15 0#64 (srvBssAddr P.L P.L.reqBufBssOff) 1#32
    hInv.running hPc hInv.memOk (by rw [hx15, BitVec.add_zero]) (hInv.memOk.canRead_bss (by omega))
    (by simpa [TAG_RUN_SLOT] using hTag) ?_
  refine ss_cmpImm 82 .x9 1#12 false hInv.running rfl hInv.memOk ?_
  refine ss_bCond_false 83 .NE 0x254#64 hInv.running rfl hInv.memOk
    (by simp [readReg64_writeReg64_gpr]; decide) ?_
  refine ss_addImm 84 .x9 .x15 16#12 false (srvBssAddr P.L (P.L.reqBufBssOff + 16)) hInv.running rfl hInv.memOk
    (by simp [readReg64_writeReg64_gpr, hx15]; exact srvBssAddr_add P.L P.L.reqBufBssOff 16) ?_
  refine ss_movz 85 .x10 4#16 0 4#64 hInv.running rfl hInv.memOk ?_
  refine ss_movn 86 .x14 3#16 0 (-EINTR) hInv.running rfl hInv.memOk (hv := neg_eintr_eq_movn3.symm) ?_
  apply srv_with_state; intro s87 hs87
  have h87_inv : ServerExecInv P ctx s87 P.L.numSlots shmBase :=
    serverExecInv_of_unchanged hInv (by rw [hs87]; exact hInv.running) (by rw [hs87]; rfl) (by rw [hs87]; rfl)
      (by rw [hs87]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs87, readReg64_writeReg64_gpr])
  refine read_payload_loop_full (s87.dev.eintrBudget + 4) (got := 0) (rem := 4)
    (chunk := encodeU32LE shmSlotIdx) (rest := trailing)
    (Nat.le_refl _) (by omega) (encodeU32LE_len shmSlotIdx) h87_inv (by rw [hs87]; rfl)
    (by rw [hs87]; simp [readReg64_writeReg64_gpr, hx15])
    (by rw [hs87]; simp [readReg64_writeReg64_gpr])
    (by rw [hs87]; simp [readReg64_writeReg64_gpr])
    (by rw [hs87]; simp [readReg64_writeReg64_gpr])
    (by rw [hs87]; exact hDrop) ?_
  intro s100 hInv100 hPc100 hx15_100 hRb100 hPres100 hDrop100 hAne100 ⟨ev, hTr100, hOut100, hErr100⟩
  have hSlot32 : s100.cpu.mem.read32 (srvBssAddr P.L (P.L.reqBufBssOff + 16)) = shmSlotIdx.toBitVec :=
    read32_of_encodeU32LE (by simpa [Nat.add_zero] using hRb100)
  have hReqId100 : s100.cpu.mem.read64 (srvBssAddr P.L (P.L.reqBufBssOff + 8)) = reqId.toBitVec := by
    rw [← hReqId]; apply read64_eq_of_read8; intro b hb
    rw [srvBssAddr_add]
    have h1 := hPres100 (srvBssAddr P.L (P.L.reqBufBssOff + 8 + b)) (fun k hk => bss_addr_ne_of_disjoint (by omega) (by omega) (by omega))
    rw [h1, hs87]; rfl
  have hGap100 : SrvPackedGapsZero P s100.cpu.mem := by
    apply srvPackedGapsZero_writeBelowInEnd P hGap; intro off hlo hhi
    have h1 := hPres100 (srvBssAddr P.L off) (fun k hk => bss_addr_ne_of_disjoint (by omega) (by omega) (by omega))
    rw [h1, hs87]; rfl
  have hShm100 : shmUnchanged s81 s100 :=
    shmUnchanged_of_readBytes hInv hInv100 fun k hk => by
      have h1 := hPres100 (shmBase + BitVec.ofNat 64 k) (fun j hj => shm_bss_addr_ne hInv.shmMapped hk (by omega))
      rw [h1, hs87]; rfl
  exact hcont s100 hInv100 hGap100 hPc100 hx15_100 hReqId100 hSlot32 hDrop100
    (hAne100.trans (by rw [hs87])) hShm100 ⟨ev, by rw [hTr100, hs87]; rfl, hOut100, hErr100⟩

end Vane.Proofs.Elf.ServerResp
