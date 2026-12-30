module

import all Vane.Proofs.Elf.Core.VaneSep.RA
import all Vane.Proofs.Elf.Core.VaneSep.Model
import Vane.Proofs.Elf.Core.StepRules

/-!
# Vane Separation-Logic Adequacy & Spatial Write Frame Rules (`Vane.Proofs.Elf.Core.VaneSep.Frame`)

Adequacy readouts, concrete state entry constructors, and spatial write frame rules
(`holds_writeBytes_frame`, `holds_write64_frame`, `holds_write32_frame`, `holds_write16_frame`,
`holds_writeBytes_rawUninit_frame`, `holds_write64_rawUninit_frame`) over `Arm64.Memory`
and `VaneState` — with zero `bv_addr` calls.
-/

namespace Vane.Proofs.Elf.Core.VaneSep

open AsmCore
open Arm64
open Vane.Spec
open Vane.Spec.VaneMachine
open Vane.Spec.Drivers.AneH17
open Vane.Proofs.Elf.StepRules
open AtomSep
open AtomSep.IPM

-- ============================================================================
-- 1. Pointwise Memory & Little-Endian Byte Helpers (Zero `bv_addr`)
-- ============================================================================

private theorem bv64_add_const_one (dst : BitVec 64) (c : Nat) :
    dst + BitVec.ofNat 64 c + 1#64 = dst + BitVec.ofNat 64 (c + 1) := by
  rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]

private theorem readBytes_eq_of_pointwise {m : Arm64.Memory} {addr : BitVec 64} {bs : List (BitVec 8)}
    (h : ∀ i (hi : i < bs.length), m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    m.readBytes addr bs.length = bs := by
  induction bs generalizing addr with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.length_cons, Mem.readBytes]
    have h0 : m.read8 addr = b := by
      have := h 0 (Nat.zero_lt_succ _)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      exact this
    rw [h0]
    congr 1
    apply ih
    intro i hi
    have hstep := h (i + 1) (Nat.succ_lt_succ hi)
    rw [bv64_add_one_add_ofNat]; exact hstep

private theorem canRead_of_pointwise {m : Arm64.Memory} {addr : BitVec 64} {n : Nat}
    (h : ∀ i < n, m.canRead (addr + BitVec.ofNat 64 i) 1 = true) :
    m.canRead addr n = true := by
  induction n generalizing addr with
  | zero => rfl
  | succ k ih =>
    have h0 := h 0 (Nat.zero_lt_succ _)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
    have hrest := ih (addr := addr + 1#64) fun i hi => by
      have h1 := h (i + 1) (Nat.succ_lt_succ hi)
      rwa [bv64_add_one_add_ofNat]
    unfold Mem.canRead at h0 hrest ⊢
    simp only [Mem.allPerm, Mem.allMetaReadable, Bool.and_true, Bool.and_eq_true] at h0 hrest ⊢
    exact ⟨⟨h0.1, hrest.1⟩, ⟨h0.2, hrest.2⟩⟩

private theorem canWrite_of_pointwise {m : Arm64.Memory} {addr : BitVec 64} {n : Nat}
    (h : ∀ i < n, m.canWrite (addr + BitVec.ofNat 64 i) 1 = true) :
    m.canWrite addr n = true := by
  induction n generalizing addr with
  | zero => rfl
  | succ k ih =>
    have h0 := h 0 (Nat.zero_lt_succ _)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
    have hrest := ih (addr := addr + 1#64) fun i hi => by
      have h1 := h (i + 1) (Nat.succ_lt_succ hi)
      rwa [bv64_add_one_add_ofNat]
    unfold Mem.canWrite Mem.allPerm at h0
    simp only [Mem.allPerm, Bool.and_true, Bool.and_eq_true] at h0
    unfold Mem.canWrite Mem.allPerm
    simp only [Bool.and_eq_true]
    exact ⟨h0, hrest⟩

private theorem readBytes_getElem_eq_read8 (m : Arm64.Memory) (addr : BitVec 64) (n : Nat) :
    ∀ i (hi : i < (m.readBytes addr n).length),
      (m.readBytes addr n)[i]'hi = m.read8 (addr + BitVec.ofNat 64 i) := by
  induction n generalizing addr with
  | zero => intro i hi; rw [readBytes_len] at hi; exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    intro i hi
    cases i with
    | zero =>
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
    | succ i' =>
      simp only [Mem.readBytes, List.getElem_cons_succ]
      rw [ih (addr + 1#64) i' (by rw [readBytes_len] at hi ⊢; omega), bv64_add_one_add_ofNat]

private theorem canRead_at_1 {m : Arm64.Memory} {addr : BitVec 64} {n i : Nat}
    (hr : m.canRead addr n = true) (hi : i < n) :
    m.canRead (addr + BitVec.ofNat 64 i) 1 = true := by
  induction n generalizing addr i with
  | zero => omega
  | succ k ih =>
    unfold Mem.canRead Mem.allPerm Mem.allMetaReadable at hr
    simp only [Bool.and_eq_true] at hr
    cases i with
    | zero =>
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      unfold Mem.canRead Mem.allPerm Mem.allMetaReadable
      simp only [Mem.allPerm, Mem.allMetaReadable, Bool.and_true, Bool.and_eq_true]
      exact ⟨hr.1.1, hr.2.1⟩
    | succ i' =>
      rw [← bv64_add_one_add_ofNat]
      exact ih (by unfold Mem.canRead; simp only [Bool.and_eq_true]; exact ⟨hr.1.2, hr.2.2⟩) (by omega)

private theorem canWrite_at_1 {m : Arm64.Memory} {addr : BitVec 64} {n i : Nat}
    (hw : m.canWrite addr n = true) (hi : i < n) :
    m.canWrite (addr + BitVec.ofNat 64 i) 1 = true := by
  induction n generalizing addr i with
  | zero => omega
  | succ k ih =>
    unfold Mem.canWrite Mem.allPerm at hw
    simp only [Bool.and_eq_true] at hw
    cases i with
    | zero =>
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      unfold Mem.canWrite Mem.allPerm
      simp only [Mem.allPerm, Bool.and_true, Bool.and_eq_true]
      exact hw.1
    | succ i' =>
      rw [← bv64_add_one_add_ofNat]
      exact ih hw.2 (by omega)

-- ============================================================================
-- 2. Adequacy Readouts (`holds_*`)
-- ============================================================================

private theorem holds_same_mem_dev {P : VaneSepProp} {s s' : VaneState}
    (h : P.holds s) (hmem : s'.cpu.mem = s.cpu.mem) (hdev : s'.dev = s.dev) :
    P.holds s' := by
  rcases h with ⟨r, hp, hv, hcm, hdv⟩
  exact ⟨r, hp, hv, fun a => hmem ▸ hcm a, fun d hd => hdev.trans (hdv d hd)⟩

private theorem holds_rawPtsTo_read8_at {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {R : VaneSepProp} {s : VaneState}
    (h : (IpmLogic.sepConj (rawPtsTo addr dq bs) R).holds s) :
    ∀ i (hi : i < bs.length),
      s.cpu.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi ∧
      s.cpu.mem.canRead (addr + BitVec.ofNat 64 i) 1 = true := by
  change (VaneSepProp.sepConj (rawPtsTo addr dq bs) R).holds s at h
  rcases h with ⟨r, ⟨_, r1, r2, rfl, ⟨_, hlen, f, rfl⟩, _⟩, hsat⟩
  intro i hi
  have hcell := cellSatisfiesMem_op_l (cellSatisfiesMem_op_l (hsat.2.1 (addr + BitVec.ofNat 64 i)))
  have hoff : ((addr + BitVec.ofNat 64 i) - addr).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
  simp only [mkPtsToRes, hoff, hi, ↓reduceDIte] at hcell
  cases dq <;> simp only [DfracExt.ofDfrac, cellSatisfiesMem] at hcell
  · exact ⟨hcell.1, hcell.2.1⟩
  · exact ⟨hcell.1, hcell.2 trivial⟩

private theorem holds_rawPtsTo_readBytes {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {R : VaneSepProp} {s : VaneState}
    (h : (IpmLogic.sepConj (rawPtsTo addr dq bs) R).holds s) :
    s.cpu.mem.readBytes addr bs.length = bs ∧ s.cpu.mem.canRead addr bs.length = true :=
  have hpt := holds_rawPtsTo_read8_at h
  ⟨readBytes_eq_of_pointwise fun i hi => (hpt i hi).1,
   canRead_of_pointwise fun i hi => (hpt i hi).2⟩

private theorem holds_ptsTo_readBytes {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {R : VaneSepProp} {s : VaneState}
    (h : (IpmLogic.sepConj (IpmLogic.ptsTo addr dq bs) R).holds s) :
    s.cpu.mem.readBytes addr bs.length = bs ∧ s.cpu.mem.canRead addr bs.length = true :=
  holds_rawPtsTo_readBytes (holds_entails h
    (IpmLogic.sepConj_mono_left R (rawPtsTo_of_ptsTo addr dq bs)))

private theorem holds_ptsTo_read8_at {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {R : VaneSepProp} {s : VaneState}
    (h : (IpmLogic.sepConj (IpmLogic.ptsTo addr dq bs) R).holds s) :
    ∀ i (hi : i < bs.length), s.cpu.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi := fun i hi =>
  (holds_rawPtsTo_read8_at (holds_entails h
    (IpmLogic.sepConj_mono_left R (rawPtsTo_of_ptsTo addr dq bs))) i hi).1

private theorem holds_ptsTo_canWrite {addr : BitVec 64} {bs : List (BitVec 8)}
    {R : VaneSepProp} {s : VaneState}
    (h : (IpmLogic.sepConj (IpmLogic.ptsTo addr .full bs) R).holds s) :
    s.cpu.mem.canWrite addr bs.length = true := by
  change (VaneSepProp.sepConj (VaneSepProp.ptsTo addr .full bs) R).holds s at h
  rcases h with ⟨r, ⟨_, r1, r2, rfl, ⟨_, hlen, _, f, rfl⟩, _⟩, hsat⟩
  apply canWrite_of_pointwise
  intro i hi
  have hcell := cellSatisfiesMem_op_l (cellSatisfiesMem_op_l (hsat.2.1 (addr + BitVec.ofNat 64 i)))
  have hoff : ((addr + BitVec.ofNat 64 i) - addr).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
  simp only [mkPtsToRes, hoff, hi, ↓reduceDIte, DfracExt.ofDfrac, cellSatisfiesMem] at hcell
  exact hcell.2.2

private theorem holds_rawUninit_canWrite {addr : BitVec 64} {n : Nat}
    {R : VaneSepProp} {s : VaneState}
    (h : (IpmLogic.sepConj (rawUninit addr n) R).holds s) :
    s.cpu.mem.canWrite addr n = true := by
  change (VaneSepProp.sepConj (rawUninit addr n) R).holds s at h
  rcases h with ⟨r, ⟨_, r1, r2, rfl, ⟨_, hlen, f, rfl⟩, _⟩, hsat⟩
  apply canWrite_of_pointwise
  intro i hi
  have hcell := cellSatisfiesMem_op_l (cellSatisfiesMem_op_l (hsat.2.1 (addr + BitVec.ofNat 64 i)))
  have hoff : ((addr + BitVec.ofNat 64 i) - addr).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
  simp only [mkPtsToUninitRes, hoff, hi, ↓reduceIte, cellSatisfiesMem] at hcell
  exact hcell

private theorem holds_rawObs_read8_at {addr : BitVec 64} {bs : List (BitVec 8)}
    {R : VaneSepProp} {s : VaneState}
    (h : (IpmLogic.sepConj (rawObs addr bs) R).holds s) :
    ∀ i (hi : i < bs.length), s.cpu.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi := by
  change (VaneSepProp.sepConj (rawObs addr bs) R).holds s at h
  rcases h with ⟨r, ⟨_, r1, r2, rfl, ⟨_, hlen, f, rfl⟩, _⟩, hsat⟩
  intro i hi
  have hcell := cellSatisfiesMem_op_l (cellSatisfiesMem_op_l (hsat.2.1 (addr + BitVec.ofNat 64 i)))
  have hoff : ((addr + BitVec.ofNat 64 i) - addr).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
  simp only [mkObsBytesRes, hoff, hi, ↓reduceDIte, cellSatisfiesMem] at hcell
  exact hcell.1

private theorem holds_obsOutside {dst : BitVec 64} {n : Nat} {m0 : Arm64.Memory}
    {R : VaneSepProp} {s : VaneState}
    (h : (IpmLogic.sepConj (obsOutside dst n m0) R).holds s) :
    ∀ a : BitVec 64, (∀ j < n, a ≠ dst + BitVec.ofNat 64 j) → s.cpu.mem.read8 a = m0.read8 a := by
  change (VaneSepProp.sepConj (obsOutside dst n m0) R).holds s at h
  rcases h with ⟨r, ⟨_, r1, r2, rfl, ⟨_, f, rfl⟩, _⟩, hsat⟩
  intro a ha
  have hnot : ¬ ((a - dst).toNat < n) := fun hlt =>
    ha (a - dst).toNat hlt (bv64_add_ofNat_sub_self a dst).symm
  have hcell := cellSatisfiesMem_op_l (cellSatisfiesMem_op_l (hsat.2.1 a))
  simp only [mkObsOutsideRes, hnot, ↓reduceIte, cellSatisfiesMem] at hcell
  exact hcell.1

private theorem holds_devOwn {d : VaneDeviceState} {R : VaneSepProp} {s : VaneState}
    (h : (IpmLogic.sepConj (devOwn d) R).holds s) : s.dev = d := by
  change (VaneSepProp.sepConj (devOwn d) R).holds s at h
  rcases h with ⟨r, ⟨hv, r1, r2, rfl, ⟨_, hd1⟩, _⟩, hsat⟩
  apply hsat.2.2 d
  have hvd := hv.2
  simp only [VaneRes.op, hd1] at hvd ⊢
  cases hr2 : r2.dev with
  | none => rfl
  | some _ => rw [hr2] at hvd; exact absurd rfl hvd

-- ============================================================================
-- 3. Concrete Entry Constructors into `VaneSepProp.holds`
-- ============================================================================

private theorem holds_rawUninit_with_obsOutside {s : VaneState} {dst : BitVec 64} {n : Nat}
    (hn : n ≤ 2 ^ 64) (hw : s.cpu.mem.canWrite dst n = true) :
    (IpmLogic.sepConj (rawUninit dst n)
      (IpmLogic.sepConj (obsOutside dst n s.cpu.mem) (devOwn s.dev))).holds s := by
  let r1 := mkPtsToUninitRes dst n
  let r2 := mkObsOutsideRes dst n s.cpu.mem
  let rDev : VaneRes := ⟨fun _ => .empty, some (some s.dev)⟩
  have hv2d : (r2.op rDev).valid := by
    refine ⟨fun a => ?_, by intro h; cases h⟩
    dsimp only [r2, rDev, VaneRes.op, mkObsOutsideRes]
    by_cases hlt : (a - dst).toNat < n
    · simp only [hlt, ↓reduceIte, ByteCell.op, ByteCell.valid]
    · simp only [hlt, ↓reduceIte, ByteCell.op, ByteCell.valid, DfracExt.valid]
  have hv : (r1.op (r2.op rDev)).valid := by
    refine ⟨fun a => ?_, by intro h; cases h⟩
    dsimp only [r1, r2, rDev, VaneRes.op, mkPtsToUninitRes, mkObsOutsideRes]
    by_cases hlt : (a - dst).toNat < n
    · simp only [hlt, ↓reduceIte, ByteCell.op, ByteCell.valid]
    · simp only [hlt, ↓reduceIte, ByteCell.op, ByteCell.valid, DfracExt.valid]
  have hsat : resSatisfiesState (r1.op (r2.op rDev)) s := by
    refine ⟨hv, fun a => ?_, fun d hd => by
      dsimp only [r1, r2, rDev, VaneRes.op, mkPtsToUninitRes, mkObsOutsideRes, devExclOp] at hd
      cases hd; rfl⟩
    dsimp only [r1, r2, rDev, VaneRes.op, mkPtsToUninitRes, mkObsOutsideRes]
    by_cases hlt : (a - dst).toNat < n
    · simp only [hlt, ↓reduceIte, ByteCell.op, cellSatisfiesMem]
      rw [← bv64_add_ofNat_sub_self a dst]
      exact canWrite_at_1 hw hlt
    · simp only [hlt, ↓reduceIte, ByteCell.op, cellSatisfiesMem]
      exact ⟨trivial, fun hf => by cases hf⟩
  exact ⟨r1.op (r2.op rDev),
    ⟨hv, r1, r2.op rDev, rfl,
      ⟨VaneRes.valid_op_l hv, hn, VaneRes.unit, (VaneRes.op_unit_r r1).symm⟩,
      ⟨hv2d, r2, rDev, rfl,
        ⟨VaneRes.valid_op_l hv2d, VaneRes.unit, (VaneRes.op_unit_r r2).symm⟩,
        ⟨VaneRes.valid_op_r hv2d, rfl⟩⟩⟩,
    hsat⟩

private theorem holds_rawCopy_with_obsOutside {s : VaneState} {dst src : BitVec 64} {n : Nat}
    (hn : n ≤ 2 ^ 64)
    (hw : s.cpu.mem.canWrite dst n = true)
    (hr : s.cpu.mem.canRead src n = true)
    (hdisj : ∀ i < n, ∀ j < n, dst + BitVec.ofNat 64 i ≠ src + BitVec.ofNat 64 j) :
    (IpmLogic.sepConj (rawUninit dst n)
      (IpmLogic.sepConj (rawPtsTo src .discarded (s.cpu.mem.readBytes src n))
        (IpmLogic.sepConj (obsOutside dst n s.cpu.mem) (devOwn s.dev)))).holds s := by
  let srcBs := s.cpu.mem.readBytes src n
  have hsrcLen : srcBs.length = n := readBytes_len s.cpu.mem src n
  let r1 := mkPtsToUninitRes dst n
  let r2 := mkPtsToRes src .discarded srcBs
  let r3 := mkObsOutsideRes dst n s.cpu.mem
  let rDev : VaneRes := ⟨fun _ => .empty, some (some s.dev)⟩
  have hdisjOff : ∀ a : BitVec 64, (a - dst).toNat < n → ¬ ((a - src).toNat < n) := fun a hd hs =>
    hdisj (a - dst).toNat hd (a - src).toNat hs
      ((bv64_add_ofNat_sub_self a dst).trans (bv64_add_ofNat_sub_self a src).symm)
  have hbyteSrc : ∀ a : BitVec 64, (hs : (a - src).toNat < srcBs.length) →
      srcBs[(a - src).toNat]'hs = s.cpu.mem.read8 a := fun a hs => by
    rw [readBytes_getElem_eq_read8 s.cpu.mem src n (a - src).toNat hs, bv64_add_ofNat_sub_self]
  have hv3d : (r3.op rDev).valid := by
    refine ⟨fun a => ?_, by intro h; cases h⟩
    dsimp only [r3, rDev, VaneRes.op, mkObsOutsideRes]
    by_cases hlt : (a - dst).toNat < n
    · simp only [hlt, ↓reduceIte, ByteCell.op, ByteCell.valid]
    · simp only [hlt, ↓reduceIte, ByteCell.op, ByteCell.valid, DfracExt.valid]
  have hv23d : (r2.op (r3.op rDev)).valid := by
    refine ⟨fun a => ?_, by intro h; cases h⟩
    dsimp only [r2, r3, rDev, VaneRes.op, mkPtsToRes, mkObsOutsideRes, DfracExt.ofDfrac]
    by_cases hltD : (a - dst).toNat < n
    · by_cases hs : (a - src).toNat < srcBs.length
      · simp only [hltD, hs, ↓reduceIte, ↓reduceDIte, ByteCell.op, ByteCell.valid, DfracExt.valid]
      · simp only [hltD, hs, ↓reduceIte, ↓reduceDIte, ByteCell.op, ByteCell.valid]
    · by_cases hs : (a - src).toNat < srcBs.length
      · simp only [hltD, hs, ↓reduceIte, ↓reduceDIte, ByteCell.op, hbyteSrc a hs, ByteCell.valid, DfracExt.op, DfracExt.valid]
      · simp only [hltD, hs, ↓reduceIte, ↓reduceDIte, ByteCell.op, ByteCell.valid, DfracExt.valid]
  have hv : (r1.op (r2.op (r3.op rDev))).valid := by
    refine ⟨fun a => ?_, by intro h; cases h⟩
    dsimp only [r1, r2, r3, rDev, VaneRes.op, mkPtsToUninitRes, mkPtsToRes, mkObsOutsideRes, DfracExt.ofDfrac]
    by_cases hltD : (a - dst).toNat < n
    · have hnotS : ¬ ((a - src).toNat < srcBs.length) := by rw [hsrcLen]; exact hdisjOff a hltD
      simp only [hltD, hnotS, ↓reduceIte, ↓reduceDIte, ByteCell.op, ByteCell.valid]
    · simp only [hltD, ↓reduceIte, ByteCell.op_empty_l]
      have := hv23d.1 a
      dsimp only [r2, r3, rDev, VaneRes.op, mkPtsToRes, mkObsOutsideRes, DfracExt.ofDfrac] at this
      simp only [hltD, ↓reduceIte] at this
      exact this
  have hsat : resSatisfiesState (r1.op (r2.op (r3.op rDev))) s := by
    refine ⟨hv, fun a => ?_, fun d hd => by
      dsimp only [r1, r2, r3, rDev, VaneRes.op, mkPtsToUninitRes, mkPtsToRes, mkObsOutsideRes, devExclOp] at hd
      cases hd; rfl⟩
    dsimp only [r1, r2, r3, rDev, VaneRes.op, mkPtsToUninitRes, mkPtsToRes, mkObsOutsideRes, DfracExt.ofDfrac]
    by_cases hltD : (a - dst).toNat < n
    · have hnotS : ¬ ((a - src).toNat < srcBs.length) := by rw [hsrcLen]; exact hdisjOff a hltD
      simp only [hltD, hnotS, ↓reduceIte, ↓reduceDIte, ByteCell.op, cellSatisfiesMem]
      rw [← bv64_add_ofNat_sub_self a dst]
      exact canWrite_at_1 hw hltD
    · by_cases hs : (a - src).toNat < srcBs.length
      · simp only [hltD, hs, ↓reduceIte, ↓reduceDIte, ByteCell.op, hbyteSrc a hs, DfracExt.op, cellSatisfiesMem]
        refine ⟨trivial, fun _ => ?_⟩
        rw [← bv64_add_ofNat_sub_self a src]
        exact canRead_at_1 hr (hsrcLen ▸ hs)
      · simp only [hltD, hs, ↓reduceIte, ↓reduceDIte, ByteCell.op, cellSatisfiesMem]
        exact ⟨trivial, fun hf => by cases hf⟩
  exact ⟨r1.op (r2.op (r3.op rDev)),
    ⟨hv, r1, r2.op (r3.op rDev), rfl,
      ⟨VaneRes.valid_op_l hv, hn, VaneRes.unit, (VaneRes.op_unit_r r1).symm⟩,
      ⟨hv23d, r2, r3.op rDev, rfl,
        ⟨VaneRes.valid_op_l hv23d, by rw [hsrcLen]; exact hn, VaneRes.unit, (VaneRes.op_unit_r r2).symm⟩,
        ⟨hv3d, r3, rDev, rfl,
          ⟨VaneRes.valid_op_l hv3d, VaneRes.unit, (VaneRes.op_unit_r r3).symm⟩,
          ⟨VaneRes.valid_op_r hv3d, rfl⟩⟩⟩⟩,
    hsat⟩

/-- Lift two disjoint readable+writable user-VA buffers plus `devOwn s.dev` into `VaneSepProp.holds`. -/
private theorem holds_two_ptsTo_dev {s : VaneState}
    {a1 a2 : BitVec 64} {n1 n2 : Nat}
    (hva1 : a1.toNat + n1 ≤ USER_VA_LIMIT)
    (hva2 : a2.toNat + n2 ≤ USER_VA_LIMIT)
    (hr1 : s.cpu.mem.canRead a1 n1 = true) (hw1 : s.cpu.mem.canWrite a1 n1 = true)
    (hr2 : s.cpu.mem.canRead a2 n2 = true) (hw2 : s.cpu.mem.canWrite a2 n2 = true)
    (hdisj : a1.toNat + n1 ≤ a2.toNat ∨ a2.toNat + n2 ≤ a1.toNat) :
    (IpmLogic.sepConj (IpmLogic.ptsTo a1 .full (s.cpu.mem.readBytes a1 n1))
      (IpmLogic.sepConj (IpmLogic.ptsTo a2 .full (s.cpu.mem.readBytes a2 n2))
        (devOwn s.dev))).holds s := by
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  let bs1 := s.cpu.mem.readBytes a1 n1
  let bs2 := s.cpu.mem.readBytes a2 n2
  have hlen1 : bs1.length = n1 := readBytes_len s.cpu.mem a1 n1
  have hlen2 : bs2.length = n2 := readBytes_len s.cpu.mem a2 n2
  let r1 := mkPtsToRes a1 .full bs1
  let r2 := mkPtsToRes a2 .full bs2
  let rDev : VaneRes := ⟨fun _ => .empty, some (some s.dev)⟩
  have hdisjOff : ∀ a : BitVec 64, (a - a1).toNat < n1 → ¬ ((a - a2).toNat < n2) := by
    intro a h1 h2
    have heq1 : a = a1 + BitVec.ofNat 64 (a - a1).toNat := (bv64_add_ofNat_sub_self a a1).symm
    have heq2 : a = a2 + BitVec.ofNat 64 (a - a2).toNat := (bv64_add_ofNat_sub_self a a2).symm
    have ht1 : a.toNat = a1.toNat + (a - a1).toNat := by
      have h' := congrArg BitVec.toNat heq1
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : (a - a1).toNat < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : a1.toNat + (a - a1).toNat < 2 ^ 64)] at h'
      exact h'
    have ht2 : a.toNat = a2.toNat + (a - a2).toNat := by
      have h' := congrArg BitVec.toNat heq2
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : (a - a2).toNat < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : a2.toNat + (a - a2).toNat < 2 ^ 64)] at h'
      exact h'
    omega
  have hv2d : (r2.op rDev).valid := by
    refine ⟨fun a => ?_, by intro h; cases h⟩
    dsimp only [r2, rDev, VaneRes.op, mkPtsToRes, DfracExt.ofDfrac]
    by_cases h2 : (a - a2).toNat < bs2.length
    · simp only [h2, ↓reduceDIte, ByteCell.op, ByteCell.valid, DfracExt.valid, qp_full_val]; exact Rat.le_refl
    · simp only [h2, ↓reduceDIte, ByteCell.op, ByteCell.valid]
  have hv : (r1.op (r2.op rDev)).valid := by
    refine ⟨fun a => ?_, by intro h; cases h⟩
    dsimp only [r1, r2, rDev, VaneRes.op, mkPtsToRes, DfracExt.ofDfrac]
    by_cases h1 : (a - a1).toNat < bs1.length
    · have h2 : ¬ ((a - a2).toNat < bs2.length) := by rw [hlen2]; exact hdisjOff a (hlen1 ▸ h1)
      simp only [h1, h2, ↓reduceDIte, ByteCell.op, ByteCell.valid, DfracExt.valid, qp_full_val]; exact Rat.le_refl
    · by_cases h2 : (a - a2).toNat < bs2.length
      · simp only [h1, h2, ↓reduceDIte, ByteCell.op, ByteCell.valid, DfracExt.valid, qp_full_val]; exact Rat.le_refl
      · simp only [h1, h2, ↓reduceDIte, ByteCell.op, ByteCell.valid]
  have hsat : resSatisfiesState (r1.op (r2.op rDev)) s := by
    refine ⟨hv, fun a => ?_, fun d hd => by
      dsimp only [r1, r2, rDev, VaneRes.op, mkPtsToRes, devExclOp] at hd
      cases hd; rfl⟩
    dsimp only [r1, r2, rDev, VaneRes.op, mkPtsToRes, DfracExt.ofDfrac]
    by_cases h1 : (a - a1).toNat < bs1.length
    · have h2 : ¬ ((a - a2).toNat < bs2.length) := by rw [hlen2]; exact hdisjOff a (hlen1 ▸ h1)
      simp only [h1, h2, ↓reduceDIte, ByteCell.op, cellSatisfiesMem]
      refine ⟨?_, ?_, ?_⟩
      · rw [readBytes_getElem_eq_read8 s.cpu.mem a1 n1 _ h1, bv64_add_ofNat_sub_self]
      · rw [← bv64_add_ofNat_sub_self a a1]; exact canRead_at_1 hr1 (hlen1 ▸ h1)
      · rw [← bv64_add_ofNat_sub_self a a1]; exact canWrite_at_1 hw1 (hlen1 ▸ h1)
    · by_cases h2 : (a - a2).toNat < bs2.length
      · simp only [h1, h2, ↓reduceDIte, ByteCell.op, cellSatisfiesMem]
        refine ⟨?_, ?_, ?_⟩
        · rw [readBytes_getElem_eq_read8 s.cpu.mem a2 n2 _ h2, bv64_add_ofNat_sub_self]
        · rw [← bv64_add_ofNat_sub_self a a2]; exact canRead_at_1 hr2 (hlen2 ▸ h2)
        · rw [← bv64_add_ofNat_sub_self a a2]; exact canWrite_at_1 hw2 (hlen2 ▸ h2)
      · simp only [h1, h2, ↓reduceDIte, ByteCell.op, cellSatisfiesMem]
  exact ⟨r1.op (r2.op rDev),
    ⟨hv, r1, r2.op rDev, rfl,
      ⟨VaneRes.valid_op_l hv, by rw [readBytes_len]; omega, fun _ => by rw [readBytes_len]; omega,
        VaneRes.unit, (VaneRes.op_unit_r r1).symm⟩,
      ⟨hv2d, r2, rDev, rfl,
        ⟨VaneRes.valid_op_l hv2d, by rw [readBytes_len]; omega, fun _ => by rw [readBytes_len]; omega,
          VaneRes.unit, (VaneRes.op_unit_r r2).symm⟩,
        ⟨VaneRes.valid_op_r hv2d, rfl⟩⟩⟩,
    hsat⟩

-- ============================================================================
-- 4. Spatial Write Frame Rules (`writeBytes`, `write64`, `write32`, `write16`)
-- ============================================================================

private theorem writeBytes_read8_outside {m : Arm64.Memory} {dst a : BitVec 64} {bs : List (BitVec 8)}
    (hdisj : ∀ j < bs.length, a ≠ dst + BitVec.ofNat 64 j) :
    (m.writeBytes dst bs).read8 a = m.read8 a := by
  induction bs generalizing m dst with
  | nil => rfl
  | cons b rest ih =>
    simp only [Mem.writeBytes]
    rw [ih (fun j hj => by rw [bv64_add_one_add_ofNat]; exact hdisj (j + 1) (Nat.succ_lt_succ hj))]
    have h0 := hdisj 0 (Nat.zero_lt_succ _)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
    exact write8_read8_ne (m := m) h0 b

private theorem writeBytes_read8_at {m : Arm64.Memory} {dst : BitVec 64} {bs : List (BitVec 8)}
    (hlen : bs.length ≤ 2 ^ 64) {i : Nat} (hi : i < bs.length) :
    (m.writeBytes dst bs).read8 (dst + BitVec.ofNat 64 i) = bs[i]'hi := by
  induction bs generalizing m dst i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons b rest ih =>
    simp only [Mem.writeBytes]
    cases i with
    | zero =>
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      simp only [List.getElem_cons_zero]
      have hne : ∀ j < rest.length, dst ≠ (dst + 1#64) + BitVec.ofNat 64 j := fun j hj heq => by
        rw [bv64_add_one_add_ofNat] at heq
        have hsub := congrArg (· - dst) heq
        simp only [BitVec.sub_self, BitVec.add_comm dst, BitVec.add_sub_cancel] at hsub
        have hnat := congrArg BitVec.toNat hsub
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [List.length_cons] at hlen; omega : j + 1 < 2 ^ 64)] at hnat
        omega
      rw [writeBytes_read8_outside (m := m.write8 dst b) hne, write8_read8_self]
    | succ k =>
      have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
      have haddr : dst + BitVec.ofNat 64 (k + 1) = (dst + 1#64) + BitVec.ofNat 64 k :=
        (bv64_add_one_add_ofNat dst k).symm
      rw [haddr]
      exact ih (by rw [List.length_cons] at hlen; omega) hk

private theorem writeBytes_canRead_mono {m : Arm64.Memory} {dst a : BitVec 64} {bs : List (BitVec 8)}
    (hr : m.canRead a 1 = true) : (m.writeBytes dst bs).canRead a 1 = true := by
  induction bs generalizing m dst with
  | nil => exact hr
  | cons b rest ih =>
    simp only [Mem.writeBytes]
    exact ih (write8_canRead_of_canRead m dst b a 1 hr)

private theorem writeBytes_canWrite_eq {m : Arm64.Memory} {dst a : BitVec 64} {bs : List (BitVec 8)} :
    (m.writeBytes dst bs).canWrite a 1 = m.canWrite a 1 := by
  induction bs generalizing m dst with
  | nil => rfl
  | cons b rest ih =>
    simp only [Mem.writeBytes]
    rw [ih, write8_canWrite]

private theorem cellSatisfiesMem_writeBytes_outside {c : ByteCell} {m : Arm64.Memory}
    {dst a : BitVec 64} {bs : List (BitVec 8)}
    (hdisj : ∀ j < bs.length, a ≠ dst + BitVec.ofNat 64 j)
    (hc : cellSatisfiesMem c m a) :
    cellSatisfiesMem c (m.writeBytes dst bs) a := by
  cases c with
  | empty => trivial
  | invalid => exact hc
  | uninit =>
    simp only [cellSatisfiesMem] at hc ⊢
    rw [writeBytes_canWrite_eq]; exact hc
  | init d b =>
    cases d <;> simp only [cellSatisfiesMem] at hc ⊢
    · exact ⟨(writeBytes_read8_outside hdisj).trans hc.1,
             writeBytes_canRead_mono hc.2.1,
             by rw [writeBytes_canWrite_eq]; exact hc.2.2⟩
    · exact ⟨(writeBytes_read8_outside hdisj).trans hc.1,
             fun hr => writeBytes_canRead_mono (hc.2 hr)⟩
    · exact ⟨(writeBytes_read8_outside hdisj).trans hc.1,
             writeBytes_canRead_mono hc.2.1,
             by rw [writeBytes_canWrite_eq]; exact hc.2.2⟩

private theorem write16_eq_writeBytes_leBytes16 (m : Arm64.Memory) (dst : BitVec 64) (v : BitVec 16) :
    m.write16 dst v = m.writeBytes dst (AsmCore.leBytes16 v) := by
  unfold Mem.write16 AsmCore.leBytes16
  simp only [Mem.writeBytes]
  rw [BitVec.add_zero]

private theorem write32_eq_writeBytes_leBytes32 (m : Arm64.Memory) (dst : BitVec 64) (v : BitVec 32) :
    m.write32 dst v = m.writeBytes dst (AsmCore.leBytes32 v) := by
  unfold Mem.write32 AsmCore.leBytes32
  have h2 : dst + 1#64 + 1#64 = dst + 2#64 := bv64_add_const_one dst 1
  have h3 : dst + 2#64 + 1#64 = dst + 3#64 := bv64_add_const_one dst 2
  simp only [Mem.writeBytes]
  rw [BitVec.add_zero, h2, h3]

private theorem write64_eq_writeBytes_leBytes64 (m : Arm64.Memory) (dst v : BitVec 64) :
    m.write64 dst v = m.writeBytes dst (AsmCore.leBytes64 v) := by
  unfold Mem.write64 AsmCore.leBytes64
  have h2 : dst + 1#64 + 1#64 = dst + 2#64 := bv64_add_const_one dst 1
  have h3 : dst + 2#64 + 1#64 = dst + 3#64 := bv64_add_const_one dst 2
  have h4 : dst + 3#64 + 1#64 = dst + 4#64 := bv64_add_const_one dst 3
  have h5 : dst + 4#64 + 1#64 = dst + 5#64 := bv64_add_const_one dst 4
  have h6 : dst + 5#64 + 1#64 = dst + 6#64 := bv64_add_const_one dst 5
  have h7 : dst + 6#64 + 1#64 = dst + 7#64 := bv64_add_const_one dst 6
  simp only [Mem.writeBytes]
  rw [BitVec.add_zero, h2, h3, h4, h5, h6, h7]

/-- **Core Spatial Frame Rule for `Arm64.Memory.writeBytes` on `VaneState`**:
    Overwriting an exclusively owned `ptsTo dst .full old` buffer with `newBytes` of the same
    length preserves EVERY arbitrary disjoint frame `R` (other SHM slots, `.bss` buffers,
    `.rodata` frozen bytes, AND `devOwn s.dev`) automatically. -/
private theorem holds_writeBytes_frame {dst : BitVec 64} {old newBytes : List (BitVec 8)}
    {R : VaneSepProp} {s : VaneState}
    (h : (IpmLogic.sepConj (IpmLogic.ptsTo dst .full old) R).holds s)
    (hlen : newBytes.length = old.length) :
    (IpmLogic.sepConj (IpmLogic.ptsTo dst .full newBytes) R).holds
      { s with cpu := s.cpu.setMem (s.cpu.mem.writeBytes dst newBytes) } := by
  change (VaneSepProp.sepConj (VaneSepProp.ptsTo dst .full old) R).holds s at h
  change (VaneSepProp.sepConj (VaneSepProp.ptsTo dst .full newBytes) R).holds _
  rcases h with ⟨r, ⟨hv, r1, r2, rfl, ⟨_, holdLen, hva, f, rfl⟩, hr2⟩, hsat⟩
  let rNew := (mkPtsToRes dst .full newBytes).op f
  have hEmptyInFrame : ∀ a : BitVec 64, (a - dst).toNat < old.length →
      (f.mem a).op (r2.mem a) = .empty := fun a hlt => by
    have hcell := hv.1 a
    simp only [VaneRes.op, mkPtsToRes, hlt, ↓reduceDIte, DfracExt.ofDfrac] at hcell
    rw [ByteCell.op_assoc] at hcell
    cases hfg : (f.mem a).op (r2.mem a) with
    | empty => rfl
    | uninit => rw [hfg] at hcell; exact False.elim hcell
    | invalid => rw [hfg] at hcell; exact False.elim hcell
    | init d2 b2 =>
      rw [hfg] at hcell; simp only [ByteCell.op] at hcell
      split at hcell
      · cases d2 with
        | own q2 =>
          simp only [ByteCell.valid, DfracExt.op, DfracExt.valid, qp_add_val, qp_full_val] at hcell
          exact False.elim (rat_not_one_add_le_one q2.pos hcell)
        | discarded _ =>
          simp only [ByteCell.valid, DfracExt.op, DfracExt.valid, qp_full_val] at hcell
          exact False.elim (Rat.lt_irrefl hcell)
        | both q2 _ =>
          simp only [ByteCell.valid, DfracExt.op, DfracExt.valid, qp_add_val, qp_full_val] at hcell
          exact False.elim (rat_not_one_add_le_one q2.pos (Rat.le_of_lt hcell))
      · exact False.elim hcell
  have hvNew : (rNew.op r2).valid := by
    refine ⟨fun a => ?_, hv.2⟩
    by_cases hlt : (a - dst).toNat < old.length
    · have hlt' : (a - dst).toNat < newBytes.length := by omega
      simp only [rNew, VaneRes.op, mkPtsToRes, hlt', ↓reduceDIte, DfracExt.ofDfrac]
      rw [ByteCell.op_assoc, hEmptyInFrame a hlt]
      simp only [ByteCell.op, ByteCell.valid, DfracExt.valid, qp_full_val]
      exact Rat.le_refl
    · have hlt' : ¬ ((a - dst).toNat < newBytes.length) := by omega
      have hcell := hv.1 a
      simp only [rNew, VaneRes.op, mkPtsToRes, hlt, hlt', ↓reduceDIte] at hcell ⊢
      exact hcell
  refine ⟨rNew.op r2, ⟨hvNew, rNew, r2, rfl,
    ⟨VaneRes.valid_op_l hvNew, by omega,
      fun hne => by
        have hneOld : old ≠ [] := fun e => by
          rw [e, List.length_nil] at hlen
          exact hne (List.eq_nil_of_length_eq_zero hlen)
        rw [hlen]; exact hva hneOld,
      f, rfl⟩,
    hr2⟩, hvNew, ?_, fun d hd => hsat.2.2 d hd⟩
  intro a
  show cellSatisfiesMem ((rNew.op r2).mem a) (s.cpu.mem.writeBytes dst newBytes) a
  by_cases hlt : (a - dst).toNat < old.length
  · have hlt' : (a - dst).toNat < newBytes.length := by omega
    simp only [rNew, VaneRes.op, mkPtsToRes, hlt', ↓reduceDIte, DfracExt.ofDfrac]
    rw [ByteCell.op_assoc, hEmptyInFrame a hlt]
    have holdCell := hsat.2.1 a
    simp only [VaneRes.op, mkPtsToRes, hlt, ↓reduceDIte, DfracExt.ofDfrac] at holdCell
    rw [ByteCell.op_assoc, hEmptyInFrame a hlt] at holdCell
    simp only [ByteCell.op, cellSatisfiesMem] at holdCell ⊢
    refine ⟨?_, writeBytes_canRead_mono holdCell.2.1, ?_⟩
    · have hr := writeBytes_read8_at (m := s.cpu.mem) (dst := dst) (bs := newBytes) (by omega) hlt'
      rwa [bv64_add_ofNat_sub_self] at hr
    · rw [writeBytes_canWrite_eq]; exact holdCell.2.2
  · have hlt' : ¬ ((a - dst).toNat < newBytes.length) := by omega
    have hdisj : ∀ j < newBytes.length, a ≠ dst + BitVec.ofNat 64 j := fun j hj heq => by
      have hsub : (a - dst).toNat = j := by
        rw [heq, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
      omega
    have holdCell := hsat.2.1 a
    simp only [rNew, VaneRes.op, mkPtsToRes, hlt, hlt', ↓reduceDIte, ByteCell.op_empty_l] at holdCell ⊢
    exact cellSatisfiesMem_writeBytes_outside hdisj holdCell

/-- Spatial frame rule for `Arm64.Memory.write64` on `ptsTo dst .full old`. -/
private theorem holds_write64_frame {dst v : BitVec 64} {old : List (BitVec 8)}
    {R : VaneSepProp} {s : VaneState}
    (h : (IpmLogic.sepConj (IpmLogic.ptsTo dst .full old) R).holds s)
    (hlen : old.length = 8) :
    (IpmLogic.sepConj (IpmLogic.ptsTo dst .full (AsmCore.leBytes64 v)) R).holds
      { s with cpu := s.cpu.setMem (s.cpu.mem.write64 dst v) } := by
  rw [write64_eq_writeBytes_leBytes64]
  exact holds_writeBytes_frame h hlen.symm

/-- Spatial frame rule for `Arm64.Memory.write32` on `ptsTo dst .full old`. -/
private theorem holds_write32_frame {dst : BitVec 64} {v : BitVec 32} {old : List (BitVec 8)}
    {R : VaneSepProp} {s : VaneState}
    (h : (IpmLogic.sepConj (IpmLogic.ptsTo dst .full old) R).holds s)
    (hlen : old.length = 4) :
    (IpmLogic.sepConj (IpmLogic.ptsTo dst .full (AsmCore.leBytes32 v)) R).holds
      { s with cpu := s.cpu.setMem (s.cpu.mem.write32 dst v) } := by
  rw [write32_eq_writeBytes_leBytes32]
  exact holds_writeBytes_frame h hlen.symm

/-- Spatial frame rule for `Arm64.Memory.write16` on `ptsTo dst .full old`. -/
private theorem holds_write16_frame {dst : BitVec 64} {v : BitVec 16} {old : List (BitVec 8)}
    {R : VaneSepProp} {s : VaneState}
    (h : (IpmLogic.sepConj (IpmLogic.ptsTo dst .full old) R).holds s)
    (hlen : old.length = 2) :
    (IpmLogic.sepConj (IpmLogic.ptsTo dst .full (AsmCore.leBytes16 v)) R).holds
      { s with cpu := s.cpu.setMem (s.cpu.mem.write16 dst v) } := by
  rw [write16_eq_writeBytes_leBytes16]
  exact holds_writeBytes_frame h hlen.symm

/-- Spatial frame rule for `Arm64.Memory.writeBytes` initializing `rawUninit dst n` into
    `rawObs dst newBytes` while preserving EVERY disjoint frame `R` (no `USER_VA_LIMIT` or
    `perm.r` requirement on `dst`). -/
private theorem holds_writeBytes_rawUninit_frame {dst : BitVec 64} {n : Nat}
    {newBytes : List (BitVec 8)} {R : VaneSepProp} {s : VaneState}
    (h : (IpmLogic.sepConj (rawUninit dst n) R).holds s)
    (hlen : newBytes.length = n) :
    (IpmLogic.sepConj (rawObs dst newBytes) R).holds
      { s with cpu := s.cpu.setMem (s.cpu.mem.writeBytes dst newBytes) } := by
  change (VaneSepProp.sepConj (rawUninit dst n) R).holds s at h
  change (VaneSepProp.sepConj (rawObs dst newBytes) R).holds _
  rcases h with ⟨r, ⟨hv, r1, r2, rfl, ⟨_, hn, f, rfl⟩, hr2⟩, hsat⟩
  let rNew := (mkObsBytesRes dst newBytes).op f
  have hEmptyInFrame : ∀ a : BitVec 64, (a - dst).toNat < n →
      (f.mem a).op (r2.mem a) = .empty := fun a hlt => by
    have hcell := hv.1 a
    simp only [VaneRes.op, mkPtsToUninitRes, hlt, ↓reduceIte] at hcell
    rw [ByteCell.op_assoc] at hcell
    cases hfg : (f.mem a).op (r2.mem a) with
    | empty => rfl
    | uninit => rw [hfg] at hcell; exact False.elim hcell
    | invalid => rw [hfg] at hcell; exact False.elim hcell
    | init _ _ => rw [hfg] at hcell; exact False.elim hcell
  have hvNew : (rNew.op r2).valid := by
    refine ⟨fun a => ?_, hv.2⟩
    by_cases hlt : (a - dst).toNat < n
    · have hlt' : (a - dst).toNat < newBytes.length := by omega
      simp only [rNew, VaneRes.op, mkObsBytesRes, hlt', ↓reduceDIte]
      rw [ByteCell.op_assoc, hEmptyInFrame a hlt]
      simp only [ByteCell.op, ByteCell.valid, DfracExt.valid]
    · have hlt' : ¬ ((a - dst).toNat < newBytes.length) := by omega
      have hcell := hv.1 a
      simp only [rNew, VaneRes.op, mkObsBytesRes, mkPtsToUninitRes, hlt, hlt', ↓reduceIte, ↓reduceDIte] at hcell ⊢
      exact hcell
  refine ⟨rNew.op r2, ⟨hvNew, rNew, r2, rfl,
    ⟨VaneRes.valid_op_l hvNew, by omega, f, rfl⟩, hr2⟩, hvNew, ?_, fun d hd => hsat.2.2 d hd⟩
  intro a
  show cellSatisfiesMem ((rNew.op r2).mem a) (s.cpu.mem.writeBytes dst newBytes) a
  by_cases hlt : (a - dst).toNat < n
  · have hlt' : (a - dst).toNat < newBytes.length := by omega
    simp only [rNew, VaneRes.op, mkObsBytesRes, hlt', ↓reduceDIte]
    rw [ByteCell.op_assoc, hEmptyInFrame a hlt]
    simp only [ByteCell.op, cellSatisfiesMem]
    refine ⟨?_, fun hf => by cases hf⟩
    have hr := writeBytes_read8_at (m := s.cpu.mem) (dst := dst) (bs := newBytes) (by omega) hlt'
    rwa [bv64_add_ofNat_sub_self] at hr
  · have hlt' : ¬ ((a - dst).toNat < newBytes.length) := by omega
    have hdisj : ∀ j < newBytes.length, a ≠ dst + BitVec.ofNat 64 j := fun j hj heq => by
      have hsub : (a - dst).toNat = j := by
        rw [heq, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
      omega
    have holdCell := hsat.2.1 a
    simp only [rNew, VaneRes.op, mkObsBytesRes, mkPtsToUninitRes, hlt, hlt', ↓reduceIte, ↓reduceDIte,
      ByteCell.op_empty_l] at holdCell ⊢
    exact cellSatisfiesMem_writeBytes_outside hdisj holdCell

/-- Spatial frame rule for `Arm64.Memory.write64` initializing `rawUninit dst 8` into
    `rawObs dst (AsmCore.leBytes64 v)` while preserving every disjoint frame `R`. -/
private theorem holds_write64_rawUninit_frame {dst v : BitVec 64}
    {R : VaneSepProp} {s : VaneState}
    (h : (IpmLogic.sepConj (rawUninit dst 8) R).holds s) :
    (IpmLogic.sepConj (rawObs dst (AsmCore.leBytes64 v)) R).holds
      { s with cpu := s.cpu.setMem (s.cpu.mem.write64 dst v) } := by
  rw [write64_eq_writeBytes_leBytes64]
  exact holds_writeBytes_rawUninit_frame h rfl

-- ============================================================================
-- 5. `read64` ↔ `leBytes64` Bridge (Zero `bv_addr`)
-- ============================================================================

private theorem extractLsb'_append8 (b7 b6 b5 b4 b3 b2 b1 b0 : BitVec 8) :
    let w : BitVec 64 := b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0
    w.extractLsb' 0 8 = b0 ∧ w.extractLsb' 8 8 = b1 ∧
    w.extractLsb' 16 8 = b2 ∧ w.extractLsb' 24 8 = b3 ∧
    w.extractLsb' 32 8 = b4 ∧ w.extractLsb' 40 8 = b5 ∧
    w.extractLsb' 48 8 = b6 ∧ w.extractLsb' 56 8 = b7 := by
  intro w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and]
    simp only [w, BitVec.getLsbD_append, Nat.zero_add, hi, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and]
    simp only [w, BitVec.getLsbD_append, show ¬ (8 + i < 8) by omega, hi, ↓reduceIte, show 8 + i - 8 = i by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and]
    simp only [w, BitVec.getLsbD_append, show ¬ (16 + i < 8) by omega, show ¬ (16 + i - 8 < 8) by omega,
      hi, ↓reduceIte, show 16 + i - 8 - 8 = i by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and]
    simp only [w, BitVec.getLsbD_append, show ¬ (24 + i < 8) by omega, show ¬ (24 + i - 8 < 8) by omega,
      show ¬ (24 + i - 8 - 8 < 8) by omega, hi, ↓reduceIte, show 24 + i - 8 - 8 - 8 = i by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and]
    simp only [w, BitVec.getLsbD_append, show ¬ (32 + i < 8) by omega, show ¬ (32 + i - 8 < 8) by omega,
      show ¬ (32 + i - 8 - 8 < 8) by omega, show ¬ (32 + i - 8 - 8 - 8 < 8) by omega,
      hi, ↓reduceIte, show 32 + i - 8 - 8 - 8 - 8 = i by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and]
    simp only [w, BitVec.getLsbD_append, show ¬ (40 + i < 8) by omega, show ¬ (40 + i - 8 < 8) by omega,
      show ¬ (40 + i - 8 - 8 < 8) by omega, show ¬ (40 + i - 8 - 8 - 8 < 8) by omega,
      show ¬ (40 + i - 8 - 8 - 8 - 8 < 8) by omega, hi, ↓reduceIte, show 40 + i - 8 - 8 - 8 - 8 - 8 = i by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and]
    simp only [w, BitVec.getLsbD_append, show ¬ (48 + i < 8) by omega, show ¬ (48 + i - 8 < 8) by omega,
      show ¬ (48 + i - 8 - 8 < 8) by omega, show ¬ (48 + i - 8 - 8 - 8 < 8) by omega,
      show ¬ (48 + i - 8 - 8 - 8 - 8 < 8) by omega, show ¬ (48 + i - 8 - 8 - 8 - 8 - 8 < 8) by omega,
      hi, ↓reduceIte, show 48 + i - 8 - 8 - 8 - 8 - 8 - 8 = i by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and]
    simp only [w, BitVec.getLsbD_append, show ¬ (56 + i < 8) by omega, show ¬ (56 + i - 8 < 8) by omega,
      show ¬ (56 + i - 8 - 8 < 8) by omega, show ¬ (56 + i - 8 - 8 - 8 < 8) by omega,
      show ¬ (56 + i - 8 - 8 - 8 - 8 < 8) by omega, show ¬ (56 + i - 8 - 8 - 8 - 8 - 8 < 8) by omega,
      show ¬ (56 + i - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega, ↓reduceIte,
      show 56 + i - 8 - 8 - 8 - 8 - 8 - 8 - 8 = i by omega]

private theorem read64_leBytes64_of_readBytes (m : Arm64.Memory) (src : BitVec 64) (bs : List (BitVec 8))
    (hread : m.readBytes src 8 = bs) :
    AsmCore.leBytes64 (m.read64 src) = bs := by
  subst hread
  unfold AsmCore.leBytes64 Mem.read64
  simp only [Mem.readBytes]
  have h2 : src + 1#64 + 1#64 = src + 2#64 := bv64_add_const_one src 1
  have h3 : src + 2#64 + 1#64 = src + 3#64 := bv64_add_const_one src 2
  have h4 : src + 3#64 + 1#64 = src + 4#64 := bv64_add_const_one src 3
  have h5 : src + 4#64 + 1#64 = src + 5#64 := bv64_add_const_one src 4
  have h6 : src + 5#64 + 1#64 = src + 6#64 := bv64_add_const_one src 5
  have h7 : src + 6#64 + 1#64 = src + 7#64 := bv64_add_const_one src 6
  rw [h2, h3, h4, h5, h6, h7, BitVec.add_zero]
  have h := extractLsb'_append8 (m.read8 (src + 7#64)) (m.read8 (src + 6#64))
    (m.read8 (src + 5#64)) (m.read8 (src + 4#64)) (m.read8 (src + 3#64))
    (m.read8 (src + 2#64)) (m.read8 (src + 1#64)) (m.read8 src)
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2]

private theorem leBytes64_zero : AsmCore.leBytes64 0#64 = List.replicate 8 0#8 := by
  decide

/-- Read back an unchanged byte outside an updated slice `[off, off + len)` after closing a
    `ptsTo_slice` restoration wand. -/
private theorem holds_ptsTo_splice_read8_outside {base : BitVec 64} {bs newBs : List (BitVec 8)}
    {off len : Nat} {R : VaneSepProp} {s : VaneState}
    (hbound : off + len ≤ bs.length) (hnewLen : newBs.length = len)
    (h : (IpmLogic.sepConj (IpmLogic.ptsTo base .full (bs.take off ++ newBs ++ bs.drop (off + len))) R).holds s) :
    ∀ i (hi : i < bs.length), (i < off ∨ off + len ≤ i) →
      s.cpu.mem.read8 (base + BitVec.ofNat 64 i) = bs[i]'hi := by
  have htakeLen : (bs.take off).length = off := by rw [List.length_take]; omega
  have htotLen : (bs.take off ++ newBs ++ bs.drop (off + len)).length = bs.length := by
    rw [List.length_append, List.length_append, htakeLen, hnewLen, List.length_drop]; omega
  intro i hi hout
  rw [holds_ptsTo_read8_at h i (by omega)]
  rcases hout with hlt | hge
  · rw [List.getElem_append_left (by rw [List.length_append, htakeLen]; omega),
        List.getElem_append_left (by omega), List.getElem_take]
  · rw [List.getElem_append_right (by rw [List.length_append, htakeLen]; omega), List.getElem_drop]
    congr 1; rw [List.length_append, htakeLen, hnewLen]; omega

end Vane.Proofs.Elf.Core.VaneSep
