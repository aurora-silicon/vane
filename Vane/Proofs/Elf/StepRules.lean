module

public import Arm64.Trusted.ISA.Semantics
public import Arm64.Trusted.Linux.State

public section

/-!
# Shared AArch64 Memory, Register, Flag & Linux FS Rules (`Vane.Proofs.Elf.StepRules`)

Provides reusable AArch64/Linux-7.3 proof helpers over `Arm64.State`, `Arm64.Memory`, and
`AsmCore.FsState`:
1. Register, `Mem.KeepsFrozen`, `Mem.canWrite`/`canRead`, `write8`/`write32`/`write64`/`writeBytes`,
   `read64`/`read32`/`readBytes`, and `wrapSvcState` preservation helpers.
2. 64-bit `AddWithCarry64` and `ConditionHolds` arithmetic/flag lemmas.
3. Non-duplicating `syscallRetState` helpers and deterministic `FsState.allocFd` lemmas.
-/

namespace Vane.Proofs.Elf.StepRules

open AsmCore
open Arm64

-- ============================================================================
-- 2. Register, Memory, `KeepsFrozen`, and `wrapSvcState` Helper Lemmas
-- ============================================================================

theorem readReg64_writeReg64_gpr_self {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    {r : BitVec 5} (hr : r ≠ 31#5) (v : BitVec 64) :
    (s.writeReg64 (.gpr r) v).readReg64 (.gpr r) = v := by
  have hne : (r == 31#5) = false := beq_false_of_ne hr
  simp [CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read, hne]

theorem readReg64_writeReg64_gpr_ne {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    {rd rx : BitVec 5} (hne : rx ≠ rd) (v : BitVec 64) :
    (s.writeReg64 (.gpr rd) v).readReg64 (.gpr rx) = s.readReg64 (.gpr rx) := by
  simp only [CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]
  split
  · rfl
  · split
    · rfl
    · simp [hne]

theorem keepsFrozen_refl {V : Type} (m : Mem V) : m.KeepsFrozen m :=
  fun _ _ => ⟨rfl, rfl, rfl⟩

theorem keepsFrozen_trans {V : Type} {m1 m2 m3 : Mem V}
    (h12 : m1.KeepsFrozen m2) (h23 : m2.KeepsFrozen m3) : m1.KeepsFrozen m3 := by
  intro a hfr1
  rcases h12 a hfr1 with ⟨hr12, hp12, hv12⟩
  have hfr2 : m2.Frozen a := by unfold Mem.Frozen at hfr1 ⊢; rw [hp12]; exact hfr1
  rcases h23 a hfr2 with ⟨hr23, hp23, hv23⟩
  exact ⟨hr23.trans hr12, hp23.trans hp12, hv23.trans hv12⟩

theorem write8_perm {V : Type} [VmMeta V] (m : Mem V) (addr : BitVec 64) (b : BitVec 8) (a : BitVec 64) :
    (m.write8 addr b).perm a = m.perm a := by
  unfold Mem.perm Mem.write8
  by_cases h : a = addr
  · subst h
    cases hc : m.cells a with
    | none => simp
    | some p =>
      rcases p with ⟨pv, v⟩
      cases pv with
      | none => simp
      | some pvv => rcases pvv with ⟨p', vm⟩; simp
  · simp [h]

theorem write8_read8_self {V : Type} [VmMeta V] (m : Mem V) (addr : BitVec 64) (b : BitVec 8) :
    (m.write8 addr b).read8 addr = b := by
  simp [Mem.read8, Mem.write8]

theorem write8_read8_ne {V : Type} [VmMeta V] (m : Mem V) {addr a : BitVec 64} (hne : a ≠ addr) (b : BitVec 8) :
    (m.write8 addr b).read8 a = m.read8 a := by
  simp [Mem.read8, Mem.write8, hne]

theorem write8_cells_of_frozen {V : Type} [VmMeta V] (m : Mem V) {addr a : BitVec 64} (b : BitVec 8)
    (hw : m.canWrite addr 1 = true) (hfr : m.Frozen a) :
    (m.write8 addr b).cells a = m.cells a := by
  have hne : a ≠ addr := by
    intro heq; subst heq
    unfold Mem.canWrite Mem.allPerm at hw
    unfold Mem.Frozen at hfr
    cases hp : m.perm a with
    | none => simp [hp] at hfr
    | some p =>
      simp only [hp, Option.w, Option.x, Option.frozen, Perm.frozen, Bool.and_eq_true] at hw hfr
      have hw1 : p.w = true := hw.1.1
      have hnw : (!p.w) = true := hfr.2
      simp [hw1] at hnw
  simp [Mem.write8, hne]

theorem keepsFrozen_write8_of_canWrite {V : Type} [VmMeta V] (m : Mem V) {addr : BitVec 64} (b : BitVec 8)
    (hw : m.canWrite addr 1 = true) :
    m.KeepsFrozen (m.write8 addr b) := by
  intro a hfr
  have hc := write8_cells_of_frozen m b hw hfr
  exact ⟨by unfold Mem.read8; rw [hc], by unfold Mem.perm; rw [hc], by unfold Mem.vmMeta; rw [hc]⟩

theorem canWrite_split {V : Type} {m : Mem V} {addr : BitVec 64} {n : Nat}
    (hw : m.canWrite addr (n + 1) = true) :
    m.canWrite addr 1 = true ∧ m.canWrite (addr + 1#64) n = true := by
  unfold Mem.canWrite at hw ⊢
  unfold Mem.allPerm at hw
  simp only [Bool.and_eq_true] at hw
  exact ⟨by simp [Mem.allPerm, hw.1], hw.2⟩

theorem canWrite_at {V : Type} {m : Mem V} {addr : BitVec 64} {n k : Nat}
    (hw : m.canWrite addr n = true) (hk : k < n) :
    m.canWrite (addr + BitVec.ofNat 64 k) 1 = true := by
  induction n generalizing addr k with
  | zero => omega
  | succ n ih =>
    rcases canWrite_split hw with ⟨h0, hrest⟩
    cases k with
    | zero => simpa using h0
    | succ k' =>
      have h1 := ih (k := k') hrest (by omega)
      have hadd : addr + 1#64 + BitVec.ofNat 64 k' = addr + BitVec.ofNat 64 (k' + 1) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      rwa [hadd] at h1

theorem canWrite_subrange {V : Type} {m : Mem V} {base : BitVec 64} {len off sub : Nat}
    (hw : m.canWrite base len = true) (h : off + sub ≤ len) :
    m.canWrite (base + BitVec.ofNat 64 off) sub = true := by
  induction sub generalizing off with
  | zero => rfl
  | succ sub ih =>
    unfold Mem.canWrite Mem.allPerm
    simp only [Bool.and_eq_true]
    have h0 := canWrite_at hw (k := off) (by omega)
    unfold Mem.canWrite Mem.allPerm at h0
    simp only [Bool.and_eq_true] at h0
    refine ⟨h0.1, ?_⟩
    have hadd : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
    rw [hadd]
    exact ih (off := off + 1) (by omega)

theorem allPerm_eq_of_perm_eq {V : Type} {m1 m2 : Mem V} {p : Option Perm → Bool} {addr : BitVec 64} {n : Nat}
    (h : ∀ a, m1.perm a = m2.perm a) :
    m1.allPerm p addr n = m2.allPerm p addr n := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih => simp only [Mem.allPerm, h, ih]

theorem canWrite_eq_of_perm_eq {V : Type} {m1 m2 : Mem V} {addr : BitVec 64} {n : Nat}
    (h : ∀ a, m1.perm a = m2.perm a) :
    m1.canWrite addr n = m2.canWrite addr n :=
  allPerm_eq_of_perm_eq h

theorem write8_canWrite {V : Type} [VmMeta V] (m : Mem V) (addr : BitVec 64) (b : BitVec 8)
    (base : BitVec 64) (n : Nat) :
    (m.write8 addr b).canWrite base n = m.canWrite base n :=
  canWrite_eq_of_perm_eq (fun a => write8_perm m addr b a)

theorem write8_metaReadable_linux (m : Mem LinuxVmMeta) (addr : BitVec 64) (b : BitVec 8) (a : BitVec 64) :
    (m.write8 addr b).metaReadable a = (if a = addr then true else m.metaReadable a) := by
  unfold Mem.metaReadable Mem.write8
  by_cases h : a = addr
  · subst h
    cases hc : m.cells a with
    | none => simp
    | some p =>
      rcases p with ⟨pv, v⟩
      cases pv with
      | none => simp
      | some pvv =>
        rcases pvv with ⟨p', vm⟩
        simp [VmMeta.readable, VmMeta.onWrite]
  · simp [h]

theorem write8_canRead_of_canRead (m : Mem LinuxVmMeta) (addr : BitVec 64) (b : BitVec 8)
    (base : BitVec 64) (n : Nat) (hr : m.canRead base n = true) :
    (m.write8 addr b).canRead base n = true := by
  unfold Mem.canRead at hr ⊢
  simp only [Bool.and_eq_true] at hr ⊢
  refine ⟨by rw [allPerm_eq_of_perm_eq (fun a => write8_perm m addr b a)]; exact hr.1, ?_⟩
  have hmr : ∀ k (base' : BitVec 64), m.allMetaReadable base' k = true →
      (m.write8 addr b).allMetaReadable base' k = true := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro base' h
      simp only [Mem.allMetaReadable, Bool.and_eq_true] at h ⊢
      refine ⟨?_, ih _ h.2⟩
      rw [write8_metaReadable_linux]
      split
      · rfl
      · exact h.1
  exact hmr n base hr.2

theorem writeBytes_perm {V : Type} [VmMeta V] (m : Mem V) (base : BitVec 64) (bs : List (BitVec 8)) (a : BitVec 64) :
    (m.writeBytes base bs).perm a = m.perm a := by
  induction bs generalizing m base with
  | nil => rfl
  | cons b rest ih => rw [Mem.writeBytes, ih, write8_perm]

theorem writeBytes_canWrite {V : Type} [VmMeta V] (m : Mem V) (base : BitVec 64) (bs : List (BitVec 8))
    (addr : BitVec 64) (n : Nat) :
    (m.writeBytes base bs).canWrite addr n = m.canWrite addr n :=
  canWrite_eq_of_perm_eq (fun a => writeBytes_perm m base bs a)

theorem writeBytes_canRead_of_canRead (m : Mem LinuxVmMeta) (base : BitVec 64) (bs : List (BitVec 8))
    (addr : BitVec 64) (n : Nat) (hr : m.canRead addr n = true) :
    (m.writeBytes base bs).canRead addr n = true := by
  induction bs generalizing m base with
  | nil => exact hr
  | cons b rest ih => exact ih _ _ (write8_canRead_of_canRead m base b addr n hr)

theorem writeBytes_cells_of_frozen {V : Type} [VmMeta V] (m : Mem V) {base a : BitVec 64} (bs : List (BitVec 8))
    (hw : m.canWrite base bs.length = true) (hfr : m.Frozen a) :
    (m.writeBytes base bs).cells a = m.cells a := by
  induction bs generalizing m base with
  | nil => rfl
  | cons b rest ih =>
    rcases canWrite_split hw with ⟨h0, hrest⟩
    have hfr1 : (m.write8 base b).Frozen a := by
      unfold Mem.Frozen at hfr ⊢; rw [write8_perm]; exact hfr
    have hrest1 : (m.write8 base b).canWrite (base + 1#64) rest.length = true := by
      rw [write8_canWrite]; exact hrest
    exact (ih _ hrest1 hfr1).trans (write8_cells_of_frozen m b h0 hfr)

private theorem write8_step_frozen {V : Type} [VmMeta V] {m m' : Mem V} {addr a : BitVec 64}
    {n k : Nat} (hw : m.canWrite addr n = true) (hfr : m.Frozen a) (hk : k < n) (b : BitVec 8)
    (hp : ∀ x, m'.perm x = m.perm x) (hc : m'.cells a = m.cells a) :
    (m'.write8 (addr + BitVec.ofNat 64 k) b).cells a = m.cells a := by
  have hwk : m'.canWrite (addr + BitVec.ofNat 64 k) 1 = true := by
    rw [canWrite_eq_of_perm_eq hp]; exact canWrite_at hw hk
  have hfr' : m'.Frozen a := by unfold Mem.Frozen at hfr ⊢; rw [hp]; exact hfr
  exact (write8_cells_of_frozen m' b hwk hfr').trans hc

theorem write32_cells_of_frozen {V : Type} [VmMeta V] (m : Mem V) {addr a : BitVec 64} (v : BitVec 32)
    (hw : m.canWrite addr 4 = true) (hfr : m.Frozen a) :
    (m.write32 addr v).cells a = m.cells a := by
  unfold Mem.write32
  have h0 := write8_step_frozen (m' := m) hw hfr (k := 0) (by omega) (v.extractLsb' 0 8) (fun _ => rfl) rfl
  have h1 := write8_step_frozen hw hfr (k := 1) (by omega) (v.extractLsb' 8 8) (fun _ => write8_perm ..) h0
  have h2 := write8_step_frozen hw hfr (k := 2) (by omega) (v.extractLsb' 16 8) (fun _ => by simp only [write8_perm]) h1
  exact write8_step_frozen hw hfr (k := 3) (by omega) (v.extractLsb' 24 8) (fun _ => by simp only [write8_perm]) h2

theorem write64_cells_of_frozen {V : Type} [VmMeta V] (m : Mem V) {addr a : BitVec 64} (v : BitVec 64)
    (hw : m.canWrite addr 8 = true) (hfr : m.Frozen a) :
    (m.write64 addr v).cells a = m.cells a := by
  unfold Mem.write64
  have h0 := write8_step_frozen (m' := m) hw hfr (k := 0) (by omega) (v.extractLsb' 0 8) (fun _ => rfl) rfl
  have h1 := write8_step_frozen hw hfr (k := 1) (by omega) (v.extractLsb' 8 8) (fun _ => write8_perm ..) h0
  have h2 := write8_step_frozen hw hfr (k := 2) (by omega) (v.extractLsb' 16 8) (fun _ => by simp only [write8_perm]) h1
  have h3 := write8_step_frozen hw hfr (k := 3) (by omega) (v.extractLsb' 24 8) (fun _ => by simp only [write8_perm]) h2
  have h4 := write8_step_frozen hw hfr (k := 4) (by omega) (v.extractLsb' 32 8) (fun _ => by simp only [write8_perm]) h3
  have h5 := write8_step_frozen hw hfr (k := 5) (by omega) (v.extractLsb' 40 8) (fun _ => by simp only [write8_perm]) h4
  have h6 := write8_step_frozen hw hfr (k := 6) (by omega) (v.extractLsb' 48 8) (fun _ => by simp only [write8_perm]) h5
  exact write8_step_frozen hw hfr (k := 7) (by omega) (v.extractLsb' 56 8) (fun _ => by simp only [write8_perm]) h6

/-- When `sRaw.mem` agrees with `s.mem` on all frozen cells (true for every syscall writing only to
    `canWrite` user buffers), `wrapSvcState s sRaw` leaves `sRaw.mem` completely unchanged. -/
theorem wrapSvcState_mem_eq {OsExt VmExt : Type} (s sRaw : CpuState OsExt VmExt)
    (hfr : ∀ a, s.mem.Frozen a → sRaw.mem.cells a = s.mem.cells a) :
    (wrapSvcState s sRaw).mem = sRaw.mem := by
  apply Mem.ext; funext a
  unfold wrapSvcState; dsimp only []
  by_cases hf : (s.mem.perm a).frozen = true
  · simp [hf, (hfr a hf).symm]
  · simp [hf]

theorem writeBytes_read8_disjoint {V : Type} [VmMeta V] (m : Mem V) {base a : BitVec 64}
    (bs : List (BitVec 8))
    (hdisj : ∀ i < bs.length, a ≠ base + BitVec.ofNat 64 i) :
    (m.writeBytes base bs).read8 a = m.read8 a := by
  induction bs generalizing m base with
  | nil => rfl
  | cons b rest ih =>
    rw [Mem.writeBytes]
    have h0 : a ≠ base := by simpa using hdisj 0 (by simp)
    have hrest : ∀ i < rest.length, a ≠ (base + 1#64) + BitVec.ofNat 64 i := by
      intro i hi
      have hadd : base + 1#64 + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (i + 1) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      rw [hadd]; exact hdisj (i + 1) (by simp; omega)
    rw [ih _ hrest, write8_read8_ne m h0]

theorem read8_writeBytes_outside {V : Type} [VmMeta V] {m : Mem V} {base : BitVec 64}
    {bs : List (BitVec 8)} {addr : BitVec 64} (hFit : base.toNat + bs.length < 2 ^ 64)
    (hOut : addr.toNat < base.toNat ∨ base.toNat + bs.length ≤ addr.toNat) :
    (m.writeBytes base bs).read8 addr = m.read8 addr := by
  refine writeBytes_read8_disjoint m bs (fun i hi heq => ?_)
  have htn := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + i < 2 ^ 64 by omega)] at htn
  omega

theorem readBytes_len {V : Type} (m : Mem V) (addr : BitVec 64) (n : Nat) :
    (m.readBytes addr n).length = n := by
  induction n generalizing addr with
  | zero => rfl
  | succ k ih => simp [Mem.readBytes, ih]

theorem readBytes_getElem {V : Type} (m : Mem V) (addr : BitVec 64) (n idx : Nat) (hidx : idx < n) :
    (m.readBytes addr n)[idx]'(by rw [readBytes_len]; exact hidx) =
      m.read8 (addr + BitVec.ofNat 64 idx) := by
  induction n generalizing addr idx with
  | zero => omega
  | succ k ih =>
    cases idx with
    | zero => simp [Mem.readBytes]
    | succ idx' =>
      simp only [Mem.readBytes, List.getElem_cons_succ]
      rw [ih (addr + 1#64) idx' (by omega)]
      congr 1; rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp; omega

theorem bv64_add_add_ofNat (base : BitVec 64) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp

theorem bv64_add_ofNat_ne {base : BitVec 64} {a b : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    base + BitVec.ofNat 64 a ≠ base + BitVec.ofNat 64 b := fun heq => by
  have h1 : BitVec.ofNat 64 a = BitVec.ofNat 64 b := by
    have := congrArg (fun x => x - base) heq
    simpa [BitVec.add_comm] using this
  have h2 := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
  exact hne h2

-- ============================================================================
-- 3. Single-Instruction Stepping Rules (all `_start` instructions)
-- ============================================================================

theorem addWithCarry64_res_add (x y : BitVec 64) :
    (AddWithCarry64 x y false).1 = x + y := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]
  omega

theorem addWithCarry64_res_sub (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [↓reduceIte, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_not, BitVec.toNat_sub]
  have hx := x.isLt; have hy := y.isLt
  omega

private theorem addWithCarry64_sub_flags (x y : BitVec 64) :
    let ps := (AddWithCarry64 x (~~~y) true).2
    ps.z = (x == y) ∧ ps.c = decide (y.toNat ≤ x.toNat) := by
  dsimp only [AddWithCarry64]
  simp only [↓reduceIte]
  have hres : (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64 = x - y := by
    simpa [AddWithCarry64] using addWithCarry64_res_sub x y
  constructor
  · rw [hres]
    by_cases h : x = y
    · subst h; simp
    · have hne : x - y ≠ 0#64 := by
        intro h0
        have := congrArg (· + y) h0
        simp only [BitVec.sub_add_cancel, BitVec.zero_add] at this
        exact h this
      simp [beq_false_of_ne h, beq_false_of_ne hne]
  · simp only [BitVec.msb_eq_decide, BitVec.zeroExtend, BitVec.toNat_add, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat, BitVec.toNat_not]
    have hx := x.isLt; have hy := y.isLt
    by_cases hle : y.toNat ≤ x.toNat
    · simp only [hle, decide_true, decide_eq_true_eq]
      omega
    · simp only [hle, decide_false, decide_eq_false_iff_not]
      omega

theorem condHolds_after_cmp64 (x y : BitVec 64) :
    let ps := (AddWithCarry64 x (~~~y) true).2
    ConditionHolds .EQ ps = (x == y) ∧
    ConditionHolds .NE ps = (x != y) ∧
    ConditionHolds .CS ps = decide (y.toNat ≤ x.toNat) ∧
    ConditionHolds .CC ps = decide (x.toNat < y.toNat) ∧
    ConditionHolds .HI ps = decide (y.toNat < x.toNat) ∧
    ConditionHolds .LS ps = decide (x.toNat ≤ y.toNat) := by
  rcases addWithCarry64_sub_flags x y with ⟨hz, hc⟩
  dsimp only [ConditionHolds]
  rw [hz, hc]
  refine ⟨rfl, by cases h : (x == y) <;> simp [bne, h], rfl, ?_, ?_, ?_⟩
  · by_cases h : y.toNat ≤ x.toNat <;> simp [h, show (x.toNat < y.toNat) ↔ ¬(y.toNat ≤ x.toNat) by omega]
  · by_cases hlt : y.toNat < x.toNat
    · have hle : y.toNat ≤ x.toNat := by omega
      have hne : x ≠ y := by intro heq; subst heq; omega
      simp [hlt, hle, beq_false_of_ne hne]
    · by_cases heq : x = y
      · subst heq; simp [hlt]
      · have hgt : ¬ (y.toNat ≤ x.toNat) := by
          intro hle; apply heq; apply BitVec.eq_of_toNat_eq; omega
        simp [hlt, hgt]
  · by_cases hle : x.toNat ≤ y.toNat
    · by_cases heq : x = y
      · subst heq; simp
      · have hgt : ¬ (y.toNat ≤ x.toNat) := by
          intro h; apply heq; apply BitVec.eq_of_toNat_eq; omega
        simp [hle, hgt]
    · have hlt : y.toNat ≤ x.toNat := by omega
      have hne : x ≠ y := by intro heq; subst heq; omega
      simp [hle, hlt, beq_false_of_ne hne]

theorem conditionHolds_cs_false {i n : Nat} (hlt : i < n) (hn : n < 2 ^ 64) :
    ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 i) (~~~BitVec.ofNat 64 n) true).2 = false := by
  rw [(condHolds_after_cmp64 _ _).2.2.1]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt hn, decide_eq_false_iff_not]
  omega

theorem conditionHolds_cs_true_self (n : Nat) :
    ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 n) (~~~BitVec.ofNat 64 n) true).2 = true := by
  rw [(condHolds_after_cmp64 _ _).2.2.1]; simp

theorem conditionHolds_lt_zero :
    ConditionHolds .LT (AddWithCarry64 0#64 (~~~(0#12 : BitVec 12).zeroExtend 64) true).2 = false := by
  decide

-- ============================================================================
-- 3. Additional BitVec, Register, Word-Memory, Syscall-State & Linux FS Lemmas
-- ============================================================================

theorem bv64_sub_ofNat {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show a - b < 2 ^ 64 by omega)]
  omega

theorem readReg64_writeReg64_gpr {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (rd rx : BitVec 5) (v : BitVec 64) :
    (s.writeReg64 (.gpr rd) v).readReg64 (.gpr rx) =
      if rx == 31#5 then 0#64 else if rx == rd then v else s.readReg64 (.gpr rx) := by
  by_cases h31 : rx = 31#5
  · subst h31; simp [CpuState.readReg64]
  · have h31f : (rx == 31#5) = false := beq_false_of_ne h31
    by_cases heq : rx = rd
    · subst heq
      rw [readReg64_writeReg64_gpr_self s h31 v]; simp [h31f]
    · rw [readReg64_writeReg64_gpr_ne s heq v]; simp [h31f, beq_false_of_ne heq]

theorem read8_write32_ne (m : Arm64.Memory) {addr a : BitVec 64} (v : BitVec 32)
    (h : ∀ k < 4, a ≠ addr + BitVec.ofNat 64 k) :
    (m.write32 addr v).read8 a = m.read8 a := by
  unfold Mem.write32
  rw [write8_read8_ne _ (h 3 (by omega)), write8_read8_ne _ (h 2 (by omega)),
      write8_read8_ne _ (h 1 (by omega)), write8_read8_ne _ (by simpa using h 0 (by omega))]

theorem read8_write64_ne (m : Arm64.Memory) {addr a : BitVec 64} (v : BitVec 64)
    (h : ∀ k < 8, a ≠ addr + BitVec.ofNat 64 k) :
    (m.write64 addr v).read8 a = m.read8 a := by
  unfold Mem.write64
  rw [write8_read8_ne _ (h 7 (by omega)), write8_read8_ne _ (h 6 (by omega)),
      write8_read8_ne _ (h 5 (by omega)), write8_read8_ne _ (h 4 (by omega)),
      write8_read8_ne _ (h 3 (by omega)), write8_read8_ne _ (h 2 (by omega)),
      write8_read8_ne _ (h 1 (by omega)), write8_read8_ne _ (by simpa using h 0 (by omega))]

theorem read8_write64_at (m : Arm64.Memory) (addr : BitVec 64) (v : BitVec 64) {k : Nat} (hk : k < 8) :
    (m.write64 addr v).read8 (addr + BitVec.ofNat 64 k) = v.extractLsb' (8 * k) 8 := by
  have hne : ∀ i j : Nat, i < 8 → j < 8 → i ≠ j → addr + BitVec.ofNat 64 i ≠ addr + BitVec.ofNat 64 j := by
    intro i j hi hj hneq heq
    have h0 := congrArg (fun x => x - addr) heq
    rw [BitVec.add_comm addr, BitVec.add_sub_cancel, BitVec.add_comm addr, BitVec.add_sub_cancel] at h0
    have h1 := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)] at h1
    exact hneq h1
  unfold Mem.write64
  match k with
  | 0 =>
    simp only [Nat.mul_zero, BitVec.add_zero]
    rw [write8_read8_ne _ (by simp), write8_read8_ne _ (by simp), write8_read8_ne _ (by simp),
        write8_read8_ne _ (by simp), write8_read8_ne _ (by simp), write8_read8_ne _ (by simp),
        write8_read8_ne _ (by simp), write8_read8_self]
  | 1 =>
    rw [write8_read8_ne _ (hne 1 7 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 1 6 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 1 5 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 1 4 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 1 3 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 1 2 (by omega) (by omega) (by omega)),
        write8_read8_self]
  | 2 =>
    rw [write8_read8_ne _ (hne 2 7 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 2 6 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 2 5 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 2 4 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 2 3 (by omega) (by omega) (by omega)),
        write8_read8_self]
  | 3 =>
    rw [write8_read8_ne _ (hne 3 7 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 3 6 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 3 5 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 3 4 (by omega) (by omega) (by omega)),
        write8_read8_self]
  | 4 =>
    rw [write8_read8_ne _ (hne 4 7 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 4 6 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 4 5 (by omega) (by omega) (by omega)),
        write8_read8_self]
  | 5 =>
    rw [write8_read8_ne _ (hne 5 7 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 5 6 (by omega) (by omega) (by omega)),
        write8_read8_self]
  | 6 =>
    rw [write8_read8_ne _ (hne 6 7 (by omega) (by omega) (by omega)),
        write8_read8_self]
  | 7 => rw [write8_read8_self]
  | _ + 8 => omega

theorem read64_write64_self (m : Arm64.Memory) (addr v : BitVec 64) :
    (m.write64 addr v).read64 addr = v := by
  unfold Mem.read64
  rw [read8_write64_at m addr v (k := 0) (by omega),
      read8_write64_at m addr v (k := 1) (by omega),
      read8_write64_at m addr v (k := 2) (by omega),
      read8_write64_at m addr v (k := 3) (by omega),
      read8_write64_at m addr v (k := 4) (by omega),
      read8_write64_at m addr v (k := 5) (by omega),
      read8_write64_at m addr v (k := 6) (by omega),
      read8_write64_at m addr v (k := 7) (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h8 : i < 8
  · simp [h8]
  · by_cases h16 : i < 16
    · simp [h8, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · by_cases h24 : i < 24
      · simp [h8, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega, show 16 + (i - 8 - 8) = i by omega]
      · by_cases h32 : i < 32
        · simp [h8, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
            show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]
        · by_cases h40 : i < 40
          · simp [h8, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
              show ¬(i - 8 - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 - 8 < 8 by omega,
              show 32 + (i - 8 - 8 - 8 - 8) = i by omega]
          · by_cases h48 : i < 48
            · simp [h8, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
                show ¬(i - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 < 8) by omega,
                show i - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega]
            · by_cases h56 : i < 56
              · simp [h8, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                  show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
              · simp [h8, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega,
                  show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]

theorem read32_write64_lo (m : Arm64.Memory) (addr v : BitVec 64) :
    (m.write64 addr v).read32 addr = v.truncate 32 := by
  unfold Mem.read32
  rw [read8_write64_at m addr v (k := 0) (by omega),
      read8_write64_at m addr v (k := 1) (by omega),
      read8_write64_at m addr v (k := 2) (by omega),
      read8_write64_at m addr v (k := 3) (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.truncate, BitVec.getLsbD_setWidth, hi,
    decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8]
  · by_cases h16 : i < 16
    · simp [h8, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · by_cases h24 : i < 24
      · simp [h8, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega, show 16 + (i - 8 - 8) = i by omega]
      · simp [h8, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
          show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]

theorem read32_write64_hi (m : Arm64.Memory) (addr v : BitVec 64) :
    (m.write64 addr v).read32 (addr + 4#64) = v.extractLsb' 32 32 := by
  unfold Mem.read32
  have ha0 : addr + 4#64 + 0#64 = addr + BitVec.ofNat 64 4 := by simp
  have ha1 : addr + 4#64 + 1#64 = addr + BitVec.ofNat 64 5 := by rw [BitVec.add_assoc]; rfl
  have ha2 : addr + 4#64 + 2#64 = addr + BitVec.ofNat 64 6 := by rw [BitVec.add_assoc]; rfl
  have ha3 : addr + 4#64 + 3#64 = addr + BitVec.ofNat 64 7 := by rw [BitVec.add_assoc]; rfl
  rw [ha0, ha1, ha2, ha3,
      read8_write64_at m addr v (k := 4) (by omega),
      read8_write64_at m addr v (k := 5) (by omega),
      read8_write64_at m addr v (k := 6) (by omega),
      read8_write64_at m addr v (k := 7) (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8]
  · by_cases h16 : i < 16
    · simp [h8, show i - 8 < 8 by omega, show 40 + (i - 8) = 32 + i by omega]
    · by_cases h24 : i < 24
      · simp [h8, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega, show 48 + (i - 8 - 8) = 32 + i by omega]
      · simp [h8, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
          show i - 8 - 8 - 8 < 8 by omega, show 56 + (i - 8 - 8 - 8) = 32 + i by omega]

theorem bss_addr_ne_of_disjoint {a b : Nat} (hne : a ≠ b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact hne h

theorem read64_eq_of_read8 {m1 m2 : Arm64.Memory} {addr : BitVec 64}
    (h : ∀ k < 8, m1.read8 (addr + BitVec.ofNat 64 k) = m2.read8 (addr + BitVec.ofNat 64 k)) :
    m1.read64 addr = m2.read64 addr := by
  unfold Mem.read64
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
      h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

theorem read32_eq_of_read8 {m1 m2 : Arm64.Memory} {addr : BitVec 64}
    (h : ∀ k < 4, m1.read8 (addr + BitVec.ofNat 64 k) = m2.read8 (addr + BitVec.ofNat 64 k)) :
    m1.read32 addr = m2.read32 addr := by
  unfold Mem.read32
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]

theorem readBytes_eq_of_read8 {m1 m2 : Arm64.Memory} {addr : BitVec 64} {n : Nat}
    (h : ∀ k < n, m1.read8 (addr + BitVec.ofNat 64 k) = m2.read8 (addr + BitVec.ofNat 64 k)) :
    m1.readBytes addr n = m2.readBytes addr n := by
  induction n generalizing addr with
  | zero => rfl
  | succ k ih =>
    simp only [Mem.readBytes, List.cons.injEq]
    refine ⟨by simpa using h 0 (by omega), ih fun j hj => ?_⟩
    have hadd : addr + 1#64 + BitVec.ofNat 64 j = addr + BitVec.ofNat 64 (j + 1) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    rw [hadd]; exact h (j + 1) (by omega)

theorem readBytes_eq_of_read8_shifted {m1 m2 : Arm64.Memory} {a1 a2 : BitVec 64} {n : Nat}
    (h : ∀ k < n, m1.read8 (a1 + BitVec.ofNat 64 k) = m2.read8 (a2 + BitVec.ofNat 64 k)) :
    m1.readBytes a1 n = m2.readBytes a2 n := by
  induction n generalizing a1 a2 with
  | zero => rfl
  | succ k ih =>
    simp only [Mem.readBytes, List.cons.injEq]
    refine ⟨by simpa using h 0 (by omega), ih fun j hj => ?_⟩
    have hadd : ∀ a : BitVec 64, a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
      intro a; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    rw [hadd a1, hadd a2]; exact h (j + 1) (by omega)

theorem read64_extractLsb' (m : Arm64.Memory) (addr : BitVec 64) {k : Nat} (hk : k < 8) :
    (m.read64 addr).extractLsb' (8 * k) 8 = m.read8 (addr + BitVec.ofNat 64 k) := by
  unfold Mem.read64
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_append]
  match k with
  | 0 => simp [hi]
  | 1 => simp [hi, show ¬(8 + i < 8) by omega, show 8 + i - 8 = i by omega]
  | 2 =>
    simp [hi, show ¬(16 + i < 8) by omega, show ¬(16 + i - 8 < 8) by omega,
      show 16 + i - 8 - 8 = i by omega]
  | 3 =>
    simp [hi, show ¬(24 + i < 8) by omega, show ¬(24 + i - 8 < 8) by omega,
      show ¬(24 + i - 8 - 8 < 8) by omega, show 24 + i - 8 - 8 - 8 = i by omega]
  | 4 =>
    simp [hi, show ¬(32 + i < 8) by omega, show ¬(32 + i - 8 < 8) by omega,
      show ¬(32 + i - 8 - 8 < 8) by omega, show ¬(32 + i - 8 - 8 - 8 < 8) by omega,
      show 32 + i - 8 - 8 - 8 - 8 = i by omega]
  | 5 =>
    simp [hi, show ¬(40 + i < 8) by omega, show ¬(40 + i - 8 < 8) by omega,
      show ¬(40 + i - 8 - 8 < 8) by omega, show ¬(40 + i - 8 - 8 - 8 < 8) by omega,
      show ¬(40 + i - 8 - 8 - 8 - 8 < 8) by omega, show 40 + i - 8 - 8 - 8 - 8 - 8 = i by omega]
  | 6 =>
    simp [hi, show ¬(48 + i < 8) by omega, show ¬(48 + i - 8 < 8) by omega,
      show ¬(48 + i - 8 - 8 < 8) by omega, show ¬(48 + i - 8 - 8 - 8 < 8) by omega,
      show ¬(48 + i - 8 - 8 - 8 - 8 < 8) by omega, show ¬(48 + i - 8 - 8 - 8 - 8 - 8 < 8) by omega,
      show 48 + i - 8 - 8 - 8 - 8 - 8 - 8 = i by omega]
  | 7 =>
    simp [hi, show ¬(56 + i < 8) by omega, show ¬(56 + i - 8 < 8) by omega,
      show ¬(56 + i - 8 - 8 < 8) by omega, show ¬(56 + i - 8 - 8 - 8 < 8) by omega,
      show ¬(56 + i - 8 - 8 - 8 - 8 < 8) by omega, show ¬(56 + i - 8 - 8 - 8 - 8 - 8 < 8) by omega,
      show ¬(56 + i - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega,
      show 56 + i - 8 - 8 - 8 - 8 - 8 - 8 - 8 = i by omega]
  | _ + 8 => omega

theorem read64_write64_disjoint (m : Arm64.Memory) {a b : Nat} (v : BitVec 64)
    (hdisj : a + 8 ≤ b ∨ b + 8 ≤ a) (ha : a + 8 < 2 ^ 64) (hb : b + 8 < 2 ^ 64) :
    (m.write64 (BitVec.ofNat 64 a) v).read64 (BitVec.ofNat 64 b) = m.read64 (BitVec.ofNat 64 b) := by
  have hadd : ∀ x y : Nat, BitVec.ofNat 64 x + BitVec.ofNat 64 y = BitVec.ofNat 64 (x + y) := fun x y =>
    BitVec.eq_of_toNat_eq (by simp [Nat.add_mod])
  apply read64_eq_of_read8; intro i hi
  rw [hadd]
  apply read8_write64_ne; intro k hk
  rw [hadd]
  exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)

theorem isStdioClosed_of_zero {fs : AsmCore.FsState} (h : fs.stdioClosed = 0#3) (fd : BitVec 64) :
    fs.isStdioClosed fd = false := by
  unfold AsmCore.FsState.isStdioClosed
  rw [h]; simp

theorem hasClosedFreeStdioSlot_of_zero {fs : AsmCore.FsState} (h : fs.stdioClosed = 0#3) :
    fs.hasClosedFreeStdioSlot = false := by
  unfold AsmCore.FsState.hasClosedFreeStdioSlot
  simp [isStdioClosed_of_zero h]

private theorem find?_range_first {p : Nat → Bool} {n k : Nat} (hk : k < n)
    (hprev : ∀ i < k, p i = false) (hkTrue : p k = true) :
    (List.range n).find? p = some k := by
  have hgen : ∀ (len start : Nat), start ≤ k → k < start + len →
      (List.range' start len).find? p = some k := by
    intro len
    induction len with
    | zero => intro _ _ hlt; omega
    | succ m ih =>
      intro start hle hlt
      rw [List.range'_succ, List.find?_cons]
      by_cases heq : start = k
      · subst heq; simp [hkTrue]
      · simp only [hprev start (by omega)]
        exact ih (start + 1) (by omega) (by omega)
  rw [List.range_eq_range']
  exact hgen n 0 (Nat.zero_le _) (by simpa using hk)

theorem allocFd_eq_of_prefix {fs : AsmCore.FsState} {k : Nat}
    (hk : 3 + k < AsmCore.FsState.maxOpenFds)
    (hocc : ∀ j < k, fs.fds (BitVec.ofNat 64 (3 + j)) ≠ none)
    (hfree : fs.fds (BitVec.ofNat 64 (3 + k)) = none) :
    fs.allocFd = some (BitVec.ofNat 64 (3 + k)) := by
  unfold AsmCore.FsState.allocFd AsmCore.FsState.allocFdFrom
  have hge : ¬ (3 ≥ AsmCore.FsState.maxOpenFds) := by unfold AsmCore.FsState.maxOpenFds; omega
  simp only [hge, ↓reduceIte]
  have hfind : (List.range (AsmCore.FsState.maxOpenFds - 3)).find?
      (fun i => fs.fds (BitVec.ofNat 64 (i + 3)) == none) = some k := by
    apply find?_range_first (by omega)
    · intro i hi
      cases hf : fs.fds (BitVec.ofNat 64 (i + 3)) with
      | none => exact absurd (by rwa [Nat.add_comm] at hf) (hocc i hi)
      | some _ => rfl
    · rw [Nat.add_comm k 3, hfree]; rfl
  rw [hfind]; simp [Nat.add_comm]

theorem setFd_fds_eq (fs : AsmCore.FsState) (fd a : BitVec 64) (v : Option AsmCore.FdEntry) :
    (fs.setFd fd v).fds a = if a == fd then v else fs.fds a := rfl

@[simp] theorem setPC_readReg64 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (p : BitVec 64) (r : Reg) :
    (s.setPC p).readReg64 r = s.readReg64 r := rfl
@[simp] theorem setMem_readReg64 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (m : Mem VmExt) (r : Reg) :
    (s.setMem m).readReg64 r = s.readReg64 r := rfl
@[simp] theorem setPState_readReg64 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (ps : PState) (r : Reg) :
    (s.setPState ps).readReg64 r = s.readReg64 r := rfl
@[simp] theorem setPC_pc {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (p : BitVec 64) : (s.setPC p).pc = p := rfl
@[simp] theorem setPC_mem {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (p : BitVec 64) : (s.setPC p).mem = s.mem := rfl
@[simp] theorem setPC_os {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (p : BitVec 64) : (s.setPC p).os = s.os := rfl
@[simp] theorem setPC_status {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (p : BitVec 64) : (s.setPC p).status = s.status := rfl
@[simp] theorem setMem_pc {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (m : Mem VmExt) : (s.setMem m).pc = s.pc := rfl
@[simp] theorem setMem_mem {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (m : Mem VmExt) : (s.setMem m).mem = m := rfl
@[simp] theorem setMem_os {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (m : Mem VmExt) : (s.setMem m).os = s.os := rfl
@[simp] theorem setMem_status {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (m : Mem VmExt) : (s.setMem m).status = s.status := rfl
@[simp] theorem setPState_pc {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (ps : PState) : (s.setPState ps).pc = s.pc := rfl
@[simp] theorem setPState_mem {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (ps : PState) : (s.setPState ps).mem = s.mem := rfl
@[simp] theorem setPState_os {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (ps : PState) : (s.setPState ps).os = s.os := rfl
@[simp] theorem setPState_status {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (ps : PState) : (s.setPState ps).status = s.status := rfl
@[simp] theorem writeReg64_pc {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : Reg) (v : BitVec 64) : (s.writeReg64 r v).pc = s.pc := by
  cases r <;> rfl
@[simp] theorem writeReg64_mem {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : Reg) (v : BitVec 64) : (s.writeReg64 r v).mem = s.mem := by
  cases r <;> rfl
@[simp] theorem writeReg64_os {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : Reg) (v : BitVec 64) : (s.writeReg64 r v).os = s.os := by
  cases r <;> rfl
@[simp] theorem writeReg64_status {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : Reg) (v : BitVec 64) : (s.writeReg64 r v).status = s.status := by
  cases r <;> rfl

theorem bv64_fd_trunc_nonneg {n : Nat} (hn : n < 2 ^ 31) :
    ((BitVec.ofNat 64 n).truncate 32).slt 0#32 = false := by
  rw [BitVec.slt_eq_decide]
  simp only [BitVec.truncate, BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega),
    show 2 * n < 2 ^ 32 by omega, ↓reduceIte, decide_eq_false_iff_not]; omega

/-- Non-duplicating post-syscall `Arm64.State` returning `ret` in `x0` at `nextPc`. -/
@[expose] public def syscallRetState (cpu : Arm64.State) (m : Arm64.Memory) (os : AsmCore.LinuxOsState)
    (ret : BitVec 64) (sve' : SveState) (nextPc : BitVec 64) : Arm64.State :=
  { cpu with regs := cpu.regs.write 0#5 ret, pc := nextPc, mem := m, os := os, sve := sve' }

@[simp] theorem syscallRetState_pc (cpu : Arm64.State) (m : Arm64.Memory) (os : AsmCore.LinuxOsState)
    (ret : BitVec 64) (sve' : SveState) (p : BitVec 64) :
    (syscallRetState cpu m os ret sve' p).pc = p := rfl

@[simp] theorem syscallRetState_mem (cpu : Arm64.State) (m : Arm64.Memory) (os : AsmCore.LinuxOsState)
    (ret : BitVec 64) (sve' : SveState) (p : BitVec 64) :
    (syscallRetState cpu m os ret sve' p).mem = m := rfl

@[simp] theorem syscallRetState_os (cpu : Arm64.State) (m : Arm64.Memory) (os : AsmCore.LinuxOsState)
    (ret : BitVec 64) (sve' : SveState) (p : BitVec 64) :
    (syscallRetState cpu m os ret sve' p).os = os := rfl

@[simp] theorem syscallRetState_status (cpu : Arm64.State) (m : Arm64.Memory) (os : AsmCore.LinuxOsState)
    (ret : BitVec 64) (sve' : SveState) (p : BitVec 64) :
    (syscallRetState cpu m os ret sve' p).status = cpu.status := rfl

theorem syscallRetState_readReg64 (cpu : Arm64.State) (m : Arm64.Memory) (os : AsmCore.LinuxOsState)
    (ret : BitVec 64) (sve' : SveState) (p : BitVec 64) (rx : BitVec 5) :
    (syscallRetState cpu m os ret sve' p).readReg64 (.gpr rx) =
      if rx == 31#5 then 0#64 else if rx == 0#5 then ret else cpu.readReg64 (.gpr rx) := by
  by_cases h31 : rx = 31#5
  · subst h31; simp [CpuState.readReg64]
  · have h31f : (rx == 31#5) = false := beq_false_of_ne h31
    by_cases h0 : rx = 0#5
    · subst h0; simp [syscallRetState, CpuState.readReg64, RegFile.read, RegFile.write]
    · simp [syscallRetState, CpuState.readReg64, RegFile.read, RegFile.write, h0, h31f, beq_false_of_ne h0]

end Vane.Proofs.Elf.StepRules
