module

public import Arm64.Trusted.ISA.Decode
public import Vane.Elf.AArch64Emit
import all Vane.Elf.AArch64Emit

public section

/-!
# AArch64 Encoding & Assembly Decode Proofs (`Vane.Proofs.Elf.Decode`)

Proves kernel-checked round-trip decode soundness for all 22 `AsmInstr` constructors in
`Vane.Elf.AArch64Emit` against `Arm64.decode` (`Arm64.Trusted.ISA.Decode`), byte-slice
correspondence for `encodeInstrs`, and structural chunked-assembly lemmas reused by
`Vane.Proofs.Elf.ServerDecode`.
-/

namespace Vane.Proofs.Elf.Decode

open Arm64
open Vane.Elf.AArch64

-- ============================================================================
-- 1. Pure BitVec Field-Disjointness & Little-Endian Reassembly Lemmas
-- ============================================================================

private theorem bv_getLsbD_ge_false {n : Nat} (x : BitVec n) (k : Nat) (h : n ≤ k) :
    x.getLsbD k = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) h))

private theorem bv32_and_zeroExtend_shiftLeft_eq_zero {n : Nat}
    (mask : BitVec 32) (shift : Nat) (x : BitVec n)
    (h : mask &&& ((BitVec.allOnes n).zeroExtend 32 <<< shift) = 0#32) :
    mask &&& (x.zeroExtend 32 <<< shift) = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbit := congrArg (fun v => v.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, BitVec.getLsbD_zero] at hbit ⊢
  by_cases hm : mask.getLsbD i = true
  · simp only [hm, Bool.true_and] at hbit ⊢
    by_cases hsi : shift ≤ i
    · have hnotlt : ¬ (i < shift) := by omega
      have hsub32 : i - shift < 32 := by omega
      simp only [hi, hnotlt, hsub32, decide_true, decide_false, Bool.not_false,
        Bool.true_and, Bool.and_true] at hbit ⊢
      have hge : ¬ (i - shift < n) := by
        intro hlt
        simp [hlt] at hbit
      exact bv_getLsbD_ge_false x (i - shift) (by omega)
    · have hlt : i < shift := by omega
      simp [hlt]
  · simp [hm]

private theorem bv32_zeroExtend_shiftLeft_and_eq_zero {n : Nat}
    (mask : BitVec 32) (shift : Nat) (x : BitVec n)
    (h : ((BitVec.allOnes n).zeroExtend 32 <<< shift) &&& mask = 0#32) :
    (x.zeroExtend 32 <<< shift) &&& mask = 0#32 := by
  rw [BitVec.and_comm]
  rw [BitVec.and_comm] at h
  exact bv32_and_zeroExtend_shiftLeft_eq_zero mask shift x h

private theorem bv32_zeroExtend_and_eq_zero {n : Nat}
    (mask : BitVec 32) (x : BitVec n)
    (h : (BitVec.allOnes n).zeroExtend 32 &&& mask = 0#32) :
    x.zeroExtend 32 &&& mask = 0#32 := by
  have h' : ((BitVec.allOnes n).zeroExtend 32 <<< 0) &&& mask = 0#32 := by simpa using h
  simpa using bv32_zeroExtend_shiftLeft_and_eq_zero mask 0 x h'

private theorem bv32_or_and_eq_left {a b m : BitVec 32} (hb : b &&& m = 0#32) :
    (a ||| b) &&& m = a &&& m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbi := congrArg (fun v => v.getLsbD i) hb
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hbi ⊢
  cases hm : m.getLsbD i <;> simp [hm] at hbi ⊢
  simp [hbi]

private theorem bv32_getLsbD_zeroExtend_shiftLeft_false {n : Nat}
    (shift k : Nat) (x : BitVec n) (h : k < shift ∨ shift + n ≤ k) :
    (x.zeroExtend 32 <<< shift).getLsbD k = false := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hk : k < 32
  · by_cases hsk : shift ≤ k
    · have hnotlt : ¬ (k < shift) := by omega
      have hsub32 : k - shift < 32 := by omega
      simp only [hk, hnotlt, hsub32, decide_true, decide_false, Bool.not_false,
        Bool.true_and, Bool.and_true, BitVec.getLsbD_setWidth]
      exact bv_getLsbD_ge_false x (k - shift) (by omega)
    · have hlt : k < shift := by omega
      simp [hlt]
  · simp [hk]

private theorem bv32_getLsbD_zeroExtend_false {n : Nat}
    (k : Nat) (x : BitVec n) (h : n ≤ k) :
    (x.zeroExtend 32).getLsbD k = false := by
  simpa using bv32_getLsbD_zeroExtend_shiftLeft_false 0 k x (Or.inr (by omega))

private theorem bv32_extractLsb'_or (a b : BitVec 32) (start len : Nat) :
    (a ||| b).extractLsb' start len = a.extractLsb' start len ||| b.extractLsb' start len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_or, hi]

private theorem bv32_extractLsb'_zeroExtend_shiftLeft_zero {n : Nat}
    (shift start len : Nat) (x : BitVec n)
    (h : start + len ≤ shift ∨ shift + n ≤ start) :
    (x.zeroExtend 32 <<< shift).extractLsb' start len = 0#len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero]
  simp only [hi, decide_true, Bool.true_and]
  exact bv32_getLsbD_zeroExtend_shiftLeft_false shift (start + i) x (by omega)

private theorem bv32_extractLsb'_zeroExtend_zero {n : Nat}
    (start len : Nat) (x : BitVec n) (h : n ≤ start) :
    (x.zeroExtend 32).extractLsb' start len = 0#len := by
  simpa using bv32_extractLsb'_zeroExtend_shiftLeft_zero 0 start len x (Or.inr (by omega))

private theorem bv32_extractLsb'_zeroExtend_shiftLeft_self {n : Nat}
    (shift : Nat) (x : BitVec n) (h : shift + n ≤ 32) :
    (x.zeroExtend 32 <<< shift).extractLsb' shift n = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  have hlt32 : shift + i < 32 := by omega
  have hnotlt : ¬ (shift + i < shift) := by omega
  have hsub : shift + i - shift = i := by omega
  have hi32 : i < 32 := by omega
  simp [hi, hlt32, hnotlt, hsub, hi32]

private theorem bv32_extractLsb'_zeroExtend_self {n : Nat}
    (x : BitVec n) (h : n ≤ 32) :
    (x.zeroExtend 32).extractLsb' 0 n = x := by
  simpa using bv32_extractLsb'_zeroExtend_shiftLeft_self 0 x (by omega)

private theorem and_ne_of_submask {w m sub a b : BitVec 32}
    (hw : w &&& m = a)
    (hsub : sub &&& m = m)
    (hne : a ≠ b &&& m) :
    (w &&& sub == b) = false := by
  apply beq_false_of_ne
  intro heq
  have h1 := congrArg (· &&& m) heq
  rw [BitVec.and_assoc, hsub, hw] at h1
  exact hne h1

private theorem and_eq_true_of_eq {w m a : BitVec 32} (hw : w &&& m = a) :
    (w &&& m == a) = true := by
  rw [hw]; exact beq_self_eq_true a

private theorem eq_false_of_mask {w m a b : BitVec 32}
    (hw : w &&& m = a) (hne : a ≠ b &&& m) :
    (w == b) = false := by
  apply beq_false_of_ne
  intro heq
  have h1 := congrArg (· &&& m) heq
  rw [hw] at h1
  exact hne h1

private theorem bv32_or4_rot (a b c d : BitVec 32) :
    ((a ||| b) ||| c) ||| d = ((a ||| c) ||| d) ||| b := by
  apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_or]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> cases d.getLsbD i <;> rfl

private theorem bv32_or4_mid (a b c d : BitVec 32) :
    ((a ||| b) ||| c) ||| d = ((a ||| c) ||| b) ||| d := by
  apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_or]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> cases d.getLsbD i <;> rfl

/-- Shared exclusion predicate for the 6 top-of-decoder fixed-pattern branches
    (`NOP`, `SVC`, `BRK`, `HINT`, `UDF`, `DC ZVA`). -/
private structure NotPrefix6 (w : BitVec 32) : Prop where
  nop  : (w == 0xd503201f#32) = false
  svc  : (w &&& 0xffe0001f#32 == 0xd4000001#32) = false
  brk  : (w &&& 0xffe0001f#32 == 0xd4200000#32) = false
  hint : (w &&& 0xfffff01f#32 == 0xd503201f#32) = false
  udf  : (w &&& 0xffff0000#32 == 0x00000000#32) = false
  zva  : (w &&& 0xffffffe0#32 == 0xd50b7420#32) = false

private theorem bv32_or3_and {n1 n2 n3 : Nat} {base m : BitVec 32} {s1 s2 : Nat}
    {x1 : BitVec n1} {x2 : BitVec n2} {x3 : BitVec n3}
    (h1 : ((BitVec.allOnes n1).zeroExtend 32 <<< s1) &&& m = 0#32)
    (h2 : ((BitVec.allOnes n2).zeroExtend 32 <<< s2) &&& m = 0#32)
    (h3 : (BitVec.allOnes n3).zeroExtend 32 &&& m = 0#32) :
    (base ||| (x1.zeroExtend 32 <<< s1) ||| (x2.zeroExtend 32 <<< s2) ||| x3.zeroExtend 32) &&& m =
      base &&& m := by
  rw [bv32_or_and_eq_left (bv32_zeroExtend_and_eq_zero _ _ h3),
      bv32_or_and_eq_left (bv32_zeroExtend_shiftLeft_and_eq_zero _ _ _ h2),
      bv32_or_and_eq_left (bv32_zeroExtend_shiftLeft_and_eq_zero _ _ _ h1)]

private theorem bv32_or4_and {n1 n2 n3 n4 : Nat} {base m : BitVec 32} {s1 s2 s3 : Nat}
    {x1 : BitVec n1} {x2 : BitVec n2} {x3 : BitVec n3} {x4 : BitVec n4}
    (h1 : ((BitVec.allOnes n1).zeroExtend 32 <<< s1) &&& m = 0#32)
    (h2 : ((BitVec.allOnes n2).zeroExtend 32 <<< s2) &&& m = 0#32)
    (h3 : ((BitVec.allOnes n3).zeroExtend 32 <<< s3) &&& m = 0#32)
    (h4 : (BitVec.allOnes n4).zeroExtend 32 &&& m = 0#32) :
    (base ||| (x1.zeroExtend 32 <<< s1) ||| (x2.zeroExtend 32 <<< s2) |||
      (x3.zeroExtend 32 <<< s3) ||| x4.zeroExtend 32) &&& m = base &&& m := by
  rw [bv32_or_and_eq_left (bv32_zeroExtend_and_eq_zero _ _ h4),
      bv32_or_and_eq_left (bv32_zeroExtend_shiftLeft_and_eq_zero _ _ _ h3),
      bv32_or_and_eq_left (bv32_zeroExtend_shiftLeft_and_eq_zero _ _ _ h2),
      bv32_or_and_eq_left (bv32_zeroExtend_shiftLeft_and_eq_zero _ _ _ h1)]

private theorem submask_eq {w m m' a : BitVec 32} (hw : w &&& m = a) (hsub : m &&& m' = m') :
    w &&& m' = a &&& m' := by
  have := congrArg (· &&& m') hw
  rwa [BitVec.and_assoc, hsub] at this

private theorem notPrefix6_of_mask {w m a : BitVec 32} (hw : w &&& m = a)
    (h1 : 0xffe0001f#32 &&& m = m) (h2 : 0xfffff01f#32 &&& m = m)
    (h3 : 0xffff0000#32 &&& m = m) (h4 : 0xffffffe0#32 &&& m = m)
    (hnop : a ≠ 0xd503201f#32 &&& m) (hsvc : a ≠ 0xd4000001#32 &&& m)
    (hbrk : a ≠ 0xd4200000#32 &&& m) (hhint : a ≠ 0xd503201f#32 &&& m)
    (hudf : a ≠ 0x00000000#32 &&& m) (hzva : a ≠ 0xd50b7420#32 &&& m) :
    NotPrefix6 w :=
  ⟨eq_false_of_mask hw hnop, and_ne_of_submask hw h1 hsvc, and_ne_of_submask hw h1 hbrk,
   and_ne_of_submask hw h2 hhint, and_ne_of_submask hw h3 hudf, and_ne_of_submask hw h4 hzva⟩

/-- Shared exclusion predicate for the 6 DP-immediate branches (`ADR`, `ADDSUB`, `LOG`, `MOVW`, `BFM`, `EXTR`). -/
private structure NotDpImm (w : BitVec 32) : Prop where
  adr : (w &&& 0x1f000000#32 == 0x10000000#32) = false
  a23 : (w &&& 0x1f800000#32 == 0x11000000#32) = false
  b23 : (w &&& 0x1f800000#32 == 0x12000000#32) = false
  c23 : (w &&& 0x1f800000#32 == 0x12800000#32) = false
  d23 : (w &&& 0x1f800000#32 == 0x13000000#32) = false
  e23 : (w &&& 0x7f800000#32 == 0x13800000#32) = false

private theorem notDpImm_of_mask {w m a : BitVec 32} (hw : w &&& m = a)
    (h0 : 0x1f000000#32 &&& m = m) (h1 : 0x1f800000#32 &&& m = m) (h2 : 0x7f800000#32 &&& m = m)
    (ha : a ≠ 0x10000000#32 &&& m) (hb : a ≠ 0x11000000#32 &&& m) (hc : a ≠ 0x12000000#32 &&& m)
    (hd : a ≠ 0x12800000#32 &&& m) (he : a ≠ 0x13000000#32 &&& m) (hf : a ≠ 0x13800000#32 &&& m) :
    NotDpImm w :=
  ⟨and_ne_of_submask hw h0 ha, and_ne_of_submask hw h1 hb, and_ne_of_submask hw h1 hc,
   and_ne_of_submask hw h1 hd, and_ne_of_submask hw h1 he, and_ne_of_submask hw h2 hf⟩

-- ============================================================================
-- 2. Translation from `AsmCond` / `AsmInstr` to `Arm64.CondCode` / `Arm64.Instr`
-- ============================================================================

/-- Exact `Arm64.CondCode` corresponding to each `AsmCond`. -/
@[expose] def asmCondToArm64 : AsmCond → Arm64.CondCode
  | .eq => .EQ
  | .ne => .NE
  | .hs => .CS
  | .lo => .CC
  | .hi => .HI
  | .ls => .LS
  | .lt => .LT
  | .le => .LE

theorem condCode_ofBits_asmCond (c : AsmCond) :
    Arm64.CondCode.ofBits c.bits = asmCondToArm64 c := by
  cases c <;> rfl

/-- Exact `Arm64.Instr` decoded from `encodeInstr i`. -/
@[expose] def asmInstrToArm64 : AsmInstr → Arm64.Instr
  | .movz64 rd imm16 hw => .moveWide .W64 .MOVZ (Reg.fromZRBits rd) imm16 (hw.toNat * 16)
  | .movk64 rd imm16 hw => .moveWide .W64 .MOVK (Reg.fromZRBits rd) imm16 (hw.toNat * 16)
  | .movn64 rd imm16 hw => .moveWide .W64 .MOVN (Reg.fromZRBits rd) imm16 (hw.toNat * 16)
  | .movReg64 rd rm => .logicalShift .W64 .ORR (Reg.fromZRBits rd) .xzr (Reg.fromZRBits rm) .LSL 0
  | .addImm64 rd rn imm12 => .addSubImm .W64 .ADD (Reg.fromSPBits rd) (Reg.fromSPBits rn) imm12 false
  | .subImm64 rd rn imm12 => .addSubImm .W64 .SUB (Reg.fromSPBits rd) (Reg.fromSPBits rn) imm12 false
  | .addRegLsl64 rd rn rm sh => .addSubShift .W64 .ADD (Reg.fromZRBits rd) (Reg.fromZRBits rn) (Reg.fromZRBits rm) .LSL sh.toNat
  | .subReg64 rd rn rm => .addSubShift .W64 .SUB (Reg.fromZRBits rd) (Reg.fromZRBits rn) (Reg.fromZRBits rm) .LSL 0
  | .andReg64 rd rn rm => .logicalShift .W64 .AND (Reg.fromZRBits rd) (Reg.fromZRBits rn) (Reg.fromZRBits rm) .LSL 0
  | .eorReg64 rd rn rm => .logicalShift .W64 .EOR (Reg.fromZRBits rd) (Reg.fromZRBits rn) (Reg.fromZRBits rm) .LSL 0
  | .mvn64 rd rm => .logicalShift .W64 .ORN (Reg.fromZRBits rd) .xzr (Reg.fromZRBits rm) .LSL 0
  | .mul64 rd rn rm => .dataProc3 .W64 .MADD (Reg.fromZRBits rd) (Reg.fromZRBits rn) (Reg.fromZRBits rm) .xzr
  | .cmpImm64 rn imm12 => .addSubImm .W64 .SUBS .xzr (Reg.fromSPBits rn) imm12 false
  | .cmpReg64 rn rm => .addSubShift .W64 .SUBS .xzr (Reg.fromZRBits rn) (Reg.fromZRBits rm) .LSL 0
  | .ldr64Imm rt rn imm12 => .ldr .W64 .X64 false (Reg.fromZRBits rt) (.Offset (Reg.fromSPBits rn) (imm12.zeroExtend 64 <<< 3))
  | .str64Imm rt rn imm12 => .str .X64 (Reg.fromZRBits rt) (.Offset (Reg.fromSPBits rn) (imm12.zeroExtend 64 <<< 3))
  | .ldr32Imm rt rn imm12 => .ldr .W32 .W32 false (Reg.fromZRBits rt) (.Offset (Reg.fromSPBits rn) (imm12.zeroExtend 64 <<< 2))
  | .str32Imm rt rn imm12 => .str .W32 (Reg.fromZRBits rt) (.Offset (Reg.fromSPBits rn) (imm12.zeroExtend 64 <<< 2))
  | .ldrhImm rt rn imm12 => .ldr .W32 .H16 false (Reg.fromZRBits rt) (.Offset (Reg.fromSPBits rn) (imm12.zeroExtend 64 <<< 1))
  | .strhImm rt rn imm12 => .str .H16 (Reg.fromZRBits rt) (.Offset (Reg.fromSPBits rn) (imm12.zeroExtend 64 <<< 1))
  | .ldrbImm rt rn imm12 => .ldr .W32 .B8 false (Reg.fromZRBits rt) (.Offset (Reg.fromSPBits rn) (imm12.zeroExtend 64))
  | .strbImm rt rn imm12 => .str .B8 (Reg.fromZRBits rt) (.Offset (Reg.fromSPBits rn) (imm12.zeroExtend 64))
  | .b imm26 => .b (imm26.signExtend 64 <<< 2)
  | .bl imm26 => .bl (imm26.signExtend 64 <<< 2)
  | .ret => .ret (Reg.gpr 30#5)
  | .bCond cond imm19 => .bCond (asmCondToArm64 cond) (imm19.signExtend 64 <<< 2)
  | .cbz64 rt imm19 => .cbz .W64 false (Reg.fromZRBits rt) (imm19.signExtend 64 <<< 2)
  | .cbnz64 rt imm19 => .cbz .W64 true (Reg.fromZRBits rt) (imm19.signExtend 64 <<< 2)
  | .svc0 => .system false 0#16

-- ============================================================================
-- 3. Decode Lemmas for All 19 `AsmInstr` Constructors
-- ============================================================================

private theorem decode_moveWide_common (base : BitVec 32) (opcVal : Nat) (op : MoveWideOp)
    (rd : Gpr) (imm16 : BitVec 16) (hw : BitVec 2)
    (hMask23 : base &&& 0x1f800000#32 = 0x12800000#32) (hMask24 : base &&& 0x1f000000#32 = 0x12000000#32)
    (hSf : base.getLsbD 31 = true) (hOpc : (base.extractLsb' 29 2).toNat = opcVal)
    (hBase21 : base.extractLsb' 21 2 = 0#2) (hBase5 : base.extractLsb' 5 16 = 0#16)
    (hBase0 : base.extractLsb' 0 5 = 0#5)
    (hOp : (match opcVal with
            | 0 => some (Instr.moveWide .W64 .MOVN (Reg.fromZRBits rd) imm16 (hw.toNat * 16))
            | 2 => some (Instr.moveWide .W64 .MOVZ (Reg.fromZRBits rd) imm16 (hw.toNat * 16))
            | 3 => some (Instr.moveWide .W64 .MOVK (Reg.fromZRBits rd) imm16 (hw.toNat * 16))
            | _ => none) = some (.moveWide .W64 op (Reg.fromZRBits rd) imm16 (hw.toNat * 16))) :
    Arm64.decode (base ||| (hw.zeroExtend 32 <<< 21) ||| (imm16.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32) =
      some (.moveWide .W64 op (Reg.fromZRBits rd) imm16 (hw.toNat * 16)) := by
  let w := base ||| (hw.zeroExtend 32 <<< 21) ||| (imm16.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32
  have h23 : w &&& 0x1f800000#32 = 0x12800000#32 := (bv32_or3_and rfl rfl rfl).trans hMask23
  have h24 : w &&& 0x1f000000#32 = 0x12000000#32 := (bv32_or3_and rfl rfl rfl).trans hMask24
  have hp := notPrefix6_of_mask h23 rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hAdr := and_ne_of_submask h24 (sub := 0x1f000000#32) (b := 0x10000000#32) rfl (by decide)
  have h23a := and_ne_of_submask h23 (sub := 0x1f800000#32) (b := 0x11000000#32) rfl (by decide)
  have h23b := and_ne_of_submask h23 (sub := 0x1f800000#32) (b := 0x12000000#32) rfl (by decide)
  have h23c := and_eq_true_of_eq h23
  have hSfW : w.getLsbD 31 = true := by simp only [w, BitVec.getLsbD_or, hSf, Bool.true_or]
  have hOpcW : (w.extractLsb' 29 2).toNat = opcVal := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_zero 29 2 rd (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 5 29 2 imm16 (Or.inr (by omega)),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 21 29 2 hw (Or.inr (by omega)), BitVec.or_zero, hOpc]
  have hHwW : (w.extractLsb' 21 2).toNat = hw.toNat := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_zero 21 2 rd (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 5 21 2 imm16 (Or.inr (by omega)),
      bv32_extractLsb'_zeroExtend_shiftLeft_self 21 hw (by omega), hBase21, BitVec.zero_or, BitVec.or_zero]
  have hImmW : w.extractLsb' 5 16 = imm16 := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_zero 5 16 rd (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_self 5 imm16 (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 21 5 16 hw (Or.inl (by omega)), hBase5, BitVec.zero_or, BitVec.or_zero]
  have hRdW : w.extractLsb' 0 5 = rd := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_self rd (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 5 0 5 imm16 (Or.inl (by omega)),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 21 0 5 hw (Or.inl (by omega)), hBase0, BitVec.zero_or]
  change Arm64.decode w = _; unfold Arm64.decode
  simp only [hp.nop, hp.svc, hp.brk, hp.hint, hp.udf, hp.zva, hAdr, h23a, h23b, h23c, hSfW, hOpcW,
    hHwW, hImmW, hRdW, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_true, RegWidth.ofBool]
  exact hOp

theorem decode_movz64 (rd : Gpr) (imm16 : BitVec 16) (hw : BitVec 2) :
    Arm64.decode (encodeInstr (.movz64 rd imm16 hw)) =
      some (.moveWide .W64 .MOVZ (Reg.fromZRBits rd) imm16 (hw.toNat * 16)) :=
  decode_moveWide_common 0xd2800000#32 2 .MOVZ rd imm16 hw rfl rfl rfl rfl rfl rfl rfl rfl

theorem decode_movk64 (rd : Gpr) (imm16 : BitVec 16) (hw : BitVec 2) :
    Arm64.decode (encodeInstr (.movk64 rd imm16 hw)) =
      some (.moveWide .W64 .MOVK (Reg.fromZRBits rd) imm16 (hw.toNat * 16)) :=
  decode_moveWide_common 0xf2800000#32 3 .MOVK rd imm16 hw rfl rfl rfl rfl rfl rfl rfl rfl

theorem decode_movn64 (rd : Gpr) (imm16 : BitVec 16) (hw : BitVec 2) :
    Arm64.decode (encodeInstr (.movn64 rd imm16 hw)) =
      some (.moveWide .W64 .MOVN (Reg.fromZRBits rd) imm16 (hw.toNat * 16)) :=
  decode_moveWide_common 0x92800000#32 0 .MOVN rd imm16 hw rfl rfl rfl rfl rfl rfl rfl rfl

private theorem decode_addSubImm_common (base : BitVec 32) (isSub setFlags : Bool)
    (rd rn : Gpr) (imm12 : BitVec 12)
    (hMask23 : base &&& 0x1f800000#32 = 0x11000000#32) (hMask24 : base &&& 0x1f000000#32 = 0x11000000#32)
    (hSf : base.getLsbD 31 = true) (h30 : base.getLsbD 30 = isSub)
    (h29 : base.getLsbD 29 = setFlags) (h22 : base.getLsbD 22 = false)
    (hBase10 : base.extractLsb' 10 12 = 0#12) (hBase5 : base.extractLsb' 5 5 = 0#5)
    (hBase0 : base.extractLsb' 0 5 = 0#5) :
    Arm64.decode (base ||| (imm12.zeroExtend 32 <<< 10) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32) =
      some (.addSubImm .W64 (AddSubOp.ofBits isSub setFlags)
        (if (AddSubOp.ofBits isSub setFlags).setsFlags then Reg.fromZRBits rd else Reg.fromSPBits rd)
        (Reg.fromSPBits rn) imm12 false) := by
  let w := base ||| (imm12.zeroExtend 32 <<< 10) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32
  have h23 : w &&& 0x1f800000#32 = 0x11000000#32 := (bv32_or3_and rfl rfl rfl).trans hMask23
  have h24 : w &&& 0x1f000000#32 = 0x11000000#32 := (bv32_or3_and rfl rfl rfl).trans hMask24
  have hp := notPrefix6_of_mask h23 rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hAdr := and_ne_of_submask h24 (sub := 0x1f000000#32) (b := 0x10000000#32) rfl (by decide)
  have h23a := and_eq_true_of_eq h23
  have hSfW : w.getLsbD 31 = true := by simp only [w, BitVec.getLsbD_or, hSf, Bool.true_or]
  have h30W : w.getLsbD 30 = isSub := by
    simp only [w, BitVec.getLsbD_or, h30, bv32_getLsbD_zeroExtend_false 30 rd (by omega),
      bv32_getLsbD_zeroExtend_shiftLeft_false 5 30 rn (Or.inr (by omega)),
      bv32_getLsbD_zeroExtend_shiftLeft_false 10 30 imm12 (Or.inr (by omega)), Bool.or_false]
  have h29W : w.getLsbD 29 = setFlags := by
    simp only [w, BitVec.getLsbD_or, h29, bv32_getLsbD_zeroExtend_false 29 rd (by omega),
      bv32_getLsbD_zeroExtend_shiftLeft_false 5 29 rn (Or.inr (by omega)),
      bv32_getLsbD_zeroExtend_shiftLeft_false 10 29 imm12 (Or.inr (by omega)), Bool.or_false]
  have h22W : w.getLsbD 22 = false := by
    simp only [w, BitVec.getLsbD_or, h22, bv32_getLsbD_zeroExtend_false 22 rd (by omega),
      bv32_getLsbD_zeroExtend_shiftLeft_false 5 22 rn (Or.inr (by omega)),
      bv32_getLsbD_zeroExtend_shiftLeft_false 10 22 imm12 (Or.inr (by omega)), Bool.or_false]
  have hImmW : w.extractLsb' 10 12 = imm12 := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_zero 10 12 rd (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 5 10 12 rn (Or.inr (by omega)),
      bv32_extractLsb'_zeroExtend_shiftLeft_self 10 imm12 (by omega), hBase10, BitVec.zero_or, BitVec.or_zero]
  have hRnW : w.extractLsb' 5 5 = rn := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_zero 5 5 rd (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_self 5 rn (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 10 5 5 imm12 (Or.inl (by omega)), hBase5, BitVec.zero_or, BitVec.or_zero]
  have hRdW : w.extractLsb' 0 5 = rd := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_self rd (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 5 0 5 rn (Or.inl (by omega)),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 10 0 5 imm12 (Or.inl (by omega)), hBase0, BitVec.zero_or]
  change Arm64.decode w = _; unfold Arm64.decode
  simp only [hp.nop, hp.svc, hp.brk, hp.hint, hp.udf, hp.zva, hAdr, h23a, hSfW, h30W, h29W, h22W,
    hImmW, hRnW, hRdW, Bool.false_and, Bool.false_eq_true, ↓reduceIte, RegWidth.ofBool]

theorem decode_addImm64 (rd rn : Gpr) (imm12 : BitVec 12) :
    Arm64.decode (encodeInstr (.addImm64 rd rn imm12)) =
      some (.addSubImm .W64 .ADD (Reg.fromSPBits rd) (Reg.fromSPBits rn) imm12 false) :=
  decode_addSubImm_common 0x91000000#32 false false rd rn imm12 rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem decode_subImm64 (rd rn : Gpr) (imm12 : BitVec 12) :
    Arm64.decode (encodeInstr (.subImm64 rd rn imm12)) =
      some (.addSubImm .W64 .SUB (Reg.fromSPBits rd) (Reg.fromSPBits rn) imm12 false) :=
  decode_addSubImm_common 0xd1000000#32 true false rd rn imm12 rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem decode_cmpImm64 (rn : Gpr) (imm12 : BitVec 12) :
    Arm64.decode (encodeInstr (.cmpImm64 rn imm12)) =
      some (.addSubImm .W64 .SUBS .xzr (Reg.fromSPBits rn) imm12 false) := by
  have h := decode_addSubImm_common 0xf1000000#32 true true 31#5 rn imm12 rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have heq : encodeInstr (.cmpImm64 rn imm12) =
      0xf1000000#32 ||| (imm12.zeroExtend 32 <<< 10) ||| (rn.zeroExtend 32 <<< 5) ||| (31#5).zeroExtend 32 := by
    simp only [encodeInstr]
    have hbase : (0xf100001f#32 : BitVec 32) = 0xf1000000#32 ||| (31#5).zeroExtend 32 := rfl
    rw [hbase]; exact bv32_or4_rot _ _ _ _
  rw [heq]; simpa [AddSubOp.ofBits, AddSubOp.setsFlags, Reg.fromZRBits] using h

private theorem decode_logicalShift_common (base : BitVec 32) (opc : BitVec 2) (nBit : Bool)
    (rd rn rm : Gpr) (hMask24 : base &&& 0x1f000000#32 = 0x0a000000#32)
    (hSf : base.getLsbD 31 = true) (hOpc : base.extractLsb' 29 2 = opc)
    (hShift : base.extractLsb' 22 2 = 0#2) (hN : base.getLsbD 21 = nBit)
    (hBase16 : base.extractLsb' 16 5 = 0#5) (hBase10 : base.extractLsb' 10 6 = 0#6)
    (hBase5 : base.extractLsb' 5 5 = 0#5) (hBase0 : base.extractLsb' 0 5 = 0#5) :
    Arm64.decode (base ||| (rm.zeroExtend 32 <<< 16) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32) =
      some (.logicalShift .W64 (LogicalOp.ofBits opc nBit)
        (Reg.fromZRBits rd) (Reg.fromZRBits rn) (Reg.fromZRBits rm) .LSL 0) := by
  let w := base ||| (rm.zeroExtend 32 <<< 16) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32
  have h24 : w &&& 0x1f000000#32 = 0x0a000000#32 := (bv32_or3_and rfl rfl rfl).trans hMask24
  have h1c : w &&& 0x1c000000#32 = 0x08000000#32 := submask_eq h24 rfl
  have hp := notPrefix6_of_mask h24 rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hd := notDpImm_of_mask h24 rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h26 := and_ne_of_submask h1c (sub := 0x7c000000#32) (b := 0x14000000#32) rfl (by decide)
  have h25a := and_ne_of_submask h1c (sub := 0x7e000000#32) (b := 0x34000000#32) rfl (by decide)
  have h25b := and_ne_of_submask h1c (sub := 0x7e000000#32) (b := 0x36000000#32) rfl (by decide)
  have hBcond := and_ne_of_submask h24 (sub := 0xff000010#32) (b := 0x54000000#32) rfl (by decide)
  have hBr := and_ne_of_submask h24 (sub := 0xff9ffc1f#32) (b := 0xd61f0000#32) rfl (by decide)
  have hLog := and_eq_true_of_eq h24
  have hSfW : w.getLsbD 31 = true := by simp only [w, BitVec.getLsbD_or, hSf, Bool.true_or]
  have hOpcW : w.extractLsb' 29 2 = opc := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_zero 29 2 rd (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 5 29 2 rn (Or.inr (by omega)),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 16 29 2 rm (Or.inr (by omega)), hOpc, BitVec.or_zero]
  have hShiftW : w.extractLsb' 22 2 = 0#2 := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_zero 22 2 rd (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 5 22 2 rn (Or.inr (by omega)),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 16 22 2 rm (Or.inr (by omega)), hShift, BitVec.or_zero]
  have hNW : w.getLsbD 21 = nBit := by
    simp only [w, BitVec.getLsbD_or, hN, bv32_getLsbD_zeroExtend_false 21 rd (by omega),
      bv32_getLsbD_zeroExtend_shiftLeft_false 5 21 rn (Or.inr (by omega)),
      bv32_getLsbD_zeroExtend_shiftLeft_false 16 21 rm (Or.inr (by omega)), Bool.or_false]
  have hRmW : w.extractLsb' 16 5 = rm := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_zero 16 5 rd (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 5 16 5 rn (Or.inr (by omega)),
      bv32_extractLsb'_zeroExtend_shiftLeft_self 16 rm (by omega), hBase16, BitVec.zero_or, BitVec.or_zero]
  have hImm6W : w.extractLsb' 10 6 = 0#6 := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_zero 10 6 rd (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 5 10 6 rn (Or.inr (by omega)),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 16 10 6 rm (Or.inl (by omega)), hBase10, BitVec.or_zero]
  have hRnW : w.extractLsb' 5 5 = rn := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_zero 5 5 rd (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_self 5 rn (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 16 5 5 rm (Or.inl (by omega)), hBase5, BitVec.zero_or, BitVec.or_zero]
  have hRdW : w.extractLsb' 0 5 = rd := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_self rd (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 5 0 5 rn (Or.inl (by omega)),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 16 0 5 rm (Or.inl (by omega)), hBase0, BitVec.zero_or]
  change Arm64.decode w = _
  generalize hw_eq : w = v
  rw [hw_eq] at hp hd h26 h25a h25b hBcond hBr hLog hSfW hOpcW hShiftW hNW hRmW hImm6W hRnW hRdW
  unfold Arm64.decode
  simp only [hp.nop, hp.svc, hp.brk, hp.hint, hp.udf, hp.zva, hd.adr, hd.a23, hd.b23, hd.c23,
    hd.d23, hd.e23, h26, h25a, h25b, hBcond, hBr, hLog, hSfW, hOpcW, hShiftW, hNW, hRmW, hImm6W,
    hRnW, hRdW, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_true, RegWidth.ofBool]
  rfl

theorem decode_movReg64 (rd rm : Gpr) :
    Arm64.decode (encodeInstr (.movReg64 rd rm)) =
      some (.logicalShift .W64 .ORR (Reg.fromZRBits rd) .xzr (Reg.fromZRBits rm) .LSL 0) := by
  have h := decode_logicalShift_common 0xaa000000#32 1#2 false rd 31#5 rm rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have heq : encodeInstr (.movReg64 rd rm) =
      0xaa000000#32 ||| (rm.zeroExtend 32 <<< 16) ||| ((31#5).zeroExtend 32 <<< 5) ||| rd.zeroExtend 32 := by
    simp only [encodeInstr]
    have hbase : (0xaa0003e0#32 : BitVec 32) = 0xaa000000#32 ||| ((31#5).zeroExtend 32 <<< 5) := rfl
    rw [hbase]; exact bv32_or4_mid _ _ _ _
  rw [heq]; simpa [LogicalOp.ofBits, Reg.fromZRBits] using h

theorem decode_andReg64 (rd rn rm : Gpr) :
    Arm64.decode (encodeInstr (.andReg64 rd rn rm)) =
      some (.logicalShift .W64 .AND (Reg.fromZRBits rd) (Reg.fromZRBits rn) (Reg.fromZRBits rm) .LSL 0) :=
  decode_logicalShift_common 0x8a000000#32 0#2 false rd rn rm rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem decode_eorReg64 (rd rn rm : Gpr) :
    Arm64.decode (encodeInstr (.eorReg64 rd rn rm)) =
      some (.logicalShift .W64 .EOR (Reg.fromZRBits rd) (Reg.fromZRBits rn) (Reg.fromZRBits rm) .LSL 0) :=
  decode_logicalShift_common 0xca000000#32 2#2 false rd rn rm rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem decode_mvn64 (rd rm : Gpr) :
    Arm64.decode (encodeInstr (.mvn64 rd rm)) =
      some (.logicalShift .W64 .ORN (Reg.fromZRBits rd) .xzr (Reg.fromZRBits rm) .LSL 0) := by
  have h := decode_logicalShift_common 0xaa200000#32 1#2 true rd 31#5 rm rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have heq : encodeInstr (.mvn64 rd rm) =
      0xaa200000#32 ||| (rm.zeroExtend 32 <<< 16) ||| ((31#5).zeroExtend 32 <<< 5) ||| rd.zeroExtend 32 := by
    simp only [encodeInstr]
    have hbase : (0xaa2003e0#32 : BitVec 32) = 0xaa200000#32 ||| ((31#5).zeroExtend 32 <<< 5) := rfl
    rw [hbase]; exact bv32_or4_mid _ _ _ _
  rw [heq]; simpa [LogicalOp.ofBits, Reg.fromZRBits] using h

theorem decode_mul64 (rd rn rm : Gpr) :
    Arm64.decode (encodeInstr (.mul64 rd rn rm)) =
      some (.dataProc3 .W64 .MADD (Reg.fromZRBits rd) (Reg.fromZRBits rn) (Reg.fromZRBits rm) .xzr) := by
  let w := 0x9b007c00#32 ||| (rm.zeroExtend 32 <<< 16) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32
  have h7f : w &&& 0x7f000000#32 = 0x1b000000#32 := by
    simp only [w]; exact (bv32_or3_and rfl rfl rfl).trans rfl
  have h3f : w &&& 0x3f000000#32 = 0x1b000000#32 := submask_eq h7f rfl
  have h1f : w &&& 0x1f000000#32 = 0x1b000000#32 := submask_eq h7f rfl
  have h7c : w &&& 0x7c000000#32 = 0x18000000#32 := submask_eq h7f rfl
  have h7e : w &&& 0x7e000000#32 = 0x1a000000#32 := submask_eq h7f rfl
  have hp := notPrefix6_of_mask h7f rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hd := notDpImm_of_mask h1f rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h26 := and_ne_of_submask h7c (sub := 0x7c000000#32) (b := 0x14000000#32) rfl (by decide)
  have h25a := and_ne_of_submask h7e (sub := 0x7e000000#32) (b := 0x34000000#32) rfl (by decide)
  have h25b := and_ne_of_submask h7e (sub := 0x7e000000#32) (b := 0x36000000#32) rfl (by decide)
  have hBcond := and_ne_of_submask h7f (sub := 0xff000010#32) (b := 0x54000000#32) rfl (by decide)
  have hBr := and_ne_of_submask h7f (sub := 0xff9ffc1f#32) (b := 0xd61f0000#32) rfl (by decide)
  have hLog := and_ne_of_submask h1f (sub := 0x1f000000#32) (b := 0x0a000000#32) rfl (by decide)
  have hAddSubSh := and_ne_of_submask h1f (sub := 0x1f200000#32) (b := 0x0b000000#32) rfl (by decide)
  have hAddSubExt := and_ne_of_submask h1f (sub := 0x1fe00000#32) (b := 0x0b200000#32) rfl (by decide)
  have hCarry := and_ne_of_submask h1f (sub := 0x1fe0fc00#32) (b := 0x1a000000#32) rfl (by decide)
  have hCcmp := and_ne_of_submask h3f (sub := 0x3fe00410#32) (b := 0x3a400000#32) rfl (by decide)
  have hCsel := and_ne_of_submask h3f (sub := 0x3fe00800#32) (b := 0x1a800000#32) rfl (by decide)
  have hDp1 := and_ne_of_submask h7f (sub := 0x7fff0000#32) (b := 0x5ac00000#32) rfl (by decide)
  have hCrc := and_ne_of_submask h7f (sub := 0x7fe0e000#32) (b := 0x1ac04000#32) rfl (by decide)
  have hDp2 := and_ne_of_submask h7f (sub := 0x7fe00000#32) (b := 0x1ac00000#32) rfl (by decide)
  have hDp3 := and_eq_true_of_eq h7f
  have hSfW : w.getLsbD 31 = true := by simp only [w, BitVec.getLsbD_or]; rfl
  have hOp31W : w.extractLsb' 21 3 = 0#3 := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_zero 21 3 rd (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 5 21 3 rn (Or.inr (by omega)),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 16 21 3 rm (Or.inr (by omega)), BitVec.or_zero]; rfl
  have hO0W : w.getLsbD 15 = false := by
    simp only [w, BitVec.getLsbD_or, bv32_getLsbD_zeroExtend_false 15 rd (by omega),
      bv32_getLsbD_zeroExtend_shiftLeft_false 5 15 rn (Or.inr (by omega)),
      bv32_getLsbD_zeroExtend_shiftLeft_false 16 15 rm (Or.inl (by omega)), Bool.or_false]; rfl
  have hRmW : w.extractLsb' 16 5 = rm := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_zero 16 5 rd (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 5 16 5 rn (Or.inr (by omega)),
      bv32_extractLsb'_zeroExtend_shiftLeft_self 16 rm (by omega)]
    rw [show (0x9b007c00#32).extractLsb' 16 5 = 0#5 from rfl, BitVec.zero_or, BitVec.or_zero, BitVec.or_zero]
  have hRaW : w.extractLsb' 10 5 = 31#5 := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_zero 10 5 rd (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 5 10 5 rn (Or.inr (by omega)),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 16 10 5 rm (Or.inl (by omega)), BitVec.or_zero]; rfl
  have hRnW : w.extractLsb' 5 5 = rn := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_zero 5 5 rd (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_self 5 rn (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 16 5 5 rm (Or.inl (by omega))]
    rw [show (0x9b007c00#32).extractLsb' 5 5 = 0#5 from rfl, BitVec.zero_or, BitVec.zero_or, BitVec.or_zero]
  have hRdW : w.extractLsb' 0 5 = rd := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_self rd (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 5 0 5 rn (Or.inl (by omega)),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 16 0 5 rm (Or.inl (by omega))]
    rw [show (0x9b007c00#32).extractLsb' 0 5 = 0#5 from rfl, BitVec.zero_or, BitVec.zero_or, BitVec.zero_or]
  change Arm64.decode w = _
  generalize hw_eq : w = v
  rw [hw_eq] at hp hd h26 h25a h25b hBcond hBr hLog hAddSubSh hAddSubExt hCarry hCcmp hCsel hDp1 hCrc hDp2 hDp3 hSfW hOp31W hO0W hRmW hRaW hRnW hRdW
  unfold Arm64.decode
  simp only [hp.nop, hp.svc, hp.brk, hp.hint, hp.udf, hp.zva, hd.adr, hd.a23, hd.b23, hd.c23,
    hd.d23, hd.e23, h26, h25a, h25b, hBcond, hBr, hLog, hAddSubSh, hAddSubExt, hCarry, hCcmp,
    hCsel, hDp1, hCrc, hDp2, hDp3, hSfW, hOp31W, hO0W, hRmW, hRaW, hRnW, hRdW,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, RegWidth.ofBool, Reg.fromZRBits]
  rfl

private theorem decode_addSubShift_common (base : BitVec 32) (isSub setFlags : Bool)
    (rd rn rm : Gpr) (shift : BitVec 6)
    (hMask24 : base &&& 0x1f200000#32 = 0x0b000000#32) (hMask24b : base &&& 0x1f000000#32 = 0x0b000000#32)
    (hSf : base.getLsbD 31 = true) (h30 : base.getLsbD 30 = isSub)
    (h29 : base.getLsbD 29 = setFlags) (hShift : base.extractLsb' 22 2 = 0#2)
    (hBase16 : base.extractLsb' 16 5 = 0#5) (hBase10 : base.extractLsb' 10 6 = 0#6)
    (hBase5 : base.extractLsb' 5 5 = 0#5) (hBase0 : base.extractLsb' 0 5 = 0#5) :
    Arm64.decode (base ||| (rm.zeroExtend 32 <<< 16) ||| (shift.zeroExtend 32 <<< 10) |||
      (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32) =
      some (.addSubShift .W64 (AddSubOp.ofBits isSub setFlags)
        (Reg.fromZRBits rd) (Reg.fromZRBits rn) (Reg.fromZRBits rm) .LSL shift.toNat) := by
  let w := base ||| (rm.zeroExtend 32 <<< 16) ||| (shift.zeroExtend 32 <<< 10) |||
    (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32
  have h24 : w &&& 0x1f200000#32 = 0x0b000000#32 := (bv32_or4_and rfl rfl rfl rfl).trans hMask24
  have h24b : w &&& 0x1f000000#32 = 0x0b000000#32 := (bv32_or4_and rfl rfl rfl rfl).trans hMask24b
  have h1c : w &&& 0x1c000000#32 = 0x08000000#32 := submask_eq h24b rfl
  have hp := notPrefix6_of_mask h24b rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hd := notDpImm_of_mask h24b rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h26 := and_ne_of_submask h1c (sub := 0x7c000000#32) (b := 0x14000000#32) rfl (by decide)
  have h25a := and_ne_of_submask h1c (sub := 0x7e000000#32) (b := 0x34000000#32) rfl (by decide)
  have h25b := and_ne_of_submask h1c (sub := 0x7e000000#32) (b := 0x36000000#32) rfl (by decide)
  have hBcond := and_ne_of_submask h24b (sub := 0xff000010#32) (b := 0x54000000#32) rfl (by decide)
  have hBr := and_ne_of_submask h24b (sub := 0xff9ffc1f#32) (b := 0xd61f0000#32) rfl (by decide)
  have hLog := and_ne_of_submask h24b (sub := 0x1f000000#32) (b := 0x0a000000#32) rfl (by decide)
  have hAddSh := and_eq_true_of_eq h24
  have hSfW : w.getLsbD 31 = true := by simp only [w, BitVec.getLsbD_or, hSf, Bool.true_or]
  have h30W : w.getLsbD 30 = isSub := by
    simp only [w, BitVec.getLsbD_or, h30, bv32_getLsbD_zeroExtend_false 30 rd (by omega),
      bv32_getLsbD_zeroExtend_shiftLeft_false 5 30 rn (Or.inr (by omega)),
      bv32_getLsbD_zeroExtend_shiftLeft_false 10 30 shift (Or.inr (by omega)),
      bv32_getLsbD_zeroExtend_shiftLeft_false 16 30 rm (Or.inr (by omega)), Bool.or_false]
  have h29W : w.getLsbD 29 = setFlags := by
    simp only [w, BitVec.getLsbD_or, h29, bv32_getLsbD_zeroExtend_false 29 rd (by omega),
      bv32_getLsbD_zeroExtend_shiftLeft_false 5 29 rn (Or.inr (by omega)),
      bv32_getLsbD_zeroExtend_shiftLeft_false 10 29 shift (Or.inr (by omega)),
      bv32_getLsbD_zeroExtend_shiftLeft_false 16 29 rm (Or.inr (by omega)), Bool.or_false]
  have hShiftW : w.extractLsb' 22 2 = 0#2 := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_zero 22 2 rd (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 5 22 2 rn (Or.inr (by omega)),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 10 22 2 shift (Or.inr (by omega)),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 16 22 2 rm (Or.inr (by omega)), hShift, BitVec.or_zero]
  have hRmW : w.extractLsb' 16 5 = rm := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_zero 16 5 rd (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 5 16 5 rn (Or.inr (by omega)),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 10 16 5 shift (Or.inr (by omega)),
      bv32_extractLsb'_zeroExtend_shiftLeft_self 16 rm (by omega), hBase16, BitVec.zero_or, BitVec.or_zero]
  have hImm6W : w.extractLsb' 10 6 = shift := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_zero 10 6 rd (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 5 10 6 rn (Or.inr (by omega)),
      bv32_extractLsb'_zeroExtend_shiftLeft_self 10 shift (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 16 10 6 rm (Or.inl (by omega)), hBase10, BitVec.zero_or, BitVec.or_zero]
  have hRnW : w.extractLsb' 5 5 = rn := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_zero 5 5 rd (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_self 5 rn (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 10 5 5 shift (Or.inl (by omega)),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 16 5 5 rm (Or.inl (by omega)), hBase5, BitVec.zero_or, BitVec.or_zero]
  have hRdW : w.extractLsb' 0 5 = rd := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_self rd (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 5 0 5 rn (Or.inl (by omega)),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 10 0 5 shift (Or.inl (by omega)),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 16 0 5 rm (Or.inl (by omega)), hBase0, BitVec.zero_or]
  change Arm64.decode w = _
  generalize hw_eq : w = v
  rw [hw_eq] at hp hd h26 h25a h25b hBcond hBr hLog hAddSh hSfW h30W h29W hShiftW hRmW hImm6W hRnW hRdW
  unfold Arm64.decode
  simp only [hp.nop, hp.svc, hp.brk, hp.hint, hp.udf, hp.zva, hd.adr, hd.a23, hd.b23, hd.c23,
    hd.d23, hd.e23, h26, h25a, h25b, hBcond, hBr, hLog, hAddSh, hSfW, h30W, h29W, hShiftW, hRmW,
    hImm6W, hRnW, hRdW, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_true, RegWidth.ofBool]
  rfl

theorem decode_addRegLsl64 (rd rn rm : Gpr) (shift : BitVec 6) :
    Arm64.decode (encodeInstr (.addRegLsl64 rd rn rm shift)) =
      some (.addSubShift .W64 .ADD (Reg.fromZRBits rd) (Reg.fromZRBits rn) (Reg.fromZRBits rm) .LSL shift.toNat) :=
  decode_addSubShift_common 0x8b000000#32 false false rd rn rm shift rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem decode_subReg64 (rd rn rm : Gpr) :
    Arm64.decode (encodeInstr (.subReg64 rd rn rm)) =
      some (.addSubShift .W64 .SUB (Reg.fromZRBits rd) (Reg.fromZRBits rn) (Reg.fromZRBits rm) .LSL 0) := by
  have h := decode_addSubShift_common 0xcb000000#32 true false rd rn rm 0#6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have heq : encodeInstr (.subReg64 rd rn rm) =
      0xcb000000#32 ||| (rm.zeroExtend 32 <<< 16) ||| ((0#6).zeroExtend 32 <<< 10) |||
      (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32 := by
    simp only [encodeInstr]; have h0 : ((0#6).zeroExtend 32 <<< 10 : BitVec 32) = 0#32 := rfl; rw [h0, BitVec.or_zero]
  rw [heq]; exact h

theorem decode_cmpReg64 (rn rm : Gpr) :
    Arm64.decode (encodeInstr (.cmpReg64 rn rm)) =
      some (.addSubShift .W64 .SUBS .xzr (Reg.fromZRBits rn) (Reg.fromZRBits rm) .LSL 0) := by
  have h := decode_addSubShift_common 0xeb000000#32 true true 31#5 rn rm 0#6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have heq : encodeInstr (.cmpReg64 rn rm) =
      0xeb000000#32 ||| (rm.zeroExtend 32 <<< 16) ||| ((0#6).zeroExtend 32 <<< 10) |||
      (rn.zeroExtend 32 <<< 5) ||| (31#5).zeroExtend 32 := by
    simp only [encodeInstr]
    have h0 : ((0#6).zeroExtend 32 <<< 10 : BitVec 32) = 0#32 := rfl
    have hbase : (0xeb00001f#32 : BitVec 32) = 0xeb000000#32 ||| (31#5).zeroExtend 32 := rfl
    rw [h0, BitVec.or_zero, hbase]; exact bv32_or4_rot _ _ _ _
  rw [heq]; simpa [AddSubOp.ofBits, Reg.fromZRBits] using h

private theorem decode_ldstUImm_common (base : BitVec 32) (sizeVal opcVal : Nat)
    (rt rn : Gpr) (imm12 : BitVec 12)
    (hMask3f : base &&& 0x3f000000#32 = 0x39000000#32) (hNoPrfm : base &&& 0xffc00000#32 ≠ 0xf9800000#32)
    (hSz : (base.extractLsb' 30 2).toNat = sizeVal) (hOpc : (base.extractLsb' 22 2).toNat = opcVal)
    (hBase10 : base.extractLsb' 10 12 = 0#12) (hBase5 : base.extractLsb' 5 5 = 0#5)
    (hBase0 : base.extractLsb' 0 5 = 0#5) :
    Arm64.decode (base ||| (imm12.zeroExtend 32 <<< 10) ||| (rn.zeroExtend 32 <<< 5) ||| rt.zeroExtend 32) =
      mkLoadStoreInst sizeVal opcVal (Reg.fromZRBits rt) (.Offset (Reg.fromSPBits rn) (imm12.zeroExtend 64 <<< sizeVal)) := by
  let w := base ||| (imm12.zeroExtend 32 <<< 10) ||| (rn.zeroExtend 32 <<< 5) ||| rt.zeroExtend 32
  have h3f : w &&& 0x3f000000#32 = 0x39000000#32 := (bv32_or3_and rfl rfl rfl).trans hMask3f
  have h1f : w &&& 0x1f000000#32 = 0x19000000#32 := submask_eq h3f rfl
  have h3e : w &&& 0x3e000000#32 = 0x38000000#32 := submask_eq h3f rfl
  have h3c : w &&& 0x3c000000#32 = 0x38000000#32 := submask_eq h3f rfl
  have hPrfm : (w &&& 0xffc00000#32 == 0xf9800000#32) = false := by
    rw [show w &&& 0xffc00000#32 = base &&& 0xffc00000#32 from bv32_or3_and rfl rfl rfl]
    exact beq_false_of_ne hNoPrfm
  have hp := notPrefix6_of_mask h3f rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hd := notDpImm_of_mask h1f rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h26 := and_ne_of_submask h3c (sub := 0x7c000000#32) (b := 0x14000000#32) rfl (by decide)
  have h25a := and_ne_of_submask h3e (sub := 0x7e000000#32) (b := 0x34000000#32) rfl (by decide)
  have h25b := and_ne_of_submask h3e (sub := 0x7e000000#32) (b := 0x36000000#32) rfl (by decide)
  have hBcond := and_ne_of_submask h3f (sub := 0xff000010#32) (b := 0x54000000#32) rfl (by decide)
  have hBr := and_ne_of_submask h3f (sub := 0xff9ffc1f#32) (b := 0xd61f0000#32) rfl (by decide)
  have hLog := and_ne_of_submask h1f (sub := 0x1f000000#32) (b := 0x0a000000#32) rfl (by decide)
  have hAddSubSh := and_ne_of_submask h1f (sub := 0x1f200000#32) (b := 0x0b000000#32) rfl (by decide)
  have hAddSubExt := and_ne_of_submask h1f (sub := 0x1fe00000#32) (b := 0x0b200000#32) rfl (by decide)
  have hCarry := and_ne_of_submask h1f (sub := 0x1fe0fc00#32) (b := 0x1a000000#32) rfl (by decide)
  have hCcmp := and_ne_of_submask h3f (sub := 0x3fe00410#32) (b := 0x3a400000#32) rfl (by decide)
  have hCsel := and_ne_of_submask h3f (sub := 0x3fe00800#32) (b := 0x1a800000#32) rfl (by decide)
  have hDp1 := and_ne_of_submask h3f (sub := 0x7fff0000#32) (b := 0x5ac00000#32) rfl (by decide)
  have hCrc := and_ne_of_submask h3f (sub := 0x7fe0e000#32) (b := 0x1ac04000#32) rfl (by decide)
  have hDp2 := and_ne_of_submask h3f (sub := 0x7fe00000#32) (b := 0x1ac00000#32) rfl (by decide)
  have hDp3 := and_ne_of_submask h3f (sub := 0x7f000000#32) (b := 0x1b000000#32) rfl (by decide)
  have hLdnp := and_ne_of_submask h3f (sub := 0x7f800000#32) (b := 0x28000000#32) rfl (by decide)
  have hLdp := and_ne_of_submask h3e (sub := 0x3e000000#32) (b := 0x28000000#32) rfl (by decide)
  have hPrfum := and_ne_of_submask h3f (sub := 0xffe00c00#32) (b := 0xf8800000#32) rfl (by decide)
  have hPrfmR := and_ne_of_submask h3f (sub := 0xffe00c00#32) (b := 0xf8a00800#32) rfl (by decide)
  have hAtom := and_ne_of_submask h3f (sub := 0x3f200c00#32) (b := 0x38200000#32) rfl (by decide)
  have hLdap := and_ne_of_submask h3f (sub := 0x3f200c00#32) (b := 0x19000000#32) rfl (by decide)
  have hLdst := and_eq_true_of_eq h3f
  have hSzW : (w.extractLsb' 30 2).toNat = sizeVal := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_zero 30 2 rt (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 5 30 2 rn (Or.inr (by omega)),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 10 30 2 imm12 (Or.inr (by omega)), BitVec.or_zero, hSz]
  have hOpcW : (w.extractLsb' 22 2).toNat = opcVal := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_zero 22 2 rt (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 5 22 2 rn (Or.inr (by omega)),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 10 22 2 imm12 (Or.inr (by omega)), BitVec.or_zero, hOpc]
  have hImmW : w.extractLsb' 10 12 = imm12 := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_zero 10 12 rt (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 5 10 12 rn (Or.inr (by omega)),
      bv32_extractLsb'_zeroExtend_shiftLeft_self 10 imm12 (by omega), hBase10, BitVec.zero_or, BitVec.or_zero]
  have hRnW : w.extractLsb' 5 5 = rn := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_zero 5 5 rt (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_self 5 rn (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 10 5 5 imm12 (Or.inl (by omega)), hBase5, BitVec.zero_or, BitVec.or_zero]
  have hRtW : w.extractLsb' 0 5 = rt := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_self rt (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 5 0 5 rn (Or.inl (by omega)),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 10 0 5 imm12 (Or.inl (by omega)), hBase0, BitVec.zero_or]
  change Arm64.decode w = _; unfold Arm64.decode
  simp only [hp.nop, hp.svc, hp.brk, hp.hint, hp.udf, hp.zva, hd.adr, hd.a23, hd.b23, hd.c23,
    hd.d23, hd.e23, h26, h25a, h25b, hBcond, hBr, hLog, hAddSubSh, hAddSubExt, hCarry, hCcmp,
    hCsel, hDp1, hCrc, hDp2, hDp3, hLdnp, hLdp, hPrfm, hPrfum, hPrfmR, hAtom, hLdap, hLdst,
    hSzW, hOpcW, hImmW, hRnW, hRtW, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem decode_ldr64Imm (rt rn : Gpr) (imm12 : BitVec 12) :
    Arm64.decode (encodeInstr (.ldr64Imm rt rn imm12)) =
      some (.ldr .W64 .X64 false (Reg.fromZRBits rt) (.Offset (Reg.fromSPBits rn) (imm12.zeroExtend 64 <<< 3))) :=
  decode_ldstUImm_common 0xf9400000#32 3 1 rt rn imm12 rfl (by decide) rfl rfl rfl rfl rfl

theorem decode_str64Imm (rt rn : Gpr) (imm12 : BitVec 12) :
    Arm64.decode (encodeInstr (.str64Imm rt rn imm12)) =
      some (.str .X64 (Reg.fromZRBits rt) (.Offset (Reg.fromSPBits rn) (imm12.zeroExtend 64 <<< 3))) :=
  decode_ldstUImm_common 0xf9000000#32 3 0 rt rn imm12 rfl (by decide) rfl rfl rfl rfl rfl

theorem decode_ldr32Imm (rt rn : Gpr) (imm12 : BitVec 12) :
    Arm64.decode (encodeInstr (.ldr32Imm rt rn imm12)) =
      some (.ldr .W32 .W32 false (Reg.fromZRBits rt) (.Offset (Reg.fromSPBits rn) (imm12.zeroExtend 64 <<< 2))) :=
  decode_ldstUImm_common 0xb9400000#32 2 1 rt rn imm12 rfl (by decide) rfl rfl rfl rfl rfl

theorem decode_str32Imm (rt rn : Gpr) (imm12 : BitVec 12) :
    Arm64.decode (encodeInstr (.str32Imm rt rn imm12)) =
      some (.str .W32 (Reg.fromZRBits rt) (.Offset (Reg.fromSPBits rn) (imm12.zeroExtend 64 <<< 2))) :=
  decode_ldstUImm_common 0xb9000000#32 2 0 rt rn imm12 rfl (by decide) rfl rfl rfl rfl rfl

theorem decode_ldrhImm (rt rn : Gpr) (imm12 : BitVec 12) :
    Arm64.decode (encodeInstr (.ldrhImm rt rn imm12)) =
      some (.ldr .W32 .H16 false (Reg.fromZRBits rt) (.Offset (Reg.fromSPBits rn) (imm12.zeroExtend 64 <<< 1))) :=
  decode_ldstUImm_common 0x79400000#32 1 1 rt rn imm12 rfl (by decide) rfl rfl rfl rfl rfl

theorem decode_strhImm (rt rn : Gpr) (imm12 : BitVec 12) :
    Arm64.decode (encodeInstr (.strhImm rt rn imm12)) =
      some (.str .H16 (Reg.fromZRBits rt) (.Offset (Reg.fromSPBits rn) (imm12.zeroExtend 64 <<< 1))) :=
  decode_ldstUImm_common 0x79000000#32 1 0 rt rn imm12 rfl (by decide) rfl rfl rfl rfl rfl

theorem decode_ldrbImm (rt rn : Gpr) (imm12 : BitVec 12) :
    Arm64.decode (encodeInstr (.ldrbImm rt rn imm12)) =
      some (.ldr .W32 .B8 false (Reg.fromZRBits rt) (.Offset (Reg.fromSPBits rn) (imm12.zeroExtend 64))) := by
  simpa [encodeInstr, mkLoadStoreInst] using decode_ldstUImm_common 0x39400000#32 0 1 rt rn imm12 rfl (by decide) rfl rfl rfl rfl rfl

theorem decode_strbImm (rt rn : Gpr) (imm12 : BitVec 12) :
    Arm64.decode (encodeInstr (.strbImm rt rn imm12)) =
      some (.str .B8 (Reg.fromZRBits rt) (.Offset (Reg.fromSPBits rn) (imm12.zeroExtend 64))) := by
  simpa [encodeInstr, mkLoadStoreInst] using decode_ldstUImm_common 0x39000000#32 0 0 rt rn imm12 rfl (by decide) rfl rfl rfl rfl rfl

theorem decode_b (imm26 : BitVec 26) :
    Arm64.decode (encodeInstr (.b imm26)) = some (.b (imm26.signExtend 64 <<< 2)) := by
  let w := 0x14000000#32 ||| imm26.zeroExtend 32
  have h26 : w &&& 0xfc000000#32 = 0x14000000#32 := by
    simp only [w]; rw [bv32_or_and_eq_left (bv32_zeroExtend_and_eq_zero _ _ rfl)]; rfl
  have h7c : w &&& 0x7c000000#32 = 0x14000000#32 := submask_eq h26 rfl
  have h1c : w &&& 0x1c000000#32 = 0x14000000#32 := submask_eq h26 rfl
  have hp := notPrefix6_of_mask h26 rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hd := notDpImm_of_mask h1c rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hB := and_eq_true_of_eq h7c
  have hBl : w.getLsbD 31 = false := by
    simp only [w, BitVec.getLsbD_or, bv32_getLsbD_zeroExtend_false 31 imm26 (by omega), Bool.or_false]; rfl
  have hImm : w.extractLsb' 0 26 = imm26 := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_self imm26 (by omega)]
    rw [show (0x14000000#32).extractLsb' 0 26 = 0#26 from rfl, BitVec.zero_or]
  change Arm64.decode w = _; unfold Arm64.decode
  simp only [hp.nop, hp.svc, hp.brk, hp.hint, hp.udf, hp.zva, hd.adr, hd.a23, hd.b23, hd.c23,
    hd.d23, hd.e23, hB, hBl, hImm, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem decode_bl (imm26 : BitVec 26) :
    Arm64.decode (encodeInstr (.bl imm26)) = some (.bl (imm26.signExtend 64 <<< 2)) := by
  let w := 0x94000000#32 ||| imm26.zeroExtend 32
  have h26 : w &&& 0xfc000000#32 = 0x94000000#32 := by
    simp only [w]; rw [bv32_or_and_eq_left (bv32_zeroExtend_and_eq_zero _ _ rfl)]; rfl
  have h7c : w &&& 0x7c000000#32 = 0x14000000#32 := submask_eq h26 rfl
  have h1c : w &&& 0x1c000000#32 = 0x14000000#32 := submask_eq h26 rfl
  have hp := notPrefix6_of_mask h26 rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hd := notDpImm_of_mask h1c rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hB := and_eq_true_of_eq h7c
  have hBl : w.getLsbD 31 = true := by
    simp only [w, BitVec.getLsbD_or, bv32_getLsbD_zeroExtend_false 31 imm26 (by omega), Bool.or_false]; rfl
  have hImm : w.extractLsb' 0 26 = imm26 := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_self imm26 (by omega)]
    rw [show (0x94000000#32).extractLsb' 0 26 = 0#26 from rfl, BitVec.zero_or]
  change Arm64.decode w = _; unfold Arm64.decode
  simp only [hp.nop, hp.svc, hp.brk, hp.hint, hp.udf, hp.zva, hd.adr, hd.a23, hd.b23, hd.c23,
    hd.d23, hd.e23, hB, hBl, hImm, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem decode_ret :
    Arm64.decode (encodeInstr .ret) = some (.ret (Reg.gpr 30#5)) := by
  rfl

theorem decode_bCond (cond : AsmCond) (imm19 : BitVec 19) :
    Arm64.decode (encodeInstr (.bCond cond imm19)) =
      some (.bCond (asmCondToArm64 cond) (imm19.signExtend 64 <<< 2)) := by
  let w := 0x54000000#32 ||| (imm19.zeroExtend 32 <<< 5) ||| cond.bits.zeroExtend 32
  have hMask : w &&& 0xff000010#32 = 0x54000000#32 := by
    simp only [w]; rw [bv32_or_and_eq_left (bv32_zeroExtend_and_eq_zero _ _ rfl),
      bv32_or_and_eq_left (bv32_zeroExtend_shiftLeft_and_eq_zero _ _ _ rfl)]; rfl
  have hff : w &&& 0xff000000#32 = 0x54000000#32 := submask_eq hMask rfl
  have h1f : w &&& 0x1f000000#32 = 0x14000000#32 := submask_eq hMask rfl
  have h7c : w &&& 0x7c000000#32 = 0x54000000#32 := submask_eq hMask rfl
  have hp := notPrefix6_of_mask hff rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hd := notDpImm_of_mask h1f rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h26 := and_ne_of_submask h7c (sub := 0x7c000000#32) (b := 0x14000000#32) rfl (by decide)
  have h25a := and_ne_of_submask h7c (sub := 0x7e000000#32) (b := 0x34000000#32) rfl (by decide)
  have h25b := and_ne_of_submask h7c (sub := 0x7e000000#32) (b := 0x36000000#32) rfl (by decide)
  have hBc := and_eq_true_of_eq hMask
  have hImm : w.extractLsb' 5 19 = imm19 := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_zero 5 19 cond.bits (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_self 5 imm19 (by omega)]
    rw [show (0x54000000#32).extractLsb' 5 19 = 0#19 from rfl, BitVec.zero_or, BitVec.or_zero]
  have hCond : w.extractLsb' 0 4 = cond.bits := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_self cond.bits (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 5 0 4 imm19 (Or.inl (by omega))]
    rw [show (0x54000000#32).extractLsb' 0 4 = 0#4 from rfl, BitVec.zero_or, BitVec.zero_or]
  change Arm64.decode w = _; unfold Arm64.decode
  simp only [hp.nop, hp.svc, hp.brk, hp.hint, hp.udf, hp.zva, hd.adr, hd.a23, hd.b23, hd.c23,
    hd.d23, hd.e23, h26, h25a, h25b, hBc, hImm, hCond, condCode_ofBits_asmCond,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem decode_cbz_common (base : BitVec 32) (isNonZero : Bool) (rt : Gpr) (imm19 : BitVec 19)
    (hMask : base &&& 0xfe000000#32 = 0xb4000000#32) (hSf : base.getLsbD 31 = true)
    (h24 : base.getLsbD 24 = isNonZero) (hBase5 : base.extractLsb' 5 19 = 0#19)
    (hBase0 : base.extractLsb' 0 5 = 0#5) :
    Arm64.decode (base ||| (imm19.zeroExtend 32 <<< 5) ||| rt.zeroExtend 32) =
      some (.cbz .W64 isNonZero (Reg.fromZRBits rt) (imm19.signExtend 64 <<< 2)) := by
  let w := base ||| (imm19.zeroExtend 32 <<< 5) ||| rt.zeroExtend 32
  have hfe : w &&& 0xfe000000#32 = 0xb4000000#32 := by
    simp only [w]; rw [bv32_or_and_eq_left (bv32_zeroExtend_and_eq_zero _ _ rfl),
      bv32_or_and_eq_left (bv32_zeroExtend_shiftLeft_and_eq_zero _ _ _ rfl), hMask]
  have h7e : w &&& 0x7e000000#32 = 0x34000000#32 := submask_eq hfe rfl
  have h1e : w &&& 0x1e000000#32 = 0x14000000#32 := submask_eq hfe rfl
  have h7c : w &&& 0x7c000000#32 = 0x34000000#32 := submask_eq hfe rfl
  have hp := notPrefix6_of_mask hfe rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hd := notDpImm_of_mask h1e rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h26 := and_ne_of_submask h7c (sub := 0x7c000000#32) (b := 0x14000000#32) rfl (by decide)
  have hCbz := and_eq_true_of_eq h7e
  have hSfW : w.getLsbD 31 = true := by simp only [w, BitVec.getLsbD_or, hSf, Bool.true_or]
  have h24W : w.getLsbD 24 = isNonZero := by
    simp only [w, BitVec.getLsbD_or, h24, bv32_getLsbD_zeroExtend_false 24 rt (by omega),
      bv32_getLsbD_zeroExtend_shiftLeft_false 5 24 imm19 (Or.inr (by omega)), Bool.or_false]
  have hImm : w.extractLsb' 5 19 = imm19 := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_zero 5 19 rt (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_self 5 imm19 (by omega), hBase5, BitVec.zero_or, BitVec.or_zero]
  have hRt : w.extractLsb' 0 5 = rt := by
    simp only [w, bv32_extractLsb'_or, bv32_extractLsb'_zeroExtend_self rt (by omega),
      bv32_extractLsb'_zeroExtend_shiftLeft_zero 5 0 5 imm19 (Or.inl (by omega)), hBase0, BitVec.zero_or]
  change Arm64.decode w = _; unfold Arm64.decode
  simp only [hp.nop, hp.svc, hp.brk, hp.hint, hp.udf, hp.zva, hd.adr, hd.a23, hd.b23, hd.c23,
    hd.d23, hd.e23, h26, hCbz, hSfW, h24W, hImm, hRt, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, RegWidth.ofBool]

theorem decode_cbz64 (rt : Gpr) (imm19 : BitVec 19) :
    Arm64.decode (encodeInstr (.cbz64 rt imm19)) =
      some (.cbz .W64 false (Reg.fromZRBits rt) (imm19.signExtend 64 <<< 2)) :=
  decode_cbz_common 0xb4000000#32 false rt imm19 rfl rfl rfl rfl rfl

theorem decode_cbnz64 (rt : Gpr) (imm19 : BitVec 19) :
    Arm64.decode (encodeInstr (.cbnz64 rt imm19)) =
      some (.cbz .W64 true (Reg.fromZRBits rt) (imm19.signExtend 64 <<< 2)) :=
  decode_cbz_common 0xb5000000#32 true rt imm19 rfl rfl rfl rfl rfl

theorem decode_svc0 :
    Arm64.decode (encodeInstr .svc0) = some (.system false 0#16) := by
  rfl

/-- Unified decode soundness theorem for all 19 `AsmInstr` variants. -/
theorem decode_encodeInstr (i : AsmInstr) :
    Arm64.decode (encodeInstr i) = some (asmInstrToArm64 i) := by
  cases i
  · exact decode_movz64 _ _ _
  · exact decode_movk64 _ _ _
  · exact decode_movn64 _ _ _
  · exact decode_movReg64 _ _
  · exact decode_addImm64 _ _ _
  · exact decode_subImm64 _ _ _
  · exact decode_addRegLsl64 _ _ _ _
  · exact decode_subReg64 _ _ _
  · exact decode_andReg64 _ _ _
  · exact decode_eorReg64 _ _ _
  · exact decode_mvn64 _ _
  · exact decode_mul64 _ _ _
  · exact decode_cmpImm64 _ _
  · exact decode_cmpReg64 _ _
  · exact decode_ldr64Imm _ _ _
  · exact decode_str64Imm _ _ _
  · exact decode_ldr32Imm _ _ _
  · exact decode_str32Imm _ _ _
  · exact decode_ldrhImm _ _ _
  · exact decode_strhImm _ _ _
  · exact decode_ldrbImm _ _ _
  · exact decode_strbImm _ _ _
  · exact decode_b _
  · exact decode_bl _
  · exact decode_ret
  · exact decode_bCond _ _
  · exact decode_cbz64 _ _
  · exact decode_cbnz64 _ _
  · exact decode_svc0

-- ============================================================================
-- 4. Little-Endian Byte-Slice Correspondence for `encodeInstrs`
-- ============================================================================

/-- The 4 little-endian `BitVec 8` bytes of a 32-bit word `w`. -/
@[expose] def u32BytesLE (w : BitVec 32) : List (BitVec 8) :=
  [ w.truncate 8, (w >>> 8).truncate 8, (w >>> 16).truncate 8, (w >>> 24).truncate 8 ]

theorem u32BytesLE_reconstruct (w : BitVec 32) :
    ((w >>> 24).truncate 8 ++ (w >>> 16).truncate 8 ++ (w >>> 8).truncate 8 ++ w.truncate 8) = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth]
  by_cases h8 : i < 8
  · simp [h8]
  · by_cases h16 : i < 16
    · simp [h8, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · by_cases h24 : i < 24
      · simp [h8, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega, show 16 + (i - 8 - 8) = i by omega]
      · simp [h8, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
          show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]

private theorem uint8_toNat_bv8 (b : BitVec 8) : BitVec.ofNat 8 b.toNat.toUInt8.toNat = b := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem pushU32LE_toBytes (buf : ByteArray) (w : BitVec 32) :
    (pushU32LE buf w).data.toList.map (fun b => BitVec.ofNat 8 b.toNat) =
      buf.data.toList.map (fun b => BitVec.ofNat 8 b.toNat) ++ u32BytesLE w := by
  simp only [pushU32LE, u32BytesLE, ByteArray.push, Array.toList_push, List.map_append,
    List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append, uint8_toNat_bv8]

private theorem encodeInstrsAux_toBytes (acc : ByteArray) (insns : List AsmInstr) :
    (encodeInstrsAux acc insns).data.toList.map (fun b => BitVec.ofNat 8 b.toNat) =
      acc.data.toList.map (fun b => BitVec.ofNat 8 b.toNat) ++ insns.flatMap (fun i => u32BytesLE (encodeInstr i)) := by
  induction insns generalizing acc with
  | nil => simp [encodeInstrsAux]
  | cons ins rest ih => simp only [encodeInstrsAux, List.flatMap_cons]; rw [ih, pushU32LE_toBytes, List.append_assoc]

theorem encodeInstrs_toBytes (insns : List AsmInstr) :
    (encodeInstrs insns).data.toList.map (fun b => BitVec.ofNat 8 b.toNat) =
      insns.flatMap (fun i => u32BytesLE (encodeInstr i)) := by
  unfold encodeInstrs; rw [encodeInstrsAux_toBytes]
  have hempty : (ByteArray.emptyWithCapacity (insns.length * 4)).data = #[] := rfl
  rw [hempty]; simp

private theorem flatMap_u32BytesLE_length (insns : List AsmInstr) :
    (insns.flatMap (fun i => u32BytesLE (encodeInstr i))).length = 4 * insns.length := by
  induction insns with
  | nil => simp
  | cons ins rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
    rw [show (u32BytesLE (encodeInstr ins)).length = 4 from rfl]; omega

theorem encodeInstrs_size (insns : List AsmInstr) : (encodeInstrs insns).size = 4 * insns.length := by
  have h := congrArg List.length (encodeInstrs_toBytes insns)
  simp only [List.length_map, Array.length_toList] at h
  rw [ByteArray.size, h, flatMap_u32BytesLE_length]

private theorem flatMap_u32BytesLE_getElem (insns : List AsmInstr) (idx : Nat) (hidx : idx < insns.length)
    (k : Nat) (hk : k < 4) :
    (insns.flatMap (fun i => u32BytesLE (encodeInstr i)))[4 * idx + k]'(by rw [flatMap_u32BytesLE_length]; omega) =
      (u32BytesLE (encodeInstr insns[idx]))[k]'(by simp [u32BytesLE]; omega) := by
  induction insns generalizing idx with
  | nil => simp at hidx
  | cons ins rest ih =>
    cases idx with
    | zero =>
      simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by simp [u32BytesLE]; omega)]
    | succ idx' =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hlen4 : (u32BytesLE (encodeInstr ins)).length = 4 := rfl
      rw [List.getElem_append_right (by omega)]
      simp only [show 4 * (idx' + 1) + k - (u32BytesLE (encodeInstr ins)).length = 4 * idx' + k by rw [hlen4]; omega]
      exact ih idx' (by simpa using hidx)

theorem encodeInstrs_byte_at (insns : List AsmInstr) (idx : Nat) (hidx : idx < insns.length)
    (k : Nat) (hk : k < 4) :
    BitVec.ofNat 8 ((encodeInstrs insns).data[4 * idx + k]'(by
      have hs := encodeInstrs_size insns; rw [ByteArray.size] at hs; omega)).toNat =
    (u32BytesLE (encodeInstr insns[idx]))[k]'(by simp [u32BytesLE]; omega) := by
  have hbytes := encodeInstrs_toBytes insns
  have hget := flatMap_u32BytesLE_getElem insns idx hidx k hk
  have hbound : 4 * idx + k < ((encodeInstrs insns).data.toList.map (fun b => BitVec.ofNat 8 b.toNat)).length := by
    rw [hbytes, flatMap_u32BytesLE_length]; omega
  have h1 : ((encodeInstrs insns).data.toList.map (fun b => BitVec.ofNat 8 b.toNat))[4 * idx + k]'hbound =
      (u32BytesLE (encodeInstr insns[idx]))[k]'(by simp [u32BytesLE]; omega) :=
    (show _ = (insns.flatMap (fun i => u32BytesLE (encodeInstr i)))[4 * idx + k]'(by
      rw [flatMap_u32BytesLE_length]; omega) by grind).trans hget
  rw [List.getElem_map] at h1; exact h1

-- ============================================================================
-- 5. Structural Chunked-Assembly Helpers (Reused by `ServerDecode`)
-- ============================================================================

private def countAsmOps : List AsmItem → Nat
  | [] => 0
  | .label _ :: rest => countAsmOps rest
  | _ :: rest => 1 + countAsmOps rest

private theorem collectLabelsAux_append (idx : Nat) (acc : List (String × Nat))
    (xs ys : List AsmItem) :
    collectLabelsAux idx acc (xs ++ ys) =
      collectLabelsAux (idx + countAsmOps xs) (collectLabelsAux idx acc xs) ys := by
  induction xs generalizing idx acc with
  | nil => simp [collectLabelsAux, countAsmOps]
  | cons x rest ih =>
    cases x with
    | label nm => exact ih idx ((nm, idx) :: acc)
    | op _ | bTo _ | blTo _ | bCondTo _ _ | cbzTo _ _ | cbnzTo _ _ =>
      simp only [List.cons_append, collectLabelsAux, countAsmOps]
      rw [show idx + (1 + countAsmOps rest) = idx + 1 + countAsmOps rest by omega]
      exact ih (idx + 1) acc

/-- Structural chunked reduction helper for `assembleAux` over `xs ++ ys`. -/
private theorem assembleAux_append (labels : List (String × Nat)) (idx : Nat)
    (acc r1 r2 : List AsmInstr) (xs ys : List AsmItem)
    (hx : assembleAux labels idx acc xs = .ok r1)
    (hy : assembleAux labels (idx + countAsmOps xs) r1.reverse ys = .ok r2) :
    assembleAux labels idx acc (xs ++ ys) = .ok r2 := by
  induction xs generalizing idx acc with
  | nil =>
    simp only [List.nil_append, countAsmOps, Nat.add_zero] at hx hy ⊢
    simp only [assembleAux, Except.ok.injEq] at hx
    rw [← hx, List.reverse_reverse] at hy
    exact hy
  | cons x rest ih =>
    simp only [List.cons_append, assembleAux] at hx ⊢
    cases hres : resolveItem labels idx x with
    | error e => simp [hres] at hx
    | ok o =>
      cases o with
      | none =>
        cases x with
        | label nm =>
          simp only [countAsmOps] at hy
          simp only [hres] at hx
          exact ih idx acc hx hy
        | op _ => simp [resolveItem] at hres
        | bTo _ | blTo _ | bCondTo _ _ | cbzTo _ _ | cbnzTo _ _ =>
          simp only [resolveItem] at hres
          split at hres
          · simp at hres
          · split at hres <;> simp at hres
      | some ins =>
        cases x with
        | label nm => simp [resolveItem] at hres
        | op _ | bTo _ | blTo _ | bCondTo _ _ | cbzTo _ _ | cbnzTo _ _ =>
          simp only [countAsmOps] at hy
          simp only [hres] at hx
          have hadd : idx + 1 + countAsmOps rest = idx + (1 + countAsmOps rest) := by omega
          exact ih (idx + 1) (ins :: acc) hx (hadd ▸ hy)

/-- Forward-accumulating single-chunk assembler used only for clean kernel reduction. -/
private def resolveChunk (labels : List (String × Nat)) (idx : Nat) :
    List AsmItem → Except String (List AsmInstr)
  | [] => .ok []
  | item :: rest =>
    match resolveItem labels idx item with
    | .error e => .error e
    | .ok none => resolveChunk labels idx rest
    | .ok (some ins) => (resolveChunk labels (idx + 1) rest).map (ins :: ·)

private theorem assembleAux_eq_resolveChunk (labels : List (String × Nat)) (idx : Nat)
    (acc : List AsmInstr) (xs : List AsmItem) (out : List AsmInstr)
    (h : resolveChunk labels idx xs = .ok out) :
    assembleAux labels idx acc xs = .ok (acc.reverse ++ out) := by
  induction xs generalizing idx acc out with
  | nil =>
    simp only [resolveChunk, Except.ok.injEq] at h
    subst h
    simp [assembleAux]
  | cons item rest ih =>
    simp only [resolveChunk] at h
    simp only [assembleAux]
    cases hres : resolveItem labels idx item with
    | error e => simp [hres] at h
    | ok o =>
      cases o with
      | none =>
        simp only [hres] at h
        exact ih idx acc out h
      | some ins =>
        simp only [hres] at h
        cases hrc : resolveChunk labels (idx + 1) rest with
        | error e => simp [hrc, Except.map] at h
        | ok tail =>
          simp only [hrc, Except.map, Except.ok.injEq] at h
          subst h
          have h1 := ih (idx + 1) (ins :: acc) tail hrc
          simpa [List.reverse_cons, List.append_assoc] using h1

end Vane.Proofs.Elf.Decode
