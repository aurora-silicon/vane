module

public section

/-!
# Minimal Pure-Lean AArch64 Instruction Encoder (`Vane.Elf.AArch64Emit`)

Pure Lean 4 stdlib (zero Mathlib, zero `Lean.Loop.forIn`, zero `partial`/`unsafe`) encoder for the
exact minimal subset of AArch64 A64 instructions emitted by Vane's standalone static Linux ELF64
runtime (`_start`). Every instruction encoding is designed to round-trip identically under
`Arm64.decode` (`Arm64.Trusted.ISA.Decode`).
-/

namespace Vane.Elf.AArch64

/-- 5-bit AArch64 general-purpose register index (`0..30` = `X0..X30`, `31` = `XZR` in ZR-slots). -/
abbrev Gpr := BitVec 5

def x0  : Gpr := 0#5
def x1  : Gpr := 1#5
def x2  : Gpr := 2#5
def x3  : Gpr := 3#5
def x4  : Gpr := 4#5
def x5  : Gpr := 5#5
def x6  : Gpr := 6#5
def x7  : Gpr := 7#5
def x8  : Gpr := 8#5
def x9  : Gpr := 9#5
def x10 : Gpr := 10#5
def x11 : Gpr := 11#5
def x12 : Gpr := 12#5
def x13 : Gpr := 13#5
def x14 : Gpr := 14#5
def x15 : Gpr := 15#5
def x16 : Gpr := 16#5
def x17 : Gpr := 17#5
def x18 : Gpr := 18#5
def x19 : Gpr := 19#5
def x20 : Gpr := 20#5
def x21 : Gpr := 21#5
def x22 : Gpr := 22#5
def x23 : Gpr := 23#5
def x24 : Gpr := 24#5
def x25 : Gpr := 25#5
def x26 : Gpr := 26#5
def x27 : Gpr := 27#5
def x28 : Gpr := 28#5
def x29 : Gpr := 29#5
def x30 : Gpr := 30#5
def xzr : Gpr := 31#5

/-- Branch condition codes used by `_start`, matching `Arm64.CondCode.ofBits`. -/
inductive AsmCond where
  | eq  -- 0x0: Z == 1
  | ne  -- 0x1: Z == 0
  | hs  -- 0x2: C == 1 (unsigned >=)
  | lo  -- 0x3: C == 0 (unsigned <)
  | hi  -- 0x8: C == 1 && Z == 0 (unsigned >)
  | ls  -- 0x9: C == 0 || Z == 1 (unsigned <=)
  | lt  -- 0xb: N != V (signed <)
  | le  -- 0xd: Z == 1 || N != V (signed <=)
  deriving DecidableEq, Repr, Inhabited

/-- 4-bit architectural encoding of `AsmCond`. -/
def AsmCond.bits : AsmCond → BitVec 4
  | .eq => 0x0#4
  | .ne => 0x1#4
  | .hs => 0x2#4
  | .lo => 0x3#4
  | .hi => 0x8#4
  | .ls => 0x9#4
  | .lt => 0xb#4
  | .le => 0xd#4

/-- Minimal AArch64 A64 instruction AST covering the exact instruction set of `_start`. -/
inductive AsmInstr where
  /-- `MOVZ Xd, #imm16, LSL #(hw * 16)` -/
  | movz64 (rd : Gpr) (imm16 : BitVec 16) (hw : BitVec 2 := 0#2)
  /-- `MOVK Xd, #imm16, LSL #(hw * 16)` -/
  | movk64 (rd : Gpr) (imm16 : BitVec 16) (hw : BitVec 2)
  /-- `MOVN Xd, #imm16, LSL #(hw * 16)` -/
  | movn64 (rd : Gpr) (imm16 : BitVec 16) (hw : BitVec 2 := 0#2)
  /-- `MOV Xd, Xm` (`ORR Xd, XZR, Xm`) -/
  | movReg64 (rd rm : Gpr)
  /-- `ADD Xd, Xn, #imm12` -/
  | addImm64 (rd rn : Gpr) (imm12 : BitVec 12)
  /-- `SUB Xd, Xn, #imm12` -/
  | subImm64 (rd rn : Gpr) (imm12 : BitVec 12)
  /-- `ADD Xd, Xn, Xm, LSL #shift` -/
  | addRegLsl64 (rd rn rm : Gpr) (shift : BitVec 6 := 0#6)
  /-- `SUB Xd, Xn, Xm` -/
  | subReg64 (rd rn rm : Gpr)
  /-- `AND Xd, Xn, Xm` -/
  | andReg64 (rd rn rm : Gpr)
  /-- `EOR Xd, Xn, Xm` -/
  | eorReg64 (rd rn rm : Gpr)
  /-- `MVN Xd, Xm` (`ORN Xd, XZR, Xm`) -/
  | mvn64 (rd rm : Gpr)
  /-- `MUL Xd, Xn, Xm` (`MADD Xd, Xn, Xm, XZR`) -/
  | mul64 (rd rn rm : Gpr)
  /-- `CMP Xn, #imm12` (`SUBS XZR, Xn, #imm12`) -/
  | cmpImm64 (rn : Gpr) (imm12 : BitVec 12)
  /-- `CMP Xn, Xm` (`SUBS XZR, Xn, Xm`) -/
  | cmpReg64 (rn rm : Gpr)
  /-- `LDR Xt, [Xn, #(imm12 * 8)]` (unsigned scaled offset) -/
  | ldr64Imm (rt rn : Gpr) (imm12 : BitVec 12)
  /-- `STR Xt, [Xn, #(imm12 * 8)]` (unsigned scaled offset; `rt = xzr` stores 0) -/
  | str64Imm (rt rn : Gpr) (imm12 : BitVec 12)
  /-- `LDR Wt, [Xn, #(imm12 * 4)]` (unsigned 32-bit load zero-extended to `Xt`) -/
  | ldr32Imm (rt rn : Gpr) (imm12 : BitVec 12)
  /-- `STR Wt, [Xn, #(imm12 * 4)]` (unsigned 32-bit store; `rt = xzr` stores 0) -/
  | str32Imm (rt rn : Gpr) (imm12 : BitVec 12)
  /-- `LDRH Wt, [Xn, #(imm12 * 2)]` (unsigned 16-bit load zero-extended to `Xt`) -/
  | ldrhImm (rt rn : Gpr) (imm12 : BitVec 12)
  /-- `STRH Wt, [Xn, #(imm12 * 2)]` (unsigned 16-bit store; `rt = xzr` stores 0) -/
  | strhImm (rt rn : Gpr) (imm12 : BitVec 12)
  /-- `LDRB Wt, [Xn, #imm12]` (unsigned 8-bit load zero-extended to `Xt`) -/
  | ldrbImm (rt rn : Gpr) (imm12 : BitVec 12)
  /-- `STRB Wt, [Xn, #imm12]` (unsigned 8-bit store; `rt = xzr` stores 0) -/
  | strbImm (rt rn : Gpr) (imm12 : BitVec 12)
  /-- `B #imm26` (PC-relative signed instruction offset) -/
  | b (imm26 : BitVec 26)
  /-- `BL #imm26` (PC-relative signed branch-and-link to `x30`) -/
  | bl (imm26 : BitVec 26)
  /-- `RET` (`RET x30 = 0xd65f03c0`) -/
  | ret
  /-- `B.<cond> #imm19` (PC-relative signed instruction offset) -/
  | bCond (cond : AsmCond) (imm19 : BitVec 19)
  /-- `CBZ Xt, #imm19` (PC-relative signed instruction offset) -/
  | cbz64 (rt : Gpr) (imm19 : BitVec 19)
  /-- `CBNZ Xt, #imm19` (PC-relative signed instruction offset) -/
  | cbnz64 (rt : Gpr) (imm19 : BitVec 19)
  /-- `SVC #0` (`0xd4000001`) -/
  | svc0
  deriving DecidableEq, Repr, Inhabited

/-- Encode one `AsmInstr` as its 32-bit AArch64 A64 instruction word. -/
def encodeInstr : AsmInstr → BitVec 32
  | .movz64 rd imm16 hw =>
    0xd2800000#32 ||| (hw.zeroExtend 32 <<< 21) ||| (imm16.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32
  | .movk64 rd imm16 hw =>
    0xf2800000#32 ||| (hw.zeroExtend 32 <<< 21) ||| (imm16.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32
  | .movn64 rd imm16 hw =>
    0x92800000#32 ||| (hw.zeroExtend 32 <<< 21) ||| (imm16.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32
  | .movReg64 rd rm =>
    0xaa0003e0#32 ||| (rm.zeroExtend 32 <<< 16) ||| rd.zeroExtend 32
  | .addImm64 rd rn imm12 =>
    0x91000000#32 ||| (imm12.zeroExtend 32 <<< 10) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32
  | .subImm64 rd rn imm12 =>
    0xd1000000#32 ||| (imm12.zeroExtend 32 <<< 10) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32
  | .addRegLsl64 rd rn rm shift =>
    0x8b000000#32 ||| (rm.zeroExtend 32 <<< 16) ||| (shift.zeroExtend 32 <<< 10) |||
    (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32
  | .subReg64 rd rn rm =>
    0xcb000000#32 ||| (rm.zeroExtend 32 <<< 16) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32
  | .andReg64 rd rn rm =>
    0x8a000000#32 ||| (rm.zeroExtend 32 <<< 16) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32
  | .eorReg64 rd rn rm =>
    0xca000000#32 ||| (rm.zeroExtend 32 <<< 16) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32
  | .mvn64 rd rm =>
    0xaa2003e0#32 ||| (rm.zeroExtend 32 <<< 16) ||| rd.zeroExtend 32
  | .mul64 rd rn rm =>
    0x9b007c00#32 ||| (rm.zeroExtend 32 <<< 16) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32
  | .cmpImm64 rn imm12 =>
    0xf100001f#32 ||| (imm12.zeroExtend 32 <<< 10) ||| (rn.zeroExtend 32 <<< 5)
  | .cmpReg64 rn rm =>
    0xeb00001f#32 ||| (rm.zeroExtend 32 <<< 16) ||| (rn.zeroExtend 32 <<< 5)
  | .ldr64Imm rt rn imm12 =>
    0xf9400000#32 ||| (imm12.zeroExtend 32 <<< 10) ||| (rn.zeroExtend 32 <<< 5) ||| rt.zeroExtend 32
  | .str64Imm rt rn imm12 =>
    0xf9000000#32 ||| (imm12.zeroExtend 32 <<< 10) ||| (rn.zeroExtend 32 <<< 5) ||| rt.zeroExtend 32
  | .ldr32Imm rt rn imm12 =>
    0xb9400000#32 ||| (imm12.zeroExtend 32 <<< 10) ||| (rn.zeroExtend 32 <<< 5) ||| rt.zeroExtend 32
  | .str32Imm rt rn imm12 =>
    0xb9000000#32 ||| (imm12.zeroExtend 32 <<< 10) ||| (rn.zeroExtend 32 <<< 5) ||| rt.zeroExtend 32
  | .ldrhImm rt rn imm12 =>
    0x79400000#32 ||| (imm12.zeroExtend 32 <<< 10) ||| (rn.zeroExtend 32 <<< 5) ||| rt.zeroExtend 32
  | .strhImm rt rn imm12 =>
    0x79000000#32 ||| (imm12.zeroExtend 32 <<< 10) ||| (rn.zeroExtend 32 <<< 5) ||| rt.zeroExtend 32
  | .ldrbImm rt rn imm12 =>
    0x39400000#32 ||| (imm12.zeroExtend 32 <<< 10) ||| (rn.zeroExtend 32 <<< 5) ||| rt.zeroExtend 32
  | .strbImm rt rn imm12 =>
    0x39000000#32 ||| (imm12.zeroExtend 32 <<< 10) ||| (rn.zeroExtend 32 <<< 5) ||| rt.zeroExtend 32
  | .b imm26 =>
    0x14000000#32 ||| imm26.zeroExtend 32
  | .bl imm26 =>
    0x94000000#32 ||| imm26.zeroExtend 32
  | .ret =>
    0xd65f03c0#32
  | .bCond cond imm19 =>
    0x54000000#32 ||| (imm19.zeroExtend 32 <<< 5) ||| cond.bits.zeroExtend 32
  | .cbz64 rt imm19 =>
    0xb4000000#32 ||| (imm19.zeroExtend 32 <<< 5) ||| rt.zeroExtend 32
  | .cbnz64 rt imm19 =>
    0xb5000000#32 ||| (imm19.zeroExtend 32 <<< 5) ||| rt.zeroExtend 32
  | .svc0 =>
    0xd4000001#32

/-- Append a 32-bit word in little-endian byte order to `buf`. -/
def pushU32LE (buf : ByteArray) (w : BitVec 32) : ByteArray :=
  let b0 : UInt8 := (w.truncate 8).toNat.toUInt8
  let b1 : UInt8 := ((w >>> 8).truncate 8).toNat.toUInt8
  let b2 : UInt8 := ((w >>> 16).truncate 8).toNat.toUInt8
  let b3 : UInt8 := ((w >>> 24).truncate 8).toNat.toUInt8
  (((buf.push b0).push b1).push b2).push b3

/-- Encode a list of `AsmInstr`s as little-endian AArch64 machine-code bytes. -/
def encodeInstrsAux (acc : ByteArray) : List AsmInstr → ByteArray
  | [] => acc
  | ins :: rest => encodeInstrsAux (pushU32LE acc (encodeInstr ins)) rest

def encodeInstrs (insns : List AsmInstr) : ByteArray :=
  encodeInstrsAux (ByteArray.emptyWithCapacity (insns.length * 4)) insns

/-- Symbolic assembly stream item supporting pure 2-pass PC-relative label resolution. -/
inductive AsmItem where
  | op (ins : AsmInstr)
  | label (name : String)
  | bTo (target : String)
  | blTo (target : String)
  | bCondTo (cond : AsmCond) (target : String)
  | cbzTo (rt : Gpr) (target : String)
  | cbnzTo (rt : Gpr) (target : String)
  deriving DecidableEq, Repr

private def collectLabelsAux (idx : Nat) (acc : List (String × Nat)) :
    List AsmItem → List (String × Nat)
  | [] => acc
  | .label nm :: rest => collectLabelsAux idx ((nm, idx) :: acc) rest
  | _ :: rest => collectLabelsAux (idx + 1) acc rest

private def lookupLabel (nm : String) : List (String × Nat) → Option Nat
  | [] => none
  | (k, v) :: rest => if k == nm then some v else lookupLabel nm rest

private def resolveItem (labels : List (String × Nat)) (idx : Nat) :
    AsmItem → Except String (Option AsmInstr)
  | .label _ => .ok none
  | .op ins => .ok (some ins)
  | .bTo tgt =>
    match lookupLabel tgt labels with
    | none => .error s!"aarch64 assembler: undefined branch target '{tgt}'"
    | some tIdx =>
      let diff : Int := (tIdx : Int) - (idx : Int)
      if diff < -(1 <<< 25) || diff >= (1 <<< 25) then
        .error s!"aarch64 assembler: B target '{tgt}' offset {diff} out of 26-bit range"
      else
        .ok (some (.b (BitVec.ofInt 26 diff)))
  | .blTo tgt =>
    match lookupLabel tgt labels with
    | none => .error s!"aarch64 assembler: undefined BL target '{tgt}'"
    | some tIdx =>
      let diff : Int := (tIdx : Int) - (idx : Int)
      if diff < -(1 <<< 25) || diff >= (1 <<< 25) then
        .error s!"aarch64 assembler: BL target '{tgt}' offset {diff} out of 26-bit range"
      else
        .ok (some (.bl (BitVec.ofInt 26 diff)))
  | .bCondTo cond tgt =>
    match lookupLabel tgt labels with
    | none => .error s!"aarch64 assembler: undefined conditional branch target '{tgt}'"
    | some tIdx =>
      let diff : Int := (tIdx : Int) - (idx : Int)
      if diff < -(1 <<< 18) || diff >= (1 <<< 18) then
        .error s!"aarch64 assembler: B.cond target '{tgt}' offset {diff} out of 19-bit range"
      else
        .ok (some (.bCond cond (BitVec.ofInt 19 diff)))
  | .cbzTo rt tgt =>
    match lookupLabel tgt labels with
    | none => .error s!"aarch64 assembler: undefined CBZ target '{tgt}'"
    | some tIdx =>
      let diff : Int := (tIdx : Int) - (idx : Int)
      if diff < -(1 <<< 18) || diff >= (1 <<< 18) then
        .error s!"aarch64 assembler: CBZ target '{tgt}' offset {diff} out of 19-bit range"
      else
        .ok (some (.cbz64 rt (BitVec.ofInt 19 diff)))
  | .cbnzTo rt tgt =>
    match lookupLabel tgt labels with
    | none => .error s!"aarch64 assembler: undefined CBNZ target '{tgt}'"
    | some tIdx =>
      let diff : Int := (tIdx : Int) - (idx : Int)
      if diff < -(1 <<< 18) || diff >= (1 <<< 18) then
        .error s!"aarch64 assembler: CBNZ target '{tgt}' offset {diff} out of 19-bit range"
      else
        .ok (some (.cbnz64 rt (BitVec.ofInt 19 diff)))

private def assembleAux (labels : List (String × Nat)) (idx : Nat) (acc : List AsmInstr) :
    List AsmItem → Except String (List AsmInstr)
  | [] => .ok acc.reverse
  | item :: rest =>
    match resolveItem labels idx item with
    | .error e => .error e
    | .ok none => assembleAux labels idx acc rest
    | .ok (some ins) => assembleAux labels (idx + 1) (ins :: acc) rest

/-- Pure 2-pass AArch64 label assembler: resolves every symbolic branch target to a PC-relative
    signed instruction offset. -/
def assemble (items : List AsmItem) : Except String (List AsmInstr) :=
  let labels := collectLabelsAux 0 [] items
  assembleAux labels 0 [] items

end Vane.Elf.AArch64
