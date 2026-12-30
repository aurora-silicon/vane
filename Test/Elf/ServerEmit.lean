module

public import Test.Harness
import Test.Backend.VaneSim
import Test.Onnx.Common
import Vane.Elf.Common
import Vane.Elf.SpatialServerEmit
import Vane.Elf.ServerEmit
import Vane.Elf.Elf64Emit
import Vane.Spec.FrozenE2E

/-!
# Persistent `VaneServer` Static ELF64 Emitter, Tamper & Boundary Matrix Tests (`Test.ServerEmit`)

Verifies:
1. Exact `expectedArm64Instr` `Arm64.decode` round-trip for every `AsmInstr` variant and every
   instruction in `serverStartAsmItems`, plus `encodeInstrs` byte-length check.
2. `checkElf16KPageSafe`, `Arm64.Process.ElfImage.parse`, `shmSlotLayoutWellFormed`, single-stage
   H16 & H17 compilation, and fail-closed rejection of multi-stage H16 and `--spatial-tile`.
3. Byte-level ELF64 tamper tests:
   - All 6 header/PHDR mutations (`bad magic`, `wrong e_machine`, `wrong e_type`, `W^X violation`,
     `misaligned p_vaddr`, `entry outside RX`) rejected by `Arm64.Process.ElfImage.parse`.
   - All 5 16 KiB page-safety PHDR mutations rejected by `checkElf16KPageSafe`.
4. Full 9-point FP16 boundary matrices on `VaneServer`:
   - `relu_fp16` (`reqNonNaN = true`, `reqNeNorm = false`): `+0.0`, `-0.0`, min subnormal, largest
     finite, `+Inf`, `-Inf` → `TAG_SLOT_DONE` + 1 exec; qNaN, sNaN, neg NaN → `TAG_ERR(ERR_FP16_NAN)`
     + 0 execs + server stays alive.
   - `Transpose` (`reqNonNaN = true`, `reqNeNorm = true`): `+0.0`, min subnormal, largest finite,
     `+Inf`, `-Inf` → `TAG_SLOT_DONE` + 1 exec; `-0.0` → `TAG_ERR(ERR_FP16_NENORM)` + 0 execs;
     all 3 NaNs → `TAG_ERR(ERR_FP16_NAN)` + 0 execs; server stays alive throughout.
5. Full concrete simulation under `vaneServerMachine target` (supporting `mmap(fd=3)`, `munmap`,
   1-byte partial `read`/`write`, `-EINTR` storms, and `deviceFault`):
   - Single-stage `relu_fp16.onnx`: multi-request ping-pong slot 0 & slot 1 with bit-exact outputs
     vs `evalOnnxBytes`, other-slot bit-for-bit preservation, 1-byte partial I/O + `-EINTR` storms,
     and in-band `TAG_ERR` survival (`ERR_BAD_TAG`, `ERR_BAD_SLOT`, `ERR_FP16_NAN`).
   - `ERR_FP16_NAN` priority over `-0.0` when both appear in one `reqNeNorm = true` frame.
   - Multi-stage 2-stage partitioned `Relu -> Neg` graph, 2-stage `resnet18_compact_fp16`, and
     2-stage cross-stage skip-connection graph (`Relu -> Add(x) -> Sigmoid -> Add(x)`) cross-checked
     bit-exact against both `runUnifiedChainConcurrentOnnx` (`sim-hwx`) and `evalOnnxBytes` with
     2-stage `ERR_FP16_NAN` survival.
   - Clean EOF (`exit 0`), truncated header (`7 B`) and truncated payload (`18 B`) → `exit 1`,
     and `deviceFault = some 19` (`-ENODEV`) → `exit 3`.
-/

namespace ServerEmitTests

open Arm64
open Test.VaneSim
open OnnxCommon
open Vane.Elf
open Vane.Elf.AArch64
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine

-- ============================================================================
-- 1. Expected AArch64 Decode Model, Byte-Mutation Helpers, & Inline Test Graphs
-- ============================================================================

/-- Expected `Arm64.Instr` corresponding to every `AsmInstr` variant. -/
private def expectedArm64Instr : AsmInstr → Arm64.Instr
  | .movz64 rd imm16 hw => .moveWide .W64 .MOVZ (Reg.fromZRBits rd) imm16 (hw.toNat * 16)
  | .movk64 rd imm16 hw => .moveWide .W64 .MOVK (Reg.fromZRBits rd) imm16 (hw.toNat * 16)
  | .movn64 rd imm16 hw => .moveWide .W64 .MOVN (Reg.fromZRBits rd) imm16 (hw.toNat * 16)
  | .movReg64 rd rm => .logicalShift .W64 .ORR (Reg.fromZRBits rd) .xzr (Reg.fromZRBits rm) .LSL 0
  | .addImm64 rd rn imm12 => .addSubImm .W64 .ADD (Reg.fromSPBits rd) (Reg.fromSPBits rn) imm12 false
  | .subImm64 rd rn imm12 => .addSubImm .W64 .SUB (Reg.fromSPBits rd) (Reg.fromSPBits rn) imm12 false
  | .addRegLsl64 rd rn rm shift =>
    .addSubShift .W64 .ADD (Reg.fromZRBits rd) (Reg.fromZRBits rn) (Reg.fromZRBits rm) .LSL shift.toNat
  | .subReg64 rd rn rm =>
    .addSubShift .W64 .SUB (Reg.fromZRBits rd) (Reg.fromZRBits rn) (Reg.fromZRBits rm) .LSL 0
  | .andReg64 rd rn rm =>
    .logicalShift .W64 .AND (Reg.fromZRBits rd) (Reg.fromZRBits rn) (Reg.fromZRBits rm) .LSL 0
  | .eorReg64 rd rn rm =>
    .logicalShift .W64 .EOR (Reg.fromZRBits rd) (Reg.fromZRBits rn) (Reg.fromZRBits rm) .LSL 0
  | .mvn64 rd rm =>
    .logicalShift .W64 .ORN (Reg.fromZRBits rd) .xzr (Reg.fromZRBits rm) .LSL 0
  | .mul64 rd rn rm =>
    .dataProc3 .W64 .MADD (Reg.fromZRBits rd) (Reg.fromZRBits rn) (Reg.fromZRBits rm) .xzr
  | .cmpImm64 rn imm12 => .addSubImm .W64 .SUBS .xzr (Reg.fromSPBits rn) imm12 false
  | .cmpReg64 rn rm => .addSubShift .W64 .SUBS .xzr (Reg.fromZRBits rn) (Reg.fromZRBits rm) .LSL 0
  | .ldr64Imm rt rn imm12 =>
    .ldr .W64 .X64 false (Reg.fromZRBits rt) (.Offset (Reg.fromSPBits rn) ((imm12.zeroExtend 64) <<< 3))
  | .str64Imm rt rn imm12 =>
    .str .X64 (Reg.fromZRBits rt) (.Offset (Reg.fromSPBits rn) ((imm12.zeroExtend 64) <<< 3))
  | .ldr32Imm rt rn imm12 =>
    .ldr .W32 .W32 false (Reg.fromZRBits rt) (.Offset (Reg.fromSPBits rn) ((imm12.zeroExtend 64) <<< 2))
  | .str32Imm rt rn imm12 =>
    .str .W32 (Reg.fromZRBits rt) (.Offset (Reg.fromSPBits rn) ((imm12.zeroExtend 64) <<< 2))
  | .ldrhImm rt rn imm12 =>
    .ldr .W32 .H16 false (Reg.fromZRBits rt) (.Offset (Reg.fromSPBits rn) ((imm12.zeroExtend 64) <<< 1))
  | .strhImm rt rn imm12 =>
    .str .H16 (Reg.fromZRBits rt) (.Offset (Reg.fromSPBits rn) ((imm12.zeroExtend 64) <<< 1))
  | .ldrbImm rt rn imm12 =>
    .ldr .W32 .B8 false (Reg.fromZRBits rt) (.Offset (Reg.fromSPBits rn) (imm12.zeroExtend 64))
  | .strbImm rt rn imm12 =>
    .str .B8 (Reg.fromZRBits rt) (.Offset (Reg.fromSPBits rn) (imm12.zeroExtend 64))
  | .b imm26 => .b ((imm26.signExtend 64) <<< 2)
  | .bl imm26 => .bl ((imm26.signExtend 64) <<< 2)
  | .ret => .ret (Reg.gpr 30#5)
  | .bCond cond imm19 => .bCond (CondCode.ofBits cond.bits) ((imm19.signExtend 64) <<< 2)
  | .cbz64 rt imm19 => .cbz .W64 false (Reg.fromZRBits rt) ((imm19.signExtend 64) <<< 2)
  | .cbnz64 rt imm19 => .cbz .W64 true (Reg.fromZRBits rt) ((imm19.signExtend 64) <<< 2)
  | .svc0 => .system false 0#16

/-- Replace the byte at file offset `off`. -/
private def setByte (bs : List (BitVec 8)) (off : Nat) (v : BitVec 8) : List (BitVec 8) :=
  bs.take off ++ v :: bs.drop (off + 1)

/-- Write a little-endian `u16` at file offset `off`. -/
private def setU16LE (bs : List (BitVec 8)) (off : Nat) (v : Nat) : List (BitVec 8) :=
  setByte (setByte bs off (BitVec.ofNat 8 v)) (off + 1) (BitVec.ofNat 8 (v >>> 8))

/-- Write a little-endian `u32` at file offset `off`. -/
private def setU32LE (bs : List (BitVec 8)) (off : Nat) (v : Nat) : List (BitVec 8) :=
  overwriteSlice bs off (encodeU32LE v.toUInt32)

/-- Write a little-endian `u64` at file offset `off`. -/
private def setU64LE (bs : List (BitVec 8)) (off : Nat) (v : Nat) : List (BitVec 8) :=
  overwriteSlice bs off (encodeU64LE v.toUInt64)

/-- Read a little-endian `u64` at file offset `off` (missing bytes read as 0). -/
private def readU64LE (bs : List (BitVec 8)) (off : Nat) : Nat :=
  (List.range 8).foldl (fun acc i => acc + (bs.getD (off + i) 0#8).toNat <<< (8 * i)) 0

/-- Assert that `Arm64.Process.ElfImage.parse` rejects `elf`. -/
private def expectParseError (label : String) (elf : List (BitVec 8)) : Except String Unit := do
  match Arm64.Process.ElfImage.parse elf with
  | .ok _ => throw s!"{label}: expected ElfImage.parse to reject tampered ELF, but it parsed"
  | .error _ => pure ()

/-- Build a tiny `Transpose` `[1, 2, 4, 4] -> [1, 4, 2, 4]` ONNX model whose compiled chain has
    both `reqNonNaN = true` and `reqNeNorm = true`. -/
private def mkTransposeNeNormOnnx : ByteArray :=
  let n1 := pbNode "Transpose" "tr0" #["x"] #["y"] #[pbAttrInts "perm" #[0, 2, 1, 3]]
  let g := pbGraph "transpose_nenorm"
    #[pbVITyped "x" #[1, 2, 4, 4]] #[pbVITyped "y" #[1, 4, 2, 4]] #[] #[n1]
  pbWrapModel 17 g

/-- Build a fast 2-op `[1, 4, 4, 4]` ONNX graph (`Relu -> Neg`) that partitions into 2 stages
    with `--partition 2` for fast multi-stage `vaneServerMachine` ping-pong simulation. -/
private def mkTwoStageOnnx : ByteArray :=
  let n1 := pbNode "Relu" "r0" #["x"] #["h"] #[]
  let n2 := pbNode "Neg" "n0" #["h"] #["y"] #[]
  let g := pbGraph "two_stage_relu_neg"
    #[pbVITyped "x" #[1, 4, 4, 4]] #[pbVITyped "y" #[1, 4, 4, 4]] #[] #[n1, n2]
  pbWrapModel 17 g

/-- Build a compact 2-stage cross-stage skip-connection `[1, 4, 4, 4]` ONNX graph
    (`Relu -> Add(x) -> Sigmoid -> Add(x)`) that exercises a cross-stage skip edge (`x` feeding
    both stage 0 and stage 1) and a 2-input stage under `--partition 2`. -/
private def mkTwoStageSkipOnnx : ByteArray :=
  let n1 := pbNode "Relu" "r0" #["x"] #["r"] #[]
  let n2 := pbNode "Add" "a0" #["r", "x"] #["t1"] #[]
  let n3 := pbNode "Sigmoid" "s0" #["t1"] #["s"] #[]
  let n4 := pbNode "Add" "a1" #["s", "x"] #["y"] #[]
  let g := pbGraph "two_stage_skip_relu_add_sig_add"
    #[pbVITyped "x" #[1, 4, 4, 4]] #[pbVITyped "y" #[1, 4, 4, 4]] #[] #[n1, n2, n3, n4]
  pbWrapModel 17 g

/-- Build a 3x3 padded Conv2D `[1, 4, 7, 8] -> [1, 4, 7, 8]` ONNX model whose 2x2 spatial tiling
    produces 2 unique tile programs (asymmetric top/bottom tile heights with halo crop/stitch) to
    test multi-program H17 spatial-tile execution AND H16 multi-program spatial-tile rejection. -/
private def mkConv3x3SpatialOnnx : ByteArray :=
  let wVals : Array UInt16 := Array.ofFn (n := 4 * 4 * 3 * 3) fun i =>
    if i.val % 5 == 0 then 0x3800 else if i.val % 3 == 0 then 0xb400 else 0x3000
  let wInit := pbTensorFp16Raw "w" #[4, 4, 3, 3] wVals
  let n1 := pbNode "Conv" "c0" #["x", "w"] #["y"]
    #[pbAttrInts "kernel_shape" #[3, 3], pbAttrInts "pads" #[1, 1, 1, 1]]
  let g := pbGraph "conv3x3_spatial_tile"
    #[pbVITyped "x" #[1, 4, 7, 8]] #[pbVITyped "y" #[1, 4, 7, 8]] #[wInit] #[n1]
  pbWrapModel 17 g

/-- Run one constant-FP16-bit-pattern boundary point on a `VaneServer` ELF (`slot 0`), checking
    exact response (`TAG_SLOT_DONE` or `TAG_ERR errCode`), `accelExecCount`, `exitCode = 0`
    (confirming server stays alive through in-band errors until EOF), SHM preservation on error,
    and balanced ANE open/close with zero leaked fds. -/
private def checkServerBoundary (label : String) (img : AsmCore.Process.ElfImage)
    (lay : ShmSlotLayout) (dims : Vane.Pe.TensorDims) (val : UInt16)
    (wantErr? : Option UInt32) : Except String Unit := do
  let frame : Array (Surface UInt16) := #[mkTestSurface dims fun _ _ _ => val]
  let inBytes := surfacesToBytes frame
  let baseShm := List.replicate lay.totalSize 0x5a#8
  let shmInit := overwriteSlice baseShm (0 * lay.slotStride + lay.inOffset) inBytes
  let req := encodeVaneRequest (.runSlot 7 0)
  let (sf, out, tr, _) ← runServerImgUnderMachine img lay req shmInit { target := .h17 }
  if out.exitCode != 0#64 || out.signal.isSome || !out.stderr.isEmpty then
    throw s!"{label}: fp16 0x{val.toNat} expected clean server exit 0, got exit={out.exitCode}, sig={repr out.signal}, stderr={out.stderr.length}B"
  if aneOpenCount tr != 1 || aneLoadCount tr != 1 || aneCloseCount tr != 1 || !checkAllSlotsClosed sf then
    throw s!"{label}: fp16 0x{val.toNat} unexpected ANE lifecycle open={aneOpenCount tr} load={aneLoadCount tr} close={aneCloseCount tr}"
  match wantErr? with
  | none =>
    if out.stdout != encodeVaneResponse (.slotDone 7 0) then
      throw s!"{label}: fp16 0x{val.toNat} expected TAG_SLOT_DONE(7, 0)"
    if accelExecCount tr != 1 then
      throw s!"{label}: fp16 0x{val.toNat} expected 1 accel exec, got {accelExecCount tr}"
    if (readShmSlice sf lay 0 lay.outOffset lay.outBytes).isNone then
      throw s!"{label}: fp16 0x{val.toNat} missing output slice in slot 0"
  | some errCode =>
    if out.stdout != encodeVaneResponse (.err 7 errCode) then
      throw s!"{label}: fp16 0x{val.toNat} expected TAG_ERR(7, {errCode})"
    if accelExecCount tr != 0 then
      throw s!"{label}: fp16 0x{val.toNat} expected 0 accel execs on reject, got {accelExecCount tr}"
    if readShmSlice sf lay 0 0 lay.slotStride != some ((shmInit.drop 0).take lay.slotStride) then
      throw s!"{label}: fp16 0x{val.toNat} mutated SHM slot 0 on TAG_ERR"

/-- Run a list of server FP16 boundary checks, optionally in parallel. -/
private def checkServerBoundaries (parallel : Bool) (img : AsmCore.Process.ElfImage)
    (lay : ShmSlotLayout) (dims : Vane.Pe.TensorDims)
    (cases : List (String × UInt16 × Option UInt32)) : Except String Unit :=
  if parallel then
    let spawned := cases.map fun (label, val, wantErr?) =>
      Task.spawn fun () => checkServerBoundary label img lay dims val wantErr?
    spawned.forM fun t => t.get
  else
    cases.forM fun (label, val, wantErr?) =>
      checkServerBoundary label img lay dims val wantErr?

-- ============================================================================
-- 2. Test Suite
-- ============================================================================

public def runServerEmitTests (parallel : Bool) : IO (Array TestResult) := do
  let reluOnnx ← IO.FS.readBinFile "tests/models/relu_fp16.onnx"
  let resnetOnnx ← IO.FS.readBinFile "tests/models/resnet18_compact_fp16.onnx"
  let transposeOnnx := mkTransposeNeNormOnnx

  let mut tasks : Array (Unit → TestResult) := #[]

  -- Test 1: Exact expectedArm64Instr round-trip for every AsmInstr variant & all serverStartAsmItems
  tasks := tasks.push (fun () => checkOk "server-emit: Arm64.decode exact round-trip for every AsmInstr variant and all server _start insns" (do
    let samples : List AsmInstr := [
      .movz64 x19 0x0800#16 0#2,
      .movk64 x19 0x0040#16 1#2,
      .movn64 x0 99#16 0#2,
      .movReg64 x10 x0,
      .addImm64 x9 x9 8#12,
      .subImm64 x11 x11 1#12,
      .addRegLsl64 x9 x20 x21 3#6,
      .addRegLsl64 x9 x9 x0 0#6,
      .subReg64 x10 x10 x0,
      .andReg64 x0 x0 x12,
      .eorReg64 x0 x0 x12,
      .mvn64 x0 x1,
      .mul64 x9 x10 x11,
      .cmpImm64 x0 0#12,
      .cmpReg64 x21 x24,
      .ldr64Imm x20 x19 12#12,
      .str64Imm xzr x9 0#12,
      .str64Imm x0 x9 1#12,
      .ldr32Imm x9 x15 0#12,
      .ldr32Imm x9 x15 4#12,
      .str32Imm x10 x15 8#12,
      .str32Imm xzr x15 9#12,
      .ldrhImm x0 x9 0#12,
      .strhImm x0 x9 3#12,
      .ldrbImm x0 x9 2#12,
      .strbImm x0 x9 5#12,
      .b (BitVec.ofInt 26 (-17)),
      .bl (BitVec.ofInt 26 23),
      .ret,
      .bCond .eq (BitVec.ofInt 19 5),
      .bCond .ne (BitVec.ofInt 19 7),
      .bCond .hs (BitVec.ofInt 19 12),
      .bCond .lo (BitVec.ofInt 19 6),
      .bCond .hi (BitVec.ofInt 19 (-4)),
      .bCond .ls (BitVec.ofInt 19 (-9)),
      .bCond .lt (BitVec.ofInt 19 33),
      .bCond .le (BitVec.ofInt 19 (-8)),
      .cbz64 x0 (BitVec.ofInt 19 20),
      .cbnz64 x11 (BitVec.ofInt 19 (-3)),
      .svc0
    ]
    for ins in samples do
      let word := encodeInstr ins
      let want := expectedArm64Instr ins
      match Arm64.decode word with
      | some got =>
        if got != want then
          throw s!"decode mismatch for {repr ins}: word={word}, got={repr got}, expected={repr want}"
      | none =>
        throw s!"Arm64.decode returned none for {repr ins} (word={word})"
    let insns ← assemble serverStartAsmItems
    if ENTRY_OFFSET + insns.length * 4 > CFG_OFFSET then
      throw s!"server _start ({insns.length * 4}B) exceeds CFG_OFFSET"
    if (encodeInstrs insns).size != 4 * insns.length then
      throw s!"encodeInstrs(server _start).size = {(encodeInstrs insns).size}, expected {4 * insns.length}"
    if (encodeInstrs []).size != 0 then
      throw "encodeInstrs([]).size != 0"
    for (ins, idx) in insns.zipIdx do
      let word := encodeInstr ins
      let want := expectedArm64Instr ins
      match Arm64.decode word with
      | some got =>
        if got != want then
          throw s!"server _start[{idx}] decode mismatch for {repr ins}: got={repr got}, expected={repr want}"
      | none =>
        throw s!"server _start[{idx}] undecodable: {repr ins} (word={word})"
    let spInsns ← assemble spatialServerStartAsmItems
    if ENTRY_OFFSET + spInsns.length * 4 > CFG_OFFSET then
      throw s!"spatial server _start ({spInsns.length * 4}B) exceeds CFG_OFFSET"
    if (encodeInstrs spInsns).size != 4 * spInsns.length then
      throw s!"encodeInstrs(spatial server _start).size = {(encodeInstrs spInsns).size}, expected {4 * spInsns.length}"
    for (ins, idx) in spInsns.zipIdx do
      let word := encodeInstr ins
      let want := expectedArm64Instr ins
      match Arm64.decode word with
      | some got =>
        if got != want then
          throw s!"spatial server _start[{idx}] decode mismatch for {repr ins}: got={repr got}, expected={repr want}"
      | none =>
        throw s!"spatial server _start[{idx}] undecodable: {repr ins} (word={word})"
  ))

  -- Test 2: 16 KiB page safety, layout invariants, H16 & H17 single-stage, and H16 multi-stage / spatial-tile reject
  tasks := tasks.push (fun () => checkOk "server-emit: Elf16KPageSafe, ShmSlotLayout invariants, H16/H17 load, and H16 multi-stage / spatial-tile rejection" (do
    let srv ← compileOnnxToServerElf reluOnnx { target := .h17 }
    if !checkElf16KPageSafe srv.elfBytes then
      throw "checkElf16KPageSafe returned false for relu_fp16 H17 server ELF"
    let img ← Arm64.Process.ElfImage.parse srv.elfBytes
    if img.segments.length != 2 then
      throw s!"expected 2 PT_LOAD segments, got {img.segments.length}"
    if img.entry != BitVec.ofNat 64 ENTRY_VADDR then
      throw s!"unexpected e_entry {img.entry}"
    let lay := srv.shmSlotLayout
    if lay.numSlots != 2 || lay.inBytes == 0 || lay.outBytes == 0 ||
       lay.inOffset + lay.inBytes > lay.outOffset ||
       lay.outOffset + lay.outBytes > lay.slotStride ||
       lay.numSlots * lay.slotStride > lay.totalSize ||
       lay.totalSize % ANE_PAGE_SIZE_16K != 0 then
      throw s!"malformed ShmSlotLayout: {repr lay}"

    -- Single-stage H16 compiles, is 16 KiB page-safe, and runs clean EOF under H16 machine
    let srv16 ← compileOnnxToServerElf reluOnnx { target := .h16 }
    if !checkElf16KPageSafe srv16.elfBytes then
      throw "checkElf16KPageSafe returned false for relu_fp16 H16 server ELF"
    let (sf16, out16, tr16, _) ← runServerUnderMachine srv16 []
      (List.replicate srv16.shmSlotLayout.totalSize 0#8) { target := .h16 }
    if out16.exitCode != 0#64 || aneLoadCount tr16 != 1 || !checkAllSlotsClosed sf16 then
      throw s!"single-stage H16 server EOF failed: exit={out16.exitCode}, loads={aneLoadCount tr16}"

    -- Multi-stage H16 must fail closed
    match compileOnnxToServerElf resnetOnnx { target := .h16, partitionMode := .stages 2 } with
    | .ok _ => throw "expected multi-stage H16 compile-server-elf to fail closed"
    | .error msg =>
      if (msg.splitOn "multi-stage H16").length <= 1 then
        throw s!"expected multi-stage H16 rejection message, got: {msg}"

    -- Single-program spatial-tile succeeds on both H17 and H16 and is 16 KiB page-safe
    let srvSp17 ← compileOnnxToServerElf reluOnnx { target := .h17, spatialTileMode := .grid { gridH := 2, gridW := 2 } }
    if !checkElf16KPageSafe srvSp17.elfBytes then
      throw "checkElf16KPageSafe returned false for relu_fp16 spatial-tile 2x2 H17 server ELF"
    let srvSp16 ← compileOnnxToServerElf reluOnnx { target := .h16, spatialTileMode := .grid { gridH := 2, gridW := 2 } }
    if !checkElf16KPageSafe srvSp16.elfBytes then
      throw "checkElf16KPageSafe returned false for relu_fp16 spatial-tile 2x2 H16 server ELF"

    -- Multi-program spatial-tile on H16 must fail closed (H16 1-program-per-boot caveat)
    let conv3x3Onnx := mkConv3x3SpatialOnnx
    match compileOnnxToServerElf conv3x3Onnx { target := .h16, spatialTileMode := .grid { gridH := 2, gridW := 2 } } with
    | .ok _ => throw "expected multi-program spatial-tile H16 compile-server-elf to fail closed"
    | .error msg =>
      if (msg.splitOn "multi-program spatial_tile on H16").length <= 1 then
        throw s!"expected multi-program spatial_tile on H16 rejection message, got: {msg}"
  ))

  -- Test 3: All 6 byte-level ELF64 header/PHDR tamper mutations rejected by ElfImage.parse
  tasks := tasks.push (fun () => checkOk "tamper: ElfImage.parse rejects 6 byte-level ELF64 mutations of relu_fp16 server ELF" (do
    let srv ← compileOnnxToServerElf reluOnnx { target := .h17 }
    let elfBytes := srv.elfBytes
    let _ ← Arm64.Process.ElfImage.parse elfBytes
    -- 1. Corrupted ELF magic byte (0x7f -> 0x00).
    expectParseError "bad magic" (setByte elfBytes 0 0x00#8)
    -- 2. Wrong e_machine (183 -> 62, x86_64).
    expectParseError "wrong e_machine" (setU16LE elfBytes 18 62)
    -- 3. Wrong e_type (ET_EXEC=2 -> ET_DYN=3).
    expectParseError "wrong e_type" (setU16LE elfBytes 16 3)
    -- 4. W^X violation: set PF_W on Segment 0 RX phdr (flags 5 -> 7).
    expectParseError "W^X violation" (setU32LE elfBytes (64 + 4) 7)
    -- 5. Misaligned p_vaddr on Segment 1 (+1).
    let seg1Vaddr := readU64LE elfBytes (120 + 16)
    if seg1Vaddr == 0 then throw "tamper: failed to read Segment 1 p_vaddr"
    expectParseError "misaligned p_vaddr" (setU64LE elfBytes (120 + 16) (seg1Vaddr + 1))
    -- 6. Entry point moved outside the RX segment (into Segment 1).
    expectParseError "entry outside RX" (setU64LE elfBytes 24 seg1Vaddr)
  ))

  -- Test 4: Full 9-point FP16 non-NaN boundary matrix on relu_fp16 VaneServer
  tasks := tasks.push (fun () => checkOk "fp16-guard: relu_fp16 VaneServer 9-point non-NaN boundary matrix" (do
    let srv ← compileOnnxToServerElf reluOnnx { target := .h17 }
    if srv.reqNonNaN != true || srv.reqNeNorm != false then
      throw s!"unexpected relu_fp16 guards: reqNonNaN={srv.reqNonNaN}, reqNeNorm={srv.reqNeNorm}"
    let img ← Arm64.Process.ElfImage.parse srv.elfBytes
    checkServerBoundaries parallel img srv.shmSlotLayout { c := 16, h := 8, w := 8 } [
      ("relu +0.0",           0x0000, none),
      ("relu -0.0",           0x8000, none),
      ("relu min subnormal",  0x0001, none),
      ("relu largest finite", 0x7bff, none),
      ("relu +Inf",           0x7c00, none),
      ("relu -Inf",           0xfc00, none),
      ("relu quiet NaN",      0x7e00, some ERR_FP16_NAN),
      ("relu signaling NaN",  0x7c01, some ERR_FP16_NAN),
      ("relu negative NaN",   0xffff, some ERR_FP16_NAN)
    ]
  ))

  -- Test 5: Full 9-point FP16 neNorm boundary matrix on Transpose VaneServer
  tasks := tasks.push (fun () => checkOk "fp16-guard: Transpose VaneServer 9-point neNorm boundary matrix" (do
    let srv ← compileOnnxToServerElf transposeOnnx { target := .h17 }
    if srv.reqNonNaN != true || srv.reqNeNorm != true then
      throw s!"unexpected Transpose guards: reqNonNaN={srv.reqNonNaN}, reqNeNorm={srv.reqNeNorm}"
    let img ← Arm64.Process.ElfImage.parse srv.elfBytes
    checkServerBoundaries parallel img srv.shmSlotLayout { c := 2, h := 4, w := 4 } [
      ("transpose +0.0",           0x0000, none),
      ("transpose -0.0",           0x8000, some ERR_FP16_NENORM),
      ("transpose min subnormal",  0x0001, none),
      ("transpose largest finite", 0x7bff, none),
      ("transpose +Inf",           0x7c00, none),
      ("transpose -Inf",           0xfc00, none),
      ("transpose quiet NaN",      0x7e00, some ERR_FP16_NAN),
      ("transpose signaling NaN",  0x7c01, some ERR_FP16_NAN),
      ("transpose negative NaN",   0xffff, some ERR_FP16_NAN)
    ]
  ))

  -- Test 6: relu_fp16 ping-pong slot 0 & 1 + 1-byte partial read/write + -EINTR storms + TAG_ERR survival
  tasks := tasks.push (fun () => checkOk "vane-server: relu_fp16 ping-pong slots, 1B partial I/O + -EINTR storms, and BAD_TAG/BAD_SLOT/NAN survival" (do
    let opts : CompileOnnxOpts := { target := .h17 }
    let srv ← compileOnnxToServerElf reluOnnx opts
    let lay := srv.shmSlotLayout

    let valsA : Array UInt16 := #[0x3c00, 0xbc00, 0x8000, 0x0000, 0x4000, 0xc200, 0x7c00, 0xfc00, 0x0001, 0x8001, 0x4500, 0xc500]
    let valsB : Array UInt16 := #[0xc400, 0x4400, 0x3800, 0xb800, 0x0400, 0x8400, 0x7bff, 0xfbff, 0x0000, 0x3c00, 0x4200, 0xbc00]
    let frame0 : Array (Surface UInt16) := #[mkReluTestSurface fun ch r col => valsA[(ch * 16 + r * 4 + col) % valsA.size]!]
    let frame1 : Array (Surface UInt16) := #[mkReluTestSurface fun ch r col => valsB[(ch * 16 + r * 4 + col) % valsB.size]!]
    let want0 ← evalOnnxBytes reluOnnx opts frame0
    let want1 ← evalOnnxBytes reluOnnx opts frame1
    let in0 := surfacesToBytes frame0
    let in1 := surfacesToBytes frame1
    let wantBytes0 := surfacesToBytes want0
    let wantBytes1 := surfacesToBytes want1

    -- Seed SHM with frame0 in slot 0 and frame1 in slot 1 (distinct canary bytes in output regions)
    let baseShm := List.replicate lay.totalSize 0x5a#8
    let shm0 := overwriteSlice (overwriteSlice baseShm (0 * lay.slotStride + lay.inOffset) in0)
      (1 * lay.slotStride + lay.inOffset) in1

    -- Session A: runSlot(10, 0) -> badTag(99, 11) -> badSlot(12, 2) -> runSlot(13, 1) -> EOF
    -- Under 1-byte partial reads & writes AND eintrBudget = 50!
    let reqStreamA :=
      encodeVaneRequest (.runSlot 10 0) ++
      encodeVaneRequest (.badTag { tag := 99, flags := 0, reqId := 11 }) ++
      encodeVaneRequest (.runSlot 12 2) ++
      encodeVaneRequest (.runSlot 13 1)
    let wantRespA :=
      encodeVaneResponse (.slotDone 10 0) ++
      encodeVaneResponse (.err 11 ERR_BAD_TAG) ++
      encodeVaneResponse (.err 12 ERR_BAD_SLOT) ++
      encodeVaneResponse (.slotDone 13 1)

    let simOpts1B : SimOpts := { target := .h17, maxReadChunk := some 1, maxWriteChunk := some 1, fuel := 600000 }
    let (sfA, outA, trA, _) ← runServerUnderMachine srv reqStreamA shm0 simOpts1B none 50
    if outA.exitCode != 0#64 || outA.signal.isSome || !outA.stderr.isEmpty then
      throw s!"session A failed: exit={outA.exitCode}, sig={repr outA.signal}, stderr={outA.stderr.length}B"
    if outA.stdout != wantRespA then
      throw s!"session A stdout mismatch (got {outA.stdout.length}B, want {wantRespA.length}B)"
    if aneOpenCount trA != 1 || aneLoadCount trA != 1 || aneCloseCount trA != 1 || accelExecCount trA != 2 then
      throw s!"session A trace mismatch: open={aneOpenCount trA}, load={aneLoadCount trA}, exec={accelExecCount trA}, close={aneCloseCount trA}"
    if !checkAllSlotsClosed sfA then
      throw "session A leaked open ANE fd"
    if sfA.dev.eintrBudget != 0 then
      throw s!"expected all 50 -EINTR interruptions to be exercised and retried, remaining={sfA.dev.eintrBudget}"

    -- Verify both slot 0 and slot 1 outputs match bit-exact AND inputs were preserved!
    if readShmSlice sfA lay 0 lay.outOffset lay.outBytes != some wantBytes0 then
      throw "session A slot 0 output mismatch"
    if readShmSlice sfA lay 1 lay.outOffset lay.outBytes != some wantBytes1 then
      throw "session A slot 1 output mismatch"
    if readShmSlice sfA lay 0 lay.inOffset lay.inBytes != some in0 then
      throw "session A slot 0 input clobbered"
    if readShmSlice sfA lay 1 lay.inOffset lay.inBytes != some in1 then
      throw "session A slot 1 input clobbered"

    -- Session B: slot 0 = NaN frame, slot 1 = valid frame1; verify ERR_FP16_NAN survival + slot 0 untouched
    let nanFrame : Array (Surface UInt16) :=
      #[mkReluTestSurface fun ch r col => if ch == 3 && r == 2 && col == 5 then 0x7e00 else 0x3c00]
    let nanIn := surfacesToBytes nanFrame
    let shmB := overwriteSlice (overwriteSlice baseShm (0 * lay.slotStride + lay.inOffset) nanIn)
      (1 * lay.slotStride + lay.inOffset) in1
    let reqStreamB := encodeVaneRequest (.runSlot 20 0) ++ encodeVaneRequest (.runSlot 21 1)
    let wantRespB := encodeVaneResponse (.err 20 ERR_FP16_NAN) ++ encodeVaneResponse (.slotDone 21 1)
    let (sfB, outB, trB, _) ← runServerUnderMachine srv reqStreamB shmB simOpts1B none 20
    if outB.exitCode != 0#64 || outB.stdout != wantRespB || !outB.stderr.isEmpty then
      throw s!"session B failed: exit={outB.exitCode}, stdout={outB.stdout.length}B"
    if accelExecCount trB != 1 || aneOpenCount trB != 1 || aneCloseCount trB != 1 then
      throw s!"session B expected 1 exec + balanced open/close, got exec={accelExecCount trB}"
    if !checkAllSlotsClosed sfB then
      throw "session B leaked open ANE fd"
    -- Slot 0 output region must still hold canary 0x5a (untouched on ERR_FP16_NAN and on slot 1 run!)
    let slot0Orig := (shmB.drop (0 * lay.slotStride)).take lay.slotStride
    if readShmSlice sfB lay 0 0 lay.slotStride != some slot0Orig then
      throw "session B mutated slot 0 during ERR_FP16_NAN / slot 1 execution"
    if readShmSlice sfB lay 1 lay.outOffset lay.outBytes != some wantBytes1 then
      throw "session B slot 1 output mismatch"
  ))

  -- Test 7: ERR_FP16_NENORM survival & ERR_FP16_NAN priority over -0.0
  tasks := tasks.push (fun () => checkOk "vane-server: ERR_FP16_NENORM (-0.0) survival & ERR_FP16_NAN priority on reqNeNorm=true graph" (do
    let opts : CompileOnnxOpts := { target := .h17 }
    let srv ← compileOnnxToServerElf transposeOnnx opts
    if !srv.reqNeNorm then
      throw "expected Transpose graph to have reqNeNorm = true"
    let lay := srv.shmSlotLayout
    let d : Vane.Pe.TensorDims := { c := 2, h := 4, w := 4 }

    -- Slot 0: -0.0 only -> ERR_FP16_NENORM (2)
    let negZeroFrame : Array (Surface UInt16) :=
      #[mkTestSurface d fun ch r col => if ch == 0 && r == 1 && col == 2 then 0x8000 else 0x3c00]
    -- Slot 1: valid neNorm frame -> TAG_SLOT_DONE
    let goodFrame : Array (Surface UInt16) :=
      #[mkTestSurface d fun ch r col => neNormFp16Vals[(ch * 16 + r * 4 + col) % neNormFp16Vals.size]!]
    let wantGood ← evalOnnxBytes transposeOnnx opts goodFrame

    let shm0 := overwriteSlice
      (overwriteSlice (List.replicate lay.totalSize 0#8) (0 * lay.slotStride + lay.inOffset) (surfacesToBytes negZeroFrame))
      (1 * lay.slotStride + lay.inOffset) (surfacesToBytes goodFrame)
    let reqs := encodeVaneRequest (.runSlot 30 0) ++ encodeVaneRequest (.runSlot 31 1)
    let wantResp := encodeVaneResponse (.err 30 ERR_FP16_NENORM) ++ encodeVaneResponse (.slotDone 31 1)
    let (sf, out, tr, _) ← runServerUnderMachine srv reqs shm0 { target := .h17 } none 10
    if out.exitCode != 0#64 || out.stdout != wantResp || accelExecCount tr != 1 then
      throw s!"neNorm survival failed: exit={out.exitCode}, exec={accelExecCount tr}"
    if readShmSlice sf lay 1 lay.outOffset lay.outBytes != some (surfacesToBytes wantGood) then
      throw "neNorm survival slot 1 output mismatch"

    -- Priority check: reqNonNaN = true AND frame has -0.0 BEFORE NaN -> must return ERR_FP16_NAN (1)!
    if !srv.reqNonNaN then
      throw "expected Transpose graph to have reqNonNaN = true for NaN-over-(-0.0) priority check"
    let bothFrame : Array (Surface UInt16) :=
      #[mkTestSurface d fun ch r col =>
        if ch == 0 && r == 0 && col == 0 then 0x8000
        else if ch == 1 && r == 3 && col == 3 then 0x7e01
        else 0x3c00]
    let shmBoth := overwriteSlice (List.replicate lay.totalSize 0#8) (0 * lay.slotStride + lay.inOffset) (surfacesToBytes bothFrame)
    let (sfP, outP, trP, _) ← runServerUnderMachine srv (encodeVaneRequest (.runSlot 40 0)) shmBoth { target := .h17 }
    if outP.exitCode != 0#64 || outP.stdout != encodeVaneResponse (.err 40 ERR_FP16_NAN) || accelExecCount trP != 0 then
      throw s!"expected ERR_FP16_NAN priority over -0.0, got exit={outP.exitCode}, exec={accelExecCount trP}, open={aneOpenCount trP}"
    if !checkAllSlotsClosed sfP then
      throw "priority check leaked ANE fd"
  ))

  -- Test 8: 2-stage partitioned server (load 2 stages once, 2 execs/req, ping-pong slots) + resnet18 p2 load/EOF
  tasks := tasks.push (fun () => checkOk "vane-server: 2-stage partitioned graph ping-pong slot 0 & 1 + resnet18 p2 load/EOF" (do
    let twoStageOnnx := mkTwoStageOnnx
    let opts : CompileOnnxOpts := { target := .h17, partitionMode := .stages 2 }
    let srv ← compileOnnxToServerElf twoStageOnnx opts
    if !checkElf16KPageSafe srv.elfBytes then
      throw "2-stage server ELF failed checkElf16KPageSafe"
    let lay := srv.shmSlotLayout
    let d : Vane.Pe.TensorDims := { c := 4, h := 4, w := 4 }
    let frame0 : Array (Surface UInt16) := #[mkSurfacePattern d 1 neNormFp16Vals]
    let frame1 : Array (Surface UInt16) := #[mkSurfacePattern d 2 neNormFp16Vals]
    let want0 ← evalOnnxBytes twoStageOnnx opts frame0
    let want1 ← evalOnnxBytes twoStageOnnx opts frame1

    let shm := overwriteSlice
      (overwriteSlice (List.replicate lay.totalSize 0#8) (0 * lay.slotStride + lay.inOffset) (surfacesToBytes frame0))
      (1 * lay.slotStride + lay.inOffset) (surfacesToBytes frame1)
    let reqs := encodeVaneRequest (.runSlot 100 0) ++ encodeVaneRequest (.runSlot 101 1)
    let wantResp := encodeVaneResponse (.slotDone 100 0) ++ encodeVaneResponse (.slotDone 101 1)
    let (sf, out, tr, _) ← runServerUnderMachine srv reqs shm { target := .h17, fuel := 500000 }
    if out.exitCode != 0#64 || out.stdout != wantResp || !out.stderr.isEmpty then
      throw s!"2-stage server failed: exit={out.exitCode}, stdout={out.stdout.length}B"
    if aneOpenCount tr != 2 || aneLoadCount tr != 2 || aneCloseCount tr != 2 || accelExecCount tr != 4 then
      throw s!"2-stage trace mismatch: open={aneOpenCount tr}, load={aneLoadCount tr}, exec={accelExecCount tr}, close={aneCloseCount tr}"
    if !checkAllSlotsClosed sf then
      throw "2-stage server leaked open ANE fd"
    if readShmSlice sf lay 0 lay.outOffset lay.outBytes != some (surfacesToBytes want0) then
      throw "2-stage slot 0 output mismatch"
    if readShmSlice sf lay 1 lay.outOffset lay.outBytes != some (surfacesToBytes want1) then
      throw "2-stage slot 1 output mismatch"

    -- Also verify 2-stage partitioned resnet18_compact_fp16 loads 2 stages & closes cleanly on EOF
    let srvRes ← compileOnnxToServerElf resnetOnnx opts
    if !checkElf16KPageSafe srvRes.elfBytes then
      throw "2-stage resnet18 server ELF failed checkElf16KPageSafe"
    let (sfR, outR, trR, _) ← runServerUnderMachine srvRes [] (List.replicate srvRes.shmSlotLayout.totalSize 0#8) { target := .h17 }
    if outR.exitCode != 0#64 || !outR.stdout.isEmpty || aneOpenCount trR != 2 || aneLoadCount trR != 2 || aneCloseCount trR != 2 || !checkAllSlotsClosed sfR then
      throw s!"2-stage resnet18 load/EOF failed: exit={outR.exitCode}, open={aneOpenCount trR}, load={aneLoadCount trR}, close={aneCloseCount trR}"
  ))

  -- Test 9: Clean EOF, truncated header/payload framing, and deviceFault
  tasks := tasks.push (fun () => checkOk "vane-server: clean EOF (exit 0), truncated header/payload (exit 1), and deviceFault -ENODEV (exit 3)" (do
    let srv ← compileOnnxToServerElf reluOnnx { target := .h17 }
    let zeroShm := List.replicate srv.shmSlotLayout.totalSize 0#8

    -- Clean immediate EOF -> exit 0
    let (sfEof, outEof, trEof, _) ← runServerUnderMachine srv [] zeroShm { target := .h17 } none 5
    if outEof.exitCode != 0#64 || outEof.signal.isSome || !outEof.stdout.isEmpty || !outEof.stderr.isEmpty then
      throw s!"clean EOF failed: exit={outEof.exitCode}"
    if accelExecCount trEof != 0 || aneOpenCount trEof != 1 || aneCloseCount trEof != 1 || !checkAllSlotsClosed sfEof then
      throw s!"clean EOF trace mismatch: open={aneOpenCount trEof}, close={aneCloseCount trEof}, exec={accelExecCount trEof}"

    -- Truncated header (7 B) -> exit 1, 0 execs, 0 stdout
    let truncHdr := (encodeVaneRequest (.runSlot 1 0)).take 7
    let (sfTH, outTH, trTH, _) ← runServerUnderMachine srv truncHdr zeroShm { target := .h17, maxReadChunk := some 1, fuel := 500000 } none 5
    if outTH.exitCode != 1#64 || outTH.signal.isSome || !outTH.stdout.isEmpty || !outTH.stderr.isEmpty then
      throw s!"truncated header expected exit 1, got {outTH.exitCode}, stdout={outTH.stdout.length}B"
    if accelExecCount trTH != 0 || aneOpenCount trTH != 1 || aneCloseCount trTH != 1 || !checkAllSlotsClosed sfTH then
      throw "truncated header leaked fd or ran spurious exec"

    -- Truncated payload (18 B = 16 B TAG_RUN_SLOT header + 2 B partial shmSlotIdx) -> exit 1, 0 execs, 0 stdout
    let truncPay := (encodeVaneRequest (.runSlot 2 0)).take 18
    let (sfTP, outTP, trTP, _) ← runServerUnderMachine srv truncPay zeroShm { target := .h17, maxReadChunk := some 1, fuel := 500000 } none 5
    if outTP.exitCode != 1#64 || outTP.signal.isSome || !outTP.stdout.isEmpty || !outTP.stderr.isEmpty then
      throw s!"truncated payload expected exit 1, got {outTP.exitCode}, stdout={outTP.stdout.length}B"
    if accelExecCount trTP != 0 || aneOpenCount trTP != 1 || aneCloseCount trTP != 1 || !checkAllSlotsClosed sfTP then
      throw "truncated payload leaked fd or ran spurious exec"

    -- deviceFault = some 19 (-ENODEV) -> exit 3, 0 execs, 0 opens, 0 closes
    let (sfDF, outDF, trDF, _) ← runServerUnderMachine srv [] zeroShm { target := .h17 } (some 19#64) 0
    if outDF.exitCode != 3#64 || outDF.signal.isSome || !outDF.stdout.isEmpty || !outDF.stderr.isEmpty then
      throw s!"deviceFault expected exit 3, got {outDF.exitCode}"
    if accelExecCount trDF != 0 || aneOpenCount trDF != 0 || aneCloseCount trDF != 0 || !checkAllSlotsClosed sfDF then
      throw s!"deviceFault trace mismatch: open={aneOpenCount trDF}, close={aneCloseCount trDF}, exec={accelExecCount trDF}"
  ))

  -- Test 10: Negative 16 KiB ELF page-safety tamper tests (checkElf16KPageSafe must reject all 5)
  tasks := tasks.push (fun () => checkOk "vane-server: checkElf16KPageSafe rejects tampered 16 KiB ELF PHDRs" (do
    let srv ← compileOnnxToServerElf reluOnnx { target := .h17 }
    let baseElf := srv.elfBytes
    if !checkElf16KPageSafe baseElf then
      throw "baseline server ELF unexpectedly failed checkElf16KPageSafe"
    let patchU64 (elf : List (BitVec 8)) (off : Nat) (v : UInt64) : List (BitVec 8) :=
      overwriteSlice elf off (encodeU64LE v)
    -- 1) p_align < 0x4000 (4 KiB alignment)
    if checkElf16KPageSafe (patchU64 baseElf (64 + 48) 0x1000) then
      throw "checkElf16KPageSafe failed to reject p_align < 0x4000"
    -- 2) non-power-of-two p_align (0xc000 = 3 * 16 KiB, multiple of 16 KiB but not power of 2)
    if checkElf16KPageSafe (patchU64 baseElf (64 + 48) 0xc000) then
      throw "checkElf16KPageSafe failed to reject non-power-of-two p_align (0xc000)"
    -- 3) misaligned p_vaddr % 0x4000 != p_offset % 0x4000 (p_offset = 0x1000 while p_vaddr = 0x400000)
    if checkElf16KPageSafe (patchU64 baseElf (64 + 8) 0x1000) then
      throw "checkElf16KPageSafe failed to reject misaligned p_vaddr % 0x4000 != p_offset % 0x4000"
    -- 4) p_vaddr < MMAP_MIN_ADDR_16K (0x10000): set p_vaddr = 0x4000 (aligned with p_offset = 0)
    if checkElf16KPageSafe (patchU64 baseElf (64 + 16) 0x4000) then
      throw "checkElf16KPageSafe failed to reject p_vaddr < 0x10000"
    -- 5) overlapping 16 KiB PT_LOAD pages: set PHDR 1 p_vaddr = 0x400000 (same 16 KiB page as PHDR 0)
    if checkElf16KPageSafe (patchU64 baseElf (120 + 16) 0x400000) then
      throw "checkElf16KPageSafe failed to reject overlapping 16 KiB PT_LOAD pages"
  ))

  -- Test 11: 2-stage cross-stage skip-connection (Relu -> Add(x) -> Sigmoid -> Add(x)) cross-checked
  -- bit-exact against BOTH runUnifiedChainConcurrentOnnx (sim-hwx) AND evalOnnxBytes + 2-stage ERR_FP16_NAN survival
  tasks := tasks.push (fun () => checkOk "vane-server: 2-stage cross-stage skip-connection bit-exact vs sim-hwx & evalOnnxBytes + ERR_FP16_NAN survival" (do
    let skipOnnx := mkTwoStageSkipOnnx
    let opts : CompileOnnxOpts := { target := .h17, partitionMode := .stages 2 }
    let chain ← Vane.Frontend.Lower.compileOnnxBytes skipOnnx opts
    if chain.stageHwx.size != 2 then
      throw s!"expected 2-stage partitioned skip-connection chain, got {chain.stageHwx.size} stages"
    match chain.kind with
    | .dag vc =>
      match vc.part.stages[1]? with
      | none => throw "expected stage 1 in 2-stage skip-connection chain"
      | some st1 =>
        if st1.inputRefs.size < 2 then
          throw s!"expected cross-stage skip into stage 1 (≥ 2 inputRefs), got {st1.inputRefs.size}"
    | .spatialTile _ => throw "expected .dag chain for 2-stage skip-connection test"
    let stepTraces ← buildConcurrentTraces "server-skip-p2" chain
    let srv ← compileOnnxToServerElf skipOnnx opts
    if !checkElf16KPageSafe srv.elfBytes then
      throw "2-stage skip-connection server ELF failed checkElf16KPageSafe"
    let lay := srv.shmSlotLayout
    let d : Vane.Pe.TensorDims := { c := 4, h := 4, w := 4 }
    let frame0 : Array (Surface UInt16) := #[mkSurfacePattern d 3 neNormFp16Vals]
    let frame1 : Array (Surface UInt16) := #[mkSurfacePattern d 7 neNormFp16Vals]
    let sim0 ← runUnifiedChainConcurrentOnnx chain frame0 stepTraces
    let sim1 ← runUnifiedChainConcurrentOnnx chain frame1 stepTraces
    let eval0 ← evalOnnxBytes skipOnnx opts frame0
    let eval1 ← evalOnnxBytes skipOnnx opts frame1
    let simBytes0 := surfacesToBytes sim0
    let simBytes1 := surfacesToBytes sim1
    let evalBytes0 := surfacesToBytes eval0
    let evalBytes1 := surfacesToBytes eval1
    if simBytes0 != evalBytes0 || simBytes1 != evalBytes1 then
      throw "2-stage skip-connection sim-hwx vs evalOnnxBytes reference mismatch"

    -- Session 1: ping-pong slot 0 & slot 1 bit-exact against both sim-hwx and evalOnnxBytes
    let baseShm := List.replicate lay.totalSize 0x5a#8
    let shm1 := overwriteSlice
      (overwriteSlice baseShm (0 * lay.slotStride + lay.inOffset) (surfacesToBytes frame0))
      (1 * lay.slotStride + lay.inOffset) (surfacesToBytes frame1)
    let reqs1 := encodeVaneRequest (.runSlot 200 0) ++ encodeVaneRequest (.runSlot 201 1)
    let wantResp1 := encodeVaneResponse (.slotDone 200 0) ++ encodeVaneResponse (.slotDone 201 1)
    let (sf1, out1, tr1, _) ← runServerUnderMachine srv reqs1 shm1 { target := .h17, fuel := 750000 }
    if out1.exitCode != 0#64 || out1.signal.isSome || out1.stdout != wantResp1 || !out1.stderr.isEmpty then
      throw s!"2-stage skip session 1 failed: exit={out1.exitCode}, stdout={out1.stdout.length}B"
    if aneOpenCount tr1 != 2 || aneLoadCount tr1 != 2 || aneCloseCount tr1 != 2 || accelExecCount tr1 != 4 then
      throw s!"2-stage skip session 1 trace mismatch: open={aneOpenCount tr1}, load={aneLoadCount tr1}, exec={accelExecCount tr1}, close={aneCloseCount tr1}"
    if !checkAllSlotsClosed sf1 then
      throw "2-stage skip session 1 leaked ANE fd"
    if readShmSlice sf1 lay 0 lay.outOffset lay.outBytes != some simBytes0 ||
       readShmSlice sf1 lay 0 lay.outOffset lay.outBytes != some evalBytes0 then
      throw "2-stage skip slot 0 output mismatch vs sim-hwx / evalOnnxBytes"
    if readShmSlice sf1 lay 1 lay.outOffset lay.outBytes != some simBytes1 ||
       readShmSlice sf1 lay 1 lay.outOffset lay.outBytes != some evalBytes1 then
      throw "2-stage skip slot 1 output mismatch vs sim-hwx / evalOnnxBytes"

    -- Session 2: 2-stage ERR_FP16_NAN rejection on slot 0 (0 execs, slot 0 untouched) + survival on slot 1 (2 execs)
    let nanFrame : Array (Surface UInt16) :=
      #[mkTestSurface d fun ch r col => if ch == 2 && r == 1 && col == 3 then 0x7e00 else 0x3c00]
    let shm2 := overwriteSlice
      (overwriteSlice baseShm (0 * lay.slotStride + lay.inOffset) (surfacesToBytes nanFrame))
      (1 * lay.slotStride + lay.inOffset) (surfacesToBytes frame1)
    let reqs2 := encodeVaneRequest (.runSlot 210 0) ++ encodeVaneRequest (.runSlot 211 1)
    let wantResp2 := encodeVaneResponse (.err 210 ERR_FP16_NAN) ++ encodeVaneResponse (.slotDone 211 1)
    let (sf2, out2, tr2, _) ← runServerUnderMachine srv reqs2 shm2 { target := .h17, fuel := 750000 }
    if out2.exitCode != 0#64 || out2.signal.isSome || out2.stdout != wantResp2 || !out2.stderr.isEmpty then
      throw s!"2-stage skip ERR_FP16_NAN survival failed: exit={out2.exitCode}, stdout={out2.stdout.length}B"
    if aneOpenCount tr2 != 2 || aneLoadCount tr2 != 2 || aneCloseCount tr2 != 2 || accelExecCount tr2 != 2 then
      throw s!"2-stage skip ERR_FP16_NAN trace mismatch: open={aneOpenCount tr2}, load={aneLoadCount tr2}, exec={accelExecCount tr2}, close={aneCloseCount tr2}"
    if !checkAllSlotsClosed sf2 then
      throw "2-stage skip ERR_FP16_NAN survival leaked ANE fd"
    if readShmSlice sf2 lay 0 0 lay.slotStride != some ((shm2.drop 0).take lay.slotStride) then
      throw "2-stage skip ERR_FP16_NAN mutated SHM slot 0"
    if readShmSlice sf2 lay 1 lay.outOffset lay.outBytes != some simBytes1 ||
       readShmSlice sf2 lay 1 lay.outOffset lay.outBytes != some evalBytes1 then
      throw "2-stage skip surviving slot 1 output mismatch vs sim-hwx / evalOnnxBytes"
  ))

  -- Test 12: Spatial-tile 2x2 server ELF simulation (relu_fp16 single-program + conv3x3 multi-program)
  -- cross-checked bit-exact against evalOnnxBytes & runUnifiedChainConcurrentOnnx + ERR_FP16_NAN/BAD_SLOT/BAD_TAG + EOF/trunc/fault
  tasks := tasks.push (fun () => checkOk "vane-server: spatial-tile 2x2 (relu_fp16 & conv3x3) ping-pong bit-exact vs evalOnnxBytes + ERR_FP16_NAN/EOF/trunc/fault" (do
    let optsSp : CompileOnnxOpts := { target := .h17, spatialTileMode := .grid { gridH := 2, gridW := 2 } }

    -- Part A: relu_fp16 2x2 (1 deduplicated tile program, 4 tile executions per frame)
    let vseRelu ← compileOnnxToVerifiedServerElf reluOnnx optsSp
    let srvRelu ← compileOnnxToServerElf reluOnnx optsSp
    if !checkElf16KPageSafe srvRelu.elfBytes then
      throw "spatial-tile relu_fp16 failed checkElf16KPageSafe"
    if vseRelu.inputs.size != 1 || vseRelu.outputs.size != 1 ||
       vseRelu.inBytes != srvRelu.shmSlotLayout.inBytes ||
       vseRelu.outBytes != srvRelu.shmSlotLayout.outBytes then
      throw s!"spatial-tile relu_fp16 VerifiedServerElf metadata mismatch: in={vseRelu.inputs.toList}, out={vseRelu.outputs.toList}"
    let layR := srvRelu.shmSlotLayout
    let valsA : Array UInt16 := #[0x3c00, 0xbc00, 0x8000, 0x0000, 0x4000, 0xc200, 0x7c00, 0xfc00, 0x0001, 0x8001, 0x4500, 0xc500]
    let valsB : Array UInt16 := #[0xc400, 0x4400, 0x3800, 0xb800, 0x0400, 0x8400, 0x7bff, 0xfbff, 0x0000, 0x3c00, 0x4200, 0xbc00]
    let frameR0 : Array (Surface UInt16) := #[mkReluTestSurface fun ch r col => valsA[(ch * 16 + r * 4 + col) % valsA.size]!]
    let frameR1 : Array (Surface UInt16) := #[mkReluTestSurface fun ch r col => valsB[(ch * 16 + r * 4 + col) % valsB.size]!]
    let wantR0 ← evalOnnxBytes reluOnnx optsSp frameR0
    let wantR1 ← evalOnnxBytes reluOnnx optsSp frameR1
    let chainR ← Vane.Frontend.Lower.compileOnnxBytes reluOnnx optsSp
    let tracesR ← buildConcurrentTraces "server-spatial-relu" chainR
    let simR0 ← runUnifiedChainConcurrentOnnx chainR frameR0 tracesR
    if surfacesToBytes simR0 != surfacesToBytes wantR0 then
      throw "spatial-tile relu_fp16 sim-hwx vs evalOnnxBytes mismatch"
    let baseShmR := List.replicate layR.totalSize 0x5a#8
    let shmR := overwriteSlice (overwriteSlice baseShmR (0 * layR.slotStride + layR.inOffset) (surfacesToBytes frameR0))
      (1 * layR.slotStride + layR.inOffset) (surfacesToBytes frameR1)
    let reqsR :=
      encodeVaneRequest (.runSlot 300 0) ++
      encodeVaneRequest (.badTag { tag := 77, flags := 0, reqId := 301 }) ++
      encodeVaneRequest (.runSlot 302 2) ++
      encodeVaneRequest (.runSlot 303 1)
    let wantRespR :=
      encodeVaneResponse (.slotDone 300 0) ++
      encodeVaneResponse (.err 301 ERR_BAD_TAG) ++
      encodeVaneResponse (.err 302 ERR_BAD_SLOT) ++
      encodeVaneResponse (.slotDone 303 1)
    let (sfR, outR, trR, _) ← runServerUnderMachine srvRelu reqsR shmR { target := .h17, maxReadChunk := some 1, maxWriteChunk := some 1, fuel := 1500000 } none 30
    if outR.exitCode != 0#64 || outR.signal.isSome || outR.stdout != wantRespR || !outR.stderr.isEmpty then
      throw s!"spatial-tile relu_fp16 session failed: exit={outR.exitCode}, stdout={outR.stdout.length}B"
    if aneOpenCount trR != 1 || aneLoadCount trR != 1 || aneCloseCount trR != 1 || accelExecCount trR != 8 then
      throw s!"spatial-tile relu_fp16 trace mismatch: open={aneOpenCount trR}, load={aneLoadCount trR}, exec={accelExecCount trR}, close={aneCloseCount trR}"
    if !checkAllSlotsClosed sfR then
      throw "spatial-tile relu_fp16 leaked open ANE fd"
    if readShmSlice sfR layR 0 layR.outOffset layR.outBytes != some (surfacesToBytes wantR0) then
      throw "spatial-tile relu_fp16 slot 0 output mismatch"
    if readShmSlice sfR layR 1 layR.outOffset layR.outBytes != some (surfacesToBytes wantR1) then
      throw "spatial-tile relu_fp16 slot 1 output mismatch"

    -- Part B: ERR_FP16_NAN rejection + survival + truncated header (exit 1) + deviceFault (exit 3)
    let nanFrameR : Array (Surface UInt16) :=
      #[mkReluTestSurface fun ch r col => if ch == 1 && r == 3 && col == 4 then 0x7e00 else 0x3c00]
    let shmNan := overwriteSlice (overwriteSlice baseShmR (0 * layR.slotStride + layR.inOffset) (surfacesToBytes nanFrameR))
      (1 * layR.slotStride + layR.inOffset) (surfacesToBytes frameR1)
    let reqsNan := encodeVaneRequest (.runSlot 310 0) ++ encodeVaneRequest (.runSlot 311 1)
    let wantRespNan := encodeVaneResponse (.err 310 ERR_FP16_NAN) ++ encodeVaneResponse (.slotDone 311 1)
    let (sfN, outN, trN, _) ← runServerUnderMachine srvRelu reqsNan shmNan { target := .h17, fuel := 1500000 }
    if outN.exitCode != 0#64 || outN.stdout != wantRespNan || accelExecCount trN != 4 || !checkAllSlotsClosed sfN then
      throw s!"spatial-tile ERR_FP16_NAN survival failed: exit={outN.exitCode}, exec={accelExecCount trN}"
    if readShmSlice sfN layR 0 0 layR.slotStride != some ((shmNan.drop 0).take layR.slotStride) then
      throw "spatial-tile ERR_FP16_NAN mutated slot 0"
    let (sfTr, outTr, trTr, _) ← runServerUnderMachine srvRelu ((encodeVaneRequest (.runSlot 320 0)).take 9) baseShmR { target := .h17 }
    if outTr.exitCode != 1#64 || !outTr.stdout.isEmpty || accelExecCount trTr != 0 || !checkAllSlotsClosed sfTr then
      throw s!"spatial-tile truncated header failed: exit={outTr.exitCode}, exec={accelExecCount trTr}"
    let (sfDf, outDf, trDf, _) ← runServerUnderMachine srvRelu [] baseShmR { target := .h17 } (some 19#64) 0
    if outDf.exitCode != 3#64 || !outDf.stdout.isEmpty || aneOpenCount trDf != 0 || accelExecCount trDf != 0 || !checkAllSlotsClosed sfDf then
      throw s!"spatial-tile deviceFault failed: exit={outDf.exitCode}, open={aneOpenCount trDf}"

    -- Part C: multi-program Conv2D 3x3 (pads=[1,1,1,1]) 2x2 spatial-tile with halo crop/stitch
    let conv3x3Onnx := mkConv3x3SpatialOnnx
    let chainC ← Vane.Frontend.Lower.compileOnnxBytes conv3x3Onnx optsSp
    if chainC.stageHwx.size < 2 then
      throw s!"expected multi-program spatial-tile conv3x3 (>=2 programs), got {chainC.stageHwx.size}"
    let srvC ← compileOnnxToServerElf conv3x3Onnx optsSp
    if !checkElf16KPageSafe srvC.elfBytes then
      throw "spatial-tile conv3x3 failed checkElf16KPageSafe"
    let layC := srvC.shmSlotLayout
    let dC : Vane.Pe.TensorDims := { c := 4, h := 7, w := 8 }
    let frameC0 : Array (Surface UInt16) := #[mkSurfacePattern dC 5 neNormFp16Vals]
    let frameC1 : Array (Surface UInt16) := #[mkSurfacePattern dC 9 neNormFp16Vals]
    let wantC0 ← evalOnnxBytes conv3x3Onnx optsSp frameC0
    let wantC1 ← evalOnnxBytes conv3x3Onnx optsSp frameC1
    let shmC := overwriteSlice
      (overwriteSlice (List.replicate layC.totalSize 0x33#8) (0 * layC.slotStride + layC.inOffset) (surfacesToBytes frameC0))
      (1 * layC.slotStride + layC.inOffset) (surfacesToBytes frameC1)
    let reqsC := encodeVaneRequest (.runSlot 400 0) ++ encodeVaneRequest (.runSlot 401 1)
    let wantRespC := encodeVaneResponse (.slotDone 400 0) ++ encodeVaneResponse (.slotDone 401 1)
    let (sfC, outC, trC, _) ← runServerUnderMachine srvC reqsC shmC { target := .h17, fuel := 2000000 }
    if outC.exitCode != 0#64 || outC.signal.isSome || outC.stdout != wantRespC || !outC.stderr.isEmpty then
      throw s!"spatial-tile conv3x3 session failed: exit={outC.exitCode}, stdout={outC.stdout.length}B"
    if aneOpenCount trC != chainC.stageHwx.size || aneLoadCount trC != chainC.stageHwx.size ||
       aneCloseCount trC != chainC.stageHwx.size || accelExecCount trC != 8 || !checkAllSlotsClosed sfC then
      throw s!"spatial-tile conv3x3 trace mismatch: open={aneOpenCount trC}, load={aneLoadCount trC}, exec={accelExecCount trC}, close={aneCloseCount trC}"
    if readShmSlice sfC layC 0 layC.outOffset layC.outBytes != some (surfacesToBytes wantC0) then
      throw "spatial-tile conv3x3 slot 0 output mismatch vs evalOnnxBytes"
    if readShmSlice sfC layC 1 layC.outOffset layC.outBytes != some (surfacesToBytes wantC1) then
      throw "spatial-tile conv3x3 slot 1 output mismatch vs evalOnnxBytes"
  ))

  runTasks parallel tasks

end ServerEmitTests
