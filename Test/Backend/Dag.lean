module

public import Test.Harness
import Vane.Backend.ValidateDag
import Vane.Backend.SyncAndEmit

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Program
open Vane.Pe
open Vane.Lut
open Vane.Conv
open Vane.Tiling
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidateDag
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine

/-!
# Target 3 Tests — Multi-Task PE + NE Act DAG Verified Translation Validation
-/

namespace BackendDagTests

/-- Edge-value fp16 palette covering ±0, ±subnormals, normals, ±Inf, and ±NaN payloads. -/
private def dagEdgePalette : Array UInt16 := #[
  0x0000, 0x8000, 0x0001, 0x8001, 0x0002, 0x8002, 0x03ff, 0x83ff,
  0x0400, 0x8400, 0x3400, 0xb400, 0x3800, 0xb800, 0x3c00, 0xbc00,
  0x3e00, 0xbe00, 0x4000, 0xc000, 0x4200, 0xc200, 0x4600, 0xc600,
  0x5640, 0xd640, 0x7bff, 0xfbff, 0x7c00, 0xfc00, 0x7c01, 0xfc01,
  0x7e00, 0xfe00, 0x7fff, 0xffff
]

private def mkU16Tensor (d : TensorDims) (seed : Nat) : Tensor UInt16 d :=
  fun ch r col =>
    let idx := (ch.val * 37 + r.val * 13 + col.val * 5 + seed) % dagEdgePalette.size
    dagEdgePalette.getD idx 0x3c00

private def mkDagInputs (aneIn : AneProgram) (h : MultiDagAneProgram aneIn) (seed : Nat) :
    MultiDagAneInputs aneIn h :=
  fun i => mkU16Tensor (multiDagAneDesc aneIn h).runtimeInputs[i].dims (seed + i.val * 11)

private def expectedDagBytes (aneIn : AneProgram) (h : MultiDagAneProgram aneIn)
    (hOut : 0 < (multiDagAneOuts aneIn h).size)
    (xs : MultiDagAneInputs aneIn h) : ByteArray :=
  let oi : Fin (multiDagAneOuts aneIn h).size := ⟨0, hOut⟩
  let d := (multiDagAneOuts aneIn h)[oi].dims
  let surf : Machine.Surface UInt16 := Array.ofFn (n := surfSpan d / 2) fun i =>
    let b := 2 * i.val
    let ch := b / surfPlane d
    let r := b % surfPlane d / surfRow d
    let xb := b % surfPlane d % surfRow d
    if hc : ch < d.c ∧ r < d.h ∧ xb / 2 < d.w then
      some (multiDagAneSem aneIn h xs oi ⟨ch, hc.1⟩ ⟨r, hc.2.1⟩ ⟨xb / 2, hc.2.2⟩)
    else
      none
  bytesOfSurface surf

private def mkTy (d : TensorDims) : TensorType :=
  { shape := #[1, d.c, d.h, d.w], dtype := .fp16 }

/-- Compile `aneIn` through `compileAneProgram`, assert `total == nodes.size`, and cross-check
    `Machine.runBytes` bit-for-bit against `multiDagAneSem`. -/
private def checkDagEndToEnd (label : String) (aneIn : AneProgram) (seed : Nat)
    (stripMode : StripMode := .off) : Except String CompiledMachineProgram := do
  let (_, cm) ← compileAneProgram aneIn stripMode true
  if cm.verifySummary.total != aneIn.graph.nodes.size then
    throw s!"{label}: expected total={aneIn.graph.nodes.size}, got {cm.verifySummary.total}"
  if h : MultiDagAneProgram aneIn then
    if hOut : (multiDagAneOuts aneIn h).size = 1 then
      let xs := mkDagInputs aneIn h seed
      let inBytes := (multiDagAneHwxInputSurfaces aneIn h xs).map bytesOfSurface
      let outBytesArr ← Machine.runBytes cm.hwx inBytes
      if outBytesArr.size != 1 then
        throw s!"{label}: expected 1 output surface, got {outBytesArr.size}"
      let want := expectedDagBytes aneIn h (by omega) xs
      if outBytesArr[0]! != want then
        throw s!"{label}: Machine.runBytes output differs from multiDagAneSem (got {outBytesArr[0]!.size}B, want {want.size}B)"
      pure cm
    else
      throw s!"{label}: expected 1 output in MultiDagAneProgram, got {(multiDagAneOuts aneIn h).size}"
  else
    throw s!"{label}: input aneIn does not satisfy MultiDagAneProgram"

/-- Find the file byte offset of the payload word for `byteAddr` in task `taskIdx`. -/
private def findRegFileOffsetAt (hwx : ByteArray) (info : HwxInfo) (taskIdx regAddr : Nat) :
    Except String Nat := do
  let text ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
  let tasks ← decodeTaskStream info.target text
  let some t := tasks[taskIdx]? | throw s!"missing task {taskIdx}"
  let some w := t.writes.find? (·.byteAddr == regAddr)
    | throw s!"task {taskIdx}: register {toHex regAddr} not found"
  pure (info.textSection.offset.toNat + w.payloadOffset)

/-- Rebuild a decoded `DecodedTask` into a `TaskDesc` preserving BAR records and LUT relocations. -/
private def rebuildTaskDesc (t : DecodedTask) (totalTasks : Nat) : Except String TaskDesc := do
  let ene ← decodeFieldChecked taskHeader8MultiLayout t.header[8]! "ene"
  let mut plain : Array RegWrite := #[]
  let mut bars : Array BarRegWrite := #[]
  let mut kRelocs : Array TaskReloc := #[]
  let mut i := 0
  while i < t.writes.size do
    let w := t.writes[i]!
    match w.barSlot with
    | none =>
      plain := plain.push { byteAddr := w.byteAddr, value := w.value }
      i := i + 1
    | some slot =>
      if i + 1 < t.writes.size && t.writes[i + 1]!.barSlot == some slot &&
          t.writes[i + 1]!.byteAddr == w.byteAddr + 4 then
        let bIdx := bars.size
        bars := bars.push { baseByteAddr := w.byteAddr, barSlot := slot, values := #[w.value, t.writes[i + 1]!.value] }
        if w.byteAddr == regKernelBaseLo || w.byteAddr == regLutBaseLo then
          kRelocs := kRelocs.push { barRecIndex := bIdx, payloadWordIndex := 0 }
        i := i + 2
      else
        bars := bars.push { baseByteAddr := w.byteAddr, barSlot := slot, values := #[w.value] }
        i := i + 1
  pure {
    taskId := t.taskIndex
    logNE := 0
    eneOverride := some ene.toNat
    header4Override := some (t.header.getD 4 taskHeaderWord4Const)
    isFirst := t.taskIndex == 0
    isLast := t.taskIndex + 1 == totalTasks
    liveL2Mask := t.header[7]!
    plainWrites := plain
    barWrites := bars
    kernelRelocs := kRelocs
  }

/-- Assert `validateMultiDagHwx ... true` fails with an error containing `wantSubstr`. -/
private def expectRejectedWith (label wantSubstr : String)
    (prog : AneProgram) (hwx : ByteArray) (info : HwxInfo) : Except String Unit :=
  match validateMultiDagHwx prog hwx info true with
  | .ok () => throw s!"{label}: expected rejection containing '{wantSubstr}', but got .ok ()"
  | .error msg =>
    if (msg.splitOn wantSubstr).length <= 1 then
      throw s!"{label}: expected error containing '{wantSubstr}', got '{msg}'"
    else
      pure ()

private def containsSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

/-- Assert `Machine.runProgram` fails with an error containing `wantSubstr`. -/
private def expectRunProgRejectedWith (label wantSubstr : String)
    (hwx : ByteArray) (info : HwxInfo) (inSurfs : Array (Machine.Surface UInt16)) :
    Except String Unit :=
  match Machine.runProgram hwx info inSurfs with
  | .ok _ => throw s!"{label}: expected Machine.runProgram rejection containing '{wantSubstr}', but got .ok"
  | .error msg =>
    if !containsSubstr msg wantSubstr then
      throw s!"{label}: expected Machine.runProgram error containing '{wantSubstr}', got '{msg}'"
    else
      pure ()

/-- Assert `Machine.runBytes` fails (optionally requiring `wantSubstr` when non-empty). -/
private def expectRunBytesRejected (label : String) (hwx : ByteArray)
    (inBytes : Array ByteArray) (wantSubstr : String := "") : Except String Unit :=
  match Machine.runBytes hwx inBytes with
  | .ok _ => throw s!"{label}: expected Machine.runBytes rejection, but got .ok"
  | .error msg =>
    if !wantSubstr.isEmpty && !containsSubstr msg wantSubstr then
      throw s!"{label}: expected Machine.runBytes error containing '{wantSubstr}', got '{msg}'"
    else
      pure ()

/-- Decode `resCfg.direct` for task `taskIdx` in a compiled HWX. -/
private def decodeResDirectAt (cm : CompiledMachineProgram) (taskIdx : Nat) : Except String UInt32 := do
  let text ← readSlice cm.hwx cm.info.textSection.offset.toNat cm.info.textSection.size.toNat
  let tasks ← decodeTaskStream cm.info.target text
  let some t := tasks[taskIdx]? | throw s!"missing task {taskIdx}"
  let cfgWord ← Machine.reg t.writes regResCfg "resCfg"
  decodeFieldChecked resCfgMultiLayout cfgWord "direct"

/-- Check how many tasks read/write L2 vs BAR 3 scratch in a compiled HWX. -/
private def countStorageDomains (cm : CompiledMachineProgram) :
    Except String (Array Nat × Array Nat) := do
  let text ← readSlice cm.hwx cm.info.textSection.offset.toNat cm.info.textSection.size.toNat
  let tasks ← decodeTaskStream cm.info.target text
  let mut l2ResBases : Array Nat := #[]
  let mut scratchResBases : Array Nat := #[]
  for t in tasks do
    let ws := t.writes
    let (c, h, w) ← Machine.decodeDims ws
    let dst ← Machine.decodeResMemPort cm.info ws c h w "res"
    match dst.target with
    | .l2 => l2ResBases := l2ResBases.push dst.port.base
    | .scratch _ => scratchResBases := scratchResBases.push dst.port.base
    | _ => pure ()
  pure (l2ResBases, scratchResBases)

public def runBackendDagTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- 1. Positive: PE->PE, PE->NE Act (LUT at taskId > 0), NE Act->PE chains across H16 & H17
  tasks := tasks.push (fun () => checkOk "v2-dag positive: PE->PE, PE->NE Act (LUT at taskId>0), NE Act->PE chains on H16 & H17" (do
    let d : TensorDims := { c := 4, h := 6, w := 11 }
    let ty := mkTy d
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      -- 1a. PE -> PE -> PE chain (`abs -> square -> chain`)
      let peChainProg : AneProgram := {
        graph := {
          target := tgt
          inputs := #[(0, "x", ty)]
          nodes := #[
            { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
            { name := "n1", op := .pe (.unary .square) none, inputs := #[1], outputs := #[(2, ty)] },
            { name := "n2", op := .pe (.unary (.chain (some 0x3800) (some 0x3c00) (some 0x4000))) none,
              inputs := #[2], outputs := #[(3, ty)] }
          ]
          outputs := #[3]
        }
      }
      checks := checks.push fun () => do let _ ← checkDagEndToEnd s!"{tgt.name}/pe-pe-pe" peChainProg 3; pure ()

      -- 1b. PE -> NE Act LUT at taskId = 1 -> PE -> NE Act LUT at taskId = 3
      let mixedProg : AneProgram := {
        graph := {
          target := tgt
          inputs := #[(0, "x", ty)]
          nodes := #[
            { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
            { name := "n1", op := .neAct (.act (.lut .relu6)) none 0, inputs := #[1], outputs := #[(2, ty)] },
            { name := "n2", op := .pe (.unary (.chain none (some 0xc000) none)) none, inputs := #[2], outputs := #[(3, ty)] },
            { name := "n3", op := .neAct (.act (.lut .sign)) none 0, inputs := #[3], outputs := #[(4, ty)] }
          ]
          outputs := #[4]
        }
      }
      checks := checks.push fun () => do let _ ← checkDagEndToEnd s!"{tgt.name}/pe-lut-pe-lut" mixedProg 7; pure ()

      -- 1c. NE Act (relu) -> NE Act (clip) -> PE (square) -> NE Act (copy)
      let neFirstProg : AneProgram := {
        graph := {
          target := tgt
          inputs := #[(0, "x", ty)]
          nodes := #[
            { name := "n0", op := .neAct (.act .relu) none 0, inputs := #[0], outputs := #[(1, ty)] },
            { name := "n1", op := .neAct (.act (.lut (.clip (-1.5) 2.5))) none 0, inputs := #[1], outputs := #[(2, ty)] },
            { name := "n2", op := .pe (.unary .square) none, inputs := #[2], outputs := #[(3, ty)] },
            { name := "n3", op := .neAct (.act .copy) none 0, inputs := #[3], outputs := #[(4, ty)] }
          ]
          outputs := #[4]
        }
      }
      checks := checks.push fun () => do let _ ← checkDagEndToEnd s!"{tgt.name}/ne-lut-pe-copy" neFirstProg 13; pure ()
    runChecks parallel checks
  ))

  -- 2. Positive: Diamond / residual fan-out, 2 & 3 input broadcast DAGs, rev=true, self-edge mul(h, h)
  tasks := tasks.push (fun () => checkOk "v2-dag positive: diamond residual, 2 & 3-input broadcast (rev=true), self-edge mul(h,h) on H16 & H17" (do
    let d : TensorDims := { c := 4, h := 5, w := 9 }
    let ty := mkTy d
    let dBcastC : TensorDims := { c := 4, h := 1, w := 1 }
    let dBcastW : TensorDims := { c := 1, h := 1, w := 9 }
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      -- 2a. Residual diamond: x -> abs -> relu6 -> add(x, _) -> mul(h, h) (self-edge!)
      let diamondProg : AneProgram := {
        graph := {
          target := tgt
          inputs := #[(0, "x", ty)]
          nodes := #[
            { name := "abs", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
            { name := "relu6", op := .neAct (.act (.lut .relu6)) none 0, inputs := #[1], outputs := #[(2, ty)] },
            { name := "res_add", op := .pe (.binary .add false) none, inputs := #[0, 2], outputs := #[(3, ty)] },
            { name := "self_mul", op := .pe (.binary .mul false) none, inputs := #[3, 3], outputs := #[(4, ty)] }
          ]
          outputs := #[4]
        }
      }
      checks := checks.push fun () => do let _ ← checkDagEndToEnd s!"{tgt.name}/diamond-self-mul" diamondProg 5; pure ()

      -- 2b. 3-input broadcast DAG with rev=true sub & max
      let threeInProg : AneProgram := {
        graph := {
          target := tgt
          inputs := #[(0, "x", ty), (1, "b", mkTy dBcastC), (2, "s", mkTy dBcastW)]
          nodes := #[
            { name := "sub_rev", op := .pe (.binary .sub true) none, inputs := #[0, 1], outputs := #[(3, ty)] },
            { name := "thresh", op := .neAct (.act (.lut (.thresholdedRelu 0.5))) none 0, inputs := #[3], outputs := #[(4, ty)] },
            { name := "mul_s", op := .pe (.binary .mul false) none, inputs := #[4, 2], outputs := #[(5, ty)] },
            { name := "max_x", op := .pe (.binary .max false) none, inputs := #[5, 0], outputs := #[(6, ty)] }
          ]
          outputs := #[6]
        }
      }
      checks := checks.push fun () => do let _ ← checkDagEndToEnd s!"{tgt.name}/3in-bcast-rev" threeInProg 17; pure ()

      -- 2c. 2-input fan-out DAG reading same input in both branches + clampMin/clampMax
      let twoBranchProg : AneProgram := {
        graph := {
          target := tgt
          inputs := #[(0, "x", ty), (1, "y", ty)]
          nodes := #[
            { name := "a", op := .neAct (.act (.lut (.clampMax (-0.5)))) none 0, inputs := #[0], outputs := #[(2, ty)] },
            { name := "b", op := .neAct (.act (.lut (.clampMin 1.5))) none 0, inputs := #[1], outputs := #[(3, ty)] },
            { name := "c", op := .pe (.binary .min true) none, inputs := #[2, 3], outputs := #[(4, ty)] },
            { name := "d", op := .neAct (.act (.lut (.threshold 0.0))) none 0, inputs := #[4], outputs := #[(5, ty)] }
          ]
          outputs := #[5]
        }
      }
      checks := checks.push fun () => do let _ ← checkDagEndToEnd s!"{tgt.name}/2in-two-branch" twoBranchProg 23; pure ()

      -- 2d. Read-read sharing on BOTH an input surface `add(x, x)` and an L2-resident intermediate `add(v, v)`
      let selfShareProg : AneProgram := {
        graph := {
          target := tgt
          inputs := #[(0, "x", ty)]
          nodes := #[
            { name := "in_self_add", op := .pe (.binary .add false) none, inputs := #[0, 0], outputs := #[(1, ty)] },
            { name := "l2_self_add", op := .pe (.binary .add false) none, inputs := #[1, 1], outputs := #[(2, ty)] }
          ]
          outputs := #[2]
        }
        defaultPlacement := .l2
      }
      checks := checks.push fun () => do
        let cm ← checkDagEndToEnd s!"{tgt.name}/self-add-in-and-l2" selfShareProg 37
        let (l2Bases, _) ← countStorageDomains cm
        if l2Bases.size != 1 then
          throw s!"{tgt.name}/self-add-in-and-l2: expected 1 L2 intermediate, got {l2Bases.size}"

      -- 2e. Boundary shapes (`C = 1`, `H = 1`) and multi-task `neAct .copy` at `taskId > 0` (`.neView`)
      for (tag, bd) in #[
        ("1x1x16", ({ c := 1, h := 1, w := 16 } : TensorDims)),
        ("1x4x11", ({ c := 1, h := 4, w := 11 } : TensorDims)),
        ("4x1x11", ({ c := 4, h := 1, w := 11 } : TensorDims))
      ] do
        let bty := mkTy bd
        let boundaryCopyProg : AneProgram := {
          graph := {
            target := tgt
            inputs := #[(0, "x", bty)]
            nodes := #[
              { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, bty)] },
              { name := "n1", op := .neAct (.act .copy) none 0, inputs := #[1], outputs := #[(2, bty)] }
            ]
            outputs := #[2]
          }
          defaultPlacement := .l2
        }
        checks := checks.push fun () => do
          let cm ← checkDagEndToEnd s!"{tgt.name}/boundary-copy-{tag}" boundaryCopyProg 41
          let text ← readSlice cm.hwx cm.info.textSection.offset.toNat cm.info.textSection.size.toNat
          let decTasks ← decodeTaskStream cm.info.target text
          let cls1 := Vane.Verify.classifyTask decTasks[1]!
          if cls1 != .neView && cls1 != .neAct then
            throw s!"{tgt.name}/boundary-copy-{tag}: expected .neView/.neAct at task 1, got {repr cls1}"
    runChecks parallel checks
  ))

  -- 3. Positive: Forced L2, forced BAR 3 scratch, mixed L2+BAR 3, and multi-hop L2 & BAR 3 buffer reuse
  tasks := tasks.push (fun () => checkOk "v2-dag positive: forced L2, forced BAR 3 scratch, mixed L2+BAR 3, and 6-task L2 & BAR 3 buffer reuse" (do
    let d : TensorDims := { c := 4, h := 6, w := 16 }
    let ty := mkTy d
    let mkSixChain (tgt : Target) (mode : EdgePlacementMode) (metas : Array AneNodeMeta := #[]) : AneProgram := {
      graph := {
        target := tgt
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "t0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
          { name := "t1", op := .neAct (.act .relu) none 0, inputs := #[1], outputs := #[(2, ty)] },
          { name := "t2", op := .pe (.unary .square) none, inputs := #[2], outputs := #[(3, ty)] },
          { name := "t3", op := .neAct (.act (.lut .relu6)) none 0, inputs := #[3], outputs := #[(4, ty)] },
          { name := "t4", op := .pe (.unary (.chain (some 0x3800) (some 0x3c00) none)) none, inputs := #[4], outputs := #[(5, ty)] },
          { name := "t5", op := .neAct (.act (.lut .abs)) none 0, inputs := #[5], outputs := #[(6, ty)] }
        ]
        outputs := #[6]
      }
      defaultPlacement := mode
      nodeMeta := metas
    }
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      -- 3a. Forced L2 6-task chain — verify L2 placement & actual live-interval offset reuse!
      checks := checks.push fun () => do
        let cm ← checkDagEndToEnd s!"{tgt.name}/6chain-l2-reuse" (mkSixChain tgt .l2) 19
        let (l2Bases, scratchBases) ← countStorageDomains cm
        if l2Bases.size != 5 || !scratchBases.isEmpty then
          throw s!"{tgt.name}/6chain-l2-reuse: expected 5 L2 & 0 scratch intermediates, got {l2Bases.size} L2, {scratchBases.size} scratch"
        -- With 5 sequential intermediates and live-interval reuse, at least one L2 base repeats
        if l2Bases.toList.Nodup then
          throw s!"{tgt.name}/6chain-l2-reuse: expected L2 buffer reuse (repeated base), got distinct bases {l2Bases.toList}"

      -- 3b. Forced BAR 3 DRAM scratch 6-task chain — verify BAR 3 placement & offset reuse!
      checks := checks.push fun () => do
        let cm ← checkDagEndToEnd s!"{tgt.name}/6chain-dram-reuse" (mkSixChain tgt .dram) 29
        let (l2Bases, scratchBases) ← countStorageDomains cm
        if !l2Bases.isEmpty || scratchBases.size != 5 then
          throw s!"{tgt.name}/6chain-dram-reuse: expected 0 L2 & 5 scratch intermediates, got {l2Bases.size} L2, {scratchBases.size} scratch"
        if scratchBases.toList.Nodup then
          throw s!"{tgt.name}/6chain-dram-reuse: expected BAR 3 scratch buffer reuse, got distinct bases {scratchBases.toList}"

      -- 3c. Mixed L2 + BAR 3 scratch alternating placements via per-node `outPlacement`
      let mixedMetas : Array AneNodeMeta := #[
        { outPlacement := some .l2 },
        { outPlacement := some .dram },
        { outPlacement := some .l2 },
        { outPlacement := some .dram },
        { outPlacement := some .l2 },
        {}
      ]
      checks := checks.push fun () => do
        let cm ← checkDagEndToEnd s!"{tgt.name}/6chain-mixed-l2-dram" (mkSixChain tgt .auto mixedMetas) 31
        let (l2Bases, scratchBases) ← countStorageDomains cm
        if l2Bases.size != 3 || scratchBases.size != 2 then
          throw s!"{tgt.name}/6chain-mixed-l2-dram: expected 3 L2 & 2 scratch, got {l2Bases.size} L2, {scratchBases.size} scratch"

      -- 3d. Automatic L2+BAR 3 spilling on a diamond whose live edges exceed 2 MiB L2 (with Machine.runBytes cross-check)
      let bigD : TensorDims := { c := 16, h := 128, w := 320 }
      let bigTy := mkTy bigD
      let autoSpillProg : AneProgram := {
        graph := {
          target := tgt
          inputs := #[(0, "x", bigTy)]
          nodes := #[
            { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, bigTy)] },
            { name := "n1", op := .neAct (.act .relu) none 0, inputs := #[1], outputs := #[(2, bigTy)] },
            { name := "n2", op := .pe (.binary .add false) none, inputs := #[1, 2], outputs := #[(3, bigTy)] }
          ]
          outputs := #[3]
        }
        defaultPlacement := .auto
      }
      checks := checks.push fun () => do
        let cm ← checkDagEndToEnd s!"{tgt.name}/auto-spill" autoSpillProg 43
        let (_, scratchBases) ← countStorageDomains cm
        if scratchBases.isEmpty then
          throw s!"{tgt.name}/auto-spill: expected BAR 3 scratch spilling under auto placement"

    -- 3e. Multi-task staged (`direct = 0`) PE DAG on H16 (`10000x2x88` triggers k=5, lastStrip=24, direct=0)
    checks := checks.push fun () => do
      let stD : TensorDims := { c := 10000, h := 2, w := 88 }
      let stTy := mkTy stD
      let stagedPeDag : AneProgram := {
        graph := {
          target := .h16
          inputs := #[(0, "x", stTy)]
          nodes := #[
            { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, stTy)] },
            { name := "n1", op := .pe (.binary .add false) none, inputs := #[0, 1], outputs := #[(2, stTy)] }
          ]
          outputs := #[2]
        }
        defaultPlacement := .dram
      }
      let (_, cmSt) ← compileAneProgram stagedPeDag .off true
      if cmSt.verifySummary.total != 2 then
        throw s!"h16/staged-pe-dag: expected total=2, got {cmSt.verifySummary.total}"
      let d1 ← decodeResDirectAt cmSt 1
      if d1 != 0 then
        throw s!"h16/staged-pe-dag: expected task 1 resCfg.direct = 0 (staged), got {d1}"
      validateMultiDagHwx stagedPeDag cmSt.hwx cmSt.info true
      -- Also verify small multi-task NE Act staged hint (`shPref=3, direct=false`) end-to-end
      let stNeD : TensorDims := { c := 4, h := 4, w := 40 }
      let stNeTy := mkTy stNeD
      let stNeHint : NeActTilePlan := { logNE := 0, f := 0, fat := 0, shPref := 3, shMax := 3, tileHeight := 2 }
      let stagedNeDag : AneProgram := {
        graph := {
          target := .h16
          inputs := #[(0, "x", stNeTy)]
          nodes := #[
            { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, stNeTy)] },
            { name := "n1", op := .neAct (.act (.lut .sign)) (some stNeHint) 0, inputs := #[1], outputs := #[(2, stNeTy)] }
          ]
          outputs := #[2]
        }
        defaultPlacement := .l2
      }
      let _ ← checkDagEndToEnd "h16/staged-ne-hint-dag" stagedNeDag 47
    runChecks parallel checks
  ))

  -- 4. Positive: General NE LUT DAGs (`silu`, `conv+gelu`, `conv+silu`) are now modelled;
  --    non-fp16 (`f32`, `u8`) and `neMatmul` remain out-of-scope passthrough
  tasks := tasks.push (fun () => checkOk "v2-dag positive: general NE LUT DAGs modelled & out-of-scope DAGs (matmul, non-fp16) excluded from MultiDagAneProgram" (do
    let d : TensorDims := { c := 4, h := 4, w := 8 }
    let ty := mkTy d
    let siluDag : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
          { name := "n1", op := .neAct (.act (.lut .silu)) none 0, inputs := #[1], outputs := #[(2, ty)] }
        ]
        outputs := #[2]
      }
    }
    if !(MultiDagAneProgram siluDag) then
      throw "siluDag must now satisfy MultiDagAneProgram"
    let (_, cmSilu) ← compileAneProgram siluDag .off true
    validateMultiDagHwx siluDag cmSilu.hwx cmSilu.info true
    let inBytes := bytesOfSurface (surfaceOf d (mkU16Tensor d 1))
    let _ ← Machine.runBytes cmSilu.hwx #[inBytes]

    -- Conv1x1 with fused LUT (`gelu`) + PE DAG is now modelled
    let wBytes := ByteArray.mk (Array.replicate (2 * 4 * 4) 0)
    let convGeluDag : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "c0", op := .neConv 1 1 1 1 .same .dense 4 4 (.fp16 wBytes) none (.lut .gelu) none 0 "conv1x1_gelu",
            inputs := #[0], outputs := #[(1, ty)] },
          { name := "p1", op := .pe (.unary .abs) none, inputs := #[1], outputs := #[(2, ty)] }
        ]
        outputs := #[2]
      }
    }
    if !(MultiDagAneProgram convGeluDag) then
      throw "convGeluDag must now satisfy MultiDagAneProgram"
    let (_, cmConvGelu) ← compileAneProgram convGeluDag .off true
    validateMultiDagHwx convGeluDag cmConvGelu.hwx cmConvGelu.info true

    -- Conv1x1 with fused LUT (`silu`) DAG is now modelled
    let convSiluDag : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "c0", op := .neConv 1 1 1 1 .same .dense 4 4 (.fp16 wBytes) none (.lut .silu) none 0 "conv1x1_silu",
            inputs := #[0], outputs := #[(1, ty)] }
        ]
        outputs := #[1]
      }
    }
    if !(MultiDagAneProgram convSiluDag) then
      throw "convSiluDag must now satisfy MultiDagAneProgram"
    let (_, cmConvSilu) ← compileAneProgram convSiluDag .off true
    validateMultiDagHwx convSiluDag cmConvSilu.hwx cmConvSilu.info true

    -- `neMatmul` must NOT satisfy `MultiDagAneProgram`
    let mmDag : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "a", mkTy { c := 1, h := 4, w := 4 }), (1, "b", mkTy { c := 1, h := 4, w := 4 })]
        nodes := #[{ name := "mm", op := .neMatmul 1 4 4 4, inputs := #[0, 1], outputs := #[(2, mkTy { c := 1, h := 4, w := 4 })] }]
        outputs := #[2]
      }
    }
    if MultiDagAneProgram mmDag then throw "mmDag must not satisfy MultiDagAneProgram"

    -- Non-fp16 dtypes (`f32`, `u8`) must NOT satisfy `MultiDagAneProgram`
    let f32Ty : TensorType := { shape := #[1, d.c, d.h, d.w], dtype := .f32 }
    let u8Ty : TensorType := { shape := #[1, d.c, d.h, d.w], dtype := .u8 }
    let f32Dag : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", f32Ty)]
        nodes := #[{ name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, f32Ty)] }]
        outputs := #[1]
      }
    }
    let u8OutDag : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[{ name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, u8Ty)] }]
        outputs := #[1]
      }
    }
    if MultiDagAneProgram f32Dag then throw "f32Dag must not satisfy MultiDagAneProgram"
    if MultiDagAneProgram u8OutDag then throw "u8OutDag must not satisfy MultiDagAneProgram"
  ))

  -- 5. Negative tamper tests with specific expected error substrings
  tasks := tasks.push (fun () => checkOk "v2-dag negative: validateMultiDagHwx rejects every multi-task corruption class with specific errors" (do
    let d : TensorDims := { c := 4, h := 4, w := 8 }
    let ty := mkTy d

    -- Fixture A: 2-task PE(abs) -> NE Act(relu6 LUT at taskId=1) over L2
    let progA : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
          { name := "n1", op := .neAct (.act (.lut .relu6)) none 0, inputs := #[1], outputs := #[(2, ty)] }
        ]
        outputs := #[2]
      }
      defaultPlacement := .l2
    }
    let (_, cmA) ← compileAneProgram progA .off true

    -- 5a. Wrong task count (1-task HWX validated against 2-task progA)
    let singleProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[{ name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] }]
        outputs := #[1]
      }
    }
    let (_, cmSingle) ← compileAneProgram singleProg .off true
    expectRejectedWith "wrong task count" "ran out of decoded tasks" progA cmSingle.hwx cmSingle.info

    -- 5b. Wrong op at task 0 (abs -> square)
    let peOpOff ← findRegFileOffsetAt cmA.hwx cmA.info 0 regPeOp
    let badOpHwx ← putU32LE cmA.hwx peOpOff peOpSquareValue
    expectRejectedWith "wrong peOp at task 0" "expected peOp abs" progA badOpHwx (← validateHwx badOpHwx)

    -- 5c. Wrong LUT at task k = 1 > 0 (tamper hi word 1 in __KERN_0)
    let some kSecA := cmA.info.kernelSection | throw "missing __KERN_0 in cmA"
    let badLutHwx ← putU16LE cmA.hwx (kSecA.offset.toNat + 2 * 1) 0x4800
    expectRejectedWith "wrong LUT word at task 1" "decoded LUT" progA badLutHwx (← validateHwx badLutHwx)

    -- 5d. Wrong lutCfg.task at task k = 1 (set task = 0 instead of 1)
    let lutCfgOff ← findRegFileOffsetAt cmA.hwx cmA.info 1 regLutCfg
    let badLutCfgW ← encodeWord chunkSlotLayout #[("enable", 1), ("on20", 1), ("task", 0)]
    let badLutCfgHwx ← putU32LE cmA.hwx lutCfgOff badLutCfgW
    expectRejectedWith "wrong lutCfg.task at task 1" "unsupported NE LUT lutCfg" progA badLutCfgHwx (← validateHwx badLutCfgHwx)

    -- 5e. Wrong kernelStage.stage at task k = 1 (set stage = 1 instead of 2)
    let ksOff ← findRegFileOffsetAt cmA.hwx cmA.info 1 regKernelStage
    let badKsW ← encodeWord kernelStageMultiLayout #[("sparse", 0), ("kernEn", 1), ("isLast", 1), ("kernCfg", 1), ("stage", 1)]
    let badKsHwx ← putU32LE cmA.hwx ksOff badKsW
    expectRejectedWith "wrong kernelStage.stage at task 1" "unsupported NE LUT kernelStage" progA badKsHwx (← validateHwx badKsHwx)

    -- 5f. Tampered L2 strides at task 1 (`regSrc1ChanStride` changed from 16 to 32)
    let l2ChsOff ← findRegFileOffsetAt cmA.hwx cmA.info 1 regSrc1ChanStride
    let badL2StrHwx ← putU32LE cmA.hwx l2ChsOff 32
    expectRejectedWith "tampered L2 chanStride" "L2 strides overlap" progA badL2StrHwx (← validateHwx badL2StrHwx)

    -- 5g. Tampered L2 base at task 1 (changed to non-matching base 64)
    let l2BaseOff ← findRegFileOffsetAt cmA.hwx cmA.info 1 regSrc1Base
    let badL2BaseHwx ← putU32LE cmA.hwx l2BaseOff 64
    expectRejectedWith "tampered L2 src1Base" "source port region mismatch" progA badL2BaseHwx (← validateHwx badL2BaseHwx)

    -- 5h. Wrong output surface base & strides
    let outRowOff ← findRegFileOffsetAt cmA.hwx cmA.info 1 regResDmaRowStride
    let badOutRowHwx ← putU32LE cmA.hwx outRowOff 128
    expectRejectedWith "tampered output surface rowStride" "strides overlap" progA badOutRowHwx (← validateHwx badOutRowHwx)

    let outPlaneOff ← findRegFileOffsetAt cmA.hwx cmA.info 1 regResDmaPlaneStride
    let badOutPlaneHwx ← putU32LE cmA.hwx outPlaneOff (surfPlane d + 64).toUInt32
    expectRejectedWith "tampered output surface planeStride" "out of bounds" progA badOutPlaneHwx (← validateHwx badOutPlaneHwx)

    let outBaseOff ← findRegFileOffsetAt cmA.hwx cmA.info 1 regResBaseLo
    let badOutBaseHwx ← putU32LE cmA.hwx outBaseOff 64
    expectRejectedWith "non-zero output surface base (single-output out of bounds)" "out of bounds"
      progA badOutBaseHwx (← validateHwx badOutBaseHwx)

    -- Also verify tampered output base on a 2-output program (where `out0.span >= totalPacked`
    -- passes upfront, so `validatePackedOutputs` genuinely rejects the mismatched slot base!)
    let twoOutProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "o0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
          { name := "o1", op := .neAct (.act .relu) none 0, inputs := #[0], outputs := #[(2, ty)] }
        ]
        outputs := #[1, 2]
      }
      defaultPlacement := .l2
    }
    let (_, cmTwoOut) ← compileAneProgram twoOutProg .off true
    let twoOutText ← readSlice cmTwoOut.hwx cmTwoOut.info.textSection.offset.toNat cmTwoOut.info.textSection.size.toNat
    let twoOutTasks ← decodeTaskStream cmTwoOut.info.target twoOutText
    let lastTwoOutIdx := twoOutTasks.size - 1
    let twoOutBaseOff ← findRegFileOffsetAt cmTwoOut.hwx cmTwoOut.info lastTwoOutIdx regResBaseLo
    let origTwoOutBase ← readU32LE cmTwoOut.hwx twoOutBaseOff
    let badTwoOutBaseHwx ← putU32LE cmTwoOut.hwx twoOutBaseOff (origTwoOutBase + 64)
    let badTwoOutInfo0 ← validateHwx badTwoOutBaseHwx
    let badTwoOutInfo : HwxInfo := {
      badTwoOutInfo0 with
      surfaces := badTwoOutInfo0.surfaces.map fun s =>
        if s.direction == .output then
          { s with span := s.span + 64, sect := { s.sect with size := s.sect.size + 64 } }
        else s
    }
    expectRejectedWith "tampered output slot base on 2-output program"
      "pack_out destination does not match packed slot offset"
      twoOutProg badTwoOutBaseHwx badTwoOutInfo

    -- Fixture B: 3-task fan-out over L2 (`v1 = abs(x)`, `v2 = square(x)`, `out = sub(v1, v2)`)
    let progB : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "t0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
          { name := "t1", op := .pe (.unary .square) none, inputs := #[0], outputs := #[(2, ty)] },
          { name := "t2", op := .pe (.binary .sub false) none, inputs := #[1, 2], outputs := #[(3, ty)] }
        ]
        outputs := #[3]
      }
      defaultPlacement := .l2
    }
    let (_, cmB) ← compileAneProgram progB .off true

    -- 5i. Swapped src1/src2 L2 bases at task 2
    let b2s1Off ← findRegFileOffsetAt cmB.hwx cmB.info 2 regSrc1Base
    let b2s2Off ← findRegFileOffsetAt cmB.hwx cmB.info 2 regSrc2Base
    let b2s1Val ← readU32LE cmB.hwx b2s1Off
    let b2s2Val ← readU32LE cmB.hwx b2s2Off
    let swapL2Hwx ← putU32LE (← putU32LE cmB.hwx b2s1Off b2s2Val) b2s2Off b2s1Val
    expectRejectedWith "swapped src1/src2 L2 bases" "source 1 port region mismatch" progB swapL2Hwx (← validateHwx swapL2Hwx)

    -- 5j. Overlapping live L2 buffer regions: make task 1 write to task 0's live L2 base!
    let b0ResOff ← findRegFileOffsetAt cmB.hwx cmB.info 0 regResBase
    let b1ResOff ← findRegFileOffsetAt cmB.hwx cmB.info 1 regResBase
    let b0Base ← readU32LE cmB.hwx b0ResOff
    let ovL2Hwx ← putU32LE cmB.hwx b1ResOff b0Base
    expectRejectedWith "overlapping live L2 buffer regions" "overlaps live value 1" progB ovL2Hwx (← validateHwx ovL2Hwx)

    -- Fixture C: Same 3-task fan-out over BAR 3 DRAM scratch
    let progC : AneProgram := { progB with defaultPlacement := .dram }
    let (_, cmC) ← compileAneProgram progC .off true

    -- 5k. Swapped src1/src2 BAR 3 scratch bases at task 2
    let c2s1Off ← findRegFileOffsetAt cmC.hwx cmC.info 2 regSrc1BaseLo
    let c2s2Off ← findRegFileOffsetAt cmC.hwx cmC.info 2 regSrc2BaseLo
    let c2s1Val ← readU32LE cmC.hwx c2s1Off
    let c2s2Val ← readU32LE cmC.hwx c2s2Off
    let swapScHwx ← putU32LE (← putU32LE cmC.hwx c2s1Off c2s2Val) c2s2Off c2s1Val
    expectRejectedWith "swapped src1/src2 BAR 3 scratch bases" "source 1 port region mismatch" progC swapScHwx (← validateHwx swapScHwx)

    -- 5l. Overlapping live BAR 3 scratch regions: make task 1 write to task 0's live scratch offset!
    let c0ResOff ← findRegFileOffsetAt cmC.hwx cmC.info 0 regResBaseLo
    let c1ResOff ← findRegFileOffsetAt cmC.hwx cmC.info 1 regResBaseLo
    let c0Base ← readU32LE cmC.hwx c0ResOff
    let ovScHwx ← putU32LE cmC.hwx c1ResOff c0Base
    expectRejectedWith "overlapping live BAR 3 scratch regions" "overlaps live value 1" progC ovScHwx (← validateHwx ovScHwx)

    -- 5m. Tampered BAR 3 scratch stride at task 2 (`regSrc1DmaRowStride` changed)
    let scRowOff ← findRegFileOffsetAt cmC.hwx cmC.info 2 regSrc1DmaRowStride
    let badScStrHwx ← putU32LE cmC.hwx scRowOff 32
    expectRejectedWith "tampered BAR 3 scratch rowStride" "not 64-byte aligned" progC badScStrHwx (← validateHwx badScStrHwx)

    -- 5n. Rebuild HWX with extra trailing task (task count mismatch 2 != 1 on singleProg)
    let textS ← readSlice cmSingle.hwx cmSingle.info.textSection.offset.toNat cmSingle.info.textSection.size.toNat
    let decS ← decodeTaskStream cmSingle.info.target textS
    let tdS0 ← rebuildTaskDesc decS[0]! 2
    let tdS1 : TaskDesc := { tdS0 with taskId := 1, isFirst := false, isLast := true }
    let twoEmit ← emitProgram {
      target := cmSingle.machine.target
      surfaces := cmSingle.machine.allSurfaces
      tasks := #[tdS0, tdS1]
      kernel := none
      scratch := none
      constants := zeroBytes textConstBytes
      ident := some "vane"
    }
    expectRejectedWith "extra trailing task" "trailing tasks after packing all outputs" singleProg twoEmit.hwx twoEmit.info

    -- Prepare input surface & bytes for `Machine.runProgram` / `Machine.runBytes` checks on `d`
    let xSurf := surfaceOf d (mkU16Tensor d 7)
    let xBytes := bytesOfSurface xSurf

    -- 5o. Finding 1: DMA `src1Stage` colliding with a live L2 resident value (Fixture B task 1
    --     `regSrc1Base := task 0 regResBase`). BOTH `validateMultiDagHwx` and `Machine.runBytes` MUST reject!
    let b1Src1StageOff ← findRegFileOffsetAt cmB.hwx cmB.info 1 regSrc1Base
    let src1StageOvHwx ← putU32LE cmB.hwx b1Src1StageOff b0Base
    let src1StageOvInfo ← validateHwx src1StageOvHwx
    expectRejectedWith "DMA src1Stage overlaps live L2 value" "overlaps live value 1"
      progB src1StageOvHwx src1StageOvInfo
    expectRunProgRejectedWith "DMA src1Stage overlaps live L2 value" "holds no value"
      src1StageOvHwx src1StageOvInfo #[xSurf]
    expectRunBytesRejected "DMA src1Stage overlaps live L2 value" src1StageOvHwx #[xBytes] "holds no value"

    -- 5p. Finding 1: DMA `resStage` colliding with a live L2 resident value read by the same task
    --     (Fixture B task 2 `regResBase := task 1 regResBase`). BOTH `validateMultiDagHwx` and `Machine.runBytes` MUST reject!
    let b1Base ← readU32LE cmB.hwx b1ResOff
    let b2ResStageOff ← findRegFileOffsetAt cmB.hwx cmB.info 2 regResBase
    let resStageOvHwx ← putU32LE cmB.hwx b2ResStageOff b1Base
    expectRejectedWith "DMA resStage overlaps live L2 src2" "overlapping intra-task L2 ranges"
      progB resStageOvHwx cmB.info
    expectRunProgRejectedWith "DMA resStage overlaps live L2 src2" "overlapping intra-task L2 ranges"
      resStageOvHwx cmB.info #[xSurf]
    expectRunBytesRejected "DMA resStage overlaps live L2 src2" resStageOvHwx #[xBytes]

    -- Fixture D: 4-task chain for same-task source/result overlap tests (Finding 2)
    let progD_L2 : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "t0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
          { name := "t1", op := .pe (.unary .square) none, inputs := #[1], outputs := #[(2, ty)] },
          { name := "t2", op := .neAct (.act .relu) none 0, inputs := #[2], outputs := #[(3, ty)] },
          { name := "t3", op := .pe (.unary .abs) none, inputs := #[3], outputs := #[(4, ty)] }
        ]
        outputs := #[4]
      }
      defaultPlacement := .l2
    }
    let (_, cmDL2) ← compileAneProgram progD_L2 .off true

    -- 5q. Finding 2: Same-task source/result overlap in L2: delta 0 AND delta +64
    let d1SrcOff ← findRegFileOffsetAt cmDL2.hwx cmDL2.info 1 regSrc1Base
    let d1ResOff ← findRegFileOffsetAt cmDL2.hwx cmDL2.info 1 regResBase
    let d1SrcBase ← readU32LE cmDL2.hwx d1SrcOff
    let sameL2Delta0 ← putU32LE cmDL2.hwx d1ResOff d1SrcBase
    expectRejectedWith "same-task L2 src/res overlap delta 0" "overlapping same-task source"
      progD_L2 sameL2Delta0 cmDL2.info
    expectRunProgRejectedWith "same-task L2 src/res overlap delta 0" "overlapping same-task source"
      sameL2Delta0 cmDL2.info #[xSurf]
    expectRunBytesRejected "same-task L2 src/res overlap delta 0" sameL2Delta0 #[xBytes]

    let sameL2Delta64 ← putU32LE cmDL2.hwx d1ResOff (d1SrcBase + 64)
    expectRejectedWith "same-task L2 src/res overlap delta +64" "overlapping same-task source"
      progD_L2 sameL2Delta64 cmDL2.info
    expectRunProgRejectedWith "same-task L2 src/res overlap delta +64" "overlapping same-task source"
      sameL2Delta64 cmDL2.info #[xSurf]
    expectRunBytesRejected "same-task L2 src/res overlap delta +64" sameL2Delta64 #[xBytes]

    -- 5r. Finding 2: Same-task source/result overlap in BAR 3 scratch (delta 0)
    let progD_Sc : AneProgram := { progD_L2 with defaultPlacement := .dram }
    let (_, cmDSc) ← compileAneProgram progD_Sc .off true
    let sc1SrcOff ← findRegFileOffsetAt cmDSc.hwx cmDSc.info 1 regSrc1BaseLo
    let sc1ResOff ← findRegFileOffsetAt cmDSc.hwx cmDSc.info 1 regResBaseLo
    let sc1SrcBase ← readU32LE cmDSc.hwx sc1SrcOff
    let sameScDelta0 ← putU32LE cmDSc.hwx sc1ResOff sc1SrcBase
    expectRejectedWith "same-task scratch src/res overlap delta 0" "overlapping same-task source"
      progD_Sc sameScDelta0 cmDSc.info
    expectRunProgRejectedWith "same-task scratch src/res overlap delta 0" "overlapping same-task source"
      sameScDelta0 cmDSc.info #[xSurf]
    expectRunBytesRejected "same-task scratch src/res overlap delta 0" sameScDelta0 #[xBytes]

    -- 5s. Shifted partial overlap (+64) against a live L2 value (Fixture B task 1 `regResBase := b0Base + 64`)
    let shiftOvL2Hwx ← putU32LE cmB.hwx b1ResOff (b0Base + 64)
    expectRejectedWith "shifted partial L2 overlap (+64)" "overlaps live value 1"
      progB shiftOvL2Hwx cmB.info

    -- 5t. Reading a pruned / non-live value: tamper task 2 `regSrc1Base` to task 0's pruned base (`v1`),
    --     plus direct `validateDagNodeTask` rejection when `inId` is absent from `loc`.
    let d0ResBase ← readU32LE cmDL2.hwx (← findRegFileOffsetAt cmDL2.hwx cmDL2.info 0 regResBase)
    let d2SrcOff ← findRegFileOffsetAt cmDL2.hwx cmDL2.info 2 regSrc1Base
    let prunedSrcHwx ← putU32LE cmDL2.hwx d2SrcOff d0ResBase
    expectRejectedWith "reading pruned L2 slot" "source port region mismatch"
      progD_L2 prunedSrcHwx cmDL2.info
    let outsA := cmA.info.surfaces.filter (·.direction == .output)
    let textD ← readSlice cmDL2.hwx cmDL2.info.textSection.offset.toNat cmDL2.info.textSection.size.toNat
    let decD ← decodeTaskStream cmDL2.info.target textD
    match validateDagNodeTask cmDL2.hwx cmDL2.info outsA[0]! 4 2 (.unary 99 3 d .peAbs) decD[2]! [] with
    | .ok _ => throw "non-live input ValueId: expected rejection, got .ok"
    | .error msg =>
      if !containsSubstr msg "is not live" then
        throw s!"non-live input ValueId: expected 'is not live', got '{msg}'"

    -- 5u. Wrong PE op at taskId > 0 (Fixture B task 1 `square` tampered to `abs`)
    let b1OpOff ← findRegFileOffsetAt cmB.hwx cmB.info 1 regPeOp
    let badOpTask1 ← putU32LE cmB.hwx b1OpOff peOpAbsValue
    expectRejectedWith "wrong PE op at task 1" "expected peOp square"
      progB badOpTask1 (← validateHwx badOpTask1)

    -- 5v. Chain-constant mismatch at taskId > 0
    let chainDag : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
          { name := "n1", op := .pe (.unary (.chain none (some 0x3c00) none)) none, inputs := #[1], outputs := #[(2, ty)] }
        ]
        outputs := #[2]
      }
      defaultPlacement := .l2
    }
    let (_, cmChain) ← compileAneProgram chainDag .off true
    let biasOff ← findRegFileOffsetAt cmChain.hwx cmChain.info 1 regPeBias
    let badBiasHwx ← putU32LE cmChain.hwx biasOff (f16ToF32Bits 0x4000)
    expectRejectedWith "chain constant mismatch" "peBias"
      chainDag badBiasHwx (← validateHwx badBiasHwx)

    -- 5w. NE `relu`/`lut` flag mismatch (Fixture A task 1 `relu6`: flip lut=0, relu=1)
    let neOpOff ← findRegFileOffsetAt cmA.hwx cmA.info 1 regNeOp
    let badNeOpW ← encodeWord neActOpLayout #[("noShift", 1), ("relu", 1), ("lut", 0)]
    let badNeOpHwx ← putU32LE cmA.hwx neOpOff badNeOpW
    expectRejectedWith "NE relu/lut flag mismatch" "expected neOp (lut=1, relu=0)"
      progA badNeOpHwx cmA.info

    -- 5x. Duplicate register write (retarget task 0 `regPeOp` record header to `regWin`)
    let dupHdrOff := peOpOff - 4
    let oldDupHdr ← readU32LE cmA.hwx dupHdrOff
    let dupHdr : UInt32 := (oldDupHdr &&& 0xffff0000) ||| (regWin / 4).toUInt32
    let dupRegHwx ← putU32LE cmA.hwx dupHdrOff dupHdr
    expectRejectedWith "duplicate register write" "duplicate register write"
      progA dupRegHwx cmA.info

    -- 5y. Swapped input surfaces on a 2-input program
    let twoInProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty), (1, "y", ty)]
        nodes := #[
          { name := "n0", op := .pe (.binary .sub false) none, inputs := #[0, 1], outputs := #[(2, ty)] },
          { name := "n1", op := .neAct (.act .relu) none 0, inputs := #[2], outputs := #[(3, ty)] }
        ]
        outputs := #[3]
      }
      defaultPlacement := .l2
    }
    let (_, cmTwoIn) ← compileAneProgram twoInProg .off true
    let inSurfsTwo := cmTwoIn.info.surfaces.filter (·.direction == .input)
    let swappedInInfo : HwxInfo := {
      cmTwoIn.info with
      surfaces := cmTwoIn.info.surfaces.map fun s =>
        if s.direction == .input then
          if s.sect.addr == inSurfsTwo[0]!.sect.addr then inSurfsTwo[1]! else inSurfsTwo[0]!
        else s
    }
    expectRejectedWith "swapped input surfaces" "source 1 port region mismatch"
      twoInProg cmTwoIn.hwx swappedInInfo

    -- 5z. Input and output span mismatch
    let badInSpanInfo : HwxInfo := {
      cmA.info with
      surfaces := cmA.info.surfaces.map fun s =>
        if s.direction == .input then { s with span := s.span + 64 } else s
    }
    expectRejectedWith "input surface span mismatch" "input surface"
      progA cmA.hwx badInSpanInfo

    let badOutSpanInfo : HwxInfo := {
      cmA.info with
      surfaces := cmA.info.surfaces.map fun s =>
        if s.direction == .output then
          { s with span := s.span + 64, sect := { s.sect with size := s.sect.size + 64 } }
        else s
    }
    expectRejectedWith "output surface span mismatch" "output surface span"
      progA cmA.hwx badOutSpanInfo

    -- 5aa. L2 range past 2 MiB (`regResBase := 0x1fffc0`)
    let a0ResBaseOff ← findRegFileOffsetAt cmA.hwx cmA.info 0 regResBase
    let oobL2Hwx ← putU32LE cmA.hwx a0ResBaseOff 0x1fffc0
    expectRejectedWith "L2 range past 2 MiB" "exceeds L2 capacity"
      progA oobL2Hwx cmA.info

    -- 5ab. Scratch range out of bounds (`regResBaseLo := sc.size`)
    let some scSecC := cmC.info.scratchSection | throw "missing scratch section in cmC"
    let oobScHwx ← putU32LE cmC.hwx c0ResOff scSecC.size.toUInt32
    expectRejectedWith "scratch range out of bounds" "exceeds scratch size"
      progC oobScHwx cmC.info

    -- 5ac. Broadcast-dims mismatch (tamper `regPeBcast` on a broadcast DAG)
    let bcastTy := mkTy { c := 4, h := 1, w := 1 }
    let bcastDag : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty), (1, "b", bcastTy)]
        nodes := #[
          { name := "n0", op := .pe (.binary .add false) none, inputs := #[0, 1], outputs := #[(2, ty)] },
          { name := "n1", op := .neAct (.act .relu) none 0, inputs := #[2], outputs := #[(3, ty)] }
        ]
        outputs := #[3]
      }
      defaultPlacement := .l2
    }
    let (_, cmBcast) ← compileAneProgram bcastDag .off true
    let bcastOff ← findRegFileOffsetAt cmBcast.hwx cmBcast.info 0 regPeBcast
    let badBcastHwx ← putU32LE cmBcast.hwx bcastOff 0
    expectRejectedWith "broadcast dims mismatch" "broadcast dims"
      bcastDag badBcastHwx cmBcast.info
  ))

  -- 5b. Preserved single-PE / standalone NE-Act HWX tamper coverage (via `validateMultiDagHwx`):
  --     non-widened chain constant, wrong dims (`Win`), extra/missing/enabled-src2 registers,
  --     aliased input VM addresses, `dwGroups`/`neCommon`/`neTile`/`neCfg`/`lutCfg`/`lutSize`,
  --     missing LUT reloc, bad LUT BAR slot, unaligned LUT base, and all 13 LUT word fields.
  tasks := tasks.push (fun () => checkOk "v2-dag negative: validateMultiDagHwx rejects single-PE and standalone NE-Act register/LUT tampers" (do
    let d : TensorDims := { c := 4, h := 4, w := 8 }
    let ty := mkTy d
    let progA : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
          { name := "n1", op := .neAct (.act (.lut .relu6)) none 0, inputs := #[1], outputs := #[(2, ty)] }
        ]
        outputs := #[2]
      }
      defaultPlacement := .l2
    }
    let (_, cmA) ← compileAneProgram progA .off true
    let some kSecA := cmA.info.kernelSection | throw "missing __KERN_0 in cmA"
    let singleProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[{ name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] }]
        outputs := #[1]
      }
    }
    let (_, cmSingle) ← compileAneProgram singleProg .off true
    let chainDag : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
          { name := "n1", op := .pe (.unary (.chain none (some 0x3c00) none)) none, inputs := #[1], outputs := #[(2, ty)] }
        ]
        outputs := #[2]
      }
      defaultPlacement := .l2
    }
    let (_, cmChain) ← compileAneProgram chainDag .off true
    let biasOff ← findRegFileOffsetAt cmChain.hwx cmChain.info 1 regPeBias
    let badNonWidenedBias ← putU32LE cmChain.hwx biasOff 0x3f800001
    expectRejectedWith "non-widened f32 chain bias" "peBias" chainDag badNonWidenedBias (← validateHwx badNonWidenedBias)

    let winOff0 ← findRegFileOffsetAt cmA.hwx cmA.info 0 regWin
    let woutOff0 ← findRegFileOffsetAt cmA.hwx cmA.info 0 regWout
    let badWinHwx ← putU32LE cmA.hwx winOff0 4
    expectRejectedWith "tampered Win dimension" "output dims differ from input dims" progA badWinHwx (← validateHwx badWinHwx)
    let badWinOutHwx ← putU32LE badWinHwx woutOff0 4
    expectRejectedWith "tampered Win+Wout dimension" "decoded dims" progA badWinOutHwx (← validateHwx badWinOutHwx)

    let twoInProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty), (1, "y", ty)]
        nodes := #[
          { name := "n0", op := .pe (.binary .sub false) none, inputs := #[0, 1], outputs := #[(2, ty)] },
          { name := "n1", op := .neAct (.act .relu) none 0, inputs := #[2], outputs := #[(3, ty)] }
        ]
        outputs := #[3]
      }
      defaultPlacement := .l2
    }
    let (_, cmTwoIn) ← compileAneProgram twoInProg .off true
    let binOpOff0 ← findRegFileOffsetAt cmTwoIn.hwx cmTwoIn.info 0 regPeOp
    let badBinOpHwx ← putU32LE cmTwoIn.hwx binOpOff0 peOpAddValue
    expectRejectedWith "tampered binary peOp (sub -> add)" "peOp" twoInProg badBinOpHwx (← validateHwx badBinOpHwx)

    let inSurfsTwo := cmTwoIn.info.surfaces.filter (·.direction == .input)
    let aliasedInInfo : HwxInfo :=
      let addr0 := inSurfsTwo[0]!.sect.addr
      { cmTwoIn.info with
        surfaces := cmTwoIn.info.surfaces.map fun s =>
          if s.direction == .input then { s with sect := { s.sect with addr := addr0 } } else s }
    expectRejectedWith "aliased input surface VM addresses" "duplicate input surface" twoInProg cmTwoIn.hwx aliasedInInfo

    -- Extra unknown register / missing `regPeOp` / enabled `regSrc2Cfg` on single-task PE `abs`
    let singleText ← readSlice cmSingle.hwx cmSingle.info.textSection.offset.toNat cmSingle.info.textSection.size.toNat
    let singleTasks ← decodeTaskStream cmSingle.info.target singleText
    let singleTd0 ← rebuildTaskDesc singleTasks[0]! 1
    let emitSingleMod (td : TaskDesc) : Except String (ByteArray × HwxInfo) := do
      let em ← emitProgram {
        target := cmSingle.machine.target, surfaces := cmSingle.machine.allSurfaces,
        tasks := #[td], kernel := none, scratch := none,
        constants := zeroBytes textConstBytes, ident := some "vane"
      }
      pure (em.hwx, em.info)
    let (extraPeHwx, extraPeInfo) ← emitSingleMod
      { singleTd0 with plainWrites := singleTd0.plainWrites.push { byteAddr := regNeScale, value := neScaleOne } }
    expectRejectedWith "extra unknown PE register (regNeScale)" "outside allowed" singleProg extraPeHwx extraPeInfo
    let (missPeOpHwx, missPeOpInfo) ← emitSingleMod
      { singleTd0 with plainWrites := singleTd0.plainWrites.filter (·.byteAddr != regPeOp) }
    expectRejectedWith "missing regPeOp" "missing peOp" singleProg missPeOpHwx missPeOpInfo
    let (enSrc2Hwx, enSrc2Info) ← emitSingleMod
      { singleTd0 with
        plainWrites := (singleTd0.plainWrites.filter (·.byteAddr != regSrc2Cfg)).push
          { byteAddr := regSrc2Cfg, value := src2CfgEnabledValue } }
    expectRejectedWith "enabled src2Cfg on one-source PE task" "enabled second source" singleProg enSrc2Hwx enSrc2Info

    -- Standalone NE Act (`dwGroups`, `neCommon`, `neTile`, `neCfg`, `lutCfg`, `lutSize`, reloc, BAR, alignment, 13 LUT fields)
    let dwOff1 ← findRegFileOffsetAt cmA.hwx cmA.info 1 regDwGroups
    let badDwW ← encodeWord dwGroupsLayout #[("perGroupIn", 2)]
    expectRejectedWith "tampered dwGroups (perGroupIn=2)" "dwGroups" progA (← putU32LE cmA.hwx dwOff1 badDwW) cmA.info

    let ncOff1 ← findRegFileOffsetAt cmA.hwx cmA.info 1 regNeCommon
    let origNc1 ← readU32LE cmA.hwx ncOff1
    expectRejectedWith "tampered neCommon (kind=1)" "neCommon" progA (← putU32LE cmA.hwx ncOff1 (origNc1 ||| 1)) cmA.info
    expectRejectedWith "tampered neCommon (wide3x3=1)" "neCommon" progA (← putU32LE cmA.hwx ncOff1 (origNc1 ||| ((1 : UInt32) <<< 27))) cmA.info

    let ntOff1 ← findRegFileOffsetAt cmA.hwx cmA.info 1 regNeTile
    let origNt1 ← readU32LE cmA.hwx ntOff1
    expectRejectedWith "tampered neTile (ocg=1)" "neTile" progA (← putU32LE cmA.hwx ntOff1 (origNt1 ||| 1)) cmA.info

    let neCfgOff1 ← findRegFileOffsetAt cmA.hwx cmA.info 1 regNeCfg
    expectRejectedWith "tampered neCfg" "neCfg" progA (← putU32LE cmA.hwx neCfgOff1 0x00000082) cmA.info

    let lutCfgOff ← findRegFileOffsetAt cmA.hwx cmA.info 1 regLutCfg
    let badLutCfgEn ← encodeWord chunkSlotLayout #[("enable", 0), ("on20", 1), ("task", 1)]
    let badLutCfgOn ← encodeWord chunkSlotLayout #[("enable", 1), ("on20", 0), ("task", 1)]
    expectRejectedWith "tampered lutCfg (enable=0)" "lutCfg" progA (← putU32LE cmA.hwx lutCfgOff badLutCfgEn) cmA.info
    expectRejectedWith "tampered lutCfg (on20=0)" "lutCfg" progA (← putU32LE cmA.hwx lutCfgOff badLutCfgOn) cmA.info

    let lutSzOff1 ← findRegFileOffsetAt cmA.hwx cmA.info 1 regLutSize
    expectRejectedWith "tampered lutSize (64)" "NE LUT size != 128" progA (← putU32LE cmA.hwx lutSzOff1 64) cmA.info

    let noRelocInfoA : HwxInfo := { cmA.info with relocPatchOffsets := #[] }
    expectRejectedWith "missing LUT Mach-O relocation" "relocation" progA cmA.hwx noRelocInfoA

    let lutBaseOff1 ← findRegFileOffsetAt cmA.hwx cmA.info 1 regLutBaseLo
    let lutBarHdrOff1 := lutBaseOff1 - 4
    let origLutHdr1 ← readU32LE cmA.hwx lutBarHdrOff1
    let badLutBarHdr1 : UInt32 :=
      (origLutHdr1 &&& ~~~((0x3f : UInt32) <<< 23)) ||| (barSlotFirstSurface.toUInt32 <<< 23)
    expectRejectedWith "bad LUT BAR slot (surface instead of __KERN_0)" "BAR" progA
      (← putU32LE cmA.hwx lutBarHdrOff1 badLutBarHdr1) cmA.info
    expectRejectedWith "unaligned LUT base offset (32)" "aligned" progA
      (← putU32LE cmA.hwx lutBaseOff1 32) cmA.info

    let lutWordTampers : Array (String × Nat × UInt16) := #[
      ("lo (word 0)", 0, 0x3c00), ("hi (word 1)", 1, 0x4800),
      ("outLo (word 2)", 2, 0x3c00), ("outHi (word 3)", 3, 0x4800),
      ("f0 (word 4)", 4, 0x3c00), ("y[13] (word 17)", 17, 0x3c00),
      ("ls (word 37)", 37, 0xbc00), ("li (word 38)", 38, 0x3c00),
      ("rs (word 39)", 39, 0x0000), ("ri (word 40)", 40, 0x3c00),
      ("k (word 41)", 41, 0x0001), ("mode (word 42)", 42, 0x0021),
      ("reserved (word 50)", 50, 0x0001)
    ]
    for (tag, wi, val) in lutWordTampers do
      let badW ← putU16LE cmA.hwx (kSecA.offset.toNat + 2 * wi) val
      expectRejectedWith s!"tampered __KERN_0 LUT {tag}" "LUT" progA badW (← validateHwx badW)
  ))

  -- 5c. Preserved non-LUT NE-Act `neOp`/`neScale`/register-set tampers and binary `rev`/BAR-swap tampers
  tasks := tasks.push (fun () => checkOk "v2-dag negative: validateMultiDagHwx rejects non-LUT neOp/neScale, NE-Act register-set, and binary rev/BAR-swap tampers" (do
    let d : TensorDims := { c := 3, h := 4, w := 5 }
    let ty := mkTy d
    let copyProg : AneProgram := {
      graph := {
        target := .h17, inputs := #[(0, "x", ty)]
        nodes := #[{ name := "c", op := .neAct (.act .copy) none 0, inputs := #[0], outputs := #[(1, ty)] }]
        outputs := #[1]
      }
    }
    let reluProg : AneProgram := {
      graph := {
        target := .h17, inputs := #[(0, "x", ty)]
        nodes := #[{ name := "r", op := .neAct (.act .relu) none 0, inputs := #[0], outputs := #[(1, ty)] }]
        outputs := #[1]
      }
    }
    let lutProg : AneProgram := {
      graph := {
        target := .h17, inputs := #[(0, "x", ty)]
        nodes := #[{ name := "l", op := .neAct (.act (.lut .relu6)) none 0, inputs := #[0], outputs := #[(1, ty)] }]
        outputs := #[1]
      }
    }
    let (_, copyCm) ← compileAneProgram copyProg .off true
    let (_, reluCm) ← compileAneProgram reluProg .off true
    let (_, lutCm) ← compileAneProgram lutProg .off true

    -- Non-LUT `neOp` tampers (`copy -> relu`, `relu -> copy`, `copy -> lut`) & non-LUT `neScale != 1.0`
    let copyOpOff ← findRegFileOffsetAt copyCm.hwx copyCm.info 0 regNeOp
    let reluOpOff ← findRegFileOffsetAt reluCm.hwx reluCm.info 0 regNeOp
    let wRelu ← encodeWord neActOpLayout #[("noShift", 1), ("relu", 1), ("lut", 0)]
    let wCopy ← encodeWord neActOpLayout #[("noShift", 1), ("relu", 0), ("lut", 0)]
    let wLut ← encodeWord neActOpLayout #[("noShift", 1), ("relu", 0), ("lut", 1)]
    expectRejectedWith "tampered neOp (copy -> relu)" "expected neOp (noShift=1, lut=0, relu=0)"
      copyProg (← putU32LE copyCm.hwx copyOpOff wRelu) copyCm.info
    expectRejectedWith "tampered neOp (copy -> lut)" "expected neOp (noShift=1, lut=0, relu=0)"
      copyProg (← putU32LE copyCm.hwx copyOpOff wLut) copyCm.info
    expectRejectedWith "tampered neOp (relu -> copy)" "expected standalone NE activation task"
      reluProg (← putU32LE reluCm.hwx reluOpOff wCopy) reluCm.info
    expectRejectedWith "tampered neOp (relu -> lut)" "expected neOp (noShift=1, lut=0, relu=1)"
      reluProg (← putU32LE reluCm.hwx reluOpOff wLut) reluCm.info

    let reluScOff ← findRegFileOffsetAt reluCm.hwx reluCm.info 0 regNeScale
    expectRejectedWith "tampered non-LUT neScale (2.0)" "expected neScale = 1.0"
      reluProg (← putU32LE reluCm.hwx reluScOff 0x4000) reluCm.info

    -- Standalone NE-Act register-set tampers: missing `regNeOp`, extra `regPeOp` on `relu`,
    -- extra `regScalarBias` on non-shifted LUT, and enabled `regSrc2Cfg` on NE-Act
    let emitSingleCm (cm : CompiledMachineProgram) (modTd : TaskDesc → TaskDesc) :
        Except String (ByteArray × HwxInfo) := do
      let txt ← readSlice cm.hwx cm.info.textSection.offset.toNat cm.info.textSection.size.toNat
      let ts ← decodeTaskStream cm.info.target txt
      let td0 ← rebuildTaskDesc ts[0]! 1
      let kern? ← match cm.info.kernelSection with
        | some kSec => some <$> readSlice cm.hwx kSec.offset.toNat kSec.size.toNat
        | none => pure none
      let em ← emitProgram {
        target := cm.machine.target, surfaces := cm.machine.allSurfaces,
        tasks := #[modTd td0], kernel := kern?, scratch := none,
        constants := zeroBytes textConstBytes, ident := some "vane"
      }
      pure (em.hwx, em.info)

    let (missNeOpHwx, missNeOpInfo) ← emitSingleCm reluCm fun td =>
      { td with plainWrites := td.plainWrites.filter (·.byteAddr != regNeOp) }
    expectRejectedWith "missing regNeOp on NE-Act" "missing register neOp"
      reluProg missNeOpHwx missNeOpInfo

    let (extraPeOnReluHwx, extraPeOnReluInfo) ← emitSingleCm reluCm fun td =>
      { td with plainWrites := td.plainWrites.push { byteAddr := regPeOp, value := peOpAbsValue } }
    expectRejectedWith "extra regPeOp on relu NE-Act" "outside allowed one-source register set"
      reluProg extraPeOnReluHwx extraPeOnReluInfo

    let (extraSbOnLutHwx, extraSbOnLutInfo) ← emitSingleCm lutCm fun td =>
      { td with plainWrites := td.plainWrites.push { byteAddr := regScalarBias, value := 0x3c00 } }
    expectRejectedWith "extra regScalarBias on non-shifted LUT" "outside allowed one-source register set"
      lutProg extraSbOnLutHwx extraSbOnLutInfo

    let (enSrc2NeActHwx, enSrc2NeActInfo) ← emitSingleCm reluCm fun td =>
      { td with
        plainWrites := (td.plainWrites.filter (·.byteAddr != regSrc2Cfg)).push
          { byteAddr := regSrc2Cfg, value := src2CfgEnabledValue } }
    expectRejectedWith "enabled src2Cfg on NE-Act" "unexpected enabled second source port"
      reluProg enSrc2NeActHwx enSrc2NeActInfo

    -- Binary `rev=false` HWX vs `rev=true` prog mismatch + swapped src1/src2 BAR slots
    let dx : TensorDims := { c := 3, h := 1, w := 5 }
    let dz : TensorDims := { c := 1, h := 4, w := 1 }
    let dout := bcastDims dx dz
    let subProgF : AneProgram := {
      graph := {
        target := .h16, inputs := #[(0, "x", mkTy dx), (1, "z", mkTy dz)]
        nodes := #[{ name := "s", op := .pe (.binary .sub false) none, inputs := #[0, 1], outputs := #[(2, mkTy dout)] }]
        outputs := #[2]
      }
    }
    let subProgT : AneProgram := {
      graph := {
        target := .h16, inputs := #[(0, "x", mkTy dx), (1, "z", mkTy dz)]
        nodes := #[{ name := "s", op := .pe (.binary .sub true) none, inputs := #[0, 1], outputs := #[(2, mkTy dout)] }]
        outputs := #[2]
      }
    }
    let (_, subCmF) ← compileAneProgram subProgF .off true
    expectRejectedWith "binary rev=false HWX against rev=true prog" "src1 broadcast dims"
      subProgT subCmF.hwx subCmF.info

    let subEqProg : AneProgram := {
      graph := {
        target := .h17, inputs := #[(0, "x", ty), (1, "z", ty)]
        nodes := #[{ name := "s", op := .pe (.binary .sub false) none, inputs := #[0, 1], outputs := #[(2, ty)] }]
        outputs := #[2]
      }
    }
    let (_, subEqCm) ← compileAneProgram subEqProg .off true
    let (swapBarHwx, swapBarInfo) ← emitSingleCm subEqCm fun td =>
      { td with
        barWrites := td.barWrites.map fun br =>
          if br.baseByteAddr == regSrc1BaseLo then { br with barSlot := 7 }
          else if br.baseByteAddr == regSrc2BaseLo then { br with barSlot := 6 }
          else br }
    expectRejectedWith "swapped src1/src2 BAR slots on binary PE" "source 1 port region mismatch"
      subEqProg swapBarHwx swapBarInfo
  ))

  -- 6. Positive: Native fp16 NE conv matrix on H16 & H17 (all geometries, strides, padding,
  --    dense/dw, sparse with -0.0, Cout=1 scalarBias, biasInKernel, relu, fused LUTs, Q15.16 edges)
  let mkF16Bytes (count seed : Nat) (sparseZeros : Bool := false) : ByteArray :=
    let pal : Array UInt16 :=
      if sparseZeros then
        #[0x0000, 0x8000, 0x3c00, 0x0000, 0xbc00, 0x8000, 0x3800, 0x0000, 0xb800, 0x3400, 0x0000, 0x4000]
      else
        #[0x3c00, 0xbc00, 0x3800, 0xb800, 0x3400, 0xb400, 0x4000, 0xc000, 0x0000, 0x8000, 0x0001, 0x3e00]
    Id.run do
      let mut out := ByteArray.emptyWithCapacity (2 * count)
      for i in [:count] do
        let w := pal.getD ((i * 7 + seed * 3) % pal.size) 0x3c00
        out := out.push (w &&& 0xff).toUInt8
        out := out.push ((w >>> 8) &&& 0xff).toUInt8
      return out

  let mkSingleConvProg (tgt : Target) (inD outD : TensorDims)
      (kh kw sh sw : Nat) (pad : PadMode) (mode : ConvMode)
      (withBias : Bool) (act : ConvActivation) (seed : Nat)
      (sparseZeros : Bool := false) (placement : EdgePlacementMode := .auto) : AneProgram :=
    let isDw := !(kh == 1 && kw == 1 && sh == 1 && sw == 1) && mode == .depthwise && inD.c > 1
    let cinW := if isDw then 1 else inD.c
    let wBytes := mkF16Bytes (outD.c * cinW * kh * kw) seed sparseZeros
    let b? := if withBias then some (mkF16Bytes outD.c (seed + 19)) else none
    {
      graph := {
        target := tgt
        inputs := #[(0, "x", mkTy inD)]
        nodes := #[{
          name := "conv0"
          op := .neConv kh kw sh sw pad mode inD.c outD.c (.fp16 wBytes) b? act none 0 "conv0"
          inputs := #[0]
          outputs := #[(1, mkTy outD)]
        }]
        outputs := #[1]
      }
      defaultPlacement := placement
    }

  tasks := tasks.push (fun () => checkOk "v2-dag positive: native fp16 NE conv matrix (1x1..7x7, dense/dw, strides, sparse -0.0, Cout=1, bias, relu, fused LUT, Q15.16 edges) on H16 & H17" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      let tname := tgt.name
      -- 1x1 dense: none, bias, relu, fused LUTs (relu6, clip, abs), Cout=1 scalarBias
      checks := checks.push fun () => do
        let _ ← checkDagEndToEnd s!"{tname}/conv1x1-none"
          (mkSingleConvProg tgt { c := 4, h := 4, w := 8 } { c := 6, h := 4, w := 8 } 1 1 1 1 .same .dense false .none 1) 1
        let _ ← checkDagEndToEnd s!"{tname}/conv1x1-bias-relu"
          (mkSingleConvProg tgt { c := 4, h := 4, w := 8 } { c := 6, h := 4, w := 8 } 1 1 1 1 .same .dense true .relu 2) 2
        let _ ← checkDagEndToEnd s!"{tname}/conv1x1-bias-relu6"
          (mkSingleConvProg tgt { c := 4, h := 4, w := 8 } { c := 6, h := 4, w := 8 } 1 1 1 1 .same .dense true (.lut .relu6) 3) 3
        let _ ← checkDagEndToEnd s!"{tname}/conv1x1-bias-clip"
          (mkSingleConvProg tgt { c := 4, h := 4, w := 8 } { c := 6, h := 4, w := 8 } 1 1 1 1 .same .dense true (.lut (.clip (-1.5) 2.5)) 4) 4
        let _ ← checkDagEndToEnd s!"{tname}/conv1x1-bias-abs"
          (mkSingleConvProg tgt { c := 4, h := 4, w := 8 } { c := 6, h := 4, w := 8 } 1 1 1 1 .same .dense true (.lut .abs) 5) 5
        let _ ← checkDagEndToEnd s!"{tname}/conv1x1-cout1-scalarBias"
          (mkSingleConvProg tgt { c := 4, h := 4, w := 8 } { c := 1, h := 4, w := 8 } 1 1 1 1 .same .dense true .relu 6) 6
      -- 3x3 s=1/2 dense & depthwise (including sparse 3x3 s=2 with -0.0 weights!)
      checks := checks.push fun () => do
        let _ ← checkDagEndToEnd s!"{tname}/conv3x3-s1-dense-same"
          (mkSingleConvProg tgt { c := 4, h := 6, w := 8 } { c := 4, h := 6, w := 8 } 3 3 1 1 .same .dense true .relu 10) 10
        let _ ← checkDagEndToEnd s!"{tname}/conv3x3-s1-dense-valid"
          (mkSingleConvProg tgt { c := 4, h := 6, w := 8 } { c := 4, h := 4, w := 6 } 3 3 1 1 .valid .dense true (.lut .relu6) 11) 11
        let _ ← checkDagEndToEnd s!"{tname}/conv3x3-s1-dense-strip"
          (mkSingleConvProg tgt { c := 4, h := 6, w := 8 } { c := 4, h := 5, w := 8 } 3 3 1 1 (.strip 0 1) .dense false .none 12) 12
        let _ ← checkDagEndToEnd s!"{tname}/conv3x3-s2-dense-sparse-negzero"
          (mkSingleConvProg tgt { c := 4, h := 8, w := 8 } { c := 6, h := 4, w := 4 } 3 3 2 2 .same .dense true .none 13 true) 13
        let _ ← checkDagEndToEnd s!"{tname}/conv3x3-s1-dw"
          (mkSingleConvProg tgt { c := 6, h := 6, w := 8 } { c := 6, h := 6, w := 8 } 3 3 1 1 .same .depthwise true .relu 14) 14
        let _ ← checkDagEndToEnd s!"{tname}/conv3x3-s2-dw"
          (mkSingleConvProg tgt { c := 6, h := 8, w := 8 } { c := 6, h := 4, w := 4 } 3 3 2 2 .same .depthwise true (.lut .relu6) 15) 15
        let _ ← checkDagEndToEnd s!"{tname}/conv3x3-cout1-scalarBias"
          (mkSingleConvProg tgt { c := 4, h := 6, w := 8 } { c := 1, h := 6, w := 8 } 3 3 1 1 .same .dense true .none 16) 16
      -- Rectangular 5x5, 7x7 s=(2,2) stem, 1x7, 7x1, 2x2 valid (cropped s=2), asym strides (2,1) & (1,2)
      checks := checks.push fun () => do
        let _ ← checkDagEndToEnd s!"{tname}/conv5x5-s1-same"
          (mkSingleConvProg tgt { c := 3, h := 7, w := 8 } { c := 4, h := 7, w := 8 } 5 5 1 1 .same .dense true .relu 20) 20
        let _ ← checkDagEndToEnd s!"{tname}/conv7x7-s2-stem-small"
          (mkSingleConvProg tgt { c := 3, h := 16, w := 16 } { c := 8, h := 8, w := 8 } 7 7 2 2 (.explicit 3 3 3 3) .dense true .relu 21) 21
        let _ ← checkDagEndToEnd s!"{tname}/conv1x7-same"
          (mkSingleConvProg tgt { c := 4, h := 5, w := 9 } { c := 4, h := 5, w := 9 } 1 7 1 1 .same .dense true .none 22) 22
        let _ ← checkDagEndToEnd s!"{tname}/conv7x1-same"
          (mkSingleConvProg tgt { c := 4, h := 9, w := 5 } { c := 4, h := 9, w := 5 } 7 1 1 1 .same .dense false (.lut .abs) 23) 23
        let _ ← checkDagEndToEnd s!"{tname}/conv2x2-valid-s1"
          (mkSingleConvProg tgt { c := 4, h := 6, w := 8 } { c := 4, h := 5, w := 7 } 2 2 1 1 .valid .dense true .none 24) 24
        -- Cropped stride-2 consumer: H=9, W=9, kh=kw=2, sy=sx=2, valid -> Ho=Wo=4, hinReg=8 < 9, winReg=8 < 9
        let _ ← checkDagEndToEnd s!"{tname}/conv2x2-valid-s2-cropped"
          (mkSingleConvProg tgt { c := 4, h := 9, w := 9 } { c := 4, h := 4, w := 4 } 2 2 2 2 .valid .dense true .relu 25) 25
        let _ ← checkDagEndToEnd s!"{tname}/conv3x3-asym-s2x1"
          (mkSingleConvProg tgt { c := 4, h := 8, w := 7 } { c := 4, h := 4, w := 7 } 3 3 2 1 .same .dense true .none 26) 26
        let _ ← checkDagEndToEnd s!"{tname}/conv3x3-asym-s1x2"
          (mkSingleConvProg tgt { c := 4, h := 7, w := 8 } { c := 4, h := 7, w := 4 } 3 3 1 2 .same .dense true .none 27) 27
      -- Full ResNet-50 stem (Cin=3, Cout=64, 224x224, 7x7 s=2 p=3) satisfies MultiDagAneProgram & validateMultiDagHwx
      checks := checks.push fun () => do
        let stemProg := mkSingleConvProg tgt { c := 3, h := 224, w := 224 } { c := 64, h := 112, w := 112 }
          7 7 2 2 (.explicit 3 3 3 3) .dense true .relu 30
        if !MultiDagAneProgram stemProg then
          throw s!"{tname}/resnet50-stem: expected MultiDagAneProgram = true"
        let (_, cmStem) ← compileAneProgram stemProg .off true
        if cmStem.verifySummary.total != 1 then
          throw s!"{tname}/resnet50-stem: expected total=1, got {cmStem.verifySummary.total}"
        validateMultiDagHwx stemProg cmStem.hwx cmStem.info true
      -- Q15.16 edge values (subnormals, overflow 0x7bff, ±Inf, NaN, -32768.0 bias 0xf800)
      checks := checks.push fun () => do
        let edgeW : Array UInt16 := #[
          0x0001, 0x8001, 0x7bff, 0xfbff, 0x7c00, 0xfc00, 0x7e00, 0xfe00,
          0x3c00, 0xbc00, 0x0000, 0x8000, 0x5640, 0xd640, 0x03ff, 0x83ff
        ]
        let mut wBs := ByteArray.emptyWithCapacity (2 * edgeW.size)
        for u in edgeW do
          wBs := wBs.push (u &&& 0xff).toUInt8
          wBs := wBs.push ((u >>> 8) &&& 0xff).toUInt8
        let edgeB : Array UInt16 := #[0xf800, 0x7bff, 0x7c00, 0x7e00]
        let mut bBs := ByteArray.emptyWithCapacity (2 * edgeB.size)
        for u in edgeB do
          bBs := bBs.push (u &&& 0xff).toUInt8
          bBs := bBs.push ((u >>> 8) &&& 0xff).toUInt8
        let dEdge : TensorDims := { c := 4, h := 3, w := 6 }
        let edgeProg : AneProgram := {
          graph := {
            target := tgt
            inputs := #[(0, "x", mkTy dEdge)]
            nodes := #[{
              name := "conv_edge"
              op := .neConv 1 1 1 1 .same .dense 4 4 (.fp16 wBs) (some bBs) .none none 0 "conv_edge"
              inputs := #[0]
              outputs := #[(1, mkTy dEdge)]
            }]
            outputs := #[1]
          }
        }
        let _ ← checkDagEndToEnd s!"{tname}/conv1x1-q15-edges" edgeProg 31
    runChecks parallel checks
  ))

  -- 7. Positive: Mixed NE Conv + PE + NE Act multi-task DAGs (L2 SRAM & BAR 3 scratch,
  --    residual skip, depthwise-separable, live-interval reuse, cropped stride-2 consumer)
  tasks := tasks.push (fun () => checkOk "v2-dag positive: mixed Conv + PE + NE Act multi-task DAGs (residual, dw-sep, L2 & BAR 3 reuse, cropped consumer) on H16 & H17" (do
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      let tname := tgt.name
      for place in #[EdgePlacementMode.l2, EdgePlacementMode.dram] do
        let pname := reprStr place
        -- (a) Residual block: x -> Conv 3x3 (bias, relu) -> Conv 3x3 (bias) -> PE add(., x) -> NE Act relu6
        checks := checks.push fun () => do
          let d : TensorDims := { c := 4, h := 6, w := 8 }
          let ty := mkTy d
          let w1 := mkF16Bytes (4 * 4 * 9) 41
          let b1 := mkF16Bytes 4 42
          let w2 := mkF16Bytes (4 * 4 * 9) 43
          let b2 := mkF16Bytes 4 44
          let resDag : AneProgram := {
            graph := {
              target := tgt
              inputs := #[(0, "x", ty)]
              nodes := #[
                { name := "c1", op := .neConv 3 3 1 1 .same .dense 4 4 (.fp16 w1) (some b1) .relu none 0 "c1",
                  inputs := #[0], outputs := #[(1, ty)] },
                { name := "c2", op := .neConv 3 3 1 1 .same .dense 4 4 (.fp16 w2) (some b2) .none none 0 "c2",
                  inputs := #[1], outputs := #[(2, ty)] },
                { name := "add", op := .pe (.binary .add false) none, inputs := #[2, 0], outputs := #[(3, ty)] },
                { name := "act", op := .neAct (.act (.lut .relu6)) none 0, inputs := #[3], outputs := #[(4, ty)] }
              ]
              outputs := #[4]
            }
            defaultPlacement := place
          }
          let _ ← checkDagEndToEnd s!"{tname}/{pname}/residual-block" resDag 45
        -- (b) Depthwise-separable + live-interval reuse chain:
        --     x -> Conv 3x3 dw (relu) -> Conv 1x1 (bias, lut relu6) -> PE abs -> Conv 1x1 (bias)
        checks := checks.push fun () => do
          let d : TensorDims := { c := 4, h := 6, w := 8 }
          let ty := mkTy d
          let wDw := mkF16Bytes (4 * 1 * 9) 51
          let bDw := mkF16Bytes 4 52
          let wPw1 := mkF16Bytes (6 * 4 * 1) 53
          let bPw1 := mkF16Bytes 6 54
          let dMid : TensorDims := { c := 6, h := 6, w := 8 }
          let tyMid := mkTy dMid
          let wPw2 := mkF16Bytes (4 * 6 * 1) 55
          let bPw2 := mkF16Bytes 4 56
          let dwSepDag : AneProgram := {
            graph := {
              target := tgt
              inputs := #[(0, "x", ty)]
              nodes := #[
                { name := "dw", op := .neConv 3 3 1 1 .same .depthwise 4 4 (.fp16 wDw) (some bDw) .relu none 0 "dw",
                  inputs := #[0], outputs := #[(1, ty)] },
                { name := "pw1", op := .neConv 1 1 1 1 .same .dense 4 6 (.fp16 wPw1) (some bPw1) (.lut .relu6) none 0 "pw1",
                  inputs := #[1], outputs := #[(2, tyMid)] },
                { name := "abs", op := .pe (.unary .abs) none, inputs := #[2], outputs := #[(3, tyMid)] },
                { name := "pw2", op := .neConv 1 1 1 1 .same .dense 6 4 (.fp16 wPw2) (some bPw2) .none none 0 "pw2",
                  inputs := #[3], outputs := #[(4, ty)] }
              ]
              outputs := #[4]
            }
            defaultPlacement := place
          }
          let _ ← checkDagEndToEnd s!"{tname}/{pname}/dw-sep-reuse" dwSepDag 57
      -- (c) Cropped stride-2 consumer over BAR 3 scratch (MemoryPlan forces .dram when cropped):
      --     x (9x9) -> PE abs -> Conv 2x2 valid s=(2,2) (hinReg=8 < 9, winReg=8 < 9) -> NE Act relu
      checks := checks.push fun () => do
        let dIn : TensorDims := { c := 4, h := 9, w := 9 }
        let dOut : TensorDims := { c := 4, h := 4, w := 4 }
        let w2x2 := mkF16Bytes (4 * 4 * 4) 61
        let b2x2 := mkF16Bytes 4 62
        let croppedDag : AneProgram := {
          graph := {
            target := tgt
            inputs := #[(0, "x", mkTy dIn)]
            nodes := #[
              { name := "abs", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, mkTy dIn)] },
              { name := "c2x2", op := .neConv 2 2 2 2 .valid .dense 4 4 (.fp16 w2x2) (some b2x2) .none none 0 "c2x2",
                inputs := #[1], outputs := #[(2, mkTy dOut)] },
              { name := "relu", op := .neAct (.act .relu) none 0, inputs := #[2], outputs := #[(3, mkTy dOut)] }
            ]
            outputs := #[3]
          }
          defaultPlacement := .auto
        }
        let _ ← checkDagEndToEnd s!"{tname}/cropped-s2-consumer" croppedDag 63
    runChecks parallel checks
  ))

  -- 8. Negative tamper tests for NE Conv: flip weight (dense & sparse), biasInKernel, scalarBias,
  --    wide3x3=1, convCfg (pl/pt/sx/kh), fused LUT byte, neOp (relu), chunk slot offset
  tasks := tasks.push (fun () => checkOk "v2-dag negative: validateMultiDagHwx rejects every NE conv tamper class" (do
    -- Fixture 1: Dense 3x3 s=1 with bias & relu (H17)
    let progDense := mkSingleConvProg .h17 { c := 4, h := 6, w := 8 } { c := 4, h := 6, w := 8 }
      3 3 1 1 .same .dense true .relu 71
    let (_, cmDense) ← compileAneProgram progDense .off true
    let some kSecDense := cmDense.info.kernelSection | throw "missing __KERN_0 in cmDense"
    -- (8a) Flip a dense weight byte in __KERN_0 (after 8-byte bias block at offset 64+)
    let wOff := kSecDense.offset.toNat + 64
    let badDenseW := cmDense.hwx.set! wOff (cmDense.hwx.get! wOff ^^^ 0x3c)
    expectRejectedWith "neConv dense weight flip" "decoded NE conv weights mismatch"
      progDense badDenseW (← validateHwx badDenseW)
    -- (8b) Flip a biasInKernel byte in __KERN_0 (at offset 0)
    let bOff := kSecDense.offset.toNat
    let badDenseB := cmDense.hwx.set! bOff (cmDense.hwx.get! bOff ^^^ 0x3c)
    expectRejectedWith "neConv biasInKernel flip" "decoded NE conv bias mismatch"
      progDense badDenseB (← validateHwx badDenseB)
    -- (8c) Flip wide3x3 = 1 in regNeCommon (bit 27)
    let neComOff ← findRegFileOffsetAt cmDense.hwx cmDense.info 0 regNeCommon
    let oldNeCom ← readU32LE cmDense.hwx neComOff
    let badWide3x3 ← putU32LE cmDense.hwx neComOff (oldNeCom ||| ((1 : UInt32) <<< 27))
    expectRejectedWith "neConv wide3x3=1" "wide3x3=0"
      progDense badWide3x3 cmDense.info
    -- (8d) Tamper convCfg (pl, pt, sx, kh)
    let convCfgOff ← findRegFileOffsetAt cmDense.hwx cmDense.info 0 regConvCfg
    let badCfgPl ← encodeWord convCfgLayout
      #[("kw", 3), ("kh", 3), ("sx", 1), ("sy", 1), ("pl", 0), ("pt", 1), ("hx", 1), ("vy", 1)]
    expectRejectedWith "neConv convCfg pl tamper" "NE convCfg"
      progDense (← putU32LE cmDense.hwx convCfgOff badCfgPl) cmDense.info
    let badCfgPt ← encodeWord convCfgLayout
      #[("kw", 3), ("kh", 3), ("sx", 1), ("sy", 1), ("pl", 1), ("pt", 0), ("hx", 1), ("vy", 1)]
    expectRejectedWith "neConv convCfg pt tamper" "NE convCfg"
      progDense (← putU32LE cmDense.hwx convCfgOff badCfgPt) cmDense.info
    let badCfgSx ← encodeWord convCfgLayout
      #[("kw", 3), ("kh", 3), ("sx", 2), ("sy", 1), ("pl", 1), ("pt", 1), ("hx", 1), ("vy", 1)]
    expectRejectedWith "neConv convCfg sx tamper" "NE convCfg"
      progDense (← putU32LE cmDense.hwx convCfgOff badCfgSx) cmDense.info
    let badCfgKh ← encodeWord convCfgLayout
      #[("kw", 3), ("kh", 5), ("sx", 1), ("sy", 1), ("pl", 1), ("pt", 1), ("hx", 1), ("vy", 1)]
    expectRejectedWith "neConv convCfg kh tamper" "NE convCfg"
      progDense (← putU32LE cmDense.hwx convCfgOff badCfgKh) cmDense.info
    -- (8e) Tamper neOp (flip relu bit 16 off)
    let neOpOff ← findRegFileOffsetAt cmDense.hwx cmDense.info 0 regNeOp
    let oldNeOp ← readU32LE cmDense.hwx neOpOff
    let badNeOp ← putU32LE cmDense.hwx neOpOff (oldNeOp &&& (~~~((1 : UInt32) <<< 16)))
    expectRejectedWith "neConv neOp relu tamper" "expected NE conv post-op relu"
      progDense badNeOp cmDense.info
    -- (8f) Tamper chunk slot offset (`regChunkOffset 0`)
    let chunkOffAddr ← findRegFileOffsetAt cmDense.hwx cmDense.info 0 (regChunkOffset 0)
    let oldChunkOff ← readU32LE cmDense.hwx chunkOffAddr
    let badChunkOff ← putU32LE cmDense.hwx chunkOffAddr (oldChunkOff + 64)
    expectRejectedWith "neConv chunk offset tamper" "NE conv"
      progDense badChunkOff cmDense.info

    -- Fixture 2: Sparse 3x3 s=(2,2) dense conv -> flip a byte in the sparse weight payload
    let progSparse := mkSingleConvProg .h17 { c := 4, h := 8, w := 8 } { c := 4, h := 4, w := 4 }
      3 3 2 2 .same .dense true .none 72 true
    let (_, cmSparse) ← compileAneProgram progSparse .off true
    let some kSecSparse := cmSparse.info.kernelSection | throw "missing __KERN_0 in cmSparse"
    let spOff := kSecSparse.offset.toNat + 64
    let badSparseW := cmSparse.hwx.set! spOff (cmSparse.hwx.get! spOff ^^^ 0x55)
    expectRejectedWith "neConv sparse weight flip" "NE conv"
      progSparse badSparseW (← validateHwx badSparseW)

    -- Fixture 3: Cout = 1 (`scalarBias`) -> flip regScalarBias
    let progScBias := mkSingleConvProg .h17 { c := 4, h := 4, w := 8 } { c := 1, h := 4, w := 8 }
      1 1 1 1 .same .dense true .none 73
    let (_, cmScBias) ← compileAneProgram progScBias .off true
    let scBiasOff ← findRegFileOffsetAt cmScBias.hwx cmScBias.info 0 regScalarBias
    let oldScBias ← readU32LE cmScBias.hwx scBiasOff
    let badScBias ← putU32LE cmScBias.hwx scBiasOff (oldScBias ^^^ 0x3c00)
    expectRejectedWith "neConv scalarBias flip" "decoded NE conv bias mismatch"
      progScBias badScBias cmScBias.info

    -- Fixture 4a: Fused PWL LUT (`relu6`, multi-group Cout=4) -> flip a LUT byte in group 0 only
    let progLut := mkSingleConvProg .h17 { c := 4, h := 4, w := 8 } { c := 4, h := 4, w := 8 }
      1 1 1 1 .same .dense true (.lut .relu6) 74
    let (_, cmLut) ← compileAneProgram progLut .off true
    let some kSecLut := cmLut.info.kernelSection | throw "missing __KERN_0 in cmLut"
    let lutByteOff := kSecLut.offset.toNat + 2
    let badLut := cmLut.hwx.set! lutByteOff (cmLut.hwx.get! lutByteOff ^^^ 0x11)
    expectRejectedWith "neConv fused LUT cross-group divergence" "fused LUT in group 1 differs from earlier group"
      progLut badLut (← validateHwx badLut)

    -- Fixture 4b: Fused PWL LUT (`relu6`, single-group Cout=1) -> flip a LUT byte to trigger decoded LUT mismatch
    let progLut1 := mkSingleConvProg .h17 { c := 4, h := 4, w := 8 } { c := 1, h := 4, w := 8 }
      1 1 1 1 .same .dense true (.lut .relu6) 75
    let (_, cmLut1) ← compileAneProgram progLut1 .off true
    let some kSecLut1 := cmLut1.info.kernelSection | throw "missing __KERN_0 in cmLut1"
    let lutByteOff1 := kSecLut1.offset.toNat + 2
    let badLut1 := cmLut1.hwx.set! lutByteOff1 (cmLut1.hwx.get! lutByteOff1 ^^^ 0x11)
    expectRejectedWith "neConv fused LUT byte flip" "decoded NE conv fused LUT or neScale mismatch"
      progLut1 badLut1 (← validateHwx badLut1)
  ))

  -- 9. Positive: Silicon-verified Q15.16 NE MAC edge-case unit tests (ne-conv-nm.md §1.1–1.4)
  tasks := tasks.push (fun () => checkOk "v2-dag positive: Q15.16 NE MAC edge cases (uniform expRaw=31 decode, sticky Inf absorption, ±Inf finalization)" (do
    let expectU16 (label : String) (got want : UInt16) : Except String Unit :=
      if got != want then throw s!"{label}: got 0x{Nat.toDigits 16 got.toNat |> String.ofList}, want 0x{Nat.toDigits 16 want.toNat |> String.ofList}"
      else pure ()
    let expectAcc (label : String) (got want : MacAcc) : Except String Unit :=
      if got != want then throw s!"{label}: got {repr got}, want {repr want}"
      else pure ()
    -- (a) Uniform expRaw=31 decoding as e=+16 in macProd
    expectU16 "macProd 0x0001 0x7c00" (q15ToFp16 (macProd 0x0001 0x7c00)) 0x1c00
    expectU16 "macProd 0x0001 0x7e00" (q15ToFp16 (macProd 0x0001 0x7e00)) 0x1e00
    expectU16 "macProd 0x03ff 0x7fff" (q15ToFp16 (macProd 0x03ff 0x7fff)) 0x47fd
    expectAcc "macProd 0x3800 0x7c00 overflows to posInf"
      (macProd 0x3800 0x7c00) { val := 0, posInf := true, negInf := false }
    expectAcc "biasToQ15 0x7c00 overflows to posInf"
      (biasToQ15 0x7c00) { val := 0, posInf := true, negInf := false }
    expectAcc "biasToQ15 0xffff overflows to negInf"
      (biasToQ15 0xffff) { val := 0, posInf := false, negInf := true }
    -- (b) Sticky Inf absorbs finite operands and never triggers opposite-sign overflow
    let neg16384 := macProd 0x3c00 0xf400 -- -16384.0 = -1073741824 in Q15.16
    let posInfAcc : MacAcc := { val := 0, posInf := true, negInf := false }
    let afterNegs := macAdd (macAdd (macAdd posInfAcc neg16384) neg16384) neg16384
    expectAcc "macAdd posInf + 3x(-16384.0) stays posInf" afterNegs posInfAcc
    expectU16 "q15ToFp16 after posInf + 3x(-16384.0)" (q15ToFp16 afterNegs) 0x7c00
    let directAbsorb := macAdd { val := -2000000000, posInf := true, negInf := false }
      { val := -2000000000, posInf := false, negInf := false }
    expectAcc "macAdd sticky posInf + large negative finite stays posInf" directAbsorb posInfAcc
    let pos16384 := macProd 0x3c00 0x7400
    let negInfAcc : MacAcc := { val := 0, posInf := false, negInf := true }
    let afterPos := macAdd (macAdd (macAdd negInfAcc pos16384) pos16384) pos16384
    expectAcc "macAdd negInf + 3x(+16384.0) stays negInf" afterPos negInfAcc
    expectU16 "q15ToFp16 after negInf + 3x(+16384.0)" (q15ToFp16 afterPos) 0xfc00
    -- (c) Sticky Inf finalization in q15ToFp16
    expectU16 "q15ToFp16 posInf" (q15ToFp16 { val := 0, posInf := true, negInf := false }) 0x7c00
    expectU16 "q15ToFp16 negInf" (q15ToFp16 { val := 0, posInf := false, negInf := true }) 0xfc00
    expectU16 "q15ToFp16 posInf && negInf" (q15ToFp16 { val := 0, posInf := true, negInf := true }) 0x0000
    -- (d) Barrel-shifter expSum < -16 flush vs expSum >= -16 ties-away-from-zero rounding
    expectAcc "macProd 0x8400 0xb000 (expSum = -17, 0.5 LSB flushed)"
      (macProd 0x8400 0xb000) { val := 0, posInf := false, negInf := false }
    expectAcc "macProd 0x07ff 0x33ff (expSum = -17, ~1.998 LSB flushed)"
      (macProd 0x07ff 0x33ff) { val := 0, posInf := false, negInf := false }
    expectAcc "macProd 0x87ff 0x33ff (expSum = -17, negative ~1.998 LSB flushed)"
      (macProd 0x87ff 0x33ff) { val := 0, posInf := false, negInf := false }
    expectAcc "macProd 0x0800 0x33ff (expSum = -16, kept and rounded to +2)"
      (macProd 0x0800 0x33ff) { val := 2, posInf := false, negInf := false }
    expectAcc "macProd 0x0200 0x3400 (expSum = -16, subnormal 0.5 LSB rounded to +1)"
      (macProd 0x0200 0x3400) { val := 1, posInf := false, negInf := false }
    expectAcc "macProd 0x0001 0x5800 (expSum = -7, tiny subnormal 0.5 LSB rounded to +1)"
      (macProd 0x0001 0x5800) { val := 1, posInf := false, negInf := false }
  ))

  runTasks parallel tasks

end BackendDagTests