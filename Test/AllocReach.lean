module

public import Test.Harness
import Vane.Reach

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Sections
open Vane.Register
open Vane.Tiling
open Vane.Program
open Vane.Verify
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.Conv
open Vane.View
open Vane.Matmul

public def runAllocReachTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- =========================================================================
  -- Milestone 4: Vane.Alloc & Vane.Reach Unit Tests
  -- =========================================================================

  tasks := tasks.push (fun () => checkOk "m4 unit: Vane.Alloc overlapping disjointness, reuse, capacity, 64B alignment" (do
    -- 4 buffers: b0 [0,1], b1 [1,2], b2 [2,3], b3 [0,3] (skip connection live across all)
    let bufs : List Vane.Alloc.LiveBuf := [
      { id := 0, bytes := 1024, first := 0, last := 1, priority := 1 },
      { id := 1, bytes := 1024, first := 1, last := 2, priority := 1 },
      { id := 2, bytes := 1024, first := 2, last := 3, priority := 1 },
      { id := 3, bytes := 2048, first := 0, last := 3, priority := 3 }
    ]
    let placed := Vane.Alloc.allocate true bufs
    if placed.length != 4 then throw s!"expected 4 placed buffers, got {placed.length}"
    for p in placed do
      if p.base % 64 != 0 then throw s!"buffer {p.id} base {p.base} not 64B aligned"
    -- Total sum is 5120B, but b0 [0,1] and b2 [2,3] don't overlap so topOf must reuse space (<= 4096B)
    let top := Vane.Alloc.topOf placed
    if top > 4096 then throw s!"expected reuse top <= 4096, got {top}"
    -- Pairwise disjoint whenever live intervals overlap
    for a in placed do
      for b in placed do
        if a.id != b.id && a.first <= b.last && b.first <= a.last then
          if a.base < b.hi && b.base < a.hi then
            throw s!"overlapping live buffers {a.id} and {b.id}"
    -- findFreeOffset places cleanly and returns none when full
    let occ := Vane.Alloc.liveAt placed 1
    match Vane.Alloc.findFreeOffset occ 512 (2 * 1024 * 1024) with
    | none => throw "findFreeOffset unexpectedly returned none"
    | some off =>
      if off % 64 != 0 then throw s!"findFreeOffset {off} not 64B aligned"
      for r in occ do
        if off < r.hi && r.base < off + 512 then
          throw s!"findFreeOffset {off} overlapped live range [{r.base}, {r.hi})"
    match Vane.Alloc.findFreeOffset [{ base := 0, bytes := 2 * 1024 * 1024 }] 64 (2 * 1024 * 1024) with
    | some off => throw s!"expected none when L2 full, got {off}"
    | none => pure ()
  ))

  tasks := tasks.push (fun () => checkOk "m4 unit: Vane.Reach DAG transitive closure (diamond, chain, disconnected)" (do
    -- 5-node DAG: 0->1, 0->2, 1->3, 2->3; node 4 isolated
    let step : Nat → Nat → Bool
      | 0, 1 => true
      | 0, 2 => true
      | 1, 3 => true
      | 2, 3 => true
      | _, _ => false
    let tbl := Vane.Reach.reachTable step 5
    if !(Vane.Reach.reachB tbl 0 3) then throw "expected reachB 0 3 = true"
    if !(Vane.Reach.reachB tbl 0 1) then throw "expected reachB 0 1 = true"
    if Vane.Reach.reachB tbl 1 2 then throw "expected reachB 1 2 = false"
    if Vane.Reach.reachB tbl 3 0 then throw "expected reachB 3 0 = false"
    if Vane.Reach.reachB tbl 0 4 then throw "expected reachB 0 4 = false"
    if Vane.Reach.reachB tbl 2 2 then throw "expected reachB 2 2 = false"
    pure ()
  ))

  -- =========================================================================
  -- Milestone 4: End-to-End Multi-Task Graph Compilation (H17 & H16)
  -- =========================================================================

  let mkGraphW1x1 (cin cout : Nat) (seed : Nat := 1) : ByteArray := Id.run do
    let mut b := ByteArray.empty
    for o in [:cout] do
      for i in [:cin] do
        let v := if (o + i + seed) % 3 == 0 then 0x3800 else 0x3400 -- 0.5 or 0.25
        b := pushU16LE b v
    return b

  let mkGraphW3x3 (cin cout : Nat) (dw : Bool := false) : ByteArray := Id.run do
    let k := if dw then cout * 9 else cout * cin * 9
    let mut b := ByteArray.empty
    for i in [:k] do
      b := pushU16LE b (if i % 9 == 4 then 0x3c00 else 0x3000)
    return b

  let mkGraphBias (cout : Nat) : ByteArray := Id.run do
    let mut b := ByteArray.empty
    for i in [:cout] do
      b := pushU16LE b (if i % 2 == 0 then 0x3400 else 0xb400)
    return b

  let verifyCompiledGraph (g : Vane.Graph.CompiledGraph) (expTasks : Nat) : Except String TaskVerifySummary := do
    if g.taskCount != expTasks then
      throw s!"expected {expTasks} tasks, got {g.taskCount}"
    if g.info.taskStream.taskCount != expTasks then
      throw s!"HWX stream taskCount {g.info.taskStream.taskCount} != {expTasks}"
    validateSections g.hwx g.sections
    let s ← verifyHwxTasksSummary g.hwx g.info (requireKnownTask := true)
    if s.total != expTasks then
      throw s!"verified task count {s.total} != {expTasks}"
    pure s

  -- M4 E2E 1: 2-layer & 4-layer conv chains in L2, DRAM (verifying scratch reuse!), and auto on H17 & H16
  for tgt in #[Target.h17, Target.h16] do
    tasks := tasks.push (fun () => checkOk s!"m4 ({tgt.name}): 4-layer conv chain (1x1+3x3 dense+dw+stride2) in L2, DRAM (with reuse), and auto" (do
      let makeChain (mode : Vane.Graph.EdgePlacementMode) : Vane.Graph.GraphSpec := {
        target := tgt
        defaultPlacement := mode
        inputs := #[{ name := "x", shape := { c := 16, h := 16, w := 16 } }]
        nodes := #[
          { id := "c1", inputs := #["x"], op := .conv1x1 16 16 (mkGraphW1x1 16 16 1) (some (mkGraphBias 16)) .relu },
          { id := "c2", inputs := #["c1"], op := .conv3x3 .depthwise 16 16 1 .same (mkGraphW3x3 16 16 true) none .none },
          { id := "c3", inputs := #["c2"], op := .conv3x3 .dense 16 32 2 .same (mkGraphW3x3 16 32 false) (some (mkGraphBias 32)) .relu },
          { id := "c4", inputs := #["c3"], op := .conv1x1 32 16 (mkGraphW1x1 32 16 2) none .none }
        ]
      }
      -- L2 mode
      let gL2 ← Vane.Graph.compileGraph (makeChain .l2)
      let sL2 ← verifyCompiledGraph gL2 4
      if sL2.neConv != 4 then throw s!"L2 chain: expected 4 conv tasks, got {sL2.neConv}"
      if gL2.scratchBytes != 0 then throw s!"L2 chain: expected 0 scratchBytes, got {gL2.scratchBytes}"

      -- DRAM mode: verify scratch reuse!
      -- Intermediates: c1 [16,16,16] = 16*16*64 = 16384B, c2 [16,16,16] = 16384B, c3 [32,8,8] = 32*8*64 = 16384B
      -- Sum = 49152B, but only 2 buffers are ever live simultaneously (max live = 32768B)!
      let gDram ← Vane.Graph.compileGraph (makeChain .dram)
      let _ ← verifyCompiledGraph gDram 4
      let sumInterm := 16384 + 16384 + 16384
      if gDram.scratchBytes == 0 then throw "DRAM chain: expected scratchBytes > 0"
      if gDram.scratchBytes >= sumInterm then
        throw s!"DRAM chain: expected scratch reuse (< {sumInterm}B), got {gDram.scratchBytes}B"
      if gDram.info.scratchSection.isNone then throw "DRAM chain: missing __DATA,__bss scratch section"

      -- Auto mode
      let gAuto ← Vane.Graph.compileGraph (makeChain .auto)
      let _ ← verifyCompiledGraph gAuto 4
      pure ()
    ))

    -- M4 E2E 2: Mixed NE + PE + standalone LUT pipelines + fused LUT conv
    tasks := tasks.push (fun () => checkOk s!"m4 ({tgt.name}): mixed conv -> pe1 -> lut(silu) -> conv & fused conv+gelu -> pe2(add)" (do
      let spec1 : Vane.Graph.GraphSpec := {
        target := tgt
        defaultPlacement := .auto
        inputs := #[{ name := "x", shape := { c := 16, h := 8, w := 16 } }]
        nodes := #[
          { id := "c1", inputs := #["x"], op := .conv1x1 16 16 (mkGraphW1x1 16 16 3) none .none },
          { id := "p1", inputs := #["c1"], op := .pe1 (.chain (some 0x3800) (some 0x3400) none) },
          { id := "l1", inputs := #["p1"], op := .lut (.lut .silu) },
          { id := "c2", inputs := #["l1"], op := .conv1x1 16 16 (mkGraphW1x1 16 16 4) none .relu }
        ]
      }
      let g1 ← Vane.Graph.compileGraph spec1
      let s1 ← verifyCompiledGraph g1 4
      if s1.neConv != 2 || s1.peOp != 1 || s1.neAct != 1 then
        throw s!"unexpected summary {repr s1}"

      -- Also run same mixed pipeline in DRAM mode (exercises cross-engine DRAM RAW + WAR)
      let g1Dram ← Vane.Graph.compileGraph { spec1 with defaultPlacement := .dram }
      let _ ← verifyCompiledGraph g1Dram 4

      -- Fused conv+LUT -> PE add with skip
      let spec2 : Vane.Graph.GraphSpec := {
        target := tgt
        defaultPlacement := .auto
        inputs := #[{ name := "x", shape := { c := 16, h := 8, w := 16 } }]
        nodes := #[
          { id := "c1", inputs := #["x"], op := .conv1x1 16 16 (mkGraphW1x1 16 16 5) (some (mkGraphBias 16)) (.lut .gelu) },
          { id := "add", inputs := #["c1", "x"], op := .pe2 .add false }
        ]
      }
      let g2 ← Vane.Graph.compileGraph spec2
      let s2 ← verifyCompiledGraph g2 2
      if s2.neConv != 1 || s2.peOp != 1 then
        throw s!"unexpected fused+pe summary {repr s2}"
      pure ()
    ))

    -- M4 E2E 3: Residual blocks (L2, DRAM, hybrid L2+DRAM), 2-input graph, and broadcast skip
    tasks := tasks.push (fun () => checkOk s!"m4 ({tgt.name}): residual block (L2, DRAM, hybrid), 2-input graph, and broadcast skip" (do
      -- Residual: conv3x3 -> conv1x1 -> pe add(c2, x) in L2, DRAM, and hybrid (c1=l2, c2=dram)
      let mkRes (p1 p2 : Option Vane.Graph.EdgePlacementMode) (defP : Vane.Graph.EdgePlacementMode) : Vane.Graph.GraphSpec := {
        target := tgt
        defaultPlacement := defP
        inputs := #[{ name := "x", shape := { c := 16, h := 8, w := 16 } }]
        nodes := #[
          { id := "c1", inputs := #["x"], op := .conv3x3 .dense 16 16 1 .same (mkGraphW3x3 16 16 false) none .relu, outPlacement := p1 },
          { id := "c2", inputs := #["c1"], op := .conv1x1 16 16 (mkGraphW1x1 16 16 6) none .none, outPlacement := p2 },
          { id := "res", inputs := #["c2", "x"], op := .pe2 .add false }
        ]
      }
      let _ ← verifyCompiledGraph (← Vane.Graph.compileGraph (mkRes none none .l2)) 3
      let _ ← verifyCompiledGraph (← Vane.Graph.compileGraph (mkRes none none .dram)) 3
      let gHyb ← Vane.Graph.compileGraph (mkRes (some .l2) (some .dram) .auto)
      let _ ← verifyCompiledGraph gHyb 3
      if !(match gHyb.nodes[0]!.outLocation with | .l2 _ _ => true | _ => false) ||
         !(match gHyb.nodes[1]!.outLocation with | .dram _ _ => true | _ => false) then
        throw "hybrid residual placement mismatch"

      -- Residual where skip is an intermediate node (c0 -> c1 -> add(c1, c0))
      let specSkipInterm : Vane.Graph.GraphSpec := {
        target := tgt
        defaultPlacement := .l2
        inputs := #[{ name := "x", shape := { c := 16, h := 8, w := 16 } }]
        nodes := #[
          { id := "c0", inputs := #["x"], op := .conv1x1 16 16 (mkGraphW1x1 16 16 7) none .relu },
          { id := "c1", inputs := #["c0"], op := .conv1x1 16 16 (mkGraphW1x1 16 16 8) none .none },
          { id := "add", inputs := #["c1", "c0"], op := .pe2 .add false }
        ]
      }
      let _ ← verifyCompiledGraph (← Vane.Graph.compileGraph specSkipInterm) 3
      let _ ← verifyCompiledGraph (← Vane.Graph.compileGraph { specSkipInterm with defaultPlacement := .dram }) 3

      -- 2-network-input graph + broadcast skip [C, 1, 1]
      let spec2In : Vane.Graph.GraphSpec := {
        target := tgt
        defaultPlacement := .auto
        inputs := #[
          { name := "x", shape := { c := 16, h := 8, w := 16 } },
          { name := "z", shape := { c := 16, h := 1, w := 1 } }
        ]
        nodes := #[
          { id := "c1", inputs := #["x"], op := .conv1x1 16 16 (mkGraphW1x1 16 16 9) none .relu },
          { id := "add", inputs := #["c1", "z"], op := .pe2 .add false }
        ]
      }
      let g2In ← Vane.Graph.compileGraph spec2In
      let _ ← verifyCompiledGraph g2In 2
      if g2In.info.surfaces.size != 3 then throw s!"expected 3 surfaces, got {g2In.info.surfaces.size}"
      pure ()
    ))

  -- M4 E2E 4: Auto-spill from L2 to DRAM when simultaneous live tensors exceed 2 MiB
  tasks := tasks.push (fun () => checkOk "m4: auto-spill moves oversized live intermediate from L2 to DRAM scratch" (do
    -- Shape [64, 128, 128]: 1 tensor = 64 * 128 * 256 = 2,097,152B (2 MiB exactly -> ineligible/spilled!)
    -- Use [32, 128, 128]: 1 tensor = 32 * 128 * 256 = 1,048,576B (1 MiB) -> 2 simultaneous live tensors (c0 + c1)
    -- plus staging exceed 2 MiB, forcing auto-spill of at least one to DRAM!
    let specSpill : Vane.Graph.GraphSpec := {
      target := .h17
      defaultPlacement := .auto
      inputs := #[{ name := "x", shape := { c := 32, h := 128, w := 128 } }]
      nodes := #[
        { id := "p0", inputs := #["x"], op := .pe1 .abs },
        { id := "p1", inputs := #["p0"], op := .pe1 (.chain (some 0x3800) none none) },
        { id := "add", inputs := #["p1", "p0"], op := .pe2 .add false }
      ]
    }
    let gSpill ← Vane.Graph.compileGraph specSpill
    let _ ← verifyCompiledGraph gSpill 3
    if gSpill.scratchBytes == 0 then
      throw "expected auto-spill to allocate DRAM scratch > 0"
    let spilledCount := (gSpill.nodes.filter fun nd =>
      match nd.outLocation with | .dram _ _ => true | _ => false).size
    if spilledCount == 0 then
      throw "expected at least one spilled DRAM intermediate"
    pure ()
  ))

  -- M4 E2E 5: PE [DL] rule forces staged mode when k = 4, W > 16 (e.g. W = 64, stripW = 16)
  tasks := tasks.push (fun () => checkOk "m4: PE [DL] forces staged mode for W=64 (k=4, stripW=16 % 32 != 0)" (do
    -- Shape [16, 4, 64] on H17/H16: W=64, 64 > 16 and stripW(k=4)=16 % 32 != 0 -> direct MUST be false!
    -- Wait: choosePeTiling prefers k=5 (stripW=32) when it fits! To hit k=4 (stripW=16) naturally,
    -- make C large enough that k=5 staging exceeds 2 MiB or use compilePe with W=64 and C=32768?
    -- Actually check peIsDirect directly AND verify a multi-task graph where PE has W=64, C=64, H=4.
    if peIsDirect .h17 64 4 then
      throw "peIsDirect .h17 64 4 should be false under [DL]"
    if peIsDirect .h16 64 4 then
      throw "peIsDirect .h16 64 4 should be false under [DL]"
    if !(peIsDirect .h17 16 4) then
      throw "peIsDirect .h17 16 4 should be true (outW <= stripW)"
    if !(peIsDirect .h17 64 5) then
      throw "peIsDirect .h17 64 5 should be true (stripW=32 % 32 == 0)"
    -- Also test large C where k=4 is forced (or any multi-task PE with W=64 passes verifyHwxTasksSummary)
    let specW64 : Vane.Graph.GraphSpec := {
      target := .h17
      defaultPlacement := .auto
      inputs := #[{ name := "x", shape := { c := 8, h := 4, w := 64 } }]
      nodes := #[
        { id := "p1", inputs := #["x"], op := .pe1 .abs },
        { id := "p2", inputs := #["p1"], op := .pe1 (.chain (some 0x3800) none none) }
      ]
    }
    let gW64 ← Vane.Graph.compileGraph specW64
    let _ ← verifyCompiledGraph gW64 2
    pure ()
  ))

  -- =========================================================================
  -- Milestone 4: All 11 Mandatory Negative Multi-Task Verifier Tests
  -- =========================================================================

  let findTaskRegFileOffset (hwx : ByteArray) (info : HwxInfo) (taskIdx regAddr : Nat) : Except String Nat := do
    let textBytes ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
    let tasks ← decodeTaskStream info.target textBytes
    let some t := tasks[taskIdx]? | throw s!"no task {taskIdx}"
    let some w := t.writes.find? (fun w => w.byteAddr == regAddr)
      | throw s!"task {taskIdx}: register {toHex regAddr} not found"
    pure (info.textSection.offset.toNat + w.payloadOffset)

  let tamperTaskRegAndVerify (hwx : ByteArray) (info : HwxInfo) (taskIdx regAddr : Nat) (newVal : UInt32) :
      Except String Unit := do
    let fOff ← findTaskRegFileOffset hwx info taskIdx regAddr
    let badHwx ← putU32LE hwx fOff newVal
    let badInfo ← validateHwx badHwx
    let _ ← verifyHwxTasks badHwx badInfo (requireKnownTask := true)
    pure ()

  let tamperTaskHeaderAndVerify (hwx : ByteArray) (info : HwxInfo) (taskIdx wordIdx : Nat) (newVal : UInt32) :
      Except String Unit := do
    let textBytes ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
    let tasks ← decodeTaskStream info.target textBytes
    let some t := tasks[taskIdx]? | throw s!"no task {taskIdx}"
    let fOff := info.textSection.offset.toNat + t.startOffset + 4 * wordIdx
    let badHwx ← putU32LE hwx fOff newVal
    let badInfo ← validateHwx badHwx
    let _ ← verifyHwxTasks badHwx badInfo (requireKnownTask := true)
    pure ()

  -- Baseline compiled multi-task fixtures for the 11 negative tests
  let base2DramConvT ← spawnFixture parallel "base2DramConv" fun () => Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .dram
      inputs := #[{ name := "x", shape := { c := 16, h := 8, w := 16 } }]
      nodes := #[
        { id := "c1", inputs := #["x"], op := .conv1x1 16 16 (mkGraphW1x1 16 16 1) none .none },
        { id := "c2", inputs := #["c1"], op := .conv1x1 16 16 (mkGraphW1x1 16 16 2) none .none }
      ]
    }
  let base3DramConvT ← spawnFixture parallel "base3DramConv" fun () => Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .dram
      inputs := #[{ name := "x", shape := { c := 16, h := 8, w := 16 } }]
      nodes := #[
        { id := "c1", inputs := #["x"], op := .conv1x1 16 16 (mkGraphW1x1 16 16 1) none .none },
        { id := "c2", inputs := #["c1"], op := .conv1x1 16 16 (mkGraphW1x1 16 16 2) none .none },
        { id := "c3", inputs := #["c2"], op := .conv1x1 16 16 (mkGraphW1x1 16 16 3) none .none }
      ]
    }
  let baseNeToPeT ← spawnFixture parallel "baseNeToPe" fun () => Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .dram
      inputs := #[{ name := "x", shape := { c := 16, h := 8, w := 16 } }]
      nodes := #[
        { id := "c1", inputs := #["x"], op := .conv1x1 16 16 (mkGraphW1x1 16 16 1) none .none },
        { id := "p1", inputs := #["c1"], op := .pe1 .abs }
      ]
    }
  let basePeToNeT ← spawnFixture parallel "basePeToNe" fun () => Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .l2
      inputs := #[{ name := "x", shape := { c := 16, h := 8, w := 16 } }]
      nodes := #[
        { id := "p1", inputs := #["x"], op := .pe1 .abs },
        { id := "c1", inputs := #["p1"], op := .conv1x1 16 16 (mkGraphW1x1 16 16 1) none .none }
      ]
    }
  let basePeSrc2T ← spawnFixture parallel "basePeSrc2" fun () => Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .dram
      inputs := #[{ name := "x", shape := { c := 16, h := 8, w := 16 } }]
      nodes := #[
        { id := "p0", inputs := #["x"], op := .pe1 .abs },
        { id := "add", inputs := #["x", "p0"], op := .pe2 .add false }
      ]
    }
  let base2DramConv ← awaitFixture base2DramConvT
  let base3DramConv ← awaitFixture base3DramConvT
  let baseNeToPe ← awaitFixture baseNeToPeT
  let basePeToNe ← awaitFixture basePeToNeT
  let basePeSrc2 ← awaitFixture basePeSrc2T

  let mkSrcDepWord (name : String) (code taskId depDist depKind : UInt32) : Except String UInt32 :=
    encodeWord (srcDepMultiLayout name) #[
      ("code", code),
      ("task", taskId),
      ("depDist", depDist),
      ("depKind", depKind)
    ]

  -- Neg #1: Missing 0x4d00 depKind on NE task reading DRAM scratch written by i-1 (srcReadNE)
  tasks := tasks.push (fun () => checkErr "m4 neg #1: missing 0x4d00 depKind on NE DRAM RAW (srcReadNE) rejected" (do
    let fDep ← findTaskRegFileOffset base2DramConv.hwx base2DramConv.info 1 regSrc1Dep
    let origCode := (← readU32LE base2DramConv.hwx fDep) &&& 0xff
    let wNoDep ← mkSrcDepWord "src1Dep" origCode 1 0 0
    let fCfg ← findTaskRegFileOffset base2DramConv.hwx base2DramConv.info 1 regSrc1Cfg
    let origCfg ← readU32LE base2DramConv.hwx fCfg
    let fS1 ← findTaskRegFileOffset base2DramConv.hwx base2DramConv.info 1 regSrc1Base
    let fRes ← findTaskRegFileOffset base2DramConv.hwx base2DramConv.info 1 regResBase
    let s1Base ← readU32LE base2DramConv.hwx fS1
    let rBase ← readU32LE base2DramConv.hwx fRes
    let h1 ← putU32LE base2DramConv.hwx fDep wNoDep
    let h2 ← putU32LE h1 fCfg (origCfg &&& (~~~cfgBitWaitNe5))
    let h3 ← putU32LE h2 fS1 (s1Base + 0x40000)
    let h4 ← putU32LE h3 fRes (rBase + 0x40000)
    let badInfo ← validateHwx h4
    let _ ← verifyHwxTasks h4 badInfo (requireKnownTask := true)
    pure ()
  ) "srcReadNE")

  -- Neg #2: Non-zero depDist = 1 on 0x4d00 without intervening HB
  tasks := tasks.push (fun () => checkErr "m4 neg #2: non-zero depDist=1 on 0x4d00 without intervening HB rejected" (do
    let fDep ← findTaskRegFileOffset base3DramConv.hwx base3DramConv.info 2 regSrc1Dep
    let origCode := (← readU32LE base3DramConv.hwx fDep) &&& 0xff
    let wBad ← mkSrcDepWord "src1Dep" origCode 2 1 2
    let fCfg ← findTaskRegFileOffset base3DramConv.hwx base3DramConv.info 2 regSrc1Cfg
    let origCfg ← readU32LE base3DramConv.hwx fCfg
    let fS1 ← findTaskRegFileOffset base3DramConv.hwx base3DramConv.info 2 regSrc1Base
    let fRes ← findTaskRegFileOffset base3DramConv.hwx base3DramConv.info 2 regResBase
    let s1Base ← readU32LE base3DramConv.hwx fS1
    let rBase ← readU32LE base3DramConv.hwx fRes
    let h1 ← putU32LE base3DramConv.hwx fDep wBad
    let h2 ← putU32LE h1 fCfg (origCfg &&& (~~~cfgBitWaitNe5))
    let h3 ← putU32LE h2 fS1 (s1Base + 0x40000)
    let h4 ← putU32LE h3 fRes (rBase + 0x40000)
    let badInfo ← validateHwx h4
    let _ ← verifyHwxTasks h4 badInfo (requireKnownTask := true)
    pure ()
  ) "srcReadNE")

  -- Neg #3: Missing bit 5 on PE task reading NE's DRAM scratch / overlapping NE L2 ([XE] / DRAM RAW)
  tasks := tasks.push (fun () => checkErr "m4 neg #3: missing bit 5 on PE task after NE ([XE] / DRAM RAW) rejected" (do
    let fCfg ← findTaskRegFileOffset baseNeToPe.hwx baseNeToPe.info 1 regSrc1Cfg
    let orig ← readU32LE baseNeToPe.hwx fCfg
    let stripped := orig &&& (~~~(cfgBitWaitNe5 ||| cfgBitWaitNe4))
    let h1 ← putU32LE baseNeToPe.hwx fCfg stripped
    let h2 ← match findTaskRegFileOffset h1 baseNeToPe.info 1 regSrc1Dep with
      | .ok fDep =>
        let origCode := (← readU32LE h1 fDep) &&& 0xff
        let wNoDep ← mkSrcDepWord "src1Dep" origCode 1 0 0
        putU32LE h1 fDep wNoDep
      | .error _ => pure h1
    let badInfo ← validateHwx h2
    let _ ← verifyHwxTasks h2 badInfo (requireKnownTask := true)
    pure ()
  ) "S5")

  -- Neg #4: Missing bit 22 on NE task reading PE's L2 / overlapping PE L2 ([XE] / L2 RAW)
  tasks := tasks.push (fun () => checkErr "m4 neg #4: missing bit 22 on NE task after PE ([XE] / L2 RAW) rejected" (do
    let fCfg ← findTaskRegFileOffset basePeToNe.hwx basePeToNe.info 1 regSrc1Cfg
    let orig ← readU32LE basePeToNe.hwx fCfg
    let stripped := orig &&& (~~~(cfgBitWaitPe22 ||| cfgBitWaitPe20 ||| cfgBitHandoffPe))
    tamperTaskRegAndVerify basePeToNe.hwx basePeToNe.info 1 regSrc1Cfg stripped
  ) "S5 L2 hazard")

  -- Neg #5: Missing src2 wait (bit 22 / 0x4d04 depKind) on 2-source PE whose src2 reads scratch (src2AheadPE)
  tasks := tasks.push (fun () => checkErr "m4 neg #5: missing src2 wait on 2-source PE reading scratch (src2AheadPE) rejected" (do
    let fCfg1 ← findTaskRegFileOffset basePeSrc2.hwx basePeSrc2.info 1 regSrc1Cfg
    let fCfg2 ← findTaskRegFileOffset basePeSrc2.hwx basePeSrc2.info 1 regSrc2Cfg
    let v1 ← readU32LE basePeSrc2.hwx fCfg1
    let v2 ← readU32LE basePeSrc2.hwx fCfg2
    let mask := ~~~(cfgBitWaitPe22 ||| cfgBitWaitPe20 ||| cfgBitWaitNe5 ||| cfgBitWaitNe4)
    let h1 ← putU32LE basePeSrc2.hwx fCfg1 (v1 &&& mask)
    let h2 ← putU32LE h1 fCfg2 (v2 &&& mask)
    let h3 ← match findTaskRegFileOffset h2 basePeSrc2.info 1 regSrc2Dep with
      | .ok fDep2 =>
        let origCode := (← readU32LE h2 fDep2) &&& 0xff
        let wNoDep2 ← mkSrcDepWord "src2Dep" origCode 1 0 0
        putU32LE h2 fDep2 wNoDep2
      | .error _ => pure h2
    let h4 ← match findTaskRegFileOffset h3 basePeSrc2.info 1 regSrc1Dep with
      | .ok fDep1 =>
        let origCode := (← readU32LE h3 fDep1) &&& 0xff
        let wNoDep1 ← mkSrcDepWord "src1Dep" origCode 1 0 0
        putU32LE h3 fDep1 wNoDep1
      | .error _ => pure h3
    let badInfo ← validateHwx h4
    let _ ← verifyHwxTasks h4 badInfo (requireKnownTask := true)
    pure ()
  ) "src2AheadPE")

  -- Neg #6: Missing whole-task wait on task reusing DRAM scratch read by earlier task (DRAM WAR)
  tasks := tasks.push (fun () => checkErr "m4 neg #6: missing whole-task wait on DRAM scratch reuse (DRAM WAR) rejected" (do
    -- c0 (NE conv) writes slot 0, p1 (PE abs) reads slot 0 & writes slot 1,
    -- c2 (NE conv) reads slot 1 (via 0x4d00) & REUSES slot 0!
    -- Setting bit 5 on c2 keeps WAW between c0 & c2 ordered without transitively
    -- waiting on p1, shifting c2's L2 bases to +0x40000 avoids L2 overlap with p1,
    -- and 0x4d00 orders DRAM RAW on slot 1, so clearing bit 22 on c2 isolates DRAM WAR with p1!
    let gWar ← Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .dram
      inputs := #[{ name := "x", shape := { c := 16, h := 8, w := 16 } }]
      nodes := #[
        { id := "c0", inputs := #["x"], op := .conv1x1 16 16 (mkGraphW1x1 16 16 1) none .none },
        { id := "p1", inputs := #["c0"], op := .pe1 .abs },
        { id := "c2", inputs := #["p1"], op := .conv1x1 16 16 (mkGraphW1x1 16 16 2) none .none },
        { id := "c3", inputs := #["c2"], op := .conv1x1 16 16 (mkGraphW1x1 16 16 3) none .none }
      ]
    }
    let fCfg ← findTaskRegFileOffset gWar.hwx gWar.info 2 regSrc1Cfg
    let origCfg ← readU32LE gWar.hwx fCfg
    let stripped := (origCfg ||| cfgBitWaitNe5) &&& (~~~(cfgBitWaitPe22 ||| cfgBitWaitPe20))
    let fSrc1 ← findTaskRegFileOffset gWar.hwx gWar.info 2 regSrc1Base
    let fRes ← findTaskRegFileOffset gWar.hwx gWar.info 2 regResBase
    let s1Base ← readU32LE gWar.hwx fSrc1
    let rBase ← readU32LE gWar.hwx fRes
    let h1 ← putU32LE gWar.hwx fCfg stripped
    let h2 ← putU32LE h1 fSrc1 (s1Base + 0x40000)
    let h3 ← putU32LE h2 fRes (rBase + 0x40000)
    let badInfo ← validateHwx h3
    let _ ← verifyHwxTasks h3 badInfo (requireKnownTask := true)
    pure ()
  ) "DRAM WAR")

  -- Helper to rebuild a TaskDesc from a DecodedTask (with optional plain-write filter/append)
  let decodedTaskToDesc (t : DecodedTask) (ws : Array DecodedWrite) (isFirst isLast : Bool) : Except String TaskDesc := do
    let mut plain : Array RegWrite := #[]
    let mut barW : Array BarRegWrite := #[]
    let mut relocs : Array TaskReloc := #[]
    for w in ws do
      match w.barSlot with
      | none => plain := plain.push { byteAddr := w.byteAddr, value := w.value }
      | some s =>
        let recIdx := barW.size
        barW := barW.push { baseByteAddr := w.byteAddr, barSlot := s, values := #[w.value] }
        if w.byteAddr == regKernelBaseLo || w.byteAddr == regLutBaseLo then
          relocs := relocs.push { barRecIndex := recIdx, payloadWordIndex := 0 }
    let ene ← decodeFieldChecked taskHeader8MultiLayout t.header[8]! "ene"
    pure {
      taskId := t.taskIndex
      eneOverride := some ene.toNat
      plainWrites := plain
      barWrites := barW
      kernelRelocs := relocs
      isFirst := isFirst
      isLast := isLast
      liveL2Mask := t.header[7]!
    }

  -- Neg #7: Omitted disabled chunk slot 0x5520+4*s on NE conv task with taskId > 0 (chunk-slot carry-over)
  tasks := tasks.push (fun () => checkErr "m4 neg #7: omitted disabled chunk slot on NE conv taskId > 0 rejected" (do
    let sh0 : ConvSpec := { kernelSize := 1, h := 8, w := 16, cin := 16, cout := 16 }
    let sh1 : ConvSpec := { kernelSize := 1, h := 8, w := 16, cin := 16, cout := 1 }
    let g2 ← Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .l2
      inputs := #[{ name := "x", shape := { c := 16, h := 8, w := 16 } }]
      nodes := #[
        { id := "c1", inputs := #["x"], op := .conv1x1 16 16 (mkGraphW1x1 16 16 1) none .none },
        { id := "c2", inputs := #["c1"], op := .conv1x1 16 1 (mkGraphW1x1 16 1 2) none .none }
      ]
    }
    let textBytes ← readSlice g2.hwx g2.info.textSection.offset.toNat g2.info.textSection.size.toNat
    let tasks ← decodeTaskStream .h17 textBytes
    let t0 ← match tasks[0]? with | some t => pure t | none => throw "missing task 0"
    let t1 ← match tasks[1]? with | some t => pure t | none => throw "missing task 1"
    let td0 ← decodedTaskToDesc t0 t0.writes true false
    let w1NoSlot15 := t1.writes.filter (fun w => w.byteAddr != regChunkSlot 15)
    let td1 ← decodedTaskToDesc t1 w1NoSlot15 false true
    let sIn ← makeFp16Surface .h17 "x" "input_x" .input sh0.cin sh0.h sh0.w
    let sOut ← makeFp16Surface .h17 "y" "output_c2" .output sh1.cout sh1.h sh1.w
    let some kSec := g2.info.kernelSection | throw "missing __KERN_0"
    let kernBytes ← readSlice g2.hwx kSec.offset.toNat kSec.size.toNat
    let em ← emitProgram { target := .h17, surfaces := #[sIn, sOut], kernel := some kernBytes, tasks := #[td0, td1] }
    let _ ← verifyHwxTasks em.hwx em.info (requireKnownTask := true)
    pure ()
  ) "carry-over")

  -- Neg #8: Scratch DMA offset out of bounds of __DATA,__bss section size
  tasks := tasks.push (fun () => checkErr "m4 neg #8: scratch DMA offset out of bounds of __DATA,__bss rejected" (do
    let some scSec := base2DramConv.info.scratchSection | throw "missing scratch section"
    tamperTaskRegAndVerify base2DramConv.hwx base2DramConv.info 0 regResBaseLo scSec.size.toUInt32
  ) "exceeds")

  -- Neg #9: L2-resident tensor overwritten by an unrelated intermediate task while still live
  tasks := tasks.push (fun () => checkErr "m4 neg #9: live L2-resident tensor overwritten by intermediate task rejected" (do
    let gLive ← Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .l2
      inputs := #[{ name := "x", shape := { c := 16, h := 8, w := 16 } }]
      nodes := #[
        { id := "c0", inputs := #["x"], op := .conv1x1 16 16 (mkGraphW1x1 16 16 1) none .none },
        { id := "c1", inputs := #["x"], op := .conv1x1 16 16 (mkGraphW1x1 16 16 2) none .none },
        { id := "add", inputs := #["c0", "c1"], op := .pe2 .add false }
      ]
    }
    let fC0Res ← findTaskRegFileOffset gLive.hwx gLive.info 0 regResBase
    let c0Base ← readU32LE gLive.hwx fC0Res
    tamperTaskRegAndVerify gLive.hwx gLive.info 1 regSrc1Base c0Base
  ) "overwritten while live")

  -- Neg #10: Wrong multi-task header[2]/header[8] flags, 0x5900 on non-last task, dangling bit 22
  tasks := tasks.push (fun () => checkErr "m4 neg #10a: wrong header[8] isLast=1 on non-last task rejected" (do
    let textBytes ← readSlice base2DramConv.hwx base2DramConv.info.textSection.offset.toNat base2DramConv.info.textSection.size.toNat
    let tasks ← decodeTaskStream .h17 textBytes
    let h8 ← match tasks[0]? with | some t => pure t.header[8]! | none => throw "missing task 0"
    let badH8 := h8 ||| ((1 : UInt32) <<< 3)
    tamperTaskHeaderAndVerify base2DramConv.hwx base2DramConv.info 0 8 badH8
  ) "isLast")

  tasks := tasks.push (fun () => checkErr "m4 neg #10b: 0x5900 output stage emitted on non-last task rejected" (do
    let textBytes ← readSlice base2DramConv.hwx base2DramConv.info.textSection.offset.toNat base2DramConv.info.textSection.size.toNat
    let tasks ← decodeTaskStream .h17 textBytes
    let t0 ← match tasks[0]? with | some t => pure t | none => throw "missing task 0"
    let t1 ← match tasks[1]? with | some t => pure t | none => throw "missing task 1"
    let td0Base ← decodedTaskToDesc t0 t0.writes true false
    let td0Bad := { td0Base with plainWrites := td0Base.plainWrites.push { byteAddr := regOut0, value := out0Value } }
    let td1 ← decodedTaskToDesc t1 t1.writes false true
    let sIn ← makeFp16Surface .h17 "x" "input_x" .input 16 8 16
    let sOut ← makeFp16Surface .h17 "y" "output_c2" .output 16 8 16
    let some kSec := base2DramConv.info.kernelSection | throw "missing __KERN_0"
    let some scSec := base2DramConv.info.scratchSection | throw "missing __DATA,__bss"
    let kernBytes ← readSlice base2DramConv.hwx kSec.offset.toNat kSec.size.toNat
    let em ← emitProgram {
      target := .h17, surfaces := #[sIn, sOut], kernel := some kernBytes
      scratch := some { size := scSec.size, usable := scSec.size.toUInt32 }, tasks := #[td0Bad, td1]
    }
    let _ ← verifyHwxTasks em.hwx em.info (requireKnownTask := true)
    pure ()
  ) "non-last task")

  tasks := tasks.push (fun () => checkErr "m4 neg #10c: dangling bit 22 (waitPe22) when no prior PE task exists rejected" (do
    let fCfg ← findTaskRegFileOffset base2DramConv.hwx base2DramConv.info 1 regSrc1Cfg
    let orig ← readU32LE base2DramConv.hwx fCfg
    tamperTaskRegAndVerify base2DramConv.hwx base2DramConv.info 1 regSrc1Cfg (orig ||| cfgBitWaitPe22)
  ) "bit 22")

  -- Neg #11: PE direct write with k=4, outW > 16 ([DL] violation)
  tasks := tasks.push (fun () => checkErr "m4 neg #11: PE direct write with k=4, outW=64 > 16 ([DL]) rejected" (do
    let d : TensorDims := { c := 4, h := 4, w := 64 }
    let t : PeTiling := { k := 4, tileHeight := 4 }
    let em ← compilePe .h17 .abs d (tilingOverride := some t)
    let _ ← verifyHwxTasks em.hwx em.info (requireKnownTask := true)
    let fResCfg ← findTaskRegFileOffset em.hwx em.info 0 regResCfg
    let origCfg ← readU32LE em.hwx fResCfg
    tamperTaskRegAndVerify em.hwx em.info 0 regResCfg (origCfg ||| ((1 : UInt32) <<< 3))
  ) "[DL]")

  -- =========================================================================
  -- Milestone 4 Silicon-Contract Fixes:
  -- 1. BAR 3 DRAM-scratch read coherence (depKind = 2 on PE 0x4d00 / 0x4d04)
  -- 2. PE P=1 DMA-fed L2 channel-row stride 64-byte DMA line floor max(T, 32)
  -- =========================================================================

  -- Fix 1a: Compiled DRAM-scratch PE src1 & src2 readers (adjacent j = i-1 and skip j < i-1)
  --         emit depKind = 2 with exact depDist = min 15 (i - j - 1) and pass verifyHwxTasks.
  let basePeScratchCoherence ← match Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .dram
      inputs := #[{ name := "x", shape := { c := 16, h := 8, w := 16 } }]
      nodes := #[
        { id := "p0", inputs := #["x"], op := .pe1 .abs },
        { id := "p1", inputs := #["p0"], op := .pe1 (.chain (some 0x3800) none none) },
        { id := "add", inputs := #["p0", "p1"], op := .pe2 .add false }
      ]
    } with
    | .ok g => pure g
    | .error e => throw (IO.userError s!"basePeScratchCoherence setup failed: {e}")

  tasks := tasks.push (fun () => checkOk "m4 fix1: BAR 3 DRAM-scratch PE src1 & src2 readers emit depKind=2 (adjacent + skip) and pass verifier" (do
    let _ ← verifyCompiledGraph basePeScratchCoherence 3
    -- Task 1 (p1): PE src1 reads p0 (j=0, i=1) -> 0x4d00 depKind=2, depDist=0
    let f1 ← findTaskRegFileOffset basePeScratchCoherence.hwx basePeScratchCoherence.info 1 regSrc1Dep
    let w1 ← readU32LE basePeScratchCoherence.hwx f1
    let dk1 ← decodeFieldChecked (srcDepMultiLayout "src1Dep") w1 "depKind"
    let dd1 ← decodeFieldChecked (srcDepMultiLayout "src1Dep") w1 "depDist"
    if dk1 != 2 || dd1 != 0 then
      throw s!"task 1 src1Dep: expected depKind=2, depDist=0; got depKind={dk1}, depDist={dd1}"
    -- Task 2 (add): PE src1 reads p0 (j=0, i=2 -> depKind=2, depDist=1); src2 reads p1 (j=1, i=2 -> depKind=2, depDist=0)
    let f2s1 ← findTaskRegFileOffset basePeScratchCoherence.hwx basePeScratchCoherence.info 2 regSrc1Dep
    let w2s1 ← readU32LE basePeScratchCoherence.hwx f2s1
    let dk2s1 ← decodeFieldChecked (srcDepMultiLayout "src1Dep") w2s1 "depKind"
    let dd2s1 ← decodeFieldChecked (srcDepMultiLayout "src1Dep") w2s1 "depDist"
    if dk2s1 != 2 || dd2s1 != 1 then
      throw s!"task 2 src1Dep: expected depKind=2, depDist=1; got depKind={dk2s1}, depDist={dd2s1}"
    let f2s2 ← findTaskRegFileOffset basePeScratchCoherence.hwx basePeScratchCoherence.info 2 regSrc2Dep
    let w2s2 ← readU32LE basePeScratchCoherence.hwx f2s2
    let dk2s2 ← decodeFieldChecked (srcDepMultiLayout "src2Dep") w2s2 "depKind"
    let dd2s2 ← decodeFieldChecked (srcDepMultiLayout "src2Dep") w2s2 "depDist"
    if dk2s2 != 2 || dd2s2 != 0 then
      throw s!"task 2 src2Dep: expected depKind=2, depDist=0; got depKind={dk2s2}, depDist={dd2s2}"
    -- Also test NE -> PE src1 & NE -> conv -> PE src2 (skip j=0, i=2) in DRAM
    let gNePe ← Vane.Graph.compileGraph {
      target := .h16, defaultPlacement := .dram
      inputs := #[{ name := "x", shape := { c := 16, h := 8, w := 16 } }]
      nodes := #[
        { id := "c0", inputs := #["x"], op := .conv1x1 16 16 (mkGraphW1x1 16 16 1) none .none },
        { id := "c1", inputs := #["c0"], op := .conv1x1 16 16 (mkGraphW1x1 16 16 2) none .none },
        { id := "add", inputs := #["c1", "c0"], op := .pe2 .add false }
      ]
    }
    let _ ← verifyCompiledGraph gNePe 3
    let fNeS1 ← findTaskRegFileOffset gNePe.hwx gNePe.info 2 regSrc1Dep
    let wNeS1 ← readU32LE gNePe.hwx fNeS1
    let dkNeS1 ← decodeFieldChecked (srcDepMultiLayout "src1Dep") wNeS1 "depKind"
    let ddNeS1 ← decodeFieldChecked (srcDepMultiLayout "src1Dep") wNeS1 "depDist"
    if dkNeS1 != 2 || ddNeS1 != 0 then
      throw s!"gNePe task 2 src1Dep: expected depKind=2, depDist=0; got depKind={dkNeS1}, depDist={ddNeS1}"
    let fNeS2 ← findTaskRegFileOffset gNePe.hwx gNePe.info 2 regSrc2Dep
    let wNeS2 ← readU32LE gNePe.hwx fNeS2
    let dkNeS2 ← decodeFieldChecked (srcDepMultiLayout "src2Dep") wNeS2 "depKind"
    let ddNeS2 ← decodeFieldChecked (srcDepMultiLayout "src2Dep") wNeS2 "depDist"
    if dkNeS2 != 2 || ddNeS2 != 1 then
      throw s!"gNePe task 2 src2Dep: expected depKind=2, depDist=1; got depKind={dkNeS2}, depDist={ddNeS2}"
    pure ()
  ))

  -- Fix 1b: Mutating BAR 3 PE src1 reader depKind to 0 is rejected by verifier (S5) even with programOrderPE HB intact
  tasks := tasks.push (fun () => checkErr "m4 fix1 neg: BAR 3 PE src1 reader depKind=0 rejected by S5 scratch coherence" (do
    let f1 ← findTaskRegFileOffset basePeScratchCoherence.hwx basePeScratchCoherence.info 1 regSrc1Dep
    let origCode := (← readU32LE basePeScratchCoherence.hwx f1) &&& 0xff
    let wBad ← mkSrcDepWord "src1Dep" origCode 1 0 0
    tamperTaskRegAndVerify basePeScratchCoherence.hwx basePeScratchCoherence.info 1 regSrc1Dep wBad
  ) "scratch coherence")

  -- Fix 1c: Mutating BAR 3 PE src2 reader depKind to 0 is rejected by verifier (S5) even with bit 22 intact
  tasks := tasks.push (fun () => checkErr "m4 fix1 neg: BAR 3 PE src2 reader depKind=0 rejected by S5 scratch coherence" (do
    let fCfg2 ← findTaskRegFileOffset basePeScratchCoherence.hwx basePeScratchCoherence.info 2 regSrc2Cfg
    let origCfg2 ← readU32LE basePeScratchCoherence.hwx fCfg2
    let h1 ← putU32LE basePeScratchCoherence.hwx fCfg2 (origCfg2 ||| cfgBitWaitPe22)
    let f2 ← findTaskRegFileOffset h1 basePeScratchCoherence.info 2 regSrc2Dep
    let origCode := (← readU32LE h1 f2) &&& 0xff
    let wBad ← mkSrcDepWord "src2Dep" origCode 2 0 0
    let h2 ← putU32LE h1 f2 wBad
    let badInfo ← validateHwx h2
    let _ ← verifyHwxTasks h2 badInfo (requireKnownTask := true)
    pure ()
  ) "scratch coherence")

  -- Fix 2a: Natural staged PE case on H16 (C=9600, H=1, W=56 -> k=5, direct=false, 0x4114=0x4128=0x4150=0x40)
  tasks := tasks.push (fun () => checkOk "m4 fix2: H16 natural staged PE (C=9600, H=1, W=56) selects k=5, direct=false, strides=0x40" (do
    let d : TensorDims := { c := 9600, h := 1, w := 56 }
    let comp ← compilePe .h16 (.binary .add d d false) d
    if comp.tiling.k != 5 then
      throw s!"expected k=5, got k={comp.tiling.k}"
    if comp.direct then
      throw "expected direct=false (staged) on H16 W=56 k=5"
    let v1 ← readU32LE comp.hwx (← findTaskRegFileOffset comp.hwx comp.info 0 regSrc1ChanStride)
    let v2 ← readU32LE comp.hwx (← findTaskRegFileOffset comp.hwx comp.info 0 regSrc2ChanStride)
    let vr ← readU32LE comp.hwx (← findTaskRegFileOffset comp.hwx comp.info 0 regResChanStride)
    if v1 != 0x40 || v2 != 0x40 || vr != 0x40 then
      throw s!"expected 0x4114=0x4128=0x4150=0x40, got ({toHex v1.toNat}, {toHex v2.toNat}, {toHex vr.toNat})"
    let _ ← verifyHwxTasksSummary comp.hwx comp.info (requireKnownTask := true)
    pure ()
  ))

  -- Fix 2b: Explicit k=4 with W=32, direct=false, 0x4114=0x4128=0x4150=0x40 passes verifier;
  --         patching any of 0x4114, 0x4128, or 0x4150 down to 0x20 is rejected (S3).
  let basePeK4W32 ← match (do
      let d : TensorDims := { c := 4, h := 4, w := 32 }
      compilePe .h16 (.binary .add d d false) d (tilingOverride := some { k := 4, tileHeight := 4 })) with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"basePeK4W32 setup failed: {e}")

  tasks := tasks.push (fun () => checkOk "m4 fix2: explicit k=4 W=32 staged PE emits 0x4114=0x4128=0x4150=0x40 and passes verifier" (do
    if basePeK4W32.tiling.k != 4 || basePeK4W32.direct then
      throw s!"expected k=4 direct=false, got k={basePeK4W32.tiling.k} direct={basePeK4W32.direct}"
    let v1 ← readU32LE basePeK4W32.hwx (← findTaskRegFileOffset basePeK4W32.hwx basePeK4W32.info 0 regSrc1ChanStride)
    let v2 ← readU32LE basePeK4W32.hwx (← findTaskRegFileOffset basePeK4W32.hwx basePeK4W32.info 0 regSrc2ChanStride)
    let vr ← readU32LE basePeK4W32.hwx (← findTaskRegFileOffset basePeK4W32.hwx basePeK4W32.info 0 regResChanStride)
    if v1 != 0x40 || v2 != 0x40 || vr != 0x40 then
      throw s!"expected 0x4114=0x4128=0x4150=0x40, got ({toHex v1.toNat}, {toHex v2.toNat}, {toHex vr.toNat})"
    let _ ← verifyHwxTasksSummary basePeK4W32.hwx basePeK4W32.info (requireKnownTask := true)
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "m4 fix2 neg: k=4 W=32 patching 0x4114 (src1ChanStride) to 0x20 rejected by S3" (do
    let h1 ← putU32LE basePeK4W32.hwx (← findTaskRegFileOffset basePeK4W32.hwx basePeK4W32.info 0 regSrc1ChanStride) 0x20
    let h2 ← putU32LE h1 (← findTaskRegFileOffset h1 basePeK4W32.info 0 regSrc1RowStride) (4 * 0x20)
    let h3 ← putU32LE h2 (← findTaskRegFileOffset h2 basePeK4W32.info 0 regSrc1RowBytesA) (4 * 0x20)
    let h4 ← putU32LE h3 (← findTaskRegFileOffset h3 basePeK4W32.info 0 regSrc1RowBytesB) (4 * 0x20)
    let badInfo ← validateHwx h4
    let _ ← verifyHwxTasks h4 badInfo (requireKnownTask := true)
    pure ()
  ) "64B DMA line floor")

  tasks := tasks.push (fun () => checkErr "m4 fix2 neg: k=4 W=32 patching 0x4128 (src2ChanStride) to 0x20 rejected by S3" (do
    let h1 ← putU32LE basePeK4W32.hwx (← findTaskRegFileOffset basePeK4W32.hwx basePeK4W32.info 0 regSrc2ChanStride) 0x20
    let h2 ← putU32LE h1 (← findTaskRegFileOffset h1 basePeK4W32.info 0 regSrc2RowStride) (4 * 0x20)
    let h3 ← putU32LE h2 (← findTaskRegFileOffset h2 basePeK4W32.info 0 regSrc2RowBytesA) (4 * 0x20)
    let h4 ← putU32LE h3 (← findTaskRegFileOffset h3 basePeK4W32.info 0 regSrc2RowBytesB) (4 * 0x20)
    let badInfo ← validateHwx h4
    let _ ← verifyHwxTasks h4 badInfo (requireKnownTask := true)
    pure ()
  ) "64B DMA line floor")

  tasks := tasks.push (fun () => checkErr "m4 fix2 neg: k=4 W=32 patching 0x4150 (resChanStride) to 0x20 rejected by S3" (do
    let h1 ← putU32LE basePeK4W32.hwx (← findTaskRegFileOffset basePeK4W32.hwx basePeK4W32.info 0 regResChanStride) 0x20
    let h2 ← putU32LE h1 (← findTaskRegFileOffset h1 basePeK4W32.info 0 regResRowStride) (4 * 0x20)
    let h3 ← putU32LE h2 (← findTaskRegFileOffset h2 basePeK4W32.info 0 regResRowBytesA) (4 * 0x20)
    let h4 ← putU32LE h3 (← findTaskRegFileOffset h3 basePeK4W32.info 0 regResRowBytesB) (4 * 0x20)
    let badInfo ← validateHwx h4
    let _ ← verifyHwxTasks h4 badInfo (requireKnownTask := true)
    pure ()
  ) "64B DMA line floor")

  -- =========================================================================
  -- Milestone 4 Review Hardening Tests (M1 header[7] liveL2Mask, M2 uninit scratch)
  -- =========================================================================

  -- M1a: Clearing a required bit in header[7] (to 0) on a non-last L2-chained task is rejected
  tasks := tasks.push (fun () => checkErr "m4 rev [M1] neg: clearing header[7] liveL2Mask to 0 on L2-chained task rejected" (do
    tamperTaskHeaderAndVerify basePeToNe.hwx basePeToNe.info 0 7 0
  ) "header[7] liveL2Mask")

  -- M1b: Setting an extra bit in header[7] on a non-last L2-chained task is rejected
  tasks := tasks.push (fun () => checkErr "m4 rev [M1] neg: extra bit in header[7] liveL2Mask on L2-chained task rejected" (do
    let textBytes ← readSlice basePeToNe.hwx basePeToNe.info.textSection.offset.toNat basePeToNe.info.textSection.size.toNat
    let tasks ← decodeTaskStream .h17 textBytes
    let h7 ← match tasks[0]? with | some t => pure t.header[7]! | none => throw "missing task 0"
    tamperTaskHeaderAndVerify basePeToNe.hwx basePeToNe.info 0 7 (h7 ||| ((1 : UInt32) <<< 31))
  ) "header[7] liveL2Mask")

  -- M1c: Non-zero header[7] (e.g. 0xdeadbeef) on a non-last pure-DRAM task is rejected
  tasks := tasks.push (fun () => checkErr "m4 rev [M1] neg: non-zero header[7] on pure-DRAM non-last task rejected" (do
    tamperTaskHeaderAndVerify base2DramConv.hwx base2DramConv.info 0 7 0xdeadbeef
  ) "header[7] liveL2Mask")

  -- M2a: Reading uninitialized BAR 3 scratch offset (never written by prior task) with depKind=2 rejected
  tasks := tasks.push (fun () => checkErr "m4 rev [M2] neg: uninitialized BAR 3 scratch read (depKind=2) rejected" (do
    -- In base3DramConv (c1 -> c2 -> c3, all DRAM [16,8,16], slot size 0x2000):
    -- scratch size is 0x4000; task 0 writes [0, 0x2000), task 1 writes [0x2000, 0x4000).
    -- Tamper task 1's src1BaseLo from 0 to 0x2000 -> reads [0x2000, 0x4000) which task 0 never wrote!
    let fT1Res ← findTaskRegFileOffset base3DramConv.hwx base3DramConv.info 1 regResBaseLo
    let slot1Off ← readU32LE base3DramConv.hwx fT1Res
    tamperTaskRegAndVerify base3DramConv.hwx base3DramConv.info 1 regSrc1BaseLo slot1Off
  ) "uninitialized scratch")

  -- M2b: Reading uninitialized BAR 3 scratch offset with depKind=0 rejected by unconditional coherence check
  tasks := tasks.push (fun () => checkErr "m4 rev [M2] neg: uninitialized BAR 3 scratch read (depKind=0) rejected" (do
    let fT1Res ← findTaskRegFileOffset base3DramConv.hwx base3DramConv.info 1 regResBaseLo
    let slot1Off ← readU32LE base3DramConv.hwx fT1Res
    let fT1Src ← findTaskRegFileOffset base3DramConv.hwx base3DramConv.info 1 regSrc1BaseLo
    let fT1S1L2 ← findTaskRegFileOffset base3DramConv.hwx base3DramConv.info 1 regSrc1Base
    let s1L2 ← readU32LE base3DramConv.hwx fT1S1L2
    let fT1Dep ← findTaskRegFileOffset base3DramConv.hwx base3DramConv.info 1 regSrc1Dep
    let origCode := (← readU32LE base3DramConv.hwx fT1Dep) &&& 0xff
    let wNoDep ← mkSrcDepWord "src1Dep" origCode 1 0 0
    let h1 ← putU32LE base3DramConv.hwx fT1Src slot1Off
    let h2 ← putU32LE h1 fT1S1L2 (s1L2 + 0x40000)
    let h3 ← putU32LE h2 fT1Dep wNoDep
    let badInfo ← validateHwx h3
    let _ ← verifyHwxTasks h3 badInfo (requireKnownTask := true)
    pure ()
  ) "scratch coherence")

  -- =========================================================================
  -- Milestone 4 neSrcStageAhead: NE DMA src1Stage fill over draining resStage
  -- =========================================================================

  let baseNeSrcStageAhead ← match Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .dram
      inputs := #[{ name := "x", shape := { c := 3, h := 32, w := 64 } }]
      nodes := #[
        { id := "c0", inputs := #["x"], op := .conv3x3 .dense 3 64 1 .same (mkGraphW3x3 3 64 false) none .relu },
        { id := "c1", inputs := #["c0"], op := .conv3x3 .dense 64 3 1 .same (mkGraphW3x3 64 3 false) none .none }
      ]
    } with
    | .ok g => pure g
    | .error e => throw (IO.userError s!"baseNeSrcStageAhead setup failed: {e}")

  tasks := tasks.push (fun () => checkOk "m4 neSrcStageAhead: NE->NE DRAM conv3x3 (3->64->3) sets 0x4104 bit 5 and passes verifier" (do
    let s ← verifyCompiledGraph baseNeSrcStageAhead 2
    if s.neConv != 2 then
      throw s!"expected 2 conv tasks, got {s.neConv}"
    let fCfg1 ← findTaskRegFileOffset baseNeSrcStageAhead.hwx baseNeSrcStageAhead.info 1 regSrc1Cfg
    let wCfg1 ← readU32LE baseNeSrcStageAhead.hwx fCfg1
    if (wCfg1 &&& cfgBitWaitNe5) == 0 then
      throw s!"expected task 1 0x4104 to set bit 5 (0x20), got {toHex wCfg1.toNat}"
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "m4 neSrcStageAhead neg: clearing 0x4104 bit 5 on NE->NE overlapping src1Stage/resStage rejected" (do
    let fCfg1 ← findTaskRegFileOffset baseNeSrcStageAhead.hwx baseNeSrcStageAhead.info 1 regSrc1Cfg
    let orig ← readU32LE baseNeSrcStageAhead.hwx fCfg1
    let stripped := orig &&& (~~~cfgBitWaitNe5)
    tamperTaskRegAndVerify baseNeSrcStageAhead.hwx baseNeSrcStageAhead.info 1 regSrc1Cfg stripped
  ) "srcStageAhead")

  -- =========================================================================
  -- Tightened S5 Synchronization Rules (multitask-chaining.md Section 7.2-7.4)
  -- =========================================================================

  -- S5-Tight #1: Staged resStage WAW with non-RAW dk1=2/d0 and bit5=0 rejected
  -- (NE conv -> PE abs where task 1 reads input x, writes overlapping resStage, dk1=2/d0, bit5=0)
  tasks := tasks.push (fun () => checkErr "m4 s5-tight #1 neg: staged resStage WAW with dk1=2/d0, bit5=0 rejected" (do
    let g ← Vane.Graph.compileGraph {
      target := .h16, defaultPlacement := .dram
      inputs := #[{ name := "x", shape := { c := 16, h := 8, w := 16 } }]
      nodes := #[
        { id := "c0", inputs := #["x"], op := .conv1x1 16 16 (mkGraphW1x1 16 16 1) none .none },
        { id := "p1", inputs := #["x"], op := .pe1 .abs },
        { id := "add", inputs := #["c0", "p1"], op := .pe2 .add false }
      ]
    }
    let _ ← verifyCompiledGraph g 3
    -- Shift p1's src1Base away from c0's L2 so ONLY resStage overlaps c0's resStage;
    -- set non-RAW 0x4d00 dk1=2/d0 on p1 and clear 0x4104 bit 5!
    let fC0Res ← findTaskRegFileOffset g.hwx g.info 0 regResBase
    let c0ResBase ← readU32LE g.hwx fC0Res
    let fP1S1 ← findTaskRegFileOffset g.hwx g.info 1 regSrc1Base
    let fP1Res ← findTaskRegFileOffset g.hwx g.info 1 regResBase
    let fP1Cfg ← findTaskRegFileOffset g.hwx g.info 1 regSrc1Cfg
    let origCfg ← readU32LE g.hwx fP1Cfg
    let fP1Dep ← findTaskRegFileOffset g.hwx g.info 1 regSrc1Dep
    let origCode := (← readU32LE g.hwx fP1Dep) &&& 0xff
    let wDep ← mkSrcDepWord "src1Dep" origCode 1 0 2
    let h1 ← putU32LE g.hwx fP1S1 (c0ResBase + 0x40000)
    let h2 ← putU32LE h1 fP1Res c0ResBase
    let h3 ← putU32LE h2 fP1Cfg (origCfg &&& (~~~cfgBitWaitNe5))
    let h4 ← putU32LE h3 fP1Dep wDep
    let badInfo ← validateHwx h4
    let _ ← verifyHwxTasks h4 badInfo (requireKnownTask := true)
    pure ()
  ) "S5 L2 hazard")

  -- S5-Tight #2: PE src2Dma with 0x4104 wait bit ONLY (0x4108 wait bit cleared) rejected
  tasks := tasks.push (fun () => checkErr "m4 s5-tight #2 neg: PE src2Dma with 0x4104 bit 5 only (0x4108 cleared) rejected" (do
    let g ← Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .dram
      inputs := #[{ name := "x", shape := { c := 16, h := 8, w := 16 } }]
      nodes := #[
        { id := "c0", inputs := #["x"], op := .conv1x1 16 16 (mkGraphW1x1 16 16 1) none .none },
        { id := "add", inputs := #["x", "c0"], op := .pe2 .add false }
      ]
    }
    let _ ← verifyCompiledGraph g 2
    let fCfg1 ← findTaskRegFileOffset g.hwx g.info 1 regSrc1Cfg
    let fCfg2 ← findTaskRegFileOffset g.hwx g.info 1 regSrc2Cfg
    let fS2Base ← findTaskRegFileOffset g.hwx g.info 1 regSrc2Base
    let v1 ← readU32LE g.hwx fCfg1
    let v2 ← readU32LE g.hwx fCfg2
    let s2Base ← readU32LE g.hwx fS2Base
    -- Keep 0x4104 bit 5 SET, clear 0x4108 bit 5, shift src2Stage disjoint from c0 L2 to isolate DRAM src2Dma!
    let h1 ← putU32LE g.hwx fCfg1 (v1 ||| cfgBitWaitNe5)
    let h2 ← putU32LE h1 fCfg2 (v2 &&& (~~~cfgBitWaitNe5))
    let h3 ← putU32LE h2 fS2Base (s2Base + 0x40000)
    let badInfo ← validateHwx h3
    let _ ← verifyHwxTasks h3 badInfo (requireKnownTask := true)
    pure ()
  ) "src2AheadPE")

  -- S5-Tight #3: PE src2Dma with dk1=2/d0 and dk2=0 (0x4108 cleared) rejected
  tasks := tasks.push (fun () => checkErr "m4 s5-tight #3 neg: PE src2Dma with dk1=2/d0, dk2=0 (0x4108 cleared) rejected" (do
    let g ← Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .dram
      inputs := #[{ name := "x", shape := { c := 16, h := 8, w := 16 } }]
      nodes := #[
        { id := "p0", inputs := #["x"], op := .pe1 .abs },
        { id := "add", inputs := #["p0", "p0"], op := .pe2 .add false }
      ]
    }
    let _ ← verifyCompiledGraph g 2
    let fCfg1 ← findTaskRegFileOffset g.hwx g.info 1 regSrc1Cfg
    let fCfg2 ← findTaskRegFileOffset g.hwx g.info 1 regSrc2Cfg
    let fDep1 ← findTaskRegFileOffset g.hwx g.info 1 regSrc1Dep
    let fDep2 ← findTaskRegFileOffset g.hwx g.info 1 regSrc2Dep
    let fS2Base ← findTaskRegFileOffset g.hwx g.info 1 regSrc2Base
    let v1 ← readU32LE g.hwx fCfg1
    let v2 ← readU32LE g.hwx fCfg2
    let code1 := (← readU32LE g.hwx fDep1) &&& 0xff
    let code2 := (← readU32LE g.hwx fDep2) &&& 0xff
    let wDep1 ← mkSrcDepWord "src1Dep" code1 1 0 2
    let wDep2Zero ← mkSrcDepWord "src2Dep" code2 1 0 0
    let s2Base ← readU32LE g.hwx fS2Base
    -- Keep 0x4104 bit 22 + 0x4d00 dk1=2/d0; clear 0x4108 wait bits + 0x4d04 dk2=0; shift src2Stage disjoint!
    let h1 ← putU32LE g.hwx fCfg1 (v1 ||| cfgBitWaitPe22)
    let h2 ← putU32LE h1 fCfg2 (v2 &&& (~~~(cfgBitWaitPe22 ||| cfgBitWaitNe5)))
    let h3 ← putU32LE h2 fDep1 wDep1
    let h4 ← putU32LE h3 fDep2 wDep2Zero
    let h5 ← putU32LE h4 fS2Base (s2Base + 0x40000)
    let badInfo ← validateHwx h5
    let _ ← verifyHwxTasks h5 badInfo (requireKnownTask := true)
    pure ()
  ) "src2AheadPE")

  -- S5-Tight #4: Non-RAW dk1=2/d0 DRAM WAW rejected
  tasks := tasks.push (fun () => checkErr "m4 s5-tight #4 neg: non-RAW dk1=2/d0 DRAM WAW rejected" (do
    let g ← Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .dram
      inputs := #[{ name := "x", shape := { c := 16, h := 8, w := 16 } }]
      nodes := #[
        { id := "c0", inputs := #["x"], op := .conv1x1 16 16 (mkGraphW1x1 16 16 1) none .none },
        { id := "p1", inputs := #["x"], op := .pe1 .abs },
        { id := "add", inputs := #["c0", "p1"], op := .pe2 .add false }
      ]
    }
    let _ ← verifyCompiledGraph g 3
    let fC0ResLo ← findTaskRegFileOffset g.hwx g.info 0 regResBaseLo
    let c0ResLo ← readU32LE g.hwx fC0ResLo
    let fP1ResLo ← findTaskRegFileOffset g.hwx g.info 1 regResBaseLo
    let fP1S1 ← findTaskRegFileOffset g.hwx g.info 1 regSrc1Base
    let fP1Res ← findTaskRegFileOffset g.hwx g.info 1 regResBase
    let fP1Cfg ← findTaskRegFileOffset g.hwx g.info 1 regSrc1Cfg
    let fP1Dep ← findTaskRegFileOffset g.hwx g.info 1 regSrc1Dep
    let p1S1 ← readU32LE g.hwx fP1S1
    let p1Res ← readU32LE g.hwx fP1Res
    let p1Cfg ← readU32LE g.hwx fP1Cfg
    let p1Code := (← readU32LE g.hwx fP1Dep) &&& 0xff
    let wDep ← mkSrcDepWord "src1Dep" p1Code 1 0 2
    -- Force DRAM WAW between c0 and p1 at scratch offset c0ResLo, shift p1 L2 disjoint from c0,
    -- clear 0x4104 bit 5, and set non-RAW 0x4d00 dk1=2/d0!
    let h1 ← putU32LE g.hwx fP1ResLo c0ResLo
    let h2 ← putU32LE h1 fP1S1 (p1S1 + 0x40000)
    let h3 ← putU32LE h2 fP1Res (p1Res + 0x40000)
    let h4 ← putU32LE h3 fP1Cfg (p1Cfg &&& (~~~cfgBitWaitNe5))
    let h5 ← putU32LE h4 fP1Dep wDep
    let badInfo ← validateHwx h5
    let _ ← verifyHwxTasks h5 badInfo (requireKnownTask := true)
    pure ()
  ) "DRAM WAW")

  -- S5-Tight #5: Transitive PE -> PE -> NE bit 22 chaining (positive + negative tamper)
  let basePePeNe ← match Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .dram
      inputs := #[{ name := "x", shape := { c := 16, h := 8, w := 16 } }]
      nodes := #[
        { id := "p0", inputs := #["x"], op := .pe1 .abs },
        { id := "p1", inputs := #["x"], op := .pe1 .square },
        { id := "c2", inputs := #["p0"], op := .conv1x1 16 16 (mkGraphW1x1 16 16 1) none .none },
        { id := "add", inputs := #["c2", "p1"], op := .pe2 .add false }
      ]
    } with
    | .ok g => pure g
    | .error e => throw (IO.userError s!"basePePeNe setup failed: {e}")

  tasks := tasks.push (fun () => checkOk "m4 s5-tight #5: transitive PE->PE->NE chains 0x4104 bit 22 on intermediate PE and NE skip-reader" (do
    let _ ← verifyCompiledGraph basePePeNe 4
    let wP1Cfg ← readU32LE basePePeNe.hwx (← findTaskRegFileOffset basePePeNe.hwx basePePeNe.info 1 regSrc1Cfg)
    let wC2Cfg ← readU32LE basePePeNe.hwx (← findTaskRegFileOffset basePePeNe.hwx basePePeNe.info 2 regSrc1Cfg)
    let wC2Dep ← readU32LE basePePeNe.hwx (← findTaskRegFileOffset basePePeNe.hwx basePePeNe.info 2 regSrc1Dep)
    let dkC2 ← decodeFieldChecked (srcDepMultiLayout "src1Dep") wC2Dep "depKind"
    let ddC2 ← decodeFieldChecked (srcDepMultiLayout "src1Dep") wC2Dep "depDist"
    if (wP1Cfg &&& cfgBitWaitPe22) == 0 then
      throw s!"expected intermediate PE task 1 0x4104 bit 22 set, got {toHex wP1Cfg.toNat}"
    if (wC2Cfg &&& cfgBitWaitPe22) == 0 then
      throw s!"expected NE skip-reader task 2 0x4104 bit 22 set, got {toHex wC2Cfg.toNat}"
    if dkC2 != 1 || ddC2 != 0 then
      throw s!"expected NE compute skip-reader task 2 0x4d00 depKind=1, depDist=0, got ({dkC2}, {ddC2})"
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "m4 s5-tight #5 neg: clearing intermediate PE bit 22 breaks transitive PE->PE->NE HB" (do
    let fP1Cfg ← findTaskRegFileOffset basePePeNe.hwx basePePeNe.info 1 regSrc1Cfg
    let fP1S1 ← findTaskRegFileOffset basePePeNe.hwx basePePeNe.info 1 regSrc1Base
    let fP1Res ← findTaskRegFileOffset basePePeNe.hwx basePePeNe.info 1 regResBase
    let p1Cfg ← readU32LE basePePeNe.hwx fP1Cfg
    let p1S1 ← readU32LE basePePeNe.hwx fP1S1
    let p1Res ← readU32LE basePePeNe.hwx fP1Res
    -- Shift p1 L2 disjoint from p0 and clear p1 0x4104 bit 22 so HB(0, 1) breaks -> HB(0, 2) breaks!
    let h1 ← putU32LE basePePeNe.hwx fP1Cfg (p1Cfg &&& (~~~cfgBitWaitPe22))
    let h2 ← putU32LE h1 fP1S1 (p1S1 + 0x40000)
    let h3 ← putU32LE h2 fP1Res (p1Res + 0x40000)
    let badInfo ← validateHwx h3
    let _ ← verifyHwxTasks h3 badInfo (requireKnownTask := true)
    pure ()
  ) "S5")

  runTasks parallel tasks
