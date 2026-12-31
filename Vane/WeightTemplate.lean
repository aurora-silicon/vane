module

public import Vane.UnifiedChain
import Vane.Backend.SyncAndEmit

public section

/-!
Reuse the schedule of a sealed, single-stage projection graph. The template is a
packing recipe, never a certificate for the next layer. Only the ordinary chain
sealer can release a rebound program.
-/

namespace Vane.WeightTemplate

open Vane.Binary Vane.Register Vane.Quant Vane.Ane Vane.UnifiedChain
open Vane.Backend.SyncAndEmit Vane.Backend.Partition

private structure Slice where
  sourceNode : Nat
  first : Nat
  splitNode : Nat
  task : Nat
  offset : Nat
  size : Nat

structure Template where
  private mk ::
  private shape : AneProgram
  private stage : CompiledStage
  private slices : Array Slice

private def isConv : AneOp → Bool
  | .neConv .. => true
  | _ => false

/-- Find the kernel interval in the sealed task stream, including copies on
    targets with replicated chunk slots. Offsets are relative to __KERN_0. -/
private def kernelRange (task : DecodedTask) (size : Nat) : Except String (Nat × Nat) := do
  let read := fun addr => (task.writes.find? (·.byteAddr == addr)).map (·.value.toNat)
  let some base := read regKernelBaseLo | throw "template: missing kernel base"
  unless read regKernelBaseHi == some 0 do throw "template: unsupported kernel base"
  let mut len := 0
  for i in [:16] do
    if let some bytes := read (regChunkSize i) then
      unless read (regChunkOffset i) == some len do throw "template: noncontiguous kernel chunks"
      len := len + bytes
  if len == 0 || base + len > size then throw "template: invalid kernel extent"
  return (base, len)

private def plan (vc : Vane.VerifyChain.VerifiedChain) :
    Except String (CompiledStage × Array Slice) := do
  let #[stage] := vc.part.stages | throw "template: expected a single stage"
  if stage.aneProgram.stripCount != 1 then throw "template: strip cascades are unsupported"
  let cm := stage.compiled
  let some kernel := cm.info.kernelSection | throw "template: no kernel section"
  let text := cm.info.textSection
  let tasks ← decodeTaskStream cm.info.target (← readSlice cm.hwx text.offset.toNat text.size.toNat)
  let split := stage.aneProgram.graph.nodes
  let machine := cm.machine.tasks
  let convNodes := (Array.range split.size).filter fun i => isConv split[i]!.op
  let convTasks := (Array.range machine.size).filter fun i => isConv machine[i]!.op
  if tasks.size != machine.size || convNodes.size != convTasks.size then
    throw "template: inconsistent task mapping"
  let mut slices : Array Slice := #[]
  for h : node in [:vc.prog.graph.nodes.size] do
    let nd := vc.prog.graph.nodes[node]
    if !isConv nd.op then continue
    let .neConv 1 1 1 1 _ .dense cin cout (.quant q) none .. := nd.op
      | throw s!"template: {nd.name} requires an unbiased quantized 1x1 projection"
    unless (q.format == .int8 || q.format == .int4) && q.zeroPoints.isNone &&
        q.storedScales.size == cout do
      throw s!"template: {nd.name} requires signed per-channel weights without zero points"
    let mut first := 0
    for _ in [:convTasks.size] do
      if first == cout then break
      let some ti := convTasks[slices.size]? | throw "template: missing projection task"
      let ni := convNodes[slices.size]!
      let .neConv _ _ _ _ _ _ k dc (.quant sq) _ .. := machine[ti]!.op
        | throw "template: expected a quantized task"
      -- A single-channel tail stores its scale in a register, not the kernel.
      if dc <= 1 || k != cin || first + dc > cout || sq.format != q.format ||
          sq.scalePexp != q.scalePexp || sq.storedScales.size != dc ||
          split[ni]!.op != machine[ti]!.op then
        throw s!"template: {nd.name} has incompatible slices or a register scale"
      let (off, size) ← kernelRange tasks[ti]! kernel.size.toNat
      let offset := kernel.offset.toNat + off
      if slices.any (fun p => offset < p.offset + p.size && p.offset < offset + size) then
        throw "template: shared kernel ranges are unsupported"
      slices := slices.push ⟨node, first, ni, ti, offset, size⟩
      first := first + dc
    if first != cout then throw "template: incomplete output channel coverage"
  if slices.isEmpty || slices.size != convTasks.size then throw "template: unmatched projections"
  return (stage, slices)

private def replaceWeight (op : AneOp) (q : QuantWeightSpec) : Except String AneOp :=
  match op with
  | .neConv kh kw sy sx pad mode cin cout _ bias act tiling id label hx vy edge =>
    .ok (.neConv kh kw sy sx pad mode cin cout (.quant q) bias act tiling id label hx vy edge)
  | _ => .error "template: invalid projection node"

/-- Ignore only the two variable fields. The exponent, scale count, topology,
    target, placement and all non-projection ops must still match the seed. -/
private def shapeOf (prog : AneProgram) : Except String AneProgram := do
  let nodes ← prog.graph.nodes.mapM fun nd => do
    let .neConv _ _ _ _ _ _ cin cout (.quant q) .. := nd.op | return nd
    if q.codes.size != cin * cout || q.storedScales.size != cout then
      throw "template: expected per-channel 1×1 weights"
    return { nd with op := ← replaceWeight nd.op { q with codes := .empty, storedScales := #[] } }
  return { prog with graph := { prog.graph with nodes } }

/-- An unsupported seed simply disables reuse, including single-channel
    tails with register scales. No tensor-to-task mapping escapes this module. -/
def prepare? (seed : VerifiedUnifiedChain) : Option Template := do
  let .dag vc := seed.kind | none
  let (stage, slices) ← (plan vc).toOption
  return ⟨← (shapeOf vc.prog).toOption, stage, slices⟩

private def Template.patch (t : Template) (prog : AneProgram) :
    Except String (CompiledMachineProgram × AneProgram) := do
  unless (← shapeOf prog) == t.shape do throw "template: different program"
  let cm := t.stage.compiled
  let final := t.stage.aneProgram
  let mut hwx := cm.hwx
  let mut nodes := final.graph.nodes
  let mut tasks := cm.machine.tasks
  for s in t.slices do
    let .neConv _ _ _ _ _ _ cin _ (.quant q) .. := prog.graph.nodes[s.sourceNode]!.op
      | throw "template: missing source weights"
    let mt := tasks[s.task]!
    let .neConv cp lut? _ := mt.tilePlan | throw "template: missing convolution tiling"
    let slice ← sliceQuantWeightSpec q s.first cp.shape.cout cin 1
    let packed ← packQuantKernel cm.machine.target cp.shape cp.tiling slice none lut?
    if packed.bytes.size != s.size then throw "template: kernel size changed"
    hwx := packed.bytes.copySlice 0 hwx s.offset s.size
    let op ← replaceWeight mt.op slice
    tasks := tasks.set! s.task { mt with op }
    nodes := nodes.set! s.splitNode { nodes[s.splitNode]! with op }
  let rebound := { cm with hwx, machine := { cm.machine with tasks } }
  validateDonationsHwx prog rebound
  return (rebound, { final with graph := { final.graph with nodes } })

/-- Attempt reuse only for an ordinary single stage. The fresh, unsplit
    program is always the source passed to the independent chain sealer. -/
def Template.tryCompile (t : Template) (prog : AneProgram) : Except String VerifiedUnifiedChain := do
  let (cm, final) ← t.patch prog
  sealUnifiedSingle prog cm final

/-- A hint cannot turn a valid compilation into an error. Honor explicit
    strip modes and retry from scratch even on a failed seal. -/
def compileSingle (prog : AneProgram) (stripMode : StripMode) (allowWStrip : Bool)
    (hint : Option Template) : Except String VerifiedUnifiedChain := do
  if let some t := hint then
    if stripMode == .off && !allowWStrip then
      if let .ok chain := t.tryCompile prog then return chain
  let (final, cm) ← compileAneProgram prog stripMode allowWStrip
  sealUnifiedSingle prog cm final

end Vane.WeightTemplate
