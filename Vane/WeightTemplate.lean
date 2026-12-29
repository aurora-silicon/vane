module

public import Vane.UnifiedChain

public section

/-!
Reuse the schedule of a sealed, single-stage projection graph. The template is a
packing recipe, never a certificate for the next layer. Only the ordinary chain
sealer can release a rebound program.
-/

namespace Vane.WeightTemplate

open Vane.Binary Vane.Register Vane.Quant Vane.Ane Vane.UnifiedChain
open Vane.Backend.SyncAndEmit Vane.Backend.Partition

/-- One logical projection before output-channel splitting. The scale exponent
    lives in the task stream and stays fixed for the lifetime of the template. -/
structure Slot where
  node : Nat
  name : String
  cin : Nat
  cout : Nat
  format : QuantFormat
  scalePexp : Nat

/-- Row-major [cout, cin], one byte per code (including INT4). Supply exact
    positive FP16 scale words representing scale * 2^slot.scalePexp. -/
structure Binding where
  node : Nat
  codes : ByteArray
  storedScales : Array UInt16

private structure Slice where
  slot : Nat
  first : Nat
  splitNode : Nat
  task : Nat
  offset : Nat
  size : Nat

structure Template where
  private mk ::
  slots : Array Slot
  source : AneProgram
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
    Except String (Array Slot × CompiledStage × Array Slice) := do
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
  let mut slots := #[]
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
      slices := slices.push ⟨slots.size, first, ni, ti, offset, size⟩
      first := first + dc
    if first != cout then throw "template: incomplete output channel coverage"
    slots := slots.push (⟨node, nd.name, cin, cout, q.format, q.scalePexp⟩ : Slot)
  if slots.isEmpty || slices.size != convTasks.size then throw "template: unmatched projections"
  return (slots, stage, slices)

/-- Compile the correspondence between logical projections, SOK slices and
    hardware tasks once. Only unbiased, signed, per-channel 1×1 projections are
    variable. Other operations, including standalone LUTs, remain fixed. -/
def prepare (seed : VerifiedUnifiedChain) : Except String Template := do
  let .dag vc := seed.kind | throw "template: expected a DAG"
  let (slots, stage, slices) ← plan vc
  return ⟨slots, vc.prog, stage, slices⟩

private def replaceWeight (op : AneOp) (q : QuantWeightSpec) : Except String AneOp :=
  match op with
  | .neConv kh kw sy sx pad mode cin cout _ bias act tiling id label hx vy edge =>
    .ok (.neConv kh kw sy sx pad mode cin cout (.quant q) bias act tiling id label hx vy edge)
  | _ => .error "template: invalid projection node"

/-- Semantic source for a binding, independent of any task or kernel offsets. -/
def Template.instantiate (t : Template) (weights : Array Binding) : Except String AneProgram := do
  if weights.size != t.slots.size then throw "template: wrong number of projections"
  let mut nodes := t.source.graph.nodes
  for h : i in [:t.slots.size] do
    let slot := t.slots[i]
    let some w := weights[i]? | throw "template: missing projection"
    if w.node != slot.node then throw s!"template: expected projection at node {slot.node}"
    if w.codes.size != slot.cin * slot.cout || w.storedScales.size != slot.cout then
      throw s!"template: wrong code or scale count for {slot.name}"
    let nd := nodes[slot.node]!
    let q : QuantWeightSpec := {
      format := slot.format, codes := w.codes
      scalePexp := slot.scalePexp, storedScales := w.storedScales }
    nodes := nodes.set! slot.node { nd with op := ← replaceWeight nd.op q }
  return { t.source with graph := { t.source.graph with nodes } }

private def Template.patch (t : Template) (prog : AneProgram) :
    Except String (CompiledMachineProgram × AneProgram) := do
  let cm := t.stage.compiled
  let final := t.stage.aneProgram
  let mut hwx := cm.hwx
  let mut nodes := final.graph.nodes
  let mut tasks := cm.machine.tasks
  for s in t.slices do
    let some slot := t.slots[s.slot]? | throw "template: missing slot"
    let .neConv _ _ _ _ _ _ _ _ (.quant q) .. := prog.graph.nodes[slot.node]!.op
      | throw "template: missing source weights"
    let mt := tasks[s.task]!
    let .neConv cp lut? _ := mt.tilePlan | throw "template: missing convolution tiling"
    let slice ← sliceQuantWeightSpec q s.first cp.shape.cout slot.cin 1
    let packed ← packQuantKernel cm.machine.target cp.shape cp.tiling slice none lut?
    if packed.bytes.size != s.size then throw "template: kernel size changed"
    hwx := packed.bytes.copySlice 0 hwx s.offset s.size
    let op ← replaceWeight mt.op slice
    tasks := tasks.set! s.task { mt with op }
    nodes := nodes.set! s.splitNode { nodes[s.splitNode]! with op }
  let rebound := { cm with hwx, machine := { cm.machine with tasks } }
  validateDonationsHwx prog rebound
  return (rebound, { final with graph := { final.graph with nodes } })

/-- Bind every slot in source order. Recheck the resulting HWX against the
    unsplit graph with the new weights, including task safety, DAG semantics
    and load sections. Never return partially patched bytes on failure. -/
def Template.bind (t : Template) (weights : Array Binding) : Except String VerifiedUnifiedChain := do
  let prog ← t.instantiate weights
  let (cm, final) ← t.patch prog
  sealUnifiedSingle prog cm final

end Vane.WeightTemplate
