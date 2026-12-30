module

import Vane.Elf.ServerEmit
import Vane.Elf.SpatialServerEmit
public import Vane.UnifiedChain
public import Vane.Spec.OnnxGraphSem
import Vane.Frontend.Lower

public section

/-!
# Sealed `VaneServer` ELF64 Tokens & Entrypoints (`Vane.Elf.Elf64Emit`)

Defines the sealed `VerifiedElf` and `VerifiedServerElf` tokens (with private constructors so
neither can be forged outside `Vane.Elf.Elf64Emit`) and the CLI entrypoints
`compileChainToVerifiedServerElf` / `compileOnnxToVerifiedServerElf` delegating directly to
`Vane.Elf.ServerEmit.compileChainToServerElfRaw`.
-/

namespace Vane.Elf

open Vane.UnifiedChain
open Vane.Frontend.Lower
open Vane.Spec

/-- Sealed standalone static `aarch64-linux` ELF64 executable compiled from a semantically
    verified `VerifiedUnifiedChain`. Its constructor `mk` is private so no code outside
    `Vane.Elf.Elf64Emit` can forge a `VerifiedElf` token. -/
structure VerifiedElf where
  private mk ::
  bytes : ByteArray
  chain : VerifiedUnifiedChain

/-- Sealed persistent `VaneServer` static `aarch64-linux` ELF64 executable paired with its
    verified compile-time FP16 guards and ping-pong `SHM_SLOT` geometry. Its `elf : VerifiedElf`
    can be written to disk strictly through `Vane.Cli.writeVerifiedElf`. -/
structure VerifiedServerElf where
  private mk ::
  elf         : VerifiedElf
  reqNonNaN   : Bool
  reqNeNorm   : Bool
  shmNumSlots : Nat
  slotStride  : Nat
  inOffset    : Nat
  inBytes     : Nat
  outOffset   : Nat
  outBytes    : Nat
  totalSize   : Nat
  inputs      : Array (String × Nat)
  outputs     : Array (String × Nat)

/-- Extract ordered `(name, byteSize)` pairs for every runtime graph input and output of a
    `VerifiedUnifiedChain` (`.dag` or `.spatialTile`), matching the exact contiguous `SHM_SLOT`
    packing order. -/
private def extractDagIoMeta (chain : VerifiedUnifiedChain) (expectedOutBytes : Nat) :
    Except String (Array (String × Nat) × Array (String × Nat)) :=
  match chain.kind with
  | .spatialTile vt =>
    extractSpatialIoMeta vt expectedOutBytes
  | .dag vc => do
    let part := vc.part
    let inputs := part.inputs.map (fun i => (i.name, i.bytes))
    let outputs ← part.outputs.mapM fun o =>
      match part.stages[o.stageIdx]? with
      | some st =>
        match st.outputs[o.outputIdx]? with
        | some outInfo => pure (o.name, Vane.Backend.Partition.alignedSurfaceBytes4D outInfo.shape)
        | none => .error s!"compile-server-elf: graph output '{o.name}' outputIdx {o.outputIdx} out of range"
      | none => .error s!"compile-server-elf: graph output '{o.name}' stageIdx {o.stageIdx} out of range"
    pure (inputs, outputs)

/-- Compile a sealed `VerifiedUnifiedChain` into a sealed `VerifiedServerElf`. -/
def compileChainToVerifiedServerElf (chain : VerifiedUnifiedChain) :
    Except String VerifiedServerElf := do
  let (bytes, srv) ← compileChainToServerElfRaw chain
  let lay := srv.shmSlotLayout
  let (inputs, outputs) ← extractDagIoMeta chain lay.outBytes
  pure (VerifiedServerElf.mk (VerifiedElf.mk bytes chain)
    srv.reqNonNaN srv.reqNeNorm lay.numSlots lay.slotStride
    lay.inOffset lay.inBytes lay.outOffset lay.outBytes lay.totalSize
    inputs outputs)

/-- Compile self-contained static-shape FP16 ONNX bytes into a sealed `VerifiedServerElf` for CLI
    disk emission via `Vane.Cli.writeVerifiedElf`. -/
def compileOnnxToVerifiedServerElf (rawOnnx : ByteArray) (opts : CompileOnnxOpts := {}) :
    Except String VerifiedServerElf := do
  let chain ← compileOnnxBytes rawOnnx opts
  compileChainToVerifiedServerElf chain

end Vane.Elf
