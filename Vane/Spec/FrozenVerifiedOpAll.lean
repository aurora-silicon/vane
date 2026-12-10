module

public import Vane.Frontend.Lower
public import Vane.Spec.FrozenVerifiedOpWave4
public import Vane.Spec.FrozenVerifiedOpWave5
public import Vane.Spec.FrozenVerifiedOpWave6

@[expose] public section

/-!
# Frozen Unified Specifications for the Type-Sealed 0-Legacy ONNX Frontend (`FrozenVerifiedOpAll`)

Spec-owned frozen definitions and statement signatures locking the complete 89-op verified ONNX
universe across Waves 1–6 and pinning the Lean type-enforced `VerifiedOnnxModel` boundary:
- `allVerifiedOnnxOps`: exact concatenation of the 6 wave registries (89 ops, 0 legacy);
- `VerifiedOpAnyWaveProof`: unified proof-carrying certificate witnessing that an ONNX `op_type`
  carries a kernel-checked soundness proof in one of Waves 1–6;
- Frozen `Prop` specifications (`S_allVerifiedOnnxOps_count`, `S_allVerifiedOnnxOps_nodup`,
  `S_parseVerifiedOnnxOp_complete`, `S_parseVerifiedOnnxOp_sound`,
  `S_verifiedOnnxOp_all_sound`, `S_lowerOnnx_type_sealed`) proven in `Vane/Proofs/Frontend.lean`
  and pinned via `spec-pins.sha256` and `Test/Audit.lean`.

Does not import `Vane.Verify` or any backend module; keeps `Vane.Verify` TCB unchanged (5 modules).
-/

namespace Vane.Spec

open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.VerifiedOp
open Vane.Frontend.VerifiedOpWave2
open Vane.Frontend.VerifiedOpWave3
open Vane.Frontend.VerifiedOpWave4
open Vane.Frontend.VerifiedOpWave5
open Vane.Frontend.VerifiedOpWave6
open Vane.Frontend.VerifiedOnnxModel
open Vane.Frontend.Lower

/-- Complete concatenation of all 89 proof-gated ONNX operators across Waves 1–6. -/
def allVerifiedOnnxOps : Array String :=
  verifiedOnnxOps ++
  verifiedOnnxOpsWave2 ++
  verifiedOnnxOpsWave3 ++
  verifiedOnnxOpsWave4 ++
  verifiedOnnxOpsWave5 ++
  verifiedOnnxOpsWave6

/-- Unified proof-carrying certificate witnessing that `opType` has a kernel-checked soundness
    proof in one of the six verified ONNX operator waves (Waves 1–6). -/
inductive VerifiedOpAnyWaveProof (opType : String) : Prop where
  | wave1 (pf : VerifiedOpProof opType)
  | wave2 (pf : VerifiedOpWave2Proof opType)
  | wave3 (pf : VerifiedOpWave3Proof opType)
  | wave4 (pf : VerifiedOpWave4Proof opType)
  | wave5 (pf : VerifiedOpWave5Proof opType)
  | wave6 (pf : VerifiedOpWave6Proof opType)

/-- 1. The combined Wave 1–6 registry contains exactly 89 verified ONNX operators. -/
def S_allVerifiedOnnxOps_count : Prop :=
  allVerifiedOnnxOps.size = 89

/-- 2. The combined Wave 1–6 registry has zero duplicates across or within waves. -/
def S_allVerifiedOnnxOps_nodup : Prop :=
  allVerifiedOnnxOps.toList.Nodup

/-- 3. `parseVerifiedOnnxOp?` accepts a string iff it belongs to the 89-op verified registry. -/
def S_parseVerifiedOnnxOp_complete : Prop :=
  ∀ s : String, (parseVerifiedOnnxOp? s).isSome = true ↔ s ∈ allVerifiedOnnxOps.toList

/-- 4. Every accepted string parses to a `VerifiedOnnxOp` whose canonical `opTypeName` equals
       the input string and which carries a kernel-checked Wave 1–6 soundness proof. -/
def S_parseVerifiedOnnxOp_sound : Prop :=
  ∀ (s : String) (op : VerifiedOnnxOp),
    parseVerifiedOnnxOp? s = some op → op.opTypeName = s ∧ VerifiedOpAnyWaveProof s

/-- 5. Every constructor inhabitant of the closed `VerifiedOnnxOp` inductive carries a
       kernel-checked Wave 1–6 soundness proof. -/
def S_verifiedOnnxOp_all_sound : Prop :=
  ∀ op : VerifiedOnnxOp, VerifiedOpAnyWaveProof op.opTypeName

/-- 6. Lean-kernel type-sealing lock on the ONNX lowering frontend:
       - `decodeOnnxToHighGraph`, `lowerOnnx`, and `compileOnnx` accept ONLY `VerifiedOnnxModel`
         (statically impossible to pass an unsealed raw `OnnxModel`);
       - Every node inside any `VerifiedOnnxModel` carries a kernel-checked Wave 1–6 soundness
         proof (and in particular every model produced by `sealOnnxModel` or `parseVerifiedOnnx`
         has only proof-backed operators). -/
def S_lowerOnnx_type_sealed : Prop :=
  (∃ f : VerifiedOnnxModel → LowerOptions → Except String (SSAGraph HighOp × Nat × Nat),
    f = fun m o => decodeOnnxToHighGraph m o) ∧
  (∃ g : VerifiedOnnxModel → LowerOptions → Except String LowerResult,
    g = fun m o => lowerOnnx m o) ∧
  (∃ h : VerifiedOnnxModel → LowerOptions → Except String CompiledOnnx,
    h = fun m o => compileOnnx m o) ∧
  (∀ (vm : VerifiedOnnxModel) (nd : VerifiedOnnxNode),
    nd ∈ vm.graph.nodes.toList → VerifiedOpAnyWaveProof nd.op.opTypeName) ∧
  (∀ (m : OnnxModel) (vm : VerifiedOnnxModel),
    sealOnnxModel m = .ok vm →
    ∀ nd ∈ vm.graph.nodes.toList, VerifiedOpAnyWaveProof nd.op.opTypeName) ∧
  (∀ (bs : ByteArray) (vm : VerifiedOnnxModel),
    parseVerifiedOnnx bs = .ok vm →
    ∀ nd ∈ vm.graph.nodes.toList, VerifiedOpAnyWaveProof nd.op.opTypeName)

end Vane.Spec
