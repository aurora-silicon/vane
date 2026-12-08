module

public import Vane.Frontend.VerifiedOp

@[expose] public section

/-!
# Frozen Specifications for Proof-Gated ONNX Lowering (`FrozenVerifiedOp`)

Spec-owned frozen definitions and statement signatures for Arch PR 3a (`VerifiedOp`):
- Canonical single-op CoreIR graph constructors (`mkSingleUnaryCoreGraph`, `mkSingleBinaryCoreGraph`);
- Proof-carrying rule certificates (`VerifiedUnaryOpProof`, `VerifiedBinaryOpProof`, `VerifiedOpProof`);
- `GeneralLutOpsReady` predicate capturing well-formedness of the 8 compiled 128-byte `.generalLut`
  tables (`log2`, `exp`, `sigmoid`, `tanh`, `erf`, `sqrt`, `silu`, `inverse`) whose table builder
  uses Lean's opaque `Float` primitives (verified executable in `Test/VerifiedOp.lean`);
- Frozen `Prop` specifications (`S_*`) pinned via `spec-pins.sha256` and `Test/Audit.lean`.

Does not import `Vane.Verify` or any backend module; keeps `Vane.Verify` TCB unchanged (5 modules).
-/

namespace Vane.Spec

open Vane.TaskStream
open Vane.IR
open Vane.Frontend.OnnxSem
open Vane.Frontend.VerifiedOp

-- ============================================================================
-- 1. Canonical Single-Op CoreIR Graph Constructors
-- ============================================================================

/-- Canonical single-node CoreIR graph applying a verified unary `CoreOp` to input `%0`. -/
def mkSingleUnaryCoreGraph (target : Target) (cop : CoreOp) (ty : TensorType) :
    SSAGraph CoreOp where
  target := target
  inputs := #[(0, "x", ty)]
  nodes := #[{ name := "op", op := cop, inputs := #[0], outputs := #[(1, ty)] }]
  outputs := #[1]

/-- Canonical single-node CoreIR graph applying a verified binary `ElemBinaryOp` to `%0, %1`. -/
def mkSingleBinaryCoreGraph (target : Target) (bop : ElemBinaryOp)
    (aTy bTy outTy : TensorType) : SSAGraph CoreOp where
  target := target
  inputs := #[(0, "a", aTy), (1, "b", bTy)]
  nodes := #[{ name := "op", op := .elemBinary bop, inputs := #[0, 1], outputs := #[(2, outTy)] }]
  outputs := #[2]

-- ============================================================================
-- 2. Proof-Carrying Rule Certificates & LUT Non-Vacuity Predicate
-- ============================================================================

/-- Proof-carrying soundness certificate for a verified unary ONNX lowering rule. -/
structure VerifiedUnaryOpProof (opType : String) (cop : CoreOp) : Prop where
  lower_eq : lowerVerifiedUnaryOp? opType = some cop
  node_sound : ∀ x outTy,
    coreFp16Sem.evalOp cop [x] [outTy] = (evalOnnxUnaryFp16 opType x outTy).map (fun r => [r])
  graph_sound : ∀ target x y outTy env,
    evalOnnxUnaryFp16 opType x outTy = some y →
    env 0 = some x →
    evalCoreFp16Outputs (mkSingleUnaryCoreGraph target cop outTy) env = some [y]

/-- Proof-carrying soundness certificate for a verified binary ONNX lowering rule. -/
structure VerifiedBinaryOpProof (opType : String) (bop : ElemBinaryOp) : Prop where
  lower_eq : lowerVerifiedBinaryOp? opType = some bop
  node_sound : ∀ x z outTy,
    coreFp16Sem.evalOp (.elemBinary bop) [x, z] [outTy] =
      (evalOnnxBinaryFp16 opType x z outTy).map (fun r => [r])
  graph_sound : ∀ target x z y aTy bTy outTy env,
    evalOnnxBinaryFp16 opType x z outTy = some y →
    x.shape = aTy.shape.toList →
    z.shape = bTy.shape.toList →
    env 0 = some x →
    env 1 = some z →
    evalCoreFp16Outputs (mkSingleBinaryCoreGraph target bop aTy bTy outTy) env = some [y]

/-- Unified proof-carrying certificate witnessing that `opType` is lowered by the verified registry
    with a kernel-checked bit-exact FP16 soundness proof. -/
inductive VerifiedOpProof (opType : String) : Prop where
  | unary (cop : CoreOp) (pf : VerifiedUnaryOpProof opType cop)
  | binary (bop : ElemBinaryOp) (pf : VerifiedBinaryOpProof opType bop)

/-- Well-formedness of all 8 compiled 128-byte `.generalLut` tables used by Wave 1 transcendental
    and reciprocal ONNX ops. (Lean 4's kernel treats `Float.toBits` as opaque, so kernel proofs
    parameterize over `GeneralLutOpsReady` for `.generalLut` ops while proving unconditional
    `isSome = true` for all 9 PE/PWL ops; `Test/VerifiedOp.lean` verifies all 8 tables at runtime.) -/
def GeneralLutOpsReady : Prop :=
  (extractNeActOp? (.lut .log2)).isSome = true ∧
  (extractNeActOp? (.lut .exp)).isSome = true ∧
  (extractNeActOp? (.lut .sigmoid)).isSome = true ∧
  (extractNeActOp? (.lut .tanh)).isSome = true ∧
  (extractNeActOp? (.lut .erf)).isSome = true ∧
  (extractNeActOp? (.lut .sqrt)).isSome = true ∧
  (extractNeActOp? (.lut .silu)).isSome = true ∧
  (extractNeActOp? (.lut .inverse)).isSome = true

-- ============================================================================
-- 3. Frozen Top-Level Theorem Specifications
-- ============================================================================

def S_lowerVerifiedUnaryOp_coreFp16Sem_sound : Prop :=
  ∀ (opType : String) (cop : CoreOp) (x : TensorVal UInt16) (outTy : TensorType),
    lowerVerifiedUnaryOp? opType = some cop →
    coreFp16Sem.evalOp cop [x] [outTy] = (evalOnnxUnaryFp16 opType x outTy).map (fun r => [r])

def S_lowerVerifiedBinaryOp_coreFp16Sem_sound : Prop :=
  ∀ (opType : String) (bop : ElemBinaryOp) (x z : TensorVal UInt16) (outTy : TensorType),
    lowerVerifiedBinaryOp? opType = some bop →
    coreFp16Sem.evalOp (.elemBinary bop) [x, z] [outTy] =
      (evalOnnxBinaryFp16 opType x z outTy).map (fun r => [r])

def S_verifiedOnnxOps_all_sound : Prop :=
  ∀ opType ∈ verifiedOnnxOps.toList, VerifiedOpProof opType

def S_verifiedOnnxOps_complete_unary : Prop :=
  ∀ (opType : String) (cop : CoreOp),
    lowerVerifiedUnaryOp? opType = some cop → opType ∈ verifiedOnnxOps.toList

def S_verifiedOnnxOps_complete_binary : Prop :=
  ∀ (opType : String) (bop : ElemBinaryOp),
    lowerVerifiedBinaryOp? opType = some bop → opType ∈ verifiedOnnxOps.toList

def S_verifiedOnnxOps_nodup : Prop :=
  verifiedOnnxOps.toList.Nodup

def S_verifiedOnnxOps_unary_binary_disjoint : Prop :=
  ∀ (opType : String),
    ¬ ((lowerVerifiedUnaryOp? opType).isSome ∧ (lowerVerifiedBinaryOp? opType).isSome)

def S_evalOnnxScalarUnaryFp16_isSome : Prop :=
  GeneralLutOpsReady → ∀ (uop : OnnxScalarUnaryOp), (evalOnnxScalarUnaryFp16? uop).isSome = true

def S_evalOnnxScalarBinaryFp16_isSome : Prop :=
  GeneralLutOpsReady → ∀ (bop : OnnxScalarBinaryOp), (evalOnnxScalarBinaryFp16? bop).isSome = true

end Vane.Spec
