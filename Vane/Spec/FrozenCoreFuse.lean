module

public import Vane.IR.Semantics
public import Vane.IR.Passes.CoreFuse

@[expose] public section

namespace Vane.Spec

open Vane.IR
open Vane.Conv
open Vane.Lut

-- ============================================================================
-- Frozen Whole-Graph Soundness Specifications for CoreFuse Passes
-- ============================================================================

/-- Algebraic law for SiLU fusion under any `CoreOp` semantics `sem`:
    whenever `sigmoid(x) = s` at `sigTy = outTy` and either `mul(x, s) = y` or `mul(s, x) = y`
    at `outTy`, then `silu(x) = y` at the same output type `outTy`. -/
def SiluFusionLaw {α : Type} (sem : OpSemantics CoreOp α) : Prop :=
  ∀ (x s y : TensorVal α) (sigTy outTy : TensorType),
    sigTy = outTy →
    sem.evalOp (.lut (.lut .sigmoid)) [x] [sigTy] = some [s] →
    (sem.evalOp (.elemBinary .mul) [x, s] [outTy] = some [y] ∨
     sem.evalOp (.elemBinary .mul) [s, x] [outTy] = some [y]) →
    sem.evalOp (.lut (.lut .silu)) [x] [outTy] = some [y]

/-- Algebraic law for `Conv + Act` epilogue fusion under any `CoreOp` semantics `sem`:
    whenever an unfused `conv(..., act = .none)` produces `c` at `convTy = outTy` and
    a fusible activation `.lut neAct` (`neActToConvAct neAct = some convAct`) maps `c` to `y`
    at `outTy`, then `conv(..., act = convAct)` directly produces `y` at `outTy`. -/
def ConvActFusionLaw {α : Type} (sem : OpSemantics CoreOp α) : Prop :=
  ∀ (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (hasBias : Bool)
    (neAct : NeActSpec) (convAct : ConvActivation)
    (convIns : List (TensorVal α)) (c y : TensorVal α) (convTy outTy : TensorType),
    neActToConvAct neAct = some convAct →
    convTy = outTy →
    sem.evalOp (.conv kh kw sh sw pads groups hasBias .none) convIns [convTy] = some [c] →
    sem.evalOp (.lut neAct) [c] [outTy] = some [y] →
    sem.evalOp (.conv kh kw sh sw pads groups hasBias convAct) convIns [outTy] = some [y]

/-- Non-vacuity witness: there exists a concrete `OpSemantics CoreOp Rat` simultaneously
    satisfying `SiluFusionLaw` and `ConvActFusionLaw` on non-trivial inputs:
    1. `SiluFusionLaw` hypotheses fire on concrete tensors (`sigmoid` then `mul`);
    2. `ConvActFusionLaw` hypotheses fire on concrete tensors (`conv(..., .none)` then `relu`);
    3. `conv(..., .none)` genuinely depends on its inputs (two input lists yield distinct outputs). -/
def CoreFuseLawsInhabited : Prop :=
  ∃ (sem : OpSemantics CoreOp Rat),
    SiluFusionLaw sem ∧
    ConvActFusionLaw sem ∧
    (∃ (x s y : TensorVal Rat) (ty : TensorType),
      sem.evalOp (.lut (.lut .sigmoid)) [x] [ty] = some [s] ∧
      sem.evalOp (.elemBinary .mul) [x, s] [ty] = some [y]) ∧
    (∃ (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (hasBias : Bool)
       (convIns : List (TensorVal Rat)) (c y : TensorVal Rat) (cty : TensorType),
      sem.evalOp (.conv kh kw sh sw pads groups hasBias .none) convIns [cty] = some [c] ∧
      sem.evalOp (.lut .relu) [c] [cty] = some [y]) ∧
    (∃ (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (hasBias : Bool)
       (ins1 ins2 : List (TensorVal Rat)) (c1 c2 : TensorVal Rat) (cty : TensorType),
      sem.evalOp (.conv kh kw sh sw pads groups hasBias .none) ins1 [cty] = some [c1] ∧
      sem.evalOp (.conv kh kw sh sw pads groups hasBias .none) ins2 [cty] = some [c2] ∧
      c1 ≠ c2)

/-- Whole-graph semantic soundness of production `Vane.IR.fuseSiluCore` over all `WellFormed` graphs. -/
def S_fuseSiluCore : Prop :=
  ∀ {α : Type} (sem : OpSemantics CoreOp α),
    SiluFusionLaw sem →
    ∀ (g : SSAGraph CoreOp), WellFormed g → SemRefines sem g (fuseSiluCore g)

/-- Whole-graph semantic soundness of production `Vane.IR.fuseConvActCore` over all `WellFormed` graphs. -/
def S_fuseConvActCore : Prop :=
  ∀ {α : Type} (sem : OpSemantics CoreOp α),
    ConvActFusionLaw sem →
    ∀ (g : SSAGraph CoreOp), WellFormed g → SemRefines sem g (fuseConvActCore g).1

/-- Well-formedness preservation of production `Vane.IR.fuseSiluCore`. -/
def WF_fuseSiluCore : Prop :=
  ∀ (g : SSAGraph CoreOp), WellFormed g → WellFormed (fuseSiluCore g)

/-- Well-formedness preservation of production `Vane.IR.fuseConvActCore`. -/
def WF_fuseConvActCore : Prop :=
  ∀ (g : SSAGraph CoreOp), WellFormed g → WellFormed (fuseConvActCore g).1

end Vane.Spec
