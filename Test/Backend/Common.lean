module

import Vane.Spec.CoreFp16Sem
public import Vane.IR.Semantics
public import Vane.Spec.DagAneDesc

public section

open Vane.Pe
open Vane.IR
open Vane.Ane
open Vane.Spec
open Vane.Spec.Machine

/-!
# Shared Test Helpers for `Test.Backend` (`Test/Backend/Common.lean`)
-/

namespace BackendCommon

/-- Compute the expected single-output surface bytes of a `MultiDagAneProgram` from
    `multiDagAneSem`. -/
def expectedDagBytes (aneIn : AneProgram) (h : MultiDagAneProgram aneIn)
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

/-- Build a 4D `CoreOp` input environment using the supplied deterministic tensor generator. -/
def mkCoreEnv4D (mkT : (d : TensorDims) → Nat → Tensor UInt16 d)
    (g : SSAGraph CoreOp) (seed : Nat) : Except String (Env UInt16) := do
  let mut env : Env UInt16 := Env.empty
  for h : i in [:g.inputs.size] do
    let (vid, _, ty) := g.inputs[i]
    let some d := parseDims4D? ty.shape
      | throw s!"mkCoreEnv: input %{vid} does not have positive 4D shape {ty.shape.toList}"
    let t := mkT d (seed + i * 17)
    env := Env.set env vid (tensorToTensorVal d t)
  pure env

end BackendCommon
