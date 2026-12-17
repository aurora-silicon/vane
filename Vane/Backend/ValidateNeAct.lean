module

public import Vane.Spec.NeActAneDesc

@[expose] public section

/-!
# Expected NE activation LUT configurations for translation validation

Defines `expectedPwlLut?`, `pwlToLutTable`, and `expectedLutConfig?` mapping each modelled
`NeActOpDesc` to its expected 128-byte `Machine.LutTable`, `neScale`, and optional `scalarBias`
input shift. Reused by the DAG, H-strip, W-strip, and 2D-strip translation validators. Outside
the 5-module verifier TCB (`Vane/Verify.lean` does not import this module).
-/

namespace Vane.Backend.ValidateNeAct

open Vane.Float16
open Vane.Spec
open Vane.Spec.Machine

/-- Expected decoded `PwlLut` table for each modelled standalone NE activation op
    (`none` for non-LUT ops `copy` and `relu`). -/
def expectedPwlLut? : NeActOpDesc → Option Machine.PwlLut
  | .copy => none
  | .relu => none
  | .relu6 =>
    some { lo := 0x0000, hi := 0x4600, outLo := 0x0000, outHi := 0x4600,
           f0 := 0x0000, ls := 0x3c00, rs := 0x3c00, mode := 0x0001 }
  | .clip lo hi =>
    some { lo := lo, hi := hi, outLo := lo, outHi := hi,
           f0 := f16Clamp 0x0000 lo hi, ls := 0x3c00, rs := 0x3c00, mode := 0x0001 }
  | .abs =>
    some { lo := 0xfc00, hi := 0x7c00, outLo := 0x7c00, outHi := 0x7c00,
           f0 := 0x0000, ls := 0xbc00, rs := 0x3c00, mode := 0x0021 }
  | .sign =>
    some { lo := 0x8001, hi := 0x0001, outLo := 0xbc00, outHi := 0x3c00,
           f0 := 0x0000, ls := 0x0000, rs := 0x0000, mode := 0x0001 }
  | .threshold a =>
    some { lo := a, hi := 0x7c00, outLo := a, outHi := 0x7c00,
           f0 := if f16Ord 0x0000 ≤ f16Ord a then a else 0x0000,
           ls := 0x3c00, rs := 0x3c00, mode := 0x0001 }
  | .thresholdedRelu a =>
    some { lo := a, hi := 0x7c00, outLo := 0x0000, outHi := 0x7c00,
           f0 := 0x0000, ls := 0x3c00, rs := 0x3c00, mode := 0x0001 }
  | .clampMax v =>
    some { lo := v, hi := 0x7c00, outLo := v, outHi := 0x7c00,
           f0 := if f16Ord 0x0000 ≤ f16Ord v then v else 0x0000,
           ls := 0x3c00, rs := 0x3c00, mode := 0x0001 }
  | .clampMin v =>
    some { lo := 0xfc00, hi := v, outLo := 0xfc00, outHi := v,
           f0 := if f16Ord 0x0000 ≥ f16Ord v then v else 0x0000,
           ls := 0x3c00, rs := 0x3c00, mode := 0x0001 }
  | .generalLut _ _ _ => none

/-- Lift an exact `Machine.PwlLut` into its corresponding general 128-byte `Machine.LutTable`. -/
def pwlToLutTable (p : Machine.PwlLut) : Machine.LutTable :=
  { lo := p.lo, hi := p.hi, outLo := p.outLo, outHi := p.outHi,
    ys := Array.replicate 33 p.f0,
    ls := p.ls, li := 0x0000, rs := p.rs, ri := 0x0000,
    k := 0x0040, mode := p.mode }

/-- Expected decoded `(LutTable, preScale, inputShift?)` for any LUT-backed `NeActOpDesc`
    (`none` for non-LUT ops `copy` and `relu`). -/
def expectedLutConfig? : NeActOpDesc → Option (Machine.LutTable × UInt16 × Option UInt16)
  | .generalLut tbl preScale shift? => some (tbl, preScale, shift?)
  | op => (expectedPwlLut? op).map fun pwl => (pwlToLutTable pwl, 0x3c00, none)

end Vane.Backend.ValidateNeAct
