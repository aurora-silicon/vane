module

public import Vane.Spec.Machine

@[expose] public section

/-!
# Shared translation validator helpers for Planar Engine tasks

Provides shared guard/option combinators (`guardOk`, `requireSome`, `requireNone`) and
PE register checks (`checkChainReg`, `checkDisabledSrc2`) reused by the DAG, H-strip, W-strip,
and 2D-strip translation validators. Outside the 5-module verifier TCB (`Vane/Verify.lean` does
not import this module).
-/

namespace Vane.Backend.ValidatePe

open Vane.Binary
open Vane.Float16
open Vane.Register
open Vane.Spec

/-- Require `cond = true`, failing with `msg` otherwise. -/
def guardOk (cond : Bool) (msg : String) : Except String Unit :=
  if cond then .ok () else .error msg

/-- Require an `Option` to be `some`, failing with `msg` otherwise. -/
def requireSome {α : Type} (o : Option α) (msg : String) : Except String α :=
  match o with
  | some a => .ok a
  | none => .error msg

/-- Require an `Option` to be `none`, failing with `msg a` if `some a`. -/
def requireNone {α : Type} (o : Option α) (msg : α → String) : Except String Unit :=
  match o with
  | none => .ok ()
  | some a => .error (msg a)

/-- Check that a chain constant register is absent or holds the exact widened fp16 word. -/
def checkChainReg (ws : Array DecodedWrite) (addr : Nat) (expected : Option UInt16) (name : String) :
    Except String Unit :=
  match expected, ws.find? (·.byteAddr == addr) with
  | none, none => .ok ()
  | none, some _ => .error s!"PE validator: unexpected {name} register ({toHex addr})"
  | some _, none => .error s!"PE validator: missing {name} register ({toHex addr})"
  | some h, some w =>
    if w.value != f16ToF32Bits h then
      .error s!"PE validator: {name} word {toHex w.value.toNat} != expected {toHex (f16ToF32Bits h).toNat}"
    else if !Machine.isWidenedF16 w.value then
      .error s!"PE validator: {name} word {toHex w.value.toNat} is not a widened fp16 constant"
    else
      .ok ()

/-- Check that `src2Cfg`, if present in a one-source PE task, holds the disabled value. -/
def checkDisabledSrc2 (ws : Array DecodedWrite) : Except String Unit :=
  match ws.find? (·.byteAddr == regSrc2Cfg) with
  | none => .ok ()
  | some s2 =>
    guardOk (s2.value == src2CfgValue)
      s!"PE validator: unexpected enabled second source port ({toHex s2.value.toNat})"

end Vane.Backend.ValidatePe
