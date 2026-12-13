module

public import Vane.Sections
public import Vane.Verify

public section

namespace Vane.VerifiedHwx

open Vane.TaskStream
open Vane.Hwx
open Vane.Sections
open Vane.Verify

/-- Sealed token witnessing that an HWX binary and its four host-built LOAD sections have
    passed full container validation (`validateHwx`), strict task-legality verification
    (`verifyHwxTasksSummary ... true`), and section validation (`validateSectionsWithInfo`).
    Its constructor is private so no code outside `Vane.VerifiedHwx` can forge a token. -/
structure VerifiedHwx where
  private mk ::
  hwx : ByteArray
  info : HwxInfo
  sections : LoadSections
  summary : TaskVerifySummary

/-- Seal a compiled HWX binary and its four LOAD sections into a `VerifiedHwx` token. -/
def sealHwx (hwx : ByteArray) (sections : LoadSections) : Except String VerifiedHwx := do
  let info ← validateHwx hwx
  let summary ← verifyHwxTasksSummary hwx info (requireKnownTask := true)
  validateSectionsWithInfo info sections
  pure { hwx, info, sections, summary }

/-- Seal a compiled HWX binary and its four LOAD sections, additionally enforcing that the
    validated container target matches `expectedTarget`. -/
def sealHwxWithTarget
    (expectedTarget : Target) (hwx : ByteArray) (sections : LoadSections) :
    Except String VerifiedHwx := do
  let vh ← sealHwx hwx sections
  if vh.info.target != expectedTarget then
    throw s!"verified HWX target mismatch: expected {expectedTarget.name}, got {vh.info.target.name}"
  pure vh

end Vane.VerifiedHwx
