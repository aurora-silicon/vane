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

/-- Sealing preserves the exact HWX bytes and LOAD sections. -/
theorem sealHwx_hwx_sections
    {hwx : ByteArray} {sections : LoadSections} {vh : VerifiedHwx}
    (h : sealHwx hwx sections = .ok vh) :
    vh.hwx = hwx ∧ vh.sections = sections := by
  unfold sealHwx at h
  cases hVal : validateHwx hwx with
  | error e => simp [bind, Except.bind, hVal] at h
  | ok info =>
    simp only [bind, Except.bind, hVal] at h
    cases hVer : verifyHwxTasksSummary hwx info true with
    | error e => simp [hVer] at h
    | ok summary =>
      simp only [hVer] at h
      cases hSec : validateSectionsWithInfo info sections with
      | error e => simp [hSec] at h
      | ok u =>
        simp only [hSec, pure, Except.pure] at h
        cases h
        exact ⟨rfl, rfl⟩

/-- Target-checked sealing preserves the exact HWX bytes and LOAD sections. -/
theorem sealHwxWithTarget_hwx_sections
    {expectedTarget : Target} {hwx : ByteArray} {sections : LoadSections} {vh : VerifiedHwx}
    (h : sealHwxWithTarget expectedTarget hwx sections = .ok vh) :
    vh.hwx = hwx ∧ vh.sections = sections := by
  unfold sealHwxWithTarget at h
  cases hSeal : sealHwx hwx sections with
  | error e => simp [bind, Except.bind, hSeal] at h
  | ok vh0 =>
    simp only [bind, Except.bind, hSeal] at h
    split at h
    · cases h
    · simp only [pure, Except.pure] at h
      cases h
      exact sealHwx_hwx_sections hSeal

end Vane.VerifiedHwx
