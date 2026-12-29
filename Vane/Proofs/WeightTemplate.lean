module

public import Vane.WeightTemplate
import all Vane.WeightTemplate
import Vane.Proofs.ProofHelpers

public section

namespace Vane.Proofs

open Vane.WeightTemplate Vane.UnifiedChain Vane.Proofs.ProofHelpers

/-- A tiled seed cannot change even the error behavior of a subsequent
    single-stage compilation. -/
theorem tiled_seed_fallback {seed : VerifiedUnifiedChain} {vt}
    (h : seed.kind = .spatialTile vt) (prog : Vane.Ane.AneProgram) (mode allowWStrip) :
    compileSingle prog mode allowWStrip (prepare? seed) =
      compileSingle prog mode allowWStrip none := by
  simp [prepare?, h]

/-- Whether reuse succeeds or falls back, the seal is for the current program.
    No property of the seed, matching logic, offsets or patcher is assumed. -/
theorem compileSingle_sealed {prog : Vane.Ane.AneProgram} {mode allowWStrip hint}
    {chain : VerifiedUnifiedChain} (h : compileSingle prog mode allowWStrip hint = .ok chain) :
    ∃ cm final, sealUnifiedSingle prog cm final = .ok chain := by
  have fresh (hs : (do
      let (final, cm) ← Vane.Backend.SyncAndEmit.compileAneProgram prog mode allowWStrip
      sealUnifiedSingle prog cm final) = .ok chain) :
      ∃ cm final, sealUnifiedSingle prog cm final = .ok chain := by
    obtain ⟨⟨final, cm⟩, _, hSeal⟩ := except_bind_ok hs
    exact ⟨cm, final, hSeal⟩
  unfold compileSingle at h
  split at h
  · rename_i t
    split at h
    · split at h
      · rename_i c hc
        cases h
        unfold Template.tryCompile at hc
        obtain ⟨⟨cm, final⟩, _, hSeal⟩ := except_bind_ok hc
        exact ⟨cm, final, hSeal⟩
      · exact fresh h
    · exact fresh h
  · exact fresh h

end Vane.Proofs
