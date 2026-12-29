module

public import Vane.WeightTemplate
public import Vane.Spec.FrozenE2E
import all Vane.WeightTemplate
import all Vane.Proofs.E2E
import all Vane.UnifiedChain
import Vane.Proofs.ProofHelpers

public section

namespace Vane.Proofs

open Vane.WeightTemplate Vane.UnifiedChain Vane.Spec Vane.Proofs.ProofHelpers

/-- Template planning preserves the unsplit semantic program of the seed. -/
theorem prepare_source {seed : VerifiedUnifiedChain} {t : Template}
    (h : prepare seed = .ok t) : t.source = unifiedChainProg seed := by
  unfold prepare at h
  cases hk : seed.kind with
  | spatialTile vt => simp [hk, throw] at h
  | dag vc =>
    rw [hk] at h
    obtain ⟨⟨_, _, _⟩, _, h⟩ := except_bind_ok h
    cases h
    simp [unifiedChainProg, hk]

/-- A successful bind seals exactly the requested logical program. In particular
    the concurrent semantics theorem applies to the new layer independently of
    the correctness of the cached offsets, slice mapping or kernel packer. -/
theorem bind_sound {t : Template} {weights : Array Binding} {uc : VerifiedUnifiedChain}
    (h : t.bind weights = .ok uc) :
    t.instantiate weights = .ok (unifiedChainProg uc) ∧
    MultiDagAneProgram (unifiedChainProg uc) ∧ SafeUnifiedChain uc := by
  unfold Template.bind at h
  obtain ⟨prog, hProg, h⟩ := except_bind_ok h
  obtain ⟨⟨cm, final⟩, _, hSeal⟩ := except_bind_ok h
  obtain ⟨_, vc, hKind, hSrc, _⟩ := E2E.sealUnifiedSingle_kind hSeal
  have heq : unifiedChainProg uc = prog := by simp [unifiedChainProg, hKind, hSrc]
  have hDag : MultiDagAneProgram (unifiedChainProg uc) := by
    rw [heq]
    unfold sealUnifiedSingle at hSeal
    obtain ⟨_, _, hp⟩ := except_bind_ok hSeal
    unfold sealUnifiedPartitioned at hp
    split at hp
    · cases hp
    · rename_i hSome
      unfold MultiDagAneProgram
      cases he : extractMultiDagAne? prog <;> simp_all only [Option.isNone_none, not_true_eq_false, Option.isSome_some]
  exact ⟨heq.symm ▸ hProg, hDag, E2E.safeUnifiedChain_of_multiDag uc hDag⟩

end Vane.Proofs
