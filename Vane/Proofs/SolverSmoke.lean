module

import ProofLib.Solvers.BoundSolve
import ProofLib.Solvers.CondNorm
import ProofLib.BV.Solve

public section

/-!
# ProofLib Solver Smoke Tests (`Vane.Proofs.SolverSmoke`)

Untrusted smoke proofs exercising the prebuilt `ProofLibSolversCore` and
`ProofLibBVCore` solver cores from the pinned `arm64-semantics` input
(`flake.nix`, `.#prooflib-solvers`). Imports are kept `lake shake`-minimal:
`BoundSolve` transitively re-exports `ListSlice` (`list_solve`) and
`NatAlgebra` (`nat_divmod`). `ProofLib.*` may only be imported
inside `Vane/Proofs/` (enforced by `checkProofLibImportsPure` in
`Test/Audit.lean`). These theorems use no `sorry` and only the standard
axioms `[propext, Classical.choice, Quot.sound]`; verify with
`lake env leanchecker Vane.Proofs.SolverSmoke`.
-/

namespace Vane.Proofs.SolverSmoke

/-- `list_solve`: concrete `List.take` slice obligation. -/
theorem list_solve_take : List.take 2 ([10, 20, 30, 40] : List Nat) = [10, 20] := by
  list_solve

/-- `nat_divmod`: concrete Euclidean division obligation. -/
theorem nat_divmod_div : 17 / 4 = 4 := by
  nat_divmod

/-- `bound_solve`: concrete power-of-two budget obligation. -/
theorem bound_solve_pow : (8 : Nat) ≤ 2 ^ 4 := by
  bound_solve

/-- `bv_solve`: concrete fixed-width addition obligation. -/
theorem bv_solve_add :
    (BitVec.ofNat 8 3 + BitVec.ofNat 8 4 : BitVec 8) = BitVec.ofNat 8 7 := by
  bv_solve

end Vane.Proofs.SolverSmoke
