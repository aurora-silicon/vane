module

public section

/-!
# SimConv1DSplit.Shared (`Vane.Proofs.E2E.SimConv1DSplit.Shared`)

Shared shape helpers used across the 1D-`Conv`, `Split`, `Unsqueeze`/`Squeeze`, and `Pad` simulations, split from `SimConv1DSplit`.
-/

namespace Vane.Proofs.E2E

theorem array_all_pos_of_list {sh : List Nat} (h : sh.all (· > 0) = true) :
    sh.toArray.all (· > 0) = true := by
  rw [Array.all_eq_true]
  intro i hi
  have hMem : sh[i]'(by simpa using hi) ∈ sh := List.getElem_mem _
  simpa using List.all_eq_true.mp h _ hMem

end Vane.Proofs.E2E
