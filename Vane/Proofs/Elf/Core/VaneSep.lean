module

public import Vane.Proofs.Elf.Core.VaneSep.Hoare

import all Vane.Proofs.Elf.Core.VaneSep.RA
import all Vane.Proofs.Elf.Core.VaneSep.Model
import all Vane.Proofs.Elf.Core.VaneSep.Frame
import all Vane.Proofs.Elf.Core.VaneSep.Hoare

/-!
# Vane Separation-Logic Core (`Vane.Proofs.Elf.Core.VaneSep`)

Umbrella module assembling the Iris-free `VaneSepProp` separation-logic stack for `Vane/Proofs/Elf/`:
- `Vane.Proofs.Elf.Core.VaneSep.RA`: discrete resource algebra over `Arm64.Memory` × `VaneDeviceState`.
- `Vane.Proofs.Elf.Core.VaneSep.Model`: `VaneSepProp`, `instIpmLogicVaneSepProp`, `@[irreducible] Entails`,
  and `vaneSepAlgebra` (`sep_frame` / `sep_perm`).
- `Vane.Proofs.Elf.Core.VaneSep.Frame`: adequacy readouts, concrete state constructors, and spatial
  write frame rules (`holds_writeBytes_frame`, `holds_write64_frame`, `holds_write32_frame`,
  `holds_write16_frame`, `holds_write64_rawUninit_frame`).
- `Vane.Proofs.Elf.Core.VaneSep.Hoare`: composable `VaneSpec` Hoare triples (`frame`, `conseq`,
  `seq`, `natLoop`) and 8-byte slice helpers.

All `ProofLib.*` imports stay strictly private so `Test/Audit.lean` passes unchanged.
-/

namespace Vane.Proofs.Elf.Core.VaneSep

end Vane.Proofs.Elf.Core.VaneSep
