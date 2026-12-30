module

public import Vane.Proofs.Elf.SpatialServerStep
import Vane.Proofs.Elf.SpatialServerSurface
import Vane.Proofs.Elf.SpatialServerLeaf
import Vane.Proofs.Elf.ServerStepComb
import Vane.Proofs.Elf.ServerSyscalls
import Vane.Proofs.Elf.ServerInv
import Vane.Proofs.Elf.ServerExecBridge
import all Vane.Proofs.Elf.Padding
import Vane.Proofs.ConcurrentSync.Core
import all Vane.Proofs.Elf.SpatialServerLoader
import all Vane.Proofs.Elf.SpatialServerInv
import all Vane.UnifiedChain

public section

/-!
# Spatially Tiled `VaneServer` Phase 3 Exec/Stitch & Tile Loop (`Vane.Proofs.Elf.SpatialServerExec`)
-/

namespace Vane.Proofs.Elf.SpatialServerExec

open AsmCore
open Arm64
open Vane.Hwx
open Vane.Ane
open Vane.Pe
open Vane.Verify
open Vane.Backend.SpatialTile
open Vane.VerifyTileView
open Vane.UnifiedChain
open Vane.Elf
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Proofs.Elf.Decode
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.Padding
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerSyscalls
open Vane.Proofs.Elf.ServerLoader
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.SpatialServerDecode
open Vane.Proofs.Elf.SpatialServerPlan
open Vane.Proofs.Elf.SpatialServerLayout
open Vane.Proofs.Elf.SpatialServerLoader
open Vane.Proofs.Elf.SpatialServerLeaf
open Vane.Proofs.Elf.SpatialServerSurface
open Vane.Proofs.Elf.SpatialServerInv
open Vane.Proofs.Elf.SpatialServerStep

private theorem sp_tile_step_prep_ioctl_p1 {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {shmBase : BitVec 64}
    {ti : Nat} (hti : ti < vt.tiled.tiles.size)
    {s159 : VaneState} {tr : List VaneEffect}
    (hinv159 : SpatialExecInv P ctx s159 P.L.numSlots shmBase)
    (hpc159 : s159.cpu.pc = pcAt 159)
    (hx27 : s159.cpu.readReg64 Reg.x27 = rodataAddr (P.L.tileTableOff + 112 * ti))
    (hcont : ∀ s164,
      let pIdx := (vt.tiled.tiles[ti]'hti).programIdx
      let execOff := P.L.loadArgsBssOff + 256
      let execAddr := spBssAddr P.L execOff
      let bufTblAddr := rodataAddr (P.L.progBufTablesOff + 32 * pIdx)
      let mE2 := (s159.cpu.mem.write64 execAddr bufTblAddr).write64 (spBssAddr P.L (execOff + 8)) 2#64
      s164.cpu.status = .Running →
      s164.cpu.pc = pcAt 164 →
      s164.cpu.mem = mE2 →
      SpatialMemOk P ctx mE2 →
      s164.cpu.os = s159.cpu.os →
      s164.dev = s159.dev →
      s164.cpu.readReg64 .x15 = execAddr →
      (∀ r : BitVec 5, r ≠ 9#5 → r ≠ 15#5 →
        s164.cpu.readReg64 (.gpr r) = s159.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done s164 tr) :
    VaneServerStepReachesTrace target done s159 tr := by
  have hB := spBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have htiS : ti < P.L.tileSteps.length := P.tiles_size ▸ hti
  let t := vt.tiled.tiles[ti]'hti
  let pIdx := t.programIdx
  let execOff := P.L.loadArgsBssOff + 256
  let execAddr := spBssAddr P.L execOff
  let bufTblAddr := rodataAddr (P.L.progBufTablesOff + 32 * pIdx)
  rcases P.tile_valid ti hti with ⟨_, _, _, _, _, _, _, hStEq⟩
  have hT1 := spTileTable_read64 hinv159.memOk htiS 1 (by decide)
  have hStProg : (P.L.tileSteps[ti]'htiS).programIdx = pIdx := by rw [hStEq]
  refine sp_addImm 159 .x15 .x23 256#12 false execAddr hinv159.running hpc159 hinv159.memOk.codeLoaded
    (by rw [hinv159.x23_eq]; exact spBssAddr_add P.L P.L.loadArgsBssOff 256) ?_
  refine sp_ldr64 160 .x9 .x27 8#64 (rodataAddr (P.L.tileTableOff + 112 * ti + 8 * 1)) bufTblAddr
    hinv159.running rfl hinv159.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hx27, rodataAddr_add])
    hT1.2 (by simpa [hStProg, bufTblAddr, rodataAddr, Nat.add_assoc] using hT1.1) ?_
  have hwE0 : s159.cpu.mem.canWrite execAddr 8 = true := hinv159.memOk.canWrite_bss (by dsimp only [execOff]; omega)
  let mE1 := s159.cpu.mem.write64 execAddr bufTblAddr
  have hmemE1 : SpatialMemOk P ctx mE1 := hinv159.memOk.write64 _ hwE0
  refine sp_str64 161 .x9 .x15 0#64 execAddr bufTblAddr hinv159.running rfl hinv159.memOk.codeLoaded
    (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr]) hwE0 ?_
  apply srv_with_state; intro s162 hs162
  have h162_run : s162.cpu.status = .Running := by rw [hs162]; exact hinv159.running
  have h162_mem : s162.cpu.mem = mE1 := by rw [hs162]; rfl
  have h162_os : s162.cpu.os = s159.cpu.os := by rw [hs162]; rfl
  have h162_dev : s162.dev = s159.dev := by rw [hs162]
  have h162_x15 : s162.cpu.readReg64 .x15 = execAddr := by rw [hs162]; simp [readReg64_writeReg64_gpr]
  have h162_reg : ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 15#5 →
      s162.cpu.readReg64 (.gpr r) = s159.cpu.readReg64 (.gpr r) := fun r h9 h15 => by
    rw [hs162]; by_cases h31 : r = 31#5; · subst h31; rfl
    · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h9, beq_false_of_ne h15]
  refine sp_movz 162 .x9 2#16 0 2#64 h162_run (by rw [hs162]; rfl) (h162_mem ▸ hmemE1.codeLoaded) ?_
  have hwE8 : mE1.canWrite (spBssAddr P.L (execOff + 8)) 8 = true := hmemE1.canWrite_bss (by dsimp only [execOff]; omega)
  let mE2 := mE1.write64 (spBssAddr P.L (execOff + 8)) 2#64
  have hmemE2 : SpatialMemOk P ctx mE2 := hmemE1.write64 _ hwE8
  refine sp_str64 163 .x9 .x15 8#64 (spBssAddr P.L (execOff + 8)) 2#64 h162_run rfl (h162_mem ▸ hmemE1.codeLoaded)
    (by simp [readReg64_writeReg64_gpr, h162_x15]; exact spBssAddr_add P.L execOff 8)
    (by simp [readReg64_writeReg64_gpr]) (h162_mem ▸ hwE8) ?_
  apply srv_with_state; intro s164 hs164
  exact hcont s164 (by rw [hs164]; exact h162_run) (by rw [hs164]; rfl)
    (by rw [hs164]; simp only [setPC_mem, writeReg64_mem, setMem_mem, h162_mem]; rfl)
    hmemE2 (by rw [hs164]; exact h162_os)
    (by rw [hs164]; exact h162_dev) (by rw [hs164]; simp [readReg64_writeReg64_gpr, h162_x15]; rfl)
    (fun r h9 h15 => by
      rw [hs164]; by_cases h31 : r = 31#5; · subst h31; rfl
      · simp only [setPC_readReg64, setMem_readReg64, readReg64_writeReg64_gpr,
          beq_false_of_ne h31, beq_false_of_ne h9, Bool.false_eq_true, ↓reduceIte]
        exact h162_reg r h9 h15)

private theorem sp_tile_step_prep_ioctl_p2 {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {shmBase : BitVec 64}
    {ti : Nat} (hti : ti < vt.tiled.tiles.size)
    (hp : (vt.tiled.tiles[ti]'hti).programIdx < P.L.numSlots)
    {s159 s164 : VaneState} {tr : List VaneEffect}
    (hinv159 : SpatialExecInv P ctx s159 P.L.numSlots shmBase)
    (hx27 : s159.cpu.readReg64 Reg.x27 = rodataAddr (P.L.tileTableOff + 112 * ti))
    (h164_run : s164.cpu.status = .Running)
    (h164_pc : s164.cpu.pc = pcAt 164)
    (h164_mem : s164.cpu.mem =
      (s159.cpu.mem.write64 (spBssAddr P.L (P.L.loadArgsBssOff + 256))
        (rodataAddr (P.L.progBufTablesOff + 32 * (vt.tiled.tiles[ti]'hti).programIdx))).write64
        (spBssAddr P.L (P.L.loadArgsBssOff + 256 + 8)) 2#64)
    (hmemE2 : SpatialMemOk P ctx
      ((s159.cpu.mem.write64 (spBssAddr P.L (P.L.loadArgsBssOff + 256))
        (rodataAddr (P.L.progBufTablesOff + 32 * (vt.tiled.tiles[ti]'hti).programIdx))).write64
        (spBssAddr P.L (P.L.loadArgsBssOff + 256 + 8)) 2#64))
    (h164_os : s164.cpu.os = s159.cpu.os)
    (h164_dev : s164.dev = s159.dev)
    (h164_x15 : s164.cpu.readReg64 .x15 = spBssAddr P.L (P.L.loadArgsBssOff + 256))
    (h164_reg : ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 15#5 →
      s164.cpu.readReg64 (.gpr r) = s159.cpu.readReg64 (.gpr r))
    (hcont : ∀ sPreEx,
      let pIdx := (vt.tiled.tiles[ti]'hti).programIdx
      let execOff := P.L.loadArgsBssOff + 256
      let execAddr := spBssAddr P.L execOff
      let bufTblAddr := rodataAddr (P.L.progBufTablesOff + 32 * pIdx)
      let mE2 := (s159.cpu.mem.write64 execAddr bufTblAddr).write64 (spBssAddr P.L (execOff + 8)) 2#64
      sPreEx.cpu.status = .Running →
      sPreEx.cpu.pc = pcAt 171 →
      sPreEx.cpu.mem = mE2 →
      SpatialMemOk P ctx mE2 →
      sPreEx.cpu.os = s159.cpu.os →
      sPreEx.dev = s159.dev →
      sPreEx.cpu.readReg64 Reg.x8 = SYS_IOCTL →
      sPreEx.cpu.readReg64 Reg.x0 = BitVec.ofNat 64 (4 + pIdx) →
      (sPreEx.cpu.readReg64 Reg.x1).truncate 32 = IOCTL_ANE_H16_EXEC →
      sPreEx.cpu.readReg64 Reg.x2 = execAddr →
      (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 → r ≠ 9#5 → r ≠ 15#5 →
        sPreEx.cpu.readReg64 (.gpr r) = s159.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done sPreEx tr) :
    VaneServerStepReachesTrace target done s164 tr := by
  have hB := spBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have htiS : ti < P.L.tileSteps.length := P.tiles_size ▸ hti
  have hSlotsLe := P.L.numSlots_le; unfold SPATIAL_MAX_SERVER_SLOTS at hSlotsLe
  let t := vt.tiled.tiles[ti]'hti
  let pIdx := t.programIdx
  have hp' : pIdx < P.L.numSlots := hp
  let execOff := P.L.loadArgsBssOff + 256
  let execAddr := spBssAddr P.L execOff
  let bufTblAddr := rodataAddr (P.L.progBufTablesOff + 32 * pIdx)
  let mE1 := s159.cpu.mem.write64 execAddr bufTblAddr
  let mE2 := mE1.write64 (spBssAddr P.L (execOff + 8)) 2#64
  rcases P.tile_valid ti hti with ⟨_, _, _, _, _, _, _, hStEq⟩
  have hStProg : (P.L.tileSteps[ti]'htiS).programIdx = pIdx := by rw [hStEq]
  have hT0' := spTileTable_read64 hmemE2 htiS 0 (by decide)
  refine sp_ldr64 164 .x9 .x27 0#64 (rodataAddr (P.L.tileTableOff + 112 * ti)) (BitVec.ofNat 64 pIdx)
    h164_run h164_pc (h164_mem ▸ hmemE2.codeLoaded) (by rw [h164_reg 27#5 (by decide) (by decide), hx27]; simp)
    (h164_mem ▸ hT0'.2) (by rw [h164_mem]; simpa [hStProg] using hT0'.1) ?_
  refine sp_addRegLsl 165 .x9 .x20 .x9 3 (spBssAddr P.L (P.L.slotFdsBssOff + 8 * pIdx)) h164_run rfl (h164_mem ▸ hmemE2.codeLoaded)
    (by
      simp only [setPC_readReg64, readReg64_writeReg64_gpr,
        show (20#5 == 31#5) = false by decide, show (20#5 == 9#5) = false by decide,
        show (9#5 == 31#5) = false by decide, show (9#5 == 9#5) = true by decide,
        Bool.false_eq_true, ↓reduceIte, h164_reg 20#5 (by decide) (by decide), hinv159.x20_eq]
      have hsh : BitVec.ofNat 64 pIdx <<< (3 % 64) = BitVec.ofNat 64 (8 * pIdx) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show pIdx < 2 ^ 64 by omega), Nat.shiftLeft_eq]
        rw [show 2 ^ (3 % 64) = 8 by decide, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [hsh, spBssAddr_add]) ?_
  have hFdE2 : mE2.read64 (spBssAddr P.L (P.L.slotFdsBssOff + 8 * pIdx)) = BitVec.ofNat 64 (4 + pIdx) := by
    rw [← hinv159.slotFdsMem pIdx hp]; apply read64_eq_of_read8; intro b hb
    rw [spBssAddr_add]; dsimp only [mE2, mE1]
    rw [spRead8_write64_out _ _ (by dsimp only [execOff]; omega) (by omega) (by dsimp only [execOff]; omega),
        spRead8_write64_out _ _ (by dsimp only [execOff]; omega) (by omega) (by dsimp only [execOff]; omega)]
  refine sp_ldr64 166 .x0 .x9 0#64 (spBssAddr P.L (P.L.slotFdsBssOff + 8 * pIdx)) (BitVec.ofNat 64 (4 + pIdx))
    h164_run rfl (h164_mem ▸ hmemE2.codeLoaded) (by simp [readReg64_writeReg64_gpr])
    (h164_mem ▸ hmemE2.canRead_bss (by omega)) (h164_mem ▸ hFdE2) ?_
  apply srv_with_state; intro s167 hs167
  have h167_run : s167.cpu.status = .Running := by rw [hs167]; exact h164_run
  have h167_mem : s167.cpu.mem = mE2 := by rw [hs167]; exact h164_mem
  have h167_os : s167.cpu.os = s159.cpu.os := by rw [hs167]; exact h164_os
  have h167_dev : s167.dev = s159.dev := by rw [hs167]; exact h164_dev
  have h167_x0 : s167.cpu.readReg64 .x0 = BitVec.ofNat 64 (4 + pIdx) := by rw [hs167]; simp [readReg64_writeReg64_gpr]
  have h167_x15 : s167.cpu.readReg64 .x15 = execAddr := by rw [hs167]; simp [readReg64_writeReg64_gpr, h164_x15]; rfl
  have h167_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 9#5 → r ≠ 15#5 →
      s167.cpu.readReg64 (.gpr r) = s159.cpu.readReg64 (.gpr r) := fun r h0 h9 h15 => by
    rw [hs167]; by_cases h31 : r = 31#5; · subst h31; rfl
    · simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
        beq_false_of_ne h0, beq_false_of_ne h9, Bool.false_eq_true, ↓reduceIte]
      exact h164_reg r h9 h15
  refine sp_movz 167 .x1 0x6448#16 0 0x6448#64 h167_run (by rw [hs167]; rfl) (h167_mem ▸ hmemE2.codeLoaded) ?_
  refine sp_movk 168 .x1 0x4010#16 16 0x40106448#64 h167_run rfl (h167_mem ▸ hmemE2.codeLoaded) (by simp [readReg64_writeReg64_gpr]) ?_
  refine sp_movReg 169 .x2 .x15 execAddr h167_run rfl (h167_mem ▸ hmemE2.codeLoaded) (by simp [readReg64_writeReg64_gpr, h167_x15]) ?_
  refine sp_movz 170 .x8 29#16 0 SYS_IOCTL h167_run rfl (h167_mem ▸ hmemE2.codeLoaded) ?_
  apply srv_with_state; intro sPreEx hsPreEx
  exact hcont sPreEx (by rw [hsPreEx]; exact h167_run) (by rw [hsPreEx]; rfl)
    (by rw [hsPreEx]; exact h167_mem) hmemE2 (by rw [hsPreEx]; exact h167_os) (by rw [hsPreEx]; exact h167_dev)
    (by rw [hsPreEx]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreEx]; simp [readReg64_writeReg64_gpr, h167_x0]; rfl)
    (by rw [hsPreEx]; simp [readReg64_writeReg64_gpr]; decide)
    (by rw [hsPreEx]; simp [readReg64_writeReg64_gpr]; rfl)
    (fun r h0 h1 h2 h8 h9 h15 => by
      rw [hsPreEx]; by_cases h31 : r = 31#5; · subst h31; rfl
      · simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
          beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h8,
          Bool.false_eq_true, ↓reduceIte]
        exact h167_reg r h0 h9 h15)

private theorem sp_tile_step_prep_ioctl {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {shmBase : BitVec 64}
    {ti : Nat} (hti : ti < vt.tiled.tiles.size)
    (hp : (vt.tiled.tiles[ti]'hti).programIdx < P.L.numSlots)
    {s159 : VaneState} {tr : List VaneEffect}
    (hinv159 : SpatialExecInv P ctx s159 P.L.numSlots shmBase)
    (hpc159 : s159.cpu.pc = pcAt 159)
    (hx27 : s159.cpu.readReg64 Reg.x27 = rodataAddr (P.L.tileTableOff + 112 * ti))
    (hcont : ∀ sPreEx,
      let pIdx := (vt.tiled.tiles[ti]'hti).programIdx
      let execOff := P.L.loadArgsBssOff + 256
      let execAddr := spBssAddr P.L execOff
      let bufTblAddr := rodataAddr (P.L.progBufTablesOff + 32 * pIdx)
      let mE2 := (s159.cpu.mem.write64 execAddr bufTblAddr).write64 (spBssAddr P.L (execOff + 8)) 2#64
      sPreEx.cpu.status = .Running →
      sPreEx.cpu.pc = pcAt 171 →
      sPreEx.cpu.mem = mE2 →
      SpatialMemOk P ctx mE2 →
      sPreEx.cpu.os = s159.cpu.os →
      sPreEx.dev = s159.dev →
      sPreEx.cpu.readReg64 Reg.x8 = SYS_IOCTL →
      sPreEx.cpu.readReg64 Reg.x0 = BitVec.ofNat 64 (4 + pIdx) →
      (sPreEx.cpu.readReg64 Reg.x1).truncate 32 = IOCTL_ANE_H16_EXEC →
      sPreEx.cpu.readReg64 Reg.x2 = execAddr →
      (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 → r ≠ 9#5 → r ≠ 15#5 →
        sPreEx.cpu.readReg64 (.gpr r) = s159.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done sPreEx tr) :
    VaneServerStepReachesTrace target done s159 tr :=
  sp_tile_step_prep_ioctl_p1 hti hinv159 hpc159 hx27 fun _ hrun hpc hmem hmemOk hos hdev hx15 hreg =>
    sp_tile_step_prep_ioctl_p2 hti hp hinv159 hx27 hrun hpc hmem hmemOk hos hdev hx15 hreg hcont

private theorem sp_tile_step_ioctl {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    (hKind : chain.kind = .spatialTile vt)
    {frame outSurfs : Array (Machine.Surface UInt16)}
    (W : SpatialFrameExecWitness P frame outSurfs)
    {done : VaneState → List VaneEffect → Prop} {shmBase : BitVec 64}
    {ti : Nat} (hti : ti < vt.tiled.tiles.size)
    (hp : (vt.tiled.tiles[ti]'hti).programIdx < P.L.numSlots)
    {s159 : VaneState} {tr : List VaneEffect}
    (hinv159 : SpatialExecInv P ctx s159 P.L.numSlots shmBase)
    (hpc159 : s159.cpu.pc = pcAt 159)
    (hx26 : s159.cpu.readReg64 Reg.x26 = BitVec.ofNat 64 ti)
    (hx27 : s159.cpu.readReg64 Reg.x27 = rodataAddr (P.L.tileTableOff + 112 * ti))
    (hTileIn : s159.cpu.mem.readBytes (spBssAddr P.L P.L.tileInBufBssOff)
      (P.L.progSpecs[(vt.tiled.tiles[ti]'hti).programIdx]'(P.L.progSpecs_len ▸ hp)).tileInBytes =
      surfaceToBytes (extractTileInputSurface P.L.fullInD (frame[0]'(by rw [W.frameSz]; omega))
        (vt.tiled.tiles[ti]'hti).inY0 (vt.tiled.tiles[ti]'hti).inX0
        (vt.tiled.programs[(vt.tiled.tiles[ti]'hti).programIdx]'(P.programs_size.symm ▸ hp)).inH
        (vt.tiled.programs[(vt.tiled.tiles[ti]'hti).programIdx]'(P.programs_size.symm ▸ hp)).inW))
    (hOutRef : MemRefinesSpatialOutputs s159.cpu.mem (spBssAddr P.L P.L.outBaseBssOff)
      P.L.totalOutC P.L.fullOutH P.L.fullOutW P.fullDesc.outputs (W.accAt ⟨ti, Nat.lt_succ_of_lt hti⟩))
    (hcont : ∀ sPost trPost,
      SpatialExecInv P ctx sPost P.L.numSlots shmBase →
      sPost.cpu.pc = pcAt 172 →
      sPost.cpu.os = s159.cpu.os → sPost.dev = s159.dev →
      sPost.cpu.readReg64 Reg.x0 = 0#64 →
      sPost.cpu.readReg64 Reg.x26 = BitVec.ofNat 64 ti →
      sPost.cpu.readReg64 Reg.x27 = rodataAddr (P.L.tileTableOff + 112 * ti) →
      sPost.cpu.mem.readBytes (spBssAddr P.L P.L.tileOutBufBssOff)
        (surfSpan {
          c := P.L.totalOutC,
          h := (vt.tiled.programs[(vt.tiled.tiles[ti]'hti).programIdx]'(P.programs_size.symm ▸ hp)).outH,
          w := (vt.tiled.programs[(vt.tiled.tiles[ti]'hti).programIdx]'(P.programs_size.symm ▸ hp)).outW }) =
        surfaceToBytes (W.tileYHwx ⟨ti, hti⟩) →
      MemRefinesSpatialOutputs sPost.cpu.mem (spBssAddr P.L P.L.outBaseBssOff)
        P.L.totalOutC P.L.fullOutH P.L.fullOutW P.fullDesc.outputs (W.accAt ⟨ti, Nat.lt_succ_of_lt hti⟩) →
      (∀ off < P.L.outBaseBssOff,
        (off < P.L.loadArgsBssOff + 256 ∨ P.L.loadArgsBssOff + 272 ≤ off) →
        sPost.cpu.mem.read8 (spBssAddr P.L off) = s159.cpu.mem.read8 (spBssAddr P.L off)) →
      shmUnchanged s159 sPost →
      (∃ inArr, trPost = tr ++ [.ane (.aneExec (BitVec.ofNat 64 (4 + (vt.tiled.tiles[ti]'hti).programIdx)) inArr)]) →
      VaneServerStepReachesTrace target done sPost trPost) :
    VaneServerStepReachesTrace target done s159 tr := by
  have hB := spBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hSlotsLe := P.L.numSlots_le; unfold SPATIAL_MAX_SERVER_SLOTS at hSlotsLe
  let t := vt.tiled.tiles[ti]'hti
  let pIdx := t.programIdx
  have hp' : pIdx < P.L.numSlots := hp
  let p := vt.tiled.programs[pIdx]'(P.programs_size.symm ▸ hp)
  let sp := P.L.progSpecs[pIdx]'(P.L.progSpecs_len ▸ hp)
  let execOff := P.L.loadArgsBssOff + 256
  let execAddr := spBssAddr P.L execOff
  let bufTblAddr := rodataAddr (P.L.progBufTablesOff + 32 * pIdx)
  let fullOutD : TensorDims := { c := P.L.totalOutC, h := P.L.fullOutH, w := P.L.fullOutW }
  let tileOutD : TensorDims := { c := P.L.totalOutC, h := p.outH, w := p.outW }
  rcases P.prog_valid pIdx hp with
    ⟨⟨_, _, _, _, _, hPOutH, hPOutW, hSurfSz2, _, _, _, _, _, _, _, _, _, hSpOutEq, _, _, _, hSpOutPos, hSpOutMod, _, _⟩, hSpInLe, hSpOutLe⟩
  have hSpInLe' : sp.tileInBytes ≤ P.L.maxTileInBytes := hSpInLe
  have hSpOutLe' : sp.tileOutBytes ≤ P.L.maxTileOutBytes := hSpOutLe
  have hSpOutEq' : sp.tileOutBytes = surfSpan tileOutD := hSpOutEq
  refine sp_tile_step_prep_ioctl hti hp hinv159 hpc159 hx27 ?_
  intro sPreEx; dsimp only; intro hPreEx_run hPreEx_pc hPreEx_mem hmemE2 hPreEx_os hPreEx_dev
    hPreEx_x8 hPreEx_x0 hPreEx_x1 hPreEx_x2 hPreEx_reg
  let mE1 := s159.cpu.mem.write64 execAddr bufTblAddr
  let mE2 := mE1.write64 (spBssAddr P.L (execOff + 8)) 2#64
  rcases hinv159.aneSlots pIdx hp with ⟨prog, hSlotProg, hProgHwx, hProgInfo, _, hProgVer⟩
  rcases W.progOk ⟨pIdx, hp⟩ with ⟨pSum, hValHwxP, hVerFpsP⟩
  rcases W.tileOk ⟨ti, hti⟩ with ⟨hpW, hYSize, hRunTile⟩
  have hVhHwxEq : (chain.stageHwx[pIdx]'(P.L.numSlots_eq ▸ hp)).hwx = p.compiled.hwx := by
    have hEqSlot := chain.stageHwxEq pIdx (P.L.numSlots_eq ▸ hp)
    rw [hKind] at hEqSlot
    dsimp only [unifiedChainKindSlotHwx?] at hEqSlot
    rw [Array.getElem?_eq_getElem (P.programs_size.symm ▸ hp), Option.map_some] at hEqSlot
    exact (Option.some.inj hEqSlot).symm
  have hVhInfoEq : (chain.stageHwx[pIdx]'(P.L.numSlots_eq ▸ hp)).info = p.compiled.info := by
    have h1 := (sealHwxWithTarget_parts (chain.stageHwxSealed pIdx (P.L.numSlots_eq ▸ hp))).1
    rw [hVhHwxEq] at h1; exact Except.ok.inj (h1.symm.trans hValHwxP)
  have hE2_inMem : mE2.readBytes (spBssAddr P.L P.L.tileInBufBssOff) sp.tileInBytes =
      surfaceToBytes (extractTileInputSurface P.L.fullInD (frame[0]'(by rw [W.frameSz]; omega)) t.inY0 t.inX0 p.inH p.inW) := by
    rw [← hTileIn]; apply readBytes_eq_of_read8; intro k hk
    rw [spBssAddr_add]; dsimp only [mE2, mE1]
    rw [spRead8_write64_out _ _ (by dsimp only [execOff]; omega) (by omega) (by dsimp only [execOff]; omega),
        spRead8_write64_out _ _ (by dsimp only [execOff]; omega) (by omega) (by dsimp only [execOff]; omega)]
  have hYLen : (surfaceToBytes (W.tileYHwx ⟨ti, hti⟩)).length = sp.tileOutBytes := by
    have hEv := surfSpan_even tileOutD
    have hYSize' : (W.tileYHwx ⟨ti, hti⟩).size = surfSpan tileOutD / 2 := hYSize
    rw [surfaceToBytes_length, hYSize', hSpOutEq']; omega
  rcases spExec_buffers_ok hmemE2 hp hE2_inMem hYLen with ⟨hChkBuf, hRdIn, hWrOut⟩
  have hPtrEq' : mE2.read64 execAddr = bufTblAddr := by
    dsimp only [mE2, mE1, execAddr]
    have hdisj : ((s159.cpu.mem.write64 (spBssAddr P.L execOff) bufTblAddr).write64 (spBssAddr P.L (execOff + 8)) 2#64).read64
        (spBssAddr P.L execOff) = (s159.cpu.mem.write64 (spBssAddr P.L execOff) bufTblAddr).read64 (spBssAddr P.L execOff) := by
      apply read64_eq_of_read8; intro b hb
      rw [spBssAddr_add]; exact spRead8_write64_out _ _ (by dsimp only [execOff]; omega) (by dsimp only [execOff]; omega) (by dsimp only [execOff]; omega)
    rw [hdisj, read64_write64_self]
  have hCntEq : mE2.read32 (execAddr + 8#64) = 2#32 := by
    dsimp only [mE2]; rw [spBssAddr_add, read32_write64_lo]; rfl
  have hFlgEq : mE2.read32 (execAddr + 12#64) = 0#32 := by
    have h12 : execAddr + 12#64 = spBssAddr P.L (execOff + 8) + 4#64 := by
      dsimp only [execAddr]; rw [show (12#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl, spBssAddr_add P.L execOff 12,
        show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, spBssAddr_add P.L (execOff + 8) 4]
    dsimp only [mE2]; rw [h12, read32_write64_hi]; rfl
  have hBufTblRng : userRangeOk bufTblAddr (prog.info.surfaces.size * H16_BUFFER_SIZE) = true := by
    rw [hProgInfo, show (chain.stageHwx[pIdx]'(P.L.numSlots_eq ▸ hp)).info.surfaces.size = 2 from hSurfSz2]
    have hSeg0Len : srv.elfBytes.length = P.L.seg0Len := by rw [P.L.elfBytes_eq, baBytes_length, P.L.buf_size]
    have hAt := P.L.progBufTables_at pIdx (P.L.progSpecs_len ▸ hp)
    have hL32 := progBufTableEntryBytes_length P.L.seg1Vaddr P.L.tileInBufBssOff P.L.tileOutBufBssOff sp
    have := hAt.1; rw [hSeg0Len, hL32] at this
    exact spExec_rodata_userRangeOk P.L (by unfold H16_BUFFER_SIZE; omega)
  have hBufTblRd : mE2.canRead bufTblAddr (prog.info.surfaces.size * H16_BUFFER_SIZE) = true := by
    rw [hProgInfo, show (chain.stageHwx[pIdx]'(P.L.numSlots_eq ▸ hp)).info.surfaces.size = 2 from hSurfSz2]
    exact (spProgBufTable_read hmemE2 hp).2
  have hExecArgs : let ea := readH16ExecArgs sPreEx.cpu.mem execAddr
      ea.flags = 0#32 ∧ ea.count.toNat = prog.info.surfaces.size ∧
      userRangeOk ea.buffersPtr (prog.info.surfaces.size * H16_BUFFER_SIZE) = true ∧
      sPreEx.cpu.mem.canRead ea.buffersPtr (prog.info.surfaces.size * H16_BUFFER_SIZE) = true := by
    unfold readH16ExecArgs; dsimp only; rw [hPreEx_mem, hPtrEq', hCntEq, hFlgEq]
    exact ⟨rfl, by rw [hProgInfo, hSurfSz2]; decide, hBufTblRng, hBufTblRd⟩
  have hBufsPtrEq : (readH16ExecArgs sPreEx.cpu.mem execAddr).buffersPtr = bufTblAddr := by
    unfold readH16ExecArgs; dsimp only; rw [hPreEx_mem, hPtrEq']
  have hSchedEx : ∃ (microTr : List MicroOp) (stEnd : ConcState),
      ConcTrace prog.fps initConcState microTr stEnd ∧ allDone prog.fps.size stEnd :=
    Vane.Proofs.Elf.ServerExecBridge.exists_complete_concTrace (verifyHwxTasksWithFootprints_props _ _ _ _ hProgVer).2.1
  have hFdNonneg : ((BitVec.ofNat 64 (4 + pIdx)).truncate 32).slt 0#32 = false := bv64_fd_trunc_nonneg (by omega)
  have hFdZE : ((BitVec.ofNat 64 (4 + pIdx)).truncate 32).zeroExtend 64 = BitVec.ofNat 64 (4 + pIdx) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 4 + pIdx < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 4 + pIdx < 2 ^ 32 by omega)]
  let tileIn := extractTileInputSurface P.L.fullInD (frame[0]'(by rw [W.frameSz]; omega)) t.inY0 t.inX0 p.inH p.inW
  refine step_srv_ioctl_exec (idx := 171) (fd := BitVec.ofNat 64 (4 + pIdx)) (argPtr := execAddr)
    (prog := prog) (inList := [roundTripSurface tileIn]) hPreEx_run hPreEx_pc
    (hPreEx_pc ▸ (hPreEx_mem ▸ hmemE2).codeLoaded.fetch_eq (idx := 171) (by decide) rfl)
    hPreEx_x8
    (by rw [hPreEx_x0]; exact hFdNonneg)
    (by rw [hPreEx_x0]; exact hFdZE)
    (hPreEx_os ▸ hinv159.aneOpen pIdx hp)
    hPreEx_x1
    hPreEx_x2
    (hPreEx_dev ▸ hSlotProg)
    (spExec_bss_userRangeOk P.L (by dsimp only [execOff]; unfold H16_EXEC_ARGS_SIZE; omega))
    (hPreEx_mem ▸ hmemE2.canRead_bss (by dsimp only [execOff]; unfold H16_EXEC_ARGS_SIZE; omega))
    hExecArgs (by dsimp only; rw [hBufsPtrEq, hPreEx_mem, hProgInfo]; exact hChkBuf)
    (by dsimp only; rw [hBufsPtrEq, hPreEx_mem, hProgInfo]; exact hRdIn)
    hSchedEx ?_
  intro microTr stEnd hTrace hDone
  have hVerEq : prog.fps = W.progFps ⟨pIdx, hp⟩ := by
    have h1 : verifyHwxTasksWithFootprints prog.hwx prog.info true = .ok (prog.summary, prog.fps) := hProgVer
    rw [hProgHwx, hProgInfo, hVhHwxEq, hVhInfoEq] at h1
    exact congrArg Prod.snd (Except.ok.inj (h1.symm.trans hVerFpsP))
  have hConcOrig : runProgramConcurrent prog.hwx prog.info #[tileIn] microTr = .ok #[W.tileYHwx ⟨ti, hti⟩] := by
    rw [hProgHwx, hProgInfo, hVhHwxEq, hVhInfoEq]
    exact hRunTile microTr stEnd (hVerEq ▸ hTrace) (hVerEq ▸ hDone)
  have hArrRef : ArrayRefines #[tileIn] #[roundTripSurface tileIn] :=
    ⟨rfl, fun i hi => by
      have hi0 : i = 0 := by simpa using hi
      subst hi0; exact surfaceRefines_roundTripSurface tileIn⟩
  have hConcRef : runProgramConcurrent prog.hwx prog.info #[roundTripSurface tileIn] microTr = .ok #[W.tileYHwx ⟨ti, hti⟩] :=
    runProgramConcurrent_of_refines prog.hwx prog.info hArrRef hConcOrig
  let mEx := mE2.writeBytes (spBssAddr P.L P.L.tileOutBufBssOff) (surfaceToBytes (W.tileYHwx ⟨ti, hti⟩))
  have hWrOut' : writeExecOutputSurfaces sPreEx.cpu.mem
      (prog.info.surfaces.toList.zip (readH16Buffers sPreEx.cpu.mem (readH16ExecArgs sPreEx.cpu.mem execAddr).buffersPtr prog.info.surfaces.size))
      (#[W.tileYHwx ⟨ti, hti⟩]).toList = some mEx := by
    rw [hBufsPtrEq, hPreEx_mem, hProgInfo]; exact hWrOut
  refine ⟨#[W.tileYHwx ⟨ti, hti⟩], mEx, hConcRef, hWrOut', fun sve' _ => ?_⟩
  apply srv_with_state; intro sPost hsPost
  have hPost_run : sPost.cpu.status = .Running := by rw [hsPost]; simp [hPreEx_run]
  have hPost_mem : sPost.cpu.mem = mEx := by rw [hsPost]; rfl
  have hPost_os : sPost.cpu.os = s159.cpu.os := by rw [hsPost]; exact hPreEx_os
  have hPost_dev : sPost.dev = s159.dev := by rw [hsPost]; exact hPreEx_dev
  have hmemEx : SpatialMemOk P ctx mEx := hmemE2.writeBytes _ (by rw [hYLen]; exact hmemE2.canWrite_bss (by omega))
  have hShmEx : SpatialShmMappedOk P mEx shmBase P.L.shmLayout.totalSize :=
    ((hinv159.shmMapped.write64 _).write64 _).writeBytes _
  have hEx_presBelowOut : ∀ off < P.L.tileOutBufBssOff,
      (off < execOff ∨ execOff + 16 ≤ off) →
      mEx.read8 (spBssAddr P.L off) = s159.cpu.mem.read8 (spBssAddr P.L off) := fun off hoff hout => by
    dsimp only [mEx]
    rw [writeBytes_read8_disjoint mE2 _ (fun j hj => by
          rw [hYLen] at hj; rw [spBssAddr_add]; exact (bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)).symm)]
    dsimp only [mE2, mE1]
    rw [spRead8_write64_out _ _ (by dsimp only [execOff]; omega) (by omega) (by dsimp only [execOff]; omega),
        spRead8_write64_out _ _ (by dsimp only [execOff]; omega) (by omega) (by dsimp only [execOff]; omega)]
  have hPost_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 → r ≠ 9#5 → r ≠ 15#5 →
      sPost.cpu.readReg64 (.gpr r) = s159.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h8 h9 h15 => by
    rw [hsPost]; by_cases h31 : r = 31#5; · subst h31; rfl
    · simp only [syscallRetState_readReg64, beq_false_of_ne h31, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
      exact hPreEx_reg r h0 h1 h2 h8 h9 h15
  have hPost_inv : SpatialExecInv P ctx sPost P.L.numSlots shmBase := {
    running := hPost_run, memOk := hPost_mem ▸ hmemEx, shmMapped := hPost_mem ▸ hShmEx
    shmState := by rw [hPost_dev]; exact hinv159.shmState
    loadedLe := hinv159.loadedLe
    x19_eq := (hPost_reg 19#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hinv159.x19_eq
    x20_eq := (hPost_reg 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hinv159.x20_eq
    x21_eq := (hPost_reg 21#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hinv159.x21_eq
    x23_eq := (hPost_reg 23#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hinv159.x23_eq
    x24_eq := (hPost_reg 24#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hinv159.x24_eq
    x25_eq := (hPost_reg 25#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hinv159.x25_eq
    x28_eq := (hPost_reg 28#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hinv159.x28_eq
    stdioClosed0 := hPost_os ▸ hinv159.stdioClosed0, stdinQueueNil := hPost_os ▸ hinv159.stdinQueueNil
    fd0 := hPost_os ▸ hinv159.fd0, fd1 := hPost_os ▸ hinv159.fd1, fd3 := hPost_os ▸ hinv159.fd3
    aneOpen := fun j hj => by rw [hPost_os]; exact hinv159.aneOpen j hj
    fdsFree := fun n h1 h2 => by rw [hPost_os]; exact hinv159.fdsFree n h1 h2
    slotFdsMem := fun j hj => by
      rw [← hinv159.slotFdsMem j hj, hPost_mem]; apply read64_eq_of_read8; intro b hb
      rw [spBssAddr_add]; exact hEx_presBelowOut _ (by omega) (Or.inl (by dsimp only [execOff]; omega))
    aneSlots := by rw [hPost_dev]; exact hinv159.aneSlots
    dmabufsNone := by rw [hPost_dev]; exact hinv159.dmabufsNone
    fencesNone := by rw [hPost_dev]; exact hinv159.fencesNone
    weightsNone := by rw [hPost_dev]; exact hinv159.weightsNone
    deviceFaultNone := by rw [hPost_dev]; exact hinv159.deviceFaultNone
    loadsTotalEq := by rw [hPost_dev]; exact hinv159.loadsTotalEq
  }
  have hPost_shm : shmUnchanged s159 sPost := sp_shmUnchanged_of_readBytes hinv159 hPost_inv fun k hk => by
    rw [hPost_mem]; dsimp only [mEx]
    rw [writeBytes_read8_disjoint mE2 _ (fun j hj => by
          rw [hYLen] at hj; rw [spBssAddr_add]
          exact sp_shm_bss_addr_ne hinv159.shmMapped hk (show P.L.tileOutBufBssOff + j < P.L.seg1MemSz by omega))]
    dsimp only [mE2, mE1]
    rw [read8_write64_ne _ _ (fun j hj => by rw [spBssAddr_add]; exact sp_shm_bss_addr_ne hinv159.shmMapped hk (by dsimp only [execOff]; omega)),
        read8_write64_ne _ _ (fun j hj => by rw [spBssAddr_add]; exact sp_shm_bss_addr_ne hinv159.shmMapped hk (by dsimp only [execOff]; omega))]
  have hPost_x0 : sPost.cpu.readReg64 .x0 = 0#64 := by rw [hsPost]; simp [syscallRetState_readReg64]
  have hPost_x26 : sPost.cpu.readReg64 .x26 = BitVec.ofNat 64 ti :=
    (hPost_reg 26#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx26
  have hPost_x27 : sPost.cpu.readReg64 .x27 = rodataAddr (P.L.tileTableOff + 112 * ti) :=
    (hPost_reg 27#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx27
  have hEx_outRef : MemRefinesSpatialOutputs sPost.cpu.mem (spBssAddr P.L P.L.outBaseBssOff)
      P.L.totalOutC P.L.fullOutH P.L.fullOutW P.fullDesc.outputs (W.accAt ⟨ti, Nat.lt_succ_of_lt hti⟩) := by
    rw [hPost_mem]
    refine ⟨hOutRef.size_eq, fun oi hoi ch y x u hu lo hlo => ?_, fun j hj hpad => ?_⟩
    · rw [spBssAddr_add]
      have hOffLt : (cPrefix P.fullDesc.outputs oi + ch.val) * surfPlane fullOutD + y.val * surfRow fullOutD + 2 * x.val + lo < surfSpan fullOutD := by
        have hMemO := Array.getElem_mem_toList hoi
        rcases P.outputs_dims _ hMemO with ⟨_, hOh, hOw⟩
        have hCp := cPrefix_add_le_total P.fullDesc.outputs hoi
        have hRowGe := surfRow_ge_two_w fullOutD
        have h1 : (y.val + 1) * surfRow fullOutD ≤ surfPlane fullOutD := Nat.mul_le_mul_right _ (by dsimp only [fullOutD]; omega)
        have h2 : (cPrefix P.fullDesc.outputs oi + ch.val + 1) * surfPlane fullOutD ≤ P.L.totalOutC * surfPlane fullOutD :=
          Nat.mul_le_mul_right _ (by have := P.outputs_c_sum; omega)
        rw [Nat.add_mul, Nat.one_mul] at h1 h2; unfold surfSpan; dsimp only [fullOutD] at hRowGe h1 h2 ⊢; omega
      have hSpanEq := P.totalOutputBytes_eq
      dsimp only [fullOutD] at hOffLt
      rw [hEx_presBelowOut _ (by omega) (Or.inr (by dsimp only [execOff]; omega)), ← spBssAddr_add]
      exact hOutRef.active oi hoi ch y x u hu lo hlo
    · have hSpanEq := P.totalOutputBytes_eq
      rw [spBssAddr_add, hEx_presBelowOut _ (by omega) (Or.inr (by dsimp only [execOff]; omega)), ← spBssAddr_add]
      exact hOutRef.padding j hj hpad
  have hEx_tileOutMem : sPost.cpu.mem.readBytes (spBssAddr P.L P.L.tileOutBufBssOff) (surfSpan tileOutD) =
      surfaceToBytes (W.tileYHwx ⟨ti, hti⟩) := by
    rw [hPost_mem]; dsimp only [mEx]
    have hlen : (surfaceToBytes (W.tileYHwx ⟨ti, hti⟩)).length = surfSpan tileOutD := by rw [hYLen, hSpOutEq']
    have hLt : surfSpan tileOutD < 2 ^ 64 := by omega
    rw [← hlen]; exact writeBytes_readBytes_eq mE2 (spBssAddr P.L P.L.tileOutBufBssOff) _ (by omega)
  exact hcont sPost (tr ++ [.ane (.aneExec (BitVec.ofNat 64 (4 + pIdx)) #[roundTripSurface tileIn])])
    hPost_inv (by rw [hsPost]; rfl) hPost_os hPost_dev hPost_x0 hPost_x26 hPost_x27
    hEx_tileOutMem hEx_outRef
    (fun off hoff hout => by rw [hPost_mem]; exact hEx_presBelowOut off (by omega) hout)
    hPost_shm ⟨#[roundTripSurface tileIn], rfl⟩

private theorem sp_tile_step_stitch {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    {frame outSurfs : Array (Machine.Surface UInt16)}
    (W : SpatialFrameExecWitness P frame outSurfs)
    {done : VaneState → List VaneEffect → Prop} {shmBase : BitVec 64}
    {ti : Nat} (hti : ti < vt.tiled.tiles.size)
    (hp : (vt.tiled.tiles[ti]'hti).programIdx < P.L.numSlots)
    {sPost : VaneState} {trPost : List VaneEffect}
    (hPost_inv : SpatialExecInv P ctx sPost P.L.numSlots shmBase)
    (hPost_pc : sPost.cpu.pc = pcAt 172)
    (hPost_x0 : sPost.cpu.readReg64 Reg.x0 = 0#64)
    (hPost_x26 : sPost.cpu.readReg64 Reg.x26 = BitVec.ofNat 64 ti)
    (hPost_x27 : sPost.cpu.readReg64 Reg.x27 = rodataAddr (P.L.tileTableOff + 112 * ti))
    (hEx_tileOutMem : sPost.cpu.mem.readBytes (spBssAddr P.L P.L.tileOutBufBssOff)
      (surfSpan {
        c := P.L.totalOutC,
        h := (vt.tiled.programs[(vt.tiled.tiles[ti]'hti).programIdx]'(P.programs_size.symm ▸ hp)).outH,
        w := (vt.tiled.programs[(vt.tiled.tiles[ti]'hti).programIdx]'(P.programs_size.symm ▸ hp)).outW }) =
      surfaceToBytes (W.tileYHwx ⟨ti, hti⟩))
    (hEx_outRef : MemRefinesSpatialOutputs sPost.cpu.mem (spBssAddr P.L P.L.outBaseBssOff)
      P.L.totalOutC P.L.fullOutH P.L.fullOutW P.fullDesc.outputs (W.accAt ⟨ti, Nat.lt_succ_of_lt hti⟩))
    (hcont : ∀ s',
      SpatialExecInv P ctx s' P.L.numSlots shmBase →
      s'.cpu.pc = pcAt 144 →
      s'.cpu.os = sPost.cpu.os → s'.dev = sPost.dev →
      s'.cpu.readReg64 Reg.x26 = BitVec.ofNat 64 (ti + 1) →
      s'.cpu.readReg64 Reg.x27 = rodataAddr (P.L.tileTableOff + 112 * (ti + 1)) →
      MemRefinesSpatialOutputs s'.cpu.mem (spBssAddr P.L P.L.outBaseBssOff)
        P.L.totalOutC P.L.fullOutH P.L.fullOutW P.fullDesc.outputs (W.accAt ⟨ti + 1, Nat.succ_lt_succ hti⟩) →
      (∀ off < P.L.outBaseBssOff, s'.cpu.mem.read8 (spBssAddr P.L off) = sPost.cpu.mem.read8 (spBssAddr P.L off)) →
      shmUnchanged sPost s' →
      VaneServerStepReachesTrace target done s' trPost) :
    VaneServerStepReachesTrace target done sPost trPost := by
  have hB := spBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have htiS : ti < P.L.tileSteps.length := P.tiles_size ▸ hti
  let t := vt.tiled.tiles[ti]'hti
  let pIdx := t.programIdx
  have hp' : pIdx < P.L.numSlots := hp
  let p := vt.tiled.programs[pIdx]'(P.programs_size.symm ▸ hp)
  let sp := P.L.progSpecs[pIdx]'(P.L.progSpecs_len ▸ hp)
  let fullOutD : TensorDims := { c := P.L.totalOutC, h := P.L.fullOutH, w := P.L.fullOutW }
  let tileOutD : TensorDims := { c := P.L.totalOutC, h := p.outH, w := p.outW }
  rcases P.tile_valid ti hti with ⟨_, _, _, hOutY, hOutX, hCropY, hCropX, hStEq⟩
  rcases P.prog_valid pIdx hp with
    ⟨⟨_, _, _, _, _, hPOutH, hPOutW, _, _, _, _, _, _, _, _, _, _, hSpOutEq, _, _, _, _, _, _, _⟩, _, hSpOutLe⟩
  have hOutY' : t.outY0 + t.outH ≤ P.L.fullOutH := hOutY
  have hOutX' : t.outX0 + t.outW ≤ P.L.fullOutW := hOutX
  have hCropY' : t.cropY + t.outH ≤ p.outH := hCropY
  have hCropX' : t.cropX + t.outW ≤ p.outW := hCropX
  have hSpOutEq' : sp.tileOutBytes = surfSpan tileOutD := hSpOutEq
  have hSpOutLe' : sp.tileOutBytes ≤ P.L.maxTileOutBytes := hSpOutLe
  rcases W.tileOk ⟨ti, hti⟩ with ⟨_, hYSize, _⟩
  -- 172..173: check ioctl return >= 0
  refine sp_cmpImm 172 .x0 0#12 false hPost_inv.running hPost_pc hPost_inv.memOk.codeLoaded ?_
  refine sp_bCond_false 173 .LT 0x108#64 hPost_inv.running rfl hPost_inv.memOk.codeLoaded
    (by simp only [CpuState.setPC, CpuState.setPState, Bool.false_eq_true, ↓reduceIte, hPost_x0]
        exact condHolds_lt_of_lt_2_63 (v := 0#64) (by decide)) ?_
  -- 174..183: Stitch cropped output window from tileOutBuf into outBase via `fn_rect_copy_u16`
  have hcfg21 := spCfg_read64_at hPost_inv.memOk 21 P.L.totalOutC
  have hcfg22 := spCfg_read64_at hPost_inv.memOk 22 (surfPlane fullOutD)
  have hcfg23 := spCfg_read64_at hPost_inv.memOk 23 (surfRow fullOutD)
  have hT8 := spTileTable_read64 hPost_inv.memOk htiS 8 (by decide)
  have hT9 := spTileTable_read64 hPost_inv.memOk htiS 9 (by decide)
  have hT10 := spTileTable_read64 hPost_inv.memOk htiS 10 (by decide)
  have hT11 := spTileTable_read64 hPost_inv.memOk htiS 11 (by decide)
  have hT12 := spTileTable_read64 hPost_inv.memOk htiS 12 (by decide)
  have hT13 := spTileTable_read64 hPost_inv.memOk htiS 13 (by decide)
  let outSrcOff := P.L.tileOutBufBssOff + t.cropY * surfRow tileOutD + 2 * t.cropX
  let outDstOff := P.L.outBaseBssOff + t.outY0 * surfRow fullOutD + 2 * t.outX0
  refine sp_ldr64 174 .x0 .x27 0x48#64 (rodataAddr (P.L.tileTableOff + 112 * ti + 8 * 9)) (spBssAddr P.L outDstOff)
    hPost_inv.running rfl hPost_inv.memOk.codeLoaded (by simp [hPost_x27, rodataAddr_add])
    hT9.2 (by simpa [hStEq, spBssAddr, outDstOff, fullOutD] using hT9.1) ?_
  refine sp_ldr64 175 .x1 .x27 0x40#64 (rodataAddr (P.L.tileTableOff + 112 * ti + 8 * 8)) (spBssAddr P.L outSrcOff)
    hPost_inv.running rfl hPost_inv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hPost_x27, rodataAddr_add])
    hT8.2 (by simpa [hStEq, spBssAddr, outSrcOff, tileOutD] using hT8.1) ?_
  refine sp_ldr64 176 .x2 .x19 0xa8#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 21)) (BitVec.ofNat 64 P.L.totalOutC)
    hPost_inv.running rfl hPost_inv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hPost_inv.x19_eq]; unfold CFG_VADDR; decide) hcfg21.2 hcfg21.1 ?_
  refine sp_ldr64 177 .x3 .x27 0x50#64 (rodataAddr (P.L.tileTableOff + 112 * ti + 8 * 10)) (BitVec.ofNat 64 t.outH)
    hPost_inv.running rfl hPost_inv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hPost_x27, rodataAddr_add])
    hT10.2 (by simpa [hStEq] using hT10.1) ?_
  refine sp_ldr64 178 .x4 .x27 0x58#64 (rodataAddr (P.L.tileTableOff + 112 * ti + 8 * 11)) (BitVec.ofNat 64 (2 * t.outW))
    hPost_inv.running rfl hPost_inv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hPost_x27, rodataAddr_add])
    hT11.2 (by simpa [hStEq] using hT11.1) ?_
  refine sp_ldr64 179 .x5 .x19 0xb0#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 22)) (BitVec.ofNat 64 (surfPlane fullOutD))
    hPost_inv.running rfl hPost_inv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hPost_inv.x19_eq]; unfold CFG_VADDR; decide) hcfg22.2 hcfg22.1 ?_
  refine sp_ldr64 180 .x6 .x19 0xb8#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 23)) (BitVec.ofNat 64 (surfRow fullOutD))
    hPost_inv.running rfl hPost_inv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hPost_inv.x19_eq]; unfold CFG_VADDR; decide) hcfg23.2 hcfg23.1 ?_
  refine sp_ldr64 181 .x7 .x27 0x60#64 (rodataAddr (P.L.tileTableOff + 112 * ti + 8 * 12)) (BitVec.ofNat 64 (surfPlane tileOutD))
    hPost_inv.running rfl hPost_inv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hPost_x27, rodataAddr_add])
    hT12.2 (by simpa [hStEq, tileOutD] using hT12.1) ?_
  refine sp_ldr64 182 .x8 .x27 0x68#64 (rodataAddr (P.L.tileTableOff + 112 * ti + 8 * 13)) (BitVec.ofNat 64 (surfRow tileOutD))
    hPost_inv.running rfl hPost_inv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hPost_x27, rodataAddr_add])
    hT13.2 (by simpa [hStEq, tileOutD] using hT13.1) ?_
  refine sp_bl 183 271 0x160#64 hPost_inv.running rfl hPost_inv.memOk.codeLoaded ?_
  apply srv_with_state; intro sPreS hsPreS
  have hPreS_mem : sPreS.cpu.mem = sPost.cpu.mem := by rw [hsPreS]; rfl
  have hFullOutSpanEq : P.L.totalOutputBytes = surfSpan fullOutD := P.totalOutputBytes_eq
  have hOutPos := P.fullOut_pos
  have hDstRowGe : 2 * t.outW ≤ surfRow fullOutD :=
    Nat.le_trans (by dsimp only [fullOutD]; omega) (surfRow_ge_two_w fullOutD)
  have hSrcRowGe : 2 * t.outW ≤ surfRow tileOutD :=
    Nat.le_trans (by dsimp only [tileOutD]; omega) (surfRow_ge_two_w tileOutD)
  have hDstPlaneGe : t.outH * surfRow fullOutD ≤ surfPlane fullOutD :=
    Nat.mul_le_mul_right _ (by dsimp only [fullOutD]; omega)
  have hSrcPlaneGe : t.outH * surfRow tileOutD ≤ surfPlane tileOutD :=
    Nat.mul_le_mul_right _ (by dsimp only [tileOutD]; omega)
  have hDstBound : ∀ c < P.L.totalOutC, ∀ r < t.outH,
      t.outY0 * surfRow fullOutD + 2 * t.outX0 + (c * surfPlane fullOutD + r * surfRow fullOutD) + 2 * t.outW ≤
        surfSpan fullOutD := fun c hc r hr => by
    have h1 := surfRow_ge_two_w fullOutD
    have h2 : (t.outY0 + r + 1) * surfRow fullOutD ≤ surfPlane fullOutD := Nat.mul_le_mul_right _ (by dsimp only [fullOutD]; omega)
    have h3 : (c + 1) * surfPlane fullOutD ≤ P.L.totalOutC * surfPlane fullOutD := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul] at h2; rw [Nat.add_mul, Nat.one_mul] at h3
    unfold surfSpan; dsimp only [fullOutD] at h1 h2 h3 ⊢; omega
  have hSrcBound : ∀ c < P.L.totalOutC, ∀ r < t.outH,
      t.cropY * surfRow tileOutD + 2 * t.cropX + (c * surfPlane tileOutD + r * surfRow tileOutD) + 2 * t.outW ≤
        surfSpan tileOutD := fun c hc r hr => by
    have h1 := surfRow_ge_two_w tileOutD
    have h2 : (t.cropY + r + 1) * surfRow tileOutD ≤ surfPlane tileOutD := Nat.mul_le_mul_right _ (by dsimp only [tileOutD]; omega)
    have h3 : (c + 1) * surfPlane tileOutD ≤ P.L.totalOutC * surfPlane tileOutD := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul] at h2; rw [Nat.add_mul, Nat.one_mul] at h3
    unfold surfSpan; dsimp only [tileOutD] at h1 h2 h3 ⊢; omega
  have hCLeSpan : P.L.totalOutC ≤ surfSpan fullOutD :=
    Nat.le_mul_of_pos_right _ (surfPlane_pos_of_pos hOutPos.2.1 hOutPos.2.2)
  have hHLeSpan : P.L.fullOutH ≤ surfSpan fullOutD :=
    Nat.le_trans (Nat.le_mul_of_pos_right _ (surfRow_pos_of_w_pos hOutPos.2.2)) (Nat.le_mul_of_pos_left _ hOutPos.1)
  refine sp_rect_copy_u16_spec P.L.totalOutC (dst := spBssAddr P.L outDstOff)
    (src := spBssAddr P.L outSrcOff) (retPc := pcAt 184)
    (rows := t.outH) (cols := t.outW) (dstPlane := surfPlane fullOutD) (dstRow := surfRow fullOutD)
    (srcPlane := surfPlane tileOutD) (srcRow := surfRow tileOutD)
    (by omega) (by omega)
    hDstRowGe hDstPlaneGe (by change surfSpan fullOutD < 2 ^ 64; omega)
    hSrcRowGe hSrcPlaneGe (by change surfSpan tileOutD < 2 ^ 64; omega)
    (fun p1 hp1 r1 hr1 b1 hb1 p2 hp2 r2 hr2 b2 hb2 => by
      have hd := hDstBound p1 hp1 r1 hr1; have hs := hSrcBound p2 hp2 r2 hr2
      rw [spBssAddr_add, spBssAddr_add]
      exact bss_addr_ne_of_disjoint (by omega) (by omega) (by dsimp only [outDstOff, outSrcOff]; omega))
    (by rw [hsPreS]; exact hPost_inv.running) (by rw [hsPreS]; rfl) (hPreS_mem ▸ hPost_inv.memOk.codeLoaded)
    (by rw [hsPreS]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreS]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreS]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreS]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreS]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreS]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreS]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreS]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreS]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreS]; simp [readReg64_writeReg64_gpr])
    (fun c hc r hr => by rw [hPreS_mem, spBssAddr_add]; have := hDstBound c hc r hr; exact hPost_inv.memOk.canWrite_bss (by dsimp only [outDstOff]; omega))
    (fun c hc r hr => by rw [hPreS_mem, spBssAddr_add]; have := hSrcBound c hc r hr; exact hPost_inv.memOk.canRead_bss (by omega)) ?_
  intro s184 h184_run h184_pc h184_fr h184_cop h184_oth h184_os h184_dev h184_reg
  have h184_presBelowOut : ∀ off < P.L.outBaseBssOff,
      s184.cpu.mem.read8 (spBssAddr P.L off) = sPost.cpu.mem.read8 (spBssAddr P.L off) := fun off hoff => by
    rw [h184_oth _ (fun c hc r hr b hb => by
          have := hDstBound c hc r hr; rw [spBssAddr_add]; exact bss_addr_ne_of_disjoint (by dsimp only [outDstOff]; omega) (by omega) (by dsimp only [outDstOff]; omega)),
        hPreS_mem]
  have h184_inv : SpatialExecInv P ctx s184 P.L.numSlots shmBase :=
    spatialExecInv_of_mem_change hPost_inv h184_run
      (hPost_inv.memOk.of_perm_meta_frozen (hPreS_mem ▸ h184_fr.1)
        (fun a => (h184_fr.2.1 a).trans (by rw [hPreS_mem])) (fun a ha => h184_fr.2.2 a (by rw [hPreS_mem]; exact ha)))
      (hPost_inv.shmMapped.of_perm_meta
        (fun a => (h184_fr.2.1 a).trans (by rw [hPreS_mem])) (fun a ha => h184_fr.2.2 a (by rw [hPreS_mem]; exact ha)))
      (fun k hk => by
        rw [← hPost_inv.slotFdsMem k hk]; apply read64_eq_of_read8; intro b hb
        rw [spBssAddr_add]; exact h184_presBelowOut _ (by omega))
      (h184_os.trans (by rw [hsPreS]; rfl)) (h184_dev.trans (by rw [hsPreS]))
      (fun r hr => (h184_reg r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hsPreS, readReg64_writeReg64_gpr]))
  have h184_shm : shmUnchanged sPost s184 :=
    sp_shmUnchanged_of_readBytes hPost_inv h184_inv fun k hk => by
      rw [h184_oth _ (fun c hc r hr b hb => by
            have := hDstBound c hc r hr; rw [spBssAddr_add]; exact sp_shm_bss_addr_ne hPost_inv.shmMapped hk (by dsimp only [outDstOff]; omega)),
          hPreS_mem]
  have h184_outRef : MemRefinesSpatialOutputs s184.cpu.mem (spBssAddr P.L P.L.outBaseBssOff)
      P.L.totalOutC P.L.fullOutH P.L.fullOutW P.fullDesc.outputs (W.accAt ⟨ti + 1, Nat.succ_lt_succ hti⟩) := by
    rcases W.accStep ⟨ti, hti⟩ with ⟨_, hAccEq⟩
    rw [hAccEq]
    exact memRefinesSpatialOutputs_step hOutPos.2.1 hOutPos.2.2 P.outputs_c_sum P.outputs_dims
      ⟨hOutY, hOutX⟩ ⟨hCropY, hCropX⟩ (by change surfSpan fullOutD < 2 ^ 64; omega)
      hEx_outRef (surfaceRefines_refl _) hYSize hEx_tileOutMem
      (fun c hc r hr b hb => by
        have hcp := h184_cop c hc r hr b hb; rw [hPreS_mem] at hcp
        have hDstAddr : spBssAddr P.L outDstOff = spBssAddr P.L P.L.outBaseBssOff +
            BitVec.ofNat 64 (t.outY0 * surfRow fullOutD + 2 * t.outX0) := by
          dsimp only [outDstOff]; rw [spBssAddr_add, Nat.add_assoc]
        have hSrcAddr : spBssAddr P.L outSrcOff = spBssAddr P.L P.L.tileOutBufBssOff +
            BitVec.ofNat 64 (t.cropY * surfRow tileOutD + 2 * t.cropX) := by
          dsimp only [outSrcOff]; rw [spBssAddr_add, Nat.add_assoc]
        rw [← hDstAddr, ← hSrcAddr]; exact hcp)
      (fun a ha => by
        rw [← hPreS_mem]; apply h184_oth a; intro c hc r hr b hb
        have hDstAddr : spBssAddr P.L outDstOff = spBssAddr P.L P.L.outBaseBssOff +
            BitVec.ofNat 64 (t.outY0 * surfRow fullOutD + 2 * t.outX0) := by
          dsimp only [outDstOff]; rw [spBssAddr_add, Nat.add_assoc]
        rw [hDstAddr]; exact ha c hc r hr b hb)
  -- 184..186: increment x26, advance x27 by 112, branch back to tile_loop (144)
  have h184_x26 : s184.cpu.readReg64 .x26 = BitVec.ofNat 64 ti :=
    (h184_reg 26#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (by rw [hsPreS]; simp [readReg64_writeReg64_gpr, hPost_x26])
  have h184_x27 : s184.cpu.readReg64 .x27 = rodataAddr (P.L.tileTableOff + 112 * ti) :=
    (h184_reg 27#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (by rw [hsPreS]; simp [readReg64_writeReg64_gpr, hPost_x27])
  refine sp_addImm 184 .x26 .x26 1#12 false (BitVec.ofNat 64 (ti + 1)) h184_inv.running h184_pc h184_inv.memOk.codeLoaded
    (by rw [h184_x26]; apply BitVec.eq_of_toNat_eq; simp) ?_
  refine sp_addImm 185 .x27 .x27 112#12 false (rodataAddr (P.L.tileTableOff + 112 * (ti + 1))) h184_inv.running rfl h184_inv.memOk.codeLoaded
    (by simp [readReg64_writeReg64_gpr, h184_x27, rodataAddr_add]; exact congrArg rodataAddr (by omega)) ?_
  refine sp_b 186 144 0xffffffffffffff58#64 h184_inv.running rfl h184_inv.memOk.codeLoaded ?_
  apply srv_with_state; intro sEnd hsEnd
  have hEnd_inv : SpatialExecInv P ctx sEnd P.L.numSlots shmBase :=
    spatialExecInv_of_unchanged h184_inv (by rw [hsEnd]; exact h184_inv.running) (by rw [hsEnd]; rfl) (by rw [hsEnd]; rfl)
      (by rw [hsEnd]) (fun r hr => by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hsEnd, readReg64_writeReg64_gpr])
  exact hcont sEnd hEnd_inv (by rw [hsEnd]; rfl)
    (by rw [hsEnd]; exact h184_os.trans (by rw [hsPreS]; rfl))
    (by rw [hsEnd]; exact h184_dev.trans (by rw [hsPreS]))
    (by rw [hsEnd]; simp [readReg64_writeReg64_gpr])
    (by rw [hsEnd]; simp [readReg64_writeReg64_gpr])
    (by rw [hsEnd]; exact h184_outRef)
    (fun off hoff => by rw [hsEnd]; exact h184_presBelowOut off hoff)
    (sp_shmUnchanged_trans hPost_inv h184_inv h184_shm
      (sp_shmUnchanged_of_readBytes h184_inv hEnd_inv fun _ _ => by rw [hsEnd]; rfl))

-- ============================================================================
-- 3. Tile Loop (`pcAt 144 → 187`) & Full Frame Execution (`pcAt 139 → 187`)
-- ============================================================================

private theorem sp_tile_loop_run {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    (hKind : chain.kind = .spatialTile vt)
    {frame outSurfs : Array (Machine.Surface UInt16)}
    (W : SpatialFrameExecWitness P frame outSurfs)
    {done : VaneState → List VaneEffect → Prop} {shmBase : BitVec 64}
    (rem : Nat) {ti : Nat} (hsum : ti + rem = vt.tiled.tiles.size)
    {s : VaneState} {tr : List VaneEffect}
    (hinv : SpatialExecInv P ctx s P.L.numSlots shmBase)
    (hpc : s.cpu.pc = pcAt 144)
    (hx26 : s.cpu.readReg64 Reg.x26 = BitVec.ofNat 64 ti)
    (hx27 : s.cpu.readReg64 Reg.x27 = rodataAddr (P.L.tileTableOff + 112 * ti))
    (hInMem : s.cpu.mem.readBytes (spBssAddr P.L P.L.inBaseBssOff) P.L.totalInputBytes =
      surfaceToBytes (frame[0]'(by rw [W.frameSz]; omega)))
    (hOutRef : MemRefinesSpatialOutputs s.cpu.mem (spBssAddr P.L P.L.outBaseBssOff)
      P.L.totalOutC P.L.fullOutH P.L.fullOutW P.fullDesc.outputs (W.accAt ⟨ti, by omega⟩))
    (hcont : ∀ s' tr',
      SpatialExecInv P ctx s' P.L.numSlots shmBase →
      s'.cpu.pc = pcAt 187 →
      s'.cpu.os = s.cpu.os → s'.dev = s.dev →
      MemRefinesSpatialOutputs s'.cpu.mem (spBssAddr P.L P.L.outBaseBssOff)
        P.L.totalOutC P.L.fullOutH P.L.fullOutW P.fullDesc.outputs outSurfs →
      (∀ off < 64, s'.cpu.mem.read8 (spBssAddr P.L (P.L.reqBufBssOff + off)) =
        s.cpu.mem.read8 (spBssAddr P.L (P.L.reqBufBssOff + off))) →
      shmUnchanged s s' →
      (∃ extra, tr' = tr ++ extra ∧ extra.length = rem ∧ ∀ e ∈ extra, ∃ fd ins, e = .ane (.aneExec fd ins)) →
      VaneServerStepReachesTrace target done s' tr') :
    VaneServerStepReachesTrace target done s tr := by
  have hB := spBss_bounds P
  induction rem generalizing ti s tr with
  | zero =>
    have htiEq : ti = vt.tiled.tiles.size := by omega
    subst htiEq
    refine sp_cmpReg 144 .x26 .x25 hinv.running hpc hinv.memOk.codeLoaded ?_
    refine sp_bCond_true 145 187 .CS 0xa8#64 hinv.running rfl hinv.memOk.codeLoaded
      (by simp only [CpuState.setPC, CpuState.setPState, hx26, hinv.x25_eq, P.tiles_size]; exact conditionHolds_cs_true_self _) ?_
    apply srv_with_state; intro s' hs'
    have hInv' : SpatialExecInv P ctx s' P.L.numSlots shmBase :=
      spatialExecInv_of_unchanged hinv (by rw [hs']; exact hinv.running) (by rw [hs']; rfl) (by rw [hs']; rfl)
        (by rw [hs']) (fun r hr => by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hs'])
    exact hcont s' tr hInv' (by rw [hs']; rfl) (by rw [hs']; rfl) (by rw [hs'])
      (by rw [hs', ← W.accFinal]; exact hOutRef) (fun _ _ => by rw [hs']; rfl)
      (sp_shmUnchanged_of_readBytes hinv hInv' fun _ _ => by rw [hs']; rfl)
      ⟨[], by simp, rfl, fun _ h => by cases h⟩
  | succ rem' ih =>
    have hti : ti < vt.tiled.tiles.size := by omega
    refine sp_tile_step_extract W hti hinv hpc hx26 hx27 hInMem ?_
    intro s159; dsimp only; intro hp hinv159 hpc159 hos159 hdev159 hx26_159 hx27_159 hTileIn159 hPres159 hShm159
    have hOutRef159 : MemRefinesSpatialOutputs s159.cpu.mem (spBssAddr P.L P.L.outBaseBssOff)
        P.L.totalOutC P.L.fullOutH P.L.fullOutW P.fullDesc.outputs (W.accAt ⟨ti, Nat.lt_succ_of_lt hti⟩) := by
      let fullOutD : TensorDims := { c := P.L.totalOutC, h := P.L.fullOutH, w := P.L.fullOutW }
      have hSpanEq := P.totalOutputBytes_eq
      refine ⟨hOutRef.size_eq, fun oi hoi ch y x u hu lo hlo => ?_, fun j hj hpad => ?_⟩
      · rw [spBssAddr_add]
        have hMemO := Array.getElem_mem_toList hoi
        rcases P.outputs_dims _ hMemO with ⟨_, hOh, hOw⟩
        have hCp := cPrefix_add_le_total P.fullDesc.outputs hoi
        have hRowGe := surfRow_ge_two_w fullOutD
        have h1 : (y.val + 1) * surfRow fullOutD ≤ surfPlane fullOutD := Nat.mul_le_mul_right _ (by dsimp only [fullOutD]; omega)
        have h2 : (cPrefix P.fullDesc.outputs oi + ch.val + 1) * surfPlane fullOutD ≤ P.L.totalOutC * surfPlane fullOutD :=
          Nat.mul_le_mul_right _ (by have := P.outputs_c_sum; omega)
        rw [Nat.add_mul, Nat.one_mul] at h1 h2
        have hOffLt : (cPrefix P.fullDesc.outputs oi + ch.val) * surfPlane fullOutD + y.val * surfRow fullOutD + 2 * x.val + lo < surfSpan fullOutD := by
          unfold surfSpan; dsimp only [fullOutD] at hRowGe h1 h2 ⊢; omega
        dsimp only [fullOutD] at hOffLt
        rw [hPres159 _ (by omega), ← spBssAddr_add]
        exact hOutRef.active oi hoi ch y x u hu lo hlo
      · rw [spBssAddr_add, hPres159 _ (by omega), ← spBssAddr_add]
        exact hOutRef.padding j hj hpad
    refine sp_tile_step_ioctl hKind W hti hp hinv159 hpc159 hx26_159 hx27_159 hTileIn159 hOutRef159 ?_
    intro sPost trNext hinvPost hpcPost hosPost hdevPost hx0Post hx26Post hx27Post hTileOutPost hOutRefPost hPresPost hShmPost ⟨inArr, hTrNext⟩
    refine sp_tile_step_stitch W hti hp hinvPost hpcPost hx0Post hx26Post hx27Post hTileOutPost hOutRefPost ?_
    intro sNext hinvNext hpcNext hosNext hdevNext hx26Next hx27Next hOutRefNext hPresNext hShmNext
    have hPresBoth : ∀ off < P.L.outBaseBssOff,
        (off < P.L.loadArgsBssOff + 256 ∨ P.L.loadArgsBssOff + 272 ≤ off) →
        sNext.cpu.mem.read8 (spBssAddr P.L off) = s159.cpu.mem.read8 (spBssAddr P.L off) := fun off hoff hout => by
      rw [hPresNext off hoff, hPresPost off hoff hout]
    have hShm159Next : shmUnchanged s159 sNext := sp_shmUnchanged_trans hinv159 hinvPost hShmPost hShmNext
    have hInMemNext : sNext.cpu.mem.readBytes (spBssAddr P.L P.L.inBaseBssOff) P.L.totalInputBytes =
        surfaceToBytes (frame[0]'(by rw [W.frameSz]; omega)) := by
      rw [← hInMem]; apply readBytes_eq_of_read8; intro k hk
      rw [spBssAddr_add, hPresBoth _ (by omega) (Or.inr (by omega)), hPres159 _ (by omega)]
    refine ih (ti := ti + 1) (by omega) hinvNext hpcNext hx26Next hx27Next hInMemNext hOutRefNext ?_
    intro s' tr' hinv' hpc' hos' hdev' hOutRef' hReq' hShm' ⟨extra, hTrEq, hExLen, hExAll⟩
    refine hcont s' tr' hinv' hpc' (hos'.trans (hosNext.trans (hosPost.trans hos159)))
      (hdev'.trans (hdevNext.trans (hdevPost.trans hdev159))) hOutRef'
      (fun off hoff => by
        rw [hReq' off hoff, hPresBoth _ (by omega) (Or.inr (by omega)), hPres159 _ (by omega)])
      (sp_shmUnchanged_trans hinv hinvNext
        (sp_shmUnchanged_trans hinv hinv159 hShm159 hShm159Next) hShm')
      ⟨.ane (.aneExec (BitVec.ofNat 64 (4 + (vt.tiled.tiles[ti]'hti).programIdx)) inArr) :: extra,
        by rw [hTrEq, hTrNext, List.append_assoc]; rfl, by simp [hExLen], fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | hIn
    · exact ⟨_, _, rfl⟩
    · exact hExAll e hIn

/-- Full Phase 3 spatial execution (`spatial_exec_start`, `pcAt 139 → 187`):
    zeroes `outBase`, runs all `P.L.tileSteps.length` tiles, leaves `surfacesToBytes outSurfs` in
    `[outBase, outBase + totalOutputBytes)`, preserves `reqBuf` and `SHM_SLOT`, and appends
    `P.L.tileSteps.length` `.aneExec` events. -/
theorem sp_exec_frame_run {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    (hKind : chain.kind = .spatialTile vt)
    {frame outSurfs : Array (Machine.Surface UInt16)}
    (W : SpatialFrameExecWitness P frame outSurfs)
    {done : VaneState → List VaneEffect → Prop} {shmBase : BitVec 64}
    {s : VaneState} {tr : List VaneEffect}
    (hinv : SpatialExecInv P ctx s P.L.numSlots shmBase)
    (hpc : s.cpu.pc = pcAt 139)
    (hInMem : s.cpu.mem.readBytes (spBssAddr P.L P.L.inBaseBssOff) P.L.totalInputBytes =
      surfaceToBytes (frame[0]'(by rw [W.frameSz]; omega)))
    (hcont : ∀ s' tr',
      SpatialExecInv P ctx s' P.L.numSlots shmBase →
      s'.cpu.pc = pcAt 187 →
      s'.cpu.os = s.cpu.os → s'.dev = s.dev →
      s'.cpu.mem.readBytes (spBssAddr P.L P.L.outBaseBssOff) P.L.totalOutputBytes = surfacesToBytes outSurfs →
      (∀ off < 64, s'.cpu.mem.read8 (spBssAddr P.L (P.L.reqBufBssOff + off)) =
        s.cpu.mem.read8 (spBssAddr P.L (P.L.reqBufBssOff + off))) →
      shmUnchanged s s' →
      (∃ extra, tr' = tr ++ extra ∧ extra.length = P.L.tileSteps.length ∧
        ∀ e ∈ extra, ∃ fd ins, e = .ane (.aneExec fd ins)) →
      VaneServerStepReachesTrace target done s' tr') :
    VaneServerStepReachesTrace target done s tr := by
  have hB := spBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hMod64 := P.L.totalOutputBytes_mod64
  have hcfg7 := spCfg_read64_at hinv.memOk 7 (P.L.seg1Vaddr + P.L.outBaseBssOff)
  have hcfg8 := spCfg_read64_at hinv.memOk 8 P.L.totalOutputBytes
  refine sp_ldr64 139 .x0 .x19 0x38#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 7)) (spBssAddr P.L P.L.outBaseBssOff)
    hinv.running hpc hinv.memOk.codeLoaded (by rw [hinv.x19_eq]; unfold CFG_VADDR; decide) hcfg7.2 hcfg7.1 ?_
  refine sp_ldr64 140 .x1 .x19 0x40#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 8)) (BitVec.ofNat 64 P.L.totalOutputBytes)
    hinv.running rfl hinv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hinv.x19_eq]; unfold CFG_VADDR; decide) hcfg8.2 hcfg8.1 ?_
  refine sp_bl 141 257 0x1d0#64 hinv.running rfl hinv.memOk.codeLoaded ?_
  apply srv_with_state; intro sPreZ hsPreZ
  have hPreZ_mem : sPreZ.cpu.mem = s.cpu.mem := by rw [hsPreZ]; rfl
  let q := P.L.totalOutputBytes / 8
  have hqEq : 8 * q = P.L.totalOutputBytes := by omega
  refine sp_memzero8_spec q (dst := spBssAddr P.L P.L.outBaseBssOff) (retPc := pcAt 142) (by omega)
    (by rw [hsPreZ]; exact hinv.running) (by rw [hsPreZ]; rfl) (hPreZ_mem ▸ hinv.memOk.codeLoaded)
    (by rw [hsPreZ]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreZ, hqEq]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreZ]; simp [readReg64_writeReg64_gpr])
    (by rw [hPreZ_mem, hqEq]; exact hinv.memOk.canWrite_bss (by omega)) ?_
  intro sZ hZ_run hZ_pc hZ_fr hZ_zero hZ_oth hZ_os hZ_dev hZ_reg
  have hZ_presBelow : ∀ off < P.L.outBaseBssOff, sZ.cpu.mem.read8 (spBssAddr P.L off) = s.cpu.mem.read8 (spBssAddr P.L off) :=
    fun off hoff => by
      rw [hZ_oth _ (fun j hj => by rw [spBssAddr_add]; exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)), hPreZ_mem]
  have hZ_inv : SpatialExecInv P ctx sZ P.L.numSlots shmBase :=
    spatialExecInv_of_mem_change hinv hZ_run
      (hinv.memOk.of_perm_meta_frozen (hPreZ_mem ▸ hZ_fr.1)
        (fun a => (hZ_fr.2.1 a).trans (by rw [hPreZ_mem])) (fun a ha => hZ_fr.2.2 a (by rw [hPreZ_mem]; exact ha)))
      (hinv.shmMapped.of_perm_meta
        (fun a => (hZ_fr.2.1 a).trans (by rw [hPreZ_mem])) (fun a ha => hZ_fr.2.2 a (by rw [hPreZ_mem]; exact ha)))
      (fun k hk => by
        rw [← hinv.slotFdsMem k hk]; apply read64_eq_of_read8; intro b hb
        rw [spBssAddr_add]; exact hZ_presBelow _ (by omega))
      (hZ_os.trans (by rw [hsPreZ]; rfl)) (hZ_dev.trans (by rw [hsPreZ]))
      (fun r hr => (hZ_reg r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hsPreZ, readReg64_writeReg64_gpr]))
  have hZ_shm : shmUnchanged s sZ := sp_shmUnchanged_of_readBytes hinv hZ_inv fun k hk => by
    rw [hZ_oth _ (fun j hj => by rw [spBssAddr_add]; exact sp_shm_bss_addr_ne hinv.shmMapped hk (by omega)), hPreZ_mem]
  have hcfg4 := spCfg_read64_at hZ_inv.memOk 4 (SEG0_VADDR + P.L.tileTableOff)
  refine sp_movz 142 .x26 0#16 0 0#64 hZ_inv.running hZ_pc hZ_inv.memOk.codeLoaded ?_
  refine sp_ldr64 143 .x27 .x19 0x20#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 4)) (rodataAddr P.L.tileTableOff)
    hZ_inv.running rfl hZ_inv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hZ_inv.x19_eq]; unfold CFG_VADDR; decide) hcfg4.2 hcfg4.1 ?_
  apply srv_with_state; intro s144 hs144
  have h144_inv : SpatialExecInv P ctx s144 P.L.numSlots shmBase :=
    spatialExecInv_of_unchanged hZ_inv (by rw [hs144]; exact hZ_inv.running) (by rw [hs144]; rfl) (by rw [hs144]; rfl)
      (by rw [hs144]) (fun r hr => by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hs144, readReg64_writeReg64_gpr])
  have h144_mem : s144.cpu.mem = sZ.cpu.mem := by rw [hs144]; rfl
  have h144_inMem : s144.cpu.mem.readBytes (spBssAddr P.L P.L.inBaseBssOff) P.L.totalInputBytes =
      surfaceToBytes (frame[0]'(by rw [W.frameSz]; omega)) := by
    rw [h144_mem, ← hInMem]; apply readBytes_eq_of_read8; intro k hk
    rw [spBssAddr_add]; exact hZ_presBelow _ (by omega)
  have h144_outRef : MemRefinesSpatialOutputs s144.cpu.mem (spBssAddr P.L P.L.outBaseBssOff)
      P.L.totalOutC P.L.fullOutH P.L.fullOutW P.fullDesc.outputs (W.accAt ⟨0, Nat.zero_lt_succ _⟩) := by
    rw [W.accInit, h144_mem]
    exact memRefinesSpatialOutputs_init fun j hj => hZ_zero j (by rw [hqEq, P.totalOutputBytes_eq]; exact hj)
  refine sp_tile_loop_run hKind W vt.tiled.tiles.size (ti := 0) (by omega) h144_inv
    (by rw [hs144]; rfl) (by rw [hs144]; simp [readReg64_writeReg64_gpr])
    (by rw [hs144]; simp [readReg64_writeReg64_gpr]) h144_inMem h144_outRef ?_
  intro s' tr' hinv' hpc' hos' hdev' hOutRef' hReq' hShm' ⟨extra, hTrEq, hExLen, hExAll⟩
  have hOutEq : s'.cpu.mem.readBytes (spBssAddr P.L P.L.outBaseBssOff) P.L.totalOutputBytes = surfacesToBytes outSurfs := by
    rw [P.totalOutputBytes_eq]
    exact memRefinesSpatialOutputs_eq_surfacesToBytes P.fullOut_pos.2.1 P.fullOut_pos.2.2
      P.outputs_c_sum P.outputs_dims hOutRef' W.outCanon W.outPop
  exact hcont s' tr' hinv' hpc'
    (hos'.trans (by rw [hs144]; exact hZ_os.trans (by rw [hsPreZ]; rfl)))
    (hdev'.trans (by rw [hs144]; exact hZ_dev.trans (by rw [hsPreZ])))
    hOutEq
    (fun off hoff => by rw [hReq' off hoff, h144_mem]; exact hZ_presBelow _ (by omega))
    (sp_shmUnchanged_trans hinv h144_inv
      (sp_shmUnchanged_trans hinv hZ_inv hZ_shm
        (sp_shmUnchanged_of_readBytes hZ_inv h144_inv fun _ _ => by rw [h144_mem])) hShm')
    ⟨extra, hTrEq, by rw [hExLen, P.tiles_size], hExAll⟩

end Vane.Proofs.Elf.SpatialServerExec
