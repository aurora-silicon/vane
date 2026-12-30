module

public import Vane.Proofs.Elf.SpatialServerInv
public import Vane.Proofs.Elf.Padding
public import Vane.Proofs.E2E.Surface
import Vane.Proofs.Elf.SpatialServerSurface
import Vane.Proofs.Elf.SpatialServerLeaf
import Vane.Proofs.Elf.SyscallRules
import Vane.Proofs.Elf.ServerStepComb
import Vane.Proofs.Elf.ServerInv
import all Vane.Proofs.Elf.SpatialServerLoader
import all Vane.Proofs.Elf.SpatialServerInv
import all Vane.UnifiedChain

public section

/-!
# Spatially Tiled `VaneServer` Execution Witness & Tile Extract (`Vane.Proofs.Elf.SpatialServerStep`)

Proves:
1. `SpatialFrameExecWitness`: per-frame semantic witness connecting `frame` to `outSurfs` across
   all spatial tiles (`vt.tiled.tiles.size` iterations of `tile_loop`).
2. `sp_tile_step_run` (`pcAt 144 → 144`, `ti → ti + 1`): zero `tileInBuf` (`fn_memzero8`),
   extract input window (`fn_rect_copy_u16` + `spatial_extract_tile_bytes`), execute ANE tile
   (`IOCTL_ANE_H16_EXEC` + `runProgramConcurrent_of_refines`), stitch cropped output window into
   `outBase` (`fn_rect_copy_u16` + `memRefinesSpatialOutputs_step`).
3. `sp_exec_frame_run` (`pcAt 139 → 187`): zeroes `outBase`, runs all `P.L.tileSteps.length`
   tiles, proves `outBase` equals `surfacesToBytes outSurfs` bit-for-bit, preserves `reqBuf` and
   `SHM_SLOT`, and appends exactly `P.L.tileSteps.length` `.aneExec` trace events.
-/

namespace Vane.Proofs.Elf.SpatialServerStep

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
open Vane.Proofs.E2E
open Vane.Proofs.Elf.Decode
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.Padding
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.SpatialServerDecode
open Vane.Proofs.Elf.SpatialServerPlan
open Vane.Proofs.Elf.SpatialServerLayout
open Vane.Proofs.Elf.SpatialServerLoader
open Vane.Proofs.Elf.SpatialServerLeaf
open Vane.Proofs.Elf.SpatialServerSurface
open Vane.Proofs.Elf.SpatialServerInv

-- ============================================================================
-- 1. `SpatialFrameExecWitness` & Pure Surface / Buffer Helpers
-- ============================================================================

/-- Per-frame concurrent execution witness for a spatially-tiled server ELF. -/
structure SpatialFrameExecWitness {chain vt buf srv} (P : SpatialServerPlan chain vt buf srv)
    (frame outSurfs : Array (Machine.Surface UInt16)) where
  frameSz : frame.size = 1
  inTen : Tensor UInt16 P.L.fullInD
  frame0Eq : frame[0]'(by omega) = surfaceOf P.L.fullInD inTen
  progFps : Fin P.L.numSlots → Array VerifiedTaskFootprint
  progOk : ∀ pi : Fin P.L.numSlots,
    let p := vt.tiled.programs[pi.val]'(P.programs_size.symm ▸ pi.isLt)
    ∃ summary,
      validateHwx p.compiled.hwx = .ok p.compiled.info ∧
      verifyHwxTasksWithFootprints p.compiled.hwx p.compiled.info true = .ok (summary, progFps pi)
  tileYHwx : Fin vt.tiled.tiles.size → Machine.Surface UInt16
  tileOk : ∀ ti : Fin vt.tiled.tiles.size,
    let t := vt.tiled.tiles[ti.val]'ti.isLt
    ∃ (hp : t.programIdx < P.L.numSlots),
      let p := vt.tiled.programs[t.programIdx]'(P.programs_size.symm ▸ hp)
      let tileIn := extractTileInputSurface P.L.fullInD (frame[0]'(by omega)) t.inY0 t.inX0 p.inH p.inW
      (tileYHwx ti).size = surfSpan { c := P.L.totalOutC, h := p.outH, w := p.outW } / 2 ∧
      ∀ microTr stEnd,
        ConcTrace (progFps ⟨t.programIdx, hp⟩) initConcState microTr stEnd →
        allDone (progFps ⟨t.programIdx, hp⟩).size stEnd →
        runProgramConcurrent p.compiled.hwx p.compiled.info #[tileIn] microTr = .ok #[tileYHwx ti]
  accAt : Fin (vt.tiled.tiles.size + 1) → Array (Machine.Surface UInt16)
  accInit : accAt ⟨0, Nat.zero_lt_succ _⟩ =
    Array.ofFn (n := P.fullDesc.outputs.size) fun oi =>
      Array.replicate (surfSpan (P.fullDesc.outputs[oi]'oi.isLt).dims / 2) none
  accStep : ∀ ti : Fin vt.tiled.tiles.size,
    let t := vt.tiled.tiles[ti.val]'ti.isLt
    ∃ (hp : t.programIdx < P.L.numSlots),
      let p := vt.tiled.programs[t.programIdx]'(P.programs_size.symm ▸ hp)
      let tileOuts := P.fullDesc.outputs.map fun o => { o with dims := { c := o.dims.c, h := p.outH, w := p.outW } }
      accAt ⟨ti.val + 1, Nat.succ_lt_succ ti.isLt⟩ =
        Array.ofFn (n := P.fullDesc.outputs.size) fun oi =>
          scatterTileOutput (P.fullDesc.outputs[oi]'oi.isLt).dims
            (tileOuts[oi.val]'(by simp [tileOuts])).dims (packedOutOffset tileOuts oi.val)
            t (tileYHwx ti) ((accAt ⟨ti.val, Nat.lt_succ_of_lt ti.isLt⟩).getD oi.val #[])
  accFinal : accAt ⟨vt.tiled.tiles.size, Nat.lt_succ_self _⟩ = outSurfs
  outSz : outSurfs.size = P.fullDesc.outputs.size
  outCanon : ∀ (oi : Fin P.fullDesc.outputs.size),
    SurfaceHasCanonicalPadding (P.fullDesc.outputs[oi]'oi.isLt).dims (outSurfs[oi.val]'(outSz.symm ▸ oi.isLt))
  outPop : ∀ (oi : Fin P.fullDesc.outputs.size)
    (ch : Fin (P.fullDesc.outputs[oi]'oi.isLt).dims.c)
    (y : Fin (P.fullDesc.outputs[oi]'oi.isLt).dims.h)
    (x : Fin (P.fullDesc.outputs[oi]'oi.isLt).dims.w),
    ∃ u, elem (P.fullDesc.outputs[oi]'oi.isLt).dims (outSurfs[oi.val]'(outSz.symm ▸ oi.isLt)) ch y x = some u

private theorem decodeBytesToSurface_surfaceToBytes (s : Machine.Surface UInt16) :
    decodeBytesToSurface (bytesToByteArray (surfaceToBytes s)) = roundTripSurface s := by
  have hba : bytesToByteArray (surfaceToBytes s) = bytesOfSurface s :=
    bytesToByteArray_byteArrayToBytes (bytesOfSurface s)
  rw [hba]
  apply Array.ext
  · simp [decodeBytesToSurface, bytesOfSurface_size, roundTripSurface_size]
  · intro i hi1 hi2
    have hi : i < s.size := by rw [roundTripSurface_size] at hi2; exact hi2
    rw [roundTripSurface_getElem s i hi]
    simp only [decodeBytesToSurface, Array.getElem_ofFn]
    have hlo : (bytesOfSurface s)[2 * i]'(by rw [bytesOfSurface_size]; omega) =
        ((s[i]'hi).getD 0x0000).toUInt8 := by
      unfold bytesOfSurface; change (Array.ofFn _)[2 * i]'(by simp; omega) = _
      rw [Array.getElem_ofFn]
      have hdiv : (2 * i) / 2 = i := Nat.mul_div_cancel_left i (by omega)
      have hmod : ((2 * i) % 2 == 0) = true := by simp [Nat.mul_mod_right]
      simp only [hdiv, hmod, ↓reduceIte]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
      cases s[i]'hi <;> rfl
    have hhi : (bytesOfSurface s)[2 * i + 1]'(by rw [bytesOfSurface_size]; omega) =
        (((s[i]'hi).getD 0x0000) >>> 8).toUInt8 := by
      unfold bytesOfSurface; change (Array.ofFn _)[2 * i + 1]'(by simp; omega) = _
      rw [Array.getElem_ofFn]
      have hdiv : (2 * i + 1) / 2 = i := by omega
      have hmod : ((2 * i + 1) % 2 == 0) = false := by
        have : (2 * i + 1) % 2 = 1 := by omega
        simp [this]
      simp only [hdiv, hmod, Bool.false_eq_true, ↓reduceIte]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
      cases s[i]'hi <;> rfl
    rw [hlo, hhi, u16_lo_hi_reconstruct]

private theorem extractTileInputSurface_roundTrip_surfaceOf (fullInD : TensorDims)
    (inTen : Tensor UInt16 fullInD) (inY0 inX0 pInH pInW : Nat) :
    extractTileInputSurface fullInD
      (decodeBytesToSurface (bytesToByteArray (surfaceToBytes (surfaceOf fullInD inTen))))
      inY0 inX0 pInH pInW =
    extractTileInputSurface fullInD (surfaceOf fullInD inTen) inY0 inX0 pInH pInW := by
  rw [decodeBytesToSurface_surfaceToBytes]
  unfold extractTileInputSurface; dsimp only
  congr 1; funext ch ty tx
  split
  · next h =>
    have hEl := elem_surfaceOf_e2e fullInD inTen ch ⟨inY0 + ty.val, h.1⟩ ⟨inX0 + tx.val, h.2⟩
    unfold elem at hEl ⊢
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?]
    rw [Array.getD_eq_getD_getElem?] at hEl
    let idx := surfOffset fullInD ch.val (inY0 + ty.val) (inX0 + tx.val) / 2
    have hlt : idx < (surfaceOf fullInD inTen).size :=
      Decidable.byContradiction fun hge => by
        have hEq : (surfaceOf fullInD inTen)[idx]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hge)
        rw [show surfOffset fullInD ch.val (inY0 + ty.val) (inX0 + tx.val) / 2 = idx from rfl, hEq] at hEl
        cases hEl
    change ((roundTripSurface (surfaceOf fullInD inTen))[idx]?.getD none).getD 0 =
           ((surfaceOf fullInD inTen)[idx]?.getD none).getD 0
    rw [Array.getElem?_eq_getElem (by rw [roundTripSurface_size]; exact hlt),
        Array.getElem?_eq_getElem hlt, Option.getD_some, Option.getD_some,
        roundTripSurface_getElem _ _ hlt]; rfl
  · rfl

theorem spExec_bss_userRangeOk {chain buf srv} (L : SpatialServerLayout chain buf srv)
    {off len : Nat} (hfit : off + len ≤ L.seg1MemSz) :
    userRangeOk (spBssAddr L off) len = true := by
  have hMax := L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hSeg1 : SEG0_VADDR + L.seg0Len ≤ L.seg1Vaddr := by rw [L.seg1Vaddr_eq]; exact alignUp_ge _ _
  have hSeg0 : SEG0_VADDR = 0x400000 := rfl
  unfold userRangeOk spBssAddr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp; omega

theorem spExec_rodata_userRangeOk {chain buf srv} (L : SpatialServerLayout chain buf srv)
    {off len : Nat} (hfit : off + len ≤ L.seg0Len) :
    userRangeOk (rodataAddr off) len = true := by
  have hMax := L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hSeg1 : SEG0_VADDR + L.seg0Len ≤ L.seg1Vaddr := by rw [L.seg1Vaddr_eq]; exact alignUp_ge _ _
  have hSeg0 : SEG0_VADDR = 0x400000 := rfl
  unfold userRangeOk rodataAddr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp; omega

theorem spRead8_write64_out {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    (m : Arm64.Memory) {wOff bOff : Nat} (v : BitVec 64)
    (hw : wOff + 8 ≤ P.L.seg1MemSz) (hb : bOff < P.L.seg1MemSz)
    (hdisj : bOff < wOff ∨ wOff + 8 ≤ bOff) :
    (m.write64 (spBssAddr P.L wOff) v).read8 (spBssAddr P.L bOff) = m.read8 (spBssAddr P.L bOff) := by
  have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  exact read8_write64_ne m v fun j hj => by
    rw [spBssAddr_add]; exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)

theorem spExec_buffers_ok {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {m : Arm64.Memory} (hmem : SpatialMemOk P ctx m)
    {pIdx : Nat} (hp : pIdx < P.L.numSlots)
    {tileInSurf yTile : Machine.Surface UInt16}
    (hInMem : m.readBytes (spBssAddr P.L P.L.tileInBufBssOff) (P.L.progSpecs[pIdx]'(P.L.progSpecs_len ▸ hp)).tileInBytes =
      surfaceToBytes tileInSurf)
    (hOutLen : (surfaceToBytes yTile).length = (P.L.progSpecs[pIdx]'(P.L.progSpecs_len ▸ hp)).tileOutBytes) :
    let vh := chain.stageHwx[pIdx]'(P.L.numSlots_eq ▸ hp)
    let bufs := readH16Buffers m (rodataAddr (P.L.progBufTablesOff + 32 * pIdx)) vh.info.surfaces.size
    let pairs := vh.info.surfaces.toList.zip bufs
    checkExecBuffers m pairs = .ok ∧
    readExecInputSurfaces m pairs = .ok [roundTripSurface tileInSurf] ∧
    writeExecOutputSurfaces m pairs [yTile] =
      some (m.writeBytes (spBssAddr P.L P.L.tileOutBufBssOff) (surfaceToBytes yTile)) := by
  intro vh bufs pairs
  have hB := spBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  rcases P.prog_valid pIdx hp with
    ⟨⟨_, _, _, _, _, _, _, hSurfSz2, _, _, _, _, _, _, _, _, _, _, hInPos, hInMod, hInMax,
      hOutPos, hOutMod, hOutMax, s0, s1, hs0, hs1, hDirs⟩, hInLe, hOutLe⟩
  have hSurfList : vh.info.surfaces.toList = [s0, s1] := by
    have hlen : vh.info.surfaces.toList.length = 2 := by rw [Array.length_toList]; exact hSurfSz2
    match hl : vh.info.surfaces.toList with
    | [a, b] =>
      have ha : vh.info.surfaces[0]? = some a := by rw [Array.getElem?_eq_getElem (by dsimp only [vh]; omega), ← Array.getElem_toList]; simp [hl]
      have hb : vh.info.surfaces[1]? = some b := by rw [Array.getElem?_eq_getElem (by dsimp only [vh]; omega), ← Array.getElem_toList]; simp [hl]
      rw [hs0] at ha; rw [hs1] at hb; cases ha; cases hb; rfl
    | [] | [_] | _ :: _ :: _ :: _ => simp [hl] at hlen
  let sp := P.L.progSpecs[pIdx]'(P.L.progSpecs_len ▸ hp)
  have hInLe' : sp.tileInBytes ≤ P.L.maxTileInBytes := hInLe
  have hOutLe' : sp.tileOutBytes ≤ P.L.maxTileOutBytes := hOutLe
  have hBufsEq : bufs = if sp.inputFirst then
      [{ ptr := spBssAddr P.L P.L.tileInBufBssOff, size := BitVec.ofNat 64 sp.tileInBytes },
       { ptr := spBssAddr P.L P.L.tileOutBufBssOff, size := BitVec.ofNat 64 sp.tileOutBytes }]
    else
      [{ ptr := spBssAddr P.L P.L.tileOutBufBssOff, size := BitVec.ofNat 64 sp.tileOutBytes },
       { ptr := spBssAddr P.L P.L.tileInBufBssOff, size := BitVec.ofNat 64 sp.tileInBytes }] := by
    dsimp only [bufs]; rw [show vh.info.surfaces.size = 2 from hSurfSz2]
    exact (spProgBufTable_read hmem hp).1
  have hInToNat : (BitVec.ofNat 64 sp.tileInBytes).toNat = sp.tileInBytes := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hOutToNat : (BitVec.ofNat 64 sp.tileOutBytes).toNat = sp.tileOutBytes := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hInRng : userRangeOk (spBssAddr P.L P.L.tileInBufBssOff) sp.tileInBytes = true :=
    spExec_bss_userRangeOk P.L (by omega)
  have hOutRng : userRangeOk (spBssAddr P.L P.L.tileOutBufBssOff) sp.tileOutBytes = true :=
    spExec_bss_userRangeOk P.L (by omega)
  have hInRd : m.canRead (spBssAddr P.L P.L.tileInBufBssOff) sp.tileInBytes = true := hmem.canRead_bss (by omega)
  have hOutWr : m.canWrite (spBssAddr P.L P.L.tileOutBufBssOff) sp.tileOutBytes = true := hmem.canWrite_bss (by omega)
  have hSurfOfBytes : surfaceOfBytes (α := UInt16) (bytesToByteArray (surfaceToBytes tileInSurf)) =
      .ok (roundTripSurface tileInSurf) :=
    bytesToSurface_surfaceToBytes tileInSurf
  have hLenEq : (byteArrayToBytes (bytesOfSurface yTile)).length = sp.tileOutBytes := hOutLen
  rcases hDirs with ⟨hIf, hd0, hd1, hs0s, hs1s⟩ | ⟨hIf, hd0, hd1, hs0s, hs1s⟩
  · have hPairs : pairs = [(s0, { ptr := spBssAddr P.L P.L.tileInBufBssOff, size := BitVec.ofNat 64 sp.tileInBytes }),
                           (s1, { ptr := spBssAddr P.L P.L.tileOutBufBssOff, size := BitVec.ofNat 64 sp.tileOutBytes })] := by
      dsimp only [pairs]; rw [hSurfList, hBufsEq, hIf]; rfl
    rw [hPairs]; refine ⟨?_, ?_, ?_⟩
    · unfold checkExecBuffers; dsimp only []
      rw [hInToNat, hs0s, show (sp.tileInBytes != sp.tileInBytes) = false by simp, hInRng, hd0, hInRd]
      dsimp only [checkExecBuffers]
      rw [hOutToNat, hs1s, show (sp.tileOutBytes != sp.tileOutBytes) = false by simp, hOutRng, hd1, hOutWr]
      rfl
    · unfold readExecInputSurfaces; rw [hd0]; dsimp only []
      rw [hInToNat, hInMem, hSurfOfBytes]
      dsimp only [readExecInputSurfaces]; rw [hd1]; rfl
    · unfold writeExecOutputSurfaces; rw [hd0]; dsimp only [writeExecOutputSurfaces]
      rw [hd1]; dsimp only []; rw [hOutToNat, hLenEq]; simp [surfaceToBytes]
  · have hPairs : pairs = [(s0, { ptr := spBssAddr P.L P.L.tileOutBufBssOff, size := BitVec.ofNat 64 sp.tileOutBytes }),
                           (s1, { ptr := spBssAddr P.L P.L.tileInBufBssOff, size := BitVec.ofNat 64 sp.tileInBytes })] := by
      dsimp only [pairs]; rw [hSurfList, hBufsEq, hIf]; rfl
    rw [hPairs]; refine ⟨?_, ?_, ?_⟩
    · unfold checkExecBuffers; dsimp only []
      rw [hOutToNat, hs0s, show (sp.tileOutBytes != sp.tileOutBytes) = false by simp, hOutRng, hd0, hOutWr]
      dsimp only [checkExecBuffers]
      rw [hInToNat, hs1s, show (sp.tileInBytes != sp.tileInBytes) = false by simp, hInRng, hd1, hInRd]
      rfl
    · unfold readExecInputSurfaces; rw [hd0]; dsimp only [readExecInputSurfaces]
      rw [hd1]; dsimp only []; rw [hInToNat, hInMem, hSurfOfBytes]; rfl
    · unfold writeExecOutputSurfaces; rw [hd0]; dsimp only []; rw [hOutToNat, hLenEq]
      simp only [beq_self_eq_true, ↓reduceIte]; dsimp only [writeExecOutputSurfaces]
      rw [hd1]; rfl

-- ============================================================================
-- 2. Single Tile Step (`tile_loop`, `pcAt 144 → 144`, `ti → ti + 1`)
-- ============================================================================

theorem sp_tile_step_extract {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    {frame outSurfs : Array (Machine.Surface UInt16)}
    (W : SpatialFrameExecWitness P frame outSurfs)
    {done : VaneState → List VaneEffect → Prop} {shmBase : BitVec 64}
    {ti : Nat} (hti : ti < vt.tiled.tiles.size)
    {s : VaneState} {tr : List VaneEffect}
    (hinv : SpatialExecInv P ctx s P.L.numSlots shmBase)
    (hpc : s.cpu.pc = pcAt 144)
    (hx26 : s.cpu.readReg64 Reg.x26 = BitVec.ofNat 64 ti)
    (hx27 : s.cpu.readReg64 Reg.x27 = rodataAddr (P.L.tileTableOff + 112 * ti))
    (hInMem : s.cpu.mem.readBytes (spBssAddr P.L P.L.inBaseBssOff) P.L.totalInputBytes =
      surfaceToBytes (frame[0]'(by rw [W.frameSz]; omega)))
    (hcont : ∀ s159,
      let t := vt.tiled.tiles[ti]'hti
      ∀ (hp : t.programIdx < P.L.numSlots),
        let p := vt.tiled.programs[t.programIdx]'(P.programs_size.symm ▸ hp)
        let tileIn := extractTileInputSurface P.L.fullInD (frame[0]'(by rw [W.frameSz]; omega)) t.inY0 t.inX0 p.inH p.inW
        SpatialExecInv P ctx s159 P.L.numSlots shmBase →
        s159.cpu.pc = pcAt 159 →
        s159.cpu.os = s.cpu.os → s159.dev = s.dev →
        s159.cpu.readReg64 Reg.x26 = BitVec.ofNat 64 ti →
        s159.cpu.readReg64 Reg.x27 = rodataAddr (P.L.tileTableOff + 112 * ti) →
        s159.cpu.mem.readBytes (spBssAddr P.L P.L.tileInBufBssOff) (P.L.progSpecs[t.programIdx]'(P.L.progSpecs_len ▸ hp)).tileInBytes =
          surfaceToBytes tileIn →
        (∀ off < P.L.tileInBufBssOff, s159.cpu.mem.read8 (spBssAddr P.L off) = s.cpu.mem.read8 (spBssAddr P.L off)) →
        shmUnchanged s s159 →
        VaneServerStepReachesTrace target done s159 tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hB := spBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have htiS : ti < P.L.tileSteps.length := P.tiles_size ▸ hti
  have hTilesLt64 : P.L.tileSteps.length < 2 ^ 64 := by
    have hElfLen : srv.elfBytes.length = P.L.seg0Len := by rw [P.L.elfBytes_eq, baBytes_length, P.L.buf_size]
    have hLast := P.L.tileTable_at (P.L.tileSteps.length - 1) (by have := P.L.tileSteps_pos; omega)
    have hSeg1 : SEG0_VADDR + P.L.seg0Len ≤ P.L.seg1Vaddr := by rw [P.L.seg1Vaddr_eq]; exact alignUp_ge _ _
    have hL112 := tileStepEntryBytes_length P.L.progBufTablesOff P.L.seg1Vaddr (P.L.tileSteps[P.L.tileSteps.length - 1]'(by have := P.L.tileSteps_pos; omega))
    have := hLast.1; rw [hElfLen, hL112] at this; omega
  rcases P.tile_valid ti hti with ⟨hp', hY0, hX0, _, _, _, _, hStEq⟩
  have hp : (vt.tiled.tiles[ti]'hti).programIdx < P.L.numSlots := P.programs_size ▸ hp'
  let t := vt.tiled.tiles[ti]'hti
  let p := vt.tiled.programs[t.programIdx]'hp'
  let sp := P.L.progSpecs[t.programIdx]'(P.L.progSpecs_len ▸ hp)
  let tileInD : TensorDims := { c := P.L.fullInD.c, h := p.inH, w := p.inW }
  rcases P.prog_valid t.programIdx hp with
    ⟨⟨_, _, _, hPInH, hPInW, _, _, _, _, _, _, _, _, _, _, _, hSpInEq, _, hSpInPos, hSpInMod, _, _, _, _, _⟩, hSpInLe, _⟩
  have hSpInMod' : sp.tileInBytes % 64 = 0 := hSpInMod
  have hSpInLe' : sp.tileInBytes ≤ P.L.maxTileInBytes := hSpInLe
  have hSpInEq' : sp.tileInBytes = surfSpan tileInD := hSpInEq
  have hTileInBytesEq : (P.L.tileSteps[ti]'htiS).tileInBytes = sp.tileInBytes := by rw [hStEq, hSpInEq]
  refine sp_cmpReg 144 .x26 .x25 hinv.running hpc hinv.memOk.codeLoaded ?_
  refine sp_bCond_false 145 .CS 0xa8#64 hinv.running rfl hinv.memOk.codeLoaded
    (by simpa [hx26, hinv.x25_eq] using conditionHolds_cs_false htiS hTilesLt64) ?_
  have hcfg9 := spCfg_read64_at hinv.memOk 9 (P.L.seg1Vaddr + P.L.tileInBufBssOff)
  have hT2 := spTileTable_read64 hinv.memOk htiS 2 (by decide)
  refine sp_ldr64 146 .x0 .x19 0x48#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 9)) (spBssAddr P.L P.L.tileInBufBssOff)
    hinv.running rfl hinv.memOk.codeLoaded (by simp [hinv.x19_eq]; unfold CFG_VADDR; decide) hcfg9.2 hcfg9.1 ?_
  refine sp_ldr64 147 .x1 .x27 0x10#64 (rodataAddr (P.L.tileTableOff + 112 * ti + 8 * 2)) (BitVec.ofNat 64 sp.tileInBytes)
    hinv.running rfl hinv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hx27, rodataAddr_add])
    hT2.2 (by simpa [hTileInBytesEq] using hT2.1) ?_
  refine sp_bl 148 257 0x1b4#64 hinv.running rfl hinv.memOk.codeLoaded ?_
  apply srv_with_state; intro sPreZ hsPreZ
  have hPreZ_mem : sPreZ.cpu.mem = s.cpu.mem := by rw [hsPreZ]; rfl
  let q := sp.tileInBytes / 8
  have hqEq : 8 * q = sp.tileInBytes := by omega
  refine sp_memzero8_spec q (dst := spBssAddr P.L P.L.tileInBufBssOff) (retPc := pcAt 149) (by omega)
    (by rw [hsPreZ]; exact hinv.running) (by rw [hsPreZ]; rfl) (hPreZ_mem ▸ hinv.memOk.codeLoaded)
    (by rw [hsPreZ]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreZ, hqEq]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreZ]; simp [readReg64_writeReg64_gpr])
    (by rw [hPreZ_mem, hqEq]; exact hinv.memOk.canWrite_bss (by omega)) ?_
  intro sZ hZ_run hZ_pc hZ_fr hZ_zero hZ_oth hZ_os hZ_dev hZ_reg
  have hZ_inv : SpatialExecInv P ctx sZ P.L.numSlots shmBase :=
    spatialExecInv_of_mem_change hinv hZ_run
      (hinv.memOk.of_perm_meta_frozen (hPreZ_mem ▸ hZ_fr.1)
        (fun a => (hZ_fr.2.1 a).trans (by rw [hPreZ_mem])) (fun a ha => hZ_fr.2.2 a (by rw [hPreZ_mem]; exact ha)))
      (hinv.shmMapped.of_perm_meta
        (fun a => (hZ_fr.2.1 a).trans (by rw [hPreZ_mem])) (fun a ha => hZ_fr.2.2 a (by rw [hPreZ_mem]; exact ha)))
      (fun k hk => by
        rw [← hinv.slotFdsMem k hk]; apply read64_eq_of_read8; intro b hb
        rw [spBssAddr_add, hZ_oth _ (fun j hj => by rw [spBssAddr_add]; exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)), hPreZ_mem])
      (hZ_os.trans (by rw [hsPreZ]; rfl)) (hZ_dev.trans (by rw [hsPreZ]))
      (fun r hr => (hZ_reg r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hsPreZ, readReg64_writeReg64_gpr]))
  have hZ_x26 : sZ.cpu.readReg64 Reg.x26 = BitVec.ofNat 64 ti :=
    (hZ_reg 26#5 (by decide) (by decide)).trans (by rw [hsPreZ]; simp [readReg64_writeReg64_gpr, hx26])
  have hZ_x27 : sZ.cpu.readReg64 Reg.x27 = rodataAddr (P.L.tileTableOff + 112 * ti) :=
    (hZ_reg 27#5 (by decide) (by decide)).trans (by rw [hsPreZ]; simp [readReg64_writeReg64_gpr, hx27])
  have hZ_presBelow : ∀ off < P.L.tileInBufBssOff, sZ.cpu.mem.read8 (spBssAddr P.L off) = s.cpu.mem.read8 (spBssAddr P.L off) :=
    fun off hoff => by
      rw [hZ_oth _ (fun j hj => by rw [spBssAddr_add]; exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)), hPreZ_mem]
  have hZ_shm : shmUnchanged s sZ := sp_shmUnchanged_of_readBytes hinv hZ_inv fun k hk => by
    rw [hZ_oth _ (fun j hj => by rw [spBssAddr_add]; exact sp_shm_bss_addr_ne hinv.shmMapped hk (by omega)), hPreZ_mem]
  -- 149..158: Extract input window via `fn_rect_copy_u16`
  have hcfg9z := spCfg_read64_at hZ_inv.memOk 9 (P.L.seg1Vaddr + P.L.tileInBufBssOff)
  have hcfg10z := spCfg_read64_at hZ_inv.memOk 10 P.L.fullInD.c
  have hcfg19z := spCfg_read64_at hZ_inv.memOk 19 (surfPlane P.L.fullInD)
  have hcfg20z := spCfg_read64_at hZ_inv.memOk 20 (surfRow P.L.fullInD)
  have hT3 := spTileTable_read64 hZ_inv.memOk htiS 3 (by decide)
  have hT4 := spTileTable_read64 hZ_inv.memOk htiS 4 (by decide)
  have hT5 := spTileTable_read64 hZ_inv.memOk htiS 5 (by decide)
  have hT6 := spTileTable_read64 hZ_inv.memOk htiS 6 (by decide)
  have hT7 := spTileTable_read64 hZ_inv.memOk htiS 7 (by decide)
  let validH := Nat.min p.inH (P.L.fullInD.h - t.inY0)
  let validW := Nat.min p.inW (P.L.fullInD.w - t.inX0)
  let inSrcOff := P.L.inBaseBssOff + t.inY0 * surfRow P.L.fullInD + 2 * t.inX0
  refine sp_ldr64 149 .x0 .x19 0x48#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 9)) (spBssAddr P.L P.L.tileInBufBssOff)
    hZ_inv.running hZ_pc hZ_inv.memOk.codeLoaded (by rw [hZ_inv.x19_eq]; unfold CFG_VADDR; decide) hcfg9z.2 hcfg9z.1 ?_
  refine sp_ldr64 150 .x1 .x27 0x18#64 (rodataAddr (P.L.tileTableOff + 112 * ti + 8 * 3)) (spBssAddr P.L inSrcOff)
    hZ_inv.running rfl hZ_inv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hZ_x27, rodataAddr_add])
    hT3.2 (by simpa [hStEq, spBssAddr, inSrcOff] using hT3.1) ?_
  refine sp_ldr64 151 .x2 .x19 0x50#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 10)) (BitVec.ofNat 64 P.L.fullInD.c)
    hZ_inv.running rfl hZ_inv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hZ_inv.x19_eq]; unfold CFG_VADDR; decide) hcfg10z.2 hcfg10z.1 ?_
  refine sp_ldr64 152 .x3 .x27 0x20#64 (rodataAddr (P.L.tileTableOff + 112 * ti + 8 * 4)) (BitVec.ofNat 64 validH)
    hZ_inv.running rfl hZ_inv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hZ_x27, rodataAddr_add])
    hT4.2 (by simpa [hStEq, validH] using hT4.1) ?_
  refine sp_ldr64 153 .x4 .x27 0x28#64 (rodataAddr (P.L.tileTableOff + 112 * ti + 8 * 5)) (BitVec.ofNat 64 (2 * validW))
    hZ_inv.running rfl hZ_inv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hZ_x27, rodataAddr_add])
    hT5.2 (by simpa [hStEq, validW] using hT5.1) ?_
  refine sp_ldr64 154 .x5 .x27 0x30#64 (rodataAddr (P.L.tileTableOff + 112 * ti + 8 * 6)) (BitVec.ofNat 64 (surfPlane tileInD))
    hZ_inv.running rfl hZ_inv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hZ_x27, rodataAddr_add])
    hT6.2 (by simpa [hStEq, tileInD] using hT6.1) ?_
  refine sp_ldr64 155 .x6 .x27 0x38#64 (rodataAddr (P.L.tileTableOff + 112 * ti + 8 * 7)) (BitVec.ofNat 64 (surfRow tileInD))
    hZ_inv.running rfl hZ_inv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hZ_x27, rodataAddr_add])
    hT7.2 (by simpa [hStEq, tileInD] using hT7.1) ?_
  refine sp_ldr64 156 .x7 .x19 0x98#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 19)) (BitVec.ofNat 64 (surfPlane P.L.fullInD))
    hZ_inv.running rfl hZ_inv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hZ_inv.x19_eq]; unfold CFG_VADDR; decide) hcfg19z.2 hcfg19z.1 ?_
  refine sp_ldr64 157 .x8 .x19 0xa0#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 20)) (BitVec.ofNat 64 (surfRow P.L.fullInD))
    hZ_inv.running rfl hZ_inv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hZ_inv.x19_eq]; unfold CFG_VADDR; decide) hcfg20z.2 hcfg20z.1 ?_
  refine sp_bl 158 271 0x1c4#64 hZ_inv.running rfl hZ_inv.memOk.codeLoaded ?_
  apply srv_with_state; intro sPreR hsPreR
  have hPreR_mem : sPreR.cpu.mem = sZ.cpu.mem := by rw [hsPreR]; rfl
  have hFullSpanEq : P.L.totalInputBytes = surfSpan P.L.fullInD := P.totalInputBytes_eq
  have hTileSpanEq : sp.tileInBytes = surfSpan tileInD := hSpInEq
  have hTileRowGe : 2 * validW ≤ surfRow tileInD :=
    Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.min_le_left _ _)) (surfRow_ge_two_w tileInD)
  have hFullRowGe : 2 * validW ≤ surfRow P.L.fullInD :=
    Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le _ _))) (surfRow_ge_two_w P.L.fullInD)
  have hFullRowGeX : 2 * t.inX0 + 2 * validW ≤ surfRow P.L.fullInD := by
    have h1 := surfRow_ge_two_w P.L.fullInD
    have h2 : validW ≤ P.L.fullInD.w - t.inX0 := Nat.min_le_right _ _
    have hX0' : t.inX0 ≤ P.L.fullInD.w := hX0
    omega
  have hTilePlaneGe : validH * surfRow tileInD ≤ surfPlane tileInD :=
    Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
  have hFullPlaneGe : validH * surfRow P.L.fullInD ≤ surfPlane P.L.fullInD :=
    Nat.mul_le_mul_right _ (Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le _ _))
  have hDstBound : ∀ c < P.L.fullInD.c, ∀ r < validH,
      c * surfPlane tileInD + r * surfRow tileInD + 2 * validW ≤ surfSpan tileInD := fun c hc r hr => by
    have h1 : (r + 1) * surfRow tileInD ≤ surfPlane tileInD :=
      Nat.mul_le_mul_right _ (Nat.le_trans (Nat.succ_le_of_lt hr) (Nat.min_le_left _ _))
    have h2 : (c + 1) * surfPlane tileInD ≤ P.L.fullInD.c * surfPlane tileInD := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1 h2
    have hsp : surfSpan tileInD = P.L.fullInD.c * surfPlane tileInD := rfl
    omega
  have hSrcBound : ∀ c < P.L.fullInD.c, ∀ r < validH,
      t.inY0 * surfRow P.L.fullInD + 2 * t.inX0 + (c * surfPlane P.L.fullInD + r * surfRow P.L.fullInD) + 2 * validW ≤
        surfSpan P.L.fullInD := fun c hc r hr => by
    have hminR : validH ≤ P.L.fullInD.h - t.inY0 := Nat.min_le_right _ _
    have h1 : (t.inY0 + r + 1) * surfRow P.L.fullInD ≤ surfPlane P.L.fullInD := Nat.mul_le_mul_right _ (by omega)
    have h2 : (c + 1) * surfPlane P.L.fullInD ≤ P.L.fullInD.c * surfPlane P.L.fullInD := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul] at h1; rw [Nat.add_mul, Nat.one_mul] at h2
    unfold surfSpan; omega
  have hInPos := P.fullIn_pos
  have hFullPlanePos : 0 < surfPlane P.L.fullInD := surfPlane_pos_of_pos hInPos.2.1 hInPos.2.2
  have hCLeSpan : P.L.fullInD.c ≤ surfSpan P.L.fullInD := Nat.le_mul_of_pos_right _ hFullPlanePos
  have hHLeSpan : P.L.fullInD.h ≤ surfSpan P.L.fullInD := by
    have h1 : P.L.fullInD.h ≤ surfPlane P.L.fullInD := Nat.le_mul_of_pos_right _ (surfRow_pos_of_w_pos hInPos.2.2)
    exact Nat.le_trans h1 (Nat.le_mul_of_pos_left _ hInPos.1)
  refine sp_rect_copy_u16_spec P.L.fullInD.c (dst := spBssAddr P.L P.L.tileInBufBssOff)
    (src := spBssAddr P.L inSrcOff) (retPc := pcAt 159)
    (rows := validH) (cols := validW) (dstPlane := surfPlane tileInD) (dstRow := surfRow tileInD)
    (srcPlane := surfPlane P.L.fullInD) (srcRow := surfRow P.L.fullInD)
    (by omega) (by have hvh : validH ≤ P.L.fullInD.h - t.inY0 := Nat.min_le_right _ _; omega)
    hTileRowGe hTilePlaneGe (by change surfSpan tileInD < 2 ^ 64; omega)
    hFullRowGe hFullPlaneGe (by change surfSpan P.L.fullInD < 2 ^ 64; omega)
    (fun p1 hp1 r1 hr1 b1 hb1 p2 hp2 r2 hr2 b2 hb2 => by
      have hd := hDstBound p1 hp1 r1 hr1; have hs := hSrcBound p2 hp2 r2 hr2
      rw [spBssAddr_add, spBssAddr_add]
      exact bss_addr_ne_of_disjoint (by dsimp only [inSrcOff]; omega) (by omega) (by dsimp only [inSrcOff]; omega))
    (by rw [hsPreR]; exact hZ_inv.running) (by rw [hsPreR]; rfl) (hPreR_mem ▸ hZ_inv.memOk.codeLoaded)
    (by rw [hsPreR]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreR]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreR]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreR]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreR]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreR]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreR]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreR]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreR]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreR]; simp [readReg64_writeReg64_gpr])
    (fun c hc r hr => by rw [hPreR_mem, spBssAddr_add]; have := hDstBound c hc r hr; exact hZ_inv.memOk.canWrite_bss (by omega))
    (fun c hc r hr => by rw [hPreR_mem, spBssAddr_add]; have := hSrcBound c hc r hr; exact hZ_inv.memOk.canRead_bss (by dsimp only [inSrcOff]; omega)) ?_
  intro s159 h159_run h159_pc h159_fr h159_cop h159_oth h159_os h159_dev h159_reg
  have h159_presBelow : ∀ off < P.L.tileInBufBssOff, s159.cpu.mem.read8 (spBssAddr P.L off) = s.cpu.mem.read8 (spBssAddr P.L off) :=
    fun off hoff => by
      rw [h159_oth _ (fun c hc r hr b hb => by
            have := hDstBound c hc r hr; rw [spBssAddr_add]; exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)),
          hPreR_mem, hZ_presBelow off hoff]
  have h159_inv : SpatialExecInv P ctx s159 P.L.numSlots shmBase :=
    spatialExecInv_of_mem_change hZ_inv h159_run
      (hZ_inv.memOk.of_perm_meta_frozen (hPreR_mem ▸ h159_fr.1)
        (fun a => (h159_fr.2.1 a).trans (by rw [hPreR_mem])) (fun a ha => h159_fr.2.2 a (by rw [hPreR_mem]; exact ha)))
      (hZ_inv.shmMapped.of_perm_meta
        (fun a => (h159_fr.2.1 a).trans (by rw [hPreR_mem])) (fun a ha => h159_fr.2.2 a (by rw [hPreR_mem]; exact ha)))
      (fun k hk => by
        rw [← hinv.slotFdsMem k hk]; apply read64_eq_of_read8; intro b hb
        rw [spBssAddr_add]; exact h159_presBelow _ (by omega))
      (h159_os.trans (by rw [hsPreR]; rfl)) (h159_dev.trans (by rw [hsPreR]))
      (fun r hr => (h159_reg r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hsPreR, readReg64_writeReg64_gpr]))
  have h159_shm : shmUnchanged s s159 :=
    sp_shmUnchanged_trans hinv hZ_inv hZ_shm
      (sp_shmUnchanged_of_readBytes hZ_inv h159_inv fun k hk => by
        rw [h159_oth _ (fun c hc r hr b hb => by
              have := hDstBound c hc r hr; rw [spBssAddr_add]; exact sp_shm_bss_addr_ne hZ_inv.shmMapped hk (by omega)), hPreR_mem])
  have hZ_inMem : sZ.cpu.mem.readBytes (spBssAddr P.L P.L.inBaseBssOff) (surfSpan P.L.fullInD) =
      surfaceToBytes (frame[0]'(by rw [W.frameSz]; omega)) := by
    rw [← hFullSpanEq, ← hInMem]; apply readBytes_eq_of_read8; intro k hk
    rw [spBssAddr_add]; exact hZ_presBelow _ (by omega)
  have hTileInBytes : s159.cpu.mem.readBytes (spBssAddr P.L P.L.tileInBufBssOff) sp.tileInBytes =
      surfaceToBytes (extractTileInputSurface P.L.fullInD (frame[0]'(by rw [W.frameSz]; omega)) t.inY0 t.inX0 p.inH p.inW) := by
    rw [hTileSpanEq]
    have hqEq2 : 8 * q = surfSpan tileInD := hqEq.trans hTileSpanEq
    have hExt := spatial_extract_tile_bytes (m0 := sZ.cpu.mem) (m1 := s159.cpu.mem)
      (inBase := spBssAddr P.L P.L.inBaseBssOff) (tileInBuf := spBssAddr P.L P.L.tileInBufBssOff)
      (fullInD := P.L.fullInD) (inY0 := t.inY0) (inX0 := t.inX0) (pInH := p.inH) (pInW := p.inW)
      (inBytes := surfaceToBytes (frame[0]'(by rw [W.frameSz]; omega)))
      hPInH hPInW hY0 hX0 (by change surfSpan tileInD < 2 ^ 64; omega)
      (by rw [← hZ_inMem, readBytes_len]) hZ_inMem
      (fun a hNot ⟨j, hj, ha⟩ => by
        rw [h159_oth a hNot, hPreR_mem, ha]; exact hZ_zero j (hqEq2.symm ▸ hj))
      (fun c hc r hr b hb => by
        have hcp := h159_cop c hc r hr b hb
        rw [hPreR_mem] at hcp; rw [hcp]; congr 1
        dsimp only [inSrcOff]; rw [spBssAddr_add, spBssAddr_add, spBssAddr_add]; congr 1; omega)
    dsimp only at hExt; rw [hExt, W.frame0Eq, extractTileInputSurface_roundTrip_surfaceOf]
  exact hcont s159 hp h159_inv h159_pc (h159_os.trans (by rw [hsPreR]; exact hZ_os.trans (by rw [hsPreZ]; rfl)))
    (h159_dev.trans (by rw [hsPreR]; exact hZ_dev.trans (by rw [hsPreZ])))
    ((h159_reg 26#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (by rw [hsPreR]; simp [readReg64_writeReg64_gpr, hZ_x26]))
    ((h159_reg 27#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (by rw [hsPreR]; simp [readReg64_writeReg64_gpr, hZ_x27]))
    hTileInBytes h159_presBelow h159_shm


end Vane.Proofs.Elf.SpatialServerStep
