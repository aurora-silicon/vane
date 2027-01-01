module

public import Vane.Elf.SpatialServerEmit
public import Vane.Proofs.Elf.Core.BlockStepper
import Vane.Proofs.Elf.ServerStepComb
import Vane.Proofs.Elf.Llm.StepRules
import Vane.Proofs.Elf.Core.StepComb
import all Vane.Elf.SpatialServerEmit
import all Vane.Proofs.Elf.Core.Decode
import all Vane.Proofs.Elf.Core.Plan

public section

/-!
# Spatially Tiled `VaneServer` Assembly Decode & CPU Step Combinators (`Vane.Proofs.Elf.SpatialServerDecode`)

Proves:
1. Chunked kernel-verified assembly and O(1)-depth lookup (`spatialServerStartInstrs`,
   `assemble_spatialServerStartAsmItems`, `spatialServerStartInstrAt`,
   `spatialServerStartInstrs_getElem_eq_at`) for all 295 instructions (`1180` bytes) of
   `Vane.Elf.spatialServerStartAsmItems`.
2. Self-contained `SpCodeLoaded` memory predicate with automatic `KeepsFrozen` / write preservation.
3. Linear-size `pcAt`-indexed CPU stepping combinators (`sp_movz` .. `sp_cbz_false`) over
   `vaneServerMachine target`, including `sp_bl`, `sp_ret`, `sp_ldrh`, `sp_strh`.
-/

namespace Vane.Proofs.Elf.SpatialServerDecode

open AsmCore
open Arm64
open Vane.Elf
open Vane.Elf.AArch64
open Vane.Spec
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Proofs.Elf.Decode
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.Core.StepComb
open Vane.Proofs.Elf.Core.LeafMem
open Vane.Proofs.Elf.Core.CodeTree
open Vane.Proofs.Elf.Core.BlockStepper

-- ============================================================================
-- 1. Label Table & Chunked Concrete Assembly of `spatialServerStartAsmItems`
-- ============================================================================

/-- Exact instruction count of `spatialServerStartAsmItems` (`295` instructions = `1180` bytes). -/
def SP_START_INSTR_COUNT : Nat := 295

private def spatialStartLabelsTable : List (String × Nat) :=
  [ ("fn_rect_done", 294), ("fn_rect_next_plane", 290), ("fn_rect_next_row", 286),
    ("fn_rect_col_loop", 279), ("fn_rect_row_loop", 275), ("fn_rect_copy_u16", 271),
    ("fn_memcpy8_done", 270), ("fn_memcpy8", 263), ("fn_memzero8_done", 262),
    ("fn_memzero8", 257), ("do_exit", 254), ("close_loop", 246), ("close_fds_start", 245),
    ("cleanup_and_exit", 240), ("shutdown_err_3", 239), ("shutdown_trunc", 237),
    ("shutdown_eof", 235), ("write_resp_loop", 222), ("send_resp_20", 219),
    ("build_err_resp", 212), ("err_bad_tag", 211), ("err_bad_slot", 209),
    ("err_fp16_nenorm", 207), ("err_fp16_nan", 205), ("out_slot_ready", 193),
    ("tiles_done", 187), ("tile_loop", 144), ("spatial_exec_start", 139),
    ("checks_done", 135), ("check_nenorm_loop", 125), ("check_nenorm_start", 118),
    ("check_nan_loop", 110), ("in_ptr_ready", 104), ("payload_read_done", 97),
    ("read_payload_loop", 84), ("hdr_read_done", 78), ("hdr_eof", 76),
    ("read_hdr_loop", 61), ("req_loop", 56), ("mmap_shm", 45), ("load_loop", 9) ]

private def spatialStartChunk (k : Nat) : List AsmItem :=
  if k < 8 then (spatialServerStartAsmItems.drop (40 * k)).take 40
  else spatialServerStartAsmItems.drop 320

private theorem spatialStartChunk_counts :
    countAsmOps (spatialStartChunk 0) = 39 ∧ countAsmOps (spatialStartChunk 1) = 37 ∧
    countAsmOps (spatialStartChunk 2) = 34 ∧ countAsmOps (spatialStartChunk 3) = 35 ∧
    countAsmOps (spatialStartChunk 4) = 40 ∧ countAsmOps (spatialStartChunk 5) = 33 ∧
    countAsmOps (spatialStartChunk 6) = 32 ∧ countAsmOps (spatialStartChunk 7) = 32 :=
  ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl⟩

private theorem collectLabelsAux_spatialServerStartAsmItems :
    collectLabelsAux 0 [] spatialServerStartAsmItems = spatialStartLabelsTable := by
  rw [list_split9 spatialServerStartAsmItems]
  change collectLabelsAux 0 [] (spatialStartChunk 0 ++ (spatialStartChunk 1 ++ (spatialStartChunk 2 ++
    (spatialStartChunk 3 ++ (spatialStartChunk 4 ++ (spatialStartChunk 5 ++ (spatialStartChunk 6 ++
    (spatialStartChunk 7 ++ spatialStartChunk 8)))))))) = spatialStartLabelsTable
  rw [collectLabelsAux_append, collectLabelsAux_append, collectLabelsAux_append,
      collectLabelsAux_append, collectLabelsAux_append, collectLabelsAux_append,
      collectLabelsAux_append, collectLabelsAux_append]
  rcases spatialStartChunk_counts with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  let l0 : List (String × Nat) := [("load_loop", 9)]
  let l1 : List (String × Nat) := [("read_hdr_loop", 61), ("req_loop", 56), ("mmap_shm", 45)] ++ l0
  let l2 : List (String × Nat) := [("check_nan_loop", 110), ("in_ptr_ready", 104),
    ("payload_read_done", 97), ("read_payload_loop", 84), ("hdr_read_done", 78), ("hdr_eof", 76)] ++ l1
  let l3 : List (String × Nat) := [("tile_loop", 144), ("spatial_exec_start", 139),
    ("checks_done", 135), ("check_nenorm_loop", 125), ("check_nenorm_start", 118)] ++ l2
  let l4 : List (String × Nat) := l3
  let l5 : List (String × Nat) := [("build_err_resp", 212), ("err_bad_tag", 211), ("err_bad_slot", 209),
    ("err_fp16_nenorm", 207), ("err_fp16_nan", 205), ("out_slot_ready", 193), ("tiles_done", 187)] ++ l4
  let l6 : List (String × Nat) := [("close_loop", 246), ("close_fds_start", 245), ("cleanup_and_exit", 240),
    ("shutdown_err_3", 239), ("shutdown_trunc", 237), ("shutdown_eof", 235),
    ("write_resp_loop", 222), ("send_resp_20", 219)] ++ l5
  let l7 : List (String × Nat) := [("fn_rect_col_loop", 279), ("fn_rect_row_loop", 275),
    ("fn_rect_copy_u16", 271), ("fn_memcpy8_done", 270), ("fn_memcpy8", 263),
    ("fn_memzero8_done", 262), ("fn_memzero8", 257), ("do_exit", 254)] ++ l6
  have hl0 : collectLabelsAux 0 [] (spatialStartChunk 0) = l0 := by rfl
  have hl1 : collectLabelsAux (0 + 39) l0 (spatialStartChunk 1) = l1 := by rfl
  have hl2 : collectLabelsAux (0 + 39 + 37) l1 (spatialStartChunk 2) = l2 := by rfl
  have hl3 : collectLabelsAux (0 + 39 + 37 + 34) l2 (spatialStartChunk 3) = l3 := by rfl
  have hl4 : collectLabelsAux (0 + 39 + 37 + 34 + 35) l3 (spatialStartChunk 4) = l4 := by rfl
  have hl5 : collectLabelsAux (0 + 39 + 37 + 34 + 35 + 40) l4 (spatialStartChunk 5) = l5 := by rfl
  have hl6 : collectLabelsAux (0 + 39 + 37 + 34 + 35 + 40 + 33) l5 (spatialStartChunk 6) = l6 := by rfl
  have hl7 : collectLabelsAux (0 + 39 + 37 + 34 + 35 + 40 + 33 + 32) l6 (spatialStartChunk 7) = l7 := by rfl
  rw [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7]; rfl

private def resolvedSpatialStartChunk (idx k : Nat) : List AsmInstr :=
  match resolveChunk spatialStartLabelsTable idx (spatialStartChunk k) with
  | .ok l => l
  | .error _ => []

/-- Resolved 295-instruction stream of `Vane.Elf.spatialServerStartAsmItems`. -/
def spatialServerStartInstrs : List AsmInstr :=
  resolvedSpatialStartChunk 0 0 ++ resolvedSpatialStartChunk 39 1 ++
  resolvedSpatialStartChunk 76 2 ++ resolvedSpatialStartChunk 110 3 ++
  resolvedSpatialStartChunk 145 4 ++ resolvedSpatialStartChunk 185 5 ++
  resolvedSpatialStartChunk 218 6 ++ resolvedSpatialStartChunk 250 7 ++
  resolvedSpatialStartChunk 282 8

/-- Concrete assembly of `spatialServerStartAsmItems` succeeds with `spatialServerStartInstrs`. -/
theorem assemble_spatialServerStartAsmItems :
    assemble spatialServerStartAsmItems = .ok spatialServerStartInstrs := by
  unfold assemble spatialServerStartInstrs
  rw [collectLabelsAux_spatialServerStartAsmItems, list_split9 spatialServerStartAsmItems]
  change assembleAux spatialStartLabelsTable 0 [] (spatialStartChunk 0 ++ (spatialStartChunk 1 ++
    (spatialStartChunk 2 ++ (spatialStartChunk 3 ++ (spatialStartChunk 4 ++ (spatialStartChunk 5 ++
    (spatialStartChunk 6 ++ (spatialStartChunk 7 ++ spatialStartChunk 8)))))))) = .ok _
  rcases spatialStartChunk_counts with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
  have hr0 : resolveChunk spatialStartLabelsTable 0 (spatialStartChunk 0) = .ok (resolvedSpatialStartChunk 0 0) := by rfl
  have hr1 : resolveChunk spatialStartLabelsTable 39 (spatialStartChunk 1) = .ok (resolvedSpatialStartChunk 39 1) := by rfl
  have hr2 : resolveChunk spatialStartLabelsTable 76 (spatialStartChunk 2) = .ok (resolvedSpatialStartChunk 76 2) := by rfl
  have hr3 : resolveChunk spatialStartLabelsTable 110 (spatialStartChunk 3) = .ok (resolvedSpatialStartChunk 110 3) := by rfl
  have hr4 : resolveChunk spatialStartLabelsTable 145 (spatialStartChunk 4) = .ok (resolvedSpatialStartChunk 145 4) := by rfl
  have hr5 : resolveChunk spatialStartLabelsTable 185 (spatialStartChunk 5) = .ok (resolvedSpatialStartChunk 185 5) := by rfl
  have hr6 : resolveChunk spatialStartLabelsTable 218 (spatialStartChunk 6) = .ok (resolvedSpatialStartChunk 218 6) := by rfl
  have hr7 : resolveChunk spatialStartLabelsTable 250 (spatialStartChunk 7) = .ok (resolvedSpatialStartChunk 250 7) := by rfl
  have hr8 : resolveChunk spatialStartLabelsTable 282 (spatialStartChunk 8) = .ok (resolvedSpatialStartChunk 282 8) := by rfl
  generalize resolvedSpatialStartChunk 0 0 = p0 at hr0 ⊢
  generalize resolvedSpatialStartChunk 39 1 = p1 at hr1 ⊢
  generalize resolvedSpatialStartChunk 76 2 = p2 at hr2 ⊢
  generalize resolvedSpatialStartChunk 110 3 = p3 at hr3 ⊢
  generalize resolvedSpatialStartChunk 145 4 = p4 at hr4 ⊢
  generalize resolvedSpatialStartChunk 185 5 = p5 at hr5 ⊢
  generalize resolvedSpatialStartChunk 218 6 = p6 at hr6 ⊢
  generalize resolvedSpatialStartChunk 250 7 = p7 at hr7 ⊢
  generalize resolvedSpatialStartChunk 282 8 = p8 at hr8 ⊢
  apply assembleAux_append spatialStartLabelsTable 0 [] p0 _ (spatialStartChunk 0) _
    ((assembleAux_eq_resolveChunk spatialStartLabelsTable 0 [] (spatialStartChunk 0) p0 hr0).trans (by simp))
  rw [hc0]
  apply assembleAux_append spatialStartLabelsTable 39 p0.reverse (p0 ++ p1) _ (spatialStartChunk 1) _
    ((assembleAux_eq_resolveChunk spatialStartLabelsTable 39 p0.reverse (spatialStartChunk 1) p1 hr1).trans (by simp))
  rw [hc1]
  apply assembleAux_append spatialStartLabelsTable 76 (p0 ++ p1).reverse (p0 ++ p1 ++ p2) _ (spatialStartChunk 2) _
    ((assembleAux_eq_resolveChunk spatialStartLabelsTable 76 (p0 ++ p1).reverse (spatialStartChunk 2) p2 hr2).trans (by simp))
  rw [hc2]
  apply assembleAux_append spatialStartLabelsTable 110 (p0 ++ p1 ++ p2).reverse (p0 ++ p1 ++ p2 ++ p3) _ (spatialStartChunk 3) _
    ((assembleAux_eq_resolveChunk spatialStartLabelsTable 110 (p0 ++ p1 ++ p2).reverse (spatialStartChunk 3) p3 hr3).trans (by simp))
  rw [hc3]
  apply assembleAux_append spatialStartLabelsTable 145 (p0 ++ p1 ++ p2 ++ p3).reverse (p0 ++ p1 ++ p2 ++ p3 ++ p4) _ (spatialStartChunk 4) _
    ((assembleAux_eq_resolveChunk spatialStartLabelsTable 145 (p0 ++ p1 ++ p2 ++ p3).reverse (spatialStartChunk 4) p4 hr4).trans (by simp))
  rw [hc4]
  apply assembleAux_append spatialStartLabelsTable 185 (p0 ++ p1 ++ p2 ++ p3 ++ p4).reverse (p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5) _ (spatialStartChunk 5) _
    ((assembleAux_eq_resolveChunk spatialStartLabelsTable 185 (p0 ++ p1 ++ p2 ++ p3 ++ p4).reverse (spatialStartChunk 5) p5 hr5).trans (by simp))
  rw [hc5]
  apply assembleAux_append spatialStartLabelsTable 218 (p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5).reverse (p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6) _ (spatialStartChunk 6) _
    ((assembleAux_eq_resolveChunk spatialStartLabelsTable 218 (p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5).reverse (spatialStartChunk 6) p6 hr6).trans (by simp))
  rw [hc6]
  apply assembleAux_append spatialStartLabelsTable 250 (p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6).reverse (p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7) _ (spatialStartChunk 7) _
    ((assembleAux_eq_resolveChunk spatialStartLabelsTable 250 (p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6).reverse (spatialStartChunk 7) p7 hr7).trans (by simp))
  rw [hc7]
  exact (assembleAux_eq_resolveChunk spatialStartLabelsTable 282
    (p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7).reverse (spatialStartChunk 8) p8 hr8).trans (by simp)

private theorem spatialStartChunk_lens :
    (resolvedSpatialStartChunk 0 0).length = 39 ∧
    (resolvedSpatialStartChunk 39 1).length = 37 ∧
    (resolvedSpatialStartChunk 76 2).length = 34 ∧
    (resolvedSpatialStartChunk 110 3).length = 35 ∧
    (resolvedSpatialStartChunk 145 4).length = 40 ∧
    (resolvedSpatialStartChunk 185 5).length = 33 ∧
    (resolvedSpatialStartChunk 218 6).length = 32 ∧
    (resolvedSpatialStartChunk 250 7).length = 32 ∧
    (resolvedSpatialStartChunk 282 8).length = 13 :=
  ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl⟩

/-- Concrete instruction count of `spatialServerStartInstrs` (`295` instructions = `1180` bytes). -/
theorem spatialServerStartInstrs_length :
    spatialServerStartInstrs.length = SP_START_INSTR_COUNT := by
  unfold spatialServerStartInstrs SP_START_INSTR_COUNT; simp only [List.length_append]
  rcases spatialStartChunk_lens with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  omega

private def spChunkLit4 : List AsmInstr := [
  .bCond .hs 42#19, .ldr64Imm 0#5 19#5 9#12, .ldr64Imm 1#5 27#5 2#12, .bl 109#26,
  .ldr64Imm 0#5 19#5 9#12, .ldr64Imm 1#5 27#5 3#12, .ldr64Imm 2#5 19#5 10#12, .ldr64Imm 3#5 27#5 4#12,
  .ldr64Imm 4#5 27#5 5#12, .ldr64Imm 5#5 27#5 6#12, .ldr64Imm 6#5 27#5 7#12, .ldr64Imm 7#5 19#5 19#12,
  .ldr64Imm 8#5 19#5 20#12, .bl 113#26, .addImm64 15#5 23#5 256#12, .ldr64Imm 9#5 27#5 1#12,
  .str64Imm 9#5 15#5 0#12, .movz64 9#5 2#16 0#2, .str64Imm 9#5 15#5 1#12, .ldr64Imm 9#5 27#5 0#12,
  .addRegLsl64 9#5 20#5 9#5 3#6, .ldr64Imm 0#5 9#5 0#12, .movz64 1#5 25672#16 0#2, .movk64 1#5 16400#16 1#2,
  .movReg64 2#5 15#5, .movz64 8#5 29#16 0#2, .svc0, .cmpImm64 0#5 0#12,
  .bCond .lt 66#19, .ldr64Imm 0#5 27#5 9#12, .ldr64Imm 1#5 27#5 8#12, .ldr64Imm 2#5 19#5 21#12,
  .ldr64Imm 3#5 27#5 10#12, .ldr64Imm 4#5 27#5 11#12, .ldr64Imm 5#5 19#5 22#12, .ldr64Imm 6#5 19#5 23#12,
  .ldr64Imm 7#5 27#5 12#12, .ldr64Imm 8#5 27#5 13#12, .bl 88#26, .addImm64 26#5 26#5 1#12]

private def spChunkLit5 : List AsmInstr := [
  .addImm64 27#5 27#5 112#12, .b 67108822#26, .ldr64Imm 15#5 19#5 15#12, .ldr32Imm 9#5 15#5 4#12,
  .movReg64 0#5 28#5, .cbz64 9#5 3#19, .ldr64Imm 10#5 19#5 16#12, .addRegLsl64 0#5 0#5 10#5 0#6,
  .ldr64Imm 10#5 19#5 17#12, .addRegLsl64 0#5 0#5 10#5 0#6, .ldr64Imm 1#5 19#5 7#12, .ldr64Imm 2#5 19#5 8#12,
  .bl 66#26, .movz64 10#5 129#16 0#2, .str32Imm 10#5 15#5 8#12, .str32Imm 31#5 15#5 9#12,
  .ldr64Imm 10#5 15#5 1#12, .str64Imm 10#5 15#5 5#12, .str32Imm 9#5 15#5 12#12, .b 15#26,
  .movz64 11#5 1#16 0#2, .b 6#26, .movz64 11#5 2#16 0#2, .b 4#26,
  .movz64 11#5 3#16 0#2, .b 2#26, .movz64 11#5 5#16 0#2, .ldr64Imm 15#5 19#5 15#12,
  .movz64 10#5 255#16 0#2, .str32Imm 10#5 15#5 8#12, .str32Imm 31#5 15#5 9#12, .ldr64Imm 10#5 15#5 1#12,
  .str64Imm 10#5 15#5 5#12]

private theorem spChunkLit4_eq : spChunkLit4 = resolvedSpatialStartChunk 145 4 := rfl
private theorem spChunkLit5_eq : spChunkLit5 = resolvedSpatialStartChunk 185 5 := rfl

private def spatialCodeTree : CodeTree :=
  .branch 145
    (.branch 76
      (.branch 39 (.chunk (resolvedSpatialStartChunk 0 0)) (.chunk (resolvedSpatialStartChunk 39 1)))
      (.branch 34 (.chunk (resolvedSpatialStartChunk 76 2)) (.chunk (resolvedSpatialStartChunk 110 3))))
    (.branch 73
      (.branch 40 (.chunk spChunkLit4) (.chunk spChunkLit5))
      (.branch 64
        (.branch 32 (.chunk (resolvedSpatialStartChunk 218 6)) (.chunk (resolvedSpatialStartChunk 250 7)))
        (CodeTree.ofList (resolvedSpatialStartChunk 282 8))))

/-- `O(log K)` balanced-tree instruction lookup into `spatialServerStartInstrs`. -/
def spatialServerStartInstrAt (idx : Nat) : AsmInstr :=
  spatialCodeTree.lookupD idx

theorem spatialServerStartInstrs_getElem_eq_at (idx : Nat) (h : idx < spatialServerStartInstrs.length) :
    spatialServerStartInstrs[idx]'h = spatialServerStartInstrAt idx := by
  rcases spatialStartChunk_lens with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hto : spatialCodeTree.toList = spatialServerStartInstrs := by
    simp only [spatialCodeTree, spatialServerStartInstrs, CodeTree.toList, CodeTree.ofList_toList,
      spChunkLit4_eq, spChunkLit5_eq, List.append_assoc]
  have hwf : spatialCodeTree.WellFormed := by
    simp only [spatialCodeTree, CodeTree.WellFormed, CodeTree.toList, CodeTree.ofList_wf,
      spChunkLit4_eq, spChunkLit5_eq, List.length_append, h0, h1, h2, h3, h4, h5, h6, h7, and_self]
  have h' : idx < spatialCodeTree.toList.length := hto.symm ▸ h
  have heq := CodeTree.lookupD_eq_getElem hwf idx h'
  simpa only [hto, spatialServerStartInstrAt] using heq

theorem encodeInstrs_spatialServerStartInstrs_size :
    (encodeInstrs spatialServerStartInstrs).size = 1180 := by
  rw [encodeInstrs_size, spatialServerStartInstrs_length]
  unfold SP_START_INSTR_COUNT; rfl

-- ============================================================================
-- 2. `SpCodeLoaded` Memory Predicate & Preservation
-- ============================================================================

/-- Memory carries every instruction of `spatialServerStartInstrs` decoded cleanly at `pcAt idx`,
    with all code bytes frozen RX. -/
structure SpCodeLoaded (m : Arm64.Memory) : Prop where
  fetch : ∀ idx < SP_START_INSTR_COUNT,
    baseCpuProgram.fetchMem m (pcAt idx) = some (asmInstrToArm64 (spatialServerStartInstrAt idx))
  frozen : ∀ off < 4 * SP_START_INSTR_COUNT,
    m.Frozen (BitVec.ofNat 64 (ENTRY_VADDR + off))

theorem SpCodeLoaded.of_keepsFrozen {m m' : Arm64.Memory} (hc : SpCodeLoaded m) (hk : m.KeepsFrozen m') :
    SpCodeLoaded m' where
  fetch idx hidx := by
    rw [fetchMem_eq_of_frozen_bytes hk fun k hk4 => ?_]
    · exact hc.fetch idx hidx
    · have haddr : pcAt idx + BitVec.ofNat 64 k = BitVec.ofNat 64 (ENTRY_VADDR + (4 * idx + k)) := by
        rw [Vane.Proofs.Elf.Plan.pcAt]
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_assoc]
      rw [haddr]
      exact hc.frozen (4 * idx + k) (by unfold SP_START_INSTR_COUNT at hidx ⊢; omega)
  frozen off hoff := frozen_of_keepsFrozen hk (hc.frozen off hoff)

theorem SpCodeLoaded.write8 {m : Arm64.Memory} (hc : SpCodeLoaded m) {addr : BitVec 64}
    (b : BitVec 8) (hw : m.canWrite addr 1 = true) : SpCodeLoaded (m.write8 addr b) :=
  hc.of_keepsFrozen (keepsFrozen_write8_of_canWrite m b hw)

theorem SpCodeLoaded.write16 {m : Arm64.Memory} (hc : SpCodeLoaded m) {addr : BitVec 64}
    (v : BitVec 16) (hw : m.canWrite addr 2 = true) : SpCodeLoaded (m.write16 addr v) :=
  hc.of_keepsFrozen (LlmStepRules.keepsFrozen_write16_of_canWrite m v hw)

theorem SpCodeLoaded.write32 {m : Arm64.Memory} (hc : SpCodeLoaded m) {addr : BitVec 64}
    (v : BitVec 32) (hw : m.canWrite addr 4 = true) : SpCodeLoaded (m.write32 addr v) :=
  hc.of_keepsFrozen (LlmStepRules.keepsFrozen_write32_of_canWrite m v hw)

theorem SpCodeLoaded.write64 {m : Arm64.Memory} (hc : SpCodeLoaded m) {addr : BitVec 64}
    (v : BitVec 64) (hw : m.canWrite addr 8 = true) : SpCodeLoaded (m.write64 addr v) :=
  hc.of_keepsFrozen (LlmStepRules.keepsFrozen_write64_of_canWrite m v hw)

theorem SpCodeLoaded.writeBytes {m : Arm64.Memory} (hc : SpCodeLoaded m) {addr : BitVec 64}
    (bs : List (BitVec 8)) (hw : m.canWrite addr bs.length = true) : SpCodeLoaded (m.writeBytes addr bs) :=
  hc.of_keepsFrozen (LlmStepRules.keepsFrozen_writeBytes_of_canWrite m bs hw)

theorem SpCodeLoaded.fetch_eq {m : Arm64.Memory} (hc : SpCodeLoaded m) {idx : Nat} {inst : Instr}
    (hidx : idx < SP_START_INSTR_COUNT) (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = inst) :
    baseCpuProgram.fetchMem m (pcAt idx) = some inst :=
  heq ▸ hc.fetch idx hidx

-- ============================================================================
-- 3. Complete `pcAt`-Indexed CPU Instruction Stepping Combinators (`SpCodeLoaded`)
-- ============================================================================

theorem sp_movz {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd : Reg) (imm16 : BitVec 16) (hw : Nat) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .moveWide .W64 .MOVZ rd imm16 hw := by rfl)
    (hv : imm16.zeroExtend 64 <<< hw = v := by decide) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr :=
  step_movz idx rd imm16 hw v hrun hpc (hcode.fetch_eq hidx heq) hnext hv

theorem sp_movk {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd : Reg) (imm16 : BitVec 16) (hw : Nat) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hval : (cpu.readReg64 rd &&& ~~~(0xffff#64 <<< hw)) ||| (imm16.zeroExtend 64 <<< hw) = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .moveWide .W64 .MOVK rd imm16 hw := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr :=
  step_movk idx rd imm16 hw v hrun hpc (hcode.fetch_eq hidx heq) hval hnext

theorem sp_movn {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd : Reg) (imm16 : BitVec 16) (hw : Nat) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .moveWide .W64 .MOVN rd imm16 hw := by rfl)
    (hv : ~~~(imm16.zeroExtend 64 <<< hw) = v := by decide) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr :=
  step_movn idx rd imm16 hw v hrun hpc (hcode.fetch_eq hidx heq) hnext hv

theorem sp_movReg {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rm : Reg) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hrm : cpu.readReg64 rm = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .logicalShift .W64 .ORR rd .xzr rm .LSL 0 := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr :=
  step_movReg idx rd rm v hrun hpc (hcode.fetch_eq hidx heq) hrm hnext

theorem sp_addImm {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rn : Reg) (imm12 : BitVec 12) (shift12 : Bool) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hval : cpu.readReg64 rn + (if shift12 then imm12.zeroExtend 64 <<< 12 else imm12.zeroExtend 64) = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .addSubImm .W64 .ADD rd rn imm12 shift12 := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr :=
  step_addImm idx rd rn imm12 shift12 v hrun hpc (hcode.fetch_eq hidx heq) hval hnext

theorem sp_subImm {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rn : Reg) (imm12 : BitVec 12) (shift12 : Bool) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hval : cpu.readReg64 rn - (if shift12 then imm12.zeroExtend 64 <<< 12 else imm12.zeroExtend 64) = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .addSubImm .W64 .SUB rd rn imm12 shift12 := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr :=
  step_subImm idx rd rn imm12 shift12 v hrun hpc (hcode.fetch_eq hidx heq) hval hnext

theorem sp_addRegLsl {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rn rm : Reg) (sh : Nat) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hval : cpu.readReg64 rn + (cpu.readReg64 rm <<< (sh % 64)) = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .addSubShift .W64 .ADD rd rn rm .LSL sh := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr :=
  step_addRegLsl idx rd rn rm sh v hrun hpc (hcode.fetch_eq hidx heq) hval hnext

theorem sp_subReg {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rn rm : Reg) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hval : cpu.readReg64 rn - cpu.readReg64 rm = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .addSubShift .W64 .SUB rd rn rm .LSL 0 := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr :=
  step_subReg idx rd rn rm v hrun hpc (hcode.fetch_eq hidx heq) hval hnext

theorem sp_andReg {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rn rm : Reg) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hval : cpu.readReg64 rn &&& cpu.readReg64 rm = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .logicalShift .W64 .AND rd rn rm .LSL 0 := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr :=
  step_andReg idx rd rn rm v hrun hpc (hcode.fetch_eq hidx heq) hval hnext

theorem sp_cmpImm {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rn : Reg) (imm12 : BitVec 12) (shift12 : Bool)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hnext : VaneServerStepReachesTrace target done
      ⟨(cpu.setPState (AddWithCarry64 (cpu.readReg64 rn) (~~~(if shift12 then imm12.zeroExtend 64 <<< 12 else imm12.zeroExtend 64)) true).2).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .addSubImm .W64 .SUBS .xzr rn imm12 shift12 := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr :=
  step_cmpImm idx rn imm12 shift12 hrun hpc (hcode.fetch_eq hidx heq) hnext

theorem sp_cmpReg {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rn rm : Reg)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hnext : VaneServerStepReachesTrace target done
      ⟨(cpu.setPState (AddWithCarry64 (cpu.readReg64 rn) (~~~(cpu.readReg64 rm)) true).2).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .addSubShift .W64 .SUBS .xzr rn rm .LSL 0 := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr :=
  step_cmpReg idx rn rm hrun hpc (hcode.fetch_eq hidx heq) hnext

theorem sp_ldr64 {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt rn : Reg) (off addr v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (haddr : cpu.readReg64 rn + off = addr)
    (hrd : cpu.mem.canRead addr 8 = true) (hval : cpu.mem.read64 addr = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rt v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .ldr .W64 .X64 false rt (.Offset rn off) := by rfl)
    (hsp : checkRegSPAligned cpu rn = true := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr :=
  step_ldr64 idx rt rn off addr v hrun hpc (hcode.fetch_eq hidx heq) haddr hrd hval hnext hsp

theorem sp_str64 {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt rn : Reg) (off addr v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (haddr : cpu.readReg64 rn + off = addr) (hval : cpu.readReg64 rt = v)
    (hwr : cpu.mem.canWrite addr 8 = true)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.setMem (cpu.mem.write64 addr v)).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .str .X64 rt (.Offset rn off) := by rfl)
    (hsp : checkRegSPAligned cpu rn = true := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr :=
  step_str64 idx rt rn off addr v hrun hpc (hcode.fetch_eq hidx heq) haddr hval hwr hnext hsp

theorem sp_ldr32 {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt rn : Reg) (off addr : BitVec 64) (v : BitVec 32)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (haddr : cpu.readReg64 rn + off = addr)
    (hrd : cpu.mem.canRead addr 4 = true) (hval : cpu.mem.read32 addr = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rt (v.zeroExtend 64)).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .ldr .W32 .W32 false rt (.Offset rn off) := by rfl)
    (hsp : checkRegSPAligned cpu rn = true := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr :=
  step_ldr32 idx rt rn off addr v hrun hpc (hcode.fetch_eq hidx heq) haddr hrd hval hnext hsp

theorem sp_str32 {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt rn : Reg) (off addr : BitVec 64) (v : BitVec 32)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (haddr : cpu.readReg64 rn + off = addr) (hval : (cpu.readReg64 rt).truncate 32 = v)
    (hwr : cpu.mem.canWrite addr 4 = true)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.setMem (cpu.mem.write32 addr v)).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .str .W32 rt (.Offset rn off) := by rfl)
    (hsp : checkRegSPAligned cpu rn = true := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr :=
  step_str32 idx rt rn off addr v hrun hpc (hcode.fetch_eq hidx heq) haddr hval hwr hnext hsp

theorem sp_ldrh {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt rn : Reg) (off addr : BitVec 64) (v : BitVec 16)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (haddr : cpu.readReg64 rn + off = addr)
    (hrd : cpu.mem.canRead addr 2 = true) (hval : cpu.mem.read16 addr = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rt (v.zeroExtend 64)).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .ldr .W32 .H16 false rt (.Offset rn off) := by rfl)
    (hsp : checkRegSPAligned cpu rn = true := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr :=
  step_ldrh idx rt rn off addr v hrun hpc (hcode.fetch_eq hidx heq) haddr hrd hval hnext hsp

theorem sp_strh {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt rn : Reg) (off addr : BitVec 64) (v : BitVec 16)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (haddr : cpu.readReg64 rn + off = addr) (hval : (cpu.readReg64 rt).truncate 16 = v)
    (hwr : cpu.mem.canWrite addr 2 = true)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.setMem (cpu.mem.write16 addr v)).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .str .H16 rt (.Offset rn off) := by rfl)
    (hsp : checkRegSPAligned cpu rn = true := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr :=
  step_strh idx rt rn off addr v hrun hpc (hcode.fetch_eq hidx heq) haddr hval hwr hnext hsp

theorem sp_b {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx dst : Nat) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC (pcAt dst), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .b off := by rfl)
    (hdst : pcAt idx + off = pcAt dst := by decide) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr :=
  step_b idx dst off hrun hpc (hcode.fetch_eq hidx heq) hnext hdst

theorem sp_bl {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx dst : Nat) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hnext : VaneServerStepReachesTrace target done
      ⟨(cpu.writeReg64 (.gpr 30#5) (pcAt (idx + 1))).setPC (pcAt dst), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .bl off := by rfl)
    (hdst : pcAt idx + off = pcAt dst := by decide) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr :=
  step_bl idx dst off hrun hpc (hcode.fetch_eq hidx heq) hnext hdst

-- Routes via `ServerStepComb.srv_reaches_det_cpu` + `Core.StepComb.exec_ret_eq` to preserve
-- transitive `import all` visibility of `ServerStepComb`/`ServerLoader` for downstream callers
-- without downstream edits while keeping `lake shake` clean.
theorem sp_ret {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (retPc : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hlr : cpu.readReg64 (.gpr 30#5) = retPc)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC retPc, dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .ret (.gpr 30#5) := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr :=
  ServerStepComb.srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
    (by rw [exec_ret_eq hlr]; exact hnext)

theorem sp_bCond_true {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx dst : Nat) (cond : CondCode) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hcond : ConditionHolds cond cpu.pstate = true)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC (pcAt dst), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .bCond cond off := by rfl)
    (hdst : pcAt idx + off = pcAt dst := by decide) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr :=
  step_bCond_true idx dst cond off hrun hpc (hcode.fetch_eq hidx heq) hcond hnext hdst

theorem sp_bCond_false {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (cond : CondCode) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hcond : ConditionHolds cond cpu.pstate = false)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .bCond cond off := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr :=
  step_bCond_false idx cond off hrun hpc (hcode.fetch_eq hidx heq) hcond hnext

theorem sp_cbz_true {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx dst : Nat) (rt : Reg) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hz : cpu.readReg64 rt = 0#64)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC (pcAt dst), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .cbz .W64 false rt off := by rfl)
    (hdst : pcAt idx + off = pcAt dst := by decide) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr :=
  step_cbz_true idx dst rt off hrun hpc (hcode.fetch_eq hidx heq) hz hnext hdst

theorem sp_cbz_false {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt : Reg) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hnz : cpu.readReg64 rt ≠ 0#64)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .cbz .W64 false rt off := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr :=
  step_cbz_false idx rt off hrun hpc (hcode.fetch_eq hidx heq) hnz hnext

private theorem SpCodeLoaded.slice {m : Arm64.Memory} (hc : SpCodeLoaded m) (baseIdx len : Nat)
    (hbound : baseIdx + len ≤ SP_START_INSTR_COUNT) :
    CodeSliceLoaded m baseIdx (sliceInstrs spatialServerStartInstrAt baseIdx len) :=
  codeSliceLoaded_sliceInstrs hc.fetch hbound

/-- One-shot straight-line stepping combinator for read-only `spatialServerStartInstrs` blocks. -/
theorem sp_block_ro {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect}
    (baseIdx len : Nat)
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt baseIdx) (hcode : SpCodeLoaded s.cpu.mem)
    (hpre : blockMemPre (sliceInstrs spatialServerStartInstrAt baseIdx len) (BlockState.ofCpu s.cpu))
    (hnext : ∀ s' : VaneState,
      s'.cpu.status = .Running →
      s'.cpu.pc = pcAt (baseIdx + len) →
      s'.cpu.mem = s.cpu.mem →
      s'.cpu.pstate = (evalPureBlock (sliceInstrs spatialServerStartInstrAt baseIdx len) (BlockState.ofCpu s.cpu)).pstate →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      (∀ r : BitVec 5, s'.cpu.readReg64 (.gpr r) = (evalPureBlock (sliceInstrs spatialServerStartInstrAt baseIdx len) (BlockState.ofCpu s.cpu)).regs.get r) →
      (∀ r : BitVec 5, blockDoesNotWrite r (sliceInstrs spatialServerStartInstrAt baseIdx len) = true →
        s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done s' tr)
    (hbound : baseIdx + len ≤ SP_START_INSTR_COUNT := by decide)
    (hpure : blockIsPure (sliceInstrs spatialServerStartInstrAt baseIdx len) = true := by rfl)
    (hro : blockIsReadOnly (sliceInstrs spatialServerStartInstrAt baseIdx len) = true := by rfl) :
    VaneServerStepReachesTrace target done s tr :=
  reaches_of_evalPureBlock_ro hrun hpc (hcode.slice baseIdx len hbound) hpure hro hpre fun s' hrun' hpc' =>
    hnext s' hrun' (sliceInstrs_length spatialServerStartInstrAt baseIdx len ▸ hpc')

end Vane.Proofs.Elf.SpatialServerDecode
