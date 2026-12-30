module

public import Vane.Elf.SpatialServerEmit
public import Vane.Proofs.Elf.Plan
public import Vane.Proofs.Elf.Decode
import Vane.Proofs.Elf.ServerStepComb
import Vane.Proofs.Elf.LlmStepRules
import Vane.Proofs.Elf.LlmStepRulesHelpers
import all Vane.Elf.SpatialServerEmit
import all Vane.Proofs.Elf.Decode
import all Vane.Proofs.Elf.Plan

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
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.LlmStepRules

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

private theorem list_split9 {α : Type} (l : List α) :
    l = l.take 40 ++ ((l.drop 40).take 40 ++ ((l.drop 80).take 40 ++
        ((l.drop 120).take 40 ++ ((l.drop 160).take 40 ++ ((l.drop 200).take 40 ++
        ((l.drop 240).take 40 ++ ((l.drop 280).take 40 ++ l.drop 320))))))) := by
  have h8 : (l.drop 280).take 40 ++ l.drop 320 = l.drop 280 := by
    simpa [List.drop_drop] using List.take_append_drop 40 (l.drop 280)
  have h7 : (l.drop 240).take 40 ++ l.drop 280 = l.drop 240 := by
    simpa [List.drop_drop] using List.take_append_drop 40 (l.drop 240)
  have h6 : (l.drop 200).take 40 ++ l.drop 240 = l.drop 200 := by
    simpa [List.drop_drop] using List.take_append_drop 40 (l.drop 200)
  have h5 : (l.drop 160).take 40 ++ l.drop 200 = l.drop 160 := by
    simpa [List.drop_drop] using List.take_append_drop 40 (l.drop 160)
  have h4 : (l.drop 120).take 40 ++ l.drop 160 = l.drop 120 := by
    simpa [List.drop_drop] using List.take_append_drop 40 (l.drop 120)
  have h3 : (l.drop 80).take 40 ++ l.drop 120 = l.drop 80 := by
    simpa [List.drop_drop] using List.take_append_drop 40 (l.drop 80)
  have h2 : (l.drop 40).take 40 ++ l.drop 80 = l.drop 40 := by
    simpa [List.drop_drop] using List.take_append_drop 40 (l.drop 40)
  rw [h8, h7, h6, h5, h4, h3, h2, List.take_append_drop]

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

/-- O(1)-depth chunked instruction lookup into `spatialServerStartInstrs`. -/
def spatialServerStartInstrAt (idx : Nat) : AsmInstr :=
  if idx < 39 then (resolvedSpatialStartChunk 0 0)[idx]?.getD .svc0
  else if idx < 76 then (resolvedSpatialStartChunk 39 1)[idx - 39]?.getD .svc0
  else if idx < 110 then (resolvedSpatialStartChunk 76 2)[idx - 76]?.getD .svc0
  else if idx < 145 then (resolvedSpatialStartChunk 110 3)[idx - 110]?.getD .svc0
  else if idx < 185 then (resolvedSpatialStartChunk 145 4)[idx - 145]?.getD .svc0
  else if idx < 218 then (resolvedSpatialStartChunk 185 5)[idx - 185]?.getD .svc0
  else if idx < 250 then (resolvedSpatialStartChunk 218 6)[idx - 218]?.getD .svc0
  else if idx < 282 then (resolvedSpatialStartChunk 250 7)[idx - 250]?.getD .svc0
  else (resolvedSpatialStartChunk 282 8)[idx - 282]?.getD .svc0

private theorem list_getElem_eq_getD {α : Type} (l : List α) (i : Nat) (hi : i < l.length) (d : α) :
    l[i]'hi = l[i]?.getD d := by
  rw [List.getElem?_eq_getElem hi]; rfl

private theorem list_append9_getElem {α : Type} (d : α) (c0 c1 c2 c3 c4 c5 c6 c7 c8 : List α)
    (h0 : c0.length = 39) (h1 : c1.length = 37) (h2 : c2.length = 34) (h3 : c3.length = 35)
    (h4 : c4.length = 40) (h5 : c5.length = 33) (h6 : c6.length = 32) (h7 : c7.length = 32)
    (_h8 : c8.length = 13) (idx : Nat) (h : idx < (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8).length) :
    (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8)[idx]'h =
      if idx < 39 then c0[idx]?.getD d
      else if idx < 76 then c1[idx - 39]?.getD d
      else if idx < 110 then c2[idx - 76]?.getD d
      else if idx < 145 then c3[idx - 110]?.getD d
      else if idx < 185 then c4[idx - 145]?.getD d
      else if idx < 218 then c5[idx - 185]?.getD d
      else if idx < 250 then c6[idx - 218]?.getD d
      else if idx < 282 then c7[idx - 250]?.getD d
      else c8[idx - 282]?.getD d := by
  by_cases b0 : idx < 39
  · simp only [b0, ↓reduceIte]
    rw [List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6, h7]; omega),
        List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6]; omega),
        List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5]; omega),
        List.getElem_append_left (by simp [h0, h1, h2, h3, h4]; omega),
        List.getElem_append_left (by simp [h0, h1, h2, h3]; omega),
        List.getElem_append_left (by simp [h0, h1, h2]; omega),
        List.getElem_append_left (by simp [h0, h1]; omega),
        List.getElem_append_left (by omega), list_getElem_eq_getD (d := d)]
  · by_cases b1 : idx < 76
    · simp only [b0, b1, ↓reduceIte]
      rw [List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6, h7]; omega),
          List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6]; omega),
          List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5]; omega),
          List.getElem_append_left (by simp [h0, h1, h2, h3, h4]; omega),
          List.getElem_append_left (by simp [h0, h1, h2, h3]; omega),
          List.getElem_append_left (by simp [h0, h1, h2]; omega),
          List.getElem_append_left (by simp [h0, h1]; omega),
          List.getElem_append_right (by omega)]
      simp only [h0]; exact list_getElem_eq_getD c1 (idx - 39) (by omega) d
    · by_cases b2 : idx < 110
      · simp only [b0, b1, b2, ↓reduceIte]
        rw [List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6, h7]; omega),
            List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6]; omega),
            List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5]; omega),
            List.getElem_append_left (by simp [h0, h1, h2, h3, h4]; omega),
            List.getElem_append_left (by simp [h0, h1, h2, h3]; omega),
            List.getElem_append_left (by simp [h0, h1, h2]; omega),
            List.getElem_append_right (by simp [h0, h1]; omega)]
        simp only [List.length_append, h0, h1]; exact list_getElem_eq_getD c2 (idx - 76) (by omega) d
      · by_cases b3 : idx < 145
        · simp only [b0, b1, b2, b3, ↓reduceIte]
          rw [List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6, h7]; omega),
              List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6]; omega),
              List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5]; omega),
              List.getElem_append_left (by simp [h0, h1, h2, h3, h4]; omega),
              List.getElem_append_left (by simp [h0, h1, h2, h3]; omega),
              List.getElem_append_right (by simp [h0, h1, h2]; omega)]
          simp only [List.length_append, h0, h1, h2]; exact list_getElem_eq_getD c3 (idx - 110) (by omega) d
        · by_cases b4 : idx < 185
          · simp only [b0, b1, b2, b3, b4, ↓reduceIte]
            rw [List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6, h7]; omega),
                List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6]; omega),
                List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5]; omega),
                List.getElem_append_left (by simp [h0, h1, h2, h3, h4]; omega),
                List.getElem_append_right (by simp [h0, h1, h2, h3]; omega)]
            simp only [List.length_append, h0, h1, h2, h3]; exact list_getElem_eq_getD c4 (idx - 145) (by omega) d
          · by_cases b5 : idx < 218
            · simp only [b0, b1, b2, b3, b4, b5, ↓reduceIte]
              rw [List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6, h7]; omega),
                  List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6]; omega),
                  List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5]; omega),
                  List.getElem_append_right (by simp [h0, h1, h2, h3, h4]; omega)]
              simp only [List.length_append, h0, h1, h2, h3, h4]; exact list_getElem_eq_getD c5 (idx - 185) (by omega) d
            · by_cases b6 : idx < 250
              · simp only [b0, b1, b2, b3, b4, b5, b6, ↓reduceIte]
                rw [List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6, h7]; omega),
                    List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6]; omega),
                    List.getElem_append_right (by simp [h0, h1, h2, h3, h4, h5]; omega)]
                simp only [List.length_append, h0, h1, h2, h3, h4, h5]; exact list_getElem_eq_getD c6 (idx - 218) (by omega) d
              · by_cases b7 : idx < 282
                · simp only [b0, b1, b2, b3, b4, b5, b6, b7, ↓reduceIte]
                  rw [List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6, h7]; omega),
                      List.getElem_append_right (by simp [h0, h1, h2, h3, h4, h5, h6]; omega)]
                  simp only [List.length_append, h0, h1, h2, h3, h4, h5, h6]; exact list_getElem_eq_getD c7 (idx - 250) (by omega) d
                · simp only [b0, b1, b2, b3, b4, b5, b6, b7, ↓reduceIte]
                  rw [List.getElem_append_right (by simp [h0, h1, h2, h3, h4, h5, h6, h7]; omega)]
                  simp only [List.length_append, h0, h1, h2, h3, h4, h5, h6, h7]
                  exact list_getElem_eq_getD c8 (idx - 282) (by simp [List.length_append, h0, h1, h2, h3, h4, h5, h6, h7] at h; omega) d

theorem spatialServerStartInstrs_getElem_eq_at (idx : Nat) (h : idx < spatialServerStartInstrs.length) :
    spatialServerStartInstrs[idx]'h = spatialServerStartInstrAt idx := by
  rcases spatialStartChunk_lens with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  unfold spatialServerStartInstrs at h ⊢
  unfold spatialServerStartInstrAt
  generalize resolvedSpatialStartChunk 0 0 = c0 at h0 h ⊢
  generalize resolvedSpatialStartChunk 39 1 = c1 at h1 h ⊢
  generalize resolvedSpatialStartChunk 76 2 = c2 at h2 h ⊢
  generalize resolvedSpatialStartChunk 110 3 = c3 at h3 h ⊢
  generalize resolvedSpatialStartChunk 145 4 = c4 at h4 h ⊢
  generalize resolvedSpatialStartChunk 185 5 = c5 at h5 h ⊢
  generalize resolvedSpatialStartChunk 218 6 = c6 at h6 h ⊢
  generalize resolvedSpatialStartChunk 250 7 = c7 at h7 h ⊢
  generalize resolvedSpatialStartChunk 282 8 = c8 at h8 h ⊢
  exact list_append9_getElem .svc0 c0 c1 c2 c3 c4 c5 c6 c7 c8 h0 h1 h2 h3 h4 h5 h6 h7 h8 idx h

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
    rw [fetchMem_eq_of_frozen_bytes hk (fun k hk4 => ?_)]
    · exact hc.fetch idx hidx
    · have haddr : pcAt idx + BitVec.ofNat 64 k = BitVec.ofNat 64 (ENTRY_VADDR + (4 * idx + k)) := by
        rw [Vane.Proofs.Elf.Plan.pcAt]
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_assoc]
      rw [haddr]
      exact hc.frozen (4 * idx + k) (by unfold SP_START_INSTR_COUNT at hidx ⊢; omega)
  frozen off hoff := by
    have hfr := hc.frozen off hoff
    unfold Mem.Frozen at hfr ⊢
    rw [(hk _ hfr).2.1]
    exact hfr

theorem SpCodeLoaded.write8 {m : Arm64.Memory} (hc : SpCodeLoaded m) {addr : BitVec 64}
    (b : BitVec 8) (hw : m.canWrite addr 1 = true) : SpCodeLoaded (m.write8 addr b) :=
  hc.of_keepsFrozen (keepsFrozen_write8_of_canWrite m b hw)

theorem SpCodeLoaded.write16 {m : Arm64.Memory} (hc : SpCodeLoaded m) {addr : BitVec 64}
    (v : BitVec 16) (hw : m.canWrite addr 2 = true) : SpCodeLoaded (m.write16 addr v) :=
  hc.of_keepsFrozen (keepsFrozen_write16_of_canWrite m v hw)

theorem SpCodeLoaded.write32 {m : Arm64.Memory} (hc : SpCodeLoaded m) {addr : BitVec 64}
    (v : BitVec 32) (hw : m.canWrite addr 4 = true) : SpCodeLoaded (m.write32 addr v) :=
  hc.of_keepsFrozen (keepsFrozen_write32_of_canWrite m v hw)

theorem SpCodeLoaded.write64 {m : Arm64.Memory} (hc : SpCodeLoaded m) {addr : BitVec 64}
    (v : BitVec 64) (hw : m.canWrite addr 8 = true) : SpCodeLoaded (m.write64 addr v) :=
  hc.of_keepsFrozen (keepsFrozen_write64_of_canWrite m v hw)

theorem SpCodeLoaded.writeBytes {m : Arm64.Memory} (hc : SpCodeLoaded m) {addr : BitVec 64}
    (bs : List (BitVec 8)) (hw : m.canWrite addr bs.length = true) : SpCodeLoaded (m.writeBytes addr bs) :=
  hc.of_keepsFrozen (keepsFrozen_writeBytes_of_canWrite m bs hw)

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
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execMoveWide, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hv] using hnext

theorem sp_movk {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd : Reg) (imm16 : BitVec 16) (hw : Nat) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hval : (cpu.readReg64 rd &&& ~~~(0xffff#64 <<< hw)) ||| (imm16.zeroExtend 64 <<< hw) = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .moveWide .W64 .MOVK rd imm16 hw := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execMoveWide, CpuState.readReg, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hval] using hnext

theorem sp_movn {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd : Reg) (imm16 : BitVec 16) (hw : Nat) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .moveWide .W64 .MOVN rd imm16 hw := by rfl)
    (hv : ~~~(imm16.zeroExtend 64 <<< hw) = v := by decide) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execMoveWide, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hv] using hnext

theorem sp_movReg {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rm : Reg) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hrm : cpu.readReg64 rm = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .logicalShift .W64 .ORR rd .xzr rm .LSL 0 := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execLogicalShift, evalLogical, shiftVal, shift64,
    CpuState.readReg, show cpu.readReg64 .xzr = 0#64 from rfl, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hrm] using hnext

theorem sp_addImm {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rn : Reg) (imm12 : BitVec 12) (shift12 : Bool) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hval : cpu.readReg64 rn + (if shift12 then imm12.zeroExtend 64 <<< 12 else imm12.zeroExtend 64) = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .addSubImm .W64 .ADD rd rn imm12 shift12 := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execAddSubImm, evalAddSub, addWithCarry64_res_add,
    CpuState.readReg, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hval] using hnext

theorem sp_subImm {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rn : Reg) (imm12 : BitVec 12) (shift12 : Bool) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hval : cpu.readReg64 rn - (if shift12 then imm12.zeroExtend 64 <<< 12 else imm12.zeroExtend 64) = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .addSubImm .W64 .SUB rd rn imm12 shift12 := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execAddSubImm, evalAddSub, addWithCarry64_res_sub,
    CpuState.readReg, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hval] using hnext

theorem sp_addRegLsl {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rn rm : Reg) (sh : Nat) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hval : cpu.readReg64 rn + (cpu.readReg64 rm <<< (sh % 64)) = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .addSubShift .W64 .ADD rd rn rm .LSL sh := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execAddSubShift, evalAddSub, shiftVal, shift64, addWithCarry64_res_add,
    CpuState.readReg, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hval] using hnext

theorem sp_subReg {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rn rm : Reg) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hval : cpu.readReg64 rn - cpu.readReg64 rm = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .addSubShift .W64 .SUB rd rn rm .LSL 0 := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execAddSubShift, evalAddSub, shiftVal, shift64, addWithCarry64_res_sub,
    CpuState.readReg, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hval] using hnext

theorem sp_andReg {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rn rm : Reg) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hval : cpu.readReg64 rn &&& cpu.readReg64 rm = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .logicalShift .W64 .AND rd rn rm .LSL 0 := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execLogicalShift, evalLogical, shiftVal, shift64,
    CpuState.readReg, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hval] using hnext

theorem sp_cmpImm {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rn : Reg) (imm12 : BitVec 12) (shift12 : Bool)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hnext : VaneServerStepReachesTrace target done
      ⟨(cpu.setPState (AddWithCarry64 (cpu.readReg64 rn) (~~~(if shift12 then imm12.zeroExtend 64 <<< 12 else imm12.zeroExtend 64)) true).2).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .addSubImm .W64 .SUBS .xzr rn imm12 shift12 := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.writeReg,
    CpuState.writeReg64, CpuState.setPState, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4] using hnext

theorem sp_cmpReg {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rn rm : Reg)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hnext : VaneServerStepReachesTrace target done
      ⟨(cpu.setPState (AddWithCarry64 (cpu.readReg64 rn) (~~~(cpu.readReg64 rm)) true).2).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .addSubShift .W64 .SUBS .xzr rn rm .LSL 0 := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execAddSubShift, evalAddSub, shiftVal, shift64,
    CpuState.readReg, CpuState.writeReg, CpuState.writeReg64, CpuState.setPState, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4] using hnext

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
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Mem.readSized, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4,
    hsp, haddr, hrd, hval] using hnext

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
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Mem.writeSized, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hsp, haddr, hval, hwr] using hnext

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
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  have htrunc : ((v.zeroExtend 64).truncate 32).zeroExtend 64 = v.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq; simp
  simpa [execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Mem.readSized, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4,
    hsp, haddr, hrd, hval, htrunc] using hnext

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
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Mem.writeSized, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hsp, haddr, hval, hwr] using hnext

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
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  have htrunc : ((v.zeroExtend 64).truncate 32).zeroExtend 64 = v.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq; simp
  simpa [execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Mem.readSized, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4,
    hsp, haddr, hrd, hval, htrunc] using hnext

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
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Mem.writeSized, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hsp, haddr, hval, hwr] using hnext

theorem sp_b {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx dst : Nat) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC (pcAt dst), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .b off := by rfl)
    (hdst : pcAt idx + off = pcAt dst := by decide) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, hpc, hdst] using hnext

theorem sp_bl {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx dst : Nat) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hnext : VaneServerStepReachesTrace target done
      ⟨(cpu.writeReg64 (.gpr 30#5) (pcAt (idx + 1))).setPC (pcAt dst), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .bl off := by rfl)
    (hdst : pcAt idx + off = pcAt dst := by decide) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, CpuState.setPC, hpc, pcAt_add4, hdst] using hnext

theorem sp_ret {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (retPc : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hlr : cpu.readReg64 (.gpr 30#5) = retPc)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC retPc, dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .ret (.gpr 30#5) := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, hlr] using hnext

theorem sp_bCond_true {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx dst : Nat) (cond : CondCode) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hcond : ConditionHolds cond cpu.pstate = true)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC (pcAt dst), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .bCond cond off := by rfl)
    (hdst : pcAt idx + off = pcAt dst := by decide) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, hcond, hpc, hdst] using hnext

theorem sp_bCond_false {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (cond : CondCode) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hcond : ConditionHolds cond cpu.pstate = false)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .bCond cond off := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, hcond, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4] using hnext

theorem sp_cbz_true {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx dst : Nat) (rt : Reg) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hz : cpu.readReg64 rt = 0#64)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC (pcAt dst), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .cbz .W64 false rt off := by rfl)
    (hdst : pcAt idx + off = pcAt dst := by decide) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, CpuState.readReg, hz, hpc, hdst] using hnext

theorem sp_cbz_false {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt : Reg) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : SpCodeLoaded cpu.mem)
    (hnz : cpu.readReg64 rt ≠ 0#64)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < SP_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (spatialServerStartInstrAt idx) = .cbz .W64 false rt off := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, CpuState.readReg, beq_false_of_ne hnz, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4] using hnext

end Vane.Proofs.Elf.SpatialServerDecode
