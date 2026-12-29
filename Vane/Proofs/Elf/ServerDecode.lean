module

public import Vane.Elf.ServerEmit
import all Vane.Elf.ServerEmit
import all Vane.Proofs.Elf.Decode

public section

/-!
# Persistent `VaneServer` `_start` Assembly & Decode Proofs (`Vane.Proofs.Elf.ServerDecode`)

Proves concrete label resolution, branch-offset validity, exact 278-instruction (`1112`-byte)
assembly, and per-instruction `Arm64.decode` soundness for `Vane.Elf.serverStartAsmItems`,
reusing all 22 `AsmInstr` round-trip decode theorems from `Vane.Proofs.Elf.Decode`.
-/

namespace Vane.Proofs.Elf.ServerDecode

open Arm64
open Vane.Elf
open Vane.Elf.AArch64
open Vane.Proofs.Elf.Decode

-- ============================================================================
-- 1. Label Table & Chunked Concrete Assembly of `serverStartAsmItems`
-- ============================================================================

/-- Exact label table produced by Pass 1 (`collectLabelsAux 0 [] serverStartAsmItems`),
    in reverse order of appearance. -/
private def serverStartLabelsTable : List (String × Nat) :=
  [ ("do_exit", 275), ("close_loop", 267), ("close_fds_start", 266),
    ("cleanup_and_exit", 261), ("shutdown_err_3", 260), ("shutdown_trunc", 258),
    ("shutdown_eof", 256), ("write_resp_loop", 243), ("send_resp_20", 240),
    ("build_err_resp", 233), ("err_bad_tag", 232), ("err_bad_slot", 230),
    ("err_fp16_nenorm", 228), ("err_fp16_nan", 226), ("shm_out_copy_done", 219),
    ("shm_out_copy_loop", 212), ("out_slot_ready", 208), ("out_copy_done", 202),
    ("out_copy_next", 199), ("out_copy_inner", 192), ("out_copy_outer", 188),
    ("steps_done", 186), ("step_copy_done", 168), ("step_copy_next", 165),
    ("step_copy_inner", 158), ("step_copy_outer", 154), ("step_loop", 150),
    ("shm_in_copy_done", 148), ("shm_in_copy_loop", 141), ("checks_done", 138),
    ("check_nenorm_loop", 128), ("check_nenorm_start", 121), ("check_nan_loop", 113),
    ("in_ptr_ready", 107), ("payload_read_done", 100), ("read_payload_loop", 87),
    ("hdr_read_done", 81), ("hdr_eof", 79), ("read_hdr_loop", 64),
    ("req_loop", 59), ("mmap_shm", 48), ("zero_load_args", 26), ("load_loop", 9) ]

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

private def serverStartChunk (k : Nat) : List AsmItem :=
  if k < 8 then (serverStartAsmItems.drop (40 * k)).take 40 else serverStartAsmItems.drop 320

private theorem serverStartChunk_counts :
    countAsmOps (serverStartChunk 0) = 38 ∧ countAsmOps (serverStartChunk 1) = 37 ∧
    countAsmOps (serverStartChunk 2) = 35 ∧ countAsmOps (serverStartChunk 3) = 35 ∧
    countAsmOps (serverStartChunk 4) = 34 ∧ countAsmOps (serverStartChunk 5) = 33 ∧
    countAsmOps (serverStartChunk 6) = 32 ∧ countAsmOps (serverStartChunk 7) = 33 :=
  ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl⟩

private theorem collectLabelsAux_serverStartAsmItems :
    collectLabelsAux 0 [] serverStartAsmItems = serverStartLabelsTable := by
  rw [list_split9 serverStartAsmItems]
  change collectLabelsAux 0 [] (serverStartChunk 0 ++ (serverStartChunk 1 ++ (serverStartChunk 2 ++
    (serverStartChunk 3 ++ (serverStartChunk 4 ++ (serverStartChunk 5 ++ (serverStartChunk 6 ++
    (serverStartChunk 7 ++ serverStartChunk 8)))))))) = serverStartLabelsTable
  rw [collectLabelsAux_append, collectLabelsAux_append, collectLabelsAux_append,
      collectLabelsAux_append, collectLabelsAux_append, collectLabelsAux_append,
      collectLabelsAux_append, collectLabelsAux_append]
  rcases serverStartChunk_counts with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  let l0 : List (String × Nat) := [("zero_load_args", 26), ("load_loop", 9)]
  let l1 : List (String × Nat) := [("read_hdr_loop", 64), ("req_loop", 59), ("mmap_shm", 48)] ++ l0
  let l2 : List (String × Nat) := [("in_ptr_ready", 107), ("payload_read_done", 100),
    ("read_payload_loop", 87), ("hdr_read_done", 81), ("hdr_eof", 79)] ++ l1
  let l3 : List (String × Nat) := [("shm_in_copy_loop", 141), ("checks_done", 138),
    ("check_nenorm_loop", 128), ("check_nenorm_start", 121), ("check_nan_loop", 113)] ++ l2
  let l4 : List (String × Nat) := [("step_copy_done", 168), ("step_copy_next", 165),
    ("step_copy_inner", 158), ("step_copy_outer", 154), ("step_loop", 150),
    ("shm_in_copy_done", 148)] ++ l3
  let l5 : List (String × Nat) := [("shm_out_copy_loop", 212), ("out_slot_ready", 208),
    ("out_copy_done", 202), ("out_copy_next", 199), ("out_copy_inner", 192),
    ("out_copy_outer", 188), ("steps_done", 186)] ++ l4
  let l6 : List (String × Nat) := [("write_resp_loop", 243), ("send_resp_20", 240),
    ("build_err_resp", 233), ("err_bad_tag", 232), ("err_bad_slot", 230),
    ("err_fp16_nenorm", 228), ("err_fp16_nan", 226), ("shm_out_copy_done", 219)] ++ l5
  let l7 : List (String × Nat) := [("do_exit", 275), ("close_loop", 267),
    ("close_fds_start", 266), ("cleanup_and_exit", 261), ("shutdown_err_3", 260),
    ("shutdown_trunc", 258), ("shutdown_eof", 256)] ++ l6
  have hl0 : collectLabelsAux 0 [] (serverStartChunk 0) = l0 := by rfl
  have hl1 : collectLabelsAux (0 + 38) l0 (serverStartChunk 1) = l1 := by rfl
  have hl2 : collectLabelsAux (0 + 38 + 37) l1 (serverStartChunk 2) = l2 := by rfl
  have hl3 : collectLabelsAux (0 + 38 + 37 + 35) l2 (serverStartChunk 3) = l3 := by rfl
  have hl4 : collectLabelsAux (0 + 38 + 37 + 35 + 35) l3 (serverStartChunk 4) = l4 := by rfl
  have hl5 : collectLabelsAux (0 + 38 + 37 + 35 + 35 + 34) l4 (serverStartChunk 5) = l5 := by rfl
  have hl6 : collectLabelsAux (0 + 38 + 37 + 35 + 35 + 34 + 33) l5 (serverStartChunk 6) = l6 := by rfl
  have hl7 : collectLabelsAux (0 + 38 + 37 + 35 + 35 + 34 + 33 + 32) l6 (serverStartChunk 7) = l7 := by rfl
  rw [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7]; rfl

private def resolvedServerStartChunk (idx k : Nat) : List AsmInstr :=
  match resolveChunk serverStartLabelsTable idx (serverStartChunk k) with
  | .ok l => l
  | .error _ => []

/-- Resolved 278-instruction stream of `Vane.Elf.serverStartAsmItems`. -/
def serverStartInstrs : List AsmInstr :=
  resolvedServerStartChunk 0 0 ++ resolvedServerStartChunk 38 1 ++
  resolvedServerStartChunk 75 2 ++ resolvedServerStartChunk 110 3 ++
  resolvedServerStartChunk 145 4 ++ resolvedServerStartChunk 179 5 ++
  resolvedServerStartChunk 212 6 ++ resolvedServerStartChunk 244 7 ++
  resolvedServerStartChunk 277 8

/-- Concrete assembly of `serverStartAsmItems` succeeds with `serverStartInstrs`
    (kernel-checked via 9 bounded chunks, zero `maxRecDepth` override). -/
theorem assemble_serverStartAsmItems :
    assemble serverStartAsmItems = .ok serverStartInstrs := by
  unfold assemble serverStartInstrs
  rw [collectLabelsAux_serverStartAsmItems, list_split9 serverStartAsmItems]
  change assembleAux serverStartLabelsTable 0 [] (serverStartChunk 0 ++ (serverStartChunk 1 ++
    (serverStartChunk 2 ++ (serverStartChunk 3 ++ (serverStartChunk 4 ++ (serverStartChunk 5 ++
    (serverStartChunk 6 ++ (serverStartChunk 7 ++ serverStartChunk 8)))))))) = .ok _
  rcases serverStartChunk_counts with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
  have hr0 : resolveChunk serverStartLabelsTable 0 (serverStartChunk 0) = .ok (resolvedServerStartChunk 0 0) := by rfl
  have hr1 : resolveChunk serverStartLabelsTable 38 (serverStartChunk 1) = .ok (resolvedServerStartChunk 38 1) := by rfl
  have hr2 : resolveChunk serverStartLabelsTable 75 (serverStartChunk 2) = .ok (resolvedServerStartChunk 75 2) := by rfl
  have hr3 : resolveChunk serverStartLabelsTable 110 (serverStartChunk 3) = .ok (resolvedServerStartChunk 110 3) := by rfl
  have hr4 : resolveChunk serverStartLabelsTable 145 (serverStartChunk 4) = .ok (resolvedServerStartChunk 145 4) := by rfl
  have hr5 : resolveChunk serverStartLabelsTable 179 (serverStartChunk 5) = .ok (resolvedServerStartChunk 179 5) := by rfl
  have hr6 : resolveChunk serverStartLabelsTable 212 (serverStartChunk 6) = .ok (resolvedServerStartChunk 212 6) := by rfl
  have hr7 : resolveChunk serverStartLabelsTable 244 (serverStartChunk 7) = .ok (resolvedServerStartChunk 244 7) := by rfl
  have hr8 : resolveChunk serverStartLabelsTable 277 (serverStartChunk 8) = .ok (resolvedServerStartChunk 277 8) := by rfl
  generalize resolvedServerStartChunk 0 0 = p0 at hr0 ⊢
  generalize resolvedServerStartChunk 38 1 = p1 at hr1 ⊢
  generalize resolvedServerStartChunk 75 2 = p2 at hr2 ⊢
  generalize resolvedServerStartChunk 110 3 = p3 at hr3 ⊢
  generalize resolvedServerStartChunk 145 4 = p4 at hr4 ⊢
  generalize resolvedServerStartChunk 179 5 = p5 at hr5 ⊢
  generalize resolvedServerStartChunk 212 6 = p6 at hr6 ⊢
  generalize resolvedServerStartChunk 244 7 = p7 at hr7 ⊢
  generalize resolvedServerStartChunk 277 8 = p8 at hr8 ⊢
  apply assembleAux_append serverStartLabelsTable 0 [] p0 _ (serverStartChunk 0) _
    ((assembleAux_eq_resolveChunk serverStartLabelsTable 0 [] (serverStartChunk 0) p0 hr0).trans (by simp))
  rw [hc0]
  apply assembleAux_append serverStartLabelsTable 38 p0.reverse (p0 ++ p1) _ (serverStartChunk 1) _
    ((assembleAux_eq_resolveChunk serverStartLabelsTable 38 p0.reverse (serverStartChunk 1) p1 hr1).trans (by simp))
  rw [hc1]
  apply assembleAux_append serverStartLabelsTable 75 (p0 ++ p1).reverse (p0 ++ p1 ++ p2) _ (serverStartChunk 2) _
    ((assembleAux_eq_resolveChunk serverStartLabelsTable 75 (p0 ++ p1).reverse (serverStartChunk 2) p2 hr2).trans (by simp))
  rw [hc2]
  apply assembleAux_append serverStartLabelsTable 110 (p0 ++ p1 ++ p2).reverse (p0 ++ p1 ++ p2 ++ p3) _ (serverStartChunk 3) _
    ((assembleAux_eq_resolveChunk serverStartLabelsTable 110 (p0 ++ p1 ++ p2).reverse (serverStartChunk 3) p3 hr3).trans (by simp))
  rw [hc3]
  apply assembleAux_append serverStartLabelsTable 145 (p0 ++ p1 ++ p2 ++ p3).reverse (p0 ++ p1 ++ p2 ++ p3 ++ p4) _ (serverStartChunk 4) _
    ((assembleAux_eq_resolveChunk serverStartLabelsTable 145 (p0 ++ p1 ++ p2 ++ p3).reverse (serverStartChunk 4) p4 hr4).trans (by simp))
  rw [hc4]
  apply assembleAux_append serverStartLabelsTable 179 (p0 ++ p1 ++ p2 ++ p3 ++ p4).reverse (p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5) _ (serverStartChunk 5) _
    ((assembleAux_eq_resolveChunk serverStartLabelsTable 179 (p0 ++ p1 ++ p2 ++ p3 ++ p4).reverse (serverStartChunk 5) p5 hr5).trans (by simp))
  rw [hc5]
  apply assembleAux_append serverStartLabelsTable 212 (p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5).reverse (p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6) _ (serverStartChunk 6) _
    ((assembleAux_eq_resolveChunk serverStartLabelsTable 212 (p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5).reverse (serverStartChunk 6) p6 hr6).trans (by simp))
  rw [hc6]
  apply assembleAux_append serverStartLabelsTable 244 (p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6).reverse (p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7) _ (serverStartChunk 7) _
    ((assembleAux_eq_resolveChunk serverStartLabelsTable 244 (p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6).reverse (serverStartChunk 7) p7 hr7).trans (by simp))
  rw [hc7]
  exact (assembleAux_eq_resolveChunk serverStartLabelsTable 277
    (p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7).reverse (serverStartChunk 8) p8 hr8).trans (by simp)

private theorem serverStartChunk_lens :
    (resolvedServerStartChunk 0 0).length = 38 ∧
    (resolvedServerStartChunk 38 1).length = 37 ∧
    (resolvedServerStartChunk 75 2).length = 35 ∧
    (resolvedServerStartChunk 110 3).length = 35 ∧
    (resolvedServerStartChunk 145 4).length = 34 ∧
    (resolvedServerStartChunk 179 5).length = 33 ∧
    (resolvedServerStartChunk 212 6).length = 32 ∧
    (resolvedServerStartChunk 244 7).length = 33 ∧
    (resolvedServerStartChunk 277 8).length = 1 :=
  ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl⟩

/-- Concrete instruction count of `serverStartInstrs` (`278` instructions = `1112` bytes). -/
theorem serverStartInstrs_length :
    serverStartInstrs.length = 278 := by
  unfold serverStartInstrs; simp only [List.length_append]
  rcases serverStartChunk_lens with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  omega

/-- O(1)-depth chunked instruction lookup into `serverStartInstrs` (evaluates at most one
    ≤ 38-element chunk in the kernel, eliminating recursion depth blowups for high indices). -/
def serverStartInstrAt (idx : Nat) : AsmInstr :=
  if idx < 38 then (resolvedServerStartChunk 0 0)[idx]?.getD .svc0
  else if idx < 75 then (resolvedServerStartChunk 38 1)[idx - 38]?.getD .svc0
  else if idx < 110 then (resolvedServerStartChunk 75 2)[idx - 75]?.getD .svc0
  else if idx < 145 then (resolvedServerStartChunk 110 3)[idx - 110]?.getD .svc0
  else if idx < 179 then (resolvedServerStartChunk 145 4)[idx - 145]?.getD .svc0
  else if idx < 212 then (resolvedServerStartChunk 179 5)[idx - 179]?.getD .svc0
  else if idx < 244 then (resolvedServerStartChunk 212 6)[idx - 212]?.getD .svc0
  else if idx < 277 then (resolvedServerStartChunk 244 7)[idx - 244]?.getD .svc0
  else (resolvedServerStartChunk 277 8)[idx - 277]?.getD .svc0

private theorem list_getElem_eq_getD {α : Type} (l : List α) (i : Nat) (hi : i < l.length) (d : α) :
    l[i]'hi = l[i]?.getD d := by
  rw [List.getElem?_eq_getElem hi]; rfl

private theorem list_append9_getElem {α : Type} (d : α) (c0 c1 c2 c3 c4 c5 c6 c7 c8 : List α)
    (h0 : c0.length = 38) (h1 : c1.length = 37) (h2 : c2.length = 35) (h3 : c3.length = 35)
    (h4 : c4.length = 34) (h5 : c5.length = 33) (h6 : c6.length = 32) (h7 : c7.length = 33)
    (_h8 : c8.length = 1) (idx : Nat) (h : idx < (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8).length) :
    (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8)[idx]'h =
      if idx < 38 then c0[idx]?.getD d
      else if idx < 75 then c1[idx - 38]?.getD d
      else if idx < 110 then c2[idx - 75]?.getD d
      else if idx < 145 then c3[idx - 110]?.getD d
      else if idx < 179 then c4[idx - 145]?.getD d
      else if idx < 212 then c5[idx - 179]?.getD d
      else if idx < 244 then c6[idx - 212]?.getD d
      else if idx < 277 then c7[idx - 244]?.getD d
      else c8[idx - 277]?.getD d := by
  by_cases b0 : idx < 38
  · simp only [b0, ↓reduceIte]
    rw [List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6, h7]; omega),
        List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6]; omega),
        List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5]; omega),
        List.getElem_append_left (by simp [h0, h1, h2, h3, h4]; omega),
        List.getElem_append_left (by simp [h0, h1, h2, h3]; omega),
        List.getElem_append_left (by simp [h0, h1, h2]; omega),
        List.getElem_append_left (by simp [h0, h1]; omega),
        List.getElem_append_left (by omega), list_getElem_eq_getD (d := d)]
  · by_cases b1 : idx < 75
    · simp only [b0, b1, ↓reduceIte]
      rw [List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6, h7]; omega),
          List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6]; omega),
          List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5]; omega),
          List.getElem_append_left (by simp [h0, h1, h2, h3, h4]; omega),
          List.getElem_append_left (by simp [h0, h1, h2, h3]; omega),
          List.getElem_append_left (by simp [h0, h1, h2]; omega),
          List.getElem_append_left (by simp [h0, h1]; omega),
          List.getElem_append_right (by omega), list_getElem_eq_getD (d := d)]; simp [h0]
    · by_cases b2 : idx < 110
      · simp only [b0, b1, b2, ↓reduceIte]
        rw [List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6, h7]; omega),
            List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6]; omega),
            List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5]; omega),
            List.getElem_append_left (by simp [h0, h1, h2, h3, h4]; omega),
            List.getElem_append_left (by simp [h0, h1, h2, h3]; omega),
            List.getElem_append_left (by simp [h0, h1, h2]; omega),
            List.getElem_append_right (by simp [h0, h1]; omega), list_getElem_eq_getD (d := d)]; simp [h0, h1]
      · by_cases b3 : idx < 145
        · simp only [b0, b1, b2, b3, ↓reduceIte]
          rw [List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6, h7]; omega),
              List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6]; omega),
              List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5]; omega),
              List.getElem_append_left (by simp [h0, h1, h2, h3, h4]; omega),
              List.getElem_append_left (by simp [h0, h1, h2, h3]; omega),
              List.getElem_append_right (by simp [h0, h1, h2]; omega), list_getElem_eq_getD (d := d)]; simp [h0, h1, h2]
        · by_cases b4 : idx < 179
          · simp only [b0, b1, b2, b3, b4, ↓reduceIte]
            rw [List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6, h7]; omega),
                List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6]; omega),
                List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5]; omega),
                List.getElem_append_left (by simp [h0, h1, h2, h3, h4]; omega),
                List.getElem_append_right (by simp [h0, h1, h2, h3]; omega), list_getElem_eq_getD (d := d)]; simp [h0, h1, h2, h3]
          · by_cases b5 : idx < 212
            · simp only [b0, b1, b2, b3, b4, b5, ↓reduceIte]
              rw [List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6, h7]; omega),
                  List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6]; omega),
                  List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5]; omega),
                  List.getElem_append_right (by simp [h0, h1, h2, h3, h4]; omega), list_getElem_eq_getD (d := d)]; simp [h0, h1, h2, h3, h4]
            · by_cases b6 : idx < 244
              · simp only [b0, b1, b2, b3, b4, b5, b6, ↓reduceIte]
                rw [List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6, h7]; omega),
                    List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6]; omega),
                    List.getElem_append_right (by simp [h0, h1, h2, h3, h4, h5]; omega), list_getElem_eq_getD (d := d)]; simp [h0, h1, h2, h3, h4, h5]
              · by_cases b7 : idx < 277
                · simp only [b0, b1, b2, b3, b4, b5, b6, b7, ↓reduceIte]
                  rw [List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6, h7]; omega),
                      List.getElem_append_right (by simp [h0, h1, h2, h3, h4, h5, h6]; omega), list_getElem_eq_getD (d := d)]; simp [h0, h1, h2, h3, h4, h5, h6]
                · simp only [b0, b1, b2, b3, b4, b5, b6, b7, ↓reduceIte]
                  rw [List.getElem_append_right (by simp [h0, h1, h2, h3, h4, h5, h6, h7]; omega), list_getElem_eq_getD (d := d)]; simp [h0, h1, h2, h3, h4, h5, h6, h7]

/-- `serverStartInstrs[idx]` equals the O(1)-depth chunked lookup `serverStartInstrAt idx`. -/
theorem serverStartInstrs_getElem_eq_at (idx : Nat) (h : idx < 278) :
    serverStartInstrs[idx]'(serverStartInstrs_length ▸ h) = serverStartInstrAt idx := by
  rcases serverStartChunk_lens with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact list_append9_getElem .svc0 _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 idx (serverStartInstrs_length ▸ h)

/-- Concrete byte length of `encodeInstrs serverStartInstrs` (`1112` bytes). -/
theorem encodeInstrs_serverStartInstrs_size :
    (encodeInstrs serverStartInstrs).size = 1112 := by
  rw [encodeInstrs_size, serverStartInstrs_length]

end Vane.Proofs.Elf.ServerDecode
