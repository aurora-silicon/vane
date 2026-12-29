module

public import Vane.Elf.LlmServerEmit
public import Vane.Proofs.Elf.Plan
import all Vane.Proofs.Elf.Plan
public import Vane.Proofs.Elf.Decode
import Vane.Proofs.Elf.ServerStepComb
import all Vane.Elf.LlmServerEmit
import all Vane.Elf.LlmServerAsm
import all Vane.Proofs.Elf.Decode

import Vane.Proofs.Elf.LlmStepRulesHelpers

public section

/-!
# Persistent LLM `VaneServer` Assembly Decode Table & AArch64 Step Rules (`Vane.Proofs.Elf.LlmStepRules`)

Provides:
1. Chunked kernel-verified assembly and O(1)-depth instruction lookup (`llmServerStartInstrs`,
   `assemble_llmServerStartAsmItems`, `llmServerStartInstrAt`, `llmServerStartInstrs_getElem_eq_at`)
   for all 1,103 instructions of `Vane.Elf.llmServerStartAsmItems` (`0x400100 .. 0x40123c`).
2. Self-contained `LlmCodeLoaded` memory predicate with automatic `KeepsFrozen` and
   `write8`/`write16`/`write32`/`write64`/`writeBytes` preservation lemmas.
3. Halfword/word/doubleword memory helpers (`write16`, `write32`, `write64` readback & preservation).
4. Complete linear-size `pcAt`-indexed CPU stepping combinators over `vaneServerMachine target`
   for all 28 emitted AArch64 instructions, including the 7 newly added instructions
   (`eorReg64`, `mvn64`, `mul64`, `ldrbImm`, `strbImm`, `bl`, `ret`), `strhImm`, and `.lo`/`.ls`
   branch condition helpers.
-/

namespace Vane.Proofs.Elf.LlmStepRules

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

-- ============================================================================
-- 1. Chunked Concrete Assembly & O(1)-Depth Lookup for `llmServerStartAsmItems`
-- ============================================================================

/-- Exact instruction count of `llmServerStartAsmItems` (`1103` instructions = `4412` bytes). -/
def LLM_START_INSTR_COUNT : Nat := 1103

private def fastLookupLabel (nm : String) : Option Nat :=
  match lookupLabel nm llmStartLabelsHi with
  | some v => some v
  | none => lookupLabel nm llmStartLabelsLo

private theorem lookupLabel_append (nm : String) (xs ys : List (String × Nat)) :
    lookupLabel nm (xs ++ ys) =
      match lookupLabel nm xs with
      | some v => some v
      | none => lookupLabel nm ys := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [List.cons_append, lookupLabel]
    by_cases h : (k == nm) = true
    · simp [h]
    · simp [h, ih]

private theorem lookupLabel_table_eq_fast (nm : String) :
    lookupLabel nm llmStartLabelsTable = fastLookupLabel nm :=
  lookupLabel_append nm llmStartLabelsHi llmStartLabelsLo

private def fastResolveItem (idx : Nat) : AsmItem → Except String (Option AsmInstr)
  | .label _ => .ok none
  | .op ins => .ok (some ins)
  | .bTo tgt =>
    match fastLookupLabel tgt with
    | none => .error s!"aarch64 assembler: undefined branch target '{tgt}'"
    | some tIdx =>
      let diff : Int := (tIdx : Int) - (idx : Int)
      if diff < -(1 <<< 25) || diff >= (1 <<< 25) then
        .error s!"aarch64 assembler: B target '{tgt}' offset {diff} out of 26-bit range"
      else
        .ok (some (.b (BitVec.ofInt 26 diff)))
  | .blTo tgt =>
    match fastLookupLabel tgt with
    | none => .error s!"aarch64 assembler: undefined BL target '{tgt}'"
    | some tIdx =>
      let diff : Int := (tIdx : Int) - (idx : Int)
      if diff < -(1 <<< 25) || diff >= (1 <<< 25) then
        .error s!"aarch64 assembler: BL target '{tgt}' offset {diff} out of 26-bit range"
      else
        .ok (some (.bl (BitVec.ofInt 26 diff)))
  | .bCondTo cond tgt =>
    match fastLookupLabel tgt with
    | none => .error s!"aarch64 assembler: undefined conditional branch target '{tgt}'"
    | some tIdx =>
      let diff : Int := (tIdx : Int) - (idx : Int)
      if diff < -(1 <<< 18) || diff >= (1 <<< 18) then
        .error s!"aarch64 assembler: B.cond target '{tgt}' offset {diff} out of 19-bit range"
      else
        .ok (some (.bCond cond (BitVec.ofInt 19 diff)))
  | .cbzTo rt tgt =>
    match fastLookupLabel tgt with
    | none => .error s!"aarch64 assembler: undefined CBZ target '{tgt}'"
    | some tIdx =>
      let diff : Int := (tIdx : Int) - (idx : Int)
      if diff < -(1 <<< 18) || diff >= (1 <<< 18) then
        .error s!"aarch64 assembler: CBZ target '{tgt}' offset {diff} out of 19-bit range"
      else
        .ok (some (.cbz64 rt (BitVec.ofInt 19 diff)))
  | .cbnzTo rt tgt =>
    match fastLookupLabel tgt with
    | none => .error s!"aarch64 assembler: undefined CBNZ target '{tgt}'"
    | some tIdx =>
      let diff : Int := (tIdx : Int) - (idx : Int)
      if diff < -(1 <<< 18) || diff >= (1 <<< 18) then
        .error s!"aarch64 assembler: CBNZ target '{tgt}' offset {diff} out of 19-bit range"
      else
        .ok (some (.cbnz64 rt (BitVec.ofInt 19 diff)))

private theorem resolveItem_table_eq_fast (idx : Nat) (it : AsmItem) :
    resolveItem llmStartLabelsTable idx it = fastResolveItem idx it := by
  cases it <;> simp only [resolveItem, fastResolveItem, lookupLabel_table_eq_fast] <;> rfl

private def fastResolveChunk (idx : Nat) : List AsmItem → Except String (List AsmInstr)
  | [] => .ok []
  | item :: rest =>
    match fastResolveItem idx item with
    | .error e => .error e
    | .ok none => fastResolveChunk idx rest
    | .ok (some ins) => (fastResolveChunk (idx + 1) rest).map (ins :: ·)

private theorem resolveChunk_table_eq_fast (idx : Nat) (xs : List AsmItem) :
    resolveChunk llmStartLabelsTable idx xs = fastResolveChunk idx xs := by
  induction xs generalizing idx with
  | nil => rfl
  | cons item rest ih =>
    simp only [resolveChunk, fastResolveChunk, resolveItem_table_eq_fast]
    cases fastResolveItem idx item with
    | error _ => rfl
    | ok o =>
      cases o with
      | none => exact ih idx
      | some ins => rw [ih (idx + 1)]

private theorem collectLabelsAux_acc (idx : Nat) (acc : List (String × Nat)) (xs : List AsmItem) :
    collectLabelsAux idx acc xs = collectLabelsAux idx [] xs ++ acc := by
  induction xs generalizing idx acc with
  | nil => simp [collectLabelsAux]
  | cons x rest ih =>
    cases x with
    | label nm =>
      simp only [collectLabelsAux]
      rw [ih idx ((nm, idx) :: acc), ih idx [(nm, idx)], List.append_assoc]
      rfl
    | op _ | bTo _ | blTo _ | bCondTo _ _ | cbzTo _ _ | cbnzTo _ _ =>
      exact ih (idx + 1) acc

private def collectLabelsMeta (idx : Nat) (acc : List (String × Nat)) :
    List (Nat × Nat × Nat) → List (String × Nat)
  | [] => acc
  | (k, _, _) :: rest =>
    collectLabelsMeta (idx + countAsmOps (llmStartChunk k))
      (collectLabelsAux idx [] (llmStartChunk k) ++ acc) rest

private theorem collectLabelsAux_meta_flatten (idx : Nat) (acc : List (String × Nat))
    (ms : List (Nat × Nat × Nat)) :
    collectLabelsAux idx acc (ms.map (fun m => llmStartChunk m.1)).flatten =
      collectLabelsMeta idx acc ms := by
  induction ms generalizing idx acc with
  | nil => rfl
  | cons m rest ih =>
    rcases m with ⟨k, st, cnt⟩
    simp only [List.map_cons, List.flatten_cons, collectLabelsAux_append, collectLabelsMeta]
    have hacc : collectLabelsAux idx acc (llmStartChunk k) =
        collectLabelsAux idx [] (llmStartChunk k) ++ acc := collectLabelsAux_acc idx acc (llmStartChunk k)
    rw [hacc]
    exact ih _ _

private theorem collectLabelsAux_llmServerStartAsmItems :
    collectLabelsAux 0 [] llmServerStartAsmItems = llmStartLabelsTable := by
  rw [← llmStart_flatten]
  have hmap : (List.range 25).map llmStartChunk = llmChunkMeta.map (fun m => llmStartChunk m.1) := rfl
  rw [hmap, collectLabelsAux_meta_flatten]
  have hc0 : countAsmOps (llmStartChunk 0) = 49 := rfl
  have hc1 : countAsmOps (llmStartChunk 1) = 48 := rfl
  have hc2 : countAsmOps (llmStartChunk 2) = 48 := rfl
  have hc3 : countAsmOps (llmStartChunk 3) = 48 := rfl
  have hc4 : countAsmOps (llmStartChunk 4) = 47 := rfl
  have hc5 : countAsmOps (llmStartChunk 5) = 46 := rfl
  have hc6 : countAsmOps (llmStartChunk 6) = 45 := rfl
  have hc7 : countAsmOps (llmStartChunk 7) = 46 := rfl
  have hc8 : countAsmOps (llmStartChunk 8) = 45 := rfl
  have hc9 : countAsmOps (llmStartChunk 9) = 47 := rfl
  have hc10 : countAsmOps (llmStartChunk 10) = 41 := rfl
  have hc11 : countAsmOps (llmStartChunk 11) = 40 := rfl
  have hc12 : countAsmOps (llmStartChunk 12) = 42 := rfl
  have hc13 : countAsmOps (llmStartChunk 13) = 43 := rfl
  have hc14 : countAsmOps (llmStartChunk 14) = 40 := rfl
  have hc15 : countAsmOps (llmStartChunk 15) = 40 := rfl
  have hc16 : countAsmOps (llmStartChunk 16) = 44 := rfl
  have hc17 : countAsmOps (llmStartChunk 17) = 45 := rfl
  have hc18 : countAsmOps (llmStartChunk 18) = 44 := rfl
  have hc19 : countAsmOps (llmStartChunk 19) = 45 := rfl
  have hc20 : countAsmOps (llmStartChunk 20) = 41 := rfl
  have hc21 : countAsmOps (llmStartChunk 21) = 44 := rfl
  have hc22 : countAsmOps (llmStartChunk 22) = 44 := rfl
  have hc23 : countAsmOps (llmStartChunk 23) = 44 := rfl
  have hl0 : collectLabelsAux 0 [] (llmStartChunk 0) = [("load_loop", 20)] := rfl
  have hl1 : collectLabelsAux 49 [] (llmStartChunk 1) = [("req_loop", 96), ("mmap_shm", 85)] := rfl
  have hl2 : collectLabelsAux 97 [] (llmStartChunk 2) = [("handle_prefill", 140), ("handle_free", 113)] := rfl
  have hl3 : collectLabelsAux 145 [] (llmStartChunk 3) = [("prefill_val_ok", 183), ("prefill_val_tok_loop", 176)] := rfl
  have hl4 : collectLabelsAux 193 [] (llmStartChunk 4) =
      [("prefill_fallback_loop", 235), ("prefill_fallback_start", 233), ("prefill_chunk_loop", 204)] := rfl
  have hl5 : collectLabelsAux 240 [] (llmStartChunk 5) =
      [("handle_decode", 276), ("prefill_send_ok", 264), ("prefill_all_ok", 256), ("prefill_nan_poison", 247)] := rfl
  have hl6 : collectLabelsAux 286 [] (llmStartChunk 6) =
      [("dec_val_pos_loop", 323), ("dec_val_pos_start", 318), ("dec_val_slots_loop", 307),
       ("dec_val_slots_start", 302), ("dec_clear_seen", 297)] := rfl
  have hl7 : collectLabelsAux 331 [] (llmStartChunk 7) =
      [("dec_init_topk_loop", 374), ("dec_lm_head_start", 371), ("dec_item_loop", 342), ("dec_exec_start", 341)] := rfl
  have hl8 : collectLabelsAux 377 [] (llmStartChunk 8) =
      [("dec_copy_topk_loop", 415), ("dec_item_write_shm_ok", 398), ("dec_item_nan_lm", 395),
       ("dec_lm_loop", 382), ("dec_lm_loop_init", 380)] := rfl
  have hl9 : collectLabelsAux 422 [] (llmStartChunk 9) =
      [("dec_item_nan", 446), ("dec_item_no_logits", 435), ("dec_copy_topk_done", 424)] := rfl
  have hl10 : collectLabelsAux 469 [] (llmStartChunk 10) =
      [("shutdown_err_3", 509), ("shutdown_trunc", 507), ("shutdown_eof", 505),
       ("send_resp_and_loop", 502), ("send_err_resp", 492), ("err_bad_pos", 491),
       ("err_bad_slot", 489), ("dec_send_tokens", 477), ("dec_item_next", 475)] := rfl
  have hl11 : collectLabelsAux 510 [] (llmStartChunk 11) =
      [("fn_read_loop", 546), ("fn_read_exact", 541), ("fn_memcpy8_done", 540), ("fn_memcpy8", 533),
       ("fn_memzero8_done", 532), ("fn_memzero8", 527), ("do_exit", 524), ("close_loop", 516),
       ("close_fds_start", 515), ("cleanup_and_exit", 510)] := rfl
  have hl12 : collectLabelsAux 550 [] (llmStartChunk 12) =
      [("fn_check_nan_canon", 589), ("fn_write_ok", 587), ("fn_write_err", 585), ("fn_write_loop", 572),
       ("fn_write_exact", 569), ("fn_read_ok", 567), ("fn_read_trunc", 565), ("fn_read_eof", 561)] := rfl
  have hl13 : collectLabelsAux 592 [] (llmStartChunk 13) =
      [("topk_canon_done", 632), ("topk_loop", 624), ("fn_topk_scan_chunk", 613),
       ("fn_nan_clean", 610), ("fn_nan_found", 607), ("fn_nan_next", 603), ("fn_nan_loop", 595)] := rfl
  have hl14 : collectLabelsAux 635 [] (llmStartChunk 14) =
      [("fn_run_chunk_chain", 673), ("topk_clean", 671), ("topk_nan", 668), ("topk_next", 664),
       ("topk_store", 661), ("topk_do_shift", 656), ("topk_shift_loop", 647), ("topk_insert", 645),
       ("topk_key_done", 638), ("topk_neg_key", 636)] := rfl
  have hl15 : collectLabelsAux 675 [] (llmStartChunk 15) =
      [("chunk_buf_ptr_ok", 712), ("chunk_buf_ptr_kv", 711), ("chunk_buf_loop", 703),
       ("chunk_precopy_done", 700), ("chunk_precopy_next", 697), ("chunk_precopy_src_ok", 696),
       ("chunk_precopy_src_kv", 695), ("chunk_precopy_not_zero", 690), ("chunk_precopy_loop", 680),
       ("chunk_step_loop", 677)] := rfl
  have hl16 : collectLabelsAux 715 [] (llmStartChunk 16) =
      [("fn_pack_embed_decode", 756), ("fn_zero_kv_slot", 748), ("chunk_chain_done", 746),
       ("chunk_outcopy_loop", 738), ("chunk_out_copies", 736), ("chunk_do_exec", 719)] := rfl
  have hl17 : collectLabelsAux 759 [] (llmStartChunk 17) =
      [("pack_emb_pre_inner", 798), ("pack_emb_pre_outer", 790), ("fn_pack_embed_prefill", 777),
       ("pack_emb_dec_done", 775), ("pack_emb_dec_loop", 768)] := rfl
  have hl18 : collectLabelsAux 804 [] (llmStartChunk 18) =
      [("fn_pack_rope_prefill", 841), ("pack_rope_dec_done", 839), ("pack_rope_dec_loop", 828),
       ("fn_pack_rope_decode", 809), ("pack_emb_pre_done", 807), ("pack_emb_pre_next_t", 805)] := rfl
  have hl19 : collectLabelsAux 848 [] (llmStartChunk 19) =
      [("fn_fill_decode_mask", 884), ("pack_rope_pre_done", 882), ("pack_rope_pre_next_t", 880),
       ("pack_rope_pre_inner", 869), ("pack_rope_pre_outer", 857)] := rfl
  have hl20 : collectLabelsAux 893 [] (llmStartChunk 20) =
      [("fill_pre_mask_done", 933), ("fill_pre_mask_next_row", 930), ("fill_pre_mask_p2", 924),
       ("fill_pre_mask_p2_init", 922), ("fill_pre_mask_p1", 916), ("fill_pre_mask_row", 913),
       ("fn_fill_prefill_mask", 901), ("fill_dec_mask_done", 899), ("fill_dec_mask_loop", 893)] := rfl
  have hl21 : collectLabelsAux 934 [] (llmStartChunk 21) =
      [("fn_write_kv_prefill", 970), ("write_kv_dec_done", 968), ("write_kv_dec_next_surf", 964),
       ("write_kv_dec_head", 955), ("write_kv_dec_surf", 951), ("fn_write_kv_decode", 935)] := rfl
  have hl22 : collectLabelsAux 978 [] (llmStartChunk 22) =
      [("fn_copy_kv_to_prefill", 1012), ("write_kv_pre_done", 1010), ("write_kv_pre_next_surf", 1005),
       ("write_kv_pre_head", 996), ("write_kv_pre_surf", 992), ("write_kv_pre_rows_ok", 980)] := rfl
  have hl23 : collectLabelsAux 1022 [] (llmStartChunk 23) =
      [("fn_decode_one_core", 1056), ("copy_kv_pre_done", 1054), ("copy_kv_pre_next_surf", 1049),
       ("copy_kv_pre_head", 1040), ("copy_kv_pre_surf", 1036), ("copy_kv_pre_rows_ok", 1027)] := rfl
  have hl24 : collectLabelsAux 1066 [] (llmStartChunk 24) =
      [("dec_core_ok", 1100), ("dec_core_nan_kv", 1095), ("dec_core_nan_x", 1090),
       ("dec_core_chunk_loop", 1066)] := rfl
  simp only [llmChunkMeta, collectLabelsMeta,
    hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12,
    hc13, hc14, hc15, hc16, hc17, hc18, hc19, hc20, hc21, hc22, hc23,
    hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12,
    hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21, hl22, hl23, hl24]
  rfl

private def resolvedLlmStartChunk (k : Nat) : List AsmInstr :=
  match fastResolveChunk (llmChunkStart k) (llmStartChunk k) with
  | .ok l => l
  | .error _ => []

/-- Resolved 1,103-instruction stream of `Vane.Elf.llmServerStartAsmItems`. -/
def llmServerStartInstrs : List AsmInstr :=
  (llmChunkMeta.map (fun m => resolvedLlmStartChunk m.1)).flatten

private theorem assembleAux_of_meta (idx : Nat)
    (acc : List AsmInstr) (ms : List (Nat × Nat × Nat))
    (hMeta : ∀ m ∈ ms,
      fastResolveChunk m.2.1 (llmStartChunk m.1) = .ok (resolvedLlmStartChunk m.1) ∧
      countAsmOps (llmStartChunk m.1) = m.2.2)
    (hChain : ∀ (i : Nat) (hi : i < ms.length),
      (ms[i]'hi).2.1 = idx + ((ms.take i).map (fun m => m.2.2)).sum) :
    assembleAux llmStartLabelsTable idx acc (ms.map (fun m => llmStartChunk m.1)).flatten =
      .ok (acc.reverse ++ (ms.map (fun m => resolvedLlmStartChunk m.1)).flatten) := by
  induction ms generalizing idx acc with
  | nil => simp [assembleAux]
  | cons m rest ih =>
    rcases m with ⟨k, st, cnt⟩
    simp only [List.map_cons, List.flatten_cons]
    have h0 := hMeta (k, st, cnt) (by simp)
    have hst : st = idx := by
      have hc := hChain 0 (by simp)
      simpa using hc
    subst hst
    have hrc : resolveChunk llmStartLabelsTable st (llmStartChunk k) = .ok (resolvedLlmStartChunk k) := by
      rw [resolveChunk_table_eq_fast]; exact h0.1
    have hhead : assembleAux llmStartLabelsTable st acc (llmStartChunk k) =
        .ok (acc.reverse ++ resolvedLlmStartChunk k) :=
      assembleAux_eq_resolveChunk llmStartLabelsTable st acc (llmStartChunk k) (resolvedLlmStartChunk k) hrc
    apply assembleAux_append llmStartLabelsTable st acc (acc.reverse ++ resolvedLlmStartChunk k) _
      (llmStartChunk k) _ hhead
    rw [h0.2]
    have hrest := ih (st + cnt) (acc.reverse ++ resolvedLlmStartChunk k).reverse
      (fun m' hm' => hMeta m' (by simp [hm']))
      (fun i hi => by
        have hc := hChain (i + 1) (by simpa using Nat.succ_lt_succ hi)
        simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons] at hc
        omega)
    simpa [List.append_assoc] using hrest

/-- Concrete assembly of `llmServerStartAsmItems` succeeds with `llmServerStartInstrs`
    (kernel-checked via 25 bounded chunks, zero `maxRecDepth` override). -/
theorem assemble_llmServerStartAsmItems :
    assemble llmServerStartAsmItems = .ok llmServerStartInstrs := by
  unfold assemble llmServerStartInstrs
  rw [collectLabelsAux_llmServerStartAsmItems, ← llmStart_flatten]
  have hmap : (List.range 25).map llmStartChunk = llmChunkMeta.map (fun m => llmStartChunk m.1) := rfl
  rw [hmap]
  have hMeta : ∀ m ∈ llmChunkMeta,
      fastResolveChunk m.2.1 (llmStartChunk m.1) = .ok (resolvedLlmStartChunk m.1) ∧
      countAsmOps (llmStartChunk m.1) = m.2.2 := by
    intro m hm
    simp only [llmChunkMeta, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hChain : ∀ (i : Nat) (hi : i < llmChunkMeta.length),
      (llmChunkMeta[i]'hi).2.1 = 0 + ((llmChunkMeta.take i).map (fun m => m.2.2)).sum := by
    intro i hi
    have hlen : llmChunkMeta.length = 25 := rfl
    rw [hlen] at hi
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 |
      20 | 21 | 22 | 23 | 24 => rfl
    | _ + 25 => omega
  simpa using assembleAux_of_meta 0 [] llmChunkMeta hMeta hChain

private theorem resolvedLlmStartChunk_lens :
    ∀ m ∈ llmChunkMeta, (resolvedLlmStartChunk m.1).length = m.2.2 := by
  intro m hm
  simp only [llmChunkMeta, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Concrete instruction count of `llmServerStartInstrs` (`1103` instructions = `4412` bytes). -/
theorem llmServerStartInstrs_length :
    llmServerStartInstrs.length = LLM_START_INSTR_COUNT := by
  unfold llmServerStartInstrs
  rw [List.length_flatten, List.map_map]
  simp only [Function.comp_def]
  have hmap : llmChunkMeta.map (fun m => (resolvedLlmStartChunk m.1).length) =
      llmChunkMeta.map (fun m => m.2.2) :=
    List.map_congr_left resolvedLlmStartChunk_lens
  rw [hmap]
  rfl

private theorem resolvedLlmStartChunk_eq_lit :
    ∀ m ∈ llmChunkMeta, resolvedLlmStartChunk m.1 = resolvedLlmStartChunkLit m.1 := by
  intro m hm
  simp only [llmChunkMeta, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> rfl

/-- O(1)-depth chunked instruction lookup into `llmServerStartInstrs` (evaluates directly from
    pre-resolved literal chunks in O(1) kernel time). -/
def llmServerStartInstrAt (idx : Nat) : AsmInstr :=
  lookupLlmMeta llmChunkMeta idx

private theorem flatten_meta_getElem_eq_lookup (ms : List (Nat × Nat × Nat))
    (hlens : ∀ m ∈ ms, (resolvedLlmStartChunk m.1).length = m.2.2)
    (heqs : ∀ m ∈ ms, resolvedLlmStartChunk m.1 = resolvedLlmStartChunkLit m.1)
    (idx : Nat) (h : idx < (ms.map (fun m => resolvedLlmStartChunk m.1)).flatten.length) :
    (ms.map (fun m => resolvedLlmStartChunk m.1)).flatten[idx]'h = lookupLlmMeta ms idx := by
  induction ms generalizing idx with
  | nil => simp at h
  | cons m rest ih =>
    rcases m with ⟨k, st, len⟩
    simp only [List.map_cons, List.flatten_cons, lookupLlmMeta] at h ⊢
    have hlen : (resolvedLlmStartChunk k).length = len := hlens (k, st, len) (by simp)
    have heq : resolvedLlmStartChunk k = resolvedLlmStartChunkLit k := heqs (k, st, len) (by simp)
    by_cases hlt : idx < len
    · simp only [hlt, ↓reduceIte]
      rw [List.getElem_append_left (by omega), ← heq, List.getElem?_eq_getElem (by omega)]
      rfl
    · simp only [hlt, ↓reduceIte]
      rw [List.getElem_append_right (by omega)]
      simp only [hlen]
      exact ih (fun m' hm' => hlens m' (by simp [hm'])) (fun m' hm' => heqs m' (by simp [hm'])) (idx - len) (by rw [List.length_append, hlen] at h; omega)

/-- `llmServerStartInstrs[idx]` equals the O(1)-depth chunked lookup `llmServerStartInstrAt idx`. -/
theorem llmServerStartInstrs_getElem_eq_at (idx : Nat) (h : idx < LLM_START_INSTR_COUNT) :
    llmServerStartInstrs[idx]'(llmServerStartInstrs_length ▸ h) = llmServerStartInstrAt idx :=
  flatten_meta_getElem_eq_lookup llmChunkMeta resolvedLlmStartChunk_lens resolvedLlmStartChunk_eq_lit idx (llmServerStartInstrs_length ▸ h)

-- ============================================================================
-- 2. Halfword / Word / Doubleword Memory Preservation & Readback Helpers
-- ============================================================================

theorem write16_perm {V : Type} [VmMeta V] (m : Mem V) (addr : BitVec 64) (v : BitVec 16) (a : BitVec 64) :
    (m.write16 addr v).perm a = m.perm a := by
  unfold Mem.write16; simp only [write8_perm]

theorem write16_canWrite {V : Type} [VmMeta V] (m : Mem V) (addr : BitVec 64) (v : BitVec 16)
    (base : BitVec 64) (n : Nat) :
    (m.write16 addr v).canWrite base n = m.canWrite base n :=
  canWrite_eq_of_perm_eq (write16_perm m addr v)

theorem write16_canRead_of_canRead (m : Mem LinuxVmMeta) (addr : BitVec 64) (v : BitVec 16)
    (base : BitVec 64) (n : Nat) (hr : m.canRead base n = true) :
    (m.write16 addr v).canRead base n = true := by
  unfold Mem.write16
  exact write8_canRead_of_canRead _ _ _ _ _ (write8_canRead_of_canRead _ _ _ _ _ hr)

theorem write16_cells_of_frozen {V : Type} [VmMeta V] (m : Mem V) {addr a : BitVec 64} (v : BitVec 16)
    (hw : m.canWrite addr 2 = true) (hfr : m.Frozen a) :
    (m.write16 addr v).cells a = m.cells a := by
  unfold Mem.write16
  simp only [BitVec.add_zero]
  rcases canWrite_split hw with ⟨h0, h1⟩
  have hfr1 : (m.write8 addr (v.extractLsb' 0 8)).Frozen a := by
    unfold Mem.Frozen at hfr ⊢; rw [write8_perm]; exact hfr
  have hw1 : (m.write8 addr (v.extractLsb' 0 8)).canWrite (addr + 1#64) 1 = true := by
    rw [write8_canWrite]; exact h1
  exact (write8_cells_of_frozen _ _ hw1 hfr1).trans (write8_cells_of_frozen m _ h0 hfr)

theorem keepsFrozen_write16_of_canWrite {V : Type} [VmMeta V] (m : Mem V) {addr : BitVec 64} (v : BitVec 16)
    (hw : m.canWrite addr 2 = true) :
    m.KeepsFrozen (m.write16 addr v) := by
  intro a hfr
  have hc := write16_cells_of_frozen m v hw hfr
  exact ⟨by unfold Mem.read8; rw [hc], by unfold Mem.perm; rw [hc], by unfold Mem.vmMeta; rw [hc]⟩

theorem read8_write16_ne (m : Arm64.Memory) {addr a : BitVec 64} (v : BitVec 16)
    (h : ∀ k < 2, a ≠ addr + BitVec.ofNat 64 k) :
    (m.write16 addr v).read8 a = m.read8 a := by
  unfold Mem.write16
  rw [write8_read8_ne _ (h 1 (by omega)), write8_read8_ne _ (by simpa using h 0 (by omega))]

theorem read8_write16_at (m : Arm64.Memory) (addr : BitVec 64) (v : BitVec 16) {k : Nat} (hk : k < 2) :
    (m.write16 addr v).read8 (addr + BitVec.ofNat 64 k) = v.extractLsb' (8 * k) 8 := by
  unfold Mem.write16
  match k with
  | 0 =>
    simp only [Nat.mul_zero, BitVec.add_zero]
    rw [write8_read8_ne _ (by simp), write8_read8_self]
  | 1 => rw [write8_read8_self]
  | _ + 2 => omega

theorem read16_write16_self (m : Arm64.Memory) (addr : BitVec 64) (v : BitVec 16) :
    (m.write16 addr v).read16 addr = v := by
  unfold Mem.read16
  rw [read8_write16_at m addr v (k := 0) (by omega),
      read8_write16_at m addr v (k := 1) (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h8 : i < 8
  · simp [h8]
  · simp [h8, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]

theorem read16_eq_of_read8 {m1 m2 : Arm64.Memory} {addr : BitVec 64}
    (h : ∀ k < 2, m1.read8 (addr + BitVec.ofNat 64 k) = m2.read8 (addr + BitVec.ofNat 64 k)) :
    m1.read16 addr = m2.read16 addr := by
  unfold Mem.read16
  rw [h 0 (by omega), h 1 (by omega)]

theorem write32_perm {V : Type} [VmMeta V] (m : Mem V) (addr : BitVec 64) (v : BitVec 32) (a : BitVec 64) :
    (m.write32 addr v).perm a = m.perm a := by
  unfold Mem.write32; simp only [write8_perm]

theorem write32_canWrite {V : Type} [VmMeta V] (m : Mem V) (addr : BitVec 64) (v : BitVec 32)
    (base : BitVec 64) (n : Nat) :
    (m.write32 addr v).canWrite base n = m.canWrite base n :=
  canWrite_eq_of_perm_eq (write32_perm m addr v)

theorem write32_canRead_of_canRead (m : Mem LinuxVmMeta) (addr : BitVec 64) (v : BitVec 32)
    (base : BitVec 64) (n : Nat) (hr : m.canRead base n = true) :
    (m.write32 addr v).canRead base n = true := by
  unfold Mem.write32
  exact write8_canRead_of_canRead _ _ _ _ _ (write8_canRead_of_canRead _ _ _ _ _
    (write8_canRead_of_canRead _ _ _ _ _ (write8_canRead_of_canRead _ _ _ _ _ hr)))

theorem keepsFrozen_write32_of_canWrite {V : Type} [VmMeta V] (m : Mem V) {addr : BitVec 64} (v : BitVec 32)
    (hw : m.canWrite addr 4 = true) :
    m.KeepsFrozen (m.write32 addr v) := by
  intro a hfr
  have hc := write32_cells_of_frozen m v hw hfr
  exact ⟨by unfold Mem.read8; rw [hc], by unfold Mem.perm; rw [hc], by unfold Mem.vmMeta; rw [hc]⟩

theorem read8_write32_at (m : Arm64.Memory) (addr : BitVec 64) (v : BitVec 32) {k : Nat} (hk : k < 4) :
    (m.write32 addr v).read8 (addr + BitVec.ofNat 64 k) = v.extractLsb' (8 * k) 8 := by
  have hne : ∀ i j : Nat, i < 4 → j < 4 → i ≠ j → addr + BitVec.ofNat 64 i ≠ addr + BitVec.ofNat 64 j :=
    fun i j hi hj hneq => bv64_add_ofNat_ne (by omega) (by omega) hneq
  unfold Mem.write32
  match k with
  | 0 =>
    simp only [Nat.mul_zero, BitVec.add_zero]
    rw [write8_read8_ne _ (by simp), write8_read8_ne _ (by simp),
        write8_read8_ne _ (by simp), write8_read8_self]
  | 1 =>
    rw [write8_read8_ne _ (hne 1 3 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 1 2 (by omega) (by omega) (by omega)),
        write8_read8_self]
  | 2 =>
    rw [write8_read8_ne _ (hne 2 3 (by omega) (by omega) (by omega)),
        write8_read8_self]
  | 3 => rw [write8_read8_self]
  | _ + 4 => omega

theorem read32_write32_self (m : Arm64.Memory) (addr : BitVec 64) (v : BitVec 32) :
    (m.write32 addr v).read32 addr = v := by
  unfold Mem.read32
  rw [read8_write32_at m addr v (k := 0) (by omega),
      read8_write32_at m addr v (k := 1) (by omega),
      read8_write32_at m addr v (k := 2) (by omega),
      read8_write32_at m addr v (k := 3) (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h8 : i < 8
  · simp [h8]
  · by_cases h16 : i < 16
    · simp [h8, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · by_cases h24 : i < 24
      · simp [h8, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega, show 16 + (i - 8 - 8) = i by omega]
      · simp [h8, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
          show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]

theorem write64_perm {V : Type} [VmMeta V] (m : Mem V) (addr : BitVec 64) (v : BitVec 64) (a : BitVec 64) :
    (m.write64 addr v).perm a = m.perm a := by
  unfold Mem.write64; simp only [write8_perm]

theorem write64_canWrite {V : Type} [VmMeta V] (m : Mem V) (addr : BitVec 64) (v : BitVec 64)
    (base : BitVec 64) (n : Nat) :
    (m.write64 addr v).canWrite base n = m.canWrite base n :=
  canWrite_eq_of_perm_eq (write64_perm m addr v)

theorem write64_canRead_of_canRead (m : Mem LinuxVmMeta) (addr : BitVec 64) (v : BitVec 64)
    (base : BitVec 64) (n : Nat) (hr : m.canRead base n = true) :
    (m.write64 addr v).canRead base n = true := by
  unfold Mem.write64
  exact write8_canRead_of_canRead _ _ _ _ _ (write8_canRead_of_canRead _ _ _ _ _
    (write8_canRead_of_canRead _ _ _ _ _ (write8_canRead_of_canRead _ _ _ _ _
      (write8_canRead_of_canRead _ _ _ _ _ (write8_canRead_of_canRead _ _ _ _ _
        (write8_canRead_of_canRead _ _ _ _ _ (write8_canRead_of_canRead _ _ _ _ _ hr)))))))

theorem keepsFrozen_write64_of_canWrite {V : Type} [VmMeta V] (m : Mem V) {addr : BitVec 64} (v : BitVec 64)
    (hw : m.canWrite addr 8 = true) :
    m.KeepsFrozen (m.write64 addr v) := by
  intro a hfr
  have hc := write64_cells_of_frozen m v hw hfr
  exact ⟨by unfold Mem.read8; rw [hc], by unfold Mem.perm; rw [hc], by unfold Mem.vmMeta; rw [hc]⟩

theorem keepsFrozen_writeBytes_of_canWrite {V : Type} [VmMeta V] (m : Mem V) {addr : BitVec 64}
    (bs : List (BitVec 8)) (hw : m.canWrite addr bs.length = true) :
    m.KeepsFrozen (m.writeBytes addr bs) := by
  intro a hfr
  have hc := writeBytes_cells_of_frozen m bs hw hfr
  exact ⟨by unfold Mem.read8; rw [hc], by unfold Mem.perm; rw [hc], by unfold Mem.vmMeta; rw [hc]⟩

-- ============================================================================
-- 3. `LlmCodeLoaded` Memory Predicate & Preservation
-- ============================================================================

/-- Memory `m` holds the frozen RX code stream of `llmServerStartInstrs` at `ENTRY_VADDR`
    (`0x400100 .. 0x40123c`). -/
structure LlmCodeLoaded (m : Arm64.Memory) : Prop where
  fetch : ∀ idx < LLM_START_INSTR_COUNT,
    baseCpuProgram.fetchMem m (pcAt idx) = some (asmInstrToArm64 (llmServerStartInstrAt idx))
  frozen : ∀ off < 4 * LLM_START_INSTR_COUNT,
    m.Frozen (BitVec.ofNat 64 (ENTRY_VADDR + off))

theorem LlmCodeLoaded.of_keepsFrozen {m m' : Arm64.Memory}
    (hc : LlmCodeLoaded m) (hk : m.KeepsFrozen m') : LlmCodeLoaded m' where
  fetch idx hidx := by
    rw [fetchMem_eq_of_frozen_bytes hk (fun k hk4 => ?_)]
    · exact hc.fetch idx hidx
    · have haddr : pcAt idx + BitVec.ofNat 64 k = BitVec.ofNat 64 (ENTRY_VADDR + (4 * idx + k)) := by
        unfold pcAt; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_assoc]
      rw [haddr]
      exact hc.frozen (4 * idx + k) (by unfold LLM_START_INSTR_COUNT at hidx ⊢; omega)
  frozen off hoff := by
    have hfr := hc.frozen off hoff
    unfold Mem.Frozen at hfr ⊢
    rw [(hk _ hfr).2.1]
    exact hfr

theorem LlmCodeLoaded.write8 {m : Arm64.Memory} (hc : LlmCodeLoaded m) {addr : BitVec 64}
    (b : BitVec 8) (hw : m.canWrite addr 1 = true) : LlmCodeLoaded (m.write8 addr b) :=
  hc.of_keepsFrozen (keepsFrozen_write8_of_canWrite m b hw)

theorem LlmCodeLoaded.write16 {m : Arm64.Memory} (hc : LlmCodeLoaded m) {addr : BitVec 64}
    (v : BitVec 16) (hw : m.canWrite addr 2 = true) : LlmCodeLoaded (m.write16 addr v) :=
  hc.of_keepsFrozen (keepsFrozen_write16_of_canWrite m v hw)

theorem LlmCodeLoaded.write32 {m : Arm64.Memory} (hc : LlmCodeLoaded m) {addr : BitVec 64}
    (v : BitVec 32) (hw : m.canWrite addr 4 = true) : LlmCodeLoaded (m.write32 addr v) :=
  hc.of_keepsFrozen (keepsFrozen_write32_of_canWrite m v hw)

theorem LlmCodeLoaded.write64 {m : Arm64.Memory} (hc : LlmCodeLoaded m) {addr : BitVec 64}
    (v : BitVec 64) (hw : m.canWrite addr 8 = true) : LlmCodeLoaded (m.write64 addr v) :=
  hc.of_keepsFrozen (keepsFrozen_write64_of_canWrite m v hw)

theorem LlmCodeLoaded.writeBytes {m : Arm64.Memory} (hc : LlmCodeLoaded m) {addr : BitVec 64}
    (bs : List (BitVec 8)) (hw : m.canWrite addr bs.length = true) : LlmCodeLoaded (m.writeBytes addr bs) :=
  hc.of_keepsFrozen (keepsFrozen_writeBytes_of_canWrite m bs hw)

theorem LlmCodeLoaded.fetch_eq {m : Arm64.Memory} (hc : LlmCodeLoaded m) {idx : Nat} {inst : Instr}
    (hidx : idx < LLM_START_INSTR_COUNT) (heq : asmInstrToArm64 (llmServerStartInstrAt idx) = inst) :
    baseCpuProgram.fetchMem m (pcAt idx) = some inst :=
  heq ▸ hc.fetch idx hidx

-- ============================================================================
-- 4. Unsigned `.lo` (`.CC`) & `.ls` (`.LS`) Comparison Condition Helpers
-- ============================================================================

theorem condHolds_lo_after_cmp64 (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat < y.toNat) :=
  (condHolds_after_cmp64 x y).2.2.2.1

theorem condHolds_ls_after_cmp64 (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) :=
  (condHolds_after_cmp64 x y).2.2.2.2.2

theorem condHolds_hi_after_cmp64 (x y : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) :=
  (condHolds_after_cmp64 x y).2.2.2.2.1

theorem condHolds_hs_after_cmp64 (x y : BitVec 64) :
    ConditionHolds .CS (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat ≤ x.toNat) :=
  (condHolds_after_cmp64 x y).2.2.1

-- ============================================================================
-- 5. Complete `pcAt`-Indexed CPU Instruction Stepping Combinators (`LlmCodeLoaded`)
-- ============================================================================

theorem ls_movz {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd : Reg) (imm16 : BitVec 16) (hw : Nat) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : LlmCodeLoaded cpu.mem)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < LLM_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (llmServerStartInstrAt idx) = .moveWide .W64 .MOVZ rd imm16 hw := by rfl)
    (hv : imm16.zeroExtend 64 <<< hw = v := by decide) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execMoveWide, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hv] using hnext

theorem ls_movk {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd : Reg) (imm16 : BitVec 16) (hw : Nat) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : LlmCodeLoaded cpu.mem)
    (hval : (cpu.readReg64 rd &&& ~~~(0xffff#64 <<< hw)) ||| (imm16.zeroExtend 64 <<< hw) = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < LLM_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (llmServerStartInstrAt idx) = .moveWide .W64 .MOVK rd imm16 hw := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execMoveWide, CpuState.readReg, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hval] using hnext

theorem ls_movn {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd : Reg) (imm16 : BitVec 16) (hw : Nat) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : LlmCodeLoaded cpu.mem)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < LLM_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (llmServerStartInstrAt idx) = .moveWide .W64 .MOVN rd imm16 hw := by rfl)
    (hv : ~~~(imm16.zeroExtend 64 <<< hw) = v := by decide) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execMoveWide, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hv] using hnext

theorem ls_movReg {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rm : Reg) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : LlmCodeLoaded cpu.mem)
    (hrm : cpu.readReg64 rm = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < LLM_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (llmServerStartInstrAt idx) = .logicalShift .W64 .ORR rd .xzr rm .LSL 0 := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execLogicalShift, evalLogical, shiftVal, shift64,
    CpuState.readReg, show cpu.readReg64 .xzr = 0#64 from rfl, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hrm] using hnext

theorem ls_addImm {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rn : Reg) (imm12 : BitVec 12) (shift12 : Bool) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : LlmCodeLoaded cpu.mem)
    (hval : cpu.readReg64 rn + (if shift12 then imm12.zeroExtend 64 <<< 12 else imm12.zeroExtend 64) = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < LLM_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (llmServerStartInstrAt idx) = .addSubImm .W64 .ADD rd rn imm12 shift12 := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execAddSubImm, evalAddSub, addWithCarry64_res_add,
    CpuState.readReg, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hval] using hnext

theorem ls_subImm {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rn : Reg) (imm12 : BitVec 12) (shift12 : Bool) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : LlmCodeLoaded cpu.mem)
    (hval : cpu.readReg64 rn - (if shift12 then imm12.zeroExtend 64 <<< 12 else imm12.zeroExtend 64) = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < LLM_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (llmServerStartInstrAt idx) = .addSubImm .W64 .SUB rd rn imm12 shift12 := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execAddSubImm, evalAddSub, addWithCarry64_res_sub,
    CpuState.readReg, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hval] using hnext

theorem ls_addRegLsl {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rn rm : Reg) (sh : Nat) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : LlmCodeLoaded cpu.mem)
    (hval : cpu.readReg64 rn + (cpu.readReg64 rm <<< (sh % 64)) = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < LLM_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (llmServerStartInstrAt idx) = .addSubShift .W64 .ADD rd rn rm .LSL sh := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execAddSubShift, evalAddSub, shiftVal, shift64, addWithCarry64_res_add,
    CpuState.readReg, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hval] using hnext

theorem ls_subReg {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rn rm : Reg) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : LlmCodeLoaded cpu.mem)
    (hval : cpu.readReg64 rn - cpu.readReg64 rm = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < LLM_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (llmServerStartInstrAt idx) = .addSubShift .W64 .SUB rd rn rm .LSL 0 := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execAddSubShift, evalAddSub, shiftVal, shift64, addWithCarry64_res_sub,
    CpuState.readReg, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hval] using hnext

theorem ls_andReg {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rn rm : Reg) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : LlmCodeLoaded cpu.mem)
    (hval : cpu.readReg64 rn &&& cpu.readReg64 rm = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < LLM_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (llmServerStartInstrAt idx) = .logicalShift .W64 .AND rd rn rm .LSL 0 := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execLogicalShift, evalLogical, shiftVal, shift64,
    CpuState.readReg, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hval] using hnext

/-- Step rule for `eorReg64` (`EOR Xd, Xn, Xm`). -/
theorem ls_eorReg {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rn rm : Reg) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : LlmCodeLoaded cpu.mem)
    (hval : cpu.readReg64 rn ^^^ cpu.readReg64 rm = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < LLM_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (llmServerStartInstrAt idx) = .logicalShift .W64 .EOR rd rn rm .LSL 0 := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execLogicalShift, evalLogical, shiftVal, shift64,
    CpuState.readReg, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hval] using hnext

/-- Step rule for `mvn64` (`ORN Xd, XZR, Xm`). -/
theorem ls_mvn {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rm : Reg) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : LlmCodeLoaded cpu.mem)
    (hval : ~~~(cpu.readReg64 rm) = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < LLM_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (llmServerStartInstrAt idx) = .logicalShift .W64 .ORN rd .xzr rm .LSL 0 := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execLogicalShift, evalLogical, shiftVal, shift64,
    CpuState.readReg, show cpu.readReg64 .xzr = 0#64 from rfl, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hval] using hnext

/-- Step rule for `mul64` (`MADD Xd, Xn, Xm, XZR`). -/
theorem ls_mul {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rn rm : Reg) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : LlmCodeLoaded cpu.mem)
    (hval : cpu.readReg64 rn * cpu.readReg64 rm = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < LLM_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (llmServerStartInstrAt idx) = .dataProc3 .W64 .MADD rd rn rm .xzr := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execDataProc3,
    show cpu.readReg64 .xzr = 0#64 from rfl, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hval] using hnext

theorem ls_cmpImm {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rn : Reg) (imm12 : BitVec 12) (shift12 : Bool)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : LlmCodeLoaded cpu.mem)
    (hnext : VaneServerStepReachesTrace target done
      ⟨(cpu.setPState (AddWithCarry64 (cpu.readReg64 rn) (~~~(if shift12 then imm12.zeroExtend 64 <<< 12 else imm12.zeroExtend 64)) true).2).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < LLM_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (llmServerStartInstrAt idx) = .addSubImm .W64 .SUBS .xzr rn imm12 shift12 := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.writeReg,
    CpuState.writeReg64, CpuState.setPState, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4] using hnext

theorem ls_cmpReg {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rn rm : Reg)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : LlmCodeLoaded cpu.mem)
    (hnext : VaneServerStepReachesTrace target done
      ⟨(cpu.setPState (AddWithCarry64 (cpu.readReg64 rn) (~~~(cpu.readReg64 rm)) true).2).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < LLM_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (llmServerStartInstrAt idx) = .addSubShift .W64 .SUBS .xzr rn rm .LSL 0 := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execAddSubShift, evalAddSub, shiftVal, shift64,
    CpuState.readReg, CpuState.writeReg, CpuState.writeReg64, CpuState.setPState, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4] using hnext

theorem ls_ldr64 {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt rn : Reg) (off addr v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : LlmCodeLoaded cpu.mem)
    (haddr : cpu.readReg64 rn + off = addr)
    (hrd : cpu.mem.canRead addr 8 = true) (hval : cpu.mem.read64 addr = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rt v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < LLM_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (llmServerStartInstrAt idx) = .ldr .W64 .X64 false rt (.Offset rn off) := by rfl)
    (hsp : checkRegSPAligned cpu rn = true := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Mem.readSized, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4,
    hsp, haddr, hrd, hval] using hnext

theorem ls_str64 {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt rn : Reg) (off addr v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : LlmCodeLoaded cpu.mem)
    (haddr : cpu.readReg64 rn + off = addr) (hval : cpu.readReg64 rt = v)
    (hwr : cpu.mem.canWrite addr 8 = true)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.setMem (cpu.mem.write64 addr v)).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < LLM_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (llmServerStartInstrAt idx) = .str .X64 rt (.Offset rn off) := by rfl)
    (hsp : checkRegSPAligned cpu rn = true := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Mem.writeSized, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hsp, haddr, hval, hwr] using hnext

theorem ls_ldr32 {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt rn : Reg) (off addr : BitVec 64) (v : BitVec 32)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : LlmCodeLoaded cpu.mem)
    (haddr : cpu.readReg64 rn + off = addr)
    (hrd : cpu.mem.canRead addr 4 = true) (hval : cpu.mem.read32 addr = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rt (v.zeroExtend 64)).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < LLM_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (llmServerStartInstrAt idx) = .ldr .W32 .W32 false rt (.Offset rn off) := by rfl)
    (hsp : checkRegSPAligned cpu rn = true := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  have htrunc : ((v.zeroExtend 64).truncate 32).zeroExtend 64 = v.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq; simp
  simpa [execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Mem.readSized, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4,
    hsp, haddr, hrd, hval, htrunc] using hnext

theorem ls_str32 {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt rn : Reg) (off addr : BitVec 64) (v : BitVec 32)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : LlmCodeLoaded cpu.mem)
    (haddr : cpu.readReg64 rn + off = addr) (hval : (cpu.readReg64 rt).truncate 32 = v)
    (hwr : cpu.mem.canWrite addr 4 = true)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.setMem (cpu.mem.write32 addr v)).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < LLM_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (llmServerStartInstrAt idx) = .str .W32 rt (.Offset rn off) := by rfl)
    (hsp : checkRegSPAligned cpu rn = true := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Mem.writeSized, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hsp, haddr, hval, hwr] using hnext

theorem ls_ldrh {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt rn : Reg) (off addr : BitVec 64) (v : BitVec 16)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : LlmCodeLoaded cpu.mem)
    (haddr : cpu.readReg64 rn + off = addr)
    (hrd : cpu.mem.canRead addr 2 = true) (hval : cpu.mem.read16 addr = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rt (v.zeroExtend 64)).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < LLM_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (llmServerStartInstrAt idx) = .ldr .W32 .H16 false rt (.Offset rn off) := by rfl)
    (hsp : checkRegSPAligned cpu rn = true := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  have htrunc : ((v.zeroExtend 64).truncate 32).zeroExtend 64 = v.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq; simp
  simpa [execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Mem.readSized, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4,
    hsp, haddr, hrd, hval, htrunc] using hnext

/-- Step rule for `strhImm` (`STRH Wt, [Xn, #imm]`). -/
theorem ls_strh {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt rn : Reg) (off addr : BitVec 64) (v : BitVec 16)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : LlmCodeLoaded cpu.mem)
    (haddr : cpu.readReg64 rn + off = addr) (hval : (cpu.readReg64 rt).truncate 16 = v)
    (hwr : cpu.mem.canWrite addr 2 = true)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.setMem (cpu.mem.write16 addr v)).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < LLM_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (llmServerStartInstrAt idx) = .str .H16 rt (.Offset rn off) := by rfl)
    (hsp : checkRegSPAligned cpu rn = true := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Mem.writeSized, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hsp, haddr, hval, hwr] using hnext

/-- Step rule for `ldrbImm` (`LDRB Wt, [Xn, #imm]`). -/
theorem ls_ldrb {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt rn : Reg) (off addr : BitVec 64) (v : BitVec 8)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : LlmCodeLoaded cpu.mem)
    (haddr : cpu.readReg64 rn + off = addr)
    (hrd : cpu.mem.canRead addr 1 = true) (hval : cpu.mem.read8 addr = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rt (v.zeroExtend 64)).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < LLM_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (llmServerStartInstrAt idx) = .ldr .W32 .B8 false rt (.Offset rn off) := by rfl)
    (hsp : checkRegSPAligned cpu rn = true := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  have htrunc : ((v.zeroExtend 64).truncate 32).zeroExtend 64 = v.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq; simp
  simpa [execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Mem.readSized, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4,
    hsp, haddr, hrd, hval, htrunc] using hnext

/-- Step rule for `strbImm` (`STRB Wt, [Xn, #imm]`). -/
theorem ls_strb {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt rn : Reg) (off addr : BitVec 64) (v : BitVec 8)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : LlmCodeLoaded cpu.mem)
    (haddr : cpu.readReg64 rn + off = addr) (hval : (cpu.readReg64 rt).truncate 8 = v)
    (hwr : cpu.mem.canWrite addr 1 = true)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.setMem (cpu.mem.write8 addr v)).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < LLM_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (llmServerStartInstrAt idx) = .str .B8 rt (.Offset rn off) := by rfl)
    (hsp : checkRegSPAligned cpu rn = true := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Mem.writeSized, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hsp, haddr, hval, hwr] using hnext

theorem ls_b {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx dst : Nat) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : LlmCodeLoaded cpu.mem)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC (pcAt dst), dev⟩ tr)
    (hidx : idx < LLM_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (llmServerStartInstrAt idx) = .b off := by rfl)
    (hdst : pcAt idx + off = pcAt dst := by decide) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, hpc, hdst] using hnext

/-- Step rule for `bl` (`BL #imm26`): sets `x30 := pcAt (idx + 1)` and `pc := pcAt dst`. -/
theorem ls_bl {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx dst : Nat) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : LlmCodeLoaded cpu.mem)
    (hnext : VaneServerStepReachesTrace target done
      ⟨(cpu.writeReg64 (.gpr 30#5) (pcAt (idx + 1))).setPC (pcAt dst), dev⟩ tr)
    (hidx : idx < LLM_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (llmServerStartInstrAt idx) = .bl off := by rfl)
    (hdst : pcAt idx + off = pcAt dst := by decide) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, CpuState.setPC, hpc, pcAt_add4, hdst] using hnext

/-- Step rule for `ret` (`RET X30`): jumps to `cpu.readReg64 (.gpr 30#5)`. -/
theorem ls_ret {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (retPc : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : LlmCodeLoaded cpu.mem)
    (hlr : cpu.readReg64 (.gpr 30#5) = retPc)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC retPc, dev⟩ tr)
    (hidx : idx < LLM_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (llmServerStartInstrAt idx) = .ret (.gpr 30#5) := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, hlr] using hnext

theorem ls_bCond_true {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx dst : Nat) (cond : CondCode) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : LlmCodeLoaded cpu.mem)
    (hcond : ConditionHolds cond cpu.pstate = true)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC (pcAt dst), dev⟩ tr)
    (hidx : idx < LLM_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (llmServerStartInstrAt idx) = .bCond cond off := by rfl)
    (hdst : pcAt idx + off = pcAt dst := by decide) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, hcond, hpc, hdst] using hnext

theorem ls_bCond_false {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (cond : CondCode) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : LlmCodeLoaded cpu.mem)
    (hcond : ConditionHolds cond cpu.pstate = false)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < LLM_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (llmServerStartInstrAt idx) = .bCond cond off := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, hcond, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4] using hnext

theorem ls_cbz_true {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx dst : Nat) (rt : Reg) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : LlmCodeLoaded cpu.mem)
    (hz : cpu.readReg64 rt = 0#64)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC (pcAt dst), dev⟩ tr)
    (hidx : idx < LLM_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (llmServerStartInstrAt idx) = .cbz .W64 false rt off := by rfl)
    (hdst : pcAt idx + off = pcAt dst := by decide) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, CpuState.readReg, hz, hpc, hdst] using hnext

theorem ls_cbz_false {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt : Reg) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : LlmCodeLoaded cpu.mem)
    (hnz : cpu.readReg64 rt ≠ 0#64)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < LLM_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (llmServerStartInstrAt idx) = .cbz .W64 false rt off := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, CpuState.readReg, beq_false_of_ne hnz, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4] using hnext

theorem ls_cbnz_true {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx dst : Nat) (rt : Reg) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : LlmCodeLoaded cpu.mem)
    (hnz : cpu.readReg64 rt ≠ 0#64)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC (pcAt dst), dev⟩ tr)
    (hidx : idx < LLM_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (llmServerStartInstrAt idx) = .cbz .W64 true rt off := by rfl)
    (hdst : pcAt idx + off = pcAt dst := by decide) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, CpuState.readReg, hnz, hpc, hdst] using hnext

theorem ls_cbnz_false {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt : Reg) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx) (hcode : LlmCodeLoaded cpu.mem)
    (hz : cpu.readReg64 rt = 0#64)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC (pcAt (idx + 1)), dev⟩ tr)
    (hidx : idx < LLM_START_INSTR_COUNT := by decide)
    (heq : asmInstrToArm64 (llmServerStartInstrAt idx) = .cbz .W64 true rt off := by rfl) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply srv_reaches_det_cpu hrun (hpc ▸ hcode.fetch_eq hidx heq) (by intro h; cases h)
  simpa [execInstPure, CpuState.readReg, hz, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4] using hnext

end Vane.Proofs.Elf.LlmStepRules
