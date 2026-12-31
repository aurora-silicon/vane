module

import Vane.Proofs.Elf.Llm.Layout.Seg0
import all Vane.Proofs.Elf.Llm.StepRules
import Vane.Proofs.Elf.Core.Loader
public import Vane.Proofs.Elf.Llm.Layout.Bundle
public section

/-!
# Persistent LLM Server ELF64 Layout & 16 KiB Page Safety (`Vane.Proofs.Elf.LlmLayout`)

Top-level layout entry points: `llmSeg0Region`, `llmSeg1Region`, `llmElfImage`,
`llmElfImage_wellFormed`, `llmElfImage_parse`, `llmElf_check16KPageSafe`, and
`compileLlmToServerElf_elf16KPageSafe : Elf16KPageSafe srv.elfBytes`.
`.rodata` descriptors live in `LlmLayoutRodata`, `.bss` bounds in
`LlmLayoutBss`, the bundle witness in `LlmLayoutBundle`, and Segment 0
assembly in `LlmLayoutSeg0`, all re-exported here.
-/

namespace Vane.Proofs.Elf.LlmLayout

open AsmCore
open AsmCore.Process
open Arm64
open Arm64.Process
open Vane.Elf
open Vane.Spec
open Vane.Spec.VaneMachine
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Loader

-- ============================================================================
-- 4. ELF64 Parse & Apple Silicon 16 KiB Page Safety (`Elf16KPageSafe`)
-- ============================================================================

private def CompiledLlmLayout.toTwoSeg {spec buf srv} (L : CompiledLlmLayout spec buf srv) :
    TwoSegElfLayout srv.elfBytes where
  seg0Len := L.seg0Len
  seg1Vaddr := L.seg1Vaddr
  seg1MemSz := L.seg1MemSz
  totalBssUsed := L.bundle.bss.totalBssUsed
  elfBytes_len := by rw [L.elfBytes_eq, baBytes_length, L.buf_size]
  seg0Len_ge := by have := L.seg0Len_ge_hdr; have : LLM_CFG_OFFSET = 0x4000 := rfl; omega
  seg1Vaddr_eq := L.seg1Vaddr_eq
  seg1MemSz_eq := L.seg1MemSz_eq
  userEnd_le := L.userEnd_le
  ehdr_at := L.ehdr_at
  phdr0_at := L.phdr0_at
  phdr1_at := L.phdr1_at

def llmSeg0Region {spec buf srv} (L : CompiledLlmLayout spec buf srv) : Snapshot.Region :=
  twoSegSeg0Region srv.elfBytes L.seg0Len

def llmSeg1Region {spec buf srv} (L : CompiledLlmLayout spec buf srv) : Snapshot.Region :=
  twoSegSeg1Region L.seg1Vaddr L.seg1MemSz

def llmElfImage {spec buf srv} (L : CompiledLlmLayout spec buf srv) : ElfImage :=
  twoSegElfImage srv.elfBytes L.seg0Len L.seg1Vaddr L.seg1MemSz

theorem llmSeg0Region_length {spec buf srv} (L : CompiledLlmLayout spec buf srv) :
    (llmSeg0Region L).bytes.length = pageAlignUp (SEG0_VADDR + L.seg0Len) - SEG0_VADDR :=
  twoSegSeg0Region_length L.toTwoSeg

theorem llmSeg0Region_bytes_at {spec buf srv} (L : CompiledLlmLayout spec buf srv)
    {off : Nat} {sub : List (BitVec 8)} (h : BytesAt srv.elfBytes off sub) :
    BytesAt (llmSeg0Region L).bytes off sub :=
  twoSegSeg0Region_bytes_at h

theorem llmElfImage_wellFormed {spec buf srv} (L : CompiledLlmLayout spec buf srv) :
    (llmElfImage L).WellFormed = true :=
  twoSegElfImage_wellFormed L.toTwoSeg

/-- Universal ELF64 parsing theorem for every LLM server ELF produced by `assembleLlmServerRaw`. -/
theorem llmElfImage_parse {spec buf srv} (L : CompiledLlmLayout spec buf srv) :
    Arm64.Process.ElfImage.parse srv.elfBytes = .ok (llmElfImage L) :=
  twoSegElfImage_parse L.toTwoSeg

/-- Universal Apple Silicon 16 KiB page-safety check for every LLM server ELF. -/
theorem llmElf_check16KPageSafe {spec buf srv} (L : CompiledLlmLayout spec buf srv) :
    checkElf16KPageSafe srv.elfBytes = true :=
  twoSegElf_check16KPageSafe L.toTwoSeg

/-- Top-level `Elf16KPageSafe srv.elfBytes` theorem for `Vane.Elf.compileLlmToServerElf`. -/
theorem compileLlmToServerElf_elf16KPageSafe {spec : LlmModelSpec} {srv : CompiledLlmServer}
    (h : compileLlmToServerElf spec = .ok srv) :
    Elf16KPageSafe srv.elfBytes := by
  obtain ⟨_, ⟨L⟩⟩ := compileLlmToServerElf_layout h
  exact ⟨⟨llmElfImage L, llmElfImage_parse L⟩, llmElf_check16KPageSafe L⟩

end Vane.Proofs.Elf.LlmLayout
