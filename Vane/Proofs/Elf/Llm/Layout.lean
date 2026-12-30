module

import Vane.Proofs.Elf.Llm.LayoutSeg0
import all Vane.Elf.LlmBundle
import all Vane.Elf.LlmServerEmit
import all Vane.Proofs.Elf.Core.Loader
import all Vane.Proofs.Elf.Llm.StepRules
public import Vane.Proofs.Elf.Llm.LayoutBundle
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
open Vane.Elf.AArch64
open Vane.Spec
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Loader
open Vane.Proofs.Elf.LlmStepRules
-- ============================================================================
-- 4. ELF64 Parse & Apple Silicon 16 KiB Page Safety (`Elf16KPageSafe`)
-- ============================================================================

def llmSeg0Region {spec buf srv} (L : CompiledLlmLayout spec buf srv) : Snapshot.Region :=
  let pageEnd := pageAlignUp (SEG0_VADDR + L.seg0Len)
  let regionSize := pageEnd - SEG0_VADDR
  let padLen := regionSize - L.seg0Len
  { start := BitVec.ofNat 64 SEG0_VADDR
    perm := Perm.rx
    bytes := if padLen == 0 then srv.elfBytes else srv.elfBytes ++ List.replicate padLen 0#8
    nonAnonLen := regionSize }

def llmSeg1Region {spec buf srv} (L : CompiledLlmLayout spec buf srv) : Snapshot.Region :=
  { start := BitVec.ofNat 64 L.seg1Vaddr
    perm := Perm.rw
    bytes := List.replicate L.seg1MemSz 0#8
    nonAnonLen := 0 }

def llmElfImage {spec buf srv} (L : CompiledLlmLayout spec buf srv) : ElfImage :=
  { entry := BitVec.ofNat 64 ENTRY_VADDR
    phdrVaddr := BitVec.ofNat 64 (SEG0_VADDR + 64)
    phent := 56
    phnum := 2
    segments := [llmSeg0Region L, llmSeg1Region L]
    brkStart := BitVec.ofNat 64 (L.seg1Vaddr + L.seg1MemSz)
    symbols := [] }

theorem llmSeg0Region_length {spec buf srv} (L : CompiledLlmLayout spec buf srv) :
    (llmSeg0Region L).bytes.length = pageAlignUp (SEG0_VADDR + L.seg0Len) - SEG0_VADDR := by
  dsimp only [llmSeg0Region]
  have hlen : srv.elfBytes.length = L.seg0Len := by rw [L.elfBytes_eq, baBytes_length, L.buf_size]
  have hge : SEG0_VADDR + L.seg0Len ≤ pageAlignUp (SEG0_VADDR + L.seg0Len) := by
    unfold pageAlignUp Obj.pageSize; omega
  split
  · next h0 => simp only [beq_iff_eq] at h0; omega
  · simp [hlen]; omega

theorem llmSeg0Region_bytes_at {spec buf srv} (L : CompiledLlmLayout spec buf srv)
    {off : Nat} {sub : List (BitVec 8)} (h : BytesAt srv.elfBytes off sub) :
    BytesAt (llmSeg0Region L).bytes off sub := by
  dsimp only [llmSeg0Region]
  split
  · exact h
  · exact h.append_left

theorem llmElfImage_wellFormed {spec buf srv} (L : CompiledLlmLayout spec buf srv) :
    (llmElfImage L).WellFormed = true := by
  have hSeg0EndLe : pageAlignUp (SEG0_VADDR + L.seg0Len) ≤ L.seg1Vaddr := by
    rw [L.seg1Vaddr_eq]; exact alignUp_pageAlignUp_le _
  have hSeg0LenGe : LLM_CFG_OFFSET + LLM_CFG_U64_COUNT * 8 ≤ L.seg0Len := L.seg0Len_ge_hdr
  have hSeg1VaddrMod : L.seg1Vaddr % 4096 = 0 := by
    rw [L.seg1Vaddr_eq]
    have h64 := alignUp_mod (SEG0_VADDR + L.seg0Len) PAGE_ALIGN (by decide)
    unfold PAGE_ALIGN at h64 ⊢; omega
  have hSeg1MemMod : L.seg1MemSz % 4096 = 0 := by
    rw [L.seg1MemSz_eq]
    have h64 := alignUp_mod (Nat.max 1 L.bundle.bss.totalBssUsed) PAGE_ALIGN (by decide)
    unfold PAGE_ALIGN at h64 ⊢; omega
  have hSeg1MemPos : 0 < L.seg1MemSz := by
    rw [L.seg1MemSz_eq]; exact alignUp_pos _ _ (Nat.lt_of_lt_of_le (by omega) (Nat.le_max_left 1 _))
  have hEndLe : L.seg1Vaddr + L.seg1MemSz ≤ MAX_USER_END := L.userEnd_le
  have hMaxUser : MAX_USER_END = 2 ^ 37 := rfl
  have hSeg0PageEndGe : SEG0_VADDR + L.seg0Len ≤ pageAlignUp (SEG0_VADDR + L.seg0Len) := by
    unfold pageAlignUp Obj.pageSize; omega
  have hSeg0PageEndMod : pageAlignUp (SEG0_VADDR + L.seg0Len) % 4096 = 0 := by
    unfold pageAlignUp Obj.pageSize; exact Nat.mul_mod_left _ 4096
  have hR0Len := llmSeg0Region_length L
  have hSeg1VaddrGe : SEG0_VADDR + L.seg0Len ≤ L.seg1Vaddr := by
    rw [L.seg1Vaddr_eq]; exact alignUp_ge _ _
  have hSeg0Vaddr : SEG0_VADDR = 0x400000 := rfl
  have hEntryVaddr : ENTRY_VADDR = 0x400100 := rfl
  have hCfgOff : LLM_CFG_OFFSET = 0x4000 := rfl
  have hCfgCnt : LLM_CFG_U64_COUNT = 63 := rfl
  unfold ElfImage.WellFormed ElfImage.WellFormedFor llmElfImage
    regionsDisjointAndAlignedFor regionAlignedValidFor entryInExecRegionFor
  simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, List.any_cons, List.all_cons,
    List.all_nil, Bool.and_true, hR0Len, llmSeg1Region, Perm.rx, Perm.rw,
    BitVec.toNat_ofNat, arm64ElfCfg, Obj.pageSize, List.length_replicate,
    show (llmSeg0Region L).start = BitVec.ofNat 64 SEG0_VADDR from rfl,
    show (llmSeg0Region L).perm = Perm.rx from rfl]
  simp only [Nat.mod_eq_of_lt (show L.seg1Vaddr < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show L.seg1Vaddr + L.seg1MemSz < 2 ^ 64 by omega)]
  have hR0Mod : (pageAlignUp (SEG0_VADDR + L.seg0Len) - SEG0_VADDR) % 4096 = 0 := by omega
  have hBrkMod : (L.seg1Vaddr + L.seg1MemSz) % 4096 = 0 := by omega
  simp only [hSeg0Vaddr, hEntryVaddr, hCfgOff, hCfgCnt] at hSeg0PageEndGe hSeg0EndLe hSeg0LenGe hEndLe hR0Mod hSeg1VaddrMod hSeg1MemMod hSeg1MemPos hBrkMod hSeg1VaddrGe ⊢
  simp [regionsDisjointAndAlignedFor, regionAlignedValidFor, Obj.pageSize, List.length_replicate,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show L.seg1Vaddr < 2 ^ 64 by omega),
    hR0Mod, hBrkMod, hSeg1VaddrMod, hSeg1MemMod]
  repeat' apply And.intro
  all_goals omega

private theorem listRead_phdr_align {ph : List (BitVec 8)} {flags pOff pVa pFsz pMsz : Nat}
    (h : BytesAt ph 0 (phdrBytes flags pOff pVa pFsz pMsz)) :
    listReadU64LE ph 48 = PAGE_ALIGN := by
  have h48 : BytesAt (phdrBytes flags pOff pVa pFsz pMsz) 48 (u64BytesLE PAGE_ALIGN) := by
    unfold phdrBytes; simp only [List.append_assoc]
    have := BytesAt.self_right
      (u32NatBytesLE 1 ++ u32NatBytesLE flags ++ u64BytesLE pOff ++ u64BytesLE pVa ++
        u64BytesLE pVa ++ u64BytesLE pFsz ++ u64BytesLE pMsz) (u64BytesLE PAGE_ALIGN)
    simpa [u32NatBytesLE, u64BytesLE, List.append_assoc] using this
  exact listReadU64LE_of_BytesAt (by decide) (by simpa using h.trans h48)

/-- Universal ELF64 parsing theorem for every LLM server ELF produced by `assembleLlmServerRaw`. -/
theorem llmElfImage_parse {spec buf srv} (L : CompiledLlmLayout spec buf srv) :
    Arm64.Process.ElfImage.parse srv.elfBytes = .ok (llmElfImage L) := by
  have hFileSz : srv.elfBytes.length = L.seg0Len := by rw [L.elfBytes_eq, baBytes_length, L.buf_size]
  have hSeg0Ge : LLM_CFG_OFFSET + LLM_CFG_U64_COUNT * 8 ≤ L.seg0Len := L.seg0Len_ge_hdr
  have hSeg1VaddrGe : SEG0_VADDR + L.seg0Len ≤ L.seg1Vaddr := by rw [L.seg1Vaddr_eq]; exact alignUp_ge _ _
  have hSeg1MemPos : 0 < L.seg1MemSz := by
    rw [L.seg1MemSz_eq]; exact alignUp_pos _ _ (Nat.lt_of_lt_of_le (by omega) (Nat.le_max_left 1 _))
  have hEndLe : L.seg1Vaddr + L.seg1MemSz ≤ MAX_USER_END := L.userEnd_le
  have hMaxUser : MAX_USER_END = 2 ^ 37 := rfl
  have hSeg0EndLe : pageAlignUp (SEG0_VADDR + L.seg0Len) ≤ L.seg1Vaddr := by
    rw [L.seg1Vaddr_eq]; exact alignUp_pageAlignUp_le _
  have hSeg0PageEndGe : SEG0_VADDR + L.seg0Len ≤ pageAlignUp (SEG0_VADDR + L.seg0Len) := by
    unfold pageAlignUp Obj.pageSize; omega
  have hSeg1VaddrMod : L.seg1Vaddr % Obj.pageSize = 0 := by
    rw [L.seg1Vaddr_eq]
    have h64 := alignUp_mod (SEG0_VADDR + L.seg0Len) PAGE_ALIGN (by decide)
    unfold PAGE_ALIGN at h64 ⊢; unfold Obj.pageSize; omega
  have hSeg1MemMod : L.seg1MemSz % Obj.pageSize = 0 := by
    rw [L.seg1MemSz_eq]
    have h64 := alignUp_mod (Nat.max 1 L.bundle.bss.totalBssUsed) PAGE_ALIGN (by decide)
    unfold PAGE_ALIGN at h64 ⊢; unfold Obj.pageSize; omega
  have hEhLen : elfHeaderBytes.length = 64 := rfl
  have hb0 : listGetByte srv.elfBytes 0 = 0x7f := by rw [listGetByte_prefix L.ehdr_at (by omega)]; rfl
  have hb1 : listGetByte srv.elfBytes 1 = 0x45 := by rw [listGetByte_prefix L.ehdr_at (by omega)]; rfl
  have hb2 : listGetByte srv.elfBytes 2 = 0x4c := by rw [listGetByte_prefix L.ehdr_at (by omega)]; rfl
  have hb3 : listGetByte srv.elfBytes 3 = 0x46 := by rw [listGetByte_prefix L.ehdr_at (by omega)]; rfl
  have hb4 : listGetByte srv.elfBytes 4 = 2 := by rw [listGetByte_prefix L.ehdr_at (by omega)]; rfl
  have hb5 : listGetByte srv.elfBytes 5 = 1 := by rw [listGetByte_prefix L.ehdr_at (by omega)]; rfl
  have hb6 : listGetByte srv.elfBytes 6 = 1 := by rw [listGetByte_prefix L.ehdr_at (by omega)]; rfl
  have hEType : listReadU16LE srv.elfBytes 16 = 2 := by rw [listReadU16LE_prefix L.ehdr_at (by omega)]; rfl
  have hEMach : listReadU16LE srv.elfBytes 18 = 183 := by rw [listReadU16LE_prefix L.ehdr_at (by omega)]; rfl
  have hEVer : listReadU32LE srv.elfBytes 20 = 1 := by rw [listReadU32LE_prefix L.ehdr_at (by omega)]; rfl
  have hEEntry : listReadU64LE srv.elfBytes 24 = ENTRY_VADDR := by rw [listReadU64LE_prefix L.ehdr_at (by omega)]; rfl
  have hEPhoff : listReadU64LE srv.elfBytes 32 = 64 := by rw [listReadU64LE_prefix L.ehdr_at (by omega)]; rfl
  have hEShoff : listReadU64LE srv.elfBytes 40 = 0 := by rw [listReadU64LE_prefix L.ehdr_at (by omega)]; rfl
  have hEPhent : listReadU16LE srv.elfBytes 54 = 56 := by rw [listReadU16LE_prefix L.ehdr_at (by omega)]; rfl
  have hEPhnum : listReadU16LE srv.elfBytes 56 = 2 := by rw [listReadU16LE_prefix L.ehdr_at (by omega)]; rfl
  have hPh0 := listRead_phdr_fields (bytesAt_drop (d := 64) (off := 0) (by simpa using L.phdr0_at))
    (by decide) (by decide) (by decide) (by omega) (by omega)
  have hPh1 := listRead_phdr_fields
    (by have := bytesAt_drop (d := 120) (off := 0) (by simpa using L.phdr1_at); simpa [List.drop_drop] using this)
    (by decide) (by decide) (by omega) (by decide) (by omega)
  have hVaLim : arm64ElfCfg.vaLimit.toNat = 2 ^ 48 := by decide
  have hCfgOff : LLM_CFG_OFFSET = 0x4000 := rfl
  have hCfgCnt : LLM_CFG_U64_COUNT = 63 := rfl
  have hParsePh0 : parseProgramHeaderFor arm64ElfCfg srv.elfBytes L.seg0Len (srv.elfBytes.drop 64)
      64 112 [] 0#64 0 =
      .ok ([llmSeg0Region L], BitVec.ofNat 64 (SEG0_VADDR + 64), pageAlignUp (SEG0_VADDR + L.seg0Len)) := by
    unfold parseProgramHeaderFor
    rcases hPh0 with ⟨f0, f4, f8, f16, f32, f40⟩
    rw [f0, f4, f8, f16, f32, f40]
    have hNot0 : (L.seg0Len == 0) = false := beq_false_of_ne (by omega)
    have hPageStart : pageAlignDown SEG0_VADDR = SEG0_VADDR := by decide
    have hPageEndLt : ¬ (pageAlignUp (SEG0_VADDR + L.seg0Len) > arm64ElfCfg.vaLimit.toNat) := by omega
    have hMin : Nat.min (pageAlignUp (SEG0_VADDR + L.seg0Len) - SEG0_VADDR) L.seg0Len = L.seg0Len := by
      apply Nat.min_eq_right; have : SEG0_VADDR = 0x400000 := rfl; omega
    have hTake : srv.elfBytes.take L.seg0Len = srv.elfBytes := by rw [← hFileSz]; exact List.take_length
    have hPos : L.seg0Len > 0 := by omega
    have hLe176 : 64 + 112 ≤ L.seg0Len := by omega
    simp only [hNot0, hPageStart, hPageEndLt, hMin, hTake, hPos, hLe176,
      show (1 == 0) = false from rfl, show (1 == 2) = false from rfl, show (1 == 3) = false from rfl,
      show (1 == 6) = false from rfl, show (1 == 1685382481) = false from rfl,
      show (1 == 4) = false from rfl, show (1 == 7) = false from rfl,
      show (1 == 1685382480) = false from rfl, show (1 == 1685382482) = false from rfl,
      show (1 == 1685382483) = false from rfl, show (1 == 1879048194) = false from rfl,
      show ¬(L.seg0Len > L.seg0Len) by omega,
      show ¬(SEG0_VADDR < Obj.pageSize) by decide,
      show (SEG0_VADDR % Obj.pageSize != 0 % Obj.pageSize) = false by decide,
      show (5 &&& 4 != 0) = true by decide, show (5 &&& 2 != 0) = false by decide,
      show (5 &&& 1 != 0) = true by decide, show (0#64 != 0#64) = false by decide,
      Nat.sub_self, Nat.sub_zero, Nat.zero_add, List.drop_zero,
      beq_self_eq_true, Bool.and_true, Bool.and_false, Bool.false_and, Bool.or_true, Bool.or_false,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_true, decide_false,
      pure, Except.pure, insertRegionSorted, Nat.zero_max]
    rfl
  have hParsePh1 : parseProgramHeaderFor arm64ElfCfg srv.elfBytes L.seg0Len ((srv.elfBytes.drop 64).drop 56)
      64 112 [llmSeg0Region L] (BitVec.ofNat 64 (SEG0_VADDR + 64)) (pageAlignUp (SEG0_VADDR + L.seg0Len)) =
      .ok ([llmSeg0Region L, llmSeg1Region L], BitVec.ofNat 64 (SEG0_VADDR + 64), L.seg1Vaddr + L.seg1MemSz) := by
    unfold parseProgramHeaderFor
    rw [List.drop_drop]
    rcases hPh1 with ⟨f0, f4, f8, f16, f32, f40⟩
    rw [f0, f4, f8, f16, f32, f40]
    have hNot0 : (L.seg1MemSz == 0) = false := beq_false_of_ne (by omega)
    have hPageStart : pageAlignDown L.seg1Vaddr = L.seg1Vaddr := by
      unfold pageAlignDown; rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hSeg1VaddrMod)]
    have hPageEnd : pageAlignUp (L.seg1Vaddr + L.seg1MemSz) = L.seg1Vaddr + L.seg1MemSz := by
      unfold pageAlignUp Obj.pageSize at hSeg1VaddrMod hSeg1MemMod ⊢; omega
    have hPageEndLt : ¬ (L.seg1Vaddr + L.seg1MemSz > arm64ElfCfg.vaLimit.toNat) := by omega
    have hVaddrGe : ¬ (L.seg1Vaddr < Obj.pageSize) := by
      have : SEG0_VADDR = 0x400000 := rfl; have : Obj.pageSize = 4096 := rfl; omega
    have hEqFsz : (0 == L.seg1MemSz) = false := beq_false_of_ne (by omega)
    have hPhdrNe : (BitVec.ofNat 64 (SEG0_VADDR + 64) != 0#64) = true := by decide
    have hIns : insertRegionSorted (llmSeg1Region L) [llmSeg0Region L] =
        [llmSeg0Region L, llmSeg1Region L] := by
      unfold insertRegionSorted
      have hnotle : ¬ ((llmSeg1Region L).start.toNat ≤ (llmSeg0Region L).start.toNat) := by
        change ¬ ((BitVec.ofNat 64 L.seg1Vaddr).toNat ≤ (BitVec.ofNat 64 SEG0_VADDR).toNat)
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show L.seg1Vaddr < 2 ^ 64 by omega)]
        have : SEG0_VADDR = 0x400000 := rfl; omega
      simp [hnotle, insertRegionSorted]
    have hMaxEnd : Nat.max (pageAlignUp (SEG0_VADDR + L.seg0Len)) (L.seg1Vaddr + L.seg1MemSz) =
        L.seg1Vaddr + L.seg1MemSz := Nat.max_eq_right (by omega)
    simp only [hNot0, hPageStart, hPageEnd, hPageEndLt, hVaddrGe, hSeg1VaddrMod, hEqFsz, hPhdrNe,
      show (1 == 0) = false from rfl, show (1 == 2) = false from rfl, show (1 == 3) = false from rfl,
      show (1 == 6) = false from rfl, show (1 == 1685382481) = false from rfl,
      show (1 == 4) = false from rfl, show (1 == 7) = false from rfl,
      show (1 == 1685382480) = false from rfl, show (1 == 1685382482) = false from rfl,
      show (1 == 1685382483) = false from rfl, show (1 == 1879048194) = false from rfl,
      show ¬(0 + 0 > L.seg0Len) by omega, show ¬(0 > L.seg1MemSz) by omega,
      show (0 % Obj.pageSize) = 0 by decide,
      show (6 &&& 4 != 0) = true by decide, show (6 &&& 2 != 0) = true by decide,
      show (6 &&& 1 != 0) = false by decide,
      Nat.add_sub_cancel_left, Nat.not_lt_zero, beq_self_eq_true, bne_self_eq_false,
      Bool.and_false, Bool.true_or, Bool.or_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, pure, Except.pure, hMaxEnd]
    change Except.ok (insertRegionSorted (llmSeg1Region L) [llmSeg0Region L],
      BitVec.ofNat 64 (SEG0_VADDR + 64), L.seg1Vaddr + L.seg1MemSz) = _
    rw [hIns]
  unfold ElfImage.parse ElfImage.parseFor
  rw [hFileSz, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hEType, hEMach, hEVer, hEEntry, hEPhoff, hEShoff,
      hEPhent, hEPhnum]
  have hNotShort : ¬ (L.seg0Len < 64) := by omega
  have hPhFits : ¬ (64 + 2 * 56 > L.seg0Len) := by omega
  simp only [hNotShort, hPhFits, arm64ElfCfg, BitVec.toNat_ofNat,
    show (0x7f != 0x7f) = false from rfl, show (0x45 != 0x45) = false from rfl,
    show (0x4c != 0x4c) = false from rfl, show (0x46 != 0x46) = false from rfl,
    show (2 != 2) = false from rfl, show (1 != 1) = false from rfl,
    show (183 != 183 % 65536) = false from rfl, show (56 != 56) = false from rfl,
    show (2 == 0) = false from rfl, show (2 == 0xffff) = false from rfl,
    show (64 == 0) = false from rfl, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, pure, Except.pure]
  change (parseProgramHeadersFor arm64ElfCfg srv.elfBytes L.seg0Len 64 112 2 (srv.elfBytes.drop 64) [] 0#64 0).bind _ = _
  simp only [parseProgramHeadersFor, hParsePh0, hParsePh1, bind, Except.bind, pure, Except.pure,
    parseSymtab, beq_self_eq_true, ↓reduceIte]
  have hwf : (llmElfImage L).WellFormedFor arm64ElfCfg = true := llmElfImage_wellFormed L
  change (if !(llmElfImage L).WellFormedFor arm64ElfCfg then _ else Except.ok (llmElfImage L)) = _
  rw [hwf]; simp

/-- Universal Apple Silicon 16 KiB page-safety check for every LLM server ELF. -/
theorem llmElf_check16KPageSafe {spec buf srv} (L : CompiledLlmLayout spec buf srv) :
    checkElf16KPageSafe srv.elfBytes = true := by
  have hFileSz : srv.elfBytes.length = L.seg0Len := by rw [L.elfBytes_eq, baBytes_length, L.buf_size]
  have hSeg0Ge : LLM_CFG_OFFSET + LLM_CFG_U64_COUNT * 8 ≤ L.seg0Len := L.seg0Len_ge_hdr
  have hSeg1VaddrGe : SEG0_VADDR + L.seg0Len ≤ L.seg1Vaddr := by rw [L.seg1Vaddr_eq]; exact alignUp_ge _ _
  have hSeg1MemPos : 0 < L.seg1MemSz := by
    rw [L.seg1MemSz_eq]; exact alignUp_pos _ _ (Nat.lt_of_lt_of_le (by omega) (Nat.le_max_left 1 _))
  have hEndLe : L.seg1Vaddr + L.seg1MemSz ≤ MAX_USER_END := L.userEnd_le
  have hMaxUser : MAX_USER_END = 2 ^ 37 := rfl
  have hEhLen : elfHeaderBytes.length = 64 := rfl
  have hEPhoff : listReadU64LE srv.elfBytes 32 = 64 := by rw [listReadU64LE_prefix L.ehdr_at (by omega)]; rfl
  have hEPhent : listReadU16LE srv.elfBytes 54 = 56 := by rw [listReadU16LE_prefix L.ehdr_at (by omega)]; rfl
  have hEPhnum : listReadU16LE srv.elfBytes 56 = 2 := by rw [listReadU16LE_prefix L.ehdr_at (by omega)]; rfl
  have hPh0Bytes : BytesAt (srv.elfBytes.drop 64) 0 (phdrBytes 5 0 SEG0_VADDR L.seg0Len L.seg0Len) :=
    bytesAt_drop (d := 64) (off := 0) (by simpa using L.phdr0_at)
  have hPh1Bytes : BytesAt ((srv.elfBytes.drop 64).drop 56) 0 (phdrBytes 6 0 L.seg1Vaddr 0 L.seg1MemSz) := by
    have := bytesAt_drop (d := 120) (off := 0) (by simpa using L.phdr1_at)
    simpa [List.drop_drop] using this
  have hPh0 := listRead_phdr_fields hPh0Bytes (by decide) (by decide) (by decide) (by omega) (by omega)
  have hPh0Al : listReadU64LE (srv.elfBytes.drop 64) 48 = PAGE_ALIGN := listRead_phdr_align hPh0Bytes
  have hPh1 := listRead_phdr_fields hPh1Bytes (by decide) (by decide) (by omega) (by decide) (by omega)
  have hPh1Al : listReadU64LE ((srv.elfBytes.drop 64).drop 56) 48 = PAGE_ALIGN := listRead_phdr_align hPh1Bytes
  have hSeg1Mod16K : L.seg1Vaddr % ANE_PAGE_SIZE_16K = 0 := by
    rw [L.seg1Vaddr_eq]
    have h64 := alignUp_mod (SEG0_VADDR + L.seg0Len) PAGE_ALIGN (by decide)
    have hPA : PAGE_ALIGN = 65536 := rfl
    have h16 : ANE_PAGE_SIZE_16K = 16384 := rfl
    rw [hPA] at h64 ⊢; rw [h16]; omega
  have hSeg1Start : (L.seg1Vaddr / ANE_PAGE_SIZE_16K) * ANE_PAGE_SIZE_16K = L.seg1Vaddr := by
    rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hSeg1Mod16K)]
  have hSeg0EndLe1 : alignUp16K (SEG0_VADDR + L.seg0Len) ≤ L.seg1Vaddr := by
    rw [L.seg1Vaddr_eq]
    have hge := alignUp_ge (SEG0_VADDR + L.seg0Len) PAGE_ALIGN
    have hmod := alignUp_mod (SEG0_VADDR + L.seg0Len) PAGE_ALIGN (by decide)
    have hPA : PAGE_ALIGN = 65536 := rfl
    rw [hPA] at hge hmod ⊢
    unfold alignUp16K ANE_PAGE_SIZE_16K; omega
  have hCfgOff : LLM_CFG_OFFSET = 0x4000 := rfl
  have hCfgCnt : LLM_CFG_U64_COUNT = 63 := rfl
  have hSeg0EndGt : SEG0_VADDR < alignUp16K (SEG0_VADDR + L.seg0Len) := by
    unfold alignUp16K ANE_PAGE_SIZE_16K; omega
  have hSeg1EndGt : L.seg1Vaddr < alignUp16K (L.seg1Vaddr + L.seg1MemSz) := by
    unfold alignUp16K ANE_PAGE_SIZE_16K; omega
  have hSeg1GeMin : MMAP_MIN_ADDR_16K ≤ L.seg1Vaddr := by
    have : MMAP_MIN_ADDR_16K = 65536 := rfl
    have : SEG0_VADDR = 0x400000 := rfl; omega
  have hNotShort : ¬ (L.seg0Len < 64) := by omega
  have hPhFits : ¬ (64 + 2 * 56 > L.seg0Len) := by omega
  have hSeg0Pos : 0 < L.seg0Len := by omega
  unfold checkElf16KPageSafe
  rw [hFileSz, hEPhoff, hEPhent, hEPhnum]
  simp only [hNotShort, hPhFits, show (56 != 56) = false from rfl, show (2 == 0) = false from rfl,
    show (64 == 0) = false from rfl, Bool.or_false, ↓reduceIte]
  unfold collectPtLoad16KSpans
  rw [hPh0.1, hPh0.2.2.1, hPh0.2.2.2.1, hPh0.2.2.2.2.2, hPh0Al]
  dsimp only
  simp only [hSeg0Pos, show (1 == 1) = true from rfl, decide_true, Bool.and_true,
    show PAGE_ALIGN < ANE_PAGE_SIZE_16K ↔ False by decide,
    show (PAGE_ALIGN % ANE_PAGE_SIZE_16K != 0) = false by decide,
    show ((PAGE_ALIGN &&& (PAGE_ALIGN - 1)) != 0) = false by decide,
    show (SEG0_VADDR % ANE_PAGE_SIZE_16K != 0 % ANE_PAGE_SIZE_16K) = false by decide,
    show (SEG0_VADDR / ANE_PAGE_SIZE_16K) * ANE_PAGE_SIZE_16K = SEG0_VADDR by decide,
    show SEG0_VADDR < MMAP_MIN_ADDR_16K ↔ False by decide,
    show ¬ (alignUp16K (SEG0_VADDR + L.seg0Len) ≤ SEG0_VADDR) by omega,
    decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  unfold collectPtLoad16KSpans
  rw [hPh1.1, hPh1.2.2.1, hPh1.2.2.2.1, hPh1.2.2.2.2.2, hPh1Al]
  dsimp only
  rw [hSeg1Mod16K, hSeg1Start]
  simp only [hSeg1MemPos, show (1 == 1) = true from rfl, decide_true, Bool.and_true,
    show PAGE_ALIGN < ANE_PAGE_SIZE_16K ↔ False by decide,
    show (PAGE_ALIGN % ANE_PAGE_SIZE_16K != 0) = false by decide,
    show ((PAGE_ALIGN &&& (PAGE_ALIGN - 1)) != 0) = false by decide,
    show (0 % ANE_PAGE_SIZE_16K) = 0 by decide, bne_self_eq_false,
    show ¬ (L.seg1Vaddr < MMAP_MIN_ADDR_16K) by omega,
    show ¬ (alignUp16K (L.seg1Vaddr + L.seg1MemSz) ≤ L.seg1Vaddr) by omega,
    decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  simp only [collectPtLoad16KSpans, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.isEmpty_cons, Bool.not_false,
    allSpansPairwiseDisjoint, List.all_cons, List.all_nil, Bool.and_true,
    page16KSpansDisjoint, hSeg0EndLe1, decide_true, Bool.true_or]

/-- Top-level `Elf16KPageSafe srv.elfBytes` theorem for `Vane.Elf.compileLlmToServerElf`. -/
theorem compileLlmToServerElf_elf16KPageSafe {spec : LlmModelSpec} {srv : CompiledLlmServer}
    (h : compileLlmToServerElf spec = .ok srv) :
    Elf16KPageSafe srv.elfBytes := by
  obtain ⟨_, ⟨L⟩⟩ := compileLlmToServerElf_layout h
  exact ⟨⟨llmElfImage L, llmElfImage_parse L⟩, llmElf_check16KPageSafe L⟩


end Vane.Proofs.Elf.LlmLayout
