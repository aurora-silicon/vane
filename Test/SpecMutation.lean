module

public import Test.SpecMutation.Onnx
public import Test.SpecMutation.ConcNonVacuity
public import Test.SpecMutation.LlmNonVacuity

@[expose] public section

/-!
# Specification Mutation & Non-Vacuity Suite (`Test.SpecMutation`)

Kernel-checked specification audit suite (0 `sorry`, `[propext, Classical.choice, Quot.sound]`
only, 0 `Vane.Proofs.*` imports):
- **Part 1 (Non-Vacuity Witnesses)**: `nonvac_tinyReluGraph_eval`, `nonvac_concTrace_single_ne`,
  `nonvac_compileOnnxBytes_e2e_sound`, `nonvac_tinyLlmModelSpec_valid`,
  `nonvac_llmServer_prefill_and_decode_execs`, plus upgraded multi-task wait-bit `ConcTrace`
  witnesses (`Test.SpecMutation.ConcNonVacuity`) and full `flags = 0` `LlmServer` decode with
  proved `LlmModelChunksTotal` (`Test.SpecMutation.LlmNonVacuity`).
- **Part 2 (Server Mutant-Compiler Refutations — 8 Bug Classes, 11 Theorems)**:
  empty ELF (`mutant1`), 4 KiB `p_align` (`mutant2`), `deviceFault` exit-0 (`mutant3`),
  dropped FP16 NaN guard (`mutant4`), corrupted response & overlapping SHM (`mutant5a`, `mutant5b`),
  broken EOF & truncated-frame shutdown (`mutant6a`, `mutant6b`), LLM `BatchNonInterference` leak
  (`mutant7a`), 4 KiB LLM weights bundle (`mutant7b`), and LLM `deviceFault` exit-0 (`mutant7c`).
- **Part 3 (ONNX E2E Historical-Bug Mutant Refutations — 6 Bug Classes, 7 Theorems)**:
  see `Test.SpecMutation.Onnx` (`S_compileOnnxBytes_e2e_sound_eq`, `c8eb63a`, `3d47557`,
  `e690a74`, `c7f1b29`, `1993c1d`, `a730d52`, `7eb70ec`).
-/

namespace SpecMutationTests

open Vane.TaskStream Vane.Float16 Vane.Pe Vane.Verify Vane.UnifiedChain
open Vane.Frontend.Onnx Vane.Frontend.Lower Vane.Spec Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine Vane.Spec.Drivers.AneH17 Vane.Spec.VaneMachine
open SpecMutationOnnxTests SpecMutationConcNonVacuityTests SpecMutationLlmNonVacuityTests

-- 1. Minimal Static AArch64 ELF64 Harness & Small-Step Execution Engine
def ehdr0 : List (BitVec 8) := [0x7f, 0x45, 0x4c, 0x46, 0x02, 0x01, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
def ehdr1 : List (BitVec 8) := [0x02, 0x00, 0xb7, 0x00, 0x01, 0x00, 0x00, 0x00, 0x78, 0x00, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00]
def ehdr2 : List (BitVec 8) := [0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
def ehdr3 : List (BitVec 8) := [0x00, 0x00, 0x00, 0x00, 0x40, 0x00, 0x38, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
def phdr0 : List (BitVec 8) := [0x01, 0x00, 0x00, 0x00, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
def phdr1 : List (BitVec 8) := [0x00, 0x00, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00]
def phdr2 : List (BitVec 8) := [0xa0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xa0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
def phdr3_4k  : List (BitVec 8) := [0x00, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
def phdr3_16k : List (BitVec 8) := [0x00, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
def mkMiniElf (phdr3 code : List (BitVec 8)) : List (BitVec 8) := ehdr0 ++ (ehdr1 ++ (ehdr2 ++ (ehdr3 ++ (phdr0 ++ (phdr1 ++ (phdr2 ++ (phdr3 ++ code)))))))
def codeExit0 : List (BitVec 8) := [0x00, 0x00, 0x80, 0xd2, 0xc8, 0x0b, 0x80, 0xd2, 0x01, 0x00, 0x00, 0xd4] ++ List.replicate 28 0#8
def codeExit42 : List (BitVec 8) := [0x40, 0x05, 0x80, 0xd2, 0xc8, 0x0b, 0x80, 0xd2, 0x01, 0x00, 0x00, 0xd4] ++ List.replicate 28 0#8
def codeWriteTagAndExit (tagByte : BitVec 8) : List (BitVec 8) :=
  [0x20, 0x00, 0x80, 0xd2, 0x81, 0x13, 0x80, 0xd2, 0x01, 0x08, 0xa0, 0xf2, 0x22, 0x00, 0x80, 0xd2,
   0x08, 0x08, 0x80, 0xd2, 0x01, 0x00, 0x00, 0xd4, 0xc8, 0x0b, 0x80, 0xd2, 0x01, 0x00, 0x00, 0xd4, 0x00, 0x00, 0x00, 0x00, tagByte, 0x00, 0x00, 0x00]
def elfExit0_4K     : List (BitVec 8) := mkMiniElf phdr3_4k  codeExit0
def elfExit0_16K    : List (BitVec 8) := mkMiniElf phdr3_16k codeExit0
def elfExit42_16K   : List (BitVec 8) := mkMiniElf phdr3_16k codeExit42
def elfDropNanGuard : List (BitVec 8) := mkMiniElf phdr3_16k (codeWriteTagAndExit 0x81#8)
def elfCorruptResp  : List (BitVec 8) := mkMiniElf phdr3_16k (codeWriteTagAndExit 0x84#8)
private def miniInputs (stdinBytes : List (BitVec 8)) : AsmCore.Process.ProcessInputs := { argv := [[0x76#8]], stdin := stdinBytes }
def validMiniShmLayout : ShmSlotLayout := { numSlots := 2, slotStride := 128, inOffset := 0, inBytes := 64, outOffset := 64, outBytes := 64, totalSize := ANE_PAGE_SIZE_16K }
private def mkShmState (lay : ShmSlotLayout) (bytes : List (BitVec 8)) : ShmSlotState :=
  { fd := 3#64, totalSize := lay.totalSize, numSlots := lay.numSlots, slotStride := lay.slotStride, mappedBase := none, mappedLen := 0, bytes := bytes }
private def MemHasCode (m : AsmCore.Mem AsmCore.LinuxVmMeta) (code : List (BitVec 8)) : Prop :=
  ∀ (off : Nat) (h : off < code.length), ∃ vm, vm.lazyFree = false ∧ m.cells (0x400078#64 + BitVec.ofNat 64 off) = some (some ({ r := true, w := false, x := true }, vm), code[off]'h)

private theorem mkMiniElf_parse (phdr3 code : List (BitVec 8)) (hP : phdr3 = phdr3_4k ∨ phdr3 = phdr3_16k) (hC : code.length = 40) :
    ∃ img, Arm64.Process.ElfImage.parse (mkMiniElf phdr3 code) = .ok img ∧ img.entry = 0x400078#64 ∧
      img.segments = [{ start := 0x400000#64, perm := { r := true, w := false, x := true },
                        bytes := mkMiniElf phdr3 code ++ List.replicate 3936 0#8, nonAnonLen := 4096 }] := by
  let elf := mkMiniElf phdr3 code; let ph := phdr0 ++ (phdr1 ++ (phdr2 ++ (phdr3 ++ code)))
  have hLen : elf.length = 160 := by rcases hP with rfl | rfl <;> simp [elf, mkMiniElf, ehdr0, ehdr1, ehdr2, ehdr3, phdr0, phdr1, phdr2, phdr3_4k, phdr3_16k, hC]
  have hDrop64 : elf.drop 64 = ph := by simp [elf, ph, mkMiniElf, ehdr0, ehdr1, ehdr2, ehdr3]
  have hHdr : AsmCore.Process.listGetByte elf 0 = 127 ∧ AsmCore.Process.listGetByte elf 1 = 69 ∧ AsmCore.Process.listGetByte elf 2 = 76 ∧ AsmCore.Process.listGetByte elf 3 = 70 ∧ AsmCore.Process.listGetByte elf 4 = 2 ∧ AsmCore.Process.listGetByte elf 5 = 1 ∧ AsmCore.Process.listGetByte elf 6 = 1 ∧
      AsmCore.Process.listReadU16LE elf 16 = 2 ∧ AsmCore.Process.listReadU16LE elf 18 = 183 ∧ AsmCore.Process.listReadU32LE elf 20 = 1 ∧ AsmCore.Process.listReadU64LE elf 24 = 0x400078 ∧ AsmCore.Process.listReadU64LE elf 32 = 64 ∧ AsmCore.Process.listReadU64LE elf 40 = 0 ∧
      AsmCore.Process.listReadU16LE elf 54 = 56 ∧ AsmCore.Process.listReadU16LE elf 56 = 1 ∧ AsmCore.Process.listReadU16LE elf 58 = 0 ∧ AsmCore.Process.listReadU16LE elf 60 = 0 := by
    simp [elf, mkMiniElf, AsmCore.Process.listGetByte, AsmCore.Process.listReadU16LE, AsmCore.Process.listReadU32LE, AsmCore.Process.listReadU64LE, ehdr0, ehdr1, ehdr2, ehdr3]
  have hPh : AsmCore.Process.listReadU32LE ph 0 = 1 ∧ AsmCore.Process.listReadU32LE ph 4 = 5 ∧ AsmCore.Process.listReadU64LE ph 8 = 0 ∧ AsmCore.Process.listReadU64LE ph 16 = 0x400000 ∧ AsmCore.Process.listReadU64LE ph 32 = 160 ∧ AsmCore.Process.listReadU64LE ph 40 = 160 := by
    simp [ph, AsmCore.Process.listReadU32LE, AsmCore.Process.listReadU64LE, phdr0, phdr1, phdr2]
  have hParsePh : AsmCore.Process.parseProgramHeadersFor Arm64.Process.arm64ElfCfg elf 160 64 56 1 ph [] 0#64 0 =
      .ok ([{ start := 0x400000#64, perm := { r := true, w := false, x := true }, bytes := elf ++ List.replicate 3936 0#8, nonAnonLen := 4096 }], 0x400040#64, 0x401000) := by
    unfold AsmCore.Process.parseProgramHeadersFor; dsimp only; unfold AsmCore.Process.parseProgramHeaderFor
    simp only [Arm64.Process.arm64ElfCfg, hPh.1, hPh.2.1, hPh.2.2.1, hPh.2.2.2.1, hPh.2.2.2.2.1, hPh.2.2.2.2.2, AsmCore.Process.pageAlignUp, AsmCore.Process.pageAlignDown,
      AsmCore.Process.insertRegionSorted, AsmCore.Obj.pageSize, show (4194464 + 4096 - 1) / 4096 * 4096 = 4198400 by decide, show 4194304 / 4096 * 4096 = 4194304 by decide,
      show 4198400 - 4194304 = 4096 by decide, show min 4096 160 = 160 by decide, show 4096 - 160 = 3936 by decide, show (1 == 0) = false from rfl, show (1 == 2) = false from rfl,
      show (1 == 3) = false from rfl, show (1 == 6) = false from rfl, show (1 == 1685382481) = false from rfl, show (1 == 4 || 1 == 7 || 1 == 1685382480 || 1 == 1685382482 || 1 == 1685382483 || true && 1 == 1879048194) = false from rfl,
      show (1 == 1) = true from rfl, show (160 == 0) = false from rfl, show (160 == 160) = true from rfl, show (3936 == 0) = false from rfl, show (5 &&& 4 != 0) = true from rfl,
      show (5 &&& 2 != 0) = false from rfl, show (5 &&& 1 != 0) = true from rfl, show (4194304 % 4096 != 0 % 4096) = false from rfl, show (4198400 > (BitVec.ofNat 64 (2 ^ 48)).toNat) = false by decide,
      Nat.sub_self, Nat.zero_add, Nat.lt_irrefl, show ¬ (4194304 < 4096) by decide, decide_false, Bool.false_and, Bool.true_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, AsmCore.Process.parseProgramHeadersFor]
    rw [List.drop_zero, List.take_of_length_le (by omega)]
    simp only [show 160 > 0 by decide, show (0#64 != 0#64) = false from rfl, show (0 ≥ 0) by decide, show (0 ≤ 64) by decide, show (64 + 56 ≤ 160) by decide,
      show (0 == 0) = true from rfl, show Nat.max 0 4198400 = 4198400 by decide, decide_true, Bool.and_true, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
  let img : AsmCore.Process.ElfImage :=
    { entry := 0x400078#64, phdrVaddr := 0x400040#64, phnum := 1, brkStart := 0x401000#64, symbols := [],
      segments := [{ start := 0x400000#64, perm := { r := true, w := false, x := true }, bytes := elf ++ List.replicate 3936 0#8, nonAnonLen := 4096 }] }
  have hWf : AsmCore.Process.ElfImage.WellFormedFor Arm64.Process.arm64ElfCfg img = true := by
    have hBL : (elf ++ List.replicate 3936 0#8).length = 4096 := by rw [List.length_append, hLen, List.length_replicate]
    simp only [img, AsmCore.Process.ElfImage.WellFormedFor, AsmCore.Process.regionsDisjointAndAlignedFor, AsmCore.Process.regionAlignedValidFor, AsmCore.Process.entryInExecRegionFor,
      Arm64.Process.arm64ElfCfg, AsmCore.Obj.pageSize, List.isEmpty_cons, Bool.not_false, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true, List.any_cons, List.any_nil, Bool.or_false, hBL]
    exact (by decide : (56 == 56 && (decide ((4194304#64).toNat ≥ 4096) && (4194304#64).toNat % 4096 == 0 && decide (4096 > 0) && 4096 % 4096 == 0 &&
      decide ((4194304#64).toNat + 4096 ≤ (BitVec.ofNat 64 (2 ^ 48)).toNat) && (true || true)) && ((4 == 0 || (4194424#64).toNat % 4 == 0) &&
      (decide ((4194304#64).toNat ≤ (4194424#64).toNat) && decide ((4194424#64).toNat + 4 ≤ (4194304#64).toNat + 4096))) && (4198400#64).toNat % 4096 == 0 && decide ((4194304#64).toNat + 4096 ≤ (4198400#64).toNat)) = true)
  refine ⟨img, ?_, rfl, rfl⟩; unfold Arm64.Process.ElfImage.parse AsmCore.Process.ElfImage.parseFor
  simp only [show mkMiniElf phdr3 code = elf from rfl, hLen, hDrop64, Arm64.Process.arm64ElfCfg, hHdr.1, hHdr.2.1, hHdr.2.2.1, hHdr.2.2.2.1, hHdr.2.2.2.2.1, hHdr.2.2.2.2.2.1,
    hHdr.2.2.2.2.2.2.1, hHdr.2.2.2.2.2.2.2.1, hHdr.2.2.2.2.2.2.2.2.1, hHdr.2.2.2.2.2.2.2.2.2.1, hHdr.2.2.2.2.2.2.2.2.2.2.1, hHdr.2.2.2.2.2.2.2.2.2.2.2.1,
    hHdr.2.2.2.2.2.2.2.2.2.2.2.2.1, hHdr.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hHdr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hHdr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hHdr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  change (do let x ← AsmCore.Process.parseProgramHeadersFor Arm64.Process.arm64ElfCfg elf 160 64 56 1 ph [] 0#64 0; let syms ← AsmCore.Process.parseSymtab elf 160 0 0 0
             let img' : AsmCore.Process.ElfImage := { entry := 0x400078#64, phdrVaddr := x.2.1, phnum := 1, segments := x.1, brkStart := BitVec.ofNat 64 x.2.2, symbols := syms }
             if !AsmCore.Process.ElfImage.WellFormedFor Arm64.Process.arm64ElfCfg img' then .error "ElfImage.parse: resulting segment layout failed WellFormed check (overlapping segments or invalid entry)" else pure img') = .ok img
  rw [hParsePh]; have hSym : AsmCore.Process.parseSymtab elf 160 0 0 0 = .ok [] := rfl
  simp only [bind, Except.bind, hSym, pure, Except.pure, hWf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, img]
private theorem mkMiniElf16K_pageSafe (code : List (BitVec 8)) (hC : code.length = 40) : Elf16KPageSafe (mkMiniElf phdr3_16k code) := by
  obtain ⟨img, hParse, _, _⟩ := mkMiniElf_parse phdr3_16k code (.inr rfl) hC
  exact ⟨⟨img, hParse⟩, by simp [checkElf16KPageSafe, collectPtLoad16KSpans, alignUp16K, allSpansPairwiseDisjoint, AsmCore.Process.listReadU64LE,
    AsmCore.Process.listReadU32LE, AsmCore.Process.listReadU16LE, ANE_PAGE_SIZE_16K, MMAP_MIN_ADDR_16K, mkMiniElf, ehdr0, ehdr1, ehdr2, ehdr3, phdr0, phdr1, phdr2, phdr3_16k, hC]⟩
private theorem mkMiniElf4K_not_pageSafe (code : List (BitVec 8)) (hC : code.length = 40) : ¬ Elf16KPageSafe (mkMiniElf phdr3_4k code) := by
  intro ⟨_, hCheck⟩; have hF : checkElf16KPageSafe (mkMiniElf phdr3_4k code) = false := by
    simp [checkElf16KPageSafe, collectPtLoad16KSpans, AsmCore.Process.listReadU64LE, AsmCore.Process.listReadU32LE, AsmCore.Process.listReadU16LE,
      ANE_PAGE_SIZE_16K, mkMiniElf, ehdr0, ehdr1, ehdr2, ehdr3, phdr0, phdr1, phdr2, phdr3_4k, hC]
  rw [hF] at hCheck; cases hCheck
private theorem miniInputs_valid (stdinBytes : List (BitVec 8)) : (miniInputs stdinBytes).Valid := by
  have hInit : AsmCore.Process.ProcessInit.ValidFor Arm64.Process.arm64Assumptions ({} : AsmCore.Process.ProcessInit) :=
    ⟨⟨by decide, rfl, ⟨rfl, rfl⟩, by decide, ⟨by simp, by simp⟩, by simp, by decide, by simp⟩, ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, ⟨rfl, rfl, rfl⟩⟩
  refine ⟨⟨by simp [miniInputs], by simp [miniInputs], fun s hs => by simp [miniInputs] at hs; subst hs; decide,
           by change ([] : List (BitVec 8)).length < AsmCore.PATH_MAX; decide,
           by change AsmCore.Process.argBytes { argv := [[0x76#8]] } ≤ AsmCore.Process.argLimit ({} : AsmCore.Process.ProcessInit).stackSize; decide⟩,
          hInit, ⟨by simp [miniInputs], by simp [miniInputs], by simp [miniInputs], by simp [miniInputs], by simp [miniInputs]⟩⟩
private theorem initVaneServerState_cpu {img : AsmCore.Process.ElfImage} {stdinBytes : List (BitVec 8)} {srvInit : VaneServerInit} {s0 : VaneState} {phdr3 code : List (BitVec 8)}
    (hSeg : img.segments = [{ start := 0x400000#64, perm := { r := true, w := false, x := true }, bytes := mkMiniElf phdr3 code ++ List.replicate 3936 0#8, nonAnonLen := 4096 }])
    (hEntry : img.entry = 0x400078#64) (hP : phdr3 = phdr3_4k ∨ phdr3 = phdr3_16k) (hC : code.length = 40) (hInit : initVaneServerState img (miniInputs stdinBytes) srvInit = .ok s0) :
    s0.cpu.status = .Running ∧ s0.cpu.pc = 0x400078#64 ∧ MemHasCode s0.cpu.mem code ∧ s0.cpu.os.stdoutBytes = [] ∧
    (srvInit.shm = none → srvInit.weights = none → s0.cpu.os.fs = AsmCore.Process.initFsState (miniInputs stdinBytes)) := by
  have hPreLen : (ehdr0 ++ (ehdr1 ++ (ehdr2 ++ (ehdr3 ++ (phdr0 ++ (phdr1 ++ (phdr2 ++ phdr3))))))).length = 120 := by
    rcases hP with rfl | rfl <;> simp [ehdr0, ehdr1, ehdr2, ehdr3, phdr0, phdr1, phdr2, phdr3_4k, phdr3_16k]
  unfold initVaneServerState at hInit
  cases hLoad : AsmCore.Process.ElfImage.loadState img (miniInputs stdinBytes) with
  | error _ => simp [hLoad, bind, Except.bind] at hInit
  | ok cpu0 =>
    rw [hLoad] at hInit
    have hCpu : cpu0.status = .Running ∧ cpu0.pc = 0x400078#64 ∧ MemHasCode cpu0.mem code ∧ cpu0.os.trace = [] ∧ cpu0.os.fs = AsmCore.Process.initFsState (miniInputs stdinBytes) := by
      unfold AsmCore.Process.ElfImage.loadState at hLoad; simp only [miniInputs, List.any_nil, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hLoad
      cases hStk : Arm64.Process.buildInitialStack img { argv := [[0x76#8]], stdin := stdinBytes } with
      | error _ => rw [hStk] at hLoad; split at hLoad <;> cases hLoad
      | ok p =>
        rcases p with ⟨sp, stackRegion⟩; rw [hStk] at hLoad; split at hLoad; · cases hLoad
        cases hLoad; refine ⟨rfl, hEntry, fun off hOff => ?_, rfl, rfl⟩
        let bytes := mkMiniElf phdr3 code ++ List.replicate 3936 0#8
        have hSub : (0x400078#64 + BitVec.ofNat 64 off - 0x400000#64).toNat = 120 + off := by have : off < 40 := (by omega); have h1 : 0x400078#64 + BitVec.ofNat 64 off - 0x400000#64 = BitVec.ofNat 64 (120 + off) := (by bv_omega); rw [h1, BitVec.toNat_ofNat]; omega
        have hEL : (mkMiniElf phdr3 code).length = 160 := by rcases hP with rfl | rfl <;> simp [mkMiniElf, ehdr0, ehdr1, ehdr2, ehdr3, phdr0, phdr1, phdr2, phdr3_4k, phdr3_16k, hC]
        have hBytesLen : bytes.length = 4096 := by rw [List.length_append, hEL, List.length_replicate]
        have hIn : (0x400078#64 + BitVec.ofNat 64 off - 0x400000#64).toNat < bytes.length := by omega
        have hByteEq : bytes[(0x400078#64 + BitVec.ofNat 64 off - 0x400000#64).toNat]'hIn = code[off]'hOff := by
          simp only [hSub]; have hElf : mkMiniElf phdr3 code = (ehdr0 ++ (ehdr1 ++ (ehdr2 ++ (ehdr3 ++ (phdr0 ++ (phdr1 ++ (phdr2 ++ phdr3))))))) ++ code := by simp only [mkMiniElf, List.append_assoc]
          rw [List.getElem_append_left (by rw [hEL]; omega)]; simp only [hElf]; rw [List.getElem_append_right (by rw [hPreLen]; omega)]; simp only [hPreLen, Nat.add_sub_cancel_left]
        have hBase : AsmCore.Snapshot.loadCellAt (img.segments ++ [stackRegion]) (0x400078#64 + BitVec.ofNat 64 off) =
            some (some ({ r := true, w := false, x := true }, { anon := if (0x400078#64 + BitVec.ofNat 64 off - 0x400000#64).toNat < 4096 then false else true }), code[off]'hOff) := by
          rw [hSeg]; dsimp only [List.cons_append, AsmCore.Snapshot.loadCellAt, List.findSome?]; rw [dite_eq_left_of_eq_true (eq_true hIn), hByteEq]
        exact ⟨{ anon := if (0x400078#64 + BitVec.ofNat 64 off - 0x400000#64).toNat < 4096 then false else true }, rfl, by simp [AsmCore.Mem.mapZero, AsmCore.Mem.perm, hBase]⟩
    have hRes : ∃ fs2, s0.cpu = { cpu0 with os := cpu0.os.setFs fs2 } ∧ (srvInit.shm = none → srvInit.weights = none → fs2 = cpu0.os.fs) := by
      cases hS : srvInit.shm <;> cases hW : srvInit.weights <;> simp [hS, hW, bind, Except.bind, pure, Except.pure] at hInit
      · rw [← hInit]; exact ⟨cpu0.os.fs, rfl, fun _ _ => rfl⟩
      · split at hInit <;> (try cases hInit); exact ⟨_, rfl, fun _ h => by cases h⟩
      · split at hInit <;> (try cases hInit); exact ⟨_, rfl, fun h _ => by cases h⟩
      · split at hInit <;> (try cases hInit); split at hInit <;> (try cases hInit); exact ⟨_, rfl, fun h _ => by cases h⟩
    obtain ⟨fs2, hEqCpu, hFsEq⟩ := hRes; obtain ⟨hRun, hPc, hMem, hTr, hFs0⟩ := hCpu
    exact ⟨by rw [hEqCpu]; exact hRun, by rw [hEqCpu]; exact hPc, by rw [hEqCpu]; exact hMem, by rw [hEqCpu]; simp [AsmCore.LinuxOsState.stdoutBytes, AsmCore.LinuxOsState.setFs, hTr], fun hs hw => by rw [hEqCpu]; simp [AsmCore.LinuxOsState.setFs, hFsEq hs hw, hFs0]⟩
private theorem fetchMem_of_memHasCode {m : AsmCore.Mem AsmCore.LinuxVmMeta} {code : List (BitVec 8)} (hMem : MemHasCode m code) (off : Nat) (hAlign : off % 4 = 0)
    (hBound : off + 3 < code.length) (w : BitVec 32) (inst : Arm64.Instr)
    (hWord : code.getD (off + 3) 0#8 ++ code.getD (off + 2) 0#8 ++ code.getD (off + 1) 0#8 ++ code.getD off 0#8 = w) (hDec : Arm64.decode w = some inst) :
    baseCpuProgram.fetchMem m (0x400078#64 + BitVec.ofNat 64 off) = some inst := by
  obtain ⟨_, _, hc0⟩ := hMem off (by omega); obtain ⟨_, _, hc1⟩ := hMem (off + 1) (by omega); obtain ⟨_, _, hc2⟩ := hMem (off + 2) (by omega); obtain ⟨_, _, hc3⟩ := hMem (off + 3) (by omega)
  have hMod : (0x400078#64 + BitVec.ofNat 64 off).toNat % 4 = 0 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; change (4194424 + off % 18446744073709551616) % 18446744073709551616 % 4 = 0; omega
  have hA1 : 0x400078#64 + BitVec.ofNat 64 off + 1#64 = 0x400078#64 + BitVec.ofNat 64 (off + 1) := (by bv_omega); have hA2 : 0x400078#64 + BitVec.ofNat 64 off + 2#64 = 0x400078#64 + BitVec.ofNat 64 (off + 2) := (by bv_omega)
  have hA3 : 0x400078#64 + BitVec.ofNat 64 off + 3#64 = 0x400078#64 + BitVec.ofNat 64 (off + 3) := (by bv_omega); have hA11 : 0x400078#64 + BitVec.ofNat 64 (off + 1) + 1#64 = 0x400078#64 + BitVec.ofNat 64 (off + 2) := (by bv_omega)
  have hA21 : 0x400078#64 + BitVec.ofNat 64 (off + 2) + 1#64 = 0x400078#64 + BitVec.ofNat 64 (off + 3) := (by bv_omega)
  have hW' : code[off + 3] ++ code[off + 2] ++ code[off + 1] ++ code[off] = w := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : off + 3 < code.length), List.getElem?_eq_getElem (by omega : off + 2 < code.length), List.getElem?_eq_getElem (by omega : off + 1 < code.length), List.getElem?_eq_getElem (by omega : off < code.length)] using hWord
  unfold Arm64.CpuProgram.fetchMem; simp only [hMod, ne_eq, not_true_eq_false, ↓reduceIte]
  have hExec : m.canExec (0x400078#64 + BitVec.ofNat 64 off) 4 = true := by simp [AsmCore.Mem.canExec, AsmCore.Mem.allPerm, AsmCore.Mem.perm, hA1, hA11, hA21, hc0, hc1, hc2, hc3]
  have hRead : m.read32 (0x400078#64 + BitVec.ofNat 64 off) = w := by simp [AsmCore.Mem.read32, AsmCore.Mem.read8, BitVec.add_zero, hA1, hA2, hA3, hc0, hc1, hc2, hc3, hW']
  rw [hExec, hRead, hDec]; rfl
private theorem step_moveWide {target : Target} {s : VaneState} {op : Arm64.MoveWideOp} {rd : BitVec 5} {imm : BitVec 16} {shift : Nat} (hRun : s.cpu.status = .Running)
    (hFetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some (.moveWide .W64 op (Arm64.Reg.gpr rd) imm shift)) :
    let s' : VaneState := { cpu := Arm64.execInstPure (.moveWide .W64 op (Arm64.Reg.gpr rd) imm shift) s.cpu, dev := s.dev }
    VaneServerStepEff target s s' [] ∧ s'.cpu.status = .Running ∧ s'.cpu.pc = s.cpu.pc + 4#64 ∧ s'.cpu.mem = s.cpu.mem ∧ s'.cpu.os = s.cpu.os := by
  refine ⟨.exec_cpu hRun hFetch (by intro h; cases h) (.exec hRun hFetch (by intro h; cases h)), ?_, ?_, ?_, ?_⟩ <;>
    simp [Arm64.execInstPure, Arm64.execMoveWide, Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64, Arm64.CpuState.advancePC, hRun]
private theorem step_svc_exit {target : Target} {s : VaneState} (hRun : s.cpu.status = .Running) (hFetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some (.system false 0#16))
    (hX8 : s.cpu.readReg64 Arm64.Reg.x8 = Arm64.SYS_EXIT_GROUP) :
    let sRaw : VaneState := { cpu := Arm64.execExit s.cpu, dev := s.dev }
    let s' : VaneState := { cpu := { Arm64.wrapSvcState s.cpu sRaw.cpu with sve := s.cpu.sve }, dev := s.dev }
    VaneServerStepEff target s s' [] ∧ s'.cpu.status = .Exited (s.cpu.readReg64 Arm64.Reg.x0 &&& 0xff#64) := by
  intro sRaw s'; have hSvc : evalVaneServerSvcRel target s s' [] := by
    refine ⟨sRaw, s.cpu.sve, ?_, rfl, rfl⟩; unfold vaneServerSvcRel; rw [hX8]
    simp [Arm64.SYS_EXIT_GROUP, Arm64.SYS_OPENAT, Arm64.SYS_IOCTL, Arm64.SYS_CLOSE, Arm64.SYS_READ, Arm64.SYS_WRITE, SYS_MMAP, SYS_MUNMAP, Arm64.SYS_PPOLL, Arm64.SYS_EXIT, sRaw]
  exact ⟨.exec_svc hRun hFetch hSvc, by simp [s', sRaw, Arm64.wrapSvcState, Arm64.execExit, AsmCore.execExit, Arm64.applySyscallResult, AsmCore.SyscallResult.halt]⟩
private theorem step_svc_write1 {target : Target} {s : VaneState} {buf : BitVec 64} {b : BitVec 8} (hRun : s.cpu.status = .Running)
    (hFetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some (.system false 0#16)) (hX8 : s.cpu.readReg64 Arm64.Reg.x8 = Arm64.SYS_WRITE)
    (hX0 : s.cpu.readReg64 Arm64.Reg.x0 = 1#64) (hX1 : s.cpu.readReg64 Arm64.Reg.x1 = buf) (hX2 : s.cpu.readReg64 Arm64.Reg.x2 = 1#64) (hBuf : buf.toNat + 1 ≤ Arm64.USER_VA_LIMIT)
    (hFd1 : s.cpu.os.fs.fds 1#64 = some { path := "", accMode := .wronly, append := false, cloexec := false, offset := 0, kind := .stdio })
    (hOpen : s.cpu.os.fs.isStdioClosed 1#64 = false) (hCanRead : s.cpu.mem.canRead buf 1 = true) (hRead : s.cpu.mem.readBytes buf 1 = [b]) :
    let os' := s.cpu.os.appendTrace (AsmCore.TraceEvent.ofBytes .stdout [b])
    let sRaw : VaneState := { cpu := Arm64.applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem os' 1#64), dev := s.dev }
    let s' : VaneState := { cpu := { Arm64.wrapSvcState s.cpu sRaw.cpu with sve := s.cpu.sve }, dev := s.dev }
    VaneServerStepEff target s s' [] ∧ s'.cpu.status = .Running ∧ s'.cpu.pc = s.cpu.pc + 4#64 ∧ s'.cpu.mem = s.cpu.mem ∧ s'.cpu.os.trace = s.cpu.os.trace ++ [.writeByte .stdout b] := by
  intro os' sRaw s'; have hSvc : evalVaneServerSvcRel target s s' [] := by
    refine ⟨sRaw, s.cpu.sve, ?_, rfl, rfl⟩; unfold vaneServerSvcRel; rw [hX8]
    simp only [Arm64.SYS_WRITE, Arm64.SYS_OPENAT, Arm64.SYS_IOCTL, Arm64.SYS_CLOSE, Arm64.SYS_READ, beq_iff_eq]
    have hNe : (64#64 ≠ 56#64) ∧ (64#64 ≠ 29#64) ∧ (64#64 ≠ 57#64) ∧ (64#64 ≠ 63#64) := by decide
    simp only [hNe.1, hNe.2.1, hNe.2.2.1, hNe.2.2.2, ↓reduceIte, and_true]; unfold evalPipeWriteRel; rw [hX0, hX1, hX2, hFd1, hOpen]
    have h1 : (1#64).truncate 32 = 1#32 := rfl; have h2 : min (1#64).toNat Arm64.MAX_RW_COUNT = 1 := by decide
    simp only [h1, h2, beq_self_eq_true, ↓reduceIte, hCanRead, AsmCore.FdAccessMode.canWrite, show (1 == 0) = false from rfl, Bool.false_eq_true, Bool.not_false, Bool.and_true,
      show decide (buf.toNat + (1#64).toNat ≤ Arm64.USER_VA_LIMIT) = true from decide_eq_true hBuf]; exact Or.inr ⟨1, Nat.le_refl 1, Nat.le_refl 1, by simp [sRaw, os', hRead]⟩
  have hMem : (Arm64.wrapSvcState s.cpu sRaw.cpu).mem = s.cpu.mem := by cases hm : s.cpu.mem with | mk cells => simp [Arm64.wrapSvcState, sRaw, AsmCore.SyscallResult.retVal, hm]
  exact ⟨.exec_svc hRun hFetch hSvc, by simp [s', sRaw, Arm64.wrapSvcState, AsmCore.SyscallResult.retVal, hRun], by simp [s', sRaw, Arm64.wrapSvcState, AsmCore.SyscallResult.retVal],
    hMem, by simp [s', sRaw, os', Arm64.wrapSvcState, AsmCore.SyscallResult.retVal, AsmCore.LinuxOsState.appendTrace, AsmCore.TraceEvent.ofBytes]⟩
private inductive StepChain (t : Target) : VaneState → List VaneState → Prop
  | single (s : VaneState) : StepChain t s [s]
  | cons {a b : VaneState} {rest : List VaneState} : VaneServerStepEff t a b [] → StepChain t b rest → StepChain t a (a :: rest)
private theorem reaches_mem_of_chain {t : Target} {P : VaneState → List VaneEffect → Prop} {s : VaneState} {xs : List VaneState} (hCh : StepChain t s xs)
    (hLast : ∀ z, xs.getLast? = some z → z.cpu.status ≠ .Running) (hR : VaneServerStepReachesTrace t P s []) : ∃ x ∈ xs, P x [] := by
  induction hCh with
  | single a => cases hR with | here h => exact ⟨a, .head _, h⟩ | step hr _ _ => exact absurd hr (hLast a rfl)
  | @cons a b rest hStep hTail ih => cases hR with | here h => exact ⟨a, .head _, h⟩ | step _ _ hn =>
      obtain ⟨x, hx, hP⟩ := ih (fun z hz => hLast z (by rw [List.getLast?_cons, hz]; rfl)) (hn _ [] hStep); exact ⟨x, .tail _ hx, hP⟩
private theorem stepChain_suffix {t : Target} {s : VaneState} {xs : List VaneState} (hCh : StepChain t s xs) :
    ∀ {x}, x ∈ xs → ∃ ys, StepChain t x ys ∧ (∀ y ∈ ys, y ∈ xs) ∧ ys.getLast? = xs.getLast? := by
  induction hCh with
  | single a => intro x hx; cases hx with | head => exact ⟨[a], .single a, fun _ h => h, rfl⟩ | tail _ h => cases h
  | @cons a b rest hStep hTail ih =>
    have hNe : rest ≠ [] := by cases hTail <;> simp
    intro x hx; cases hx with
    | head => exact ⟨_, .cons hStep hTail, fun _ h => h, rfl⟩
    | tail _ hx' => obtain ⟨ys, hC, hSub, hL⟩ := ih hx'; exact ⟨ys, hC, fun y hy => .tail _ (hSub y hy), by rw [hL, List.getLast?_cons, List.getLast?_eq_some_getLast hNe]; rfl⟩
private theorem exec_exit_stub {target : Target} {s0 : VaneState} (exitImm : BitVec 16) (hRun : s0.cpu.status = .Running) (hPc : s0.cpu.pc = 0x400078#64)
    (hF0 : baseCpuProgram.fetchMem s0.cpu.mem 0x400078#64 = some (.moveWide .W64 .MOVZ (Arm64.Reg.gpr 0#5) exitImm 0))
    (hF1 : baseCpuProgram.fetchMem s0.cpu.mem 0x40007c#64 = some (.moveWide .W64 .MOVZ (Arm64.Reg.gpr 8#5) 94#16 0))
    (hF2 : baseCpuProgram.fetchMem s0.cpu.mem 0x400080#64 = some (.system false 0#16)) :
    ∃ s1 s2 s3, StepChain target s0 [s0, s1, s2, s3] ∧ (∀ s ∈ [s0, s1, s2], s.cpu.status = .Running ∧ s.cpu.os = s0.cpu.os) ∧ s3.cpu.status = .Exited (exitImm.zeroExtend 64 &&& 0xff#64) := by
  have st1 := step_moveWide (target := target) hRun (by rw [hPc]; exact hF0)
  have st2 := step_moveWide (target := target) st1.2.1 (by rw [st1.2.2.1, hPc, st1.2.2.2.1]; exact hF1)
  have h2X8 : (Arm64.execInstPure (.moveWide .W64 .MOVZ (Arm64.Reg.gpr 8#5) 94#16 0) (Arm64.execInstPure (.moveWide .W64 .MOVZ (Arm64.Reg.gpr 0#5) exitImm 0) s0.cpu)).readReg64 Arm64.Reg.x8 = Arm64.SYS_EXIT_GROUP := by
    simp [Arm64.execInstPure, Arm64.execMoveWide, Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64, Arm64.CpuState.advancePC, Arm64.CpuState.readReg64, Arm64.RegFile.write, Arm64.RegFile.read, Arm64.SYS_EXIT_GROUP]
  have h2X0 : (Arm64.execInstPure (.moveWide .W64 .MOVZ (Arm64.Reg.gpr 8#5) 94#16 0) (Arm64.execInstPure (.moveWide .W64 .MOVZ (Arm64.Reg.gpr 0#5) exitImm 0) s0.cpu)).readReg64 Arm64.Reg.x0 = exitImm.zeroExtend 64 := by
    simp [Arm64.execInstPure, Arm64.execMoveWide, Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64, Arm64.CpuState.advancePC, Arm64.CpuState.readReg64, Arm64.RegFile.write, Arm64.RegFile.read]
  have st3 := step_svc_exit (target := target) st2.2.1 (by rw [st2.2.2.1, st1.2.2.1, hPc, st2.2.2.2.1, st1.2.2.2.1]; exact hF2) h2X8
  refine ⟨_, _, _, .cons st1.1 (.cons st2.1 (.cons st3.1 (.single _))), ?_, by rw [st3.2, h2X0]⟩
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl | rfl; exact ⟨hRun, rfl⟩; exact ⟨st1.2.1, st1.2.2.2.2⟩; exact ⟨st2.2.1, st2.2.2.2.2.trans st1.2.2.2.2⟩
private theorem exit_stub_terminated_code {target : Target} {s0 s1 s2 s3 sf : VaneState} {exitCode : BitVec 64} {out : AsmCore.Process.ProcessOutcome}
    (hPre : ∀ s ∈ [s0, s1, s2], s.cpu.status = .Running ∧ s.cpu.os = s0.cpu.os) (hExit : s3.cpu.status = .Exited exitCode) (hMem : sf ∈ [s0, s1, s2, s3])
    (hT : AsmCore.Process.ProcessTerminatedOutcome (vaneServerMachine target) sf out) : out.exitCode = exitCode := by
  have hNR : ∀ {z}, z.cpu.status = .Running → ¬ AsmCore.Process.ProcessTerminatedOutcome (vaneServerMachine target) z out := fun hz h => by
    rcases h with ⟨_, hE, _⟩ | ⟨_, hS, _⟩; (· simp [vaneServerMachine, hz] at hE); simp [vaneServerMachine, hz] at hS
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl; exact absurd hT (hNR (hPre sf (by simp)).1); exact absurd hT (hNR (hPre sf (by simp)).1); exact absurd hT (hNR (hPre sf (by simp)).1)
  rcases hT with ⟨_, hE, rfl⟩ | ⟨_, hS, _⟩; (· simp [vaneServerMachine, hExit] at hE; subst hE; rfl); simp [vaneServerMachine, hExit] at hS

-- 2. Part 1 — Non-Vacuity Witnesses
def tinyReluGraph : OnnxGraph :=
  { name := "tiny_relu", inputs := #[{ name := "x", elemType := onnxFloat16, hasShape := true, dims := #[{ value := 1, hasValue := true }, { value := 1, hasValue := true }, { value := 2, hasValue := true }, { value := 1, hasValue := true }] }],
    outputs := #[{ name := "y", elemType := onnxFloat16, hasShape := true, dims := #[{ value := 1, hasValue := true }, { value := 1, hasValue := true }, { value := 2, hasValue := true }, { value := 1, hasValue := true }] }],
    nodes := #[{ opType := "Relu", name := "r0", inputs := #["x"], outputs := #["y"] }] }
def tinyReluDims : TensorDims := { c := 1, h := 2, w := 1 }
def tinyReluInSurf : Machine.Surface UInt16 := surfaceOf tinyReluDims fun _ r _ => if r.val == 0 then 0x3c00 else 0xbc00
def tinyReluOutSurf : Machine.Surface UInt16 := surfaceOf tinyReluDims fun _ r _ => if r.val == 0 then 0x3c00 else 0x0000
private theorem surfaceOf_clean {d : TensorDims} {t : Tensor UInt16 d} (hN : ∀ ch r col, isF16NaN (t ch r col) = false) (hE : ∀ ch r col, neNorm (t ch r col) = t ch r col) :
    (∀ (j : Fin (surfaceOf d t).size) (u : UInt16), (surfaceOf d t)[j.val]'j.isLt = some u → isF16NaN u = false) ∧
    (∀ (j : Fin (surfaceOf d t).size) (u : UInt16), (surfaceOf d t)[j.val]'j.isLt = some u → neNorm u = u) :=
  ⟨fun j u hj => by unfold surfaceOf at hj; simp only [Array.getElem_ofFn] at hj; split at hj <;> cases hj; exact hN _ _ _,
   fun j u hj => by unfold surfaceOf at hj; simp only [Array.getElem_ofFn] at hj; split at hj <;> cases hj; exact hE _ _ _⟩

/-- Unconditional concrete non-vacuity witness on a 1-node FP16 `Relu` graph (`+1.0 ↦ +1.0`, `-1.0 ↦ +0.0`). -/
theorem nonvac_tinyReluGraph_eval :
    ∃ (inSpecs : Array OnnxInputSpec) (inputs outSurfs : Array (Machine.Surface UInt16)),
      extractOnnxInputSpecs tinyReluGraph = .ok inSpecs ∧ inputs.size = inSpecs.size ∧ InputsNonNaN inputs ∧ InputsNeNorm inputs ∧
      evalOnnxGraph 17 tinyReluGraph inputs = .ok outSurfs ∧ outSurfs.size = 1 ∧
      elem tinyReluDims (outSurfs.getD 0 #[]) ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ = some 0x3c00 ∧
      elem tinyReluDims (outSurfs.getD 0 #[]) ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ = some 0x0000 := by
  have hInSpecs : extractOnnxInputSpecs tinyReluGraph = Except.ok #[{ name := "x", shape := [1, 1, 2, 1], dims := tinyReluDims, shapeValid := rfl }] := by
    simp [extractOnnxInputSpecs, extractOnnxAllInitSpecsWithF32, extractOnnxAllInitSpecsWithF32Aux, extractOnnxInputSpecsAux, parseOnnxInputSpec, parseStaticOnnxShape, onnxShapeToDims?, logicalToDims?, tinyReluGraph, tinyReluDims, bind, Except.bind, pure, Except.pure, bne_self_eq_false]; rfl
  have hCleanBits : isF16NaN 0x3c00 = false ∧ isF16NaN 0xbc00 = false ∧ neNorm 0x3c00 = 0x3c00 ∧ neNorm 0xbc00 = 0xbc00 := by decide
  have hInClean := surfaceOf_clean (d := tinyReluDims) (t := fun _ r _ => if r.val == 0 then 0x3c00 else 0xbc00)
    (fun _ r _ => match r with | ⟨0, _⟩ => hCleanBits.1 | ⟨1, _⟩ => hCleanBits.2.1 | ⟨_ + 2, h⟩ => by simp [tinyReluDims] at h; omega)
    (fun _ r _ => match r with | ⟨0, _⟩ => hCleanBits.2.2.1 | ⟨1, _⟩ => hCleanBits.2.2.2 | ⟨_ + 2, h⟩ => by simp [tinyReluDims] at h; omega)
  have h0 : ∀ i : Fin #[tinyReluInSurf].size, i.val = 0 := fun i => by have h := i.isLt; change i.val < 1 at h; omega
  have hNN : InputsNonNaN #[tinyReluInSurf] := fun i j u hj => by have hi := h0 i; cases i; subst hi; exact hInClean.1 j u hj
  have hNe : InputsNeNorm #[tinyReluInSurf] := fun i j u hj => by have hi := h0 i; cases i; subst hi; exact hInClean.2 j u hj
  have hEval : evalOnnxGraph 17 tinyReluGraph #[tinyReluInSurf] = Except.ok #[tinyReluOutSurf] := by
    have hInit : extractOnnxAllInitSpecsWithQuant tinyReluGraph = Except.ok (#[], [], []) := by simp [extractOnnxAllInitSpecsWithQuant, extractOnnxAllInitSpecsWithQuantAux, tinyReluGraph, bind, Except.bind, pure, Except.pure]
    unfold evalOnnxGraph; rw [hInit, hInSpecs]; have hNeq : (onnxFloat16 != onnxFloat16) = false := bne_self_eq_false _
    simp only [bind, Except.bind, pure, Except.pure, tinyReluGraph, Array.isEmpty, List.size_toArray, buildOnnxInputEnv, buildOnnxInitEnv, evalOnnxNodes, evalOnnxNode,
      checkOutputsDisjointFromInt64, checkOutputsDisjointFromQuant, checkOutputsDisjointFromDeq, collectOnnxOutputs, checkOnnxOutputInfo, parseStaticOnnxShape, logicalToDims?, tinyReluDims, hNeq, Bool.and_false]; rfl
  exact ⟨_, #[tinyReluInSurf], #[tinyReluOutSurf], hInSpecs, rfl, hNN, hNe, hEval, rfl, by decide, by decide⟩

private theorem singleNeFpComplete (fp : VerifiedTaskFootprint) (hNe : fp.engine = .ne) (hNoPe1 : fp.sync.src1WaitPe22 = false) (hNoPeH : fp.sync.src1HandoffPe = false) (hNoPe2 : fp.sync.src2WaitPe22 = false) :
    ∃ stEnd, ConcTrace #[fp] initConcState (seqTrace 1) stEnd ∧ allDone 1 stEnd := by
  have hSz : 0 < (#[fp] : Array VerifiedTaskFootprint).size := by simp
  have hS1 : canStartOp #[fp] initConcState (.s1 0) :=
    ⟨hSz, rfl, fun _ => ⟨fun _ j hj _ => by omega, fun h => by simp [hNoPe1] at h⟩, fun h => by simp [hNoPeH] at h, fun h => by omega, fun h => by omega, fun h => by simp [hNe] at h, fun _ _ hp => by omega⟩
  let st1 := setMicroOpDone initConcState (.s1 0)
  have hS2 : canStartOp #[fp] st1 (.s2 0) := ⟨hSz, rfl, ⟨fun _ j hj _ => by omega, fun h => by simp [hNoPe2] at h⟩, fun h => by omega, fun _ => rfl⟩
  let st2 := setMicroOpDone st1 (.s2 0); have hC : canStartOp #[fp] st2 (.c 0) := ⟨hSz, rfl, rfl, rfl, fun h => by simp [hNe] at h, ⟨fun _ j hj _ => by omega, fun h => by simp [hNoPe1] at h⟩⟩
  let st3 := setMicroOpDone st2 (.c 0); have hR : canStartOp #[fp] st3 (.r 0) := ⟨hSz, rfl, rfl⟩
  exact ⟨setMicroOpDone st3 (.r 0), .cons (.step hS1) (.cons (.step hS2) (.cons (.step hC) (.cons (.step hR) (.nil _)))), fun i hi => by have hi0 : i = 0 := (by omega); subst hi0; simp [st1, st2, st3, setMicroOpDone]⟩

/-- Unconditional concrete witness that `seqTrace 1` completes `ConcTrace` and `allDone 1`. -/
theorem nonvac_concTrace_single_ne : ∃ (fps : Array VerifiedTaskFootprint) (stEnd : ConcState), fps.size = 1 ∧ ConcTrace fps initConcState (seqTrace 1) stEnd ∧ allDone 1 stEnd := by
  let fp : VerifiedTaskFootprint := { taskIndex := 0, kind := .neAct, engine := .ne, isMultiBatch := false, l2Accesses := #[], dramAccesses := #[], sync := default, extProducerTask := none }
  obtain ⟨stEnd, hTr, hDone⟩ := singleNeFpComplete fp rfl rfl rfl rfl; exact ⟨#[fp], stEnd, rfl, hTr, hDone⟩

/-- Non-vacuity witness for `S_compileOnnxBytes_e2e_sound`: all 4 inner hypotheses are jointly satisfiable. -/
theorem nonvac_compileOnnxBytes_e2e_sound (rawOnnx : ByteArray) (opts : CompileOnnxOpts) (chain : VerifiedUnifiedChain) (model : OnnxModel) (inSpecs : Array OnnxInputSpec)
    (hSafe : SafeUnifiedChain chain) (hParse : parseOnnx rawOnnx = .ok model) (hInSpecs : extractOnnxInputSpecs model.graph = .ok inSpecs)
    (hSingleNe : ∀ (s : Fin (unifiedChainStepCount chain)) hwx info summary fps,
      unifiedChainStepHwx? chain s.val = some (hwx, info) → Vane.Hwx.validateHwx hwx = .ok info → verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps) →
      ∃ fp, fps = #[fp] ∧ fp.engine = .ne ∧ fp.sync.src1WaitPe22 = false ∧ fp.sync.src1HandoffPe = false ∧ fp.sync.src2WaitPe22 = false) :
    ∃ (inputs : Array (Machine.Surface UInt16)) (stepTraces : Array (List MicroOp)),
      ValidOnnxInputs rawOnnx opts inputs ∧ (unifiedChainRequiresNonNaNInputs chain = true → InputsNonNaN inputs) ∧
      (unifiedChainRequiresNeNormInputs chain = true → InputsNeNorm inputs) ∧ ValidCompleteSchedule chain stepTraces := by
  let inputs : Array (Machine.Surface UInt16) := inSpecs.map fun sp => surfaceOf sp.dims fun _ _ _ => 0x0000
  let stepTraces : Array (List MicroOp) := Array.replicate (unifiedChainStepCount chain) (seqTrace 1)
  refine ⟨inputs, stepTraces, ⟨model, inSpecs, hParse, hInSpecs, by simp [inputs], fun i => ⟨fun _ _ _ => 0x0000, by simp [inputs]⟩⟩,
    fun _ i j u hj => by have hG : inputs[i.val]'i.isLt = surfaceOf (inSpecs[i.val]'(by simpa [inputs] using i.isLt)).dims fun _ _ _ => 0x0000 := by simp [inputs]
                         exact (surfaceOf_clean (fun _ _ _ => rfl) (fun _ _ _ => rfl)).1 ⟨j.val, by simpa [hG] using j.isLt⟩ u (by simpa [hG] using hj),
    fun _ i j u hj => by have hG : inputs[i.val]'i.isLt = surfaceOf (inSpecs[i.val]'(by simpa [inputs] using i.isLt)).dims fun _ _ _ => 0x0000 := by simp [inputs]
                         exact (surfaceOf_clean (fun _ _ _ => rfl) (fun _ _ _ => rfl)).2 ⟨j.val, by simpa [hG] using j.isLt⟩ u (by simpa [hG] using hj),
    ⟨by simp [stepTraces], fun s => by
      obtain ⟨hwx, info, summary, fps, hStep, _, hVal, hVer⟩ := hSafe.2 s; obtain ⟨fp, rfl, hEng, hP1, hPH, hP2⟩ := hSingleNe s hwx info summary fps hStep hVal hVer
      obtain ⟨stEnd, hTr, hDone⟩ := singleNeFpComplete fp hEng hP1 hPH hP2; exact ⟨hwx, info, summary, #[fp], stEnd, hStep, hVal, hVer, by simpa [stepTraces] using hTr, hDone⟩⟩⟩

def tinyLlmSpec (preOnnx decOnnx lmOnnx : ByteArray := ByteArray.empty) : LlmModelSpec :=
  { hiddenSize := 2, numLayers := 1, numKVHeads := 1, headDim := 2, vocabSize := 2, ctxLen := 4, prefillLen := 2, maxSlots := 2, topK := 1, maxPrefillTokens := 4,
    embedTable := ByteArray.mk (Array.replicate 8 0), cosTable := ByteArray.mk (Array.replicate 8 0), sinTable := ByteArray.mk (Array.replicate 8 0), maskFP16 := 0x0000,
    prefillChunks := #[{ rawOnnx := preOnnx, layerStart := 0, layerCount := 1 }], decodeChunks := #[{ rawOnnx := decOnnx, layerStart := 0, layerCount := 1 }],
    finalNorm := none, lmHeadChunks := #[{ rawOnnx := lmOnnx, vocabStart := 0, vocabCount := 2 }] }
def tinyLlmCounts : LlmExecPlanCounts := { prefillSteps := #[1], decodeSteps := #[1], finalNormSteps := 0, lmHeadSteps := #[1] }

/-- Unconditional concrete witness for `LlmModelSpec.Valid` and `LlmExecPlanCounts.ValidFor`. -/
theorem nonvac_tinyLlmModelSpec_valid (preOnnx decOnnx lmOnnx : ByteArray) :
    (tinyLlmSpec preOnnx decOnnx lmOnnx).Valid ∧ tinyLlmCounts.ValidFor (tinyLlmSpec preOnnx decOnnx lmOnnx) := by
  have hZ : fp16TableClean (ByteArray.mk (Array.replicate 8 0)) := ⟨rfl, fun i hi => match i with | 0 | 1 | 2 | 3 => by decide | _ + 4 => by simp [ByteArray.size] at hi; omega⟩
  have h1 : ∀ i : Fin 1, 0 < (#[1] : Array Nat)[i]'i.isLt := fun i => match i with | ⟨0, _⟩ => Nat.zero_lt_one
  dsimp only [LlmModelSpec.Valid, LlmExecPlanCounts.ValidFor, tinyLlmSpec, tinyLlmCounts]
  exact ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by simp [layerChunksContiguous], by simp, by simp [layerChunksContiguous], by simp, by simp [lmHeadChunksContiguous], rfl, rfl, rfl, hZ, hZ, hZ, rfl, rfl⟩, ⟨rfl, h1, rfl, h1, rfl, rfl, h1⟩⟩

/-- Non-vacuity witness closing the `.freeSlot` (`expectedExecs = 0`) gap in `LlmServerE2E`:
    proves BOTH direct `.prefillChunk` and `.decodeBatch` reach `llmServerSpecStep = .ok ... execs` with `0 < execs`. -/
theorem nonvac_llmServer_prefill_and_decode_execs (preOnnx decOnnx lmOnnx : ByteArray) (hTotal : LlmModelChunksTotal (tinyLlmSpec preOnnx decOnnx lmOnnx)) :
    let spec := tinyLlmSpec preOnnx decOnnx lmOnnx
    (∃ σ' newPos execs, validLlmServerReq spec (initLlmServerState spec) (.prefillChunk 1 0 0 [0, 1]) ∧
      llmServerSpecStep spec tinyLlmCounts (initLlmServerState spec) (.prefillChunk 1 0 0 [0, 1]) = .ok σ' (.prefillOk 1 0 newPos) execs ∧ 0 < execs) ∧
    (∃ σ' tok execs, validLlmServerReq spec (initLlmServerState spec) (.decodeBatch 2 0 [{ kvSlot := 0, pos := 0, token := 0, flags := DECODE_FLAG_NO_LOGITS }]) ∧
      llmServerSpecStep spec tinyLlmCounts (initLlmServerState spec) (.decodeBatch 2 0 [{ kvSlot := 0, pos := 0, token := 0, flags := DECODE_FLAG_NO_LOGITS }]) = .ok σ' (.decodeTokens 2 [tok]) execs ∧ 0 < execs) := by
  intro spec
  have hCL : ∀ (ds : List TensorDims), let arr := (ds.map fun d => surfaceOf d fun _ _ _ => 0x0000).toArray; SurfacesHaveDims ds arr ∧ InputsNonNaN arr ∧ InputsNeNorm arr := fun ds => by
    intro arr; refine ⟨⟨by simp [arr], fun i => ⟨fun _ _ _ => 0x0000, by simp [arr]⟩⟩,
      fun i j u hj => by have hG : arr[i.val]'i.isLt = surfaceOf (ds[i.val]'(by simpa [arr] using i.isLt)) fun _ _ _ => 0x0000 := by simp [arr]
                         exact (surfaceOf_clean (fun _ _ _ => rfl) (fun _ _ _ => rfl)).1 ⟨j.val, by simpa [hG] using j.isLt⟩ u (by simpa [hG] using hj),
      fun i j u hj => by have hG : arr[i.val]'i.isLt = surfaceOf (ds[i.val]'(by simpa [arr] using i.isLt)) fun _ _ _ => 0x0000 := by simp [arr]
                         exact (surfaceOf_clean (fun _ _ _ => rfl) (fun _ _ _ => rfl)).2 ⟨j.val, by simpa [hG] using j.isLt⟩ u (by simpa [hG] using hj)⟩
  have hGet0 : (initLlmServerState spec).getSlot? 0 = some (initLlmKvSlotState spec) := rfl
  refine ⟨?_, ?_⟩
  · let ds : List TensorDims := [{ c := 2, h := 1, w := 2 }, { c := 1, h := 1, w := 2 }, { c := 1, h := 1, w := 2 }, { c := 1, h := 2, w := 4 }, { c := 1, h := 2, w := 2 }, { c := 1, h := 2, w := 2 }]
    let inp := buildPrefillChunkInputsAux spec (initLlmKvSlotState spec).kCache (initLlmKvSlotState spec).vCache 0 0 0 1
      #[packEmbedPrefill spec.embedTable 2 #[0, 1], (packRoPEPrefill spec.cosTable spec.sinTable 0 2 2).1, (packRoPEPrefill spec.cosTable spec.sinTable 0 2 2).2, fillPrefillMask 0 2 4 0x0000]
    have hInEq : inp = (ds.map fun d => surfaceOf d fun _ _ _ => 0x0000).toArray := by dsimp only [inp, buildPrefillChunkInputsAux, spec, tinyLlmSpec, initLlmKvSlotState, ds]; decide
    have hC6 := hCL ds; have hDE : llmLayerChunkInDims spec spec.prefillLen 1 = ds := by dsimp only [llmLayerChunkInDims, spec, tinyLlmSpec, ds]; rfl
    obtain ⟨_, outs, hEval, hOutD⟩ := hTotal.1 ⟨0, Nat.zero_lt_one⟩ inp (by rw [hInEq]; exact hDE ▸ hC6.1) (by rw [hInEq]; exact hC6.2.1) (by rw [hInEq]; exact hC6.2.2)
    have hPreAux : ∃ out, runPrefillChunksAux spec tinyLlmCounts (packRoPEPrefill spec.cosTable spec.sinTable 0 spec.prefillLen spec.headDim).1 (packRoPEPrefill spec.cosTable spec.sinTable 0 spec.prefillLen spec.headDim).2
        (fillPrefillMask 0 spec.prefillLen spec.ctxLen spec.maskFP16) 0 0 (packEmbedPrefill spec.embedTable spec.hiddenSize #[0, 1]) (initLlmKvSlotState spec).kCache (initLlmKvSlotState spec).vCache 0 = some out ∧ (match out with | .nanFault e => e = 1 | .ok _ _ e => e = 1) := by
      unfold runPrefillChunksAux; change ∃ out, (match evalOnnxBytes preOnnx spec.compileOpts inp with | .error _ => none | .ok outs => _) = some out ∧ _
      rw [show evalOnnxBytes preOnnx spec.compileOpts inp = .ok outs from hEval]; simp only [hOutD.1, tinyLlmCounts]; cases firstNaNInSurfaces outs with | some _ => exact ⟨.nanFault 1, rfl, rfl⟩ | none => unfold runPrefillChunksAux; exact ⟨.ok _ _ 1, rfl, rfl⟩
    obtain ⟨out, hAux, hEx⟩ := hPreAux
    have hPreRun : ∃ slot' newPos, runPrefillSlot spec tinyLlmCounts (initLlmKvSlotState spec) 0 [0, 1] = some (slot', newPos, 1) := by
      unfold runPrefillSlot; dsimp only [packRoPEPrefill] at hAux ⊢; simp only [show (!spec.prefillChunks.isEmpty && ([0, 1] : List UInt32).length == spec.prefillLen) = true by simp [spec, tinyLlmSpec], ↓reduceIte, hAux]
      cases out with | nanFault e => subst hEx; exact ⟨_, _, rfl⟩ | ok k v e => subst hEx; exact ⟨_, _, rfl⟩
    obtain ⟨slot', newPos, hPre⟩ := hPreRun
    refine ⟨(initLlmServerState spec).setSlot 0 slot', newPos, 1, by dsimp only [spec, tinyLlmSpec, validLlmServerReq]; decide, ?_, Nat.zero_lt_one⟩
    unfold llmServerSpecStep; dsimp only; rw [show (0 : UInt32).toNat = 0 from rfl, hGet0]
    simp only [spec, tinyLlmSpec, initLlmKvSlotState, show ¬(0 ≥ 2) by decide, ↓reduceIte, List.isEmpty_cons, bne_self_eq_false, List.length_cons, List.length_nil,
      show ¬(0 + 2 > 4) by decide, List.any_cons, List.any_nil, show ¬((0 : UInt32).toNat ≥ 2) by decide, show ¬((1 : UInt32).toNat ≥ 2) by decide, Bool.or_false, decide_false, Bool.false_eq_true]
    dsimp only [spec, tinyLlmSpec, initLlmKvSlotState] at hPre; rw [hPre]
  · let ds : List TensorDims := [{ c := 2, h := 1, w := 1 }, { c := 1, h := 1, w := 1 }, { c := 1, h := 1, w := 1 }, { c := 1, h := 1, w := 4 }, { c := 1, h := 3, w := 2 }, { c := 1, h := 3, w := 2 }]
    let inp := buildDecodeChunkInputsAux (initLlmKvSlotState spec).kCache (initLlmKvSlotState spec).vCache 0 0 1
      #[packEmbedDecode spec.embedTable 2 0, (packRoPEDecode spec.cosTable spec.sinTable 0 2).1, (packRoPEDecode spec.cosTable spec.sinTable 0 2).2, fillDecodeMask 0 4 0x0000]
    have hInEq : inp = (ds.map fun d => surfaceOf d fun _ _ _ => 0x0000).toArray := by dsimp only [inp, buildDecodeChunkInputsAux, spec, tinyLlmSpec, initLlmKvSlotState, ds]; decide
    have hC6 := hCL ds; have hDE : llmLayerChunkInDims spec 1 1 = ds := by dsimp only [llmLayerChunkInDims, spec, tinyLlmSpec, ds]; rfl
    obtain ⟨_, outs, hEval, hOutD⟩ := hTotal.2.1 ⟨0, Nat.zero_lt_one⟩ inp (by rw [hInEq]; exact hDE ▸ hC6.1) (by rw [hInEq]; exact hC6.2.1) (by rw [hInEq]; exact hC6.2.2)
    have hDecAux : ∃ out, runDecodeChunksAux spec tinyLlmCounts (packRoPEDecode spec.cosTable spec.sinTable 0 spec.headDim).1 (packRoPEDecode spec.cosTable spec.sinTable 0 spec.headDim).2
        (fillDecodeMask 0 spec.ctxLen spec.maskFP16) 0 0 (packEmbedDecode spec.embedTable spec.hiddenSize 0) (initLlmKvSlotState spec).kCache (initLlmKvSlotState spec).vCache 0 = some out ∧ (match out with | .nanFault _ _ e => e = 1 | .ok _ _ _ e => e = 1) := by
      unfold runDecodeChunksAux; change ∃ out, (match evalOnnxBytes decOnnx spec.compileOpts inp with | .error _ => none | .ok outs => _) = some out ∧ _
      rw [show evalOnnxBytes decOnnx spec.compileOpts inp = .ok outs from hEval]; simp only [hOutD.1, tinyLlmCounts]; cases firstNaNInSurfaces outs with | some _ => exact ⟨.nanFault _ _ 1, rfl, rfl⟩ | none => unfold runDecodeChunksAux; exact ⟨.ok _ _ _ 1, rfl, rfl⟩
    obtain ⟨out, hAux, hEx⟩ := hDecAux
    have hOne : ∃ slot' tok, runDecodeOneToken spec tinyLlmCounts (initLlmKvSlotState spec) 0 0 true = some (slot', tok, 1) := by
      unfold runDecodeOneToken; dsimp only [packRoPEDecode] at hAux ⊢; rw [hAux]; cases out with | nanFault _ _ e => subst hEx; exact ⟨_, TOKEN_INVALID, rfl⟩ | ok h k v e => subst hEx; exact ⟨_, 0, rfl⟩
    obtain ⟨slot', tok, hRun⟩ := hOne
    refine ⟨(initLlmServerState spec).setSlot 0 slot', tok, 1, by dsimp only [spec, tinyLlmSpec, validLlmServerReq]; decide, ?_, Nat.zero_lt_one⟩
    unfold llmServerSpecStep; dsimp only; have hD2 : decodeBatchItemsPosOk spec (initLlmServerState spec) [{ kvSlot := 0, pos := 0, token := 0, flags := DECODE_FLAG_NO_LOGITS }] = true := by
      simp only [decodeBatchItemsPosOk, Bool.and_true, show (0 : UInt32).toNat = 0 from rfl, hGet0, initLlmKvSlotState]; simp [spec, tinyLlmSpec]
    simp only [List.isEmpty_cons, List.any_cons, List.any_nil, show (0 : UInt32).toNat = 0 from rfl, hGet0, Option.isNone_some, show hasDistinctDecodeSlots [{ kvSlot := 0, pos := 0, token := 0, flags := DECODE_FLAG_NO_LOGITS }] = true by decide,
      hD2, Bool.or_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, show ¬(0 ≥ spec.maxSlots) by simp [spec, tinyLlmSpec], decide_false]
    unfold runDecodeBatchItemsAux; simp only [show (0 : UInt32).toNat = 0 from rfl, hGet0, DECODE_FLAG_NO_LOGITS, show ((1 : UInt32) &&& 1 != 0) = true by decide, hRun, runDecodeBatchItemsAux, List.reverse_cons, List.reverse_nil, List.nil_append, Nat.zero_add]

-- 3. Part 2 — Kernel-Checked Mutant-Compiler Refutations (8 Bug Classes, 11 Theorems)
def mkMutantOnnxServer (elf : List (BitVec 8)) (lay : ShmSlotLayout := validMiniShmLayout) : CompiledOnnxServer :=
  { elfBytes := elf, reqNonNaN := true, reqNeNorm := false, shmSlotLayout := lay }

/-- Mutant 1 (Empty/invalid ELF64): rejected by `S_compileOnnxToServerElf_e2e_sound`. -/
theorem mutant1_empty_elf_refuted : ¬ S_compileOnnxToServerElf_e2e_sound (fun _ _ => .ok (mkMutantOnnxServer [])) := by
  intro hSound; obtain ⟨_, _, _, _, _, _, ⟨_, hCheck⟩, _⟩ := hSound ByteArray.empty { target := .h17 } (mkMutantOnnxServer []) rfl; simp [mkMutantOnnxServer, checkElf16KPageSafe] at hCheck

/-- Mutant 2 (Valid ELF64 with `p_align = 4096`): parses under `ElfImage.parse` yet fails `S_compileOnnxToServerElf_e2e_sound`. -/
theorem mutant2_4k_align_elf_refuted : (∃ img, Arm64.Process.ElfImage.parse elfExit0_4K = .ok img) ∧ ¬ S_compileOnnxToServerElf_e2e_sound (fun _ _ => .ok (mkMutantOnnxServer elfExit0_4K)) := by
  have hC : codeExit0.length = 40 := by simp [codeExit0]
  obtain ⟨img, hParse, _, _⟩ := mkMiniElf_parse phdr3_4k codeExit0 (.inl rfl) hC
  refine ⟨⟨img, hParse⟩, fun hSound => ?_⟩; obtain ⟨_, _, _, _, _, _, hPageSafe, _⟩ := hSound ByteArray.empty { target := .h17 } (mkMutantOnnxServer elfExit0_4K) rfl; exact mkMiniElf4K_not_pageSafe codeExit0 hC hPageSafe

private theorem refute_clause2_exit0 {target : Target} {srvInitValid : VaneServerInit → Prop} {srvInit : VaneServerInit}
    (hSrvValid : srvInitValid srvInit) (hFault : srvInit.deviceFault = some 19#64)
    (hClause2 : ∀ img inputs si, Arm64.Process.ElfImage.parse elfExit0_16K = .ok img → inputs.Valid → srvInitValid si →
      (∃ err, si.deviceFault = some err ∧ 1 ≤ err.toNat ∧ err.toNat ≤ LINUX_MAX_ERRNO) →
      ∃ s0, initVaneServerState img inputs si = .ok s0 ∧ AsmCore.Process.ProcessRunsTo (vaneServerMachine target) () s0
        (post := fun out => out.exitCode ≠ 0#64 ∧ out.signal = none ∧ out.stdout = [] ∧ out.stderr = []) (tracePost := fun _ tr => accelExecCount tr = 0 ∧ aneOpenCount tr = aneCloseCount tr)) : False := by
  have hC : codeExit0.length = 40 := by simp [codeExit0]
  obtain ⟨img, hParse, hEntry, hSeg⟩ := mkMiniElf_parse phdr3_16k codeExit0 (.inr rfl) hC
  obtain ⟨s0, hInit, hRuns⟩ := hClause2 img (miniInputs []) srvInit hParse (miniInputs_valid []) hSrvValid ⟨19#64, hFault, by decide, by decide⟩
  obtain ⟨hRun, hPc, hMem, _, _⟩ := initVaneServerState_cpu hSeg hEntry (.inr rfl) hC hInit
  obtain ⟨s1, s2, s3, hCh, hPre, hExit⟩ := exec_exit_stub 0#16 hRun hPc
    (fetchMem_of_memHasCode hMem 0 (by decide) (by omega) 0xd2800000#32 _ rfl (by decide))
    (fetchMem_of_memHasCode hMem 4 (by decide) (by omega) 0xd2800bc8#32 _ rfl (by decide)) (fetchMem_of_memHasCode hMem 8 (by decide) (by omega) 0xd4000001#32 _ rfl (by decide))
  obtain ⟨x, hx, hDone⟩ := reaches_mem_of_chain hCh (fun z hz => by simp at hz; subst hz; rw [hExit]; intro h; cases h) hRuns
  rcases hDone with ⟨out, hT, ⟨hNe0, _⟩, _⟩ | ⟨_, hF⟩; exact hNe0 (exit_stub_terminated_code hPre hExit hx hT); exact hF

/-- Mutant 3 (Broken `deviceFault` startup): 16 KiB-safe ELF exiting 0 on `ENODEV = 19` refutes Clause (2). -/
theorem mutant3_device_fault_exit0_refuted : Elf16KPageSafe elfExit0_16K ∧ ¬ S_compileOnnxToServerElf_e2e_sound (fun _ _ => .ok (mkMutantOnnxServer elfExit0_16K)) := by
  have hC : codeExit0.length = 40 := by simp [codeExit0]
  refine ⟨mkMiniElf16K_pageSafe codeExit0 hC, fun hSound => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hClause2, _, _, _⟩ := hSound ByteArray.empty { target := .h17 } (mkMutantOnnxServer elfExit0_16K) rfl
  let shm : ShmSlotState := mkShmState validMiniShmLayout (List.replicate ANE_PAGE_SIZE_16K 0#8)
  exact refute_clause2_exit0 (srvInit := { shm := some shm, weights := none, deviceFault := some 19#64 }) ⟨rfl, shm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.length_replicate⟩ rfl hClause2

private theorem refute_clause3_write_tag {Req : Type} {validReq : Unit → Req → Prop} {reqIdOf : Req → UInt64} {encodeReq : Req → List (BitVec 8)}
    {specStep : Unit → Req → ServerStepOutcome Unit VaneResponse} (tagByte : BitVec 8) (req : Req) (hValidReq : validReq () req)
    (hMismatch : match specStep () req with
      | .ok _ resp _ => (encodeVaneResponse resp).head? ≠ some tagByte ∧ encodeVaneResponse resp ≠ []
      | .reject errCode => (encodeErrResponse (reqIdOf req) errCode).head? ≠ some tagByte ∧ encodeErrResponse (reqIdOf req) errCode ≠ []) :
    ¬ S_vaneServer_e2e_sound .h17 () 0 validReq reqIdOf encodeReq encodeVaneResponse specStep
        (fun _ _ _ => True) (fun _ _ _ _ _ => True) (fun _ s s' => s' = s) (fun si => si.shm = none ∧ si.weights = none) (mkMiniElf phdr3_16k (codeWriteTagAndExit tagByte)) := by
  intro hSound; obtain ⟨_, _, _, ServerInv, _, _, _, hC1, _, hC3, _, _⟩ := hSound; have hC : (codeWriteTagAndExit tagByte).length = 40 := rfl
  obtain ⟨img, hParse, hEntry, hSeg⟩ := mkMiniElf_parse phdr3_16k (codeWriteTagAndExit tagByte) (.inr rfl) hC
  obtain ⟨s0, hInit, hStart⟩ := hC1 img (miniInputs (encodeReq req)) {} hParse (miniInputs_valid _) ⟨rfl, rfl⟩ rfl
  obtain ⟨h0Run, h0Pc, hMem, h0Out, hFsEq⟩ := initVaneServerState_cpu hSeg hEntry (.inr rfl) hC hInit; have hFs0 := hFsEq rfl rfl
  have hW : ∀ (off : Nat) (w : BitVec 32), (off = 0 ∧ w = 0xd2800020#32) ∨ (off = 4 ∧ w = 0xd2801381#32) ∨ (off = 8 ∧ w = 0xf2a00801#32) ∨
      (off = 12 ∧ w = 0xd2800022#32) ∨ (off = 16 ∧ w = 0xd2800808#32) ∨ (off = 20 ∧ w = 0xd4000001#32) ∨ (off = 24 ∧ w = 0xd2800bc8#32) ∨ (off = 28 ∧ w = 0xd4000001#32) →
      (codeWriteTagAndExit tagByte).getD (off + 3) 0#8 ++ (codeWriteTagAndExit tagByte).getD (off + 2) 0#8 ++ (codeWriteTagAndExit tagByte).getD (off + 1) 0#8 ++ (codeWriteTagAndExit tagByte).getD off 0#8 = w := by
    intro off w h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (simp only [codeWriteTagAndExit, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; decide)
  have st1 := step_moveWide (target := .h17) h0Run (by rw [h0Pc]; exact fetchMem_of_memHasCode hMem 0 (by decide) (by omega) 0xd2800020#32 (.moveWide .W64 .MOVZ (Arm64.Reg.gpr 0#5) 1#16 0) (hW _ _ (.inl ⟨rfl, rfl⟩)) (by decide))
  have st2 := step_moveWide (target := .h17) st1.2.1 (by rw [st1.2.2.1, h0Pc, st1.2.2.2.1]; exact fetchMem_of_memHasCode hMem 4 (by decide) (by omega) 0xd2801381#32 (.moveWide .W64 .MOVZ (Arm64.Reg.gpr 1#5) 0x9c#16 0) (hW _ _ (.inr (.inl ⟨rfl, rfl⟩))) (by decide))
  have st3 := step_moveWide (target := .h17) st2.2.1 (by rw [st2.2.2.1, st1.2.2.1, h0Pc, st2.2.2.2.1, st1.2.2.2.1]; exact fetchMem_of_memHasCode hMem 8 (by decide) (by omega) 0xf2a00801#32 (.moveWide .W64 .MOVK (Arm64.Reg.gpr 1#5) 0x40#16 16) (hW _ _ (.inr (.inr (.inl ⟨rfl, rfl⟩)))) (by decide))
  have st4 := step_moveWide (target := .h17) st3.2.1 (by rw [st3.2.2.1, st2.2.2.1, st1.2.2.1, h0Pc, st3.2.2.2.1, st2.2.2.2.1, st1.2.2.2.1]; exact fetchMem_of_memHasCode hMem 12 (by decide) (by omega) 0xd2800022#32 (.moveWide .W64 .MOVZ (Arm64.Reg.gpr 2#5) 1#16 0) (hW _ _ (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))) (by decide))
  have st5 := step_moveWide (target := .h17) st4.2.1 (by rw [st4.2.2.1, st3.2.2.1, st2.2.2.1, st1.2.2.1, h0Pc, st4.2.2.2.1, st3.2.2.2.1, st2.2.2.2.1, st1.2.2.2.1]; exact fetchMem_of_memHasCode hMem 16 (by decide) (by omega) 0xd2800808#32 (.moveWide .W64 .MOVZ (Arm64.Reg.gpr 8#5) 64#16 0) (hW _ _ (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))) (by decide))
  have h5Mem := st5.2.2.2.1.trans (st4.2.2.2.1.trans (st3.2.2.2.1.trans (st2.2.2.2.1.trans st1.2.2.2.1)))
  have h5Os := st5.2.2.2.2.trans (st4.2.2.2.2.trans (st3.2.2.2.2.trans (st2.2.2.2.2.trans st1.2.2.2.2))); dsimp only at h5Mem h5Os
  have h5Pc := (st5.2.2.1.trans (by rw [st4.2.2.1, st3.2.2.1, st2.2.2.1, st1.2.2.1, h0Pc]; rfl) : _ = 0x40008c#64)
  obtain ⟨vm, hLazy, hTagCell⟩ := hMem 36 (by omega); rw [show 0x400078#64 + BitVec.ofNat 64 36 = 0x40009c#64 by decide] at hTagCell
  have st6 := step_svc_write1 (target := .h17) (buf := 0x40009c#64) (b := tagByte) st5.2.1 (by rw [h5Pc, h5Mem]; exact fetchMem_of_memHasCode hMem 20 (by decide) (by omega) 0xd4000001#32 (.system false 0#16) (hW _ _ (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))))) (by decide))
    (by simp [Arm64.execInstPure, Arm64.execMoveWide, Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64, Arm64.CpuState.advancePC, Arm64.CpuState.readReg64, Arm64.RegFile.write, Arm64.RegFile.read, Arm64.SYS_WRITE])
    (by simp [Arm64.execInstPure, Arm64.execMoveWide, Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64, Arm64.CpuState.advancePC, Arm64.CpuState.readReg64, Arm64.RegFile.write, Arm64.RegFile.read])
    (by simp [Arm64.execInstPure, Arm64.execMoveWide, Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64, Arm64.CpuState.advancePC, Arm64.CpuState.readReg, Arm64.CpuState.readReg64, Arm64.RegFile.write, Arm64.RegFile.read])
    (by simp [Arm64.execInstPure, Arm64.execMoveWide, Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64, Arm64.CpuState.advancePC, Arm64.CpuState.readReg64, Arm64.RegFile.write, Arm64.RegFile.read])
    (by decide) (by simp [h5Os, hFs0, AsmCore.Process.initFsState, AsmCore.FsState.setFd]) (by simp [h5Os, hFs0, AsmCore.Process.initFsState, AsmCore.FsState.setFd, AsmCore.FsState.isStdioClosed])
    (by rw [h5Mem]; simp [AsmCore.Mem.canRead, AsmCore.Mem.allPerm, AsmCore.Mem.allMetaReadable, AsmCore.Mem.metaReadable, AsmCore.Mem.perm, AsmCore.VmMeta.readable, hTagCell, hLazy])
    (by rw [h5Mem]; simp [AsmCore.Mem.readBytes, AsmCore.Mem.read8, hTagCell, codeWriteTagAndExit])
  have h6Mem := st6.2.2.2.1.trans h5Mem; have h6Pc := (st6.2.2.1.trans (by rw [h5Pc]; rfl) : _ = 0x400090#64); have h6Tr := st6.2.2.2.2.trans (by rw [h5Os])
  have st7 := step_moveWide (target := .h17) st6.2.1 (by rw [h6Pc, h6Mem]; exact fetchMem_of_memHasCode hMem 24 (by decide) (by omega) 0xd2800bc8#32 (.moveWide .W64 .MOVZ (Arm64.Reg.gpr 8#5) 94#16 0) (hW _ _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))))) (by decide))
  have st8 := step_svc_exit (target := .h17) st7.2.1 (by rw [st7.2.2.1, h6Pc, st7.2.2.2.1, h6Mem]; exact fetchMem_of_memHasCode hMem 28 (by decide) (by omega) 0xd4000001#32 (.system false 0#16) (hW _ _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))))) (by decide))
    (by simp [Arm64.execInstPure, Arm64.execMoveWide, Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64, Arm64.CpuState.advancePC, Arm64.CpuState.readReg64, Arm64.RegFile.write, Arm64.RegFile.read, Arm64.SYS_EXIT_GROUP])
  obtain ⟨ch, hCh, hLast, hClassify⟩ : ∃ ch : List VaneState, StepChain .h17 s0 ch ∧ (∀ z, ch.getLast? = some z → z.cpu.status ≠ .Running) ∧
      (∀ y ∈ ch, y.cpu.os = s0.cpu.os ∨ y.cpu.os.trace = s0.cpu.os.trace ++ [.writeByte .stdout tagByte] ∨ y.cpu.status ≠ .Running) :=
    ⟨_, .cons st1.1 (.cons st2.1 (.cons st3.1 (.cons st4.1 (.cons st5.1 (.cons st6.1 (.cons st7.1 (.cons st8.1 (.single _)))))))),
      (fun z hz => by simp [List.getLast?_cons] at hz; subst hz; rw [st8.2]; intro h; cases h),
      (fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exact .inl rfl; exact .inl st1.2.2.2.2; exact .inl (st2.2.2.2.2.trans st1.2.2.2.2); exact .inl (st3.2.2.2.2.trans (st2.2.2.2.2.trans st1.2.2.2.2))
        exact .inl (st4.2.2.2.2.trans (st3.2.2.2.2.trans (st2.2.2.2.2.trans st1.2.2.2.2))); exact .inl h5Os
        exact .inr (.inl h6Tr); exact .inr (.inl (by rw [st7.2.2.2.2, h6Tr])); exact .inr (.inr (by rw [st8.2]; intro h; cases h)))⟩
  obtain ⟨x, hx, hInv, hRun, _, _, hOutEmpty, _, _⟩ := reaches_mem_of_chain hCh hLast hStart
  have hxOs : x.cpu.os = s0.cpu.os := by rcases hClassify x hx with h | h | h; exact h; (have hB : x.cpu.os.stdoutBytes = s0.cpu.os.stdoutBytes ++ [tagByte] := (by simp [AsmCore.LinuxOsState.stdoutBytes, h]); rw [hB, h0Out] at hOutEmpty; simp at hOutEmpty); exact absurd hRun h
  obtain ⟨tl, hSuf, hSub, hSufLast⟩ := stepChain_suffix hCh hx
  have hIn : x.cpu.os.fs.unreadStdin = encodeReq req ++ [] := by rw [hxOs, hFs0]; simp [AsmCore.Process.initFsState, AsmCore.FsState.unreadStdin, AsmCore.FsState.allStdin, miniInputs]
  obtain ⟨sf, hsf, hd⟩ := reaches_mem_of_chain hSuf (fun z hz => hLast z (hSufLast.symm.trans hz)) (hC3 () x [] (req, []) ⟨hInv, hRun, hValidReq, hIn, trivial⟩)
  rcases hClassify sf (hSub sf hsf) with hSfOs | hSfTr | hNR
  · have hM := hd.2.2.2.2; cases hStep : specStep () req <;> (rw [hStep] at hM hMismatch; rw [show stdoutDelta x.cpu.os sf.cpu.os = [] by simp [stdoutDelta, stdoutBytesOfTrace, hxOs, hSfOs]] at hM; exact hMismatch.2 hM.2.1.symm)
  · have hM := hd.2.2.2.2; cases hStep : specStep () req <;> (rw [hStep] at hM hMismatch; rw [show stdoutDelta x.cpu.os sf.cpu.os = [tagByte] by simp [stdoutDelta, stdoutBytesOfTrace, hxOs, hSfTr]] at hM; exact hMismatch.1 (by rw [← hM.2.1]; rfl))
  · exact hNR hd.1

def nanFrame : Array (Machine.Surface UInt16) := #[#[some 0x7e00]]
def okFrame  : Array (Machine.Surface UInt16) := #[#[some 0x3c00]]
def miniOnnxValidReq (_ : Unit) : OnnxServerReq → Prop | .runSlot _ slot frame => slot.toNat < 2 ∧ (frame = nanFrame ∨ frame = okFrame) | _ => False

/-- Mutant 4 (Dropped FP16 NaN guard): emitting `TAG_SLOT_DONE` (`0x81`) on qNaN (`0x7e00`) refutes Clause (3) `ERR_FP16_NAN`. -/
theorem mutant4_dropped_fp16_nan_guard_refuted :
    Elf16KPageSafe elfDropNanGuard ∧ ¬ S_vaneServer_e2e_sound .h17 () 0 miniOnnxValidReq OnnxServerReq.reqId encodeOnnxServerReq encodeVaneResponse
        (onnxServerSpecStep true false 1) (fun _ _ _ => True) (fun _ _ _ _ _ => True) (fun _ s s' => s' = s) (fun si => si.shm = none ∧ si.weights = none) elfDropNanGuard := by
  refine ⟨mkMiniElf16K_pageSafe (codeWriteTagAndExit 0x81#8) rfl, ?_⟩
  have hNan : inputsNonNaNBool nanFrame = false := by simp [inputsNonNaNBool, nanFrame, isF16NaN]; decide
  apply refute_clause3_write_tag 0x81#8 (.runSlot 7 0 nanFrame) ⟨by decide, .inl rfl⟩; simp [onnxServerSpecStep, hNan, encodeErrResponse, encodeVaneResponse, encodePacketHeader, encodeU32LE, TAG_ERR]

/-- Mutant 5a (Corrupted response): emitting wrong tag `0x84` on valid `.runSlot` refutes Clause (3) `.ok`. -/
theorem mutant5a_corrupted_response_refuted :
    Elf16KPageSafe elfCorruptResp ∧ ¬ S_vaneServer_e2e_sound .h17 () 0 miniOnnxValidReq OnnxServerReq.reqId encodeOnnxServerReq encodeVaneResponse
        (onnxServerSpecStep true false 1) (fun _ _ _ => True) (fun _ _ _ _ _ => True) (fun _ s s' => s' = s) (fun si => si.shm = none ∧ si.weights = none) elfCorruptResp := by
  refine ⟨mkMiniElf16K_pageSafe (codeWriteTagAndExit 0x84#8) rfl, ?_⟩
  have hOk : inputsNonNaNBool okFrame = true := by simp [inputsNonNaNBool, okFrame, isF16NaN]; decide
  apply refute_clause3_write_tag 0x84#8 (.runSlot 7 0 okFrame) ⟨by decide, .inr rfl⟩; simp [onnxServerSpecStep, hOk, encodeVaneResponse, encodePacketHeader, encodeU32LE, TAG_SLOT_DONE]

/-- Mutant 5b (Overlapping `SHM_SLOT` windows): rejected by `S_compileOnnxToServerElf_e2e_sound`. -/
theorem mutant5b_overlapping_shm_layout_refuted :
    ¬ S_compileOnnxToServerElf_e2e_sound (fun _ _ => .ok (mkMutantOnnxServer elfExit0_16K { validMiniShmLayout with inOffset := 0, inBytes := 64, outOffset := 32, outBytes := 64 })) := by
  intro hSound; have ⟨hWf, _⟩ := hSound ByteArray.empty { target := .h17 } _ rfl; simp [shmSlotLayoutWellFormed, mkMutantOnnxServer, validMiniShmLayout] at hWf

private theorem refute_shutdown_exit_stub (code : List (BitVec 8)) (exitImm wantExit : BitVec 64) (exitImm16 : BitVec 16) (stdinBytes : List (BitVec 8))
    (hC : code.length = 40) (hExt : (exitImm16.zeroExtend 64 &&& 0xff#64) = exitImm) (hNe : exitImm ≠ wantExit)
    (hF0 : ∀ m, MemHasCode m code → baseCpuProgram.fetchMem m 0x400078#64 = some (.moveWide .W64 .MOVZ (Arm64.Reg.gpr 0#5) exitImm16 0))
    (hF1 : ∀ m, MemHasCode m code → baseCpuProgram.fetchMem m 0x40007c#64 = some (.moveWide .W64 .MOVZ (Arm64.Reg.gpr 8#5) 94#16 0))
    (hF2 : ∀ m, MemHasCode m code → baseCpuProgram.fetchMem m 0x400080#64 = some (.system false 0#16)) {ServerInv : Unit → VaneState → List VaneEffect → Prop}
    (hStart : ∀ img inputs si, Arm64.Process.ElfImage.parse (mkMiniElf phdr3_16k code) = .ok img → inputs.Valid → (si.shm = none ∧ si.weights = none) → si.deviceFault = none →
      ∃ s0, initVaneServerState img inputs si = .ok s0 ∧ VaneServerStepReachesTrace .h17 (fun s tr => ServerInv () s tr ∧ s.cpu.status = .Running ∧ aneLoadCount tr = 0 ∧ accelExecCount tr = 0 ∧ s.cpu.os.stdoutBytes = [] ∧ s.cpu.os.stderrBytes = [] ∧ s.cpu.os.fs.stdinPos = 0) s0 [])
    (hShut : ∀ s tr, ServerInv () s tr → s.cpu.status = .Running → s.cpu.os.fs.unreadStdin = stdinBytes →
      VaneServerStepReachesTrace .h17 (fun sf trf => ∃ out, AsmCore.Process.ProcessTerminatedOutcome (vaneServerMachine .h17) sf out ∧ out.exitCode = wantExit ∧ out.signal = none ∧ stdoutDelta s.cpu.os sf.cpu.os = [] ∧ stderrDelta s.cpu.os sf.cpu.os = [] ∧ aneLoadCount (trf.drop tr.length) = 0 ∧ accelExecCount (trf.drop tr.length) = 0 ∧ aneOpenCount trf = aneCloseCount trf ∧ allAneFdsClosed sf.dev.ane) s tr) : False := by
  obtain ⟨img, hParse, hEntry, hSeg⟩ := mkMiniElf_parse phdr3_16k code (.inr rfl) hC; obtain ⟨s0, hInit, hS⟩ := hStart img (miniInputs stdinBytes) {} hParse (miniInputs_valid _) ⟨rfl, rfl⟩ rfl
  obtain ⟨h0Run, h0Pc, hMem, _, hFsEq⟩ := initVaneServerState_cpu hSeg hEntry (.inr rfl) hC hInit
  have h0In : s0.cpu.os.fs.unreadStdin = stdinBytes := by rw [hFsEq rfl rfl]; simp [AsmCore.Process.initFsState, AsmCore.FsState.unreadStdin, AsmCore.FsState.allStdin, miniInputs]
  obtain ⟨s1, s2, s3, hCh, hPre, hExit⟩ := exec_exit_stub (target := .h17) exitImm16 h0Run h0Pc (hF0 _ hMem) (hF1 _ hMem) (hF2 _ hMem); rw [hExt] at hExit
  have hLast : ∀ z, ([s0, s1, s2, s3] : List VaneState).getLast? = some z → z.cpu.status ≠ .Running := fun z hz => by simp at hz; subst hz; rw [hExit]; intro h; cases h
  obtain ⟨x, hx, hInv, hRun, _⟩ := reaches_mem_of_chain hCh hLast hS
  have hxPre : x ∈ [s0, s1, s2] := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl; exact .inl rfl; exact .inr (.inl rfl); exact .inr (.inr rfl); rw [hExit] at hRun; cases hRun
  obtain ⟨tl, hSuf, hSub, hSufLast⟩ := stepChain_suffix hCh hx
  obtain ⟨sf, hsf, out, hT, hCode, _⟩ := reaches_mem_of_chain hSuf (fun z hz => hLast z (hSufLast.symm.trans hz)) (hShut x [] hInv hRun (by rw [(hPre x hxPre).2]; exact h0In))
  exact hNe ((exit_stub_terminated_code hPre hExit (hSub sf hsf) hT).symm.trans hCode)

/-- Mutant 6a (Broken clean-EOF shutdown): 16 KiB-safe ELF exiting 42 on empty `stdin` refutes Clause (4). -/
theorem mutant6a_broken_eof_exit_refuted :
    Elf16KPageSafe elfExit42_16K ∧ ¬ S_vaneServer_e2e_sound .h17 () 0 miniOnnxValidReq OnnxServerReq.reqId encodeOnnxServerReq encodeVaneResponse
        (onnxServerSpecStep true false 1) (fun _ _ _ => True) (fun _ _ _ _ _ => True) (fun _ s s' => s' = s) (fun si => si.shm = none ∧ si.weights = none) elfExit42_16K := by
  have hC : codeExit42.length = 40 := by simp [codeExit42]
  refine ⟨mkMiniElf16K_pageSafe codeExit42 hC, fun hSound => ?_⟩; obtain ⟨_, _, _, _, _, _, _, hC1, _, _, hC4, _⟩ := hSound
  exact refute_shutdown_exit_stub codeExit42 42#64 0#64 42#16 [] hC rfl (by decide)
    (fun _ hM => fetchMem_of_memHasCode hM 0 (by decide) (by omega) 0xd2800540#32 _ rfl (by decide)) (fun _ hM => fetchMem_of_memHasCode hM 4 (by decide) (by omega) 0xd2800bc8#32 _ rfl (by decide))
    (fun _ hM => fetchMem_of_memHasCode hM 8 (by decide) (by omega) 0xd4000001#32 _ rfl (by decide)) hC1 (fun s tr hInv hRun hEof => hC4 () s tr hInv hRun hEof)

/-- Mutant 6b (Broken truncated-frame shutdown): 16 KiB-safe ELF exiting 0 on a 7-byte truncated header refutes Clause (5). -/
theorem mutant6b_broken_trunc_exit_refuted :
    Elf16KPageSafe elfExit0_16K ∧ ¬ S_vaneServer_e2e_sound .h17 () 0 miniOnnxValidReq OnnxServerReq.reqId encodeOnnxServerReq encodeVaneResponse
        (onnxServerSpecStep true false 1) (fun _ _ _ => True) (fun _ _ _ _ _ => True) (fun _ s s' => s' = s) (fun si => si.shm = none ∧ si.weights = none) elfExit0_16K := by
  have hC : codeExit0.length = 40 := by simp [codeExit0]
  refine ⟨mkMiniElf16K_pageSafe codeExit0 hC, fun hSound => ?_⟩; obtain ⟨_, _, _, _, _, _, _, hC1, _, _, _, hC5⟩ := hSound; let trunc7 : List (BitVec 8) := [1#8, 2#8, 3#8, 4#8, 5#8, 6#8, 7#8]
  exact refute_shutdown_exit_stub codeExit0 0#64 1#64 0#16 trunc7 hC rfl (by decide)
    (fun _ hM => fetchMem_of_memHasCode hM 0 (by decide) (by omega) 0xd2800000#32 _ rfl (by decide)) (fun _ hM => fetchMem_of_memHasCode hM 4 (by decide) (by omega) 0xd2800bc8#32 _ rfl (by decide))
    (fun _ hM => fetchMem_of_memHasCode hM 8 (by decide) (by omega) 0xd4000001#32 _ rfl (by decide)) hC1 (fun s tr hInv hRun hIn => hC5 () s tr hInv hRun ⟨by rw [hIn]; simp [trunc7], .inl (by rw [hIn]; decide)⟩)

def leakyDecodeBatchStep (σ : LlmServerState) (_seed : UInt64) (items : List DecodeBatchItem) : Except UInt32 (LlmServerState × List UInt32) :=
  let slot1Pos : UInt32 := match σ.getSlot? 1 with | some st => st.pos.toUInt32 | none => 0
  .ok (σ, items.map fun it => if it.kvSlot == 0 then slot1Pos else it.token)

/-- Mutant 7a (LLM `BatchNonInterference` cross-slot leak): slot 0's output depends on slot 1's KV `pos`. -/
theorem mutant7a_llm_batch_noninterference_leak_refuted :
    ¬ BatchNonInterference (slotView := fun (σ : LlmServerState) (slot : UInt32) => σ.getSlot? slot.toNat) (validState := fun σ => σ.slots.size = 2) leakyDecodeBatchStep := by
  intro hNI; let s0 := initLlmKvSlotState (tinyLlmSpec)
  let σA : LlmServerState := { slots := #[s0, { s0 with pos := 3 }] }; let σB : LlmServerState := { slots := #[s0, s0] }
  let items : List DecodeBatchItem := [{ kvSlot := 0, pos := 0, token := 0 }, { kvSlot := 1, pos := 3, token := 0 }]
  obtain ⟨_, _, hSingle⟩ := hNI σA 0 items σA [3, 0] rfl (by decide) rfl; obtain ⟨_, tokSingle, hStepB, hTokEq, _⟩ := hSingle ⟨0, by decide⟩ σB rfl rfl
  simp only [leakyDecodeBatchStep, LlmServerState.getSlot?, σB, s0, initLlmKvSlotState, List.map_cons, List.map_nil, items, Except.ok.injEq, Prod.mk.injEq, List.cons.injEq] at hStepB
  have hTok0 : tokSingle = 0 := hStepB.2.1.symm; simp [hTok0] at hTokEq

def mkMutantLlmServer (elf : List (BitVec 8)) (bundleLen : Nat) : CompiledLlmServer :=
  { elfBytes := elf, bundleBytes := ByteArray.mk (Array.replicate bundleLen 0), shmSlotLayout := llmShmSlotLayout 2 1, maxSlots := 2, topK := 1, numProgs := tinyLlmCounts.totalProgs, execCounts := tinyLlmCounts }

/-- Mutant 7b (4 KiB non-16KiB-aligned LLM weights bundle): fails `S_compileLlmToServerElf_e2e_sound`. -/
theorem mutant7b_llm_bundle_align_refuted : ¬ S_compileLlmToServerElf_e2e_sound (fun _ => .ok (mkMutantLlmServer elfExit0_16K 4096)) := by
  intro hSound; have hMod := (hSound (tinyLlmSpec) (mkMutantLlmServer elfExit0_16K 4096) rfl).2.2.2.1; simp [mkMutantLlmServer, ByteArray.size, ANE_PAGE_SIZE_16K] at hMod

/-- Mutant 7c (Broken LLM `deviceFault` startup): 16 KiB ELF + 16 KiB bundle exiting 0 on `ENODEV = 19` refutes Clause (2). -/
theorem mutant7c_llm_device_fault_refuted : ¬ S_compileLlmToServerElf_e2e_sound (fun _ => .ok (mkMutantLlmServer elfExit0_16K ANE_PAGE_SIZE_16K)) := by
  intro hSound; let srv := mkMutantLlmServer elfExit0_16K ANE_PAGE_SIZE_16K
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hServer, _⟩ := hSound (tinyLlmSpec) srv rfl; obtain ⟨_, _, _, _, _, _, _, _, hClause2, _, _, _⟩ := hServer
  let lay := srv.shmSlotLayout; let shm : ShmSlotState := mkShmState lay (List.replicate lay.totalSize 0#8)
  let wt : ExternalWeightsState := { fd := 4#64, size := srv.bundleBytes.size, bytes := byteArrayToBytes srv.bundleBytes, mappedBase := none, mappedLen := 0 }
  exact refute_clause2_exit0 (srvInit := { shm := some shm, weights := some wt, deviceFault := some 19#64 }) ⟨⟨shm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.length_replicate⟩, ⟨wt, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ rfl hClause2

def runChainSeqTraces (chain : VerifiedUnifiedChain) : Except String (Array (List MicroOp)) := do
  let mut traces : Array (List MicroOp) := #[]
  for idx in [:unifiedChainStepCount chain] do
    let some (hwx, info) := unifiedChainStepHwx? chain idx | throw s!"missing step {idx} HWX"
    let (_, fps) ← verifyHwxTasksWithFootprints hwx info true
    traces := traces.push (seqTrace fps.size)
  pure traces

def strHasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

-- 4. Runtime Confirmation Suite (Wired into `Test/Main.lean`)
def runSpecMutationTests (parallel : Bool) : IO (Array TestResult) := runTasks parallel #[
  fun () => checkOk "spec-mutation: compileOnnxBytes + evalOnnxBytes + concurrent non-vacuity" (do
    let rawOnnx := pbWrapModel 17 (pbGraph "tiny_relu" #[pbVITyped "x" #[1, 1, 2, 1] onnxFloat16] #[pbVITyped "y" #[1, 1, 2, 1] onnxFloat16] #[] #[pbNode "Relu" "r0" #["x"] #["y"] #[]])
    let chain ← compileOnnxBytes rawOnnx { target := .h17 }; let evalOuts ← evalOnnxBytes rawOnnx { target := .h17 } #[tinyReluInSurf]
    let traces ← runChainSeqTraces chain
    let concOuts ← runUnifiedChainConcurrentOnnx chain #[tinyReluInSurf] traces
    if concOuts != evalOuts then throw "runUnifiedChainConcurrentOnnx disagreed with evalOnnxBytes"),
  fun () => checkOk "spec-mutation: ONNX mutant 1 (c8eb63a) Swish alpha=2.0 parse+reject vs alpha=1.0" (do
    let m ← parseOnnx swishAlpha2OnnxBytes
    if m != swishAlpha2Model then throw "swishAlpha2OnnxBytes did not decode to swishAlpha2Model"
    match compileOnnxBytes swishAlpha2OnnxBytes { target := .h17 } with
    | .ok _ => throw "compileOnnxBytes unexpectedly accepted Swish(alpha=2.0)"
    | .error e =>
      if !strHasSubstr e "Swish unsupported alpha" then
        throw s!"compileOnnxBytes Swish(alpha=2.0) failed with unexpected error: {e}"
    match evalOnnxBytes swishAlpha2OnnxBytes { target := .h17 } #[surf121Pos] with
    | .ok _ => throw "evalOnnxBytes unexpectedly accepted Swish(alpha=2.0)"
    | .error e =>
      if !strHasSubstr e "Swish unsupported alpha" then
        throw s!"evalOnnxBytes Swish(alpha=2.0) failed with unexpected error: {e}"
    let swish1 := pbWrapModel 24 (pbGraph "swish_alpha1" #[pbVITyped "x" #[1, 1, 2, 1] onnxFloat16]
      #[pbVITyped "y" #[1, 1, 2, 1] onnxFloat16] #[] #[pbNode "Swish" "s0" #["x"] #["y"] #[pbAttrFloat "alpha" 1.0]])
    let ch1 ← compileOnnxBytes swish1 { target := .h17 }
    let tr1 ← runChainSeqTraces ch1
    let c1 ← runUnifiedChainConcurrentOnnx ch1 #[surf121Pos] tr1
    let e1 ← evalOnnxBytes swish1 { target := .h17 } #[surf121Pos]
    if c1 != e1 then throw "Swish(alpha=1.0) concurrent output disagreed with evalOnnxBytes"),
  fun () => checkOk "spec-mutation: ONNX mutant 2 (3d47557) multi-attr Constant parse+reject" (do
    let m ← parseOnnx multiAttrConstOnnxBytes
    if m != multiAttrConstModel then throw "multiAttrConstOnnxBytes did not decode to multiAttrConstModel"
    match compileOnnxBytes multiAttrConstOnnxBytes { target := .h17 } with
    | .ok _ => throw "compileOnnxBytes unexpectedly accepted multi-attr Constant"
    | .error e =>
      if !strHasSubstr e "Constant expects exactly 1 attribute" then
        throw s!"compileOnnxBytes multi-attr Constant failed with unexpected error: {e}"
    match evalOnnxBytes multiAttrConstOnnxBytes { target := .h17 } #[surf121Pos] with
    | .ok _ => throw "evalOnnxBytes unexpectedly accepted multi-attr Constant"
    | .error e =>
      if !strHasSubstr e "Constant expects exactly 1 attribute" then
        throw s!"evalOnnxBytes multi-attr Constant failed with unexpected error: {e}"),
  fun () => checkOk "spec-mutation: ONNX mutant 3 (e690a74) Transpose 2x2 vs identity elision" (do
    let m ← parseOnnx transpose2x2OnnxBytes
    if m != transpose2x2Model then throw "transpose2x2OnnxBytes did not decode to transpose2x2Model"
    let chain ← compileOnnxBytes transpose2x2OnnxBytes { target := .h17 }
    let tr ← runChainSeqTraces chain
    let outs ← runUnifiedChainConcurrentOnnx chain #[transpose2x2InSurf] tr
    if outs != #[transpose2x2OutSurf] then throw "compiled Transpose(2x2) disagreed with transpose2x2OutSurf"
    let relu2x2 := pbWrapModel 17 (pbGraph "relu_2x2" #[pbVITyped "x" #[1, 1, 2, 2] onnxFloat16]
      #[pbVITyped "y" #[1, 1, 2, 2] onnxFloat16] #[] #[pbNode "Relu" "r0" #["x"] #["y"] #[]])
    let idChain ← compileOnnxBytes relu2x2 { target := .h17 }
    let idTr ← runChainSeqTraces idChain
    let idOuts ← runUnifiedChainConcurrentOnnx idChain #[transpose2x2InSurf] idTr
    if idOuts != #[transpose2x2InSurf] then throw "identity witness Relu(2x2) did not preserve positive input"
    if idOuts == outs then throw "Transpose(2x2) output unexpectedly matched identity"),
  fun () => checkOk "spec-mutation: ONNX mutant 4 (c7f1b29) Resize(nearest) 0x7bff/0x0001 bit-exact" (do
    let m ← parseOnnx resizeNearest2xOnnxBytes
    if m != resizeNearest2xModel then throw "resizeNearest2xOnnxBytes did not decode to resizeNearest2xModel"
    let chain ← compileOnnxBytes resizeNearest2xOnnxBytes { target := .h17 }
    let tr ← runChainSeqTraces chain
    let outs ← runUnifiedChainConcurrentOnnx chain #[resizeExtremeInSurf] tr
    if outs != #[resizeExtremeOutSurf] then throw "compiled Resize(nearest) drifted on 0x7bff / 0x0001"
    if outs == #[resizeDriftOutSurf] then throw "compiled Resize(nearest) exhibited Q15.16 drift"),
  fun () => checkOk "spec-mutation: ONNX mutants 5 & 6 (1993c1d / a730d52 / 7eb70ec) hazards & ocg" (do
    if !vIntervalsOverlap 0 64 0 64 then throw "vIntervalsOverlap 0 64 0 64 expected true"
    match verifyProgramHazards neNeDepKind2Fps with
    | .ok _ => throw "verifyProgramHazards unexpectedly accepted NE->NE depKind=2 RAW race"
    | .error e =>
      if !strHasSubstr e "S5 DRAM hazard [srcReadNE]" then
        throw s!"verifyProgramHazards neNeDepKind2Fps failed with unexpected error: {e}"
    verifyProgramHazards neNeDepKind1Fps
    verifyProgramHazards neToPeWaitFps
    verifyProgramHazards neToNeWaitFps
    if vLatestEngBefore neToPeWaitFps .pe 1 != none then throw "vLatestEngBefore neToPeWaitFps .pe 1 expected none"
    match verifyNePoolTaskMulti 1 false false minimalH17HwxInfo badNePoolOcg3Task with
    | .ok _ => throw "verifyNePoolTaskMulti unexpectedly accepted ocg=3"
    | .error e =>
      if !strHasSubstr e "neTile ocg=3 != expected 0" then
        throw s!"verifyNePoolTaskMulti badNePoolOcg3Task failed with unexpected error: {e}"
    match verifyConvTaskMulti 1 false false minimalH17HwxInfo badNeConvOcg5Task with
    | .ok _ => throw "verifyConvTaskMulti unexpectedly accepted ocg=5"
    | .error e =>
      if !strHasSubstr e "ocg=5 exceeds maximum 4" then
        throw s!"verifyConvTaskMulti badNeConvOcg5Task failed with unexpected error: {e}"
    match verifyConvTaskMulti 1 false false minimalH17HwxInfo ctrlNeConvOcg0Task with
    | .ok _ => pure ()
    | .error e =>
      if strHasSubstr e "ocg=" || strHasSubstr e "src1Cfg" || strHasSubstr e "resCfg" ||
         strHasSubstr e "neCfg" || strHasSubstr e "neOp" || strHasSubstr e "BAR slot" then
        throw s!"ctrlNeConvOcg0Task failed before clearing ocg guard: {e}"),
  fun () => checkOk "spec-mutation: LLM flags=0 decode non-vacuity chunks parse + compile" (do
    let mPre ← parseOnnx llmPrefillOnnxBytes
    if mPre != llmPrefillModel then throw "llmPrefillOnnxBytes mismatch"
    let mDec ← parseOnnx llmDecodeOnnxBytes
    if mDec != llmDecodeModel then throw "llmDecodeOnnxBytes mismatch"
    let mFn ← parseOnnx llmFinalNormOnnxBytes
    if mFn != llmFinalNormModel then throw "llmFinalNormOnnxBytes mismatch"
    let mLm ← parseOnnx llmLmHeadOnnxBytes
    if mLm != llmLmHeadModel then throw "llmLmHeadOnnxBytes mismatch"
    let _ ← compileOnnxBytes llmPrefillOnnxBytes { target := .h17 }
    let _ ← compileOnnxBytes llmDecodeOnnxBytes { target := .h17 }
    let _ ← compileOnnxBytes llmFinalNormOnnxBytes { target := .h17 }
    let _ ← compileOnnxBytes llmLmHeadOnnxBytes { target := .h17 }
    pure ()),
  fun () => checkOk "spec-mutation: 9 non-vacuity witnesses + 18 mutant refutations kernel-checked" (
    let _ : True := by
      have _ := @nonvac_tinyReluGraph_eval; have _ := @nonvac_concTrace_single_ne
      have _ := @nonvac_compileOnnxBytes_e2e_sound; have _ := @nonvac_tinyLlmModelSpec_valid
      have _ := @nonvac_llmServer_prefill_and_decode_execs
      have _ := @nonvac_concTrace_ne_to_pe_waitNe5; have _ := @nonvac_concTrace_two_task_waitNe5
      have _ := @nonvac_fullTinyLlmSpec_valid_and_total; have _ := @nonvac_llmServer_decode_flags0_full_topk
      have _ := @mutant1_empty_elf_refuted; have _ := @mutant2_4k_align_elf_refuted
      have _ := @mutant3_device_fault_exit0_refuted; have _ := @mutant4_dropped_fp16_nan_guard_refuted
      have _ := @mutant5a_corrupted_response_refuted; have _ := @mutant5b_overlapping_shm_layout_refuted
      have _ := @mutant6a_broken_eof_exit_refuted; have _ := @mutant6b_broken_trunc_exit_refuted
      have _ := @mutant7a_llm_batch_noninterference_leak_refuted; have _ := @mutant7b_llm_bundle_align_refuted
      have _ := @mutant7c_llm_device_fault_refuted
      have _ := @S_compileOnnxBytes_e2e_sound_eq
      have _ := @onnxMutant1_swish_alpha2_refuted; have _ := @onnxMutant2_multi_attr_constant_refuted
      have _ := @onnxMutant3_elide_transpose_refuted; have _ := @onnxMutant4_resize_nearest_drift_refuted
      have _ := @onnxMutant5_dropped_ne_src1dma_barrier_refuted
      have _ := @onnxMutant6a_nePool_ocg3_refuted; have _ := @onnxMutant6b_neConv_ocg5_refuted
      trivial
    pure ()) ]
end SpecMutationTests
