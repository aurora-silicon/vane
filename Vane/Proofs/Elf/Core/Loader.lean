module

public import Vane.Spec.VaneServer
public import Vane.Proofs.Elf.Core.Layout
import all Vane.Proofs.Elf.Core.Layout

public section

/-!
# Shared ELF64 Parser, Loader & Initial Memory Helpers (`Vane.Proofs.Elf.Loader`)

Provides reusable ELF64 header/PHDR byte-reading lemmas (`listRead_phdr_fields`,
`listReadU16/32/64LE_prefix`), universal 2-`PT_LOAD` ELF64 parse & 16 KiB page-safety
proofs (`TwoSegElfLayout`, `twoSegElfImage_parse`, `twoSegElf_check16KPageSafe`),
universal `ElfImage.loadState` / `buildInitialStack` validity proofs (`elfImage_loadState_valid`),
`Snapshot.loadCellAt` & `Mem.KeepsFrozen` helpers, and `readCStringAux_of_bytes`, reused across
`Server`, `Spatial`, and `Llm`.
-/

namespace Vane.Proofs.Elf.Loader

open AsmCore
open AsmCore.Process
open Arm64
open Arm64.Process
open Vane.Elf
open Vane.Spec
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Proofs.Elf.Layout

-- ============================================================================
-- 1. Universal `ElfImage.parse` Proof
-- ============================================================================

private theorem bytesAt_drop {bs sub : List (BitVec 8)} {d off : Nat}
    (h : BytesAt bs (d + off) sub) : BytesAt (bs.drop d) off sub := by
  rcases h with ⟨hlen, hget⟩
  refine ⟨by simp; omega, fun i hi => ?_⟩
  simp only [List.getElem_drop]
  have heq := hget i hi
  grind

private theorem listRead_phdr_fields {ph : List (BitVec 8)} {flags pOff pVa pFsz pMsz : Nat}
    (h : BytesAt ph 0 (phdrBytes flags pOff pVa pFsz pMsz))
    (hflags : flags < 2 ^ 32) (hpOff : pOff < 2 ^ 64) (hpVa : pVa < 2 ^ 64)
    (hpFsz : pFsz < 2 ^ 64) (hpMsz : pMsz < 2 ^ 64) :
    listReadU32LE ph 0 = 1 ∧ listReadU32LE ph 4 = flags ∧ listReadU64LE ph 8 = pOff ∧
    listReadU64LE ph 16 = pVa ∧ listReadU64LE ph 32 = pFsz ∧ listReadU64LE ph 40 = pMsz := by
  have hAt : ∀ off sub, BytesAt (phdrBytes flags pOff pVa pFsz pMsz) off sub → BytesAt ph off sub :=
    fun off sub hs => by simpa using h.trans hs
  have h0 : BytesAt (phdrBytes flags pOff pVa pFsz pMsz) 0 (u32NatBytesLE 1) := by
    unfold phdrBytes; simp only [List.append_assoc]
    exact (show BytesAt _ 0 _ from ⟨by simp, fun _ _ => by simp⟩).append_left
  have h4 : BytesAt (phdrBytes flags pOff pVa pFsz pMsz) 4 (u32NatBytesLE flags) := by
    unfold phdrBytes; simp only [List.append_assoc]
    have := (BytesAt.self_right (u32NatBytesLE 1) (u32NatBytesLE flags)).append_left (b :=
      u64BytesLE pOff ++ (u64BytesLE pVa ++ (u64BytesLE pVa ++ (u64BytesLE pFsz ++ (u64BytesLE pMsz ++ u64BytesLE PAGE_ALIGN)))))
    simpa [u32NatBytesLE, List.append_assoc] using this
  have h8 : BytesAt (phdrBytes flags pOff pVa pFsz pMsz) 8 (u64BytesLE pOff) := by
    unfold phdrBytes; simp only [List.append_assoc]
    have := (BytesAt.self_right (u32NatBytesLE 1 ++ u32NatBytesLE flags) (u64BytesLE pOff)).append_left (b :=
      u64BytesLE pVa ++ (u64BytesLE pVa ++ (u64BytesLE pFsz ++ (u64BytesLE pMsz ++ u64BytesLE PAGE_ALIGN))))
    simpa [u32NatBytesLE, List.append_assoc] using this
  have h16 : BytesAt (phdrBytes flags pOff pVa pFsz pMsz) 16 (u64BytesLE pVa) := by
    unfold phdrBytes; simp only [List.append_assoc]
    have := (BytesAt.self_right (u32NatBytesLE 1 ++ u32NatBytesLE flags ++ u64BytesLE pOff) (u64BytesLE pVa)).append_left (b :=
      u64BytesLE pVa ++ (u64BytesLE pFsz ++ (u64BytesLE pMsz ++ u64BytesLE PAGE_ALIGN)))
    simpa [u32NatBytesLE, u64BytesLE, List.append_assoc] using this
  have h32 : BytesAt (phdrBytes flags pOff pVa pFsz pMsz) 32 (u64BytesLE pFsz) := by
    unfold phdrBytes; simp only [List.append_assoc]
    have := (BytesAt.self_right (u32NatBytesLE 1 ++ u32NatBytesLE flags ++ u64BytesLE pOff ++ u64BytesLE pVa ++ u64BytesLE pVa)
      (u64BytesLE pFsz)).append_left (b := u64BytesLE pMsz ++ u64BytesLE PAGE_ALIGN)
    simpa [u32NatBytesLE, u64BytesLE, List.append_assoc] using this
  have h40 : BytesAt (phdrBytes flags pOff pVa pFsz pMsz) 40 (u64BytesLE pMsz) := by
    unfold phdrBytes; simp only [List.append_assoc]
    have := (BytesAt.self_right (u32NatBytesLE 1 ++ u32NatBytesLE flags ++ u64BytesLE pOff ++ u64BytesLE pVa ++ u64BytesLE pVa ++ u64BytesLE pFsz)
      (u64BytesLE pMsz)).append_left (b := u64BytesLE PAGE_ALIGN)
    simpa [u32NatBytesLE, u64BytesLE, List.append_assoc] using this
  exact ⟨listReadU32LE_of_BytesAt (by decide) (hAt _ _ h0),
         listReadU32LE_of_BytesAt hflags (hAt _ _ h4),
         listReadU64LE_of_BytesAt hpOff (hAt _ _ h8),
         listReadU64LE_of_BytesAt hpVa (hAt _ _ h16),
         listReadU64LE_of_BytesAt hpFsz (hAt _ _ h32),
         listReadU64LE_of_BytesAt hpMsz (hAt _ _ h40)⟩

private theorem listGetByte_prefix {bs pre : List (BitVec 8)} {off : Nat}
    (h : BytesAt bs 0 pre) (hoff : off < pre.length) :
    listGetByte bs off = listGetByte pre off := by
  rcases h with ⟨hlen, hget⟩
  have hb : BytesAt bs off [pre[off]'hoff] := ⟨by simp; omega, fun i hi => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simpa using hget off hoff⟩
  have hp : BytesAt pre off [pre[off]'hoff] := ⟨by simp; omega, fun i hi => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simp⟩
  rw [listGetByte_of_BytesAt hb, listGetByte_of_BytesAt hp]

private theorem bytesAt_prefix_sub {bs pre : List (BitVec 8)} {off : Nat}
    (h : BytesAt bs 0 pre) {sub : List (BitVec 8)} (hd : (pre.drop off).take sub.length = sub)
    (hoff : off + sub.length ≤ pre.length) :
    BytesAt bs off sub := by
  rcases h with ⟨hlen, hget⟩
  refine ⟨by omega, fun i hi => ?_⟩
  have h1 := hget (off + i) (by omega)
  have h2 := congrArg (fun l => l[i]?) hd
  rw [List.getElem?_take_of_lt hi, List.getElem?_drop,
      List.getElem?_eq_getElem (show off + i < pre.length by omega),
      List.getElem?_eq_getElem hi] at h2
  simp only [Option.some.injEq] at h2
  simpa using h1.trans h2

private theorem listReadU16LE_prefix {bs pre : List (BitVec 8)} {off : Nat}
    (h : BytesAt bs 0 pre) (hoff : off + 2 ≤ pre.length) :
    listReadU16LE bs off = listReadU16LE pre off := by
  have hlen : (pre.drop off).length ≥ 2 := by simp; omega
  match hd : pre.drop off with
  | b0 :: b1 :: _ =>
    have hsub := bytesAt_prefix_sub h (sub := [b0, b1]) (by simp [hd]) hoff
    rcases hsub.drop_cons with ⟨t1, ht1, ht1r⟩
    rcases ht1r.drop_cons with ⟨t2, ht2, _⟩
    simp only [List.drop_zero] at ht2; rw [ht2] at ht1
    simp [listReadU16LE, hd, ht1]
  | [] | [_] => simp [hd] at hlen

private theorem listReadU32LE_prefix {bs pre : List (BitVec 8)} {off : Nat}
    (h : BytesAt bs 0 pre) (hoff : off + 4 ≤ pre.length) :
    listReadU32LE bs off = listReadU32LE pre off := by
  have hlen : (pre.drop off).length ≥ 4 := by simp; omega
  match hd : pre.drop off with
  | b0 :: b1 :: b2 :: b3 :: _ =>
    have hsub := bytesAt_prefix_sub h (sub := [b0, b1, b2, b3]) (by simp [hd]) hoff
    rcases hsub.drop_cons with ⟨t1, ht1, h1⟩; rcases h1.drop_cons with ⟨t2, ht2, h2⟩
    rcases h2.drop_cons with ⟨t3, ht3, h3⟩; rcases h3.drop_cons with ⟨t4, ht4, _⟩
    simp only [List.drop_zero] at ht2 ht3 ht4; rw [ht4] at ht3; rw [ht3] at ht2; rw [ht2] at ht1
    simp [listReadU32LE, hd, ht1]
  | [] | [_] | [_, _] | [_, _, _] => simp [hd] at hlen

private theorem listReadU64LE_prefix {bs pre : List (BitVec 8)} {off : Nat}
    (h : BytesAt bs 0 pre) (hoff : off + 8 ≤ pre.length) :
    listReadU64LE bs off = listReadU64LE pre off := by
  have hlen : (pre.drop off).length ≥ 8 := by simp; omega
  match hd : pre.drop off with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: _ =>
    have hsub := bytesAt_prefix_sub h (sub := [b0, b1, b2, b3, b4, b5, b6, b7]) (by simp [hd]) hoff
    rcases hsub.drop_cons with ⟨t1, ht1, h1⟩; rcases h1.drop_cons with ⟨t2, ht2, h2⟩
    rcases h2.drop_cons with ⟨t3, ht3, h3⟩; rcases h3.drop_cons with ⟨t4, ht4, h4⟩
    rcases h4.drop_cons with ⟨t5, ht5, h5⟩; rcases h5.drop_cons with ⟨t6, ht6, h6⟩
    rcases h6.drop_cons with ⟨t7, ht7, h7⟩; rcases h7.drop_cons with ⟨t8, ht8, _⟩
    simp only [List.drop_zero] at ht2 ht3 ht4 ht5 ht6 ht7 ht8
    rw [ht8] at ht7; rw [ht7] at ht6; rw [ht6] at ht5; rw [ht5] at ht4
    rw [ht4] at ht3; rw [ht3] at ht2; rw [ht2] at ht1
    simp [listReadU64LE, hd, ht1]
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
    simp [hd] at hlen

-- ============================================================================
-- 2. Universal `ElfImage.loadState` Success Proofs
-- ============================================================================

private theorem foldl_add_assoc_fn (xs : List (List (BitVec 8))) (init : Nat) :
    xs.foldl (fun n s => n + s.length + 1) init =
      xs.foldl (fun n s => n + (s.length + 1)) init := by
  simp only [Nat.add_assoc]

private theorem foldl_add_const (xs : List (List (BitVec 8))) (init : Nat) :
    xs.foldl (fun n s => n + (s.length + 1)) init =
      init + xs.foldl (fun n s => n + (s.length + 1)) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [ih (init + (x.length + 1)), ih (0 + (x.length + 1))]; omega

private theorem packCStringList_length (base : BitVec 64) (strs : List (List (BitVec 8))) :
    let r := packCStringList base strs
    r.1 = strs.foldl (fun n s => n + (s.length + 1)) 0 ∧
    r.2.1.length = r.1 ∧
    r.2.2.length = strs.length := by
  suffices h : ∀ (off : Nat) (bs : List (BitVec 8)) (addrs : List (BitVec 64)),
      bs.length = off →
      let r := strs.foldl (fun (off, accBytes, accAddrs) s =>
        let entry := s ++ [0#8]
        (off + entry.length, accBytes ++ entry, accAddrs ++ [base + BitVec.ofNat 64 off])) (off, bs, addrs)
      r.1 = off + strs.foldl (fun n s => n + (s.length + 1)) 0 ∧
      r.2.1.length = r.1 ∧
      r.2.2.length = addrs.length + strs.length by
    simpa [packCStringList] using h 0 [] [] rfl
  induction strs with
  | nil => intro off bs addrs hbs; simp [hbs]
  | cons s rest ih =>
    intro off bs addrs hbs
    simp only [List.foldl_cons, List.length_cons]
    have hrec := ih (off + (s ++ [0#8]).length) (bs ++ (s ++ [0#8])) (addrs ++ [base + BitVec.ofNat 64 off])
      (by simp [hbs])
    rw [foldl_add_const rest (0 + (s.length + 1))]
    simp only [List.length_append, List.length_singleton] at hrec ⊢
    omega

private theorem flatMap_bytesLE8_length (ws : List (BitVec 64)) :
    (ws.flatMap (Obj.bytesLE 8)).length = 8 * ws.length := by
  induction ws with
  | nil => simp
  | cons w rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
    rw [show (Obj.bytesLE 8 w).length = 8 from rfl]; omega

theorem buildInitialStack_valid {img : ElfImage} {inputs : ProcessInputs}
    (hBrk : img.brkStart.toNat ≤ MAX_USER_END)
    (hVal : ProcessInputs.Valid inputs) :
    ∃ sp stackRegion,
      Arm64.Process.buildInitialStack img inputs = .ok (sp, stackRegion) ∧
      inputs.init.stackTop.toNat - inputs.init.stackSize ≤ sp.toNat ∧
      sp.toNat + stackRegion.bytes.length = inputs.init.stackTop.toNat ∧
      stackRegion.start = sp := by
  rcases hVal with ⟨hArgs, ⟨hAuxv, hStack, _⟩, _⟩
  have hRand : inputs.init.auxv.randomBytes.length = 16 := hAuxv.random16
  have hNoNulArgv : inputs.argv.any (fun s => s.contains 0#8) = false := by
    rw [List.any_eq_false]; intro s hs
    simp only [List.contains_eq_mem, decide_eq_true_eq]
    exact hArgs.no_nul.1 s hs
  have hNoNulEnvp : inputs.envp.any (fun s => s.contains 0#8) = false := by
    rw [List.any_eq_false]; intro s hs
    simp only [List.contains_eq_mem, decide_eq_true_eq]
    exact hArgs.no_nul.2.1 s hs
  have hNoNulExec : inputs.execfn.contains 0#8 = false := by
    simp only [List.contains_eq_mem, decide_eq_false_iff_not]; exact hArgs.no_nul.2.2
  have hTopMod : inputs.init.stackTop.toNat % Obj.pageSize = 0 := hStack.top_aligned.1
  have hSzMod : inputs.init.stackSize % Obj.pageSize = 0 := hStack.size_aligned.1
  have hSzLeTop : inputs.init.stackSize ≤ inputs.init.stackTop.toNat := hStack.size_aligned.2
  have hSzFloor : STK_LIM ≤ inputs.init.stackSize := hStack.size_floor
  have hSzCeil : inputs.init.stackSize ≤ STACK_SIZE_MAX := hStack.size_ceil
  have hBaseFloor : STACK_BASE_MIN ≤ inputs.init.stackTop.toNat - inputs.init.stackSize := hStack.base_floor
  have hLayout : (match inputs.init.stackLayout with | .linux s => s | .qemu => 0) < Obj.pageSize := by
    cases hl : inputs.init.stackLayout with
    | linux s => have := hStack.layout_valid; rw [hl] at this; exact this
    | qemu => decide
  have hBrkLeBase : img.brkStart.toNat ≤ inputs.init.stackTop.toNat - inputs.init.stackSize := by
    have : MAX_USER_END = 2 ^ 37 := rfl; have : STACK_BASE_MIN = 2 ^ 38 := rfl; omega
  have hArgLim : argBytes inputs ≤ 6 * 1024 * 1024 := by
    have ht := hArgs.total; unfold argLimit ARG_MAX STK_LIM at ht; omega
  let strBlockLen :=
    (inputs.argv.foldl (fun n s => n + s.length + 1) 0) +
    (inputs.envp.foldl (fun n s => n + s.length + 1) 0) +
    (inputs.execfn ++ [0#8]).length + (List.replicate 8 (0#8)).length
  have hStrBlockLe : strBlockLen ≤ argBytes inputs + 8 := by
    dsimp only [strBlockLen]; unfold argBytes
    rw [foldl_add_assoc_fn inputs.argv 0, foldl_add_assoc_fn inputs.envp 0]
    simp; omega
  have hPadBounds :
      let p := stackInfoPadding inputs.init.stackTop.toNat strBlockLen arm64ElfCfg.platformBytes.length inputs.init.stackLayout
      p.1 ≤ 15 ∧ p.2 ≤ (match inputs.init.stackLayout with | .linux s => s | .qemu => 0) + 15 := by
    cases hl : inputs.init.stackLayout with
    | linux s =>
      simp only [stackInfoPadding]
      constructor; · omega
      · have hsub : s < 4096 := by have := hStack.layout_valid; rw [hl] at this; exact this
        have htop : inputs.init.stackTop.toNat ≥ 2 ^ 38 := by unfold STACK_BASE_MIN at hBaseFloor; omega
        omega
    | qemu => simp only [stackInfoPadding, alignUp16]; omega
  have hStkLimVal : STK_LIM = 8 * 1024 * 1024 := rfl
  have hPageSzVal : Obj.pageSize = 4096 := rfl
  have hPlatLen : arm64ElfCfg.platformBytes.length = 8 := rfl
  have hStrFit : ¬ (strBlockLen + (match inputs.init.stackLayout with | .linux s => s | .qemu => 0) > inputs.init.stackSize) := by omega
  let padPair := stackInfoPadding inputs.init.stackTop.toNat strBlockLen arm64ElfCfg.platformBytes.length inputs.init.stackLayout
  have hPad1 : padPair.1 ≤ 15 := hPadBounds.1
  have hPad2 : padPair.2 ≤ (match inputs.init.stackLayout with | .linux s => s | .qemu => 0) + 15 := hPadBounds.2
  let infoLen := 16 + padPair.1 + arm64ElfCfg.platformBytes.length + padPair.2 + strBlockLen
  have hInfoFit : ¬ (infoLen > inputs.init.stackSize) := by omega
  let infoBaseNat := inputs.init.stackTop.toNat - infoLen
  let infoBase := BitVec.ofNat 64 infoBaseNat
  let platformAddr := infoBase + BitVec.ofNat 64 (16 + padPair.1)
  let argvBase := platformAddr + BitVec.ofNat 64 (arm64ElfCfg.platformBytes.length + padPair.2)
  have hPack1 := packCStringList_length argvBase inputs.argv
  have hPack2 := packCStringList_length (argvBase + BitVec.ofNat 64 (packCStringList argvBase inputs.argv).1) inputs.envp
  let infoBytes :=
    inputs.init.auxv.randomBytes ++ List.replicate padPair.1 0#8 ++
    arm64ElfCfg.platformBytes ++ List.replicate padPair.2 0#8 ++
    (packCStringList argvBase inputs.argv).2.1 ++
    (packCStringList (argvBase + BitVec.ofNat 64 (packCStringList argvBase inputs.argv).1) inputs.envp).2.1 ++
    (inputs.execfn ++ [0#8]) ++ List.replicate 8 0#8
  have hInfoBytesLen : infoBytes.length = infoLen := by
    simp only [infoBytes, List.length_append, List.length_replicate, List.length_singleton, hRand]
    rw [hPack2.2.1, hPack2.1, hPack1.2.1, hPack1.1]
    simp only [infoLen, strBlockLen, List.length_append, List.length_singleton, List.length_replicate,
      foldl_add_assoc_fn inputs.argv 0, foldl_add_assoc_fn inputs.envp 0]
    omega
  let auxvPairs : List (BitVec 64 × BitVec 64) :=
    [ (AuxvTag.phdr, img.phdrVaddr), (AuxvTag.phent, BitVec.ofNat 64 img.phent),
      (AuxvTag.phnum, BitVec.ofNat 64 img.phnum), (AuxvTag.pagesz, BitVec.ofNat 64 Obj.pageSize),
      (AuxvTag.base, 0#64), (AuxvTag.flags, 0#64), (AuxvTag.entry, img.entry),
      (AuxvTag.uid, inputs.init.auxv.uid), (AuxvTag.euid, inputs.init.auxv.euid),
      (AuxvTag.gid, inputs.init.auxv.gid), (AuxvTag.egid, inputs.init.auxv.egid),
      (AuxvTag.platform, platformAddr), (AuxvTag.hwcap, inputs.init.auxv.hwcap),
      (AuxvTag.clktck, 100#64), (AuxvTag.secure, inputs.init.auxv.secure),
      (AuxvTag.random, infoBase), (AuxvTag.hwcap2, inputs.init.auxv.hwcap2),
      (AuxvTag.execfn, argvBase + BitVec.ofNat 64 (packCStringList argvBase inputs.argv).1 +
        BitVec.ofNat 64 (packCStringList (argvBase + BitVec.ofNat 64 (packCStringList argvBase inputs.argv).1) inputs.envp).1) ] ++
    inputs.init.auxv.extra ++ [(AuxvTag.null, 0#64)]
  let headerWords : List (BitVec 64) :=
    [BitVec.ofNat 64 inputs.argv.length] ++ (packCStringList argvBase inputs.argv).2.2 ++ [0#64] ++
    (packCStringList (argvBase + BitVec.ofNat 64 (packCStringList argvBase inputs.argv).1) inputs.envp).2.2 ++ [0#64]
  let auxvWords : List (BitVec 64) := auxvPairs.flatMap fun (t, v) => [t, v]
  let unpaddedBytes := (headerWords ++ auxvWords).flatMap (Obj.bytesLE 8)
  have hAuxvWordsLen : auxvWords.length = 2 * auxvPairs.length := by
    have : ∀ l : List (BitVec 64 × BitVec 64), (l.flatMap fun p => [p.1, p.2]).length = 2 * l.length := by
      intro l; induction l with | nil => simp | cons _ _ ih => simp [ih]; omega
    exact this auxvPairs
  have hAuxvPairsLe : auxvPairs.length ≤ 25 := by have := hAuxv.extra_le; simp [auxvPairs]; omega
  have hUnpaddedLen : unpaddedBytes.length =
      8 * (inputs.argv.length + inputs.envp.length + 3 + 2 * auxvPairs.length) := by
    simp only [unpaddedBytes, flatMap_bytesLE8_length, List.length_append, headerWords,
      List.length_singleton, hPack1.2.2, hPack2.2.2, hAuxvWordsLen]; omega
  have hUnpaddedInfoLe : unpaddedBytes.length + infoBytes.length + 15 ≤ inputs.init.stackSize := by
    have hArg8 : strBlockLen + 8 * (inputs.argv.length + inputs.envp.length) ≤ argBytes inputs + 8 := by
      dsimp only [strBlockLen]; unfold argBytes
      rw [foldl_add_assoc_fn inputs.argv 0, foldl_add_assoc_fn inputs.envp 0]
      simp; omega
    rw [hUnpaddedLen, hInfoBytesLen]; omega
  let spUnaligned := infoBaseNat - unpaddedBytes.length
  let tablePadLen := spUnaligned % 16
  let tableBytes := unpaddedBytes ++ List.replicate tablePadLen 0#8
  let spNat := spUnaligned - tablePadLen
  have hTableFit : ¬ (tableBytes.length + infoBytes.length > inputs.init.stackSize) := by
    simp only [tableBytes, List.length_append, List.length_replicate]
    have : tablePadLen < 16 := Nat.mod_lt _ (by omega); omega
  have hUnpadFit : ¬ (unpaddedBytes.length + infoBytes.length > inputs.init.stackSize) := by omega
  have hSpNatLt : spNat < 2 ^ 64 := by have := inputs.init.stackTop.isLt; omega
  refine ⟨BitVec.ofNat 64 spNat, { start := BitVec.ofNat 64 spNat, perm := Perm.rw, bytes := tableBytes ++ infoBytes }, ?_, ?_, ?_, rfl⟩
  · unfold buildInitialStack buildInitialStackFor
    have h1 : (inputs.init.auxv.randomBytes.length != 16) = false := by simp [hRand]
    have h2 : (inputs.init.stackTop.toNat % Obj.pageSize != 0 || inputs.init.stackSize == 0 ||
        inputs.init.stackSize % Obj.pageSize != 0) = false := by
      simp [hTopMod, hSzMod, show (inputs.init.stackSize == 0) = false from beq_false_of_ne (by omega)]
    have h3 : ¬ (inputs.init.stackSize > inputs.init.stackTop.toNat) := by omega
    have h4 : ¬ ((match inputs.init.stackLayout with | .linux s => s | .qemu => 0) ≥ Obj.pageSize) := by omega
    have h5 : ¬ (img.brkStart.toNat > inputs.init.stackTop.toNat - inputs.init.stackSize) := by omega
    simp only [h1, hNoNulArgv, hNoNulEnvp, hNoNulExec, h2, h3, h5, Bool.false_eq_true, ↓reduceIte,
      bind, Except.bind, pure, Except.pure]
    change (if (match inputs.init.stackLayout with | .linux s => s | .qemu => 0) ≥ Obj.pageSize then _
      else if strBlockLen + (match inputs.init.stackLayout with | .linux s => s | .qemu => 0) > inputs.init.stackSize then _
      else if infoLen > inputs.init.stackSize then _
      else if unpaddedBytes.length + infoBytes.length > inputs.init.stackSize then _
      else if tableBytes.length + infoBytes.length > inputs.init.stackSize then _
      else Except.ok (BitVec.ofNat 64 spNat, ({ start := BitVec.ofNat 64 spNat, perm := Perm.rw, bytes := tableBytes ++ infoBytes } : Snapshot.Region))) = _
    simp only [h4, hStrFit, hInfoFit, hUnpadFit, hTableFit, ↓reduceIte]
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSpNatLt]
    have : tablePadLen < 16 := Nat.mod_lt _ (by omega); omega
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSpNatLt, List.length_append,
      tableBytes, List.length_replicate, hInfoBytesLen]
    have : tablePadLen < 16 := Nat.mod_lt _ (by omega); omega

/-- Universal `ElfImage.loadState` theorem: for any well-formed image with `brkStart ≤ MAX_USER_END`
    and any valid `ProcessInputs`, `ElfImage.loadState img inputs` succeeds with exact `s0`. -/
theorem elfImage_loadState_valid {img : ElfImage} {inputs : ProcessInputs}
    (hwf : img.WellFormed = true)
    (hBrk : img.brkStart.toNat ≤ MAX_USER_END)
    (hVal : ProcessInputs.Valid inputs) :
    ∃ s0 sp stackRegion,
      Arm64.Process.ElfImage.loadState img inputs = .ok s0 ∧
      Arm64.Process.buildInitialStack img inputs = .ok (sp, stackRegion) ∧
      s0.pc = img.entry ∧
      s0.sp = sp ∧
      s0.status = .Running ∧
      s0.os.brkStart = img.brkStart ∧
      s0.os.brk = img.brkStart ∧
      s0.os.fs = initFsState inputs ∧
      s0.os.trace = [] ∧
      s0.mem = (⟨Snapshot.loadCellAt (img.segments ++ [stackRegion])⟩ : Arm64.Memory).mapZero
        (BitVec.ofNat 64 (inputs.init.stackTop.toNat - inputs.init.stackSize)) inputs.init.stackSize := by
  rcases hVal with ⟨hArgs, ⟨hAuxv, hStack, hRlim⟩, hFs⟩
  have hDirsOk : inputs.dirs.any (fun d => hasLeadingSlash d || hasDotDot d) = false := by
    rw [List.any_eq_false]; intro d hd
    have hp := hFs.paths.1 d hd
    simp only [hp.1, Bool.false_or, hasDotDot, List.contains_eq_mem, decide_eq_true_eq]
    intro hmem; exact (hp.2.2 ".." hmem).2.2.1 rfl
  have hFilesOk : inputs.files.any (fun (p, bs) => hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE)) = false := by
    rw [List.any_eq_false]; intro f hf
    have hp := hFs.paths.2 f hf
    have hsz := hFs.file_size f hf
    have hdd : hasDotDot f.1 = false := by
      simp only [hasDotDot, List.contains_eq_mem, decide_eq_false_iff_not]
      intro hmem; exact (hp.2.2 ".." hmem).2.2.1 rfl
    simp [hp.1, hdd, hsz]
  rcases buildInitialStack_valid hBrk ⟨hArgs, ⟨hAuxv, hStack, hRlim⟩, hFs⟩ with
    ⟨sp, stackRegion, hBuild, _, _, _⟩
  have hLoadEq : Arm64.Process.ElfImage.loadState img inputs =
      .ok { regs := RegFile.empty, vregs := VRegFile.empty, sp := sp, pc := img.entry,
            pstate := PState.zero,
            mem := (⟨Snapshot.loadCellAt (img.segments ++ [stackRegion])⟩ : Arm64.Memory).mapZero
              (BitVec.ofNat 64 (inputs.init.stackTop.toNat - inputs.init.stackSize)) inputs.init.stackSize,
            tpidrEl0 := 0#64, exclFails := inputs.init.exclFails,
            sve := SveState.ofVlLen inputs.init.sveVl.toVlLen, status := .Running,
            os := { brkStart := img.brkStart, brk := img.brkStart, physMemAvail := inputs.init.physMemAvail,
                    rlimits := inputs.init.rlimits,
                    totalVm := img.segments.foldl (fun acc r => acc + r.bytes.length) 0 +
                      initialMappedStackBytes inputs sp.toNat,
                    dataVm := img.segments.foldl (fun acc r => if r.perm.w then acc + r.bytes.length else acc) 0,
                    dataSegBytes := img.segments.foldl (fun acc r => if r.perm.w then acc + r.bytes.length else acc) 0,
                    isStackByte := fun a => decide (inputs.init.stackTop.toNat - inputs.init.stackSize ≤ a.toNat ∧
                      a.toNat < inputs.init.stackTop.toNat),
                    fs := initFsState inputs, trace := [], sigMask := 0#64, sigPending := 0#64 } } := by
    unfold ElfImage.loadState
    simp only [hwf, hDirsOk, hFilesOk, hBuild, hRlim.as_unbounded, hRlim.data_unbounded,
      Bool.not_true, Bool.false_eq_true, Option.isSome_none, ↓reduceIte, bind, Except.bind, pure, Except.pure]
  exact ⟨_, sp, stackRegion, hLoadEq, hBuild, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- 3. Initial Memory Readout, Permissions, `fetchMem`, and `readCString` Lemmas
-- ============================================================================

theorem bv64_sub_add_toNat {a b : Nat} (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 (a + b) - BitVec.ofNat 64 a).toNat = b := by
  have heq : BitVec.ofNat 64 (a + b) - BitVec.ofNat 64 a = BitVec.ofNat 64 b := by
    rw [← bv64_add_ofNat, BitVec.add_comm, BitVec.add_sub_cancel]
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]

theorem bv64_sub_ge_toNat {a b : Nat} (hle : a ≤ b) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 b - BitVec.ofNat 64 a).toNat = b - a := by
  have h : b = a + (b - a) := (Nat.add_sub_of_le hle).symm
  have h1 := bv64_sub_add_toNat (a := a) (b := b - a) (by omega)
  rwa [← h] at h1

private theorem mapZero_preserves_mapped (m : Arm64.Memory) (base : BitVec 64) (len : Nat) (a : BitVec 64)
    (hm : (m.perm a).mapped = true) : (m.mapZero base len).cells a = m.cells a := by
  unfold Mem.mapZero; dsimp only []; rw [hm]; simp

theorem loadCellAt_head_rx (r0 : Snapshot.Region) (rest : List Snapshot.Region)
    (a : BitVec 64) (off : Nat) (hoff : off < r0.bytes.length)
    (hsub : (a - r0.start).toNat = off) (hperm : r0.perm = Perm.rx)
    (hna : r0.nonAnonLen = r0.bytes.length) :
    Snapshot.loadCellAt (r0 :: rest) a =
      some (some (Perm.rx, { lazyFree := false, anon := false }), r0.bytes[off]'hoff) := by
  simp only [Snapshot.loadCellAt, List.findSome?_cons, hsub, hoff, ↓reduceDIte, hperm, hna, ↓reduceIte]

theorem loadCellAt_second_rw_zero (r0 r1 : Snapshot.Region) (rest : List Snapshot.Region)
    (a : BitVec 64) (off : Nat) (hnot0 : ¬ ((a - r0.start).toNat < r0.bytes.length))
    (hoff : off < r1.bytes.length) (hsub1 : (a - r1.start).toNat = off)
    (hperm1 : r1.perm = Perm.rw) (hna1 : r1.nonAnonLen = 0)
    (hb : r1.bytes[off]'hoff = 0#8) :
    Snapshot.loadCellAt (r0 :: r1 :: rest) a =
      some (some (Perm.rw, { lazyFree := false, anon := true }), 0#8) := by
  simp only [Snapshot.loadCellAt, List.findSome?_cons, hnot0, ↓reduceDIte, hsub1, hoff,
    hperm1, hna1, Nat.not_lt_zero, ↓reduceIte, hb]

theorem loaded_cell_props {m0 m : Arm64.Memory} {stackBase : BitVec 64} {stackSize : Nat}
    {a : BitVec 64} {p : Perm} {vm} {b : BitVec 8}
    (hmem : m = m0.mapZero stackBase stackSize) (hcell : m0.cells a = some (some (p, vm), b)) :
    m.read8 a = b ∧ m.perm a = some p ∧ m.metaReadable a = !vm.lazyFree := by
  have hm : (m0.perm a).mapped = true := by unfold Mem.perm; rw [hcell]; rfl
  have hfin : m.cells a = some (some (p, vm), b) := by
    rw [hmem, mapZero_preserves_mapped _ _ _ _ hm]; exact hcell
  exact ⟨by unfold Mem.read8; rw [hfin], by unfold Mem.perm; rw [hfin],
         by unfold Mem.metaReadable; rw [hfin]; rfl⟩

/-- Lift any Segment 0 byte fact across `Mem.KeepsFrozen m0 m`. -/
theorem keepsFrozen_seg0_byte {m0 m : Arm64.Memory} {a : BitVec 64} {b : BitVec 8}
    (hkf : m0.KeepsFrozen m) (h8 : m0.read8 a = b) (hp : m0.perm a = some Perm.rx)
    (hmr : m0.metaReadable a = true) :
    m.read8 a = b ∧ m.perm a = some Perm.rx ∧ m.Frozen a ∧ m.metaReadable a = true := by
  have hfr : m0.Frozen a := by simp [Mem.Frozen, hp, Perm.frozen, Perm.rx]
  rcases hkf a hfr with ⟨hr, hpm, hvm⟩
  have hpmRx : m.perm a = some Perm.rx := hpm.trans hp
  refine ⟨hr.trans h8, hpmRx, by simp [Mem.Frozen, hpmRx, Perm.frozen, Perm.rx], ?_⟩
  unfold Mem.metaReadable at hmr ⊢
  cases hc0 : m0.cells a with
  | none => simp [Mem.perm, hc0] at hp
  | some p0 =>
    rcases p0 with ⟨pv0, b0⟩
    cases pv0 with
    | none => simp [Mem.perm, hc0] at hp
    | some pvv0 =>
      rcases pvv0 with ⟨p0', v0⟩
      cases hc1 : m.cells a with
      | none => simp [Mem.perm, hc1] at hpmRx
      | some p1 =>
        rcases p1 with ⟨pv1, b1⟩
        cases pv1 with
        | none => simp [Mem.perm, hc1] at hpmRx
        | some pvv1 =>
          rcases pvv1 with ⟨p1', v1⟩
          unfold Mem.vmMeta at hvm; rw [hc0, hc1] at hvm
          cases hvm
          simpa [hc0, hc1] using hmr

private theorem canRead1_perm_r {m : Arm64.Memory} {ptr : BitVec 64} (h : m.canRead ptr 1 = true) :
    (m.perm ptr).r = true := by
  unfold Mem.canRead Mem.allPerm at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1

theorem readCStringAux_of_bytes (m : Arm64.Memory) (ptr : BitVec 64)
    (cs : List Char) (fuel : Nat) (acc : List Char)
    (hfuel : cs.length < fuel)
    (hnon0 : ∀ c ∈ cs, c.toNat < 256 ∧ c.toNat ≠ 0)
    (hbytes : ∀ i (hi : i < cs.length),
      m.canRead (ptr + BitVec.ofNat 64 i) 1 = true ∧
      m.read8 (ptr + BitVec.ofNat 64 i) = BitVec.ofNat 8 (cs[i]'hi).toNat)
    (hnul : m.canRead (ptr + BitVec.ofNat 64 cs.length) 1 = true ∧
      m.read8 (ptr + BitVec.ofNat 64 cs.length) = 0#8) :
    readCStringAux m ptr fuel acc = .ok (String.ofList (acc.reverse ++ cs)) := by
  induction cs generalizing ptr fuel acc with
  | nil =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.length_nil, BitVec.add_zero] at hnul
      have hpr := canRead1_perm_r hnul.1
      simp [readCStringAux, hpr, hnul.1, hnul.2]
  | cons c rest ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ f =>
      have hb0 := hbytes 0 (by simp)
      simp only [BitVec.add_zero, List.getElem_cons_zero] at hb0
      have hpr := canRead1_perm_r hb0.1
      have hc := hnon0 c (by simp)
      have hne0 : (BitVec.ofNat 8 c.toNat == 0#8) = false := by
        apply beq_false_of_ne; intro heq
        have := congrArg BitVec.toNat heq
        simp [Nat.mod_eq_of_lt hc.1] at this; exact hc.2 this
      have hch : Char.ofNat (BitVec.ofNat 8 c.toNat).toNat = c := by
        simp [Nat.mod_eq_of_lt hc.1, Char.ofNat_toNat]
      simp only [readCStringAux, hpr, hb0.1, hb0.2, hne0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hch]
      have hrec := ih (ptr + 1#64) f (c :: acc) (by simp at hfuel; omega)
        (fun x hx => hnon0 x (by simp [hx]))
        (fun i hi => by
          have hadd : ptr + 1#64 + BitVec.ofNat 64 i = ptr + BitVec.ofNat 64 (i + 1) := by
            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
          rw [hadd]; exact hbytes (i + 1) (by simp; omega))
        (by
          have hadd : ptr + 1#64 + BitVec.ofNat 64 rest.length = ptr + BitVec.ofNat 64 (rest.length + 1) := by
            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
          rw [hadd]; simpa using hnul)
      simpa [List.reverse_cons, List.append_assoc] using hrec

-- ============================================================================
-- 4. Shared 2-`PT_LOAD` ELF64 Image, Parse, & 16 KiB Page-Safety Proofs
-- ============================================================================

/-- Minimal 2-`PT_LOAD` ELF64 layout witness shared across `ServerLayout`, `SpatialServerLayout`,
    and `LlmLayout` for universal `ElfImage.parse`, `WellFormed`, and `checkElf16KPageSafe`. -/
structure TwoSegElfLayout (elfBytes : List (BitVec 8)) where
  seg0Len : Nat
  seg1Vaddr : Nat
  seg1MemSz : Nat
  totalBssUsed : Nat
  elfBytes_len : elfBytes.length = seg0Len
  seg0Len_ge : 0x800 ≤ seg0Len
  seg1Vaddr_eq : seg1Vaddr = alignUp (SEG0_VADDR + seg0Len) PAGE_ALIGN
  seg1MemSz_eq : seg1MemSz = alignUp (Nat.max 1 totalBssUsed) PAGE_ALIGN
  userEnd_le : seg1Vaddr + seg1MemSz ≤ MAX_USER_END
  ehdr_at : BytesAt elfBytes 0 elfHeaderBytes
  phdr0_at : BytesAt elfBytes 64 (phdrBytes 5 0 SEG0_VADDR seg0Len seg0Len)
  phdr1_at : BytesAt elfBytes 120 (phdrBytes 6 0 seg1Vaddr 0 seg1MemSz)

abbrev twoSegSeg0Region (elfBytes : List (BitVec 8)) (seg0Len : Nat) : Snapshot.Region :=
  let pageEnd := pageAlignUp (SEG0_VADDR + seg0Len)
  let regionSize := pageEnd - SEG0_VADDR
  let padLen := regionSize - seg0Len
  { start := BitVec.ofNat 64 SEG0_VADDR
    perm := Perm.rx
    bytes := if padLen == 0 then elfBytes else elfBytes ++ List.replicate padLen 0#8
    nonAnonLen := regionSize }

abbrev twoSegSeg1Region (seg1Vaddr seg1MemSz : Nat) : Snapshot.Region :=
  { start := BitVec.ofNat 64 seg1Vaddr
    perm := Perm.rw
    bytes := List.replicate seg1MemSz 0#8
    nonAnonLen := 0 }

abbrev twoSegElfImage (elfBytes : List (BitVec 8)) (seg0Len seg1Vaddr seg1MemSz : Nat) : ElfImage :=
  { entry := BitVec.ofNat 64 ENTRY_VADDR
    phdrVaddr := BitVec.ofNat 64 (SEG0_VADDR + 64)
    phent := 56
    phnum := 2
    segments := [twoSegSeg0Region elfBytes seg0Len, twoSegSeg1Region seg1Vaddr seg1MemSz]
    brkStart := BitVec.ofNat 64 (seg1Vaddr + seg1MemSz)
    symbols := [] }

theorem twoSegSeg0Region_length {elfBytes : List (BitVec 8)} (L : TwoSegElfLayout elfBytes) :
    (twoSegSeg0Region elfBytes L.seg0Len).bytes.length =
      pageAlignUp (SEG0_VADDR + L.seg0Len) - SEG0_VADDR := by
  dsimp only [twoSegSeg0Region]
  have hlen : elfBytes.length = L.seg0Len := L.elfBytes_len
  have hge : SEG0_VADDR + L.seg0Len ≤ pageAlignUp (SEG0_VADDR + L.seg0Len) := by
    unfold pageAlignUp Obj.pageSize; omega
  split
  · next h0 => simp only [beq_iff_eq] at h0; omega
  · simp [hlen]; omega

theorem twoSegSeg0Region_bytes_at {elfBytes : List (BitVec 8)} {seg0Len off : Nat}
    {sub : List (BitVec 8)} (h : BytesAt elfBytes off sub) :
    BytesAt (twoSegSeg0Region elfBytes seg0Len).bytes off sub := by
  dsimp only [twoSegSeg0Region]
  split
  · exact h
  · exact h.append_left

theorem twoSegElfImage_wellFormed {elfBytes : List (BitVec 8)} (L : TwoSegElfLayout elfBytes) :
    (twoSegElfImage elfBytes L.seg0Len L.seg1Vaddr L.seg1MemSz).WellFormed = true := by
  have hSeg0EndLe : pageAlignUp (SEG0_VADDR + L.seg0Len) ≤ L.seg1Vaddr := by
    rw [L.seg1Vaddr_eq]; exact alignUp_pageAlignUp_le _
  have hSeg0LenGe : 0x800 ≤ L.seg0Len := L.seg0Len_ge
  have hSeg1VaddrMod : L.seg1Vaddr % 4096 = 0 := by
    rw [L.seg1Vaddr_eq]
    have h64 := alignUp_mod (SEG0_VADDR + L.seg0Len) PAGE_ALIGN (by decide)
    unfold PAGE_ALIGN at h64 ⊢; omega
  have hSeg1MemMod : L.seg1MemSz % 4096 = 0 := by
    rw [L.seg1MemSz_eq]
    have h64 := alignUp_mod (Nat.max 1 L.totalBssUsed) PAGE_ALIGN (by decide)
    unfold PAGE_ALIGN at h64 ⊢; omega
  have hSeg1MemPos : 0 < L.seg1MemSz := by
    rw [L.seg1MemSz_eq]; exact alignUp_pos _ _ (Nat.lt_of_lt_of_le (by omega) (Nat.le_max_left 1 _))
  have hEndLe : L.seg1Vaddr + L.seg1MemSz ≤ MAX_USER_END := L.userEnd_le
  have hMaxUser : MAX_USER_END = 2 ^ 37 := rfl
  have hSeg0PageEndGe : SEG0_VADDR + L.seg0Len ≤ pageAlignUp (SEG0_VADDR + L.seg0Len) := by
    unfold pageAlignUp Obj.pageSize; omega
  have hSeg0PageEndMod : pageAlignUp (SEG0_VADDR + L.seg0Len) % 4096 = 0 := by
    unfold pageAlignUp Obj.pageSize; exact Nat.mul_mod_left _ 4096
  have hR0Len := twoSegSeg0Region_length L
  have hSeg1VaddrGe : SEG0_VADDR + L.seg0Len ≤ L.seg1Vaddr := by
    rw [L.seg1Vaddr_eq]; exact alignUp_ge _ _
  have hSeg0Vaddr : SEG0_VADDR = 0x400000 := rfl
  have hEntryVaddr : ENTRY_VADDR = 0x400100 := rfl
  unfold ElfImage.WellFormed ElfImage.WellFormedFor twoSegElfImage
    regionsDisjointAndAlignedFor regionAlignedValidFor entryInExecRegionFor
  simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, List.any_cons, List.all_cons,
    List.all_nil, Bool.and_true, hR0Len, twoSegSeg1Region, Perm.rx, Perm.rw,
    BitVec.toNat_ofNat, arm64ElfCfg, Obj.pageSize, List.length_replicate]
  simp only [Nat.mod_eq_of_lt (show L.seg1Vaddr < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show L.seg1Vaddr + L.seg1MemSz < 2 ^ 64 by omega)]
  have hR0Mod : (pageAlignUp (SEG0_VADDR + L.seg0Len) - SEG0_VADDR) % 4096 = 0 := by omega
  have hBrkMod : (L.seg1Vaddr + L.seg1MemSz) % 4096 = 0 := by omega
  simp only [hSeg0Vaddr, hEntryVaddr] at hSeg0PageEndGe hSeg0EndLe hSeg0LenGe hEndLe hR0Mod hSeg1VaddrMod hSeg1MemMod hSeg1MemPos hBrkMod hSeg1VaddrGe ⊢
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

/-- Universal ELF64 parsing theorem for any 2-`PT_LOAD` ELF satisfying `TwoSegElfLayout`. -/
theorem twoSegElfImage_parse {elfBytes : List (BitVec 8)} (L : TwoSegElfLayout elfBytes) :
    Arm64.Process.ElfImage.parse elfBytes =
      .ok (twoSegElfImage elfBytes L.seg0Len L.seg1Vaddr L.seg1MemSz) := by
  have hFileSz : elfBytes.length = L.seg0Len := L.elfBytes_len
  have hSeg0Ge : 0x800 ≤ L.seg0Len := L.seg0Len_ge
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
    have h64 := alignUp_mod (Nat.max 1 L.totalBssUsed) PAGE_ALIGN (by decide)
    unfold PAGE_ALIGN at h64 ⊢; unfold Obj.pageSize; omega
  have hEhLen : elfHeaderBytes.length = 64 := rfl
  have hb0 : listGetByte elfBytes 0 = 0x7f := by rw [listGetByte_prefix L.ehdr_at (by omega)]; rfl
  have hb1 : listGetByte elfBytes 1 = 0x45 := by rw [listGetByte_prefix L.ehdr_at (by omega)]; rfl
  have hb2 : listGetByte elfBytes 2 = 0x4c := by rw [listGetByte_prefix L.ehdr_at (by omega)]; rfl
  have hb3 : listGetByte elfBytes 3 = 0x46 := by rw [listGetByte_prefix L.ehdr_at (by omega)]; rfl
  have hb4 : listGetByte elfBytes 4 = 2 := by rw [listGetByte_prefix L.ehdr_at (by omega)]; rfl
  have hb5 : listGetByte elfBytes 5 = 1 := by rw [listGetByte_prefix L.ehdr_at (by omega)]; rfl
  have hb6 : listGetByte elfBytes 6 = 1 := by rw [listGetByte_prefix L.ehdr_at (by omega)]; rfl
  have hEType : listReadU16LE elfBytes 16 = 2 := by rw [listReadU16LE_prefix L.ehdr_at (by omega)]; rfl
  have hEMach : listReadU16LE elfBytes 18 = 183 := by rw [listReadU16LE_prefix L.ehdr_at (by omega)]; rfl
  have hEVer : listReadU32LE elfBytes 20 = 1 := by rw [listReadU32LE_prefix L.ehdr_at (by omega)]; rfl
  have hEEntry : listReadU64LE elfBytes 24 = ENTRY_VADDR := by rw [listReadU64LE_prefix L.ehdr_at (by omega)]; rfl
  have hEPhoff : listReadU64LE elfBytes 32 = 64 := by rw [listReadU64LE_prefix L.ehdr_at (by omega)]; rfl
  have hEShoff : listReadU64LE elfBytes 40 = 0 := by rw [listReadU64LE_prefix L.ehdr_at (by omega)]; rfl
  have hEPhent : listReadU16LE elfBytes 54 = 56 := by rw [listReadU16LE_prefix L.ehdr_at (by omega)]; rfl
  have hEPhnum : listReadU16LE elfBytes 56 = 2 := by rw [listReadU16LE_prefix L.ehdr_at (by omega)]; rfl
  have hPh0 := listRead_phdr_fields (bytesAt_drop (d := 64) (off := 0) (by simpa using L.phdr0_at))
    (by decide) (by decide) (by decide) (by omega) (by omega)
  have hPh1 := listRead_phdr_fields
    (by have := bytesAt_drop (d := 120) (off := 0) (by simpa using L.phdr1_at); simpa [List.drop_drop] using this)
    (by decide) (by decide) (by omega) (by decide) (by omega)
  have hVaLim : arm64ElfCfg.vaLimit.toNat = 2 ^ 48 := by decide
  have hParsePh0 : parseProgramHeaderFor arm64ElfCfg elfBytes L.seg0Len (elfBytes.drop 64)
      64 112 [] 0#64 0 =
      .ok ([twoSegSeg0Region elfBytes L.seg0Len], BitVec.ofNat 64 (SEG0_VADDR + 64),
        pageAlignUp (SEG0_VADDR + L.seg0Len)) := by
    unfold parseProgramHeaderFor
    rcases hPh0 with ⟨f0, f4, f8, f16, f32, f40⟩
    rw [f0, f4, f8, f16, f32, f40]
    have hNot0 : (L.seg0Len == 0) = false := beq_false_of_ne (by omega)
    have hPageStart : pageAlignDown SEG0_VADDR = SEG0_VADDR := by decide
    have hPageEndLt : ¬ (pageAlignUp (SEG0_VADDR + L.seg0Len) > arm64ElfCfg.vaLimit.toNat) := by omega
    have hMin : Nat.min (pageAlignUp (SEG0_VADDR + L.seg0Len) - SEG0_VADDR) L.seg0Len = L.seg0Len := by
      apply Nat.min_eq_right; have : SEG0_VADDR = 0x400000 := rfl; omega
    have hTake : elfBytes.take L.seg0Len = elfBytes := by rw [← hFileSz]; exact List.take_length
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
  have hParsePh1 : parseProgramHeaderFor arm64ElfCfg elfBytes L.seg0Len ((elfBytes.drop 64).drop 56)
      64 112 [twoSegSeg0Region elfBytes L.seg0Len] (BitVec.ofNat 64 (SEG0_VADDR + 64))
      (pageAlignUp (SEG0_VADDR + L.seg0Len)) =
      .ok ([twoSegSeg0Region elfBytes L.seg0Len, twoSegSeg1Region L.seg1Vaddr L.seg1MemSz],
        BitVec.ofNat 64 (SEG0_VADDR + 64), L.seg1Vaddr + L.seg1MemSz) := by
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
    have hIns : insertRegionSorted (twoSegSeg1Region L.seg1Vaddr L.seg1MemSz)
        [twoSegSeg0Region elfBytes L.seg0Len] =
        [twoSegSeg0Region elfBytes L.seg0Len, twoSegSeg1Region L.seg1Vaddr L.seg1MemSz] := by
      unfold insertRegionSorted
      have hnotle : ¬ ((BitVec.ofNat 64 L.seg1Vaddr).toNat ≤ (BitVec.ofNat 64 SEG0_VADDR).toNat) := by
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show L.seg1Vaddr < 2 ^ 64 by omega)]
        have : SEG0_VADDR = 0x400000 := rfl; omega
      simp only [hnotle, ↓reduceIte, insertRegionSorted]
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
    change Except.ok (insertRegionSorted (twoSegSeg1Region L.seg1Vaddr L.seg1MemSz)
        [twoSegSeg0Region elfBytes L.seg0Len],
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
  change (parseProgramHeadersFor arm64ElfCfg elfBytes L.seg0Len 64 112 2 (elfBytes.drop 64) [] 0#64 0).bind _ = _
  simp only [parseProgramHeadersFor, hParsePh0, hParsePh1, bind, Except.bind, pure, Except.pure,
    parseSymtab, beq_self_eq_true, ↓reduceIte]
  have hwf : (twoSegElfImage elfBytes L.seg0Len L.seg1Vaddr L.seg1MemSz).WellFormedFor arm64ElfCfg = true :=
    twoSegElfImage_wellFormed L
  change (if !(twoSegElfImage elfBytes L.seg0Len L.seg1Vaddr L.seg1MemSz).WellFormedFor arm64ElfCfg
    then _ else Except.ok (twoSegElfImage elfBytes L.seg0Len L.seg1Vaddr L.seg1MemSz)) = _
  rw [hwf]; simp

/-- Universal Apple Silicon 16 KiB page-safety check for any 2-`PT_LOAD` ELF satisfying `TwoSegElfLayout`. -/
theorem twoSegElf_check16KPageSafe {elfBytes : List (BitVec 8)} (L : TwoSegElfLayout elfBytes) :
    checkElf16KPageSafe elfBytes = true := by
  have hFileSz : elfBytes.length = L.seg0Len := L.elfBytes_len
  have hSeg0Ge : 0x800 ≤ L.seg0Len := L.seg0Len_ge
  have hSeg1VaddrGe : SEG0_VADDR + L.seg0Len ≤ L.seg1Vaddr := by rw [L.seg1Vaddr_eq]; exact alignUp_ge _ _
  have hSeg1MemPos : 0 < L.seg1MemSz := by
    rw [L.seg1MemSz_eq]; exact alignUp_pos _ _ (Nat.lt_of_lt_of_le (by omega) (Nat.le_max_left 1 _))
  have hEndLe : L.seg1Vaddr + L.seg1MemSz ≤ MAX_USER_END := L.userEnd_le
  have hMaxUser : MAX_USER_END = 2 ^ 37 := rfl
  have hEhLen : elfHeaderBytes.length = 64 := rfl
  have hEPhoff : listReadU64LE elfBytes 32 = 64 := by rw [listReadU64LE_prefix L.ehdr_at (by omega)]; rfl
  have hEPhent : listReadU16LE elfBytes 54 = 56 := by rw [listReadU16LE_prefix L.ehdr_at (by omega)]; rfl
  have hEPhnum : listReadU16LE elfBytes 56 = 2 := by rw [listReadU16LE_prefix L.ehdr_at (by omega)]; rfl
  have hPh0Bytes : BytesAt (elfBytes.drop 64) 0 (phdrBytes 5 0 SEG0_VADDR L.seg0Len L.seg0Len) :=
    bytesAt_drop (d := 64) (off := 0) (by simpa using L.phdr0_at)
  have hPh1Bytes : BytesAt ((elfBytes.drop 64).drop 56) 0 (phdrBytes 6 0 L.seg1Vaddr 0 L.seg1MemSz) := by
    have := bytesAt_drop (d := 120) (off := 0) (by simpa using L.phdr1_at)
    simpa [List.drop_drop] using this
  have hPh0 := listRead_phdr_fields hPh0Bytes (by decide) (by decide) (by decide) (by omega) (by omega)
  have hPh0Al : listReadU64LE (elfBytes.drop 64) 48 = PAGE_ALIGN := listRead_phdr_align hPh0Bytes
  have hPh1 := listRead_phdr_fields hPh1Bytes (by decide) (by decide) (by omega) (by decide) (by omega)
  have hPh1Al : listReadU64LE ((elfBytes.drop 64).drop 56) 48 = PAGE_ALIGN := listRead_phdr_align hPh1Bytes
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

end Vane.Proofs.Elf.Loader
