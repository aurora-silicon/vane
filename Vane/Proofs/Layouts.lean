module

public import Vane.Binary
public import Vane.TaskStream
public import Vane.Register
public import Vane.Tiling
public import Vane.Pe
public import Vane.Lut
public import Vane.Pool
public import Vane.Verify
public import Vane.View
public import Vane.Matmul
public import Vane.Conv
public import Vane.Proofs.WordLayout

@[expose] public section

namespace Vane.Proofs

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Tiling
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.Verify
open Vane.View
open Vane.Matmul
open Vane.Conv

-- ============================================================================
-- 7. Milestone 4: Multi-task WordLayout round-trips & [DL] / header invariants
-- ============================================================================

theorem taskHeader2_roundTrip (firstFlags lastFlag : UInt32)
    (hff : firstFlags < 256) (hlf : lastFlag < 2) :
    ∃ w, encodeWord taskHeader2Layout #[("firstFlags", firstFlags), ("lastFlag", lastFlag)] = .ok w ∧
         decodeFieldChecked taskHeader2Layout w "firstFlags" = .ok firstFlags ∧
         decodeFieldChecked taskHeader2Layout w "lastFlag" = .ok lastFlag := by
  have h1 : ¬ firstFlags.toNat ≥ 256 := u32_not_ge_of_lt hff
  have h2 : ¬ lastFlag.toNat ≥ 2 := u32_not_ge_of_lt hlf
  have henc : encodeWord taskHeader2Layout #[("firstFlags", firstFlags), ("lastFlag", lastFlag)] =
      .ok (((0 : UInt32) ||| (firstFlags <<< 0)) ||| (lastFlag <<< 26)) := by
    change (if firstFlags.toNat ≥ 256 then _ else if lastFlag.toNat ≥ 2 then _ else _) = _
    simp only [h1, h2, ↓reduceIte]
    rfl
  exact ⟨_, henc,
    encodeWord_decodeFieldChecked _ _ _ "firstFlags" firstFlags henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "lastFlag" lastFlag henc rfl⟩

theorem taskHeader8Multi_roundTrip (active isLast ene : UInt32)
    (ha : active < 2) (hl : isLast < 2) (he : ene < 8) :
    ∃ w, encodeWord taskHeader8MultiLayout #[("active", active), ("isLast", isLast), ("ene", ene)] = .ok w ∧
         decodeFieldChecked taskHeader8MultiLayout w "active" = .ok active ∧
         decodeFieldChecked taskHeader8MultiLayout w "isLast" = .ok isLast ∧
         decodeFieldChecked taskHeader8MultiLayout w "ene" = .ok ene := by
  have h1 : ¬ active.toNat ≥ 2 := u32_not_ge_of_lt ha
  have h2 : ¬ isLast.toNat ≥ 2 := u32_not_ge_of_lt hl
  have h3 : ¬ ene.toNat ≥ 8 := u32_not_ge_of_lt he
  have henc : encodeWord taskHeader8MultiLayout #[("active", active), ("isLast", isLast), ("ene", ene)] =
      .ok ((((0 : UInt32) ||| (active <<< 0)) ||| (isLast <<< 3)) ||| (ene <<< 16)) := by
    change (if active.toNat ≥ 2 then _ else if isLast.toNat ≥ 2 then _ else if ene.toNat ≥ 8 then _ else _) = _
    simp only [h1, h2, h3, ↓reduceIte]
    rfl
  exact ⟨_, henc,
    encodeWord_decodeFieldChecked _ _ _ "active" active henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "isLast" isLast henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "ene" ene henc rfl⟩

/-- Any 9-word multi-task `header[8]` encoded with `active = 1` never sets bit 1,
    so `(w &&& 3) ≠ 3` and task-stream decoders always classify it as a 9-word header. -/
theorem taskHeader8Multi_never_10word (isLast ene : UInt32)
    (hl : isLast < 2) (he : ene < 8) :
    ∃ w, encodeWord taskHeader8MultiLayout #[("active", 1), ("isLast", isLast), ("ene", ene)] = .ok w ∧
         (w &&& 3) ≠ 3 := by
  have h2 : ¬ isLast.toNat ≥ 2 := u32_not_ge_of_lt hl
  have h3 : ¬ ene.toNat ≥ 8 := u32_not_ge_of_lt he
  have henc : encodeWord taskHeader8MultiLayout #[("active", 1), ("isLast", isLast), ("ene", ene)] =
      .ok ((((0 : UInt32) ||| ((1 : UInt32) <<< 0)) ||| (isLast <<< 3)) ||| (ene <<< 16)) := by
    change (if isLast.toNat ≥ 2 then _ else if ene.toNat ≥ 8 then _ else _) = _
    simp only [h2, h3, ↓reduceIte]
    rfl
  refine ⟨_, henc, ?_⟩
  intro heq
  have hbit := congrArg (fun u : UInt32 => u.toBitVec[1]) heq
  have h3t : (3 : UInt32).toBitVec[1] = true := by simp [BitVec.getElem_eq_testBit_toNat]; decide
  have hbit1 : (((((0 : UInt32) ||| ((1 : UInt32) <<< 0)) ||| (isLast <<< 3)) ||| (ene <<< 16)) &&& 3).toBitVec[1] = false := by
    have h0 : (0 : UInt32).toBitVec[1] = false := by simp [BitVec.getElem_eq_testBit_toNat]
    have hone : ((1 : UInt32) <<< 0).toBitVec[1] = false := by simp [BitVec.getElem_eq_testBit_toNat]; decide
    have hl1 : (isLast <<< 3).toBitVec[1] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      change (isLast <<< 3).toNat.testBit 1 = false
      rw [UInt32.toNat_shiftLeft]
      change ((isLast.toNat <<< 3) % 2 ^ 32).testBit 1 = false
      rw [Nat.testBit_mod_two_pow]
      simp [Nat.testBit_shiftLeft]
    have he1 : (ene <<< 16).toBitVec[1] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      change (ene <<< 16).toNat.testBit 1 = false
      rw [UInt32.toNat_shiftLeft]
      change ((ene.toNat <<< 16) % 2 ^ 32).testBit 1 = false
      rw [Nat.testBit_mod_two_pow]
      simp [Nat.testBit_shiftLeft]
    rw [u32_bit_and _ _ 1 (by omega), u32_bit_or _ _ 1 (by omega),
        u32_bit_or _ _ 1 (by omega), u32_bit_or _ _ 1 (by omega),
        h0, hone, hl1, he1]
    rfl
  rw [hbit1, h3t] at hbit
  cases hbit

theorem srcDepMulti_roundTrip (name : String) (code task depDist depKind : UInt32)
    (hc : code < 256) (ht : task < 256) (hd : depDist < 16) (hk : depKind < 4) :
    ∃ w, encodeWord (srcDepMultiLayout name) #[
            ("code", code), ("task", task), ("depDist", depDist), ("depKind", depKind)
          ] = .ok w ∧
         decodeFieldChecked (srcDepMultiLayout name) w "code" = .ok code ∧
         decodeFieldChecked (srcDepMultiLayout name) w "task" = .ok task ∧
         decodeFieldChecked (srcDepMultiLayout name) w "depDist" = .ok depDist ∧
         decodeFieldChecked (srcDepMultiLayout name) w "depKind" = .ok depKind := by
  have h1 : ¬ code.toNat ≥ 256 := u32_not_ge_of_lt hc
  have h2 : ¬ task.toNat ≥ 256 := u32_not_ge_of_lt ht
  have h3 : ¬ depDist.toNat ≥ 16 := u32_not_ge_of_lt hd
  have h4 : ¬ depKind.toNat ≥ 4 := u32_not_ge_of_lt hk
  have hlay : validateWordLayout (srcDepMultiLayout name) = .ok 0x3fff00ff := by
    simp [validateWordLayout, srcDepMultiLayout, validateWordLayoutFields, BitField.mask, BitField.maskNat]
    rfl
  have hval : validateEncodeValues name (srcDepMultiLayout name).fields.toList
      [("code", code), ("task", task), ("depDist", depDist), ("depKind", depKind)] [] = .ok () := by
    simp [srcDepMultiLayout, validateEncodeValues]
  have henc : encodeWord (srcDepMultiLayout name) #[
      ("code", code), ("task", task), ("depDist", depDist), ("depKind", depKind)
    ] = .ok (((((0 : UInt32) ||| (code <<< 0)) ||| (task <<< 16)) ||| (depDist <<< 24)) ||| (depKind <<< 28)) := by
    unfold encodeWord
    rw [hlay]
    simp only [bind, Except.bind]
    have hval' : validateEncodeValues (srcDepMultiLayout name).name (srcDepMultiLayout name).fields.toList
        #[("code", code), ("task", task), ("depDist", depDist), ("depKind", depKind)].toList [] = .ok () := hval
    rw [hval']
    simp [srcDepMultiLayout, encodeWordFields, List.find?]
    have c1 : ¬ 256 ≤ code.toNat := by omega
    have c2 : ¬ 256 ≤ task.toNat := by omega
    have c3 : ¬ 16 ≤ depDist.toNat := by omega
    have c4 : ¬ 4 ≤ depKind.toNat := by omega
    simp [c1, c2, c3, c4]
  exact ⟨_, henc,
    encodeWord_decodeFieldChecked _ _ _ "code" code henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "task" task henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "depDist" depDist henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "depKind" depKind henc rfl⟩

theorem kernelStageMulti_roundTrip (sparse kernEn isLast kernCfg stage : UInt32)
    (hsp : sparse < 2) (hke : kernEn < 2) (hil : isLast < 2) (hkc : kernCfg < 2) (hst : stage < 256) :
    ∃ w, encodeWord kernelStageMultiLayout #[
            ("sparse", sparse), ("kernEn", kernEn), ("isLast", isLast), ("kernCfg", kernCfg), ("stage", stage)
          ] = .ok w ∧
         decodeFieldChecked kernelStageMultiLayout w "sparse" = .ok sparse ∧
         decodeFieldChecked kernelStageMultiLayout w "kernEn" = .ok kernEn ∧
         decodeFieldChecked kernelStageMultiLayout w "isLast" = .ok isLast ∧
         decodeFieldChecked kernelStageMultiLayout w "kernCfg" = .ok kernCfg ∧
         decodeFieldChecked kernelStageMultiLayout w "stage" = .ok stage := by
  have h1 : ¬ sparse.toNat ≥ 2 := u32_not_ge_of_lt hsp
  have h2 : ¬ kernEn.toNat ≥ 2 := u32_not_ge_of_lt hke
  have h3 : ¬ isLast.toNat ≥ 2 := u32_not_ge_of_lt hil
  have h4 : ¬ kernCfg.toNat ≥ 2 := u32_not_ge_of_lt hkc
  have h5 : ¬ stage.toNat ≥ 256 := u32_not_ge_of_lt hst
  have henc : encodeWord kernelStageMultiLayout #[
      ("sparse", sparse), ("kernEn", kernEn), ("isLast", isLast), ("kernCfg", kernCfg), ("stage", stage)
    ] = .ok ((((((0 : UInt32) ||| (sparse <<< 5)) ||| (kernEn <<< 6)) ||| (isLast <<< 7)) |||
      (kernCfg <<< 9)) ||| (stage <<< 16)) := by
    change (if sparse.toNat ≥ 2 then _ else if kernEn.toNat ≥ 2 then _ else
            if isLast.toNat ≥ 2 then _ else if kernCfg.toNat ≥ 2 then _ else
            if stage.toNat ≥ 256 then _ else _) = _
    simp only [h1, h2, h3, h4, h5, ↓reduceIte]
    rfl
  exact ⟨_, henc,
    encodeWord_decodeFieldChecked _ _ _ "sparse" sparse henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "kernEn" kernEn henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "isLast" isLast henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "kernCfg" kernCfg henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "stage" stage henc rfl⟩

/-- `[DL]` Direct PE DRAM write line rule: whenever `peIsDirect` authorizes direct mode,
    either the output fits in a single strip (`outW ≤ 2^k`) or each strip spans an exact
    multiple of 64-byte DMA lines (`2^k % 32 = 0` at `P = 1`). -/
theorem peIsDirect_line_rule (target : Target) (outW k : Nat)
    (h : peIsDirect target outW k = true) :
    outW ≤ peStripWidth k ∨ peStripWidth k % 32 = 0 := by
  unfold peIsDirect at h
  dsimp only at h
  by_cases hc : outW > peStripWidth k ∧ peStripWidth k % 32 ≠ 0
  · have hcond : (decide (outW > peStripWidth k) && (peStripWidth k % 32 != 0)) = true := by
      simp [hc.1, hc.2]
    rw [hcond] at h
    simp at h
  · omega


-- ============================================================================
-- 15. Milestone 5D: Dynamic MatMul Bitfields, Multi-Head Stride Identity,
--     and Kernel Slot Bounds
-- ============================================================================

theorem taskHeader8ExtLayout_valid : (validateWordLayout taskHeader8ExtLayout).isOk = true := by decide
theorem neMatmulCommonLayout_valid : (validateWordLayout neMatmulCommonLayout).isOk = true := by decide
theorem neMatmulCfgLayout_h16_valid : (validateWordLayout (neMatmulCfgLayout .h16)).isOk = true := by decide
theorem neMatmulCfgLayout_h17_valid : (validateWordLayout (neMatmulCfgLayout .h17)).isOk = true := by decide
theorem kernelStageDynLayout_valid : (validateWordLayout kernelStageDynLayout).isOk = true := by decide
theorem chunkSlotDynLayout_valid : (validateWordLayout chunkSlotDynLayout).isOk = true := by decide

theorem taskHeader8Ext_roundTrip (active hasExtHdr isLast ene : UInt32)
    (ha : active < 2) (hext : hasExtHdr < 2) (hl : isLast < 2) (he : ene < 8) :
    ∃ w, encodeWord taskHeader8ExtLayout #[
            ("active", active), ("hasExtHdr", hasExtHdr), ("isLast", isLast), ("ene", ene)
          ] = .ok w ∧
         decodeFieldChecked taskHeader8ExtLayout w "active" = .ok active ∧
         decodeFieldChecked taskHeader8ExtLayout w "hasExtHdr" = .ok hasExtHdr ∧
         decodeFieldChecked taskHeader8ExtLayout w "isLast" = .ok isLast ∧
         decodeFieldChecked taskHeader8ExtLayout w "ene" = .ok ene := by
  have h1 : ¬ active.toNat ≥ 2 := u32_not_ge_of_lt ha
  have h2 : ¬ hasExtHdr.toNat ≥ 2 := u32_not_ge_of_lt hext
  have h3 : ¬ isLast.toNat ≥ 2 := u32_not_ge_of_lt hl
  have h4 : ¬ ene.toNat ≥ 8 := u32_not_ge_of_lt he
  have henc : encodeWord taskHeader8ExtLayout #[
      ("active", active), ("hasExtHdr", hasExtHdr), ("isLast", isLast), ("ene", ene)
    ] = .ok (((((0 : UInt32) ||| (active <<< 0)) ||| (hasExtHdr <<< 1)) ||| (isLast <<< 3)) ||| (ene <<< 16)) := by
    change (if active.toNat ≥ 2 then _ else if hasExtHdr.toNat ≥ 2 then _ else
            if isLast.toNat ≥ 2 then _ else if ene.toNat ≥ 8 then _ else _) = _
    simp only [h1, h2, h3, h4, ↓reduceIte]
    rfl
  exact ⟨_, henc,
    encodeWord_decodeFieldChecked _ _ _ "active" active henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "hasExtHdr" hasExtHdr henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "isLast" isLast henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "ene" ene henc rfl⟩

/-- Any extended 10-word task header (`active = 1`, `hasExtHdr = 1`) satisfies `(w &&& 3) = 3`,
    so `encodeTaskStream`, `validateTaskStream`, and `decodeTaskStream` always classify it as 10 words. -/
theorem taskHeader8Ext_is_10word (isLast ene : UInt32)
    (hl : isLast < 2) (he : ene < 8) :
    ∃ w, encodeWord taskHeader8ExtLayout #[
            ("active", 1), ("hasExtHdr", 1), ("isLast", isLast), ("ene", ene)
          ] = .ok w ∧
         (w &&& 3) = 3 := by
  have h3 : ¬ isLast.toNat ≥ 2 := u32_not_ge_of_lt hl
  have h4 : ¬ ene.toNat ≥ 8 := u32_not_ge_of_lt he
  have henc : encodeWord taskHeader8ExtLayout #[
      ("active", 1), ("hasExtHdr", 1), ("isLast", isLast), ("ene", ene)
    ] = .ok (((((0 : UInt32) ||| ((1 : UInt32) <<< 0)) ||| ((1 : UInt32) <<< 1)) |||
              (isLast <<< 3)) ||| (ene <<< 16)) := by
    change (if isLast.toNat ≥ 2 then _ else if ene.toNat ≥ 8 then _ else _) = _
    simp only [h3, h4, ↓reduceIte]
    rfl
  refine ⟨_, henc, ?_⟩
  apply u32_eq_of_bit_eq
  intro i hi
  rw [u32_bit_and _ _ i hi, u32_bit_or _ _ i hi, u32_bit_or _ _ i hi,
      u32_bit_or _ _ i hi, u32_bit_or _ _ i hi]
  by_cases hi2 : i < 2
  · have hcase : i = 0 ∨ i = 1 := by omega
    rcases hcase with rfl | rfl
    · simp
    · simp
  · have h3_i : (3#32 : BitVec 32)[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      change (3 : Nat).testBit i = false
      exact Nat.testBit_lt_two_pow (by
        have hpow : 4 ≤ 2 ^ i := by
          have : 2 ^ 2 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          simpa using this
        omega)
    simp [h3_i]

theorem neMatmulCommon_roundTrip (lo2 shPref shMin shMax f dynKern : UInt32)
    (hlo : lo2 < 2) (hsp : shPref < 8) (hsm : shMin < 8) (hsx : shMax < 8) (hf : f < 8) (hd : dynKern < 2) :
    ∃ w, encodeWord neMatmulCommonLayout #[
            ("lo2", lo2), ("shPref", shPref), ("shMin", shMin),
            ("shMax", shMax), ("F", f), ("dynKern", dynKern)
          ] = .ok w ∧
         decodeFieldChecked neMatmulCommonLayout w "lo2" = .ok lo2 ∧
         decodeFieldChecked neMatmulCommonLayout w "shPref" = .ok shPref ∧
         decodeFieldChecked neMatmulCommonLayout w "shMin" = .ok shMin ∧
         decodeFieldChecked neMatmulCommonLayout w "shMax" = .ok shMax ∧
         decodeFieldChecked neMatmulCommonLayout w "F" = .ok f ∧
         decodeFieldChecked neMatmulCommonLayout w "dynKern" = .ok dynKern := by
  have h1 : ¬ lo2.toNat ≥ 2 := u32_not_ge_of_lt hlo
  have h2 : ¬ shPref.toNat ≥ 8 := u32_not_ge_of_lt hsp
  have h3 : ¬ shMin.toNat ≥ 8 := u32_not_ge_of_lt hsm
  have h4 : ¬ shMax.toNat ≥ 8 := u32_not_ge_of_lt hsx
  have h5 : ¬ f.toNat ≥ 8 := u32_not_ge_of_lt hf
  have h6 : ¬ dynKern.toNat ≥ 2 := u32_not_ge_of_lt hd
  have henc : encodeWord neMatmulCommonLayout #[
      ("lo2", lo2), ("shPref", shPref), ("shMin", shMin),
      ("shMax", shMax), ("F", f), ("dynKern", dynKern)
    ] = .ok (((((((0 : UInt32) ||| (lo2 <<< 2)) ||| (shPref <<< 8)) ||| (shMin <<< 12)) |||
               (shMax <<< 16)) ||| (f <<< 19)) ||| (dynKern <<< 29)) := by
    change (if lo2.toNat ≥ 2 then _ else if shPref.toNat ≥ 8 then _ else
            if shMin.toNat ≥ 8 then _ else if shMax.toNat ≥ 8 then _ else
            if f.toNat ≥ 8 then _ else if dynKern.toNat ≥ 2 then _ else _) = _
    simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
    rfl
  exact ⟨_, henc,
    encodeWord_decodeFieldChecked _ _ _ "lo2" lo2 henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "shPref" shPref henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "shMin" shMin henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "shMax" shMax henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "F" f henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "dynKern" dynKern henc rfl⟩

theorem neMatmulCfg_roundTrip (target : Target) (dynKern : UInt32) (hd : dynKern < 2) :
    ∃ w, encodeWord (neMatmulCfgLayout target) #[("dynKern", dynKern)] = .ok w ∧
         decodeFieldChecked (neMatmulCfgLayout target) w "dynKern" = .ok dynKern := by
  have h1 : ¬ dynKern.toNat ≥ 2 := u32_not_ge_of_lt hd
  cases target with
  | h16 =>
    have henc : encodeWord (neMatmulCfgLayout .h16) #[("dynKern", dynKern)] =
        .ok ((neCfgValue .h16) ||| (dynKern <<< 16)) := by
      change (if dynKern.toNat ≥ 2 then _ else _) = _
      simp only [h1, ↓reduceIte]
      rfl
    exact ⟨_, henc, encodeWord_decodeFieldChecked _ _ _ "dynKern" dynKern henc rfl⟩
  | h17 =>
    have henc : encodeWord (neMatmulCfgLayout .h17) #[("dynKern", dynKern)] =
        .ok ((neCfgValue .h17) ||| (dynKern <<< 16)) := by
      change (if dynKern.toNat ≥ 2 then _ else _) = _
      simp only [h1, ↓reduceIte]
      rfl
    exact ⟨_, henc, encodeWord_decodeFieldChecked _ _ _ "dynKern" dynKern henc rfl⟩

theorem kernelStageDyn_roundTrip (sparse kernEn isLast kernCfg h17Dyn stage : UInt32)
    (hsp : sparse < 2) (hke : kernEn < 2) (hil : isLast < 2)
    (hkc : kernCfg < 2) (hd : h17Dyn < 2) (hst : stage < 256) :
    ∃ w, encodeWord kernelStageDynLayout #[
            ("sparse", sparse), ("kernEn", kernEn), ("isLast", isLast),
            ("kernCfg", kernCfg), ("h17Dyn", h17Dyn), ("stage", stage)
          ] = .ok w ∧
         decodeFieldChecked kernelStageDynLayout w "sparse" = .ok sparse ∧
         decodeFieldChecked kernelStageDynLayout w "kernEn" = .ok kernEn ∧
         decodeFieldChecked kernelStageDynLayout w "isLast" = .ok isLast ∧
         decodeFieldChecked kernelStageDynLayout w "kernCfg" = .ok kernCfg ∧
         decodeFieldChecked kernelStageDynLayout w "h17Dyn" = .ok h17Dyn ∧
         decodeFieldChecked kernelStageDynLayout w "stage" = .ok stage := by
  have h1 : ¬ sparse.toNat ≥ 2 := u32_not_ge_of_lt hsp
  have h2 : ¬ kernEn.toNat ≥ 2 := u32_not_ge_of_lt hke
  have h3 : ¬ isLast.toNat ≥ 2 := u32_not_ge_of_lt hil
  have h4 : ¬ kernCfg.toNat ≥ 2 := u32_not_ge_of_lt hkc
  have h5 : ¬ h17Dyn.toNat ≥ 2 := u32_not_ge_of_lt hd
  have h6 : ¬ stage.toNat ≥ 256 := u32_not_ge_of_lt hst
  have henc : encodeWord kernelStageDynLayout #[
      ("sparse", sparse), ("kernEn", kernEn), ("isLast", isLast),
      ("kernCfg", kernCfg), ("h17Dyn", h17Dyn), ("stage", stage)
    ] = .ok (((((((0 : UInt32) ||| (sparse <<< 5)) ||| (kernEn <<< 6)) ||| (isLast <<< 7)) |||
               (kernCfg <<< 9)) ||| (h17Dyn <<< 10)) ||| (stage <<< 16)) := by
    change (if sparse.toNat ≥ 2 then _ else if kernEn.toNat ≥ 2 then _ else
            if isLast.toNat ≥ 2 then _ else if kernCfg.toNat ≥ 2 then _ else
            if h17Dyn.toNat ≥ 2 then _ else if stage.toNat ≥ 256 then _ else _) = _
    simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
    rfl
  exact ⟨_, henc,
    encodeWord_decodeFieldChecked _ _ _ "sparse" sparse henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "kernEn" kernEn henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "isLast" isLast henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "kernCfg" kernCfg henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "h17Dyn" h17Dyn henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "stage" stage henc rfl⟩

theorem chunkSlotDyn_roundTrip (en on20 prod keepLive task : UInt32)
    (he : en < 2) (ho : on20 < 2) (hp : prod < 2) (hk : keepLive < 2) (ht : task < 256) :
    ∃ w, encodeWord chunkSlotDynLayout #[
            ("enable", en), ("on20", on20), ("produced", prod), ("keepLive", keepLive), ("task", task)
          ] = .ok w ∧
         decodeFieldChecked chunkSlotDynLayout w "enable" = .ok en ∧
         decodeFieldChecked chunkSlotDynLayout w "on20" = .ok on20 ∧
         decodeFieldChecked chunkSlotDynLayout w "produced" = .ok prod ∧
         decodeFieldChecked chunkSlotDynLayout w "keepLive" = .ok keepLive ∧
         decodeFieldChecked chunkSlotDynLayout w "task" = .ok task := by
  have h1 : ¬ en.toNat ≥ 2 := u32_not_ge_of_lt he
  have h2 : ¬ on20.toNat ≥ 2 := u32_not_ge_of_lt ho
  have h3 : ¬ prod.toNat ≥ 2 := u32_not_ge_of_lt hp
  have h4 : ¬ keepLive.toNat ≥ 2 := u32_not_ge_of_lt hk
  have h5 : ¬ task.toNat ≥ 256 := u32_not_ge_of_lt ht
  have henc : encodeWord chunkSlotDynLayout #[
      ("enable", en), ("on20", on20), ("produced", prod), ("keepLive", keepLive), ("task", task)
    ] = .ok ((((((0 : UInt32) ||| (en <<< 0)) ||| (on20 <<< 5)) ||| (prod <<< 6)) |||
              (keepLive <<< 7)) ||| (task <<< 16)) := by
    change (if en.toNat ≥ 2 then _ else if on20.toNat ≥ 2 then _ else
            if prod.toNat ≥ 2 then _ else if keepLive.toNat ≥ 2 then _ else
            if task.toNat ≥ 256 then _ else _) = _
    simp only [h1, h2, h3, h4, h5, ↓reduceIte]
    rfl
  exact ⟨_, henc,
    encodeWord_decodeFieldChecked _ _ _ "enable" en henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "on20" on20 henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "produced" prod henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "keepLive" keepLive henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "task" task henc rfl⟩

/-- Exact byte-address identity between graph-IR stacked multi-head layout `[1, heads * M, 1, K]`
    and hardware batched layout `[heads, M, 1, K]`: element `(h, m, k)` lies at the exact same
    DRAM byte offset in both layouts under 64-byte row alignment. -/
theorem multiHead_stacked_offset_eq (m k h i j : Nat) :
    let rowStride := alignUp (2 * k) 64
    (h * m + i) * rowStride + 2 * j = h * (m * rowStride) + i * rowStride + 2 * j := by
  intro rowStride
  rw [Nat.add_mul, Nat.mul_assoc]

/-- Exact total DRAM span identity between `[1, heads * M, 1, K]` and `[heads, M, 1, K]`. -/
theorem multiHead_stacked_span_eq (heads m k : Nat) :
    Shape4D.span { n := 1, c := heads * m, h := 1, w := k } =
    Shape4D.span { n := heads, c := m, h := 1, w := k } := by
  simp [Shape4D.span, Shape4D.batchStride, Shape4D.planeStride, Shape4D.rowStride, Nat.mul_assoc]

/-- Every active dynamic-kernel chunk slot `s < min 16 m` fits inside one per-batch kernel slice
    `[0, m * chunkSize)`. -/
theorem dynKernelSlot_end_le_round (s m chunkSize : Nat) (hs : s < min 16 m) :
    s * chunkSize + chunkSize ≤ m * chunkSize := by
  have hsm : s + 1 ≤ m := by omega
  have hmul : (s + 1) * chunkSize ≤ m * chunkSize := Nat.mul_le_mul_right chunkSize hsm
  simpa [Nat.add_mul, Nat.one_mul] using hmul

/-- Every dynamic-kernel chunk slot offset `s * matmulChunkSize k` is 64-byte aligned. -/
theorem dynKernelSlot_aligned (s k : Nat) :
    (s * matmulChunkSize k) % 64 = 0 := by
  have hcs : matmulChunkSize k % 64 = 0 := alignUp_dvd (2 * k) 64 (by omega)
  rw [Nat.mul_mod, hcs, Nat.mul_zero, Nat.zero_mod]

/-- The dynamic kernel round stride `(if m > 1 then m else b) * chunkSize` never exceeds
    the total runtime kernel span `b * m * chunkSize`. -/
theorem dynKernelRound_le_total (b m chunkSize : Nat) (hb : 1 ≤ b) (hm : 1 ≤ m) :
    (if m > 1 then m else b) * chunkSize ≤ b * m * chunkSize := by
  apply Nat.mul_le_mul_right
  split
  · have h1 : 1 * m ≤ b * m := Nat.mul_le_mul_right m hb
    simpa using h1
  · have h1 : b * 1 ≤ b * m := Nat.mul_le_mul_left b hm
    simpa using h1

/-- Every batch slice `h < b` of size `m * chunkSize` fits inside the total kernel span `b * m * chunkSize`. -/
theorem dynKernelBatch_end_le_total (h b m chunkSize : Nat) (hh : h < b) :
    h * (m * chunkSize) + m * chunkSize ≤ b * (m * chunkSize) := by
  have hhb : h + 1 ≤ b := by omega
  have hmul : (h + 1) * (m * chunkSize) ≤ b * (m * chunkSize) := Nat.mul_le_mul_right _ hhb
  simpa [Nat.add_mul, Nat.one_mul] using hmul

/-- Row-slicing `M` into chunks of at most 16 rows produces valid slice bounds
    `1 ≤ Mi ≤ 16` and `m0 + Mi ≤ M` for every slice index `si < ceilDiv M 16`. -/
theorem matmulRowSlice_partition_bounds (m si : Nat) (hsi : si < ceilDiv m 16) :
    let m0 := si * 16
    let mi := min 16 (m - m0)
    1 ≤ mi ∧ mi ≤ 16 ∧ m0 + mi ≤ m := by
  dsimp only
  simp [ceilDiv] at hsi
  omega

/-- Every per-batch interval `[bIdx * (totalM * row) + m0 * row, bIdx * (totalM * row) + (m0 + mi) * row)`
    of a row slice `(m0, mi)` with `m0 + mi ≤ totalM` lies within `[0, b * (totalM * row))`. -/
theorem matmulRowSlice_end_le_total (bIdx b m0 mi totalM row : Nat)
    (hb : bIdx < b) (hslice : m0 + mi ≤ totalM) :
    bIdx * (totalM * row) + m0 * row + mi * row ≤ b * (totalM * row) := by
  have h1 : m0 * row + mi * row ≤ totalM * row := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right row hslice
  have h2 : bIdx * (totalM * row) + totalM * row ≤ b * (totalM * row) :=
    dynKernelBatch_end_le_total bIdx b totalM row hb
  omega

/-- Any two disjoint row slices `(m0a, ma)` and `(m0b, mb)` (`m0a + ma ≤ m0b`, `m0b + mb ≤ totalM`)
    have pairwise disjoint per-batch byte intervals across all batch pairs `(ba, bb)`. -/
theorem matmulRowSlice_disjoint (ba bb m0a ma m0b mb totalM row : Nat)
    (hab : m0a + ma ≤ m0b) (hb : m0b + mb ≤ totalM) :
    let loA := ba * (totalM * row) + m0a * row
    let hiA := loA + ma * row
    let loB := bb * (totalM * row) + m0b * row
    let hiB := loB + mb * row
    hiA ≤ loB ∨ hiB ≤ loA := by
  dsimp only
  by_cases hlt : ba < bb
  · left
    have h1 : ba * (totalM * row) + m0a * row + ma * row ≤ bb * (totalM * row) :=
      matmulRowSlice_end_le_total ba bb m0a ma totalM row hlt (by omega)
    omega
  · by_cases heq : ba = bb
    · left
      subst heq
      have h1 : m0a * row + ma * row ≤ m0b * row := by
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right row hab
      omega
    · right
      have hgt : bb < ba := by omega
      have h1 : bb * (totalM * row) + m0b * row + mb * row ≤ ba * (totalM * row) :=
        matmulRowSlice_end_le_total bb ba m0b mb totalM row hgt hb
      omega


-- ============================================================================
-- 18. Production WordLayout Completeness (remaining 16/37 layouts -> 100% coverage)
-- ============================================================================

theorem dim16_roundTrip (name : String) (val : UInt32) (hv : val < 65536) :
    ∃ w, encodeWord (dim16Layout name) #[("val", val)] = .ok w ∧
         decodeFieldChecked (dim16Layout name) w "val" = .ok val := by
  have h1 : ¬ val.toNat ≥ 65536 := u32_not_ge_of_lt hv
  have hlay : validateWordLayout (dim16Layout name) = .ok 0x0000ffff := by
    simp [validateWordLayout, dim16Layout, validateWordLayoutFields, BitField.mask, BitField.maskNat]
  have hval : validateEncodeValues name (dim16Layout name).fields.toList [("val", val)] [] = .ok () := by
    simp [dim16Layout, validateEncodeValues]
  have henc : encodeWord (dim16Layout name) #[("val", val)] = .ok ((0 : UInt32) ||| (val <<< 0)) := by
    unfold encodeWord
    rw [hlay]; simp only [bind, Except.bind]
    have hval' : validateEncodeValues (dim16Layout name).name (dim16Layout name).fields.toList
        #[("val", val)].toList [] = .ok () := hval
    rw [hval']
    simp [dim16Layout, encodeWordFields, List.find?]
    omega
  exact ⟨_, henc, encodeWord_decodeFieldChecked _ _ _ "val" val henc rfl⟩

theorem u32_roundTrip (name : String) (val : UInt32) :
    ∃ w, encodeWord (u32Layout name) #[("val", val)] = .ok w ∧
         decodeFieldChecked (u32Layout name) w "val" = .ok val := by
  have hlay : validateWordLayout (u32Layout name) = .ok 0xffffffff := by
    simp [validateWordLayout, u32Layout, validateWordLayoutFields, BitField.mask, BitField.maskNat]
  have hval : validateEncodeValues name (u32Layout name).fields.toList [("val", val)] [] = .ok () := by
    simp [u32Layout, validateEncodeValues]
  have henc : encodeWord (u32Layout name) #[("val", val)] = .ok ((0 : UInt32) ||| (val <<< 0)) := by
    unfold encodeWord
    rw [hlay]; simp only [bind, Except.bind]
    have hval' : validateEncodeValues (u32Layout name).name (u32Layout name).fields.toList
        #[("val", val)].toList [] = .ok () := hval
    rw [hval']
    simp [u32Layout, encodeWordFields, List.find?]
    exact Nat.lt_of_lt_of_eq val.toNat_lt rfl
  exact ⟨_, henc, encodeWord_decodeFieldChecked _ _ _ "val" val henc rfl⟩

theorem dwGroups_roundTrip (perGroupIn : UInt32) (h : perGroupIn < 65536) :
    ∃ w, encodeWord dwGroupsLayout #[("perGroupIn", perGroupIn)] = .ok w ∧
         decodeFieldChecked dwGroupsLayout w "perGroupIn" = .ok perGroupIn := by
  have h1 : ¬ perGroupIn.toNat ≥ 65536 := u32_not_ge_of_lt h
  have henc : encodeWord dwGroupsLayout #[("perGroupIn", perGroupIn)] =
      .ok ((0x00004000 : UInt32) ||| (perGroupIn <<< 16)) := by
    change (if perGroupIn.toNat ≥ 65536 then _ else _) = _
    simp only [h1, ↓reduceIte]; rfl
  exact ⟨_, henc, encodeWord_decodeFieldChecked _ _ _ "perGroupIn" perGroupIn henc rfl⟩

theorem peCommon_roundTrip (mode : UInt32) (hm : mode < 256) :
    ∃ w, encodeWord peCommonLayout #[("mode", mode)] = .ok w ∧
         decodeFieldChecked peCommonLayout w "mode" = .ok mode := by
  have h1 : ¬ mode.toNat ≥ 256 := u32_not_ge_of_lt hm
  have henc : encodeWord peCommonLayout #[("mode", mode)] =
      .ok ((0 : UInt32) ||| (mode <<< 0)) := by
    change (if mode.toNat ≥ 256 then _ else _) = _
    simp only [h1, ↓reduceIte]; rfl
  exact ⟨_, henc, encodeWord_decodeFieldChecked _ _ _ "mode" mode henc rfl⟩

theorem neActShiftEn_roundTrip (enable : UInt32) (he : enable < 2) :
    ∃ w, encodeWord neActShiftEnLayout #[("enable", enable)] = .ok w ∧
         decodeFieldChecked neActShiftEnLayout w "enable" = .ok enable := by
  have h1 : ¬ enable.toNat ≥ 2 := u32_not_ge_of_lt he
  have henc : encodeWord neActShiftEnLayout #[("enable", enable)] =
      .ok ((0 : UInt32) ||| (enable <<< 0)) := by
    change (if enable.toNat ≥ 2 then _ else _) = _
    simp only [h1, ↓reduceIte]; rfl
  exact ⟨_, henc, encodeWord_decodeFieldChecked _ _ _ "enable" enable henc rfl⟩

theorem src1Cfg_roundTrip (mode p : UInt32) (hmode : mode < 4) (hp : p < 16) :
    ∃ w, encodeWord src1CfgLayout #[("mode", mode), ("P", p)] = .ok w ∧
         decodeFieldChecked src1CfgLayout w "mode" = .ok mode ∧
         decodeFieldChecked src1CfgLayout w "P" = .ok p := by
  have h1 : ¬ mode.toNat ≥ 4 := u32_not_ge_of_lt hmode
  have h2 : ¬ p.toNat ≥ 16 := u32_not_ge_of_lt hp
  have henc : encodeWord src1CfgLayout #[("mode", mode), ("P", p)] =
      .ok (((0x00500070 : UInt32) ||| (mode <<< 0)) ||| (p <<< 8)) := by
    change (if mode.toNat ≥ 4 then _ else if p.toNat ≥ 16 then _ else _) = _
    simp only [h1, h2, ↓reduceIte]; rfl
  exact ⟨_, henc,
    encodeWord_decodeFieldChecked _ _ _ "mode" mode henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "P" p henc rfl⟩

theorem portCfgMulti_roundTrip (name : String)
    (mode handoffNe handoffPe waitNe4 waitNe5 dmaFlag p waitPe20 waitPe22 : UInt32)
    (hmode : mode < 4) (hhn : handoffNe < 2) (hhp : handoffPe < 2)
    (hwn4 : waitNe4 < 2) (hwn5 : waitNe5 < 2) (hdf : dmaFlag < 2)
    (hp : p < 16) (hwp20 : waitPe20 < 2) (hwp22 : waitPe22 < 2) :
    ∃ w, encodeWord (portCfgMultiLayout name) #[
            ("mode", mode), ("handoffNe", handoffNe), ("handoffPe", handoffPe),
            ("waitNe4", waitNe4), ("waitNe5", waitNe5), ("dmaFlag", dmaFlag),
            ("P", p), ("waitPe20", waitPe20), ("waitPe22", waitPe22)
          ] = .ok w ∧
         decodeFieldChecked (portCfgMultiLayout name) w "mode" = .ok mode ∧
         decodeFieldChecked (portCfgMultiLayout name) w "handoffNe" = .ok handoffNe ∧
         decodeFieldChecked (portCfgMultiLayout name) w "handoffPe" = .ok handoffPe ∧
         decodeFieldChecked (portCfgMultiLayout name) w "waitNe4" = .ok waitNe4 ∧
         decodeFieldChecked (portCfgMultiLayout name) w "waitNe5" = .ok waitNe5 ∧
         decodeFieldChecked (portCfgMultiLayout name) w "dmaFlag" = .ok dmaFlag ∧
         decodeFieldChecked (portCfgMultiLayout name) w "P" = .ok p ∧
         decodeFieldChecked (portCfgMultiLayout name) w "waitPe20" = .ok waitPe20 ∧
         decodeFieldChecked (portCfgMultiLayout name) w "waitPe22" = .ok waitPe22 := by
  have c1 : ¬ 4 ≤ mode.toNat := u32_not_ge_of_lt hmode
  have c2 : ¬ 2 ≤ handoffNe.toNat := u32_not_ge_of_lt hhn
  have c3 : ¬ 2 ≤ handoffPe.toNat := u32_not_ge_of_lt hhp
  have c4 : ¬ 2 ≤ waitNe4.toNat := u32_not_ge_of_lt hwn4
  have c5 : ¬ 2 ≤ waitNe5.toNat := u32_not_ge_of_lt hwn5
  have c6 : ¬ 2 ≤ dmaFlag.toNat := u32_not_ge_of_lt hdf
  have c7 : ¬ 16 ≤ p.toNat := u32_not_ge_of_lt hp
  have c8 : ¬ 2 ≤ waitPe20.toNat := u32_not_ge_of_lt hwp20
  have c9 : ¬ 2 ≤ waitPe22.toNat := u32_not_ge_of_lt hwp22
  have hlay : validateWordLayout (portCfgMultiLayout name) = .ok 0x00500f7f := by
    simp [validateWordLayout, portCfgMultiLayout, validateWordLayoutFields, BitField.mask, BitField.maskNat]
    rfl
  have hval : validateEncodeValues name (portCfgMultiLayout name).fields.toList
      [("mode", mode), ("handoffNe", handoffNe), ("handoffPe", handoffPe),
       ("waitNe4", waitNe4), ("waitNe5", waitNe5), ("dmaFlag", dmaFlag),
       ("P", p), ("waitPe20", waitPe20), ("waitPe22", waitPe22)] [] = .ok () := by
    simp [portCfgMultiLayout, validateEncodeValues]
  have henc : encodeWord (portCfgMultiLayout name) #[
      ("mode", mode), ("handoffNe", handoffNe), ("handoffPe", handoffPe),
      ("waitNe4", waitNe4), ("waitNe5", waitNe5), ("dmaFlag", dmaFlag),
      ("P", p), ("waitPe20", waitPe20), ("waitPe22", waitPe22)
    ] = .ok ((((((((((0 : UInt32) ||| (mode <<< 0)) ||| (handoffNe <<< 2)) ||| (handoffPe <<< 3)) |||
      (waitNe4 <<< 4)) ||| (waitNe5 <<< 5)) ||| (dmaFlag <<< 6)) ||| (p <<< 8)) |||
      (waitPe20 <<< 20)) ||| (waitPe22 <<< 22)) := by
    unfold encodeWord
    rw [hlay]; simp only [bind, Except.bind]
    have hval' : validateEncodeValues (portCfgMultiLayout name).name (portCfgMultiLayout name).fields.toList
        #[("mode", mode), ("handoffNe", handoffNe), ("handoffPe", handoffPe),
          ("waitNe4", waitNe4), ("waitNe5", waitNe5), ("dmaFlag", dmaFlag),
          ("P", p), ("waitPe20", waitPe20), ("waitPe22", waitPe22)].toList [] = .ok () := hval
    rw [hval']
    simp [portCfgMultiLayout, encodeWordFields, List.find?, c1, c2, c3, c4, c5, c6, c7, c8, c9]
  exact ⟨_, henc,
    encodeWord_decodeFieldChecked _ _ _ "mode" mode henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "handoffNe" handoffNe henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "handoffPe" handoffPe henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "waitNe4" waitNe4 henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "waitNe5" waitNe5 henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "dmaFlag" dmaFlag henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "P" p henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "waitPe20" waitPe20 henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "waitPe22" waitPe22 henc rfl⟩

theorem resCfgMulti_roundTrip
    (mode direct waitNe4 waitNe5 dmaFlag p waitPe20 waitPe22 : UInt32)
    (hmode : mode < 4) (hdir : direct < 2) (hwn4 : waitNe4 < 2) (hwn5 : waitNe5 < 2)
    (hdf : dmaFlag < 2) (hp : p < 16) (hwp20 : waitPe20 < 2) (hwp22 : waitPe22 < 2) :
    ∃ w, encodeWord resCfgMultiLayout #[
            ("mode", mode), ("direct", direct), ("waitNe4", waitNe4), ("waitNe5", waitNe5),
            ("dmaFlag", dmaFlag), ("P", p), ("waitPe20", waitPe20), ("waitPe22", waitPe22)
          ] = .ok w ∧
         decodeFieldChecked resCfgMultiLayout w "mode" = .ok mode ∧
         decodeFieldChecked resCfgMultiLayout w "direct" = .ok direct ∧
         decodeFieldChecked resCfgMultiLayout w "waitNe4" = .ok waitNe4 ∧
         decodeFieldChecked resCfgMultiLayout w "waitNe5" = .ok waitNe5 ∧
         decodeFieldChecked resCfgMultiLayout w "dmaFlag" = .ok dmaFlag ∧
         decodeFieldChecked resCfgMultiLayout w "P" = .ok p ∧
         decodeFieldChecked resCfgMultiLayout w "waitPe20" = .ok waitPe20 ∧
         decodeFieldChecked resCfgMultiLayout w "waitPe22" = .ok waitPe22 := by
  have c1 : ¬ mode.toNat ≥ 4 := u32_not_ge_of_lt hmode
  have c2 : ¬ direct.toNat ≥ 2 := u32_not_ge_of_lt hdir
  have c3 : ¬ waitNe4.toNat ≥ 2 := u32_not_ge_of_lt hwn4
  have c4 : ¬ waitNe5.toNat ≥ 2 := u32_not_ge_of_lt hwn5
  have c5 : ¬ dmaFlag.toNat ≥ 2 := u32_not_ge_of_lt hdf
  have c6 : ¬ p.toNat ≥ 16 := u32_not_ge_of_lt hp
  have c7 : ¬ waitPe20.toNat ≥ 2 := u32_not_ge_of_lt hwp20
  have c8 : ¬ waitPe22.toNat ≥ 2 := u32_not_ge_of_lt hwp22
  have henc : encodeWord resCfgMultiLayout #[
      ("mode", mode), ("direct", direct), ("waitNe4", waitNe4), ("waitNe5", waitNe5),
      ("dmaFlag", dmaFlag), ("P", p), ("waitPe20", waitPe20), ("waitPe22", waitPe22)
    ] = .ok (((((((((0 : UInt32) ||| (mode <<< 0)) ||| (direct <<< 3)) ||| (waitNe4 <<< 4)) |||
      (waitNe5 <<< 5)) ||| (dmaFlag <<< 6)) ||| (p <<< 8)) |||
      (waitPe20 <<< 20)) ||| (waitPe22 <<< 22)) := by
    change (if mode.toNat ≥ 4 then _ else if direct.toNat ≥ 2 then _ else
            if waitNe4.toNat ≥ 2 then _ else if waitNe5.toNat ≥ 2 then _ else
            if dmaFlag.toNat ≥ 2 then _ else if p.toNat ≥ 16 then _ else
            if waitPe20.toNat ≥ 2 then _ else if waitPe22.toNat ≥ 2 then _ else _) = _
    simp only [c1, c2, c3, c4, c5, c6, c7, c8, ↓reduceIte]; rfl
  exact ⟨_, henc,
    encodeWord_decodeFieldChecked _ _ _ "mode" mode henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "direct" direct henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "waitNe4" waitNe4 henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "waitNe5" waitNe5 henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "dmaFlag" dmaFlag henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "P" p henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "waitPe20" waitPe20 henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "waitPe22" waitPe22 henc rfl⟩

theorem scalarBias_roundTrip (val : UInt32) (hv : val < 65536) :
    ∃ w, encodeWord scalarBiasLayout #[("val", val)] = .ok w ∧
         decodeFieldChecked scalarBiasLayout w "val" = .ok val :=
  dim16_roundTrip "scalarBias" val hv

theorem neScale_roundTrip (val : UInt32) (hv : val < 65536) :
    ∃ w, encodeWord neScaleLayout #[("val", val)] = .ok w ∧
         decodeFieldChecked neScaleLayout w "val" = .ok val :=
  dim16_roundTrip "neScale" val hv

theorem src1Dep_roundTrip (code task : UInt32) (hc : code < 256) (ht : task < 256) :
    ∃ w, encodeWord src1DepLayout #[("code", code), ("task", task)] = .ok w ∧
         decodeFieldChecked src1DepLayout w "code" = .ok code ∧
         decodeFieldChecked src1DepLayout w "task" = .ok task := by
  have h1 : ¬ code.toNat ≥ 256 := u32_not_ge_of_lt hc
  have h2 : ¬ task.toNat ≥ 256 := u32_not_ge_of_lt ht
  have henc : encodeWord src1DepLayout #[("code", code), ("task", task)] =
      .ok (((0 : UInt32) ||| (code <<< 0)) ||| (task <<< 16)) := by
    change (if code.toNat ≥ 256 then _ else if task.toNat ≥ 256 then _ else _) = _
    simp only [h1, h2, ↓reduceIte]; rfl
  exact ⟨_, henc,
    encodeWord_decodeFieldChecked _ _ _ "code" code henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "task" task henc rfl⟩

theorem dmaFmt_roundTrip (name : String) (fmt p : UInt32)
    (hf : fmt < 16777216) (hp : p < 256) :
    ∃ w, encodeWord (dmaFmtLayout name) #[("format", fmt), ("P", p)] = .ok w ∧
         decodeFieldChecked (dmaFmtLayout name) w "format" = .ok fmt ∧
         decodeFieldChecked (dmaFmtLayout name) w "P" = .ok p := by
  have c1 : ¬ 16777216 ≤ fmt.toNat := u32_not_ge_of_lt hf
  have c2 : ¬ 256 ≤ p.toNat := u32_not_ge_of_lt hp
  have hlay : validateWordLayout (dmaFmtLayout name) = .ok 0xffffffff := by
    simp [validateWordLayout, dmaFmtLayout, validateWordLayoutFields, BitField.mask, BitField.maskNat]
    have h0 : ((4278190080 : UInt32) &&& (16777215 : UInt32)) = 0 := by decide
    simp [h0]; rfl
  have hval : validateEncodeValues name (dmaFmtLayout name).fields.toList
      [("format", fmt), ("P", p)] [] = .ok () := by
    simp [dmaFmtLayout, validateEncodeValues]
  have henc : encodeWord (dmaFmtLayout name) #[("format", fmt), ("P", p)] =
      .ok (((0 : UInt32) ||| (fmt <<< 0)) ||| (p <<< 24)) := by
    unfold encodeWord
    rw [hlay]; simp only [bind, Except.bind]
    have hval' : validateEncodeValues (dmaFmtLayout name).name (dmaFmtLayout name).fields.toList
        #[("format", fmt), ("P", p)].toList [] = .ok () := hval
    rw [hval']
    simp [dmaFmtLayout, encodeWordFields, List.find?, c1, c2]
  exact ⟨_, henc,
    encodeWord_decodeFieldChecked _ _ _ "format" fmt henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "P" p henc rfl⟩

theorem resDep_roundTrip (code task direct : UInt32)
    (hc : code < 256) (ht : task < 256) (hd : direct < 2) :
    ∃ w, encodeWord resDepLayout #[("code", code), ("task", task), ("direct", direct)] = .ok w ∧
         decodeFieldChecked resDepLayout w "code" = .ok code ∧
         decodeFieldChecked resDepLayout w "task" = .ok task ∧
         decodeFieldChecked resDepLayout w "direct" = .ok direct := by
  have h1 : ¬ code.toNat ≥ 256 := u32_not_ge_of_lt hc
  have h2 : ¬ task.toNat ≥ 256 := u32_not_ge_of_lt ht
  have h3 : ¬ direct.toNat ≥ 2 := u32_not_ge_of_lt hd
  have henc : encodeWord resDepLayout #[("code", code), ("task", task), ("direct", direct)] =
      .ok ((((0 : UInt32) ||| (code <<< 0)) ||| (task <<< 16)) ||| (direct <<< 24)) := by
    change (if code.toNat ≥ 256 then _ else if task.toNat ≥ 256 then _ else if direct.toNat ≥ 2 then _ else _) = _
    simp only [h1, h2, h3, ↓reduceIte]; rfl
  exact ⟨_, henc,
    encodeWord_decodeFieldChecked _ _ _ "code" code henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "task" task henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "direct" direct henc rfl⟩

theorem chunkSlot_roundTrip (en on20 task : UInt32)
    (he : en < 2) (ho : on20 < 2) (ht : task < 256) :
    ∃ w, encodeWord chunkSlotLayout #[("enable", en), ("on20", on20), ("task", task)] = .ok w ∧
         decodeFieldChecked chunkSlotLayout w "enable" = .ok en ∧
         decodeFieldChecked chunkSlotLayout w "on20" = .ok on20 ∧
         decodeFieldChecked chunkSlotLayout w "task" = .ok task := by
  have h1 : ¬ en.toNat ≥ 2 := u32_not_ge_of_lt he
  have h2 : ¬ on20.toNat ≥ 2 := u32_not_ge_of_lt ho
  have h3 : ¬ task.toNat ≥ 256 := u32_not_ge_of_lt ht
  have henc : encodeWord chunkSlotLayout #[("enable", en), ("on20", on20), ("task", task)] =
      .ok ((((0 : UInt32) ||| (en <<< 0)) ||| (on20 <<< 5)) ||| (task <<< 16)) := by
    change (if en.toNat ≥ 2 then _ else if on20.toNat ≥ 2 then _ else if task.toNat ≥ 256 then _ else _) = _
    simp only [h1, h2, h3, ↓reduceIte]; rfl
  exact ⟨_, henc,
    encodeWord_decodeFieldChecked _ _ _ "enable" en henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "on20" on20 henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "task" task henc rfl⟩

theorem out2_roundTrip (form task : UInt32) (hf : form < 65536) (ht : task < 256) :
    ∃ w, encodeWord out2Layout #[("form", form), ("task", task)] = .ok w ∧
         decodeFieldChecked out2Layout w "form" = .ok form ∧
         decodeFieldChecked out2Layout w "task" = .ok task := by
  have h1 : ¬ form.toNat ≥ 65536 := u32_not_ge_of_lt hf
  have h2 : ¬ task.toNat ≥ 256 := u32_not_ge_of_lt ht
  have henc : encodeWord out2Layout #[("form", form), ("task", task)] =
      .ok (((0 : UInt32) ||| (form <<< 0)) ||| (task <<< 16)) := by
    change (if form.toNat ≥ 65536 then _ else if task.toNat ≥ 256 then _ else _) = _
    simp only [h1, h2, ↓reduceIte]; rfl
  exact ⟨_, henc,
    encodeWord_decodeFieldChecked _ _ _ "form" form henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "task" task henc rfl⟩

theorem neCfg_roundTrip (target : Target) (sparse : UInt32) (hs : sparse < 2) :
    ∃ w, encodeWord (neCfgLayout target) #[("sparse", sparse)] = .ok w ∧
         decodeFieldChecked (neCfgLayout target) w "sparse" = .ok sparse := by
  have h1 : ¬ sparse.toNat ≥ 2 := u32_not_ge_of_lt hs
  cases target with
  | h16 =>
    have henc : encodeWord (neCfgLayout .h16) #[("sparse", sparse)] =
        .ok ((neCfgValue .h16) ||| (sparse <<< 8)) := by
      change (if sparse.toNat ≥ 2 then _ else _) = _
      simp only [h1, ↓reduceIte]; rfl
    exact ⟨_, henc, encodeWord_decodeFieldChecked _ _ _ "sparse" sparse henc rfl⟩
  | h17 =>
    have henc : encodeWord (neCfgLayout .h17) #[("sparse", sparse)] =
        .ok ((neCfgValue .h17) ||| (sparse <<< 8)) := by
      change (if sparse.toNat ≥ 2 then _ else _) = _
      simp only [h1, ↓reduceIte]; rfl
    exact ⟨_, henc, encodeWord_decodeFieldChecked _ _ _ "sparse" sparse henc rfl⟩

end Vane.Proofs
