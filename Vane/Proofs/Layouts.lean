module

public import Vane.Pe
public import Vane.Matmul
import all Vane.Pe
import all Vane.View
import Vane.Proofs.WordLayout

public section

namespace Vane.Proofs

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Tiling
open Vane.Pe
open Vane.Verify
open Vane.View
open Vane.Matmul

-- ============================================================================
-- 7. Milestone 4: Multi-task WordLayout round-trips & [DL] / header invariants
-- ============================================================================

theorem taskHeader2_roundTrip (firstFlags lastFlag : UInt32)
    (hff : firstFlags < 256) (hlf : lastFlag < 2) :
    ∃ w, encodeWord taskHeader2Layout #[("firstFlags", firstFlags), ("lastFlag", lastFlag)] = .ok w ∧
         decodeFieldChecked taskHeader2Layout w "firstFlags" = .ok firstFlags ∧
         decodeFieldChecked taskHeader2Layout w "lastFlag" = .ok lastFlag :=
  encodeWord_roundTrip_of_bounds taskHeader2Layout _ taskHeader2Layout_valid rfl
    ⟨u32_toNat_lt hff, u32_toNat_lt hlf⟩

theorem taskHeader8Multi_roundTrip (active isLast ene : UInt32)
    (ha : active < 2) (hl : isLast < 2) (he : ene < 8) :
    ∃ w, encodeWord taskHeader8MultiLayout #[("active", active), ("isLast", isLast), ("ene", ene)] = .ok w ∧
         decodeFieldChecked taskHeader8MultiLayout w "active" = .ok active ∧
         decodeFieldChecked taskHeader8MultiLayout w "isLast" = .ok isLast ∧
         decodeFieldChecked taskHeader8MultiLayout w "ene" = .ok ene :=
  encodeWord_roundTrip_of_bounds taskHeader8MultiLayout _ taskHeader8MultiLayout_valid rfl
    ⟨u32_toNat_lt ha, u32_toNat_lt hl, u32_toNat_lt he⟩

private theorem u32_bit_eq {u : UInt32} {i : Nat} (hi : i < 32) (b : Bool)
    (h : u.toNat.testBit i = b) : u.toBitVec[i] = b :=
  (BitVec.getElem_eq_testBit_toNat u.toBitVec i hi).trans h

private theorem u32_one_shl_bit (s i : Nat) (hs : s < 32) (hi : i < 32) (b : Bool)
    (h : (((1 <<< s) % 4294967296).testBit i) = b) :
    ((1 : UInt32) <<< s.toUInt32).toBitVec[i] = b := by
  refine u32_bit_eq hi b ?_
  have hs32 : s.toUInt32.toNat = s := Nat.mod_eq_of_lt (Nat.lt_trans hs Nat.lt_two_pow_self)
  rw [UInt32.toNat_shiftLeft, show (1 : UInt32).toNat = 1 from rfl, hs32, Nat.mod_eq_of_lt hs]
  exact h

/-- Any 9-word multi-task `header[8]` encoded with `active = 1` never sets bit 1,
    so `(w &&& 3) ≠ 3` and task-stream decoders always classify it as a 9-word header. -/
theorem taskHeader8Multi_never_10word (isLast ene : UInt32)
    (hl : isLast < 2) (he : ene < 8) :
    ∃ w, encodeWord taskHeader8MultiLayout #[("active", 1), ("isLast", isLast), ("ene", ene)] = .ok w ∧
         (w &&& 3) ≠ 3 := by
  have henc := encodeWord_eq_ok_of_bounds taskHeader8MultiLayout
    #[("active", 1), ("isLast", isLast), ("ene", ene)] taskHeader8MultiLayout_valid rfl
    ⟨Nat.lt_succ_self 1, u32_toNat_lt hl, u32_toNat_lt he⟩
  refine ⟨_, henc, fun heq => ?_⟩
  have hbit := congrArg (fun u : UInt32 => u.toBitVec[1]) heq
  dsimp only [taskHeader8MultiLayout, encodeWordRaw] at hbit
  have h1_32 : 1 < 32 := Nat.le_of_ble_eq_true rfl
  simp only [u32_bit_and _ _ 1 h1_32, u32_bit_or _ _ 1 h1_32,
    u32_bit_shiftLeft_of_lt _ 3 1 (Nat.le_of_ble_eq_true rfl) h1_32 (Nat.le_of_ble_eq_true rfl),
    u32_bit_shiftLeft_of_lt _ 16 1 (Nat.le_of_ble_eq_true rfl) h1_32 (Nat.le_of_ble_eq_true rfl)] at hbit
  rw [u32_bit_eq (u := 0) h1_32 false rfl, u32_one_shl_bit 0 1 (Nat.le_of_ble_eq_true rfl) h1_32 false rfl,
    u32_bit_eq (u := 3) h1_32 true rfl] at hbit
  exact Bool.false_ne_true hbit

theorem srcDepMulti_roundTrip (name : String) (code task depDist depKind : UInt32)
    (hc : code < 256) (ht : task < 256) (hd : depDist < 16) (hk : depKind < 4) :
    ∃ w, encodeWord (srcDepMultiLayout name) #[
            ("code", code), ("task", task), ("depDist", depDist), ("depKind", depKind)
          ] = .ok w ∧
         decodeFieldChecked (srcDepMultiLayout name) w "code" = .ok code ∧
         decodeFieldChecked (srcDepMultiLayout name) w "task" = .ok task ∧
         decodeFieldChecked (srcDepMultiLayout name) w "depDist" = .ok depDist ∧
         decodeFieldChecked (srcDepMultiLayout name) w "depKind" = .ok depKind :=
  encodeWord_roundTrip_of_bounds (srcDepMultiLayout name) _ (srcDepMultiLayout_valid name) rfl
    ⟨u32_toNat_lt hc, u32_toNat_lt ht, u32_toNat_lt hd, u32_toNat_lt hk⟩

theorem kernelStageMulti_roundTrip (sparse kernEn isLast kernCfg stage : UInt32)
    (hsp : sparse < 2) (hke : kernEn < 2) (hil : isLast < 2) (hkc : kernCfg < 2) (hst : stage < 256) :
    ∃ w, encodeWord kernelStageMultiLayout #[
            ("sparse", sparse), ("kernEn", kernEn), ("isLast", isLast), ("kernCfg", kernCfg), ("stage", stage)
          ] = .ok w ∧
         decodeFieldChecked kernelStageMultiLayout w "sparse" = .ok sparse ∧
         decodeFieldChecked kernelStageMultiLayout w "kernEn" = .ok kernEn ∧
         decodeFieldChecked kernelStageMultiLayout w "isLast" = .ok isLast ∧
         decodeFieldChecked kernelStageMultiLayout w "kernCfg" = .ok kernCfg ∧
         decodeFieldChecked kernelStageMultiLayout w "stage" = .ok stage :=
  encodeWord_roundTrip_of_bounds kernelStageMultiLayout _ kernelStageMultiLayout_valid rfl
    ⟨u32_toNat_lt hsp, u32_toNat_lt hke, u32_toNat_lt hil, u32_toNat_lt hkc, u32_toNat_lt hst⟩

/-- `[DL]` Direct PE DRAM write line rule: whenever `peIsDirect` authorizes direct mode,
    either the output fits in a single strip (`outW ≤ 2^k`) or each strip spans an exact
    multiple of 64-byte DMA lines (`2^k % 32 = 0` at `P = 1`). -/
theorem peIsDirect_line_rule (target : Target) (outW k : Nat)
    (h : peIsDirect target outW k = true) :
    outW ≤ peStripWidth k ∨ peStripWidth k % 32 = 0 := by
  unfold peIsDirect at h
  by_cases h1 : outW ≤ peStripWidth k
  · exact Or.inl h1
  · by_cases h2 : peStripWidth k % 32 = 0
    · exact Or.inr h2
    · simp only [Nat.not_le.mp h1, decide_true, Bool.true_and, bne_iff_ne, ne_eq, h2, not_false_eq_true, ↓reduceIte] at h
      cases h


-- ============================================================================
-- 15. Milestone 5D: Dynamic MatMul Bitfields, Multi-Head Stride Identity,
--     and Kernel Slot Bounds
-- ============================================================================

theorem taskHeader8ExtLayout_valid : (validateWordLayout taskHeader8ExtLayout).isOk = true := rfl
theorem neMatmulCommonLayout_valid : (validateWordLayout neMatmulCommonLayout).isOk = true := rfl
theorem neMatmulCfgLayout_h16_valid : (validateWordLayout (neMatmulCfgLayout .h16)).isOk = true := rfl
theorem neMatmulCfgLayout_h17_valid : (validateWordLayout (neMatmulCfgLayout .h17)).isOk = true := rfl
theorem kernelStageDynLayout_valid : (validateWordLayout kernelStageDynLayout).isOk = true := rfl
theorem chunkSlotDynLayout_valid : (validateWordLayout chunkSlotDynLayout).isOk = true := rfl

theorem taskHeader8Ext_roundTrip (active hasExtHdr isLast ene : UInt32)
    (ha : active < 2) (hext : hasExtHdr < 2) (hl : isLast < 2) (he : ene < 8) :
    ∃ w, encodeWord taskHeader8ExtLayout #[
            ("active", active), ("hasExtHdr", hasExtHdr), ("isLast", isLast), ("ene", ene)
          ] = .ok w ∧
         decodeFieldChecked taskHeader8ExtLayout w "active" = .ok active ∧
         decodeFieldChecked taskHeader8ExtLayout w "hasExtHdr" = .ok hasExtHdr ∧
         decodeFieldChecked taskHeader8ExtLayout w "isLast" = .ok isLast ∧
         decodeFieldChecked taskHeader8ExtLayout w "ene" = .ok ene :=
  encodeWord_roundTrip_of_bounds taskHeader8ExtLayout _ taskHeader8ExtLayout_valid rfl
    ⟨u32_toNat_lt ha, u32_toNat_lt hext, u32_toNat_lt hl, u32_toNat_lt he⟩

/-- Any extended 10-word task header (`active = 1`, `hasExtHdr = 1`) satisfies `(w &&& 3) = 3`,
    so `encodeTaskStream`, `validateTaskStream`, and `decodeTaskStream` always classify it as 10 words. -/
theorem taskHeader8Ext_is_10word (isLast ene : UInt32)
    (hl : isLast < 2) (he : ene < 8) :
    ∃ w, encodeWord taskHeader8ExtLayout #[
            ("active", 1), ("hasExtHdr", 1), ("isLast", isLast), ("ene", ene)
          ] = .ok w ∧
         (w &&& 3) = 3 := by
  have henc := encodeWord_eq_ok_of_bounds taskHeader8ExtLayout
    #[("active", 1), ("hasExtHdr", 1), ("isLast", isLast), ("ene", ene)]
    taskHeader8ExtLayout_valid rfl ⟨Nat.lt_succ_self 1, Nat.lt_succ_self 1, u32_toNat_lt hl, u32_toNat_lt he⟩
  refine ⟨_, henc, ?_⟩
  apply u32_eq_of_bit_eq; intro i hi
  dsimp only [taskHeader8ExtLayout, encodeWordRaw]
  simp only [u32_bit_and _ _ i hi, u32_bit_or _ _ i hi]
  by_cases hi2 : i < 2
  · rcases i with _ | _ | _
    · simp only [u32_one_shl_bit 0 0 (Nat.le_of_ble_eq_true rfl) hi true rfl,
        u32_bit_eq (u := 3) hi true rfl, Bool.or_true, Bool.true_or, Bool.and_true]
    · simp only [u32_one_shl_bit 1 1 (Nat.le_of_ble_eq_true rfl) hi true rfl,
        u32_bit_eq (u := 3) hi true rfl, Bool.or_true, Bool.true_or, Bool.and_true]
    · exact absurd hi2 (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))
  · rw [u32_bit_eq (u := 3) hi false (testBit_eq_false_of_lt_two_pow (w := 2) (Nat.lt_succ_self 3) (Nat.le_of_not_lt hi2)),
      Bool.and_false]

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
         decodeFieldChecked neMatmulCommonLayout w "dynKern" = .ok dynKern :=
  encodeWord_roundTrip_of_bounds neMatmulCommonLayout _ neMatmulCommonLayout_valid rfl
    ⟨u32_toNat_lt hlo, u32_toNat_lt hsp, u32_toNat_lt hsm,
     u32_toNat_lt hsx, u32_toNat_lt hf, u32_toNat_lt hd⟩

theorem neMatmulCfg_roundTrip (target : Target) (dynKern : UInt32) (hd : dynKern < 2) :
    ∃ w, encodeWord (neMatmulCfgLayout target) #[("dynKern", dynKern)] = .ok w ∧
         decodeFieldChecked (neMatmulCfgLayout target) w "dynKern" = .ok dynKern := by
  cases target with
  | h16 => exact encodeWord_roundTrip_of_bounds _ _ neMatmulCfgLayout_h16_valid rfl (u32_toNat_lt hd)
  | h17 => exact encodeWord_roundTrip_of_bounds _ _ neMatmulCfgLayout_h17_valid rfl (u32_toNat_lt hd)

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
         decodeFieldChecked kernelStageDynLayout w "stage" = .ok stage :=
  encodeWord_roundTrip_of_bounds kernelStageDynLayout _ kernelStageDynLayout_valid rfl
    ⟨u32_toNat_lt hsp, u32_toNat_lt hke, u32_toNat_lt hil,
     u32_toNat_lt hkc, u32_toNat_lt hd, u32_toNat_lt hst⟩

theorem chunkSlotDyn_roundTrip (en on20 prod keepLive task : UInt32)
    (he : en < 2) (ho : on20 < 2) (hp : prod < 2) (hk : keepLive < 2) (ht : task < 256) :
    ∃ w, encodeWord chunkSlotDynLayout #[
            ("enable", en), ("on20", on20), ("produced", prod), ("keepLive", keepLive), ("task", task)
          ] = .ok w ∧
         decodeFieldChecked chunkSlotDynLayout w "enable" = .ok en ∧
         decodeFieldChecked chunkSlotDynLayout w "on20" = .ok on20 ∧
         decodeFieldChecked chunkSlotDynLayout w "produced" = .ok prod ∧
         decodeFieldChecked chunkSlotDynLayout w "keepLive" = .ok keepLive ∧
         decodeFieldChecked chunkSlotDynLayout w "task" = .ok task :=
  encodeWord_roundTrip_of_bounds chunkSlotDynLayout _ chunkSlotDynLayout_valid rfl
    ⟨u32_toNat_lt he, u32_toNat_lt ho, u32_toNat_lt hp, u32_toNat_lt hk, u32_toNat_lt ht⟩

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
  simp only [Shape4D.span, Shape4D.batchStride, Shape4D.planeStride, Shape4D.rowStride,
    Nat.one_mul, Nat.mul_assoc]

/-- Every active dynamic-kernel chunk slot `s < min 16 m` fits inside one per-batch kernel slice
    `[0, m * chunkSize)`. -/
theorem dynKernelSlot_end_le_round (s m chunkSize : Nat) (hs : s < min 16 m) :
    s * chunkSize + chunkSize ≤ m * chunkSize := by
  have hmul := Nat.mul_le_mul_right chunkSize (Nat.lt_of_lt_of_le hs (Nat.min_le_right 16 m))
  rwa [Nat.succ_mul] at hmul

/-- Every dynamic-kernel chunk slot offset `s * matmulChunkSize k` is 64-byte aligned. -/
theorem dynKernelSlot_aligned (s k : Nat) :
    (s * matmulChunkSize k) % 64 = 0 := by
  unfold matmulChunkSize Program.dmaLineBytes
  rw [Nat.mul_mod, alignUp_dvd_64 (2 * k), Nat.mul_zero, Nat.zero_mod]

/-- The dynamic kernel round stride `(if m > 1 then m else b) * chunkSize` never exceeds
    the total runtime kernel span `b * m * chunkSize`. -/
theorem dynKernelRound_le_total (b m chunkSize : Nat) (hb : 1 ≤ b) (hm : 1 ≤ m) :
    (if m > 1 then m else b) * chunkSize ≤ b * m * chunkSize := by
  apply Nat.mul_le_mul_right
  by_cases h : m > 1
  · rw [ite_eq_left h]; have h' := Nat.mul_le_mul_right m hb; rwa [Nat.one_mul] at h'
  · rw [ite_eq_right h]; have h' := Nat.mul_le_mul_left b hm; rwa [Nat.mul_one] at h'

/-- Every batch slice `h < b` of size `m * chunkSize` fits inside the total kernel span `b * m * chunkSize`. -/
theorem dynKernelBatch_end_le_total (h b m chunkSize : Nat) (hh : h < b) :
    h * (m * chunkSize) + m * chunkSize ≤ b * (m * chunkSize) := by
  have hmul := Nat.mul_le_mul_right (m * chunkSize) hh
  rwa [Nat.succ_mul] at hmul

/-- Row-slicing `M` into chunks of at most 16 rows produces valid slice bounds
    `1 ≤ Mi ≤ 16` and `m0 + Mi ≤ M` for every slice index `si < ceilDiv M 16`. -/
theorem matmulRowSlice_partition_bounds (m si : Nat) (hsi : si < ceilDiv m 16) :
    let m0 := si * 16
    let mi := min 16 (m - m0)
    1 ≤ mi ∧ mi ≤ 16 ∧ m0 + mi ≤ m := by
  dsimp only
  simp only [ceilDiv, show ((16 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hsi
  have hmul : si * 16 + 16 ≤ m + 15 := by
    rw [← Nat.succ_mul]
    exact Nat.le_trans (Nat.mul_le_mul_right 16 hsi) (Nat.div_mul_le_self (m + 15) 16)
  have hlt : si * 16 < m :=
    Nat.lt_of_add_lt_add_right (Nat.lt_of_lt_of_le (Nat.lt_succ_self (si * 16 + 15)) hmul)
  exact ⟨Nat.le_min.mpr ⟨Nat.zero_lt_succ 15, Nat.sub_pos_of_lt hlt⟩,
    Nat.min_le_left _ _,
    Nat.le_trans (Nat.add_le_add_left (Nat.min_le_right 16 _) _) (Nat.le_of_eq (Nat.add_sub_of_le (Nat.le_of_lt hlt)))⟩

/-- Every per-batch interval `[bIdx * (totalM * row) + m0 * row, bIdx * (totalM * row) + (m0 + mi) * row)`
    of a row slice `(m0, mi)` with `m0 + mi ≤ totalM` lies within `[0, b * (totalM * row))`. -/
theorem matmulRowSlice_end_le_total (bIdx b m0 mi totalM row : Nat)
    (hb : bIdx < b) (hslice : m0 + mi ≤ totalM) :
    bIdx * (totalM * row) + m0 * row + mi * row ≤ b * (totalM * row) := by
  have h1 : m0 * row + mi * row ≤ totalM * row := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right row hslice
  exact Nat.le_trans (Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left h1 _)
    (dynKernelBatch_end_le_total bIdx b totalM row hb)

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
  rcases Nat.lt_trichotomy ba bb with hlt | rfl | hgt
  · exact Or.inl (Nat.le_trans (matmulRowSlice_end_le_total ba bb m0a ma totalM row hlt
      (Nat.le_trans hab (Nat.le_trans (Nat.le_add_right m0b mb) hb))) (Nat.le_add_right _ _))
  · exact Or.inl (Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left (Nat.add_mul .. ▸ Nat.mul_le_mul_right row hab) _)
  · exact Or.inr (Nat.le_trans (matmulRowSlice_end_le_total bb ba m0b mb totalM row hgt hb) (Nat.le_add_right _ _))


-- ============================================================================
-- 18. Production WordLayout Completeness (remaining 16/37 layouts -> 100% coverage)
-- ============================================================================

theorem dim16_roundTrip (name : String) (val : UInt32) (hv : val < 65536) :
    ∃ w, encodeWord (dim16Layout name) #[("val", val)] = .ok w ∧
         decodeFieldChecked (dim16Layout name) w "val" = .ok val :=
  encodeWord_roundTrip_of_bounds (dim16Layout name) _ (dim16Layout_valid name) rfl (u32_toNat_lt hv)

theorem u32_roundTrip (name : String) (val : UInt32) :
    ∃ w, encodeWord (u32Layout name) #[("val", val)] = .ok w ∧
         decodeFieldChecked (u32Layout name) w "val" = .ok val :=
  encodeWord_roundTrip_of_bounds (u32Layout name) _ (u32Layout_valid name) rfl val.toNat_lt

theorem dwGroups_roundTrip (perGroupIn : UInt32) (h : perGroupIn < 65536) :
    ∃ w, encodeWord dwGroupsLayout #[("perGroupIn", perGroupIn)] = .ok w ∧
         decodeFieldChecked dwGroupsLayout w "perGroupIn" = .ok perGroupIn :=
  encodeWord_roundTrip_of_bounds dwGroupsLayout _ dwGroupsLayout_valid rfl (u32_toNat_lt h)

theorem peCommon_roundTrip (mode : UInt32) (hm : mode < 256) :
    ∃ w, encodeWord peCommonLayout #[("mode", mode)] = .ok w ∧
         decodeFieldChecked peCommonLayout w "mode" = .ok mode :=
  encodeWord_roundTrip_of_bounds peCommonLayout _ peCommonLayout_valid rfl (u32_toNat_lt hm)

theorem neActShiftEn_roundTrip (enable : UInt32) (he : enable < 2) :
    ∃ w, encodeWord neActShiftEnLayout #[("enable", enable)] = .ok w ∧
         decodeFieldChecked neActShiftEnLayout w "enable" = .ok enable :=
  encodeWord_roundTrip_of_bounds neActShiftEnLayout _ neActShiftEnLayout_valid rfl (u32_toNat_lt he)

theorem src1Cfg_roundTrip (mode p : UInt32) (hmode : mode < 4) (hp : p < 16) :
    ∃ w, encodeWord src1CfgLayout #[("mode", mode), ("P", p)] = .ok w ∧
         decodeFieldChecked src1CfgLayout w "mode" = .ok mode ∧
         decodeFieldChecked src1CfgLayout w "P" = .ok p :=
  encodeWord_roundTrip_of_bounds src1CfgLayout _ src1CfgLayout_valid rfl
    ⟨u32_toNat_lt hmode, u32_toNat_lt hp⟩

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
         decodeFieldChecked (portCfgMultiLayout name) w "waitPe22" = .ok waitPe22 :=
  encodeWord_roundTrip_of_bounds (portCfgMultiLayout name) _ (portCfgMultiLayout_valid name) rfl
    ⟨u32_toNat_lt hmode, u32_toNat_lt hhn, u32_toNat_lt hhp, u32_toNat_lt hwn4,
     u32_toNat_lt hwn5, u32_toNat_lt hdf, u32_toNat_lt hp, u32_toNat_lt hwp20,
     u32_toNat_lt hwp22⟩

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
         decodeFieldChecked resCfgMultiLayout w "waitPe22" = .ok waitPe22 :=
  encodeWord_roundTrip_of_bounds resCfgMultiLayout _ resCfgMultiLayout_valid rfl
    ⟨u32_toNat_lt hmode, u32_toNat_lt hdir, u32_toNat_lt hwn4, u32_toNat_lt hwn5,
     u32_toNat_lt hdf, u32_toNat_lt hp, u32_toNat_lt hwp20, u32_toNat_lt hwp22⟩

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
         decodeFieldChecked src1DepLayout w "task" = .ok task :=
  encodeWord_roundTrip_of_bounds src1DepLayout _ src1DepLayout_valid rfl
    ⟨u32_toNat_lt hc, u32_toNat_lt ht⟩

theorem dmaFmt_roundTrip (name : String) (fmt p : UInt32)
    (hf : fmt < 16777216) (hp : p < 256) :
    ∃ w, encodeWord (dmaFmtLayout name) #[("format", fmt), ("P", p)] = .ok w ∧
         decodeFieldChecked (dmaFmtLayout name) w "format" = .ok fmt ∧
         decodeFieldChecked (dmaFmtLayout name) w "P" = .ok p :=
  encodeWord_roundTrip_of_bounds (dmaFmtLayout name) _ (dmaFmtLayout_valid name) rfl
    ⟨u32_toNat_lt hf, u32_toNat_lt hp⟩

theorem resDep_roundTrip (code task direct : UInt32)
    (hc : code < 256) (ht : task < 256) (hd : direct < 2) :
    ∃ w, encodeWord resDepLayout #[("code", code), ("task", task), ("direct", direct)] = .ok w ∧
         decodeFieldChecked resDepLayout w "code" = .ok code ∧
         decodeFieldChecked resDepLayout w "task" = .ok task ∧
         decodeFieldChecked resDepLayout w "direct" = .ok direct :=
  encodeWord_roundTrip_of_bounds resDepLayout _ resDepLayout_valid rfl
    ⟨u32_toNat_lt hc, u32_toNat_lt ht, u32_toNat_lt hd⟩

theorem chunkSlot_roundTrip (en on20 task : UInt32)
    (he : en < 2) (ho : on20 < 2) (ht : task < 256) :
    ∃ w, encodeWord chunkSlotLayout #[("enable", en), ("on20", on20), ("task", task)] = .ok w ∧
         decodeFieldChecked chunkSlotLayout w "enable" = .ok en ∧
         decodeFieldChecked chunkSlotLayout w "on20" = .ok on20 ∧
         decodeFieldChecked chunkSlotLayout w "task" = .ok task :=
  encodeWord_roundTrip_of_bounds chunkSlotLayout _ chunkSlotLayout_valid rfl
    ⟨u32_toNat_lt he, u32_toNat_lt ho, u32_toNat_lt ht⟩

theorem out2_roundTrip (form task : UInt32) (hf : form < 65536) (ht : task < 256) :
    ∃ w, encodeWord out2Layout #[("form", form), ("task", task)] = .ok w ∧
         decodeFieldChecked out2Layout w "form" = .ok form ∧
         decodeFieldChecked out2Layout w "task" = .ok task :=
  encodeWord_roundTrip_of_bounds out2Layout _ out2Layout_valid rfl
    ⟨u32_toNat_lt hf, u32_toNat_lt ht⟩

theorem neCfg_roundTrip (target : Target) (sparse : UInt32) (hs : sparse < 2) :
    ∃ w, encodeWord (neCfgLayout target) #[("sparse", sparse)] = .ok w ∧
         decodeFieldChecked (neCfgLayout target) w "sparse" = .ok sparse := by
  cases target with
  | h16 => exact encodeWord_roundTrip_of_bounds _ _ neCfgLayout_h16_valid rfl (u32_toNat_lt hs)
  | h17 => exact encodeWord_roundTrip_of_bounds _ _ neCfgLayout_h17_valid rfl (u32_toNat_lt hs)

end Vane.Proofs
