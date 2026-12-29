module

public import Vane.Quant
public import Vane.Spec.Machine
import Vane.Proofs.Binary
import Vane.Proofs.WordLayout

public section

namespace Vane.Proofs

open Vane.Binary
open Vane.Register
open Vane.Quant

-- ============================================================================
-- 22. Native NE Weight Quantization Proofs
-- ============================================================================

-- 22.1 Quantized register WordLayout validity & encodeWord/decodeFieldChecked round-trips

theorem neCfgQuantLayout_valid : (validateWordLayout neCfgQuantLayout).isOk = true := rfl
theorem neOpQuantLayout_valid : (validateWordLayout neOpQuantLayout).isOk = true := rfl
theorem neScaleExtLayout_valid : (validateWordLayout neScaleExtLayout).isOk = true := rfl
theorem scalarBiasExtLayout_valid : (validateWordLayout scalarBiasExtLayout).isOk = true := rfl

theorem neCfgQuant_roundTrip (wKind wWidth sparse dynKern hasZP h17Flag : UInt32)
    (hk : wKind < 16) (hw : wWidth < 16) (hs : sparse < 2)
    (hd : dynKern < 2) (hz : hasZP < 2) (hh : h17Flag < 2) :
    ∃ w, encodeWord neCfgQuantLayout #[
            ("wKind", wKind), ("wWidth", wWidth), ("sparse", sparse),
            ("dynKern", dynKern), ("hasZP", hasZP), ("h17Flag", h17Flag)
          ] = .ok w ∧
         decodeFieldChecked neCfgQuantLayout w "wKind" = .ok wKind ∧
         decodeFieldChecked neCfgQuantLayout w "wWidth" = .ok wWidth ∧
         decodeFieldChecked neCfgQuantLayout w "sparse" = .ok sparse ∧
         decodeFieldChecked neCfgQuantLayout w "dynKern" = .ok dynKern ∧
         decodeFieldChecked neCfgQuantLayout w "hasZP" = .ok hasZP ∧
         decodeFieldChecked neCfgQuantLayout w "h17Flag" = .ok h17Flag :=
  encodeWord_roundTrip_of_bounds neCfgQuantLayout _ neCfgQuantLayout_valid rfl
    ⟨u32_toNat_lt hk, u32_toNat_lt hw, u32_toNat_lt hs,
     u32_toNat_lt hd, u32_toNat_lt hz, u32_toNat_lt hh⟩

theorem neOpQuant_roundTrip (biasInKernel unscaled perLaneScale relu lut edgePad base20 : UInt32)
    (hb : biasInKernel < 2) (hu : unscaled < 16) (hp : perLaneScale < 2)
    (hr : relu < 2) (hl : lut < 2) (he : edgePad < 2) (h20 : base20 < 2) :
    ∃ w, encodeWord neOpQuantLayout #[
            ("biasInKernel", biasInKernel), ("unscaled", unscaled), ("perLaneScale", perLaneScale),
            ("relu", relu), ("lut", lut), ("edgePad", edgePad), ("base20", base20)
          ] = .ok w ∧
         decodeFieldChecked neOpQuantLayout w "biasInKernel" = .ok biasInKernel ∧
         decodeFieldChecked neOpQuantLayout w "unscaled" = .ok unscaled ∧
         decodeFieldChecked neOpQuantLayout w "perLaneScale" = .ok perLaneScale ∧
         decodeFieldChecked neOpQuantLayout w "relu" = .ok relu ∧
         decodeFieldChecked neOpQuantLayout w "lut" = .ok lut ∧
         decodeFieldChecked neOpQuantLayout w "edgePad" = .ok edgePad ∧
         decodeFieldChecked neOpQuantLayout w "base20" = .ok base20 :=
  encodeWord_roundTrip_of_bounds neOpQuantLayout _ neOpQuantLayout_valid rfl
    ⟨u32_toNat_lt hb, u32_toNat_lt hu, u32_toNat_lt hp, u32_toNat_lt hr,
     u32_toNat_lt hl, u32_toNat_lt he, u32_toNat_lt h20⟩

theorem neScaleExt_roundTrip (val pexp : UInt32)
    (hv : val < 65536) (hp : pexp < 65536) :
    ∃ w, encodeWord neScaleExtLayout #[("val", val), ("pexp", pexp)] = .ok w ∧
         decodeFieldChecked neScaleExtLayout w "val" = .ok val ∧
         decodeFieldChecked neScaleExtLayout w "pexp" = .ok pexp :=
  encodeWord_roundTrip_of_bounds neScaleExtLayout _ neScaleExtLayout_valid rfl
    ⟨u32_toNat_lt hv, u32_toNat_lt hp⟩

theorem scalarBiasExt_roundTrip (val biasShift : UInt32)
    (hv : val < 65536) (hs : biasShift < 65536) :
    ∃ w, encodeWord scalarBiasExtLayout #[("val", val), ("biasShift", biasShift)] = .ok w ∧
         decodeFieldChecked scalarBiasExtLayout w "val" = .ok val ∧
         decodeFieldChecked scalarBiasExtLayout w "biasShift" = .ok biasShift :=
  encodeWord_roundTrip_of_bounds scalarBiasExtLayout _ scalarBiasExtLayout_valid rfl
    ⟨u32_toNat_lt hv, u32_toNat_lt hs⟩

/-- `neCommon` bit 27 (`wide3x3`) helper clears bit 27 whenever `wide3x3` is false
    (H16, 1x1, linear, stride-2, depthwise, or `maxBlockSlots > 32768*rep`),
    `hasZP` is true, or `wKind` is unsigned (`uint8`/`uint4`). -/
theorem neCommonQuantBit27_cleared_when_illegal (wide3x3 hasZP : Bool) (wKind : UInt32)
    (h : wide3x3 = false ∨ hasZP = true ∨ wKind = wKindUint8 ∨ wKind = wKindUint4) :
    neCommonQuantBit27 wide3x3 hasZP wKind = 0 := by
  unfold neCommonQuantBit27 isUnsignedWeightKind
  rcases h with rfl | rfl | rfl | rfl
  · rfl
  · cases wide3x3 <;> rfl
  · cases wide3x3 <;> cases hasZP <;> rfl
  · cases wide3x3 <;> cases hasZP <;> rfl

/-- `neCommon` bit 27 (`wide3x3`) is set to `1` iff `wide3x3 = true`, `hasZP = false`,
    and `wKind` is not unsigned. -/
theorem neCommonQuantBit27_eq_one_iff (wide3x3 hasZP : Bool) (wKind : UInt32) :
    neCommonQuantBit27 wide3x3 hasZP wKind = 1 ↔
      wide3x3 = true ∧ hasZP = false ∧ isUnsignedWeightKind wKind = false := by
  unfold neCommonQuantBit27
  cases wide3x3 <;> cases hasZP <;> cases isUnsignedWeightKind wKind <;>
    first
    | exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl⟩
    | exact ⟨(fun h => by cases h), fun h => by first | (cases h.1; done) | (cases h.2.1; done) | (cases h.2.2; done)⟩

-- 22.2 Canonical int4 / uint4 decode table theorems

theorem int4Table_size : int4Table.size = 16 := rfl
theorem uint4Table_size : uint4Table.size = 16 := rfl

private theorem fin16_true (f : Fin 16 → Bool) (h : (List.finRange 16).all f = true) (i : Fin 16) :
    f i = true :=
  List.all_eq_true.mp h i (List.mem_finRange i)

private theorem int4Table_toNat_mod16 (i : Fin 16) :
    (int4Table[i.val]'(by rw [int4Table_size]; exact i.isLt)).toNat % 16 = i.val :=
  beq_iff_eq.mp (fin16_true (fun j => (int4Table[j.val]'(int4Table_size.symm ▸ j.isLt)).toNat % 16 == j.val) rfl i)

/-- `int4Table` maps every 4-bit two's-complement nibble `i ∈ 0..15` to its exact signed int8 byte. -/
theorem int4Table_canonical (i : Fin 16) :
    let b := (int4Table[i.val]'(by rw [int4Table_size]; exact i.isLt)).toNat
    (if b ≥ 128 then (b : Int) - 256 else (b : Int)) =
    (if i.val < 8 then (i.val : Int) else (i.val : Int) - 16) :=
  beq_iff_eq.mp (fin16_true (fun j =>
    let b := (int4Table[j.val]'(int4Table_size.symm ▸ j.isLt)).toNat
    (if b ≥ 128 then (b : Int) - 256 else (b : Int)) == (if j.val < 8 then (j.val : Int) else (j.val : Int) - 16)) rfl i)

/-- `int4Table` is injective (bijective onto the 16 signed two's-complement int4 values). -/
theorem int4Table_injective (i j : Fin 16)
    (h : int4Table[i.val]'(by rw [int4Table_size]; exact i.isLt) =
         int4Table[j.val]'(by rw [int4Table_size]; exact j.isLt)) :
    i = j :=
  Fin.ext (by rw [← int4Table_toNat_mod16 i, ← int4Table_toNat_mod16 j, h])

/-- `uint4Table` maps every 4-bit unsigned nibble `i ∈ 0..15` identically to `i`. -/
theorem uint4Table_canonical (i : Fin 16) :
    (uint4Table[i.val]'(by rw [uint4Table_size]; exact i.isLt)).toNat = i.val :=
  beq_iff_eq.mp (fin16_true (fun j => (uint4Table[j.val]'(uint4Table_size.symm ▸ j.isLt)).toNat == j.val) rfl i)

-- 22.3 Pure LSB-first bit-packing/unpacking lossless round-trip theorems

theorem packBitsLSB_size (w : Nat) (codes : Array UInt8) :
    (packBitsLSB w codes).size = packedByteCount w codes.size :=
  Array.size_ofFn

theorem unpackBitsLSB_size (w : Nat) (bytes : ByteArray) (count : Nat) :
    (unpackBitsLSB w bytes count).size = count :=
  Array.size_ofFn

private theorem testBit_shifted_single_bit (x k j r : Nat) :
    ((((x >>> k) &&& 1) <<< j)).testBit r = (decide (r = j) && x.testBit k) := by
  rw [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases h : r = j
  · subst h; rw [decide_eq_true (Nat.le_refl r), decide_eq_true rfl, Nat.sub_self, Nat.add_zero]
    exact Bool.and_true _
  · by_cases hle : j ≤ r
    · have h1 : (1 : Nat).testBit (r - j) = false :=
        testBit_eq_false_of_lt_two_pow (w := 1) (Nat.lt_succ_self 1)
          (Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne hle (Ne.symm h)))
      rw [decide_eq_true hle, decide_eq_false h, h1, Bool.and_false, Bool.true_and, Bool.false_and]
    · rw [decide_eq_false hle, decide_eq_false h, Bool.false_and, Bool.false_and]

private theorem testBit_dite_shifted_bit {p : Prop} [Decidable p]
    (x : p → Nat) (k j r : Nat) :
    (if h : p then (((x h >>> k) &&& 1) <<< j) else 0).testBit r =
    (decide (r = j) && if h : p then (x h).testBit k else false) := by
  by_cases hp : p
  · rw [dite_eq_left hp, dite_eq_left hp]; exact testBit_shifted_single_bit _ _ _ _
  · rw [dite_eq_right hp, dite_eq_right hp, Nat.zero_testBit, Bool.and_false]

private theorem testBit_packByteLSB_bitAt (w : Nat) (codes : Array UInt8) (b j r : Nat) :
    (if 8 * b + j < codes.size * w then
       if h : (8 * b + j) / w < codes.size then
         ((codes[(8 * b + j) / w].toNat >>> ((8 * b + j) % w)) &&& 1) <<< j
       else 0
     else 0).testBit r =
    (decide (r = j) &&
      if 8 * b + j < codes.size * w then
        if h : (8 * b + j) / w < codes.size then
          codes[(8 * b + j) / w].toNat.testBit ((8 * b + j) % w)
        else false
      else false) := by
  by_cases h1 : 8 * b + j < codes.size * w
  · rw [ite_eq_left h1, ite_eq_left h1]; exact testBit_dite_shifted_bit _ _ _ _
  · rw [ite_eq_right h1, ite_eq_right h1, Nat.zero_testBit, Bool.and_false]

private theorem or8_decide_eq (P : Nat → Bool) {r : Nat} (hr : r < 8) :
    ((((((((decide (r = 0) && P 0) || (decide (r = 1) && P 1)) || (decide (r = 2) && P 2)) ||
          (decide (r = 3) && P 3)) || (decide (r = 4) && P 4)) || (decide (r = 5) && P 5)) ||
        (decide (r = 6) && P 6)) || (decide (r = 7) && P 7)) = P r := by
  cases r with | zero => cases P 0 <;> rfl | succ r =>
  cases r with | zero => cases P 1 <;> rfl | succ r =>
  cases r with | zero => cases P 2 <;> rfl | succ r =>
  cases r with | zero => cases P 3 <;> rfl | succ r =>
  cases r with | zero => cases P 4 <;> rfl | succ r =>
  cases r with | zero => cases P 5 <;> rfl | succ r =>
  cases r with | zero => cases P 6 <;> rfl | succ r =>
  cases r with | zero => rfl | succ r =>
  exact absurd hr (Nat.not_lt.mpr (Nat.le_add_left 8 r))

private theorem testBit_packByteLSB (w : Nat) (codes : Array UInt8) (b r : Nat) (hr : r < 8) :
    (packByteLSB w codes b).toNat.testBit r =
    if 8 * b + r < codes.size * w then
      if h : (8 * b + r) / w < codes.size then
        codes[(8 * b + r) / w].toNat.testBit ((8 * b + r) % w)
      else false
    else false := by
  unfold packByteLSB
  change (_ % 2 ^ 8).testBit r = _
  rw [Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and]
  simp only [Nat.testBit_or, testBit_packByteLSB_bitAt]
  exact or8_decide_eq (fun j =>
    if 8 * b + j < codes.size * w then
      if h : (8 * b + j) / w < codes.size then codes[(8 * b + j) / w].toNat.testBit ((8 * b + j) % w) else false
    else false) hr

private theorem byte_eq_of_testBit {a b : UInt8}
    (h : ∀ r < 8, a.toNat.testBit r = b.toNat.testBit r) : a = b := by
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases hr : r < 8
  · exact h r hr
  · rw [testBit_eq_false_of_lt_two_pow (w := 8) a.toNat_lt (by omega),
        testBit_eq_false_of_lt_two_pow (w := 8) b.toNat_lt (by omega)]

/-- The specialized builder produces exactly the indexed sequence. -/
theorem gatherBytes_eq (count : Nat) (byte : Nat → UInt8) :
    gatherBytes count byte = ByteArray.mk (Array.ofFn (n := count) fun i => byte i.val) := by
  unfold gatherBytes
  change count.fold (fun i _ (out : ByteArray) => out.push (byte i)) ByteArray.empty = _
  induction count with
  | zero => simp; rfl
  | succ n ih =>
    rw [Nat.fold_succ, ih, Array.ofFn_succ]
    rfl

/-- Gathering directly into bytes preserves the generic LSB-first layout,
    including masked signed codes and a zero high nibble for odd counts. -/
theorem packQuantCodes_eq (w count : Nat) (code : Nat → UInt8) :
    packQuantCodes w count code =
      packBitsLSB w (Array.ofFn (n := count) fun i => code i.val) := by
  simp only [packQuantCodes, gatherBytes_eq]
  split
  · subst w
    apply ByteArray.ext
    apply Array.ext
    · simp only [packBitsLSB, Array.size_ofFn, packedByteCount]; omega
    intro b hb _
    have h : b < count := by simpa only [Array.size_ofFn] using hb
    simp only [packBitsLSB, Array.getElem_ofFn]
    apply byte_eq_of_testBit
    intro r hr
    rw [testBit_packByteLSB _ _ _ _ hr]
    simp only [Array.size_ofFn, show 8 * b + r < count * 8 by omega, ↓reduceIte,
      show (8 * b + r) / 8 = b by omega, h, ↓reduceDIte, Array.getElem_ofFn,
      show (8 * b + r) % 8 = r by omega]
  split
  · subst w
    apply ByteArray.ext
    apply Array.ext
    · simp only [packBitsLSB, Array.size_ofFn]
    intro b hb _
    simp only [Array.size_ofFn, packedByteCount] at hb
    simp only [packBitsLSB, Array.getElem_ofFn]
    apply byte_eq_of_testBit
    intro r hr
    rw [testBit_packByteLSB _ _ _ _ hr, UInt8.toNat_or, Nat.testBit_or,
      UInt8.toNat_and, Nat.testBit_and, UInt8.toNat_shiftLeft, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft, show (4 : UInt8).toNat % 8 = 4 from rfl,
      show (15 : UInt8).toNat = 2 ^ 4 - 1 from rfl, Nat.testBit_two_pow_sub_one]
    by_cases hlo : r < 4
    · simp only [Array.size_ofFn, show 8 * b + r < count * 4 by omega, ↓reduceIte,
        show (8 * b + r) / 4 = 2 * b by omega, show 2 * b < count by omega, ↓reduceDIte,
        Array.getElem_ofFn, show (8 * b + r) % 4 = r by omega, decide_eq_true hlo,
        decide_eq_false (show ¬ r ≥ 4 by omega), Bool.and_true, Bool.false_and, Bool.and_false, Bool.or_false]
    · simp only [Array.size_ofFn, show (8 * b + r) / 4 = 2 * b + 1 by omega,
        show (8 * b + r) % 4 = r - 4 by omega, decide_eq_false hlo, decide_eq_true hr,
        decide_eq_true (show r ≥ 4 by omega), Bool.and_false, Bool.true_and, Bool.false_or]
      split <;> simp_all [Array.getElem_ofFn, show 8 * b + r < count * 4 ↔ 2 * b + 1 < count by omega]
  · rfl

private theorem testBit_unpackCodeLSB_go (w : Nat) (bytes : ByteArray) (i : Nat) :
    ∀ (k acc m : Nat),
      (unpackCodeLSB.go w bytes i k acc).testBit m =
      (acc.testBit m ||
        (decide (m < k) &&
          if h : (i * w + m) / 8 < bytes.size then
            bytes[(i * w + m) / 8].toNat.testBit ((i * w + m) % 8)
          else false)) := by
  intro k
  induction k with
  | zero =>
    intro acc m; unfold unpackCodeLSB.go
    rw [decide_eq_false (Nat.not_lt_zero m), Bool.false_and, Bool.or_false]
  | succ k' ih =>
    intro acc m; unfold unpackCodeLSB.go
    rw [ih, Nat.testBit_or, testBit_dite_shifted_bit]
    by_cases hlt : m < k'
    · rw [decide_eq_false (Nat.ne_of_lt hlt), decide_eq_true hlt,
        decide_eq_true (Nat.lt_succ_of_lt hlt), Bool.false_and, Bool.or_false]
    · by_cases heq : m = k'
      · subst heq
        rw [decide_eq_true rfl, decide_eq_false (Nat.lt_irrefl m),
          decide_eq_true (Nat.lt_succ_self m), Bool.true_and, Bool.false_and, Bool.or_false]
      · have hnot : ¬ m < k' + 1 :=
          Nat.not_lt.mpr (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq))
        rw [decide_eq_false heq, decide_eq_false hlt, decide_eq_false hnot,
          Bool.false_and, Bool.false_and, Bool.or_false, Bool.or_false]

/-- Lossless bit-packing round-trip theorem: for ANY bit width `1 ≤ w ≤ 8` and ANY code array `codes`,
    `unpackBitsLSB w (packBitsLSB w codes) codes.size` recovers every code masked to its low `w` bits. -/
theorem unpackBitsLSB_packBitsLSB (w : Nat) (hw1 : 1 ≤ w) (hw8 : w ≤ 8) (codes : Array UInt8) :
    unpackBitsLSB w (packBitsLSB w codes) codes.size =
    codes.map (fun c => c &&& (((1 : Nat) <<< w) - 1).toUInt8) := by
  apply Array.ext
  · rw [unpackBitsLSB_size, Array.size_map]
  · intro i hi1 hi2
    simp only [unpackBitsLSB, Array.getElem_ofFn, Array.getElem_map]
    apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro m
    have hi : i < codes.size := Array.size_map ▸ hi2
    unfold unpackCodeLSB
    have hmod8 : ∀ n : Nat, n.toUInt8.toNat = n % 2 ^ 8 := fun _ => rfl
    rw [hmod8, Nat.testBit_mod_two_pow, testBit_unpackCodeLSB_go, UInt8.toNat_and, hmod8,
      Nat.testBit_and, Nat.testBit_mod_two_pow, testBit_one_shift_sub_one,
      Nat.zero_testBit, Bool.false_or]
    by_cases hm : m < w
    · rw [decide_eq_true (Nat.lt_of_lt_of_le hm hw8), decide_eq_true hm,
        Bool.true_and, Bool.true_and, Bool.true_and, Bool.and_true]
      have hgLt : i * w + m < codes.size * w :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hm _)
          (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w hi)
      have hbLt : (i * w + m) / 8 < (packBitsLSB w codes).size := by
        simp only [packBitsLSB, ByteArray.size, Array.size_ofFn, packedByteCount]
        have hdiv := Nat.div_le_div_right (c := 8) (Nat.add_le_add_right hgLt 7)
        rwa [Nat.add_div_right _ (Nat.zero_lt_succ 7)] at hdiv
      rw [dite_eq_left hbLt]
      have hget : (packBitsLSB w codes)[(i * w + m) / 8]'hbLt =
                  packByteLSB w codes ((i * w + m) / 8) := Array.getElem_ofFn _
      rw [hget, testBit_packByteLSB w codes ((i * w + m) / 8) ((i * w + m) % 8)
        (Nat.mod_lt _ (Nat.zero_lt_succ 7)), Nat.div_add_mod _ 8]
      have hdivW : (i * w + m) / w = i := by
        rw [Nat.mul_comm i w, Nat.mul_add_div hw1, Nat.div_eq_of_lt hm, Nat.add_zero]
      have hmodW : (i * w + m) % w = m := by
        rw [Nat.mul_comm i w, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
      simp only [hgLt, ↓reduceIte, hdivW, hi, ↓reduceDIte, hmodW]
    · rw [decide_eq_false hm, Bool.false_and, Bool.and_false, Bool.and_false]

/-- Explicit round-trip corollary across all hardware-supported bit widths `w ∈ {1, 2, 4, 6, 8}`. -/
theorem unpackBitsLSB_packBitsLSB_supported (w : Nat)
    (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 6 ∨ w = 8) (codes : Array UInt8) :
    unpackBitsLSB w (packBitsLSB w codes) codes.size =
    codes.map (fun c => c &&& (((1 : Nat) <<< w) - 1).toUInt8) := by
  rcases hw with rfl | rfl | rfl | rfl | rfl <;>
    exact unpackBitsLSB_packBitsLSB _ (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl) codes

/-- Exact identity round-trip when every input code is already in `[0, 2^w)`. -/
theorem unpackBitsLSB_packBitsLSB_exact (w : Nat) (hw1 : 1 ≤ w) (hw8 : w ≤ 8) (codes : Array UInt8)
    (hbound : ∀ i (hi : i < codes.size), codes[i].toNat < 2 ^ w) :
    unpackBitsLSB w (packBitsLSB w codes) codes.size = codes := by
  rw [unpackBitsLSB_packBitsLSB w hw1 hw8 codes]
  apply Array.ext
  · exact Array.size_map
  · intro i hi1 hi2
    simp only [Array.getElem_map]
    apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro m
    have hmod8 : ∀ n : Nat, n.toUInt8.toNat = n % 2 ^ 8 := fun _ => rfl
    rw [UInt8.toNat_and, hmod8, Nat.testBit_and, Nat.testBit_mod_two_pow, testBit_one_shift_sub_one]
    by_cases hm : m < w
    · rw [decide_eq_true hm, decide_eq_true (Nat.lt_of_lt_of_le hm hw8), Bool.true_and, Bool.and_true]
    · rw [decide_eq_false hm, Bool.and_false, Bool.and_false,
        testBit_eq_false_of_lt_two_pow (hbound i hi2) (Nat.le_of_not_lt hm)]

-- 22.4 Quantized chunk size, 64-byte alignment, monotonicity & packQuantChunk exactness

/-- Every quantized decode/palette table is 64-byte aligned. -/
theorem quantTableBytes_dvd_64 (wKind : UInt32) (wWidth : Nat) :
    quantTableBytes wKind wWidth % 64 = 0 := by
  unfold quantTableBytes
  cases (wKind == wKindInt4 || wKind == wKindUint4)
  · rw [ite_eq_right Bool.false_ne_true]
    cases (wKind == wKindPal)
    · rw [ite_eq_right Bool.false_ne_true]
    · rw [ite_eq_left rfl]; exact alignUp_dvd_64 _
  · rw [ite_eq_left rfl]

/-- `expectedQuantChunkSize` is always a multiple of 64 bytes (DMA line alignment). -/
theorem expectedQuantChunkSize_dvd_64
    (wKind : UInt32) (wWidth cin taps : Nat)
    (perLaneScale biasInKernel hasZeroPoint : Bool)
    (blocks : Array (Nat × Nat)) (hasLut : Bool := false) :
    expectedQuantChunkSize wKind wWidth cin taps perLaneScale biasInKernel hasZeroPoint blocks hasLut % 64 = 0 :=
  alignUp_dvd_64 _

private theorem foldl_add_ge_init {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    init ≤ xs.foldl (fun acc x => acc + f x) init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl init
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_add_right init (f x)) (ih (init + f x))

/-- `expectedQuantChunkSize` is always at least `quantTableBytes`. -/
theorem expectedQuantChunkSize_ge_table
    (wKind : UInt32) (wWidth cin taps : Nat)
    (perLaneScale biasInKernel hasZeroPoint : Bool)
    (blocks : Array (Nat × Nat)) (hasLut : Bool := false) :
    quantTableBytes wKind wWidth ≤
    expectedQuantChunkSize wKind wWidth cin taps perLaneScale biasInKernel hasZeroPoint blocks hasLut := by
  unfold expectedQuantChunkSize; dsimp only; rw [← Array.foldl_toList]
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _)
    (foldl_add_ge_init (fun p : Nat × Nat => quantBlockBytes wWidth cin taps perLaneScale biasInKernel hasZeroPoint p.2)
      blocks.toList _)) (alignUp_ge _ 64)

/-- `quantBlockBytes` is monotonic in lane count `n`. -/
theorem quantBlockBytes_mono_lanes
    (wWidth cin taps : Nat) (perLaneScale biasInKernel hasZeroPoint : Bool)
    {n1 n2 : Nat} (h : n1 ≤ n2) :
    quantBlockBytes wWidth cin taps perLaneScale biasInKernel hasZeroPoint n1 ≤
    quantBlockBytes wWidth cin taps perLaneScale biasInKernel hasZeroPoint n2 := by
  unfold quantBlockBytes packedByteCount
  have hdiv : (cin * taps * n1 * wWidth + 7) / 8 ≤ (cin * taps * n2 * wWidth + 7) / 8 :=
    Nat.div_le_div_right (Nat.add_le_add_right
      (Nat.mul_le_mul_right wWidth (Nat.mul_le_mul_left (cin * taps) h)) 7)
  have hif : ∀ (b : Bool) {x y : Nat}, x ≤ y → (if b then x else 0) ≤ (if b then y else 0) :=
    fun b _ _ hxy => by cases b with | false => exact Nat.le_refl 0 | true => exact hxy
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hif _ (Nat.mul_le_mul_left 2 h))
    (hif _ (Nat.mul_le_mul_left 2 h))) (hif _ h)) hdiv

/-- `encodeQuantTable` produces the exact byte length predicted by `quantTableBytes`. -/
theorem encodeQuantTable_size (format : QuantFormat) (palette : Array UInt16) :
    (encodeQuantTable format palette).size = quantTableBytes format.wKind format.wWidth := by
  cases format with
  | int8 | uint8 => rfl
  | int4 | uint4 => unfold encodeQuantTable; rw [padToAlign_size]; rfl
  | pal bits => unfold encodeQuantTable; rw [padToAlign_size]; simp only [ByteArray.size, Array.size_ofFn]; rfl

/-- Native indexing agrees with the general gather, including partial or
    padded blocks and out-of-range indices. -/
theorem packBlockCodes_eq (width : Nat) (codes : ByteArray) (cout row o0 n : Nat) :
    packBlockCodes width codes cout row o0 n =
      packQuantCodes width (row * n) fun i =>
        if o0 + i % n < cout then
          if h : (o0 + i % n) * row + i / n < codes.size then codes[(o0 + i % n) * row + i / n] else 0
        else 0 := by
  unfold packBlockCodes
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨rfl, hout⟩, hsz⟩, hfit⟩
    rw [packQuantCodes_eq, packQuantCodes_eq]
    apply congrArg (packBitsLSB width)
    apply Array.ext
    · simp
    intro i hi _
    rw [Array.size_ofFn] at hi
    simp only [Array.getElem_ofFn]
    have hiFit : i < USize.size := by
      have := Nat.mul_le_mul_right row (show 16 ≤ o0 + 16 by omega)
      rw [Nat.mul_comm 16] at this
      omega
    have ho : o0 + i % 16 < o0 + 16 := by omega
    have hs : (o0 + i % 16) * row + i / 16 < codes.size := by
      have hc : i / 16 < row := (Nat.div_lt_iff_lt_mul (by decide)).mpr hi
      have hle := Nat.mul_le_mul_right row ho
      rw [Nat.succ_mul] at hle
      omega
    have divEq : i.toUSize / 16 = USize.ofNat (i / 16) := by
      apply USize.toNat_inj.mp
      rw [USize.toNat_div, Nat.toUSize_eq, USize.toNat_ofNat_of_lt' hiFit,
        USize.toNat_ofNat_of_lt' (show i / 16 < USize.size by omega)]
      simp
    have modEq : i.toUSize % 16 = USize.ofNat (i % 16) := by
      apply USize.toNat_inj.mp
      rw [USize.toNat_mod, Nat.toUSize_eq, USize.toNat_ofNat_of_lt' hiFit,
        USize.toNat_ofNat_of_lt' (show i % 16 < USize.size by omega)]
      simp
    simp only [divEq, modEq, Nat.toUSize_eq, ← USize.ofNat_add, ← USize.ofNat_mul,
      USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le hs hfit), hs, Nat.lt_of_lt_of_le ho hout,
      ↓reduceDIte, ↓reduceIte]
  · rfl

/-- `encodeQuantBlock` produces the exact byte length predicted by `quantBlockBytes`. -/
theorem encodeQuantBlock_size
    (wWidth : Nat) (codes : ByteArray) (cout cin taps : Nat)
    (storedScales foldedBiases : Array UInt16) (zeroPoints : Option (Array UInt8))
    (perLaneScale biasInKernel hasZeroPoint : Bool) (o0 n : Nat) :
    (encodeQuantBlock wWidth codes cout cin taps storedScales foldedBiases zeroPoints
      perLaneScale biasInKernel hasZeroPoint o0 n).size =
    quantBlockBytes wWidth cin taps perLaneScale biasInKernel hasZeroPoint n := by
  unfold encodeQuantBlock quantBlockBytes
  simp only [ByteArray.size_append, packBlockCodes_eq, packQuantCodes_eq, packBitsLSB_size, Array.size_ofFn]
  have hempty : ByteArray.empty.data.size = 0 := rfl
  cases perLaneScale <;> cases biasInKernel <;> cases hasZeroPoint <;>
    simp only [Bool.false_eq_true, ↓reduceIte, ByteArray.size, hempty, Array.size_ofFn,
      Nat.zero_add, Nat.add_zero]

private theorem foldl_append_size {α : Type} (f : α → ByteArray) (g : α → Nat)
    (hfg : ∀ x, (f x).size = g x) (xs : List α) (init : ByteArray) :
    (xs.foldl (fun acc x => acc ++ f x) init).size =
    xs.foldl (fun acc x => acc + g x) init.size := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [ih (init ++ f x), ByteArray.size_append, hfg x]

private theorem packQuantChunk_foldl_size
    (format : QuantFormat) (codes : ByteArray) (cout cin taps : Nat)
    (storedScales foldedBiases : Array UInt16) (zeroPoints : Option (Array UInt8))
    (perLaneScale biasInKernel hasZeroPoint : Bool) (blocks : Array (Nat × Nat))
    (init : ByteArray) (initSz : Nat) (hInit : init.size = initSz) :
    (padToAlign (blocks.foldl (fun acc p =>
      acc ++ encodeQuantBlock format.wWidth codes cout cin taps storedScales foldedBiases
        zeroPoints perLaneScale biasInKernel hasZeroPoint p.1 p.2) init) 64).size =
    alignUp (blocks.foldl (fun acc p =>
      acc + quantBlockBytes format.wWidth cin taps perLaneScale biasInKernel hasZeroPoint p.2) initSz) 64 := by
  rw [padToAlign_size]; congr 1
  rw [← Array.foldl_toList, ← Array.foldl_toList,
      foldl_append_size
        (fun p : Nat × Nat => encodeQuantBlock format.wWidth codes cout cin taps storedScales foldedBiases zeroPoints
          perLaneScale biasInKernel hasZeroPoint p.1 p.2)
        (fun p : Nat × Nat => quantBlockBytes format.wWidth cin taps perLaneScale biasInKernel hasZeroPoint p.2)
        (fun p => encodeQuantBlock_size format.wWidth codes cout cin taps storedScales foldedBiases zeroPoints
          perLaneScale biasInKernel hasZeroPoint p.1 p.2)
        blocks.toList init, hInit]

/-- Exactness theorem: `packQuantChunk` always emits a chunk of byte length exactly equal to
    `expectedQuantChunkSize` (for any format, geometry, flags, and block partition). -/
theorem packQuantChunk_size_eq_expected
    (format : QuantFormat) (palette : Array UInt16) (codes : ByteArray) (cout cin taps : Nat)
    (storedScales foldedBiases : Array UInt16) (zeroPoints : Option (Array UInt8))
    (perLaneScale biasInKernel hasZeroPoint : Bool) (blocks : Array (Nat × Nat)) :
    (packQuantChunk format palette codes cout cin taps storedScales foldedBiases zeroPoints
      perLaneScale biasInKernel hasZeroPoint blocks).size =
    expectedQuantChunkSize format.wKind format.wWidth cin taps perLaneScale biasInKernel hasZeroPoint blocks :=
  packQuantChunk_foldl_size format codes cout cin taps storedScales foldedBiases zeroPoints
    perLaneScale biasInKernel hasZeroPoint blocks (encodeQuantTable format palette)
    (0 + quantTableBytes format.wKind format.wWidth)
    (by rw [Nat.zero_add]; exact encodeQuantTable_size format palette)

/-- Exactness theorem with fused 128-byte LUT prepended at offset 0 of the chunk. -/
theorem packQuantChunk_lut_size_eq_expected
    (format : QuantFormat) (palette : Array UInt16) (codes : ByteArray) (cout cin taps : Nat)
    (storedScales foldedBiases : Array UInt16) (zeroPoints : Option (Array UInt8))
    (perLaneScale biasInKernel hasZeroPoint : Bool) (blocks : Array (Nat × Nat))
    (lutBytes : ByteArray) (hLut : lutBytes.size = 128) :
    (packQuantChunk format palette codes cout cin taps storedScales foldedBiases zeroPoints
      perLaneScale biasInKernel hasZeroPoint blocks (some lutBytes)).size =
    expectedQuantChunkSize format.wKind format.wWidth cin taps perLaneScale biasInKernel hasZeroPoint blocks true :=
  packQuantChunk_foldl_size format codes cout cin taps storedScales foldedBiases zeroPoints
    perLaneScale biasInKernel hasZeroPoint blocks (lutBytes ++ encodeQuantTable format palette)
    (128 + quantTableBytes format.wKind format.wWidth)
    (by rw [ByteArray.size_append, hLut, encodeQuantTable_size format palette])

open Vane.Spec.Machine

/-- Each row preserves its prefix and the machine's lane-fastest code order. -/
theorem appendQuantRow_data (acc bytes : ByteArray) (width pos lane lanes count : Nat) :
    (appendQuantRow acc bytes width pos lane lanes count).data =
      acc.data ++ Array.ofFn (n := count) fun j =>
        unpackCodeLSBAt width bytes pos (j.val * lanes + lane) := by
  unfold appendQuantRow
  induction count with
  | zero => simp
  | succ n ih =>
    rw [Nat.fold_succ, ByteArray.data_push, ih, Array.ofFn_succ, Array.append_push]
    rfl

private theorem unpackCodeLSBAt_go_extract (w : Nat) (bytes : ByteArray) (base i k acc : Nat) :
    unpackCodeLSBAt.go w bytes base i k acc =
      unpackCodeLSB.go w (bytes.extract base bytes.size) i k acc := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih =>
    rw [unpackCodeLSBAt.go, unpackCodeLSB.go, ih]
    by_cases h : base + (i * w + k) / 8 < bytes.size
    · have h' : (i * w + k) / 8 < (bytes.extract base bytes.size).size := by
        rw [ByteArray.size_extract, Nat.min_self]; omega
      simp only [h, h', ↓reduceDIte, ByteArray.getElem_extract]
    · have h' : ¬ (i * w + k) / 8 < (bytes.extract base bytes.size).size := by
        rw [ByteArray.size_extract, Nat.min_self]; omega
      simp only [h, h', ↓reduceDIte]

/-- The machine decoder agrees with the original bit loop for every offset and
    code index, including reads past the end of a truncated kernel chunk. -/
theorem unpackCodeLSBAt_eq_go (w : Nat) (bytes : ByteArray) (base i : Nat) :
    unpackCodeLSBAt w bytes base i = (unpackCodeLSBAt.go w bytes base i w 0).toUInt8 := by
  by_cases fast : w = 8 ∨ w = 4
  · apply UInt8.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < 8
    · rw [unpackCodeLSBAt_go_extract, show ∀ n : Nat, n.toUInt8.toNat = n % 2 ^ 8 from fun _ => rfl,
        Nat.testBit_mod_two_pow, testBit_unpackCodeLSB_go, Nat.zero_testBit,
        Bool.false_or, decide_eq_true hr, Bool.true_and]
      rcases fast with rfl | rfl
      · have hb : base + i < bytes.size ↔ i < (bytes.extract base bytes.size).size := by
          rw [ByteArray.size_extract, Nat.min_self]; omega
        simp only [unpackCodeLSBAt, ↓reduceIte, decide_eq_true hr, Bool.true_and,
          show (i * 8 + r) / 8 = i by omega, show (i * 8 + r) % 8 = r by omega]
        by_cases h : base + i < bytes.size
        · simp only [h, hb.mp h, ↓reduceDIte, ByteArray.getElem_extract]
        · simp only [h, mt hb.mpr h, ↓reduceDIte, UInt8.toNat_zero, Nat.zero_testBit]
      · have hb : base + i / 2 < bytes.size ↔ i / 2 < (bytes.extract base bytes.size).size := by
          rw [ByteArray.size_extract, Nat.min_self]; omega
        simp only [unpackCodeLSBAt, show ¬ (4 : Nat) = 8 by decide, ↓reduceIte]
        by_cases h : base + i / 2 < bytes.size
        · rw [dite_eq_left h]
          split
          · rw [UInt8.toNat_and, Nat.testBit_and, show (15 : UInt8).toNat = 2 ^ 4 - 1 from rfl,
              Nat.testBit_two_pow_sub_one]
            by_cases lo : r < 4
            · simp only [decide_eq_true lo, Bool.and_true, Bool.true_and,
                show (i * 4 + r) / 8 = i / 2 by omega, show (i * 4 + r) % 8 = r by omega,
                hb.mp h, ↓reduceDIte, ByteArray.getElem_extract]
            · simp [lo]
          · rw [UInt8.toNat_shiftRight, Nat.testBit_shiftRight, show (4 : UInt8).toNat % 8 = 4 from rfl]
            by_cases lo : r < 4
            · simp only [decide_eq_true lo, Bool.true_and, show (i * 4 + r) / 8 = i / 2 by omega,
                show (i * 4 + r) % 8 = 4 + r by omega, hb.mp h, ↓reduceDIte, ByteArray.getElem_extract]
            · rw [decide_eq_false lo, Bool.false_and]
              exact testBit_eq_false_of_lt_two_pow (w := 8) (UInt8.toNat_lt _) (by omega)
        · rw [dite_eq_right h, UInt8.toNat_zero, Nat.zero_testBit]
          by_cases lo : r < 4
          · simp only [show (i * 4 + r) / 8 = i / 2 by omega, mt hb.mpr h, ↓reduceDIte, Bool.and_false]
          · simp [lo]
    · exact (testBit_eq_false_of_lt_two_pow (w := 8) (UInt8.toNat_lt _) (by omega)).trans
        (testBit_eq_false_of_lt_two_pow (w := 8) (UInt8.toNat_lt _) (by omega)).symm
  · simp only [unpackCodeLSBAt, show w ≠ 8 by omega, show w ≠ 4 by omega, ↓reduceIte]

/-- For a code contained in the validated kernel section, direct HWX
    addressing reads exactly the same bits as a private copy of the section. -/
theorem unpackCodeLSBAt_section (bytes : ByteArray) (start len pos i w : Nat)
    (hsec : start + len ≤ bytes.size) (hcode : pos + (i * w + w + 7) / 8 ≤ len) :
    unpackCodeLSBAt w bytes (start + pos) i =
      unpackCodeLSBAt w (bytes.extract start (start + len)) pos i := by
  rw [unpackCodeLSBAt_eq_go, unpackCodeLSBAt_eq_go]
  have aux : ∀ k ≤ w, ∀ acc, unpackCodeLSBAt.go w bytes (start + pos) i k acc =
      unpackCodeLSBAt.go w (bytes.extract start (start + len)) pos i k acc := by
    intro k
    induction k with
    | zero => intros; rfl
    | succ k ih =>
      intro hk acc
      have hlo : pos + (i * w + k) / 8 < (bytes.extract start (start + len)).size := by
        rw [ByteArray.size_extract, Nat.min_eq_left hsec]; omega
      have hhi : start + pos + (i * w + k) / 8 < bytes.size := by omega
      rw [unpackCodeLSBAt.go, unpackCodeLSBAt.go, ih (by omega), dite_eq_left hlo, dite_eq_left hhi,
        ByteArray.getElem_extract]
      simp only [Nat.add_assoc start pos]
  rw [aux w (Nat.le_refl w)]

end Vane.Proofs
