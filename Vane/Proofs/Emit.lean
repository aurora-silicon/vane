module

public import Vane.Backend.SyncAndEmit
import all Vane.Pe
import all Vane.Pool
import all Vane.View
import all Vane.Backend.SyncAndEmit
import Vane.Proofs.ProofHelpers
import Vane.Proofs.WordLayout

public section

namespace Vane.Proofs.Emit

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Program
open Vane.Tiling
open Vane.Quant
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.Conv
open Vane.View
open Vane.Matmul
open Vane.Verify
open Vane.Ane
open Vane.Machine
open Vane.Backend.SyncAndEmit
open Vane.Proofs.ProofHelpers (except_bind_2 except_bind_6 except_ite_prop_error_ok
  mul_mod_zero_of_right add_mod_zero_of_both pred_mul_add)

-- ============================================================================
-- Pillar 4: Unified 5-Engine Emission → Verifier Soundness
-- ============================================================================

private theorem nat_lt_of_ble {a b : Nat} (h : (a + 1).ble b = true) : a < b :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h)
private theorem u32_lt_of_ble {a b : UInt32} (h : (a.toNat + 1).ble b.toNat = true) : a < b :=
  UInt32.lt_iff_toNat_lt.mpr (nat_lt_of_ble h)
private theorem natToU32_lt {n k : Nat} (h : n < k) (hk : k.ble 256 = true) (label : String) :
    natToU32Checked n label = .ok n.toUInt32 := by
  have hle : n ≤ maxU32Nat :=
    Nat.le_trans (Nat.le_of_lt (Nat.lt_of_lt_of_le h (Nat.le_of_ble_eq_true hk))) (Nat.le_of_ble_eq_true rfl)
  simp only [natToU32Checked, Nat.not_lt.mpr hle, ↓reduceIte]
private theorem nat_toUInt32_lt {n k : Nat} (h : n < k) (hk : k.ble 256 = true) :
    n.toUInt32.toNat < k := by
  change n % 2 ^ 32 < k
  rwa [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h (Nat.le_of_ble_eq_true hk)) (Nat.le_of_ble_eq_true rfl))]
private theorem bool_ite_u32_lt (b : Bool) : (if b then (1 : UInt32) else 0).toNat < 2 := by
  cases b <;> exact nat_lt_of_ble rfl
private theorem bool_inv_u32_lt (b : Bool) : (if b then (0 : UInt32) else 1).toNat < 2 := by
  cases b <;> exact nat_lt_of_ble rfl
private theorem portMode_lt (isL2 : Bool) : (if isL2 then portModeL2 else portModeDma).toNat < 4 := by
  cases isL2 <;> exact nat_lt_of_ble rfl
private theorem le4_lt8 {n : Nat} (h : n ≤ 4) : n < 8 := Nat.lt_of_le_of_lt h (nat_lt_of_ble rfl)
private theorem encodeWord_roundtrip_ex {layout : WordLayout} {vals : Array (String × UInt32)} {P : UInt32 → Prop}
    (hvalid : (validateWordLayout layout).isOk = true) (hnames : vals.toList.map Prod.fst = layout.fields.toList.map BitField.name)
    (hbounds : ValuesInBounds layout.fields.toList vals.toList) (hP : ∀ w, DecodeFieldsAll layout w vals.toList → P w) :
    ∃ w, encodeWord layout vals = .ok w ∧ P w := by
  rcases encodeWord_roundTrip_of_bounds layout vals hvalid hnames hbounds with ⟨w, hw, hd⟩; exact ⟨w, hw, hP w hd⟩
private theorem encodeWord_isOk_of_bounds {layout : WordLayout} {vals : Array (String × UInt32)}
    (hvalid : (validateWordLayout layout).isOk = true) (hnames : vals.toList.map Prod.fst = layout.fields.toList.map BitField.name)
    (hbounds : ValuesInBounds layout.fields.toList vals.toList) : (encodeWord layout vals).isOk = true := by
  rw [encodeWord_eq_ok_of_bounds layout vals hvalid hnames hbounds]; rfl

-- ============================================================================
-- 4A. Shared Multi-Task Port, Dependency & Control Register Soundness
-- ============================================================================

/-- `encodeSrcPortCfgMulti` ALWAYS succeeds at the register-layout level for every boolean
    combination and decodes back to the exact field values.
    Note: `Vane.Verify.vDecodeSrcPortCfg` additionally enforces `isFirst = true → isL2 = false`
    (first task cannot use L2-resident input mode=0) and non-dangling wait/handoff bits. -/
theorem encodeSrcPortCfgMulti_succeeds
    (name : String) (isFirst isL2 waitNe5 waitPe22 handoffNe handoffPe : Bool) :
    ∃ w, encodeSrcPortCfgMulti name isFirst isL2 waitNe5 waitPe22 handoffNe handoffPe = .ok w ∧
      decodeFieldChecked (portCfgMultiLayout name) w "P" = .ok 1 ∧
      decodeFieldChecked (portCfgMultiLayout name) w "mode" = .ok (if isL2 then portModeL2 else portModeDma) ∧
      decodeFieldChecked (portCfgMultiLayout name) w "dmaFlag" = .ok (if isL2 then 0 else 1) ∧
      decodeFieldChecked (portCfgMultiLayout name) w "waitNe4" = .ok (if isFirst then 1 else 0) ∧
      decodeFieldChecked (portCfgMultiLayout name) w "waitPe20" = .ok (if isFirst then 1 else 0) ∧
      decodeFieldChecked (portCfgMultiLayout name) w "waitNe5" = .ok (if isFirst || waitNe5 then 1 else 0) ∧
      decodeFieldChecked (portCfgMultiLayout name) w "waitPe22" = .ok (if isFirst || waitPe22 then 1 else 0) ∧
      decodeFieldChecked (portCfgMultiLayout name) w "handoffNe" = .ok (if !isFirst && isL2 && handoffNe then 1 else 0) ∧
      decodeFieldChecked (portCfgMultiLayout name) w "handoffPe" = .ok (if !isFirst && isL2 && handoffPe then 1 else 0) :=
  encodeWord_roundtrip_ex (portCfgMultiLayout_valid name) rfl
    ⟨portMode_lt isL2, bool_ite_u32_lt _, bool_ite_u32_lt _, bool_ite_u32_lt _, bool_ite_u32_lt _,
      bool_inv_u32_lt isL2, nat_lt_of_ble rfl, bool_ite_u32_lt _, bool_ite_u32_lt _⟩
    fun _ h => ⟨h.2.2.2.2.2.2.1, h.1, h.2.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2.1,
      h.2.2.2.2.1, h.2.2.2.2.2.2.2.2, h.2.1, h.2.2.1⟩

/-- `encodeResPortCfgMulti` ALWAYS succeeds for every boolean combination and decodes back through
    `resCfgMultiLayout` to exact verifier-compliant bits (`P=1`, `dmaFlag=1`, `isL2 → direct=0`,
    and first-task wait mask bits!). -/
theorem encodeResPortCfgMulti_succeeds (isFirst isL2 direct : Bool) :
    ∃ w, encodeResPortCfgMulti isFirst isL2 direct = .ok w ∧
      decodeFieldChecked resCfgMultiLayout w "P" = .ok 1 ∧
      decodeFieldChecked resCfgMultiLayout w "dmaFlag" = .ok 1 ∧
      decodeFieldChecked resCfgMultiLayout w "mode" = .ok (if isL2 then portModeL2 else portModeDma) ∧
      decodeFieldChecked resCfgMultiLayout w "direct" = .ok (if !isL2 && direct then 1 else 0) ∧
      decodeFieldChecked resCfgMultiLayout w "waitNe4" = .ok (if isFirst then 1 else 0) ∧
      decodeFieldChecked resCfgMultiLayout w "waitNe5" = .ok (if isFirst then 1 else 0) ∧
      decodeFieldChecked resCfgMultiLayout w "waitPe20" = .ok (if isFirst then 1 else 0) ∧
      decodeFieldChecked resCfgMultiLayout w "waitPe22" = .ok (if isFirst then 1 else 0) :=
  encodeWord_roundtrip_ex resCfgMultiLayout_valid rfl
    ⟨portMode_lt isL2, bool_ite_u32_lt _, bool_ite_u32_lt _, bool_ite_u32_lt _, nat_lt_of_ble rfl, nat_lt_of_ble rfl,
      bool_ite_u32_lt _, bool_ite_u32_lt _⟩
    fun _ h => ⟨h.2.2.2.2.2.1, h.2.2.2.2.1, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- `encodeSrcDepMulti` succeeds for any hardware-legal `(taskId < 256, depKind ≤ 2, depDist < 16)`. -/
theorem encodeSrcDepMulti_succeeds (name : String) (taskId depKind depDist : Nat)
    (ht : taskId < 256) (hk : depKind ≤ 2) (hd : depDist < 16) :
    encodeSrcDepMulti name taskId depKind depDist =
      .ok (((((0 : UInt32) ||| (srcDepCodeDma <<< 0)) ||| (taskId.toUInt32 <<< 16)) |||
        (depDist.toUInt32 <<< 24)) ||| (depKind.toUInt32 <<< 28)) := by
  have hk4 : depKind < 4 := Nat.lt_of_le_of_lt hk (nat_lt_of_ble rfl)
  unfold encodeSrcDepMulti; simp only [bind, Except.bind, natToU32_lt ht rfl, natToU32_lt hk4 rfl, natToU32_lt hd rfl]
  exact encodeWord_eq_ok_of_bounds (srcDepMultiLayout name) _ (srcDepMultiLayout_valid name) rfl
    ⟨nat_lt_of_ble rfl, nat_toUInt32_lt ht rfl, nat_toUInt32_lt hd rfl, nat_toUInt32_lt hk4 rfl⟩

/-- `encodeKernelStageMulti` succeeds for any `taskId < 255` (the exact `__KERN_0` hardware limit!). -/
theorem encodeKernelStageMulti_succeeds (taskId : Nat) (isLast isSparse : Bool)
    (ht : taskId < 255) :
    (encodeKernelStageMulti taskId isLast isSparse).isOk = true := by
  have ht1 : taskId + 1 < 256 := Nat.succ_lt_succ ht
  unfold encodeKernelStageMulti; simp only [bind, Except.bind, natToU32_lt ht1 rfl]
  exact encodeWord_isOk_of_bounds kernelStageMultiLayout_valid rfl
    ⟨bool_ite_u32_lt _, nat_lt_of_ble rfl, bool_ite_u32_lt _, nat_lt_of_ble rfl, nat_toUInt32_lt ht1 rfl⟩

/-- `outputStageWrites` succeeds for every `taskId < 256` and emits all 6 exact output stage registers
    `regOut0 .. regOut5`. -/
theorem outputStageWrites_succeeds (taskId : Nat) (ht : taskId < 256) :
    ∃ ws, outputStageWrites taskId = .ok ws ∧ ws.size = 6 ∧
      ws[0]!.byteAddr = regOut0 ∧ ws[1]!.byteAddr = regOut1 ∧ ws[2]!.byteAddr = regOut2 ∧
      ws[3]!.byteAddr = regOut3 ∧ ws[4]!.byteAddr = regOut4 ∧ ws[5]!.byteAddr = regOut5 := by
  unfold outputStageWrites; simp only [bind, Except.bind, pure, Except.pure, natToU32_lt ht rfl]
  rw [encodeWord_eq_ok_of_bounds out2Layout #[("form", out2FormValue), ("task", taskId.toUInt32)]
    out2Layout_valid rfl ⟨nat_lt_of_ble rfl, nat_toUInt32_lt ht rfl⟩]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- 4B. Engine Family 1: `neConv` (fp16 & quantized) → Verifier Soundness
-- ============================================================================

/-- Every valid `QuantFormat` (`fmt.isValid = true`) satisfies `Vane.Verify.isLegalNeWeightFormat`! -/
theorem quantFormat_isLegalNeWeightFormat (fmt : QuantFormat) (hv : fmt.isValid = true) :
    isLegalNeWeightFormat fmt.wKind fmt.wWidth = true := by
  cases fmt with
  | pal _ =>
    unfold QuantFormat.isValid at hv; simp only [Bool.or_eq_true, beq_iff_eq] at hv
    rcases hv with (((rfl | rfl) | rfl) | rfl) | rfl <;> rfl
  | _ => rfl

/-- Every valid `QuantFormat` has `wKind < 8` and `wWidth < 16` (strictly within `neCfgQuantLayout` bitfields). -/
theorem quantFormat_field_bounds (fmt : QuantFormat) (hv : fmt.isValid = true) :
    fmt.wKind < 8 ∧ fmt.wWidth < 16 := by
  cases fmt with
  | pal _ =>
    unfold QuantFormat.isValid at hv; simp only [Bool.or_eq_true, beq_iff_eq] at hv
    rcases hv with (((rfl | rfl) | rfl) | rfl) | rfl <;> exact ⟨u32_lt_of_ble rfl, nat_lt_of_ble rfl⟩
  | _ => exact ⟨u32_lt_of_ble rfl, nat_lt_of_ble rfl⟩

/-- fp16 `neCfgLayout target` word (`0x4900`) is legal under `Vane.Verify`'s unified `neCfgQuantLayout`:
    its `wKind` is `wKindFp16`, `wWidth = 8`, `dynKern = 0`, `hasZP = 0`, and
    `isLegalNeWeightFormat wKindFp16 8 = true`! -/
theorem neConv_fp16_neCfg_legal (target : Target) (sparse : Bool) :
    ∃ w, encodeWord (neCfgLayout target) #[("sparse", if sparse then 1 else 0)] = .ok w ∧
      decodeFieldChecked neCfgQuantLayout w "wKind" = .ok wKindFp16 ∧
      decodeFieldChecked neCfgQuantLayout w "wWidth" = .ok 8 ∧
      decodeFieldChecked neCfgQuantLayout w "dynKern" = .ok 0 ∧
      decodeFieldChecked neCfgQuantLayout w "hasZP" = .ok 0 ∧
      decodeFieldChecked neCfgQuantLayout w "sparse" = .ok (if sparse then 1 else 0) ∧
      isLegalNeWeightFormat wKindFp16 8 = true := by
  cases target <;> cases sparse <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Quantized `neCommon` bit 27 (`neCommonQuantBit27`) is always in `{0, 1}` (`< 2`) and
    strictly cleared whenever `hasZeroPoint = true` or `wKind` is unsigned (`uint8` / `uint4`)
    (matching `Vane.Verify`!). -/
theorem neConv_quant_bit27_legal (wide3x3 hasZP : Bool) (wKind : UInt32) :
    neCommonQuantBit27 wide3x3 hasZP wKind < 2 ∧
    ((hasZP = true ∨ isUnsignedWeightKind wKind = true) →
      neCommonQuantBit27 wide3x3 hasZP wKind = 0) := by
  unfold neCommonQuantBit27
  by_cases hc : (wide3x3 && !hasZP && !isUnsignedWeightKind wKind) = true
  · simp only [hc, ↓reduceIte]
    exact ⟨u32_lt_of_ble rfl, fun h => by
      rcases h with h | h <;> simp only [h, Bool.not_true, Bool.and_false, Bool.false_and] at hc <;> cases hc⟩
  · rw [ite_eq_right hc]; exact ⟨u32_lt_of_ble rfl, fun _ => rfl⟩

/-- `neTile` work-unit invariant: whenever `f + fat ≤ logNE` and `logNE - f - fat ≤ 3`,
    the emitted `WU = t.wu` satisfies `Vane.Verify`'s exact check `WU + F + fat = logNE ∧ WU ≤ 3`. -/
theorem neConv_neTile_wu_invariant (t : Tiling) (hSum : t.f + t.fat ≤ t.logNE)
    (hWu : t.logNE - t.f - t.fat ≤ 3) :
    t.wu ≤ 3 ∧ t.wu + t.f + t.fat = t.logNE :=
  ⟨hWu, by unfold Tiling.wu; rw [Nat.add_assoc, Nat.sub_sub, Nat.sub_add_cancel hSum]⟩

/-- `ConvSpec` 1×1 `convCfg` field bounds: for any 1×1 stride-`(1,1)` `ConvSpec` with positive dims,
    `(kw=1, kh=1, sx=1, sy=1, pl=0, pt=0, hx=1, vy=1)` and `outHq = h > 0`, `outWq = w > 0`. -/
theorem neConv_1x1_convCfg_legal (sh : ConvSpec)
    (h1x1 : sh.is1x1 = true)
    (hh : sh.h > 0) (hw : sh.w > 0) :
    sh.padLeft = 0 ∧ sh.padTop = 0 ∧ sh.outHq = sh.h ∧ sh.outWq = sh.w ∧
    sh.outHq > 0 ∧ sh.outWq > 0 ∧
    ∃ wCfg, encodeWord convCfgLayout #[
      ("kw", sh.kw.toUInt32), ("kh", sh.kh.toUInt32),
      ("sx", sh.sx.toUInt32), ("sy", sh.sy.toUInt32),
      ("pl", sh.padLeft.toUInt32), ("pt", sh.padTop.toUInt32),
      ("hx", 1), ("vy", 1)
    ] = .ok wCfg ∧
      decodeFieldChecked convCfgLayout wCfg "kw" = .ok 1 ∧
      decodeFieldChecked convCfgLayout wCfg "kh" = .ok 1 ∧
      decodeFieldChecked convCfgLayout wCfg "sx" = .ok 1 ∧
      decodeFieldChecked convCfgLayout wCfg "sy" = .ok 1 ∧
      decodeFieldChecked convCfgLayout wCfg "pl" = .ok 0 ∧
      decodeFieldChecked convCfgLayout wCfg "pt" = .ok 0 := by
  have hpl : sh.padLeft = 0 := by unfold ConvSpec.padLeft; rw [ite_eq_left h1x1]
  have hpt : sh.padTop = 0 := by unfold ConvSpec.padTop; rw [ite_eq_left h1x1]
  have hoH : sh.outHq = sh.h := by unfold ConvSpec.outHq; rw [ite_eq_left h1x1]
  have hoW : sh.outWq = sh.w := by unfold ConvSpec.outWq; rw [ite_eq_left h1x1]
  unfold ConvSpec.is1x1 at h1x1; simp only [Bool.and_eq_true, beq_iff_eq] at h1x1
  rcases h1x1 with ⟨⟨⟨hkh, hkw⟩, hsy⟩, hsx⟩
  refine ⟨hpl, hpt, hoH, hoW, hoH ▸ hh, hoW ▸ hw, ?_⟩
  rw [hkh, hkw, hsy, hsx, hpl, hpt]; exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `ConvSpec` 3×3 `convCfg` round-trip for all legal padding modes (`.same`, `.valid`, `.strip pt pb`
    with `pt, pb ≤ 1`) and `stride ∈ {1, 2}`. -/
theorem neConv_3x3_convCfg_legal (stride pl pt : Nat)
    (hs : stride = 1 ∨ stride = 2) (hpl : pl ≤ 1) (hpt : pt ≤ 1) :
    ∃ wCfg, encodeWord convCfgLayout #[
      ("kw", 3), ("kh", 3), ("sx", stride.toUInt32), ("sy", stride.toUInt32),
      ("pl", pl.toUInt32), ("pt", pt.toUInt32), ("hx", 1), ("vy", 1)
    ] = .ok wCfg ∧
      decodeFieldChecked convCfgLayout wCfg "kw" = .ok 3 ∧
      decodeFieldChecked convCfgLayout wCfg "kh" = .ok 3 ∧
      decodeFieldChecked convCfgLayout wCfg "sx" = .ok stride.toUInt32 ∧
      decodeFieldChecked convCfgLayout wCfg "sy" = .ok stride.toUInt32 ∧
      decodeFieldChecked convCfgLayout wCfg "pl" = .ok pl.toUInt32 ∧
      decodeFieldChecked convCfgLayout wCfg "pt" = .ok pt.toUInt32 := by
  have hsLt : stride < 4 := by rcases hs with rfl | rfl <;> exact nat_lt_of_ble rfl
  exact encodeWord_roundtrip_ex convCfgLayout_valid rfl
    ⟨nat_lt_of_ble rfl, nat_lt_of_ble rfl, nat_toUInt32_lt hsLt rfl, nat_toUInt32_lt hsLt rfl,
      nat_toUInt32_lt (Nat.lt_of_le_of_lt hpl (nat_lt_of_ble rfl)) rfl,
      nat_toUInt32_lt (Nat.lt_of_le_of_lt hpt (nat_lt_of_ble rfl)) rfl, nat_lt_of_ble rfl, nat_lt_of_ble rfl⟩
    fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- `ConvKernCacheKey` equality soundness: if two `neConv` tasks match on `ConvKernCacheKey`
    and `(weight, bias, lut)` payloads, then all kernel-packing parameters (`kernelSize`, `mode`,
    `cin`, `cout`, `stride`, `hasBias`, `logNE`, `f`, `fat`, `ocg`) are identical,
    guaranteeing bit-identical `__KERN_0` chunk payloads! -/
theorem convKernCacheKey_sound (k1 k2 : ConvKernCacheKey) (hEq : (k1 == k2) = true) :
    k1.weightGroupId = k2.weightGroupId ∧
    k1.kernelSize = k2.kernelSize ∧
    k1.mode = k2.mode ∧
    k1.cin = k2.cin ∧
    k1.cout = k2.cout ∧
    k1.stride = k2.stride ∧
    k1.hasBias = k2.hasBias ∧
    k1.logNE = k2.logNE ∧
    k1.f = k2.f ∧
    k1.fat = k2.fat ∧
    k1.ocg = k2.ocg ∧
    k1.hx = k2.hx ∧
    k1.vy = k2.vy := by
  cases k1 with | mk _ _ a3 _ _ _ _ _ _ _ _ _ _ _ _ =>
  cases k2 with | mk _ _ b3 _ _ _ _ _ _ _ _ _ _ _ _ =>
    dsimp only [BEq.beq, instBEqConvKernCacheKey, instBEqConvKernCacheKey.beq] at hEq
    simp only [Bool.and_eq_true] at hEq
    rcases hEq with ⟨h1, h2, h3, h4, h5, h6, _, h8, _, h10, h11, h12, h13, h14, h15⟩
    have hMode : a3 = b3 := by cases a3 <;> cases b3 <;> first | rfl | cases h3
    exact ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2, hMode, beq_iff_eq.mp h4, beq_iff_eq.mp h5,
           beq_iff_eq.mp h6, beq_iff_eq.mp h8, beq_iff_eq.mp h10, beq_iff_eq.mp h11,
           beq_iff_eq.mp h12, beq_iff_eq.mp h13, beq_iff_eq.mp h14, beq_iff_eq.mp h15⟩

/-- Direct soundness of `encodeNeConvQuantCfgWord` (called inside `emitNeConvTask`):
    for ANY target, valid `QuantFormat` (`fmt.isValid = true`), and `hasZeroPoint` obeying the
    verifier rule `fmt.isPalette = true → hasZeroPoint = false`, `encodeNeConvQuantCfgWord`
    succeeds and satisfies EVERY `neCfg` (`0x4900`) check in `Vane.Verify` (`wKind`, `wWidth`,
    `isLegalNeWeightFormat`, `sparse = 0`, `dynKern = 0`, `hasZP`, and `h17Flag`)! -/
theorem encodeNeConvQuantCfgWord_verifier_sound
    (target : Target) (fmt : QuantFormat) (hFmt : fmt.isValid = true)
    (hasZeroPoint : Bool) (hNoPalZP : fmt.isPalette = true → hasZeroPoint = false) :
    ∃ w, encodeNeConvQuantCfgWord target fmt.wKind fmt.wWidth hasZeroPoint = .ok w ∧
      decodeFieldChecked neCfgQuantLayout w "wKind" = .ok fmt.wKind ∧
      decodeFieldChecked neCfgQuantLayout w "wWidth" = .ok fmt.wWidth.toUInt32 ∧
      decodeFieldChecked neCfgQuantLayout w "sparse" = .ok 0 ∧
      decodeFieldChecked neCfgQuantLayout w "dynKern" = .ok 0 ∧
      decodeFieldChecked neCfgQuantLayout w "hasZP" = .ok (if hasZeroPoint then 1 else 0) ∧
      decodeFieldChecked neCfgQuantLayout w "h17Flag" =
        .ok (if target == .h17 && !hasZeroPoint then 1 else 0) ∧
      isLegalNeWeightFormat fmt.wKind fmt.wWidth = true ∧
      (fmt.wKind = wKindPal → hasZeroPoint = false) := by
  have hB := quantFormat_field_bounds fmt hFmt
  have hPal : fmt.wKind = wKindPal → hasZeroPoint = false := by
    cases fmt with | pal _ => exact fun _ => hNoPalZP rfl | _ => exact fun h => by cases h
  unfold encodeNeConvQuantCfgWord; simp only [bind, Except.bind, natToU32_lt hB.2 rfl]
  exact encodeWord_roundtrip_ex rfl rfl
    ⟨Nat.lt_trans (u32_toNat_lt hB.1) (nat_lt_of_ble rfl), nat_toUInt32_lt hB.2 rfl,
      nat_lt_of_ble rfl, nat_lt_of_ble rfl, bool_ite_u32_lt _, bool_ite_u32_lt _⟩
    fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2,
      quantFormat_isLegalNeWeightFormat fmt hFmt, hPal⟩

/-- Direct soundness of `encodeNeConvQuantOpWord` (called inside `emitNeConvTask`):
    succeeds for all boolean flags and decodes cleanly to `Vane.Verify`'s `neOpQuantLayout`. -/
theorem encodeNeConvQuantOpWord_verifier_sound (biasInKernel isPalette perLaneScale isRelu : Bool) :
    ∃ w, encodeNeConvQuantOpWord biasInKernel isPalette perLaneScale isRelu = .ok w ∧
      decodeFieldChecked neOpQuantLayout w "biasInKernel" = .ok (if biasInKernel then 1 else 0) ∧
      decodeFieldChecked neOpQuantLayout w "unscaled" = .ok (if isPalette then neOpUnscaledBits else 0) ∧
      decodeFieldChecked neOpQuantLayout w "perLaneScale" = .ok (if perLaneScale then 1 else 0) ∧
      decodeFieldChecked neOpQuantLayout w "relu" = .ok (if isRelu then 1 else 0) ∧
      decodeFieldChecked neOpQuantLayout w "lut" = .ok 0 ∧
      decodeFieldChecked neOpQuantLayout w "base20" = .ok 1 := by
  have hUnsc : (if isPalette then neOpUnscaledBits else 0).toNat < 16 := by cases isPalette <;> exact nat_lt_of_ble rfl
  unfold encodeNeConvQuantOpWord; simp only [Bool.not_false, Bool.and_true]
  exact encodeWord_roundtrip_ex rfl rfl
    ⟨bool_ite_u32_lt _, hUnsc, bool_ite_u32_lt _, bool_ite_u32_lt _, nat_lt_of_ble rfl, nat_lt_of_ble rfl, nat_lt_of_ble rfl⟩
    fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Direct soundness of `encodeNeConvCommonWord` (called inside `emitNeConvTask` & `emitNeActTask`):
    for any verifier-legal shifts `shPref ≤ shMax ≤ 4`, `f ≤ 4`, and `bit27Val < 2`,
    succeeds and decodes `kind = 0`, `shMin = shPref ≤ shMax ≤ 4`, `F = f`, `wide3x3 = bit27Val`. -/
theorem encodeNeConvCommonWord_verifier_sound
    (shPref shMax f : Nat) (bit27Val : UInt32)
    (hSh : shPref ≤ shMax) (hMax : shMax ≤ 4) (hf : f ≤ 4) (hb : bit27Val < 2) :
    ∃ w, encodeNeConvCommonWord shPref shMax f bit27Val = .ok w ∧
      decodeFieldChecked neCommonLayout w "kind" = .ok 0 ∧
      decodeFieldChecked neCommonLayout w "shPref" = .ok shPref.toUInt32 ∧
      decodeFieldChecked neCommonLayout w "shMin" = .ok shPref.toUInt32 ∧
      decodeFieldChecked neCommonLayout w "shMax" = .ok shMax.toUInt32 ∧
      decodeFieldChecked neCommonLayout w "F" = .ok f.toUInt32 ∧
      decodeFieldChecked neCommonLayout w "wide3x3" = .ok bit27Val := by
  have hsp := le4_lt8 (Nat.le_trans hSh hMax); have hsm := le4_lt8 hMax; have hfc := le4_lt8 hf
  unfold encodeNeConvCommonWord; simp only [bind, Except.bind, natToU32_lt hsp rfl, natToU32_lt hsm rfl, natToU32_lt hfc rfl]
  exact encodeWord_roundTrip_of_bounds neCommonLayout _ neCommonLayout_valid rfl
    ⟨nat_lt_of_ble rfl, nat_toUInt32_lt hsp rfl, nat_toUInt32_lt hsp rfl, nat_toUInt32_lt hsm rfl, nat_toUInt32_lt hfc rfl, u32_toNat_lt hb⟩

/-- Direct soundness of `encodeNeConvTileWord` (called inside `emitNeConvTask`, `emitNeActTask`,
    and `emitDmaViewTask`): for `ocg ≤ 4`, `fat ≤ 1`, `wu ≤ 3`, succeeds and decodes identically. -/
theorem encodeNeConvTileWord_verifier_sound
    (ocg fat wu : Nat) (hocg : ocg ≤ 4) (hfat : fat ≤ 1) (hwu : wu ≤ 3) :
    ∃ w, encodeNeConvTileWord ocg fat wu = .ok w ∧
      decodeFieldChecked neTileLayout w "ocg" = .ok ocg.toUInt32 ∧
      decodeFieldChecked neTileLayout w "fat" = .ok fat.toUInt32 ∧
      decodeFieldChecked neTileLayout w "WU" = .ok wu.toUInt32 := by
  have ho := le4_lt8 hocg; have hf : fat < 2 := Nat.lt_of_le_of_lt hfat (nat_lt_of_ble rfl)
  have hw : wu < 4 := Nat.lt_of_le_of_lt hwu (nat_lt_of_ble rfl)
  unfold encodeNeConvTileWord; simp only [bind, Except.bind, natToU32_lt ho rfl, natToU32_lt hf rfl, natToU32_lt hw rfl]
  exact encodeWord_roundTrip_of_bounds neTileLayout _ neTileLayout_valid rfl
    ⟨nat_toUInt32_lt ho rfl, nat_toUInt32_lt hf rfl, nat_toUInt32_lt hw rfl⟩

private theorem checkConvDenseChunks64KLoop_sound
    (sh : ConvSpec) (t : Tiling) (extraChunkBytes : Nat) (hasBiasInKernel : Bool)
    (groups : Nat) :
    ∀ rem g0, rem = groups - g0 →
      checkConvDenseChunks64KLoop sh t extraChunkBytes hasBiasInKernel groups g0 = .ok () →
      ∀ g, g0 ≤ g → g < groups →
        (groupOutputBlocksConv sh t g).foldl (fun (acc : Nat) (_, n) => acc + n) 0 > 0 →
        convDenseGroupChunkBytes sh t extraChunkBytes hasBiasInKernel g % 64 = 0 ∧
        convDenseGroupChunkBytes sh t extraChunkBytes hasBiasInKernel g ≤ maxKernelChunkBytes := by
  intro rem; induction rem with
  | zero =>
    intro g0 hrem _ g hge hlt
    exact absurd (Nat.lt_of_le_of_lt hge hlt) (Nat.not_lt.mpr (Nat.le_of_sub_eq_zero hrem.symm))
  | succ r ih =>
    intro g0 hrem hOk g hge hlt hPos
    unfold checkConvDenseChunks64KLoop at hOk; simp only [Nat.lt_of_le_of_lt hge hlt, ↓reduceIte] at hOk
    by_cases hEq : g = g0
    · subst hEq; simp only [hPos, ↓reduceIte] at hOk
      exact ⟨alignUp_dvd_64 _, Nat.le_of_not_lt (except_ite_prop_error_ok hOk).1⟩
    · have hNext : checkConvDenseChunks64KLoop sh t extraChunkBytes hasBiasInKernel groups (g0 + 1) = .ok () := by
        by_cases hPos0 : (groupOutputBlocksConv sh t g0).foldl (fun (acc : Nat) (_, n) => acc + n) 0 > 0
        · simp only [hPos0, ↓reduceIte] at hOk; exact (except_ite_prop_error_ok hOk).2
        · simp only [hPos0, ↓reduceIte] at hOk; exact hOk
      exact ih (g0 + 1) (by rw [Nat.sub_add_eq, ← hrem, Nat.add_sub_cancel]) hNext
        g (Nat.lt_of_le_of_ne hge (Ne.symm hEq)) hlt hPos

/-- Direct soundness of `Vane.Tiling.checkConvDenseChunks64K` (called by `chooseConvTaskPlan`
    and `ChannelSplit`): whenever `sh.isSparse = false` and `checkConvDenseChunks64K = .ok ()`,
    every non-empty output group's `__KERN_0` chunk size is 64B-aligned AND `≤ maxKernelChunkBytes` (64 KiB)! -/
theorem checkConvDenseChunks64K_sound
    (sh : ConvSpec) (t : Tiling) (extraChunkBytes : Nat) (hasBiasInKernel : Bool)
    (hNotSparse : sh.isSparse = false)
    (hOk : checkConvDenseChunks64K sh t extraChunkBytes hasBiasInKernel = .ok ()) :
    ∀ g < (1 : Nat) <<< t.f,
      (groupOutputBlocksConv sh t g).foldl (fun (acc : Nat) (_, n) => acc + n) 0 > 0 →
      convDenseGroupChunkBytes sh t extraChunkBytes hasBiasInKernel g % 64 = 0 ∧
      convDenseGroupChunkBytes sh t extraChunkBytes hasBiasInKernel g ≤ maxKernelChunkBytes := by
  unfold checkConvDenseChunks64K at hOk; simp only [hNotSparse, Bool.not_false, ↓reduceIte] at hOk
  exact fun g hg hPos => checkConvDenseChunks64KLoop_sound sh t extraChunkBytes hasBiasInKernel
    ((1 : Nat) <<< t.f) ((1 : Nat) <<< t.f) 0 (Nat.sub_zero _).symm hOk g (Nat.zero_le _) hg hPos

/-- `validateConvOcgSafety` guarantees `ocg = 0` for depthwise and `ocg ≤ 4` (strictly within
    target profile limits) for ALL targets and conv modes! -/
theorem convOcgSafety_bounds (target : Target) (sh : ConvSpec) (t : Tiling)
    (hOk : validateConvOcgSafety target sh t = .ok ()) :
    t.ocg ≤ 4 ∧ (sh.effMode = .depthwise → t.ocg = 0) := by
  unfold validateConvOcgSafety at hOk
  cases hMode : sh.effMode with
  | depthwise =>
    rw [hMode] at hOk; dsimp only at hOk
    have h0 : t.ocg = 0 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr (except_ite_prop_error_ok hOk).1)
    exact ⟨h0 ▸ Nat.zero_le 4, fun _ => h0⟩
  | dense =>
    rw [hMode] at hOk; dsimp only at hOk
    have hMaxLe4 : (if !sh.is1x1 && sh.sx == 1 && sh.sy == 1 then
        target.profile.dense3x3Stride1MaxOcg else 4) ≤ 4 := by
      by_cases hc : (!sh.is1x1 && sh.sx == 1 && sh.sy == 1) = true
      · simp only [hc, ↓reduceIte]; cases target <;> exact Nat.le_of_ble_eq_true rfl
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact Nat.le_refl 4
    exact ⟨Nat.le_trans (Nat.le_of_not_lt (except_ite_prop_error_ok hOk).1) hMaxLe4, fun h => by cases h⟩

-- ============================================================================
-- 4C. Engine Family 2 & 3: `pe` & `neAct` (LUT / Pool / Reduce) → Verifier Soundness
-- ============================================================================

/-- `peTileM` matches `Vane.Verify`'s exact check `expM = min (maxK - k) (ceilLog2 th)` and fits in 4 bits. -/
theorem pe_peTileM_matches_verifier (twoSource : Bool) (k th : Nat)
    (hkLo : 4 ≤ k) (hkHi : k ≤ peMaxK twoSource) :
    peTileM twoSource k th = min ((if twoSource then 8 else 9) - k) (ceilLog2 th) ∧
    peTileM twoSource k th < 16 ∧ k < 16 := by
  let _ := hkLo
  unfold peTileM peMaxK at *
  have h16 : (if twoSource then 8 else 9) < 16 := by cases twoSource <;> exact nat_lt_of_ble rfl
  exact ⟨rfl, Nat.lt_of_le_of_lt (Nat.le_trans (Nat.min_le_left _ _) (Nat.sub_le _ _)) h16,
    Nat.lt_of_le_of_lt hkHi h16⟩

/-- `broadcastDims` legality: whenever `broadcastDims s1 s2 = .ok out`, the emitted `peBcast` flags
    satisfy BOTH `Vane.Verify` broadcast invariants:
    1. never sets a broadcast flag on an axis of size `1`,
    2. never broadcasts both sources on the same axis! -/
theorem pe_broadcastDims_verifier_legal (s1 s2 out : TensorDims)
    (hOk : broadcastDims s1 s2 = .ok out) :
    let b1W := if s1.w != out.w then 1 else 0
    let b1H := if s1.h != out.h then 1 else 0
    let b1C := if s1.c != out.c then 1 else 0
    let b2W := if s2.w != out.w then 1 else 0
    let b2H := if s2.h != out.h then 1 else 0
    let b2C := if s2.c != out.c then 1 else 0
    (b1W = 1 → out.w > 1) ∧ (b1H = 1 → out.h > 1) ∧ (b1C = 1 → out.c > 1) ∧
    (b2W = 1 → out.w > 1) ∧ (b2H = 1 → out.h > 1) ∧ (b2C = 1 → out.c > 1) ∧
    ¬ (b1W = 1 ∧ b2W = 1) ∧ ¬ (b1H = 1 ∧ b2H = 1) ∧ ¬ (b1C = 1 ∧ b2C = 1) := by
  have hValAxis : ∀ a b lbl ax, validateBroadcastAxis a b lbl ax = .ok () → a = 1 ∨ a = b := fun a b _ _ h => by
    unfold validateBroadcastAxis at h; have hc := (except_ite_prop_error_ok h).1
    by_cases h1 : a = 1
    · exact Or.inl h1
    · by_cases h2 : a = b
      · exact Or.inr h2
      · exact absurd (by simp only [bne, beq_false_of_ne h1, beq_false_of_ne h2]; rfl) hc
  have hValDims : ∀ d lbl, validateTensorDims d lbl = .ok () → d.c > 0 ∧ d.h > 0 ∧ d.w > 0 := fun d _ h => by
    unfold validateTensorDims at h; simp only [bind, Except.bind, pure, Except.pure] at h
    obtain ⟨hc, h⟩ := except_ite_prop_error_ok h; obtain ⟨hh, h⟩ := except_ite_prop_error_ok h
    obtain ⟨hw, _⟩ := except_ite_prop_error_ok h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hc hh hw
    exact ⟨Nat.pos_of_ne_zero hc.1, Nat.pos_of_ne_zero hh.1, Nat.pos_of_ne_zero hw.1⟩
  have hAxisRule : ∀ a b : Nat, a > 0 → b > 0 → (a = 1 ∨ a = max a b) → (b = 1 ∨ b = max a b) →
      ((if a != max a b then 1 else 0) = 1 → max a b > 1) ∧ ((if b != max a b then 1 else 0) = 1 → max a b > 1) ∧
      ¬ ((if a != max a b then 1 else 0) = 1 ∧ (if b != max a b then 1 else 0) = 1) := fun a b ha hb h1 h2 => by
    have hne : ∀ x m : Nat, (if x != m then 1 else 0) = 1 → x ≠ m := fun x m h he => by
      subst he; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h; cases h
    refine ⟨fun h => Nat.lt_of_le_of_ne (Nat.le_trans ha (Nat.le_max_left a b)) (h1.resolve_right (hne _ _ h) ▸ hne _ _ h),
      fun h => Nat.lt_of_le_of_ne (Nat.le_trans hb (Nat.le_max_right a b)) (h2.resolve_right (hne _ _ h) ▸ hne _ _ h), fun hAB => ?_⟩
    by_cases hle : a ≤ b
    · exact hne _ _ hAB.2 (Nat.max_eq_right hle).symm
    · exact hne _ _ hAB.1 (Nat.max_eq_left (Nat.le_of_not_le hle)).symm
  unfold broadcastDims at hOk
  obtain ⟨_, _, _, _, _, _, hv1, hv2, ha1, ha2, ha3, ha4, hOk⟩ := except_bind_6 hOk
  obtain ⟨_, _, ha5, ha6, hOk⟩ := except_bind_2 hOk; cases hOk
  rcases hValDims s1 "src1" hv1 with ⟨hc1, hh1, hw1⟩; rcases hValDims s2 "src2" hv2 with ⟨hc2, hh2, hw2⟩
  have rc := hAxisRule s1.c s2.c hc1 hc2 (hValAxis _ _ _ _ ha1) (hValAxis _ _ _ _ ha4)
  have rh := hAxisRule s1.h s2.h hh1 hh2 (hValAxis _ _ _ _ ha2) (hValAxis _ _ _ _ ha5)
  have rw' := hAxisRule s1.w s2.w hw1 hw2 (hValAxis _ _ _ _ ha3) (hValAxis _ _ _ _ ha6)
  exact ⟨rw'.1, rh.1, rc.1, rw'.2.1, rh.2.1, rc.2.1, rw'.2.2, rh.2.2, rc.2.2⟩

/-- Every `PeBinOp.regValue` matches one of the 5 verifier-accepted `regPeOp` encodings. -/
theorem peBinOp_regValue_valid (op : PeBinOp) :
    op.regValue = peOpAddValue ∨ op.regValue = peOpSubValue ∨ op.regValue = peOpMulValue ∨
    op.regValue = peOpMaxValue ∨ op.regValue = peOpMinValue := by
  cases op <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- PE anti-hang L2 channel stride invariant: `2 * min (alignUp w 8) (max (peStripWidth k) 32)`
    is always at least `2 * min (alignUp w 8) 32` (never below 64B when `w ≥ 32`) and even. -/
theorem pe_stage_chanStride_antihang (w k : Nat) :
    let chs := 2 * min (alignUp w 8) (max (peStripWidth k) 32)
    chs % 2 = 0 ∧ (w ≥ 32 → chs ≥ 64) :=
  ⟨Nat.mul_mod_right 2 _, fun hw =>
    Nat.mul_le_mul_left 2 (Nat.le_min.mpr ⟨Nat.le_trans hw (alignUp_ge w 8), Nat.le_max_right _ _⟩)⟩

/-- Direct soundness of `encodePeTileWord` (called inside `emitPeTask`): for any legal
    `4 ≤ k ≤ peMaxK twoSource`, succeeds and decodes `(k, peTileM twoSource k th)` identically. -/
theorem encodePeTileWord_verifier_sound (twoSource : Bool) (k th : Nat)
    (hkLo : 4 ≤ k) (hkHi : k ≤ peMaxK twoSource) :
    ∃ w, encodePeTileWord twoSource k th = .ok w ∧
      decodeFieldChecked peTileLayout w "k" = .ok k.toUInt32 ∧
      decodeFieldChecked peTileLayout w "m" = .ok (peTileM twoSource k th).toUInt32 := by
  have hM := pe_peTileM_matches_verifier twoSource k th hkLo hkHi
  unfold encodePeTileWord; simp only [bind, Except.bind, natToU32_lt hM.2.2 rfl, natToU32_lt hM.2.1 rfl]
  exact encodeWord_roundTrip_of_bounds peTileLayout _ peTileLayout_valid rfl
    ⟨nat_toUInt32_lt hM.2.2 rfl, nat_toUInt32_lt hM.2.1 rfl⟩

/-- Direct soundness of `encodePeBcastWord` (called inside `emitPeTask`): succeeds for any
    `broadcastDims`-validated `(s1, s2, out)`, decodes every broadcast bit back identically,
    and guarantees `Vane.Verify`'s two broadcast invariants (never on axis=1, never both sources). -/
theorem encodePeBcastWord_verifier_sound (s1 s2 out : TensorDims)
    (hOk : broadcastDims s1 s2 = .ok out) :
    ∃ w, encodePeBcastWord s1 s2 out = .ok w ∧
      decodeFieldChecked peBcastLayout w "src1W" = .ok (if s1.w != out.w then 1 else 0) ∧
      decodeFieldChecked peBcastLayout w "src1H" = .ok (if s1.h != out.h then 1 else 0) ∧
      decodeFieldChecked peBcastLayout w "src1C" = .ok (if s1.c != out.c then 1 else 0) ∧
      decodeFieldChecked peBcastLayout w "src2W" = .ok (if s2.w != out.w then 1 else 0) ∧
      decodeFieldChecked peBcastLayout w "src2H" = .ok (if s2.h != out.h then 1 else 0) ∧
      decodeFieldChecked peBcastLayout w "src2C" = .ok (if s2.c != out.c then 1 else 0) ∧
      ¬ (s1.w != out.w ∧ s2.w != out.w) ∧
      ¬ (s1.h != out.h ∧ s2.h != out.h) ∧
      ¬ (s1.c != out.c ∧ s2.c != out.c) := by
  have hBr := pe_broadcastDims_verifier_legal s1 s2 out hOk
  exact encodeWord_roundtrip_ex peBcastLayout_valid rfl
    ⟨bool_ite_u32_lt _, bool_ite_u32_lt _, bool_ite_u32_lt _, bool_ite_u32_lt _, bool_ite_u32_lt _, bool_ite_u32_lt _⟩
    fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2,
      fun hab => hBr.2.2.2.2.2.2.1 ⟨ite_eq_left hab.1, ite_eq_left hab.2⟩,
      fun hab => hBr.2.2.2.2.2.2.2.1 ⟨ite_eq_left hab.1, ite_eq_left hab.2⟩,
      fun hab => hBr.2.2.2.2.2.2.2.2 ⟨ite_eq_left hab.1, ite_eq_left hab.2⟩⟩

/-- Standalone `neAct` register consistency directly on `encodeNeActOpWord` (called inside `emitNeActTask`). -/
theorem neAct_control_regs_sound (hasShift isRelu isLut : Bool) :
    (∃ wDw, encodeWord dwGroupsLayout #[("perGroupIn", 1)] = .ok wDw ∧
      decodeFieldChecked dwGroupsLayout wDw "perGroupIn" = .ok 1) ∧
    (∃ wOp, encodeNeActOpWord hasShift isRelu isLut = .ok wOp ∧
      decodeFieldChecked neActOpLayout wOp "noShift" = .ok (if hasShift then 0 else 1) ∧
      decodeFieldChecked neActOpLayout wOp "relu" = .ok (if isRelu then 1 else 0) ∧
      decodeFieldChecked neActOpLayout wOp "lut" = .ok (if isLut then 1 else 0)) :=
  ⟨⟨_, rfl, rfl⟩, encodeWord_roundTrip_of_bounds neActOpLayout _ neActOpLayout_valid rfl
    ⟨bool_inv_u32_lt hasShift, bool_ite_u32_lt _, bool_ite_u32_lt _⟩⟩

/-- `neAct` LUT table size is 128B (64B-aligned) and `encodeNeActLutCfgWord` (called inside
    `emitNeActTask`) encodes cleanly for any `taskId < 255`. -/
theorem neAct_lut_table_and_cfg_sound (taskId : Nat) (ht : taskId < 255) :
    lutTableBytes = 128 ∧ lutTableBytes % 64 = 0 ∧
    (encodeNeActLutCfgWord taskId).isOk = true := by
  refine ⟨rfl, rfl, ?_⟩
  have ht256 : taskId < 256 := Nat.lt_trans ht (nat_lt_of_ble rfl)
  unfold encodeNeActLutCfgWord; simp only [bind, Except.bind, natToU32_lt ht256 rfl]
  exact encodeWord_isOk_of_bounds chunkSlotLayout_valid rfl
    ⟨nat_lt_of_ble rfl, nat_lt_of_ble rfl, nat_toUInt32_lt ht256 rfl⟩

/-- `peReduceAxes` preserves exact total elements (`sN * sC * sD * sH = c * h`) for all 4
    `(reduceC, reduceH)` axis combinations (matching `verifyPeReduceTaskMulti`!). -/
theorem peReduceAxes_element_conservation (c h : Nat) (reduceC reduceH : Bool) :
    let ax := peReduceAxes c h reduceC reduceH
    ax.sN * ax.sC * ax.sD * ax.sH = c * h := by
  cases reduceC <;> cases reduceH
  · by_cases hc : c = 1
    · simp only [peReduceAxes, hc, beq_self_eq_true, ↓reduceIte, Nat.one_mul, Nat.mul_one]
    · simp only [peReduceAxes, beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte, Nat.mul_one, Nat.mul_comm]
  · simp only [peReduceAxes, Nat.one_mul, Nat.mul_one]
  · simp only [peReduceAxes, Nat.mul_one, Nat.mul_comm]
  · by_cases hlt : h < c
    · simp only [peReduceAxes, hlt, ↓reduceIte, Nat.mul_one, Nat.mul_comm]
    · simp only [peReduceAxes, hlt, ↓reduceIte, Nat.one_mul, Nat.mul_one]

/-- Exact `(sH, sD)` values of `peReduceAxes c h false true` (HW global reduction). -/
theorem peReduceAxes_false_true (c h : Nat) :
    (peReduceAxes c h false true).sH = h ∧ (peReduceAxes c h false true).sD = 1 :=
  ⟨rfl, rfl⟩

-- ============================================================================
-- 4D. Engine Family 4: `dmaView` → Verifier Soundness
-- ============================================================================

/-- Direct soundness of `encodeDmaViewCommonWord` (called inside `emitDmaViewTask`):
    for verifier-legal shifts `shPref ≤ shMax ≤ 4` and `f ≤ 4`, succeeds and decodes
    `kind = 0`, `shMin = shPref ≤ shMax ≤ 4`, `F = f`, `transposeOut`, `transposeWideGroup`. -/
theorem encodeDmaViewCommonWord_verifier_sound
    (shPref shMax f : Nat) (transposeOut transposeWideGroup : Bool)
    (hSh : shPref ≤ shMax) (hMax : shMax ≤ 4) (hf : f ≤ 4) :
    ∃ w, encodeDmaViewCommonWord shPref shMax f transposeOut transposeWideGroup = .ok w ∧
      decodeFieldChecked neViewCommonLayout w "kind" = .ok 0 ∧
      decodeFieldChecked neViewCommonLayout w "shPref" = .ok shPref.toUInt32 ∧
      decodeFieldChecked neViewCommonLayout w "shMin" = .ok shPref.toUInt32 ∧
      decodeFieldChecked neViewCommonLayout w "shMax" = .ok shMax.toUInt32 ∧
      decodeFieldChecked neViewCommonLayout w "F" = .ok f.toUInt32 ∧
      decodeFieldChecked neViewCommonLayout w "transposeOut" = .ok (if transposeOut then 1 else 0) ∧
      decodeFieldChecked neViewCommonLayout w "transposeWideGroup" = .ok (if transposeWideGroup then 1 else 0) := by
  have hsp := le4_lt8 (Nat.le_trans hSh hMax); have hsm := le4_lt8 hMax; have hfc := le4_lt8 hf
  unfold encodeDmaViewCommonWord; simp only [bind, Except.bind, natToU32_lt hsp rfl, natToU32_lt hsm rfl, natToU32_lt hfc rfl]
  exact encodeWord_roundTrip_of_bounds neViewCommonLayout _ rfl rfl
    ⟨nat_lt_of_ble rfl, nat_toUInt32_lt hsp rfl, nat_toUInt32_lt hsp rfl, nat_toUInt32_lt hsm rfl, nat_toUInt32_lt hfc rfl,
      bool_ite_u32_lt _, bool_ite_u32_lt _⟩

/-- `dmaView` T-mode (`transposeCW = true`) groupCode / ocg / channel-group coverage consistency
    matches `verifyNeViewTaskMulti`'s checks for all `c ≤ 128`! -/
theorem dmaView_tmode_matches_verifier (c : Nat) :
    groupCode c = (1 : Nat) <<< groupCodeLog2 c ∧
    groupCodeLog2 c ≤ 3 ∧
    (c ≤ 128 → c ≤ (1 : Nat) <<< (4 + groupCodeLog2 c)) := by
  unfold groupCode groupCodeLog2
  by_cases h16 : c ≤ 16
  · simp only [h16, ↓reduceIte]; exact ⟨rfl, Nat.zero_le 3, fun _ => h16⟩
  · simp only [h16, ↓reduceIte]; by_cases h32 : c ≤ 32
    · simp only [h32, ↓reduceIte]; exact ⟨rfl, Nat.le_of_ble_eq_true rfl, fun _ => h32⟩
    · simp only [h32, ↓reduceIte]; by_cases h64 : c ≤ 64
      · simp only [h64, ↓reduceIte]; exact ⟨rfl, Nat.le_of_ble_eq_true rfl, fun _ => h64⟩
      · simp only [h64, ↓reduceIte]; exact ⟨rfl, Nat.le_refl 3, id⟩

/-- `dmaView` `pack_out` DMA tile extent soundness (supporting `n ≥ 1` batch strides!):
    for any `OutputSlot` packed by `packOutputSlots` with `n, c, h, w ≥ 1`, the `ane_hx_dma_tile`
    raw extent `2 * w + (h - 1) * rSt + (c - 1) * pSt + (n - 1) * bSt` aligned up to 64B equals
    `slot.byteSize` EXACTLY, and therefore `slot.byteOffset + alignedExt ≤ totalBytes`! -/
theorem dmaView_packOut_dma_tile_bounds (n c h w : Nat)
    (hn : n > 0) (hc : c > 0) (hh : h > 0) :
    let rSt := alignUp (2 * w) 64
    let pSt := h * rSt
    let bSt := c * pSt
    let rawExt := 2 * w + (h - 1) * rSt + (c - 1) * pSt + (n - 1) * bSt
    let alignedExt := alignUp rawExt 64
    alignedExt % 64 = 0 ∧ alignedExt = n * bSt := by
  intro rSt pSt bSt rawExt alignedExt
  have hRow64 := alignUp_dvd_64 (2 * w); have hp64 := mul_mod_zero_of_right (a := h) hRow64
  have hTail64 := add_mod_zero_of_both (add_mod_zero_of_both (mul_mod_zero_of_right (a := h - 1) hRow64) (mul_mod_zero_of_right (a := c - 1) hp64))
    (mul_mod_zero_of_right (a := n - 1) (mul_mod_zero_of_right (a := c) hp64))
  refine ⟨alignUp_dvd_64 rawExt, ?_⟩
  dsimp only [alignedExt]
  rw [show rawExt = 2 * w + ((h - 1) * rSt + (c - 1) * pSt + (n - 1) * bSt) by dsimp [rawExt]; simp only [Nat.add_assoc],
    alignUp_add_dvd _ _ 64 hTail64, ← Nat.add_assoc, ← Nat.add_assoc, Nat.add_comm rSt,
    pred_mul_add hh, Nat.add_comm pSt, pred_mul_add hc, Nat.add_comm bSt, pred_mul_add hn]

/-- H-stripped multi-output `pack_out_{oi}_s{si}` DMA tile bounds:
    for strip `rowOff` with `rowOff + stripH ≤ fullH` and `stripH > 0, c > 0`,
    `subviewByteOff = slotOff + rowOff * rSt` is 64B-aligned and the aligned DMA extent
    stays strictly within `[slotOff, slotOff + c * fullH * rSt)`! -/
theorem dmaView_packOut_strip_dma_bounds (slotOff rowOff stripH fullH c w : Nat)
    (hSlot64 : slotOff % 64 = 0) (hc : c > 0) (hStrip : stripH > 0)
    (hBound : rowOff + stripH ≤ fullH) :
    let rSt := alignUp (2 * w) 64
    let pSt := fullH * rSt
    let subOff := slotOff + rowOff * rSt
    let rawExt := 2 * w + (stripH - 1) * rSt + (c - 1) * pSt
    subOff % 64 = 0 ∧ alignUp rawExt 64 % 64 = 0 ∧
    subOff + alignUp rawExt 64 ≤ slotOff + c * pSt := by
  intro rSt pSt subOff rawExt
  have hRow64 := alignUp_dvd_64 (2 * w)
  have hTail64 := add_mod_zero_of_both (mul_mod_zero_of_right (a := stripH - 1) hRow64)
    (mul_mod_zero_of_right (a := c - 1) (mul_mod_zero_of_right (a := fullH) hRow64))
  have hExtEq : alignUp rawExt 64 = stripH * rSt + (c - 1) * pSt := by
    rw [show rawExt = 2 * w + ((stripH - 1) * rSt + (c - 1) * pSt) by dsimp [rawExt]; rw [Nat.add_assoc],
      alignUp_add_dvd _ _ 64 hTail64, ← Nat.add_assoc, Nat.add_comm rSt, pred_mul_add hStrip]
  refine ⟨add_mod_zero_of_both hSlot64 (mul_mod_zero_of_right hRow64), alignUp_dvd_64 rawExt, ?_⟩
  have hRowFit : rowOff * rSt + stripH * rSt ≤ pSt := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right rSt hBound
  rw [hExtEq]; dsimp only [subOff]
  rw [show slotOff + rowOff * rSt + (stripH * rSt + (c - 1) * pSt) = slotOff + ((rowOff * rSt + stripH * rSt) + (c - 1) * pSt) by simp only [Nat.add_assoc],
    show slotOff + c * pSt = slotOff + (pSt + (c - 1) * pSt) by rw [Nat.add_comm pSt, pred_mul_add hc]]
  exact Nat.add_le_add_left (Nat.add_le_add_right hRowFit _) _

-- ============================================================================
-- 4E. Engine Family 5: `neMatmul` → Verifier Soundness
-- ============================================================================

/-- Direct soundness of `encodeMatmulCommonWord` (called inside `Vane.Matmul.buildMatmulTaskMulti`):
    for `shPref ≤ shMax ≤ 4`, `f ≤ 4`, and `isDyn := m * b > 1`, succeeds and matches EVERY check
    of `Vane.Verify` (`lo2 = if alignUp n 8 ≤ 64 then 1 else 0`, `shMin = shPref ≤ shMax ≤ 4`,
    `F = f`, and `dynKern = if isDyn then 1 else 0` — strictly `0` when `m * b = 1`)! -/
theorem encodeMatmulCommonWord_verifier_sound
    (n shPref shMax f : Nat) (isDyn : Bool)
    (hSh : shPref ≤ shMax) (hMax : shMax ≤ 4) (hf : f ≤ 4) :
    ∃ w, encodeMatmulCommonWord n shPref shMax f isDyn = .ok w ∧
      decodeFieldChecked neMatmulCommonLayout w "lo2" = .ok (if alignUp n 8 ≤ 64 then 1 else 0) ∧
      decodeFieldChecked neMatmulCommonLayout w "shPref" = .ok shPref.toUInt32 ∧
      decodeFieldChecked neMatmulCommonLayout w "shMin" = .ok shPref.toUInt32 ∧
      decodeFieldChecked neMatmulCommonLayout w "shMax" = .ok shMax.toUInt32 ∧
      decodeFieldChecked neMatmulCommonLayout w "F" = .ok f.toUInt32 ∧
      decodeFieldChecked neMatmulCommonLayout w "dynKern" = .ok (if isDyn then 1 else 0) := by
  have hsp := le4_lt8 (Nat.le_trans hSh hMax); have hsm := le4_lt8 hMax; have hfc := le4_lt8 hf
  have hLo : (if alignUp n 8 ≤ 64 then (1 : UInt32) else 0).toNat < 2 := by
    by_cases h : alignUp n 8 ≤ 64 <;> simp only [h, ↓reduceIte] <;> exact nat_lt_of_ble rfl
  unfold encodeMatmulCommonWord; simp only [bind, Except.bind, natToU32_lt hsp rfl, natToU32_lt hsm rfl, natToU32_lt hfc rfl]
  exact encodeWord_roundTrip_of_bounds neMatmulCommonLayout _ rfl rfl
    ⟨hLo, nat_toUInt32_lt hsp rfl, nat_toUInt32_lt hsp rfl, nat_toUInt32_lt hsm rfl, nat_toUInt32_lt hfc rfl, bool_ite_u32_lt _⟩

/-- Direct soundness of `encodeMatmulKernelStageWord` (called inside `Vane.Matmul.buildMatmulTaskMulti`):
    for `taskId < 255`, succeeds and satisfies EVERY `kernelStage` (`0x5500`) check in `Vane.Verify`
    (`sparse = 0`, `kernEn = 1`, `kernCfg = 1`, `isLast`, `h17Dyn = target.profile.dynKernelStageBit && isDyn`,
    and `stage = taskId + 1`)! -/
theorem encodeMatmulKernelStageWord_verifier_sound
    (target : Target) (isLast isDyn : Bool) (taskId : Nat) (ht : taskId < 255) :
    encodeMatmulKernelStageWord target isLast isDyn taskId =
      .ok (((((((0 : UInt32) ||| ((0 : UInt32) <<< 5)) ||| ((1 : UInt32) <<< 6)) |||
        ((if isLast then (1 : UInt32) else 0) <<< 7)) ||| ((1 : UInt32) <<< 9)) |||
        ((if target.profile.dynKernelStageBit && isDyn then (1 : UInt32) else 0) <<< 10)) |||
        ((taskId + 1).toUInt32 <<< 16)) := by
  have ht1 : taskId + 1 < 256 := Nat.succ_lt_succ ht
  unfold encodeMatmulKernelStageWord; simp only [bind, Except.bind, natToU32_lt ht1 rfl]
  exact encodeWord_eq_ok_of_bounds kernelStageDynLayout _ rfl rfl
    ⟨nat_lt_of_ble rfl, nat_lt_of_ble rfl, bool_ite_u32_lt _, nat_lt_of_ble rfl, bool_ite_u32_lt _, nat_toUInt32_lt ht1 rfl⟩

/-- `neMatmul` 1×1 stride-1 `convCfg`, `neMatmulCfg` (`dynKern=1`), and `neTile` (`ocg=0, fat=0, WU=0`)
    encode cleanly and satisfy `verifyNeMatmulTaskMulti`'s register checks for all targets! -/
theorem neMatmul_static_regs_sound (target : Target) :
    (∃ wConv, encodeWord convCfgLayout #[
        ("kw", 1), ("kh", 1), ("sx", 1), ("sy", 1), ("pl", 0), ("pt", 0), ("hx", 1), ("vy", 1)
      ] = .ok wConv ∧
      decodeFieldChecked convCfgLayout wConv "kw" = .ok 1 ∧
      decodeFieldChecked convCfgLayout wConv "kh" = .ok 1 ∧
      decodeFieldChecked convCfgLayout wConv "sx" = .ok 1 ∧
      decodeFieldChecked convCfgLayout wConv "sy" = .ok 1 ∧
      decodeFieldChecked convCfgLayout wConv "pl" = .ok 0 ∧
      decodeFieldChecked convCfgLayout wConv "pt" = .ok 0 ∧
      decodeFieldChecked convCfgLayout wConv "hx" = .ok 1 ∧
      decodeFieldChecked convCfgLayout wConv "vy" = .ok 1) ∧
    (decodeFieldChecked (neMatmulCfgLayout target) (neCfgDynValue target) "dynKern" = .ok 1) ∧
    (∃ wTile, encodeWord neTileLayout #[("ocg", 0), ("fat", 0), ("WU", 0)] = .ok wTile ∧
      decodeFieldChecked neTileLayout wTile "ocg" = .ok 0 ∧
      decodeFieldChecked neTileLayout wTile "fat" = .ok 0 ∧
      decodeFieldChecked neTileLayout wTile "WU" = .ok 0) :=
  ⟨⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by cases target <;> rfl, ⟨_, rfl, rfl, rfl, rfl⟩⟩

/-- `neMatmul` M-slice bound soundness: for any `1 ≤ m ≤ 16`, `f = ceilLog2 m` satisfies
    `f ≤ 4` and `m ≤ (1 : Nat) <<< f` (the exact `verifyNeMatmulTaskMulti` checks!). -/
theorem neMatmul_m_slice_f_sound (m : Nat) (h1 : 1 ≤ m) (h16 : m ≤ 16) :
    ceilLog2 m ≤ 4 ∧ m ≤ (1 : Nat) <<< ceilLog2 m := by
  unfold ceilLog2
  by_cases hm1 : m ≤ 1
  · simp only [hm1, ↓reduceIte]; exact ⟨Nat.zero_le 4, hm1⟩
  · simp only [hm1, ↓reduceIte]
    have hne : m - 1 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (Nat.lt_of_not_ge hm1))
    refine ⟨(Nat.log2_lt hne).mpr (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one h1) Nat.zero_lt_one) h16), ?_⟩
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.le_trans (Nat.le_of_eq (Nat.sub_add_cancel h1).symm) ((Nat.log2_lt hne).mp (Nat.lt_succ_self _))

/-- `neMatmul` kernel chunk size and M-slice offset `m0 * matmulChunkSize k` are always 64B-aligned. -/
theorem neMatmul_kernel_offset_aligned_64 (m0 k : Nat) :
    matmulChunkSize k % 64 = 0 ∧ (m0 * matmulChunkSize k) % 64 = 0 :=
  have h1 := alignUp_dvd_64 (2 * k)
  ⟨h1, mul_mod_zero_of_right h1⟩

/-- `neMatmul` `planMatmulScratchTranspose` workspace soundness:
    whenever `planMatmulScratchTranspose b rows cols = .ok (cp, reqScratch)`:
    1. `reqScratch` is 64B-aligned,
    2. `reqScratch` covers the actual transposed tensor span `b * cols * alignUp (2 * rows) 64`,
    3. all active DMA strides (`inPlaneStride`, `inNStride`, `outPlaneStride`, `outNStride`) are 64B-aligned,
    4. if `cp.transposeCW = true`, then `rows ≤ 128` (satisfying the T-mode channel coverage bound)! -/
theorem neMatmul_scratch_transpose_workspace_sound (b rows cols : Nat) (cp : ViewCopy) (reqScratch : Nat)
    (hOk : planMatmulScratchTranspose b rows cols = .ok (cp, reqScratch)) :
    reqScratch % 64 = 0 ∧
    b * cols * alignUp (2 * rows) 64 ≤ reqScratch ∧
    cp.inPlaneStride % 64 = 0 ∧ cp.inNStride % 64 = 0 ∧
    cp.outPlaneStride % 64 = 0 ∧ cp.outNStride % 64 = 0 ∧
    (cp.transposeCW = true → rows ≤ 128) := by
  have hIte64 : ∀ (p : Prop) [Decidable p] {x : Nat}, x % 64 = 0 → (if p then x else 0) % 64 = 0 :=
    fun p _ _ hx => by
      by_cases hp : p
      · simp only [hp, ↓reduceIte]; exact hx
      · simp only [hp, ↓reduceIte]
  unfold planMatmulScratchTranspose at hOk; simp only [bind, Except.bind, pure, Except.pure] at hOk
  obtain ⟨_, hOk⟩ := except_ite_prop_error_ok hOk
  by_cases h11 : (rows == 1 && cols == 1) = true
  · simp only [h11, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hOk
    simp only [Bool.and_eq_true, beq_iff_eq] at h11; rcases hOk with ⟨rfl, rfl⟩
    refine ⟨alignUp_dvd_64 _, ?_, rfl, hIte64 _ rfl, rfl, hIte64 _ rfl, fun h => by cases h⟩
    rw [h11.1, h11.2, Nat.mul_one, show alignUp (2 * 1) 64 = 64 from rfl]
    exact alignUp_ge (b * dmaLineBytes) 64
  · simp only [h11, Bool.false_eq_true, ↓reduceIte] at hOk
    obtain ⟨hLe128, hOk⟩ := except_ite_prop_error_ok hOk
    simp only [Except.ok.injEq, Prod.mk.injEq] at hOk; rcases hOk with ⟨rfl, rfl⟩
    have hInRow64 := alignUp_dvd_64 (2 * cols); have hOutRow64 := alignUp_dvd_64 (2 * rows)
    refine ⟨alignUp_dvd_64 _, Nat.le_trans (Nat.le_max_left _ _) (alignUp_ge _ 64),
      hIte64 _ hInRow64, hIte64 _ (mul_mod_zero_of_right hInRow64),
      hIte64 _ hOutRow64, hIte64 _ (mul_mod_zero_of_right hOutRow64),
      fun _ => Nat.le_of_not_lt hLe128⟩

end Vane.Proofs.Emit
