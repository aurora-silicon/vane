module

public import Vane.Backend.ValidateNeAct
import all Vane.Backend.ValidateDag
import Vane.Proofs.BackendNeAct
import Vane.Proofs.ProofHelpers
import Vane.Proofs.BackendDag.Conv
import Vane.Proofs.BackendDag.Matmul
import Vane.Proofs.BackendDag.Pool
import Vane.Proofs.BackendDag.Reduce
import Vane.Proofs.BackendDag.View
import Vane.Proofs.BackendDag.Shared
public import Vane.Proofs.BackendDag.Core.NeNorm
import Vane.Proofs.BackendDag.Core

public section

/-!
# BackendDag `SingleOp`

Shared single-op task soundness (`validateDagPeOpTask_sound`, `validateDagPeChainTask_sound`, `validateDagNeActTask_sound`, `validateDagTwoSrcTask_sound`) and `validateDagStep_sound`.
-/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify
open Vane.Lut Vane.Pe Vane.Pool Vane.IR Vane.Ane Vane.Spec Vane.Spec.Machine
open Vane.Backend.ValidatePe Vane.Backend.ValidateNeAct Vane.Backend.ValidateDag
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 2. Shared Single-Op Task Soundness & `validateDagStep_sound`
-- ============================================================================

/-- Shared soundness for `.peAbs` and `.peSquare` tasks (used by both unstripped and H-stripped validators). -/
theorem validateDagPeOpTask_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {dims : TensorDims} {totalTasks taskId : Nat}
    {task : DecodedTask} {srcReg dst : MemRegion}
    {stages : List L2Range} {st : ProgState} {t : Tensor UInt16 dims}
    {opVal : UInt32} {uop : UnaryOp} {m1 m3 : String} {m2 : UInt32 → String} {m4 : DecodedWrite → String}
    (hOp : (opVal = peOpAbsValue ∧ uop = .abs) ∨ (opVal = peOpSquareValue ∧ uop = .square))
    (hNodupB : decide (task.writes.map (·.byteAddr)).toList.Nodup = true)
    (hPos : 0 < dims.c ∧ 0 < dims.h ∧ 0 < dims.w)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg dims t)
    (hBody :
      (do
        guardOk (classifyTask task == TaskKind.peOp) m1
        let peComW ← Machine.reg task.writes regPeCommon "peCommon"
        let mode ← decodeFieldChecked peCommonLayout peComW "mode"
        guardOk (mode == peCommonOneSrcValue) (m2 mode)
        let wOp ← requireSome (task.writes.find? (fun w : DecodedWrite => w.byteAddr == regPeOp)) m3
        guardOk (wOp.value == opVal) (m4 wOp)
        validateDagOneSrc info out0 task.writes Machine.knownRegs false dims srcReg taskId) = .ok (dst, stages)) :
    ∃ st',
      Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      RegionValid dst dims ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst dims (fun ch r col => peF16Unary uop (t ch r col)) ∧
      OutputsPreservedOutside out0 dst dims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst dims liveReg liveD = true →
        (liveReg.target = .l2 → ∀ r ∈ stages,
          r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  refine eguardKind hBody fun hCls hB1 =>
    bd_ebind2 hB1 fun _ _ hPeComReg hModeDec hB2 =>
    eguardBeq hB2 fun hModeEq hB3 =>
    ereqSome hB3 fun _ hOpFind hB4 =>
    eguardBeq hB4 fun hOpVal hOne => ?_
  clear hBody hB1 hB2 hB3 hB4
  obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
    validateDagOneSrc_sound hPos hOuts hSrcM hOne (peF16Unary uop)
  refine ⟨st', ?_, hDstV, hOuts', hDstM, hOutPres, hFrame⟩
  clear hDstV hOuts' hDstM hOutPres hFrame hOne hPos hOuts hSrcM
  unfold Machine.stepTask; dsimp only
  apply except_not_eq_ok hNodupB; rw [hCls]; dsimp only
  apply except_bind_eq_ok hPeComReg; apply except_bind_eq_ok hModeDec
  rw [hModeEq, show (peCommonOneSrcValue == peCommonTwoSrcValue) = false from rfl, bne_self_eq_false]
  rw [hOpFind]; dsimp only
  rcases hOp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hOpVal, beq_self_eq_true]; exact hStep
  · rw [hOpVal, show (peOpSquareValue == peOpAbsValue) = false from rfl, beq_self_eq_true]; exact hStep

/-- Shared soundness for `.peChain` tasks (used by both unstripped and H-stripped validators). -/
theorem validateDagPeChainTask_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {dims : TensorDims} {totalTasks taskId : Nat}
    {inScale bias scale : Option UInt16}
    {task : DecodedTask} {srcReg dst : MemRegion}
    {stages : List L2Range} {st : ProgState} {t : Tensor UInt16 dims}
    {m1 m4 : String} {m2 : UInt32 → String} {m3 : DecodedWrite → String}
    (hNodupB : decide (task.writes.map (·.byteAddr)).toList.Nodup = true)
    (hPos : 0 < dims.c ∧ 0 < dims.h ∧ 0 < dims.w)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg dims t)
    (hBody :
      (do
        guardOk (classifyTask task == TaskKind.peOp) m1
        let peComW ← Machine.reg task.writes regPeCommon "peCommon"
        let mode ← decodeFieldChecked peCommonLayout peComW "mode"
        guardOk (mode == peCommonOneSrcValue) (m2 mode)
        requireNone (task.writes.find? (fun w : DecodedWrite => w.byteAddr == regPeOp)) m3
        guardOk (inScale.isSome || bias.isSome || scale.isSome) m4
        checkChainReg task.writes regPeInScale inScale "peInScale"
        checkChainReg task.writes regPeBias bias "peBias"
        checkChainReg task.writes regPeScale scale "peScale"
        validateDagOneSrc info out0 task.writes Machine.chainRegs false dims srcReg taskId) = .ok (dst, stages)) :
    ∃ st',
      Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      RegionValid dst dims ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst dims (fun ch r col => evalDagUnaryOp (.peChain inScale bias scale) (t ch r col)) ∧
      OutputsPreservedOutside out0 dst dims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst dims liveReg liveD = true →
        (liveReg.target = .l2 → ∀ r ∈ stages,
          r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  refine eguardKind hBody fun hCls hB1 =>
    bd_ebind2 hB1 fun _ _ hPeComReg hModeDec hB2 =>
    eguardBeq hB2 fun hModeEq hB3 =>
    bd_ebind hB3 fun _ hNoOpR hB4 =>
    eguard hB4 fun hAnyC hB5 =>
    bd_ebind3 hB5 fun _ _ _ hInS hBias hScale hOne => ?_
  have hNoOp := requireNone_ok_dag hNoOpR
  clear hBody hB1 hB2 hB3 hB4 hB5 hNoOpR
  have hNotAllNone :
      ((inScale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h)).isNone &&
       (bias.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h)).isNone &&
       (scale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h)).isNone) = false := by
    cases inScale <;> cases bias <;> cases scale <;> first | rfl | cases hAnyC
  obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
    validateDagOneSrc_sound hPos hOuts hSrcM hOne
      (peF16Chain
        (inScale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h))
        (bias.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h))
        (scale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h)))
  refine ⟨st', ?_, hDstV, hOuts', hDstM, hOutPres, hFrame⟩
  clear hDstV hOuts' hDstM hOutPres hFrame hOne hPos hOuts hSrcM hAnyC
  unfold Machine.stepTask; dsimp only
  apply except_not_eq_ok hNodupB; rw [hCls]; dsimp only
  apply except_bind_eq_ok hPeComReg; apply except_bind_eq_ok hModeDec
  rw [hModeEq, show (peCommonOneSrcValue == peCommonTwoSrcValue) = false from rfl, bne_self_eq_false]
  rw [hNoOp]; dsimp only
  apply except_bind_eq_ok (checkChainReg_sound_dag hInS)
  apply except_bind_eq_ok (checkChainReg_sound_dag hBias)
  apply except_bind_eq_ok (checkChainReg_sound_dag hScale)
  exact except_ite_false_eq_ok hNotAllNone hStep

private def NeActMode (hwx : ByteArray) (info : HwxInfo) (totalTasks taskId : Nat)
    (task : DecodedTask) (st st' : ProgState) (noShift relu lut scaleVal : UInt32) : Prop :=
  (lut = 0 ∧ noShift = 1 ∧ scaleVal = fp16OneBits ∧
    ((relu = 0 ∧ Machine.stepOneSrc info task.writes Machine.neActRegs true neNorm st = .ok st') ∨
     (relu = 1 ∧ Machine.stepOneSrc info task.writes Machine.neActRegs true neRelu st = .ok st'))) ∨
  (lut = 1 ∧ relu = 0 ∧ ∃ (expPreScale : UInt16) (tbl : Machine.LutTable),
    scaleVal.toUInt16 = expPreScale ∧ Machine.neIsFiniteNorm expPreScale = true ∧
    Machine.decodeLutTableAt hwx info task.writes taskId (taskId + 1 == totalTasks) = .ok tbl ∧
    ((noShift = 1 ∧ Machine.stepOneSrc info task.writes Machine.neActLutRegs true (fun u => tbl.eval expPreScale none u false) st = .ok st') ∨
     (noShift = 0 ∧ ∃ (seW se sbW sb : UInt32) (expShift : UInt16),
      Machine.reg task.writes regNeActShiftEn "neActShiftEn" = .ok seW ∧
      decodeFieldChecked neActShiftEnLayout seW "enable" = .ok se ∧ se = 1 ∧
      Machine.reg task.writes regScalarBias "scalarBias" = .ok sbW ∧
      decodeFieldChecked scalarBiasLayout sbW "val" = .ok sb ∧
      sb.toUInt16 = expShift ∧ Machine.neIsFiniteNorm expShift = true ∧
      Machine.stepOneSrc info task.writes Machine.neActLutShiftRegs true (fun u => tbl.eval expPreScale (some expShift) u false) st = .ok st')))

private theorem stepTask_neAct_of_mode {hwx : ByteArray} {info : HwxInfo} {totalTasks taskId : Nat}
    {task : DecodedTask} {st st' : ProgState}
    {dwW pgi ncW kind wide ntW ocg opW noShift relu lut scW scaleVal : UInt32}
    (hNodup : (task.writes.map (·.byteAddr)).toList.Nodup)
    (hCls : classifyTask task = TaskKind.neAct)
    (hDwReg : Machine.reg task.writes regDwGroups "dwGroups" = .ok dwW)
    (hDwDec : decodeFieldChecked dwGroupsLayout dwW "perGroupIn" = .ok pgi) (hPgi : pgi = 1)
    (hNcReg : Machine.reg task.writes regNeCommon "neCommon" = .ok ncW)
    (hKindDec : decodeFieldChecked neCommonLayout ncW "kind" = .ok kind)
    (hWideDec : decodeFieldChecked neCommonLayout ncW "wide3x3" = .ok wide)
    (hNcOk : kind = 0 ∧ wide = 0)
    (hNtReg : Machine.reg task.writes regNeTile "neTile" = .ok ntW)
    (hOcgDec : decodeFieldChecked neTileLayout ntW "ocg" = .ok ocg) (hOcg : ocg = 0)
    (hOpReg : Machine.reg task.writes regNeOp "neOp" = .ok opW)
    (hNoShDec : decodeFieldChecked neActOpLayout opW "noShift" = .ok noShift)
    (hReluDec : decodeFieldChecked neActOpLayout opW "relu" = .ok relu)
    (hLutDec : decodeFieldChecked neActOpLayout opW "lut" = .ok lut)
    (hScReg : Machine.reg task.writes regNeScale "neScale" = .ok scW)
    (hScDec : decodeFieldChecked neScaleLayout scW "val" = .ok scaleVal)
    (hMode : NeActMode hwx info totalTasks taskId task st st' noShift relu lut scaleVal) :
    Machine.stepTask hwx info totalTasks taskId task st = .ok st' := by
  unfold Machine.stepTask; dsimp only
  apply except_not_eq_ok (decide_eq_true hNodup); rw [hCls]; dsimp only
  apply except_bind_eq_ok hDwReg; apply except_bind_eq_ok hDwDec; apply except_bne_eq_ok hPgi
  apply except_bind_eq_ok hNcReg; apply except_bind_eq_ok hKindDec; apply except_bind_eq_ok hWideDec
  apply except_ite_false_eq_ok (by rw [hNcOk.1, hNcOk.2, bne_self_eq_false, Bool.or_self])
  apply except_bind_eq_ok hNtReg; apply except_bind_eq_ok hOcgDec; apply except_bne_eq_ok hOcg
  apply except_bind_eq_ok hOpReg; apply except_bind_eq_ok hNoShDec; apply except_bind_eq_ok hReluDec; apply except_bind_eq_ok hLutDec
  rcases hMode with ⟨hLut0, hNoSh, hSc, hP⟩ | ⟨hLut1, hRelu0, _, _, hScEq, hScFin, hLutTbl, hL⟩
  · apply except_ite_false_eq_ok (by rw [hLut0, show ((0 : UInt32) == 1) = false from rfl, Bool.and_false])
    apply except_bind_eq_ok hScReg; apply except_bind_eq_ok hScDec
    rcases hP with ⟨hR0, hStep⟩ | ⟨hR1, hStep⟩
    · simp only [hLut0, hR0, beq_self_eq_true, Bool.and_self, ↓reduceIte]; exact except_bne_eq_ok hNoSh (except_bne_eq_ok hSc hStep)
    · simp only [hLut0, hR1, beq_self_eq_true, show ((1 : UInt32) == 0) = false from rfl, Bool.and_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
      exact except_bne_eq_ok hNoSh (except_bne_eq_ok hSc hStep)
  · apply except_ite_false_eq_ok (by rw [hRelu0]; rfl)
    apply except_bind_eq_ok hScReg; apply except_bind_eq_ok hScDec
    simp only [hLut1, hRelu0, hScEq, show ((1 : UInt32) == 0) = false from rfl, beq_self_eq_true, Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
    apply except_not_eq_ok hScFin; apply except_bind_eq_ok hLutTbl
    rcases hL with ⟨hNoSh, hStep⟩ | ⟨hNoSh, _, _, _, _, _, hSeR, hSeD, hSe1, hSbR, hSbD, hSbEq, hSbFin, hStep⟩
    · rw [hNoSh, beq_self_eq_true]; exact hStep
    · rw [hNoSh, show ((0 : UInt32) == 1) = false from rfl]
      apply except_bind_eq_ok hSeR; apply except_bind_eq_ok hSeD; apply except_bne_eq_ok hSe1
      apply except_bind_eq_ok hSbR; apply except_bind_eq_ok hSbD; rw [hSbEq]; exact except_not_eq_ok hSbFin hStep

/-- Shared soundness for `.neAct` tasks (copy via `.neView` or `.neAct`, `relu`, LUT, and LUT+shift),
    used by both unstripped (`BackendDag`) and H-stripped (`BackendStripDag`) validators. -/
theorem validateDagNeActTask_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {dims : TensorDims} {totalTasks taskId : Nat} {actOp : NeActOpDesc}
    {task : DecodedTask} {srcReg dst : MemRegion}
    {stages : List L2Range} {st : ProgState} {t : Tensor UInt16 dims}
    {k : UInt32 → UInt32 → UInt32 → UInt32 → Except String (MemRegion × List L2Range)}
    {k2 : UInt32 → Option UInt16 → Except String (MemRegion × List L2Range)}
    {expRelu : UInt32}
    {m1 m3 : String} {m2 m4 m6 m10 m11 m12 : UInt32 → String}
    {m5 : UInt32 → UInt32 → UInt32 → String}
    {m7 : UInt32 → UInt32 → String} {m8 m13 : UInt16 → UInt32 → String}
    {m9 : Machine.LutTable → Machine.LutTable → String}
    (hNodupB : decide (task.writes.map (·.byteAddr)).toList.Nodup = true)
    (hPos : 0 < dims.c ∧ 0 < dims.h ∧ 0 < dims.w)
    (hOpV : actOp.Valid)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg dims t)
    (hCopy : (actOp == .copy && classifyTask task == .neView) = true →
      validateDagNeViewCopy info out0 task.writes dims srcReg taskId = .ok (dst, stages))
    (hMain : (actOp == .copy && classifyTask task == .neView) = false →
      (do
        guardOk (classifyTask task == TaskKind.neAct) m1
        let dwWord ← Machine.reg task.writes regDwGroups "dwGroups"
        let perGroupIn ← decodeFieldChecked dwGroupsLayout dwWord "perGroupIn"
        guardOk (perGroupIn == 1) (m2 perGroupIn)
        let neComWord ← Machine.reg task.writes regNeCommon "neCommon"
        let kind ← decodeFieldChecked neCommonLayout neComWord "kind"
        let wide3x3 ← decodeFieldChecked neCommonLayout neComWord "wide3x3"
        guardOk (kind == 0 && wide3x3 == 0) m3
        let neTileWord ← Machine.reg task.writes regNeTile "neTile"
        let ocg ← decodeFieldChecked neTileLayout neTileWord "ocg"
        guardOk (ocg == 0) (m4 ocg)
        let neOpWord ← Machine.reg task.writes regNeOp "neOp"
        let noShift ← decodeFieldChecked neActOpLayout neOpWord "noShift"
        let relu ← decodeFieldChecked neActOpLayout neOpWord "relu"
        let lut ← decodeFieldChecked neActOpLayout neOpWord "lut"
        let neScaleWord ← Machine.reg task.writes regNeScale "neScale"
        let scaleVal ← decodeFieldChecked neScaleLayout neScaleWord "val"
        k noShift relu lut scaleVal) = .ok (dst, stages))
    (hNone : ∀ noShift relu lut scaleVal, expectedLutConfig? actOp = none →
      k noShift relu lut scaleVal = .ok (dst, stages) →
      (do
        guardOk (noShift == 1 && lut == 0 && relu == expRelu) (m5 noShift lut relu)
        guardOk (scaleVal == fp16OneBits) (m6 scaleVal)
        validateDagOneSrc info out0 task.writes Machine.neActRegs true dims srcReg taskId) = .ok (dst, stages))
    (hLut : ∀ noShift relu lut scaleVal expTbl expPreScale expShift?,
      expectedLutConfig? actOp = some (expTbl, expPreScale, expShift?) →
      k noShift relu lut scaleVal = .ok (dst, stages) →
      (do
        guardOk (lut == 1 && relu == 0) (m7 lut relu)
        guardOk (scaleVal.toUInt16 == expPreScale && Machine.neIsFiniteNorm expPreScale) (m8 expPreScale scaleVal)
        let tbl ← Machine.decodeLutTableAt hwx info task.writes taskId (taskId + 1 == totalTasks)
        guardOk (tbl == expTbl) (m9 tbl expTbl)
        k2 noShift expShift?) = .ok (dst, stages))
    (hLutNone : ∀ noShift, k2 noShift none = .ok (dst, stages) →
      (do
        guardOk (noShift == 1) (m10 noShift)
        validateDagOneSrc info out0 task.writes Machine.neActLutRegs true dims srcReg taskId) = .ok (dst, stages))
    (hLutShift : ∀ noShift expShift, k2 noShift (some expShift) = .ok (dst, stages) →
      (do
        guardOk (noShift == 0) (m11 noShift)
        let shiftEnWord ← Machine.reg task.writes regNeActShiftEn "neActShiftEn"
        let shiftEn ← decodeFieldChecked neActShiftEnLayout shiftEnWord "enable"
        guardOk (shiftEn == 1) (m12 shiftEn)
        let sbWord ← Machine.reg task.writes regScalarBias "scalarBias"
        let sbVal ← decodeFieldChecked scalarBiasLayout sbWord "val"
        guardOk (sbVal.toUInt16 == expShift && Machine.neIsFiniteNorm expShift) (m13 expShift sbVal)
        validateDagOneSrc info out0 task.writes Machine.neActLutShiftRegs true dims srcReg taskId) = .ok (dst, stages))
    (hReluVal : (actOp = .copy → expRelu = 0) ∧ (actOp = .relu → expRelu = 1)) :
    ∃ st',
      Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      RegionValid dst dims ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst dims (fun ch r col => actOp.eval (t ch r col)) ∧
      OutputsPreservedOutside out0 dst dims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst dims liveReg liveD = true →
        (liveReg.target = .l2 → ∀ r ∈ stages,
          r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  cases hCV : (actOp == .copy && classifyTask task == .neView) with
  | true =>
    have hBody := hCopy hCV
    simp only [Bool.and_eq_true] at hCV
    have hActCopy : actOp = .copy := by
      cases actOp <;> first | rfl | exact absurd hCV.1 Bool.false_ne_true
    subst hActCopy
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNeViewCopy_sound hPos hOuts hSrcM hBody
    have hClsV := taskKind_eq_of_beq hCV.2
    exact ⟨st', by rw [stepTask_of_nodup hNodupB, hClsV]; exact hStep, hDstV, hOuts', hDstM, hOutPres, hFrame⟩
  | false =>
    have hBody := hMain hCV; clear hCopy hMain hCV
    refine eguardKind hBody fun hCls hB1 =>
      bd_ebind2 hB1 fun _ _ hDwReg hDwDec hB2 =>
      eguardBeq hB2 fun hPgi hB3 =>
      bd_ebind3 hB3 fun _ _ _ hNcReg hKindDec hWideDec hB4 =>
      eguard hB4 fun hNcOk hB5 =>
      bd_ebind2 hB5 fun _ _ hNtReg hOcgDec hB6 =>
      eguardBeq hB6 fun hOcg hB7 =>
      bd_ebind6 hB7 fun _ noShift relu lut _ scaleVal hOpReg hNoShDec hReluDec hLutDec hScReg hScDec hK => ?_
    clear hBody hB1 hB2 hB3 hB4 hB5 hB6 hB7
    simp only [Bool.and_eq_true, beq_iff_eq] at hNcOk
    obtain ⟨st', hDstV, hOuts', hDstM, hOutPres, hFrame, hMode⟩ :
        ∃ st', RegionValid dst dims ∧ (∃ y', st'.outputs = #[(out0, y')]) ∧
          RegionMatches st' dst dims (fun ch r col => actOp.eval (t ch r col)) ∧
          OutputsPreservedOutside out0 dst dims st st' ∧ FramePred dst dims stages st st' ∧
          NeActMode hwx info totalTasks taskId task st st' noShift relu lut scaleVal := by
      cases hExp : expectedLutConfig? actOp with
      | none =>
        have hB := hNone _ _ _ _ hExp hK; clear hNone hLut hLutNone hLutShift hK
        refine eguard hB fun hBits hB1 => eguardBeq hB1 fun hSc hOne => ?_; clear hB hB1
        simp only [Bool.and_eq_true, beq_iff_eq] at hBits; rcases hBits with ⟨⟨hNoSh, hLut0⟩, hReluEq⟩
        cases hop : actOp with
        | copy =>
          obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ := validateDagOneSrc_sound hPos hOuts hSrcM hOne neNorm
          exact ⟨st', hDstV, hOuts', hDstM, hOutPres, hFrame, Or.inl ⟨hLut0, hNoSh, hSc, Or.inl ⟨hReluEq.trans (hReluVal.1 hop), hStep⟩⟩⟩
        | relu =>
          obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ := validateDagOneSrc_sound hPos hOuts hSrcM hOne neRelu
          exact ⟨st', hDstV, hOuts', hDstM, hOutPres, hFrame, Or.inl ⟨hLut0, hNoSh, hSc, Or.inr ⟨hReluEq.trans (hReluVal.2 hop), hStep⟩⟩⟩
        | relu6 | clip _ _ | abs | sign | threshold _ | thresholdedRelu _ | clampMax _ | clampMin _
        | generalLut _ _ _ => rw [hop] at hExp; cases hExp
      | some cfg =>
        rcases cfg with ⟨expTbl, expPreScale, expShift?⟩
        have hB := hLut _ _ _ _ expTbl expPreScale expShift? hExp hK; clear hNone hLut hK hReluVal
        refine eguard hB fun hBits hB1 => eguard hB1 fun hSc hB2 =>
          bd_ebind hB2 fun tbl hLutTbl hB3 => eguardBeq hB3 fun hTblEq hK2 => ?_
        clear hB hB1 hB2 hB3; subst hTblEq
        simp only [Bool.and_eq_true, beq_iff_eq] at hBits hSc; rcases hBits with ⟨hLut1, hRelu0⟩; rcases hSc with ⟨hScEq, hScFin⟩
        cases hSh : expShift? with
        | none =>
          refine eguardBeq (hLutNone _ (hSh ▸ hK2)) fun hNoSh hOne => ?_; clear hLutNone hLutShift hK2
          obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ := validateDagOneSrc_sound hPos hOuts hSrcM hOne (fun u => tbl.eval expPreScale none u false)
          rw [show (fun ch r col => tbl.eval expPreScale none (t ch r col) false) = _ from funext fun ch => funext fun r => funext fun col => lutTable_eval_eq_op hOpV (hSh ▸ hExp) (t ch r col)] at hDstM
          exact ⟨st', hDstV, hOuts', hDstM, hOutPres, hFrame, Or.inr ⟨hLut1, hRelu0, expPreScale, tbl, hScEq, hScFin, hLutTbl, Or.inl ⟨hNoSh, hStep⟩⟩⟩
        | some expShift =>
          have hB := hLutShift _ expShift (hSh ▸ hK2); clear hLutNone hLutShift hK2
          refine eguardBeq hB fun hNoSh hB1 => bd_ebind2 hB1 fun _ _ hSeR hSeD hB2 => eguardBeq hB2 fun hSe1 hB3 =>
            bd_ebind2 hB3 fun _ _ hSbR hSbD hB4 => eguard hB4 fun hSb hOne => ?_; clear hB hB1 hB2 hB3 hB4
          simp only [Bool.and_eq_true, beq_iff_eq] at hSb; rcases hSb with ⟨hSbEq, hSbFin⟩
          obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ := validateDagOneSrc_sound hPos hOuts hSrcM hOne (fun u => tbl.eval expPreScale (some expShift) u false)
          rw [show (fun ch r col => tbl.eval expPreScale (some expShift) (t ch r col) false) = _ from funext fun ch => funext fun r => funext fun col => lutTable_eval_eq_op hOpV (hSh ▸ hExp) (t ch r col)] at hDstM
          exact ⟨st', hDstV, hOuts', hDstM, hOutPres, hFrame, Or.inr ⟨hLut1, hRelu0, expPreScale, tbl, hScEq, hScFin, hLutTbl, Or.inr ⟨hNoSh, _, _, _, _, expShift, hSeR, hSeD, hSe1, hSbR, hSbD, hSbEq, hSbFin, hStep⟩⟩⟩
    exact ⟨st', stepTask_neAct_of_mode (of_decide_eq_true hNodupB) hCls hDwReg hDwDec hPgi hNcReg hKindDec hWideDec hNcOk hNtReg hOcgDec hOcg hOpReg hNoShDec hReluDec hLutDec hScReg hScDec hMode, hDstV, hOuts', hDstM, hOutPres, hFrame⟩

/-- Shared soundness for `.binary` PE two-source tasks (used by both unstripped and H-stripped validators). -/
theorem validateDagTwoSrcTask_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {dx dz dout : TensorDims} {binOp : PeBinOp} {rev : Bool}
    {totalTasks taskId : Nat} {task : DecodedTask}
    {xReg zReg dst : MemRegion} {stages : List L2Range} {st : ProgState}
    {tx : Tensor UInt16 dx} {tz : Tensor UInt16 dz}
    {m1 : String} {m2 : UInt32 → String}
    (hNodupB : decide (task.writes.map (·.byteAddr)).toList.Nodup = true)
    (hOutPos : 0 < dout.c ∧ 0 < dout.h ∧ 0 < dout.w)
    (hbx : BcastValid dx dout) (hbz : BcastValid dz dout)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hxM : RegionMatches st xReg dx tx) (hzM : RegionMatches st zReg dz tz)
    (hBody :
      (do
        guardOk (classifyTask task == TaskKind.peOp) m1
        let peComW ← Machine.reg task.writes regPeCommon "peCommon"
        let mode ← decodeFieldChecked peCommonLayout peComW "mode"
        guardOk (mode == peCommonTwoSrcValue) (m2 mode)
        validateDagTwoSrc info out0 task.writes binOp rev dx dz dout xReg zReg taskId) = .ok (dst, stages)) :
    ∃ st',
      Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      RegionValid dst dout ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst dout (fun ch r col =>
        let a := tx.bget hbx ch r col; let b := tz.bget hbz ch r col
        if rev then peF16Binary (peBinOpToMachine binOp) b a
        else peF16Binary (peBinOpToMachine binOp) a b) ∧
      OutputsPreservedOutside out0 dst dout st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst dout liveReg liveD = true →
        (liveReg.target = .l2 → ∀ r ∈ stages,
          r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  refine eguardKind hBody fun hCls hB1 =>
    bd_ebind2 hB1 fun _ _ hPeComReg hModeDec hB2 =>
    eguardBeq hB2 fun hModeEq hTwo => ?_
  clear hBody hB1 hB2
  obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
    validateDagTwoSrc_sound hOutPos hbx hbz hOuts hxM hzM hTwo
  refine ⟨st', ?_, hDstV, hOuts', hDstM, hOutPres, hFrame⟩
  clear hDstV hOuts' hDstM hOutPres hFrame hTwo hOutPos hbx hbz hOuts hxM hzM
  unfold Machine.stepTask; dsimp only
  apply except_not_eq_ok hNodupB; rw [hCls]; dsimp only
  apply except_bind_eq_ok hPeComReg; apply except_bind_eq_ok hModeDec
  rw [hModeEq, beq_self_eq_true]; exact hStep

private inductive DagNodeTaskPost (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface)
    (totalTasks taskId : Nat) (sEnv : List (ValueId × TensorDims)) (vEnv : DagEnv)
    (nd : DagAneNode) (task : DecodedTask) (dst : MemRegion) (stages : List L2Range)
    (st : ProgState) : Prop where
  | mk (outT : Tensor UInt16 nd.outDims) (st' : ProgState)
      (hFreshS : lookupShape sEnv nd.outId = none)
      (hEval : evalDagNode vEnv nd = some ((nd.outId, ⟨nd.outDims, outT⟩) :: vEnv))
      (hStep : Machine.stepTask hwx info totalTasks taskId task st = .ok st')
      (hDstV : RegionValid dst nd.outDims) (hOuts' : ∃ y, st'.outputs = #[(out0, y)])
      (hDstM : RegionMatches st' dst nd.outDims outT) (hNorm : TensorNormed nd.outDims outT)
      (hOutPres : OutputsPreservedOutside out0 dst nd.outDims st st')
      (hFrame : FramePred dst nd.outDims stages st st')

section NodeTask
variable {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks taskId : Nat}
  {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv} {nd : DagAneNode} {task : DecodedTask}
  {dst : MemRegion} {stages : List L2Range} {st : ProgState}

private theorem mkNodePost {outT : Tensor UInt16 nd.outDims}
    (hFreshS : lookupShape sEnv nd.outId = none)
    (hEval : evalDagNode vEnv nd = some ((nd.outId, ⟨nd.outDims, outT⟩) :: vEnv))
    (hNorm : TensorNormed nd.outDims outT)
    (hCore : ∃ st', Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      RegionValid dst nd.outDims ∧ (∃ y, st'.outputs = #[(out0, y)]) ∧
      RegionMatches st' dst nd.outDims outT ∧ OutputsPreservedOutside out0 dst nd.outDims st st' ∧ FramePred dst nd.outDims stages st st') :
    DagNodeTaskPost hwx info out0 totalTasks taskId sEnv vEnv nd task dst stages st := by
  rcases hCore with ⟨st', hS, hV, hO, hM, hP, hF⟩; exact ⟨outT, st', hFreshS, hEval, hS, hV, hO, hM, hNorm, hP, hF⟩

private theorem mkKindPost {outT : Tensor UInt16 nd.outDims} {stepM : Except String ProgState}
    (hFreshS : lookupShape sEnv nd.outId = none)
    (hEval : evalDagNode vEnv nd = some ((nd.outId, ⟨nd.outDims, outT⟩) :: vEnv))
    (hNorm : TensorNormed nd.outDims outT) (hStepEq : Machine.stepTask hwx info totalTasks taskId task st = stepM)
    (hCore : RegionValid dst nd.outDims ∧ ∃ st', stepM = .ok st' ∧ (∃ y, st'.outputs = #[(out0, y)]) ∧
      RegionMatches st' dst nd.outDims outT ∧ OutputsPreservedOutside out0 dst nd.outDims st st' ∧ FramePred dst nd.outDims stages st st') :
    DagNodeTaskPost hwx info out0 totalTasks taskId sEnv vEnv nd task dst stages st := by
  rcases hCore with ⟨hV, st', hS, hO, hM, hP, hF⟩; exact ⟨outT, st', hFreshS, hEval, hStepEq.trans hS, hV, hO, hM, hNorm, hP, hF⟩

private theorem mkKindPostN {outT : Tensor UInt16 nd.outDims} {stepM : Except String ProgState}
    (hFreshS : lookupShape sEnv nd.outId = none)
    (hEval : evalDagNode vEnv nd = some ((nd.outId, ⟨nd.outDims, outT⟩) :: vEnv))
    (hStepEq : Machine.stepTask hwx info totalTasks taskId task st = stepM)
    (hCore : RegionValid dst nd.outDims ∧ TensorNormed nd.outDims outT ∧ ∃ st', stepM = .ok st' ∧ (∃ y, st'.outputs = #[(out0, y)]) ∧
      RegionMatches st' dst nd.outDims outT ∧ OutputsPreservedOutside out0 dst nd.outDims st st' ∧ FramePred dst nd.outDims stages st st') :
    DagNodeTaskPost hwx info out0 totalTasks taskId sEnv vEnv nd task dst stages st := by
  rcases hCore with ⟨hV, hN, st', hS, hO, hM, hP, hF⟩; exact ⟨outT, st', hFreshS, hEval, hStepEq.trans hS, hV, hO, hM, hN, hP, hF⟩

private theorem validateDagNodeTask_sound {loc : LiveLocMap}
    (hNodup : (task.writes.map (·.byteAddr)).toList.Nodup) (hNdV : nd.Valid sEnv)
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hBody : validateDagNodeTask hwx info out0 totalTasks taskId nd task loc = .ok (dst, stages)) :
    DagNodeTaskPost hwx info out0 totalTasks taskId sEnv vEnv nd task dst stages st := by
  have hNodupB := decide_eq_true hNodup
  cases nd with
  | unary inId outId dims op =>
    dsimp only [validateDagNodeTask] at hBody
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, hOpV⟩
    refine ebindLive hInv hBody fun srcReg _ _ _ t htLookup hSrcM _ hBody2 => ?_; clear hBody
    refine mkNodePost hFreshS (by simp only [evalDagNode, htLookup, ↓reduceDIte]; rfl)
      (fun ch r col => neNorm_evalDagUnaryOp hOpV (t ch r col)) ?_
    cases op with
    | peAbs => exact validateDagPeOpTask_sound (Or.inl ⟨rfl, rfl⟩) hNodupB ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hBody2
    | peSquare => exact validateDagPeOpTask_sound (Or.inr ⟨rfl, rfl⟩) hNodupB ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hBody2
    | peChain _ _ _ => exact validateDagPeChainTask_sound hNodupB ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hBody2
    | neAct _ =>
      exact validateDagNeActTask_sound (dims := dims) hNodupB ⟨hc0, hh0, hw0⟩ hOpV hInv.1 hSrcM
        (fun hCV => by simpa only [hCV, ↓reduceIte] using hBody2)
        (fun hCV => by simpa only [hCV, Bool.false_eq_true, ↓reduceIte] using hBody2)
        (fun _ _ _ _ hE hK => by simp only [hE] at hK; exact hK)
        (fun _ _ _ _ _ _ _ hE hK => by simp only [hE] at hK; exact hK)
        (fun _ hK => hK) (fun _ _ hK => hK) ⟨by rintro rfl; rfl, by rintro rfl; rfl⟩
  | binary xId zId outId xDims zDims outDims binOp rev =>
    dsimp only [validateDagNodeTask] at hBody
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, houtEq, hbx, hbz⟩
    refine ebindLive2 hInv hBody (fun _ _ => of_decide_eq_true) fun xReg zReg _ _ _ _ _ _ tx tz htxLu htzLu hxM hzM hBody3 => ?_; clear hBody
    exact mkNodePost hFreshS
      (by dsimp only [evalDagNode]; rw [htxLu, htzLu]; dsimp only
          rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl, houtEq⟩), dite_eq_left_of_eq_true (eq_true ⟨hbx, hbz⟩)]; rfl)
      (fun _ _ _ => by dsimp only; cases rev <;> exact neNorm_peF16Binary _ _ _)
      (validateDagTwoSrcTask_sound hNodupB ⟨hc0, hh0, hw0⟩ hbx hbz hInv.1 hxM hzM hBody3)
  | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
    dsimp only [validateDagNodeTask] at hBody
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, _, _, _, _, hSy, hSx, _, _, _, _, _, _, hDwC, _, _, _, _, hActV, hEffSome⟩
    refine ebindLive hInv hBody fun srcReg _ _ _ t htLu hSrcM _ hB2 => eguardKind hB2 fun hCls hConv => ?_; clear hBody hB2
    cases hEff : effectiveConvBias? (outDims.c * (hx * vy)) bias? act with
    | none => rw [hEff] at hEffSome; cases hEffSome
    | some effBias? =>
      exact mkKindPost hFreshS (by simp only [evalDagNode, htLu, hEff, ↓reduceDIte]; rfl)
        (fun _ _ _ => neNorm_convActDesc hActV (neNorm_q15ToFp16 _)) (by rw [stepTask_of_nodup hNodupB, hCls])
        (validateDagNeConv_sound ⟨hc0, hh0, hw0⟩ hSy hSx hDwC hActV hEff hInv.1 hSrcM hConv)
  | neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act =>
    dsimp only [validateDagNodeTask] at hBody
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, _, _, _, _, hBiasOk, hActV, _⟩
    refine ebindLive hInv hBody fun srcReg _ _ _ t htLu hSrcM _ hB2 => eguardKind hB2 fun hCls hConv => ?_; clear hBody hB2
    obtain ⟨outT, hEvalQ⟩ := evalNeConvQuantTensor_isSome (inDims := inDims) (outDims := outDims) (kh := kh) (kw := kw) (pt := pt) (pl := pl) (act := act) hBiasOk t
    exact mkKindPost hFreshS (by simp only [evalDagNode, htLu, hEvalQ, ↓reduceDIte]; rfl)
      (neNorm_evalNeConvQuantTensor hActV hEvalQ) (by rw [stepTask_of_nodup hNodupB, hCls])
      (validateDagNeConvQuant_sound ⟨hc0, hh0, hw0⟩ hActV hEvalQ hInv.1 hSrcM hConv)
  | pePool inId outId inDims outDims kh kw sy sx pt pl kind =>
    dsimp only [validateDagNodeTask] at hBody
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, hCC, _, _, _, _, _, _, hPt, hPl⟩
    refine ebindLive hInv hBody fun srcReg _ _ _ t htLu hSrcM _ hB2 => eguardKind hB2 fun hCls hPool => ?_; clear hBody hB2
    exact mkKindPost hFreshS (by simp only [evalDagNode, htLu, ↓reduceDIte]; rfl)
      (fun _ _ _ => neNorm_evalPePoolPixel _ _ _ _ _ _ _ _ _ _ _ _ _) (by rw [stepTask_of_nodup hNodupB, hCls])
      (validateDagPePool_sound ⟨hc0, hh0, hw0⟩ hCC hPt hPl hInv.1 hSrcM hPool)
  | nePool inId outId inDims outDims kh kw sy sx pt pl kind =>
    dsimp only [validateDagNodeTask] at hBody
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, hCC, _, _, _, _, _, _, hPt, hPl⟩
    refine ebindLive hInv hBody fun srcReg _ _ _ t htLu hSrcM _ hB2 => eguardKind hB2 fun hCls hPool => ?_; clear hBody hB2
    exact mkKindPost hFreshS (by simp only [evalDagNode, htLu, ↓reduceDIte]; rfl)
      (fun _ _ _ => neNorm_evalNePoolPixel _ _ _ _ _ _ _ _ _ _ _ _ _) (by rw [stepTask_of_nodup hNodupB, hCls])
      (validateDagNePool_sound ⟨hc0, hh0, hw0⟩ hCC hPt hPl hInv.1 hSrcM hPool)
  | peReduce inId outId inDims outDims rc rh kind =>
    dsimp only [validateDagNodeTask] at hBody
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, hic0, hih0, hiw0, _⟩
    refine ebindLive hInv hBody fun srcReg _ _ _ t htLu hSrcM _ hB2 => eguardKind hB2 fun hCls hRed => ?_; clear hBody hB2
    exact mkKindPost hFreshS (by simp only [evalDagNode, htLu, ↓reduceDIte]; rfl)
      (fun _ _ _ => neNorm_evalPeReduceCell _ _ _ _ _) (by rw [stepTask_of_nodup hNodupB, hCls])
      (validateDagPeReduce_sound ⟨hic0, hih0, hiw0⟩ ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hRed)
  | neChannelReduce inId outId inDims outDims kind =>
    dsimp only [validateDagNodeTask] at hBody
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _⟩
    refine ebindLive hInv hBody fun srcReg _ _ _ t htLu hSrcM _ hB2 => eguardKind hB2 fun hCls hRed => ?_; clear hBody hB2
    exact mkKindPost hFreshS (by simp only [evalDagNode, htLu, ↓reduceDIte]; rfl)
      (fun _ _ _ => neNorm_evalNeChannelReducePixel _ _ _ _ _) (by rw [stepTask_of_nodup hNodupB, hCls])
      (validateDagNeChannelReduce_sound ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hRed)
  | reshape inId outId inDims outDims applyNorm =>
    dsimp only [validateDagNodeTask] at hBody
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, hic0, hih0, hiw0, hCount⟩
    refine ebindLive hInv hBody fun srcReg _ _ _ t htLu hSrcM hSrcN hB2 => ?_; clear hBody
    obtain ⟨hNormReq, hB3⟩ : (applyNorm = false → TensorNormed inDims t) ∧
        (guardOk (classifyTask task == TaskKind.neView) s!"DAG validator (task {taskId}): expected NE view task for reshape" >>= fun _ =>
          validateDagReshape info out0 task.writes inDims outDims srcReg taskId) = .ok (dst, stages) := by
      cases applyNorm with | true => exact ⟨Bool.noConfusion, hB2⟩ | false => exact eguard hB2 fun hN hR => ⟨fun _ => hSrcN hN, hR⟩
    refine eguardKind hB3 fun hCls hResh => ?_; clear hB2 hB3
    exact mkKindPostN hFreshS
      (by dsimp only [evalDagNode]; rw [htLu]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, hic0, hih0, hiw0, hCount⟩)]; rfl)
      (by rw [stepTask_of_nodup hNodupB, hCls])
      (validateDagReshape_sound (applyNorm := applyNorm) ⟨hic0, hih0, hiw0⟩ ⟨hc0, hh0, hw0⟩ hCount hNormReq hInv.1 hSrcM hResh)
  | transpose inId outId inDims outDims perm =>
    dsimp only [validateDagNodeTask] at hBody
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, hic0, hih0, hiw0, _⟩
    refine ebindLive hInv hBody fun srcReg _ _ _ t htLu hSrcM hSrcN hB2 =>
      eguard hB2 fun hNormOk hB3 => eguardKind hB3 fun hCls hTr => ?_; clear hBody hB2 hB3
    obtain ⟨hDstV, hOutN, st', hStep, hOuts', hDstM, hOutPres, hFrameS⟩ :=
      validateDagTranspose_sound ⟨hic0, hih0, hiw0⟩ ⟨hc0, hh0, hw0⟩ (hSrcN hNormOk) hInv.1 hSrcM hTr
    exact mkKindPostN hFreshS (by simp only [evalDagNode, htLu, ↓reduceDIte]; rfl) (by rw [stepTask_of_nodup hNodupB, hCls])
      ⟨hDstV, hOutN, st', hStep, hOuts', hDstM, hOutPres,
        fun lr ld lt hLV hLM hD hSt => hFrameS lr ld lt hLV hLM (by dsimp only [DagAneNode.outDims] at hD; unfold regionDisjointFromStridedWrite; rw [hD]; rfl) hSt⟩
  | matmulTr inId outId heads rows cols =>
    dsimp only [validateDagNodeTask] at hBody
    rcases hNdV with ⟨hHPos, hRPos, hCPos, hFreshS, _⟩
    refine ebindLive hInv hBody fun srcReg _ _ _ t htLu hSrcM _ hB2 => eguardKind hB2 fun hCls hMt => ?_; clear hBody hB2
    exact mkKindPostN hFreshS
      (by dsimp only [evalDagNode]; rw [htLu]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, hHPos, hRPos, hCPos⟩)]; rfl)
      (by rw [stepTask_of_nodup hNodupB, hCls])
      (validateDagMatmulTr_sound ⟨hHPos, hRPos, hCPos⟩ hInv.1 hSrcM hMt)
  | neMatmul aId bId outId heads m k n m0 totalM scaleBits =>
    dsimp only [validateDagNodeTask] at hBody
    rcases hNdV with ⟨hHPos, hm1, _, hKPos, hNPos, _, _, hFreshS, _, _⟩
    have hmPos : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one hm1
    refine eguard hBody fun hSingleB hBody0 => ?_; clear hBody
    simp only [Bool.and_eq_true, beq_iff_eq] at hSingleB; rcases hSingleB with ⟨hmEq, hm0Eq⟩; subst totalM m0
    refine ebindLive2 hInv hBody0 (fun _ _ => of_decide_eq_true) fun aReg bReg _ _ _ _ _ _ ta tb htaLu htbLu hAM hBM hB3 =>
      eguardKind hB3 fun hCls hMm => ?_; clear hBody0 hB3
    refine mkKindPostN hFreshS ?_ (by rw [stepTask_of_nodup hNodupB, hCls])
      (validateDagNeMatmulSingle_sound ⟨hHPos, hmPos, hKPos, hNPos⟩ hInv.1 hAM hBM hMm)
    dsimp only [evalDagNode]; rw [htaLu, htbLu]; dsimp only
    rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl, hHPos, hmPos, Nat.le_of_eq (Nat.zero_add m)⟩)]
    apply congrArg Option.some; apply congrArg (· :: vEnv); apply congrArg (Prod.mk outId); apply congrArg (Sigma.mk _); funext outCh _ ni
    apply congr (congrArg (evalNeMatmulCell k scaleBits) _) _
    · funext ki; by_cases hki : ki < k <;> simp only [hki, ↓reduceDIte, Nat.zero_add]
    · funext ki; by_cases hki : ki < k <;> simp only [hki, ↓reduceDIte, Fin.eta]
  | constAnchor inId outId inDims =>
    dsimp only [validateDagNodeTask] at hBody
    rcases hNdV with ⟨hic0, hih0, hiw0, hFreshS, _⟩
    refine ebindLive hInv hBody fun srcReg _ _ _ t htLu hSrcM _ hB2 => eguardKind hB2 fun hCls hView => ?_; clear hBody hB2
    have hSrcM1 : RegionMatches st srcReg { c := 1, h := 1, w := 1 } (fun _ _ _ => t ⟨0, hic0⟩ ⟨0, hih0⟩ ⟨0, hiw0⟩) := by
      rcases hSrcM with ⟨buf, hRd, hElems⟩
      exact ⟨buf, hRd, fun ch r col => by rw [Nat.lt_one_iff.mp ch.isLt, Nat.lt_one_iff.mp r.isLt, Nat.lt_one_iff.mp col.isLt]; exact hElems ⟨0, hic0⟩ ⟨0, hih0⟩ ⟨0, hiw0⟩⟩
    exact mkKindPost hFreshS
      (by dsimp only [evalDagNode]; rw [htLu]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, hic0, hih0, hiw0⟩)]; rfl)
      (fun _ _ _ => neNorm_neNorm _) (by rw [stepTask_of_nodup hNodupB, hCls])
      (validateDagNeViewCopy_sound ⟨Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one⟩ hInv.1 hSrcM1 hView)
  | slice4D inId outId inDims outDims c0 h0 w0 cStep hStep =>
    dsimp only [validateDagNodeTask] at hBody
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, _, _, _, _, _, hCBound, hHBound, hWBound⟩
    refine ebindLive hInv hBody fun srcReg _ _ _ t htLu hSrcM hSrcN hB2 =>
      eguard hB2 fun hNormOk hB3 => bd_ebind2 hB3 fun _ _ _ _ hB5 =>
      eguard hB5 fun hCanonEq hB6 => eguardKind hB6 fun hCls hView => ?_; clear hBody hB2 hB3 hB5 hB6
    let outT : Tensor UInt16 outDims := fun ch r col =>
      t ⟨c0 + ch.val * cStep, add_mul_lt_of_pred_lt ch.isLt hCBound⟩
        ⟨h0 + r.val * hStep, add_mul_lt_of_pred_lt r.isLt hHBound⟩ ⟨w0 + col.val, add_lt_of_lt_bound col.isLt hWBound⟩
    let sliceSrcReg : MemRegion := ⟨srcReg.target, ⟨.chw, srcReg.port.base + c0 * surfPlane inDims + h0 * surfRow inDims + 2 * w0,
      cStep * surfPlane inDims, hStep * surfRow inDims⟩⟩
    have hSliceSrcM : RegionMatches st sliceSrcReg outDims outT := by
      rcases hSrcM with ⟨buf, hRd, hElems⟩
      refine ⟨buf, hRd, fun ch r col => ?_⟩
      have hOffEq : sliceSrcReg.port.offset ch.val r.val col.val =
          srcReg.port.offset (c0 + ch.val * cStep) (h0 + r.val * hStep) (w0 + col.val) := by
        rw [memRegionEquiv_offset hCanonEq (add_mul_lt_of_pred_lt ch.isLt hCBound) (add_mul_lt_of_pred_lt r.isLt hHBound) (x := w0 + col.val)]
        simp only [sliceSrcReg, MemPort.offset, Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
        rw [Nat.add_left_comm (2 * w0) (ch.val * (cStep * surfPlane inDims)),
            Nat.add_left_comm (h0 * surfRow inDims) (ch.val * (cStep * surfPlane inDims)),
            Nat.add_left_comm (2 * w0) (r.val * (hStep * surfRow inDims))]
      rw [hOffEq]; exact hElems ⟨c0 + ch.val * cStep, add_mul_lt_of_pred_lt ch.isLt hCBound⟩
        ⟨h0 + r.val * hStep, add_mul_lt_of_pred_lt r.isLt hHBound⟩ ⟨w0 + col.val, add_lt_of_lt_bound col.isLt hWBound⟩
    obtain ⟨hDstV, st', hStepNe, hOuts', hDstM, hOutPres, hFrame⟩ := validateDagNeViewCopy_sound ⟨hc0, hh0, hw0⟩ hInv.1 hSliceSrcM hView
    have hOutNorm : TensorNormed outDims outT := fun _ _ _ => hSrcN hNormOk _ _ _
    rw [show (fun ch r col => neNorm (outT ch r col)) = outT from funext fun ch => funext fun r => funext fun col => hOutNorm ch r col] at hDstM
    exact ⟨outT, st', hFreshS,
      by dsimp only [evalDagNode]; rw [htLu]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, hCBound, hHBound, hWBound⟩)]; rfl,
      by rw [stepTask_of_nodup hNodupB, hCls]; exact hStepNe, hDstV, hOuts', hDstM, hOutNorm, hOutPres, hFrame⟩
  | cSlice _ _ _ _ _ | cConcat _ _ _ _ | hwConcat _ _ _ _ _ | matmulJoin _ _ _ _ _ _ =>
    dsimp only [validateDagNodeTask] at hBody; cases hBody

end NodeTask

theorem validateDagStep_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks : Nat} {lastUse : ValueId → Nat} {nodeIdx taskId : Nat}
    {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {nd : DagAneNode} {task : DecodedTask} {loc loc' : LiveLocMap} {st : ProgState}
    {forbidOutputSurf : Bool}
    (hNdV : nd.Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hVal : validateDagStep hwx info out0 totalTasks lastUse nodeIdx taskId nd task loc
      forbidOutputSurf = .ok loc') :
    ∃ vEnv' st', evalDagNode vEnv nd = some vEnv' ∧
      Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      (∀ k, (lookupDagVal vEnv' k).isSome = (lookupShape ((nd.outId, nd.outDims) :: sEnv) k).isSome) ∧
      LiveStateMatch out0 vEnv' loc' st' ∧
      st'.inputs = st.inputs ∧
      (forbidOutputSurf = true → st'.outputs = st.outputs) := by
  unfold validateDagStep at hVal
  refine eguard hVal fun hNodupB h1 => ebindPair h1 fun dst stages hBody hTail0 =>
    eguardForbid hTail0 fun hNoOutF hTail => ebindDisj hTail fun hDisjAll hStageAll hPure => ?_
  cases hPure; clear hVal h1 hTail0 hTail
  rcases validateDagNodeTask_sound (of_decide_eq_true hNodupB) hNdV hInv hBody with
    ⟨outT, st', hFreshS, hEval, hStep, hDstV, hOuts', hDstM, hNorm, hOutPres, hFrame⟩
  exact ⟨_, st', hEval, hStep, domExt_cons hDom nd.outId nd.outDims outT,
    liveStateMatch_after_step hInv (lookupDagVal_none_of_shape_none hDom hFreshS)
      hOuts' hDstV hDstM (fun _ => hNorm) hFrame hDisjAll hStageAll,
    hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩

end Vane.Proofs
