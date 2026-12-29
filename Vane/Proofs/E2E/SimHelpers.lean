module

public import Vane.Proofs.E2E.SimHelpers.Lowering
public import Vane.Proofs.E2E.SimHelpers.EnvRel
public import Vane.Proofs.E2E.SimHelpers.ConcatReshape
public import Vane.Proofs.E2E.SimHelpers.Step
public import Vane.Proofs.E2E.SimHelpers.LookupConcat
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers

public section

/-!
# ONNX → CoreIR Per-Op & Step Simulation Helpers (`Vane.Proofs.E2E.SimHelpers`)

Shared lift, shape, disjointness & multi-step macro helpers (`CoreMacroState`) and kernel-clean byte-pair round-trips; earlier helpers live in `Vane.Proofs.E2E.SimHelpers.{Lowering,EnvRel,ConcatReshape,Step,LookupConcat}`, re-exported here so downstream importers need no changes.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Pool
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- Shared Lift, Shape, Disjointness & Multi-Step Macro Helpers
-- ============================================================================

theorem logicalToDims?_all_pos {sh : List Nat} {d : TensorDims}
    (h : logicalToDims? sh = some d) : sh.all (· > 0) = true := by
  unfold logicalToDims? at h
  split at h
  · split at h
    · rename_i hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      simp [hp.1.1, hp.1.2, hp.2]
    · cases h
  · split at h
    · rename_i hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      simp [hp.1.1, hp.1.2, hp.2]
    · cases h
  · split at h
    · rename_i hp; simp [hp]
    · cases h
  · cases h

theorem checkOutputsDisjoint_single {int64Inits : OnnxInt64InitMap}
    {outs : Array String} (hSz : outs.size = 1) (hOutNe : outs[0]!.isEmpty = false)
    (hDisj : checkOutputsDisjointFromInt64 int64Inits outs.toList = .ok ()) :
    (onnxInt64EnvLookup int64Inits outs[0]!).isSome = false := by
  have hList : outs.toList = [outs[0]!] := by
    cases outs with
    | mk l =>
      dsimp only [Array.size, Array.toList] at hSz ⊢
      match l with
      | [a] => rfl
      | [] | _ :: _ :: _ => simp at hSz
  rw [hList] at hDisj
  unfold checkOutputsDisjointFromInt64 at hDisj
  obtain ⟨hNot, _⟩ := except_ite_throw_ok hDisj
  simp [hOutNe] at hNot
  simp [hNot]

theorem evalTranspose_liftFp16Tensor (perm : Array Nat) (x y : TensorVal UInt16)
    (h : evalTranspose perm x = some y) :
    evalTranspose perm (liftFp16Tensor x) = some (liftFp16Tensor y) := by
  unfold evalTranspose at h ⊢
  split at h
  · rename_i hCond
    have hCond' : (isValidPerm perm && perm.size == (liftFp16Tensor x).shape.length &&
        (liftFp16Tensor x).shape.all (· > 0)) = true := hCond
    simp only [hCond', ↓reduceIte]
    dsimp only at h ⊢
    split at h
    · rename_i hn
      have hn' : 0 < shapeProd (liftFp16Tensor x).shape := hn
      rw [dite_eq_left hn']
      cases h
      apply congrArg some
      congr 1; funext outIdx; dsimp only [liftFp16Tensor]
      split <;> (rename_i hlt; simp only [hlt, ↓reduceDIte])
    · cases h
  · cases h

theorem evalSlice_liftFp16Tensor (beg en st : Array Nat) (x y : TensorVal UInt16)
    (h : evalSlice beg en st x = some y) :
    evalSlice beg en st (liftFp16Tensor x) = some (liftFp16Tensor y) := by
  unfold evalSlice at h ⊢
  split at h
  · rename_i hCond
    have hCond' : (validSliceParams (liftFp16Tensor x).shape beg en st &&
        (liftFp16Tensor x).shape.all (· > 0)) = true := hCond
    simp only [hCond', ↓reduceIte]
    dsimp only at h ⊢
    split at h
    · rename_i hn
      have hn' : 0 < shapeProd (liftFp16Tensor x).shape := hn
      rw [dite_eq_left hn']
      cases h
      apply congrArg some
      congr 1; funext outIdx; dsimp only [liftFp16Tensor]
      split <;> (rename_i hlt; simp only [hlt, ↓reduceDIte])
    · cases h
  · cases h

/-- Running state for composing a multi-node CoreIR lowering macro emitted from a single ONNX
    node, tracking SSA `nextVid` monotonicity, `onnxCoreQuantSem` evaluation, low/high frame
    preservation, and `coreFp16QuantSem` agreement under `AllNonNaN`. -/
structure CoreMacroState (baseNextVid : Nat) (mp : OnnxLowerMap)
    (envOnnx : OnnxValEnv) (envCore : Env CoreQuantScalar)
    (curNextVid : Nat) (envCur : Env CoreQuantScalar)
    (emitted : List (IRNode CoreOp)) : Prop where
  hLe : baseNextVid ≤ curNextVid
  hOnnx : evalNodes onnxCoreQuantSem envCore emitted = some envCur
  hFrameLow : ∀ v, v < baseNextVid → envCur v = envCore v
  hFrameHigh : ∀ v, curNextVid ≤ v → envCur v = none
  hCoreNN : AllNonNaN mp envOnnx → evalNodes coreFp16QuantSem envCore emitted = some envCur

theorem CoreMacroState.init {nextVid : Nat} {mp : OnnxLowerMap}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    CoreMacroState nextVid mp envOnnx envCore nextVid envCore [] where
  hLe := Nat.le_refl _
  hOnnx := rfl
  hFrameLow := fun _ _ => rfl
  hFrameHigh := fun v hv => hRel.2.2 v hv
  hCoreNN := fun _ => rfl

/-- Append an arbitrary sub-sequence of CoreIR nodes with explicit frame/evaluation witnesses. -/
theorem CoreMacroState.appendSub {baseNextVid curNextVid nvNext : Nat}
    {mp : OnnxLowerMap} {envOnnx : OnnxValEnv}
    {envCore envCur envNext : Env CoreQuantScalar}
    {emitted subNds : List (IRNode CoreOp)}
    (st : CoreMacroState baseNextVid mp envOnnx envCore curNextVid envCur emitted)
    (hLeSub : curNextVid ≤ nvNext)
    (hOnnxSub : evalNodes onnxCoreQuantSem envCur subNds = some envNext)
    (hCoreSub : AllNonNaN mp envOnnx → evalNodes coreFp16QuantSem envCur subNds = some envNext)
    (hLowSub : ∀ v, v < curNextVid → envNext v = envCur v)
    (hHighSub : ∀ v, nvNext ≤ v → envNext v = envCur v) :
    CoreMacroState baseNextVid mp envOnnx envCore nvNext envNext (emitted ++ subNds) where
  hLe := Nat.le_trans st.hLe hLeSub
  hOnnx := by rw [evalNodes_append, st.hOnnx]; exact hOnnxSub
  hFrameLow := fun v hv => (hLowSub v (Nat.lt_of_lt_of_le hv st.hLe)).trans (st.hFrameLow v hv)
  hFrameHigh := fun v hv => (hHighSub v hv).trans (st.hFrameHigh v (Nat.le_trans hLeSub hv))
  hCoreNN := fun hNN => by rw [evalNodes_append, st.hCoreNN hNN]; exact hCoreSub hNN

/-- Append a non-`.lut` sub-sequence of CoreIR nodes (where `onnxCoreQuantSem` and
    `coreFp16QuantSem` agree unconditionally). -/
theorem CoreMacroState.appendNoLut {baseNextVid curNextVid nvNext : Nat}
    {mp : OnnxLowerMap} {envOnnx : OnnxValEnv}
    {envCore envCur envNext : Env CoreQuantScalar}
    {emitted subNds : List (IRNode CoreOp)}
    (st : CoreMacroState baseNextVid mp envOnnx envCore curNextVid envCur emitted)
    (hLeSub : curNextVid ≤ nvNext)
    (hNoLut : ∀ n ∈ subNds, ∀ a, n.op ≠ .lut a)
    (hOnnxSub : evalNodes onnxCoreQuantSem envCur subNds = some envNext)
    (hLowSub : ∀ v, v < curNextVid → envNext v = envCur v)
    (hHighSub : ∀ v, nvNext ≤ v → envNext v = envCur v) :
    CoreMacroState baseNextVid mp envOnnx envCore nvNext envNext (emitted ++ subNds) :=
  st.appendSub hLeSub hOnnxSub
    (fun _ => by rw [evalNodes_onnx_eq_core_of_no_lut _ _ hNoLut]; exact hOnnxSub)
    hLowSub hHighSub

/-- Append a single-output CoreIR node writing fresh `ValueId` `curNextVid`. -/
theorem CoreMacroState.stepSingle {baseNextVid curNextVid : Nat}
    {mp : OnnxLowerMap} {envOnnx : OnnxValEnv}
    {envCore envCur : Env CoreQuantScalar}
    {emitted : List (IRNode CoreOp)}
    (st : CoreMacroState baseNextVid mp envOnnx envCore curNextVid envCur emitted)
    (nd : IRNode CoreOp) (vVal : TensorVal CoreQuantScalar)
    (hOnnxNd : evalNode onnxCoreQuantSem envCur nd = some (Env.set envCur curNextVid vVal))
    (hCoreNd : AllNonNaN mp envOnnx →
      evalNode coreFp16QuantSem envCur nd = some (Env.set envCur curNextVid vVal)) :
    CoreMacroState baseNextVid mp envOnnx envCore (curNextVid + 1)
      (Env.set envCur curNextVid vVal) (emitted ++ [nd]) :=
  st.appendSub (Nat.le_succ _)
    (by simp [evalNodes, hOnnxNd])
    (fun hNN => by simp [evalNodes, hCoreNd hNN])
    (fun v hv => by simp [Env.set, beq_false_of_ne (Nat.ne_of_lt hv)])
    (fun v hv => by simp [Env.set, beq_false_of_ne (by omega : v ≠ curNextVid)])

/-- Append a single-output non-`.lut` CoreIR node (where `onnxCoreQuantSem` and `coreFp16QuantSem`
    agree unconditionally). -/
theorem CoreMacroState.stepNoLut {baseNextVid curNextVid : Nat}
    {mp : OnnxLowerMap} {envOnnx : OnnxValEnv}
    {envCore envCur : Env CoreQuantScalar}
    {emitted : List (IRNode CoreOp)}
    (st : CoreMacroState baseNextVid mp envOnnx envCore curNextVid envCur emitted)
    (nd : IRNode CoreOp) (vVal : TensorVal CoreQuantScalar)
    (hNeLut : ∀ a, nd.op ≠ .lut a)
    (hOnnxNd : evalNode onnxCoreQuantSem envCur nd = some (Env.set envCur curNextVid vVal)) :
    CoreMacroState baseNextVid mp envOnnx envCore (curNextVid + 1)
      (Env.set envCur curNextVid vVal) (emitted ++ [nd]) :=
  st.stepSingle nd vVal hOnnxNd (fun _ => by
    rw [evalNode_onnx_eq_core_of_ne_lut _ _ hNeLut]; exact hOnnxNd)

/-- Close a multi-step macro whose final node writes `outVid = curNextVid` with
    `liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx)`, returning `LowerOnnxNodeResult`. -/
theorem CoreMacroState.finishSingle
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {baseNextVid curNextVid : Nat} {mp : OnnxLowerMap}
    {emitted : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore envCur : Env CoreQuantScalar}
    {outName : String} {outShape : List Nat} {yOnnx : TensorVal UInt16}
    (st : CoreMacroState baseNextVid mp envOnnx envCore curNextVid envCur emitted)
    (hRel : LowerEnvRel baseNextVid mp envOnnx envCore)
    (hYSh : yOnnx.shape = outShape)
    (hOutDims : (onnxShapeToDims? outShape).isSome = true)
    (hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false)
    (hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv))
    (lastNd : IRNode CoreOp)
    (hOnnxLast : evalNode onnxCoreQuantSem envCur lastNd =
      some (Env.set envCur curNextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))))
    (hCoreLast : AllNonNaN mp envOnnx →
      evalNode coreFp16QuantSem envCur lastNd =
        some (Env.set envCur curNextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))))
    (hYNN : AllNonNaN mp envOnnx → ∀ idx, isF16NaN (yOnnx.data idx) = false) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd baseNextVid (curNextVid + 1) mp
      ((outName, curNextVid, outShape, false) :: mp) (emitted ++ [lastNd]) deqEnv envOnnx envCore :=
  lowerOnnxNodeResult_single hRel st.hLe st.hFrameLow
    (fun v hv => (st.hFrameHigh v hv).trans (hRel.2.2 v (Nat.le_trans st.hLe hv)).symm)
    hYSh hOutDims hNotDupOnnx hEvalNd
    (by rw [evalNodes_append, st.hOnnx]; simp [evalNodes, hOnnxLast])
    (fun hNN => ⟨by rw [evalNodes_append, st.hCoreNN hNN]; simp [evalNodes, hCoreLast hNN], hYNN hNN⟩)

/-- Close a multi-step macro whose final node is non-`.lut` (so `onnxCoreQuantSem` and
    `coreFp16QuantSem` agree unconditionally on `lastNd`). -/
theorem CoreMacroState.finishSingleNoLut
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {baseNextVid curNextVid : Nat} {mp : OnnxLowerMap}
    {emitted : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore envCur : Env CoreQuantScalar}
    {outName : String} {outShape : List Nat} {yOnnx : TensorVal UInt16}
    (st : CoreMacroState baseNextVid mp envOnnx envCore curNextVid envCur emitted)
    (hRel : LowerEnvRel baseNextVid mp envOnnx envCore)
    (hYSh : yOnnx.shape = outShape)
    (hOutDims : (onnxShapeToDims? outShape).isSome = true)
    (hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false)
    (hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv))
    (lastNd : IRNode CoreOp)
    (hNeLut : ∀ a, lastNd.op ≠ .lut a)
    (hOnnxLast : evalNode onnxCoreQuantSem envCur lastNd =
      some (Env.set envCur curNextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))))
    (hYNN : AllNonNaN mp envOnnx → ∀ idx, isF16NaN (yOnnx.data idx) = false) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd baseNextVid (curNextVid + 1) mp
      ((outName, curNextVid, outShape, false) :: mp) (emitted ++ [lastNd]) deqEnv envOnnx envCore :=
  st.finishSingle hRel hYSh hOutDims hNotDupOnnx hEvalNd lastNd hOnnxLast
    (fun _ => by rw [evalNode_onnx_eq_core_of_ne_lut _ _ hNeLut]; exact hOnnxLast) hYNN

/-- Close a macro (or zero-node alias) whose output tensor is already stored at `outVid < curNextVid`
    in `envCur`, returning `LowerOnnxNodeResult`. -/
theorem CoreMacroState.finishExisting
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {baseNextVid curNextVid : Nat} {mp : OnnxLowerMap}
    {emitted : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore envCur : Env CoreQuantScalar}
    {outName : String} {outVid : ValueId} {outShape : List Nat} {yOnnx : TensorVal UInt16}
    (st : CoreMacroState baseNextVid mp envOnnx envCore curNextVid envCur emitted)
    (hRel : LowerEnvRel baseNextVid mp envOnnx envCore)
    (hOutLt : outVid < curNextVid)
    (hOutEnv : envCur outVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx)))
    (hYSh : yOnnx.shape = outShape)
    (hOutDims : (onnxShapeToDims? outShape).isSome = true)
    (hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false)
    (hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv))
    (hYNN : AllNonNaN mp envOnnx → ∀ idx, isF16NaN (yOnnx.data idx) = false) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd baseNextVid curNextVid mp
      ((outName, outVid, outShape, false) :: mp) emitted deqEnv envOnnx envCore := by
  refine ⟨(outName, yOnnx) :: envOnnx, envCur, st.hLe, st.hFrameLow,
    fun hInit => initEnvMatch_cons hInit hNotDupOnnx,
    hEvalNd, st.hOnnx, ?_, fun hNN => ⟨st.hCoreNN hNN, allNonNaN_step false hNN (fun _ => hYNN hNN)⟩⟩
  refine ⟨fun k => ?_, fun k v sh isC hLu => ?_, st.hFrameHigh⟩
  · unfold lookupLowerMap onnxValEnvLookup
    by_cases hEq : (outName == k) = true
    · simp [hEq]
    · have hEqF : (outName == k) = false := Bool.eq_false_iff.mpr hEq
      simp [hEqF, hRel.1 k]
  · unfold lookupLowerMap at hLu
    by_cases hEq : (outName == k) = true
    · simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
      rcases hLu with ⟨rfl, rfl, rfl⟩
      refine ⟨hOutLt, yOnnx, ?_, ?_, hYSh, fun _ => hOutDims⟩
      · unfold onnxValEnvLookup; simp [hEq]
      · simpa using hOutEnv
    · have hEqF : (outName == k) = false := Bool.eq_false_iff.mpr hEq
      simp only [hEqF, Bool.false_eq_true, ↓reduceIte] at hLu
      obtain ⟨hVLt, tv, hOnnx, hCore, hSh, hDims⟩ := hRel.2.1 k v sh isC hLu
      refine ⟨Nat.lt_of_lt_of_le hVLt st.hLe, tv, ?_, ?_, hSh, hDims⟩
      · unfold onnxValEnvLookup; simp [hEqF, hOnnx]
      · rw [st.hFrameLow v hVLt]; exact hCore

/-- Kernel-clean little-endian byte-pair round-trip for `UInt16` (zero `bv_decide`). -/
theorem u16_lo_hi_roundtrip (w : UInt16) :
    w.toUInt8.toUInt16 ||| ((w >>> 8).toUInt8.toUInt16 <<< 8) = w := by
  apply UInt16.eq_of_toBitVec_eq
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [UInt16.toBitVec_or, BitVec.getElem_or]
  rw [BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat]
  change (w.toUInt8.toUInt16.toNat.testBit i || ((w >>> 8).toUInt8.toUInt16 <<< 8).toNat.testBit i) =
    w.toNat.testBit i
  have hwLt : w.toNat < 2 ^ 16 := w.toBitVec.isLt
  have hLo : w.toUInt8.toUInt16.toNat = w.toNat % 2 ^ 8 := by
    simp
  have hHiShift : ((w >>> 8).toUInt8.toUInt16 <<< 8).toNat = ((w.toNat >>> 8) % 2 ^ 8) <<< 8 := by
    have h8 : (8 : UInt16).toNat = 8 := rfl
    have hR : (w >>> 8).toNat = w.toNat >>> 8 := by
      rw [UInt16.toNat_shiftRight, h8, Nat.mod_eq_of_lt (by decide : 8 < 16)]
    have hU : (w >>> 8).toUInt8.toUInt16.toNat = (w.toNat >>> 8) % 2 ^ 8 := by
      simp [hR]
    rw [UInt16.toNat_shiftLeft, h8, Nat.mod_eq_of_lt (by decide : 8 < 16), hU]
    have hLt16 : ((w.toNat >>> 8) % 2 ^ 8) <<< 8 < 2 ^ 16 := by
      have hMod : (w.toNat >>> 8) % 2 ^ 8 < 2 ^ 8 := Nat.mod_lt _ (by decide)
      rw [Nat.shiftLeft_eq]
      omega
    exact Nat.mod_eq_of_lt hLt16
  rw [hLo, hHiShift, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight]
  by_cases hlt : i < 8
  · have hGe : ¬ (8 ≤ i) := by omega
    simp [hlt, hGe]
  · have hGe : 8 ≤ i := by omega
    have hSub : i - 8 < 8 := by omega
    have hAdd : 8 + (i - 8) = i := by omega
    simp [hlt, hGe, hSub, hAdd]

/-- `wordsToFp16Bytes` has byte size `2 * words.size`. -/
theorem wordsToFp16Bytes_size (words : Array UInt16) :
    (wordsToFp16Bytes words).size = 2 * words.size := by
  simp [wordsToFp16Bytes, ByteArray.size]

/-- `f16BytesToWords (wordsToFp16Bytes words)` recovers `words[i]` for every `i < words.size`. -/
theorem f16BytesToWords_wordsToFp16Bytes_getD (words : Array UInt16) (i : Nat)
    (hi : i < words.size) :
    (f16BytesToWords (wordsToFp16Bytes words)).getD i 0x0000 = words[i] := by
  have hSz : (wordsToFp16Bytes words).size = 2 * words.size := wordsToFp16Bytes_size words
  have hLt : i < (f16BytesToWords (wordsToFp16Bytes words)).size := by
    simp only [f16BytesToWords, Array.size_ofFn, hSz]; omega
  change (if h : i < (f16BytesToWords (wordsToFp16Bytes words)).size
    then (f16BytesToWords (wordsToFp16Bytes words))[i] else 0x0000) = words[i]
  rw [dite_eq_left hLt]
  simp only [f16BytesToWords, Array.getElem_ofFn]
  have hLoB : (wordsToFp16Bytes words)[2 * i]'(by omega) = words[i].toUInt8 := by
    change (Array.ofFn (n := 2 * words.size) fun j =>
      let w := words[j.val / 2]'(by omega)
      if j.val % 2 == 0 then w.toUInt8 else (w >>> 8).toUInt8)[2 * i]'(by simp; omega) = _
    simp only [Array.getElem_ofFn, show (2 * i) % 2 = 0 by omega,
      show (2 * i) / 2 = i by omega, beq_self_eq_true, ↓reduceIte]
  have hHiB : (wordsToFp16Bytes words)[2 * i + 1]'(by omega) = (words[i] >>> 8).toUInt8 := by
    change (Array.ofFn (n := 2 * words.size) fun j =>
      let w := words[j.val / 2]'(by omega)
      if j.val % 2 == 0 then w.toUInt8 else (w >>> 8).toUInt8)[2 * i + 1]'(by simp; omega) = _
    simp only [Array.getElem_ofFn, show (2 * i + 1) % 2 = 1 by omega,
      show (2 * i + 1) / 2 = i by omega, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  rw [hLoB, hHiB]
  exact u16_lo_hi_roundtrip words[i]

/-- `repeatFillBytes` has byte size `2 * n`. -/
theorem repeatFillBytes_size (fillWord : UInt16) (n : Nat) :
    (repeatFillBytes fillWord n).size = 2 * n := by
  simp [repeatFillBytes, ByteArray.size]

/-- `f16BytesToWords (repeatFillBytes fillWord n)` equals `fillWord` at every index `i < n`. -/
theorem f16BytesToWords_repeatFillBytes_getD (fillWord : UInt16) (n i : Nat) (hi : i < n) :
    (f16BytesToWords (repeatFillBytes fillWord n)).getD i 0x0000 = fillWord := by
  have hSz : (repeatFillBytes fillWord n).size = 2 * n := repeatFillBytes_size fillWord n
  have hLt : i < (f16BytesToWords (repeatFillBytes fillWord n)).size := by
    simp only [f16BytesToWords, Array.size_ofFn, hSz]; omega
  change (if h : i < (f16BytesToWords (repeatFillBytes fillWord n)).size
    then (f16BytesToWords (repeatFillBytes fillWord n))[i] else 0x0000) = fillWord
  rw [dite_eq_left hLt]
  simp only [f16BytesToWords, Array.getElem_ofFn]
  have hLoB : (repeatFillBytes fillWord n)[2 * i]'(by omega) = fillWord.toUInt8 := by
    change (Array.ofFn (n := 2 * n) fun j =>
      if j.val % 2 == 0 then fillWord.toUInt8 else (fillWord >>> 8).toUInt8)[2 * i]'(by simp; omega) = _
    simp only [Array.getElem_ofFn, show (2 * i) % 2 = 0 by omega,
      beq_self_eq_true, ↓reduceIte]
  have hHiB : (repeatFillBytes fillWord n)[2 * i + 1]'(by omega) = (fillWord >>> 8).toUInt8 := by
    change (Array.ofFn (n := 2 * n) fun j =>
      if j.val % 2 == 0 then fillWord.toUInt8 else (fillWord >>> 8).toUInt8)[2 * i + 1]'(by simp; omega) = _
    simp only [Array.getElem_ofFn, show (2 * i + 1) % 2 = 1 by omega,
      show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  rw [hLoB, hHiB]
  exact u16_lo_hi_roundtrip fillWord

/-- `onnxFp16InitLookup` (Lower) agrees pointwise with `lookupOnnxInitSpec` (Spec). -/
theorem onnxFp16InitLookup_eq_lookupOnnxInitSpec (inits : List OnnxInitSpec) (name : String) :
    onnxFp16InitLookup inits name = lookupOnnxInitSpec inits name := by
  induction inits with
  | nil => rfl
  | cons sp rest ih =>
    unfold onnxFp16InitLookup lookupOnnxInitSpec
    split <;> simp [ih]

end Vane.Proofs.E2E
