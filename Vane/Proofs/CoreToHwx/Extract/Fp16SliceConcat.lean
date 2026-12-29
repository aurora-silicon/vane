module

public import Vane.Proofs.CoreToHwx.Extract.StepInfra
public import Vane.Proofs.CoreToHwx.Extract.Helpers
import Vane.Proofs.ProofHelpers

public section

/-!
# Per-Op fp16 Extraction: Slice and Concat (`Vane.Proofs.CoreToHwx.Extract.Fp16SliceConcat`)

Split from `Vane.Proofs.CoreToHwx.Extract`.
-/

namespace Vane.Proofs

open Vane.Float16
open Vane.Register
open Vane.Pe
open Vane.Lut
open Vane.Tiling
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidateCoreToAne
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs
open Vane.Proofs.ProofHelpers

section StepProofs
variable {allowLogical : Bool}
  {name : String} {ins : List ValueId} {outId inId : ValueId} {outTy : TensorType}
  {inVals : List (TensorVal UInt16)} {txVal rxVal tyVal : TensorVal UInt16}
  {outLog rxLog : List Nat} {inDims outDims : TensorDims}
  {qEnv qEnv' : Env CoreQuantScalar}


theorem evalSlice_lengths {α : Type} {beg en st : Array Nat} {tx sl : TensorVal α}
    (h : evalSlice beg en st tx = some sl) :
    sl.shape.length = tx.shape.length ∧
    beg.toList.length = tx.shape.length ∧
    en.toList.length = tx.shape.length ∧
    st.toList.length = tx.shape.length := by
  unfold evalSlice at h
  obtain ⟨hc, h1⟩ := option_ite_some_none h
  obtain ⟨_, h2⟩ := option_dite_some h1
  cases Option.some.inj h2
  unfold validSliceParams at hc
  have h1 := band_l (band_l hc)
  have hL : (sliceShape tx.shape beg en st).length = tx.shape.length := by
    dsimp only [sliceShape]; rw [List.length_map, List.length_range]
  exact ⟨hL, beq_iff_eq.mp (band_l (band_l h1)), beq_iff_eq.mp (band_r (band_l h1)), beq_iff_eq.mp (band_r h1)⟩

theorem evalTranspose_len {α : Type} {perm : Array Nat} {tx ty : TensorVal α}
    (h : evalTranspose perm tx = some ty) : ty.shape.length = tx.shape.length := by
  unfold evalTranspose at h
  obtain ⟨hc, h1⟩ := option_ite_some_none h
  obtain ⟨_, h2⟩ := option_dite_some h1
  cases Option.some.inj h2
  have hP : perm.toList.length = tx.shape.length := beq_iff_eq.mp (band_r (band_l hc))
  dsimp only [transposeShape]; rw [List.length_map, hP]

theorem evalSlice_pixel_eq {beg en st : Array Nat} {inDims outDims : TensorDims}
    {txVal slVal : TensorVal UInt16}
    {htxLog : logicalToDims? txVal.shape = some inDims}
    {htyLog : logicalToDims? slVal.shape = some outDims}
    {outCoords inCoords : List Nat} {ch : Fin outDims.c} {r : Fin outDims.h} {col : Fin outDims.w}
    {inCh : Fin inDims.c} {inR : Fin inDims.h} {inCol : Fin inDims.w}
    (hEvSl : evalSlice beg en st txVal = some slVal)
    (hUnf : unflatten slVal.shape (flatIdx4D outDims ch.val r.val col.val) = outCoords)
    (hInCoords : (List.range txVal.shape.length).map
      (fun i => beg.getD i 0 + outCoords.getD i 0 * st.getD i 0) = inCoords)
    (hFlat : flatIndex txVal.shape inCoords = flatIdx4D inDims inCh.val inR.val inCol.val) :
    tensorValToTensorLogical outDims slVal htyLog ch r col =
      tensorValToTensorLogical inDims txVal htxLog inCh inR inCol := by
  unfold evalSlice at hEvSl
  obtain ⟨_, hEvSl⟩ := option_ite_some_none hEvSl
  obtain ⟨_, hEvSl⟩ := option_dite_some hEvSl
  cases Option.some.inj hEvSl
  dsimp only [tensorValToTensorLogical]
  have hFlt : flatIndex txVal.shape inCoords < shapeProd txVal.shape := by
    rw [hFlat]; exact flatIdx4D_lt_of_logicalToDims htxLog inCh inR inCol
  simp only [hUnf, hInCoords, hFlt, ↓reduceDIte]
  congr 1; exact Fin.ext hFlat

theorem finishSliceCSlice {ctx : StepCtx}
    {slVal : TensorVal UInt16} {outLog : List Nat} {c0 : Nat}
    (hrxLog : logicalToDims? rxVal.shape = some inDims)
    (htyLog : logicalToDims? slVal.shape = some outDims)
    (hPre : StepPre ctx)
    (hOutLt : outId < ctx.synthBase) (hfreshS : lookupLogicalShape ctx.sEnv outId = none)
    (hfreshC : lookupCoreConst ctx.constEnv outId = none) (htyShRaw : slVal.shape = outLog)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hRInSh : lookupLogicalShape ctx.sEnv (resolveAlias ctx.aEnv inId) = some (rxLog, inDims))
    (hrxEnv : ctx.cEnv (resolveAlias ctx.aEnv inId) = some rxVal)
    (hhEq : outDims.h = inDims.h) (hwEq : outDims.w = inDims.w) (hcLe : c0 + outDims.c ≤ inDims.c)
    (hPix : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      tensorValToTensorLogical outDims slVal htyLog ch r col =
        tensorValToTensorLogical inDims rxVal hrxLog
          ⟨c0 + ch.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left ch.isLt c0) hcLe⟩
          ⟨r.val, hhEq ▸ r.isLt⟩ ⟨col.val, hwEq ▸ col.isLt⟩) :
    StepPost ctx outId slVal
      ([.cSlice (resolveAlias ctx.aEnv inId) outId inDims outDims c0],
       (outId, outLog, outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId) :=
  finishSingle1In (.cSlice (resolveAlias ctx.aEnv inId) outId inDims outDims c0)
    hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
    ⟨hhEq, hwEq, hcLe, rxVal, slVal, hrxLog, htyLog,
      by rw [envSet_pres_shape (cEnv := ctx.cEnv) (tyVal := slVal) hfreshS _ rxLog _ hRInSh]; exact hrxEnv,
      envSet_self .., hPix⟩

theorem finishSlice4D {ctx : StepCtx}
    {slVal : TensorVal UInt16} {outLog : List Nat} {c0 h0 w0 cStep hStep : Nat}
    (hrxLog : logicalToDims? rxVal.shape = some inDims)
    (htyLog : logicalToDims? slVal.shape = some outDims)
    (hPre : StepPre ctx)
    (hOutLt : outId < ctx.synthBase) (hfreshS : lookupLogicalShape ctx.sEnv outId = none)
    (hfreshC : lookupCoreConst ctx.constEnv outId = none) (htyShRaw : slVal.shape = outLog)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hRInSh : lookupLogicalShape ctx.sEnv (resolveAlias ctx.aEnv inId) = some (rxLog, inDims))
    (hrxEnv : ctx.cEnv (resolveAlias ctx.aEnv inId) = some rxVal)
    (hCB : c0 + (outDims.c - 1) * cStep < inDims.c)
    (hHB : h0 + (outDims.h - 1) * hStep < inDims.h) (hWB : w0 + outDims.w ≤ inDims.w)
    (hPix : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      tensorValToTensorLogical outDims slVal htyLog ch r col =
        tensorValToTensorLogical inDims rxVal hrxLog
          ⟨c0 + ch.val * cStep, slice_elem_lt ch.isLt hCB⟩
          ⟨h0 + r.val * hStep, slice_elem_lt r.isLt hHB⟩
          ⟨w0 + col.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left col.isLt w0) hWB⟩) :
    StepPost ctx outId slVal
      ([.slice4D (resolveAlias ctx.aEnv inId) outId inDims outDims c0 h0 w0 cStep hStep],
       (outId, outLog, outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId) :=
  finishSingle1In (.slice4D (resolveAlias ctx.aEnv inId) outId inDims outDims c0 h0 w0 cStep hStep)
    hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
    ⟨hCB, hHB, hWB, rxVal, slVal, hrxLog, htyLog,
      by rw [envSet_pres_shape (cEnv := ctx.cEnv) (tyVal := slVal) hfreshS _ rxLog _ hRInSh]; exact hrxEnv,
      envSet_self .., hPix⟩

theorem extractCoreSlice_4d {ctx : StepCtx} {res : CoreExtractResult}
    {slVal : TensorVal UInt16} {cI hI wI cO hO wO c0 h0 w0 c1 h1 w1 sC sH : Nat}
    {htxLog : logicalToDims? txVal.shape = some inDims} {hrxLog : logicalToDims? rxVal.shape = some inDims}
    {htyLog : logicalToDims? slVal.shape = some outDims}
    (hPre : StepPre ctx)
    (hOutLt : outId < ctx.synthBase) (hfreshS : lookupLogicalShape ctx.sEnv outId = none)
    (hfreshC : lookupCoreConst ctx.constEnv outId = none) (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hinSh : lookupLogicalShape ctx.sEnv inId = some ([1, cI, hI, wI], inDims))
    (htxEnv : ctx.cEnv inId = some txVal) (htxSh : txVal.shape = [1, cI, hI, wI])
    (htyShRaw : slVal.shape = [1, cO, hO, wO])
    (hInD4 : inDims = { c := cI, h := hI, w := wI }) (hOutD4 : outDims = { c := cO, h := hO, w := wO })
    (hRInSh : lookupLogicalShape ctx.sEnv (resolveAlias ctx.aEnv inId) = some (rxLog, inDims))
    (hrxEnv : ctx.cEnv (resolveAlias ctx.aEnv inId) = some rxVal)
    (hRPix : ∀ ch r col, tensorValToTensorLogical inDims rxVal hrxLog ch r col =
      tensorValToTensorLogical inDims txVal htxLog ch r col)
    (hEvSl : evalSlice #[0, c0, h0, w0] #[1, c1, h1, w1] #[1, sC, sH, 1] txVal = some slVal)
    (hext : (if sC >= 1 && sH >= 1 && w0 % 32 == 0 && c0 < c1 && c1 <= inDims.c && h0 < h1 && h1 <= inDims.h && w0 < w1 && w1 <= inDims.w &&
        outDims.c == ceilDiv (c1 - c0) sC && outDims.h == ceilDiv (h1 - h0) sH && outDims.w == w1 - w0 then
        if c0 == 0 && h0 == 0 && w0 == 0 && c1 == inDims.c && h1 == inDims.h && w1 == inDims.w && sC == 1 && sH == 1 then
          some ([], (outId, [1, cO, hO, wO], outDims) :: ctx.sEnv, ctx.constEnv, (outId, resolveAlias ctx.aEnv inId) :: ctx.aEnv, ctx.mat, ctx.nextSynthId)
        else
          let cStep := if outDims.c == 1 then 1 else sC; let hStep := if outDims.h == 1 then 1 else sH
          if h0 == 0 && w0 == 0 && outDims.h == inDims.h && outDims.w == inDims.w && cStep == 1 && hStep == 1 then
            some ([DagAneNode.cSlice (resolveAlias ctx.aEnv inId) outId inDims outDims c0], (outId, [1, cO, hO, wO], outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId)
          else
            some ([DagAneNode.slice4D (resolveAlias ctx.aEnv inId) outId inDims outDims c0 h0 w0 cStep hStep], (outId, [1, cO, hO, wO], outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId)
      else none) = some res) : StepPost ctx outId slVal res := by
  subst hInD4 hOutD4
  obtain ⟨hSlCond, hext1⟩ := option_ite_some_none hext; clear hext
  obtain ⟨h8, hoc, hoh, how⟩ := band4 hSlCond; obtain ⟨h5, hh1Le, hw01, hw1Le⟩ := band4 h8
  obtain ⟨h2, hc01, hc1Le, hh01⟩ := band4 h5; obtain ⟨hsCGe, hsHGe, _⟩ := band3 h2; clear hSlCond h8 h5 h2
  have how : wO = w1 - w0 := beq_iff_eq.mp how
  have hoh : hO = ceilDiv (h1 - h0) sH := beq_iff_eq.mp hoh
  have hoc : cO = ceilDiv (c1 - c0) sC := beq_iff_eq.mp hoc
  let cStep := if cO == 1 then 1 else sC; let hStep := if hO == 1 then 1 else sH
  have hCB : c0 + (cO - 1) * cStep < cI := slice_step_bound_lt (of_decide_eq_true hsCGe) (of_decide_eq_true hc01) (of_decide_eq_true hc1Le) hoc
  have hHB : h0 + (hO - 1) * hStep < hI := slice_step_bound_lt (of_decide_eq_true hsHGe) (of_decide_eq_true hh01) (of_decide_eq_true hh1Le) hoh
  have hWB : w0 + wO ≤ wI := by rw [how, Nat.add_sub_cancel' (Nat.le_of_lt (of_decide_eq_true hw01))]; exact of_decide_eq_true hw1Le
  have hPixEq : ∀ (ch : Fin cO) (r : Fin hO) (col : Fin wO),
      tensorValToTensorLogical { c := cO, h := hO, w := wO } slVal htyLog ch r col =
        tensorValToTensorLogical { c := cI, h := hI, w := wI } txVal htxLog
          ⟨c0 + ch.val * cStep, slice_elem_lt ch.isLt hCB⟩ ⟨h0 + r.val * hStep, slice_elem_lt r.isLt hHB⟩
          ⟨w0 + col.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left col.isLt w0) hWB⟩ := fun ch r col =>
    evalSlice_pixel_eq (outCoords := [0, ch.val, r.val, col.val]) (inCoords := [0, c0 + ch.val * cStep, h0 + r.val * hStep, w0 + col.val]) hEvSl
      (by rw [htyShRaw]; exact unflatten_flatIdx4D { c := cO, h := hO, w := wO } ch r col)
      (by rw [htxSh]; change [0 + 0 * 1, c0 + ch.val * sC, h0 + r.val * sH, w0 + col.val * 1] = _
          simp only [cStep, hStep, Nat.add_zero, Nat.mul_one, slice_mul_step_eq (s := sC) ch.isLt, slice_mul_step_eq (s := sH) r.isLt])
      (by rw [htxSh]; exact flatIndex_4d { c := cI, h := hI, w := wI } _ _ _)
  rcases option_ite_elim hext1 with ⟨hNoOp, hE⟩ | ⟨_, hext2⟩
  · cases hE; obtain ⟨h4, hw1In, hsC1, hsH1⟩ := band4 hNoOp; obtain ⟨h1, hw00, hc1In, hh1In⟩ := band4 h4; clear hNoOp h4
    have hc00 := beq_iff_eq.mp (band_l h1); have hh00 := beq_iff_eq.mp (band_r h1); have hw00 := beq_iff_eq.mp hw00
    have hsC1 := beq_iff_eq.mp hsC1; have hsH1 := beq_iff_eq.mp hsH1
    rw [hc00, beq_iff_eq.mp hc1In, hsC1, Nat.sub_zero, ceilDiv_one_eq] at hoc
    rw [hh00, beq_iff_eq.mp hh1In, hsH1, Nat.sub_zero, ceilDiv_one_eq] at hoh
    rw [hw00, beq_iff_eq.mp hw1In, Nat.sub_zero] at how; subst hoc hoh how
    refine finishAlias hPre hOutLt hfreshS hfreshC htyShRaw houtPos hinSh htxEnv htxLog htyLog fun ch r col => ?_
    have hcs1 : cStep = 1 := by dsimp only [cStep]; rw [hsC1]; cases (cO == 1) <;> rfl
    have hhs1 : hStep = 1 := by dsimp only [hStep]; rw [hsH1]; cases (hO == 1) <;> rfl
    rw [hPixEq ch r col]; congr 1 <;> apply Fin.ext <;> dsimp only <;> simp only [hc00, hh00, hw00, hcs1, hhs1, Nat.zero_add, Nat.mul_one]
  · clear hext1; rcases option_ite_elim hext2 with ⟨hIsCSlice, hE⟩ | ⟨_, hE⟩
    · cases hE; obtain ⟨h2, howIn, hcs1, hhs1⟩ := band4 hIsCSlice; obtain ⟨hh0Eq, hw0Eq, hohIn⟩ := band3 h2; clear hIsCSlice h2
      have hcs1 : cStep = 1 := beq_iff_eq.mp hcs1; have hhs1 : hStep = 1 := beq_iff_eq.mp hhs1
      refine finishSliceCSlice hrxLog htyLog hPre hOutLt hfreshS hfreshC htyShRaw houtPos hRInSh hrxEnv
        (beq_iff_eq.mp hohIn) (beq_iff_eq.mp howIn) (nat_add_le_of_sub_one_lt houtPos.1 (by rw [hcs1, Nat.mul_one] at hCB; exact hCB)) fun ch r col => ?_
      rw [hPixEq ch r col, ← hRPix]; congr 1 <;> apply Fin.ext <;> dsimp only <;>
        simp only [hcs1, hhs1, beq_iff_eq.mp hh0Eq, beq_iff_eq.mp hw0Eq, Nat.zero_add, Nat.mul_one]
    · cases hE; exact finishSlice4D hrxLog htyLog hPre hOutLt hfreshS hfreshC htyShRaw houtPos hRInSh hrxEnv hCB hHB hWB fun ch r col => by rw [hPixEq ch r col, ← hRPix]

theorem extractCoreSlice_3d {ctx : StepCtx} {res : CoreExtractResult}
    {slVal : TensorVal UInt16} {hIn mIn kIn hOut mOut kOut b0 b1 b2 e0 e1 e2 : Nat}
    {htxLog : logicalToDims? txVal.shape = some inDims} {hrxLog : logicalToDims? rxVal.shape = some inDims} {htyLog : logicalToDims? slVal.shape = some outDims}
    (hPre : StepPre ctx) (hOutLt : outId < ctx.synthBase) (hfreshS : lookupLogicalShape ctx.sEnv outId = none)
    (hfreshC : lookupCoreConst ctx.constEnv outId = none) (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hinSh : lookupLogicalShape ctx.sEnv inId = some ([hIn, mIn, kIn], inDims)) (htxEnv : ctx.cEnv inId = some txVal)
    (htxSh : txVal.shape = [hIn, mIn, kIn]) (htyShRaw : slVal.shape = [hOut, mOut, kOut])
    (hInD3 : inDims = { c := hIn * mIn, h := 1, w := kIn }) (hOutD3 : outDims = { c := hOut * mOut, h := 1, w := kOut })
    (hhInPos : 0 < hIn) (hmInPos : 0 < mIn) (hmOutPos : 0 < mOut)
    (hRInSh : lookupLogicalShape ctx.sEnv (resolveAlias ctx.aEnv inId) = some (rxLog, inDims)) (hrxEnv : ctx.cEnv (resolveAlias ctx.aEnv inId) = some rxVal)
    (hRPix : ∀ ch r col, tensorValToTensorLogical inDims rxVal hrxLog ch r col = tensorValToTensorLogical inDims txVal htxLog ch r col)
    (hEvSl : evalSlice #[b0, b1, b2] #[e0, e1, e2] #[1, 1, 1] txVal = some slVal)
    (hext : (if b0 < e0 && e0 <= hIn && b1 < e1 && e1 <= mIn && b2 < e2 && e2 <= kIn && hOut == e0 - b0 && mOut == e1 - b1 && kOut == e2 - b2 then
        if b0 == 0 && b1 == 0 && b2 == 0 && e0 == hIn && e1 == mIn && e2 == kIn then
          some ([], (outId, [hOut, mOut, kOut], outDims) :: ctx.sEnv, ctx.constEnv, (outId, resolveAlias ctx.aEnv inId) :: ctx.aEnv, ctx.mat, ctx.nextSynthId)
        else if b0 == 0 && e0 == hIn && b1 == 0 && e1 == mIn && b2 % 32 == 0 then
          some ([DagAneNode.slice4D (resolveAlias ctx.aEnv inId) outId inDims outDims 0 0 b2 1 1], (outId, [hOut, mOut, kOut], outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId)
        else if b1 == 0 && e1 == mIn && b2 == 0 && e2 == kIn then
          some ([DagAneNode.cSlice (resolveAlias ctx.aEnv inId) outId inDims outDims (b0 * mIn)], (outId, [hOut, mOut, kOut], outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId)
        else if hIn == 1 && hOut == 1 && b0 == 0 && e0 == 1 && b2 == 0 && e2 == kIn then
          some ([DagAneNode.cSlice (resolveAlias ctx.aEnv inId) outId inDims outDims b1], (outId, [hOut, mOut, kOut], outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId)
        else none
      else none) = some res) : StepPost ctx outId slVal res := by
  subst hInD3 hOutD3
  obtain ⟨hSlCond, hext1⟩ := option_ite_some_none hext; clear hext
  obtain ⟨h5, hhOEq, hmOEq, hkOEq⟩ := band4 hSlCond; obtain ⟨h2, he1L, hb2e, he2L⟩ := band4 h5
  obtain ⟨hb0e, he0L, hb1e⟩ := band3 h2; clear hSlCond h5 h2
  have hhOEq := beq_iff_eq.mp hhOEq; have hmOEq := beq_iff_eq.mp hmOEq; have hkOEq := beq_iff_eq.mp hkOEq
  have hb0e := of_decide_eq_true hb0e; have he0L := of_decide_eq_true he0L
  have hInChOf : ∀ ch : Fin (hOut * mOut), (b0 + ch.val / mOut) * mIn + (b1 + ch.val % mOut) < hIn * mIn := fun ch =>
    mul_add_lt_mul (nat_add_lt_of_lt_sub hb0e he0L (hhOEq ▸ Nat.div_lt_of_lt_mul (Nat.mul_comm hOut mOut ▸ ch.isLt)))
      (nat_add_lt_of_lt_sub (of_decide_eq_true hb1e) (of_decide_eq_true he1L) (hmOEq ▸ Nat.mod_lt _ hmOutPos))
  have hKB : b2 + kOut ≤ kIn := by rw [hkOEq, Nat.add_sub_cancel' (Nat.le_of_lt (of_decide_eq_true hb2e))]; exact of_decide_eq_true he2L
  have hPix3 : ∀ (ch : Fin (hOut * mOut)) (r : Fin 1) (col : Fin kOut),
      tensorValToTensorLogical { c := hOut * mOut, h := 1, w := kOut } slVal htyLog ch r col =
        tensorValToTensorLogical { c := hIn * mIn, h := 1, w := kIn } txVal htxLog
          ⟨(b0 + ch.val / mOut) * mIn + (b1 + ch.val % mOut), hInChOf ch⟩ ⟨0, Nat.zero_lt_one⟩
          ⟨b2 + col.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left col.isLt b2) hKB⟩ := fun ch r col =>
    evalSlice_pixel_eq (outCoords := [ch.val / mOut, ch.val % mOut, col.val]) (inCoords := [b0 + ch.val / mOut, b1 + ch.val % mOut, b2 + col.val]) hEvSl
      (by rw [htyShRaw, Nat.lt_one_iff.mp r.isLt]; exact unflatten_flatIdx4D_3d hOut mOut kOut ch col)
      (by rw [htxSh]; change [b0 + ch.val / mOut * 1, b1 + ch.val % mOut * 1, b2 + col.val * 1] = _; simp only [Nat.mul_one])
      (by rw [htxSh, flatIndex_3d])
  rcases option_ite_elim hext1 with ⟨hNoOp, hE⟩ | ⟨_, hext2⟩
  · cases hE; obtain ⟨h2, he0In, he1In, he2In⟩ := band4 hNoOp; obtain ⟨hb00, hb10, hb20⟩ := band3 h2; clear hNoOp h2
    have hb00 := beq_iff_eq.mp hb00; have hb10 := beq_iff_eq.mp hb10; have hb20 := beq_iff_eq.mp hb20
    have hhEq : hOut = hIn := by rw [hhOEq, beq_iff_eq.mp he0In, hb00, Nat.sub_zero]
    have hmEq : mOut = mIn := by rw [hmOEq, beq_iff_eq.mp he1In, hb10, Nat.sub_zero]
    have hkEq : kOut = kIn := by rw [hkOEq, beq_iff_eq.mp he2In, hb20, Nat.sub_zero]
    subst hhEq hmEq hkEq
    refine finishAlias hPre hOutLt hfreshS hfreshC htyShRaw houtPos hinSh htxEnv htxLog htyLog fun ch r col => ?_
    have hRec : ch.val / mOut * mOut + ch.val % mOut = ch.val := by rw [Nat.mul_comm, Nat.div_add_mod]
    rw [hPix3 ch r col]; congr 1 <;> apply Fin.ext
    · dsimp only; rw [hb00, hb10, Nat.zero_add, Nat.zero_add, hRec]
    · exact (Nat.lt_one_iff.mp r.isLt).symm
    · dsimp only; rw [hb20, Nat.zero_add]
  · clear hext1; rcases option_ite_elim hext2 with ⟨hWSl, hE⟩ | ⟨_, hext3⟩
    · cases hE; obtain ⟨hb00, he0In, hb10, he1In⟩ := band4 (band_l hWSl); clear hWSl
      have hb00 := beq_iff_eq.mp hb00; have hb10 := beq_iff_eq.mp hb10
      have hhEq : hOut = hIn := by rw [hhOEq, beq_iff_eq.mp he0In, hb00, Nat.sub_zero]
      have hmEq : mOut = mIn := by rw [hmOEq, beq_iff_eq.mp he1In, hb10, Nat.sub_zero]
      refine finishSlice4D hrxLog htyLog hPre hOutLt hfreshS hfreshC htyShRaw houtPos hRInSh hrxEnv
        (by dsimp only; rw [hhEq, hmEq, Nat.zero_add, Nat.mul_one]; exact Nat.sub_lt (Nat.mul_pos hhInPos hmInPos) Nat.zero_lt_one)
        Nat.zero_lt_one hKB fun ch r col => ?_
      have hRec : ch.val / mOut * mIn + ch.val % mOut = ch.val := by rw [← hmEq, Nat.mul_comm, Nat.div_add_mod]
      rw [hPix3 ch r col, ← hRPix]; congr 1 <;> apply Fin.ext
      · dsimp only; rw [hb00, hb10, Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.mul_one, hRec]
      · dsimp only; rw [Nat.zero_add, Nat.mul_one, Nat.lt_one_iff.mp r.isLt]
    · clear hext2; rcases option_ite_elim hext3 with ⟨hHSl, hE⟩ | ⟨_, hext4⟩
      · cases hE
        obtain ⟨hb10, he1In, hb20, he2In⟩ := band4 hHSl; clear hHSl
        have hb10 := beq_iff_eq.mp hb10; have hb20 := beq_iff_eq.mp hb20
        have hmEq : mOut = mIn := by rw [hmOEq, beq_iff_eq.mp he1In, hb10, Nat.sub_zero]
        have hkEq : kOut = kIn := by rw [hkOEq, beq_iff_eq.mp he2In, hb20, Nat.sub_zero]
        refine finishSliceCSlice hrxLog htyLog hPre hOutLt hfreshS hfreshC htyShRaw houtPos hRInSh hrxEnv rfl hkEq
          (by dsimp only; rw [hmEq, hhOEq, ← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_of_lt hb0e)]; exact Nat.mul_le_mul_right mIn he0L) fun ch r col => ?_
        have hRec : (b0 + ch.val / mOut) * mIn + ch.val % mOut = b0 * mIn + ch.val := by
          rw [Nat.add_mul, Nat.add_assoc, ← hmEq, Nat.mul_comm (ch.val / mOut) mOut, Nat.div_add_mod]
        rw [hPix3 ch r col, ← hRPix]; congr 1 <;> apply Fin.ext
        · dsimp only; rw [hb10, Nat.zero_add, hRec]
        · exact (Nat.lt_one_iff.mp r.isLt).symm
        · dsimp only; rw [hb20, Nat.zero_add]
      · clear hext3; obtain ⟨hMSl, hE⟩ := option_ite_some_none hext4; clear hext4; cases hE
        obtain ⟨h3, _, hb20, he2In⟩ := band4 hMSl
        obtain ⟨hhIn1, hhOut1, hb00⟩ := band3 h3; clear hMSl h3
        have hhIn1 := beq_iff_eq.mp hhIn1; have hhOut1 := beq_iff_eq.mp hhOut1
        have hb00 := beq_iff_eq.mp hb00; have hb20 := beq_iff_eq.mp hb20
        have hkEq : kOut = kIn := by rw [hkOEq, beq_iff_eq.mp he2In, hb20, Nat.sub_zero]
        refine finishSliceCSlice hrxLog htyLog hPre hOutLt hfreshS hfreshC htyShRaw houtPos hRInSh hrxEnv rfl hkEq
          (by dsimp only; rw [hhIn1, hhOut1, Nat.one_mul, Nat.one_mul, hmOEq,
                Nat.add_sub_cancel' (Nat.le_of_lt (of_decide_eq_true hb1e))]
              exact of_decide_eq_true he1L) fun ch r col => ?_
        have hchLt : ch.val < mOut := by simpa only [hhOut1, Nat.one_mul] using ch.isLt
        rw [hPix3 ch r col, ← hRPix]; congr 1 <;> apply Fin.ext
        · dsimp only
          rw [hb00, Nat.div_eq_of_lt hchLt, Nat.mod_eq_of_lt hchLt, Nat.zero_add, Nat.zero_mul, Nat.zero_add]
        · exact (Nat.lt_one_iff.mp r.isLt).symm
        · dsimp only; rw [hb20, Nat.zero_add]

theorem extractCoreSlice_2d {ctx : StepCtx} {res : CoreExtractResult}
    {slVal : TensorVal UInt16} {cIn cOut c0 c1 sC : Nat}
    {htxLog : logicalToDims? txVal.shape = some inDims} {hrxLog : logicalToDims? rxVal.shape = some inDims}
    {htyLog : logicalToDims? slVal.shape = some outDims}
    (hPre : StepPre ctx)
    (hOutLt : outId < ctx.synthBase) (hfreshS : lookupLogicalShape ctx.sEnv outId = none)
    (hfreshC : lookupCoreConst ctx.constEnv outId = none) (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hinSh : lookupLogicalShape ctx.sEnv inId = some ([1, cIn], inDims))
    (htxEnv : ctx.cEnv inId = some txVal) (htxSh : txVal.shape = [1, cIn])
    (htyShRaw : slVal.shape = [1, cOut])
    (hInD2 : inDims = { c := cIn, h := 1, w := 1 }) (hOutD2 : outDims = { c := cOut, h := 1, w := 1 })
    (hRInSh : lookupLogicalShape ctx.sEnv (resolveAlias ctx.aEnv inId) = some (rxLog, inDims))
    (hrxEnv : ctx.cEnv (resolveAlias ctx.aEnv inId) = some rxVal)
    (hRPix : ∀ ch r col, tensorValToTensorLogical inDims rxVal hrxLog ch r col =
      tensorValToTensorLogical inDims txVal htxLog ch r col)
    (hEvSl : evalSlice #[0, c0] #[1, c1] #[1, sC] txVal = some slVal)
    (hext : (if sC >= 1 && c0 < c1 && c1 <= cIn && cOut == ceilDiv (c1 - c0) sC then
        if c0 == 0 && c1 == cIn && sC == 1 then
          some ([], (outId, [1, cOut], outDims) :: ctx.sEnv, ctx.constEnv, (outId, resolveAlias ctx.aEnv inId) :: ctx.aEnv, ctx.mat, ctx.nextSynthId)
        else
          let cStep := if cOut == 1 then 1 else sC
          if cStep == 1 then
            some ([DagAneNode.cSlice (resolveAlias ctx.aEnv inId) outId inDims outDims c0],
              (outId, [1, cOut], outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId)
          else
            some ([DagAneNode.slice4D (resolveAlias ctx.aEnv inId) outId inDims outDims c0 0 0 cStep 1],
              (outId, [1, cOut], outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId)
      else none) = some res) :
    StepPost ctx outId slVal res := by
  subst hInD2 hOutD2
  obtain ⟨hSlCond, hext1⟩ := option_ite_some_none hext; clear hext
  obtain ⟨hsCGe, hc01, hc1Le, hcOEq⟩ := band4 hSlCond; clear hSlCond
  have hcOEq := beq_iff_eq.mp hcOEq
  let cStep := if cOut == 1 then 1 else sC
  have hCB : c0 + (cOut - 1) * cStep < cIn :=
    slice_step_bound_lt (of_decide_eq_true hsCGe) (of_decide_eq_true hc01) (of_decide_eq_true hc1Le) hcOEq
  have hPix2 : ∀ (ch : Fin cOut) (r : Fin 1) (col : Fin 1),
      tensorValToTensorLogical { c := cOut, h := 1, w := 1 } slVal htyLog ch r col =
        tensorValToTensorLogical { c := cIn, h := 1, w := 1 } txVal htxLog
          ⟨c0 + ch.val * cStep, slice_elem_lt ch.isLt hCB⟩ ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ := fun ch r col =>
    evalSlice_pixel_eq (outCoords := [0, ch.val]) (inCoords := [0, c0 + ch.val * cStep]) hEvSl
      (by rw [htyShRaw, Nat.lt_one_iff.mp r.isLt, Nat.lt_one_iff.mp col.isLt]; exact unflatten_flatIdx4D_2d cOut ch)
      (by rw [htxSh]; change [0 + 0 * 1, c0 + ch.val * sC] = _
          simp only [cStep, Nat.add_zero, Nat.mul_one, slice_mul_step_eq (s := sC) ch.isLt])
      (by rw [htxSh, flatIndex_2d])
  rcases option_ite_elim hext1 with ⟨hNoOp, hE⟩ | ⟨_, hext2⟩
  · cases hE
    obtain ⟨hc00, hc1In, hsC1⟩ := band3 hNoOp; clear hNoOp
    have hc00 := beq_iff_eq.mp hc00; have hsC1 := beq_iff_eq.mp hsC1
    rw [hc00, beq_iff_eq.mp hc1In, hsC1, Nat.sub_zero, ceilDiv_one_eq] at hcOEq; subst hcOEq
    refine finishAlias hPre hOutLt hfreshS hfreshC htyShRaw houtPos hinSh htxEnv htxLog htyLog fun ch r col => ?_
    have hcs1 : cStep = 1 := by dsimp only [cStep]; rw [hsC1]; cases (cOut == 1) <;> rfl
    rw [hPix2 ch r col]; congr 1 <;> apply Fin.ext
    · dsimp only; rw [hc00, hcs1, Nat.zero_add, Nat.mul_one]
    · exact (Nat.lt_one_iff.mp r.isLt).symm
    · exact (Nat.lt_one_iff.mp col.isLt).symm
  · clear hext1
    rcases option_ite_elim hext2 with ⟨hStep1, hE⟩ | ⟨_, hE⟩
    · cases hE
      have hcs1 : cStep = 1 := beq_iff_eq.mp hStep1
      refine finishSliceCSlice hrxLog htyLog hPre hOutLt hfreshS hfreshC htyShRaw houtPos hRInSh hrxEnv rfl rfl
        (nat_add_le_of_sub_one_lt houtPos.1 (by rw [hcs1, Nat.mul_one] at hCB; exact hCB)) fun ch r col => ?_
      rw [hPix2 ch r col, ← hRPix]; congr 1 <;> apply Fin.ext
      · dsimp only; rw [hcs1, Nat.mul_one]
      · exact (Nat.lt_one_iff.mp r.isLt).symm
      · exact (Nat.lt_one_iff.mp col.isLt).symm
    · cases hE
      refine finishSlice4D hrxLog htyLog hPre hOutLt hfreshS hfreshC htyShRaw houtPos hRInSh hrxEnv
        hCB Nat.zero_lt_one (Nat.le_refl _) fun ch r col => ?_
      rw [hPix2 ch r col, ← hRPix]; congr 1 <;> apply Fin.ext
      · dsimp only; rw [Nat.zero_add, Nat.mul_one, Nat.lt_one_iff.mp r.isLt]
      · dsimp only; rw [Nat.zero_add, Nat.lt_one_iff.mp col.isLt]

theorem extractCoreSlice_step {ctx : StepCtx} {res : CoreExtractResult}
    {beg en st : Array Nat}
    (hPre : StepPre ctx)
    (hOutLt : outId < ctx.synthBase)
    (hlu : lookupAll ctx.cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.slice beg en st) inVals [outTy] = some [tyVal])
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId
      ⟨name, .slice beg en st, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) :
    StepPost ctx outId tyVal res := by
  dsimp -zeta only [extractCoreDagNode] at hext
  obtain ⟨hfreshS, hfreshC, _, _, outDims, inId, inLog, inDims, houtLog, houtPos, rfl, hinSh, hext1⟩ :=
    fp16_single_in_some ctx.sEnv ctx.constEnv ctx.mat outId outTy hext; clear hext
  obtain ⟨txVal, rxVal, rxLog, htxEnv, htxSh, htxLog, hrxLog, hRInSh, hrxEnv, hRPix, _⟩ :=
    resolve_in_val hPre hinSh
  have hInEq := lookupAll_singleton hlu htxEnv; subst hInEq
  change (evalSlice beg en st txVal).map (fun r => [r]) = some [tyVal] at hopEval
  simp only [Option.map_eq_some_iff, List.cons.injEq, and_true] at hopEval
  rcases hopEval with ⟨slVal, hEvSl, rfl⟩
  obtain ⟨hSlLen, hBLen, hELen, hSLen⟩ := evalSlice_lengths hEvSl
  rw [htyShRaw, htxSh] at hSlLen; rw [htxSh] at hBLen hELen hSLen
  have htyLog : logicalToDims? slVal.shape = some outDims := htyShRaw ▸ houtLog
  rcases beg with ⟨begL⟩; rcases en with ⟨enL⟩; rcases st with ⟨stL⟩
  rcases outTy with ⟨⟨outShL⟩, outDt⟩
  dsimp only at hext1 hEvSl htyShRaw houtLog hSlLen hBLen hELen hSLen
  clear hlu
  rcases sameRankDims_cases (htxSh ▸ htxLog) houtLog hSlLen with
    ⟨cI, hI, wI, cO, hO, wO, rfl, rfl, hInD4, hOutD4⟩ |
    ⟨hIn, mIn, kIn, hOut, mOut, kOut, rfl, rfl, hInD3, hOutD3, hhInPos, hmInPos, _, hmOutPos⟩ |
    ⟨cIn, cOut, rfl, rfl, hInD2, hOutD2⟩
  · obtain ⟨g0, c0, h0, w0, rfl⟩ := list_len_4 hBLen; clear hBLen
    obtain ⟨e0, c1, h1, w1, rfl⟩ := list_len_4 hELen; clear hELen
    obtain ⟨s0, sC, sH, s3, rfl⟩ := list_len_4 hSLen; clear hSLen
    obtain ⟨hg0, he0, hs0, hs3, hext2⟩ := match_slice_4d hext1; clear hext1; subst hg0 he0 hs0 hs3
    exact extractCoreSlice_4d (htyLog := htyLog) hPre hOutLt hfreshS hfreshC houtPos hinSh htxEnv htxSh htyShRaw
      hInD4 hOutD4 hRInSh hrxEnv hRPix hEvSl hext2
  · obtain ⟨b0, b1, b2, rfl⟩ := list_len_3 hBLen; clear hBLen
    obtain ⟨e0, e1, e2, rfl⟩ := list_len_3 hELen; clear hELen
    obtain ⟨s0, s1, s2, rfl⟩ := list_len_3 hSLen; clear hSLen
    obtain ⟨hs0, hs1, hs2, hext2⟩ := match_slice_3d hext1; clear hext1; subst hs0 hs1 hs2
    exact extractCoreSlice_3d (htyLog := htyLog) hPre hOutLt hfreshS hfreshC houtPos hinSh htxEnv htxSh htyShRaw
      hInD3 hOutD3 hhInPos hmInPos hmOutPos hRInSh hrxEnv hRPix hEvSl hext2
  · obtain ⟨g0, c0, rfl⟩ := list_len_2 hBLen; clear hBLen
    obtain ⟨e0, c1, rfl⟩ := list_len_2 hELen; clear hELen
    obtain ⟨s0, sC, rfl⟩ := list_len_2 hSLen; clear hSLen
    obtain ⟨hg0, he0, hs0, hext2⟩ := match_slice_2d hext1; clear hext1; subst hg0 he0 hs0
    exact extractCoreSlice_2d (htyLog := htyLog) hPre hOutLt hfreshS hfreshC houtPos hinSh htxEnv htxSh htyShRaw
      hInD2 hOutD2 hRInSh hrxEnv hRPix hEvSl hext2

theorem concatValsMatch_logical :
    ∀ {vs : List (TensorVal UInt16)} {es : List (List Nat × TensorDims)}
      {ts' : List ((d : TensorDims) × Tensor UInt16 d)},
      ConcatValsMatch vs es ts' → ∀ p ∈ es, logicalToDims? p.1 = some p.2
  | [], [], [], _, _, hp => by cases hp
  | [], _ :: _, _, hm, _, _ => False.elim hm
  | [], [], _ :: _, hm, _, _ => False.elim hm
  | _ :: _, [], _, hm, _, _ => False.elim hm
  | _ :: _, _ :: _, [], hm, _, _ => False.elim hm
  | _ :: _, ⟨_, _⟩ :: _, ⟨_, _⟩ :: _, ⟨rfl, hvSh, ⟨hvLog, _⟩, hRest⟩, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp'
    · rw [← hvSh]; exact hvLog
    · exact concatValsMatch_logical hRest p hp'

theorem evalConcat_pixel_eq {axis : Nat} {v0 : TensorVal UInt16} {vsRest : List (TensorVal UInt16)}
    {catVal srcT : TensorVal UInt16} {outDims : TensorDims}
    {htyLog : logicalToDims? catVal.shape = some outDims}
    {ch : Fin outDims.c} {r : Fin outDims.h} {col : Fin outDims.w}
    (outCoords : List Nat) {inCoords : List Nat} {axVal localAx : Nat}
    (hEvCat : evalConcat axis (v0 :: vsRest) = some catVal)
    (hUnf : unflatten catVal.shape (flatIdx4D outDims ch.val r.val col.val) = outCoords)
    (hv0Len : v0.shape.length = outCoords.length)
    (hAx : outCoords.getD axis 0 = axVal)
    (hCL : concatLookup axis (v0 :: vsRest) axVal = some (srcT, localAx))
    (hFlt : flatIndex srcT.shape inCoords < shapeProd srcT.shape)
    (hInCoords : (List.range outCoords.length).map
      (fun i => if i == axis then localAx else outCoords.getD i 0) = inCoords) :
    tensorValToTensorLogical outDims catVal htyLog ch r col =
      srcT.data ⟨flatIndex srcT.shape inCoords, hFlt⟩ := by
  unfold evalConcat at hEvCat
  obtain ⟨_, hEvCat⟩ := option_ite_none_some hEvCat
  obtain ⟨_, hEvCat⟩ := option_ite_none_some hEvCat
  obtain ⟨_, hEvCat⟩ := option_dite_some hEvCat
  cases Option.some.inj hEvCat
  dsimp only [tensorValToTensorLogical]
  have hMap : (List.range v0.shape.length).map
      (fun i => if i == axis then localAx else outCoords.getD i 0) = inCoords := by
    rw [hv0Len]; exact hInCoords
  simp only [hUnf, hAx, hCL, hMap, hFlt, ↓reduceDIte]

theorem resolveCoreConcatInputs_inputs_fp16
    {allowLogical : Bool} {sEnv : CoreShapeEnv} {constEnv : CoreConstEnv} {aEnv : CoreAliasEnv} :
    ∀ {ins : List ValueId} {mat mat' : CoreMatState} {nid nid' : ValueId}
      {rIns : List ValueId} {inPairs : List (List Nat × TensorDims)},
      resolveCoreConcatInputs allowLogical sEnv constEnv aEnv mat nid ins =
        some (rIns, inPairs, mat', nid') →
      ∀ v ∈ ins, (lookupLogicalShape sEnv v).isSome = true ∨ (lookupCoreConst constEnv v).isSome = true := by
  intro ins; induction ins with
  | nil => intro _ _ _ _ _ _ _ _ hv; cases hv
  | cons iv rest ih =>
    intro mat mat' nid nid' rIns inPairs hRes v hv
    dsimp only [resolveCoreConcatInputs] at hRes
    cases hls : lookupLogicalShape sEnv iv with
    | some p =>
      rw [hls] at hRes; dsimp only at hRes
      cases hTail : resolveCoreConcatInputs allowLogical sEnv constEnv aEnv mat nid rest with
      | none => rw [hTail] at hRes; cases hRes
      | some t =>
        rcases List.mem_cons.mp hv with rfl | hInRest
        · exact Or.inl (isSome_of_eq_some hls)
        · exact ih hTail v hInRest
    | none =>
      rw [hls] at hRes; dsimp only at hRes
      cases hlc : lookupCoreConst constEnv iv with
      | none => rw [hlc] at hRes; cases hRes
      | some cp =>
        rcases cp with ⟨cSh, cWords⟩; rw [hlc] at hRes; dsimp only at hRes
        cases hcd : (if allowLogical then logicalToDims? cSh else parseDims4DList? cSh) with
        | none => rw [hcd] at hRes; cases hRes
        | some cDims =>
          rw [hcd] at hRes; dsimp only at hRes
          obtain ⟨_, hRes1⟩ := option_ite_some_none hRes
          cases hTail : resolveCoreConcatInputs allowLogical sEnv constEnv aEnv
              (bindStaticConst mat iv cDims cWords nid).2.1
              (bindStaticConst mat iv cDims cWords nid).2.2 rest with
          | none => rw [hTail] at hRes1; cases hRes1
          | some t =>
            rcases List.mem_cons.mp hv with rfl | hInRest
            · exact Or.inr (isSome_of_eq_some hlc)
            · exact ih hTail v hInRest

theorem resolveCoreConcatInputs_step
    {allowLogical : Bool} {synthBase : ValueId} {sEnv : CoreShapeEnv} {constEnv : CoreConstEnv}
    {aEnv : CoreAliasEnv} {cEnv : Env UInt16}
    (hShapeLt : ∀ p ∈ sEnv, p.1 < synthBase)
    (hTyped : CoreEnvTyped sEnv cEnv)
    (hConstTyped : CoreConstEnvTyped constEnv cEnv)
    (hAlias : CoreAliasEnvValid sEnv aEnv cEnv) :
    ∀ {ins : List ValueId} {mat mat' : CoreMatState} {nid nid' : ValueId}
      {rIns : List ValueId} {inPairs : List (List Nat × TensorDims)} {cEnvExt : Env UInt16},
      synthBase ≤ nid →
      CoreMatStateValid synthBase nid sEnv constEnv cEnvExt mat →
      (∀ v < synthBase, cEnvExt v = cEnv v) →
      resolveCoreConcatInputs allowLogical sEnv constEnv aEnv mat nid ins =
        some (rIns, inPairs, mat', nid') →
      ∃ (cEnvExt' : Env UInt16) (vals : List (TensorVal UInt16)) (ts : List ((d : TensorDims) × Tensor UInt16 d)),
        nid ≤ nid' ∧
        mat'.qEnv = mat.qEnv ∧
        (∀ v < nid, cEnvExt' v = cEnvExt v) ∧
        CoreMatStateValid synthBase nid' sEnv constEnv cEnvExt' mat' ∧
        lookupAll cEnv ins = some vals ∧
        CoreConcatInputs cEnvExt' rIns (inPairs.map Prod.snd) ts ∧
        ConcatValsMatch vals inPairs ts ∧
        vals.length = inPairs.length ∧
        (∀ (i : Nat) (hi1 : i < vals.length) (hi2 : i < inPairs.length), vals[i].shape = inPairs[i].1) ∧
        (∀ v ∈ rIns, v < nid' ∧ (v < synthBase → (lookupLogicalShape sEnv v).isSome = true)) := by
  intro ins; induction ins with
  | nil =>
    intro mat mat' nid nid' rIns inPairs cEnvExt _ hMatValid _ hRes
    cases hRes
    exact ⟨cEnvExt, [], [], Nat.le_refl _, rfl, (fun _ _ => rfl), hMatValid, rfl, trivial, trivial,
      rfl, (fun _ h _ => by cases h), (fun _ hm => by cases hm)⟩
  | cons iv rest ih =>
    intro mat mat' nid nid' rIns inPairs cEnvExt hBaseLe hMatValid hExtAgree hRes
    dsimp only [resolveCoreConcatInputs] at hRes
    cases hls : lookupLogicalShape sEnv iv with
    | some p =>
      rcases p with ⟨logSh0, d0⟩
      rw [hls] at hRes; dsimp only at hRes
      cases hTail : resolveCoreConcatInputs allowLogical sEnv constEnv aEnv mat nid rest with
      | none => rw [hTail] at hRes; cases hRes
      | some resRest =>
        rcases resRest with ⟨rRest, pRest, matR, nidR⟩
        rw [hTail] at hRes
        rcases Prod.mk.inj (Option.some.inj hRes) with ⟨rfl, hEq1⟩
        rcases Prod.mk.inj hEq1 with ⟨rfl, hEq2⟩
        rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
        obtain ⟨cEnvExt', valsRest, tsRest, hNidLe, hQEq, hAgree', hMatValid', hLuRest, hCciRest,
          hMatchRest, hLenRest, hShRest, hInBndRest⟩ := ih hBaseLe hMatValid hExtAgree hTail
        obtain ⟨txVal, hTxEnv, hTxSh, hTxLog⟩ := hTyped iv logSh0 d0 hls
        obtain ⟨rLogSh, hRInSh, hRInFn⟩ := hAlias.2 iv logSh0 d0 hls
        obtain ⟨rxVal, hRxLog, hRxEnv, hRPix⟩ := hRInFn txVal hTxLog hTxEnv
        have hRInLt : resolveAlias aEnv iv < synthBase := lookupLogicalShape_lt hShapeLt hRInSh
        have hRxExt' : cEnvExt' (resolveAlias aEnv iv) = some rxVal :=
          (hAgree' _ (Nat.lt_of_lt_of_le hRInLt hBaseLe)).trans ((hExtAgree _ hRInLt).trans hRxEnv)
        refine ⟨cEnvExt', txVal :: valsRest, ⟨d0, tensorValToTensorLogical d0 rxVal hRxLog⟩ :: tsRest,
          hNidLe, hQEq, hAgree', hMatValid',
          by dsimp only [lookupAll]; rw [hTxEnv, hLuRest],
          ⟨rfl, ⟨rxVal, hRxLog, hRxExt', fun _ _ _ => rfl⟩, hCciRest⟩,
          ⟨rfl, hTxSh, ⟨hTxLog, fun ch r col => hRPix ch r col⟩, hMatchRest⟩,
          congrArg Nat.succ hLenRest,
          fun i hi1 hi2 => by
            cases i with
            | zero => exact hTxSh
            | succ k => exact hShRest k (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2),
          fun v hv => (List.mem_cons.mp hv).elim
            (fun hEq => hEq ▸ ⟨Nat.lt_of_lt_of_le hRInLt (Nat.le_trans hBaseLe hNidLe),
              fun _ => isSome_of_eq_some hRInSh⟩)
            (hInBndRest v)⟩
    | none =>
      rw [hls] at hRes; dsimp only at hRes
      cases hlc : lookupCoreConst constEnv iv with
      | none => rw [hlc] at hRes; cases hRes
      | some cp =>
        rcases cp with ⟨cSh, cWords⟩; rw [hlc] at hRes; dsimp only at hRes
        cases hcd : (if allowLogical then logicalToDims? cSh else parseDims4DList? cSh) with
        | none => rw [hcd] at hRes; cases hRes
        | some cDims =>
          rw [hcd] at hRes; dsimp only at hRes
          obtain ⟨hCond, hRes1⟩ := option_ite_some_none hRes
          have hCWordsSz : cWords.size = cDims.c * (cDims.h * cDims.w) := beq_iff_eq.mp (band_l hCond)
          have hCLog : logicalToDims? cSh = some cDims := by
            cases allowLogical
            · exact outDims?_to_logicalToDims (allowLogical := false) (sh := cSh.toArray) hcd
            · exact hcd
          have hCPos := logicalToDims_pos hCLog
          obtain ⟨_, tcVal, hTcEnv, hTcSh, hTcData⟩ := hConstTyped iv cSh cWords hlc
          have hMatStep := bindStaticConst_step hBaseLe hlc hCPos hCWordsSz hMatValid
          have hQBind := bindStaticConst_qEnv mat iv cDims cWords nid
          generalize hBT : bindStaticConst mat iv cDims cWords nid = bindRes at hRes1 hMatStep hQBind
          rcases bindRes with ⟨constVid, mat1, nid1⟩; dsimp only at hRes1 hMatStep hQBind
          obtain ⟨cEnvMat, hNid1Ge, hCvLo, hCvLt, hMatAgree, hMatValid1,
            ⟨tMat, hMatLog, hMatEnv, hMatPix⟩⟩ := hMatStep
          cases hTail : resolveCoreConcatInputs allowLogical sEnv constEnv aEnv mat1 nid1 rest with
          | none => rw [hTail] at hRes1; cases hRes1
          | some resRest =>
            rcases resRest with ⟨rRest, pRest, matR, nidR⟩
            rw [hTail] at hRes1
            rcases Prod.mk.inj (Option.some.inj hRes1) with ⟨rfl, hEq1⟩
            rcases Prod.mk.inj hEq1 with ⟨rfl, hEq2⟩
            rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
            have hAgreeMatBase : ∀ v < synthBase, cEnvMat v = cEnv v :=
              fun v hv => (hMatAgree v (Nat.lt_of_lt_of_le hv hBaseLe)).trans (hExtAgree v hv)
            obtain ⟨cEnvExt', valsRest, tsRest, hNid2Ge, hQEqRest, hAgree2, hMatValid2, hLuRest,
              hCciRest, hMatchRest, hLenRest, hShRest, hInBndRest⟩ :=
              ih (Nat.le_trans hBaseLe hNid1Ge) hMatValid1 hAgreeMatBase hTail
            have hMatEnv' : cEnvExt' constVid = some tMat := (hAgree2 constVid hCvLt).trans hMatEnv
            have hTcLog : logicalToDims? tcVal.shape = some cDims := hTcSh.symm ▸ hCLog
            refine ⟨cEnvExt', tcVal :: valsRest, ⟨cDims, tensorValToTensorLogical cDims tMat hMatLog⟩ :: tsRest,
              Nat.le_trans hNid1Ge hNid2Ge, hQEqRest.trans hQBind,
              (fun v hv => (hAgree2 v (Nat.lt_of_lt_of_le hv hNid1Ge)).trans (hMatAgree v hv)),
              hMatValid2,
              by dsimp only [lookupAll]; rw [hTcEnv, hLuRest],
              ⟨rfl, ⟨tMat, hMatLog, hMatEnv', fun _ _ _ => rfl⟩, hCciRest⟩,
              ⟨rfl, hTcSh, ⟨hTcLog, fun ch r col => by
                rw [hMatPix ch r col]
                exact (hTcData ⟨flatIdx4D cDims ch.val r.val col.val, _⟩).symm⟩, hMatchRest⟩,
              congrArg Nat.succ hLenRest,
              fun i hi1 hi2 => by
                cases i with
                | zero => exact hTcSh
                | succ k => exact hShRest k (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2),
              fun v hv => (List.mem_cons.mp hv).elim
                (fun hEq => hEq ▸ ⟨Nat.lt_of_lt_of_le hCvLt hNid2Ge,
                  fun hlt => absurd hlt (Nat.not_lt_of_ge hCvLo)⟩)
                (hInBndRest v)⟩

theorem extractCoreConcat_step {ctx : StepCtx} {res : CoreExtractResult}
    {axis : Nat}
    (hPre : StepPre ctx)
    (hOutLt : outId < ctx.synthBase)
    (hlu : lookupAll ctx.cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.concat axis) inVals [outTy] = some [tyVal])
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId
      ⟨name, .concat axis, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) :
    StepPost ctx outId tyVal res := by
  dsimp -zeta only [extractCoreDagNode] at hext
  obtain ⟨hfreshS, hfreshC, _, _, outDims, houtLog, houtPos, hext1⟩ :=
    fp16_guard_some ctx.sEnv ctx.constEnv ctx.mat outId outTy hext; clear hext
  by_cases hSzLt2 : (Array.mk ins).size < 2
  · rw [ite_t hSzLt2] at hext1; cases hext1
  · rw [ite_f hSzLt2] at hext1; clear hSzLt2; revert hext1
    cases hResIn : resolveCoreConcatInputs allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId ins with
    | none => intro hext1; cases hext1
    | some rTuple =>
      rcases rTuple with ⟨rIns, inPairs, mat', nid'⟩
      intro hext1
      let inDims := inPairs.map Prod.snd
      have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ houtLog
      have hPresShape := lookupLogicalShape_cons_pres (outLog := outTy.shape.toList) (outDims := outDims) hfreshS
      obtain ⟨cEnvExt', vals, ts, hNidLe, hQEnv', hAgreeExt', hMatValid', hLuVals, hCci', hMatch,
        hLenV, hShV, hInBnd⟩ :=
        resolveCoreConcatInputs_step hPre.shapeLt hPre.envTyped hPre.constTyped hPre.aliasValid
          hPre.baseLe hPre.matValid hPre.extAgree hResIn
      have hValsEq : inVals = vals := Option.some.inj (hlu.symm.trans hLuVals)
      subst hValsEq; clear hlu hLuVals hResIn
      change (evalConcat axis inVals).map (fun r => [r]) = some [tyVal] at hopEval
      simp only [Option.map_eq_some_iff, List.cons.injEq, and_true] at hopEval
      rcases hopEval with ⟨catVal, hEvCat, rfl⟩
      cases hInValsCons : inVals with
      | nil => rw [hInValsCons] at hEvCat; cases hEvCat
      | cons v0 vsRest =>
        rw [hInValsCons] at hEvCat
        let envF : Env UInt16 := Env.set cEnvExt' outId catVal
        have hAgreeF : ∀ v < ctx.synthBase, envF v = Env.set ctx.cEnv outId catVal v := fun v hv => by
          dsimp only [envF]; unfold Env.set
          by_cases heq : (v == outId) = true
          · simp only [heq, ↓reduceIte]
          · simp only [heq, Bool.false_eq_true, ↓reduceIte,
              hAgreeExt' v (Nat.lt_of_lt_of_le hv hPre.baseLe), hPre.extAgree v hv]
        have hPresSynF : ∀ v, ctx.synthBase ≤ v → v < ctx.nextSynthId → envF v = ctx.cEnvExt v :=
          fun v hlo hhi =>
            (envSet_ne cEnvExt' (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hlo)) catVal).trans (hAgreeExt' v hhi)
        have hPresSynNid' : ∀ v, ctx.synthBase ≤ v → v < nid' → envF v = cEnvExt' v :=
          fun v hlo _ => envSet_ne cEnvExt' (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hlo)) catVal
        have hMatF : CoreMatStateValid ctx.synthBase nid'
            ((outId, outTy.shape.toList, outDims) :: ctx.sEnv) ctx.constEnv envF mat' :=
          coreMatStateValid_mono (Nat.le_refl _) hPresShape (fun _ _ _ h => h) hPresSynNid' hMatValid'
        have hCciF : CoreConcatInputs envF rIns inDims ts :=
          coreConcatInputs_of_agree hCci' fun v hv => by
            apply envSet_ne; intro hEq; subst hEq
            have hSome := (hInBnd v hv).2 hOutLt
            rw [hfreshS] at hSome; cases hSome
        have hInBndF : ∀ v ∈ rIns, v < nid' ∧
            (v < ctx.synthBase → (lookupLogicalShape ((outId, outTy.shape.toList, outDims) :: ctx.sEnv) v).isSome = true) :=
          fun v hv => ⟨(hInBnd v hv).1, fun hlt => by
            have hs := (hInBnd v hv).2 hlt
            cases hlv : lookupLogicalShape ctx.sEnv v with
            | none => rw [hlv] at hs; cases hs
            | some e => exact isSome_of_eq_some (hPresShape v e.1 e.2 hlv)⟩
        have finishConcat : ∀ (cn : DagAneNode), cn.outId = outId → cn.inIds = rIns →
            CoreNodeSatisfied envF cn →
            StepPost ctx outId catVal ([cn], (outId, outTy.shape.toList, outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, mat', nid') :=
          fun cn hCnOut hCnIn hSat =>
            finishShapeExt hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hQEnv' hNidLe
              hAgreeF hPresSynF hMatF
              (forall_mem_singleton ⟨hSat, hCnOut ▸ Nat.lt_of_lt_of_le hOutLt (Nat.le_trans hPre.baseLe hNidLe),
                fun _ => by rw [hCnOut]; exact lookupLogicalShape_head_isSome ..,
                fun v hv => hInBndF v (hCnIn ▸ hv)⟩)
        have hv0ShOf : ∀ k, (∀ p ∈ inPairs, p.1.length = k) → v0.shape.length = k := fun k hAll => by
          have h0 : 0 < inVals.length := by rw [hInValsCons]; exact Nat.zero_lt_succ _
          have h0p : 0 < inPairs.length := hLenV ▸ h0
          have hsh0 := hShV 0 h0 h0p
          simp only [hInValsCons, List.getElem_cons_zero] at hsh0
          rw [hsh0]; exact hAll _ (List.getElem_mem h0p)
        clear hCci' hLenV hShV hAgreeExt' hMatValid' hInBnd hPresShape
        rcases outTy with ⟨⟨outShL⟩, outDt⟩
        dsimp only at hext1 htyShRaw houtLog finishConcat
        rcases logicalToDims_cases houtLog with
          ⟨cO, hO, wO, rfl, hOutD4, _, _, _⟩ | ⟨a0, a1, a2, rfl, hOutD3, _, _, _⟩ | ⟨a1, rfl, hOutD2, _⟩
        · have htySh4 : catVal.shape = [1, outDims.c, outDims.h, outDims.w] := by rw [htyShRaw, hOutD4]
          obtain ⟨hNot4F, hext4⟩ := option_ite_none_some hext1; clear hext1
          have hAll4 : ∀ p ∈ inPairs, p.1.length = 4 := fun p hp =>
            beq_iff_eq.mp (List.all_eq_true.mp (eq_true_of_not_eq_false hNot4F) p hp)
          have hv0Len : v0.shape.length = 4 := hv0ShOf 4 hAll4
          clear hNot4F hv0ShOf hOutD4
          rcases option_ite_elim hext4 with ⟨hAx1, hext4'⟩ | ⟨_, hext4'⟩
          · clear hext4; have hAxEq1 : axis = 1 := beq_iff_eq.mp hAx1; subst hAxEq1
            obtain ⟨hCatCond, hE⟩ := option_ite_some_none hext4'; clear hext4'; cases hE
            have hSumC : cConcatSumC inDims = outDims.c := beq_iff_eq.mp (band_r hCatCond)
            have hAllHW : ∀ d ∈ inDims, d.h = outDims.h ∧ d.w = outDims.w := fun d hd =>
              have h := List.all_eq_true.mp (band_l hCatCond) d hd
              ⟨beq_iff_eq.mp (band_l h), beq_iff_eq.mp (band_r h)⟩
            refine finishConcat (.cConcat rIns outId inDims outDims) rfl rfl
              ⟨catVal, htyLog, ts, envSet_self .., hCciF, fun ch r col => ?_⟩
            obtain ⟨srcT, localAx, hFlt, hCL, hEqPix⟩ :=
              concatValsMatch_4d_c hMatch outDims.h outDims.w ch.val r col
                (fun p hp => ⟨hAll4 p hp, hAllHW p.2 (List.mem_map.mpr ⟨p, hp, rfl⟩)⟩)
                (by rw [show inPairs.map Prod.snd = inDims from rfl, hSumC]; exact ch.isLt)
            rw [evalConcat_pixel_eq [0, ch.val, r.val, col.val] hEvCat (by rw [htySh4]; exact unflatten_flatIdx4D outDims ch r col)
              hv0Len rfl (hInValsCons ▸ hCL) hFlt rfl]
            exact hEqPix
          · clear hext4
            obtain ⟨hHwAx, hext4''⟩ := option_ite_some_none hext4'; clear hext4'
            simp only [Bool.or_eq_true, beq_iff_eq] at hHwAx
            obtain ⟨hCatCond, hE⟩ := option_ite_some_none hext4''; clear hext4''; cases hE
            have hCompat := band_l hCatCond
            have hSumEq : hwConcatSumAxis axis inDims = if axis == 2 then outDims.h else outDims.w :=
              beq_iff_eq.mp (band_r hCatCond)
            have hAllD : ∀ p ∈ inPairs, p.1.length = 4 ∧ p.2.c = outDims.c ∧
                (axis = 2 → p.2.w = outDims.w) ∧ (axis = 3 → p.2.h = outDims.h) := by
              intro p hp
              have hd : p.2 ∈ inDims := List.mem_map.mpr ⟨p, hp, rfl⟩
              rcases hHwAx with h2 | h3
              · rw [h2] at hCompat; rw [beq_self_eq_true, ite_bt] at hCompat
                have h := List.all_eq_true.mp hCompat p.2 hd
                exact ⟨hAll4 p hp, beq_iff_eq.mp (band_l h), fun _ => beq_iff_eq.mp (band_r h), fun h3 => by rw [h2] at h3; cases h3⟩
              · rw [h3] at hCompat; rw [show ((3 : Nat) == 2) = false from rfl, ite_bf] at hCompat
                have h := List.all_eq_true.mp (band_l hCompat) p.2 hd
                exact ⟨hAll4 p hp, beq_iff_eq.mp (band_l h), (fun h2 => by rw [h3] at h2; cases h2), fun _ => beq_iff_eq.mp (band_r h)⟩
            refine finishConcat (.hwConcat rIns outId inDims outDims axis) rfl rfl
              ⟨catVal, htyLog, ts, envSet_self .., hCciF, fun ch r col => ?_⟩
            have hCoordLt : (if axis == 2 then r.val else col.val) < hwConcatSumAxis axis (inPairs.map Prod.snd) := by
              rw [show inPairs.map Prod.snd = inDims from rfl, hSumEq]
              rcases hHwAx with rfl | rfl; exact r.isLt; exact col.isLt
            obtain ⟨srcT, localAx, hFlt, hCL, hEqPix⟩ :=
              concatValsMatch_4d_hw hMatch axis outDims ch r col (if axis == 2 then r.val else col.val) hHwAx hAllD hCoordLt
            rcases hHwAx with rfl | rfl <;>
              (simp only [beq_self_eq_true, show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hFlt hCL hEqPix ⊢
               rw [evalConcat_pixel_eq [0, ch.val, r.val, col.val] hEvCat (by rw [htySh4]; exact unflatten_flatIdx4D outDims ch r col)
                 hv0Len rfl (hInValsCons ▸ hCL) hFlt rfl]
               exact hEqPix)
        · have hBody3 := match_concat_3d hext1; clear hext1
          rcases option_ite_elim hBody3 with ⟨hC, hE⟩ | ⟨_, hBody3b⟩
          · cases hE
            have hSum3 : hwConcatSumAxis 3 inDims = a2 := beq_iff_eq.mp (band_r hC)
            have hAll3B := List.all_eq_true.mp (band_r (band_l (band_l hC)))
            have hAx2 : axis = 2 := beq_iff_eq.mp (band_l (band_l (band_l hC)))
            subst hAx2 hOutD3
            have hAll3Spec : ∀ p ∈ inPairs, ∃ kI, p.1 = [a0, a1, kI] ∧ p.2 = { c := a0 * a1, h := 1, w := kI } := by
              intro p hp; have hpm := hAll3B p hp
              rcases hp1 : p.1 with _ | ⟨hI, _ | ⟨mI, _ | ⟨kI, _ | _⟩⟩⟩ <;> try (rw [hp1] at hpm; cases hpm)
              rw [hp1] at hpm
              have hpEq : [hI, mI, kI] = [a0, a1, kI] := by rw [beq_iff_eq.mp (band_l hpm), beq_iff_eq.mp (band_r hpm)]
              have hpl := concatValsMatch_logical hMatch p hp; rw [hp1, hpEq] at hpl
              exact ⟨kI, hpEq, (logicalToDims_3d_inv hpl).1⟩
            have hv0Len : v0.shape.length = 3 := hv0ShOf 3 fun p hp => by
              obtain ⟨kI, hp1, _⟩ := hAll3Spec p hp; rw [hp1]; rfl
            refine finishConcat (.hwConcat rIns outId inDims _ 3) rfl rfl
              ⟨catVal, htyLog, ts, envSet_self .., hCciF, fun ch r col => ?_⟩
            have hrEq : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp r.isLt); subst hrEq
            obtain ⟨srcT, localAx, hFlt, hCL, hEqPix⟩ :=
              concatValsMatch_3d_w hMatch a0 a1 a2 ch ⟨0, Nat.zero_lt_one⟩ col col.val
                hAll3Spec (by rw [show inPairs.map Prod.snd = inDims from rfl, hSum3]; exact col.isLt)
            rw [evalConcat_pixel_eq [ch.val / a1, ch.val % a1, col.val] hEvCat
              (by rw [htyShRaw]; exact unflatten_flatIdx4D_3d a0 a1 a2 ch col)
              hv0Len rfl (hInValsCons ▸ hCL) hFlt rfl, hEqPix]
            rfl
          · clear hBody3
            obtain ⟨hC1, hE⟩ := option_ite_some_none hBody3b; clear hBody3b; cases hE
            have hSum1 : cConcatSumC inDims = a1 := beq_iff_eq.mp (band_r hC1)
            have hAll1B := List.all_eq_true.mp (band_r (band_l hC1))
            have hA01 : a0 = 1 := beq_iff_eq.mp (band_r (band_l (band_l hC1)))
            have hAx1 : axis = 1 := beq_iff_eq.mp (band_l (band_l (band_l hC1)))
            subst hAx1 hA01 hOutD3
            have hAll1Spec : ∀ p ∈ inPairs, ∃ mI, p.1 = [1, mI, a2] ∧ p.2 = { c := mI, h := 1, w := a2 } := by
              intro p hp; have hpm := hAll1B p hp
              rcases hp1 : p.1 with _ | ⟨hI, _ | ⟨mI, _ | ⟨kI, _ | _⟩⟩⟩ <;> try (rw [hp1] at hpm; cases hpm)
              rw [hp1] at hpm
              have hpEq : [hI, mI, kI] = [1, mI, a2] := by rw [beq_iff_eq.mp (band_l hpm), beq_iff_eq.mp (band_r hpm)]
              have hpl := concatValsMatch_logical hMatch p hp; rw [hp1, hpEq] at hpl
              have hd := (logicalToDims_3d_inv hpl).1
              rw [Nat.one_mul] at hd
              exact ⟨mI, hpEq, hd⟩
            have hv0Len : v0.shape.length = 3 := hv0ShOf 3 fun p hp => by
              obtain ⟨mI, hp1, _⟩ := hAll1Spec p hp; rw [hp1]; rfl
            refine finishConcat (.cConcat rIns outId inDims _) rfl rfl
              ⟨catVal, htyLog, ts, envSet_self .., hCciF, fun ch r col => ?_⟩
            have hrEq : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp r.isLt); subst hrEq
            have hchLt : ch.val < a1 := by simpa only [Nat.one_mul] using ch.isLt
            obtain ⟨srcT, localAx, hFlt, hCL, hEqPix⟩ :=
              concatValsMatch_3d_h1_m hMatch a2 ch.val ⟨0, Nat.zero_lt_one⟩ col
                hAll1Spec (by rw [show inPairs.map Prod.snd = inDims from rfl, hSum1]; exact hchLt)
            rw [evalConcat_pixel_eq [0, ch.val, col.val] hEvCat
              (by rw [htyShRaw]; have hu := unflatten_flatIdx4D_3d 1 a1 a2 ch col
                  rw [Nat.div_eq_of_lt hchLt, Nat.mod_eq_of_lt hchLt] at hu; exact hu)
              hv0Len rfl (hInValsCons ▸ hCL) hFlt rfl, hEqPix]
        · obtain ⟨hCond2, hext2'⟩ := option_ite_some_none hext1; clear hext1; cases hext2'
          have hSum2 : cConcatSumC inDims = a1 := beq_iff_eq.mp (band_r hCond2)
          have hAll2 : ∀ p ∈ inPairs, p.1.length = 2 := fun p hp =>
            beq_iff_eq.mp (List.all_eq_true.mp (band_r (band_l hCond2)) p hp)
          have hAx1 : axis = 1 := beq_iff_eq.mp (band_l (band_l hCond2))
          subst hAx1 hOutD2
          have hv0Len : v0.shape.length = 2 := hv0ShOf 2 hAll2
          refine finishConcat (.cConcat rIns outId inDims _) rfl rfl
            ⟨catVal, htyLog, ts, envSet_self .., hCciF, fun ch r col => ?_⟩
          have hrEq : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp r.isLt)
          have hcolEq : col = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp col.isLt)
          subst hrEq hcolEq
          obtain ⟨srcT, localAx, hFlt, hCL, hEqPix⟩ :=
            concatValsMatch_2d_c hMatch ch.val ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
              hAll2 (by rw [show inPairs.map Prod.snd = inDims from rfl, hSum2]; exact ch.isLt)
          rw [evalConcat_pixel_eq [0, ch.val] hEvCat
            (by rw [htyShRaw]; exact unflatten_flatIdx4D_2d a1 ch)
            hv0Len rfl (hInValsCons ▸ hCL) hFlt rfl, hEqPix]


end StepProofs

end Vane.Proofs
