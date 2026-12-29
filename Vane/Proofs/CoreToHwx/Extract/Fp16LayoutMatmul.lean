module

public import Vane.Proofs.CoreToHwx.Extract.StepInfra
import Vane.Proofs.ProofHelpers
import Vane.Proofs.CoreToHwx.Extract.Fp16Conv
import Vane.Proofs.CoreToHwx.Extract.Fp16Elem
import Vane.Proofs.CoreToHwx.Extract.Fp16Pool
import Vane.Proofs.CoreToHwx.Extract.Fp16SliceConcat
import Vane.Proofs.CoreToHwx.MatmulView

public section

/-!
# Per-Op fp16 Extraction: Reshape, Transpose, Matmul, and Dispatch (`Vane.Proofs.CoreToHwx.Extract.Fp16LayoutMatmul`)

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


theorem extractCoreReshape_step {ctx : StepCtx} {res : CoreExtractResult} {targetShape : Array Nat}
    (hPre : StepPre ctx)
    (hOutLt : outId < ctx.synthBase) (hlu : lookupAll ctx.cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.reshape targetShape) inVals [outTy] = some [tyVal])
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId
      ⟨name, .reshape targetShape, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) :
    StepPost ctx outId tyVal res := by
  dsimp -zeta only [extractCoreDagNode] at hext
  obtain ⟨hfreshS, hfreshC, _, _, outDims, inId, inLog, inDims, hOutLog, houtPos, rfl, hlsIn, hext1⟩ :=
    fp16_single_in_some ctx.sEnv ctx.constEnv ctx.mat outId outTy hext; clear hext
  obtain ⟨hCond, hext⟩ := option_ite_some_none hext1; clear hext1
  have hCntEq : inDims.c * inDims.h * inDims.w = outDims.c * outDims.h * outDims.w := beq_iff_eq.mp (band_r hCond)
  clear hCond
  have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ hOutLog
  have hPresS := envSet_pres_shape (cEnv := ctx.cEnv) (tyVal := tyVal) hfreshS
  obtain ⟨txVal, rxVal, rLogSh, hTxEnv, _, hTxLog, hrxLog, hRInSh, hRxEnv, hRPix, _⟩ := resolve_in_val hPre hlsIn
  have hinPos := logicalToDims_pos hTxLog
  have hInEq := lookupAll_singleton hlu hTxEnv; subst hInEq
  change (evalReshape targetShape txVal).map (fun r => [r]) = some [tyVal] at hopEval
  simp only [Option.map_eq_some_iff, List.cons.injEq, and_true] at hopEval
  rcases hopEval with ⟨t, hEvalResh, rfl⟩
  have hPix := evalReshape_pixel_eq hinPos hCntEq hTxLog htyLog hEvalResh
  rcases option_ite_elim hext with ⟨hNoOp, hE⟩ | ⟨_, hE⟩
  · cases hE; have hDimEq : outDims = inDims := tensorDims_eq_of_beq hNoOp; subst hDimEq
    refine finishAlias hPre hOutLt hfreshS hfreshC htyShRaw houtPos hlsIn hTxEnv hTxLog htyLog fun ch r col => ?_
    rw [hPix ch r col]
    have hremLt : r.val * outDims.w + col.val < outDims.h * outDims.w := mul_add_lt_mul r.isLt col.isLt
    have hflatEq : (ch.val * outDims.h + r.val) * outDims.w + col.val =
        ch.val * (outDims.h * outDims.w) + (r.val * outDims.w + col.val) := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    have hDiv1 := mul_add_div (a := ch.val) hremLt; have hMod1 := mul_add_mod (a := ch.val) hremLt
    have hDiv2 := mul_add_div (a := r.val) col.isLt; have hMod2 := mul_add_mod (a := r.val) col.isLt
    dsimp only [tensorValToTensorLogical]; congr 1; apply Fin.ext
    simp only [flatIdx4D, hflatEq, hDiv1, hMod1, hDiv2, hMod2]
  · cases hE
    exact finishSingle1In (.reshape (resolveAlias ctx.aEnv inId) outId inDims outDims false)
      hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
      ⟨hinPos, hCntEq, rxVal, t, hrxLog, htyLog, by rw [hPresS _ rLogSh inDims hRInSh]; exact hRxEnv,
        envSet_self .., fun ch r col => by simp only [ite_bf]; rw [hPix ch r col, ← hRPix]⟩

theorem extractCoreTranspose_3d_swap_multi {ctx : StepCtx} {h0 r0 c0 : Nat}
    {hTxLog : logicalToDims? txVal.shape = some inDims} {hrxLog : logicalToDims? rxVal.shape = some inDims}
    {htyLog : logicalToDims? tyVal.shape = some outDims}
    (hPre : StepPre ctx)
    (hOutLt : outId < ctx.synthBase) (hfreshS : lookupLogicalShape ctx.sEnv outId = none)
    (hfreshC : lookupCoreConst ctx.constEnv outId = none) (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hH0Pos : 0 < h0) (hR0Pos : 0 < r0) (hC0Pos : 0 < c0)
    (hInDimsEq : inDims = { c := h0 * r0, h := 1, w := c0 }) (hOutDimsEq : outDims = { c := h0 * c0, h := 1, w := r0 })
    (hx3 : txVal.shape = [h0, r0, c0]) (hy3 : tyVal.shape = [h0, c0, r0])
    (hRInSh : lookupLogicalShape ctx.sEnv (resolveAlias ctx.aEnv inId) = some (rxLog, inDims))
    (hRxEnv : ctx.cEnv (resolveAlias ctx.aEnv inId) = some rxVal)
    (hRPix : ∀ ch r col, tensorValToTensorLogical inDims rxVal hrxLog ch r col = tensorValToTensorLogical inDims txVal hTxLog ch r col)
    (hRInLt : resolveAlias ctx.aEnv inId < ctx.synthBase) (hEvalTr : evalTranspose #[0, 2, 1] txVal = some tyVal) :
    StepPost ctx outId tyVal
      ([.reshape (resolveAlias ctx.aEnv inId) ctx.nextSynthId inDims { c := h0, h := r0, w := c0 } false,
        .transpose ctx.nextSynthId (ctx.nextSynthId + 1) { c := h0, h := r0, w := c0 } { c := h0, h := c0, w := r0 } #[0, 1, 3, 2],
        .reshape (ctx.nextSynthId + 1) outId { c := h0, h := c0, w := r0 } outDims false],
       (outId, [h0, c0, r0], outDims) :: ctx.sEnv, ctx.constEnv, ctx.aEnv, ctx.mat, ctx.nextSynthId + 2) := by
  subst hInDimsEq hOutDimsEq
  let sh4In : TensorDims := { c := h0, h := r0, w := c0 }
  let sh4Out : TensorDims := { c := h0, h := c0, w := r0 }
  have hPosSh4In : 0 < sh4In.c ∧ 0 < sh4In.h ∧ 0 < sh4In.w := ⟨hH0Pos, hR0Pos, hC0Pos⟩
  have hPosSh4Out : 0 < sh4Out.c ∧ 0 < sh4Out.h ∧ 0 < sh4Out.w := ⟨hH0Pos, hC0Pos, hR0Pos⟩
  let tV1 : Tensor UInt16 sh4In := fun bi ri ci =>
    tensorValToTensorLogical { c := h0 * r0, h := 1, w := c0 } rxVal hrxLog
      ⟨bi.val * r0 + ri.val, mul_add_lt_mul bi.isLt ri.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ci
  let tV2 : Tensor UInt16 sh4Out := fun bi ci ri => tV1 bi ri ci
  let tv1 : TensorVal UInt16 := tensorToTensorVal sh4In tV1
  let tv2 : TensorVal UInt16 := tensorToTensorVal sh4Out tV2
  have hTv1Log : logicalToDims? tv1.shape = some sh4In := logicalToDims_of_4D hPosSh4In
  have hTv2Log : logicalToDims? tv2.shape = some sh4Out := logicalToDims_of_4D hPosSh4Out
  have hPresS := envSet_pres_shape (cEnv := ctx.cEnv) (tyVal := tyVal) hfreshS
  have hAgree1 := envSet_extAgree (outId := outId) (tyVal := tyVal) hPre.extAgree
  have hInLt0 : resolveAlias ctx.aEnv inId < ctx.nextSynthId := Nat.lt_of_lt_of_le hRInLt hPre.baseLe
  have hOutLt0 : outId < ctx.nextSynthId := Nat.lt_of_lt_of_le hOutLt hPre.baseLe
  have hRxExt1 : Env.set ctx.cEnvExt outId tyVal (resolveAlias ctx.aEnv inId) = some rxVal := by
    rw [hAgree1 _ hRInLt, hPresS _ rxLog _ hRInSh]; exact hRxEnv
  refine finishSynthChain (n := 2) [tv1, tv2] hPre hOutLt hfreshS hfreshC hy3 houtPos htyLog (forall_mem_triple ?_ ?_ ?_)
  · refine dagNodeOk_in_to_synth hPre.baseLe hfreshS hRInLt hRInSh (Nat.zero_lt_succ _) (Nat.add_zero _).symm rfl ?_
    refine ⟨logicalToDims_pos hTxLog, by dsimp only [sh4In]; rw [Nat.mul_one],
      rxVal, tv1, hrxLog, hTv1Log,
      by rw [setSynth_lt _ _ _ hInLt0]; exact hRxExt1,
      setSynth_at0 _ _ tv1 [tv2], fun bi ri ci => ?_⟩
    simp only [ite_bf]; rw [tensorValToTensorLogical_tensorToTensorVal (hPos := hPosSh4In)]
    have hDiv1 := mul_add_div (a := bi.val * r0 + ri.val) ci.isLt; have hMod1 := mul_add_mod (a := bi.val * r0 + ri.val) ci.isLt
    dsimp only [tV1, tensorValToTensorLogical]; congr 1; apply Fin.ext
    simp only [flatIdx4D, sh4In, Nat.one_mul, hDiv1, hMod1, Nat.div_eq_of_lt ci.isLt, Nat.mod_eq_of_lt ci.isLt]
  · refine dagNodeOk_synth_to_synth hPre.baseLe (Nat.zero_lt_succ _) (Nat.succ_lt_succ Nat.zero_lt_one) rfl (Nat.add_zero _ ▸ rfl) ?_
    refine ⟨tv1, tv2, hTv1Log, hTv2Log, setSynth_at0 _ _ tv1 [tv2], setSynth_at1 _ _ tv1 tv2 [], fun bi ci ri => ?_⟩
    rw [tensorValToTensorLogical_tensorToTensorVal (hPos := hPosSh4Out),
        tensorValToTensorLogical_tensorToTensorVal (hPos := hPosSh4In)]
    have hBnd : bi.val < h0 ∧ ri.val < r0 ∧ ci.val < c0 := ⟨bi.isLt, ri.isLt, ci.isLt⟩
    change _ = if hc : bi.val < h0 ∧ ri.val < r0 ∧ ci.val < c0 then tV1 ⟨bi.val, hc.1⟩ ⟨ri.val, hc.2.1⟩ ⟨ci.val, hc.2.2⟩ else 0x0000
    rw [dite_t hBnd]
  · refine dagNodeOk_synth_to_out hPre.baseLe hOutLt (Nat.succ_lt_succ Nat.zero_lt_one) rfl rfl ?_
    refine ⟨hPosSh4Out, by dsimp only [sh4Out]; rw [Nat.mul_one],
      tv2, tyVal, hTv2Log, htyLog, setSynth_at1 _ _ tv1 tv2 [],
      by rw [setSynth_lt _ _ _ hOutLt0]; exact envSet_self .., fun ch r col => ?_⟩
    simp only [ite_bf]; rw [tensorValToTensorLogical_tensorToTensorVal (hPos := hPosSh4Out)]
    have hrEq : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp r.isLt); subst hrEq
    have hbi : ch.val / c0 < h0 := Nat.div_lt_of_lt_mul (Nat.mul_comm h0 c0 ▸ ch.isLt)
    have hci : ch.val % c0 < c0 := Nat.mod_lt _ hC0Pos
    have hRec : ch.val / c0 * c0 + ch.val % c0 = ch.val := by rw [Nat.mul_comm, Nat.div_add_mod]
    have hRemLt : ch.val % c0 * r0 + col.val < c0 * r0 := mul_add_lt_mul hci col.isLt
    have hFlatEq : (ch.val * 1 + 0) * r0 + col.val = (ch.val / c0) * (c0 * r0) + (ch.val % c0 * r0 + col.val) := by
      conv => lhs; rw [Nat.mul_one, Nat.add_zero, ← hRec, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    have hDiv1 := mul_add_div (a := ch.val / c0) hRemLt; have hMod1 := mul_add_mod (a := ch.val / c0) hRemLt
    have hDiv2 := mul_add_div (a := ch.val % c0) col.isLt; have hMod2 := mul_add_mod (a := ch.val % c0) col.isLt
    dsimp only [sh4Out, tV2, tV1]
    simp only [hFlatEq, hDiv1, hMod1, hDiv2, hMod2]
    rw [hRPix]
    have hTr := evalTranspose_3d_021_pixel_eq hx3 hy3 hTxLog htyLog hEvalTr ⟨ch.val / c0, hbi⟩ ⟨ch.val % c0, hci⟩ col
    have hChEq : (⟨ch.val / c0 * c0 + ch.val % c0, hRec.symm ▸ ch.isLt⟩ : Fin (h0 * c0)) = ch := Fin.ext hRec
    dsimp only at hTr; rw [hChEq] at hTr; exact hTr

theorem extractCoreTranspose_step {ctx : StepCtx} {res : CoreExtractResult}
    {perm : Array Nat}
    (hPre : StepPre ctx)
    (hOutLt : outId < ctx.synthBase)
    (hlu : lookupAll ctx.cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.transpose perm) inVals [outTy] = some [tyVal])
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId
      ⟨name, .transpose perm, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) :
    StepPost ctx outId tyVal res := by
  dsimp -zeta only [extractCoreDagNode] at hext
  obtain ⟨hfreshS, hfreshC, _, _, outDims, inId, inLog, inDims, hOutLog, houtPos, rfl, hlsIn, hext1⟩ :=
    fp16_single_in_some ctx.sEnv ctx.constEnv ctx.mat outId outTy hext; clear hext
  obtain ⟨txVal, rxVal, rLogSh, hTxEnv, hTxSh, hTxLog, hrxLog, hRInSh, hRxEnv, hRPix, hRInLt⟩ :=
    resolve_in_val hPre hlsIn
  have hInEq := lookupAll_singleton hlu hTxEnv; subst hInEq
  change (evalTranspose perm txVal).map (fun r => [r]) = some [tyVal] at hopEval
  simp only [Option.map_eq_some_iff, List.cons.injEq, and_true] at hopEval
  rcases hopEval with ⟨t, hEvalTr, rfl⟩
  have hTrLen := evalTranspose_len hEvalTr
  rw [htyShRaw, hTxSh] at hTrLen
  have htyLog : logicalToDims? t.shape = some outDims := htyShRaw ▸ hOutLog
  have hPresS := envSet_pres_shape (cEnv := ctx.cEnv) (tyVal := t) hfreshS
  rcases outTy with ⟨⟨outShL⟩, outDt⟩
  dsimp only at hext1 htyShRaw hOutLog hTrLen
  clear hlu
  rcases sameRankDims_cases (hTxSh ▸ hTxLog) hOutLog hTrLen with
    ⟨cI, hI, wI, cO, hO, wO, rfl, rfl, hInD4, hOutD4⟩ |
    ⟨h0, r0, c0, hO, rO, cO, rfl, rfl, hInD3, hOutD3, hH0Pos, hR0Pos, hC0Pos, _⟩ |
    ⟨cIn, cOut, rfl, rfl, hInD2, hOutD2⟩
  · obtain ⟨hCond, hext⟩ := option_ite_some_none hext1; clear hext1
    obtain ⟨h2, hOc, hOh, hOw⟩ := band4 hCond; obtain ⟨hSz, h0, hV⟩ := band3 h2; clear hCond h2
    have hOw : outDims.w = dimAt inDims perm[3]! := beq_iff_eq.mp hOw
    have hOh : outDims.h = dimAt inDims perm[2]! := beq_iff_eq.mp hOh
    have hOc : outDims.c = dimAt inDims perm[1]! := beq_iff_eq.mp hOc
    have h0 : perm[0]! = 0 := beq_iff_eq.mp h0
    have hSz : perm.size = 4 := beq_iff_eq.mp hSz
    have hTxSh4D : txVal.shape = [1, inDims.c, inDims.h, inDims.w] := by rw [hTxSh, hInD4]
    have htySh4D : t.shape = [1, outDims.c, outDims.h, outDims.w] := by rw [htyShRaw, hOutD4]
    have hPix := evalTranspose_pixel_eq hTxSh4D htySh4D hTxLog htyLog hSz h0 hV hOc hOh hOw hEvalTr
    rcases option_ite_elim hext with ⟨hNoOp, hE⟩ | ⟨_, hE⟩
    · cases hE
      have hPermEq : perm = #[0, 1, 2, 3] := beq_iff_eq.mp hNoOp; subst hPermEq
      have hDimEq : outDims = inDims := by
        cases outDims; cases inDims; dsimp only [dimAt] at hOc hOh hOw; rw [hOc, hOh, hOw]; rfl
      subst hDimEq
      refine finishAlias hPre hOutLt hfreshS hfreshC htyShRaw houtPos hlsIn hTxEnv hTxLog htyLog fun ch r col => ?_
      rw [hPix ch r col]
      have hBnd : ch.val < outDims.c ∧ r.val < outDims.h ∧ col.val < outDims.w := ⟨ch.isLt, r.isLt, col.isLt⟩
      change (if hc : ch.val < outDims.c ∧ r.val < outDims.h ∧ col.val < outDims.w then
        tensorValToTensorLogical outDims txVal hTxLog ⟨ch.val, hc.1⟩ ⟨r.val, hc.2.1⟩ ⟨col.val, hc.2.2⟩ else 0x0000) = _
      rw [dite_t hBnd]
    · cases hE
      exact finishSingle1In (.transpose (resolveAlias ctx.aEnv inId) outId inDims outDims perm)
        hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
        ⟨rxVal, t, hrxLog, htyLog, by rw [hPresS _ rLogSh inDims hRInSh]; exact hRxEnv,
          envSet_self .., fun ch r col => by
            rw [hPix ch r col]; dsimp only
            by_cases hc : transposeReadCoord perm ch.val r.val col.val 1 < inDims.c ∧
                transposeReadCoord perm ch.val r.val col.val 2 < inDims.h ∧
                transposeReadCoord perm ch.val r.val col.val 3 < inDims.w
            · simp only [hc, hRPix]
            · simp only [hc, ↓reduceDIte]⟩
  · have hBody3 := match_transpose_3d hext1; clear hext1
    rcases option_ite_elim hBody3 with ⟨hId, hE⟩ | ⟨_, hext2⟩
    · clear hBody3; cases hE
      have hPermId : perm = #[0, 1, 2] := beq_iff_eq.mp (band_l hId)
      have hLogEq : [h0, r0, c0] = [hO, rO, cO] := beq_iff_eq.mp (band_r hId)
      injection hLogEq with h1 hT1; injection hT1 with h2 hT2; injection hT2 with h3 _
      subst hPermId h1 h2 h3
      have hDimEq : outDims = inDims := by rw [hOutD3, hInD3]
      subst hDimEq
      refine finishAlias hPre hOutLt hfreshS hfreshC htyShRaw houtPos hlsIn hTxEnv hTxLog htyLog fun ch r col => ?_
      subst hOutD3; exact evalTranspose_3d_id_pixel_eq hTxSh htyShRaw hTxLog htyLog hEvalTr ch r col
    · clear hBody3
      obtain ⟨hSw, hext3⟩ := option_ite_some_none hext2; clear hext2
      obtain ⟨hPermSw, hHEq, hREq, hCEq⟩ := band4 hSw; clear hSw
      have hPermSw : perm = #[0, 2, 1] := beq_iff_eq.mp hPermSw
      have hHEq : hO = h0 := beq_iff_eq.mp hHEq
      have hREq : rO = c0 := beq_iff_eq.mp hREq
      have hCEq : cO = r0 := beq_iff_eq.mp hCEq
      subst hPermSw hO rO cO
      rcases option_ite_elim hext3 with ⟨hH1, hext4⟩ | ⟨_, hext4⟩
      · clear hext3; obtain ⟨_, hE⟩ := option_ite_some_none hext4; clear hext4; cases hE
        have hH01 : h0 = 1 := beq_iff_eq.mp hH1; subst hH01
        have hInD1 : inDims = { c := r0, h := 1, w := c0 } := by rw [Nat.one_mul] at hInD3; exact hInD3
        have hOutD1 : outDims = { c := c0, h := 1, w := r0 } := by rw [Nat.one_mul] at hOutD3; exact hOutD3
        refine finishSingle1In (.transpose (resolveAlias ctx.aEnv inId) outId inDims outDims #[0, 3, 2, 1])
          hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
          ⟨rxVal, t, hrxLog, htyLog, by rw [hPresS _ rLogSh inDims hRInSh]; exact hRxEnv,
            envSet_self .., fun ch r col => ?_⟩
        subst hInD1 hOutD1
        have hrEq : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp r.isLt); subst hrEq
        have hBnd : col.val < r0 ∧ 0 < 1 ∧ ch.val < c0 := ⟨col.isLt, Nat.zero_lt_one, ch.isLt⟩
        change _ = if hc : col.val < r0 ∧ 0 < 1 ∧ ch.val < c0 then
          tensorValToTensorLogical { c := r0, h := 1, w := c0 } rxVal hrxLog ⟨col.val, hc.1⟩ ⟨0, hc.2.1⟩ ⟨ch.val, hc.2.2⟩ else 0x0000
        rw [dite_t hBnd, hRPix]
        have hTxLog1 : logicalToDims? txVal.shape = some { c := 1 * r0, h := 1, w := c0 } := by rw [Nat.one_mul]; exact hTxLog
        have htyLog1 : logicalToDims? t.shape = some { c := 1 * c0, h := 1, w := r0 } := by rw [Nat.one_mul]; exact htyLog
        have hTr := evalTranspose_3d_021_pixel_eq hTxSh htyShRaw hTxLog1 htyLog1 hEvalTr ⟨0, Nat.zero_lt_one⟩ ch col
        simp only [Nat.zero_mul, Nat.zero_add] at hTr; exact hTr
      · clear hext3; obtain ⟨_, hE⟩ := option_ite_some_none hext4; clear hext4; cases hE
        exact extractCoreTranspose_3d_swap_multi (htyLog := htyLog) hPre hOutLt hfreshS hfreshC houtPos
          hH0Pos hR0Pos hC0Pos hInD3 hOutD3 hTxSh htyShRaw hRInSh hRxEnv hRPix hRInLt hEvalTr
  · obtain ⟨hCond, hext⟩ := option_ite_some_none hext1; clear hext1; cases hext
    have hPerm2 : perm = #[0, 1] := beq_iff_eq.mp (band_l hCond)
    have hLogEq : [1, cIn] = [1, cOut] := beq_iff_eq.mp (band_r hCond)
    injection hLogEq with _ hTail; injection hTail with hCEq _
    subst hPerm2 hCEq
    have hDimEq : outDims = inDims := by rw [hOutD2, hInD2]
    subst hDimEq
    refine finishAlias hPre hOutLt hfreshS hfreshC htyShRaw houtPos hlsIn hTxEnv hTxLog htyLog fun ch r col => ?_
    subst hOutD2; exact evalTranspose_2d_id_pixel_eq hTxSh htyShRaw hTxLog htyLog hEvalTr ch r col

theorem extractCoreMatmul_step {ctx : StepCtx} {res : CoreExtractResult} {trA trB : Bool} {scaleBits : UInt16}
    (hPre : StepPre ctx) (hOutLt : outId < ctx.synthBase) (hlu : lookupAll ctx.cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.matmul trA trB scaleBits) inVals [outTy] = some [tyVal]) (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId
      ⟨name, .matmul trA trB scaleBits, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some res) : StepPost ctx outId tyVal res := by
  dsimp -zeta only [extractCoreDagNode] at hext
  obtain ⟨hfreshS, hfreshC, _, hFp16, outDims, hOutLog, houtPos, hext1⟩ := fp16_guard_some ctx.sEnv ctx.constEnv ctx.mat outId outTy hext; clear hext
  rcases ins with _ | ⟨aId, _ | ⟨bId, _ | _⟩⟩ <;> try cases hext1
  dsimp only at hext1; revert hext1
  cases hlsA : lookupLogicalShape ctx.sEnv aId with
  | none => intro hext1; cases hext1
  | some aEntry =>
    rcases aEntry with ⟨aLog, aDims⟩
    cases hlsB : lookupLogicalShape ctx.sEnv bId with
    | none => intro hext1; cases hext1
    | some bEntry =>
      rcases bEntry with ⟨bLog, bDims⟩; intro hext1; dsimp only at hext1; revert hext1
      cases hMode : parseCoreMatmulModeLogical? trA trB scaleBits aLog bLog outTy.shape.toList aDims bDims outDims with
      | none => intro hext1; cases hext1
      | some tup =>
        rcases tup with ⟨is4D, heads, m, k, n⟩; intro hext1; cases hext1
        have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ hOutLog
        have hPresS := envSet_pres_shape (cEnv := ctx.cEnv) (tyVal := tyVal) hfreshS
        have hAgree1 := envSet_extAgree (outId := outId) (tyVal := tyVal) hPre.extAgree
        have hPresSyn1 := envSet_presSynth (nextSynthId := ctx.nextSynthId) (cEnvExt := ctx.cEnvExt) (tyVal := tyVal) hOutLt
        obtain ⟨taVal, raVal, raLogSh, hAEnv, hASh, hALog, hRALog, hRASh, hRAEnv, hRAPix, hALt⟩ := resolve_in_val hPre hlsA
        obtain ⟨tbVal, rbVal, rbLogSh, hBEnv, hBSh, hBLog, hRBLog, hRBSh, hRBEnv, hRBPix, hBLt⟩ := resolve_in_val hPre hlsB
        have hInEq := lookupAll_pair hlu hAEnv hBEnv; subst hInEq
        change evalCoreMatmulVal trA trB scaleBits taVal tbVal outTy = some [tyVal] at hopEval
        obtain ⟨cEnvExt', hNextLe, hPresBase, hMmSat⟩ :=
          buildCoreMatmulDagNodes_sound (logicalToDims_pos hALog) (logicalToDims_pos hBLog)
            hRALog hRBLog hALog hBLog hRAPix hRBPix htyLog ⟨hFp16, hOutLog, htyShRaw⟩ (by rw [hASh, hBSh]; exact hMode) hopEval
            hPre.baseLe hALt hBLt hOutLt
            (by rw [hAgree1 _ hALt, hPresS _ raLogSh aDims hRASh]; exact hRAEnv)
            (by rw [hAgree1 _ hBLt, hPresS _ rbLogSh bDims hRBSh]; exact hRBEnv) (envSet_self ..)
        have hPresShape := lookupLogicalShape_cons_pres (outLog := outTy.shape.toList) (outDims := outDims) hfreshS
        refine finishShapeExtSameMat (cEnvExt' := cEnvExt') hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hNextLe
          (fun v hv => by rw [hPresBase v (Nat.lt_of_lt_of_le hv hPre.baseLe)]; exact hAgree1 v hv)
          (fun v hlo hhi => by rw [hPresBase v hhi]; exact hPresSyn1 v hlo hhi) fun cn hcn => ?_
        obtain ⟨hSubSat, hOutLt', hOutBase, hInsProps⟩ := hMmSat cn hcn
        refine ⟨(by cases cn with | reshape _ _ _ _ _ | matmulTr _ _ _ _ _ | neMatmul _ _ _ _ _ _ _ _ _ _ | matmulJoin _ _ _ _ _ _ => exact hSubSat | _ => exact False.elim hSubSat),
          hOutLt', (fun hlt => by rw [hOutBase hlt]; exact lookupLogicalShape_head_isSome ..),
          fun v hv => have hP := hInsProps v hv; ⟨hP.1, fun hlt => by
            rcases hP.2 hlt with hEqA | hEqB
            · rw [hEqA]; exact isSome_of_eq_some (hPresShape _ raLogSh aDims hRASh)
            · rw [hEqB]; exact isSome_of_eq_some (hPresShape _ rbLogSh bDims hRBSh)⟩⟩

theorem extractCoreDagNode_step {ctx : StepCtx} {res : CoreExtractResult} {nd : IRNode CoreOp} {cEnv' : Env UInt16}
    (hNdLt : maxGraphNodeValueId nd < ctx.synthBase) (hPre : StepPre ctx)
    (hNotQConst : ∀ q, nd.op ≠ .const (.quant q)) (hNotDeq : ∀ fmt, nd.op ≠ .dequantize fmt)
    (hNotQConv : ∀ kh kw sh sw pads groups hasBias act, nd.op = .conv kh kw sh sw pads groups hasBias act →
      ∀ xId wId r, nd.inputs.toList = xId :: wId :: r → (lookupCoreConst ctx.constEnv wId).isSome = true)
    (hext : extractCoreDagNode allowLogical ctx.sEnv ctx.constEnv ctx.aEnv ctx.mat ctx.nextSynthId nd = some res)
    (hev : evalNode coreFp16Sem ctx.cEnv nd = some cEnv') :
    ExtractStepPost ctx.synthBase ctx.nextSynthId res.2.2.2.2.2 ctx.sEnv res.2.1 res.2.2.1 res.2.2.2.1 ctx.mat res.2.2.2.2.1 res.1 ctx.cEnv cEnv' ctx.cEnvExt := by
  rcases nd with ⟨name, op, ⟨ins⟩, ⟨outs⟩⟩
  rcases outs with _ | ⟨⟨outId, outTy⟩, _ | _⟩ <;> try cases hext
  have hOutLt : outId < ctx.synthBase := Nat.lt_of_le_of_lt (maxGraphNodeValueId_ge_out (List.mem_cons_self ..)) hNdLt
  obtain ⟨inVals, tyVal, hlu, hopEval, htyShRaw, rfl⟩ := evalNode_coreFp16_single_out hev
  cases op with
  | const payload => exact extractCoreConst_step (fun q hq => hNotQConst q (congrArg CoreOp.const hq)) hPre hOutLt hlu hopEval htyShRaw hext
  | elemUnary _ => exact extractCoreElemUnary_step hPre hOutLt hlu hopEval htyShRaw hext
  | elemBinary _ => exact extractCoreElemBinary_step hPre hOutLt hlu hopEval htyShRaw hext
  | lut _ => exact extractCoreLut_step hPre hOutLt hlu hopEval htyShRaw hext
  | conv kh kw sh sw pads groups hasBias act => exact extractCoreConv_step hPre hOutLt (hNotQConv kh kw sh sw pads groups hasBias act rfl) hlu hopEval htyShRaw hext
  | phaseConv _ _ _ _ _ _ _ _ _ _ _ => exact extractCorePhaseConv_step hPre hOutLt hlu hopEval htyShRaw hext
  | pool _ _ _ _ _ _ _ => exact extractCorePool_step hPre hOutLt hlu hopEval htyShRaw hext
  | reduce _ _ _ _ => exact extractCoreReduce_step hPre hOutLt hlu hopEval htyShRaw hext
  | slice _ _ _ => exact extractCoreSlice_step hPre hOutLt hlu hopEval htyShRaw hext
  | concat _ => exact extractCoreConcat_step hPre hOutLt hlu hopEval htyShRaw hext
  | reshape _ => exact extractCoreReshape_step hPre hOutLt hlu hopEval htyShRaw hext
  | transpose _ => exact extractCoreTranspose_step hPre hOutLt hlu hopEval htyShRaw hext
  | matmul _ _ _ => exact extractCoreMatmul_step hPre hOutLt hlu hopEval htyShRaw hext
  | dequantize fmt => exact absurd rfl (hNotDeq fmt)


end StepProofs

end Vane.Proofs
