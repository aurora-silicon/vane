module

public import Vane.IR.Passes.LayoutLift
public import Vane.Proofs.LayoutLift.Sem
public import Vane.Proofs.LayoutLift.Rels
import Vane.Proofs.ProofHelpers
import Vane.Proofs.LayoutLift.Helpers
import Vane.Proofs.LayoutLift.Scalar

public section

/-!
# Compute Op Commutation (`Vane.Proofs.LayoutLift.Compute`)

`MatMul → Conv1×1`, unary, LUT and binary commutation lemmas, plus
`classifyBinaryConstCF` specification. Split from `Vane.Proofs.LayoutLift`.
-/

namespace Vane.Proofs

open Vane.IR
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

theorem tensorToTensorValLogical_data_eq (logSh : List Nat) (d : Vane.Pe.TensorDims)
    (hsh : logicalToDims? logSh = some d) (t : Tensor UInt16 d)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w)
    (i : Nat) (hi : i < shapeProd (tensorToTensorValLogical logSh d hsh t).shape)
    (hEq : i = flatIdx4D d ch.val r.val col.val) :
    (tensorToTensorValLogical logSh d hsh t).data ⟨i, hi⟩ = t ch r col := by
  subst hEq
  exact tensorToTensorValLogical_data_flatIdx4D logSh d hsh t ch r col

theorem evalCoreMatmul_to_conv1x1
    {s d f : Nat} {aSD aCF b ySD : TensorVal UInt16} {bBytes : ByteArray}
    (hs : 0 < s) (hd : 0 < d) (hf : 0 < f)
    (hRelA : SDCFRel s d (liftFp16Tensor aSD) (liftFp16Tensor aCF))
    (hBBytes : bBytes.size = 2 * (d * f))
    (hBData : ∀ (di fi : Nat) (_hdi : di < d) (_hfi : fi < f)
      (hi : di * f + fi < shapeProd b.shape),
      b.data ⟨di * f + fi, hi⟩ = (f16BytesToWords bBytes).getD (di * f + fi) 0x0000)
    (hBSh : b.shape = [1, d, f])
    (hMm : evalCoreMatmulVal false false 0x3c00 aSD b { shape := #[1, s, f], dtype := .fp16 } = some [ySD]) :
    let wT : TensorVal UInt16 := {
      shape := [f, d, 1, 1]
      data := fun idx => (f16BytesToWords (transposeFp162D bBytes d f)).getD idx.val 0x0000
    }
    ∃ yCF : TensorVal UInt16,
      evalCoreConvVal 1 1 1 1 #[0, 0, 0, 0] 1 .none aCF wT none
        { shape := #[1, f, 1, s], dtype := .fp16 } = some [yCF] ∧
      SDCFRel s f (liftFp16Tensor ySD) (liftFp16Tensor yCF) := by
  intro wT
  obtain ⟨_, _, haSDSh, haCFSh, haData⟩ := hRelA
  have haSDSh' : aSD.shape = [1, s, d] := haSDSh
  have haCFSh' : aCF.shape = [1, d, 1, s] := haCFSh
  have hLogA : logicalToDims? aSD.shape = some { c := s, h := 1, w := d } := by
    rw [haSDSh']; simp [logicalToDims?, hs, hd]
  have hLogB : logicalToDims? b.shape = some { c := d, h := 1, w := f } := by
    rw [hBSh]; simp [logicalToDims?, hd, hf]
  have hLogOut : logicalToDims? [1, s, f] = some { c := s, h := 1, w := f } := by
    simp [logicalToDims?, hs, hf]
  have hLogACF : logicalToDims? aCF.shape = some { c := d, h := 1, w := s } := by
    rw [haCFSh']; simp [logicalToDims?, hd, hs]
  have hLogOutCF : logicalToDims? [1, f, 1, s] = some { c := f, h := 1, w := s } := by
    simp [logicalToDims?, hf, hs]
  unfold evalCoreMatmulVal at hMm
  simp only [show (DType.fp16 != DType.fp16) = false from rfl, List.toList_toArray,
    Bool.false_eq_true, ↓reduceIte] at hMm
  split at hMm
  · rename_i aD bD outD hA hB hOut
    have haD : aD = { c := s, h := 1, w := d } := Option.some.inj (hA.symm.trans hLogA)
    have hbD : bD = { c := d, h := 1, w := f } := Option.some.inj (hB.symm.trans hLogB)
    have hoD : outD = { c := s, h := 1, w := f } := Option.some.inj (hOut.symm.trans hLogOut)
    subst haD; subst hbD; subst hoD
    have hParse : ∀ mode,
        parseCoreMatmulModeLogical? false false 0x3c00 aSD.shape b.shape [1, s, f]
          { c := s, h := 1, w := d } { c := d, h := 1, w := f } { c := s, h := 1, w := f } = some mode →
        mode = (false, 1, s, d, f) := by
      intro mode hp
      unfold parseCoreMatmulModeLogical? at hp
      rw [haSDSh', hBSh] at hp
      simp only [show (!f16IsFinite 0x3c00 || (0x3c00 &&& 0x7fff) == 0) = false from rfl,
        Bool.false_eq_true, ↓reduceIte] at hp
      obtain ⟨_, heq⟩ := option_ite_some_none hp
      exact (Option.some.inj heq).symm
    cases hPm : parseCoreMatmulModeLogical? false false 0x3c00 aSD.shape b.shape [1, s, f]
        { c := s, h := 1, w := d } { c := d, h := 1, w := f } { c := s, h := 1, w := f } with
    | none => rw [hPm] at hMm; cases hMm
    | some mode =>
      rw [hPm] at hMm
      have hModeEq := hParse mode hPm
      subst hModeEq
      dsimp only at hMm
      cases hMm
      have hGeom : checkCoreConvGeom? { c := d, h := 1, w := s } { c := f, h := 1, w := s }
          1 1 1 1 #[0, 0, 0, 0] 1 = some (0, 0, false) := by
        unfold checkCoreConvGeom?
        simp; omega
      have hWB : coreConvWBShapeOk wT none d f 1 1 false = true := by
        simp [coreConvWBShapeOk, wT]
      have hPair : convShapePairOk aCF.shape [1, f, 1, s] 1 1 1 1 #[0, 0, 0, 0] 1 = true := by
        rw [haCFSh']; rfl
      unfold evalCoreConvVal
      simp only [show (DType.fp16 != DType.fp16) = false from rfl, List.toList_toArray,
        hPair, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i inD' outD' actD' hIn' hOut' hAct'
        have hinD : inD' = { c := d, h := 1, w := s } := Option.some.inj (hIn'.symm.trans hLogACF)
        have houtD : outD' = { c := f, h := 1, w := s } := Option.some.inj (hOut'.symm.trans hLogOutCF)
        have hactD : actD' = .none := Option.some.inj hAct'.symm
        subst hinD; subst houtD; subst hactD
        simp only [hGeom, hWB, ↓reduceIte, Option.map_none, effectiveConvBias?,
          ConvActDesc.inputShift?, ConvActDesc.eval]
        refine ⟨_, rfl, hs, hf, rfl, rfl, fun si fi hsi hfi h1 h2 => ?_⟩
        dsimp only [liftFp16Tensor]
        apply congrArg CoreQuantScalar.fp16
        rw [tensorToTensorValLogical_data_eq [1, f, 1, s] { c := f, h := 1, w := s } hOut' _
              ⟨fi, hfi⟩ ⟨0, Nat.zero_lt_one⟩ ⟨si, hsi⟩ (fi * s + si) h1 (by simp [flatIdx4D]),
            tensorToTensorValLogical_data_eq [1, s, f] { c := s, h := 1, w := f } hOut _
              ⟨si, hsi⟩ ⟨0, Nat.zero_lt_one⟩ ⟨fi, hfi⟩ (si * f + fi) h2 (by simp [flatIdx4D])]
        dsimp only
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [evalNeConvPixel_1x1_eq_evalNeMatmulCell s d _ _ fi si hsi]
        unfold evalNeMatmulCell
        apply congrArg (fun acc => nePoolScaleMul (q15ToFp16 acc) 0x3c00)
        apply list_foldl_congr
        intro acc ci hciMem
        have hci : ci < d := List.mem_range.mp hciMem
        have hSiDiv : si / s = 0 := Nat.div_eq_of_lt hsi
        have hSiMod : si % s = si := Nat.mod_eq_of_lt hsi
        have hReadA :
            (if hc : ci < d ∧ 0 < 1 ∧ si < s then
              tensorValToTensorLogical { c := d, h := 1, w := s } aCF hIn'
                ⟨ci, hc.1⟩ ⟨0, hc.2.1⟩ ⟨si, hc.2.2⟩
             else 0x0000) =
            (if hc : si / s * s + si % s < s ∧ 0 < 1 ∧ ci < d then
              tensorValToTensorLogical { c := s, h := 1, w := d } aSD hA
                ⟨si / s * s + si % s, hc.1⟩ ⟨0, hc.2.1⟩ ⟨ci, hc.2.2⟩
             else 0x0000) := by
          have hc1 : ci < d ∧ 0 < 1 ∧ si < s := ⟨hci, Nat.zero_lt_one, hsi⟩
          have hc2 : si / s * s + si % s < s ∧ 0 < 1 ∧ ci < d := by rw [hSiDiv, hSiMod]; exact ⟨by omega, Nat.zero_lt_one, hci⟩
          rw [dite_eq_left hc1, dite_eq_left hc2]
          unfold tensorValToTensorLogical
          have hA1 : flatIdx4D { c := d, h := 1, w := s } ci 0 si = ci * s + si := by simp [flatIdx4D]
          have hA2 : flatIdx4D { c := s, h := 1, w := d } (si / s * s + si % s) 0 ci = si * d + ci := by
            rw [hSiDiv, hSiMod]; simp [flatIdx4D]
          have hEqLift := haData si ci hsi hci
            (by rw [haCFSh, shapeProd_1_a_1_b]; exact mul_add_lt_mul hci hsi)
            (by rw [haSDSh, shapeProd_1_a_b]; exact mul_add_lt_mul hsi hci)
          dsimp only [liftFp16Tensor] at hEqLift
          have hEqU16 := CoreQuantScalar.fp16.inj hEqLift
          have hf1 : (⟨flatIdx4D { c := d, h := 1, w := s } ci 0 si,
              flatIdx4D_lt_of_logicalToDims hIn' ⟨ci, hci⟩ ⟨0, Nat.zero_lt_one⟩ ⟨si, hsi⟩⟩ : Fin (shapeProd aCF.shape)) =
              ⟨ci * s + si, by rw [haCFSh', shapeProd_1_a_1_b]; exact mul_add_lt_mul hci hsi⟩ := Fin.ext hA1
          have hf2 : (⟨flatIdx4D { c := s, h := 1, w := d } (si / s * s + si % s) 0 ci,
              flatIdx4D_lt_of_logicalToDims hA ⟨si / s * s + si % s, hc2.1⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ci, hci⟩⟩ : Fin (shapeProd aSD.shape)) =
              ⟨si * d + ci, by rw [haSDSh', shapeProd_1_a_b]; exact mul_add_lt_mul hsi hci⟩ := Fin.ext hA2
          rw [hf1, hf2]; exact hEqU16
        have hReadB :
            (if hi : (fi * d + ci) * (1 * 1) + 0 < shapeProd wT.shape then wT.data ⟨_, hi⟩ else 0x0000) =
            (if hc : si / s * d + ci < d ∧ 0 < 1 ∧ fi < f then
              tensorValToTensorLogical { c := d, h := 1, w := f } b hB
                ⟨si / s * d + ci, hc.1⟩ ⟨0, hc.2.1⟩ ⟨fi, hc.2.2⟩
             else 0x0000) := by
          have hwLt : (fi * d + ci) * (1 * 1) + 0 < shapeProd wT.shape := by
            simp only [wT, shapeProd, Nat.mul_one, Nat.add_zero]
            exact mul_add_lt_mul hfi hci
          have hbc : si / s * d + ci < d ∧ 0 < 1 ∧ fi < f := by rw [hSiDiv]; exact ⟨by omega, Nat.zero_lt_one, hfi⟩
          rw [dite_eq_left hwLt, dite_eq_left hbc]
          dsimp only [wT, tensorValToTensorLogical]
          simp only [Nat.mul_one, Nat.add_zero]
          rw [f16BytesToWords_transposeFp162D bBytes d f hd hf hBBytes fi ci hfi hci]
          have hBFl : flatIdx4D { c := d, h := 1, w := f } (si / s * d + ci) 0 fi = ci * f + fi := by
            rw [hSiDiv]; simp [flatIdx4D]
          have hBLt : ci * f + fi < shapeProd b.shape := by
            rw [hBSh, shapeProd_1_a_b]; exact mul_add_lt_mul hci hfi
          have hfB : (⟨flatIdx4D { c := d, h := 1, w := f } (si / s * d + ci) 0 fi,
              flatIdx4D_lt_of_logicalToDims hB ⟨si / s * d + ci, hbc.1⟩ ⟨0, Nat.zero_lt_one⟩ ⟨fi, hfi⟩⟩ : Fin (shapeProd b.shape)) =
              ⟨ci * f + fi, hBLt⟩ := Fin.ext hBFl
          rw [hfB, hBData ci fi hci hfi hBLt]
        simp only [Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        rw [hReadA, hReadB]
      · rename_i hN
        exact False.elim (hN { c := d, h := 1, w := s } { c := f, h := 1, w := s } .none hLogACF hLogOutCF rfl)
  · cases hMm

theorem sdcfRel_u16_pixel {s d : Nat} {aSD aCF : TensorVal UInt16}
    (hRel : SDCFRel s d (liftFp16Tensor aSD) (liftFp16Tensor aCF))
    (hLogSD : logicalToDims? aSD.shape = some { c := s, h := 1, w := d })
    (hLogCF : logicalToDims? aCF.shape = some { c := d, h := 1, w := s })
    (si di : Nat) (hsi : si < s) (hdi : di < d) :
    tensorValToTensorLogical { c := d, h := 1, w := s } aCF hLogCF ⟨di, hdi⟩ ⟨0, Nat.zero_lt_one⟩ ⟨si, hsi⟩ =
    tensorValToTensorLogical { c := s, h := 1, w := d } aSD hLogSD ⟨si, hsi⟩ ⟨0, Nat.zero_lt_one⟩ ⟨di, hdi⟩ := by
  obtain ⟨_, _, hSDSh, hCFSh, hData⟩ := hRel
  have hSDSh' : aSD.shape = [1, s, d] := hSDSh
  have hCFSh' : aCF.shape = [1, d, 1, s] := hCFSh
  have h1 : di * s + si < shapeProd aCF.shape := by rw [hCFSh', shapeProd_1_a_1_b]; exact mul_add_lt_mul hdi hsi
  have h2 : si * d + di < shapeProd aSD.shape := by rw [hSDSh', shapeProd_1_a_b]; exact mul_add_lt_mul hsi hdi
  have hEq := CoreQuantScalar.fp16.inj (hData si di hsi hdi h1 h2)
  unfold tensorValToTensorLogical
  have hf1 : (⟨flatIdx4D { c := d, h := 1, w := s } di 0 si,
      flatIdx4D_lt_of_logicalToDims hLogCF ⟨di, hdi⟩ ⟨0, Nat.zero_lt_one⟩ ⟨si, hsi⟩⟩ : Fin (shapeProd aCF.shape)) =
      ⟨di * s + si, h1⟩ := Fin.ext (by simp [flatIdx4D])
  have hf2 : (⟨flatIdx4D { c := s, h := 1, w := d } si 0 di,
      flatIdx4D_lt_of_logicalToDims hLogSD ⟨si, hsi⟩ ⟨0, Nat.zero_lt_one⟩ ⟨di, hdi⟩⟩ : Fin (shapeProd aSD.shape)) =
      ⟨si * d + di, h2⟩ := Fin.ext (by simp [flatIdx4D])
  rw [hf1, hf2]; exact hEq

theorem tensorToTensorValLogical_sdcf_of_pointwise
    {s d : Nat} (hs : 0 < s) (hd : 0 < d)
    (hLogSD : logicalToDims? [1, s, d] = some { c := s, h := 1, w := d })
    (hLogCF : logicalToDims? [1, d, 1, s] = some { c := d, h := 1, w := s })
    (tSD : Tensor UInt16 { c := s, h := 1, w := d })
    (tCF : Tensor UInt16 { c := d, h := 1, w := s })
    (hPt : ∀ (si : Fin s) (di : Fin d),
      tCF di ⟨0, Nat.zero_lt_one⟩ si = tSD si ⟨0, Nat.zero_lt_one⟩ di) :
    SDCFRel s d
      (liftFp16Tensor (tensorToTensorValLogical [1, s, d] { c := s, h := 1, w := d } hLogSD tSD))
      (liftFp16Tensor (tensorToTensorValLogical [1, d, 1, s] { c := d, h := 1, w := s } hLogCF tCF)) := by
  refine ⟨hs, hd, rfl, rfl, fun si di hsi hdi h1 h2 => ?_⟩
  dsimp only [liftFp16Tensor]
  apply congrArg CoreQuantScalar.fp16
  rw [tensorToTensorValLogical_data_eq [1, d, 1, s] { c := d, h := 1, w := s } hLogCF tCF
        ⟨di, hdi⟩ ⟨0, Nat.zero_lt_one⟩ ⟨si, hsi⟩ (di * s + si) h1 (by simp [flatIdx4D]),
      tensorToTensorValLogical_data_eq [1, s, d] { c := s, h := 1, w := d } hLogSD tSD
        ⟨si, hsi⟩ ⟨0, Nat.zero_lt_one⟩ ⟨di, hdi⟩ (si * d + di) h2 (by simp [flatIdx4D])]
  exact hPt ⟨si, hsi⟩ ⟨di, hdi⟩

theorem evalCoreUnary_cf {s d : Nat} {uop : ElemUnaryOp} {xSD xCF ySD : TensorVal UInt16}
    (hRel : SDCFRel s d (liftFp16Tensor xSD) (liftFp16Tensor xCF))
    (hEv : evalCoreUnaryVal uop xSD { shape := #[1, s, d], dtype := .fp16 } = some [ySD]) :
    ∃ yCF : TensorVal UInt16,
      evalCoreUnaryVal uop xCF { shape := #[1, d, 1, s], dtype := .fp16 } = some [yCF] ∧
      SDCFRel s d (liftFp16Tensor ySD) (liftFp16Tensor yCF) := by
  have ⟨hs, hd, hxSDSh, hxCFSh, _⟩ := hRel
  have hxSDSh' : xSD.shape = [1, s, d] := hxSDSh
  have hxCFSh' : xCF.shape = [1, d, 1, s] := hxCFSh
  have hLogSD : logicalToDims? [1, s, d] = some { c := s, h := 1, w := d } := by
    simp [logicalToDims?, hs, hd]
  have hLogCF : logicalToDims? [1, d, 1, s] = some { c := d, h := 1, w := s } := by
    simp [logicalToDims?, hd, hs]
  unfold evalCoreUnaryVal at hEv ⊢
  simp only [show (DType.fp16 != DType.fp16) = false from rfl, List.toList_toArray,
    Bool.false_eq_true, ↓reduceIte] at hEv ⊢
  split at hEv
  · cases hEv
  · rename_i outD hOutSD
    have hoEq : outD = { c := s, h := 1, w := d } := Option.some.inj (hOutSD.symm.trans hLogSD)
    subst hoEq
    rw [dite_eq_left hxSDSh'] at hEv
    split
    · rename_i hN; rw [hLogCF] at hN; cases hN
    · rename_i outDCF hOutCF
      have hoCF : outDCF = { c := d, h := 1, w := s } := Option.some.inj (hOutCF.symm.trans hLogCF)
      subst hoCF
      rw [dite_eq_left hxCFSh']
      cases hDag : coreUnaryToDagOp? uop with
      | some dagOp =>
        rw [hDag] at hEv; cases hEv
        refine ⟨_, rfl, tensorToTensorValLogical_sdcf_of_pointwise hs hd hOutSD hOutCF _ _ fun si di => ?_⟩
        exact congrArg (evalDagUnaryOp dagOp) (sdcfRel_u16_pixel hRel (hxSDSh' ▸ hOutSD) (hxCFSh' ▸ hOutCF) si.val di.val si.isLt di.isLt)
      | none =>
        rw [hDag] at hEv
        cases uop with
        | log =>
          cases hL2 : extractNeActOp? (.lut .log2) with
          | none => rw [hL2] at hEv; cases hEv
          | some log2Act =>
            rw [hL2] at hEv; cases hEv
            refine ⟨_, rfl, tensorToTensorValLogical_sdcf_of_pointwise hs hd hOutSD hOutCF _ _ fun si di => ?_⟩
            rw [sdcfRel_u16_pixel hRel (hxSDSh' ▸ hOutSD) (hxCFSh' ▸ hOutCF) si.val di.val si.isLt di.isLt]
        | softplus =>
          cases hExp : extractNeActOp? (.lut .exp) with
          | none => rw [hExp] at hEv; cases hEv
          | some expAct =>
            cases hL2 : extractNeActOp? (.lut .log2) with
            | none => rw [hExp, hL2] at hEv; cases hEv
            | some log2Act =>
              rw [hExp, hL2] at hEv; cases hEv
              refine ⟨_, rfl, tensorToTensorValLogical_sdcf_of_pointwise hs hd hOutSD hOutCF _ _ fun si di => ?_⟩
              rw [sdcfRel_u16_pixel hRel (hxSDSh' ▸ hOutSD) (hxCFSh' ▸ hOutCF) si.val di.val si.isLt di.isLt]
        | abs | neg | square | scalarAdd _ | scalarSub _ | scalarRSub _ | scalarMul _ | scalarDiv _ | linearAct _ _ =>
          cases hEv

theorem evalCoreLut_cf {sem : OpSemantics CoreOp CoreQuantScalar} (hsem : LayoutLiftSem sem)
    {s d : Nat} {act : Vane.Lut.NeActSpec} {xSD xCF : TensorVal UInt16} {ySD : TensorVal CoreQuantScalar}
    (hRel : SDCFRel s d (liftFp16Tensor xSD) (liftFp16Tensor xCF))
    (hEv : sem.evalOp (.lut act) [liftFp16Tensor xSD] [{ shape := #[1, s, d], dtype := .fp16 }] = some [ySD]) :
    ∃ yCF : TensorVal CoreQuantScalar,
      sem.evalOp (.lut act) [liftFp16Tensor xCF] [{ shape := #[1, d, 1, s], dtype := .fp16 }] = some [yCF] ∧
      SDCFRel s d ySD yCF := by
  obtain ⟨f, hf⟩ := hsem.lutEval
  have ⟨hs, hd, hxSDSh, hxCFSh, _⟩ := hRel
  have hxSDSh' : xSD.shape = [1, s, d] := hxSDSh
  have hxCFSh' : xCF.shape = [1, d, 1, s] := hxCFSh
  have hLogSD : logicalToDims? [1, s, d] = some { c := s, h := 1, w := d } := by
    simp [logicalToDims?, hs, hd]
  have hLogCF : logicalToDims? [1, d, 1, s] = some { c := d, h := 1, w := s } := by
    simp [logicalToDims?, hd, hs]
  rw [hf act xSD { shape := #[1, s, d], dtype := .fp16 }] at hEv
  rw [hf act xCF { shape := #[1, d, 1, s], dtype := .fp16 }]
  simp only [show (DType.fp16 != DType.fp16) = false from rfl, List.toList_toArray,
    Bool.false_eq_true, ↓reduceIte] at hEv ⊢
  split at hEv
  · rename_i actOp outD hExt hOutSD
    have ho1 : outD = { c := s, h := 1, w := d } := Option.some.inj (hOutSD.symm.trans hLogSD)
    subst ho1
    rw [dite_eq_left hxSDSh'] at hEv
    simp only [Option.map_some, List.map_cons, List.map_nil, Option.some.injEq, List.cons.injEq, and_true] at hEv
    subst hEv
    split
    · rename_i a2 outDCF hA2 hOutCF
      have ha2 : a2 = actOp := Option.some.inj (hA2.symm.trans hExt)
      have ho2 : outDCF = { c := d, h := 1, w := s } := Option.some.inj (hOutCF.symm.trans hLogCF)
      rcases ha2 with rfl
      rcases ho2 with rfl
      rw [dite_eq_left hxCFSh']
      refine ⟨_, rfl, tensorToTensorValLogical_sdcf_of_pointwise hs hd hOutSD hOutCF _ _ fun si di => ?_⟩
      exact congrArg (f a2) (sdcfRel_u16_pixel hRel (hxSDSh' ▸ hOutSD) (hxCFSh' ▸ hOutCF) si.val di.val si.isLt di.isLt)
    · rename_i hN
      exact False.elim (hN actOp { c := d, h := 1, w := s } hExt hLogCF)
  · cases hEv

theorem evalCoreBinary_cf_gen
    {s d : Nat} {bop : ElemBinaryOp} {aSD bSD aCF bCF ySD : TensorVal UInt16}
    (hs : 0 < s) (hd : 0 < d)
    (hLenCF : max aCF.shape.length bCF.shape.length = 4)
    {daSD dbSD daCF dbCF : Vane.Pe.TensorDims}
    (hAlACF : alignToLogical? aCF.shape [1, d, 1, s] = some daCF)
    (hAlBCF : alignToLogical? bCF.shape [1, d, 1, s] = some dbCF)
    (hBcastCF : ({ c := d, h := 1, w := s } : Vane.Pe.TensorDims) = bcastDims daCF dbCF)
    (hBvACF : BcastValid daCF { c := d, h := 1, w := s })
    (hBvBCF : BcastValid dbCF { c := d, h := 1, w := s })
    (hAlASD : alignToLogical? aSD.shape [1, s, d] = some daSD)
    (hAlBSD : alignToLogical? bSD.shape [1, s, d] = some dbSD)
    (hPtA : ∀ (hpa : shapeProd aSD.shape = daSD.c * (daSD.h * daSD.w))
              (hpaCF : shapeProd aCF.shape = daCF.c * (daCF.h * daCF.w))
              (hbA : BcastValid daSD { c := s, h := 1, w := d })
              (si : Fin s) (di : Fin d),
              (tensorValToTensorAligned daCF aCF hpaCF).bget hBvACF di ⟨0, Nat.zero_lt_one⟩ si =
              (tensorValToTensorAligned daSD aSD hpa).bget hbA si ⟨0, Nat.zero_lt_one⟩ di)
    (hPtB : ∀ (hpb : shapeProd bSD.shape = dbSD.c * (dbSD.h * dbSD.w))
              (hpbCF : shapeProd bCF.shape = dbCF.c * (dbCF.h * dbCF.w))
              (hbB : BcastValid dbSD { c := s, h := 1, w := d })
              (si : Fin s) (di : Fin d),
              (tensorValToTensorAligned dbCF bCF hpbCF).bget hBvBCF di ⟨0, Nat.zero_lt_one⟩ si =
              (tensorValToTensorAligned dbSD bSD hpb).bget hbB si ⟨0, Nat.zero_lt_one⟩ di)
    (hEv : evalCoreBinaryVal bop aSD bSD { shape := #[1, s, d], dtype := .fp16 } = some [ySD]) :
    ∃ yCF : TensorVal UInt16,
      evalCoreBinaryVal bop aCF bCF { shape := #[1, d, 1, s], dtype := .fp16 } = some [yCF] ∧
      SDCFRel s d (liftFp16Tensor ySD) (liftFp16Tensor yCF) := by
  have hLogSD : logicalToDims? [1, s, d] = some { c := s, h := 1, w := d } := by
    simp [logicalToDims?, hs, hd]
  have hLogCF : logicalToDims? [1, d, 1, s] = some { c := d, h := 1, w := s } := by
    simp [logicalToDims?, hd, hs]
  have hpaCF : shapeProd aCF.shape = daCF.c * (daCF.h * daCF.w) := shapeProd_of_alignToLogical hAlACF
  have hpbCF : shapeProd bCF.shape = dbCF.c * (dbCF.h * dbCF.w) := shapeProd_of_alignToLogical hAlBCF
  unfold evalCoreBinaryVal at hEv ⊢
  simp only [show (DType.fp16 != DType.fp16) = false from rfl, List.toList_toArray,
    Bool.false_eq_true, ↓reduceIte] at hEv ⊢
  split at hEv
  · cases hEv
  · split at hEv
    · cases hEv
    · rename_i outD hOutSD
      have hoSD : outD = { c := s, h := 1, w := d } := Option.some.inj (hOutSD.symm.trans hLogSD)
      subst hoSD
      rw [hAlASD, hAlBSD] at hEv
      dsimp only at hEv
      split at hEv
      · rename_i hP0
        split at hEv
        · rename_i hb0
          have hLenNotNe : (max aCF.shape.length bCF.shape.length != ([1, d, 1, s] : List Nat).length) = false := by
            rw [hLenCF]; rfl
          rw [hLenNotNe]
          simp only [Bool.false_eq_true, ↓reduceIte]
          split
          · rename_i hN; rw [hLogCF] at hN; cases hN
          · rename_i outDCF hOutCF
            have hoCF : outDCF = { c := d, h := 1, w := s } := Option.some.inj (hOutCF.symm.trans hLogCF)
            subst hoCF
            rw [hAlACF, hAlBCF]
            dsimp only
            rw [dite_eq_left ⟨hpaCF, hpbCF, hBcastCF⟩, dite_eq_left ⟨hBvACF, hBvBCF⟩]
            cases hPe : coreBinaryToPeBinOp? bop with
            | some peBin =>
              rw [hPe] at hEv; cases hEv
              refine ⟨_, rfl, tensorToTensorValLogical_sdcf_of_pointwise hs hd hOutSD hOutCF _ _ fun si di => ?_⟩
              rw [hPtA hP0.1 hpaCF hb0.1 si di, hPtB hP0.2.1 hpbCF hb0.2 si di]
            | none =>
              rw [hPe] at hEv
              cases hInv : extractNeActOp? (.lut .inverse) with
              | none => rw [hInv] at hEv; cases hEv
              | some invAct =>
                rw [hInv] at hEv; cases hEv
                refine ⟨_, rfl, tensorToTensorValLogical_sdcf_of_pointwise hs hd hOutSD hOutCF _ _ fun si di => ?_⟩
                rw [hPtA hP0.1 hpaCF hb0.1 si di, hPtB hP0.2.1 hpbCF hb0.2 si di]
        · cases hEv
      · cases hEv

theorem bget_same_dims {d : Vane.Pe.TensorDims} (t : Tensor UInt16 d)
    (hb : BcastValid d d) (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    t.bget hb ch r col = t ch r col := by
  unfold Tensor.bget bcastIdx
  congr 1
  · apply Fin.ext; dsimp only; split <;> simp_all <;> omega
  · apply Fin.ext; dsimp only; split <;> simp_all <;> omega
  · apply Fin.ext; dsimp only; split <;> simp_all <;> omega

theorem bget_sdcf_eq {s d : Nat} {tSD tCF : TensorVal UInt16}
    (hRel : SDCFRel s d (liftFp16Tensor tSD) (liftFp16Tensor tCF))
    (hpSD : shapeProd tSD.shape = s * (1 * d))
    (hpCF : shapeProd tCF.shape = d * (1 * s))
    (hbSD : BcastValid { c := s, h := 1, w := d } { c := s, h := 1, w := d })
    (hbCF : BcastValid { c := d, h := 1, w := s } { c := d, h := 1, w := s })
    (si : Fin s) (di : Fin d) :
    (tensorValToTensorAligned { c := d, h := 1, w := s } tCF hpCF).bget hbCF di ⟨0, Nat.zero_lt_one⟩ si =
    (tensorValToTensorAligned { c := s, h := 1, w := d } tSD hpSD).bget hbSD si ⟨0, Nat.zero_lt_one⟩ di := by
  rw [bget_same_dims, bget_same_dims]
  obtain ⟨_, _, hSDSh, hCFSh, hData⟩ := hRel
  have hSDSh' : tSD.shape = [1, s, d] := hSDSh
  have hCFSh' : tCF.shape = [1, d, 1, s] := hCFSh
  unfold tensorValToTensorAligned
  have h1 : di.val * s + si.val < shapeProd tCF.shape := by rw [hCFSh', shapeProd_1_a_1_b]; exact mul_add_lt_mul di.isLt si.isLt
  have h2 : si.val * d + di.val < shapeProd tSD.shape := by rw [hSDSh', shapeProd_1_a_b]; exact mul_add_lt_mul si.isLt di.isLt
  have h1' : flatIdx4D { c := d, h := 1, w := s } di.val 0 si.val < shapeProd tCF.shape := by
    simpa [flatIdx4D] using h1
  have h2' : flatIdx4D { c := s, h := 1, w := d } si.val 0 di.val < shapeProd tSD.shape := by
    simpa [flatIdx4D] using h2
  have hf1 : (⟨flatIdx4D { c := d, h := 1, w := s } di.val 0 si.val, h1'⟩ : Fin (shapeProd tCF.shape)) = ⟨di.val * s + si.val, h1⟩ :=
    Fin.ext (by simp [flatIdx4D])
  have hf2 : (⟨flatIdx4D { c := s, h := 1, w := d } si.val 0 di.val, h2'⟩ : Fin (shapeProd tSD.shape)) = ⟨si.val * d + di.val, h2⟩ :=
    Fin.ext (by simp [flatIdx4D])
  dsimp only
  rw [hf1, hf2]
  exact CoreQuantScalar.fp16.inj (hData si.val di.val si.isLt di.isLt h1 h2)

theorem evalCoreBinary_cf_both
    {s d : Nat} {bop : ElemBinaryOp} {aSD bSD aCF bCF ySD : TensorVal UInt16}
    (hRelA : SDCFRel s d (liftFp16Tensor aSD) (liftFp16Tensor aCF))
    (hRelB : SDCFRel s d (liftFp16Tensor bSD) (liftFp16Tensor bCF))
    (hEv : evalCoreBinaryVal bop aSD bSD { shape := #[1, s, d], dtype := .fp16 } = some [ySD]) :
    ∃ yCF : TensorVal UInt16,
      evalCoreBinaryVal bop aCF bCF { shape := #[1, d, 1, s], dtype := .fp16 } = some [yCF] ∧
      SDCFRel s d (liftFp16Tensor ySD) (liftFp16Tensor yCF) := by
  have ⟨hs, hd, haSDSh, haCFSh, _⟩ := hRelA
  have ⟨_, _, hbSDSh, hbCFSh, _⟩ := hRelB
  have haSDSh' : aSD.shape = [1, s, d] := haSDSh
  have haCFSh' : aCF.shape = [1, d, 1, s] := haCFSh
  have hbSDSh' : bSD.shape = [1, s, d] := hbSDSh
  have hbCFSh' : bCF.shape = [1, d, 1, s] := hbCFSh
  refine evalCoreBinary_cf_gen hs hd (by rw [haCFSh', hbCFSh']; rfl)
    (daSD := { c := s, h := 1, w := d }) (dbSD := { c := s, h := 1, w := d })
    (daCF := { c := d, h := 1, w := s }) (dbCF := { c := d, h := 1, w := s })
    (by rw [haCFSh']; simp [alignToLogical?, hs, hd])
    (by rw [hbCFSh']; simp [alignToLogical?, hs, hd])
    (by simp [bcastDims])
    ⟨hd, Nat.zero_lt_one, hs, Or.inr rfl, Or.inl rfl, Or.inr rfl⟩
    ⟨hd, Nat.zero_lt_one, hs, Or.inr rfl, Or.inl rfl, Or.inr rfl⟩
    (by rw [haSDSh']; simp [alignToLogical?, hs, hd])
    (by rw [hbSDSh']; simp [alignToLogical?, hs, hd])
    (fun hpa hpaCF hbA si di => bget_sdcf_eq hRelA hpa hpaCF hbA _ si di)
    (fun hpb hpbCF hbB si di => bget_sdcf_eq hRelB hpb hpbCF hbB _ si di)
    hEv

@[expose]
def ClassifyBinaryConstResult (s d : Nat) (cSh : Array Nat) (cBytes : ByteArray)
    (cSD : TensorVal UInt16) : Prop :=
  0 < s ∧ 0 < d ∧
  cSh.all (· > 0) = true ∧
  cSh.size = 4 ∧
  cBytes.size = 2 * shapeProd cSh.toList ∧
  ∃ (dcSD dcCF : Vane.Pe.TensorDims) (_hAlSD : alignToLogical? cSD.shape [1, s, d] = some dcSD)
    (_hAlCF : alignToLogical? cSh.toList [1, d, 1, s] = some dcCF)
    (hBvCF : BcastValid dcCF { c := d, h := 1, w := s }),
    bcastDims { c := d, h := 1, w := s } dcCF = { c := d, h := 1, w := s } ∧
    bcastDims dcCF { c := d, h := 1, w := s } = { c := d, h := 1, w := s } ∧
    let cCF : TensorVal UInt16 := {
      shape := cSh.toList
      data := fun idx => (f16BytesToWords cBytes).getD idx.val 0x0000
    }
    ∀ (hpSD : shapeProd cSD.shape = dcSD.c * (dcSD.h * dcSD.w))
      (hpCF : shapeProd cCF.shape = dcCF.c * (dcCF.h * dcCF.w))
      (hbSD : BcastValid dcSD { c := s, h := 1, w := d })
      (si : Fin s) (di : Fin d),
      (tensorValToTensorAligned dcCF cCF hpCF).bget hBvCF di ⟨0, Nat.zero_lt_one⟩ si =
      (tensorValToTensorAligned dcSD cSD hpSD).bget hbSD si ⟨0, Nat.zero_lt_one⟩ di

theorem classifyBinaryConstCF_cases {s d : Nat} {cInfo : StaticFp16Info}
    {kind : BinaryConstCFKind} {cSh : Array Nat} {cBytes : ByteArray}
    (hCls : classifyBinaryConstCF s d cInfo = some (kind, cSh, cBytes)) :
    0 < s ∧ 0 < d ∧
      (((cInfo.shape.toList = [] ∨ cInfo.shape.toList = [1] ∨
          cInfo.shape.toList = [1, 1] ∨ cInfo.shape.toList = [1, 1, 1]) ∧
          cInfo.bytes.size = 2 ∧ kind = .scalar ∧ cSh = #[1, 1, 1, 1] ∧ cBytes = cInfo.bytes) ∨
       ((cInfo.shape.toList = [d] ∨ cInfo.shape.toList = [1, d] ∨
          cInfo.shape.toList = [1, 1, d]) ∧
          cInfo.bytes.size = 2 * d ∧ kind = .channel ∧ cSh = #[1, d, 1, 1] ∧ cBytes = cInfo.bytes) ∨
       (cInfo.shape.toList = [1, s, d] ∧
          cInfo.bytes.size = 2 * (s * d) ∧ kind = .full ∧ cSh = #[1, d, 1, s] ∧
          cBytes = transposeFp162D cInfo.bytes s d)) := by
  unfold classifyBinaryConstCF at hCls
  by_cases hZero : (s == 0 || d == 0) = true
  · simp [hZero] at hCls
  · simp only [hZero, Bool.false_eq_true, ↓reduceIte] at hCls
    have hs : 0 < s := by
      cases hs0 : s with | zero => simp [hs0] at hZero | succ _ => omega
    have hd : 0 < d := by
      cases hd0 : d with | zero => simp [hd0] at hZero | succ _ => omega
    refine ⟨hs, hd, ?_⟩
    split at hCls <;> first
      | cases hCls
      | (rename_i hL
         obtain ⟨hCond, hEq⟩ := option_ite_some_none hCls
         simp only [Bool.and_eq_true, beq_iff_eq] at hCond
         rcases Prod.mk.inj (Option.some.inj hEq) with ⟨rfl, hEq2⟩
         rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
         first
           | exact Or.inl ⟨by simp [hL], hCond, rfl, rfl, rfl⟩
           | (rcases hCond with ⟨rfl, hBd⟩
              exact Or.inr (Or.inl ⟨by simp [hL], hBd, rfl, rfl, rfl⟩))
           | (rcases hCond with ⟨⟨hEqS, hEqD⟩, hBsd⟩
              rcases hEqS.symm with rfl; rcases hEqD.symm with rfl
              exact Or.inr (Or.inr ⟨hL, hBsd, rfl, rfl, rfl⟩)))

theorem classifyBinaryConstCF_spec
    {s d : Nat} {cInfo : StaticFp16Info} {kind : BinaryConstCFKind} {cSh : Array Nat} {cBytes : ByteArray}
    {cSD : TensorVal UInt16}
    (hCls : classifyBinaryConstCF s d cInfo = some (kind, cSh, cBytes))
    (hSt : StaticRel cInfo.shape.toList cInfo.bytes (liftFp16Tensor cSD)) :
    ClassifyBinaryConstResult s d cSh cBytes cSD := by
  obtain ⟨hBSz, hcSh, _, hcData⟩ := hSt
  have hcSh' : cSD.shape = cInfo.shape.toList := hcSh
  have hcData' : ∀ (idx : Fin (shapeProd cSD.shape)),
      cSD.data idx = (f16BytesToWords cInfo.bytes).getD idx.val 0x0000 := fun idx =>
    CoreQuantScalar.fp16.inj (hcData idx)
  obtain ⟨hs, hd, hCases⟩ := classifyBinaryConstCF_cases hCls
  rcases hCases with ⟨hSh, hB2, rfl, rfl, rfl⟩ | ⟨hSh, hBd, rfl, rfl, rfl⟩ | ⟨hSh, hBsd, rfl, rfl, rfl⟩
  · have hAlSD : alignToLogical? cSD.shape [1, s, d] = some { c := 1, h := 1, w := 1 } := by
      rw [hcSh']; rcases hSh with h | h | h | h <;> (rw [h]; simp [alignToLogical?, hs, hd])
    have hPosSh : (#[1, 1, 1, 1] : Array Nat).all (· > 0) = true := by
      rw [← Array.all_toList]; decide
    refine ⟨hs, hd, hPosSh, rfl, by simp [shapeProd, hB2],
      { c := 1, h := 1, w := 1 }, { c := 1, h := 1, w := 1 }, hAlSD,
      by simp [alignToLogical?, hd, hs],
      ⟨Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩,
      by simp [bcastDims, Nat.max_eq_left hs, Nat.max_eq_left hd],
      by simp [bcastDims, Nat.max_eq_right hs, Nat.max_eq_right hd],
      fun hpSD hpCF hbSD si di => ?_⟩
    unfold Tensor.bget tensorValToTensorAligned
    dsimp only
    rw [hcData']
    simp [flatIdx4D, bcastIdx]
  · have hAlSD : alignToLogical? cSD.shape [1, s, d] = some { c := 1, h := 1, w := d } := by
      rw [hcSh']; rcases hSh with h | h | h <;> (rw [h]; simp [alignToLogical?, hs, hd])
    have hPosSh : (#[1, d, 1, 1] : Array Nat).all (· > 0) = true := by
      rw [← Array.all_toList]; simp [hd]
    refine ⟨hs, hd, hPosSh, rfl, by simp [shapeProd, hBd],
      { c := 1, h := 1, w := d }, { c := d, h := 1, w := 1 }, hAlSD,
      by simp [alignToLogical?, hd, hs],
      ⟨hd, Nat.zero_lt_one, Nat.zero_lt_one, Or.inr rfl, Or.inl rfl, Or.inl rfl⟩,
      by simp [bcastDims, Nat.max_eq_left hs],
      by simp [bcastDims, Nat.max_eq_right hs],
      fun hpSD hpCF hbSD si di => ?_⟩
    unfold Tensor.bget tensorValToTensorAligned
    dsimp only
    rw [hcData']
    simp [flatIdx4D, bcastIdx]
  · have hPosSh : (#[1, d, 1, s] : Array Nat).all (· > 0) = true := by
      rw [← Array.all_toList]; simp [hs, hd]
    have hTrSz : (transposeFp162D cInfo.bytes s d).size = 2 * shapeProd [1, d, 1, s] := by
      rw [shapeProd_1_a_1_b]
      exact transposeFp162D_size cInfo.bytes s d hs hd hBsd
    have hBvFull : BcastValid { c := d, h := 1, w := s } { c := d, h := 1, w := s } :=
      ⟨hd, Nat.zero_lt_one, hs, Or.inr rfl, Or.inl rfl, Or.inr rfl⟩
    refine ⟨hs, hd, hPosSh, rfl, hTrSz,
      { c := s, h := 1, w := d }, { c := d, h := 1, w := s },
      by rw [hcSh', hSh]; simp [alignToLogical?, hs, hd],
      by simp [alignToLogical?, hs, hd],
      hBvFull,
      by simp [bcastDims],
      by simp [bcastDims],
      fun hpSD hpCF hbSD si di => ?_⟩
    rw [bget_same_dims, bget_same_dims]
    unfold tensorValToTensorAligned
    dsimp only
    rw [hcData']
    simp only [flatIdx4D, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
    exact f16BytesToWords_transposeFp162D cInfo.bytes s d hs hd hBsd di.val si.val di.isLt si.isLt

theorem evalCoreBinary_cf_constRight
    {s d : Nat} {bop : ElemBinaryOp} {aSD aCF bSD ySD : TensorVal UInt16}
    {bInfo : StaticFp16Info} {kind : BinaryConstCFKind} {cSh : Array Nat} {cBytes : ByteArray}
    (hRelA : SDCFRel s d (liftFp16Tensor aSD) (liftFp16Tensor aCF))
    (hStB : StaticRel bInfo.shape.toList bInfo.bytes (liftFp16Tensor bSD))
    (hCls : classifyBinaryConstCF s d bInfo = some (kind, cSh, cBytes))
    (hEv : evalCoreBinaryVal bop aSD bSD { shape := #[1, s, d], dtype := .fp16 } = some [ySD]) :
    let cCF : TensorVal UInt16 := {
      shape := cSh.toList
      data := fun idx => (f16BytesToWords cBytes).getD idx.val 0x0000
    }
    ∃ yCF : TensorVal UInt16,
      evalCoreBinaryVal bop aCF cCF { shape := #[1, d, 1, s], dtype := .fp16 } = some [yCF] ∧
      SDCFRel s d (liftFp16Tensor ySD) (liftFp16Tensor yCF) := by
  have ⟨hs, hd, haSDSh, haCFSh, _⟩ := hRelA
  obtain ⟨_, _, _, hcSz4, _, dcSD, dcCF, hAlBSD, hAlBCF, hBvBCF, hBcastR, _, hPtB⟩ :=
    classifyBinaryConstCF_spec hCls hStB
  have haSDSh' : aSD.shape = [1, s, d] := haSDSh
  have haCFSh' : aCF.shape = [1, d, 1, s] := haCFSh
  refine evalCoreBinary_cf_gen hs hd (by rw [haCFSh']; simp [hcSz4])
    (daSD := { c := s, h := 1, w := d }) (dbSD := dcSD)
    (daCF := { c := d, h := 1, w := s }) (dbCF := dcCF)
    (by rw [haCFSh']; simp [alignToLogical?, hs, hd])
    hAlBCF hBcastR.symm ⟨hd, Nat.zero_lt_one, hs, Or.inr rfl, Or.inl rfl, Or.inr rfl⟩ hBvBCF
    (by rw [haSDSh']; simp [alignToLogical?, hs, hd])
    hAlBSD
    (fun hpa hpaCF hbA si di => bget_sdcf_eq hRelA hpa hpaCF hbA _ si di)
    hPtB hEv

theorem evalCoreBinary_cf_constLeft
    {s d : Nat} {bop : ElemBinaryOp} {aSD bSD bCF ySD : TensorVal UInt16}
    {aInfo : StaticFp16Info} {kind : BinaryConstCFKind} {cSh : Array Nat} {cBytes : ByteArray}
    (hRelB : SDCFRel s d (liftFp16Tensor bSD) (liftFp16Tensor bCF))
    (hStA : StaticRel aInfo.shape.toList aInfo.bytes (liftFp16Tensor aSD))
    (hCls : classifyBinaryConstCF s d aInfo = some (kind, cSh, cBytes))
    (hEv : evalCoreBinaryVal bop aSD bSD { shape := #[1, s, d], dtype := .fp16 } = some [ySD]) :
    let cCF : TensorVal UInt16 := {
      shape := cSh.toList
      data := fun idx => (f16BytesToWords cBytes).getD idx.val 0x0000
    }
    ∃ yCF : TensorVal UInt16,
      evalCoreBinaryVal bop cCF bCF { shape := #[1, d, 1, s], dtype := .fp16 } = some [yCF] ∧
      SDCFRel s d (liftFp16Tensor ySD) (liftFp16Tensor yCF) := by
  have ⟨hs, hd, hbSDSh, hbCFSh, _⟩ := hRelB
  obtain ⟨_, _, _, hcSz4, _, dcSD, dcCF, hAlASD, hAlACF, hBvACF, _, hBcastL, hPtA⟩ :=
    classifyBinaryConstCF_spec hCls hStA
  have hbSDSh' : bSD.shape = [1, s, d] := hbSDSh
  have hbCFSh' : bCF.shape = [1, d, 1, s] := hbCFSh
  refine evalCoreBinary_cf_gen hs hd (by rw [hbCFSh']; simp [hcSz4])
    (daSD := dcSD) (dbSD := { c := s, h := 1, w := d })
    (daCF := dcCF) (dbCF := { c := d, h := 1, w := s })
    hAlACF (by rw [hbCFSh']; simp [alignToLogical?, hs, hd])
    hBcastL.symm hBvACF ⟨hd, Nat.zero_lt_one, hs, Or.inr rfl, Or.inl rfl, Or.inr rfl⟩
    hAlASD (by rw [hbSDSh']; simp [alignToLogical?, hs, hd])
    hPtA
    (fun hpb hpbCF hbB si di => bget_sdcf_eq hRelB hpb hpbCF hbB _ si di)
    hEv

end Vane.Proofs
