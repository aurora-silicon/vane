module

public import Vane.Spec.CoreFp16Sem
import Vane.Proofs.ProofHelpers
import Vane.Proofs.BackendDag
import Vane.Proofs.BackendStripDag
import Vane.Proofs.BackendWStripDag
import Vane.Proofs.MachineFootprint.Refinement
public import Vane.Proofs.VerifyTile.Partition
public import Vane.Proofs.VerifyTile.Axis
public import Vane.Proofs.VerifyTile.Env
public import Vane.Proofs.VerifyTile.NodePairs

public section

/-!
# Shared 2D Spatial Tiling Concurrent Soundness Proof Base (`Vane.Proofs.VerifyTile`)

Proves the shared core soundness lemmas for `Vane.VerifyTile` consumed by
`Vane.Proofs.VerifyTileView` (which proves full end-to-end concurrent HWX soundness for
`Vane.VerifyTileView.VerifiedTiledWithViews` including all 6 spatial view macros):

Key theorems:
- `validateOutputPartition_sound`: exact completeness (every pixel `(y, x)` covered) and
  uniqueness (pairwise disjointness) of validated 2D output tile partitions.
- `validateTileNodes_sound`: 2D spatial locality & receptive-field translation equivariance of
  `evalDagNodes` across all single-node tileable ops (`unary`, `binary`, `neConv` incl. phase-conv
  & zero-weight `constGen`, `neConvQuant`, `pePool`, `nePool`, `cSlice`, `cConcat`,
  `neChannelReduce`, `constAnchor`).
- `validateCompiledTileProgram_sound` & `validateAllTilePrograms_sound`: per-program HWX binding
  and concurrent trace refinement across single-DAG, H-strip, and W-strip tile programs.
- `runTiledConcurrentStep_sound`, `tileInput_cast_props`, and `validateTiled_oneStep_pixel`:
  tile-by-tile concurrent execution and output stitching loop soundness.
-/

namespace Vane.Proofs

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.Tiling
open Vane.Pe
open Vane.Quant
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidateDag
open Vane.Backend.ValidateStripDag
open Vane.Backend.ValidateWStripDag
open Vane.Backend.SyncAndEmit
open Vane.Backend.SpatialTile
open Vane.VerifyTile
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs.ProofHelpers
-- ============================================================================
-- 6. Structural `HwxInfo` Binding, Per-Tile HWX Soundness & E2E Theorems
-- ============================================================================

private theorem listEqBy_eq {α : Type} {eq : α → α → Bool}
    (hEq : ∀ x y, eq x y = true → x = y) :
    ∀ {a b : List α}, listEqBy eq a b = true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    unfold listEqBy at h
    simp only [Bool.and_eq_true] at h
    rw [hEq x y h.1, listEqBy_eq hEq h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

private theorem arrayEqBy_eq {α : Type} {eq : α → α → Bool}
    (hEq : ∀ x y, eq x y = true → x = y) {a b : Array α}
    (h : arrayEqBy eq a b = true) : a = b := by
  unfold arrayEqBy at h
  cases a; cases b
  simpa using listEqBy_eq hEq h

private theorem sectionInfoEq_eq {a b : SectionInfo}
    (h : sectionInfoEq a b = true) : a = b := by
  cases a; cases b
  unfold sectionInfoEq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; subst h8; subst h9; subst h10
  rfl

private theorem optSectionInfoEq_eq {a b : Option SectionInfo}
    (h : optSectionInfoEq a b = true) : a = b := by
  cases a <;> cases b <;> unfold optSectionInfoEq at h
  · rfl
  · cases h
  · cases h
  · exact congrArg some (sectionInfoEq_eq h)

private theorem validatedSurfaceEq_eq {a b : ValidatedSurface}
    (h : validatedSurfaceEq a b = true) : a = b := by
  cases a with | mk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
  cases b with | mk b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 =>
  unfold validatedSurfaceEq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
  have hDir : a3 = b3 := by
    cases a3 <;> cases b3 <;> unfold surfaceDirectionEq at h3 <;> first | rfl | cases h3
  have hs := sectionInfoEq_eq h12
  subst h1; subst h2; subst hDir; subst h4; subst h5; subst h6; subst h7; subst h8; subst h9; subst h10; subst h11; subst hs; subst h13
  rfl

private theorem taskStreamInfoEq_eq {a b : TaskStreamInfo}
    (h : taskStreamInfoEq a b = true) : a = b := by
  cases a; cases b
  unfold taskStreamInfoEq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
  rfl

/-- Exact Leibniz equality soundness for `hwxInfoEq`: binding `p.compiled.info` to
    `validateHwx p.compiled.hwx` guarantees all 19 fields of `HwxInfo` are identically equal. -/
theorem hwxInfoEq_eq {a b : HwxInfo} (h : hwxInfoEq a b = true) : a = b := by
  cases a with | mk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 =>
  cases b with | mk b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 =>
  unfold hwxInfoEq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩
  have hTgt : a1 = b1 := by cases a1 <;> cases b1 <;> first | rfl | (revert h1; decide)
  have hs2 := sectionInfoEq_eq h2
  have hs3 := sectionInfoEq_eq h3
  have hs4 := optSectionInfoEq_eq h4
  have hs5 := optSectionInfoEq_eq h5
  have hs8 := arrayEqBy_eq (fun _ _ => validatedSurfaceEq_eq) h8
  have hs11 : a11 = b11 := by cases a11; cases b11; exact congrArg ByteArray.mk h11
  have hs13 := taskStreamInfoEq_eq h13
  subst hTgt; subst hs2; subst hs3; subst hs4; subst hs5; subst h6; subst h7; subst hs8
  subst h9; subst h10; subst hs11; subst h12; subst hs13; subst h14; subst h15; subst h16; subst h17; subst h18; subst h19
  rfl

theorem validateFullOutputsSpatial_sound {H W : Nat} :
    ∀ {outs : List DagAneOutput} {totC : Nat},
      validateFullOutputsSpatial H W outs = .ok totC →
      ∀ o ∈ outs, o.dims.h = H ∧ o.dims.w = W
  | [], _, _, _, hm => by cases hm
  | o :: rest, totC, hVal, o', hm => by
    unfold validateFullOutputsSpatial at hVal
    have h1 := except_ite_throw_ok hVal
    obtain ⟨_, hRest, _⟩ := except_bind_ok h1.2
    rcases List.mem_cons.mp hm with rfl | hMem
    · have := h1.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this; exact this
    · exact validateFullOutputsSpatial_sound hRest o' hMem

private theorem validateTileProgramOutputs_eq {pOutH pOutW : Nat} :
    ∀ {fOuts tOuts : List DagAneOutput},
      validateTileProgramOutputs pOutH pOutW fOuts tOuts = .ok () →
      tOuts = fOuts.map fun o => { o with dims := { c := o.dims.c, h := pOutH, w := pOutW } }
  | [], [], _ => rfl
  | fo :: fRest, to :: tRest, hVal => by
    unfold validateTileProgramOutputs at hVal
    have h1 := except_ite_throw_ok hVal
    have hEqs : fo.id = to.id ∧ fo.dims.c = to.dims.c ∧ to.dims.h = pOutH ∧ to.dims.w = pOutW := by
      have := h1.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
      exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
    have hRec := validateTileProgramOutputs_eq h1.2
    cases fo with | mk fid fd => cases fd with | mk fc fh fw =>
    cases to with | mk tid td => cases td with | mk tc th tw =>
    dsimp only at hEqs ⊢
    rcases hEqs with ⟨rfl, rfl, rfl, rfl⟩
    rw [hRec]; rfl
  | [], _ :: _, hVal => by cases hVal
  | _ :: _, [], hVal => by cases hVal

private theorem validateTileOutputsCovered_mem
    {env : List (ValueId × TileValState)} {p : CompiledTileProgram} {t : TilePlacement}
    {fullOutH fullOutW : Nat} :
    ∀ {outs : List DagAneOutput},
      validateTileOutputsCovered env p t fullOutH fullOutW outs = .ok () →
      ∀ o ∈ outs,
        ∃ outY outX,
          lookupTileState env o.id = some (.spatial outY outX) ∧
          outY.fullDim = fullOutH ∧ outX.fullDim = fullOutW ∧
          outY.tileDim = p.outH ∧ outX.tileDim = p.outW ∧
          outY.origin + t.cropY = t.outY0 ∧ outX.origin + t.cropX = t.outX0 ∧
          outY.validLo ≤ t.outY0 ∧ t.outY0 + t.outH ≤ outY.validHi ∧
          outX.validLo ≤ t.outX0 ∧ t.outX0 + t.outW ≤ outX.validHi
  | [], _, _, hm => by cases hm
  | o :: rest, hVal, o', hm => by
    unfold validateTileOutputsCovered at hVal
    cases hLu : lookupTileState env o.id with
    | none => rw [hLu] at hVal; cases hVal
    | some st =>
      rw [hLu] at hVal; have hVal := except_bind_pure_ok hVal
      cases st with
      | broadcast1x1 => cases hVal
      | constAnchor => cases hVal
      | spatial outY outX =>
        have h1 := except_ite_throw_ok hVal
        have h2 := except_ite_throw_ok h1.2
        have h3 := except_ite_throw_ok h2.2
        have h4 := except_ite_throw_ok h3.2
        rcases List.mem_cons.mp hm with rfl | hMem
        · have hd := h1.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hd
          have ho := h2.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at ho
          have hy := h3.1; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at hy
          have hx := h4.1; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at hx
          exact ⟨outY, outX, hLu, hd.1.1.1, hd.1.1.2, hd.1.2, hd.2, ho.1, ho.2, hy.1, hy.2, hx.1, hx.2⟩
        · exact validateTileOutputsCovered_mem h4.2 o' hMem

theorem array_getElem_congr_vt {α : Type} {a b : Array α} (h : a = b) {i : Nat}
    (ha : i < a.size) (hb : i < b.size) : a[i]'ha = b[i]'hb := by
  cases h; rfl

private theorem initMultiDagEnv_singleton (desc : MultiDagAneDesc) (xs : desc.Inputs)
    (hNoSt : desc.staticInputs.isEmpty = true) (hSz : desc.runtimeInputs.size = 1) :
    initMultiDagEnv desc xs =
      [((desc.runtimeInputs[0]'(by omega)).id, ⟨(desc.runtimeInputs[0]'(by omega)).dims, xs ⟨0, by omega⟩⟩)] := by
  have hRt : desc.runtimeInputs = desc.inputs := runtimeDagInputs_eq_of_static_empty hNoSt
  have hInSz : desc.inputs.size = 1 := by rw [← hRt]; exact hSz
  unfold initMultiDagEnv
  have h1 : ∀ (n : Nat) (f : Fin n → ValueId × DagVal) (hn : n = 1),
      List.ofFn f = [f ⟨0, by omega⟩] := by
    intro n f hn; subst hn; rfl
  rw [h1 desc.inputs.size _ hInSz]
  have h0Eq : desc.runtimeInputs[0]'(by omega) = desc.inputs[0]'(by omega) :=
    array_getElem_congr_vt hRt _ _
  have hNotSt0 : (desc.inputs[0]'(by omega)).staticData? = none := by
    have hMem : desc.runtimeInputs[0]'(by omega) ∈ desc.inputs.toList.filter (!·.isStatic) := by
      have h := Array.getElem_mem_toList (xs := desc.runtimeInputs) (i := 0) (by omega)
      change _ ∈ (desc.inputs.filter (!·.isStatic)).toList at h
      rwa [Array.toList_filter] at h
    have hF := (List.mem_filter.mp hMem).2
    rw [h0Eq] at hF
    cases hsd : (desc.inputs[0]'(by omega)).staticData? with
    | none => rfl
    | some _ => unfold DagAneInput.isStatic at hF; rw [hsd] at hF; cases hF
  have hCastPair : ∀ (a b : DagAneInput) (heq : a = b) (t : Tensor UInt16 a.dims),
      ((b.id, (⟨b.dims, heq ▸ t⟩ : DagVal)) : ValueId × DagVal) = (a.id, ⟨a.dims, t⟩) := by
    intro a b heq t; subst heq; rfl
  congr 1
  unfold dagInputTensor
  split
  · rename_i ws hsd; simp only [Fin.getElem_fin] at hsd; rw [hNotSt0] at hsd; cases hsd
  · rename_i hsd
    dsimp only
    exact hCastPair (desc.runtimeInputs[0]'(by omega)) (desc.inputs[0]'(by omega)) _ (xs ⟨0, by omega⟩)

theorem inputSurfaces_singleton (desc : MultiDagAneDesc) (xs : desc.Inputs)
    (hSz : desc.runtimeInputs.size = 1) :
    desc.inputSurfaces xs =
      #[surfaceOf (desc.runtimeInputs[0]'(by omega)).dims (xs ⟨0, by omega⟩)] := by
  unfold MultiDagAneDesc.inputSurfaces
  have h1 : ∀ (n : Nat) (f : Fin n → Machine.Surface UInt16) (hn : n = 1),
      Array.ofFn f = #[f ⟨0, by omega⟩] := by
    intro n f hn; subst hn; rfl
  exact h1 desc.runtimeInputs.size _ hSz

theorem validateOneTile_initMatch
    {fullDesc tileDesc : MultiDagAneDesc} {p : CompiledTileProgram} {t : TilePlacement}
    (hFullNoSt : fullDesc.staticInputs.isEmpty = true) (hTileNoSt : tileDesc.staticInputs.isEmpty = true)
    (hFullInSz : fullDesc.runtimeInputs.size = 1) (hTileInSz : tileDesc.runtimeInputs.size = 1)
    (hInId : (tileDesc.runtimeInputs[0]'(by omega)).id = (fullDesc.runtimeInputs[0]'(by omega)).id)
    (hInDims : (tileDesc.runtimeInputs[0]'(by omega)).dims =
      { c := (fullDesc.runtimeInputs[0]'(by omega)).dims.c, h := p.inH, w := p.inW })
    (hInBndY : t.inY0 + p.inH ≤ (fullDesc.runtimeInputs[0]'(by omega)).dims.h)
    (hInBndX : t.inX0 + p.inW ≤ (fullDesc.runtimeInputs[0]'(by omega)).dims.w)
    (fullXs : fullDesc.Inputs) (tileXs : tileDesc.Inputs)
    (hTileXsEq : tileXs ⟨0, by omega⟩ = hInDims.symm ▸
      extractTileInputTensor (fullDesc.runtimeInputs[0]'(by omega)).dims (fullXs ⟨0, by omega⟩)
        t.inY0 t.inX0 p.inH p.inW) :
    let fullIn := fullDesc.runtimeInputs[0]'(by omega)
    let initY : AxisValidState := { fullDim := fullIn.dims.h, tileDim := p.inH, origin := t.inY0, validLo := t.inY0, validHi := t.inY0 + p.inH }
    let initX : AxisValidState := { fullDim := fullIn.dims.w, tileDim := p.inW, origin := t.inX0, validLo := t.inX0, validHi := t.inX0 + p.inW }
    TileEnvMatches [(fullIn.id, .spatial initY initX)]
      (initMultiDagEnv fullDesc fullXs) (initMultiDagEnv tileDesc tileXs) := by
  intro fullIn initY initX v st hlu
  unfold lookupTileState at hlu
  by_cases hveq : fullIn.id == v
  · simp only [hveq, ↓reduceIte, Option.some.injEq] at hlu
    subst hlu
    refine ⟨⟨Nat.le_refl _, Nat.le_add_right _ _, hInBndY, Nat.le_refl _⟩,
            ⟨Nat.le_refl _, Nat.le_add_right _ _, hInBndX, Nat.le_refl _⟩,
            fun fd ft td tt hFLu hTLu => ?_⟩
    rw [initMultiDagEnv_singleton fullDesc fullXs hFullNoSt hFullInSz] at hFLu
    rw [initMultiDagEnv_singleton tileDesc tileXs hTileNoSt hTileInSz] at hTLu
    have hvF : (fullDesc.runtimeInputs[0]'(by omega)).id == v := hveq
    have hvT : (tileDesc.runtimeInputs[0]'(by omega)).id == v := by rw [hInId]; exact hveq
    unfold lookupDagVal at hFLu hTLu
    rw [ite_pos' hvF] at hFLu
    rw [ite_pos' hvT] at hTLu
    simp only [Option.some.injEq, Sigma.mk.injEq] at hFLu hTLu
    rcases hFLu with ⟨rfl, hft⟩; rcases hTLu with ⟨rfl, htt⟩
    cases eq_of_heq hft; cases eq_of_heq htt
    have hTdC : (tileDesc.runtimeInputs[0]'(by omega)).dims.c = fullIn.dims.c := by rw [hInDims]
    have hTdH : (tileDesc.runtimeInputs[0]'(by omega)).dims.h = p.inH := by rw [hInDims]
    have hTdW : (tileDesc.runtimeInputs[0]'(by omega)).dims.w = p.inW := by rw [hInDims]
    refine ⟨hTdC.symm, rfl, rfl, hTdH, hTdW, fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_⟩
    dsimp only [initY, initX] at hyLo hyHi hxLo hxHi hyT hxT
    rw [hTileXsEq]
    have hCast : ∀ (d1 d2 : TensorDims) (heq : d1 = d2) (ten : Tensor UInt16 d1)
        (c' r' w' : Nat) (hc1 : c' < d1.c) (hr1 : r' < d1.h) (hw1 : w' < d1.w)
        (hc2 : c' < d2.c) (hr2 : r' < d2.h) (hw2 : w' < d2.w),
        (heq ▸ ten) ⟨c', hc2⟩ ⟨r', hr2⟩ ⟨w', hw2⟩ = ten ⟨c', hc1⟩ ⟨r', hr1⟩ ⟨w', hw1⟩ := by
      intro d1 d2 heq; subst heq; intros; rfl
    have hrTile : y - t.inY0 < p.inH := by omega
    have hxTile : x - t.inX0 < p.inW := by omega
    rw [hCast _ _ hInDims.symm _ ch (y - t.inY0) (x - t.inX0) hchF hrTile hxTile hchT hyT hxT]
    unfold extractTileInputTensor
    have hFullH : fullIn.dims.h = (fullDesc.runtimeInputs[0]'(by omega)).dims.h := rfl
    have hFullW : fullIn.dims.w = (fullDesc.runtimeInputs[0]'(by omega)).dims.w := rfl
    have hInB : t.inY0 + (y - t.inY0) < fullIn.dims.h ∧ t.inX0 + (x - t.inX0) < fullIn.dims.w := by omega
    rw [dite_pos' hInB]
    have hyE : t.inY0 + (y - t.inY0) = y := by omega
    have hxE : t.inX0 + (x - t.inX0) = x := by omega
    simp only [hyE, hxE]
  · simp only [hveq, Bool.false_eq_true, ↓reduceIte] at hlu; cases hlu

theorem eval_eq_of_tileEnvMatches
    {fullDesc tileDesc : MultiDagAneDesc}
    {fullOutH fullOutW : Nat} {p : CompiledTileProgram} {t : TilePlacement}
    (hFullValid : fullDesc.Valid) (hTileValid : tileDesc.Valid)
    (hTileOutsEq : tileDesc.outputs =
      fullDesc.outputs.map fun o => { o with dims := { c := o.dims.c, h := p.outH, w := p.outW } })
    (hFullOutsHW : ∀ o ∈ fullDesc.outputs.toList, o.dims.h = fullOutH ∧ o.dims.w = fullOutW)
    {envFinalSt : List (ValueId × TileValState)} {fEnvFinal tEnvFinal : DagEnv}
    (fullXs : fullDesc.Inputs) (tileXs : tileDesc.Inputs)
    (hFEval : evalDagNodes (initMultiDagEnv fullDesc fullXs) fullDesc.nodes.toList = some fEnvFinal)
    (hTEval : evalDagNodes (initMultiDagEnv tileDesc tileXs) tileDesc.nodes.toList = some tEnvFinal)
    (hFinalMatch : TileEnvMatches envFinalSt fEnvFinal tEnvFinal)
    (hOutsCov : validateTileOutputsCovered envFinalSt p t fullOutH fullOutW fullDesc.outputs.toList = .ok ())
    (oi : Fin fullDesc.outputs.size) (oiT : Fin tileDesc.outputs.size) (hOiEq : oiT.val = oi.val)
    (ch : Fin (fullDesc.outputs[oi]'oi.isLt).dims.c)
    (r : Fin (fullDesc.outputs[oi]'oi.isLt).dims.h)
    (col : Fin (fullDesc.outputs[oi]'oi.isLt).dims.w)
    (hyLo : t.outY0 ≤ r.val) (hyHi : r.val < t.outY0 + t.outH)
    (hxLo : t.outX0 ≤ col.val) (hxHi : col.val < t.outX0 + t.outW)
    (hChT : ch.val < (tileDesc.outputs[oiT]'oiT.isLt).dims.c)
    (hYT : t.cropY + (r.val - t.outY0) < (tileDesc.outputs[oiT]'oiT.isLt).dims.h)
    (hXT : t.cropX + (col.val - t.outX0) < (tileDesc.outputs[oiT]'oiT.isLt).dims.w) :
    tileDesc.eval hTileValid tileXs oiT ⟨ch.val, hChT⟩
      ⟨t.cropY + (r.val - t.outY0), hYT⟩ ⟨t.cropX + (col.val - t.outX0), hXT⟩ =
    fullDesc.eval hFullValid fullXs oi ch r col := by
  have hFV := hFullValid; have hTV := hTileValid
  rcases hFV with ⟨_, _, _, _, _, _, fEnvS, hFNodesV, hFOutsV⟩
  rcases hTV with ⟨_, _, _, _, _, _, tEnvS, hTNodesV, hTOutsV⟩
  obtain ⟨fEnvFinal', hFEval', hFShapes⟩ := evalDagNodes_valid (initMultiDagEnv_shapesMatch fullDesc fullXs) hFNodesV
  obtain ⟨tEnvFinal', hTEval', hTShapes⟩ := evalDagNodes_valid (initMultiDagEnv_shapesMatch tileDesc tileXs) hTNodesV
  have hfEq : fEnvFinal' = fEnvFinal := Option.some.inj (hFEval'.symm.trans hFEval)
  have htEq : tEnvFinal' = tEnvFinal := Option.some.inj (hTEval'.symm.trans hTEval)
  rw [hfEq] at hFShapes; rw [htEq] at hTShapes
  have hOutMem : (fullDesc.outputs[oi]'oi.isLt) ∈ fullDesc.outputs.toList := Array.getElem_mem_toList oi.isLt
  obtain ⟨outY, outX, hLuSt, hOutYF, hOutXF, hOutYT, hOutXT, hOrigY, hOrigX, hyVLo, hyVHi, hxVLo, hxVHi⟩ :=
    validateTileOutputsCovered_mem hOutsCov (fullDesc.outputs[oi]'oi.isLt) hOutMem
  have hOMatch := hFinalMatch (fullDesc.outputs[oi]'oi.isLt).id (.spatial outY outX) hLuSt
  have hFSpec := (hFOutsV (fullDesc.outputs[oi]'oi.isLt) hOutMem).2
  have hTSpec := (hTOutsV (tileDesc.outputs[oiT]'oiT.isLt) (Array.getElem_mem_toList oiT.isLt)).2
  obtain ⟨ft, hFLuOut⟩ := hFShapes (fullDesc.outputs[oi]'oi.isLt).id (fullDesc.outputs[oi]'oi.isLt).dims hFSpec
  obtain ⟨tt, hTLuOut⟩ := hTShapes (tileDesc.outputs[oiT]'oiT.isLt).id (tileDesc.outputs[oiT]'oiT.isLt).dims hTSpec
  have hIdEq : (tileDesc.outputs[oiT]'oiT.isLt).id = (fullDesc.outputs[oi]'oi.isLt).id := by
    simp only [Fin.getElem_fin, hTileOutsEq, Array.getElem_map, hOiEq]
  have hTLuOut' : lookupDagVal tEnvFinal (fullDesc.outputs[oi]'oi.isLt).id = some ⟨(tileDesc.outputs[oiT]'oiT.isLt).dims, tt⟩ := by
    rw [← hIdEq]; exact hTLuOut
  have hEvF : fullDesc.eval hFullValid fullXs oi = ft := by
    unfold MultiDagAneDesc.eval MultiDagAneDesc.evalTensor
    simp only [hFEval, hFLuOut, ↓reduceDIte, Option.get_some]
  have hEvT : tileDesc.eval hTileValid tileXs oiT = tt := by
    unfold MultiDagAneDesc.eval MultiDagAneDesc.evalTensor
    simp only [hTEval, hTLuOut, ↓reduceDIte, Option.get_some]
  rw [hEvF, hEvT]
  have hOutDims := hFullOutsHW (fullDesc.outputs[oi]'oi.isLt) hOutMem
  have hTileDimsH : (tileDesc.outputs[oiT]'oiT.isLt).dims.h = p.outH := by
    simp only [Fin.getElem_fin, hTileOutsEq, Array.getElem_map]
  have hTileDimsW : (tileDesc.outputs[oiT]'oiT.isLt).dims.w = p.outW := by
    simp only [Fin.getElem_fin, hTileOutsEq, Array.getElem_map]
  have hPix := (hOMatch.2.2 _ ft _ tt hFLuOut hTLuOut').2.2.2.2.2
    ch.val r.val col.val ch.isLt hChT (by omega) (by omega) (by omega) (by omega) r.isLt col.isLt
    (by omega) (by omega)
  have hSubY : r.val - outY.origin = t.cropY + (r.val - t.outY0) := by omega
  have hSubX : col.val - outX.origin = t.cropX + (col.val - t.outX0) := by omega
  simpa only [hSubY, hSubX] using hPix

/-- Per-program HWX binding soundness: `validateCompiledTileProgram` guarantees `parsedInfo = p.compiled.info`,
    `parsedInfo.target = prog.graph.target`, `verifyHwxTasksWithFootprints` succeeds, and for every
    valid input tensor `xs` (meeting `needsInputNeNorm` / W-strip non-NaN if applicable),
    `Machine.runProgram` and EVERY valid concurrent trace `runProgramConcurrent` evaluate bit-for-bit
    to `tileDesc.eval` at `packedOutOffset`. -/
theorem validateCompiledTileProgram_sound
    {prog : AneProgram} {fullDesc : MultiDagAneDesc} {idx : Nat}
    {p : CompiledTileProgram} {tileDesc : MultiDagAneDesc}
    (hFullNoSt : fullDesc.staticInputs.isEmpty = true)
    (hFullInSz : fullDesc.runtimeInputs.size = 1)
    (hVal : validateCompiledTileProgram prog fullDesc idx p = .ok tileDesc) :
    p.programIdx = idx ∧
    0 < p.inH ∧ 0 < p.inW ∧ 0 < p.outH ∧ 0 < p.outW ∧
    p.tileProgram.graph.target = prog.graph.target ∧
    ∃ (hExt : extractMultiDagAne? p.tileProgram = some tileDesc)
      (_ : tileDesc.staticInputs.isEmpty = true)
      (hTdInSz : tileDesc.runtimeInputs.size = 1),
      (tileDesc.runtimeInputs[0]'(by omega)).id = (fullDesc.runtimeInputs[0]'(by omega)).id ∧
      (tileDesc.runtimeInputs[0]'(by omega)).dims = { c := (fullDesc.runtimeInputs[0]'(by omega)).dims.c, h := p.inH, w := p.inW } ∧
      tileDesc.outputs = fullDesc.outputs.map (fun o => { o with dims := { c := o.dims.c, h := p.outH, w := p.outW } }) ∧
      tileDesc.needsInputNeNorm = fullDesc.needsInputNeNorm ∧
      ∃ parsedInfo summary fps,
        validateHwx p.compiled.hwx = .ok parsedInfo ∧
        parsedInfo = p.compiled.info ∧
        parsedInfo.target = prog.graph.target ∧
        verifyHwxTasksWithFootprints p.compiled.hwx parsedInfo true = .ok (summary, fps) ∧
        ∀ (xs : tileDesc.Inputs),
          (tileDesc.needsInputNeNorm = true →
            ∀ (ii : Fin tileDesc.runtimeInputs.size)
              (ch : Fin tileDesc.runtimeInputs[ii].dims.c) (r : Fin tileDesc.runtimeInputs[ii].dims.h)
              (col : Fin tileDesc.runtimeInputs[ii].dims.w),
              neNorm (xs ii ch r col) = xs ii ch r col) →
          (p.aneProgram.stripAxis = 3 → p.aneProgram.stripCount > 1 →
            ∀ (ii : Fin tileDesc.runtimeInputs.size)
              (ch : Fin tileDesc.runtimeInputs[ii].dims.c) (r : Fin tileDesc.runtimeInputs[ii].dims.h)
              (col : Fin tileDesc.runtimeInputs[ii].dims.w),
              isF16NaN (xs ii ch r col) = false) →
          ∃ y,
            Machine.runProgram p.compiled.hwx parsedInfo (tileDesc.inputSurfaces xs) = .ok #[y] ∧
            (∀ (tr : List MicroOp) (stEnd : ConcState),
              ConcTrace fps initConcState tr stEnd → allDone fps.size stEnd →
              runProgramConcurrent p.compiled.hwx parsedInfo (tileDesc.inputSurfaces xs) tr = .ok #[y]) ∧
            ∀ (oi : Fin tileDesc.outputs.size)
              (ch : Fin tileDesc.outputs[oi].dims.c) (r : Fin tileDesc.outputs[oi].dims.h)
              (col : Fin tileDesc.outputs[oi].dims.w),
              elemAt tileDesc.outputs[oi].dims (packedOutOffset tileDesc.outputs oi.val) y ch r col =
                some (tileDesc.eval (extractMultiDagAne_valid hExt) xs oi ch r col) := by
  have hFullRt : fullDesc.runtimeInputs = fullDesc.inputs := runtimeDagInputs_eq_of_static_empty hFullNoSt
  have hFullInSz' : fullDesc.inputs.size = 1 := by rw [← hFullRt]; exact hFullInSz
  unfold validateCompiledTileProgram at hVal
  have h1 := except_ite_throw_ok hVal
  have h2 := except_ite_throw_ok h1.2
  have h3 := except_ite_throw_ok h2.2
  have h4 := except_ite_throw_ok h3.2
  have h4i0 := except_ite_throw_ok h4.2
  have h4i1 := except_ite_throw_ok h4i0.2
  have h4b := h4i1.2
  have hExtSome : ∃ td, extractMultiDagAne? p.tileProgram = some td := by
    cases h : extractMultiDagAne? p.tileProgram with
    | none => rw [h] at h4b; cases h4b
    | some td => exact ⟨td, rfl⟩
  obtain ⟨td, hExt⟩ := hExtSome
  rw [hExt] at h4b
  have h4b := except_bind_pure_ok h4b
  have h5 := except_ite_throw_ok h4b
  have h5s := except_ite_throw_ok h5.2
  have hFullIn0 : fullDesc.inputs[0]? = some (fullDesc.inputs[0]'(by omega)) :=
    Array.getElem?_eq_getElem (by omega)
  have hTdInSz' : td.inputs.size = 1 := by
    have := h5.1; simp only [bne_eq_false_iff_eq] at this; exact this
  have hTdNoSt : td.staticInputs.isEmpty = true := by
    have := h5s.1; simp only [Bool.not_eq_false'] at this; exact this
  have hTdRt : td.runtimeInputs = td.inputs := runtimeDagInputs_eq_of_static_empty hTdNoSt
  have hTdInSz : td.runtimeInputs.size = 1 := by rw [hTdRt]; exact hTdInSz'
  have hTileIn0 : td.inputs[0]? = some (td.inputs[0]'(by omega)) :=
    Array.getElem?_eq_getElem (by omega)
  have h5b := h5s.2
  rw [hFullIn0] at h5b; have h5b := except_bind_pure_ok h5b
  rw [hTileIn0] at h5b; have h5b := except_bind_pure_ok h5b
  have h6 := except_ite_throw_ok h5b
  obtain ⟨⟨⟩, hOutsVal, hAfterOuts⟩ := except_bind_ok h6.2
  obtain ⟨⟨⟩, _, hAfterInSurfs⟩ := except_bind_ok hAfterOuts
  obtain ⟨⟨⟩, _, hAfterOutSurfs⟩ := except_bind_ok hAfterInSurfs
  obtain ⟨⟨⟩, _, hAfterMach⟩ := except_bind_ok hAfterOutSurfs
  have h7 := except_ite_throw_ok hAfterMach
  obtain ⟨parsedInfo, hParsed, hAfterParse⟩ := except_bind_ok h7.2
  have h8 := except_ite_throw_ok hAfterParse
  have h9 := except_ite_throw_ok h8.2
  obtain ⟨⟨⟩, _, hAfterBatch1⟩ := except_bind_ok h9.2
  obtain ⟨⟨summary, fps⟩, hVer, hAfterVer⟩ := except_bind_ok hAfterBatch1
  obtain ⟨⟨⟩, _, hAfterDon⟩ := except_bind_ok hAfterVer
  obtain ⟨⟨⟩, _, hAfterScr⟩ := except_bind_ok hAfterDon
  obtain ⟨⟨⟩, _, hAfterMm⟩ := except_bind_ok hAfterScr
  -- Extract `td = tileDesc` and the per-strip-mode DAG translation validator proof from `hAfterMm`
  have hDagBranch : td = tileDesc ∧
      ((p.aneProgram.stripCount = 1 ∧ validateMultiDagHwx p.tileProgram p.compiled.hwx parsedInfo true = .ok ()) ∨
       (p.aneProgram.stripAxis = 2 ∧ p.aneProgram.stripCount > 1 ∧
         validateMultiStripDagHwx p.tileProgram p.aneProgram p.compiled.hwx parsedInfo true = .ok ()) ∨
       (p.aneProgram.stripAxis = 3 ∧ p.aneProgram.stripCount > 1 ∧
         validateWStripDagHwx p.tileProgram p.aneProgram p.compiled.hwx parsedInfo true = .ok ())) := by
    by_cases hs1 : p.aneProgram.stripCount == 1
    · simp only [hs1, ↓reduceIte] at hAfterMm
      obtain ⟨⟨⟩, hV, hP⟩ := except_bind_ok hAfterMm
      exact ⟨except_pure_ok hP, Or.inl ⟨beq_iff_eq.mp hs1, hV⟩⟩
    · simp only [hs1, Bool.false_eq_true, ↓reduceIte] at hAfterMm
      by_cases hs2 : p.aneProgram.stripAxis == 2 && p.aneProgram.stripCount > 1
      · simp only [hs2, ↓reduceIte] at hAfterMm
        obtain ⟨⟨⟩, hV, hP⟩ := except_bind_ok hAfterMm
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs2
        exact ⟨except_pure_ok hP, Or.inr (Or.inl ⟨hs2.1, hs2.2, hV⟩)⟩
      · simp only [hs2, Bool.false_eq_true, ↓reduceIte] at hAfterMm
        by_cases hs3 : p.aneProgram.stripAxis == 3 && p.aneProgram.stripCount > 1
        · simp only [hs3, ↓reduceIte] at hAfterMm
          obtain ⟨⟨⟩, hV, hP⟩ := except_bind_ok hAfterMm
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs3
          exact ⟨except_pure_ok hP, Or.inr (Or.inr ⟨hs3.1, hs3.2, hV⟩)⟩
        · simp only [hs3, Bool.false_eq_true, ↓reduceIte] at hAfterMm
          obtain ⟨⟨⟩, hErr, _⟩ := except_bind_ok hAfterMm; cases hErr
  obtain ⟨hTdEq, hDagMode⟩ := hDagBranch
  subst hTdEq
  have hIdxEq : p.programIdx = idx := by have := h1.1; simp only [bne_eq_false_iff_eq] at this; exact this
  have hPos : 0 < p.inH ∧ 0 < p.inW ∧ 0 < p.outH ∧ 0 < p.outW := by
    have := h2.1; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at this; omega
  have hTgt : p.tileProgram.graph.target = prog.graph.target := by
    have := h3.1
    cases hA : p.tileProgram.graph.target <;> cases hB : prog.graph.target <;>
      (simp only [hA, hB] at this; first | rfl | cases this)
  have hFull0 : fullDesc.inputs[0]'(by omega) = fullDesc.runtimeInputs[0]'(by omega) :=
    array_getElem_congr_vt hFullRt.symm _ _
  have hTd0 : td.inputs[0]'(by omega) = td.runtimeInputs[0]'(by omega) :=
    array_getElem_congr_vt hTdRt.symm _ _
  have hInMatch : (td.runtimeInputs[0]'(by omega)).id = (fullDesc.runtimeInputs[0]'(by omega)).id ∧
      (td.runtimeInputs[0]'(by omega)).dims = { c := (fullDesc.runtimeInputs[0]'(by omega)).dims.c, h := p.inH, w := p.inW } := by
    have := h6.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
    rw [hFull0, hTd0] at this
    cases hd : (td.runtimeInputs[0]'(by omega)).dims
    simp only [hd] at this
    exact ⟨this.1.1.1, by simp [this.1.1.2, this.1.2, this.2]⟩
  have hOutsEq : td.outputs = fullDesc.outputs.map (fun o => { o with dims := { c := o.dims.c, h := p.outH, w := p.outW } }) := by
    have hL := validateTileProgramOutputs_eq hOutsVal
    cases hto : td.outputs; cases hfo : fullDesc.outputs
    simp only [hto, hfo] at hL ⊢
    simpa using hL
  have hNormEq : td.needsInputNeNorm = fullDesc.needsInputNeNorm := by
    have := h7.1; simp only [bne_eq_false_iff_eq] at this; exact this
  have hInfoEq : parsedInfo = p.compiled.info := by
    have := h8.1; simp only [Bool.not_eq_false'] at this; exact hwxInfoEq_eq this
  have hHwxTgt : parsedInfo.target = prog.graph.target := by
    have := h9.1
    cases hA : parsedInfo.target <;> cases hB : prog.graph.target <;>
      (simp only [hA, hB] at this; first | rfl | cases this)
  refine ⟨hIdxEq, hPos.1, hPos.2.1, hPos.2.2.1, hPos.2.2.2, hTgt, hExt, hTdNoSt, hTdInSz,
          hInMatch.1, hInMatch.2, hOutsEq, hNormEq,
          parsedInfo, summary, fps, hParsed, hInfoEq, hHwxTgt, hVer, ?_⟩
  intro xs hNorm hNonNaN
  have hHwxSurfEq : td.hwxInputSurfaces xs = td.inputSurfaces xs :=
    hwxInputSurfaces_eq_inputSurfaces_of_static_empty td hTdNoSt (by omega) xs
  have hRunAndEval : ∃ y, Machine.runProgram p.compiled.hwx parsedInfo (td.inputSurfaces xs) = .ok #[y] ∧
      ∀ (oi : Fin td.outputs.size) (ch : Fin td.outputs[oi].dims.c) (r : Fin td.outputs[oi].dims.h) (col : Fin td.outputs[oi].dims.w),
        elemAt td.outputs[oi].dims (packedOutOffset td.outputs oi.val) y ch r col =
          some (td.eval (extractMultiDagAne_valid hExt) xs oi ch r col) := by
    rw [← hHwxSurfEq]
    rcases hDagMode with ⟨_, hV⟩ | ⟨_, _, hV⟩ | ⟨hAx, hCnt, hV⟩
    · exact validateMultiDagHwx_sound p.tileProgram p.compiled.hwx parsedInfo true td hExt hV xs hNorm
    · exact validateMultiStripDagHwx_sound p.tileProgram p.aneProgram p.compiled.hwx parsedInfo true td hExt hV xs
    · exact validateWStripDagHwx_sound p.tileProgram p.aneProgram p.compiled.hwx parsedInfo true td hExt hV xs
        (hNonNaN hAx hCnt)
  obtain ⟨y, hRun, hOut⟩ := hRunAndEval
  exact ⟨y, hRun, fun tr stEnd hTr hDone =>
    runProgramConcurrent_eq_runProgram p.compiled.hwx parsedInfo summary fps (td.inputSurfaces xs) #[y] hVer hRun tr stEnd hTr hDone, hOut⟩

theorem validateAllTilePrograms_sound
    {prog : AneProgram} {fullDesc : MultiDagAneDesc} :
    ∀ {idx : Nat} {progs : List CompiledTileProgram} {descs : List MultiDagAneDesc},
      validateAllTilePrograms prog fullDesc idx progs = .ok descs →
      ∃ (hLen : descs.length = progs.length),
        ∀ k (hk : k < progs.length),
          validateCompiledTileProgram prog fullDesc (idx + k) progs[k] =
            .ok (descs[k]'(hLen.symm ▸ hk))
  | _, [], [], _ => ⟨rfl, fun _ hk => by cases hk⟩
  | idx, p :: rest, descs, hVal => by
    unfold validateAllTilePrograms at hVal
    obtain ⟨d, hdOk, hAfter⟩ := except_bind_ok hVal
    obtain ⟨ds, hdsOk, hPure⟩ := except_bind_ok hAfter
    have hEq := except_pure_ok hPure; subst hEq
    obtain ⟨hLen, hRec⟩ := validateAllTilePrograms_sound hdsOk
    refine ⟨by simp [hLen], fun k hk => ?_⟩
    cases k with
    | zero => simpa using hdOk
    | succ k' =>
      have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
      simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hRec k' hk'
  | _, [], _ :: _, hVal => by cases hVal

@[expose]
def TileStepSound
    (fullInD : TensorDims) (outSpecs : Array DagAneOutput) (tiled : SpatialTiledProgram)
    (fullInSurf : Machine.Surface UInt16)
    (expected : (oi : Fin outSpecs.size) → Tensor UInt16 outSpecs[oi].dims)
    (t : TilePlacement) (tr : List MicroOp) : Prop :=
  ∃ p parsedInfo yTile,
    tiled.programs[t.programIdx]? = some p ∧
    validateHwx p.compiled.hwx = .ok parsedInfo ∧
    runProgramConcurrent p.compiled.hwx parsedInfo
      #[extractTileInputSurface fullInD fullInSurf t.inY0 t.inX0 p.inH p.inW] tr = .ok #[yTile] ∧
    t.cropY + t.outH ≤ p.outH ∧ t.cropX + t.outW ≤ p.outW ∧
    ∀ (oi : Fin outSpecs.size)
      (ch : Fin outSpecs[oi].dims.c) (r : Fin outSpecs[oi].dims.h) (col : Fin outSpecs[oi].dims.w),
      rectContains t r.val col.val = true →
      let tileOuts : Array DagAneOutput := outSpecs.map fun o => { o with dims := { c := o.dims.c, h := p.outH, w := p.outW } }
      ∀ (hOi : oi.val < tileOuts.size)
        (hChT : ch.val < tileOuts[oi.val].dims.c)
        (hYT : t.cropY + (r.val - t.outY0) < tileOuts[oi.val].dims.h)
        (hXT : t.cropX + (col.val - t.outX0) < tileOuts[oi.val].dims.w),
        elemAt tileOuts[oi.val].dims (packedOutOffset tileOuts oi.val) yTile
          ⟨ch.val, hChT⟩ ⟨t.cropY + (r.val - t.outY0), hYT⟩ ⟨t.cropX + (col.val - t.outX0), hXT⟩ =
          some (expected oi ch r col)

theorem runTiledConcurrentStep_sound
    {fullInD : TensorDims} {outSpecs : Array DagAneOutput} {tiled : SpatialTiledProgram}
    {fullInSurf : Machine.Surface UInt16}
    {tileTraces : Fin tiled.tiles.size → List MicroOp}
    (expected : (oi : Fin outSpecs.size) → Tensor UInt16 outSpecs[oi].dims)
    (hDisj : ∀ (i j : Fin tiled.tiles.size), i.val ≠ j.val →
      ∀ y x, !(rectContains tiled.tiles[i] y x && rectContains tiled.tiles[j] y x) = true)
    (hStepOk : ∀ (ti : Fin tiled.tiles.size),
      TileStepSound fullInD outSpecs tiled fullInSurf expected tiled.tiles[ti] (tileTraces ti)) :
    ∀ (ti : Nat) (acc : Array (Machine.Surface UInt16))
      (hAccSz : acc.size = outSpecs.size),
      (∀ (oi : Fin outSpecs.size)
         (ch : Fin outSpecs[oi].dims.c) (r : Fin outSpecs[oi].dims.h) (col : Fin outSpecs[oi].dims.w)
         (tj : Fin tiled.tiles.size), tj.val < ti → rectContains tiled.tiles[tj] r.val col.val = true →
         elem outSpecs[oi].dims (acc[oi.val]'(hAccSz.symm ▸ oi.isLt)) ch r col = some (expected oi ch r col)) →
      ∃ (outSurfs : Array (Machine.Surface UInt16)) (hOutSz : outSurfs.size = outSpecs.size),
        runTiledConcurrentStep fullInD outSpecs tiled fullInSurf tileTraces ti acc = .ok outSurfs ∧
        ∀ (oi : Fin outSpecs.size)
          (ch : Fin outSpecs[oi].dims.c) (r : Fin outSpecs[oi].dims.h) (col : Fin outSpecs[oi].dims.w)
          (tj : Fin tiled.tiles.size), rectContains tiled.tiles[tj] r.val col.val = true →
          elem outSpecs[oi].dims (outSurfs[oi.val]'(hOutSz.symm ▸ oi.isLt)) ch r col = some (expected oi ch r col) := by
  intro ti
  induction hRem : tiled.tiles.size - ti generalizing ti with
  | zero =>
    intro acc hSz hPrev
    have hGe : ¬(ti < tiled.tiles.size) := by omega
    refine ⟨acc, hSz, by rw [runTiledConcurrentStep.eq_def]; simp [hGe], fun oi ch r col tj hCont => ?_⟩
    exact hPrev oi ch r col tj (by omega) hCont
  | succ rem ih =>
    intro acc hSz hPrev
    have hti : ti < tiled.tiles.size := by omega
    obtain ⟨p, parsedInfo, yTile, hProgAt, hParsed, hRun, hCropY, hCropX, hTilePix⟩ := hStepOk ⟨ti, hti⟩
    let t := tiled.tiles[ti]
    let tileOuts := outSpecs.map fun o => { o with dims := { c := o.dims.c, h := p.outH, w := p.outW } }
    let acc' := Array.ofFn (n := outSpecs.size) fun oi =>
      let fullOutD := outSpecs[oi].dims
      let tileOutD := (tileOuts[oi.val]'(by simp [tileOuts])).dims
      let byteOff := packedOutOffset tileOuts oi.val
      scatterTileOutput fullOutD tileOutD byteOff t yTile (acc.getD oi.val #[])
    have hAcc'Sz : acc'.size = outSpecs.size := Array.size_ofFn
    have hInv' : ∀ (oi : Fin outSpecs.size)
        (ch : Fin outSpecs[oi].dims.c) (r : Fin outSpecs[oi].dims.h) (col : Fin outSpecs[oi].dims.w)
        (tj : Fin tiled.tiles.size), tj.val < ti + 1 → rectContains tiled.tiles[tj] r.val col.val = true →
        elem outSpecs[oi].dims (acc'[oi.val]'(hAcc'Sz.symm ▸ oi.isLt)) ch r col = some (expected oi ch r col) := by
      intro oi ch r col tj htjLt hCont
      have hGetAcc' : acc'[oi.val]'(hAcc'Sz.symm ▸ oi.isLt) =
          scatterTileOutput outSpecs[oi].dims (tileOuts[oi.val]'(by simp [tileOuts])).dims
            (packedOutOffset tileOuts oi.val) t yTile (acc.getD oi.val #[]) :=
        Array.getElem_ofFn (hAcc'Sz.symm ▸ oi.isLt)
      rw [hGetAcc']
      rcases Nat.lt_succ_iff_lt_or_eq.mp htjLt with hOld | hCur
      · have hNeTi : tj.val ≠ (⟨ti, hti⟩ : Fin tiled.tiles.size).val := by dsimp only; omega
        have hNotBoth := hDisj tj ⟨ti, hti⟩ hNeTi r.val col.val
        have hNotT : rectContains t r.val col.val = false := by
          cases ht : rectContains t r.val col.val
          · rfl
          · exfalso
            have hT' : rectContains tiled.tiles[ti] r.val col.val = true := ht
            have hT'' : rectContains tiled.tiles[(⟨ti, hti⟩ : Fin tiled.tiles.size)] r.val col.val = true := hT'
            rw [hCont, hT''] at hNotBoth; cases hNotBoth
        have hOutT : ¬(t.outY0 ≤ r.val ∧ r.val < t.outY0 + t.outH ∧ t.outX0 ≤ col.val ∧ col.val < t.outX0 + t.outW) := by
          unfold rectContains at hNotT; exact of_decide_eq_false hNotT
        rw [elem_scatterTileOutput_outside _ _ _ _ _ _ ch r col hOutT]
        have hGetD : acc.getD oi.val #[] = acc[oi.val]'(hSz.symm ▸ oi.isLt) := by
          unfold Array.getD; rw [dite_pos' (hSz.symm ▸ oi.isLt)]; rfl
        rw [hGetD]
        exact hPrev oi ch r col tj hOld hCont
      · have hEqIdx : tj = ⟨ti, hti⟩ := Fin.ext hCur
        subst hEqIdx
        have hInT : t.outY0 ≤ r.val ∧ r.val < t.outY0 + t.outH ∧ t.outX0 ≤ col.val ∧ col.val < t.outX0 + t.outW :=
          of_decide_eq_true hCont
        have hChT : ch.val < (tileOuts[oi.val]'(by simp [tileOuts])).dims.c := by simp [tileOuts]
        have hYT : t.cropY + (r.val - t.outY0) < (tileOuts[oi.val]'(by simp [tileOuts])).dims.h := by
          have hH : (tileOuts[oi.val]'(by simp [tileOuts])).dims.h = p.outH := by simp [tileOuts]
          have hSubLt : r.val - t.outY0 < t.outH :=
            Nat.sub_lt_left_of_lt_add hInT.1 (Nat.add_comm t.outY0 t.outH ▸ hInT.2.1)
          rw [hH]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hSubLt _) hCropY
        have hXT : t.cropX + (col.val - t.outX0) < (tileOuts[oi.val]'(by simp [tileOuts])).dims.w := by
          have hW : (tileOuts[oi.val]'(by simp [tileOuts])).dims.w = p.outW := by simp [tileOuts]
          have hSubLt : col.val - t.outX0 < t.outW :=
            Nat.sub_lt_left_of_lt_add hInT.2.2.1 (Nat.add_comm t.outX0 t.outW ▸ hInT.2.2.2)
          rw [hW]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hSubLt _) hCropX
        rw [elem_scatterTileOutput_inside _ _ _ _ _ _ ch r col hChT hInT hYT hXT]
        exact hTilePix oi ch r col hCont (by simp) hChT hYT hXT
    obtain ⟨outSurfs, hOutSz, hRecRun, hOutAll⟩ := ih (ti + 1) (by omega) acc' hAcc'Sz hInv'
    refine ⟨outSurfs, hOutSz, ?_, hOutAll⟩
    rw [runTiledConcurrentStep.eq_def]
    rw [dite_pos' hti]
    dsimp only
    have hProgAt' : tiled.programs[tiled.tiles[ti].programIdx]? = some p := hProgAt
    have hRun' : runProgramConcurrent p.compiled.hwx parsedInfo
        #[extractTileInputSurface fullInD fullInSurf tiled.tiles[ti].inY0 tiled.tiles[ti].inX0 p.inH p.inW]
        (tileTraces ⟨ti, hti⟩) = .ok #[yTile] := hRun
    rw [hProgAt']
    dsimp only [bind, Except.bind, pure, Except.pure]
    rw [hParsed]
    dsimp only
    rw [hRun']
    dsimp only
    have hSing : (#[yTile] : Array (Machine.Surface UInt16))[0]? = some yTile := rfl
    rw [hSing]
    exact hRecRun

theorem tileInput_cast_props
    {fullDesc td : MultiDagAneDesc}
    (hFullInSz : fullDesc.runtimeInputs.size = 1) (hTdInSz : td.runtimeInputs.size = 1)
    {inY0 inX0 inH inW : Nat}
    (hTdInDims : (td.runtimeInputs[0]'(by omega)).dims =
      { c := (fullDesc.runtimeInputs[0]'(by omega)).dims.c, h := inH, w := inW })
    (fullXs : fullDesc.Inputs) :
    let fullInD := (fullDesc.runtimeInputs[0]'(by omega)).dims
    let fullInSurf := surfaceOf fullInD (fullXs ⟨0, by omega⟩)
    let tileInTen : Tensor UInt16 (td.runtimeInputs[0]'(by omega)).dims :=
      hTdInDims.symm ▸ extractTileInputTensor fullInD (fullXs ⟨0, by omega⟩) inY0 inX0 inH inW
    let tileXs : td.Inputs := fun ii =>
      have h0 : ii = ⟨0, by omega⟩ := Fin.ext (by omega)
      h0 ▸ tileInTen
    tileXs ⟨0, by omega⟩ = tileInTen ∧
    td.inputSurfaces tileXs = #[extractTileInputSurface fullInD fullInSurf inY0 inX0 inH inW] ∧
    (∀ (P : UInt16 → Prop), P 0x0000 →
      (∀ (ii : Fin fullDesc.runtimeInputs.size) (ch : Fin fullDesc.runtimeInputs[ii].dims.c)
         (r : Fin fullDesc.runtimeInputs[ii].dims.h) (col : Fin fullDesc.runtimeInputs[ii].dims.w),
         P (fullXs ii ch r col)) →
      ∀ (ii : Fin td.runtimeInputs.size) (ch : Fin td.runtimeInputs[ii].dims.c)
        (r : Fin td.runtimeInputs[ii].dims.h) (col : Fin td.runtimeInputs[ii].dims.w),
        P (tileXs ii ch r col)) := by
  intro fullInD fullInSurf tileInTen tileXs
  refine ⟨rfl, ?_, ?_⟩
  · rw [inputSurfaces_singleton _ _ hTdInSz]
    dsimp only [tileXs, fullInSurf, tileInTen]
    rw [extractTileInputSurface_of_surfaceOf]
    have hSurfCast : ∀ (d1 d2 : TensorDims) (heq : d1 = d2) (ten : Tensor UInt16 d1),
        surfaceOf d2 (heq ▸ ten) = surfaceOf d1 ten := by intro d1 d2 heq; subst heq; intro _; rfl
    exact congrArg (fun s => #[s]) (hSurfCast _ _ hTdInDims.symm _)
  · intro P hP0 hPAll ii ch r col
    have h0 : ii = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst h0
    rcases ch with ⟨cv, hcv⟩; rcases r with ⟨rv, hrv⟩; rcases col with ⟨wv, hwv⟩
    dsimp only [tileXs, tileInTen]
    have hCast : ∀ (d1 d2 : TensorDims) (heq : d1 = d2) (ten : Tensor UInt16 d1)
        (c' r' w' : Nat) (hc1 : c' < d1.c) (hr1 : r' < d1.h) (hw1 : w' < d1.w)
        (hc2 : c' < d2.c) (hr2 : r' < d2.h) (hw2 : w' < d2.w),
        (heq ▸ ten) ⟨c', hc2⟩ ⟨r', hr2⟩ ⟨w', hw2⟩ = ten ⟨c', hc1⟩ ⟨r', hr1⟩ ⟨w', hw1⟩ := by
      intro d1 d2 heq; subst heq; intros; rfl
    rw [hCast _ _ hTdInDims.symm _ cv rv wv (by rw [← hTdInDims]; exact hcv)
          (by rw [← hTdInDims]; exact hrv) (by rw [← hTdInDims]; exact hwv) hcv hrv hwv]
    unfold extractTileInputTensor
    split
    · exact hPAll ⟨0, by omega⟩ _ _ _
    · exact hP0

theorem validateTiled_oneStep_pixel
    {fullDesc td : MultiDagAneDesc} {p : CompiledTileProgram} {t : TilePlacement}
    {yTile : Machine.Surface UInt16}
    (hFullValid : fullDesc.Valid) (hTileValid : td.Valid)
    (hTdOuts : td.outputs = fullDesc.outputs.map fun o => { o with dims := { c := o.dims.c, h := p.outH, w := p.outW } })
    (hCropY : t.cropY + t.outH ≤ p.outH) (hCropX : t.cropX + t.outW ≤ p.outW)
    (fullXs : fullDesc.Inputs) (tileXs : td.Inputs)
    (hOutElem : ∀ (oi : Fin td.outputs.size)
      (ch : Fin (td.outputs[oi]'oi.isLt).dims.c) (r : Fin (td.outputs[oi]'oi.isLt).dims.h)
      (col : Fin (td.outputs[oi]'oi.isLt).dims.w),
      elemAt (td.outputs[oi]'oi.isLt).dims (packedOutOffset td.outputs oi.val) yTile ch r col =
        some (td.eval hTileValid tileXs oi ch r col))
    (hEvalEq : ∀ (oi : Fin fullDesc.outputs.size) (oiT : Fin td.outputs.size) (_hOiEq : oiT.val = oi.val)
      (ch : Fin (fullDesc.outputs[oi]'oi.isLt).dims.c)
      (r : Fin (fullDesc.outputs[oi]'oi.isLt).dims.h)
      (col : Fin (fullDesc.outputs[oi]'oi.isLt).dims.w),
      t.outY0 ≤ r.val → r.val < t.outY0 + t.outH →
      t.outX0 ≤ col.val → col.val < t.outX0 + t.outW →
      ∀ (hChT : ch.val < (td.outputs[oiT]'oiT.isLt).dims.c)
        (hYT : t.cropY + (r.val - t.outY0) < (td.outputs[oiT]'oiT.isLt).dims.h)
        (hXT : t.cropX + (col.val - t.outX0) < (td.outputs[oiT]'oiT.isLt).dims.w),
        td.eval hTileValid tileXs oiT ⟨ch.val, hChT⟩
          ⟨t.cropY + (r.val - t.outY0), hYT⟩ ⟨t.cropX + (col.val - t.outX0), hXT⟩ =
        fullDesc.eval hFullValid fullXs oi ch r col)
    (oi : Fin fullDesc.outputs.size)
    (ch : Fin (fullDesc.outputs[oi]'oi.isLt).dims.c)
    (r : Fin (fullDesc.outputs[oi]'oi.isLt).dims.h)
    (col : Fin (fullDesc.outputs[oi]'oi.isLt).dims.w)
    (hCont : rectContains t r.val col.val = true)
    (hOi : oi.val < (fullDesc.outputs.map fun o : DagAneOutput => { o with dims := { c := o.dims.c, h := p.outH, w := p.outW } }).size)
    (hChT : ch.val < ((fullDesc.outputs.map fun o : DagAneOutput => { o with dims := { c := o.dims.c, h := p.outH, w := p.outW } })[oi.val]'hOi).dims.c)
    (hYT : t.cropY + (r.val - t.outY0) < ((fullDesc.outputs.map fun o : DagAneOutput => { o with dims := { c := o.dims.c, h := p.outH, w := p.outW } })[oi.val]'hOi).dims.h)
    (hXT : t.cropX + (col.val - t.outX0) < ((fullDesc.outputs.map fun o : DagAneOutput => { o with dims := { c := o.dims.c, h := p.outH, w := p.outW } })[oi.val]'hOi).dims.w) :
    elemAt ((fullDesc.outputs.map fun o : DagAneOutput => { o with dims := { c := o.dims.c, h := p.outH, w := p.outW } })[oi.val]'hOi).dims
      (packedOutOffset (fullDesc.outputs.map fun o : DagAneOutput => { o with dims := { c := o.dims.c, h := p.outH, w := p.outW } }) oi.val)
      yTile ⟨ch.val, hChT⟩ ⟨t.cropY + (r.val - t.outY0), hYT⟩ ⟨t.cropX + (col.val - t.outX0), hXT⟩ =
      some (fullDesc.eval hFullValid fullXs oi ch r col) := by
  have hInR : t.outY0 ≤ r.val ∧ r.val < t.outY0 + t.outH ∧ t.outX0 ≤ col.val ∧ col.val < t.outX0 + t.outW :=
    of_decide_eq_true hCont
  have hOiTd : oi.val < td.outputs.size := by rw [hTdOuts]; exact hOi
  have hChTd : ch.val < (td.outputs[oi.val]'hOiTd).dims.c := by
    simp only [hTdOuts, Array.getElem_map]; exact ch.isLt
  have hYTd : t.cropY + (r.val - t.outY0) < (td.outputs[oi.val]'hOiTd).dims.h := by
    simp only [hTdOuts, Array.getElem_map]; omega
  have hXTd : t.cropX + (col.val - t.outX0) < (td.outputs[oi.val]'hOiTd).dims.w := by
    simp only [hTdOuts, Array.getElem_map]; omega
  have hPixHW := hOutElem ⟨oi.val, hOiTd⟩ ⟨ch.val, hChTd⟩
    ⟨t.cropY + (r.val - t.outY0), hYTd⟩ ⟨t.cropX + (col.val - t.outX0), hXTd⟩
  have hPixMath := hEvalEq oi ⟨oi.val, hOiTd⟩ rfl ch r col hInR.1 hInR.2.1 hInR.2.2.1 hInR.2.2.2 hChTd hYTd hXTd
  have hCastElem : ∀ (outs1 outs2 : Array DagAneOutput) (heq : outs1 = outs2)
      (k : Nat) (hk1 : k < outs1.size) (hk2 : k < outs2.size)
      (c' r' w' : Nat)
      (hc1 : c' < (outs1[k]'hk1).dims.c) (hr1 : r' < (outs1[k]'hk1).dims.h) (hw1 : w' < (outs1[k]'hk1).dims.w)
      (hc2 : c' < (outs2[k]'hk2).dims.c) (hr2 : r' < (outs2[k]'hk2).dims.h) (hw2 : w' < (outs2[k]'hk2).dims.w),
      elemAt (outs1[k]'hk1).dims (packedOutOffset outs1 k) yTile ⟨c', hc1⟩ ⟨r', hr1⟩ ⟨w', hw1⟩ =
      elemAt (outs2[k]'hk2).dims (packedOutOffset outs2 k) yTile ⟨c', hc2⟩ ⟨r', hr2⟩ ⟨w', hw2⟩ := by
    intro outs1 outs2 heq; subst heq; intros; rfl
  rw [hCastElem _ _ hTdOuts.symm oi.val hOi hOiTd ch.val (t.cropY + (r.val - t.outY0)) (t.cropX + (col.val - t.outX0))
        hChT hYT hXT hChTd hYTd hXTd]
  exact hPixHW.trans (congrArg some hPixMath)


end Vane.Proofs
