module

import Vane.Proofs.ProofHelpers
public import Vane.Proofs.VerifyTile.Axis
import Vane.Proofs.VerifyTile.Partition
import Vane.Proofs.BackendDag.Conv
import Vane.Proofs.BackendDag.Shared

public section

/-! Submodule of `Vane.Proofs.VerifyTile`: Env lemmas. -/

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
-- 5. Per-Op Spatial Locality & Congruence Lemmas
-- ============================================================================

/-- Value agreement between full-frame `fEnv` and tiled `tEnv` for `v` with role `st`. -/
@[expose]
def TileValMatches (fEnv tEnv : DagEnv) (v : ValueId) : TileValState → Prop
  | .spatial ySt xSt =>
    AxisStateInv ySt ∧ AxisStateInv xSt ∧
    ∀ fd ft td tt,
      lookupDagVal fEnv v = some ⟨fd, ft⟩ →
      lookupDagVal tEnv v = some ⟨td, tt⟩ →
      fd.c = td.c ∧ fd.h = ySt.fullDim ∧ fd.w = xSt.fullDim ∧
      td.h = ySt.tileDim ∧ td.w = xSt.tileDim ∧
      ∀ (ch y x : Nat) (hchF : ch < fd.c) (hchT : ch < td.c)
        (_hyLo : ySt.validLo ≤ y) (_hyHi : y < ySt.validHi)
        (_hxLo : xSt.validLo ≤ x) (_hxHi : x < xSt.validHi)
        (hyF : y < fd.h) (hxF : x < fd.w)
        (hyT : y - ySt.origin < td.h) (hxT : x - xSt.origin < td.w),
        tt ⟨ch, hchT⟩ ⟨y - ySt.origin, hyT⟩ ⟨x - xSt.origin, hxT⟩ =
          ft ⟨ch, hchF⟩ ⟨y, hyF⟩ ⟨x, hxF⟩
  | .broadcast1x1 =>
    ∀ fd ft td tt,
      lookupDagVal fEnv v = some ⟨fd, ft⟩ →
      lookupDagVal tEnv v = some ⟨td, tt⟩ →
      fd.c = td.c ∧ fd.h = 1 ∧ fd.w = 1 ∧ td.h = 1 ∧ td.w = 1 ∧
      ∀ (ch : Nat) (hchF : ch < fd.c) (hchT : ch < td.c)
        (hyF : 0 < fd.h) (hxF : 0 < fd.w) (hyT : 0 < td.h) (hxT : 0 < td.w),
        tt ⟨ch, hchT⟩ ⟨0, hyT⟩ ⟨0, hxT⟩ = ft ⟨ch, hchF⟩ ⟨0, hyF⟩ ⟨0, hxF⟩
  | .constAnchor => True

/-- Environment-wide agreement predicate for all values tracked in `stEnv`. -/
@[expose]
def TileEnvMatches (stEnv : List (ValueId × TileValState)) (fEnv tEnv : DagEnv) : Prop :=
  ∀ v st, lookupTileState stEnv v = some st → TileValMatches fEnv tEnv v st

theorem tileEnvMatches_cons
    {stEnv : List (ValueId × TileValState)} {fEnv tEnv : DagEnv}
    {outId : ValueId} {fVal tVal : DagVal} {outSt : TileValState}
    (hPrev : TileEnvMatches stEnv fEnv tEnv)
    (hHead : TileValMatches ((outId, fVal) :: fEnv) ((outId, tVal) :: tEnv) outId outSt) :
    TileEnvMatches ((outId, outSt) :: stEnv) ((outId, fVal) :: fEnv) ((outId, tVal) :: tEnv) := by
  intro v st hlu
  unfold lookupTileState at hlu
  by_cases hEq : outId == v
  · simp only [hEq, ↓reduceIte, Option.some.injEq] at hlu
    subst hlu; rw [← beq_iff_eq.mp hEq]; exact hHead
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hlu
    have hOld := hPrev v st hlu
    cases st with
    | constAnchor => trivial
    | broadcast1x1 =>
      intro fd ft td tt hF hT
      unfold lookupDagVal at hF hT
      simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hF hT
      exact hOld fd ft td tt hF hT
    | spatial ySt xSt =>
      refine ⟨hOld.1, hOld.2.1, fun fd ft td tt hF hT => ?_⟩
      unfold lookupDagVal at hF hT
      simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hF hT
      exact hOld.2.2 fd ft td tt hF hT

theorem bcastIdx_id_of_lt {n i : Nat} (hi : i < n) : bcastIdx n i = i := by
  unfold bcastIdx
  cases h1 : (n == 1) with
  | true =>
    have hn : n = 1 := beq_iff_eq.mp h1
    simp only [↓reduceIte]; omega
  | false => simp only [Bool.false_eq_true, ↓reduceIte]

theorem evalNeConvPixel_window_eq
    {hT wT hF wF cinW kh kw sy sx ptT plT ptF plF : Nat} {isDw : Bool}
    {readT readF : Nat → Nat → Nat → UInt16}
    {weightAt : Nat → Nat → Nat → UInt16} {biasAt : Nat → UInt16}
    {oc qyT qxT qyF qxF : Nat}
    (hY : ∀ ky < kh,
      let iyT : Int := ((qyT * sy + ky : Nat) : Int) - (ptT : Int)
      let iyF : Int := ((qyF * sy + ky : Nat) : Int) - (ptF : Int)
      ((0 ≤ iyT ∧ iyT < (hT : Int)) ↔ (0 ≤ iyF ∧ iyF < (hF : Int))))
    (hX : ∀ kx < kw,
      let ixT : Int := ((qxT * sx + kx : Nat) : Int) - (plT : Int)
      let ixF : Int := ((qxF * sx + kx : Nat) : Int) - (plF : Int)
      ((0 ≤ ixT ∧ ixT < (wT : Int)) ↔ (0 ≤ ixF ∧ ixF < (wF : Int))))
    (hRead : ∀ ci < cinW, ∀ ky < kh, ∀ kx < kw,
      let inCh := if isDw then oc else ci
      let iyT : Int := ((qyT * sy + ky : Nat) : Int) - (ptT : Int)
      let iyF : Int := ((qyF * sy + ky : Nat) : Int) - (ptF : Int)
      let ixT : Int := ((qxT * sx + kx : Nat) : Int) - (plT : Int)
      let ixF : Int := ((qxF * sx + kx : Nat) : Int) - (plF : Int)
      0 ≤ iyT → iyT < (hT : Int) → 0 ≤ ixT → ixT < (wT : Int) →
      readT inCh iyT.toNat ixT.toNat = readF inCh iyF.toNat ixF.toNat) :
    evalNeConvPixel hT wT cinW kh kw sy sx ptT plT isDw readT weightAt biasAt oc qyT qxT false =
    evalNeConvPixel hF wF cinW kh kw sy sx ptF plF isDw readF weightAt biasAt oc qyF qxF false := by
  unfold evalNeConvPixel; dsimp only
  apply congrArg q15ToFp16
  apply list_foldl_congr; intro _ ci hciMem
  have hci : ci < cinW := List.mem_range.mp hciMem
  apply array_foldl_congr; intro _ tpOpt htpMem
  cases tpOpt with
  | none => rfl
  | some tp =>
    rcases convPhaseTapSlots_mem_lt htpMem with ⟨hky, hkx, _⟩
    dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
    have hYi := hY (tp / kw) hky
    have hXi := hX (tp % kw) hkx
    apply congrArg (macAdd _)
    by_cases h1 : 0 ≤ ((qyT * sy + tp / kw : Nat) : Int) - (ptT : Int) ∧
        ((qyT * sy + tp / kw : Nat) : Int) - (ptT : Int) < (hT : Int) ∧
        0 ≤ ((qxT * sx + tp % kw : Nat) : Int) - (plT : Int) ∧
        ((qxT * sx + tp % kw : Nat) : Int) - (plT : Int) < (wT : Int)
    · have h2 : 0 ≤ ((qyF * sy + tp / kw : Nat) : Int) - (ptF : Int) ∧
          ((qyF * sy + tp / kw : Nat) : Int) - (ptF : Int) < (hF : Int) ∧
          0 ≤ ((qxF * sx + tp % kw : Nat) : Int) - (plF : Int) ∧
          ((qxF * sx + tp % kw : Nat) : Int) - (plF : Int) < (wF : Int) :=
        ⟨(hYi.mp ⟨h1.1, h1.2.1⟩).1, (hYi.mp ⟨h1.1, h1.2.1⟩).2,
         (hXi.mp ⟨h1.2.2.1, h1.2.2.2⟩).1, (hXi.mp ⟨h1.2.2.1, h1.2.2.2⟩).2⟩
      rw [ite_pos' h1, ite_pos' h2]
      exact congrArg (macProd · _) (hRead ci hci (tp / kw) hky (tp % kw) hkx h1.1 h1.2.1 h1.2.2.1 h1.2.2.2)
    · have h2 : ¬(0 ≤ ((qyF * sy + tp / kw : Nat) : Int) - (ptF : Int) ∧
          ((qyF * sy + tp / kw : Nat) : Int) - (ptF : Int) < (hF : Int) ∧
          0 ≤ ((qxF * sx + tp % kw : Nat) : Int) - (plF : Int) ∧
          ((qxF * sx + tp % kw : Nat) : Int) - (plF : Int) < (wF : Int)) := fun h2' =>
        let hy := hYi.mpr ⟨h2'.1, h2'.2.1⟩
        let hx := hXi.mpr ⟨h2'.2.2.1, h2'.2.2.2⟩
        h1 ⟨hy.1, hy.2, hx.1, hx.2⟩
      rw [ite_neg' h1, ite_neg' h2]

theorem evalNeConvPixel_zeroWeights_eq
    {h1 w1 h2 w2 cinW kh kw sy sx pt pl : Nat} {isDw : Bool}
    {read1 read2 : Nat → Nat → Nat → UInt16}
    {weightAt : Nat → Nat → Nat → UInt16} {biasAt : Nat → UInt16}
    {oc qy qx : Nat}
    (hZeroW : ∀ ci tp, (weightAt oc ci tp &&& 0x7fff) == 0) :
    evalNeConvPixel h1 w1 cinW kh kw sy sx pt pl isDw read1 weightAt biasAt oc qy qx false =
    evalNeConvPixel h2 w2 cinW kh kw sy sx pt pl isDw read2 weightAt biasAt oc qy qx false := by
  unfold evalNeConvPixel; dsimp only
  apply congrArg q15ToFp16
  apply list_foldl_congr; intro _ ci _
  apply array_foldl_congr; intro _ tpOpt _
  cases tpOpt with
  | none => rfl
  | some tp =>
    dsimp only
    have hw0 : (weightAt oc ci tp &&& 0x7fff) == 0 := hZeroW ci tp
    have hMp : ∀ x, macProd x (weightAt oc ci tp) = { val := 0, posInf := false, negInf := false } := fun x => by
      unfold macProd; simp [hw0]
    rw [hMp, hMp]

private theorem pePoolSumAxis_congr (k : Nat) (f g : Nat → F16Exact)
    (h : ∀ i < k, f i = g i) : pePoolSumAxis k f = pePoolSumAxis k g := by
  cases k with
  | zero => rfl
  | succ k1 =>
    cases k1 with
    | zero => simp [pePoolSumAxis, h 0 (by omega)]
    | succ k2 =>
      cases k2 with
      | zero => simp [pePoolSumAxis, h 0 (by omega), h 1 (by omega)]
      | succ k3 =>
        cases k3 with
        | zero => simp [pePoolSumAxis, h 0 (by omega), h 1 (by omega), h 2 (by omega)]
        | succ k4 =>
          cases k4 with
          | zero => simp [pePoolSumAxis, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]
          | succ k5 =>
            cases k5 with
            | zero =>
              simp [pePoolSumAxis, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega)]
            | succ _ => rfl

theorem evalPePoolPixel_window_eq
    {hT wT hF wF kh kw sy sx ptT plT ptF plF : Nat} {kind : PePoolKind}
    {readT readF : Nat → Nat → Nat → UInt16}
    {ch oyT oxT oyF oxF : Nat}
    (hY : ∀ ky < kh,
      let iyT : Int := ((oyT * sy + ky : Nat) : Int) - (ptT : Int)
      let iyF : Int := ((oyF * sy + ky : Nat) : Int) - (ptF : Int)
      ((0 ≤ iyT ∧ iyT < (hT : Int)) ↔ (0 ≤ iyF ∧ iyF < (hF : Int))))
    (hX : ∀ kx < kw,
      let ixT : Int := ((oxT * sx + kx : Nat) : Int) - (plT : Int)
      let ixF : Int := ((oxF * sx + kx : Nat) : Int) - (plF : Int)
      ((0 ≤ ixT ∧ ixT < (wT : Int)) ↔ (0 ≤ ixF ∧ ixF < (wF : Int))))
    (hRead : ∀ ky < kh, ∀ kx < kw,
      let iyT : Int := ((oyT * sy + ky : Nat) : Int) - (ptT : Int)
      let iyF : Int := ((oyF * sy + ky : Nat) : Int) - (ptF : Int)
      let ixT : Int := ((oxT * sx + kx : Nat) : Int) - (plT : Int)
      let ixF : Int := ((oxF * sx + kx : Nat) : Int) - (plF : Int)
      0 ≤ iyT → iyT < (hT : Int) → 0 ≤ ixT → ixT < (wT : Int) →
      readT ch iyT.toNat ixT.toNat = readF ch iyF.toNat ixF.toNat) :
    evalPePoolPixel hT wT kh kw sy sx ptT plT kind readT ch oyT oxT =
    evalPePoolPixel hF wF kh kw sy sx ptF plF kind readF ch oyF oxF := by
  cases kind with
  | max =>
    unfold evalPePoolPixel; dsimp only
    suffices hFold :
        (List.range kh).foldl (fun (accY : Option F16Exact) (ky : Nat) =>
          let iyInt : Int := (oyT * sy + ky : Nat) - (ptT : Int)
          if 0 ≤ iyInt ∧ iyInt < (hT : Int) then
            let iy := iyInt.toNat
            (List.range kw).foldl (fun accX (kx : Nat) =>
              let ixInt : Int := (oxT * sx + kx : Nat) - (plT : Int)
              if 0 ≤ ixInt ∧ ixInt < (wT : Int) then
                let v := F16Exact.ofBits (readT ch iy ixInt.toNat)
                match accX with
                | none => some v
                | some cur => some (if cur.le v then v else cur)
              else accX) accY
          else accY) none =
        (List.range kh).foldl (fun (accY : Option F16Exact) (ky : Nat) =>
          let iyInt : Int := (oyF * sy + ky : Nat) - (ptF : Int)
          if 0 ≤ iyInt ∧ iyInt < (hF : Int) then
            let iy := iyInt.toNat
            (List.range kw).foldl (fun accX (kx : Nat) =>
              let ixInt : Int := (oxF * sx + kx : Nat) - (plF : Int)
              if 0 ≤ ixInt ∧ ixInt < (wF : Int) then
                let v := F16Exact.ofBits (readF ch iy ixInt.toNat)
                match accX with
                | none => some v
                | some cur => some (if cur.le v then v else cur)
              else accX) accY
          else accY) none by
      exact congrArg (fun (m : Option F16Exact) => match m with | none => 0x0000 | some best => F16Exact.round16 best) hFold
    apply list_foldl_congr; intro accY ky hkyMem
    have hky : ky < kh := List.mem_range.mp hkyMem
    by_cases hy1 : 0 ≤ ((oyT * sy + ky : Nat) : Int) - (ptT : Int) ∧
        ((oyT * sy + ky : Nat) : Int) - (ptT : Int) < (hT : Int)
    · have hy2 := (hY ky hky).mp hy1
      dsimp only
      rw [ite_pos' hy1, ite_pos' hy2]
      apply list_foldl_congr; intro accX kx hkxMem
      have hkx : kx < kw := List.mem_range.mp hkxMem
      by_cases hx1 : 0 ≤ ((oxT * sx + kx : Nat) : Int) - (plT : Int) ∧
          ((oxT * sx + kx : Nat) : Int) - (plT : Int) < (wT : Int)
      · have hx2 := (hX kx hkx).mp hx1
        rw [ite_pos' hx1, ite_pos' hx2, hRead ky hky kx hkx hy1.1 hy1.2 hx1.1 hx1.2]
      · have hx2 : ¬(0 ≤ ((oxF * sx + kx : Nat) : Int) - (plF : Int) ∧
            ((oxF * sx + kx : Nat) : Int) - (plF : Int) < (wF : Int)) := fun h => hx1 ((hX kx hkx).mpr h)
        rw [ite_neg' hx1, ite_neg' hx2]
    · have hy2 : ¬(0 ≤ ((oyF * sy + ky : Nat) : Int) - (ptF : Int) ∧
          ((oyF * sy + ky : Nat) : Int) - (ptF : Int) < (hF : Int)) := fun h => hy1 ((hY ky hky).mpr h)
      dsimp only; rw [ite_neg' hy1, ite_neg' hy2]
  | avg excludePad =>
    unfold evalPePoolPixel; dsimp only
    have hSumEq :
        pePoolSumAxis kh (fun ky =>
          let iyInt : Int := (oyT * sy + ky : Nat) - (ptT : Int)
          if 0 ≤ iyInt ∧ iyInt < (hT : Int) then
            pePoolSumAxis kw fun kx =>
              let ixInt : Int := (oxT * sx + kx : Nat) - (plT : Int)
              if 0 ≤ ixInt ∧ ixInt < (wT : Int) then F16Exact.ofBits (readT ch iyInt.toNat ixInt.toNat)
              else ⟨false, 0, 0⟩
          else ⟨false, 0, 0⟩) =
        pePoolSumAxis kh (fun ky =>
          let iyInt : Int := (oyF * sy + ky : Nat) - (ptF : Int)
          if 0 ≤ iyInt ∧ iyInt < (hF : Int) then
            pePoolSumAxis kw fun kx =>
              let ixInt : Int := (oxF * sx + kx : Nat) - (plF : Int)
              if 0 ≤ ixInt ∧ ixInt < (wF : Int) then F16Exact.ofBits (readF ch iyInt.toNat ixInt.toNat)
              else ⟨false, 0, 0⟩
          else ⟨false, 0, 0⟩) := by
      apply pePoolSumAxis_congr; intro ky hky
      by_cases hy1 : 0 ≤ ((oyT * sy + ky : Nat) : Int) - (ptT : Int) ∧
          ((oyT * sy + ky : Nat) : Int) - (ptT : Int) < (hT : Int)
      · have hy2 := (hY ky hky).mp hy1
        dsimp only
        rw [ite_pos' hy1, ite_pos' hy2]
        apply pePoolSumAxis_congr; intro kx hkx
        by_cases hx1 : 0 ≤ ((oxT * sx + kx : Nat) : Int) - (plT : Int) ∧
            ((oxT * sx + kx : Nat) : Int) - (plT : Int) < (wT : Int)
        · have hx2 := (hX kx hkx).mp hx1
          rw [ite_pos' hx1, ite_pos' hx2, hRead ky hky kx hkx hy1.1 hy1.2 hx1.1 hx1.2]
        · have hx2 : ¬(0 ≤ ((oxF * sx + kx : Nat) : Int) - (plF : Int) ∧
              ((oxF * sx + kx : Nat) : Int) - (plF : Int) < (wF : Int)) := fun h => hx1 ((hX kx hkx).mpr h)
          rw [ite_neg' hx1, ite_neg' hx2]
      · have hy2 : ¬(0 ≤ ((oyF * sy + ky : Nat) : Int) - (ptF : Int) ∧
            ((oyF * sy + ky : Nat) : Int) - (ptF : Int) < (hF : Int)) := fun h => hy1 ((hY ky hky).mpr h)
        dsimp only; rw [ite_neg' hy1, ite_neg' hy2]
    have hCntY :
        (List.range kh).foldl (fun c (ky : Nat) =>
          let iyInt : Int := (oyT * sy + ky : Nat) - (ptT : Int)
          if 0 ≤ iyInt ∧ iyInt < (hT : Int) then c + 1 else c) 0 =
        (List.range kh).foldl (fun c (ky : Nat) =>
          let iyInt : Int := (oyF * sy + ky : Nat) - (ptF : Int)
          if 0 ≤ iyInt ∧ iyInt < (hF : Int) then c + 1 else c) 0 := by
      apply list_foldl_congr; intro c ky hkyMem
      have hky : ky < kh := List.mem_range.mp hkyMem
      simp only [hY ky hky]
    have hCntX :
        (List.range kw).foldl (fun c (kx : Nat) =>
          let ixInt : Int := (oxT * sx + kx : Nat) - (plT : Int)
          if 0 ≤ ixInt ∧ ixInt < (wT : Int) then c + 1 else c) 0 =
        (List.range kw).foldl (fun c (kx : Nat) =>
          let ixInt : Int := (oxF * sx + kx : Nat) - (plF : Int)
          if 0 ≤ ixInt ∧ ixInt < (wF : Int) then c + 1 else c) 0 := by
      apply list_foldl_congr; intro c kx hkxMem
      have hkx : kx < kw := List.mem_range.mp hkxMem
      simp only [hX kx hkx]
    rw [hSumEq, hCntY, hCntX]

theorem evalNePoolPixel_window_eq
    {hT wT hF wF kh kw sy sx ptT plT ptF plF : Nat} {kind : NePoolKind}
    {readT readF : Nat → Nat → Nat → UInt16}
    {ch oyT oxT oyF oxF : Nat}
    (hY : ∀ ky < kh,
      let iyT : Int := ((oyT * sy + ky : Nat) : Int) - (ptT : Int)
      let iyF : Int := ((oyF * sy + ky : Nat) : Int) - (ptF : Int)
      ((0 ≤ iyT ∧ iyT < (hT : Int)) ↔ (0 ≤ iyF ∧ iyF < (hF : Int))))
    (hX : ∀ kx < kw,
      let ixT : Int := ((oxT * sx + kx : Nat) : Int) - (plT : Int)
      let ixF : Int := ((oxF * sx + kx : Nat) : Int) - (plF : Int)
      ((0 ≤ ixT ∧ ixT < (wT : Int)) ↔ (0 ≤ ixF ∧ ixF < (wF : Int))))
    (hRead : ∀ ky < kh, ∀ kx < kw,
      let iyT : Int := ((oyT * sy + ky : Nat) : Int) - (ptT : Int)
      let iyF : Int := ((oyF * sy + ky : Nat) : Int) - (ptF : Int)
      let ixT : Int := ((oxT * sx + kx : Nat) : Int) - (plT : Int)
      let ixF : Int := ((oxF * sx + kx : Nat) : Int) - (plF : Int)
      0 ≤ iyT → iyT < (hT : Int) → 0 ≤ ixT → ixT < (wT : Int) →
      readT ch iyT.toNat ixT.toNat = readF ch iyF.toNat ixF.toNat) :
    evalNePoolPixel hT wT kh kw sy sx ptT plT kind readT ch oyT oxT =
    evalNePoolPixel hF wF kh kw sy sx ptF plF kind readF ch oyF oxF := by
  cases kind with
  | max =>
    unfold evalNePoolPixel; dsimp only
    apply congrArg (Option.getD · 0x0000)
    apply list_foldl_congr; intro accY ky hkyMem
    have hky : ky < kh := List.mem_range.mp hkyMem
    by_cases hy1 : 0 ≤ ((oyT * sy + ky : Nat) : Int) - (ptT : Int) ∧
        ((oyT * sy + ky : Nat) : Int) - (ptT : Int) < (hT : Int)
    · have hy2 := (hY ky hky).mp hy1
      rw [ite_pos' hy1, ite_pos' hy2]
      apply list_foldl_congr; intro accX kx hkxMem
      have hkx : kx < kw := List.mem_range.mp hkxMem
      by_cases hx1 : 0 ≤ ((oxT * sx + kx : Nat) : Int) - (plT : Int) ∧
          ((oxT * sx + kx : Nat) : Int) - (plT : Int) < (wT : Int)
      · have hx2 := (hX kx hkx).mp hx1
        rw [ite_pos' hx1, ite_pos' hx2, hRead ky hky kx hkx hy1.1 hy1.2 hx1.1 hx1.2]
      · have hx2 : ¬(0 ≤ ((oxF * sx + kx : Nat) : Int) - (plF : Int) ∧
            ((oxF * sx + kx : Nat) : Int) - (plF : Int) < (wF : Int)) := fun h => hx1 ((hX kx hkx).mpr h)
        rw [ite_neg' hx1, ite_neg' hx2]
    · have hy2 : ¬(0 ≤ ((oyF * sy + ky : Nat) : Int) - (ptF : Int) ∧
          ((oyF * sy + ky : Nat) : Int) - (ptF : Int) < (hF : Int)) := fun h => hy1 ((hY ky hky).mpr h)
      rw [ite_neg' hy1, ite_neg' hy2]
  | avg scaleBits =>
    unfold evalNePoolPixel; dsimp only
    apply congrArg (fun a => nePoolScaleMul (q15ToFp16 a) scaleBits)
    apply list_foldl_congr; intro accY ky hkyMem
    have hky : ky < kh := List.mem_range.mp hkyMem
    by_cases hy1 : 0 ≤ ((oyT * sy + ky : Nat) : Int) - (ptT : Int) ∧
        ((oyT * sy + ky : Nat) : Int) - (ptT : Int) < (hT : Int)
    · have hy2 := (hY ky hky).mp hy1
      rw [ite_pos' hy1, ite_pos' hy2]
      apply list_foldl_congr; intro accX kx hkxMem
      have hkx : kx < kw := List.mem_range.mp hkxMem
      by_cases hx1 : 0 ≤ ((oxT * sx + kx : Nat) : Int) - (plT : Int) ∧
          ((oxT * sx + kx : Nat) : Int) - (plT : Int) < (wT : Int)
      · have hx2 := (hX kx hkx).mp hx1
        rw [ite_pos' hx1, ite_pos' hx2, hRead ky hky kx hkx hy1.1 hy1.2 hx1.1 hx1.2]
      · have hx2 : ¬(0 ≤ ((oxF * sx + kx : Nat) : Int) - (plF : Int) ∧
            ((oxF * sx + kx : Nat) : Int) - (plF : Int) < (wF : Int)) := fun h => hx1 ((hX kx hkx).mpr h)
        rw [ite_neg' hx1, ite_neg' hx2]
    · have hy2 : ¬(0 ≤ ((oyF * sy + ky : Nat) : Int) - (ptF : Int) ∧
          ((oyF * sy + ky : Nat) : Int) - (ptF : Int) < (hF : Int)) := fun h => hy1 ((hY ky hky).mpr h)
      rw [ite_neg' hy1, ite_neg' hy2]

theorem evalNeChannelReducePixel_congr
    {cin1 cin2 : Nat} (hCin : cin1 = cin2) {kind : NeChannelReduceKind}
    {read1 read2 : Nat → Nat → Nat → UInt16} {y1 x1 y2 x2 : Nat}
    (h : ∀ ch < cin2, read1 ch y1 x1 = read2 ch y2 x2) :
    evalNeChannelReducePixel cin1 kind read1 y1 x1 =
    evalNeChannelReducePixel cin2 kind read2 y2 x2 := by
  subst hCin
  cases kind with
  | max =>
    unfold evalNeChannelReducePixel; dsimp only
    apply congrArg (Option.getD · 0x0000)
    apply list_foldl_congr; intro acc ch hchMem
    rw [h ch (List.mem_range.mp hchMem)]
  | min =>
    unfold evalNeChannelReducePixel; dsimp only
    apply congrArg (Option.getD · 0x0000)
    apply list_foldl_congr; intro acc ch hchMem
    rw [h ch (List.mem_range.mp hchMem)]
  | sum scaleBits =>
    unfold evalNeChannelReducePixel; dsimp only
    apply congrArg (fun a => nePoolScaleMul (q15ToFp16 a) scaleBits)
    apply list_foldl_congr; intro acc ch hchMem
    rw [h ch (List.mem_range.mp hchMem)]

private theorem validateConcatInputsAux_role
    {stEnv : List (ValueId × TileValState)} :
    ∀ {refSt outSt : TileValState} {inIds : List ValueId} {fInDs tInDs : List TensorDims},
      validateConcatInputsAux stEnv refSt inIds fInDs tInDs = .ok outSt →
      (∀ ry rx, refSt = .spatial ry rx → ∃ oy ox, outSt = .spatial oy ox) ∧
      (refSt = .broadcast1x1 → outSt = .broadcast1x1)
  | refSt, outSt, [], [], [], hVal => by
    cases hVal
    exact ⟨fun ry rx h => ⟨ry, rx, h⟩, id⟩
  | refSt, outSt, v :: vs, fd :: fds, td :: tds, hVal => by
    unfold validateConcatInputsAux at hVal
    have h1 := except_ite_throw_ok hVal
    cases hLu : lookupTileState stEnv v with
    | none => rw [hLu] at h1; cases h1.2
    | some st =>
      rw [hLu] at h1
      have h1b := except_bind_pure_ok h1.2
      cases refSt with
      | constAnchor => cases st <;> cases h1b
      | spatial ry rx =>
        cases st with
        | spatial sy sx =>
          have h2 := except_ite_throw_ok h1b
          have h3 := except_ite_throw_ok h2.2
          have hRec := validateConcatInputsAux_role h3.2
          exact ⟨fun _ _ _ => hRec.1 _ _ rfl, fun h => by cases h⟩
        | broadcast1x1 => cases h1b
        | constAnchor => cases h1b
      | broadcast1x1 =>
        cases st with
        | broadcast1x1 =>
          have h2 := except_ite_throw_ok h1b
          have hRec := validateConcatInputsAux_role h2.2
          exact ⟨fun _ _ h => (by cases h), fun _ => hRec.2 rfl⟩
        | spatial _ _ => cases h1b
        | constAnchor => cases h1b
  | _, _, [], _ :: _, _, hVal => by cases hVal
  | _, _, [], [], _ :: _, hVal => by cases hVal
  | _, _, _ :: _, [], _, hVal => by cases hVal
  | _, _, _ :: _, _ :: _, [], hVal => by cases hVal

private theorem validateConcatInputsAux_sound
    {stEnv : List (ValueId × TileValState)} {fEnv tEnv : DagEnv}
    {fOutH fOutW tOutH tOutW : Nat}
    (hInv : TileEnvMatches stEnv fEnv tEnv) :
    ∀ {refSt outSt : TileValState} {inIds : List ValueId}
      {fInDs tInDs : List TensorDims}
      {fTs tTs : List (Σ d : TensorDims, Tensor UInt16 d)},
      validateConcatInputsAux stEnv refSt inIds fInDs tInDs = .ok outSt →
      lookupDagConcatInputs fEnv fOutH fOutW inIds fInDs = some fTs →
      lookupDagConcatInputs tEnv tOutH tOutW inIds tInDs = some tTs →
      (∀ (ySt xSt : AxisValidState), refSt = .spatial ySt xSt →
        AxisStateInv ySt ∧ AxisStateInv xSt ∧
        ySt.fullDim = fOutH ∧ xSt.fullDim = fOutW ∧
        ySt.tileDim = tOutH ∧ xSt.tileDim = tOutW) →
      (refSt = .broadcast1x1 → fOutH = 1 ∧ fOutW = 1 ∧ tOutH = 1 ∧ tOutW = 1) →
      refSt ≠ .constAnchor →
      (∃ ySt xSt, outSt = .spatial ySt xSt ∧
        AxisStateInv ySt ∧ AxisStateInv xSt ∧
        ySt.fullDim = fOutH ∧ xSt.fullDim = fOutW ∧
        ySt.tileDim = tOutH ∧ xSt.tileDim = tOutW ∧
        (∀ ry rx, refSt = .spatial ry rx →
          ySt.origin = ry.origin ∧ xSt.origin = rx.origin ∧
          (∀ y, ySt.validLo ≤ y → y < ySt.validHi → ry.validLo ≤ y ∧ y < ry.validHi) ∧
          (∀ x, xSt.validLo ≤ x → x < xSt.validHi → rx.validLo ≤ x ∧ x < rx.validHi)) ∧
        ∀ (ch y x : Nat) (_hyLo : ySt.validLo ≤ y) (_hyHi : y < ySt.validHi)
          (_hxLo : xSt.validLo ≤ x) (_hxHi : x < xSt.validHi)
          (hyF : y < fOutH) (hxF : x < fOutW)
          (hyT : y - ySt.origin < tOutH) (hxT : x - xSt.origin < tOutW),
          evalConcatPixel tOutH tOutW tTs ch ⟨y - ySt.origin, hyT⟩ ⟨x - xSt.origin, hxT⟩ =
          evalConcatPixel fOutH fOutW fTs ch ⟨y, hyF⟩ ⟨x, hxF⟩) ∨
      (outSt = .broadcast1x1 ∧
        fOutH = 1 ∧ fOutW = 1 ∧ tOutH = 1 ∧ tOutW = 1 ∧
        ∀ (ch : Nat) (hyF : 0 < fOutH) (hxF : 0 < fOutW) (hyT : 0 < tOutH) (hxT : 0 < tOutW),
          evalConcatPixel tOutH tOutW tTs ch ⟨0, hyT⟩ ⟨0, hxT⟩ =
          evalConcatPixel fOutH fOutW fTs ch ⟨0, hyF⟩ ⟨0, hxF⟩)
  | refSt, outSt, [], [], [], fTs, tTs, hVal, hF, hT, hSp, hBc, hNe => by
    cases hVal; cases hF; cases hT
    cases refSt with
    | constAnchor => exact absurd rfl hNe
    | broadcast1x1 =>
      rcases hBc rfl with ⟨h1, h2, h3, h4⟩
      exact Or.inr ⟨rfl, h1, h2, h3, h4, fun _ _ _ _ _ => rfl⟩
    | spatial ry rx =>
      rcases hSp ry rx rfl with ⟨hyI, hxI, hfH, hfW, htH, htW⟩
      exact Or.inl ⟨ry, rx, rfl, hyI, hxI, hfH, hfW, htH, htW,
        fun _ _ heq => by cases heq; exact ⟨rfl, rfl, fun _ h1 h2 => ⟨h1, h2⟩, fun _ h1 h2 => ⟨h1, h2⟩⟩,
        fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
  | refSt, outSt, v :: vs, fd :: fds, td :: tds, fTs, tTs, hVal, hF, hT, hSp, hBc, hNe => by
    unfold validateConcatInputsAux at hVal
    have h1 := except_ite_throw_ok hVal
    have hCEq : fd.c = td.c := by have := h1.1; simp only [bne_eq_false_iff_eq] at this; exact this
    cases hLu : lookupTileState stEnv v with
    | none => rw [hLu] at h1; cases h1.2
    | some st =>
      rw [hLu] at h1
      have h1 := And.intro h1.1 (except_bind_pure_ok h1.2)
      have hVMatch := hInv v st hLu
      unfold lookupDagConcatInputs at hF hT
      cases hFLu : lookupDagVal fEnv v with
      | none => simp [hFLu] at hF
      | some fPair =>
        cases hTLu : lookupDagVal tEnv v with
        | none => simp [hTLu] at hT
        | some tPair =>
          rcases fPair with ⟨fd', ft'⟩; rcases tPair with ⟨td', tt'⟩
          simp only [hFLu, hTLu] at hF hT
          cases hFRest : lookupDagConcatInputs fEnv fOutH fOutW vs fds with
          | none => simp [hFRest] at hF
          | some fTsRest =>
            cases hTRest : lookupDagConcatInputs tEnv tOutH tOutW vs tds with
            | none => simp [hTRest] at hT
            | some tTsRest =>
              simp only [hFRest, hTRest] at hF hT
              obtain ⟨hFCond, hFSome⟩ := option_dite_some hF
              obtain ⟨hTCond, hTSome⟩ := option_dite_some hT
              cases hFSome; cases hTSome
              rcases hFCond with ⟨rfl, hfdH, hfdW⟩
              rcases hTCond with ⟨rfl, htdH, htdW⟩
              cases refSt with
              | constAnchor => exact absurd rfl hNe
              | spatial ry rx =>
                cases st with
                | spatial sy sx =>
                  have h2 := except_ite_throw_ok h1.2
                  have h3 := except_ite_throw_ok h2.2
                  have hCompatY : axisCompat ry sy = true := by
                    have := h2.1; cases hy : axisCompat ry sy <;> cases hx : axisCompat rx sx <;> simp_all
                  have hCompatX : axisCompat rx sx = true := by
                    have := h2.1; cases hy : axisCompat ry sy <;> cases hx : axisCompat rx sx <;> simp_all
                  rcases hSp ry rx rfl with ⟨hryI, hrxI, hryF, hrxF, hryT, hrxT⟩
                  rcases intersectAxis_inv hryI hVMatch.1 hCompatY with ⟨hiyI, hiyF, hiyT, hiyO, hiyMem⟩
                  rcases intersectAxis_inv hrxI hVMatch.2.1 hCompatX with ⟨hixI, hixF, hixT, hixO, hixMem⟩
                  have hRec := validateConcatInputsAux_sound hInv h3.2 hFRest hTRest
                    (fun _ _ heq => by cases heq; exact ⟨hiyI, hixI, hiyF.trans hryF, hixF.trans hrxF, hiyT.trans hryT, hixT.trans hrxT⟩)
                    (fun heq => by cases heq) (by intro heq; cases heq)
                  rcases hRec with ⟨oy, ox, houtEq, hoyI, hoxI, hoyF, hoxF, hoyT, hoxT, hMono, hRecPix⟩ | ⟨houtEq, _⟩
                  · rcases hMono _ _ rfl with ⟨hoyO, hoxO, hoySub, hoxSub⟩
                    have hOrigYEq : oy.origin = sy.origin := by
                      unfold axisCompat at hCompatY; simp only [Bool.and_eq_true, beq_iff_eq] at hCompatY; omega
                    have hOrigXEq : ox.origin = sx.origin := by
                      unfold axisCompat at hCompatX; simp only [Bool.and_eq_true, beq_iff_eq] at hCompatX; omega
                    refine Or.inl ⟨oy, ox, houtEq, hoyI, hoxI, hoyF, hoxF, hoyT, hoxT, ?_, ?_⟩
                    · intro ry' rx' heq; cases heq
                      refine ⟨hoyO.trans hiyO, hoxO.trans hixO, fun y h1y h2y => ?_, fun x h1x h2x => ?_⟩
                      · have ⟨a, b⟩ := hoySub y h1y h2y
                        exact ⟨(hiyMem y a b).1, (hiyMem y a b).2.1⟩
                      · have ⟨a, b⟩ := hoxSub x h1x h2x
                        exact ⟨(hixMem x a b).1, (hixMem x a b).2.1⟩
                    · intro ch y x hyLo hyHi hxLo hxHi hyF hxF hyT hxT
                      unfold evalConcatPixel
                      by_cases hch : ch < td'.c
                      · have hchF : ch < fd'.c := by omega
                        have h1c : ch < td'.c ∧ td'.h = tOutH ∧ td'.w = tOutW := ⟨hch, htdH, htdW⟩
                        have h2c : ch < fd'.c ∧ fd'.h = fOutH ∧ fd'.w = fOutW := ⟨hchF, hfdH, hfdW⟩
                        rw [dite_pos' h1c, dite_pos' h2c]
                        have ⟨ay, by_⟩ := hoySub y hyLo hyHi
                        have ⟨ax, bx⟩ := hoxSub x hxLo hxHi
                        have hsy := hiyMem y ay by_
                        have hsx := hixMem x ax bx
                        have hPix := (hVMatch.2.2 fd' ft' td' tt' hFLu hTLu).2.2.2.2.2 ch y x hchF hch
                          hsy.2.2.1 hsy.2.2.2 hsx.2.2.1 hsx.2.2.2 (hfdH.symm ▸ hyF) (hfdW.symm ▸ hxF)
                          (hOrigYEq ▸ htdH.symm ▸ hyT) (hOrigXEq ▸ htdW.symm ▸ hxT)
                        simpa only [hOrigYEq, hOrigXEq] using hPix
                      · have hchF : ¬(ch < fd'.c) := by omega
                        have h1c : ¬(ch < td'.c ∧ td'.h = tOutH ∧ td'.w = tOutW) := fun h => hch h.1
                        have h2c : ¬(ch < fd'.c ∧ fd'.h = fOutH ∧ fd'.w = fOutW) := fun h => hchF h.1
                        rw [dite_neg' h1c, dite_neg' h2c, hCEq]
                        exact hRecPix (ch - td'.c) y x hyLo hyHi hxLo hxHi hyF hxF hyT hxT
                  · obtain ⟨_, _, hContra⟩ := (validateConcatInputsAux_role h3.2).1 _ _ rfl
                    rw [houtEq] at hContra; cases hContra
                | broadcast1x1 => cases h1.2
                | constAnchor => cases h1.2
              | broadcast1x1 =>
                cases st with
                | broadcast1x1 =>
                  have h2 := except_ite_throw_ok h1.2
                  have hRec := validateConcatInputsAux_sound hInv h2.2 hFRest hTRest
                    (fun _ _ heq => by cases heq) hBc (by intro heq; cases heq)
                  rcases hRec with ⟨_, _, houtEq, _⟩ | ⟨houtEq, h1', h2', h3', h4', hRecPix⟩
                  · have hContra := (validateConcatInputsAux_role h2.2).2 rfl
                    rw [houtEq] at hContra; cases hContra
                  · refine Or.inr ⟨houtEq, h1', h2', h3', h4', fun ch hyF hxF hyT hxT => ?_⟩
                    unfold evalConcatPixel
                    by_cases hch : ch < td'.c
                    · have hchF : ch < fd'.c := by omega
                      have h1c : ch < td'.c ∧ td'.h = tOutH ∧ td'.w = tOutW := ⟨hch, htdH, htdW⟩
                      have h2c : ch < fd'.c ∧ fd'.h = fOutH ∧ fd'.w = fOutW := ⟨hchF, hfdH, hfdW⟩
                      rw [dite_pos' h1c, dite_pos' h2c]
                      exact (hVMatch fd' ft' td' tt' hFLu hTLu).2.2.2.2.2 ch hchF hch _ _ _ _
                    · have hchF : ¬(ch < fd'.c) := by omega
                      have h1c : ¬(ch < td'.c ∧ td'.h = tOutH ∧ td'.w = tOutW) := fun h => hch h.1
                      have h2c : ¬(ch < fd'.c ∧ fd'.h = fOutH ∧ fd'.w = fOutW) := fun h => hchF h.1
                      rw [dite_neg' h1c, dite_neg' h2c, hCEq]
                      exact hRecPix (ch - td'.c) hyF hxF hyT hxT
                | spatial _ _ => cases h1.2
                | constAnchor => cases h1.2
  | _, _, [], _ :: _, _, _, _, hVal, _, _, _, _, _ => by cases hVal
  | _, _, [], [], _ :: _, _, _, hVal, _, _, _, _, _ => by cases hVal
  | _, _, _ :: _, [], _, _, _, hVal, _, _, _, _, _ => by cases hVal
  | _, _, _ :: _, _ :: _, [], _, _, hVal, _, _, _, _, _ => by cases hVal

theorem validateConcatInputs_sound
    {stEnv : List (ValueId × TileValState)} {fEnv tEnv : DagEnv}
    {fOutH fOutW tOutH tOutW : Nat}
    {inIds : List ValueId} {fInDs tInDs : List TensorDims} {outSt : TileValState}
    {fTs tTs : List (Σ d : TensorDims, Tensor UInt16 d)}
    (hInv : TileEnvMatches stEnv fEnv tEnv)
    (hVal : validateConcatInputs stEnv inIds fInDs tInDs = .ok outSt)
    (hF : lookupDagConcatInputs fEnv fOutH fOutW inIds fInDs = some fTs)
    (hT : lookupDagConcatInputs tEnv tOutH tOutW inIds tInDs = some tTs) :
    (∃ ySt xSt, outSt = .spatial ySt xSt ∧
      AxisStateInv ySt ∧ AxisStateInv xSt ∧
      ySt.fullDim = fOutH ∧ xSt.fullDim = fOutW ∧
      ySt.tileDim = tOutH ∧ xSt.tileDim = tOutW ∧
      ∀ (ch y x : Nat) (_hyLo : ySt.validLo ≤ y) (_hyHi : y < ySt.validHi)
        (_hxLo : xSt.validLo ≤ x) (_hxHi : x < xSt.validHi)
        (hyF : y < fOutH) (hxF : x < fOutW)
        (hyT : y - ySt.origin < tOutH) (hxT : x - xSt.origin < tOutW),
        evalConcatPixel tOutH tOutW tTs ch ⟨y - ySt.origin, hyT⟩ ⟨x - xSt.origin, hxT⟩ =
        evalConcatPixel fOutH fOutW fTs ch ⟨y, hyF⟩ ⟨x, hxF⟩) ∨
    (outSt = .broadcast1x1 ∧
      fOutH = 1 ∧ fOutW = 1 ∧ tOutH = 1 ∧ tOutW = 1 ∧
      ∀ (ch : Nat) (hyF : 0 < fOutH) (hxF : 0 < fOutW) (hyT : 0 < tOutH) (hxT : 0 < tOutW),
        evalConcatPixel tOutH tOutW tTs ch ⟨0, hyT⟩ ⟨0, hxT⟩ =
        evalConcatPixel fOutH fOutW fTs ch ⟨0, hyF⟩ ⟨0, hxF⟩) := by
  cases inIds with
  | nil => unfold validateConcatInputs at hVal; cases fInDs <;> cases tInDs <;> cases hVal
  | cons v vs =>
    cases fInDs with
    | nil => unfold validateConcatInputs at hVal; cases hVal
    | cons fd fds =>
      cases tInDs with
      | nil => unfold validateConcatInputs at hVal; cases hVal
      | cons td tds =>
        unfold validateConcatInputs at hVal
        have h1 := except_ite_throw_ok hVal
        have hCEq : fd.c = td.c := by have := h1.1; simp only [bne_eq_false_iff_eq] at this; exact this
        cases hLu : lookupTileState stEnv v with
        | none => rw [hLu] at h1; cases h1.2
        | some st =>
          rw [hLu] at h1; have h1 := And.intro h1.1 (except_bind_pure_ok h1.2)
          have hVMatch := hInv v st hLu
          unfold lookupDagConcatInputs at hF hT
          cases hFLu : lookupDagVal fEnv v with
          | none => simp [hFLu] at hF
          | some fPair =>
            cases hTLu : lookupDagVal tEnv v with
            | none => simp [hTLu] at hT
            | some tPair =>
              rcases fPair with ⟨fd', ft'⟩; rcases tPair with ⟨td', tt'⟩
              simp only [hFLu, hTLu] at hF hT
              cases hFRest : lookupDagConcatInputs fEnv fOutH fOutW vs fds with
              | none => simp [hFRest] at hF
              | some fTsRest =>
                cases hTRest : lookupDagConcatInputs tEnv tOutH tOutW vs tds with
                | none => simp [hTRest] at hT
                | some tTsRest =>
                  simp only [hFRest, hTRest] at hF hT
                  obtain ⟨hFCond, hFSome⟩ := option_dite_some hF
                  obtain ⟨hTCond, hTSome⟩ := option_dite_some hT
                  cases hFSome; cases hTSome
                  rcases hFCond with ⟨rfl, hfdH, hfdW⟩
                  rcases hTCond with ⟨rfl, htdH, htdW⟩
                  cases st with
                  | constAnchor => cases h1.2
                  | spatial sy sx =>
                    have h2 := except_ite_throw_ok h1.2
                    rcases hVMatch.2.2 fd' ft' td' tt' hFLu hTLu with ⟨_, hfH, hfW, htH, htW, hPix0⟩
                    have hAux := validateConcatInputsAux_sound hInv h2.2 hFRest hTRest
                      (fun _ _ heq => by cases heq; exact ⟨hVMatch.1, hVMatch.2.1, hfH.symm.trans hfdH, hfW.symm.trans hfdW, htH.symm.trans htdH, htW.symm.trans htdW⟩)
                      (fun heq => by cases heq) (by intro heq; cases heq)
                    rcases hAux with ⟨oy, ox, houtEq, hoyI, hoxI, hoyF, hoxF, hoyT, hoxT, hMono, hRecPix⟩ | ⟨houtEq, _⟩
                    · rcases hMono _ _ rfl with ⟨hoyO, hoxO, hoySub, hoxSub⟩
                      refine Or.inl ⟨oy, ox, houtEq, hoyI, hoxI, hoyF, hoxF, hoyT, hoxT, fun ch y x hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_⟩
                      unfold evalConcatPixel
                      by_cases hch : ch < td'.c
                      · have hchF : ch < fd'.c := by omega
                        have h1c : ch < td'.c ∧ td'.h = tOutH ∧ td'.w = tOutW := ⟨hch, htdH, htdW⟩
                        have h2c : ch < fd'.c ∧ fd'.h = fOutH ∧ fd'.w = fOutW := ⟨hchF, hfdH, hfdW⟩
                        rw [dite_pos' h1c, dite_pos' h2c]
                        have ⟨ay, by_⟩ := hoySub y hyLo hyHi
                        have ⟨ax, bx⟩ := hoxSub x hxLo hxHi
                        have hP := hPix0 ch y x hchF hch ay by_ ax bx (hfdH.symm ▸ hyF) (hfdW.symm ▸ hxF)
                          (hoyO ▸ htdH.symm ▸ hyT) (hoxO ▸ htdW.symm ▸ hxT)
                        simpa only [hoyO, hoxO] using hP
                      · have hchF : ¬(ch < fd'.c) := by omega
                        have h1c : ¬(ch < td'.c ∧ td'.h = tOutH ∧ td'.w = tOutW) := fun h => hch h.1
                        have h2c : ¬(ch < fd'.c ∧ fd'.h = fOutH ∧ fd'.w = fOutW) := fun h => hchF h.1
                        rw [dite_neg' h1c, dite_neg' h2c, hCEq]
                        exact hRecPix (ch - td'.c) y x hyLo hyHi hxLo hxHi hyF hxF hyT hxT
                    · obtain ⟨_, _, hContra⟩ := (validateConcatInputsAux_role h2.2).1 _ _ rfl
                      rw [houtEq] at hContra; cases hContra
                  | broadcast1x1 =>
                    have h2 := except_ite_throw_ok h1.2
                    rcases hVMatch fd' ft' td' tt' hFLu hTLu with ⟨_, hfH, hfW, htH, htW, hPix0⟩
                    have hAux := validateConcatInputsAux_sound hInv h2.2 hFRest hTRest
                      (fun _ _ heq => by cases heq)
                      (fun _ => ⟨hfdH.symm.trans hfH, hfdW.symm.trans hfW, htdH.symm.trans htH, htdW.symm.trans htW⟩)
                      (by intro heq; cases heq)
                    rcases hAux with ⟨_, _, houtEq, _⟩ | ⟨houtEq, h1', h2', h3', h4', hRecPix⟩
                    · have hContra := (validateConcatInputsAux_role h2.2).2 rfl
                      rw [houtEq] at hContra; cases hContra
                    · refine Or.inr ⟨houtEq, h1', h2', h3', h4', fun ch hyF hxF hyT hxT => ?_⟩
                      unfold evalConcatPixel
                      by_cases hch : ch < td'.c
                      · have hchF : ch < fd'.c := by omega
                        have h1c : ch < td'.c ∧ td'.h = tOutH ∧ td'.w = tOutW := ⟨hch, htdH, htdW⟩
                        have h2c : ch < fd'.c ∧ fd'.h = fOutH ∧ fd'.w = fOutW := ⟨hchF, hfdH, hfdW⟩
                        rw [dite_pos' h1c, dite_pos' h2c]
                        exact hPix0 ch hchF hch _ _ _ _
                      · have hchF : ¬(ch < fd'.c) := by omega
                        have h1c : ¬(ch < td'.c ∧ td'.h = tOutH ∧ td'.w = tOutW) := fun h => hch h.1
                        have h2c : ¬(ch < fd'.c ∧ fd'.h = fOutH ∧ fd'.w = fOutW) := fun h => hchF h.1
                        rw [dite_neg' h1c, dite_neg' h2c, hCEq]
                        exact hRecPix (ch - td'.c) hyF hxF hyT hxT

theorem evalNeConvQuantTensor_window_eq
    {inDT outDT inDF outDF : TensorDims} {kh kw ptT plT ptF plF : Nat}
    {qWeights : QuantConvWeights} {bias? : Option (Array UInt16)} {act : ConvActDesc}
    {tT : Tensor UInt16 inDT} {tF : Tensor UInt16 inDF}
    {outT : Tensor UInt16 outDT} {outF : Tensor UInt16 outDF}
    (hCin : inDF.c = inDT.c)
    (hEvT : evalNeConvQuantTensor inDT outDT kh kw ptT plT qWeights bias? act tT = some outT)
    (hEvF : evalNeConvQuantTensor inDF outDF kh kw ptF plF qWeights bias? act tF = some outF)
    {oc : Nat} (hocT : oc < outDT.c) (hocF : oc < outDF.c)
    {oyT oxT oyF oxF : Nat}
    (hoyT : oyT < outDT.h) (hoxT : oxT < outDT.w)
    (hoyF : oyF < outDF.h) (hoxF : oxF < outDF.w)
    (hY : ∀ ky < kh,
      let iyT : Int := ((oyT + ky : Nat) : Int) - (ptT : Int)
      let iyF : Int := ((oyF + ky : Nat) : Int) - (ptF : Int)
      ((0 ≤ iyT ∧ iyT < (inDT.h : Int)) ↔ (0 ≤ iyF ∧ iyF < (inDF.h : Int))))
    (hX : ∀ kx < kw,
      let ixT : Int := ((oxT + kx : Nat) : Int) - (plT : Int)
      let ixF : Int := ((oxF + kx : Nat) : Int) - (plF : Int)
      ((0 ≤ ixT ∧ ixT < (inDT.w : Int)) ↔ (0 ≤ ixF ∧ ixF < (inDF.w : Int))))
    (hRead : ∀ (ci : Nat) (hciT : ci < inDT.c) (hciF : ci < inDF.c)
      (ky : Nat) (_hky : ky < kh) (kx : Nat) (_hkx : kx < kw),
      let iyT : Int := ((oyT + ky : Nat) : Int) - (ptT : Int)
      let iyF : Int := ((oyF + ky : Nat) : Int) - (ptF : Int)
      let ixT : Int := ((oxT + kx : Nat) : Int) - (plT : Int)
      let ixF : Int := ((oxF + kx : Nat) : Int) - (plF : Int)
      (h1 : 0 ≤ iyT ∧ iyT < (inDT.h : Int)) → (h2 : 0 ≤ ixT ∧ ixT < (inDT.w : Int)) →
      (h3 : 0 ≤ iyF ∧ iyF < (inDF.h : Int)) → (h4 : 0 ≤ ixF ∧ ixF < (inDF.w : Int)) →
      tT ⟨ci, hciT⟩ ⟨iyT.toNat, by omega⟩ ⟨ixT.toNat, by omega⟩ =
      tF ⟨ci, hciF⟩ ⟨iyF.toNat, by omega⟩ ⟨ixF.toNat, by omega⟩) :
    outT ⟨oc, hocT⟩ ⟨oyT, hoyT⟩ ⟨oxT, hoxT⟩ = outF ⟨oc, hocF⟩ ⟨oyF, hoyF⟩ ⟨oxF, hoxF⟩ := by
  cases inDT with | mk cinT hinT winT =>
  cases inDF with | mk cinF hinF winF =>
  dsimp only at hCin hEvT hEvF hY hX hRead
  subst hCin
  unfold evalNeConvQuantTensor at hEvT hEvF
  cases qWeights with
  | pal wWidth palette codes =>
    simp only [Option.some.injEq] at hEvT hEvF
    subst hEvT; subst hEvF; dsimp only
    apply congrArg act.eval
    exact evalNeConvPixel_window_eq
      (fun ky hky => by simpa [Nat.mul_one] using hY ky hky)
      (fun kx hkx => by simpa [Nat.mul_one] using hX kx hkx)
      (fun ci hci ky hky kx hkx hy1 hy2 hx1 hx2 => by
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_one] at hy1 hy2 hx1 hx2 ⊢
        have hyF := (hY ky hky).mp ⟨hy1, hy2⟩
        have hxF := (hX kx hkx).mp ⟨hx1, hx2⟩
        have hcT : ci < cinF ∧ (((oyT + ky : Nat) : Int) - (ptT : Int)).toNat < hinT ∧
            (((oxT + kx : Nat) : Int) - (plT : Int)).toNat < winT := ⟨hci, by omega, by omega⟩
        have hcF : ci < cinF ∧ (((oyF + ky : Nat) : Int) - (ptF : Int)).toNat < hinF ∧
            (((oxF + kx : Nat) : Int) - (plF : Int)).toNat < winF := ⟨hci, by omega, by omega⟩
        rw [dite_pos' hcT, dite_pos' hcF]
        exact hRead ci hci hci ky hky kx hkx ⟨hy1, hy2⟩ ⟨hx1, hx2⟩ hyF hxF)
  | int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift? =>
    have hInBnd : ∀ ky < kh, ∀ kx < kw,
        (0 ≤ ((oyT + ky : Nat) : Int) - (ptT : Int) ∧ ((oyT + ky : Nat) : Int) - (ptT : Int) < (hinT : Int) ∧
         0 ≤ ((oxT + kx : Nat) : Int) - (plT : Int) ∧ ((oxT + kx : Nat) : Int) - (plT : Int) < (winT : Int)) ↔
        (0 ≤ ((oyF + ky : Nat) : Int) - (ptF : Int) ∧ ((oyF + ky : Nat) : Int) - (ptF : Int) < (hinF : Int) ∧
         0 ≤ ((oxF + kx : Nat) : Int) - (plF : Int) ∧ ((oxF + kx : Nat) : Int) - (plF : Int) < (winF : Int)) :=
      fun ky hky kx hkx => by
        have hy := hY ky hky; have hx := hX kx hkx
        exact ⟨fun ⟨a, b, c, d⟩ => ⟨(hy.mp ⟨a, b⟩).1, (hy.mp ⟨a, b⟩).2, (hx.mp ⟨c, d⟩).1, (hx.mp ⟨c, d⟩).2⟩,
               fun ⟨a, b, c, d⟩ => ⟨(hy.mpr ⟨a, b⟩).1, (hy.mpr ⟨a, b⟩).2, (hx.mpr ⟨c, d⟩).1, (hx.mpr ⟨c, d⟩).2⟩⟩
    cases bias? with
    | none =>
      simp only [Option.some.injEq] at hEvT hEvF
      subst hEvT; subst hEvF; dsimp only
      apply congrArg act.eval
      exact evalNeConvQuantIntPixel_congr (fun _ => rfl) rfl hInBnd
        (fun ci hci ky hky kx hkx h1 h2 => by
          have hcT : ci < cinF ∧ (((oyT + ky : Nat) : Int) - (ptT : Int)).toNat < hinT ∧
              (((oxT + kx : Nat) : Int) - (plT : Int)).toNat < winT := ⟨hci, by omega, by omega⟩
          have hcF : ci < cinF ∧ (((oyF + ky : Nat) : Int) - (ptF : Int)).toNat < hinF ∧
              (((oxF + kx : Nat) : Int) - (plF : Int)).toNat < winF := ⟨hci, by omega, by omega⟩
          rw [dite_pos' hcT, dite_pos' hcF,
              hRead ci hci hci ky hky kx hkx ⟨h1.1, h1.2.1⟩ ⟨h1.2.2.1, h1.2.2.2⟩ ⟨h2.1, h2.2.1⟩ ⟨h2.2.2.1, h2.2.2.2⟩])
    | some b =>
      dsimp only at hEvT hEvF
      cases hFold : foldQuantBiasesExact storedScales scalePexp b forcedBiasShift? with
      | error _ => rw [hFold] at hEvT; cases hEvT
      | ok bf =>
        rcases bf with ⟨bShift, folded⟩
        rw [hFold] at hEvT hEvF
        simp only [Option.some.injEq] at hEvT hEvF
        subst hEvT; subst hEvF; dsimp only
        apply congrArg act.eval
        exact evalNeConvQuantIntPixel_congr (fun _ => rfl) rfl hInBnd
          (fun ci hci ky hky kx hkx h1 h2 => by
            have hcT : ci < cinF ∧ (((oyT + ky : Nat) : Int) - (ptT : Int)).toNat < hinT ∧
                (((oxT + kx : Nat) : Int) - (plT : Int)).toNat < winT := ⟨hci, by omega, by omega⟩
            have hcF : ci < cinF ∧ (((oyF + ky : Nat) : Int) - (ptF : Int)).toNat < hinF ∧
                (((oxF + kx : Nat) : Int) - (plF : Int)).toNat < winF := ⟨hci, by omega, by omega⟩
            rw [dite_pos' hcT, dite_pos' hcF,
                hRead ci hci hci ky hky kx hkx ⟨h1.1, h1.2.1⟩ ⟨h1.2.2.1, h1.2.2.2⟩ ⟨h2.1, h2.2.1⟩ ⟨h2.2.2.1, h2.2.2.2⟩])


end Vane.Proofs
