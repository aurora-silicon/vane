module

public import Vane.Spec.FrozenVerifyTile
import Vane.Proofs.CoreIR
import Vane.Proofs.ProofHelpers
import Vane.Proofs.BackendDag
import Vane.Proofs.BackendStripDag
import Vane.Proofs.BackendWStripDag
import Vane.Proofs.MachineFootprint.Refinement
import Vane.Proofs.CoreToHwx

public section

/-!
# Formal End-to-End 2D Spatial Tiling Concurrent Soundness Proof (`Vane.Proofs.VerifyTile`)

Proves end-to-end bit-exact soundness of `Vane.VerifyTile.validateSpatialTiledProgram` and the
sealed `VerifiedTiled` wrapper against:
1. Pure mathematical multi-output DAG semantics (`Vane.Spec.multiDagAneSem`),
2. Formal 2D spatially tiled concurrent HWX execution semantics (`runTiledConcurrent`, matching
   `internal/ane/tiled.go`'s zero-padded tile input extraction, per-tile `runProgramConcurrent`
   execution over ALL valid concurrent hardware traces permitted by `verifyHwxTasksWithFootprints`,
   and output cropping/stitching across all logical outputs `oi` at `packedOutOffset`), and
3. CoreIR end-to-end semantics (`evalCoreFp16Outputs`) via `lowerCoreToAne`.

Key theorems:
- `validateOutputPartition_sound`: exact completeness (every pixel `(y, x)` covered) and
  uniqueness (pairwise disjointness) of validated 2D output tile partitions.
- `validateTileNodes_sound`: 2D spatial locality & receptive-field translation equivariance of
  `evalDagNodes` across all tileable ops (`unary`, `binary`, `neConv` incl. phase-conv & zero-weight
  `constGen`, `neConvQuant`, `pePool`, `nePool`, `cSlice`, `cConcat`, `neChannelReduce`, `constAnchor`).
- `validateSpatialTiledProgram_e2e_concurrent_sound` & `verifyTiled_e2e_concurrent_sound`:
  unbroken end-to-end AneIR → 2D spatial tiling → concurrent HWX execution soundness.
- `compileVerifiedSpatialTiledAneProgram_sound`: direct soundness for `compileVerifiedSpatialTiledAneProgram`.
- `e2e_core_to_tiled_concurrent_sound`: unbroken end-to-end CoreIR → `lowerCoreToAne` →
  validated 2D spatial tiling → concurrent HWX execution soundness.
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
open Vane.Backend.LayoutSelect
open Vane.Backend.ValidateCoreToAne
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

private theorem ite_pos' {p : Prop} [Decidable p] {α : Type} {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

private theorem ite_neg' {p : Prop} [Decidable p] {α : Type} {a b : α} (h : ¬p) :
    (if p then a else b) = b := by simp [h]

private theorem dite_pos' {p : Prop} [Decidable p] {α : Type} {a : p → α} {b : ¬p → α} (h : p) :
    (if hp : p then a hp else b hp) = a h := by simp [h]

private theorem dite_neg' {p : Prop} [Decidable p] {α : Type} {a : p → α} {b : ¬p → α} (h : ¬p) :
    (if hp : p then a hp else b hp) = b h := by simp [h]

-- ============================================================================
-- 1. Tile Input Tensor Helper (Execution Semantics live in `Vane.Spec.FrozenVerifyTile`)
-- ============================================================================

/-- Extract a tile input tensor `(fullD.c, tileInH, tileInW)` at origin `(inY0, inX0)` from
    `fullIn`, zero-padding any coordinate outside `[0, fullD.h) × [0, fullD.w)` (matching
    `internal/ane/tiled.go` `ExtractTileInput` with `border_mode = "zero"`). -/
private def extractTileInputTensor (fullD : TensorDims) (fullIn : Tensor UInt16 fullD)
    (inY0 inX0 tileInH tileInW : Nat) :
    Tensor UInt16 { c := fullD.c, h := tileInH, w := tileInW } :=
  fun ch ty tx =>
    if h : inY0 + ty.val < fullD.h ∧ inX0 + tx.val < fullD.w then
      fullIn ch ⟨inY0 + ty.val, h.1⟩ ⟨inX0 + tx.val, h.2⟩
    else
      0x0000

-- ============================================================================
-- 2. Surface Indexing & Extraction / Scatter Lemmas
-- ============================================================================

private theorem surfSpan_even (d : TensorDims) : surfSpan d % 2 = 0 := by
  have h1 : surfRow d % 2 = 0 := by
    unfold surfRow alignUp
    split
    · omega
    · dsimp only; split <;> omega
  unfold surfSpan surfPlane
  rw [Nat.mul_mod, Nat.mul_mod d.h, h1, Nat.mul_zero, Nat.zero_mod, Nat.mul_zero, Nat.zero_mod]

private theorem elem_surfaceOf_tile (d : TensorDims) (t : Tensor UInt16 d)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    elem d (surfaceOf d t) ch r col = some (t ch r col) := by
  have h := surfaceOf_getD_inputPort d t ch r col
  unfold elem
  simpa only [MemPort.offset, Nat.zero_add, surfOffset, Nat.add_assoc] using h

private theorem extractTileInputSurface_of_surfaceOf
    (fullD : TensorDims) (fullIn : Tensor UInt16 fullD) (inY0 inX0 tileInH tileInW : Nat) :
    extractTileInputSurface fullD (surfaceOf fullD fullIn) inY0 inX0 tileInH tileInW =
      surfaceOf { c := fullD.c, h := tileInH, w := tileInW }
        (extractTileInputTensor fullD fullIn inY0 inX0 tileInH tileInW) := by
  unfold extractTileInputSurface extractTileInputTensor
  apply congrArg (surfaceOf _)
  funext ch ty tx
  by_cases h : inY0 + ty.val < fullD.h ∧ inX0 + tx.val < fullD.w
  · simp only [h, elem_surfaceOf_tile, Option.getD_some]
  · simp only [h, ↓reduceDIte]

private theorem fullPort_coordOf_surfOffset (d : TensorDims)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    let fullPort : MemPort := {
      layout := .chw, base := 0, chanStride := surfPlane d, rowStride := surfRow d
    }
    fullPort.coordOf d.c d.h d.w (surfOffset d ch.val r.val col.val) = some (ch.val, r.val, col.val) := by
  intro fullPort
  have hcol : 2 * col.val < surfRow d :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left col.isLt Nat.two_pos) (alignUp64_ge _)
  have hrow : r.val * surfRow d + 2 * col.val < surfPlane d :=
    mul_add_lt_mul r.isLt hcol
  unfold MemPort.coordOf
  dsimp only [fullPort]
  have hNotLt : ¬(surfOffset d ch.val r.val col.val < 0) := Nat.not_lt_zero _
  simp only [hNotLt, ↓reduceIte, Nat.sub_zero]
  have hEq : surfOffset d ch.val r.val col.val =
      ch.val * surfPlane d + (r.val * surfRow d + 2 * col.val) := by
    simp only [surfOffset, Nat.add_assoc]
  rw [hEq]
  have hdm1 := div_mod_linear (a := ch.val) hrow
  rw [hdm1.1, hdm1.2]
  have hdm2 := div_mod_linear (a := r.val) hcol
  rw [hdm2.1, hdm2.2]
  have hMod2 : (2 * col.val) % 2 = 0 := by omega
  have hDiv2 : (2 * col.val) / 2 = col.val := by omega
  simp only [ch.isLt, r.isLt, hMod2, hDiv2, col.isLt, and_self, ↓reduceIte]

private theorem elem_scatterTileOutput_inside
    (fullOutD tileOutD : TensorDims) (tileByteOff : Nat)
    (t : TilePlacement) (yTile acc : Machine.Surface UInt16)
    (ch : Fin fullOutD.c) (r : Fin fullOutD.h) (col : Fin fullOutD.w)
    (hCh : ch.val < tileOutD.c)
    (hIn : t.outY0 ≤ r.val ∧ r.val < t.outY0 + t.outH ∧ t.outX0 ≤ col.val ∧ col.val < t.outX0 + t.outW)
    (hCropY : t.cropY + (r.val - t.outY0) < tileOutD.h)
    (hCropX : t.cropX + (col.val - t.outX0) < tileOutD.w) :
    elem fullOutD (scatterTileOutput fullOutD tileOutD tileByteOff t yTile acc) ch r col =
      elemAt tileOutD tileByteOff yTile ⟨ch.val, hCh⟩
        ⟨t.cropY + (r.val - t.outY0), hCropY⟩ ⟨t.cropX + (col.val - t.outX0), hCropX⟩ := by
  have hOffLt : surfOffset fullOutD ch.val r.val col.val < surfSpan fullOutD :=
    surfOffset_lt_surfSpan ch.isLt r.isLt col.isLt
  have hOffEv : surfOffset fullOutD ch.val r.val col.val % 2 = 0 :=
    surfOffset_even fullOutD ch.val r.val col.val
  have hSpEv : surfSpan fullOutD % 2 = 0 := surfSpan_even fullOutD
  have hDivLt : surfOffset fullOutD ch.val r.val col.val / 2 < surfSpan fullOutD / 2 := by omega
  have hTwoMul : 2 * (surfOffset fullOutD ch.val r.val col.val / 2) =
      surfOffset fullOutD ch.val r.val col.val := by omega
  have hOfFnGetD : ∀ (n k : Nat) (hk : k < n) (f : Fin n → Option UInt16),
      (Array.ofFn f).getD k none = f ⟨k, hk⟩ := fun n k hk f => by
    unfold Array.getD
    rw [dite_pos' (by simpa [Array.size_ofFn] using hk)]
    exact Array.getElem_ofFn (by simpa [Array.size_ofFn] using hk)
  unfold elem scatterTileOutput
  rw [hOfFnGetD (surfSpan fullOutD / 2) (surfOffset fullOutD ch.val r.val col.val / 2) hDivLt]
  dsimp only
  rw [hTwoMul, fullPort_coordOf_surfOffset fullOutD ch r col]
  dsimp only
  rw [ite_pos' hIn]
  have hT : ch.val < tileOutD.c ∧ t.cropY + (r.val - t.outY0) < tileOutD.h ∧ t.cropX + (col.val - t.outX0) < tileOutD.w :=
    ⟨hCh, hCropY, hCropX⟩
  rw [dite_pos' hT]

private theorem elem_scatterTileOutput_outside
    (fullOutD tileOutD : TensorDims) (tileByteOff : Nat)
    (t : TilePlacement) (yTile acc : Machine.Surface UInt16)
    (ch : Fin fullOutD.c) (r : Fin fullOutD.h) (col : Fin fullOutD.w)
    (hOut : ¬(t.outY0 ≤ r.val ∧ r.val < t.outY0 + t.outH ∧ t.outX0 ≤ col.val ∧ col.val < t.outX0 + t.outW)) :
    elem fullOutD (scatterTileOutput fullOutD tileOutD tileByteOff t yTile acc) ch r col =
      elem fullOutD acc ch r col := by
  have hOffLt : surfOffset fullOutD ch.val r.val col.val < surfSpan fullOutD :=
    surfOffset_lt_surfSpan ch.isLt r.isLt col.isLt
  have hOffEv : surfOffset fullOutD ch.val r.val col.val % 2 = 0 :=
    surfOffset_even fullOutD ch.val r.val col.val
  have hSpEv : surfSpan fullOutD % 2 = 0 := surfSpan_even fullOutD
  have hDivLt : surfOffset fullOutD ch.val r.val col.val / 2 < surfSpan fullOutD / 2 := by omega
  have hTwoMul : 2 * (surfOffset fullOutD ch.val r.val col.val / 2) =
      surfOffset fullOutD ch.val r.val col.val := by omega
  have hOfFnGetD : ∀ (n k : Nat) (hk : k < n) (f : Fin n → Option UInt16),
      (Array.ofFn f).getD k none = f ⟨k, hk⟩ := fun n k hk f => by
    unfold Array.getD
    rw [dite_pos' (by simpa [Array.size_ofFn] using hk)]
    exact Array.getElem_ofFn (by simpa [Array.size_ofFn] using hk)
  unfold elem scatterTileOutput
  rw [hOfFnGetD (surfSpan fullOutD / 2) (surfOffset fullOutD ch.val r.val col.val / 2) hDivLt]
  dsimp only
  rw [hTwoMul, fullPort_coordOf_surfOffset fullOutD ch r col]
  dsimp only
  rw [ite_neg' hOut]

-- ============================================================================
-- 3. 2D Output Partition Completeness & Uniqueness Proof
-- ============================================================================

def rectContains (t : TilePlacement) (y x : Nat) : Bool :=
  decide (t.outY0 ≤ y ∧ y < t.outY0 + t.outH ∧ t.outX0 ≤ x ∧ x < t.outX0 + t.outW)

private def anyRectContains : List TilePlacement → Nat → Nat → Bool
  | [], _, _ => false
  | t :: rest, y, x => rectContains t y x || anyRectContains rest y x

private def sum1D : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sum1D n f + f n

private def sum2D (h w : Nat) (p : Nat → Nat → Bool) : Nat :=
  sum1D h fun y => sum1D w fun x => if p y x then 1 else 0

private theorem sum1D_le {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i ≤ g i) :
    sum1D n f ≤ sum1D n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold sum1D
    exact Nat.add_le_add (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h k (Nat.lt_succ_self k))

private theorem sum1D_add (n : Nat) (f g : Nat → Nat) :
    sum1D n (fun i => f i + g i) = sum1D n f + sum1D n g := by
  induction n with
  | zero => rfl
  | succ k ih => unfold sum1D; rw [ih]; dsimp only; omega

private theorem sum1D_const (n c : Nat) : sum1D n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sum1D]
  | succ k ih => unfold sum1D; rw [ih, Nat.succ_mul]

private theorem sum1D_eq_max_implies {n c : Nat} {f : Nat → Nat}
    (hle : ∀ i < n, f i ≤ c) (heq : sum1D n f = n * c) :
    ∀ i < n, f i = c := by
  induction n with
  | zero => intro i hi; cases hi
  | succ k ih =>
    unfold sum1D at heq
    rw [Nat.succ_mul] at heq
    have hleK : sum1D k f ≤ k * c := by
      rw [← sum1D_const k c]
      exact sum1D_le fun i hi => hle i (Nat.lt_succ_of_lt hi)
    have hfk : f k ≤ c := hle k (Nat.lt_succ_self k)
    have hEqK : sum1D k f = k * c := by omega
    have hEqLast : f k = c := by omega
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih (fun j hj => hle j (Nat.lt_succ_of_lt hj)) hEqK i hlt
    · exact hEqLast

private theorem sum1D_interval (n lo len c : Nat) (hBnd : lo + len ≤ n) :
    sum1D n (fun i => if lo ≤ i ∧ i < lo + len then c else 0) = len * c := by
  induction n generalizing len with
  | zero =>
    have : len = 0 := by omega
    subst this; simp [sum1D]
  | succ k ih =>
    unfold sum1D; dsimp only
    by_cases hlt : lo + len ≤ k
    · have hOut : ¬(lo ≤ k ∧ k < lo + len) := by omega
      rw [ite_neg' hOut, Nat.add_zero]
      exact ih len hlt
    · cases len with
      | zero =>
        have hZeroFn : (fun i => if lo ≤ i ∧ i < lo + 0 then c else 0) = (fun _ => 0) := by
          funext i; exact ite_neg' (by omega)
        have hOut : ¬(lo ≤ k ∧ k < lo + 0) := by omega
        rw [ite_neg' hOut, Nat.add_zero, hZeroFn, sum1D_const, Nat.mul_zero, Nat.zero_mul]
      | succ l =>
        have hIn : lo ≤ k ∧ k < lo + (l + 1) := by omega
        rw [ite_pos' hIn]
        have hCongr : sum1D k (fun i => if lo ≤ i ∧ i < lo + (l + 1) then c else 0) =
            sum1D k (fun i => if lo ≤ i ∧ i < lo + l then c else 0) := by
          have hStep : ∀ m ≤ k,
              sum1D m (fun i => if lo ≤ i ∧ i < lo + (l + 1) then c else 0) =
              sum1D m (fun i => if lo ≤ i ∧ i < lo + l then c else 0) := by
            intro m hm
            induction m with
            | zero => rfl
            | succ j ihj =>
              unfold sum1D
              rw [ihj (by omega)]
              have hiff : (lo ≤ j ∧ j < lo + (l + 1)) ↔ (lo ≤ j ∧ j < lo + l) := by omega
              simp only [hiff]
          exact hStep k (Nat.le_refl k)
        rw [hCongr, ih l (by omega), Nat.succ_mul]

private theorem sum2D_single_rect (h w : Nat) (t : TilePlacement)
    (hY : t.outY0 + t.outH ≤ h) (hX : t.outX0 + t.outW ≤ w) :
    sum2D h w (rectContains t) = t.outH * t.outW := by
  unfold sum2D
  have hInner : ∀ y,
      (sum1D w fun x => if rectContains t y x = true then 1 else 0) =
      (if t.outY0 ≤ y ∧ y < t.outY0 + t.outH then t.outW else 0) := by
    intro y
    by_cases hy : t.outY0 ≤ y ∧ y < t.outY0 + t.outH
    · rw [ite_pos' hy]
      have hEq : (fun x => if rectContains t y x = true then 1 else 0) =
          (fun x => if t.outX0 ≤ x ∧ x < t.outX0 + t.outW then 1 else 0) := by
        funext x; simp only [rectContains, decide_eq_true_eq, hy, true_and]
      rw [hEq, sum1D_interval w t.outX0 t.outW 1 hX, Nat.mul_one]
    · rw [ite_neg' hy]
      have hZero : (fun x => if rectContains t y x = true then 1 else 0) = (fun _ => 0) := by
        funext x
        have hNot : ¬(t.outY0 ≤ y ∧ y < t.outY0 + t.outH ∧ t.outX0 ≤ x ∧ x < t.outX0 + t.outW) :=
          fun h => hy ⟨h.1, h.2.1⟩
        simp only [rectContains, decide_eq_true_eq, ite_neg' hNot]
      rw [hZero, sum1D_const, Nat.mul_zero]
  simp only [hInner]
  exact sum1D_interval h t.outY0 t.outH t.outW hY

private theorem rectsDisjoint_not_both {a b : TilePlacement} (hd : rectsDisjoint a b = true)
    (y x : Nat) : !(rectContains a y x && rectContains b y x) = true := by
  unfold rectsDisjoint at hd
  unfold rectContains
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
  cases ha : decide (a.outY0 ≤ y ∧ y < a.outY0 + a.outH ∧ a.outX0 ≤ x ∧ x < a.outX0 + a.outW) <;>
  cases hb : decide (b.outY0 ≤ y ∧ y < b.outY0 + b.outH ∧ b.outX0 ≤ x ∧ x < b.outX0 + b.outW)
  · rfl
  · rfl
  · rfl
  · exfalso
    rw [decide_eq_true_eq] at ha hb
    omega

private theorem checkDisjointFrom_not_both {a : TilePlacement} {rest : List TilePlacement}
    (h : checkDisjointFrom a rest = true) (y x : Nat) :
    !(rectContains a y x && anyRectContains rest y x) = true := by
  induction rest with
  | nil => simp [anyRectContains]
  | cons b tl ih =>
    unfold checkDisjointFrom at h
    simp only [Bool.and_eq_true] at h
    have h1 := rectsDisjoint_not_both h.1 y x
    have h2 := ih h.2
    unfold anyRectContains
    cases hA : rectContains a y x <;> cases hB : rectContains b y x <;>
      cases hR : anyRectContains tl y x <;> simp_all

private theorem sum2D_or_disjoint (h w : Nat) (p q : Nat → Nat → Bool)
    (hDisj : ∀ y x, !(p y x && q y x) = true) :
    sum2D h w (fun y x => p y x || q y x) = sum2D h w p + sum2D h w q := by
  unfold sum2D
  have hRow : ∀ y,
      (sum1D w fun x => if (p y x || q y x) = true then 1 else 0) =
      (sum1D w fun x => if p y x = true then 1 else 0) +
      (sum1D w fun x => if q y x = true then 1 else 0) := by
    intro y
    rw [← sum1D_add]
    congr 1; funext x
    have hd := hDisj y x
    cases hp : p y x <;> cases hq : q y x <;> simp_all
  simp only [hRow]
  exact sum1D_add h _ _

private theorem sum2D_anyRectContains (h w : Nat) (tiles : List TilePlacement)
    (hBnd : checkRectsInBounds h w tiles = true)
    (hDisj : checkPairwiseDisjoint tiles = true) :
    sum2D h w (anyRectContains tiles) = sumTileAreas tiles := by
  induction tiles with
  | nil =>
    unfold sum2D anyRectContains sumTileAreas
    have h0 : (fun _ : Nat => sum1D w fun _ => if false = true then 1 else 0) = (fun _ => 0) := by
      funext _; simp only [Bool.false_eq_true, ↓reduceIte]; rw [sum1D_const, Nat.mul_zero]
    rw [h0, sum1D_const, Nat.mul_zero]
  | cons t rest ih =>
    unfold checkRectsInBounds at hBnd
    unfold checkPairwiseDisjoint at hDisj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hBnd hDisj
    have hAnyEq : anyRectContains (t :: rest) = fun y x => rectContains t y x || anyRectContains rest y x := by
      funext y x; rfl
    rw [hAnyEq, sum2D_or_disjoint h w (rectContains t) (anyRectContains rest)
          (checkDisjointFrom_not_both hDisj.1),
        sum2D_single_rect h w t hBnd.1.1.2 hBnd.1.2,
        ih hBnd.2 hDisj.2]
    rfl

private theorem checkPairwiseDisjoint_getElem {tiles : List TilePlacement}
    (hDisj : checkPairwiseDisjoint tiles = true)
    {i j : Nat} (hi : i < tiles.length) (hj : j < tiles.length) (hij : i < j) :
    rectsDisjoint tiles[i] tiles[j] = true := by
  induction tiles generalizing i j with
  | nil => cases hi
  | cons a rest ih =>
    unfold checkPairwiseDisjoint at hDisj
    simp only [Bool.and_eq_true] at hDisj
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have hFrom : ∀ (l : List TilePlacement) (k : Nat) (hk : k < l.length),
            checkDisjointFrom a l = true → rectsDisjoint a l[k] = true := by
          intro l
          induction l with
          | nil => intro _ hk; cases hk
          | cons b tl ihb =>
            intro k hk hcf
            unfold checkDisjointFrom at hcf
            simp only [Bool.and_eq_true] at hcf
            cases k with
            | zero => exact hcf.1
            | succ k' => exact ihb k' (Nat.lt_of_succ_lt_succ hk) hcf.2
        exact hFrom rest j' (Nat.lt_of_succ_lt_succ hj) hDisj.1
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact ih hDisj.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij)

private theorem anyRectContains_exists_index {tiles : List TilePlacement} {y x : Nat}
    (h : anyRectContains tiles y x = true) :
    ∃ i : Fin tiles.length, rectContains tiles[i] y x = true := by
  induction tiles with
  | nil => cases h
  | cons a rest ih =>
    unfold anyRectContains at h
    cases ha : rectContains a y x with
    | true => exact ⟨⟨0, Nat.zero_lt_succ _⟩, ha⟩
    | false =>
      rw [ha, Bool.false_or] at h
      obtain ⟨⟨i, hi⟩, hri⟩ := ih h
      exact ⟨⟨i + 1, Nat.succ_lt_succ hi⟩, hri⟩

/-- Soundness of `validateOutputPartition`: every pixel `(y, x) ∈ [0, H) × [0, W)` lies in a
    UNIQUE tile output rectangle, and every tile is positive and in bounds. -/
theorem validateOutputPartition_sound {H W : Nat} {tiles : Array TilePlacement}
    (hPart : validateOutputPartition H W tiles = .ok ()) :
    (∀ ti : Fin tiles.size,
      0 < tiles[ti].outH ∧ 0 < tiles[ti].outW ∧
      tiles[ti].outY0 + tiles[ti].outH ≤ H ∧ tiles[ti].outX0 + tiles[ti].outW ≤ W) ∧
    (∀ (i j : Fin tiles.size), i.val ≠ j.val →
      ∀ y x, !(rectContains tiles[i] y x && rectContains tiles[j] y x) = true) ∧
    (∀ (y : Fin H) (x : Fin W), ∃ ti : Fin tiles.size, rectContains tiles[ti] y.val x.val = true) := by
  unfold validateOutputPartition at hPart
  have h1 := except_ite_throw_ok hPart
  have h2 := except_ite_throw_ok h1.2
  have h3 := except_ite_throw_ok h2.2
  have h4 := except_ite_throw_ok h3.2
  have hBnd : checkRectsInBounds H W tiles.toList = true := by
    cases hb : checkRectsInBounds H W tiles.toList <;> simp_all
  have hDisj : checkPairwiseDisjoint tiles.toList = true := by
    cases hd : checkPairwiseDisjoint tiles.toList <;> simp_all
  have hArea : sumTileAreas tiles.toList = H * W := by
    have h4' := h4.1; simp only [bne_eq_false_iff_eq] at h4'; exact h4'
  refine ⟨?_, ?_, ?_⟩
  · intro ti
    have hAll : ∀ (l : List TilePlacement) (k : Nat) (hk : k < l.length),
        checkRectsInBounds H W l = true →
        0 < l[k].outH ∧ 0 < l[k].outW ∧ l[k].outY0 + l[k].outH ≤ H ∧ l[k].outX0 + l[k].outW ≤ W := by
      intro l
      induction l with
      | nil => intro _ hk; cases hk
      | cons a rest ih =>
        intro k hk hb
        unfold checkRectsInBounds at hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        cases k with
        | zero => exact ⟨hb.1.1.1.1, hb.1.1.1.2, hb.1.1.2, hb.1.2⟩
        | succ k' => exact ih k' (Nat.lt_of_succ_lt_succ hk) hb.2
    have hRes := hAll tiles.toList ti.val (by simp) hBnd
    exact hRes
  · intro i j hne y x
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hd := checkPairwiseDisjoint_getElem hDisj (by simp) (by simp) hlt
      exact rectsDisjoint_not_both hd y x
    · have hd := checkPairwiseDisjoint_getElem hDisj (by simp) (by simp) hgt
      have hnb := rectsDisjoint_not_both hd y x
      rw [Bool.and_comm] at hnb
      exact hnb
  · intro y x
    have hSum : sum2D H W (anyRectContains tiles.toList) = H * W := by
      rw [sum2D_anyRectContains H W tiles.toList hBnd hDisj, hArea]
    have hRowLe : ∀ r < H, (sum1D W fun c => if anyRectContains tiles.toList r c = true then 1 else 0) ≤ W := by
      intro r _
      calc (sum1D W fun c => if anyRectContains tiles.toList r c = true then 1 else 0)
          ≤ sum1D W (fun _ => 1) := sum1D_le fun c _ => by
              cases hc : anyRectContains tiles.toList r c <;> simp
        _ = W * 1 := sum1D_const W 1
        _ = W := Nat.mul_one W
    have hRowEq : (sum1D W fun c => if anyRectContains tiles.toList y.val c = true then 1 else 0) = W :=
      sum1D_eq_max_implies hRowLe hSum y.val y.isLt
    have hCellEq : (if anyRectContains tiles.toList y.val x.val = true then 1 else 0) = 1 :=
      sum1D_eq_max_implies (n := W) (c := 1)
        (f := fun c => if anyRectContains tiles.toList y.val c = true then 1 else 0)
        (fun c _ => by cases hc : anyRectContains tiles.toList y.val c <;> simp)
        (by rw [Nat.mul_one]; exact hRowEq) x.val x.isLt
    have hAny : anyRectContains tiles.toList y.val x.val = true := by
      cases hc : anyRectContains tiles.toList y.val x.val <;> simp_all
    obtain ⟨⟨i, hi⟩, hri⟩ := anyRectContains_exists_index hAny
    exact ⟨⟨i, by simpa using hi⟩, hri⟩

-- ============================================================================
-- 4. Exact 1D & 2D Receptive-Field / Spatial Locality Soundness
-- ============================================================================

/-- Well-formedness invariant of an `AxisValidState`. -/
def AxisStateInv (st : AxisValidState) : Prop :=
  st.origin ≤ st.validLo ∧
  st.validLo ≤ st.validHi ∧
  st.validHi ≤ st.fullDim ∧
  st.validHi ≤ st.origin + st.tileDim

private theorem intersectAxis_inv {a b : AxisValidState}
    (ha : AxisStateInv a) (hb : AxisStateInv b)
    (hCompat : axisCompat a b = true) :
    AxisStateInv (intersectAxis a b) ∧
    (intersectAxis a b).fullDim = a.fullDim ∧
    (intersectAxis a b).tileDim = a.tileDim ∧
    (intersectAxis a b).origin = a.origin ∧
    (∀ y, (intersectAxis a b).validLo ≤ y → y < (intersectAxis a b).validHi →
      a.validLo ≤ y ∧ y < a.validHi ∧ b.validLo ≤ y ∧ y < b.validHi) := by
  rcases ha with ⟨ha1, ha2, ha3, ha4⟩
  rcases hb with ⟨hb1, hb2, hb3, hb4⟩
  unfold axisCompat at hCompat
  simp only [Bool.and_eq_true, beq_iff_eq] at hCompat
  rcases hCompat with ⟨⟨hF, hT⟩, hO⟩
  unfold intersectAxis
  dsimp only
  split
  · rename_i hle
    dsimp only [AxisStateInv]
    refine ⟨⟨by omega, hle, by omega, by omega⟩, rfl, rfl, rfl, fun y hlo hhi => ?_⟩
    exact ⟨by omega, by omega, by omega, by omega⟩
  · dsimp only [AxisStateInv]
    refine ⟨⟨Nat.le_refl _, Nat.le_refl _, by omega, by omega⟩, rfl, rfl, rfl, fun y hlo hhi => by omega⟩

/-- Core 1D windowed-op receptive-field bridge:
    for any full output coordinate `yFull ∈ [outSt.validLo, outSt.validHi)` and any kernel tap `ky < k`,
    1. phase alignment: `yFull % up = (yFull - outSt.origin) % up`,
    2. exact boundary zero-padding equivalence: `iyTile ∈ [0, inTile) ↔ iyFull ∈ [0, inFull)`, AND
    3. exact interior halo agreement: when in-bounds, `inOrig + iyTile.toNat = iyFull.toNat` and
       `inSt.validLo ≤ iyFull.toNat < inSt.validHi`. -/
private theorem window_axis_bridge
    {inSt outSt : AxisValidState} {outFullQ outTileQ k s ptFull ptTile up : Nat}
    (hInInv : AxisStateInv inSt)
    (hStep : stepWindowAxis inSt outFullQ outTileQ k s ptFull ptTile up = .ok outSt) :
    AxisStateInv outSt ∧
    outSt.fullDim = outFullQ * up ∧
    outSt.tileDim = outTileQ * up ∧
    (∃ qOff,
      outSt.origin = qOff * up ∧
      inSt.origin + ptFull = qOff * s + ptTile ∧
      0 < up ∧ 0 < s ∧ 0 < k ∧
      ∀ (yFull : Nat), outSt.validLo ≤ yFull → yFull < outSt.validHi →
        let qyFull := yFull / up
        let qyTile := (yFull - outSt.origin) / up
        yFull % up = (yFull - outSt.origin) % up ∧
        qyFull < outFullQ ∧ qyTile < outTileQ ∧
        qOff + qyTile = qyFull ∧
        ∀ ky < k,
          let iyTile : Int := ((qyTile * s + ky : Nat) : Int) - (ptTile : Int)
          let iyFull : Int := ((qyFull * s + ky : Nat) : Int) - (ptFull : Int)
          ((0 ≤ iyTile ∧ iyTile < (inSt.tileDim : Int)) ↔
           (0 ≤ iyFull ∧ iyFull < (inSt.fullDim : Int))) ∧
          (0 ≤ iyTile → iyTile < (inSt.tileDim : Int) →
            inSt.origin + iyTile.toNat = iyFull.toNat ∧
            inSt.validLo ≤ iyFull.toNat ∧ iyFull.toNat < inSt.validHi)) := by
  unfold stepWindowAxis at hStep
  have h1 := except_ite_throw_ok hStep
  have h2 := except_ite_prop_throw_ok h1.2
  have h3 := except_ite_prop_throw_ok h2.2
  have h4 := except_ite_throw_ok h3.2
  have h5 := except_ite_prop_throw_ok h4.2
  have hPure := except_pure_ok h5.2
  subst hPure
  have hPos : 0 < outFullQ ∧ 0 < outTileQ ∧ 0 < k ∧ 0 < s ∧ 0 < up := by
    have h1' := h1.1
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h1'
    omega
  have hInBox : inSt.origin + inSt.tileDim ≤ inSt.fullDim := by
    have h2' := h2.1; omega
  have hGePt : ptTile ≤ inSt.origin + ptFull := by
    have h3' := h3.1; omega
  have hMod : (inSt.origin + ptFull - ptTile) % s = 0 := by
    have h4' := h4.1; simp only [bne_eq_false_iff_eq] at h4'; exact h4'
  have hQOffLe : (inSt.origin + ptFull - ptTile) / s ≤ outFullQ := by
    have h5' := h5.1; omega
  let qOff := (inSt.origin + ptFull - ptTile) / s
  have hPhase : inSt.origin + ptFull = qOff * s + ptTile := by
    have hdm := Nat.div_add_mod (inSt.origin + ptFull - ptTile) s
    rw [hMod, Nat.add_zero] at hdm
    have hMul : qOff * s = inSt.origin + ptFull - ptTile := by
      dsimp only [qOff]; rw [Nat.mul_comm]; exact hdm
    omega
  let qTileEnd := min outFullQ (qOff + outTileQ)
  let qValLoRaw := if inSt.validLo == 0 then 0 else ceilDiv (inSt.validLo + ptFull) s
  let qValHiRaw :=
    if inSt.validHi == inSt.fullDim then outFullQ
    else if inSt.validHi + ptFull < k then 0
    else (inSt.validHi + ptFull - k) / s + 1
  let qLo0 := max qOff qValLoRaw
  let qHi0 := min qTileEnd qValHiRaw
  let qPair := if qLo0 ≤ qHi0 then (qLo0, qHi0) else (qOff, qOff)
  have hQTileEndGe : qOff ≤ qTileEnd := by dsimp only [qTileEnd]; omega
  have hQInv : qOff ≤ qPair.1 ∧ qPair.1 ≤ qPair.2 ∧ qPair.2 ≤ qTileEnd := by
    dsimp only [qPair]
    split
    · rename_i hle
      exact ⟨Nat.le_max_left _ _, hle, Nat.min_le_left _ _⟩
    · exact ⟨Nat.le_refl _, Nat.le_refl _, hQTileEndGe⟩
  have hOutInv : AxisStateInv {
      fullDim := outFullQ * up, tileDim := outTileQ * up,
      origin := qOff * up, validLo := qPair.1 * up, validHi := qPair.2 * up } := by
    refine ⟨Nat.mul_le_mul_right up hQInv.1, Nat.mul_le_mul_right up hQInv.2.1,
      Nat.mul_le_mul_right up (Nat.le_trans hQInv.2.2 (Nat.min_le_left _ _)), ?_⟩
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right up (Nat.le_trans hQInv.2.2 (Nat.min_le_right _ _))
  refine ⟨hOutInv, rfl, rfl, qOff, rfl, hPhase, hPos.2.2.2.2, hPos.2.2.2.1, hPos.2.2.1, ?_⟩
  intro yFull hyLo hyHi
  have hUpPos : 0 < up := hPos.2.2.2.2
  have hSPos : 0 < s := hPos.2.2.2.1
  have hLeBranch : qLo0 ≤ qHi0 := by
    by_cases hle : qLo0 ≤ qHi0
    · exact hle
    · exfalso
      have hEqPair : qPair = (qOff, qOff) := by dsimp only [qPair]; simp [hle]
      have hlo' : qOff * up ≤ yFull := by change qPair.1 * up ≤ yFull at hyLo; rw [hEqPair] at hyLo; exact hyLo
      have hhi' : yFull < qOff * up := by change yFull < qPair.2 * up at hyHi; rw [hEqPair] at hyHi; exact hyHi
      omega
  have hPairEq : qPair = (qLo0, qHi0) := by dsimp only [qPair]; simp [hLeBranch]
  have hYLo0 : qLo0 * up ≤ yFull := by change qPair.1 * up ≤ yFull at hyLo; rw [hPairEq] at hyLo; exact hyLo
  have hYHi0 : yFull < qHi0 * up := by change yFull < qPair.2 * up at hyHi; rw [hPairEq] at hyHi; exact hyHi
  have hQyGeLo : qLo0 ≤ yFull / up := (Nat.le_div_iff_mul_le hUpPos).mpr hYLo0
  have hQyLtHi : yFull / up < qHi0 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hYHi0)
  have hQyGeOff : qOff ≤ yFull / up := Nat.le_trans (Nat.le_max_left _ _) hQyGeLo
  have hQyGeRaw : qValLoRaw ≤ yFull / up := Nat.le_trans (Nat.le_max_right _ _) hQyGeLo
  have hQyLtEnd : yFull / up < qTileEnd := Nat.lt_of_lt_of_le hQyLtHi (Nat.min_le_left _ _)
  have hQyLtRaw : yFull / up < qValHiRaw := Nat.lt_of_lt_of_le hQyLtHi (Nat.min_le_right _ _)
  have hQyFullLt : yFull / up < outFullQ := Nat.lt_of_lt_of_le hQyLtEnd (Nat.min_le_left _ _)
  have hQyFullLtSum : yFull / up < qOff + outTileQ := Nat.lt_of_lt_of_le hQyLtEnd (Nat.min_le_right _ _)
  have hYGeOrig : qOff * up ≤ yFull := Nat.le_trans (Nat.mul_le_mul_right up (Nat.le_max_left _ _)) hYLo0
  have hSubDiv : (yFull - qOff * up) / up = yFull / up - qOff := by
    have h1 := Nat.div_add_mod yFull up
    have h2 : yFull - qOff * up = (yFull / up - qOff) * up + yFull % up := by
      have hm : (yFull / up - qOff) * up + qOff * up = (yFull / up) * up := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hQyGeOff]
      have hmulComm : up * (yFull / up) = (yFull / up) * up := Nat.mul_comm _ _
      omega
    rw [h2, mul_add_div (Nat.mod_lt yFull hUpPos)]
  have hSubMod : (yFull - qOff * up) % up = yFull % up := by
    have h1 := Nat.div_add_mod yFull up
    have h2 : yFull - qOff * up = (yFull / up - qOff) * up + yFull % up := by
      have hm : (yFull / up - qOff) * up + qOff * up = (yFull / up) * up := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hQyGeOff]
      have hmulComm : up * (yFull / up) = (yFull / up) * up := Nat.mul_comm _ _
      omega
    rw [h2, (div_mod_linear (a := yFull / up - qOff) (Nat.mod_lt yFull hUpPos)).2]
  have hQyTileLt : (yFull - qOff * up) / up < outTileQ := by rw [hSubDiv]; omega
  have hAddQy : qOff + (yFull - qOff * up) / up = yFull / up := by rw [hSubDiv]; omega
  refine ⟨hSubMod.symm, hQyFullLt, hQyTileLt, hAddQy, fun ky hky => ?_⟩
  let qyFull := yFull / up
  let qyTile := (yFull - qOff * up) / up
  let iyTile : Int := ((qyTile * s + ky : Nat) : Int) - (ptTile : Int)
  let iyFull : Int := ((qyFull * s + ky : Nat) : Int) - (ptFull : Int)
  -- Key shift identity: `iyFull = iyTile + inSt.origin`!
  have hShift : iyFull = iyTile + (inSt.origin : Int) := by
    have hMul : qyFull * s = qOff * s + qyTile * s := by
      rw [← Nat.add_mul, hAddQy]
    dsimp only [iyFull, iyTile]
    omega
  -- Lower bound equivalence + `validLo` guarantee
  have hLow : (0 ≤ iyTile ↔ 0 ≤ iyFull) ∧ (0 ≤ iyFull → inSt.validLo ≤ iyFull.toNat) := by
    by_cases hv0 : inSt.validLo = 0
    · have hOrig0 : inSt.origin = 0 := by have := hInInv.1; omega
      have hEq : iyFull = iyTile := by rw [hShift, hOrig0]; omega
      rw [hEq, hv0]
      exact ⟨Iff.rfl, fun _ => Nat.zero_le _⟩
    · have hCeil : ceilDiv (inSt.validLo + ptFull) s ≤ qyFull := by
        dsimp only [qValLoRaw] at hQyGeRaw
        simp only [beq_eq_false_iff_ne.mpr hv0, Bool.false_eq_true, ↓reduceIte] at hQyGeRaw
        exact hQyGeRaw
      have hMulGe : inSt.validLo + ptFull ≤ qyFull * s :=
        Nat.le_trans (ceilDiv_mul_ge hSPos) (Nat.mul_le_mul_right s hCeil)
      have hFullGeLo : (inSt.validLo : Int) ≤ iyFull := by dsimp only [iyFull]; omega
      have hFullGe0 : 0 ≤ iyFull := by omega
      have hTileGe0 : 0 ≤ iyTile := by have := hInInv.1; omega
      refine ⟨⟨fun _ => hFullGe0, fun _ => hTileGe0⟩, fun _ => ?_⟩
      omega
  -- Upper bound equivalence + `validHi` guarantee
  have hHigh : (iyTile < (inSt.tileDim : Int) ↔ iyFull < (inSt.fullDim : Int)) ∧
      (iyFull < (inSt.fullDim : Int) → iyFull < (inSt.validHi : Int)) := by
    by_cases hvFull : inSt.validHi = inSt.fullDim
    · have hSumEq : inSt.origin + inSt.tileDim = inSt.fullDim := by
        have := hInInv.2.2.2; omega
      refine ⟨?_, fun hlt => by omega⟩
      constructor <;> intro h <;> omega
    · dsimp only [qValHiRaw] at hQyLtRaw
      simp only [beq_eq_false_iff_ne.mpr hvFull, Bool.false_eq_true, ↓reduceIte] at hQyLtRaw
      by_cases hltK : inSt.validHi + ptFull < k
      · simp only [hltK, ↓reduceIte] at hQyLtRaw; omega
      · simp only [hltK, ↓reduceIte] at hQyLtRaw
        have hQyLeDiv : qyFull ≤ (inSt.validHi + ptFull - k) / s := by omega
        have hMulLe : qyFull * s ≤ inSt.validHi + ptFull - k :=
          Nat.le_trans (Nat.mul_le_mul_right s hQyLeDiv) (Nat.div_mul_le_self _ s)
        have hFullLtHi : iyFull < (inSt.validHi : Int) := by dsimp only [iyFull]; omega
        have hFullLtFull : iyFull < (inSt.fullDim : Int) := by have := hInInv.2.2.1; omega
        have hTileLtTile : iyTile < (inSt.tileDim : Int) := by have := hInInv.2.2.2; omega
        exact ⟨⟨fun _ => hFullLtFull, fun _ => hTileLtTile⟩, fun _ => hFullLtHi⟩
  refine ⟨⟨fun ⟨h1, h2⟩ => ⟨hLow.1.mp h1, hHigh.1.mp h2⟩,
           fun ⟨h1, h2⟩ => ⟨hLow.1.mpr h1, hHigh.1.mpr h2⟩⟩, fun h1 h2 => ?_⟩
  have hFull0 : 0 ≤ iyFull := hLow.1.mp h1
  have hFullLt : iyFull < (inSt.fullDim : Int) := hHigh.1.mp h2
  have hFullLtHi : iyFull < (inSt.validHi : Int) := hHigh.2 hFullLt
  have hFullGeLo : inSt.validLo ≤ iyFull.toNat := hLow.2 hFull0
  have hTileNN : (iyTile.toNat : Int) = iyTile := Int.toNat_of_nonneg h1
  have hFullNN : (iyFull.toNat : Int) = iyFull := Int.toNat_of_nonneg hFull0
  have hEqInt : ((inSt.origin + iyTile.toNat : Nat) : Int) = (iyFull.toNat : Int) := by
    rw [Int.natCast_add, hTileNN, hFullNN, hShift]; omega
  have hLtInt : (iyFull.toNat : Int) < (inSt.validHi : Int) := by rw [hFullNN]; exact hFullLtHi
  refine ⟨Int.ofNat.inj hEqInt, hFullGeLo, Int.ofNat_lt.mp hLtInt⟩

-- ============================================================================
-- 5. Per-Op Spatial Locality & Congruence Lemmas
-- ============================================================================

/-- Value agreement between full-frame `fEnv` and tiled `tEnv` for `v` with role `st`. -/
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
def TileEnvMatches (stEnv : List (ValueId × TileValState)) (fEnv tEnv : DagEnv) : Prop :=
  ∀ v st, lookupTileState stEnv v = some st → TileValMatches fEnv tEnv v st

private theorem tileEnvMatches_cons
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

private theorem bcastIdx_id_of_lt {n i : Nat} (hi : i < n) : bcastIdx n i = i := by
  unfold bcastIdx
  cases h1 : (n == 1) with
  | true =>
    have hn : n = 1 := beq_iff_eq.mp h1
    simp only [↓reduceIte]; omega
  | false => simp only [Bool.false_eq_true, ↓reduceIte]

private theorem evalNeConvPixel_window_eq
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

private theorem evalNeConvPixel_zeroWeights_eq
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

private theorem evalPePoolPixel_window_eq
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

private theorem evalNePoolPixel_window_eq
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

private theorem evalNeChannelReducePixel_congr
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

private theorem validateConcatInputs_sound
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

private theorem evalNeConvQuantTensor_window_eq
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

private theorem validateTileNodePair_unary_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {fIn fOut tIn tOut : ValueId} {fD tD : TensorDims} {fOp tOp : DagNodeOp}
    (hInv : TileEnvMatches stEnv fEnv tEnv)
    (hVal : validateTileNodePair stEnv (.unary fIn fOut fD fOp) (.unary tIn tOut tD tOp) = .ok stEnv')
    (hF : evalDagNode fEnv (.unary fIn fOut fD fOp) = some fEnv')
    (hT : evalDagNode tEnv (.unary tIn tOut tD tOp) = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
    unfold validateTileNodePair at hVal
    have h1 := except_ite_throw_ok hVal
    have hEqs : fIn = tIn ∧ fOut = tOut ∧ fOp = tOp ∧ fD.c = tD.c := by
      have := h1.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at this
      exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
    rcases hEqs with ⟨rfl, rfl, rfl, hCEq⟩
    cases hLu : lookupTileState stEnv fIn with
    | none => rw [hLu] at h1; cases h1.2
    | some inSt =>
      rw [hLu] at h1; have h1 := And.intro h1.1 (except_bind_pure_ok h1.2)
      have hInM := hInv fIn inSt hLu
      unfold evalDagNode at hF hT
      cases hFLu : lookupDagVal fEnv fIn with
      | none => simp [hFLu] at hF
      | some fPair =>
        cases hTLu : lookupDagVal tEnv fIn with
        | none => simp [hTLu] at hT
        | some tPair =>
          rcases fPair with ⟨fd, ft⟩; rcases tPair with ⟨td, tt⟩
          simp only [hFLu, hTLu] at hF hT
          obtain ⟨rfl, hFSome⟩ := option_dite_some hF
          obtain ⟨rfl, hTSome⟩ := option_dite_some hT
          cases hFSome; cases hTSome
          cases inSt with
          | constAnchor => cases h1.2
          | spatial ySt xSt =>
            have h2 := except_ite_throw_ok h1.2
            have hPure := except_pure_ok h2.2; subst hPure
            rcases hInM with ⟨hyI, hxI, hMP⟩
            rcases hMP fd ft td tt hFLu hTLu with ⟨hC, hfH, hfW, htH, htW, hPix⟩
            refine tileEnvMatches_cons hInv ⟨hyI, hxI, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
            simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
            rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
            cases eq_of_heq hft2; cases eq_of_heq htt2
            refine ⟨hC, hfH, hfW, htH, htW, fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_⟩
            exact congrArg (evalDagUnaryOp fOp) (hPix ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT)
          | broadcast1x1 =>
            have h2 := except_ite_throw_ok h1.2
            have hPure := except_pure_ok h2.2; subst hPure
            rcases hInM fd ft td tt hFLu hTLu with ⟨hC, hfH, hfW, htH, htW, hPix⟩
            refine tileEnvMatches_cons hInv fun fd2 ft2 td2 tt2 hF2 hT2 => ?_
            simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
            rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
            cases eq_of_heq hft2; cases eq_of_heq htt2
            refine ⟨hC, hfH, hfW, htH, htW, fun ch hchF hchT hyF hxF hyT hxT => ?_⟩
            exact congrArg (evalDagUnaryOp fOp) (hPix ch hchF hchT hyF hxF hyT hxT)
private theorem validateTileNodePair_binary_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {fX fZ fOut tX tZ tOut : ValueId} {fxD fzD foD txD tzD toD : TensorDims}
    {fOp tOp : Pe.PeBinOp} {fRev tRev : Bool}
    (hInv : TileEnvMatches stEnv fEnv tEnv)
    (hVal : validateTileNodePair stEnv (.binary fX fZ fOut fxD fzD foD fOp fRev)
      (.binary tX tZ tOut txD tzD toD tOp tRev) = .ok stEnv')
    (hF : evalDagNode fEnv (.binary fX fZ fOut fxD fzD foD fOp fRev) = some fEnv')
    (hT : evalDagNode tEnv (.binary tX tZ tOut txD tzD toD tOp tRev) = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
    unfold validateTileNodePair at hVal
    have h1 := except_ite_throw_ok hVal
    have hEqs : fX = tX ∧ fZ = tZ ∧ fOut = tOut ∧ fOp = tOp ∧ fRev = tRev ∧
        fxD.c = txD.c ∧ fzD.c = tzD.c ∧ foD.c = toD.c := by
      have := h1.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at this
      exact ⟨this.1.1.1.1.1.1.1, this.1.1.1.1.1.1.2, this.1.1.1.1.1.2,
             this.1.1.1.1.2, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
    rcases hEqs with ⟨rfl, rfl, rfl, rfl, rfl, hxC, hzC, hoC⟩
    cases hLuX : lookupTileState stEnv fX with
    | none => rw [hLuX] at h1; cases h1.2
    | some xSt =>
      rw [hLuX] at h1; have h1 := And.intro h1.1 (except_bind_pure_ok h1.2)
      cases hLuZ : lookupTileState stEnv fZ with
      | none => rw [hLuZ] at h1; cases h1.2
      | some zSt =>
        rw [hLuZ] at h1; have h1 := And.intro h1.1 (except_bind_pure_ok h1.2)
        have hXM := hInv fX xSt hLuX
        have hZM := hInv fZ zSt hLuZ
        unfold evalDagNode at hF hT
        cases hFXLu : lookupDagVal fEnv fX with
        | none => simp [hFXLu] at hF
        | some fxP =>
          cases hFZLu : lookupDagVal fEnv fZ with
          | none => simp [hFXLu, hFZLu] at hF
          | some fzP =>
            cases hTXLu : lookupDagVal tEnv fX with
            | none => simp [hTXLu] at hT
            | some txP =>
              cases hTZLu : lookupDagVal tEnv fZ with
              | none => simp [hTXLu, hTZLu] at hT
              | some tzP =>
                rcases fxP with ⟨fxd, fxt⟩; rcases fzP with ⟨fzd, fzt⟩
                rcases txP with ⟨txd, txt⟩; rcases tzP with ⟨tzd, tzt⟩
                simp only [hFXLu, hFZLu, hTXLu, hTZLu] at hF hT
                obtain ⟨⟨rfl, rfl, _⟩, hF1⟩ := option_dite_some hF
                obtain ⟨hFb, hF2⟩ := option_dite_some hF1; cases hF2
                obtain ⟨⟨rfl, rfl, _⟩, hT1⟩ := option_dite_some hT
                obtain ⟨hTb, hT2⟩ := option_dite_some hT1; cases hT2
                have hBinCongr : ∀ a1 a2 b1 b2, a1 = a2 → b1 = b2 →
                    (if fRev = true then peF16Binary (peBinOpToMachine fOp) b1 a1
                     else peF16Binary (peBinOpToMachine fOp) a1 b1) =
                    (if fRev = true then peF16Binary (peBinOpToMachine fOp) b2 a2
                     else peF16Binary (peBinOpToMachine fOp) a2 b2) := by
                  rintro _ _ _ _ rfl rfl; rfl
                cases xSt with
                | constAnchor => cases zSt <;> cases h1.2
                | spatial y0 x0 =>
                  cases zSt with
                  | constAnchor => cases h1.2
                  | spatial y1 x1 =>
                    have h2 := except_ite_throw_ok h1.2
                    have h3 := except_ite_throw_ok h2.2
                    have hPure := except_pure_ok h3.2; subst hPure
                    have hCompatY : axisCompat y0 y1 = true := by
                      have := h2.1
                      cases hy : axisCompat y0 y1 <;> cases hx : axisCompat x0 x1 <;>
                        (simp only [hy, hx, Bool.not_true, Bool.not_false, Bool.or_false, Bool.or_true] at this;
                         first | rfl | cases this)
                    have hCompatX : axisCompat x0 x1 = true := by
                      have := h2.1
                      cases hy : axisCompat y0 y1 <;> cases hx : axisCompat x0 x1 <;>
                        (simp only [hy, hx, Bool.not_true, Bool.not_false, Bool.or_false, Bool.or_true] at this;
                         first | rfl | cases this)
                    have hDims : foD.h = y0.fullDim ∧ foD.w = x0.fullDim ∧ toD.h = y0.tileDim ∧ toD.w = x0.tileDim := by
                      have := h3.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
                      exact ⟨this.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.2, this.1.2, this.2⟩
                    rcases intersectAxis_inv hXM.1 hZM.1 hCompatY with ⟨hiyI, hiyF, hiyT, hiyO, hiyMem⟩
                    rcases intersectAxis_inv hXM.2.1 hZM.2.1 hCompatX with ⟨hixI, hixF, hixT, hixO, hixMem⟩
                    rcases hXM.2.2 fxd fxt txd txt hFXLu hTXLu with ⟨_, hfxH, hfxW, htxH, htxW, hXPix⟩
                    rcases hZM.2.2 fzd fzt tzd tzt hFZLu hTZLu with ⟨_, hfzH, hfzW, htzH, htzW, hZPix⟩
                    have hEqY1 : y1.fullDim = y0.fullDim ∧ y1.tileDim = y0.tileDim ∧ y1.origin = y0.origin := by
                      unfold axisCompat at hCompatY; simp only [Bool.and_eq_true, beq_iff_eq] at hCompatY
                      exact ⟨hCompatY.1.1.symm, hCompatY.1.2.symm, hCompatY.2.symm⟩
                    have hEqX1 : x1.fullDim = x0.fullDim ∧ x1.tileDim = x0.tileDim ∧ x1.origin = x0.origin := by
                      unfold axisCompat at hCompatX; simp only [Bool.and_eq_true, beq_iff_eq] at hCompatX
                      exact ⟨hCompatX.1.1.symm, hCompatX.1.2.symm, hCompatX.2.symm⟩
                    refine tileEnvMatches_cons hInv ⟨hiyI, hixI, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
                    simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
                    rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
                    cases eq_of_heq hft2; cases eq_of_heq htt2
                    refine ⟨hoC, hDims.1.trans hiyF.symm, hDims.2.1.trans hixF.symm,
                            hDims.2.2.1.trans hiyT.symm, hDims.2.2.2.trans hixT.symm,
                            fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_⟩
                    have hyM := hiyMem y hyLo hyHi
                    have hxM := hixMem x hxLo hxHi
                    apply hBinCongr
                    · simp only [Tensor.bget]
                      have hbyF : bcastIdx fxd.h y = y := bcastIdx_id_of_lt (by omega)
                      have hbxF : bcastIdx fxd.w x = x := bcastIdx_id_of_lt (by omega)
                      have hbyT : bcastIdx txd.h (y - (intersectAxis y0 y1).origin) = y - y0.origin := by
                        rw [hiyO]; exact bcastIdx_id_of_lt (by omega)
                      have hbxT : bcastIdx txd.w (x - (intersectAxis x0 x1).origin) = x - x0.origin := by
                        rw [hixO]; exact bcastIdx_id_of_lt (by omega)
                      have hbcEq : bcastIdx txd.c ch = bcastIdx fxd.c ch := by rw [hxC]
                      have hP := hXPix (bcastIdx fxd.c ch) y x (bcastIdx_lt (by omega) hFb.1.2.2.2.1 hchF)
                        (by rw [← hbcEq]; exact bcastIdx_lt (by omega) hTb.1.2.2.2.1 hchT)
                        hyM.1 hyM.2.1 hxM.1 hxM.2.1 (by omega) (by omega) (by omega) (by omega)
                      simpa only [hbyF, hbxF, hbyT, hbxT, hbcEq] using hP
                    · simp only [Tensor.bget]
                      have hbyF : bcastIdx fzd.h y = y := bcastIdx_id_of_lt (by omega)
                      have hbxF : bcastIdx fzd.w x = x := bcastIdx_id_of_lt (by omega)
                      have hbyT : bcastIdx tzd.h (y - (intersectAxis y0 y1).origin) = y - y1.origin := by
                        rw [hiyO, hEqY1.2.2]; exact bcastIdx_id_of_lt (by omega)
                      have hbxT : bcastIdx tzd.w (x - (intersectAxis x0 x1).origin) = x - x1.origin := by
                        rw [hixO, hEqX1.2.2]; exact bcastIdx_id_of_lt (by omega)
                      have hbcEq : bcastIdx tzd.c ch = bcastIdx fzd.c ch := by rw [hzC]
                      have hP := hZPix (bcastIdx fzd.c ch) y x (bcastIdx_lt (by omega) hFb.2.2.2.2.1 hchF)
                        (by rw [← hbcEq]; exact bcastIdx_lt (by omega) hTb.2.2.2.2.1 hchT)
                        hyM.2.2.1 hyM.2.2.2 hxM.2.2.1 hxM.2.2.2 (by omega) (by omega) (by omega) (by omega)
                      simpa only [hbyF, hbxF, hbyT, hbxT, hbcEq] using hP
                  | broadcast1x1 =>
                    have h2 := except_ite_throw_ok h1.2
                    have hPure := except_pure_ok h2.2; subst hPure
                    have hDims : foD.h = y0.fullDim ∧ foD.w = x0.fullDim ∧ toD.h = y0.tileDim ∧ toD.w = x0.tileDim := by
                      have := h2.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
                      exact ⟨this.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.2, this.1.2, this.2⟩
                    rcases hXM.2.2 fxd fxt txd txt hFXLu hTXLu with ⟨_, hfxH, hfxW, htxH, htxW, hXPix⟩
                    rcases hZM fzd fzt tzd tzt hFZLu hTZLu with ⟨_, hfzH, hfzW, htzH, htzW, hZPix⟩
                    refine tileEnvMatches_cons hInv ⟨hXM.1, hXM.2.1, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
                    simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
                    rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
                    cases eq_of_heq hft2; cases eq_of_heq htt2
                    refine ⟨hoC, hDims.1, hDims.2.1, hDims.2.2.1, hDims.2.2.2,
                            fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_⟩
                    apply hBinCongr
                    · simp only [Tensor.bget]
                      have hbyF : bcastIdx fxd.h y = y := bcastIdx_id_of_lt (by omega)
                      have hbxF : bcastIdx fxd.w x = x := bcastIdx_id_of_lt (by omega)
                      have hbyT : bcastIdx txd.h (y - y0.origin) = y - y0.origin := bcastIdx_id_of_lt (by omega)
                      have hbxT : bcastIdx txd.w (x - x0.origin) = x - x0.origin := bcastIdx_id_of_lt (by omega)
                      have hbcEq : bcastIdx txd.c ch = bcastIdx fxd.c ch := by rw [hxC]
                      have hP := hXPix (bcastIdx fxd.c ch) y x (bcastIdx_lt (by omega) hFb.1.2.2.2.1 hchF)
                        (by rw [← hbcEq]; exact bcastIdx_lt (by omega) hTb.1.2.2.2.1 hchT)
                        hyLo hyHi hxLo hxHi (by omega) (by omega) (by omega) (by omega)
                      simpa only [hbyF, hbxF, hbyT, hbxT, hbcEq] using hP
                    · simp only [Tensor.bget]
                      have hbyF : bcastIdx fzd.h y = 0 := by simp [bcastIdx, hfzH]
                      have hbxF : bcastIdx fzd.w x = 0 := by simp [bcastIdx, hfzW]
                      have hbyT : bcastIdx tzd.h (y - y0.origin) = 0 := by simp [bcastIdx, htzH]
                      have hbxT : bcastIdx tzd.w (x - x0.origin) = 0 := by simp [bcastIdx, htzW]
                      have hbcEq : bcastIdx tzd.c ch = bcastIdx fzd.c ch := by rw [hzC]
                      have hP := hZPix (bcastIdx fzd.c ch) (bcastIdx_lt (by omega) hFb.2.2.2.2.1 hchF)
                        (by rw [← hbcEq]; exact bcastIdx_lt (by omega) hTb.2.2.2.2.1 hchT)
                        (by omega) (by omega) (by omega) (by omega)
                      simpa only [hbyF, hbxF, hbyT, hbxT, hbcEq] using hP
                | broadcast1x1 =>
                  cases zSt with
                  | constAnchor => cases h1.2
                  | spatial y1 x1 =>
                    have h2 := except_ite_throw_ok h1.2
                    have hPure := except_pure_ok h2.2; subst hPure
                    have hDims : foD.h = y1.fullDim ∧ foD.w = x1.fullDim ∧ toD.h = y1.tileDim ∧ toD.w = x1.tileDim := by
                      have := h2.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
                      exact ⟨this.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.2, this.1.2, this.2⟩
                    rcases hXM fxd fxt txd txt hFXLu hTXLu with ⟨_, hfxH, hfxW, htxH, htxW, hXPix⟩
                    rcases hZM.2.2 fzd fzt tzd tzt hFZLu hTZLu with ⟨_, hfzH, hfzW, htzH, htzW, hZPix⟩
                    refine tileEnvMatches_cons hInv ⟨hZM.1, hZM.2.1, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
                    simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
                    rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
                    cases eq_of_heq hft2; cases eq_of_heq htt2
                    refine ⟨hoC, hDims.1, hDims.2.1, hDims.2.2.1, hDims.2.2.2,
                            fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_⟩
                    apply hBinCongr
                    · simp only [Tensor.bget]
                      have hbyF : bcastIdx fxd.h y = 0 := by simp [bcastIdx, hfxH]
                      have hbxF : bcastIdx fxd.w x = 0 := by simp [bcastIdx, hfxW]
                      have hbyT : bcastIdx txd.h (y - y1.origin) = 0 := by simp [bcastIdx, htxH]
                      have hbxT : bcastIdx txd.w (x - x1.origin) = 0 := by simp [bcastIdx, htxW]
                      have hbcEq : bcastIdx txd.c ch = bcastIdx fxd.c ch := by rw [hxC]
                      have hP := hXPix (bcastIdx fxd.c ch) (bcastIdx_lt (by omega) hFb.1.2.2.2.1 hchF)
                        (by rw [← hbcEq]; exact bcastIdx_lt (by omega) hTb.1.2.2.2.1 hchT)
                        (by omega) (by omega) (by omega) (by omega)
                      simpa only [hbyF, hbxF, hbyT, hbxT, hbcEq] using hP
                    · simp only [Tensor.bget]
                      have hbyF : bcastIdx fzd.h y = y := bcastIdx_id_of_lt (by omega)
                      have hbxF : bcastIdx fzd.w x = x := bcastIdx_id_of_lt (by omega)
                      have hbyT : bcastIdx tzd.h (y - y1.origin) = y - y1.origin := bcastIdx_id_of_lt (by omega)
                      have hbxT : bcastIdx tzd.w (x - x1.origin) = x - x1.origin := bcastIdx_id_of_lt (by omega)
                      have hbcEq : bcastIdx tzd.c ch = bcastIdx fzd.c ch := by rw [hzC]
                      have hP := hZPix (bcastIdx fzd.c ch) y x (bcastIdx_lt (by omega) hFb.2.2.2.2.1 hchF)
                        (by rw [← hbcEq]; exact bcastIdx_lt (by omega) hTb.2.2.2.2.1 hchT)
                        hyLo hyHi hxLo hxHi (by omega) (by omega) (by omega) (by omega)
                      simpa only [hbyF, hbxF, hbyT, hbxT, hbcEq] using hP
                  | broadcast1x1 =>
                    have h2 := except_ite_throw_ok h1.2
                    have hPure := except_pure_ok h2.2; subst hPure
                    have hDims : foD.h = 1 ∧ foD.w = 1 ∧ toD.h = 1 ∧ toD.w = 1 := by
                      have := h2.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
                      exact ⟨this.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.2, this.1.2, this.2⟩
                    rcases hXM fxd fxt txd txt hFXLu hTXLu with ⟨_, hfxH, hfxW, htxH, htxW, hXPix⟩
                    rcases hZM fzd fzt tzd tzt hFZLu hTZLu with ⟨_, hfzH, hfzW, htzH, htzW, hZPix⟩
                    refine tileEnvMatches_cons hInv fun fd2 ft2 td2 tt2 hF2 hT2 => ?_
                    simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
                    rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
                    cases eq_of_heq hft2; cases eq_of_heq htt2
                    refine ⟨hoC, hDims.1, hDims.2.1, hDims.2.2.1, hDims.2.2.2,
                            fun ch hchF hchT hyF hxF hyT hxT => ?_⟩
                    apply hBinCongr
                    · simp only [Tensor.bget]
                      have hbyF : bcastIdx fxd.h 0 = 0 := by simp [bcastIdx, hfxH]
                      have hbxF : bcastIdx fxd.w 0 = 0 := by simp [bcastIdx, hfxW]
                      have hbyT : bcastIdx txd.h 0 = 0 := by simp [bcastIdx, htxH]
                      have hbxT : bcastIdx txd.w 0 = 0 := by simp [bcastIdx, htxW]
                      have hbcEq : bcastIdx txd.c ch = bcastIdx fxd.c ch := by rw [hxC]
                      have hP := hXPix (bcastIdx fxd.c ch) (bcastIdx_lt (by omega) hFb.1.2.2.2.1 hchF)
                        (by rw [← hbcEq]; exact bcastIdx_lt (by omega) hTb.1.2.2.2.1 hchT)
                        (by omega) (by omega) (by omega) (by omega)
                      simpa only [hbyF, hbxF, hbyT, hbxT, hbcEq] using hP
                    · simp only [Tensor.bget]
                      have hbyF : bcastIdx fzd.h 0 = 0 := by simp [bcastIdx, hfzH]
                      have hbxF : bcastIdx fzd.w 0 = 0 := by simp [bcastIdx, hfzW]
                      have hbyT : bcastIdx tzd.h 0 = 0 := by simp [bcastIdx, htzH]
                      have hbxT : bcastIdx tzd.w 0 = 0 := by simp [bcastIdx, htzW]
                      have hbcEq : bcastIdx tzd.c ch = bcastIdx fzd.c ch := by rw [hzC]
                      have hP := hZPix (bcastIdx fzd.c ch) (bcastIdx_lt (by omega) hFb.2.2.2.2.1 hchF)
                        (by rw [← hbcEq]; exact bcastIdx_lt (by omega) hTb.2.2.2.2.1 hchT)
                        (by omega) (by omega) (by omega) (by omega)
                      simpa only [hbyF, hbxF, hbyT, hbxT, hbcEq] using hP
private theorem validateTileNodePair_neConv_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {fIn fOut tIn tOut : ValueId} {fInD fOutD tInD tOutD : TensorDims}
    {fKh fKw fSy fSx fPt fPl tKh tKw tSy tSx tPt tPl : Nat}
    {fDw tDw : Bool} {fW tW : Array UInt16} {fB tB : Option (Array UInt16)}
    {fAct tAct : ConvActDesc} {fHx fVy tHx tVy : Nat} {fEp tEp : Bool}
    (hInv : TileEnvMatches stEnv fEnv tEnv)
    (hVal : validateTileNodePair stEnv
      (.neConv fIn fOut fInD fOutD fKh fKw fSy fSx fPt fPl fDw fW fB fAct fHx fVy fEp)
      (.neConv tIn tOut tInD tOutD tKh tKw tSy tSx tPt tPl tDw tW tB tAct tHx tVy tEp) = .ok stEnv')
    (hF : evalDagNode fEnv (.neConv fIn fOut fInD fOutD fKh fKw fSy fSx fPt fPl fDw fW fB fAct fHx fVy fEp) = some fEnv')
    (hT : evalDagNode tEnv (.neConv tIn tOut tInD tOutD tKh tKw tSy tSx tPt tPl tDw tW tB tAct tHx tVy tEp) = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
    unfold validateTileNodePair at hVal
    have h1 := except_ite_throw_ok hVal
    have hEqs : fIn = tIn ∧ fOut = tOut ∧ fInD.c = tInD.c ∧ fOutD.c = tOutD.c ∧
        fKh = tKh ∧ fKw = tKw ∧ fSy = tSy ∧ fSx = tSx ∧
        fDw = tDw ∧ fW = tW ∧ fB = tB ∧ fAct = tAct ∧
        fHx = tHx ∧ fVy = tVy ∧ fEp = false ∧ tEp = false := by
      have := h1.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at this
      exact ⟨this.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1, this.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
             this.1.1.1.1.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.1.1.1.1.2,
             this.1.1.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.1.1.2,
             this.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.2,
             this.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.2, this.1.1.1.1.1.2, this.1.1.1.1.2,
             this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
    rcases hEqs with ⟨rfl, rfl, hCinEq, hCoutEq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    cases hLu : lookupTileState stEnv fIn with
    | none => rw [hLu] at h1; cases h1.2
    | some inSt =>
      rw [hLu] at h1; have h1 := And.intro h1.1 (except_bind_pure_ok h1.2)
      have hInM := hInv fIn inSt hLu
      unfold evalDagNode at hF hT
      cases hFLu : lookupDagVal fEnv fIn with
      | none => simp [hFLu] at hF
      | some fPair =>
        cases hTLu : lookupDagVal tEnv fIn with
        | none => simp [hTLu] at hT
        | some tPair =>
          rcases fPair with ⟨fd, ft⟩; rcases tPair with ⟨td, tt⟩
          cases hFBias : effectiveConvBias? (fOutD.c * (fHx * fVy)) fB fAct with
          | none => simp [hFLu, hFBias] at hF
          | some effB =>
            have hTBias : effectiveConvBias? (tOutD.c * (fHx * fVy)) fB fAct = some effB := by
              rw [← hCoutEq]; exact hFBias
            simp only [hFLu, hTLu, hFBias, hTBias] at hF hT
            obtain ⟨rfl, hFSome⟩ := option_dite_some hF; cases hFSome
            obtain ⟨rfl, hTSome⟩ := option_dite_some hT; cases hTSome
            cases inSt with
            | spatial yIn xIn =>
              have h2 := except_ite_throw_ok h1.2
              have h3 := except_ite_throw_ok h2.2
              obtain ⟨yOut, hStepY, hAfterY⟩ := except_bind_ok h3.2
              obtain ⟨xOut, hStepX, hPure⟩ := except_bind_ok hAfterY
              have hEqEnv := except_pure_ok hPure; subst hEqEnv
              have hMod : fOutD.h % fVy = 0 ∧ fOutD.w % fHx = 0 ∧ tOutD.h % fVy = 0 ∧ tOutD.w % fHx = 0 := by
                have := h3.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
                exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
              rcases hInM with ⟨hyInI, hxInI, hInMP⟩
              rcases hInMP fd ft td tt hFLu hTLu with ⟨_, hfdH, hfdW, htdH, htdW, hInPix⟩
              rcases window_axis_bridge hyInI hStepY with ⟨hyOutI, hyOutF, hyOutT, qyOff, hyOrig, _, hVyPos, _, _, hyBr⟩
              rcases window_axis_bridge hxInI hStepX with ⟨hxOutI, hxOutF, hxOutT, qxOff, hxOrig, _, hHxPos, _, _, hxBr⟩
              have hFOH : fOutD.h = yOut.fullDim := by rw [hyOutF, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hMod.1)]
              have hFOW : fOutD.w = xOut.fullDim := by rw [hxOutF, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hMod.2.1)]
              have hTOH : tOutD.h = yOut.tileDim := by rw [hyOutT, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hMod.2.2.1)]
              have hTOW : tOutD.w = xOut.tileDim := by rw [hxOutT, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hMod.2.2.2)]
              refine tileEnvMatches_cons hInv ⟨hyOutI, hxOutI, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
              simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
              rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
              cases eq_of_heq hft2; cases eq_of_heq htt2
              refine ⟨hCoutEq, hFOH, hFOW, hTOH, hTOW, fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_⟩
              dsimp only
              rcases hyBr y hyLo hyHi with ⟨hPyEq, _, _, _, hYTap⟩
              rcases hxBr x hxLo hxHi with ⟨hPxEq, _, _, _, hXTap⟩
              rw [← hPyEq, ← hPxEq]
              apply congrArg fAct.eval
              have hCinW : (if fDw = true then 1 else td.c) = (if fDw = true then 1 else fd.c) := by rw [hCinEq]
              rw [hCinW]
              exact evalNeConvPixel_window_eq
                (fun ky hky => by simpa only [htdH, hfdH] using (hYTap ky hky).1)
                (fun kx hkx => by simpa only [htdW, hfdW] using (hXTap kx hkx).1)
                (fun ci hci ky hky kx hkx hy1 hy2 hx1 hx2 => by
                  have hyt := hYTap ky hky
                  have hxt := hXTap kx hkx
                  have ⟨hShiftY, hLoY, hHiY⟩ := hyt.2 hy1 (by simpa only [htdH] using hy2)
                  have ⟨hShiftX, hLoX, hHiX⟩ := hxt.2 hx1 (by simpa only [htdW] using hx2)
                  by_cases hInChF : (if fDw = true then ch else ci) < fd.c
                  · have hInChT : (if fDw = true then ch else ci) < td.c := by omega
                    have h1c : (if fDw = true then ch else ci) < td.c ∧
                        ((((y - yOut.origin) / fVy * fSy + ky : Nat) : Int) - (tPt : Int)).toNat < td.h ∧
                        ((((x - xOut.origin) / fHx * fSx + kx : Nat) : Int) - (tPl : Int)).toNat < td.w :=
                      ⟨hInChT, by omega, by omega⟩
                    have h2c : (if fDw = true then ch else ci) < fd.c ∧
                        (((y / fVy * fSy + ky : Nat) : Int) - (fPt : Int)).toNat < fd.h ∧
                        (((x / fHx * fSx + kx : Nat) : Int) - (fPl : Int)).toNat < fd.w :=
                      ⟨hInChF, by omega, by omega⟩
                    rw [dite_pos' h1c, dite_pos' h2c]
                    have hSubY : (((y / fVy * fSy + ky : Nat) : Int) - (fPt : Int)).toNat - yIn.origin =
                        ((((y - yOut.origin) / fVy * fSy + ky : Nat) : Int) - (tPt : Int)).toNat := by omega
                    have hSubX : (((x / fHx * fSx + kx : Nat) : Int) - (fPl : Int)).toNat - xIn.origin =
                        ((((x - xOut.origin) / fHx * fSx + kx : Nat) : Int) - (tPl : Int)).toNat := by omega
                    have hP := hInPix (if fDw = true then ch else ci)
                      (((y / fVy * fSy + ky : Nat) : Int) - (fPt : Int)).toNat
                      (((x / fHx * fSx + kx : Nat) : Int) - (fPl : Int)).toNat
                      hInChF hInChT hLoY hHiY hLoX hHiX (by omega) (by omega) (by omega) (by omega)
                    simpa only [hSubY, hSubX] using hP
                  · have h1c : ¬((if fDw = true then ch else ci) < td.c ∧
                        ((((y - yOut.origin) / fVy * fSy + ky : Nat) : Int) - (tPt : Int)).toNat < td.h ∧
                        ((((x - xOut.origin) / fHx * fSx + kx : Nat) : Int) - (tPl : Int)).toNat < td.w) :=
                      fun h => hInChF (by omega)
                    have h2c : ¬((if fDw = true then ch else ci) < fd.c ∧
                        (((y / fVy * fSy + ky : Nat) : Int) - (fPt : Int)).toNat < fd.h ∧
                        (((x / fHx * fSx + kx : Nat) : Int) - (fPl : Int)).toNat < fd.w) :=
                      fun h => hInChF h.1
                    rw [dite_neg' h1c, dite_neg' h2c])
            | constAnchor =>
              have h2 := except_ite_throw_ok h1.2
              have hPure := except_pure_ok h2.2; subst hPure
              have hCond : fKh = 1 ∧ fKw = 1 ∧ fSy = 1 ∧ fSx = 1 ∧
                  fPt = 0 ∧ fPl = 0 ∧ tPt = 0 ∧ tPl = 0 ∧ fHx = 1 ∧ fVy = 1 ∧ fDw = false ∧
                  fd.h = 1 ∧ fd.w = 1 ∧ td.h = 1 ∧ td.w = 1 ∧
                  fOutD.h = 1 ∧ fOutD.w = 1 ∧ tOutD.h = 1 ∧ tOutD.w = 1 ∧
                  fW.all (fun w => (w &&& 0x7fff) == 0) = true := by
                have := h2.1
                simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false'] at this
                exact ⟨this.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1, this.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
                       this.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
                       this.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
                       this.1.1.1.1.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.1.1.1.1.2,
                       this.1.1.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.1.1.2,
                       this.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.2,
                       this.1.1.1.1.1.1.2, this.1.1.1.1.1.2, this.1.1.1.1.2, this.1.1.1.2,
                       this.1.1.2, this.1.2, this.2⟩
              rcases hCond with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hfdH, hfdW, htdH, htdW, hfoH, hfoW, htoH, htoW, hAll0⟩
              refine tileEnvMatches_cons hInv fun fd2 ft2 td2 tt2 hF2 hT2 => ?_
              simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
              rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
              cases eq_of_heq hft2; cases eq_of_heq htt2
              refine ⟨hCoutEq, hfoH, hfoW, htoH, htoW, fun ch hchF hchT hyF hxF hyT hxT => ?_⟩
              dsimp only
              apply congrArg fAct.eval
              have hCinW : (if false = true then 1 else td.c) = (if false = true then 1 else fd.c) := by rw [hCinEq]
              rw [hCinW]
              apply evalNeConvPixel_zeroWeights_eq
              intro ci tp
              by_cases hlt : ((ch * 1 + 0 % 1) * 1 + 0 % 1) * (if false = true then 1 else fd.c) + ci * 1 + tp < fW.size
              · have hMem : fW.getD ((((ch * 1 + 0 % 1) * 1 + 0 % 1) * (if false = true then 1 else fd.c) + ci) * (1 * 1) + tp) 0x0000 ∈ fW.toList := by
                  have hIdx : (((ch * 1 + 0 % 1) * 1 + 0 % 1) * (if false = true then 1 else fd.c) + ci) * (1 * 1) + tp < fW.size := by omega
                  unfold Array.getD
                  rw [dite_pos' hIdx]
                  exact Array.getElem_mem_toList hIdx
                have hAllList : ∀ x ∈ fW.toList, (x &&& 0x7fff) == 0 := by
                  rw [Array.all_eq_true] at hAll0
                  intro x hx
                  rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
                  simpa only [Array.getElem_toList] using hAll0 i (by simpa using hi)
                exact hAllList _ hMem
              · have hGe : fW.size ≤ (((ch * 1 + 0 % 1) * 1 + 0 % 1) * (if false = true then 1 else fd.c) + ci) * (1 * 1) + tp := by omega
                unfold Array.getD
                rw [dite_neg' (Nat.not_lt.mpr hGe)]
                rfl
            | broadcast1x1 =>
              have h2 := except_ite_throw_ok h1.2
              have hPure := except_pure_ok h2.2; subst hPure
              have hCond : fKh = 1 ∧ fKw = 1 ∧ fSy = 1 ∧ fSx = 1 ∧
                  fPt = 0 ∧ fPl = 0 ∧ tPt = 0 ∧ tPl = 0 ∧ fHx = 1 ∧ fVy = 1 ∧
                  fd.h = 1 ∧ fd.w = 1 ∧ td.h = 1 ∧ td.w = 1 ∧
                  fOutD.h = 1 ∧ fOutD.w = 1 ∧ tOutD.h = 1 ∧ tOutD.w = 1 := by
                have := h2.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
                exact ⟨this.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1, this.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
                       this.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
                       this.1.1.1.1.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.1.1.1.1.2,
                       this.1.1.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.1.1.2,
                       this.1.1.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.1.1.2,
                       this.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.2, this.1.1.1.1.1.2, this.1.1.1.1.2,
                       this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
              rcases hCond with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hfdH, hfdW, htdH, htdW, hfoH, hfoW, htoH, htoW⟩
              rcases hInM fd ft td tt hFLu hTLu with ⟨_, _, _, _, _, hInPix⟩
              refine tileEnvMatches_cons hInv fun fd2 ft2 td2 tt2 hF2 hT2 => ?_
              simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
              rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
              cases eq_of_heq hft2; cases eq_of_heq htt2
              refine ⟨hCoutEq, hfoH, hfoW, htoH, htoW, fun ch hchF hchT hyF hxF hyT hxT => ?_⟩
              dsimp only
              apply congrArg fAct.eval
              have hCinW : (if fDw = true then 1 else td.c) = (if fDw = true then 1 else fd.c) := by rw [hCinEq]
              rw [hCinW]
              exact evalNeConvPixel_window_eq
                (fun ky hky => by rw [htdH, hfdH])
                (fun kx hkx => by rw [htdW, hfdW])
                (fun ci hci ky hky kx hkx hy1 hy2 hx1 hx2 => by
                  have hky0 : ky = 0 := by omega
                  have hkx0 : kx = 0 := by omega
                  subst hky0; subst hkx0
                  have hz0 : (((0 / 1 * 1 + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat = 0 := rfl
                  by_cases hInChF : (if fDw = true then ch else ci) < fd.c
                  · have hInChT : (if fDw = true then ch else ci) < td.c := by omega
                    have h1c : (if fDw = true then ch else ci) < td.c ∧
                        (((0 / 1 * 1 + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat < td.h ∧
                        (((0 / 1 * 1 + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat < td.w := ⟨hInChT, by omega, by omega⟩
                    have h2c : (if fDw = true then ch else ci) < fd.c ∧
                        (((0 / 1 * 1 + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat < fd.h ∧
                        (((0 / 1 * 1 + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat < fd.w := ⟨hInChF, by omega, by omega⟩
                    rw [dite_pos' h1c, dite_pos' h2c]
                    simpa only [hz0] using hInPix (if fDw = true then ch else ci) hInChF hInChT (by omega) (by omega) (by omega) (by omega)
                  · have h1c : ¬((if fDw = true then ch else ci) < td.c ∧
                        (((0 / 1 * 1 + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat < td.h ∧
                        (((0 / 1 * 1 + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat < td.w) := fun h => hInChF (by omega)
                    have h2c : ¬((if fDw = true then ch else ci) < fd.c ∧
                        (((0 / 1 * 1 + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat < fd.h ∧
                        (((0 / 1 * 1 + 0 : Nat) : Int) - ((0 : Nat) : Int)).toNat < fd.w) := fun h => hInChF h.1
                    rw [dite_neg' h1c, dite_neg' h2c])
private theorem validateTileNodePair_neConvQuant_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {fIn fOut tIn tOut : ValueId} {fInD fOutD tInD tOutD : TensorDims}
    {fKh fKw fPt fPl tKh tKw tPt tPl : Nat}
    {fQW tQW : QuantConvWeights} {fB tB : Option (Array UInt16)}
    {fAct tAct : ConvActDesc}
    (hInv : TileEnvMatches stEnv fEnv tEnv)
    (hVal : validateTileNodePair stEnv
      (.neConvQuant fIn fOut fInD fOutD fKh fKw fPt fPl fQW fB fAct)
      (.neConvQuant tIn tOut tInD tOutD tKh tKw tPt tPl tQW tB tAct) = .ok stEnv')
    (hF : evalDagNode fEnv (.neConvQuant fIn fOut fInD fOutD fKh fKw fPt fPl fQW fB fAct) = some fEnv')
    (hT : evalDagNode tEnv (.neConvQuant tIn tOut tInD tOutD tKh tKw tPt tPl tQW tB tAct) = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
    unfold validateTileNodePair at hVal
    have h1 := except_ite_throw_ok hVal
    have hEqs : fIn = tIn ∧ fOut = tOut ∧ fInD.c = tInD.c ∧ fOutD.c = tOutD.c ∧
        fKh = tKh ∧ fKw = tKw ∧ fQW = tQW ∧ fB = tB ∧ fAct = tAct := by
      have := h1.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at this
      exact ⟨this.1.1.1.1.1.1.1.1, this.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.2, this.1.1.1.1.1.2,
             this.1.1.1.1.2, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
    rcases hEqs with ⟨rfl, rfl, hCinEq, hCoutEq, rfl, rfl, rfl, rfl, rfl⟩
    cases hLu : lookupTileState stEnv fIn with
    | none => rw [hLu] at h1; cases h1.2
    | some inSt =>
      rw [hLu] at h1; have h1 := And.intro h1.1 (except_bind_pure_ok h1.2)
      have hInM := hInv fIn inSt hLu
      cases inSt with
      | constAnchor => cases h1.2
      | broadcast1x1 => cases h1.2
      | spatial yIn xIn =>
        have h2 := except_ite_throw_ok h1.2
        obtain ⟨yOut, hStepY, hAfterY⟩ := except_bind_ok h2.2
        obtain ⟨xOut, hStepX, hPure⟩ := except_bind_ok hAfterY
        have hEqEnv := except_pure_ok hPure; subst hEqEnv
        unfold evalDagNode at hF hT
        cases hFLu : lookupDagVal fEnv fIn with
        | none => simp [hFLu] at hF
        | some fPair =>
          cases hTLu : lookupDagVal tEnv fIn with
          | none => simp [hTLu] at hT
          | some tPair =>
            rcases fPair with ⟨fd, ft⟩; rcases tPair with ⟨td, tt⟩
            simp only [hFLu, hTLu] at hF hT
            obtain ⟨rfl, hF1⟩ := option_dite_some hF
            obtain ⟨rfl, hT1⟩ := option_dite_some hT
            cases hEvF : evalNeConvQuantTensor fd fOutD fKh fKw fPt fPl fQW fB fAct ft with
            | none => rw [hEvF] at hF1; cases hF1
            | some outF =>
              cases hEvT : evalNeConvQuantTensor td tOutD fKh fKw tPt tPl fQW fB fAct tt with
              | none => rw [hEvT] at hT1; cases hT1
              | some outT =>
                rw [hEvF] at hF1; cases hF1
                rw [hEvT] at hT1; cases hT1
                rcases hInM with ⟨hyInI, hxInI, hInMP⟩
                rcases hInMP fd ft td tt hFLu hTLu with ⟨_, hfdH, hfdW, htdH, htdW, hInPix⟩
                rcases window_axis_bridge hyInI hStepY with ⟨hyOutI, hyOutF, hyOutT, _, _, _, _, _, _, hyBr⟩
                rcases window_axis_bridge hxInI hStepX with ⟨hxOutI, hxOutF, hxOutT, _, _, _, _, _, _, hxBr⟩
                refine tileEnvMatches_cons hInv ⟨hyOutI, hxOutI, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
                simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
                rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
                cases eq_of_heq hft2; cases eq_of_heq htt2
                refine ⟨hCoutEq, by simpa using hyOutF.symm, by simpa using hxOutF.symm,
                        by simpa using hyOutT.symm, by simpa using hxOutT.symm,
                        fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_⟩
                rcases hyBr y hyLo hyHi with ⟨_, _, _, _, hYTap⟩
                rcases hxBr x hxLo hxHi with ⟨_, _, _, _, hXTap⟩
                exact evalNeConvQuantTensor_window_eq hCinEq hEvT hEvF hchT hchF hyT hxT hyF hxF
                  (fun ky hky => by simpa only [Nat.div_one, Nat.mul_one, htdH, hfdH] using (hYTap ky hky).1)
                  (fun kx hkx => by simpa only [Nat.div_one, Nat.mul_one, htdW, hfdW] using (hXTap kx hkx).1)
                  (fun ci hciT hciF ky hky kx hkx h1y h2x _ _ => by
                    have hyt := hYTap ky hky
                    have hxt := hXTap kx hkx
                    have ⟨hShiftY, hLoY, hHiY⟩ := hyt.2 (by simpa only [Nat.div_one, Nat.mul_one] using h1y.1) (by simpa only [Nat.div_one, Nat.mul_one, htdH] using h1y.2)
                    have ⟨hShiftX, hLoX, hHiX⟩ := hxt.2 (by simpa only [Nat.div_one, Nat.mul_one] using h2x.1) (by simpa only [Nat.div_one, Nat.mul_one, htdW] using h2x.2)
                    simp only [Nat.div_one, Nat.mul_one] at hShiftY hLoY hHiY hShiftX hLoX hHiX
                    have hSubY : (((y + ky : Nat) : Int) - (fPt : Int)).toNat - yIn.origin =
                        (((y - yOut.origin + ky : Nat) : Int) - (tPt : Int)).toNat := by omega
                    have hSubX : (((x + kx : Nat) : Int) - (fPl : Int)).toNat - xIn.origin =
                        (((x - xOut.origin + kx : Nat) : Int) - (tPl : Int)).toNat := by omega
                    have hP := hInPix ci
                      (((y + ky : Nat) : Int) - (fPt : Int)).toNat
                      (((x + kx : Nat) : Int) - (fPl : Int)).toNat
                      hciF hciT hLoY hHiY hLoX hHiX (by omega) (by omega) (by omega) (by omega)
                    simpa only [hSubY, hSubX] using hP)
private theorem validateTileNodePair_pePool_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {fIn fOut tIn tOut : ValueId} {fInD fOutD tInD tOutD : TensorDims}
    {fKh fKw fSy fSx fPt fPl tKh tKw tSy tSx tPt tPl : Nat}
    {fKind tKind : PePoolKind}
    (hInv : TileEnvMatches stEnv fEnv tEnv)
    (hVal : validateTileNodePair stEnv
      (.pePool fIn fOut fInD fOutD fKh fKw fSy fSx fPt fPl fKind)
      (.pePool tIn tOut tInD tOutD tKh tKw tSy tSx tPt tPl tKind) = .ok stEnv')
    (hF : evalDagNode fEnv (.pePool fIn fOut fInD fOutD fKh fKw fSy fSx fPt fPl fKind) = some fEnv')
    (hT : evalDagNode tEnv (.pePool tIn tOut tInD tOutD tKh tKw tSy tSx tPt tPl tKind) = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
    unfold validateTileNodePair at hVal
    have h1 := except_ite_throw_ok hVal
    have hEqs : fIn = tIn ∧ fOut = tOut ∧ fInD.c = tInD.c ∧ fOutD.c = tOutD.c ∧
        fKh = tKh ∧ fKw = tKw ∧ fSy = tSy ∧ fSx = tSx ∧ fKind = tKind := by
      have := h1.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at this
      exact ⟨this.1.1.1.1.1.1.1.1, this.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.2, this.1.1.1.1.1.2,
             this.1.1.1.1.2, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
    rcases hEqs with ⟨rfl, rfl, hCinEq, hCoutEq, rfl, rfl, rfl, rfl, rfl⟩
    cases hLu : lookupTileState stEnv fIn with
    | none => rw [hLu] at h1; cases h1.2
    | some inSt =>
      rw [hLu] at h1; have h1 := And.intro h1.1 (except_bind_pure_ok h1.2)
      have hInM := hInv fIn inSt hLu
      cases inSt with
      | constAnchor => cases h1.2
      | broadcast1x1 => cases h1.2
      | spatial yIn xIn =>
        have h2 := except_ite_throw_ok h1.2
        obtain ⟨yOut, hStepY, hAfterY⟩ := except_bind_ok h2.2
        obtain ⟨xOut, hStepX, hPure⟩ := except_bind_ok hAfterY
        have hEqEnv := except_pure_ok hPure; subst hEqEnv
        unfold evalDagNode at hF hT
        cases hFLu : lookupDagVal fEnv fIn with
        | none => simp [hFLu] at hF
        | some fPair =>
          cases hTLu : lookupDagVal tEnv fIn with
          | none => simp [hTLu] at hT
          | some tPair =>
            rcases fPair with ⟨fd, ft⟩; rcases tPair with ⟨td, tt⟩
            simp only [hFLu, hTLu] at hF hT
            obtain ⟨rfl, hFSome⟩ := option_dite_some hF; cases hFSome
            obtain ⟨rfl, hTSome⟩ := option_dite_some hT; cases hTSome
            rcases hInM with ⟨hyInI, hxInI, hInMP⟩
            rcases hInMP fd ft td tt hFLu hTLu with ⟨_, hfdH, hfdW, htdH, htdW, hInPix⟩
            rcases window_axis_bridge hyInI hStepY with ⟨hyOutI, hyOutF, hyOutT, _, _, _, _, _, _, hyBr⟩
            rcases window_axis_bridge hxInI hStepX with ⟨hxOutI, hxOutF, hxOutT, _, _, _, _, _, _, hxBr⟩
            refine tileEnvMatches_cons hInv ⟨hyOutI, hxOutI, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
            simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
            rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
            cases eq_of_heq hft2; cases eq_of_heq htt2
            refine ⟨hCoutEq, by simpa using hyOutF.symm, by simpa using hxOutF.symm,
                    by simpa using hyOutT.symm, by simpa using hxOutT.symm,
                    fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_⟩
            rcases hyBr y hyLo hyHi with ⟨_, _, _, _, hYTap⟩
            rcases hxBr x hxLo hxHi with ⟨_, _, _, _, hXTap⟩
            exact evalPePoolPixel_window_eq
              (fun ky hky => by simpa only [Nat.div_one, htdH, hfdH] using (hYTap ky hky).1)
              (fun kx hkx => by simpa only [Nat.div_one, htdW, hfdW] using (hXTap kx hkx).1)
              (fun ky hky kx hkx hy1 hy2 hx1 hx2 => by
                dsimp only at hy1 hy2 hx1 hx2 ⊢
                have hyInLe := hyInI.2.2.1; have hyInHi := hyInI.2.2.2
                have hxInLe := hxInI.2.2.1; have hxInHi := hxInI.2.2.2
                have hyt := hYTap ky hky; have hxt := hXTap kx hkx
                have ⟨hShiftY, hLoY, hHiY⟩ := hyt.2 (by simpa only [Nat.div_one] using hy1) (by simpa only [Nat.div_one, htdH] using hy2)
                have ⟨hShiftX, hLoX, hHiX⟩ := hxt.2 (by simpa only [Nat.div_one] using hx1) (by simpa only [Nat.div_one, htdW] using hx2)
                simp only [Nat.div_one] at hShiftY hLoY hHiY hShiftX hLoX hHiX
                by_cases hchIn : ch < fd.c
                · have h1c : ch < td.c ∧ ((((y - yOut.origin) * fSy + ky : Nat) : Int) - (tPt : Int)).toNat < td.h ∧
                      ((((x - xOut.origin) * fSx + kx : Nat) : Int) - (tPl : Int)).toNat < td.w := ⟨by omega, by omega, by omega⟩
                  have h2c : ch < fd.c ∧ (((y * fSy + ky : Nat) : Int) - (fPt : Int)).toNat < fd.h ∧
                      (((x * fSx + kx : Nat) : Int) - (fPl : Int)).toNat < fd.w := ⟨hchIn, by omega, by omega⟩
                  rw [dite_pos' h1c, dite_pos' h2c]
                  have hSubY : (((y * fSy + ky : Nat) : Int) - (fPt : Int)).toNat - yIn.origin =
                      ((((y - yOut.origin) * fSy + ky : Nat) : Int) - (tPt : Int)).toNat := by omega
                  have hSubX : (((x * fSx + kx : Nat) : Int) - (fPl : Int)).toNat - xIn.origin =
                      ((((x - xOut.origin) * fSx + kx : Nat) : Int) - (tPl : Int)).toNat := by omega
                  have hP := hInPix ch
                    (((y * fSy + ky : Nat) : Int) - (fPt : Int)).toNat
                    (((x * fSx + kx : Nat) : Int) - (fPl : Int)).toNat
                    hchIn (by omega) hLoY hHiY hLoX hHiX (by omega) (by omega) (by omega) (by omega)
                  simpa only [hSubY, hSubX] using hP
                · have h1c : ¬(ch < td.c ∧ ((((y - yOut.origin) * fSy + ky : Nat) : Int) - (tPt : Int)).toNat < td.h ∧
                      ((((x - xOut.origin) * fSx + kx : Nat) : Int) - (tPl : Int)).toNat < td.w) := fun h => hchIn (by omega)
                  have h2c : ¬(ch < fd.c ∧ (((y * fSy + ky : Nat) : Int) - (fPt : Int)).toNat < fd.h ∧
                      (((x * fSx + kx : Nat) : Int) - (fPl : Int)).toNat < fd.w) := fun h => hchIn h.1
                  rw [dite_neg' h1c, dite_neg' h2c])

private theorem validateTileNodePair_nePool_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {fIn fOut tIn tOut : ValueId} {fInD fOutD tInD tOutD : TensorDims}
    {fKh fKw fSy fSx fPt fPl tKh tKw tSy tSx tPt tPl : Nat}
    {fKind tKind : NePoolKind}
    (hInv : TileEnvMatches stEnv fEnv tEnv)
    (hVal : validateTileNodePair stEnv
      (.nePool fIn fOut fInD fOutD fKh fKw fSy fSx fPt fPl fKind)
      (.nePool tIn tOut tInD tOutD tKh tKw tSy tSx tPt tPl tKind) = .ok stEnv')
    (hF : evalDagNode fEnv (.nePool fIn fOut fInD fOutD fKh fKw fSy fSx fPt fPl fKind) = some fEnv')
    (hT : evalDagNode tEnv (.nePool tIn tOut tInD tOutD tKh tKw tSy tSx tPt tPl tKind) = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
    unfold validateTileNodePair at hVal
    have h1 := except_ite_throw_ok hVal
    have hEqs : fIn = tIn ∧ fOut = tOut ∧ fInD.c = tInD.c ∧ fOutD.c = tOutD.c ∧
        fKh = tKh ∧ fKw = tKw ∧ fSy = tSy ∧ fSx = tSx ∧ fKind = tKind := by
      have := h1.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at this
      exact ⟨this.1.1.1.1.1.1.1.1, this.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.2, this.1.1.1.1.1.2,
             this.1.1.1.1.2, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
    rcases hEqs with ⟨rfl, rfl, hCinEq, hCoutEq, rfl, rfl, rfl, rfl, rfl⟩
    cases hLu : lookupTileState stEnv fIn with
    | none => rw [hLu] at h1; cases h1.2
    | some inSt =>
      rw [hLu] at h1; have h1 := And.intro h1.1 (except_bind_pure_ok h1.2)
      have hInM := hInv fIn inSt hLu
      cases inSt with
      | constAnchor => cases h1.2
      | broadcast1x1 => cases h1.2
      | spatial yIn xIn =>
        have h2 := except_ite_throw_ok h1.2
        obtain ⟨yOut, hStepY, hAfterY⟩ := except_bind_ok h2.2
        obtain ⟨xOut, hStepX, hPure⟩ := except_bind_ok hAfterY
        have hEqEnv := except_pure_ok hPure; subst hEqEnv
        unfold evalDagNode at hF hT
        cases hFLu : lookupDagVal fEnv fIn with
        | none => simp [hFLu] at hF
        | some fPair =>
          cases hTLu : lookupDagVal tEnv fIn with
          | none => simp [hTLu] at hT
          | some tPair =>
            rcases fPair with ⟨fd, ft⟩; rcases tPair with ⟨td, tt⟩
            simp only [hFLu, hTLu] at hF hT
            obtain ⟨rfl, hFSome⟩ := option_dite_some hF; cases hFSome
            obtain ⟨rfl, hTSome⟩ := option_dite_some hT; cases hTSome
            rcases hInM with ⟨hyInI, hxInI, hInMP⟩
            rcases hInMP fd ft td tt hFLu hTLu with ⟨_, hfdH, hfdW, htdH, htdW, hInPix⟩
            rcases window_axis_bridge hyInI hStepY with ⟨hyOutI, hyOutF, hyOutT, _, _, _, _, _, _, hyBr⟩
            rcases window_axis_bridge hxInI hStepX with ⟨hxOutI, hxOutF, hxOutT, _, _, _, _, _, _, hxBr⟩
            refine tileEnvMatches_cons hInv ⟨hyOutI, hxOutI, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
            simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
            rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
            cases eq_of_heq hft2; cases eq_of_heq htt2
            refine ⟨hCoutEq, by simpa using hyOutF.symm, by simpa using hxOutF.symm,
                    by simpa using hyOutT.symm, by simpa using hxOutT.symm,
                    fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_⟩
            rcases hyBr y hyLo hyHi with ⟨_, _, _, _, hYTap⟩
            rcases hxBr x hxLo hxHi with ⟨_, _, _, _, hXTap⟩
            exact evalNePoolPixel_window_eq
              (fun ky hky => by simpa only [Nat.div_one, htdH, hfdH] using (hYTap ky hky).1)
              (fun kx hkx => by simpa only [Nat.div_one, htdW, hfdW] using (hXTap kx hkx).1)
              (fun ky hky kx hkx hy1 hy2 hx1 hx2 => by
                dsimp only at hy1 hy2 hx1 hx2 ⊢
                have hyInLe := hyInI.2.2.1; have hyInHi := hyInI.2.2.2
                have hxInLe := hxInI.2.2.1; have hxInHi := hxInI.2.2.2
                have hyt := hYTap ky hky; have hxt := hXTap kx hkx
                have ⟨hShiftY, hLoY, hHiY⟩ := hyt.2 (by simpa only [Nat.div_one] using hy1) (by simpa only [Nat.div_one, htdH] using hy2)
                have ⟨hShiftX, hLoX, hHiX⟩ := hxt.2 (by simpa only [Nat.div_one] using hx1) (by simpa only [Nat.div_one, htdW] using hx2)
                simp only [Nat.div_one] at hShiftY hLoY hHiY hShiftX hLoX hHiX
                by_cases hchIn : ch < fd.c
                · have h1c : ch < td.c ∧ ((((y - yOut.origin) * fSy + ky : Nat) : Int) - (tPt : Int)).toNat < td.h ∧
                      ((((x - xOut.origin) * fSx + kx : Nat) : Int) - (tPl : Int)).toNat < td.w := ⟨by omega, by omega, by omega⟩
                  have h2c : ch < fd.c ∧ (((y * fSy + ky : Nat) : Int) - (fPt : Int)).toNat < fd.h ∧
                      (((x * fSx + kx : Nat) : Int) - (fPl : Int)).toNat < fd.w := ⟨hchIn, by omega, by omega⟩
                  rw [dite_pos' h1c, dite_pos' h2c]
                  have hSubY : (((y * fSy + ky : Nat) : Int) - (fPt : Int)).toNat - yIn.origin =
                      ((((y - yOut.origin) * fSy + ky : Nat) : Int) - (tPt : Int)).toNat := by omega
                  have hSubX : (((x * fSx + kx : Nat) : Int) - (fPl : Int)).toNat - xIn.origin =
                      ((((x - xOut.origin) * fSx + kx : Nat) : Int) - (tPl : Int)).toNat := by omega
                  have hP := hInPix ch
                    (((y * fSy + ky : Nat) : Int) - (fPt : Int)).toNat
                    (((x * fSx + kx : Nat) : Int) - (fPl : Int)).toNat
                    hchIn (by omega) hLoY hHiY hLoX hHiX (by omega) (by omega) (by omega) (by omega)
                  simpa only [hSubY, hSubX] using hP
                · have h1c : ¬(ch < td.c ∧ ((((y - yOut.origin) * fSy + ky : Nat) : Int) - (tPt : Int)).toNat < td.h ∧
                      ((((x - xOut.origin) * fSx + kx : Nat) : Int) - (tPl : Int)).toNat < td.w) := fun h => hchIn (by omega)
                  have h2c : ¬(ch < fd.c ∧ (((y * fSy + ky : Nat) : Int) - (fPt : Int)).toNat < fd.h ∧
                      (((x * fSx + kx : Nat) : Int) - (fPl : Int)).toNat < fd.w) := fun h => hchIn h.1
                  rw [dite_neg' h1c, dite_neg' h2c])

private theorem validateTileNodePair_cOps_sound
    {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
    {fNd tNd : DagAneNode}
    (hInv : TileEnvMatches stEnv fEnv tEnv)
    (hVal : validateTileNodePair stEnv fNd tNd = .ok stEnv')
    (hF : evalDagNode fEnv fNd = some fEnv')
    (hT : evalDagNode tEnv tNd = some tEnv') :
    TileEnvMatches stEnv' fEnv' tEnv' := by
  have hVal0 := hVal
  unfold validateTileNodePair at hVal0
  split at hVal0
  · exact validateTileNodePair_unary_sound hInv hVal hF hT
  · exact validateTileNodePair_binary_sound hInv hVal hF hT
  · exact validateTileNodePair_neConv_sound hInv hVal hF hT
  · exact validateTileNodePair_neConvQuant_sound hInv hVal hF hT
  · exact validateTileNodePair_pePool_sound hInv hVal hF hT
  · exact validateTileNodePair_nePool_sound hInv hVal hF hT
  -- 7. cSlice
  · next fIn fOut fInD fOutD fC0 tIn tOut tInD tOutD tC0 =>
    unfold validateTileNodePair at hVal
    have h1 := except_ite_throw_ok hVal
    have hEqs : fIn = tIn ∧ fOut = tOut ∧ fC0 = tC0 ∧ fInD.c = tInD.c ∧ fOutD.c = tOutD.c := by
      have := h1.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
      exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
    rcases hEqs with ⟨rfl, rfl, rfl, hCinEq, hCoutEq⟩
    cases hLu : lookupTileState stEnv fIn with
    | none => rw [hLu] at h1; cases h1.2
    | some inSt =>
      rw [hLu] at h1; have h1 := And.intro h1.1 (except_bind_pure_ok h1.2)
      have hInM := hInv fIn inSt hLu
      unfold evalDagNode at hF hT
      cases hFLu : lookupDagVal fEnv fIn with
      | none => simp [hFLu] at hF
      | some fPair =>
        cases hTLu : lookupDagVal tEnv fIn with
        | none => simp [hTLu] at hT
        | some tPair =>
          rcases fPair with ⟨fd, ft⟩; rcases tPair with ⟨td, tt⟩
          simp only [hFLu, hTLu] at hF hT
          obtain ⟨⟨rfl, hfh, hfw, hfc⟩, hFSome⟩ := option_dite_some hF; cases hFSome
          obtain ⟨⟨rfl, hth, htw, htc⟩, hTSome⟩ := option_dite_some hT; cases hTSome
          cases inSt with
          | constAnchor => cases h1.2
          | spatial ySt xSt =>
            have h2 := except_ite_throw_ok h1.2
            have hPure := except_pure_ok h2.2; subst hPure
            rcases hInM with ⟨hyI, hxI, hMP⟩
            rcases hMP fd ft td tt hFLu hTLu with ⟨_, hfH, hfW, htH, htW, hPix⟩
            refine tileEnvMatches_cons hInv ⟨hyI, hxI, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
            simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
            rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
            cases eq_of_heq hft2; cases eq_of_heq htt2
            refine ⟨hCoutEq, hfh.trans hfH, hfw.trans hfW, hth.trans htH, htw.trans htW,
                    fun ch y x hchF hchT hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_⟩
            exact hPix (fC0 + ch) y x (by omega) (by omega) hyLo hyHi hxLo hxHi (hfh ▸ hyF) (hfw ▸ hxF) (hth ▸ hyT) (htw ▸ hxT)
          | broadcast1x1 =>
            have h2 := except_ite_throw_ok h1.2
            have hPure := except_pure_ok h2.2; subst hPure
            rcases hInM fd ft td tt hFLu hTLu with ⟨_, hfH, hfW, htH, htW, hPix⟩
            refine tileEnvMatches_cons hInv fun fd2 ft2 td2 tt2 hF2 hT2 => ?_
            simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
            rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
            cases eq_of_heq hft2; cases eq_of_heq htt2
            refine ⟨hCoutEq, hfh.trans hfH, hfw.trans hfW, hth.trans htH, htw.trans htW,
                    fun ch hchF hchT hyF hxF hyT hxT => ?_⟩
            exact hPix (fC0 + ch) (by omega) (by omega) (hfh ▸ hyF) (hfw ▸ hxF) (hth ▸ hyT) (htw ▸ hxT)
  -- 8. cConcat
  · next fIns fOut fInDs fOutD tIns tOut tInDs tOutD =>
    unfold validateTileNodePair at hVal
    have h1 := except_ite_throw_ok hVal
    have hEqs : fIns = tIns ∧ fOut = tOut ∧ fOutD.c = tOutD.c := by
      have := h1.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
      exact ⟨this.1.1, this.1.2, this.2⟩
    rcases hEqs with ⟨rfl, rfl, hCoutEq⟩
    obtain ⟨outSt, hCat, hAfter⟩ := except_bind_ok h1.2
    unfold evalDagNode at hF hT
    dsimp only at hF hT
    cases hFLu : lookupDagConcatInputs fEnv fOutD.h fOutD.w fIns fInDs with
    | none => rw [hFLu] at hF; cases hF
    | some fTs =>
      cases hTLu : lookupDagConcatInputs tEnv tOutD.h tOutD.w fIns tInDs with
      | none => rw [hTLu] at hT; cases hT
      | some tTs =>
        rw [hFLu] at hF; cases hF
        rw [hTLu] at hT; cases hT
        rcases validateConcatInputs_sound hInv hCat hFLu hTLu with
          ⟨ySt, xSt, rfl, hyI, hxI, hyF, hxF, hyT, hxT, hPix⟩ | ⟨rfl, h1', h2', h3', h4', hPix⟩
        · have h2 := except_ite_throw_ok hAfter
          have hPure := except_pure_ok h2.2; subst hPure
          refine tileEnvMatches_cons hInv ⟨hyI, hxI, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
          simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
          rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
          cases eq_of_heq hft2; cases eq_of_heq htt2
          exact ⟨hCoutEq, hyF.symm, hxF.symm, hyT.symm, hxT.symm,
                 fun ch y x _ _ hyLo hyHi hxLo hxHi hyF' hxF' hyT' hxT' => hPix ch y x hyLo hyHi hxLo hxHi hyF' hxF' hyT' hxT'⟩
        · have h2 := except_ite_throw_ok hAfter
          have hPure := except_pure_ok h2.2; subst hPure
          refine tileEnvMatches_cons hInv fun fd2 ft2 td2 tt2 hF2 hT2 => ?_
          simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
          rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
          cases eq_of_heq hft2; cases eq_of_heq htt2
          exact ⟨hCoutEq, h1', h2', h3', h4', fun ch _ _ hyF' hxF' hyT' hxT' => hPix ch hyF' hxF' hyT' hxT'⟩
  -- 9. neChannelReduce
  · next fIn fOut fInD fOutD fKind tIn tOut tInD tOutD tKind =>
    unfold validateTileNodePair at hVal
    have h1 := except_ite_throw_ok hVal
    have hEqs : fIn = tIn ∧ fOut = tOut ∧ fKind = tKind ∧ fInD.c = tInD.c ∧ fOutD.c = tOutD.c := by
      have := h1.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at this
      exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
    rcases hEqs with ⟨rfl, rfl, rfl, hCinEq, hCoutEq⟩
    cases hLu : lookupTileState stEnv fIn with
    | none => rw [hLu] at h1; cases h1.2
    | some inSt =>
      rw [hLu] at h1; have h1 := And.intro h1.1 (except_bind_pure_ok h1.2)
      have hInM := hInv fIn inSt hLu
      unfold evalDagNode at hF hT
      cases hFLu : lookupDagVal fEnv fIn with
      | none => simp [hFLu] at hF
      | some fPair =>
        cases hTLu : lookupDagVal tEnv fIn with
        | none => simp [hTLu] at hT
        | some tPair =>
          rcases fPair with ⟨fd, ft⟩; rcases tPair with ⟨td, tt⟩
          simp only [hFLu, hTLu] at hF hT
          obtain ⟨rfl, hFSome⟩ := option_dite_some hF; cases hFSome
          obtain ⟨rfl, hTSome⟩ := option_dite_some hT; cases hTSome
          cases inSt with
          | constAnchor => cases h1.2
          | spatial ySt xSt =>
            have h2 := except_ite_throw_ok h1.2
            have hPure := except_pure_ok h2.2; subst hPure
            have hDims : fOutD.h = ySt.fullDim ∧ fOutD.w = xSt.fullDim ∧ tOutD.h = ySt.tileDim ∧ tOutD.w = xSt.tileDim := by
              have := h2.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
              exact ⟨this.1.1.1.1.1.2, this.1.1.1.1.2, this.1.2, this.2⟩
            rcases hInM with ⟨hyI, hxI, hMP⟩
            rcases hMP fd ft td tt hFLu hTLu with ⟨_, hfH, hfW, htH, htW, hPix⟩
            refine tileEnvMatches_cons hInv ⟨hyI, hxI, fun fd2 ft2 td2 tt2 hF2 hT2 => ?_⟩
            simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
            rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
            cases eq_of_heq hft2; cases eq_of_heq htt2
            refine ⟨hCoutEq, hDims.1, hDims.2.1, hDims.2.2.1, hDims.2.2.2,
                    fun ch y x _ _ hyLo hyHi hxLo hxHi hyF hxF hyT hxT => ?_⟩
            dsimp only
            exact evalNeChannelReducePixel_congr hCinEq.symm fun ci hci => by
              have h1c : ci < td.c ∧ y - ySt.origin < td.h ∧ x - xSt.origin < td.w := ⟨by omega, by omega, by omega⟩
              have h2c : ci < fd.c ∧ y < fd.h ∧ x < fd.w := ⟨hci, by omega, by omega⟩
              rw [dite_pos' h1c, dite_pos' h2c]
              exact hPix ci y x hci (by omega) hyLo hyHi hxLo hxHi (by omega) (by omega) (by omega) (by omega)
          | broadcast1x1 =>
            have h2 := except_ite_throw_ok h1.2
            have hPure := except_pure_ok h2.2; subst hPure
            have hDims : fOutD.h = 1 ∧ fOutD.w = 1 ∧ tOutD.h = 1 ∧ tOutD.w = 1 := by
              have := h2.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
              exact ⟨this.1.1.1.1.1.2, this.1.1.1.1.2, this.1.2, this.2⟩
            rcases hInM fd ft td tt hFLu hTLu with ⟨_, hfH, hfW, htH, htW, hPix⟩
            refine tileEnvMatches_cons hInv fun fd2 ft2 td2 tt2 hF2 hT2 => ?_
            simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at hF2 hT2
            rcases hF2 with ⟨rfl, hft2⟩; rcases hT2 with ⟨rfl, htt2⟩
            cases eq_of_heq hft2; cases eq_of_heq htt2
            refine ⟨hCoutEq, hDims.1, hDims.2.1, hDims.2.2.1, hDims.2.2.2,
                    fun ch _ _ hyF hxF hyT hxT => ?_⟩
            dsimp only
            exact evalNeChannelReducePixel_congr hCinEq.symm fun ci hci => by
              have h1c : ci < td.c ∧ 0 < td.h ∧ 0 < td.w := ⟨by omega, by omega, by omega⟩
              have h2c : ci < fd.c ∧ 0 < fd.h ∧ 0 < fd.w := ⟨hci, by omega, by omega⟩
              rw [dite_pos' h1c, dite_pos' h2c]
              exact hPix ci hci (by omega) (by omega) (by omega) (by omega) (by omega)
  -- 10. constAnchor
  · next fIn fOut fInD tIn tOut tInD =>
    unfold validateTileNodePair at hVal
    have h1 := except_ite_throw_ok hVal
    have hEqs : fIn = tIn ∧ fOut = tOut := by
      have := h1.1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
      exact ⟨this.1.1, this.1.2⟩
    rcases hEqs with ⟨rfl, rfl⟩
    cases hLu : lookupTileState stEnv fIn with
    | none => rw [hLu] at h1; cases h1.2
    | some _ =>
      rw [hLu] at h1; have h1 := And.intro h1.1 (except_bind_pure_ok h1.2)
      have hPure := except_pure_ok h1.2; subst hPure
      unfold evalDagNode at hF hT
      cases hFLu : lookupDagVal fEnv fIn with
      | none => simp [hFLu] at hF
      | some fPair =>
        cases hTLu : lookupDagVal tEnv fIn with
        | none => simp [hTLu] at hT
        | some tPair =>
          rcases fPair with ⟨fd, ft⟩; rcases tPair with ⟨td, tt⟩
          simp only [hFLu, hTLu] at hF hT
          obtain ⟨⟨rfl, _, _, _⟩, hFSome⟩ := option_dite_some hF; cases hFSome
          obtain ⟨⟨rfl, _, _, _⟩, hTSome⟩ := option_dite_some hT; cases hTSome
          exact tileEnvMatches_cons hInv trivial
  · cases hVal0

/-- Soundness of lockstep DAG spatial validity propagation (`validateTileNodes`). -/
theorem validateTileNodes_sound :
    ∀ {stEnv stEnv' : List (ValueId × TileValState)} {fEnv fEnv' tEnv tEnv' : DagEnv}
      {fNodes tNodes : List DagAneNode},
      TileEnvMatches stEnv fEnv tEnv →
      validateTileNodes stEnv fNodes tNodes = .ok stEnv' →
      evalDagNodes fEnv fNodes = some fEnv' →
      evalDagNodes tEnv tNodes = some tEnv' →
      TileEnvMatches stEnv' fEnv' tEnv'
  | _, _, _, _, _, _, [], [], hInv, hVal, hF, hT => by
    cases hVal; cases hF; cases hT; exact hInv
  | stEnv, stEnv', fEnv, fEnv', tEnv, tEnv', fNd :: fRest, tNd :: tRest, hInv, hVal, hF, hT => by
    unfold validateTileNodes at hVal
    obtain ⟨stMid, hStep, hRest⟩ := except_bind_ok hVal
    unfold evalDagNodes at hF hT
    cases hFMid : evalDagNode fEnv fNd with
    | none => simp [hFMid] at hF
    | some fMid =>
      cases hTMid : evalDagNode tEnv tNd with
      | none => simp [hTMid] at hT
      | some tMid =>
        simp only [hFMid, hTMid] at hF hT
        exact validateTileNodes_sound (validateTileNodePair_cOps_sound hInv hStep hFMid hTMid) hRest hF hT
  | _, _, _, _, _, _, [], _ :: _, _, hVal, _, _ => by cases hVal
  | _, _, _, _, _, _, _ :: _, [], _, hVal, _, _ => by cases hVal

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

private theorem validateFullOutputsSpatial_sound {H W : Nat} :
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

private theorem array_getElem_congr_vt {α : Type} {a b : Array α} (h : a = b) {i : Nat}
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

private theorem inputSurfaces_singleton (desc : MultiDagAneDesc) (xs : desc.Inputs)
    (hSz : desc.runtimeInputs.size = 1) :
    desc.inputSurfaces xs =
      #[surfaceOf (desc.runtimeInputs[0]'(by omega)).dims (xs ⟨0, by omega⟩)] := by
  unfold MultiDagAneDesc.inputSurfaces
  have h1 : ∀ (n : Nat) (f : Fin n → Machine.Surface UInt16) (hn : n = 1),
      Array.ofFn f = #[f ⟨0, by omega⟩] := by
    intro n f hn; subst hn; rfl
  exact h1 desc.runtimeInputs.size _ hSz

private theorem validateOneTile_initMatch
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

private theorem validateOneTile_extract
    {fullDesc tileDesc : MultiDagAneDesc}
    {programs : Array CompiledTileProgram} {tileDescs : Array MultiDagAneDesc}
    {fullOutH fullOutW : Nat} {p : CompiledTileProgram} {t : TilePlacement}
    (hFullInSz : fullDesc.inputs.size = 1)
    (hProgAt : programs[t.programIdx]? = some p)
    (hDescAt : tileDescs[t.programIdx]? = some tileDesc)
    (hTileOk : validateOneTile fullDesc programs tileDescs fullOutH fullOutW t = .ok ()) :
    let fullIn := fullDesc.inputs[0]'(by omega)
    let initY : AxisValidState := { fullDim := fullIn.dims.h, tileDim := p.inH, origin := t.inY0, validLo := t.inY0, validHi := t.inY0 + p.inH }
    let initX : AxisValidState := { fullDim := fullIn.dims.w, tileDim := p.inW, origin := t.inX0, validLo := t.inX0, validHi := t.inX0 + p.inW }
    t.inY0 + p.inH ≤ fullIn.dims.h ∧ t.inX0 + p.inW ≤ fullIn.dims.w ∧
    t.cropY + t.outH ≤ p.outH ∧ t.cropX + t.outW ≤ p.outW ∧
    ∃ envFinalSt,
      validateTileNodes [(fullIn.id, .spatial initY initX)] fullDesc.nodes.toList tileDesc.nodes.toList = .ok envFinalSt ∧
      validateTileOutputsCovered envFinalSt p t fullOutH fullOutW fullDesc.outputs.toList = .ok () := by
  unfold validateOneTile at hTileOk
  rw [hProgAt] at hTileOk; have hTileOk := except_bind_pure_ok hTileOk
  rw [hDescAt] at hTileOk; have hTileOk := except_bind_pure_ok hTileOk
  have h1 := except_ite_throw_ok hTileOk
  have hFullIn0 : fullDesc.inputs[0]? = some (fullDesc.inputs[0]'(by omega)) :=
    Array.getElem?_eq_getElem (by omega)
  have h1b := h1.2
  rw [hFullIn0] at h1b; have h1b := except_bind_pure_ok h1b
  have h2 := except_ite_throw_ok h1b
  have h3 := except_ite_throw_ok h2.2
  obtain ⟨envFinalSt, hNodesOk, hOutsCov⟩ := except_bind_ok h3.2
  have hInBnd : t.inY0 + p.inH ≤ (fullDesc.inputs[0]'(by omega)).dims.h ∧
      t.inX0 + p.inW ≤ (fullDesc.inputs[0]'(by omega)).dims.w := by
    have := h2.1; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at this; exact this
  have hCropBnd : t.cropY + t.outH ≤ p.outH ∧ t.cropX + t.outW ≤ p.outW := by
    have := h3.1; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at this; exact this
  exact ⟨hInBnd.1, hInBnd.2, hCropBnd.1, hCropBnd.2, envFinalSt, hNodesOk, hOutsCov⟩

private theorem eval_eq_of_tileEnvMatches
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

/-- Per-tile pure mathematical equivalence: for any validated tile `t`, every logical output `oi`
    and every pixel `(ch, y, x)` inside `t`'s output rectangle evaluates to the EXACT same `UInt16`
    bit pattern on `tileDesc` (given `extractTileInputTensor fullIn`) as on `fullDesc` (given `fullIn`). -/
private theorem validateOneTile_eval_sound
    {fullDesc tileDesc : MultiDagAneDesc}
    {programs : Array CompiledTileProgram} {tileDescs : Array MultiDagAneDesc}
    {fullOutH fullOutW : Nat} {p : CompiledTileProgram} {t : TilePlacement}
    (hFullValid : fullDesc.Valid) (hTileValid : tileDesc.Valid)
    (hFullNoSt : fullDesc.staticInputs.isEmpty = true) (hTileNoSt : tileDesc.staticInputs.isEmpty = true)
    (hFullInSz : fullDesc.runtimeInputs.size = 1) (hTileInSz : tileDesc.runtimeInputs.size = 1)
    (hProgAt : programs[t.programIdx]? = some p)
    (hDescAt : tileDescs[t.programIdx]? = some tileDesc)
    (hInId : (tileDesc.runtimeInputs[0]'(by omega)).id = (fullDesc.runtimeInputs[0]'(by omega)).id)
    (hInDims : (tileDesc.runtimeInputs[0]'(by omega)).dims =
      { c := (fullDesc.runtimeInputs[0]'(by omega)).dims.c, h := p.inH, w := p.inW })
    (hTileOutsEq : tileDesc.outputs =
      fullDesc.outputs.map fun o => { o with dims := { c := o.dims.c, h := p.outH, w := p.outW } })
    (hFullOutsHW : ∀ o ∈ fullDesc.outputs.toList, o.dims.h = fullOutH ∧ o.dims.w = fullOutW)
    (hTileOk : validateOneTile fullDesc programs tileDescs fullOutH fullOutW t = .ok ())
    (fullXs : fullDesc.Inputs)
    (tileXs : tileDesc.Inputs)
    (hTileXsEq : tileXs ⟨0, by omega⟩ = hInDims.symm ▸
      extractTileInputTensor (fullDesc.runtimeInputs[0]'(by omega)).dims (fullXs ⟨0, by omega⟩)
        t.inY0 t.inX0 p.inH p.inW) :
    t.inY0 + p.inH ≤ (fullDesc.runtimeInputs[0]'(by omega)).dims.h ∧
    t.inX0 + p.inW ≤ (fullDesc.runtimeInputs[0]'(by omega)).dims.w ∧
    t.cropY + t.outH ≤ p.outH ∧ t.cropX + t.outW ≤ p.outW ∧
    ∀ (oi : Fin fullDesc.outputs.size) (oiT : Fin tileDesc.outputs.size), oiT.val = oi.val →
      ∀ (ch : Fin (fullDesc.outputs[oi]'oi.isLt).dims.c)
      (r : Fin (fullDesc.outputs[oi]'oi.isLt).dims.h)
      (col : Fin (fullDesc.outputs[oi]'oi.isLt).dims.w),
      t.outY0 ≤ r.val → r.val < t.outY0 + t.outH →
      t.outX0 ≤ col.val → col.val < t.outX0 + t.outW →
      ∀ (hChT : ch.val < (tileDesc.outputs[oiT]'oiT.isLt).dims.c)
        (hYT : t.cropY + (r.val - t.outY0) < (tileDesc.outputs[oiT]'oiT.isLt).dims.h)
        (hXT : t.cropX + (col.val - t.outX0) < (tileDesc.outputs[oiT]'oiT.isLt).dims.w),
      tileDesc.eval hTileValid tileXs oiT ⟨ch.val, hChT⟩
        ⟨t.cropY + (r.val - t.outY0), hYT⟩ ⟨t.cropX + (col.val - t.outX0), hXT⟩ =
      fullDesc.eval hFullValid fullXs oi ch r col := by
  have hFullRt : fullDesc.runtimeInputs = fullDesc.inputs := runtimeDagInputs_eq_of_static_empty hFullNoSt
  have hFullInSz' : fullDesc.inputs.size = 1 := by rw [← hFullRt]; exact hFullInSz
  obtain ⟨hInBndY, hInBndX, hCropY, hCropX, envFinalSt, hNodesOk, hOutsCov⟩ :=
    validateOneTile_extract hFullInSz' hProgAt hDescAt hTileOk
  have hFull0 : fullDesc.inputs[0]'(by omega) = fullDesc.runtimeInputs[0]'(by omega) :=
    array_getElem_congr_vt hFullRt.symm _ _
  rw [hFull0] at hInBndY hInBndX hNodesOk
  refine ⟨hInBndY, hInBndX, hCropY, hCropX, ?_⟩
  have hFV := hFullValid; have hTV := hTileValid
  rcases hFV with ⟨_, _, _, _, _, _, _, hFNodesV, _⟩
  rcases hTV with ⟨_, _, _, _, _, _, _, hTNodesV, _⟩
  obtain ⟨fEnvFinal, hFEval, _⟩ := evalDagNodes_valid (initMultiDagEnv_shapesMatch fullDesc fullXs) hFNodesV
  obtain ⟨tEnvFinal, hTEval, _⟩ := evalDagNodes_valid (initMultiDagEnv_shapesMatch tileDesc tileXs) hTNodesV
  have hInitMatch := validateOneTile_initMatch hFullNoSt hTileNoSt hFullInSz hTileInSz hInId hInDims hInBndY hInBndX fullXs tileXs hTileXsEq
  have hFinalMatch : TileEnvMatches envFinalSt fEnvFinal tEnvFinal :=
    validateTileNodes_sound hInitMatch hNodesOk hFEval hTEval
  exact fun oi oiT hOiEq ch r col hyLo hyHi hxLo hxHi hChT hYT hXT =>
    eval_eq_of_tileEnvMatches hFullValid hTileValid hTileOutsEq hFullOutsHW
      fullXs tileXs hFEval hTEval hFinalMatch hOutsCov
      oi oiT hOiEq ch r col hyLo hyHi hxLo hxHi hChT hYT hXT

/-- Per-program HWX binding soundness: `validateCompiledTileProgram` guarantees `parsedInfo = p.compiled.info`,
    `parsedInfo.target = prog.graph.target`, `verifyHwxTasksWithFootprints` succeeds, and for every
    valid input tensor `xs` (meeting `needsInputNeNorm` / W-strip non-NaN if applicable),
    `Machine.runProgram` and EVERY valid concurrent trace `runProgramConcurrent` evaluate bit-for-bit
    to `tileDesc.eval` at `packedOutOffset`. -/
private theorem validateCompiledTileProgram_sound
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

private theorem validateAllTilePrograms_sound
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

private theorem validateAllTiles_getElem
    {fullDesc : MultiDagAneDesc} {programs : Array CompiledTileProgram}
    {tileDescs : Array MultiDagAneDesc} {fullOutH fullOutW : Nat} :
    ∀ {tiles : List TilePlacement},
      validateAllTiles fullDesc programs tileDescs fullOutH fullOutW tiles = .ok () →
      ∀ k (hk : k < tiles.length),
        validateOneTile fullDesc programs tileDescs fullOutH fullOutW tiles[k] = .ok ()
  | [], _, _, hk => by cases hk
  | t :: rest, hVal, k, hk => by
    unfold validateAllTiles at hVal
    obtain ⟨⟨⟩, hOne, hRest⟩ := except_bind_ok hVal
    cases k with
    | zero => exact hOne
    | succ k' => exact validateAllTiles_getElem hRest k' (Nat.lt_of_succ_lt_succ hk)

private def TileStepSound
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

private theorem runTiledConcurrentStep_sound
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
    refine ⟨acc, hSz, by unfold runTiledConcurrentStep; simp [hGe], fun oi ch r col tj hCont => ?_⟩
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
    unfold runTiledConcurrentStep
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

private theorem tileInput_cast_props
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

private theorem validateTiled_oneStep_pixel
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

/-- Factored single-tile concurrent step soundness helper (keeps heartbeat usage well below default). -/
private theorem validateTiled_oneStep_concurrent
    {prog : AneProgram} {fullDesc : MultiDagAneDesc} {tiled : SpatialTiledProgram}
    {tileDescsList : List MultiDagAneDesc}
    (hFullValid : fullDesc.Valid)
    (hFullNoSt : fullDesc.staticInputs.isEmpty = true)
    (hFullInSz : fullDesc.runtimeInputs.size = 1)
    (hFullOutsHW : ∀ o ∈ fullDesc.outputs.toList, o.dims.h = tiled.output.h ∧ o.dims.w = tiled.output.w)
    (hDescsLen : tileDescsList.length = tiled.programs.size)
    (hEachProg : ∀ k (hk : k < tiled.programs.size),
      validateCompiledTileProgram prog fullDesc k (tiled.programs[k]'hk) = .ok (tileDescsList[k]'(hDescsLen.symm ▸ hk)))
    (hEachTile : ∀ k (hk : k < tiled.tiles.size),
      validateOneTile fullDesc tiled.programs tileDescsList.toArray tiled.output.h tiled.output.w (tiled.tiles[k]'hk) = .ok ())
    (tileFps : Fin tiled.programs.size → Array VerifiedTaskFootprint)
    (hTileFps : ∀ pi : Fin tiled.programs.size, ∃ summary,
      verifyHwxTasksWithFootprints (tiled.programs[pi]'pi.isLt).compiled.hwx
        (tiled.programs[pi]'pi.isLt).compiled.info true = .ok (summary, tileFps pi))
    (fullXs : fullDesc.Inputs)
    (hNorm : fullDesc.needsInputNeNorm = true →
      ∀ (ii : Fin fullDesc.runtimeInputs.size)
        (ch : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.c) (r : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.h)
        (col : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.w),
        neNorm (fullXs ii ch r col) = fullXs ii ch r col)
    (hNonNaN : (∃ p ∈ tiled.programs.toList, p.aneProgram.stripAxis = 3 ∧ p.aneProgram.stripCount > 1) →
      ∀ (ii : Fin fullDesc.runtimeInputs.size)
        (ch : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.c) (r : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.h)
        (col : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.w),
        isF16NaN (fullXs ii ch r col) = false)
    (ti : Fin tiled.tiles.size)
    (tr : List MicroOp) (hIdx : (tiled.tiles[ti]'ti.isLt).programIdx < tiled.programs.size) (stEnd : ConcState)
    (hTr : ConcTrace (tileFps ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩) initConcState tr stEnd)
    (hDone : allDone (tileFps ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩).size stEnd) :
    TileStepSound (fullDesc.runtimeInputs[0]'(hFullInSz.symm ▸ Nat.zero_lt_one)).dims fullDesc.outputs tiled
      (surfaceOf (fullDesc.runtimeInputs[0]'(hFullInSz.symm ▸ Nat.zero_lt_one)).dims (fullXs ⟨0, hFullInSz.symm ▸ Nat.zero_lt_one⟩))
      (fun oi => fullDesc.eval hFullValid fullXs oi) (tiled.tiles[ti]'ti.isLt) tr := by
  let fullInD := (fullDesc.runtimeInputs[0]'(hFullInSz.symm ▸ Nat.zero_lt_one)).dims
  let fullInSurf := surfaceOf fullInD (fullXs ⟨0, hFullInSz.symm ▸ Nat.zero_lt_one⟩)
  let pi : Fin tiled.programs.size := ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩
  let p := tiled.programs[pi]'pi.isLt
  let t := tiled.tiles[ti]'ti.isLt
  let td := tileDescsList[pi.val]'(hDescsLen.symm ▸ pi.isLt)
  have hPiVal : validateCompiledTileProgram prog fullDesc pi.val p = .ok td := hEachProg pi.val pi.isLt
  obtain ⟨_, _, _, _, _, _, hTdExt, hTdNoSt, hTdInSz, hTdInId, hTdInDims, hTdOuts, hTdNorm,
          parsedInfo, summary, fps, hParsed, hInfoEq, _, hVer, hExec⟩ :=
    validateCompiledTileProgram_sound hFullNoSt hFullInSz hPiVal
  subst hInfoEq
  have hFpsEq : fps = tileFps pi := by
    obtain ⟨_, hV2⟩ := hTileFps pi
    exact congrArg Prod.snd (ok_eq_of_eq_ok hVer hV2)
  subst hFpsEq
  have hTileValid : td.Valid := extractMultiDagAne_valid hTdExt
  let tileInTen : Tensor UInt16 (td.runtimeInputs[0]'(hTdInSz.symm ▸ Nat.zero_lt_one)).dims :=
    hTdInDims.symm ▸ extractTileInputTensor fullInD (fullXs ⟨0, hFullInSz.symm ▸ Nat.zero_lt_one⟩) t.inY0 t.inX0 p.inH p.inW
  let tileXs : td.Inputs := fun ii =>
    have h0 : ii = ⟨0, hTdInSz.symm ▸ Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp (hTdInSz ▸ ii.isLt))
    h0 ▸ tileInTen
  obtain ⟨hTileXs0, hSurfEq, hLiftP⟩ := tileInput_cast_props hFullInSz hTdInSz hTdInDims fullXs
  have hTileNorm : td.needsInputNeNorm = true →
      ∀ (ii : Fin td.runtimeInputs.size)
        (ch : Fin (td.runtimeInputs[ii]'ii.isLt).dims.c) (r : Fin (td.runtimeInputs[ii]'ii.isLt).dims.h)
        (col : Fin (td.runtimeInputs[ii]'ii.isLt).dims.w),
        neNorm (tileXs ii ch r col) = tileXs ii ch r col :=
    fun hTN => hLiftP (fun x => neNorm x = x) rfl (hNorm (hTdNorm ▸ hTN))
  have hTileNonNaN : p.aneProgram.stripAxis = 3 → p.aneProgram.stripCount > 1 →
      ∀ (ii : Fin td.runtimeInputs.size)
        (ch : Fin (td.runtimeInputs[ii]'ii.isLt).dims.c) (r : Fin (td.runtimeInputs[ii]'ii.isLt).dims.h)
        (col : Fin (td.runtimeInputs[ii]'ii.isLt).dims.w),
        isF16NaN (tileXs ii ch r col) = false :=
    fun hAx hCnt => hLiftP (fun x => isF16NaN x = false) rfl
      (hNonNaN ⟨p, Array.getElem_mem_toList pi.isLt, hAx, hCnt⟩)
  obtain ⟨yTile, _, hRunConc, hOutElem⟩ := hExec tileXs hTileNorm hTileNonNaN
  have hTileOk := hEachTile ti.val ti.isLt
  have hProgAt : tiled.programs[t.programIdx]? = some p := Array.getElem?_eq_getElem hIdx
  have hDescAt : tileDescsList.toArray[t.programIdx]? = some td := by
    rw [Array.getElem?_eq_getElem (by rw [List.size_toArray, hDescsLen]; exact hIdx)]
    rfl
  obtain ⟨_, _, hCropY, hCropX, hEvalEq⟩ := validateOneTile_eval_sound
    hFullValid hTileValid hFullNoSt hTdNoSt hFullInSz hTdInSz hProgAt hDescAt hTdInId hTdInDims hTdOuts hFullOutsHW
    hTileOk fullXs tileXs hTileXs0
  have hRunTile : runProgramConcurrent p.compiled.hwx p.compiled.info
      #[extractTileInputSurface fullInD fullInSurf t.inY0 t.inX0 p.inH p.inW] tr = .ok #[yTile] := by
    rw [← hSurfEq]; exact hRunConc tr stEnd hTr hDone
  exact ⟨p, p.compiled.info, yTile, hProgAt, hParsed, hRunTile, hCropY, hCropX,
    fun oi ch r col hCont hOi hChT hYT hXT =>
      validateTiled_oneStep_pixel hFullValid hTileValid hTdOuts hCropY hCropX fullXs tileXs
        hOutElem hEvalEq oi ch r col hCont hOi hChT hYT hXT⟩

private theorem validateSpatialTiledProgram_extract
    {prog : AneProgram} {tiled : SpatialTiledProgram}
    (hVal : validateSpatialTiledProgram prog tiled = .ok ()) :
    ∃ (fullDesc : MultiDagAneDesc) (tileDescsList : List MultiDagAneDesc),
      extractMultiDagAne? prog = some fullDesc ∧
      fullDesc.staticInputs.isEmpty = true ∧
      fullDesc.runtimeInputs.size = 1 ∧
      (∀ o ∈ fullDesc.outputs.toList, o.dims.h = tiled.output.h ∧ o.dims.w = tiled.output.w) ∧
      (∀ (i j : Fin tiled.tiles.size), i.val ≠ j.val →
        ∀ y x, !(rectContains tiled.tiles[i] y x && rectContains tiled.tiles[j] y x) = true) ∧
      (∀ (y : Fin tiled.output.h) (x : Fin tiled.output.w),
        ∃ ti : Fin tiled.tiles.size, rectContains tiled.tiles[ti] y.val x.val = true) ∧
      ∃ (hLen : tileDescsList.length = tiled.programs.size),
        (∀ k (hk : k < tiled.programs.size),
          validateCompiledTileProgram prog fullDesc k tiled.programs[k] = .ok (tileDescsList[k]'(hLen.symm ▸ hk))) ∧
        (∀ k (hk : k < tiled.tiles.size),
          validateOneTile fullDesc tiled.programs tileDescsList.toArray tiled.output.h tiled.output.w tiled.tiles[k] = .ok ()) := by
  unfold validateSpatialTiledProgram at hVal
  have h1 := except_ite_throw_ok hVal
  have h2 := except_ite_throw_ok h1.2
  have h3 := except_ite_throw_ok h2.2
  obtain ⟨⟨⟩, _, h3b⟩ := except_bind_ok h3.2
  cases hExt : extractMultiDagAne? prog with
  | none => rw [hExt] at h3b; cases h3b
  | some fullDesc =>
    rw [hExt] at h3b; have h3c := except_bind_pure_ok h3b
    have h4 := except_ite_throw_ok h3c
    have h4s := except_ite_throw_ok h4.2
    have h5 := except_ite_throw_ok h4s.2
    have hFullInSz' : fullDesc.inputs.size = 1 := by
      have := h4.1; simp only [bne_eq_false_iff_eq] at this; exact this
    have hFullNoSt : fullDesc.staticInputs.isEmpty = true := by
      have := h4s.1; simp only [Bool.not_eq_false'] at this; exact this
    have hFullRt : fullDesc.runtimeInputs = fullDesc.inputs := runtimeDagInputs_eq_of_static_empty hFullNoSt
    have hFullInSz : fullDesc.runtimeInputs.size = 1 := by rw [hFullRt]; exact hFullInSz'
    have hFullIn0 : fullDesc.inputs[0]? = some (fullDesc.inputs[0]'(by omega)) :=
      Array.getElem?_eq_getElem (by omega)
    have h5b := h5.2
    rw [hFullIn0] at h5b; have h5b := except_bind_pure_ok h5b
    have h6 := except_ite_throw_ok h5b
    obtain ⟨totalOutC, hFullOutsSp, hAfterSp⟩ := except_bind_ok h6.2
    have h7 := except_ite_throw_ok hAfterSp
    obtain ⟨⟨⟩, hPart, hAfterPart⟩ := except_bind_ok h7.2
    obtain ⟨tileDescsList, hProgsOk, hTilesOk⟩ := except_bind_ok hAfterPart
    have hFullOutsHW := validateFullOutputsSpatial_sound hFullOutsSp
    obtain ⟨_, hDisj, hCover⟩ := validateOutputPartition_sound hPart
    obtain ⟨hDescsLen, hEachProg0⟩ := validateAllTilePrograms_sound hProgsOk
    have hDescsLen' : tileDescsList.length = tiled.programs.size := by simpa using hDescsLen
    have hEachTile0 := validateAllTiles_getElem hTilesOk
    refine ⟨fullDesc, tileDescsList, rfl, hFullNoSt, hFullInSz, hFullOutsHW, hDisj, hCover, hDescsLen', ?_, ?_⟩
    · intro k hk
      have hAt : tiled.programs.toList[k]'(by simpa using hk) = tiled.programs[k] := rfl
      rw [← hAt]
      simpa only [Nat.zero_add] using hEachProg0 k (by simpa using hk)
    · intro k hk
      have hAt : tiled.tiles.toList[k]'(by simpa using hk) = tiled.tiles[k] := rfl
      rw [← hAt]
      exact hEachTile0 k (by simpa using hk)

private theorem validateSpatialTiledProgram_runCore
    {prog : AneProgram} {tiled : SpatialTiledProgram} {fullDesc : MultiDagAneDesc}
    {tileDescsList : List MultiDagAneDesc}
    (hFullValid : fullDesc.Valid) (hFullNoSt : fullDesc.staticInputs.isEmpty = true)
    (hFullInSz : fullDesc.runtimeInputs.size = 1)
    (hFullOutsHW : ∀ o ∈ fullDesc.outputs.toList, o.dims.h = tiled.output.h ∧ o.dims.w = tiled.output.w)
    (hDisj : ∀ (i j : Fin tiled.tiles.size), i.val ≠ j.val →
      ∀ y x, !(rectContains (tiled.tiles[i]'i.isLt) y x && rectContains (tiled.tiles[j]'j.isLt) y x) = true)
    (hCover : ∀ (y : Fin tiled.output.h) (x : Fin tiled.output.w),
      ∃ ti : Fin tiled.tiles.size, rectContains (tiled.tiles[ti]'ti.isLt) y.val x.val = true)
    (hDescsLen' : tileDescsList.length = tiled.programs.size)
    (hEachProg : ∀ k (hk : k < tiled.programs.size),
      validateCompiledTileProgram prog fullDesc k (tiled.programs[k]'hk) = .ok (tileDescsList[k]'(hDescsLen'.symm ▸ hk)))
    (hEachTile : ∀ k (hk : k < tiled.tiles.size),
      validateOneTile fullDesc tiled.programs tileDescsList.toArray tiled.output.h tiled.output.w (tiled.tiles[k]'hk) = .ok ())
    (tileFps : Fin tiled.programs.size → Array VerifiedTaskFootprint)
    (hTileFps : ∀ pi : Fin tiled.programs.size, ∃ summary,
      verifyHwxTasksWithFootprints (tiled.programs[pi]'pi.isLt).compiled.hwx
        (tiled.programs[pi]'pi.isLt).compiled.info true = .ok (summary, tileFps pi))
    (fXs : fullDesc.Inputs)
    (hN : fullDesc.needsInputNeNorm = true →
      ∀ (ii : Fin fullDesc.runtimeInputs.size) (ch : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.c)
        (r : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.h) (col : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.w),
        neNorm (fXs ii ch r col) = fXs ii ch r col)
    (hNN : (∃ p ∈ tiled.programs.toList, p.aneProgram.stripAxis = 3 ∧ p.aneProgram.stripCount > 1) →
      ∀ (ii : Fin fullDesc.runtimeInputs.size) (ch : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.c)
        (r : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.h) (col : Fin (fullDesc.runtimeInputs[ii]'ii.isLt).dims.w),
        isF16NaN (fXs ii ch r col) = false)
    (tileTraces : Fin tiled.tiles.size → List MicroOp)
    (hTraces : ∀ ti : Fin tiled.tiles.size,
      ∃ (hIdx : (tiled.tiles[ti]'ti.isLt).programIdx < tiled.programs.size) (stEnd : ConcState),
        ConcTrace (tileFps ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩) initConcState (tileTraces ti) stEnd ∧
        allDone (tileFps ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩).size stEnd) :
    let fullInD := (fullDesc.runtimeInputs[0]'(by omega)).dims
    let fullInSurf := surfaceOf fullInD (fXs ⟨0, by omega⟩)
    ∃ (outSurfs : Array (Machine.Surface UInt16)) (hOutSz : outSurfs.size = fullDesc.outputs.size),
      runTiledConcurrent fullInD fullDesc.outputs tiled fullInSurf tileTraces = .ok outSurfs ∧
      ∀ (oi : Fin fullDesc.outputs.size)
        (ch : Fin (fullDesc.outputs[oi]'oi.isLt).dims.c) (r : Fin (fullDesc.outputs[oi]'oi.isLt).dims.h)
        (col : Fin (fullDesc.outputs[oi]'oi.isLt).dims.w),
        elem (fullDesc.outputs[oi]'oi.isLt).dims (outSurfs[oi.val]'(hOutSz.symm ▸ oi.isLt)) ch r col =
          some (fullDesc.eval hFullValid fXs oi ch r col) := by
  have hStepOk : ∀ (ti : Fin tiled.tiles.size),
      TileStepSound (fullDesc.runtimeInputs[0]'(by omega)).dims fullDesc.outputs tiled
        (surfaceOf (fullDesc.runtimeInputs[0]'(by omega)).dims (fXs ⟨0, by omega⟩))
        (fun oi => fullDesc.eval hFullValid fXs oi) (tiled.tiles[ti]'ti.isLt) (tileTraces ti) := fun ti => by
    rcases hTraces ti with ⟨hIdx, stEnd, hTr, hDone⟩
    exact validateTiled_oneStep_concurrent hFullValid hFullNoSt hFullInSz hFullOutsHW hDescsLen'
      hEachProg hEachTile tileFps hTileFps fXs hN hNN ti (tileTraces ti) hIdx stEnd hTr hDone
  unfold runTiledConcurrent
  obtain ⟨outSurfs, hOutSz, hLoopRun, hOutCov⟩ :=
    runTiledConcurrentStep_sound (fun oi => fullDesc.eval hFullValid fXs oi) hDisj hStepOk 0
      (Array.ofFn fun oi : Fin fullDesc.outputs.size => Array.replicate (surfSpan (fullDesc.outputs[oi]'oi.isLt).dims / 2) none)
      Array.size_ofFn (fun _ _ _ _ _ hlt => absurd hlt (Nat.not_lt_zero _))
  refine ⟨outSurfs, hOutSz, hLoopRun, fun oi ch r col => ?_⟩
  have hHW := hFullOutsHW (fullDesc.outputs[oi]'oi.isLt) (Array.getElem_mem_toList oi.isLt)
  obtain ⟨tj, hCont⟩ := hCover ⟨r.val, hHW.1 ▸ r.isLt⟩ ⟨col.val, hHW.2 ▸ col.isLt⟩
  exact hOutCov oi ch r col tj hCont

/-- End-to-End 2D Spatial Tiling Concurrent Soundness for `validateSpatialTiledProgram`:
    whenever `validateSpatialTiledProgram prog tiled = .ok ()`,
    1. `prog` is guaranteed to lie in `MultiDagAneProgram` with 1 input and ≥ 1 outputs,
    2. every unique compiled tile program `p` parses via `validateHwx p.compiled.hwx = .ok p.compiled.info`
       with `p.compiled.info.target = prog.graph.target` and passes `verifyHwxTasksWithFootprints`,
    3. for EVERY full-frame input `fullXs` (satisfying `neNorm` when `needsInputNeNorm = true`,
       and non-NaN if any tile program uses W-stripping) and EVERY family of valid complete
       per-tile concurrent hardware traces `tileTraces`, `runTiledConcurrent` succeeds and
       produces the EXACT bit-for-bit `UInt16` output of `multiDagAneSem prog hDag fullXs` at
       EVERY logical output `oi` and EVERY pixel `(ch, r, col)`. -/
theorem validateSpatialTiledProgram_e2e_concurrent_sound
    {prog : AneProgram} {tiled : SpatialTiledProgram}
    (hVal : validateSpatialTiledProgram prog tiled = .ok ()) :
    ∃ (hDag : MultiDagAneProgram prog)
      (hInSz : (multiDagAneDesc prog hDag).runtimeInputs.size = 1)
      (tileFps : Fin tiled.programs.size → Array VerifiedTaskFootprint),
      (∀ pi : Fin tiled.programs.size,
        ∃ summary,
          validateHwx (tiled.programs[pi]'pi.isLt).compiled.hwx = .ok (tiled.programs[pi]'pi.isLt).compiled.info ∧
          (tiled.programs[pi]'pi.isLt).compiled.info.target = prog.graph.target ∧
          verifyHwxTasksWithFootprints (tiled.programs[pi]'pi.isLt).compiled.hwx
            (tiled.programs[pi]'pi.isLt).compiled.info true = .ok (summary, tileFps pi)) ∧
      ∀ (fullXs : (multiDagAneDesc prog hDag).Inputs),
        ((multiDagAneDesc prog hDag).needsInputNeNorm = true →
          ∀ (ii : Fin (multiDagAneDesc prog hDag).runtimeInputs.size)
            (ch : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.c)
            (r : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.h)
            (col : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.w),
            neNorm (fullXs ii ch r col) = fullXs ii ch r col) →
        ((∃ p ∈ tiled.programs.toList, p.aneProgram.stripAxis = 3 ∧ p.aneProgram.stripCount > 1) →
          ∀ (ii : Fin (multiDagAneDesc prog hDag).runtimeInputs.size)
            (ch : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.c)
            (r : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.h)
            (col : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.w),
            isF16NaN (fullXs ii ch r col) = false) →
        ∀ (tileTraces : Fin tiled.tiles.size → List MicroOp),
          (∀ ti : Fin tiled.tiles.size,
            ∃ (hIdx : (tiled.tiles[ti]'ti.isLt).programIdx < tiled.programs.size) (stEnd : ConcState),
              ConcTrace (tileFps ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩) initConcState (tileTraces ti) stEnd ∧
              allDone (tileFps ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩).size stEnd) →
          let desc := multiDagAneDesc prog hDag
          let fullInD := (desc.runtimeInputs[0]'(by simpa [desc] using hInSz.symm ▸ Nat.zero_lt_one)).dims
          let fullInSurf := surfaceOf fullInD (fullXs ⟨0, hInSz.symm ▸ Nat.zero_lt_one⟩)
          ∃ (outSurfs : Array (Machine.Surface UInt16)) (hOutSz : outSurfs.size = desc.outputs.size),
            runTiledConcurrent fullInD desc.outputs tiled fullInSurf tileTraces = .ok outSurfs ∧
            ∀ (oi : Fin desc.outputs.size)
              (ch : Fin (desc.outputs[oi]'oi.isLt).dims.c) (r : Fin (desc.outputs[oi]'oi.isLt).dims.h)
              (col : Fin (desc.outputs[oi]'oi.isLt).dims.w),
              elem (desc.outputs[oi]'oi.isLt).dims (outSurfs[oi.val]'(hOutSz.symm ▸ oi.isLt)) ch r col =
                some (desc.eval (multiDagAneDesc_valid prog hDag) fullXs oi ch r col) := by
  obtain ⟨fullDesc, tileDescsList, hExt, hFullNoSt, hFullInSz, hFullOutsHW, hDisj, hCover, hDescsLen', hEachProg, hEachTile⟩ :=
    validateSpatialTiledProgram_extract hVal
  have hDag : MultiDagAneProgram prog := by simp [MultiDagAneProgram, hExt]
  have hDescEq : multiDagAneDesc prog hDag = fullDesc := by simp [multiDagAneDesc, hExt]
  have hProgFacts : ∀ pi : Fin tiled.programs.size,
      ∃ sf : TaskVerifySummary × Array VerifiedTaskFootprint,
        validateHwx (tiled.programs[pi]'pi.isLt).compiled.hwx = .ok (tiled.programs[pi]'pi.isLt).compiled.info ∧
        (tiled.programs[pi]'pi.isLt).compiled.info.target = prog.graph.target ∧
        verifyHwxTasksWithFootprints (tiled.programs[pi]'pi.isLt).compiled.hwx
          (tiled.programs[pi]'pi.isLt).compiled.info true = .ok sf := by
    intro pi
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, parsedInfo, summary, fps, hParsed, hInfoEq, hHwxTgt, hVer, _⟩ :=
      validateCompiledTileProgram_sound hFullNoSt hFullInSz (hEachProg pi.val pi.isLt)
    subst hInfoEq
    exact ⟨(summary, fps), hParsed, hHwxTgt, hVer⟩
  let tileSum : Fin tiled.programs.size → TaskVerifySummary := fun pi => (hProgFacts pi).choose.1
  let tileFps : Fin tiled.programs.size → Array VerifiedTaskFootprint := fun pi => (hProgFacts pi).choose.2
  have hTileFps : ∀ pi : Fin tiled.programs.size, ∃ summary,
      verifyHwxTasksWithFootprints (tiled.programs[pi]'pi.isLt).compiled.hwx
        (tiled.programs[pi]'pi.isLt).compiled.info true = .ok (summary, tileFps pi) :=
    fun pi => ⟨tileSum pi, (hProgFacts pi).choose_spec.2.2⟩
  refine ⟨hDag, by simpa [hDescEq] using hFullInSz, tileFps, ?_, ?_⟩
  · intro pi
    rcases (hProgFacts pi).choose_spec with ⟨hP, hTgt, hV⟩
    exact ⟨tileSum pi, hP, hTgt, hV⟩
  · intro fullXs hNorm hNonNaN tileTraces hTraces
    have hTransport : ∀ (d : MultiDagAneDesc) (hD : d = fullDesc) (hVd : d.Valid) (hISz : d.runtimeInputs.size = 1)
        (dXs : d.Inputs)
        (hN : d.needsInputNeNorm = true →
          ∀ (ii : Fin d.runtimeInputs.size) (ch : Fin (d.runtimeInputs[ii]'ii.isLt).dims.c)
            (r : Fin (d.runtimeInputs[ii]'ii.isLt).dims.h) (col : Fin (d.runtimeInputs[ii]'ii.isLt).dims.w),
            neNorm (dXs ii ch r col) = dXs ii ch r col)
        (hNN : (∃ p ∈ tiled.programs.toList, p.aneProgram.stripAxis = 3 ∧ p.aneProgram.stripCount > 1) →
          ∀ (ii : Fin d.runtimeInputs.size) (ch : Fin (d.runtimeInputs[ii]'ii.isLt).dims.c)
            (r : Fin (d.runtimeInputs[ii]'ii.isLt).dims.h) (col : Fin (d.runtimeInputs[ii]'ii.isLt).dims.w),
            isF16NaN (dXs ii ch r col) = false),
        let fullInD := (d.runtimeInputs[0]'(by omega)).dims
        let fullInSurf := surfaceOf fullInD (dXs ⟨0, by omega⟩)
        ∃ (outSurfs : Array (Machine.Surface UInt16)) (hOutSz : outSurfs.size = d.outputs.size),
          runTiledConcurrent fullInD d.outputs tiled fullInSurf tileTraces = .ok outSurfs ∧
          ∀ (oi : Fin d.outputs.size)
            (ch : Fin (d.outputs[oi]'oi.isLt).dims.c) (r : Fin (d.outputs[oi]'oi.isLt).dims.h)
            (col : Fin (d.outputs[oi]'oi.isLt).dims.w),
            elem (d.outputs[oi]'oi.isLt).dims (outSurfs[oi.val]'(hOutSz.symm ▸ oi.isLt)) ch r col =
              some (d.eval hVd dXs oi ch r col) := by
      rintro _ rfl hVd _ dXs hN hNN
      exact validateSpatialTiledProgram_runCore hVd hFullNoSt hFullInSz hFullOutsHW hDisj hCover hDescsLen'
        hEachProg hEachTile tileFps hTileFps dXs hN hNN tileTraces hTraces
    exact hTransport (multiDagAneDesc prog hDag) hDescEq (multiDagAneDesc_valid prog hDag)
      (by simpa [hDescEq] using hFullInSz) fullXs hNorm hNonNaN

/-- Direct end-to-end concurrent soundness theorem for the sealed `VerifiedTiled` certificate
    (proving the frozen specification `Vane.Spec.S_verifyTiled_e2e_concurrent`). -/
theorem verifyTiled_e2e_concurrent_sound : Vane.Spec.S_verifyTiled_e2e_concurrent := by
  intro vt hProg
  obtain ⟨hDag, hInSz, tileFps, hProgFps, hSem⟩ :=
    validateSpatialTiledProgram_e2e_concurrent_sound vt.valid
  have hEq : hDag = hProg := Subsingleton.elim _ _
  subst hEq
  exact ⟨hInSz, tileFps, hProgFps, hSem⟩

/-- Unfolded monomorphic form of `verifyTiled_e2e_concurrent_sound`
    (registered in `Test/Audit.lean`). -/
theorem s_verifyTiled_e2e_concurrent_unfolded :
    ∀ (vt : VerifiedTiled) (hProg : MultiDagAneProgram vt.prog),
      ∃ (hInSz : (multiDagAneDesc vt.prog hProg).runtimeInputs.size = 1)
        (tileFps : Fin vt.tiled.programs.size → Array VerifiedTaskFootprint),
        (∀ pi : Fin vt.tiled.programs.size,
          ∃ summary,
            validateHwx (vt.tiled.programs[pi]'pi.isLt).compiled.hwx =
              .ok (vt.tiled.programs[pi]'pi.isLt).compiled.info ∧
            (vt.tiled.programs[pi]'pi.isLt).compiled.info.target = vt.prog.graph.target ∧
            verifyHwxTasksWithFootprints (vt.tiled.programs[pi]'pi.isLt).compiled.hwx
              (vt.tiled.programs[pi]'pi.isLt).compiled.info true = .ok (summary, tileFps pi)) ∧
        ∀ (xs : MultiDagAneInputs vt.prog hProg),
          ((multiDagAneDesc vt.prog hProg).needsInputNeNorm = true →
            ∀ (ii : Fin (multiDagAneDesc vt.prog hProg).runtimeInputs.size)
              (ch : Fin ((multiDagAneDesc vt.prog hProg).runtimeInputs[ii]'ii.isLt).dims.c)
              (r : Fin ((multiDagAneDesc vt.prog hProg).runtimeInputs[ii]'ii.isLt).dims.h)
              (col : Fin ((multiDagAneDesc vt.prog hProg).runtimeInputs[ii]'ii.isLt).dims.w),
              neNorm (xs ii ch r col) = xs ii ch r col) →
          ((∃ p ∈ vt.tiled.programs.toList, p.aneProgram.stripAxis = 3 ∧ p.aneProgram.stripCount > 1) →
            ∀ (ii : Fin (multiDagAneDesc vt.prog hProg).runtimeInputs.size)
              (ch : Fin ((multiDagAneDesc vt.prog hProg).runtimeInputs[ii]'ii.isLt).dims.c)
              (r : Fin ((multiDagAneDesc vt.prog hProg).runtimeInputs[ii]'ii.isLt).dims.h)
              (col : Fin ((multiDagAneDesc vt.prog hProg).runtimeInputs[ii]'ii.isLt).dims.w),
              isF16NaN (xs ii ch r col) = false) →
          ∀ (tileTraces : Fin vt.tiled.tiles.size → List MicroOp),
            (∀ ti : Fin vt.tiled.tiles.size,
              ∃ (hIdx : (vt.tiled.tiles[ti]'ti.isLt).programIdx < vt.tiled.programs.size) (stEnd : ConcState),
                ConcTrace (tileFps ⟨(vt.tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩) initConcState (tileTraces ti) stEnd ∧
                allDone (tileFps ⟨(vt.tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩).size stEnd) →
            let fullInD := ((multiDagAneDesc vt.prog hProg).runtimeInputs[0]'(hInSz.symm ▸ Nat.zero_lt_one)).dims
            let fullInSurf := surfaceOf fullInD (xs ⟨0, hInSz.symm ▸ Nat.zero_lt_one⟩)
            ∃ (outSurfs : Array (Machine.Surface UInt16))
              (hOutSz : outSurfs.size = (multiDagAneOuts vt.prog hProg).size),
              runTiledConcurrent fullInD (multiDagAneOuts vt.prog hProg) vt.tiled fullInSurf tileTraces = .ok outSurfs ∧
              ∀ (oi : Fin (multiDagAneOuts vt.prog hProg).size)
                (ch : Fin ((multiDagAneOuts vt.prog hProg)[oi]'oi.isLt).dims.c)
                (r : Fin ((multiDagAneOuts vt.prog hProg)[oi]'oi.isLt).dims.h)
                (col : Fin ((multiDagAneOuts vt.prog hProg)[oi]'oi.isLt).dims.w),
                elem ((multiDagAneOuts vt.prog hProg)[oi]'oi.isLt).dims
                  (outSurfs[oi.val]'(hOutSz.symm ▸ oi.isLt)) ch r col =
                  some (multiDagAneSem vt.prog hProg xs oi ch r col) :=
  verifyTiled_e2e_concurrent_sound

/-- End-to-end concurrent soundness for `compileVerifiedSpatialTiledAneProgram`. -/
theorem compileVerifiedSpatialTiledAneProgram_sound
    {prog : AneProgram} {mode : SpatialTileMode} {stripMode : StripMode} {allowW : Bool}
    {vt : VerifiedTiled}
    (hComp : compileVerifiedSpatialTiledAneProgram prog mode stripMode allowW = .ok vt) :
    vt.prog = prog ∧
    ∃ (hDag : MultiDagAneProgram prog)
      (hInSz : (multiDagAneDesc prog hDag).runtimeInputs.size = 1)
      (tileFps : Fin vt.tiled.programs.size → Array VerifiedTaskFootprint),
      (∀ pi : Fin vt.tiled.programs.size,
        ∃ summary,
          validateHwx (vt.tiled.programs[pi]'pi.isLt).compiled.hwx =
            .ok (vt.tiled.programs[pi]'pi.isLt).compiled.info ∧
          (vt.tiled.programs[pi]'pi.isLt).compiled.info.target = prog.graph.target ∧
          verifyHwxTasksWithFootprints (vt.tiled.programs[pi]'pi.isLt).compiled.hwx
            (vt.tiled.programs[pi]'pi.isLt).compiled.info true = .ok (summary, tileFps pi)) ∧
      ∀ (fullXs : MultiDagAneInputs prog hDag),
        ((multiDagAneDesc prog hDag).needsInputNeNorm = true →
          ∀ (ii : Fin (multiDagAneDesc prog hDag).runtimeInputs.size)
            (ch : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.c)
            (r : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.h)
            (col : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.w),
            neNorm (fullXs ii ch r col) = fullXs ii ch r col) →
        ((∃ p ∈ vt.tiled.programs.toList, p.aneProgram.stripAxis = 3 ∧ p.aneProgram.stripCount > 1) →
          ∀ (ii : Fin (multiDagAneDesc prog hDag).runtimeInputs.size)
            (ch : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.c)
            (r : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.h)
            (col : Fin ((multiDagAneDesc prog hDag).runtimeInputs[ii]'ii.isLt).dims.w),
            isF16NaN (fullXs ii ch r col) = false) →
        ∀ (tileTraces : Fin vt.tiled.tiles.size → List MicroOp),
          (∀ ti : Fin vt.tiled.tiles.size,
            ∃ (hIdx : (vt.tiled.tiles[ti]'ti.isLt).programIdx < vt.tiled.programs.size) (stEnd : ConcState),
              ConcTrace (tileFps ⟨(vt.tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩) initConcState (tileTraces ti) stEnd ∧
              allDone (tileFps ⟨(vt.tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩).size stEnd) →
          let fullInD := ((multiDagAneDesc prog hDag).runtimeInputs[0]'(hInSz.symm ▸ Nat.zero_lt_one)).dims
          let fullInSurf := surfaceOf fullInD (fullXs ⟨0, hInSz.symm ▸ Nat.zero_lt_one⟩)
          ∃ (outSurfs : Array (Machine.Surface UInt16))
            (hOutSz : outSurfs.size = (multiDagAneOuts prog hDag).size),
            runTiledConcurrent fullInD (multiDagAneOuts prog hDag) vt.tiled fullInSurf tileTraces = .ok outSurfs ∧
            ∀ (oi : Fin (multiDagAneOuts prog hDag).size)
              (ch : Fin ((multiDagAneOuts prog hDag)[oi]'oi.isLt).dims.c)
              (r : Fin ((multiDagAneOuts prog hDag)[oi]'oi.isLt).dims.h)
              (col : Fin ((multiDagAneOuts prog hDag)[oi]'oi.isLt).dims.w),
              elem ((multiDagAneOuts prog hDag)[oi]'oi.isLt).dims
                (outSurfs[oi.val]'(hOutSz.symm ▸ oi.isLt)) ch r col =
                some (multiDagAneSem prog hDag fullXs oi ch r col) := by
  have hProgEq : vt.prog = prog := compileVerifiedSpatialTiledAneProgram_ok hComp
  refine ⟨hProgEq, ?_⟩
  clear hComp
  subst hProgEq
  exact validateSpatialTiledProgram_e2e_concurrent_sound vt.valid

/-- Unbroken CoreIR → `dce` → `viewSimplify` → `lowerCoreToAne` → `verifyAndSealTiled` → 2D
    Spatially Tiled Concurrent HWX Soundness (proving `Vane.Spec.S_e2e_core_to_tiled_concurrent`). -/
theorem e2e_core_to_tiled_concurrent_sound : Vane.Spec.S_e2e_core_to_tiled_concurrent := by
  intro g0 fuel opts aneProg tiled vt hwf0 g2 hLower hSeal
  have hVt := verifyAndSealTiled_ok hSeal
  have hValidTiled : validateSpatialTiledProgram aneProg tiled = .ok () := by
    rw [← hVt.1, ← hVt.2]; exact vt.valid
  have hCore : MultiCoreDagGraph g2 := lowerCoreToAne_strict_multiCoreDag g2 opts aneProg hLower
  obtain ⟨hDag, hOutSz, hDims, hNormImpl, hLowerSem⟩ :=
    lowerCoreToAne_multi_sound g2 opts aneProg hCore hLower
  obtain ⟨fullDesc, _, hFullExt, hFullNoSt, _, _, _, _, _, _, _⟩ :=
    validateSpatialTiledProgram_extract hValidTiled
  have hFullDescEq : multiDagAneDesc aneProg hDag = fullDesc := by simp [multiDagAneDesc, hFullExt]
  have hNoSt : (multiDagAneDesc aneProg hDag).staticInputs.isEmpty = true := hFullDescEq ▸ hFullNoSt
  have hRtEq : (multiDagAneDesc aneProg hDag).runtimeInputs = (multiDagAneDesc aneProg hDag).inputs :=
    runtimeDagInputs_eq_of_static_empty hNoSt
  obtain ⟨hDag', hInSz', tileFps, hProgFps, hTiledSem⟩ :=
    validateSpatialTiledProgram_e2e_concurrent_sound hValidTiled
  have hDagEq : hDag' = hDag := Subsingleton.elim _ _
  rw [hDagEq] at hInSz' hTiledSem
  have hInSzFull : (multiDagAneDesc aneProg hDag).inputs.size = 1 := by rw [← hRtEq]; exact hInSz'
  refine ⟨hCore, hDag, hInSzFull, hOutSz, hDims, tileFps, hProgFps, ?_⟩
  intro env ysCore hEnvNorm hEnvNonNaN hCoreEval0 tileTraces hTraces
  have hCoreEval : evalCoreFp16Outputs g2 env = some ysCore :=
    evalCoreFp16Outputs_viewSimplify (dce g0) (wellFormed_dce g0 hwf0) fuel env ysCore
      (evalCoreFp16Outputs_dce g0 hwf0 env ysCore hCoreEval0)
  obtain ⟨xs, hLen, hInSurfs, hXsNonNaN, hXsNorm, hCoreOutEq⟩ :=
    hLowerSem env ysCore hEnvNorm hCoreEval
  have hSurfsSing : multiCoreInputSurfaces g2 hCore env =
      some #[surfaceOf ((multiDagAneDesc aneProg hDag).runtimeInputs[0]'(hInSz'.symm ▸ Nat.zero_lt_one)).dims (xs ⟨0, hInSz'.symm ▸ Nat.zero_lt_one⟩)] := by
    rw [hInSurfs, inputSurfaces_singleton _ xs hInSz']
  obtain ⟨outSurfs, hOutSurfsSz, hRunTiled, hOutElem⟩ :=
    hTiledSem xs (fun hN => hXsNorm (hEnvNorm (hNormImpl hN)))
      (fun hW => hXsNonNaN (hEnvNonNaN hW)) tileTraces hTraces
  have hInD0 : ((multiDagAneDesc aneProg hDag).runtimeInputs[0]'(hInSz'.symm ▸ Nat.zero_lt_one)).dims =
      ((multiDagAneDesc aneProg hDag).inputs[0]'(hInSzFull.symm ▸ Nat.zero_lt_one)).dims :=
    congrArg DagAneInput.dims (array_getElem_congr_vt hRtEq _ _)
  let fullInSurf := surfaceOf ((multiDagAneDesc aneProg hDag).runtimeInputs[0]'(hInSz'.symm ▸ Nat.zero_lt_one)).dims
    (xs ⟨0, hInSz'.symm ▸ Nat.zero_lt_one⟩)
  have hRunTiled' : runTiledConcurrent ((multiDagAneDesc aneProg hDag).inputs[0]'(hInSzFull.symm ▸ Nat.zero_lt_one)).dims
      (multiDagAneDesc aneProg hDag).outputs tiled fullInSurf tileTraces = .ok outSurfs :=
    hInD0 ▸ hRunTiled
  refine ⟨fullInSurf, outSurfs, hOutSurfsSz.trans hOutSz, hLen, hSurfsSing, hRunTiled', fun oi => ?_⟩
  obtain ⟨hsh, hPixCore⟩ := hCoreOutEq oi
  refine ⟨hsh, fun ch r col => ?_⟩
  have hElem := hOutElem ⟨oi.val, hOutSz.symm ▸ oi.isLt⟩
    ⟨ch.val, (hDims oi).symm ▸ ch.isLt⟩
    ⟨r.val, (hDims oi).symm ▸ r.isLt⟩
    ⟨col.val, (hDims oi).symm ▸ col.isLt⟩
  rw [hPixCore ch r col] at hElem
  have hCastElem : ∀ (d1 d2 : TensorDims) (heq : d1 = d2) (s : Machine.Surface UInt16)
      (c' r' w' : Nat) (hc1 : c' < d1.c) (hr1 : r' < d1.h) (hw1 : w' < d1.w)
      (hc2 : c' < d2.c) (hr2 : r' < d2.h) (hw2 : w' < d2.w),
      elem d1 s ⟨c', hc1⟩ ⟨r', hr1⟩ ⟨w', hw1⟩ = elem d2 s ⟨c', hc2⟩ ⟨r', hr2⟩ ⟨w', hw2⟩ := by
    intro d1 d2 heq; subst heq; intros; rfl
  exact (hCastElem _ _ (hDims oi) (outSurfs[oi.val]'(hOutSurfsSz.symm ▸ hOutSz.symm ▸ oi.isLt))
    ch.val r.val col.val _ _ _ ch.isLt r.isLt col.isLt).symm.trans hElem

/-- Unfolded monomorphic form of `e2e_core_to_tiled_concurrent_sound`
    (registered in `Test/Audit.lean`). -/
theorem s_e2e_core_to_tiled_concurrent_unfolded :
    ∀ (g0 : SSAGraph CoreOp) (fuel : Nat) (opts : LayoutSelectOptions)
      (aneProg : AneProgram) (tiled : SpatialTiledProgram) (vt : VerifiedTiled),
      WellFormed g0 →
      let g2 := viewSimplify (dce g0) fuel
      lowerCoreToAne g2 opts = .ok aneProg →
      verifyAndSealTiled aneProg tiled = .ok vt →
      ∃ (hCore : MultiCoreDagGraph g2)
        (hDag : MultiDagAneProgram aneProg)
        (hInSz : (multiDagAneDesc aneProg hDag).inputs.size = 1)
        (hOutSz : (multiDagAneOuts aneProg hDag).size = (multiCoreDagOuts g2 hCore).size)
        (_hDims : ∀ oi : Fin (multiCoreDagOuts g2 hCore).size,
          ((multiDagAneOuts aneProg hDag)[oi.val]'(hOutSz.symm ▸ oi.isLt)).dims =
            ((multiCoreDagOuts g2 hCore)[oi]'oi.isLt).dims)
        (tileFps : Fin tiled.programs.size → Array VerifiedTaskFootprint),
        (∀ pi : Fin tiled.programs.size,
          ∃ summary,
            validateHwx (tiled.programs[pi]'pi.isLt).compiled.hwx =
              .ok (tiled.programs[pi]'pi.isLt).compiled.info ∧
            (tiled.programs[pi]'pi.isLt).compiled.info.target = aneProg.graph.target ∧
            verifyHwxTasksWithFootprints (tiled.programs[pi]'pi.isLt).compiled.hwx
              (tiled.programs[pi]'pi.isLt).compiled.info true = .ok (summary, tileFps pi)) ∧
        ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
          ((multiCoreDagDesc g2 hCore).needsInputNeNorm = true → EnvNeNorm env) →
          ((∃ p ∈ tiled.programs.toList, p.aneProgram.stripAxis = 3 ∧ p.aneProgram.stripCount > 1) → EnvNonNaN env) →
          evalCoreFp16Outputs g0 env = some ysCore →
          ∀ (tileTraces : Fin tiled.tiles.size → List MicroOp),
            (∀ ti : Fin tiled.tiles.size,
              ∃ (hIdx : (tiled.tiles[ti]'ti.isLt).programIdx < tiled.programs.size) (stEnd : ConcState),
                ConcTrace (tileFps ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩) initConcState (tileTraces ti) stEnd ∧
                allDone (tileFps ⟨(tiled.tiles[ti]'ti.isLt).programIdx, hIdx⟩).size stEnd) →
            let fullInD := ((multiDagAneDesc aneProg hDag).inputs[0]'(hInSz.symm ▸ Nat.zero_lt_one)).dims
            ∃ (fullInSurf : Machine.Surface UInt16) (outSurfs : Array (Machine.Surface UInt16))
              (hSurfsSz : outSurfs.size = (multiCoreDagOuts g2 hCore).size)
              (hLen : ysCore.length = (multiCoreDagOuts g2 hCore).size),
              multiCoreInputSurfaces g2 hCore env = some #[fullInSurf] ∧
              runTiledConcurrent fullInD (multiDagAneOuts aneProg hDag) tiled fullInSurf tileTraces = .ok outSurfs ∧
              ∀ (oi : Fin (multiCoreDagOuts g2 hCore).size),
                let outSpec := (multiCoreDagOuts g2 hCore)[oi]'oi.isLt
                let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
                ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
                  ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                    elem outSpec.dims (outSurfs[oi.val]'(hSurfsSz.symm ▸ oi.isLt)) ch r col =
                      some (yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                        flatIdx4D_lt_of_logicalToDims hsh ch r col⟩) :=
  e2e_core_to_tiled_concurrent_sound

end Vane.Proofs
