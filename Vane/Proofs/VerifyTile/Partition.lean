module

public import Vane.VerifyTile
public import Vane.Spec.FrozenVerifyTile
import Vane.Proofs.ProofHelpers
import Vane.Proofs.BackendDag.InitState
import Vane.Proofs.BackendDag.Shared
import Vane.Proofs.BackendWStripDag.Helpers

public section

/-! Submodule of `Vane.Proofs.VerifyTile`: Partition lemmas. -/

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

theorem ite_pos' {p : Prop} [Decidable p] {α : Type} {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

theorem ite_neg' {p : Prop} [Decidable p] {α : Type} {a b : α} (h : ¬p) :
    (if p then a else b) = b := by simp [h]

theorem dite_pos' {p : Prop} [Decidable p] {α : Type} {a : p → α} {b : ¬p → α} (h : p) :
    (if hp : p then a hp else b hp) = a h := by simp [h]

theorem dite_neg' {p : Prop} [Decidable p] {α : Type} {a : p → α} {b : ¬p → α} (h : ¬p) :
    (if hp : p then a hp else b hp) = b h := by simp [h]

-- ============================================================================
-- 1. Tile Input Tensor Helper (Execution Semantics live in `Vane.Spec.FrozenVerifyTile`)
-- ============================================================================

/-- Extract a tile input tensor `(fullD.c, tileInH, tileInW)` at origin `(inY0, inX0)` from
    `fullIn`, zero-padding any coordinate outside `[0, fullD.h) × [0, fullD.w)` (matching
    `internal/ane/tiled.go` `ExtractTileInput` with `border_mode = "zero"`). -/
@[expose]
def extractTileInputTensor (fullD : TensorDims) (fullIn : Tensor UInt16 fullD)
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

theorem extractTileInputSurface_of_surfaceOf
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

theorem elem_scatterTileOutput_inside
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

theorem elem_scatterTileOutput_outside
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

@[expose]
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


end Vane.Proofs
