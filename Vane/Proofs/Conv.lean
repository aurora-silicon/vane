module

public import Vane.Lut
public import Vane.Pool
import all Vane.Lut
import all Vane.Pe
import all Vane.Pool
import Vane.Proofs.ProofHelpers
import Vane.Proofs.WordLayout
public import Vane.Tiling

public section

namespace Vane.Proofs

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Tiling
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.Verify

private theorem nat_pos_of_not_beq_zero {n : Nat} (h : ¬ (n == 0) = true) : 1 ≤ n :=
  Nat.pos_of_ne_zero fun h0 => h (by rw [h0]; rfl)

private theorem nat_lt_of_ble {a b : Nat} (h : (a + 1).ble b = true) : a < b :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h)

private theorem except_if_err_4 {α : Type} {c1 c2 c3 c4 : Prop}
    [Decidable c1] [Decidable c2] [Decidable c3] [Decidable c4]
    {e1 e2 e3 e4 : String} {k : Except String α} {v : α}
    (h : (if c1 then Except.error e1 else if c2 then Except.error e2 else
          if c3 then Except.error e3 else if c4 then Except.error e4 else k) = .ok v) :
    ¬ c1 ∧ ¬ c2 ∧ ¬ c3 ∧ ¬ c4 ∧ k = .ok v :=
  let p1 := except_if_err_ok h; let p2 := except_if_err_ok p1.2
  let p3 := except_if_err_ok p2.2; let p4 := except_if_err_ok p3.2
  ⟨p1.1, p2.1, p3.1, p4.1, p4.2⟩

-- ============================================================================
-- 3. validateConvSafety soundness bounds
-- ============================================================================

/-- Any tiling accepted by `validateConvSafety` satisfies the core hardware safety bounds. -/
theorem validateConvSafety_bounds
    (target : Target) (sh : ConvSpec) (t : Tiling)
    (h : validateConvSafety target sh t = .ok ()) :
    t.logNE ≤ 4 ∧
    t.fat ≤ 1 ∧
    t.f + t.fat ≤ t.logNE ∧
    t.wu ≤ 3 ∧
    t.shPref ≤ t.shMax ∧
    t.shMax ≤ 4 ∧
    t.tileHeight ≥ 1 ∧
    l2UseBytesConv target sh t ≤ l2CapacityBytes := by
  unfold validateConvSafety at h
  obtain ⟨⟨⟩, _, h⟩ := except_bind_ok h
  obtain ⟨hLogNE, hFat, hFfat, hWu, h⟩ := except_if_err_4 h
  obtain ⟨⟨⟩, _, h⟩ := except_bind_ok h
  obtain ⟨⟨⟩, _, h⟩ := except_bind_ok h
  obtain ⟨_, hSh, hShMax, hTh, h⟩ := except_if_err_4 h
  obtain ⟨hL2, _⟩ := except_if_err_ok h
  exact ⟨Nat.le_of_not_lt hLogNE, Nat.le_of_not_lt hFat, Nat.le_of_not_lt hFfat,
    Nat.le_of_not_lt hWu, Nat.le_of_not_lt hSh, Nat.le_of_not_lt hShMax,
    nat_pos_of_not_beq_zero hTh, Nat.le_of_not_lt hL2⟩

-- ============================================================================
-- 4. groupOutputBlocks output channel conservation
-- ============================================================================

/-- Sum of `fn i` for `i = 0 .. n - 1`. -/
def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, fn => sumRange n fn + fn n

private theorem sumRange_add (n : Nat) (a b : Nat → Nat) :
    sumRange n (fun i => a i + b i) = sumRange n a + sumRange n b := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRange, ih]; rw [Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm (sumRange k b)]

private theorem sumRange_const (n c : Nat) :
    sumRange n (fun _ => c) = n * c := by
  induction n with | zero => exact (Nat.zero_mul c).symm | succ k ih => simp only [sumRange, ih, Nat.succ_mul]

private theorem sumRange_lt_indicator (n m : Nat) :
    sumRange n (fun i => if i < m then 1 else 0) = min n m := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, ih]
    by_cases hlt : k < m
    · simp only [hlt, ↓reduceIte]; rw [Nat.min_eq_left (Nat.le_of_lt hlt), Nat.min_eq_left hlt]
    · simp only [hlt, ↓reduceIte, Nat.add_zero]
      rw [Nat.min_eq_right (Nat.le_of_not_lt hlt),
        Nat.min_eq_right (Nat.le_trans (Nat.le_of_not_lt hlt) (Nat.le_succ k))]

private theorem foldl_ofFn_snd (k : Nat) (f1 : Nat → Nat) (blk init : Nat) :
    (Array.ofFn (n := k) (fun r => (f1 r.val, blk))).foldl (fun acc x => acc + x.2) init =
    init + k * blk := by
  induction k generalizing init with
  | zero => simp only [Nat.zero_mul, Nat.add_zero]; rfl
  | succ m ih => rw [Array.ofFn_succ, Array.foldl_push]; simp only [Fin.val_castSucc]; rw [ih, Nat.succ_mul, Nat.add_assoc]

private theorem groupOutputCount_formula (cout f ocg g : Nat) :
    groupOutputCount cout f ocg g =
      (cout / (((1 : Nat) <<< f) * ((1 : Nat) <<< ocg))) * ((1 : Nat) <<< ocg) +
      ((cout % (((1 : Nat) <<< f) * ((1 : Nat) <<< ocg))) / ((1 : Nat) <<< f)) +
      (if g < (cout % (((1 : Nat) <<< f) * ((1 : Nat) <<< ocg))) % ((1 : Nat) <<< f) then 1 else 0) := by
  unfold groupOutputCount groupOutputBlocks
  dsimp only
  generalize ((1 : Nat) <<< f) = groups
  generalize ((1 : Nat) <<< ocg) = blk
  generalize (groups * blk) = round
  generalize (cout / round) = full
  generalize (cout % round) = rem
  have hfold := foldl_ofFn_snd full (fun r => r * round + g * blk) blk 0
  rw [Nat.zero_add] at hfold
  by_cases hrem : rem > 0
  · simp only [hrem, ↓reduceIte]
    by_cases hls : rem / groups + (if g < rem % groups then 1 else 0) > 0
    · simp only [hls, ↓reduceIte, Array.foldl_push, hfold, Nat.add_assoc]
    · simp only [hls, ↓reduceIte, hfold]
      rw [Nat.add_assoc (full * blk), Nat.eq_zero_of_not_pos hls, Nat.add_zero]
  · simp only [↓reduceIte, hfold, Nat.eq_zero_of_not_pos hrem,
      Nat.zero_div, Nat.zero_mod, Nat.not_lt_zero, Nat.add_zero]

/-- Conservation of output channels: for any `cout`, `f`, `ocg`, summing the block sizes
    assigned by `groupOutputBlocks` across all groups `0 .. 2^f - 1` equals `cout`. -/
theorem groupOutputBlocks_sum (cout f ocg : Nat) :
    sumRange ((1 : Nat) <<< f) (fun g => groupOutputCount cout f ocg g) = cout := by
  have hgroupsPos : 0 < (1 : Nat) <<< f := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos f
  generalize hg : ((1 : Nat) <<< f) = groups at hgroupsPos ⊢
  generalize hb : ((1 : Nat) <<< ocg) = blk
  have hfn : (fun g => groupOutputCount cout f ocg g) =
      (fun g => ((cout / (groups * blk)) * blk + (cout % (groups * blk)) / groups) +
                (if g < (cout % (groups * blk)) % groups then 1 else 0)) :=
    funext fun g => by rw [groupOutputCount_formula, hg, hb]
  rw [hfn, sumRange_add, sumRange_const, sumRange_lt_indicator,
    Nat.min_eq_right (Nat.le_of_lt (Nat.mod_lt _ hgroupsPos)),
    Nat.mul_add, Nat.add_assoc, Nat.div_add_mod,
    Nat.mul_left_comm, Nat.mul_comm (cout / (groups * blk)), Nat.div_add_mod]

-- ============================================================================
-- 5. O(1) inRows3x3 equivalence to linear tile scan
-- ============================================================================

/-- Reference linear scan computing `max_{0 <= i < n} tileInRows3x3 h s pt ho th i`. -/
def maxTileInRowsLinear (h s pt ho th : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => max (maxTileInRowsLinear h s pt ho th n) (tileInRows3x3 h s pt ho th n)

private theorem tileInRows3x3_le_tile1 (h s pt ho th i : Nat)
    (hs : s = 1 ∨ s = 2) (hpt : pt ≤ 1) (hth : th ≥ 1)
    (hn3 : 3 ≤ ceilDiv ho th) (hi : 1 ≤ i) :
    tileInRows3x3 h s pt ho th i ≤ tileInRows3x3 h s pt ho th 1 := by
  have hhoGt : 2 * th < ho := by
    unfold ceilDiv at hn3
    rw [beq_false_of_ne (Nat.ne_of_gt hth)] at hn3
    simp only [Bool.false_eq_true, ↓reduceIte] at hn3
    have h1 : 2 * th + th ≤ ho + th - 1 := by
      rw [← Nat.succ_mul 2 th]
      exact Nat.le_trans (Nat.mul_le_mul_right th hn3) (Nat.div_mul_le_self _ _)
    have h2 : ho + th - 1 < ho + th :=
      Nat.sub_lt (Nat.lt_of_lt_of_le hth (Nat.le_add_left th ho)) Nat.zero_lt_one
    exact Nat.lt_of_add_lt_add_right (Nat.lt_of_le_of_lt h1 h2)
  unfold tileInRows3x3
  dsimp only
  have h1y1 : min ho (th + th) = 2 * th := by
    rw [← Nat.two_mul]; exact Nat.min_eq_right (Nat.le_of_lt hhoGt)
  have h1cond : ¬ (2 * th ≤ th) :=
    Nat.not_le.mpr (by rw [Nat.two_mul]; exact Nat.lt_add_of_pos_right hth)
  rw [Nat.one_mul, h1y1]
  simp only [h1cond, ↓reduceIte]
  by_cases hEmpty : min ho (i * th + th) ≤ i * th
  · simp only [hEmpty, ↓reduceIte]; exact Nat.zero_le _
  · simp only [hEmpty, ↓reduceIte]
    have hs1 : 1 ≤ s := by rcases hs with rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
    have hiMul : th ≤ i * th :=
      Nat.le_trans (Nat.le_of_eq (Nat.one_mul th).symm) (Nat.mul_le_mul_right th hi)
    have hptLeThS : pt ≤ th * s := Nat.le_trans hpt (Nat.mul_le_mul hth hs1)
    have hptLeIS : pt ≤ i * th * s := Nat.le_trans hptLeThS (Nat.mul_le_mul_right s hiMul)
    have hBound1 : min h ((min ho (i * th + th) - 1) * s + alignUp 3 s - pt) - (i * th * s - pt) ≤
        h - (th * s - pt) :=
      Nat.le_trans (Nat.sub_le_sub_right (Nat.min_le_left _ _) _)
        (Nat.sub_le_sub_left (Nat.sub_le_sub_right (Nat.mul_le_mul_right s hiMul) pt) h)
    have hBound2 : min h ((min ho (i * th + th) - 1) * s + alignUp 3 s - pt) - (i * th * s - pt) ≤
        ((2 * th - 1) * s + alignUp 3 s - pt) - (th * s - pt) := by
      refine Nat.le_trans (Nat.sub_le_sub_right (Nat.min_le_right _ _) _) ?_
      rw [Nat.sub_sub_sub_cancel_right hptLeIS, Nat.sub_sub_sub_cancel_right hptLeThS]
      have hy1 : min ho (i * th + th) - 1 ≤ i * th + (th - 1) := by
        rw [← Nat.add_sub_assoc hth]; exact Nat.sub_le_sub_right (Nat.min_le_right _ _) 1
      have h2th : 2 * th - 1 = th + (th - 1) := by
        rw [Nat.two_mul, Nat.add_sub_assoc hth]
      rw [h2th, Nat.add_mul, Nat.add_assoc, Nat.add_sub_cancel_left]
      exact Nat.sub_le_of_le_add (by
        rw [Nat.add_right_comm, ← Nat.add_mul, Nat.add_comm (th - 1)]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right s hy1) _)
    by_cases hmin : h ≤ (2 * th - 1) * s + alignUp 3 s - pt
    · rwa [Nat.min_eq_left hmin]
    · rwa [Nat.min_eq_right (Nat.le_of_not_le hmin)]

private theorem maxTileInRowsLinear_le (h s pt ho th : Nat)
    (hs : s = 1 ∨ s = 2) (hpt : pt ≤ 1) (hth : th ≥ 1)
    (hn3 : 3 ≤ ceilDiv ho th) (k : Nat) :
    maxTileInRowsLinear h s pt ho th k ≤
      max (tileInRows3x3 h s pt ho th 0) (tileInRows3x3 h s pt ho th 1) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    simp only [maxTileInRowsLinear]
    cases m with
    | zero => exact Nat.max_le.mpr ⟨ih, Nat.le_max_left _ _⟩
    | succ m' =>
      exact Nat.max_le.mpr ⟨ih, Nat.le_trans
        (tileInRows3x3_le_tile1 h s pt ho th (m' + 1) hs hpt hth hn3 (Nat.succ_pos m'))
        (Nat.le_max_right _ _)⟩

private theorem tile_le_maxTileInRowsLinear (h s pt ho th k i : Nat) (hi : i < k) :
    tileInRows3x3 h s pt ho th i ≤ maxTileInRowsLinear h s pt ho th k := by
  induction k with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ m ih =>
    simp only [maxTileInRowsLinear]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact Nat.le_trans (ih hlt) (Nat.le_max_left _ _)
    · exact Nat.le_max_right _ _

/-- O(1) `inRows3x3Raw` equals the exact maximum of `tileInRows3x3` across all `ceilDiv ho th` tiles. -/
theorem inRows3x3_eq_max (h s pt ho th : Nat)
    (hs : s = 1 ∨ s = 2) (hpt : pt ≤ 1) (hth : th ≥ 1) (hho : ho ≥ 1) :
    inRows3x3Raw h s pt ho th = maxTileInRowsLinear h s pt ho th (ceilDiv ho th) := by
  unfold inRows3x3Raw
  rw [beq_false_of_ne (Nat.ne_of_gt hth), beq_false_of_ne (Nat.ne_of_gt hho)]
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hnPos : 1 ≤ ceilDiv ho th := by
    unfold ceilDiv
    rw [beq_false_of_ne (Nat.ne_of_gt hth)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact Nat.div_pos (Nat.le_sub_of_add_le' (Nat.add_le_add_right hho th)) hth
  generalize hn : ceilDiv ho th = n at hnPos ⊢
  by_cases hn1 : n ≤ 1
  · simp only [hn1, ↓reduceIte]
    rw [Nat.le_antisymm hn1 hnPos]
    simp only [maxTileInRowsLinear, Nat.zero_max]
  · simp only [hn1, ↓reduceIte]
    have hnGe2 : 2 ≤ n := Nat.lt_of_not_ge hn1
    by_cases hn2 : n = 2
    · simp only [hn2, beq_self_eq_true, ↓reduceIte, maxTileInRowsLinear, Nat.zero_max]
    · rw [beq_false_of_ne hn2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hn3 : 3 ≤ n := Nat.lt_of_le_of_ne hnGe2 (Ne.symm hn2)
      have hLastLe := tileInRows3x3_le_tile1 h s pt ho th (n - 1) hs hpt hth (hn.symm ▸ hn3)
        (Nat.le_sub_of_add_le hnGe2)
      have hLinLe := maxTileInRowsLinear_le h s pt ho th hs hpt hth (hn.symm ▸ hn3) n
      have h0Le := tile_le_maxTileInRowsLinear h s pt ho th n 0 (Nat.lt_of_lt_of_le Nat.zero_lt_one hnPos)
      have h1Le := tile_le_maxTileInRowsLinear h s pt ho th n 1 hnGe2
      rw [Nat.max_eq_left (Nat.le_trans hLastLe (Nat.le_max_right _ _))]
      exact Nat.le_antisymm (Nat.max_le.mpr ⟨h0Le, h1Le⟩) hLinLe

-- ============================================================================
-- 6. Milestone 3 safety invariants (PE anti-hang, 128B LUT alignment, peTile packing)
-- ============================================================================

/-- PE anti-hang channel stride invariant: rounding width up to 8 never violates the
    hardware `l2ChanStride >= 2 * min(w, T)` minimum for any `w, T : Nat`. -/
theorem pe_antihang_chanStride_ge (w T : Nat) :
    2 * min w T ≤ 2 * min (alignUp w 8) T :=
  Nat.mul_le_mul_left 2
    (Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left w T) (alignUp_ge w 8), Nat.min_le_right w T⟩)

/-- PE 64-byte DMA line floor invariant: for `P = 1` DMA-fed ports, using `max T 32`
    both dominates the base `2 * min(w, T)` anti-hang bound and guarantees `>= 64` bytes
    whenever `alignUp w 8 >= 32`. -/
theorem pe_dma_line_floor_ge (w T : Nat) :
    2 * min w T ≤ 2 * min (alignUp w 8) (max T 32) ∧
    (32 ≤ alignUp w 8 → 64 ≤ 2 * min (alignUp w 8) (max T 32)) :=
  ⟨Nat.mul_le_mul_left 2
     (Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left w T) (alignUp_ge w 8),
       Nat.le_trans (Nat.min_le_right w T) (Nat.le_max_left T 32)⟩),
   fun h32 => Nat.mul_le_mul_left 2 (Nat.le_min.mpr ⟨h32, Nat.le_max_right T 32⟩)⟩

/-- Prepending a 128-byte LUT table preserves 64-byte DMA line alignment for every chunk offset. -/
theorem fused_lut_align64 (off : Nat) (h : off % 64 = 0) :
    (off + lutTableBytes) % 64 = 0 :=
  ProofHelpers.add_mod_zero_of_both h rfl

/-- `peTile` packing bound: any legal `(k <= 9, m <= 5)` packs cleanly into 8 bits (`< 256`). -/
theorem peTile_pack_lt_256 (k m : Nat) (hk : k ≤ 9) (hm : m ≤ 5) :
    (m <<< 4) ||| k < 256 :=
  Nat.or_lt_two_pow (n := 8)
    (by rw [Nat.shiftLeft_eq]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 16 hm) (nat_lt_of_ble rfl))
    (Nat.lt_of_le_of_lt hk (nat_lt_of_ble rfl))

/-- Production `peTileM` is always `<= 5` whenever `k >= 4`. -/
theorem peTileM_le_5 (twoSource : Bool) (k th : Nat) (hk : 4 ≤ k) :
    peTileM twoSource k th ≤ 5 := by
  unfold peTileM peMaxK
  cases twoSource <;>
    exact Nat.le_trans (Nat.min_le_left _ _)
      (Nat.sub_le_of_le_add (Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.add_le_add_left hk 5)))

/-- Production `peDirectResBytes` always reserves at least 2048 bytes of L2 headroom. -/
theorem peDirectResBytes_ge_2048 (outC drow th : Nat) :
    2048 ≤ peDirectResBytes outC drow th :=
  Nat.le_trans (Nat.le_max_left 2048 _) (alignUp_ge _ Vane.Program.dmaLineBytes)

/-- Production `peDirectResBytes` is always 64-byte DMA-line aligned. -/
theorem peDirectResBytes_dvd64 (outC drow th : Nat) :
    peDirectResBytes outC drow th % 64 = 0 :=
  alignUp_dvd_64 _

/-- Production `neActDirectResBytes` is always strictly positive (`>= 512` bytes). -/
theorem neActDirectResBytes_pos (f fat wu : Nat) :
    0 < neActDirectResBytes f fat wu := by
  unfold neActDirectResBytes
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.zero_lt_succ 511)

/-- Any PE tiling accepted by production `validatePeTiling` satisfies the core hardware safety bounds. -/
theorem validatePeTiling_bounds
    (target : Target) (outDims hwSrc1 : TensorDims) (hwSrc2? : Option TensorDims) (t : PeTiling)
    (hv : validatePeTiling target outDims hwSrc1 hwSrc2? t = .ok ()) :
    4 ≤ t.k ∧
    t.k ≤ peMaxK hwSrc2?.isSome ∧
    1 ≤ t.tileHeight ∧
    t.tileHeight ≤ outDims.h ∧
    (computePeL2Layout target outDims hwSrc1 hwSrc2? t).l2UseBytes ≤ l2CapacityBytes := by
  unfold validatePeTiling at hv
  obtain ⟨⟨⟩, _, hv⟩ := except_bind_ok hv
  obtain ⟨⟨⟩, _, hv⟩ := except_bind_ok hv
  obtain ⟨⟨⟩, _, hv⟩ := except_bind_ok hv
  obtain ⟨hkLo, hkHi, hth0, hthHi, hv⟩ := except_if_err_4 hv
  obtain ⟨_, _, _, hL2, _⟩ := except_if_err_4 hv
  exact ⟨Nat.le_of_not_lt hkLo, Nat.le_of_not_lt hkHi, nat_pos_of_not_beq_zero hth0,
    Nat.le_of_not_lt hthHi, Nat.le_of_not_lt hL2⟩

/-- Any standalone NE activation tiling accepted by production `validateNeActTiling`
    satisfies all core hardware safety bounds including L2 direct-ring capacity. -/
theorem validateNeActTiling_bounds
    (target : Target) (c h w : Nat) (t : NeActTiling)
    (hv : validateNeActTiling target c h w t = .ok ()) :
    t.logNE ≤ 4 ∧
    t.fat ≤ 1 ∧
    t.f + t.fat ≤ t.logNE ∧
    t.wu ≤ 3 ∧
    t.shPref ≤ t.shMax ∧
    t.shMax ≤ 4 ∧
    1 ≤ t.tileHeight ∧
    t.tileHeight ≤ h ∧
    (computeNeActL2 target c h w t).l2UseBytes ≤ l2CapacityBytes := by
  unfold validateNeActTiling at hv
  obtain ⟨_, _, _, hLogNE, hv⟩ := except_if_err_4 hv
  obtain ⟨hFat, hFfat, hWu, hShPref, hv⟩ := except_if_err_4 hv
  obtain ⟨hShMax, _, hth0, hthHi, hv⟩ := except_if_err_4 hv
  obtain ⟨hL2, _⟩ := except_if_err_ok hv
  exact ⟨Nat.le_of_not_lt hLogNE, Nat.le_of_not_lt hFat, Nat.le_of_not_lt hFfat,
    Nat.le_of_not_lt hWu, Nat.le_of_not_lt hShPref, Nat.le_of_not_lt hShMax,
    nat_pos_of_not_beq_zero hth0, Nat.le_of_not_lt hthHi, Nat.le_of_not_lt hL2⟩


-- ============================================================================
-- 10. Milestone 5A spatial H-strip padding & surface row-window safety theorems
-- ============================================================================

/-- For stride-1 3x3 asymmetric vertical strip padding `(pt, pb)` with `pt, pb <= 1`
    and `h + pt + pb >= 3`, `ConvSpec.outH` equals `h + pt + pb - 2 >= 1` and
    `inRows3x3Raw` equals the exact linear tile maximum. -/
theorem conv3x3_strip_outH_and_inRows (mode : Conv3x3Mode) (h w cin cout pt pb th : Nat)
    (hpt : pt ≤ 1) (hpb : pb ≤ 1) (hh : h + pt + pb ≥ 3) (hth : th ≥ 1) :
    let sh : ConvSpec := {
      kernelSize := 3, mode := mode, h := h, w := w, cin := cin, cout := cout,
      stride := 1, pad := .strip pt pb
    }
    sh.outH = h + pt + pb - 2 ∧
    sh.outH ≥ 1 ∧
    inRowsConv sh th = maxTileInRowsLinear h 1 pt sh.outH th (ceilDiv sh.outH th) := by
  intro sh
  have hout : sh.outH = h + pt + pb - 2 := by
    simp only [sh, ConvSpec.outH, ConvSpec.outHq, ConvSpec.is1x1, ConvSpec.kh, ConvSpec.kw,
      ConvSpec.sy, ConvSpec.sx, Option.getD_none, decide_eq_false (Nat.not_lt.mpr hpt),
      decide_eq_false (Nat.not_lt.mpr hpb), decide_eq_false (Nat.not_lt.mpr hh), Nat.mul_one]
    rfl
  have houtPos : sh.outH ≥ 1 :=
    hout ▸ Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) hh)
  have hptEq : sh.padTop = pt := rfl
  have houtq : sh.outHq = sh.outH := (Nat.mul_one sh.outHq).symm
  have hin : inRowsConv sh th = maxTileInRowsLinear h 1 pt sh.outH th (ceilDiv sh.outH th) := by
    simp only [inRowsConv, houtq, sh, hptEq, ConvSpec.is1x1, ConvSpec.kh, ConvSpec.kw,
      ConvSpec.sy, ConvSpec.sx, Option.getD_none, decide_eq_true hpt]
    exact inRows3x3_eq_max h 1 pt sh.outH th (Or.inl rfl) hpt hth houtPos
  exact ⟨hout, houtPos, hin⟩

/-- Sub-height network surface DMA row-window no-bleed and span-bounds invariant:
    for any channel count `c >= 1`, full surface height `hFull`, row stride `rowStride`,
    and row band `[y0, y0 + h)` with `h >= 1` and `y0 + h <= hFull`,
    setting `baseOff = y0 * rowStride` and `planeStride = hFull * rowStride` satisfies
    both the per-plane no-bleed bound `baseOff + h * rowStride <= planeStride` and the
    exact strided extent bound `baseOff + ((c - 1) * planeStride + h * rowStride) <= c * planeStride`. -/
theorem surface_row_window_no_bleed_and_bounds
    (c hFull y0 h rowStride : Nat)
    (hc : c ≥ 1) (hy : y0 + h ≤ hFull) :
    let planeStride := hFull * rowStride
    let baseOff := y0 * rowStride
    let extent := (c - 1) * planeStride + h * rowStride
    baseOff + h * rowStride ≤ planeStride ∧
    baseOff + extent ≤ c * planeStride := by
  intro planeStride baseOff extent
  have hPlane : baseOff + h * rowStride ≤ planeStride :=
    Nat.add_mul y0 h rowStride ▸ Nat.mul_le_mul_right rowStride hy
  refine ⟨hPlane, ?_⟩
  show baseOff + ((c - 1) * planeStride + h * rowStride) ≤ c * planeStride
  rw [← ProofHelpers.pred_mul_add hc, Nat.add_left_comm]
  exact Nat.add_le_add_left hPlane _

-- ============================================================================
-- 11. Milestone 5B pooling & reduction layouts, row bounds, and axis conservation
-- ============================================================================

theorem peReduceOpLayout_valid : (validateWordLayout peReduceOpLayout).isOk = true := rfl

theorem neChanReduceGroupsLayout_valid : (validateWordLayout neChanReduceGroupsLayout).isOk = true := rfl

theorem peReduceOp_roundTrip (reducer preOp postOp : UInt32)
    (hr : reducer < 4) (hpre : preOp < 32) (hpost : postOp < 4) :
    ∃ w, encodeWord peReduceOpLayout #[("reducer", reducer), ("preOp", preOp), ("postOp", postOp)] = .ok w ∧
         decodeFieldChecked peReduceOpLayout w "reducer" = .ok reducer ∧
         decodeFieldChecked peReduceOpLayout w "preOp" = .ok preOp ∧
         decodeFieldChecked peReduceOpLayout w "postOp" = .ok postOp :=
  encodeWord_roundTrip_of_bounds peReduceOpLayout _ peReduceOpLayout_valid rfl
    ⟨u32_toNat_lt hr, u32_toNat_lt hpre, u32_toNat_lt hpost⟩

theorem neChanReduceGroups_roundTrip (chanCount : UInt32) (hc : chanCount < 65536) :
    ∃ w, encodeWord neChanReduceGroupsLayout #[("chanCount", chanCount)] = .ok w ∧
         decodeFieldChecked neChanReduceGroupsLayout w "chanCount" = .ok chanCount :=
  encodeWord_roundTrip_of_bounds neChanReduceGroupsLayout _ neChanReduceGroupsLayout_valid rfl
    (u32_toNat_lt hc)

private theorem poolTileRows_le_used (usedH kh sh pt oh th : Nat) (isNe : Bool) (i : Nat) :
    poolTileRows usedH kh sh pt oh th isNe i ≤ usedH := by
  unfold poolTileRows; dsimp only
  by_cases hEmpty : min oh (i * th + th) ≤ i * th
  · simp only [hEmpty, ↓reduceIte]; exact Nat.zero_le usedH
  · simp only [hEmpty, ↓reduceIte]; exact Nat.le_trans (Nat.sub_le _ _) (Nat.min_le_left _ _)

private theorem poolInRowsAux_le_used (usedH kh sh pt oh th : Nat) (isNe : Bool) (n : Nat) :
    poolInRowsAux usedH kh sh pt oh th isNe n ≤ usedH := by
  induction n with
  | zero => exact Nat.zero_le usedH
  | succ k ih => exact Nat.max_le.mpr ⟨ih, poolTileRows_le_used usedH kh sh pt oh th isNe k⟩

/-- For any valid row tile height `th >= 1` (indeed any `th`), the maximum input rows buffered
    per tile `poolInRows` never exceeds the active input extent `usedH`. -/
theorem poolInRows_le_used (usedH kh sh pt oh th : Nat) (isNe : Bool) :
    poolInRows usedH kh sh pt oh th isNe ≤ usedH := by
  unfold poolInRows
  cases h0 : (th == 0 || oh == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact poolInRowsAux_le_used usedH kh sh pt oh th isNe (ceilDiv oh th)
  · simp only [↓reduceIte]; exact Nat.zero_le usedH

/-- Conservation of `(C, H)` elements across all 4D PE reduction axis mappings:
    `sN * sC * sH * sD = C * H` for every `(rc, rh)` subset. -/
theorem peReduceAxes_product (c h : Nat) (rc rh : Bool) :
    let m := peReduceAxes c h rc rh
    m.sN * m.sC * m.sH * m.sD = c * h := by
  cases rc <;> cases rh <;> unfold peReduceAxes <;> dsimp only
  · cases hc : (c == 1)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_one]; exact Nat.mul_comm h c
    · simp only [↓reduceIte, Nat.one_mul, Nat.mul_one, beq_iff_eq.mp hc]
  · simp only [Nat.one_mul, Nat.mul_one]
  · simp only [Nat.one_mul, Nat.mul_one]; exact Nat.mul_comm h c
  · by_cases hgt : c > h
    · simp only [hgt, ↓reduceIte, Nat.one_mul]
    · simp only [hgt, ↓reduceIte, Nat.one_mul]; exact Nat.mul_comm h c

-- ============================================================================
-- 12. Milestone 6A declarative TargetProfile universal invariants
-- ============================================================================

theorem target_profile_cpuSubtype_roundtrip (t : Target) :
    Target.ofCpuSubtype? t.profile.cpuSubtype = some t := by
  cases t <;> rfl

theorem target_profile_name_roundtrip (t : Target) :
    Target.parse? t.profile.name = some t := by
  cases t <;> rfl

theorem target_profile_defaultPrologue_valid (t : Target) :
    t.profile.isValidPrologue t.profile.defaultPrologue = true := by
  cases t <;> rfl

theorem target_profile_neCfgLayout_valid (t : Target) :
    (validateWordLayout (neCfgLayout t)).isOk = true := by
  cases t <;> rfl

theorem target_profile_neCfg_sparse_bit_clear (t : Target) :
    (t.profile.neCfgValue &&& ((1 : UInt32) <<< 8)) = 0 := by
  cases t <;> rfl

theorem target_profile_dense3x3_ocg_le_four (t : Target) :
    t.profile.dense3x3Stride1MaxOcg ≤ 4 := by
  cases t <;> exact Nat.le_of_ble_eq_true rfl

theorem target_profile_poolMultiStripMinW_pos (t : Target) :
    t.profile.poolMultiStripMinW > 0 := by
  cases t <;> exact nat_lt_of_ble rfl

theorem target_profile_header4_disjoint_firstBit (t : Target) :
    (t.profile.taskHeader4Base &&& taskHeader4FirstBit) = 0 ∧
    (t.profile.taskHeader4EdgeBits &&& taskHeader4FirstBit) = 0 := by
  cases t <;> exact ⟨rfl, rfl⟩

theorem target_profile_isValidPrologue_binary (t : Target) (p : UInt32)
    (h : t.profile.isValidPrologue p = true) : p = 0 ∨ p = 1 := by
  cases t <;> simp only [Target.profile, TargetProfile.isValidPrologue, Bool.or_eq_true,
    Bool.false_and, Bool.true_and, beq_iff_eq, Bool.false_eq_true, or_false] at h
  · exact Or.inr h
  · exact h.symm

theorem target_profile_conv1x1MaxCout_pos (t : Target) (f ocg : Nat) :
    t.profile.conv1x1MaxCout f ocg > 0 := by
  unfold TargetProfile.conv1x1MaxCout
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.two_pow_pos _

end Vane.Proofs
