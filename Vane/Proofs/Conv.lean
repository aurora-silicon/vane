module

public import Vane.Binary
public import Vane.TaskStream
public import Vane.Register
public import Vane.Tiling
public import Vane.Pe
public import Vane.Lut
public import Vane.Pool
public import Vane.Verify
public import Vane.Conv
public import Vane.Conv3x3
public import Vane.Proofs.WordLayout

@[expose] public section

namespace Vane.Proofs

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Tiling
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.Verify
open Vane.Conv
open Vane.Conv3x3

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
  obtain ⟨hLogNE, h⟩ := except_if_err_ok h
  obtain ⟨hFat, h⟩ := except_if_err_ok h
  obtain ⟨hFfat, h⟩ := except_if_err_ok h
  obtain ⟨hWu, h⟩ := except_if_err_ok h
  obtain ⟨⟨⟩, _, h⟩ := except_bind_ok h
  obtain ⟨⟨⟩, _, h⟩ := except_bind_ok h
  dsimp only at h
  obtain ⟨_, h⟩ := except_if_err_ok h
  obtain ⟨hSh, h⟩ := except_if_err_ok h
  obtain ⟨hShMax, h⟩ := except_if_err_ok h
  obtain ⟨hTh, h⟩ := except_if_err_ok h
  obtain ⟨hL2, _⟩ := except_if_err_ok h
  have hThNe : t.tileHeight ≠ 0 := by simpa using hTh
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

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
  | succ k ih =>
    simp only [sumRange, ih]
    omega

private theorem sumRange_const (n c : Nat) :
    sumRange n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih, Nat.succ_mul]

private theorem sumRange_lt_indicator (n m : Nat) :
    sumRange n (fun i => if i < m then 1 else 0) = min n m := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih]
    split <;> omega

private theorem foldl_ofFn_snd (k : Nat) (f1 : Nat → Nat) (blk init : Nat) :
    (Array.ofFn (n := k) (fun r => (f1 r.val, blk))).foldl (fun acc x => acc + x.2) init =
    init + k * blk := by
  induction k generalizing init with
  | zero => simp
  | succ m ih =>
    rw [Array.ofFn_succ, Array.foldl_push]
    simp only [Fin.val_castSucc]
    rw [ih]
    simp only [Nat.succ_mul]
    omega

private theorem groupOutputCount_formula (cout f ocg g : Nat) :
    groupOutputCount cout f ocg g =
      (cout / (((1 : Nat) <<< f) * ((1 : Nat) <<< ocg))) * ((1 : Nat) <<< ocg) +
      ((cout % (((1 : Nat) <<< f) * ((1 : Nat) <<< ocg))) / ((1 : Nat) <<< f)) +
      (if g < (cout % (((1 : Nat) <<< f) * ((1 : Nat) <<< ocg))) % ((1 : Nat) <<< f) then 1 else 0) := by
  unfold groupOutputCount groupOutputBlocks
  dsimp only
  generalize hg : ((1 : Nat) <<< f) = groups
  generalize hb : ((1 : Nat) <<< ocg) = blk
  generalize hr : (groups * blk) = round
  generalize hq : (cout / round) = full
  generalize hm : (cout % round) = rem
  have hfold : (Array.ofFn (n := full) fun r => (r.val * round + g * blk, blk)).foldl
      (fun acc x => acc + x.2) 0 = 0 + full * blk :=
    foldl_ofFn_snd full (fun r => r * round + g * blk) blk 0
  by_cases hrem : rem > 0
  · simp only [hrem, ↓reduceIte]
    by_cases hls : rem / groups + (if g < rem % groups then 1 else 0) > 0
    · simp only [hls, ↓reduceIte, Array.foldl_push]
      rw [hfold]
      omega
    · simp only [hls, ↓reduceIte]
      rw [hfold]
      have hdiv0 : 0 ≤ rem / groups := Nat.zero_le _
      omega
  · simp only [hrem, ↓reduceIte]
    rw [hfold]
    have hrem0 : rem = 0 := by omega
    simp [hrem0]

/-- Conservation of output channels: for any `cout`, `f`, `ocg`, summing the block sizes
    assigned by `groupOutputBlocks` across all groups `0 .. 2^f - 1` equals `cout`. -/
theorem groupOutputBlocks_sum (cout f ocg : Nat) :
    sumRange ((1 : Nat) <<< f) (fun g => groupOutputCount cout f ocg g) = cout := by
  have hgroupsPos : 0 < (1 : Nat) <<< f := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.two_pow_pos f
  generalize hg : ((1 : Nat) <<< f) = groups at hgroupsPos ⊢
  generalize hb : ((1 : Nat) <<< ocg) = blk
  have hfn : (fun g => groupOutputCount cout f ocg g) =
      (fun g => ((cout / (groups * blk)) * blk + (cout % (groups * blk)) / groups) +
                (if g < (cout % (groups * blk)) % groups then 1 else 0)) := by
    funext g
    have hcnt := groupOutputCount_formula cout f ocg g
    rw [hg, hb] at hcnt
    omega
  rw [hfn, sumRange_add, sumRange_const, sumRange_lt_indicator]
  have hremModLt : (cout % (groups * blk)) % groups < groups := Nat.mod_lt _ hgroupsPos
  have hmin : min groups ((cout % (groups * blk)) % groups) = (cout % (groups * blk)) % groups :=
    Nat.min_eq_right (Nat.le_of_lt hremModLt)
  rw [hmin]
  have hdivRem : groups * ((cout % (groups * blk)) / groups) + (cout % (groups * blk)) % groups =
      cout % (groups * blk) := Nat.div_add_mod _ groups
  have hdivCout : (groups * blk) * (cout / (groups * blk)) + cout % (groups * blk) = cout :=
    Nat.div_add_mod cout (groups * blk)
  have hmul : groups * ((cout / (groups * blk)) * blk + (cout % (groups * blk)) / groups) =
      (groups * blk) * (cout / (groups * blk)) + groups * ((cout % (groups * blk)) / groups) := by
    rw [Nat.mul_add]
    have hassoc : groups * ((cout / (groups * blk)) * blk) = (groups * blk) * (cout / (groups * blk)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm groups (cout / (groups * blk)), Nat.mul_assoc,
          Nat.mul_comm (cout / (groups * blk)) (groups * blk)]
    omega
  omega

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
    have hth0 : (th == 0) = false := by simp; omega
    rw [hth0] at hn3
    simp only [Bool.false_eq_true, ↓reduceIte] at hn3
    have hmul : 3 * th ≤ (ho + th - 1) / th * th := Nat.mul_le_mul_right th hn3
    have hdiv : th * ((ho + th - 1) / th) + (ho + th - 1) % th = ho + th - 1 :=
      Nat.div_add_mod (ho + th - 1) th
    rw [Nat.mul_comm] at hdiv
    have hmodLt : (ho + th - 1) % th < th := Nat.mod_lt (ho + th - 1) (by omega)
    omega
  unfold tileInRows3x3
  dsimp only
  have h1y0 : 1 * th = th := Nat.one_mul th
  have h1y1 : min ho (th + th) = 2 * th := by omega
  have h1cond : ¬ (2 * th ≤ th) := by omega
  rw [h1y0, h1y1]
  simp only [h1cond, ↓reduceIte]
  split
  · omega
  · have hiMul : th ≤ i * th := by
      calc th = 1 * th := (Nat.one_mul th).symm
      _ ≤ i * th := Nat.mul_le_mul_right th hi
    rcases hs with rfl | rfl
    · have hrk : alignUp 3 1 = 3 := by decide
      rw [hrk]
      omega
    · have hrk : alignUp 3 2 = 4 := by decide
      rw [hrk]
      omega

private theorem maxTileInRowsLinear_le (h s pt ho th : Nat)
    (hs : s = 1 ∨ s = 2) (hpt : pt ≤ 1) (hth : th ≥ 1)
    (hn3 : 3 ≤ ceilDiv ho th) (k : Nat) :
    maxTileInRowsLinear h s pt ho th k ≤
      max (tileInRows3x3 h s pt ho th 0) (tileInRows3x3 h s pt ho th 1) := by
  induction k with
  | zero => simp [maxTileInRowsLinear]
  | succ m ih =>
    simp only [maxTileInRowsLinear]
    by_cases hm0 : m = 0
    · subst hm0
      omega
    · have hle := tileInRows3x3_le_tile1 h s pt ho th m hs hpt hth hn3 (by omega)
      omega

private theorem tile_le_maxTileInRowsLinear (h s pt ho th k i : Nat) (hi : i < k) :
    tileInRows3x3 h s pt ho th i ≤ maxTileInRowsLinear h s pt ho th k := by
  induction k with
  | zero => omega
  | succ m ih =>
    simp only [maxTileInRowsLinear]
    by_cases hEq : i = m
    · subst hEq; omega
    · have := ih (by omega); omega

/-- O(1) `inRows3x3Raw` equals the exact maximum of `tileInRows3x3` across all `ceilDiv ho th` tiles. -/
theorem inRows3x3_eq_max (h s pt ho th : Nat)
    (hs : s = 1 ∨ s = 2) (hpt : pt ≤ 1) (hth : th ≥ 1) (hho : ho ≥ 1) :
    inRows3x3Raw h s pt ho th = maxTileInRowsLinear h s pt ho th (ceilDiv ho th) := by
  unfold inRows3x3Raw
  have hcond : (th == 0 || ho == 0) = false := by simp; omega
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hnPos : 1 ≤ ceilDiv ho th := by
    unfold ceilDiv
    have hth0 : (th == 0) = false := by simp; omega
    rw [hth0]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact Nat.div_pos (by omega) (by omega)
  generalize hn : ceilDiv ho th = n at hnPos ⊢
  by_cases hn1 : n ≤ 1
  · have hnEq : n = 1 := by omega
    simp only [hn1, ↓reduceIte]
    rw [hnEq]
    simp [maxTileInRowsLinear]
  · simp only [hn1, ↓reduceIte]
    by_cases hn2 : n = 2
    · simp only [hn2, beq_self_eq_true, ↓reduceIte, maxTileInRowsLinear]
      omega
    · have hn2b : (n == 2) = false := by simp [hn2]
      simp only [hn2b, Bool.false_eq_true, ↓reduceIte]
      have hn3 : 3 ≤ ceilDiv ho th := by omega
      have hLastLe := tileInRows3x3_le_tile1 h s pt ho th (n - 1) hs hpt hth hn3 (by omega)
      have hLinLe := maxTileInRowsLinear_le h s pt ho th hs hpt hth hn3 n
      have h0Le := tile_le_maxTileInRowsLinear h s pt ho th n 0 (by omega)
      have h1Le := tile_le_maxTileInRowsLinear h s pt ho th n 1 (by omega)
      omega

-- ============================================================================
-- 6. Milestone 3 safety invariants (PE anti-hang, 128B LUT alignment, peTile packing)
-- ============================================================================

/-- PE anti-hang channel stride invariant: rounding width up to 8 never violates the
    hardware `l2ChanStride >= 2 * min(w, T)` minimum for any `w, T : Nat`. -/
theorem pe_antihang_chanStride_ge (w T : Nat) :
    2 * min w T ≤ 2 * min (alignUp w 8) T := by
  have h : w ≤ alignUp w 8 := alignUp_ge w 8
  omega

/-- PE 64-byte DMA line floor invariant: for `P = 1` DMA-fed ports, using `max T 32`
    both dominates the base `2 * min(w, T)` anti-hang bound and guarantees `>= 64` bytes
    whenever `alignUp w 8 >= 32`. -/
theorem pe_dma_line_floor_ge (w T : Nat) :
    2 * min w T ≤ 2 * min (alignUp w 8) (max T 32) ∧
    (32 ≤ alignUp w 8 → 64 ≤ 2 * min (alignUp w 8) (max T 32)) := by
  have h : w ≤ alignUp w 8 := alignUp_ge w 8
  constructor <;> omega

/-- Prepending a 128-byte LUT table preserves 64-byte DMA line alignment for every chunk offset. -/
theorem fused_lut_align64 (off : Nat) (h : off % 64 = 0) :
    (off + lutTableBytes) % 64 = 0 := by
  unfold lutTableBytes
  omega

/-- `peTile` packing bound: any legal `(k <= 9, m <= 5)` packs cleanly into 8 bits (`< 256`). -/
theorem peTile_pack_lt_256 (k m : Nat) (hk : k ≤ 9) (hm : m ≤ 5) :
    (m <<< 4) ||| k < 256 := by
  have h1 : m <<< 4 < 2 ^ 8 := by
    rw [Nat.shiftLeft_eq]
    omega
  have h2 : k < 2 ^ 8 := by omega
  have hor := Nat.or_lt_two_pow h1 h2
  omega

/-- Production `peTileM` is always `<= 5` whenever `k >= 4`. -/
theorem peTileM_le_5 (twoSource : Bool) (k th : Nat) (hk : 4 ≤ k) :
    peTileM twoSource k th ≤ 5 := by
  unfold peTileM peMaxK
  cases twoSource <;> dsimp <;> omega

/-- Production `peDirectResBytes` always reserves at least 2048 bytes of L2 headroom. -/
theorem peDirectResBytes_ge_2048 (outC drow th : Nat) :
    2048 ≤ peDirectResBytes outC drow th := by
  unfold peDirectResBytes
  have hge := alignUp_ge (max 2048 (min (outC * drow * th) (4 * drow * th))) Vane.Program.dmaLineBytes
  omega

/-- Production `peDirectResBytes` is always 64-byte DMA-line aligned. -/
theorem peDirectResBytes_dvd64 (outC drow th : Nat) :
    peDirectResBytes outC drow th % 64 = 0 := by
  unfold peDirectResBytes
  exact alignUp_dvd _ 64 (by omega)

/-- Production `neActDirectResBytes` is always strictly positive (`>= 512` bytes). -/
theorem neActDirectResBytes_pos (f fat : Nat) :
    0 < neActDirectResBytes f fat := by
  unfold neActDirectResBytes
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hpow : 0 < 2 ^ (f + fat) := Nat.two_pow_pos (f + fat)
  omega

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
  dsimp only at hv
  obtain ⟨hkLo, hv⟩ := except_if_err_ok hv
  obtain ⟨hkHi, hv⟩ := except_if_err_ok hv
  obtain ⟨hth0, hv⟩ := except_if_err_ok hv
  obtain ⟨hthHi, hv⟩ := except_if_err_ok hv
  obtain ⟨_, hv⟩ := except_if_err_ok hv
  obtain ⟨_, hv⟩ := except_if_err_ok hv
  obtain ⟨_, hv⟩ := except_if_err_ok hv
  obtain ⟨hL2, _⟩ := except_if_err_ok hv
  have hthNe : t.tileHeight ≠ 0 := by simpa using hth0
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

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
  obtain ⟨_, hv⟩ := except_if_err_ok hv
  obtain ⟨_, hv⟩ := except_if_err_ok hv
  obtain ⟨_, hv⟩ := except_if_err_ok hv
  obtain ⟨hLogNE, hv⟩ := except_if_err_ok hv
  obtain ⟨hFat, hv⟩ := except_if_err_ok hv
  obtain ⟨hFfat, hv⟩ := except_if_err_ok hv
  obtain ⟨hWu, hv⟩ := except_if_err_ok hv
  obtain ⟨hShPref, hv⟩ := except_if_err_ok hv
  obtain ⟨hShMax, hv⟩ := except_if_err_ok hv
  dsimp only at hv
  obtain ⟨_, hv⟩ := except_if_err_ok hv
  obtain ⟨hth0, hv⟩ := except_if_err_ok hv
  obtain ⟨hthHi, hv⟩ := except_if_err_ok hv
  obtain ⟨hL2, _⟩ := except_if_err_ok hv
  have hthNe : t.tileHeight ≠ 0 := by simpa using hth0
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩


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
    simp only [sh, ConvSpec.outH, ConvSpec.is1x1, ConvSpec.kh, ConvSpec.kw, ConvSpec.sy, ConvSpec.sx]
    have hp1 : decide (pt > 1) = false := decide_eq_false (by omega)
    have hp2 : decide (pb > 1) = false := decide_eq_false (by omega)
    have hp3 : decide (h + pt + pb < 3) = false := decide_eq_false (by omega)
    simp only [Option.getD_none, hp1, hp2, hp3]
    rfl
  have houtPos : sh.outH ≥ 1 := by omega
  have hptEq : sh.padTop = pt := by
    simp [sh, ConvSpec.padTop, ConvSpec.is1x1, ConvSpec.kh, ConvSpec.kw, ConvSpec.sy, ConvSpec.sx]
  have hin : inRowsConv sh th = maxTileInRowsLinear h 1 pt sh.outH th (ceilDiv sh.outH th) := by
    have hptLe : decide (pt ≤ 1) = true := decide_eq_true hpt
    simp only [inRowsConv, sh, hptEq, ConvSpec.is1x1, ConvSpec.kh, ConvSpec.kw, ConvSpec.sy, ConvSpec.sx,
      Option.getD_none, hptLe]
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
  have hPlane : baseOff + h * rowStride ≤ planeStride := by
    show y0 * rowStride + h * rowStride ≤ hFull * rowStride
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right rowStride hy
  have hSpan : baseOff + extent ≤ c * planeStride := by
    have hcEq : c = (c - 1) + 1 := by omega
    have hmul : c * planeStride = (c - 1) * planeStride + planeStride := by
      conv => lhs; rw [hcEq, Nat.add_mul, Nat.one_mul]
    show baseOff + ((c - 1) * planeStride + h * rowStride) ≤ c * planeStride
    rw [hmul]
    omega
  exact ⟨hPlane, hSpan⟩

-- ============================================================================
-- 11. Milestone 5B pooling & reduction layouts, row bounds, and axis conservation
-- ============================================================================

theorem peReduceOpLayout_valid : (validateWordLayout peReduceOpLayout).isOk = true := by decide

theorem neChanReduceGroupsLayout_valid : (validateWordLayout neChanReduceGroupsLayout).isOk = true := by decide

theorem peReduceOp_roundTrip (reducer preOp postOp : UInt32)
    (hr : reducer < 4) (hpre : preOp < 32) (hpost : postOp < 4) :
    ∃ w, encodeWord peReduceOpLayout #[("reducer", reducer), ("preOp", preOp), ("postOp", postOp)] = .ok w ∧
         decodeFieldChecked peReduceOpLayout w "reducer" = .ok reducer ∧
         decodeFieldChecked peReduceOpLayout w "preOp" = .ok preOp ∧
         decodeFieldChecked peReduceOpLayout w "postOp" = .ok postOp := by
  have h1 : ¬ reducer.toNat ≥ 4 := u32_not_ge_of_lt hr
  have h2 : ¬ preOp.toNat ≥ 32 := u32_not_ge_of_lt hpre
  have h3 : ¬ postOp.toNat ≥ 4 := u32_not_ge_of_lt hpost
  have henc : encodeWord peReduceOpLayout #[("reducer", reducer), ("preOp", preOp), ("postOp", postOp)] =
      .ok ((((0 : UInt32) ||| (reducer <<< 0)) ||| (preOp <<< 4)) ||| (postOp <<< 12)) := by
    change (if reducer.toNat ≥ 4 then _ else if preOp.toNat ≥ 32 then _ else if postOp.toNat ≥ 4 then _ else _) = _
    simp only [h1, h2, h3, ↓reduceIte]
    rfl
  exact ⟨_, henc,
    encodeWord_decodeFieldChecked _ _ _ "reducer" reducer henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "preOp" preOp henc rfl,
    encodeWord_decodeFieldChecked _ _ _ "postOp" postOp henc rfl⟩

theorem neChanReduceGroups_roundTrip (chanCount : UInt32) (hc : chanCount < 65536) :
    ∃ w, encodeWord neChanReduceGroupsLayout #[("chanCount", chanCount)] = .ok w ∧
         decodeFieldChecked neChanReduceGroupsLayout w "chanCount" = .ok chanCount := by
  have h1 : ¬ chanCount.toNat ≥ 65536 := u32_not_ge_of_lt hc
  have henc : encodeWord neChanReduceGroupsLayout #[("chanCount", chanCount)] =
      .ok ((0 : UInt32) ||| (chanCount <<< 16)) := by
    change (if chanCount.toNat ≥ 65536 then _ else _) = _
    simp only [h1, ↓reduceIte]
    rfl
  exact ⟨_, henc, encodeWord_decodeFieldChecked _ _ _ "chanCount" chanCount henc rfl⟩

private theorem poolTileRows_le_used (usedH kh sh pt oh th : Nat) (isNe : Bool) (i : Nat) :
    poolTileRows usedH kh sh pt oh th isNe i ≤ usedH := by
  unfold poolTileRows
  dsimp only
  split
  · exact Nat.zero_le usedH
  · exact Nat.le_trans (Nat.sub_le _ _) (Nat.min_le_left _ _)

private theorem poolInRowsAux_le_used (usedH kh sh pt oh th : Nat) (isNe : Bool) (n : Nat) :
    poolInRowsAux usedH kh sh pt oh th isNe n ≤ usedH := by
  induction n with
  | zero => exact Nat.zero_le usedH
  | succ k ih =>
    unfold poolInRowsAux
    have ht := poolTileRows_le_used usedH kh sh pt oh th isNe k
    omega

/-- For any valid row tile height `th >= 1` (indeed any `th`), the maximum input rows buffered
    per tile `poolInRows` never exceeds the active input extent `usedH`. -/
theorem poolInRows_le_used (usedH kh sh pt oh th : Nat) (isNe : Bool) :
    poolInRows usedH kh sh pt oh th isNe ≤ usedH := by
  unfold poolInRows
  split
  · exact Nat.zero_le usedH
  · exact poolInRowsAux_le_used usedH kh sh pt oh th isNe (ceilDiv oh th)

/-- Conservation of `(C, H)` elements across all 4D PE reduction axis mappings:
    `sN * sC * sH * sD = C * H` for every `(rc, rh)` subset. -/
theorem peReduceAxes_product (c h : Nat) (rc rh : Bool) :
    let m := peReduceAxes c h rc rh
    m.sN * m.sC * m.sH * m.sD = c * h := by
  cases rc <;> cases rh <;> unfold peReduceAxes <;> dsimp only
  · split
    · rename_i hc
      have hc1 : c = 1 := by simpa using hc
      subst hc1
      simp
    · simp only [Nat.mul_one]
      exact Nat.mul_comm h c
  · simp
  · simp only [Nat.one_mul, Nat.mul_one]
    exact Nat.mul_comm h c
  · split
    · simp
    · simp only [Nat.one_mul]
      exact Nat.mul_comm h c

-- ============================================================================
-- 12. Milestone 6A declarative TargetProfile universal invariants
-- ============================================================================

theorem target_profile_cpuSubtype_roundtrip (t : Target) :
    Target.ofCpuSubtype? t.profile.cpuSubtype = some t := by
  cases t <;> rfl

theorem target_profile_name_roundtrip (t : Target) :
    Target.parse? t.profile.name = some t := by
  cases t <;> decide

theorem target_profile_defaultPrologue_valid (t : Target) :
    t.profile.isValidPrologue t.profile.defaultPrologue = true := by
  cases t <;> decide

theorem target_profile_neCfgLayout_valid (t : Target) :
    (validateWordLayout (neCfgLayout t)).isOk = true := by
  cases t <;> decide

theorem target_profile_neCfg_sparse_bit_clear (t : Target) :
    (t.profile.neCfgValue &&& ((1 : UInt32) <<< 8)) = 0 := by
  cases t <;> decide

theorem target_profile_dense3x3_ocg_le_four (t : Target) :
    t.profile.dense3x3Stride1MaxOcg ≤ 4 := by
  cases t <;> decide

theorem target_profile_poolMultiStripMinW_pos (t : Target) :
    t.profile.poolMultiStripMinW > 0 := by
  cases t <;> decide

theorem target_profile_header4_disjoint_firstBit (t : Target) :
    (t.profile.taskHeader4Base &&& taskHeader4FirstBit) = 0 ∧
    (t.profile.taskHeader4EdgeBits &&& taskHeader4FirstBit) = 0 := by
  cases t <;> decide

theorem target_profile_isValidPrologue_binary (t : Target) (p : UInt32)
    (h : t.profile.isValidPrologue p = true) : p = 0 ∨ p = 1 := by
  cases t <;> simp [Target.profile, TargetProfile.isValidPrologue] at h
  · right; exact h
  · rcases h with h1 | h0
    · right; exact h1
    · left; exact h0

theorem target_profile_conv1x1MaxCout_pos (t : Target) (f ocg : Nat) :
    t.profile.conv1x1MaxCout f ocg > 0 := by
  unfold TargetProfile.conv1x1MaxCout
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.two_pow_pos _

end Vane.Proofs
