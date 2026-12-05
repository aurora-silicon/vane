module

public import Vane.Binary
public import Vane.TaskStream
public import Vane.Alloc
public import Vane.Tiling
public import Vane.Verify
public import Vane.View
public import Vane.Matmul
public import Vane.Conv
public import Vane.Proofs.WordLayout
public import Vane.Proofs.Alloc

@[expose] public section

namespace Vane.Proofs

open Vane.Binary
open Vane.TaskStream
open Vane.Alloc
open Vane.Tiling
open Vane.Verify
open Vane.View
open Vane.Matmul
open Vane.Conv

-- ============================================================================
-- 20. Compiler Tiling / Plan Legality Bridge (Vane.Matmul, Vane.Tiling, Vane.Conv)
-- ============================================================================

private theorem findFirstSome_eq_some {α β : Type} {xs : List α} {f : α → Option β} {y : β}
    (h : findFirstSome xs f = some y) : ∃ x ∈ xs, f x = some y := by
  induction xs with
  | nil => simp [findFirstSome] at h
  | cons hd tl ih =>
    unfold findFirstSome at h
    cases hhd : f hd with
    | some z =>
      simp only [hhd, Option.some.injEq] at h
      subst h
      exact ⟨hd, List.mem_cons_self, hhd⟩
    | none =>
      simp only [hhd] at h
      obtain ⟨x, hx, hfx⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

private theorem mem_natRange_iff (lo hi x : Nat) :
    x ∈ natRange lo hi ↔ lo ≤ x ∧ x < hi := by
  have haux : ∀ d lo, d = hi - lo → (x ∈ natRange lo hi ↔ lo ≤ x ∧ x < hi) := by
    intro d
    induction d with
    | zero =>
      intro lo hd
      have hnot : ¬ lo < hi := by omega
      unfold natRange
      simp only [hnot, ↓reduceDIte, List.not_mem_nil, false_iff]
      omega
    | succ r ih =>
      intro lo hd
      have hlt : lo < hi := by omega
      unfold natRange
      simp only [hlt, ↓reduceDIte, List.mem_cons, ih (lo + 1) (by omega)]
      omega
  exact haux (hi - lo) lo rfl

/-- `ceilLog2 m` covers `m` (`m ≤ 2 ^ ceilLog2 m`) for all `m ≥ 1`, and `ceilLog2 m ≤ 4` for `m ≤ 16`. -/
theorem ceilLog2_spec (m : Nat) :
    (1 ≤ m → m ≤ 2 ^ ceilLog2 m) ∧ (m ≤ 16 → ceilLog2 m ≤ 4) := by
  constructor
  · intro hm
    unfold ceilLog2
    split
    · omega
    · have hpos : m - 1 ≠ 0 := by omega
      have hlt : m - 1 < 2 ^ (Nat.log2 (m - 1) + 1) := by
        have h := Nat.lt_log2_self (n := m - 1)
        exact Nat.log2_lt hpos |>.mp (Nat.lt_succ_self _)
      omega
  · intro hm16
    have hcases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨
        m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `matmulChunkSize k` is always 64-byte aligned and covers `2 * k` fp16 bytes. -/
theorem matmulChunkSize_aligned (k : Nat) :
    matmulChunkSize k % 64 = 0 ∧ 2 * k ≤ matmulChunkSize k := by
  unfold matmulChunkSize
  exact ⟨alignUp_dvd (2 * k) 64 (by omega), alignUp_ge (2 * k) 64⟩

/-- Any `MatmulSpec` accepted by `validateMatmulSpec` satisfies all dimension and 64 KiB chunk bounds. -/
theorem validateMatmulSpec_bounds (spec : MatmulSpec)
    (h : validateMatmulSpec spec = .ok ()) :
    1 ≤ spec.b ∧ spec.b ≤ 65535 ∧
    1 ≤ spec.m ∧ spec.m ≤ 2048 ∧
    1 ≤ spec.k ∧ spec.k ≤ 65535 ∧
    1 ≤ spec.n ∧ spec.n ≤ 65535 ∧
    matmulChunkSize spec.k ≤ maxKernelChunkBytes := by
  unfold validateMatmulSpec at h
  obtain ⟨hb, h⟩ := except_if_do_throw_ok h
  obtain ⟨hm, h⟩ := except_if_do_throw_ok h
  obtain ⟨hk, h⟩ := except_if_do_throw_ok h
  obtain ⟨hn, h⟩ := except_if_do_throw_ok h
  obtain ⟨_, h⟩ := except_if_do_throw_ok h
  dsimp only at h
  obtain ⟨hcs, _⟩ := except_if_do_throw_ok h
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hb hm hk hn
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Any scratch transpose planned by `planMatmulScratchTranspose` has a 64-byte-aligned scratch
    allocation covering the full `[B, cols, 1, rows]` fp16 output tensor span. -/
theorem planMatmulScratchTranspose_aligned_and_covers
    (b rows cols : Nat) (cp : ViewCopy) (reqScratch : Nat)
    (h : planMatmulScratchTranspose b rows cols = .ok (cp, reqScratch)) :
    reqScratch % 64 = 0 ∧ b * cols * alignUp (2 * rows) 64 ≤ reqScratch := by
  unfold planMatmulScratchTranspose at h
  obtain ⟨_, h1⟩ := except_if_do_throw_ok h
  split at h1
  · rename_i h11
    simp only [Bool.and_eq_true, beq_iff_eq] at h11
    rcases h11 with ⟨rfl, rfl⟩
    injection h1 with hpair
    injection hpair with _ hreq
    rw [← hreq]
    have hal : alignUp (2 * 1) 64 = 64 := by decide
    have hdma : Vane.Program.dmaLineBytes = 64 := rfl
    rw [hdma, hal]
    exact ⟨alignUp_dvd _ 64 (by omega), by simpa using alignUp_ge (b * 64) 64⟩
  · obtain ⟨_, h2⟩ := except_if_do_throw_ok h1
    injection h2 with hpair
    injection hpair with _ hreq
    rw [← hreq]
    have hdma : Vane.Program.dmaLineBytes = 64 := rfl
    rw [hdma]
    exact ⟨alignUp_dvd _ 64 (by omega), Nat.le_trans (Nat.le_max_left _ _) (alignUp_ge _ 64)⟩

private theorem maxEndOf_le (rs : List Range) (cap : Nat) (h : ∀ r ∈ rs, r.hi ≤ cap) :
    maxEndOf rs ≤ cap := by
  unfold maxEndOf
  have haux : ∀ acc, acc ≤ cap → rs.foldl (fun a r => max a r.hi) acc ≤ cap := by
    induction rs with
    | nil => intro acc ha; exact ha
    | cons r rest ih =>
      intro acc ha
      simp only [List.foldl_cons]
      have hr : r.hi ≤ cap := h r List.mem_cons_self
      exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) (max acc r.hi) (by omega)
  exact haux 0 (Nat.zero_le cap)

private theorem option_ite_none_eq_some {α : Type} {c : Prop} [Decidable c] {x : Option α} {v : α}
    (h : (if c then x else none) = some v) : c ∧ x = some v := by
  by_cases hc : c
  · simp [hc] at h; exact ⟨hc, h⟩
  · simp [hc] at h

/-- Direct legality bridge for production `chooseMatmulTaskPlan`: whenever it returns `.ok plan`,
    the plan satisfies every structural, bitfield, coverage, strip-width, and 2 MiB L2 capacity
    bound enforced by `Vane/Verify.lean`. -/
theorem chooseMatmulTaskPlan_legal
    (target : Target) (m k n : Nat) (srcIsL2 resIsL2 : Bool)
    (occupied : List Range) (plan : MatmulTaskPlan)
    (hok : chooseMatmulTaskPlan target m k n srcIsL2 resIsL2 occupied = .ok plan) :
    1 ≤ m ∧ m ≤ 16 ∧
    1 ≤ k ∧ 1 ≤ n ∧ n ≤ 65535 ∧
    plan.tiling.f = ceilLog2 m ∧
    plan.tiling.logNE = plan.tiling.f ∧
    plan.tiling.f ≤ 4 ∧
    m ≤ 2 ^ plan.tiling.f ∧
    plan.tiling.fat = 0 ∧
    plan.tiling.ocg = 0 ∧
    plan.tiling.tileHeight = 1 ∧
    plan.tiling.shPref ≤ plan.tiling.shMax ∧
    plan.tiling.shMax ≤ 4 ∧
    8 ≤ stripWidth plan.tiling ∧ stripWidth plan.tiling ≤ 256 ∧
    ((∀ r ∈ occupied, r.hi ≤ l2CapacityBytes) → plan.l2TaskPeak ≤ l2CapacityBytes) := by
  unfold chooseMatmulTaskPlan at hok
  obtain ⟨hdims, hok⟩ := except_if_err_ok hok
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hdims
  have hm1 : 1 ≤ m := by omega
  have hm16 : m ≤ 16 := by omega
  have hk1 : 1 ≤ k := by omega
  have hn1 : 1 ≤ n := by omega
  have hn65 : n ≤ 65535 := by omega
  dsimp only at hok
  split at hok
  · rename_i p hch
    simp only [Except.ok.injEq] at hok
    subst hok
    obtain ⟨wantDirect, _, h1⟩ := findFirstSome_eq_some hch
    obtain ⟨shPref, hshPrefMem, h2⟩ := findFirstSome_eq_some h1
    split at h2
    · rename_i hstrip
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hstrip
      split at h2
      · rename_i hshMaxStart
        obtain ⟨shMax, hshMaxMem, hcand⟩ := findFirstSome_eq_some h2
        rw [mem_natRange_iff] at hshPrefMem hshMaxMem
        unfold tryMatmulPlanCandidate at hcand
        dsimp only at hcand
        obtain ⟨_, hcand⟩ := option_ite_none_eq_some hcand
        obtain ⟨⟨sb, rb, pk⟩, hpl, hpEq⟩ := Option.map_eq_some_iff.mp hcand
        subst hpEq
        dsimp only
        have hcl := ceilLog2_spec m
        have hpeak : (∀ r ∈ occupied, r.hi ≤ l2CapacityBytes) → pk ≤ l2CapacityBytes := by
          intro hocc
          have hmaxOcc := maxEndOf_le occupied l2CapacityBytes hocc
          cases srcIsL2 <;> cases resIsL2 <;> simp only [Bool.and_true, Bool.and_false, Bool.not_true,
            Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hpl
          · split at hpl
            · cases hpl
            · rename_i sb' hf1
              split at hpl
              · cases hpl
              · rename_i rb' hf2
                simp only [Option.some.injEq, Prod.mk.injEq] at hpl
                rcases hpl with ⟨rfl, rfl, rfl⟩
                have hs1 := (findFreeOffset_sound _ _ _ _ hf1).1
                have hs2 := (findFreeOffset_sound _ _ _ _ hf2).1
                have ha1 := alignUp_ge (k * (2 * min (alignUp n 8) (max ((128 : Nat) >>> shPref) 32))) Vane.Program.dmaLineBytes
                have ha2 := alignUp_ge (if decide (target.profile.directThreshold 0 shMax ≥ min 32 n) = true then ((1 : Nat) <<< ceilLog2 m) * 512 else m * (2 * min (alignUp n 8) (max ((128 : Nat) >>> shPref) 32))) Vane.Program.dmaLineBytes
                omega
          · obtain ⟨sb', hf1, hpl⟩ := Option.map_eq_some_iff.mp hpl
            simp only [Prod.mk.injEq] at hpl
            rcases hpl with ⟨rfl, rfl, rfl⟩
            have hs1 := (findFreeOffset_sound _ _ _ _ hf1).1
            have ha1 := alignUp_ge (k * (2 * min (alignUp n 8) (max ((128 : Nat) >>> shPref) 32))) Vane.Program.dmaLineBytes
            omega
          · obtain ⟨rb', hf1, hpl⟩ := Option.map_eq_some_iff.mp hpl
            simp only [Prod.mk.injEq] at hpl
            rcases hpl with ⟨rfl, rfl, rfl⟩
            have hs1 := (findFreeOffset_sound _ _ _ _ hf1).1
            have ha1 := alignUp_ge (if decide (target.profile.directThreshold 0 shMax ≥ min 32 n) = true then ((1 : Nat) <<< ceilLog2 m) * 512 else m * (2 * min (alignUp n 8) (max ((128 : Nat) >>> shPref) 32))) Vane.Program.dmaLineBytes
            omega
          · simp only [Option.some.injEq, Prod.mk.injEq] at hpl
            rcases hpl with ⟨_, _, rfl⟩
            exact hmaxOcc
        refine ⟨hm1, hm16, hk1, hn1, hn65, rfl, rfl, hcl.2 hm16, hcl.1 hm1, rfl, rfl, rfl,
          by omega, by omega, ?_, ?_, hpeak⟩
        · simpa [stripWidth] using hstrip.1
        · simpa [stripWidth] using hstrip.2
      · simp at h2
    · simp at h2
  · cases hok

/-- Full legality bounds extracted from `validateConvTiling`: covers `logNE`, `fat`, `f`, `wu`,
    `ocg`, `cout` coverage, `stripWidth`, `shPref`, `shMax`, `tileHeight`, 64-byte L2 alignment,
    and the 2 MiB L2 SRAM capacity cap. -/
theorem validateConvTiling_full_bounds
    (target : Target) (sh : ConvSpec) (t : Tiling)
    (extraChunkBytes : Nat := 0) (hasBiasInKernel : Bool := false)
    (h : validateConvTiling target sh t extraChunkBytes hasBiasInKernel = .ok ()) :
    t.logNE ≤ 4 ∧
    t.fat ≤ 1 ∧
    t.f + t.fat ≤ t.logNE ∧
    t.wu ≤ 3 ∧
    (sh.effMode = .depthwise → t.ocg = 0) ∧
    (sh.effMode = .dense →
      t.ocg ≤ (if !sh.is1x1 && sh.sx == 1 && sh.sy == 1 then target.profile.dense3x3Stride1MaxOcg else 4)) ∧
    (sh.effMode = .dense → sh.is1x1 = true → sh.cout ≤ target.profile.conv1x1MaxCout t.f t.ocg) ∧
    8 ≤ stripWidth t ∧ stripWidth t ≤ 256 ∧
    t.shPref ≤ t.shMax ∧ t.shMax ≤ 4 ∧
    1 ≤ t.tileHeight ∧ t.tileHeight ≤ sh.outH ∧
    resBaseBytesConv sh t % 64 = 0 ∧
    l2UseBytesConv target sh t ≤ l2CapacityBytes := by
  unfold validateConvTiling at h
  obtain ⟨⟨⟩, hsaf, hpol⟩ := except_bind_ok h
  unfold validateConvSafety at hsaf
  obtain ⟨⟨⟩, _, hsaf⟩ := except_bind_ok hsaf
  obtain ⟨hLogNE, hsaf⟩ := except_if_err_ok hsaf
  obtain ⟨hFat, hsaf⟩ := except_if_err_ok hsaf
  obtain ⟨hFfat, hsaf⟩ := except_if_err_ok hsaf
  obtain ⟨hWu, hsaf⟩ := except_if_err_ok hsaf
  obtain ⟨⟨⟩, hocg, hsaf⟩ := except_bind_ok hsaf
  obtain ⟨⟨⟩, hcov, hsaf⟩ := except_bind_ok hsaf
  dsimp only at hsaf
  obtain ⟨hstrip, hsaf⟩ := except_if_err_ok hsaf
  obtain ⟨hSh, hsaf⟩ := except_if_err_ok hsaf
  obtain ⟨hShMax, hsaf⟩ := except_if_err_ok hsaf
  obtain ⟨hTh, hsaf⟩ := except_if_err_ok hsaf
  obtain ⟨hL2, _⟩ := except_if_err_ok hsaf
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hstrip
  have hThNe : t.tileHeight ≠ 0 := by simpa using hTh
  unfold validateConvChooserPolicy at hpol
  dsimp only at hpol
  obtain ⟨_, hpol⟩ := except_if_do_throw_ok hpol
  obtain ⟨_, hpol⟩ := except_if_do_throw_ok hpol
  obtain ⟨_, hpol⟩ := except_if_do_throw_ok hpol
  obtain ⟨hthHo, _⟩ := except_if_do_throw_ok hpol
  have hocgDw : sh.effMode = .depthwise → t.ocg = 0 := by
    intro hdw
    unfold validateConvOcgSafety at hocg
    rw [hdw] at hocg
    obtain ⟨h0, _⟩ := except_if_err_ok hocg
    simpa using h0
  have hocgDense : sh.effMode = .dense →
      t.ocg ≤ (if !sh.is1x1 && sh.sx == 1 && sh.sy == 1 then target.profile.dense3x3Stride1MaxOcg else 4) := by
    intro hd
    unfold validateConvOcgSafety at hocg
    rw [hd] at hocg
    dsimp only at hocg
    obtain ⟨hle, _⟩ := except_if_err_ok hocg
    omega
  have hcov1x1 : sh.effMode = .dense → sh.is1x1 = true →
      sh.cout ≤ target.profile.conv1x1MaxCout t.f t.ocg := by
    intro hd hk1
    unfold validateConvCoverageSafety at hcov
    rw [hd] at hcov
    dsimp only at hcov
    simp only [hk1, ↓reduceIte] at hcov
    obtain ⟨hle, _⟩ := except_if_err_ok hcov
    omega
  exact ⟨by omega, by omega, by omega, by omega, hocgDw, hocgDense, hcov1x1,
    by omega, by omega, by omega, by omega, by omega, by omega,
    alignUp_dvd _ 64 (by omega), by omega⟩

/-- Any tiling returned by production `chooseConvTiling` passes `validateConvTiling`. -/
theorem chooseConvTiling_valid
    (target : Target) (sh : ConvSpec) (t : Tiling)
    (extraChunkBytes : Nat := 0) (hasBiasInKernel : Bool := false)
    (h : chooseConvTiling target sh extraChunkBytes hasBiasInKernel = .ok t) :
    validateConvTiling target sh t extraChunkBytes hasBiasInKernel = .ok () := by
  unfold chooseConvTiling at h
  obtain ⟨⟨⟩, _, h⟩ := except_bind_ok h
  dsimp only at h
  split at h
  · rename_i cand hch
    simp only [Except.ok.injEq] at h
    subst h
    obtain ⟨logNE, _, h1⟩ := findFirstSome_eq_some hch
    obtain ⟨fat, _, h2⟩ := findFirstSome_eq_some h1
    obtain ⟨f, _, h3⟩ := findFirstSome_eq_some h2
    split at h3
    · split at h3
      · cases h3
      · obtain ⟨shPref, _, h4⟩ := findFirstSome_eq_some h3
        split at h4
        · split at h4
          · obtain ⟨shMax, _, h5⟩ := findFirstSome_eq_some h4
            split at h5
            · split at h5
              · rename_i hv
                simp only [Option.some.injEq] at h5
                subst h5
                exact hv
              · cases h5
            · simp at h5
          · simp at h4
        · simp at h4
    · simp at h3
  · cases h

/-- Direct legality bridge for production `chooseConvTiling`: every `.ok t` satisfies all hardware
    safety bounds, `ocg` & channel-coverage bounds, strip width, alignment, and the 2 MiB L2 cap. -/
theorem chooseConvTiling_legal
    (target : Target) (sh : ConvSpec) (t : Tiling)
    (extraChunkBytes : Nat := 0) (hasBiasInKernel : Bool := false)
    (h : chooseConvTiling target sh extraChunkBytes hasBiasInKernel = .ok t) :
    t.logNE ≤ 4 ∧ t.fat ≤ 1 ∧ t.f + t.fat ≤ t.logNE ∧ t.wu ≤ 3 ∧
    (sh.effMode = .depthwise → t.ocg = 0) ∧
    (sh.effMode = .dense →
      t.ocg ≤ (if !sh.is1x1 && sh.sx == 1 && sh.sy == 1 then target.profile.dense3x3Stride1MaxOcg else 4)) ∧
    (sh.effMode = .dense → sh.is1x1 = true → sh.cout ≤ target.profile.conv1x1MaxCout t.f t.ocg) ∧
    8 ≤ stripWidth t ∧ stripWidth t ≤ 256 ∧
    t.shPref ≤ t.shMax ∧ t.shMax ≤ 4 ∧
    1 ≤ t.tileHeight ∧ t.tileHeight ≤ sh.outH ∧
    resBaseBytesConv sh t % 64 = 0 ∧
    l2UseBytesConv target sh t ≤ l2CapacityBytes :=
  validateConvTiling_full_bounds target sh t extraChunkBytes hasBiasInKernel
    (chooseConvTiling_valid target sh t extraChunkBytes hasBiasInKernel h)

/-- Direct legality bridge for 1x1 conv tiling (`chooseTiling`): every `.ok t` satisfies
    `ocg ≤ 4`, `Cout ≤ 2^(f + ocg + bonus)`, alignment, and `l2UseBytes ≤ 2 MiB`. -/
theorem chooseTiling_conv1x1_legal
    (target : Target) (sh : Conv1x1Shape) (t : Tiling)
    (h : chooseTiling target sh = .ok t) :
    t.logNE ≤ 4 ∧ t.fat ≤ 1 ∧ t.f + t.fat ≤ t.logNE ∧ t.wu ≤ 3 ∧
    t.ocg ≤ 4 ∧
    sh.cout ≤ target.profile.conv1x1MaxCout t.f t.ocg ∧
    8 ≤ stripWidth t ∧ stripWidth t ≤ 256 ∧
    t.shPref ≤ t.shMax ∧ t.shMax ≤ 4 ∧
    1 ≤ t.tileHeight ∧ t.tileHeight ≤ sh.h ∧
    l2UseBytes target sh t ≤ l2CapacityBytes := by
  have hb := chooseConvTiling_legal target sh.toConvSpec t 0 false h
  have heff : sh.toConvSpec.effMode = .dense := rfl
  have hk1 : sh.toConvSpec.is1x1 = true := rfl
  have hocg4 := hb.2.2.2.2.2.1 heff
  have hcov := hb.2.2.2.2.2.2.1 heff hk1
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hocg4, hcov,
    hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Direct legality bridge for 3x3 conv tiling (`chooseConv3x3Tiling`): every `.ok t` satisfies
    `ocg` bounds, strip width, tile height, and `l2UseBytes3x3 ≤ 2 MiB`. -/
theorem chooseConv3x3Tiling_legal
    (target : Target) (sh : Conv3x3Shape) (t : Tiling)
    (h : chooseConv3x3Tiling target sh = .ok t) :
    t.logNE ≤ 4 ∧ t.fat ≤ 1 ∧ t.f + t.fat ≤ t.logNE ∧ t.wu ≤ 3 ∧
    (sh.effMode = .depthwise → t.ocg = 0) ∧
    (sh.effMode = .dense →
      t.ocg ≤ (if sh.stride == 1 then target.profile.dense3x3Stride1MaxOcg else 4)) ∧
    8 ≤ stripWidth t ∧ stripWidth t ≤ 256 ∧
    t.shPref ≤ t.shMax ∧ t.shMax ≤ 4 ∧
    1 ≤ t.tileHeight ∧ t.tileHeight ≤ sh.outH ∧
    l2UseBytes3x3 target sh t ≤ l2CapacityBytes := by
  have hb := chooseConvTiling_legal target sh.toConvSpec t 0 false h
  have hocg : sh.effMode = .dense →
      t.ocg ≤ (if sh.stride == 1 then target.profile.dense3x3Stride1MaxOcg else 4) := by
    intro hd
    have h1 := hb.2.2.2.2.2.1 hd
    simpa [Conv3x3Shape.toConvSpec, ConvSpec.is1x1, ConvSpec.kh, ConvSpec.kw, ConvSpec.sx, ConvSpec.sy] using h1
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hocg,
    hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem foldl_add_replicate (n s init : Nat) :
    (Array.replicate n s).foldl (· + ·) init = init + n * s := by
  induction n generalizing init with
  | zero => simp
  | succ k ih =>
    have hpush : Array.replicate (k + 1) s = (Array.replicate k s).push s := by
      apply Array.ext'
      simp [List.replicate_succ']
    rw [hpush, Array.foldl_push, ih]
    rw [Nat.succ_mul]
    omega

/-- Soundness & output-channel conservation for production `chooseConv1x1OutputSlices`:
    whenever `.ok slices` is returned, `1 ≤ slices.size ≤ 255`, the slice widths sum to exact
    `cout`, and every slice width `s ∈ slices` admits a legal single-task `chooseConvTiling`. -/
theorem chooseConv1x1OutputSlices_sound
    (target : Target) (h w cin cout : Nat)
    (extraChunkBytes : Nat := 0) (hasBias : Bool := false)
    (slices : Array Nat)
    (hok : chooseConv1x1OutputSlices target h w cin cout extraChunkBytes hasBias = .ok slices) :
    1 ≤ slices.size ∧ slices.size ≤ 255 ∧
    slices.foldl (· + ·) 0 = cout ∧
    ∀ s ∈ slices.toList,
      1 ≤ s ∧ s ≤ cout ∧
      (chooseConvTiling target { kernelSize := 1, mode := .dense, h := h, w := w, cin := cin, cout := s }
        extraChunkBytes (hasBias && s > 1)).isOk = true := by
  unfold chooseConv1x1OutputSlices at hok
  obtain ⟨⟨⟩, hsh, hok⟩ := except_bind_ok hok
  have hcoutPos : 1 ≤ cout := by
    unfold validateConvShape at hsh
    obtain ⟨_, hsh⟩ := except_if_do_throw_ok hsh
    obtain ⟨_, hsh⟩ := except_if_do_throw_ok hsh
    obtain ⟨_, hsh⟩ := except_if_do_throw_ok hsh
    obtain ⟨_, hsh⟩ := except_if_do_throw_ok hsh
    obtain ⟨hc, _⟩ := except_if_do_throw_ok hsh
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hc
    omega
  dsimp only at hok
  split at hok
  · rename_i hfit
    simp only [pure, Except.pure, Except.ok.injEq] at hok
    subst hok
    refine ⟨by simp, by simp, by simp, ?_⟩
    intro s hs
    simp only [List.mem_singleton] at hs
    subst hs
    exact ⟨hcoutPos, Nat.le_refl _, hfit⟩
  · obtain ⟨_, hok⟩ := except_if_do_throw_ok hok
    split at hok
    · rename_i sl hch
      simp only [pure, Except.pure, Except.ok.injEq] at hok
      subst hok
      obtain ⟨alignStep, _, h1⟩ := findFirstSome_eq_some hch
      obtain ⟨idx, _, htry⟩ := findFirstSome_eq_some h1
      generalize (min (cout - 1) (target.profile.conv1x1MaxCout 4 4) / alignStep) * alignStep - idx * alignStep = s at htry
      split at htry
      · cases htry
      · rename_i hsBounds
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hsBounds
        have hsPos : 1 ≤ s := by omega
        have hsLt : s < cout := by omega
        split at htry
        · cases htry
        · rename_i hnum255
          split at htry
          · rename_i hcan
            simp only [Option.some.injEq] at htry
            subst htry
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcan
            rcases hcan with ⟨hfitS, hremCase⟩
            have hdivMod : s * (cout / s) + cout % s = cout := Nat.div_add_mod cout s
            have hmulComm : (cout / s) * s = s * (cout / s) := Nat.mul_comm _ _
            have hqPos : 1 ≤ cout / s := Nat.div_pos (by omega) hsPos
            have hceilEq : ceilDiv cout s = cout / s + (if cout % s = 0 then 0 else 1) := by
              unfold ceilDiv
              have hs0 : (s == 0) = false := by simp; omega
              rw [hs0]; simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hr0 : cout % s = 0
              · simp only [hr0, ↓reduceIte, Nat.add_zero]
                have h1 : cout + s - 1 = s * (cout / s) + (s - 1) := by omega
                rw [h1, Nat.mul_add_div hsPos, show (s - 1) / s = 0 from Nat.div_eq_of_lt (by omega)]
                omega
              · simp only [hr0, ↓reduceIte]
                have hrLt : cout % s < s := Nat.mod_lt cout hsPos
                have hrPos : 1 ≤ cout % s := by omega
                have h1 : cout + s - 1 = s * (cout / s + 1) + (cout % s - 1) := by
                  rw [Nat.mul_add, Nat.mul_one]; omega
                rw [h1, Nat.mul_add_div hsPos, show (cout % s - 1) / s = 0 from Nat.div_eq_of_lt (by omega)]
            by_cases hr0 : cout % s = 0
            · simp only [hr0, beq_self_eq_true, ↓reduceIte] at hceilEq ⊢
              refine ⟨by simp; omega, by simp; omega, ?_, ?_⟩
              · rw [foldl_add_replicate]; omega
              · intro x hx
                simp only [Array.toList_replicate, List.mem_replicate] at hx
                rcases hx with ⟨_, rfl⟩
                exact ⟨hsPos, by omega, hfitS⟩
            · have hr0B : (cout % s == 0) = false := by simp [hr0]
              simp only [hr0, hr0B, Bool.false_eq_true, ↓reduceIte] at hceilEq ⊢
              have hfitRem : (chooseConvTiling target
                  { kernelSize := 1, mode := .dense, h := h, w := w, cin := cin, cout := cout % s }
                  extraChunkBytes (hasBias && decide (cout % s > 1))).isOk = true := by
                rcases hremCase with heq | hokR
                · exact absurd heq hr0
                · exact hokR
              refine ⟨by simp [Array.size_push], by simp [Array.size_push]; omega, ?_, ?_⟩
              · rw [Array.foldl_push, foldl_add_replicate]; omega
              · intro x hx
                simp only [Array.toList_push, Array.toList_replicate, List.mem_append,
                           List.mem_replicate, List.mem_singleton] at hx
                rcases hx with ⟨_, rfl⟩ | rfl
                · exact ⟨hsPos, by omega, hfitS⟩
                · have hrLt : cout % s < s := Nat.mod_lt cout hsPos
                  exact ⟨by omega, by omega, hfitRem⟩
          · cases htry
    · cases hok

end Vane.Proofs
