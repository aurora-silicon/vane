module

public import Vane.Spec.FrozenStripE2E
import all Vane.Backend.SyncAndEmit
import all Vane.Backend.ValidateDag
import Vane.Proofs.CoreIR
import Vane.Proofs.V2.BackendDag
import Vane.Proofs.V2.BackendNeAct
import Vane.Proofs.V2.BackendWStripDag
import Vane.Proofs.V2.ConcurrentSync.Core
import Vane.Proofs.V2.CoreToHwx
import Vane.Proofs.V2.DonatedConcurrent
import Vane.Proofs.V2.MachineFootprint.Refinement
import Vane.Proofs.ViewSimplify
public import Vane.Backend.ValidateStripDag
public import Vane.Backend.ValidateWStripDag

public section

/-!
# Verified End-to-End Spatial H-Strip Splitting Soundness Proof

Proves:
1. Row-band coverage (`ceilDiv_mul_ge`, `stripOutBand_lt_full`) and multi-channel strip write
   preservation (`writeRegion_preserves_other_strip_rows`) via `MemPort.inWrittenRow`.
2. Exact 1x1 and 3x3 strip-slice convolution equivalence (`strip_neConv_eval_eq`).
3. Single-strip soundness (`validateStripSteps_sound`) and outer strip induction
   (`validateStripLoop_sound` → `validateStripDagHwx_sound`).
4. Top-level theorems:
   - `backend_strip_dag_sound : Vane.Spec.S_c2_strip_dag`
   - `s_c2_strip_dag_unfolded`
   - `e2e_core_to_hwx_strip_concurrent_sound : Vane.Spec.S_e2e_core_to_hwx_strip_concurrent`
   - `s_e2e_core_to_hwx_strip_concurrent_unfolded`
-/

namespace Vane.Proofs.V2

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.Lut
open Vane.Pe
open Vane.Tiling
open Vane.IR
open Vane.Ane
open Vane.Backend.Cascade
open Vane.Backend.LayoutSelect
open Vane.Backend.ValidatePe
open Vane.Backend.ValidateNeAct
open Vane.Backend.ValidateDag
open Vane.Backend.ValidateStripDag
open Vane.Backend.ValidateWStripDag
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs

-- ============================================================================
-- 1. Row-Band Geometry, Strip Coverage & Multi-Channel Frame Preservation
-- ============================================================================

private theorem ex_bind_sd {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with | error _ => cases h | ok a => exact ⟨a, rfl, h⟩

private theorem guardOk_sd {c : Bool} {msg : String} (h : guardOk c msg = .ok ()) : c = true := by
  unfold guardOk at h; cases c <;> first | rfl | cases h

private theorem requireSome_sd {α : Type} {o : Option α} {msg : String} {a : α}
    (h : requireSome o msg = .ok a) : o = some a := by
  unfold requireSome at h; cases o with | none => cases h | some _ => cases h; rfl

private theorem requireNone_sd {α : Type} {o : Option α} {msg : α → String}
    (h : requireNone o msg = .ok ()) : o = none := by
  unfold requireNone at h; cases o with | some _ => cases h | none => rfl

theorem ceilDiv_mul_ge {a b : Nat} (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  unfold ceilDiv
  have hne : (b == 0) = false := by simp; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hdm := Nat.div_add_mod (a + b - 1) b
  have hmod : (a + b - 1) % b < b := Nat.mod_lt _ hb
  rw [Nat.mul_comm b] at hdm
  omega

theorem stripOutBand_lt_full {hFull hOut s : Nat} (hb : 0 < hOut)
    (hs : s < ceilDiv hFull hOut) : s * hOut < hFull := by
  unfold ceilDiv at hs
  have hne : (hOut == 0) = false := by simp; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hs
  have h1 : s + 1 ≤ (hFull + hOut - 1) / hOut := hs
  have h2 : (s + 1) * hOut ≤ (hFull + hOut - 1) / hOut * hOut := Nat.mul_le_mul_right hOut h1
  have h3 := Nat.div_add_mod (hFull + hOut - 1) hOut
  rw [Nat.mul_comm hOut] at h3
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

private theorem surfOffset_even (d : TensorDims) (ch r col : Nat) :
    surfOffset d ch r col % 2 = 0 := by
  have hr64 : surfRow d % 64 = 0 := alignUp64_dvd _
  have hp64 : surfPlane d % 64 = 0 := by unfold surfPlane; rw [Nat.mul_mod, hr64]; simp
  have hr2 : surfRow d % 2 = 0 := by omega
  have hp2 : surfPlane d % 2 = 0 := by omega
  unfold surfOffset
  have h1 : (ch * surfPlane d) % 2 = 0 := by rw [Nat.mul_mod, hp2]; simp
  have h2 : (r * surfRow d) % 2 = 0 := by rw [Nat.mul_mod, hr2]; simp
  omega

private theorem outputStripSurfRegion_other_row_outside
    (out0 : ValidatedSurface) (d : TensorDims)
    {y0 y1 ch r col : Nat}
    (hy01 : y0 < y1) (hy1 : y1 ≤ d.h)
    (hr : r < d.h) (hcol : col < d.w)
    (hOther : r < y0 ∨ y1 ≤ r) :
    let p := (outputStripSurfRegion out0 d y0).port
    let b := surfOffset d ch r col
    p.coordOf d.c (y1 - y0) d.w b = none ∧
    p.inWrittenRow d.c (y1 - y0) d.w (p.extent d.c (y1 - y0) d.w) b = false := by
  intro p b
  have hrowGe : 2 * d.w ≤ surfRow d := alignUp64_ge _
  have hcolLt : 2 * col < surfRow d := by omega
  by_cases hltBase : b < p.base
  · have hltBase' : b < y0 * surfRow d := hltBase
    constructor
    · unfold MemPort.coordOf; simp [hltBase]
    · unfold MemPort.inWrittenRow
      simp [p, outputStripSurfRegion, hltBase']
  · have hgeBase : p.base ≤ b := by omega
    have hSub :
        ((b - p.base) % p.chanStride) / p.rowStride ≥ y1 - y0 := by
      have hBaseEq : p.base = y0 * surfRow d := rfl
      have hChanEq : p.chanStride = d.h * surfRow d := rfl
      have hRowEq : p.rowStride = surfRow d := rfl
      have hbEq : b = ch * (d.h * surfRow d) + r * surfRow d + 2 * col := rfl
      rw [hBaseEq, hChanEq, hRowEq]
      rcases hOther with hrLt | hrGe
      · have hchPos : 0 < ch := Nat.pos_of_ne_zero fun hc0 => by
          rw [hbEq, hc0, Nat.zero_mul, Nat.zero_add] at hgeBase
          have hlt1 : r * surfRow d + 2 * col < (r + 1) * surfRow d := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have hle2 : (r + 1) * surfRow d ≤ y0 * surfRow d := Nat.mul_le_mul_right _ hrLt
          omega
        have hchMul : ch * (d.h * surfRow d) = (ch - 1) * (d.h * surfRow d) + d.h * surfRow d := by
          have h1 : (ch - 1 + 1) * (d.h * surfRow d) = (ch - 1) * (d.h * surfRow d) + d.h * surfRow d := by
            rw [Nat.add_mul, Nat.one_mul]
          rwa [Nat.sub_add_cancel hchPos] at h1
        have hRowMul : d.h * surfRow d + r * surfRow d - y0 * surfRow d =
            (d.h + r - y0) * surfRow d := by
          have h1 : d.h * surfRow d + r * surfRow d = (d.h + r) * surfRow d := by
            rw [Nat.add_mul]
          rw [h1, ← Nat.sub_mul]
        have hy0Le : y0 * surfRow d ≤ d.h * surfRow d := Nat.mul_le_mul_right _ (by omega)
        have hDiff : b - y0 * surfRow d =
            (ch - 1) * (d.h * surfRow d) + ((d.h + r - y0) * surfRow d + 2 * col) := by
          rw [hbEq, hchMul]
          have hAdd : (ch - 1) * (d.h * surfRow d) + d.h * surfRow d + r * surfRow d + 2 * col - y0 * surfRow d =
              (ch - 1) * (d.h * surfRow d) + (d.h * surfRow d + r * surfRow d - y0 * surfRow d) + 2 * col := by
            omega
          rw [hAdd, hRowMul]; omega
        have hRemLt : (d.h + r - y0) * surfRow d + 2 * col < d.h * surfRow d := by
          have h1 : (d.h + r - y0) * surfRow d + 2 * col < (d.h + r - y0 + 1) * surfRow d := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have h2 : (d.h + r - y0 + 1) * surfRow d ≤ d.h * surfRow d :=
            Nat.mul_le_mul_right _ (by omega)
          exact Nat.lt_of_lt_of_le h1 h2
        have ⟨_, hmC⟩ := div_mod_linear (a := ch - 1) hRemLt
        have ⟨hdR, _⟩ := div_mod_linear (a := d.h + r - y0) hcolLt
        rw [hDiff, hmC, hdR]; omega
      · have hRowSub : r * surfRow d - y0 * surfRow d = (r - y0) * surfRow d := by
          rw [← Nat.sub_mul]
        have hy0Le : y0 * surfRow d ≤ r * surfRow d := Nat.mul_le_mul_right _ (by omega)
        have hDiff : b - y0 * surfRow d =
            ch * (d.h * surfRow d) + ((r - y0) * surfRow d + 2 * col) := by
          rw [hbEq]
          have hAdd : ch * (d.h * surfRow d) + r * surfRow d + 2 * col - y0 * surfRow d =
              ch * (d.h * surfRow d) + (r * surfRow d - y0 * surfRow d) + 2 * col := by
            omega
          rw [hAdd, hRowSub]; omega
        have hRemLt : (r - y0) * surfRow d + 2 * col < d.h * surfRow d := by
          have h1 : (r - y0) * surfRow d + 2 * col < (r - y0 + 1) * surfRow d := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have h2 : (r - y0 + 1) * surfRow d ≤ d.h * surfRow d :=
            Nat.mul_le_mul_right _ (by omega)
          exact Nat.lt_of_lt_of_le h1 h2
        have ⟨_, hmC⟩ := div_mod_linear (a := ch) hRemLt
        have ⟨hdR, _⟩ := div_mod_linear (a := r - y0) hcolLt
        rw [hDiff, hmC, hdR]; omega
    constructor
    · unfold MemPort.coordOf
      have hNotLtB : ¬(b < y0 * surfRow d) := hltBase
      have hNotLt : ¬((b - y0 * surfRow d) % surfPlane d / surfRow d < y1 - y0) := by
        simpa [p, outputStripSurfRegion] using (show ¬((b - p.base) % p.chanStride / p.rowStride < y1 - y0) by omega)
      simp only [p, outputStripSurfRegion, hNotLtB, ↓reduceIte, hNotLt, false_and, and_false]
    · dsimp only [MemPort.inWrittenRow, p, outputStripSurfRegion]
      split
      · rfl
      · have hNotLt : decide ((b - y0 * surfRow d) % surfPlane d / surfRow d < y1 - y0) = false := by
          simp only [decide_eq_false_iff_not]
          simpa [p, outputStripSurfRegion] using (show ¬((b - p.base) % p.chanStride / p.rowStride < y1 - y0) by omega)
        rw [hNotLt]; simp

/-- Writing a horizontal strip `[y0, y1)` through `outputStripSurfRegion` preserves every element
    at all other rows `r < y0 ∨ y1 ≤ r` across ALL channels `0 .. d.c - 1`. -/
theorem writeRegion_preserves_other_strip_rows
    (buf : Surface UInt16) (out0 : ValidatedSurface) (d : TensorDims)
    {y0 y1 : Nat} (hy01 : y0 < y1) (hy1 : y1 ≤ d.h)
    (val : Nat → Nat → Nat → Option UInt16)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w)
    (hOther : r.val < y0 ∨ y1 ≤ r.val) :
    let p := (outputStripSurfRegion out0 d y0).port
    (writeRegion buf p d.c (y1 - y0) d.w (p.extent d.c (y1 - y0) d.w) val).getD
      (surfOffset d ch.val r.val col.val / 2) none =
    buf.getD (surfOffset d ch.val r.val col.val / 2) none := by
  have ⟨hCoord, hRow⟩ :=
    outputStripSurfRegion_other_row_outside out0 d (ch := ch.val) hy01 hy1 r.isLt col.isLt hOther
  exact read_writeRegion_outside_cell buf (surfOffset_even d ch.val r.val col.val) hCoord hRow val

/-- Slice rows `[lo, hi)` out of a global fp16 tensor `t : Tensor UInt16 fullD`. -/
def sliceTensor (fullD : TensorDims) (t : Tensor UInt16 fullD) (lo hi : Nat)
    (hHi : hi ≤ fullD.h) : Tensor UInt16 { fullD with h := hi - lo } :=
  fun ch oy col => t ch ⟨lo + oy.val, by have := oy.isLt; dsimp only at this; omega⟩ col

private theorem surfaceOf_getD_stripInputPort (s : ValidatedSurface) (fullD : TensorDims)
    (t : Tensor UInt16 fullD) {inLo inHi : Nat} (hHi : inHi ≤ fullD.h)
    (ch : Fin fullD.c) (oy : Fin (inHi - inLo)) (col : Fin fullD.w) :
    (surfaceOf fullD t).getD
      ((inputStripSurfRegion s fullD inLo).port.offset ch.val oy.val col.val / 2) none =
    some (sliceTensor fullD t inLo inHi hHi ch oy col) := by
  have hOffEq : (inputStripSurfRegion s fullD inLo).port.offset ch.val oy.val col.val =
      ({ layout := .chw, base := 0, chanStride := surfPlane fullD, rowStride := surfRow fullD } : MemPort).offset
        ch.val (inLo + oy.val) col.val := by
    simp only [inputStripSurfRegion, MemPort.offset, Nat.zero_add, Nat.add_mul]
    omega
  rw [hOffEq]
  exact surfaceOf_getD_inputPort fullD t ch ⟨inLo + oy.val, by omega⟩ col

-- ============================================================================
-- 2. Strip-Slice 1x1 & 3x3 `neConv` Exact Equivalence
-- ============================================================================

private theorem list_foldl_congr_sd {α β : Type} {f g : β → α → β} :
    ∀ {xs : List α} {init : β},
      (∀ acc, ∀ x ∈ xs, f acc x = g acc x) →
      xs.foldl f init = xs.foldl g init
  | [], _, _ => rfl
  | x :: rest, init, h => by
    simp only [List.foldl_cons, h init x (List.mem_cons_self ..)]
    exact list_foldl_congr_sd fun acc y hy => h acc y (List.mem_cons_of_mem _ hy)

private theorem array_foldl_congr_sd {α β : Type} {f g : β → α → β}
    {arr : Array α} {init : β}
    (h : ∀ acc, ∀ x ∈ arr.toList, f acc x = g acc x) :
    arr.foldl f init = arr.foldl g init := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact list_foldl_congr_sd h

/-- Exact fp16 MAC equivalence between a locally-padded H-strip convolution (`1x1` or `3x3`,
    `sy = sx = 1`, `inLo/inHi = haloInBand`, `stripPt = stripPadTop outLo`) and the global
    full-frame convolution at output row `outLo + oy`. -/
theorem strip_neConv_eval_eq
    {inDims : TensorDims} {hFull outLo outHi inLo inHi kh kw pt pl cinW : Nat}
    {isDw : Bool} (t : Tensor UInt16 inDims)
    {weightAt : Nat → Nat → Nat → UInt16} {biasAt : Nat → UInt16}
    (hInH : inDims.h = hFull)
    (hOutBounds : outLo < outHi ∧ outHi ≤ hFull)
    (hInHiLe : inHi ≤ inDims.h)
    (hKernel : (kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1))
    (hHalo : (inLo, inHi) = haloInBand hFull (if kh == 3 then 1 else 0) outLo outHi)
    (oc oy ox : Nat) (hoy : oy < outHi - outLo) :
    let stripPt := if kh == 3 then stripPadTop outLo else 0
    let tSlice := sliceTensor inDims t inLo inHi hInHiLe
    let readLocal (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inHi - inLo ∧ x < inDims.w then
        tSlice ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let readGlobal (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    evalNeConvPixel (inHi - inLo) inDims.w cinW kh kw 1 1 stripPt pl isDw
      readLocal weightAt biasAt oc oy ox =
    evalNeConvPixel inDims.h inDims.w cinW kh kw 1 1 pt pl isDw
      readGlobal weightAt biasAt oc (outLo + oy) ox := by
  intro stripPt tSlice readLocal readGlobal
  unfold evalNeConvPixel
  dsimp only
  congr 1
  apply list_foldl_congr_sd
  intro accCi ci _
  apply array_foldl_congr_sd
  intro accTp tpOpt htpMem
  cases tpOpt with
  | none => rfl
  | some tp =>
    have ⟨hky, hkx, _⟩ := convPhaseTapSlots_mem_lt htpMem
    dsimp only
    have hRowBridge :
        ((0 ≤ ((oy * 1 + tp / kw : Nat) : Int) - (stripPt : Int) ∧
          ((oy * 1 + tp / kw : Nat) : Int) - (stripPt : Int) < ((inHi - inLo : Nat) : Int)) ↔
         (0 ≤ (((outLo + oy) * 1 + tp / kw : Nat) : Int) - (pt : Int) ∧
          (((outLo + oy) * 1 + tp / kw : Nat) : Int) - (pt : Int) < (inDims.h : Int))) ∧
        (0 ≤ ((oy * 1 + tp / kw : Nat) : Int) - (stripPt : Int) →
          ((oy * 1 + tp / kw : Nat) : Int) - (stripPt : Int) < ((inHi - inLo : Nat) : Int) →
          inLo + (((oy * 1 + tp / kw : Nat) : Int) - (stripPt : Int)).toNat =
          ((((outLo + oy) * 1 + tp / kw : Nat) : Int) - (pt : Int)).toNat) := by
      rcases hKernel with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · simp only [show ((1 : Nat) == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          haloInBand, Nat.sub_zero, Nat.add_zero, Prod.mk.injEq] at hHalo
        have hMinEq : min hFull outHi = outHi := Nat.min_eq_right hOutBounds.2
        rcases hHalo with ⟨rfl, hInHiEq⟩
        rw [hMinEq] at hInHiEq; subst hInHiEq
        have hstrip0 : stripPt = 0 := rfl
        rw [hstrip0]
        constructor <;> omega
      · simp only [show ((3 : Nat) == 3) = true from rfl, ↓reduceIte, haloInBand, Prod.mk.injEq] at hHalo
        rcases hHalo with ⟨hInLoEq, hInHiEq⟩
        have hstrip : stripPt = stripPadTop outLo := rfl
        rw [hstrip]
        unfold stripPadTop
        by_cases h0 : outLo = 0
        · subst h0
          simp only [beq_self_eq_true, ↓reduceIte, show ¬(0 ≥ 1) by omega] at hInLoEq ⊢
          subst hInLoEq; subst hInHiEq
          constructor <;> omega
        · have hne : (outLo == 0) = false := beq_eq_false_iff_ne.mpr h0
          have hge1 : outLo ≥ 1 := by omega
          simp only [hne, Bool.false_eq_true, ↓reduceIte, hge1] at hInLoEq ⊢
          subst hInLoEq; subst hInHiEq
          constructor <;> omega
    have hEqX :
        (if 0 ≤ ((oy * 1 + tp / kw : Nat) : Int) - (stripPt : Int) ∧
            ((oy * 1 + tp / kw : Nat) : Int) - (stripPt : Int) < ((inHi - inLo : Nat) : Int) ∧
            0 ≤ ((ox * 1 + tp % kw : Nat) : Int) - (pl : Int) ∧
            ((ox * 1 + tp % kw : Nat) : Int) - (pl : Int) < (inDims.w : Int)
          then readLocal (if isDw then oc else ci)
            ((((oy * 1 + tp / kw : Nat) : Int) - (stripPt : Int)).toNat)
            ((((ox * 1 + tp % kw : Nat) : Int) - (pl : Int)).toNat)
          else 0x0000) =
        (if 0 ≤ (((outLo + oy) * 1 + tp / kw : Nat) : Int) - (pt : Int) ∧
            (((outLo + oy) * 1 + tp / kw : Nat) : Int) - (pt : Int) < (inDims.h : Int) ∧
            0 ≤ ((ox * 1 + tp % kw : Nat) : Int) - (pl : Int) ∧
            ((ox * 1 + tp % kw : Nat) : Int) - (pl : Int) < (inDims.w : Int)
          then readGlobal (if isDw then oc else ci)
            (((((outLo + oy) * 1 + tp / kw : Nat) : Int) - (pt : Int)).toNat)
            ((((ox * 1 + tp % kw : Nat) : Int) - (pl : Int)).toNat)
          else 0x0000) := by
      by_cases h1 : 0 ≤ ((oy * 1 + tp / kw : Nat) : Int) - (stripPt : Int) ∧
          ((oy * 1 + tp / kw : Nat) : Int) - (stripPt : Int) < ((inHi - inLo : Nat) : Int) ∧
          0 ≤ ((ox * 1 + tp % kw : Nat) : Int) - (pl : Int) ∧
          ((ox * 1 + tp % kw : Nat) : Int) - (pl : Int) < (inDims.w : Int)
      · have h2y := hRowBridge.1.mp ⟨h1.1, h1.2.1⟩
        have h2 : 0 ≤ (((outLo + oy) * 1 + tp / kw : Nat) : Int) - (pt : Int) ∧
            (((outLo + oy) * 1 + tp / kw : Nat) : Int) - (pt : Int) < (inDims.h : Int) ∧
            0 ≤ ((ox * 1 + tp % kw : Nat) : Int) - (pl : Int) ∧
            ((ox * 1 + tp % kw : Nat) : Int) - (pl : Int) < (inDims.w : Int) :=
          ⟨h2y.1, h2y.2, h1.2.2.1, h1.2.2.2⟩
        simp only [h1, h2]
        have hIdxEq := hRowBridge.2 h1.1 h1.2.1
        have hyL : (((oy * 1 + tp / kw : Nat) : Int) - (stripPt : Int)).toNat < inHi - inLo := by omega
        have hyG : ((((outLo + oy) * 1 + tp / kw : Nat) : Int) - (pt : Int)).toNat < inDims.h := by omega
        have hxG : (((ox * 1 + tp % kw : Nat) : Int) - (pl : Int)).toNat < inDims.w := by omega
        dsimp only [readLocal, readGlobal, tSlice, sliceTensor]
        by_cases hch : (if isDw then oc else ci) < inDims.c
        · simp only [hch, hyL, hyG, hxG, and_self, ↓reduceDIte]
          have hFin : (⟨inLo + (((oy * 1 + tp / kw : Nat) : Int) - (stripPt : Int)).toNat, by omega⟩ : Fin inDims.h) =
              ⟨((((outLo + oy) * 1 + tp / kw : Nat) : Int) - (pt : Int)).toNat, hyG⟩ :=
            Fin.ext hIdxEq
          rw [hFin]
        · simp only [hch, false_and, ↓reduceDIte]
      · have h2 : ¬(0 ≤ (((outLo + oy) * 1 + tp / kw : Nat) : Int) - (pt : Int) ∧
            (((outLo + oy) * 1 + tp / kw : Nat) : Int) - (pt : Int) < (inDims.h : Int) ∧
            0 ≤ ((ox * 1 + tp % kw : Nat) : Int) - (pl : Int) ∧
            ((ox * 1 + tp % kw : Nat) : Int) - (pl : Int) < (inDims.w : Int)) := by
          intro h2'
          have h1y := hRowBridge.1.mpr ⟨h2'.1, h2'.2.1⟩
          exact h1 ⟨h1y.1, h1y.2, h2'.2.2.1, h2'.2.2.2⟩
        simp only [h1, h2, ↓reduceIte]
    rw [hEqX]

-- ============================================================================
-- 3. Single-Strip Invariant & Step Soundness
-- ============================================================================

/-- Graph inputs in `inMap` hold full-frame `surfaceOf` tensors matching `vEnv`. -/
def StripInputMatch (hFull wFull : Nat) (vEnv : DagEnv) (inMap : StripInputMap)
    (st : ProgState) : Prop :=
  ∀ v surf fullD, (v, surf, fullD) ∈ inMap →
    0 < fullD.c ∧ fullD.h = hFull ∧ fullD.w = wFull ∧
    ∃ t : Tensor UInt16 fullD, lookupDagVal vEnv v = some ⟨fullD, t⟩ ∧
      st.readBuf (.inputSurf surf.sect.addr surf.span.toNat) = .ok (surfaceOf fullD t)

/-- Output surface 0 already matches the final mathematical tensor `tOut` on all rows `r < rowBound`. -/
def OutputRowsMatch (out0 : ValidatedSurface) (outDims : TensorDims)
    (tOut : Tensor UInt16 outDims) (rowBound : Nat) (st : ProgState) : Prop :=
  ∃ y, st.outputs = #[(out0, y)] ∧
    ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      r.val < rowBound →
      elem outDims y ch r col = some (tOut ch r col)

/-- Core single-strip translation-validation invariant over `stripLoc`. -/
def StripLiveStateMatch (out0 : ValidatedSurface) (hFull wFull : Nat)
    (vEnv : DagEnv) (inMap : StripInputMap) (stripLoc : StripLiveLocMap)
    (st : ProgState) : Prop :=
  (∃ y, st.outputs = #[(out0, y)]) ∧
  StripInputMatch hFull wFull vEnv inMap st ∧
  ∀ v reg d lo hi, (v, reg, d, lo, hi) ∈ stripLoc →
    lo < hi ∧ hi ≤ hFull ∧
    RegionValid reg d ∧
    ∃ (fullD : TensorDims) (hHi : hi ≤ fullD.h) (t : Tensor UInt16 fullD),
      fullD.h = hFull ∧
      d = { fullD with h := hi - lo } ∧
      lookupDagVal vEnv v = some ⟨fullD, t⟩ ∧
      RegionMatches st reg { fullD with h := hi - lo } (sliceTensor fullD t lo hi hHi)

private theorem lookupStripInput_mem {inMap : StripInputMap} {v : ValueId}
    {s : ValidatedSurface} {d : TensorDims}
    (h : lookupStripInput inMap v = some (s, d)) : (v, s, d) ∈ inMap := by
  induction inMap with
  | nil => cases h
  | cons hd rest ih =>
    rcases hd with ⟨k, sk, dk⟩; unfold lookupStripInput at h
    by_cases hEq : k == v
    · simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      have hk : k = v := beq_iff_eq.mp hEq
      rcases h with ⟨rfl, rfl⟩; subst hk; exact List.mem_cons_self ..
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem lookupStripLoc_mem {loc : StripLiveLocMap} {v : ValueId}
    {reg : MemRegion} {d : TensorDims} {lo hi : Nat}
    (h : lookupStripLoc loc v = some (reg, d, lo, hi)) : (v, reg, d, lo, hi) ∈ loc := by
  induction loc with
  | nil => cases h
  | cons hd rest ih =>
    rcases hd with ⟨k, rk, dk, lok, hik⟩; unfold lookupStripLoc at h
    by_cases hEq : k == v
    · simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      have hk : k = v := beq_iff_eq.mp hEq
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; subst hk; exact List.mem_cons_self ..
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem resolveStripInput_sound
    {out0 : ValidatedSurface} {hFull wFull inLo inHi taskId : Nat}
    {vEnv : DagEnv} {inMap : StripInputMap} {stripLoc : StripLiveLocMap} {st : ProgState}
    {v : ValueId} {fullD : TensorDims} {srcReg : MemRegion}
    (hInv : StripLiveStateMatch out0 hFull wFull vEnv inMap stripLoc st)
    (hInH : fullD.h = hFull)
    (hHi : inHi ≤ fullD.h)
    (hRes : resolveStripInput inMap stripLoc v { fullD with h := inHi - inLo } inLo inHi taskId = .ok srcReg) :
    ∃ t : Tensor UInt16 fullD,
      lookupDagVal vEnv v = some ⟨fullD, t⟩ ∧
      RegionMatches st srcReg { fullD with h := inHi - inLo } (sliceTensor fullD t inLo inHi hHi) := by
  unfold resolveStripInput at hRes
  cases hIn : lookupStripInput inMap v with
  | some pair =>
    rcases pair with ⟨surf, inFullD⟩
    simp only [hIn] at hRes
    obtain ⟨_, hDimsEq, hPure⟩ := ex_bind_sd hRes
    have hDimsEq : { inFullD with h := inHi - inLo } = { fullD with h := inHi - inLo } :=
      of_decide_eq_true (guardOk_sd hDimsEq)
    cases hPure
    have ⟨_, hInFullH, _, t, htLookup, hRead⟩ := hInv.2.1 v surf inFullD (lookupStripInput_mem hIn)
    have hFullEq : inFullD = fullD := by
      cases inFullD; cases fullD
      dsimp only at hInFullH hInH
      simp only [TensorDims.mk.injEq] at hDimsEq ⊢
      exact ⟨hDimsEq.1, by omega, hDimsEq.2.2⟩
    rcases hFullEq with rfl
    refine ⟨t, htLookup, surfaceOf inFullD t, hRead, fun ch oy col =>
      surfaceOf_getD_stripInputPort surf inFullD t hHi ch oy col⟩
  | none =>
    simp only [hIn] at hRes
    obtain ⟨⟨locReg, d, vLo, vHi⟩, hLoc, hRest⟩ := ex_bind_sd hRes
    have hLoc := requireSome_sd hLoc; dsimp only at hRest
    obtain ⟨_, hCond, hPure⟩ := ex_bind_sd hRest
    cases hPure
    have hCond := guardOk_sd hCond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
    rcases hCond with ⟨⟨hLoEq, hHiEq⟩, hDEq⟩
    rcases hLoEq with rfl; rcases hHiEq with rfl; rcases hDEq with rfl
    have ⟨_, _, _, fullD', hHi', t, hFull'H, hDEq2, htLookup, hRegM⟩ :=
      hInv.2.2 v srcReg { fullD with h := vHi - vLo } vLo vHi (lookupStripLoc_mem hLoc)
    have hFullEq : fullD' = fullD := by
      cases fullD'; cases fullD
      dsimp only at hFull'H hInH
      simp only [TensorDims.mk.injEq] at hDEq2 ⊢
      exact ⟨hDEq2.1.symm, by omega, hDEq2.2.2.symm⟩
    rcases hFullEq with rfl
    exact ⟨t, htLookup, hRegM⟩

private theorem strip_bcastValid {d outD : TensorDims} {stripH : Nat}
    (hPos : 0 < stripH) (hb : BcastValid d outD) :
    BcastValid { d with h := stripH } { outD with h := stripH } :=
  ⟨hb.1, hPos, hb.2.2.1, hb.2.2.2.1, Or.inr rfl, hb.2.2.2.2.2⟩

private theorem sliceTensor_bget {d outD : TensorDims} {lo hi : Nat}
    (hFullGt1 : 1 < outD.h) (hdH : d.h = outD.h)
    (hLoHi : lo < hi) (hHi : hi ≤ outD.h)
    (hbFull : BcastValid d outD)
    (hbStrip : BcastValid { d with h := hi - lo } { outD with h := hi - lo })
    (t : Tensor UInt16 d)
    (ch : Fin outD.c) (oy : Fin (hi - lo)) (col : Fin outD.w) :
    (sliceTensor d t lo hi (by omega)).bget hbStrip ch oy col =
      t.bget hbFull ch ⟨lo + oy.val, by omega⟩ col := by
  unfold Tensor.bget sliceTensor
  congr 1
  apply Fin.ext
  dsimp only
  unfold Machine.bcastIdx
  have hne : (d.h == 1) = false := by simp; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h1
    have h1' : hi - lo = 1 := beq_iff_eq.mp h1
    have hoy0 : oy.val = 0 := by omega
    omega
  · rfl

private theorem lookupDagVal_none_of_shape_none_sd {sEnv : List (ValueId × TensorDims)}
    {vEnv : DagEnv} {v : ValueId}
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (hNone : lookupShape sEnv v = none) : lookupDagVal vEnv v = none := by
  have h := hDom v; rw [hNone] at h
  cases hl : lookupDagVal vEnv v with | none => rfl | some _ => simp [hl] at h

private theorem stripLiveStateMatch_after_step
    {out0 : ValidatedSurface} {hFull wFull : Nat}
    {vEnv : DagEnv} {inMap : StripInputMap} {stripLoc : StripLiveLocMap} {st st' : ProgState}
    {lastUse : ValueId → Nat} {taskId localIdx outLo outHi : Nat}
    {outId : ValueId} {fullOutD : TensorDims} {dst : MemRegion} {stages : List L2Range}
    {outT : Tensor UInt16 fullOutD}
    (hInv : StripLiveStateMatch out0 hFull wFull vEnv inMap stripLoc st)
    (hFresh : lookupDagVal vEnv outId = none)
    (hFullH : fullOutD.h = hFull)
    (hLoHi : outLo < outHi) (hHiLe : outHi ≤ hFull)
    (hOuts' : ∃ y', st'.outputs = #[(out0, y')])
    (hInEq : st'.inputs = st.inputs)
    (hDstV : RegionValid dst { fullOutD with h := outHi - outLo })
    (hDstM : RegionMatches st' dst { fullOutD with h := outHi - outLo }
      (sliceTensor fullOutD outT outLo outHi (by omega)))
    (hFrame : ∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
      regionDisjointFromWrite dst { fullOutD with h := outHi - outLo } liveReg liveD = true →
      (liveReg.target = .l2 →
        ∀ r ∈ stages,
          r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
      RegionMatches st' liveReg liveD liveT)
    (hDisjAll : checkDisjointAll dst { fullOutD with h := outHi - outLo } taskId (stripLocToLiveLoc stripLoc) = .ok ())
    (hStageAll : checkStageDisjointAll stages taskId (stripLocToLiveLoc stripLoc) = .ok ()) :
    StripLiveStateMatch out0 hFull wFull ((outId, ⟨fullOutD, outT⟩) :: vEnv) inMap
      ((outId, dst, { fullOutD with h := outHi - outLo }, outLo, outHi) ::
        (stripLoc.filter fun e => lastUse e.1 > localIdx)) st' := by
  refine ⟨hOuts', ?_, ?_⟩
  · intro v surf inD hm
    have ⟨hc, hh, hw, t, htLookup, hRead⟩ := hInv.2.1 v surf inD hm
    have hNe : outId ≠ v := fun hEq => by subst hEq; rw [hFresh] at htLookup; cases htLookup
    refine ⟨hc, hh, hw, t, by unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hNe, htLookup], ?_⟩
    simpa [ProgState.readBuf, hInEq] using hRead
  · intro v reg d lo hi hm
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq
      exact ⟨hLoHi, hHiLe, hDstV, fullOutD, by omega, outT, hFullH, rfl, by simp [lookupDagVal], hDstM⟩
    · have hmLoc := (List.mem_filter.mp hm').1
      have ⟨hlo, hhi, hRegV, fullD', hHi', t', hFull'H, hDEq, htLookup, hRegM⟩ :=
        hInv.2.2 v reg d lo hi hmLoc
      have hMemLive : (v, reg, d, false) ∈ stripLocToLiveLoc stripLoc :=
        List.mem_map.mpr ⟨(v, reg, d, lo, hi), hmLoc, rfl⟩
      have hDisj := checkDisjointAll_elim hDisjAll v reg d false hMemLive
      have hStDisj := checkStageDisjointAll_elim hStageAll v reg d false hMemLive
      have hNe : outId ≠ v := fun hEq => by subst hEq; rw [hFresh] at htLookup; cases htLookup
      refine ⟨hlo, hhi, hRegV, fullD', hHi', t', hFull'H, hDEq,
        by unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hNe, htLookup], ?_⟩
      subst hDEq
      exact hFrame reg { fullD' with h := hi - lo } (sliceTensor fullD' t' lo hi hHi')
        hRegV hRegM hDisj hStDisj

private theorem outputRowsMatch_after_step
    {out0 : ValidatedSurface} {descOutId : ValueId} {fullOutDims : TensorDims}
    {tOut : Tensor UInt16 fullOutDims} {y0 y1 outLo outHi : Nat}
    {nd : DagAneNode} {dst : MemRegion} {st st' : ProgState}
    (hOutPrev : OutputRowsMatch out0 fullOutDims tOut y0 st)
    (hOuts' : ∃ y', st'.outputs = #[(out0, y')])
    (hOutPres : OutputsPreservedOutside out0 dst { nd.outDims with h := outHi - outLo } st st')
    (hY01 : y0 < y1) (hY1Le : y1 ≤ fullOutDims.h)
    (hOutGate :
      if nd.outId == descOutId then
        outLo = y0 ∧ outHi = y1 ∧
        { nd.outDims with h := outHi - outLo } = { fullOutDims with h := y1 - y0 } ∧
        dst = outputStripSurfRegion out0 fullOutDims y0
      else ∀ a sp, dst.target ≠ .outputSurf a sp) :
    OutputRowsMatch out0 fullOutDims tOut y0 st' := by
  rcases hOutPrev with ⟨y, hy, hMatch⟩
  rcases hOuts' with ⟨y', hy'⟩
  by_cases hIsOut : (nd.outId == descOutId) = true
  · simp only [hIsOut, ↓reduceIte] at hOutGate
    rcases hOutGate with ⟨rfl, rfl, hDimsEq, rfl⟩
    refine ⟨y', hy', fun ch r col hrLt => ?_⟩
    have ⟨hCoord, hRow⟩ :=
      outputStripSurfRegion_other_row_outside out0 fullOutDims (ch := ch.val) hY01 hY1Le r.isLt col.isLt (Or.inl hrLt)
    have hPres := hOutPres.2.2 y y' hy hy' (surfOffset fullOutDims ch.val r.val col.val)
      (surfOffset_even fullOutDims ch.val r.val col.val)
    rw [hDimsEq] at hPres
    unfold elem
    rw [hPres hCoord hRow]
    exact hMatch ch r col hrLt
  · simp only [hIsOut, Bool.false_eq_true, ↓reduceIte] at hOutGate
    have hEq := hOutPres.2.1 hOutGate
    rw [hy] at hEq
    exact ⟨y, hEq, hMatch⟩

private theorem validateStripNodeTask_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {inMap : StripInputMap}
    {hFull wFull totalTasks taskId outLo outHi inLo inHi : Nat}
    {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {nd : DagAneNode} {task : DecodedTask} {stripLoc : StripLiveLocMap} {st : ProgState}
    {dst : MemRegion} {stages : List L2Range}
    (hFullGt1 : 1 < hFull)
    (hNodupB : decide (task.writes.map (·.byteAddr)).toList.Nodup = true)
    (hNdV : nd.Valid sEnv)
    (hInv : StripLiveStateMatch out0 hFull wFull vEnv inMap stripLoc st)
    (hBody : validateStripNodeTask hwx info out0 inMap hFull wFull totalTasks taskId
      nd task outLo outHi inLo inHi stripLoc = .ok (dst, stages)) :
    ∃ (outT : Tensor UInt16 nd.outDims) (st' : ProgState)
      (_ : outLo < outHi) (hHiLe : outHi ≤ hFull) (hOutH : nd.outDims.h = hFull),
      evalDagNode vEnv nd = some ((nd.outId, ⟨nd.outDims, outT⟩) :: vEnv) ∧
      Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      RegionValid dst { nd.outDims with h := outHi - outLo } ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst { nd.outDims with h := outHi - outLo }
        (sliceTensor nd.outDims outT outLo outHi (hOutH.symm ▸ hHiLe)) ∧
      TensorNormed { nd.outDims with h := outHi - outLo }
        (sliceTensor nd.outDims outT outLo outHi (hOutH.symm ▸ hHiLe)) ∧
      OutputsPreservedOutside out0 dst { nd.outDims with h := outHi - outLo } st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst { nd.outDims with h := outHi - outLo } liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  unfold validateStripNodeTask at hBody
  obtain ⟨_, hOutIv, hBody⟩ := ex_bind_sd hBody
  have hOutIv := guardOk_sd hOutIv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hOutIv
  rcases hOutIv with ⟨hOutLoHi, hOutHiLe⟩
  obtain ⟨_, hInIv, hBody⟩ := ex_bind_sd hBody
  have hInIv := guardOk_sd hInIv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hInIv
  rcases hInIv with ⟨hInLoHi, hInHiLe⟩
  cases nd with
  | unary inId outId dims op =>
    rcases hNdV with ⟨hc0, hh0, hw0, _, _, hOpV⟩
    obtain ⟨_, hSpat, hBody1⟩ := ex_bind_sd hBody
    have hSpat := guardOk_sd hSpat; simp only [Bool.and_eq_true, beq_iff_eq] at hSpat
    rcases hSpat with ⟨⟨⟨hDimH, hDimW⟩, hInLoEq⟩, hInHiEq⟩
    subst inLo; subst inHi
    obtain ⟨srcReg, hResIn, hBody⟩ := ex_bind_sd hBody1
    have hHiDim : outHi ≤ dims.h := by omega
    obtain ⟨t, htLookup, hSrcM⟩ := resolveStripInput_sound hInv hDimH hHiDim hResIn
    let outT : Tensor UInt16 dims := fun ch r col => evalDagUnaryOp op (t ch r col)
    have hEval : evalDagNode vEnv (.unary inId outId dims op) =
        some ((outId, ⟨dims, outT⟩) :: vEnv) := by
      simp [evalDagNode, htLookup, outT]
    have hStripPos : 0 < dims.c ∧ 0 < outHi - outLo ∧ 0 < dims.w := ⟨hc0, by omega, hw0⟩
    have hNormOut : TensorNormed { dims with h := outHi - outLo } (sliceTensor dims outT outLo outHi hHiDim) :=
      fun ch oy col => neNorm_evalDagUnaryOp hOpV _
    cases op with
    | peAbs =>
      obtain ⟨_, hCls, hBody⟩ := ex_bind_sd hBody; have hCls := taskKind_eq_of_beq (guardOk_sd hCls)
      obtain ⟨_, hPeComReg, hBody⟩ := ex_bind_sd hBody
      obtain ⟨_, hModeDec, hBody⟩ := ex_bind_sd hBody
      obtain ⟨_, hModeEq, hBody⟩ := ex_bind_sd hBody; have hModeEq := beq_iff_eq.mp (guardOk_sd hModeEq)
      obtain ⟨_, hOpFind, hBody⟩ := ex_bind_sd hBody; have hOpFind := requireSome_sd hOpFind
      obtain ⟨_, hOpVal, hOne⟩ := ex_bind_sd hBody; have hOpVal := beq_iff_eq.mp (guardOk_sd hOpVal)
      obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
        validateDagOneSrc_sound hStripPos hInv.1 hSrcM hOne (peF16Unary .abs)
      refine ⟨outT, st', hOutLoHi, hOutHiLe, hDimH, hEval, ?_, hDstV, hOuts', hDstM, hNormOut, hOutPres, hFrame⟩
      unfold Machine.stepTask
      simp only [hNodupB, hCls, hPeComReg, hModeDec, hModeEq, hOpFind, hOpVal,
        Bool.not_true, Bool.false_eq_true, bne_self_eq_false, beq_self_eq_true,
        show (peCommonOneSrcValue == peCommonTwoSrcValue) = false from rfl,
        ↓reduceIte, bind, Except.bind]; exact hStep
    | peSquare =>
      obtain ⟨_, hCls, hBody⟩ := ex_bind_sd hBody; have hCls := taskKind_eq_of_beq (guardOk_sd hCls)
      obtain ⟨_, hPeComReg, hBody⟩ := ex_bind_sd hBody
      obtain ⟨_, hModeDec, hBody⟩ := ex_bind_sd hBody
      obtain ⟨_, hModeEq, hBody⟩ := ex_bind_sd hBody; have hModeEq := beq_iff_eq.mp (guardOk_sd hModeEq)
      obtain ⟨_, hOpFind, hBody⟩ := ex_bind_sd hBody; have hOpFind := requireSome_sd hOpFind
      obtain ⟨_, hOpVal, hOne⟩ := ex_bind_sd hBody; have hOpVal := beq_iff_eq.mp (guardOk_sd hOpVal)
      obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
        validateDagOneSrc_sound hStripPos hInv.1 hSrcM hOne (peF16Unary .square)
      refine ⟨outT, st', hOutLoHi, hOutHiLe, hDimH, hEval, ?_, hDstV, hOuts', hDstM, hNormOut, hOutPres, hFrame⟩
      unfold Machine.stepTask
      simp only [hNodupB, hCls, hPeComReg, hModeDec, hModeEq, hOpFind, hOpVal,
        Bool.not_true, Bool.false_eq_true, bne_self_eq_false, beq_self_eq_true,
        show (peCommonOneSrcValue == peCommonTwoSrcValue) = false from rfl,
        show (peOpSquareValue == peOpAbsValue) = false from rfl,
        ↓reduceIte, bind, Except.bind]; exact hStep
    | peChain inScale bias scale =>
      obtain ⟨_, hCls, hBody⟩ := ex_bind_sd hBody; have hCls := taskKind_eq_of_beq (guardOk_sd hCls)
      obtain ⟨_, hPeComReg, hBody⟩ := ex_bind_sd hBody
      obtain ⟨_, hModeDec, hBody⟩ := ex_bind_sd hBody
      obtain ⟨_, hModeEq, hBody⟩ := ex_bind_sd hBody; have hModeEq := beq_iff_eq.mp (guardOk_sd hModeEq)
      obtain ⟨_, hNoOp, hBody⟩ := ex_bind_sd hBody; have hNoOp := requireNone_sd hNoOp
      obtain ⟨_, hAnyC, hBody⟩ := ex_bind_sd hBody; have hAnyC := guardOk_sd hAnyC
      obtain ⟨_, hInS, hBody⟩ := ex_bind_sd hBody
      obtain ⟨_, hBias, hBody⟩ := ex_bind_sd hBody
      obtain ⟨_, hScale, hOne⟩ := ex_bind_sd hBody
      have hcInS := checkChainReg_sound_dag hInS
      have hcBias := checkChainReg_sound_dag hBias
      have hcScale := checkChainReg_sound_dag hScale
      have hNotAllNone :
          ((inScale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h)).isNone &&
           (bias.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h)).isNone &&
           (scale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h)).isNone) = false := by
        cases inScale <;> cases bias <;> cases scale <;> simp at hAnyC ⊢
      obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
        validateDagOneSrc_sound hStripPos hInv.1 hSrcM hOne
          (peF16Chain
            (inScale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h))
            (bias.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h))
            (scale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h)))
      refine ⟨outT, st', hOutLoHi, hOutHiLe, hDimH, hEval, ?_, hDstV, hOuts', hDstM, hNormOut, hOutPres, hFrame⟩
      unfold Machine.stepTask
      simp only [hNodupB, hCls, hPeComReg, hModeDec, hModeEq, hNoOp, hcInS, hcBias, hcScale,
        hNotAllNone, Bool.not_true, Bool.false_eq_true, bne_self_eq_false,
        show (peCommonOneSrcValue == peCommonTwoSrcValue) = false from rfl,
        ↓reduceIte, bind, Except.bind]; exact hStep
    | neAct actOp =>
      have hNeBody := hBody
      dsimp only at hNeBody
      by_cases hView : (actOp == .copy && classifyTask task == .neView) = true
      · simp only [hView, ↓reduceIte] at hNeBody
        simp only [Bool.and_eq_true] at hView
        have hCopy : actOp = .copy := by cases actOp <;> first | rfl | cases hView.1
        have hCls : classifyTask task = .neView := taskKind_eq_of_beq hView.2
        subst hCopy
        obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
          validateDagNeViewCopy_sound hStripPos hInv.1 hSrcM hNeBody
        have hDstM' : RegionMatches st' dst { dims with h := outHi - outLo }
            (sliceTensor dims (fun ch r col => neNorm (t ch r col)) outLo outHi hHiDim) := hDstM
        refine ⟨fun ch r col => neNorm (t ch r col), st', hOutLoHi, hOutHiLe, hDimH,
          by simpa [outT, evalDagUnaryOp, NeActOpDesc.eval, DagAneNode.outId, DagAneNode.outDims] using hEval, ?_,
          hDstV, hOuts', hDstM', fun _ _ _ => neNorm_neNorm _, hOutPres, hFrame⟩
        unfold Machine.stepTask
        simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact hStep
      · simp only [hView, Bool.false_eq_true, ↓reduceIte] at hNeBody
        obtain ⟨_, hClsRaw, hBody⟩ := ex_bind_sd hNeBody
        have hCls : classifyTask task = .neAct := taskKind_eq_of_beq (guardOk_sd hClsRaw)
        obtain ⟨_, hDwReg, hBody⟩ := ex_bind_sd hBody
        obtain ⟨_, hDwDec, hBody⟩ := ex_bind_sd hBody
        obtain ⟨_, hPgi, hBody⟩ := ex_bind_sd hBody; have hPgi := beq_iff_eq.mp (guardOk_sd hPgi)
        obtain ⟨_, hNcReg, hBody⟩ := ex_bind_sd hBody
        obtain ⟨_, hKindDec, hBody⟩ := ex_bind_sd hBody
        obtain ⟨_, hWideDec, hBody⟩ := ex_bind_sd hBody
        obtain ⟨_, hNcOk, hBody⟩ := ex_bind_sd hBody
        have hNcOk := guardOk_sd hNcOk; simp only [Bool.and_eq_true, beq_iff_eq] at hNcOk
        obtain ⟨_, hNtReg, hBody⟩ := ex_bind_sd hBody
        obtain ⟨_, hOcgDec, hBody⟩ := ex_bind_sd hBody
        obtain ⟨_, hOcg, hBody⟩ := ex_bind_sd hBody; have hOcg := beq_iff_eq.mp (guardOk_sd hOcg)
        obtain ⟨_, hOpReg, hBody⟩ := ex_bind_sd hBody
        obtain ⟨_, hNoShDec, hBody⟩ := ex_bind_sd hBody
        obtain ⟨_, hReluDec, hBody⟩ := ex_bind_sd hBody
        obtain ⟨_, hLutDec, hBody⟩ := ex_bind_sd hBody
        obtain ⟨_, hScReg, hBody⟩ := ex_bind_sd hBody
        obtain ⟨_, hScDec, hBody⟩ := ex_bind_sd hBody
        cases hExp : expectedLutConfig? actOp with
        | none =>
          simp only [hExp] at hBody
          obtain ⟨_, hBits, hBody⟩ := ex_bind_sd hBody
          have hBits := guardOk_sd hBits; simp only [Bool.and_eq_true, beq_iff_eq] at hBits
          rcases hBits with ⟨⟨hNoSh, hLut0⟩, hReluEq⟩
          obtain ⟨_, hSc, hOne⟩ := ex_bind_sd hBody
          have hSc := beq_iff_eq.mp (guardOk_sd hSc)
          cases hop : actOp with
          | copy =>
            simp only [hop] at hReluEq
            obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
              validateDagOneSrc_sound hStripPos hInv.1 hSrcM hOne neNorm
            have hDstM' : RegionMatches st' dst { dims with h := outHi - outLo }
                (sliceTensor dims (fun ch r col => neNorm (t ch r col)) outLo outHi hHiDim) := hDstM
            refine ⟨fun ch r col => neNorm (t ch r col), st', hOutLoHi, hOutHiLe, hDimH,
              by simpa [hop, outT, evalDagUnaryOp, NeActOpDesc.eval, DagAneNode.outId, DagAneNode.outDims] using hEval, ?_,
              hDstV, hOuts', hDstM', fun _ _ _ => neNorm_neNorm _, hOutPres, hFrame⟩
            unfold Machine.stepTask
            simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hWideDec,
              hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
              hLutDec, hLut0, hReluEq, hScReg, hScDec, hSc, bne_self_eq_false, beq_self_eq_true,
              Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
              show ((0 : UInt32) == 1) = false from rfl, ↓reduceIte, bind, Except.bind]; exact hStep
          | relu =>
            simp only [hop] at hReluEq
            obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
              validateDagOneSrc_sound hStripPos hInv.1 hSrcM hOne neRelu
            have hDstM' : RegionMatches st' dst { dims with h := outHi - outLo }
                (sliceTensor dims (fun ch r col => neRelu (t ch r col)) outLo outHi hHiDim) := hDstM
            refine ⟨fun ch r col => neRelu (t ch r col), st', hOutLoHi, hOutHiLe, hDimH,
              by simpa [hop, outT, evalDagUnaryOp, NeActOpDesc.eval, DagAneNode.outId, DagAneNode.outDims] using hEval, ?_,
              hDstV, hOuts', hDstM', fun _ _ _ => neNorm_neRelu _, hOutPres, hFrame⟩
            unfold Machine.stepTask
            simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hWideDec,
              hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
              hLutDec, hLut0, hReluEq, hScReg, hScDec, hSc, bne_self_eq_false, beq_self_eq_true,
              Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
              show ((1 : UInt32) == 0) = false from rfl, show ((0 : UInt32) == 1) = false from rfl,
              Bool.and_false, ↓reduceIte, bind, Except.bind]; exact hStep
          | relu6 | clip _ _ | abs | sign | threshold _ | thresholdedRelu _ | clampMax _ | clampMin _
          | generalLut _ _ _ =>
            simp [hop, expectedLutConfig?, expectedPwlLut?] at hExp
        | some cfg =>
          rcases cfg with ⟨expTbl, expPreScale, expShift?⟩
          simp only [hExp] at hBody
          obtain ⟨_, hBits, hBody⟩ := ex_bind_sd hBody
          have hBits := guardOk_sd hBits; simp only [Bool.and_eq_true, beq_iff_eq] at hBits
          rcases hBits with ⟨hLut1, hRelu0⟩
          obtain ⟨_, hSc, hBody⟩ := ex_bind_sd hBody
          have hSc := guardOk_sd hSc; simp only [Bool.and_eq_true, beq_iff_eq] at hSc
          rcases hSc with ⟨hScEq, hScFin⟩
          obtain ⟨tbl, hLutTbl, hBody⟩ := ex_bind_sd hBody
          obtain ⟨_, hTblEq, hBodyAfterTbl⟩ := ex_bind_sd hBody
          have hTblEq := beq_iff_eq.mp (guardOk_sd hTblEq); subst hTblEq
          cases hSh : expShift? with
          | none =>
            simp only [hSh] at hBodyAfterTbl
            obtain ⟨_, hNoSh, hOne⟩ := ex_bind_sd hBodyAfterTbl
            have hNoSh := beq_iff_eq.mp (guardOk_sd hNoSh)
            obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
              validateDagOneSrc_sound hStripPos hInv.1 hSrcM hOne (fun u => tbl.eval expPreScale none u false)
            have hFunEq : (fun ch oy col => tbl.eval expPreScale none (sliceTensor dims t outLo outHi hHiDim ch oy col) false) =
                sliceTensor dims outT outLo outHi hHiDim :=
              funext fun ch => funext fun oy => funext fun col =>
                lutTable_eval_eq_op hOpV (hSh ▸ hExp)
                  (t ch ⟨outLo + oy.val, by have := oy.isLt; dsimp only at this; omega⟩ col)
            rw [hFunEq] at hDstM
            refine ⟨outT, st', hOutLoHi, hOutHiLe, hDimH, hEval, ?_, hDstV, hOuts', hDstM, hNormOut, hOutPres, hFrame⟩
            unfold Machine.stepTask
            simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hWideDec,
              hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
              hLutDec, hLut1, hRelu0, hScReg, hScDec, hScEq, hScFin, hLutTbl, bne_self_eq_false,
              beq_self_eq_true, Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
              show ((1 : UInt32) == 0) = false from rfl, show ((0 : UInt32) == 1) = false from rfl,
              Bool.false_and, ↓reduceIte, bind, Except.bind]; exact hStep
          | some expShift =>
            simp only [hSh] at hBodyAfterTbl
            obtain ⟨_, hNoSh, hBodyAfterTbl⟩ := ex_bind_sd hBodyAfterTbl
            have hNoSh := beq_iff_eq.mp (guardOk_sd hNoSh)
            obtain ⟨_, hSeReg, hBodyAfterTbl⟩ := ex_bind_sd hBodyAfterTbl
            obtain ⟨_, hSeDec, hBodyAfterTbl⟩ := ex_bind_sd hBodyAfterTbl
            obtain ⟨_, hSe1, hBodyAfterTbl⟩ := ex_bind_sd hBodyAfterTbl
            have hSe1 := beq_iff_eq.mp (guardOk_sd hSe1)
            obtain ⟨_, hSbReg, hBodyAfterTbl⟩ := ex_bind_sd hBodyAfterTbl
            obtain ⟨_, hSbDec, hBodyAfterTbl⟩ := ex_bind_sd hBodyAfterTbl
            obtain ⟨_, hSb, hOne⟩ := ex_bind_sd hBodyAfterTbl
            have hSb := guardOk_sd hSb; simp only [Bool.and_eq_true, beq_iff_eq] at hSb
            rcases hSb with ⟨hSbEq, hSbFin⟩
            obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
              validateDagOneSrc_sound hStripPos hInv.1 hSrcM hOne (fun u => tbl.eval expPreScale (some expShift) u false)
            have hFunEq : (fun ch oy col => tbl.eval expPreScale (some expShift) (sliceTensor dims t outLo outHi hHiDim ch oy col) false) =
                sliceTensor dims outT outLo outHi hHiDim :=
              funext fun ch => funext fun oy => funext fun col =>
                lutTable_eval_eq_op hOpV (hSh ▸ hExp)
                  (t ch ⟨outLo + oy.val, by have := oy.isLt; dsimp only at this; omega⟩ col)
            rw [hFunEq] at hDstM
            refine ⟨outT, st', hOutLoHi, hOutHiLe, hDimH, hEval, ?_, hDstV, hOuts', hDstM, hNormOut, hOutPres, hFrame⟩
            unfold Machine.stepTask
            simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hWideDec,
              hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
              hLutDec, hLut1, hRelu0, hScReg, hScDec, hScEq, hScFin, hLutTbl, hSeReg, hSeDec, hSe1,
              hSbReg, hSbDec, hSbEq, hSbFin, bne_self_eq_false, beq_self_eq_true, Bool.not_true,
              Bool.or_self, Bool.and_self, Bool.false_eq_true,
              show ((1 : UInt32) == 0) = false from rfl, show ((0 : UInt32) == 1) = false from rfl,
              Bool.false_and, ↓reduceIte, bind, Except.bind]; exact hStep
  | binary xId zId outId xDims zDims outDims binOp rev =>
    rcases hNdV with ⟨hc0, hh0, hw0, _, _, _, houtEq, hbx, hbz⟩
    obtain ⟨_, hSpat, hBody1⟩ := ex_bind_sd hBody
    have hSpat := guardOk_sd hSpat; simp only [Bool.and_eq_true, beq_iff_eq] at hSpat
    rcases hSpat with ⟨⟨⟨⟨⟨⟨⟨hxH, hxW⟩, hzH⟩, hzW⟩, hoH⟩, hoW⟩, hInLoEq⟩, hInHiEq⟩
    subst inLo; subst inHi
    obtain ⟨xReg, hResX, hBody2⟩ := ex_bind_sd hBody1
    obtain ⟨zReg, hResZ, hBody3⟩ := ex_bind_sd hBody2
    obtain ⟨_, hCls, hBody4⟩ := ex_bind_sd hBody3; have hCls := taskKind_eq_of_beq (guardOk_sd hCls)
    obtain ⟨_, hPeComReg, hBody5⟩ := ex_bind_sd hBody4
    obtain ⟨_, hModeDec, hBody6⟩ := ex_bind_sd hBody5
    obtain ⟨_, hModeEq, hTwo⟩ := ex_bind_sd hBody6; have hModeEq := beq_iff_eq.mp (guardOk_sd hModeEq)
    have hxHi : outHi ≤ xDims.h := by omega
    have hzHi : outHi ≤ zDims.h := by omega
    have hoHi : outHi ≤ outDims.h := by omega
    obtain ⟨tx, htxLookup, hxM⟩ := resolveStripInput_sound hInv hxH hxHi hResX
    obtain ⟨tz, htzLookup, hzM⟩ := resolveStripInput_sound hInv hzH hzHi hResZ
    let outT : Tensor UInt16 outDims := fun ch r col =>
      let a := tx.bget hbx ch r col
      let b := tz.bget hbz ch r col
      if rev then peF16Binary (peBinOpToMachine binOp) b a
      else peF16Binary (peBinOpToMachine binOp) a b
    have hEval : evalDagNode vEnv (.binary xId zId outId xDims zDims outDims binOp rev) =
        some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
      have hcond : xDims = xDims ∧ zDims = zDims ∧ outDims = bcastDims xDims zDims := ⟨rfl, rfl, houtEq⟩
      have hb : BcastValid xDims outDims ∧ BcastValid zDims outDims := ⟨hbx, hbz⟩
      dsimp only [evalDagNode]; rw [htxLookup, htzLookup]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hcond), dite_eq_left_of_eq_true (eq_true hb)]
    have hStripHPos : 0 < outHi - outLo := by omega
    have hbxS := strip_bcastValid hStripHPos hbx
    have hbzS := strip_bcastValid hStripHPos hbz
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagTwoSrc_sound (dx := { xDims with h := outHi - outLo })
        (dz := { zDims with h := outHi - outLo }) (dout := { outDims with h := outHi - outLo })
        ⟨hc0, hStripHPos, hw0⟩ hbxS hbzS hInv.1 hxM hzM hTwo
    have hOutTEq :
        (fun ch oy col =>
          let a := (sliceTensor xDims tx outLo outHi hxHi).bget hbxS ch oy col
          let b := (sliceTensor zDims tz outLo outHi hzHi).bget hbzS ch oy col
          if rev then peF16Binary (peBinOpToMachine binOp) b a
          else peF16Binary (peBinOpToMachine binOp) a b) =
        sliceTensor outDims outT outLo outHi hoHi := by
      funext ch oy col
      dsimp only [sliceTensor, outT]
      rw [sliceTensor_bget (by omega) (by omega) hOutLoHi hoHi hbx hbxS tx ch oy col,
          sliceTensor_bget (by omega) (by omega) hOutLoHi hoHi hbz hbzS tz ch oy col]
    dsimp only at hDstM
    rw [hOutTEq] at hDstM
    have hNormOut : TensorNormed { outDims with h := outHi - outLo } (sliceTensor outDims outT outLo outHi hoHi) :=
      fun ch oy col => by
        dsimp only [sliceTensor, outT]; split <;> exact neNorm_peF16Binary _ _ _
    refine ⟨outT, st', hOutLoHi, hOutHiLe, hoH, hEval, ?_, hDstV, hOuts', hDstM, hNormOut, hOutPres, hFrame⟩
    unfold Machine.stepTask
    simp only [hNodupB, hCls, hPeComReg, hModeDec, hModeEq,
      Bool.not_true, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, bind, Except.bind]; exact hStep
  | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act =>
    rcases hNdV with ⟨hc0, hh0, hw0, _, _, _, _, _, _, _, _, _, _, _, _, _, hDwC, _, _, _, _, hActV, hEffSome⟩
    cases hEff : effectiveConvBias? outDims.c bias? act with
    | none => simp [hEff] at hEffSome
    | some effBias? =>
    obtain ⟨_, hSpat, hBody1⟩ := ex_bind_sd hBody
    have hSpat := guardOk_sd hSpat; simp only [Bool.and_eq_true, beq_iff_eq] at hSpat
    rcases hSpat with ⟨⟨⟨⟨⟨hInH, hInW⟩, hOutH⟩, hOutW⟩, rfl⟩, rfl⟩
    obtain ⟨_, hKOk, hBody2⟩ := ex_bind_sd hBody1
    have hKOk := guardOk_sd hKOk
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hKOk
    have hKernel : (kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1) := by
      rcases hKOk with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      · exact Or.inl ⟨h1, h2, h3, h4⟩
      · exact Or.inr ⟨h1, h2, h3, h4⟩
    have hIs3x3Eq : (kh == 3 && kw == 3 && pt == 1 && pl == 1) = (kh == 3) := by
      rcases hKernel with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> rfl
    obtain ⟨_, hHaloB, hBody3⟩ := ex_bind_sd hBody2
    have hHalo : (inLo, inHi) = haloInBand hFull (if kh == 3 then 1 else 0) outLo outHi := by
      have h := of_decide_eq_true (guardOk_sd hHaloB)
      simpa [hIs3x3Eq] using h
    obtain ⟨srcReg, hResIn, hBody4⟩ := ex_bind_sd hBody3
    obtain ⟨_, hCls, hConv⟩ := ex_bind_sd hBody4
    have hCls := taskKind_eq_of_beq (guardOk_sd hCls)
    have hInHiDim : inHi ≤ inDims.h := by omega
    have hOutHiDim : outHi ≤ outDims.h := by omega
    obtain ⟨t, htLookup, hSrcM⟩ := resolveStripInput_sound hInv hInH hInHiDim hResIn
    have hConv' : validateDagNeConv hwx info out0 totalTasks taskId task.writes
        { inDims with h := inHi - inLo } { outDims with h := outHi - outLo }
        kh kw 1 1 (if kh == 3 then stripPadTop outLo else 0) pl isDw weights bias? act srcReg =
        .ok (dst, stages) := by
      simpa [hIs3x3Eq] using hConv
    have hOutStripPos : 0 < ({ outDims with h := outHi - outLo } : TensorDims).c ∧
        0 < ({ outDims with h := outHi - outLo } : TensorDims).h ∧
        0 < ({ outDims with h := outHi - outLo } : TensorDims).w := ⟨hc0, by dsimp only; omega, hw0⟩
    have hDwCS : isDw = true →
        ({ inDims with h := inHi - inLo } : TensorDims).c = ({ outDims with h := outHi - outLo } : TensorDims).c ∧
        1 < ({ inDims with h := inHi - inLo } : TensorDims).c ∧
        ¬(kh = 1 ∧ kw = 1 ∧ 1 = 1 ∧ 1 = 1) := hDwC
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNeConv_sound (inDims := { inDims with h := inHi - inLo })
        (outDims := { outDims with h := outHi - outLo })
        hOutStripPos (Or.inl rfl) (Or.inl rfl) hDwCS hActV hEff hInv.1 hSrcM hConv'
    let cinW := if isDw then 1 else inDims.c
    let taps := kh * kw
    let readGlobal (c y x : Nat) : UInt16 :=
      if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let weightAt (oc ci tp : Nat) : UInt16 :=
      weights.getD ((oc * cinW + ci) * taps + tp) 0x0000
    let biasAt (oc : Nat) : UInt16 :=
      match (generalizing := false) effBias? with
      | none => 0x0000
      | some b => b.getD oc 0x0000
    let outT : Tensor UInt16 outDims := fun ch r col =>
      act.eval (evalNeConvPixel inDims.h inDims.w cinW kh kw 1 1 pt pl isDw
        readGlobal weightAt biasAt ch.val r.val col.val)
    have hEval : evalDagNode vEnv (.neConv inId outId inDims outDims kh kw 1 1 pt pl isDw weights bias? act) =
        some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
      simp only [evalDagNode, htLookup, hEff, ↓reduceDIte]; rfl
    rcases hDstM with ⟨dstBuf, hReadDst, hDstElem⟩
    have hDstM' : RegionMatches st' dst { outDims with h := outHi - outLo }
        (sliceTensor outDims outT outLo outHi hOutHiDim) :=
      ⟨dstBuf, hReadDst, fun ch oy col => by
        rw [hDstElem ch oy col]
        dsimp only [sliceTensor, outT]
        apply congrArg some
        apply congrArg act.eval
        exact strip_neConv_eval_eq t hInH ⟨hOutLoHi, hOutHiLe⟩ hInHiDim hKernel hHalo
          ch.val oy.val col.val oy.isLt⟩
    have hNormOut : TensorNormed { outDims with h := outHi - outLo } (sliceTensor outDims outT outLo outHi hOutHiDim) :=
      fun ch oy col => neNorm_convActDesc hActV (neNorm_q15ToFp16 _)
    refine ⟨outT, st', hOutLoHi, hOutHiLe, hOutH, hEval, ?_, hDstV, hOuts', hDstM', hNormOut, hOutPres, hFrame⟩
    unfold Machine.stepTask
    simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hStep
  | pePool _ _ _ _ _ _ _ _ _ _ _ => cases hBody
  | nePool _ _ _ _ _ _ _ _ _ _ _ => cases hBody
  | cSlice _ _ _ _ _ => cases hBody
  | cConcat _ _ _ _ => cases hBody
  | peReduce _ _ _ _ _ _ _ => cases hBody
  | neChannelReduce _ _ _ _ _ => cases hBody
  | reshape _ _ _ _ _ => cases hBody
  | transpose _ _ _ _ _ => cases hBody
  | matmulTr _ _ _ _ _ => cases hBody
  | neMatmul _ _ _ _ _ _ _ _ _ _ => cases hBody
  | matmulJoin _ _ _ _ _ _ => cases hBody
  | constAnchor _ _ _ => cases hBody
  | slice4D _ _ _ _ _ _ _ _ _ => cases hBody
  | hwConcat _ _ _ _ _ => cases hBody

private theorem validateStripStep_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {descOutId : ValueId} {fullOutDims : TensorDims} {tOut : Tensor UInt16 fullOutDims}
    {inMap : StripInputMap} {lastUse : ValueId → Nat}
    {hFull wFull y0 y1 totalTasks taskId localIdx outLo outHi inLo inHi : Nat}
    {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {nd : DagAneNode} {task : DecodedTask} {stripLoc stripLoc' : StripLiveLocMap} {st : ProgState}
    (hFullGt1 : 1 < hFull)
    (hY01 : y0 < y1) (hY1Le : y1 ≤ fullOutDims.h)
    (hNdV : nd.Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (hInv : StripLiveStateMatch out0 hFull wFull vEnv inMap stripLoc st)
    (hOutPrev : OutputRowsMatch out0 fullOutDims tOut y0 st)
    (hVal : validateStripStep hwx info out0 descOutId fullOutDims inMap lastUse
      hFull wFull y0 y1 totalTasks taskId localIdx nd task outLo outHi inLo inHi stripLoc = .ok stripLoc') :
    ∃ vEnv' st', evalDagNode vEnv nd = some vEnv' ∧
      Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      (∀ k, (lookupDagVal vEnv' k).isSome = (lookupShape ((nd.outId, nd.outDims) :: sEnv) k).isSome) ∧
      StripLiveStateMatch out0 hFull wFull vEnv' inMap stripLoc' st' ∧
      OutputRowsMatch out0 fullOutDims tOut y0 st' := by
  unfold validateStripStep at hVal
  obtain ⟨_, hNodupB, hVal⟩ := ex_bind_sd hVal; have hNodupB := guardOk_sd hNodupB
  obtain ⟨⟨dst, stages⟩, hBody, hTail⟩ := ex_bind_sd hVal; dsimp only at hTail
  have hOutGateAndTail :
      (if nd.outId == descOutId then
        outLo = y0 ∧ outHi = y1 ∧
        { nd.outDims with h := outHi - outLo } = { fullOutDims with h := y1 - y0 } ∧
        dst = outputStripSurfRegion out0 fullOutDims y0
      else ∀ a sp, dst.target ≠ .outputSurf a sp) ∧
      checkDisjointAll dst { nd.outDims with h := outHi - outLo } taskId (stripLocToLiveLoc stripLoc) = .ok () ∧
      checkStageDisjointAll stages taskId (stripLocToLiveLoc stripLoc) = .ok () ∧
      stripLoc' = (nd.outId, dst, { nd.outDims with h := outHi - outLo }, outLo, outHi) ::
        (stripLoc.filter fun e => lastUse e.1 > localIdx) := by
    by_cases hIsOut : (nd.outId == descOutId) = true
    · simp only [hIsOut, ↓reduceIte] at hTail ⊢
      obtain ⟨_, hBand, hTail⟩ := ex_bind_sd hTail
      have hBand := guardOk_sd hBand; simp only [Bool.and_eq_true, beq_iff_eq] at hBand
      obtain ⟨_, hDims, hTail⟩ := ex_bind_sd hTail
      have hDims : { nd.outDims with h := outHi - outLo } = { fullOutDims with h := y1 - y0 } :=
        of_decide_eq_true (guardOk_sd hDims)
      obtain ⟨_, hReg, hTail⟩ := ex_bind_sd hTail
      have hReg : dst = outputStripSurfRegion out0 fullOutDims y0 :=
        of_decide_eq_true (guardOk_sd hReg)
      obtain ⟨_, hDisj, hTail⟩ := ex_bind_sd hTail
      obtain ⟨_, hStage, hPure⟩ := ex_bind_sd hTail
      cases hPure
      exact ⟨⟨hBand.1, hBand.2, hDims, hReg⟩, hDisj, hStage, rfl⟩
    · simp only [hIsOut, Bool.false_eq_true, ↓reduceIte] at hTail ⊢
      obtain ⟨_, hNotOut, hTail⟩ := ex_bind_sd hTail
      have hNotOut := guardOk_sd hNotOut
      have hNotOutProp : ∀ a sp, dst.target ≠ .outputSurf a sp := by
        intro a sp hEq; rw [hEq] at hNotOut; cases hNotOut
      obtain ⟨_, hDisj, hTail⟩ := ex_bind_sd hTail
      obtain ⟨_, hStage, hPure⟩ := ex_bind_sd hTail
      cases hPure
      exact ⟨hNotOutProp, hDisj, hStage, rfl⟩
  rcases hOutGateAndTail with ⟨hOutGate, hDisjAll, hStageAll, rfl⟩
  have hFreshS : lookupShape sEnv nd.outId = none := hNdV.fresh
  have hFreshV := lookupDagVal_none_of_shape_none_sd hDom hFreshS
  obtain ⟨outT, st', hOutLoHi, hOutHiLe, hOutH, hEval, hStep, hDstV, hOuts', hDstM, _, hOutPres, hFrame⟩ :=
    validateStripNodeTask_sound hFullGt1 hNodupB hNdV hInv hBody
  have hDom' : ∀ k, (lookupDagVal ((nd.outId, ⟨nd.outDims, outT⟩) :: vEnv) k).isSome =
      (lookupShape ((nd.outId, nd.outDims) :: sEnv) k).isSome := fun k => by
    unfold lookupDagVal lookupShape; by_cases hk : nd.outId == k <;> simp [hk, hDom k]
  exact ⟨_, st', hEval, hStep, hDom',
    stripLiveStateMatch_after_step hInv hFreshV hOutH hOutLoHi hOutHiLe hOuts' hOutPres.1
      hDstV hDstM hFrame hDisjAll hStageAll,
    outputRowsMatch_after_step hOutPrev hOuts' hOutPres hY01 hY1Le hOutGate⟩

private theorem validateStripSteps_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {descOutId : ValueId} {fullOutDims : TensorDims} {tOut : Tensor UInt16 fullOutDims}
    {inMap : StripInputMap} {lastUse : ValueId → Nat}
    {hFull wFull y0 y1 totalTasks : Nat}
    (hFullGt1 : 1 < hFull) (hY01 : y0 < y1) (hY1Le : y1 ≤ fullOutDims.h) :
    ∀ {taskId localIdx : Nat} {sEnv sEnvOut : List (ValueId × TensorDims)} {vEnv : DagEnv}
      {nodes : List DagAneNode} {tasks : List DecodedTask}
      {ivs : List ((Nat × Nat) × (Nat × Nat))}
      {stripLoc stripLocFinal : StripLiveLocMap} {st : ProgState},
      DagNodesValid sEnv nodes sEnvOut →
      (∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) →
      StripLiveStateMatch out0 hFull wFull vEnv inMap stripLoc st →
      OutputRowsMatch out0 fullOutDims tOut y0 st →
      validateStripSteps hwx info out0 descOutId fullOutDims inMap lastUse
        hFull wFull y0 y1 totalTasks taskId localIdx nodes tasks ivs stripLoc = .ok stripLocFinal →
      ∃ vEnvFinal stFinal, evalDagNodes vEnv nodes = some vEnvFinal ∧
        Machine.runTasksFrom hwx info totalTasks taskId tasks st = .ok stFinal ∧
        StripLiveStateMatch out0 hFull wFull vEnvFinal inMap stripLocFinal stFinal ∧
        OutputRowsMatch out0 fullOutDims tOut y0 stFinal
  | _, _, _, _, vEnv, [], [], [], _, _, st, _, _, hInv, hOutPrev, hVal => by
    cases hVal; exact ⟨vEnv, st, rfl, rfl, hInv, hOutPrev⟩
  | taskId, localIdx, _, _, _, nd :: nds, task :: tasks, ((outLo, outHi), (inLo, inHi)) :: ivs,
      _, _, _, ⟨hndV, hrestV⟩, hDom, hInv, hOutPrev, hVal => by
    unfold validateStripSteps at hVal
    obtain ⟨loc', hStepVal, hRestVal⟩ := ex_bind_sd hVal
    obtain ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hOutPrev'⟩ :=
      validateStripStep_sound hFullGt1 hY01 hY1Le hndV hDom hInv hOutPrev hStepVal
    obtain ⟨vEnvF, stF, hEvRest, hRunRest, hInvF, hOutPrevF⟩ :=
      validateStripSteps_sound hFullGt1 hY01 hY1Le hrestV hDom' hInv' hOutPrev' hRestVal
    exact ⟨vEnvF, stF, by simp [evalDagNodes, hEv1, hEvRest],
      by simp [Machine.runTasksFrom, hRun1, hRunRest, bind, Except.bind], hInvF, hOutPrevF⟩
  | _, _, _, _, _, [], _ :: _, _, _, _, _, _, _, _, _, hVal => by cases hVal
  | _, _, _, _, _, [], [], _ :: _, _, _, _, _, _, _, _, hVal => by cases hVal
  | _, _, _, _, _, _ :: _, [], _, _, _, _, _, _, _, _, hVal => by cases hVal
  | _, _, _, _, _, _ :: _, _ :: _, [], _, _, _, _, _, _, _, hVal => by cases hVal

-- ============================================================================
-- 4. Outer Strip Induction, `validateStripDagHwx_sound`, and `S_c2_strip_dag`
-- ============================================================================

private theorem runTasksFrom_append (hwx : ByteArray) (info : HwxInfo) (totalTasks : Nat) :
    ∀ (start : Nat) (ts1 ts2 : List DecodedTask) (st : ProgState),
      Machine.runTasksFrom hwx info totalTasks start (ts1 ++ ts2) st =
      (Machine.runTasksFrom hwx info totalTasks start ts1 st >>=
        Machine.runTasksFrom hwx info totalTasks (start + ts1.length) ts2)
  | start, [], ts2, st => by
    simp [Machine.runTasksFrom, bind, Except.bind]
  | start, t :: ts1, ts2, st => by
    simp only [List.cons_append, Machine.runTasksFrom, bind, Except.bind]
    cases hStep : Machine.stepTask hwx info totalTasks start t st with
    | error e => rfl
    | ok st' =>
      have ih := runTasksFrom_append hwx info totalTasks (start + 1) ts1 ts2 st'
      have hIdx : start + (t :: ts1).length = start + 1 + ts1.length := by simp; omega
      rw [hIdx]; exact ih

private theorem initStripInputMap_props (hFull wFull : Nat) :
    ∀ {ss : List ValidatedSurface} {inps : List DagAneInput} {inMap : StripInputMap},
      initStripInputMap hFull wFull ss inps = .ok inMap →
      (∀ (s : ValidatedSurface) (inp : DagAneInput), (s, inp) ∈ ss.zip inps → s.span.toNat = surfSpan inp.dims) ∧
      (∀ v s d, (v, s, d) ∈ inMap →
        (s, { id := v, dims := d : DagAneInput }) ∈ ss.zip inps ∧ d.h = hFull ∧ d.w = wFull)
  | [], [], _, h => by
    cases h
    exact ⟨fun _ _ hm => by simp at hm, fun _ _ _ hm => by simp at hm⟩
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | s :: ss, inp :: inps, _, h => by
    unfold initStripInputMap at h
    obtain ⟨_, hSpan, h⟩ := ex_bind_sd h; have hSpan := beq_iff_eq.mp (guardOk_sd hSpan)
    obtain ⟨_, hDims, h⟩ := ex_bind_sd h
    have hDims := guardOk_sd hDims; simp only [Bool.and_eq_true, beq_iff_eq] at hDims
    obtain ⟨rest, hRest, hPure⟩ := ex_bind_sd h; cases hPure
    have ⟨hSpRest, hMapRest⟩ := initStripInputMap_props hFull wFull hRest
    refine ⟨fun s' inp' hm => ?_, fun v s' d hm => ?_⟩
    · rcases List.mem_cons.mp hm with heq | hm'
      · cases heq; exact hSpan
      · exact hSpRest s' inp' hm'
    · rcases List.mem_cons.mp hm with heq | hm'
      · cases heq; exact ⟨List.mem_cons_self .., hDims.1, hDims.2⟩
      · obtain ⟨hm', hh', hw'⟩ := hMapRest v s' d hm'
        exact ⟨List.mem_cons_of_mem _ hm', hh', hw'⟩

private theorem initDagEnv_dom_sd (desc : DagAneDesc) (xs : desc.Inputs) (k : ValueId) :
    (lookupDagVal (initDagEnv desc xs) k).isSome =
    (lookupShape (dagInputShapeEnv desc.inputs.toList) k).isSome := by
  have hAux : ∀ {n : Nat} (f : Fin n → DagAneInput) (g : (i : Fin n) → Tensor UInt16 (f i).dims),
      (lookupDagVal (List.ofFn fun i : Fin n => ((f i).id, (⟨(f i).dims, g i⟩ : DagVal))) k).isSome =
      (lookupShape (dagInputShapeEnv (List.ofFn f)) k).isSome := by
    intro n; induction n with
    | zero => intro _ _; simp [List.ofFn, lookupDagVal, dagInputShapeEnv, lookupShape]
    | succ _ ih =>
      intro f g; rw [List.ofFn_succ, List.ofFn_succ, dagInputShapeEnv, lookupDagVal, lookupShape]
      by_cases hEq : (f 0).id == k
      · simp [hEq]
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact ih (fun i => f i.succ) (fun i => g i.succ)
  have hToList : desc.inputs.toList = List.ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) := by
    apply List.ext_getElem <;> simp
  rw [hToList]; exact hAux (fun i => desc.inputs[i]) xs

private theorem validateStripLoop_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {desc : DagAneDesc} {radii : Array Nat} {inMap : StripInputMap}
    {lastUse : ValueId → Nat} {hFull wFull hOut sCount totalTasks : Nat}
    {xs : desc.Inputs} {envFinal : List (ValueId × TensorDims)} {vEnvOut : DagEnv}
    {tOut : Tensor UInt16 desc.outDims}
    (hOutH : desc.outDims.h = hFull)
    (hFullGt1 : 1 < hFull) (hOutGe1 : 1 ≤ hOut) (hSCountEq : sCount = ceilDiv hFull hOut)
    (hNodesV : DagNodesValid (dagInputShapeEnv desc.inputs.toList) desc.nodes.toList envFinal)
    (hEvOut : evalDagNodes (initDagEnv desc xs) desc.nodes.toList = some vEnvOut)
    (hLookupOut : lookupDagVal vEnvOut desc.outId = some ⟨desc.outDims, tOut⟩) :
    ∀ (rem s : Nat) (tasks : List DecodedTask) (st : ProgState),
      rem = sCount - s →
      StripInputMatch hFull wFull (initDagEnv desc xs) inMap st →
      OutputRowsMatch out0 desc.outDims tOut (min hFull (s * hOut)) st →
      validateStripLoop hwx info out0 desc radii inMap lastUse hFull wFull hOut sCount totalTasks
        s tasks = .ok () →
      ∃ stFinal,
        Machine.runTasksFrom hwx info totalTasks (s * desc.nodes.size) tasks st = .ok stFinal ∧
        OutputRowsMatch out0 desc.outDims tOut (min hFull (sCount * hOut)) stFinal
  | 0, s, tasks, st, hRem, _, hOutM, hLoop => by
    have hsGe : sCount ≤ s := by omega
    unfold validateStripLoop at hLoop
    simp only [hsGe, ↓reduceIte] at hLoop
    have hEmpty := guardOk_sd hLoop
    have hNil : tasks = [] := by cases tasks with | nil => rfl | cons _ _ => simp at hEmpty
    subst hNil
    have hMinEq : min hFull (s * hOut) = min hFull (sCount * hOut) := by
      have h1 : hFull ≤ sCount * hOut := hSCountEq ▸ ceilDiv_mul_ge hOutGe1
      have h2 : sCount * hOut ≤ s * hOut := Nat.mul_le_mul_right hOut hsGe
      omega
    rw [hMinEq] at hOutM
    exact ⟨st, rfl, hOutM⟩
  | rem + 1, s, tasks, st, hRem, hInM, hOutM, hLoop => by
    have hsLt : s < sCount := by omega
    have hNotGe : ¬(s ≥ sCount) := by omega
    unfold validateStripLoop at hLoop
    simp only [hNotGe, ↓reduceIte] at hLoop
    obtain ⟨_, hTakeLen, hLoop⟩ := ex_bind_sd hLoop
    have hTakeLen : (tasks.take desc.nodes.size).length = desc.nodes.size := beq_iff_eq.mp (guardOk_sd hTakeLen)
    obtain ⟨_, hBandOk, hLoop⟩ := ex_bind_sd hLoop
    have hBandOk := guardOk_sd hBandOk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hBandOk
    obtain ⟨⟨outIvs, inIvs⟩, _, hLoop⟩ := ex_bind_sd hLoop; dsimp only at hLoop
    obtain ⟨_, _, hLoop⟩ := ex_bind_sd hLoop
    obtain ⟨stripLocFinal, hStripSteps, hLoop⟩ := ex_bind_sd hLoop
    obtain ⟨⟨outReg, outDims, outLo, outHi⟩, hOutLoc, hLoop⟩ := ex_bind_sd hLoop
    have hOutLoc := requireSome_sd hOutLoc; dsimp only at hLoop
    obtain ⟨_, hOutBandG, hLoop6⟩ := ex_bind_sd hLoop
    have hOutBandEq := guardOk_sd hOutBandG; simp only [Bool.and_eq_true, beq_iff_eq] at hOutBandEq
    obtain ⟨_, hOutDimsG, hLoop7⟩ := ex_bind_sd hLoop6
    have hOutDimsEq : outDims = { desc.outDims with h := (stripOutBand hFull hOut s).2 - (stripOutBand hFull hOut s).1 } :=
      of_decide_eq_true (guardOk_sd hOutDimsG)
    obtain ⟨_, hOutRegG, hRestLoop⟩ := ex_bind_sd hLoop7
    have hOutRegEq : outReg = outputStripSurfRegion out0 desc.outDims (stripOutBand hFull hOut s).1 :=
      of_decide_eq_true (guardOk_sd hOutRegG)
    have hy0Eq : (stripOutBand hFull hOut s).1 = s * hOut := rfl
    have hy1Eq : (stripOutBand hFull hOut s).2 = min hFull (s * hOut + hOut) := rfl
    have hy0Lt : s * hOut < hFull := stripOutBand_lt_full hOutGe1 (hSCountEq ▸ hsLt)
    have hMinPrev : min hFull (s * hOut) = s * hOut := Nat.min_eq_right (by omega)
    rw [hMinPrev] at hOutM
    have hInv0 : StripLiveStateMatch out0 hFull wFull (initDagEnv desc xs) inMap [] st :=
      ⟨⟨hOutM.choose, hOutM.choose_spec.1⟩, hInM, fun _ _ _ _ _ hm => by cases hm⟩
    obtain ⟨vEnvS, stAfter, hEvS, hRunStrip, hInvAfter, hOutAfter⟩ :=
      validateStripSteps_sound hFullGt1 hBandOk.1 (by omega)
        hNodesV (initDagEnv_dom_sd desc xs) hInv0 (by simpa [hy0Eq] using hOutM) hStripSteps
    have hvEq : vEnvS = vEnvOut := Option.some.inj (hEvS.symm.trans hEvOut)
    subst hvEq
    rcases hOutBandEq with ⟨rfl, rfl⟩
    rcases hOutDimsEq with rfl
    rcases hOutRegEq with rfl
    have ⟨_, _, _, fullD', hHi', t', hFull'H, _, ht'Lookup, hRegOutM⟩ :=
      hInvAfter.2.2 desc.outId
        (outputStripSurfRegion out0 desc.outDims (stripOutBand hFull hOut s).1)
        { desc.outDims with h := (stripOutBand hFull hOut s).2 - (stripOutBand hFull hOut s).1 }
        (stripOutBand hFull hOut s).1 (stripOutBand hFull hOut s).2 (lookupStripLoc_mem hOutLoc)
    have hSigEq : (⟨fullD', t'⟩ : DagVal) = ⟨desc.outDims, tOut⟩ :=
      Option.some.inj (ht'Lookup.symm.trans hLookupOut)
    have hFullDEq : fullD' = desc.outDims := congrArg Sigma.fst hSigEq
    subst hFullDEq
    have ht'Eq : t' = tOut := eq_of_heq (Sigma.mk.inj hSigEq).2
    subst t'
    rcases hOutAfter with ⟨yAfter, hyAfter, hRowsPrev⟩
    rcases hRegOutM with ⟨bufOut, hReadOut, hStripElems⟩
    simp only [outputStripSurfRegion, ProgState.readBuf, hyAfter, beq_self_eq_true,
      Array.find?_singleton, ↓reduceIte, Except.ok.injEq] at hReadOut
    subst hReadOut
    have hOutNext : OutputRowsMatch out0 desc.outDims tOut (min hFull ((s + 1) * hOut)) stAfter := by
      refine ⟨yAfter, hyAfter, fun ch r col hrLt => ?_⟩
      by_cases hlt0 : r.val < s * hOut
      · exact hRowsPrev ch r col (by simpa [hy0Eq] using hlt0)
      · have hNextEq : (s + 1) * hOut = s * hOut + hOut := by rw [Nat.add_mul, Nat.one_mul]
        have hoyLt : r.val - s * hOut < (stripOutBand hFull hOut s).2 - (stripOutBand hFull hOut s).1 := by
          rw [hy0Eq, hy1Eq]; omega
        have hElemS := hStripElems ch ⟨r.val - s * hOut, hoyLt⟩ col
        have hOffEq : (outputStripSurfRegion out0 desc.outDims (stripOutBand hFull hOut s).1).port.offset
            ch.val (r.val - s * hOut) col.val = surfOffset desc.outDims ch.val r.val col.val := by
          simp only [outputStripSurfRegion, MemPort.offset, surfOffset, hy0Eq]
          have h1 : s * hOut * surfRow desc.outDims + (r.val - s * hOut) * surfRow desc.outDims =
              r.val * surfRow desc.outDims := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
          omega
        unfold elem
        rw [← hOffEq, hElemS]
        dsimp only [sliceTensor]
        congr 2; apply Fin.ext; dsimp only; rw [hy0Eq]; omega
    have hInNext : StripInputMatch hFull wFull (initDagEnv desc xs) inMap stAfter := by
      -- `stAfter.inputs = st.inputs` since `stAfter` came from `hInvAfter.2.1` and `initDagEnv` lookup
      intro v surf inD hm
      have ⟨hc, hh, hw, t, htLookup, _⟩ := hInM v surf inD hm
      have ⟨_, _, _, t2, ht2Lookup, hRead2⟩ := hInvAfter.2.1 v surf inD hm
      -- `t` and `t2` agree because `lookupDagVal` on `initDagEnv` is preserved under `evalDagNodes`
      have hSameIn : ∀ {sE sEO : List (ValueId × TensorDims)} {vE vEO : DagEnv} {nds : List DagAneNode},
          DagNodesValid sE nds sEO →
          (∀ k, (lookupDagVal vE k).isSome = (lookupShape sE k).isSome) →
          evalDagNodes vE nds = some vEO →
          ∀ k val, lookupDagVal vE k = some val → lookupDagVal vEO k = some val := by
        intro sE sEO vE vEO nds hNV hD hEv
        induction nds generalizing sE vE with
        | nil => cases hEv; intro _ _ h; exact h
        | cons nd rest ih =>
          rcases hNV with ⟨hnd, hrest⟩
          unfold evalDagNodes at hEv
          cases h1 : evalDagNode vE nd with
          | none => simp [h1] at hEv
          | some vE' =>
            simp only [h1] at hEv
            have hFreshNd : lookupShape sE nd.outId = none := hnd.fresh
            have hFreshV := lookupDagVal_none_of_shape_none_sd hD hFreshNd
            have hvE'Cons : ∃ val', vE' = (nd.outId, val') :: vE := evalDagNode_eq_cons h1
            rcases hvE'Cons with ⟨val', rfl⟩
            have hD' : ∀ k, (lookupDagVal ((nd.outId, val') :: vE) k).isSome =
                (lookupShape ((nd.outId, nd.outDims) :: sE) k).isSome := fun k => by
              unfold lookupDagVal lookupShape; by_cases hk : nd.outId == k <;> simp [hk, hD k]
            intro k val hk
            have hne : nd.outId ≠ k := fun hEq => by subst hEq; rw [hFreshV] at hk; cases hk
            exact ih hrest hD' hEv k val (by unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hne, hk])
      have htLookupOut := hSameIn hNodesV (initDagEnv_dom_sd desc xs) hEvOut v ⟨inD, t⟩ htLookup
      have hSigIn : (⟨inD, t⟩ : DagVal) = ⟨inD, t2⟩ := Option.some.inj (htLookupOut.symm.trans ht2Lookup)
      have htEq : t = t2 := eq_of_heq (Sigma.mk.inj hSigIn).2
      subst htEq
      exact ⟨hc, hh, hw, t, htLookup, hRead2⟩
    obtain ⟨stFinal, hRunRest, hOutFinal⟩ :=
      validateStripLoop_sound hOutH hFullGt1 hOutGe1 hSCountEq hNodesV hEvOut hLookupOut
        rem (s + 1) (tasks.drop desc.nodes.size) stAfter (by omega) hInNext hOutNext hRestLoop
    refine ⟨stFinal, ?_, hOutFinal⟩
    have hSplit : Machine.runTasksFrom hwx info totalTasks (s * desc.nodes.size) tasks st =
        Machine.runTasksFrom hwx info totalTasks (s * desc.nodes.size)
          (tasks.take desc.nodes.size ++ tasks.drop desc.nodes.size) st := by
      rw [List.take_append_drop]
    rw [hSplit, runTasksFrom_append, hRunStrip]
    simp only [bind, Except.bind, hTakeLen]
    have hIdx : s * desc.nodes.size + desc.nodes.size = (s + 1) * desc.nodes.size := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hIdx]
    exact hRunRest

private theorem validateStripDagHwx_sound_desc
    (aneIn aneOut : AneProgram) (hwx : ByteArray) (info : HwxInfo)
    (desc : DagAneDesc) (hValid : desc.Valid)
    (hDesc : extractDagAne? aneIn = some desc)
    {strict : Bool}
    (hVal : validateStripDagHwx aneIn aneOut hwx info strict = .ok ())
    (xs : desc.Inputs) :
    ∃ y, Machine.runProgram hwx info (desc.inputSurfaces xs) = .ok #[y] ∧
      ∀ (ch : Fin desc.outDims.c) (r : Fin desc.outDims.h) (col : Fin desc.outDims.w),
        elem desc.outDims y ch r col = some (desc.eval hValid xs ch r col) := by
  unfold validateStripDagHwx at hVal; rw [hDesc] at hVal
  obtain ⟨_, _, hv1⟩ := ex_bind_sd hVal; clear hVal
  obtain ⟨_, hSCountGt1, hv2⟩ := ex_bind_sd hv1; clear hv1
  obtain ⟨_, hOutGe1B, hv3⟩ := ex_bind_sd hv2; clear hv2
  have hOutGe1 : 1 ≤ aneOut.stripHeight := by simpa using guardOk_sd hOutGe1B
  obtain ⟨_, hFullDimsOk, hv4⟩ := ex_bind_sd hv3; clear hv3
  have hFullDimsOk := guardOk_sd hFullDimsOk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hFullDimsOk
  have hFullGt1 : 1 < desc.outDims.h := hFullDimsOk.1
  obtain ⟨_, hSCountEqB, hv5⟩ := ex_bind_sd hv4; clear hv4
  have hSCountEq : aneOut.stripCount = ceilDiv desc.outDims.h aneOut.stripHeight :=
    beq_iff_eq.mp (guardOk_sd hSCountEqB)
  obtain ⟨text, hSlice, hv6⟩ := ex_bind_sd hv5; clear hv5
  obtain ⟨tasks, hDecode, hv7⟩ := ex_bind_sd hv6; clear hv6
  obtain ⟨_, hTGe, hv8⟩ := ex_bind_sd hv7; clear hv7; have hTGe : 1 ≤ tasks.size := by simpa using guardOk_sd hTGe
  obtain ⟨_, _, hv9⟩ := ex_bind_sd hv8; clear hv8
  obtain ⟨_, hInSz, hv10⟩ := ex_bind_sd hv9; clear hv9; have hInSz := beq_iff_eq.mp (guardOk_sd hInSz)
  obtain ⟨_, hOutSz, hv11⟩ := ex_bind_sd hv10; clear hv10; have hOutSz := beq_iff_eq.mp (guardOk_sd hOutSz)
  obtain ⟨_, hInNdB, hv12⟩ := ex_bind_sd hv11; clear hv11; have hInNdB := guardOk_sd hInNdB
  obtain ⟨_, hOutNdB, hv13⟩ := ex_bind_sd hv12; clear hv12; have hOutNdB := guardOk_sd hOutNdB
  obtain ⟨out0, hOut0, hv14⟩ := ex_bind_sd hv13; clear hv13; have hOut0 := requireSome_sd hOut0
  obtain ⟨_, _, hv15⟩ := ex_bind_sd hv14; clear hv14
  obtain ⟨inMap, hInMap, hv16⟩ := ex_bind_sd hv15; clear hv15
  obtain ⟨radii, _, hLoop⟩ := ex_bind_sd hv16; clear hv16
  have hOutsEq : info.surfaces.filter (·.direction == .output) = #[out0] := by
    cases h : info.surfaces.filter (·.direction == .output) with
    | mk l => cases l with
      | nil => rw [h] at hOutSz; simp at hOutSz
      | cons a t => cases t with
        | nil => rw [h] at hOut0; simp at hOut0; subst hOut0; rfl
        | cons _ _ => rw [h] at hOutSz; simp at hOutSz
  have ⟨hSpans, hInMapMem⟩ := initStripInputMap_props desc.outDims.h desc.outDims.w hInMap
  have hInNdList : ((info.surfaces.filter (·.direction == .input)).toList.map (·.sect.addr)).Nodup := by
    simpa using of_decide_eq_true hInNdB
  have hSurfToList : (desc.inputSurfaces xs).toList =
      List.ofFn (fun i : Fin desc.inputs.size => surfaceOf desc.inputs[i].dims (xs i)) := by
    apply List.ext_getElem <;> simp [DagAneDesc.inputSurfaces]
  have hInpToList : desc.inputs.toList = List.ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) := by
    apply List.ext_getElem <;> simp
  have hAllSurfSize : ((info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)).all
      (fun p => p.2.size == p.1.span.toNat / 2) = true := by
    rw [Array.all_eq_true]; intro idx hidx
    have hidx1 : idx < (info.surfaces.filter (·.direction == .input)).size := by simp at hidx; omega
    have hidx2 : idx < desc.inputs.size := by omega
    have hMem : ((info.surfaces.filter (·.direction == .input))[idx], desc.inputs[idx]) ∈
        (info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList := by
      have hlenZ : idx < ((info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList).length := by
        rw [List.length_zip, Array.length_toList, Array.length_toList]; omega
      have hGet : ((info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList)[idx]'hlenZ =
          ((info.surfaces.filter (·.direction == .input))[idx], desc.inputs[idx]) := by
        rw [List.getElem_zip]; rfl
      rw [← hGet]; exact List.getElem_mem hlenZ
    have hSp := hSpans _ _ hMem
    simp [DagAneDesc.inputSurfaces, surfaceOf, hSp]
  let st0 : ProgState := {
    inputs := (info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)
    outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
    l2 := #[], scratch := #[]
  }
  rcases hValid with ⟨hI1, hI3, hN1, hIdNd, hInPos, envFinal, hNodesV, hOutNone0, hOutShape⟩
  obtain ⟨vEnvOut, hEvOut, hShapesOut⟩ := evalDagNodes_valid (initDagEnv_shapesMatch desc xs) hNodesV
  obtain ⟨tOut, hLookupOut⟩ := hShapesOut desc.outId desc.outDims hOutShape
  have hEvalEq : desc.evalTensor xs = some tOut := by simp [DagAneDesc.evalTensor, hEvOut, hLookupOut]
  have hEvalGet : desc.eval ⟨hI1, hI3, hN1, hIdNd, hInPos, envFinal, hNodesV, hOutNone0, hOutShape⟩ xs = tOut := by
    unfold DagAneDesc.eval; simp [hEvalEq]
  have hInM0 : StripInputMatch desc.outDims.h desc.outDims.w (initDagEnv desc xs) inMap st0 := by
    intro v s d hm
    obtain ⟨hsMem, hdH, hdW⟩ := hInMapMem v s d hm
    rw [hInpToList] at hsMem
    obtain ⟨i, hd, hid, hSurfMem, hEnvMem⟩ :=
      mem_zip_ofFn_find (info.surfaces.filter (·.direction == .input)).toList
        (fun j => desc.inputs[j]) xs (by rw [Array.length_toList]; exact hInSz) hsMem
    have hPosI := hInPos desc.inputs[i] (List.mem_iff_getElem.mpr ⟨i.val, by simp, rfl⟩)
    have hEnvNd : ((initDagEnv desc xs).map Prod.fst).Nodup := by
      have hmap : (initDagEnv desc xs).map Prod.fst = desc.inputs.toList.map (·.id) := by
        apply List.ext_getElem <;> simp [initDagEnv]
      rw [hmap]; exact hIdNd
    have hReadBuf : st0.readBuf (.inputSurf s.sect.addr s.span.toNat) =
        .ok (surfaceOf desc.inputs[i].dims (xs i)) := by
      have hZip : ((info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)).toList =
          (info.surfaces.filter (·.direction == .input)).toList.zip (desc.inputSurfaces xs).toList := by
        apply List.ext_getElem <;> simp
      have hFind : ∀ {α : Type} (a : Array α) (p : α → Bool), a.find? p = a.toList.find? p := fun a p => by
        cases a; simp
      dsimp only [ProgState.readBuf, st0]
      rw [hFind, hZip, hSurfToList, find_zip_nodup (f := fun s : ValidatedSurface => s.sect.addr) hInNdList hSurfMem]
    rw [← hd, ← hid]
    exact ⟨hPosI.1, hd ▸ hdH, hd ▸ hdW, xs i, lookupDagVal_of_mem_nodup hEnvNd hEnvMem, hReadBuf⟩
  have hOutM0 : OutputRowsMatch out0 desc.outDims tOut (min desc.outDims.h (0 * aneOut.stripHeight)) st0 :=
    ⟨Array.replicate (out0.span.toNat / 2) none, by simp [st0, hOutsEq], fun _ _ _ hr => by simp at hr⟩
  obtain ⟨stFinal, hRunAll, hOutFinal⟩ :=
    validateStripLoop_sound rfl hFullGt1 hOutGe1 hSCountEq hNodesV hEvOut hLookupOut
      aneOut.stripCount 0 tasks.toList st0 (by omega) hInM0 hOutM0 hLoop
  rcases hOutFinal with ⟨y, hyEq, hAllRows⟩
  have hCover : min desc.outDims.h (aneOut.stripCount * aneOut.stripHeight) = desc.outDims.h :=
    Nat.min_eq_left (hSCountEq ▸ ceilDiv_mul_ge hOutGe1)
  rw [hCover] at hAllRows
  refine ⟨y, ?_, fun ch r col => by rw [hEvalGet]; exact hAllRows ch r col r.isLt⟩
  unfold Machine.runProgram
  have hInSurfSz : (desc.inputSurfaces xs).size = (info.surfaces.filter (·.direction == .input)).size := by
    simp [DagAneDesc.inputSurfaces, hInSz]
  simp only [hSlice, hDecode, show ¬(tasks.size < 1) by omega, hInNdB, hOutNdB, hInSurfSz,
    hAllSurfSize, bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, pure, Except.pure]
  change (Machine.runTasksFrom hwx info tasks.size 0 tasks.toList st0 >>=
    fun stF => pure (stF.outputs.map Prod.snd)) = .ok #[y]
  have hRun0 : Machine.runTasksFrom hwx info tasks.size 0 tasks.toList st0 = .ok stFinal := by
    simpa using hRunAll
  rw [hRun0]; simp [hyEq, bind, Except.bind, pure, Except.pure]

/-- Reusable Translation Validator soundness theorem for spatially H-stripped multi-task DAGs. -/
theorem validateStripDagHwx_sound
    (aneIn aneOut : AneProgram) (hwx : ByteArray) (info : HwxInfo)
    {strict : Bool}
    (hVal : validateStripDagHwx aneIn aneOut hwx info strict = .ok ())
    (h : DagAneProgram aneIn) (xs : DagAneInputs aneIn h) :
    ∃ y, Machine.runProgram hwx info (dagAneInputSurfaces aneIn h xs) = .ok #[y] ∧
      ∀ (ch : Fin (dagAneOutDims aneIn h).c) (r : Fin (dagAneOutDims aneIn h).h)
        (col : Fin (dagAneOutDims aneIn h).w),
        elem (dagAneOutDims aneIn h) y ch r col = some (dagAneSem aneIn h xs ch r col) :=
  validateStripDagHwx_sound_desc aneIn aneOut hwx info (dagAneDesc aneIn h) (dagAneDesc_valid aneIn h)
    (Option.some_get h).symm hVal xs

-- ============================================================================
-- 4B. Multi-Output Packed Spatial H-Strip Soundness (`validateMultiStripDagHwx_sound`)
-- ============================================================================

private theorem forIn_list_except_yield_sd {α : Type} {f : α → Except String (ForInStep Unit)}
    (hYield : ∀ x s, f x = .ok s → s = .yield ()) :
    ∀ (l : List α),
      forIn (m := Except String) l () (fun x _ => f x) = .ok () →
      ∀ x ∈ l, f x = .ok (.yield ())
  | [], _, _, hm => nomatch hm
  | a :: rest, h, x, hm => by
    rw [List.forIn_cons] at h
    obtain ⟨step, hFa, hRest⟩ := ex_bind_sd h
    have hY : step = .yield () := hYield a step hFa
    subst hY
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hFa
    · exact forIn_list_except_yield_sd hYield rest hRest x hm'

private theorem memPort_coordOf_disjoint_sd {p : MemPort} {c h w b : Nat}
    (hs : memPortStridesOk p c h w) (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hOut : b < p.base ∨ p.base + p.extent c h w ≤ b) :
    p.coordOf c h w b = none := by
  unfold MemPort.coordOf
  by_cases hlt : b < p.base
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    have hge : p.base + p.extent c h w ≤ b := hOut.resolve_left hlt
    have hAlignGe : 2 * w ≤ alignUp (2 * w) 64 := alignUp64_ge _
    cases hlay : p.layout with
    | chw =>
      rw [memPortStridesOk, hlay] at hs
      rcases hs with ⟨_, _, _, hRowGe, hChanGe⟩
      have hExtGe : (c - 1) * p.chanStride + (h - 1) * p.rowStride + 2 * w ≤ p.extent c h w := by
        unfold MemPort.extent; rw [hlay]
        have hGe := alignUp64_ge (2 * w + (h - 1) * p.rowStride + (c - 1) * p.chanStride)
        let a := (c - 1) * p.chanStride
        let b' := (h - 1) * p.rowStride
        change a + b' + 2 * w ≤ alignUp (2 * w + b' + a) 64
        change 2 * w + b' + a ≤ alignUp (2 * w + b' + a) 64 at hGe
        omega
      have hCondFalse : ¬((b - p.base) / p.chanStride < c ∧
          (b - p.base) % p.chanStride / p.rowStride < h ∧
          (b - p.base) % p.chanStride % p.rowStride % 2 = 0 ∧
          (b - p.base) % p.chanStride % p.rowStride / 2 < w) := by
        intro ⟨hC, hH, _, hX⟩
        have hdmC := Nat.div_add_mod (b - p.base) p.chanStride
        have hdmR := Nat.div_add_mod ((b - p.base) % p.chanStride) p.rowStride
        have h1 : (b - p.base) / p.chanStride * p.chanStride ≤ (c - 1) * p.chanStride :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (b - p.base) % p.chanStride / p.rowStride * p.rowStride ≤ (h - 1) * p.rowStride :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.mul_comm p.chanStride] at hdmC
        rw [Nat.mul_comm p.rowStride] at hdmR
        omega
      simp only [hCondFalse, ↓reduceIte]
    | hcw =>
      rw [memPortStridesOk, hlay] at hs
      rcases hs with ⟨_, _, _, hChanGe, hRowGe⟩
      have hRowPos : 0 < p.rowStride := by
        have h1 : 1 * p.chanStride ≤ c * p.chanStride := Nat.mul_le_mul_right _ hc
        omega
      have hExtGe : h * p.rowStride ≤ p.extent c h w := by
        unfold MemPort.extent; rw [hlay]; exact alignUp64_ge _
      have hCondFalse : ¬((b - p.base) % p.rowStride / p.chanStride < c ∧
          (b - p.base) / p.rowStride < h ∧
          (b - p.base) % p.rowStride % p.chanStride % 2 = 0 ∧
          (b - p.base) % p.rowStride % p.chanStride / 2 < w) := by
        intro ⟨_, hH, _, _⟩
        have hdmR := Nat.div_add_mod (b - p.base) p.rowStride
        have hModLt : (b - p.base) % p.rowStride < p.rowStride := Nat.mod_lt _ hRowPos
        have h1 : ((b - p.base) / p.rowStride + 1) * p.rowStride ≤ h * p.rowStride :=
          Nat.mul_le_mul_right _ hH
        rw [Nat.add_mul, Nat.one_mul] at h1
        rw [Nat.mul_comm p.rowStride] at hdmR
        omega
      simp only [hCondFalse, ↓reduceIte]

private theorem checkL2Pairwise_elim_sd {a : L2Access} :
    ∀ {xs : List L2Access},
      checkL2Pairwise a xs = .ok () →
      ∀ b ∈ xs, (a.isWrite = true ∨ b.isWrite = true) → a.range.disjoint b.range = true
  | [], _, _, hm, _ => nomatch hm
  | b :: rest, h, x, hm, hW => by
    unfold checkL2Pairwise at h
    split at h
    · cases h
    · rename_i hNot
      rcases List.mem_cons.mp hm with rfl | hm'
      · have hW' : (a.isWrite || x.isWrite) = true := by
          rcases hW with ha | hx
          · simp [ha]
          · simp [hx]
        simp only [hW', Bool.true_and, Bool.not_eq_true'] at hNot
        cases hd : a.range.disjoint x.range with
        | true => rfl
        | false => exact absurd hd hNot
      · exact checkL2Pairwise_elim_sd h x hm' hW

private theorem l2Range_disjoint_symm_sd {r1 r2 : L2Range} (h : r1.disjoint r2 = true) :
    r2.disjoint r1 = true := by
  unfold L2Range.disjoint at h ⊢
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  exact h.symm

private theorem decodeSrcMemPort_valid_sd
    {info : HwxInfo} {ws : Array DecodedWrite}
    {cfgAddr : Nat} {cfgName : String}
    {l2BaseAddr l2ChanAddr l2RowAddr fmtAddr loAddr hiAddr dmaRowAddr dmaPlaneAddr : Nat}
    {c h w : Nat} {label : String} {src : MemRegion}
    (hPos : 0 < c ∧ 0 < h ∧ 0 < w)
    (hDec : Machine.decodeSrcMemPort info ws cfgAddr cfgName l2BaseAddr l2ChanAddr l2RowAddr
      fmtAddr loAddr hiAddr dmaRowAddr dmaPlaneAddr c h w label = .ok src) :
    RegionValid src ⟨c, h, w⟩ :=
  ⟨hPos.1, hPos.2.1, hPos.2.2, (decodeSrcMemPort_props hDec).1⟩

private theorem decodeNeViewSrcPort_l2_props_sd
    {info : HwxInfo} {ws : Array DecodedWrite} {c h w : Nat} {src : NeViewSrcPort}
    (hPos : 0 < c ∧ 0 < h ∧ 0 < w)
    (hOk : Machine.decodeNeViewSrcPort info ws 1 c h w = .ok src) :
    (src.isL2 = false → src.target ≠ .l2) ∧
    (src.isL2 = true →
      src.target = .l2 ∧
      RegionValid (src.toMemRegion3D c h w) ⟨c, h, w⟩ ∧
      (src.toMemRegion3D c h w).target = .l2 ∧
      (src.toMemRegion3D c h w).port.base = src.base ∧
      (src.toMemRegion3D c h w).port.extent c h w = src.extent 1 c h w) := by
  unfold Machine.decodeNeViewSrcPort at hOk
  obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
  obtain ⟨mode, _, hOk⟩ := except_bind_ok_dag hOk
  obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
  have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
  cases hModeL2 : (mode == portModeL2) with
  | true =>
    simp only [hModeL2, ↓reduceIte] at hOk
    have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
    have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
    obtain ⟨wBase, _, hOk⟩ := except_bind_ok_dag hOk
    have ⟨hBaseMod, hOk⟩ := ex_ite_bind_err_dag hOk
    obtain ⟨wChs, _, hOk⟩ := except_bind_ok_dag hOk
    obtain ⟨wRow, _, hOk⟩ := except_bind_ok_dag hOk
    have ⟨hChsEq, hOk⟩ := ex_ite_bind_err_dag hOk
    have ⟨hRowEq, hOk⟩ := ex_ite_bind_err_dag hOk
    have ⟨_, hOk⟩ := ex_ite_prop_bind_err_dag hOk
    cases hOk
    refine And.intro (fun h => by cases h) (fun _ => ?_)
    have hBaseMod0 : wBase.toNat % 64 = 0 := by simpa using hBaseMod
    have hChs0 : wChs.toNat = 2 * alignUp w 8 := by simpa using hChsEq
    have hRow0 : wRow.toNat = c * (2 * alignUp w 8) := by simpa using hRowEq
    have hAlGe := alignUp8_ge_dag w
    have hAlDvd := alignUp8_dvd_dag w
    refine ⟨rfl, ⟨hPos.1, hPos.2.1, hPos.2.2, ?_⟩, rfl, rfl, rfl⟩
    dsimp only [NeViewSrcPort.toMemRegion3D, memPortStridesOk]
    simp only [↓reduceIte]
    rw [hChs0, hRow0]
    have h16 : (2 * alignUp w 8) % 16 = 0 := by omega
    refine ⟨hBaseMod0, h16, ?_, by omega, Nat.le_refl _⟩
    rw [Nat.mul_mod, h16]; simp
  | false =>
    simp only [hModeL2, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hModeDma : (mode == portModeDma) with
    | false => simp only [hModeDma, Bool.false_eq_true, ↓reduceIte, unsupported] at hOk; cases hOk
    | true =>
      simp only [hModeDma, ↓reduceIte] at hOk
      obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
      have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
      cases hLo : ws.find? (·.byteAddr == regSrc1BaseLo) with
      | none => simp only [hLo] at hOk; cases hOk
      | some wLo =>
        simp only [hLo] at hOk
        cases hHi : ws.find? (·.byteAddr == regSrc1BaseHi) with
        | none => simp only [hHi] at hOk; cases hOk
        | some wHi =>
          simp only [hHi] at hOk
          cases hSl : wLo.barSlot with
          | none => simp only [hSl] at hOk; cases hOk
          | some slot =>
            simp only [hSl] at hOk
            have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
            have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
            obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
            obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
            obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
            obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
            obtain ⟨bt, _, hOk⟩ := except_bind_ok_dag hOk
            cases bt with
            | surface s =>
              have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
              have ⟨_, hOk⟩ := ex_ite_prop_bind_err_dag hOk
              cases hOk
              exact And.intro (fun _ h => by cases h) (fun h => by cases h)
            | scratch sc =>
              have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
              have ⟨_, hOk⟩ := ex_ite_prop_bind_err_dag hOk
              cases hOk
              exact And.intro (fun _ h => by cases h) (fun h => by cases h)
            | kernel _ => cases hOk
            | configZero => cases hOk

/-- For `pack_out` (`validateDagViewCopy info out0 packTask dims dst taskId`), when
    `dst.target ≠ .outputSurf _ _` and `packDst` matches `outputStripSurfRegionAt`,
    there exists a decoded `src` equivalent to `dst` that is preserved by `packTask`
    (so `dst` itself is preserved via `memRegionEquiv_regionMatches`). -/
private theorem validateDagViewCopy_preserves_src
    {info : HwxInfo} {out0 : ValidatedSurface} {packTask : DecodedTask}
    {dims : TensorDims} {dst packDst : MemRegion} {packStages : List L2Range} {taskId : Nat}
    {fullD : TensorDims} {slotOff y0 : Nat}
    (hPos : 0 < dims.c ∧ 0 < dims.h ∧ 0 < dims.w)
    (hDstV : RegionValid dst dims)
    (hCopy : validateDagViewCopy info out0 packTask dims dst taskId = .ok (packDst, packStages))
    (hDstNotOut : ∀ a sp, dst.target ≠ .outputSurf a sp)
    (hPackEquiv : memRegionEquiv dims packDst (outputStripSurfRegionAt out0 fullD slotOff y0) = true) :
    ∃ src : MemRegion,
      RegionValid src dims ∧
      memRegionEquiv dims src dst = true ∧
      regionDisjointFromWrite packDst dims src dims = true ∧
      (src.target = .l2 →
        ∀ r ∈ packStages,
          r.disjoint { lo := src.port.base, hi := src.port.base + src.port.extent dims.c dims.h dims.w } = true) := by
  have hPackTgt : packDst.target = .outputSurf out0.sect.addr out0.span.toNat := by
    unfold memRegionEquiv at hPackEquiv
    simp only [outputStripSurfRegionAt, Bool.and_eq_true] at hPackEquiv
    exact memTarget_eq_of_beq hPackEquiv.1.1.1.1
  unfold validateDagViewCopy at hCopy
  obtain ⟨_, _, hCopy⟩ := ex_bind_sd hCopy
  by_cases hView : (classifyTask packTask == .neView) = true
  · simp only [hView, ↓reduceIte] at hCopy
    unfold validateDagNeViewCopy at hCopy
    obtain ⟨_, _, hC1⟩ := except_bind_ok_dag hCopy
    obtain ⟨⟨batchN, c, h, w⟩, _, hC2⟩ := except_bind_ok_dag hC1; dsimp only at hC2
    obtain ⟨_, hDimEqB, hC3⟩ := except_bind_ok_dag hC2
    have hDimEq := guardOk_sd hDimEqB; simp only [Bool.and_eq_true, beq_iff_eq] at hDimEq
    rcases hDimEq with ⟨⟨⟨hB1, hcEq⟩, hhEq⟩, hwEq⟩
    subst hB1
    have hDimsMk : dims = ⟨c, h, w⟩ := by cases dims; dsimp only at hcEq hhEq hwEq; simp [hcEq, hhEq, hwEq]
    obtain ⟨th, _, hC4⟩ := except_bind_ok_dag hC3
    obtain ⟨ctrl, _, hC5⟩ := except_bind_ok_dag hC4
    obtain ⟨_, _, hC6⟩ := except_bind_ok_dag hC5
    obtain ⟨_, _, hC7⟩ := except_bind_ok_dag hC6
    obtain ⟨srcPort, hDecSrc, hC8⟩ := except_bind_ok_dag hC7
    obtain ⟨_, hSrcEqB, hC9⟩ := except_bind_ok_dag hC8; have hSrcEq := guardOk_sd hSrcEqB
    obtain ⟨dstPort, _, hC10⟩ := except_bind_ok_dag hC9
    obtain ⟨_, _, hC11⟩ := except_bind_ok_dag hC10
    obtain ⟨_, _, hC12⟩ := except_bind_ok_dag hC11
    obtain ⟨_, _, hC13⟩ := except_bind_ok_dag hC12
    obtain ⟨srcStage?, _, hC14⟩ := except_bind_ok_dag hC13
    obtain ⟨dstStage?, _, hC15⟩ := except_bind_ok_dag hC14
    obtain ⟨_, hIntra, hPure⟩ := except_bind_ok_dag hC15
    cases hPure
    have ⟨hNotL2Props, hL2Props⟩ :=
      decodeNeViewSrcPort_l2_props_sd (by rw [hDimsMk] at hPos; exact hPos) hDecSrc
    cases hL2 : srcPort.isL2 with
    | false =>
      have hSrcTgtNotL2 : srcPort.target ≠ .l2 := hNotL2Props hL2
      have hDstNotL2 : dst.target ≠ .l2 := by
        unfold memRegionEquiv at hSrcEq; simp only [Bool.and_eq_true] at hSrcEq
        have hEqT := memTarget_eq_of_beq hSrcEq.1.1.1.1
        rw [← hEqT]; unfold NeViewSrcPort.toMemRegion3D; simp only [hL2]; exact hSrcTgtNotL2
      have hDisj : regionDisjointFromWrite (dstPort.toMemRegion3D c h w) dims dst dims = true := by
        unfold regionDisjointFromWrite targetsAlias
        rw [hPackTgt]
        cases hdt : dst.target with
        | outputSurf a sp => exact absurd hdt (hDstNotOut a sp)
        | inputSurf _ _ => rfl
        | l2 => exact absurd hdt hDstNotL2
        | scratch => rfl
      have hDstEquivSelf : memRegionEquiv dims dst dst = true := by
        unfold memRegionEquiv; cases dst.target <;> cases dst.port.layout <;>
          simp [BEq.beq, instBEqMemTarget.beq, instBEqMemLayout.beq]
      exact ⟨dst, hDstV, hDstEquivSelf, hDisj, fun h => absurd h hDstNotL2⟩
    | true =>
      obtain ⟨hSrcPortTgtL2, hSrcV3, hSrcTgtL2, hSrcBaseEq, hSrcExtEq⟩ := hL2Props hL2
      have hDisj : regionDisjointFromWrite (dstPort.toMemRegion3D c h w) dims (srcPort.toMemRegion3D c h w) dims = true := by
        unfold regionDisjointFromWrite targetsAlias
        rw [hPackTgt, hSrcTgtL2]; rfl
      refine ⟨srcPort.toMemRegion3D c h w, hDimsMk ▸ hSrcV3, hSrcEq, hDisj, fun _ r hrMem => ?_⟩
      unfold neViewL2Accesses at hIntra
      simp only [hSrcPortTgtL2, List.cons_append] at hIntra
      unfold checkIntraTaskL2 at hIntra
      obtain ⟨_, hPair, _⟩ := ex_bind_sd hIntra
      have hrInRest : { range := r, isWrite := true : L2Access } ∈
          ((srcStage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
            match dstPort.target with
            | .l2 => [{ range := { lo := dstPort.base, hi := dstPort.base + dstPort.extent 1 c h w }, isWrite := true }]
            | _ => []) ++
          (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList := by
        rcases List.mem_append.mp hrMem with hmS | hmD
        · cases srcStage? with
          | none => cases hmS
          | some rs => simp only [Option.toList_some, List.mem_singleton] at hmS; subst hmS; simp
        · cases dstStage? with
          | none => cases hmD
          | some rd => simp only [Option.toList_some, List.mem_singleton] at hmD; subst hmD; simp
      have hDisjR := checkL2Pairwise_elim_sd hPair { range := r, isWrite := true } hrInRest (Or.inr rfl)
      rw [hDimsMk, hSrcBaseEq, hSrcExtEq]
      exact l2Range_disjoint_symm_sd hDisjR
  · simp only [hView, Bool.false_eq_true, ↓reduceIte] at hCopy
    obtain ⟨_, _, hCopy⟩ := ex_bind_sd hCopy
    obtain ⟨_, _, hCopy⟩ := ex_bind_sd hCopy
    obtain ⟨_, _, hCopy⟩ := ex_bind_sd hCopy
    obtain ⟨_, _, hCopy⟩ := ex_bind_sd hCopy
    obtain ⟨_, _, hCopy⟩ := ex_bind_sd hCopy
    obtain ⟨_, _, hCopy⟩ := ex_bind_sd hCopy
    obtain ⟨_, _, hCopy⟩ := ex_bind_sd hCopy
    obtain ⟨_, _, hCopy⟩ := ex_bind_sd hCopy
    obtain ⟨_, _, hCopy⟩ := ex_bind_sd hCopy
    obtain ⟨_, _, hCopy⟩ := ex_bind_sd hCopy
    obtain ⟨_, _, hCopy⟩ := ex_bind_sd hCopy
    obtain ⟨_, _, hCopy⟩ := ex_bind_sd hCopy
    obtain ⟨_, _, hCopy⟩ := ex_bind_sd hCopy
    obtain ⟨_, _, hCopy⟩ := ex_bind_sd hCopy
    obtain ⟨_, _, hCopy⟩ := ex_bind_sd hCopy
    obtain ⟨_, _, hCopy⟩ := ex_bind_sd hCopy
    obtain ⟨_, _, hCopy⟩ := ex_bind_sd hCopy
    obtain ⟨_, _, hCopy⟩ := ex_bind_sd hCopy
    obtain ⟨_, _, hOne⟩ := ex_bind_sd hCopy
    unfold validateDagOneSrc at hOne
    obtain ⟨_, _, hOne⟩ := ex_bind_sd hOne
    obtain ⟨⟨c, h, w⟩, _, hOne⟩ := ex_bind_sd hOne; dsimp only at hOne
    obtain ⟨_, hDimEqB, hOne⟩ := ex_bind_sd hOne
    have hDimEq := guardOk_sd hDimEqB; simp only [Bool.and_eq_true, beq_iff_eq] at hDimEq
    rcases hDimEq with ⟨⟨hcEq, hhEq⟩, hwEq⟩
    have hDimsMk : dims = ⟨c, h, w⟩ := by cases dims; dsimp only at hcEq hhEq hwEq; simp [hcEq, hhEq, hwEq]
    obtain ⟨th, _, hOne⟩ := ex_bind_sd hOne
    obtain ⟨_, _, hOne⟩ := ex_bind_sd hOne
    obtain ⟨src, hDecSrc, hOne⟩ := ex_bind_sd hOne
    obtain ⟨_, hSrcEqB, hOne⟩ := ex_bind_sd hOne; have hSrcEq := guardOk_sd hSrcEqB
    obtain ⟨dst1, _, hOne⟩ := ex_bind_sd hOne
    obtain ⟨_, _, hOne⟩ := ex_bind_sd hOne
    obtain ⟨_, _, hOne⟩ := ex_bind_sd hOne
    obtain ⟨srcStage?, _, hOne⟩ := ex_bind_sd hOne
    obtain ⟨dstStage?, _, hOne⟩ := ex_bind_sd hOne
    obtain ⟨_, hIntra, hPure⟩ := ex_bind_sd hOne
    cases hPure
    have hSrcTgt : src.target = dst.target := by
      unfold memRegionEquiv at hSrcEq
      simp only [Bool.and_eq_true] at hSrcEq
      exact memTarget_eq_of_beq hSrcEq.1.1.1.1
    have hDisj : regionDisjointFromWrite packDst dims src dims = true := by
      unfold regionDisjointFromWrite targetsAlias
      rw [hPackTgt, hSrcTgt]
      cases hdt : dst.target with
      | outputSurf a sp => exact absurd hdt (hDstNotOut a sp)
      | inputSurf _ _ => rfl
      | l2 => rfl
      | scratch => rfl
    have hSrcV : RegionValid src dims := by
      rw [hDimsMk]
      exact decodeSrcMemPort_valid_sd (by rw [hDimsMk] at hPos; exact hPos) hDecSrc
    refine ⟨src, hSrcV, hSrcEq, hDisj, fun hSrcL2 r hrMem => ?_⟩
    unfold oneSrcL2Accesses l2AccessOfRegion at hIntra
    rw [hSrcL2] at hIntra
    dsimp only [Option.toList, List.cons_append] at hIntra
    unfold checkIntraTaskL2 at hIntra
    obtain ⟨_, hPair, _⟩ := ex_bind_sd hIntra
    have hrInRest : { range := r, isWrite := true : L2Access } ∈
        (srcStage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
        (l2AccessOfRegion packDst c h w true).toList ++
        (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList := by
      rcases List.mem_append.mp hrMem with hmS | hmD
      · cases srcStage? with
        | none => cases hmS
        | some rs =>
          simp only [Option.toList_some, List.mem_singleton] at hmS; subst hmS; simp
      · cases dstStage? with
        | none => cases hmD
        | some rd =>
          simp only [Option.toList_some, List.mem_singleton] at hmD; subst hmD; simp
    have hDisjR := checkL2Pairwise_elim_sd hPair { range := r, isWrite := true } hrInRest (Or.inr rfl)
    rw [hDimsMk]
    exact l2Range_disjoint_symm_sd hDisjR

private theorem alignUp64_add_mul64_sd (a b : Nat) (ha : a % 64 = 0) :
    alignUp (a + b) 64 = a + alignUp b 64 := by
  unfold alignUp
  simp only [show ((64 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  have hMod : (a + b) % 64 = b % 64 := by rw [Nat.add_mod, ha, Nat.zero_add, Nat.mod_mod]
  rw [hMod]
  split <;> omega

/-- Extent and base properties of any region `memRegionEquiv` to `outputStripSurfRegionAt`. -/
private theorem outputStripAt_extent_bound
    {out0 : ValidatedSurface} {d : TensorDims} {dst : MemRegion} {slotOff y0 y1 : Nat}
    (hcPos : 0 < d.c) (hy01 : y0 < y1) (hy1 : y1 ≤ d.h)
    (hEquiv : memRegionEquiv { d with h := y1 - y0 } dst (outputStripSurfRegionAt out0 d slotOff y0) = true) :
    dst.port.base = slotOff + y0 * surfRow d ∧
    dst.port.layout = .chw ∧
    (1 < y1 - y0 → dst.port.rowStride = surfRow d) ∧
    (1 < d.c → dst.port.chanStride = surfPlane d) ∧
    dst.port.base + dst.port.extent d.c (y1 - y0) d.w ≤ slotOff + surfSpan d := by
  unfold memRegionEquiv at hEquiv
  simp only [outputStripSurfRegionAt, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hEquiv
  rcases hEquiv with ⟨⟨⟨⟨_, hLayB⟩, hBase⟩, hRow⟩, hChan⟩
  have hLay : dst.port.layout = .chw := memLayout_eq_of_beq hLayB
  have hRowGt1 : 1 < y1 - y0 → dst.port.rowStride = surfRow d := fun hgt =>
    hRow.resolve_left (by omega)
  have hChanGt1 : 1 < d.c → dst.port.chanStride = surfPlane d := fun hgt =>
    hChan.resolve_left (by omega)
  have hPlaneGe : surfPlane d = d.h * surfRow d := rfl
  have hSpanEq : surfSpan d = d.c * surfPlane d := rfl
  have hRowTerm : (y1 - y0 - 1) * dst.port.rowStride + surfRow d = (y1 - y0) * surfRow d := by
    by_cases h1 : y1 - y0 = 1
    · rw [h1]; simp
    · rw [hRowGt1 (by omega)]
      have hMul : (y1 - y0 - 1 + 1) * surfRow d = (y1 - y0 - 1) * surfRow d + surfRow d := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [← hMul, Nat.sub_add_cancel (by omega)]
  have hr64 : surfRow d % 64 = 0 := alignUp64_dvd _
  have hRowDvd : ((y1 - y0 - 1) * dst.port.rowStride) % 64 = 0 := by
    by_cases h1 : y1 - y0 = 1
    · rw [h1]; simp
    · rw [hRowGt1 (by omega), Nat.mul_mod, hr64]; simp
  have hChanDvd : ((d.c - 1) * dst.port.chanStride) % 64 = 0 := by
    by_cases hc1 : d.c = 1
    · rw [hc1]; simp
    · rw [hChanGt1 (by omega), Nat.mul_mod]
      have hp64 : surfPlane d % 64 = 0 := by unfold surfPlane; rw [Nat.mul_mod, hr64]; simp
      rw [hp64]; simp
  have hExtEq : dst.port.extent d.c (y1 - y0) d.w =
      (d.c - 1) * dst.port.chanStride + (y1 - y0 - 1) * dst.port.rowStride + surfRow d := by
    unfold MemPort.extent
    rw [hLay]
    have hComm : 2 * d.w + (y1 - y0 - 1) * dst.port.rowStride + (d.c - 1) * dst.port.chanStride =
        ((d.c - 1) * dst.port.chanStride + (y1 - y0 - 1) * dst.port.rowStride) + 2 * d.w := by omega
    rw [hComm, alignUp64_add_mul64_sd _ _ (by omega)]
    rfl
  have hExtLe : y0 * surfRow d + dst.port.extent d.c (y1 - y0) d.w ≤ surfSpan d := by
    rw [hExtEq, Nat.add_assoc ((d.c - 1) * dst.port.chanStride), hRowTerm]
    have hySum : y0 * surfRow d + (y1 - y0) * surfRow d = y1 * surfRow d := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
    have hyLePlane : y1 * surfRow d ≤ surfPlane d := by
      rw [hPlaneGe]; exact Nat.mul_le_mul_right _ hy1
    by_cases hc1 : d.c = 1
    · rw [hc1, hSpanEq, hc1]; simp; omega
    · rw [hChanGt1 (by omega), hSpanEq]
      have hDc : d.c * surfPlane d = (d.c - 1) * surfPlane d + surfPlane d := by
        have h1 : (d.c - 1 + 1) * surfPlane d = (d.c - 1) * surfPlane d + surfPlane d := by
          rw [Nat.add_mul, Nat.one_mul]
        rwa [Nat.sub_add_cancel hcPos] at h1
      omega
  refine ⟨hBase, hLay, hRowGt1, hChanGt1, by rw [hBase]; omega⟩

/-- Writing a packed H-strip `[y0, y1)` into slot `slotOff` via any `dst` equivalent to
    `outputStripSurfRegionAt out0 d slotOff y0` leaves EVERY byte outside `[slotOff, slotOff + surfSpan d)`
    untouched. -/
private theorem outputStripAt_outside_slot
    {out0 : ValidatedSurface} {d : TensorDims} {dst : MemRegion} {slotOff y0 y1 b : Nat}
    (hy01 : y0 < y1) (hy1 : y1 ≤ d.h)
    (hDstV : RegionValid dst { d with h := y1 - y0 })
    (hEquiv : memRegionEquiv { d with h := y1 - y0 } dst (outputStripSurfRegionAt out0 d slotOff y0) = true)
    (hOut : b < slotOff ∨ slotOff + surfSpan d ≤ b) :
    dst.port.coordOf d.c (y1 - y0) d.w b = none ∧
    dst.port.inWrittenRow d.c (y1 - y0) d.w (dst.port.extent d.c (y1 - y0) d.w) b = false := by
  dsimp only [RegionValid] at hDstV
  have ⟨hBase, _, _, _, hHi⟩ := outputStripAt_extent_bound hDstV.1 hy01 hy1 hEquiv
  have hDisj : b < dst.port.base ∨ dst.port.base + dst.port.extent d.c (y1 - y0) d.w ≤ b := by
    rcases hOut with h | h
    · left; omega
    · right; omega
  exact ⟨memPort_coordOf_disjoint_sd hDstV.2.2.2 hDstV.1 (by omega) hDstV.2.2.1 hDisj,
    memPort_inWrittenRow_false_of_disjoint dst.port d.c (y1 - y0) d.w _ b hDisj⟩

/-- Writing a packed H-strip `[y0, y1)` into slot `slotOff` via any `dst` equivalent to
    `outputStripSurfRegionAt out0 d slotOff y0` preserves EVERY row `r < y0 ∨ y1 ≤ r`
    of that same output slot across ALL channels. -/
private theorem outputStripAt_outside_row
    {out0 : ValidatedSurface} {d : TensorDims} {dst : MemRegion} {slotOff y0 y1 ch r col : Nat}
    (hy01 : y0 < y1) (hy1 : y1 ≤ d.h)
    (hDstV : RegionValid dst { d with h := y1 - y0 })
    (hEquiv : memRegionEquiv { d with h := y1 - y0 } dst (outputStripSurfRegionAt out0 d slotOff y0) = true)
    (hch : ch < d.c) (hr : r < d.h) (hcol : col < d.w)
    (hOther : r < y0 ∨ y1 ≤ r) :
    let b := slotOff + surfOffset d ch r col
    dst.port.coordOf d.c (y1 - y0) d.w b = none ∧
    dst.port.inWrittenRow d.c (y1 - y0) d.w (dst.port.extent d.c (y1 - y0) d.w) b = false := by
  intro b
  dsimp only [RegionValid] at hDstV
  have ⟨hBase, hLay, hRowGt1, hChanGt1, hHi⟩ := outputStripAt_extent_bound hDstV.1 hy01 hy1 hEquiv
  have hrowGe : 2 * d.w ≤ surfRow d := alignUp64_ge _
  have hcolLt : 2 * col < surfRow d := by omega
  by_cases hltBase : b < dst.port.base
  · constructor
    · unfold MemPort.coordOf; simp [hltBase]
    · unfold MemPort.inWrittenRow; rw [hLay]; simp [hltBase]
  · have hgeBase : dst.port.base ≤ b := by omega
    by_cases hc1 : d.c = 1
    · have hch0 : ch = 0 := by omega
      subst hch0
      have hbEq : b = slotOff + r * surfRow d + 2 * col := by
        simp only [b, surfOffset, Nat.zero_mul, Nat.zero_add]; omega
      rcases hOther with hrLt | hrGe
      · exfalso
        have h1 : r * surfRow d + 2 * col < (r + 1) * surfRow d := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (r + 1) * surfRow d ≤ y0 * surfRow d := Nat.mul_le_mul_right _ hrLt
        omega
      · have hr64 : surfRow d % 64 = 0 := alignUp64_dvd _
        have hRowDvd : ((y1 - y0 - 1) * dst.port.rowStride) % 64 = 0 := by
          by_cases h1 : y1 - y0 = 1
          · rw [h1]; simp
          · rw [hRowGt1 (by omega), Nat.mul_mod, hr64]; simp
        have hRowTerm : (y1 - y0 - 1) * dst.port.rowStride + surfRow d = (y1 - y0) * surfRow d := by
          by_cases h1 : y1 - y0 = 1
          · rw [h1]; simp
          · rw [hRowGt1 (by omega)]
            have hM : (y1 - y0 - 1 + 1) * surfRow d = (y1 - y0 - 1) * surfRow d + surfRow d := by
              rw [Nat.add_mul, Nat.one_mul]
            rw [← hM, Nat.sub_add_cancel (by omega)]
        have hExt : dst.port.extent d.c (y1 - y0) d.w = (y1 - y0) * surfRow d := by
          unfold MemPort.extent; rw [hLay, hc1]
          have hComm : 2 * d.w + (y1 - y0 - 1) * dst.port.rowStride + (1 - 1) * dst.port.chanStride =
              (y1 - y0 - 1) * dst.port.rowStride + 2 * d.w := by simp; omega
          rw [hComm, alignUp64_add_mul64_sd _ _ hRowDvd]
          exact hRowTerm
        have hSum : y0 * surfRow d + (y1 - y0) * surfRow d = y1 * surfRow d := by
          rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
        have hLeR : y1 * surfRow d ≤ r * surfRow d := Nat.mul_le_mul_right _ hrGe
        have hDisj : dst.port.base + dst.port.extent d.c (y1 - y0) d.w ≤ b := by omega
        exact ⟨memPort_coordOf_disjoint_sd hDstV.2.2.2 hDstV.1 (by omega) hDstV.2.2.1 (Or.inr hDisj),
          memPort_inWrittenRow_false_of_disjoint dst.port d.c (y1 - y0) d.w _ b (Or.inr hDisj)⟩
    · have hChEq : dst.port.chanStride = surfPlane d := hChanGt1 (by omega)
      have hRemGe : (y1 - y0) * surfRow d ≤ (b - dst.port.base) % dst.port.chanStride := by
        rw [hChEq, hBase]
        have hbEq : b = slotOff + ch * (d.h * surfRow d) + r * surfRow d + 2 * col := by
          simp only [b, surfOffset, surfPlane]; omega
        have hPlaneEq : surfPlane d = d.h * surfRow d := rfl
        rw [hPlaneEq]
        rcases hOther with hrLt | hrGe
        · have hchPos : 0 < ch := Nat.pos_of_ne_zero fun hc0 => by
            rw [hbEq, hc0, Nat.zero_mul, Nat.add_zero] at hgeBase
            have h1 : r * surfRow d + 2 * col < (r + 1) * surfRow d := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            have h2 : (r + 1) * surfRow d ≤ y0 * surfRow d := Nat.mul_le_mul_right _ hrLt
            omega
          have hchMul : ch * (d.h * surfRow d) = (ch - 1) * (d.h * surfRow d) + d.h * surfRow d := by
            have h1 : (ch - 1 + 1) * (d.h * surfRow d) = (ch - 1) * (d.h * surfRow d) + d.h * surfRow d := by
              rw [Nat.add_mul, Nat.one_mul]
            rwa [Nat.sub_add_cancel hchPos] at h1
          have hRowMul : d.h * surfRow d + r * surfRow d - y0 * surfRow d = (d.h + r - y0) * surfRow d := by
            rw [← Nat.add_mul, ← Nat.sub_mul]
          have hy0Le : y0 * surfRow d ≤ d.h * surfRow d := Nat.mul_le_mul_right _ (by omega)
          have hDiff : b - (slotOff + y0 * surfRow d) =
              (ch - 1) * (d.h * surfRow d) + ((d.h + r - y0) * surfRow d + 2 * col) := by
            rw [hbEq, hchMul]
            let a := (ch - 1) * (d.h * surfRow d)
            have h1 : slotOff + (a + d.h * surfRow d) + r * surfRow d + 2 * col - (slotOff + y0 * surfRow d) =
                a + (d.h * surfRow d + r * surfRow d - y0 * surfRow d) + 2 * col := by omega
            rw [h1, hRowMul]; omega
          have hRemLt : (d.h + r - y0) * surfRow d + 2 * col < d.h * surfRow d := by
            have h1 : (d.h + r - y0) * surfRow d + 2 * col < (d.h + r - y0 + 1) * surfRow d := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            have h2 : (d.h + r - y0 + 1) * surfRow d ≤ d.h * surfRow d := Nat.mul_le_mul_right _ (by omega)
            exact Nat.lt_of_lt_of_le h1 h2
          have ⟨_, hmC⟩ := div_mod_linear (a := ch - 1) hRemLt
          rw [hDiff, hmC]
          have hGeM : (y1 - y0) * surfRow d ≤ (d.h + r - y0) * surfRow d := Nat.mul_le_mul_right _ (by omega)
          omega
        · have hRowSub : r * surfRow d - y0 * surfRow d = (r - y0) * surfRow d := by rw [← Nat.sub_mul]
          have hy0Le : y0 * surfRow d ≤ r * surfRow d := Nat.mul_le_mul_right _ (by omega)
          have hDiff : b - (slotOff + y0 * surfRow d) =
              ch * (d.h * surfRow d) + ((r - y0) * surfRow d + 2 * col) := by
            rw [hbEq]
            let a := ch * (d.h * surfRow d)
            have h1 : slotOff + a + r * surfRow d + 2 * col - (slotOff + y0 * surfRow d) =
                a + (r * surfRow d - y0 * surfRow d) + 2 * col := by omega
            rw [h1, hRowSub]; omega
          have hRemLt : (r - y0) * surfRow d + 2 * col < d.h * surfRow d := by
            have h1 : (r - y0) * surfRow d + 2 * col < (r - y0 + 1) * surfRow d := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            have h2 : (r - y0 + 1) * surfRow d ≤ d.h * surfRow d := Nat.mul_le_mul_right _ (by omega)
            exact Nat.lt_of_lt_of_le h1 h2
          have ⟨_, hmC⟩ := div_mod_linear (a := ch) hRemLt
          rw [hDiff, hmC]
          have hGeM : (y1 - y0) * surfRow d ≤ (r - y0) * surfRow d := Nat.mul_le_mul_right _ (by omega)
          omega
      let rem := (b - dst.port.base) % dst.port.chanStride
      have hRemGe' : (y1 - y0) * surfRow d ≤ rem := hRemGe
      have hNotBoth : ¬(rem / dst.port.rowStride < y1 - y0 ∧ rem % dst.port.rowStride < alignUp (2 * d.w) 64) := by
        intro ⟨hy, hxb⟩
        by_cases h1 : y1 - y0 = 1
        · have hy0 : rem / dst.port.rowStride = 0 := Nat.lt_one_iff.mp (h1 ▸ hy)
          have hdm := Nat.div_add_mod rem dst.port.rowStride
          rw [hy0, Nat.mul_zero, Nat.zero_add] at hdm
          rw [hdm] at hxb
          rw [h1, Nat.one_mul] at hRemGe'
          change alignUp (2 * d.w) 64 ≤ rem at hRemGe'
          omega
        · have hrEq : dst.port.rowStride = surfRow d := hRowGt1 (by omega)
          rw [hrEq] at hy
          have hRowPos : 0 < surfRow d := by have := hDstV.2.2.1; omega
          have hDivGe : y1 - y0 ≤ rem / surfRow d :=
            (Nat.le_div_iff_mul_le hRowPos).mpr hRemGe'
          omega
      constructor
      · unfold MemPort.coordOf
        simp only [hltBase, ↓reduceIte, hLay]
        have hCondFalse : ¬((b - dst.port.base) / dst.port.chanStride < d.c ∧
            rem / dst.port.rowStride < y1 - y0 ∧
            rem % dst.port.rowStride % 2 = 0 ∧
            rem % dst.port.rowStride / 2 < d.w) := by
          intro ⟨_, hy, _, hx⟩
          exact hNotBoth ⟨hy, by change rem % dst.port.rowStride < surfRow d; omega⟩
        change (if (b - dst.port.base) / dst.port.chanStride < d.c ∧
            rem / dst.port.rowStride < y1 - y0 ∧
            rem % dst.port.rowStride % 2 = 0 ∧
            rem % dst.port.rowStride / 2 < d.w
          then some _ else none) = none
        simp only [hCondFalse, ↓reduceIte]
      · unfold MemPort.inWrittenRow
        rw [hLay]; dsimp only
        split
        · rfl
        · change (decide ((b - dst.port.base) / dst.port.chanStride < d.c) &&
            decide (rem / dst.port.rowStride < y1 - y0) &&
            decide (rem % dst.port.rowStride < alignUp (2 * d.w) 64)) = false
          by_cases hy : rem / dst.port.rowStride < y1 - y0
          · have hxb : ¬(rem % dst.port.rowStride < alignUp (2 * d.w) 64) := fun h => hNotBoth ⟨hy, h⟩
            simp [hxb]
          · simp [hy]

private theorem evalDagNodes_preserves_lookup_sd :
    ∀ {sE sEO : List (ValueId × TensorDims)} {vE vEO : DagEnv} {nds : List DagAneNode},
      DagNodesValid sE nds sEO →
      (∀ k, (lookupDagVal vE k).isSome = (lookupShape sE k).isSome) →
      evalDagNodes vE nds = some vEO →
      ∀ k val, lookupDagVal vE k = some val → lookupDagVal vEO k = some val
  | _, _, vE, vEO, [], _, _, hEv, k, val, hl => by cases hEv; exact hl
  | sE, _, vE, vEO, nd :: rest, ⟨hnd, hrest⟩, hD, hEv, k, val, hl => by
    unfold evalDagNodes at hEv
    cases h1 : evalDagNode vE nd with
    | none => simp [h1] at hEv
    | some vE' =>
      simp only [h1] at hEv
      have hFreshNd : lookupShape sE nd.outId = none := hnd.fresh
      have hFreshV := lookupDagVal_none_of_shape_none_sd hD hFreshNd
      have hvE'Cons : ∃ val', vE' = (nd.outId, val') :: vE := evalDagNode_eq_cons h1
      obtain ⟨val', rfl⟩ := hvE'Cons
      have hD' : ∀ k', (lookupDagVal ((nd.outId, val') :: vE) k').isSome =
          (lookupShape ((nd.outId, nd.outDims) :: sE) k').isSome := fun k' => by
        unfold lookupDagVal lookupShape; by_cases hk : nd.outId == k' <;> simp [hk, hD k']
      have hNe : nd.outId ≠ k := fun hEq => by subst hEq; rw [hFreshV] at hl; cases hl
      have hl' : lookupDagVal ((nd.outId, val') :: vE) k = some val := by
        unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hNe, hl]
      exact evalDagNodes_preserves_lookup_sd hrest hD' hEv k val hl'

/-- Multi-output H-strip invariant: every logical output `oi` already matches on all rows `< y0`,
    and every logical output whose producer node has ALREADY run in the current strip
    (`(lookupDagVal vEnvCur outputs[oi].id).isSome = true`) ALSO matches on `[y0, y1)`. -/
private def MultiOutputBandMatch (out0 : ValidatedSurface) (outputs : Array DagAneOutput)
    (vEnvFull vEnvCur : DagEnv) (y0 y1 : Nat) (st : ProgState) : Prop :=
  ∃ y, st.outputs = #[(out0, y)] ∧
    ∀ (oi : Fin outputs.size) (t : Tensor UInt16 outputs[oi].dims),
      lookupDagVal vEnvFull outputs[oi].id = some ⟨outputs[oi].dims, t⟩ →
      ∀ (ch : Fin outputs[oi].dims.c) (r : Fin outputs[oi].dims.h) (col : Fin outputs[oi].dims.w),
        (r.val < y0 ∨ ((lookupDagVal vEnvCur outputs[oi].id).isSome = true ∧ r.val < y1)) →
        elemAt outputs[oi].dims (packedOutOffset outputs oi.val) y ch r col = some (t ch r col)

private theorem array_findIdx?_loop_none_sd {α : Type} (p : α → Bool) (a : Array α) :
    ∀ (k : Nat), Array.findIdx?.loop p a k = none →
      ∀ (i : Nat) (hi : i < a.size), k ≤ i → p a[i] = false := by
  intro k hNone i hi hki
  induction hRem : a.size - k generalizing k with
  | zero => omega
  | succ r ih =>
    have hkLt : k < a.size := by omega
    unfold Array.findIdx?.loop at hNone
    simp only [hkLt, ↓reduceDIte] at hNone
    cases hpk : p a[k] with
    | true => simp [hpk] at hNone
    | false =>
      simp only [hpk, Bool.false_eq_true, ↓reduceIte] at hNone
      by_cases hEq : i = k
      · subst hEq; exact hpk
      · exact ih (k + 1) hNone (by omega) (by omega)

private theorem array_findIdx?_loop_some_sd {α : Type} (p : α → Bool) (a : Array α) :
    ∀ (k idx : Nat), Array.findIdx?.loop p a k = some idx →
      ∃ (h : idx < a.size), p a[idx] = true := by
  intro k idx hSome
  induction hRem : a.size - k generalizing k with
  | zero =>
    unfold Array.findIdx?.loop at hSome
    have hnot : ¬(k < a.size) := by omega
    simp [hnot] at hSome
  | succ r ih =>
    have hkLt : k < a.size := by omega
    unfold Array.findIdx?.loop at hSome
    simp only [hkLt, ↓reduceDIte] at hSome
    cases hpk : p a[k] with
    | true =>
      simp only [hpk, ↓reduceIte, Option.some.injEq] at hSome
      subst hSome; exact ⟨hkLt, hpk⟩
    | false =>
      simp only [hpk, Bool.false_eq_true, ↓reduceIte] at hSome
      exact ih (k + 1) hSome (by omega)

private theorem list_nodup_getElem_inj {α : Type} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      l[i] = l[j] → i = j
  | [], _, _, _, hi, _, _ => nomatch hi
  | a :: rest, hNd, 0, 0, _, _, _ => rfl
  | a :: rest, hNd, 0, j + 1, _, hj, hEq => by
    exfalso
    rw [List.nodup_cons] at hNd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
    exact hNd.1 (hEq ▸ List.getElem_mem (by simp at hj; omega))
  | a :: rest, hNd, i + 1, 0, hi, _, hEq => by
    exfalso
    rw [List.nodup_cons] at hNd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
    exact hNd.1 (hEq.symm ▸ List.getElem_mem (by simp at hi; omega))
  | a :: rest, hNd, i + 1, j + 1, hi, hj, hEq => by
    rw [List.nodup_cons] at hNd
    exact congrArg (· + 1) (list_nodup_getElem_inj hNd.2 (by simp at hi; omega) (by simp at hj; omega) hEq)

/-- Updating `MultiOutputBandMatch` after a task writes `outT` for output slot `oi` on `[y0, y1)`
    through any region `wDst` `memRegionEquiv` to `outputStripSurfRegionAt out0 outSpec.dims slotOff y0`. -/
private theorem multiOutputBandMatch_after_write
    {out0 : ValidatedSurface} {outputs : Array DagAneOutput}
    {vEnvFull vEnvCur : DagEnv} {y0 y1 hFull oi : Nat}
    {outSpec : DagAneOutput} {outId : ValueId} {outDims : TensorDims}
    {outT : Tensor UInt16 outDims} {wDst : MemRegion} {stPrev stNext : ProgState}
    (hOutNd : (outputs.toList.map (·.id)).Nodup)
    (hAllOutsH : ∀ j : Fin outputs.size, outputs[j].dims.h = hFull)
    (hY01 : y0 < y1) (hY1Le : y1 ≤ hFull)
    (hOiLt : oi < outputs.size)
    (hSpecEq : outputs[oi]'hOiLt = outSpec)
    (hIdEq : outSpec.id = outId)
    (hDimsEq : { outDims with h := y1 - y0 } = { outSpec.dims with h := y1 - y0 })
    (hOutFullH : outDims.h = hFull)
    (hSubFull : lookupDagVal vEnvFull outId = some ⟨outDims, outT⟩)
    (hPrevM : MultiOutputBandMatch out0 outputs vEnvFull vEnvCur y0 y1 stPrev)
    (hOutsNext : ∃ y', stNext.outputs = #[(out0, y')])
    (hDstV : RegionValid wDst { outDims with h := y1 - y0 })
    (hDstM : RegionMatches stNext wDst { outDims with h := y1 - y0 }
      (sliceTensor outDims outT y0 y1 (by omega)))
    (hEquiv : memRegionEquiv { outDims with h := y1 - y0 } wDst
      (outputStripSurfRegionAt out0 outSpec.dims (packedOutOffset outputs oi) y0) = true)
    (hOutPres : OutputsPreservedOutside out0 wDst { outDims with h := y1 - y0 } stPrev stNext) :
    MultiOutputBandMatch out0 outputs vEnvFull ((outId, ⟨outDims, outT⟩) :: vEnvCur) y0 y1 stNext := by
  have hFullDimsEq : outDims = outSpec.dims := by
    have hSpecH : outSpec.dims.h = hFull := hSpecEq ▸ hAllOutsH ⟨oi, hOiLt⟩
    cases h1 : outDims with
    | mk c1 h1' w1 =>
      cases h2 : outSpec.dims with
      | mk c2 h2' w2 =>
        rw [h1] at hDimsEq hOutFullH
        rw [h2] at hDimsEq hSpecH
        dsimp only at hDimsEq hOutFullH hSpecH
        have hc : c1 = c2 := congrArg TensorDims.c hDimsEq
        have hw : w1 = w2 := congrArg TensorDims.w hDimsEq
        simp [hc, hw, hOutFullH, hSpecH]
  subst hFullDimsEq
  rcases hPrevM with ⟨y, hy, hCells⟩
  rcases hOutsNext with ⟨y', hy'⟩
  refine ⟨y', hy', fun j tj htjLu ch r col hCond => ?_⟩
  have hEvenB : (packedOutOffset outputs j.val + surfOffset outputs[j].dims ch.val r.val col.val) % 2 = 0 := by
    have h1 := packedOutOffset_dvd_64 outputs j.val
    have h2 := surfOffset_even outputs[j].dims ch.val r.val col.val
    omega
  by_cases hjEq : j.val = oi
  · -- Same output slot `oi`
    let oiFin : Fin outputs.size := ⟨oi, hOiLt⟩
    have hFinEq : j = oiFin := Fin.ext hjEq
    subst hFinEq
    have hDimEq : outputs[oiFin].dims = outSpec.dims := by
      simpa [oiFin] using congrArg DagAneOutput.dims hSpecEq
    have hIdJ : outputs[oiFin].id = outId := by
      simpa [oiFin, hIdEq] using congrArg DagAneOutput.id hSpecEq
    by_cases hrLt0 : r.val < y0
    · -- Row `< y0`: preserved by `outputStripAt_outside_row`
      have ⟨hCoord, hRow⟩ := outputStripAt_outside_row (out0 := out0) (d := outSpec.dims)
        (ch := ch.val) (r := r.val) (col := col.val)
        hY01 (by omega) hDstV hEquiv
        (by rw [← hDimEq]; exact ch.isLt) (by rw [← hDimEq]; exact r.isLt) (by rw [← hDimEq]; exact col.isLt)
        (Or.inl hrLt0)
      have hPres := hOutPres.2.2 y y' hy hy'
        (packedOutOffset outputs oi + surfOffset outputs[oiFin].dims ch.val r.val col.val) hEvenB
      have hBEq : packedOutOffset outputs oi + surfOffset outputs[oiFin].dims ch.val r.val col.val =
          packedOutOffset outputs oi + surfOffset outSpec.dims ch.val r.val col.val := by
        let cv := ch.val; let rv := r.val; let colv := col.val
        change packedOutOffset outputs oi + surfOffset outputs[oiFin].dims cv rv colv =
          packedOutOffset outputs oi + surfOffset outSpec.dims cv rv colv
        rw [hDimEq]
      unfold elemAt
      have hP' : y'.getD ((packedOutOffset outputs oi + surfOffset outputs[oiFin].dims ch.val r.val col.val) / 2) none =
          y.getD ((packedOutOffset outputs oi + surfOffset outputs[oiFin].dims ch.val r.val col.val) / 2) none := by
        rw [hBEq] at hPres ⊢
        exact hPres hCoord hRow
      rw [hP']
      exact hCells oiFin tj htjLu ch r col (Or.inl hrLt0)
    · -- Row `y0 ≤ r < y1`: written by `stNext`!
      have hrLt1 : r.val < y1 := by rcases hCond with h | ⟨_, h⟩ <;> omega
      have hExpM : RegionMatches stNext
          (outputStripSurfRegionAt out0 outSpec.dims (packedOutOffset outputs oi) y0)
          { outSpec.dims with h := y1 - y0 } (sliceTensor outSpec.dims outT y0 y1 (by omega)) :=
        memRegionEquiv_regionMatches (memRegionEquiv_symm hEquiv) hDstM
      rcases hExpM with ⟨bufOut, hReadOut, hElemsOut⟩
      simp only [outputStripSurfRegionAt, ProgState.readBuf, hy', beq_self_eq_true,
        Array.find?_singleton, ↓reduceIte, Except.ok.injEq] at hReadOut
      subst hReadOut
      have hE := hElemsOut ⟨ch.val, by rw [← hDimEq]; exact ch.isLt⟩
        ⟨r.val - y0, by dsimp only; omega⟩ ⟨col.val, by rw [← hDimEq]; exact col.isLt⟩
      have hOffEq : (outputStripSurfRegionAt out0 outSpec.dims (packedOutOffset outputs oi) y0).port.offset
          ch.val (r.val - y0) col.val =
          packedOutOffset outputs oi + surfOffset outputs[oiFin].dims ch.val r.val col.val := by
        simp only [outputStripSurfRegionAt, MemPort.offset, surfOffset, hDimEq]
        have hRowMul : y0 * surfRow outSpec.dims + (r.val - y0) * surfRow outSpec.dims = r.val * surfRow outSpec.dims := by
          rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
        let a := ch.val * surfPlane outSpec.dims
        change packedOutOffset outputs oi + y0 * surfRow outSpec.dims + a + (r.val - y0) * surfRow outSpec.dims + 2 * col.val =
          packedOutOffset outputs oi + (a + r.val * surfRow outSpec.dims + 2 * col.val)
        omega
      unfold elemAt
      rw [← hOffEq, hE]
      congr 1
      dsimp only [sliceTensor]
      rw [hIdJ] at htjLu
      have hSigEq : (⟨outSpec.dims, outT⟩ : DagVal) = ⟨outputs[oiFin].dims, tj⟩ :=
        Option.some.inj (hSubFull.symm.trans htjLu)
      have hSub : ∀ (d1 d2 : TensorDims) (hd : d1 = d2) (t1 : Tensor UInt16 d1) (t2 : Tensor UInt16 d2),
          (⟨d1, t1⟩ : DagVal) = ⟨d2, t2⟩ →
          ∀ (c' : Fin d2.c) (r' : Fin d2.h) (x' : Fin d2.w),
            t1 ⟨c'.val, hd ▸ c'.isLt⟩ ⟨r'.val, hd ▸ r'.isLt⟩ ⟨x'.val, hd ▸ x'.isLt⟩ = t2 c' r' x' := by
        intro d1 d2 hd t1 t2 hS c' r' x'
        subst hd
        have htEq : t1 = t2 := eq_of_heq (Sigma.mk.inj hS).2
        subst htEq; rfl
      have hVal := hSub outSpec.dims outputs[oiFin].dims hDimEq.symm outT tj hSigEq ch r col
      rw [← hVal]
      congr 1; apply Fin.ext; dsimp only; omega
  · -- Different output slot `j ≠ oi`: preserved by `outputStripAt_outside_slot`
    have hOutSlot :
        packedOutOffset outputs j.val + surfOffset outputs[j].dims ch.val r.val col.val <
          packedOutOffset outputs oi ∨
        packedOutOffset outputs oi + surfSpan outSpec.dims ≤
          packedOutOffset outputs j.val + surfOffset outputs[j].dims ch.val r.val col.val := by
      have hOffLt := surfOffset_lt_surfSpan ch.isLt r.isLt col.isLt
      simp only [Fin.getElem_fin] at hOffLt ⊢
      by_cases hjLt : j.val < oi
      · left
        have hLe := packedOutOffset_slot_le (outs := outputs) hjLt (by omega)
        omega
      · right
        have hLe := packedOutOffset_slot_le (outs := outputs) (show oi < j.val by omega) (by omega)
        rw [hSpecEq] at hLe
        omega
    have ⟨hCoord, hRow⟩ := outputStripAt_outside_slot (out0 := out0) (d := outSpec.dims)
      hY01 (by omega) hDstV hEquiv hOutSlot
    have hPres := hOutPres.2.2 y y' hy hy'
      (packedOutOffset outputs j.val + surfOffset outputs[j].dims ch.val r.val col.val) hEvenB hCoord hRow
    unfold elemAt
    rw [hPres]
    -- Also `outputs[j].id ≠ outId` by `Nodup`
    have hIdNe : outId ≠ outputs[j].id := by
      intro hEq
      have hGetJ : (outputs.toList.map (·.id))[j.val]'(by simp) = outputs[j].id := by simp
      have hGetOi : (outputs.toList.map (·.id))[oi]'(by simp [hOiLt]) = outId := by
        simp [hSpecEq, hIdEq]
      have hEqIdx := list_nodup_getElem_inj hOutNd
        (i := j.val) (j := oi) (by simp) (by simp [hOiLt]) (by rw [hGetJ, hGetOi, hEq])
      exact hjEq hEqIdx
    have hPrevCond : r.val < y0 ∨ ((lookupDagVal vEnvCur outputs[j].id).isSome = true ∧ r.val < y1) := by
      rcases hCond with h | ⟨hSome, h1⟩
      · exact Or.inl h
      · unfold lookupDagVal at hSome
        simp only [beq_eq_false_iff_ne.mpr hIdNe, Bool.false_eq_true, ↓reduceIte] at hSome
        exact Or.inr ⟨hSome, h1⟩
    exact hCells j tj htjLu ch r col hPrevCond

private theorem validateMultiStripSteps_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {outputs : Array DagAneOutput} {inMap : StripInputMap} {lastUse : ValueId → Nat}
    {hFull wFull y0 y1 totalTasks : Nat} {vEnvFull : DagEnv}
    (hFullGt1 : 1 < hFull) (hY01 : y0 < y1) (hY1Le : y1 ≤ hFull)
    (hOutNd : (outputs.toList.map (·.id)).Nodup)
    (hAllOutsH : ∀ j : Fin outputs.size, outputs[j].dims.h = hFull) :
    ∀ {taskId localIdx nextTaskId : Nat} {sEnv sEnvOut : List (ValueId × TensorDims)}
      {vEnv : DagEnv} {nodes : List DagAneNode} {tasks remTasks : List DecodedTask}
      {ivs : List ((Nat × Nat) × (Nat × Nat))} {stripLoc : StripLiveLocMap} {st : ProgState},
      DagNodesValid sEnv nodes sEnvOut →
      (∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) →
      evalDagNodes vEnv nodes = some vEnvFull →
      StripLiveStateMatch out0 hFull wFull vEnv inMap stripLoc st →
      MultiOutputBandMatch out0 outputs vEnvFull vEnv y0 y1 st →
      validateMultiStripSteps hwx info out0 outputs inMap lastUse
        hFull wFull y0 y1 totalTasks taskId localIdx nodes tasks ivs stripLoc =
        .ok (nextTaskId, remTasks) →
      ∃ stFinal tsConsumed,
        tasks = tsConsumed ++ remTasks ∧
        nextTaskId = taskId + tsConsumed.length ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        stFinal.inputs = st.inputs ∧
        MultiOutputBandMatch out0 outputs vEnvFull vEnvFull y0 y1 stFinal
  | taskId, _, nextTaskId, _, _, vEnv, [], tasks, remTasks, [], _, st,
      _, _, hEvFull, _, hOutM, hVal => by
    cases hVal; cases hEvFull
    exact ⟨st, [], rfl, rfl, rfl, rfl, hOutM⟩
  | taskId, localIdx, nextTaskId, sEnv, sEnvOut, vEnv, nd :: nds, task :: restTasks, remTasks,
      ((outLo, outHi), (inLo, inHi)) :: ivs, stripLoc, st,
      ⟨hNdV, hRestV⟩, hDom, hEvFull, hInv, hOutM, hVal => by
    unfold validateMultiStripSteps at hVal
    obtain ⟨_, hNodupB, hVal⟩ := ex_bind_sd hVal; have hNodupB := guardOk_sd hNodupB
    obtain ⟨⟨dst, stages⟩, hBody, hVal⟩ := ex_bind_sd hVal; dsimp only at hVal
    obtain ⟨_, hDisjAll, hVal⟩ := ex_bind_sd hVal
    obtain ⟨_, hStageAll, hVal⟩ := ex_bind_sd hVal
    obtain ⟨outT, st1, hOutLoHi, hOutHiLe, hOutH, hEv1, hStep1, hDstV, hOuts1, hDstM1, hNorm1, hOutPres1, hFrame1⟩ :=
      validateStripNodeTask_sound hFullGt1 hNodupB hNdV hInv hBody
    have hFreshS : lookupShape sEnv nd.outId = none := hNdV.fresh
    have hFreshV := lookupDagVal_none_of_shape_none_sd hDom hFreshS
    let vEnv1 : DagEnv := (nd.outId, ⟨nd.outDims, outT⟩) :: vEnv
    have hEvRest : evalDagNodes vEnv1 nds = some vEnvFull := by
      unfold evalDagNodes at hEvFull; rw [hEv1] at hEvFull; exact hEvFull
    have hDom1 : ∀ k, (lookupDagVal vEnv1 k).isSome = (lookupShape ((nd.outId, nd.outDims) :: sEnv) k).isSome := fun k => by
      unfold lookupDagVal lookupShape; by_cases hk : nd.outId == k <;> simp [hk, hDom k]
    have hFullLookupNd : lookupDagVal vEnvFull nd.outId = some ⟨nd.outDims, outT⟩ :=
      evalDagNodes_preserves_lookup_sd hRestV hDom1 hEvRest nd.outId ⟨nd.outDims, outT⟩ (by simp [vEnv1, lookupDagVal])
    have hInv1WithNd : StripLiveStateMatch out0 hFull wFull vEnv1 inMap
        ((nd.outId, dst, { nd.outDims with h := outHi - outLo }, outLo, outHi) ::
          (stripLoc.filter fun e => lastUse e.1 > localIdx)) st1 :=
      stripLiveStateMatch_after_step hInv hFreshV hOutH hOutLoHi hOutHiLe hOuts1 hOutPres1.1
        hDstV hDstM1 hFrame1 hDisjAll hStageAll
    have hInv1Pruned : StripLiveStateMatch out0 hFull wFull vEnv1 inMap
        (stripLoc.filter fun e => lastUse e.1 > localIdx) st1 :=
      ⟨hInv1WithNd.1, hInv1WithNd.2.1, fun v reg d lo hi hm =>
        hInv1WithNd.2.2 v reg d lo hi (List.mem_cons_of_mem _ hm)⟩
    cases hFind : outputs.findIdx? (fun o => o.id == nd.outId) with
    | none =>
      simp only [hFind] at hVal
      obtain ⟨_, hNotOutB, hRestVal⟩ := ex_bind_sd hVal; have hNotOutB := guardOk_sd hNotOutB
      have hNotOut : ∀ a sp, dst.target ≠ .outputSurf a sp := fun a sp hEq => by rw [hEq] at hNotOutB; cases hNotOutB
      have hOutEq1 : st1.outputs = st.outputs := hOutPres1.2.1 hNotOut
      have hOutM1 : MultiOutputBandMatch out0 outputs vEnvFull vEnv1 y0 y1 st1 := by
        rcases hOutM with ⟨y, hy, hCells⟩
        refine ⟨y, hOutEq1.trans hy, fun j tj htjLu ch r col hCond => ?_⟩
        have hNoId : (outputs[j].id == nd.outId) = false := by
          unfold Array.findIdx? at hFind
          simpa using array_findIdx?_loop_none_sd (fun o : DagAneOutput => o.id == nd.outId) outputs 0 hFind j.val j.isLt (Nat.zero_le _)
        have hNe : nd.outId ≠ outputs[j].id := fun hEq => by simp [hEq] at hNoId
        have hPrevCond : r.val < y0 ∨ ((lookupDagVal vEnv outputs[j].id).isSome = true ∧ r.val < y1) := by
          rcases hCond with h | ⟨hSome, h1⟩
          · exact Or.inl h
          · unfold vEnv1 lookupDagVal at hSome
            simp only [beq_eq_false_iff_ne.mpr hNe, Bool.false_eq_true, ↓reduceIte] at hSome
            exact Or.inr ⟨hSome, h1⟩
        exact hCells j tj htjLu ch r col hPrevCond
      obtain ⟨stFinal, tsRest, hSplitRest, hNextId, hRunRest, hInRest, hOutF⟩ :=
        validateMultiStripSteps_sound hFullGt1 hY01 hY1Le hOutNd hAllOutsH
          hRestV hDom1 hEvRest hInv1WithNd hOutM1 hRestVal
      refine ⟨stFinal, task :: tsRest, by simp [hSplitRest], by simp [hNextId]; omega,
        by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
        hInRest.trans hOutPres1.1, hOutF⟩
    | some oi =>
      simp only [hFind] at hVal
      obtain ⟨outSpec, hSpecReq, hVal⟩ := ex_bind_sd hVal; have hSpecReq := requireSome_sd hSpecReq
      obtain ⟨_, hBandB, hVal⟩ := ex_bind_sd hVal
      have hBand := guardOk_sd hBandB; simp only [Bool.and_eq_true, beq_iff_eq] at hBand
      rcases hBand with ⟨hLoEq, hHiEq⟩; subst outLo; subst outHi
      obtain ⟨_, hDimsB, hVal⟩ := ex_bind_sd hVal
      have hDimsEq : { nd.outDims with h := y1 - y0 } = { outSpec.dims with h := y1 - y0 } :=
        of_decide_eq_true (guardOk_sd hDimsB)
      have ⟨hOiLt, hOiIdB⟩ := array_findIdx?_loop_some_sd (fun o : DagAneOutput => o.id == nd.outId) outputs 0 oi hFind
      have hSpecEq : outputs[oi]'hOiLt = outSpec := by
        rw [Array.getElem?_eq_getElem hOiLt] at hSpecReq; exact Option.some.inj hSpecReq
      have hIdEq : outSpec.id = nd.outId := by rw [← hSpecEq]; exact beq_iff_eq.mp hOiIdB
      by_cases hDir : memRegionEquiv { nd.outDims with h := y1 - y0 } dst
          (outputStripSurfRegionAt out0 outSpec.dims (packedOutOffset outputs oi) y0) = true
      · -- Direct output write (1 task)
        simp only [hDir, ↓reduceIte] at hVal
        have hOutM1 := multiOutputBandMatch_after_write hOutNd hAllOutsH hY01 hY1Le hOiLt hSpecEq hIdEq
          hDimsEq hOutH hFullLookupNd hOutM hOuts1 hDstV hDstM1 hDir hOutPres1
        have hNextInv : StripLiveStateMatch out0 hFull wFull vEnv1 inMap
            (if lastUse nd.outId > localIdx then
              (nd.outId, dst, { nd.outDims with h := y1 - y0 }, y0, y1) ::
                (stripLoc.filter fun e => lastUse e.1 > localIdx)
            else stripLoc.filter fun e => lastUse e.1 > localIdx) st1 := by
          split
          · exact hInv1WithNd
          · exact hInv1Pruned
        obtain ⟨stFinal, tsRest, hSplitRest, hNextId, hRunRest, hInRest, hOutF⟩ :=
          validateMultiStripSteps_sound hFullGt1 hY01 hY1Le hOutNd hAllOutsH
            hRestV hDom1 hEvRest hNextInv hOutM1 hVal
        refine ⟨stFinal, task :: tsRest, by simp [hSplitRest], by simp [hNextId]; omega,
          by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
          hInRest.trans hOutPres1.1, hOutF⟩
      · -- Non-direct output write + `pack_out` task (2 tasks)
        simp only [hDir, Bool.false_eq_true, ↓reduceIte] at hVal
        obtain ⟨_, hNotOutB, hVal⟩ := ex_bind_sd hVal; have hNotOutB := guardOk_sd hNotOutB
        have hNotOut : ∀ a sp, dst.target ≠ .outputSurf a sp := fun a sp hEq => by rw [hEq] at hNotOutB; cases hNotOutB
        have hOutEq1 : st1.outputs = st.outputs := hOutPres1.2.1 hNotOut
        cases restTasks with
        | nil => cases hVal
        | cons packTask restAfterPack =>
          obtain ⟨⟨packDst, packStages⟩, hPackCopy, hVal⟩ := ex_bind_sd hVal; dsimp only at hVal
          obtain ⟨_, hPackEquivB, hVal⟩ := ex_bind_sd hVal; have hPackEquiv := guardOk_sd hPackEquivB
          obtain ⟨_, hPackDisj, hVal⟩ := ex_bind_sd hVal
          obtain ⟨_, hPackStage, hRestVal⟩ := ex_bind_sd hVal
          have hPosStrip : 0 < ({ nd.outDims with h := y1 - y0 } : TensorDims).c ∧
              0 < ({ nd.outDims with h := y1 - y0 } : TensorDims).h ∧
              0 < ({ nd.outDims with h := y1 - y0 } : TensorDims).w :=
            ⟨hDstV.1, hDstV.2.1, hDstV.2.2.1⟩
          obtain ⟨hPackDstV, st2, hStep2, hOuts2, hPackDstM, hOutPres2, hFrame2⟩ :=
            validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks)
              hPosStrip hNorm1 hOuts1 hDstM1 hPackCopy
          -- `st1` has exact same `outputs` as `st`, so `MultiOutputBandMatch` holds for `(vEnv, st1)`!
          have hOutM_st1 : MultiOutputBandMatch out0 outputs vEnvFull vEnv y0 y1 st1 := by
            rcases hOutM with ⟨y, hy, hCells⟩; exact ⟨y, hOutEq1.trans hy, hCells⟩
          -- Now `st2` writes slot `oi` on `[y0, y1)` cleanly!
          have hOutM2 := multiOutputBandMatch_after_write hOutNd hAllOutsH hY01 hY1Le hOiLt hSpecEq hIdEq
            hDimsEq hOutH hFullLookupNd hOutM_st1 hOuts2 hPackDstV hPackDstM hPackEquiv hOutPres2
          -- Preserve live state across `packTask` (including `dst` itself if `lastUse nd.outId > localIdx`!)
          obtain ⟨packSrc, hPackSrcV, hPackSrcEq, hSrcDisj, hSrcStDisj⟩ :=
            validateDagViewCopy_preserves_src hPosStrip hDstV hPackCopy hNotOut hPackEquiv
          have hNextInv : StripLiveStateMatch out0 hFull wFull vEnv1 inMap
              (if lastUse nd.outId > localIdx then
                (nd.outId, dst, { nd.outDims with h := y1 - y0 }, y0, y1) ::
                  (stripLoc.filter fun e => lastUse e.1 > localIdx)
              else stripLoc.filter fun e => lastUse e.1 > localIdx) st2 := by
            refine ⟨hOuts2, ?_, ?_⟩
            · intro v surf inD hm
              have ⟨hc, hh, hw, t, htLu, hRead⟩ := hInv1WithNd.2.1 v surf inD hm
              exact ⟨hc, hh, hw, t, htLu, by simpa [ProgState.readBuf, hOutPres2.1] using hRead⟩
            · intro v reg d lo hi hm
              have hCase : (v = nd.outId ∧ reg = dst ∧ d = { nd.outDims with h := y1 - y0 } ∧ lo = y0 ∧ hi = y1) ∨
                  (v, reg, d, lo, hi) ∈ stripLoc.filter (fun e => lastUse e.1 > localIdx) := by
                split at hm
                · rcases List.mem_cons.mp hm with hEq | hm'
                  · cases hEq; exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩
                  · exact Or.inr hm'
                · exact Or.inr hm
              rcases hCase with ⟨hv, hreg, hd, hlo, hhi⟩ | hmPruned
              · subst v; subst reg; subst d; subst lo; subst hi
                have hSrcM1 : RegionMatches st1 packSrc { nd.outDims with h := y1 - y0 }
                    (sliceTensor nd.outDims outT y0 y1 (hOutH.symm ▸ hOutHiLe)) :=
                  memRegionEquiv_regionMatches hPackSrcEq hDstM1
                have hSrcM2 : RegionMatches st2 packSrc { nd.outDims with h := y1 - y0 }
                    (sliceTensor nd.outDims outT y0 y1 (hOutH.symm ▸ hOutHiLe)) :=
                  hFrame2 packSrc { nd.outDims with h := y1 - y0 }
                    (sliceTensor nd.outDims outT y0 y1 (hOutH.symm ▸ hOutHiLe))
                    hPackSrcV hSrcM1 hSrcDisj hSrcStDisj
                exact ⟨hOutLoHi, hOutHiLe, hDstV, nd.outDims, hOutH.symm ▸ hOutHiLe, outT, hOutH, rfl,
                  by simp [vEnv1, lookupDagVal],
                  memRegionEquiv_regionMatches (memRegionEquiv_symm hPackSrcEq) hSrcM2⟩
              · have ⟨hlo, hhi, hRegV, fullD', hHi', t', hFull'H, hDEq, htLu, hRegM⟩ :=
                  hInv1Pruned.2.2 v reg d lo hi hmPruned
                have hMemLive : (v, reg, d, false) ∈ stripLocToLiveLoc (stripLoc.filter fun e => lastUse e.1 > localIdx) :=
                  List.mem_map.mpr ⟨(v, reg, d, lo, hi), hmPruned, rfl⟩
                have hDisj := checkDisjointAll_elim hPackDisj v reg d false hMemLive
                have hStDisj := checkStageDisjointAll_elim hPackStage v reg d false hMemLive
                refine ⟨hlo, hhi, hRegV, fullD', hHi', t', hFull'H, hDEq, htLu, ?_⟩
                subst hDEq
                exact hFrame2 reg { fullD' with h := hi - lo } (sliceTensor fullD' t' lo hi hHi')
                  hRegV hRegM hDisj hStDisj
          obtain ⟨stFinal, tsRest, hSplitRest, hNextId, hRunRest, hInRest, hOutF⟩ :=
            validateMultiStripSteps_sound hFullGt1 hY01 hY1Le hOutNd hAllOutsH
              hRestV hDom1 hEvRest hNextInv hOutM2 hRestVal
          refine ⟨stFinal, task :: packTask :: tsRest, by simp [hSplitRest], by simp [hNextId]; omega, ?_,
            hInRest.trans (hOutPres2.1.trans hOutPres1.1), hOutF⟩
          simp only [Machine.runTasksFrom, hStep1, hStep2, bind, Except.bind]
          have hIdx : taskId + 1 + 1 = taskId + 2 := by omega
          rw [hIdx]; exact hRunRest
  | _, _, _, _, _, _, [], _, _, _ :: _, _, _, _, _, _, _, _, hVal => by cases hVal
  | _, _, _, _, _, _, _ :: _, [], _, _, _, _, _, _, _, _, _, hVal => by cases hVal
  | _, _, _, _, _, _, _ :: _, _ :: _, _, [], _, _, _, _, _, _, _, hVal => by cases hVal

private theorem initMultiDagEnv_dom_sd (desc : MultiDagAneDesc) (xs : desc.Inputs) (k : ValueId) :
    (lookupDagVal (initMultiDagEnv desc xs) k).isSome =
    (lookupShape (dagInputShapeEnv desc.inputs.toList) k).isSome := by
  have hAux : ∀ {n : Nat} (f : Fin n → DagAneInput) (g : (i : Fin n) → Tensor UInt16 (f i).dims),
      (lookupDagVal (List.ofFn fun i : Fin n => ((f i).id, (⟨(f i).dims, g i⟩ : DagVal))) k).isSome =
      (lookupShape (dagInputShapeEnv (List.ofFn f)) k).isSome := by
    intro n; induction n with
    | zero => intro _ _; simp [List.ofFn, lookupDagVal, dagInputShapeEnv, lookupShape]
    | succ _ ih =>
      intro f g; rw [List.ofFn_succ, List.ofFn_succ, dagInputShapeEnv, lookupDagVal, lookupShape]
      by_cases hEq : (f 0).id == k
      · simp [hEq]
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact ih (fun i => f i.succ) (fun i => g i.succ)
  have hToList : desc.inputs.toList = List.ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) := by
    apply List.ext_getElem <;> simp
  rw [hToList]; exact hAux (fun i => desc.inputs[i]) xs

private theorem initMultiDagEnv_shapesMatch_sd (desc : MultiDagAneDesc) (xs : desc.Inputs) :
    EnvShapesMatch (dagInputShapeEnv desc.inputs.toList) (initMultiDagEnv desc xs) := by
  have hAux : ∀ {n : Nat} (f : Fin n → DagAneInput) (g : (i : Fin n) → Tensor UInt16 (f i).dims)
      (v : ValueId) (d : TensorDims),
      lookupShape (dagInputShapeEnv (List.ofFn f)) v = some d →
      ∃ t : Tensor UInt16 d,
        lookupDagVal (List.ofFn fun i : Fin n => ((f i).id, (⟨(f i).dims, g i⟩ : DagVal))) v =
          some ⟨d, t⟩ := by
    intro n; induction n with
    | zero => intro _ _ _ _ hl; simp [List.ofFn, dagInputShapeEnv, lookupShape] at hl
    | succ _ ih =>
      intro f g v d hl
      rw [List.ofFn_succ, dagInputShapeEnv, lookupShape] at hl
      rw [List.ofFn_succ, lookupDagVal]
      by_cases hEq : (f 0).id == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢; subst hl; exact ⟨g 0, rfl⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
        exact ih (fun i => f i.succ) (fun i => g i.succ) v d hl
  intro v d hl
  have hToList : desc.inputs.toList = List.ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) := by
    apply List.ext_getElem <;> simp
  rw [hToList] at hl; exact hAux (fun i => desc.inputs[i]) xs v d hl

private theorem validateMultiStripLoop_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {desc : MultiDagAneDesc} {radii : Array Nat} {inMap : StripInputMap}
    {lastUse : ValueId → Nat} {hFull wFull hOut sCount totalTasks : Nat}
    {xs : desc.Inputs} {envFinal : List (ValueId × TensorDims)} {vEnvOut : DagEnv}
    (hFullGt1 : 1 < hFull) (hOutGe1 : 1 ≤ hOut) (hSCountEq : sCount = ceilDiv hFull hOut)
    (hOutNd : (desc.outputs.toList.map (·.id)).Nodup)
    (hAllOutsH : ∀ j : Fin desc.outputs.size, desc.outputs[j].dims.h = hFull)
    (hOutsNone0 : ∀ j : Fin desc.outputs.size, lookupShape (dagInputShapeEnv desc.inputs.toList) desc.outputs[j].id = none)
    (hNodesV : DagNodesValid (dagInputShapeEnv desc.inputs.toList) desc.nodes.toList envFinal)
    (hEvOut : evalDagNodes (initMultiDagEnv desc xs) desc.nodes.toList = some vEnvOut) :
    ∀ (rem s taskId : Nat) (tasks : List DecodedTask) (st : ProgState),
      rem = sCount - s →
      StripInputMatch hFull wFull (initMultiDagEnv desc xs) inMap st →
      MultiOutputBandMatch out0 desc.outputs vEnvOut (initMultiDagEnv desc xs)
        (min hFull (s * hOut)) (min hFull (s * hOut)) st →
      validateMultiStripLoop hwx info out0 desc radii inMap lastUse hFull wFull hOut sCount totalTasks
        s taskId tasks = .ok () →
      ∃ stFinal,
        Machine.runTasksFrom hwx info totalTasks taskId tasks st = .ok stFinal ∧
        MultiOutputBandMatch out0 desc.outputs vEnvOut vEnvOut
          (min hFull (sCount * hOut)) (min hFull (sCount * hOut)) stFinal
  | 0, s, taskId, tasks, st, hRem, _, hOutM, hLoop => by
    have hsGe : sCount ≤ s := by omega
    unfold validateMultiStripLoop at hLoop
    simp only [hsGe, ↓reduceIte] at hLoop
    have hEmpty := guardOk_sd hLoop
    have hNil : tasks = [] := by cases tasks with | nil => rfl | cons _ _ => simp at hEmpty
    subst hNil
    have hMinEq : min hFull (s * hOut) = min hFull (sCount * hOut) := by
      have h1 : hFull ≤ sCount * hOut := hSCountEq ▸ ceilDiv_mul_ge hOutGe1
      have h2 : sCount * hOut ≤ s * hOut := Nat.mul_le_mul_right hOut hsGe
      omega
    rcases hOutM with ⟨y, hy, hCells⟩
    refine ⟨st, rfl, y, hy, fun oi t htLu ch r col hCond => ?_⟩
    have hrLt : r.val < min hFull (s * hOut) := by
      rw [hMinEq]; rcases hCond with h | ⟨_, h⟩ <;> exact h
    exact hCells oi t htLu ch r col (Or.inl hrLt)
  | rem + 1, s, taskId, tasks, st, hRem, hInM, hOutM, hLoop => by
    have hsLt : s < sCount := by omega
    have hNotGe : ¬(s ≥ sCount) := by omega
    unfold validateMultiStripLoop at hLoop
    simp only [hNotGe, ↓reduceIte] at hLoop
    obtain ⟨_, hBandOk, hLoop⟩ := ex_bind_sd hLoop
    have hBandOk := guardOk_sd hBandOk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hBandOk
    obtain ⟨⟨outIvs, inIvs⟩, _, hLoop⟩ := ex_bind_sd hLoop; dsimp only at hLoop
    obtain ⟨_, _, hLoop⟩ := ex_bind_sd hLoop
    obtain ⟨⟨nextTaskId, remTasks⟩, hStripSteps, hRestLoop⟩ := ex_bind_sd hLoop; dsimp only at hRestLoop
    let y0 := (stripOutBand hFull hOut s).1
    let y1 := (stripOutBand hFull hOut s).2
    have hy0Eq : y0 = s * hOut := rfl
    have hy1Eq : y1 = min hFull (s * hOut + hOut) := rfl
    have hy0Lt : s * hOut < hFull := stripOutBand_lt_full hOutGe1 (hSCountEq ▸ hsLt)
    have hMinPrev : min hFull (s * hOut) = y0 := by rw [hy0Eq]; exact Nat.min_eq_right (by omega)
    have hInv0 : StripLiveStateMatch out0 hFull wFull (initMultiDagEnv desc xs) inMap [] st :=
      ⟨⟨hOutM.choose, hOutM.choose_spec.1⟩, hInM, fun _ _ _ _ _ hm => by cases hm⟩
    have hOutM0 : MultiOutputBandMatch out0 desc.outputs vEnvOut (initMultiDagEnv desc xs) y0 y1 st := by
      rcases hOutM with ⟨y, hy, hCells⟩
      refine ⟨y, hy, fun oi t htLu ch r col hCond => ?_⟩
      rcases hCond with hLt0 | ⟨hSome0, _⟩
      · exact hCells oi t htLu ch r col (Or.inl (by rw [hMinPrev]; exact hLt0))
      · exfalso
        have hDom0 := initMultiDagEnv_dom_sd desc xs desc.outputs[oi].id
        rw [hOutsNone0 oi] at hDom0
        rw [hSome0] at hDom0; cases hDom0
    obtain ⟨stAfter, tsConsumed, hSplit, hNextEq, hRunStrip, hInAfter, hOutAfter⟩ :=
      validateMultiStripSteps_sound hFullGt1 hBandOk.1 hBandOk.2 hOutNd hAllOutsH
        hNodesV (initMultiDagEnv_dom_sd desc xs) hEvOut hInv0 hOutM0 hStripSteps
    have hInNext : StripInputMatch hFull wFull (initMultiDagEnv desc xs) inMap stAfter := by
      intro v surf inD hm
      have ⟨hc, hh, hw, t, htLu, hRead⟩ := hInM v surf inD hm
      exact ⟨hc, hh, hw, t, htLu, by simpa [ProgState.readBuf, hInAfter] using hRead⟩
    have hMinNext : min hFull ((s + 1) * hOut) = y1 := by
      have hMul : (s + 1) * hOut = s * hOut + hOut := by rw [Nat.add_mul, Nat.one_mul]
      rw [hMul, hy1Eq]
    have hOutNext : MultiOutputBandMatch out0 desc.outputs vEnvOut (initMultiDagEnv desc xs)
        (min hFull ((s + 1) * hOut)) (min hFull ((s + 1) * hOut)) stAfter := by
      rcases hOutAfter with ⟨y', hy', hCells'⟩
      refine ⟨y', hy', fun oi t htLu ch r col hCond => ?_⟩
      have hrLt1 : r.val < y1 := by rw [hMinNext] at hCond; rcases hCond with h | ⟨_, h⟩ <;> exact h
      exact hCells' oi t htLu ch r col (Or.inr ⟨by rw [htLu]; rfl, hrLt1⟩)
    obtain ⟨stFinal, hRunRest, hOutFinal⟩ :=
      validateMultiStripLoop_sound hFullGt1 hOutGe1 hSCountEq hOutNd hAllOutsH hOutsNone0
        hNodesV hEvOut rem (s + 1) nextTaskId remTasks stAfter (by omega)
        hInNext hOutNext hRestLoop
    refine ⟨stFinal, ?_, hOutFinal⟩
    rw [hSplit, runTasksFrom_append, hRunStrip]
    simp only [bind, Except.bind, ← hNextEq]
    exact hRunRest

private theorem multiStrip_unpack_header
    {aneIn aneOut : AneProgram} {hwx : ByteArray} {info : HwxInfo} {strict : Bool}
    {desc : MultiDagAneDesc}
    (hDesc : extractMultiDagAne? aneIn = some desc)
    (hVal : validateMultiStripDagHwx aneIn aneOut hwx info strict = .ok ()) :
    ∃ (out0Spec : DagAneOutput) (text : ByteArray) (tasks : Array DecodedTask) (out0 : ValidatedSurface)
      (inMap : StripInputMap) (radii : Array Nat),
      1 ≤ aneOut.stripHeight ∧
      1 < out0Spec.dims.h ∧
      aneOut.stripCount = ceilDiv out0Spec.dims.h aneOut.stripHeight ∧
      (desc.outputs.toList.map (·.id)).Nodup ∧
      (∀ oi : Fin desc.outputs.size, desc.outputs[oi].dims.h = out0Spec.dims.h ∧ desc.outputs[oi].dims.w = out0Spec.dims.w) ∧
      readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat = .ok text ∧
      decodeTaskStream info.target text = .ok tasks ∧
      1 ≤ tasks.size ∧
      (info.surfaces.filter (·.direction == .input)).size = desc.inputs.size ∧
      info.surfaces.filter (·.direction == .output) = #[out0] ∧
      decide ((info.surfaces.filter (·.direction == .input)).map (·.sect.addr)).toList.Nodup = true ∧
      decide ((info.surfaces.filter (·.direction == .output)).map (·.sect.addr)).toList.Nodup = true ∧
      initStripInputMap out0Spec.dims.h out0Spec.dims.w
        (info.surfaces.filter (·.direction == .input)).toList desc.inputs.toList = .ok inMap ∧
      validateMultiStripLoop hwx info out0 desc radii inMap (lastInStripUseOf desc.nodes.toList)
        out0Spec.dims.h out0Spec.dims.w aneOut.stripHeight aneOut.stripCount tasks.size 0 0 tasks.toList = .ok () := by
  unfold validateMultiStripDagHwx at hVal; rw [hDesc] at hVal
  obtain ⟨_, _, hVal⟩ := ex_bind_sd hVal
  obtain ⟨_, _, hVal⟩ := ex_bind_sd hVal
  obtain ⟨_, hOutGe1B, hVal⟩ := ex_bind_sd hVal; have hOutGe1 : 1 ≤ aneOut.stripHeight := by simpa using guardOk_sd hOutGe1B
  obtain ⟨_, hOutNdB, hVal⟩ := ex_bind_sd hVal; have hOutNd := of_decide_eq_true (guardOk_sd hOutNdB)
  obtain ⟨out0Spec, _, hVal⟩ := ex_bind_sd hVal
  obtain ⟨_, hFullOkB, hVal⟩ := ex_bind_sd hVal
  have hFullOk := guardOk_sd hFullOkB; simp only [Bool.and_eq_true, decide_eq_true_eq] at hFullOk
  obtain ⟨_, hOutsLoop, hVal⟩ := ex_bind_sd hVal
  rw [← Array.forIn_toList] at hOutsLoop
  have hAllOutsHW : ∀ oi : Fin desc.outputs.size,
      desc.outputs[oi].dims.h = out0Spec.dims.h ∧ desc.outputs[oi].dims.w = out0Spec.dims.w := by
    have hAll := forIn_list_except_yield_sd (fun x s h => by
      obtain ⟨_, _, h⟩ := ex_bind_sd h; cases h; rfl) desc.outputs.toList hOutsLoop
    intro oi
    obtain ⟨_, hg, _⟩ := ex_bind_sd (hAll desc.outputs[oi] (Array.getElem_mem_toList oi.isLt))
    have hg := guardOk_sd hg; simp only [Bool.and_eq_true, beq_iff_eq] at hg
    exact hg
  obtain ⟨_, hSCountEqB, hVal⟩ := ex_bind_sd hVal
  have hSCountEq : aneOut.stripCount = ceilDiv out0Spec.dims.h aneOut.stripHeight :=
    beq_iff_eq.mp (guardOk_sd hSCountEqB)
  obtain ⟨text, hSlice, hVal⟩ := ex_bind_sd hVal
  obtain ⟨tasks, hDecode, hVal⟩ := ex_bind_sd hVal
  obtain ⟨_, hTGeB, hVal⟩ := ex_bind_sd hVal; have hTGe : 1 ≤ tasks.size := by simpa using guardOk_sd hTGeB
  obtain ⟨_, hInSzB, hVal⟩ := ex_bind_sd hVal; have hInSz := beq_iff_eq.mp (guardOk_sd hInSzB)
  obtain ⟨_, hOutSzB, hVal⟩ := ex_bind_sd hVal; have hOutSz := beq_iff_eq.mp (guardOk_sd hOutSzB)
  obtain ⟨_, hInNdB, hVal⟩ := ex_bind_sd hVal; have hInNdB := guardOk_sd hInNdB
  obtain ⟨_, hOutNdSB, hVal⟩ := ex_bind_sd hVal; have hOutNdSB := guardOk_sd hOutNdSB
  obtain ⟨out0, hOut0, hVal⟩ := ex_bind_sd hVal; have hOut0 := requireSome_sd hOut0
  have hAfterSpan :
      (do
        let inMap ← initStripInputMap out0Spec.dims.h out0Spec.dims.w
          (info.surfaces.filter (fun s : ValidatedSurface => s.direction == SurfaceDirection.input)).toList desc.inputs.toList
        let radii ← collectStripRadii out0Spec.dims.h out0Spec.dims.w desc.nodes
        let lastUse := lastInStripUseOf desc.nodes.toList
        validateMultiStripLoop hwx info out0 desc radii inMap lastUse
          out0Spec.dims.h out0Spec.dims.w aneOut.stripHeight aneOut.stripCount tasks.size 0 0 tasks.toList) = .ok () := by
    dsimp only at hVal
    split at hVal
    · obtain ⟨_, _, hRest⟩ := ex_bind_sd hVal; exact hRest
    · obtain ⟨_, _, hRest⟩ := ex_bind_sd hVal; exact hRest
  obtain ⟨inMap, hInMap, hAfterSpan⟩ := ex_bind_sd hAfterSpan
  obtain ⟨radii, _, hLoop⟩ := ex_bind_sd hAfterSpan
  have hOutsEq : info.surfaces.filter (·.direction == .output) = #[out0] := by
    cases h : info.surfaces.filter (·.direction == .output) with
    | mk l => cases l with
      | nil => rw [h] at hOutSz; simp at hOutSz
      | cons a t => cases t with
        | nil => rw [h] at hOut0; simp at hOut0; subst hOut0; rfl
        | cons _ _ => rw [h] at hOutSz; simp at hOutSz
  exact ⟨out0Spec, text, tasks, out0, inMap, radii, hOutGe1, hFullOk.1, hSCountEq, hOutNd,
    hAllOutsHW, hSlice, hDecode, hTGe, hInSz, hOutsEq, hInNdB, hOutNdSB, hInMap, hLoop⟩

private theorem multiStrip_init_inputs_match
    {info : HwxInfo} {desc : MultiDagAneDesc} {xs : desc.Inputs} {hFull wFull : Nat}
    {inMap : StripInputMap} {outs0 : Array (ValidatedSurface × Machine.Surface UInt16)}
    (hInSz : (info.surfaces.filter (·.direction == .input)).size = desc.inputs.size)
    (hInNdList : ((info.surfaces.filter (·.direction == .input)).toList.map (·.sect.addr)).Nodup)
    (hIdNd : (desc.inputs.toList.map (·.id)).Nodup)
    (hInPos : ∀ inp ∈ desc.inputs.toList, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w)
    (hInMapMem : ∀ v s d, (v, s, d) ∈ inMap →
      (s, { id := v, dims := d : DagAneInput }) ∈
        (info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList ∧
      d.h = hFull ∧ d.w = wFull) :
    StripInputMatch hFull wFull (initMultiDagEnv desc xs) inMap
      { inputs := (info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)
        outputs := outs0, l2 := #[], scratch := #[] } := by
  have hSurfToList : (desc.inputSurfaces xs).toList =
      List.ofFn (fun i : Fin desc.inputs.size => surfaceOf desc.inputs[i].dims (xs i)) := by
    apply List.ext_getElem <;> simp [MultiDagAneDesc.inputSurfaces]
  have hInpToList : desc.inputs.toList = List.ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) := by
    apply List.ext_getElem <;> simp
  intro v s d hm
  obtain ⟨hsMem, hdH, hdW⟩ := hInMapMem v s d hm
  rw [hInpToList] at hsMem
  obtain ⟨i, hd, hid, hSurfMem, hEnvMem⟩ :=
    mem_zip_ofFn_find (info.surfaces.filter (·.direction == .input)).toList
      (fun j : Fin desc.inputs.size => desc.inputs[j]) xs
      (by rw [Array.length_toList]; exact hInSz) hsMem
  have hPosI := hInPos desc.inputs[i] (Array.getElem_mem_toList i.isLt)
  have hEnvNd : ((initMultiDagEnv desc xs).map Prod.fst).Nodup := by
    have hmap : (initMultiDagEnv desc xs).map Prod.fst = desc.inputs.toList.map (·.id) := by
      apply List.ext_getElem <;> simp [initMultiDagEnv]
    rw [hmap]; exact hIdNd
  have hReadBuf : ProgState.readBuf
      { inputs := (info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)
        outputs := outs0, l2 := #[], scratch := #[] }
      (.inputSurf s.sect.addr s.span.toNat) =
      .ok (surfaceOf desc.inputs[i].dims (xs i)) := by
    have hZip : ((info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)).toList =
        (info.surfaces.filter (·.direction == .input)).toList.zip (desc.inputSurfaces xs).toList := by
      apply List.ext_getElem <;> simp
    have hFind : ∀ {α : Type} (a : Array α) (p : α → Bool), a.find? p = a.toList.find? p := fun a p => by
      cases a; simp
    dsimp only [ProgState.readBuf]
    rw [hFind, hZip, hSurfToList, find_zip_nodup (f := fun s : ValidatedSurface => s.sect.addr) hInNdList hSurfMem]
  rw [← hd, ← hid]
  exact ⟨hPosI.1, hd ▸ hdH, hd ▸ hdW, xs i, lookupDagVal_of_mem_nodup hEnvNd hEnvMem, hReadBuf⟩

private theorem multiStrip_runProgram_of_runTasksFrom
    {hwx : ByteArray} {info : HwxInfo} {text : ByteArray} {tasks : Array DecodedTask}
    {inputs : Array (Machine.Surface UInt16)} {out0 : ValidatedSurface}
    {y : Machine.Surface UInt16} {stFinal : ProgState}
    (hSlice : readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat = .ok text)
    (hDecode : decodeTaskStream info.target text = .ok tasks)
    (hTGe : 1 ≤ tasks.size)
    (hInNdB : decide ((info.surfaces.filter (·.direction == .input)).map (·.sect.addr)).toList.Nodup = true)
    (hOutNdB : decide ((info.surfaces.filter (·.direction == .output)).map (·.sect.addr)).toList.Nodup = true)
    (hInSurfSz : inputs.size = (info.surfaces.filter (·.direction == .input)).size)
    (hAllSurfSize : ((info.surfaces.filter (·.direction == .input)).zip inputs).all
      (fun p => p.2.size == p.1.span.toNat / 2) = true)
    (hRunAll : Machine.runTasksFrom hwx info tasks.size 0 tasks.toList
      { inputs := (info.surfaces.filter (·.direction == .input)).zip inputs
        outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
        l2 := #[], scratch := #[] } = .ok stFinal)
    (hyEq : stFinal.outputs = #[(out0, y)]) :
    Machine.runProgram hwx info inputs = .ok #[y] := by
  unfold Machine.runProgram
  simp only [hSlice, hDecode, show ¬(tasks.size < 1) by omega, hInNdB, hOutNdB, hInSurfSz,
    hAllSurfSize, bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, pure, Except.pure]
  rw [hRunAll]
  simp only [hyEq, Array.map_singleton]

/-- Reusable Translation Validator soundness theorem for multi-output packed spatially H-stripped
    (`stripAxis = 2`, `stripCount > 1`, `outputs.size ≥ 1`) DAGs (`validateMultiStripDagHwx`). -/
theorem validateMultiStripDagHwx_sound
    (aneIn aneOut : AneProgram) (hwx : ByteArray) (info : HwxInfo)
    (strict : Bool := false)
    (desc : MultiDagAneDesc)
    (hDesc : extractMultiDagAne? aneIn = some desc)
    (hVal : validateMultiStripDagHwx aneIn aneOut hwx info strict = .ok ())
    (xs : desc.Inputs) :
    ∃ y, Machine.runProgram hwx info (desc.inputSurfaces xs) = .ok #[y] ∧
      ∀ (oi : Fin desc.outputs.size)
        (ch : Fin desc.outputs[oi].dims.c) (r : Fin desc.outputs[oi].dims.h)
        (col : Fin desc.outputs[oi].dims.w),
        elemAt desc.outputs[oi].dims (packedOutOffset desc.outputs oi.val) y ch r col =
          some (desc.eval (extractMultiDagAne_valid hDesc) xs oi ch r col) := by
  have hValid := extractMultiDagAne_valid hDesc
  obtain ⟨out0Spec, text, tasks, out0, inMap, radii, hOutGe1, hFullGt1, hSCountEq, hOutNd,
    hAllOutsHW, hSlice, hDecode, hTGe, hInSz, hOutsEq, hInNdB, hOutNdSB, hInMap, hLoop⟩ :=
    multiStrip_unpack_header hDesc hVal
  have ⟨hSpans, hInMapMem⟩ := initStripInputMap_props out0Spec.dims.h out0Spec.dims.w hInMap
  have hInNdList : ((info.surfaces.filter (·.direction == .input)).toList.map (·.sect.addr)).Nodup := by
    simpa using of_decide_eq_true hInNdB
  have hAllSurfSize : ((info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)).all
      (fun p => p.2.size == p.1.span.toNat / 2) = true := by
    rw [Array.all_eq_true]; intro idx hidx
    have hidx1 : idx < (info.surfaces.filter (·.direction == .input)).size := by simp at hidx; omega
    have hidx2 : idx < desc.inputs.size := by omega
    have hMem : ((info.surfaces.filter (·.direction == .input))[idx], desc.inputs[idx]) ∈
        (info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList := by
      have hlenZ : idx < ((info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList).length := by
        rw [List.length_zip, Array.length_toList, Array.length_toList]; omega
      have hGet : ((info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList)[idx]'hlenZ =
          ((info.surfaces.filter (·.direction == .input))[idx], desc.inputs[idx]) := by
        rw [List.getElem_zip]; rfl
      rw [← hGet]; exact List.getElem_mem hlenZ
    have hSp := hSpans _ _ hMem
    simp [MultiDagAneDesc.inputSurfaces, surfaceOf, hSp]
  let st0 : ProgState := {
    inputs := (info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)
    outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
    l2 := #[], scratch := #[]
  }
  rcases hValid with ⟨_, _, _, _, hIdNd, hInPos, envFinal, hNodesV, hOutsSpec⟩
  obtain ⟨vEnvOut, hEvOut, hShapesOut⟩ :=
    evalDagNodes_valid (initMultiDagEnv_shapesMatch_sd desc xs) hNodesV
  have hInM0 : StripInputMatch out0Spec.dims.h out0Spec.dims.w (initMultiDagEnv desc xs) inMap st0 :=
    multiStrip_init_inputs_match hInSz hInNdList hIdNd hInPos hInMapMem
  have hOutM0 : MultiOutputBandMatch out0 desc.outputs vEnvOut (initMultiDagEnv desc xs)
      (min out0Spec.dims.h (0 * aneOut.stripHeight))
      (min out0Spec.dims.h (0 * aneOut.stripHeight)) st0 :=
    ⟨Array.replicate (out0.span.toNat / 2) none, by simp [st0, hOutsEq],
      fun _ _ _ _ _ _ hCond => by rcases hCond with h | ⟨_, h⟩ <;> simp at h⟩
  obtain ⟨stFinal, hRunAll, hOutFinal⟩ :=
    validateMultiStripLoop_sound hFullGt1 hOutGe1 hSCountEq hOutNd
      (fun j => (hAllOutsHW j).1) (fun j => (hOutsSpec desc.outputs[j] (Array.getElem_mem_toList j.isLt)).1)
      hNodesV hEvOut aneOut.stripCount 0 0 tasks.toList st0 (by omega) hInM0 hOutM0 hLoop
  rcases hOutFinal with ⟨y, hyEq, hAllRows⟩
  have hCover : min out0Spec.dims.h (aneOut.stripCount * aneOut.stripHeight) = out0Spec.dims.h :=
    Nat.min_eq_left (hSCountEq ▸ ceilDiv_mul_ge hOutGe1)
  rw [hCover] at hAllRows
  refine ⟨y, ?_, fun oi ch r col => ?_⟩
  · have hInSurfSz : (desc.inputSurfaces xs).size = (info.surfaces.filter (·.direction == .input)).size := by
      simp [MultiDagAneDesc.inputSurfaces, hInSz]
    exact multiStrip_runProgram_of_runTasksFrom hSlice hDecode hTGe hInNdB hOutNdSB hInSurfSz
      hAllSurfSize hRunAll hyEq
  · have hOutMem : desc.outputs[oi] ∈ desc.outputs.toList := Array.getElem_mem_toList oi.isLt
    have hOutShape := (hOutsSpec desc.outputs[oi] hOutMem).2
    obtain ⟨tOut, htOutLu⟩ := hShapesOut desc.outputs[oi].id desc.outputs[oi].dims hOutShape
    have hEvalEq : desc.evalTensor xs oi = some tOut := by
      unfold MultiDagAneDesc.evalTensor
      rw [hEvOut]; dsimp only; rw [htOutLu]; simp
    have hEvalGet : desc.eval (extractMultiDagAne_valid hDesc) xs oi = tOut := by
      unfold MultiDagAneDesc.eval; simp [hEvalEq]
    rw [hEvalGet]
    have hrLt : r.val < out0Spec.dims.h := (hAllOutsHW oi).1 ▸ r.isLt
    exact hAllRows oi tOut htOutLu ch r col (Or.inl hrLt)

/-- When `validateMultiStripDagHwx` succeeds with `strict = true`, `aneIn` is guaranteed to be a
    `MultiDagAneProgram`. -/
theorem validateMultiStripDagHwx_strict_extract
    {aneIn aneOut : AneProgram} {hwx : ByteArray} {info : HwxInfo}
    (hVal : validateMultiStripDagHwx aneIn aneOut hwx info true = .ok ()) :
    MultiDagAneProgram aneIn := by
  unfold validateMultiStripDagHwx at hVal
  cases hExt : extractMultiDagAne? aneIn with
  | none => simp [hExt] at hVal
  | some _ => simp [MultiDagAneProgram, hExt]

-- ============================================================================
-- 5. `compileAneProgram` Strip Gate & End-to-End Theorems
-- ============================================================================

private theorem finalizeAneCompile_strip_sound
    {aneIn a aneOut : AneProgram} {c cm : CompiledMachineProgram}
    (h : finalizeAneCompile aneIn a c false = .ok (aneOut, cm))
    (hAxis : aneOut.stripAxis = 2)
    (hGt1 : aneOut.stripCount > 1)
    (hNodesPos : 0 < aneIn.graph.nodes.size)
    (htot : cm.verifySummary.total = aneOut.stripCount * aneIn.graph.nodes.size) :
    validateStripDagHwx aneIn aneOut cm.hwx cm.info false = .ok () := by
  unfold finalizeAneCompile at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  have hAfter1 :
      (do
        if c.verifySummary.total == aneIn.graph.nodes.size then
          if aneIn.donations.isEmpty then
            validateDagHwx aneIn c.hwx c.info false
          else
            validateMultiDagHwx aneIn c.hwx c.info false
        else if a.stripAxis == 2 && a.stripCount > 1 &&
                c.verifySummary.total == a.stripCount * aneIn.graph.nodes.size then
          if aneIn.donations.isEmpty then
            validateStripDagHwx aneIn a c.hwx c.info false
          else
            validateMultiStripDagHwx aneIn a c.hwx c.info false
        pure (a, c)) = .ok (aneOut, cm) := by
    by_cases h1 : (c.verifySummary.total == 1) = true
    · simp only [h1, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := ex_bind_sd h
      obtain ⟨_, _, h⟩ := ex_bind_sd h
      exact h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      exact h
  have hPairEq : a = aneOut ∧ c = cm := by
    split at hAfter1
    · split at hAfter1 <;> (obtain ⟨_, _, hPure⟩ := ex_bind_sd hAfter1; cases hPure; exact ⟨rfl, rfl⟩)
    · split at hAfter1
      · split at hAfter1 <;> (obtain ⟨_, _, hPure⟩ := ex_bind_sd hAfter1; cases hPure; exact ⟨rfl, rfl⟩)
      · cases hAfter1; exact ⟨rfl, rfl⟩
  rcases hPairEq with ⟨rfl, rfl⟩
  have hNe : (c.verifySummary.total == aneIn.graph.nodes.size) = false := by
    rw [beq_eq_false_iff_ne]
    have hMulGt : aneIn.graph.nodes.size < a.stripCount * aneIn.graph.nodes.size := by
      have : 2 * aneIn.graph.nodes.size ≤ a.stripCount * aneIn.graph.nodes.size :=
        Nat.mul_le_mul_right _ hGt1
      omega
    omega
  have hCond : (a.stripAxis == 2 && a.stripCount > 1 &&
      c.verifySummary.total == a.stripCount * aneIn.graph.nodes.size) = true := by
    simp [hAxis, hGt1, htot]
  simp only [hNe, Bool.false_eq_true, ↓reduceIte, hCond] at hAfter1
  cases hDon : aneIn.donations.isEmpty with
  | true =>
    simp only [hDon, ↓reduceIte] at hAfter1
    obtain ⟨_, hVal, hPure⟩ := ex_bind_sd hAfter1
    cases hPure
    exact hVal
  | false =>
    unfold validateStripDagHwx extractDagAne?
    simp [hDon]

private theorem finalizeAneCompile_multi_strip_nonStrict_sound
    {aneIn a aneOut : AneProgram} {c cm : CompiledMachineProgram}
    (h : finalizeAneCompile aneIn a c false = .ok (aneOut, cm))
    (hDon : aneIn.donations.isEmpty = false)
    (hAxis : aneOut.stripAxis = 2)
    (hGt1 : aneOut.stripCount > 1)
    (hNodesPos : 0 < aneIn.graph.nodes.size)
    (htot : cm.verifySummary.total = aneOut.stripCount * aneIn.graph.nodes.size) :
    validateMultiStripDagHwx aneIn aneOut cm.hwx cm.info false = .ok () := by
  unfold finalizeAneCompile at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  have hAfter1 :
      (do
        if c.verifySummary.total == aneIn.graph.nodes.size then
          if aneIn.donations.isEmpty then
            validateDagHwx aneIn c.hwx c.info false
          else
            validateMultiDagHwx aneIn c.hwx c.info false
        else if a.stripAxis == 2 && a.stripCount > 1 &&
                c.verifySummary.total == a.stripCount * aneIn.graph.nodes.size then
          if aneIn.donations.isEmpty then
            validateStripDagHwx aneIn a c.hwx c.info false
          else
            validateMultiStripDagHwx aneIn a c.hwx c.info false
        pure (a, c)) = .ok (aneOut, cm) := by
    by_cases h1 : (c.verifySummary.total == 1) = true
    · simp only [h1, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := ex_bind_sd h
      obtain ⟨_, _, h⟩ := ex_bind_sd h
      exact h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      exact h
  have hPairEq : a = aneOut ∧ c = cm := by
    split at hAfter1
    · split at hAfter1 <;> (obtain ⟨_, _, hPure⟩ := ex_bind_sd hAfter1; cases hPure; exact ⟨rfl, rfl⟩)
    · split at hAfter1
      · split at hAfter1 <;> (obtain ⟨_, _, hPure⟩ := ex_bind_sd hAfter1; cases hPure; exact ⟨rfl, rfl⟩)
      · cases hAfter1; exact ⟨rfl, rfl⟩
  rcases hPairEq with ⟨rfl, rfl⟩
  have hNe : (c.verifySummary.total == aneIn.graph.nodes.size) = false := by
    rw [beq_eq_false_iff_ne]
    have hMulGt : aneIn.graph.nodes.size < a.stripCount * aneIn.graph.nodes.size := by
      have : 2 * aneIn.graph.nodes.size ≤ a.stripCount * aneIn.graph.nodes.size :=
        Nat.mul_le_mul_right _ hGt1
      omega
    omega
  have hCond : (a.stripAxis == 2 && a.stripCount > 1 &&
      c.verifySummary.total == a.stripCount * aneIn.graph.nodes.size) = true := by
    simp [hAxis, hGt1, htot]
  simp only [hNe, Bool.false_eq_true, ↓reduceIte, hCond, hDon] at hAfter1
  obtain ⟨_, hVal, hPure⟩ := ex_bind_sd hAfter1
  cases hPure
  exact hVal

/-- Soundness of `validateScratchDepDistFresh`: whenever `validateScratchDepDistFresh hwx info`
    succeeds and `verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps)`,
    `ScratchDepDistFresh fps` holds. -/
theorem validateScratchDepDistFresh_sound
    {hwx : ByteArray} {info : HwxInfo}
    {summary : TaskVerifySummary} {fps : Array VerifiedTaskFootprint}
    (hVal : validateScratchDepDistFresh hwx info = .ok ())
    (hFp : verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps)) :
    ScratchDepDistFresh fps := by
  unfold validateScratchDepDistFresh at hVal
  rw [hFp] at hVal
  simp only [bind, Except.bind] at hVal
  have hCheck : checkAllScratchDepDistFresh fps = true := by
    split at hVal
    · assumption
    · cases hVal
  intro i hi b hb hbRes hbWr p hp a ha haRes haPort haWr hOv
  have hiAll := List.all_eq_true.mp hCheck i (List.mem_range.mpr hi)
  have hbAll := List.all_eq_true.mp hiAll b hb
  unfold checkScratchReadDepDistFresh at hbAll
  have hbCond : (b.resource != .scratch || b.isWrite) = false := by
    rw [hbRes, hbWr]; rfl
  simp only [hbCond, Bool.false_eq_true, ↓reduceIte] at hbAll
  have hpAll := List.all_eq_true.mp hbAll p (List.mem_range.mpr hp)
  have haAll := List.all_eq_true.mp hpAll a ha
  have haCond : (a.resource == .scratch && a.port == .resDma && a.isWrite &&
      vIntervalsOverlap a.lo a.hi b.lo b.hi) = true := by
    rw [haRes, haPort, haWr, hOv]; rfl
  simp only [haCond, ↓reduceIte, Bool.and_eq_true] at haAll
  constructor
  · intro hbPort
    have h1 := haAll.1
    rw [hbPort] at h1
    simp only [show (DramAccessPort.src1Dma == DramAccessPort.src1Dma) = true from rfl,
      ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.2
  · intro hbPort
    have h2 := haAll.2
    rw [hbPort] at h2
    simp only [show (DramAccessPort.src2Dma == DramAccessPort.src2Dma) = true from rfl,
      ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h2
    exact h2.2

private theorem finalizeAneCompile_strict_sound
    {aneIn a aneOut : AneProgram} {c cm : CompiledMachineProgram}
    (h : finalizeAneCompile aneIn a c true = .ok (aneOut, cm)) :
    validateDonationsHwx aneIn cm = .ok () ∧
    validateScratchDepDistFresh cm.hwx cm.info = .ok () ∧
    validateNeMatmulKeepLive cm.hwx cm.info = .ok () ∧
    ((aneOut.stripCount = 1 ∧ validateMultiDagHwx aneIn cm.hwx cm.info true = .ok ()) ∨
     (aneOut.stripAxis = 2 ∧ aneOut.stripCount > 1 ∧
        validateMultiStripDagHwx aneIn aneOut cm.hwx cm.info true = .ok ()) ∨
     (aneOut.stripAxis = 3 ∧ aneOut.stripCount > 1 ∧
        validateWStripDagHwx aneIn aneOut cm.hwx cm.info true = .ok ())) := by
  unfold finalizeAneCompile at h
  simp only [↓reduceIte] at h
  have hAfter1 :
      (do
        validateDonationsHwx aneIn c
        validateScratchDepDistFresh c.hwx c.info
        validateNeMatmulKeepLive c.hwx c.info
        if a.stripCount == 1 then
          validateMultiDagHwx aneIn c.hwx c.info true
        else if a.stripAxis == 2 && a.stripCount > 1 then
          validateMultiStripDagHwx aneIn a c.hwx c.info true
        else if a.stripAxis == 3 && a.stripCount > 1 then
          validateWStripDagHwx aneIn a c.hwx c.info true
        else
          throw s!"strict-verified: unsupported strip/task configuration (stripAxis={a.stripAxis}, stripCount={a.stripCount}, total={c.verifySummary.total}, nodes={aneIn.graph.nodes.size})"
        pure (a, c)) = .ok (aneOut, cm) := by
    by_cases h1 : (c.verifySummary.total == 1) = true
    · simp only [h1, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := ex_bind_sd h
      obtain ⟨_, _, h⟩ := ex_bind_sd h
      exact h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      exact h
  obtain ⟨_, hDon, hAfter1⟩ := ex_bind_sd hAfter1
  obtain ⟨_, hDepFresh, hAfter1⟩ := ex_bind_sd hAfter1
  obtain ⟨_, hKeepLive, hAfter1⟩ := ex_bind_sd hAfter1
  by_cases h1 : (a.stripCount == 1) = true
  · simp only [h1, ↓reduceIte] at hAfter1
    obtain ⟨_, hVal, hPure⟩ := ex_bind_sd hAfter1
    cases hPure
    exact ⟨hDon, hDepFresh, hKeepLive, Or.inl ⟨beq_iff_eq.mp h1, hVal⟩⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hAfter1
    by_cases h2 : (a.stripAxis == 2 && decide (a.stripCount > 1)) = true
    · simp only [h2, ↓reduceIte] at hAfter1
      obtain ⟨_, hVal, hPure⟩ := ex_bind_sd hAfter1
      cases hPure
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
      exact ⟨hDon, hDepFresh, hKeepLive, Or.inr (Or.inl ⟨h2.1, h2.2, hVal⟩)⟩
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hAfter1
      by_cases h3 : (a.stripAxis == 3 && decide (a.stripCount > 1)) = true
      · simp only [h3, ↓reduceIte] at hAfter1
        obtain ⟨_, hVal, hPure⟩ := ex_bind_sd hAfter1
        cases hPure
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h3
        exact ⟨hDon, hDepFresh, hKeepLive, Or.inr (Or.inr ⟨h3.1, h3.2, hVal⟩)⟩
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hAfter1
        obtain ⟨_, hE, _⟩ := ex_bind_sd hAfter1
        cases hE

/-- Fail-closed gate: every `.ok (aneOut, cm)` returned by `compileAneProgram aneIn ... true`
    has passed `validateDonationsHwx`, `validateScratchDepDistFresh`, `validateNeMatmulKeepLive`,
    AND one of the three strict multi-output validators (`validateMultiDagHwx`,
    `validateMultiStripDagHwx`, or `validateWStripDagHwx`). -/
theorem compileAneProgram_strict_validated
    (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram)
    (h : compileAneProgram aneIn stripMode allowW true = .ok (aneOut, cm)) :
    validateDonationsHwx aneIn cm = .ok () ∧
    validateScratchDepDistFresh cm.hwx cm.info = .ok () ∧
    validateNeMatmulKeepLive cm.hwx cm.info = .ok () ∧
    ((aneOut.stripCount = 1 ∧ validateMultiDagHwx aneIn cm.hwx cm.info true = .ok ()) ∨
     (aneOut.stripAxis = 2 ∧ aneOut.stripCount > 1 ∧
        validateMultiStripDagHwx aneIn aneOut cm.hwx cm.info true = .ok ()) ∨
     (aneOut.stripAxis = 3 ∧ aneOut.stripCount > 1 ∧
        validateWStripDagHwx aneIn aneOut cm.hwx cm.info true = .ok ())) := by
  unfold compileAneProgram at h
  obtain ⟨aneSplit, _, h⟩ := ex_bind_sd h
  cases stripMode with
  | off =>
    obtain ⟨_, _, h⟩ := ex_bind_sd h
    obtain ⟨_, _, h⟩ := ex_bind_sd h
    exact finalizeAneCompile_strict_sound h
  | fixed hOut =>
    obtain ⟨_, _, h⟩ := ex_bind_sd h
    obtain ⟨_, _, h⟩ := ex_bind_sd h
    obtain ⟨_, _, h⟩ := ex_bind_sd h
    exact finalizeAneCompile_strict_sound h
  | auto =>
    dsimp only at h
    repeat
      first
        | exact finalizeAneCompile_strict_sound h
        | (cases h; exact finalizeAneCompile_strict_sound ‹_›)
        | (obtain ⟨_, _, h⟩ := ex_bind_sd h)
        | split at h

/-- Every H-stripped `.ok (aneOut, cm)` returned by `compileAneProgram aneIn`
    (`aneOut.stripAxis = 2`, `aneOut.stripCount > 1`, `total = stripCount * nodes.size`,
    `0 < nodes.size`) has passed `validateStripDagHwx`. -/
theorem compileAneProgram_strip_validated
    (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram)
    (h : compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm))
    (hAxis : aneOut.stripAxis = 2)
    (hGt1 : aneOut.stripCount > 1)
    (hNodesPos : 0 < aneIn.graph.nodes.size)
    (htot : cm.verifySummary.total = aneOut.stripCount * aneIn.graph.nodes.size) :
    validateStripDagHwx aneIn aneOut cm.hwx cm.info = .ok () := by
  unfold compileAneProgram at h
  obtain ⟨aneSplit, _, h⟩ := ex_bind_sd h
  cases stripMode with
  | off =>
    obtain ⟨_, _, h⟩ := ex_bind_sd h
    obtain ⟨_, _, h⟩ := ex_bind_sd h
    exact finalizeAneCompile_strip_sound h hAxis hGt1 hNodesPos htot
  | fixed hOut =>
    obtain ⟨_, _, h⟩ := ex_bind_sd h
    obtain ⟨_, _, h⟩ := ex_bind_sd h
    obtain ⟨_, _, h⟩ := ex_bind_sd h
    exact finalizeAneCompile_strip_sound h hAxis hGt1 hNodesPos htot
  | auto =>
    dsimp only at h
    repeat
      first
        | exact finalizeAneCompile_strip_sound h hAxis hGt1 hNodesPos htot
        | (cases h; exact finalizeAneCompile_strip_sound ‹_› hAxis hGt1 hNodesPos htot)
        | (obtain ⟨_, _, h⟩ := ex_bind_sd h)
        | split at h

/-- Every H-stripped donated `.ok (aneOut, cm)` returned by `compileAneProgram aneIn`
    (`aneIn.donations.isEmpty = false`) has passed `validateMultiStripDagHwx`. -/
theorem compileAneProgram_multi_strip_nonStrict_validated
    (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram)
    (h : compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm))
    (hDon : aneIn.donations.isEmpty = false)
    (hAxis : aneOut.stripAxis = 2)
    (hGt1 : aneOut.stripCount > 1)
    (hNodesPos : 0 < aneIn.graph.nodes.size)
    (htot : cm.verifySummary.total = aneOut.stripCount * aneIn.graph.nodes.size) :
    validateMultiStripDagHwx aneIn aneOut cm.hwx cm.info false = .ok () := by
  unfold compileAneProgram at h
  obtain ⟨aneSplit, _, h⟩ := ex_bind_sd h
  cases stripMode with
  | off =>
    obtain ⟨_, _, h⟩ := ex_bind_sd h
    obtain ⟨_, _, h⟩ := ex_bind_sd h
    exact finalizeAneCompile_multi_strip_nonStrict_sound h hDon hAxis hGt1 hNodesPos htot
  | fixed hOut =>
    obtain ⟨_, _, h⟩ := ex_bind_sd h
    obtain ⟨_, _, h⟩ := ex_bind_sd h
    obtain ⟨_, _, h⟩ := ex_bind_sd h
    exact finalizeAneCompile_multi_strip_nonStrict_sound h hDon hAxis hGt1 hNodesPos htot
  | auto =>
    dsimp only at h
    repeat
      first
        | exact finalizeAneCompile_multi_strip_nonStrict_sound h hDon hAxis hGt1 hNodesPos htot
        | (cases h; exact finalizeAneCompile_multi_strip_nonStrict_sound ‹_› hDon hAxis hGt1 hNodesPos htot)
        | (obtain ⟨_, _, h⟩ := ex_bind_sd h)
        | split at h

private theorem dagAneProgram_nodes_pos {aneIn : AneProgram} (h : DagAneProgram aneIn) :
    0 < aneIn.graph.nodes.size := by
  cases hE : extractDagAne? aneIn with
  | none => simp [DagAneProgram, hE] at h
  | some desc =>
    unfold extractDagAne? at hE
    split at hE
    · cases hE
    · split at hE
      · cases hE
      · rename_i hsz
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hsz
        omega

private theorem multiDagAneProgram_nodes_pos {aneIn : AneProgram} (h : MultiDagAneProgram aneIn) :
    0 < aneIn.graph.nodes.size := by
  cases hE : extractMultiDagAne? aneIn with
  | none => simp [MultiDagAneProgram, hE] at h
  | some desc =>
    unfold extractMultiDagAne? at hE
    split at hE
    · cases hE
    · rename_i hsz
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hsz
      omega

/-- End-to-end soundness of C2's `compileAneProgram` with Spatial H-Strip Splitting
    (`StripMode.off`, `StripMode.fixed`, `StripMode.auto`, `stripAxis = 2`, `stripCount ≥ 1`). -/
theorem backend_strip_dag_sound : Vane.Spec.S_c2_strip_dag := by
  intro aneIn stripMode allowW aneOut cm hComp hAxis hGe1 htot hDag xs
  by_cases h1 : aneOut.stripCount = 1
  · have htot1 : cm.verifySummary.total = aneIn.graph.nodes.size := by
      rw [h1, Nat.one_mul] at htot; exact htot
    exact backend_dag_sound aneIn stripMode allowW aneOut cm hComp htot1 hDag xs
  · have hGt1 : aneOut.stripCount > 1 := by omega
    have hPos : 0 < aneIn.graph.nodes.size := dagAneProgram_nodes_pos hDag
    exact validateStripDagHwx_sound aneIn aneOut cm.hwx cm.info
      (compileAneProgram_strip_validated aneIn stripMode allowW aneOut cm hComp hAxis hGt1 hPos htot)
      hDag xs

/-- Unfolded monomorphic form of `backend_strip_dag_sound` (registered in `Test/Audit.lean`). -/
theorem s_c2_strip_dag_unfolded :
    ∀ (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
      (aneOut : AneProgram) (cm : CompiledMachineProgram),
      compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm) →
      aneOut.stripAxis = 2 →
      aneOut.stripCount ≥ 1 →
      cm.verifySummary.total = aneOut.stripCount * aneIn.graph.nodes.size →
      (h : DagAneProgram aneIn) →
      ∀ (xs : DagAneInputs aneIn h),
        ∃ y, Machine.runProgram cm.hwx cm.info (dagAneInputSurfaces aneIn h xs) = .ok #[y] ∧
          ∀ (ch : Fin (dagAneOutDims aneIn h).c) (r : Fin (dagAneOutDims aneIn h).h)
            (col : Fin (dagAneOutDims aneIn h).w),
            elem (dagAneOutDims aneIn h) y ch r col = some (dagAneSem aneIn h xs ch r col) :=
  backend_strip_dag_sound

private theorem e2e_core_to_hwx_strip_donated_aux
    (g2 : SSAGraph CoreOp) (opts : LayoutSelectOptions)
    (stripMode : StripMode) (allowW : Bool)
    (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram)
    (summary : TaskVerifySummary) (fps : Array VerifiedTaskFootprint)
    (hCore : CoreDagGraph g2)
    (hLower : lowerCoreToAne g2 opts = .ok aneProg)
    (hComp : compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm))
    (hAxis : aneOut.stripAxis = 2) (hGe1 : aneOut.stripCount ≥ 1)
    (hTot : cm.verifySummary.total = aneOut.stripCount * aneProg.graph.nodes.size)
    (hFp : verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps))
    (hDon : aneProg.donations.isEmpty = false)
    (env : Env UInt16) (yCore : TensorVal UInt16)
    (hev2 : evalGraphOutputs coreFp16Sem g2 env = some [yCore]) :
    ∃ (inSurfs : Array (Machine.Surface UInt16)) (yHwx : Machine.Surface UInt16),
      coreInputSurfaces g2 hCore env = some inSurfs ∧
      (∀ (tr : List MicroOp) (stEnd : ConcState),
        ConcTrace fps initConcState tr stEnd →
        allDone fps.size stEnd →
        runProgramConcurrent cm.hwx cm.info inSurfs tr = .ok #[yHwx]) ∧
      ∃ (hsh : yCore.shape = [1, (coreDagOutDims g2 hCore).c, (coreDagOutDims g2 hCore).h, (coreDagOutDims g2 hCore).w]),
        ∀ (ch : Fin (coreDagOutDims g2 hCore).c)
          (r : Fin (coreDagOutDims g2 hCore).h)
          (col : Fin (coreDagOutDims g2 hCore).w),
          elem (coreDagOutDims g2 hCore) yHwx ch r col =
            some (yCore.data ⟨flatIdx4D (coreDagOutDims g2 hCore) ch.val r.val col.val,
              hsh ▸ flatIdx4D_lt (coreDagOutDims g2 hCore) ch r col⟩) := by
  have hExtCore : extractCoreDag? g2 = some (coreDagDesc g2 hCore) := (Option.some_get hCore).symm
  have hExtMultiCore := extractCoreDag_to_multi hExtCore
  have hMultiCore : MultiCoreDagGraph g2 := by simp [MultiCoreDagGraph, hExtMultiCore]
  have hMultiCoreDesc : multiCoreDagDesc g2 hMultiCore = {
      inputs := (coreDagDesc g2 hCore).inputs
      nodes := (coreDagDesc g2 hCore).nodes
      outputs := #[{ id := (coreDagDesc g2 hCore).outId, dims := (coreDagDesc g2 hCore).outDims }]
    } := by
    unfold multiCoreDagDesc; simp [hExtMultiCore]
  obtain ⟨hMultiDag, hOutSz, hDims, hLow⟩ := lowerCoreToAne_multi_sound g2 opts aneProg hMultiCore hLower
  obtain ⟨xs, _, hSurfs, _, hOutAll⟩ := hLow env [yCore] hev2
  have hExtMultiAne : extractMultiDagAne? aneProg = some (multiDagAneDesc aneProg hMultiDag) :=
    (Option.some_get hMultiDag).symm
  have hRunPair : ∃ yHwx,
      Machine.runProgram cm.hwx cm.info ((multiDagAneDesc aneProg hMultiDag).inputSurfaces xs) = .ok #[yHwx] ∧
      ∀ (oi : Fin (multiDagAneDesc aneProg hMultiDag).outputs.size)
        (ch : Fin (multiDagAneDesc aneProg hMultiDag).outputs[oi].dims.c)
        (r : Fin (multiDagAneDesc aneProg hMultiDag).outputs[oi].dims.h)
        (col : Fin (multiDagAneDesc aneProg hMultiDag).outputs[oi].dims.w),
        elemAt (multiDagAneDesc aneProg hMultiDag).outputs[oi].dims
          (packedOutOffset (multiDagAneDesc aneProg hMultiDag).outputs oi.val) yHwx ch r col =
          some ((multiDagAneDesc aneProg hMultiDag).eval (extractMultiDagAne_valid hExtMultiAne) xs oi ch r col) := by
    by_cases h1 : aneOut.stripCount = 1
    · have htot1 : cm.verifySummary.total = aneProg.graph.nodes.size := by
        rw [h1, Nat.one_mul] at hTot; exact hTot
      have hVal := compileAneProgram_multi_dag_nonStrict_validated aneProg stripMode allowW aneOut cm hComp hDon htot1
      exact validateMultiDagHwx_sound aneProg cm.hwx cm.info false
        (multiDagAneDesc aneProg hMultiDag) hExtMultiAne hVal xs
    · have hGt1 : aneOut.stripCount > 1 := by omega
      have hPos : 0 < aneProg.graph.nodes.size := multiDagAneProgram_nodes_pos hMultiDag
      have hVal := compileAneProgram_multi_strip_nonStrict_validated aneProg stripMode allowW aneOut cm
        hComp hDon hAxis hGt1 hPos hTot
      exact validateMultiStripDagHwx_sound aneProg aneOut cm.hwx cm.info false
        (multiDagAneDesc aneProg hMultiDag) hExtMultiAne hVal xs
  obtain ⟨yHwx, hRun, hHwxEq⟩ := hRunPair
  have h0Lt : 0 < (multiCoreDagOuts g2 hMultiCore).size := by
    simp [multiCoreDagOuts, hMultiCoreDesc]
  have hOutSpec0 : (multiCoreDagOuts g2 hMultiCore)[0]'h0Lt =
      { id := (coreDagDesc g2 hCore).outId, dims := (coreDagDesc g2 hCore).outDims } := by
    simp [multiCoreDagOuts, hMultiCoreDesc]
  have hDim0 : ((multiDagAneDesc aneProg hMultiDag).outputs[0]'(hOutSz.symm ▸ h0Lt)).dims =
      coreDagOutDims g2 hCore := by
    have hD0 := hDims ⟨0, h0Lt⟩
    simpa [coreDagOutDims, hOutSpec0] using hD0
  have hMC : multiCoreInputSurfaces g2 hMultiCore env = coreInputSurfaces g2 hCore env := by
    unfold multiCoreInputSurfaces coreInputSurfaces; rw [hMultiCoreDesc]
  rw [hMC] at hSurfs
  obtain ⟨hsh0, hElem0⟩ := hOutAll ⟨0, h0Lt⟩
  have hsh : yCore.shape =
      [1, (coreDagOutDims g2 hCore).c, (coreDagOutDims g2 hCore).h, (coreDagOutDims g2 hCore).w] := by
    simpa [coreDagOutDims, hOutSpec0] using hsh0
  refine ⟨(multiDagAneDesc aneProg hMultiDag).inputSurfaces xs, yHwx, hSurfs, ?_, hsh, ?_⟩
  · intro tr stEnd hTr hDone
    exact runProgramConcurrent_eq_runProgram cm.hwx cm.info summary fps
      ((multiDagAneDesc aneProg hMultiDag).inputSurfaces xs) #[yHwx] hFp hRun tr stEnd hTr hDone
  · intro ch r col
    let oiA : Fin (multiDagAneDesc aneProg hMultiDag).outputs.size := ⟨0, hOutSz.symm ▸ h0Lt⟩
    have hDimOi : (multiDagAneDesc aneProg hMultiDag).outputs[oiA].dims = coreDagOutDims g2 hCore := by
      simpa [oiA] using hDim0
    have h1 := hHwxEq oiA ⟨ch.val, by rw [hDimOi]; exact ch.isLt⟩
      ⟨r.val, by rw [hDimOi]; exact r.isLt⟩ ⟨col.val, by rw [hDimOi]; exact col.isLt⟩
    rw [packedOutOffset_zero, elemAt_zero_eq_elem] at h1
    have h2 := hElem0 ⟨ch.val, by simpa [hOutSpec0, coreDagOutDims] using ch.isLt⟩
      ⟨r.val, by simpa [hOutSpec0, coreDagOutDims] using r.isLt⟩
      ⟨col.val, by simpa [hOutSpec0, coreDagOutDims] using col.isLt⟩
    have hEvalEq : (multiDagAneDesc aneProg hMultiDag).eval (extractMultiDagAne_valid hExtMultiAne) xs oiA
        ⟨ch.val, by rw [hDimOi]; exact ch.isLt⟩ ⟨r.val, by rw [hDimOi]; exact r.isLt⟩
        ⟨col.val, by rw [hDimOi]; exact col.isLt⟩ =
        yCore.data ⟨flatIdx4D (coreDagOutDims g2 hCore) ch.val r.val col.val,
          hsh ▸ flatIdx4D_lt (coreDagOutDims g2 hCore) ch r col⟩ := by
      simpa [oiA, hOutSpec0, coreDagOutDims] using h2
    rw [hEvalEq] at h1
    have hElemEq : elem (coreDagOutDims g2 hCore) yHwx ch r col =
        elem (multiDagAneDesc aneProg hMultiDag).outputs[oiA].dims yHwx
          ⟨ch.val, by rw [hDimOi]; exact ch.isLt⟩ ⟨r.val, by rw [hDimOi]; exact r.isLt⟩
          ⟨col.val, by rw [hDimOi]; exact col.isLt⟩ := by
      unfold elem; dsimp only [oiA]
      let cv := ch.val; let rv := r.val; let colv := col.val
      change yHwx.getD (surfOffset (coreDagOutDims g2 hCore) cv rv colv / 2) none =
        yHwx.getD (surfOffset (multiDagAneDesc aneProg hMultiDag).outputs[oiA].dims cv rv colv / 2) none
      rw [hDimOi]
    rw [hElemEq, h1]

/-- Unbroken end-to-end CoreIR → CoreFuse → LayoutSelect → compileAneProgram (with Spatial H-Strip
    Splitting) → concrete 4-micro-op concurrent HWX execution soundness. -/
theorem e2e_core_to_hwx_strip_concurrent_sound : Vane.Spec.S_e2e_core_to_hwx_strip_concurrent := by
  intro g0 fuel opts stripMode allowW aneProg aneOut cm hwf0 g2 hCore hLower hComp hAxis hGe1 hTot
  obtain ⟨summary, fps, hFp, hSz, _, _, _⟩ :=
    compileAneProgram_verifyFootprints aneProg stripMode allowW aneOut cm false hComp
  refine ⟨summary, fps, hFp, hSz, ?_⟩
  intro env yCore hEval0
  let g_dce := dce g0
  have hwf_dce : WellFormed g_dce := wellFormed_dce g0 hwf0
  have hev_dce : evalGraphOutputs coreFp16Sem g_dce env = some [yCore] :=
    evalGraph_dce coreFp16Sem g0 hwf0 env [yCore] hEval0
  let g1 := viewSimplify g_dce fuel
  have hvs := evalGraph_viewSimplify coreFp16Sem coreFp16Sem_viewLaw fuel
  have hev2 : evalGraphOutputs coreFp16Sem g2 env = some [yCore] :=
    hvs.2 g_dce hwf_dce env [yCore] hev_dce
  cases hDon : aneProg.donations.isEmpty with
  | true =>
    obtain ⟨hDag, hDim, hLow⟩ := lowerCoreToAne_sound g2 opts aneProg hCore hLower hDon
    obtain ⟨xs, hsh, hSurfs, hDagEq⟩ := hLow env yCore hev2
    obtain ⟨yHwx, hRun, hHwxEq⟩ :=
      backend_strip_dag_sound aneProg stripMode allowW aneOut cm hComp hAxis hGe1 hTot hDag xs
    refine ⟨dagAneInputSurfaces aneProg hDag xs, yHwx, hSurfs, ?_, hsh, ?_⟩
    · intro tr stEnd hTr hDone
      exact runProgramConcurrent_eq_runProgram cm.hwx cm.info summary fps
        (dagAneInputSurfaces aneProg hDag xs) #[yHwx] hFp hRun tr stEnd hTr hDone
    · intro ch r col
      have h1 := hHwxEq ⟨ch.val, hDim.symm ▸ ch.isLt⟩ ⟨r.val, hDim.symm ▸ r.isLt⟩
        ⟨col.val, hDim.symm ▸ col.isLt⟩
      have h2 := hDagEq ⟨ch.val, hDim.symm ▸ ch.isLt⟩ ⟨r.val, hDim.symm ▸ r.isLt⟩
        ⟨col.val, hDim.symm ▸ col.isLt⟩
      rw [h2] at h1
      have hElemEq : elem (coreDagOutDims g2 hCore) yHwx ch r col =
          elem (dagAneOutDims aneProg hDag) yHwx ⟨ch.val, hDim.symm ▸ ch.isLt⟩
            ⟨r.val, hDim.symm ▸ r.isLt⟩ ⟨col.val, hDim.symm ▸ col.isLt⟩ := by
        unfold elem; dsimp only; rw [hDim]
      rw [hElemEq, h1]
  | false =>
    exact e2e_core_to_hwx_strip_donated_aux g2 opts stripMode allowW aneProg aneOut cm
      summary fps hCore hLower hComp hAxis hGe1 hTot hFp hDon env yCore hev2

/-- Unfolded monomorphic form of `e2e_core_to_hwx_strip_concurrent_sound`
    (registered in `Test/Audit.lean`). -/
theorem s_e2e_core_to_hwx_strip_concurrent_unfolded :
    ∀ (g0 : SSAGraph CoreOp) (fuel : Nat) (opts : LayoutSelectOptions)
      (stripMode : StripMode) (allowW : Bool)
      (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram),
      WellFormed g0 →
      let g2 := viewSimplify (dce g0) fuel
      (hCore : CoreDagGraph g2) →
      lowerCoreToAne g2 opts = .ok aneProg →
      compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm) →
      aneOut.stripAxis = 2 →
      aneOut.stripCount ≥ 1 →
      cm.verifySummary.total = aneOut.stripCount * aneProg.graph.nodes.size →
      ∃ (summary : TaskVerifySummary) (fps : Array VerifiedTaskFootprint),
        verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
        fps.size = cm.verifySummary.total ∧
        ∀ (env : Env UInt16) (yCore : TensorVal UInt16),
          evalGraphOutputs coreFp16Sem g0 env = some [yCore] →
          ∃ (inSurfs : Array (Machine.Surface UInt16)) (yHwx : Machine.Surface UInt16),
            coreInputSurfaces g2 hCore env = some inSurfs ∧
            (∀ (tr : List MicroOp) (stEnd : ConcState),
              ConcTrace fps initConcState tr stEnd →
              allDone fps.size stEnd →
              runProgramConcurrent cm.hwx cm.info inSurfs tr = .ok #[yHwx]) ∧
            ∃ (hsh : yCore.shape = [1, (coreDagOutDims g2 hCore).c, (coreDagOutDims g2 hCore).h, (coreDagOutDims g2 hCore).w]),
              ∀ (ch : Fin (coreDagOutDims g2 hCore).c)
                (r : Fin (coreDagOutDims g2 hCore).h)
                (col : Fin (coreDagOutDims g2 hCore).w),
                elem (coreDagOutDims g2 hCore) yHwx ch r col =
                  some (yCore.data ⟨flatIdx4D (coreDagOutDims g2 hCore) ch.val r.val col.val,
                    hsh ▸ flatIdx4D_lt (coreDagOutDims g2 hCore) ch r col⟩) :=
  e2e_core_to_hwx_strip_concurrent_sound

private theorem packedOutOffset_congr_dims
    {outs1 outs2 : Array DagAneOutput}
    (hSz : outs1.size = outs2.size)
    (hDims : ∀ i : Fin outs2.size, (outs1[i.val]'(hSz.symm ▸ i.isLt)).dims = outs2[i].dims) :
    ∀ k, k ≤ outs2.size → packedOutOffset outs1 k = packedOutOffset outs2 k := by
  intro k hk
  induction k with
  | zero => rw [packedOutOffset_zero, packedOutOffset_zero]
  | succ m ih =>
    rw [packedOutOffset_succ (by omega), packedOutOffset_succ (by omega),
        ih (by omega), hDims ⟨m, by omega⟩]
    simp only [Fin.getElem_fin]

private theorem strict_donated_cellNone
    {aneProg : AneProgram} {desc : MultiDagAneDesc}
    {hwx : ByteArray} {info : HwxInfo} {machineDonations : Array (Nat × Nat)}
    {summary : TaskVerifySummary} {fps : Array VerifiedTaskFootprint}
    {xs : desc.Inputs} {yHwx : Machine.Surface UInt16}
    (hDesc : extractMultiDagAne? aneProg = some desc)
    (hDon : validateDonationsHwxRaw aneProg hwx info machineDonations = .ok ())
    (hFp : verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps))
    (hElems : ∀ (oi : Fin desc.outputs.size)
      (ch : Fin desc.outputs[oi].dims.c) (r : Fin desc.outputs[oi].dims.h) (col : Fin desc.outputs[oi].dims.w),
      elemAt desc.outputs[oi].dims (packedOutOffset desc.outputs oi.val) yHwx ch r col =
        some (desc.eval (extractMultiDagAne_valid hDesc) xs oi ch r col)) :
    ∀ inIdx outIdx, (inIdx, outIdx) ∈ aneProg.donations.toList →
      ∀ idx, yHwx.getD idx none = none →
        (desc.inputSurfaces xs)[inIdx]!.getD idx none = none := by
  intro inIdx outIdx hMem idx hNone
  rcases validateDonationsHwxRaw_elim hDon hFp with ⟨hEmpty, _⟩ | hSingle
  · simp [hEmpty] at hMem
  · rcases hSingle with ⟨desc', inIdx', hDesc', _, hDonList, _, _, _,
      _, hinD', _, houtD', _, hDimsEq, _⟩
    rw [hDesc] at hDesc'; cases hDesc'
    rw [hDonList, List.mem_singleton, Prod.mk.injEq] at hMem
    rcases hMem with ⟨rfl, rfl⟩
    have hSurfAt : (desc.inputSurfaces xs)[inIdx]! = surfaceOf desc.inputs[inIdx].dims (xs ⟨inIdx, hinD'⟩) := by
      simp [MultiDagAneDesc.inputSurfaces, getElem!_pos, hinD']
    rw [hSurfAt]
    have hDef : ∀ (ch : Fin desc.outputs[0].dims.c) (r : Fin desc.outputs[0].dims.h)
        (col : Fin desc.outputs[0].dims.w), (elem desc.outputs[0].dims yHwx ch r col).isSome = true := by
      intro ch r col
      have hE := hElems ⟨0, houtD'⟩ ch r col
      rw [packedOutOffset_zero, elemAt_zero_eq_elem] at hE
      exact Option.isSome_iff_exists.mpr ⟨_, hE⟩
    have hDefIn : ∀ (ch : Fin desc.inputs[inIdx].dims.c) (r : Fin desc.inputs[inIdx].dims.h)
        (col : Fin desc.inputs[inIdx].dims.w),
        (elem desc.inputs[inIdx].dims yHwx ch r col).isSome = true := by
      rw [hDimsEq]; exact hDef
    exact surfaceOf_none_outside_defined (xs ⟨inIdx, hinD'⟩) hDefIn idx hNone

private theorem e2e_strict_core_pipeline
    {g0 : SSAGraph CoreOp} {fuel : Nat} {env : Env UInt16} {ysCore : List (TensorVal UInt16)}
    (hwf0 : WellFormed g0)
    (hEval0 : evalGraphOutputs coreFp16Sem g0 env = some ysCore) :
    evalGraphOutputs coreFp16Sem (viewSimplify (dce g0) fuel) env = some ysCore := by
  let g_dce := dce g0
  have hwf_dce : WellFormed g_dce := wellFormed_dce g0 hwf0
  have hev_dce : evalGraphOutputs coreFp16Sem g_dce env = some ysCore :=
    evalGraph_dce coreFp16Sem g0 hwf0 env ysCore hEval0
  have hvs := evalGraph_viewSimplify coreFp16Sem coreFp16Sem_viewLaw fuel
  exact hvs.2 g_dce hwf_dce env ysCore hev_dce

private theorem e2e_strict_map_outputs
    {g2 : SSAGraph CoreOp} {aneProg : AneProgram}
    {hCore : MultiCoreDagGraph g2} {hDag : MultiDagAneProgram aneProg}
    {ysCore : List (TensorVal UInt16)}
    {xs : (multiDagAneDesc aneProg hDag).Inputs} {yHwx : Machine.Surface UInt16}
    (hExtA : extractMultiDagAne? aneProg = some (multiDagAneDesc aneProg hDag))
    (hOutSz : (multiDagAneDesc aneProg hDag).outputs.size = (multiCoreDagOuts g2 hCore).size)
    (hDims : ∀ oi : Fin (multiCoreDagOuts g2 hCore).size,
      ((multiDagAneDesc aneProg hDag).outputs[oi.val]'(hOutSz.symm ▸ oi.isLt)).dims =
        (multiCoreDagOuts g2 hCore)[oi].dims)
    (hLen : ysCore.length = (multiCoreDagOuts g2 hCore).size)
    (hHwxEq : ∀ (oi : Fin (multiDagAneDesc aneProg hDag).outputs.size)
      (ch : Fin (multiDagAneDesc aneProg hDag).outputs[oi].dims.c)
      (r : Fin (multiDagAneDesc aneProg hDag).outputs[oi].dims.h)
      (col : Fin (multiDagAneDesc aneProg hDag).outputs[oi].dims.w),
      elemAt (multiDagAneDesc aneProg hDag).outputs[oi].dims
        (packedOutOffset (multiDagAneDesc aneProg hDag).outputs oi.val) yHwx ch r col =
        some ((multiDagAneDesc aneProg hDag).eval (extractMultiDagAne_valid hExtA) xs oi ch r col))
    (hOutAll : ∀ oi : Fin (multiCoreDagOuts g2 hCore).size,
      let outSpec := (multiCoreDagOuts g2 hCore)[oi]
      let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
      ∃ (hsh : yCore.shape = [1, outSpec.dims.c, outSpec.dims.h, outSpec.dims.w]),
        ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
          (multiDagAneDesc aneProg hDag).eval (multiDagAneDesc_valid aneProg hDag) xs
            ⟨oi.val, hOutSz.symm ▸ oi.isLt⟩
            ⟨ch.val, (hDims oi).symm ▸ ch.isLt⟩
            ⟨r.val, (hDims oi).symm ▸ r.isLt⟩
            ⟨col.val, (hDims oi).symm ▸ col.isLt⟩ =
          yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
            hsh ▸ flatIdx4D_lt outSpec.dims ch r col⟩) :
    ∀ (oi : Fin (multiCoreDagOuts g2 hCore).size),
      let outSpec := (multiCoreDagOuts g2 hCore)[oi]
      let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
      let byteOff := packedOutOffset (multiCoreDagOuts g2 hCore) oi.val
      ∃ (hsh : yCore.shape = [1, outSpec.dims.c, outSpec.dims.h, outSpec.dims.w]),
        ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
          elemAt outSpec.dims byteOff yHwx ch r col =
            some (yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
              hsh ▸ flatIdx4D_lt outSpec.dims ch r col⟩) := by
  intro oi
  obtain ⟨hsh, hCoreElem⟩ := hOutAll oi
  refine ⟨hsh, fun ch r col => ?_⟩
  let aDesc := multiDagAneDesc aneProg hDag
  let oiA : Fin aDesc.outputs.size := ⟨oi.val, hOutSz.symm ▸ oi.isLt⟩
  have hDimOi : aDesc.outputs[oiA].dims = (multiCoreDagOuts g2 hCore)[oi].dims := by
    simpa [aDesc, oiA] using hDims oi
  have h1 := hHwxEq oiA ⟨ch.val, by rw [hDimOi]; exact ch.isLt⟩
    ⟨r.val, by rw [hDimOi]; exact r.isLt⟩ ⟨col.val, by rw [hDimOi]; exact col.isLt⟩
  have h2 := hCoreElem ch r col
  have hEvalEq : aDesc.eval (extractMultiDagAne_valid hExtA) xs oiA
      ⟨ch.val, by rw [hDimOi]; exact ch.isLt⟩ ⟨r.val, by rw [hDimOi]; exact r.isLt⟩
      ⟨col.val, by rw [hDimOi]; exact col.isLt⟩ =
      (ysCore[oi.val]'(hLen.symm ▸ oi.isLt)).data
        ⟨flatIdx4D (multiCoreDagOuts g2 hCore)[oi].dims ch.val r.val col.val,
          hsh ▸ flatIdx4D_lt (multiCoreDagOuts g2 hCore)[oi].dims ch r col⟩ := by
    simpa [aDesc, oiA] using h2
  rw [hEvalEq] at h1
  have hOffEq : packedOutOffset aDesc.outputs oi.val =
      packedOutOffset (multiCoreDagOuts g2 hCore) oi.val :=
    packedOutOffset_congr_dims hOutSz hDims oi.val (by omega)
  have hElemEq : elemAt (multiCoreDagOuts g2 hCore)[oi].dims
      (packedOutOffset (multiCoreDagOuts g2 hCore) oi.val) yHwx ch r col =
      elemAt aDesc.outputs[oiA].dims (packedOutOffset aDesc.outputs oiA.val) yHwx
        ⟨ch.val, by rw [hDimOi]; exact ch.isLt⟩ ⟨r.val, by rw [hDimOi]; exact r.isLt⟩
        ⟨col.val, by rw [hDimOi]; exact col.isLt⟩ := by
    unfold elemAt; dsimp only [oiA]
    let cv := ch.val; let rv := r.val; let colv := col.val
    change yHwx.getD ((packedOutOffset (multiCoreDagOuts g2 hCore) oi.val +
        surfOffset (multiCoreDagOuts g2 hCore)[oi].dims cv rv colv) / 2) none =
      yHwx.getD ((packedOutOffset aDesc.outputs oi.val +
        surfOffset aDesc.outputs[oiA].dims cv rv colv) / 2) none
    rw [hDimOi, hOffEq]
  rw [hElemEq, h1]

private theorem e2e_strict_run_dispatch
    {aneProg aneOut : AneProgram} {cm : CompiledMachineProgram}
    {desc : MultiDagAneDesc} {xs : desc.Inputs}
    (hExt : extractMultiDagAne? aneProg = some desc)
    (hBranch :
      (aneOut.stripCount = 1 ∧ validateMultiDagHwx aneProg cm.hwx cm.info true = .ok ()) ∨
      (aneOut.stripAxis = 2 ∧ aneOut.stripCount > 1 ∧
        validateMultiStripDagHwx aneProg aneOut cm.hwx cm.info true = .ok ()) ∨
      (aneOut.stripAxis = 3 ∧ aneOut.stripCount > 1 ∧
        validateWStripDagHwx aneProg aneOut cm.hwx cm.info true = .ok ()))
    (hNonNaN : aneOut.stripAxis = 3 →
      ∀ (ii : Fin desc.inputs.size) (ch : Fin desc.inputs[ii].dims.c)
        (r : Fin desc.inputs[ii].dims.h) (col : Fin desc.inputs[ii].dims.w),
        isF16NaN (xs ii ch r col) = false) :
    ∃ yHwx,
      Machine.runProgram cm.hwx cm.info (desc.inputSurfaces xs) = .ok #[yHwx] ∧
      ∀ (oi : Fin desc.outputs.size) (ch : Fin desc.outputs[oi].dims.c)
        (r : Fin desc.outputs[oi].dims.h) (col : Fin desc.outputs[oi].dims.w),
        elemAt desc.outputs[oi].dims (packedOutOffset desc.outputs oi.val) yHwx ch r col =
          some (desc.eval (extractMultiDagAne_valid hExt) xs oi ch r col) := by
  rcases hBranch with ⟨_, hMultiVal⟩ | ⟨_, _, hStripVal⟩ | ⟨hAxis3, _, hWStripVal⟩
  · exact validateMultiDagHwx_sound aneProg cm.hwx cm.info true desc hExt hMultiVal xs
  · exact validateMultiStripDagHwx_sound aneProg aneOut cm.hwx cm.info true desc hExt hStripVal xs
  · exact validateWStripDagHwx_sound aneProg aneOut cm.hwx cm.info true desc hExt hWStripVal xs
      (hNonNaN hAxis3)

private theorem e2e_strict_verified_concurrent_aux
    (g0 g2 : SSAGraph CoreOp) (fuel : Nat) (opts : LayoutSelectOptions)
    (stripMode : StripMode) (allowW : Bool)
    (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram)
    (hwf0 : WellFormed g0) (hStrict : opts.strictVerified = true)
    (hg2 : g2 = viewSimplify (dce g0) fuel)
    (hLower : lowerCoreToAne g2 opts = .ok aneProg)
    (hComp : compileAneProgram aneProg stripMode allowW true = .ok (aneOut, cm)) :
    ∃ (hCore : MultiCoreDagGraph g2) (summary : TaskVerifySummary)
      (fps : Array VerifiedTaskFootprint),
      verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
      fps.size = cm.verifySummary.total ∧
      ScratchDepDistFresh fps ∧
      cm.machine.donations.map (fun d => (d.inputSurfIdx, d.outputSurfIdx)) = aneProg.donations ∧
      ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
        (aneOut.stripAxis = 3 → EnvNonNaN env) →
        evalGraphOutputs coreFp16Sem g0 env = some ysCore →
        ∃ (inSurfs : Array (Machine.Surface UInt16)) (yHwx : Machine.Surface UInt16),
          multiCoreInputSurfaces g2 hCore env = some inSurfs ∧
          (∀ (tr : List MicroOp) (stEnd : ConcState),
            ConcTrace fps initConcState tr stEnd →
            allDone fps.size stEnd →
            runProgramConcurrent cm.hwx cm.info inSurfs tr = .ok #[yHwx] ∧
            runProgramConcurrentDonated cm.hwx cm.info aneProg.donations.toList inSurfs tr = .ok #[yHwx]) ∧
          ∃ (hLen : ysCore.length = (multiCoreDagOuts g2 hCore).size),
            ∀ (oi : Fin (multiCoreDagOuts g2 hCore).size),
              let outSpec := (multiCoreDagOuts g2 hCore)[oi]
              let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
              let byteOff := packedOutOffset (multiCoreDagOuts g2 hCore) oi.val
              ∃ (hsh : yCore.shape = [1, outSpec.dims.c, outSpec.dims.h, outSpec.dims.w]),
                ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                  elemAt outSpec.dims byteOff yHwx ch r col =
                    some (yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                      hsh ▸ flatIdx4D_lt outSpec.dims ch r col⟩) := by
  have hCore : MultiCoreDagGraph g2 := lowerCoreToAne_strict_multiCoreDag g2 opts aneProg hStrict hLower
  obtain ⟨summary, fps, hFp, hSz, _, _, _⟩ :=
    compileAneProgram_verifyFootprints aneProg stripMode allowW aneOut cm true hComp
  obtain ⟨hDon, hDepFresh, _, hBranch⟩ := compileAneProgram_strict_validated aneProg stripMode allowW aneOut cm hComp
  have hScratchFresh : ScratchDepDistFresh fps := validateScratchDepDistFresh_sound hDepFresh hFp
  unfold validateDonationsHwx at hDon
  have hDonEq : cm.machine.donations.map (fun d => (d.inputSurfIdx, d.outputSurfIdx)) = aneProg.donations := by
    rcases validateDonationsHwxRaw_elim hDon hFp with ⟨hE1, hE2⟩ | hSingle
    · rw [hE1, hE2]
    · rcases hSingle with ⟨_, _, _, hEq, _⟩; exact hEq
  refine ⟨hCore, summary, fps, hFp, hSz, hScratchFresh, hDonEq, ?_⟩
  intro env ysCore hNonNaN hEval0
  have hev2 : evalGraphOutputs coreFp16Sem g2 env = some ysCore := by
    rw [hg2]; exact e2e_strict_core_pipeline hwf0 hEval0
  obtain ⟨hDag, hOutSz, hDims, hLow⟩ := lowerCoreToAne_multi_sound g2 opts aneProg hCore hLower
  obtain ⟨xs, hLen, hSurfs, hNonNaNxs, hOutAll⟩ := hLow env ysCore hev2
  have hExtA : extractMultiDagAne? aneProg = some (multiDagAneDesc aneProg hDag) := (Option.some_get hDag).symm
  obtain ⟨yHwx, hRun, hHwxEq⟩ :=
    e2e_strict_run_dispatch hExtA hBranch (fun h3 => hNonNaNxs (hNonNaN h3))
  have hCellNone := strict_donated_cellNone hExtA hDon hFp hHwxEq
  refine ⟨(multiDagAneDesc aneProg hDag).inputSurfaces xs, yHwx, hSurfs, ?_, hLen,
    e2e_strict_map_outputs hExtA hOutSz hDims hLen hHwxEq hOutAll⟩
  intro tr stEnd hTr hDone
  exact runProgramConcurrentDonated_eq_runProgram hDon hFp hRun hCellNone hTr hDone

/-- Fail-closed end-to-end soundness under `strictVerified = true` (`--strict-verified`):
    covers multi-output packed surfaces (`outputs.size ≥ 1`), SOK channel-split (`Cout > 512`),
    unstripped (`stripCount = 1`), spatial H-strips (`stripAxis = 2`), sequence W-strips
    (`stripAxis = 3` under `EnvNonNaN`), and aliased-BO buffer donations
    (`runProgramConcurrentDonated`), requiring NO `MultiCoreDagGraph`, NO `MultiDagAneProgram`,
    NO `stripAxis` hypothesis, and NO task-count hypothesis. -/
theorem e2e_strict_verified_concurrent_sound : Vane.Spec.S_e2e_strict_verified_concurrent :=
  fun g0 fuel opts stripMode allowW aneProg aneOut cm hwf0 hStrict hLower hComp =>
    e2e_strict_verified_concurrent_aux g0 (viewSimplify (dce g0) fuel) fuel
      opts stripMode allowW aneProg aneOut cm hwf0 hStrict rfl hLower hComp

/-- Unfolded monomorphic form of `e2e_strict_verified_concurrent_sound`
    (registered in `Test/Audit.lean`). -/
theorem s_e2e_strict_verified_concurrent_unfolded :
    ∀ (g0 : SSAGraph CoreOp) (fuel : Nat) (opts : LayoutSelectOptions)
      (stripMode : StripMode) (allowW : Bool)
      (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram),
      WellFormed g0 →
      opts.strictVerified = true →
      let g2 := viewSimplify (dce g0) fuel
      lowerCoreToAne g2 opts = .ok aneProg →
      compileAneProgram aneProg stripMode allowW true = .ok (aneOut, cm) →
      ∃ (hCore : MultiCoreDagGraph g2) (summary : TaskVerifySummary)
        (fps : Array VerifiedTaskFootprint),
        verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
        fps.size = cm.verifySummary.total ∧
        ScratchDepDistFresh fps ∧
        cm.machine.donations.map (fun d => (d.inputSurfIdx, d.outputSurfIdx)) = aneProg.donations ∧
        ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
          (aneOut.stripAxis = 3 → EnvNonNaN env) →
          evalGraphOutputs coreFp16Sem g0 env = some ysCore →
          ∃ (inSurfs : Array (Machine.Surface UInt16)) (yHwx : Machine.Surface UInt16),
            multiCoreInputSurfaces g2 hCore env = some inSurfs ∧
            (∀ (tr : List MicroOp) (stEnd : ConcState),
              ConcTrace fps initConcState tr stEnd →
              allDone fps.size stEnd →
              runProgramConcurrent cm.hwx cm.info inSurfs tr = .ok #[yHwx] ∧
              runProgramConcurrentDonated cm.hwx cm.info aneProg.donations.toList inSurfs tr = .ok #[yHwx]) ∧
            ∃ (hLen : ysCore.length = (multiCoreDagOuts g2 hCore).size),
              ∀ (oi : Fin (multiCoreDagOuts g2 hCore).size),
                let outSpec := (multiCoreDagOuts g2 hCore)[oi]
                let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
                let byteOff := packedOutOffset (multiCoreDagOuts g2 hCore) oi.val
                ∃ (hsh : yCore.shape = [1, outSpec.dims.c, outSpec.dims.h, outSpec.dims.w]),
                  ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                    elemAt outSpec.dims byteOff yHwx ch r col =
                      some (yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                        hsh ▸ flatIdx4D_lt outSpec.dims ch r col⟩) :=
  e2e_strict_verified_concurrent_sound

/-- Fail-closed end-to-end AneIR → `compileAneProgram` → concrete 4-micro-op concurrent HWX
    execution soundness under `strictVerified = true` (`--strict-verified`), covering
    `compile-graph` directly from `AneProgram`. -/
theorem e2e_strict_verified_ane_concurrent_sound : Vane.Spec.S_e2e_strict_verified_ane_concurrent := by
  intro aneIn stripMode allowW aneOut cm hComp
  obtain ⟨summary, fps, hFp, hSz, _, _, _⟩ :=
    compileAneProgram_verifyFootprints aneIn stripMode allowW aneOut cm true hComp
  obtain ⟨hDon, hDepFresh, _, hBranch⟩ := compileAneProgram_strict_validated aneIn stripMode allowW aneOut cm hComp
  have hScratchFresh : ScratchDepDistFresh fps := validateScratchDepDistFresh_sound hDepFresh hFp
  unfold validateDonationsHwx at hDon
  have hDonEq : cm.machine.donations.map (fun d => (d.inputSurfIdx, d.outputSurfIdx)) = aneIn.donations := by
    rcases validateDonationsHwxRaw_elim hDon hFp with ⟨hE1, hE2⟩ | hSingle
    · rw [hE1, hE2]
    · rcases hSingle with ⟨_, _, _, hEq, _⟩; exact hEq
  have hAne : MultiDagAneProgram aneIn := by
    rcases hBranch with ⟨_, hMultiVal⟩ | ⟨_, _, hStripVal⟩ | ⟨_, _, hWStripVal⟩
    · exact validateMultiDagHwx_strict_extract hMultiVal
    · exact validateMultiStripDagHwx_strict_extract hStripVal
    · unfold validateWStripDagHwx at hWStripVal
      cases hExt : extractMultiDagAne? aneIn with
      | none => simp [hExt] at hWStripVal
      | some _ => simp [MultiDagAneProgram, hExt]
  have hExtA : extractMultiDagAne? aneIn = some (multiDagAneDesc aneIn hAne) := (Option.some_get hAne).symm
  refine ⟨hAne, summary, fps, hFp, hSz, hScratchFresh, hDonEq, ?_⟩
  intro xs hNonNaN
  obtain ⟨yHwx, hRun, hHwxEq⟩ :=
    e2e_strict_run_dispatch hExtA hBranch hNonNaN
  have hCellNone := strict_donated_cellNone hExtA hDon hFp hHwxEq
  refine ⟨yHwx, ?_, ?_⟩
  · intro tr stEnd hTr hDone
    exact runProgramConcurrentDonated_eq_runProgram hDon hFp hRun hCellNone hTr hDone
  · intro oi ch r col
    exact hHwxEq oi ch r col

/-- Unfolded monomorphic form of `e2e_strict_verified_ane_concurrent_sound`
    (registered in `Test/Audit.lean`). -/
theorem s_e2e_strict_verified_ane_concurrent_unfolded :
    ∀ (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
      (aneOut : AneProgram) (cm : CompiledMachineProgram),
      compileAneProgram aneIn stripMode allowW true = .ok (aneOut, cm) →
      ∃ (hAne : MultiDagAneProgram aneIn) (summary : TaskVerifySummary)
        (fps : Array VerifiedTaskFootprint),
        verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
        fps.size = cm.verifySummary.total ∧
        ScratchDepDistFresh fps ∧
        cm.machine.donations.map (fun d => (d.inputSurfIdx, d.outputSurfIdx)) = aneIn.donations ∧
        ∀ (xs : MultiDagAneInputs aneIn hAne),
          (aneOut.stripAxis = 3 → MultiDagInputsNonNaN aneIn hAne xs) →
          ∃ (yHwx : Machine.Surface UInt16),
            (∀ (tr : List MicroOp) (stEnd : ConcState),
              ConcTrace fps initConcState tr stEnd →
              allDone fps.size stEnd →
              runProgramConcurrent cm.hwx cm.info (multiDagAneInputSurfaces aneIn hAne xs) tr = .ok #[yHwx] ∧
              runProgramConcurrentDonated cm.hwx cm.info aneIn.donations.toList
                (multiDagAneInputSurfaces aneIn hAne xs) tr = .ok #[yHwx]) ∧
            ∀ (oi : Fin (multiDagAneOuts aneIn hAne).size)
              (ch : Fin (multiDagAneOuts aneIn hAne)[oi].dims.c)
              (r : Fin (multiDagAneOuts aneIn hAne)[oi].dims.h)
              (col : Fin (multiDagAneOuts aneIn hAne)[oi].dims.w),
              elemAt (multiDagAneOuts aneIn hAne)[oi].dims
                (packedOutOffset (multiDagAneOuts aneIn hAne) oi.val) yHwx ch r col =
                some (multiDagAneSem aneIn hAne xs oi ch r col) :=
  e2e_strict_verified_ane_concurrent_sound

/-- Fail-closed end-to-end CoreIR → LayoutSelect → `compileAneProgram` → concrete 4-micro-op
    concurrent HWX execution soundness under `strictVerified = true` (`--strict-verified`) for
    ANY `WellFormed g` passed directly to `lowerCoreToAne g opts` (covering `coreGraph` from
    `runStandardPipeline` in `compile-onnx`). -/
theorem e2e_strict_verified_core_direct_concurrent_sound :
    Vane.Spec.S_e2e_strict_verified_core_direct_concurrent := by
  intro g opts stripMode allowW aneProg aneOut cm _ hStrict hLower hComp
  have hCore : MultiCoreDagGraph g := lowerCoreToAne_strict_multiCoreDag g opts aneProg hStrict hLower
  obtain ⟨summary, fps, hFp, hSz, _, _, _⟩ :=
    compileAneProgram_verifyFootprints aneProg stripMode allowW aneOut cm true hComp
  obtain ⟨hDon, hDepFresh, _, hBranch⟩ := compileAneProgram_strict_validated aneProg stripMode allowW aneOut cm hComp
  have hScratchFresh : ScratchDepDistFresh fps := validateScratchDepDistFresh_sound hDepFresh hFp
  unfold validateDonationsHwx at hDon
  have hDonEq : cm.machine.donations.map (fun d => (d.inputSurfIdx, d.outputSurfIdx)) = aneProg.donations := by
    rcases validateDonationsHwxRaw_elim hDon hFp with ⟨hE1, hE2⟩ | hSingle
    · rw [hE1, hE2]
    · rcases hSingle with ⟨_, _, _, hEq, _⟩; exact hEq
  refine ⟨hCore, summary, fps, hFp, hSz, hScratchFresh, hDonEq, ?_⟩
  intro env ysCore hNonNaN hEval
  obtain ⟨hDag, hOutSz, hDims, hLow⟩ := lowerCoreToAne_multi_sound g opts aneProg hCore hLower
  obtain ⟨xs, hLen, hSurfs, hNonNaNxs, hOutAll⟩ := hLow env ysCore hEval
  have hExtA : extractMultiDagAne? aneProg = some (multiDagAneDesc aneProg hDag) := (Option.some_get hDag).symm
  obtain ⟨yHwx, hRun, hHwxEq⟩ :=
    e2e_strict_run_dispatch hExtA hBranch (fun h3 => hNonNaNxs (hNonNaN h3))
  have hCellNone := strict_donated_cellNone hExtA hDon hFp hHwxEq
  refine ⟨(multiDagAneDesc aneProg hDag).inputSurfaces xs, yHwx, hSurfs, ?_, hLen,
    e2e_strict_map_outputs hExtA hOutSz hDims hLen hHwxEq hOutAll⟩
  intro tr stEnd hTr hDone
  exact runProgramConcurrentDonated_eq_runProgram hDon hFp hRun hCellNone hTr hDone

/-- Unfolded monomorphic form of `e2e_strict_verified_core_direct_concurrent_sound`
    (registered in `Test/Audit.lean`). -/
theorem s_e2e_strict_verified_core_direct_concurrent_unfolded :
    ∀ (g : SSAGraph CoreOp) (opts : LayoutSelectOptions)
      (stripMode : StripMode) (allowW : Bool)
      (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram),
      WellFormed g →
      opts.strictVerified = true →
      lowerCoreToAne g opts = .ok aneProg →
      compileAneProgram aneProg stripMode allowW true = .ok (aneOut, cm) →
      ∃ (hCore : MultiCoreDagGraph g) (summary : TaskVerifySummary)
        (fps : Array VerifiedTaskFootprint),
        verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
        fps.size = cm.verifySummary.total ∧
        ScratchDepDistFresh fps ∧
        cm.machine.donations.map (fun d => (d.inputSurfIdx, d.outputSurfIdx)) = aneProg.donations ∧
        ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
          (aneOut.stripAxis = 3 → EnvNonNaN env) →
          evalGraphOutputs coreFp16Sem g env = some ysCore →
          ∃ (inSurfs : Array (Machine.Surface UInt16)) (yHwx : Machine.Surface UInt16),
            multiCoreInputSurfaces g hCore env = some inSurfs ∧
            (∀ (tr : List MicroOp) (stEnd : ConcState),
              ConcTrace fps initConcState tr stEnd →
              allDone fps.size stEnd →
              runProgramConcurrent cm.hwx cm.info inSurfs tr = .ok #[yHwx] ∧
              runProgramConcurrentDonated cm.hwx cm.info aneProg.donations.toList inSurfs tr = .ok #[yHwx]) ∧
            ∃ (hLen : ysCore.length = (multiCoreDagOuts g hCore).size),
              ∀ (oi : Fin (multiCoreDagOuts g hCore).size),
                let outSpec := (multiCoreDagOuts g hCore)[oi]
                let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
                let byteOff := packedOutOffset (multiCoreDagOuts g hCore) oi.val
                ∃ (hsh : yCore.shape = [1, outSpec.dims.c, outSpec.dims.h, outSpec.dims.w]),
                  ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                    elemAt outSpec.dims byteOff yHwx ch r col =
                      some (yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                        hsh ▸ flatIdx4D_lt outSpec.dims ch r col⟩) :=
  e2e_strict_verified_core_direct_concurrent_sound

end Vane.Proofs.V2
