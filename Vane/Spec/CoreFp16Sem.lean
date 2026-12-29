module

public import Vane.IR.Semantics
public import Vane.Spec.DagAneDesc

@[expose] public section

/-!
# Hardware-Exact fp16 `OpSemantics CoreOp UInt16` and CoreIR DAG Descriptor (spec-owned)

Leaf specification module defining:
1. The exact 4D `TensorVal UInt16` (`[1, C, H, W]`) ↔ 3D `Tensor UInt16 d` bridge;
2. The concrete hardware-exact fp16 compute evaluator `coreFp16EvalCompute` and
   `coreFp16Sem : OpSemantics CoreOp UInt16` (built via `mkCoreSemantics`, so `CoreViewLawful`
   holds automatically). For NE LUT activations (standalone `CoreOp.lut` and fused `CoreOp.conv`),
   the 10 PWL ops have independent closed-form specifications, whereas the 15 `.generalLut` ops
   are formally verified bit-exact against Vane's compiled 128-byte ANE LUT table
   (`decodeLutBytes (buildLutTable spec)`);
3. The decidable multi-output CoreIR DAG descriptor `MultiCoreDagDesc` and extractor
   `extractMultiCoreDag?` covering 1..3 physical input surfaces (including optional bundled static
   constants and runtime input packing), `≥ 1` non-aliased fp16 outputs, and all hardware-modelled
   PE unary, PE binary (with per-axis broadcast), standalone NE activation, NE conv, pool, and
   view CoreOps.

Does not import `Vane.Backend.LayoutSelect` or `Vane.Backend.SyncAndEmit`.
-/

namespace Vane.Spec

open Vane.Binary
open Vane.Float16
open Vane.Register
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.Tiling
open Vane.Quant
open Vane.Conv
open Vane.IR
open Vane.Spec.Machine

-- ============================================================================
-- 1. 4D `TensorVal UInt16` <-> 3D `Tensor UInt16 d` Bridge
-- ============================================================================

/-- Canonical batch-1 4D shape list `[1, C, H, W]` corresponding to `d : TensorDims`. -/
def dimsToShape4D (d : TensorDims) : List Nat :=
  [1, d.c, d.h, d.w]

/-- Row-major flat element index of `(0, ch, r, col)` inside a `[1, C, H, W]` tensor. -/
def flatIdx4D (d : TensorDims) (ch r col : Nat) : Nat :=
  ch * (d.h * d.w) + r * d.w + col

theorem shapeProd_dimsToShape4D (d : TensorDims) :
    shapeProd [1, d.c, d.h, d.w] = d.c * (d.h * d.w) := by
  simp [shapeProd, Nat.mul_one, Nat.one_mul]

/-- Every valid 3D coordinate `(ch, r, col)` maps into `Fin (shapeProd [1, d.c, d.h, d.w])`. -/
theorem flatIdx4D_lt (d : TensorDims) (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    flatIdx4D d ch.val r.val col.val < shapeProd [1, d.c, d.h, d.w] := by
  rw [shapeProd_dimsToShape4D]
  unfold flatIdx4D
  have hr : r.val + 1 ≤ d.h := r.isLt
  have hch : ch.val + 1 ≤ d.c := ch.isLt
  have hrw : r.val * d.w + col.val < d.h * d.w := by
    have h1 : (r.val + 1) * d.w ≤ d.h * d.w := Nat.mul_le_mul_right d.w hr
    have h2 : r.val * d.w + col.val < (r.val + 1) * d.w := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    omega
  have hchw : ch.val * (d.h * d.w) + (r.val * d.w + col.val) < d.c * (d.h * d.w) := by
    have h1 : (ch.val + 1) * (d.h * d.w) ≤ d.c * (d.h * d.w) := Nat.mul_le_mul_right (d.h * d.w) hch
    have h2 : ch.val * (d.h * d.w) + (r.val * d.w + col.val) < (ch.val + 1) * (d.h * d.w) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    omega
  omega

/-- Convert a 4D `[1, C, H, W]` `TensorVal UInt16` to a 3D `Tensor UInt16 d`. -/
def tensorValToTensor (d : TensorDims) (t : TensorVal UInt16)
    (hsh : t.shape = [1, d.c, d.h, d.w]) : Tensor UInt16 d :=
  fun ch r col => t.data ⟨flatIdx4D d ch.val r.val col.val, hsh ▸ flatIdx4D_lt d ch r col⟩

/-- Convert a 3D `Tensor UInt16 d` to a 4D `[1, C, H, W]` `TensorVal UInt16`. -/
def tensorToTensorVal (d : TensorDims) (t : Tensor UInt16 d) : TensorVal UInt16 where
  shape := [1, d.c, d.h, d.w]
  data := fun idx =>
    let hw := d.h * d.w
    have hIdx : idx.val < d.c * hw := shapeProd_dimsToShape4D d ▸ idx.isLt
    have hHwPos : 0 < hw := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hIdx
    have hWPos : 0 < d.w := Nat.pos_of_ne_zero fun h0 => by simp [hw, h0] at hHwPos
    have hCh : idx.val / hw < d.c := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hRem : idx.val % hw < hw := Nat.mod_lt _ hHwPos
    have hR : (idx.val % hw) / d.w < d.h := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hCol : (idx.val % hw) % d.w < d.w := Nat.mod_lt _ hWPos
    t ⟨idx.val / hw, hCh⟩ ⟨(idx.val % hw) / d.w, hR⟩ ⟨(idx.val % hw) % d.w, hCol⟩

theorem tensorToTensorVal_data_flatIdx4D (d : TensorDims) (t : Tensor UInt16 d)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    (tensorToTensorVal d t).data ⟨flatIdx4D d ch.val r.val col.val, flatIdx4D_lt d ch r col⟩ =
      t ch r col := by
  dsimp only [tensorToTensorVal, flatIdx4D]
  have hWPos : 0 < d.w := Nat.lt_of_le_of_lt (Nat.zero_le _) col.isLt
  have hHPos : 0 < d.h := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  have hHwPos : 0 < d.h * d.w := Nat.mul_pos hHPos hWPos
  have hrw : r.val * d.w + col.val < d.h * d.w := by
    have h1 : (r.val + 1) * d.w ≤ d.h * d.w := Nat.mul_le_mul_right d.w r.isLt
    have h2 : r.val * d.w + col.val < (r.val + 1) * d.w := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    omega
  have hAssoc : ch.val * (d.h * d.w) + r.val * d.w + col.val =
      ch.val * (d.h * d.w) + (r.val * d.w + col.val) := Nat.add_assoc ..
  have hDiv1 : (ch.val * (d.h * d.w) + r.val * d.w + col.val) / (d.h * d.w) = ch.val := by
    rw [hAssoc, Nat.mul_comm ch.val (d.h * d.w), Nat.mul_add_div hHwPos, Nat.div_eq_of_lt hrw,
      Nat.add_zero]
  have hMod1 : (ch.val * (d.h * d.w) + r.val * d.w + col.val) % (d.h * d.w) =
      r.val * d.w + col.val := by
    rw [hAssoc, Nat.mul_comm ch.val (d.h * d.w), Nat.mul_add_mod, Nat.mod_eq_of_lt hrw]
  have hDiv2 : (r.val * d.w + col.val) / d.w = r.val := by
    rw [Nat.mul_comm r.val d.w, Nat.mul_add_div hWPos, Nat.div_eq_of_lt col.isLt, Nat.add_zero]
  have hMod2 : (r.val * d.w + col.val) % d.w = col.val := by
    rw [Nat.mul_comm r.val d.w, Nat.mul_add_mod, Nat.mod_eq_of_lt col.isLt]
  congr 1
  · apply Fin.ext; dsimp only; exact hDiv1
  · apply Fin.ext; dsimp only; rw [hMod1]; exact hDiv2
  · apply Fin.ext; dsimp only; rw [hMod1]; exact hMod2

theorem tensorValToTensor_tensorToTensorVal (d : TensorDims) (t : Tensor UInt16 d) :
    tensorValToTensor d (tensorToTensorVal d t) rfl = t := by
  funext ch r col
  exact tensorToTensorVal_data_flatIdx4D d t ch r col

/-- Map a supported logical CoreIR shape (4D `[1, C, H, W]`, 3D `[H, M, K]`, or 2D `[1, C]`
    with strictly positive dimensions) to its canonical physical 4D `TensorDims`, matching
    `Vane.Backend.LayoutSelect.logicalToShape4D` bit-for-bit. -/
def logicalToDims? : List Nat → Option TensorDims
  | [1, c, h, w] =>
    if c > 0 && h > 0 && w > 0 then some { c := c, h := h, w := w } else none
  | [h, m, k] =>
    if h > 0 && m > 0 && k > 0 then some { c := h * m, h := 1, w := k } else none
  | [1, c] =>
    if c > 0 then some { c := c, h := 1, w := 1 } else none
  | _ => none

theorem logicalToDims_pos {sh : List Nat} {d : TensorDims} (h : logicalToDims? sh = some d) :
    0 < d.c ∧ 0 < d.h ∧ 0 < d.w := by
  unfold logicalToDims? at h
  split at h
  · split at h
    · rename_i hc; cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨hc.1.1, hc.1.2, hc.2⟩
    · cases h
  · split at h
    · rename_i hc; cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨Nat.mul_pos hc.1.1 hc.1.2, Nat.zero_lt_one, hc.2⟩
    · cases h
  · split at h
    · rename_i hc; cases h
      exact ⟨hc, Nat.zero_lt_one, Nat.zero_lt_one⟩
    · cases h
  · cases h

theorem logicalToDims_of_4D {d : TensorDims} (hp : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w) :
    logicalToDims? [1, d.c, d.h, d.w] = some d := by
  unfold logicalToDims?
  have hc : (d.c > 0 && d.h > 0 && d.w > 0) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩
  simp [hc]

theorem shapeProd_of_logicalToDims {sh : List Nat} {d : TensorDims}
    (h : logicalToDims? sh = some d) :
    shapeProd sh = d.c * (d.h * d.w) := by
  unfold logicalToDims? at h
  split at h
  · split at h
    · cases h; simp [shapeProd, Nat.one_mul, Nat.mul_one]
    · cases h
  · split at h
    · cases h; simp [shapeProd, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
    · cases h
  · split at h
    · cases h; simp [shapeProd, Nat.one_mul, Nat.mul_one]
    · cases h
  · cases h

/-- Every valid 3D coordinate `(ch, r, col)` maps into `Fin (shapeProd sh)` whenever
    `logicalToDims? sh = some d`. -/
theorem flatIdx4D_lt_of_logicalToDims {sh : List Nat} {d : TensorDims}
    (h : logicalToDims? sh = some d) (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    flatIdx4D d ch.val r.val col.val < shapeProd sh := by
  rw [shapeProd_of_logicalToDims h]
  have hlt := flatIdx4D_lt d ch r col
  rwa [shapeProd_dimsToShape4D] at hlt

/-- Convert any 2D/3D/4D `TensorVal UInt16` satisfying `logicalToDims? t.shape = some d`
    to its physical 3D `Tensor UInt16 d`. -/
def tensorValToTensorLogical (d : TensorDims) (t : TensorVal UInt16)
    (hsh : logicalToDims? t.shape = some d) : Tensor UInt16 d :=
  fun ch r col => t.data ⟨flatIdx4D d ch.val r.val col.val, flatIdx4D_lt_of_logicalToDims hsh ch r col⟩

/-- Convert a physical 3D `Tensor UInt16 d` to a `TensorVal UInt16` with logical shape `logSh`
    satisfying `logicalToDims? logSh = some d`. -/
def tensorToTensorValLogical (logSh : List Nat) (d : TensorDims)
    (hsh : logicalToDims? logSh = some d) (t : Tensor UInt16 d) : TensorVal UInt16 where
  shape := logSh
  data := fun idx =>
    let hw := d.h * d.w
    have hIdx : idx.val < d.c * hw := shapeProd_of_logicalToDims hsh ▸ idx.isLt
    have hHwPos : 0 < hw := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hIdx
    have hWPos : 0 < d.w := Nat.pos_of_ne_zero fun h0 => by simp [hw, h0] at hHwPos
    have hCh : idx.val / hw < d.c := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hRem : idx.val % hw < hw := Nat.mod_lt _ hHwPos
    have hR : (idx.val % hw) / d.w < d.h := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hCol : (idx.val % hw) % d.w < d.w := Nat.mod_lt _ hWPos
    t ⟨idx.val / hw, hCh⟩ ⟨(idx.val % hw) / d.w, hR⟩ ⟨(idx.val % hw) % d.w, hCol⟩

theorem tensorToTensorValLogical_data_flatIdx4D (logSh : List Nat) (d : TensorDims)
    (hsh : logicalToDims? logSh = some d) (t : Tensor UInt16 d)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    (tensorToTensorValLogical logSh d hsh t).data
      ⟨flatIdx4D d ch.val r.val col.val, flatIdx4D_lt_of_logicalToDims hsh ch r col⟩ =
      t ch r col := by
  dsimp only [tensorToTensorValLogical, flatIdx4D]
  have hWPos : 0 < d.w := Nat.lt_of_le_of_lt (Nat.zero_le _) col.isLt
  have hHPos : 0 < d.h := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  have hHwPos : 0 < d.h * d.w := Nat.mul_pos hHPos hWPos
  have hrw : r.val * d.w + col.val < d.h * d.w := by
    have h1 : (r.val + 1) * d.w ≤ d.h * d.w := Nat.mul_le_mul_right d.w r.isLt
    have h2 : r.val * d.w + col.val < (r.val + 1) * d.w := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    omega
  have hAssoc : ch.val * (d.h * d.w) + r.val * d.w + col.val =
      ch.val * (d.h * d.w) + (r.val * d.w + col.val) := Nat.add_assoc ..
  have hDiv1 : (ch.val * (d.h * d.w) + r.val * d.w + col.val) / (d.h * d.w) = ch.val := by
    rw [hAssoc, Nat.mul_comm ch.val (d.h * d.w), Nat.mul_add_div hHwPos, Nat.div_eq_of_lt hrw,
      Nat.add_zero]
  have hMod1 : (ch.val * (d.h * d.w) + r.val * d.w + col.val) % (d.h * d.w) =
      r.val * d.w + col.val := by
    rw [hAssoc, Nat.mul_comm ch.val (d.h * d.w), Nat.mul_add_mod, Nat.mod_eq_of_lt hrw]
  have hDiv2 : (r.val * d.w + col.val) / d.w = r.val := by
    rw [Nat.mul_comm r.val d.w, Nat.mul_add_div hWPos, Nat.div_eq_of_lt col.isLt, Nat.add_zero]
  have hMod2 : (r.val * d.w + col.val) % d.w = col.val := by
    rw [Nat.mul_comm r.val d.w, Nat.mul_add_mod, Nat.mod_eq_of_lt col.isLt]
  congr 1
  · apply Fin.ext; dsimp only; exact hDiv1
  · apply Fin.ext; dsimp only; rw [hMod1]; exact hDiv2
  · apply Fin.ext; dsimp only; rw [hMod1]; exact hMod2

theorem tensorValToTensorLogical_tensorToTensorValLogical (logSh : List Nat) (d : TensorDims)
    (hsh : logicalToDims? logSh = some d) (t : Tensor UInt16 d) :
    tensorValToTensorLogical d (tensorToTensorValLogical logSh d hsh t) hsh = t := by
  funext ch r col
  exact tensorToTensorValLogical_data_flatIdx4D logSh d hsh t ch r col

private theorem shapeProd_replicate_one_append (k : Nat) (sh : List Nat) :
    shapeProd (List.replicate k 1 ++ sh) = shapeProd sh := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, shapeProd, ih]

/-- Right-align a positive shape `inSh` (with `inSh.length ≤ outLog.length`) by prepending `1`s
    to `outLog.length`, and check logical-to-physical ANE broadcast legality against `outLog`
    (matching `Vane.Backend.LayoutSelect.resolveBroadcast` bit-for-bit, including the 3D
    `(hX == hO && mX == mO) || (hX == 1 && mX == 1)` rule). -/
def alignToLogical? (inSh outLog : List Nat) : Option TensorDims :=
  if !inSh.all (· > 0) || inSh.length > outLog.length then none
  else
    let aligned := List.replicate (outLog.length - inSh.length) 1 ++ inSh
    match aligned, outLog with
    | [1, cX, hX, wX], [1, cO, hO, wO] =>
      if cO > 0 && hO > 0 && wO > 0 &&
         (cX == cO || cX == 1) && (hX == hO || hX == 1) && (wX == wO || wX == 1) then
        some { c := cX, h := hX, w := wX }
      else none
    | [hX, mX, kX], [hO, mO, kO] =>
      if hO > 0 && mO > 0 && kO > 0 &&
         ((hX == hO && mX == mO) || (hX == 1 && mX == 1)) &&
         (kX == kO || kX == 1) then
        some { c := hX * mX, h := 1, w := kX }
      else none
    | [1, cX], [1, cO] =>
      if cO > 0 && (cX == cO || cX == 1) then
        some { c := cX, h := 1, w := 1 }
      else none
    | _, _ => none

theorem shapeProd_of_alignToLogical {inSh outLog : List Nat} {d : TensorDims}
    (h : alignToLogical? inSh outLog = some d) :
    shapeProd inSh = d.c * (d.h * d.w) := by
  unfold alignToLogical? at h
  split at h
  · cases h
  · dsimp only at h
    have hProdEq : shapeProd inSh = shapeProd (List.replicate (outLog.length - inSh.length) 1 ++ inSh) :=
      (shapeProd_replicate_one_append _ _).symm
    rw [hProdEq]
    generalize List.replicate (outLog.length - inSh.length) 1 ++ inSh = aligned at h ⊢
    split at h
    · split at h
      · cases h; simp [shapeProd, Nat.one_mul, Nat.mul_one]
      · cases h
    · split at h
      · cases h; simp [shapeProd, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
      · cases h
    · split at h
      · cases h; simp [shapeProd, Nat.one_mul, Nat.mul_one]
      · cases h
    · cases h

theorem alignToLogical_pos {inSh outLog : List Nat} {d : TensorDims}
    (h : alignToLogical? inSh outLog = some d) :
    0 < d.c ∧ 0 < d.h ∧ 0 < d.w := by
  unfold alignToLogical? at h
  split at h
  · cases h
  · rename_i hPre
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at hPre
    have hAllPos : ∀ x ∈ inSh, 0 < x := by
      have ha : inSh.all (· > 0) = true := by
        cases h1 : inSh.all (· > 0) with | true => rfl | false => exact absurd h1 hPre.1
      intro x hx; exact of_decide_eq_true (List.all_eq_true.mp ha x hx)
    have hAlignedPos : ∀ x ∈ List.replicate (outLog.length - inSh.length) 1 ++ inSh, 0 < x := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · rw [List.mem_replicate] at h1; rw [h1.2]; exact Nat.zero_lt_one
      · exact hAllPos x h2
    dsimp only at h
    generalize hAl : List.replicate (outLog.length - inSh.length) 1 ++ inSh = aligned at h hAlignedPos
    clear hAl
    split at h
    · rename_i cX hX wX _ _ _
      split at h
      · cases h
        exact ⟨hAlignedPos cX (by simp), hAlignedPos hX (by simp), hAlignedPos wX (by simp)⟩
      · cases h
    · rename_i hX mX kX _ _ _
      split at h
      · cases h
        exact ⟨Nat.mul_pos (hAlignedPos hX (by simp)) (hAlignedPos mX (by simp)),
               Nat.zero_lt_one, hAlignedPos kX (by simp)⟩
      · cases h
    · rename_i cX _
      split at h
      · cases h
        exact ⟨hAlignedPos cX (by simp), Nat.zero_lt_one, Nat.zero_lt_one⟩
      · cases h
    · cases h

-- ============================================================================
-- 2. Hardware-Exact fp16 `OpSemantics CoreOp UInt16`
-- ============================================================================

/-- Parse a positive batch-1 4D shape list `[1, C, H, W]` into `TensorDims`. -/
def parseDims4DList? : List Nat → Option TensorDims
  | [1, c, h, w] =>
    if c > 0 && h > 0 && w > 0 then some { c := c, h := h, w := w } else none
  | _ => none

/-- Exact fp16 constant `ln(2)` (`0x398c`, matching `floatToF16CanonicalZero 0.6931471805599453`,
    zero `Float`). -/
def f16Ln2 : UInt16 := 0x398c

/-- Map each single-node modelled `ElemUnaryOp` to its exact hardware `DagNodeOp`, matching
    `Vane.Backend.LayoutSelect` and `Vane.Pe` bit-for-bit.
    Returns `none` for composite ops (`.log`, `.softplus`, handled in `evalCoreUnaryVal` /
    `extractCoreDagNode`) and invalid `.scalarDiv` divisors. -/
def coreUnaryToDagOp? : ElemUnaryOp → Option DagNodeOp
  | .abs => some .peAbs
  | .neg => some (.peChain none none (some f16NegOne))
  | .square => some .peSquare
  | .scalarAdd b => some (.peChain none (some b) none)
  | .scalarSub b => some (.peChain none (some (negF16CanonicalZero b)) none)
  | .scalarRSub b => some (.peChain (some f16NegOne) (some b) none)
  | .scalarMul b => some (.peChain none none (some b))
  | .scalarDiv c =>
    match PeOp.scalarDiv c with
    | .ok (.chain none none (some inv)) => some (.peChain none none (some inv))
    | _ => none
  | .linearAct a b => some (.peChain (some a) (some b) none)
  | .log | .softplus => none

/-- Right-align a positive shape of rank `0..4` (`[]`, `[w]`, `[h, w]`, `[c, h, w]`, or
    `[1, c, h, w]`) with leading `1`s into positive 4D `TensorDims`. -/
def rightAlignTo4D? : List Nat → Option TensorDims
  | [] => some { c := 1, h := 1, w := 1 }
  | [w] => if w > 0 then some { c := 1, h := 1, w := w } else none
  | [h, w] => if h > 0 && w > 0 then some { c := 1, h := h, w := w } else none
  | [c, h, w] => if c > 0 && h > 0 && w > 0 then some { c := c, h := h, w := w } else none
  | [1, c, h, w] => if c > 0 && h > 0 && w > 0 then some { c := c, h := h, w := w } else none
  | _ => none

theorem shapeProd_of_rightAlignTo4D {sh : List Nat} {d : TensorDims}
    (h : rightAlignTo4D? sh = some d) :
    shapeProd sh = d.c * (d.h * d.w) := by
  unfold rightAlignTo4D? at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; simp [shapeProd]
    · cases h
  · split at h
    · cases h; simp [shapeProd]
    · cases h
  · split at h
    · cases h; simp [shapeProd]
    · cases h
  · split at h
    · cases h; simp [shapeProd]
    · cases h
  · cases h

theorem rightAlignTo4D_pos {sh : List Nat} {d : TensorDims}
    (h : rightAlignTo4D? sh = some d) :
    0 < d.c ∧ 0 < d.h ∧ 0 < d.w := by
  unfold rightAlignTo4D? at h
  split at h
  · cases h; exact ⟨Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one⟩
  · split at h
    · rename_i hc; cases h; exact ⟨Nat.zero_lt_one, Nat.zero_lt_one, hc⟩
    · cases h
  · split at h
    · rename_i hc; cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact ⟨Nat.zero_lt_one, hc.1, hc.2⟩
    · cases h
  · split at h
    · rename_i hc; cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact ⟨hc.1.1, hc.1.2, hc.2⟩
    · cases h
  · split at h
    · rename_i hc; cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact ⟨hc.1.1, hc.1.2, hc.2⟩
    · cases h
  · cases h

/-- Convert any right-aligned `TensorVal UInt16` whose element count matches `d.c * (d.h * d.w)`
    to a 3D `Tensor UInt16 d` using row-major flat indexing. -/
def tensorValToTensorAligned (d : TensorDims) (t : TensorVal UInt16)
    (hsh : shapeProd t.shape = d.c * (d.h * d.w)) : Tensor UInt16 d :=
  fun ch r col =>
    t.data ⟨flatIdx4D d ch.val r.val col.val, by
      rw [hsh]
      have hlt := flatIdx4D_lt d ch r col
      rwa [shapeProd_dimsToShape4D] at hlt⟩

/-- Normalize `-0.0` (`0x8000`) to `+0.0` (`0x0000`), leaving all other fp16 words unchanged. -/
def canonicalZeroF16 (u : UInt16) : UInt16 :=
  if (u &&& 0x7fff) == 0 then 0x0000 else u

/-- Return `some scBits` (canonical-zero finite fp16 word) iff `words` is non-empty, every word
    equals `scBits` up to signed zero (`canonicalZeroF16`), and `scBits` is finite. -/
def uniformFiniteF16? (words : Array UInt16) : Option UInt16 :=
  if h : 0 < words.size then
    let w0 := canonicalZeroF16 words[0]
    if f16IsFinite w0 && words.all (fun w => canonicalZeroF16 w == w0) then
      some w0
    else none
  else none

/-- Map each modelled `ElemBinaryOp` to its hardware `PeBinOp` (`none` for `.div`). -/
def coreBinaryToPeBinOp? : ElemBinaryOp → Option PeBinOp
  | .add => some .add
  | .sub => some .sub
  | .mul => some .mul
  | .max => some .max
  | .min => some .min
  | .div => none

/-- Convert an fp16 or finite f32 `CoreOp.const` payload to `nElems` fp16 words. -/
def constPayloadToF16Words? (p : ConstPayload) (dt : DType) (nElems : Nat) : Option (Array UInt16) :=
  match p, dt with
  | .fp16 bytes, .fp16 =>
    if bytes.size == 2 * nElems then some (f16BytesToWords bytes) else none
  | .f32 vals, .f32 =>
    if vals.size != nElems then none
    else match p.toFp16Bytes "const" with
      | .ok bytes =>
        if bytes.size == 2 * nElems then some (f16BytesToWords bytes) else none
      | .error _ => none
  | _, _ => none

/-- Check native fp16 NE convolution geometry on `CoreOp.conv` parameters and return
    `(pt, pl, isDw)` if legal. -/
def checkCoreConvGeom? (inD outD : TensorDims) (kh kw sy sx : Nat) (pads : Array Nat)
    (groups : Nat) : Option (Nat × Nat × Bool) :=
  match pads.toList with
  | [pt, pl, pb, pr] =>
    let is1x1 := kh == 1 && kw == 1 && sy == 1 && sx == 1
    let groupOk :=
      if is1x1 then groups == 1 && pt == 0 && pl == 0 && pb == 0 && pr == 0
      else groups == 1 || (groups == inD.c && outD.c == inD.c)
    let isDw := !is1x1 && groups == inD.c && outD.c == inD.c && inD.c > 1
    let ok :=
      1 <= kh && kh <= 16 && 1 <= kw && kw <= 8 &&
      (sy == 1 || sy == 2) && (sx == 1 || sx == 2) &&
      groupOk &&
      pt < kh && pl < kw && pb < kh && pr < kw &&
      inD.h + pt + pb >= kh && inD.w + pl + pr >= kw &&
      outD.h == (inD.h + pt + pb - kh) / sy + 1 &&
      outD.w == (inD.w + pl + pr - kw) / sx + 1 &&
      !(kh == 2 && pt == 0 && (outD.h - 1) * sy + 2 > inD.h) &&
      !(kw == 2 && pl == 0 && (outD.w - 1) * sx + 2 > inD.w)
    if ok then some (pt, pl, isDw) else none
  | _ => none

/-- Check weight and optional bias shapes for `evalCoreConvVal`. -/
def coreConvWBShapeOk (w : TensorVal UInt16) (b? : Option (TensorVal UInt16))
    (inC outC kh kw : Nat) (isDw : Bool) : Bool :=
  let cinW := if isDw then 1 else inC
  w.shape == [outC, cinW, kh, kw] &&
  match b? with
  | none => true
  | some b => b.shape == [outC]

/-- Check logical shape compatibility for `CoreOp.conv`: either 4D → 4D, or 2D → 2D `1x1` dense
    (`kh = kw = sy = sx = 1`, `pads = [0, 0, 0, 0]`, `groups = 1`). -/
def convShapePairOk (inSh outSh : List Nat) (kh kw sy sx : Nat) (pads : Array Nat)
    (groups : Nat) : Bool :=
  match inSh.length, outSh.length with
  | 4, 4 => true
  | 2, 2 =>
    kh == 1 && kw == 1 && sy == 1 && sx == 1 && pads.toList == [0, 0, 0, 0] && groups == 1
  | _, _ => false

/-- Hardware-exact fp16 compute evaluation for one native `CoreOp.conv` node
    (supporting 4D `[1, C, H, W]` and 2D `[1, C]` `1x1` dense Linear/Gemm). -/
def evalCoreConvVal (kh kw sy sx : Nat) (pads : Array Nat) (groups : Nat)
    (act : ConvActivation) (x w : TensorVal UInt16) (b? : Option (TensorVal UInt16))
    (outTy : TensorType) : Option (List (TensorVal UInt16)) :=
  if outTy.dtype != .fp16 || !convShapePairOk x.shape outTy.shape.toList kh kw sy sx pads groups then
    none
  else match hIn : logicalToDims? x.shape, hOut : logicalToDims? outTy.shape.toList,
             extractConvAct? act with
    | some inD, some outD, some actDesc =>
      match checkCoreConvGeom? inD outD kh kw sy sx pads groups with
      | some (pt, pl, isDw) =>
        if coreConvWBShapeOk w b? inD.c outD.c kh kw isDw then
          let cinW := if isDw then 1 else inD.c
          let tx := tensorValToTensorLogical inD x hIn
          let readIn (ch y x : Nat) : UInt16 :=
            if hc : ch < inD.c ∧ y < inD.h ∧ x < inD.w then
              tx ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
            else 0x0000
          let weightAt (oc ci tp : Nat) : UInt16 :=
            let idx := (oc * cinW + ci) * (kh * kw) + tp
            if hi : idx < shapeProd w.shape then w.data ⟨idx, hi⟩ else 0x0000
          let bWords? : Option (Array UInt16) :=
            b?.map fun b =>
              Array.ofFn (n := outD.c) fun i =>
                if hi : i.val < shapeProd b.shape then b.data ⟨i.val, hi⟩ else 0x0000
          match effectiveConvBias? outD.c bWords? actDesc with
          | none => none
          | some effBias? =>
            let biasAt (oc : Nat) : UInt16 :=
              match effBias? with
              | none => 0x0000
              | some b => b.getD oc 0x0000
            let outT : Tensor UInt16 outD := fun ch r col =>
              actDesc.eval (evalNeConvPixel inD.h inD.w cinW kh kw sy sx pt pl isDw
                readIn weightAt biasAt ch.val r.val col.val)
            some [tensorToTensorValLogical outTy.shape.toList outD hOut outT]
        else none
      | none => none
    | _, _, _ => none

/-- Check native fp16 NE phase-convolution geometry on `CoreOp.phaseConv` parameters and return
    `(pt, pl, isDw)` if legal (matching `Vane/Spec/Machine.lean` `decodeNeConvCfg` and
    `stepNeConv` bit-for-bit). -/
def checkCorePhaseConvGeom? (inD outD : TensorDims) (kh kw sy sx : Nat) (pads : Array Nat)
    (groups hx vy : Nat) : Option (Nat × Nat × Bool) :=
  match pads.toList with
  | [pt, pl, pb, pr] =>
    let is1x1 := kh == 1 && kw == 1 && sy == 1 && sx == 1
    let groupOk :=
      if is1x1 then groups == 1 && pt == 0 && pl == 0 && pb == 0 && pr == 0
      else groups == 1 || (groups == inD.c && outD.c == inD.c)
    let isDw := !is1x1 && groups == inD.c && outD.c == inD.c && inD.c > 1
    let hout := (inD.h + pt + pb - kh) / sy + 1
    let wout := (inD.w + pl + pr - kw) / sx + 1
    let ok :=
      1 <= kh && kh <= 16 && 1 <= kw && kw <= 8 &&
      (sy == 1 || sy == 2) && (sx == 1 || sx == 2) &&
      (hx == 1 || hx == 2) && (vy == 1 || vy == 2) &&
      groupOk &&
      pt < kh && pl < kw && pb < kh && pr < kw &&
      inD.h + pt + pb >= kh && inD.w + pl + pr >= kw &&
      outD.h == hout * vy && outD.w == wout * hx &&
      outD.h <= 65535 && outD.w <= 65535 &&
      !(kh == 2 && pt == 0 && (hout - 1) * sy + 2 > inD.h) &&
      !(kw == 2 && pl == 0 && (wout - 1) * sx + 2 > inD.w)
    if ok then some (pt, pl, isDw) else none
  | _ => none

/-- Check weight `[Cout * vy * hx, cinW, kh, kw]` and optional bias `[Cout * vy * hx]` shapes
    for `evalCorePhaseConvVal`. -/
def corePhaseConvWBShapeOk (w : TensorVal UInt16) (b? : Option (TensorVal UInt16))
    (inC outC kh kw hx vy : Nat) (isDw : Bool) : Bool :=
  let cinW := if isDw then 1 else inC
  let totalLanes := outC * (hx * vy)
  w.shape == [totalLanes, cinW, kh, kw] &&
  match b? with
  | none => true
  | some b => b.shape == [totalLanes]

/-- Check logical shape compatibility for `CoreOp.phaseConv`: either 4D `[1, Cin, H, W]` →
    4D `[1, Cout, Hout*vy, Wout*hx]`, or 3D `[1, Cin, W]` → 3D `[1, Cout, Wout*hx]` with
    `kh = 1, sy = 1, pt = 0, pb = 0, vy = 1`. -/
def phaseConvShapePairOk (inSh outSh : List Nat) (kh sy : Nat) (pads : Array Nat)
    (vy : Nat) : Bool :=
  match inSh, outSh with
  | [1, _, _, _], [1, _, _, _] => true
  | [1, _, _], [1, _, _] =>
    match pads.toList with
    | [0, _, 0, _] => kh == 1 && sy == 1 && vy == 1
    | _ => false
  | _, _ => false

/-- Hardware-exact fp16 compute evaluation for one native `CoreOp.phaseConv` node
    (`hx, vy ∈ {1, 2}`, `edgePad : Bool`, FP16 weights `[Cout * vy * hx, cinW, kh, kw]`,
    optional FP16 bias `[Cout * vy * hx]`), matching `Vane/Spec/Machine.lean` `stepNeConv`
    bit-for-bit. -/
def evalCorePhaseConvVal (kh kw sy sx : Nat) (pads : Array Nat) (groups hx vy : Nat)
    (edgePad : Bool) (act : ConvActivation) (x w : TensorVal UInt16)
    (b? : Option (TensorVal UInt16)) (outTy : TensorType) : Option (List (TensorVal UInt16)) :=
  if outTy.dtype != .fp16 || !phaseConvShapePairOk x.shape outTy.shape.toList kh sy pads vy then
    none
  else match hIn : logicalToDims? x.shape, hOut : logicalToDims? outTy.shape.toList,
             extractConvAct? act with
    | some inD, some outD, some actDesc =>
      match checkCorePhaseConvGeom? inD outD kh kw sy sx pads groups hx vy with
      | some (pt, pl, isDw) =>
        if corePhaseConvWBShapeOk w b? inD.c outD.c kh kw hx vy isDw then
          let cinW := if isDw then 1 else inD.c
          let totalLanes := outD.c * (hx * vy)
          let tx := tensorValToTensorLogical inD x hIn
          let readIn (ch y x : Nat) : UInt16 :=
            if hc : ch < inD.c ∧ y < inD.h ∧ x < inD.w then
              tx ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
            else 0x0000
          let weightAt (lane ci tp : Nat) : UInt16 :=
            let idx := (lane * cinW + ci) * (kh * kw) + tp
            if hi : idx < shapeProd w.shape then w.data ⟨idx, hi⟩ else 0x0000
          let bWords? : Option (Array UInt16) :=
            b?.map fun b =>
              Array.ofFn (n := totalLanes) fun i =>
                if hi : i.val < shapeProd b.shape then b.data ⟨i.val, hi⟩ else 0x0000
          match effectiveConvBias? totalLanes bWords? actDesc with
          | none => none
          | some effBias? =>
            let biasAt (lane : Nat) : UInt16 :=
              match effBias? with
              | none => 0x0000
              | some b => b.getD lane 0x0000
            let outT : Tensor UInt16 outD := fun ch r col =>
              let qy := r.val / vy
              let py := r.val % vy
              let qx := col.val / hx
              let px := col.val % hx
              let lane := (ch.val * vy + py) * hx + px
              actDesc.eval (evalNeConvPixel inD.h inD.w cinW kh kw sy sx pt pl isDw
                readIn (fun _ ci tp => weightAt lane ci tp) (fun _ => biasAt lane)
                ch.val qy qx edgePad)
            some [tensorToTensorValLogical outTy.shape.toList outD hOut outT]
        else none
      | none => none
    | _, _, _ => none

/-- Hardware-exact fp16 compute evaluation for one modelled `CoreOp.pool` node
    (dispatching via `resolvePoolBackend` to `evalPePoolPixel` for `.pePool`,
    `evalNePoolPixel` for `.nePool` with `1 ≤ kh ≤ 15 ∧ 1 ≤ kw ≤ 8`, and
    `peReduceEvalTensor` for `.peReduceGlobal`). -/
def evalCorePoolVal (kind : PoolKind) (kh kw sh sw : Nat) (pad : PoolPad) (excl : Bool)
    (x : TensorVal UInt16) (outTy : TensorType) : Option (List (TensorVal UInt16)) :=
  if outTy.dtype != .fp16 then none
  else match parseDims4DList? x.shape, parseDims4D? outTy.shape with
    | some inD, some outD =>
      if hx : x.shape = [1, inD.c, inD.h, inD.w] then
        let pspec : PoolSpec := {
          target := .h16, op := kind, dims := inD,
          kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl
        }
        match resolvePoolBackend pspec with
        | .ok (backend, gh, gw) =>
          if outD.c == inD.c && outD.h == gh.out && outD.w == gw.out then
            let tx := tensorValToTensor inD x hx
            let readIn (ch y x : Nat) : UInt16 :=
              if hc : ch < inD.c ∧ y < inD.h ∧ x < inD.w then
                tx ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
              else 0x0000
            match backend with
            | .pePool =>
              if 1 <= kh && kh <= 5 && 1 <= kw && kw <= 5 &&
                 (gh.sEff == 1 || gh.sEff == 2) && (gw.sEff == 1 || gw.sEff == 2) &&
                 gh.padBefore < kh && gw.padBefore < kw then
                let pKind : PePoolKind := match kind with | .max => .max | .avg => .avg excl
                let outT : Tensor UInt16 outD := fun ch r col =>
                  evalPePoolPixel inD.h inD.w kh kw gh.sEff gw.sEff gh.padBefore gw.padBefore
                    pKind readIn ch.val r.val col.val
                some [tensorToTensorVal outD outT]
              else none
            | .nePool =>
              let avgPadOk : Bool := match kind with
                | .max => true
                | .avg => !excl || (gh.padBefore == 0 && gh.padAfter == 0 &&
                                    gw.padBefore == 0 && gw.padAfter == 0)
              if 1 <= kh && kh <= 15 && 1 <= kw && kw <= 8 &&
                 (gh.sEff == 1 || gh.sEff == 2) && (gw.sEff == 1 || gw.sEff == 2) &&
                 gh.padBefore < kh && gw.padBefore < kw && avgPadOk then
                let nKind : NePoolKind := match kind with
                  | .max => .max
                  | .avg => .avg (invF16 (kh * kw))
                let outT : Tensor UInt16 outD := fun ch r col =>
                  evalNePoolPixel inD.h inD.w kh kw gh.sEff gw.sEff gh.padBefore gw.padBefore
                    nKind readIn ch.val r.val col.val
                some [tensorToTensorVal outD outT]
              else none
            | .peReduceGlobal =>
              if inD.c <= 65535 && inD.h <= 65535 && inD.w <= 65535 &&
                 outD.c == inD.c && outD.h == 1 && outD.w == 1 then
                let redOp : ReduceOp := match kind with | .max => .max | .avg => .mean
                let count := inD.h * inD.w
                let rKind := peReduceKindOf redOp count 0
                let outT := peReduceEvalTensor inD outD false true rKind tx
                some [tensorToTensorVal outD outT]
              else none
          else none
        | .error _ => none
      else none
    | _, _ => none

/-- Parse 4D CoreIR reduction axes (requiring a non-empty subset of `{1, 2, 3}`),
    returning `(reduceC, reduceH, reduceW)`. -/
def parseCoreReduceAxes? (axes : Array Nat) : Option (Bool × Bool × Bool) :=
  let rec go : List Nat → Bool → Bool → Bool → Option (Bool × Bool × Bool)
    | [], rc, rh, rw => if rc || rh || rw then some (rc, rh, rw) else none
    | ax :: rest, rc, rh, rw =>
      if ax == 1 then go rest true rh rw
      else if ax == 2 then go rest rc true rw
      else if ax == 3 then go rest rc rh true
      else none
  go axes.toList false false false

/-- Core pure zero-`Float` tensor evaluator for `CoreOp.reduce`, returning `some outT` for all
    modelled reductions (native `.peReduce`, native `.neChannelReduce`, and composite C-axis
    reductions on `W > 1`).

    Hardware arithmetic note: the `W > 1` NE channel-reduction path accumulates in signed
    Q15.16 fixed-point, saturating partial sums at `±32768` (`±Inf`) and flushing sub-`2⁻¹⁶`
    products to zero before multiplying by `neScale` (`evalNeChannelReducePixel`), whereas
    `W = 1` or W-reducing paths execute on the PE using its 24-bit floating-point accumulator
    (`evalPeReduceCell`). -/
def evalCoreReduceTensor? (op : ReduceOp) (rc rh rw : Bool) (eps : UInt16)
    (inD outD : TensorDims) (tx : Tensor UInt16 inD) : Option (Tensor UInt16 outD) :=
  let expOutC := if rc then 1 else inD.c
  let expOutH := if rh then 1 else inD.h
  let expOutW := if rw then 1 else inD.w
  if outD.c != expOutC || outD.h != expOutH || outD.w != expOutW then none
  else if rw || inD.w == 1 then
    let epsOk : Bool := !op.usesEps ||
      (f16IsFinite eps && !((eps &&& 0x8000) != 0 && (eps &&& 0x7fff) != 0))
    if inD.c <= 65535 && inD.h <= 65535 && inD.w <= 65535 && epsOk then
      let count := (if rc then inD.c else 1) * (if rh then inD.h else 1) * inD.w
      let rKind := peReduceKindOf op count eps
      some (peReduceEvalTensor inD outD rc rh rKind tx)
    else none
  else if rc && !rh && !rw && inD.w > 1 then
    if op.isNeChannelSupported then
      let nKind? : Option NeChannelReduceKind := match op with
        | .max => some .max
        | .min => some .min
        | .sum => some (.sum 0x3c00)
        | .mean => if inD.c <= 16384 then some (.sum (invF16 inD.c)) else none
        | _ => none
      match nKind? with
      | some nKind =>
        if inD.c <= 65535 then
          let readIn (ch y x : Nat) : UInt16 :=
            if hc : ch < inD.c ∧ y < inD.h ∧ x < inD.w then
              tx ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
            else 0x0000
          some (fun _ r col => evalNeChannelReducePixel inD.c nKind readIn r.val col.val)
        else none
      | none => none
    else if inD.c <= 65535 then
      let tSq : Tensor UInt16 inD := fun ch r col => evalDagUnaryOp .peSquare (tx ch r col)
      let readSq (ch y x : Nat) : UInt16 :=
        if hc : ch < inD.c ∧ y < inD.h ∧ x < inD.w then
          tSq ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
        else 0x0000
      match op with
      | .rsqrtMeanSquare | .rsqrtSumSquare =>
        let epsOk : Bool := f16IsFinite eps && !((eps &&& 0x8000) != 0 && (eps &&& 0x7fff) != 0)
        if !epsOk || (op == .rsqrtMeanSquare && inD.c > 16384) then none
        else match extractNeActOp? (.lut (.rsqrt 0.0)) with
          | none => none
          | some actOp =>
            let rKind : NeChannelReduceKind :=
              if op == .rsqrtMeanSquare then .sum (invF16 inD.c) else .sum 0x3c00
            let tRd : Tensor UInt16 outD := fun _ r col =>
              evalNeChannelReducePixel inD.c rKind readSq r.val col.val
            let tPre : Tensor UInt16 outD :=
              if (eps &&& 0x7fff) == 0 then tRd
              else fun ch r col => evalDagUnaryOp (.peChain none (some eps) none) (tRd ch r col)
            some (fun ch r col => evalDagUnaryOp (.neAct actOp) (tPre ch r col))
      | .sumSquare =>
        some (fun _ r col => evalNeChannelReducePixel inD.c (.sum 0x3c00) readSq r.val col.val)
      | .l2 =>
        match extractNeActOp? (.lut .sqrt) with
        | none => none
        | some actOp =>
          let tRd : Tensor UInt16 outD := fun _ r col =>
            evalNeChannelReducePixel inD.c (.sum 0x3c00) readSq r.val col.val
          some (fun ch r col => evalDagUnaryOp (.neAct actOp) (tRd ch r col))
      | .invSum =>
        match extractNeActOp? (.lut .inverse) with
        | none => none
        | some actOp =>
          let readIn (ch y x : Nat) : UInt16 :=
            if hc : ch < inD.c ∧ y < inD.h ∧ x < inD.w then
              tx ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
            else 0x0000
          let tRd : Tensor UInt16 outD := fun _ r col =>
            evalNeChannelReducePixel inD.c (.sum 0x3c00) readIn r.val col.val
          some (fun ch r col => evalDagUnaryOp (.neAct actOp) (tRd ch r col))
      | _ => none
    else none
  else none

/-- Parse logical CoreIR reduction axes for rank `2`, `3`, or `4`, returning
    `(reduceC, reduceH, reduceW)` on the canonical physical 4D layout, matching
    `Vane.Backend.LayoutSelect` lines 1061-1077 bit-for-bit. -/
def parseCoreReduceAxesLogical? (rank : Nat) (axes : Array Nat) : Option (Bool × Bool × Bool) :=
  if axes.isEmpty then none
  else if rank == 4 then parseCoreReduceAxes? axes
  else if rank == 3 then
    if axes.all (· == 2) then some (false, false, true) else none
  else if rank == 2 then
    if axes.all (· == 1) then some (true, false, false) else none
  else none

/-- Expected logical output shape of a `keepDims = true` reduction on `inSh` with physical axes
    `(rc, rh, rw)`. -/
def expectedReduceLogicalShape? (inSh : List Nat) (rc rh rw : Bool) : Option (List Nat) :=
  match inSh with
  | [1, c, h, w] => some [1, if rc then 1 else c, if rh then 1 else h, if rw then 1 else w]
  | [h, m, _] => if !rc && !rh && rw then some [h, m, 1] else none
  | [1, _] => if rc && !rh && !rw then some [1, 1] else none
  | _ => none

/-- Hardware-exact fp16 compute evaluation for one modelled `CoreOp.reduce` node,
    supporting 4D (`{1,2,3}`), 3D (`axis = 2`), and 2D (`axis = 1`), matching all lowering paths
    in `Vane.Backend.LayoutSelect`. -/
def evalCoreReduceVal (op : ReduceOp) (axes : Array Nat) (keepDims : Bool) (eps : UInt16)
    (x : TensorVal UInt16) (outTy : TensorType) : Option (List (TensorVal UInt16)) :=
  if !keepDims || outTy.dtype != .fp16 then none
  else match hIn : logicalToDims? x.shape, hOut : logicalToDims? outTy.shape.toList,
             parseCoreReduceAxesLogical? x.shape.length axes with
    | some inD, some outD, some (rc, rh, rw) =>
      if expectedReduceLogicalShape? x.shape rc rh rw == some outTy.shape.toList then
        (evalCoreReduceTensor? op rc rh rw eps inD outD (tensorValToTensorLogical inD x hIn)).map
          fun outT => [tensorToTensorValLogical outTy.shape.toList outD hOut outT]
      else none
    | _, _, _ => none

/-- Parse a modelled 4D or head-stacked `CoreOp.matmul` mode, returning
    `some (is4D, heads, m, k, n)` matching `Vane.Backend.LayoutSelect` bit-for-bit. -/
def parseCoreMatmulMode? (trA trB : Bool) (scaleBits : UInt16)
    (aD bD outD : TensorDims) : Option (Bool × Nat × Nat × Nat × Nat) :=
  if !f16IsFinite scaleBits || (scaleBits &&& 0x7fff) == 0 then none
  else
    let checkBounds (heads m k n : Nat) : Bool :=
      heads > 0 && heads <= 65535 &&
      m > 0 && m <= 2048 &&
      k > 0 && k <= 65535 &&
      n > 0 && n <= 65535 &&
      alignUp (2 * k) 64 <= 0x10000 &&
      (!trA || k <= 128) &&
      (!trB || n <= 128)
    let (m4, ka4) := if trA then (aD.w, aD.h) else (aD.h, aD.w)
    let (kb4, n4) := if trB then (bD.w, bD.h) else (bD.h, bD.w)
    let is4DMatchingOut : Bool :=
      aD.c == bD.c && ka4 == kb4 &&
      outD.c == aD.c && outD.h == m4 && outD.w == n4
    if aD.h > 1 || bD.h > 1 || is4DMatchingOut then
      if is4DMatchingOut && checkBounds aD.c m4 ka4 n4 then
        some (true, aD.c, m4, ka4, n4)
      else none
    else
      let dims? : Option (Nat × Nat × Nat × Nat) :=
        if !trA && !trB then
          if aD.w > 0 && bD.c % aD.w == 0 then
            let h := bD.c / aD.w
            if h > 0 && aD.c % h == 0 then some (h, aD.c / h, aD.w, bD.w) else none
          else none
        else if trA && !trB then
          if aD.c == bD.c then some (1, aD.w, aD.c, bD.w) else none
        else if !trA && trB then
          if aD.w == bD.w then some (1, aD.c, aD.w, bD.c) else none
        else
          if aD.c == bD.w then some (1, aD.w, aD.c, bD.c) else none
      match dims? with
      | some (heads, m, k, n) =>
        if outD.c == heads * m && outD.h == 1 && outD.w == n && checkBounds heads m k n then
          some (false, heads, m, k, n)
        else none
      | none => none

/-- Parse a modelled 3D `[H, M, K]`, 4D `[1, H, M, K]`, or head-stacked `[1, H*M, 1, K]`
    `CoreOp.matmul` mode, returning `some (is4D, heads, m, k, n)` matching
    `Vane.Backend.LayoutSelect` bit-for-bit. -/
def parseCoreMatmulModeLogical? (trA trB : Bool) (scaleBits : UInt16)
    (aSh bSh outSh : List Nat) (aD bD outD : TensorDims) :
    Option (Bool × Nat × Nat × Nat × Nat) :=
  if !f16IsFinite scaleBits || (scaleBits &&& 0x7fff) == 0 then none
  else
    let checkBounds (heads m k n : Nat) : Bool :=
      heads > 0 && heads <= 65535 &&
      m > 0 && m <= 2048 &&
      k > 0 && k <= 65535 &&
      n > 0 && n <= 65535 &&
      alignUp (2 * k) 64 <= 0x10000 &&
      (!trA || k <= 128) &&
      (!trB || n <= 128)
    match aSh, bSh, outSh with
    | [hA, rA, cA], [hB, rB, cB], [hO, mO, nO] =>
      let (m, ka) := if trA then (cA, rA) else (rA, cA)
      let (kb, n) := if trB then (cB, rB) else (rB, cB)
      if hA == hB && ka == kb && hO == hA && mO == m && nO == n &&
         aD == { c := hA * rA, h := 1, w := cA } &&
         bD == { c := hB * rB, h := 1, w := cB } &&
         outD == { c := hO * mO, h := 1, w := nO } &&
         checkBounds hA m ka n then
        some (false, hA, m, ka, n)
      else none
    | [1, _, _, _], [1, _, _, _], [1, _, _, _] =>
      parseCoreMatmulMode? trA trB scaleBits aD bD outD
    | _, _, _ => none

/-- Hardware-exact fp16 compute evaluation for one modelled `CoreOp.matmul` node
    (supporting 3D `[H, M/K, K/M]`, 4D `[1, H, M/K, K/M]`, and head-stacked `[1, H*M/K, 1, K/M]`
    inputs, including exact NaN normalization semantics of `packA`/`packB` and `trA`/`trB`). -/
def evalCoreMatmulVal (trA trB : Bool) (scaleBits : UInt16)
    (a b : TensorVal UInt16) (outTy : TensorType) : Option (List (TensorVal UInt16)) :=
  if outTy.dtype != .fp16 then none
  else match hA : logicalToDims? a.shape, hB : logicalToDims? b.shape,
             hOut : logicalToDims? outTy.shape.toList with
    | some aD, some bD, some outD =>
      match parseCoreMatmulModeLogical? trA trB scaleBits a.shape b.shape outTy.shape.toList aD bD outD with
      | some (is4D, _, m, k, _) =>
        let ta := tensorValToTensorLogical aD a hA
        let tb := tensorValToTensorLogical bD b hB
        let normA : Bool := (is4D && aD.h != 1) || trA
        let normB : Bool := (is4D && bD.h != 1) || trB
        let rA := if trA then k else m
        let rB := if trB then outD.w else k
        let readA (bi mi ki : Nat) : UInt16 :=
          let v :=
            if is4D then
              let rr := if trA then ki else mi
              let cc := if trA then mi else ki
              if hc : bi < aD.c ∧ rr < aD.h ∧ cc < aD.w then
                ta ⟨bi, hc.1⟩ ⟨rr, hc.2.1⟩ ⟨cc, hc.2.2⟩
              else 0x0000
            else
              let chA := bi * rA + (if trA then ki else mi)
              let cc := if trA then mi else ki
              if hc : chA < aD.c ∧ 0 < aD.h ∧ cc < aD.w then
                ta ⟨chA, hc.1⟩ ⟨0, hc.2.1⟩ ⟨cc, hc.2.2⟩
              else 0x0000
          if normA then neNorm v else v
        let readB (bi ni ki : Nat) : UInt16 :=
          let v :=
            if is4D then
              let rr := if trB then ni else ki
              let cc := if trB then ki else ni
              if hc : bi < bD.c ∧ rr < bD.h ∧ cc < bD.w then
                tb ⟨bi, hc.1⟩ ⟨rr, hc.2.1⟩ ⟨cc, hc.2.2⟩
              else 0x0000
            else
              let chB := bi * rB + (if trB then ni else ki)
              let cc := if trB then ki else ni
              if hc : chB < bD.c ∧ 0 < bD.h ∧ cc < bD.w then
                tb ⟨chB, hc.1⟩ ⟨0, hc.2.1⟩ ⟨cc, hc.2.2⟩
              else 0x0000
          if normB then neNorm v else v
        let outT : Tensor UInt16 outD := fun ch r col =>
          let bi := if is4D then ch.val else ch.val / m
          let mi := if is4D then r.val else ch.val % m
          evalNeMatmulCell k scaleBits (readA bi mi) (readB bi col.val)
        some [tensorToTensorValLogical outTy.shape.toList outD hOut outT]
      | none => none
    | _, _, _ => none

/-- Context-free hardware-exact fp16 compute evaluation for `CoreOp.elemBinary` (`add`, `sub`,
    `mul`, `max`, `min`, `div`) over 2D `[1, C]`, 3D `[H, M, K]`, and 4D `[1, C, H, W]` outputs
    with rank-aligned broadcasting (matching `LayoutSelect.resolveBroadcast` including the 3D
    `(H, M)` rule). `.div` is defined uniformly via the hardware inverse LUT followed by PE fp16
    multiply (`peF16Binary .mul a (invAct.eval b)`). -/
def evalCoreBinaryVal (bop : ElemBinaryOp) (x z : TensorVal UInt16) (outTy : TensorType) :
    Option (List (TensorVal UInt16)) :=
  if outTy.dtype != .fp16 then none
  else
    let outSh := outTy.shape.toList
    if max x.shape.length z.shape.length != outSh.length then none
    else match hOut : logicalToDims? outSh with
    | none => none
    | some outD =>
      match alignToLogical? x.shape outSh, alignToLogical? z.shape outSh with
      | some dx, some dz =>
        if h : shapeProd x.shape = dx.c * (dx.h * dx.w) ∧
               shapeProd z.shape = dz.c * (dz.h * dz.w) ∧
               outD = bcastDims dx dz then
          if hb : BcastValid dx outD ∧ BcastValid dz outD then
            let tx := tensorValToTensorAligned dx x h.1
            let tz := tensorValToTensorAligned dz z h.2.1
            match coreBinaryToPeBinOp? bop with
            | some peBin =>
              let outT : Tensor UInt16 outD := fun ch r col =>
                peF16Binary (peBinOpToMachine peBin)
                  (tx.bget hb.1 ch r col)
                  (tz.bget hb.2 ch r col)
              some [tensorToTensorValLogical outSh outD hOut outT]
            | none =>
              match extractNeActOp? (.lut .inverse) with
              | some invAct =>
                let outT : Tensor UInt16 outD := fun ch r col =>
                  peF16Binary .mul
                    (tx.bget hb.1 ch r col)
                    (invAct.eval (tz.bget hb.2 ch r col))
                some [tensorToTensorValLogical outSh outD hOut outT]
              | none => none
          else none
        else none
      | _, _ => none

/-- Hardware-exact fp16 compute evaluation for one modelled `CoreOp.elemUnary` node over 2D/3D/4D
    logical shapes, covering single-node PE unary ops as well as composite `.log`
    (`log2Act → * f16Ln2`) and `.softplus` (`expAct → + f16PosOne → log2Act → * f16Ln2`). -/
def evalCoreUnaryVal (uop : ElemUnaryOp) (x : TensorVal UInt16) (outTy : TensorType) :
    Option (List (TensorVal UInt16)) :=
  if outTy.dtype != .fp16 then none
  else match hOut : logicalToDims? outTy.shape.toList with
    | none => none
    | some outD =>
      if hsh : x.shape = outTy.shape.toList then
        let tx := tensorValToTensorLogical outD x (hsh ▸ hOut)
        match coreUnaryToDagOp? uop with
        | some dagOp =>
          some [tensorToTensorValLogical outTy.shape.toList outD hOut
            (fun ch r col => evalDagUnaryOp dagOp (tx ch r col))]
        | none =>
          match uop with
          | .log =>
            match extractNeActOp? (.lut .log2) with
            | some log2Act =>
              some [tensorToTensorValLogical outTy.shape.toList outD hOut fun ch r col =>
                evalDagUnaryOp (.peChain none none (some f16Ln2))
                  (evalDagUnaryOp (.neAct log2Act) (tx ch r col))]
            | none => none
          | .softplus =>
            match extractNeActOp? (.lut .exp), extractNeActOp? (.lut .log2) with
            | some expAct, some log2Act =>
              some [tensorToTensorValLogical outTy.shape.toList outD hOut fun ch r col =>
                evalDagUnaryOp (.peChain none none (some f16Ln2))
                  (evalDagUnaryOp (.neAct log2Act)
                    (evalDagUnaryOp (.peChain none (some f16PosOne) none)
                      (evalDagUnaryOp (.neAct expAct) (tx ch r col))))]
            | _, _ => none
          | _ => none
      else none

/-- Hardware-exact fp16 compute evaluator for modelled `CoreOp`s over `TensorVal UInt16`. -/
def coreFp16EvalCompute :
    CoreOp → List (TensorVal UInt16) → List TensorType → Option (List (TensorVal UInt16))
  | .const payload, [], [outTy] =>
    if !outTy.hasPositiveDims then none
    else match constPayloadToF16Words? payload outTy.dtype (shapeProd outTy.shape.toList) with
      | some words =>
        some [{
          shape := outTy.shape.toList
          data := fun idx => words.getD idx.val 0x0000
        }]
      | none => none
  | .conv kh kw sh sw pads groups hasBias act, ins, [outTy] =>
    match ins with
    | [x, w] =>
      if hasBias then none
      else evalCoreConvVal kh kw sh sw pads groups act x w none outTy
    | [x, w, b] =>
      if !hasBias then none
      else evalCoreConvVal kh kw sh sw pads groups act x w (some b) outTy
    | _ => none
  | .phaseConv kh kw sh sw pads groups hx vy edgePad hasBias act, ins, [outTy] =>
    match ins with
    | [x, w] =>
      if hasBias then none
      else evalCorePhaseConvVal kh kw sh sw pads groups hx vy edgePad act x w none outTy
    | [x, w, b] =>
      if !hasBias then none
      else evalCorePhaseConvVal kh kw sh sw pads groups hx vy edgePad act x w (some b) outTy
    | _ => none
  | .elemUnary uop, [x], [outTy] =>
    evalCoreUnaryVal uop x outTy
  | .elemBinary bop, [x, z], [outTy] =>
    evalCoreBinaryVal bop x z outTy
  | .lut act, [x], [outTy] =>
    if outTy.dtype != .fp16 then none
    else match extractNeActOp? act, hOut : logicalToDims? outTy.shape.toList with
      | some actOp, some outD =>
        if hsh : x.shape = outTy.shape.toList then
          let tx := tensorValToTensorLogical outD x (hsh ▸ hOut)
          some [tensorToTensorValLogical outTy.shape.toList outD hOut
            (fun ch r col => actOp.eval (tx ch r col))]
        else none
      | _, _ => none
  | .pool kind kh kw sh sw pad excl, [x], [outTy] =>
    evalCorePoolVal kind kh kw sh sw pad excl x outTy
  | .reduce op axes keepDims eps, [x], [outTy] =>
    evalCoreReduceVal op axes keepDims eps x outTy
  | .matmul trA trB scaleBits, [a, b], [outTy] =>
    evalCoreMatmulVal trA trB scaleBits a b outTy
  | _, _, _ => none

private theorem evalCoreConvVal_len (kh kw sy sx : Nat) (pads : Array Nat) (groups : Nat)
    (act : ConvActivation) (x w : TensorVal UInt16) (b? : Option (TensorVal UInt16))
    (outTy : TensorType) (outs : List (TensorVal UInt16))
    (h : evalCoreConvVal kh kw sy sx pads groups act x w b? outTy = some outs) :
    outs.length = 1 := by
  unfold evalCoreConvVal at h
  repeat
    try dsimp only at h
    first
    | (cases h; try rfl)
    | split at h

private theorem evalCorePhaseConvVal_len (kh kw sy sx : Nat) (pads : Array Nat) (groups hx vy : Nat)
    (edgePad : Bool) (act : ConvActivation) (x w : TensorVal UInt16) (b? : Option (TensorVal UInt16))
    (outTy : TensorType) (outs : List (TensorVal UInt16))
    (h : evalCorePhaseConvVal kh kw sy sx pads groups hx vy edgePad act x w b? outTy = some outs) :
    outs.length = 1 := by
  unfold evalCorePhaseConvVal at h
  repeat
    try dsimp only at h
    first
    | (cases h; try rfl)
    | split at h

private theorem evalCorePoolVal_len (kind : PoolKind) (kh kw sh sw : Nat) (pad : PoolPad) (excl : Bool)
    (x : TensorVal UInt16) (outTy : TensorType) (outs : List (TensorVal UInt16))
    (h : evalCorePoolVal kind kh kw sh sw pad excl x outTy = some outs) :
    outs.length = 1 := by
  unfold evalCorePoolVal at h
  repeat
    try dsimp only at h
    first
    | (cases h; try rfl)
    | split at h

private theorem evalCoreReduceVal_len (op : ReduceOp) (axes : Array Nat) (keepDims : Bool) (eps : UInt16)
    (x : TensorVal UInt16) (outTy : TensorType) (outs : List (TensorVal UInt16))
    (h : evalCoreReduceVal op axes keepDims eps x outTy = some outs) :
    outs.length = 1 := by
  unfold evalCoreReduceVal at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases hT : evalCoreReduceTensor? op _ _ _ eps _ _ _ with
        | none => rw [hT] at h; cases h
        | some t => rw [hT] at h; cases h; rfl
      · cases h
    · cases h

private theorem evalCoreMatmulVal_len (trA trB : Bool) (scaleBits : UInt16)
    (a b : TensorVal UInt16) (outTy : TensorType) (outs : List (TensorVal UInt16))
    (h : evalCoreMatmulVal trA trB scaleBits a b outTy = some outs) :
    outs.length = 1 := by
  unfold evalCoreMatmulVal at h
  repeat
    try dsimp only at h
    first
    | (cases h; try rfl)
    | split at h

private theorem evalCoreBinaryVal_len (bop : ElemBinaryOp) (x z : TensorVal UInt16)
    (outTy : TensorType) (outs : List (TensorVal UInt16))
    (h : evalCoreBinaryVal bop x z outTy = some outs) :
    outs.length = 1 := by
  unfold evalCoreBinaryVal at h
  repeat
    try dsimp only at h
    first
    | (cases h; try rfl)
    | split at h

private theorem evalCoreUnaryVal_len (uop : ElemUnaryOp) (x : TensorVal UInt16)
    (outTy : TensorType) (outs : List (TensorVal UInt16))
    (h : evalCoreUnaryVal uop x outTy = some outs) :
    outs.length = 1 := by
  unfold evalCoreUnaryVal at h
  repeat
    try dsimp only at h
    first
    | (cases h; try rfl)
    | split at h

theorem coreFp16EvalCompute_len :
    ∀ op ins outTys outs, coreFp16EvalCompute op ins outTys = some outs →
      outs.length = outTys.length := by
  intro op ins outTys outs h
  unfold coreFp16EvalCompute at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h; rfl
      · cases h
  · split at h
    · split at h
      · cases h
      · exact evalCoreConvVal_len _ _ _ _ _ _ _ _ _ _ _ _ h
    · split at h
      · cases h
      · exact evalCoreConvVal_len _ _ _ _ _ _ _ _ _ _ _ _ h
    · cases h
  · split at h
    · split at h
      · cases h
      · exact evalCorePhaseConvVal_len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    · split at h
      · cases h
      · exact evalCorePhaseConvVal_len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    · cases h
  · exact evalCoreUnaryVal_len _ _ _ _ h
  · exact evalCoreBinaryVal_len _ _ _ _ _ h
  · split at h
    · cases h
    · split at h
      · split at h
        · cases h; rfl
        · cases h
      · cases h
  · exact evalCorePoolVal_len _ _ _ _ _ _ _ _ _ _ h
  · exact evalCoreReduceVal_len _ _ _ _ _ _ _ h
  · exact evalCoreMatmulVal_len _ _ _ _ _ _ _ h
  · cases h

/-- Concrete hardware-exact fp16 `OpSemantics CoreOp UInt16` built via `mkCoreSemantics`. -/
def coreFp16Sem : OpSemantics CoreOp UInt16 :=
  mkCoreSemantics coreFp16EvalCompute coreFp16EvalCompute_len

-- ============================================================================
-- 2b. Quantized/Palettized Hardware-Exact `OpSemantics CoreOp CoreQuantScalar`
-- ============================================================================

/-- Check whether `qWeights` matches a `QuantFormat` tag from `CoreOp.dequantize fmt`. -/
def QuantConvWeights.matchesFormat (fmt : QuantFormat) : QuantConvWeights → Bool
  | .pal wWidth _ _ => fmt == .pal wWidth
  | .int wKind _ _ _ _ _ => fmt.isInteger && fmt.wKind == wKind

/-- Tagged scalar value for hardware-exact CoreIR semantics supporting both standard fp16 tensors
    and native quantized/palettized weights (`CoreOp.const (.quant q)` → `CoreOp.dequantize fmt` →
    `CoreOp.conv`). Pure zero-`Float`. -/
inductive CoreQuantScalar where
  | fp16 (bits : UInt16)
  | quantPal (wWidth : Nat) (code : UInt8) (val : UInt16)
  | quantInt (wKind : UInt32) (code : UInt8) (zp? : Option UInt8)
      (scale : UInt16) (scalePexp : Nat) (forcedBiasShift? : Option Nat)
  | deqPal (wWidth : Nat) (code : UInt8) (val : UInt16)
  | deqInt (wKind : UInt32) (code : UInt8) (zp? : Option UInt8)
      (scale : UInt16) (scalePexp : Nat) (forcedBiasShift? : Option Nat)
  deriving Repr, BEq, DecidableEq

/-- Lift an fp16 `TensorVal UInt16` into `TensorVal CoreQuantScalar`. -/
def liftFp16Tensor (t : TensorVal UInt16) : TensorVal CoreQuantScalar where
  shape := t.shape
  data := fun i => .fp16 (t.data i)

/-- Check whether every element of `t : TensorVal CoreQuantScalar` is `.fp16 _`. -/
def isAllFp16Tensor (t : TensorVal CoreQuantScalar) : Bool :=
  (List.range (shapeProd t.shape)).all fun i =>
    if h : i < shapeProd t.shape then
      match t.data ⟨i, h⟩ with
      | .fp16 _ => true
      | _ => false
    else true

/-- Unlift a pure-fp16 `TensorVal CoreQuantScalar` back to `TensorVal UInt16` (`none` if any
    element is a quantized/dequantized weight tag). -/
def unliftFp16Tensor? (t : TensorVal CoreQuantScalar) : Option (TensorVal UInt16) :=
  if isAllFp16Tensor t then
    some {
      shape := t.shape
      data := fun i => match t.data i with | .fp16 u => u | _ => 0x0000
    }
  else none

/-- Unlift a list of pure-fp16 `TensorVal CoreQuantScalar`s to `List (TensorVal UInt16)`. -/
def unliftFp16Tensors? : List (TensorVal CoreQuantScalar) → Option (List (TensorVal UInt16))
  | [] => some []
  | t :: ts =>
    match unliftFp16Tensor? t, unliftFp16Tensors? ts with
    | some u, some us => some (u :: us)
    | _, _ => none

/-- Lift an fp16 `Env UInt16` into `Env CoreQuantScalar`. -/
def liftFp16Env (env : Env UInt16) : Env CoreQuantScalar :=
  fun v => (env v).map liftFp16Tensor

/-- Project the pure-fp16 bindings of an `Env CoreQuantScalar` to `Env UInt16`. -/
def unliftFp16Env (qEnv : Env CoreQuantScalar) : Env UInt16 :=
  fun v => (qEnv v).bind unliftFp16Tensor?

/-- Build the `TensorVal CoreQuantScalar` produced by `CoreOp.const (.quant q)` for validated
    `qWeights` of shape `[cout, cin, kh, kw]`. -/
def quantWeightsToTensorVal (cout cin kh kw : Nat) (qWeights : QuantConvWeights) :
    TensorVal CoreQuantScalar where
  shape := [cout, cin, kh, kw]
  data := fun idx =>
    match qWeights with
    | .pal wWidth pal codes =>
      let c := codes.getD idx.val 0
      .quantPal wWidth c (pal.getD c.toNat 0x0000)
    | .int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift? =>
      let inner := cin * (kh * kw)
      let oc := if inner == 0 then 0 else idx.val / inner
      let c := Vane.Spec.Machine.intCodeAt codes idx.val
      let zp? := zeroPoints?.map fun zps => zps.getD oc 0
      let sc := if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD oc 0x3c00
      .quantInt wKind c zp? sc scalePexp forcedBiasShift?

/-- Check whether every element of `qVal` is a quantized weight matching `fmt`. -/
def isQuantTensorOfFormat (fmt : QuantFormat) (qVal : TensorVal CoreQuantScalar) : Bool :=
  fmt.isValid &&
  (List.range (shapeProd qVal.shape)).all fun i =>
    if h : i < shapeProd qVal.shape then
      match qVal.data ⟨i, h⟩ with
      | .quantPal wWidth _ _ => fmt == .pal wWidth
      | .quantInt wKind _ _ _ _ _ => fmt.isInteger && fmt.wKind == wKind
      | _ => false
    else true

/-- Hardware-exact evaluation of `CoreOp.dequantize fmt` on a quantized constant tensor. -/
def evalCoreDeqVal (fmt : QuantFormat) (qVal : TensorVal CoreQuantScalar)
    (outTy : TensorType) : Option (List (TensorVal CoreQuantScalar)) :=
  if outTy.dtype != .fp16 || outTy.shape.toList != qVal.shape || !isQuantTensorOfFormat fmt qVal then
    none
  else
    some [{
      shape := qVal.shape
      data := fun idx =>
        match qVal.data idx with
        | .quantPal wWidth c v => .deqPal wWidth c v
        | .quantInt wKind c zp? sc pexp fbs? => .deqInt wKind c zp? sc pexp fbs?
        | other => other
    }]

/-- Pure zero-`Float` tensor evaluator for `CoreOp.conv` with a `CoreOp.dequantize`-produced
    quantized/palettized weight tensor `w : TensorVal CoreQuantScalar`. -/
def evalCoreConvQuantOutTensor? (kh kw pt pl : Nat) (act : ConvActDesc)
    (inD outD : TensorDims) (tx : Tensor UInt16 inD) (w : TensorVal CoreQuantScalar)
    (bWords? : Option (Array UInt16)) : Option (Tensor UInt16 outD) :=
  let bFiniteOk : Bool := match bWords? with | none => true | some bs => bs.all f16IsFinite
  if !bFiniteOk then none
  else
    let taps := kh * kw
    let nW := shapeProd w.shape
    if hPos : 0 < nW then
      match w.data ⟨0, hPos⟩ with
      | .deqPal wWidth _ _ =>
        let palOk := (QuantFormat.pal wWidth).isValid &&
          (List.range nW).all fun i =>
            if hi : i < nW then
              match w.data ⟨i, hi⟩ with
              | .deqPal ww _ v => ww == wWidth && f16IsFinite v
              | _ => false
            else true
        if !palOk || !act.quantSupported true then none
        else
          let readIn (ch y x : Nat) : UInt16 :=
            if hc : ch < inD.c ∧ y < inD.h ∧ x < inD.w then
              tx ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
            else 0x0000
          let weightAt (oc ci tp : Nat) : UInt16 :=
            let idx := (oc * inD.c + ci) * taps + tp
            if hi : idx < nW then
              match w.data ⟨idx, hi⟩ with | .deqPal _ _ v => v | _ => 0x0000
            else 0x0000
          let biasAt (oc : Nat) : UInt16 :=
            match bWords? with | none => 0x0000 | some bs => bs.getD oc 0x0000
          some fun ch r col =>
            act.eval (evalNeConvPixel inD.h inD.w inD.c kh kw 1 1 pt pl false
              readIn weightAt biasAt ch.val r.val col.val)
      | .deqInt wKind _ zp0? _ scalePexp forcedBiasShift? =>
        let hasZP := zp0?.isSome
        let inner := inD.c * taps
        let fbsOk := match forcedBiasShift? with | none => true | some fbs => fbs <= maxQuantBiasShift
        let metaOk := isIntegerWeightKind wKind && scalePexp <= maxQuantScalePexp && fbsOk &&
          (List.range outD.c).all fun oc =>
            let baseIdx := oc * inner
            if hb : baseIdx < nW then
              match w.data ⟨baseIdx, hb⟩ with
              | .deqInt wk0 _ rZp? rSc pexp0 fbs0? =>
                wk0 == wKind && pexp0 == scalePexp && fbs0? == forcedBiasShift? &&
                rZp?.isSome == hasZP &&
                f16IsFinite rSc && rSc != 0 && (rSc &&& 0x8000) == 0 &&
                (List.range inner).all fun j =>
                  if hj : baseIdx + j < nW then
                    match w.data ⟨baseIdx + j, hj⟩ with
                    | .deqInt wk _ zp? sc pexp fbs? =>
                      wk == wKind && pexp == scalePexp && fbs? == forcedBiasShift? &&
                      zp? == rZp? && sc == rSc
                    | _ => false
                  else true
              | _ => false
            else false
        if !metaOk || !act.quantSupported false then none
        else
          let codes : Array UInt8 := Array.ofFn (n := outD.c * inD.c * taps) fun i =>
            if hi : i.val < nW then
              match w.data ⟨i.val, hi⟩ with | .deqInt _ c _ _ _ _ => c | _ => 0
            else 0
          let scales : Array UInt16 := Array.ofFn (n := outD.c) fun oc =>
            let baseIdx := oc.val * inner
            if hi : baseIdx < nW then
              match w.data ⟨baseIdx, hi⟩ with | .deqInt _ _ _ sc _ _ => sc | _ => 0x3c00
            else 0x3c00
          let zps? : Option (Array UInt8) :=
            if hasZP then
              some (Array.ofFn (n := outD.c) fun oc =>
                let baseIdx := oc.val * inner
                if hi : baseIdx < nW then
                  match w.data ⟨baseIdx, hi⟩ with | .deqInt _ _ (some z) _ _ _ => z | _ => 0
                else 0)
            else none
          let qW : QuantConvWeights := .int wKind (ByteArray.mk codes) scales scalePexp zps? forcedBiasShift?
          evalNeConvQuantTensor inD outD kh kw pt pl qW bWords? act tx
      | _ => none
    else none

/-- Hardware-exact zero-`Float` evaluation of `CoreOp.conv` with a `CoreOp.dequantize`-produced
    quantized/palettized weight tensor `w : TensorVal CoreQuantScalar`. -/
def evalCoreConvQuantVal (kh kw sy sx : Nat) (pads : Array Nat) (groups : Nat)
    (act : ConvActivation) (x : TensorVal UInt16) (w : TensorVal CoreQuantScalar)
    (b? : Option (TensorVal UInt16)) (outTy : TensorType) :
    Option (List (TensorVal CoreQuantScalar)) :=
  if outTy.dtype != .fp16 || groups != 1 || sy != 1 || sx != 1 ||
     !((kh == 1 && kw == 1) || (kh == 3 && kw == 3)) ||
     !convShapePairOk x.shape outTy.shape.toList kh kw 1 1 pads 1 then
    none
  else match hIn : logicalToDims? x.shape, hOut : logicalToDims? outTy.shape.toList,
             extractConvAct? act with
    | some inD, some outD, some actDesc =>
      match checkCoreConvGeom? inD outD kh kw 1 1 pads 1 with
      | some (pt, pl, false) =>
        let bShapeOk : Bool := match b? with | none => true | some b => b.shape == [outD.c]
        if w.shape == [outD.c, inD.c, kh, kw] && bShapeOk then
          let bWords? : Option (Array UInt16) :=
            b?.map fun b =>
              Array.ofFn (n := outD.c) fun i =>
                if hi : i.val < shapeProd b.shape then b.data ⟨i.val, hi⟩ else 0x0000
          let tx := tensorValToTensorLogical inD x hIn
          (evalCoreConvQuantOutTensor? kh kw pt pl actDesc inD outD tx w bWords?).map
            fun outT => [liftFp16Tensor (tensorToTensorValLogical outTy.shape.toList outD hOut outT)]
        else none
      | _ => none
    | _, _, _ => none

/-- Hardware-exact compute evaluator over `CoreQuantScalar` extending `coreFp16EvalCompute`
    with native quantized/palettized `CoreOp.const (.quant q)` → `CoreOp.dequantize fmt` → `CoreOp.conv`. -/
def coreFp16QuantEvalCompute :
    CoreOp → List (TensorVal CoreQuantScalar) → List TensorType → Option (List (TensorVal CoreQuantScalar))
  | .const (.quant q), [], [outTy] =>
    if !outTy.hasPositiveDims || outTy.dtype != DType.ofQuantFormat q.format then none
    else match outTy.shape.toList with
      | [cout, cin, kh, kw] =>
        match extractQuantConvWeights? q cout cin (kh * kw) with
        | some qWeights => some [quantWeightsToTensorVal cout cin kh kw qWeights]
        | none => none
      | _ => none
  | .dequantize fmt, [qVal], [outTy] =>
    evalCoreDeqVal fmt qVal outTy
  | .conv kh kw sh sw pads groups hasBias act, ins, [outTy] =>
    match ins with
    | [x, w] =>
      if hasBias then none
      else match unliftFp16Tensor? x with
        | none => none
        | some xF16 =>
          match unliftFp16Tensor? w with
          | some wF16 => (evalCoreConvVal kh kw sh sw pads groups act xF16 wF16 none outTy).map (·.map liftFp16Tensor)
          | none => evalCoreConvQuantVal kh kw sh sw pads groups act xF16 w none outTy
    | [x, w, b] =>
      if !hasBias then none
      else match unliftFp16Tensor? x, unliftFp16Tensor? b with
        | some xF16, some bF16 =>
          match unliftFp16Tensor? w with
          | some wF16 => (evalCoreConvVal kh kw sh sw pads groups act xF16 wF16 (some bF16) outTy).map (·.map liftFp16Tensor)
          | none => evalCoreConvQuantVal kh kw sh sw pads groups act xF16 w (some bF16) outTy
        | _, _ => none
    | _ => none
  | op, ins, outTys =>
    match unliftFp16Tensors? ins with
    | some insF16 => (coreFp16EvalCompute op insF16 outTys).map (·.map liftFp16Tensor)
    | none => none

private theorem evalCoreDeqVal_len (fmt : QuantFormat) (qVal : TensorVal CoreQuantScalar)
    (outTy : TensorType) (outs : List (TensorVal CoreQuantScalar))
    (h : evalCoreDeqVal fmt qVal outTy = some outs) : outs.length = 1 := by
  unfold evalCoreDeqVal at h
  split at h <;> cases h; rfl

private theorem evalCoreConvQuantVal_len (kh kw sy sx : Nat) (pads : Array Nat) (groups : Nat)
    (act : ConvActivation) (x : TensorVal UInt16) (w : TensorVal CoreQuantScalar)
    (b? : Option (TensorVal UInt16)) (outTy : TensorType) (outs : List (TensorVal CoreQuantScalar))
    (h : evalCoreConvQuantVal kh kw sy sx pads groups act x w b? outTy = some outs) :
    outs.length = 1 := by
  unfold evalCoreConvQuantVal at h
  split at h
  · cases h
  · rename_i _
    split at h
    · rename_i inD outD actDesc _ _ _
      split at h
      · rename_i pt pl _
        cases b? <;> (
          dsimp only at h
          split at h
          · simp only [Option.map_eq_some_iff] at h
            rcases h with ⟨_, _, rfl⟩
            rfl
          · cases h)
      · cases h
    · cases h

theorem coreFp16QuantEvalCompute_len :
    ∀ op ins outTys outs, coreFp16QuantEvalCompute op ins outTys = some outs →
      outs.length = outTys.length := by
  intro op ins outTys outs h
  unfold coreFp16QuantEvalCompute at h
  split at h
  · split at h
    · cases h
    · split at h
      · split at h
        · cases h; rfl
        · cases h
      · cases h
  · exact evalCoreDeqVal_len _ _ _ _ h
  · split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · simp only [Option.map_eq_some_iff] at h
            rcases h with ⟨ys, hy, rfl⟩
            simp [evalCoreConvVal_len _ _ _ _ _ _ _ _ _ _ _ _ hy]
          · exact evalCoreConvQuantVal_len _ _ _ _ _ _ _ _ _ _ _ _ h
    · split at h
      · cases h
      · split at h
        · split at h
          · simp only [Option.map_eq_some_iff] at h
            rcases h with ⟨ys, hy, rfl⟩
            simp [evalCoreConvVal_len _ _ _ _ _ _ _ _ _ _ _ _ hy]
          · exact evalCoreConvQuantVal_len _ _ _ _ _ _ _ _ _ _ _ _ h
        · cases h
    · cases h
  · split at h
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨ys, hy, rfl⟩
      simp [coreFp16EvalCompute_len _ _ _ _ hy]
    · cases h

/-- Concrete hardware-exact fp16 + quantized/palettized `OpSemantics CoreOp CoreQuantScalar`. -/
def coreFp16QuantSem : OpSemantics CoreOp CoreQuantScalar :=
  mkCoreSemantics coreFp16QuantEvalCompute coreFp16QuantEvalCompute_len

/-- Evaluate a `CoreOp` graph on fp16 runtime inputs `env : Env UInt16` under exact fp16 +
    quantized/palettized hardware semantics (`coreFp16QuantSem`), returning pure-fp16 outputs.
    Strictly extends `evalGraphOutputs coreFp16Sem` with native quantized/palettized weights. -/
def evalCoreFp16Outputs (g : SSAGraph CoreOp) (env : Env UInt16) :
    Option (List (TensorVal UInt16)) :=
  (evalGraphOutputs coreFp16QuantSem g (liftFp16Env env)).bind unliftFp16Tensors?

-- ============================================================================
-- 3. CoreIR DAG Extraction Helpers
-- ============================================================================

/-- Association list tracking extracted constant tensors `(id, shape, fp16Words)`. -/
abbrev CoreConstEnv := List (ValueId × List Nat × Array UInt16)

/-- Look up a constant tensor in `constEnv`. -/
def lookupCoreConst (cEnv : CoreConstEnv) (v : ValueId) : Option (List Nat × Array UInt16) :=
  match cEnv with
  | [] => none
  | (k, sh, ws) :: rest => if k == v then some (sh, ws) else lookupCoreConst rest v

/-- Maximum `ValueId` in a list (or `0` if empty). -/
def maxValIdList : List ValueId → ValueId
  | [] => 0
  | v :: vs => max v (maxValIdList vs)

/-- Maximum `ValueId` appearing in inputs or outputs of a single `IRNode CoreOp`. -/
def maxGraphNodeValueId (nd : IRNode CoreOp) : ValueId :=
  max (maxValIdList nd.inputs.toList) (maxValIdList (nd.outputs.toList.map Prod.fst))

/-- Maximum `ValueId` appearing across a list of `IRNode CoreOp`s. -/
def maxGraphNodesValueId : List (IRNode CoreOp) → ValueId
  | [] => 0
  | nd :: rest => max (maxGraphNodeValueId nd) (maxGraphNodesValueId rest)

/-- Maximum `ValueId` appearing anywhere in `g` (inputs, node inputs/outputs, and outputs). -/
def maxGraphValueId (g : SSAGraph CoreOp) : ValueId :=
  max (maxValIdList (g.inputs.toList.map Prod.fst))
    (max (maxGraphNodesValueId g.nodes.toList) (maxValIdList g.outputs.toList))

/-- Recursively construct `rem` consecutive `.neMatmul` row-slice nodes starting at slice index `si`
    with fresh synthetic output `ValueId`s starting at `nextId`. -/
def buildMatmulSliceNodes (curA curB : ValueId) (heads totalM k n : Nat) (scaleBits : UInt16) :
    Nat → Nat → ValueId → List DagAneNode × List ValueId × List Nat × ValueId
  | _, 0, nextId => ([], [], [], nextId)
  | si, rem + 1, nextId =>
    let m0 := si * 16
    let mi := min 16 (totalM - m0)
    let vS := nextId
    let (restNodes, restIds, restMs, nextId') :=
      buildMatmulSliceNodes curA curB heads totalM k n scaleBits (si + 1) rem (nextId + 1)
    (.neMatmul curA curB vS heads mi k n m0 totalM scaleBits :: restNodes,
     vS :: restIds, mi :: restMs, nextId')

/-- Pure functional lowering of a validated `CoreOp.matmul` node into the exact sequence of
    `DagAneNode`s matching `Vane.Backend.LayoutSelect` (`packA`, `packB`, `trA`, `trB`,
    single or multi-slice `neMatmul` + `matmulJoin`, and optional `unpack`). -/
def buildCoreMatmulDagNodes (aId bId outId : ValueId) (aDims bDims outDims : TensorDims)
    (is4D trA trB : Bool) (heads m k n : Nat) (scaleBits : UInt16) (nextSynthId : ValueId) :
    List DagAneNode × ValueId :=
  let rA := if trA then k else m
  let cA := if trA then m else k
  let rB := if trB then n else k
  let cB := if trB then k else n
  let (packANodes, curA1, nid1) :=
    if is4D && rA != 1 then
      ([.reshape aId nextSynthId aDims { c := heads * rA, h := 1, w := cA } true], nextSynthId, nextSynthId + 1)
    else ([], aId, nextSynthId)
  let (packBNodes, curB1, nid2) :=
    if is4D && rB != 1 then
      ([.reshape bId nid1 bDims { c := heads * rB, h := 1, w := cB } true], nid1, nid1 + 1)
    else ([], bId, nid1)
  let (trANodes, curA2, nid3) :=
    if trA then
      ([.matmulTr curA1 nid2 heads k m], nid2, nid2 + 1)
    else ([], curA1, nid2)
  let (trBNodes, curB2, nid4) :=
    if trB then
      ([.matmulTr curB1 nid3 heads n k], nid3, nid3 + 1)
    else ([], curB1, nid3)
  let needUnpack := is4D && m != 1
  let (mmNodes, mmOutId, nid5) :=
    if m <= 16 then
      let mmId := if needUnpack then nid4 else outId
      let nidNext := if needUnpack then nid4 + 1 else nid4
      ([.neMatmul curA2 curB2 mmId heads m k n 0 m scaleBits], mmId, nidNext)
    else
      let numSlices := ceilDiv m 16
      let (slNodes, slIds, slMs, nidS) :=
        buildMatmulSliceNodes curA2 curB2 heads m k n scaleBits 0 numSlices nid4
      let mmId := if needUnpack then nidS else outId
      let nidNext := if needUnpack then nidS + 1 else nidS
      (slNodes ++ [.matmulJoin slIds mmId heads m n slMs], mmId, nidNext)
  let unpackNodes :=
    if needUnpack then
      [.reshape mmOutId outId { c := heads * m, h := 1, w := n } outDims false]
    else []
  (packANodes ++ packBNodes ++ trANodes ++ trBNodes ++ mmNodes ++ unpackNodes, nid5)

/-- Association list tracking extracted quantized weight constants (`isDeq = false`) and
    `CoreOp.dequantize` outputs (`isDeq = true`): `(id, isDeq, shape, qWeights)`. -/
abbrev CoreQuantEnv := List (ValueId × Bool × List Nat × QuantConvWeights)

/-- Look up a quantized/dequantized weight entry in `qEnv`. -/
def lookupCoreQuant (qEnv : CoreQuantEnv) (v : ValueId) :
    Option (Bool × List Nat × QuantConvWeights) :=
  match qEnv with
  | [] => none
  | (k, isDeq, sh, qw) :: rest => if k == v then some (isDeq, sh, qw) else lookupCoreQuant rest v

/-- State threaded through `extractCoreDagNodes` for deduplicated static constant input binding
    (`constants.bin`) and quantized weight tracking (matching `LayoutSelect`). -/
structure CoreMatState where
  staticInputs : List DagAneInput := []
  staticCache : List (ValueId × TensorDims × ValueId) := []
  qEnv : CoreQuantEnv := []
  deriving Repr, BEq, DecidableEq

/-- Look up a previously bound static constant `(cId, cDims)` in `staticCache`. -/
def lookupMatConst (cache : List (ValueId × TensorDims × ValueId)) (cId : ValueId)
    (cDims : TensorDims) : Option ValueId :=
  match cache with
  | [] => none
  | (k, d, mv) :: rest => if k == cId && d == cDims then some mv else lookupMatConst rest cId cDims

/-- Bind or reuse a static constant input `(cId, cDims, cWords)` in `mat`, returning
    `(constVid, mat', nextSynthId')`. -/
def bindStaticConst (mat : CoreMatState) (cId : ValueId) (cDims : TensorDims)
    (cWords : Array UInt16) (nextSynthId : ValueId) :
    ValueId × CoreMatState × ValueId :=
  match lookupMatConst mat.staticCache cId cDims with
  | some existingVid => (existingVid, mat, nextSynthId)
  | none =>
    let vid := nextSynthId
    let inp : DagAneInput := { id := vid, dims := cDims, staticData? := some cWords }
    (vid,
     { mat with
       staticInputs := mat.staticInputs ++ [inp]
       staticCache := (cId, cDims, vid) :: mat.staticCache },
     nextSynthId + 1)

/-- Association list tracking `(ValueId, logicalShape, physicalDims)` for runtime SSA values. -/
abbrev CoreShapeEnv := List (ValueId × List Nat × TensorDims)

/-- Look up `(logicalShape, physicalDims)` bound to `v` in `CoreShapeEnv`. -/
def lookupLogicalShape (env : CoreShapeEnv) (v : ValueId) : Option (List Nat × TensorDims) :=
  match env with
  | [] => none
  | (k, sh, d) :: rest => if k == v then some (sh, d) else lookupLogicalShape rest v

/-- Look up a list of `ValueId`s in `CoreShapeEnv`. -/
def lookupLogicalShapeList (env : CoreShapeEnv) : List ValueId → Option (List (List Nat × TensorDims))
  | [] => some []
  | v :: vs =>
    match lookupLogicalShape env v, lookupLogicalShapeList env vs with
    | some p, some ps => some (p :: ps)
    | _, _ => none

/-- Convert paired physical input descriptors and logical shapes into an initial `CoreShapeEnv`. -/
def dagInputLogicalShapeEnv : List DagAneInput → List (List Nat) → CoreShapeEnv
  | [], [] => []
  | inp :: restIn, sh :: restSh => (inp.id, sh, inp.dims) :: dagInputLogicalShapeEnv restIn restSh
  | _, _ => []

/-- Extract distinct positive 2D/3D/4D fp16 graph inputs in graph-input order, returning both
    their canonical physical `DagAneInput` descriptors and exact logical shapes. -/
def extractDagInputsLogical :
    List (ValueId × String × TensorType) → Option (List DagAneInput × List (List Nat))
  | [] => some ([], [])
  | (id, _, ty) :: rest =>
    if ty.dtype != .fp16 then none
    else match logicalToDims? ty.shape.toList, extractDagInputsLogical rest with
    | some d, some (inps, shs) =>
      if inps.any (fun inp => inp.id == id) then none
      else some ({ id := id, dims := d } :: inps, ty.shape.toList :: shs)
    | _, _ => none

/-- Extract `DagAneNode`s for a constant-operand `CoreOp.elemBinary` (`x op c` or `c op x`),
    covering 2D/3D/4D logical broadcasting, zero-overhead scalar/uniform PE-chain lowering
    (`add`, `sub`, `mul`, `div`), and bundled static-constant surface binding (`constants.bin`)
    for arbitrary non-uniform fp16 constants (0 `const_gen` tasks, 0 ULP loss). -/
def extractCoreConstBinary?
    (bop : ElemBinaryOp) (outId : ValueId) (outLog : List Nat) (outDims : TensorDims)
    (xId : ValueId) (xLog : List Nat) (xDims : TensorDims)
    (cId : ValueId) (cSh : List Nat) (cWords : Array UInt16) (constOnLeft : Bool)
    (mat : CoreMatState) (nextSynthId : ValueId) :
    Option (List DagAneNode × CoreMatState × ValueId) :=
  if max xLog.length cSh.length != outLog.length then none
  else if !(xDims == { c := 1, h := 1, w := 1 } || xLog.length == outLog.length) then none
  else match alignToLogical? xLog outLog, alignToLogical? cSh outLog with
  | some xAlDims, some cDims =>
    if xAlDims != xDims then none
    else
      let lhsDims := if constOnLeft then cDims else xDims
      let rhsDims := if constOnLeft then xDims else cDims
      if cWords.size != cDims.c * (cDims.h * cDims.w) || !bcastCompatible lhsDims rhsDims outDims then
        none
      else
        let unifSc? : Option UInt16 :=
          if outDims == xDims && (bop == .add || bop == .sub || bop == .mul || bop == .div) then
            uniformFiniteF16? cWords
          else none
        match unifSc? with
        | some scBits =>
          match bop with
          | .add =>
            if f32ToF16 (f16ToF32Bits scBits) == scBits then
              some ([.unary xId outId outDims (.peChain none (some scBits) none)], mat, nextSynthId)
            else none
          | .mul =>
            if f32ToF16 (f16ToF32Bits scBits) == scBits then
              some ([.unary xId outId outDims (.peChain none none (some scBits))], mat, nextSynthId)
            else none
          | .sub =>
            if constOnLeft then
              if f32ToF16 (f16ToF32Bits scBits) == scBits then
                some ([.unary xId outId outDims (.peChain (some f16NegOne) (some scBits) none)], mat, nextSynthId)
              else none
            else
              let negSc := negF16CanonicalZero scBits
              if f16IsFinite negSc && f32ToF16 (f16ToF32Bits negSc) == negSc then
                some ([.unary xId outId outDims (.peChain none (some negSc) none)], mat, nextSynthId)
              else none
          | .div =>
            match extractNeActOp? (.lut .inverse) with
            | none => none
            | some invAct =>
              if !constOnLeft then
                let invBits := invAct.eval scBits
                if (scBits &&& 0x7fff) != 0 && f16IsFinite invBits &&
                   f32ToF16 (f16ToF32Bits invBits) == invBits then
                  some ([.unary xId outId outDims (.peChain none none (some invBits))], mat, nextSynthId)
                else none
              else
                if f32ToF16 (f16ToF32Bits scBits) == scBits then
                  let vInv := nextSynthId
                  some ([.unary xId vInv outDims (.neAct invAct),
                         .unary vInv outId outDims (.peChain none none (some scBits))],
                        mat, nextSynthId + 1)
                else none
          | _ => none
        | none =>
          if !constOnLeft && bop == .div && !cWords.all (fun w => neNorm w == w) then none
          else
            let (constVid, mat', nid1) := bindStaticConst mat cId cDims cWords nextSynthId
            let (lhsId, rhsId) := if constOnLeft then (constVid, xId) else (xId, constVid)
            match coreBinaryToPeBinOp? bop with
            | some peBin =>
              some ([DagAneNode.binary lhsId rhsId outId lhsDims rhsDims outDims peBin false],
                    mat', nid1)
            | none =>
              match extractNeActOp? (.lut .inverse) with
              | none => none
              | some invAct =>
                let vInv := nid1
                some ([DagAneNode.unary rhsId vInv rhsDims (.neAct invAct),
                       DagAneNode.binary lhsId vInv outId lhsDims rhsDims outDims .mul false],
                      mat', nid1 + 1)
  | _, _ => none

/-- Association list mapping elided physical no-op view outputs `(viewOutId, resolvedSrcId)`
    to their underlying non-elided producer `ValueId`. -/
abbrev CoreAliasEnv := List (ValueId × ValueId)

/-- Resolve a `ValueId` through `aEnv` (returning `v` unchanged if not aliased). -/
def resolveAlias (aEnv : CoreAliasEnv) (v : ValueId) : ValueId :=
  match aEnv with
  | [] => v
  | (k, tgt) :: rest => if k == v then tgt else resolveAlias rest v

/-- `true` iff `(inDims, perm)` triggers `LayoutSelect.planTransposeScratch` with
    `minDramBytes > outSh.span` (requiring a trailing `neAct .copy` at graph outputs). -/
def isOversizedTranspose (inDims : TensorDims) (perm : Array Nat) : Bool :=
  let inSh : Vane.View.Shape4D := { n := 1, c := inDims.c, h := inDims.h, w := inDims.w }
  match planTransposeViewCopy inSh perm with
  | some (y, cp) =>
    if cp.transposeCW then
      let kernelOutRaw :=
        2 * cp.w + (cp.h - 1) * cp.outRowStride + (cp.c - 1) * cp.outPlaneStride + (cp.n - 1) * cp.outNStride
      let kernelOutEnd := alignUp kernelOutRaw 64
      kernelOutEnd > y.span
    else false
  | none => false

/-- `true` iff `cNodes` contains a `.transpose` node defining `vid` that triggers
    `planTransposeScratch` (`minDramBytes > outSh.span`). -/
def isOversizedTransposeProducer (cNodes : List DagAneNode) (vid : ValueId) : Bool :=
  cNodes.any fun nd =>
    match nd with
    | .transpose _ outId inDims _ perm => outId == vid && isOversizedTranspose inDims perm
    | _ => false

/-- Resolve one `CoreOp.concat` operand list, allowing each operand to be either a runtime SSA value
    in `env` or a `neNorm`-invariant fp16 constant in `cEnv` (bound via `bindStaticConst`). -/
def resolveCoreConcatInputs (allowLogical : Bool) (env : CoreShapeEnv) (cEnv : CoreConstEnv)
    (aEnv : CoreAliasEnv) (mat : CoreMatState) (nextSynthId : ValueId) :
    List ValueId → Option (List ValueId × List (List Nat × TensorDims) × CoreMatState × ValueId)
  | [] => some ([], [], mat, nextSynthId)
  | iv :: rest =>
    match lookupLogicalShape env iv with
    | some p =>
      match resolveCoreConcatInputs allowLogical env cEnv aEnv mat nextSynthId rest with
      | some (rRest, pRest, mat', nid') =>
        some (resolveAlias aEnv iv :: rRest, p :: pRest, mat', nid')
      | none => none
    | none =>
      match lookupCoreConst cEnv iv with
      | some (cSh, cWords) =>
        let cDims? := if allowLogical then logicalToDims? cSh else parseDims4DList? cSh
        match cDims? with
        | some cDims =>
          if cWords.size == cDims.c * (cDims.h * cDims.w) &&
             cWords.all (fun w => neNorm w == w) then
            let (constVid, mat1, nid1) := bindStaticConst mat iv cDims cWords nextSynthId
            match resolveCoreConcatInputs allowLogical env cEnv aEnv mat1 nid1 rest with
            | some (rRest, pRest, mat', nid') =>
              some (constVid :: rRest, (cSh, cDims) :: pRest, mat', nid')
            | none => none
          else none
        | none => none
      | none => none

/-- Extract one modelled fp16 `CoreOp` node (`const`, `conv`, `elemUnary`, `elemBinary`, `lut`,
    `pool`, `reduce`, `slice`, `concat`, `reshape`, `transpose`, `matmul`) against
    `(env, cEnv, aEnv, mat, nextSynthId)`.
    When `allowLogical = false`, restricts outputs to 4D `[1, C, H, W]` (legacy `extractCoreDag?`).
    When `allowLogical = true`, supports native 2D `[1, C]`, 3D `[H, M, K]`, and 4D `[1, C, H, W]`
    logical shapes matching `Vane.Backend.LayoutSelect` bit-for-bit, eliding physical no-op views
    (including cross-rank `reshape` aliases with `outDims == inDims`, identity `transpose`, and
    full-span unit-stride `slice`) with zero emitted `DagAneNode`s. -/
def extractCoreDagNode (allowLogical : Bool) (env : CoreShapeEnv) (cEnv : CoreConstEnv)
    (aEnv : CoreAliasEnv) (mat : CoreMatState) (nextSynthId : ValueId) (nd : IRNode CoreOp) :
    Option (List DagAneNode × CoreShapeEnv × CoreConstEnv × CoreAliasEnv × CoreMatState × ValueId) :=
  match nd.outputs.toList with
  | [(outId, outTy)] =>
    if (lookupLogicalShape env outId).isSome || (lookupCoreConst cEnv outId).isSome ||
       (lookupCoreQuant mat.qEnv outId).isSome then none
    else match nd.op with
      | .const (.quant q) =>
        if !nd.inputs.isEmpty || !outTy.hasPositiveDims || outTy.dtype != DType.ofQuantFormat q.format then none
        else match outTy.shape.toList with
          | [cout, cin, kh, kw] =>
            match extractQuantConvWeights? q cout cin (kh * kw) with
            | some qWeights =>
              some ([], env, cEnv, aEnv,
                { mat with qEnv := (outId, false, [cout, cin, kh, kw], qWeights) :: mat.qEnv },
                nextSynthId)
            | none => none
          | _ => none
      | .const payload =>
        if !nd.inputs.isEmpty || !outTy.hasPositiveDims then none
        else match constPayloadToF16Words? payload outTy.dtype (shapeProd outTy.shape.toList) with
          | some words => some ([], env, (outId, outTy.shape.toList, words) :: cEnv, aEnv, mat, nextSynthId)
          | none => none
      | .dequantize fmt =>
        if outTy.dtype != .fp16 then none
        else match nd.inputs.toList with
          | [qId] =>
            match lookupCoreQuant mat.qEnv qId with
            | some (false, qShape, qWeights) =>
              if qShape == outTy.shape.toList && fmt.isValid && qWeights.matchesFormat fmt then
                some ([], env, cEnv, aEnv,
                  { mat with qEnv := (outId, true, qShape, qWeights) :: mat.qEnv },
                  nextSynthId)
              else none
            | _ => none
          | _ => none
      | _ =>
        if outTy.dtype != .fp16 then none
        else
          let outLog := outTy.shape.toList
          let outDims? := if allowLogical then logicalToDims? outLog else parseDims4D? outTy.shape
          match outDims? with
          | none => none
          | some outDims =>
            match nd.op with
            | .elemUnary uop =>
              match nd.inputs.toList with
              | [inId] =>
                match lookupLogicalShape env inId with
                | some (inLog, inDims) =>
                  if inLog != outLog || inDims != outDims then none
                  else
                    let rIn := resolveAlias aEnv inId
                    match coreUnaryToDagOp? uop with
                    | some dagOp =>
                      some ([.unary rIn outId outDims dagOp], (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId)
                    | none =>
                      match uop with
                      | .log =>
                        match extractNeActOp? (.lut .log2) with
                        | some log2Act =>
                          let v0 := nextSynthId
                          some ([.unary rIn v0 outDims (.neAct log2Act),
                                 .unary v0 outId outDims (.peChain none none (some f16Ln2))],
                                (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId + 1)
                        | none => none
                      | .softplus =>
                        match extractNeActOp? (.lut .exp), extractNeActOp? (.lut .log2) with
                        | some expAct, some log2Act =>
                          let v0 := nextSynthId
                          let v1 := nextSynthId + 1
                          let v2 := nextSynthId + 2
                          some ([.unary rIn v0 outDims (.neAct expAct),
                                 .unary v0 v1 outDims (.peChain none (some f16PosOne) none),
                                 .unary v1 v2 outDims (.neAct log2Act),
                                 .unary v2 outId outDims (.peChain none none (some f16Ln2))],
                                (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId + 3)
                        | _, _ => none
                      | _ => none
                | none => none
              | _ => none
            | .elemBinary bop =>
              match nd.inputs.toList with
              | [xId, zId] =>
                match lookupLogicalShape env xId, lookupLogicalShape env zId with
                | some (xLog, xDims), some (zLog, zDims) =>
                  let rX := resolveAlias aEnv xId
                  let rZ := resolveAlias aEnv zId
                  if max xLog.length zLog.length != outLog.length ||
                     !(xDims == { c := 1, h := 1, w := 1 } || xLog.length == outLog.length) ||
                     !(zDims == { c := 1, h := 1, w := 1 } || zLog.length == outLog.length) ||
                     alignToLogical? xLog outLog != some xDims ||
                     alignToLogical? zLog outLog != some zDims ||
                     !bcastCompatible xDims zDims outDims then none
                  else match coreBinaryToPeBinOp? bop with
                    | some peBin =>
                      some ([.binary rX rZ outId xDims zDims outDims peBin false],
                        (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId)
                    | none =>
                      match extractNeActOp? (.lut .inverse) with
                      | none => none
                      | some invAct =>
                        let vInv := nextSynthId
                        some ([.unary rZ vInv zDims (.neAct invAct),
                               .binary rX vInv outId xDims zDims outDims .mul false],
                              (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId + 1)
                | some (xLog, xDims), none =>
                  let rX := resolveAlias aEnv xId
                  match lookupCoreConst cEnv zId with
                  | some (cSh, cWords) =>
                    (extractCoreConstBinary? bop outId outLog outDims rX xLog xDims zId cSh cWords false mat nextSynthId).map
                      fun (nds, mat', nid') => (nds, (outId, outLog, outDims) :: env, cEnv, aEnv, mat', nid')
                  | none => none
                | none, some (zLog, zDims) =>
                  let rZ := resolveAlias aEnv zId
                  match lookupCoreConst cEnv xId with
                  | some (cSh, cWords) =>
                    (extractCoreConstBinary? bop outId outLog outDims rZ zLog zDims xId cSh cWords true mat nextSynthId).map
                      fun (nds, mat', nid') => (nds, (outId, outLog, outDims) :: env, cEnv, aEnv, mat', nid')
                  | none => none
                | none, none => none
              | _ => none
            | .lut act =>
              match nd.inputs.toList with
              | [inId] =>
                match lookupLogicalShape env inId, extractNeActOp? act with
                | some (inLog, inDims), some actOp =>
                  if inLog != outLog || inDims != outDims then none
                  else
                    let rIn := resolveAlias aEnv inId
                    some ([.unary rIn outId outDims (.neAct actOp)], (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId)
                | _, _ => none
              | _ => none
            | .conv kh kw sh sw pads groups hasBias act =>
              let parsed? : Option (ValueId × ValueId × Option ValueId) :=
                match nd.inputs.toList with
                | [xId, wId] => if !hasBias then some (xId, wId, none) else none
                | [xId, wId, bId] => if hasBias then some (xId, wId, some bId) else none
                | _ => none
              match parsed? with
              | none => none
              | some (xId, wId, bId?) =>
                match lookupLogicalShape env xId with
                | none => none
                | some (inLog, inDims) =>
                  match lookupCoreConst cEnv wId with
                  | some (wShape, wWords) =>
                    match extractConvAct? act with
                    | none => none
                    | some actDesc =>
                      if !convShapePairOk inLog outLog kh kw sh sw pads groups then none
                      else match checkCoreConvGeom? inDims outDims kh kw sh sw pads groups with
                      | none => none
                      | some (pt, pl, isDw) =>
                        let rX := resolveAlias aEnv xId
                        let cinW := if isDw then 1 else inDims.c
                        if wShape != [outDims.c, cinW, kh, kw] then none
                        else match bId? with
                          | none =>
                            if (effectiveConvBias? outDims.c none actDesc).isSome then
                              some ([.neConv rX outId inDims outDims kh kw sh sw pt pl isDw
                                wWords none actDesc], (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId)
                            else none
                          | some bId =>
                            match lookupCoreConst cEnv bId with
                            | some (bShape, bWords) =>
                              if bShape != [outDims.c] then none
                              else if (effectiveConvBias? outDims.c (some bWords) actDesc).isSome then
                                some ([.neConv rX outId inDims outDims kh kw sh sw pt pl isDw
                                  wWords (some bWords) actDesc], (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId)
                              else none
                            | none => none
                  | none =>
                    match lookupCoreQuant mat.qEnv wId, extractConvAct? act with
                    | some (true, wShape, qWeights), some actDesc =>
                      if groups != 1 || sh != 1 || sw != 1 ||
                         !((kh == 1 && kw == 1) || (kh == 3 && kw == 3)) ||
                         !actDesc.quantSupported qWeights.isPalette ||
                         !convShapePairOk inLog outLog kh kw 1 1 pads 1 ||
                         wShape != [outDims.c, inDims.c, kh, kw] then none
                      else match checkCoreConvGeom? inDims outDims kh kw 1 1 pads 1 with
                        | some (pt, pl, false) =>
                          let rX := resolveAlias aEnv xId
                          match bId? with
                          | none =>
                            some ([.neConvQuant rX outId inDims outDims kh kw pt pl qWeights none actDesc],
                              (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId)
                          | some bId =>
                            match lookupCoreConst cEnv bId with
                            | some (bShape, bWords) =>
                              if bShape == [outDims.c] && neConvQuantBiasOk qWeights outDims.c (some bWords) then
                                some ([.neConvQuant rX outId inDims outDims kh kw pt pl qWeights (some bWords) actDesc],
                                  (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId)
                              else none
                            | none => none
                        | _ => none
                    | _, _ => none
            | .phaseConv kh kw sh sw pads groups hx vy edgePad hasBias act =>
              let parsed? : Option (ValueId × ValueId × Option ValueId) :=
                match nd.inputs.toList with
                | [xId, wId] => if !hasBias then some (xId, wId, none) else none
                | [xId, wId, bId] => if hasBias then some (xId, wId, some bId) else none
                | _ => none
              match parsed? with
              | none => none
              | some (xId, wId, bId?) =>
                match lookupLogicalShape env xId with
                | none => none
                | some (inLog, inDims) =>
                  match lookupCoreConst cEnv wId, extractConvAct? act with
                  | some (wShape, wWords), some actDesc =>
                    if !phaseConvShapePairOk inLog outLog kh sh pads vy then none
                    else match checkCorePhaseConvGeom? inDims outDims kh kw sh sw pads groups hx vy with
                    | none => none
                    | some (pt, pl, isDw) =>
                      let rX := resolveAlias aEnv xId
                      let cinW := if isDw then 1 else inDims.c
                      let totalLanes := outDims.c * (hx * vy)
                      if wShape != [totalLanes, cinW, kh, kw] then none
                      else match bId? with
                        | none =>
                          if (effectiveConvBias? totalLanes none actDesc).isSome then
                            some ([.neConv rX outId inDims outDims kh kw sh sw pt pl isDw
                              wWords none actDesc hx vy edgePad],
                              (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId)
                          else none
                        | some bId =>
                          match lookupCoreConst cEnv bId with
                          | some (bShape, bWords) =>
                            if bShape != [totalLanes] then none
                            else if (effectiveConvBias? totalLanes (some bWords) actDesc).isSome then
                              some ([.neConv rX outId inDims outDims kh kw sh sw pt pl isDw
                                wWords (some bWords) actDesc hx vy edgePad],
                                (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId)
                            else none
                          | none => none
                  | _, _ => none
            | .pool kind kh kw sh sw pad excl =>
              if outLog.length != 4 then none
              else match nd.inputs.toList with
              | [inId] =>
                match lookupLogicalShape env inId with
                | some (inLog, inDims) =>
                  if inLog.length != 4 then none
                  else
                    let rIn := resolveAlias aEnv inId
                    let pspec : PoolSpec := {
                      target := .h16, op := kind, dims := inDims,
                      kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl
                    }
                    match resolvePoolBackend pspec with
                    | .ok (backend, gh, gw) =>
                      if outDims.c == inDims.c && outDims.h == gh.out && outDims.w == gw.out then
                        match backend with
                        | .pePool =>
                          if 1 <= kh && kh <= 5 && 1 <= kw && kw <= 5 &&
                             (gh.sEff == 1 || gh.sEff == 2) && (gw.sEff == 1 || gw.sEff == 2) &&
                             gh.padBefore < kh && gw.padBefore < kw then
                            let pKind : PePoolKind := match kind with | .max => .max | .avg => .avg excl
                            some ([.pePool rIn outId inDims outDims kh kw gh.sEff gw.sEff gh.padBefore gw.padBefore pKind],
                              (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId)
                          else none
                        | .nePool =>
                          let avgPadOk : Bool := match kind with
                            | .max => true
                            | .avg => !excl || (gh.padBefore == 0 && gh.padAfter == 0 &&
                                                gw.padBefore == 0 && gw.padAfter == 0)
                          if 1 <= kh && kh <= 15 && 1 <= kw && kw <= 8 &&
                             (gh.sEff == 1 || gh.sEff == 2) && (gw.sEff == 1 || gw.sEff == 2) &&
                             gh.padBefore < kh && gw.padBefore < kw && avgPadOk then
                            let nKind : NePoolKind := match kind with
                              | .max => .max
                              | .avg => .avg (invF16 (kh * kw))
                            some ([.nePool rIn outId inDims outDims kh kw gh.sEff gw.sEff gh.padBefore gw.padBefore nKind],
                              (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId)
                          else none
                        | .peReduceGlobal =>
                          if inDims.c <= 65535 && inDims.h <= 65535 && inDims.w <= 65535 &&
                             outDims.c == inDims.c && outDims.h == 1 && outDims.w == 1 then
                            let redOp : ReduceOp := match kind with | .max => .max | .avg => .mean
                            let count := inDims.h * inDims.w
                            let rKind := peReduceKindOf redOp count 0
                            some ([.peReduce rIn outId inDims outDims false true rKind],
                              (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId)
                          else none
                      else none
                    | .error _ => none
                | none => none
              | _ => none
            | .reduce op axes keepDims eps =>
              if !keepDims then none
              else match nd.inputs.toList with
                | [inId] =>
                  match lookupLogicalShape env inId with
                  | some (inLog, inDims) =>
                    match parseCoreReduceAxesLogical? inLog.length axes with
                    | some (rc, rh, rw) =>
                      if expectedReduceLogicalShape? inLog rc rh rw != some outLog then none
                      else
                        let rIn := resolveAlias aEnv inId
                        let expOutC := if rc then 1 else inDims.c
                        let expOutH := if rh then 1 else inDims.h
                        let expOutW := if rw then 1 else inDims.w
                        if outDims.c != expOutC || outDims.h != expOutH || outDims.w != expOutW then none
                        else if rw || inDims.w == 1 then
                          let epsOk : Bool := !op.usesEps ||
                            (f16IsFinite eps && !((eps &&& 0x8000) != 0 && (eps &&& 0x7fff) != 0))
                          if inDims.c <= 65535 && inDims.h <= 65535 && inDims.w <= 65535 && epsOk then
                            let count := (if rc then inDims.c else 1) * (if rh then inDims.h else 1) * inDims.w
                            let rKind := peReduceKindOf op count eps
                            some ([.peReduce rIn outId inDims outDims rc rh rKind],
                              (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId)
                          else none
                        else if rc && !rh && !rw && inDims.w > 1 then
                          if op.isNeChannelSupported then
                            let nKind? : Option NeChannelReduceKind := match op with
                              | .max => some .max
                              | .min => some .min
                              | .sum => some (.sum 0x3c00)
                              | .mean => if inDims.c <= 16384 then some (.sum (invF16 inDims.c)) else none
                              | _ => none
                            match nKind? with
                            | some nKind =>
                              if inDims.c <= 65535 then
                                some ([.neChannelReduce rIn outId inDims outDims nKind],
                                  (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId)
                              else none
                            | none => none
                          else if inDims.c <= 65535 then
                            match op with
                            | .rsqrtMeanSquare | .rsqrtSumSquare =>
                              let epsOk : Bool := f16IsFinite eps && !((eps &&& 0x8000) != 0 && (eps &&& 0x7fff) != 0)
                              if !epsOk || (op == .rsqrtMeanSquare && inDims.c > 16384) then none
                              else match extractNeActOp? (.lut (.rsqrt 0.0)) with
                                | none => none
                                | some actOp =>
                                  let rKind : NeChannelReduceKind :=
                                    if op == .rsqrtMeanSquare then .sum (invF16 inDims.c) else .sum 0x3c00
                                  let vSq := nextSynthId
                                  let vRd := nextSynthId + 1
                                  if (eps &&& 0x7fff) == 0 then
                                    some ([.unary rIn vSq inDims .peSquare,
                                           .neChannelReduce vSq vRd inDims outDims rKind,
                                           .unary vRd outId outDims (.neAct actOp)],
                                          (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId + 2)
                                  else
                                    let vPre := nextSynthId + 2
                                    some ([.unary rIn vSq inDims .peSquare,
                                           .neChannelReduce vSq vRd inDims outDims rKind,
                                           .unary vRd vPre outDims (.peChain none (some eps) none),
                                           .unary vPre outId outDims (.neAct actOp)],
                                          (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId + 3)
                            | .sumSquare =>
                              let vSq := nextSynthId
                              some ([.unary rIn vSq inDims .peSquare,
                                     .neChannelReduce vSq outId inDims outDims (.sum 0x3c00)],
                                    (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId + 1)
                            | .l2 =>
                              match extractNeActOp? (.lut .sqrt) with
                              | none => none
                              | some actOp =>
                                let vSq := nextSynthId
                                let vRd := nextSynthId + 1
                                some ([.unary rIn vSq inDims .peSquare,
                                       .neChannelReduce vSq vRd inDims outDims (.sum 0x3c00),
                                       .unary vRd outId outDims (.neAct actOp)],
                                      (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId + 2)
                            | .invSum =>
                              match extractNeActOp? (.lut .inverse) with
                              | none => none
                              | some actOp =>
                                let vRd := nextSynthId
                                some ([.neChannelReduce rIn vRd inDims outDims (.sum 0x3c00),
                                       .unary vRd outId outDims (.neAct actOp)],
                                      (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId + 1)
                            | _ => none
                          else none
                        else none
                    | none => none
                  | none => none
                | _ => none
            | .slice beg en st =>
              match nd.inputs.toList with
              | [inId] =>
                match lookupLogicalShape env inId with
                | some (inLog, inDims) =>
                  let rIn := resolveAlias aEnv inId
                  match inLog, outLog, beg.toList, en.toList, st.toList with
                  | [1, _, _, _], [1, _, _, _], [0, c0, h0, w0], [1, c1, h1, w1], [1, sC, sH, 1] =>
                    if sC >= 1 && sH >= 1 && w0 % 32 == 0 &&
                       c0 < c1 && c1 <= inDims.c &&
                       h0 < h1 && h1 <= inDims.h &&
                       w0 < w1 && w1 <= inDims.w &&
                       outDims.c == ceilDiv (c1 - c0) sC &&
                       outDims.h == ceilDiv (h1 - h0) sH &&
                       outDims.w == w1 - w0 then
                      if c0 == 0 && h0 == 0 && w0 == 0 &&
                         c1 == inDims.c && h1 == inDims.h && w1 == inDims.w &&
                         sC == 1 && sH == 1 then
                        some ([], (outId, outLog, outDims) :: env, cEnv, (outId, rIn) :: aEnv, mat, nextSynthId)
                      else
                        let cStep := if outDims.c == 1 then 1 else sC
                        let hStep := if outDims.h == 1 then 1 else sH
                        if h0 == 0 && w0 == 0 && outDims.h == inDims.h && outDims.w == inDims.w &&
                           cStep == 1 && hStep == 1 then
                          some ([.cSlice rIn outId inDims outDims c0], (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId)
                        else
                          some ([.slice4D rIn outId inDims outDims c0 h0 w0 cStep hStep], (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId)
                    else none
                  | [hIn, mIn, kIn], [hOut, mOut, kOut], [b0, b1, b2], [e0, e1, e2], [1, 1, 1] =>
                    if b0 < e0 && e0 <= hIn && b1 < e1 && e1 <= mIn && b2 < e2 && e2 <= kIn &&
                       hOut == e0 - b0 && mOut == e1 - b1 && kOut == e2 - b2 then
                      if b0 == 0 && b1 == 0 && b2 == 0 && e0 == hIn && e1 == mIn && e2 == kIn then
                        some ([], (outId, outLog, outDims) :: env, cEnv, (outId, rIn) :: aEnv, mat, nextSynthId)
                      else if b0 == 0 && e0 == hIn && b1 == 0 && e1 == mIn && b2 % 32 == 0 then
                        some ([.slice4D rIn outId inDims outDims 0 0 b2 1 1], (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId)
                      else if b1 == 0 && e1 == mIn && b2 == 0 && e2 == kIn then
                        some ([.cSlice rIn outId inDims outDims (b0 * mIn)], (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId)
                      else if hIn == 1 && hOut == 1 && b0 == 0 && e0 == 1 && b2 == 0 && e2 == kIn then
                        some ([.cSlice rIn outId inDims outDims b1], (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId)
                      else none
                    else none
                  | [1, cIn], [1, cOut], [0, c0], [1, c1], [1, sC] =>
                    if sC >= 1 && c0 < c1 && c1 <= cIn && cOut == ceilDiv (c1 - c0) sC then
                      if c0 == 0 && c1 == cIn && sC == 1 then
                        some ([], (outId, outLog, outDims) :: env, cEnv, (outId, rIn) :: aEnv, mat, nextSynthId)
                      else
                        let cStep := if cOut == 1 then 1 else sC
                        if cStep == 1 then
                          some ([.cSlice rIn outId inDims outDims c0], (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId)
                        else
                          some ([.slice4D rIn outId inDims outDims c0 0 0 cStep 1], (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId)
                    else none
                  | _, _, _, _, _ => none
                | none => none
              | _ => none
            | .concat axis =>
              if nd.inputs.size < 2 then none
              else match resolveCoreConcatInputs allowLogical env cEnv aEnv mat nextSynthId nd.inputs.toList with
                | none => none
                | some (rIns, inPairs, mat', nid') =>
                  let inDims := inPairs.map Prod.snd
                  match outLog with
                  | [1, _, _, _] =>
                    if !inPairs.all (fun p => p.1.length == 4) then none
                    else if axis == 1 then
                      if inDims.all (fun d => d.h == outDims.h && d.w == outDims.w) &&
                         cConcatSumC inDims == outDims.c then
                        some ([.cConcat rIns outId inDims outDims], (outId, outLog, outDims) :: env, cEnv, aEnv, mat', nid')
                      else none
                    else if axis == 2 || axis == 3 then
                      let compatOk :=
                        if axis == 2 then inDims.all (fun d => d.c == outDims.c && d.w == outDims.w)
                        else inDims.all (fun d => d.c == outDims.c && d.h == outDims.h) && wConcatPrefixAligned 0 inDims
                      let sumOk := hwConcatSumAxis axis inDims == (if axis == 2 then outDims.h else outDims.w)
                      if compatOk && sumOk then
                        some ([.hwConcat rIns outId inDims outDims axis], (outId, outLog, outDims) :: env, cEnv, aEnv, mat', nid')
                      else none
                    else none
                  | [hO, mO, kO] =>
                    if axis == 2 &&
                       inPairs.all (fun p => match p.1 with | [hI, mI, _] => hI == hO && mI == mO | _ => false) &&
                       wConcatPrefixAligned 0 inDims &&
                       hwConcatSumAxis 3 inDims == kO then
                      some ([.hwConcat rIns outId inDims outDims 3], (outId, outLog, outDims) :: env, cEnv, aEnv, mat', nid')
                    else if axis == 1 && hO == 1 &&
                       inPairs.all (fun p => match p.1 with | [hI, _, kI] => hI == 1 && kI == kO | _ => false) &&
                       cConcatSumC inDims == mO then
                      some ([.cConcat rIns outId inDims outDims], (outId, outLog, outDims) :: env, cEnv, aEnv, mat', nid')
                    else none
                  | [1, cO] =>
                    if axis == 1 &&
                       inPairs.all (fun p => p.1.length == 2) &&
                       cConcatSumC inDims == cO then
                      some ([.cConcat rIns outId inDims outDims], (outId, outLog, outDims) :: env, cEnv, aEnv, mat', nid')
                    else none
                  | _ => none
            | .reshape targetShape =>
              match nd.inputs.toList with
              | [inId] =>
                match lookupLogicalShape env inId with
                | some (_, inDims) =>
                  if targetShape.toList == outLog &&
                     inDims.c * inDims.h * inDims.w == outDims.c * outDims.h * outDims.w then
                    let rIn := resolveAlias aEnv inId
                    if outDims == inDims then
                      some ([], (outId, outLog, outDims) :: env, cEnv, (outId, rIn) :: aEnv, mat, nextSynthId)
                    else
                      some ([.reshape rIn outId inDims outDims false], (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId)
                  else none
                | none => none
              | _ => none
            | .transpose perm =>
              match nd.inputs.toList with
              | [inId] =>
                match lookupLogicalShape env inId with
                | some (inLog, inDims) =>
                  let rIn := resolveAlias aEnv inId
                  match inLog, outLog with
                  | [1, _], [1, _] =>
                    if perm == #[0, 1] && inLog == outLog then
                      some ([], (outId, outLog, outDims) :: env, cEnv, (outId, rIn) :: aEnv, mat, nextSynthId)
                    else none
                  | [h0, r0, c0], [hO, rO, cO] =>
                    if perm == #[0, 1, 2] && inLog == outLog then
                      some ([], (outId, outLog, outDims) :: env, cEnv, (outId, rIn) :: aEnv, mat, nextSynthId)
                    else if perm == #[0, 2, 1] && hO == h0 && rO == c0 && cO == r0 then
                      if h0 == 1 then
                        if (planTransposeViewCopy { n := 1, c := r0, h := 1, w := c0 } #[0, 3, 2, 1]).isSome &&
                           !isOversizedTranspose inDims #[0, 3, 2, 1] then
                          some ([.transpose rIn outId inDims outDims #[0, 3, 2, 1]],
                                (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId)
                        else none
                      else
                        let sh4In : TensorDims := { c := h0, h := r0, w := c0 }
                        let sh4Out : TensorDims := { c := h0, h := c0, w := r0 }
                        if (planTransposeViewCopy { n := 1, c := h0, h := r0, w := c0 } #[0, 1, 3, 2]).isSome &&
                           !isOversizedTranspose sh4In #[0, 1, 3, 2] then
                          let v1 := nextSynthId
                          let v2 := nextSynthId + 1
                          some ([.reshape rIn v1 inDims sh4In false,
                                 .transpose v1 v2 sh4In sh4Out #[0, 1, 3, 2],
                                 .reshape v2 outId sh4Out outDims false],
                                (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId + 2)
                        else none
                    else none
                  | [1, _, _, _], [1, _, _, _] =>
                    if perm.size == 4 && perm[0]! == 0 && isValidPerm perm &&
                       outDims.c == dimAt inDims perm[1]! &&
                       outDims.h == dimAt inDims perm[2]! &&
                       outDims.w == dimAt inDims perm[3]! then
                      if perm == #[0, 1, 2, 3] then
                        some ([], (outId, outLog, outDims) :: env, cEnv, (outId, rIn) :: aEnv, mat, nextSynthId)
                      else
                        some ([.transpose rIn outId inDims outDims perm], (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextSynthId)
                    else none
                  | _, _ => none
                | none => none
              | _ => none
            | .matmul trA trB scaleBits =>
              match nd.inputs.toList with
              | [aId, bId] =>
                match lookupLogicalShape env aId, lookupLogicalShape env bId with
                | some (aLog, aDims), some (bLog, bDims) =>
                  match parseCoreMatmulModeLogical? trA trB scaleBits aLog bLog outLog aDims bDims outDims with
                  | some (is4D, heads, m, k, n) =>
                    let rA := resolveAlias aEnv aId
                    let rB := resolveAlias aEnv bId
                    let (mmNodes, nextId') :=
                      buildCoreMatmulDagNodes rA rB outId aDims bDims outDims
                        is4D trA trB heads m k n scaleBits nextSynthId
                    some (mmNodes, (outId, outLog, outDims) :: env, cEnv, aEnv, mat, nextId')
                  | none => none
                | _, _ => none
              | _ => none
            | _ => none
  | _ => none

/-- Extract a topological sequence of modelled CoreIR DAG nodes, threading logical shapes, alias,
    materialization state, and synthetic `ValueId`s. -/
def extractCoreDagNodes (allowLogical : Bool) (env : CoreShapeEnv) (cEnv : CoreConstEnv)
    (aEnv : CoreAliasEnv) (mat : CoreMatState) (nextSynthId : ValueId) :
    List (IRNode CoreOp) →
      Option (List DagAneNode × CoreShapeEnv × CoreConstEnv × CoreAliasEnv × CoreMatState × ValueId)
  | [] => some ([], env, cEnv, aEnv, mat, nextSynthId)
  | nd :: rest =>
    match extractCoreDagNode allowLogical env cEnv aEnv mat nextSynthId nd with
    | none => none
    | some (cNodes1, env', cEnv', aEnv', mat', nextSynthId') =>
      match extractCoreDagNodes allowLogical env' cEnv' aEnv' mat' nextSynthId' rest with
      | none => none
      | some (cNodesRest, envFinal, cEnvFinal, aEnvFinal, matFinal, nextSynthIdFinal) =>
        some (cNodes1 ++ cNodesRest, envFinal, cEnvFinal, aEnvFinal, matFinal, nextSynthIdFinal)

/-- Resolve graph outputs through `aEnv`, rejecting outputs that resolve to raw graph inputs
    and appending a trailing `.unary rOut copyId d (.neAct .copy)` node whenever a graph output
    resolves to an oversized `planTransposeScratch` producer (`isOversizedTransposeProducer`). -/
def resolveCoreOutputs (env0 envFinal : CoreShapeEnv)
    (aEnv : CoreAliasEnv) (cNodes : List DagAneNode) :
    ValueId → List ValueId → Option (List DagAneNode × List DagAneOutput × ValueId)
  | nextId, [] => some ([], [], nextId)
  | nextId, outId :: rest =>
    match lookupLogicalShape envFinal outId with
    | none => none
    | some (_, d) =>
      let rOut := resolveAlias aEnv outId
      if (lookupLogicalShape env0 rOut).isSome then none
      else
        let needCopy := isOversizedTransposeProducer cNodes rOut
        let nextId' := if needCopy then nextId + 1 else nextId
        match resolveCoreOutputs env0 envFinal aEnv cNodes nextId' rest with
        | none => none
        | some (copyRest, outsRest, nextIdFinal) =>
          if needCopy then
            some (.unary rOut nextId d (.neAct .copy) :: copyRest,
                  { id := nextId, dims := d } :: outsRest, nextIdFinal)
          else
            some (copyRest, { id := rOut, dims := d } :: outsRest, nextIdFinal)

-- ============================================================================
-- 4. Multi-Output CoreIR DAG Descriptor & Non-NaN Precondition
-- ============================================================================

/-- Spec-owned descriptor of a multi-output (`K ≥ 1`) modelled fp16 `SSAGraph CoreOp` DAG
    supporting native 2D `[1, C]`, 3D `[H, M, K]`, and 4D `[1, C, H, W]` logical shapes. -/
structure MultiCoreDagDesc where
  inputs : Array DagAneInput
  inputShapes : Array (List Nat)
  nodes : Array DagAneNode
  outputs : Array DagAneOutput
  staticInputs : Array DagAneInput := #[]
  deriving Repr, BEq, DecidableEq

/-- `true` iff a raw runtime graph input in `desc` can reach a view (`reshape`/`transpose`/`slice4D`/`hwConcat`),
    `cSlice`/`cConcat`, an unnormalized output `pack_out`, or a packed runtime input requiring `unpack_in`,
    requiring `EnvNeNorm env`.
    Static constant inputs whose payload words are `neNorm`-invariant do NOT trigger this flag. -/
def MultiCoreDagDesc.needsInputNeNorm (desc : MultiCoreDagDesc) : Bool :=
  dagNeedsInputNeNorm desc.nodes.toList (desc.outputs.toList.map (·.id))
    (staticNormedIds desc.staticInputs.toList) ||
  !(packRuntimeInputPlanList desc.inputs.toList (!desc.staticInputs.isEmpty) desc.nodes.toList).unpackedInputIds.isEmpty

/-- Spec-owned decidable extractor for multi-output (`K ≥ 1`) fp16 modelled `SSAGraph CoreOp` DAGs
    (`≥ 1` runtime inputs packed into `1..3` physical input surfaces including optional bundled static
    constants, `≥ 1` non-aliased fp16 outputs, `nodes.size ≥ 1`, fresh SSA IDs). Accepts raw inputs
    feeding views/slices/concats (tracked via `needsInputNeNorm`). -/
def extractMultiCoreDag? (g : SSAGraph CoreOp) : Option MultiCoreDagDesc :=
  if g.nodes.size < 1 || g.inputs.size < 1 || g.outputs.size < 1 then none
  else match extractDagInputsLogical g.inputs.toList with
    | some (in0 :: restInps, sh0 :: restShs) =>
      let inps := in0 :: restInps
      let inShapes := sh0 :: restShs
      let env0 := dagInputLogicalShapeEnv inps inShapes
      let mat0 : CoreMatState := {}
      let nextSynth0 := maxGraphValueId g + 1
      match extractCoreDagNodes true env0 [] [] mat0 nextSynth0 g.nodes.toList with
      | none => none
      | some (cNodes, envFinal, _, aliasFinal, matFinal, nextSynthFinal) =>
        let allInIds := inps.map (·.id) ++ matFinal.staticInputs.map (·.id)
        let normInIds := inps.map (·.id) ++ staticNormedIds matFinal.staticInputs
        if cNodes.isEmpty || !dagNodesAllCovered allInIds cNodes || !dagNodesNormOk normInIds cNodes then none
        else match resolveCoreOutputs env0 envFinal aliasFinal cNodes nextSynthFinal g.outputs.toList with
          | none => none
          | some (copyNodes, outs, _) =>
            some {
              inputs := inps.toArray
              inputShapes := inShapes.toArray
              nodes := (cNodes ++ copyNodes).toArray
              outputs := outs.toArray
              staticInputs := matFinal.staticInputs.toArray
            }
    | _ => none

/-- Decidable predicate asserting `g` is a modelled multi-output fp16 CoreIR DAG. -/
def MultiCoreDagGraph (g : SSAGraph CoreOp) : Prop :=
  (extractMultiCoreDag? g).isSome = true

instance (g : SSAGraph CoreOp) : Decidable (MultiCoreDagGraph g) :=
  inferInstanceAs (Decidable ((extractMultiCoreDag? g).isSome = true))

/-- Extract the `MultiCoreDagDesc` witnessed by `h : MultiCoreDagGraph g`. -/
def multiCoreDagDesc (g : SSAGraph CoreOp) (h : MultiCoreDagGraph g) : MultiCoreDagDesc :=
  (extractMultiCoreDag? g).get h

/-- Logical output descriptors of a `MultiCoreDagGraph`. -/
def multiCoreDagOuts (g : SSAGraph CoreOp) (h : MultiCoreDagGraph g) : Array DagAneOutput :=
  (multiCoreDagDesc g h).outputs

/-- Encode one CoreIR graph input from `env` into a `Machine.Surface UInt16`, enforcing exact
    logical shape equality `t.shape = logSh` with `logicalToDims? logSh = some inp.dims`. -/
def coreInputSurfaceLogical? (inp : DagAneInput) (logSh : List Nat) (env : Env UInt16) :
    Option (Machine.Surface UInt16) :=
  match env inp.id with
  | none => none
  | some t =>
    if hsh : t.shape = logSh then
      if hlog : logicalToDims? logSh = some inp.dims then
        some (surfaceOf inp.dims (tensorValToTensorLogical inp.dims t (hsh ▸ hlog)))
      else none
    else none

/-- Encode paired CoreIR graph inputs and logical shapes from `env` into HWX input surfaces. -/
def coreInputSurfacesLogicalList :
    List DagAneInput → List (List Nat) → Env UInt16 → Option (List (Machine.Surface UInt16))
  | [], [], _ => some []
  | inp :: restIn, sh :: restSh, env =>
    match coreInputSurfaceLogical? inp sh env, coreInputSurfacesLogicalList restIn restSh env with
    | some s, some ss => some (s :: ss)
    | _, _ => none
  | _, _, _ => none

/-- Encode all runtime inputs of a `MultiCoreDagGraph` from `env` into runtime input surfaces
    (for chain / external-input callers; static constants are provided separately via `constants.bin`). -/
def multiCoreInputSurfaces (g : SSAGraph CoreOp) (h : MultiCoreDagGraph g) (env : Env UInt16) :
    Option (Array (Machine.Surface UInt16)) :=
  let desc := multiCoreDagDesc g h
  (coreInputSurfacesLogicalList desc.inputs.toList desc.inputShapes.toList env).map List.toArray

/-- Encode all runtime and bundled static constant inputs of a `MultiCoreDagGraph` from `env`
    into physical HWX input surfaces (for single-HWX execution). -/
def multiCoreHwxInputSurfaces (g : SSAGraph CoreOp) (h : MultiCoreDagGraph g) (env : Env UInt16) :
    Option (Array (Machine.Surface UInt16)) :=
  let desc := multiCoreDagDesc g h
  let plan := packRuntimeInputPlanList desc.inputs.toList (!desc.staticInputs.isEmpty) desc.nodes.toList
  (coreInputSurfacesLogicalList desc.inputs.toList desc.inputShapes.toList env).map fun ss =>
    packPhysicalInputSurfaces plan desc.staticInputs.toList ss.toArray

/-- `true` iff `u` is an IEEE 754 binary16 NaN bit pattern (exponent `0x1f`, non-zero fraction). -/
def isF16NaN (u : UInt16) : Bool :=
  (u &&& 0x7c00) == 0x7c00 && (u &&& 0x03ff) != 0

/-- Precondition asserting no tensor bound in `env` contains an IEEE fp16 NaN bit pattern
    (required for W-strip `w_slice` `neNorm` input copies: `neNorm` maps `-0.0` to `+0.0` and
    maps every exponent-31 pattern — `±Inf` and all NaNs — to signed infinity `±Inf`, i.e.,
    `u &&& 0xfc00`). -/
def EnvNonNaN (env : Env UInt16) : Prop :=
  ∀ v t, env v = some t → ∀ i, isF16NaN (t.data i) = false

/-- Precondition asserting every element of every tensor bound in `env` is a fixed point of
    `neNorm` (holds for every IEEE fp16 value except `-0.0` (`0x8000`) and NaNs; required ONLY
    when a raw graph input feeds a hardware view, `cSlice`/`cConcat`, or unnormalized `pack_out`). -/
def EnvNeNorm (env : Env UInt16) : Prop :=
  ∀ v t, env v = some t → ∀ i, neNorm (t.data i) = t.data i

end Vane.Spec
