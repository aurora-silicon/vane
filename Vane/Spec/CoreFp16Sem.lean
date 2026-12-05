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
3. The decidable CoreIR DAG descriptor `CoreDagDesc` and extractor `extractCoreDag?` covering
   1..3 fp16 positive-4D inputs, 1 non-aliased fp16 output, and all hardware-modelled PE unary,
   PE binary (with per-axis broadcast), standalone NE activation, NE conv, pool, and C-view CoreOps.

Does not import `Vane.Backend.LayoutSelect` or `Vane.Backend.SyncAndEmit`.
-/

namespace Vane.Spec

open Vane.Binary
open Vane.Float16
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.Tiling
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

-- ============================================================================
-- 2. Hardware-Exact fp16 `OpSemantics CoreOp UInt16`
-- ============================================================================

/-- Parse a positive batch-1 4D shape list `[1, C, H, W]` into `TensorDims`. -/
def parseDims4DList? : List Nat → Option TensorDims
  | [1, c, h, w] =>
    if c > 0 && h > 0 && w > 0 then some { c := c, h := h, w := w } else none
  | _ => none

/-- Map each modelled `ElemUnaryOp` to its exact hardware `DagNodeOp`, matching
    `Vane.Backend.LayoutSelect` and `Vane.Pe` bit-for-bit.
    Returns `none` for `.log`, `.softplus`, and invalid `.scalarDiv` divisors. -/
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

/-- `true` iff every fp16 word in `words` round-trips bit-exactly through Q15.16 NE conv bias
    conversion (`q15ToFp16 (biasToQ15 w) == w`). -/
def q15BiasRoundtripOk (words : Array UInt16) : Bool :=
  words.all fun w => q15ToFp16 (biasToQ15 w) == w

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

/-- Hardware-exact fp16 compute evaluation for one native `CoreOp.conv` node. -/
def evalCoreConvVal (kh kw sy sx : Nat) (pads : Array Nat) (groups : Nat)
    (act : ConvActivation) (x w : TensorVal UInt16) (b? : Option (TensorVal UInt16))
    (outTy : TensorType) : Option (List (TensorVal UInt16)) :=
  if outTy.dtype != .fp16 then none
  else match parseDims4DList? x.shape, parseDims4D? outTy.shape, extractConvAct? act with
    | some inD, some outD, some actDesc =>
      match checkCoreConvGeom? inD outD kh kw sy sx pads groups with
      | some (pt, pl, isDw) =>
        if hx : x.shape = [1, inD.c, inD.h, inD.w] then
          if coreConvWBShapeOk w b? inD.c outD.c kh kw isDw then
            let cinW := if isDw then 1 else inD.c
            let tx := tensorValToTensor inD x hx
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
              some [tensorToTensorVal outD outT]
          else none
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

/-- Hardware-exact fp16 compute evaluation for one modelled `CoreOp.reduce` node,
    matching all 3 lowering paths in `Vane.Backend.LayoutSelect`. -/
def evalCoreReduceVal (op : ReduceOp) (axes : Array Nat) (keepDims : Bool) (eps : UInt16)
    (x : TensorVal UInt16) (outTy : TensorType) : Option (List (TensorVal UInt16)) :=
  if !keepDims || outTy.dtype != .fp16 then none
  else match parseDims4DList? x.shape, parseDims4D? outTy.shape, parseCoreReduceAxes? axes with
    | some inD, some outD, some (rc, rh, rw) =>
      if hx : x.shape = [1, inD.c, inD.h, inD.w] then
        (evalCoreReduceTensor? op rc rh rw eps inD outD (tensorValToTensor inD x hx)).map
          fun outT => [tensorToTensorVal outD outT]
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

/-- Hardware-exact fp16 compute evaluation for one modelled `CoreOp.matmul` node
    (supporting both 4D `[1, H, M/K, K/M]` and head-stacked `[1, H*M/K, 1, K/M]` inputs,
    including exact NaN normalization semantics of `packA`/`packB` and `trA`/`trB`). -/
def evalCoreMatmulVal (trA trB : Bool) (scaleBits : UInt16)
    (a b : TensorVal UInt16) (outTy : TensorType) : Option (List (TensorVal UInt16)) :=
  if outTy.dtype != .fp16 then none
  else match parseDims4DList? a.shape, parseDims4DList? b.shape, parseDims4D? outTy.shape with
    | some aD, some bD, some outD =>
      if ha : a.shape = [1, aD.c, aD.h, aD.w] then
        if hb : b.shape = [1, bD.c, bD.h, bD.w] then
          match parseCoreMatmulMode? trA trB scaleBits aD bD outD with
          | some (is4D, _, m, k, _) =>
            let ta := tensorValToTensor aD a ha
            let tb := tensorValToTensor bD b hb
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
            some [tensorToTensorVal outD outT]
          | none => none
        else none
      else none
    | _, _, _ => none

/-- Context-free hardware-exact fp16 compute evaluation for `CoreOp.elemBinary` (`add`, `sub`,
    `mul`, `max`, `min`, `div`) with right-aligned 4D broadcasting. `.div` is defined uniformly via
    the hardware inverse LUT followed by PE fp16 multiply (`peF16Binary .mul a (invAct.eval b)`). -/
def evalCoreBinaryVal (bop : ElemBinaryOp) (x z : TensorVal UInt16) (outTy : TensorType) :
    Option (List (TensorVal UInt16)) :=
  if outTy.dtype != .fp16 then none
  else match rightAlignTo4D? x.shape, rightAlignTo4D? z.shape, parseDims4D? outTy.shape with
    | some dx, some dz, some outD =>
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
            some [tensorToTensorVal outD outT]
          | none =>
            match extractNeActOp? (.lut .inverse) with
            | some invAct =>
              let outT : Tensor UInt16 outD := fun ch r col =>
                peF16Binary .mul
                  (tx.bget hb.1 ch r col)
                  (invAct.eval (tz.bget hb.2 ch r col))
              some [tensorToTensorVal outD outT]
            | none => none
        else none
      else none
    | _, _, _ => none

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
  | .elemUnary uop, [x], [outTy] =>
    if outTy.dtype != .fp16 then none
    else match coreUnaryToDagOp? uop, parseDims4D? outTy.shape with
      | some dagOp, some outD =>
        if hsh : x.shape = [1, outD.c, outD.h, outD.w] then
          let tx := tensorValToTensor outD x hsh
          some [tensorToTensorVal outD (fun ch r col => evalDagUnaryOp dagOp (tx ch r col))]
        else none
      | _, _ => none
  | .elemBinary bop, [x, z], [outTy] =>
    evalCoreBinaryVal bop x z outTy
  | .lut act, [x], [outTy] =>
    if outTy.dtype != .fp16 then none
    else match extractNeActOp? act, parseDims4D? outTy.shape with
      | some actOp, some outD =>
        if hsh : x.shape = [1, outD.c, outD.h, outD.w] then
          let tx := tensorValToTensor outD x hsh
          some [tensorToTensorVal outD (fun ch r col => actOp.eval (tx ch r col))]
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
  split at h
  · cases h
  · split at h
    · split at h
      · split at h
        · split at h
          · dsimp only at h
            split at h
            · cases h
            · cases h; rfl
          · cases h
        · cases h
      · cases h
    · cases h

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
  split at h
  · cases h
  · split at h
    · split at h
      · split at h
        · split at h
          · cases h; rfl
          · cases h
        · cases h
      · cases h
    · cases h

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
    · cases h
    · split at h
      · split at h
        · cases h; rfl
        · cases h
      · cases h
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
-- 3. CoreIR DAG Descriptor & Decidable Extractor (`extractCoreDag?`)
-- ============================================================================

/-- Spec-owned descriptor of a modelled fp16 PE + NE Act + NE Conv `SSAGraph CoreOp` DAG. -/
structure CoreDagDesc where
  inputs : Array DagAneInput
  nodes : Array DagAneNode
  outId : ValueId
  outDims : TensorDims
  deriving Repr, BEq, DecidableEq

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

/-- State threaded through `extractCoreDagNodes` for lazy `const_anchor` creation and
    per-`(constId, dims)` 4D constant materialization caching (matching `LayoutSelect`). -/
structure CoreMatState where
  in0Id : ValueId
  in0Dims : TensorDims
  anchor? : Option ValueId := none
  matCache : List (ValueId × TensorDims × ValueId) := []
  deriving Repr, BEq, DecidableEq

/-- Look up a previously materialized constant tensor `(cId, cDims)` in `matCache`. -/
def lookupMatConst (cache : List (ValueId × TensorDims × ValueId)) (cId : ValueId)
    (cDims : TensorDims) : Option ValueId :=
  match cache with
  | [] => none
  | (k, d, mv) :: rest => if k == cId && d == cDims then some mv else lookupMatConst rest cId cDims

/-- Pack `[cc, hc, wc]` constant words into `[wc, cc*hc]` order for `transpose [0, 3, 2, 1]`. -/
def packMatConstWords (ch wc : Nat) (words : Array UInt16) : Array UInt16 :=
  Array.ofFn (n := ch * wc) fun i =>
    words.getD ((i.val % ch) * wc + i.val / ch) 0x0000

/-- Pure functional lowering of a single `W ≤ 128` constant tensor materialization into the exact
    `DagAneNode` sequence emitted by `Vane.Backend.LayoutSelect.materializeConstChunk`. -/
def buildMaterializeConstDagNodes (ancVid : ValueId) (cDims : TensorDims)
    (words : Array UInt16) (nextSynthId : ValueId) :
    List DagAneNode × ValueId × ValueId :=
  let cc := cDims.c
  let hc := cDims.h
  let wc := cDims.w
  let ch := cc * hc
  let total := ch * wc
  let oneD : TensorDims := { c := 1, h := 1, w := 1 }
  if hc == 1 && wc == 1 then
    let v0 := nextSynthId
    ([.neConv ancVid v0 oneD { c := cc, h := 1, w := 1 } 1 1 1 1 0 0 false
        (Array.replicate cc 0x0000) (some words) .none],
     v0, nextSynthId + 1)
  else if wc == 1 then
    let v0 := nextSynthId
    let v1 := nextSynthId + 1
    let flatD : TensorDims := { c := ch, h := 1, w := 1 }
    ([.neConv ancVid v0 oneD flatD 1 1 1 1 0 0 false
        (Array.replicate ch 0x0000) (some words) .none,
      .reshape v0 v1 flatD { c := cc, h := hc, w := 1 } false],
     v1, nextSynthId + 2)
  else
    let packed := packMatConstWords ch wc words
    let flatD : TensorDims := { c := total, h := 1, w := 1 }
    let preTrD : TensorDims := { c := wc, h := ch, w := 1 }
    let postTrD : TensorDims := { c := 1, h := ch, w := wc }
    let v0 := nextSynthId
    let convNd := DagAneNode.neConv ancVid v0 oneD flatD 1 1 1 1 0 0 false
      (Array.replicate total 0x0000) (some packed) .none
    let (rs1Nodes, curV1, nid1) :=
      if ch > 1 then
        ([.reshape v0 (v0 + 1) flatD preTrD false], v0 + 1, v0 + 2)
      else ([], v0, v0 + 1)
    let v2 := nid1
    let trNd := DagAneNode.transpose curV1 v2 preTrD postTrD #[0, 3, 2, 1]
    let (rs2Nodes, finalV, nid2) :=
      if cc > 1 then
        ([.reshape v2 (v2 + 1) postTrD cDims false], v2 + 1, v2 + 2)
      else ([], v2, v2 + 1)
    ([convNd] ++ rs1Nodes ++ [trNd] ++ rs2Nodes, finalV, nid2)

/-- Extract the `cw`-wide column slice starting at `w0` from `[cDims.c, cDims.h, cDims.w]`
    row-major constant words, matching `LayoutSelect.materializeConst4D`. -/
def extractConstWChunk (cDims : TensorDims) (words : Array UInt16) (w0 cw : Nat) : Array UInt16 :=
  Array.ofFn (n := cDims.c * cDims.h * cw) fun i =>
    let chIdx := i.val / cw
    let wi := i.val % cw
    words.getD (chIdx * cDims.w + w0 + wi) 0x0000

/-- Recursively lower `rem` consecutive 128-wide W-chunks starting at chunk index `ci`
    with fresh synthetic output `ValueId`s starting at `nextId`. -/
def buildWideConstChunks (ancVid : ValueId) (cDims : TensorDims) (words : Array UInt16) :
    Nat → Nat → ValueId → List DagAneNode × List ValueId × List TensorDims × ValueId
  | _, 0, nextId => ([], [], [], nextId)
  | ci, rem + 1, nextId =>
    let w0 := ci * 128
    let cw := min 128 (cDims.w - w0)
    let chunkD : TensorDims := { cDims with w := cw }
    let subWords := extractConstWChunk cDims words w0 cw
    let (chunkNodes, cv, nid1) := buildMaterializeConstDagNodes ancVid chunkD subWords nextId
    let (restNodes, restIds, restDims, nid2) :=
      buildWideConstChunks ancVid cDims words (ci + 1) rem nid1
    (chunkNodes ++ restNodes, cv :: restIds, chunkD :: restDims, nid2)

/-- Pure functional lowering of any-width (`W ≥ 1`) 4D constant tensor materialization into the
    exact `DagAneNode` sequence emitted by `Vane.Backend.LayoutSelect.materializeConst4D`
    (single chunk when `cDims.w ≤ 128`, or `ceilDiv cDims.w 128` chunks joined by W-axis
    `.hwConcat` when `cDims.w > 128`). -/
def buildMaterializeConst4DDagNodes (ancVid : ValueId) (cDims : TensorDims)
    (words : Array UInt16) (nextSynthId : ValueId) :
    List DagAneNode × ValueId × ValueId :=
  if cDims.w <= 128 then
    buildMaterializeConstDagNodes ancVid cDims words nextSynthId
  else
    let numChunks := ceilDiv cDims.w 128
    let (chunkNodes, chunkIds, chunkDims, nid1) :=
      buildWideConstChunks ancVid cDims words 0 numChunks nextSynthId
    let mv := nid1
    (chunkNodes ++ [.hwConcat chunkIds mv chunkDims cDims 3], mv, nid1 + 1)

/-- Extract `DagAneNode`s for a constant-operand `CoreOp.elemBinary` (`x op c` or `c op x`),
    covering both scalar/uniform PE-chain lowering (`add`, `sub`, `mul`, `div`) and cached
    4D constant materialization (any positive width `W ≥ 1`, exact Q15.16 bias roundtrip). -/
def extractCoreConstBinary?
    (bop : ElemBinaryOp) (outId : ValueId) (outDims : TensorDims)
    (xId : ValueId) (xDims : TensorDims)
    (cId : ValueId) (cSh : List Nat) (cWords : Array UInt16) (constOnLeft : Bool)
    (mat : CoreMatState) (nextSynthId : ValueId) :
    Option (List DagAneNode × CoreMatState × ValueId) :=
  match rightAlignTo4D? cSh with
  | none => none
  | some cDims =>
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
        if !q15BiasRoundtripOk cWords then none
        else
          let (matNodes, matVid, mat', nid1) : List DagAneNode × ValueId × CoreMatState × ValueId :=
            match lookupMatConst mat.matCache cId cDims with
            | some existingVid => ([], existingVid, mat, nextSynthId)
            | none =>
              let (ancNodes, ancVid, ancOpt, nid0) :=
                match mat.anchor? with
                | some av => ([], av, some av, nextSynthId)
                | none =>
                  let av := nextSynthId
                  ([DagAneNode.constAnchor mat.in0Id av mat.in0Dims], av, some av, nextSynthId + 1)
              let (chunkNodes, mv, nidC) := buildMaterializeConst4DDagNodes ancVid cDims cWords nid0
              (ancNodes ++ chunkNodes, mv,
               { mat with anchor? := ancOpt, matCache := (cId, cDims, mv) :: mat.matCache }, nidC)
          let (lhsId, rhsId) := if constOnLeft then (matVid, xId) else (xId, matVid)
          match coreBinaryToPeBinOp? bop with
          | some peBin =>
            some (matNodes ++ [DagAneNode.binary lhsId rhsId outId lhsDims rhsDims outDims peBin false],
                  mat', nid1)
          | none =>
            match extractNeActOp? (.lut .inverse) with
            | none => none
            | some invAct =>
              let vInv := nid1
              some (matNodes ++
                    [DagAneNode.unary rhsId vInv rhsDims (.neAct invAct),
                     DagAneNode.binary lhsId vInv outId lhsDims rhsDims outDims .mul false],
                    mat', nid1 + 1)

/-- Extract one modelled fp16 `CoreOp` node (`const`, `conv`, `elemUnary`, `elemBinary`, `lut`,
    `pool`, `reduce`, `slice`, `concat`, `reshape`, `transpose`, `matmul`) against
    `(env, cEnv, mat, nextSynthId)`. -/
def extractCoreDagNode (env : List (ValueId × TensorDims)) (cEnv : CoreConstEnv)
    (mat : CoreMatState) (nextSynthId : ValueId) (nd : IRNode CoreOp) :
    Option (List DagAneNode × List (ValueId × TensorDims) × CoreConstEnv × CoreMatState × ValueId) :=
  match nd.outputs.toList with
  | [(outId, outTy)] =>
    if (lookupShape env outId).isSome || (lookupCoreConst cEnv outId).isSome then none
    else match nd.op with
      | .const payload =>
        if !nd.inputs.isEmpty || !outTy.hasPositiveDims then none
        else match constPayloadToF16Words? payload outTy.dtype (shapeProd outTy.shape.toList) with
          | some words => some ([], env, (outId, outTy.shape.toList, words) :: cEnv, mat, nextSynthId)
          | none => none
      | _ =>
        if outTy.dtype != .fp16 then none
        else match parseDims4D? outTy.shape with
          | none => none
          | some outDims =>
            match nd.op with
            | .elemUnary uop =>
              match nd.inputs.toList with
              | [inId] =>
                match lookupShape env inId, coreUnaryToDagOp? uop with
                | some inDims, some dagOp =>
                  if inDims != outDims then none
                  else some ([.unary inId outId outDims dagOp], (outId, outDims) :: env, cEnv, mat, nextSynthId)
                | _, _ => none
              | _ => none
            | .elemBinary bop =>
              match nd.inputs.toList with
              | [xId, zId] =>
                match lookupShape env xId, lookupShape env zId with
                | some xDims, some zDims =>
                  if !bcastCompatible xDims zDims outDims then none
                  else match coreBinaryToPeBinOp? bop with
                    | some peBin =>
                      some ([.binary xId zId outId xDims zDims outDims peBin false],
                        (outId, outDims) :: env, cEnv, mat, nextSynthId)
                    | none =>
                      match extractNeActOp? (.lut .inverse) with
                      | none => none
                      | some invAct =>
                        let vInv := nextSynthId
                        some ([.unary zId vInv zDims (.neAct invAct),
                               .binary xId vInv outId xDims zDims outDims .mul false],
                              (outId, outDims) :: env, cEnv, mat, nextSynthId + 1)
                | some xDims, none =>
                  match lookupCoreConst cEnv zId with
                  | some (cSh, cWords) =>
                    (extractCoreConstBinary? bop outId outDims xId xDims zId cSh cWords false mat nextSynthId).map
                      fun (nds, mat', nid') => (nds, (outId, outDims) :: env, cEnv, mat', nid')
                  | none => none
                | none, some zDims =>
                  match lookupCoreConst cEnv xId with
                  | some (cSh, cWords) =>
                    (extractCoreConstBinary? bop outId outDims zId zDims xId cSh cWords true mat nextSynthId).map
                      fun (nds, mat', nid') => (nds, (outId, outDims) :: env, cEnv, mat', nid')
                  | none => none
                | none, none => none
              | _ => none
            | .lut act =>
              match nd.inputs.toList with
              | [inId] =>
                match lookupShape env inId, extractNeActOp? act with
                | some inDims, some actOp =>
                  if inDims != outDims then none
                  else some ([.unary inId outId outDims (.neAct actOp)], (outId, outDims) :: env, cEnv, mat, nextSynthId)
                | _, _ => none
              | _ => none
            | .conv kh kw sh sw pads groups hasBias act =>
              match extractConvAct? act with
              | none => none
              | some actDesc =>
                let parsed? : Option (ValueId × ValueId × Option ValueId) :=
                  match nd.inputs.toList with
                  | [xId, wId] => if !hasBias then some (xId, wId, none) else none
                  | [xId, wId, bId] => if hasBias then some (xId, wId, some bId) else none
                  | _ => none
                match parsed? with
                | none => none
                | some (xId, wId, bId?) =>
                  match lookupShape env xId, lookupCoreConst cEnv wId with
                  | some inDims, some (wShape, wWords) =>
                    match checkCoreConvGeom? inDims outDims kh kw sh sw pads groups with
                    | none => none
                    | some (pt, pl, isDw) =>
                      let cinW := if isDw then 1 else inDims.c
                      if wShape != [outDims.c, cinW, kh, kw] then none
                      else match bId? with
                        | none =>
                          if (effectiveConvBias? outDims.c none actDesc).isSome then
                            some ([.neConv xId outId inDims outDims kh kw sh sw pt pl isDw
                              wWords none actDesc], (outId, outDims) :: env, cEnv, mat, nextSynthId)
                          else none
                        | some bId =>
                          match lookupCoreConst cEnv bId with
                          | some (bShape, bWords) =>
                            if bShape != [outDims.c] then none
                            else if (effectiveConvBias? outDims.c (some bWords) actDesc).isSome then
                              some ([.neConv xId outId inDims outDims kh kw sh sw pt pl isDw
                                wWords (some bWords) actDesc], (outId, outDims) :: env, cEnv, mat, nextSynthId)
                            else none
                          | none => none
                  | _, _ => none
            | .pool kind kh kw sh sw pad excl =>
              match nd.inputs.toList with
              | [inId] =>
                match lookupShape env inId with
                | some inDims =>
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
                          some ([.pePool inId outId inDims outDims kh kw gh.sEff gw.sEff gh.padBefore gw.padBefore pKind],
                            (outId, outDims) :: env, cEnv, mat, nextSynthId)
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
                          some ([.nePool inId outId inDims outDims kh kw gh.sEff gw.sEff gh.padBefore gw.padBefore nKind],
                            (outId, outDims) :: env, cEnv, mat, nextSynthId)
                        else none
                      | .peReduceGlobal =>
                        if inDims.c <= 65535 && inDims.h <= 65535 && inDims.w <= 65535 &&
                           outDims.c == inDims.c && outDims.h == 1 && outDims.w == 1 then
                          let redOp : ReduceOp := match kind with | .max => .max | .avg => .mean
                          let count := inDims.h * inDims.w
                          let rKind := peReduceKindOf redOp count 0
                          some ([.peReduce inId outId inDims outDims false true rKind],
                            (outId, outDims) :: env, cEnv, mat, nextSynthId)
                        else none
                    else none
                  | .error _ => none
                | none => none
              | _ => none
            | .reduce op axes keepDims eps =>
              if !keepDims then none
              else match nd.inputs.toList, parseCoreReduceAxes? axes with
                | [inId], some (rc, rh, rw) =>
                  match lookupShape env inId with
                  | some inDims =>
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
                        some ([.peReduce inId outId inDims outDims rc rh rKind],
                          (outId, outDims) :: env, cEnv, mat, nextSynthId)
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
                            some ([.neChannelReduce inId outId inDims outDims nKind],
                              (outId, outDims) :: env, cEnv, mat, nextSynthId)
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
                                some ([.unary inId vSq inDims .peSquare,
                                       .neChannelReduce vSq vRd inDims outDims rKind,
                                       .unary vRd outId outDims (.neAct actOp)],
                                      (outId, outDims) :: env, cEnv, mat, nextSynthId + 2)
                              else
                                let vPre := nextSynthId + 2
                                some ([.unary inId vSq inDims .peSquare,
                                       .neChannelReduce vSq vRd inDims outDims rKind,
                                       .unary vRd vPre outDims (.peChain none (some eps) none),
                                       .unary vPre outId outDims (.neAct actOp)],
                                      (outId, outDims) :: env, cEnv, mat, nextSynthId + 3)
                        | .sumSquare =>
                          let vSq := nextSynthId
                          some ([.unary inId vSq inDims .peSquare,
                                 .neChannelReduce vSq outId inDims outDims (.sum 0x3c00)],
                                (outId, outDims) :: env, cEnv, mat, nextSynthId + 1)
                        | .l2 =>
                          match extractNeActOp? (.lut .sqrt) with
                          | none => none
                          | some actOp =>
                            let vSq := nextSynthId
                            let vRd := nextSynthId + 1
                            some ([.unary inId vSq inDims .peSquare,
                                   .neChannelReduce vSq vRd inDims outDims (.sum 0x3c00),
                                   .unary vRd outId outDims (.neAct actOp)],
                                  (outId, outDims) :: env, cEnv, mat, nextSynthId + 2)
                        | .invSum =>
                          match extractNeActOp? (.lut .inverse) with
                          | none => none
                          | some actOp =>
                            let vRd := nextSynthId
                            some ([.neChannelReduce inId vRd inDims outDims (.sum 0x3c00),
                                   .unary vRd outId outDims (.neAct actOp)],
                                  (outId, outDims) :: env, cEnv, mat, nextSynthId + 1)
                        | _ => none
                      else none
                    else none
                  | none => none
                | _, _ => none
            | .slice beg en st =>
              match nd.inputs.toList with
              | [inId] =>
                match lookupShape env inId with
                | some inDims =>
                  match beg.toList, en.toList, st.toList with
                  | [0, c0, h0, w0], [1, c1, h1, w1], [1, sC, sH, 1] =>
                    if sC >= 1 && sH >= 1 && w0 % 32 == 0 &&
                       c0 < c1 && c1 <= inDims.c &&
                       h0 < h1 && h1 <= inDims.h &&
                       w0 < w1 && w1 <= inDims.w &&
                       outDims.c == ceilDiv (c1 - c0) sC &&
                       outDims.h == ceilDiv (h1 - h0) sH &&
                       outDims.w == w1 - w0 then
                      let cStep := if outDims.c == 1 then 1 else sC
                      let hStep := if outDims.h == 1 then 1 else sH
                      if h0 == 0 && w0 == 0 && outDims.h == inDims.h && outDims.w == inDims.w &&
                         cStep == 1 && hStep == 1 then
                        some ([.cSlice inId outId inDims outDims c0], (outId, outDims) :: env, cEnv, mat, nextSynthId)
                      else
                        some ([.slice4D inId outId inDims outDims c0 h0 w0 cStep hStep], (outId, outDims) :: env, cEnv, mat, nextSynthId)
                    else none
                  | _, _, _ => none
                | none => none
              | _ => none
            | .concat axis =>
              if axis == 1 && nd.inputs.size >= 2 then
                match lookupShapeList env nd.inputs.toList with
                | some inDims =>
                  if inDims.all (fun d => d.h == outDims.h && d.w == outDims.w) &&
                     cConcatSumC inDims == outDims.c then
                    some ([.cConcat nd.inputs.toList outId inDims outDims], (outId, outDims) :: env, cEnv, mat, nextSynthId)
                  else none
                | none => none
              else if (axis == 2 || axis == 3) && nd.inputs.size >= 2 then
                match lookupShapeList env nd.inputs.toList with
                | some inDims =>
                  let compatOk :=
                    if axis == 2 then inDims.all (fun d => d.c == outDims.c && d.w == outDims.w)
                    else inDims.all (fun d => d.c == outDims.c && d.h == outDims.h) && wConcatPrefixAligned 0 inDims
                  let sumOk := hwConcatSumAxis axis inDims == (if axis == 2 then outDims.h else outDims.w)
                  if compatOk && sumOk then
                    some ([.hwConcat nd.inputs.toList outId inDims outDims axis], (outId, outDims) :: env, cEnv, mat, nextSynthId)
                  else none
                | none => none
              else none
            | .reshape targetShape =>
              match nd.inputs.toList with
              | [inId] =>
                match lookupShape env inId, parseDims4D? targetShape with
                | some inDims, some targetD =>
                  if targetD == outDims &&
                     inDims.c * inDims.h * inDims.w == outDims.c * outDims.h * outDims.w then
                    some ([.reshape inId outId inDims outDims false], (outId, outDims) :: env, cEnv, mat, nextSynthId)
                  else none
                | _, _ => none
              | _ => none
            | .transpose perm =>
              match nd.inputs.toList with
              | [inId] =>
                match lookupShape env inId with
                | some inDims =>
                  if perm.size == 4 && perm[0]! == 0 && isValidPerm perm &&
                     outDims.c == dimAt inDims perm[1]! &&
                     outDims.h == dimAt inDims perm[2]! &&
                     outDims.w == dimAt inDims perm[3]! then
                    some ([.transpose inId outId inDims outDims perm], (outId, outDims) :: env, cEnv, mat, nextSynthId)
                  else none
                | none => none
              | _ => none
            | .matmul trA trB scaleBits =>
              match nd.inputs.toList with
              | [aId, bId] =>
                match lookupShape env aId, lookupShape env bId with
                | some aDims, some bDims =>
                  match parseCoreMatmulMode? trA trB scaleBits aDims bDims outDims with
                  | some (is4D, heads, m, k, n) =>
                    let (mmNodes, nextId') :=
                      buildCoreMatmulDagNodes aId bId outId aDims bDims outDims
                        is4D trA trB heads m k n scaleBits nextSynthId
                    some (mmNodes, (outId, outDims) :: env, cEnv, mat, nextId')
                  | none => none
                | _, _ => none
              | _ => none
            | _ => none
  | _ => none

/-- Extract a topological sequence of modelled CoreIR DAG nodes, threading materialization state
    and synthetic `ValueId`s. -/
def extractCoreDagNodes (env : List (ValueId × TensorDims)) (cEnv : CoreConstEnv)
    (mat : CoreMatState) (nextSynthId : ValueId) :
    List (IRNode CoreOp) →
      Option (List DagAneNode × List (ValueId × TensorDims) × CoreConstEnv × CoreMatState × ValueId)
  | [] => some ([], env, cEnv, mat, nextSynthId)
  | nd :: rest =>
    match extractCoreDagNode env cEnv mat nextSynthId nd with
    | none => none
    | some (cNodes1, env', cEnv', mat', nextSynthId') =>
      match extractCoreDagNodes env' cEnv' mat' nextSynthId' rest with
      | none => none
      | some (cNodesRest, envFinal, cEnvFinal, matFinal, nextSynthIdFinal) =>
        some (cNodes1 ++ cNodesRest, envFinal, cEnvFinal, matFinal, nextSynthIdFinal)

/-- Spec-owned decidable extractor for fp16 PE + NE Act + NE Conv + Pool + Reduce + C-View `SSAGraph CoreOp` DAGs
    (`1..3` fp16 positive-4D inputs, `1` non-aliased fp16 output, `nodes.size ≥ 1`, fresh SSA IDs). -/
def extractCoreDag? (g : SSAGraph CoreOp) : Option CoreDagDesc :=
  if g.nodes.size < 1 || g.inputs.size < 1 || g.inputs.size > 3 then none
  else match g.outputs.toList with
    | [outId] =>
      match extractDagInputs g.inputs.toList with
      | some (in0 :: restInps) =>
        let inps := in0 :: restInps
        let env0 := dagInputShapeEnv inps
        let mat0 : CoreMatState := { in0Id := in0.id, in0Dims := in0.dims }
        let nextSynth0 := maxGraphValueId g + 1
        match extractCoreDagNodes env0 [] mat0 nextSynth0 g.nodes.toList with
        | none => none
        | some (cNodes, envFinal, _, _, _) =>
          if cNodes.isEmpty || !dagNodesNormOk [] cNodes || (lookupShape env0 outId).isSome then none
          else match lookupShape envFinal outId with
            | none => none
            | some outDims =>
              some {
                inputs := inps.toArray
                nodes := cNodes.toArray
                outId := outId
                outDims := outDims
              }
      | _ => none
    | _ => none

/-- Decidable predicate asserting `g` is a modelled fp16 PE + NE Act CoreIR DAG. -/
def CoreDagGraph (g : SSAGraph CoreOp) : Prop :=
  (extractCoreDag? g).isSome = true

instance (g : SSAGraph CoreOp) : Decidable (CoreDagGraph g) :=
  inferInstanceAs (Decidable ((extractCoreDag? g).isSome = true))

/-- Extract the `CoreDagDesc` witnessed by `h : CoreDagGraph g`. -/
def coreDagDesc (g : SSAGraph CoreOp) (h : CoreDagGraph g) : CoreDagDesc :=
  (extractCoreDag? g).get h

/-- Output 3D `(C, H, W)` dimensions of a `CoreDagGraph`. -/
def coreDagOutDims (g : SSAGraph CoreOp) (h : CoreDagGraph g) : TensorDims :=
  (coreDagDesc g h).outDims

/-- Encode one CoreIR graph input from `env` into a `Machine.Surface UInt16`. -/
def coreInputSurface? (inp : DagAneInput) (env : Env UInt16) : Option (Machine.Surface UInt16) :=
  match env inp.id with
  | none => none
  | some t =>
    if hsh : t.shape = [1, inp.dims.c, inp.dims.h, inp.dims.w] then
      some (surfaceOf inp.dims (tensorValToTensor inp.dims t hsh))
    else none

/-- Encode a list of CoreIR graph inputs from `env` into HWX input surfaces in graph-input order. -/
def coreInputSurfacesList (inps : List DagAneInput) (env : Env UInt16) :
    Option (List (Machine.Surface UInt16)) :=
  match inps with
  | [] => some []
  | inp :: rest =>
    match coreInputSurface? inp env, coreInputSurfacesList rest env with
    | some s, some ss => some (s :: ss)
    | _, _ => none

/-- Encode all runtime inputs of a `CoreDagGraph` from `env` into HWX input surfaces. -/
def coreInputSurfaces (g : SSAGraph CoreOp) (h : CoreDagGraph g) (env : Env UInt16) :
    Option (Array (Machine.Surface UInt16)) :=
  (coreInputSurfacesList (coreDagDesc g h).inputs.toList env).map List.toArray

/-- Build a CoreIR `Env UInt16` binding every graph input of `g` from shaped 3D input tensors. -/
def coreEnvOfInputs (g : SSAGraph CoreOp) (h : CoreDagGraph g)
    (xs : (i : Fin (coreDagDesc g h).inputs.size) → Tensor UInt16 (coreDagDesc g h).inputs[i].dims) :
    Env UInt16 :=
  let desc := coreDagDesc g h
  (List.ofFn fun i : Fin desc.inputs.size =>
    (desc.inputs[i].id, tensorToTensorVal desc.inputs[i].dims (xs i))).foldr
    (fun p e => Env.set e p.1 p.2) Env.empty

-- ============================================================================
-- 4. Multi-Output CoreIR DAG Descriptor & Non-NaN Precondition
-- ============================================================================

/-- Spec-owned descriptor of a multi-output (`K ≥ 1`) modelled fp16 `SSAGraph CoreOp` DAG. -/
structure MultiCoreDagDesc where
  inputs : Array DagAneInput
  nodes : Array DagAneNode
  outputs : Array DagAneOutput
  deriving Repr, BEq, DecidableEq

/-- Spec-owned decidable extractor for multi-output (`K ≥ 1`) fp16 modelled `SSAGraph CoreOp` DAGs
    (`1..3` fp16 positive-4D inputs, `≥ 1` non-aliased fp16 outputs, `nodes.size ≥ 1`, fresh SSA IDs). -/
def extractMultiCoreDag? (g : SSAGraph CoreOp) : Option MultiCoreDagDesc :=
  if g.nodes.size < 1 || g.inputs.size < 1 || g.inputs.size > 3 || g.outputs.size < 1 then none
  else match extractDagInputs g.inputs.toList with
    | some (in0 :: restInps) =>
      let inps := in0 :: restInps
      let env0 := dagInputShapeEnv inps
      let mat0 : CoreMatState := { in0Id := in0.id, in0Dims := in0.dims }
      let nextSynth0 := maxGraphValueId g + 1
      match extractCoreDagNodes env0 [] mat0 nextSynth0 g.nodes.toList with
      | none => none
      | some (cNodes, envFinal, _, _, _) =>
        if cNodes.isEmpty || !dagNodesNormOk [] cNodes then none
        else match extractDagOutputs env0 envFinal g.outputs.toList with
          | none => none
          | some outs =>
            some {
              inputs := inps.toArray
              nodes := cNodes.toArray
              outputs := outs.toArray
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

/-- Encode all runtime inputs of a `MultiCoreDagGraph` from `env` into HWX input surfaces. -/
def multiCoreInputSurfaces (g : SSAGraph CoreOp) (h : MultiCoreDagGraph g) (env : Env UInt16) :
    Option (Array (Machine.Surface UInt16)) :=
  (coreInputSurfacesList (multiCoreDagDesc g h).inputs.toList env).map List.toArray

/-- `true` iff `u` is an IEEE 754 binary16 NaN bit pattern (exponent `0x1f`, non-zero fraction). -/
def isF16NaN (u : UInt16) : Bool :=
  (u &&& 0x7c00) == 0x7c00 && (u &&& 0x03ff) != 0

/-- Precondition asserting no tensor bound in `env` contains an IEEE fp16 NaN bit pattern
    (required for W-strip `w_slice` `neNorm` input copies: `neNorm` maps `-0.0` to `+0.0` and
    maps every exponent-31 pattern — `±Inf` and all NaNs — to signed infinity `±Inf`, i.e.,
    `u &&& 0xfc00`). -/
def EnvNonNaN (env : Env UInt16) : Prop :=
  ∀ v t, env v = some t → ∀ i, isF16NaN (t.data i) = false

end Vane.Spec
