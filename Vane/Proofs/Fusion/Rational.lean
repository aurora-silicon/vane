module

public import Vane.Spec.FrozenFusion
import all Vane.IR.Passes.CoreFuse
import Vane.Proofs.ProofHelpers
import Vane.Proofs.Fusion.Helpers
import Vane.Proofs.CoreToHwx.Common.DagInvariants

public section

namespace Vane.Proofs

open Vane.Float16
open Vane.Conv
open Vane.Lut
open Vane.IR
open Vane.Ane
open Vane.Verify
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 2. Genuine Non-Degenerate Rational Evaluators & Witnesses
--    (`coreFusionAllLawsInhabited`, `highFusionLawsInhabited`)
-- ============================================================================

def ratMapTensorF (f : Rat → Rat) (t : TensorVal Rat) : TensorVal Rat where
  shape := t.shape
  data := fun i => f (t.data i)

def ratConstTensorF (sh : List Nat) (q : Rat) : TensorVal Rat where
  shape := sh
  data := fun _ => q

def ratSigF (q : Rat) : Rat := 1 / (1 + q * q)

def ratActFnF : ConvActivation → Rat → Rat
  | .none => id
  | .relu => fun q => if q < 0 then 0 else q
  | .lut .sigmoid => ratSigF
  | .lut .silu => fun q => q * ratSigF q
  | .lut .gelu => fun q => q * q
  | .lut _ => id

def ratNeActFnF : NeActSpec → Rat → Rat
  | .relu => ratActFnF .relu
  | .copy => id
  | .lut s => ratActFnF (.lut s)

def ratSum (n : Nat) (f : Fin n → Rat) : Rat :=
  (List.finRange n).foldl (fun acc i => acc + f i) 0

theorem ratSum_mul_right (n : Nat) (f : Fin n → Rat) (c : Rat) :
    ratSum n (fun i => f i * c) = ratSum n f * c := by
  have haux : ∀ (xs : List (Fin n)) (init : Rat),
      xs.foldl (fun acc i => acc + f i * c) (init * c) =
      xs.foldl (fun acc i => acc + f i) init * c := by
    intro xs
    induction xs with
    | nil => intro init; rfl
    | cons x rest ih =>
      intro init
      simp only [List.foldl_cons, ← Rat.add_mul]
      exact ih (init + f x)
  unfold ratSum
  have h0 := haux (List.finRange n) 0
  rwa [Rat.zero_mul] at h0

theorem ratSum_congr {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i = g i) :
    ratSum n f = ratSum n g := by
  unfold ratSum; congr 1; funext acc i; rw [h i]

theorem nat_sqrt_mul_self (a : Nat) : Nat.sqrt (a * a) = a :=
  Nat.le_antisymm
    (Nat.le_of_not_lt fun h => Nat.not_le_of_gt (Nat.mul_lt_mul_of_lt_of_lt h h) (Nat.sqrt_le (a * a)))
    (Nat.le_of_not_lt fun h => Nat.not_lt_of_ge (Nat.mul_le_mul (Nat.succ_le_of_lt h) (Nat.succ_le_of_lt h)) (Nat.lt_succ_sqrt (a * a)))

theorem rat_sq_num_den (r : Rat) :
    (r * r).num = r.num * r.num ∧ (r * r).den = r.den * r.den := by
  rw [Rat.mul_def]
  unfold Rat.normalize
  have hcop : (r.num * r.num).natAbs.Coprime (r.den * r.den) := by
    rw [Int.natAbs_mul]
    exact (r.reduced.mul_left r.reduced).mul_right (r.reduced.mul_left r.reduced)
  have hgcd : (r.num * r.num).natAbs.gcd (r.den * r.den) = 1 := hcop
  simp only [hgcd, Rat.maybeNormalize, ↓reduceDIte, and_self]

theorem ratSqrt?_sq_of_pos (r : Rat) (hr : 0 < r) :
    ratSqrt? (r * r) = some r := by
  have hrNumPos : 0 < r.num := by
    have hlt := (Rat.lt_iff 0 r).mp hr
    change (0 : Int) * ↑r.den < r.num * (1 : Int) at hlt
    rwa [Int.zero_mul, Int.mul_one] at hlt
  obtain ⟨hNum, hDen⟩ := rat_sq_num_den r
  have hNumNonNeg : ¬((r * r).num < 0) :=
    hNum ▸ Int.not_lt.mpr (Int.mul_nonneg (Int.le_of_lt hrNumPos) (Int.le_of_lt hrNumPos))
  have hToNat : (r * r).num.toNat = r.num.toNat * r.num.toNat := by
    rw [hNum]
    have heq : (r.num.toNat : Int) = r.num := Int.toNat_of_nonneg (Int.le_of_lt hrNumPos)
    have hmul : ((r.num.toNat * r.num.toNat : Nat) : Int) = r.num * r.num := by
      rw [Int.natCast_mul, heq]
    rw [← hmul]; rfl
  unfold ratSqrt?
  simp only [hNumNonNeg, ↓reduceIte, hToNat, hDen, nat_sqrt_mul_self, beq_self_eq_true, Bool.and_self]
  congr 1
  have heq : (r.num.toNat : Int) = r.num := Int.toNat_of_nonneg (Int.le_of_lt hrNumPos)
  rw [heq, Rat.mkRat_self]

theorem f64ListToRat?_len {fs : List Float} {qs : List Rat}
    (h : f64ListToRat? fs = some qs) : qs.length = fs.length := by
  induction fs generalizing qs with
  | nil => cases h; rfl
  | cons f rest ih =>
    unfold f64ListToRat? at h
    cases hf : f64ToRat? f with | none => rw [hf] at h; cases h | some q =>
    cases hr : f64ListToRat? rest with | none => rw [hf, hr] at h; cases h | some qs' =>
    rw [hf, hr] at h; cases h; exact congrArg Nat.succ (ih hr)

theorem f64ListToRat?_getElem {fs : List Float} {qs : List Rat}
    (h : f64ListToRat? fs = some qs) :
    ∀ i (hi : i < fs.length), f64ToRat? fs[i] = some (qs[i]'(f64ListToRat?_len h ▸ hi)) := by
  induction fs generalizing qs with
  | nil => intro i hi; cases hi
  | cons f rest ih =>
    unfold f64ListToRat? at h
    cases hf : f64ToRat? f with | none => rw [hf] at h; cases h | some q =>
    cases hr : f64ListToRat? rest with | none => rw [hf, hr] at h; cases h | some qs' =>
    rw [hf, hr] at h; cases h
    intro i hi; cases i with | zero => exact hf | succ i' => exact ih hr i' (Nat.lt_of_succ_lt_succ hi)

theorem f64ArrayToRat?_size {fs : Array Float} {qs : Array Rat}
    (h : f64ArrayToRat? fs = some qs) : qs.size = fs.size := by
  obtain ⟨ql, hql, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [List.size_toArray, f64ListToRat?_len hql, Array.length_toList]

theorem f64ArrayToRat?_getD {fs : Array Float} {qs : Array Rat}
    (h : f64ArrayToRat? fs = some qs) {i : Nat} (hi : i < fs.size) :
    f64ToRat? fs[i] = some (qs.getD i 0) := by
  obtain ⟨ql, hql, rfl⟩ := Option.map_eq_some_iff.mp h
  have hiQ : i < ql.toArray.size := by rw [List.size_toArray, f64ListToRat?_len hql]; exact hi
  simp only [Array.getD, hiQ, ↓reduceDIte]
  exact f64ListToRat?_getElem hql i (Array.length_toList (xs := fs) ▸ hi)

theorem f64ArrayToRat?_replicate_zero (n : Nat) :
    f64ArrayToRat? (Array.replicate n 0.0) = some (Array.replicate n (0 : Rat)) := by
  have hList : f64ListToRat? (List.replicate n (0.0 : Float)) = some (List.replicate n (0 : Rat)) := by
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ, f64ListToRat?, ih]
      have h0 : f64ToRat? (0.0 : Float) = some (0 : Rat) := rfl
      rw [h0]
  unfold f64ArrayToRat?
  rw [Array.toList_replicate, hList]; rfl

theorem tensorVal_eq_of_data {α : Type} {a b : TensorVal α}
    (hsh : a.shape = b.shape)
    (hdata : ∀ (i : Fin (shapeProd a.shape)), a.data i = b.data ⟨i.val, hsh ▸ i.isLt⟩) :
    a = b := by
  cases a; cases b; dsimp only at hsh; subst hsh; congr; funext i; exact hdata i

def ratChannelIdx (sh : List Nat) (flatIdx : Nat) : Nat :=
  match sh with
  | [_, c, h, w] => (flatIdx / (h * w)) % c
  | _ => 0

theorem ratChannelIdx_lt {sh : List Nat} (hlen : sh.length = 4)
    (hcPos : 0 < sh[1]!) (flatIdx : Nat) : ratChannelIdx sh flatIdx < sh[1]! := by
  rcases sh with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> try cases hlen
  exact Nat.mod_lt _ hcPos

def ratEvalConst (p : ConstPayload) (outTy : TensorType) : Option (TensorVal Rat) :=
  if !outTy.hasPositiveDims then none
  else match p.toFloat64? with
    | none => none
    | some fs =>
      match f64ArrayToRat? fs with
      | none => none
      | some qs =>
        if qs.size == shapeProd outTy.shape.toList then
          some { shape := outTy.shape.toList, data := fun i => qs.getD i.val 0 }
        else none

def ratBiasOk (b? : Option (TensorVal Rat)) (cout : Nat) : Bool :=
  match b? with
  | none => true
  | some b => shapeProd b.shape == cout

def ratBiasVal (b? : Option (TensorVal Rat)) (oc : Nat) : Rat :=
  match b? with
  | none => 0
  | some b => if hb : oc < shapeProd b.shape then b.data ⟨oc, hb⟩ else 0

def list4? {α : Type} : List α → Option (α × α × α × α)
  | [a, b, c, d] => some (a, b, c, d)
  | _ => none

theorem list4?_eq_some {α : Type} : ∀ {xs : List α} {a b c d : α},
    list4? xs = some (a, b, c, d) → xs = [a, b, c, d]
  | [_, _, _, _], _, _, _, _, h => by cases h; rfl

def ratEvalConv (act : ConvActivation)
    (x w : TensorVal Rat) (b? : Option (TensorVal Rat)) (outTy : TensorType) :
    Option (TensorVal Rat) :=
  if !(outTy.hasPositiveDims && outTy.shape.size == 4) then none
  else
    let cout := outTy.shape[1]!
    if hx : 0 < shapeProd x.shape then
      match list4? w.shape with
      | some (cW, d1, d2, d3) =>
        let perOut := d1 * (d2 * d3)
        if cW == cout && cout > 0 && perOut > 0 && ratBiasOk b? cout then
          some {
            shape := outTy.shape.toList
            data := fun i =>
              let oc := ratChannelIdx outTy.shape.toList i.val
              let lin : Rat := ratSum perOut fun k =>
                let xi := x.data ⟨(i.val + k.val) % shapeProd x.shape, Nat.mod_lt _ hx⟩
                let wIdx := oc * perOut + k.val
                let wi := if hw : wIdx < shapeProd w.shape then w.data ⟨wIdx, hw⟩ else 0
                xi * wi
              ratActFnF act (lin + ratBiasVal b? oc)
          }
        else none
      | none => none
    else none

def ratMatmulGrid (trA trB : Bool) (qSc : Rat) (h m k n : Nat)
    (a b : TensorVal Rat) : TensorVal Rat where
  shape := [1, h, m, n]
  data := fun outIdx =>
    let mn := m * n
    let bi := outIdx.val / mn
    let rem := outIdx.val % mn
    let mi := rem / n
    let ni := rem % n
    qSc * ratSum k fun ki =>
      let idxA := if trA then bi * (k * m) + ki.val * m + mi else bi * (m * k) + mi * k + ki.val
      let idxB := if trB then bi * (n * k) + ni * k + ki.val else bi * (k * n) + ki.val * n + ni
      let va := if hlt : idxA < shapeProd a.shape then a.data ⟨idxA, hlt⟩ else 0
      let vb := if hlt : idxB < shapeProd b.shape then b.data ⟨idxB, hlt⟩ else 0
      va * vb

def ratMatmul4DSpec? (trA trB : Bool) (aSh bSh oSh : List Nat) :
    Option (Nat × Nat × Nat × Nat) :=
  match list4? aSh, list4? bSh, list4? oSh with
  | some (nA, cA, hA, wA), some (nB, cB, hB, wB), some (nO, cO, hO, wO) =>
    let (m, kA) := if trA then (wA, hA) else (hA, wA)
    let (kB, n) := if trB then (wB, hB) else (hB, wB)
    if nA == 1 && nB == 1 && nO == 1 && cA > 0 && m > 1 && kA > 1 && n > 1 &&
       cA == cB && kA == kB && cO == cA && hO == m && wO == n then
      some (cA, m, kA, n)
    else none
  | _, _, _ => none

def ratEvalMatmul (trA trB : Bool) (scaleBits : UInt16)
    (a b : TensorVal Rat) (outTy : TensorType) : Option (TensorVal Rat) :=
  match f16ToRat? scaleBits with
  | none => none
  | some qSc =>
    match ratMatmul4DSpec? trA trB a.shape b.shape outTy.shape.toList with
    | none => none
    | some (h, m, k, n) => some (ratMatmulGrid trA trB qSc h m k n a b)

def ratCoreAllEvalOp1 (op : CoreOp) (ins : List (TensorVal Rat)) (outTy : TensorType) :
    Option (TensorVal Rat) :=
  match op with
  | .const p => match ins with | [] => ratEvalConst p outTy | _ => none
  | .lut neAct => match ins with
    | [t] => if t.shape == outTy.shape.toList then some (ratMapTensorF (ratNeActFnF neAct) t) else none
    | _ => none
  | .elemUnary (.scalarMul bits) => match ins with
    | [m] =>
      if m.shape == outTy.shape.toList then
        (f16ToRat? bits).map fun qSc => ratMapTensorF (· * qSc) m
      else none
    | _ => none
  | .elemUnary (.scalarDiv bits) => match ins with
    | [m] =>
      if m.shape == outTy.shape.toList then
        match f16ToRat? bits with
        | some qSc => if qSc == 0 then none else some (ratMapTensorF (· / qSc) m)
        | none => none
      else none
    | _ => none
  | .elemBinary .mul => match ins with
    | [a, b] =>
      if h : a.shape = b.shape then
        if a.shape == outTy.shape.toList then
          some { shape := a.shape, data := fun i => a.data i * b.data ⟨i.val, h ▸ i.isLt⟩ }
        else none
      else if a.shape == outTy.shape.toList && shapeProd b.shape == 1 then
        if hb : 0 < shapeProd b.shape then some (ratMapTensorF (· * b.data ⟨0, hb⟩) a) else none
      else if b.shape == outTy.shape.toList && shapeProd a.shape == 1 then
        if ha : 0 < shapeProd a.shape then some (ratMapTensorF (a.data ⟨0, ha⟩ * ·) b) else none
      else none
    | _ => none
  | .elemBinary .div => match ins with
    | [a, b] =>
      if a.shape == outTy.shape.toList && shapeProd b.shape == 1 then
        if hb : 0 < shapeProd b.shape then
          let d := b.data ⟨0, hb⟩
          if d == 0 then none else some (ratMapTensorF (· / d) a)
        else none
      else none
    | _ => none
  | .elemBinary .add => match ins with
    | [a, b] =>
      if a.shape == outTy.shape.toList && isChannelBiasShapeCore b.shape.toArray outTy.shape then
        some { shape := a.shape, data := fun i => a.data i + ratBiasVal (some b) (ratChannelIdx a.shape i.val) }
      else if b.shape == outTy.shape.toList && isChannelBiasShapeCore a.shape.toArray outTy.shape then
        some { shape := b.shape, data := fun i => ratBiasVal (some a) (ratChannelIdx b.shape i.val) + b.data i }
      else if h : a.shape = b.shape then
        if a.shape == outTy.shape.toList then
          some { shape := a.shape, data := fun i => a.data i + b.data ⟨i.val, h ▸ i.isLt⟩ }
        else none
      else none
    | _ => none
  | .conv _ _ _ _ _ _ false act => match ins with | [x, w] => ratEvalConv act x w none outTy | _ => none
  | .conv _ _ _ _ _ _ true act => match ins with | [x, w, b] => ratEvalConv act x w (some b) outTy | _ => none
  | .transpose perm => match ins with | [x] => evalTranspose perm x | _ => none
  | .matmul trA trB scaleBits => match ins with | [a, b] => ratEvalMatmul trA trB scaleBits a b outTy | _ => none
  | _ => none

theorem ratOptMap_singleton_eq {α : Type} {o : Option α} {x : α} :
    o.map (fun r => [r]) = some [x] ↔ o = some x := by
  cases o with
  | none => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | some y => exact ⟨(fun h => by cases h; rfl), (fun h => by cases h; rfl)⟩

def mkSingleOutSemantics {Op α : Type}
    (eval1 : Op → List (TensorVal α) → TensorType → Option (TensorVal α)) : OpSemantics Op α where
  evalOp op ins
    | [outTy] => (eval1 op ins outTy).map (fun r => [r])
    | _ => none
  evalOp_len _ _ outTys _ h := by
    rcases outTys with _ | ⟨_, _ | _⟩ <;> try cases h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl

theorem mkSingleOutSemantics_evalOp_eq {Op α : Type}
    {eval1 : Op → List (TensorVal α) → TensorType → Option (TensorVal α)}
    {op : Op} {ins : List (TensorVal α)} {ty : TensorType} {v : TensorVal α} :
    (mkSingleOutSemantics eval1).evalOp op ins [ty] = some [v] ↔ eval1 op ins ty = some v :=
  ratOptMap_singleton_eq

def ratCoreAllSemantics : OpSemantics CoreOp Rat :=
  mkSingleOutSemantics ratCoreAllEvalOp1

theorem array_toList_getElem!_one (a : Array Nat) (h : a.size = 4) : a.toList[1]! = a[1]! := by
  have hlen : a.toList.length = 4 := (Array.length_toList (xs := a)).trans h
  rcases hs : a.toList with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | _⟩⟩⟩⟩ <;>
    try (rw [hs] at hlen; cases hlen)
  rw [← Array.toArray_toList (xs := a), hs]; rfl

theorem ratChannelIdx_eq_of_selfBias {sh : Array Nat} (h4 : sh.size = 4)
    (hSelf : isChannelBiasShapeCore sh sh = true) {i : Nat} (hi : i < sh[1]!) :
    ratChannelIdx sh.toList i = i := by
  have hne0 : (sh[1]! == 0) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hi))
  unfold isChannelBiasShapeCore at hSelf
  simp only [h4, show (4 == 2) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hne0] at hSelf
  have hlen : sh.toList.length = 4 := (Array.length_toList (xs := sh)).trans h4
  rcases hs : sh.toList with _ | ⟨n, _ | ⟨c, _ | ⟨h, _ | ⟨w, _ | _⟩⟩⟩⟩ <;>
    try (rw [hs] at hlen; cases hlen)
  have hArr : sh = #[n, c, h, w] := by rw [← Array.toArray_toList (xs := sh), hs]
  rw [hArr] at hSelf
  change (#[n, c, h, w] == #[1, c, 1, 1] || #[n, c, h, w] == #[c, 1, 1] ||
    (c == 1 && (#[n, c, h, w].isEmpty || #[n, c, h, w] == #[1] || #[n, c, h, w] == #[1, 1]))) = true at hSelf
  have hhw1 : h = 1 ∧ w = 1 := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hSelf
    rcases hSelf with (hEq | hEq) | ⟨_, (hE | hE) | hE⟩
    · have hsz := congrArg Array.toList hEq
      simp only [List.cons.injEq, and_true] at hsz
      exact ⟨hsz.2.2.1, hsz.2.2.2⟩
    · have hsz := congrArg Array.size hEq; cases hsz
    · have hsz := congrArg Array.size hE; cases hsz
    · have hsz := congrArg Array.size hE; cases hsz
    · have hsz := congrArg Array.size hE; cases hsz
  rw [show sh[1]! = c by rw [hArr]; rfl] at hi
  rw [ratChannelIdx, hhw1.1, hhw1.2, Nat.mul_one, Nat.div_one, Nat.mod_eq_of_lt hi]

theorem ratEvalConv_elim {act : ConvActivation} {x w : TensorVal Rat}
    {b? : Option (TensorVal Rat)} {outTy : TensorType} {c : TensorVal Rat}
    (h : ratEvalConv act x w b? outTy = some c) :
    outTy.hasPositiveDims = true ∧ outTy.shape.size = 4 ∧
    ∃ (hx : 0 < shapeProd x.shape) (cW d1 d2 d3 : Nat),
      w.shape = [cW, d1, d2, d3] ∧
      cW = outTy.shape[1]! ∧ outTy.shape[1]! > 0 ∧ d1 * (d2 * d3) > 0 ∧
      ratBiasOk b? outTy.shape[1]! = true ∧
      c = {
        shape := outTy.shape.toList
        data := fun i =>
          let oc := ratChannelIdx outTy.shape.toList i.val
          let lin : Rat := ratSum (d1 * (d2 * d3)) fun k =>
            let xi := x.data ⟨(i.val + k.val) % shapeProd x.shape, Nat.mod_lt _ hx⟩
            let wIdx := oc * (d1 * (d2 * d3)) + k.val
            let wi := if hw : wIdx < shapeProd w.shape then w.data ⟨wIdx, hw⟩ else 0
            xi * wi
          ratActFnF act (lin + ratBiasVal b? oc)
      } := by
  unfold ratEvalConv at h
  cases hOut : (outTy.hasPositiveDims && outTy.shape.size == 4) with
  | false => rw [hOut] at h; cases h
  | true =>
    simp only [hOut, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at hOut
    obtain ⟨hx, h⟩ := option_dite_some h
    cases hW : list4? w.shape with
    | none => rw [hW] at h; cases h
    | some p =>
      rcases p with ⟨cW, d1, d2, d3⟩
      rw [hW] at h; dsimp only at h
      obtain ⟨hc, h⟩ := option_ite_some_none h; cases h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      exact ⟨hOut.1, hOut.2, hx, cW, d1, d2, d3, list4?_eq_some hW, hc.1.1.1, hc.1.1.2, hc.1.2, hc.2, rfl⟩

theorem ratMatmul4DSpec?_elim {trA trB : Bool} {aSh bSh oSh : List Nat} {h m k n : Nat}
    (hSp : ratMatmul4DSpec? trA trB aSh bSh oSh = some (h, m, k, n)) :
    aSh = (if trA then [1, h, k, m] else [1, h, m, k]) ∧
    bSh = (if trB then [1, h, n, k] else [1, h, k, n]) ∧
    oSh = [1, h, m, n] ∧ h > 0 ∧ m > 1 ∧ k > 1 ∧ n > 1 := by
  unfold ratMatmul4DSpec? at hSp
  cases hA : list4? aSh with | none => rw [hA] at hSp; exact (none_ne_some hSp).elim | some pA =>
  cases hB : list4? bSh with | none => rw [hA, hB] at hSp; exact (none_ne_some hSp).elim | some pB =>
  cases hO : list4? oSh with | none => rw [hA, hB, hO] at hSp; exact (none_ne_some hSp).elim | some pO =>
  rcases pA with ⟨nA, cA, hA', wA⟩; rcases pB with ⟨nB, cB, hB', wB⟩; rcases pO with ⟨nO, cO, hO', wO⟩
  rw [hA, hB, hO] at hSp; dsimp only at hSp
  obtain ⟨hc, hEq⟩ := option_ite_some_none hSp
  have hTup := Option.some.inj hEq; simp only [Prod.mk.injEq] at hTup
  obtain ⟨rfl, hmEq, hkEq, hnEq⟩ := hTup
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hcP⟩, hm⟩, hk⟩, hn⟩, rfl⟩, hK⟩, rfl⟩, hH⟩, hW⟩ := hc
  rw [list4?_eq_some hA, list4?_eq_some hB, list4?_eq_some hO]
  cases trA <;> cases trB <;>
    (simp only [Bool.false_eq_true, ↓reduceIte] at hmEq hkEq hnEq hm hk hn hK hH hW
     subst hmEq hkEq hnEq; exact ⟨rfl, by rw [hK]; rfl, by rw [hH, hW], hcP, hm, hk, hn⟩)

theorem ratEvalMatmul_shape (trA trB : Bool) (scaleBits : UInt16) (a b m : TensorVal Rat)
    (outTy : TensorType) (h : ratEvalMatmul trA trB scaleBits a b outTy = some m) :
    m.shape = outTy.shape.toList := by
  unfold ratEvalMatmul at h
  generalize f16ToRat? scaleBits = oSc at h; rcases oSc with _ | qSc; · cases h
  dsimp only at h
  generalize hSp : ratMatmul4DSpec? trA trB a.shape b.shape outTy.shape.toList = oSp at h
  rcases oSp with _ | ⟨hh, mm, kk, nn⟩; · cases h
  cases h; exact (ratMatmul4DSpec?_elim hSp).2.2.1.symm

theorem ratEvalMatmul_scale_eq (trA trB : Bool) (oldBits newBits : UInt16)
    (qOld qNew : Rat) (a b m : TensorVal Rat) (outTy : TensorType)
    (hOld : f16ToRat? oldBits = some qOld) (hNew : f16ToRat? newBits = some qNew)
    (hMm : ratEvalMatmul trA trB oldBits a b outTy = some m)
    (f : Rat → Rat) (hf : ∀ d : Rat, f (qOld * d) = qNew * d) :
    ratEvalMatmul trA trB newBits a b outTy = some (ratMapTensorF f m) := by
  unfold ratEvalMatmul at hMm ⊢; rw [hOld] at hMm; rw [hNew]
  generalize hSp : ratMatmul4DSpec? trA trB a.shape b.shape outTy.shape.toList = oSp at hMm ⊢
  rcases oSp with _ | ⟨h, m0, k, n⟩; · cases hMm
  cases hMm; exact congrArg some (tensorVal_eq_of_data rfl fun i => (hf _).symm)

theorem matmulOutIdx_bounds {h m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (outIdx : Fin (shapeProd [1, h, m, n])) :
    outIdx.val / (m * n) < h ∧ outIdx.val % (m * n) / n < m ∧ outIdx.val % (m * n) % n < n := by
  have hmnPos : 0 < m * n := Nat.mul_pos hm hn
  have hOutLt : outIdx.val < h * (m * n) := by
    have hlt := outIdx.isLt; simp only [shapeProd, Nat.one_mul, Nat.mul_one] at hlt; exact hlt
  exact ⟨(Nat.div_lt_iff_lt_mul hmnPos).mpr hOutLt,
    (Nat.div_lt_iff_lt_mul hn).mpr (Nat.mod_lt _ hmnPos), Nat.mod_lt _ hn⟩

theorem ratMatmulGrid_trA_0132 (trB : Bool) (qSc : Rat) (h m k n : Nat)
    (hh : 0 < h) (hm : 0 < m) (hk : 0 < k) (hn : 0 < n) (origA aT b : TensorVal Rat)
    (hOrigSh : origA.shape = [1, h, k, m]) (hTr : evalTranspose #[0, 1, 3, 2] origA = some aT) :
    ratMatmulGrid false trB qSc h m k n aT b = ratMatmulGrid true trB qSc h m k n origA b := by
  obtain ⟨haTSh, haTData⟩ := evalTranspose_0132_data_poly hh hk hm hOrigSh hTr
  refine tensorVal_eq_of_data rfl fun outIdx => ?_
  dsimp only [ratMatmulGrid]; congr 1; apply ratSum_congr; intro ki
  obtain ⟨hbiLt, hmiLt, _⟩ := matmulOutIdx_bounds hm hn outIdx
  have h1 : flatIdx4D { c := h, h := m, w := k } (outIdx.val / (m * n)) (outIdx.val % (m * n) / n) ki.val < shapeProd aT.shape :=
    haTSh ▸ flatIdx4D_lt { c := h, h := m, w := k } ⟨_, hbiLt⟩ ⟨_, hmiLt⟩ ki
  have h2 : flatIdx4D { c := h, h := k, w := m } (outIdx.val / (m * n)) ki.val (outIdx.val % (m * n) / n) < shapeProd origA.shape :=
    hOrigSh ▸ flatIdx4D_lt { c := h, h := k, w := m } ⟨_, hbiLt⟩ ki ⟨_, hmiLt⟩
  have hEq := haTData ⟨_, hbiLt⟩ ⟨_, hmiLt⟩ ki
  dsimp only [flatIdx4D] at h1 h2 hEq
  simp only [Bool.false_eq_true, ↓reduceIte, h1, h2, ↓reduceDIte, hEq]

theorem ratMatmulGrid_trB_0132 (trA : Bool) (qSc : Rat) (h m k n : Nat)
    (hh : 0 < h) (hm : 0 < m) (hk : 0 < k) (hn : 0 < n) (a origB bT : TensorVal Rat)
    (hOrigSh : origB.shape = [1, h, n, k]) (hTr : evalTranspose #[0, 1, 3, 2] origB = some bT) :
    ratMatmulGrid trA false qSc h m k n a bT = ratMatmulGrid trA true qSc h m k n a origB := by
  obtain ⟨hbTSh, hbTData⟩ := evalTranspose_0132_data_poly hh hn hk hOrigSh hTr
  refine tensorVal_eq_of_data rfl fun outIdx => ?_
  dsimp only [ratMatmulGrid]; congr 1; apply ratSum_congr; intro ki
  obtain ⟨hbiLt, _, hniLt⟩ := matmulOutIdx_bounds hm hn outIdx
  have h1 : flatIdx4D { c := h, h := k, w := n } (outIdx.val / (m * n)) ki.val (outIdx.val % (m * n) % n) < shapeProd bT.shape :=
    hbTSh ▸ flatIdx4D_lt { c := h, h := k, w := n } ⟨_, hbiLt⟩ ki ⟨_, hniLt⟩
  have h2 : flatIdx4D { c := h, h := n, w := k } (outIdx.val / (m * n)) (outIdx.val % (m * n) % n) ki.val < shapeProd origB.shape :=
    hOrigSh ▸ flatIdx4D_lt { c := h, h := n, w := k } ⟨_, hbiLt⟩ ⟨_, hniLt⟩ ki
  have hEq := hbTData ⟨_, hbiLt⟩ ki ⟨_, hniLt⟩
  dsimp only [flatIdx4D] at h1 h2 hEq
  simp only [Bool.false_eq_true, ↓reduceIte, h1, h2, ↓reduceDIte, hEq]

theorem evalTranspose_0132_orig_shape {α : Type} {orig tT : TensorVal α} {b0 h r c : Nat}
    (hTr : evalTranspose #[0, 1, 3, 2] orig = some tT) (hTSh : tT.shape = [b0, h, r, c]) :
    orig.shape = [b0, h, c, r] := by
  obtain ⟨hsh, hlen, _⟩ := evalTranspose_shape_eq hTr
  rcases hs : orig.shape with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | _⟩⟩⟩⟩ <;>
    try (rw [hs] at hlen; cases hlen)
  rw [hTSh, hs] at hsh
  change [b0, h, r, c] = [d0, d1, d3, d2] at hsh
  simp only [List.cons.injEq, and_true] at hsh
  rcases hsh with ⟨rfl, rfl, rfl, rfl⟩; rfl

theorem ratEvalConst_elim {p : ConstPayload} {outTy : TensorType} {v : TensorVal Rat}
    (h : ratEvalConst p outTy = some v) :
    outTy.hasPositiveDims = true ∧ ∃ fs qs, p.toFloat64? = some fs ∧ f64ArrayToRat? fs = some qs ∧
      qs.size = shapeProd outTy.shape.toList ∧ v = { shape := outTy.shape.toList, data := fun i => qs.getD i.val 0 } := by
  unfold ratEvalConst at h; obtain ⟨hpos, h⟩ := option_ite_none_some h
  cases hf : p.toFloat64? with | none => rw [hf] at h; cases h | some fs =>
  rw [hf] at h; dsimp only at h
  cases hq : f64ArrayToRat? fs with | none => rw [hq] at h; cases h | some qs =>
  rw [hq] at h; dsimp only at h
  obtain ⟨hsz, h⟩ := option_ite_some_none h; cases h
  exact ⟨(by cases hp : outTy.hasPositiveDims <;> rw [hp] at hpos <;> first | rfl | cases hpos), fs, qs, rfl, hq, beq_iff_eq.mp hsz, rfl⟩

theorem ratEvalConst_elim_known {p : ConstPayload} {fs : Array Float} {qs : Array Rat}
    {ty : TensorType} {v : TensorVal Rat}
    (hpf : p.toFloat64? = some fs) (hq : f64ArrayToRat? fs = some qs)
    (hc : ratEvalConst p ty = some v) :
    ty.hasPositiveDims = true ∧ qs.size = shapeProd ty.shape.toList ∧
    v = { shape := ty.shape.toList, data := fun i => qs.getD i.val 0 } := by
  obtain ⟨hpos, fs', qs', hpf', hq', hsz, hv⟩ := ratEvalConst_elim hc
  rcases Option.some.inj (hpf.symm.trans hpf') with rfl
  rcases Option.some.inj (hq.symm.trans hq') with rfl
  exact ⟨hpos, hsz, hv⟩

theorem ratEvalConst_singleton (f : Float) (q : Rat) (ty : TensorType)
    (hq : f64ToRat? f = some q) (hpos : ty.hasPositiveDims = true) (hsp : shapeProd ty.shape.toList = 1) :
    ratEvalConst (.f32 #[f]) ty = some (ratConstTensorF ty.shape.toList q) := by
  unfold ratEvalConst
  simp only [hpos, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ConstPayload.toFloat64?,
    f64ArrayToRat?, f64ListToRat?, hq, hsp, Option.map_some, List.size_toArray,
    List.length_cons, List.length_nil, beq_self_eq_true, Option.some.injEq]
  refine tensorVal_eq_of_data rfl fun i => ?_
  have hi0 : i.val = 0 := Nat.lt_one_iff.mp (hsp ▸ i.isLt)
  simp only [ratConstTensorF, hi0]; rfl

theorem ratEvalConv_act_fuse {convAct : ConvActivation} {x w c y : TensorVal Rat}
    {b? : Option (TensorVal Rat)} {convTy : TensorType}
    (hC : ratEvalConv .none x w b? convTy = some c) (hy : y = ratMapTensorF (ratActFnF convAct) c) :
    ratEvalConv convAct x w b? convTy = some y := by
  obtain ⟨hPos, h4, hx, cW, d1, d2, d3, hW, hcW, hCout, hPer, hBias, rfl⟩ := ratEvalConv_elim hC
  cases w with | mk wSh wData =>
  dsimp only at hW; subst hW; subst hy; unfold ratEvalConv
  simp only [hPos, h4, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hx, ↓reduceDIte, list4?, hcW, hCout, hPer, decide_true, hBias]; rfl

theorem ratEvalConv_unit (qx qw : Rat) (b? : Option Rat) :
    ratEvalConv .none (ratConstTensorF [1, 1, 1, 1] qx) (ratConstTensorF [1, 1, 1, 1] qw)
      (b?.map (ratConstTensorF [1])) { shape := #[1, 1, 1, 1], dtype := .fp16 } =
    some (ratConstTensorF [1, 1, 1, 1] (qx * qw + b?.getD 0)) := by
  unfold ratEvalConv ratBiasOk
  have h1 : (({ shape := #[1, 1, 1, 1], dtype := .fp16 } : TensorType).hasPositiveDims &&
      ((#[1, 1, 1, 1] : Array Nat).size == 4)) = true := by
    rw [TensorType.hasPositiveDims, ← Array.all_toList]; rfl
  have hx : 0 < 1 := Nat.zero_lt_one
  cases b? <;>
    (simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
       h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ratConstTensorF, shapeProd, Nat.mul_one,
       hx, ↓reduceDIte, list4?, show (#[1, 1, 1, 1] : Array Nat)[1]! = 1 from rfl, beq_self_eq_true,
       decide_true, Bool.and_self, Option.some.injEq]
     refine tensorVal_eq_of_data rfl fun i => ?_
     have hi0 : i.val = 0 := Nat.lt_one_iff.mp i.isLt
     dsimp only [ratChannelIdx, ratSum, ratActFnF, id, ratBiasVal]
     rw [hi0]
     simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.foldl_cons, List.foldl_nil,
       shapeProd, Fin.val_zero, Nat.mul_one, Nat.div_one, Nat.zero_mod, Nat.zero_add, Nat.zero_lt_one, ↓reduceDIte, Rat.zero_add])

theorem ratTensor_data0_eq {a b : TensorVal Rat} (heq : a = b)
    (ha : 0 < shapeProd a.shape) (hb : 0 < shapeProd b.shape) :
    a.data ⟨0, ha⟩ = b.data ⟨0, hb⟩ := by subst heq; rfl

theorem ratConstTensorF_ne {sh : List Nat} {q1 q2 : Rat}
    (hpos : 0 < shapeProd sh) (hne : q1 ≠ q2) :
    ratConstTensorF sh q1 ≠ ratConstTensorF sh q2 :=
  fun heq => hne (ratTensor_data0_eq heq hpos hpos)

theorem ratCoreAll_convAddBiasLaw : ConvAddBiasFusionLaw ratCoreAllSemantics := by
  intro kh kw sh sw pads groups bPay bTy convOutTy x w bOrig c y hShapeOk _ hConst hConv hAdd
  rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq] at hConst hConv
  obtain ⟨hCoutPos, hbProd, _⟩ := isChannelBiasShapeCore_elim hShapeOk
  obtain ⟨_, fs, qs, hF64Val, hQVal, hQSz, hbOrigEq⟩ := ratEvalConst_elim hConst
  have hQSzEq : qs.size = convOutTy.shape[1]! := hQSz.trans hbProd
  obtain ⟨hOutPos, hOut4, hxPos, cW, d1, d2, d3, hWSh, hcW, _, hPerPos, _, hcEq⟩ := ratEvalConv_elim hConv
  let linFn (i : Fin (shapeProd convOutTy.shape.toList)) : Rat :=
    let oc := ratChannelIdx convOutTy.shape.toList i.val
    ratSum (d1 * (d2 * d3)) fun k =>
      x.data ⟨(i.val + k.val) % shapeProd x.shape, Nat.mod_lt _ hxPos⟩ *
      if hw : oc * (d1 * (d2 * d3)) + k.val < shapeProd w.shape then w.data ⟨oc * (d1 * (d2 * d3)) + k.val, hw⟩ else 0
  have hcEq' : c = { shape := convOutTy.shape.toList, data := linFn } :=
    hcEq.trans (tensorVal_eq_of_data rfl fun _ => Rat.add_zero _)
  have hocLtCout : ∀ i : Fin (shapeProd convOutTy.shape.toList), ratChannelIdx convOutTy.shape.toList i.val < convOutTy.shape[1]! := fun i => by
    have h1Eq := array_toList_getElem!_one convOutTy.shape hOut4
    have hlt := ratChannelIdx_lt ((Array.length_toList (xs := convOutTy.shape)).trans hOut4) (h1Eq ▸ hCoutPos) i.val
    rwa [h1Eq] at hlt
  have hYEq : y = { shape := convOutTy.shape.toList, data := fun i => linFn i + qs.getD (ratChannelIdx convOutTy.shape.toList i.val) 0 } := by
    have hocLt : ∀ i : Fin (shapeProd convOutTy.shape.toList), ratChannelIdx convOutTy.shape.toList i.val < shapeProd bTy.shape.toList := fun i => hbProd ▸ hocLtCout i
    rcases hAdd with hAdd | hAdd <;> (rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq, hcEq', hbOrigEq] at hAdd; dsimp only [ratCoreAllEvalOp1] at hAdd)
    · simp only [beq_self_eq_true, Array.toArray_toList, hShapeOk, Bool.and_self, ↓reduceIte, Option.some.injEq] at hAdd
      exact hAdd.symm.trans (tensorVal_eq_of_data rfl fun i => by simp only [ratBiasVal, hocLt i, ↓reduceDIte])
    · by_cases hSame : bTy.shape.toList = convOutTy.shape.toList
      · have hSelfOk : isChannelBiasShapeCore convOutTy.shape convOutTy.shape = true :=
          (by rw [← Array.toArray_toList (xs := bTy.shape), ← Array.toArray_toList (xs := convOutTy.shape), hSame] : bTy.shape = convOutTy.shape) ▸ hShapeOk
        simp only [hSame, beq_self_eq_true, Array.toArray_toList, hSelfOk, Bool.and_self, ↓reduceIte, Option.some.injEq] at hAdd
        refine hAdd.symm.trans (tensorVal_eq_of_data hSame fun i => ?_)
        have hiSame := ratChannelIdx_eq_of_selfBias hOut4 hSelfOk (Nat.lt_of_lt_of_eq i.isLt hbProd)
        have hltI : i.val < shapeProd convOutTy.shape.toList := Nat.lt_of_lt_of_eq i.isLt (congrArg shapeProd hSame)
        dsimp only; simp only [ratBiasVal, hiSame, hltI, ↓reduceDIte]; exact Rat.add_comm _ _
      · simp only [beq_eq_false_iff_ne.mpr hSame, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true, Array.toArray_toList, hShapeOk, Bool.and_self, Option.some.injEq] at hAdd
        exact hAdd.symm.trans (tensorVal_eq_of_data rfl fun i => by simp only [ratBiasVal, hocLt i, ↓reduceDIte]; exact Rat.add_comm _ _)
  have hConvWithBias : ∀ (bSh : List Nat) (hbP : shapeProd bSh = convOutTy.shape[1]!),
      ratEvalConv .none x w (some { shape := bSh, data := fun i => qs.getD i.val 0 }) convOutTy = some y := fun bSh hbP => by
    rw [hYEq]; unfold ratEvalConv ratBiasOk
    simp only [hOutPos, hOut4, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hxPos, ↓reduceDIte, hWSh, list4?, hcW, hCoutPos, hPerPos, decide_true, hbP, Option.some.injEq]
    exact tensorVal_eq_of_data rfl fun i => by simp only [ratBiasVal, hbP, hocLtCout i, ↓reduceDIte, ratActFnF, id, linFn, hWSh, hcW]
  cases h1D : (bTy.shape == #[convOutTy.shape[1]!]) with
  | true => simp only [↓reduceIte, hbOrigEq]; exact mkSingleOutSemantics_evalOp_eq.mpr (hConvWithBias bTy.shape.toList hbProd)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hPos1D : ({ shape := #[convOutTy.shape[1]!], dtype := bTy.dtype } : TensorType).hasPositiveDims = true := by
      rw [TensorType.hasPositiveDims, ← Array.all_toList]; simp only [List.all_cons, List.all_nil, decide_eq_true_eq, Bool.and_true]; exact hCoutPos
    refine ⟨{ shape := [convOutTy.shape[1]!], data := fun i => qs.getD i.val 0 }, rfl, ?_,
      mkSingleOutSemantics_evalOp_eq.mpr (hConvWithBias [convOutTy.shape[1]!] (shapeProd_1d_eq _))⟩
    rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq]; dsimp only [ratCoreAllEvalOp1]; unfold ratEvalConst
    simp only [hPos1D, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hF64Val, hQVal, shapeProd_1d_eq, hQSzEq, beq_self_eq_true]

theorem ratCoreAll_matmulTransposeLaw : MatmulTransposeFusionLaw ratCoreAllSemantics := by
  have h4D_perm : ∀ {aTy bTy : TensorType} {perm : Array Nat} {trA trB : Bool} {cA hA wA cB hB wB : Nat},
      aTy.shape.toList = [1, cA, hA, wA] → bTy.shape.toList = [1, cB, hB, wB] → hA > 1 →
      isValidMatmulTrPerm aTy.shape bTy.shape perm trA trB = true → perm = #[0, 1, 3, 2] := fun {aTy bTy _ _ _ _ hA _ _ _ _} ha hb hGt hV => by
    have h4a : aTy.shape.size = 4 := (Array.length_toList (xs := aTy.shape)).symm.trans (congrArg List.length ha)
    have h4b : bTy.shape.size = 4 := (Array.length_toList (xs := bTy.shape)).symm.trans (congrArg List.length hb)
    have hA2 : aTy.shape[2]! = hA := by rw [← Array.toArray_toList (xs := aTy.shape), ha]; rfl
    unfold isValidMatmulTrPerm at hV
    simp only [h4a, h4b, show (4 == 3 && 4 == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and, hA2, hGt, decide_true, Bool.true_or, beq_iff_eq] at hV
    exact hV
  have hMmElim : ∀ {trA trB : Bool} {scaleBits : UInt16} {a b y : TensorVal Rat} {outTy : TensorType},
      ratEvalMatmul trA trB scaleBits a b outTy = some y →
      ∃ qSc h m k n, f16ToRat? scaleBits = some qSc ∧ ratMatmul4DSpec? trA trB a.shape b.shape outTy.shape.toList = some (h, m, k, n) ∧ y = ratMatmulGrid trA trB qSc h m k n a b := by
    intro trA trB scaleBits a b y outTy hMm; dsimp only [ratEvalMatmul] at hMm
    generalize hSc : f16ToRat? scaleBits = oSc at hMm; rcases oSc with _ | qSc; · cases hMm
    dsimp only at hMm; generalize hSp : ratMatmul4DSpec? trA trB a.shape b.shape outTy.shape.toList = oSp at hMm
    rcases oSp with _ | ⟨h, m, k, n⟩; · cases hMm
    cases hMm; exact ⟨qSc, h, m, k, n, rfl, rfl, rfl⟩
  have hSpec4D : ∀ (trA trB : Bool) {h m k n : Nat}, h > 0 → m > 1 → k > 1 → n > 1 →
      ratMatmul4DSpec? trA trB (if trA then [1, h, k, m] else [1, h, m, k]) (if trB then [1, h, n, k] else [1, h, k, n]) [1, h, m, n] = some (h, m, k, n) := by
    intro trA trB h m k n hh hm hk hn
    cases trA <;> cases trB <;> simp only [ratMatmul4DSpec?, list4?, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hh, hm, hk, hn, decide_true, Bool.and_self]
  constructor
  · intro trB scaleBits perm aTy bTy outTy origA aT b y haTSh hbSh hValid hTr hMm
    rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq] at hTr hMm ⊢
    obtain ⟨qSc, h, m, k, n, hSc, hSp, rfl⟩ := hMmElim hMm
    obtain ⟨hsA, hsB, hsO, hhP, hmGt1, hkGt1, hnGt1⟩ := ratMatmul4DSpec?_elim hSp
    simp only [Bool.false_eq_true, ↓reduceIte] at hsA
    obtain rfl : perm = #[0, 1, 3, 2] := by cases trB <;> exact h4D_perm (haTSh.symm.trans hsA) (hbSh.symm.trans hsB) hmGt1 hValid
    have hOrigSh : origA.shape = [1, h, k, m] := evalTranspose_0132_orig_shape hTr hsA
    dsimp only [ratCoreAllEvalOp1, ratEvalMatmul]
    rw [hSc, show ratMatmul4DSpec? true trB origA.shape b.shape outTy.shape.toList = some (h, m, k, n) by rw [hOrigSh, hsB, hsO]; exact hSpec4D true trB hhP hmGt1 hkGt1 hnGt1]
    exact congrArg some (ratMatmulGrid_trA_0132 trB qSc h m k n hhP (Nat.lt_trans Nat.zero_lt_one hmGt1) (Nat.lt_trans Nat.zero_lt_one hkGt1) (Nat.lt_trans Nat.zero_lt_one hnGt1) origA aT b hOrigSh hTr).symm
  · intro trA scaleBits perm aTy bTy outTy a origB bT y haSh hbTSh hValid hTr hMm
    rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq] at hTr hMm ⊢
    obtain ⟨qSc, h, m, k, n, hSc, hSp, rfl⟩ := hMmElim hMm
    obtain ⟨hsA, hsB, hsO, hhP, hmGt1, hkGt1, hnGt1⟩ := ratMatmul4DSpec?_elim hSp
    simp only [Bool.false_eq_true, ↓reduceIte] at hsB
    obtain rfl : perm = #[0, 1, 3, 2] := by cases trA <;> first | exact h4D_perm (haSh.symm.trans hsA) (hbTSh.symm.trans hsB) hmGt1 hValid | exact h4D_perm (haSh.symm.trans hsA) (hbTSh.symm.trans hsB) hkGt1 hValid
    have hOrigSh : origB.shape = [1, h, n, k] := evalTranspose_0132_orig_shape hTr hsB
    dsimp only [ratCoreAllEvalOp1, ratEvalMatmul]
    rw [hSc, show ratMatmul4DSpec? trA true a.shape origB.shape outTy.shape.toList = some (h, m, k, n) by rw [hsA, hOrigSh, hsO]; exact hSpec4D trA true hhP hmGt1 hkGt1 hnGt1]
    exact congrArg some (ratMatmulGrid_trB_0132 trA qSc h m k n hhP (Nat.lt_trans Nat.zero_lt_one hmGt1) (Nat.lt_trans Nat.zero_lt_one hkGt1) (Nat.lt_trans Nat.zero_lt_one hnGt1) a origB bT hOrigSh hTr).symm

theorem ratCoreAll_matmulScaleLaw : MatmulScaleFusionLaw ratCoreAllSemantics := by
  have hConst1 : ∀ {cPay : ConstPayload} {vs : Array Float} {cTy : TensorType} {c : TensorVal Rat} {qSc : Rat},
      cPay.toFloat64? = some vs → vs.size = 1 → f64ToRat? vs[0]! = some qSc → ratEvalConst cPay cTy = some c →
      ∃ qs : Array Rat, shapeProd cTy.shape.toList = 1 ∧ qs.getD 0 0 = qSc ∧ c = { shape := cTy.shape.toList, data := fun i => qs.getD i.val 0 } := by
    intro cPay vs cTy c qSc hF64 hVs1 hSc hConst
    obtain ⟨_, fs', qs, hF64', hQ, hQSz, hcEq⟩ := ratEvalConst_elim hConst
    obtain rfl := some_eq_of_eq_some hF64 hF64'
    have h0Lt : 0 < vs.size := hVs1 ▸ Nat.zero_lt_one
    have h0 := f64ArrayToRat?_getD hQ h0Lt
    rw [show vs[0]'h0Lt = vs[0]! by rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h0Lt]; rfl, hSc] at h0
    exact ⟨qs, hQSz.symm.trans ((f64ArrayToRat?_size hQ).trans hVs1), (Option.some.inj h0).symm, hcEq⟩
  have hMulAlg : ∀ (qOld qSc qNew d : Rat), qNew = qOld * qSc → (qOld * d) * qSc = qNew * d := fun qOld qSc qNew d hEq => by
    rw [hEq, Rat.mul_comm (qOld * d) qSc, ← Rat.mul_assoc, Rat.mul_comm qSc qOld]
  have hDivAlg : ∀ (qOld qSc qNew d : Rat), qNew = qOld / qSc → (qOld * d) / qSc = qNew * d := fun qOld qSc qNew d hEq => by
    rw [hEq, Rat.div_def, Rat.div_def, Rat.mul_comm (qOld * d) qSc⁻¹, ← Rat.mul_assoc, Rat.mul_comm qSc⁻¹ qOld]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro trA trB oldBits scBits newBits qOld qSc qNew a b m y outTy hOld hSc hNew hEq hMm hUn
    rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq] at hMm hUn ⊢; dsimp only [ratCoreAllEvalOp1] at hMm hUn ⊢
    obtain ⟨_, hUn⟩ := option_ite_some_none hUn; rw [hSc] at hUn; cases hUn
    exact ratEvalMatmul_scale_eq trA trB oldBits newBits qOld qNew a b m outTy hOld hNew hMm (· * qSc) (hMulAlg _ _ _ · hEq)
  · intro trA trB oldBits scBits newBits qOld qSc qNew a b m y outTy hOld hSc hNew hScNe hEq hMm hUn
    rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq] at hMm hUn ⊢; dsimp only [ratCoreAllEvalOp1] at hMm hUn ⊢
    obtain ⟨_, hUn⟩ := option_ite_some_none hUn; rw [hSc] at hUn
    simp only [beq_eq_false_iff_ne.mpr hScNe, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hUn; subst hUn
    exact ratEvalMatmul_scale_eq trA trB oldBits newBits qOld qNew a b m outTy hOld hNew hMm (· / qSc) (hDivAlg _ _ _ · hEq)
  · intro trA trB oldBits newBits qOld qSc qNew cPay vs cTy outTy a b m c y _ hF64 hVs1 hOld hSc hNew hScNe hEq hConst hMm hDiv
    rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq] at hConst hMm hDiv ⊢; dsimp only [ratCoreAllEvalOp1] at hConst hMm hDiv ⊢
    obtain ⟨qs, hCProd1, hq0, rfl⟩ := hConst1 hF64 hVs1 hSc hConst
    obtain ⟨_, hDiv⟩ := option_ite_some_none hDiv
    simp only [show 0 < shapeProd cTy.shape.toList from hCProd1.symm ▸ Nat.zero_lt_one, ↓reduceDIte, hq0, beq_eq_false_iff_ne.mpr hScNe, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hDiv
    subst hDiv; exact ratEvalMatmul_scale_eq trA trB oldBits newBits qOld qNew a b m outTy hOld hNew hMm (· / qSc) (hDivAlg _ _ _ · hEq)
  · intro trA trB oldBits newBits qOld qSc qNew cPay vs cTy outTy a b m c y _ hF64 hVs1 hOld hSc hNew hEq hConst hMm hMul
    rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq] at hConst hMm ⊢; dsimp only [ratCoreAllEvalOp1] at hConst hMm ⊢
    obtain ⟨qs, hCProd1, hq0, rfl⟩ := hConst1 hF64 hVs1 hSc hConst
    have hMSh : m.shape = outTy.shape.toList := ratEvalMatmul_shape trA trB oldBits a b m outTy hMm
    have hYEq : y = ratMapTensorF (· * qSc) m := by
      rcases hMul with hMul | hMul <;> (rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq] at hMul; dsimp only [ratCoreAllEvalOp1] at hMul)
      · by_cases hEqSh : m.shape = cTy.shape.toList
        · simp only [hEqSh, ↓reduceDIte] at hMul; obtain ⟨_, hMul⟩ := option_ite_some_none hMul; cases hMul
          exact tensorVal_eq_of_data rfl fun ⟨iv, ilt⟩ => by simp only [ratMapTensorF, Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq ilt (by rw [hEqSh, hCProd1])), hq0]
        · simp only [hEqSh, ↓reduceDIte] at hMul
          simp only [hMSh, hCProd1, beq_self_eq_true, Bool.and_self, ↓reduceIte, Nat.zero_lt_one, ↓reduceDIte, Option.some.injEq] at hMul
          exact hMul.symm.trans (tensorVal_eq_of_data rfl fun ⟨_, _⟩ => by dsimp only [ratMapTensorF]; rw [hq0])
      · by_cases hEqSh : cTy.shape.toList = m.shape
        · simp only [hEqSh, ↓reduceDIte] at hMul; obtain ⟨_, hMul⟩ := option_ite_some_none hMul; cases hMul
          exact tensorVal_eq_of_data hEqSh fun ⟨iv, ilt⟩ => by
            obtain rfl : iv = 0 := Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq ilt hCProd1); dsimp only [ratMapTensorF]; rw [hq0]; exact Rat.mul_comm qSc _
        · simp only [hEqSh, ↓reduceDIte] at hMul
          simp only [beq_eq_false_iff_ne.mpr (fun h => hEqSh (h.trans hMSh.symm)), Bool.false_and, Bool.false_eq_true, ↓reduceIte, hMSh, hCProd1, beq_self_eq_true, Bool.and_self, Nat.zero_lt_one, ↓reduceDIte, Option.some.injEq] at hMul
          exact hMul.symm.trans (tensorVal_eq_of_data rfl fun ⟨_, _⟩ => by dsimp only [ratMapTensorF]; rw [hq0]; exact Rat.mul_comm qSc _)
    rw [hYEq]; exact ratEvalMatmul_scale_eq trA trB oldBits newBits qOld qNew a b m outTy hOld hNew hMm (· * qSc) (hMulAlg _ _ _ · hEq)

theorem ratEvalConv_nonDegen {Op : Type} (sem : OpSemantics Op Rat)
    (mkConv : Nat → Nat → Nat → Nat → Array Nat → Nat → Bool → ConvActivation → Op)
    (hEval : ∀ kh kw sh sw pads groups x w b ty,
      sem.evalOp (mkConv kh kw sh sw pads groups true .none) [x, w, b] [ty] = (ratEvalConv .none x w (some b) ty).map (fun r => [r])) :
    ∃ (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (x1 x2 w1 w2 b1 b2 yx1 yx2 yw1 yw2 yb1 yb2 : TensorVal Rat) (ty : TensorType),
      sem.evalOp (mkConv kh kw sh sw pads groups true .none) [x1, w1, b1] [ty] = some [yx1] ∧
      sem.evalOp (mkConv kh kw sh sw pads groups true .none) [x2, w1, b1] [ty] = some [yx2] ∧ yx1 ≠ yx2 ∧
      sem.evalOp (mkConv kh kw sh sw pads groups true .none) [x1, w1, b1] [ty] = some [yw1] ∧
      sem.evalOp (mkConv kh kw sh sw pads groups true .none) [x1, w2, b1] [ty] = some [yw2] ∧ yw1 ≠ yw2 ∧
      sem.evalOp (mkConv kh kw sh sw pads groups true .none) [x1, w1, b1] [ty] = some [yb1] ∧
      sem.evalOp (mkConv kh kw sh sw pads groups true .none) [x1, w1, b2] [ty] = some [yb2] ∧ yb1 ≠ yb2 := by
  refine ⟨1, 1, 1, 1, #[0, 0, 0, 0], 1,
    ratConstTensorF [1, 1, 1, 1] 1, ratConstTensorF [1, 1, 1, 1] 2, ratConstTensorF [1, 1, 1, 1] 1, ratConstTensorF [1, 1, 1, 1] 3,
    ratConstTensorF [1] 0, ratConstTensorF [1] 5,
    ratConstTensorF [1, 1, 1, 1] (1 * 1 + 0), ratConstTensorF [1, 1, 1, 1] (2 * 1 + 0),
    ratConstTensorF [1, 1, 1, 1] (1 * 1 + 0), ratConstTensorF [1, 1, 1, 1] (1 * 3 + 0),
    ratConstTensorF [1, 1, 1, 1] (1 * 1 + 0), ratConstTensorF [1, 1, 1, 1] (1 * 1 + 5), { shape := #[1, 1, 1, 1], dtype := .fp16 },
    ?_, ?_, ratConstTensorF_ne Nat.zero_lt_one (by rw [Rat.add_zero, Rat.add_zero, Rat.mul_one, Rat.mul_one]; exact rat_ne_of_num rfl),
    ?_, ?_, ratConstTensorF_ne Nat.zero_lt_one (by rw [Rat.add_zero, Rat.add_zero, Rat.one_mul, Rat.one_mul]; exact rat_ne_of_num rfl),
    ?_, ?_, ratConstTensorF_ne Nat.zero_lt_one (by rw [Rat.mul_one, Rat.add_zero, Rat.add_def]; exact rat_ne_of_num rfl)⟩ <;>
    (rw [hEval, ratOptMap_singleton_eq]; exact ratEvalConv_unit _ _ (some _))

theorem ratEvalConv_act_step {convAct : ConvActivation} {x w c y : TensorVal Rat} {b? : Option (TensorVal Rat)} {convTy : TensorType}
    (hC : ratEvalConv .none x w b? convTy = some c)
    (hAct : (if c.shape == convTy.shape.toList then some (ratMapTensorF (ratActFnF convAct) c) else none) = some y) :
    ratEvalConv convAct x w b? convTy = some y := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := ratEvalConv_elim hC
  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hAct; exact ratEvalConv_act_fuse hC hAct.symm

theorem coreFusionAllLawsInhabited : CoreFusionAllLawsInhabited := by
  let ty1 : TensorType := { shape := #[1, 1, 1, 1], dtype := .fp16 }
  let ty1f32 : TensorType := { shape := #[1], dtype := .f32 }
  let ty4 : TensorType := { shape := #[1, 1, 2, 2], dtype := .fp16 }
  let x1 := ratConstTensorF [1, 1, 1, 1] 1; let w1 := ratConstTensorF [1, 1, 1, 1] 1
  have hConv1 : ratCoreAllSemantics.evalOp (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none) [x1, w1] [ty1] = some [x1] :=
    mkSingleOutSemantics_evalOp_eq.mpr (by have h := ratEvalConv_unit 1 1 none; dsimp only [Option.map_none, Option.getD_none] at h; rwa [Rat.mul_one, Rat.add_zero] at h)
  refine ⟨ratCoreAllSemantics, ?_, ?_, ratCoreAll_convAddBiasLaw, ratCoreAll_matmulTransposeLaw,
    ratCoreAll_matmulScaleLaw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ratEvalConv_nonDegen ratCoreAllSemantics CoreOp.conv fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
  · intro x s y sigTy outTy _ hsig hmul
    rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq] at hsig ⊢; dsimp only [ratCoreAllEvalOp1] at hsig ⊢
    obtain ⟨_, hsig⟩ := option_ite_some_none hsig; cases hsig
    rcases hmul with hmul | hmul <;>
      (rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq] at hmul; dsimp only [ratCoreAllEvalOp1] at hmul
       simp only [show (ratMapTensorF (ratNeActFnF (.lut .sigmoid)) x).shape = x.shape from rfl, ↓reduceDIte] at hmul
       obtain ⟨hEqTy, hmul⟩ := option_ite_some_none hmul; cases hmul; simp only [hEqTy, ↓reduceIte, Option.some.injEq])
    · rfl
    · exact tensorVal_eq_of_data rfl fun i => Rat.mul_comm (x.data i) (ratSigF (x.data i))
  · intro kh kw sh sw pads groups hasBias neAct convAct convIns c y convTy outTy hAct hTyEq hConv hLut
    subst hTyEq; rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq] at hConv hLut ⊢
    have hfn : ratNeActFnF neAct = ratActFnF convAct := by cases neAct with | copy => cases hAct | relu => cases hAct; rfl | lut _ => cases hAct; rfl
    have hL' : (if c.shape == convTy.shape.toList then some (ratMapTensorF (ratActFnF convAct) c) else none) = some y := by dsimp only [ratCoreAllEvalOp1] at hLut; rwa [hfn] at hLut
    cases hasBias with
    | false => rcases convIns with _ | ⟨x, _ | ⟨w, _ | _⟩⟩ <;> first | exact ratEvalConv_act_step hConv hL' | cases hConv
    | true => rcases convIns with _ | ⟨x, _ | ⟨w, _ | ⟨b, _ | _⟩⟩⟩ <;> first | exact ratEvalConv_act_step hConv hL' | cases hConv
  · let s := ratMapTensorF (ratNeActFnF (.lut .sigmoid)) x1
    exact ⟨x1, s, { shape := [1, 1, 1, 1], data := fun i => x1.data i * s.data i }, ty1, rfl, rfl⟩
  · exact ⟨1, 1, 1, 1, #[0, 0, 0, 0], 1, false, [x1, w1], x1, ratMapTensorF (ratNeActFnF .relu) x1, ty1, hConv1, rfl⟩
  · refine ⟨1, 1, 1, 1, #[0, 0, 0, 0], 1, .f32 #[1.0], ty1, ty1, x1, w1, x1, x1, ratConstTensorF [1, 1, 1, 1] 2,
      rfl, rfl, mkSingleOutSemantics_evalOp_eq.mpr (ratEvalConst_singleton 1.0 1 ty1 rfl (by rw [TensorType.hasPositiveDims, ← Array.all_toList]; rfl) rfl), hConv1, ?_⟩
    rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq]; dsimp only [ratCoreAllEvalOp1]
    simp only [x1, ty1, ratConstTensorF, beq_self_eq_true, show isChannelBiasShapeCore #[1, 1, 1, 1] #[1, 1, 1, 1] = true from rfl, Bool.and_self, ↓reduceIte, Option.some.injEq]
    exact tensorVal_eq_of_data rfl fun i => by
      simp only [ratBiasVal, ratChannelIdx, Nat.lt_one_iff.mp i.isLt, shapeProd, Nat.mul_one, Nat.zero_div, Nat.zero_mod, Nat.zero_lt_one, ↓reduceDIte]; rw [Rat.add_def]; rfl
  · let a4 := ratConstTensorF [1, 1, 2, 2] 1
    obtain ⟨a4T, hTrA4⟩ := evalTranspose_0132_exists_4D Nat.zero_lt_one Nat.zero_lt_two Nat.zero_lt_two a4 rfl
    have hShT : a4T.shape = [1, 1, 2, 2] := (evalTranspose_0132_data_poly Nat.zero_lt_one Nat.zero_lt_two Nat.zero_lt_two rfl hTrA4).1
    exact ⟨0x3c00, #[0, 1, 3, 2], ty4, ty4, ty4, a4, a4T, a4, ratMatmulGrid false false 1 1 2 2 2 a4T a4, hShT, rfl, rfl, mkSingleOutSemantics_evalOp_eq.mpr hTrA4,
      by rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq]; dsimp only [ratCoreAllEvalOp1, ratEvalMatmul]; rw [show f16ToRat? 0x3c00 = some 1 from rfl, hShT]; rfl⟩
  · let a4 := ratConstTensorF [1, 1, 2, 2] 1; let m := ratMatmulGrid false false 1 1 2 2 2 a4 a4
    have hSc1 : f16ToRat? 0x3c00 = some 1 := rfl; have hScHalf : f16ToRat? 0x3800 = some (mkRat 1 2) := rfl
    exact ⟨0x3c00, 0x3800, 0x3800, 1, mkRat 1 2, mkRat 1 2, a4, a4, m, ratMapTensorF (· * mkRat 1 2) m, ty4, hSc1, hScHalf, hScHalf, (Rat.one_mul _).symm,
      by rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq]; dsimp only [ratCoreAllEvalOp1, ratEvalMatmul]; rw [hSc1]; rfl,
      by rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq]; dsimp only [ratCoreAllEvalOp1]; rw [hScHalf]; rfl⟩
  · have hP : ty1f32.hasPositiveDims = true := by rw [TensorType.hasPositiveDims, ← Array.all_toList]; rfl
    exact ⟨ratConstTensorF [1] 1, ratConstTensorF [1] 2, ty1f32, mkSingleOutSemantics_evalOp_eq.mpr (ratEvalConst_singleton 1.0 1 ty1f32 rfl hP rfl),
      mkSingleOutSemantics_evalOp_eq.mpr (ratEvalConst_singleton 2.0 2 ty1f32 rfl hP rfl), ratConstTensorF_ne Nat.zero_lt_one (rat_ne_of_num rfl)⟩
  · have h2 : f16ToRat? 0x4000 = some 2 := rfl
    exact ⟨x1, ratMapTensorF (· * (2 : Rat)) x1, ratMapTensorF (· / (2 : Rat)) x1, ty1,
      by rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq]; dsimp only [ratCoreAllEvalOp1]; rw [h2]; rfl,
      by rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq]; dsimp only [ratCoreAllEvalOp1]; rw [h2]; rfl,
      fun heq => by have h0 := ratTensor_data0_eq heq Nat.zero_lt_one Nat.zero_lt_one; change (1 : Rat) * 2 = 1 at h0; rw [Rat.one_mul] at h0; exact rat_ne_of_num rfl h0,
      fun heq => by
        have h0 := ratTensor_data0_eq heq Nat.zero_lt_one Nat.zero_lt_one; change (1 : Rat) / 2 = 1 at h0
        have hmul := congrArg (· * (2 : Rat)) h0
        rw [Rat.div_def, Rat.one_mul, Rat.mul_comm (2 : Rat)⁻¹, Rat.mul_inv_cancel _ (rat_ne_of_num rfl), Rat.one_mul] at hmul; exact rat_ne_of_num rfl hmul⟩
  · let xNS : TensorVal Rat := { shape := [1, 1, 2, 2], data := fun i => (i.val : Rat) }
    obtain ⟨yNS, hTrNS⟩ := evalTranspose_0132_exists_4D Nat.zero_lt_one Nat.zero_lt_two Nat.zero_lt_two xNS rfl
    obtain ⟨hyNSSh, hyNSData⟩ := evalTranspose_0132_data_poly Nat.zero_lt_one Nat.zero_lt_two Nat.zero_lt_two rfl hTrNS
    refine ⟨xNS, yNS, rfl, mkSingleOutSemantics_evalOp_eq.mpr hTrNS, fun heq => ?_⟩
    have h1 := congrArg (fun t : TensorVal Rat => if h : 1 < shapeProd t.shape then t.data ⟨1, h⟩ else 0) heq
    have hlt4 : 1 < 4 := Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))
    have hltY : 1 < shapeProd yNS.shape := hyNSSh.symm ▸ hlt4
    simp only [hltY, show 1 < shapeProd xNS.shape from hlt4, ↓reduceDIte] at h1
    rw [show yNS.data ⟨1, hltY⟩ = (2 : Rat) from hyNSData ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.lt_succ_self 1⟩] at h1; exact rat_ne_of_num rfl h1
  · let matA : TensorVal Rat := { shape := [1, 1, 2, 2], data := fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 3 | _ => 4 }
    let matB : TensorVal Rat := { shape := [1, 1, 2, 2], data := fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 1 }
    have h1 : f16ToRat? 0x3c00 = some 1 := rfl; have h2 : f16ToRat? 0x4000 = some 2 := rfl
    have h04 : 0 < 4 := Nat.zero_lt_succ 3; have h14 : 1 < 4 := Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)); have h24 : 2 < 4 := Nat.lt_succ_of_lt (Nat.lt_succ_self 2)
    have hSum2 : ∀ f : Fin 2 → Rat, ratSum 2 f = f ⟨0, Nat.zero_lt_two⟩ + f ⟨1, Nat.lt_succ_self 1⟩ := fun f => by
      simp only [ratSum, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Rat.zero_add]; rfl
    have hGrid0 : ∀ (trA trB : Bool) (q : Rat), (ratMatmulGrid trA trB q 1 2 2 2 matA matB).data ⟨0, h04⟩ =
        q * (1 * 1 + (if trA then (3 : Rat) else 2) * (if trB then (0 : Rat) else 2)) := fun trA trB q => by
      dsimp only [ratMatmulGrid]; rw [hSum2]
      cases trA <;> cases trB <;> (simp only [Bool.false_eq_true, ↓reduceIte, show (0 : Nat) / (2 * 2) = 0 from rfl, show (0 : Nat) % (2 * 2) = 0 from rfl,
        Nat.zero_mul, Nat.zero_add, Nat.one_mul, show shapeProd matA.shape = 4 from rfl, show shapeProd matB.shape = 4 from rfl, h04, h14, h24, ↓reduceDIte]; rfl)
    have hEvalMm : ∀ (trA trB : Bool) (bits : UInt16) (q : Rat), f16ToRat? bits = some q →
        ratCoreAllSemantics.evalOp (.matmul trA trB bits) [matA, matB] [ty4] = some [ratMatmulGrid trA trB q 1 2 2 2 matA matB] := fun trA trB _ _ hq => by
      rw [ratCoreAllSemantics, mkSingleOutSemantics_evalOp_eq]; dsimp only [ratCoreAllEvalOp1, ratEvalMatmul]; rw [hq]; cases trA <;> cases trB <;> rfl
    have hNe0 : ∀ {t1 t2 : TensorVal Rat} {q1 q2 : Rat} {h1 : 0 < shapeProd t1.shape} {h2 : 0 < shapeProd t2.shape},
        t1.data ⟨0, h1⟩ = q1 → t2.data ⟨0, h2⟩ = q2 → q1 ≠ q2 → t1 ≠ t2 := fun {t1 t2 _ _ h1 h2} hd1 hd2 hne heq => hne (hd1.symm.trans ((ratTensor_data0_eq heq h1 h2).trans hd2))
    have hFF0 : (ratMatmulGrid false false 1 1 2 2 2 matA matB).data ⟨0, h04⟩ = 5 := by rw [hGrid0]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [Rat.one_mul, Rat.mul_one, Rat.mul_def, Rat.add_def]; rfl
    have hTF0 : (ratMatmulGrid true false 1 1 2 2 2 matA matB).data ⟨0, h04⟩ = 7 := by rw [hGrid0]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [Rat.one_mul, Rat.mul_one, Rat.mul_def, Rat.add_def]; rfl
    have hFT0 : (ratMatmulGrid false true 1 1 2 2 2 matA matB).data ⟨0, h04⟩ = 1 := by rw [hGrid0]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [Rat.one_mul, Rat.mul_one, Rat.mul_zero, Rat.add_zero]
    have hSc0 : (ratMatmulGrid false false 2 1 2 2 2 matA matB).data ⟨0, h04⟩ = 10 := by rw [hGrid0]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [Rat.mul_one, Rat.mul_def, Rat.add_def, Rat.mul_def]; rfl
    exact ⟨matA, matB, _, _, _, _, ty4, hEvalMm false false 0x3c00 1 h1, hEvalMm true false 0x3c00 1 h1, hEvalMm false true 0x3c00 1 h1, hEvalMm false false 0x4000 2 h2,
      hNe0 hFF0 hTF0 (rat_ne_of_num rfl), hNe0 hFF0 hFT0 (rat_ne_of_num rfl), hNe0 hTF0 hFT0 (rat_ne_of_num rfl), hNe0 hFF0 hSc0 (rat_ne_of_num rfl)⟩

def ratBnValidVar (cout : Nat) (qEps : Rat) (var : TensorVal Rat) : Bool :=
  (List.range cout).all fun oc =>
    let qVar := if hv : oc < shapeProd var.shape then var.data ⟨oc, hv⟩ else 0
    match ratSqrt? (qVar + qEps) with
    | some r => decide (0 < r)
    | none => false

def ratEvalBatchNorm (eps : Float) (c sc bnB mean var : TensorVal Rat) (outTy : TensorType) :
    Option (TensorVal Rat) :=
  if !(c.shape == outTy.shape.toList && c.shape.length == 4) then none
  else
    let cout := c.shape[1]!
    if !(cout > 0 && shapeProd sc.shape == cout && shapeProd bnB.shape == cout &&
         shapeProd mean.shape == cout && shapeProd var.shape == cout) then none
    else match f64ToRat? eps with
      | none => none
      | some qEps =>
        if !ratBnValidVar cout qEps var then none
        else
          some {
            shape := c.shape
            data := fun i =>
              let oc := ratChannelIdx c.shape i.val
              let qSc := if hs : oc < shapeProd sc.shape then sc.data ⟨oc, hs⟩ else 0
              let qB := if hb : oc < shapeProd bnB.shape then bnB.data ⟨oc, hb⟩ else 0
              let qM := if hm : oc < shapeProd mean.shape then mean.data ⟨oc, hm⟩ else 0
              let qV := if hv : oc < shapeProd var.shape then var.data ⟨oc, hv⟩ else 0
              let qInv := match ratSqrt? (qV + qEps) with | some r => 1 / r | none => 0
              (c.data i - qM) * (qSc * qInv) + qB
          }

def ratHighEvalOp1 (op : HighOp) (ins : List (TensorVal Rat)) (outTy : TensorType) :
    Option (TensorVal Rat) :=
  match op with
  | .core (.const p) => match ins with | [] => ratEvalConst p outTy | _ => none
  | .core (.conv _ _ _ _ _ _ false act) => match ins with | [x, w] => ratEvalConv act x w none outTy | _ => none
  | .core (.conv _ _ _ _ _ _ true act) => match ins with | [x, w, b] => ratEvalConv act x w (some b) outTy | _ => none
  | .gelu .exact => match ins with
    | [c] => if c.shape == outTy.shape.toList then some (ratMapTensorF (ratActFnF (.lut .gelu)) c) else none
    | _ => none
  | .batchNorm eps => match ins with | [c, sc, bnB, mean, var] => ratEvalBatchNorm eps c sc bnB mean var outTy | _ => none
  | _ => none

def ratHighSemantics : OpSemantics HighOp Rat :=
  mkSingleOutSemantics ratHighEvalOp1

theorem rat_sub_mul_f (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul]

theorem rat_bn_algebra (lin qBOrig qMean qFac qBnB : Rat) :
    (lin + qBOrig - qMean) * qFac + qBnB =
    lin * qFac + (qBOrig * qFac + (qBnB - qMean * qFac)) := by
  rw [rat_sub_mul_f, Rat.add_mul, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_assoc]
  congr 1; congr 1; exact Rat.add_comm _ _

theorem ratEvalBatchNorm_unit :
    ratEvalBatchNorm 0.0 (ratConstTensorF [1, 1, 1, 1] 1) (ratConstTensorF [1] 2)
      (ratConstTensorF [1] 3) (ratConstTensorF [1] 1) (ratConstTensorF [1] 4)
      { shape := #[1, 1, 1, 1], dtype := .fp16 } =
    some (ratConstTensorF [1, 1, 1, 1] 3) := by
  let vVal := ratConstTensorF [1] 4
  change ratEvalBatchNorm 0.0 (ratConstTensorF [1, 1, 1, 1] 1) (ratConstTensorF [1] 2)
    (ratConstTensorF [1] 3) (ratConstTensorF [1] 1) vVal { shape := #[1, 1, 1, 1], dtype := .fp16 } = _
  unfold ratEvalBatchNorm
  have h0 : f64ToRat? (0.0 : Float) = some 0 := rfl
  have hSq4 : ratSqrt? (4 : Rat) = some 2 :=
    (show (2 : Rat) * 2 = 4 by rw [Rat.mul_def]; rfl) ▸
      ratSqrt?_sq_of_pos 2 (by rw [Rat.lt_iff]; exact Int.ofNat_lt.mpr Nat.zero_lt_two)
  have hval : ratBnValidVar 1 0 vVal = true := by
    unfold ratBnValidVar
    simp only [List.range_succ, List.range_zero, List.nil_append, List.all_cons, List.all_nil, Bool.and_true,
      vVal, ratConstTensorF, shapeProd, Nat.mul_one, Nat.zero_lt_one, ↓reduceDIte, Rat.add_zero, hSq4,
      decide_eq_true_eq]
    rw [Rat.lt_iff]; exact Int.ofNat_lt.mpr Nat.zero_lt_two
  have hvSh : vVal.shape = [1] := rfl
  simp only [h0, hvSh, hval, ratConstTensorF, shapeProd, Nat.mul_one, beq_self_eq_true, Bool.and_self,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
    List.getElem!_cons_succ, List.getElem!_cons_zero, show decide ((1 : Nat) > 0) = true from rfl,
    Option.some.injEq]
  refine tensorVal_eq_of_data rfl fun i => ?_
  have hi0 : i.val = 0 := Nat.lt_one_iff.mp i.isLt
  simp only [vVal, ratConstTensorF, ratChannelIdx, hi0, Nat.mul_one, Nat.div_one, Nat.zero_mod,
    Nat.zero_lt_one, ↓reduceDIte, Rat.sub_self, Rat.zero_mul, Rat.zero_add]

theorem rat_inv_sq_sqrt {inv v : Rat} (hPos : 0 < inv) (hSq : inv * inv * v = 1) :
    ratSqrt? v = some inv⁻¹ ∧ 1 / inv⁻¹ = inv := by
  have hNe : inv ≠ 0 := Rat.ne_of_gt hPos
  have hrSq : inv⁻¹ * inv⁻¹ = v := by
    have h2 : inv⁻¹ * inv⁻¹ * (inv * inv) = 1 := by
      calc inv⁻¹ * inv⁻¹ * (inv * inv)
          = (inv⁻¹ * inv) * (inv⁻¹ * inv) := by
            rw [Rat.mul_assoc, ← Rat.mul_assoc inv⁻¹ inv, Rat.mul_comm inv⁻¹ inv,
              Rat.mul_assoc inv, ← Rat.mul_assoc, Rat.mul_comm inv⁻¹ inv]
        _ = 1 * 1 := by rw [Rat.mul_comm inv⁻¹, Rat.mul_inv_cancel _ hNe]
        _ = 1 := Rat.mul_one 1
    calc inv⁻¹ * inv⁻¹ = (inv⁻¹ * inv⁻¹) * 1 := (Rat.mul_one _).symm
      _ = (inv⁻¹ * inv⁻¹) * ((inv * inv) * v) := by rw [hSq]
      _ = (inv⁻¹ * inv⁻¹ * (inv * inv)) * v := (Rat.mul_assoc _ _ _).symm
      _ = v := by rw [h2, Rat.one_mul]
  exact ⟨hrSq ▸ ratSqrt?_sq_of_pos inv⁻¹ (Rat.inv_pos.mpr hPos), by rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_inv _⟩

theorem ratEvalBatchNorm_elim {eps : Float} {c sc bnB mean var y : TensorVal Rat} {outTy : TensorType}
    {qEps : Rat} (hEps : f64ToRat? eps = some qEps)
    (h : ratEvalBatchNorm eps c sc bnB mean var outTy = some y) :
    y = {
      shape := c.shape
      data := fun i =>
        let oc := ratChannelIdx c.shape i.val
        let qSc := if hs : oc < shapeProd sc.shape then sc.data ⟨oc, hs⟩ else 0
        let qB := if hb : oc < shapeProd bnB.shape then bnB.data ⟨oc, hb⟩ else 0
        let qM := if hm : oc < shapeProd mean.shape then mean.data ⟨oc, hm⟩ else 0
        let qV := if hv : oc < shapeProd var.shape then var.data ⟨oc, hv⟩ else 0
        let qInv := match ratSqrt? (qV + qEps) with | some r => 1 / r | none => 0
        (c.data i - qM) * (qSc * qInv) + qB
    } := by
  unfold ratEvalBatchNorm at h
  obtain ⟨_, h⟩ := option_ite_none_some h
  obtain ⟨_, h⟩ := option_ite_none_some h
  rw [hEps] at h; dsimp only at h
  obtain ⟨_, h⟩ := option_ite_none_some h
  exact (Option.some.inj h).symm

theorem ratEvalConv_bn_fold {x : TensorVal Rat} {outTy scaleTy bnBTy meanTy varTy : TensorType}
    {wSh : List Nat} {cout d1 d2 d3 perOut : Nat} {qEps : Rat} {b? : Option (TensorVal Rat)}
    {wOrig bOrig scale bnB mean var invStd factor bnShift wNew bNew : Array Rat}
    (hWSh : wSh = [cout, d1, d2, d3]) (hOutPos : outTy.hasPositiveDims = true) (hOut4 : outTy.shape.size = 4)
    (hxPos : 0 < shapeProd x.shape) (hCoutOut : outTy.shape[1]! = cout) (hPerPos : d1 * (d2 * d3) > 0)
    (hPerEq : d1 * (d2 * d3) = perOut) (hScEq : scale.size = shapeProd scaleTy.shape.toList)
    (hBEq : bnB.size = shapeProd bnBTy.shape.toList) (hMEq : mean.size = shapeProd meanTy.shape.toList)
    (hVEq : var.size = shapeProd varTy.shape.toList)
    (hBiasEq : ∀ oc, oc < cout → ratBiasVal b? oc = bOrig.getD oc 0)
    (hAff : ExactBnAffineRat cout perOut qEps wOrig bOrig scale bnB mean var invStd factor bnShift wNew bNew) :
    ratEvalConv .none x { shape := wSh, data := fun i => wNew.getD i.val 0 }
      (some { shape := [cout], data := fun i => bNew.getD i.val 0 }) outTy =
    some {
      shape := outTy.shape.toList
      data := fun i =>
        let oc := ratChannelIdx outTy.shape.toList i.val
        let qSc := if _ : oc < shapeProd scaleTy.shape.toList then scale.getD oc 0 else 0
        let qB := if _ : oc < shapeProd bnBTy.shape.toList then bnB.getD oc 0 else 0
        let qM := if _ : oc < shapeProd meanTy.shape.toList then mean.getD oc 0 else 0
        let qV := if _ : oc < shapeProd varTy.shape.toList then var.getD oc 0 else 0
        let qInv := match ratSqrt? (qV + qEps) with | some r => 1 / r | none => 0
        let lin := ratSum (d1 * (d2 * d3)) fun k =>
          x.data ⟨(i.val + k.val) % shapeProd x.shape, Nat.mod_lt _ hxPos⟩ *
          if _ : oc * (d1 * (d2 * d3)) + k.val < shapeProd wSh then
            wOrig.getD (oc * (d1 * (d2 * d3)) + k.val) 0 else 0
        (lin + ratBiasVal b? oc - qM) * (qSc * qInv) + qB
    } := by
  subst hWSh
  obtain ⟨hCoutPos, _, _, _, hScSz, hBnBSz, hMeanSz, hVarSz, _, _, _, _, _, hChanEqs⟩ := hAff
  have hC1Eq : outTy.shape.toList[1]! = cout := (array_toList_getElem!_one outTy.shape hOut4).trans hCoutOut
  unfold ratEvalConv ratBiasOk
  simp only [hOutPos, hOut4, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hxPos, ↓reduceDIte, list4?, hCoutOut, hCoutPos, hPerPos, decide_true, shapeProd_1d_eq, Option.some.injEq]
  refine tensorVal_eq_of_data rfl fun i => ?_
  let oc := ratChannelIdx outTy.shape.toList i.val
  have hocLt : oc < cout := by
    have hlt := ratChannelIdx_lt ((Array.length_toList (xs := outTy.shape)).trans hOut4) (hC1Eq ▸ hCoutPos) i.val
    rwa [hC1Eq] at hlt
  obtain ⟨hInvPos, hInvSq, hFacEq, hShEq, hBNewEq, hWNewEq⟩ := hChanEqs oc hocLt
  obtain ⟨hSqrt, hOneDivR⟩ := rat_inv_sq_sqrt hInvPos hInvSq
  simp only [ratActFnF, id, show ratChannelIdx outTy.shape.toList i.val = oc from rfl,
    Nat.lt_of_lt_of_eq hocLt (hScSz.symm.trans hScEq), Nat.lt_of_lt_of_eq hocLt (hBnBSz.symm.trans hBEq),
    Nat.lt_of_lt_of_eq hocLt (hMeanSz.symm.trans hMEq), Nat.lt_of_lt_of_eq hocLt (hVarSz.symm.trans hVEq),
    ↓reduceDIte, hSqrt, hOneDivR]
  rw [show ratBiasVal (some { shape := [cout], data := fun i => bNew.getD i.val 0 }) oc = bNew.getD oc 0 by
    simp only [ratBiasVal, shapeProd_1d_eq, hocLt, ↓reduceDIte], hBiasEq oc hocLt, ← hFacEq, hBNewEq, hShEq]
  have hSumEq :
      (ratSum (d1 * (d2 * d3)) fun k =>
        x.data ⟨(i.val + k.val) % shapeProd x.shape, Nat.mod_lt _ hxPos⟩ *
        if _ : oc * (d1 * (d2 * d3)) + k.val < shapeProd [cout, d1, d2, d3] then
          wNew.getD (oc * (d1 * (d2 * d3)) + k.val) 0 else 0) =
      (ratSum (d1 * (d2 * d3)) fun k =>
        x.data ⟨(i.val + k.val) % shapeProd x.shape, Nat.mod_lt _ hxPos⟩ *
        if _ : oc * (d1 * (d2 * d3)) + k.val < shapeProd [cout, d1, d2, d3] then
          wOrig.getD (oc * (d1 * (d2 * d3)) + k.val) 0 else 0) * factor.getD oc 0 := by
    rw [← ratSum_mul_right]; apply ratSum_congr; intro k
    have hltW : oc * (d1 * (d2 * d3)) + k.val < shapeProd [cout, d1, d2, d3] := by
      simp only [shapeProd, Nat.mul_one]; exact mul_add_lt_mul hocLt k.isLt
    simp only [hltW, ↓reduceDIte]
    have hwk := hWNewEq k.val (hPerEq ▸ k.isLt); rw [← hPerEq] at hwk; rw [hwk, ← Rat.mul_assoc]
  rw [hSumEq]; exact (rat_bn_algebra _ _ _ _ _).symm

theorem ratHigh_convBatchNormLaw : ConvBatchNormFusionLaw ratHighSemantics := by
  intro kh kw sh sw pads groups hasBias eps
    wPay scalePay bnBPay meanPay varPay wTy scaleTy bnBTy meanTy varTy outTy
    wF64Orig convBiasOrig scaleF64 bVecF64 meanF64 varF64 wF64New bF64New
    qEps wOrig bOrig scale bnB mean var invStd factor bnShift wNew bNew
    x wVal scaleVal bnBVal meanVal varVal c y convIns
    hWShape4 cout perOut hEps hWF64 hWOrigR hBOrigR hWConst hIns
    hScF64 hBF64 hMF64 hVF64 hScR hBR hMR hVR hWNewR hBNewR hAff
    hScConst hBConst hMConst hVConst hConv hBn
  rw [ratHighSemantics, mkSingleOutSemantics_evalOp_eq] at hWConst hScConst hBConst hMConst hVConst hConv hBn
  have hAff' := hAff
  obtain ⟨hCoutPos, _, hWOrigSz, hBOrigSz, _, _, _, _, _, _, _, hWNewSz, hBNewSz, _⟩ := hAff'
  obtain ⟨hWPos, hWProd, hwValEq⟩ := ratEvalConst_elim_known hWF64 hWOrigR hWConst
  obtain ⟨_, hScProd, hscValEq⟩ := ratEvalConst_elim_known hScF64 hScR hScConst
  obtain ⟨_, hBProd, hbValEq⟩ := ratEvalConst_elim_known hBF64 hBR hBConst
  obtain ⟨_, hMProd, hmValEq⟩ := ratEvalConst_elim_known hMF64 hMR hMConst
  obtain ⟨_, hVProd, hvValEq⟩ := ratEvalConst_elim_known hVF64 hVR hVConst
  have hWLen4 : wTy.shape.toList.length = 4 := (Array.length_toList (xs := wTy.shape)).trans hWShape4
  rcases hsW : wTy.shape.toList with _ | ⟨cW, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | _⟩⟩⟩⟩ <;>
    try (rw [hsW] at hWLen4; cases hWLen4)
  have hcWEq : cW = cout := by dsimp only [cout]; rw [← Array.toArray_toList (xs := wTy.shape), hsW]; rfl
  subst hcWEq
  have hPerEq : d1 * (d2 * d3) = perOut :=
    (Nat.mul_left_cancel hCoutPos (hWOrigSz.symm.trans (hWProd.trans (by
      rw [hsW]; simp only [shapeProd, Nat.mul_one])))).symm
  have hConvUnf : ∃ (b? : Option (TensorVal Rat)),
      ratEvalConv .none x { shape := wTy.shape.toList, data := fun i => wOrig.getD i.val 0 } b? outTy = some c ∧
      (∀ oc, oc < cout → ratBiasVal b? oc = bOrig.getD oc 0) := by
    rcases hIns with ⟨hInsEq, hZeroB⟩ | ⟨bPay, bTy, bVal, hBF, _, hBConst', hInsEq⟩
    · rw [hInsEq, hwValEq] at hConv
      cases hasBias with | true => cases hConv | false => exact ⟨none, hConv, fun oc hoc => (hZeroB oc hoc).symm⟩
    · rw [hInsEq, hwValEq] at hConv
      cases hasBias with | false => cases hConv | true =>
      rw [ratHighSemantics, mkSingleOutSemantics_evalOp_eq] at hBConst'
      obtain ⟨_, hBiProd, hBiEq⟩ := ratEvalConst_elim_known hBF hBOrigR hBConst'
      rw [hBiEq] at hConv
      exact ⟨some { shape := bTy.shape.toList, data := fun i => bOrig.getD i.val 0 }, hConv,
        fun oc hoc => by simp only [ratBiasVal, Nat.lt_of_lt_of_eq hoc (hBOrigSz.symm.trans hBiProd), ↓reduceDIte]⟩
  obtain ⟨b?, hConv', hBiasEq⟩ := hConvUnf
  obtain ⟨hOutPos, hOut4, hxPos, cW', d1', d2', d3', hWSh', hcW', _, hPerPos', _, hcEq⟩ := ratEvalConv_elim hConv'
  have hWListEq : [cout, d1, d2, d3] = [cW', d1', d2', d3'] := hsW.symm.trans hWSh'
  simp only [List.cons.injEq, and_true] at hWListEq; obtain ⟨rfl, rfl, rfl, rfl⟩ := hWListEq
  have hYEq := ratEvalBatchNorm_elim hEps hBn
  rw [hscValEq, hbValEq, hmValEq, hvValEq, hcEq] at hYEq
  have hB1Pos : ({ shape := #[cout], dtype := .f32 } : TensorType).hasPositiveDims = true := by
    rw [TensorType.hasPositiveDims, ← Array.all_toList]
    simp only [List.all_cons, List.all_nil, decide_eq_true_eq, Bool.and_true]; exact hCoutPos
  refine ⟨{ shape := wTy.shape.toList, data := fun i => wNew.getD i.val 0 },
          { shape := [cout], data := fun i => bNew.getD i.val 0 }, hsW, rfl, ?_, ?_, ?_⟩
  · rw [ratHighSemantics, mkSingleOutSemantics_evalOp_eq]; dsimp only [ratHighEvalOp1]; unfold ratEvalConst
    simp only [show ({ shape := wTy.shape, dtype := .f32 } : TensorType).hasPositiveDims = true from hWPos,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, ConstPayload.toFloat64?, hWNewR,
      hWNewSz.trans (hWOrigSz.symm.trans hWProd), beq_self_eq_true]
  · rw [ratHighSemantics, mkSingleOutSemantics_evalOp_eq]; dsimp only [ratHighEvalOp1]; unfold ratEvalConst
    simp only [hB1Pos, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ConstPayload.toFloat64?, hBNewR,
      show bNew.size = shapeProd [cout] from hBNewSz.trans (shapeProd_1d_eq cout).symm, beq_self_eq_true]
  · rw [ratHighSemantics, mkSingleOutSemantics_evalOp_eq]; dsimp only [ratHighEvalOp1]; rw [hYEq]
    exact ratEvalConv_bn_fold hsW hOutPos hOut4 hxPos hcW'.symm hPerPos' hPerEq
      hScProd hBProd hMProd hVProd hBiasEq hAff

theorem bnAffineRat_unit (bOrig bNew : Rat) (hB : bNew = bOrig * 1 + 2) :
    ExactBnAffineRat 1 1 0 #[1] #[bOrig] #[2] #[3] #[1] #[4] #[mkRat 1 2] #[1] #[2] #[1] #[bNew] := by
  refine ⟨Nat.zero_lt_one, Nat.zero_lt_one, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun oc hoc => ?_⟩
  obtain rfl : oc = 0 := Nat.lt_one_iff.mp hoc
  refine ⟨by change (0 : Rat) < mkRat 1 2; rw [Rat.lt_iff]; exact Int.zero_lt_one,
    by change mkRat 1 2 * mkRat 1 2 * (4 + 0) = 1; rw [Rat.add_zero, Rat.mul_def, Rat.mul_def]; rfl,
    by change (1 : Rat) = 2 * mkRat 1 2; rw [Rat.mul_def]; rfl,
    by change (2 : Rat) = 3 - 1 * 1; rw [Rat.mul_one, Rat.sub_def]; rfl,
    hB, fun k hk => ?_⟩
  obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
  exact (Rat.mul_one 1).symm

theorem highFusionLawsInhabited : HighFusionLawsInhabited := by
  let ty1 : TensorType := { shape := #[1, 1, 1, 1], dtype := .fp16 }
  let ty1f32 : TensorType := { shape := #[1], dtype := .f32 }
  let wTy4 : TensorType := { shape := #[1, 1, 1, 1], dtype := .f32 }
  let x1 := ratConstTensorF [1, 1, 1, 1] 1; let w1 := ratConstTensorF [1, 1, 1, 1] 1
  have hC1 : ∀ (f : Float) (q : Rat), f64ToRat? f = some q →
      ratHighSemantics.evalOp (.core (.const (.f32 #[f]))) [] [ty1f32] = some [ratConstTensorF [1] q] :=
    fun f q hq => mkSingleOutSemantics_evalOp_eq.mpr (ratEvalConst_singleton f q ty1f32 hq (by rw [TensorType.hasPositiveDims, ← Array.all_toList]; rfl) rfl)
  have hConvUnit1 : ratHighSemantics.evalOp (.core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none)) [x1, w1] [ty1] = some [x1] :=
    mkSingleOutSemantics_evalOp_eq.mpr (by have h := ratEvalConv_unit 1 1 none; dsimp only [Option.map_none, Option.getD_none] at h; rwa [Rat.mul_one, Rat.add_zero] at h)
  refine ⟨ratHighSemantics, ?_, ratHigh_convBatchNormLaw,
    ⟨1, 1, 1, 1, #[0, 0, 0, 0], 1, false, [x1, w1], x1, ratMapTensorF (ratActFnF (.lut .gelu)) x1, ty1, hConvUnit1, rfl⟩,
    ?_,
    ⟨ratConstTensorF [1] 1, ratConstTensorF [1] 2, ty1f32, hC1 1.0 1 rfl, hC1 2.0 2 rfl, ratConstTensorF_ne Nat.zero_lt_one (rat_ne_of_num rfl)⟩,
    ratEvalConv_nonDegen ratHighSemantics (fun kh kw sh sw pads groups hb act => .core (.conv kh kw sh sw pads groups hb act)) (fun _ _ _ _ _ _ _ _ _ _ => rfl),
    ⟨x1, ratConstTensorF [1] 2, ratConstTensorF [1] 3, ratConstTensorF [1] 1, ratConstTensorF [1] 4, ratConstTensorF [1, 1, 1, 1] 3,
      rfl, hC1 2.0 2 rfl, hC1 3.0 3 rfl, hC1 1.0 1 rfl, hC1 4.0 4 rfl, mkSingleOutSemantics_evalOp_eq.mpr ratEvalBatchNorm_unit, ratConstTensorF_ne Nat.zero_lt_one (rat_ne_of_num rfl)⟩⟩
  · intro kh kw sh sw pads groups hasBias convIns c y convTy outTy hTyEq hConv hGelu
    subst hTyEq; rw [ratHighSemantics, mkSingleOutSemantics_evalOp_eq] at hConv hGelu ⊢
    cases hasBias with
    | false => rcases convIns with _ | ⟨x, _ | ⟨w, _ | _⟩⟩ <;> first | exact ratEvalConv_act_step hConv hGelu | cases hConv
    | true => rcases convIns with _ | ⟨x, _ | ⟨w, _ | ⟨b, _ | _⟩⟩⟩ <;> first | exact ratEvalConv_act_step hConv hGelu | cases hConv
  · exact ⟨1, 1, 1, 1, #[0, 0, 0, 0], 1,
      .f32 #[1.0], .f32 #[2.0], .f32 #[3.0], .f32 #[1.0], .f32 #[4.0], wTy4, ty1f32, ty1f32, ty1f32, ty1f32, ty1,
      #[1.0], #[0.0], #[2.0], #[3.0], #[1.0], #[4.0], #[1.0], #[2.0],
      0, #[1], #[0], #[2], #[3], #[1], #[4], #[mkRat 1 2], #[1], #[2], #[1], #[2],
      x1, w1, ratConstTensorF [1] 2, ratConstTensorF [1] 3, ratConstTensorF [1] 1, ratConstTensorF [1] 4, x1, ratConstTensorF [1, 1, 1, 1] 3,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun oc hoc => by obtain rfl : oc = 0 := Nat.lt_one_iff.mp hoc; rfl,
      rfl, rfl, rfl, rfl, rfl, rfl,
      by rw [show wTy4.shape[0]! = 1 from rfl, show (#[1.0] : Array Float).size / 1 = 1 from rfl]; exact bnAffineRat_unit 0 2 (by rw [Rat.zero_mul, Rat.zero_add]),
      mkSingleOutSemantics_evalOp_eq.mpr (ratEvalConst_singleton 1.0 1 wTy4 rfl (by rw [TensorType.hasPositiveDims, ← Array.all_toList]; rfl) rfl),
      hC1 2.0 2 rfl, hC1 3.0 3 rfl, hC1 1.0 1 rfl, hC1 4.0 4 rfl, hConvUnit1, mkSingleOutSemantics_evalOp_eq.mpr ratEvalBatchNorm_unit⟩

end Vane.Proofs
