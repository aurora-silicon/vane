module

public import Vane.Proofs.BackendDag.Core
public import Vane.Proofs.BackendDag.Conv
public import Vane.Proofs.BackendDag.Pool
public import Vane.Proofs.BackendDag.Reduce
public import Vane.Proofs.BackendDag.View
public import Vane.Proofs.BackendDag.Matmul
public import Vane.Backend.ValidateNeAct
import all Vane.Backend.ValidateDag
import Vane.Proofs.BackendNeAct
import Vane.Proofs.ProofHelpers

public section

/-!
# Verified Translation Validation soundness for multi-task PE + NE Act + NE View + NE MatMul DAG compilation

Proves `validateMultiDagHwx_sound` and `validateMultiDagHwx_strict_extract` by composing:
1. `Vane.Proofs.BackendDag.Core`: `MemPort` geometry, `writeRegion` read-after-write / frame lemmas,
   and single-op validators for unary, binary, NE conv, PE/NE pool, PE/NE reduce, and `neView` copy.
2. `Vane.Proofs.BackendDag.View`: `validateDagReshape_sound`, `validateDagTranspose_sound`,
   `validateDagMatmulTr_sound`.
3. `Vane.Proofs.BackendDag.Matmul`: `validateDagNeMatmulRaw_sound`, `validateDagNeMatmulSingle_sound`,
   `validateMatmulSlices_sound`, and multi-slice `.neMatmul` + `.matmulJoin` soundness.
4. Single-step invariant preservation `validateDagStep_sound`, structural/well-founded induction
   `validateDagStepsWithCont_sound` → `validateMultiDagHwx_sound`.
-/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify
open Vane.Lut Vane.Pe Vane.Pool Vane.IR Vane.Ane Vane.Spec Vane.Spec.Machine
open Vane.Backend.ValidatePe Vane.Backend.ValidateNeAct Vane.Backend.ValidateDag
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. Shared Monadic, Arithmetic, Geometry, `stepTask`, and `LiveStateMatch` Helpers
-- ============================================================================

theorem bind_guard_ok {α : Type} {c : Bool} {msg : String}
    {k : Unit → Except String α} {r : α}
    (h : (guardOk c msg >>= k) = .ok r) : c = true ∧ k () = .ok r := by
  obtain ⟨_, hc, hr⟩ := except_bind_ok_dag h; exact ⟨guardOk_ok_dag hc, hr⟩

theorem bind_guard_beq {α β : Type} [BEq α] [LawfulBEq α] {a b : α} {msg : String}
    {k : Unit → Except String β} {r : β}
    (h : (guardOk (a == b) msg >>= k) = .ok r) : a = b ∧ k () = .ok r := by
  obtain ⟨hc, hr⟩ := bind_guard_ok h; exact ⟨beq_iff_eq.mp hc, hr⟩

theorem bind_guard_decide {α : Type} {p : Prop} [Decidable p] {msg : String}
    {k : Unit → Except String α} {r : α}
    (h : (guardOk (decide p) msg >>= k) = .ok r) : p ∧ k () = .ok r := by
  obtain ⟨hc, hr⟩ := bind_guard_ok h; exact ⟨of_decide_eq_true hc, hr⟩

theorem bind_guard_kind {α : Type} {task : DecodedTask} {kind : TaskKind} {msg : String}
    {k : Unit → Except String α} {r : α}
    (h : (guardOk (classifyTask task == kind) msg >>= k) = .ok r) :
    classifyTask task = kind ∧ k () = .ok r := by
  obtain ⟨hc, hr⟩ := bind_guard_ok h; exact ⟨taskKind_eq_of_beq hc, hr⟩

theorem bind_requireSome_ok {α β : Type} {o : Option α} {msg : String}
    {k : α → Except String β} {r : β}
    (h : (requireSome o msg >>= k) = .ok r) : ∃ x, o = some x ∧ k x = .ok r := by
  obtain ⟨x, hx, hr⟩ := except_bind_ok_dag h; exact ⟨x, requireSome_ok_dag hx, hr⟩

theorem except_ite_bind2_ok {ε α β γ : Type} {c : Bool}
    {m1 : Except ε α} {m2 : Except ε β} {k : Except ε γ} {r : γ}
    (h : (if c = true then (m1 >>= fun _ => m2 >>= fun _ => k) else k) = .ok r) :
    k = .ok r := by
  cases c with
  | false => exact h
  | true => obtain ⟨_, _, h⟩ := except_bind_ok h; obtain ⟨_, _, h⟩ := except_bind_ok h; exact h

private theorem except_ite_bind_unit_ok {ε α β : Type} {c : Bool} {m : Except ε α} {k : Except ε β} {r : β}
    (h : (if c = true then (m >>= fun _ => k) else k) = .ok r) : k = .ok r := by
  cases c with | false => exact h | true => obtain ⟨_, _, h⟩ := except_bind_ok h; exact h
private theorem except_ite_either_bind_ok {ε α β γ : Type} {c : Bool} {m1 : Except ε α} {m2 : Except ε β} {k : Except ε γ} {r : γ}
    (h : (if c = true then (m1 >>= fun _ => k) else (m2 >>= fun _ => k)) = .ok r) : k = .ok r := by
  cases c <;> (obtain ⟨_, _, h⟩ := except_bind_ok h; exact h)
private theorem except_ite_ok_error {ε α : Type} {c : Bool} {a b : α} {e : ε}
    (h : (if c = true then Except.ok a else Except.error e) = .ok b) : c = true ∧ a = b := by
  cases c with | false => cases h | true => exact ⟨rfl, Except.ok.inj h⟩
private theorem ebind {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {r : β} {P : Prop}
    (h : (x >>= f) = .ok r) (k : ∀ a, x = .ok a → f a = .ok r → P) : P := by
  cases x with | error _ => cases h | ok a => exact k a rfl h
private theorem ebind2 {ε α1 α2 β : Type} {m1 : Except ε α1} {m2 : α1 → Except ε α2} {f : α1 → α2 → Except ε β} {r : β} {P : Prop}
    (h : (m1 >>= fun a => m2 a >>= fun b => f a b) = .ok r) (k : ∀ a b, m1 = .ok a → m2 a = .ok b → f a b = .ok r → P) : P :=
  ebind h fun a h1 h => ebind h fun b h2 hf => k a b h1 h2 hf
private theorem ebind3 {ε α1 α2 α3 β : Type} {m1 : Except ε α1} {m2 : α1 → Except ε α2} {m3 : α1 → α2 → Except ε α3}
    {f : α1 → α2 → α3 → Except ε β} {r : β} {P : Prop}
    (h : (m1 >>= fun a => m2 a >>= fun b => m3 a b >>= fun c => f a b c) = .ok r)
    (k : ∀ a b c, m1 = .ok a → m2 a = .ok b → m3 a b = .ok c → f a b c = .ok r → P) : P :=
  ebind h fun a h1 h => ebind2 h fun b c h2 h3 hf => k a b c h1 h2 h3 hf
private theorem ebind6 {ε α1 α2 α3 α4 α5 α6 β : Type} {m1 : Except ε α1} {m2 : α1 → Except ε α2} {m3 : α1 → α2 → Except ε α3}
    {m4 : α1 → α2 → α3 → Except ε α4} {m5 : α1 → α2 → α3 → α4 → Except ε α5} {m6 : α1 → α2 → α3 → α4 → α5 → Except ε α6}
    {f : α1 → α2 → α3 → α4 → α5 → α6 → Except ε β} {r : β} {P : Prop}
    (h : (m1 >>= fun a1 => m2 a1 >>= fun a2 => m3 a1 a2 >>= fun a3 => m4 a1 a2 a3 >>= fun a4 => m5 a1 a2 a3 a4 >>= fun a5 => m6 a1 a2 a3 a4 a5 >>= fun a6 => f a1 a2 a3 a4 a5 a6) = .ok r)
    (k : ∀ a1 a2 a3 a4 a5 a6, m1 = .ok a1 → m2 a1 = .ok a2 → m3 a1 a2 = .ok a3 → m4 a1 a2 a3 = .ok a4 → m5 a1 a2 a3 a4 = .ok a5 → m6 a1 a2 a3 a4 a5 = .ok a6 → f a1 a2 a3 a4 a5 a6 = .ok r → P) : P :=
  ebind3 h fun a1 a2 a3 h1 h2 h3 h => ebind3 h fun a4 a5 a6 h4 h5 h6 hf => k a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6 hf
private theorem ebindPair {ε α β γ : Type} {x : Except ε (α × β)} {f : α × β → Except ε γ} {r : γ} {P : Prop}
    (h : (x >>= f) = .ok r) (k : ∀ a b, x = .ok (a, b) → f (a, b) = .ok r → P) : P :=
  ebind h fun p hp hf => by rcases p with ⟨a, b⟩; exact k a b hp hf
private theorem ebindTriple {ε α β γ δ : Type} {x : Except ε (α × β × γ)} {f : α × β × γ → Except ε δ} {r : δ} {P : Prop}
    (h : (x >>= f) = .ok r) (k : ∀ a b c, x = .ok (a, b, c) → f (a, b, c) = .ok r → P) : P :=
  ebind h fun p hp hf => by rcases p with ⟨a, b, c⟩; exact k a b c hp hf
private theorem eguard {α : Type} {c : Bool} {msg : String} {f : Unit → Except String α} {r : α} {P : Prop}
    (h : (guardOk c msg >>= f) = .ok r) (k : c = true → f () = .ok r → P) : P :=
  ebind h fun _ hc hf => k (guardOk_ok_dag hc) hf
private theorem eguardBeq {α β : Type} [BEq α] [LawfulBEq α] {a b : α} {msg : String} {f : Unit → Except String β} {r : β} {P : Prop}
    (h : (guardOk (a == b) msg >>= f) = .ok r) (k : a = b → f () = .ok r → P) : P :=
  eguard h fun hc hf => k (beq_iff_eq.mp hc) hf
private theorem eguardKind {α : Type} {task : DecodedTask} {kind : TaskKind} {msg : String} {f : Unit → Except String α} {r : α} {P : Prop}
    (h : (guardOk (classifyTask task == kind) msg >>= f) = .ok r) (k : classifyTask task = kind → f () = .ok r → P) : P :=
  eguard h fun hc hf => k (taskKind_eq_of_beq hc) hf
private theorem eguardLayout {α : Type} {l1 l2 : MemLayout} {msg : String} {f : Unit → Except String α} {r : α} {P : Prop}
    (h : (guardOk (l1 == l2) msg >>= f) = .ok r) (k : l1 = l2 → f () = .ok r → P) : P :=
  eguard h fun hc hf => k (memLayout_eq_of_beq hc) hf
private theorem eguardNotL2 {α : Type} {t : MemTarget} {msg : String} {f : Unit → Except String α} {r : α} {P : Prop}
    (h : (guardOk (match t with | .l2 => false | _ => true) msg >>= f) = .ok r) (k : t ≠ .l2 → f () = .ok r → P) : P :=
  eguard h fun hc hf => k (fun hEq => by rw [hEq] at hc; cases hc) hf
private theorem eguardForbid {α : Type} {forbid : Bool} {dst : MemRegion} {msg : String} {f : Unit → Except String α} {r : α} {P : Prop}
    (h : (if forbid = true then (guardOk (match dst.target with | .outputSurf _ _ => false | _ => true) msg >>= f) else f ()) = .ok r)
    (k : (forbid = true → ∀ a sp, dst.target ≠ .outputSurf a sp) → f () = .ok r → P) : P := by
  rcases guardForbidOutputSurf_ok h with ⟨h1, h2⟩; exact k h1 h2
private theorem ebindDisj {α : Type} {dst : MemRegion} {d : TensorDims} {stages : List L2Range} {tid : Nat} {loc1 loc2 : LiveLocMap}
    {f : Unit → Except String α} {r : α} {P : Prop}
    (h : (checkDisjointAll dst d tid loc1 >>= fun _ => checkStageDisjointAll stages tid loc2 >>= f) = .ok r)
    (k : checkDisjointAll dst d tid loc1 = .ok () → checkStageDisjointAll stages tid loc2 = .ok () → f () = .ok r → P) : P :=
  ebind h fun _ h1 h => ebind h fun _ h2 hr => k h1 h2 hr
private theorem ereqSome {α β : Type} {o : Option α} {msg : String} {f : α → Except String β} {r : β} {P : Prop}
    (h : (requireSome o msg >>= f) = .ok r) (k : ∀ a, o = some a → f a = .ok r → P) : P :=
  ebind h fun a ha hf => k a (requireSome_ok_dag ha) hf
private theorem elimLive {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st : ProgState}
    {v : ValueId} {r : MemRegion} {d : TensorDims} {n : Bool} {P : Prop}
    (hInv : LiveStateMatch out0 vEnv loc st) (hm : (v, r, d, n) ∈ loc)
    (k : RegionValid r d → ∀ t : Tensor UInt16 d, lookupDagVal vEnv v = some ⟨d, t⟩ →
      RegionMatches st r d t → (n = true → TensorNormed d t) → P) : P := by
  rcases hInv.2 v r d n hm with ⟨hrv, t, hlu, hrm, hrn⟩; exact k hrv t hlu hrm hrn
private theorem ebindLive {α : Type} {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st : ProgState}
    {id : ValueId} {expD : TensorDims} {m1 : String} {m2 : MemRegion × TensorDims × Bool → String}
    {f : MemRegion × TensorDims × Bool → Except String α} {r : α} {P : Prop} (hInv : LiveStateMatch out0 vEnv loc st)
    (h : (requireSome (lookupLoc loc id) m1 >>= fun p => guardOk (decide (p.2.1 = expD)) (m2 p) >>= fun _ => f p) = .ok r)
    (k : ∀ reg norm, (id, reg, expD, norm) ∈ loc → RegionValid reg expD → ∀ t : Tensor UInt16 expD,
      lookupDagVal vEnv id = some ⟨expD, t⟩ → RegionMatches st reg expD t → (norm = true → TensorNormed expD t) → f (reg, expD, norm) = .ok r → P) : P :=
  ereqSome h fun p hp h1 => by
    rcases p with ⟨reg, d, norm⟩
    exact eguard h1 fun hd hf => by
      have hd' := of_decide_eq_true hd; subst hd'
      exact elimLive hInv (lookupLoc_mem hp) fun hrv t hlu hrm hrn => k reg norm (lookupLoc_mem hp) hrv t hlu hrm hrn hf
private theorem ebindLive2 {α : Type} {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st : ProgState}
    {id1 id2 : ValueId} {expD1 expD2 : TensorDims} {chk : TensorDims → TensorDims → Bool} {m1 m2 : String}
    {m3 : (MemRegion × TensorDims × Bool) → (MemRegion × TensorDims × Bool) → String}
    {f : (MemRegion × TensorDims × Bool) → (MemRegion × TensorDims × Bool) → Except String α} {r : α} {P : Prop}
    (hInv : LiveStateMatch out0 vEnv loc st)
    (h : (requireSome (lookupLoc loc id1) m1 >>= fun p1 => requireSome (lookupLoc loc id2) m2 >>= fun p2 =>
          guardOk (chk p1.2.1 p2.2.1) (m3 p1 p2) >>= fun _ => f p1 p2) = .ok r)
    (hChk : ∀ d1 d2, chk d1 d2 = true → d1 = expD1 ∧ d2 = expD2)
    (k : ∀ r1 r2 n1 n2, (id1, r1, expD1, n1) ∈ loc → (id2, r2, expD2, n2) ∈ loc → RegionValid r1 expD1 → RegionValid r2 expD2 →
      ∀ (t1 : Tensor UInt16 expD1) (t2 : Tensor UInt16 expD2), lookupDagVal vEnv id1 = some ⟨expD1, t1⟩ →
      lookupDagVal vEnv id2 = some ⟨expD2, t2⟩ → RegionMatches st r1 expD1 t1 → RegionMatches st r2 expD2 t2 →
      f (r1, expD1, n1) (r2, expD2, n2) = .ok r → P) : P :=
  ereqSome h fun p1 hp1 h1 => by
    rcases p1 with ⟨r1, d1, n1⟩
    exact ereqSome h1 fun p2 hp2 h2 => by
      rcases p2 with ⟨r2, d2, n2⟩
      exact eguard h2 fun hd hf => by
        rcases hChk d1 d2 hd with ⟨rfl, rfl⟩
        exact elimLive hInv (lookupLoc_mem hp1) fun hv1 t1 hlu1 hm1 _ =>
          elimLive hInv (lookupLoc_mem hp2) fun hv2 t2 hlu2 hm2 _ =>
            k r1 r2 n1 n2 (lookupLoc_mem hp1) (lookupLoc_mem hp2) hv1 hv2 t1 t2 hlu1 hlu2 hm1 hm2 hf
private theorem except_not_eq_ok {ε α : Type} {c : Bool} {e : ε} {k : Except ε α} {r : α}
    (hc : c = true) (hk : k = .ok r) : (if (!c) = true then Except.error e else k) = .ok r := by rw [hc]; exact hk
private theorem except_bne_eq_ok {ε α β : Type} [BEq α] [LawfulBEq α] {a b : α} {e : ε} {k : Except ε β} {r : β}
    (hab : a = b) (hk : k = .ok r) : (if (a != b) = true then Except.error e else k) = .ok r := by rw [hab, bne_self_eq_false]; exact hk
private theorem except_ite_false_eq_ok {ε α : Type} {c : Bool} {e : ε} {k : Except ε α} {r : α}
    (hc : c = false) (hk : k = .ok r) : (if c = true then Except.error e else k) = .ok r := by rw [hc]; exact hk

theorem domExt_cons {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (outId : ValueId) (outDims : TensorDims) (outT : Tensor UInt16 outDims) (k : ValueId) :
    (lookupDagVal ((outId, ⟨outDims, outT⟩) :: vEnv) k).isSome =
    (lookupShape ((outId, outDims) :: sEnv) k).isSome := by
  unfold lookupDagVal lookupShape
  cases hk : (outId == k) with
  | true => rfl
  | false => exact hDom k

private theorem mod_eq_zero_of_dvd_mod {x d k : Nat} (hk : d % k = 0) (hx : x % d = 0) : x % k = 0 := by
  have hdm := Nat.div_add_mod x d; rw [hx, Nat.add_zero] at hdm; rw [← hdm, Nat.mul_comm]; exact mul_mod_zero_of_right hk
private theorem surfRow_dvd_64 (d : TensorDims) : surfRow d % 64 = 0 := alignUp64_dvd _
private theorem surfPlane_dvd_64 (d : TensorDims) : surfPlane d % 64 = 0 := mul_mod_zero_of_right (surfRow_dvd_64 d)
private theorem surfRow_dvd_2 (d : TensorDims) : surfRow d % 2 = 0 := mod_eq_zero_of_dvd_mod (d := 64) rfl (surfRow_dvd_64 d)
private theorem surfPlane_dvd_2 (d : TensorDims) : surfPlane d % 2 = 0 := mod_eq_zero_of_dvd_mod (d := 64) rfl (surfPlane_dvd_64 d)
private theorem two_mul_div_two {x : Nat} (h : x % 2 = 0) : 2 * (x / 2) = x := by
  have hdm := Nat.div_add_mod x 2; rwa [h, Nat.add_zero] at hdm
private theorem div2_lt_div2_of_even {a b : Nat} (hb : b % 2 = 0) (hlt : a < b) : a / 2 < b / 2 :=
  (Nat.div_lt_iff_lt_mul Nat.two_pos).mpr (by rw [Nat.mul_comm, two_mul_div_two hb]; exact hlt)
private theorem add_lt_of_lt_bound {a b c n : Nat} (hb : b < c) (h : a + c ≤ n) : a + b < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb a) h
private theorem add_mul_lt_of_pred_lt {a b s n m : Nat} (ha : a < n) (h : b + (n - 1) * s < m) : b + a * s < m :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right s (Nat.le_sub_one_of_lt ha)) b) h
private theorem base_add_mul_dvd_64 {base k m : Nat} (hb : base % 64 = 0) (hm : m % 64 = 0) : (base + k * m) % 64 = 0 :=
  add_mod_zero_of_both hb (mul_mod_zero_of_right hm)
private theorem base_dvd_64_of_add {base k m : Nat} (hsum : (base + k * m) % 64 = 0) (hm : m % 64 = 0) : base % 64 = 0 := by
  rw [Nat.add_mod, mul_mod_zero_of_right hm, Nat.add_zero, Nat.mod_mod] at hsum; exact hsum
private theorem sub_dvd_64_of_both {a b : Nat} (ha : a % 64 = 0) (hb : b % 64 = 0) (hle : b ≤ a) : (a - b) % 64 = 0 :=
  base_dvd_64_of_add (k := 1) (by rw [Nat.one_mul, Nat.sub_add_cancel hle]; exact ha) hb
private theorem add_succ_comm (a n : Nat) : a + (n + 1) = a + 1 + n := by rw [Nat.add_assoc, Nat.add_comm 1 n, ← Nat.add_assoc]
private theorem add_len_cons {α : Type} (a : Nat) (x : α) (xs : List α) : a + (x :: xs).length = a + 1 + xs.length := add_succ_comm a xs.length
private theorem add_len_append {α : Type} (a : Nat) (xs ys : List α) : a + (xs ++ ys).length = a + xs.length + ys.length := by rw [List.length_append, Nat.add_assoc]
private theorem array_extract_add_size {α : Type} (a : Array α) {off len : Nat} (h : off + len ≤ a.size) : (a.extract off (off + len)).size = len := by
  rw [Array.size_extract, Nat.min_eq_left h, Nat.add_sub_cancel_left]
private theorem array_extract_add_getD {α : Type} (a : Array α) {off len i : Nat} (d : α) (h : off + len ≤ a.size) (hi : i < len) :
    (a.extract off (off + len)).getD i d = a.getD (off + i) d :=
  array_extract_getD a off (off + len) i d h (by rw [Nat.add_sub_cancel_left]; exact hi)

private theorem three_ne_two : (3 : Nat) ≠ 2 := fun h => by cases h
private theorem three_beq_two : ((3 : Nat) == 2) = false := rfl
private theorem neNorm_zero : neNorm (0x0000 : UInt16) = 0x0000 := rfl

private abbrev FramePred (dst : MemRegion) (dstDims : TensorDims) (stages : List L2Range)
    (st st' : ProgState) : Prop :=
  ∀ (reg : MemRegion) (d : TensorDims) (t : Tensor UInt16 d),
    RegionValid reg d → RegionMatches st reg d t →
    regionDisjointFromWrite dst dstDims reg d = true →
    (reg.target = .l2 → ∀ r ∈ stages,
      r.disjoint { lo := reg.port.base, hi := reg.port.base + reg.port.extent d.c d.h d.w } = true) →
    RegionMatches st' reg d t

theorem surfOffset_even (d : TensorDims) (ch r col : Nat) :
    surfOffset d ch r col % 2 = 0 :=
  add_mod_zero_of_both
    (add_mod_zero_of_both (mul_mod_zero_of_right (surfPlane_dvd_2 d))
      (mul_mod_zero_of_right (surfRow_dvd_2 d)))
    (Nat.mul_mod_right 2 col)

private theorem regionValid_base_dvd_64 {reg : MemRegion} {d : TensorDims}
    (hV : RegionValid reg d) (hLay : reg.port.layout = .chw) :
    reg.port.base % 64 = 0 := by
  have h := hV.2.2.2; unfold memPortStridesOk at h; rw [hLay] at h; exact h.1

private theorem regionValid_canonChw {tgt : MemTarget} {base : Nat} {d : TensorDims}
    (hPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w) (hBase64 : base % 64 = 0) :
    RegionValid ⟨tgt, ⟨.chw, base, surfPlane d, surfRow d⟩⟩ d :=
  ⟨hPos.1, hPos.2.1, hPos.2.2,
    ⟨hBase64, surfRow_dvd_64 d, surfPlane_dvd_64 d, alignUp64_ge _, Nat.le_refl _⟩⟩

private theorem memPort_chw_offset_cShift (base cOff ch r col : Nat) (d : TensorDims) :
    (MemPort.mk .chw base (surfPlane d) (surfRow d)).offset (cOff + ch) r col =
    (MemPort.mk .chw (base + cOff * surfPlane d) (surfPlane d) (surfRow d)).offset ch r col := by
  simp only [MemPort.offset, Nat.add_mul, Nat.add_assoc]

private theorem memPort_chw_offset_cSub (base cOff ch r col : Nat) (d : TensorDims) (hge : cOff ≤ ch) :
    (MemPort.mk .chw base (surfPlane d) (surfRow d)).offset ch r col =
    (MemPort.mk .chw (base + cOff * surfPlane d) (surfPlane d) (surfRow d)).offset (ch - cOff) r col := by
  rw [← memPort_chw_offset_cShift, Nat.add_sub_cancel' hge]

private theorem mem_zip_right_of_len_eq {α β : Type} {xs : List α} {ys : List β}
    (hlen : xs.length = ys.length) {y : β} (hy : y ∈ ys) :
    ∃ x, (x, y) ∈ xs.zip ys := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  have hiX : i < xs.length := hlen.symm ▸ hi
  have hiZ : i < (xs.zip ys).length := by rw [List.length_zip, hlen, Nat.min_self]; exact hi
  exact ⟨xs[i]'hiX, by rw [← List.getElem_zip (h := hiZ)]; exact List.getElem_mem hiZ⟩

private theorem liveStateMatch_frame
    {out0 : ValidatedSurface} {vEnv : DagEnv} {loc allLoc : LiveLocMap}
    {st st' : ProgState} {dst : MemRegion} {dstDims : TensorDims}
    {stages : List L2Range} {taskId : Nat}
    (hInv : LiveStateMatch out0 vEnv loc st) (hOuts' : ∃ y, st'.outputs = #[(out0, y)])
    (hSub : ∀ e ∈ loc, e ∈ allLoc)
    (hDisj : checkDisjointAll dst dstDims taskId allLoc = .ok ())
    (hStage : checkStageDisjointAll stages taskId allLoc = .ok ())
    (hFrame : FramePred dst dstDims stages st st') :
    LiveStateMatch out0 vEnv loc st' :=
  ⟨hOuts', fun vk rk dk nk hmk =>
    elimLive hInv hmk fun hrv tk htk hrm hrn =>
      let hIn := hSub _ hmk
      ⟨hrv, tk, htk, hFrame rk dk tk hrv hrm (checkDisjointAll_elim hDisj vk rk dk nk hIn)
        (checkStageDisjointAll_elim hStage vk rk dk nk hIn), hrn⟩⟩

private theorem liveStateMatch_cons_fresh
    {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st : ProgState}
    {outId : ValueId} {reg : MemRegion} {outDims : TensorDims} {outT : Tensor UInt16 outDims}
    {isNormed : Bool}
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hFresh : lookupDagVal vEnv outId = none)
    (hRegV : RegionValid reg outDims)
    (hRegM : RegionMatches st reg outDims outT)
    (hRegN : isNormed = true → TensorNormed outDims outT) :
    LiveStateMatch out0 ((outId, ⟨outDims, outT⟩) :: vEnv)
      ((outId, reg, outDims, isNormed) :: loc) st := by
  refine ⟨hInv.1, fun v r d n hm => ?_⟩
  rcases List.mem_cons.mp hm with heq | hm'
  · cases heq; exact ⟨hRegV, outT, by simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte], hRegM, hRegN⟩
  · exact elimLive hInv hm' fun hrv tv htvLu hrm hrn => by
      have hNe : outId ≠ v := fun hEq => by subst hEq; rw [hFresh] at htvLu; cases htvLu
      exact ⟨hrv, tv, by simp only [lookupDagVal, beq_eq_false_iff_ne.mpr hNe, Bool.false_eq_true, ↓reduceIte, htvLu], hrm, hrn⟩

private theorem liveStateMatch_filter
    {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st : ProgState}
    (p : ValueId × MemRegion × TensorDims × Bool → Bool)
    (hInv : LiveStateMatch out0 vEnv loc st) :
    LiveStateMatch out0 vEnv (loc.filter p) st :=
  ⟨hInv.1, fun v r d n hm => hInv.2 v r d n (List.mem_filter.mp hm).1⟩

private theorem evalConcatPixel_cons_lt {h w ch : Nat} {d : TensorDims} {t : Tensor UInt16 d}
    {ts : List ((d : TensorDims) × Tensor UInt16 d)} {r : Fin h} {col : Fin w}
    (hlt : ch < d.c) (hh : d.h = h) (hw : d.w = w) :
    evalConcatPixel h w (⟨d, t⟩ :: ts) ch r col =
    t ⟨ch, hlt⟩ ⟨r.val, hh.symm ▸ r.isLt⟩ ⟨col.val, hw.symm ▸ col.isLt⟩ := by
  unfold evalConcatPixel
  rw [dite_eq_left_of_eq_true (eq_true ⟨hlt, hh, hw⟩)]

private theorem evalConcatPixel_cons_ge {h w ch : Nat} {d : TensorDims} {t : Tensor UInt16 d}
    {ts : List ((d : TensorDims) × Tensor UInt16 d)} {r : Fin h} {col : Fin w}
    (hge : ¬(ch < d.c)) :
    evalConcatPixel h w (⟨d, t⟩ :: ts) ch r col = evalConcatPixel h w ts (ch - d.c) r col := by
  have hc : ¬(ch < d.c ∧ d.h = h ∧ d.w = w) := fun h => hge h.1
  conv => lhs; unfold evalConcatPixel
  rw [dite_eq_right_of_eq_false (eq_false hc)]

private theorem chw_earlier_chan_preserved
    {st st1 : ProgState} {dst : MemRegion} {d outDims : TensorDims}
    {dstTgt : MemTarget} {dstBase cOff ch' : Nat} {stages : List L2Range}
    {buf0 buf1 : Surface UInt16} {val : Fin outDims.h → Fin outDims.w → UInt16}
    (hNotL2 : dstTgt ≠ .l2) (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hDstV : RegionValid dst d)
    (hDstEq : memRegionEquiv d dst ⟨dstTgt, ⟨.chw, dstBase + cOff * surfPlane outDims, surfPlane outDims, surfRow outDims⟩⟩ = true)
    (hRead0 : st.readBuf dstTgt = .ok buf0) (hRead1 : st1.readBuf dstTgt = .ok buf1)
    (hFrame : FramePred dst d stages st st1) (hChLt : ch' < cOff)
    (hPrev : ∀ (r : Fin outDims.h) (col : Fin outDims.w),
      buf0.getD ((MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch' r.val col.val / 2) none = some (val r col)) :
    ∀ (r : Fin outDims.h) (col : Fin outDims.w),
      buf1.getD ((MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch' r.val col.val / 2) none = some (val r col) := by
  intro r col
  have hp64 := surfPlane_dvd_64 outDims
  have hDstBaseEq : dst.port.base = dstBase + cOff * surfPlane outDims := (memRegionEquiv_elim hDstEq).2.2.1
  have hBase64 := base_dvd_64_of_add (hDstBaseEq ▸ regionValid_base_dvd_64 hDstV (memRegionEquiv_elim hDstEq).2.1) hp64
  let sliceReg : MemRegion := ⟨dstTgt, ⟨.chw, dstBase + ch' * surfPlane outDims, surfPlane outDims, surfRow outDims⟩⟩
  let sliceD : TensorDims := { c := 1, h := outDims.h, w := outDims.w }
  have hSliceDisj : regionDisjointFromWrite dst d sliceReg sliceD = true := by
    unfold regionDisjointFromWrite
    have hExtLe : sliceReg.port.extent 1 outDims.h outDims.w ≤ surfPlane outDims := by
      unfold MemPort.extent; simp only [sliceReg, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
      exact alignUp64_le_of_le_dvd
        (by unfold surfPlane; rw [← add_pred_mul (s := surfRow outDims) hOutPos.2.1]; exact Nat.add_le_add_right (alignUp64_ge _) _) hp64
    have hHiLe : sliceReg.port.base + sliceReg.port.extent 1 outDims.h outDims.w ≤ dst.port.base := by
      rw [hDstBaseEq]
      have hstep : (ch' + 1) * surfPlane outDims ≤ cOff * surfPlane outDims := Nat.mul_le_mul_right _ hChLt
      rw [Nat.add_mul, Nat.one_mul] at hstep
      exact Nat.le_trans (Nat.add_le_add_left hExtLe _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hstep dstBase)
    cases hTgt : (!targetsAlias dst.target sliceReg.target) with
    | true => simp only [↓reduceIte]
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr hHiLe
  obtain ⟨buf1', hRead1', hElem1'⟩ := hFrame sliceReg sliceD (fun _ r' col' => val r' col')
    ⟨Nat.zero_lt_one, hOutPos.2.1, hOutPos.2.2, ⟨base_add_mul_dvd_64 hBase64 hp64, surfRow_dvd_64 outDims, hp64, alignUp64_ge _, Nat.le_refl _⟩⟩
    ⟨buf0, hRead0, fun ch0 r' col' => by simpa only [sliceReg, MemPort.offset, Nat.lt_one_iff.mp ch0.isLt, Nat.zero_mul, Nat.add_zero] using hPrev r' col'⟩
    hSliceDisj (fun hL2 => absurd hL2 hNotL2)
  have hBufEq := ok_eq_of_eq_ok hRead1' hRead1; subst hBufEq
  simpa only [sliceReg, MemPort.offset, Nat.zero_mul, Nat.add_zero] using hElem1' ⟨0, Nat.zero_lt_one⟩ r col

private theorem stepTask_of_nodup {hwx : ByteArray} {info : HwxInfo} {totalTasks taskId : Nat}
    {task : DecodedTask} {st : ProgState}
    (hNodup : decide (task.writes.map (·.byteAddr)).toList.Nodup = true) :
    Machine.stepTask hwx info totalTasks taskId task st =
      match classifyTask task with
      | .neView => Machine.stepNeView info task.writes st
      | .neConv => Machine.stepNeConv hwx info totalTasks taskId task.writes st
      | .pePool => Machine.stepPePool info task.writes st
      | .nePool => Machine.stepNePool info task.writes st
      | .peReduce => Machine.stepPeReduce info task.writes st
      | .neChannelReduce => Machine.stepNeChannelReduce info task.writes st
      | .neMatmul => Machine.stepNeMatmul info totalTasks taskId task.writes st
      | _ => Machine.stepTask hwx info totalTasks taskId task st := by
  cases h : classifyTask task <;>
    first
    | rfl
    | (unfold Machine.stepTask; simp only [hNodup, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte])

-- ============================================================================
-- 2. Shared Single-Op Task Soundness & `validateDagStep_sound`
-- ============================================================================

/-- Shared soundness for `.peAbs` and `.peSquare` tasks (used by both unstripped and H-stripped validators). -/
theorem validateDagPeOpTask_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {dims : TensorDims} {totalTasks taskId : Nat}
    {task : DecodedTask} {srcReg dst : MemRegion}
    {stages : List L2Range} {st : ProgState} {t : Tensor UInt16 dims}
    {opVal : UInt32} {uop : UnaryOp} {m1 m3 : String} {m2 : UInt32 → String} {m4 : DecodedWrite → String}
    (hOp : (opVal = peOpAbsValue ∧ uop = .abs) ∨ (opVal = peOpSquareValue ∧ uop = .square))
    (hNodupB : decide (task.writes.map (·.byteAddr)).toList.Nodup = true)
    (hPos : 0 < dims.c ∧ 0 < dims.h ∧ 0 < dims.w)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg dims t)
    (hBody :
      (do
        guardOk (classifyTask task == TaskKind.peOp) m1
        let peComW ← Machine.reg task.writes regPeCommon "peCommon"
        let mode ← decodeFieldChecked peCommonLayout peComW "mode"
        guardOk (mode == peCommonOneSrcValue) (m2 mode)
        let wOp ← requireSome (task.writes.find? (fun w : DecodedWrite => w.byteAddr == regPeOp)) m3
        guardOk (wOp.value == opVal) (m4 wOp)
        validateDagOneSrc info out0 task.writes Machine.knownRegs false dims srcReg taskId) = .ok (dst, stages)) :
    ∃ st',
      Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      RegionValid dst dims ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst dims (fun ch r col => peF16Unary uop (t ch r col)) ∧
      OutputsPreservedOutside out0 dst dims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst dims liveReg liveD = true →
        (liveReg.target = .l2 → ∀ r ∈ stages,
          r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  refine eguardKind hBody fun hCls hB1 =>
    ebind2 hB1 fun _ _ hPeComReg hModeDec hB2 =>
    eguardBeq hB2 fun hModeEq hB3 =>
    ereqSome hB3 fun _ hOpFind hB4 =>
    eguardBeq hB4 fun hOpVal hOne => ?_
  clear hBody hB1 hB2 hB3 hB4
  obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
    validateDagOneSrc_sound hPos hOuts hSrcM hOne (peF16Unary uop)
  refine ⟨st', ?_, hDstV, hOuts', hDstM, hOutPres, hFrame⟩
  clear hDstV hOuts' hDstM hOutPres hFrame hOne hPos hOuts hSrcM
  unfold Machine.stepTask; dsimp only
  apply except_not_eq_ok hNodupB; rw [hCls]; dsimp only
  apply except_bind_eq_ok hPeComReg; apply except_bind_eq_ok hModeDec
  rw [hModeEq, show (peCommonOneSrcValue == peCommonTwoSrcValue) = false from rfl, bne_self_eq_false]
  rw [hOpFind]; dsimp only
  rcases hOp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hOpVal, beq_self_eq_true]; exact hStep
  · rw [hOpVal, show (peOpSquareValue == peOpAbsValue) = false from rfl, beq_self_eq_true]; exact hStep

/-- Shared soundness for `.peChain` tasks (used by both unstripped and H-stripped validators). -/
theorem validateDagPeChainTask_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {dims : TensorDims} {totalTasks taskId : Nat}
    {inScale bias scale : Option UInt16}
    {task : DecodedTask} {srcReg dst : MemRegion}
    {stages : List L2Range} {st : ProgState} {t : Tensor UInt16 dims}
    {m1 m4 : String} {m2 : UInt32 → String} {m3 : DecodedWrite → String}
    (hNodupB : decide (task.writes.map (·.byteAddr)).toList.Nodup = true)
    (hPos : 0 < dims.c ∧ 0 < dims.h ∧ 0 < dims.w)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg dims t)
    (hBody :
      (do
        guardOk (classifyTask task == TaskKind.peOp) m1
        let peComW ← Machine.reg task.writes regPeCommon "peCommon"
        let mode ← decodeFieldChecked peCommonLayout peComW "mode"
        guardOk (mode == peCommonOneSrcValue) (m2 mode)
        requireNone (task.writes.find? (fun w : DecodedWrite => w.byteAddr == regPeOp)) m3
        guardOk (inScale.isSome || bias.isSome || scale.isSome) m4
        checkChainReg task.writes regPeInScale inScale "peInScale"
        checkChainReg task.writes regPeBias bias "peBias"
        checkChainReg task.writes regPeScale scale "peScale"
        validateDagOneSrc info out0 task.writes Machine.chainRegs false dims srcReg taskId) = .ok (dst, stages)) :
    ∃ st',
      Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      RegionValid dst dims ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst dims (fun ch r col => evalDagUnaryOp (.peChain inScale bias scale) (t ch r col)) ∧
      OutputsPreservedOutside out0 dst dims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst dims liveReg liveD = true →
        (liveReg.target = .l2 → ∀ r ∈ stages,
          r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  refine eguardKind hBody fun hCls hB1 =>
    ebind2 hB1 fun _ _ hPeComReg hModeDec hB2 =>
    eguardBeq hB2 fun hModeEq hB3 =>
    ebind hB3 fun _ hNoOpR hB4 =>
    eguard hB4 fun hAnyC hB5 =>
    ebind3 hB5 fun _ _ _ hInS hBias hScale hOne => ?_
  have hNoOp := requireNone_ok_dag hNoOpR
  clear hBody hB1 hB2 hB3 hB4 hB5 hNoOpR
  have hNotAllNone :
      ((inScale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h)).isNone &&
       (bias.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h)).isNone &&
       (scale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h)).isNone) = false := by
    cases inScale <;> cases bias <;> cases scale <;> first | rfl | cases hAnyC
  obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
    validateDagOneSrc_sound hPos hOuts hSrcM hOne
      (peF16Chain
        (inScale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h))
        (bias.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h))
        (scale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h)))
  refine ⟨st', ?_, hDstV, hOuts', hDstM, hOutPres, hFrame⟩
  clear hDstV hOuts' hDstM hOutPres hFrame hOne hPos hOuts hSrcM hAnyC
  unfold Machine.stepTask; dsimp only
  apply except_not_eq_ok hNodupB; rw [hCls]; dsimp only
  apply except_bind_eq_ok hPeComReg; apply except_bind_eq_ok hModeDec
  rw [hModeEq, show (peCommonOneSrcValue == peCommonTwoSrcValue) = false from rfl, bne_self_eq_false]
  rw [hNoOp]; dsimp only
  apply except_bind_eq_ok (checkChainReg_sound_dag hInS)
  apply except_bind_eq_ok (checkChainReg_sound_dag hBias)
  apply except_bind_eq_ok (checkChainReg_sound_dag hScale)
  exact except_ite_false_eq_ok hNotAllNone hStep

private def NeActMode (hwx : ByteArray) (info : HwxInfo) (totalTasks taskId : Nat)
    (task : DecodedTask) (st st' : ProgState) (noShift relu lut scaleVal : UInt32) : Prop :=
  (lut = 0 ∧ noShift = 1 ∧ scaleVal = fp16OneBits ∧
    ((relu = 0 ∧ Machine.stepOneSrc info task.writes Machine.neActRegs true neNorm st = .ok st') ∨
     (relu = 1 ∧ Machine.stepOneSrc info task.writes Machine.neActRegs true neRelu st = .ok st'))) ∨
  (lut = 1 ∧ relu = 0 ∧ ∃ (expPreScale : UInt16) (tbl : Machine.LutTable),
    scaleVal.toUInt16 = expPreScale ∧ Machine.neIsFiniteNorm expPreScale = true ∧
    Machine.decodeLutTableAt hwx info task.writes taskId (taskId + 1 == totalTasks) = .ok tbl ∧
    ((noShift = 1 ∧ Machine.stepOneSrc info task.writes Machine.neActLutRegs true (fun u => tbl.eval expPreScale none u false) st = .ok st') ∨
     (noShift = 0 ∧ ∃ (seW se sbW sb : UInt32) (expShift : UInt16),
      Machine.reg task.writes regNeActShiftEn "neActShiftEn" = .ok seW ∧
      decodeFieldChecked neActShiftEnLayout seW "enable" = .ok se ∧ se = 1 ∧
      Machine.reg task.writes regScalarBias "scalarBias" = .ok sbW ∧
      decodeFieldChecked scalarBiasLayout sbW "val" = .ok sb ∧
      sb.toUInt16 = expShift ∧ Machine.neIsFiniteNorm expShift = true ∧
      Machine.stepOneSrc info task.writes Machine.neActLutShiftRegs true (fun u => tbl.eval expPreScale (some expShift) u false) st = .ok st')))

private theorem stepTask_neAct_of_mode {hwx : ByteArray} {info : HwxInfo} {totalTasks taskId : Nat}
    {task : DecodedTask} {st st' : ProgState}
    {dwW pgi ncW kind wide ntW ocg opW noShift relu lut scW scaleVal : UInt32}
    (hNodup : (task.writes.map (·.byteAddr)).toList.Nodup)
    (hCls : classifyTask task = TaskKind.neAct)
    (hDwReg : Machine.reg task.writes regDwGroups "dwGroups" = .ok dwW)
    (hDwDec : decodeFieldChecked dwGroupsLayout dwW "perGroupIn" = .ok pgi) (hPgi : pgi = 1)
    (hNcReg : Machine.reg task.writes regNeCommon "neCommon" = .ok ncW)
    (hKindDec : decodeFieldChecked neCommonLayout ncW "kind" = .ok kind)
    (hWideDec : decodeFieldChecked neCommonLayout ncW "wide3x3" = .ok wide)
    (hNcOk : kind = 0 ∧ wide = 0)
    (hNtReg : Machine.reg task.writes regNeTile "neTile" = .ok ntW)
    (hOcgDec : decodeFieldChecked neTileLayout ntW "ocg" = .ok ocg) (hOcg : ocg = 0)
    (hOpReg : Machine.reg task.writes regNeOp "neOp" = .ok opW)
    (hNoShDec : decodeFieldChecked neActOpLayout opW "noShift" = .ok noShift)
    (hReluDec : decodeFieldChecked neActOpLayout opW "relu" = .ok relu)
    (hLutDec : decodeFieldChecked neActOpLayout opW "lut" = .ok lut)
    (hScReg : Machine.reg task.writes regNeScale "neScale" = .ok scW)
    (hScDec : decodeFieldChecked neScaleLayout scW "val" = .ok scaleVal)
    (hMode : NeActMode hwx info totalTasks taskId task st st' noShift relu lut scaleVal) :
    Machine.stepTask hwx info totalTasks taskId task st = .ok st' := by
  unfold Machine.stepTask; dsimp only
  apply except_not_eq_ok (decide_eq_true hNodup); rw [hCls]; dsimp only
  apply except_bind_eq_ok hDwReg; apply except_bind_eq_ok hDwDec; apply except_bne_eq_ok hPgi
  apply except_bind_eq_ok hNcReg; apply except_bind_eq_ok hKindDec; apply except_bind_eq_ok hWideDec
  apply except_ite_false_eq_ok (by rw [hNcOk.1, hNcOk.2, bne_self_eq_false, Bool.or_self])
  apply except_bind_eq_ok hNtReg; apply except_bind_eq_ok hOcgDec; apply except_bne_eq_ok hOcg
  apply except_bind_eq_ok hOpReg; apply except_bind_eq_ok hNoShDec; apply except_bind_eq_ok hReluDec; apply except_bind_eq_ok hLutDec
  rcases hMode with ⟨hLut0, hNoSh, hSc, hP⟩ | ⟨hLut1, hRelu0, _, _, hScEq, hScFin, hLutTbl, hL⟩
  · apply except_ite_false_eq_ok (by rw [hLut0, show ((0 : UInt32) == 1) = false from rfl, Bool.and_false])
    apply except_bind_eq_ok hScReg; apply except_bind_eq_ok hScDec
    rcases hP with ⟨hR0, hStep⟩ | ⟨hR1, hStep⟩
    · simp only [hLut0, hR0, beq_self_eq_true, Bool.and_self, ↓reduceIte]; exact except_bne_eq_ok hNoSh (except_bne_eq_ok hSc hStep)
    · simp only [hLut0, hR1, beq_self_eq_true, show ((1 : UInt32) == 0) = false from rfl, Bool.and_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
      exact except_bne_eq_ok hNoSh (except_bne_eq_ok hSc hStep)
  · apply except_ite_false_eq_ok (by rw [hRelu0]; rfl)
    apply except_bind_eq_ok hScReg; apply except_bind_eq_ok hScDec
    simp only [hLut1, hRelu0, hScEq, show ((1 : UInt32) == 0) = false from rfl, beq_self_eq_true, Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
    apply except_not_eq_ok hScFin; apply except_bind_eq_ok hLutTbl
    rcases hL with ⟨hNoSh, hStep⟩ | ⟨hNoSh, _, _, _, _, _, hSeR, hSeD, hSe1, hSbR, hSbD, hSbEq, hSbFin, hStep⟩
    · rw [hNoSh, beq_self_eq_true]; exact hStep
    · rw [hNoSh, show ((0 : UInt32) == 1) = false from rfl]
      apply except_bind_eq_ok hSeR; apply except_bind_eq_ok hSeD; apply except_bne_eq_ok hSe1
      apply except_bind_eq_ok hSbR; apply except_bind_eq_ok hSbD; rw [hSbEq]; exact except_not_eq_ok hSbFin hStep

/-- Shared soundness for `.neAct` tasks (copy via `.neView` or `.neAct`, `relu`, LUT, and LUT+shift),
    used by both unstripped (`BackendDag`) and H-stripped (`BackendStripDag`) validators. -/
theorem validateDagNeActTask_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {dims : TensorDims} {totalTasks taskId : Nat} {actOp : NeActOpDesc}
    {task : DecodedTask} {srcReg dst : MemRegion}
    {stages : List L2Range} {st : ProgState} {t : Tensor UInt16 dims}
    {k : UInt32 → UInt32 → UInt32 → UInt32 → Except String (MemRegion × List L2Range)}
    {k2 : UInt32 → Option UInt16 → Except String (MemRegion × List L2Range)}
    {expRelu : UInt32}
    {m1 m3 : String} {m2 m4 m6 m10 m11 m12 : UInt32 → String}
    {m5 : UInt32 → UInt32 → UInt32 → String}
    {m7 : UInt32 → UInt32 → String} {m8 m13 : UInt16 → UInt32 → String}
    {m9 : Machine.LutTable → Machine.LutTable → String}
    (hNodupB : decide (task.writes.map (·.byteAddr)).toList.Nodup = true)
    (hPos : 0 < dims.c ∧ 0 < dims.h ∧ 0 < dims.w)
    (hOpV : actOp.Valid)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg dims t)
    (hCopy : (actOp == .copy && classifyTask task == .neView) = true →
      validateDagNeViewCopy info out0 task.writes dims srcReg taskId = .ok (dst, stages))
    (hMain : (actOp == .copy && classifyTask task == .neView) = false →
      (do
        guardOk (classifyTask task == TaskKind.neAct) m1
        let dwWord ← Machine.reg task.writes regDwGroups "dwGroups"
        let perGroupIn ← decodeFieldChecked dwGroupsLayout dwWord "perGroupIn"
        guardOk (perGroupIn == 1) (m2 perGroupIn)
        let neComWord ← Machine.reg task.writes regNeCommon "neCommon"
        let kind ← decodeFieldChecked neCommonLayout neComWord "kind"
        let wide3x3 ← decodeFieldChecked neCommonLayout neComWord "wide3x3"
        guardOk (kind == 0 && wide3x3 == 0) m3
        let neTileWord ← Machine.reg task.writes regNeTile "neTile"
        let ocg ← decodeFieldChecked neTileLayout neTileWord "ocg"
        guardOk (ocg == 0) (m4 ocg)
        let neOpWord ← Machine.reg task.writes regNeOp "neOp"
        let noShift ← decodeFieldChecked neActOpLayout neOpWord "noShift"
        let relu ← decodeFieldChecked neActOpLayout neOpWord "relu"
        let lut ← decodeFieldChecked neActOpLayout neOpWord "lut"
        let neScaleWord ← Machine.reg task.writes regNeScale "neScale"
        let scaleVal ← decodeFieldChecked neScaleLayout neScaleWord "val"
        k noShift relu lut scaleVal) = .ok (dst, stages))
    (hNone : ∀ noShift relu lut scaleVal, expectedLutConfig? actOp = none →
      k noShift relu lut scaleVal = .ok (dst, stages) →
      (do
        guardOk (noShift == 1 && lut == 0 && relu == expRelu) (m5 noShift lut relu)
        guardOk (scaleVal == fp16OneBits) (m6 scaleVal)
        validateDagOneSrc info out0 task.writes Machine.neActRegs true dims srcReg taskId) = .ok (dst, stages))
    (hLut : ∀ noShift relu lut scaleVal expTbl expPreScale expShift?,
      expectedLutConfig? actOp = some (expTbl, expPreScale, expShift?) →
      k noShift relu lut scaleVal = .ok (dst, stages) →
      (do
        guardOk (lut == 1 && relu == 0) (m7 lut relu)
        guardOk (scaleVal.toUInt16 == expPreScale && Machine.neIsFiniteNorm expPreScale) (m8 expPreScale scaleVal)
        let tbl ← Machine.decodeLutTableAt hwx info task.writes taskId (taskId + 1 == totalTasks)
        guardOk (tbl == expTbl) (m9 tbl expTbl)
        k2 noShift expShift?) = .ok (dst, stages))
    (hLutNone : ∀ noShift, k2 noShift none = .ok (dst, stages) →
      (do
        guardOk (noShift == 1) (m10 noShift)
        validateDagOneSrc info out0 task.writes Machine.neActLutRegs true dims srcReg taskId) = .ok (dst, stages))
    (hLutShift : ∀ noShift expShift, k2 noShift (some expShift) = .ok (dst, stages) →
      (do
        guardOk (noShift == 0) (m11 noShift)
        let shiftEnWord ← Machine.reg task.writes regNeActShiftEn "neActShiftEn"
        let shiftEn ← decodeFieldChecked neActShiftEnLayout shiftEnWord "enable"
        guardOk (shiftEn == 1) (m12 shiftEn)
        let sbWord ← Machine.reg task.writes regScalarBias "scalarBias"
        let sbVal ← decodeFieldChecked scalarBiasLayout sbWord "val"
        guardOk (sbVal.toUInt16 == expShift && Machine.neIsFiniteNorm expShift) (m13 expShift sbVal)
        validateDagOneSrc info out0 task.writes Machine.neActLutShiftRegs true dims srcReg taskId) = .ok (dst, stages))
    (hReluVal : (actOp = .copy → expRelu = 0) ∧ (actOp = .relu → expRelu = 1)) :
    ∃ st',
      Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      RegionValid dst dims ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst dims (fun ch r col => actOp.eval (t ch r col)) ∧
      OutputsPreservedOutside out0 dst dims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst dims liveReg liveD = true →
        (liveReg.target = .l2 → ∀ r ∈ stages,
          r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  cases hCV : (actOp == .copy && classifyTask task == .neView) with
  | true =>
    have hBody := hCopy hCV
    simp only [Bool.and_eq_true] at hCV
    have hActCopy : actOp = .copy := by
      cases actOp <;> first | rfl | exact absurd hCV.1 Bool.false_ne_true
    subst hActCopy
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNeViewCopy_sound hPos hOuts hSrcM hBody
    have hClsV := taskKind_eq_of_beq hCV.2
    exact ⟨st', by rw [stepTask_of_nodup hNodupB, hClsV]; exact hStep, hDstV, hOuts', hDstM, hOutPres, hFrame⟩
  | false =>
    have hBody := hMain hCV; clear hCopy hMain hCV
    refine eguardKind hBody fun hCls hB1 =>
      ebind2 hB1 fun _ _ hDwReg hDwDec hB2 =>
      eguardBeq hB2 fun hPgi hB3 =>
      ebind3 hB3 fun _ _ _ hNcReg hKindDec hWideDec hB4 =>
      eguard hB4 fun hNcOk hB5 =>
      ebind2 hB5 fun _ _ hNtReg hOcgDec hB6 =>
      eguardBeq hB6 fun hOcg hB7 =>
      ebind6 hB7 fun _ noShift relu lut _ scaleVal hOpReg hNoShDec hReluDec hLutDec hScReg hScDec hK => ?_
    clear hBody hB1 hB2 hB3 hB4 hB5 hB6 hB7
    simp only [Bool.and_eq_true, beq_iff_eq] at hNcOk
    obtain ⟨st', hDstV, hOuts', hDstM, hOutPres, hFrame, hMode⟩ :
        ∃ st', RegionValid dst dims ∧ (∃ y', st'.outputs = #[(out0, y')]) ∧
          RegionMatches st' dst dims (fun ch r col => actOp.eval (t ch r col)) ∧
          OutputsPreservedOutside out0 dst dims st st' ∧ FramePred dst dims stages st st' ∧
          NeActMode hwx info totalTasks taskId task st st' noShift relu lut scaleVal := by
      cases hExp : expectedLutConfig? actOp with
      | none =>
        have hB := hNone _ _ _ _ hExp hK; clear hNone hLut hLutNone hLutShift hK
        refine eguard hB fun hBits hB1 => eguardBeq hB1 fun hSc hOne => ?_; clear hB hB1
        simp only [Bool.and_eq_true, beq_iff_eq] at hBits; rcases hBits with ⟨⟨hNoSh, hLut0⟩, hReluEq⟩
        cases hop : actOp with
        | copy =>
          obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ := validateDagOneSrc_sound hPos hOuts hSrcM hOne neNorm
          exact ⟨st', hDstV, hOuts', hDstM, hOutPres, hFrame, Or.inl ⟨hLut0, hNoSh, hSc, Or.inl ⟨hReluEq.trans (hReluVal.1 hop), hStep⟩⟩⟩
        | relu =>
          obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ := validateDagOneSrc_sound hPos hOuts hSrcM hOne neRelu
          exact ⟨st', hDstV, hOuts', hDstM, hOutPres, hFrame, Or.inl ⟨hLut0, hNoSh, hSc, Or.inr ⟨hReluEq.trans (hReluVal.2 hop), hStep⟩⟩⟩
        | relu6 | clip _ _ | abs | sign | threshold _ | thresholdedRelu _ | clampMax _ | clampMin _
        | generalLut _ _ _ => rw [hop] at hExp; cases hExp
      | some cfg =>
        rcases cfg with ⟨expTbl, expPreScale, expShift?⟩
        have hB := hLut _ _ _ _ expTbl expPreScale expShift? hExp hK; clear hNone hLut hK hReluVal
        refine eguard hB fun hBits hB1 => eguard hB1 fun hSc hB2 =>
          ebind hB2 fun tbl hLutTbl hB3 => eguardBeq hB3 fun hTblEq hK2 => ?_
        clear hB hB1 hB2 hB3; subst hTblEq
        simp only [Bool.and_eq_true, beq_iff_eq] at hBits hSc; rcases hBits with ⟨hLut1, hRelu0⟩; rcases hSc with ⟨hScEq, hScFin⟩
        cases hSh : expShift? with
        | none =>
          refine eguardBeq (hLutNone _ (hSh ▸ hK2)) fun hNoSh hOne => ?_; clear hLutNone hLutShift hK2
          obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ := validateDagOneSrc_sound hPos hOuts hSrcM hOne (fun u => tbl.eval expPreScale none u false)
          rw [show (fun ch r col => tbl.eval expPreScale none (t ch r col) false) = _ from funext fun ch => funext fun r => funext fun col => lutTable_eval_eq_op hOpV (hSh ▸ hExp) (t ch r col)] at hDstM
          exact ⟨st', hDstV, hOuts', hDstM, hOutPres, hFrame, Or.inr ⟨hLut1, hRelu0, expPreScale, tbl, hScEq, hScFin, hLutTbl, Or.inl ⟨hNoSh, hStep⟩⟩⟩
        | some expShift =>
          have hB := hLutShift _ expShift (hSh ▸ hK2); clear hLutNone hLutShift hK2
          refine eguardBeq hB fun hNoSh hB1 => ebind2 hB1 fun _ _ hSeR hSeD hB2 => eguardBeq hB2 fun hSe1 hB3 =>
            ebind2 hB3 fun _ _ hSbR hSbD hB4 => eguard hB4 fun hSb hOne => ?_; clear hB hB1 hB2 hB3 hB4
          simp only [Bool.and_eq_true, beq_iff_eq] at hSb; rcases hSb with ⟨hSbEq, hSbFin⟩
          obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ := validateDagOneSrc_sound hPos hOuts hSrcM hOne (fun u => tbl.eval expPreScale (some expShift) u false)
          rw [show (fun ch r col => tbl.eval expPreScale (some expShift) (t ch r col) false) = _ from funext fun ch => funext fun r => funext fun col => lutTable_eval_eq_op hOpV (hSh ▸ hExp) (t ch r col)] at hDstM
          exact ⟨st', hDstV, hOuts', hDstM, hOutPres, hFrame, Or.inr ⟨hLut1, hRelu0, expPreScale, tbl, hScEq, hScFin, hLutTbl, Or.inr ⟨hNoSh, _, _, _, _, expShift, hSeR, hSeD, hSe1, hSbR, hSbD, hSbEq, hSbFin, hStep⟩⟩⟩
    exact ⟨st', stepTask_neAct_of_mode (of_decide_eq_true hNodupB) hCls hDwReg hDwDec hPgi hNcReg hKindDec hWideDec hNcOk hNtReg hOcgDec hOcg hOpReg hNoShDec hReluDec hLutDec hScReg hScDec hMode, hDstV, hOuts', hDstM, hOutPres, hFrame⟩

/-- Shared soundness for `.binary` PE two-source tasks (used by both unstripped and H-stripped validators). -/
theorem validateDagTwoSrcTask_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {dx dz dout : TensorDims} {binOp : PeBinOp} {rev : Bool}
    {totalTasks taskId : Nat} {task : DecodedTask}
    {xReg zReg dst : MemRegion} {stages : List L2Range} {st : ProgState}
    {tx : Tensor UInt16 dx} {tz : Tensor UInt16 dz}
    {m1 : String} {m2 : UInt32 → String}
    (hNodupB : decide (task.writes.map (·.byteAddr)).toList.Nodup = true)
    (hOutPos : 0 < dout.c ∧ 0 < dout.h ∧ 0 < dout.w)
    (hbx : BcastValid dx dout) (hbz : BcastValid dz dout)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hxM : RegionMatches st xReg dx tx) (hzM : RegionMatches st zReg dz tz)
    (hBody :
      (do
        guardOk (classifyTask task == TaskKind.peOp) m1
        let peComW ← Machine.reg task.writes regPeCommon "peCommon"
        let mode ← decodeFieldChecked peCommonLayout peComW "mode"
        guardOk (mode == peCommonTwoSrcValue) (m2 mode)
        validateDagTwoSrc info out0 task.writes binOp rev dx dz dout xReg zReg taskId) = .ok (dst, stages)) :
    ∃ st',
      Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      RegionValid dst dout ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst dout (fun ch r col =>
        let a := tx.bget hbx ch r col; let b := tz.bget hbz ch r col
        if rev then peF16Binary (peBinOpToMachine binOp) b a
        else peF16Binary (peBinOpToMachine binOp) a b) ∧
      OutputsPreservedOutside out0 dst dout st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst dout liveReg liveD = true →
        (liveReg.target = .l2 → ∀ r ∈ stages,
          r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  refine eguardKind hBody fun hCls hB1 =>
    ebind2 hB1 fun _ _ hPeComReg hModeDec hB2 =>
    eguardBeq hB2 fun hModeEq hTwo => ?_
  clear hBody hB1 hB2
  obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
    validateDagTwoSrc_sound hOutPos hbx hbz hOuts hxM hzM hTwo
  refine ⟨st', ?_, hDstV, hOuts', hDstM, hOutPres, hFrame⟩
  clear hDstV hOuts' hDstM hOutPres hFrame hTwo hOutPos hbx hbz hOuts hxM hzM
  unfold Machine.stepTask; dsimp only
  apply except_not_eq_ok hNodupB; rw [hCls]; dsimp only
  apply except_bind_eq_ok hPeComReg; apply except_bind_eq_ok hModeDec
  rw [hModeEq, beq_self_eq_true]; exact hStep

private inductive DagNodeTaskPost (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface)
    (totalTasks taskId : Nat) (sEnv : List (ValueId × TensorDims)) (vEnv : DagEnv)
    (nd : DagAneNode) (task : DecodedTask) (dst : MemRegion) (stages : List L2Range)
    (st : ProgState) : Prop where
  | mk (outT : Tensor UInt16 nd.outDims) (st' : ProgState)
      (hFreshS : lookupShape sEnv nd.outId = none)
      (hEval : evalDagNode vEnv nd = some ((nd.outId, ⟨nd.outDims, outT⟩) :: vEnv))
      (hStep : Machine.stepTask hwx info totalTasks taskId task st = .ok st')
      (hDstV : RegionValid dst nd.outDims) (hOuts' : ∃ y, st'.outputs = #[(out0, y)])
      (hDstM : RegionMatches st' dst nd.outDims outT) (hNorm : TensorNormed nd.outDims outT)
      (hOutPres : OutputsPreservedOutside out0 dst nd.outDims st st')
      (hFrame : FramePred dst nd.outDims stages st st')

section NodeTask
variable {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks taskId : Nat}
  {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv} {nd : DagAneNode} {task : DecodedTask}
  {dst : MemRegion} {stages : List L2Range} {st : ProgState}

private theorem mkNodePost {outT : Tensor UInt16 nd.outDims}
    (hFreshS : lookupShape sEnv nd.outId = none)
    (hEval : evalDagNode vEnv nd = some ((nd.outId, ⟨nd.outDims, outT⟩) :: vEnv))
    (hNorm : TensorNormed nd.outDims outT)
    (hCore : ∃ st', Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      RegionValid dst nd.outDims ∧ (∃ y, st'.outputs = #[(out0, y)]) ∧
      RegionMatches st' dst nd.outDims outT ∧ OutputsPreservedOutside out0 dst nd.outDims st st' ∧ FramePred dst nd.outDims stages st st') :
    DagNodeTaskPost hwx info out0 totalTasks taskId sEnv vEnv nd task dst stages st := by
  rcases hCore with ⟨st', hS, hV, hO, hM, hP, hF⟩; exact ⟨outT, st', hFreshS, hEval, hS, hV, hO, hM, hNorm, hP, hF⟩

private theorem mkKindPost {outT : Tensor UInt16 nd.outDims} {stepM : Except String ProgState}
    (hFreshS : lookupShape sEnv nd.outId = none)
    (hEval : evalDagNode vEnv nd = some ((nd.outId, ⟨nd.outDims, outT⟩) :: vEnv))
    (hNorm : TensorNormed nd.outDims outT) (hStepEq : Machine.stepTask hwx info totalTasks taskId task st = stepM)
    (hCore : RegionValid dst nd.outDims ∧ ∃ st', stepM = .ok st' ∧ (∃ y, st'.outputs = #[(out0, y)]) ∧
      RegionMatches st' dst nd.outDims outT ∧ OutputsPreservedOutside out0 dst nd.outDims st st' ∧ FramePred dst nd.outDims stages st st') :
    DagNodeTaskPost hwx info out0 totalTasks taskId sEnv vEnv nd task dst stages st := by
  rcases hCore with ⟨hV, st', hS, hO, hM, hP, hF⟩; exact ⟨outT, st', hFreshS, hEval, hStepEq.trans hS, hV, hO, hM, hNorm, hP, hF⟩

private theorem mkKindPostN {outT : Tensor UInt16 nd.outDims} {stepM : Except String ProgState}
    (hFreshS : lookupShape sEnv nd.outId = none)
    (hEval : evalDagNode vEnv nd = some ((nd.outId, ⟨nd.outDims, outT⟩) :: vEnv))
    (hStepEq : Machine.stepTask hwx info totalTasks taskId task st = stepM)
    (hCore : RegionValid dst nd.outDims ∧ TensorNormed nd.outDims outT ∧ ∃ st', stepM = .ok st' ∧ (∃ y, st'.outputs = #[(out0, y)]) ∧
      RegionMatches st' dst nd.outDims outT ∧ OutputsPreservedOutside out0 dst nd.outDims st st' ∧ FramePred dst nd.outDims stages st st') :
    DagNodeTaskPost hwx info out0 totalTasks taskId sEnv vEnv nd task dst stages st := by
  rcases hCore with ⟨hV, hN, st', hS, hO, hM, hP, hF⟩; exact ⟨outT, st', hFreshS, hEval, hStepEq.trans hS, hV, hO, hM, hN, hP, hF⟩

private theorem validateDagNodeTask_sound {loc : LiveLocMap}
    (hNodup : (task.writes.map (·.byteAddr)).toList.Nodup) (hNdV : nd.Valid sEnv)
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hBody : validateDagNodeTask hwx info out0 totalTasks taskId nd task loc = .ok (dst, stages)) :
    DagNodeTaskPost hwx info out0 totalTasks taskId sEnv vEnv nd task dst stages st := by
  have hNodupB := decide_eq_true hNodup
  cases nd with
  | unary inId outId dims op =>
    dsimp only [validateDagNodeTask] at hBody
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, hOpV⟩
    refine ebindLive hInv hBody fun srcReg _ _ _ t htLookup hSrcM _ hBody2 => ?_; clear hBody
    refine mkNodePost hFreshS (by simp only [evalDagNode, htLookup, ↓reduceDIte]; rfl)
      (fun ch r col => neNorm_evalDagUnaryOp hOpV (t ch r col)) ?_
    cases op with
    | peAbs => exact validateDagPeOpTask_sound (Or.inl ⟨rfl, rfl⟩) hNodupB ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hBody2
    | peSquare => exact validateDagPeOpTask_sound (Or.inr ⟨rfl, rfl⟩) hNodupB ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hBody2
    | peChain _ _ _ => exact validateDagPeChainTask_sound hNodupB ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hBody2
    | neAct _ =>
      exact validateDagNeActTask_sound (dims := dims) hNodupB ⟨hc0, hh0, hw0⟩ hOpV hInv.1 hSrcM
        (fun hCV => by simpa only [hCV, ↓reduceIte] using hBody2)
        (fun hCV => by simpa only [hCV, Bool.false_eq_true, ↓reduceIte] using hBody2)
        (fun _ _ _ _ hE hK => by simp only [hE] at hK; exact hK)
        (fun _ _ _ _ _ _ _ hE hK => by simp only [hE] at hK; exact hK)
        (fun _ hK => hK) (fun _ _ hK => hK) ⟨by rintro rfl; rfl, by rintro rfl; rfl⟩
  | binary xId zId outId xDims zDims outDims binOp rev =>
    dsimp only [validateDagNodeTask] at hBody
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, houtEq, hbx, hbz⟩
    refine ebindLive2 hInv hBody (fun _ _ => of_decide_eq_true) fun xReg zReg _ _ _ _ _ _ tx tz htxLu htzLu hxM hzM hBody3 => ?_; clear hBody
    exact mkNodePost hFreshS
      (by dsimp only [evalDagNode]; rw [htxLu, htzLu]; dsimp only
          rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl, houtEq⟩), dite_eq_left_of_eq_true (eq_true ⟨hbx, hbz⟩)]; rfl)
      (fun _ _ _ => by dsimp only; cases rev <;> exact neNorm_peF16Binary _ _ _)
      (validateDagTwoSrcTask_sound hNodupB ⟨hc0, hh0, hw0⟩ hbx hbz hInv.1 hxM hzM hBody3)
  | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
    dsimp only [validateDagNodeTask] at hBody
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, _, _, _, _, hSy, hSx, _, _, _, _, _, _, hDwC, _, _, _, _, hActV, hEffSome⟩
    refine ebindLive hInv hBody fun srcReg _ _ _ t htLu hSrcM _ hB2 => eguardKind hB2 fun hCls hConv => ?_; clear hBody hB2
    cases hEff : effectiveConvBias? (outDims.c * (hx * vy)) bias? act with
    | none => rw [hEff] at hEffSome; cases hEffSome
    | some effBias? =>
      exact mkKindPost hFreshS (by simp only [evalDagNode, htLu, hEff, ↓reduceDIte]; rfl)
        (fun _ _ _ => neNorm_convActDesc hActV (neNorm_q15ToFp16 _)) (by rw [stepTask_of_nodup hNodupB, hCls])
        (validateDagNeConv_sound ⟨hc0, hh0, hw0⟩ hSy hSx hDwC hActV hEff hInv.1 hSrcM hConv)
  | neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act =>
    dsimp only [validateDagNodeTask] at hBody
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, _, _, _, _, hBiasOk, hActV, _⟩
    refine ebindLive hInv hBody fun srcReg _ _ _ t htLu hSrcM _ hB2 => eguardKind hB2 fun hCls hConv => ?_; clear hBody hB2
    obtain ⟨outT, hEvalQ⟩ := evalNeConvQuantTensor_isSome (inDims := inDims) (outDims := outDims) (kh := kh) (kw := kw) (pt := pt) (pl := pl) (act := act) hBiasOk t
    exact mkKindPost hFreshS (by simp only [evalDagNode, htLu, hEvalQ, ↓reduceDIte]; rfl)
      (neNorm_evalNeConvQuantTensor hActV hEvalQ) (by rw [stepTask_of_nodup hNodupB, hCls])
      (validateDagNeConvQuant_sound ⟨hc0, hh0, hw0⟩ hActV hEvalQ hInv.1 hSrcM hConv)
  | pePool inId outId inDims outDims kh kw sy sx pt pl kind =>
    dsimp only [validateDagNodeTask] at hBody
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, hCC, _, _, _, _, _, _, hPt, hPl⟩
    refine ebindLive hInv hBody fun srcReg _ _ _ t htLu hSrcM _ hB2 => eguardKind hB2 fun hCls hPool => ?_; clear hBody hB2
    exact mkKindPost hFreshS (by simp only [evalDagNode, htLu, ↓reduceDIte]; rfl)
      (fun _ _ _ => neNorm_evalPePoolPixel _ _ _ _ _ _ _ _ _ _ _ _ _) (by rw [stepTask_of_nodup hNodupB, hCls])
      (validateDagPePool_sound ⟨hc0, hh0, hw0⟩ hCC hPt hPl hInv.1 hSrcM hPool)
  | nePool inId outId inDims outDims kh kw sy sx pt pl kind =>
    dsimp only [validateDagNodeTask] at hBody
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, hCC, _, _, _, _, _, _, hPt, hPl⟩
    refine ebindLive hInv hBody fun srcReg _ _ _ t htLu hSrcM _ hB2 => eguardKind hB2 fun hCls hPool => ?_; clear hBody hB2
    exact mkKindPost hFreshS (by simp only [evalDagNode, htLu, ↓reduceDIte]; rfl)
      (fun _ _ _ => neNorm_evalNePoolPixel _ _ _ _ _ _ _ _ _ _ _ _ _) (by rw [stepTask_of_nodup hNodupB, hCls])
      (validateDagNePool_sound ⟨hc0, hh0, hw0⟩ hCC hPt hPl hInv.1 hSrcM hPool)
  | peReduce inId outId inDims outDims rc rh kind =>
    dsimp only [validateDagNodeTask] at hBody
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, hic0, hih0, hiw0, _⟩
    refine ebindLive hInv hBody fun srcReg _ _ _ t htLu hSrcM _ hB2 => eguardKind hB2 fun hCls hRed => ?_; clear hBody hB2
    exact mkKindPost hFreshS (by simp only [evalDagNode, htLu, ↓reduceDIte]; rfl)
      (fun _ _ _ => neNorm_evalPeReduceCell _ _ _ _ _) (by rw [stepTask_of_nodup hNodupB, hCls])
      (validateDagPeReduce_sound ⟨hic0, hih0, hiw0⟩ ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hRed)
  | neChannelReduce inId outId inDims outDims kind =>
    dsimp only [validateDagNodeTask] at hBody
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _⟩
    refine ebindLive hInv hBody fun srcReg _ _ _ t htLu hSrcM _ hB2 => eguardKind hB2 fun hCls hRed => ?_; clear hBody hB2
    exact mkKindPost hFreshS (by simp only [evalDagNode, htLu, ↓reduceDIte]; rfl)
      (fun _ _ _ => neNorm_evalNeChannelReducePixel _ _ _ _ _) (by rw [stepTask_of_nodup hNodupB, hCls])
      (validateDagNeChannelReduce_sound ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hRed)
  | reshape inId outId inDims outDims applyNorm =>
    dsimp only [validateDagNodeTask] at hBody
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, hic0, hih0, hiw0, hCount⟩
    refine ebindLive hInv hBody fun srcReg _ _ _ t htLu hSrcM hSrcN hB2 => ?_; clear hBody
    obtain ⟨hNormReq, hB3⟩ : (applyNorm = false → TensorNormed inDims t) ∧
        (guardOk (classifyTask task == TaskKind.neView) s!"DAG validator (task {taskId}): expected NE view task for reshape" >>= fun _ =>
          validateDagReshape info out0 task.writes inDims outDims srcReg taskId) = .ok (dst, stages) := by
      cases applyNorm with | true => exact ⟨Bool.noConfusion, hB2⟩ | false => exact eguard hB2 fun hN hR => ⟨fun _ => hSrcN hN, hR⟩
    refine eguardKind hB3 fun hCls hResh => ?_; clear hB2 hB3
    exact mkKindPostN hFreshS
      (by dsimp only [evalDagNode]; rw [htLu]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, hic0, hih0, hiw0, hCount⟩)]; rfl)
      (by rw [stepTask_of_nodup hNodupB, hCls])
      (validateDagReshape_sound (applyNorm := applyNorm) ⟨hic0, hih0, hiw0⟩ ⟨hc0, hh0, hw0⟩ hCount hNormReq hInv.1 hSrcM hResh)
  | transpose inId outId inDims outDims perm =>
    dsimp only [validateDagNodeTask] at hBody
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, hic0, hih0, hiw0, _⟩
    refine ebindLive hInv hBody fun srcReg _ _ _ t htLu hSrcM hSrcN hB2 =>
      eguard hB2 fun hNormOk hB3 => eguardKind hB3 fun hCls hTr => ?_; clear hBody hB2 hB3
    obtain ⟨hDstV, hOutN, st', hStep, hOuts', hDstM, hOutPres, hFrameS⟩ :=
      validateDagTranspose_sound ⟨hic0, hih0, hiw0⟩ ⟨hc0, hh0, hw0⟩ (hSrcN hNormOk) hInv.1 hSrcM hTr
    exact mkKindPostN hFreshS (by simp only [evalDagNode, htLu, ↓reduceDIte]; rfl) (by rw [stepTask_of_nodup hNodupB, hCls])
      ⟨hDstV, hOutN, st', hStep, hOuts', hDstM, hOutPres,
        fun lr ld lt hLV hLM hD hSt => hFrameS lr ld lt hLV hLM (by dsimp only [DagAneNode.outDims] at hD; unfold regionDisjointFromStridedWrite; rw [hD]; rfl) hSt⟩
  | matmulTr inId outId heads rows cols =>
    dsimp only [validateDagNodeTask] at hBody
    rcases hNdV with ⟨hHPos, hRPos, hCPos, hFreshS, _⟩
    refine ebindLive hInv hBody fun srcReg _ _ _ t htLu hSrcM _ hB2 => eguardKind hB2 fun hCls hMt => ?_; clear hBody hB2
    exact mkKindPostN hFreshS
      (by dsimp only [evalDagNode]; rw [htLu]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, hHPos, hRPos, hCPos⟩)]; rfl)
      (by rw [stepTask_of_nodup hNodupB, hCls])
      (validateDagMatmulTr_sound ⟨hHPos, hRPos, hCPos⟩ hInv.1 hSrcM hMt)
  | neMatmul aId bId outId heads m k n m0 totalM scaleBits =>
    dsimp only [validateDagNodeTask] at hBody
    rcases hNdV with ⟨hHPos, hm1, _, hKPos, hNPos, _, _, hFreshS, _, _⟩
    have hmPos : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one hm1
    refine eguard hBody fun hSingleB hBody0 => ?_; clear hBody
    simp only [Bool.and_eq_true, beq_iff_eq] at hSingleB; rcases hSingleB with ⟨hmEq, hm0Eq⟩; subst totalM m0
    refine ebindLive2 hInv hBody0 (fun _ _ => of_decide_eq_true) fun aReg bReg _ _ _ _ _ _ ta tb htaLu htbLu hAM hBM hB3 =>
      eguardKind hB3 fun hCls hMm => ?_; clear hBody0 hB3
    refine mkKindPostN hFreshS ?_ (by rw [stepTask_of_nodup hNodupB, hCls])
      (validateDagNeMatmulSingle_sound ⟨hHPos, hmPos, hKPos, hNPos⟩ hInv.1 hAM hBM hMm)
    dsimp only [evalDagNode]; rw [htaLu, htbLu]; dsimp only
    rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl, hHPos, hmPos, Nat.le_of_eq (Nat.zero_add m)⟩)]
    apply congrArg Option.some; apply congrArg (· :: vEnv); apply congrArg (Prod.mk outId); apply congrArg (Sigma.mk _); funext outCh _ ni
    apply congr (congrArg (evalNeMatmulCell k scaleBits) _) _
    · funext ki; by_cases hki : ki < k <;> simp only [hki, ↓reduceDIte, Nat.zero_add]
    · funext ki; by_cases hki : ki < k <;> simp only [hki, ↓reduceDIte, Fin.eta]
  | constAnchor inId outId inDims =>
    dsimp only [validateDagNodeTask] at hBody
    rcases hNdV with ⟨hic0, hih0, hiw0, hFreshS, _⟩
    refine ebindLive hInv hBody fun srcReg _ _ _ t htLu hSrcM _ hB2 => eguardKind hB2 fun hCls hView => ?_; clear hBody hB2
    have hSrcM1 : RegionMatches st srcReg { c := 1, h := 1, w := 1 } (fun _ _ _ => t ⟨0, hic0⟩ ⟨0, hih0⟩ ⟨0, hiw0⟩) := by
      rcases hSrcM with ⟨buf, hRd, hElems⟩
      exact ⟨buf, hRd, fun ch r col => by rw [Nat.lt_one_iff.mp ch.isLt, Nat.lt_one_iff.mp r.isLt, Nat.lt_one_iff.mp col.isLt]; exact hElems ⟨0, hic0⟩ ⟨0, hih0⟩ ⟨0, hiw0⟩⟩
    exact mkKindPost hFreshS
      (by dsimp only [evalDagNode]; rw [htLu]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, hic0, hih0, hiw0⟩)]; rfl)
      (fun _ _ _ => neNorm_neNorm _) (by rw [stepTask_of_nodup hNodupB, hCls])
      (validateDagNeViewCopy_sound ⟨Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one⟩ hInv.1 hSrcM1 hView)
  | slice4D inId outId inDims outDims c0 h0 w0 cStep hStep =>
    dsimp only [validateDagNodeTask] at hBody
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, _, _, _, _, _, hCBound, hHBound, hWBound⟩
    refine ebindLive hInv hBody fun srcReg _ _ _ t htLu hSrcM hSrcN hB2 =>
      eguard hB2 fun hNormOk hB3 => ebind2 hB3 fun _ _ _ _ hB5 =>
      eguard hB5 fun hCanonEq hB6 => eguardKind hB6 fun hCls hView => ?_; clear hBody hB2 hB3 hB5 hB6
    let outT : Tensor UInt16 outDims := fun ch r col =>
      t ⟨c0 + ch.val * cStep, add_mul_lt_of_pred_lt ch.isLt hCBound⟩
        ⟨h0 + r.val * hStep, add_mul_lt_of_pred_lt r.isLt hHBound⟩ ⟨w0 + col.val, add_lt_of_lt_bound col.isLt hWBound⟩
    let sliceSrcReg : MemRegion := ⟨srcReg.target, ⟨.chw, srcReg.port.base + c0 * surfPlane inDims + h0 * surfRow inDims + 2 * w0,
      cStep * surfPlane inDims, hStep * surfRow inDims⟩⟩
    have hSliceSrcM : RegionMatches st sliceSrcReg outDims outT := by
      rcases hSrcM with ⟨buf, hRd, hElems⟩
      refine ⟨buf, hRd, fun ch r col => ?_⟩
      have hOffEq : sliceSrcReg.port.offset ch.val r.val col.val =
          srcReg.port.offset (c0 + ch.val * cStep) (h0 + r.val * hStep) (w0 + col.val) := by
        rw [memRegionEquiv_offset hCanonEq (add_mul_lt_of_pred_lt ch.isLt hCBound) (add_mul_lt_of_pred_lt r.isLt hHBound) (x := w0 + col.val)]
        simp only [sliceSrcReg, MemPort.offset, Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
        rw [Nat.add_left_comm (2 * w0) (ch.val * (cStep * surfPlane inDims)),
            Nat.add_left_comm (h0 * surfRow inDims) (ch.val * (cStep * surfPlane inDims)),
            Nat.add_left_comm (2 * w0) (r.val * (hStep * surfRow inDims))]
      rw [hOffEq]; exact hElems ⟨c0 + ch.val * cStep, add_mul_lt_of_pred_lt ch.isLt hCBound⟩
        ⟨h0 + r.val * hStep, add_mul_lt_of_pred_lt r.isLt hHBound⟩ ⟨w0 + col.val, add_lt_of_lt_bound col.isLt hWBound⟩
    obtain ⟨hDstV, st', hStepNe, hOuts', hDstM, hOutPres, hFrame⟩ := validateDagNeViewCopy_sound ⟨hc0, hh0, hw0⟩ hInv.1 hSliceSrcM hView
    have hOutNorm : TensorNormed outDims outT := fun _ _ _ => hSrcN hNormOk _ _ _
    rw [show (fun ch r col => neNorm (outT ch r col)) = outT from funext fun ch => funext fun r => funext fun col => hOutNorm ch r col] at hDstM
    exact ⟨outT, st', hFreshS,
      by dsimp only [evalDagNode]; rw [htLu]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, hCBound, hHBound, hWBound⟩)]; rfl,
      by rw [stepTask_of_nodup hNodupB, hCls]; exact hStepNe, hDstV, hOuts', hDstM, hOutNorm, hOutPres, hFrame⟩
  | cSlice _ _ _ _ _ | cConcat _ _ _ _ | hwConcat _ _ _ _ _ | matmulJoin _ _ _ _ _ _ =>
    dsimp only [validateDagNodeTask] at hBody; cases hBody

end NodeTask

private theorem validateDagStep_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks : Nat} {lastUse : ValueId → Nat} {nodeIdx taskId : Nat}
    {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {nd : DagAneNode} {task : DecodedTask} {loc loc' : LiveLocMap} {st : ProgState}
    {forbidOutputSurf : Bool}
    (hNdV : nd.Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hVal : validateDagStep hwx info out0 totalTasks lastUse nodeIdx taskId nd task loc
      forbidOutputSurf = .ok loc') :
    ∃ vEnv' st', evalDagNode vEnv nd = some vEnv' ∧
      Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      (∀ k, (lookupDagVal vEnv' k).isSome = (lookupShape ((nd.outId, nd.outDims) :: sEnv) k).isSome) ∧
      LiveStateMatch out0 vEnv' loc' st' ∧
      st'.inputs = st.inputs ∧
      (forbidOutputSurf = true → st'.outputs = st.outputs) := by
  unfold validateDagStep at hVal
  refine eguard hVal fun hNodupB h1 => ebindPair h1 fun dst stages hBody hTail0 =>
    eguardForbid hTail0 fun hNoOutF hTail => ebindDisj hTail fun hDisjAll hStageAll hPure => ?_
  cases hPure; clear hVal h1 hTail0 hTail
  rcases validateDagNodeTask_sound (of_decide_eq_true hNodupB) hNdV hInv hBody with
    ⟨outT, st', hFreshS, hEval, hStep, hDstV, hOuts', hDstM, hNorm, hOutPres, hFrame⟩
  exact ⟨_, st', hEval, hStep, domExt_cons hDom nd.outId nd.outDims outT,
    liveStateMatch_after_step hInv (lookupDagVal_none_of_shape_none hDom hFreshS)
      hOuts' hDstV hDstM (fun _ => hNorm) hFrame hDisjAll hStageAll,
    hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩

theorem runTasksFrom_append_dag (hwx : ByteArray) (info : HwxInfo) (totalTasks : Nat) :
    ∀ (start : Nat) (ts1 ts2 : List DecodedTask) (st : ProgState),
      Machine.runTasksFrom hwx info totalTasks start (ts1 ++ ts2) st =
      (Machine.runTasksFrom hwx info totalTasks start ts1 st >>=
        Machine.runTasksFrom hwx info totalTasks (start + ts1.length) ts2) := by
  intro start ts1
  induction ts1 generalizing start with
  | nil => intro ts2 st; rfl
  | cons t ts1 ih =>
    intro ts2 st
    simp only [List.cons_append, Machine.runTasksFrom, bind, Except.bind]
    cases Machine.stepTask hwx info totalTasks start t st with
    | error _ => rfl
    | ok st' => rw [add_len_cons]; exact ih (start + 1) ts2 st'

private theorem validateDagCSliceSubview_sound
    {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st : ProgState}
    {inId : ValueId} {inDims outDims : TensorDims} {cStart taskId : Nat}
    {subReg : MemRegion} {srcNorm : Bool}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hH : outDims.h = inDims.h) (hW : outDims.w = inDims.w) (hCB : cStart + outDims.c ≤ inDims.c)
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hVal : validateDagCSliceSubview loc inId inDims outDims cStart taskId = .ok (subReg, srcNorm)) :
    RegionValid subReg outDims ∧
    ∃ t : Tensor UInt16 inDims, lookupDagVal vEnv inId = some ⟨inDims, t⟩ ∧
      let outT : Tensor UInt16 outDims := fun ch r col =>
        t ⟨cStart + ch.val, add_lt_of_lt_bound ch.isLt hCB⟩ ⟨r.val, hH ▸ r.isLt⟩ ⟨col.val, hW ▸ col.isLt⟩
      RegionMatches st subReg outDims outT ∧
      (srcNorm = true → TensorNormed outDims outT) := by
  unfold validateDagCSliceSubview at hVal; dsimp only at hVal
  refine ebindLive hInv hVal fun srcReg srcNorm' _ hSrcV t htLookup hSrcM hSrcN hV2 =>
    eguardLayout hV2 fun hLay hV3 => ebind hV3 fun _ _ hV4 => eguard hV4 fun hCanonEq hPure => ?_
  cases hPure; clear hVal hV2 hV3 hV4
  have hp64 : surfPlane inDims % 64 = 0 := surfPlane_dvd_64 inDims
  have hSubV : RegionValid
      { target := srcReg.target
        port := { layout := .chw, base := srcReg.port.base + cStart * surfPlane inDims,
                  chanStride := surfPlane inDims, rowStride := surfRow inDims } } outDims :=
    ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2,
      ⟨base_add_mul_dvd_64 (regionValid_base_dvd_64 hSrcV hLay) hp64,
       surfRow_dvd_64 inDims, hp64, hW ▸ alignUp64_ge (2 * inDims.w),
       by unfold surfPlane; rw [hH]; exact Nat.le_refl _⟩⟩
  refine ⟨hSubV, t, htLookup, ?_, fun hN ch r col => hSrcN hN _ _ _⟩
  rcases hSrcM with ⟨buf, hRead, hElem⟩
  refine ⟨buf, hRead, fun ch r col => ?_⟩
  have hOffEq : (MemPort.mk .chw (srcReg.port.base + cStart * surfPlane inDims)
      (surfPlane inDims) (surfRow inDims)).offset ch.val r.val col.val =
      srcReg.port.offset (cStart + ch.val) r.val col.val := by
    rw [memRegionEquiv_offset hCanonEq (add_lt_of_lt_bound ch.isLt hCB) (hH ▸ r.isLt) (x := col.val)]
    exact (memPort_chw_offset_cShift srcReg.port.base cStart ch.val r.val col.val inDims).symm
  rw [hOffEq]
  exact hElem ⟨cStart + ch.val, add_lt_of_lt_bound ch.isLt hCB⟩ ⟨r.val, hH ▸ r.isLt⟩ ⟨col.val, hW ▸ col.isLt⟩

private theorem checkStridedDisjointAll_elim {dst : MemRegion} {d : TensorDims} {tid : Nat} {loc : LiveLocMap}
    (h : checkStridedDisjointAll dst d tid loc = .ok ()) :
    ∀ v reg dk nk, (v, reg, dk, nk) ∈ loc → regionDisjointFromStridedWrite dst d reg dk = true := by
  induction loc with
  | nil => intro _ _ _ _ hm; cases hm
  | cons hd tl ih =>
    rcases hd with ⟨k, r, dk, nk⟩; unfold checkStridedDisjointAll at h
    cases hD : regionDisjointFromStridedWrite dst d r dk with
    | false => rw [hD] at h; cases h
    | true =>
      rw [hD] at h; dsimp only [guardOk, bind, Except.bind] at h
      intro v reg d' n' hm; rcases List.mem_cons.mp hm with heq | htl
      · cases heq; exact hD
      · exact ih h v reg d' n' htl

private theorem liveStateMatch_after_strided_step
    {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st st' : ProgState}
    {lastUse : ValueId → Nat} {nodeIdx taskId : Nat}
    {outId : ValueId} {dst : MemRegion} {outDims : TensorDims} {outT : Tensor UInt16 outDims}
    {stages : List L2Range}
    (hInv : LiveStateMatch out0 vEnv loc st) (hFresh : lookupDagVal vEnv outId = none)
    (hOuts' : ∃ y', st'.outputs = #[(out0, y')]) (hDstV : RegionValid dst outDims)
    (hDstM : RegionMatches st' dst outDims outT) (hDstN : TensorNormed outDims outT)
    (hFrame : ∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
      regionDisjointFromStridedWrite dst outDims liveReg liveD = true →
      (liveReg.target = .l2 → ∀ r ∈ stages,
        r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
      RegionMatches st' liveReg liveD liveT)
    (hDisjAll : checkStridedDisjointAll dst outDims taskId loc = .ok ())
    (hStageAll : checkStageDisjointAll stages taskId loc = .ok ()) :
    LiveStateMatch out0 ((outId, ⟨outDims, outT⟩) :: vEnv)
      ((outId, dst, outDims, true) :: loc.filter (fun e => lastUse e.1 > nodeIdx)) st' := by
  refine ⟨hOuts', fun v reg d normed hm => ?_⟩
  rcases List.mem_cons.mp hm with heq | hm'
  · cases heq; exact ⟨hDstV, outT, by simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte], hDstM, fun _ => hDstN⟩
  · rcases List.mem_filter.mp hm' with ⟨hmLoc, _⟩
    obtain ⟨hV, t, htLu, hM, hN⟩ := hInv.2 v reg d normed hmLoc
    have hNe : (outId == v) = false := beq_eq_false_iff_ne.mpr fun hEq => by subst hEq; rw [hFresh] at htLu; cases htLu
    exact ⟨hV, t, by simp only [lookupDagVal, hNe, Bool.false_eq_true, ↓reduceIte]; exact htLu,
      hFrame reg d t hV hM (checkStridedDisjointAll_elim hDisjAll v reg d normed hmLoc)
        (checkStageDisjointAll_elim hStageAll v reg d normed hmLoc), hN⟩

private theorem validateDagZeroCopyReshape_sound
    {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st : ProgState}
    {inId : ValueId} {inDims outDims : TensorDims} {applyNorm : Bool} {taskId : Nat}
    {outReg : MemRegion} {srcNorm : Bool}
    (hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hCount : inDims.c * inDims.h * inDims.w = outDims.c * outDims.h * outDims.w)
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hVal : validateDagZeroCopyReshape loc inId inDims outDims applyNorm taskId = .ok (outReg, srcNorm)) :
    RegionValid outReg outDims ∧
    ∃ t : Tensor UInt16 inDims, lookupDagVal vEnv inId = some ⟨inDims, t⟩ ∧
      let inHw := inDims.h * inDims.w
      let outT : Tensor UInt16 outDims := fun ch r col =>
        let flat := (ch.val * outDims.h + r.val) * outDims.w + col.val
        let ic := flat / inHw
        let rem := flat % inHw
        let ir := rem / inDims.w
        let iw := rem % inDims.w
        let raw := t ⟨ic, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← Nat.mul_assoc, hCount]; exact mul_add_lt_mul (mul_add_lt_mul ch.isLt r.isLt) col.isLt)⟩
          ⟨ir, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ (Nat.mul_pos hInPos.2.1 hInPos.2.2))⟩
          ⟨iw, Nat.mod_lt _ hInPos.2.2⟩
        if applyNorm then neNorm raw else raw
      RegionMatches st outReg outDims outT ∧
      (srcNorm = true → TensorNormed outDims outT) := by
  unfold validateDagZeroCopyReshape at hVal; dsimp only at hVal
  refine ebindLive hInv hVal fun srcReg srcNorm' _ hSrcV t htLookup hSrcM hSrcN hV2 =>
    eguard hV2 fun hNormG hV3 => eguardLayout hV3 fun hLay hV4 =>
    ebind hV4 fun _ _ hV5 => eguard hV5 fun hGeom hV6 => eguard hV6 fun hCanonEq hPure => ?_
  cases hPure; clear hVal hV2 hV3 hV4 hV5 hV6
  simp only [Bool.and_eq_true, beq_iff_eq] at hGeom
  rcases hGeom with ⟨hWEq, hCHEq⟩
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hNormG
  have hOutV : RegionValid
      { target := srcReg.target
        port := { layout := .chw, base := srcReg.port.base,
                  chanStride := surfPlane outDims, rowStride := surfRow outDims } } outDims :=
    regionValid_canonChw hOutPos (regionValid_base_dvd_64 hSrcV hLay)
  have hElemNorm : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      let inHw := inDims.h * inDims.w
      let flat := (ch.val * outDims.h + r.val) * outDims.w + col.val
      let raw := t ⟨flat / inHw, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← Nat.mul_assoc, hCount]; exact mul_add_lt_mul (mul_add_lt_mul ch.isLt r.isLt) col.isLt)⟩
        ⟨(flat % inHw) / inDims.w, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ (Nat.mul_pos hInPos.2.1 hInPos.2.2))⟩
        ⟨(flat % inHw) % inDims.w, Nat.mod_lt _ hInPos.2.2⟩
      (if applyNorm then neNorm raw else raw) = raw := fun ch r col => by
    cases hAN : applyNorm with
    | false => rfl
    | true =>
      have hSN : srcNorm' = true := hNormG.resolve_left (by simp [hAN])
      exact hSrcN hSN _ _ _
  refine ⟨hOutV, t, htLookup, ?_, fun hN ch r col => by dsimp only; rw [hElemNorm ch r col]; exact hSrcN hN _ _ _⟩
  rcases hSrcM with ⟨buf, hRead, hElem⟩
  refine ⟨buf, hRead, fun ch r col => ?_⟩
  dsimp only
  rw [hElemNorm ch r col]
  let inHw := inDims.h * inDims.w
  let flat := (ch.val * outDims.h + r.val) * outDims.w + col.val
  let ic := flat / inHw
  let ir := (flat % inHw) / inDims.w
  let iw := (flat % inHw) % inDims.w
  have hicLt : ic < inDims.c := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← Nat.mul_assoc, hCount]; exact mul_add_lt_mul (mul_add_lt_mul ch.isLt r.isLt) col.isLt)
  have hirLt : ir < inDims.h := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ (Nat.mul_pos hInPos.2.1 hInPos.2.2))
  have hRowEq : surfRow outDims = surfRow inDims := by unfold surfRow; rw [hWEq]
  have hFlatEq : flat = (ch.val * outDims.h + r.val) * inDims.w + col.val := by
    dsimp only [flat]; rw [hWEq]
  have hFMod : flat % inDims.w = col.val := by
    rw [hFlatEq]; exact (div_mod_linear (a := ch.val * outDims.h + r.val) (hWEq.symm ▸ col.isLt)).2
  have hIwEq : iw = col.val := by
    dsimp only [iw, inHw]; rw [Nat.mod_mul_left_mod, hFMod]
  have hIcIr : ic * inDims.h + ir = ch.val * outDims.h + r.val := by
    have h1 : ic * inHw + flat % inHw = flat := by
      dsimp only [ic]; rw [Nat.mul_comm]; exact Nat.div_add_mod flat inHw
    have h2 : ir * inDims.w + iw = flat % inHw := by
      dsimp only [ir, iw]; rw [Nat.mul_comm]; exact Nat.div_add_mod (flat % inHw) inDims.w
    have h3 : (ic * inDims.h + ir) * inDims.w + iw = (ch.val * outDims.h + r.val) * inDims.w + col.val := by
      calc (ic * inDims.h + ir) * inDims.w + iw
          = ic * inHw + (ir * inDims.w + iw) := by dsimp only [inHw]; rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
        _ = flat := by rw [h2, h1]
        _ = (ch.val * outDims.h + r.val) * inDims.w + col.val := hFlatEq
    rw [hIwEq] at h3
    exact Nat.eq_of_mul_eq_mul_right hInPos.2.2 (Nat.add_right_cancel h3)
  have hOffEq : (MemPort.mk .chw srcReg.port.base (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val =
      srcReg.port.offset ic ir iw := by
    rw [memRegionEquiv_offset hCanonEq hicLt hirLt (x := iw)]
    unfold MemPort.offset surfPlane
    have hL : ch.val * (outDims.h * surfRow inDims) + r.val * surfRow inDims = (ch.val * outDims.h + r.val) * surfRow inDims := by
      rw [Nat.add_mul, Nat.mul_assoc]
    have hR : ic * (inDims.h * surfRow inDims) + ir * surfRow inDims = (ic * inDims.h + ir) * surfRow inDims := by
      rw [Nat.add_mul, Nat.mul_assoc]
    rw [hIcIr] at hR
    dsimp only; rw [hRowEq, hIwEq]; omega
  rw [hOffEq]
  exact hElem ⟨ic, hicLt⟩ ⟨ir, hirLt⟩ ⟨iw, Nat.mod_lt _ hInPos.2.2⟩

private theorem validateDagHSliceSubview_sound
    {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st : ProgState}
    {inId : ValueId} {inDims outDims : TensorDims} {c0 h0 w0 cStep hStep taskId : Nat}
    {subReg : MemRegion} {srcNorm : Bool}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hCB : c0 + (outDims.c - 1) * cStep < inDims.c)
    (hHB : h0 + (outDims.h - 1) * hStep < inDims.h)
    (hWB : w0 + outDims.w ≤ inDims.w)
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hVal : validateDagHSliceSubview loc inId inDims outDims c0 h0 w0 cStep hStep taskId = .ok (subReg, srcNorm)) :
    RegionValid subReg outDims ∧
    ∃ t : Tensor UInt16 inDims, lookupDagVal vEnv inId = some ⟨inDims, t⟩ ∧
      let outT : Tensor UInt16 outDims := fun ch r col =>
        t ⟨c0 + ch.val * cStep, add_mul_lt_of_pred_lt ch.isLt hCB⟩
          ⟨h0 + r.val * hStep, add_mul_lt_of_pred_lt r.isLt hHB⟩
          ⟨w0 + col.val, add_lt_of_lt_bound col.isLt hWB⟩
      RegionMatches st subReg outDims outT ∧
      (srcNorm = true → TensorNormed outDims outT) := by
  unfold validateDagHSliceSubview at hVal; dsimp only at hVal
  refine ebindLive hInv hVal fun srcReg srcNorm' _ hSrcV t htLookup hSrcM hSrcN hV2 =>
    eguard hV2 fun hGeom hV3 => eguardLayout hV3 fun hLay hV4 =>
    ebind hV4 fun _ _ hV5 => eguard hV5 fun hCanonEq hPure => ?_
  cases hPure; clear hVal hV2 hV3 hV4 hV5
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hGeom
  rcases hGeom with ⟨⟨⟨⟨⟨⟨_, hOutC1⟩, hC0⟩, hW0⟩, hWEq⟩, hHSt1⟩, _⟩
  subst hC0 hW0 hHSt1
  have hSubV : RegionValid
      { target := srcReg.target
        port := { layout := .chw, base := srcReg.port.base + h0 * surfRow inDims,
                  chanStride := surfPlane outDims, rowStride := surfRow outDims } } outDims :=
    regionValid_canonChw hOutPos (base_add_mul_dvd_64 (regionValid_base_dvd_64 hSrcV hLay) (surfRow_dvd_64 inDims))
  refine ⟨hSubV, t, htLookup, ?_, fun hN ch r col => hSrcN hN _ _ _⟩
  rcases hSrcM with ⟨buf, hRead, hElem⟩
  refine ⟨buf, hRead, fun ch r col => ?_⟩
  have hCh0 : ch.val = 0 := Nat.lt_one_iff.mp (hOutC1 ▸ ch.isLt)
  have hRowEq : surfRow outDims = surfRow inDims := by unfold surfRow; rw [hWEq]
  have hOffEq : (MemPort.mk .chw (srcReg.port.base + h0 * surfRow inDims) (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val =
      srcReg.port.offset (0 + ch.val * cStep) (h0 + r.val * 1) (0 + col.val) := by
    rw [memRegionEquiv_offset hCanonEq (add_mul_lt_of_pred_lt ch.isLt hCB) (add_mul_lt_of_pred_lt r.isLt hHB) (x := 0 + col.val)]
    unfold MemPort.offset
    simp only [hCh0, hRowEq, Nat.zero_mul, Nat.add_zero, Nat.mul_one, Nat.zero_add, Nat.add_mul, Nat.add_assoc]
  rw [hOffEq]
  exact hElem ⟨0 + ch.val * cStep, add_mul_lt_of_pred_lt ch.isLt hCB⟩
    ⟨h0 + r.val * 1, add_mul_lt_of_pred_lt r.isLt hHB⟩ ⟨0 + col.val, add_lt_of_lt_bound col.isLt hWB⟩

private theorem checkZeroCopyCConcatSlices_sound
    {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st : ProgState}
    {outDims : TensorDims} {parentTgt : MemTarget} {parentBase taskId : Nat}
    {buf : Surface UInt16}
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hRead : st.readBuf parentTgt = .ok buf) :
    ∀ {inIds : List ValueId} {inDims : List TensorDims} {cOff : Nat}
      {allNorm : Bool},
      inIds.length = inDims.length →
      (∀ d ∈ inDims, 0 < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w) →
      checkZeroCopyCConcatSlices loc outDims parentTgt parentBase taskId cOff inIds inDims = .ok allNorm →
      ∃ ts, lookupDagConcatInputs vEnv outDims.h outDims.w inIds inDims = some ts ∧
        (∀ (ch : Nat) (_hch : ch < cConcatSumC inDims) (r : Fin outDims.h) (col : Fin outDims.w),
          let parentPort : MemPort :=
            { layout := .chw, base := parentBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
          buf.getD (parentPort.offset (cOff + ch) r.val col.val / 2) none =
            some (evalConcatPixel outDims.h outDims.w ts ch r col) ∧
          (allNorm = true → neNorm (evalConcatPixel outDims.h outDims.w ts ch r col) =
            evalConcatPixel outDims.h outDims.w ts ch r col)) := by
  intro inIds; induction inIds with
  | nil =>
    intro inDims cOff allNorm hlen _ hVal; cases inDims with
    | cons _ _ => cases hlen | nil => cases hVal; exact ⟨[], rfl, fun _ hch => absurd hch (Nat.not_lt_zero _)⟩
  | cons v vs ih =>
    intro inDims cOff allNorm hlen hAllD hVal; cases inDims with | nil => cases hlen | cons d ds =>
    unfold checkZeroCopyCConcatSlices at hVal; dsimp only at hVal
    refine ebindLive hInv hVal fun reg normed _ _ t htLookup hRegM hRegN hV2 =>
      eguard hV2 fun hRegEq hV3 => ebind hV3 fun restNorm hRestVal hPure => ?_; cases hPure; clear hVal hV2 hV3
    rcases hAllD d (List.mem_cons_self ..) with ⟨_, hhD, hwD⟩
    obtain ⟨tsRest, hTsRest, hRestElems⟩ := ih (Nat.succ.inj hlen) (fun x hx => hAllD x (List.mem_cons_of_mem _ hx)) hRestVal
    rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hRegEq) hRegM with ⟨buf', hRead', hElem'⟩
    have hBufEq := ok_eq_of_eq_ok hRead' hRead; subst hBufEq
    refine ⟨⟨d, t⟩ :: tsRest, by unfold lookupDagConcatInputs; rw [htLookup, hTsRest]; simp only [hhD, hwD, and_self, ↓reduceDIte], ?_⟩
    intro ch hch r col; dsimp only [cConcatSumC] at hch
    by_cases hlt : ch < d.c
    · rw [evalConcatPixel_cons_lt hlt hhD hwD]; dsimp only; rw [memPort_chw_offset_cShift]
      exact ⟨hElem' ⟨ch, hlt⟩ ⟨r.val, hhD.symm ▸ r.isLt⟩ ⟨col.val, hwD.symm ▸ col.isLt⟩, fun hAN => hRegN (Bool.and_eq_true .. |>.mp hAN).1 _ _ _⟩
    · have hge := Nat.le_of_not_lt hlt; rw [evalConcatPixel_cons_ge hlt]
      rcases hRestElems (ch - d.c) (Nat.sub_lt_left_of_lt_add hge hch) r col with ⟨hE, hN⟩
      rw [Nat.add_assoc, Nat.add_sub_cancel' hge] at hE; exact ⟨hE, fun hAN => hN (Bool.and_eq_true .. |>.mp hAN).2⟩

private def MatCConcatPost (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface) (totalTasks : Nat) (vEnv : DagEnv) (loc : LiveLocMap)
    (outDims : TensorDims) (dstTgt : MemTarget) (dstBase : Nat) (inIds : List ValueId) (inDims : List TensorDims)
    (taskId cOff nextTaskId : Nat) (tasks restTasks : List DecodedTask) (st : ProgState) (prevVal : Nat → Fin outDims.h → Fin outDims.w → UInt16) : Prop :=
  ∃ (ts : List ((d : TensorDims) × Tensor UInt16 d)) (tsConsumed : List DecodedTask) (stFinal : ProgState) (bufF : Surface UInt16),
    lookupDagConcatInputs vEnv outDims.h outDims.w inIds inDims = some ts ∧ tasks = tsConsumed ++ restTasks ∧ nextTaskId = taskId + tsConsumed.length ∧
    Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧ LiveStateMatch out0 vEnv loc stFinal ∧ stFinal.readBuf dstTgt = .ok bufF ∧
    (∀ ch' < cOff, ∀ (r : Fin outDims.h) (col : Fin outDims.w), bufF.getD ((MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch' r.val col.val / 2) none = some (prevVal ch' r col)) ∧
    (∀ ch < cConcatSumC inDims, ∀ (r : Fin outDims.h) (col : Fin outDims.w), bufF.getD ((MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset (cOff + ch) r.val col.val / 2) none = some (evalConcatPixel outDims.h outDims.w ts ch r col)) ∧
    (∀ ch (r : Fin outDims.h) (col : Fin outDims.w), neNorm (evalConcatPixel outDims.h outDims.w ts ch r col) = evalConcatPixel outDims.h outDims.w ts ch r col) ∧
    stFinal.inputs = st.inputs ∧ ((∀ a sp, dstTgt ≠ .outputSurf a sp) → stFinal.outputs = st.outputs)

private theorem validateDagMatCConcatRest_sound {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks : Nat}
    {vEnv : DagEnv} {loc : LiveLocMap} {outDims : TensorDims} {dstTgt : MemTarget} {dstBase : Nat}
    (hNotL2 : dstTgt ≠ .l2) (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) :
    ∀ {inIds : List ValueId} {inDims : List TensorDims} {taskId cOff nextTaskId : Nat} {tasks restTasks : List DecodedTask}
      {st : ProgState} {buf0 : Surface UInt16} {prevVal : Nat → Fin outDims.h → Fin outDims.w → UInt16},
      inIds.length = inDims.length → (∀ d ∈ inDims, 0 < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w) →
      LiveStateMatch out0 vEnv loc st → st.readBuf dstTgt = .ok buf0 →
      (∀ ch' < cOff, ∀ (r : Fin outDims.h) (col : Fin outDims.w), buf0.getD ((MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch' r.val col.val / 2) none = some (prevVal ch' r col)) →
      validateDagMatCConcatRest info out0 loc outDims dstTgt dstBase taskId cOff inIds inDims tasks = .ok (nextTaskId, restTasks) →
      MatCConcatPost hwx info out0 totalTasks vEnv loc outDims dstTgt dstBase inIds inDims taskId cOff nextTaskId tasks restTasks st prevVal := by
  intro inIds; induction inIds with
  | nil =>
    intro inDims taskId cOff nextTaskId tasks restTasks st buf0 prevVal hlen _ hInv hRead0 hPrev hVal
    cases inDims with | cons _ _ => cases hlen | nil => cases hVal; exact ⟨[], [], st, buf0, rfl, rfl, rfl, rfl, hInv, hRead0, hPrev, fun _ hch => absurd hch (Nat.not_lt_zero _), fun _ _ _ => neNorm_zero, rfl, fun _ => rfl⟩
  | cons v vs ih =>
    intro inDims taskId cOff nextTaskId tasks restTasks st buf0 prevVal hlen hAllD hInv hRead0 hPrev hVal
    cases inDims with | nil => cases hlen | cons d ds =>
    cases tasks with | nil => cases hVal | cons task tasks =>
    unfold validateDagMatCConcatRest at hVal; dsimp only at hVal
    refine ebindLive hInv hVal fun srcReg _ _ _ t htLookup hSrcM hSrcN hV2 => eguard hV2 fun hNormOk hV3 =>
      ebindPair hV3 fun dst stages hViewCopy hV4 => eguard hV4 fun hDstEq hV5 => ebindDisj hV5 fun hDisjAll hStageAll hRestVal => ?_
    clear hVal hV2 hV3 hV4 hV5; rcases hAllD d (List.mem_cons_self ..) with ⟨hcD, hhD, hwD⟩
    obtain ⟨hDstV, st1, hStep1, hOuts1, hDstM1, hOutPres1, hFrame1⟩ := validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks) ⟨hcD, hhD ▸ hOutPos.2.1, hwD ▸ hOutPos.2.2⟩ (hSrcN hNormOk) hInv.1 hSrcM hViewCopy
    rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hDstEq) hDstM1 with ⟨buf1, hRead1, hElem1⟩
    have hInv1 := liveStateMatch_frame hInv hOuts1 (fun _ h => h) hDisjAll hStageAll hFrame1
    let nextPrev : Nat → Fin outDims.h → Fin outDims.w → UInt16 := fun ch' r col =>
      if ch' < cOff then prevVal ch' r col else if h2 : ch' - cOff < d.c then t ⟨ch' - cOff, h2⟩ ⟨r.val, hhD.symm ▸ r.isLt⟩ ⟨col.val, hwD.symm ▸ col.isLt⟩ else 0x0000
    have hNextPrev : ∀ ch' < cOff + d.c, ∀ (r : Fin outDims.h) (col : Fin outDims.w),
        buf1.getD ((MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch' r.val col.val / 2) none = some (nextPrev ch' r col) := fun ch' hch' r col => by
      by_cases hlt : ch' < cOff
      · simp only [nextPrev, hlt, ↓reduceIte]; exact chw_earlier_chan_preserved hNotL2 hOutPos hDstV hDstEq hRead0 hRead1 hFrame1 hlt (hPrev ch' hlt) r col
      · have hge := Nat.le_of_not_lt hlt; have hlt2 := Nat.sub_lt_left_of_lt_add hge hch'
        simp only [nextPrev, hlt, hlt2, ↓reduceIte, ↓reduceDIte]; rw [memPort_chw_offset_cSub (cOff := cOff) (hge := hge)]
        exact hElem1 ⟨ch' - cOff, hlt2⟩ ⟨r.val, hhD.symm ▸ r.isLt⟩ ⟨col.val, hwD.symm ▸ col.isLt⟩
    rcases ih (Nat.succ.inj hlen) (fun x hx => hAllD x (List.mem_cons_of_mem _ hx)) hInv1 hRead1 hNextPrev hRestVal with
      ⟨tsRest, tsConsumedRest, stFinal, bufF, hTsRest, hTasksRest, hNextId, hRunRest, hInvF, hReadF, hPrevF, hRestF, hNormRest, hInF, hOutF⟩
    refine ⟨⟨d, t⟩ :: tsRest, task :: tsConsumedRest, stFinal, bufF,
      by unfold lookupDagConcatInputs; rw [htLookup, hTsRest]; simp only [hhD, hwD, and_self, ↓reduceDIte],
      by rw [hTasksRest]; rfl, by rw [hNextId, add_len_cons], by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
      hInvF, hReadF, fun ch' hch' r col => by simpa only [nextPrev, hch', ↓reduceIte] using hPrevF ch' (Nat.lt_of_lt_of_le hch' (Nat.le_add_right _ _)) r col,
      ?_, ?_, hInF.trans hOutPres1.1, fun hNoOut => (hOutF hNoOut).trans (hOutPres1.2.1 (fun a sp => (memRegionEquiv_elim hDstEq).1.symm ▸ hNoOut a sp))⟩
    · intro ch hch r col; dsimp only [cConcatSumC] at hch
      by_cases hlt : ch < d.c
      · rw [evalConcatPixel_cons_lt hlt hhD hwD]; simpa only [nextPrev, Nat.not_lt.mpr (Nat.le_add_right cOff ch), ↓reduceIte, Nat.add_sub_cancel_left, hlt, ↓reduceDIte] using hPrevF (cOff + ch) (Nat.add_lt_add_left hlt cOff) r col
      · have hge := Nat.le_of_not_lt hlt; rw [evalConcatPixel_cons_ge hlt]; have h1 := hRestF (ch - d.c) (Nat.sub_lt_left_of_lt_add hge hch) r col; rwa [Nat.add_assoc, Nat.add_sub_cancel' hge] at h1
    · intro ch r col; by_cases hlt : ch < d.c
      · rw [evalConcatPixel_cons_lt hlt hhD hwD]; exact hSrcN hNormOk _ _ _
      · rw [evalConcatPixel_cons_ge hlt]; exact hNormRest (ch - d.c) r col

private theorem evalHwConcatPixel_cons_step {axis : Nat} {outDims d : TensorDims}
    {t : Tensor UInt16 d} {ts : List ((d : TensorDims) × Tensor UInt16 d)}
    (hAxis : axis = 2 ∨ axis = 3) (hDC : d.c = outDims.c)
    (hDW2 : axis = 2 → d.w = outDims.w) (hDH3 : axis = 3 → d.h = outDims.h)
    (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) (coord : Nat) :
    evalHwConcatPixel axis outDims (⟨d, t⟩ :: ts) ch r col coord =
    if h2 : axis = 2 then
      if hlt : coord < d.h then
        t ⟨ch.val, hDC.symm ▸ ch.isLt⟩ ⟨coord, hlt⟩ ⟨col.val, (hDW2 h2).symm ▸ col.isLt⟩
      else evalHwConcatPixel axis outDims ts ch r col (coord - d.h)
    else
      have h3 : axis = 3 := hAxis.resolve_left h2
      if hlt : coord < d.w then
        t ⟨ch.val, hDC.symm ▸ ch.isLt⟩ ⟨r.val, (hDH3 h3).symm ▸ r.isLt⟩ ⟨coord, hlt⟩
      else evalHwConcatPixel axis outDims ts ch r col (coord - d.w) := by
  conv => lhs; unfold evalHwConcatPixel
  rcases hAxis with rfl | rfl
  · simp only [↓reduceIte, ↓reduceDIte]
    by_cases hlt : coord < d.h
    · simp only [hlt, hDC, hDW2 rfl, and_self, ↓reduceDIte]
    · simp only [hlt, false_and, ↓reduceDIte]
  · simp only [↓reduceIte, eq_false three_ne_two, ↓reduceDIte]
    by_cases hlt : coord < d.w
    · simp only [hlt, hDC, hDH3 rfl, and_self, ↓reduceDIte]
    · simp only [hlt, false_and, ↓reduceDIte]

private theorem lookupDagHwConcatInputs_cons {vEnv : DagEnv} {axis : Nat} {outDims d : TensorDims}
    {v : ValueId} {vs : List ValueId} {ds : List TensorDims}
    {t : Tensor UInt16 d} {tsRest : List ((d : TensorDims) × Tensor UInt16 d)}
    (hAxis : axis = 2 ∨ axis = 3) (hDC : d.c = outDims.c)
    (hDW2 : axis = 2 → d.w = outDims.w) (hDH3 : axis = 3 → d.h = outDims.h)
    (htLu : lookupDagVal vEnv v = some ⟨d, t⟩)
    (hTsRest : lookupDagHwConcatInputs vEnv axis outDims vs ds = some tsRest) :
    lookupDagHwConcatInputs vEnv axis outDims (v :: vs) (d :: ds) = some (⟨d, t⟩ :: tsRest) := by
  unfold lookupDagHwConcatInputs; rw [htLu, hTsRest]; dsimp only
  rcases hAxis with rfl | rfl
  · exact dite_eq_left_of_eq_true (eq_true ⟨rfl, hDC, by simpa only [↓reduceIte] using hDW2 rfl⟩)
  · exact dite_eq_left_of_eq_true (eq_true ⟨rfl, hDC, by simpa only [eq_false three_ne_two, ↓reduceIte] using hDH3 rfl⟩)

private theorem neNorm_evalHwConcatPixel_cons {axis : Nat} {outDims d : TensorDims}
    {t : Tensor UInt16 d} {ts : List ((d : TensorDims) × Tensor UInt16 d)}
    (hAxis : axis = 2 ∨ axis = 3) (hDC : d.c = outDims.c)
    (hDW2 : axis = 2 → d.w = outDims.w) (hDH3 : axis = 3 → d.h = outDims.h)
    (hNormT : TensorNormed d t)
    (hNormR : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) (coord : Nat),
      neNorm (evalHwConcatPixel axis outDims ts ch r col coord) = evalHwConcatPixel axis outDims ts ch r col coord)
    (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) (coord : Nat) :
    neNorm (evalHwConcatPixel axis outDims (⟨d, t⟩ :: ts) ch r col coord) =
    evalHwConcatPixel axis outDims (⟨d, t⟩ :: ts) ch r col coord := by
  rw [evalHwConcatPixel_cons_step hAxis hDC hDW2 hDH3]
  rcases hAxis with rfl | rfl
  · simp only [↓reduceDIte]; by_cases hlt : coord < d.h <;> simp only [hlt, ↓reduceDIte]
    · exact hNormT _ _ _
    · exact hNormR ch r col _
  · simp only [eq_false three_ne_two, ↓reduceDIte]; by_cases hlt : coord < d.w <;> simp only [hlt, ↓reduceDIte]
    · exact hNormT _ _ _
    · exact hNormR ch r col _

private theorem hwConcat_slice_outside_earlier
    {outDims d : TensorDims} {axis dstBase axOff ch' r' col' : Nat} {dst : MemRegion}
    (hAxis : axis = 2 ∨ axis = 3) (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hDPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w) (hDC : d.c = outDims.c)
    (hAx2 : axis = 2 → d.w = outDims.w ∧ axOff + d.h ≤ outDims.h)
    (hAx3 : axis = 3 → d.h = outDims.h ∧ axOff % 32 = 0 ∧ axOff + d.w ≤ outDims.w)
    (hBase64 : dstBase % 64 = 0)
    (hSingStr : (d.h = 1 → dst.port.rowStride = alignUp (2 * d.w) 64) ∧
      (d.c = 1 → dst.port.chanStride = d.h * dst.port.rowStride))
    (hDstEq : memRegionEquiv d dst ⟨dst.target, ⟨.chw, dstBase + (if axis == 2 then axOff * surfRow outDims else 2 * axOff),
      surfPlane outDims, surfRow outDims⟩⟩ = true)
    (hCh' : ch' < outDims.c) (hR' : r' < outDims.h) (hCol' : col' < outDims.w)
    (hEarlier : (if axis = 2 then r' else col') < axOff) :
    let b := (MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch' r' col'
    b % 2 = 0 ∧ dst.port.coordOf d.c d.h d.w b = none ∧
    dst.port.inWrittenRow d.c d.h d.w (dst.port.extent d.c d.h d.w) b = false := by
  intro b
  rcases memRegionEquiv_elim hDstEq with ⟨_, hDstLay, hDstBase, hDstRowOr, hDstChanOr⟩
  dsimp only at hDstLay hDstBase hDstRowOr hDstChanOr
  have hRowGe : 2 * outDims.w ≤ surfRow outDims := alignUp64_ge _
  have hColLt : 2 * col' < surfRow outDims := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hCol' Nat.two_pos) hRowGe
  refine ⟨add_mod_zero_of_both (add_mod_zero_of_both (add_mod_zero_of_both (mod_eq_zero_of_dvd_mod (d := 64) rfl hBase64)
    (mul_mod_zero_of_right (surfPlane_dvd_2 outDims))) (mul_mod_zero_of_right (surfRow_dvd_2 outDims))) (Nat.mul_mod_right 2 col'), ?_⟩
  have hOfLtBase : b < dst.port.base → dst.port.coordOf d.c d.h d.w b = none ∧
      dst.port.inWrittenRow d.c d.h d.w (dst.port.extent d.c d.h d.w) b = false := fun hlt =>
    ⟨by unfold MemPort.coordOf; simp only [hlt, ↓reduceIte],
     by unfold MemPort.inWrittenRow; rw [hDstLay]; simp only [hlt, decide_true, Bool.true_or, ↓reduceIte]⟩
  have hOfYGe : ¬(b < dst.port.base) → d.h ≤ (b - dst.port.base) % dst.port.chanStride / dst.port.rowStride →
      dst.port.coordOf d.c d.h d.w b = none ∧
      dst.port.inWrittenRow d.c d.h d.w (dst.port.extent d.c d.h d.w) b = false := fun hGeB hYGe => by
    have hNotY := Nat.not_lt.mpr hYGe
    refine ⟨by unfold MemPort.coordOf; rw [hDstLay]; simp only [hGeB, ↓reduceIte, hNotY, false_and, and_false], ?_⟩
    unfold MemPort.inWrittenRow; rw [hDstLay]; dsimp only
    by_cases hExt : b ≥ dst.port.base + dst.port.extent d.c d.h d.w
    · simp only [hExt, decide_true, Bool.or_true, ↓reduceIte]
    · simp only [decide_eq_false hGeB, decide_eq_false hExt, Bool.false_or, Bool.false_eq_true, ↓reduceIte, decide_eq_false hNotY, Bool.and_false, Bool.false_and]
  have hOfXbGe : ¬(b < dst.port.base) → alignUp (2 * d.w) 64 ≤ (b - dst.port.base) % dst.port.chanStride % dst.port.rowStride →
      dst.port.coordOf d.c d.h d.w b = none ∧
      dst.port.inWrittenRow d.c d.h d.w (dst.port.extent d.c d.h d.w) b = false := fun hGeB hXbGe => by
    have hNotX : ¬((b - dst.port.base) % dst.port.chanStride % dst.port.rowStride / 2 < d.w) :=
      Nat.not_lt.mpr ((Nat.le_div_iff_mul_le Nat.two_pos).mpr (by rw [Nat.mul_comm]; exact Nat.le_trans (alignUp64_ge _) hXbGe))
    refine ⟨by unfold MemPort.coordOf; rw [hDstLay]; simp only [hGeB, ↓reduceIte, hNotX, and_false], ?_⟩
    unfold MemPort.inWrittenRow; rw [hDstLay]; dsimp only
    by_cases hExt : b ≥ dst.port.base + dst.port.extent d.c d.h d.w
    · simp only [hExt, decide_true, Bool.or_true, ↓reduceIte]
    · simp only [decide_eq_false hGeB, decide_eq_false hExt, Bool.false_or, Bool.false_eq_true, ↓reduceIte, decide_eq_false (Nat.not_lt.mpr hXbGe), Bool.and_false]
  rcases hAxis with rfl | rfl
  · rcases hAx2 rfl with ⟨hDW, hAxBound⟩
    have hrLt : r' < axOff := by simpa only [↓reduceIte] using hEarlier
    have hBaseEq : dst.port.base = dstBase + axOff * surfRow outDims := by simpa only [beq_self_eq_true, ↓reduceIte] using hDstBase
    by_cases hCh0 : ch' = 0
    · apply hOfLtBase; rw [hBaseEq]; dsimp only [b, MemPort.offset]; rw [hCh0, Nat.zero_mul, Nat.add_zero, Nat.add_assoc]
      exact Nat.add_lt_add_left (mul_add_lt_mul hrLt hColLt) dstBase
    · have hChPos := Nat.pos_of_ne_zero hCh0
      have hChanEq := hDstChanOr.resolve_left (fun hc1 => hCh0 (Nat.lt_one_iff.mp (hc1 ▸ hDC.symm ▸ hCh')))
      have hRowEq := hDstRowOr.elim (fun hh1 => by rw [hSingStr.1 hh1, hDW]; rfl) id
      have hChMul : ch' * surfPlane outDims = (ch' - 1) * surfPlane outDims + outDims.h * surfRow outDims := (pred_mul_add hChPos).symm
      have hAxLeOutH := Nat.le_trans (Nat.le_add_right axOff d.h) hAxBound
      have hBDecomp : b = (dstBase + axOff * surfRow outDims) +
          ((ch' - 1) * surfPlane outDims + ((outDims.h + r' - axOff) * surfRow outDims + 2 * col')) := by
        have hmul : axOff * surfRow outDims + (outDims.h + r' - axOff) * surfRow outDims =
            outDims.h * surfRow outDims + r' * surfRow outDims := by
          rw [← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_trans hAxLeOutH (Nat.le_add_right _ _)), Nat.add_mul]
        dsimp only [b, MemPort.offset]; rw [hChMul]
        simp only [Nat.add_assoc, ← hmul]; rw [Nat.add_left_comm (axOff * surfRow outDims) ((ch' - 1) * surfPlane outDims)]
      apply hOfYGe (Nat.not_lt.mpr (by rw [hBaseEq, hBDecomp]; exact Nat.le_add_right _ _))
      rw [hBaseEq, hChanEq, hRowEq, hBDecomp, Nat.add_sub_cancel_left]
      have hRowLt := Nat.sub_lt_left_of_lt_add (Nat.le_trans hAxLeOutH (Nat.le_add_right _ _))
        (by rw [Nat.add_comm]; exact Nat.add_lt_add_right hrLt outDims.h)
      have hRemLt : (outDims.h + r' - axOff) * surfRow outDims + 2 * col' < surfPlane outDims := mul_add_lt_mul hRowLt hColLt
      rw [(div_mod_linear (a := ch' - 1) hRemLt).2, (div_mod_linear (a := outDims.h + r' - axOff) hColLt).1]
      exact Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_comm d.h axOff ▸ hAxBound) (Nat.le_add_right _ _))
  · rcases hAx3 rfl with ⟨hDH, hAxMod, hAxBound⟩
    have hcolLt : col' < axOff := by simpa only [eq_false three_ne_two, ↓reduceIte] using hEarlier
    have hBaseEq : dst.port.base = dstBase + 2 * axOff := by simpa only [three_beq_two, Bool.false_eq_true, ↓reduceIte] using hDstBase
    have h2AxMod64 : (2 * axOff) % 64 = 0 := by
      have hdm := Nat.div_add_mod axOff 32; rw [hAxMod, Nat.add_zero] at hdm
      rw [← hdm, ← Nat.mul_assoc]; exact Nat.mul_mod_right 64 _
    have h2AxLeRow := Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.le_add_right axOff d.w) hAxBound)) hRowGe
    let xb := surfRow outDims - 2 * axOff + 2 * col'
    have hXbGe : alignUp (2 * d.w) 64 ≤ xb := Nat.le_trans (alignUp64_le_of_le_dvd
      (Nat.le_sub_of_add_le (by rw [← Nat.mul_add, Nat.add_comm d.w axOff]; exact Nat.le_trans (Nat.mul_le_mul_left 2 hAxBound) hRowGe))
      (sub_dvd_64_of_both (surfRow_dvd_64 outDims) h2AxMod64 h2AxLeRow)) (Nat.le_add_right _ _)
    have h2AxXb : 2 * axOff + xb = surfRow outDims + 2 * col' := by dsimp only [xb]; rw [← Nat.add_assoc, Nat.add_sub_cancel' h2AxLeRow]
    have hXbLt : xb < surfRow outDims := Nat.lt_of_add_lt_add_left (n := 2 * axOff)
      (by rw [h2AxXb, Nat.add_comm (2 * axOff)]; exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hcolLt Nat.two_pos) _)
    by_cases hBoth0 : ch' = 0 ∧ r' = 0
    · apply hOfLtBase; rw [hBaseEq]; dsimp only [b, MemPort.offset]; rw [hBoth0.1, hBoth0.2]
      simp only [Nat.zero_mul, Nat.add_zero]; exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hcolLt Nat.two_pos) dstBase
    · by_cases hrPos : 0 < r'
      · have hRowEq := hDstRowOr.resolve_left (fun hh1 => Nat.ne_of_gt hrPos (Nat.lt_one_iff.mp (by rw [← hDH, hh1] at hR'; exact hR')))
        have hChanEq := hDstChanOr.elim (fun hc1 => by rw [hSingStr.2 hc1, hDH, hRowEq]; rfl) id
        have hBDecomp : b = (dstBase + 2 * axOff) + (ch' * surfPlane outDims + ((r' - 1) * surfRow outDims + xb)) := by
          dsimp only [b, MemPort.offset]; rw [(pred_mul_add (s := surfRow outDims) hrPos).symm]
          simp only [Nat.add_assoc, ← h2AxXb]
          rw [Nat.add_left_comm ((r' - 1) * surfRow outDims) (2 * axOff), Nat.add_left_comm (ch' * surfPlane outDims) (2 * axOff), ← Nat.add_assoc]
        apply hOfXbGe (Nat.not_lt.mpr (by rw [hBaseEq, hBDecomp]; exact Nat.le_add_right _ _))
        rw [hBaseEq, hChanEq, hRowEq, hBDecomp, Nat.add_sub_cancel_left]
        have hRemLt : (r' - 1) * surfRow outDims + xb < surfPlane outDims :=
          mul_add_lt_mul (Nat.lt_of_lt_of_le (Nat.sub_lt hrPos Nat.zero_lt_one) (Nat.le_of_lt hR')) hXbLt
        rw [(div_mod_linear (a := ch') hRemLt).2, (div_mod_linear (a := r' - 1) hXbLt).2]; exact hXbGe
      · have hr0 := Nat.eq_zero_of_not_pos hrPos
        have hChPos := Nat.pos_of_ne_zero (fun hc0 => hBoth0 ⟨hc0, hr0⟩)
        have hChanEq := hDstChanOr.resolve_left (fun hc1 => Nat.ne_of_gt hChPos (Nat.lt_one_iff.mp (hc1 ▸ hDC.symm ▸ hCh')))
        have hChMul : ch' * surfPlane outDims = (ch' - 1) * surfPlane outDims + ((outDims.h - 1) * surfRow outDims + surfRow outDims) := by
          rw [← pred_mul_add hChPos]; unfold surfPlane; rw [← pred_mul_add hOutPos.2.1]
        have hBDecomp : b = (dstBase + 2 * axOff) + ((ch' - 1) * surfPlane outDims + ((outDims.h - 1) * surfRow outDims + xb)) := by
          dsimp only [b, MemPort.offset]; rw [hr0, Nat.zero_mul, Nat.add_zero, hChMul]
          simp only [Nat.add_assoc, ← h2AxXb]
          rw [Nat.add_left_comm ((outDims.h - 1) * surfRow outDims) (2 * axOff), Nat.add_left_comm ((ch' - 1) * surfPlane outDims) (2 * axOff), ← Nat.add_assoc]
        have hGeB : ¬(b < dst.port.base) := Nat.not_lt.mpr (by rw [hBaseEq, hBDecomp]; exact Nat.le_add_right _ _)
        have hRemLt : (outDims.h - 1) * surfRow outDims + xb < surfPlane outDims :=
          mul_add_lt_mul (Nat.sub_lt hOutPos.2.1 Nat.zero_lt_one) hXbLt
        have hmC := (div_mod_linear (a := ch' - 1) hRemLt).2
        by_cases hH1 : d.h = 1
        · apply hOfYGe hGeB; rw [hBaseEq, hChanEq, hBDecomp, Nat.add_sub_cancel_left, hmC, hSingStr.1 hH1, ← hDH, hH1, Nat.sub_self, Nat.zero_mul, Nat.zero_add]
          exact (Nat.le_div_iff_mul_le (Nat.lt_of_lt_of_le (Nat.mul_pos Nat.two_pos hDPos.2.2) (alignUp64_ge _))).mpr (by rw [Nat.one_mul]; exact hXbGe)
        · apply hOfXbGe hGeB
          rw [hBaseEq, hChanEq, hDstRowOr.resolve_left hH1, hBDecomp, Nat.add_sub_cancel_left, hmC, (div_mod_linear (a := outDims.h - 1) hXbLt).2]
          exact hXbGe

private def MatHwConcatPost (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface)
    (totalTasks : Nat) (vEnv : DagEnv) (loc : LiveLocMap) (outDims : TensorDims) (axis : Nat)
    (dstTgt : MemTarget) (dstBase : Nat) (inIds : List ValueId) (inDims : List TensorDims)
    (taskId axOff nextTaskId : Nat) (tasks restTasks : List DecodedTask) (st : ProgState)
    (prevVal : Fin outDims.c → Fin outDims.h → Fin outDims.w → UInt16) : Prop :=
  ∃ (ts : List ((d : TensorDims) × Tensor UInt16 d)) (tsConsumed : List DecodedTask)
    (stFinal : ProgState) (bufF : Surface UInt16),
    lookupDagHwConcatInputs vEnv axis outDims inIds inDims = some ts ∧
    tasks = tsConsumed ++ restTasks ∧ nextTaskId = taskId + tsConsumed.length ∧
    Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
    LiveStateMatch out0 vEnv loc stFinal ∧ stFinal.readBuf dstTgt = .ok bufF ∧
    (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      (if axis = 2 then r.val else col.val) < axOff →
      bufF.getD ((MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val / 2) none =
        some (prevVal ch r col)) ∧
    (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      axOff ≤ (if axis = 2 then r.val else col.val) →
      (if axis = 2 then r.val else col.val) < axOff + hwConcatSumAxis axis inDims →
      bufF.getD ((MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val / 2) none =
        some (evalHwConcatPixel axis outDims ts ch r col ((if axis = 2 then r.val else col.val) - axOff))) ∧
    (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) (coord : Nat),
      neNorm (evalHwConcatPixel axis outDims ts ch r col coord) = evalHwConcatPixel axis outDims ts ch r col coord) ∧
    stFinal.inputs = st.inputs ∧ ((∀ a sp, dstTgt ≠ .outputSurf a sp) → stFinal.outputs = st.outputs)

private theorem hwConcat_off_r (dstBase axOff ch r col : Nat) (d : TensorDims) (hge : axOff ≤ r) :
    (MemPort.mk .chw dstBase (surfPlane d) (surfRow d)).offset ch r col =
    (MemPort.mk .chw (dstBase + axOff * surfRow d) (surfPlane d) (surfRow d)).offset ch (r - axOff) col := by
  simp only [MemPort.offset, Nat.add_assoc]
  rw [Nat.add_left_comm (axOff * surfRow d) (ch * surfPlane d),
      ← Nat.add_assoc (axOff * surfRow d), ← Nat.add_mul, Nat.add_sub_cancel' hge]

private theorem hwConcat_off_col (dstBase axOff ch r col : Nat) (d : TensorDims) (hge : axOff ≤ col) :
    (MemPort.mk .chw dstBase (surfPlane d) (surfRow d)).offset ch r col =
    (MemPort.mk .chw (dstBase + 2 * axOff) (surfPlane d) (surfRow d)).offset ch r (col - axOff) := by
  simp only [MemPort.offset, Nat.add_assoc]
  rw [Nat.add_left_comm (2 * axOff) (ch * surfPlane d),
      Nat.add_left_comm (2 * axOff) (r * surfRow d), ← Nat.mul_add, Nat.add_sub_cancel' hge]

private theorem checkZeroCopyWConcatSlices_sound
    {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st : ProgState}
    {outDims : TensorDims} {parentTgt : MemTarget} {parentBase taskId : Nat}
    {buf : Surface UInt16}
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hRead : st.readBuf parentTgt = .ok buf) :
    ∀ {inIds : List ValueId} {inDims : List TensorDims} {wOff : Nat}
      {allNorm : Bool},
      inIds.length = inDims.length →
      (∀ d ∈ inDims, 0 < d.c ∧ 0 < d.h ∧ 0 < d.w ∧ d.c = outDims.c ∧ d.h = outDims.h) →
      checkZeroCopyWConcatSlices loc outDims parentTgt parentBase taskId wOff inIds inDims = .ok allNorm →
      ∃ ts, lookupDagHwConcatInputs vEnv 3 outDims inIds inDims = some ts ∧
        (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
          wOff ≤ col.val → col.val < wOff + hwConcatSumAxis 3 inDims →
          let parentPort : MemPort :=
            { layout := .chw, base := parentBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
          buf.getD (parentPort.offset ch.val r.val col.val / 2) none =
            some (evalHwConcatPixel 3 outDims ts ch r col (col.val - wOff)) ∧
          (allNorm = true → neNorm (evalHwConcatPixel 3 outDims ts ch r col (col.val - wOff)) =
            evalHwConcatPixel 3 outDims ts ch r col (col.val - wOff))) := by
  intro inIds; induction inIds with
  | nil =>
    intro inDims wOff allNorm hlen _ hVal; cases inDims with
    | cons _ _ => cases hlen | nil =>
      cases hVal; exact ⟨[], rfl, fun _ _ _ hGe hLt => absurd (Nat.lt_of_le_of_lt hGe hLt) (by simp [hwConcatSumAxis])⟩
  | cons v vs ih =>
    intro inDims wOff allNorm hlen hAllD hVal; cases inDims with | nil => cases hlen | cons d ds =>
    unfold checkZeroCopyWConcatSlices at hVal; dsimp only at hVal
    refine ebindLive hInv hVal fun reg normed _ _ t htLookup hRegM hRegN hV2 =>
      eguard hV2 fun hRegEq hV3 => ebind hV3 fun restNorm hRestVal hPure => ?_; cases hPure; clear hVal hV2 hV3
    rcases hAllD d (List.mem_cons_self ..) with ⟨_, _, _, hDC, hDH⟩
    obtain ⟨tsRest, hTsRest, hRestElems⟩ := ih (Nat.succ.inj hlen) (fun x hx => hAllD x (List.mem_cons_of_mem _ hx)) hRestVal
    rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hRegEq) hRegM with ⟨buf', hRead', hElem'⟩
    have hBufEq := ok_eq_of_eq_ok hRead' hRead; subst hBufEq
    have hTsCons := lookupDagHwConcatInputs_cons (Or.inr rfl) hDC (fun h => absurd h three_ne_two) (fun _ => hDH) htLookup hTsRest
    refine ⟨⟨d, t⟩ :: tsRest, hTsCons, fun ch r col hGe hLt => ?_⟩
    have hSum : hwConcatSumAxis 3 (d :: ds) = d.w + hwConcatSumAxis 3 ds := by
      simp only [hwConcatSumAxis, three_beq_two, Bool.false_eq_true, ↓reduceIte]
    rw [hSum] at hLt
    rw [evalHwConcatPixel_cons_step (Or.inr rfl) hDC (fun h => absurd h three_ne_two) (fun _ => hDH)]
    simp only [eq_false three_ne_two, ↓reduceDIte]
    by_cases hInD : col.val - wOff < d.w
    · simp only [hInD, ↓reduceDIte]
      rw [hwConcat_off_col parentBase wOff ch.val r.val col.val outDims hGe]
      exact ⟨hElem' ⟨ch.val, hDC.symm ▸ ch.isLt⟩ ⟨r.val, hDH.symm ▸ r.isLt⟩ ⟨col.val - wOff, hInD⟩,
        fun hAN => hRegN (Bool.and_eq_true .. |>.mp hAN).1 _ _ _⟩
    · have hGeNext : wOff + d.w ≤ col.val := by omega
      simp only [hInD, ↓reduceDIte]
      rw [Nat.sub_sub]
      rcases hRestElems ch r col hGeNext (by omega) with ⟨hE, hN⟩
      exact ⟨hE, fun hAN => hN (Bool.and_eq_true .. |>.mp hAN).2⟩

private theorem validateDagMatHwConcatRest_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks : Nat}
    {vEnv : DagEnv} {loc : LiveLocMap} {outDims : TensorDims} {axis : Nat}
    {dstTgt : MemTarget} {dstBase : Nat}
    (hAxis : axis = 2 ∨ axis = 3) (hNotL2 : dstTgt ≠ .l2)
    (hBase64 : dstBase % 64 = 0) (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) :
    ∀ {inIds : List ValueId} {inDims : List TensorDims} {taskId axOff nextTaskId : Nat}
      {tasks restTasks : List DecodedTask} {st : ProgState}
      {buf0 : Surface UInt16} {prevVal : Fin outDims.c → Fin outDims.h → Fin outDims.w → UInt16},
      inIds.length = inDims.length →
      (∀ d ∈ inDims, 0 < d.c ∧ 0 < d.h ∧ 0 < d.w ∧ d.c = outDims.c ∧
        (axis = 2 → d.w = outDims.w) ∧ (axis = 3 → d.h = outDims.h)) →
      axOff + hwConcatSumAxis axis inDims ≤ (if axis = 2 then outDims.h else outDims.w) →
      (axis = 3 → wConcatPrefixAligned axOff inDims = true) →
      LiveStateMatch out0 vEnv loc st → st.readBuf dstTgt = .ok buf0 →
      (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        (if axis = 2 then r.val else col.val) < axOff →
        buf0.getD ((MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val / 2) none =
          some (prevVal ch r col)) →
      validateDagMatHwConcatRest info out0 loc outDims axis dstTgt dstBase taskId axOff inIds inDims tasks =
        .ok (nextTaskId, restTasks) →
      MatHwConcatPost hwx info out0 totalTasks vEnv loc outDims axis dstTgt dstBase
        inIds inDims taskId axOff nextTaskId tasks restTasks st prevVal := by
  intro inIds
  induction inIds with
  | nil =>
    intro inDims taskId axOff nextTaskId tasks restTasks st buf0 prevVal hlen _ _ _ hInv hRead0 hPrev hVal
    cases inDims with
    | cons _ _ => cases hlen
    | nil =>
      cases hVal
      exact ⟨[], [], st, buf0, rfl, rfl, rfl, rfl, hInv, hRead0, hPrev,
        fun _ _ _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 (by simpa only [hwConcatSumAxis, Nat.add_zero] using h2)) (Nat.lt_irrefl _),
        fun _ _ _ _ => neNorm_zero, rfl, fun _ => rfl⟩
  | cons v vs ih =>
    intro inDims taskId axOff nextTaskId tasks restTasks st buf0 prevVal
      hlen hAllD hSumLe hWAlign hInv hRead0 hPrev hVal
    cases inDims with | nil => cases hlen | cons d ds =>
    cases tasks with | nil => cases hVal | cons task tasks =>
    unfold validateDagMatHwConcatRest at hVal; dsimp only at hVal
    refine ebindLive hInv hVal fun srcReg _ _ _ t htLookup hSrcM hSrcN hV2 =>
      eguard hV2 fun hNormOk hV3 => eguard hV3 fun hNodupB hV4 =>
      eguardKind hV4 fun hCls hV5 => ebindPair hV5 fun dst stages hViewCopy hV6 =>
      eguard hV6 fun hDstEq hV7 => ebindDisj hV7 fun hDisjAll hStageAll hRestVal => ?_
    clear hVal hV2 hV3 hV4 hV5 hV6 hV7
    rcases hAllD d (List.mem_cons_self ..) with ⟨hcD, hhD, hwD, hDC, hDW2, hDH3⟩
    obtain ⟨hDstV, hSingStr, st1, hStepNe, hOuts1, hDstM1, hOutPres1, hTgtPres1, hFrame1⟩ :=
      validateDagNeViewCopy_sound_exact ⟨hcD, hhD, hwD⟩ hInv.1 hSrcM hViewCopy
    rw [show (fun ch r col => neNorm (t ch r col)) = t from
      funext fun ch => funext fun r => funext fun col => hSrcN hNormOk ch r col] at hDstM1
    have hStep1 : Machine.stepTask hwx info totalTasks taskId task st = .ok st1 := by rw [stepTask_of_nodup hNodupB, hCls]; exact hStepNe
    have hDstTgtEq : dst.target = dstTgt := (memRegionEquiv_elim hDstEq).1
    rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hDstEq) hDstM1 with ⟨buf1, hRead1, hElem1⟩
    have hInv1 := liveStateMatch_frame hInv hOuts1 (fun _ h => h) hDisjAll hStageAll hFrame1
    have hAx2B : axis = 2 → d.w = outDims.w ∧ axOff + d.h ≤ outDims.h := fun h2 => by
      subst h2
      simp only [hwConcatSumAxis, beq_self_eq_true, ↓reduceIte] at hSumLe
      exact ⟨hDW2 rfl, Nat.le_trans (Nat.le_add_right _ _) (Nat.add_assoc axOff d.h _ ▸ hSumLe)⟩
    have hAx3B : axis = 3 → d.h = outDims.h ∧ axOff % 32 = 0 ∧ axOff + d.w ≤ outDims.w := fun h3 => by
      subst h3; have hWA := hWAlign rfl; unfold wConcatPrefixAligned at hWA; simp only [Bool.and_eq_true, beq_iff_eq] at hWA
      simp only [hwConcatSumAxis, three_beq_two, Bool.false_eq_true, eq_false three_ne_two, ↓reduceIte] at hSumLe
      exact ⟨hDH3 rfl, hWA.1, Nat.le_trans (Nat.le_add_right _ _) (Nat.add_assoc axOff d.w _ ▸ hSumLe)⟩
    let step := if axis == 2 then d.h else d.w
    let nextPrev : Fin outDims.c → Fin outDims.h → Fin outDims.w → UInt16 := fun ch r col =>
      if (if axis = 2 then r.val else col.val) < axOff then prevVal ch r col
      else if h2 : axis = 2 then
        if hlt : r.val - axOff < d.h then t ⟨ch.val, hDC.symm ▸ ch.isLt⟩ ⟨r.val - axOff, hlt⟩ ⟨col.val, (hDW2 h2).symm ▸ col.isLt⟩ else 0x0000
      else
        if hlt : col.val - axOff < d.w then t ⟨ch.val, hDC.symm ▸ ch.isLt⟩ ⟨r.val, (hDH3 (hAxis.resolve_left h2)).symm ▸ r.isLt⟩ ⟨col.val - axOff, hlt⟩ else 0x0000
    have hNextPrev : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        (if axis = 2 then r.val else col.val) < axOff + step →
        buf1.getD ((MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val / 2) none =
          some (nextPrev ch r col) := fun ch r col hLtStep => by
      by_cases hEar : (if axis = 2 then r.val else col.val) < axOff
      · simp only [nextPrev, hEar, ↓reduceIte]
        rcases hwConcat_slice_outside_earlier hAxis hOutPos ⟨hcD, hhD, hwD⟩ hDC
          hAx2B hAx3B hBase64 (hSingStr (hDstTgtEq.symm ▸ hNotL2)) (hDstTgtEq ▸ hDstEq) ch.isLt r.isLt col.isLt hEar with ⟨hbEv, hCoord, hRow⟩
        rw [hTgtPres1 buf0 buf1 (hDstTgtEq.symm ▸ hRead0) (hDstTgtEq.symm ▸ hRead1) (hDstTgtEq.symm ▸ hNotL2) _ hbEv hCoord hRow]
        exact hPrev ch r col hEar
      · simp only [nextPrev, hEar, ↓reduceIte]
        rcases hAxis with rfl | rfl
        · simp only [↓reduceDIte, step, beq_self_eq_true, ↓reduceIte] at hEar hLtStep ⊢
          have hge := Nat.le_of_not_lt hEar; have hlt := Nat.sub_lt_left_of_lt_add hge hLtStep
          simp only [hlt, ↓reduceDIte]; rw [hwConcat_off_r dstBase axOff ch.val r.val col.val outDims hge]
          exact hElem1 ⟨ch.val, hDC.symm ▸ ch.isLt⟩ ⟨r.val - axOff, hlt⟩ ⟨col.val, (hDW2 rfl).symm ▸ col.isLt⟩
        · simp only [eq_false three_ne_two, ↓reduceDIte, step, three_beq_two, Bool.false_eq_true, ↓reduceIte] at hEar hLtStep ⊢
          have hge := Nat.le_of_not_lt hEar; have hlt := Nat.sub_lt_left_of_lt_add hge hLtStep
          simp only [hlt, ↓reduceDIte]; rw [hwConcat_off_col dstBase axOff ch.val r.val col.val outDims hge]
          exact hElem1 ⟨ch.val, hDC.symm ▸ ch.isLt⟩ ⟨r.val, (hDH3 rfl).symm ▸ r.isLt⟩ ⟨col.val - axOff, hlt⟩
    have hSumEq : axOff + hwConcatSumAxis axis (d :: ds) = axOff + step + hwConcatSumAxis axis ds := by
      rcases hAxis with rfl | rfl
      · simp only [hwConcatSumAxis, step, beq_self_eq_true, ↓reduceIte, Nat.add_assoc]
      · simp only [hwConcatSumAxis, step, three_beq_two, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc]
    have hWAlignRest : axis = 3 → wConcatPrefixAligned (axOff + step) ds = true := fun h3 => by
      subst h3; have hWA := hWAlign rfl; unfold wConcatPrefixAligned at hWA; simp only [Bool.and_eq_true] at hWA
      simpa only [step, three_beq_two, Bool.false_eq_true, ↓reduceIte] using hWA.2
    rcases ih (Nat.succ.inj hlen) (fun x hx => hAllD x (List.mem_cons_of_mem _ hx)) (hSumEq ▸ hSumLe) hWAlignRest hInv1 hRead1 hNextPrev hRestVal with
      ⟨tsRest, tsConsumedRest, stFinal, bufF, hTsRest, hTasksRest, hNextId, hRunRest, hInvF,
        hReadF, hPrevF, hRestF, hNormRest, hInF, hOutF⟩
    clear hViewCopy hDstV hSingStr hStepNe hOuts1 hDstM1 hTgtPres1 hFrame1 hElem1 hInv1 hNextPrev hRestVal hDisjAll hStageAll
    refine ⟨⟨d, t⟩ :: tsRest, task :: tsConsumedRest, stFinal, bufF,
      lookupDagHwConcatInputs_cons hAxis hDC hDW2 hDH3 htLookup hTsRest, by rw [hTasksRest]; rfl,
      by rw [hNextId, add_len_cons], by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
      hInvF, hReadF,
      fun ch r col hEar => by simpa only [nextPrev, hEar, ↓reduceIte] using hPrevF ch r col (Nat.lt_of_lt_of_le hEar (Nat.le_add_right _ _)),
      ?_, neNorm_evalHwConcatPixel_cons hAxis hDC hDW2 hDH3 (hSrcN hNormOk) hNormRest,
      hInF.trans hOutPres1.1, fun hNoOut => (hOutF hNoOut).trans (hOutPres1.2.1 (fun a sp => hDstTgtEq.symm ▸ hNoOut a sp))⟩
    intro ch r col hGe hLt; rw [evalHwConcatPixel_cons_step hAxis hDC hDW2 hDH3]
    by_cases hInCur : (if axis = 2 then r.val else col.val) < axOff + step
    · have h1 := hPrevF ch r col hInCur; have hNotEar := Nat.not_lt.mpr hGe
      rcases hAxis with rfl | rfl
      · simp only [↓reduceDIte, ↓reduceIte, step, beq_self_eq_true] at hGe hInCur hNotEar h1 ⊢
        simpa only [nextPrev, hNotEar, ↓reduceIte, ↓reduceDIte, Nat.sub_lt_left_of_lt_add hGe hInCur] using h1
      · simp only [eq_false three_ne_two, ↓reduceDIte, step, three_beq_two, Bool.false_eq_true, ↓reduceIte] at hGe hInCur hNotEar h1 ⊢
        simpa only [nextPrev, hNotEar, eq_false three_ne_two, ↓reduceIte, ↓reduceDIte, Nat.sub_lt_left_of_lt_add hGe hInCur] using h1
    · have h2 := hRestF ch r col (Nat.le_of_not_lt hInCur) (hSumEq ▸ hLt)
      rcases hAxis with rfl | rfl
      · simp only [↓reduceDIte, ↓reduceIte, step, beq_self_eq_true] at hGe hInCur h2 ⊢
        simpa only [Nat.not_lt.mpr (Nat.le_sub_of_add_le (Nat.add_comm d.h axOff ▸ Nat.le_of_not_lt hInCur)), ↓reduceDIte, Nat.sub_sub] using h2
      · simp only [eq_false three_ne_two, ↓reduceDIte, step, three_beq_two, Bool.false_eq_true, ↓reduceIte] at hGe hInCur h2 ⊢
        simpa only [Nat.not_lt.mpr (Nat.le_sub_of_add_le (Nat.add_comm d.w axOff ▸ Nat.le_of_not_lt hInCur)), ↓reduceDIte, Nat.sub_sub] using h2

-- ============================================================================
-- 3b. SOK Channel-Split Dense Conv Soundness (Pattern 1A & Pattern 1B)
-- ============================================================================

/-- Every collected SOK output slice `(r, sd, c0)` is valid and matches the corresponding
    channel slice `[c0, c0 + sd.c)` of `fullOutT` in `st`. -/
def SokSlicesMatch (st : ProgState) (outDims : TensorDims) (fullOutT : Tensor UInt16 outDims)
    (slices : List (MemRegion × TensorDims × Nat)) : Prop :=
  ∀ r sd c0, (r, sd, c0) ∈ slices →
    ∃ (hH : sd.h = outDims.h) (hW : sd.w = outDims.w) (_hC : 0 < sd.c) (hBound : c0 + sd.c ≤ outDims.c),
      RegionValid r sd ∧
      RegionMatches st r sd (fun ch row col =>
        fullOutT ⟨c0 + ch.val, by have := ch.isLt; omega⟩
          ⟨row.val, hH ▸ row.isLt⟩
          ⟨col.val, hW ▸ col.isLt⟩)

/-- Contiguous partition of channel interval `[lo, hi)` by a list of SOK slices. -/
def SokPartition : Nat → Nat → List (MemRegion × TensorDims × Nat) → Prop
  | lo, hi, [] => lo = hi
  | lo, hi, (_, sd, c0) :: rest =>
    c0 = lo ∧ 0 < sd.c ∧ c0 + sd.c ≤ hi ∧ SokPartition (c0 + sd.c) hi rest

private theorem array_extract_3d_getD {α : Type} (arr : Array α) (d : α)
    {outC inC taps cOff dc ch ci tp : Nat}
    (hSz : arr.size = outC * inC * taps) (hBound : cOff + dc ≤ outC)
    (hCh : ch < dc) (hCi : ci < inC) (hTp : tp < taps) :
    (arr.extract (cOff * inC * taps) ((cOff + dc) * inC * taps)).getD ((ch * inC + ci) * taps + tp) d =
    arr.getD (((cOff + ch) * inC + ci) * taps + tp) d := by
  have hHi : (cOff + dc) * inC * taps ≤ arr.size := by
    rw [hSz]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hBound)
  have hAdd : (cOff + dc) * inC * taps = cOff * inC * taps + dc * inC * taps := by
    rw [Nat.add_mul, Nat.add_mul]
  have hOffEq : cOff * inC * taps + ((ch * inC + ci) * taps + tp) = ((cOff + ch) * inC + ci) * taps + tp := by
    simp only [Nat.add_mul, Nat.add_assoc]
  rw [hAdd, array_extract_add_getD arr d (hAdd ▸ hHi) (mul_add_lt_mul (mul_add_lt_mul hCh hCi) hTp), hOffEq]

private theorem sokSlicesMatch_cons_frame {st st1 : ProgState} {outDims : TensorDims} {fullOutT : Tensor UInt16 outDims}
    {acc : List (MemRegion × TensorDims × Nat)} {dst : MemRegion} {dc cOff taskId : Nat} {stages : List L2Range} {sliceLoc allLoc : LiveLocMap}
    (hDcPos : 0 < dc) (hDcBound : cOff + dc ≤ outDims.c) (hDstV : RegionValid dst { outDims with c := dc })
    (hDstM : RegionMatches st1 dst { outDims with c := dc } (fun ch row col => fullOutT ⟨cOff + ch.val, add_lt_of_lt_bound ch.isLt hDcBound⟩ ⟨row.val, row.isLt⟩ ⟨col.val, col.isLt⟩))
    (hAccM : SokSlicesMatch st outDims fullOutT acc) (hSliceLoc : ∀ r sd c0, (r, sd, c0) ∈ acc → (0, r, sd, true) ∈ sliceLoc)
    (hSub : ∀ e ∈ sliceLoc, e ∈ allLoc) (hDisj : checkDisjointAll dst { outDims with c := dc } taskId allLoc = .ok ())
    (hStage : checkStageDisjointAll stages taskId allLoc = .ok ()) (hFrame : FramePred dst { outDims with c := dc } stages st st1) :
    SokSlicesMatch st1 outDims fullOutT ((dst, { outDims with c := dc }, cOff) :: acc) := fun r sd c0 hm => by
  rcases List.mem_cons.mp hm with heq | hm'
  · cases heq; exact ⟨rfl, rfl, hDcPos, hDcBound, hDstV, hDstM⟩
  · obtain ⟨hsh, hsw, hsc, hsb, hrv, hrm⟩ := hAccM r sd c0 hm'; have hInAll := hSub _ (hSliceLoc r sd c0 hm')
    exact ⟨hsh, hsw, hsc, hsb, hrv, hFrame r sd _ hrv hrm (checkDisjointAll_elim hDisj 0 r sd true hInAll) (checkStageDisjointAll_elim hStage 0 r sd true hInAll)⟩

private def SokCollectPost (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface) (totalTasks : Nat) (outDims : TensorDims)
    (fullOutT : Tensor UInt16 outDims) (vEnv : DagEnv) (baseLoc : LiveLocMap) (forbidOutputSurf : Bool)
    (taskId nextTaskId : Nat) (tasks remTasks : List DecodedTask) (slices : List (MemRegion × TensorDims × Nat)) (st : ProgState) : Prop :=
  ∃ (tsConsumed : List DecodedTask) (stFinal : ProgState), tasks = tsConsumed ++ remTasks ∧ nextTaskId = taskId + tsConsumed.length ∧
    Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧ LiveStateMatch out0 vEnv baseLoc stFinal ∧
    SokSlicesMatch stFinal outDims fullOutT slices ∧ SokPartition 0 outDims.c slices ∧ stFinal.inputs = st.inputs ∧
    (forbidOutputSurf = true → stFinal.outputs = st.outputs)

private theorem sok_done_return {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks : Nat}
    {outDims : TensorDims} {fullOutT : Tensor UInt16 outDims} {vEnv : DagEnv} {baseLoc : LiveLocMap} {forbidOutputSurf : Bool}
    {cOff taskId nextTaskId : Nat} {acc slices : List (MemRegion × TensorDims × Nat)} {tasks remTasks : List DecodedTask} {st : ProgState} {cond : Bool} {errMsg : String}
    (hInv : LiveStateMatch out0 vEnv baseLoc st) (hAccM : SokSlicesMatch st outDims fullOutT acc) (hPart : SokPartition 0 cOff acc.reverse)
    (hVal : (if (cOff == outDims.c && cond) = true then Except.ok (acc.reverse, taskId, tasks) else Except.error errMsg) = Except.ok (slices, nextTaskId, remTasks)) :
    SokCollectPost hwx info out0 totalTasks outDims fullOutT vEnv baseLoc forbidOutputSurf taskId nextTaskId tasks remTasks slices st := by
  obtain ⟨hDone, hEq⟩ := except_ite_ok_error hVal
  rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩; rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hDone
  exact ⟨[], st, rfl, rfl, rfl, hInv, fun r sd c0 hm => hAccM r sd c0 (List.mem_reverse.mp hm), hDone.1 ▸ hPart, rfl, fun _ => rfl⟩

private theorem sok_recover_src
    {out0 : ValidatedSurface} {vEnv : DagEnv} {baseLoc : LiveLocMap} {st : ProgState}
    {inDims : TensorDims} {srcReg : MemRegion} {t : Tensor UInt16 inDims}
    (hInv : LiveStateMatch out0 vEnv baseLoc st)
    (hSrcInBase : ∃ inId srcNorm, (inId, srcReg, inDims, srcNorm) ∈ baseLoc ∧
      lookupDagVal vEnv inId = some ⟨inDims, t⟩) :
    RegionMatches st srcReg inDims t := by
  rcases hSrcInBase with ⟨inId, srcNorm, hSrcMem, hSrcLu⟩
  exact elimLive hInv hSrcMem fun _ t' ht'Lu hSrcM' _ => by
    rw [hSrcLu] at ht'Lu
    exact (eq_of_heq (Sigma.mk.inj (Option.some.inj ht'Lu)).2) ▸ hSrcM'

private theorem sokPartition_snoc :
    ∀ {xs : List (MemRegion × TensorDims × Nat)} {lo mid hi : Nat} {r : MemRegion} {sd : TensorDims},
      SokPartition lo mid xs → 0 < sd.c → mid + sd.c = hi →
      SokPartition lo hi (xs ++ [(r, sd, mid)]) := by
  intro xs
  induction xs with
  | nil =>
    intro lo mid hi r sd hP hc hEq
    dsimp only [SokPartition] at hP ⊢; subst hP; exact ⟨rfl, hc, Nat.le_of_eq hEq, hEq⟩
  | cons hd tl ih =>
    intro lo mid hi r sd hP hc hEq
    rcases hd with ⟨r0, sd0, c0⟩
    rcases hP with ⟨h1, h2, h3, hRest⟩
    exact ⟨h1, h2, Nat.le_trans h3 (hEq ▸ Nat.le_add_right _ _), ih hRest hc hEq⟩

private theorem sokPartition_mem_of_lt :
    ∀ {xs : List (MemRegion × TensorDims × Nat)} {lo hi ch : Nat},
      SokPartition lo hi xs → lo ≤ ch → ch < hi →
      ∃ r sd c0, (r, sd, c0) ∈ xs ∧ c0 ≤ ch ∧ ch < c0 + sd.c := by
  intro xs
  induction xs with
  | nil =>
    intro lo hi ch hP hLo hHi
    dsimp only [SokPartition] at hP; exact absurd (Nat.lt_of_le_of_lt hLo (hP ▸ hHi)) (Nat.lt_irrefl _)
  | cons hd tl ih =>
    intro lo hi ch hP hLo hHi
    rcases hd with ⟨r0, sd0, c0⟩
    rcases hP with ⟨h1, _, _, hRest⟩
    by_cases hlt : ch < c0 + sd0.c
    · exact ⟨r0, sd0, c0, List.mem_cons_self .., h1.symm ▸ hLo, hlt⟩
    · obtain ⟨r, sd, c, hm, hL, hU⟩ := ih hRest (Nat.le_of_not_lt hlt) hHi
      exact ⟨r, sd, c, List.mem_cons_of_mem _ hm, hL, hU⟩

private theorem forIn_except_guard_list {α : Type} (p : α → Bool) (msg : α → String)
    (xs : List α)
    (hOk : forIn xs () (fun x _ => do guardOk (p x) (msg x); pure (ForInStep.yield ())) = .ok ()) :
    ∀ x ∈ xs, p x = true :=
  fun x hm => guardOk_ok_dag (forIn_list_except_unit hOk x hm)

private theorem shiftBiasWordsList?_props {sh : UInt16} :
    ∀ {ws us : List UInt16}, shiftBiasWordsList? sh ws = some us →
      us.length = ws.length ∧
      ∀ i (hi : i < ws.length), shiftBiasWord? sh ws[i] = us[i]? := by
  intro ws
  induction ws with
  | nil => intro us h; cases h; exact ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons w ws ih =>
    intro us h
    unfold shiftBiasWordsList? at h
    cases hw : shiftBiasWord? sh w with
    | none => rw [hw] at h; cases h
    | some u =>
      rw [hw] at h
      cases hws : shiftBiasWordsList? sh ws with
      | none => rw [hws] at h; cases h
      | some us' =>
        rw [hws] at h; cases h
        rcases ih hws with ⟨hlen, hget⟩
        refine ⟨by simp only [List.length_cons, hlen], fun i hi => ?_⟩
        cases i with | zero => exact hw | succ i' => exact hget i' (Nat.lt_of_succ_lt_succ hi)

private theorem shiftBiasWordsList?_of_forall {sh : UInt16} :
    ∀ {ws : List UInt16} {f : Nat → UInt16},
      (∀ i (hi : i < ws.length), shiftBiasWord? sh ws[i] = some (f i)) →
      ∃ us : List UInt16, shiftBiasWordsList? sh ws = some us ∧
        us.length = ws.length ∧
        ∀ i, i < ws.length → us[i]? = some (f i) := by
  intro ws
  induction ws with
  | nil => intro _ _; exact ⟨[], rfl, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons w ws ih =>
    intro f hall
    have h0 : shiftBiasWord? sh w = some (f 0) := hall 0 (Nat.zero_lt_succ _)
    obtain ⟨us', hws, hlen, hget⟩ := ih (f := fun j => f (j + 1)) fun j hj => hall (j + 1) (Nat.succ_lt_succ hj)
    refine ⟨f 0 :: us', by unfold shiftBiasWordsList?; rw [h0, hws], by simp only [List.length_cons, hlen], fun i hi => ?_⟩
    cases i with | zero => rfl | succ i' => exact hget i' (Nat.lt_of_succ_lt_succ hi)

private theorem effectiveConvBias?_slice {cout cOff dc : Nat}
    {bias? : Option (Array UInt16)} {act : ConvActDesc} {effBias? : Option (Array UInt16)}
    (hEff : effectiveConvBias? cout bias? act = some effBias?)
    (hBSz : ∀ b, bias? = some b → b.size = cout) (hBound : cOff + dc ≤ cout) :
    ∃ sliceEffBias?,
      effectiveConvBias? dc (bias?.map fun b => b.extract cOff (cOff + dc)) act = some sliceEffBias? ∧
      ∀ ch, ch < dc →
        (match (generalizing := false) sliceEffBias? with | none => 0x0000 | some b => b.getD ch 0x0000) =
        (match (generalizing := false) effBias? with | none => 0x0000 | some b => b.getD (cOff + ch) 0x0000) := by
  unfold effectiveConvBias? at hEff ⊢
  cases hSh : act.inputShift? with
  | none =>
    simp only [hSh, Option.some.injEq] at hEff ⊢; subst hEff
    refine ⟨bias?.map fun b => b.extract cOff (cOff + dc), rfl, fun ch hch => ?_⟩
    cases hbi : bias? with
    | none => rfl
    | some b => simp only [Option.map_some]; exact array_extract_add_getD b 0x0000 ((hBSz b hbi).symm ▸ hBound) hch
  | some sh =>
    simp only [hSh] at hEff ⊢
    cases hFin : f16IsFinite sh with | false => rw [hFin] at hEff; cases hEff | true =>
    simp only [hFin, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEff ⊢
    cases hbi : bias? with
    | none =>
      simp only [hbi, Option.map_none, Option.some.injEq] at hEff ⊢; subst hEff
      exact ⟨some (Array.replicate dc sh), rfl, fun ch hch => by
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, hch, add_lt_of_lt_bound hch hBound, ↓reduceIte]⟩
    | some b =>
      have hBSz' := hBSz b hbi; have hBoundB : cOff + dc ≤ b.size := hBSz'.symm ▸ hBound
      simp only [hbi, Option.map_some, hBSz', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hEff ⊢
      cases hList : shiftBiasWordsList? sh b.toList with | none => rw [hList] at hEff; cases hEff | some fullUs =>
      simp only [hList, Option.map_some, Option.some.injEq] at hEff; subst hEff
      rcases shiftBiasWordsList?_props hList with ⟨hFullLen, hFullGet⟩
      let bSlice := b.extract cOff (cOff + dc)
      have hSliceSz : bSlice.size = dc := array_extract_add_size b hBoundB
      have hSliceLen : bSlice.toList.length = dc := by rw [Array.length_toList]; exact hSliceSz
      have hSliceAll : ∀ i (hi : i < bSlice.toList.length), shiftBiasWord? sh bSlice.toList[i] = some (fullUs.getD (cOff + i) 0x0000) := by
        intro i hi; have hiDc : i < dc := hSliceLen ▸ hi; have hiB := add_lt_of_lt_bound hiDc hBoundB
        have h1 : bSlice.getD i 0x0000 = b.getD (cOff + i) 0x0000 := array_extract_add_getD b 0x0000 hBoundB hiDc
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (hSliceSz.symm ▸ hiDc),
          Array.getElem?_eq_getElem hiB, Option.getD_some] at h1
        have hlt : cOff + i < fullUs.length := hFullLen.symm ▸ Array.length_toList ▸ hiB
        have hfg := hFullGet (cOff + i) (Array.length_toList ▸ hiB); rw [List.getElem?_eq_getElem hlt] at hfg
        rw [show bSlice.toList[i] = b.toList[cOff + i]'(Array.length_toList ▸ hiB) by simpa only [Array.getElem_toList] using h1]
        simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] using hfg
      obtain ⟨sliceUs, hSliceList, _, hSliceUsGet⟩ := shiftBiasWordsList?_of_forall hSliceAll
      have hSliceBne : (bSlice.size != dc) = false := by rw [hSliceSz, bne_self_eq_false]
      simp only [bSlice] at hSliceBne hSliceList
      simp only [hSliceBne, Bool.false_eq_true, ↓reduceIte, hSliceList, Option.map_some]
      exact ⟨some sliceUs.toArray, rfl, fun ch hch => by
        have h2l : cOff + ch < fullUs.length := hFullLen.symm ▸ Array.length_toList ▸ add_lt_of_lt_bound hch hBoundB
        simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, hSliceUsGet ch (hSliceLen.symm ▸ hch),
          Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2l]⟩

private theorem evalNeConvPixel_shift_oc
    {hin win cinW kh kw sy sx pt pl cOff oc oy ox : Nat}
    {readIn : Nat → Nat → Nat → UInt16}
    {w1 w2 : Nat → Nat → Nat → UInt16} {b1 b2 : Nat → UInt16}
    (hB : b1 oc = b2 (cOff + oc))
    (hW : ∀ ci < cinW, ∀ tp < kh * kw, ∀ x : UInt16,
      macProd x (w1 oc ci tp) = macProd x (w2 (cOff + oc) ci tp)) :
    evalNeConvPixel hin win cinW kh kw sy sx pt pl false readIn w1 b1 oc oy ox =
    evalNeConvPixel hin win cinW kh kw sy sx pt pl false readIn w2 b2 (cOff + oc) oy ox :=
  evalNeConvPixel_congr (weightAt2 := fun o ci tp => w2 (cOff + o) ci tp) (biasAt2 := fun o => b2 (cOff + o))
    hB hW (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ _ _ _ _ => rfl)

section Sok
variable {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks : Nat}
  {outDims : TensorDims} {vEnv : DagEnv} {baseLoc : LiveLocMap} {forbidOutputSurf : Bool}

private theorem sok_collect_step_glue {fullOutT : Tensor UInt16 outDims} {sliceLoc : LiveLocMap}
    {cOff dc taskId nextTaskId : Nat} {task : DecodedTask} {rest remTasks : List DecodedTask}
    {dst : MemRegion} {stages : List L2Range} {acc slices : List (MemRegion × TensorDims × Nat)} {st st1 : ProgState}
    (hDcPos : 0 < dc) (hDcBound : cOff + dc ≤ outDims.c) (hStep1 : Machine.stepTask hwx info totalTasks taskId task st = .ok st1)
    (hDstV : RegionValid dst { outDims with c := dc }) (hOuts1 : ∃ y, st1.outputs = #[(out0, y)])
    (hDstM1 : RegionMatches st1 dst { outDims with c := dc } (fun ch row col => fullOutT ⟨cOff + ch.val, add_lt_of_lt_bound ch.isLt hDcBound⟩ ⟨row.val, row.isLt⟩ ⟨col.val, col.isLt⟩))
    (hOutPres1 : OutputsPreservedOutside out0 dst { outDims with c := dc } st st1) (hFrame1 : FramePred dst { outDims with c := dc } stages st st1)
    (hNoOutF : forbidOutputSurf = true → ∀ a sp, dst.target ≠ .outputSurf a sp)
    (hDisjAll : checkDisjointAll dst { outDims with c := dc } taskId (sliceLoc ++ baseLoc) = .ok ())
    (hStageAll : checkStageDisjointAll stages taskId (sliceLoc ++ baseLoc) = .ok ())
    (hInv : LiveStateMatch out0 vEnv baseLoc st) (hAccM : SokSlicesMatch st outDims fullOutT acc) (hPart : SokPartition 0 cOff acc.reverse)
    (hSliceLoc : ∀ r sd c0, (r, sd, c0) ∈ acc → (0, r, sd, true) ∈ sliceLoc)
    (hRec : LiveStateMatch out0 vEnv baseLoc st1 → SokSlicesMatch st1 outDims fullOutT ((dst, { outDims with c := dc }, cOff) :: acc) →
      SokPartition 0 (cOff + dc) ((dst, { outDims with c := dc }, cOff) :: acc).reverse →
      (∀ r sd c0, (r, sd, c0) ∈ (dst, { outDims with c := dc }, cOff) :: acc → (0, r, sd, true) ∈ (0, dst, { outDims with c := dc }, true) :: sliceLoc) →
      SokCollectPost hwx info out0 totalTasks outDims fullOutT vEnv baseLoc forbidOutputSurf (taskId + 1) nextTaskId rest remTasks slices st1) :
    SokCollectPost hwx info out0 totalTasks outDims fullOutT vEnv baseLoc forbidOutputSurf taskId nextTaskId (task :: rest) remTasks slices st := by
  have hInv1 := liveStateMatch_frame hInv hOuts1 (fun _ h => List.mem_append_right _ h) hDisjAll hStageAll hFrame1
  have hAccM1 := sokSlicesMatch_cons_frame hDcPos hDcBound hDstV hDstM1 hAccM hSliceLoc (fun _ h => List.mem_append_left _ h) hDisjAll hStageAll hFrame1
  have hPart1 : SokPartition 0 (cOff + dc) ((dst, { outDims with c := dc }, cOff) :: acc).reverse := by rw [List.reverse_cons]; exact sokPartition_snoc hPart hDcPos rfl
  have hSliceLoc1 : ∀ r sd c0, (r, sd, c0) ∈ (dst, { outDims with c := dc }, cOff) :: acc → (0, r, sd, true) ∈ (0, dst, { outDims with c := dc }, true) :: sliceLoc := fun r sd c0 hm => by
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (hSliceLoc r sd c0 hm')
  rcases hRec hInv1 hAccM1 hPart1 hSliceLoc1 with ⟨tsRest, stFinal, hTasksRest, hNextId, hRunRest, hInvF, hSlicesF, hPartF, hInF, hOutF⟩
  exact ⟨task :: tsRest, stFinal, by rw [hTasksRest]; rfl, by rw [hNextId, add_len_cons], by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
    hInvF, hSlicesF, hPartF, hInF.trans hOutPres1.1, fun hF => (hOutF hF).trans (hOutPres1.2.1 (hNoOutF hF))⟩

private theorem collectSokConvSlices_sound {inDims : TensorDims} {kh kw sy sx pt pl : Nat}
    {weights : Array UInt16} {bias? : Option (Array UInt16)} {act : ConvActDesc} {effBias? : Option (Array UInt16)}
    {srcReg : MemRegion} {t : Tensor UInt16 inDims}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) (_hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hSy : sy = 1 ∨ sy = 2) (hSx : sx = 1 ∨ sx = 2) (hActV : act.Valid) (hEff : effectiveConvBias? outDims.c bias? act = some effBias?)
    (hWSz : weights.size = outDims.c * inDims.c * (kh * kw)) (hBSz : ∀ b, bias? = some b → b.size = outDims.c)
    (hSrcInBase : ∃ inId srcNorm, (inId, srcReg, inDims, srcNorm) ∈ baseLoc ∧ lookupDagVal vEnv inId = some ⟨inDims, t⟩) :
    let taps := kh * kw
    let readIn (ch y x : Nat) : UInt16 := if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000
    let weightAt (oc ci tp : Nat) : UInt16 := weights.getD ((oc * inDims.c + ci) * taps + tp) 0x0000
    let biasAt (oc : Nat) : UInt16 := match (generalizing := false) effBias? with | none => 0x0000 | some b => b.getD oc 0x0000
    let fullOutT : Tensor UInt16 outDims := fun ch row col => act.eval (evalNeConvPixel inDims.h inDims.w inDims.c kh kw sy sx pt pl false readIn weightAt biasAt ch.val row.val col.val)
    ∀ (tasks : List DecodedTask) {cOff taskId nextTaskId : Nat} {acc slices : List (MemRegion × TensorDims × Nat)} {sliceLoc : LiveLocMap} {remTasks : List DecodedTask} {st : ProgState},
      LiveStateMatch out0 vEnv baseLoc st → SokSlicesMatch st outDims fullOutT acc → SokPartition 0 cOff acc.reverse →
      (∀ r sd c0, (r, sd, c0) ∈ acc → (0, r, sd, true) ∈ sliceLoc) →
      collectSokConvSlices hwx info out0 totalTasks inDims outDims kh kw sy sx pt pl weights bias? act srcReg baseLoc cOff taskId tasks acc sliceLoc forbidOutputSurf = .ok (slices, nextTaskId, remTasks) →
      SokCollectPost hwx info out0 totalTasks outDims fullOutT vEnv baseLoc forbidOutputSurf taskId nextTaskId tasks remTasks slices st := by
  intro taps readIn weightAt biasAt fullOutT tasks; induction tasks with
  | nil =>
    intro cOff taskId nextTaskId acc slices sliceLoc remTasks st hInv hAccM hPart _ hVal; unfold collectSokConvSlices at hVal
    by_cases hGe : cOff ≥ outDims.c <;> simp only [hGe, ↓reduceIte] at hVal
    · exact sok_done_return hInv hAccM hPart hVal
    · cases hVal
  | cons task rest ih =>
    intro cOff taskId nextTaskId acc slices sliceLoc remTasks st hInv hAccM hPart hSliceLoc hVal; unfold collectSokConvSlices at hVal
    by_cases hGe : cOff ≥ outDims.c
    · simp only [hGe, ↓reduceIte] at hVal; exact sok_done_return hInv hAccM hPart hVal
    · simp only [hGe, ↓reduceIte] at hVal
      refine eguard hVal fun hNodupB hV1 => eguardKind hV1 fun hCls hV2 => ebind hV2 fun dTup _ hV3 => ?_; clear hVal hV1 hV2
      rcases dTup with ⟨_, _, _, dc, _, _⟩
      refine eguard hV3 fun hDcOk hV4 => ebindPair hV4 fun dst stages hConv hV5 => eguardForbid hV5 fun hNoOutF hV6 => ebindDisj hV6 fun hDisjAll hStageAll hRecVal => ?_; clear hV3 hV4 hV5 hV6
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hDcOk; rcases hDcOk with ⟨hDcPos, hDcBound⟩
      obtain ⟨sliceEffBias?, hSliceEff, hSliceChEq⟩ := effectiveConvBias?_slice hEff hBSz hDcBound
      obtain ⟨hDstV, st1, hStepNeConv, hOuts1, hDstM1, hOutPres1, hFrame1⟩ :=
        validateDagNeConv_sound (isDw := false) (outDims := { outDims with c := dc }) (hx := 1) (vy := 1) (edgePad := false)
          ⟨hDcPos, hOutPos.2.1, hOutPos.2.2⟩ hSy hSx (fun hc => by cases hc) hActV (by simpa only [Nat.mul_one] using hSliceEff) hInv.1 (sok_recover_src hInv hSrcInBase) hConv
      have hDstM1' : RegionMatches st1 dst { outDims with c := dc } (fun ch row col => fullOutT ⟨cOff + ch.val, add_lt_of_lt_bound ch.isLt hDcBound⟩ ⟨row.val, row.isLt⟩ ⟨col.val, col.isLt⟩) := by
        rcases hDstM1 with ⟨buf1, hRead1, hElem1⟩
        refine ⟨buf1, hRead1, fun ch row col => (hElem1 ch row col).trans (congrArg some ?_)⟩
        dsimp only [fullOutT]; simp only [Nat.div_one, Nat.mod_one, Nat.mul_one, Nat.add_zero, Bool.false_eq_true, ↓reduceIte]
        exact congrArg act.eval (evalNeConvPixel_shift_oc (cOff := cOff) (hSliceChEq ch.val ch.isLt) fun ci hci tp htp _ => by
          dsimp only [weightAt]; rw [array_extract_3d_getD weights 0x0000 hWSz hDcBound ch.isLt hci htp])
      exact sok_collect_step_glue hDcPos hDcBound (by rw [stepTask_of_nodup hNodupB, hCls]; exact hStepNeConv)
        hDstV hOuts1 hDstM1' hOutPres1 hFrame1 hNoOutF hDisjAll hStageAll hInv hAccM hPart hSliceLoc (fun h1 h2 h3 h4 => ih h1 h2 h3 h4 hRecVal)

private theorem foldQuantBiasesExact_size {storedScales biasWords : Array UInt16} {scalePexp bShift : Nat} {forcedShift? : Option Nat} {folded : Array UInt16}
    (hFold : Vane.Quant.foldQuantBiasesExact storedScales scalePexp biasWords forcedShift? = .ok (bShift, folded)) : folded.size = biasWords.size := by
  unfold Vane.Quant.foldQuantBiasesExact at hFold
  have hFold := (except_ite_error_ok (except_ite_error_ok (except_ite_prop_error_ok (except_ite_error_ok hFold).2).2).2).2
  cases forcedShift? with
  | none => rcases except_ite_ok_error hFold with ⟨_, hEq⟩; cases (Prod.mk.inj hEq).2; simp only [Array.size_map, Array.size_ofFn]
  | some fs =>
    dsimp only at hFold; by_cases hGt : fs > maxQuantBiasShift <;> simp only [hGt, ↓reduceIte] at hFold
    · cases hFold
    · rcases except_ite_ok_error hFold with ⟨_, hEq⟩; cases (Prod.mk.inj hEq).2; simp only [Array.size_map, Array.size_ofFn]

private theorem evalNeConvQuantIntPixel_shift_oc {hin win cin kh kw pt pl : Nat} {wKind : UInt32} {hasZP biasInKernel : Bool}
    {scalePexp biasShift cOff oc oy ox : Nat} {relu : Bool} {readIn : Nat → Nat → Nat → UInt16}
    {code1 code2 : Nat → Nat → Nat → UInt8} {zp1 zp2 : Nat → UInt8} {sc1 sc2 bias1 bias2 : Nat → UInt16}
    (hBias : biasInKernel = true → bias1 oc = bias2 (cOff + oc)) (hSc : sc1 oc = sc2 (cOff + oc))
    (hCode : ∀ ci < cin, ∀ ky < kh, ∀ kx < kw, code1 oc ci (ky * kw + kx) = code2 (cOff + oc) ci (ky * kw + kx)) (hZp : zp1 oc = zp2 (cOff + oc)) :
    evalNeConvQuantIntPixel hin win cin kh kw pt pl wKind hasZP biasInKernel scalePexp biasShift relu readIn code1 zp1 sc1 bias1 oc oy ox =
    evalNeConvQuantIntPixel hin win cin kh kw pt pl wKind hasZP biasInKernel scalePexp biasShift relu readIn code2 zp2 sc2 bias2 (cOff + oc) oy ox :=
  evalNeConvQuantIntPixel_congr (code2 := fun o ci tp => code2 (cOff + o) ci tp) (zp2 := fun o => zp2 (cOff + o))
    (sc2 := fun o => sc2 (cOff + o)) (bias2 := fun o => bias2 (cOff + o)) hBias hSc (fun _ _ _ _ => Iff.rfl) (fun ci hci ky hky kx hkx _ _ => by rw [hCode ci hci ky hky kx hkx, hZp])

private theorem evalNeConvQuantTensor_slice {inDims : TensorDims} {kh kw pt pl cOff dc : Nat}
    {qWeights : QuantConvWeights} {bias? : Option (Array UInt16)} {forcedBShift? : Option Nat} {act : ConvActDesc}
    {t : Tensor UInt16 inDims} {fullOutT : Tensor UInt16 outDims}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) (hDcPos : 0 < dc) (hDcBound : cOff + dc ≤ outDims.c)
    (hQWValid : qWeights.Valid outDims.c inDims.c (kh * kw)) (hBSz : ∀ b, bias? = some b → b.size = outDims.c)
    (hEvalQ : evalNeConvQuantTensor inDims outDims kh kw pt pl qWeights bias? act t = some fullOutT)
    (hForced : match (generalizing := false) qWeights, bias? with
      | .int _ _ storedScales scalePexp _ fbs?, some b => ∃ bShift folded, Vane.Quant.foldQuantBiasesExact storedScales scalePexp b fbs? = .ok (bShift, folded) ∧ forcedBShift? = some bShift
      | _, _ => forcedBShift? = none) :
    evalNeConvQuantTensor inDims { outDims with c := dc } kh kw pt pl (sliceQuantConvWeights qWeights cOff dc inDims.c (kh * kw) forcedBShift?)
      (bias?.map fun b => b.extract cOff (cOff + dc)) act t =
    some (fun ch row col => fullOutT ⟨cOff + ch.val, add_lt_of_lt_bound ch.isLt hDcBound⟩ ⟨row.val, row.isLt⟩ ⟨col.val, col.isLt⟩) := by
  let sliceOutDims : TensorDims := { outDims with c := dc }
  cases hQW : qWeights with
  | pal wWidth pal codes =>
    rw [hQW] at hEvalQ hQWValid; rcases hQWValid with ⟨_, _, _, hCSz, _⟩
    unfold evalNeConvQuantTensor at hEvalQ ⊢; simp only [sliceQuantConvWeights, Option.some.injEq] at hEvalQ ⊢
    funext ch row col; rw [← hEvalQ]; dsimp only; apply congrArg act.eval
    refine evalNeConvPixel_shift_oc (cOff := cOff) ?_ fun ci hci tp htp _ => by rw [array_extract_3d_getD codes 0 hCSz hDcBound ch.isLt hci htp]
    cases hbi : bias? with | none => rfl | some b => simpa only [Option.map_some] using array_extract_add_getD b 0x0000 ((hBSz b hbi).symm ▸ hDcBound) ch.isLt
  | int wKind codes storedScales scalePexp zeroPoints? fbs? =>
    rw [hQW] at hEvalQ hQWValid hForced; rcases hQWValid with ⟨_, hCSz, hScSz, _, _, hZpSz, _⟩
    let scSlice := if storedScales.size > 1 then storedScales.extract cOff (cOff + dc) else storedScales
    have hScAt : ∀ (ch : Fin sliceOutDims.c),
        (if scSlice.size == 1 then scSlice.getD 0 0x3c00 else scSlice.getD ch.val 0x3c00) =
        (if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD (cOff + ch.val) 0x3c00) := fun ch => by
      rcases hScSz with h1 | hEq
      · have hEqS : scSlice = storedScales := by simp only [scSlice, h1, Nat.lt_irrefl, ↓reduceIte]
        rw [hEqS, h1]; rfl
      · by_cases hgt : storedScales.size > 1
        · have hEx : scSlice = storedScales.extract cOff (cOff + dc) := by simp only [scSlice, hgt, ↓reduceIte]
          have hBoundSc : cOff + dc ≤ storedScales.size := hEq.symm ▸ hDcBound
          have hExSz : scSlice.size = dc := hEx ▸ array_extract_add_size storedScales hBoundSc
          simp only [beq_false_of_ne (Nat.ne_of_gt hgt), Bool.false_eq_true, ↓reduceIte]
          by_cases hdc1 : dc = 1
          · have hch0 : ch.val = 0 := Nat.lt_one_iff.mp (by rw [← hdc1]; exact ch.isLt)
            rw [hExSz, hEx, hdc1, hch0]; simp only [beq_self_eq_true, ↓reduceIte]
            exact array_extract_add_getD storedScales 0x3c00 (hdc1 ▸ hBoundSc) Nat.zero_lt_one
          · rw [beq_false_of_ne (hExSz.symm ▸ hdc1)]; simp only [Bool.false_eq_true, ↓reduceIte, hEx]; exact array_extract_add_getD storedScales 0x3c00 hBoundSc ch.isLt
        · have h1 : storedScales.size = 1 := Nat.le_antisymm (Nat.le_of_not_lt hgt) (hEq.symm ▸ hOutPos.1)
          have hEqS : scSlice = storedScales := by simp only [scSlice, h1, Nat.lt_irrefl, ↓reduceIte]
          rw [hEqS, h1]; rfl
    have hZpAt : ∀ (ch : Fin sliceOutDims.c), (match Option.map (fun zps => zps.extract cOff (cOff + dc)) zeroPoints? with | none => (0 : UInt8) | some zps => zps.getD ch.val 0) =
        (match (generalizing := false) zeroPoints? with | none => 0 | some zps => zps.getD (cOff + ch.val) 0) := fun ch => by
      cases hzp : zeroPoints? with | none => rfl | some zps => simpa only [Option.map_some] using array_extract_add_getD zps 0 ((hZpSz zps hzp).symm ▸ hDcBound) ch.isLt
    have hHasZP : (zeroPoints?.map fun zps => zps.extract cOff (cOff + dc)).isSome = zeroPoints?.isSome := by cases zeroPoints? <;> rfl
    cases hbi : bias? with
    | none =>
      rw [hbi] at hEvalQ; unfold evalNeConvQuantTensor at hEvalQ ⊢; simp only [sliceQuantConvWeights, Option.map_none, Option.some.injEq] at hEvalQ ⊢
      funext ch row col; rw [← hEvalQ, hHasZP]; dsimp only; apply congrArg act.eval
      exact evalNeConvQuantIntPixel_shift_oc (cOff := cOff) (fun hc => by cases hc) (hScAt ch) (fun ci hci ky hky kx hkx => array_extract_3d_getD codes 0 hCSz hDcBound ch.isLt hci (mul_add_lt_mul hky hkx)) (hZpAt ch)
    | some b =>
      rw [hbi] at hEvalQ hForced; rcases hForced with ⟨bShift, folded, hFold, hFbsEq⟩
      have hbLen : b.size = outDims.c := hBSz b hbi
      have hFoldSl := foldQuantBiasesExact_slice hFold hDcPos (hbLen.symm ▸ hDcBound)
      have hFoldedSz : folded.size = outDims.c := (foldQuantBiasesExact_size hFold).trans hbLen
      unfold evalNeConvQuantTensor at hEvalQ ⊢; simp only [sliceQuantConvWeights, Option.map_some, hFold, hFbsEq] at hEvalQ ⊢
      rw [hFoldSl]; simp only [Option.some.injEq] at hEvalQ ⊢; funext ch row col; rw [← hEvalQ, hHasZP]; dsimp only; apply congrArg act.eval
      exact evalNeConvQuantIntPixel_shift_oc (cOff := cOff) (fun _ => array_extract_add_getD folded 0x0000 (hFoldedSz.symm ▸ hDcBound) ch.isLt) (hScAt ch)
        (fun ci hci ky hky kx hkx => array_extract_3d_getD codes 0 hCSz hDcBound ch.isLt hci (mul_add_lt_mul hky hkx)) (hZpAt ch)

private theorem collectSokQuantConvSlices_sound {inDims : TensorDims} {kh kw pt pl : Nat}
    {qWeights : QuantConvWeights} {bias? : Option (Array UInt16)} {forcedBShift? : Option Nat} {act : ConvActDesc}
    {srcReg : MemRegion} {t : Tensor UInt16 inDims} {fullOutT : Tensor UInt16 outDims}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) (hActV : act.Valid)
    (hQWValid : qWeights.Valid outDims.c inDims.c (kh * kw)) (hBSz : ∀ b, bias? = some b → b.size = outDims.c)
    (hEvalQ : evalNeConvQuantTensor inDims outDims kh kw pt pl qWeights bias? act t = some fullOutT)
    (hForced : match (generalizing := false) qWeights, bias? with
      | .int _ _ storedScales scalePexp _ fbs?, some b => ∃ bShift folded, Vane.Quant.foldQuantBiasesExact storedScales scalePexp b fbs? = .ok (bShift, folded) ∧ forcedBShift? = some bShift
      | _, _ => forcedBShift? = none)
    (hSrcInBase : ∃ inId srcNorm, (inId, srcReg, inDims, srcNorm) ∈ baseLoc ∧ lookupDagVal vEnv inId = some ⟨inDims, t⟩) :
    ∀ (tasks : List DecodedTask) {cOff taskId nextTaskId : Nat} {acc slices : List (MemRegion × TensorDims × Nat)} {sliceLoc : LiveLocMap} {remTasks : List DecodedTask} {st : ProgState},
      LiveStateMatch out0 vEnv baseLoc st → SokSlicesMatch st outDims fullOutT acc → SokPartition 0 cOff acc.reverse →
      (∀ r sd c0, (r, sd, c0) ∈ acc → (0, r, sd, true) ∈ sliceLoc) →
      collectSokQuantConvSlices hwx info out0 totalTasks inDims outDims kh kw pt pl qWeights bias? forcedBShift? act srcReg baseLoc cOff taskId tasks acc sliceLoc forbidOutputSurf = .ok (slices, nextTaskId, remTasks) →
      SokCollectPost hwx info out0 totalTasks outDims fullOutT vEnv baseLoc forbidOutputSurf taskId nextTaskId tasks remTasks slices st := by
  intro tasks; induction tasks with
  | nil =>
    intro cOff taskId nextTaskId acc slices sliceLoc remTasks st hInv hAccM hPart _ hVal; unfold collectSokQuantConvSlices at hVal
    by_cases hGe : cOff ≥ outDims.c <;> simp only [hGe, ↓reduceIte] at hVal
    · exact sok_done_return hInv hAccM hPart hVal
    · cases hVal
  | cons task rest ih =>
    intro cOff taskId nextTaskId acc slices sliceLoc remTasks st hInv hAccM hPart hSliceLoc hVal; unfold collectSokQuantConvSlices at hVal
    by_cases hGe : cOff ≥ outDims.c
    · simp only [hGe, ↓reduceIte] at hVal; exact sok_done_return hInv hAccM hPart hVal
    · simp only [hGe, ↓reduceIte] at hVal
      refine eguard hVal fun hNodupB hV1 => eguardKind hV1 fun hCls hV2 => ebind hV2 fun dTup _ hV3 => ?_; clear hVal hV1 hV2
      rcases dTup with ⟨_, _, _, dc, _, _⟩
      refine eguard hV3 fun hDcOk hV4 => ebindPair hV4 fun dst stages hConv hV5 => eguardForbid hV5 fun hNoOutF hV6 => ebindDisj hV6 fun hDisjAll hStageAll hRecVal => ?_; clear hV3 hV4 hV5 hV6
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hDcOk; rcases hDcOk with ⟨hDcPos, hDcBound⟩
      have hSliceEval := evalNeConvQuantTensor_slice hOutPos hDcPos hDcBound hQWValid hBSz hEvalQ hForced
      obtain ⟨hDstV, st1, hStepNeConv, hOuts1, hDstM1, hOutPres1, hFrame1⟩ :=
        validateDagNeConvQuant_sound (outDims := { outDims with c := dc }) ⟨hDcPos, hOutPos.2.1, hOutPos.2.2⟩ hActV hSliceEval hInv.1 (sok_recover_src hInv hSrcInBase) hConv
      exact sok_collect_step_glue hDcPos hDcBound (by rw [stepTask_of_nodup hNodupB, hCls]; exact hStepNeConv)
        hDstV hOuts1 hDstM1 hOutPres1 hFrame1 hNoOutF hDisjAll hStageAll hInv hAccM hPart hSliceLoc (fun h1 h2 h3 h4 => ih h1 h2 h3 h4 hRecVal)

private theorem checkSokZeroCopy_sound {st : ProgState} {fullOutT : Tensor UInt16 outDims} {taskId : Nat}
    {slices : List (MemRegion × TensorDims × Nat)} {parentReg : MemRegion}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) (hSlicesM : SokSlicesMatch st outDims fullOutT slices)
    (hPart : SokPartition 0 outDims.c slices) (hVal : checkSokZeroCopy outDims taskId slices = .ok parentReg) :
    RegionValid parentReg outDims ∧ RegionMatches st parentReg outDims fullOutT := by
  unfold checkSokZeroCopy at hVal; cases slices with | nil => cases hVal | cons s0 rest =>
  rcases s0 with ⟨dst0, d0, c0⟩
  refine eguardBeq hVal fun hc0 hV1 => eguardLayout hV1 fun hLay0 hV2 => ebind hV2 fun _ _ hV3 => eguard hV3 fun hEq0 hV4 => ebind hV4 fun _ hFor hPure => ?_
  subst hc0; cases hPure; clear hVal hV1 hV2 hV3 hV4
  have hAllRest := forIn_except_guard_list (fun x : MemRegion × TensorDims × Nat => memRegionEquiv x.2.1 x.1 ⟨dst0.target, ⟨.chw, dst0.port.base + x.2.2 * surfPlane outDims, surfPlane outDims, surfRow outDims⟩⟩)
    (fun x => s!"DAG validator (task {taskId}): SOK zero-copy slice at c={x.2.2} region mismatch") rest hFor
  obtain ⟨_, _, _, _, hDst0V, ⟨buf, hRead0, _⟩⟩ := hSlicesM dst0 d0 0 (List.mem_cons_self ..)
  refine ⟨regionValid_canonChw hOutPos (regionValid_base_dvd_64 hDst0V hLay0), ⟨buf, hRead0, fun ch row col => ?_⟩⟩
  obtain ⟨r, sd, cJ, hm, hcLo, hcHi⟩ := sokPartition_mem_of_lt hPart (Nat.zero_le ch.val) ch.isLt
  obtain ⟨hsdh, hsdw, _, _, _, hSliceM⟩ := hSlicesM r sd cJ hm
  have hEqJ : memRegionEquiv sd r ⟨dst0.target, ⟨.chw, dst0.port.base + cJ * surfPlane outDims, surfPlane outDims, surfRow outDims⟩⟩ = true := by
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq; simpa only [Nat.zero_mul, Nat.add_zero] using hEq0
    · exact hAllRest (r, sd, cJ) hm'
  rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hEqJ) hSliceM with ⟨buf', hRead', hElem'⟩
  have hBufEq := ok_eq_of_eq_ok hRead' hRead0; subst hBufEq; have hChAdd : cJ + (ch.val - cJ) = ch.val := Nat.add_sub_cancel' hcLo
  rw [← hChAdd, memPort_chw_offset_cShift]
  have h1 := hElem' ⟨ch.val - cJ, Nat.sub_lt_left_of_lt_add hcLo hcHi⟩ ⟨row.val, hsdh.symm ▸ row.isLt⟩ ⟨col.val, hsdw.symm ▸ col.isLt⟩
  simpa only [show (⟨cJ + (ch.val - cJ), hChAdd.symm ▸ ch.isLt⟩ : Fin outDims.c) = ch from Fin.ext hChAdd] using h1

private theorem sokMatCopy_slices_frame {st st1 : ProgState} {fullOutT : Tensor UInt16 outDims} {restSlices : List (MemRegion × TensorDims × Nat)}
    {dst : MemRegion} {d : TensorDims} {stages : List L2Range} {taskId : Nat}
    (hSlicesM : SokSlicesMatch st outDims fullOutT restSlices)
    (hDisj : checkDisjointAll dst d taskId ((restSlices.map fun (r, sd, _) => (0, r, sd, true)) ++ baseLoc) = .ok ())
    (hStage : checkStageDisjointAll stages taskId ((restSlices.map fun (r, sd, _) => (0, r, sd, true)) ++ baseLoc) = .ok ())
    (hFrame : FramePred dst d stages st st1) : SokSlicesMatch st1 outDims fullOutT restSlices := fun r sd cJ hm => by
  obtain ⟨hsh, hsw, hsc, hsb, hrv, hrm⟩ := hSlicesM r sd cJ hm
  have hInAll : (0, r, sd, true) ∈ (restSlices.map fun (r, sd, _) => (0, r, sd, true)) ++ baseLoc := List.mem_append_left _ (List.mem_map.mpr ⟨(r, sd, cJ), hm, rfl⟩)
  exact ⟨hsh, hsw, hsc, hsb, hrv, hFrame r sd _ hrv hrm (checkDisjointAll_elim hDisj 0 r sd true hInAll) (checkStageDisjointAll_elim hStage 0 r sd true hInAll)⟩

private def SokMatRestPost (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface) (totalTasks : Nat) (vEnv : DagEnv) (baseLoc : LiveLocMap)
    (outDims : TensorDims) (parentTgt : MemTarget) (parentBase : Nat) (forbidOutputSurf : Bool) (fullOutT : Tensor UInt16 outDims)
    (taskId nextTaskId : Nat) (tasks remTasks : List DecodedTask) (st : ProgState) : Prop :=
  ∃ (tsConsumed : List DecodedTask) (stFinal : ProgState) (bufF : Surface UInt16),
    tasks = tsConsumed ++ remTasks ∧ nextTaskId = taskId + tsConsumed.length ∧
    Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧ LiveStateMatch out0 vEnv baseLoc stFinal ∧
    stFinal.readBuf parentTgt = .ok bufF ∧
    (∀ (ch : Fin outDims.c) (row : Fin outDims.h) (col : Fin outDims.w), bufF.getD ((MemPort.mk .chw parentBase (surfPlane outDims) (surfRow outDims)).offset ch.val row.val col.val / 2) none = some (fullOutT ch row col)) ∧
    stFinal.inputs = st.inputs ∧ (forbidOutputSurf = true → stFinal.outputs = st.outputs)

private theorem validateSokMatCopiesRest_sound {parentTgt : MemTarget} {parentBase : Nat} {fullOutT : Tensor UInt16 outDims}
    (hNotL2 : parentTgt ≠ .l2) (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) (hFullNorm : TensorNormed outDims fullOutT) :
    ∀ {slices : List (MemRegion × TensorDims × Nat)} {taskId cOff nextTaskId : Nat} {tasks remTasks : List DecodedTask} {st : ProgState} {buf0 : Surface UInt16},
      LiveStateMatch out0 vEnv baseLoc st → SokSlicesMatch st outDims fullOutT slices → SokPartition cOff outDims.c slices → st.readBuf parentTgt = .ok buf0 →
      (∀ ch' (_hch' : ch' < cOff) (hcLt : ch' < outDims.c) (row : Fin outDims.h) (col : Fin outDims.w),
        buf0.getD ((MemPort.mk .chw parentBase (surfPlane outDims) (surfRow outDims)).offset ch' row.val col.val / 2) none = some (fullOutT ⟨ch', hcLt⟩ row col)) →
      validateSokMatCopiesRest info out0 baseLoc outDims parentTgt parentBase taskId slices tasks forbidOutputSurf = .ok (nextTaskId, remTasks) →
      SokMatRestPost hwx info out0 totalTasks vEnv baseLoc outDims parentTgt parentBase forbidOutputSurf fullOutT taskId nextTaskId tasks remTasks st := by
  intro slices; induction slices with
  | nil =>
    intro taskId cOff _ tasks remTasks st buf0 hInv _ hPart hRead0 hPrev hVal; cases hVal; dsimp only [SokPartition] at hPart
    exact ⟨[], st, buf0, rfl, rfl, rfl, hInv, hRead0, fun ch row col => hPrev ch.val (hPart ▸ ch.isLt) ch.isLt row col, rfl, fun _ => rfl⟩
  | cons hd restSlices ih =>
    rcases hd with ⟨srcReg, d, c0⟩; intro taskId cOff nextTaskId tasks remTasks st buf0 hInv hSlicesM hPart hRead0 hPrev hVal
    rcases hPart with ⟨hc0Eq, hdcPos, hdcBound, hPartRest⟩; subst hc0Eq
    cases tasks with | nil => cases hVal | cons task restTasks =>
    unfold validateSokMatCopiesRest at hVal
    refine ebindPair hVal fun dst stages hViewCopy hV1 => eguardForbid hV1 fun hNoOutF hV2 => eguard hV2 fun hDstEq hV3 => ebindDisj hV3 fun hDisjAll hStageAll hRestVal => ?_; clear hVal hV1 hV2 hV3
    obtain ⟨hdh, hdw, _, _, _, hSrcM⟩ := hSlicesM srcReg d c0 (List.mem_cons_self ..)
    obtain ⟨hDstV, st1, hStep1, hOuts1, hDstM1, hOutPres1, hFrame1⟩ := validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks) ⟨hdcPos, hdh ▸ hOutPos.2.1, hdw ▸ hOutPos.2.2⟩ (fun _ _ _ => hFullNorm _ _ _) hInv.1 hSrcM hViewCopy
    rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hDstEq) hDstM1 with ⟨buf1, hRead1, hElem1⟩
    have hInv1 := liveStateMatch_frame hInv hOuts1 (fun _ h => List.mem_append_right _ h) hDisjAll hStageAll hFrame1
    have hSlicesM1 := sokMatCopy_slices_frame (fun r sd cJ hm => hSlicesM r sd cJ (List.mem_cons_of_mem _ hm)) hDisjAll hStageAll hFrame1
    have hPrev1 : ∀ ch' (_hch' : ch' < c0 + d.c) (hcLt : ch' < outDims.c) (row : Fin outDims.h) (col : Fin outDims.w),
        buf1.getD ((MemPort.mk .chw parentBase (surfPlane outDims) (surfRow outDims)).offset ch' row.val col.val / 2) none = some (fullOutT ⟨ch', hcLt⟩ row col) := fun ch' hch' hcLt row col => by
      by_cases hlt : ch' < c0
      · exact chw_earlier_chan_preserved hNotL2 hOutPos hDstV hDstEq hRead0 hRead1 hFrame1 hlt (hPrev ch' hlt hcLt) row col
      · have hge := Nat.le_of_not_lt hlt; have hChAdd : c0 + (ch' - c0) = ch' := Nat.add_sub_cancel' hge
        rw [memPort_chw_offset_cSub (cOff := c0) (hge := hge)]
        have h1 := hElem1 ⟨ch' - c0, Nat.sub_lt_left_of_lt_add hge hch'⟩ ⟨row.val, hdh.symm ▸ row.isLt⟩ ⟨col.val, hdw.symm ▸ col.isLt⟩
        simpa only [show (⟨c0 + (ch' - c0), hChAdd.symm ▸ hcLt⟩ : Fin outDims.c) = ⟨ch', hcLt⟩ from Fin.ext hChAdd] using h1
    rcases ih hInv1 hSlicesM1 hPartRest hRead1 hPrev1 hRestVal with ⟨tsConsumedRest, stFinal, bufF, hTasksRest, hNextId, hRunRest, hInvF, hReadF, hElemF, hInF, hOutF⟩
    exact ⟨task :: tsConsumedRest, stFinal, bufF, by rw [hTasksRest]; rfl, by rw [hNextId, add_len_cons],
      by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest, hInvF, hReadF, hElemF, hInF.trans hOutPres1.1, fun hF => (hOutF hF).trans (hOutPres1.2.1 (hNoOutF hF))⟩

private def SokMatPost (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface) (totalTasks : Nat) (vEnv : DagEnv) (baseLoc : LiveLocMap)
    (outDims : TensorDims) (taskId nextTaskId : Nat) (tasks remTasks : List DecodedTask) (st : ProgState) (parentReg : MemRegion) (forbidOutputSurf : Bool)
    (fullOutT : Tensor UInt16 outDims) : Prop :=
  RegionValid parentReg outDims ∧ ∃ (tsConsumed : List DecodedTask) (stFinal : ProgState),
    tasks = tsConsumed ++ remTasks ∧ nextTaskId = taskId + tsConsumed.length ∧
    Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧ LiveStateMatch out0 vEnv baseLoc stFinal ∧
    RegionMatches stFinal parentReg outDims fullOutT ∧ stFinal.inputs = st.inputs ∧ (forbidOutputSurf = true → stFinal.outputs = st.outputs)

private theorem validateSokMatCopies_sound {slices : List (MemRegion × TensorDims × Nat)} {taskId nextTaskId : Nat}
    {tasks remTasks : List DecodedTask} {st : ProgState} {parentReg : MemRegion} {fullOutT : Tensor UInt16 outDims}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) (hFullNorm : TensorNormed outDims fullOutT)
    (hInv : LiveStateMatch out0 vEnv baseLoc st) (hSlicesM : SokSlicesMatch st outDims fullOutT slices) (hPart : SokPartition 0 outDims.c slices)
    (hVal : validateSokMatCopies info out0 baseLoc outDims slices taskId tasks forbidOutputSurf = .ok (parentReg, nextTaskId, remTasks)) :
    SokMatPost hwx info out0 totalTasks vEnv baseLoc outDims taskId nextTaskId tasks remTasks st parentReg forbidOutputSurf fullOutT := by
  unfold validateSokMatCopies at hVal; cases slices with | nil => cases hVal | cons s0 restSlices =>
  rcases s0 with ⟨srcReg0, d0, c0⟩; cases tasks with | nil => cases hVal | cons task0 restTasks =>
  refine eguardBeq hVal fun hc0 hV1 => ebindPair hV1 fun dst0 stages0 hView0 hV2 => eguardForbid hV2 fun hNoOutF hV3 =>
    eguardLayout hV3 fun hLay0 hV4 => eguardNotL2 hV4 fun hNotL2 hV5 => eguard hV5 fun hDst0Eq hV6 =>
    ebindDisj hV6 fun hDisj0 hStage0 hV8 => ebindPair hV8 fun nextTaskId' remTasks' hRestMat hPure => ?_
  subst hc0; cases hPure; clear hVal hV1 hV2 hV3 hV4 hV5 hV6 hV8; rcases hPart with ⟨_, hd0Pos, _, hPartRest⟩
  obtain ⟨hd0h, hd0w, _, _, _, hSrcM0⟩ := hSlicesM srcReg0 d0 0 (List.mem_cons_self ..)
  obtain ⟨hDst0V, st1, hStep0, hOuts1, hDstM0, hOutPres0, hFrame0⟩ := validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks) ⟨hd0Pos, hd0h ▸ hOutPos.2.1, hd0w ▸ hOutPos.2.2⟩ (fun _ _ _ => hFullNorm _ _ _) hInv.1 hSrcM0 hView0
  rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hDst0Eq) hDstM0 with ⟨buf1, hRead1, hElem0⟩
  have hInv1 := liveStateMatch_frame hInv hOuts1 (fun _ h => List.mem_append_right _ h) hDisj0 hStage0 hFrame0
  have hSlicesM1 := sokMatCopy_slices_frame (fun r sd cJ hm => hSlicesM r sd cJ (List.mem_cons_of_mem _ hm)) hDisj0 hStage0 hFrame0
  rcases validateSokMatCopiesRest_sound hNotL2 hOutPos hFullNorm hInv1 hSlicesM1 hPartRest hRead1
      (fun ch' hch' _ row col => by simpa only [Nat.zero_add] using hElem0 ⟨ch', Nat.zero_add d0.c ▸ hch'⟩ ⟨row.val, hd0h.symm ▸ row.isLt⟩ ⟨col.val, hd0w.symm ▸ col.isLt⟩) hRestMat with
    ⟨tsConsumedRest, stFinal, bufF, hTasksRest, hNextId, hRunRest, hInvF, hReadF, hElemF, hInF, hOutF⟩
  exact ⟨regionValid_canonChw hOutPos (regionValid_base_dvd_64 hDst0V hLay0), task0 :: tsConsumedRest, stFinal, by rw [hTasksRest]; rfl, by rw [hNextId, add_len_cons],
    by simp only [Machine.runTasksFrom, hStep0, bind, Except.bind]; exact hRunRest, hInvF, ⟨bufF, hReadF, hElemF⟩, hInF.trans hOutPres0.1, fun hF => (hOutF hF).trans (hOutPres0.2.1 (hNoOutF hF))⟩

end Sok

private inductive DagContPost {α : Type} (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface) (totalTasks : Nat)
    (finish : Nat → List DecodedTask → LiveLocMap → Except String α) (forbidOutputSurf : Bool) (taskId : Nat) (vEnv : DagEnv)
    (nodes : List DagAneNode) (tasks : List DecodedTask) (st : ProgState) (res : α) : Prop where
  | mk (vEnvFinal : DagEnv) (stFinal : ProgState) (tsConsumed remTasks : List DecodedTask) (nextTaskId : Nat) (locFinal : LiveLocMap)
      (hTasks : tasks = tsConsumed ++ remTasks) (hNextId : nextTaskId = taskId + tsConsumed.length)
      (hEv : evalDagNodes vEnv nodes = some vEnvFinal) (hRun : Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal)
      (hInv : LiveStateMatch out0 vEnvFinal locFinal stFinal) (hFin : finish nextTaskId remTasks locFinal = .ok res)
      (hIn : stFinal.inputs = st.inputs) (hOut : forbidOutputSurf = true → stFinal.outputs = st.outputs)

private theorem dagNodesValid_append_elim :
    ∀ {l1 l2 : List DagAneNode} {se0 se2 : List (ValueId × TensorDims)},
      DagNodesValid se0 (l1 ++ l2) se2 → ∃ se1, DagNodesValid se0 l1 se1 ∧ DagNodesValid se1 l2 se2 := by
  intro l1
  induction l1 with
  | nil => intro _ se0 _ h; exact ⟨se0, rfl, h⟩
  | cons _ _ ih =>
    intro _ _ _ h
    rcases h with ⟨hx, hr⟩
    obtain ⟨se1, h1, h2⟩ := ih hr
    exact ⟨se1, ⟨hx, h1⟩, h2⟩

private theorem dagNodesValid_shape_mono :
    ∀ {l : List DagAneNode} {se0 se1 : List (ValueId × TensorDims)} {v : ValueId},
      DagNodesValid se0 l se1 → (lookupShape se0 v).isSome = true → (lookupShape se1 v).isSome = true := by
  intro l
  induction l with
  | nil => intro _ _ _ h hs; cases h; exact hs
  | cons x _ ih =>
    intro _ _ v h hs
    rcases h with ⟨_, hr⟩
    refine ih hr ?_
    unfold lookupShape
    cases hv : (x.outId == v) with
    | true => rfl
    | false => exact hs

theorem evalDagNodes_append_some :
    ∀ {l1 l2 : List DagAneNode} {ve0 ve1 : DagEnv},
      evalDagNodes ve0 l1 = some ve1 → evalDagNodes ve0 (l1 ++ l2) = evalDagNodes ve1 l2 := by
  intro l1
  induction l1 with
  | nil => intro _ _ _ h; cases h; rfl
  | cons x xs ih =>
    intro l2 ve0 _ h
    unfold evalDagNodes at h
    cases hx : evalDagNode ve0 x with
    | none => rw [hx] at h; cases h
    | some ve' =>
      rw [hx] at h; rw [List.cons_append]
      change (match evalDagNode ve0 x with | none => none | some env' => evalDagNodes env' (xs ++ l2)) = _
      rw [hx]; exact ih h

section DagCont

variable {α : Type} {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
  {totalTasks : Nat} {lastUse : ValueId → Nat}
  {finish : Nat → List DecodedTask → LiveLocMap → Except String α}
  {forbidOutputSurf : Bool}

private abbrev DagRecTail (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface) (totalTasks : Nat)
    (lastUse : ValueId → Nat) (finish : Nat → List DecodedTask → LiveLocMap → Except String α) (forbidOutputSurf : Bool)
    (sEnv' : List (ValueId × TensorDims)) (nodeIdx' : Nat) (nds : List DagAneNode) (res : α) : Prop :=
  ∀ {tid vEnv' ts loc' st'},
    (∀ k, (lookupDagVal vEnv' k).isSome = (lookupShape sEnv' k).isSome) → LiveStateMatch out0 vEnv' loc' st' →
    validateDagStepsWithCont hwx info out0 totalTasks lastUse finish nodeIdx' tid nds ts loc' forbidOutputSurf = .ok res →
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf tid vEnv' nds ts st' res

private abbrev sokFinishM (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface) (totalTasks : Nat)
    (lastUse : ValueId → Nat) (finish : Nat → List DecodedTask → LiveLocMap → Except String α) (forbidOutputSurf : Bool)
    (nodeIdx taskId afterConvId : Nat) (outId : ValueId) (outDims : TensorDims)
    (nds : List DagAneNode) (afterConvTasks : List DecodedTask) (loc : LiveLocMap)
    (slices : List (MemRegion × TensorDims × Nat)) : Except String α :=
  let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
  match (do
      let parentReg ← checkSokZeroCopy outDims taskId slices
      validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
        (nodeIdx + 1) afterConvId nds afterConvTasks ((outId, parentReg, outDims, true) :: pruned) forbidOutputSurf) with
    | .ok r => .ok r
    | .error _ => do
      let (parentReg, afterJoinId, afterJoinTasks) ←
        validateSokMatCopies info out0 pruned outDims slices afterConvId afterConvTasks forbidOutputSurf
      validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
        (nodeIdx + 1) afterJoinId nds afterJoinTasks ((outId, parentReg, outDims, true) :: pruned) forbidOutputSurf

private theorem dagCont_prepend_step {taskId midTaskId : Nat} {vEnv vEnv' : DagEnv}
    {nd : DagAneNode} {nds : List DagAneNode} {tasks ts1 tsRest : List DecodedTask} {st st1 : ProgState} {res : α}
    (hTasks : tasks = ts1 ++ tsRest) (hMidId : midTaskId = taskId + ts1.length)
    (hEv1 : evalDagNode vEnv nd = some vEnv') (hRun1 : Machine.runTasksFrom hwx info totalTasks taskId ts1 st = .ok st1)
    (hIn1 : st1.inputs = st.inputs) (hOut1 : forbidOutputSurf = true → st1.outputs = st.outputs)
    (hRest : DagContPost hwx info out0 totalTasks finish forbidOutputSurf midTaskId vEnv' nds tsRest st1 res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv (nd :: nds) tasks st res := by
  rcases hRest with ⟨vEnvF, stF, tsAfter, remTasks, nextIdF, locF, hTA, hNId, hEvR, hRunR, hInvF, hFin, hInF, hOutF⟩
  refine ⟨vEnvF, stF, ts1 ++ tsAfter, remTasks, nextIdF, locF,
    by rw [hTasks, hTA, List.append_assoc], by rw [hNId, hMidId, add_len_append],
    by unfold evalDagNodes; rw [hEv1]; exact hEvR, ?_, hInvF, hFin,
    hInF.trans hIn1, fun hF => (hOutF hF).trans (hOut1 hF)⟩
  rw [runTasksFrom_append_dag, hRun1]; simp only [bind, Except.bind, ← hMidId]; exact hRunR

private theorem dagCont_single_step {nodeIdx taskId : Nat} {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {nd : DagAneNode} {nds : List DagAneNode} {t0 : DecodedTask} {ts0 : List DecodedTask}
    {loc : LiveLocMap} {st : ProgState} {res : α} (hndV : nd.Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) (hInv : LiveStateMatch out0 vEnv loc st)
    (hRec : DagRecTail hwx info out0 totalTasks lastUse finish forbidOutputSurf ((nd.outId, nd.outDims) :: sEnv) (nodeIdx + 1) nds res)
    (hDo : (do
      let loc' ← validateDagStep hwx info out0 totalTasks lastUse nodeIdx taskId nd t0 loc forbidOutputSurf
      validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (nodeIdx + 1) (taskId + 1) nds ts0 loc' forbidOutputSurf) = .ok res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv (nd :: nds) (t0 :: ts0) st res :=
  ebind hDo fun loc' hStepVal hRestVal => by
    obtain ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hIn1, hOut1⟩ := validateDagStep_sound hndV hDom hInv hStepVal
    exact dagCont_prepend_step (ts1 := [t0]) rfl rfl hEv1
      (by simp only [Machine.runTasksFrom, hRun1, bind, Except.bind]) hIn1 hOut1 (hRec hDom' hInv' hRestVal)

private theorem dagCont_sok_finish {nodeIdx taskId afterConvId : Nat} {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {nd : DagAneNode} {nds : List DagAneNode} {tasks tsConv afterConvTasks : List DecodedTask}
    {loc : LiveLocMap} {st stConv : ProgState} {res : α} {fullOutT : Tensor UInt16 nd.outDims}
    {slices : List (MemRegion × TensorDims × Nat)}
    (hOutPos : 0 < nd.outDims.c ∧ 0 < nd.outDims.h ∧ 0 < nd.outDims.w)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) (hFreshV : lookupDagVal vEnv nd.outId = none)
    (hEval1 : evalDagNode vEnv nd = some ((nd.outId, ⟨nd.outDims, fullOutT⟩) :: vEnv)) (hFullNorm : TensorNormed nd.outDims fullOutT)
    (hTasksConv : tasks = tsConv ++ afterConvTasks) (hAfterConvId : afterConvId = taskId + tsConv.length)
    (hRunConv : Machine.runTasksFrom hwx info totalTasks taskId tsConv st = .ok stConv) (hInvConv : LiveStateMatch out0 vEnv loc stConv)
    (hSlicesM : SokSlicesMatch stConv nd.outDims fullOutT slices) (hPart : SokPartition 0 nd.outDims.c slices)
    (hInConv : stConv.inputs = st.inputs) (hOutConv : forbidOutputSurf = true → stConv.outputs = st.outputs)
    (hRec : DagRecTail hwx info out0 totalTasks lastUse finish forbidOutputSurf ((nd.outId, nd.outDims) :: sEnv) (nodeIdx + 1) nds res)
    (hMatch : sokFinishM hwx info out0 totalTasks lastUse finish forbidOutputSurf nodeIdx taskId afterConvId nd.outId nd.outDims nds afterConvTasks loc slices = .ok res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv (nd :: nds) tasks st res := by
  dsimp only [sokFinishM] at hMatch
  have hInvPruned := liveStateMatch_filter (fun e => lastUse e.1 > nodeIdx) hInvConv
  generalize h1A : (do
    let parentReg ← checkSokZeroCopy nd.outDims taskId slices
    validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (nodeIdx + 1) afterConvId nds afterConvTasks
      ((nd.outId, parentReg, nd.outDims, true) :: loc.filter fun e => lastUse e.1 > nodeIdx) forbidOutputSurf) = res1A at hMatch
  cases res1A with
  | ok r1A =>
    cases hMatch; refine ebind h1A fun parentReg hZc hRestVal => ?_
    obtain ⟨hParentV, hParentM⟩ := checkSokZeroCopy_sound hOutPos hSlicesM hPart hZc
    exact dagCont_prepend_step hTasksConv hAfterConvId hEval1 hRunConv hInConv hOutConv
      (hRec (domExt_cons hDom _ _ fullOutT) (liveStateMatch_cons_fresh (isNormed := true) hInvPruned hFreshV hParentV hParentM (fun _ => hFullNorm)) hRestVal)
  | error _ =>
    clear h1A; refine ebindTriple hMatch fun parentReg afterJoinId afterJoinTasks hMatSok hRestVal => ?_
    rcases validateSokMatCopies_sound hOutPos hFullNorm hInvPruned hSlicesM hPart hMatSok with
      ⟨hParentV, tsJoin, stJoin, hTasksJoin, hAfterJoinId, hRunJoin, hInvJoin, hParentM, hInJoin, hOutJoin⟩
    have hRunBoth : Machine.runTasksFrom hwx info totalTasks taskId (tsConv ++ tsJoin) st = .ok stJoin := by
      rw [runTasksFrom_append_dag, hRunConv]; simp only [bind, Except.bind, ← hAfterConvId]; exact hRunJoin
    exact dagCont_prepend_step (by rw [hTasksConv, hTasksJoin, List.append_assoc]) (by rw [hAfterJoinId, hAfterConvId, add_len_append])
      hEval1 hRunBoth (hInJoin.trans hInConv) (fun hF => (hOutJoin hF).trans (hOutConv hF))
      (hRec (domExt_cons hDom _ _ fullOutT) (liveStateMatch_cons_fresh (isNormed := true) hInvJoin hFreshV hParentV hParentM (fun _ => hFullNorm)) hRestVal)

private theorem dagCont_cSlice {nodeIdx taskId : Nat} {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {inId outId : ValueId} {inDims outDims : TensorDims} {cStart : Nat}
    {nds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st : ProgState} {res : α}
    (hndV : (DagAneNode.cSlice inId outId inDims outDims cStart).Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) (hInv : LiveStateMatch out0 vEnv loc st)
    (hRec : DagRecTail hwx info out0 totalTasks lastUse finish forbidOutputSurf ((outId, outDims) :: sEnv) (nodeIdx + 1) nds res)
    (hVal : validateDagStepsWithCont hwx info out0 totalTasks lastUse finish nodeIdx taskId (.cSlice inId outId inDims outDims cStart :: nds) tasks loc forbidOutputSurf = .ok res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv (.cSlice inId outId inDims outDims cStart :: nds) tasks st res := by
  rcases hndV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, hH, hW, hCB⟩
  have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
  have mkEval : ∀ (t : Tensor UInt16 inDims), lookupDagVal vEnv inId = some ⟨inDims, t⟩ →
      evalDagNode vEnv (.cSlice inId outId inDims outDims cStart) =
        some ((outId, ⟨outDims, fun ch r col => t ⟨cStart + ch.val, add_lt_of_lt_bound ch.isLt hCB⟩ ⟨r.val, hH ▸ r.isLt⟩ ⟨col.val, hW ▸ col.isLt⟩⟩) :: vEnv) := fun t ht => by
    dsimp only [evalDagNode]; rw [ht]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, hH, hW, hCB⟩)]
  let matRes : Except String α := do
    let (subReg, srcNorm) ← validateDagCSliceSubview loc inId inDims outDims cStart taskId
    guardOk srcNorm s!"DAG validator (task {taskId}): materialized cSlice requires neNorm-normalized input {inId}"
    match tasks with
    | task :: restTasks => do
      let (dst, stages) ← validateDagViewCopy info out0 task outDims subReg taskId
      if forbidOutputSurf then
        guardOk (match dst.target with | .outputSurf _ _ => false | _ => true)
          s!"DAG validator (task {taskId}): materialized cSlice output surface destination forbidden in this context"
      checkDisjointAll dst outDims taskId loc; checkStageDisjointAll stages taskId loc
      let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
      validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (nodeIdx + 1) (taskId + 1) nds restTasks ((outId, dst, outDims, true) :: pruned) forbidOutputSurf
    | [] => .error s!"DAG validator (task {taskId}): missing task for materialized cSlice"
  have hVal' : (match matRes with
    | .ok r => Except.ok r
    | .error _ => do
      let (subReg, srcNorm) ← validateDagCSliceSubview loc inId inDims outDims cStart taskId
      let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
      validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (nodeIdx + 1) taskId nds tasks ((outId, subReg, outDims, srcNorm) :: pruned) forbidOutputSurf) = .ok res :=
    (validateDagStepsWithCont.eq_def ..).symm.trans hVal
  clear hVal
  cases hMat : matRes with
  | ok rMat =>
    rw [hMat] at hVal'; cases hVal'; dsimp only [matRes] at hMat
    refine ebindPair hMat fun subReg srcNorm hSubVal hM1 => eguard hM1 fun hNormOk hM2 => ?_; clear hMat hM1
    cases tasks with | nil => cases hM2 | cons task restTasks =>
    refine ebindPair hM2 fun dst stages hViewCopy hM3 => eguardForbid hM3 fun hNoOutF hM4 => ebindDisj hM4 fun hDisjAll hStageAll hRestVal => ?_; clear hM2 hM3 hM4
    obtain ⟨_, t, htLookup, hSubM, hSubN⟩ := validateDagCSliceSubview_sound ⟨hc0, hh0, hw0⟩ hH hW hCB hInv hSubVal
    obtain ⟨hDstV, st', hStep1, hOuts', hDstM, hOutPres1, hFrame⟩ := validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks) ⟨hc0, hh0, hw0⟩ (hSubN hNormOk) hInv.1 hSubM hViewCopy
    have hInv' := liveStateMatch_after_step (lastUse := lastUse) (nodeIdx := nodeIdx) (isNormed := true) hInv hFreshV hOuts' hDstV hDstM (fun _ => hSubN hNormOk) hFrame hDisjAll hStageAll
    exact dagCont_prepend_step (ts1 := [task]) rfl rfl (mkEval t htLookup) (by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]) hOutPres1.1 (fun hF => hOutPres1.2.1 (hNoOutF hF)) (hRec (domExt_cons hDom outId outDims _) hInv' hRestVal)
  | error _ =>
    rw [hMat] at hVal'; clear hMat
    refine ebindPair hVal' fun subReg srcNorm hSubVal hRestVal => ?_; clear hVal'
    obtain ⟨hSubV, t, htLookup, hSubM, hSubN⟩ := validateDagCSliceSubview_sound ⟨hc0, hh0, hw0⟩ hH hW hCB hInv hSubVal
    exact dagCont_prepend_step (ts1 := []) rfl rfl (mkEval t htLookup) rfl rfl (fun _ => rfl)
      (hRec (domExt_cons hDom outId outDims _) (liveStateMatch_cons_fresh (liveStateMatch_filter (fun e => lastUse e.1 > nodeIdx) hInv) hFreshV hSubV hSubM hSubN) hRestVal)

private theorem dagCont_cConcat {nodeIdx taskId : Nat} {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {inIds : List ValueId} {outId : ValueId} {inDims : List TensorDims} {outDims : TensorDims}
    {nds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st : ProgState} {res : α}
    (hndV : (DagAneNode.cConcat inIds outId inDims outDims).Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) (hInv : LiveStateMatch out0 vEnv loc st)
    (hRec : DagRecTail hwx info out0 totalTasks lastUse finish forbidOutputSurf ((outId, outDims) :: sEnv) (nodeIdx + 1) nds res)
    (hVal : validateDagStepsWithCont hwx info out0 totalTasks lastUse finish nodeIdx taskId (.cConcat inIds outId inDims outDims :: nds) tasks loc forbidOutputSurf = .ok res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv (.cConcat inIds outId inDims outDims :: nds) tasks st res := by
  rcases hndV with ⟨hc0, hh0, hw0, hFreshS, _, hLenEq, hAllZip, hSumC⟩
  have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
  have hAllD : ∀ d ∈ inDims, 0 < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w := fun d hd => by obtain ⟨_, hm⟩ := mem_zip_right_of_len_eq hLenEq hd; exact (hAllZip _ hm).2
  let zcRes : Except String α := do
    let (parentReg, allNorm) ← validateDagZeroCopyCConcat loc inIds inDims outDims taskId
    let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
    validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (nodeIdx + 1) taskId nds tasks ((outId, parentReg, outDims, allNorm) :: pruned) forbidOutputSurf
  have hVal' : (match zcRes with
    | .ok r => Except.ok r
    | .error _ => do
      let (parentReg, nextTaskId, restTasks) ← validateDagMatCConcat info out0 loc inIds inDims outDims taskId tasks
      if forbidOutputSurf then
        guardOk (match parentReg.target with | .outputSurf _ _ => false | _ => true)
          s!"DAG validator (task {taskId}): materialized cConcat output surface destination forbidden in this context"
      let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
      validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (nodeIdx + 1) nextTaskId nds restTasks ((outId, parentReg, outDims, true) :: pruned) forbidOutputSurf) = .ok res :=
    (validateDagStepsWithCont.eq_def ..).symm.trans hVal
  clear hVal
  cases hZc : zcRes with
  | ok rZc =>
    rw [hZc] at hVal'; cases hVal'; dsimp only [zcRes] at hZc
    refine ebindPair hZc fun parentReg allNorm hZcVal hRestVal => ?_; clear hZc
    unfold validateDagZeroCopyCConcat at hZcVal
    cases hInIds : inIds with | nil => rw [hInIds] at hZcVal; cases hZcVal | cons v0 vs =>
    cases hInDims : inDims with | nil => rw [hInIds, hInDims] at hZcVal; cases hZcVal | cons d0 ds =>
    rw [hInIds, hInDims] at hZcVal; dsimp only at hZcVal
    refine ebindLive hInv hZcVal fun reg0 norm0 _ hReg0V _ _ hReg0M _ hZ2 =>
      eguardLayout hZ2 fun hLay0 hZ3 => ebind hZ3 fun _ _ hZ4 => ebind hZ4 fun allNorm' hSlices hPure => ?_
    cases hPure; clear hZcVal hZ2 hZ3 hZ4; rcases hReg0M with ⟨buf, hRead0, _⟩
    rw [hInIds, hInDims] at hLenEq; rw [hInDims] at hAllD hSumC
    obtain ⟨ts, hTsLookup, hElems⟩ := checkZeroCopyCConcatSlices_sound hInv hRead0 hLenEq hAllD hSlices
    let outT : Tensor UInt16 outDims := fun ch r col => evalConcatPixel outDims.h outDims.w ts ch.val r col
    have hInv' := liveStateMatch_cons_fresh (liveStateMatch_filter (fun e => lastUse e.1 > nodeIdx) hInv)
      hFreshV (regionValid_canonChw ⟨hc0, hh0, hw0⟩ (regionValid_base_dvd_64 hReg0V hLay0))
      ⟨buf, hRead0, fun ch r col => by simpa only [Nat.zero_add] using (hElems ch.val (hSumC.symm ▸ ch.isLt) r col).1⟩
      (fun hAN ch r col => (hElems ch.val (hSumC.symm ▸ ch.isLt) r col).2 hAN)
    exact dagCont_prepend_step (ts1 := []) rfl rfl (by simp only [evalDagNode, hTsLookup]; rfl) rfl rfl (fun _ => rfl) (hRec (domExt_cons hDom outId outDims outT) hInv' hRestVal)
  | error _ =>
    rw [hZc] at hVal'; clear hZc
    refine ebindTriple hVal' fun parentReg nextTaskId0 restTasks0 hMatVal hValAfterMat => eguardForbid hValAfterMat fun hNoOutParent hRestVal => ?_; clear hVal' hValAfterMat
    unfold validateDagMatCConcat at hMatVal
    cases hInIds : inIds with | nil => rw [hInIds] at hMatVal; cases hMatVal | cons v0 vs =>
    cases hInDims : inDims with | nil => rw [hInIds, hInDims] at hMatVal; cases hMatVal | cons d0 ds =>
    cases tasks with | nil => rw [hInIds, hInDims] at hMatVal; cases hMatVal | cons task0 tasks0 =>
    rw [hInIds, hInDims] at hMatVal; dsimp only at hMatVal
    refine ebindLive hInv hMatVal fun srcReg0 _ _ _ t0 ht0Lookup hSrcM0 hSrcN0 hM2 =>
      eguard hM2 fun hNorm0Ok hM3 => ebindPair hM3 fun dst0 stages0 hView0 hM4 =>
      eguardLayout hM4 fun hLay0 hM5 => eguardNotL2 hM5 fun hNotL2 hM6 => eguard hM6 fun hDst0Eq hM7 =>
      ebindDisj hM7 fun hDisj0 hStage0 hM9 => ebindPair hM9 fun nextTaskId' restTasks' hRestMat hPure => ?_
    cases hPure; clear hMatVal hM2 hM3 hM4 hM5 hM6 hM7 hM9
    rw [hInIds, hInDims] at hLenEq; rw [hInDims] at hAllD hSumC; rcases hAllD d0 (List.mem_cons_self ..) with ⟨hcD0, hhD0, hwD0⟩
    obtain ⟨hDst0V, st1, hStep0, hOuts1, hDstM0, hOutPres0, hFrame0⟩ := validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks) ⟨hcD0, hhD0 ▸ hh0, hwD0 ▸ hw0⟩ (hSrcN0 hNorm0Ok) hInv.1 hSrcM0 hView0
    rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hDst0Eq) hDstM0 with ⟨buf1, hRead1, hElem0⟩
    have hInv1 := liveStateMatch_frame hInv hOuts1 (fun _ h => h) hDisj0 hStage0 hFrame0
    let prev0 : Nat → Fin outDims.h → Fin outDims.w → UInt16 := fun ch' r col => if h : ch' < d0.c then t0 ⟨ch', h⟩ ⟨r.val, hhD0.symm ▸ r.isLt⟩ ⟨col.val, hwD0.symm ▸ col.isLt⟩ else 0x0000
    rcases validateDagMatCConcatRest_sound (hwx := hwx) (totalTasks := totalTasks) (prevVal := prev0) hNotL2 ⟨hc0, hh0, hw0⟩ (Nat.succ.inj hLenEq) (fun x hx => hAllD x (List.mem_cons_of_mem _ hx)) hInv1 hRead1
        (fun ch' hch' r col => by simp only [prev0, hch', ↓reduceDIte]; exact hElem0 ⟨ch', hch'⟩ ⟨r.val, hhD0.symm ▸ r.isLt⟩ ⟨col.val, hwD0.symm ▸ col.isLt⟩) hRestMat with
      ⟨tsRest, tsConsumedRest, stMid, bufMid, hTsRest, hTasksRest, hNextIdMid, hRunMid, hInvMid, hReadMid, hPrevMid, hRestMid, hNormRest, hInMid, hOutMid⟩
    let tsAll := ⟨d0, t0⟩ :: tsRest
    have hTsAll : lookupDagConcatInputs vEnv outDims.h outDims.w (v0 :: vs) (d0 :: ds) = some tsAll := by
      unfold lookupDagConcatInputs; rw [ht0Lookup, hTsRest]; exact dite_eq_left_of_eq_true (eq_true ⟨rfl, hhD0, hwD0⟩)
    let outT : Tensor UInt16 outDims := fun ch r col => evalConcatPixel outDims.h outDims.w tsAll ch.val r col
    dsimp only [cConcatSumC] at hSumC
    have hParentM : RegionMatches stMid ⟨dst0.target, ⟨.chw, dst0.port.base, surfPlane outDims, surfRow outDims⟩⟩ outDims outT :=
      ⟨bufMid, hReadMid, fun ch r col => by
        by_cases hlt : ch.val < d0.c
        · dsimp only [outT, tsAll]; rw [evalConcatPixel_cons_lt hlt hhD0 hwD0]; simpa only [prev0, hlt, ↓reduceDIte] using hPrevMid ch.val hlt r col
        · have hge := Nat.le_of_not_lt hlt; dsimp only [outT, tsAll]; rw [evalConcatPixel_cons_ge hlt]
          simpa only [Nat.add_sub_cancel' hge] using hRestMid (ch.val - d0.c) (Nat.sub_lt_left_of_lt_add hge (hSumC.symm ▸ ch.isLt)) r col⟩
    have hOutNorm : TensorNormed outDims outT := fun ch r col => by
      dsimp only [outT, tsAll]; by_cases hlt : ch.val < d0.c
      · rw [evalConcatPixel_cons_lt hlt hhD0 hwD0]; exact hSrcN0 hNorm0Ok _ _ _
      · rw [evalConcatPixel_cons_ge hlt]; exact hNormRest (ch.val - d0.c) r col
    have hInvMid' := liveStateMatch_cons_fresh (isNormed := true) (liveStateMatch_filter (fun e => lastUse e.1 > nodeIdx) hInvMid) hFreshV (regionValid_canonChw ⟨hc0, hh0, hw0⟩ (regionValid_base_dvd_64 hDst0V hLay0)) hParentM (fun _ => hOutNorm)
    exact dagCont_prepend_step (ts1 := task0 :: tsConsumedRest) (by rw [hTasksRest]; rfl) (by rw [hNextIdMid, add_len_cons])
      (by simp only [evalDagNode, hTsAll]; rfl) (by simp only [Machine.runTasksFrom, hStep0, bind, Except.bind]; exact hRunMid)
      (hInMid.trans hOutPres0.1) (fun hF => (hOutMid (hNoOutParent hF)).trans (hOutPres0.2.1 (hNoOutParent hF))) (hRec (domExt_cons hDom outId outDims outT) hInvMid' hRestVal)

private theorem dagCont_hwConcat {nodeIdx taskId : Nat} {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {inIds : List ValueId} {outId : ValueId} {inDims : List TensorDims} {outDims : TensorDims} {axis : Nat}
    {nds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st : ProgState} {res : α}
    (hndV : (DagAneNode.hwConcat inIds outId inDims outDims axis).Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) (hInv : LiveStateMatch out0 vEnv loc st)
    (hRec : DagRecTail hwx info out0 totalTasks lastUse finish forbidOutputSurf ((outId, outDims) :: sEnv) (nodeIdx + 1) nds res)
    (hVal : validateDagStepsWithCont hwx info out0 totalTasks lastUse finish nodeIdx taskId (.hwConcat inIds outId inDims outDims axis :: nds) tasks loc forbidOutputSurf = .ok res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv (.hwConcat inIds outId inDims outDims axis :: nds) tasks st res := by
  rcases hndV with ⟨hc0, hh0, hw0, hFreshS, hAxis, _, hLenEq, hAllZip, hSumAx, hWAlign⟩
  have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
  have hAllD' : ∀ d ∈ inDims, 0 < d.c ∧ 0 < d.h ∧ 0 < d.w ∧ d.c = outDims.c ∧ (axis = 2 → d.w = outDims.w) ∧ (axis = 3 → d.h = outDims.h) := fun d hd => by
    obtain ⟨_, hm⟩ := mem_zip_right_of_len_eq hLenEq hd; exact (hAllZip _ hm).2
  have hMatCase : (do
    let (parentReg, nextTaskId, restTasks) ← validateDagMatHwConcat info out0 loc inIds inDims outDims axis taskId tasks
    if forbidOutputSurf then
      guardOk (match parentReg.target with | .outputSurf _ _ => false | _ => true)
        s!"DAG validator (task {taskId}): hwConcat output surface destination forbidden in this context"
    let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
    validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (nodeIdx + 1) nextTaskId nds restTasks ((outId, parentReg, outDims, true) :: pruned) forbidOutputSurf) = .ok res →
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv (.hwConcat inIds outId inDims outDims axis :: nds) tasks st res := by
    intro hVal'
    refine ebindTriple hVal' fun parentReg nextTaskIdMid remAfterMat hMat hTail0 => eguardForbid hTail0 fun hNoOutP hRestVal => ?_; clear hVal' hTail0
    unfold validateDagMatHwConcat at hMat
    cases hInIds : inIds with | nil => rw [hInIds] at hMat; cases hMat | cons v0 vs =>
    cases hInDims : inDims with | nil => rw [hInIds, hInDims] at hMat; cases hMat | cons d0 ds =>
    cases tasks with | nil => rw [hInIds, hInDims] at hMat; cases hMat | cons task0 tasks0 =>
    rw [hInIds, hInDims] at hMat; dsimp only at hMat
    refine ebindLive hInv hMat fun srcReg0 _ _ _ t0 ht0Lookup hSrcM0 hSrcN0 hM2 =>
      eguard hM2 fun hNorm0Ok hM3 => eguard hM3 fun hNodup0 hM4 => eguardKind hM4 fun hCls0 hM5 =>
      ebindPair hM5 fun dst0 stages0 hView0 hM6 => eguardLayout hM6 fun hLay0 hM7 => eguardNotL2 hM7 fun hNotL2 hM8 =>
      eguard hM8 fun hDst0Eq hM9 => ebind hM9 fun _ _ hM10 => ebindDisj hM10 fun hDisj0 hStage0 hM12 => ebindPair hM12 fun nextId' rem' hRestMat hPure => ?_
    cases hPure; clear hMat hM2 hM3 hM4 hM5 hM6 hM7 hM8 hM9 hM10 hM12
    rw [hInIds, hInDims] at hLenEq; rw [hInDims] at hAllD' hSumAx hWAlign; rcases hAllD' d0 (List.mem_cons_self ..) with ⟨hcD0, hhD0, hwD0, hDC0, hDW02, hDH03⟩
    obtain ⟨hDst0V, _, st1, hStep0Ne, hOuts1, hDstM0, hOutPres0, _, hFrame0⟩ := validateDagNeViewCopy_sound_exact ⟨hcD0, hhD0, hwD0⟩ hInv.1 hSrcM0 hView0
    rw [show (fun ch r col => neNorm (t0 ch r col)) = t0 from funext fun ch => funext fun r => funext fun col => hSrcN0 hNorm0Ok ch r col] at hDstM0
    have hStep0 : Machine.stepTask hwx info totalTasks taskId task0 st = .ok st1 := by rw [stepTask_of_nodup hNodup0, hCls0]; exact hStep0Ne
    rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hDst0Eq) hDstM0 with ⟨buf1, hRead1, hElem0⟩
    have hInv1 := liveStateMatch_frame hInv hOuts1 (fun _ h => h) hDisj0 hStage0 hFrame0
    have hBase64 : dst0.port.base % 64 = 0 := regionValid_base_dvd_64 hDst0V hLay0
    let step0 := if axis == 2 then d0.h else d0.w
    let prev0 : Fin outDims.c → Fin outDims.h → Fin outDims.w → UInt16 := fun ch r col =>
      if h2 : axis = 2 then if hlt : r.val < d0.h then t0 ⟨ch.val, hDC0.symm ▸ ch.isLt⟩ ⟨r.val, hlt⟩ ⟨col.val, (hDW02 h2).symm ▸ col.isLt⟩ else 0x0000
      else if hlt : col.val < d0.w then t0 ⟨ch.val, hDC0.symm ▸ ch.isLt⟩ ⟨r.val, (hDH03 (hAxis.resolve_left h2)).symm ▸ r.isLt⟩ ⟨col.val, hlt⟩ else 0x0000
    have hPrev0 : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w), (if axis = 2 then r.val else col.val) < step0 →
        buf1.getD ((MemPort.mk .chw dst0.port.base (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val / 2) none = some (prev0 ch r col) := fun ch r col hlt => by
      rcases hAxis with rfl | rfl
      · simp only [step0, beq_self_eq_true, ↓reduceIte] at hlt; simp only [prev0, ↓reduceDIte, hlt]; exact hElem0 ⟨ch.val, hDC0.symm ▸ ch.isLt⟩ ⟨r.val, hlt⟩ ⟨col.val, (hDW02 rfl).symm ▸ col.isLt⟩
      · simp only [step0, three_beq_two, Bool.false_eq_true, ↓reduceIte, eq_false three_ne_two] at hlt; simp only [prev0, eq_false three_ne_two, ↓reduceDIte, hlt]; exact hElem0 ⟨ch.val, hDC0.symm ▸ ch.isLt⟩ ⟨r.val, (hDH03 rfl).symm ▸ r.isLt⟩ ⟨col.val, hlt⟩
    have hSumRest : step0 + hwConcatSumAxis axis ds ≤ (if axis = 2 then outDims.h else outDims.w) := by
      rcases hAxis with rfl | rfl
      · exact Nat.le_of_eq (by simpa only [hwConcatSumAxis, step0, beq_self_eq_true, ↓reduceIte] using hSumAx)
      · exact Nat.le_of_eq (by simpa only [hwConcatSumAxis, step0, three_beq_two, Bool.false_eq_true, eq_false three_ne_two, ↓reduceIte] using hSumAx)
    have hWAlignRest : axis = 3 → wConcatPrefixAligned step0 ds = true := fun h3 => by
      subst h3; have hWA := hWAlign rfl; unfold wConcatPrefixAligned at hWA; simp only [Bool.and_eq_true, Nat.zero_add] at hWA
      simpa only [step0, three_beq_two, Bool.false_eq_true, ↓reduceIte] using hWA.2
    rcases validateDagMatHwConcatRest_sound (hwx := hwx) (totalTasks := totalTasks) hAxis hNotL2 hBase64 ⟨hc0, hh0, hw0⟩ (Nat.succ.inj hLenEq)
        (fun x hx => hAllD' x (List.mem_cons_of_mem _ hx)) hSumRest hWAlignRest hInv1 hRead1 hPrev0 hRestMat with
      ⟨tsRest, tsConsumedRest, stMid, bufMid, hTsRest, hTasksRest, hNextIdMid, hRunMid, hInvMid, hReadMid, hPrevMid, hRestMid, hNormRest, hInMid, hOutMid⟩
    clear hView0 hStep0Ne hOuts1 hDstM0 hFrame0 hElem0 hInv1 hPrev0 hRestMat hDisj0 hStage0 hDst0Eq
    let tsAll := ⟨d0, t0⟩ :: tsRest
    have hTsAll := lookupDagHwConcatInputs_cons hAxis hDC0 hDW02 hDH03 ht0Lookup hTsRest
    let outT : Tensor UInt16 outDims := fun ch r col => evalHwConcatPixel axis outDims tsAll ch r col (if axis == 2 then r.val else col.val)
    have hParentM : RegionMatches stMid ⟨dst0.target, ⟨.chw, dst0.port.base, surfPlane outDims, surfRow outDims⟩⟩ outDims outT :=
      ⟨bufMid, hReadMid, fun ch r col => by
        dsimp only [outT, tsAll]; rw [evalHwConcatPixel_cons_step hAxis hDC0 hDW02 hDH03]
        rcases hAxis with rfl | rfl
        · simp only [beq_self_eq_true, ↓reduceIte, ↓reduceDIte]
          by_cases hlt : r.val < d0.h
          · simp only [hlt, ↓reduceDIte]; simpa only [prev0, hlt, ↓reduceDIte] using hPrevMid ch r col (by simpa only [step0, beq_self_eq_true, ↓reduceIte] using hlt)
          · simp only [hlt, ↓reduceDIte]; have hSum2 : d0.h + hwConcatSumAxis 2 ds = outDims.h := by simpa only [hwConcatSumAxis, beq_self_eq_true, ↓reduceIte] using hSumAx
            simpa only [step0, beq_self_eq_true, ↓reduceIte] using hRestMid ch r col (by simpa only [step0, beq_self_eq_true, ↓reduceIte] using Nat.le_of_not_lt hlt) (by simp only [step0, beq_self_eq_true, ↓reduceIte, hSum2, r.isLt])
        · simp only [three_beq_two, Bool.false_eq_true, ↓reduceIte, eq_false three_ne_two, ↓reduceDIte]
          by_cases hlt : col.val < d0.w
          · simp only [hlt, ↓reduceDIte]; simpa only [prev0, eq_false three_ne_two, hlt, ↓reduceDIte] using hPrevMid ch r col (by simpa only [step0, three_beq_two, Bool.false_eq_true, eq_false three_ne_two, ↓reduceIte] using hlt)
          · simp only [hlt, ↓reduceDIte]; have hSum3 : d0.w + hwConcatSumAxis 3 ds = outDims.w := by simpa only [hwConcatSumAxis, three_beq_two, Bool.false_eq_true, eq_false three_ne_two, ↓reduceIte] using hSumAx
            simpa only [step0, three_beq_two, Bool.false_eq_true, eq_false three_ne_two, ↓reduceIte] using hRestMid ch r col (by simpa only [step0, three_beq_two, Bool.false_eq_true, eq_false three_ne_two, ↓reduceIte] using Nat.le_of_not_lt hlt) (by simp only [step0, three_beq_two, Bool.false_eq_true, eq_false three_ne_two, ↓reduceIte, hSum3, col.isLt])⟩
    have hInvMid' := liveStateMatch_cons_fresh (isNormed := true) (liveStateMatch_filter (fun e => lastUse e.1 > nodeIdx) hInvMid) hFreshV (regionValid_canonChw ⟨hc0, hh0, hw0⟩ hBase64) hParentM (fun _ ch r col => neNorm_evalHwConcatPixel_cons hAxis hDC0 hDW02 hDH03 (hSrcN0 hNorm0Ok) hNormRest ch r col _)
    exact dagCont_prepend_step (ts1 := task0 :: tsConsumedRest) (by rw [hTasksRest]; rfl) (by rw [hNextIdMid, add_len_cons])
      (by simp only [evalDagNode, hTsAll]; rfl) (by simp only [Machine.runTasksFrom, hStep0, bind, Except.bind]; exact hRunMid)
      (hInMid.trans hOutPres0.1) (fun hF => (hOutMid (hNoOutP hF)).trans (hOutPres0.2.1 (hNoOutP hF))) (hRec (domExt_cons hDom outId outDims outT) hInvMid' hRestVal)
  rcases hAxis with rfl | rfl
  · have hVal' := (validateDagStepsWithCont.eq_def ..).symm.trans hVal
    simp only [show ((2 : Nat) == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hVal'
    exact hMatCase hVal'
  · let zcRes : Except String α := do
      let (parentReg, allNorm) ← validateDagZeroCopyWConcat loc inIds inDims outDims taskId
      let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
      validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (nodeIdx + 1) taskId nds tasks ((outId, parentReg, outDims, allNorm) :: pruned) forbidOutputSurf
    have hVal' : (match zcRes with
      | .ok r => Except.ok r
      | .error _ => do
        let (parentReg, nextTaskId, restTasks) ← validateDagMatHwConcat info out0 loc inIds inDims outDims 3 taskId tasks
        if forbidOutputSurf then
          guardOk (match parentReg.target with | .outputSurf _ _ => false | _ => true)
            s!"DAG validator (task {taskId}): hwConcat output surface destination forbidden in this context"
        let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
        validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (nodeIdx + 1) nextTaskId nds restTasks ((outId, parentReg, outDims, true) :: pruned) forbidOutputSurf) = .ok res := by
      have h0 := (validateDagStepsWithCont.eq_def ..).symm.trans hVal
      simp only [beq_self_eq_true, ↓reduceIte] at h0; exact h0
    clear hVal
    cases hZc : zcRes with
    | error _ => rw [hZc] at hVal'; exact hMatCase hVal'
    | ok rZc =>
      rw [hZc] at hVal'; cases hVal'; dsimp only [zcRes] at hZc
      refine ebindPair hZc fun parentReg allNorm hZcVal hRestVal => ?_; clear hZc
      unfold validateDagZeroCopyWConcat at hZcVal
      cases hInIds : inIds with | nil => rw [hInIds] at hZcVal; cases hZcVal | cons v0 vs =>
      cases hInDims : inDims with | nil => rw [hInIds, hInDims] at hZcVal; cases hZcVal | cons d0 ds =>
      rw [hInIds, hInDims] at hZcVal; dsimp only at hZcVal
      refine ebindLive hInv hZcVal fun reg0 norm0 _ hReg0V _ _ hReg0M _ hZ2 =>
        eguardLayout hZ2 fun hLay0 hZ3 => ebind hZ3 fun _ _ hZ4 => ebind hZ4 fun allNorm' hSlices hPure => ?_
      cases hPure; clear hZcVal hZ2 hZ3 hZ4; rcases hReg0M with ⟨buf, hRead0, _⟩
      rw [hInIds, hInDims] at hLenEq; rw [hInDims] at hAllD' hSumAx
      have hAllD3 : ∀ d ∈ d0 :: ds, 0 < d.c ∧ 0 < d.h ∧ 0 < d.w ∧ d.c = outDims.c ∧ d.h = outDims.h := fun d hd => by
        rcases hAllD' d hd with ⟨h1, h2, h3, h4, _, h6⟩; exact ⟨h1, h2, h3, h4, h6 rfl⟩
      obtain ⟨ts, hTsLookup, hElems⟩ := checkZeroCopyWConcatSlices_sound hInv hRead0 hLenEq hAllD3 hSlices
      have hSum3 : hwConcatSumAxis 3 (d0 :: ds) = outDims.w := by
        simpa only [eq_false three_ne_two, ↓reduceIte] using hSumAx
      let outT : Tensor UInt16 outDims := fun ch r col => evalHwConcatPixel 3 outDims ts ch r col col.val
      have hInv' := liveStateMatch_cons_fresh (liveStateMatch_filter (fun e => lastUse e.1 > nodeIdx) hInv)
        hFreshV (regionValid_canonChw ⟨hc0, hh0, hw0⟩ (regionValid_base_dvd_64 hReg0V hLay0))
        ⟨buf, hRead0, fun ch r col => by simpa only [Nat.sub_zero] using (hElems ch r col (Nat.zero_le _) (by rw [Nat.zero_add, hSum3]; exact col.isLt)).1⟩
        (fun hAN ch r col => by simpa only [Nat.sub_zero] using (hElems ch r col (Nat.zero_le _) (by rw [Nat.zero_add, hSum3]; exact col.isLt)).2 hAN)
      exact dagCont_prepend_step (ts1 := []) rfl rfl
        (by simp only [evalDagNode, hTsLookup, three_beq_two, Bool.false_eq_true, ↓reduceIte]; rfl)
        rfl rfl (fun _ => rfl) (hRec (domExt_cons hDom outId outDims outT) hInv' hRestVal)

private theorem dagCont_reshape {nodeIdx taskId : Nat} {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {inId outId : ValueId} {inDims outDims : TensorDims} {applyNorm : Bool}
    {nds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st : ProgState} {res : α}
    (hndV : (DagAneNode.reshape inId outId inDims outDims applyNorm).Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) (hInv : LiveStateMatch out0 vEnv loc st)
    (hRec : DagRecTail hwx info out0 totalTasks lastUse finish forbidOutputSurf ((outId, outDims) :: sEnv) (nodeIdx + 1) nds res)
    (hVal : validateDagStepsWithCont hwx info out0 totalTasks lastUse finish nodeIdx taskId (.reshape inId outId inDims outDims applyNorm :: nds) tasks loc forbidOutputSurf = .ok res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv (.reshape inId outId inDims outDims applyNorm :: nds) tasks st res := by
  let nd := DagAneNode.reshape inId outId inDims outDims applyNorm
  let zcRes : Except String α := do
    let (outReg, srcNorm) ← validateDagZeroCopyReshape loc inId inDims outDims applyNorm taskId
    let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
    validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (nodeIdx + 1) taskId nds tasks ((outId, outReg, outDims, srcNorm) :: pruned) forbidOutputSurf
  have hVal' : (match zcRes with
    | .ok r => Except.ok r
    | .error _ =>
      match tasks with
      | task :: restTasks => do
        let loc' ← validateDagStep hwx info out0 totalTasks lastUse nodeIdx taskId nd task loc forbidOutputSurf
        validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (nodeIdx + 1) (taskId + 1) nds restTasks loc' forbidOutputSurf
      | [] => .error s!"DAG validator (task {taskId}): missing task for materialized reshape") = .ok res :=
    (validateDagStepsWithCont.eq_def ..).symm.trans hVal
  clear hVal
  cases hZc : zcRes with
  | ok rZc =>
    rw [hZc] at hVal'; cases hVal'; dsimp only [zcRes] at hZc
    rcases hndV with ⟨hc0, hh0, hw0, hFreshS, _, hic0, hih0, hiw0, hCount⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    refine ebindPair hZc fun outReg srcNorm hZcVal hRestVal => ?_; clear hZc
    obtain ⟨hOutV, t, htLookup, hOutM, hOutN⟩ := validateDagZeroCopyReshape_sound ⟨hic0, hih0, hiw0⟩ ⟨hc0, hh0, hw0⟩ hCount hInv hZcVal
    exact dagCont_prepend_step (ts1 := []) rfl rfl
      (by dsimp only [evalDagNode]; rw [htLookup]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, hic0, hih0, hiw0, hCount⟩)])
      rfl rfl (fun _ => rfl)
      (hRec (domExt_cons hDom outId outDims _) (liveStateMatch_cons_fresh (liveStateMatch_filter (fun e => lastUse e.1 > nodeIdx) hInv) hFreshV hOutV hOutM hOutN) hRestVal)
  | error _ =>
    rw [hZc] at hVal'; clear hZc
    cases tasks with | nil => cases hVal' | cons _ _ => exact dagCont_single_step hndV hDom hInv hRec hVal'

private theorem dagCont_transpose {nodeIdx taskId : Nat} {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {inId outId : ValueId} {inDims outDims : TensorDims} {perm : Array Nat}
    {nds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st : ProgState} {res : α}
    (hndV : (DagAneNode.transpose inId outId inDims outDims perm).Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) (hInv : LiveStateMatch out0 vEnv loc st)
    (hRec : DagRecTail hwx info out0 totalTasks lastUse finish forbidOutputSurf ((outId, outDims) :: sEnv) (nodeIdx + 1) nds res)
    (hVal : validateDagStepsWithCont hwx info out0 totalTasks lastUse finish nodeIdx taskId (.transpose inId outId inDims outDims perm :: nds) tasks loc forbidOutputSurf = .ok res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv (.transpose inId outId inDims outDims perm :: nds) tasks st res := by
  rcases hndV with ⟨hc0, hh0, hw0, hFreshS, _, hic0, hih0, hiw0, _⟩
  have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
  have hVal' := (validateDagStepsWithCont.eq_def ..).symm.trans hVal; clear hVal
  cases tasks with | nil => cases hVal' | cons task restTasks =>
  dsimp only at hVal'
  refine eguard hVal' fun hNodupB h1 =>
    ebindLive hInv h1 fun srcReg _ _ _ t htLookup hSrcM hSrcN h2 =>
    eguard h2 fun hNormOk h3 => eguardKind h3 fun hCls h4 =>
    ebindPair h4 fun dst stages hTr h5 =>
    eguardForbid h5 fun hNoOutF h6 =>
    ebind h6 fun _ hDisjS h7 => ebind h7 fun _ hStageAll hRestVal => ?_
  clear hVal' h1 h2 h3 h4 h5 h6 h7
  obtain ⟨hDstV, hOutNorm, st', hStepNe, hOuts', hDstM, hOutPres, hFrameS⟩ :=
    validateDagTranspose_sound ⟨hic0, hih0, hiw0⟩ ⟨hc0, hh0, hw0⟩ (hSrcN hNormOk) hInv.1 hSrcM hTr
  have hStep : Machine.stepTask hwx info totalTasks taskId task st = .ok st' := by
    rw [stepTask_of_nodup hNodupB, hCls]; exact hStepNe
  have hInv' := liveStateMatch_after_strided_step (lastUse := lastUse) (nodeIdx := nodeIdx)
    hInv hFreshV hOuts' hDstV hDstM hOutNorm hFrameS hDisjS hStageAll
  exact dagCont_prepend_step (ts1 := [task]) rfl rfl
    (by simp only [evalDagNode, htLookup, ↓reduceDIte])
    (by simp only [Machine.runTasksFrom, hStep, bind, Except.bind])
    hOutPres.1 (fun hF => hOutPres.2.1 (hNoOutF hF))
    (hRec (domExt_cons hDom outId outDims _) hInv' hRestVal)

private theorem dagCont_slice4D {nodeIdx taskId : Nat} {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {inId outId : ValueId} {inDims outDims : TensorDims} {c0 h0 w0 cStep hStep : Nat}
    {nds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st : ProgState} {res : α}
    (hndV : (DagAneNode.slice4D inId outId inDims outDims c0 h0 w0 cStep hStep).Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) (hInv : LiveStateMatch out0 vEnv loc st)
    (hRec : DagRecTail hwx info out0 totalTasks lastUse finish forbidOutputSurf ((outId, outDims) :: sEnv) (nodeIdx + 1) nds res)
    (hVal : validateDagStepsWithCont hwx info out0 totalTasks lastUse finish nodeIdx taskId (.slice4D inId outId inDims outDims c0 h0 w0 cStep hStep :: nds) tasks loc forbidOutputSurf = .ok res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv (.slice4D inId outId inDims outDims c0 h0 w0 cStep hStep :: nds) tasks st res := by
  let nd := DagAneNode.slice4D inId outId inDims outDims c0 h0 w0 cStep hStep
  let zcRes : Except String α := do
    let (subReg, srcNorm) ← validateDagHSliceSubview loc inId inDims outDims c0 h0 w0 cStep hStep taskId
    let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
    validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (nodeIdx + 1) taskId nds tasks ((outId, subReg, outDims, srcNorm) :: pruned) forbidOutputSurf
  have hVal' : (match zcRes with
    | .ok r => Except.ok r
    | .error _ =>
      match tasks with
      | task :: restTasks => do
        let loc' ← validateDagStep hwx info out0 totalTasks lastUse nodeIdx taskId nd task loc forbidOutputSurf
        validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (nodeIdx + 1) (taskId + 1) nds restTasks loc' forbidOutputSurf
      | [] => .error s!"DAG validator (task {taskId}): missing task for materialized slice4D") = .ok res :=
    (validateDagStepsWithCont.eq_def ..).symm.trans hVal
  clear hVal
  cases hZc : zcRes with
  | ok rZc =>
    rw [hZc] at hVal'; cases hVal'; dsimp only [zcRes] at hZc
    rcases hndV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, _, _, _, _, _, hCB, hHB, hWB⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    refine ebindPair hZc fun subReg srcNorm hSubVal hRestVal => ?_; clear hZc
    obtain ⟨hSubV, t, htLookup, hSubM, hSubN⟩ := validateDagHSliceSubview_sound ⟨hc0, hh0, hw0⟩ hCB hHB hWB hInv hSubVal
    exact dagCont_prepend_step (ts1 := []) rfl rfl
      (by dsimp only [evalDagNode]; rw [htLookup]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, hCB, hHB, hWB⟩)])
      rfl rfl (fun _ => rfl)
      (hRec (domExt_cons hDom outId outDims _) (liveStateMatch_cons_fresh (liveStateMatch_filter (fun e => lastUse e.1 > nodeIdx) hInv) hFreshV hSubV hSubM hSubN) hRestVal)
  | error _ =>
    rw [hZc] at hVal'; clear hZc
    cases tasks with | nil => cases hVal' | cons _ _ => exact dagCont_single_step hndV hDom hInv hRec hVal'

private theorem dagCont_neConv_sok {nodeIdx taskId : Nat} {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {inId outId : ValueId} {inDims outDims : TensorDims} {kh kw sy sx pt pl : Nat}
    {weights : Array UInt16} {bias? : Option (Array UInt16)} {act : ConvActDesc}
    {nds : List DagAneNode} {task0 : DecodedTask} {rest0 : List DecodedTask} {loc : LiveLocMap} {st : ProgState} {res : α}
    (hndV : (DagAneNode.neConv inId outId inDims outDims kh kw sy sx pt pl false weights bias? act 1 1 false).Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) (hInv : LiveStateMatch out0 vEnv loc st)
    (hRec : DagRecTail hwx info out0 totalTasks lastUse finish forbidOutputSurf ((outId, outDims) :: sEnv) (nodeIdx + 1) nds res)
    (hVal2 : (do
      let (srcReg, srcD, _) ← requireSome (lookupLoc loc inId) s!"DAG validator (task {taskId}): SOK conv input value {inId} is not live"
      guardOk (decide (srcD = inDims)) s!"DAG validator (task {taskId}): SOK conv input value {inId} dims mismatch"
      let (slices, afterConvId, afterConvTasks) ← collectSokConvSlices hwx info out0 totalTasks inDims outDims kh kw sy sx pt pl weights bias? act srcReg loc 0 taskId (task0 :: rest0) [] [] forbidOutputSurf
      sokFinishM hwx info out0 totalTasks lastUse finish forbidOutputSurf nodeIdx taskId afterConvId outId outDims nds afterConvTasks loc slices) = .ok res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv (.neConv inId outId inDims outDims kh kw sy sx pt pl false weights bias? act 1 1 false :: nds) (task0 :: rest0) st res := by
  rcases hndV with ⟨hc0, hh0, hw0, hFreshS, _, hInC, hInH, hInW, _, _, _, _, hSy, hSx, _, _, _, _, _, _, _, _, _, hWSz, hBSz, hActV, hEffSome⟩
  simp only [Nat.mul_one] at hWSz hBSz hEffSome
  cases hEff : effectiveConvBias? outDims.c bias? act with
  | none => rw [hEff] at hEffSome; cases hEffSome
  | some effBias? =>
    dsimp only at hVal2
    refine ebindLive hInv hVal2 fun srcReg srcNorm hLocMem _ t htLookup _ _ hV4 => ebindTriple hV4 fun slices afterConvId afterConvTasks hCollect hV5 => ?_; clear hVal2 hV4
    rcases collectSokConvSlices_sound ⟨hc0, hh0, hw0⟩ ⟨hInC, hInH, hInW⟩ hSy hSx hActV hEff
        (by simpa only [Bool.false_eq_true, ↓reduceIte, Nat.mul_assoc] using hWSz) hBSz ⟨inId, srcNorm, hLocMem, htLookup⟩
        (task0 :: rest0) (cOff := 0) (acc := []) hInv (fun _ _ _ hm => by cases hm) rfl (fun _ _ _ hm => by cases hm) hCollect with
      ⟨tsConv, stConv, hTasksConv, hAfterConvId, hRunConv, hInvConv, hSlicesM, hPart, hInConv, hOutConv⟩
    exact dagCont_sok_finish ⟨hc0, hh0, hw0⟩ hDom (lookupDagVal_none_of_shape_none hDom hFreshS)
      (by simp only [evalDagNode, htLookup, Nat.mul_one, hEff, ↓reduceDIte, Nat.div_one, Nat.mod_one, Nat.add_zero]; rfl)
      (fun _ _ _ => neNorm_convActDesc hActV (neNorm_q15ToFp16 _)) hTasksConv hAfterConvId hRunConv hInvConv hSlicesM hPart hInConv hOutConv hRec hV5

private theorem dagCont_neConvQuant_sok {nodeIdx taskId : Nat} {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {inId outId : ValueId} {inDims outDims : TensorDims} {kh kw pt pl : Nat}
    {qWeights : QuantConvWeights} {bias? : Option (Array UInt16)} {act : ConvActDesc}
    {nds : List DagAneNode} {task0 : DecodedTask} {rest0 : List DecodedTask} {loc : LiveLocMap} {st : ProgState} {res : α}
    (hndV : (DagAneNode.neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act).Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) (hInv : LiveStateMatch out0 vEnv loc st)
    (hRec : DagRecTail hwx info out0 totalTasks lastUse finish forbidOutputSurf ((outId, outDims) :: sEnv) (nodeIdx + 1) nds res)
    (hVal2 : (do
      let (srcReg, srcD, _) ← requireSome (lookupLoc loc inId) s!"DAG validator (task {taskId}): SOK quant conv input value {inId} is not live"
      guardOk (decide (srcD = inDims)) s!"DAG validator (task {taskId}): SOK quant conv input value {inId} dims mismatch"
      let forcedBShift? ← match qWeights, bias? with
        | .int _ _ storedScales scalePexp _ fbs?, some b => let (bShift, _) ← Vane.Quant.foldQuantBiasesExact storedScales scalePexp b fbs?; pure (some bShift)
        | _, _ => pure none
      let (slices, afterConvId, afterConvTasks) ← collectSokQuantConvSlices hwx info out0 totalTasks inDims outDims kh kw pt pl qWeights bias? forcedBShift? act srcReg loc 0 taskId (task0 :: rest0) [] [] forbidOutputSurf
      sokFinishM hwx info out0 totalTasks lastUse finish forbidOutputSurf nodeIdx taskId afterConvId outId outDims nds afterConvTasks loc slices) = .ok res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv (.neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act :: nds) (task0 :: rest0) st res := by
  rcases hndV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, _, _, _, hQWValid, hBiasOk, hActV, _⟩
  have hBSz : ∀ b, bias? = some b → b.size = outDims.c := fun b hb => by subst hb; unfold neConvQuantBiasOk at hBiasOk; simp only [Bool.and_eq_true, beq_iff_eq] at hBiasOk; exact hBiasOk.1.1
  dsimp only at hVal2
  refine ebindLive hInv hVal2 fun srcReg srcNorm hLocMem _ t htLookup _ _ hV4 => ?_; clear hVal2
  let kTail := fun forcedBShift? => do
    let (slices, afterConvId, afterConvTasks) ← collectSokQuantConvSlices hwx info out0 totalTasks inDims outDims kh kw pt pl qWeights bias? forcedBShift? act srcReg loc 0 taskId (task0 :: rest0) [] [] forbidOutputSurf
    sokFinishM hwx info out0 totalTasks lastUse finish forbidOutputSurf nodeIdx taskId afterConvId outId outDims nds afterConvTasks loc slices
  obtain ⟨forcedBShift?, hForcedProp, hVal4b⟩ : ∃ forcedBShift?,
      (match (generalizing := false) qWeights, bias? with
        | .int _ _ storedScales scalePexp _ fbs?, some b => ∃ bShift folded, Vane.Quant.foldQuantBiasesExact storedScales scalePexp b fbs? = .ok (bShift, folded) ∧ forcedBShift? = some bShift
        | _, _ => forcedBShift? = none) ∧ kTail forcedBShift? = .ok res := by
    cases hQW : qWeights <;> cases hbi : bias? <;> simp only [hQW, hbi] at hV4 ⊢
    · exact ⟨none, rfl, by simpa only [kTail, hQW, hbi, pure, Except.pure, bind, Except.bind] using hV4⟩
    · exact ⟨none, rfl, by simpa only [kTail, hQW, hbi, pure, Except.pure, bind, Except.bind] using hV4⟩
    · exact ⟨none, rfl, by simpa only [kTail, hQW, hbi, pure, Except.pure, bind, Except.bind] using hV4⟩
    · exact ebindPair hV4 fun bShift folded hFold hNext => ⟨some bShift, ⟨bShift, folded, hFold, rfl⟩, by simpa only [kTail, hQW, hbi, pure, Except.pure, bind, Except.bind] using hNext⟩
  clear hV4; refine ebindTriple hVal4b fun slices afterConvId afterConvTasks hCollect hV5 => ?_; clear hVal4b
  obtain ⟨fullOutT, hEvalQ⟩ := evalNeConvQuantTensor_isSome (inDims := inDims) (outDims := outDims) (kh := kh) (kw := kw) (pt := pt) (pl := pl) (act := act) hBiasOk t
  rcases collectSokQuantConvSlices_sound ⟨hc0, hh0, hw0⟩ hActV hQWValid hBSz hEvalQ hForcedProp ⟨inId, srcNorm, hLocMem, htLookup⟩
      (task0 :: rest0) (cOff := 0) (acc := []) hInv (fun _ _ _ hm => by cases hm) rfl (fun _ _ _ hm => by cases hm) hCollect with
    ⟨tsConv, stConv, hTasksConv, hAfterConvId, hRunConv, hInvConv, hSlicesM, hPart, hInConv, hOutConv⟩
  exact dagCont_sok_finish ⟨hc0, hh0, hw0⟩ hDom (lookupDagVal_none_of_shape_none hDom hFreshS)
    (by simp only [evalDagNode, htLookup, hEvalQ, ↓reduceDIte]; rfl) (neNorm_evalNeConvQuantTensor hActV hEvalQ)
    hTasksConv hAfterConvId hRunConv hInvConv hSlicesM hPart hInConv hOutConv hRec hV5

private theorem dagCont_matmulGroup {nodeIdx taskId : Nat} {sEnv sEnvOut : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {aId bId outId joinOutId : ValueId} {heads m k n m0 totalM : Nat} {scaleBits : UInt16}
    {nds remNds : List DagAneNode} {slices : List (ValueId × Nat × Nat)} {tasks : List DecodedTask} {loc : LiveLocMap} {st : ProgState} {res : α}
    (hndV : (DagAneNode.neMatmul aId bId outId heads m k n m0 totalM scaleBits).Valid sEnv)
    (hrestV : DagNodesValid ((outId, { c := heads * m, h := 1, w := n }) :: sEnv) nds sEnvOut)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) (hInv : LiveStateMatch out0 vEnv loc st)
    (hSplit : splitMatmulSliceGroup aId bId heads k n totalM scaleBits 0 [] (.neMatmul aId bId outId heads m k n m0 totalM scaleBits :: nds) = some (slices, joinOutId, remNds))
    (hRec : ∀ {sEnvAfterJoin}, DagNodesValid sEnvAfterJoin remNds sEnvOut →
      DagRecTail hwx info out0 totalTasks lastUse finish forbidOutputSurf sEnvAfterJoin (nodeIdx + slices.length + 1) remNds res)
    (hVal : (do
      let joinNodeIdx := nodeIdx + slices.length
      guardOk (slices.all fun s => lastUse s.1 == joinNodeIdx) s!"DAG validator (task {taskId}): multi-slice neMatmul intermediate slice escapes matmulJoin"
      let (aReg, aD, _) ← requireSome (lookupLoc loc aId) s!"DAG validator (task {taskId}): multi-slice neMatmul input A value {aId} is not live"
      let (bReg, bD, _) ← requireSome (lookupLoc loc bId) s!"DAG validator (task {taskId}): multi-slice neMatmul input B value {bId} is not live"
      guardOk (decide (aD = ({ c := heads * totalM, h := 1, w := k } : TensorDims) ∧ bD = ({ c := heads * k, h := 1, w := n } : TensorDims))) s!"DAG validator (task {taskId}): multi-slice neMatmul input dims mismatch"
      let (parentReg, nextTaskId, remTasks) ← validateMatmulSlices info out0 totalTasks heads k n totalM scaleBits aReg bReg loc taskId slices tasks forbidOutputSurf
      let outDims : TensorDims := { c := heads * totalM, h := 1, w := n }
      let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > joinNodeIdx
      validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (joinNodeIdx + 1) nextTaskId remNds remTasks ((joinOutId, parentReg, outDims, true) :: pruned) forbidOutputSurf) = .ok res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv (.neMatmul aId bId outId heads m k n m0 totalM scaleBits :: nds) tasks st res := by
  dsimp only at hVal
  refine eguard hVal fun hLastUseB hV1 => ebindLive2 hInv hV1 (fun _ _ => of_decide_eq_true) fun aReg bReg _ _ hMemA hMemB hAV hBV ta tb htaLu htbLu hAM hBM hV4 =>
    ebindTriple hV4 fun parentReg afterMmId afterMmTasks hMmVal hRestVal => ?_; clear hVal hV1 hV4; dsimp only at hRestVal
  have hLastUse : ∀ s ∈ slices, lastUse s.1 = nodeIdx + slices.length := fun s hs => beq_iff_eq.mp (List.all_eq_true.mp hLastUseB s hs)
  rcases hndV with ⟨hHPos, hm1, hM2, hKPos, hNPos, hmBound, hB2, hF2, hL2, hL3⟩
  have hTotPos : 0 < totalM := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans hm1 (Nat.le_add_left m m0))) hmBound
  rcases splitMatmulSliceGroup_props (acc := []) (expM0 := 0) rfl hSplit with ⟨suf, hSufEq, _, hPart, hNdsEq⟩
  simp only [List.reverse_nil, List.nil_append] at hSufEq; subst hSufEq
  let sliceNodes := slices.map fun s => DagAneNode.neMatmul aId bId s.1 heads s.2.2 k n s.2.1 totalM scaleBits
  let joinNode := DagAneNode.matmulJoin (slices.map (·.1)) joinOutId heads totalM n (slices.map (·.2.2))
  have hNdsEq' : DagAneNode.neMatmul aId bId outId heads m k n m0 totalM scaleBits :: nds = (sliceNodes ++ [joinNode]) ++ remNds := by rw [hNdsEq, List.append_assoc]; rfl
  have hAllV : DagNodesValid sEnv ((sliceNodes ++ [joinNode]) ++ remNds) sEnvOut := by rw [← hNdsEq']; exact ⟨⟨hHPos, hm1, hM2, hKPos, hNPos, hmBound, hB2, hF2, hL2, hL3⟩, hrestV⟩
  obtain ⟨sEnvAfterJoin, hGroupV, hRemV⟩ := dagNodesValid_append_elim hAllV
  obtain ⟨sEnvMid, hSlV, hJoinV, _⟩ := dagNodesValid_append_elim hGroupV
  obtain ⟨hParentV, hOutNorm, tsMm, stMm, hTasksMm, hAfterMmId, hRunMm, hInvMm, hParentM, hInMm, hOutMm⟩ :=
    validateMatmulSlices_sound (hwx := hwx) ⟨hHPos, hTotPos, hKPos, hNPos⟩ hInv hAM hBM hAV hBV (List.mem_map.mpr ⟨_, hMemA, rfl⟩) (List.mem_map.mpr ⟨_, hMemB, rfl⟩) hPart hMmVal
  obtain ⟨vEnvMid, hEvGroup, hDomAfterJoin, hPresGroup⟩ := evalDagNodes_matmulSliceGroup ⟨hHPos, hTotPos, hKPos, hNPos⟩ hGroupV hDom htaLu htbLu hPart
  let outDims : TensorDims := { c := heads * totalM, h := 1, w := n }
  let fullOutT : Tensor UInt16 outDims := fun outCh _ ni =>
    let bi := outCh.val / totalM; let row := outCh.val % totalM
    have hbi : bi < heads := Nat.div_lt_of_lt_mul (Nat.mul_comm heads totalM ▸ (outCh.isLt : outCh.val < heads * totalM))
    evalNeMatmulCell k scaleBits
      (fun ki => if hki : ki < k then ta ⟨bi * totalM + row, mul_add_lt_mul hbi (Nat.mod_lt _ hTotPos)⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
      (fun ki => if hki : ki < k then tb ⟨bi * k + ki, mul_add_lt_mul hbi hki⟩ ⟨0, Nat.zero_lt_one⟩ ni else 0x0000)
  have hInvAfterJoin : LiveStateMatch out0 ((joinOutId, ⟨outDims, fullOutT⟩) :: vEnvMid)
      ((joinOutId, parentReg, outDims, true) :: loc.filter (fun e => lastUse e.1 > nodeIdx + slices.length)) stMm := by
    refine ⟨hInvMm.1, fun v r d nm hm => ?_⟩
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq; exact ⟨hParentV, fullOutT, by simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte], hParentM, fun _ => hOutNorm⟩
    · rcases List.mem_filter.mp hm' with ⟨hmLoc, hGt⟩; have hGt := of_decide_eq_true hGt
      exact elimLive hInvMm hmLoc fun hrv tv htvLu hrm hrn => by
        have hNotSl : ∀ s ∈ slices, s.1 ≠ v := fun s hs hEq => by subst hEq; exact Nat.lt_irrefl _ (hLastUse s hs ▸ hGt)
        have hNeJoin : joinOutId ≠ v := fun hEq => by subst hEq; have hSomeMid := dagNodesValid_shape_mono hSlV (by rw [← hDom joinOutId, htvLu]; rfl); rw [hJoinV.2.2.2.1] at hSomeMid; cases hSomeMid
        exact ⟨hrv, tv, by rw [hPresGroup v hNotSl hNeJoin]; exact htvLu, hrm, hrn⟩
  rcases hRec hRemV hDomAfterJoin hInvAfterJoin hRestVal with ⟨vEnvF, stF, tsAfter, remTasks, nextTaskIdF, locF, hTasksAfter, hNextIdF, hEvRest, hRunRest, hInvF, hFin, hInF, hOutF⟩
  refine ⟨vEnvF, stF, tsMm ++ tsAfter, remTasks, nextTaskIdF, locF, by rw [hTasksMm, hTasksAfter, List.append_assoc], by rw [hNextIdF, hAfterMmId, add_len_append],
    by rw [hNdsEq', evalDagNodes_append_some hEvGroup]; exact hEvRest, ?_, hInvF, hFin, hInF.trans hInMm, fun hF => (hOutF hF).trans (hOutMm hF)⟩
  rw [runTasksFrom_append_dag, hRunMm]; simp only [bind, Except.bind, ← hAfterMmId]; exact hRunRest

private def isSingleStepNode : DagAneNode → Bool
  | .cSlice .. | .cConcat .. | .hwConcat .. | .reshape .. | .transpose .. | .slice4D .. | .neConv .. | .neConvQuant .. | .neMatmul .. | .matmulJoin .. => false
  | _ => true

private theorem validateDagStepsWithCont_single_eq {nodeIdx taskId : Nat} {nd : DagAneNode} {nds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap}
    (hS : isSingleStepNode nd = true) :
    validateDagStepsWithCont hwx info out0 totalTasks lastUse finish nodeIdx taskId (nd :: nds) tasks loc forbidOutputSurf =
    match tasks with
    | task :: restTasks => do
        let loc' ← validateDagStep hwx info out0 totalTasks lastUse nodeIdx taskId nd task loc forbidOutputSurf
        validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (nodeIdx + 1) (taskId + 1) nds restTasks loc' forbidOutputSurf
    | [] => Except.error s!"DAG validator (task {taskId}): ran out of decoded tasks at node {nodeIdx}" := by
  cases nd with
  | cSlice _ _ _ _ _ | cConcat _ _ _ _ | hwConcat _ _ _ _ _ | reshape _ _ _ _ _ | transpose _ _ _ _ _ | slice4D _ _ _ _ _ _ _ _ _ | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ | neConvQuant _ _ _ _ _ _ _ _ _ _ _ | neMatmul _ _ _ _ _ _ _ _ _ _ | matmulJoin _ _ _ _ _ _ => cases hS
  | unary _ _ _ _ | binary _ _ _ _ _ _ _ _ | pePool _ _ _ _ _ _ _ _ _ _ _ | nePool _ _ _ _ _ _ _ _ _ _ _ | peReduce _ _ _ _ _ _ _ | neChannelReduce _ _ _ _ _ | matmulTr _ _ _ _ _ | constAnchor _ _ _ =>
    exact validateDagStepsWithCont.eq_def ..

private theorem validateDagStepsWithCont_neConv_nonStd_eq {nodeIdx taskId : Nat}
    {inId outId : ValueId} {inDims outDims : TensorDims} {kh kw sy sx pt pl : Nat} {isDw : Bool}
    {weights : Array UInt16} {bias? : Option (Array UInt16)} {act : ConvActDesc} {hx vy : Nat} {edgePad : Bool}
    {nds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap}
    (hNonStd : ¬(isDw = false ∧ hx = 1 ∧ vy = 1 ∧ edgePad = false)) :
    validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
      nodeIdx taskId (.neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad :: nds) tasks loc forbidOutputSurf =
    match tasks with
    | task :: restTasks => do
        let loc' ← validateDagStep hwx info out0 totalTasks lastUse nodeIdx taskId (.neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad) task loc forbidOutputSurf
        validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (nodeIdx + 1) (taskId + 1) nds restTasks loc' forbidOutputSurf
    | [] => Except.error s!"DAG validator (task {taskId}): ran out of decoded tasks at node {nodeIdx}" := by
  cases isDw with
  | true => exact validateDagStepsWithCont.eq_def ..
  | false => cases hx with
    | zero => exact validateDagStepsWithCont.eq_def ..
    | succ hx' => cases hx' with
      | succ _ => exact validateDagStepsWithCont.eq_def ..
      | zero => cases vy with
        | zero => exact validateDagStepsWithCont.eq_def ..
        | succ vy' => cases vy' with
          | succ _ => exact validateDagStepsWithCont.eq_def ..
          | zero => cases edgePad with
            | true => exact validateDagStepsWithCont.eq_def ..
            | false => exact absurd ⟨rfl, rfl, rfl, rfl⟩ hNonStd

private theorem validateDagStepsWithCont_sound_fuel :
    ∀ (fuel : Nat) {nodeIdx taskId : Nat} {sEnv sEnvOut : List (ValueId × TensorDims)} {vEnv : DagEnv}
      {nodes : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st : ProgState} {res : α},
      nodes.length ≤ fuel → DagNodesValid sEnv nodes sEnvOut →
      (∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) → LiveStateMatch out0 vEnv loc st →
      validateDagStepsWithCont hwx info out0 totalTasks lastUse finish nodeIdx taskId nodes tasks loc forbidOutputSurf = .ok res →
      DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv nodes tasks st res := by
  intro fuel; induction fuel with
  | zero =>
    intro _ taskId _ _ vEnv nodes tasks loc st _ hFuel _ _ hInv hVal
    cases nodes with
    | nil => exact ⟨vEnv, st, [], tasks, taskId, loc, rfl, rfl, rfl, rfl, hInv, (validateDagStepsWithCont.eq_def ..).symm.trans hVal, rfl, fun _ => rfl⟩
    | cons _ _ => exact absurd hFuel (Nat.not_succ_le_zero _)
  | succ fuel ih =>
    intro nodeIdx taskId sEnv sEnvOut vEnv nodes tasks loc st res hFuel hNodesV hDom hInv hVal
    cases nodes with
    | nil => exact ⟨vEnv, st, [], tasks, taskId, loc, rfl, rfl, rfl, rfl, hInv, (validateDagStepsWithCont.eq_def ..).symm.trans hVal, rfl, fun _ => rfl⟩
    | cons nd nds =>
      rcases hNodesV with ⟨hndV, hrestV⟩
      have hRecTail : DagRecTail hwx info out0 totalTasks lastUse finish forbidOutputSurf ((nd.outId, nd.outDims) :: sEnv) (nodeIdx + 1) nds res :=
        fun hD hI hV => ih (Nat.le_of_succ_le_succ hFuel) hrestV hD hI hV
      cases hSingleNode : isSingleStepNode nd with
      | true =>
        rw [validateDagStepsWithCont_single_eq hSingleNode] at hVal
        cases tasks with | nil => cases hVal | cons _ _ => exact dagCont_single_step hndV hDom hInv hRecTail hVal
      | false =>
        cases nd with
        | cSlice _ _ _ _ _ => exact dagCont_cSlice hndV hDom hInv hRecTail hVal
        | cConcat _ _ _ _ => exact dagCont_cConcat hndV hDom hInv hRecTail hVal
        | hwConcat _ _ _ _ _ => exact dagCont_hwConcat hndV hDom hInv hRecTail hVal
        | reshape _ _ _ _ _ => exact dagCont_reshape hndV hDom hInv hRecTail hVal
        | transpose _ _ _ _ _ => exact dagCont_transpose hndV hDom hInv hRecTail hVal
        | slice4D _ _ _ _ _ _ _ _ _ => exact dagCont_slice4D hndV hDom hInv hRecTail hVal
        | neConv _ _ _ outDims _ _ _ _ _ _ isDw _ _ _ hx vy edgePad =>
          by_cases hStd : isDw = false ∧ hx = 1 ∧ vy = 1 ∧ edgePad = false
          · rcases hStd with ⟨rfl, rfl, rfl, rfl⟩
            unfold validateDagStepsWithCont at hVal; dsimp only at hVal
            cases tasks with | nil => cases hVal | cons _ _ =>
            refine ebind hVal fun _ _ hV1 => ebind hV1 fun dTup _ hV2 => ?_; clear hVal hV1; rcases dTup with ⟨_, _, _, dc0, _, _⟩
            by_cases hDcEq : (dc0 == outDims.c) = true
            · simp only [hDcEq, ↓reduceIte] at hV2; exact dagCont_single_step hndV hDom hInv hRecTail hV2
            · simp only [hDcEq, Bool.false_eq_true, ↓reduceIte] at hV2; exact dagCont_neConv_sok hndV hDom hInv hRecTail hV2
          · rw [validateDagStepsWithCont_neConv_nonStd_eq hStd] at hVal
            cases tasks with | nil => cases hVal | cons _ _ => exact dagCont_single_step hndV hDom hInv hRecTail hVal
        | neConvQuant _ _ _ outDims _ _ _ _ _ _ _ =>
          unfold validateDagStepsWithCont at hVal; dsimp only at hVal
          cases tasks with | nil => cases hVal | cons _ _ =>
          refine ebind hVal fun _ _ hV1 => ebind hV1 fun dTup _ hV2 => ?_; clear hVal hV1; rcases dTup with ⟨_, _, _, dc0, _, _⟩
          by_cases hDcEq : (dc0 == outDims.c) = true
          · simp only [hDcEq, ↓reduceIte] at hV2; exact dagCont_single_step hndV hDom hInv hRecTail hV2
          · simp only [hDcEq, Bool.false_eq_true, ↓reduceIte] at hV2; exact dagCont_neConvQuant_sok hndV hDom hInv hRecTail hV2
        | neMatmul aId bId outId heads m k n m0 totalM scaleBits =>
          unfold validateDagStepsWithCont at hVal; dsimp only at hVal
          by_cases hSingle : (m == totalM && m0 == 0) = true
          · simp only [hSingle, ↓reduceIte] at hVal; cases tasks with | nil => cases hVal | cons _ _ => exact dagCont_single_step hndV hDom hInv hRecTail hVal
          · simp only [hSingle, Bool.false_eq_true, ↓reduceIte] at hVal
            cases hSplit : splitMatmulSliceGroup aId bId heads k n totalM scaleBits 0 [] (.neMatmul aId bId outId heads m k n m0 totalM scaleBits :: nds) with
            | none => rw [hSplit] at hVal; cases hVal
            | some triple =>
              rcases triple with ⟨slices, joinOutId, remNds⟩; rw [hSplit] at hVal; dsimp only at hVal
              exact dagCont_matmulGroup hndV hrestV hDom hInv hSplit
                (fun hRV => ih (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (splitMatmulSliceGroup_lt aId bId heads k n totalM scaleBits hSplit) hFuel)) hRV) hVal
        | matmulJoin _ _ _ _ _ _ => exact absurd ((validateDagStepsWithCont.eq_def ..).symm.trans hVal) (fun h => by cases h)
        | unary _ _ _ _ | binary _ _ _ _ _ _ _ _ | pePool _ _ _ _ _ _ _ _ _ _ _ | nePool _ _ _ _ _ _ _ _ _ _ _
        | peReduce _ _ _ _ _ _ _ | neChannelReduce _ _ _ _ _ | matmulTr _ _ _ _ _ | constAnchor _ _ _ => cases hSingleNode

end DagCont

/-- General continuation-passing soundness of `validateDagStepsWithCont` (supporting zero-copy and
    materialized `cSlice`/`cConcat`, Pattern 1A/1B SOK channel-split dense `.neConv`, and
    `forbidOutputSurf` preservation of `stFinal.outputs = st.outputs`). -/
theorem validateDagStepsWithCont_sound {α : Type}
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α}
    {forbidOutputSurf : Bool} :
    ∀ {nodeIdx taskId : Nat} {sEnv sEnvOut : List (ValueId × TensorDims)} {vEnv : DagEnv}
      {nodes : List DagAneNode} {tasks : List DecodedTask}
      {loc : LiveLocMap} {st : ProgState} {res : α},
      DagNodesValid sEnv nodes sEnvOut →
      (∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) →
      LiveStateMatch out0 vEnv loc st →
      validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
        nodeIdx taskId nodes tasks loc forbidOutputSurf = .ok res →
      ∃ vEnvFinal stFinal tsConsumed remTasks nextTaskId locFinal,
        tasks = tsConsumed ++ remTasks ∧
        nextTaskId = taskId + tsConsumed.length ∧
        evalDagNodes vEnv nodes = some vEnvFinal ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        LiveStateMatch out0 vEnvFinal locFinal stFinal ∧
        finish nextTaskId remTasks locFinal = .ok res ∧
        stFinal.inputs = st.inputs ∧
        (forbidOutputSurf = true → stFinal.outputs = st.outputs) := by
  intro _ _ _ _ _ _ _ _ _ _ hV hDom hInv hVal
  rcases validateDagStepsWithCont_sound_fuel _ (Nat.le_refl _) hV hDom hInv hVal with
    ⟨vEnvF, stF, tsC, remT, nId, locF, hT, hN, hE, hR, hI, hF, hIn, hO⟩
  exact ⟨vEnvF, stF, tsC, remT, nId, locF, hT, hN, hE, hR, hI, hF, hIn, hO⟩

-- ============================================================================
-- 4. Initial Input State and End-to-End Multi-Output DAG Soundness
-- ============================================================================

private theorem inputSurfRegion_stridesOk (s : ValidatedSurface) (d : TensorDims) :
    memPortStridesOk (inputSurfRegion s d).port d.c d.h d.w :=
  ⟨rfl, surfRow_dvd_64 d, surfPlane_dvd_64 d, alignUp64_ge _, Nat.le_refl _⟩

theorem surfaceOf_getD_inputPort (d : TensorDims) (t : Tensor UInt16 d)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    (surfaceOf d t).getD
      (({ layout := .chw, base := 0, chanStride := surfPlane d, rowStride := surfRow d } : MemPort).offset
        ch.val r.val col.val / 2) none = some (t ch r col) := by
  have hcol : 2 * col.val < surfRow d :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left col.isLt Nat.two_pos) (alignUp64_ge _)
  have hspEv : surfSpan d % 2 = 0 := mul_mod_zero_of_right (surfPlane_dvd_2 d)
  have hrc : r.val * surfRow d + 2 * col.val < surfPlane d := mul_add_lt_mul r.isLt hcol
  have hAssoc : surfOffset d ch.val r.val col.val = ch.val * surfPlane d + (r.val * surfRow d + 2 * col.val) :=
    Nat.add_assoc _ _ _
  have hlt : surfOffset d ch.val r.val col.val < surfSpan d := hAssoc ▸ mul_add_lt_mul ch.isLt hrc
  have hOffEq : ({ layout := .chw, base := 0, chanStride := surfPlane d, rowStride := surfRow d } : MemPort).offset
      ch.val r.val col.val = surfOffset d ch.val r.val col.val := by
    simp only [MemPort.offset, surfOffset, Nat.zero_add]
  rcases div_mod_linear (a := ch.val) hrc with ⟨hdP, hmP⟩
  rcases div_mod_linear (a := r.val) hcol with ⟨hdR, hmR⟩
  have hdivP : surfOffset d ch.val r.val col.val / surfPlane d = ch.val := hAssoc ▸ hdP
  have hmodP : surfOffset d ch.val r.val col.val % surfPlane d = r.val * surfRow d + 2 * col.val := hAssoc ▸ hmP
  rw [hOffEq, Array.getD_eq_getD_getElem?]
  simp only [surfaceOf, Array.getElem?_ofFn, div2_lt_div2_of_even hspEv hlt, ↓reduceDIte, Option.getD_some,
    two_mul_div_two (surfOffset_even d ch.val r.val col.val), hdivP, hmodP, hdR, hmR,
    ch.isLt, r.isLt, Nat.mul_div_cancel_left col.val Nat.two_pos, col.isLt, and_self]

theorem find_zip_nodup {α β : Type} {f : α → UInt64} :
    ∀ {xs : List α} {ys : List β} {a : α} {b : β},
      (xs.map f).Nodup → (a, b) ∈ xs.zip ys →
      (xs.zip ys).find? (fun p => f p.1 == f a) = some (a, b) := by
  intro xs
  induction xs with
  | nil => intro ys _ _ _ hm; cases hm
  | cons x xs ih =>
    intro ys a b hnd hm
    cases ys with
    | nil => cases hm
    | cons y ys =>
      rcases List.nodup_cons.mp hnd with ⟨hNotMem, hndRest⟩
      rcases List.mem_cons.mp hm with heq | hmRest
      · cases heq; simp only [List.zip_cons_cons, List.find?_cons, beq_self_eq_true]
      · have hne : f x ≠ f a := fun hEq => hNotMem (List.mem_map.mpr ⟨a, (List.of_mem_zip hmRest).1, hEq.symm⟩)
        simp only [List.zip_cons_cons, List.find?_cons, beq_eq_false_iff_ne.mpr hne]
        exact ih hndRest hmRest

private theorem u16_reconstruct_le (w : UInt16) :
    (w &&& 0xff).toUInt8.toUInt16 ||| (((w >>> 8) &&& 0xff).toUInt8.toUInt16 <<< 8) = w := by
  apply UInt16.toNat_inj.mp
  rw [UInt16.toNat_or, UInt16.toNat_shiftLeft]
  have h0 : (w &&& 0xff).toUInt8.toUInt16.toNat = w.toNat % 2 ^ 8 := by
    rw [UInt8.toNat_toUInt16, UInt16.toNat_toUInt8, UInt16.toNat_and]
    change (w.toNat &&& (2 ^ 8 - 1)) % 2 ^ 8 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  have hhiLt : w.toNat >>> 8 < 2 ^ 8 := by
    rw [Nat.shiftRight_eq_div_pow]; have := w.toNat_lt; omega
  have h1 : ((w >>> 8) &&& 0xff).toUInt8.toUInt16.toNat = w.toNat >>> 8 := by
    rw [UInt8.toNat_toUInt16, UInt16.toNat_toUInt8, UInt16.toNat_and, UInt16.toNat_shiftRight]
    change ((w.toNat >>> 8) &&& (2 ^ 8 - 1)) % 2 ^ 8 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod, Nat.mod_eq_of_lt hhiLt]
  have h8 : (8 : UInt16).toNat % 16 = 8 := rfl
  have hShlLt : (w.toNat >>> 8) <<< 8 < 2 ^ 16 := by
    rw [Nat.shiftLeft_eq]; omega
  rw [h0, h1, h8, Nat.mod_eq_of_lt hShlLt]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hi : i < 8
  · have hge : ¬ (8 ≤ i) := by omega
    simp only [hi, decide_true, Bool.true_and, hge, decide_false, Bool.false_and, Bool.or_false]
  · have hge : 8 ≤ i := by omega
    have hadd : 8 + (i - 8) = i := by omega
    simp only [hi, decide_false, Bool.false_and, hge, decide_true, Bool.true_and, Bool.false_or, hadd]

private theorem le_alignUp (n align : Nat) : n ≤ alignUp n align := by
  unfold alignUp
  split
  · exact Nat.le_refl n
  · dsimp only; split
    · exact Nat.le_refl n
    · omega

private theorem runtimeBeforeStatic_all_static :
    ∀ {l : List DagAneInput}, l.all (·.isStatic) = true →
      l.filter (!·.isStatic) = [] ∧ l.filter (·.isStatic) = l
  | [], _ => ⟨rfl, rfl⟩
  | x :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases runtimeBeforeStatic_all_static h.2 with ⟨hf, ht⟩
    rw [List.filter_cons_of_neg (by simp [h.1]), List.filter_cons_of_pos h.1, hf, ht]
    exact ⟨rfl, rfl⟩

private theorem runtimeBeforeStaticAux_true_all_static :
    ∀ {l : List DagAneInput}, runtimeBeforeStaticAux true l = true → l.all (·.isStatic) = true
  | [], _ => rfl
  | x :: xs, h => by
    unfold runtimeBeforeStaticAux at h
    cases hx : x.isStatic with
    | true =>
      simp only [hx, ↓reduceIte] at h
      simp only [List.all_cons, hx, Bool.true_and]
      exact runtimeBeforeStaticAux_true_all_static h
    | false =>
      simp only [hx, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_and] at h

theorem runtimeBeforeStatic_split :
    ∀ {l : List DagAneInput}, runtimeBeforeStatic l = true →
      l = l.filter (!·.isStatic) ++ l.filter (·.isStatic)
  | [], _ => rfl
  | x :: xs, h => by
    unfold runtimeBeforeStatic runtimeBeforeStaticAux at h
    cases hx : x.isStatic with
    | false =>
      have h' : runtimeBeforeStatic xs = true := by
        unfold runtimeBeforeStatic
        simpa only [hx, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and] using h
      rw [List.filter_cons_of_pos (by simp [hx]), List.filter_cons_of_neg (by simp [hx]), List.cons_append]
      exact congrArg (x :: ·) (runtimeBeforeStatic_split h')
    | true =>
      have h' : xs.all (·.isStatic) = true :=
        runtimeBeforeStaticAux_true_all_static (by simpa only [hx, ↓reduceIte] using h)
      rcases runtimeBeforeStatic_all_static h' with ⟨hf, ht⟩
      rw [List.filter_cons_of_neg (by simp [hx]), List.filter_cons_of_pos hx, hf, ht, List.nil_append]

private theorem mem_insertStaticByAlign {x y : DagAneInput} :
    ∀ {ys : List DagAneInput}, y ∈ insertStaticByAlign x ys ↔ y = x ∨ y ∈ ys
  | [] => by simp [insertStaticByAlign]
  | z :: zs => by
    unfold insertStaticByAlign
    split
    · simp only [List.mem_cons]
    · simp only [List.mem_cons, mem_insertStaticByAlign]
      exact ⟨fun h => by rcases h with rfl | rfl | h' <;> simp [*],
             fun h => by rcases h with rfl | rfl | h' <;> simp [*]⟩

private theorem mem_sortStaticByAlign {y : DagAneInput} :
    ∀ {xs : List DagAneInput}, y ∈ sortStaticByAlign xs ↔ y ∈ xs
  | [] => by simp [sortStaticByAlign]
  | x :: xs => by
    simp only [sortStaticByAlign, mem_insertStaticByAlign, List.mem_cons, mem_sortStaticByAlign]

private theorem nodup_map_id_insertStaticByAlign {x : DagAneInput} :
    ∀ {ys : List DagAneInput},
      x.id ∉ ys.map (·.id) → (ys.map (·.id)).Nodup →
      ((insertStaticByAlign x ys).map (·.id)).Nodup
  | [], _, _ => List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | z :: zs, hNotMem, hNd => by
    unfold insertStaticByAlign
    split
    · exact List.nodup_cons.mpr ⟨hNotMem, hNd⟩
    · simp only [List.map_cons, List.mem_cons, not_or] at hNotMem
      rcases List.nodup_cons.mp hNd with ⟨hzNot, hzsNd⟩
      refine List.nodup_cons.mpr ⟨fun hMem => ?_, nodup_map_id_insertStaticByAlign hNotMem.2 hzsNd⟩
      rcases List.mem_map.mp hMem with ⟨w, hwMem, hwId⟩
      rcases mem_insertStaticByAlign.mp hwMem with rfl | hwZs
      · exact hNotMem.1 hwId
      · exact hzNot (List.mem_map.mpr ⟨w, hwZs, hwId⟩)

private theorem nodup_map_id_sortStaticByAlign :
    ∀ {xs : List DagAneInput}, (xs.map (·.id)).Nodup → ((sortStaticByAlign xs).map (·.id)).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hNd => by
    rcases List.nodup_cons.mp hNd with ⟨hxNot, hxsNd⟩
    refine nodup_map_id_insertStaticByAlign (fun hMem => ?_) (nodup_map_id_sortStaticByAlign hxsNd)
    rcases List.mem_map.mp hMem with ⟨w, hwMem, hwId⟩
    exact hxNot (List.mem_map.mpr ⟨w, mem_sortStaticByAlign.mp hwMem, hwId⟩)

private theorem layoutStaticSlotsAux_map_fst (curOff : Nat) :
    ∀ (xs : List DagAneInput), (layoutStaticSlotsAux curOff xs).1.map Prod.fst = xs
  | [] => rfl
  | x :: xs => by
    simp only [layoutStaticSlotsAux, List.map_cons]
    exact congrArg (x :: ·) (layoutStaticSlotsAux_map_fst _ xs)

private theorem layoutStaticSlotsAux_mem_ge :
    ∀ {curOff : Nat} {xs : List DagAneInput} {inp : DagAneInput} {off : Nat},
      (inp, off) ∈ (layoutStaticSlotsAux curOff xs).1 → curOff ≤ off
  | _, [], _, _, hm => by cases hm
  | curOff, x :: xs, inp, off, hm => by
    simp only [layoutStaticSlotsAux, List.mem_cons] at hm
    have hGeX : curOff ≤ alignUp curOff (staticSlotAlign x.dims) := le_alignUp _ _
    rcases hm with heq | hmRest
    · cases heq; exact hGeX
    · have hGeRest := layoutStaticSlotsAux_mem_ge hmRest
      omega

private theorem staticSlotWordAt_none_of_lt {inp : DagAneInput} {slotOff byteOff : Nat}
    (h : slotOff + surfSpan inp.dims ≤ byteOff) :
    staticSlotWordAt inp slotOff byteOff = none := by
  unfold staticSlotWordAt
  cases inp.staticData? with
  | none => rfl
  | some ws =>
    have hF : (slotOff <= byteOff && byteOff < slotOff + surfSpan inp.dims) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hF, Bool.false_eq_true, ↓reduceIte]

private theorem staticSlotsWordAt_of_mem_aux :
    ∀ {curOff : Nat} {xs : List DagAneInput} {inp : DagAneInput} {off byteOff : Nat} {w : UInt16},
      (inp, off) ∈ (layoutStaticSlotsAux curOff xs).1 →
      staticSlotWordAt inp off byteOff = some w →
      staticSlotsWordAt (layoutStaticSlotsAux curOff xs).1 byteOff = w
  | _, [], _, _, _, _, hm, _ => by cases hm
  | curOff, x :: xs, inp, off, byteOff, w, hm, hw => by
    unfold layoutStaticSlotsAux at hm ⊢
    dsimp only at hm ⊢
    simp only [staticSlotsWordAt]
    rcases List.mem_cons.mp hm with heq | hmRest
    · cases heq; rw [hw]
    · have hOffGe : alignUp curOff (staticSlotAlign x.dims) + surfSpan x.dims ≤ off :=
        layoutStaticSlotsAux_mem_ge hmRest
      have hByteGeOff : off ≤ byteOff := by
        unfold staticSlotWordAt at hw
        cases hsd : inp.staticData? with
        | none => rw [hsd] at hw; cases hw
        | some ws =>
          rw [hsd] at hw; dsimp only at hw
          by_cases hB : (off <= byteOff && byteOff < off + surfSpan inp.dims) = true
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hB; exact hB.1
          · simp only [hB] at hw; cases hw
      rw [staticSlotWordAt_none_of_lt (Nat.le_trans hOffGe hByteGeOff)]
      exact staticSlotsWordAt_of_mem_aux hmRest hw

private theorem staticSlotWordAt_surfOffset
    {inp : DagAneInput} {ws : Array UInt16} {slotOff : Nat}
    (hSt : inp.staticData? = some ws)
    (ch : Fin inp.dims.c) (r : Fin inp.dims.h) (col : Fin inp.dims.w) :
    staticSlotWordAt inp slotOff (slotOff + surfOffset inp.dims ch.val r.val col.val) =
      some (wordsToTensor inp.dims ws ch r col) := by
  have hcol : 2 * col.val < surfRow inp.dims :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left col.isLt Nat.two_pos) (alignUp64_ge _)
  have hrc : r.val * surfRow inp.dims + 2 * col.val < surfPlane inp.dims := mul_add_lt_mul r.isLt hcol
  have hAssoc : surfOffset inp.dims ch.val r.val col.val =
      ch.val * surfPlane inp.dims + (r.val * surfRow inp.dims + 2 * col.val) := Nat.add_assoc _ _ _
  have hlt : surfOffset inp.dims ch.val r.val col.val < surfSpan inp.dims :=
    hAssoc ▸ mul_add_lt_mul ch.isLt hrc
  rcases div_mod_linear (a := ch.val) hrc with ⟨hdP, hmP⟩
  rcases div_mod_linear (a := r.val) hcol with ⟨hdR, hmR⟩
  have hdivP : surfOffset inp.dims ch.val r.val col.val / surfPlane inp.dims = ch.val := hAssoc ▸ hdP
  have hmodP : surfOffset inp.dims ch.val r.val col.val % surfPlane inp.dims =
      r.val * surfRow inp.dims + 2 * col.val := hAssoc ▸ hmP
  unfold staticSlotWordAt wordsToTensor
  rw [hSt]
  have hCond : (slotOff <= slotOff + surfOffset inp.dims ch.val r.val col.val &&
      slotOff + surfOffset inp.dims ch.val r.val col.val < slotOff + surfSpan inp.dims) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hCond, ↓reduceIte, Nat.add_sub_cancel_left, hdivP, hmodP, hdR, hmR,
    Nat.mul_div_cancel_left col.val Nat.two_pos, ch.isLt, r.isLt, col.isLt, decide_true, Bool.and_self]

private theorem packStaticConstSurface_getD_slot
    {stInps : List DagAneInput} {inp : DagAneInput} {ws : Array UInt16} {slotOff : Nat}
    (hSlotMem : (inp, slotOff) ∈ (layoutStaticSlots stInps).1)
    (hSt : inp.staticData? = some ws)
    (hOff64 : slotOff % 64 = 0)
    (hBound : slotOff + surfSpan inp.dims ≤ surfSpan (packedConstSurfDims (layoutStaticSlots stInps).2))
    (ch : Fin inp.dims.c) (r : Fin inp.dims.h) (col : Fin inp.dims.w) :
    (packStaticConstSurface stInps).getD
      (({ layout := .chw, base := slotOff, chanStride := surfPlane inp.dims, rowStride := surfRow inp.dims } : MemPort).offset
        ch.val r.val col.val / 2) none = some (wordsToTensor inp.dims ws ch r col) := by
  have hcol : 2 * col.val < surfRow inp.dims :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left col.isLt Nat.two_pos) (alignUp64_ge _)
  have hrc : r.val * surfRow inp.dims + 2 * col.val < surfPlane inp.dims := mul_add_lt_mul r.isLt hcol
  have hAssoc : surfOffset inp.dims ch.val r.val col.val =
      ch.val * surfPlane inp.dims + (r.val * surfRow inp.dims + 2 * col.val) := Nat.add_assoc _ _ _
  have hlt : surfOffset inp.dims ch.val r.val col.val < surfSpan inp.dims :=
    hAssoc ▸ mul_add_lt_mul ch.isLt hrc
  have hOffEq : ({ layout := .chw, base := slotOff, chanStride := surfPlane inp.dims, rowStride := surfRow inp.dims } : MemPort).offset
      ch.val r.val col.val = slotOff + surfOffset inp.dims ch.val r.val col.val := by
    simp only [MemPort.offset, surfOffset, Nat.add_assoc]
  have hByteLt : slotOff + surfOffset inp.dims ch.val r.val col.val <
      surfSpan (packedConstSurfDims (layoutStaticSlots stInps).2) := by omega
  have hByteEv : (slotOff + surfOffset inp.dims ch.val r.val col.val) % 2 = 0 := by
    have h1 := surfOffset_even inp.dims ch.val r.val col.val; omega
  have hSpEv : surfSpan (packedConstSurfDims (layoutStaticSlots stInps).2) % 2 = 0 :=
    mul_mod_zero_of_right (surfPlane_dvd_2 _)
  have hIdxLt : (slotOff + surfOffset inp.dims ch.val r.val col.val) / 2 <
      surfSpan (packedConstSurfDims (layoutStaticSlots stInps).2) / 2 :=
    div2_lt_div2_of_even hSpEv hByteLt
  have hWordEq : staticSlotsWordAt (layoutStaticSlots stInps).1
      (slotOff + surfOffset inp.dims ch.val r.val col.val) =
      wordsToTensor inp.dims ws ch r col :=
    staticSlotsWordAt_of_mem_aux hSlotMem (staticSlotWordAt_surfOffset hSt ch r col)
  rw [hOffEq, Array.getD_eq_getD_getElem?]
  unfold packStaticConstSurface decodeBytesToSurface encodeStaticConstSurfaceBytes
  simp only [ByteArray.size, Array.size_ofFn, Array.getElem?_ofFn, hIdxLt, ↓reduceDIte,
    Option.getD_some]
  have hLoLt : 2 * ((slotOff + surfOffset inp.dims ch.val r.val col.val) / 2) <
      (Array.ofFn (n := surfSpan (packedConstSurfDims (layoutStaticSlots stInps).2)) fun i =>
        let w := staticSlotsWordAt (layoutStaticSlots stInps).1 ((i.val / 2) * 2)
        if i.val % 2 == 0 then (w &&& 0xff).toUInt8 else ((w >>> 8) &&& 0xff).toUInt8).size := by
    rw [Array.size_ofFn]; omega
  have hHiLt : 2 * ((slotOff + surfOffset inp.dims ch.val r.val col.val) / 2) + 1 <
      (Array.ofFn (n := surfSpan (packedConstSurfDims (layoutStaticSlots stInps).2)) fun i =>
        let w := staticSlotsWordAt (layoutStaticSlots stInps).1 ((i.val / 2) * 2)
        if i.val % 2 == 0 then (w &&& 0xff).toUInt8 else ((w >>> 8) &&& 0xff).toUInt8).size := by
    rw [Array.size_ofFn]; omega
  change some (((Array.ofFn (n := surfSpan (packedConstSurfDims (layoutStaticSlots stInps).2)) fun i =>
      let w := staticSlotsWordAt (layoutStaticSlots stInps).1 ((i.val / 2) * 2)
      if i.val % 2 == 0 then (w &&& 0xff).toUInt8 else ((w >>> 8) &&& 0xff).toUInt8)[2 * ((slotOff + surfOffset inp.dims ch.val r.val col.val) / 2)]'hLoLt).toUInt16 |||
    (((Array.ofFn (n := surfSpan (packedConstSurfDims (layoutStaticSlots stInps).2)) fun i =>
      let w := staticSlotsWordAt (layoutStaticSlots stInps).1 ((i.val / 2) * 2)
      if i.val % 2 == 0 then (w &&& 0xff).toUInt8 else ((w >>> 8) &&& 0xff).toUInt8)[2 * ((slotOff + surfOffset inp.dims ch.val r.val col.val) / 2) + 1]'hHiLt).toUInt16 <<< 8)) =
    some (wordsToTensor inp.dims ws ch r col)
  simp only [Array.getElem_ofFn]
  have hDiv0 : (2 * ((slotOff + surfOffset inp.dims ch.val r.val col.val) / 2)) / 2 * 2 =
      slotOff + surfOffset inp.dims ch.val r.val col.val := by omega
  have hDiv1 : (2 * ((slotOff + surfOffset inp.dims ch.val r.val col.val) / 2) + 1) / 2 * 2 =
      slotOff + surfOffset inp.dims ch.val r.val col.val := by omega
  have hMod0 : (2 * ((slotOff + surfOffset inp.dims ch.val r.val col.val) / 2)) % 2 = 0 := by omega
  have hMod1 : (2 * ((slotOff + surfOffset inp.dims ch.val r.val col.val) / 2) + 1) % 2 = 1 := by omega
  simp only [hDiv0, hDiv1, hMod0, hMod1, beq_self_eq_true, ↓reduceIte,
    show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true]
  rw [u16_reconstruct_le, hWordEq]

private theorem tensorNormed_wordsToTensor {d : TensorDims} {ws : Array UInt16}
    (hNorm : staticWordsNeNorm (some ws) = true) :
    TensorNormed d (wordsToTensor d ws) := by
  intro ch r col
  unfold wordsToTensor
  simp only [staticWordsNeNorm, Array.all_eq_true, beq_iff_eq] at hNorm
  rw [Array.getD_eq_getD_getElem?]
  cases h : ws[ch.val * (d.h * d.w) + r.val * d.w + col.val]? with
  | none => rfl
  | some w =>
    simp only [Option.getD_some]
    have hLt : ch.val * (d.h * d.w) + r.val * d.w + col.val < ws.size := by
      cases Nat.lt_or_ge (ch.val * (d.h * d.w) + r.val * d.w + col.val) ws.size with
      | inl hlt => exact hlt
      | inr hge => rw [Array.getElem?_eq_none hge] at h; cases h
    have hw := hNorm _ hLt
    rw [Array.getElem?_eq_getElem hLt, Option.some.injEq] at h
    exact h ▸ hw

private theorem initRuntimeDagLoc_props {inputsNormed : Bool} :
    ∀ {ss : List ValidatedSurface} {inps : List DagAneInput} {loc0 : LiveLocMap},
      initRuntimeDagLoc inputsNormed ss inps = .ok loc0 →
      ss.length = inps.length ∧
      (∀ (s : ValidatedSurface) (inp : DagAneInput), (s, inp) ∈ ss.zip inps →
        s.span.toNat = surfSpan inp.dims ∧ inp.staticData? = none) ∧
      (∀ v reg d normed, (v, reg, d, normed) ∈ loc0 →
        ∃ s, (s, { id := v, dims := d, staticData? := none : DagAneInput }) ∈ ss.zip inps ∧
          reg = inputSurfRegion s d ∧ normed = inputsNormed) := by
  intro ss
  induction ss with
  | nil =>
    intro inps loc0 h
    cases inps with
    | cons _ _ => cases h
    | nil => cases h; exact ⟨rfl, fun _ _ hm => (by cases hm), fun _ _ _ _ hm => (by cases hm)⟩
  | cons s ss ih =>
    intro inps loc0 h
    cases inps with
    | nil => cases h
    | cons inp inps =>
      unfold initRuntimeDagLoc at h
      refine eguard h fun hNoneB h1 => eguardBeq h1 fun hSpan h2 => ebind h2 fun rest hRest hPure => ?_
      cases hPure; clear h h1 h2
      have hNone : inp.staticData? = none := Option.isNone_iff_eq_none.mp hNoneB
      rcases ih hRest with ⟨hLenRest, hSpRest, hLocRest⟩
      refine ⟨by simp only [List.length_cons, hLenRest], fun s' inp' hm => ?_, fun v reg d normed hm => ?_⟩
      · rcases List.mem_cons.mp hm with heq | hm'
        · cases heq; exact ⟨hSpan, hNone⟩
        · exact hSpRest s' inp' hm'
      · rcases List.mem_cons.mp hm with heq | hm'
        · cases heq
          have hInpEq : inp = { id := inp.id, dims := inp.dims, staticData? := none : DagAneInput } := by
            cases inp; simp only at hNone; subst hNone; rfl
          exact ⟨s, hInpEq ▸ List.mem_cons_self .., rfl, rfl⟩
        · obtain ⟨s', hm', hr', hn'⟩ := hLocRest v reg d normed hm'
          exact ⟨s', List.mem_cons_of_mem _ hm', hr', hn'⟩

private theorem initStaticDagLoc_props {constSurf : ValidatedSurface} {slots : List (DagAneInput × Nat)} :
    ∀ {inps : List DagAneInput} {loc0 : LiveLocMap},
      initStaticDagLoc constSurf slots inps = .ok loc0 →
      ∀ v reg d normed, (v, reg, d, normed) ∈ loc0 →
        ∃ inp ws inp' off,
          inp ∈ inps ∧ inp.id = v ∧ inp.dims = d ∧ inp.staticData? = some ws ∧
          slots.find? (fun p => p.1.id == inp.id) = some (inp', off) ∧
          off % 64 = 0 ∧ off + surfSpan d ≤ constSurf.span.toNat ∧
          reg = inputSurfRegionAt constSurf d off ∧ normed = staticWordsNeNorm (some ws) := by
  intro inps
  induction inps with
  | nil => intro _ h; cases h; intro _ _ _ _ hm; cases hm
  | cons inp inps ih =>
    intro loc0 h
    unfold initStaticDagLoc at h
    refine eguard h fun hSomeB h1 => ereqSome h1 fun pair hFind h2 => ?_
    rcases pair with ⟨inp', off⟩
    refine eguard h2 fun hSlotOk h3 => ebind h3 fun rest hRest hPure => ?_
    cases hPure; clear h h1 h2 h3
    obtain ⟨ws, hWs⟩ := Option.isSome_iff_exists.mp hSomeB
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hSlotOk
    intro v reg d normed hm
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq
      exact ⟨inp, ws, inp', off, List.mem_cons_self .., rfl, rfl, hWs, hFind,
        hSlotOk.1.1, hSlotOk.2, rfl, by rw [hWs]⟩
    · obtain ⟨inp0, ws0, inp0', off0, hm0, hid0, hd0, hws0, hf0, h64, hbnd, hreg, hnorm⟩ :=
        ih hRest v reg d normed hm'
      exact ⟨inp0, ws0, inp0', off0, List.mem_cons_of_mem _ hm0, hid0, hd0, hws0, hf0, h64, hbnd, hreg, hnorm⟩

-- ============================================================================
-- 4a'. Packed Runtime Input Surface & `initDagLoc` Lemmas
-- ============================================================================

private theorem writeSurfaceSlice_size (dst : Machine.Surface UInt16) (wOff : Nat)
    (src : Machine.Surface UInt16) :
    (writeSurfaceSlice dst wOff src).size = dst.size := by
  unfold writeSurfaceSlice; exact Array.size_ofFn

private theorem writeSurfaceSlice_getD_in {dst : Machine.Surface UInt16} {wOff : Nat}
    {src : Machine.Surface UInt16} {k : Nat}
    (hLo : wOff ≤ k) (hHi : k < wOff + src.size) (hDst : k < dst.size) :
    (writeSurfaceSlice dst wOff src).getD k none = src.getD (k - wOff) none := by
  rw [Array.getD_eq_getD_getElem?, writeSurfaceSlice, Array.getElem?_ofFn]
  simp only [hDst, ↓reduceDIte, Option.getD_some, hLo, hHi, and_self, ↓reduceIte]

private theorem writeSurfaceSlice_getD_out {dst : Machine.Surface UInt16} {wOff : Nat}
    {src : Machine.Surface UInt16} {k : Nat}
    (hOut : k < wOff ∨ wOff + src.size ≤ k) :
    (writeSurfaceSlice dst wOff src).getD k none = dst.getD k none := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, writeSurfaceSlice, Array.getElem?_ofFn]
  by_cases hk : k < dst.size
  · have hNot : ¬(wOff ≤ k ∧ k < wOff + src.size) := by omega
    rw [Array.getElem?_eq_getElem hk]
    simp only [hk, ↓reduceDIte, Option.getD_some, hNot, ↓reduceIte]
    rfl
  · simp only [hk, ↓reduceDIte, Array.getElem?_eq_none (Nat.le_of_not_lt hk)]

theorem blitSurfaceSlots_size (dst : Machine.Surface UInt16) :
    ∀ (slots : List (Nat × Machine.Surface UInt16)),
      (blitSurfaceSlots dst slots).size = dst.size
  | [] => rfl
  | (bOff, src) :: rest => by
    unfold blitSurfaceSlots
    rw [blitSurfaceSlots_size _ rest, writeSurfaceSlice_size]

private theorem blitSurfaceSlots_getD_of_lt {k : Nat} :
    ∀ {dst : Machine.Surface UInt16} {slots : List (Nat × Machine.Surface UInt16)},
      (∀ p ∈ slots, k < p.1 / 2) →
      (blitSurfaceSlots dst slots).getD k none = dst.getD k none
  | _, [], _ => rfl
  | dst, (bOff, src) :: rest, hLt => by
    unfold blitSurfaceSlots
    rw [blitSurfaceSlots_getD_of_lt (fun p hp => hLt p (List.mem_cons_of_mem _ hp))]
    exact writeSurfaceSlice_getD_out (Or.inl (hLt (bOff, src) (List.mem_cons_self ..)))

theorem mem_insertDedicatedCand {x : Nat × DagAneInput × Nat} :
    ∀ {l : List (Nat × DagAneInput × Nat)} {y : Nat × DagAneInput × Nat},
      y ∈ insertDedicatedCand x l ↔ y = x ∨ y ∈ l
  | [], y => by simp [insertDedicatedCand]
  | z :: zs, y => by
    rcases x with ⟨xi, xinp, xt⟩
    rcases z with ⟨zi, zinp, zt⟩
    unfold insertDedicatedCand; dsimp only
    split
    · simp only [List.mem_cons]
    · simp only [List.mem_cons, mem_insertDedicatedCand]
      constructor
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

theorem mem_sortDedicatedCands :
    ∀ {l : List (Nat × DagAneInput × Nat)} {y : Nat × DagAneInput × Nat},
      y ∈ sortDedicatedCands l ↔ y ∈ l
  | [], _ => by simp [sortDedicatedCands]
  | x :: xs, y => by
    unfold sortDedicatedCands
    rw [mem_insertDedicatedCand, mem_sortDedicatedCands, List.mem_cons]

private theorem length_insertDedicatedCand (x : Nat × DagAneInput × Nat) :
    ∀ (l : List (Nat × DagAneInput × Nat)),
      (insertDedicatedCand x l).length = l.length + 1
  | [] => rfl
  | z :: zs => by
    rcases x with ⟨xi, xinp, xt⟩
    rcases z with ⟨zi, zinp, zt⟩
    unfold insertDedicatedCand; dsimp only
    split
    · simp only [List.length_cons]
    · simp only [List.length_cons, length_insertDedicatedCand]

private theorem length_sortDedicatedCands :
    ∀ (l : List (Nat × DagAneInput × Nat)), (sortDedicatedCands l).length = l.length
  | [] => rfl
  | x :: xs => by
    unfold sortDedicatedCands
    rw [length_insertDedicatedCand, length_sortDedicatedCands, List.length_cons]

private theorem length_insertNatAsc (x : Nat) :
    ∀ (l : List Nat), (insertNatAsc x l).length = l.length + 1
  | [] => rfl
  | y :: ys => by
    unfold insertNatAsc
    split
    · simp only [List.length_cons]
    · simp only [List.length_cons, length_insertNatAsc]

private theorem length_sortNatAsc :
    ∀ (l : List Nat), (sortNatAsc l).length = l.length
  | [] => rfl
  | x :: xs => by
    unfold sortNatAsc
    rw [length_insertNatAsc, length_sortNatAsc, List.length_cons]

theorem mem_insertPackedCand {x : Nat × DagAneInput × Bool} :
    ∀ {l : List (Nat × DagAneInput × Bool)} {y : Nat × DagAneInput × Bool},
      y ∈ insertPackedCand x l ↔ y = x ∨ y ∈ l
  | [], y => by simp [insertPackedCand]
  | z :: zs, y => by
    rcases x with ⟨xi, xinp, xnu⟩
    rcases z with ⟨zi, zinp, znu⟩
    unfold insertPackedCand; dsimp only
    split
    · simp only [List.mem_cons]
    · simp only [List.mem_cons, mem_insertPackedCand]
      constructor
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

theorem mem_sortPackedCands :
    ∀ {l : List (Nat × DagAneInput × Bool)} {y : Nat × DagAneInput × Bool},
      y ∈ sortPackedCands l ↔ y ∈ l
  | [], _ => by simp [sortPackedCands]
  | x :: xs, y => by
    unfold sortPackedCands
    rw [mem_insertPackedCand, mem_sortPackedCands, List.mem_cons]

private theorem alignUp_ge_any (n a : Nat) : n ≤ alignUp n a := by
  unfold alignUp
  split
  · exact Nat.le_refl n
  · change n ≤ if (n % a == 0) = true then n else n + (a - n % a)
    split
    · exact Nat.le_refl n
    · have hPos : 0 < a := by
        rename_i hNot _
        simp only [beq_iff_eq] at hNot
        omega
      have hLt : n % a < a := Nat.mod_lt n hPos
      omega

private theorem layoutPackedRuntimeSlotsAux_ge_curOff :
    ∀ (curOff : Nat) (cands : List (Nat × DagAneInput × Bool)),
      ∀ sl ∈ (layoutPackedRuntimeSlotsAux curOff cands).1, curOff ≤ sl.byteOff
  | _, [], _, h => by cases h
  | curOff, (rtIdx, inp, nu) :: rest, sl, hMem => by
    unfold layoutPackedRuntimeSlotsAux at hMem
    dsimp only at hMem
    have hGe : curOff ≤ alignUp curOff (staticSlotAlign inp.dims) := alignUp_ge_any _ _
    rcases List.mem_cons.mp hMem with rfl | hRest
    · exact hGe
    · have hRestGe := layoutPackedRuntimeSlotsAux_ge_curOff
        (alignUp curOff (staticSlotAlign inp.dims) + surfSpan inp.dims) rest sl hRest
      omega

private theorem layoutPackedRuntimeSlotsAux_mem_cands :
    ∀ (curOff : Nat) (cands : List (Nat × DagAneInput × Bool)) (sl : PackedRuntimeSlot),
      sl ∈ (layoutPackedRuntimeSlotsAux curOff cands).1 →
      (sl.rtIdx, sl.inp, sl.needsUnpack) ∈ cands
  | _, [], _, h => by cases h
  | curOff, (rtIdx, inp, nu) :: rest, sl, hMem => by
    unfold layoutPackedRuntimeSlotsAux at hMem
    dsimp only at hMem
    rcases List.mem_cons.mp hMem with rfl | hRest
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (layoutPackedRuntimeSlotsAux_mem_cands _ rest sl hRest)

/-- Monotonic non-overlapping invariant for a list of `PackedRuntimeSlot`s:
    every slot strictly precedes every later slot (`sl.byteOff + surfSpan sl.inp.dims ≤ sl'.byteOff`). -/
private def SlotsMono : List PackedRuntimeSlot → Prop
  | [] => True
  | sl :: rest =>
    (∀ sl' ∈ rest, sl.byteOff + surfSpan sl.inp.dims ≤ sl'.byteOff) ∧ SlotsMono rest

private theorem layoutPackedRuntimeSlotsAux_mono :
    ∀ (curOff : Nat) (cands : List (Nat × DagAneInput × Bool)),
      SlotsMono (layoutPackedRuntimeSlotsAux curOff cands).1
  | _, [] => trivial
  | curOff, (rtIdx, inp, nu) :: rest => by
    unfold layoutPackedRuntimeSlotsAux; dsimp only
    exact ⟨fun sl' hMem => layoutPackedRuntimeSlotsAux_ge_curOff _ rest sl' hMem,
      layoutPackedRuntimeSlotsAux_mono _ rest⟩

private theorem mem_zipIdx_getElem {α : Type} :
    ∀ (l : List α) (k : Nat) {x : α} {idx : Nat},
      (x, idx) ∈ List.zipIdx l k →
      ∃ h : idx - k < l.length, k ≤ idx ∧ l[idx - k]'h = x
  | [], _, _, _, h => by simp at h
  | a :: as, k, x, idx, h => by
    simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | hRest
    · exact ⟨by simp, Nat.le_refl _, by simp⟩
    · obtain ⟨hLt, hLe, hEq⟩ := mem_zipIdx_getElem as (k + 1) hRest
      have hSub : idx - k = (idx - (k + 1)) + 1 := by omega
      refine ⟨by rw [List.length_cons]; omega, by omega, ?_⟩
      simp only [hSub, List.getElem_cons_succ, hEq]

theorem packRuntimeInputPlan_slot_rtIdx
    {inps : List DagAneInput} {nodes : List DagAneNode}
    {sl : PackedRuntimeSlot}
    (hMem : sl ∈ (packRuntimeInputPlan inps nodes).packedSlots) :
    ∃ hLt : sl.rtIdx < (inps.filter (!·.isStatic)).length,
      (inps.filter (!·.isStatic))[sl.rtIdx]'hLt = sl.inp := by
  unfold packRuntimeInputPlan packRuntimeInputPlanList at hMem
  dsimp only at hMem
  by_cases hLe : (inps.filter (!·.isStatic)).length ≤
      if (!(inps.filter (·.isStatic)).isEmpty) = true then 2 else 3
  · simp only [hLe, ↓reduceIte] at hMem
    cases hMem
  · simp only [hLe, ↓reduceIte] at hMem
    have hInSort := layoutPackedRuntimeSlotsAux_mem_cands _ _ sl hMem
    have hInPack := mem_sortPackedCands.mp hInSort
    rcases List.mem_map.mp hInPack with ⟨⟨idx, inp, tier⟩, hDrop, hEq⟩
    have hIdxEq : idx = sl.rtIdx := congrArg Prod.fst hEq
    have hInpEq : inp = sl.inp := congrArg (fun p => p.2.1) hEq
    subst hIdxEq; subst hInpEq
    have hInRank := List.mem_of_mem_drop hDrop
    have hInIdx := mem_sortDedicatedCands.mp hInRank
    rcases List.mem_map.mp hInIdx with ⟨⟨inp', idx'⟩, hZip, hEq'⟩
    have hIdxEq' : idx' = sl.rtIdx := congrArg Prod.fst hEq'
    have hInpEq' : inp' = sl.inp := congrArg (fun p => p.2.1) hEq'
    subst hIdxEq'; subst hInpEq'
    obtain ⟨hLt, _, hGet⟩ := mem_zipIdx_getElem (inps.filter (!·.isStatic)) 0 hZip
    exact ⟨by simpa using hLt, by simpa using hGet⟩

private theorem packRuntimeInputPlan_slots_mono
    (inps : List DagAneInput) (nodes : List DagAneNode) :
    SlotsMono (packRuntimeInputPlan inps nodes).packedSlots := by
  unfold packRuntimeInputPlan packRuntimeInputPlanList
  dsimp only
  by_cases hLe : (inps.filter (!·.isStatic)).length ≤
      if (!(inps.filter (·.isStatic)).isEmpty) = true then 2 else 3
  · simp only [hLe, ↓reduceIte]; trivial
  · simp only [hLe, ↓reduceIte]; exact layoutPackedRuntimeSlotsAux_mono _ _

theorem array_toList_isEmpty {α : Type} (a : Array α) :
    a.toList.isEmpty = a.isEmpty := by
  cases hL : a.toList with
  | nil =>
    have hSz0 : a.size = 0 := by rw [← Array.length_toList, hL]; rfl
    simp [Array.isEmpty, hSz0]
  | cons _ _ =>
    have hSzPos : a.size ≠ 0 := by
      have : a.size = a.toList.length := rfl
      rw [this, hL]; simp
    simp [Array.isEmpty, hSzPos]

private theorem packRuntimeInputPlan_not_packed_of_raw_le_3
    (inps : List DagAneInput) (nodes : List DagAneNode)
    (hRaw : rawPhysicalInputCount inps.toArray ≤ 3) :
    (packRuntimeInputPlan inps nodes).isPacked = false ∧
    (packRuntimeInputPlan inps nodes).unpackedInputIds = [] := by
  unfold rawPhysicalInputCount at hRaw
  have hRtLen : (inps.filter (!·.isStatic)).length = (runtimeDagInputs inps.toArray).size := by
    rw [runtimeDagInputs, ← Array.length_toList, Array.toList_filter, List.toList_toArray]
  have hStEmpty : (inps.filter (·.isStatic)).isEmpty = (staticDagInputs inps.toArray).isEmpty := by
    simpa only [staticDagInputs, Array.toList_filter, List.toList_toArray] using
      array_toList_isEmpty (staticDagInputs inps.toArray)
  unfold packRuntimeInputPlan packRuntimeInputPlanList
  dsimp only
  rw [hRtLen, hStEmpty]
  cases hSt : (staticDagInputs inps.toArray).isEmpty <;> rw [hSt] at hRaw
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hRaw ⊢
    have hLe : (runtimeDagInputs inps.toArray).size ≤ 2 := by omega
    simp [hLe]
  · simp only [Bool.not_true, ↓reduceIte] at hRaw ⊢
    have hLe : (runtimeDagInputs inps.toArray).size ≤ 3 := by omega
    simp [hLe]

private theorem packRuntimeInputPlan_physCount
    (inputs : Array DagAneInput) (nodes : List DagAneNode) :
    let plan := packRuntimeInputPlan inputs.toList nodes
    let stEmpty := (staticDagInputs inputs).isEmpty
    (plan.isPacked = false →
      physicalInputCount inputs = (runtimeDagInputs inputs).size + (if stEmpty then 0 else 1)) ∧
    (plan.isPacked = true →
      physicalInputCount inputs = plan.dedicatedRtIdxs.length + 1 + (if stEmpty then 0 else 1)) := by
  have hRtLen : (inputs.toList.filter (!·.isStatic)).length = (runtimeDagInputs inputs).size := by
    rw [runtimeDagInputs, ← Array.length_toList, Array.toList_filter]
  have hStEmpty : (inputs.toList.filter (·.isStatic)).isEmpty = (staticDagInputs inputs).isEmpty := by
    simpa only [staticDagInputs, Array.toList_filter] using array_toList_isEmpty (staticDagInputs inputs)
  dsimp only
  unfold packRuntimeInputPlan packRuntimeInputPlanList physicalInputCount
  dsimp only
  rw [hRtLen, hStEmpty]
  by_cases hLe : (runtimeDagInputs inputs).size ≤ if (!(staticDagInputs inputs).isEmpty) = true then 2 else 3
  · simp only [hLe, ↓reduceIte]
    refine ⟨fun _ => ?_, (fun h => by cases h)⟩
    cases hSt : (staticDagInputs inputs).isEmpty <;> (
      rw [hSt] at hLe
      simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte] at hLe ⊢
      by_cases hRt0 : (runtimeDagInputs inputs).size = 0 <;> simp [hRt0] <;> omega)
  · simp only [hLe, ↓reduceIte]
    refine ⟨(fun h => by cases h), fun _ => ?_⟩
    rw [length_sortNatAsc, List.length_map, List.length_take, length_sortDedicatedCands,
      List.length_map, List.length_zipIdx, hRtLen]
    cases hSt : (staticDagInputs inputs).isEmpty <;> (
      rw [hSt] at hLe
      simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte] at hLe ⊢
      by_cases hRt0 : (runtimeDagInputs inputs).size = 0 <;> simp [hRt0] <;> omega)

private theorem blitSurfaceSlots_packed_getD_slot
    {rtSurfs : Array (Machine.Surface UInt16)}
    {slots : List PackedRuntimeSlot} {dst : Machine.Surface UInt16}
    {sl : PackedRuntimeSlot} {t : Tensor UInt16 sl.inp.dims}
    (hMono : SlotsMono slots)
    (hMem : sl ∈ slots)
    (hOff64 : sl.byteOff % 64 = 0)
    (hBound : sl.byteOff + surfSpan sl.inp.dims ≤ 2 * dst.size)
    (hRtSurf : rtSurfs.getD sl.rtIdx #[] = surfaceOf sl.inp.dims t)
    (ch : Fin sl.inp.dims.c) (r : Fin sl.inp.dims.h) (col : Fin sl.inp.dims.w) :
    (blitSurfaceSlots dst (slots.map fun s => (s.byteOff, rtSurfs.getD s.rtIdx #[]))).getD
      (({ layout := .chw, base := sl.byteOff, chanStride := surfPlane sl.inp.dims,
          rowStride := surfRow sl.inp.dims } : MemPort).offset ch.val r.val col.val / 2) none =
      some (t ch r col) := by
  induction slots generalizing dst with
  | nil => cases hMem
  | cons hd tl ih =>
    rcases hMono with ⟨hHdLt, hTlMono⟩
    simp only [List.map_cons, blitSurfaceSlots]
    rcases List.mem_cons.mp hMem with rfl | hInTl
    · have hcol : 2 * col.val < surfRow sl.inp.dims :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left col.isLt Nat.two_pos) (alignUp64_ge _)
      have hrc : r.val * surfRow sl.inp.dims + 2 * col.val < surfPlane sl.inp.dims :=
        mul_add_lt_mul r.isLt hcol
      have hAssoc : surfOffset sl.inp.dims ch.val r.val col.val =
          ch.val * surfPlane sl.inp.dims + (r.val * surfRow sl.inp.dims + 2 * col.val) :=
        Nat.add_assoc _ _ _
      have hlt : surfOffset sl.inp.dims ch.val r.val col.val < surfSpan sl.inp.dims :=
        hAssoc ▸ mul_add_lt_mul ch.isLt hrc
      let pSlot : MemPort := { layout := .chw, base := sl.byteOff, chanStride := surfPlane sl.inp.dims, rowStride := surfRow sl.inp.dims }
      have hOffEq : pSlot.offset ch.val r.val col.val =
          sl.byteOff + surfOffset sl.inp.dims ch.val r.val col.val := by
        simp only [pSlot, MemPort.offset, surfOffset, Nat.add_assoc]
      have hEvO : surfOffset sl.inp.dims ch.val r.val col.val % 2 = 0 :=
        surfOffset_even sl.inp.dims ch.val r.val col.val
      have hSpEv : surfSpan sl.inp.dims % 2 = 0 := mul_mod_zero_of_right (surfPlane_dvd_2 _)
      have hWOff : (sl.byteOff + surfOffset sl.inp.dims ch.val r.val col.val) / 2 =
          sl.byteOff / 2 + surfOffset sl.inp.dims ch.val r.val col.val / 2 := by omega
      have hKeep : ∀ p ∈ tl.map (fun s => (s.byteOff, rtSurfs.getD s.rtIdx #[])),
          (sl.byteOff + surfOffset sl.inp.dims ch.val r.val col.val) / 2 < p.1 / 2 := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨sl', hsl', rfl⟩
        have hLe := hHdLt sl' hsl'
        omega
      rw [hOffEq, blitSurfaceSlots_getD_of_lt hKeep, hRtSurf]
      have hSzSrc : (surfaceOf sl.inp.dims t).size = surfSpan sl.inp.dims / 2 := by
        unfold surfaceOf; exact Array.size_ofFn
      rw [writeSurfaceSlice_getD_in (by omega) (by rw [hSzSrc]; omega) (by omega)]
      have hSub : (sl.byteOff + surfOffset sl.inp.dims ch.val r.val col.val) / 2 - sl.byteOff / 2 =
          surfOffset sl.inp.dims ch.val r.val col.val / 2 := by omega
      rw [hSub]
      have hSurf := surfaceOf_getD_inputPort sl.inp.dims t ch r col
      simpa only [MemPort.offset, surfOffset, Nat.zero_add] using hSurf
    · exact ih hTlMono hInTl (by rw [writeSurfaceSlice_size]; exact hBound)

private theorem packRuntimeInputSurface_getD_slot
    {inps : List DagAneInput} {nodes : List DagAneNode}
    {rtSurfs : Array (Machine.Surface UInt16)}
    {sl : PackedRuntimeSlot} {t : Tensor UInt16 sl.inp.dims}
    (hMem : sl ∈ (packRuntimeInputPlan inps nodes).packedSlots)
    (hOff64 : sl.byteOff % 64 = 0)
    (hBound : sl.byteOff + surfSpan sl.inp.dims ≤ surfSpan (packRuntimeInputPlan inps nodes).packedSurfDims)
    (hRtSurf : rtSurfs.getD sl.rtIdx #[] = surfaceOf sl.inp.dims t)
    (ch : Fin sl.inp.dims.c) (r : Fin sl.inp.dims.h) (col : Fin sl.inp.dims.w) :
    (packRuntimeInputSurface (packRuntimeInputPlan inps nodes) rtSurfs).getD
      (({ layout := .chw, base := sl.byteOff, chanStride := surfPlane sl.inp.dims,
          rowStride := surfRow sl.inp.dims } : MemPort).offset ch.val r.val col.val / 2) none =
      some (t ch r col) := by
  unfold packRuntimeInputSurface
  have hSzZero : (zeroSurface (surfSpan (packRuntimeInputPlan inps nodes).packedSurfDims)).size =
      surfSpan (packRuntimeInputPlan inps nodes).packedSurfDims / 2 := Array.size_replicate
  have hSpEv : surfSpan (packRuntimeInputPlan inps nodes).packedSurfDims % 2 = 0 :=
    mul_mod_zero_of_right (surfPlane_dvd_2 _)
  exact blitSurfaceSlots_packed_getD_slot
    (packRuntimeInputPlan_slots_mono inps nodes) hMem hOff64
    (by rw [hSzZero]; omega) hRtSurf ch r col

private theorem initDedicatedRuntimeDagLoc_props {inputsNormed : Bool} {rtArr : Array DagAneInput} :
    ∀ {ss : List ValidatedSurface} {idxs : List Nat} {loc : LiveLocMap},
      initDedicatedRuntimeDagLoc inputsNormed rtArr ss idxs = .ok loc →
      ∃ hLen : ss.length = idxs.length,
        (∀ (k : Nat) (hk : k < idxs.length),
          ∃ (hrt : idxs[k] < rtArr.size),
            (ss[k]'(hLen.symm ▸ hk)).span.toNat = surfSpan rtArr[idxs[k]].dims) ∧
        (∀ v reg d normed, (v, reg, d, normed) ∈ loc →
          ∃ (k : Nat) (hk : k < idxs.length) (hrt : idxs[k] < rtArr.size),
            rtArr[idxs[k]].id = v ∧ rtArr[idxs[k]].dims = d ∧
            reg = inputSurfRegion (ss[k]'(hLen.symm ▸ hk)) d ∧ normed = inputsNormed) := by
  intro ss
  induction ss with
  | nil =>
    intro idxs loc h
    cases idxs with
    | cons _ _ => cases h
    | nil => cases h; exact ⟨rfl, fun _ hk => (by cases hk), fun _ _ _ _ hm => (by cases hm)⟩
  | cons s ss ih =>
    intro idxs loc h
    cases idxs with
    | nil => cases h
    | cons rtIdx idxs =>
      unfold initDedicatedRuntimeDagLoc at h
      refine ereqSome h fun inp hGet h1 => eguardBeq h1 fun hSpan h2 =>
        ebind h2 fun rest hRest hPure => ?_
      cases hPure; clear h h1 h2
      have hRtLt : rtIdx < rtArr.size := by
        cases Nat.lt_or_ge rtIdx rtArr.size with
        | inl hlt => exact hlt
        | inr hge => rw [Array.getElem?_eq_none hge] at hGet; cases hGet
      have hInpEq : rtArr[rtIdx]'hRtLt = inp := by
        rw [Array.getElem?_eq_getElem hRtLt, Option.some.injEq] at hGet; exact hGet
      rcases ih hRest with ⟨hLen, hSpRest, hLocRest⟩
      refine ⟨by simp only [List.length_cons, hLen], fun k hk => ?_, fun v reg d normed hm => ?_⟩
      · cases k with
        | zero => exact ⟨hRtLt, by simpa only [List.getElem_cons_zero, hInpEq] using hSpan⟩
        | succ k' =>
          obtain ⟨hrt', hsp'⟩ := hSpRest k' (Nat.lt_of_succ_lt_succ hk)
          exact ⟨hrt', hsp'⟩
      · rcases List.mem_cons.mp hm with heq | hm'
        · cases heq
          exact ⟨0, Nat.zero_lt_succ _, hRtLt, congrArg DagAneInput.id hInpEq,
            congrArg DagAneInput.dims hInpEq, rfl, rfl⟩
        · obtain ⟨k', hk', hrt', hid', hd', hreg', hnorm'⟩ := hLocRest v reg d normed hm'
          exact ⟨k' + 1, Nat.succ_lt_succ hk', hrt', hid', hd', hreg', hnorm'⟩

private theorem initPackedRuntimeDagLoc_props {inputsNormed : Bool} {packedSurf : ValidatedSurface} :
    ∀ {slots : List PackedRuntimeSlot} {loc : LiveLocMap},
      initPackedRuntimeDagLoc inputsNormed packedSurf slots = .ok loc →
      ∀ v reg d normed, (v, reg, d, normed) ∈ loc →
        ∃ sl ∈ slots,
          sl.inp.id = v ∧ sl.inp.dims = d ∧
          sl.byteOff % 64 = 0 ∧ sl.byteOff + surfSpan d ≤ packedSurf.span.toNat ∧
          reg = inputSurfRegionAt packedSurf d sl.byteOff ∧ normed = inputsNormed := by
  intro slots
  induction slots with
  | nil => intro _ h; cases h; intro _ _ _ _ hm; cases hm
  | cons sl rest ih =>
    intro loc h
    unfold initPackedRuntimeDagLoc at h
    refine eguard h fun hSlotOk h1 => ebind h1 fun restLoc hRest hPure => ?_
    cases hPure; clear h h1
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hSlotOk
    intro v reg d normed hm
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq
      exact ⟨sl, List.mem_cons_self .., rfl, rfl, hSlotOk.1.1, hSlotOk.2, rfl, rfl⟩
    · obtain ⟨sl', hm', hid', hd', h64', hbnd', hreg', hnorm'⟩ := ih hRest v reg d normed hm'
      exact ⟨sl', List.mem_cons_of_mem _ hm', hid', hd', h64', hbnd', hreg', hnorm'⟩

theorem mem_zip_ofFn_find {n : Nat} (ss : List ValidatedSurface)
    (f : Fin n → DagAneInput) (g : (i : Fin n) → Tensor UInt16 (f i).dims) (hlen : ss.length = n) :
    ∀ {s : ValidatedSurface} {v : ValueId} {d : TensorDims},
      (s, { id := v, dims := d : DagAneInput }) ∈ ss.zip (List.ofFn f) →
      ∃ (i : Fin n), (f i).dims = d ∧ (f i).id = v ∧
        (s, surfaceOf (f i).dims (g i)) ∈ ss.zip (List.ofFn fun j : Fin n => surfaceOf (f j).dims (g j)) ∧
        ((f i).id, (⟨(f i).dims, g i⟩ : DagVal)) ∈
          List.ofFn (fun j : Fin n => ((f j).id, (⟨(f j).dims, g j⟩ : DagVal))) := by
  induction n generalizing ss with
  | zero => intro _ _ _ hm; rw [List.ofFn_zero, List.zip_nil_right] at hm; cases hm
  | succ k ih =>
    cases ss with
    | nil => cases hlen
    | cons s0 srest =>
      intro s v d hm; rw [List.ofFn_succ] at hm
      rcases List.mem_cons.mp hm with heq | hmRest
      · obtain ⟨hs, hf⟩ := Prod.mk.inj heq; subst hs
        exact ⟨0, congrArg DagAneInput.dims hf.symm, congrArg DagAneInput.id hf.symm,
          by rw [List.ofFn_succ]; exact List.mem_cons_self ..,
          by rw [List.ofFn_succ]; exact List.mem_cons_self ..⟩
      · obtain ⟨i, hd, hid, hSurf, hEnv⟩ :=
          ih srest (fun j => f j.succ) (fun j => g j.succ) (Nat.succ.inj hlen) hmRest
        exact ⟨i.succ, hd, hid,
          by rw [List.ofFn_succ]; exact List.mem_cons_of_mem _ hSurf,
          by rw [List.ofFn_succ]; exact List.mem_cons_of_mem _ hEnv⟩

theorem lookupDagVal_of_mem_nodup :
    ∀ {env : DagEnv} {v : ValueId} {val : DagVal},
      (env.map Prod.fst).Nodup → (v, val) ∈ env → lookupDagVal env v = some val := by
  intro env
  induction env with
  | nil => intro _ _ _ hm; cases hm
  | cons hd rest ih =>
    rcases hd with ⟨k, _⟩
    intro v val hnd hm
    rcases List.nodup_cons.mp hnd with ⟨hNotMem, hndRest⟩
    rcases List.mem_cons.mp hm with heq | hmRest
    · cases heq; simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte]
    · have hne : k ≠ v := fun hEq => by subst hEq; exact hNotMem (List.mem_map.mpr ⟨(k, val), hmRest, rfl⟩)
      simp only [lookupDagVal, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
      exact ih hndRest hmRest

private theorem array_toList_eq_ofFn {α : Type} (a : Array α) :
    a.toList = List.ofFn (fun i : Fin a.size => a[i.val]'i.isLt) :=
  List.ext_getElem (by rw [Array.length_toList, List.length_ofFn])
    (fun i h1 h2 => by rw [Array.getElem_toList, List.getElem_ofFn])

private theorem initEnv_dom_aux {n : Nat} (f : Fin n → DagAneInput)
    (g : (i : Fin n) → Tensor UInt16 (f i).dims) (k : ValueId) :
    (lookupDagVal (List.ofFn fun i : Fin n => ((f i).id, (⟨(f i).dims, g i⟩ : DagVal))) k).isSome =
    (lookupShape (dagInputShapeEnv (List.ofFn f)) k).isSome := by
  induction n with
  | zero => rfl
  | succ _ ih =>
    rw [List.ofFn_succ, List.ofFn_succ, dagInputShapeEnv, lookupDagVal, lookupShape]
    cases hEq : ((f 0).id == k) with
    | true => rfl
    | false => exact ih (fun i => f i.succ) (fun i => g i.succ)

theorem initMultiDagEnv_dom (desc : MultiDagAneDesc) (xs : desc.Inputs) (k : ValueId) :
    (lookupDagVal (initMultiDagEnv desc xs) k).isSome =
    (lookupShape (dagInputShapeEnv desc.inputs.toList) k).isSome := by
  rw [array_toList_eq_ofFn]
  exact initEnv_dom_aux (fun i => desc.inputs[i.val]'i.isLt) (fun i => dagInputTensor desc.inputs xs i) k

theorem initMultiDagEnv_shapesMatch (desc : MultiDagAneDesc) (xs : desc.Inputs) :
    EnvShapesMatch (dagInputShapeEnv desc.inputs.toList) (initMultiDagEnv desc xs) := by
  have hAux : ∀ {n : Nat} (f : Fin n → DagAneInput) (g : (i : Fin n) → Tensor UInt16 (f i).dims)
      (v : ValueId) (d : TensorDims),
      lookupShape (dagInputShapeEnv (List.ofFn f)) v = some d →
      ∃ t : Tensor UInt16 d,
        lookupDagVal (List.ofFn fun i : Fin n => ((f i).id, (⟨(f i).dims, g i⟩ : DagVal))) v = some ⟨d, t⟩ := by
    intro n; induction n with
    | zero => intro _ _ _ _ hl; rw [List.ofFn_zero] at hl; cases hl
    | succ _ ih =>
      intro f g v d hl
      rw [List.ofFn_succ, dagInputShapeEnv, lookupShape] at hl; rw [List.ofFn_succ, lookupDagVal]
      cases hEq : ((f 0).id == v) with
      | true => rw [hEq] at hl; cases hl; exact ⟨g 0, rfl⟩
      | false => rw [hEq] at hl; exact ih (fun i => f i.succ) (fun i => g i.succ) v d hl
  intro v d hl
  rw [array_toList_eq_ofFn] at hl
  exact hAux (fun i => desc.inputs[i.val]'i.isLt) (fun i => dagInputTensor desc.inputs xs i) v d hl

theorem all_inputSurf_size_eq
    {info : HwxInfo} {inputs : Array DagAneInput}
    {xs : (i : Fin inputs.size) → Tensor UInt16 inputs[i].dims}
    (hInSz : (info.surfaces.filter (·.direction == .input)).size = inputs.size)
    (hSpans : ∀ s inp, (s, inp) ∈ (info.surfaces.filter (·.direction == .input)).toList.zip inputs.toList →
      s.span.toNat = surfSpan inp.dims) :
    ((info.surfaces.filter (·.direction == .input)).zip
      (Array.ofFn fun i : Fin inputs.size => surfaceOf inputs[i].dims (xs i))).all
      (fun p => p.2.size == p.1.span.toNat / 2) = true := by
  rw [Array.all_eq_true]; intro idx hidx
  have hidxIn : idx < (info.surfaces.filter (·.direction == .input)).size := by
    rw [Array.size_zip, Array.size_ofFn, hInSz, Nat.min_self] at hidx; exact hInSz.symm ▸ hidx
  have hidxI : idx < inputs.size := hInSz ▸ hidxIn
  have hlenZ : idx < ((info.surfaces.filter (·.direction == .input)).toList.zip inputs.toList).length := by
    rw [List.length_zip, Array.length_toList, Array.length_toList, hInSz, Nat.min_self]; exact hidxI
  have hMem : ((info.surfaces.filter (·.direction == .input))[idx]'hidxIn, inputs[idx]'hidxI) ∈
      (info.surfaces.filter (·.direction == .input)).toList.zip inputs.toList := by
    simpa only [List.getElem_zip, Array.getElem_toList] using List.getElem_mem hlenZ
  simp only [Array.getElem_zip, Array.getElem_ofFn, surfaceOf, Array.size_ofFn, hSpans _ _ hMem, Fin.getElem_fin, beq_self_eq_true]

theorem init_inputSurf_lookup
    {info : HwxInfo} {inputs : Array DagAneInput}
    {xs : (i : Fin inputs.size) → Tensor UInt16 inputs[i].dims}
    {outs0 : Array (ValidatedSurface × Machine.Surface UInt16)}
    {s : ValidatedSurface} {v : ValueId} {d : TensorDims}
    (hInSz : (info.surfaces.filter (·.direction == .input)).size = inputs.size)
    (hInNdList : ((info.surfaces.filter (·.direction == .input)).toList.map (·.sect.addr)).Nodup)
    (hIdNd : (inputs.toList.map (·.id)).Nodup)
    (hsMem : (s, { id := v, dims := d : DagAneInput }) ∈
      (info.surfaces.filter (·.direction == .input)).toList.zip inputs.toList) :
    ∃ i : Fin inputs.size,
      inputs[i].dims = d ∧
      inputs[i].id = v ∧
      lookupDagVal
        (List.ofFn fun j : Fin inputs.size => (inputs[j].id, (⟨inputs[j].dims, xs j⟩ : DagVal)))
        inputs[i].id = some ⟨inputs[i].dims, xs i⟩ ∧
      ProgState.readBuf
        { inputs := (info.surfaces.filter (·.direction == .input)).zip
            (Array.ofFn fun j : Fin inputs.size => surfaceOf inputs[j].dims (xs j))
          outputs := outs0, l2 := #[], scratch := #[] }
        (.inputSurf s.sect.addr s.span.toNat) = .ok (surfaceOf inputs[i].dims (xs i)) := by
  let f : Fin inputs.size → DagAneInput := fun j => inputs[j.val]'j.isLt
  rw [array_toList_eq_ofFn inputs] at hsMem
  obtain ⟨i, hd, hid, hSurfMem, hEnvMem⟩ :=
    mem_zip_ofFn_find (info.surfaces.filter (·.direction == .input)).toList f xs
      (by rw [Array.length_toList]; exact hInSz) hsMem
  have hEnvNd : ((List.ofFn fun j : Fin inputs.size => ((f j).id, (⟨(f j).dims, xs j⟩ : DagVal))).map Prod.fst).Nodup := by
    rw [array_toList_eq_ofFn inputs, List.map_ofFn] at hIdNd
    simpa only [List.map_ofFn, Function.comp_def] using hIdNd
  have hReadBuf : ProgState.readBuf
      { inputs := (info.surfaces.filter (·.direction == .input)).zip
          (Array.ofFn fun j : Fin inputs.size => surfaceOf (f j).dims (xs j))
        outputs := outs0, l2 := #[], scratch := #[] }
      (.inputSurf s.sect.addr s.span.toNat) = .ok (surfaceOf (f i).dims (xs i)) := by
    dsimp only [ProgState.readBuf]
    rw [← Array.find?_toList, Array.toList_zip, Array.toList_ofFn,
      find_zip_nodup (f := fun s : ValidatedSurface => s.sect.addr) hInNdList hSurfMem]
  exact ⟨i, hd, hid, lookupDagVal_of_mem_nodup hEnvNd hEnvMem, hReadBuf⟩

private theorem list_filter_of_all_true {α : Type} {p : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = true) → l.filter p = l
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filter_cons, h x (List.mem_cons_self ..), ↓reduceIte]
    exact congrArg (x :: ·) (list_filter_of_all_true fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem list_take_append_of_le {α : Type} :
    ∀ {n : Nat} {l1 l2 : List α}, n ≤ l1.length → (l1 ++ l2).take n = l1.take n
  | 0, _, _, _ => rfl
  | _ + 1, [], _, h => by simp at h
  | n + 1, x :: xs, l2, h => by
    simp only [List.cons_append, List.take_succ_cons]
    exact congrArg (x :: ·) (list_take_append_of_le (Nat.le_of_succ_le_succ h))

theorem dagInputTensor_runtime_eq
    {inputs : Array DagAneInput}
    (xs : (i : Fin (runtimeDagInputs inputs).size) → Tensor UInt16 (runtimeDagInputs inputs)[i].dims)
    (hOrd : runtimeBeforeStatic inputs.toList = true)
    (j : Fin (runtimeDagInputs inputs).size) :
    ∃ (hjLt : j.val < inputs.size),
      inputs[j.val]'hjLt = (runtimeDagInputs inputs)[j] ∧
      (⟨(inputs[j.val]'hjLt).dims, dagInputTensor inputs xs ⟨j.val, hjLt⟩⟩ : DagVal) =
        ⟨(runtimeDagInputs inputs)[j].dims, xs j⟩ := by
  have hSplit := runtimeBeforeStatic_split hOrd
  have hRtList : (runtimeDagInputs inputs).toList = inputs.toList.filter (!·.isStatic) := by
    simp only [runtimeDagInputs, Array.toList_filter]
  have hRtLen : (runtimeDagInputs inputs).size = (inputs.toList.filter (!·.isStatic)).length := by
    rw [← Array.length_toList, hRtList]
  have hjIn : j.val < inputs.size := by
    have hLenEq : inputs.toList.length = (inputs.toList.filter (!·.isStatic)).length +
        (inputs.toList.filter (·.isStatic)).length := by
      rw [← List.length_append, ← hSplit]
    rw [Array.length_toList] at hLenEq; omega
  have hElemEq : inputs[j.val]'hjIn = (runtimeDagInputs inputs)[j] := by
    have h1 : inputs[j.val]'hjIn = inputs.toList[j.val]'hjIn := rfl
    have h2 : (runtimeDagInputs inputs)[j] = (inputs.toList.filter (!·.isStatic))[j.val]'(hRtLen ▸ j.isLt) := by
      have : (runtimeDagInputs inputs)[j] = (runtimeDagInputs inputs).toList[j.val]'j.isLt := rfl
      rw [this]; simp only [hRtList]
    rw [h1, h2]
    have h3 : inputs.toList[j.val]'hjIn =
        (inputs.toList.filter (!·.isStatic) ++ inputs.toList.filter (·.isStatic))[j.val]'(hSplit ▸ hjIn) := by
      simp only [← hSplit]
    rw [h3, List.getElem_append_left (hRtLen ▸ j.isLt)]
  have hNotSt : (inputs[j.val]'hjIn).staticData? = none := by
    have hMem : (inputs[j.val]'hjIn) ∈ inputs.toList.filter (!·.isStatic) := by
      rw [hElemEq, ← hRtList]; exact Array.getElem_mem_toList j.isLt
    have hF := (List.mem_filter.mp hMem).2
    simp only [DagAneInput.isStatic, Bool.not_eq_true'] at hF
    cases hsd : (inputs[j.val]'hjIn).staticData? with
    | none => rfl
    | some _ => rw [hsd] at hF; cases hF
  have hTakeLen : ((inputs.toList.take j.val).filter (!·.isStatic)).length = j.val := by
    have hLe : j.val ≤ (inputs.toList.filter (!·.isStatic)).length := Nat.le_of_lt (hRtLen ▸ j.isLt)
    have hTake : inputs.toList.take j.val = (inputs.toList.filter (!·.isStatic)).take j.val :=
      (congrArg (List.take j.val) hSplit).trans (list_take_append_of_le hLe)
    rw [hTake, list_filter_of_all_true]
    · rw [List.length_take, Nat.min_eq_left hLe]
    · intro x hx
      exact (List.mem_filter.mp (List.mem_of_mem_take hx)).2
  refine ⟨hjIn, hElemEq, ?_⟩
  unfold dagInputTensor
  split
  · rename_i ws hWs
    have hWs' : (inputs[j.val]'hjIn).staticData? = some ws := hWs
    rw [hNotSt] at hWs'; cases hWs'
  · rename_i hNone
    dsimp only
    have hCast : ∀ {a b : DagAneInput} (h : a = b) (x : Tensor UInt16 a.dims),
        (⟨b.dims, h ▸ x⟩ : DagVal) = ⟨a.dims, x⟩ := fun h _ => by subst h; rfl
    change (⟨(inputs[j.val]'hjIn).dims, _⟩ : DagVal) = _
    rw [hCast _ _]
    have hFinEq : (⟨((inputs.toList.take j.val).filter (!·.isStatic)).length,
        (by rw [hTakeLen]; exact j.isLt)⟩ : Fin (runtimeDagInputs inputs).size) = j := Fin.ext hTakeLen
    exact congrArg (fun k : Fin (runtimeDagInputs inputs).size => (⟨(runtimeDagInputs inputs)[k].dims, xs k⟩ : DagVal)) hFinEq

theorem dagInputTensor_at_runtime
    {inps : Array DagAneInput}
    (hRbs : runtimeBeforeStatic inps.toList = true)
    (xs : (i : Fin (runtimeDagInputs inps).size) → Tensor UInt16 ((runtimeDagInputs inps)[i]'i.isLt).dims)
    (gi : Fin (runtimeDagInputs inps).size) :
    ∃ (hgiIn : gi.val < inps.size) (hEq : (runtimeDagInputs inps)[gi]'gi.isLt = inps[gi.val]'hgiIn),
      dagInputTensor inps xs ⟨gi.val, hgiIn⟩ = congrArg DagAneInput.dims hEq ▸ xs gi := by
  obtain ⟨hgiIn, hEq, hSig⟩ := dagInputTensor_runtime_eq xs hRbs gi
  have hAux : ∀ {a b : DagAneInput} (h : a = b) (t1 : Tensor UInt16 a.dims) (t2 : Tensor UInt16 b.dims),
      (⟨a.dims, t1⟩ : DagVal) = ⟨b.dims, t2⟩ → t1 = congrArg DagAneInput.dims h.symm ▸ t2 :=
    fun h _ _ hS => by subst h; cases hS; rfl
  exact ⟨hgiIn, hEq.symm, hAux hEq _ _ hSig⟩

private theorem dagInputTensor_static_eq
    {inputs : Array DagAneInput}
    (xs : (i : Fin (runtimeDagInputs inputs).size) → Tensor UInt16 (runtimeDagInputs inputs)[i].dims)
    (i : Fin inputs.size) {ws : Array UInt16}
    (hSt : inputs[i].staticData? = some ws) :
    dagInputTensor inputs xs i = wordsToTensor inputs[i].dims ws := by
  unfold dagInputTensor
  split
  · rename_i ws' hWs'; rw [hSt] at hWs'; cases hWs'; rfl
  · rename_i hNone; rw [hSt] at hNone; cases hNone

private theorem lookupDagVal_ofFn_static
    {inputs : Array DagAneInput}
    (xs : (i : Fin (runtimeDagInputs inputs).size) → Tensor UInt16 (runtimeDagInputs inputs)[i].dims)
    (hIdNd : (inputs.toList.map (·.id)).Nodup)
    {i : Nat} (hiArr : i < inputs.size) {inp : DagAneInput} {ws : Array UInt16}
    (hEqI : inputs[i]'hiArr = inp) (hWs : inp.staticData? = some ws) :
    lookupDagVal
      (List.ofFn fun k : Fin inputs.size => (inputs[k].id, (⟨inputs[k].dims, dagInputTensor inputs xs k⟩ : DagVal)))
      inp.id = some ⟨inp.dims, wordsToTensor inp.dims ws⟩ := by
  have hEnvNd : ((List.ofFn fun k : Fin inputs.size =>
      (inputs[k].id, (⟨inputs[k].dims, dagInputTensor inputs xs k⟩ : DagVal))).map Prod.fst).Nodup := by
    rw [array_toList_eq_ofFn inputs, List.map_ofFn] at hIdNd
    simpa only [List.map_ofFn, Function.comp_def, Fin.getElem_fin] using hIdNd
  let idx : Fin inputs.size := ⟨i, hiArr⟩
  have hEqIdx : inputs[idx] = inp := hEqI
  have hStI : inputs[idx].staticData? = some ws := hEqIdx ▸ hWs
  have hDT := dagInputTensor_static_eq xs idx hStI
  have hMemEnv : (inputs[idx].id, (⟨inputs[idx].dims, dagInputTensor inputs xs idx⟩ : DagVal)) ∈
      List.ofFn fun k : Fin inputs.size => (inputs[k].id, (⟨inputs[k].dims, dagInputTensor inputs xs k⟩ : DagVal)) :=
    List.mem_ofFn.mpr ⟨idx, rfl⟩
  rw [hDT] at hMemEnv
  have hPairEq : (inputs[idx].id, (⟨inputs[idx].dims, wordsToTensor inputs[idx].dims ws⟩ : DagVal)) =
      (inp.id, (⟨inp.dims, wordsToTensor inp.dims ws⟩ : DagVal)) := by
    rw [hEqIdx]
  rw [hPairEq] at hMemEnv
  exact lookupDagVal_of_mem_nodup hEnvNd hMemEnv

private theorem lookupDagVal_ofFn_runtime
    {inputs : Array DagAneInput}
    (xs : (i : Fin (runtimeDagInputs inputs).size) → Tensor UInt16 (runtimeDagInputs inputs)[i].dims)
    (hIdNd : (inputs.toList.map (·.id)).Nodup)
    (hOrd : runtimeBeforeStatic inputs.toList = true)
    (j : Fin (runtimeDagInputs inputs).size) :
    lookupDagVal
      (List.ofFn fun k : Fin inputs.size => (inputs[k].id, (⟨inputs[k].dims, dagInputTensor inputs xs k⟩ : DagVal)))
      (runtimeDagInputs inputs)[j].id = some ⟨(runtimeDagInputs inputs)[j].dims, xs j⟩ := by
  have hEnvNd : ((List.ofFn fun k : Fin inputs.size =>
      (inputs[k].id, (⟨inputs[k].dims, dagInputTensor inputs xs k⟩ : DagVal))).map Prod.fst).Nodup := by
    rw [array_toList_eq_ofFn inputs, List.map_ofFn] at hIdNd
    simpa only [List.map_ofFn, Function.comp_def, Fin.getElem_fin] using hIdNd
  obtain ⟨hjLt, hInEq, hSigEq⟩ := dagInputTensor_runtime_eq xs hOrd j
  let idx : Fin inputs.size := ⟨j.val, hjLt⟩
  have hMemEnv : (inputs[idx].id, (⟨inputs[idx].dims, dagInputTensor inputs xs idx⟩ : DagVal)) ∈
      List.ofFn fun k : Fin inputs.size => (inputs[k].id, (⟨inputs[k].dims, dagInputTensor inputs xs k⟩ : DagVal)) :=
    List.mem_ofFn.mpr ⟨idx, rfl⟩
  have hPairEq : (inputs[idx].id, (⟨inputs[idx].dims, dagInputTensor inputs xs idx⟩ : DagVal)) =
      ((runtimeDagInputs inputs)[j].id, (⟨(runtimeDagInputs inputs)[j].dims, xs j⟩ : DagVal)) := by
    have hId : inputs[idx].id = (runtimeDagInputs inputs)[j].id := congrArg DagAneInput.id hInEq
    exact Prod.ext hId hSigEq
  rw [hPairEq] at hMemEnv
  exact lookupDagVal_of_mem_nodup hEnvNd hMemEnv

private theorem array_eq_push_getElem_lt {α : Type} {s a : Array α} {x : α}
    (hEq : s = a.push x) {k : Nat} (hk : k < a.size) (hks : k < s.size) :
    s[k]'hks = a[k]'hk := by
  subst hEq; exact Array.getElem_push_lt hk

private theorem array_eq_push_getElem_end {α : Type} {s a : Array α} {x : α}
    (hEq : s = a.push x) {k : Nat} (hk : k = a.size) (hks : k < s.size) :
    s[k]'hks = x := by
  subst hEq; subst hk; exact Array.getElem_push_eq (xs := a)

private theorem packStaticConstSurface_size (l : List DagAneInput) :
    (packStaticConstSurface l).size =
      surfSpan (packedConstSurfDims (layoutStaticSlots l).2) / 2 := by
  unfold packStaticConstSurface decodeBytesToSurface encodeStaticConstSurfaceBytes
  simp only [ByteArray.size, Array.size_ofFn]

private theorem array_getElem_of_toList_getElem? {α : Type} {a : Array α} {k : Nat} {x : α}
    (hk : k < a.size) (h : a.toList[k]? = some x) : a[k]'hk = x := by
  have hLt : k < a.toList.length := by rw [Array.length_toList]; exact hk
  rw [List.getElem?_eq_getElem hLt, Option.some.injEq] at h
  exact h

private theorem readBuf_inputSurf_of_mem {inSurfs : Array ValidatedSurface}
    {surfs : Array (Surface UInt16)} {outs : Array (ValidatedSurface × Surface UInt16)}
    {s : ValidatedSurface} {v : Surface UInt16}
    (hNd : (inSurfs.toList.map (·.sect.addr)).Nodup)
    (hMem : (s, v) ∈ inSurfs.toList.zip surfs.toList) :
    ProgState.readBuf { inputs := inSurfs.zip surfs, outputs := outs, l2 := #[], scratch := #[] }
      (.inputSurf s.sect.addr s.span.toNat) = .ok v := by
  dsimp only [ProgState.readBuf]
  rw [← Array.find?_toList, Array.toList_zip,
    find_zip_nodup (f := fun s : ValidatedSurface => s.sect.addr) hNd hMem]

private theorem liveStateMatch_staticSlots
    {inputs : Array DagAneInput} {constSurf : ValidatedSurface}
    {stLoc : LiveLocMap} {st0 : ProgState}
    (xs : (i : Fin (runtimeDagInputs inputs).size) → Tensor UInt16 (runtimeDagInputs inputs)[i].dims)
    (hIdNd : (inputs.toList.map (·.id)).Nodup)
    (hInPos : ∀ inp ∈ inputs.toList, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w)
    (hConstSpan : constSurf.span.toNat =
      surfSpan (packedConstSurfDims (layoutStaticSlots (inputs.toList.filter (·.isStatic))).2))
    (hStLoc : initStaticDagLoc constSurf
      (layoutStaticSlots (inputs.toList.filter (·.isStatic))).1
      (inputs.toList.filter (·.isStatic)) = .ok stLoc)
    (hReadConst : ProgState.readBuf st0 (.inputSurf constSurf.sect.addr constSurf.span.toNat) =
      .ok (packStaticConstSurface (staticDagInputs inputs).toList)) :
    ∀ v reg d normed, (v, reg, d, normed) ∈ stLoc →
      RegionValid reg d ∧ ∃ t : Tensor UInt16 d,
        lookupDagVal
          (List.ofFn fun i : Fin inputs.size => (inputs[i].id, (⟨inputs[i].dims, dagInputTensor inputs xs i⟩ : DagVal)))
          v = some ⟨d, t⟩ ∧
        RegionMatches st0 reg d t ∧
        (normed = true → TensorNormed d t) := by
  have hStList : (staticDagInputs inputs).toList = inputs.toList.filter (·.isStatic) := by
    simp only [staticDagInputs, Array.toList_filter]
  have hLocSt := initStaticDagLoc_props hStLoc
  intro v reg d normed hmSt
  obtain ⟨inp, ws, inp', off, hInpSt, hid, hd, hWs, hFind, hOff64, hBound, rfl, rfl⟩ :=
    hLocSt v reg d normed hmSt
  have hInpMem : inp ∈ inputs.toList := (List.mem_filter.mp hInpSt).1
  obtain ⟨i, hiLt, hInpEq⟩ := List.mem_iff_getElem.mp hInpMem
  have hPosI := hInPos inp hInpMem
  have hStNd : ((inputs.toList.filter (·.isStatic)).map (·.id)).Nodup :=
    hIdNd.sublist (List.filter_sublist.map _)
  have hSlotsNd : (((layoutStaticSlots (inputs.toList.filter (·.isStatic))).1.map Prod.fst).map (·.id)).Nodup := by
    unfold layoutStaticSlots
    rw [layoutStaticSlotsAux_map_fst]
    exact nodup_map_id_sortStaticByAlign hStNd
  have hFindSome := List.find?_some hFind
  dsimp only at hFindSome
  have hSlotFindMem : (inp', off) ∈ (layoutStaticSlots (inputs.toList.filter (·.isStatic))).1 ∧
      (inp'.id == inp.id) = true := ⟨List.mem_of_find?_eq_some hFind, hFindSome⟩
  have hInp'Eq : inp' = inp := by
    have hMemSort : inp ∈ sortStaticByAlign (inputs.toList.filter (·.isStatic)) :=
      mem_sortStaticByAlign.mpr hInpSt
    have hMemFst : inp ∈ (layoutStaticSlots (inputs.toList.filter (·.isStatic))).1.map Prod.fst := by
      unfold layoutStaticSlots; rw [layoutStaticSlotsAux_map_fst]; exact hMemSort
    have hMemFst' : inp' ∈ (layoutStaticSlots (inputs.toList.filter (·.isStatic))).1.map Prod.fst :=
      List.mem_map.mpr ⟨(inp', off), hSlotFindMem.1, rfl⟩
    have hIdEq : inp'.id = inp.id := beq_iff_eq.mp hSlotFindMem.2
    have hUniq : ∀ {l : List DagAneInput} {a b : DagAneInput},
        (l.map (·.id)).Nodup → a ∈ l → b ∈ l → a.id = b.id → a = b := by
      intro l; induction l with
      | nil => intro _ _ _ ha; cases ha
      | cons x xs ih =>
        intro a b hnd ha hb heq
        rcases List.nodup_cons.mp hnd with ⟨hxNot, hxsNd⟩
        rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exact absurd (List.mem_map.mpr ⟨b, hb', heq.symm⟩) hxNot
        · exact absurd (List.mem_map.mpr ⟨a, ha', heq⟩) hxNot
        · exact ih hxsNd ha' hb' heq
    exact hUniq hSlotsNd hMemFst' hMemFst hIdEq
  have hSlotMem : (inp, off) ∈ (layoutStaticSlots (staticDagInputs inputs).toList).1 := by
    rw [hStList, ← hInp'Eq]; exact hSlotFindMem.1
  have hiArr : i < inputs.size := by rwa [← Array.length_toList]
  have hValLu := lookupDagVal_ofFn_static xs hIdNd hiArr hInpEq hWs
  subst hid; subst hd
  refine ⟨regionValid_canonChw hPosI hOff64, wordsToTensor inp.dims ws, hValLu,
    ⟨packStaticConstSurface (staticDagInputs inputs).toList, hReadConst, fun ch r col => ?_⟩,
    fun hc => tensorNormed_wordsToTensor hc⟩
  have hBound' : off + surfSpan inp.dims ≤
      surfSpan (packedConstSurfDims (layoutStaticSlots (staticDagInputs inputs).toList).2) := by
    rw [hStList, ← hConstSpan]; exact hBound
  exact packStaticConstSurface_getD_slot hSlotMem hWs hOff64 hBound' ch r col

private theorem init_dag_progState_withStatic
    {info : HwxInfo} {out0 constSurf : ValidatedSurface} {inputs : Array DagAneInput}
    {inputsNormed : Bool} {rtLoc stLoc : LiveLocMap}
    (xs : (i : Fin (runtimeDagInputs inputs).size) → Tensor UInt16 (runtimeDagInputs inputs)[i].dims)
    (hInSz : (info.surfaces.filter (·.direction == .input)).size = physicalInputCount inputs)
    (hOutEq : info.surfaces.filter (·.direction == .output) = #[out0])
    (hInNdList : ((info.surfaces.filter (·.direction == .input)).toList.map (·.sect.addr)).Nodup)
    (hIdNd : (inputs.toList.map (·.id)).Nodup)
    (hInPos : ∀ inp ∈ inputs.toList, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w)
    (hOrd : runtimeBeforeStatic inputs.toList = true)
    (_hStArrE : (staticDagInputs inputs).isEmpty = false)
    (hInsLen : (info.surfaces.filter (·.direction == .input)).toList.length =
      (inputs.toList.filter (!·.isStatic)).length + 1)
    (hConstSurf : (info.surfaces.filter (·.direction == .input)).toList[(inputs.toList.filter (!·.isStatic)).length]? =
      some constSurf)
    (hConstSpan : constSurf.span.toNat =
      surfSpan (packedConstSurfDims (layoutStaticSlots (inputs.toList.filter (·.isStatic))).2))
    (hRtLoc : initRuntimeDagLoc inputsNormed
      ((info.surfaces.filter (·.direction == .input)).toList.take (inputs.toList.filter (!·.isStatic)).length)
      (inputs.toList.filter (!·.isStatic)) = .ok rtLoc)
    (hStLoc : initStaticDagLoc constSurf
      (layoutStaticSlots (inputs.toList.filter (·.isStatic))).1
      (inputs.toList.filter (·.isStatic)) = .ok stLoc)
    (hNorm : inputsNormed = true →
      ∀ (i : Fin (runtimeDagInputs inputs).size), TensorNormed (runtimeDagInputs inputs)[i].dims (xs i)) :
    let rtSurfs := Array.ofFn fun i : Fin (runtimeDagInputs inputs).size =>
      surfaceOf (runtimeDagInputs inputs)[i].dims (xs i)
    let surfs := rtSurfs.push (packStaticConstSurface (staticDagInputs inputs).toList)
    let st0 : ProgState := {
      inputs := (info.surfaces.filter (·.direction == .input)).zip surfs
      outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
      l2 := #[], scratch := #[]
    }
    surfs.size = (info.surfaces.filter (·.direction == .input)).size ∧
    ((info.surfaces.filter (·.direction == .input)).zip surfs).all
      (fun p => p.2.size == p.1.span.toNat / 2) = true ∧
    LiveStateMatch out0
      (List.ofFn fun i : Fin inputs.size => (inputs[i].id, (⟨inputs[i].dims, dagInputTensor inputs xs i⟩ : DagVal)))
      (rtLoc ++ stLoc) st0 := by
  intro rtSurfs surfs st0
  have hRtList : (runtimeDagInputs inputs).toList = inputs.toList.filter (!·.isStatic) := by
    simp only [runtimeDagInputs, Array.toList_filter]
  have hStList : (staticDagInputs inputs).toList = inputs.toList.filter (·.isStatic) := by
    simp only [staticDagInputs, Array.toList_filter]
  have hRtSz : (runtimeDagInputs inputs).size = (inputs.toList.filter (!·.isStatic)).length := by
    rw [← Array.length_toList, hRtList]
  have hInSurfsSz : (info.surfaces.filter (·.direction == .input)).size = (runtimeDagInputs inputs).size + 1 := by
    simpa only [Array.length_toList, hRtSz] using hInsLen
  have hSurfsSz : surfs.size = (info.surfaces.filter (·.direction == .input)).size := by
    rw [hInSurfsSz]; dsimp only [surfs, rtSurfs]
    simp only [Array.size_push, Array.size_ofFn]
  have hOutMatch : ∃ y, st0.outputs = #[(out0, y)] :=
    ⟨Array.replicate (out0.span.toNat / 2) none, by simp only [st0, hOutEq, Array.map_singleton]⟩
  rcases initRuntimeDagLoc_props hRtLoc with ⟨hLenRt, hSpansRt, hLocRt⟩
  have hSurfsEq : surfs = rtSurfs.push (packStaticConstSurface (staticDagInputs inputs).toList) := rfl
  let inSurfs := info.surfaces.filter (·.direction == .input)
  have hSurfsSz' : surfs.size = inSurfs.size := hSurfsSz
  have hTakeLen : (inSurfs.toList.take (inputs.toList.filter (!·.isStatic)).length).length =
      (runtimeDagInputs inputs).size := by
    have hL : inSurfs.toList.length = (runtimeDagInputs inputs).size + 1 := hInSurfsSz
    rw [List.length_take, hL, ← hRtSz]; omega
  have hConstAt : inSurfs[(runtimeDagInputs inputs).size]'(by omega) = constSurf :=
    array_getElem_of_toList_getElem? (by omega) (by simpa only [← hRtSz] using hConstSurf)
  have hRtSurfsSz : rtSurfs.size = (runtimeDagInputs inputs).size := Array.size_ofFn
  have hPushEnd : surfs[(runtimeDagInputs inputs).size]'(by rw [hSurfsSz', hInSurfsSz]; omega) =
      packStaticConstSurface (staticDagInputs inputs).toList :=
    array_eq_push_getElem_end hSurfsEq hRtSurfsSz.symm _
  have hAllSize : (inSurfs.zip surfs).all (fun p => p.2.size == p.1.span.toNat / 2) = true := by
    rw [Array.all_eq_true]; intro idx hidx
    have hIdxLt : idx < (runtimeDagInputs inputs).size + 1 := by
      rw [Array.size_zip, hSurfsSz', Nat.min_self, hInSurfsSz] at hidx; exact hidx
    simp only [Array.getElem_zip, beq_iff_eq]
    by_cases hLt : idx < (runtimeDagInputs inputs).size
    · have hSurfIdx : surfs[idx]'(by rw [hSurfsSz', hInSurfsSz]; omega) =
          surfaceOf (runtimeDagInputs inputs)[idx].dims (xs ⟨idx, hLt⟩) := by
        rw [array_eq_push_getElem_lt hSurfsEq (by rw [hRtSurfsSz]; exact hLt) _]
        exact Array.getElem_ofFn _
      rw [hSurfIdx, surfaceOf, Array.size_ofFn]
      have hZipLt : idx < ((inSurfs.toList.take (inputs.toList.filter (!·.isStatic)).length).zip
          (inputs.toList.filter (!·.isStatic))).length := by
        rw [List.length_zip, hTakeLen, ← hRtSz, Nat.min_self]; exact hLt
      have hMemPair : (inSurfs[idx]'(by omega), (runtimeDagInputs inputs)[idx]'hLt) ∈
          (inSurfs.toList.take (inputs.toList.filter (!·.isStatic)).length).zip
            (inputs.toList.filter (!·.isStatic)) := by
        have hG := List.getElem_mem hZipLt
        simp only [List.getElem_zip, List.getElem_take, Array.getElem_toList] at hG
        simpa only [← hRtList, Array.getElem_toList] using hG
      rw [(hSpansRt _ _ hMemPair).1]
    · have hEq : idx = (runtimeDagInputs inputs).size := by omega
      subst hEq
      rw [hPushEnd, hConstAt, packStaticConstSurface_size, hStList, hConstSpan]
  refine ⟨hSurfsSz, hAllSize, hOutMatch, ?_⟩
  intro v reg d normed hm
  rcases List.mem_append.mp hm with hmRt | hmSt
  · obtain ⟨s, hsMem, rfl, rfl⟩ := hLocRt v reg d normed hmRt
    have hsMem' : (s, { id := v, dims := d }) ∈
        (inSurfs.toList.take (inputs.toList.filter (!·.isStatic)).length).zip
          (List.ofFn fun k : Fin (runtimeDagInputs inputs).size => (runtimeDagInputs inputs)[k]) := by
      have hEqZ : (inSurfs.toList.take (inputs.toList.filter (!·.isStatic)).length).zip
          (inputs.toList.filter (!·.isStatic)) =
        (inSurfs.toList.take (inputs.toList.filter (!·.isStatic)).length).zip
          (List.ofFn fun k : Fin (runtimeDagInputs inputs).size => (runtimeDagInputs inputs)[k]) :=
        congrArg _ (hRtList.symm.trans (array_toList_eq_ofFn (runtimeDagInputs inputs)))
      exact hEqZ ▸ hsMem
    obtain ⟨j, hd, hid, hSurfMem, _⟩ :=
      mem_zip_ofFn_find (inSurfs.toList.take (inputs.toList.filter (!·.isStatic)).length)
        (fun k : Fin (runtimeDagInputs inputs).size => (runtimeDagInputs inputs)[k]) xs
        hTakeLen hsMem'
    obtain ⟨hjLt, hInEq, _⟩ := dagInputTensor_runtime_eq xs hOrd j
    have hPosJ : 0 < (runtimeDagInputs inputs)[j].dims.c ∧
        0 < (runtimeDagInputs inputs)[j].dims.h ∧
        0 < (runtimeDagInputs inputs)[j].dims.w :=
      hInPos _ (hInEq ▸ Array.getElem_mem_toList hjLt)
    have hValLu := lookupDagVal_ofFn_runtime xs hIdNd hOrd j
    have hPairMem : (s, surfaceOf (runtimeDagInputs inputs)[j].dims (xs j)) ∈
        inSurfs.toList.zip surfs.toList := by
      have hSub : ∀ p ∈ (inSurfs.toList.take (inputs.toList.filter (!·.isStatic)).length).zip rtSurfs.toList,
          p ∈ inSurfs.toList.zip surfs.toList := by
        intro p hp
        obtain ⟨k, hkLt, hpEq⟩ := List.mem_iff_getElem.mp hp
        rw [List.length_zip] at hkLt
        have hkRt : k < (runtimeDagInputs inputs).size := by
          have h2 : k < rtSurfs.toList.length := (Nat.lt_min.mp hkLt).2
          rwa [Array.length_toList, hRtSurfsSz] at h2
        have hkZip : k < (inSurfs.toList.zip surfs.toList).length := by
          rw [List.length_zip, Array.length_toList, Array.length_toList, hSurfsSz, Nat.min_self, hInSurfsSz]; omega
        rw [← hpEq]
        have hG := List.getElem_mem hkZip
        simp only [List.getElem_zip, List.getElem_take, Array.getElem_toList] at hG ⊢
        have hPush : surfs[k]'(by rw [hSurfsSz, hInSurfsSz]; omega) = rtSurfs[k]'(by rw [hRtSurfsSz]; exact hkRt) :=
          array_eq_push_getElem_lt hSurfsEq (by rw [hRtSurfsSz]; exact hkRt) _
        rw [hPush] at hG; exact hG
      exact hSub _ (by simpa only [rtSurfs, Array.toList_ofFn] using hSurfMem)
    have hReadBuf := readBuf_inputSurf_of_mem (outs := st0.outputs) hInNdList hPairMem
    rw [← hd, ← hid]
    refine ⟨⟨hPosJ.1, hPosJ.2.1, hPosJ.2.2, inputSurfRegion_stridesOk s _⟩,
      xs j, hValLu,
      ⟨surfaceOf _ (xs j), hReadBuf, fun ch r col => surfaceOf_getD_inputPort _ (xs j) ch r col⟩,
      fun hc => hNorm hc j⟩
  · have hConstPairMem : (constSurf, packStaticConstSurface (staticDagInputs inputs).toList) ∈
        inSurfs.toList.zip surfs.toList := by
      have hIdxZ : (runtimeDagInputs inputs).size < (inSurfs.toList.zip surfs.toList).length := by
        rw [List.length_zip, Array.length_toList, Array.length_toList, hSurfsSz, Nat.min_self, hInSurfsSz]; omega
      have hG := List.getElem_mem hIdxZ
      simp only [List.getElem_zip, Array.getElem_toList, hConstAt, hPushEnd] at hG
      exact hG
    exact liveStateMatch_staticSlots xs hIdNd hInPos hConstSpan hStLoc
      (readBuf_inputSurf_of_mem (outs := st0.outputs) hInNdList hConstPairMem) v reg d normed hmSt

private theorem init_dag_progState_packed
    {info : HwxInfo} {out0 packedSurf : ValidatedSurface} {inputs : Array DagAneInput}
    {nodes : List DagAneNode} {inputsNormed : Bool} {loc0 : LiveLocMap}
    (xs : (i : Fin (runtimeDagInputs inputs).size) → Tensor UInt16 (runtimeDagInputs inputs)[i].dims)
    (hInSz : (info.surfaces.filter (·.direction == .input)).size = physicalInputCount inputs)
    (hOutEq : info.surfaces.filter (·.direction == .output) = #[out0])
    (hInNdList : ((info.surfaces.filter (·.direction == .input)).toList.map (·.sect.addr)).Nodup)
    (hIdNd : (inputs.toList.map (·.id)).Nodup)
    (hInPos : ∀ inp ∈ inputs.toList, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w)
    (hOrd : runtimeBeforeStatic inputs.toList = true)
    (hPlanPacked : (packRuntimeInputPlan inputs.toList nodes).isPacked = true)
    (hPackedSurf : (info.surfaces.filter (·.direction == .input)).toList[(packRuntimeInputPlan inputs.toList nodes).dedicatedRtIdxs.length]? =
      some packedSurf)
    (hPackedSpan : packedSurf.span.toNat = surfSpan (packRuntimeInputPlan inputs.toList nodes).packedSurfDims)
    (hDedLoc : ∃ dedLoc packLoc,
      initDedicatedRuntimeDagLoc inputsNormed (inputs.toList.filter (!·.isStatic)).toArray
        ((info.surfaces.filter (·.direction == .input)).toList.take (packRuntimeInputPlan inputs.toList nodes).dedicatedRtIdxs.length)
        (packRuntimeInputPlan inputs.toList nodes).dedicatedRtIdxs = .ok dedLoc ∧
      initPackedRuntimeDagLoc inputsNormed packedSurf (packRuntimeInputPlan inputs.toList nodes).packedSlots = .ok packLoc ∧
      (((staticDagInputs inputs).isEmpty = true ∧ loc0 = dedLoc ++ packLoc) ∨
       ((staticDagInputs inputs).isEmpty = false ∧
        ∃ constSurf stLoc,
          (info.surfaces.filter (·.direction == .input)).toList[(packRuntimeInputPlan inputs.toList nodes).dedicatedRtIdxs.length + 1]? =
            some constSurf ∧
          constSurf.span.toNat =
            surfSpan (packedConstSurfDims (layoutStaticSlots (inputs.toList.filter (·.isStatic))).2) ∧
          initStaticDagLoc constSurf (layoutStaticSlots (inputs.toList.filter (·.isStatic))).1
            (inputs.toList.filter (·.isStatic)) = .ok stLoc ∧
          loc0 = dedLoc ++ packLoc ++ stLoc)))
    (hNorm : inputsNormed = true →
      ∀ (i : Fin (runtimeDagInputs inputs).size), TensorNormed (runtimeDagInputs inputs)[i].dims (xs i)) :
    let rtSurfs := Array.ofFn fun i : Fin (runtimeDagInputs inputs).size =>
      surfaceOf (runtimeDagInputs inputs)[i].dims (xs i)
    let surfs := packPhysicalInputSurfaces (packRuntimeInputPlan inputs.toList nodes) (staticDagInputs inputs).toList rtSurfs
    let st0 : ProgState := {
      inputs := (info.surfaces.filter (·.direction == .input)).zip surfs
      outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
      l2 := #[], scratch := #[]
    }
    surfs.size = (info.surfaces.filter (·.direction == .input)).size ∧
    ((info.surfaces.filter (·.direction == .input)).zip surfs).all
      (fun p => p.2.size == p.1.span.toNat / 2) = true ∧
    LiveStateMatch out0
      (List.ofFn fun i : Fin inputs.size => (inputs[i].id, (⟨inputs[i].dims, dagInputTensor inputs xs i⟩ : DagVal)))
      loc0 st0 := by
  intro rtSurfs surfs st0
  let plan := packRuntimeInputPlan inputs.toList nodes
  let inSurfs := info.surfaces.filter (·.direction == .input)
  have hRtList : (runtimeDagInputs inputs).toList = inputs.toList.filter (!·.isStatic) := by
    simp only [runtimeDagInputs, Array.toList_filter]
  have hStList : (staticDagInputs inputs).toList = inputs.toList.filter (·.isStatic) := by
    simp only [staticDagInputs, Array.toList_filter]
  have hRtArrEq : (inputs.toList.filter (!·.isStatic)).toArray = runtimeDagInputs inputs := by
    rw [← hRtList, Array.toArray_toList]
  have hPhysCnt := (packRuntimeInputPlan_physCount inputs nodes).2 hPlanPacked
  have hInSurfsSz : inSurfs.size = plan.dedicatedRtIdxs.length + 1 + (if (staticDagInputs inputs).isEmpty then 0 else 1) := by
    simpa only [inSurfs, plan] using hInSz.trans hPhysCnt
  let dedSurfsArr : Array (Machine.Surface UInt16) :=
    (plan.dedicatedRtIdxs.map fun idx => rtSurfs.getD idx #[]).toArray
  let packedSurfVal : Machine.Surface UInt16 := packRuntimeInputSurface plan rtSurfs
  have hDedArrSz : dedSurfsArr.size = plan.dedicatedRtIdxs.length := by
    simp [dedSurfsArr]
  have hPackValSz : packedSurfVal.size = surfSpan plan.packedSurfDims / 2 := by
    unfold packedSurfVal packRuntimeInputSurface
    rw [blitSurfaceSlots_size, zeroSurface, Array.size_replicate]
  have hStEmptyList : (staticDagInputs inputs).toList.isEmpty = (staticDagInputs inputs).isEmpty :=
    array_toList_isEmpty (staticDagInputs inputs)
  have hSurfsDef : surfs =
      if (staticDagInputs inputs).isEmpty then dedSurfsArr.push packedSurfVal
      else (dedSurfsArr.push packedSurfVal).push (packStaticConstSurface (staticDagInputs inputs).toList) := by
    dsimp only [surfs]
    unfold packPhysicalInputSurfaces
    simp only [hPlanPacked, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hStEmptyList]
    rfl
  have hSurfsSz : surfs.size = inSurfs.size := by
    rw [hSurfsDef, hInSurfsSz]
    cases (staticDagInputs inputs).isEmpty <;> simp [hDedArrSz]
  have hDedLtIn : plan.dedicatedRtIdxs.length < inSurfs.size := by
    rw [hInSurfsSz]; cases (staticDagInputs inputs).isEmpty <;> simp <;> omega
  have hTakeLen : (inSurfs.toList.take plan.dedicatedRtIdxs.length).length = plan.dedicatedRtIdxs.length := by
    rw [List.length_take, Array.length_toList]; omega
  have hArrGetEq : ∀ {α : Type} {a b : Array α} (h : a = b) {k : Nat} (ha : k < a.size) (hb : k < b.size),
      a[k]'ha = b[k]'hb := by intro _ _ _ h _ _ _; subst h; rfl
  have hOutMatch : ∃ y, st0.outputs = #[(out0, y)] :=
    ⟨Array.replicate (out0.span.toNat / 2) none, by simp only [st0, hOutEq, Array.map_singleton]⟩
  rcases hDedLoc with ⟨dedLoc, packLoc, hDedOk, hPackOk, hStBranch⟩
  rw [hRtArrEq] at hDedOk
  rcases initDedicatedRuntimeDagLoc_props hDedOk with ⟨hDedLen, hDedSpans, hDedMem⟩
  have hPackMem := initPackedRuntimeDagLoc_props hPackOk
  have hPackedAt : inSurfs[plan.dedicatedRtIdxs.length]'hDedLtIn = packedSurf :=
    array_getElem_of_toList_getElem? hDedLtIn hPackedSurf
  have hDedAt : ∀ (k : Nat) (hk : k < plan.dedicatedRtIdxs.length),
      surfs[k]'(by omega) = rtSurfs.getD plan.dedicatedRtIdxs[k] #[] := by
    intro k hk
    have h1 : (dedSurfsArr.push packedSurfVal)[k]'(by simp [hDedArrSz]; omega) =
        rtSurfs.getD plan.dedicatedRtIdxs[k] #[] := by
      rw [Array.getElem_push_lt (by rw [hDedArrSz]; exact hk)]
      simp only [dedSurfsArr, List.getElem_toArray, List.getElem_map]
    cases hStE : (staticDagInputs inputs).isEmpty with
    | true =>
      have hDef' : surfs = dedSurfsArr.push packedSurfVal := by
        rw [hSurfsDef, hStE]; rfl
      rw [hArrGetEq hDef' (by omega) (by simp [hDedArrSz]; omega)]
      exact h1
    | false =>
      have hDef' : surfs = (dedSurfsArr.push packedSurfVal).push (packStaticConstSurface (staticDagInputs inputs).toList) := by
        rw [hSurfsDef, hStE]; rfl
      rw [hArrGetEq hDef' (by omega) (by simp [hDedArrSz]; omega)]
      rw [Array.getElem_push_lt (by simp [hDedArrSz]; omega)]
      exact h1
  have hPackedSurfAt : surfs[plan.dedicatedRtIdxs.length]'(by omega) = packedSurfVal := by
    have h1 : (dedSurfsArr.push packedSurfVal)[plan.dedicatedRtIdxs.length]'(by simp [hDedArrSz]) =
        packedSurfVal := by
      simpa [hDedArrSz] using Array.getElem_push_eq (xs := dedSurfsArr) (x := packedSurfVal)
    cases hStE : (staticDagInputs inputs).isEmpty with
    | true =>
      have hDef' : surfs = dedSurfsArr.push packedSurfVal := by
        rw [hSurfsDef, hStE]; rfl
      rw [hArrGetEq hDef' (by omega) (by simp [hDedArrSz])]
      exact h1
    | false =>
      have hDef' : surfs = (dedSurfsArr.push packedSurfVal).push (packStaticConstSurface (staticDagInputs inputs).toList) := by
        rw [hSurfsDef, hStE]; rfl
      rw [hArrGetEq hDef' (by omega) (by simp [hDedArrSz]; omega)]
      rw [Array.getElem_push_lt (by simp [hDedArrSz])]
      exact h1
  have hAllSize : (inSurfs.zip surfs).all (fun p => p.2.size == p.1.span.toNat / 2) = true := by
    rw [Array.all_eq_true]; intro idx hidx
    have hIdxLt : idx < inSurfs.size := by rw [Array.size_zip, hSurfsSz, Nat.min_self] at hidx; exact hidx
    simp only [Array.getElem_zip, beq_iff_eq]
    by_cases hK : idx < plan.dedicatedRtIdxs.length
    · obtain ⟨hrt, hSpK⟩ := hDedSpans idx hK
      have hTakeAt : (inSurfs.toList.take plan.dedicatedRtIdxs.length)[idx]'(hDedLen.symm ▸ hK) = inSurfs[idx]'hIdxLt := by
        simp [List.getElem_take]
      rw [hTakeAt] at hSpK
      rw [hDedAt idx hK, Array.getD_eq_getD_getElem?]
      have hRtLt : plan.dedicatedRtIdxs[idx] < rtSurfs.size := by rw [Array.size_ofFn]; exact hrt
      rw [Array.getElem?_eq_getElem hRtLt, Option.getD_some]
      simp only [rtSurfs, Array.getElem_ofFn, surfaceOf, Array.size_ofFn, hSpK]
      rfl
    · by_cases hEqP : idx = plan.dedicatedRtIdxs.length
      · subst hEqP
        rw [hPackedSurfAt, hPackedAt, hPackValSz, hPackedSpan]
      · rcases hStBranch with ⟨hStE, _⟩ | ⟨hStNE, constSurf, stLoc, hConstAt?, hConstSpan, _, _⟩
        · rw [hStE] at hInSurfsSz; simp at hInSurfsSz; omega
        · rw [hStNE] at hInSurfsSz; simp at hInSurfsSz
          have hIdxC : idx = plan.dedicatedRtIdxs.length + 1 := by omega
          subst hIdxC
          have hSurfConst : surfs[plan.dedicatedRtIdxs.length + 1]'(by omega) =
              packStaticConstSurface (staticDagInputs inputs).toList :=
            array_eq_push_getElem_end (by rw [hSurfsDef, hStNE]; rfl) (by simp [hDedArrSz]) _
          rw [hSurfConst, array_getElem_of_toList_getElem? hIdxLt hConstAt?,
            packStaticConstSurface_size, hStList, hConstSpan]
  refine ⟨hSurfsSz, hAllSize, hOutMatch, ?_⟩
  have hZipMemAt : ∀ (idx : Nat) (hIdx : idx < inSurfs.size),
      (inSurfs[idx]'hIdx, surfs[idx]'(hSurfsSz.symm ▸ hIdx)) ∈ inSurfs.toList.zip surfs.toList := fun idx hIdx => by
    have hZ : idx < (inSurfs.toList.zip surfs.toList).length := by
      rw [List.length_zip, Array.length_toList, Array.length_toList, hSurfsSz, Nat.min_self]; exact hIdx
    simpa only [List.getElem_zip, Array.getElem_toList] using List.getElem_mem hZ
  have hDedCase : ∀ v reg d normed, (v, reg, d, normed) ∈ dedLoc →
      RegionValid reg d ∧ ∃ t : Tensor UInt16 d,
        lookupDagVal (List.ofFn fun i : Fin inputs.size => (inputs[i].id, (⟨inputs[i].dims, dagInputTensor inputs xs i⟩ : DagVal))) v = some ⟨d, t⟩ ∧
        RegionMatches st0 reg d t ∧ (normed = true → TensorNormed d t) := by
    intro v reg d normed hm
    obtain ⟨k, hk, hrt, hid, hd, hreg, hnorm⟩ := hDedMem v reg d normed hm
    let j : Fin (runtimeDagInputs inputs).size := ⟨plan.dedicatedRtIdxs[k], hrt⟩
    obtain ⟨hjLt, hInEq, _⟩ := dagInputTensor_runtime_eq xs hOrd j
    have hPosJ : 0 < (runtimeDagInputs inputs)[j].dims.c ∧
        0 < (runtimeDagInputs inputs)[j].dims.h ∧
        0 < (runtimeDagInputs inputs)[j].dims.w :=
      hInPos _ (hInEq ▸ Array.getElem_mem_toList hjLt)
    have hValLu := lookupDagVal_ofFn_runtime xs hIdNd hOrd j
    have hKLtIn : k < inSurfs.size := Nat.lt_trans hk hDedLtIn
    have hTakeK : (inSurfs.toList.take plan.dedicatedRtIdxs.length)[k]'(hDedLen.symm ▸ hk) = inSurfs[k]'hKLtIn := by
      simp [List.getElem_take]
    have hSurfK : surfs[k]'(by omega) = surfaceOf (runtimeDagInputs inputs)[j].dims (xs j) := by
      rw [hDedAt k hk, Array.getD_eq_getD_getElem?]
      have hRtLt : plan.dedicatedRtIdxs[k] < rtSurfs.size := by rw [Array.size_ofFn]; exact hrt
      rw [Array.getElem?_eq_getElem hRtLt, Option.getD_some]
      exact Array.getElem_ofFn _
    have hPairMem : (inSurfs[k]'hKLtIn, surfaceOf (runtimeDagInputs inputs)[j].dims (xs j)) ∈
        inSurfs.toList.zip surfs.toList := by
      rw [← hSurfK]; exact hZipMemAt k hKLtIn
    subst hid; subst hd; rw [hreg, hTakeK, hnorm]
    refine ⟨⟨hPosJ.1, hPosJ.2.1, hPosJ.2.2, inputSurfRegion_stridesOk _ _⟩,
      xs j, hValLu, ⟨surfaceOf _ (xs j), readBuf_inputSurf_of_mem (outs := st0.outputs) hInNdList hPairMem,
        fun ch r col => surfaceOf_getD_inputPort _ (xs j) ch r col⟩,
      fun hc => hNorm hc j⟩
  have hPackCase : ∀ v reg d normed, (v, reg, d, normed) ∈ packLoc →
      RegionValid reg d ∧ ∃ t : Tensor UInt16 d,
        lookupDagVal (List.ofFn fun i : Fin inputs.size => (inputs[i].id, (⟨inputs[i].dims, dagInputTensor inputs xs i⟩ : DagVal))) v = some ⟨d, t⟩ ∧
        RegionMatches st0 reg d t ∧ (normed = true → TensorNormed d t) := by
    intro v reg d normed hm
    obtain ⟨sl, hslMem, hid, hd, hOff64, hBound, hreg, hnorm⟩ := hPackMem v reg d normed hm
    obtain ⟨hrtList, hRtGet⟩ := packRuntimeInputPlan_slot_rtIdx hslMem
    have hrt : sl.rtIdx < (runtimeDagInputs inputs).size := by
      rw [← Array.length_toList, hRtList]; exact hrtList
    let j : Fin (runtimeDagInputs inputs).size := ⟨sl.rtIdx, hrt⟩
    have hSlInpEq : (runtimeDagInputs inputs)[j] = sl.inp := by
      have : (runtimeDagInputs inputs)[j] = (runtimeDagInputs inputs).toList[sl.rtIdx]'hrt := rfl
      rw [this]; simpa only [hRtList] using hRtGet
    have hDimEq : (runtimeDagInputs inputs)[j].dims = sl.inp.dims := congrArg DagAneInput.dims hSlInpEq
    have hIdEq : (runtimeDagInputs inputs)[j].id = sl.inp.id := congrArg DagAneInput.id hSlInpEq
    obtain ⟨hjLt, hInEq, _⟩ := dagInputTensor_runtime_eq xs hOrd j
    have hPosJ : 0 < sl.inp.dims.c ∧ 0 < sl.inp.dims.h ∧ 0 < sl.inp.dims.w :=
      hInPos _ (hSlInpEq ▸ hInEq ▸ Array.getElem_mem_toList hjLt)
    have hValLu : lookupDagVal (List.ofFn fun i : Fin inputs.size => (inputs[i].id, (⟨inputs[i].dims, dagInputTensor inputs xs i⟩ : DagVal)))
        sl.inp.id = some ⟨sl.inp.dims, hDimEq ▸ xs j⟩ := by
      have hL := lookupDagVal_ofFn_runtime xs hIdNd hOrd j
      rw [hIdEq] at hL
      have hSig : ∀ {d1 d2 : TensorDims} (hd : d1 = d2) (t : Tensor UInt16 d1),
          (⟨d1, t⟩ : DagVal) = ⟨d2, hd ▸ t⟩ := fun hd _ => by subst hd; rfl
      rw [hSig hDimEq (xs j)] at hL; exact hL
    have hPairMem : (packedSurf, packedSurfVal) ∈ inSurfs.toList.zip surfs.toList := by
      rw [← hPackedAt, ← hPackedSurfAt]; exact hZipMemAt plan.dedicatedRtIdxs.length hDedLtIn
    have hReadBuf := readBuf_inputSurf_of_mem (outs := st0.outputs) hInNdList hPairMem
    have hRtSurfAt : rtSurfs.getD sl.rtIdx #[] = surfaceOf sl.inp.dims (hDimEq ▸ xs j) := by
      rw [Array.getD_eq_getD_getElem?]
      have hRtLt : sl.rtIdx < rtSurfs.size := by rw [Array.size_ofFn]; exact hrt
      rw [Array.getElem?_eq_getElem hRtLt, Option.getD_some]
      simp only [rtSurfs, Array.getElem_ofFn]
      have hSurfEqCast : ∀ {d1 d2 : TensorDims} (hd : d1 = d2) (t : Tensor UInt16 d1),
          surfaceOf d1 t = surfaceOf d2 (hd ▸ t) := fun hd _ => by subst hd; rfl
      exact hSurfEqCast hDimEq (xs j)
    have hNormCast : inputsNormed = true → TensorNormed sl.inp.dims (hDimEq ▸ xs j) := fun hc => by
      have hN := hNorm hc j
      have hCast : ∀ {d1 d2 : TensorDims} (hd : d1 = d2) (t : Tensor UInt16 d1),
          TensorNormed d1 t → TensorNormed d2 (hd ▸ t) := fun hd _ h => by subst hd; exact h
      exact hCast hDimEq (xs j) hN
    subst hid; subst hd; rw [hreg, hnorm]
    refine ⟨regionValid_canonChw hPosJ hOff64, hDimEq ▸ xs j, hValLu,
      ⟨packedSurfVal, hReadBuf, fun ch r col => ?_⟩, hNormCast⟩
    exact packRuntimeInputSurface_getD_slot hslMem hOff64 (hPackedSpan ▸ hBound) hRtSurfAt ch r col
  rcases hStBranch with ⟨_, rfl⟩ | ⟨hStNE, constSurf, stLoc, hConstAt?, hConstSpan, hStLoc, rfl⟩
  · intro v reg d normed hm
    rcases List.mem_append.mp hm with hmD | hmP
    · exact hDedCase v reg d normed hmD
    · exact hPackCase v reg d normed hmP
  · have hConstPairMem : (constSurf, packStaticConstSurface (staticDagInputs inputs).toList) ∈
        inSurfs.toList.zip surfs.toList := by
      have hInC : plan.dedicatedRtIdxs.length + 1 < inSurfs.size := by rw [hInSurfsSz, hStNE]; simp
      have hConstAt := array_getElem_of_toList_getElem? hInC hConstAt?
      have hSurfConst : surfs[plan.dedicatedRtIdxs.length + 1]'(hSurfsSz.symm ▸ hInC) =
          packStaticConstSurface (staticDagInputs inputs).toList :=
        array_eq_push_getElem_end (by rw [hSurfsDef, hStNE]; rfl) (by simp [hDedArrSz]) _
      rw [← hConstAt, ← hSurfConst]
      exact hZipMemAt (plan.dedicatedRtIdxs.length + 1) hInC
    intro v reg d normed hm
    rcases List.mem_append.mp hm with hmDP | hmSt
    · rcases List.mem_append.mp hmDP with hmD | hmP
      · exact hDedCase v reg d normed hmD
      · exact hPackCase v reg d normed hmP
    · exact liveStateMatch_staticSlots xs hIdNd hInPos hConstSpan hStLoc
        (readBuf_inputSurf_of_mem (outs := st0.outputs) hInNdList hConstPairMem) v reg d normed hmSt

theorem initDagLoc_inputSurf {inputsNormed : Bool}
    {ins : List ValidatedSurface} {inps : List DagAneInput} {nodes : List DagAneNode}
    {loc : LiveLocMap} (h : initDagLoc inputsNormed ins inps nodes = .ok loc) :
    ∀ v reg d n, (v, reg, d, n) ∈ loc → ∃ addr span, reg.target = .inputSurf addr span := by
  unfold initDagLoc at h
  refine eguard h fun _ h1 => ?_
  cases hP : (packRuntimeInputPlan inps nodes).isPacked with
  | false =>
    simp only [hP, Bool.not_false, ↓reduceIte] at h1
    cases hSt : (inps.filter (·.isStatic)).isEmpty with
    | true =>
      simp only [hSt, ↓reduceIte] at h1
      intro v reg d n hm
      obtain ⟨s, _, rfl, _⟩ := (initRuntimeDagLoc_props h1).2.2 v reg d n hm
      exact ⟨s.sect.addr, s.span.toNat, rfl⟩
    | false =>
      simp only [hSt, Bool.false_eq_true, ↓reduceIte] at h1
      refine eguardBeq h1 fun _ h2 => ereqSome h2 fun constSurf _ h3 =>
        eguardBeq h3 fun _ h4 => ebind2 h4 fun rtLoc stLoc hRt hStL hPure => ?_
      cases hPure
      intro v reg d n hm
      rcases List.mem_append.mp hm with hmR | hmS
      · obtain ⟨s, _, rfl, _⟩ := (initRuntimeDagLoc_props hRt).2.2 v reg d n hmR
        exact ⟨s.sect.addr, s.span.toNat, rfl⟩
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := initStaticDagLoc_props hStL v reg d n hmS
        exact ⟨constSurf.sect.addr, constSurf.span.toNat, rfl⟩
  | true =>
    simp only [hP, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
    refine eguardBeq h1 fun _ h2 => ereqSome h2 fun packedSurf _ h3 =>
      eguardBeq h3 fun _ h4 => ebind2 h4 fun dedLoc packLoc hDed hPack h5 => ?_
    cases hSt : (inps.filter (·.isStatic)).isEmpty with
    | true =>
      simp only [hSt, ↓reduceIte] at h5; cases h5
      intro v reg d n hm
      rcases List.mem_append.mp hm with hmD | hmP
      · obtain ⟨_, _, hProp⟩ := initDedicatedRuntimeDagLoc_props hDed
        obtain ⟨_, _, _, _, _, rfl, _⟩ := hProp v reg d n hmD
        exact ⟨_, _, rfl⟩
      · obtain ⟨_, _, _, _, _, _, rfl, _⟩ := initPackedRuntimeDagLoc_props hPack v reg d n hmP
        exact ⟨packedSurf.sect.addr, packedSurf.span.toNat, rfl⟩
    | false =>
      simp only [hSt, Bool.false_eq_true, ↓reduceIte] at h5
      refine ereqSome h5 fun constSurf _ h6 => eguardBeq h6 fun _ h7 => ebind h7 fun stLoc hStL hPure => ?_
      cases hPure
      intro v reg d n hm
      rcases List.mem_append.mp hm with hmDP | hmS
      · rcases List.mem_append.mp hmDP with hmD | hmP
        · obtain ⟨_, _, hProp⟩ := initDedicatedRuntimeDagLoc_props hDed
          obtain ⟨_, _, _, _, _, rfl, _⟩ := hProp v reg d n hmD
          exact ⟨_, _, rfl⟩
        · obtain ⟨_, _, _, _, _, _, rfl, _⟩ := initPackedRuntimeDagLoc_props hPack v reg d n hmP
          exact ⟨packedSurf.sect.addr, packedSurf.span.toNat, rfl⟩
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := initStaticDagLoc_props hStL v reg d n hmS
        exact ⟨constSurf.sect.addr, constSurf.span.toNat, rfl⟩

theorem init_dag_progState
    {info : HwxInfo} {out0 : ValidatedSurface} {inputs : Array DagAneInput}
    {nodes : List DagAneNode} {inputsNormed : Bool} {loc0 : LiveLocMap}
    (xs : (i : Fin (runtimeDagInputs inputs).size) → Tensor UInt16 (runtimeDagInputs inputs)[i].dims)
    (hInSz : (info.surfaces.filter (·.direction == .input)).size = physicalInputCount inputs)
    (hOutEq : info.surfaces.filter (·.direction == .output) = #[out0])
    (hInNdB : decide ((info.surfaces.filter (·.direction == .input)).map (·.sect.addr)).toList.Nodup = true)
    (hIdNd : (inputs.toList.map (·.id)).Nodup)
    (hInPos : ∀ inp ∈ inputs.toList, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w)
    (hLoc0 : initDagLoc inputsNormed (info.surfaces.filter (·.direction == .input)).toList inputs.toList nodes = .ok loc0)
    (hNorm : inputsNormed = true →
      ∀ (i : Fin (runtimeDagInputs inputs).size), TensorNormed (runtimeDagInputs inputs)[i].dims (xs i)) :
    let rtSurfs := Array.ofFn fun i : Fin (runtimeDagInputs inputs).size =>
      surfaceOf (runtimeDagInputs inputs)[i].dims (xs i)
    let surfs := packPhysicalInputSurfaces (packRuntimeInputPlan inputs.toList nodes) (staticDagInputs inputs).toList rtSurfs
    let st0 : ProgState := {
      inputs := (info.surfaces.filter (·.direction == .input)).zip surfs
      outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
      l2 := #[], scratch := #[]
    }
    surfs.size = (info.surfaces.filter (·.direction == .input)).size ∧
    ((info.surfaces.filter (·.direction == .input)).zip surfs).all
      (fun p => p.2.size == p.1.span.toNat / 2) = true ∧
    LiveStateMatch out0
      (List.ofFn fun i : Fin inputs.size => (inputs[i].id, (⟨inputs[i].dims, dagInputTensor inputs xs i⟩ : DagVal)))
      loc0 st0 := by
  intro rtSurfs surfs st0
  unfold initDagLoc at hLoc0
  refine eguard hLoc0 fun hOrd h1 => ?_; clear hLoc0
  have hInNdList : ((info.surfaces.filter (·.direction == .input)).toList.map (·.sect.addr)).Nodup := by
    simpa only [Array.toList_map] using of_decide_eq_true hInNdB
  have hRtList : (runtimeDagInputs inputs).toList = inputs.toList.filter (!·.isStatic) := by
    simp only [runtimeDagInputs, Array.toList_filter]
  have hStList : (staticDagInputs inputs).toList = inputs.toList.filter (·.isStatic) := by
    simp only [staticDagInputs, Array.toList_filter]
  have hStEmptyEq : (inputs.toList.filter (·.isStatic)).isEmpty = (staticDagInputs inputs).isEmpty :=
    hStList ▸ array_toList_isEmpty (staticDagInputs inputs)
  cases hPacked : (packRuntimeInputPlan inputs.toList nodes).isPacked with
  | false =>
    simp only [hPacked, Bool.not_false, ↓reduceIte] at h1
    have hPhysCnt := (packRuntimeInputPlan_physCount inputs nodes).1 hPacked
    have hSurfsUnpack : surfs =
        if (staticDagInputs inputs).isEmpty then rtSurfs
        else rtSurfs.push (packStaticConstSurface (staticDagInputs inputs).toList) := by
      dsimp only [surfs]
      unfold packPhysicalInputSurfaces
      simp only [hPacked, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hStList, hStEmptyEq]
    have hSurfsSz : surfs.size = (info.surfaces.filter (·.direction == .input)).size := by
      rw [hSurfsUnpack, hInSz, hPhysCnt]; dsimp only [rtSurfs]
      cases (staticDagInputs inputs).isEmpty <;> simp [Array.size_ofFn]
    have hOutMatch : ∃ y, st0.outputs = #[(out0, y)] :=
      ⟨Array.replicate (out0.span.toNat / 2) none, by simp only [st0, hOutEq, Array.map_singleton]⟩
    cases hStE : (inputs.toList.filter (·.isStatic)).isEmpty with
    | true =>
      have hStArrE : (staticDagInputs inputs).isEmpty = true := hStEmptyEq ▸ hStE
      simp only [hStE, ↓reduceIte] at h1
      rcases initRuntimeDagLoc_props h1 with ⟨hLenRt, hSpansRt, hLocRt⟩
      have hSurfsEq : surfs = rtSurfs := by rw [hSurfsUnpack, hStArrE]; rfl
      have hRtSzEq : (info.surfaces.filter (·.direction == .input)).size = (runtimeDagInputs inputs).size := by
        rw [hInSz, hPhysCnt, hStArrE]; simp
      have hAllSize : ((info.surfaces.filter (·.direction == .input)).zip surfs).all
          (fun p => p.2.size == p.1.span.toNat / 2) = true := by
        rw [hSurfsEq]
        exact all_inputSurf_size_eq hRtSzEq (fun s inp hm => (hSpansRt s inp (hRtList ▸ hm)).1)
      refine ⟨hSurfsSz, hAllSize, hOutMatch, ?_⟩
      intro v reg d normed hm
      obtain ⟨s, hsMem, rfl, rfl⟩ := hLocRt v reg d normed hm
      rw [← hRtList, array_toList_eq_ofFn (runtimeDagInputs inputs)] at hsMem
      obtain ⟨j, hd, hid, hSurfMem, _⟩ :=
        mem_zip_ofFn_find (info.surfaces.filter (·.direction == .input)).toList
          (fun k : Fin (runtimeDagInputs inputs).size => (runtimeDagInputs inputs)[k]) xs
          (by rw [Array.length_toList]; exact hRtSzEq) hsMem
      obtain ⟨hjLt, hInEq, _⟩ := dagInputTensor_runtime_eq xs hOrd j
      have hPosJ : 0 < (runtimeDagInputs inputs)[j].dims.c ∧
          0 < (runtimeDagInputs inputs)[j].dims.h ∧
          0 < (runtimeDagInputs inputs)[j].dims.w :=
        hInPos _ (hInEq ▸ Array.getElem_mem_toList hjLt)
      have hValLu := lookupDagVal_ofFn_runtime xs hIdNd hOrd j
      have hReadBuf : ProgState.readBuf st0 (.inputSurf s.sect.addr s.span.toNat) =
          .ok (surfaceOf (runtimeDagInputs inputs)[j].dims (xs j)) :=
        readBuf_inputSurf_of_mem (outs := st0.outputs) hInNdList (by simpa only [hSurfsEq, rtSurfs, Array.toList_ofFn] using hSurfMem)
      subst hd; subst hid
      refine ⟨⟨hPosJ.1, hPosJ.2.1, hPosJ.2.2, inputSurfRegion_stridesOk s _⟩,
        xs j, hValLu,
        ⟨surfaceOf _ (xs j), hReadBuf, fun ch r col => surfaceOf_getD_inputPort _ (xs j) ch r col⟩,
        fun hc => hNorm hc j⟩
    | false =>
      have hStArrE : (staticDagInputs inputs).isEmpty = false := hStEmptyEq ▸ hStE
      simp only [hStE, Bool.false_eq_true, ↓reduceIte] at h1
      refine eguardBeq h1 fun hInsLen h2 => ereqSome h2 fun constSurf hConstSurf h3 =>
        eguardBeq h3 fun hConstSpan h4 => ebind2 h4 fun rtLoc stLoc hRtLoc hStLoc hPure => ?_
      cases hPure
      have hRes := init_dag_progState_withStatic xs hInSz hOutEq hInNdList hIdNd hInPos hOrd hStArrE
        hInsLen hConstSurf hConstSpan hRtLoc hStLoc hNorm
      have hSurfsEq : surfs = rtSurfs.push (packStaticConstSurface (staticDagInputs inputs).toList) := by
        rw [hSurfsUnpack, hStArrE]; rfl
      simpa only [surfs, st0, hSurfsEq] using hRes
  | true =>
    simp only [hPacked, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
    refine eguardBeq h1 fun _ h2 => ereqSome h2 fun packedSurf hPackedSurf h3 =>
      eguardBeq h3 fun hPackedSpan h4 => ebind2 h4 fun dedLoc packLoc hDedLoc hPackLoc h5 => ?_
    cases hStE : (inputs.toList.filter (·.isStatic)).isEmpty with
    | true =>
      have hStArrE : (staticDagInputs inputs).isEmpty = true := hStEmptyEq ▸ hStE
      simp only [hStE, ↓reduceIte] at h5
      cases h5
      exact init_dag_progState_packed xs hInSz hOutEq hInNdList hIdNd hInPos hOrd hPacked
        hPackedSurf hPackedSpan ⟨dedLoc, packLoc, hDedLoc, hPackLoc, Or.inl ⟨hStArrE, rfl⟩⟩ hNorm
    | false =>
      have hStArrE : (staticDagInputs inputs).isEmpty = false := hStEmptyEq ▸ hStE
      simp only [hStE, Bool.false_eq_true, ↓reduceIte] at h5
      refine ereqSome h5 fun constSurf hConstSurf h6 =>
        eguardBeq h6 fun hConstSpan h7 => ebind h7 fun stLoc hStLoc hPure => ?_
      cases hPure
      exact init_dag_progState_packed xs hInSz hOutEq hInNdList hIdNd hInPos hOrd hPacked
        hPackedSurf hPackedSpan
        ⟨dedLoc, packLoc, hDedLoc, hPackLoc, Or.inr ⟨hStArrE, constSurf, stLoc, hConstSurf, hConstSpan, hStLoc, rfl⟩⟩
        hNorm

theorem runProgram_of_tasks
    {hwx : ByteArray} {info : HwxInfo} {text : ByteArray} {tasks : Array DecodedTask}
    {surfs : Array (Surface UInt16)} {out0 : ValidatedSurface} {stFinal : ProgState} {y : Surface UInt16}
    (hSlice : readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat = .ok text)
    (hDecode : decodeTaskStream info.target text = .ok tasks)
    (hTGe : 1 ≤ tasks.size)
    (hInNdB : decide ((info.surfaces.filter (·.direction == .input)).map (·.sect.addr)).toList.Nodup = true)
    (hOutNdB : decide ((info.surfaces.filter (·.direction == .output)).map (·.sect.addr)).toList.Nodup = true)
    (hInSurfSz : surfs.size = (info.surfaces.filter (·.direction == .input)).size)
    (hAllSurfSize : ((info.surfaces.filter (·.direction == .input)).zip surfs).all
      (fun p => p.2.size == p.1.span.toNat / 2) = true)
    (hRunTasks : Machine.runTasksFrom hwx info tasks.size 0 tasks.toList
      { inputs := (info.surfaces.filter (·.direction == .input)).zip surfs
        outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
        l2 := #[], scratch := #[] } = .ok stFinal)
    (hyEq : stFinal.outputs = #[(out0, y)]) :
    Machine.runProgram hwx info surfs = .ok #[y] := by
  unfold Machine.runProgram; dsimp only
  apply except_bind_eq_ok hSlice; apply except_bind_eq_ok hDecode
  simp only [Nat.not_lt.mpr hTGe, ↓reduceIte]
  apply except_not_eq_ok hInNdB; apply except_not_eq_ok hOutNdB
  apply except_bne_eq_ok hInSurfSz; apply except_not_eq_ok hAllSurfSize
  apply except_bind_eq_ok hRunTasks
  simp only [hyEq, Array.map_singleton, pure, Except.pure]

-- ============================================================================
-- 4b. Multi-Output Packed Surface Soundness (`validatePackedOutputs_sound`, `validateMultiDagHwx_sound`)
-- ============================================================================

theorem surfSpan_dvd_64 (d : TensorDims) : surfSpan d % 64 = 0 :=
  mul_mod_zero_of_right (surfPlane_dvd_64 d)

theorem packedOutOffset_dvd_64 (outs : Array DagAneOutput) (oi : Nat) :
    packedOutOffset outs oi % 64 = 0 := by
  have hGo : ∀ (rem j acc : Nat), rem = min oi outs.size - j → acc % 64 = 0 →
      packedOutOffset.go outs oi j acc % 64 = 0 := by
    intro rem; induction rem with
    | zero =>
      intro j acc hrem hacc; unfold packedOutOffset.go
      simp only [Nat.not_lt.mpr (Nat.sub_eq_zero_iff_le.mp hrem.symm), ↓reduceDIte]; exact hacc
    | succ r ih =>
      intro j acc hrem hacc; unfold packedOutOffset.go
      have hj : j < min oi outs.size := Nat.lt_of_sub_pos (hrem ▸ Nat.zero_lt_succ r)
      simp only [hj, ↓reduceDIte]
      have hrem' : r = min oi outs.size - (j + 1) := by
        rw [Nat.sub_add_eq, ← hrem, Nat.add_sub_cancel]
      exact ih (j + 1) (acc + surfSpan outs[j].dims) hrem'
        (add_mod_zero_of_both hacc (surfSpan_dvd_64 outs[j].dims))
  exact hGo (min oi outs.size) 0 0 (Nat.sub_zero _).symm rfl

theorem packedOutOffset_zero (outs : Array DagAneOutput) :
    packedOutOffset outs 0 = 0 := by
  unfold packedOutOffset packedOutOffset.go
  simp only [Nat.zero_min, Nat.not_lt_zero, ↓reduceDIte]

theorem elemAt_zero_eq_elem (d : TensorDims) (y : Surface UInt16)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    elemAt d 0 y ch r col = elem d y ch r col := by
  unfold elemAt elem; rw [Nat.zero_add]

/-- Every already-packed logical output `j < oi` lives at `outputSurfRegionAt out0 d slotOff`
    in `st` and is recorded in `packedSlots`. -/
def PackedSlotsMatch (out0 : ValidatedSurface) (allOuts : Array DagAneOutput)
    (vEnv : DagEnv) (st : ProgState) (oi : Nat)
    (packedSlots : List (MemRegion × TensorDims)) : Prop :=
  ∀ j (hj : j < oi) (hjSz : j < allOuts.size),
    let spec := allOuts[j]
    let expReg := outputSurfRegionAt out0 spec.dims (packedOutOffset allOuts j)
    (expReg, spec.dims) ∈ packedSlots ∧
    RegionValid expReg spec.dims ∧
    ∃ t : Tensor UInt16 spec.dims,
      lookupDagVal vEnv spec.id = some ⟨spec.dims, t⟩ ∧
      RegionMatches st expReg spec.dims t

/-- Soundness of trailing packed multi-output stores (`validatePackedOutputs`). -/
theorem validatePackedOutputs_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks : Nat} {allOuts : Array DagAneOutput} {vEnv : DagEnv} :
    ∀ {oi taskId : Nat} {remOuts : List DagAneOutput} {tasks : List DecodedTask}
      {loc : LiveLocMap} {packedSlots : List (MemRegion × TensorDims)} {st : ProgState}
      (_hLen : oi + remOuts.length = allOuts.size),
      (∀ k (hk : k < remOuts.length), remOuts[k] = allOuts[oi + k]'(by omega)) →
      LiveStateMatch out0 vEnv loc st →
      PackedSlotsMatch out0 allOuts vEnv st oi packedSlots →
      validatePackedOutputs info out0 allOuts oi remOuts taskId tasks loc packedSlots = .ok () →
      ∃ stFinal y,
        Machine.runTasksFrom hwx info totalTasks taskId tasks st = .ok stFinal ∧
        stFinal.outputs = #[(out0, y)] ∧
        ∀ (idx : Fin allOuts.size),
          ∃ t : Tensor UInt16 allOuts[idx].dims,
            lookupDagVal vEnv allOuts[idx].id = some ⟨allOuts[idx].dims, t⟩ ∧
            RegionMatches stFinal
              (outputSurfRegionAt out0 allOuts[idx].dims (packedOutOffset allOuts idx.val))
              allOuts[idx].dims t := by
  intro oi taskId remOuts
  induction remOuts generalizing oi taskId with
  | nil =>
    intro tasks loc packedSlots st hLen _ hInv hPacked hVal
    unfold validatePackedOutputs at hVal
    have hEmpty := guardOk_ok_dag hVal
    cases tasks with
    | cons _ _ => cases hEmpty
    | nil =>
      rcases hInv.1 with ⟨y, hy⟩
      have hOiEq : oi = allOuts.size := Nat.add_zero oi ▸ hLen
      exact ⟨st, y, rfl, hy, fun idx => by
        rcases hPacked idx.val (hOiEq ▸ idx.isLt) idx.isLt with ⟨_, _, t, hLu, hM⟩
        exact ⟨t, hLu, hM⟩⟩
  | cons outSpec restOuts ih =>
    intro tasks loc packedSlots st hLen hIdxEq hInv hPacked hVal
    unfold validatePackedOutputs at hVal; dsimp only at hVal
    refine ebindLive hInv hVal fun curReg _ _ hCurV tOut htOutLu hCurM hCurN hV2 => ?_
    clear hVal
    have hLenRest : oi + 1 + restOuts.length = allOuts.size := add_len_cons oi outSpec restOuts ▸ hLen
    have hOiLt : oi < allOuts.size := hLenRest ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self oi) (Nat.le_add_right _ _)
    have hSpecEq : outSpec = allOuts[oi] := by
      have h := hIdxEq 0 (Nat.zero_lt_succ _); simp only [Nat.add_zero] at h; exact h
    let slotOff := packedOutOffset allOuts oi
    let expReg := outputSurfRegionAt out0 outSpec.dims slotOff
    have hExpV : RegionValid expReg outSpec.dims :=
      regionValid_canonChw ⟨hCurV.1, hCurV.2.1, hCurV.2.2.1⟩ (packedOutOffset_dvd_64 allOuts oi)
    have hIdxRest : ∀ k (hk : k < restOuts.length),
        restOuts[k] = allOuts[oi + 1 + k]'(add_lt_of_lt_bound hk (Nat.le_of_eq hLenRest)) := fun k hk => by
      have h := hIdxEq (k + 1) (Nat.succ_lt_succ hk)
      simp only [add_succ_comm oi k] at h; exact h
    let loc' := if restOuts.any (·.id == outSpec.id) then loc else loc.filter fun e => e.1 != outSpec.id
    have hLoc'Sub : ∀ e ∈ loc', e ∈ loc := fun e he => by
      dsimp only [loc'] at he
      cases hAny : restOuts.any (·.id == outSpec.id) with
      | true => rw [hAny] at he; exact he
      | false => simp only [hAny, Bool.false_eq_true, ↓reduceIte] at he; exact (List.mem_filter.mp he).1
    by_cases hDirect : memRegionEquiv outSpec.dims curReg expReg = true
    · simp only [expReg, slotOff] at hDirect; simp only [hDirect, ↓reduceIte] at hV2
      refine ebind hV2 fun _ _ hRestVal => ?_; clear hV2
      have hInv' : LiveStateMatch out0 vEnv loc' st := ⟨hInv.1, fun v r d n hm => hInv.2 v r d n (hLoc'Sub _ hm)⟩
      have hPacked' : PackedSlotsMatch out0 allOuts vEnv st (oi + 1) ((expReg, outSpec.dims) :: packedSlots) := by
        intro j hj hjSz
        by_cases hjeq : j = oi
        · subst hjeq; rw [← hSpecEq]
          exact ⟨List.mem_cons_self .., hExpV, tOut, htOutLu,
            memRegionEquiv_regionMatches (memRegionEquiv_symm hDirect) hCurM⟩
        · obtain ⟨hMem, hV, tj, hLu, hM⟩ := hPacked j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjeq) hjSz
          exact ⟨List.mem_cons_of_mem _ hMem, hV, tj, hLu, hM⟩
      exact ih hLenRest hIdxRest hInv' hPacked' hRestVal
    · simp only [expReg, slotOff] at hDirect; simp only [hDirect, Bool.false_eq_true, ↓reduceIte] at hV2
      refine eguard hV2 fun hNormOk hV3 => ?_; clear hV2
      cases tasks with
      | nil => cases hV3
      | cons task restTasks =>
        refine ebindPair hV3 fun dst stages hViewCopy hV4 =>
          eguard hV4 fun hDstEq hV5 => ebindDisj hV5 fun hDisjAll hStageAll hRestVal => ?_
        clear hV3 hV4 hV5
        obtain ⟨hDstV, st1, hStep1, hOuts1, hDstM1, _, hFrame1⟩ :=
          validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks)
            ⟨hCurV.1, hCurV.2.1, hCurV.2.2.1⟩ (hCurN hNormOk) hInv.1 hCurM hViewCopy
        let packedLoc : LiveLocMap := packedSlots.map fun (r, pd) => (0, r, pd, true)
        have hInv1 : LiveStateMatch out0 vEnv loc' st1 :=
          ⟨hOuts1, fun v r d n hm =>
            let hmLoc := hLoc'Sub _ hm
            elimLive hInv hmLoc fun hrv tv htvLu hrm hrn =>
              ⟨hrv, tv, htvLu,
                hFrame1 r d tv hrv hrm (checkDisjointAll_elim hDisjAll v r d n (List.mem_append_right _ hmLoc))
                  (checkStageDisjointAll_elim hStageAll v r d n hmLoc), hrn⟩⟩
        have hPacked1 : PackedSlotsMatch out0 allOuts vEnv st1 (oi + 1) ((expReg, outSpec.dims) :: packedSlots) := by
          intro j hj hjSz
          by_cases hjeq : j = oi
          · subst hjeq; rw [← hSpecEq]
            exact ⟨List.mem_cons_self .., hExpV, tOut, htOutLu,
              memRegionEquiv_regionMatches (memRegionEquiv_symm hDstEq) hDstM1⟩
          · obtain ⟨hMem, hV, tj, hLu, hM⟩ := hPacked j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjeq) hjSz
            have hInAll : (0, outputSurfRegionAt out0 allOuts[j].dims (packedOutOffset allOuts j),
                allOuts[j].dims, true) ∈ packedLoc ++ loc :=
              List.mem_append_left loc (List.mem_map.mpr ⟨_, hMem, rfl⟩)
            exact ⟨List.mem_cons_of_mem _ hMem, hV, tj, hLu,
              hFrame1 _ _ tj hV hM (checkDisjointAll_elim hDisjAll _ _ _ _ hInAll)
                (fun hL2 => by cases hL2)⟩
        obtain ⟨stFinal, y, hRunRest, hyEq, hOutAll⟩ :=
          ih hLenRest hIdxRest hInv1 hPacked1 hRestVal
        exact ⟨stFinal, y, by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest, hyEq, hOutAll⟩

/-- Soundness of leading `unpack_in` `dmaView` identity copy tasks (`validateUnpackInputs`). -/
theorem validateUnpackInputs_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks : Nat} {vEnv : DagEnv} :
    ∀ {unpackedIds : List ValueId} {tid : Nat} {tasks : List DecodedTask}
      {loc : LiveLocMap} {st : ProgState}
      {endTid : Nat} {remTasks : List DecodedTask} {locOut : LiveLocMap},
      LiveStateMatch out0 vEnv loc st →
      validateUnpackInputs info out0 unpackedIds tid tasks loc = .ok (endTid, remTasks, locOut) →
      ∃ tsUnpack st1,
        tasks = tsUnpack ++ remTasks ∧
        endTid = tid + tsUnpack.length ∧
        Machine.runTasksFrom hwx info totalTasks tid tsUnpack st = .ok st1 ∧
        LiveStateMatch out0 vEnv locOut st1 := by
  intro unpackedIds
  induction unpackedIds with
  | nil =>
    intro tid tasks loc st endTid remTasks locOut hInv hVal
    unfold validateUnpackInputs at hVal; cases hVal
    exact ⟨[], st, rfl, (Nat.add_zero _).symm, rfl, hInv⟩
  | cons vid restVids ih =>
    intro tid tasks loc st endTid remTasks locOut hInv hVal
    unfold validateUnpackInputs at hVal; dsimp only at hVal
    refine ereqSome hVal fun p hp hV2 => ?_
    rcases p with ⟨curReg, d, curNorm⟩
    clear hVal
    refine elimLive hInv (lookupLoc_mem hp) fun hCurV t htLu hCurM hCurN => ?_
    refine eguard hV2 fun hNormOk hV3 => ?_; clear hV2
    cases tasks with
    | nil => cases hV3
    | cons task restTasks =>
      refine ebindPair hV3 fun dst stages hViewCopy hV4 =>
        ebindDisj hV4 fun hDisjAll hStageAll hRestVal => ?_
      clear hV3 hV4
      obtain ⟨hDstV, st1, hStep1, hOuts1, hDstM1, _, hFrame1⟩ :=
        validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks)
          ⟨hCurV.1, hCurV.2.1, hCurV.2.2.1⟩ (hCurN hNormOk) hInv.1 hCurM hViewCopy
      let loc' : LiveLocMap := (vid, dst, d, true) :: loc.filter (fun e => e.1 != vid)
      have hInv1 : LiveStateMatch out0 vEnv loc' st1 := by
        refine ⟨hOuts1, fun v r dr n hm => ?_⟩
        rcases List.mem_cons.mp hm with heq | hmRest
        · cases heq
          exact ⟨hDstV, t, htLu, hDstM1, fun _ => hCurN hNormOk⟩
        · have hmLoc := (List.mem_filter.mp hmRest).1
          exact elimLive hInv hmLoc fun hrv tv htvLu hrm hrn =>
            ⟨hrv, tv, htvLu,
              hFrame1 r dr tv hrv hrm (checkDisjointAll_elim hDisjAll v r dr n hmLoc)
                (checkStageDisjointAll_elim hStageAll v r dr n hmLoc), hrn⟩
      obtain ⟨tsRest, st2, hRestSplit, hEndEq, hRunRest, hInv2⟩ := ih hInv1 hRestVal
      refine ⟨task :: tsRest, st2, by rw [hRestSplit]; rfl, by rw [hEndEq, List.length_cons]; omega, ?_, hInv2⟩
      simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]
      exact hRunRest

/-- Reusable Translation Validator soundness theorem for multi-output (`K ≥ 1`) unstripped DAGs
    (`validateMultiDagHwx`), supporting SOK channel-split dense convs, `cSlice`/`cConcat`,
    packed runtime inputs with leading `unpack_in` copies, and ABI v3 packed multi-output surfaces. -/
theorem validateMultiDagHwx_sound
    (prog : AneProgram) (hwx : ByteArray) (info : HwxInfo) (strict : Bool := false)
    (desc : MultiDagAneDesc)
    (hDesc : extractMultiDagAne? prog = some desc)
    (hVal : validateMultiDagHwx prog hwx info strict = .ok ())
    (xs : desc.Inputs)
    (hInputsNorm : desc.needsInputNeNorm = true →
      ∀ (ii : Fin desc.runtimeInputs.size)
        (ch : Fin desc.runtimeInputs[ii].dims.c) (r : Fin desc.runtimeInputs[ii].dims.h)
        (col : Fin desc.runtimeInputs[ii].dims.w),
        neNorm (xs ii ch r col) = xs ii ch r col) :
    ∃ y, Machine.runProgram hwx info (desc.hwxInputSurfaces xs) = .ok #[y] ∧
      ∀ (oi : Fin desc.outputs.size)
        (ch : Fin desc.outputs[oi].dims.c) (r : Fin desc.outputs[oi].dims.h)
        (col : Fin desc.outputs[oi].dims.w),
        elemAt desc.outputs[oi].dims (packedOutOffset desc.outputs oi.val) y ch r col =
          some (desc.eval (extractMultiDagAne_valid hDesc) xs oi ch r col) := by
  have hValid := extractMultiDagAne_valid hDesc
  unfold validateMultiDagHwx at hVal; rw [hDesc] at hVal
  refine ebind2 hVal fun text tasks hSlice hDecode hv2 => eguard hv2 fun hTGeB hv3 =>
    eguardBeq hv3 fun hInSz hv4 => eguardBeq hv4 fun hOutSz hv5 =>
    eguard hv5 fun hInNdB hv6 => eguard hv6 fun hOutNdB hv7 =>
    ereqSome hv7 fun out0 hOut0 hv8 => ?_
  clear hVal hv2 hv3 hv4 hv5 hv6 hv7
  have hTGe : 1 ≤ tasks.size := of_decide_eq_true hTGeB
  have hAfterSpan := except_ite_either_bind_ok hv8; clear hv8
  refine ebind hAfterSpan fun loc0 hLoc0 hv9 => ?_; clear hAfterSpan
  refine ebind hv9 fun unpackRes hUnpack hSteps => ?_; clear hv9
  rcases unpackRes with ⟨startTid, remTasks0, loc1⟩
  have hOutsEq := array_eq_singleton_of_size_one hOutSz hOut0
  rcases hValid with ⟨_, _, _, _, hIdNd, hInPos, _, hNodesV, _⟩
  obtain ⟨hSurfsSz, hAllSurfSize, hInv0⟩ :=
    init_dag_progState (nodes := desc.nodes.toList) xs hInSz hOutsEq hInNdB hIdNd hInPos hLoc0
      (fun hc i ch r col => hInputsNorm hc i ch r col)
  obtain ⟨tsUnpack, st1, hUnpackSplit, hStartTidEq, hRunUnpack, hInv1⟩ :=
    validateUnpackInputs_sound (hwx := hwx) (totalTasks := tasks.size) hInv0 hUnpack
  rcases validateDagStepsWithCont_sound_fuel _ (Nat.le_refl _) hNodesV (initMultiDagEnv_dom desc xs) hInv1 hSteps with
    ⟨vEnvMid, stMid, tsCompute, remTasks, afterComputeId, locMid,
      hTasksSplit, hAfterComputeId, hEvNodes, hRunCompute, hInvMid, hPackVal, _, _⟩
  obtain ⟨stFinal, y, hRunPack, hyEq, hOutAll⟩ :=
    validatePackedOutputs_sound (hwx := hwx) (totalTasks := tasks.size)
      (by simp only [Nat.zero_add, Array.length_toList])
      (fun _ _ => by simp only [Nat.zero_add, Array.getElem_toList])
      hInvMid (fun _ hj _ => absurd hj (Nat.not_lt_zero _)) hPackVal
  have hRunAll : Machine.runTasksFrom hwx info tasks.size 0 tasks.toList
      { inputs := (info.surfaces.filter (·.direction == .input)).zip (desc.hwxInputSurfaces xs)
        outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
        l2 := #[], scratch := #[] } = .ok stFinal := by
    rw [hUnpackSplit, runTasksFrom_append_dag]
    refine except_bind_eq_ok hRunUnpack ?_
    rw [Nat.zero_add] at hStartTidEq ⊢
    rw [← hStartTidEq, hTasksSplit, runTasksFrom_append_dag]
    exact except_bind_eq_ok hRunCompute (by rw [← hAfterComputeId]; exact hRunPack)
  refine ⟨y, runProgram_of_tasks hSlice hDecode hTGe hInNdB hOutNdB hSurfsSz hAllSurfSize hRunAll hyEq, fun oi ch r col => ?_⟩
  clear hSteps hInv0 hInv1 hInvMid hPackVal hRunUnpack hRunCompute hRunPack hRunAll
  obtain ⟨tOut, htOutLu, ⟨bufOut, hReadOut, hElemOut⟩⟩ := hOutAll oi
  simp only [outputSurfRegionAt, ProgState.readBuf, hyEq, beq_self_eq_true, Array.find?_singleton,
    ↓reduceIte, Except.ok.injEq] at hReadOut; subst hReadOut
  have hEvalEq : desc.evalTensor xs oi = some tOut := by
    unfold MultiDagAneDesc.evalTensor; rw [hEvNodes]; dsimp only; rw [htOutLu]; simp only [↓reduceDIte]
  have hEvalGet : desc.eval (extractMultiDagAne_valid hDesc) xs oi = tOut := by
    unfold MultiDagAneDesc.eval; simp only [hEvalEq, Option.get_some]
  rw [hEvalGet]
  have hElemOut' := hElemOut ch r col
  simp only [outputSurfRegionAt, MemPort.offset, Nat.add_assoc] at hElemOut'
  simpa only [elemAt, surfOffset, Nat.add_assoc] using hElemOut'

/-- When `validateMultiDagHwx` succeeds with `strict = true`, `prog` is guaranteed to be a
    `MultiDagAneProgram`. -/
theorem validateMultiDagHwx_strict_extract
    {prog : AneProgram} {hwx : ByteArray} {info : HwxInfo}
    (hVal : validateMultiDagHwx prog hwx info true = .ok ()) :
    MultiDagAneProgram prog := by
  unfold validateMultiDagHwx at hVal
  cases hExt : extractMultiDagAne? prog with
  | none => rw [hExt] at hVal; cases hVal
  | some _ => simp only [MultiDagAneProgram, hExt, Option.isSome_some]

/-- When no static inputs are present, `runtimeDagInputs` is the entire input array. -/
theorem runtimeDagInputs_eq_of_static_empty {inps : Array DagAneInput}
    (h : (staticDagInputs inps).isEmpty = true) :
    runtimeDagInputs inps = inps := by
  have hStNil : inps.toList.filter (·.isStatic) = [] := by
    have hSz : (staticDagInputs inps).size = 0 := by
      simpa [Array.isEmpty] using h
    have hL : (staticDagInputs inps).toList.length = 0 := by rwa [Array.length_toList]
    have hF := List.eq_nil_of_length_eq_zero hL
    simpa only [staticDagInputs, Array.toList_filter] using hF
  have hAllRt : ∀ x ∈ inps.toList, (!x.isStatic) = true := by
    intro x hx
    cases hS : x.isStatic
    · rfl
    · have : x ∈ inps.toList.filter (·.isStatic) := List.mem_filter.mpr ⟨hx, hS⟩
      rw [hStNil] at this; cases this
  apply Array.ext'
  rw [runtimeDagInputs, Array.toList_filter, List.filter_eq_self.mpr hAllRt]

/-- When a `MultiDagAneDesc` has no static inputs and at most 3 runtime inputs, its HWX input
    surfaces equal its logical runtime input surfaces. -/
theorem hwxInputSurfaces_eq_inputSurfaces_of_static_empty (desc : MultiDagAneDesc)
    (h : desc.staticInputs.isEmpty = true) (hLe : desc.runtimeInputs.size ≤ 3) (xs : desc.Inputs) :
    desc.hwxInputSurfaces xs = desc.inputSurfaces xs := by
  have hRaw : rawPhysicalInputCount desc.inputs ≤ 3 := by
    unfold rawPhysicalInputCount
    have hE : (staticDagInputs desc.inputs).isEmpty = true := h
    simp only [hE, ↓reduceIte, Nat.add_zero]
    exact hLe
  have hNotPack := (packRuntimeInputPlan_not_packed_of_raw_le_3 desc.inputs.toList desc.nodes.toList
    (by simpa only [Array.toArray_toList] using hRaw)).1
  have hStEmptyList : desc.staticInputs.toList.isEmpty = true := by
    have hSz0 : desc.staticInputs.size = 0 := by simpa [Array.isEmpty] using h
    cases hL : desc.staticInputs.toList with
    | nil => rfl
    | cons _ _ =>
      have : desc.staticInputs.size = desc.staticInputs.toList.length := rfl
      rw [hL] at this; simp at this; omega
  unfold MultiDagAneDesc.hwxInputSurfaces packPhysicalInputSurfaces
  simp only [hNotPack, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hStEmptyList]

end Vane.Proofs