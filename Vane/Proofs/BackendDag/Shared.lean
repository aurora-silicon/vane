module

import all Vane.Backend.ValidateDag
import Vane.Proofs.ProofHelpers
public import Vane.Proofs.BackendDag.Core.NeNorm

public section

/-!
# BackendDag `Shared`

Shared monadic, arithmetic, geometry, `stepTask`, and `LiveStateMatch` helpers for multi-task DAG validation.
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
theorem except_ite_either_bind_ok {ε α β γ : Type} {c : Bool} {m1 : Except ε α} {m2 : Except ε β} {k : Except ε γ} {r : γ}
    (h : (if c = true then (m1 >>= fun _ => k) else (m2 >>= fun _ => k)) = .ok r) : k = .ok r := by
  cases c <;> (obtain ⟨_, _, h⟩ := except_bind_ok h; exact h)
theorem except_ite_ok_error {ε α : Type} {c : Bool} {a b : α} {e : ε}
    (h : (if c = true then Except.ok a else Except.error e) = .ok b) : c = true ∧ a = b := by
  cases c with | false => cases h | true => exact ⟨rfl, Except.ok.inj h⟩
theorem bd_ebind {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {r : β} {P : Prop}
    (h : (x >>= f) = .ok r) (k : ∀ a, x = .ok a → f a = .ok r → P) : P := by
  cases x with | error _ => cases h | ok a => exact k a rfl h
theorem bd_ebind2 {ε α1 α2 β : Type} {m1 : Except ε α1} {m2 : α1 → Except ε α2} {f : α1 → α2 → Except ε β} {r : β} {P : Prop}
    (h : (m1 >>= fun a => m2 a >>= fun b => f a b) = .ok r) (k : ∀ a b, m1 = .ok a → m2 a = .ok b → f a b = .ok r → P) : P :=
  bd_ebind h fun a h1 h => bd_ebind h fun b h2 hf => k a b h1 h2 hf
theorem bd_ebind3 {ε α1 α2 α3 β : Type} {m1 : Except ε α1} {m2 : α1 → Except ε α2} {m3 : α1 → α2 → Except ε α3}
    {f : α1 → α2 → α3 → Except ε β} {r : β} {P : Prop}
    (h : (m1 >>= fun a => m2 a >>= fun b => m3 a b >>= fun c => f a b c) = .ok r)
    (k : ∀ a b c, m1 = .ok a → m2 a = .ok b → m3 a b = .ok c → f a b c = .ok r → P) : P :=
  bd_ebind h fun a h1 h => bd_ebind2 h fun b c h2 h3 hf => k a b c h1 h2 h3 hf
theorem bd_ebind6 {ε α1 α2 α3 α4 α5 α6 β : Type} {m1 : Except ε α1} {m2 : α1 → Except ε α2} {m3 : α1 → α2 → Except ε α3}
    {m4 : α1 → α2 → α3 → Except ε α4} {m5 : α1 → α2 → α3 → α4 → Except ε α5} {m6 : α1 → α2 → α3 → α4 → α5 → Except ε α6}
    {f : α1 → α2 → α3 → α4 → α5 → α6 → Except ε β} {r : β} {P : Prop}
    (h : (m1 >>= fun a1 => m2 a1 >>= fun a2 => m3 a1 a2 >>= fun a3 => m4 a1 a2 a3 >>= fun a4 => m5 a1 a2 a3 a4 >>= fun a5 => m6 a1 a2 a3 a4 a5 >>= fun a6 => f a1 a2 a3 a4 a5 a6) = .ok r)
    (k : ∀ a1 a2 a3 a4 a5 a6, m1 = .ok a1 → m2 a1 = .ok a2 → m3 a1 a2 = .ok a3 → m4 a1 a2 a3 = .ok a4 → m5 a1 a2 a3 a4 = .ok a5 → m6 a1 a2 a3 a4 a5 = .ok a6 → f a1 a2 a3 a4 a5 a6 = .ok r → P) : P :=
  bd_ebind3 h fun a1 a2 a3 h1 h2 h3 h => bd_ebind3 h fun a4 a5 a6 h4 h5 h6 hf => k a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6 hf
theorem ebindPair {ε α β γ : Type} {x : Except ε (α × β)} {f : α × β → Except ε γ} {r : γ} {P : Prop}
    (h : (x >>= f) = .ok r) (k : ∀ a b, x = .ok (a, b) → f (a, b) = .ok r → P) : P :=
  bd_ebind h fun p hp hf => by rcases p with ⟨a, b⟩; exact k a b hp hf
theorem ebindTriple {ε α β γ δ : Type} {x : Except ε (α × β × γ)} {f : α × β × γ → Except ε δ} {r : δ} {P : Prop}
    (h : (x >>= f) = .ok r) (k : ∀ a b c, x = .ok (a, b, c) → f (a, b, c) = .ok r → P) : P :=
  bd_ebind h fun p hp hf => by rcases p with ⟨a, b, c⟩; exact k a b c hp hf
theorem eguard {α : Type} {c : Bool} {msg : String} {f : Unit → Except String α} {r : α} {P : Prop}
    (h : (guardOk c msg >>= f) = .ok r) (k : c = true → f () = .ok r → P) : P :=
  bd_ebind h fun _ hc hf => k (guardOk_ok_dag hc) hf
theorem eguardBeq {α β : Type} [BEq α] [LawfulBEq α] {a b : α} {msg : String} {f : Unit → Except String β} {r : β} {P : Prop}
    (h : (guardOk (a == b) msg >>= f) = .ok r) (k : a = b → f () = .ok r → P) : P :=
  eguard h fun hc hf => k (beq_iff_eq.mp hc) hf
theorem eguardKind {α : Type} {task : DecodedTask} {kind : TaskKind} {msg : String} {f : Unit → Except String α} {r : α} {P : Prop}
    (h : (guardOk (classifyTask task == kind) msg >>= f) = .ok r) (k : classifyTask task = kind → f () = .ok r → P) : P :=
  eguard h fun hc hf => k (taskKind_eq_of_beq hc) hf
theorem eguardLayout {α : Type} {l1 l2 : MemLayout} {msg : String} {f : Unit → Except String α} {r : α} {P : Prop}
    (h : (guardOk (l1 == l2) msg >>= f) = .ok r) (k : l1 = l2 → f () = .ok r → P) : P :=
  eguard h fun hc hf => k (memLayout_eq_of_beq hc) hf
theorem eguardNotL2 {α : Type} {t : MemTarget} {msg : String} {f : Unit → Except String α} {r : α} {P : Prop}
    (h : (guardOk (match t with | .l2 => false | _ => true) msg >>= f) = .ok r) (k : t ≠ .l2 → f () = .ok r → P) : P :=
  eguard h fun hc hf => k (fun hEq => by rw [hEq] at hc; cases hc) hf
theorem eguardForbid {α : Type} {forbid : Bool} {dst : MemRegion} {msg : String} {f : Unit → Except String α} {r : α} {P : Prop}
    (h : (if forbid = true then (guardOk (match dst.target with | .outputSurf _ _ => false | _ => true) msg >>= f) else f ()) = .ok r)
    (k : (forbid = true → ∀ a sp, dst.target ≠ .outputSurf a sp) → f () = .ok r → P) : P := by
  rcases guardForbidOutputSurf_ok h with ⟨h1, h2⟩; exact k h1 h2
theorem ebindDisj {α : Type} {dst : MemRegion} {d : TensorDims} {stages : List L2Range} {tid : Nat} {loc1 loc2 : LiveLocMap}
    {f : Unit → Except String α} {r : α} {P : Prop}
    (h : (checkDisjointAll dst d tid loc1 >>= fun _ => checkStageDisjointAll stages tid loc2 >>= f) = .ok r)
    (k : checkDisjointAll dst d tid loc1 = .ok () → checkStageDisjointAll stages tid loc2 = .ok () → f () = .ok r → P) : P :=
  bd_ebind h fun _ h1 h => bd_ebind h fun _ h2 hr => k h1 h2 hr
theorem ereqSome {α β : Type} {o : Option α} {msg : String} {f : α → Except String β} {r : β} {P : Prop}
    (h : (requireSome o msg >>= f) = .ok r) (k : ∀ a, o = some a → f a = .ok r → P) : P :=
  bd_ebind h fun a ha hf => k a (requireSome_ok_dag ha) hf
theorem elimLive {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st : ProgState}
    {v : ValueId} {r : MemRegion} {d : TensorDims} {n : Bool} {P : Prop}
    (hInv : LiveStateMatch out0 vEnv loc st) (hm : (v, r, d, n) ∈ loc)
    (k : RegionValid r d → ∀ t : Tensor UInt16 d, lookupDagVal vEnv v = some ⟨d, t⟩ →
      RegionMatches st r d t → (n = true → TensorNormed d t) → P) : P := by
  rcases hInv.2 v r d n hm with ⟨hrv, t, hlu, hrm, hrn⟩; exact k hrv t hlu hrm hrn
theorem ebindLive {α : Type} {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st : ProgState}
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
theorem ebindLive2 {α : Type} {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st : ProgState}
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
theorem except_not_eq_ok {ε α : Type} {c : Bool} {e : ε} {k : Except ε α} {r : α}
    (hc : c = true) (hk : k = .ok r) : (if (!c) = true then Except.error e else k) = .ok r := by rw [hc]; exact hk
theorem except_bne_eq_ok {ε α β : Type} [BEq α] [LawfulBEq α] {a b : α} {e : ε} {k : Except ε β} {r : β}
    (hab : a = b) (hk : k = .ok r) : (if (a != b) = true then Except.error e else k) = .ok r := by rw [hab, bne_self_eq_false]; exact hk
theorem except_ite_false_eq_ok {ε α : Type} {c : Bool} {e : ε} {k : Except ε α} {r : α}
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

theorem mod_eq_zero_of_dvd_mod {x d k : Nat} (hk : d % k = 0) (hx : x % d = 0) : x % k = 0 := by
  have hdm := Nat.div_add_mod x d; rw [hx, Nat.add_zero] at hdm; rw [← hdm, Nat.mul_comm]; exact mul_mod_zero_of_right hk
theorem surfRow_dvd_64 (d : TensorDims) : surfRow d % 64 = 0 := alignUp64_dvd _
theorem surfPlane_dvd_64 (d : TensorDims) : surfPlane d % 64 = 0 := mul_mod_zero_of_right (surfRow_dvd_64 d)
theorem surfRow_dvd_2 (d : TensorDims) : surfRow d % 2 = 0 := mod_eq_zero_of_dvd_mod (d := 64) rfl (surfRow_dvd_64 d)
theorem surfPlane_dvd_2 (d : TensorDims) : surfPlane d % 2 = 0 := mod_eq_zero_of_dvd_mod (d := 64) rfl (surfPlane_dvd_64 d)
theorem two_mul_div_two {x : Nat} (h : x % 2 = 0) : 2 * (x / 2) = x := by
  have hdm := Nat.div_add_mod x 2; rwa [h, Nat.add_zero] at hdm
theorem div2_lt_div2_of_even {a b : Nat} (hb : b % 2 = 0) (hlt : a < b) : a / 2 < b / 2 :=
  (Nat.div_lt_iff_lt_mul Nat.two_pos).mpr (by rw [Nat.mul_comm, two_mul_div_two hb]; exact hlt)
theorem add_lt_of_lt_bound {a b c n : Nat} (hb : b < c) (h : a + c ≤ n) : a + b < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb a) h
theorem add_mul_lt_of_pred_lt {a b s n m : Nat} (ha : a < n) (h : b + (n - 1) * s < m) : b + a * s < m :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right s (Nat.le_sub_one_of_lt ha)) b) h
theorem base_add_mul_dvd_64 {base k m : Nat} (hb : base % 64 = 0) (hm : m % 64 = 0) : (base + k * m) % 64 = 0 :=
  add_mod_zero_of_both hb (mul_mod_zero_of_right hm)
private theorem base_dvd_64_of_add {base k m : Nat} (hsum : (base + k * m) % 64 = 0) (hm : m % 64 = 0) : base % 64 = 0 := by
  rw [Nat.add_mod, mul_mod_zero_of_right hm, Nat.add_zero, Nat.mod_mod] at hsum; exact hsum
theorem sub_dvd_64_of_both {a b : Nat} (ha : a % 64 = 0) (hb : b % 64 = 0) (hle : b ≤ a) : (a - b) % 64 = 0 :=
  base_dvd_64_of_add (k := 1) (by rw [Nat.one_mul, Nat.sub_add_cancel hle]; exact ha) hb
theorem add_succ_comm (a n : Nat) : a + (n + 1) = a + 1 + n := by rw [Nat.add_assoc, Nat.add_comm 1 n, ← Nat.add_assoc]
theorem add_len_cons {α : Type} (a : Nat) (x : α) (xs : List α) : a + (x :: xs).length = a + 1 + xs.length := add_succ_comm a xs.length
theorem add_len_append {α : Type} (a : Nat) (xs ys : List α) : a + (xs ++ ys).length = a + xs.length + ys.length := by rw [List.length_append, Nat.add_assoc]
theorem array_extract_add_size {α : Type} (a : Array α) {off len : Nat} (h : off + len ≤ a.size) : (a.extract off (off + len)).size = len := by
  rw [Array.size_extract, Nat.min_eq_left h, Nat.add_sub_cancel_left]
theorem array_extract_add_getD {α : Type} (a : Array α) {off len i : Nat} (d : α) (h : off + len ≤ a.size) (hi : i < len) :
    (a.extract off (off + len)).getD i d = a.getD (off + i) d :=
  array_extract_getD a off (off + len) i d h (by rw [Nat.add_sub_cancel_left]; exact hi)

theorem bd_three_ne_two : (3 : Nat) ≠ 2 := fun h => by cases h
theorem three_beq_two : ((3 : Nat) == 2) = false := rfl
theorem neNorm_zero : neNorm (0x0000 : UInt16) = 0x0000 := rfl

abbrev FramePred (dst : MemRegion) (dstDims : TensorDims) (stages : List L2Range)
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

theorem regionValid_base_dvd_64 {reg : MemRegion} {d : TensorDims}
    (hV : RegionValid reg d) (hLay : reg.port.layout = .chw) :
    reg.port.base % 64 = 0 := by
  have h := hV.2.2.2; unfold memPortStridesOk at h; rw [hLay] at h; exact h.1

theorem regionValid_canonChw {tgt : MemTarget} {base : Nat} {d : TensorDims}
    (hPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w) (hBase64 : base % 64 = 0) :
    RegionValid ⟨tgt, ⟨.chw, base, surfPlane d, surfRow d⟩⟩ d :=
  ⟨hPos.1, hPos.2.1, hPos.2.2,
    ⟨hBase64, surfRow_dvd_64 d, surfPlane_dvd_64 d, alignUp64_ge _, Nat.le_refl _⟩⟩

theorem memPort_chw_offset_cShift (base cOff ch r col : Nat) (d : TensorDims) :
    (MemPort.mk .chw base (surfPlane d) (surfRow d)).offset (cOff + ch) r col =
    (MemPort.mk .chw (base + cOff * surfPlane d) (surfPlane d) (surfRow d)).offset ch r col := by
  simp only [MemPort.offset, Nat.add_mul, Nat.add_assoc]

theorem memPort_chw_offset_cSub (base cOff ch r col : Nat) (d : TensorDims) (hge : cOff ≤ ch) :
    (MemPort.mk .chw base (surfPlane d) (surfRow d)).offset ch r col =
    (MemPort.mk .chw (base + cOff * surfPlane d) (surfPlane d) (surfRow d)).offset (ch - cOff) r col := by
  rw [← memPort_chw_offset_cShift, Nat.add_sub_cancel' hge]

theorem mem_zip_right_of_len_eq {α β : Type} {xs : List α} {ys : List β}
    (hlen : xs.length = ys.length) {y : β} (hy : y ∈ ys) :
    ∃ x, (x, y) ∈ xs.zip ys := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  have hiX : i < xs.length := hlen.symm ▸ hi
  have hiZ : i < (xs.zip ys).length := by rw [List.length_zip, hlen, Nat.min_self]; exact hi
  exact ⟨xs[i]'hiX, by rw [← List.getElem_zip (h := hiZ)]; exact List.getElem_mem hiZ⟩

theorem liveStateMatch_frame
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

theorem liveStateMatch_cons_fresh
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

theorem liveStateMatch_filter
    {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st : ProgState}
    (p : ValueId × MemRegion × TensorDims × Bool → Bool)
    (hInv : LiveStateMatch out0 vEnv loc st) :
    LiveStateMatch out0 vEnv (loc.filter p) st :=
  ⟨hInv.1, fun v r d n hm => hInv.2 v r d n (List.mem_filter.mp hm).1⟩

theorem evalConcatPixel_cons_lt {h w ch : Nat} {d : TensorDims} {t : Tensor UInt16 d}
    {ts : List ((d : TensorDims) × Tensor UInt16 d)} {r : Fin h} {col : Fin w}
    (hlt : ch < d.c) (hh : d.h = h) (hw : d.w = w) :
    evalConcatPixel h w (⟨d, t⟩ :: ts) ch r col =
    t ⟨ch, hlt⟩ ⟨r.val, hh.symm ▸ r.isLt⟩ ⟨col.val, hw.symm ▸ col.isLt⟩ := by
  unfold evalConcatPixel
  rw [dite_eq_left_of_eq_true (eq_true ⟨hlt, hh, hw⟩)]

theorem evalConcatPixel_cons_ge {h w ch : Nat} {d : TensorDims} {t : Tensor UInt16 d}
    {ts : List ((d : TensorDims) × Tensor UInt16 d)} {r : Fin h} {col : Fin w}
    (hge : ¬(ch < d.c)) :
    evalConcatPixel h w (⟨d, t⟩ :: ts) ch r col = evalConcatPixel h w ts (ch - d.c) r col := by
  have hc : ¬(ch < d.c ∧ d.h = h ∧ d.w = w) := fun h => hge h.1
  conv => lhs; unfold evalConcatPixel
  rw [dite_eq_right_of_eq_false (eq_false hc)]

theorem chw_earlier_chan_preserved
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

theorem stepTask_of_nodup {hwx : ByteArray} {info : HwxInfo} {totalTasks taskId : Nat}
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

end Vane.Proofs
