module

public section

/-!
# Lightweight Polymorphic Proof Helpers

Zero-import, pure-theorem inversion, arithmetic, collection, and bit-level lemmas for
`Option`, `Except`, `Bool`, `BEq`, `Nat`, `UInt16`, `List`, and `Array` patterns that
recur across translation-validation and static-verifier soundness proofs.
-/

namespace Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. Option / Except Equality & Uniqueness
-- ============================================================================

theorem some_eq_of_eq_some {α : Type} {x : Option α} {a b : α}
    (h1 : x = some a) (h2 : x = some b) : a = b :=
  Option.some.inj (h1.symm.trans h2)

theorem ok_eq_of_eq_ok {ε α : Type} {x : Except ε α} {a b : α}
    (h1 : x = .ok a) (h2 : x = .ok b) : a = b :=
  Except.ok.inj (h1.symm.trans h2)

theorem except_pure_ok {ε α : Type} {a b : α}
    (h : (pure a : Except ε α) = .ok b) : a = b :=
  Except.ok.inj h

-- ============================================================================
-- 2. Option Inversion
-- ============================================================================

theorem option_dite_some {p : Prop} [Decidable p] {α : Type} {f : p → Option α} {b : α}
    (h : (if hp : p then f hp else none) = some b) :
    ∃ hp : p, f hp = some b := by
  by_cases hp : p
  · simp only [hp, ↓reduceDIte] at h; exact ⟨hp, h⟩
  · simp only [hp, ↓reduceDIte] at h; cases h

theorem option_ite_some_none {α : Type} {c : Bool} {a : Option α} {y : α}
    (h : (if c = true then a else none) = some y) : c = true ∧ a = some y := by
  cases c with | false => cases h | true => exact ⟨rfl, h⟩

theorem option_ite_none_some {α : Type} {c : Bool} {a : Option α} {y : α}
    (h : (if c = true then none else a) = some y) : c = false ∧ a = some y := by
  cases c with | true => cases h | false => exact ⟨rfl, h⟩

theorem opt_ite_prop_none {α : Type} {c : Prop} [Decidable c] {e : Option α} {v : α}
    (h : (if c then none else e) = some v) : ¬ c ∧ e = some v := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; cases h
  · exact ⟨hc, by simpa only [hc, ↓reduceIte] using h⟩

theorem opt_ite_prop_some {α : Type} {c : Prop} [Decidable c] {x v : α}
    (h : (if c then some x else none) = some v) : c ∧ x = v := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, Option.some.injEq] at h; exact ⟨hc, h⟩
  · simp only [hc, ↓reduceIte] at h; cases h

theorem have_elim {α β : Type} {a : α} {f : α → β} {r : β}
    (h : (have x := a; f x) = r) : f a = r := h

theorem have_elim_cps {α β : Type} {a : α} {f : α → β} {r : β} {P : Prop}
    (hk : f a = r → P) : (have x := a; f x) = r → P := hk

theorem ite_bool_false_eq {α : Type} {c : Bool} {a b r : α}
    (hc : c = false) (hb : b = r) : (if c = true then a else b) = r := by
  rw [hc]; exact hb

-- ============================================================================
-- 3. Except Monadic, Guard & `forIn` Inversion (Polymorphic in Error Type `ε`)
-- ============================================================================

theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem except_bind_eq_ok {ε α β : Type} {x : Except ε α} {a : α} {f : α → Except ε β} {b : β}
    (hx : x = .ok a) (hf : f a = .ok b) : (x >>= f) = .ok b :=
  hx ▸ hf

theorem except_bind_elim_with {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    {P : α → Prop} (h : (x >>= f) = .ok b) (hInv : ∀ a, x = .ok a → P a) :
    ∃ a, P a ∧ f a = .ok b :=
  (except_bind_ok h).elim fun a h' => ⟨a, hInv a h'.1, h'.2⟩

theorem except_bind_unit_elim_with {ε β : Type} {x : Except ε Unit} {f : Unit → Except ε β} {b : β}
    {P : Prop} (h : (x >>= f) = .ok b) (hInv : x = .ok () → P) :
    P ∧ f () = .ok b :=
  (except_bind_ok h).elim fun _ h' => ⟨hInv h'.1, h'.2⟩

theorem except_bind_pure_ok {ε α β : Type} {a : α} {k : α → Except ε β} {b : β}
    (h : ((pure a : Except ε α) >>= k) = .ok b) : k a = .ok b :=
  h

theorem except_map_ok {ε α β : Type} {x : Except ε α} {f : α → β} {b : β}
    (h : (f <$> x) = .ok b) : ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | error _ => cases h
  | ok a => cases h; exact ⟨a, rfl, rfl⟩

theorem except_ite_err_ok {ε α : Type} {c : Bool} {e : ε} {a b : α}
    (h : (if c = true then Except.error e else Except.ok a) = .ok b) :
    c = false ∧ a = b := by
  cases c with
  | true => cases h
  | false => cases h; exact ⟨rfl, rfl⟩

theorem except_ite_error_ok {ε α : Type} {c : Bool} {e : ε} {k : Except ε α} {r : α}
    (h : (if c = true then Except.error e else k) = .ok r) : c = false ∧ k = .ok r := by
  cases c with | true => cases h | false => exact ⟨rfl, h⟩

theorem except_ite_fail_ok {ε α : Type} {c : Bool} {k : Except ε α} {e : ε} {r : α}
    (h : (if c = true then k else Except.error e) = .ok r) : c = true ∧ k = .ok r := by
  cases c with | true => exact ⟨rfl, h⟩ | false => cases h

theorem except_ite_prop_error_ok {ε α : Type} {p : Prop} [Decidable p] {e : ε}
    {k : Except ε α} {r : α}
    (h : (if p then Except.error e else k) = .ok r) : ¬ p ∧ k = .ok r := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h; cases h
  · simp only [hp, ↓reduceIte] at h; exact ⟨hp, h⟩

theorem except_ite_throw_ok {ε α : Type} {c : Bool} {e : ε} {k : Unit → Except ε α} {r : α}
    (h : (if c = true then (throw e >>= k) else k ()) = .ok r) :
    c = false ∧ k () = .ok r := by
  cases c with
  | true => cases h
  | false => exact ⟨rfl, h⟩

theorem except_ite_prop_throw_ok {ε α : Type} {p : Prop} [Decidable p] {e : ε}
    {k : Unit → Except ε α} {r : α}
    (h : (if p then (throw e >>= k) else k ()) = .ok r) :
    ¬ p ∧ k () = .ok r := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h; cases h
  · simp only [hp, ↓reduceIte] at h; exact ⟨hp, h⟩

theorem except_ite_throw_2 {ε β : Type} {c1 c2 : Bool} {e1 e2 : ε} {k : Except ε β} {b : β}
    (h : (do
      if c1 then throw e1
      if c2 then throw e2
      k) = .ok b) :
    c1 = false ∧ c2 = false ∧ k = .ok b :=
  let h1 := except_ite_throw_ok h; let h2 := except_ite_throw_ok h1.2; ⟨h1.1, h2.1, h2.2⟩

theorem except_ite_throw_3 {ε β : Type} {c1 c2 c3 : Bool} {e1 e2 e3 : ε} {k : Except ε β} {b : β}
    (h : (do
      if c1 then throw e1
      if c2 then throw e2
      if c3 then throw e3
      k) = .ok b) :
    c1 = false ∧ c2 = false ∧ c3 = false ∧ k = .ok b :=
  let h1 := except_ite_throw_ok h; let h2 := except_ite_throw_2 h1.2; ⟨h1.1, h2.1, h2.2.1, h2.2.2⟩

theorem except_bind_2 {ε α1 α2 β : Type}
    {m1 : Except ε α1} {m2 : α1 → Except ε α2}
    {k : α1 → α2 → Except ε β} {b : β}
    (h : (do let x1 ← m1; let x2 ← m2 x1; k x1 x2) = .ok b) :
    ∃ x1 x2, m1 = .ok x1 ∧ m2 x1 = .ok x2 ∧ k x1 x2 = .ok b :=
  (except_bind_ok h).elim fun x1 h1 => (except_bind_ok h1.2).elim fun x2 h2 => ⟨x1, x2, h1.1, h2.1, h2.2⟩

theorem except_bind_3 {ε α1 α2 α3 β : Type}
    {m1 : Except ε α1} {m2 : α1 → Except ε α2} {m3 : α1 → α2 → Except ε α3}
    {k : α1 → α2 → α3 → Except ε β} {b : β}
    (h : (do let x1 ← m1; let x2 ← m2 x1; let x3 ← m3 x1 x2; k x1 x2 x3) = .ok b) :
    ∃ x1 x2 x3, m1 = .ok x1 ∧ m2 x1 = .ok x2 ∧ m3 x1 x2 = .ok x3 ∧ k x1 x2 x3 = .ok b :=
  (except_bind_ok h).elim fun x1 h1 => (except_bind_2 h1.2).elim fun x2 h2 => h2.elim fun x3 h3 =>
    ⟨x1, x2, x3, h1.1, h3.1, h3.2.1, h3.2.2⟩

theorem except_bind_4 {ε α1 α2 α3 α4 β : Type}
    {m1 : Except ε α1} {m2 : α1 → Except ε α2}
    {m3 : α1 → α2 → Except ε α3} {m4 : α1 → α2 → α3 → Except ε α4}
    {k : α1 → α2 → α3 → α4 → Except ε β} {b : β}
    (h : (do let x1 ← m1; let x2 ← m2 x1; let x3 ← m3 x1 x2; let x4 ← m4 x1 x2 x3; k x1 x2 x3 x4) = .ok b) :
    ∃ x1 x2 x3 x4, m1 = .ok x1 ∧ m2 x1 = .ok x2 ∧ m3 x1 x2 = .ok x3 ∧ m4 x1 x2 x3 = .ok x4 ∧ k x1 x2 x3 x4 = .ok b :=
  (except_bind_ok h).elim fun x1 h1 => (except_bind_3 h1.2).elim fun x2 h2 => h2.elim fun x3 h3 => h3.elim fun x4 h4 =>
    ⟨x1, x2, x3, x4, h1.1, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2⟩

theorem except_bind_5 {ε α1 α2 α3 α4 α5 β : Type}
    {m1 : Except ε α1} {m2 : α1 → Except ε α2}
    {m3 : α1 → α2 → Except ε α3} {m4 : α1 → α2 → α3 → Except ε α4}
    {m5 : α1 → α2 → α3 → α4 → Except ε α5}
    {k : α1 → α2 → α3 → α4 → α5 → Except ε β} {b : β}
    (h : (do let x1 ← m1; let x2 ← m2 x1; let x3 ← m3 x1 x2; let x4 ← m4 x1 x2 x3; let x5 ← m5 x1 x2 x3 x4; k x1 x2 x3 x4 x5) = .ok b) :
    ∃ x1 x2 x3 x4 x5, m1 = .ok x1 ∧ m2 x1 = .ok x2 ∧ m3 x1 x2 = .ok x3 ∧ m4 x1 x2 x3 = .ok x4 ∧ m5 x1 x2 x3 x4 = .ok x5 ∧ k x1 x2 x3 x4 x5 = .ok b :=
  (except_bind_ok h).elim fun x1 h1 => (except_bind_4 h1.2).elim fun x2 h2 => h2.elim fun x3 h3 =>
    h3.elim fun x4 h4 => h4.elim fun x5 h5 => ⟨x1, x2, x3, x4, x5, h1.1, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2⟩

theorem except_bind_6 {ε α1 α2 α3 α4 α5 α6 β : Type}
    {m1 : Except ε α1} {m2 : α1 → Except ε α2}
    {m3 : α1 → α2 → Except ε α3} {m4 : α1 → α2 → α3 → Except ε α4}
    {m5 : α1 → α2 → α3 → α4 → Except ε α5} {m6 : α1 → α2 → α3 → α4 → α5 → Except ε α6}
    {k : α1 → α2 → α3 → α4 → α5 → α6 → Except ε β} {b : β}
    (h : (do let x1 ← m1; let x2 ← m2 x1; let x3 ← m3 x1 x2; let x4 ← m4 x1 x2 x3; let x5 ← m5 x1 x2 x3 x4; let x6 ← m6 x1 x2 x3 x4 x5; k x1 x2 x3 x4 x5 x6) = .ok b) :
    ∃ x1 x2 x3 x4 x5 x6, m1 = .ok x1 ∧ m2 x1 = .ok x2 ∧ m3 x1 x2 = .ok x3 ∧ m4 x1 x2 x3 = .ok x4 ∧ m5 x1 x2 x3 x4 = .ok x5 ∧ m6 x1 x2 x3 x4 x5 = .ok x6 ∧ k x1 x2 x3 x4 x5 x6 = .ok b :=
  (except_bind_ok h).elim fun x1 h1 => (except_bind_5 h1.2).elim fun x2 h2 => h2.elim fun x3 h3 =>
    h3.elim fun x4 h4 => h4.elim fun x5 h5 => h5.elim fun x6 h6 =>
      ⟨x1, x2, x3, x4, x5, x6, h1.1, h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1, h6.2.2.2.2.2⟩

/-- Peel a conditional double guard `if c then (if c1 then throw e1; if c2 then throw e2)` before join point `k`. -/
theorem except_ite_throw2_guard_ok {ε β : Type} {c c1 c2 : Bool} {e1 e2 : ε}
    {k : Unit → Except ε β} {r : β}
    (h : (if c = true then
            (if c1 = true then ((throw e1 : Except ε Unit) >>= fun _ => if c2 = true then (throw e2 >>= k) else k ())
             else if c2 = true then (throw e2 >>= k) else k ())
          else k ()) = .ok r) :
    k () = .ok r := by
  cases c with
  | false => exact h
  | true =>
    cases c1 with
    | true => cases h
    | false => exact (except_ite_throw_ok h).2

/-- Peel a pure state-update branch `if c then k () a1 else k () a2` when `a` is irrelevant to downstream goals. -/
theorem except_ite_state_ok {ε σ β : Type} {c : Bool} {a1 a2 : σ}
    {k : Unit → σ → Except ε β} {r : β}
    (h : (if c = true then k () a1 else k () a2) = .ok r) :
    ∃ a, k () a = .ok r := by
  cases c <;> exact ⟨_, h⟩

/-- Peel a 2-level nested state-update branch `if c1 then k () a1 else if c2 then k () a2 else k () a3`. -/
theorem except_ite2_state_ok {ε σ β : Type} {c1 c2 : Bool} {a1 a2 a3 : σ}
    {k : Unit → σ → Except ε β} {r : β}
    (h : (if c1 = true then k () a1 else if c2 = true then k () a2 else k () a3) = .ok r) :
    ∃ a, k () a = .ok r := by
  cases c1
  · cases c2 <;> exact ⟨_, h⟩
  · exact ⟨_, h⟩

-- CPS `Except` bind, guard, and join-point peelers

theorem ebind {ε α β : Type} {P : Prop} {m : Except ε α} {f : α → Except ε β} {r : β}
    (h : (m >>= f) = .ok r) (k : ∀ a, m = .ok a → f a = .ok r → P) : P := by
  cases m with | error _ => cases h | ok a => exact k a rfl h

theorem ebind_ {ε α β : Type} {P : Prop} {m : Except ε α} {f : α → Except ε β} {r : β}
    (h : (m >>= f) = .ok r) (k : ∀ a, f a = .ok r → P) : P := by
  cases m with | error _ => cases h | ok a => exact k a h

theorem ebind3 {ε α β γ δ : Type} {P : Prop} {m1 : Except ε α} {m2 : α → Except ε β}
    {m3 : α → β → Except ε γ} {f : α → β → γ → Except ε δ} {r : δ}
    (h : (m1 >>= fun a => m2 a >>= fun b => m3 a b >>= fun c => f a b c) = .ok r)
    (k : ∀ a b c, m1 = .ok a → m2 a = .ok b → m3 a b = .ok c → f a b c = .ok r → P) : P :=
  ebind h fun a h1 h => ebind h fun b h2 h => ebind h fun c h3 h => k a b c h1 h2 h3 h

theorem ebind4 {ε α1 α2 α3 α4 β : Type} {P : Prop}
    {m1 : Except ε α1} {m2 : α1 → Except ε α2} {m3 : α1 → α2 → Except ε α3}
    {m4 : α1 → α2 → α3 → Except ε α4} {f : α1 → α2 → α3 → α4 → Except ε β} {r : β}
    (h : (m1 >>= fun a1 => m2 a1 >>= fun a2 => m3 a1 a2 >>= fun a3 => m4 a1 a2 a3 >>= fun a4 => f a1 a2 a3 a4) = .ok r)
    (k : ∀ a1 a2 a3 a4, m1 = .ok a1 → m2 a1 = .ok a2 → m3 a1 a2 = .ok a3 → m4 a1 a2 a3 = .ok a4 → f a1 a2 a3 a4 = .ok r → P) : P :=
  ebind h fun a1 h1 h => ebind3 h fun a2 a3 a4 h2 h3 h4 hf => k a1 a2 a3 a4 h1 h2 h3 h4 hf

theorem ebind5 {ε α1 α2 α3 α4 α5 β : Type} {P : Prop}
    {m1 : Except ε α1} {m2 : α1 → Except ε α2} {m3 : α1 → α2 → Except ε α3}
    {m4 : α1 → α2 → α3 → Except ε α4} {m5 : α1 → α2 → α3 → α4 → Except ε α5}
    {f : α1 → α2 → α3 → α4 → α5 → Except ε β} {r : β}
    (h : (m1 >>= fun a1 => m2 a1 >>= fun a2 => m3 a1 a2 >>= fun a3 => m4 a1 a2 a3 >>= fun a4 => m5 a1 a2 a3 a4 >>= fun a5 => f a1 a2 a3 a4 a5) = .ok r)
    (k : ∀ a1 a2 a3 a4 a5, m1 = .ok a1 → m2 a1 = .ok a2 → m3 a1 a2 = .ok a3 → m4 a1 a2 a3 = .ok a4 → m5 a1 a2 a3 a4 = .ok a5 → f a1 a2 a3 a4 a5 = .ok r → P) : P :=
  ebind h fun a1 h1 h => ebind4 h fun a2 a3 a4 a5 h2 h3 h4 h5 hf => k a1 a2 a3 a4 a5 h1 h2 h3 h4 h5 hf

theorem ebind6 {ε α1 α2 α3 α4 α5 α6 β : Type} {P : Prop}
    {m1 : Except ε α1} {m2 : α1 → Except ε α2} {m3 : α1 → α2 → Except ε α3}
    {m4 : α1 → α2 → α3 → Except ε α4} {m5 : α1 → α2 → α3 → α4 → Except ε α5}
    {m6 : α1 → α2 → α3 → α4 → α5 → Except ε α6}
    {f : α1 → α2 → α3 → α4 → α5 → α6 → Except ε β} {r : β}
    (h : (m1 >>= fun a1 => m2 a1 >>= fun a2 => m3 a1 a2 >>= fun a3 => m4 a1 a2 a3 >>= fun a4 => m5 a1 a2 a3 a4 >>= fun a5 => m6 a1 a2 a3 a4 a5 >>= fun a6 => f a1 a2 a3 a4 a5 a6) = .ok r)
    (k : ∀ a1 a2 a3 a4 a5 a6, m1 = .ok a1 → m2 a1 = .ok a2 → m3 a1 a2 = .ok a3 → m4 a1 a2 a3 = .ok a4 → m5 a1 a2 a3 a4 = .ok a5 → m6 a1 a2 a3 a4 a5 = .ok a6 → f a1 a2 a3 a4 a5 a6 = .ok r → P) : P :=
  ebind3 h fun a1 a2 a3 h1 h2 h3 h => ebind3 h fun a4 a5 a6 h4 h5 h6 hf => k a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6 hf

theorem eite {ε α : Type} {c : Bool} {e : ε} {f : Unit → Except ε α} {r : α} {P : Prop}
    (h : (if c = true then throw e >>= f else f ()) = .ok r) (k : c = false → f () = .ok r → P) : P := by
  cases c with | true => cases h | false => exact k rfl h

theorem eite_ {ε α : Type} {c : Bool} {e : ε} {f : Unit → Except ε α} {r : α} {P : Prop}
    (h : (if c = true then throw e >>= f else f ()) = .ok r) (k : f () = .ok r → P) : P := by
  cases c with | true => cases h | false => exact k h

theorem eiteProp_ {ε α : Type} {p : Prop} [Decidable p] {e : ε} {f : Unit → Except ε α} {r : α} {P : Prop}
    (h : (if p then throw e >>= f else f ()) = .ok r) (k : f () = .ok r → P) : P := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h; cases h
  · simp only [hp, ↓reduceIte] at h; exact k h

theorem eite_branch {ε α : Type} {c : Bool} {t e : Except ε α} {r : α} {P : Prop}
    (h : (if c = true then t else e) = .ok r) (ht : t = .ok r → P) (he : e = .ok r → P) : P := by
  cases c with | true => exact ht h | false => exact he h

theorem eiteProp_branch {ε α : Type} {p : Prop} [Decidable p] {t e : Except ε α} {r : α} {P : Prop}
    (h : (if p then t else e) = .ok r) (ht : t = .ok r → P) (he : e = .ok r → P) : P := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h; exact ht h
  · simp only [hp, ↓reduceIte] at h; exact he h

theorem eiteT {ε α : Type} {c : Bool} {t e : Except ε α} {r : α} {P : Prop}
    (hc : c = true) (h : (if c = true then t else e) = .ok r) (k : t = .ok r → P) : P := by
  rw [hc] at h; exact k h

theorem eiteF {ε α : Type} {c : Bool} {t e : Except ε α} {r : α} {P : Prop}
    (hc : c = false) (h : (if c = true then t else e) = .ok r) (k : e = .ok r → P) : P := by
  rw [hc] at h; exact k h

theorem except_throw_cps {ε α β : Type} {e : ε} {k : α → Except ε β} {r : β} {P : Prop} :
    (throw e >>= k) = .ok r → P :=
  fun h => nomatch h

theorem except_ite_throw_jp {ε β : Type} {c : Bool} {e : ε}
    {k : Unit → Except ε β} {r : β} {P : Prop}
    (hk : c = false → k () = .ok r → P) :
    (have __do_jp := k; if c = true then (throw e : Except ε Unit) >>= __do_jp else __do_jp ()) = .ok r → P := by
  cases c with | true => exact except_throw_cps | false => exact hk rfl

theorem except_ite_prop_throw_jp {ε β : Type} {p : Prop} [Decidable p] {e : ε}
    {k : Unit → Except ε β} {r : β} {P : Prop}
    (hk : ¬ p → k () = .ok r → P) :
    (have __do_jp := k; if p then (throw e : Except ε Unit) >>= __do_jp else __do_jp ()) = .ok r → P := by
  intro h
  by_cases hp : p
  · rw [ite_eq_left hp] at h; cases h
  · rw [ite_eq_right hp] at h; exact hk hp h

theorem except_bind_cps {ε α β : Type} {m : Except ε α}
    {k : α → Except ε β} {r : β} {P : Prop}
    (hk : ∀ a, m = .ok a → k a = .ok r → P) :
    (m >>= k) = .ok r → P := by
  cases m with | error _ => exact fun h => nomatch h | ok a => exact hk a rfl

theorem except_have_eq {α β : Type} {a : α} {f : α → β} {r : β}
    (h : f a = r) : (have x := a; f x) = r := h

theorem except_ite_throw_false_eq {ε β : Type} {c : Bool} {e : ε}
    {k : Unit → Except ε β} {r : Except ε β}
    (hc : c = false) (hk : k () = r) :
    (have __do_jp := k; if c = true then (throw e : Except ε Unit) >>= __do_jp else __do_jp ()) = r := by
  rw [hc]; exact hk

theorem except_bind_ok_r {ε α β : Type} {m : Except ε α} {a : α}
    {k : α → Except ε β} {r : Except ε β} (hm : m = .ok a) (hk : k a = r) :
    (m >>= k) = r := by
  rw [hm]; exact hk

theorem jp_ite_false {ε α : Type} {c : Bool} {e : ε} {k : Except ε α}
    (hc : c = false) :
    (have __do_jp := fun (_ : Unit) => k; if c = true then (throw e >>= __do_jp) else __do_jp ()) = k := by
  subst hc; rfl

theorem forIn_list_except_yield {ε α : Type} {f : α → Except ε (ForInStep Unit)}
    (hYield : ∀ x s, f x = .ok s → s = .yield ()) :
    ∀ (l : List α),
      forIn (m := Except ε) l () (fun x _ => f x) = .ok () →
      ∀ x ∈ l, f x = .ok (.yield ()) := by
  intro l
  induction l with
  | nil => intro _ _ hm; cases hm
  | cons a rest ih =>
    intro h x hm
    rw [List.forIn_cons] at h
    obtain ⟨step, hFa, hRest⟩ := except_bind_ok h
    obtain rfl := hYield a step hFa
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hFa
    · exact ih hRest x hm'

theorem forIn_list_except_unit {ε α : Type} {f : α → Except ε Unit} {l : List α}
    (h : forIn (m := Except ε) l () (fun x _ => f x >>= fun _ => pure (.yield ())) = .ok ()) :
    ∀ x ∈ l, f x = .ok () := by
  intro x hx
  have hY := forIn_list_except_yield (f := fun a => f a >>= fun _ => pure (.yield ()))
    (fun _ _ hs => by obtain ⟨_, _, hp⟩ := except_bind_ok hs; exact (except_pure_ok hp).symm)
    l h x hx
  obtain ⟨_, hfx, _⟩ := except_bind_ok hY; exact hfx

-- ============================================================================
-- 4. Zero-omega Nat Arithmetic Helpers
-- ============================================================================

theorem mul_add_lt_mul {a b c d : Nat} (ha : a < c) (hb : b < d) : a * d + b < c * d :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right d ha)

theorem mul_add_div {a b c : Nat} (hc : c < b) : (a * b + c) / b = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hc),
    Nat.div_eq_of_lt hc, Nat.zero_add]

theorem mul_add_mod {a b c : Nat} (hc : c < b) : (a * b + c) % b = c := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

theorem mul_mod_zero_of_right {a b d : Nat} (h : b % d = 0) : (a * b) % d = 0 := by
  rw [Nat.mul_mod, h, Nat.mul_zero, Nat.zero_mod]

theorem add_mod_zero_of_both {a b d : Nat} (ha : a % d = 0) (hb : b % d = 0) : (a + b) % d = 0 := by
  rw [Nat.add_mod, ha, hb, Nat.add_zero, Nat.zero_mod]

theorem mul_eq_of_eq_one_or_eq {x d a b : Nat} (hx : x < d) (h : d = 1 ∨ a = b) : x * a = x * b := by
  rcases h with rfl | rfl
  · rw [Nat.lt_one_iff.mp hx, Nat.zero_mul, Nat.zero_mul]
  · rfl

theorem pred_mul_eq_of_eq_one_or_eq {d a b : Nat} (h : d = 1 ∨ a = b) : (d - 1) * a = (d - 1) * b := by
  rcases h with rfl | rfl
  · rw [Nat.sub_self, Nat.zero_mul, Nat.zero_mul]
  · rfl

theorem pred_mul_add {a s : Nat} (ha : 0 < a) : (a - 1) * s + s = a * s := by
  cases a with | zero => exact absurd ha (Nat.lt_irrefl 0) | succ _ => rw [Nat.add_sub_cancel, Nat.succ_mul]

theorem add_pred_mul {a s : Nat} (ha : 0 < a) : s + (a - 1) * s = a * s :=
  Nat.add_comm s _ ▸ pred_mul_add ha

theorem div_lt_div_of_lt_dvd {a b m : Nat} (hlt : a < b) (hdvd : b % m = 0) : a / m < b / m :=
  Nat.lt_of_mul_lt_mul_left (a := m) <|
    Nat.lt_of_le_of_lt (Nat.mul_div_le a m)
      (by rw [← Nat.add_zero (m * (b / m)), ← hdvd, Nat.div_add_mod]; exact hlt)

theorem compare_map_of_mono {α β : Type} [Ord α] [Ord β]
    [Std.OrientedOrd α] [Std.OrientedOrd β] [Std.LawfulEqOrd α] [Std.ReflOrd β]
    {f : α → β} {a b : α}
    (hMono : ∀ {x y : α}, compare x y = .lt → compare (f x) (f y) = .lt) :
    compare (f a) (f b) = compare a b := by
  cases h : compare a b
  · exact hMono h
  · rw [Std.LawfulEqCmp.eq_of_compare h]; exact Std.ReflCmp.compare_self
  · exact Std.OrientedCmp.gt_iff_lt.mpr (hMono (Std.OrientedCmp.gt_iff_lt.mp h))

-- ============================================================================
-- 5. List / Array Helpers
-- ============================================================================

theorem mem_map_filter_iff {α β : Type} {xs : List α} {p : α → Bool} {f : α → β} {y : β} :
    y ∈ (xs.filter p).map f ↔ ∃ x ∈ xs, p x = true ∧ f x = y :=
  ⟨fun h => (List.mem_map.mp h).elim fun x hx => (List.mem_filter.mp hx.1).elim fun hxs hpx => ⟨x, hxs, hpx, hx.2⟩,
   fun h => h.elim fun x hx => List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx.1, hx.2.1⟩, hx.2.2⟩⟩

theorem mem_map_map_filter_iff {α β γ : Type} {xs : List α} {p : α → Bool}
    {f : α → β} {g : β → γ} {z : γ} :
    z ∈ ((xs.filter p).map f).map g ↔ ∃ x ∈ xs, p x = true ∧ g (f x) = z :=
  ⟨fun h => (List.mem_map.mp h).elim fun _ hy => (mem_map_filter_iff.mp hy.1).elim fun x hx => ⟨x, hx.1, hx.2.1, hx.2.2 ▸ hy.2⟩,
   fun h => h.elim fun x hx => List.mem_map.mpr ⟨f x, mem_map_filter_iff.mpr ⟨x, hx.1, hx.2.1, rfl⟩, hx.2.2⟩⟩

theorem list_foldl_congr {α β : Type} {f g : β → α → β} :
    ∀ {xs : List α} {init : β},
      (∀ acc, ∀ x ∈ xs, f acc x = g acc x) → xs.foldl f init = xs.foldl g init := by
  intro xs
  induction xs with
  | nil => intro _ _; rfl
  | cons x rest ih =>
    intro init h
    simp only [List.foldl_cons, h init x (List.mem_cons_self ..)]
    exact ih fun acc y hy => h acc y (List.mem_cons_of_mem _ hy)

theorem array_foldl_congr {α β : Type} {f g : β → α → β} {arr : Array α} {init : β}
    (h : ∀ acc, ∀ x ∈ arr.toList, f acc x = g acc x) : arr.foldl f init = arr.foldl g init := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]; exact list_foldl_congr h

theorem array_extract_getD {α : Type} (a : Array α) (start stop i : Nat) (d : α)
    (hStop : stop ≤ a.size) (hi : i < stop - start) :
    (a.extract start stop).getD i d = a.getD (start + i) d := by
  have hsz : (a.extract start stop).size = stop - start := by rw [Array.size_extract, Nat.min_eq_left hStop]
  have hlt : i < (a.extract start stop).size := hsz ▸ hi
  have hlt2 : start + i < a.size := Nat.lt_of_lt_of_le (Nat.add_lt_of_lt_sub' hi) hStop
  simp only [Array.getD, hlt, hlt2, ↓reduceDIte]; exact Array.getElem_extract hlt

theorem array_replicate_getD {α : Type} (n : Nat) (v : α) (i : Nat) :
    (Array.replicate n v).getD i v = v := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  by_cases hi : i < n <;> simp only [hi, ↓reduceIte, Option.getD_some, Option.getD_none]

theorem array_eq_singleton_of_size_one {α : Type} {a : Array α} {x : α}
    (hSz : a.size = 1) (h0 : a[0]? = some x) : a = #[x] := by
  cases a with | mk l => cases l with
    | nil => cases hSz
    | cons _ tl => cases tl with
      | nil => exact congrArg Array.mk (congrArg (· :: []) (Option.some.inj h0))
      | cons _ _ => cases hSz

theorem list_nodup_getElem_inj {α : Type} {l : List α} (hnd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  have hpw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hnd)
  rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd heq (hpw i j hi hj hlt)
  · rfl
  · exact absurd heq.symm (hpw j i hj hi hgt)

theorem list_split_at {α : Type} {l : List α} {j : Nat} (hj : j < l.length) :
    l = l.take j ++ [l[j]] ++ l.drop (j + 1) := by
  rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hj, List.take_append_drop]

theorem list_foldl_ge_init {α : Type} (step : Nat → α → Nat)
    (hStep : ∀ acc x, acc ≤ step acc x) (xs : List α) (init : Nat) :
    init ≤ xs.foldl step init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons x rest ih => exact Nat.le_trans (hStep init x) (ih _)

theorem list_foldl_ge_of_mem {α : Type} (step : Nat → α → Nat)
    (hMono : ∀ acc x, acc ≤ step acc x) {xs : List α} {y : α} {b : Nat}
    (hy : y ∈ xs) (hb : ∀ acc, b ≤ step acc y) (init : Nat) :
    b ≤ xs.foldl step init := by
  induction xs generalizing init with
  | nil => cases hy
  | cons x rest ih =>
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact Nat.le_trans (hb init) (list_foldl_ge_init step hMono rest _)
    · exact ih hmem _

theorem list_foldl_max_ge_init {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    init ≤ xs.foldl (fun a x => max a (f x)) init :=
  list_foldl_ge_init _ (fun _ _ => Nat.le_max_left _ _) xs init

theorem list_foldl_max_ge_mem {α : Type} (f : α → Nat) (xs : List α) (init : Nat)
    {x : α} (hx : x ∈ xs) : f x ≤ xs.foldl (fun a y => max a (f y)) init :=
  list_foldl_ge_of_mem (fun a y => max a (f y))
    (fun _ _ => Nat.le_max_left _ _) hx (fun _ => Nat.le_max_right _ _) init

theorem foldl_min_preserves {P : Nat → Prop} {xs : List Nat} {init : Nat}
    (hinit : P init) (hxs : ∀ x ∈ xs, P x) : P (xs.foldl min init) := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons hd tl ih =>
    refine ih ?_ (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
    by_cases h : init ≤ hd
    · rwa [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (Nat.le_of_not_le h)]; exact hxs hd List.mem_cons_self

-- ============================================================================
-- 6. Pure Nat / UInt16 Bit Helpers
-- ============================================================================

theorem u16_eq_of_toNat {a b : UInt16} (h : a.toNat = b.toNat) : a = b :=
  UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

theorem nat_toUInt16_toNat (n : Nat) : n.toUInt16.toNat = n % 65536 :=
  UInt16.toNat_ofNat

theorem nat_testBit_add_two_pow_mul {a b k : Nat} (ha : a < 2 ^ k) (i : Nat) :
    (a + 2 ^ k * b).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hi : i < k
  · simp only [hi, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
      rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.sub_pos_of_lt hi),
        ← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hi)]
    have hmul : 2 ^ k * b = (2 * (2 ^ (k - i - 1) * b)) * 2 ^ i := by
      rw [hpow]; simp only [Nat.mul_comm, Nat.mul_left_comm]
    rw [hmul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), Nat.add_mul_mod_self_left]
  · simp only [hi, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_not_lt hi)]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ k) b,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, Nat.zero_add]

end Vane.Proofs.ProofHelpers
