module

public import Vane.Proofs.Elf.Core.Decode
public import Vane.Proofs.Elf.Core.Plan
import Vane.Proofs.Elf.Core.StepComb

public section

/-!
# Balanced Binary Instruction Tree & Code-Slice Fetch Witnesses (`Vane.Proofs.Elf.Core.CodeTree`)

Provides pure-Lean `O(log K)` structural instruction-table lookup and single-call slice fetch
witnesses shared across `Server/*`, `Spatial/*`, and `Llm/*`:
1. `CodeTree`: balanced binary tree (`empty`, `leaf`, `chunk`, `branch`) with structural
   `@CodeTree.rec` lookup (`CodeTree.lookup?`, `CodeTree.lookupD`), balanced builder
   (`CodeTree.ofList`), and list-indexing soundness (`CodeTree.lookupD_eq_getElem`).
2. `CodeSliceLoaded` + `sliceInstrs` / `codeSliceLoaded_sliceInstrs`: contiguous decoded-code
   slice predicate with `KeepsFrozen` preservation (`CodeSliceLoaded.of_keepsFrozen`) and
   head/tail decomposition for straight-line block stepping.
3. `checkFetchTable` + `fetch_table_of_check`: single `rfl`-checked discharge for arbitrary
   `∀ k < n, fetchMem m (pcAt (pcFn k)) = some (expected k)` subroutine fetch witnesses,
   eliminating bespoke multi-arm `match k` boilerplate.
-/

namespace Vane.Proofs.Elf.Core.CodeTree

open AsmCore
open Arm64
open Vane.Elf
open Vane.Elf.AArch64
open Vane.Spec.VaneMachine
open Vane.Proofs.Elf.Decode
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.Core.StepComb

-- ============================================================================
-- 1. Balanced Binary Instruction Tree (`CodeTree`)
-- ============================================================================

/-- Balanced binary tree of assembled `AsmInstr` entries storing left-subtree sizes at
    internal `branch` nodes for `O(log K)` structural lookup without `brecOn`. -/
inductive CodeTree where
  | empty : CodeTree
  | leaf (ins : AsmInstr) : CodeTree
  | chunk (insns : List AsmInstr) : CodeTree
  | branch (leftLen : Nat) (l r : CodeTree) : CodeTree
  deriving Repr, DecidableEq

/-- Flatten a `CodeTree` to its instruction list. -/
@[expose] def CodeTree.toList : CodeTree → List AsmInstr
  | .empty => []
  | .leaf ins => [ins]
  | .chunk insns => insns
  | .branch _ l r => l.toList ++ r.toList

/-- `O(log K)` structural instruction lookup into a `CodeTree`. -/
@[expose] def CodeTree.lookup? : CodeTree → Nat → Option AsmInstr
  | .empty, _ => none
  | .leaf ins, idx => if idx == 0 then some ins else none
  | .chunk insns, idx => insns[idx]?
  | .branch leftLen l r, idx =>
    if idx < leftLen then l.lookup? idx else r.lookup? (idx - leftLen)

/-- Defaulting `O(log K)` lookup into a `CodeTree`. -/
@[expose] def CodeTree.lookupD (t : CodeTree) (idx : Nat) (d : AsmInstr := .svc0) : AsmInstr :=
  (t.lookup? idx).getD d

/-- Well-formedness invariant: every `branch leftLen l r` caches `leftLen = l.toList.length`. -/
@[expose] def CodeTree.WellFormed : CodeTree → Prop
  | .empty => True
  | .leaf _ => True
  | .chunk _ => True
  | .branch leftLen l r => leftLen = l.toList.length ∧ l.WellFormed ∧ r.WellFormed

/-- Balanced `CodeTree` builder from an arbitrary instruction list (`fuel` defaults to `xs.length`). -/
@[expose] def CodeTree.ofList (xs : List AsmInstr) (fuel : Nat := xs.length) : CodeTree :=
  match fuel, xs with
  | _, [] => .empty
  | _, [ins] => .leaf ins
  | 0, xs => .chunk xs
  | fuel + 1, xs =>
    let mid := xs.length / 2
    .branch mid (CodeTree.ofList (xs.take mid) fuel) (CodeTree.ofList (xs.drop mid) fuel)

theorem CodeTree.ofList_toList (xs : List AsmInstr) (fuel : Nat := xs.length) :
    (CodeTree.ofList xs fuel).toList = xs := by
  induction fuel generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons x rest =>
      cases rest with
      | nil => rfl
      | cons _ _ => rfl
  | succ fuel ih =>
    cases xs with
    | nil => rfl
    | cons x rest =>
      cases rest with
      | nil => rfl
      | cons y ys =>
        simp only [CodeTree.ofList, CodeTree.toList, ih, List.take_append_drop]

theorem CodeTree.ofList_wf (xs : List AsmInstr) (fuel : Nat := xs.length) :
    (CodeTree.ofList xs fuel).WellFormed := by
  induction fuel generalizing xs with
  | zero =>
    cases xs with
    | nil => trivial
    | cons x rest =>
      cases rest with
      | nil => trivial
      | cons _ _ => trivial
  | succ fuel ih =>
    cases xs with
    | nil => trivial
    | cons x rest =>
      cases rest with
      | nil => trivial
      | cons y ys =>
        simp only [CodeTree.ofList, CodeTree.WellFormed, CodeTree.ofList_toList, List.length_take]
        exact ⟨by omega, ih _, ih _⟩

private theorem lookup?_eq_getElem? (t : CodeTree) (hwf : t.WellFormed) (idx : Nat) :
    t.lookup? idx = t.toList[idx]? := by
  induction t generalizing idx with
  | empty => rfl
  | leaf ins =>
    cases idx with
    | zero => rfl
    | succ _ => rfl
  | chunk insns => rfl
  | branch leftLen l r ihl ihr =>
    rcases hwf with ⟨hlen, hwl, hwr⟩
    simp only [CodeTree.lookup?, CodeTree.toList]
    by_cases hlt : idx < leftLen
    · simp only [hlt, ↓reduceIte, ihl hwl]
      rw [List.getElem?_append_left (by omega)]
    · simp only [hlt, ↓reduceIte, ihr hwr]
      rw [List.getElem?_append_right (by omega), ← hlen]

/-- Soundness of `CodeTree.lookupD` against list indexing `t.toList[idx]`. -/
theorem CodeTree.lookupD_eq_getElem {t : CodeTree} (hwf : t.WellFormed)
    (idx : Nat) (h : idx < t.toList.length) (d : AsmInstr := .svc0) :
    t.toList[idx]'h = t.lookupD idx d := by
  unfold CodeTree.lookupD
  rw [lookup?_eq_getElem? t hwf idx, List.getElem?_eq_getElem h]
  rfl

-- ============================================================================
-- 2. `CodeSliceLoaded` Contiguous Instruction-Slice Predicate
-- ============================================================================

/-- Memory `m` holds the decoded instruction sequence `insns` starting at `pcAt baseIdx`. -/
@[expose] def CodeSliceLoaded (m : Arm64.Memory) (baseIdx : Nat) (insns : List AsmInstr) : Prop :=
  ∀ (k : Nat) (hk : k < insns.length),
    baseCpuProgram.fetchMem m (pcAt (baseIdx + k)) = some (asmInstrToArm64 (insns[k]'hk))

/-- Materialize `len` consecutive instructions `[instrAt baseIdx, ..., instrAt (baseIdx + len - 1)]`. -/
@[expose] def sliceInstrs (instrAt : Nat → AsmInstr) (baseIdx : Nat) : Nat → List AsmInstr
  | 0 => []
  | n + 1 => instrAt baseIdx :: sliceInstrs instrAt (baseIdx + 1) n

theorem sliceInstrs_length (instrAt : Nat → AsmInstr) (baseIdx len : Nat) :
    (sliceInstrs instrAt baseIdx len).length = len := by
  induction len generalizing baseIdx with
  | zero => rfl
  | succ n ih => simp only [sliceInstrs, List.length_cons, ih]

private theorem sliceInstrs_getElem (instrAt : Nat → AsmInstr) (baseIdx len k : Nat)
    (hk : k < (sliceInstrs instrAt baseIdx len).length) :
    (sliceInstrs instrAt baseIdx len)[k]'hk = instrAt (baseIdx + k) := by
  induction len generalizing baseIdx k with
  | zero => simp [sliceInstrs] at hk
  | succ n ih =>
    cases k with
    | zero => simp [sliceInstrs]
    | succ k' =>
      simp only [sliceInstrs, List.getElem_cons_succ]
      rw [ih (baseIdx + 1) k' (by simpa [sliceInstrs] using hk)]
      congr 1; omega

/-- Bridge from any whole-program `fetch` table to a `CodeSliceLoaded` slice. -/
theorem codeSliceLoaded_sliceInstrs {m : Arm64.Memory} {count : Nat} {instrAt : Nat → AsmInstr}
    (hfetch : ∀ idx < count,
      baseCpuProgram.fetchMem m (pcAt idx) = some (asmInstrToArm64 (instrAt idx)))
    {baseIdx len : Nat} (hbound : baseIdx + len ≤ count) :
    CodeSliceLoaded m baseIdx (sliceInstrs instrAt baseIdx len) := by
  intro k hk
  rw [sliceInstrs_getElem]
  have hk' : k < len := by rwa [sliceInstrs_length] at hk
  exact hfetch (baseIdx + k) (by omega)

theorem CodeSliceLoaded.head_fetch {m : Arm64.Memory} {baseIdx : Nat} {ins : AsmInstr}
    {rest : List AsmInstr} (h : CodeSliceLoaded m baseIdx (ins :: rest)) :
    baseCpuProgram.fetchMem m (pcAt baseIdx) = some (asmInstrToArm64 ins) := by
  simpa using h 0 (Nat.zero_lt_succ _)

theorem CodeSliceLoaded.tail {m : Arm64.Memory} {baseIdx : Nat} {ins : AsmInstr}
    {rest : List AsmInstr} (h : CodeSliceLoaded m baseIdx (ins :: rest)) :
    CodeSliceLoaded m (baseIdx + 1) rest := by
  intro k hk
  have h1 := h (k + 1) (Nat.succ_lt_succ hk)
  have heq : baseIdx + (k + 1) = baseIdx + 1 + k := by omega
  simpa only [heq, List.getElem_cons_succ] using h1

theorem CodeSliceLoaded.of_keepsFrozen {m m' : Arm64.Memory} {baseIdx : Nat} {insns : List AsmInstr}
    (h : CodeSliceLoaded m baseIdx insns)
    (hk : m.KeepsFrozen m')
    (hfr : ∀ k < insns.length, ∀ b < 4, m.Frozen (pcAt (baseIdx + k) + BitVec.ofNat 64 b)) :
    CodeSliceLoaded m' baseIdx insns := by
  intro k hklen
  rw [fetchMem_eq_of_frozen_bytes hk (hfr k hklen)]
  exact h k hklen

-- ============================================================================
-- 3. Single-Call Boolean Table Checker for `*Fetches` Witnesses
-- ============================================================================

/-- Check in one kernel reduction that `∀ k < n, pcFn k < count ∧ asmInstrToArm64 (instrAt (pcFn k)) = expected k`. -/
@[expose] def checkFetchTable (count : Nat) (instrAt : Nat → AsmInstr)
    (pcFn : Nat → Nat) (expected : Nat → Instr) : Nat → Bool
  | 0 => true
  | n + 1 =>
    checkFetchTable count instrAt pcFn expected n &&
      decide (pcFn n < count) &&
      (asmInstrToArm64 (instrAt (pcFn n)) == expected n)

private theorem checkFetchTable_spec (count : Nat) (instrAt : Nat → AsmInstr)
    (pcFn : Nat → Nat) (expected : Nat → Instr) (n : Nat)
    (h : checkFetchTable count instrAt pcFn expected n = true) :
    ∀ k < n, pcFn k < count ∧ asmInstrToArm64 (instrAt (pcFn k)) = expected k := by
  induction n with
  | zero => intro _ hk; omega
  | succ n ih =>
    simp only [checkFetchTable, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    intro k hk
    by_cases hlt : k < n
    · exact ih h.1.1 k hlt
    · have heq : k = n := by omega
      subst heq; exact ⟨h.1.2, h.2⟩

/-- Discharge an entire `n`-entry `*Fetches` witness (contiguous or sparse) in a single `rfl`
    check instead of an `n`-arm `match k` proof term. -/
theorem fetch_table_of_check {m : Arm64.Memory} {count : Nat} {instrAt : Nat → AsmInstr}
    (hfetch : ∀ idx < count,
      baseCpuProgram.fetchMem m (pcAt idx) = some (asmInstrToArm64 (instrAt idx)))
    {n : Nat} {pcFn : Nat → Nat} {expected : Nat → Instr}
    (hchk : checkFetchTable count instrAt pcFn expected n = true) :
    ∀ k < n, baseCpuProgram.fetchMem m (pcAt (pcFn k)) = some (expected k) := by
  intro k hk
  rcases checkFetchTable_spec count instrAt pcFn expected n hchk k hk with ⟨hlt, heq⟩
  rw [hfetch (pcFn k) hlt, heq]

end Vane.Proofs.Elf.Core.CodeTree
