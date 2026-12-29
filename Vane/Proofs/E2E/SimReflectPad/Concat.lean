module

public import Vane.IR.Semantics
import Vane.Proofs.E2E.SimExtendedHelpers.MaterializeCoords
import Vane.Proofs.E2E.SimViewHelpers.SliceConcat

public section

/-!
# Reflect-Pad Concat Lookup Helpers (`Vane.Proofs.E2E.SimReflectPad.Concat`)
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec

theorem concatLookup_unit_rows_ext (ts : List (TensorVal UInt16))
    (hSh : ∀ t ∈ ts, t.shape.getD 2 0 = 1) (idx : Nat) (hIdx : idx < ts.length) :
    concatLookup 2 ts idx = some (ts[idx], 0) := by
  induction ts generalizing idx with
  | nil => simp at hIdx
  | cons t rest ih =>
    have ht1 : t.shape.getD 2 0 = 1 := hSh t (List.mem_cons_self ..)
    unfold concatLookup
    rw [ht1]
    cases idx with
    | zero => simp
    | succ k =>
      have hk : k < rest.length := by simpa using hIdx
      have hNotLt : ¬(k + 1 < 1) := by omega
      simp only [hNotLt, ↓reduceIte, Nat.add_sub_cancel]
      exact ih (fun u hu => hSh u (List.mem_cons_of_mem _ hu)) k hk

theorem concatLookup_skip_unit_rows_ext (ts rest : List (TensorVal UInt16))
    (hSh : ∀ t ∈ ts, t.shape.getD 2 0 = 1) (idx : Nat) (hGe : ts.length ≤ idx) :
    concatLookup 2 (ts ++ rest) idx = concatLookup 2 rest (idx - ts.length) := by
  induction ts generalizing idx with
  | nil => simp
  | cons t tl ih =>
    have ht1 : t.shape.getD 2 0 = 1 := hSh t (List.mem_cons_self ..)
    simp only [List.cons_append]
    unfold concatLookup
    rw [ht1]
    have hNotLt : ¬(idx < 1) := by simp at hGe; omega
    simp only [hNotLt, ↓reduceIte]
    have hGe' : tl.length ≤ idx - 1 := by simp at hGe; omega
    rw [ih (fun u hu => hSh u (List.mem_cons_of_mem _ hu)) (idx - 1) hGe']
    have hSub : idx - 1 - tl.length = idx - (t :: tl).length := by
      simp only [List.length_cons, Nat.sub_sub, Nat.add_comm]
    rw [hSub]; cases rest <;> rfl

theorem concatLookup_prefix_unit_rows_ext (ts rest : List (TensorVal UInt16))
    (hSh : ∀ t ∈ ts, t.shape.getD 2 0 = 1) (idx : Nat) (hLt : idx < ts.length) :
    concatLookup 2 (ts ++ rest) idx = some (ts[idx], 0) := by
  induction ts generalizing idx with
  | nil => simp at hLt
  | cons t tl ih =>
    have ht1 : t.shape.getD 2 0 = 1 := hSh t (List.mem_cons_self ..)
    simp only [List.cons_append]
    unfold concatLookup
    rw [ht1]
    cases idx with
    | zero => simp
    | succ k =>
      have hk : k < tl.length := by simpa using hLt
      have hNotLt : ¬(k + 1 < 1) := by omega
      simp only [hNotLt, ↓reduceIte, Nat.add_sub_cancel]
      exact ih (fun u hu => hSh u (List.mem_cons_of_mem _ hu)) k hk

theorem foldl_unit_rows_ext (ts : List (TensorVal UInt16))
    (hSh : ∀ t ∈ ts, t.shape.getD 2 0 = 1) :
    ts.foldl (fun acc t => acc + t.shape.getD 2 0) 0 = ts.length := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.foldl_cons, Nat.zero_add, hSh t (List.mem_cons_self ..), List.length_cons]
    rw [foldl_add_init_ext, ih (fun u hu => hSh u (List.mem_cons_of_mem _ hu))]
    omega

end Vane.Proofs.E2E
