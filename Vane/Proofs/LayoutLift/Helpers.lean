module

public import Vane.IR.Passes.LayoutLift
import Vane.Proofs.ProofHelpers
public import Vane.Spec.DagAneDesc

public section

/-!
# Array / `vidMap` / Transpose Helpers (`Vane.Proofs.LayoutLift.Helpers`)

`vidMapGet`/`vidMapSet`, `maxVidInGraph`, and `transposeFp162D` lemmas.
Split from `Vane.Proofs.LayoutLift`.
-/

namespace Vane.Proofs

open Vane.IR
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

theorem vidMapSet_size {α : Type} (m : Array (Option α)) (v : ValueId) (x : α) :
    (vidMapSet m v x).size = m.size := by
  simp [vidMapSet]

theorem vidMapGet_set_eq {α : Type} (m : Array (Option α)) (v : ValueId) (x : α)
    (hv : v < m.size) :
    vidMapGet (vidMapSet m v x) v = some x := by
  unfold vidMapGet vidMapSet
  simp [hv]

theorem vidMapGet_set_ne {α : Type} (m : Array (Option α)) (v u : ValueId) (x : α)
    (hne : u ≠ v) :
    vidMapGet (vidMapSet m v x) u = vidMapGet m u := by
  unfold vidMapGet vidMapSet
  by_cases hu : u < m.size
  · simp [hu, hne.symm]
  · simp [hu]

theorem vidMapGet_replicate_none {α : Type} (n : Nat) (v : ValueId) :
    vidMapGet (Array.replicate n (none : Option α)) v = none := by
  unfold vidMapGet
  split <;> simp

theorem array_foldl_max_ge_init {α : Type} (f : α → Nat) (a : Array α) (init : Nat) :
    init ≤ a.foldl (fun acc x => max acc (f x)) init := by
  rw [← Array.foldl_toList]
  exact list_foldl_max_ge_init f a.toList init

theorem array_foldl_max_ge_mem {α : Type} (f : α → Nat) (a : Array α) (init : Nat)
    {x : α} (hx : x ∈ a.toList) :
    f x ≤ a.foldl (fun acc y => max acc (f y)) init := by
  rw [← Array.foldl_toList]
  exact list_foldl_max_ge_mem f a.toList init hx

theorem maxVidInGraph_gt_of_mem_allDefinedIds (g : SSAGraph CoreOp) {v : ValueId}
    (hv : v ∈ g.allDefinedIds) : v < maxVidInGraph g := by
  unfold maxVidInGraph
  unfold SSAGraph.allDefinedIds SSAGraph.inputIds at hv
  have hNodesStep : ∀ (nds : List (IRNode CoreOp)) (init : Nat),
      init ≤ nds.foldl (fun acc nd => nd.outputs.foldl (fun acc2 o => max acc2 (o.1 + 1)) acc) init := by
    intro nds
    induction nds with
    | nil => intro init; exact Nat.le_refl _
    | cons nd rest ih =>
      intro init
      exact Nat.le_trans (array_foldl_max_ge_init (fun o : ValueId × TensorType => o.1 + 1) nd.outputs init) (ih _)
  have hNodesMem : ∀ (nds : List (IRNode CoreOp)) (init : Nat) (nd : IRNode CoreOp) (o : ValueId × TensorType),
      nd ∈ nds → o ∈ nd.outputs.toList →
      o.1 + 1 ≤ nds.foldl (fun acc nd => nd.outputs.foldl (fun acc2 o => max acc2 (o.1 + 1)) acc) init := by
    intro nds
    induction nds with
    | nil => intro _ _ _ h; cases h
    | cons hd tl ih =>
      intro init nd o hnd ho
      rcases List.mem_cons.mp hnd with rfl | htl
      · exact Nat.le_trans (array_foldl_max_ge_mem (fun o : ValueId × TensorType => o.1 + 1) nd.outputs init ho)
          (hNodesStep tl _)
      · exact ih _ nd o htl ho
  rw [← Array.foldl_toList]
  rcases List.mem_append.mp hv with hIn | hNd
  · obtain ⟨e, heMem, rfl⟩ := List.mem_map.mp hIn
    have h1 := array_foldl_max_ge_mem (fun e : ValueId × String × TensorType => e.1 + 1) g.inputs 0 heMem
    exact Nat.le_trans h1 (hNodesStep g.nodes.toList _)
  · obtain ⟨nd, hndMem, hvOut⟩ := List.mem_flatMap.mp hNd
    obtain ⟨o, hoMem, rfl⟩ := List.mem_map.mp hvOut
    exact hNodesMem g.nodes.toList _ nd o hndMem hoMem

theorem byteArray_getBang_eq (bs : ByteArray) (i : Nat) (hi : i < bs.size) :
    bs.get! i = bs[i]'hi := by
  change bs.data[i]! = bs.data[i]'hi
  exact getElem!_pos bs.data i hi

theorem array_getD_of_lt {α : Type} (a : Array α) (i : Nat) (d : α) (hi : i < a.size) :
    a.getD i d = a[i]'hi := by
  simp [Array.getD, hi]

theorem transposeFp162D_size (bs : ByteArray) (rows cols : Nat)
    (hr : 0 < rows) (hc : 0 < cols) (hsz : bs.size = 2 * (rows * cols)) :
    (transposeFp162D bs rows cols).size = 2 * (cols * rows) := by
  unfold transposeFp162D
  have hCond : (rows == 0 || cols == 0 || bs.size != 2 * (rows * cols)) = false := by
    simp [Nat.ne_of_gt hr, Nat.ne_of_gt hc, hsz]
  rw [hCond]
  simp [ByteArray.size]

theorem f16BytesToWords_transposeFp162D (bs : ByteArray) (rows cols : Nat)
    (hr : 0 < rows) (hc : 0 < cols) (hsz : bs.size = 2 * (rows * cols))
    (co ci : Nat) (hco : co < cols) (hci : ci < rows) :
    (f16BytesToWords (transposeFp162D bs rows cols)).getD (co * rows + ci) 0x0000 =
    (f16BytesToWords bs).getD (ci * cols + co) 0x0000 := by
  have hDstSz : (transposeFp162D bs rows cols).size = 2 * (cols * rows) :=
    transposeFp162D_size bs rows cols hr hc hsz
  have hDstMul : co * rows + ci < cols * rows := mul_add_lt_mul hco hci
  have hSrcMul : ci * cols + co < rows * cols := mul_add_lt_mul hci hco
  have hDstIdx : co * rows + ci < (f16BytesToWords (transposeFp162D bs rows cols)).size := by
    simp only [f16BytesToWords, Array.size_ofFn, hDstSz]; omega
  have hSrcIdx : ci * cols + co < (f16BytesToWords bs).size := by
    simp only [f16BytesToWords, Array.size_ofFn, hsz]; omega
  rw [array_getD_of_lt _ _ _ hDstIdx, array_getD_of_lt _ _ _ hSrcIdx]
  simp only [f16BytesToWords, Array.getElem_ofFn]
  have hCond : (rows == 0 || cols == 0 || bs.size != 2 * (rows * cols)) = false := by
    simp [Nat.ne_of_gt hr, Nat.ne_of_gt hc, hsz]
  have hB0Dst : 2 * (co * rows + ci) < (transposeFp162D bs rows cols).size := by omega
  have hB1Dst : 2 * (co * rows + ci) + 1 < (transposeFp162D bs rows cols).size := by omega
  have hB0Src : 2 * (ci * cols + co) < bs.size := by omega
  have hB1Src : 2 * (ci * cols + co) + 1 < bs.size := by omega
  have hByte0 : (transposeFp162D bs rows cols)[2 * (co * rows + ci)]'hB0Dst =
      bs[2 * (ci * cols + co)]'hB0Src := by
    change (transposeFp162D bs rows cols).data[2 * (co * rows + ci)]'hB0Dst = bs[2 * (ci * cols + co)]'hB0Src
    simp only [transposeFp162D, hCond, Bool.false_eq_true, ↓reduceIte, Array.getElem_ofFn]
    have hDiv : (2 * (co * rows + ci)) / 2 = co * rows + ci := by omega
    have hMod : (2 * (co * rows + ci)) % 2 = 0 := by omega
    rw [hDiv, hMod, mul_add_div hci, mul_add_mod hci, Nat.add_zero]
    exact byteArray_getBang_eq bs _ hB0Src
  have hByte1 : (transposeFp162D bs rows cols)[2 * (co * rows + ci) + 1]'hB1Dst =
      bs[2 * (ci * cols + co) + 1]'hB1Src := by
    change (transposeFp162D bs rows cols).data[2 * (co * rows + ci) + 1]'hB1Dst = bs[2 * (ci * cols + co) + 1]'hB1Src
    simp only [transposeFp162D, hCond, Bool.false_eq_true, ↓reduceIte, Array.getElem_ofFn]
    have hDiv : (2 * (co * rows + ci) + 1) / 2 = co * rows + ci := by omega
    have hMod : (2 * (co * rows + ci) + 1) % 2 = 1 := by omega
    rw [hDiv, hMod, mul_add_div hci, mul_add_mod hci]
    exact byteArray_getBang_eq bs _ hB1Src
  rw [hByte0, hByte1]

theorem f16BytesToWords_append_left (a b : ByteArray) (na nb i : Nat)
    (ha : a.size = 2 * na) (hb : b.size = 2 * nb) (hi : i < na) :
    (f16BytesToWords (a ++ b)).getD i 0x0000 = (f16BytesToWords a).getD i 0x0000 := by
  have hSz : (a ++ b).size = 2 * (na + nb) := by rw [ByteArray.size_append, ha, hb]; omega
  rw [array_getD_of_lt _ _ _ (by simp [f16BytesToWords, hSz]; omega),
      array_getD_of_lt _ _ _ (by simp [f16BytesToWords, ha]; omega)]
  simp only [f16BytesToWords, Array.getElem_ofFn]
  rw [ByteArray.getElem_append_left (by omega : 2 * i < a.size),
      ByteArray.getElem_append_left (by omega : 2 * i + 1 < a.size)]

theorem f16BytesToWords_append_right (a b : ByteArray) (na nb i : Nat)
    (ha : a.size = 2 * na) (hb : b.size = 2 * nb) (hi : i < nb) :
    (f16BytesToWords (a ++ b)).getD (na + i) 0x0000 = (f16BytesToWords b).getD i 0x0000 := by
  have hSz : (a ++ b).size = 2 * (na + nb) := by rw [ByteArray.size_append, ha, hb]; omega
  rw [array_getD_of_lt _ _ _ (by simp [f16BytesToWords, hSz]; omega),
      array_getD_of_lt _ _ _ (by simp [f16BytesToWords, hb]; omega)]
  simp only [f16BytesToWords, Array.getElem_ofFn]
  have h1 : (a ++ b)[2 * (na + i)]'(by omega) = b[2 * i]'(by omega) := by
    rw [ByteArray.getElem_append_right (by omega : a.size ≤ 2 * (na + i))]
    congr 1; omega
  have h2 : (a ++ b)[2 * (na + i) + 1]'(by omega) = b[2 * i + 1]'(by omega) := by
    rw [ByteArray.getElem_append_right (by omega : a.size ≤ 2 * (na + i) + 1)]
    congr 1; omega
  rw [h1, h2]

theorem f16BytesToWords_extract_zero (bs : ByteArray) (k i : Nat)
    (hk : 2 * k ≤ bs.size) (hi : i < k) :
    (f16BytesToWords (bs.extract 0 (2 * k))).getD i 0x0000 = (f16BytesToWords bs).getD i 0x0000 := by
  have hSz : (bs.extract 0 (2 * k)).size = 2 * k := by
    rw [ByteArray.size_extract, Nat.min_eq_left hk]; omega
  rw [array_getD_of_lt _ _ _ (by simp [f16BytesToWords, hSz]; omega),
      array_getD_of_lt _ _ _ (by simp [f16BytesToWords]; omega)]
  simp only [f16BytesToWords, Array.getElem_ofFn]
  have h1 : (bs.extract 0 (2 * k))[2 * i]'(by omega) = bs[2 * i]'(by omega) := by
    rw [ByteArray.getElem_extract (by omega)]; simp
  have h2 : (bs.extract 0 (2 * k))[2 * i + 1]'(by omega) = bs[2 * i + 1]'(by omega) := by
    rw [ByteArray.getElem_extract (by omega)]; simp
  rw [h1, h2]

end Vane.Proofs
