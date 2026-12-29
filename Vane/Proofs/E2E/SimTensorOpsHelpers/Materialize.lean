module

import Vane.Proofs.E2E.SimTensorOpsHelpers.Const
public import Vane.Proofs.E2E.OnnxCoreSem
import all Vane.Frontend.Lower
import Vane.Proofs.CoreIR
import Vane.Proofs.E2E.SimHelpers.EnvRel
import Vane.Proofs.CoreToHwx.Common.Fp16Lift
public section

/-!
# Constant Materialization (`Vane.Proofs.E2E.SimTensorOpsHelpers.Materialize`)

Constant materialization as activation (`materializeConstAsActivation_sim`) and its split/dup-slice helpers. Split from `Vane.Proofs.E2E.SimTensorOpsHelpers`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Pool
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine

-- ============================================================================
-- Constant Materialization (`materializeConstAsActivation`)
-- ============================================================================

private theorem evalConcat_pair_split_flat (bytes : ByteArray)
    (ax n stride : Nat) (sh0 sh1 outSh : List Nat)
    (hn : 2 ≤ n) (hStride : 0 < stride) (hSz : bytes.size = 2 * (n * stride))
    (hAxLt : ax < sh0.length) (hSh1Len : sh1.length = sh0.length)
    (hPos0 : sh0.all (· > 0) = true) (hPos1 : sh1.all (· > 0) = true)
    (hSh0Ax : sh0.getD ax 0 = 1) (hSh1Ax : sh1.getD ax 0 = n - 1)
    (hCompatAxes : ∀ i < sh0.length, i ≠ ax → sh1.getD i 0 = sh0.getD i 0)
    (hOutSh : ((List.range sh0.length).map fun i => if i == ax then n else sh0.getD i 0) = outSh)
    (hProd0 : shapeProd sh0 = stride) (hProd1 : shapeProd sh1 = (n - 1) * stride)
    (hProdOut : shapeProd outSh = n * stride)
    (hCoordAx : ∀ i, i < n * stride → (unflatten outSh i).getD ax 0 = i / stride)
    (hFl0 : ∀ i, i < stride →
      flatIndex sh0 ((List.range sh0.length).map fun j =>
        if j == ax then 0 else (unflatten outSh i).getD j 0) = i)
    (hFl1 : ∀ i, stride ≤ i → i < n * stride →
      flatIndex sh1 ((List.range sh0.length).map fun j =>
        if j == ax then i / stride - 1 else (unflatten outSh i).getD j 0) = i - stride) :
    let mid := 2 * stride
    let t0 : TensorVal UInt16 := {
      shape := sh0
      data := fun idx => (f16BytesToWords (bytes.extract 0 mid)).getD idx.val 0x0000
    }
    let t1 : TensorVal UInt16 := {
      shape := sh1
      data := fun idx => (f16BytesToWords (bytes.extract mid bytes.size)).getD idx.val 0x0000
    }
    let tFull : TensorVal UInt16 := {
      shape := outSh
      data := fun idx => (f16BytesToWords bytes).getD idx.val 0x0000
    }
    evalConcat ax [t0, t1] = some tFull := by
  intro mid t0 t1 tFull
  have hN0Pos : 0 < shapeProd t0.shape := by rw [show t0.shape = sh0 from rfl, hProd0]; exact hStride
  have hCompat : ([t0, t1].all fun t =>
      t.shape.length == t0.shape.length && t.shape.all (· > 0) &&
      (List.range t0.shape.length).all fun i => i == ax || t.shape.getD i 0 == t0.shape.getD i 0) = true := by
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      show t0.shape = sh0 from rfl, show t1.shape = sh1 from rfl]
    refine ⟨⟨⟨beq_self_eq_true _, hPos0⟩, List.all_eq_true.mpr fun i _ => by simp⟩,
      ⟨⟨beq_iff_eq.mpr hSh1Len, hPos1⟩, List.all_eq_true.mpr fun i hi => ?_⟩⟩
    by_cases hEq : i = ax
    · simp [hEq]
    · simp only [Bool.or_eq_true, beq_iff_eq]
      exact Or.inr (hCompatAxes i (List.mem_range.mp hi) hEq)
  have hSum : [t0, t1].foldl (fun acc t => acc + t.shape.getD ax 0) 0 = n := by
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, show t0.shape = sh0 from rfl,
      show t1.shape = sh1 from rfl, hSh0Ax, hSh1Ax]; omega
  have hOutSh' : ((List.range t0.shape.length).map fun i =>
      if i == ax then [t0, t1].foldl (fun acc t => acc + t.shape.getD ax 0) 0
      else t0.shape.getD i 0) = outSh := by
    rw [hSum]; exact hOutSh
  have hCond1 : (decide (ax ≥ t0.shape.length) || !t0.shape.all (· > 0)) = false := by
    simp [show t0.shape = sh0 from rfl, hPos0, show ¬(ax ≥ sh0.length) by omega]
  unfold evalConcat
  simp only [hCond1, Bool.false_eq_true, ↓reduceIte, hCompat, Bool.not_true, dite_eq_left hN0Pos]
  congr 1
  apply tensorVal_ext_u16 hOutSh'
  intro i h1 h2
  have hiLt : i < n * stride := by rwa [show tFull.shape = outSh from rfl, hProdOut] at h2
  have hMidLe : mid ≤ bytes.size := by
    have : 1 * stride ≤ n * stride := Nat.mul_le_mul_right stride (by omega)
    omega
  dsimp only
  have hUnfEq : unflatten ((List.range t0.shape.length).map fun j =>
      if j == ax then [t0, t1].foldl (fun acc t => acc + t.shape.getD ax 0) 0
      else t0.shape.getD j 0) i = unflatten outSh i := by rw [hOutSh']
  rw [hUnfEq, hCoordAx i hiLt]
  by_cases hRow0 : i / stride < 1
  · have hRowEq : i / stride = 0 := Nat.lt_one_iff.mp hRow0
    have hILtS : i < stride := by
      have := Nat.div_add_mod i stride; rw [hRowEq, Nat.mul_zero, Nat.zero_add] at this
      have := Nat.mod_lt i hStride; omega
    have hCL : concatLookup ax [t0, t1] (i / stride) = some (t0, 0) := by
      rw [hRowEq]; unfold concatLookup; rw [show t0.shape = sh0 from rfl, hSh0Ax]; rfl
    rw [hCL]; dsimp only
    have hFl := hFl0 i hILtS
    have hFlLt : flatIndex t0.shape ((List.range t0.shape.length).map fun j =>
        if j == ax then 0 else (unflatten outSh i).getD j 0) < shapeProd t0.shape := by
      rw [show t0.shape = sh0 from rfl, hFl, hProd0]; exact hILtS
    simp only [hFlLt, ↓reduceDIte]
    change (f16BytesToWords (bytes.extract 0 mid)).getD (flatIndex sh0 _) 0x0000 =
      (f16BytesToWords bytes).getD i 0x0000
    rw [hFl]
    simpa using f16BytesToWords_extract_getD bytes 0 mid i (by omega) hMidLe (by omega)
  · have hRowGe : 1 ≤ i / stride := by omega
    have hRowLt : i / stride < n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hSubLt : i / stride - 1 < n - 1 := by omega
    have hCL : concatLookup ax [t0, t1] (i / stride) = some (t1, i / stride - 1) := by
      unfold concatLookup
      have h0F : ¬(i / stride < t0.shape.getD ax 0) := by rw [show t0.shape = sh0 from rfl, hSh0Ax]; omega
      rw [ite_eq_right h0F]
      unfold concatLookup
      have h1T : i / stride - t0.shape.getD ax 0 < t1.shape.getD ax 0 := by
        rw [show t0.shape = sh0 from rfl, show t1.shape = sh1 from rfl, hSh0Ax, hSh1Ax]; omega
      rw [ite_eq_left h1T]
      simp only [show t0.shape = sh0 from rfl, hSh0Ax]
    rw [hCL]; dsimp only
    have hILe : stride ≤ i := by
      have := Nat.div_add_mod i stride
      have h1 : 1 * stride ≤ (i / stride) * stride := Nat.mul_le_mul_right stride hRowGe
      rw [Nat.mul_comm] at this; omega
    have hFl := hFl1 i hILe hiLt
    have hFlLt : flatIndex t1.shape ((List.range t0.shape.length).map fun j =>
        if j == ax then i / stride - 1 else (unflatten outSh i).getD j 0) < shapeProd t1.shape := by
      rw [show t1.shape = sh1 from rfl, show t0.shape = sh0 from rfl, hFl, hProd1]
      have hSubM : (n - 1) * stride = n * stride - stride := by rw [Nat.sub_mul, Nat.one_mul]
      rw [hSubM]; omega
    simp only [hFlLt, ↓reduceDIte]
    change (f16BytesToWords (bytes.extract mid bytes.size)).getD (flatIndex sh1 _) 0x0000 =
      (f16BytesToWords bytes).getD i 0x0000
    rw [hFl]
    have hEq := f16BytesToWords_extract_getD bytes mid bytes.size (i - stride) (by omega) (Nat.le_refl _) (by omega)
    have hAdd : mid / 2 + (i - stride) = i := by simp only [mid]; omega
    rwa [hAdd] at hEq

private theorem evalSlice_of_dup_axis1 (t0 : TensorVal UInt16)
    (sh dupSh : List Nat) (beg en st : Array Nat) (c : Nat)
    (hSh : t0.shape = sh) (hc : 0 < c)
    (hProd0 : shapeProd sh = c) (hProdDup : shapeProd dupSh = 2 * c)
    (hPos0 : sh.all (· > 0) = true) (hPosDup : dupSh.all (· > 0) = true)
    (hAxLt : 1 < sh.length) (hSh1 : sh.getD 1 0 = 1)
    (hOutSh : ((List.range sh.length).map fun i => if i == 1 then 2 else sh.getD i 0) = dupSh)
    (hValid : validSliceParams dupSh beg en st = true)
    (hSlSh : sliceShape dupSh beg en st = sh)
    (hUnfDup : ∀ i, i < c → (unflatten dupSh i).getD 1 0 = 0 ∧
      flatIndex sh ((List.range sh.length).map fun j =>
        if j == 1 then 0 else (unflatten dupSh i).getD j 0) = i)
    (hUnfSl : ∀ i, i < c →
      flatIndex dupSh ((List.range dupSh.length).map fun j =>
        beg.getD j 0 + (unflatten sh i).getD j 0 * st.getD j 0) = i) :
    ∃ tDup : TensorVal UInt16,
      evalConcat 1 [t0, t0] = some tDup ∧
      tDup.shape = dupSh ∧
      evalSlice beg en st tDup = some t0 := by
  have hN0Pos : 0 < shapeProd t0.shape := by rw [hSh, hProd0]; exact hc
  have hCompat : ([t0, t0].all fun t =>
      t.shape.length == t0.shape.length && t.shape.all (· > 0) &&
      (List.range t0.shape.length).all fun i => i == 1 || t.shape.getD i 0 == t0.shape.getD i 0) = true := by
    simp [hSh, hPos0]
  have hCond1 : (decide (1 ≥ t0.shape.length) || !t0.shape.all (· > 0)) = false := by
    simp [hSh, hPos0, show ¬(1 ≥ sh.length) by omega]
  have hSum : [t0, t0].foldl (fun acc t => acc + t.shape.getD 1 0) 0 = 2 := by
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, hSh, hSh1]
  have hOutSh' : ((List.range t0.shape.length).map fun i =>
      if i == 1 then [t0, t0].foldl (fun acc t => acc + t.shape.getD 1 0) 0
      else t0.shape.getD i 0) = dupSh := by
    rw [hSum, hSh]; exact hOutSh
  have hCat : ∃ tDup : TensorVal UInt16,
      evalConcat 1 [t0, t0] = some tDup ∧
      tDup.shape = dupSh ∧
      ∀ (i : Nat) (h1 : i < shapeProd tDup.shape) (h2 : i < shapeProd t0.shape),
        tDup.data ⟨i, h1⟩ = t0.data ⟨i, h2⟩ := by
    unfold evalConcat
    simp only [hCond1, Bool.false_eq_true, ↓reduceIte, hCompat, Bool.not_true, dite_eq_left hN0Pos]
    refine ⟨_, rfl, hOutSh', fun i h1 h2 => ?_⟩
    have hiLt : i < c := by rwa [hSh, hProd0] at h2
    obtain ⟨hG1, hFl⟩ := hUnfDup i hiLt
    dsimp only
    have hUnfEq : unflatten ((List.range t0.shape.length).map fun j =>
        if j == 1 then [t0, t0].foldl (fun acc t => acc + t.shape.getD 1 0) 0
        else t0.shape.getD j 0) i = unflatten dupSh i := by rw [hOutSh']
    rw [hUnfEq, hG1]
    have h0Lt : (0 : Nat) < t0.shape.getD 1 0 := by rw [hSh, hSh1]; omega
    simp only [concatLookup, h0Lt, ↓reduceIte]
    have hFl' : flatIndex t0.shape ((List.range t0.shape.length).map fun j =>
        if j == 1 then 0 else (unflatten dupSh i).getD j 0) = i := by rw [hSh]; exact hFl
    have hFlLt : flatIndex t0.shape ((List.range t0.shape.length).map fun j =>
        if j == 1 then 0 else (unflatten dupSh i).getD j 0) < shapeProd t0.shape := hFl'.symm ▸ h2
    simp only [hFlLt, ↓reduceDIte]
    congr 1; exact Fin.ext hFl'
  obtain ⟨tDup, hCatEq, hDupSh, hDupData⟩ := hCat
  refine ⟨tDup, hCatEq, hDupSh, ?_⟩
  have hNDupPos : 0 < shapeProd tDup.shape := by rw [hDupSh, hProdDup]; omega
  unfold evalSlice
  simp only [hDupSh, hValid, hPosDup, Bool.and_self, ↓reduceIte,
    dite_eq_left (show 0 < shapeProd dupSh by rw [hProdDup]; omega)]
  congr 1
  apply tensorVal_ext_u16 (by dsimp only; rw [hDupSh, hSlSh, hSh])
  intro i h1 h2
  have hiLt : i < c := by rwa [hSh, hProd0] at h2
  have hFl := hUnfSl i hiLt
  have hiDup : i < shapeProd tDup.shape := by rw [hDupSh, hProdDup]; omega
  dsimp only
  have hFl' : flatIndex dupSh ((List.range dupSh.length).map fun j =>
      beg.getD j 0 + (unflatten (sliceShape dupSh beg en st) i).getD j 0 * st.getD j 0) = i := by
    rw [hSlSh]; exact hFl
  have hFlLt : flatIndex dupSh ((List.range dupSh.length).map fun j =>
      beg.getD j 0 + (unflatten (sliceShape dupSh beg en st) i).getD j 0 * st.getD j 0) < shapeProd dupSh := by
    rw [hFl', hProdDup]; omega
  rw [dite_eq_left hFlLt]
  rw [show (⟨flatIndex dupSh _, _⟩ : Fin (shapeProd tDup.shape)) = ⟨i, hiDup⟩ from Fin.ext hFl']
  exact hDupData i hiDup h2

private theorem emitSplitConstConcat_sim
    {baseName catName : String} {bytes : ByteArray} {mid axis nextVid : Nat}
    {sh0 sh1 outSh : List Nat} {envCore : Env CoreQuantScalar}
    (hPos0 : sh0.all (· > 0) = true) (hPos1 : sh1.all (· > 0) = true)
    (hSz0 : (bytes.extract 0 mid).size = 2 * shapeProd sh0)
    (hSz1 : (bytes.extract mid bytes.size).size = 2 * shapeProd sh1)
    (hCat :
      let t0 : TensorVal UInt16 := { shape := sh0, data := fun idx => (f16BytesToWords (bytes.extract 0 mid)).getD idx.val 0x0000 }
      let t1 : TensorVal UInt16 := { shape := sh1, data := fun idx => (f16BytesToWords (bytes.extract mid bytes.size)).getD idx.val 0x0000 }
      let tFull : TensorVal UInt16 := { shape := outSh, data := fun idx => (f16BytesToWords bytes).getD idx.val 0x0000 }
      evalConcat axis [t0, t1] = some tFull) :
    let tFull : TensorVal UInt16 := { shape := outSh, data := fun idx => (f16BytesToWords bytes).getD idx.val 0x0000 }
    let nds := emitSplitConstConcat baseName bytes mid sh0.toArray sh1.toArray outSh.toArray catName axis nextVid
    ∃ envMid : Env CoreQuantScalar,
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some envMid ∧
      envMid = Env.set envMid (nextVid + 2) (liftFp16Tensor tFull) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, nextVid + 3 ≤ v → envMid v = envCore v) ∧
      envMid (nextVid + 2) = some (liftFp16Tensor tFull) := by
  intro tFull nds
  let t0 : TensorVal UInt16 := { shape := sh0, data := fun idx => (f16BytesToWords (bytes.extract 0 mid)).getD idx.val 0x0000 }
  let t1 : TensorVal UInt16 := { shape := sh1, data := fun idx => (f16BytesToWords (bytes.extract mid bytes.size)).getD idx.val 0x0000 }
  have hE0 := evalCoreConstNode_sim envCore s!"{baseName}_c0" (bytes.extract 0 mid) sh0 nextVid hPos0 hSz0
  let env1 := Env.set envCore nextVid (liftFp16Tensor t0)
  have hE1 := evalCoreConstNode_sim env1 s!"{baseName}_c1" (bytes.extract mid bytes.size) sh1 (nextVid + 1) hPos1 hSz1
  let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor t1)
  have hCatL : evalConcat axis [liftFp16Tensor t0, liftFp16Tensor t1] = some (liftFp16Tensor tFull) := by
    change evalConcat axis ([t0, t1].map liftFp16Tensor) = _; rw [evalConcat_lift, hCat]; rfl
  let catNd : IRNode CoreOp := {
    name := catName, op := .concat axis, inputs := #[nextVid, nextVid + 1],
    outputs := #[(nextVid + 2, { shape := outSh.toArray, dtype := .fp16 })]
  }
  have hE2 : evalNode onnxCoreQuantSem env2 catNd = some (Env.set env2 (nextVid + 2) (liftFp16Tensor tFull)) :=
    evalSingleOutputNode_sem onnxCoreQuantSem env2 catNd [liftFp16Tensor t0, liftFp16Tensor t1] (nextVid + 2) _ tFull rfl
      (by simp [catNd, lookupAll, env2, env1, Env.set, beq_false_of_ne (by omega : nextVid ≠ nextVid + 1)])
      (by simp [catNd, onnxCoreQuantSem, mkCoreSemantics, hCatL]) (by simp [tFull])
  refine ⟨Env.set env2 (nextVid + 2) (liftFp16Tensor tFull), ?_, ?_, ?_, ?_, ?_, by simp [Env.set]⟩
  · intro x hx a hOp; simp only [nds, emitSplitConstConcat, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> cases hOp
  · dsimp only [nds, emitSplitConstConcat]
    unfold evalNodes; rw [hE0]; dsimp only; unfold evalNodes; rw [hE1]; dsimp only; unfold evalNodes; rw [hE2]; rfl
  · funext v; unfold Env.set; by_cases hv : v = nextVid + 2 <;> simp [hv]
  · intro v hv; simp [Env.set, env2, env1, beq_false_of_ne (by omega : v ≠ nextVid + 2),
      beq_false_of_ne (by omega : v ≠ nextVid + 1), beq_false_of_ne (by omega : v ≠ nextVid)]
  · intro v hv; simp [Env.set, env2, env1, beq_false_of_ne (by omega : v ≠ nextVid + 2),
      beq_false_of_ne (by omega : v ≠ nextVid + 1), beq_false_of_ne (by omega : v ≠ nextVid)]

private theorem emitDupSliceConst_sim
    {baseName : String} {bytes : ByteArray} {nextVid : Nat}
    {sh dupSh : List Nat} {beg en st : Array Nat} {envCore : Env CoreQuantScalar}
    (hPos : sh.all (· > 0) = true) (hSz : bytes.size = 2 * shapeProd sh)
    (hDup :
      let tv : TensorVal UInt16 := { shape := sh, data := fun idx => (f16BytesToWords bytes).getD idx.val 0x0000 }
      ∃ tDup : TensorVal UInt16,
        evalConcat 1 [tv, tv] = some tDup ∧ tDup.shape = dupSh ∧ evalSlice beg en st tDup = some tv) :
    let tv : TensorVal UInt16 := { shape := sh, data := fun idx => (f16BytesToWords bytes).getD idx.val 0x0000 }
    let nds := emitDupSliceConst baseName bytes sh.toArray dupSh.toArray beg en st nextVid
    ∃ envMid : Env CoreQuantScalar,
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some envMid ∧
      envMid = Env.set envMid (nextVid + 2) (liftFp16Tensor tv) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, nextVid + 3 ≤ v → envMid v = envCore v) ∧
      envMid (nextVid + 2) = some (liftFp16Tensor tv) := by
  intro tv nds
  have hE0 := evalCoreConstNode_sim envCore s!"{baseName}_c0" bytes sh nextVid hPos hSz
  let env1 := Env.set envCore nextVid (liftFp16Tensor tv)
  obtain ⟨tDup, hCatEq, hDupSh, hSlEq⟩ := hDup
  have hCatL : evalConcat 1 [liftFp16Tensor tv, liftFp16Tensor tv] = some (liftFp16Tensor tDup) := by
    change evalConcat 1 ([tv, tv].map liftFp16Tensor) = _; rw [evalConcat_lift, hCatEq]; rfl
  let catNd : IRNode CoreOp := {
    name := s!"{baseName}_dup", op := .concat 1, inputs := #[nextVid, nextVid],
    outputs := #[(nextVid + 1, { shape := dupSh.toArray, dtype := .fp16 })]
  }
  have hE1 : evalNode onnxCoreQuantSem env1 catNd = some (Env.set env1 (nextVid + 1) (liftFp16Tensor tDup)) :=
    evalSingleOutputNode_sem onnxCoreQuantSem env1 catNd [liftFp16Tensor tv, liftFp16Tensor tv] (nextVid + 1) _ tDup rfl
      (by simp [catNd, lookupAll, env1, Env.set]) (by simp [catNd, onnxCoreQuantSem, mkCoreSemantics, hCatL])
      (by simpa using hDupSh)
  let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor tDup)
  have hSlL : evalSlice beg en st (liftFp16Tensor tDup) = some (liftFp16Tensor tv) := by
    rw [evalSlice_lift, hSlEq]; rfl
  let slNd : IRNode CoreOp := {
    name := s!"{baseName}_mat", op := .slice beg en st, inputs := #[nextVid + 1],
    outputs := #[(nextVid + 2, { shape := sh.toArray, dtype := .fp16 })]
  }
  have hE2 : evalNode onnxCoreQuantSem env2 slNd = some (Env.set env2 (nextVid + 2) (liftFp16Tensor tv)) :=
    evalSingleOutputNode_sem onnxCoreQuantSem env2 slNd [liftFp16Tensor tDup] (nextVid + 2) _ tv rfl
      (by simp [slNd, lookupAll, env2, Env.set]) (by simp [slNd, onnxCoreQuantSem, mkCoreSemantics, hSlL])
      (by simp [tv])
  refine ⟨Env.set env2 (nextVid + 2) (liftFp16Tensor tv), ?_, ?_, ?_, ?_, ?_, by simp [Env.set]⟩
  · intro x hx a hOp; simp only [nds, emitDupSliceConst, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> cases hOp
  · dsimp only [nds, emitDupSliceConst]
    unfold evalNodes; rw [hE0]; dsimp only; unfold evalNodes; rw [hE1]; dsimp only; unfold evalNodes; rw [hE2]; rfl
  · funext v; unfold Env.set; by_cases hv : v = nextVid + 2 <;> simp [hv]
  · intro v hv; simp [Env.set, env2, env1, beq_false_of_ne (by omega : v ≠ nextVid + 2),
      beq_false_of_ne (by omega : v ≠ nextVid + 1), beq_false_of_ne (by omega : v ≠ nextVid)]
  · intro v hv; simp [Env.set, env2, env1, beq_false_of_ne (by omega : v ≠ nextVid + 2),
      beq_false_of_ne (by omega : v ≠ nextVid + 1), beq_false_of_ne (by omega : v ≠ nextVid)]

private theorem except_ite_throw_else_ok {α : Type} {c : Bool} {msg : String} {k : Except String α} {a : α}
    (h : (if c = true then throw msg else k) = Except.ok a) : c = false ∧ k = Except.ok a := by
  cases c
  · exact ⟨rfl, h⟩
  · cases h

theorem materializeConstAsActivation_sim
    {baseName : String} {bytes : ByteArray} {targetSh : List Nat}
    {nextVid nv1 : Nat} {outVid : ValueId} {nds : List (IRNode CoreOp)}
    {envCore : Env CoreQuantScalar}
    (hMat : materializeConstAsActivation baseName bytes targetSh nextVid = .ok (nv1, outVid, nds)) :
    let tv : TensorVal UInt16 := {
      shape := targetSh
      data := fun idx => (f16BytesToWords bytes).getD idx.val 0x0000
    }
    ∃ envMid : Env CoreQuantScalar,
      nv1 = outVid + 1 ∧
      nextVid ≤ outVid ∧
      targetSh.all (· > 0) = true ∧
      bytes.size = 2 * shapeProd targetSh ∧
      (∀ nd ∈ nds, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore nds = some envMid ∧
      envMid = Env.set envMid outVid (liftFp16Tensor tv) ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, nv1 ≤ v → envMid v = envCore v) ∧
      envMid outVid = some (liftFp16Tensor tv) := by
  intro tv
  have hCat4d1 : ∀ (h r c : Nat), 2 ≤ h → 0 < r → 0 < c → bytes.size = 2 * (h * (r * c)) →
      let mid := 2 * (r * c)
      evalConcat 1 [
        { shape := [1, 1, r, c], data := fun idx => (f16BytesToWords (bytes.extract 0 mid)).getD idx.val 0x0000 },
        { shape := [1, h - 1, r, c], data := fun idx => (f16BytesToWords (bytes.extract mid bytes.size)).getD idx.val 0x0000 }
      ] = some { shape := [1, h, r, c], data := fun idx => (f16BytesToWords bytes).getD idx.val 0x0000 } := by
    intro h r c hh hr hc hSz
    refine evalConcat_pair_split_flat bytes 1 h (r * c) [1, 1, r, c] [1, h - 1, r, c] [1, h, r, c]
      hh (Nat.mul_pos hr hc) hSz (by simp) rfl (by simp [hr, hc]) (by simp [show 0 < h - 1 by omega, hr, hc])
      rfl rfl (fun i hi hNe => by match i with | 0 => rfl | 1 => contradiction | 2 => rfl | 3 => rfl)
      (by simp [List.range, List.range.loop])
      (by simp [shapeProd]) (by simp [shapeProd]) (by simp [shapeProd])
      (fun i hi => by simp [unflatten, shapeProd, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi])
      (fun i hi => by
        have hLt : i < h * (r * c) := Nat.lt_of_lt_of_le hi (by have := Nat.mul_le_mul_right (r * c) (show 1 ≤ h by omega); omega)
        have hDM2 : ((i % (r * c)) / c) * c + (i % (r * c)) % c = i % (r * c) := by
          have := Nat.div_add_mod (i % (r * c)) c; rw [Nat.mul_comm] at this; exact this
        have hModC : (i % (r * c)) % c = i % c := Nat.mod_mul_left_mod i r c
        have hMod : i % (r * c) = i := Nat.mod_eq_of_lt hi
        simp [unflatten, List.range, List.range.loop, flatIndex, shapeProd, Nat.div_eq_of_lt hLt, Nat.mod_eq_of_lt hLt]
        rw [← hModC, hDM2, hMod])
      (fun i hiGe hiLt => by
        have hDM2 : ((i % (r * c)) / c) * c + (i % (r * c)) % c = i % (r * c) := by
          have := Nat.div_add_mod (i % (r * c)) c; rw [Nat.mul_comm] at this; exact this
        have hModC : (i % (r * c)) % c = i % c := Nat.mod_mul_left_mod i r c
        have hDM1 : (i / (r * c)) * (r * c) + i % (r * c) = i := by
          have := Nat.div_add_mod i (r * c); rw [Nat.mul_comm] at this; exact this
        have hHGe : 1 ≤ i / (r * c) := (Nat.le_div_iff_mul_le (Nat.mul_pos hr hc)).mpr (by omega)
        have hSM : (i / (r * c) - 1) * (r * c) = (i / (r * c)) * (r * c) - r * c := by rw [Nat.sub_mul, Nat.one_mul]
        have h1 : 1 * (r * c) ≤ (i / (r * c)) * (r * c) := Nat.mul_le_mul_right (r * c) hHGe
        simp [unflatten, List.range, List.range.loop, flatIndex, shapeProd, Nat.div_eq_of_lt hiLt, Nat.mod_eq_of_lt hiLt]
        rw [hSM, ← hModC, hDM2]; omega)
  unfold materializeConstAsActivation at hMat
  split at hMat
  · -- [1, r, c]
    rename_i r c
    obtain ⟨hBadF, h1⟩ := except_ite_throw_else_ok hMat
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hBadF
    have hrPos : 0 < r := Nat.pos_of_ne_zero hBadF.1.1
    have hcPos : 0 < c := Nat.pos_of_ne_zero hBadF.1.2
    have hSz : bytes.size = 2 * (r * c) := hBadF.2
    have hPosT : ([1, r, c] : List Nat).all (· > 0) = true := by simp [hrPos, hcPos]
    have hSzT : bytes.size = 2 * shapeProd [1, r, c] := by simpa [shapeProd] using hSz
    by_cases hR2 : r ≥ 2
    · simp only [hR2, ↓reduceIte, emitSplitConstConcat, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl⟩
      have hMidLe : 2 * c ≤ bytes.size := by have := Nat.mul_le_mul_right c (show 1 ≤ r by omega); omega
      have hCat := evalConcat_pair_split_flat bytes 1 r c [1, 1, c] [1, r - 1, c] [1, r, c]
        hR2 hcPos hSz (by simp) rfl (by simp [hcPos]) (by simp [show 0 < r - 1 by omega, hcPos])
        rfl rfl (fun i hi hNe => by match i with | 0 => rfl | 1 => contradiction | 2 => rfl)
        (by simp [List.range, List.range.loop])
        (by simp [shapeProd]) (by simp [shapeProd]) (by simp [shapeProd])
        (fun i hi => by simp [unflatten, shapeProd, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi])
        (fun i hi => by
          have hLt : i < r * c := Nat.lt_of_lt_of_le hi (by have := Nat.mul_le_mul_right c (show 1 ≤ r by omega); omega)
          simp [unflatten, List.range, List.range.loop, flatIndex, shapeProd, Nat.div_eq_of_lt hLt,
            Nat.mod_eq_of_lt hLt, Nat.mod_eq_of_lt hi])
        (fun i hiGe hiLt => by
          have hDM : (i / c) * c + i % c = i := by have := Nat.div_add_mod i c; rw [Nat.mul_comm] at this; exact this
          have hRGe : 1 ≤ i / c := (Nat.le_div_iff_mul_le hcPos).mpr (by omega)
          have h1 : 1 * c ≤ (i / c) * c := Nat.mul_le_mul_right c hRGe
          have hSM : (i / c - 1) * c = (i / c) * c - c := by rw [Nat.sub_mul, Nat.one_mul]
          simp [unflatten, List.range, List.range.loop, flatIndex, shapeProd, Nat.div_eq_of_lt hiLt, Nat.mod_eq_of_lt hiLt]
          rw [hSM]; omega)
      obtain ⟨envMid, hNoLut, hEv, hEqS, hLo, hHi, hOut⟩ := emitSplitConstConcat_sim (envCore := envCore)
        (by simp [hcPos]) (by simp [show 0 < r - 1 by omega, hcPos])
        (by rw [ByteArray.size_extract, Nat.min_eq_left hMidLe]; simp [shapeProd])
        (by rw [ByteArray.size_extract, Nat.min_self]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
            have : (r - 1) * c = r * c - c := by rw [Nat.sub_mul, Nat.one_mul]
            omega) hCat
      exact ⟨envMid, rfl, by omega, hPosT, hSzT, hNoLut, hEv, hEqS, hLo, hHi, hOut⟩
    · have hR1 : r = 1 := by omega
      subst hR1
      simp only [show ¬(1 ≥ 2) by omega, ↓reduceIte, emitDupSliceConst, pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl⟩
      have hDup := evalSlice_of_dup_axis1 tv [1, 1, c] [1, 2, c] #[0, 0, 0] #[1, 1, c] #[1, 1, 1] c
        rfl hcPos (by simp [shapeProd]) (by simp [shapeProd]) hPosT (by simp [hcPos]) (by simp) rfl
        (by simp [List.range, List.range.loop])
        (by unfold validSliceParams; simp [List.range, List.range.loop, hcPos])
        (by unfold sliceShape sliceAxisDim; simp [List.range, List.range.loop, Nat.not_le.mpr hcPos])
        (fun i hi => by
          have hUnf : unflatten [1, 2, c] i = [0, 0, i] := by
            simp only [unflatten, shapeProd, Nat.mul_one, Nat.div_eq_of_lt (by omega : i < 2 * c),
              Nat.mod_eq_of_lt (by omega : i < 2 * c), Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Nat.div_one]
          rw [hUnf]; exact ⟨rfl, by simp [List.range, List.range.loop, flatIndex, shapeProd]⟩)
        (fun i hi => by
          have hUnf : unflatten [1, 1, c] i = [0, 0, i] := by
            simp [unflatten, shapeProd, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
          rw [hUnf]; simp [List.range, List.range.loop, flatIndex, shapeProd])
      obtain ⟨envMid, hNoLut, hEv, hEqS, hLo, hHi, hOut⟩ :=
        emitDupSliceConst_sim (envCore := envCore) hPosT hSzT hDup
      exact ⟨envMid, rfl, by omega, hPosT, hSzT, hNoLut, hEv, hEqS, hLo, hHi, hOut⟩
  · -- [h, r, c] with h >= 2
    rename_i h r c hNot1
    obtain ⟨hBadF, h1⟩ := except_ite_throw_else_ok hMat
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hBadF
    have hh2 : 2 ≤ h := hBadF.1.1.1
    have hrPos : 0 < r := Nat.pos_of_ne_zero hBadF.1.1.2
    have hcPos : 0 < c := Nat.pos_of_ne_zero hBadF.1.2
    have hSz : bytes.size = 2 * (h * (r * c)) := hBadF.2
    have hPosT : ([h, r, c] : List Nat).all (· > 0) = true := by simp [show 0 < h by omega, hrPos, hcPos]
    have hSzT : bytes.size = 2 * shapeProd [h, r, c] := by simpa [shapeProd] using hSz
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl, rfl⟩
    have hMidLe : 2 * (r * c) ≤ bytes.size := by have := Nat.mul_le_mul_right (r * c) (show 1 ≤ h by omega); omega
    let t4 : TensorVal UInt16 := { shape := [1, h, r, c], data := fun idx => (f16BytesToWords bytes).getD idx.val 0x0000 }
    obtain ⟨env3, hNoLut3, hEv3, _, hLo3, hHi3, hOut3⟩ := emitSplitConstConcat_sim
      (baseName := baseName) (catName := s!"{baseName}_cat4") (nextVid := nextVid) (envCore := envCore)
      (by simp [hrPos, hcPos]) (by simp [show 0 < h - 1 by omega, hrPos, hcPos])
      (by rw [ByteArray.size_extract, Nat.min_eq_left hMidLe]; simp [shapeProd])
      (by rw [ByteArray.size_extract, Nat.min_self]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
          have : (h - 1) * (r * c) = h * (r * c) - r * c := by rw [Nat.sub_mul, Nat.one_mul]
          omega)
      (hCat4d1 h r c hh2 hrPos hcPos hSz)
    have hRsh : evalReshape #[h, r, c] t4 = some tv := by
      unfold evalReshape
      have hProd : shapeProd (#[h, r, c] : Array Nat).toList = shapeProd t4.shape := by simp [t4, shapeProd]
      have hPosArr : (#[h, r, c] : Array Nat).all (· > 0) = true := by
        rw [Array.all_eq_true]; intro i hi; have : i < 3 := hi
        match i with | 0 => simp [show 0 < h by omega] | 1 => simp [hrPos] | 2 => simp [hcPos]
      rw [dite_eq_left hProd, ite_eq_left hPosArr]
    let rshNd : IRNode CoreOp := {
      name := s!"{baseName}_mat", op := .reshape #[h, r, c], inputs := #[nextVid + 2],
      outputs := #[(nextVid + 3, { shape := #[h, r, c], dtype := .fp16 })]
    }
    have hE3 : evalNode onnxCoreQuantSem env3 rshNd = some (Env.set env3 (nextVid + 3) (liftFp16Tensor tv)) :=
      evalSingleOutputNode_sem onnxCoreQuantSem env3 rshNd [liftFp16Tensor t4] (nextVid + 3) _ tv rfl
        (by simp [rshNd, lookupAll, t4, hOut3])
        (by simp [rshNd, onnxCoreQuantSem, mkCoreSemantics, evalReshape_lift, hRsh]) rfl
    refine ⟨Env.set env3 (nextVid + 3) (liftFp16Tensor tv), rfl, by omega, hPosT, hSzT, ?_, ?_, ?_, ?_, ?_, by simp [Env.set]⟩
    · intro x hx a hOp
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact hNoLut3 x hx1 a hOp
      · rcases List.mem_singleton.mp hx2 with rfl; cases hOp
    · rw [evalNodes_append, hEv3]
      simp only [Option.bind_some, evalNodes]
      dsimp only [rshNd] at hE3
      rw [hE3]
    · funext v; unfold Env.set; by_cases hv : v = nextVid + 3 <;> simp [hv]
    · intro v hv; simp only [Env.set, beq_false_of_ne (by omega : v ≠ nextVid + 3)]; exact hLo3 v hv
    · intro v hv; simp only [Env.set, beq_false_of_ne (by omega : v ≠ nextVid + 3)]; exact hHi3 v (by omega)
  · -- [1, h, r, c]
    rename_i h r c
    obtain ⟨hBadF, h1⟩ := except_ite_throw_else_ok hMat
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hBadF
    have hhPos : 0 < h := Nat.pos_of_ne_zero hBadF.1.1.1
    have hrPos : 0 < r := Nat.pos_of_ne_zero hBadF.1.1.2
    have hcPos : 0 < c := Nat.pos_of_ne_zero hBadF.1.2
    have hSz : bytes.size = 2 * (h * (r * c)) := hBadF.2
    have hPosT : ([1, h, r, c] : List Nat).all (· > 0) = true := by simp [hhPos, hrPos, hcPos]
    have hSzT : bytes.size = 2 * shapeProd [1, h, r, c] := by simpa [shapeProd] using hSz
    by_cases hH2 : h ≥ 2
    · simp only [hH2, ↓reduceIte, emitSplitConstConcat, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl⟩
      have hMidLe : 2 * (r * c) ≤ bytes.size := by have := Nat.mul_le_mul_right (r * c) (show 1 ≤ h by omega); omega
      obtain ⟨envMid, hNoLut, hEv, hEqS, hLo, hHi, hOut⟩ := emitSplitConstConcat_sim (envCore := envCore)
        (by simp [hrPos, hcPos]) (by simp [show 0 < h - 1 by omega, hrPos, hcPos])
        (by rw [ByteArray.size_extract, Nat.min_eq_left hMidLe]; simp [shapeProd])
        (by rw [ByteArray.size_extract, Nat.min_self]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
            have : (h - 1) * (r * c) = h * (r * c) - r * c := by rw [Nat.sub_mul, Nat.one_mul]
            omega)
        (hCat4d1 h r c hH2 hrPos hcPos hSz)
      exact ⟨envMid, rfl, by omega, hPosT, hSzT, hNoLut, hEv, hEqS, hLo, hHi, hOut⟩
    · have hH1 : h = 1 := by omega
      subst hH1
      simp only [show ¬(1 ≥ 2) by omega, ↓reduceIte] at h1
      by_cases hR2 : r ≥ 2
      · simp only [hR2, ↓reduceIte, emitSplitConstConcat, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl, rfl⟩
        have hSzRC : bytes.size = 2 * (r * c) := by simpa using hSz
        have hMidLe : 2 * c ≤ bytes.size := by have := Nat.mul_le_mul_right c (show 1 ≤ r by omega); omega
        have hCat := evalConcat_pair_split_flat bytes 2 r c [1, 1, 1, c] [1, 1, r - 1, c] [1, 1, r, c]
          hR2 hcPos hSzRC (by simp) rfl (by simp [hcPos]) (by simp [show 0 < r - 1 by omega, hcPos])
          rfl rfl (fun i hi hNe => by match i with | 0 => rfl | 1 => rfl | 2 => contradiction | 3 => rfl)
          (by simp [List.range, List.range.loop])
          (by simp [shapeProd]) (by simp [shapeProd]) (by simp [shapeProd])
          (fun i hi => by simp [unflatten, shapeProd, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi])
          (fun i hi => by
            have hLt : i < r * c := Nat.lt_of_lt_of_le hi (by have := Nat.mul_le_mul_right c (show 1 ≤ r by omega); omega)
            simp [unflatten, List.range, List.range.loop, flatIndex, shapeProd, Nat.div_eq_of_lt hLt,
              Nat.mod_eq_of_lt hLt, Nat.mod_eq_of_lt hi])
          (fun i hiGe hiLt => by
            have hDM : (i / c) * c + i % c = i := by have := Nat.div_add_mod i c; rw [Nat.mul_comm] at this; exact this
            have hRGe : 1 ≤ i / c := (Nat.le_div_iff_mul_le hcPos).mpr (by omega)
            have h1 : 1 * c ≤ (i / c) * c := Nat.mul_le_mul_right c hRGe
            have hSM : (i / c - 1) * c = (i / c) * c - c := by rw [Nat.sub_mul, Nat.one_mul]
            simp [unflatten, List.range, List.range.loop, flatIndex, shapeProd, Nat.div_eq_of_lt hiLt, Nat.mod_eq_of_lt hiLt]
            rw [hSM]; omega)
        obtain ⟨envMid, hNoLut, hEv, hEqS, hLo, hHi, hOut⟩ := emitSplitConstConcat_sim (envCore := envCore)
          (by simp [hcPos]) (by simp [show 0 < r - 1 by omega, hcPos])
          (by rw [ByteArray.size_extract, Nat.min_eq_left hMidLe]; simp [shapeProd])
          (by rw [ByteArray.size_extract, Nat.min_self]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
              have : (r - 1) * c = r * c - c := by rw [Nat.sub_mul, Nat.one_mul]
              omega) hCat
        exact ⟨envMid, rfl, by omega, hPosT, hSzT, hNoLut, hEv, hEqS, hLo, hHi, hOut⟩
      · have hR1 : r = 1 := by omega
        subst hR1
        simp only [show ¬(1 ≥ 2) by omega, ↓reduceIte, emitDupSliceConst, pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl, rfl⟩
        have hDup := evalSlice_of_dup_axis1 tv [1, 1, 1, c] [1, 2, 1, c] #[0, 0, 0, 0] #[1, 1, 1, c] #[1, 1, 1, 1] c
          rfl hcPos (by simp [shapeProd]) (by simp [shapeProd]) hPosT (by simp [hcPos]) (by simp) rfl
          (by simp [List.range, List.range.loop])
          (by unfold validSliceParams; simp [List.range, List.range.loop, hcPos])
          (by unfold sliceShape sliceAxisDim; simp [List.range, List.range.loop, Nat.not_le.mpr hcPos])
          (fun i hi => by
            have hUnf : unflatten [1, 2, 1, c] i = [0, 0, 0, i] := by
              simp [unflatten, shapeProd, Nat.div_eq_of_lt (by omega : i < 2 * c),
                Nat.mod_eq_of_lt (by omega : i < 2 * c), Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
            rw [hUnf]; exact ⟨rfl, by simp [List.range, List.range.loop, flatIndex, shapeProd]⟩)
          (fun i hi => by
            have hUnf : unflatten [1, 1, 1, c] i = [0, 0, 0, i] := by
              simp [unflatten, shapeProd, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
            rw [hUnf]; simp [List.range, List.range.loop, flatIndex, shapeProd])
        obtain ⟨envMid, hNoLut, hEv, hEqS, hLo, hHi, hOut⟩ :=
          emitDupSliceConst_sim (envCore := envCore) hPosT hSzT hDup
        exact ⟨envMid, rfl, by omega, hPosT, hSzT, hNoLut, hEv, hEqS, hLo, hHi, hOut⟩
  · cases hMat

-- ============================================================================
-- Generalized `Concat` Helpers
-- ============================================================================

end Vane.Proofs.E2E
