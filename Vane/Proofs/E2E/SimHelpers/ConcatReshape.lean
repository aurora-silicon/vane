module

import Vane.Proofs.E2E.SimHelpers.EnvRel
public import Vane.Proofs.E2E.OnnxCoreSem
import all Vane.Frontend.Lower
import Vane.Proofs.CoreToHwx.Extract
import Vane.Proofs.E2E.Surface

public section

/-!
# ONNX → CoreIR Simulation Helpers — `ConcatReshape` (`Vane.Proofs.E2E.SimHelpers.ConcatReshape`)

Gap-split chunk construction, concat/reshape lifting, CoreIR conv geometry and existence lemmas; third submodule of `Vane.Proofs.E2E.SimHelpers`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Pool
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine

theorem lookupAll_eq_of_agree {α : Type} (env1 env2 : Env α) (vs : List ValueId)
    (hAgree : ∀ v ∈ vs, env1 v = env2 v) :
    lookupAll env1 vs = lookupAll env2 vs := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    unfold lookupAll
    rw [hAgree v List.mem_cons_self, ih (fun w hw => hAgree w (List.mem_cons_of_mem _ hw))]

theorem buildGapSplitChunks_sim
    (baseName : String) (inVid : ValueId) (c h w c0 nextVid : Nat)
    (envCore : Env CoreQuantScalar) (tvIn yFull : TensorVal UInt16)
    (hC0Le : c0 ≤ c) (hC : 0 < c ∧ c ≤ 65535) (hH : 0 < h ∧ h ≤ 65535) (hW : 0 < w ∧ w ≤ 65535)
    (hInLt : inVid < nextVid)
    (hIn : envCore inVid = some (liftFp16Tensor tvIn))
    (hInSh : tvIn.shape = [1, c, h, w])
    (hEvalFull : evalCoreReduceVal .mean #[2, 3] true 0 tvIn { shape := #[1, c, 1, 1], dtype := .fp16 } = some [yFull]) :
    let res := buildGapSplitChunks baseName inVid c h w c0 nextVid
    ∃ (envMid : Env CoreQuantScalar) (chunkYs : List (TensorVal UInt16)),
      nextVid ≤ res.1 ∧
      (∀ nd ∈ res.2.1, ∀ a, nd.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCore res.2.1 = some envMid ∧
      (∀ v, v < nextVid → envMid v = envCore v) ∧
      (∀ v, res.1 ≤ v → envMid v = envCore v) ∧
      lookupAll envMid res.2.2 = some (chunkYs.map liftFp16Tensor) ∧
      (∀ t ∈ chunkYs, ∃ dc, 0 < dc ∧ t.shape = [1, dc, 1, 1]) ∧
      chunkYs.foldl (fun acc t => acc + t.shape.getD 1 0) 0 = c - c0 ∧
      (∀ (k : Nat), k < c - c0 →
        ∃ (srcT : TensorVal CoreQuantScalar) (localAx dc : Nat),
          concatLookup 1 (chunkYs.map liftFp16Tensor) k = some (srcT, localAx) ∧
          srcT.shape = [1, dc, 1, 1] ∧
          localAx < dc ∧
          ∃ (hlt : localAx < shapeProd srcT.shape) (hltF : c0 + k < shapeProd yFull.shape),
            srcT.data ⟨localAx, hlt⟩ = CoreQuantScalar.fp16 (yFull.data ⟨c0 + k, hltF⟩)) ∧
      (c0 < c → chunkYs ≠ []) := by
  unfold buildGapSplitChunks
  by_cases hLt : c0 < c
  · simp only [hLt, ↓reduceIte]
    let dc := min maxMultiPassPeReduceChannels (c - c0)
    let c1 := c0 + dc
    have hDcPos : 0 < dc := by simp only [dc, maxMultiPassPeReduceChannels]; omega
    have hC0LtC1 : c0 < c1 := by omega
    have hC1LeC : c1 ≤ c := by simp only [c1, dc]; omega
    have hDcEq : c1 - c0 = dc := by omega
    have hSub : c - c1 < c - c0 := by omega
    let sVal : TensorVal UInt16 := {
      shape := [1, dc, h, w]
      data := fun idx =>
        tvIn.data ⟨c0 * (h * w) + idx.val, by
          have hIdx : idx.val < dc * (h * w) := by
            have := idx.isLt
            simp only [shapeProd, Nat.one_mul, Nat.mul_one] at this
            exact this
          have hXProd : shapeProd tvIn.shape = c * (h * w) := by
            rw [hInSh]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
          rw [hXProd]
          have h1 : c0 * (h * w) + dc * (h * w) = c1 * (h * w) := by
            rw [← Nat.add_mul]
          have h2 : c1 * (h * w) ≤ c * (h * w) := Nat.mul_le_mul_right (h * w) hC1LeC
          omega⟩
    }
    have hEvalSl : evalSlice #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1] (liftFp16Tensor tvIn) =
        some (liftFp16Tensor sVal) := by
      have hSl := evalSlice_cSlice_liftFp16 tvIn c h w c0 c1 hInSh hH.1 hW.1 hC0LtC1 hC1LeC
      dsimp only at hSl
      rw [hSl]
      have hMkS : ∀ (n1 n2 : Nat) (hn : n1 = n2)
          (d1 : Fin (shapeProd [1, n1, h, w]) → UInt16)
          (d2 : Fin (shapeProd [1, n2, h, w]) → UInt16),
          (∀ (i : Nat) (h1 : i < shapeProd [1, n1, h, w]) (h2 : i < shapeProd [1, n2, h, w]), d1 ⟨i, h1⟩ = d2 ⟨i, h2⟩) →
          (⟨[1, n1, h, w], d1⟩ : TensorVal UInt16) = ⟨[1, n2, h, w], d2⟩ := by
        intro n1 n2 hn; subst hn; intro d1 d2 hd; congr 1; funext ⟨i, hi⟩; exact hd i hi hi
      exact congrArg (fun t => some (liftFp16Tensor t)) (hMkS (c1 - c0) dc hDcEq _ _ (fun _ _ _ => rfl))
    let sliceNode : IRNode CoreOp := {
      name := s!"{baseName}_cslice_{c0}"
      op := .slice #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1]
      inputs := #[inVid]
      outputs := #[(nextVid, { shape := #[1, dc, h, w], dtype := .fp16 })]
    }
    let env1 := Env.set envCore nextVid (liftFp16Tensor sVal)
    have hEvalSliceNd : evalNode onnxCoreQuantSem envCore sliceNode = some env1 :=
      evalSingleOutputNode_sem onnxCoreQuantSem envCore sliceNode [liftFp16Tensor tvIn] nextVid _ sVal
        rfl (by simp [sliceNode, lookupAll, hIn])
        (by simp [sliceNode, onnxCoreQuantSem, mkCoreSemantics, hEvalSl]) rfl
    obtain ⟨yChunk, hEvalChunk, hYChunkSh, hYChunkData⟩ :=
      evalCoreReduceVal_meanHW_cSlice tvIn sVal yFull c h w c0 c1 hInSh hC hH hW hC0LtC1 hC1LeC
        (by simp [sVal, hDcEq]) (fun i hi hiX => rfl) hEvalFull
    let redNode : IRNode CoreOp := {
      name := s!"{baseName}_red_{c0}"
      op := .reduce .mean #[2, 3] true 0
      inputs := #[nextVid]
      outputs := #[(nextVid + 1, { shape := #[1, dc, 1, 1], dtype := .fp16 })]
    }
    let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor yChunk)
    have hEnv1AtS : env1 nextVid = some (liftFp16Tensor sVal) := by simp [env1, Env.set]
    have hEvalRedNd : evalNode onnxCoreQuantSem env1 redNode = some env2 :=
      evalSingleOutputNode_sem onnxCoreQuantSem env1 redNode [liftFp16Tensor sVal] (nextVid + 1) _ yChunk
        rfl (by simp [redNode, lookupAll, hEnv1AtS])
        (by
          have hEC : evalCoreReduceVal .mean #[2, 3] true 0 sVal { shape := #[1, dc, 1, 1], dtype := .fp16 } = some [yChunk] := by
            simpa [hDcEq] using hEvalChunk
          simp [redNode, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
            coreFp16QuantEvalCompute, unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor,
            coreFp16EvalCompute, hEC])
        (by simpa [hDcEq] using hYChunkSh)
    have hEnv2In : env2 inVid = some (liftFp16Tensor tvIn) := by
      simp only [env2, env1, Env.set]
      have hNe1 : (inVid == nextVid + 1) = false := beq_false_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_lt hInLt))
      have hNe2 : (inVid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hInLt)
      rw [hNe1, hNe2]; exact hIn
    obtain ⟨envMid, restYs, hLeRest, hNoLutRest, hEvalRest, hPresLo, hPresHi, hLookupRest, hShapesRest,
      hSumRest, hConcatRest, _⟩ :=
      buildGapSplitChunks_sim baseName inVid c h w c1 (nextVid + 2) env2 tvIn yFull
        hC1LeC hC hH hW (Nat.lt_trans hInLt (by omega)) hEnv2In hInSh hEvalFull
    refine ⟨envMid, yChunk :: restYs, Nat.le_trans (Nat.le_add_right _ 2) hLeRest, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ hNil => by cases hNil⟩
    · intro x hx a hOp
      rcases List.mem_cons.mp hx with rfl | hx'
      · cases hOp
      · rcases List.mem_cons.mp hx' with rfl | hx''
        · cases hOp
        · exact hNoLutRest x hx'' a hOp
    · unfold evalNodes
      rw [hEvalSliceNd]
      dsimp only
      unfold evalNodes
      rw [hEvalRedNd]
      exact hEvalRest
    · intro v hv
      rw [hPresLo v (by omega)]
      simp only [env2, env1, Env.set]
      have hNe1 : (v == nextVid + 1) = false := beq_false_of_ne (by omega)
      have hNe2 : (v == nextVid) = false := beq_false_of_ne (by omega)
      rw [hNe1, hNe2]; rfl
    · intro v hv
      rw [hPresHi v hv]
      have hGe : nextVid + 2 ≤ v := Nat.le_trans hLeRest hv
      simp only [env2, env1, Env.set]
      have hNe1 : (v == nextVid + 1) = false := beq_false_of_ne (by omega)
      have hNe2 : (v == nextVid) = false := beq_false_of_ne (by omega)
      rw [hNe1, hNe2]; rfl
    · unfold lookupAll
      have hAtR : envMid (nextVid + 1) = some (liftFp16Tensor yChunk) := by
        rw [hPresLo (nextVid + 1) (by omega)]
        simp [env2, Env.set]
      rw [hAtR, hLookupRest]
      rfl
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | hMemR
      · exact ⟨dc, hDcPos, by simpa [hDcEq] using hYChunkSh⟩
      · exact hShapesRest t hMemR
    · simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift, hSumRest]
      have hGet1 : yChunk.shape.getD 1 0 = dc := by
        rw [hYChunkSh, hDcEq]; rfl
      rw [hGet1]; omega
    · intro k hk
      simp only [List.map_cons, concatLookup]
      have hGet1 : (liftFp16Tensor yChunk).shape.getD 1 0 = dc := by
        change yChunk.shape.getD 1 0 = dc
        rw [hYChunkSh, hDcEq]; rfl
      rw [hGet1]
      by_cases hKLt : k < dc
      · simp only [hKLt, ↓reduceIte]
        have hYSh : (liftFp16Tensor yChunk).shape = [1, dc, 1, 1] := by
          change yChunk.shape = [1, dc, 1, 1]; rw [hYChunkSh, hDcEq]
        have hProdChunk : shapeProd (liftFp16Tensor yChunk).shape = dc := by
          rw [hYSh]; simp [shapeProd]
        have hProdFull : shapeProd yFull.shape = c := by
          have hYFC := evalCoreReduceVal_meanHW_exists tvIn c h w hInSh hC hH hW
          rcases hYFC with ⟨y', hE', hSh', _⟩
          have hEq : yFull = y' := (List.cons.inj (Option.some.inj (hEvalFull.symm.trans hE'))).1
          rw [hEq, hSh']; simp [shapeProd]
        have hProdYChunk : shapeProd yChunk.shape = dc := hProdChunk
        refine ⟨liftFp16Tensor yChunk, k, dc, rfl, hYSh, hKLt, by omega, by omega, ?_⟩
        change CoreQuantScalar.fp16 (yChunk.data ⟨k, _⟩) = CoreQuantScalar.fp16 (yFull.data ⟨c0 + k, _⟩)
        exact congrArg CoreQuantScalar.fp16 (hYChunkData k (by omega) (by omega))
      · simp only [hKLt, ↓reduceIte]
        obtain ⟨srcT, localAx, dc', hCL, hSrcSh, hLocLt, hlt1, hlt2, hDat⟩ :=
          hConcatRest (k - dc) (by omega)
        have hAddEq : c1 + (k - dc) = c0 + k := by omega
        refine ⟨srcT, localAx, dc', hCL, hSrcSh, hLocLt, hlt1, hAddEq ▸ hlt2, ?_⟩
        rw [hDat]
        congr 1; congr 1; exact Fin.ext hAddEq
  · simp only [hLt, ↓reduceIte]
    refine ⟨envCore, [], Nat.le_refl _, (fun _ h => by cases h), rfl, fun _ _ => rfl, fun _ _ => rfl, rfl,
      (fun _ h => by cases h), (by simp only [List.foldl_nil]; omega), (fun k hk => by omega), fun h => False.elim h⟩
termination_by c - c0
decreasing_by
  exact hSub

theorem evalConcat_cGap_liftFp16
    (chunkYs : List (TensorVal UInt16)) (yFull : TensorVal UInt16) (c : Nat)
    (_hCPos : 0 < c) (hNonEmpty : chunkYs ≠ [])
    (hYFullSh : yFull.shape = [1, c, 1, 1])
    (hShapes : ∀ t ∈ chunkYs, ∃ dc, 0 < dc ∧ t.shape = [1, dc, 1, 1])
    (hSum : chunkYs.foldl (fun acc t => acc + t.shape.getD 1 0) 0 = c)
    (hConcat : ∀ (k : Nat), k < c →
      ∃ (srcT : TensorVal CoreQuantScalar) (localAx dc : Nat),
        concatLookup 1 (chunkYs.map liftFp16Tensor) k = some (srcT, localAx) ∧
        srcT.shape = [1, dc, 1, 1] ∧
        localAx < dc ∧
        ∃ (hlt : localAx < shapeProd srcT.shape) (hltF : 0 + k < shapeProd yFull.shape),
          srcT.data ⟨localAx, hlt⟩ = CoreQuantScalar.fp16 (yFull.data ⟨0 + k, hltF⟩)) :
    evalConcat 1 (chunkYs.map liftFp16Tensor) = some (liftFp16Tensor yFull) := by
  cases chunkYs with
  | nil => exact absurd rfl hNonEmpty
  | cons y0 rest =>
    obtain ⟨dc0, hDc0Pos, hY0Sh⟩ := hShapes y0 List.mem_cons_self
    let ts := (y0 :: rest).map liftFp16Tensor
    have hT0Sh : (liftFp16Tensor y0).shape = [1, dc0, 1, 1] := hY0Sh
    have hR : (liftFp16Tensor y0).shape.length = 4 := by rw [hT0Sh]; rfl
    have hAllPos0 : (liftFp16Tensor y0).shape.all (· > 0) = true := by
      rw [hT0Sh]; simp [hDc0Pos]
    have hCompat : (ts.all fun t =>
        t.shape.length == 4 &&
        t.shape.all (· > 0) &&
        (List.range 4).all fun i => i == 1 || t.shape.getD i 0 == (liftFp16Tensor y0).shape.getD i 0) = true := by
      rw [List.all_eq_true]
      intro t ht
      rw [List.mem_map] at ht
      rcases ht with ⟨u, huMem, rfl⟩
      obtain ⟨dcu, hDcuPos, hUSh⟩ := hShapes u huMem
      change (u.shape.length == 4 && u.shape.all (· > 0) &&
        (List.range 4).all fun i => i == 1 || u.shape.getD i 0 == (liftFp16Tensor y0).shape.getD i 0) = true
      rw [hUSh, hT0Sh]
      simp [List.range_succ, hDcuPos]
    have hSumTs : ts.foldl (fun acc t => acc + t.shape.getD 1 0) 0 = c := by
      simpa [ts, List.foldl_map, liftFp16Tensor] using hSum
    have hOutSh : ((List.range 4).map fun i =>
        if i == 1 then ts.foldl (fun acc t => acc + t.shape.getD 1 0) 0
        else (liftFp16Tensor y0).shape.getD i 0) = [1, c, 1, 1] := by
      rw [hSumTs, hT0Sh]
      simp [List.range_succ]
    have hN0Pos : 0 < shapeProd (liftFp16Tensor y0).shape := by
      rw [hT0Sh]; simp [shapeProd, hDc0Pos]
    have hCompat' : ((liftFp16Tensor y0 :: rest.map liftFp16Tensor).all fun t =>
        t.shape.length == 4 &&
        t.shape.all (· > 0) &&
        (List.range 4).all fun i => i == 1 || t.shape.getD i 0 == (liftFp16Tensor y0).shape.getD i 0) = true := hCompat
    unfold evalConcat
    simp only [List.map_cons, hR, hAllPos0, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, hCompat', hN0Pos, ↓reduceDIte]
    apply congrArg some
    have hShEq : ((List.range (liftFp16Tensor y0).shape.length).map fun i =>
        if i == 1 then ts.foldl (fun acc t => acc + t.shape.getD 1 0) 0
        else (liftFp16Tensor y0).shape.getD i 0) = yFull.shape := by
      rw [hR, hOutSh]; exact hYFullSh.symm
    have hMk : ∀ (sh1 sh2 : List Nat) (d1 : Fin (shapeProd sh1) → CoreQuantScalar)
        (d2 : Fin (shapeProd sh2) → CoreQuantScalar) (hS : sh1 = sh2),
        (∀ (i : Nat) (h1 : i < shapeProd sh1) (h2 : i < shapeProd sh2), d1 ⟨i, h1⟩ = d2 ⟨i, h2⟩) →
        (⟨sh1, d1⟩ : TensorVal CoreQuantScalar) = ⟨sh2, d2⟩ := by
      intro sh1 sh2 d1 d2 hS hD
      subst hS
      congr 1
      funext idx
      exact hD idx.val idx.isLt idx.isLt
    change _ = ({ shape := yFull.shape, data := fun idx => CoreQuantScalar.fp16 (yFull.data idx) } : TensorVal CoreQuantScalar)
    apply hMk _ _ _ _ hShEq
    intro i h1 h2
    have hiLt : i < c := by
      have : shapeProd yFull.shape = c := by
        rw [hYFullSh]; simp [shapeProd]
      omega
    have hOutSh' : ((List.range 4).map fun j =>
        if j == 1 then (liftFp16Tensor y0 :: rest.map liftFp16Tensor).foldl (fun acc t => acc + t.shape.getD 1 0) 0
        else (liftFp16Tensor y0).shape.getD j 0) = [1, c, 1, 1] := hOutSh
    have hUnf : unflatten ((List.range 4).map fun j =>
        if j == 1 then (liftFp16Tensor y0 :: rest.map liftFp16Tensor).foldl (fun acc t => acc + t.shape.getD 1 0) 0
        else (liftFp16Tensor y0).shape.getD j 0) i = [0, i, 0, 0] := by
      rw [hOutSh']
      simp only [unflatten, shapeProd, Nat.mul_one, Nat.div_eq_of_lt hiLt, Nat.mod_eq_of_lt hiLt,
        Nat.div_one, Nat.mod_one]
    obtain ⟨srcT, localAx, dcSrc, hCL, hSrcSh, hLocLt, hlt1, hlt2, hDat⟩ := hConcat i hiLt
    have hCL' : concatLookup 1 (liftFp16Tensor y0 :: rest.map liftFp16Tensor) i = some (srcT, localAx) := hCL
    dsimp only
    simp only [hUnf]
    have hAx : ([0, i, 0, 0] : List Nat).getD 1 0 = i := rfl
    rw [hAx, hCL']
    have hFIdx : flatIndex srcT.shape ((List.range 4).map fun j =>
        if j == 1 then localAx else ([0, i, 0, 0] : List Nat).getD j 0) = localAx := by
      rw [hSrcSh]
      simp [List.range_succ, flatIndex, shapeProd]
    dsimp only
    split
    · rename_i hlt'
      have hEqFin : (⟨flatIndex srcT.shape ((List.range 4).map fun j =>
          if j == 1 then localAx else ([0, i, 0, 0] : List Nat).getD j 0), hlt'⟩ : Fin (shapeProd srcT.shape)) =
          ⟨localAx, hlt1⟩ := Fin.ext hFIdx
      rw [hEqFin, hDat]
      change CoreQuantScalar.fp16 (yFull.data ⟨0 + i, hlt2⟩) = CoreQuantScalar.fp16 (yFull.data ⟨i, h2⟩)
      congr 1; congr 1; exact Fin.ext (Nat.zero_add i)
    · rename_i hNlt
      rw [hFIdx] at hNlt
      exact absurd hlt1 hNlt

theorem evalReshape_flatten_exists
    (x : TensorVal UInt16) (c : Nat)
    (hxSh : x.shape = [1, c, 1, 1]) (hC : 0 < c) :
    ∃ y : TensorVal UInt16,
      evalReshape #[1, c] x = some y ∧
      y.shape = [1, c] ∧
      ∀ idx, ∃ idx', y.data idx = x.data idx' := by
  have hProd : shapeProd (#[1, c] : Array Nat).toList = shapeProd x.shape := by
    rw [hxSh]; simp [shapeProd]
  have hAllPos : (#[1, c] : Array Nat).all (· > 0) = true := by
    rw [Array.all_eq_true]
    intro i hi
    have hi2 : i < 2 := hi
    cases i with
    | zero => simp
    | succ i' =>
      cases i' with
      | zero => simp [hC]
      | succ _ => omega
  refine ⟨{ shape := [1, c], data := fun idx => x.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProd⟩ }, ?_, rfl,
    fun idx => ⟨⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProd⟩, rfl⟩⟩
  simp only [evalReshape, hProd, ↓reduceDIte, hAllPos, ↓reduceIte]

theorem evalReshape_liftFp16Tensor (targetShape : Array Nat) (x y : TensorVal UInt16)
    (h : evalReshape targetShape x = some y) :
    evalReshape targetShape (liftFp16Tensor x) = some (liftFp16Tensor y) := by
  unfold evalReshape at h ⊢
  split at h
  · rename_i hProd
    split
    · split at h
      · rename_i hPos
        simp only [hPos, ↓reduceIte]
        cases h; rfl
      · cases h
    · rename_i hNot; exact absurd hProd hNot
  · cases h

theorem evalCoreConstVal_initSpec (spec : OnnxInitSpec) :
    let words := f16BytesToWords spec.fp16Bytes
    let tv : TensorVal UInt16 := {
      shape := spec.shape
      data := fun idx => words.getD idx.val 0x0000
    }
    coreFp16EvalCompute (.const (.fp16 spec.fp16Bytes)) [] [{ shape := spec.shape.toArray, dtype := .fp16 }] =
      some [tv] := by
  intro words tv
  have hPos : TensorType.hasPositiveDims { shape := spec.shape.toArray, dtype := .fp16 } = true := by
    unfold TensorType.hasPositiveDims
    have hAll := spec.posDims
    simp only [Array.all_eq_true, List.all_eq_true] at hAll ⊢
    intro i hi
    have hMem : spec.shape.toArray[i]'hi ∈ spec.shape := by simp
    exact hAll _ hMem
  have hWords : constPayloadToF16Words? (.fp16 spec.fp16Bytes) .fp16 (shapeProd spec.shape) = some words := by
    unfold constPayloadToF16Words?; simp [spec.bytesSize, words]
  simp only [coreFp16EvalCompute, List.toList_toArray, hPos, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, hWords]
  rfl

theorem evalCoreConvVal_of_geom
    (x w : TensorVal UInt16) (b? : Option (TensorVal UInt16))
    (outSh : List Nat) (inD outD : TensorDims)
    (kh kw sy sx : Nat) (pads : Array Nat) (groups : Nat)
    (pt' pl' : Nat) (isDw : Bool)
    (hInD : logicalToDims? x.shape = some inD)
    (hOutD : logicalToDims? outSh = some outD)
    (hPair : convShapePairOk x.shape outSh kh kw sy sx pads groups = true)
    (hGeom : checkCoreConvGeom? inD outD kh kw sy sx pads groups = some (pt', pl', isDw))
    (hWB : coreConvWBShapeOk w b? inD.c outD.c kh kw isDw = true) :
    (logicalToDims? outSh).isSome = true ∧
    ∃ y : TensorVal UInt16,
      evalCoreConvVal kh kw sy sx pads groups .none x w b?
        { shape := outSh.toArray, dtype := .fp16 } = some [y] ∧
      y.shape = outSh ∧
      ∀ idx, isF16NaN (y.data idx) = false := by
  refine ⟨by rw [hOutD]; rfl, ?_⟩
  let cinW' := if isDw then 1 else inD.c
  let tx := tensorValToTensorLogical inD x hInD
  let readIn (ch y0 x0 : Nat) : UInt16 :=
    if hc : ch < inD.c ∧ y0 < inD.h ∧ x0 < inD.w then
      tx ⟨ch, hc.1⟩ ⟨y0, hc.2.1⟩ ⟨x0, hc.2.2⟩
    else 0x0000
  let weightAt (oc ci tp : Nat) : UInt16 :=
    let idx := (oc * cinW' + ci) * (kh * kw) + tp
    if hi : idx < shapeProd w.shape then w.data ⟨idx, hi⟩ else 0x0000
  let bWords? : Option (Array UInt16) :=
    b?.map fun b =>
      Array.ofFn (n := outD.c) fun i =>
        if hi : i.val < shapeProd b.shape then b.data ⟨i.val, hi⟩ else 0x0000
  let biasAt (oc : Nat) : UInt16 :=
    match bWords? with
    | none => 0x0000
    | some b => b.getD oc 0x0000
  let outT : Tensor UInt16 outD := fun ch r col =>
    ConvActDesc.none.eval (evalNeConvPixel inD.h inD.w cinW' kh kw
      sy sx pt' pl' isDw readIn weightAt biasAt ch.val r.val col.val)
  let y : TensorVal UInt16 := tensorToTensorValLogical outSh outD hOutD outT
  refine ⟨y, ?_, rfl, fun idx => isF16NaN_q15ToFp16 _⟩
  unfold evalCoreConvVal
  have hFp : (DType.fp16 != DType.fp16) = false := rfl
  simp only [hFp, List.toList_toArray, hPair, Bool.not_true, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, extractConvAct?]
  split
  · rename_i inD2 outD2 actDesc hIn2 hOut2 hAct2
    have hEqIn : inD2 = inD := Option.some.inj (hIn2.symm.trans hInD)
    have hEqOut : outD2 = outD := Option.some.inj (hOut2.symm.trans hOutD)
    cases hAct2
    rcases hEqIn with rfl
    rcases hEqOut with rfl
    rw [hGeom]
    dsimp only
    rw [hWB]
    simp only [↓reduceIte, effectiveConvBias?, ConvActDesc.inputShift?]
    rfl
  · rename_i hContra
    exact False.elim (hContra inD outD .none hInD hOutD rfl)

private theorem except_ite_throw_jp {β : Type} {c : Bool} {e : String}
    {jp : Unit → Except String β} {r : β}
    (h : (if c = true then (throw e >>= jp) else jp ()) = .ok r) :
    c = false ∧ jp () = .ok r := by
  cases c with
  | true => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | false => exact ⟨rfl, by simpa using h⟩

theorem resolveOnnxConv_props
    {attrs : OnnxConvAttrs} {xSh wSh : List Nat} {bSh? : Option (List Nat)}
    {rc : ResolvedOnnxConv}
    (hRes : resolveOnnxConv attrs xSh wSh bSh? = .ok rc) :
    ∃ (cin hin win cout cinW kh kw pt pl pb pr pt' pl' : Nat)
      (isDw : Bool) (outD : TensorDims),
      xSh = [1, cin, hin, win] ∧
      wSh = [cout, cinW, kh, kw] ∧
      0 < cin ∧ 0 < hin ∧ 0 < win ∧ 0 < cout ∧
      rc.kh = kh ∧ rc.kw = kw ∧ rc.pads = #[pt, pl, pb, pr] ∧
      logicalToDims? xSh = some { c := cin, h := hin, w := win } ∧
      logicalToDims? rc.outShape = some outD ∧
      outD.c = cout ∧
      convShapePairOk xSh rc.outShape kh kw rc.sy rc.sx rc.pads rc.groups = true ∧
      checkCoreConvGeom? { c := cin, h := hin, w := win } outD kh kw rc.sy rc.sx rc.pads rc.groups =
        some (pt', pl', isDw) ∧
      cinW = (if isDw then 1 else cin) ∧
      (rc.groups = 1 → isDw = false ∧ cinW = cin) ∧
      (∀ bSh, bSh? = some bSh → bSh = [cout]) := by
  unfold resolveOnnxConv at hRes
  split at hRes
  · rename_i cin hin win cout cinW kh kw
    extract_lets groups jpBias jpGrp jpKS jp0 at hRes
    obtain ⟨_, hRes⟩ := except_ite_throw_jp hRes
    dsimp only [jp0] at hRes
    have hRes : jpKS () = .ok rc := by
      cases hKS : attrs.kernelShape? with
      | none => rw [hKS] at hRes; exact hRes
      | some ks => rcases ks with ⟨khA, kwA⟩; rw [hKS] at hRes; exact (except_ite_throw_jp hRes).2
    dsimp only [jpKS] at hRes
    obtain ⟨_, hRes⟩ := except_ite_throw_jp hRes
    dsimp only [jpGrp] at hRes
    have hBiasRes : (∀ bSh, bSh? = some bSh → bSh = [cout]) ∧ jpBias () = .ok rc := by
      cases bSh? with
      | none => exact ⟨(fun _ h => by cases h), hRes⟩
      | some bSh =>
        obtain ⟨hBNe, hNext⟩ := except_ite_throw_jp hRes
        exact ⟨(fun bSh' hEq => by cases hEq; simpa [bne_eq_false_iff_eq] using hBNe), hNext⟩
    obtain ⟨hBiasShape, hRes⟩ := hBiasRes
    dsimp -zeta -zetaHave only [jpBias] at hRes
    rcases hSt : attrs.strides?.getD (1, 1) with ⟨sy, sx⟩
    rw [hSt] at hRes
    dsimp -zeta -zetaHave only at hRes
    extract_lets jpPad at hRes
    have hPadRes : ∃ pt pl pb pr, jpPad (pt, pl, pb, pr) = .ok rc := by
      split at hRes
      · rcases hP : attrs.pads?.getD (0, 0, 0, 0) with ⟨pt, pl, pb, pr⟩
        rw [hP] at hRes
        exact ⟨pt, pl, pb, pr, by simpa [bind, Except.bind, pure, Except.pure] using hRes⟩
      · split at hRes
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hRes
        · split at hRes
          · exact ⟨0, 0, 0, 0, by simpa [bind, Except.bind, pure, Except.pure] using hRes⟩
          · split at hRes <;> exact ⟨_, _, _, _, by simpa [bind, Except.bind, pure, Except.pure] using hRes⟩
    obtain ⟨pt, pl, pb, pr, hRes⟩ := hPadRes
    dsimp -zeta -zetaHave only [jpPad] at hRes
    extract_lets hout wout outSh pads jpEnd jpPadChk at hRes
    obtain ⟨_, hRes⟩ := except_ite_throw_jp hRes
    dsimp -zeta -zetaHave only [jpPadChk] at hRes
    cases hInD : logicalToDims? [1, cin, hin, win] with
    | none => rw [hInD] at hRes; simp [throw, throwThe, MonadExceptOf.throw] at hRes
    | some inD =>
      rw [hInD] at hRes; dsimp -zeta -zetaHave only at hRes
      cases hOutD : logicalToDims? outSh with
      | none => rw [hOutD] at hRes; simp [throw, throwThe, MonadExceptOf.throw] at hRes
      | some outD =>
        rw [hOutD] at hRes; dsimp -zeta -zetaHave only at hRes
        cases hGeom : checkCoreConvGeom? inD outD kh kw sy sx pads groups with
        | none => rw [hGeom] at hRes; simp [throw, throwThe, MonadExceptOf.throw] at hRes
        | some cg =>
          rcases cg with ⟨pt', pl', isDw⟩
          rw [hGeom] at hRes; dsimp -zeta -zetaHave only at hRes
          extract_lets expectedCinW at hRes
          obtain ⟨hCinW, hPure⟩ := except_ite_throw_jp hRes
          dsimp -zeta -zetaHave only [jpEnd] at hPure
          cases hPure
          have hInDEq : inD = { c := cin, h := hin, w := win } := by
            simp only [logicalToDims?] at hInD
            split at hInD
            · exact (Option.some.inj hInD).symm
            · cases hInD
          subst hInDEq
          have hInPos := logicalToDims_pos hInD
          have hOutDC : outD.c = cout := by
            simp only [logicalToDims?, outSh] at hOutD
            split at hOutD
            · rw [← Option.some.inj hOutD]
            · cases hOutD
          have hOutPos : 0 < cout := hOutDC ▸ (logicalToDims_pos hOutD).1
          have hCinWEq : cinW = if isDw then 1 else cin := by
            simpa [expectedCinW, bne_eq_false_iff_eq] using hCinW
          have hGrp1Imp : groups = 1 → isDw = false ∧ cinW = cin := by
            intro hGrp1
            have hNotDw : isDw = false := by
              have hG := hGeom
              rw [hGrp1] at hG
              unfold checkCoreConvGeom? at hG
              have hL : pads.toList = [pt, pl, pb, pr] := rfl
              rw [hL] at hG; dsimp only at hG
              split at hG <;> split at hG <;> (cases hG) <;>
                (by_cases hc : cin > 1
                 · simp [beq_false_of_ne (by omega : 1 ≠ cin)]
                 · simp [decide_eq_false hc])
            exact ⟨hNotDw, by simpa [hNotDw] using hCinWEq⟩
          exact ⟨cin, hin, win, cout, cinW, kh, kw, pt, pl, pb, pr, pt', pl', isDw, outD,
            rfl, rfl, hInPos.1, hInPos.2.1, hInPos.2.2, hOutPos, rfl, rfl, rfl,
            rfl, hOutD, hOutDC, rfl, hGeom, hCinWEq, hGrp1Imp, hBiasShape⟩
  · simp [throw, throwThe, MonadExceptOf.throw] at hRes

theorem evalCoreConvVal_exists
    (attrs : OnnxConvAttrs) (x w : TensorVal UInt16) (b? : Option (TensorVal UInt16))
    (rc : ResolvedOnnxConv)
    (hRes : resolveOnnxConv attrs x.shape w.shape (b?.map (·.shape)) = .ok rc) :
    (logicalToDims? rc.outShape).isSome = true ∧
    ∃ y : TensorVal UInt16,
      evalCoreConvVal rc.kh rc.kw rc.sy rc.sx rc.pads rc.groups .none x w b?
        { shape := rc.outShape.toArray, dtype := .fp16 } = some [y] ∧
      y.shape = rc.outShape ∧
      ∀ idx, isF16NaN (y.data idx) = false := by
  obtain ⟨cin, hin, win, cout, cinW, kh, kw, pt, pl, pb, pr, pt', pl', isDw, outD,
    hX, hW, _, _, _, _, hKh, hKw, _, hInD, hOutD, hOutDC, hPair, hGeom, hCinWEq, _, hBiasSh⟩ :=
    resolveOnnxConv_props hRes
  have hWB : coreConvWBShapeOk w b? cin outD.c kh kw isDw = true := by
    unfold coreConvWBShapeOk
    rw [hW, hOutDC, hCinWEq]
    cases hB : b? with
    | none => simp
    | some b => simp [hBiasSh b.shape (by simp [hB])]
  rw [hKh, hKw]
  exact evalCoreConvVal_of_geom x w b? rc.outShape { c := cin, h := hin, w := win } outD
    kh kw rc.sy rc.sx rc.pads rc.groups pt' pl' isDw hInD hOutD hPair hGeom hWB

theorem evalCoreConvVal_exists_gemm
    (x w : TensorVal UInt16) (b? : Option (TensorVal UInt16)) (cin cout : Nat)
    (hXSh : x.shape = [1, cin]) (hWSh : w.shape = [cout, cin, 1, 1])
    (hBSh : ∀ b, b? = some b → b.shape = [cout])
    (hCinPos : 0 < cin) (hCoutPos : 0 < cout) :
    (logicalToDims? [1, cout]).isSome = true ∧
    ∃ y : TensorVal UInt16,
      evalCoreConvVal 1 1 1 1 #[0, 0, 0, 0] 1 .none x w b?
        { shape := #[1, cout], dtype := .fp16 } = some [y] ∧
      y.shape = [1, cout] ∧
      ∀ idx, isF16NaN (y.data idx) = false := by
  let inD : TensorDims := { c := cin, h := 1, w := 1 }
  let outD : TensorDims := { c := cout, h := 1, w := 1 }
  have hInD : logicalToDims? x.shape = some inD := by
    rw [hXSh]; unfold logicalToDims?; simp [hCinPos, inD]
  have hOutD : logicalToDims? [1, cout] = some outD := by
    unfold logicalToDims?; simp [hCoutPos, outD]
  have hGeom : checkCoreConvGeom? inD outD 1 1 1 1 #[0, 0, 0, 0] 1 = some (0, 0, false) := by
    unfold checkCoreConvGeom?; simp [inD, outD]
  have hWB : coreConvWBShapeOk w b? inD.c outD.c 1 1 false = true := by
    unfold coreConvWBShapeOk
    rw [hWSh]
    cases hB : b? with
    | none => simp [inD, outD]
    | some b =>
      have hb := hBSh b hB
      simp [inD, outD, hb]
  exact evalCoreConvVal_of_geom x w b? [1, cout] inD outD 1 1 1 1 #[0, 0, 0, 0] 1 0 0 false
    hInD hOutD (by rw [hXSh]; rfl) hGeom hWB

end Vane.Proofs.E2E
