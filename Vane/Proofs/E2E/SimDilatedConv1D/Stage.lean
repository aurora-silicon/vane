module

import Vane.Proofs.E2E.SimDenseResize
import Vane.Proofs.E2E.SimDilatedConv1D.Basic
public import Vane.Proofs.E2E.OnnxCoreSem
import Vane.Proofs.E2E.SimTensorOpsHelpers.ChannelRow
import Vane.Proofs.E2E.SimTensorOpsHelpers.Const

public section

/-!
# Dilated 1D Conv Stage (`Vane.Proofs.E2E.SimDilatedConv1D.Stage`)
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec

-- 3. Conv Stage & Master Dilated 1D Conv Simulation (`lowerConv1DDilated_sim`)
-- ============================================================================

@[expose]
def dilatedConvStage (baseName : String) (xDeintVid cin cout cinW k q d pLSub pRSub qOut groups nv1 : Nat)
    (wSpec : OnnxInitSpec) (bSpec? : Option OnnxInitSpec) : Nat × ValueId × List (IRNode CoreOp) :=
  if k <= 8 then
    let wVid := nv1
    let wNd : IRNode CoreOp := {
      name := s!"{baseName}_w", op := .const (.fp16 wSpec.fp16Bytes),
      inputs := #[], outputs := #[(wVid, { shape := #[cout, cinW, 1, k], dtype := .fp16 })]
    }
    let (nvW, cIns, wbNds) :=
      match bSpec? with
      | none => (nv1 + 1, #[xDeintVid, wVid], [wNd])
      | some bs =>
        let bVid := nv1 + 1
        let bNd : IRNode CoreOp := {
          name := s!"{baseName}_b", op := .const (.fp16 bs.fp16Bytes),
          inputs := #[], outputs := #[(bVid, { shape := #[cout], dtype := .fp16 })]
        }
        (nv1 + 2, #[xDeintVid, wVid, bVid], [wNd, bNd])
    let cVid := nvW
    let cNd : IRNode CoreOp := {
      name := s!"{baseName}_conv",
      op := .conv 1 k 1 1 #[0, pLSub, 0, pRSub] groups bSpec?.isSome .none,
      inputs := cIns, outputs := #[(cVid, { shape := #[1, cout, d, qOut], dtype := .fp16 })]
    }
    let (nvTr, yTrVid, trNds) := emitChunkedTransposeHW s!"{baseName}_yt" cVid cout d qOut (nvW + 1)
    (nvTr, yTrVid, wbNds ++ [cNd] ++ trNds)
  else
    let (nvX, xTVid, xTNds) := emitChunkedTransposeHW s!"{baseName}_xt" xDeintVid cin d q nv1
    let wVid := nvX
    let wNd : IRNode CoreOp := {
      name := s!"{baseName}_w", op := .const (.fp16 wSpec.fp16Bytes),
      inputs := #[], outputs := #[(wVid, { shape := #[cout, cinW, k, 1], dtype := .fp16 })]
    }
    let (nvW, cIns, wbNds) :=
      match bSpec? with
      | none => (nvX + 1, #[xTVid, wVid], xTNds ++ [wNd])
      | some bs =>
        let bVid := nvX + 1
        let bNd : IRNode CoreOp := {
          name := s!"{baseName}_b", op := .const (.fp16 bs.fp16Bytes),
          inputs := #[], outputs := #[(bVid, { shape := #[cout], dtype := .fp16 })]
        }
        (nvX + 2, #[xTVid, wVid, bVid], xTNds ++ [wNd, bNd])
    let cVid := nvW
    let cNd : IRNode CoreOp := {
      name := s!"{baseName}_conv",
      op := .conv k 1 1 1 #[pLSub, 0, pRSub, 0] groups bSpec?.isSome .none,
      inputs := cIns, outputs := #[(cVid, { shape := #[1, cout, qOut, d], dtype := .fp16 })]
    }
    (nvW + 1, cVid, wbNds ++ [cNd])

theorem dilatedConvStage_sim
    {baseName : String} {xDeintVid cin cout cinW k q d pLSub pRSub qOut groups nv1 : Nat}
    {wSpec : OnnxInitSpec} {bSpec? : Option OnnxInitSpec}
    {env1 : Env CoreQuantScalar} {xDeint y4Tr : TensorVal UInt16}
    (hc : 0 < cin) (hcout : 0 < cout) (hcinW : 0 < cinW) (hk : 0 < k)
    (hq : 0 < q) (hd : 0 < d) (hqOut : 0 < qOut)
    (hXDeintLt : xDeintVid < nv1)
    (hDeintEnv : env1 xDeintVid = some (liftFp16Tensor xDeint))
    (hDeintSh : xDeint.shape = [1, cin, d, q])
    (hY4TrSh : y4Tr.shape = [1, cout, qOut, d])
    (hW3 : wSpec.shape = [cout, cinW, k])
    (hBiasOk : ∀ bs, bSpec? = some bs → bs.shape = [cout])
    (hConvCase :
      let bOnnx? : Option (TensorVal UInt16) := bSpec?.map fun bs =>
        { shape := bs.shape, data := fun idx => (f16BytesToWords bs.fp16Bytes).getD idx.val 0x0000 }
      if k ≤ 8 then
        let w4 : TensorVal UInt16 := { shape := [cout, cinW, 1, k], data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000 }
        ∃ yc : TensorVal UInt16,
          evalCoreConvVal 1 k 1 1 #[0, pLSub, 0, pRSub] groups .none xDeint w4 bOnnx?
            { shape := #[1, cout, d, qOut], dtype := .fp16 } = some [yc] ∧
          yc.shape = [1, cout, d, qOut] ∧ evalTranspose #[0, 1, 3, 2] yc = some y4Tr
      else
        let w4 : TensorVal UInt16 := { shape := [cout, cinW, k, 1], data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000 }
        ∃ xT : TensorVal UInt16,
          evalTranspose #[0, 1, 3, 2] xDeint = some xT ∧ xT.shape = [1, cin, q, d] ∧
          evalCoreConvVal k 1 1 1 #[pLSub, 0, pRSub, 0] groups .none xT w4 bOnnx?
            { shape := #[1, cout, qOut, d], dtype := .fp16 } = some [y4Tr]) :
    let res := dilatedConvStage baseName xDeintVid cin cout cinW k q d pLSub pRSub qOut groups nv1 wSpec bSpec?
    ∃ env2 : Env CoreQuantScalar,
      res.1 = res.2.1 + 1 ∧
      nv1 ≤ res.2.1 ∧
      (∀ nd0 ∈ res.2.2, ∀ a, nd0.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem env1 res.2.2 = some env2 ∧
      env2 res.2.1 = some (liftFp16Tensor y4Tr) ∧
      (∀ v, v < nv1 → env2 v = env1 v) ∧
      (∀ v, res.1 ≤ v → env2 v = env1 v) := by
  dsimp only [dilatedConvStage]
  by_cases hK8 : k ≤ 8
  · simp only [hK8, ↓reduceIte] at hConvCase ⊢
    obtain ⟨yc, hEvC, hYCSh, hEvTr⟩ := hConvCase
    have hWPos : ([cout, cinW, 1, k] : List Nat).all (· > 0) = true := by simp [hcout, hcinW, hk]
    have hWProd : shapeProd [cout, cinW, 1, k] = shapeProd wSpec.shape := by rw [hW3]; simp [shapeProd]
    have hWNd := evalNode_const_fp16_init (nodeName := s!"{baseName}_w") (outVid := nv1) (envCur := env1) wSpec hWPos hWProd
    let w4 : TensorVal UInt16 := { shape := [cout, cinW, 1, k], data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000 }
    let envW := Env.set env1 nv1 (liftFp16Tensor w4)
    have hXDeintW : envW xDeintVid = some (liftFp16Tensor xDeint) := (Env.set_ne _ _ _ xDeintVid (by omega)).trans hDeintEnv
    cases hBS : bSpec? with
    | none =>
      simp only [hBS, Option.isSome_none, Option.map_none] at hEvC ⊢
      have hCNd := evalNode_conv_step (nodeName := s!"{baseName}_conv") (xVid := xDeintVid) (wVid := nv1) (outVid := nv1 + 1)
        (b? := none) (bVid? := none) (fun _ h => by cases h) (fun _ => rfl) hXDeintW (Env.set_eq env1 nv1 _) hEvC hYCSh
      let envC := Env.set envW (nv1 + 1) (liftFp16Tensor yc)
      cases hTr : emitChunkedTransposeHW s!"{baseName}_yt" (nv1 + 1) cout d qOut (nv1 + 2) with
      | mk nvTr pairTr =>
        cases pairTr with
        | mk yTrVid trNds =>
          obtain ⟨envTrMid, hNvTr, hLeTr, hNoLutTr, hEvTrNds, hPresTr, hHiTr⟩ :=
            emitChunkedTransposeHW_sim hTr hcout hd hqOut (Nat.lt_succ_self _) (Env.set_eq envW (nv1 + 1) _) hYCSh hEvTr
          have hLeTrN : nv1 ≤ yTrVid := Nat.le_trans (show nv1 ≤ nv1 + 2 by omega) hLeTr
          let env2 := Env.set envTrMid yTrVid (liftFp16Tensor y4Tr)
          dsimp only [Option.isSome_none] at hCNd
          refine ⟨env2, hNvTr, hLeTrN, ?_, ?_, Env.set_eq envTrMid yTrVid _, ?_, ?_⟩
          · intro nd0 hnd0 a
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd0
            rcases hnd0 with (rfl | rfl) | hT <;> first | (intro h; cases h) | exact hNoLutTr nd0 hT a
          · rw [evalNodes_append, evalNodes_append]; dsimp only [evalNodes]; rw [hWNd]; simp only [Option.bind_some]
            rw [hCNd]; simp only [Option.bind_some]; exact hEvTrNds
          · intro v hv; have hvN : (v : Nat) < nv1 := hv
            dsimp only [env2]; rw [Env.set_ne _ _ _ v (by omega), hPresTr v (by omega)]
            dsimp only [envC, envW]; rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega)]
          · intro v hv; have hvN : nvTr ≤ (v : Nat) := hv
            dsimp only [env2]
            have hYTrLt : yTrVid < v := Nat.lt_of_lt_of_le (hNvTr ▸ Nat.lt_succ_self _) hvN
            rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hYTrLt), hHiTr v (Nat.le_of_lt hYTrLt)]
            dsimp only [envC, envW]; rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega)]
    | some bs =>
      simp only [hBS, Option.isSome_some, Option.map_some] at hEvC ⊢
      have hBPos : ([cout] : List Nat).all (· > 0) = true := by simp [hcout]
      have hBProd : shapeProd [cout] = shapeProd bs.shape := by rw [hBiasOk bs hBS]
      have hBNd := evalNode_const_fp16_init (nodeName := s!"{baseName}_b") (outVid := nv1 + 1) (envCur := envW) bs hBPos hBProd
      let bTv : TensorVal UInt16 := { shape := [cout], data := fun idx => (f16BytesToWords bs.fp16Bytes).getD idx.val 0x0000 }
      have hBTvEq : bTv = { shape := bs.shape, data := fun idx => (f16BytesToWords bs.fp16Bytes).getD idx.val 0x0000 } := by
        apply tensorVal_ext_u16 (hBiasOk bs hBS).symm; intro i _ _; rfl
      let envWB := Env.set envW (nv1 + 1) (liftFp16Tensor bTv)
      have hEvC' : evalCoreConvVal 1 k 1 1 #[0, pLSub, 0, pRSub] groups .none xDeint w4 (some bTv)
          { shape := #[1, cout, d, qOut], dtype := .fp16 } = some [yc] := by rw [hBTvEq]; exact hEvC
      have hCNd := evalNode_conv_step (nodeName := s!"{baseName}_conv") (xVid := xDeintVid) (wVid := nv1) (outVid := nv1 + 2)
        (b? := some bTv) (bVid? := some (nv1 + 1))
        (fun b hb => ⟨nv1 + 1, rfl, by cases hb; exact Env.set_eq envW (nv1 + 1) _⟩) (fun h => by cases h)
        ((Env.set_ne _ _ _ xDeintVid (by omega)).trans hXDeintW) ((Env.set_ne _ _ _ nv1 (by omega)).trans (Env.set_eq env1 nv1 _))
        hEvC' hYCSh
      let envC := Env.set envWB (nv1 + 2) (liftFp16Tensor yc)
      cases hTr : emitChunkedTransposeHW s!"{baseName}_yt" (nv1 + 2) cout d qOut (nv1 + 3) with
      | mk nvTr pairTr =>
        cases pairTr with
        | mk yTrVid trNds =>
          obtain ⟨envTrMid, hNvTr, hLeTr, hNoLutTr, hEvTrNds, hPresTr, hHiTr⟩ :=
            emitChunkedTransposeHW_sim hTr hcout hd hqOut (Nat.lt_succ_self _) (Env.set_eq envWB (nv1 + 2) _) hYCSh hEvTr
          have hLeTrN : nv1 ≤ yTrVid := Nat.le_trans (show nv1 ≤ nv1 + 3 by omega) hLeTr
          let env2 := Env.set envTrMid yTrVid (liftFp16Tensor y4Tr)
          dsimp only [Option.isSome_some] at hCNd
          refine ⟨env2, hNvTr, hLeTrN, ?_, ?_, Env.set_eq envTrMid yTrVid _, ?_, ?_⟩
          · intro nd0 hnd0 a
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd0
            rcases hnd0 with ((rfl | rfl) | rfl) | hT <;> first | (intro h; cases h) | exact hNoLutTr nd0 hT a
          · rw [evalNodes_append, evalNodes_append]; dsimp only [evalNodes]; rw [hWNd]; dsimp only; rw [hBNd]
            simp only [Option.bind_some]; rw [hCNd]; simp only [Option.bind_some]; exact hEvTrNds
          · intro v hv; have hvN : (v : Nat) < nv1 := hv
            dsimp only [env2]; rw [Env.set_ne _ _ _ v (by omega), hPresTr v (by omega)]
            dsimp only [envC, envWB, envW]; rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega)]
          · intro v hv; have hvN : nvTr ≤ (v : Nat) := hv
            dsimp only [env2]
            have hYTrLt : yTrVid < v := Nat.lt_of_lt_of_le (hNvTr ▸ Nat.lt_succ_self _) hvN
            rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hYTrLt), hHiTr v (Nat.le_of_lt hYTrLt)]
            dsimp only [envC, envWB, envW]; rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega)]
  · simp only [hK8, ↓reduceIte] at hConvCase ⊢
    obtain ⟨xT, hEvXT, hXTSh, hEvC⟩ := hConvCase
    cases hXT : emitChunkedTransposeHW s!"{baseName}_xt" xDeintVid cin d q nv1 with
    | mk nvX pairX =>
      cases pairX with
      | mk xTVid xTNds =>
        obtain ⟨envXTMid, hNvX, hLeX, hNoLutX, hEvXTNds, hPresX, hHiX⟩ :=
          emitChunkedTransposeHW_sim hXT hc hd hq hXDeintLt hDeintEnv hDeintSh hEvXT
        let envXT := Env.set envXTMid xTVid (liftFp16Tensor xT)
        have hWPos : ([cout, cinW, k, 1] : List Nat).all (· > 0) = true := by simp [hcout, hcinW, hk]
        have hWProd : shapeProd [cout, cinW, k, 1] = shapeProd wSpec.shape := by rw [hW3]; simp [shapeProd]
        have hWNd := evalNode_const_fp16_init (nodeName := s!"{baseName}_w") (outVid := nvX) (envCur := envXT) wSpec hWPos hWProd
        let w4 : TensorVal UInt16 := { shape := [cout, cinW, k, 1], data := fun idx => (f16BytesToWords wSpec.fp16Bytes).getD idx.val 0x0000 }
        let envW := Env.set envXT nvX (liftFp16Tensor w4)
        have hXTW : envW xTVid = some (liftFp16Tensor xT) := (Env.set_ne _ _ _ xTVid (by omega)).trans (Env.set_eq envXTMid xTVid _)
        cases hBS : bSpec? with
        | none =>
          simp only [hBS, Option.isSome_none, Option.map_none] at hEvC ⊢
          have hCNd := evalNode_conv_step (nodeName := s!"{baseName}_conv") (xVid := xTVid) (wVid := nvX) (outVid := nvX + 1)
            (b? := none) (bVid? := none) (fun _ h => by cases h) (fun _ => rfl) hXTW (Env.set_eq envXT nvX _) hEvC hY4TrSh
          let env2 := Env.set envW (nvX + 1) (liftFp16Tensor y4Tr)
          dsimp only [Option.isSome_none] at hCNd
          refine ⟨env2, trivial, by omega, ?_, ?_, Env.set_eq envW (nvX + 1) _, ?_, ?_⟩
          · intro nd0 hnd0 a
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd0
            rcases hnd0 with (hX | rfl) | rfl <;> first | (intro h; cases h) | exact hNoLutX nd0 hX a
          · rw [evalNodes_append, evalNodes_append, hEvXTNds]; simp only [Option.bind_some]; dsimp only [evalNodes]
            rw [hWNd]; simp only [Option.bind_some]; rw [hCNd]
          · intro v hv; have hvN : (v : Nat) < nv1 := hv
            dsimp only [env2, envW, envXT]
            rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega), hPresX v hv]
          · intro v hv; have hvN : nvX + 1 + 1 ≤ (v : Nat) := hv
            dsimp only [env2, envW, envXT]
            have hXTLt : xTVid < v := Nat.lt_of_lt_of_le (show xTVid < nvX from hNvX ▸ Nat.lt_succ_self xTVid) (by omega)
            rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (Nat.ne_of_gt hXTLt), hHiX v (Nat.le_of_lt hXTLt)]
        | some bs =>
          simp only [hBS, Option.isSome_some, Option.map_some] at hEvC ⊢
          have hBPos : ([cout] : List Nat).all (· > 0) = true := by simp [hcout]
          have hBProd : shapeProd [cout] = shapeProd bs.shape := by rw [hBiasOk bs hBS]
          have hBNd := evalNode_const_fp16_init (nodeName := s!"{baseName}_b") (outVid := nvX + 1) (envCur := envW) bs hBPos hBProd
          let bTv : TensorVal UInt16 := { shape := [cout], data := fun idx => (f16BytesToWords bs.fp16Bytes).getD idx.val 0x0000 }
          have hBTvEq : bTv = { shape := bs.shape, data := fun idx => (f16BytesToWords bs.fp16Bytes).getD idx.val 0x0000 } := by
            apply tensorVal_ext_u16 (hBiasOk bs hBS).symm; intro i _ _; rfl
          let envWB := Env.set envW (nvX + 1) (liftFp16Tensor bTv)
          have hEvC' : evalCoreConvVal k 1 1 1 #[pLSub, 0, pRSub, 0] groups .none xT w4 (some bTv)
              { shape := #[1, cout, qOut, d], dtype := .fp16 } = some [y4Tr] := by rw [hBTvEq]; exact hEvC
          have hCNd := evalNode_conv_step (nodeName := s!"{baseName}_conv") (xVid := xTVid) (wVid := nvX) (outVid := nvX + 2)
            (b? := some bTv) (bVid? := some (nvX + 1))
            (fun b hb => ⟨nvX + 1, rfl, by cases hb; exact Env.set_eq envW (nvX + 1) _⟩) (fun h => by cases h)
            ((Env.set_ne _ _ _ xTVid (by omega)).trans hXTW) ((Env.set_ne _ _ _ nvX (by omega)).trans (Env.set_eq envXT nvX _))
            hEvC' hY4TrSh
          let env2 := Env.set envWB (nvX + 2) (liftFp16Tensor y4Tr)
          dsimp only [Option.isSome_some] at hCNd
          refine ⟨env2, trivial, by omega, ?_, ?_, Env.set_eq envWB (nvX + 2) _, ?_, ?_⟩
          · intro nd0 hnd0 a
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd0
            rcases hnd0 with (hX | rfl | rfl) | rfl <;> first | (intro h; cases h) | exact hNoLutX nd0 hX a
          · rw [evalNodes_append, evalNodes_append, hEvXTNds]; simp only [Option.bind_some]; dsimp only [evalNodes]
            rw [hWNd]; dsimp only; rw [hBNd]; simp only [Option.bind_some]; rw [hCNd]
          · intro v hv; have hvN : (v : Nat) < nv1 := hv
            dsimp only [env2, envWB, envW, envXT]
            rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega),
              Env.set_ne _ _ _ v (by omega), hPresX v hv]
          · intro v hv; have hvN : nvX + 2 + 1 ≤ (v : Nat) := hv
            dsimp only [env2, envWB, envW, envXT]
            have hXTLt : xTVid < v := Nat.lt_of_lt_of_le (show xTVid < nvX from hNvX ▸ Nat.lt_succ_self xTVid) (by omega)
            rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega),
              Env.set_ne _ _ _ v (Nat.ne_of_gt hXTLt), hHiX v (Nat.le_of_lt hXTLt)]

end Vane.Proofs.E2E
