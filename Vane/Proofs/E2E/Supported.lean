module

public import Vane.Spec.FrozenFusion
import Vane.Proofs.CoreIR
import Vane.Proofs.CoreFuse
import Vane.Proofs.ViewSimplify
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
public import Vane.Frontend.Lower

public section

/-!
# Supported CoreIR Invariants & Shape/Fusion Preservation (`Vane.Proofs.E2E.Supported`)
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Pool
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 3. Supported CoreIR Invariant (`Const`/`Relu`/`Clip`/`Add`/`Sub`/`Conv`) & Validator Bridge
-- ============================================================================

@[expose] def IsSupportedPeBin (bop : ElemBinaryOp) : Prop :=
  bop = .sub ∨ bop = .add ∨ bop = .mul

@[expose] def IsSupportedNeAct (neAct : Lut.NeActSpec) : Prop :=
  (neAct = .relu) ∨
  (∃ lspec desc, neAct = .lut lspec ∧ extractNeActOp? (.lut lspec) = some desc ∧
    (desc = .relu6 ∨ (∃ lo hi, desc = .clip lo hi) ∨ (∃ tbl preScale, desc = .generalLut tbl preScale none)))

@[expose] def IsSupportedConvAct (act : Conv.ConvActivation) : Prop :=
  act = .none ∨ act = .relu ∨
  (∃ lspec desc, act = .lut lspec ∧ extractNeActOp? (.lut lspec) = some desc ∧
    (desc = .relu6 ∨ (∃ lo hi, desc = .clip lo hi) ∨ (∃ tbl preScale, desc = .generalLut tbl preScale none)))

theorem checkUnshiftedGeneralLut_ok {opName : String} {lspec : Lut.LutSpec}
    (h : checkUnshiftedGeneralLut opName lspec = .ok ()) :
    ∃ tbl preScale, extractNeActOp? (.lut lspec) = some (.generalLut tbl preScale none) := by
  unfold checkUnshiftedGeneralLut at h
  cases hEx : extractNeActOp? (.lut lspec) with
  | none => simp [hEx] at h
  | some desc =>
    rw [hEx] at h
    cases desc with
    | generalLut tbl preScale shift? =>
      cases shift? with
      | none => exact ⟨tbl, preScale, rfl⟩
      | some _ => simp at h
    | _ => simp at h

theorem validateOnnxActShape_ok {opName : String} {sh : List Nat} {d : TensorDims}
    (h : validateOnnxActShape opName sh = .ok d) :
    logicalToDims? sh = some d ∧ (sh.length = 4 ∨ sh.length = 2) := by
  unfold validateOnnxActShape at h
  obtain ⟨hLen, h1⟩ := except_ite_throw_ok h
  cases hD : logicalToDims? sh with
  | none => simp [hD] at h1
  | some d' =>
    simp only [hD] at h1
    obtain ⟨⟨⟩, _, h2⟩ := except_bind_ok h1
    cases h2
    simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hLen
    exact ⟨rfl, hLen⟩

theorem resolveOnnxClip_props {loWord hiWord : UInt16}
    {actSpec : Lut.NeActSpec} {lo hi : UInt16}
    (h : resolveOnnxClip loWord hiWord = .ok (actSpec, lo, hi)) :
    IsSupportedNeAct actSpec ∧
    isFiniteNormF16 lo = true ∧
    isFiniteNormF16 hi = true ∧
    ∃ desc, extractNeActOp? actSpec = some desc ∧
      ∀ u, isF16NaN u = false → onnxFp16Clip lo hi u = desc.eval u := by
  unfold resolveOnnxClip at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨hNormOk, h2⟩ := except_ite_throw_ok h1
  obtain ⟨_, h3⟩ := except_ite_throw_ok h2
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hNormOk
  obtain ⟨hLoN, hHiN⟩ := hNormOk
  by_cases hR6 : (neNorm loWord == 0x0000 && neNorm hiWord == 0x4600) = true
  · simp only [hR6, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3
    rcases h3 with ⟨rfl, rfl, rfl⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hR6
    refine ⟨Or.inr ⟨.relu6, .relu6, rfl, rfl, Or.inl rfl⟩, hLoN, hHiN, .relu6, rfl, fun u hU => ?_⟩
    unfold onnxFp16Clip NeActOpDesc.eval
    rw [hU, hR6.1, hR6.2]; rfl
  · have hR6F : (neNorm loWord == 0x0000 && neNorm hiWord == 0x4600) = false :=
      Bool.eq_false_iff.mpr hR6
    simp only [hR6F, Bool.false_eq_true, ↓reduceIte] at h3
    cases hEx : extractNeActOp? (.lut (.clip (Float16.f16ToFloat (neNorm loWord)) (Float16.f16ToFloat (neNorm hiWord)))) with
    | none => simp [hEx] at h3
    | some desc =>
      rw [hEx] at h3
      cases desc with
      | clip lo' hi' =>
        dsimp only at h3
        by_cases hEq : (lo' == neNorm loWord && hi' == neNorm hiWord) = true
        · simp only [hEq, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3
          rcases h3 with ⟨rfl, rfl, rfl⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hEq
          rw [hEq.1, hEq.2] at hEx
          refine ⟨Or.inr ⟨.clip (Float16.f16ToFloat (neNorm loWord)) (Float16.f16ToFloat (neNorm hiWord)),
            .clip (neNorm loWord) (neNorm hiWord),
            rfl, hEx, Or.inr (Or.inl ⟨neNorm loWord, neNorm hiWord, rfl⟩)⟩,
            hLoN, hHiN, .clip (neNorm loWord) (neNorm hiWord), hEx, fun u hU => ?_⟩
          unfold onnxFp16Clip NeActOpDesc.eval
          rw [hU]; rfl
        · have hEqF : (lo' == neNorm loWord && hi' == neNorm hiWord) = false :=
            Bool.eq_false_iff.mpr hEq
          simp only [hEqF, Bool.false_eq_true, ↓reduceIte] at h3
          cases h3
      | copy | relu | relu6 | abs | sign | threshold _ | thresholdedRelu _
      | clampMax _ | clampMin _ | generalLut _ _ _ =>
        cases h3

/-- CoreIR operations that lower exclusively to pure-PE or layout-only tasks (no NE norm/act/conv
    or `.nePool`). For `requires_non_nan_inputs = false`, `.nePool` exclusion is enforced on the
    lowered ANE program via `aneProgHasNeNormOp` / `NotNeActOrConv`. -/
@[expose] def IsPurePeCoreOp (op : CoreOp) : Prop :=
  (∃ bop, IsSupportedPeBin bop ∧ op = CoreOp.elemBinary bop) ∨
  op = CoreOp.reduce .mean #[2, 3] true 0 ∨
  (∃ c, op = CoreOp.reshape #[1, c]) ∨
  (∃ kind kh kw sh sw pad excl inD gh gw,
    op = CoreOp.pool kind kh kw sh sw pad excl ∧
    (resolvePoolBackend { target := .h16, op := kind, dims := inD, kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl } = .ok (.pePool, gh, gw) ∨
     resolvePoolBackend { target := .h16, op := kind, dims := inD, kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl } = .ok (.peReduceGlobal, gh, gw)))

/-- Inductive predicate characterizing the CoreIR node shapes produced by verified ONNX lowering
    and preserved by `fuseConvActBitExactCore` / `dce` / `viewSimplify`. -/
inductive SupportedCoreNode (isConstVid : ValueId → Prop) (nd : IRNode CoreOp) : Prop where
  | lut (neAct : Lut.NeActSpec) (hAct : IsSupportedNeAct neAct)
      (hOp : nd.op = CoreOp.lut neAct)
  | elemBinary (bop : ElemBinaryOp) (hBop : IsSupportedPeBin bop)
      (hOp : nd.op = CoreOp.elemBinary bop)
      (hIns : ∀ x z, nd.inputs = #[x, z] → ¬ isConstVid x ∧ ¬ isConstVid z)
  | const (bytes : ByteArray) (hOp : nd.op = CoreOp.const (.fp16 bytes))
      (hOut : ∀ outId outTy, nd.outputs = #[(outId, outTy)] → isConstVid outId)
  | conv (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (hasBias : Bool)
      (act : Conv.ConvActivation) (hAct : IsSupportedConvAct act)
      (hOp : nd.op = CoreOp.conv kh kw sh sw pads groups hasBias act)
  | reduceMeanHW (hOp : nd.op = CoreOp.reduce .mean #[2, 3] true 0)
  | pool (kind : PoolKind) (kh kw sh sw : Nat) (pad : PoolPad) (excl : Bool)
      (hOp : nd.op = CoreOp.pool kind kh kw sh sw pad excl)
  | reshape1C (c : Nat) (hOp : nd.op = CoreOp.reshape #[1, c])
  | sliceC (c0 c1 h w : Nat) (hLt : c0 < c1)
      (hOp : nd.op = CoreOp.slice #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1])
  | concatC (hOp : nd.op = CoreOp.concat 1)
  | matmul (scaleBits : UInt16) (m n : Nat)
      (hOp : nd.op = CoreOp.matmul false false scaleBits)
      (hOutSh : ∀ outId outTy, nd.outputs = #[(outId, outTy)] → outTy.shape = #[1, m, n])

@[expose] def SupportedCoreNodes (isConstVid : ValueId → Prop) (nodes : List (IRNode CoreOp)) : Prop :=
  ∀ nd ∈ nodes, SupportedCoreNode isConstVid nd

@[expose] def ReshapePreserves (P : ValueId → Prop) (gNodes : List (IRNode CoreOp)) : Prop :=
  ∀ nd ∈ gNodes, ∀ c, nd.op = .reshape #[1, c] →
    ∀ x out outTy, nd.inputs = #[x] → nd.outputs = #[(out, outTy)] →
    P x → P out

@[expose] def AliasForwardOf (gNodes : List (IRNode CoreOp)) (aEnv : CoreAliasEnv) : Prop :=
  ∀ v (P : ValueId → Prop), ReshapePreserves P gNodes → P (resolveAlias aEnv v) → P v

@[expose] def ReshapeInputsExact4D (g : SSAGraph CoreOp) : Prop :=
  (∀ nd ∈ g.nodes.toList, ∀ c, nd.op = .reshape #[1, c] →
    (∀ outId outTy, nd.outputs = #[(outId, outTy)] → outTy.shape.toList = [1, c]) ∧
    (∀ inId, nd.inputs = #[inId] →
      (∀ inp ∈ g.inputs.toList, inp.1 = inId → inp.2.2.shape.toList = [1, c, 1, 1]) ∧
      (∀ pnd ∈ g.nodes.toList, ∀ outTy, (inId, outTy) ∈ pnd.outputs.toList → outTy.shape.toList = [1, c, 1, 1]))) ∧
  (∀ nd ∈ g.nodes.toList, ∀ c0 c1 h w, nd.op = .slice #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1] →
    ∀ inId, nd.inputs = #[inId] →
      (∀ inp ∈ g.inputs.toList, inp.1 = inId → ∃ cIn, inp.2.2.shape.toList = [1, cIn, h, w] ∧ (c0 ≠ 0 ∨ c1 ≠ cIn)) ∧
      (∀ pnd ∈ g.nodes.toList, ∀ outTy, (inId, outTy) ∈ pnd.outputs.toList → ∃ cIn, outTy.shape.toList = [1, cIn, h, w] ∧ (c0 ≠ 0 ∨ c1 ≠ cIn)))

theorem reshapeInputsExact4D_of_sublist {g g' : SSAGraph CoreOp}
    (hResh : ReshapeInputsExact4D g)
    (hInEq : g'.inputs = g.inputs)
    (hSub : ∀ nd ∈ g'.nodes.toList, nd ∈ g.nodes.toList) :
    ReshapeInputsExact4D g' := by
  refine ⟨fun nd hMem c hOp => ?_, fun nd hMem c0 c1 h w hOp inId hIns => ?_⟩
  · obtain ⟨hO, hI⟩ := hResh.1 nd (hSub nd hMem) c hOp
    refine ⟨hO, fun inId hIns => ?_⟩
    obtain ⟨hInp, hNd⟩ := hI inId hIns
    exact ⟨fun inp hM => hInp inp (hInEq ▸ hM), fun pnd hPnd => hNd pnd (hSub pnd hPnd)⟩
  · obtain ⟨hInp, hNd⟩ := hResh.2 nd (hSub nd hMem) c0 c1 h w hOp inId hIns
    exact ⟨fun inp hM => hInp inp (hInEq ▸ hM), fun pnd hPnd => hNd pnd (hSub pnd hPnd)⟩

@[expose] def EnvMatchesGraph (g : SSAGraph CoreOp) (env : CoreShapeEnv) : Prop :=
  ∀ v logSh d, lookupLogicalShape env v = some (logSh, d) →
    logicalToDims? logSh = some d ∧
    ((∃ inp ∈ g.inputs.toList, inp.1 = v ∧ inp.2.2.shape.toList = logSh) ∨
     (∃ nd ∈ g.nodes.toList, ∃ outTy, (v, outTy) ∈ nd.outputs.toList ∧ outTy.shape.toList = logSh))

@[expose] def AliasEnvInv (env : CoreShapeEnv) (aEnv : CoreAliasEnv) : Prop :=
  (∀ v, resolveAlias aEnv v ≠ v → (lookupLogicalShape env v).isSome = true) ∧
  (∀ v, (lookupLogicalShape env v).isSome = true →
    (lookupLogicalShape env (resolveAlias aEnv v)).isSome = true) ∧
  (∀ v, resolveAlias aEnv (resolveAlias aEnv v) = resolveAlias aEnv v)

/-- Inductive predicate characterizing the `DagAneNode` shapes extracted from `SupportedCoreNodes`. -/
inductive SupportedDagNode (gNodes : List (IRNode CoreOp)) : DagAneNode → Prop where
  | unaryNeAct (inId outId : ValueId) (d : TensorDims) (act : NeActOpDesc) :
      SupportedDagNode gNodes (DagAneNode.unary inId outId d (.neAct act))
  | neConv (inId outId : ValueId) (inD outD : TensorDims)
      (kh kw sy sx pt pl : Nat) (isDw : Bool)
      (w : Array UInt16) (b? : Option (Array UInt16)) (act : ConvActDesc)
      (hx vy : Nat) (ep : Bool) :
      SupportedDagNode gNodes
        (DagAneNode.neConv inId outId inD outD kh kw sy sx pt pl isDw w b? act hx vy ep)
  | binary (rX rZ origX origZ outId : ValueId) (xD zD outD : TensorDims)
      (bop : ElemBinaryOp) (peOp : PeBinOp)
      (hBop : IsSupportedPeBin bop)
      (hPeOp : coreBinaryToPeBinOp? bop = some peOp)
      (hAlias : ∀ P, ReshapePreserves P gNodes → (P rX → P origX) ∧ (P rZ → P origZ))
      (nd : IRNode CoreOp) (hNdMem : nd ∈ gNodes)
      (hNdOp : nd.op = .elemBinary bop) (hNdIn : nd.inputs = #[origX, origZ])
      (outTy : TensorType) (hNdOut : nd.outputs = #[(outId, outTy)]) :
      SupportedDagNode gNodes (DagAneNode.binary rX rZ outId xD zD outD peOp false)
  | peReduce (rIn origIn outId : ValueId) (inD outD : TensorDims) (rKind : PeReduceKind)
      (hAlias : ∀ P, ReshapePreserves P gNodes → (P rIn → P origIn))
      (nd : IRNode CoreOp) (hNdMem : nd ∈ gNodes)
      (hNdOp : nd.op = .reduce .mean #[2, 3] true 0 ∨
        ∃ kind kh kw sh sw pad excl gh gw,
          nd.op = .pool kind kh kw sh sw pad excl ∧
          resolvePoolBackend { target := .h16, op := kind, dims := inD, kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl } = .ok (.peReduceGlobal, gh, gw))
      (hNdIn : nd.inputs = #[origIn])
      (outTy : TensorType) (hNdOut : nd.outputs = #[(outId, outTy)]) :
      SupportedDagNode gNodes (DagAneNode.peReduce rIn outId inD outD false true rKind)
  | pePool (rIn origIn outId : ValueId) (inD outD : TensorDims)
      (kh kw sy sx pt pl : Nat) (pKind : PePoolKind)
      (kind : PoolKind) (sh sw : Nat) (pad : PoolPad) (excl : Bool) (gh gw : PoolAxisGeom)
      (hRes : resolvePoolBackend { target := .h16, op := kind, dims := inD, kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl } = .ok (.pePool, gh, gw))
      (hAlias : ∀ P, ReshapePreserves P gNodes → (P rIn → P origIn))
      (nd : IRNode CoreOp) (hNdMem : nd ∈ gNodes)
      (hNdOp : nd.op = .pool kind kh kw sh sw pad excl) (hNdIn : nd.inputs = #[origIn])
      (outTy : TensorType) (hNdOut : nd.outputs = #[(outId, outTy)]) :
      SupportedDagNode gNodes (DagAneNode.pePool rIn outId inD outD kh kw sy sx pt pl pKind)
  | nePool (inId outId : ValueId) (inD outD : TensorDims)
      (kh kw sy sx pt pl : Nat) (nKind : NePoolKind) :
      SupportedDagNode gNodes (DagAneNode.nePool inId outId inD outD kh kw sy sx pt pl nKind)
  | cSlice (inId outId : ValueId) (inD outD : TensorDims) (cStart : Nat)
      (hStrict : cStart ≠ 0 ∨ outD ≠ inD) :
      SupportedDagNode gNodes (DagAneNode.cSlice inId outId inD outD cStart)
  | cConcat (inIds : List ValueId) (outId : ValueId) (inDs : List TensorDims) (outD : TensorDims) :
      SupportedDagNode gNodes (DagAneNode.cConcat inIds outId inDs outD)
  | neMatmul (aId bId outId : ValueId) (heads m k n m0 totalM : Nat) (scaleBits : UInt16) :
      SupportedDagNode gNodes (DagAneNode.neMatmul aId bId outId heads m k n m0 totalM scaleBits)
  | matmulJoin (inIds : List ValueId) (outId : ValueId) (heads totalM n : Nat) (sliceMs : List Nat) :
      SupportedDagNode gNodes (DagAneNode.matmulJoin inIds outId heads totalM n sliceMs)

@[expose] def isConstVidOfNodes (nodes : List (IRNode CoreOp)) (v : ValueId) : Prop :=
  ∃ cnd ∈ nodes, (∃ bytes, cnd.op = CoreOp.const (.fp16 bytes)) ∧
    ∃ outTy, cnd.outputs = #[(v, outTy)]

@[expose] def LowerSupInv (acc : List (IRNode CoreOp)) (nextVid : Nat) (mp : OnnxLowerMap) : Prop :=
  SupportedCoreNodes (isConstVidOfNodes acc) acc ∧
  (∀ nm vid sh isC, lookupLowerMap mp nm = some (vid, sh, isC) →
    vid < nextVid ∧ (isC = false → ¬ isConstVidOfNodes acc vid)) ∧
  (∀ nd ∈ acc, ∀ bop x z, nd.op = CoreOp.elemBinary bop → nd.inputs = #[x, z] →
    x < nextVid ∧ z < nextVid) ∧
  (∀ nd ∈ acc, ∀ v outTy, nd.outputs = #[(v, outTy)] → v < nextVid)

-- ============================================================================
-- Inversion lemmas for `Vane.Frontend.Lower` validation and shape helpers
-- ============================================================================

theorem checkOutFresh_ok {opName : String} {mp : OnnxLowerMap} {outName : String}
    (h : checkOutFresh opName mp outName = .ok ()) :
    outName.isEmpty = false ∧ (lookupLowerMap mp outName).isSome = false := by
  unfold checkOutFresh at h
  obtain ⟨hNe, h1⟩ := except_ite_throw_ok h
  obtain ⟨hNotDup, _⟩ := except_ite_throw_ok h1
  exact ⟨hNe, hNotDup⟩

theorem lookupActivation_ok {opName : String} {mp : OnnxLowerMap} {name : String}
    {vid : ValueId} {sh : List Nat}
    (h : lookupActivation opName mp name = .ok (vid, sh)) :
    lookupLowerMap mp name = some (vid, sh, false) := by
  unfold lookupActivation at h
  cases hLu : lookupLowerMap mp name with
  | none => simp [hLu] at h
  | some triple =>
    rcases triple with ⟨v, s, isC⟩
    simp only [hLu] at h
    obtain ⟨hNotC, hPure⟩ := except_ite_throw_ok h
    cases hPure
    simp [hNotC]

theorem lookupConstTensor_ok {opName : String} {mp : OnnxLowerMap} {name : String}
    {vid : ValueId} {sh : List Nat}
    (h : lookupConstTensor opName mp name = .ok (vid, sh)) :
    lookupLowerMap mp name = some (vid, sh, true) := by
  unfold lookupConstTensor at h
  cases hLu : lookupLowerMap mp name with
  | none => simp [hLu] at h
  | some triple =>
    rcases triple with ⟨v, s, isC⟩
    simp only [hLu] at h
    obtain ⟨hNotNotC, hPure⟩ := except_ite_throw_ok h
    cases hPure
    have hIsC : isC = true := by cases isC <;> simp at hNotNotC ⊢
    simp [hIsC]

theorem lookupOptionalConstInit_ok {opName : String} {mp : OnnxLowerMap}
    {name? : Option String} {info? : Option (ValueId × List Nat)}
    (h : lookupOptionalConstInit opName mp name? = .ok info?) :
    (name? = none ∧ info? = none) ∨
    (∃ nm vid sh, name? = some nm ∧ info? = some (vid, sh) ∧
      lookupLowerMap mp nm = some (vid, sh, true)) := by
  unfold lookupOptionalConstInit at h
  cases name? with
  | none => cases h; exact Or.inl ⟨rfl, rfl⟩
  | some nm =>
    obtain ⟨⟨vid, sh⟩, hConst, hPure⟩ := except_bind_ok h
    cases hPure
    exact Or.inr ⟨nm, vid, sh, rfl, rfl, lookupConstTensor_ok hConst⟩

theorem expectShape1CHW_ok {opName : String} {sh : List Nat} {c h w : Nat}
    (hOk : expectShape1CHW opName sh = .ok (c, h, w)) :
    sh = [1, c, h, w] := by
  unfold expectShape1CHW at hOk
  split at hOk
  · cases hOk; rfl
  · cases hOk

theorem expectShape1C11_ok {opName : String} {sh : List Nat} {c : Nat}
    (hOk : expectShape1C11 opName sh = .ok c) :
    sh = [1, c, 1, 1] := by
  unfold expectShape1C11 at hOk
  split at hOk
  · cases hOk; rfl
  · cases hOk

theorem expectShape1C_ok {opName : String} {sh : List Nat} {c : Nat}
    (hOk : expectShape1C opName sh = .ok c) :
    sh = [1, c] := by
  unfold expectShape1C at hOk
  split at hOk
  · cases hOk; rfl
  · cases hOk

theorem expectShape2D_ok {opName : String} {sh : List Nat} {r c : Nat}
    (hOk : expectShape2D opName sh = .ok (r, c)) :
    sh = [r, c] := by
  unfold expectShape2D at hOk
  split at hOk
  · cases hOk; rfl
  · cases hOk

theorem checkGemmBiasShape_ok {cInfo? : Option (ValueId × List Nat)} {cout : Nat}
    (hOk : checkGemmBiasShape cInfo? cout = .ok ()) :
    ∀ c, cInfo? = some c → c.2 = [cout] := by
  intro c hc
  unfold checkGemmBiasShape at hOk
  rw [hc] at hOk
  rcases c with ⟨cVid, cSh⟩
  dsimp only at hOk
  split at hOk
  · cases hOk
  · rename_i hF; simpa [bne_eq_false_iff_eq] using hF

-- ============================================================================
-- CoreIR Supported Node Invariants
-- ============================================================================

theorem isConstVidOfNodes_cons_nonConst {acc : List (IRNode CoreOp)} {nd : IRNode CoreOp}
    (hNonC : ∀ bytes, nd.op ≠ CoreOp.const (.fp16 bytes)) (v : ValueId) :
    isConstVidOfNodes (nd :: acc) v ↔ isConstVidOfNodes acc v := by
  constructor
  · rintro ⟨cnd, hMem, ⟨b, hOp⟩, hOut⟩
    rcases List.mem_cons.mp hMem with rfl | hOld
    · exact absurd hOp (hNonC b)
    · exact ⟨cnd, hOld, ⟨b, hOp⟩, hOut⟩
  · rintro ⟨cnd, hMem, hOp, hOut⟩
    exact ⟨cnd, List.mem_cons_of_mem _ hMem, hOp, hOut⟩

theorem supportedCoreNode_mono_const {P Q : ValueId → Prop} {nd : IRNode CoreOp}
    (hPos : ∀ v, P v → Q v)
    (hNeg : ∀ bop x z, nd.op = CoreOp.elemBinary bop → nd.inputs = #[x, z] →
      (Q x → P x) ∧ (Q z → P z))
    (h : SupportedCoreNode P nd) : SupportedCoreNode Q nd := by
  cases h with
  | lut neAct hAct hOp => exact .lut neAct hAct hOp
  | elemBinary bop hBop hOp hIns =>
    exact .elemBinary bop hBop hOp fun x z hI =>
      let ⟨hx, hz⟩ := hNeg bop x z hOp hI
      ⟨fun hQ => (hIns x z hI).1 (hx hQ), fun hQ => (hIns x z hI).2 (hz hQ)⟩
  | const bytes hOp hOut =>
    exact .const bytes hOp fun o t hO => hPos o (hOut o t hO)
  | conv kh kw sh sw pads groups hasBias act hAct hOp =>
    exact .conv kh kw sh sw pads groups hasBias act hAct hOp
  | reduceMeanHW hOp => exact .reduceMeanHW hOp
  | pool kind kh kw sh sw pad excl hOp => exact .pool kind kh kw sh sw pad excl hOp
  | reshape1C c hOp => exact .reshape1C c hOp
  | sliceC c0 c1 h w hLt hOp => exact .sliceC c0 c1 h w hLt hOp
  | concatC hOp => exact .concatC hOp
  | matmul scaleBits m n hOp hOutSh => exact .matmul scaleBits m n hOp hOutSh

theorem supportedCoreNode_iff_const {P Q : ValueId → Prop} {nd : IRNode CoreOp}
    (hIff : ∀ v, P v ↔ Q v) (h : SupportedCoreNode P nd) : SupportedCoreNode Q nd :=
  supportedCoreNode_mono_const (fun v => (hIff v).mp)
    (fun _ x z _ _ => ⟨(hIff x).mpr, (hIff z).mpr⟩) h

theorem buildGapSplitChunks_props
    (baseName : String) (inVid : ValueId) (c h w c0 nextVid : Nat)
    (_hC0Le : c0 ≤ c) (hCBig : maxMultiPassPeReduceChannels < c) :
    let res := buildGapSplitChunks baseName inVid c h w c0 nextVid
    nextVid ≤ res.1 ∧
    (∀ nd ∈ res.2.1,
      (∀ bytes, nd.op ≠ CoreOp.const (.fp16 bytes)) ∧
      (∀ bop, nd.op ≠ CoreOp.elemBinary bop) ∧
      (∀ c', nd.op ≠ CoreOp.reshape #[1, c']) ∧
      ((∃ sc0 sc1, sc0 < sc1 ∧ (sc0 ≠ 0 ∨ sc1 ≠ c) ∧
          nd.op = CoreOp.slice #[0, sc0, 0, 0] #[1, sc1, h, w] #[1, 1, 1, 1] ∧
          nd.inputs = #[inVid]) ∨
        nd.op = CoreOp.reduce .mean #[2, 3] true 0) ∧
      (∀ v outTy, (v, outTy) ∈ nd.outputs.toList → nextVid ≤ v ∧ v < res.1)) := by
  unfold buildGapSplitChunks
  by_cases hLt : c0 < c
  · simp only [hLt, ↓reduceIte]
    let dc := min maxMultiPassPeReduceChannels (c - c0)
    let c1 := c0 + dc
    have hDcPos : 0 < dc := by
      simp only [dc, maxMultiPassPeReduceChannels]; omega
    have hDcLeMax : dc ≤ maxMultiPassPeReduceChannels := Nat.min_le_left _ _
    have hC1Le : c1 ≤ c := by
      simp only [c1, dc]; omega
    have hSub : c - c1 < c - c0 := by omega
    have ih := buildGapSplitChunks_props baseName inVid c h w c1 (nextVid + 2) hC1Le hCBig
    obtain ⟨hLeRest, hRestProps⟩ := ih
    refine ⟨Nat.le_trans (Nat.le_add_right _ 2) hLeRest, fun nd hMem => ?_⟩
    rcases List.mem_cons.mp hMem with rfl | hMem1
    · refine ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
        Or.inl ⟨c0, c1, by omega, by omega, rfl, rfl⟩, fun v outTy hOut => ?_⟩
      simp only [List.mem_singleton, Prod.mk.injEq] at hOut
      rcases hOut with ⟨rfl, _⟩
      exact ⟨Nat.le_refl _, Nat.lt_of_lt_of_le (by omega) hLeRest⟩
    · rcases List.mem_cons.mp hMem1 with rfl | hRestMem
      · refine ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
          Or.inr rfl, fun v outTy hOut => ?_⟩
        simp only [List.mem_singleton, Prod.mk.injEq] at hOut
        rcases hOut with ⟨rfl, _⟩
        exact ⟨Nat.le_succ _, Nat.lt_of_lt_of_le (by omega) hLeRest⟩
      · obtain ⟨hNC, hNB, hNR, hOp, hOut⟩ := hRestProps nd hRestMem
        exact ⟨hNC, hNB, hNR, hOp, fun v outTy hO => by
          obtain ⟨hLo, hHi⟩ := hOut v outTy hO
          exact ⟨by omega, hHi⟩⟩
  · simp only [hLt, ↓reduceIte]
    exact ⟨Nat.le_refl _, fun _ hm => by cases hm⟩
termination_by c - c0
decreasing_by
  exact hSub

theorem lowerSupInv_step_nonConst
    {acc : List (IRNode CoreOp)} {nextVid : Nat} {mp : OnnxLowerMap}
    {outName : String} {outShape : List Nat} {outTy : TensorType} {coreNd : IRNode CoreOp}
    (hInv : LowerSupInv acc nextVid mp)
    (hNonC : ∀ bytes, coreNd.op ≠ CoreOp.const (.fp16 bytes))
    (hOut : coreNd.outputs = #[(nextVid, outTy)])
    (hSupNd : SupportedCoreNode (isConstVidOfNodes acc) coreNd)
    (hBinIn : ∀ bop x z, coreNd.op = CoreOp.elemBinary bop → coreNd.inputs = #[x, z] →
      x < nextVid ∧ z < nextVid) :
    LowerSupInv (coreNd :: acc) (nextVid + 1) ((outName, nextVid, outShape, false) :: mp) := by
  have hIff := @isConstVidOfNodes_cons_nonConst acc coreNd hNonC
  refine ⟨fun x hx => ?_, fun nm vid sh isC hLu => ?_, fun n hn bop x z hOp hIns => ?_, fun n hn v oTy hO => ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hOld
    · exact supportedCoreNode_iff_const (fun v => (hIff v).symm) hSupNd
    · exact supportedCoreNode_iff_const (fun v => (hIff v).symm) (hInv.1 x hOld)
  · unfold lookupLowerMap at hLu
    by_cases hEq : (outName == nm) = true
    · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
      rcases hLu with ⟨rfl, rfl, rfl⟩
      refine ⟨Nat.lt_succ_self _, fun _ hC => ?_⟩
      obtain ⟨cnd, hMem, _, outTy, hO⟩ := (hIff nextVid).mp hC
      exact absurd (hInv.2.2.2 cnd hMem nextVid outTy hO) (Nat.lt_irrefl _)
    · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
      rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
      obtain ⟨hLt, hNC⟩ := hInv.2.1 nm vid sh isC hLu
      exact ⟨Nat.lt_succ_of_lt hLt, fun hFalse hC => hNC hFalse ((hIff vid).mp hC)⟩
  · rcases List.mem_cons.mp hn with rfl | hOld
    · obtain ⟨hx, hz⟩ := hBinIn bop x z hOp hIns
      exact ⟨Nat.lt_succ_of_lt hx, Nat.lt_succ_of_lt hz⟩
    · obtain ⟨hx, hz⟩ := hInv.2.2.1 n hOld bop x z hOp hIns
      exact ⟨Nat.lt_succ_of_lt hx, Nat.lt_succ_of_lt hz⟩
  · rcases List.mem_cons.mp hn with rfl | hOld
    · rw [hOut] at hO
      have hL := congrArg Array.toList hO
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hL
      rw [← hL.1]; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hInv.2.2.2 n hOld v oTy hO)

-- ============================================================================
-- Per-op `LowerSupInv` preservation lemmas
-- ============================================================================

private theorem lowerRelu_supported {acc : List (IRNode CoreOp)}
    {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nd : OnnxNode} {coreNds : List (IRNode CoreOp)}
    (hInv : LowerSupInv acc nextVid mp)
    (h : lowerRelu nextVid mp nd = .ok (nextVid', mp', coreNds)) :
    LowerSupInv (coreNds.reverse ++ acc) nextVid' mp' := by
  unfold lowerRelu at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨_, h2⟩ := except_ite_throw_ok h1
  obtain ⟨⟨⟩, _, h3⟩ := except_bind_ok h2
  obtain ⟨⟨inVid, inShape⟩, _, h4⟩ := except_bind_ok h3
  cases h4
  exact lowerSupInv_step_nonConst hInv (fun _ hC => by cases hC) rfl
    (.lut .relu (Or.inl rfl) rfl) (fun _ _ _ hO => by cases hO)

private theorem lowerClip_supported {acc : List (IRNode CoreOp)}
    {inits : List OnnxInitSpec} {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nd : OnnxNode} {coreNds : List (IRNode CoreOp)}
    (hInv : LowerSupInv acc nextVid mp)
    (h : lowerClip inits nextVid mp nd = .ok (nextVid', mp', coreNds)) :
    LowerSupInv (coreNds.reverse ++ acc) nextVid' mp' := by
  unfold lowerClip at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨_, h2⟩ := except_ite_throw_ok h1
  obtain ⟨⟨⟩, _, h3⟩ := except_bind_ok h2
  obtain ⟨⟨inVid, inShape⟩, _, h4⟩ := except_bind_ok h3
  cases hMin : lookupOnnxInitSpec inits nd.inputs[1]! with
  | none => simp [hMin] at h4
  | some minSpec =>
    simp only [hMin] at h4
    cases hMax : lookupOnnxInitSpec inits nd.inputs[2]! with
    | none => simp [hMax] at h4
    | some maxSpec =>
      simp only [hMax] at h4
      obtain ⟨_, h5⟩ := except_ite_throw_ok h4
      obtain ⟨⟨actSpec, lo, hi⟩, hClip, h6⟩ := except_bind_ok h5
      cases h6
      obtain ⟨hSupAct, _⟩ := resolveOnnxClip_props hClip
      exact lowerSupInv_step_nonConst hInv (fun _ hC => by cases hC) rfl
        (.lut actSpec hSupAct rfl) (fun _ _ _ hO => by cases hO)

private theorem lowerSigmoid_supported {acc : List (IRNode CoreOp)}
    {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nd : OnnxNode} {coreNds : List (IRNode CoreOp)}
    (hInv : LowerSupInv acc nextVid mp)
    (h : lowerSigmoid nextVid mp nd = .ok (nextVid', mp', coreNds)) :
    LowerSupInv (coreNds.reverse ++ acc) nextVid' mp' := by
  unfold lowerSigmoid at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨_, h2⟩ := except_ite_throw_ok h1
  obtain ⟨⟨⟩, _, h3⟩ := except_bind_ok h2
  obtain ⟨⟨inVid, inShape⟩, _, h4⟩ := except_bind_ok h3
  obtain ⟨_, _, h5⟩ := except_bind_ok h4
  obtain ⟨⟨⟩, hLut, h6⟩ := except_bind_ok h5
  cases h6
  obtain ⟨tbl, preScale, hEx⟩ := checkUnshiftedGeneralLut_ok hLut
  exact lowerSupInv_step_nonConst hInv (fun _ hC => by cases hC) rfl
    (.lut (.lut .sigmoid) (Or.inr ⟨.sigmoid, _, rfl, hEx, Or.inr (Or.inr ⟨tbl, preScale, rfl⟩)⟩) rfl)
    (fun _ _ _ hO => by cases hO)

private theorem lowerHardSigmoid_supported {acc : List (IRNode CoreOp)}
    {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nd : OnnxNode} {coreNds : List (IRNode CoreOp)}
    (hInv : LowerSupInv acc nextVid mp)
    (h : lowerHardSigmoid nextVid mp nd = .ok (nextVid', mp', coreNds)) :
    LowerSupInv (coreNds.reverse ++ acc) nextVid' mp' := by
  unfold lowerHardSigmoid at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨hs, _, h2⟩ := except_bind_ok h1
  obtain ⟨⟨⟩, _, h3⟩ := except_bind_ok h2
  obtain ⟨⟨inVid, inShape⟩, _, h4⟩ := except_bind_ok h3
  obtain ⟨_, _, h5⟩ := except_bind_ok h4
  obtain ⟨⟨⟩, hLut, h6⟩ := except_bind_ok h5
  cases h6
  obtain ⟨tbl, preScale, hEx⟩ := checkUnshiftedGeneralLut_ok hLut
  exact lowerSupInv_step_nonConst hInv (fun _ hC => by cases hC) rfl
    (.lut (.lut (.hardSigmoid hs.alpha 0.5))
      (Or.inr ⟨.hardSigmoid hs.alpha 0.5, _, rfl, hEx, Or.inr (Or.inr ⟨tbl, preScale, rfl⟩)⟩) rfl)
    (fun _ _ _ hO => by cases hO)

private theorem lowerHardSwish_supported {acc : List (IRNode CoreOp)}
    {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nd : OnnxNode} {coreNds : List (IRNode CoreOp)}
    (hInv : LowerSupInv acc nextVid mp)
    (h : lowerHardSwish nextVid mp nd = .ok (nextVid', mp', coreNds)) :
    LowerSupInv (coreNds.reverse ++ acc) nextVid' mp' := by
  unfold lowerHardSwish at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨_, h2⟩ := except_ite_throw_ok h1
  obtain ⟨⟨⟩, _, h3⟩ := except_bind_ok h2
  obtain ⟨⟨inVid, inShape⟩, hInAct, h4⟩ := except_bind_ok h3
  obtain ⟨_, _, h5⟩ := except_bind_ok h4
  obtain ⟨⟨⟩, hLut, h6⟩ := except_bind_ok h5
  cases h6
  obtain ⟨tbl, preScale, hEx⟩ := checkUnshiftedGeneralLut_ok hLut
  have hLuIn := lookupActivation_ok hInAct
  obtain ⟨hLtIn, hNCIn⟩ := hInv.2.1 _ _ _ _ hLuIn
  let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
  let outTy : TensorType := { shape := inShape.toArray, dtype := .fp16 }
  let hNode : IRNode CoreOp := {
    name := s!"{baseName}_hsig"
    op := .lut (.lut (.hardSigmoid hardSwishAlpha 0.5))
    inputs := #[inVid]
    outputs := #[(nextVid, outTy)]
  }
  let mulNode : IRNode CoreOp := {
    name := baseName
    op := .elemBinary .mul
    inputs := #[inVid, nextVid]
    outputs := #[(nextVid + 1, outTy)]
  }
  have hIffConst : ∀ v, isConstVidOfNodes (mulNode :: hNode :: acc) v ↔ isConstVidOfNodes acc v := by
    intro v
    constructor
    · rintro ⟨cnd, hMem, ⟨b, hOpC⟩, hOutC⟩
      rcases List.mem_cons.mp hMem with rfl | hMem1
      · cases hOpC
      · rcases List.mem_cons.mp hMem1 with rfl | hOld
        · cases hOpC
        · exact ⟨cnd, hOld, ⟨b, hOpC⟩, hOutC⟩
    · rintro ⟨cnd, hMem, hOpC, hOutC⟩
      exact ⟨cnd, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hMem), hOpC, hOutC⟩
  have hNotConstMid : ¬ isConstVidOfNodes acc nextVid := fun ⟨cnd, hMem, _, oTy, hO⟩ =>
    absurd (hInv.2.2.2 cnd hMem nextVid oTy hO) (Nat.lt_irrefl _)
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  refine ⟨fun n hn => ?_, fun nm vid sh isC hLu => ?_,
    fun n hn bop x z hOpB hIns => ?_, fun n hn v oTy hO => ?_⟩
  · rcases List.mem_cons.mp hn with rfl | hMem1
    · refine .elemBinary .mul (Or.inr (Or.inr rfl)) rfl fun x z hIns => ?_
      have hInList := congrArg Array.toList hIns
      simp only [List.cons.injEq, and_true] at hInList
      rcases hInList with ⟨rfl, rfl⟩
      exact ⟨fun hC => hNCIn rfl ((hIffConst inVid).mp hC),
        fun hC => hNotConstMid ((hIffConst nextVid).mp hC)⟩
    · rcases List.mem_cons.mp hMem1 with rfl | hOld
      · exact .lut (.lut (.hardSigmoid hardSwishAlpha 0.5))
          (Or.inr ⟨.hardSigmoid hardSwishAlpha 0.5, _, rfl, hEx, Or.inr (Or.inr ⟨tbl, preScale, rfl⟩)⟩) rfl
      · exact supportedCoreNode_iff_const (fun v => (hIffConst v).symm) (hInv.1 n hOld)
  · unfold lookupLowerMap at hLu
    by_cases hEq : (nd.outputs[0]! == nm) = true
    · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
      rcases hLu with ⟨rfl, rfl, rfl⟩
      refine ⟨Nat.lt_succ_self _, fun _ hC => ?_⟩
      obtain ⟨cnd, hMem, _, oTy, hO⟩ := (hIffConst (nextVid + 1)).mp hC
      exact absurd (hInv.2.2.2 cnd hMem (nextVid + 1) oTy hO) (Nat.not_lt.mpr (Nat.le_succ _))
    · have hF : (nd.outputs[0]! == nm) = false := Bool.eq_false_iff.mpr hEq
      rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
      obtain ⟨hLt, hNC⟩ := hInv.2.1 nm vid sh isC hLu
      exact ⟨Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hLt), fun hFalse hC => hNC hFalse ((hIffConst vid).mp hC)⟩
  · rcases List.mem_cons.mp hn with rfl | hMem1
    · have hInList := congrArg Array.toList hIns
      simp only [List.cons.injEq, and_true] at hInList
      rcases hInList with ⟨rfl, rfl⟩
      exact ⟨Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hLtIn), Nat.lt_succ_of_lt (Nat.lt_succ_self _)⟩
    · rcases List.mem_cons.mp hMem1 with rfl | hOld
      · cases hOpB
      · obtain ⟨hx, hz⟩ := hInv.2.2.1 n hOld bop x z hOpB hIns
        exact ⟨Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hx), Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hz)⟩
  · rcases List.mem_cons.mp hn with rfl | hMem1
    · have hVid : nextVid + 1 = v := (Prod.mk.inj (List.cons.inj (congrArg Array.toList hO)).1).1
      rw [← hVid]; exact Nat.lt_succ_self _
    · rcases List.mem_cons.mp hMem1 with rfl | hOld
      · have hVid : nextVid = v := (Prod.mk.inj (List.cons.inj (congrArg Array.toList hO)).1).1
        rw [← hVid]; exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)
      · exact Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (hInv.2.2.2 n hOld v oTy hO))

private theorem lowerOnnxPeBinary_supported {acc : List (IRNode CoreOp)}
    {opName : String} {bop : ElemBinaryOp} {nextVid nextVid' : Nat}
    {mp mp' : OnnxLowerMap} {nd : OnnxNode} {coreNds : List (IRNode CoreOp)}
    (hBop : IsSupportedPeBin bop)
    (hInv : LowerSupInv acc nextVid mp)
    (h : lowerOnnxPeBinary opName bop nextVid mp nd = .ok (nextVid', mp', coreNds)) :
    LowerSupInv (coreNds.reverse ++ acc) nextVid' mp' := by
  unfold lowerOnnxPeBinary at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨_, h2⟩ := except_ite_throw_ok h1
  obtain ⟨⟨⟩, _, h3⟩ := except_bind_ok h2
  obtain ⟨⟨lhsVid, lhsShape⟩, hLhs, h4⟩ := except_bind_ok h3
  obtain ⟨⟨rhsVid, rhsShape⟩, hRhs, h5⟩ := except_bind_ok h4
  have hLuL := lookupActivation_ok hLhs
  have hLuR := lookupActivation_ok hRhs
  cases hB : onnxBroadcastShape? lhsShape rhsShape with
  | none => simp [hB] at h5
  | some outSh =>
    simp only [hB] at h5
    cases hOD : logicalToDims? outSh with
    | none => simp [hOD] at h5
    | some outD =>
      simp only [hOD] at h5
      cases hLD : alignToLogical? lhsShape outSh with
      | none => simp [hLD] at h5
      | some lhsD =>
        simp only [hLD] at h5
        cases hRD : alignToLogical? rhsShape outSh with
        | none => simp [hRD] at h5
        | some rhsD =>
          simp only [hRD] at h5
          obtain ⟨_, h6⟩ := except_ite_throw_ok h5
          cases h6
          obtain ⟨hLtL, hNCL⟩ := hInv.2.1 _ _ _ _ hLuL
          obtain ⟨hLtR, hNCR⟩ := hInv.2.1 _ _ _ _ hLuR
          apply lowerSupInv_step_nonConst hInv (fun _ hC => by cases hC) rfl
          · refine .elemBinary bop hBop rfl fun x z hIns => ?_
            have hInList := congrArg Array.toList hIns
            simp only [List.cons.injEq, and_true] at hInList
            rcases hInList with ⟨rfl, rfl⟩
            exact ⟨hNCL rfl, hNCR rfl⟩
          · intro _ x z _ hIns
            have hInList := congrArg Array.toList hIns
            simp only [List.cons.injEq, and_true] at hInList
            rcases hInList with ⟨rfl, rfl⟩
            exact ⟨hLtL, hLtR⟩

private theorem lowerConv_supported {acc : List (IRNode CoreOp)}
    {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nd : OnnxNode} {coreNds : List (IRNode CoreOp)}
    (hInv : LowerSupInv acc nextVid mp)
    (h : lowerConv nextVid mp nd = .ok (nextVid', mp', coreNds)) :
    LowerSupInv (coreNds.reverse ++ acc) nextVid' mp' := by
  unfold lowerConv at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨⟨⟩, _, h2⟩ := except_bind_ok h1
  obtain ⟨⟨xVid, xShape⟩, _, h3⟩ := except_bind_ok h2
  obtain ⟨⟨wVid, wShape⟩, _, h4⟩ := except_bind_ok h3
  obtain ⟨bInfo?, _, h5⟩ := except_bind_ok h4
  obtain ⟨attrs, _, h6⟩ := except_bind_ok h5
  obtain ⟨rc, _, h7⟩ := except_bind_ok h6
  cases h7
  exact lowerSupInv_step_nonConst hInv (fun _ hC => by cases hC) rfl
    (.conv rc.kh rc.kw rc.sy rc.sx rc.pads rc.groups bInfo?.isSome .none (Or.inl rfl) rfl)
    (fun _ _ _ hO => by cases hO)

private theorem lowerGlobalAveragePool_supported {acc : List (IRNode CoreOp)}
    {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nd : OnnxNode} {coreNds : List (IRNode CoreOp)}
    (hInv : LowerSupInv acc nextVid mp)
    (h : lowerGlobalAveragePool nextVid mp nd = .ok (nextVid', mp', coreNds)) :
    LowerSupInv (coreNds.reverse ++ acc) nextVid' mp' := by
  unfold lowerGlobalAveragePool at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨_, h2⟩ := except_ite_throw_ok h1
  obtain ⟨⟨⟩, _, h3⟩ := except_bind_ok h2
  obtain ⟨⟨inVid, inShape⟩, _, h4⟩ := except_bind_ok h3
  obtain ⟨⟨c, h', w'⟩, _, h5⟩ := except_bind_ok h4
  obtain ⟨_, h6⟩ := except_ite_throw_ok h5
  by_cases hSplit : (c > maxMultiPassPeReduceChannels && (h' > 1 || w' > 512)) = true
  · simp only [hSplit, ↓reduceIte] at h6
    cases h6
    have hCBig : maxMultiPassPeReduceChannels < c := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hSplit
      exact hSplit.1
    let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
    let res := buildGapSplitChunks baseName inVid c h' w' 0 nextVid
    obtain ⟨hNvLe, hChunkProps⟩ := buildGapSplitChunks_props baseName inVid c h' w' 0 nextVid (Nat.zero_le c) hCBig
    have hNvLe' : nextVid ≤ res.1 := hNvLe
    let concatNode : IRNode CoreOp := {
      name := baseName
      op := .concat 1
      inputs := res.2.2.toArray
      outputs := #[(res.1, { shape := #[1, c, 1, 1], dtype := .fp16 })]
    }
    have hNewNonC : ∀ n ∈ (res.2.1 ++ [concatNode]).reverse, ∀ bytes, n.op ≠ CoreOp.const (.fp16 bytes) := by
      intro n hn bytes
      have hn' : n ∈ res.2.1 ++ [concatNode] := List.mem_reverse.mp hn
      rcases List.mem_append.mp hn' with hInC | hInCc
      · exact (hChunkProps n hInC).1 bytes
      · simp only [List.mem_singleton] at hInCc; subst hInCc; intro hC; cases hC
    have hIffConst : ∀ v, isConstVidOfNodes ((res.2.1 ++ [concatNode]).reverse ++ acc) v ↔ isConstVidOfNodes acc v := by
      intro v
      constructor
      · rintro ⟨cnd, hMem, ⟨b, hOpC⟩, hOutC⟩
        rcases List.mem_append.mp hMem with hInNew | hOld
        · exact absurd hOpC (hNewNonC cnd hInNew b)
        · exact ⟨cnd, hOld, ⟨b, hOpC⟩, hOutC⟩
      · rintro ⟨cnd, hMem, hOpC, hOutC⟩
        exact ⟨cnd, List.mem_append_right _ hMem, hOpC, hOutC⟩
    refine ⟨fun n hn => ?_, fun nm vid sh isC hLu' => ?_, fun n hn bop x z hOpB hIns => ?_, fun n hn v oTy hO => ?_⟩
    · rcases List.mem_append.mp hn with hInNew | hOld
      · have hn' : n ∈ res.2.1 ++ [concatNode] := List.mem_reverse.mp hInNew
        rcases List.mem_append.mp hn' with hInC | hInCc
        · rcases (hChunkProps n hInC).2.2.2.1 with ⟨sc0, sc1, hLt, _, hSl, _⟩ | hRd
          · exact .sliceC sc0 sc1 h' w' hLt hSl
          · exact .reduceMeanHW hRd
        · simp only [List.mem_singleton] at hInCc; subst hInCc
          exact .concatC rfl
      · exact supportedCoreNode_iff_const (fun v => (hIffConst v).symm) (hInv.1 n hOld)
    · unfold lookupLowerMap at hLu'
      by_cases hEq : (nd.outputs[0]! == nm) = true
      · rw [hEq] at hLu'; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu'
        rcases hLu' with ⟨rfl, rfl, rfl⟩
        refine ⟨Nat.lt_succ_self _, fun _ hC => ?_⟩
        obtain ⟨cnd, hMem, _, outTy, hO⟩ := (hIffConst res.1).mp hC
        have hLtOld := hInv.2.2.2 cnd hMem res.1 outTy hO
        exact absurd hLtOld (Nat.not_lt.mpr hNvLe')
      · have hF : (nd.outputs[0]! == nm) = false := Bool.eq_false_iff.mpr hEq
        rw [hF] at hLu'; simp only [Bool.false_eq_true, ↓reduceIte] at hLu'
        obtain ⟨hLt, hNC⟩ := hInv.2.1 nm vid sh isC hLu'
        exact ⟨Nat.lt_of_lt_of_le hLt (Nat.le_succ_of_le hNvLe'), fun hFalse hC => hNC hFalse ((hIffConst vid).mp hC)⟩
    · rcases List.mem_append.mp hn with hInNew | hOld
      · have hn' : n ∈ res.2.1 ++ [concatNode] := List.mem_reverse.mp hInNew
        rcases List.mem_append.mp hn' with hInC | hInCc
        · exact absurd hOpB ((hChunkProps n hInC).2.1 bop)
        · simp only [List.mem_singleton] at hInCc; subst hInCc; cases hOpB
      · obtain ⟨hx, hz⟩ := hInv.2.2.1 n hOld bop x z hOpB hIns
        exact ⟨Nat.lt_of_lt_of_le hx (Nat.le_succ_of_le hNvLe'), Nat.lt_of_lt_of_le hz (Nat.le_succ_of_le hNvLe')⟩
    · rcases List.mem_append.mp hn with hInNew | hOld
      · have hn' : n ∈ res.2.1 ++ [concatNode] := List.mem_reverse.mp hInNew
        rcases List.mem_append.mp hn' with hInC | hInCc
        · have hOMem : (v, oTy) ∈ n.outputs.toList := by simp [hO]
          exact Nat.lt_succ_of_lt ((hChunkProps n hInC).2.2.2.2 v oTy hOMem).2
        · simp only [List.mem_singleton] at hInCc; subst hInCc
          have hL := congrArg Array.toList hO
          simp only [concatNode, List.cons.injEq, Prod.mk.injEq, and_true] at hL
          rw [← hL.1]; exact Nat.lt_succ_self _
      · exact Nat.lt_of_lt_of_le (hInv.2.2.2 n hOld v oTy hO) (Nat.le_succ_of_le hNvLe')
  · have hSplitF : (c > maxMultiPassPeReduceChannels && (h' > 1 || w' > 512)) = false :=
      Bool.eq_false_iff.mpr hSplit
    simp only [hSplitF, Bool.false_eq_true, ↓reduceIte] at h6
    cases h6
    exact lowerSupInv_step_nonConst hInv (fun _ hC => by cases hC) rfl
      (.reduceMeanHW rfl) (fun _ _ _ hO => by cases hO)

private theorem lowerFlatten_supported {acc : List (IRNode CoreOp)}
    {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nd : OnnxNode} {coreNds : List (IRNode CoreOp)}
    (hInv : LowerSupInv acc nextVid mp)
    (h : lowerFlatten nextVid mp nd = .ok (nextVid', mp', coreNds)) :
    LowerSupInv (coreNds.reverse ++ acc) nextVid' mp' := by
  unfold lowerFlatten at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨axis, _, h2⟩ := except_bind_ok h1
  obtain ⟨⟨⟩, _, h3⟩ := except_bind_ok h2
  obtain ⟨⟨inVid, inShape⟩, _, h4⟩ := except_bind_ok h3
  obtain ⟨c, _, h5⟩ := except_bind_ok h4
  obtain ⟨_, h6⟩ := except_ite_throw_ok h5
  obtain ⟨_, h7⟩ := except_ite_throw_ok h6
  cases h7
  exact lowerSupInv_step_nonConst hInv (fun _ hC => by cases hC) rfl
    (.reshape1C c rfl) (fun _ _ _ hO => by cases hO)

private theorem lowerGemm_supported {acc : List (IRNode CoreOp)}
    {inits : List OnnxInitSpec} {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nd : OnnxNode} {coreNds : List (IRNode CoreOp)}
    (hInv : LowerSupInv acc nextVid mp)
    (h : lowerGemm inits nextVid mp nd = .ok (nextVid', mp', coreNds)) :
    LowerSupInv (coreNds.reverse ++ acc) nextVid' mp' := by
  unfold lowerGemm at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  cases hAttrs : parseOnnxGemmAttrs nd.attributes.toList with
  | ok u =>
    cases u
    simp only [hAttrs] at h1
    obtain ⟨⟨⟩, _, h3⟩ := except_bind_ok h1
    obtain ⟨⟨aVid, aShape⟩, _, h4⟩ := except_bind_ok h3
    cases hInitB : lookupOnnxInitSpec inits nd.inputs[1]! with
    | none => simp [hInitB] at h4
    | some bSpec =>
      simp only [hInitB] at h4
      obtain ⟨cInfo?, _, h5⟩ := except_bind_ok h4
      obtain ⟨cin, _, h6⟩ := except_bind_ok h5
      obtain ⟨⟨cout, cinB⟩, _, h7⟩ := except_bind_ok h6
      obtain ⟨_, h8⟩ := except_ite_throw_ok h7
      obtain ⟨_, h9⟩ := except_ite_throw_ok h8
      obtain ⟨⟨⟩, _, h10⟩ := except_bind_ok h9
      cases h10
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      let w4DNode : IRNode CoreOp := {
        name := if nd.name.isEmpty then s!"{nd.outputs[0]!}_w4d" else s!"{nd.name}_w4d"
        op := .const (.fp16 bSpec.fp16Bytes)
        inputs := #[]
        outputs := #[(nextVid, { shape := #[cout, cin, 1, 1], dtype := .fp16 })]
      }
      have hConstMem : ∀ (cnd0 : IRNode CoreOp) v, v < nextVid →
          (∀ b, cnd0.op ≠ .const b) →
          isConstVidOfNodes (cnd0 :: w4DNode :: acc) v → isConstVidOfNodes acc v := by
        intro cnd0 v hv hNotC ⟨cnd, hMem, ⟨b, hOpC⟩, oTy, hO⟩
        rcases List.mem_cons.mp hMem with rfl | hMem1
        · exact absurd hOpC (hNotC (.fp16 b))
        · rcases List.mem_cons.mp hMem1 with rfl | hOld
          · have hVid : nextVid = v := (Prod.mk.inj (List.cons.inj (congrArg Array.toList hO)).1).1
            exact absurd (hVid ▸ hv) (Nat.lt_irrefl _)
          · exact ⟨cnd, hOld, ⟨b, hOpC⟩, oTy, hO⟩
      refine ⟨fun n hn => ?_, fun nm vid sh isC hLu => ?_,
        fun n hn bop x z hOpB hIns => ?_, fun n hn v oTy hO => ?_⟩
      · rcases List.mem_cons.mp hn with rfl | hMem1
        · exact .conv 1 1 1 1 #[0, 0, 0, 0] 1 cInfo?.isSome .none (Or.inl rfl) rfl
        · rcases List.mem_cons.mp hMem1 with rfl | hOld
          · exact .const bSpec.fp16Bytes rfl fun oId oTy hO =>
              ⟨w4DNode, List.mem_cons_of_mem _ List.mem_cons_self, ⟨bSpec.fp16Bytes, rfl⟩, oTy, hO⟩
          · exact supportedCoreNode_mono_const
              (fun _ ⟨cnd, hM, hOp', hO'⟩ => ⟨cnd, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hM), hOp', hO'⟩)
              (fun bop x z hOpB hI =>
                let ⟨hxLt, hzLt⟩ := hInv.2.2.1 n hOld bop x z hOpB hI
                ⟨hConstMem _ x hxLt (fun _ h => by cases h), hConstMem _ z hzLt (fun _ h => by cases h)⟩)
              (hInv.1 n hOld)
      · unfold lookupLowerMap at hLu
        by_cases hEq : (nd.outputs[0]! == nm) = true
        · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
          rcases hLu with ⟨rfl, rfl, rfl⟩
          refine ⟨Nat.lt_succ_self _, fun _ ⟨cnd, hMem, ⟨b, hOpC⟩, oTy, hO⟩ => ?_⟩
          rcases List.mem_cons.mp hMem with rfl | hMem1
          · cases hOpC
          · rcases List.mem_cons.mp hMem1 with rfl | hOld
            · have hVid : nextVid = nextVid + 1 := (Prod.mk.inj (List.cons.inj (congrArg Array.toList hO)).1).1
              exact absurd hVid.symm (Nat.succ_ne_self nextVid)
            · exact absurd (hInv.2.2.2 cnd hOld (nextVid + 1) oTy hO) (Nat.not_lt.mpr (Nat.le_succ _))
        · have hF : (nd.outputs[0]! == nm) = false := Bool.eq_false_iff.mpr hEq
          rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
          obtain ⟨hLt, hNC⟩ := hInv.2.1 nm vid sh isC hLu
          exact ⟨Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hLt), fun hFalse hC => hNC hFalse (hConstMem _ vid hLt (fun _ h => by cases h) hC)⟩
      · rcases List.mem_cons.mp hn with rfl | hMem1
        · cases hOpB
        · rcases List.mem_cons.mp hMem1 with rfl | hOld
          · cases hOpB
          · obtain ⟨hx, hz⟩ := hInv.2.2.1 n hOld bop x z hOpB hIns
            exact ⟨Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hx), Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hz)⟩
      · rcases List.mem_cons.mp hn with rfl | hMem1
        · have hVid : nextVid + 1 = v := (Prod.mk.inj (List.cons.inj (congrArg Array.toList hO)).1).1
          rw [← hVid]; exact Nat.lt_succ_self _
        · rcases List.mem_cons.mp hMem1 with rfl | hOld
          · have hVid : nextVid = v := (Prod.mk.inj (List.cons.inj (congrArg Array.toList hO)).1).1
            rw [← hVid]; exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)
          · exact Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (hInv.2.2.2 n hOld v oTy hO))
  | error err =>
    simp only [hAttrs] at h1
    cases hMode : parseOnnxGemmMode nd.attributes.toList with
    | error _ => simp [hMode] at h1
    | ok mode =>
      cases mode with
      | staticMatVec => simp [hMode] at h1
      | dynamicMatMul scaleBits =>
        simp only [hMode] at h1
        obtain ⟨_, h2⟩ := except_ite_throw_ok h1
        obtain ⟨⟨⟩, _, h3⟩ := except_bind_ok h2
        obtain ⟨⟨aVid, aShape⟩, _, h4⟩ := except_bind_ok h3
        obtain ⟨⟨bVid, bShape⟩, _, h5⟩ := except_bind_ok h4
        split at h5
        · rename_i m k kB n _ _
          obtain ⟨_, h6⟩ := except_ite_throw_ok h5
          cases h6
          exact lowerSupInv_step_nonConst hInv (fun _ hC => by cases hC) rfl
            (.matmul scaleBits m n rfl fun oId oTy hO => by
              have hL := congrArg Array.toList hO
              simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hL
              rw [← hL.2])
            (fun _ _ _ hO => by cases hO)
        · cases h5

private theorem lowerPool_supported {acc : List (IRNode CoreOp)}
    {kind : PoolKind} {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nd : OnnxNode} {coreNds : List (IRNode CoreOp)}
    (hInv : LowerSupInv acc nextVid mp)
    (h : lowerPool kind nextVid mp nd = .ok (nextVid', mp', coreNds)) :
    LowerSupInv (coreNds.reverse ++ acc) nextVid' mp' := by
  unfold lowerPool at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨⟨⟩, _, h2⟩ := except_bind_ok h1
  obtain ⟨⟨inVid, inShape⟩, _, h3⟩ := except_bind_ok h2
  obtain ⟨⟨c, h', w'⟩, _, h4⟩ := except_bind_ok h3
  obtain ⟨attrs, _, h5⟩ := except_bind_ok h4
  obtain ⟨resolved, _, h6⟩ := except_bind_ok h5
  obtain ⟨⟨backend, gh, gw⟩, _, h7⟩ := except_bind_ok h6
  obtain ⟨_, h8⟩ := except_ite_throw_ok h7
  cases h8
  exact lowerSupInv_step_nonConst hInv (fun _ h => by cases h) rfl
    (.pool kind resolved.kh resolved.kw resolved.sh resolved.sw resolved.pad resolved.excludePad rfl)
    (fun _ _ _ h => by cases h)

private theorem lowerConcat_supported {acc : List (IRNode CoreOp)}
    {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nd : OnnxNode} {coreNds : List (IRNode CoreOp)}
    (hInv : LowerSupInv acc nextVid mp)
    (h : lowerConcat nextVid mp nd = .ok (nextVid', mp', coreNds)) :
    LowerSupInv (coreNds.reverse ++ acc) nextVid' mp' := by
  unfold lowerConcat at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨_, _, h2⟩ := except_bind_ok h1
  obtain ⟨⟨⟩, _, h3⟩ := except_bind_ok h2
  obtain ⟨inInfos, _, h4⟩ := except_bind_ok h3
  obtain ⟨outShape, _, h5⟩ := except_bind_ok h4
  cases h5
  exact lowerSupInv_step_nonConst hInv (fun _ h => by cases h) rfl (.concatC rfl)
    (fun _ _ _ h => by cases h)

theorem lowerOnnxNode_supported {acc : List (IRNode CoreOp)}
    {inits : List OnnxInitSpec} {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nd : OnnxNode} {coreNds : List (IRNode CoreOp)}
    (hInv : LowerSupInv acc nextVid mp)
    (h : lowerOnnxNode inits nextVid mp nd = .ok (nextVid', mp', coreNds)) :
    LowerSupInv (coreNds.reverse ++ acc) nextVid' mp' := by
  unfold lowerOnnxNode at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  cases hOp : nd.opType with
  | _ =>
    rw [hOp] at h1
    split at h1
    · exact lowerRelu_supported hInv h1
    · exact lowerClip_supported hInv h1
    · exact lowerSigmoid_supported hInv h1
    · exact lowerHardSigmoid_supported hInv h1
    · exact lowerHardSwish_supported hInv h1
    · exact lowerOnnxPeBinary_supported (Or.inl rfl) hInv h1
    · exact lowerOnnxPeBinary_supported (Or.inr (Or.inl rfl)) hInv h1
    · exact lowerOnnxPeBinary_supported (Or.inr (Or.inr rfl)) hInv h1
    · exact lowerConv_supported hInv h1
    · exact lowerGlobalAveragePool_supported hInv h1
    · exact lowerPool_supported hInv h1
    · exact lowerPool_supported hInv h1
    · exact lowerFlatten_supported hInv h1
    · exact lowerGemm_supported hInv h1
    · exact lowerConcat_supported hInv h1
    · cases h1

theorem lowerOnnxNodes_supported
    {inits : List OnnxInitSpec} {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nodes : List OnnxNode} {acc coreNodes : List (IRNode CoreOp)}
    (hInv : LowerSupInv acc nextVid mp)
    (h : lowerOnnxNodes inits nextVid mp nodes acc = .ok (nextVid', mp', coreNodes)) :
    SupportedCoreNodes (isConstVidOfNodes coreNodes) coreNodes := by
  induction nodes generalizing nextVid mp acc with
  | nil =>
    unfold lowerOnnxNodes at h
    cases h
    intro nd hMem
    have hIff : ∀ v, isConstVidOfNodes acc v ↔ isConstVidOfNodes acc.reverse v := fun v => by
      constructor
      · rintro ⟨cnd, hM, hO, hOut⟩; exact ⟨cnd, List.mem_reverse.mpr hM, hO, hOut⟩
      · rintro ⟨cnd, hM, hO, hOut⟩; exact ⟨cnd, List.mem_reverse.mp hM, hO, hOut⟩
    exact supportedCoreNode_iff_const hIff (hInv.1 nd (List.mem_reverse.mp hMem))
  | cons nd rest ih =>
    unfold lowerOnnxNodes at h
    obtain ⟨⟨nv1, mp1, coreNds⟩, hStep, hTail⟩ := except_bind_ok h
    exact ih (lowerOnnxNode_supported hInv hStep) hTail

-- ============================================================================
-- Shape Matching & Reshape/Slice 4D Invariants
-- ============================================================================

private theorem onnxShapeToCoreShape_of_len4 {sh : List Nat} (h : sh.length = 4) :
    onnxShapeToCoreShape sh = sh := by
  match sh with
  | [_, _, _, _] => rfl
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h

@[expose] def MapShapeMatchesGraph (inputs : List (ValueId × String × TensorType))
    (nodes : List (IRNode CoreOp)) (nextVid : Nat) (mp : OnnxLowerMap) : Prop :=
  (∀ nm vid sh isC, lookupLowerMap mp nm = some (vid, sh, isC) →
    vid < nextVid ∧
    (sh.length = 4 →
      (∀ inp ∈ inputs, inp.1 = vid → inp.2.2.shape.toList = sh) ∧
      (∀ nd ∈ nodes, ∀ outTy, (vid, outTy) ∈ nd.outputs.toList → outTy.shape.toList = sh))) ∧
  (∀ inp ∈ inputs, inp.1 < nextVid) ∧
  (∀ nd ∈ nodes, ∀ v outTy, (v, outTy) ∈ nd.outputs.toList → v < nextVid)

@[expose] def ReshapeInputsFromMap (inputs : List (ValueId × String × TensorType))
    (nodes : List (IRNode CoreOp)) (nextVid : Nat) : Prop :=
  (∀ nd ∈ nodes, ∀ c, nd.op = .reshape #[1, c] →
    (∀ outId outTy, nd.outputs = #[(outId, outTy)] → outTy.shape.toList = [1, c]) ∧
    (∀ inId, nd.inputs = #[inId] →
      inId < nextVid ∧
      (∀ inp ∈ inputs, inp.1 = inId → inp.2.2.shape.toList = [1, c, 1, 1]) ∧
      (∀ pnd ∈ nodes, ∀ outTy, (inId, outTy) ∈ pnd.outputs.toList → outTy.shape.toList = [1, c, 1, 1]))) ∧
  (∀ nd ∈ nodes, ∀ c0 c1 h w, nd.op = .slice #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1] →
    ∀ inId, nd.inputs = #[inId] →
      inId < nextVid ∧
      (∀ inp ∈ inputs, inp.1 = inId → ∃ cIn, inp.2.2.shape.toList = [1, cIn, h, w] ∧ (c0 ≠ 0 ∨ c1 ≠ cIn)) ∧
      (∀ pnd ∈ nodes, ∀ outTy, (inId, outTy) ∈ pnd.outputs.toList → ∃ cIn, outTy.shape.toList = [1, cIn, h, w] ∧ (c0 ≠ 0 ∨ c1 ≠ cIn)))

theorem registerOnnxInputs_shapeMatches
    (specs : List OnnxInputSpec) (nextVid : Nat) (mp : OnnxLowerMap)
    (acc : List (ValueId × String × TensorType))
    (hInv : MapShapeMatchesGraph acc [] nextVid mp) :
    let res := registerOnnxInputs specs nextVid mp acc
    MapShapeMatchesGraph res.2.2 [] res.1 res.2.1 := by
  induction specs generalizing nextVid mp acc with
  | nil =>
    simpa [registerOnnxInputs, MapShapeMatchesGraph, List.mem_reverse] using hInv
  | cons sp rest ih =>
    let newInp : ValueId × String × TensorType :=
      (nextVid, sp.name, { shape := (onnxShapeToCoreShape sp.shape).toArray, dtype := .fp16 })
    have hInv1 : MapShapeMatchesGraph (newInp :: acc) [] (nextVid + 1) ((sp.name, nextVid, sp.shape, false) :: mp) := by
      refine ⟨fun nm vid sh isC hLu => ?_, fun inp hInp => ?_, fun _ hm => by cases hm⟩
      · unfold lookupLowerMap at hLu
        by_cases hEq : (sp.name == nm) = true
        · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
          rcases hLu with ⟨rfl, rfl, rfl⟩
          refine ⟨Nat.lt_succ_self _, fun hLen4 => ⟨fun inp hInp hV => ?_, fun _ hm => by cases hm⟩⟩
          rcases List.mem_cons.mp hInp with rfl | hOld
          · simp [newInp, onnxShapeToCoreShape_of_len4 hLen4]
          · exact absurd (hV ▸ hInv.2.1 inp hOld) (Nat.lt_irrefl _)
        · have hF : (sp.name == nm) = false := Bool.eq_false_iff.mpr hEq
          rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
          obtain ⟨hLt, hSh4⟩ := hInv.1 nm vid sh isC hLu
          refine ⟨Nat.lt_succ_of_lt hLt, fun hLen4 => ⟨fun inp hInp hV => ?_, fun _ hm => by cases hm⟩⟩
          rcases List.mem_cons.mp hInp with rfl | hOld
          · exact absurd hV (Nat.ne_of_gt hLt)
          · exact (hSh4 hLen4).1 inp hOld hV
      · rcases List.mem_cons.mp hInp with rfl | hOld
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (hInv.2.1 inp hOld)
    simpa [registerOnnxInputs] using ih (nextVid + 1) ((sp.name, nextVid, sp.shape, false) :: mp) (newInp :: acc) hInv1

theorem registerOnnxInitializers_shapeMatches
    (inits : List OnnxInitSpec) (inputs : List (ValueId × String × TensorType))
    (nextVid : Nat) (mp : OnnxLowerMap) (acc : List (IRNode CoreOp))
    (hInv : MapShapeMatchesGraph inputs acc nextVid mp)
    (hNoResh : ∀ nd ∈ acc, (∀ c, nd.op ≠ .reshape #[1, c]) ∧ (∀ c0 c1 h w, nd.op ≠ .slice #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1])) :
    let res := registerOnnxInitializers inits nextVid mp acc
    MapShapeMatchesGraph inputs res.2.2 res.1 res.2.1 ∧
    (∀ nd ∈ res.2.2, (∀ c, nd.op ≠ .reshape #[1, c]) ∧ (∀ c0 c1 h w, nd.op ≠ .slice #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1])) := by
  induction inits generalizing nextVid mp acc with
  | nil => exact ⟨hInv, hNoResh⟩
  | cons sp rest ih =>
    let coreNd : IRNode CoreOp := {
      name := sp.name
      op := .const (.fp16 sp.fp16Bytes)
      inputs := #[]
      outputs := #[(nextVid, { shape := sp.shape.toArray, dtype := .fp16 })]
    }
    have hInv1 : MapShapeMatchesGraph inputs (coreNd :: acc) (nextVid + 1) ((sp.name, nextVid, sp.shape, true) :: mp) := by
      refine ⟨fun nm vid sh isC hLu => ?_, fun inp hInp => Nat.lt_succ_of_lt (hInv.2.1 inp hInp), fun nd hNd v outTy hOut => ?_⟩
      · unfold lookupLowerMap at hLu
        by_cases hEq : (sp.name == nm) = true
        · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
          rcases hLu with ⟨rfl, rfl, rfl⟩
          refine ⟨Nat.lt_succ_self _, fun _ => ⟨fun inp hInp hV => absurd (hV ▸ hInv.2.1 inp hInp) (Nat.lt_irrefl _),
            fun nd hNd outTy hOut => ?_⟩⟩
          rcases List.mem_cons.mp hNd with rfl | hOld
          · simp only [coreNd, List.mem_singleton, Prod.mk.injEq] at hOut
            rcases hOut with ⟨_, rfl⟩; simp
          · exact absurd (hInv.2.2 nd hOld nextVid outTy hOut) (Nat.lt_irrefl _)
        · have hF : (sp.name == nm) = false := Bool.eq_false_iff.mpr hEq
          rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
          obtain ⟨hLt, hSh4⟩ := hInv.1 nm vid sh isC hLu
          refine ⟨Nat.lt_succ_of_lt hLt, fun hLen4 => ⟨(hSh4 hLen4).1, fun nd hNd outTy hOut => ?_⟩⟩
          rcases List.mem_cons.mp hNd with rfl | hOld
          · simp only [coreNd, List.mem_singleton, Prod.mk.injEq] at hOut
            exact absurd hOut.1 (Nat.ne_of_lt hLt)
          · exact (hSh4 hLen4).2 nd hOld outTy hOut
      · rcases List.mem_cons.mp hNd with rfl | hOld
        · simp only [coreNd, List.mem_singleton, Prod.mk.injEq] at hOut
          rw [← hOut.1]; exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (hInv.2.2 nd hOld v outTy hOut)
    have hNoResh1 : ∀ nd ∈ coreNd :: acc, (∀ c, nd.op ≠ .reshape #[1, c]) ∧ (∀ c0 c1 h w, nd.op ≠ .slice #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1]) := by
      intro nd hNd
      rcases List.mem_cons.mp hNd with rfl | hOld
      · exact ⟨(fun _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
      · exact hNoResh nd hOld
    simpa [registerOnnxInitializers] using ih (nextVid + 1) ((sp.name, nextVid, sp.shape, true) :: mp) (coreNd :: acc) hInv1 hNoResh1

private theorem mapShapeMatches_step_single_core
    {inputs : List (ValueId × String × TensorType)}
    {acc : List (IRNode CoreOp)} {nextVid : Nat} {mp : OnnxLowerMap}
    (hInv : MapShapeMatchesGraph inputs acc nextVid mp)
    (hReshAcc : ReshapeInputsFromMap inputs acc nextVid)
    (outName : String) (outShape coreOutShape : List Nat)
    (hCoreSh4 : outShape.length = 4 → coreOutShape = outShape)
    (nodeName : String) (op : CoreOp) (ins : Array ValueId)
    (hOpResh : ∀ c, op = .reshape #[1, c] →
      coreOutShape = [1, c] ∧
      ∀ inId, ins = #[inId] →
        inId < nextVid ∧
        (∀ inp ∈ inputs, inp.1 = inId → inp.2.2.shape.toList = [1, c, 1, 1]) ∧
        (∀ pnd ∈ acc, ∀ outTy, (inId, outTy) ∈ pnd.outputs.toList → outTy.shape.toList = [1, c, 1, 1]))
    (hNotSl : ∀ c0 c1 h w, op ≠ .slice #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1]) :
    let coreNd : IRNode CoreOp := {
      name := nodeName, op := op, inputs := ins
      outputs := #[(nextVid, { shape := coreOutShape.toArray, dtype := .fp16 })]
    }
    MapShapeMatchesGraph inputs ([coreNd].reverse ++ acc) (nextVid + 1) ((outName, nextVid, outShape, false) :: mp) ∧
    ReshapeInputsFromMap inputs ([coreNd].reverse ++ acc) (nextVid + 1) := by
  dsimp only
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
  refine ⟨⟨fun nm vid sh isC hLu => ?_, fun inp hInp => Nat.lt_succ_of_lt (hInv.2.1 inp hInp), fun n hN v outTy hOut => ?_⟩, ?_, ?_⟩
  · unfold lookupLowerMap at hLu
    by_cases hEq : (outName == nm) = true
    · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
      rcases hLu with ⟨rfl, rfl, rfl⟩
      refine ⟨Nat.lt_succ_self _, fun hLen4 => ⟨fun inp hInp hV => absurd (hV ▸ hInv.2.1 inp hInp) (Nat.lt_irrefl _),
        fun n hN outTy hOut => ?_⟩⟩
      rcases List.mem_cons.mp hN with rfl | hOld
      · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
        rcases hOut with ⟨_, rfl⟩; simp [hCoreSh4 hLen4]
      · exact absurd (hInv.2.2 n hOld nextVid outTy hOut) (Nat.lt_irrefl _)
    · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
      rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
      obtain ⟨hLt, hSh4⟩ := hInv.1 nm vid sh isC hLu
      refine ⟨Nat.lt_succ_of_lt hLt, fun hLen4 => ⟨(hSh4 hLen4).1, fun n hN outTy hOut => ?_⟩⟩
      rcases List.mem_cons.mp hN with rfl | hOld
      · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
        exact absurd hOut.1 (Nat.ne_of_lt hLt)
      · exact (hSh4 hLen4).2 n hOld outTy hOut
  · rcases List.mem_cons.mp hN with rfl | hOld
    · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
      rw [← hOut.1]; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hInv.2.2 n hOld v outTy hOut)
  · intro n hN c hOpC
    rcases List.mem_cons.mp hN with rfl | hOld
    · obtain ⟨hOutSh, hInProps⟩ := hOpResh c hOpC
      refine ⟨fun outId outTy hOuts => ?_, fun inId hIns => ?_⟩
      · have hL := congrArg Array.toList hOuts
        simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hL
        rw [← hL.2]; simp [hOutSh]
      · obtain ⟨hInLt, hInInp, hInAcc⟩ := hInProps inId hIns
        refine ⟨Nat.lt_succ_of_lt hInLt, hInInp, fun pnd hPnd outTy hOut => ?_⟩
        rcases List.mem_cons.mp hPnd with rfl | hPndOld
        · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
          exact absurd hOut.1 (Nat.ne_of_lt hInLt)
        · exact hInAcc pnd hPndOld outTy hOut
    · obtain ⟨hO, hI⟩ := hReshAcc.1 n hOld c hOpC
      refine ⟨hO, fun inId hIns => ?_⟩
      obtain ⟨hInLt, hInInp, hInAcc⟩ := hI inId hIns
      refine ⟨Nat.lt_succ_of_lt hInLt, hInInp, fun pnd hPnd outTy hOut => ?_⟩
      rcases List.mem_cons.mp hPnd with rfl | hPndOld
      · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
        exact absurd hOut.1 (Nat.ne_of_lt hInLt)
      · exact hInAcc pnd hPndOld outTy hOut
  · intro n hN c0 c1 h w hOpS inId hIns
    rcases List.mem_cons.mp hN with rfl | hOld
    · exact absurd hOpS (hNotSl c0 c1 h w)
    · obtain ⟨hInLt, hInInp, hInAcc⟩ := hReshAcc.2 n hOld c0 c1 h w hOpS inId hIns
      refine ⟨Nat.lt_succ_of_lt hInLt, hInInp, fun pnd hPnd outTy hOut => ?_⟩
      rcases List.mem_cons.mp hPnd with rfl | hPndOld
      · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
        exact absurd hOut.1 (Nat.ne_of_lt hInLt)
      · exact hInAcc pnd hPndOld outTy hOut

private theorem mapShapeMatches_step_single
    {inputs : List (ValueId × String × TensorType)}
    {acc : List (IRNode CoreOp)} {nextVid : Nat} {mp : OnnxLowerMap}
    (hInv : MapShapeMatchesGraph inputs acc nextVid mp)
    (hReshAcc : ReshapeInputsFromMap inputs acc nextVid)
    (outName : String) (outShape : List Nat) (nodeName : String) (op : CoreOp) (ins : Array ValueId)
    (hOpResh : ∀ c, op = .reshape #[1, c] →
      outShape = [1, c] ∧
      ∀ inId, ins = #[inId] →
        inId < nextVid ∧
        (∀ inp ∈ inputs, inp.1 = inId → inp.2.2.shape.toList = [1, c, 1, 1]) ∧
        (∀ pnd ∈ acc, ∀ outTy, (inId, outTy) ∈ pnd.outputs.toList → outTy.shape.toList = [1, c, 1, 1]))
    (hNotSl : ∀ c0 c1 h w, op ≠ .slice #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1]) :
    let coreNd : IRNode CoreOp := {
      name := nodeName, op := op, inputs := ins
      outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
    }
    MapShapeMatchesGraph inputs ([coreNd].reverse ++ acc) (nextVid + 1) ((outName, nextVid, outShape, false) :: mp) ∧
    ReshapeInputsFromMap inputs ([coreNd].reverse ++ acc) (nextVid + 1) :=
  mapShapeMatches_step_single_core hInv hReshAcc outName outShape outShape (fun _ => rfl)
    nodeName op ins hOpResh hNotSl

private theorem lowerRelu_shapeMatches
    {inputs : List (ValueId × String × TensorType)}
    {acc : List (IRNode CoreOp)} {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nd : OnnxNode} {coreNds : List (IRNode CoreOp)}
    (hInv : MapShapeMatchesGraph inputs acc nextVid mp)
    (hReshAcc : ReshapeInputsFromMap inputs acc nextVid)
    (h : lowerRelu nextVid mp nd = .ok (nextVid', mp', coreNds)) :
    MapShapeMatchesGraph inputs (coreNds.reverse ++ acc) nextVid' mp' ∧
    ReshapeInputsFromMap inputs (coreNds.reverse ++ acc) nextVid' := by
  unfold lowerRelu at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨_, h2⟩ := except_ite_throw_ok h1
  obtain ⟨⟨⟩, _, h3⟩ := except_bind_ok h2
  obtain ⟨⟨inVid, inShape⟩, _, h4⟩ := except_bind_ok h3
  cases h4
  exact mapShapeMatches_step_single_core hInv hReshAcc nd.outputs[0]! inShape (onnxShapeToCoreShape inShape)
    onnxShapeToCoreShape_of_len4
    (if nd.name.isEmpty then nd.outputs[0]! else nd.name) (.lut .relu) #[inVid]
    (fun _ hC => by cases hC) (fun _ _ _ _ hC => by cases hC)

private theorem lowerClip_shapeMatches
    {inits : List OnnxInitSpec} {inputs : List (ValueId × String × TensorType)}
    {acc : List (IRNode CoreOp)} {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nd : OnnxNode} {coreNds : List (IRNode CoreOp)}
    (hInv : MapShapeMatchesGraph inputs acc nextVid mp)
    (hReshAcc : ReshapeInputsFromMap inputs acc nextVid)
    (h : lowerClip inits nextVid mp nd = .ok (nextVid', mp', coreNds)) :
    MapShapeMatchesGraph inputs (coreNds.reverse ++ acc) nextVid' mp' ∧
    ReshapeInputsFromMap inputs (coreNds.reverse ++ acc) nextVid' := by
  unfold lowerClip at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨_, h2⟩ := except_ite_throw_ok h1
  obtain ⟨⟨⟩, _, h3⟩ := except_bind_ok h2
  obtain ⟨⟨inVid, inShape⟩, _, h4⟩ := except_bind_ok h3
  cases hMin : lookupOnnxInitSpec inits nd.inputs[1]! with
  | none => simp [hMin] at h4
  | some minSpec =>
    simp only [hMin] at h4
    cases hMax : lookupOnnxInitSpec inits nd.inputs[2]! with
    | none => simp [hMax] at h4
    | some maxSpec =>
      simp only [hMax] at h4
      obtain ⟨_, h5⟩ := except_ite_throw_ok h4
      obtain ⟨⟨actSpec, lo, hi⟩, _, h6⟩ := except_bind_ok h5
      cases h6
      exact mapShapeMatches_step_single_core hInv hReshAcc nd.outputs[0]! inShape (onnxShapeToCoreShape inShape)
        onnxShapeToCoreShape_of_len4
        (if nd.name.isEmpty then nd.outputs[0]! else nd.name) (.lut actSpec) #[inVid]
        (fun _ hC => by cases hC) (fun _ _ _ _ hC => by cases hC)

private theorem lowerSigmoid_shapeMatches
    {inputs : List (ValueId × String × TensorType)}
    {acc : List (IRNode CoreOp)} {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nd : OnnxNode} {coreNds : List (IRNode CoreOp)}
    (hInv : MapShapeMatchesGraph inputs acc nextVid mp)
    (hReshAcc : ReshapeInputsFromMap inputs acc nextVid)
    (h : lowerSigmoid nextVid mp nd = .ok (nextVid', mp', coreNds)) :
    MapShapeMatchesGraph inputs (coreNds.reverse ++ acc) nextVid' mp' ∧
    ReshapeInputsFromMap inputs (coreNds.reverse ++ acc) nextVid' := by
  unfold lowerSigmoid at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨_, h2⟩ := except_ite_throw_ok h1
  obtain ⟨⟨⟩, _, h3⟩ := except_bind_ok h2
  obtain ⟨⟨inVid, inShape⟩, _, h4⟩ := except_bind_ok h3
  obtain ⟨_, _, h5⟩ := except_bind_ok h4
  obtain ⟨⟨⟩, _, h6⟩ := except_bind_ok h5
  cases h6
  exact mapShapeMatches_step_single hInv hReshAcc nd.outputs[0]! inShape
    (if nd.name.isEmpty then nd.outputs[0]! else nd.name) (.lut (.lut .sigmoid)) #[inVid]
    (fun _ hC => by cases hC) (fun _ _ _ _ hC => by cases hC)

private theorem lowerHardSigmoid_shapeMatches
    {inputs : List (ValueId × String × TensorType)}
    {acc : List (IRNode CoreOp)} {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nd : OnnxNode} {coreNds : List (IRNode CoreOp)}
    (hInv : MapShapeMatchesGraph inputs acc nextVid mp)
    (hReshAcc : ReshapeInputsFromMap inputs acc nextVid)
    (h : lowerHardSigmoid nextVid mp nd = .ok (nextVid', mp', coreNds)) :
    MapShapeMatchesGraph inputs (coreNds.reverse ++ acc) nextVid' mp' ∧
    ReshapeInputsFromMap inputs (coreNds.reverse ++ acc) nextVid' := by
  unfold lowerHardSigmoid at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨hs, _, h2⟩ := except_bind_ok h1
  obtain ⟨⟨⟩, _, h3⟩ := except_bind_ok h2
  obtain ⟨⟨inVid, inShape⟩, _, h4⟩ := except_bind_ok h3
  obtain ⟨_, _, h5⟩ := except_bind_ok h4
  obtain ⟨⟨⟩, _, h6⟩ := except_bind_ok h5
  cases h6
  exact mapShapeMatches_step_single hInv hReshAcc nd.outputs[0]! inShape
    (if nd.name.isEmpty then nd.outputs[0]! else nd.name) (.lut (.lut (.hardSigmoid hs.alpha 0.5))) #[inVid]
    (fun _ hC => by cases hC) (fun _ _ _ _ hC => by cases hC)

private theorem lowerHardSwish_shapeMatches
    {inputs : List (ValueId × String × TensorType)}
    {acc : List (IRNode CoreOp)} {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nd : OnnxNode} {coreNds : List (IRNode CoreOp)}
    (hInv : MapShapeMatchesGraph inputs acc nextVid mp)
    (hReshAcc : ReshapeInputsFromMap inputs acc nextVid)
    (h : lowerHardSwish nextVid mp nd = .ok (nextVid', mp', coreNds)) :
    MapShapeMatchesGraph inputs (coreNds.reverse ++ acc) nextVid' mp' ∧
    ReshapeInputsFromMap inputs (coreNds.reverse ++ acc) nextVid' := by
  unfold lowerHardSwish at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨_, h2⟩ := except_ite_throw_ok h1
  obtain ⟨⟨⟩, _, h3⟩ := except_bind_ok h2
  obtain ⟨⟨inVid, inShape⟩, _, h4⟩ := except_bind_ok h3
  obtain ⟨_, _, h5⟩ := except_bind_ok h4
  obtain ⟨⟨⟩, _, h6⟩ := except_bind_ok h5
  cases h6
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  refine ⟨⟨fun nm vid sh isC hLu => ?_,
    fun inp hInp => Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (hInv.2.1 inp hInp)),
    fun n hN v outTy hOut => ?_⟩, ?_, ?_⟩
  · unfold lookupLowerMap at hLu
    by_cases hEq : (nd.outputs[0]! == nm) = true
    · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
      rcases hLu with ⟨rfl, rfl, rfl⟩
      refine ⟨Nat.lt_succ_self _, fun _ => ⟨fun inp hInp hV => absurd (hV ▸ hInv.2.1 inp hInp) (Nat.not_lt.mpr (Nat.le_succ _)),
        fun n hN outTy hOut => ?_⟩⟩
      rcases List.mem_cons.mp hN with rfl | hN1
      · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
        rcases hOut with ⟨_, rfl⟩; simp
      · rcases List.mem_cons.mp hN1 with rfl | hOld
        · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
          exact absurd hOut.1 (Nat.succ_ne_self nextVid)
        · exact absurd (hInv.2.2 n hOld (nextVid + 1) outTy hOut) (Nat.not_lt.mpr (Nat.le_succ _))
    · have hF : (nd.outputs[0]! == nm) = false := Bool.eq_false_iff.mpr hEq
      rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
      obtain ⟨hLt, hSh4⟩ := hInv.1 nm vid sh isC hLu
      refine ⟨Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hLt), fun hLen4 => ⟨(hSh4 hLen4).1, fun n hN outTy hOut => ?_⟩⟩
      rcases List.mem_cons.mp hN with rfl | hN1
      · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
        exact absurd hOut.1 (Nat.ne_of_lt (Nat.lt_succ_of_lt hLt))
      · rcases List.mem_cons.mp hN1 with rfl | hOld
        · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
          exact absurd hOut.1 (Nat.ne_of_lt hLt)
        · exact (hSh4 hLen4).2 n hOld outTy hOut
  · rcases List.mem_cons.mp hN with rfl | hN1
    · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
      rw [hOut.1]; exact Nat.lt_succ_self _
    · rcases List.mem_cons.mp hN1 with rfl | hOld
      · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
        rw [hOut.1]; exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)
      · exact Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (hInv.2.2 n hOld v outTy hOut))
  · intro n hN c hOpC
    rcases List.mem_cons.mp hN with rfl | hN1
    · cases hOpC
    · rcases List.mem_cons.mp hN1 with rfl | hOld
      · cases hOpC
      · obtain ⟨hO, hI⟩ := hReshAcc.1 n hOld c hOpC
        refine ⟨hO, fun inId hIns => ?_⟩
        obtain ⟨hInLt, hInInp, hInAcc⟩ := hI inId hIns
        refine ⟨Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hInLt), hInInp, fun pnd hPnd outTy hOut => ?_⟩
        rcases List.mem_cons.mp hPnd with rfl | hPnd1
        · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
          exact absurd hOut.1 (Nat.ne_of_lt (Nat.lt_succ_of_lt hInLt))
        · rcases List.mem_cons.mp hPnd1 with rfl | hPndOld
          · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
            exact absurd hOut.1 (Nat.ne_of_lt hInLt)
          · exact hInAcc pnd hPndOld outTy hOut
  · intro n hN sc0 sc1 sh sw hOpS inId hIns
    rcases List.mem_cons.mp hN with rfl | hN1
    · cases hOpS
    · rcases List.mem_cons.mp hN1 with rfl | hOld
      · cases hOpS
      · obtain ⟨hInLt, hInInp, hInAcc⟩ := hReshAcc.2 n hOld sc0 sc1 sh sw hOpS inId hIns
        refine ⟨Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hInLt), hInInp, fun pnd hPnd outTy hOut => ?_⟩
        rcases List.mem_cons.mp hPnd with rfl | hPnd1
        · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
          exact absurd hOut.1 (Nat.ne_of_lt (Nat.lt_succ_of_lt hInLt))
        · rcases List.mem_cons.mp hPnd1 with rfl | hPndOld
          · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
            exact absurd hOut.1 (Nat.ne_of_lt hInLt)
          · exact hInAcc pnd hPndOld outTy hOut

private theorem lowerOnnxPeBinary_shapeMatches
    {opName : String} {bop : ElemBinaryOp}
    {inputs : List (ValueId × String × TensorType)}
    {acc : List (IRNode CoreOp)} {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nd : OnnxNode} {coreNds : List (IRNode CoreOp)}
    (hInv : MapShapeMatchesGraph inputs acc nextVid mp)
    (hReshAcc : ReshapeInputsFromMap inputs acc nextVid)
    (h : lowerOnnxPeBinary opName bop nextVid mp nd = .ok (nextVid', mp', coreNds)) :
    MapShapeMatchesGraph inputs (coreNds.reverse ++ acc) nextVid' mp' ∧
    ReshapeInputsFromMap inputs (coreNds.reverse ++ acc) nextVid' := by
  unfold lowerOnnxPeBinary at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨_, h2⟩ := except_ite_throw_ok h1
  obtain ⟨⟨⟩, _, h3⟩ := except_bind_ok h2
  obtain ⟨⟨lhsVid, lhsShape⟩, _, h4⟩ := except_bind_ok h3
  obtain ⟨⟨rhsVid, rhsShape⟩, _, h5⟩ := except_bind_ok h4
  cases hBc : onnxBroadcastShape? lhsShape rhsShape with
  | none => simp [hBc] at h5
  | some outSh =>
    simp only [hBc] at h5
    cases hOD : logicalToDims? outSh with
    | none => simp [hOD] at h5
    | some outD =>
      simp only [hOD] at h5
      cases hLD : alignToLogical? lhsShape outSh with
      | none => simp [hLD] at h5
      | some lhsD =>
        simp only [hLD] at h5
        cases hRD : alignToLogical? rhsShape outSh with
        | none => simp [hRD] at h5
        | some rhsD =>
          simp only [hRD] at h5
          obtain ⟨_, h6⟩ := except_ite_throw_ok h5
          cases h6
          exact mapShapeMatches_step_single hInv hReshAcc nd.outputs[0]! outSh
            (if nd.name.isEmpty then nd.outputs[0]! else nd.name) (.elemBinary bop) #[lhsVid, rhsVid]
            (fun _ hC => by cases hC) (fun _ _ _ _ hC => by cases hC)

private theorem lowerConv_shapeMatches
    {inputs : List (ValueId × String × TensorType)}
    {acc : List (IRNode CoreOp)} {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nd : OnnxNode} {coreNds : List (IRNode CoreOp)}
    (hInv : MapShapeMatchesGraph inputs acc nextVid mp)
    (hReshAcc : ReshapeInputsFromMap inputs acc nextVid)
    (h : lowerConv nextVid mp nd = .ok (nextVid', mp', coreNds)) :
    MapShapeMatchesGraph inputs (coreNds.reverse ++ acc) nextVid' mp' ∧
    ReshapeInputsFromMap inputs (coreNds.reverse ++ acc) nextVid' := by
  unfold lowerConv at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨⟨⟩, _, h2⟩ := except_bind_ok h1
  obtain ⟨⟨xVid, xShape⟩, _, h3⟩ := except_bind_ok h2
  obtain ⟨⟨wVid, wShape⟩, _, h4⟩ := except_bind_ok h3
  obtain ⟨bInfo?, _, h5⟩ := except_bind_ok h4
  obtain ⟨attrs, _, h6⟩ := except_bind_ok h5
  obtain ⟨rc, _, h7⟩ := except_bind_ok h6
  cases h7
  cases bInfo? with
  | none =>
    exact mapShapeMatches_step_single hInv hReshAcc nd.outputs[0]! rc.outShape
      (if nd.name.isEmpty then nd.outputs[0]! else nd.name)
      (.conv rc.kh rc.kw rc.sy rc.sx rc.pads rc.groups false .none)
      #[xVid, wVid]
      (fun _ hC => by cases hC) (fun _ _ _ _ hC => by cases hC)
  | some b =>
    exact mapShapeMatches_step_single hInv hReshAcc nd.outputs[0]! rc.outShape
      (if nd.name.isEmpty then nd.outputs[0]! else nd.name)
      (.conv rc.kh rc.kw rc.sy rc.sx rc.pads rc.groups true .none)
      #[xVid, wVid, b.1]
      (fun _ hC => by cases hC) (fun _ _ _ _ hC => by cases hC)

private theorem lowerGlobalAveragePool_shapeMatches
    {inputs : List (ValueId × String × TensorType)}
    {acc : List (IRNode CoreOp)} {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nd : OnnxNode} {coreNds : List (IRNode CoreOp)}
    (hInv : MapShapeMatchesGraph inputs acc nextVid mp)
    (hReshAcc : ReshapeInputsFromMap inputs acc nextVid)
    (h : lowerGlobalAveragePool nextVid mp nd = .ok (nextVid', mp', coreNds)) :
    MapShapeMatchesGraph inputs (coreNds.reverse ++ acc) nextVid' mp' ∧
    ReshapeInputsFromMap inputs (coreNds.reverse ++ acc) nextVid' := by
  unfold lowerGlobalAveragePool at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨_, h2⟩ := except_ite_throw_ok h1
  obtain ⟨⟨⟩, _, h3⟩ := except_bind_ok h2
  obtain ⟨⟨inVid, inShape⟩, hInAct, h4⟩ := except_bind_ok h3
  obtain ⟨⟨c, h', w'⟩, hShOk, h5⟩ := except_bind_ok h4
  obtain ⟨_, h6⟩ := except_ite_throw_ok h5
  have hLu' : lookupLowerMap mp nd.inputs[0]! = some (inVid, [1, c, h', w'], false) :=
    expectShape1CHW_ok hShOk ▸ lookupActivation_ok hInAct
  by_cases hSplit : (c > maxMultiPassPeReduceChannels && (h' > 1 || w' > 512)) = true
  · simp only [hSplit, ↓reduceIte] at h6
    cases h6
    have hCBig : maxMultiPassPeReduceChannels < c := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hSplit
      exact hSplit.1
    let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
    let res := buildGapSplitChunks baseName inVid c h' w' 0 nextVid
    obtain ⟨hNvLe, hChunkProps⟩ := buildGapSplitChunks_props baseName inVid c h' w' 0 nextVid (Nat.zero_le c) hCBig
    have hNvLe' : nextVid ≤ res.1 := hNvLe
    let concatNode : IRNode CoreOp := {
      name := baseName
      op := .concat 1
      inputs := res.2.2.toArray
      outputs := #[(res.1, { shape := #[1, c, 1, 1], dtype := .fp16 })]
    }
    have hNewOutGe : ∀ n ∈ (res.2.1 ++ [concatNode]).reverse, ∀ v outTy,
        (v, outTy) ∈ n.outputs.toList → nextVid ≤ v ∧ v < res.1 + 1 := by
      intro n hn v outTy hOut
      have hn' : n ∈ res.2.1 ++ [concatNode] := List.mem_reverse.mp hn
      rcases List.mem_append.mp hn' with hInC | hInCc
      · obtain ⟨hLo, hHi⟩ := (hChunkProps n hInC).2.2.2.2 v outTy hOut
        exact ⟨hLo, Nat.lt_succ_of_lt hHi⟩
      · simp only [List.mem_singleton] at hInCc; subst hInCc
        simp only [concatNode, List.mem_singleton, Prod.mk.injEq] at hOut
        rcases hOut with ⟨rfl, _⟩
        exact ⟨hNvLe', Nat.lt_succ_self _⟩
    obtain ⟨hInLt, hInSh4⟩ := hInv.1 _ _ _ _ hLu'
    obtain ⟨hInInp, hInAcc⟩ := hInSh4 rfl
    refine ⟨⟨fun nm vid sh isC hLu1 => ?_, fun inp hInp => Nat.lt_of_lt_of_le (hInv.2.1 inp hInp) (Nat.le_succ_of_le hNvLe'), fun n hN v outTy hOut => ?_⟩, ?_, ?_⟩
    · unfold lookupLowerMap at hLu1
      by_cases hEq : (nd.outputs[0]! == nm) = true
      · rw [hEq] at hLu1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu1
        rcases hLu1 with ⟨rfl, rfl, rfl⟩
        refine ⟨Nat.lt_succ_self _, fun _ => ⟨fun inp hInp hV => absurd (hV ▸ hInv.2.1 inp hInp) (Nat.not_lt.mpr hNvLe'),
          fun n hN outTy hOut => ?_⟩⟩
        rcases List.mem_append.mp hN with hInNew | hOld
        · have hn' : n ∈ res.2.1 ++ [concatNode] := List.mem_reverse.mp hInNew
          rcases List.mem_append.mp hn' with hInC | hInCc
          · have hHi := ((hChunkProps n hInC).2.2.2.2 res.1 outTy hOut).2
            exact absurd hHi (Nat.lt_irrefl _)
          · simp only [List.mem_singleton] at hInCc; subst hInCc
            simp only [concatNode, List.mem_singleton, Prod.mk.injEq] at hOut
            rcases hOut with ⟨_, rfl⟩; simp
        · have hOldLt := hInv.2.2 n hOld res.1 outTy hOut
          exact absurd hOldLt (Nat.not_lt.mpr hNvLe')
      · have hF : (nd.outputs[0]! == nm) = false := Bool.eq_false_iff.mpr hEq
        rw [hF] at hLu1; simp only [Bool.false_eq_true, ↓reduceIte] at hLu1
        obtain ⟨hLt, hSh4⟩ := hInv.1 nm vid sh isC hLu1
        refine ⟨Nat.lt_of_lt_of_le hLt (Nat.le_succ_of_le hNvLe'), fun hLen4 => ⟨(hSh4 hLen4).1, fun n hN outTy hOut => ?_⟩⟩
        rcases List.mem_append.mp hN with hInNew | hOld
        · have hLo := (hNewOutGe n hInNew vid outTy hOut).1
          exact absurd hLt (Nat.not_lt.mpr hLo)
        · exact (hSh4 hLen4).2 n hOld outTy hOut
    · rcases List.mem_append.mp hN with hInNew | hOld
      · exact (hNewOutGe n hInNew v outTy hOut).2
      · exact Nat.lt_of_lt_of_le (hInv.2.2 n hOld v outTy hOut) (Nat.le_succ_of_le hNvLe')
    · intro n hN c' hOpR
      rcases List.mem_append.mp hN with hInNew | hOld
      · have hn' : n ∈ res.2.1 ++ [concatNode] := List.mem_reverse.mp hInNew
        rcases List.mem_append.mp hn' with hInC | hInCc
        · exact absurd hOpR ((hChunkProps n hInC).2.2.1 c')
        · simp only [List.mem_singleton] at hInCc; subst hInCc; cases hOpR
      · obtain ⟨hO, hI⟩ := hReshAcc.1 n hOld c' hOpR
        refine ⟨hO, fun inId hIns => ?_⟩
        obtain ⟨hLtI, hInpI, hAccI⟩ := hI inId hIns
        refine ⟨Nat.lt_of_lt_of_le hLtI (Nat.le_succ_of_le hNvLe'), hInpI, fun pnd hPnd outTy hOut => ?_⟩
        rcases List.mem_append.mp hPnd with hInNew | hPndOld
        · have hLo := (hNewOutGe pnd hInNew inId outTy hOut).1
          exact absurd hLtI (Nat.not_lt.mpr hLo)
        · exact hAccI pnd hPndOld outTy hOut
    · intro n hN sc0 sc1 sh sw hOpS inId hIns
      rcases List.mem_append.mp hN with hInNew | hOld
      · have hn' : n ∈ res.2.1 ++ [concatNode] := List.mem_reverse.mp hInNew
        rcases List.mem_append.mp hn' with hInC | hInCc
        · rcases (hChunkProps n hInC).2.2.2.1 with ⟨c0', c1', _, hStrict, hSlEq, hInEq⟩ | hRd
          · rw [hSlEq] at hOpS
            injection hOpS with hBegEq hEndEq _
            have hBL := congrArg Array.toList hBegEq
            have hEL := congrArg Array.toList hEndEq
            simp only [List.cons.injEq, and_true, true_and] at hBL hEL
            rcases hBL with rfl
            rcases hEL with ⟨rfl, rfl, rfl⟩
            rw [hInEq] at hIns
            have hIL := congrArg Array.toList hIns
            simp only [List.cons.injEq, and_true] at hIL
            subst hIL
            refine ⟨Nat.lt_of_lt_of_le hInLt (Nat.le_succ_of_le hNvLe'), fun inp hInp hV => ⟨c, hInInp inp hInp hV, hStrict⟩, fun pnd hPnd outTy hOut => ?_⟩
            rcases List.mem_append.mp hPnd with hPndNew | hPndOld
            · have hLo := (hNewOutGe pnd hPndNew inVid outTy hOut).1
              exact absurd hInLt (Nat.not_lt.mpr hLo)
            · exact ⟨c, hInAcc pnd hPndOld outTy hOut, hStrict⟩
          · rw [hRd] at hOpS; cases hOpS
        · simp only [List.mem_singleton] at hInCc; subst hInCc; cases hOpS
      · obtain ⟨hLtI, hInpI, hAccI⟩ := hReshAcc.2 n hOld sc0 sc1 sh sw hOpS inId hIns
        refine ⟨Nat.lt_of_lt_of_le hLtI (Nat.le_succ_of_le hNvLe'), hInpI, fun pnd hPnd outTy hOut => ?_⟩
        rcases List.mem_append.mp hPnd with hInNew | hPndOld
        · have hLo := (hNewOutGe pnd hInNew inId outTy hOut).1
          exact absurd hLtI (Nat.not_lt.mpr hLo)
        · exact hAccI pnd hPndOld outTy hOut
  · have hSplitF : (c > maxMultiPassPeReduceChannels && (h' > 1 || w' > 512)) = false :=
      Bool.eq_false_iff.mpr hSplit
    simp only [hSplitF, Bool.false_eq_true, ↓reduceIte] at h6
    cases h6
    exact mapShapeMatches_step_single hInv hReshAcc nd.outputs[0]! [1, c, 1, 1]
      (if nd.name.isEmpty then nd.outputs[0]! else nd.name) (.reduce .mean #[2, 3] true 0) #[inVid]
      (fun _ hC => by cases hC) (fun _ _ _ _ hC => by cases hC)

private theorem lowerFlatten_shapeMatches
    {inputs : List (ValueId × String × TensorType)}
    {acc : List (IRNode CoreOp)} {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nd : OnnxNode} {coreNds : List (IRNode CoreOp)}
    (hInv : MapShapeMatchesGraph inputs acc nextVid mp)
    (hReshAcc : ReshapeInputsFromMap inputs acc nextVid)
    (h : lowerFlatten nextVid mp nd = .ok (nextVid', mp', coreNds)) :
    MapShapeMatchesGraph inputs (coreNds.reverse ++ acc) nextVid' mp' ∧
    ReshapeInputsFromMap inputs (coreNds.reverse ++ acc) nextVid' := by
  unfold lowerFlatten at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨axis, _, h2⟩ := except_bind_ok h1
  obtain ⟨⟨⟩, _, h3⟩ := except_bind_ok h2
  obtain ⟨⟨inVid, inShape⟩, hInAct, h4⟩ := except_bind_ok h3
  obtain ⟨c, hShOk, h5⟩ := except_bind_ok h4
  obtain ⟨_, h6⟩ := except_ite_throw_ok h5
  obtain ⟨_, h7⟩ := except_ite_throw_ok h6
  cases h7
  have hLu' : lookupLowerMap mp nd.inputs[0]! = some (inVid, [1, c, 1, 1], false) :=
    expectShape1C11_ok hShOk ▸ lookupActivation_ok hInAct
  obtain ⟨hInLt, hInSh4⟩ := hInv.1 _ _ _ _ hLu'
  obtain ⟨hInInp, hInAcc⟩ := hInSh4 rfl
  apply mapShapeMatches_step_single hInv hReshAcc nd.outputs[0]! [1, c]
    (if nd.name.isEmpty then nd.outputs[0]! else nd.name) (.reshape #[1, c]) #[inVid]
  · intro c' hEqR
    have hArrEq : (#[1, c] : Array Nat) = #[1, c'] := by cases hEqR; rfl
    have hL := congrArg Array.toList hArrEq
    simp only [List.cons.injEq, and_true, true_and] at hL
    subst hL
    refine ⟨rfl, fun inId hIns => ?_⟩
    have hInL := congrArg Array.toList hIns
    simp only [List.cons.injEq, and_true] at hInL
    subst hInL
    exact ⟨hInLt, hInInp, hInAcc⟩
  · intro _ _ _ _ hC; cases hC

private theorem lowerGemm_shapeMatches
    {inits : List OnnxInitSpec} {inputs : List (ValueId × String × TensorType)}
    {acc : List (IRNode CoreOp)} {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nd : OnnxNode} {coreNds : List (IRNode CoreOp)}
    (hInv : MapShapeMatchesGraph inputs acc nextVid mp)
    (hReshAcc : ReshapeInputsFromMap inputs acc nextVid)
    (h : lowerGemm inits nextVid mp nd = .ok (nextVid', mp', coreNds)) :
    MapShapeMatchesGraph inputs (coreNds.reverse ++ acc) nextVid' mp' ∧
    ReshapeInputsFromMap inputs (coreNds.reverse ++ acc) nextVid' := by
  unfold lowerGemm at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  cases hAttrs : parseOnnxGemmAttrs nd.attributes.toList with
  | ok u =>
    cases u
    simp only [hAttrs] at h1
    obtain ⟨⟨⟩, _, h3⟩ := except_bind_ok h1
    obtain ⟨⟨aVid, aShape⟩, _, h4⟩ := except_bind_ok h3
    cases hInitB : lookupOnnxInitSpec inits nd.inputs[1]! with
    | none => simp [hInitB] at h4
    | some bSpec =>
      simp only [hInitB] at h4
      obtain ⟨cInfo?, _, h5⟩ := except_bind_ok h4
      obtain ⟨cin, _, h6⟩ := except_bind_ok h5
      obtain ⟨⟨cout, cinB⟩, _, h7⟩ := except_bind_ok h6
      obtain ⟨_, h8⟩ := except_ite_throw_ok h7
      obtain ⟨_, h9⟩ := except_ite_throw_ok h8
      obtain ⟨⟨⟩, _, h10⟩ := except_bind_ok h9
      cases h10
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      refine ⟨⟨fun nm vid sh isC hLu => ?_,
        fun inp hInp => Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (hInv.2.1 inp hInp)),
        fun n hN v outTy hOut => ?_⟩, ?_, ?_⟩
      · unfold lookupLowerMap at hLu
        by_cases hEq : (nd.outputs[0]! == nm) = true
        · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
          rcases hLu with ⟨rfl, rfl, rfl⟩
          refine ⟨Nat.lt_succ_self _, fun hLen4 => by simp at hLen4⟩
        · have hF : (nd.outputs[0]! == nm) = false := Bool.eq_false_iff.mpr hEq
          rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
          obtain ⟨hLt, hSh4⟩ := hInv.1 nm vid sh isC hLu
          refine ⟨Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hLt), fun hLen4 => ⟨(hSh4 hLen4).1, fun n hN outTy hOut => ?_⟩⟩
          rcases List.mem_cons.mp hN with rfl | hN1
          · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
            exact absurd hOut.1 (Nat.ne_of_lt (Nat.lt_succ_of_lt hLt))
          · rcases List.mem_cons.mp hN1 with rfl | hOld
            · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
              exact absurd hOut.1 (Nat.ne_of_lt hLt)
            · exact (hSh4 hLen4).2 n hOld outTy hOut
      · rcases List.mem_cons.mp hN with rfl | hN1
        · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
          rw [hOut.1]; exact Nat.lt_succ_self _
        · rcases List.mem_cons.mp hN1 with rfl | hOld
          · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
            rw [hOut.1]; exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)
          · exact Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (hInv.2.2 n hOld v outTy hOut))
      · intro n hN c hOpC
        rcases List.mem_cons.mp hN with rfl | hN1
        · cases hOpC
        · rcases List.mem_cons.mp hN1 with rfl | hOld
          · cases hOpC
          · obtain ⟨hO, hI⟩ := hReshAcc.1 n hOld c hOpC
            refine ⟨hO, fun inId hIns => ?_⟩
            obtain ⟨hInLt, hInInp, hInAcc⟩ := hI inId hIns
            refine ⟨Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hInLt), hInInp, fun pnd hPnd outTy hOut => ?_⟩
            rcases List.mem_cons.mp hPnd with rfl | hPnd1
            · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
              exact absurd hOut.1 (Nat.ne_of_lt (Nat.lt_succ_of_lt hInLt))
            · rcases List.mem_cons.mp hPnd1 with rfl | hPndOld
              · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
                exact absurd hOut.1 (Nat.ne_of_lt hInLt)
              · exact hInAcc pnd hPndOld outTy hOut
      · intro n hN sc0 sc1 sh sw hOpS inId hIns
        rcases List.mem_cons.mp hN with rfl | hN1
        · cases hOpS
        · rcases List.mem_cons.mp hN1 with rfl | hOld
          · cases hOpS
          · obtain ⟨hInLt, hInInp, hInAcc⟩ := hReshAcc.2 n hOld sc0 sc1 sh sw hOpS inId hIns
            refine ⟨Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hInLt), hInInp, fun pnd hPnd outTy hOut => ?_⟩
            rcases List.mem_cons.mp hPnd with rfl | hPnd1
            · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
              exact absurd hOut.1 (Nat.ne_of_lt (Nat.lt_succ_of_lt hInLt))
            · rcases List.mem_cons.mp hPnd1 with rfl | hPndOld
              · simp only [List.mem_singleton, Prod.mk.injEq] at hOut
                exact absurd hOut.1 (Nat.ne_of_lt hInLt)
              · exact hInAcc pnd hPndOld outTy hOut
  | error err =>
    simp only [hAttrs] at h1
    cases hMode : parseOnnxGemmMode nd.attributes.toList with
    | error _ => simp [hMode] at h1
    | ok mode =>
      cases mode with
      | staticMatVec => simp [hMode] at h1
      | dynamicMatMul scaleBits =>
        simp only [hMode] at h1
        obtain ⟨_, h2⟩ := except_ite_throw_ok h1
        obtain ⟨⟨⟩, _, h3⟩ := except_bind_ok h2
        obtain ⟨⟨aVid, aShape⟩, _, h4⟩ := except_bind_ok h3
        obtain ⟨⟨bVid, bShape⟩, _, h5⟩ := except_bind_ok h4
        split at h5
        · rename_i m k kB n _ _
          obtain ⟨_, h6⟩ := except_ite_throw_ok h5
          cases h6
          exact mapShapeMatches_step_single_core hInv hReshAcc nd.outputs[0]! [m, n] [1, m, n]
            (fun hLen4 => by simp at hLen4)
            (if nd.name.isEmpty then nd.outputs[0]! else nd.name)
            (.matmul false false scaleBits) #[aVid, bVid]
            (fun _ hC => by cases hC) (fun _ _ _ _ hC => by cases hC)
        · cases h5

private theorem lowerPool_shapeMatches
    {kind : PoolKind} {inputs : List (ValueId × String × TensorType)}
    {acc : List (IRNode CoreOp)} {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nd : OnnxNode} {coreNds : List (IRNode CoreOp)}
    (hInv : MapShapeMatchesGraph inputs acc nextVid mp)
    (hReshAcc : ReshapeInputsFromMap inputs acc nextVid)
    (h : lowerPool kind nextVid mp nd = .ok (nextVid', mp', coreNds)) :
    MapShapeMatchesGraph inputs (coreNds.reverse ++ acc) nextVid' mp' ∧
    ReshapeInputsFromMap inputs (coreNds.reverse ++ acc) nextVid' := by
  unfold lowerPool at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨⟨⟩, _, h2⟩ := except_bind_ok h1
  obtain ⟨⟨inVid, inShape⟩, _, h3⟩ := except_bind_ok h2
  obtain ⟨⟨c, h', w'⟩, _, h4⟩ := except_bind_ok h3
  obtain ⟨attrs, _, h5⟩ := except_bind_ok h4
  obtain ⟨resolved, _, h6⟩ := except_bind_ok h5
  obtain ⟨⟨backend, gh, gw⟩, _, h7⟩ := except_bind_ok h6
  obtain ⟨_, h8⟩ := except_ite_throw_ok h7
  cases h8
  exact mapShapeMatches_step_single hInv hReshAcc nd.outputs[0]! resolved.outShape
    (if nd.name.isEmpty then nd.outputs[0]! else nd.name)
    (.pool kind resolved.kh resolved.kw resolved.sh resolved.sw resolved.pad resolved.excludePad)
    #[inVid]
    (fun _ hC => by cases hC) (fun _ _ _ _ hC => by cases hC)

private theorem lowerConcat_shapeMatches
    {inputs : List (ValueId × String × TensorType)}
    {acc : List (IRNode CoreOp)} {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nd : OnnxNode} {coreNds : List (IRNode CoreOp)}
    (hInv : MapShapeMatchesGraph inputs acc nextVid mp)
    (hReshAcc : ReshapeInputsFromMap inputs acc nextVid)
    (h : lowerConcat nextVid mp nd = .ok (nextVid', mp', coreNds)) :
    MapShapeMatchesGraph inputs (coreNds.reverse ++ acc) nextVid' mp' ∧
    ReshapeInputsFromMap inputs (coreNds.reverse ++ acc) nextVid' := by
  unfold lowerConcat at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨_, _, h2⟩ := except_bind_ok h1
  obtain ⟨⟨⟩, _, h3⟩ := except_bind_ok h2
  obtain ⟨inInfos, _, h4⟩ := except_bind_ok h3
  obtain ⟨outShape, _, h5⟩ := except_bind_ok h4
  cases h5
  exact mapShapeMatches_step_single hInv hReshAcc nd.outputs[0]! outShape
    (if nd.name.isEmpty then nd.outputs[0]! else nd.name)
    (.concat 1) (inInfos.map Prod.fst).toArray
    (fun _ hC => by cases hC) (fun _ _ _ _ hC => by cases hC)

theorem lowerOnnxNode_shapeMatches
    {inits : List OnnxInitSpec} {inputs : List (ValueId × String × TensorType)}
    {acc : List (IRNode CoreOp)} {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nd : OnnxNode} {coreNds : List (IRNode CoreOp)}
    (hInv : MapShapeMatchesGraph inputs acc nextVid mp)
    (hReshAcc : ReshapeInputsFromMap inputs acc nextVid)
    (h : lowerOnnxNode inits nextVid mp nd = .ok (nextVid', mp', coreNds)) :
    MapShapeMatchesGraph inputs (coreNds.reverse ++ acc) nextVid' mp' ∧
    ReshapeInputsFromMap inputs (coreNds.reverse ++ acc) nextVid' := by
  unfold lowerOnnxNode at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  cases hOp : nd.opType with
  | _ =>
    rw [hOp] at h1
    split at h1
    · exact lowerRelu_shapeMatches hInv hReshAcc h1
    · exact lowerClip_shapeMatches hInv hReshAcc h1
    · exact lowerSigmoid_shapeMatches hInv hReshAcc h1
    · exact lowerHardSigmoid_shapeMatches hInv hReshAcc h1
    · exact lowerHardSwish_shapeMatches hInv hReshAcc h1
    · exact lowerOnnxPeBinary_shapeMatches hInv hReshAcc h1
    · exact lowerOnnxPeBinary_shapeMatches hInv hReshAcc h1
    · exact lowerOnnxPeBinary_shapeMatches hInv hReshAcc h1
    · exact lowerConv_shapeMatches hInv hReshAcc h1
    · exact lowerGlobalAveragePool_shapeMatches hInv hReshAcc h1
    · exact lowerPool_shapeMatches hInv hReshAcc h1
    · exact lowerPool_shapeMatches hInv hReshAcc h1
    · exact lowerFlatten_shapeMatches hInv hReshAcc h1
    · exact lowerGemm_shapeMatches hInv hReshAcc h1
    · exact lowerConcat_shapeMatches hInv hReshAcc h1
    · cases h1

theorem lowerOnnxNodes_shapeMatches
    {inits : List OnnxInitSpec} {inputs : List (ValueId × String × TensorType)}
    {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {nodes : List OnnxNode} {acc coreNodes : List (IRNode CoreOp)}
    (hInv : MapShapeMatchesGraph inputs acc nextVid mp)
    (hReshAcc : ReshapeInputsFromMap inputs acc nextVid)
    (h : lowerOnnxNodes inits nextVid mp nodes acc = .ok (nextVid', mp', coreNodes)) :
    ReshapeInputsFromMap inputs coreNodes nextVid' := by
  induction nodes generalizing nextVid mp acc with
  | nil =>
    unfold lowerOnnxNodes at h
    cases h
    refine ⟨fun nd hMem c hOp => ?_, fun nd hMem sc0 sc1 sh sw hOp inId hIns => ?_⟩
    · obtain ⟨hO, hI⟩ := hReshAcc.1 nd (List.mem_reverse.mp hMem) c hOp
      refine ⟨hO, fun inId hIns => ?_⟩
      obtain ⟨hLt, hInInp, hInAcc⟩ := hI inId hIns
      exact ⟨hLt, hInInp, fun pnd hPnd outTy hOut => hInAcc pnd (List.mem_reverse.mp hPnd) outTy hOut⟩
    · obtain ⟨hLt, hInInp, hInAcc⟩ := hReshAcc.2 nd (List.mem_reverse.mp hMem) sc0 sc1 sh sw hOp inId hIns
      exact ⟨hLt, hInInp, fun pnd hPnd outTy hOut => hInAcc pnd (List.mem_reverse.mp hPnd) outTy hOut⟩
  | cons nd rest ih =>
    unfold lowerOnnxNodes at h
    obtain ⟨⟨nv1, mp1, coreNds⟩, hStep, hTail⟩ := except_bind_ok h
    obtain ⟨hInv1, hResh1⟩ := lowerOnnxNode_shapeMatches hInv hReshAcc hStep
    exact ih hInv1 hResh1 hTail

-- ============================================================================
-- DCE, ViewSimplify, and Fusion Preservation
-- ============================================================================

theorem dceNodes_sublist {Op : Type} (nodes : List (IRNode Op)) (needed : List ValueId) :
    ∀ nd ∈ (dceNodes nodes needed).1, nd ∈ nodes := by
  induction nodes generalizing needed with
  | nil => intro nd h; simp [dceNodes] at h
  | cons nd rest ih =>
    intro x hx
    unfold dceNodes at hx
    dsimp only at hx
    split at hx
    · rcases List.mem_cons.mp hx with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih needed x hmem)
    · exact List.mem_cons_of_mem _ (ih needed x hx)

theorem findFirstNodeMatch_none_of_all {Op β : Type}
    (f : Nat → IRNode Op → Option β) (idx : Nat) (nodes : List (IRNode Op))
    (hNone : ∀ i nd, nd ∈ nodes → f i nd = none) :
    findFirstNodeMatch f idx nodes = none := by
  induction nodes generalizing idx with
  | nil => rfl
  | cons nd rest ih =>
    unfold findFirstNodeMatch
    rw [hNone idx nd List.mem_cons_self]
    exact ih (idx + 1) (fun i x hx => hNone i x (List.mem_cons_of_mem _ hx))

theorem applyFirstRule_none_of_all {Op : Type} (rules : List (RewriteRule Op))
    (g : SSAGraph Op) (hNone : ∀ r ∈ rules, r.apply g = none) :
    applyFirstRule rules g = none := by
  induction rules with
  | nil => rfl
  | cons r rest ih =>
    unfold applyFirstRule
    rw [hNone r List.mem_cons_self]
    exact ih (fun r' hr' => hNone r' (List.mem_cons_of_mem _ hr'))

theorem valueType_mem {Op : Type} (g : SSAGraph Op) (v : ValueId) (ty : TensorType)
    (h : g.valueType? v = some ty) :
    (∃ inp ∈ g.inputs.toList, inp.1 = v ∧ inp.2.2 = ty) ∨
    (∃ nd ∈ g.nodes.toList, (v, ty) ∈ nd.outputs.toList) := by
  unfold SSAGraph.valueType? at h
  cases hIn : g.inputs.find? (fun e => e.1 == v) with
  | some inp =>
    rw [hIn] at h; cases h
    have hMem := Array.mem_of_find?_eq_some hIn
    have hPred := Array.find?_some hIn
    exact Or.inl ⟨inp, Array.mem_toList_iff.mpr hMem, beq_iff_eq.mp hPred, rfl⟩
  | none =>
    rw [hIn] at h
    obtain ⟨nd, hNdMem, hSome⟩ := Array.exists_of_findSome?_eq_some h
    cases hOut : nd.outputs.find? (fun o => o.1 == v) with
    | none => rw [hOut] at hSome; cases hSome
    | some o =>
      rw [hOut] at hSome; simp only [Option.map_some, Option.some.injEq] at hSome
      have hOMem := Array.mem_of_find?_eq_some hOut
      have hOPred := Array.find?_some hOut
      rcases o with ⟨vid, outTy⟩
      dsimp only at hSome hOPred
      subst hSome
      have hVid : vid = v := beq_iff_eq.mp hOPred
      subst hVid
      exact Or.inr ⟨nd, Array.mem_toList_iff.mpr hNdMem, Array.mem_toList_iff.mpr hOMem⟩

theorem viewSimplify_eq_dce_of_supported {isConstVid : ValueId → Prop}
    (g : SSAGraph CoreOp) (fuel : Nat)
    (hSup : SupportedCoreNodes isConstVid g.nodes.toList)
    (hReshape4D : ReshapeInputsExact4D g) :
    viewSimplify g fuel = dce g := by
  have hNoRule : ∀ r ∈ viewSimplifyRules (Op := CoreOp), r.apply g = none := by
    intro r hr
    simp only [viewSimplifyRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · unfold ruleTransposeId; dsimp only
      exact findFirstNodeMatch_none_of_all _ 0 g.nodes.toList fun _ nd hmem => by
        cases hSup nd hmem with
        | lut _ _ hEq | elemBinary _ _ hEq _ | const _ hEq _
        | conv _ _ _ _ _ _ _ _ _ hEq | reduceMeanHW hEq | pool _ _ _ _ _ _ _ hEq
        | reshape1C _ hEq | sliceC _ _ _ _ _ hEq | concatC hEq | matmul _ _ _ hEq _ => rw [hEq]; rfl
    · unfold ruleTransposeCompose; dsimp only
      exact findFirstNodeMatch_none_of_all _ 0 g.nodes.toList fun _ nd hmem => by
        cases hSup nd hmem with
        | lut _ _ hEq | elemBinary _ _ hEq _ | const _ hEq _
        | conv _ _ _ _ _ _ _ _ _ hEq | reduceMeanHW hEq | pool _ _ _ _ _ _ _ hEq
        | reshape1C _ hEq | sliceC _ _ _ _ _ hEq | concatC hEq | matmul _ _ _ hEq _ => rw [hEq]; rfl
    · unfold ruleReshapeId; dsimp only
      exact findFirstNodeMatch_none_of_all _ 0 g.nodes.toList fun _ nd hmem => by
        cases hSup nd hmem with
        | reshape1C c hEq =>
          rw [hEq]; dsimp only [HasCoreOps.asCore?]
          cases hIn : nd.inputs.toList with
          | nil => rfl
          | cons inId ins =>
            cases ins with
            | cons _ _ => rfl
            | nil =>
              cases hOut : nd.outputs.toList with
              | nil => rfl
              | cons o outs =>
                cases outs with
                | cons _ _ => rfl
                | nil =>
                  rcases o with ⟨outId, outTy⟩
                  dsimp only
                  cases hVt : g.valueType? inId with
                  | none => rfl
                  | some inTy =>
                    have hInArr : nd.inputs = #[inId] := by
                      have := congrArg List.toArray hIn; simpa using this
                    have hInSh : inTy.shape.toList = [1, c, 1, 1] := by
                      obtain ⟨_, hI⟩ := hReshape4D.1 nd hmem c hEq
                      obtain ⟨hInp, hNd⟩ := hI inId hInArr
                      rcases valueType_mem g inId inTy hVt with ⟨inp, hM, hId, hTy⟩ | ⟨pnd, hM, hO⟩
                      · rw [← hTy]; exact hInp inp hM hId
                      · exact hNd pnd hM inTy hO
                    have hNe : ((#[1, c] : Array Nat) == inTy.shape) = false := by
                      cases hB : ((#[1, c] : Array Nat) == inTy.shape) with
                      | false => rfl
                      | true =>
                        have hArr : (#[1, c] : Array Nat) = inTy.shape := beq_iff_eq.mp hB
                        have hList := congrArg Array.toList hArr
                        rw [hInSh] at hList
                        simp at hList
                    simp [hNe]
        | lut _ _ hEq | elemBinary _ _ hEq _ | const _ hEq _
        | conv _ _ _ _ _ _ _ _ _ hEq | reduceMeanHW hEq | pool _ _ _ _ _ _ _ hEq
        | sliceC _ _ _ _ _ hEq | concatC hEq | matmul _ _ _ hEq _ => rw [hEq]; rfl
    · unfold ruleReshapeCompose; dsimp only
      exact findFirstNodeMatch_none_of_all _ 0 g.nodes.toList fun idx nd hmem => by
        cases hSup nd hmem with
        | reshape1C c hEq =>
          rw [hEq]; dsimp only [HasCoreOps.asCore?]
          cases hIn : nd.inputs.toList with
          | nil => rfl
          | cons midId ins =>
            cases ins with
            | cons _ _ => rfl
            | nil =>
              cases hOut : nd.outputs.toList with
              | nil => rfl
              | cons o outs =>
                cases outs with
                | cons _ _ => rfl
                | nil =>
                  rcases o with ⟨outId, outTy⟩
                  dsimp only
                  cases hProd : findSoleProducerBefore g.nodes.toList idx midId with
                  | none => rfl
                  | some pnd =>
                    dsimp only
                    unfold findSoleProducerBefore at hProd
                    have hPndMem : pnd ∈ g.nodes.toList :=
                      List.mem_of_mem_take (List.mem_of_find?_eq_some hProd)
                    have hPndPred := List.find?_some hProd
                    cases hSup pnd hPndMem with
                    | reshape1C c1 hPEq =>
                      cases hPO : pnd.outputs.toList with
                      | nil => rw [hPO] at hPndPred; cases hPndPred
                      | cons po pos =>
                        cases pos with
                        | cons _ _ => rw [hPO] at hPndPred; cases hPndPred
                        | nil =>
                          rcases po with ⟨vid, pOutTy⟩
                          rw [hPO] at hPndPred
                          have hVid : vid = midId := beq_iff_eq.mp hPndPred
                          subst vid
                          have hPArr : pnd.outputs = #[(midId, pOutTy)] := by
                            have := congrArg List.toArray hPO; simpa using this
                          have hInArr : nd.inputs = #[midId] := by
                            have := congrArg List.toArray hIn; simpa using this
                          have hSh2 : pOutTy.shape.toList = [1, c1] :=
                            (hReshape4D.1 pnd hPndMem c1 hPEq).1 midId pOutTy hPArr
                          have hSh4 : pOutTy.shape.toList = [1, c, 1, 1] :=
                            (hReshape4D.1 nd hmem c hEq).2 midId hInArr |>.2 pnd hPndMem pOutTy
                              (by simp [hPArr])
                          rw [hSh2] at hSh4
                          simp at hSh4
                    | lut _ _ hPEq | elemBinary _ _ hPEq _ | const _ hPEq _
                    | conv _ _ _ _ _ _ _ _ _ hPEq | reduceMeanHW hPEq | pool _ _ _ _ _ _ _ hPEq
                    | sliceC _ _ _ _ _ hPEq | concatC hPEq | matmul _ _ _ hPEq _ => rw [hPEq]
        | lut _ _ hEq | elemBinary _ _ hEq _ | const _ hEq _
        | conv _ _ _ _ _ _ _ _ _ hEq | reduceMeanHW hEq | pool _ _ _ _ _ _ _ hEq
        | sliceC _ _ _ _ _ hEq | concatC hEq | matmul _ _ _ hEq _ => rw [hEq]; rfl
    · unfold ruleSliceId; dsimp only
      exact findFirstNodeMatch_none_of_all _ 0 g.nodes.toList fun _ nd hmem => by
        cases hSup nd hmem with
        | sliceC c0 c1 h w _ hEq =>
          rw [hEq]; dsimp only [HasCoreOps.asCore?]
          cases hIn : nd.inputs.toList with
          | nil => rfl
          | cons inId ins =>
            cases ins with
            | cons _ _ => rfl
            | nil =>
              cases hOut : nd.outputs.toList with
              | nil => rfl
              | cons o outs =>
                cases outs with
                | cons _ _ => rfl
                | nil =>
                  rcases o with ⟨outId, outTy⟩
                  dsimp only
                  cases hVt : g.valueType? inId with
                  | none => rfl
                  | some inTy =>
                    have hInArr : nd.inputs = #[inId] := by
                      have := congrArg List.toArray hIn; simpa using this
                    obtain ⟨cIn, hInSh, hStrict⟩ : ∃ cIn, inTy.shape.toList = [1, cIn, h, w] ∧ (c0 ≠ 0 ∨ c1 ≠ cIn) := by
                      obtain ⟨hInp, hNd⟩ := hReshape4D.2 nd hmem c0 c1 h w hEq inId hInArr
                      rcases valueType_mem g inId inTy hVt with ⟨inp, hM, hId, hTy⟩ | ⟨pnd, hM, hO⟩
                      · rw [← hTy]; exact hInp inp hM hId
                      · exact hNd pnd hM inTy hO
                    have hSz : inTy.shape.size = 4 := by
                      have := congrArg List.length hInSh; simpa using this
                    have hCondFalse :
                        ((#[0, c0, 0, 0] : Array Nat) == Array.replicate inTy.shape.size 0 &&
                         (#[1, c1, h, w] : Array Nat) == inTy.shape &&
                         (#[1, 1, 1, 1] : Array Nat) == Array.replicate inTy.shape.size 1) = false := by
                      cases hB : ((#[0, c0, 0, 0] : Array Nat) == Array.replicate inTy.shape.size 0 &&
                          (#[1, c1, h, w] : Array Nat) == inTy.shape &&
                          (#[1, 1, 1, 1] : Array Nat) == Array.replicate inTy.shape.size 1) with
                      | false => rfl
                      | true =>
                        simp only [Bool.and_eq_true, beq_iff_eq, hSz] at hB
                        have hBL := congrArg Array.toList hB.1.1
                        have hEL := congrArg Array.toList hB.1.2
                        rw [hInSh] at hEL
                        simp only [Array.toList_replicate, List.replicate_succ, List.replicate_zero,
                          List.cons.injEq, and_true, true_and] at hBL hEL
                        rcases hStrict with hC0 | hC1
                        · exact absurd hBL hC0
                        · exact absurd hEL hC1
                    simp [hCondFalse]
        | lut _ _ hEq | elemBinary _ _ hEq _ | const _ hEq _
        | conv _ _ _ _ _ _ _ _ _ hEq | reduceMeanHW hEq | pool _ _ _ _ _ _ _ hEq
        | reshape1C _ hEq | concatC hEq | matmul _ _ _ hEq _ => rw [hEq]; rfl
  have hStepNone : applyFirstRule viewSimplifyRules g = none :=
    applyFirstRule_none_of_all viewSimplifyRules g hNoRule
  have hApp : ∀ k, applyRewrites k viewSimplifyRules g = g := fun k => by
    cases k with
    | zero => rfl
    | succ k' => unfold applyRewrites; rw [hStepNone]
  unfold viewSimplify
  dsimp only
  rw [hApp]

theorem ruleFuseConvActBitExact_apply_some {g g' : SSAGraph CoreOp} {P : Prop}
    (happ : ruleFuseConvActBitExact.apply g = some g')
    (k : ∀ (idx : Nat) (hidx : idx < g.nodes.size) (j : Nat) (_ : j < idx) (hjSz : j < g.nodes.size)
      (neAct : Lut.NeActSpec) (convAct : Conv.ConvActivation) (inId actOutId : ValueId) (actOutTy : TensorType)
      (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (hasBias : Bool) (convOutTy : TensorType),
      (g.nodes[idx]'hidx).op = .lut neAct → (g.nodes[idx]'hidx).inputs.toList = [inId] →
      (g.nodes[idx]'hidx).outputs.toList = [(actOutId, actOutTy)] →
      isBitExactConvAct neAct = true →
      neActToConvAct neAct = some convAct →
      (g.nodes[j]'hjSz).op = .conv kh kw sh sw pads groups hasBias .none →
      (g.nodes[j]'hjSz).outputs.toList = [(inId, convOutTy)] → convOutTy = actOutTy →
      isConvActQuantLegalCore g (g.nodes[j]'hjSz) convAct = true →
      g' = rewriteNodeInPlace g idx
        (.conv kh kw sh sw pads groups hasBias convAct) (g.nodes[j]'hjSz).inputs (some (g.nodes[j]'hjSz).name) → P) : P := by
  unfold ruleFuseConvActBitExact at happ
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
  have hidx' : idx < g.nodes.size := Array.length_toList ▸ hidx
  rw [Nat.zero_add, Array.getElem_toList] at hmatch; clear happ
  generalize hIOp : (g.nodes[idx]'hidx').op = opI at hmatch
  generalize hIIn : (g.nodes[idx]'hidx').inputs.toList = insI at hmatch
  generalize hIOut : (g.nodes[idx]'hidx').outputs.toList = outsI at hmatch
  cases opI with
  | lut neAct =>
    rcases insI with _ | ⟨inId, _ | _⟩ <;> try cases hmatch
    rcases outsI with _ | ⟨⟨actOutId, actOutTy⟩, _ | _⟩ <;> try cases hmatch
    dsimp only at hmatch
    obtain ⟨hBitAct, hmatch⟩ := option_ite_some_none hmatch
    cases hna : neActToConvAct neAct with
    | none => rw [hna] at hmatch; cases hmatch
    | some convAct =>
      rw [hna] at hmatch; dsimp only at hmatch; obtain ⟨_, hmatch⟩ := option_ite_some_none hmatch
      cases hfp : findSoleProducerBefore g.nodes.toList idx inId with
      | none => rw [hfp] at hmatch; cases hmatch
      | some convNd =>
        rw [hfp] at hmatch; dsimp only at hmatch
        obtain ⟨j, hjLt, hjLen, midTy, hgetJ, hJOut0⟩ := findSoleProducerBefore_some hfp
        have hjSz : j < g.nodes.size := Array.length_toList ▸ hjLen
        have hgetJ' : g.nodes[j]'hjSz = convNd := hgetJ
        rw [hJOut0] at hmatch; clear hfp hjLen hgetJ
        generalize hJOp : convNd.op = opJ at hmatch
        cases opJ with
        | conv kh kw sh sw pads groups hasBias act0 =>
          cases act0 with
          | none =>
            obtain ⟨hcond, heq⟩ := option_ite_some_none hmatch; simp only [Bool.and_eq_true] at hcond
            exact k idx hidx' j hjLt hjSz neAct convAct inId actOutId actOutTy
              kh kw sh sw pads groups hasBias midTy hIOp hIIn hIOut hBitAct hna
              (hgetJ'.symm ▸ hJOp) (hgetJ'.symm ▸ hJOut0) (tensorType_eq_of_beq hcond.1)
              (hgetJ'.symm ▸ hcond.2)
              (hgetJ'.symm ▸ (Option.some.inj heq).symm)
          | _ => cases hmatch
        | _ => cases hmatch
  | _ => cases hmatch

theorem ruleFuseConvActBitExact_preservesWF : ruleFuseConvActBitExact.PreservesWF := fun _ _ hwf happ =>
  ruleFuseConvActBitExact_apply_some happ fun _ hidx j hjLt hjSz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hg' =>
    hg'.symm ▸ rewriteNodeInPlace_preservesWF hwf hidx _ _ _ fun v hv =>
      allDefinedIdsBefore_mono (Nat.le_of_lt hjLt) (hwf.defBeforeUse j hjSz v hv)

theorem fuseConvActBitExactCore_fst (g : SSAGraph CoreOp) :
    (fuseConvActBitExactCore g).1 = dce (applyRewrites (g.nodes.size + 1) [ruleFuseConvActBitExact] g) := by
  unfold fuseConvActBitExactCore; dsimp only; rw [applyRewritesCounted_fst]

theorem wellFormed_fuseConvActBitExactCore (g : SSAGraph CoreOp) (hwf : WellFormed g) :
    WellFormed (fuseConvActBitExactCore g).1 := by
  rw [fuseConvActBitExactCore_fst]
  exact wellFormed_dce _ (applyRewrites_preservesWF (g.nodes.size + 1) [ruleFuseConvActBitExact]
    (fun _ h => List.mem_singleton.mp h ▸ ruleFuseConvActBitExact_preservesWF) g hwf)

theorem ruleFuseConvActBitExact_preserves_sup_sub {isConstVid : ValueId → Prop}
    {g0Nodes : List (IRNode CoreOp)} {g g' : SSAGraph CoreOp}
    (hSup : SupportedCoreNodes isConstVid g.nodes.toList)
    (hSub : ∀ nd ∈ g.nodes.toList, IsPurePeCoreOp nd.op → nd ∈ g0Nodes)
    (hResh4D : ReshapeInputsExact4D g)
    (happ : ruleFuseConvActBitExact.apply g = some g') :
    SupportedCoreNodes isConstVid g'.nodes.toList ∧
    (∀ nd ∈ g'.nodes.toList, IsPurePeCoreOp nd.op → nd ∈ g0Nodes) ∧
    ReshapeInputsExact4D g' ∧
    g'.inputs = g.inputs ∧ g'.outputs = g.outputs := by
  exact ruleFuseConvActBitExact_apply_some happ fun idx hidx j _ hjSz neAct convAct _ _ _
      kh kw sh sw pads groups hasBias _ hIOp _ _ _ hna _ _ _ _ hg' => by
    subst hg'
    have hActSup : IsSupportedConvAct convAct := by
      have hMemI : g.nodes[idx] ∈ g.nodes.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hidx)
      cases hSup _ hMemI with
      | lut neAct' hNeSup hLut =>
        rw [hLut] at hIOp; cases hIOp
        rcases hNeSup with rfl | ⟨lspec, desc, rfl, hEx, hDesc⟩
        · exact Or.inr (Or.inl (Option.some.inj (hna.symm.trans neActToConvAct_relu)))
        · have hConvEq : convAct = .lut lspec := Option.some.inj (hna.symm.trans (neActToConvAct_lut lspec))
          exact Or.inr (Or.inr ⟨lspec, desc, hConvEq, hEx, hDesc⟩)
      | elemBinary _ _ hEq _ | const _ hEq _ | conv _ _ _ _ _ _ _ _ _ hEq
      | reduceMeanHW hEq | pool _ _ _ _ _ _ _ hEq | reshape1C _ hEq | sliceC _ _ _ _ _ hEq | concatC hEq
      | matmul _ _ _ hEq _ =>
        rw [hEq] at hIOp; cases hIOp
    have hMemNode : ∀ nd ∈ (rewriteNodeInPlace g idx
        (.conv kh kw sh sw pads groups hasBias convAct) (g.nodes[j]'hjSz).inputs (some (g.nodes[j]'hjSz).name)).nodes.toList,
        (nd ∈ g.nodes.toList ∨ nd.op = .conv kh kw sh sw pads groups hasBias convAct) ∧
        ∃ orig ∈ g.nodes.toList, orig.outputs = nd.outputs := by
      intro nd hMem
      obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hMem)
      have hkG : k < g.nodes.size := by simpa [rewriteNodeInPlace] using hk
      have hGet : (rewriteNodeInPlace g idx (.conv kh kw sh sw pads groups hasBias convAct)
          (g.nodes[j]'hjSz).inputs (some (g.nodes[j]'hjSz).name)).nodes[k]'hk =
          if idx = k then
            { g.nodes[k]'hkG with
              name := (some (g.nodes[j]'hjSz).name).getD (g.nodes[k]'hkG).name
              op := .conv kh kw sh sw pads groups hasBias convAct
              inputs := (g.nodes[j]'hjSz).inputs }
          else g.nodes[k]'hkG := by
        simp [rewriteNodeInPlace, Array.getElem_modify]
      by_cases hEq : idx = k
      · refine ⟨Or.inr ?_, g.nodes[k]'hkG, Array.mem_toList_iff.mpr (Array.getElem_mem hkG), ?_⟩
        · rw [hGet, ite_eq_left hEq]
        · rw [hGet, ite_eq_left hEq]
      · refine ⟨Or.inl ?_, g.nodes[k]'hkG, Array.mem_toList_iff.mpr (Array.getElem_mem hkG), ?_⟩
        · rw [hGet, ite_eq_right hEq]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hkG)
        · rw [hGet, ite_eq_right hEq]
    refine ⟨fun nd hMem => ?_, fun nd hMem hPeOp => ?_, ?_, rfl, rfl⟩
    · rcases (hMemNode nd hMem).1 with hOld | hNew
      · exact hSup nd hOld
      · exact .conv kh kw sh sw pads groups hasBias convAct hActSup hNew
    · rcases (hMemNode nd hMem).1 with hOld | hNew
      · exact hSub nd hOld hPeOp
      · rcases hPeOp with ⟨_, _, hOp⟩ | hOp | ⟨_, hOp⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hOp, _⟩ <;> (rw [hNew] at hOp; cases hOp)
    · refine ⟨fun nd hMem c hOpR => ?_, fun nd hMem c0 c1 h w hOpS inId hIns => ?_⟩
      · have hNdOld : nd ∈ g.nodes.toList := by
          rcases (hMemNode nd hMem).1 with hOld | hNew
          · exact hOld
          · rw [hNew] at hOpR; cases hOpR
        obtain ⟨hO, hI⟩ := hResh4D.1 nd hNdOld c hOpR
        refine ⟨hO, fun inId hIns => ?_⟩
        obtain ⟨hInp, hNd⟩ := hI inId hIns
        refine ⟨hInp, fun pnd hPnd outTy hOut => ?_⟩
        obtain ⟨orig, hOrigMem, hOrigOut⟩ := (hMemNode pnd hPnd).2
        exact hNd orig hOrigMem outTy (by rw [hOrigOut]; exact hOut)
      · have hNdOld : nd ∈ g.nodes.toList := by
          rcases (hMemNode nd hMem).1 with hOld | hNew
          · exact hOld
          · rw [hNew] at hOpS; cases hOpS
        obtain ⟨hInp, hNd⟩ := hResh4D.2 nd hNdOld c0 c1 h w hOpS inId hIns
        refine ⟨hInp, fun pnd hPnd outTy hOut => ?_⟩
        obtain ⟨orig, hOrigMem, hOrigOut⟩ := (hMemNode pnd hPnd).2
        exact hNd orig hOrigMem outTy (by rw [hOrigOut]; exact hOut)

theorem applyRewrites_fuseConvActBitExact_preserves_sup_sub {isConstVid : ValueId → Prop}
    {g0Nodes : List (IRNode CoreOp)} (fuel : Nat) (g : SSAGraph CoreOp)
    (hSup : SupportedCoreNodes isConstVid g.nodes.toList)
    (hSub : ∀ nd ∈ g.nodes.toList, IsPurePeCoreOp nd.op → nd ∈ g0Nodes)
    (hResh4D : ReshapeInputsExact4D g) :
    let g' := applyRewrites fuel [ruleFuseConvActBitExact] g
    SupportedCoreNodes isConstVid g'.nodes.toList ∧
    (∀ nd ∈ g'.nodes.toList, IsPurePeCoreOp nd.op → nd ∈ g0Nodes) ∧
    ReshapeInputsExact4D g' ∧
    g'.inputs = g.inputs ∧ g'.outputs = g.outputs := by
  induction fuel generalizing g with
  | zero => exact ⟨hSup, hSub, hResh4D, rfl, rfl⟩
  | succ k ih =>
    unfold applyRewrites applyFirstRule
    cases hApp : ruleFuseConvActBitExact.apply g with
    | none => exact ⟨hSup, hSub, hResh4D, rfl, rfl⟩
    | some g1 =>
      obtain ⟨hSup1, hSub1, hR1, hIn1, hOut1⟩ := ruleFuseConvActBitExact_preserves_sup_sub hSup hSub hResh4D hApp
      obtain ⟨hSup2, hSub2, hR2, hIn2, hOut2⟩ := ih g1 hSup1 hSub1 hR1
      exact ⟨hSup2, hSub2, hR2, hIn2.trans hIn1, hOut2.trans hOut1⟩

theorem fuseConvActBitExactCore_preserves_sup_sub {isConstVid : ValueId → Prop}
    (g : SSAGraph CoreOp)
    (hSup : SupportedCoreNodes isConstVid g.nodes.toList)
    (hResh4D : ReshapeInputsExact4D g) :
    let g1 := (fuseConvActBitExactCore g).1
    SupportedCoreNodes isConstVid g1.nodes.toList ∧
    (∀ nd ∈ g1.nodes.toList, IsPurePeCoreOp nd.op → nd ∈ g.nodes.toList) ∧
    ReshapeInputsExact4D g1 ∧
    g1.inputs = g.inputs ∧ g1.outputs = g.outputs := by
  dsimp only
  rw [fuseConvActBitExactCore_fst g]
  obtain ⟨hSupR, hSubR, hReshR, hInR, hOutR⟩ :=
    applyRewrites_fuseConvActBitExact_preserves_sup_sub (g0Nodes := g.nodes.toList)
      (g.nodes.size + 1) g hSup (fun _ h _ => h) hResh4D
  have hDceSub : ∀ nd ∈ (dce (applyRewrites (g.nodes.size + 1) [ruleFuseConvActBitExact] g)).nodes.toList,
      nd ∈ (applyRewrites (g.nodes.size + 1) [ruleFuseConvActBitExact] g).nodes.toList := fun nd hMem =>
    dceNodes_sublist _ _ nd (by simpa [dce] using hMem)
  refine ⟨fun nd hMem => hSupR nd (hDceSub nd hMem),
    fun nd hMem hPeOp => hSubR nd (hDceSub nd hMem) hPeOp,
    reshapeInputsExact4D_of_sublist hReshR rfl hDceSub, hInR, hOutR⟩

theorem registerOnnxInputs_lowerSupInv
    (specs : List OnnxInputSpec) (nextVid : Nat) (mp : OnnxLowerMap)
    (accIn : List (ValueId × String × TensorType))
    (hPrev : LowerSupInv [] nextVid mp) :
    let res := registerOnnxInputs specs nextVid mp accIn
    LowerSupInv [] res.1 res.2.1 := by
  induction specs generalizing nextVid mp accIn with
  | nil => exact hPrev
  | cons spec rest ih =>
    unfold registerOnnxInputs
    apply ih (nextVid + 1) ((spec.name, nextVid, spec.shape, false) :: mp) _
    refine ⟨(fun _ hm => by cases hm), fun nm vid sh isC hLu => ?_,
      (fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩
    unfold lookupLowerMap at hLu
    by_cases hEq : (spec.name == nm) = true
    · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
      rcases hLu with ⟨rfl, rfl, rfl⟩
      exact ⟨Nat.lt_succ_self _, fun _ ⟨_, hm, _⟩ => by cases hm⟩
    · have hF : (spec.name == nm) = false := Bool.eq_false_iff.mpr hEq
      rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
      obtain ⟨hLt, hNC⟩ := hPrev.2.1 nm vid sh isC hLu
      exact ⟨Nat.lt_succ_of_lt hLt, hNC⟩

theorem registerOnnxInitializers_lowerSupInv
    (inits : List OnnxInitSpec) (nextVid : Nat) (mp : OnnxLowerMap)
    (acc : List (IRNode CoreOp))
    (hInv : LowerSupInv acc nextVid mp) :
    let res := registerOnnxInitializers inits nextVid mp acc
    LowerSupInv res.2.2 res.1 res.2.1 := by
  induction inits generalizing nextVid mp acc with
  | nil => exact hInv
  | cons spec rest ih =>
    unfold registerOnnxInitializers
    let coreNd : IRNode CoreOp := {
      name := spec.name
      op := .const (.fp16 spec.fp16Bytes)
      inputs := #[]
      outputs := #[(nextVid, { shape := spec.shape.toArray, dtype := .fp16 })]
    }
    have hConstMem : ∀ v, v < nextVid → isConstVidOfNodes (coreNd :: acc) v → isConstVidOfNodes acc v := by
      intro v hv ⟨cnd, hMem, hOp, oTy, hO⟩
      rcases List.mem_cons.mp hMem with rfl | hOld
      · have hVid : nextVid = v := (Prod.mk.inj (List.cons.inj (congrArg Array.toList hO)).1).1
        omega
      · exact ⟨cnd, hOld, hOp, oTy, hO⟩
    apply ih (nextVid + 1) ((spec.name, nextVid, spec.shape, true) :: mp) (coreNd :: acc)
    refine ⟨fun n hn => ?_, fun nm vid sh isC hLu => ?_,
      fun n hn bop x z hOpB hIns => ?_, fun n hn v oTy hO => ?_⟩
    · rcases List.mem_cons.mp hn with rfl | hOld
      · exact .const spec.fp16Bytes rfl fun oId oTy hO =>
          ⟨coreNd, List.mem_cons_self, ⟨spec.fp16Bytes, rfl⟩, oTy, hO⟩
      · exact supportedCoreNode_mono_const
          (fun _ ⟨cnd, hM, hOp', hO'⟩ => ⟨cnd, List.mem_cons_of_mem _ hM, hOp', hO'⟩)
          (fun bop x z hOpB hI =>
            let ⟨hxLt, hzLt⟩ := hInv.2.2.1 n hOld bop x z hOpB hI
            ⟨hConstMem x hxLt, hConstMem z hzLt⟩)
          (hInv.1 n hOld)
    · unfold lookupLowerMap at hLu
      by_cases hEq : (spec.name == nm) = true
      · rw [hEq] at hLu; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLu
        rcases hLu with ⟨rfl, rfl, rfl⟩
        exact ⟨Nat.lt_succ_self _, fun hF => by cases hF⟩
      · have hF : (spec.name == nm) = false := Bool.eq_false_iff.mpr hEq
        rw [hF] at hLu; simp only [Bool.false_eq_true, ↓reduceIte] at hLu
        obtain ⟨hLt, hNC⟩ := hInv.2.1 nm vid sh isC hLu
        exact ⟨Nat.lt_succ_of_lt hLt, fun hFalse hC => hNC hFalse (hConstMem vid hLt hC)⟩
    · rcases List.mem_cons.mp hn with rfl | hOld
      · cases hOpB
      · obtain ⟨hx, hz⟩ := hInv.2.2.1 n hOld bop x z hOpB hIns
        exact ⟨Nat.lt_succ_of_lt hx, Nat.lt_succ_of_lt hz⟩
    · rcases List.mem_cons.mp hn with rfl | hOld
      · have hVid : nextVid = v := (Prod.mk.inj (List.cons.inj (congrArg Array.toList hO)).1).1
        rw [← hVid]; exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hInv.2.2.2 n hOld v oTy hO)

end Vane.Proofs.E2E
