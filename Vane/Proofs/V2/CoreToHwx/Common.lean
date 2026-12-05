module

public import Vane.Proofs.V2.CoreToHwx.MatmulView
import Vane.Proofs.ViewSimplify

public section

/-!
# Shared CoreIR → `DagAneNode` Invariants & Helpers for `Vane.Proofs.V2.CoreToHwx`

Defines `coreFp16Sem_viewLaw`, `CoreEnvTyped`, `CoreConstEnvTyped`, `CoreConcatInputs`,
`CoreNodeSatisfied`, shape/indexing helpers, and value-ID monotonicity lemmas shared by
`Extract.lean`, `Validate.lean`, and `CoreToHwx.lean`.
-/

namespace Vane.Proofs.V2

open Vane.Float16
open Vane.Pe
open Vane.Lut
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidateCoreToAne
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs

-- ============================================================================
-- 1. CoreIR Semantic Laws for `coreFp16Sem`
-- ============================================================================

theorem coreFp16Sem_viewLaw : CoreViewLawful coreFp16Sem :=
  mkCoreSemantics_lawful coreFp16EvalCompute coreFp16EvalCompute_len

-- ============================================================================
-- 2. Small Decidability & Lookup Helpers
-- ============================================================================

theorem except_bind_ok_c2a {α β : Type} {x : Except String α} {f : α → Except String β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

theorem parseDims4D_props {sh : Array Nat} {d : TensorDims}
    (h : parseDims4D? sh = some d) :
    sh.toList = [1, d.c, d.h, d.w] ∧ 0 < d.c ∧ 0 < d.h ∧ 0 < d.w := by
  unfold parseDims4D? at h
  cases hlist : sh.toList with
  | nil => simp [hlist] at h
  | cons a l1 =>
    cases a with
    | zero => simp [hlist] at h
    | succ a' =>
      cases a' with
      | succ _ => simp [hlist] at h
      | zero =>
        cases l1 with
        | nil => simp [hlist] at h
        | cons c l2 =>
          cases l2 with
          | nil => simp [hlist] at h
          | cons hh l3 =>
            cases l3 with
            | nil => simp [hlist] at h
            | cons w l4 =>
              cases l4 with
              | cons _ _ => simp [hlist] at h
              | nil =>
                simp only [hlist] at h
                split at h
                · rename_i hc
                  cases h
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                  exact ⟨rfl, hc.1.1, hc.1.2, hc.2⟩
                · cases h

theorem parseDims4DList_of_pos {d : TensorDims} (hp : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w) :
    parseDims4DList? [1, d.c, d.h, d.w] = some d := by
  unfold parseDims4DList?
  have hc : (d.c > 0 && d.h > 0 && d.w > 0) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩
  simp [hc]

theorem tensorDims_eq_of_not_bne_c2a {a b : TensorDims} (h : ¬((a != b) = true)) : a = b := by
  apply tensorDims_eq_of_beq
  cases hb : (a == b)
  · exfalso; apply h; simp [bne, hb]
  · rfl

theorem bcastCompatible_props {dx dz outD : TensorDims}
    (hxp : 0 < dx.c ∧ 0 < dx.h ∧ 0 < dx.w)
    (hzp : 0 < dz.c ∧ 0 < dz.h ∧ 0 < dz.w)
    (hbc : bcastCompatible dx dz outD = true) :
    outD = bcastDims dx dz ∧ BcastValid dx outD ∧ BcastValid dz outD := by
  unfold bcastCompatible at hbc
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hbc
  rcases hbc with ⟨⟨⟨⟨⟨⟨⟨⟨hoc, hoh⟩, how⟩, hxc⟩, hxh⟩, hxw⟩, hzc⟩, hzh⟩, hzw⟩
  refine ⟨?_, ⟨hxp.1, hxp.2.1, hxp.2.2, hxc, hxh, hxw⟩, ⟨hzp.1, hzp.2.1, hzp.2.2, hzc, hzh, hzw⟩⟩
  cases outD; simp [bcastDims] at hoc hoh how ⊢; exact ⟨hoc, hoh, how⟩

theorem lookupShape_pos {env : List (ValueId × TensorDims)}
    (hall : ∀ p ∈ env, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w)
    {v : ValueId} {d : TensorDims} (hl : lookupShape env v = some d) :
    0 < d.c ∧ 0 < d.h ∧ 0 < d.w := by
  induction env with
  | nil => cases hl
  | cons p rest ih =>
    unfold lookupShape at hl
    split at hl
    · cases hl; exact hall p (List.mem_cons_self ..)
    · exact ih (fun q hq => hall q (List.mem_cons_of_mem _ hq)) hl

theorem list_eq_of_beq {α : Type} [DecidableEq α] {a b : List α} (h : (a == b) = true) :
    a = b := by
  exact beq_iff_eq.mp h

theorem extractDagInputs_props_c2a :
    ∀ {raw : List (ValueId × String × TensorType)} {inps : List DagAneInput},
      extractDagInputs raw = some inps →
      inps.length = raw.length ∧
      (inps.map (·.id)).Nodup ∧
      (∀ inp ∈ inps, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w) ∧
      ∀ {env : Env UInt16}, inputShapesMatch env raw = true →
        ∀ v d, lookupShape (dagInputShapeEnv inps) v = some d →
          ∃ t, env v = some t ∧ t.shape = [1, d.c, d.h, d.w]
  | [], _, h => by
    cases h
    refine ⟨rfl, List.nodup_nil, (by intro _ hm; cases hm), ?_⟩
    intro _ _ _ _ hl; cases hl
  | (id, nm, ty) :: rest, inps, h => by
    unfold extractDagInputs at h
    split at h
    · cases h
    · cases hd : parseDims4D? ty.shape with
      | none => simp [hd] at h
      | some d =>
        cases hr : extractDagInputs rest with
        | none => simp [hd, hr] at h
        | some inps' =>
          simp only [hd, hr] at h
          split at h
          · cases h
          · rename_i hnot
            cases h
            have ⟨hlen, hnd, hpos, htyped⟩ := extractDagInputs_props_c2a hr
            have ⟨hshD, hposD⟩ := parseDims4D_props hd
            have hnotMem : id ∉ inps'.map (·.id) := by
              intro hmem
              rw [List.mem_map] at hmem
              rcases hmem with ⟨inp, hinp, hid⟩
              apply hnot
              rw [List.any_eq_true]
              exact ⟨inp, hinp, beq_iff_eq.mpr hid⟩
            refine ⟨by simp [hlen], List.nodup_cons.mpr ⟨hnotMem, hnd⟩, ?_, ?_⟩
            · intro inp hmem
              rcases List.mem_cons.mp hmem with rfl | hmem'
              · exact hposD
              · exact hpos inp hmem'
            · intro env hm v dv hl
              unfold inputShapesMatch at hm
              cases hev : env id with
              | none => simp [hev] at hm
              | some t0 =>
                simp only [hev, Bool.and_eq_true] at hm
                unfold dagInputShapeEnv lookupShape at hl
                by_cases heq : id == v
                · simp only [heq, ↓reduceIte, Option.some.injEq] at hl
                  have hv : id = v := beq_iff_eq.mp heq
                  subst hv; subst hl
                  refine ⟨t0, hev, ?_⟩
                  rw [list_eq_of_beq hm.1, hshD]
                · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hl
                  exact htyped hm.2 v dv hl

theorem dagInputShapeEnv_pos_c2a {inps : List DagAneInput}
    (h : ∀ inp ∈ inps, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w) :
    ∀ p ∈ dagInputShapeEnv inps, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w := by
  induction inps with
  | nil => intro _ hm; cases hm
  | cons inp rest ih =>
    intro p hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact h inp (List.mem_cons_self ..)
    · exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) p hm'

-- ============================================================================
-- 3. CoreIR Evaluation Invariant vs `CoreDagDesc`
-- ============================================================================

@[expose] def CoreEnvTyped (sEnv : List (ValueId × TensorDims)) (cEnv : Env UInt16) : Prop :=
  ∀ v d, lookupShape sEnv v = some d → ∃ t, cEnv v = some t ∧ t.shape = [1, d.c, d.h, d.w]

@[expose] def CoreConstEnvTyped (constEnv : CoreConstEnv) (cEnv : Env UInt16) : Prop :=
  ∀ v sh ws, lookupCoreConst constEnv v = some (sh, ws) →
    ws.size = shapeProd sh ∧
    ∃ t, cEnv v = some t ∧ t.shape = sh ∧
      ∀ (idx : Fin (shapeProd t.shape)), t.data idx = ws.getD idx.val 0x0000

@[expose] def CoreConcatInputs (cEnv : Env UInt16) :
    List ValueId → List TensorDims → List ((d : TensorDims) × Tensor UInt16 d) → Prop
  | [], [], [] => True
  | v :: vs, d :: ds, ⟨d', t⟩ :: ts =>
    d' = d ∧
    (∃ (tVal : TensorVal UInt16) (hsh : tVal.shape = [1, d'.c, d'.h, d'.w]),
      cEnv v = some tVal ∧ ∀ ch r col, t ch r col = tensorValToTensor d' tVal hsh ch r col) ∧
    CoreConcatInputs cEnv vs ds ts
  | _, _, _ => False

@[expose] def CoreNodeSatisfied (cEnvFinal : Env UInt16) : DagAneNode → Prop
  | .unary cIn cOut dims dagOp =>
    ∃ (txVal tyVal : TensorVal UInt16)
      (hx : txVal.shape = [1, dims.c, dims.h, dims.w])
      (hy : tyVal.shape = [1, dims.c, dims.h, dims.w]),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin dims.c) (r : Fin dims.h) (col : Fin dims.w),
        tensorValToTensor dims tyVal hy ch r col =
          evalDagUnaryOp dagOp (tensorValToTensor dims txVal hx ch r col)
  | .binary cX cZ cOut xDims zDims outDims peBin rev =>
    rev = false ∧
    ∃ (txVal tzVal tyVal : TensorVal UInt16)
      (hx : txVal.shape = [1, xDims.c, xDims.h, xDims.w])
      (hz : tzVal.shape = [1, zDims.c, zDims.h, zDims.w])
      (hy : tyVal.shape = [1, outDims.c, outDims.h, outDims.w])
      (hbx : BcastValid xDims outDims)
      (hbz : BcastValid zDims outDims),
      cEnvFinal cX = some txVal ∧
      cEnvFinal cZ = some tzVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        tensorValToTensor outDims tyVal hy ch r col =
          peF16Binary (peBinOpToMachine peBin)
            ((tensorValToTensor xDims txVal hx).bget hbx ch r col)
            ((tensorValToTensor zDims tzVal hz).bget hbz ch r col)
  | .neConv cIn cOut inDims outDims kh kw sy sx pt pl isDw weights bias? act =>
    ∃ (effBias? : Option (Array UInt16)),
      effectiveConvBias? outDims.c bias? act = some effBias? ∧
      ∃ (txVal tyVal : TensorVal UInt16)
        (hx : txVal.shape = [1, inDims.c, inDims.h, inDims.w])
        (hy : tyVal.shape = [1, outDims.c, outDims.h, outDims.w]),
        cEnvFinal cIn = some txVal ∧
        cEnvFinal cOut = some tyVal ∧
        ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
          let cinW := if isDw then 1 else inDims.c
          let taps := kh * kw
          let tx := tensorValToTensor inDims txVal hx
          let readIn (c y x : Nat) : UInt16 :=
            if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
              tx ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
            else 0x0000
          let weightAt (oc ci tp : Nat) : UInt16 :=
            weights.getD ((oc * cinW + ci) * taps + tp) 0x0000
          let biasAt (oc : Nat) : UInt16 :=
            match effBias? with
            | none => 0x0000
            | some b => b.getD oc 0x0000
          tensorValToTensor outDims tyVal hy ch r col =
            act.eval (evalNeConvPixel inDims.h inDims.w cinW kh kw sy sx pt pl isDw
              readIn weightAt biasAt ch.val r.val col.val)
  | .pePool cIn cOut inDims outDims kh kw sy sx pt pl kind =>
    ∃ (txVal tyVal : TensorVal UInt16)
      (hx : txVal.shape = [1, inDims.c, inDims.h, inDims.w])
      (hy : tyVal.shape = [1, outDims.c, outDims.h, outDims.w]),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        let tx := tensorValToTensor inDims txVal hx
        let readIn (c y x : Nat) : UInt16 :=
          if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
            tx ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
          else 0x0000
        tensorValToTensor outDims tyVal hy ch r col =
          evalPePoolPixel inDims.h inDims.w kh kw sy sx pt pl kind readIn ch.val r.val col.val
  | .nePool cIn cOut inDims outDims kh kw sy sx pt pl kind =>
    ∃ (txVal tyVal : TensorVal UInt16)
      (hx : txVal.shape = [1, inDims.c, inDims.h, inDims.w])
      (hy : tyVal.shape = [1, outDims.c, outDims.h, outDims.w]),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        let tx := tensorValToTensor inDims txVal hx
        let readIn (c y x : Nat) : UInt16 :=
          if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
            tx ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
          else 0x0000
        tensorValToTensor outDims tyVal hy ch r col =
          evalNePoolPixel inDims.h inDims.w kh kw sy sx pt pl kind readIn ch.val r.val col.val
  | .cSlice cIn cOut inDims outDims cStart =>
    ∃ (hH : outDims.h = inDims.h) (hW : outDims.w = inDims.w) (hCB : cStart + outDims.c ≤ inDims.c)
      (txVal tyVal : TensorVal UInt16)
      (hx : txVal.shape = [1, inDims.c, inDims.h, inDims.w])
      (hy : tyVal.shape = [1, outDims.c, outDims.h, outDims.w]),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        tensorValToTensor outDims tyVal hy ch r col =
          tensorValToTensor inDims txVal hx ⟨cStart + ch.val, by omega⟩
            ⟨r.val, by omega⟩ ⟨col.val, by omega⟩
  | .cConcat cInIds cOut cInDims outDims =>
    ∃ (tyVal : TensorVal UInt16)
      (hy : tyVal.shape = [1, outDims.c, outDims.h, outDims.w])
      (ts : List ((d : TensorDims) × Tensor UInt16 d)),
      cEnvFinal cOut = some tyVal ∧
      CoreConcatInputs cEnvFinal cInIds cInDims ts ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        tensorValToTensor outDims tyVal hy ch r col =
          evalConcatPixel outDims.h outDims.w ts ch.val r col
  | .peReduce cIn cOut inDims outDims rc rh kind =>
    ∃ (txVal tyVal : TensorVal UInt16)
      (hx : txVal.shape = [1, inDims.c, inDims.h, inDims.w])
      (hy : tyVal.shape = [1, outDims.c, outDims.h, outDims.w]),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        tensorValToTensor outDims tyVal hy ch r col =
          peReduceEvalTensor inDims outDims rc rh kind (tensorValToTensor inDims txVal hx) ch r col
  | .neChannelReduce cIn cOut inDims outDims kind =>
    ∃ (txVal tyVal : TensorVal UInt16)
      (hx : txVal.shape = [1, inDims.c, inDims.h, inDims.w])
      (hy : tyVal.shape = [1, outDims.c, outDims.h, outDims.w]),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        let tx := tensorValToTensor inDims txVal hx
        let readIn (c y x : Nat) : UInt16 :=
          if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
            tx ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
          else 0x0000
        tensorValToTensor outDims tyVal hy ch r col =
          evalNeChannelReducePixel inDims.c kind readIn r.val col.val
  | .reshape cIn cOut inDims outDims applyNorm =>
    ReshapeSatisfied cEnvFinal cIn cOut inDims outDims applyNorm
  | .transpose cIn cOut inDims outDims perm =>
    TransposeSatisfied cEnvFinal cIn cOut inDims outDims perm
  | .matmulTr cIn cOut heads rows cols =>
    MatmulTrSatisfied cEnvFinal cIn cOut heads rows cols
  | .neMatmul cA cB cOut heads m k n m0 totalM scaleBits =>
    NeMatmulSatisfied cEnvFinal cA cB cOut heads m k n m0 totalM scaleBits
  | .matmulJoin cIns cOut heads totalM n sliceMs =>
    MatmulJoinSatisfied cEnvFinal cIns cOut heads totalM n sliceMs
  | .constAnchor cIn cOut inDims =>
    ∃ (hc : 0 < inDims.c) (hh : 0 < inDims.h) (hw : 0 < inDims.w)
      (txVal tyVal : TensorVal UInt16)
      (hx : txVal.shape = [1, inDims.c, inDims.h, inDims.w])
      (hy : tyVal.shape = [1, 1, 1, 1]),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin 1) (r : Fin 1) (col : Fin 1),
        tensorValToTensor { c := 1, h := 1, w := 1 } tyVal hy ch r col =
          neNorm (tensorValToTensor inDims txVal hx ⟨0, hc⟩ ⟨0, hh⟩ ⟨0, hw⟩)
  | .slice4D cIn cOut inDims outDims c0 h0 w0 cStep hStep =>
    ∃ (hCB : c0 + (outDims.c - 1) * cStep < inDims.c)
      (hHB : h0 + (outDims.h - 1) * hStep < inDims.h)
      (hWB : w0 + outDims.w ≤ inDims.w)
      (txVal tyVal : TensorVal UInt16)
      (hx : txVal.shape = [1, inDims.c, inDims.h, inDims.w])
      (hy : tyVal.shape = [1, outDims.c, outDims.h, outDims.w]),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        have hch : c0 + ch.val * cStep < inDims.c := by
          have hle : ch.val * cStep ≤ (outDims.c - 1) * cStep := Nat.mul_le_mul_right cStep (by omega)
          omega
        have hr : h0 + r.val * hStep < inDims.h := by
          have hle : r.val * hStep ≤ (outDims.h - 1) * hStep := Nat.mul_le_mul_right hStep (by omega)
          omega
        tensorValToTensor outDims tyVal hy ch r col =
          tensorValToTensor inDims txVal hx ⟨c0 + ch.val * cStep, hch⟩
            ⟨h0 + r.val * hStep, hr⟩ ⟨w0 + col.val, by omega⟩
  | .hwConcat cInIds cOut cInDims outDims axis =>
    ∃ (tyVal : TensorVal UInt16)
      (hy : tyVal.shape = [1, outDims.c, outDims.h, outDims.w])
      (ts : List ((d : TensorDims) × Tensor UInt16 d)),
      cEnvFinal cOut = some tyVal ∧
      CoreConcatInputs cEnvFinal cInIds cInDims ts ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        tensorValToTensor outDims tyVal hy ch r col =
          evalHwConcatPixel axis outDims ts ch r col (if axis == 2 then r.val else col.val)

theorem flatIndex_4d (d : TensorDims) (ch r col : Nat) :
    flatIndex [1, d.c, d.h, d.w] [0, ch, r, col] = flatIdx4D d ch r col := by
  simp only [flatIndex, shapeProd, flatIdx4D, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  rw [Nat.add_assoc]

theorem unflatten_flatIdx4D (d : TensorDims) (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    unflatten [1, d.c, d.h, d.w] (flatIdx4D d ch.val r.val col.val) = [0, ch.val, r.val, col.val] := by
  have hwPos : 0 < d.w := Nat.lt_of_le_of_lt (Nat.zero_le _) col.isLt
  have hhwPos : 0 < d.h * d.w := Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt) hwPos
  have hidxLt : flatIdx4D d ch.val r.val col.val < d.c * (d.h * d.w) := by
    have := flatIdx4D_lt d ch r col
    simpa [shapeProd, Nat.one_mul, Nat.mul_one] using this
  have hremLt : r.val * d.w + col.val < d.h * d.w := by
    have h1 : r.val * d.w + col.val < (r.val + 1) * d.w := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right d.w r.isLt)
  have hflatEq : flatIdx4D d ch.val r.val col.val = (r.val * d.w + col.val) + ch.val * (d.h * d.w) := by
    unfold flatIdx4D; rw [Nat.add_assoc, Nat.add_comm]
  have hdiv0 : flatIdx4D d ch.val r.val col.val / (d.c * (d.h * d.w)) = 0 := Nat.div_eq_of_lt hidxLt
  have hmod0 : flatIdx4D d ch.val r.val col.val % (d.c * (d.h * d.w)) = flatIdx4D d ch.val r.val col.val :=
    Nat.mod_eq_of_lt hidxLt
  have hdiv1 : flatIdx4D d ch.val r.val col.val / (d.h * d.w) = ch.val := by
    rw [hflatEq, Nat.add_mul_div_right _ _ hhwPos, Nat.div_eq_of_lt hremLt, Nat.zero_add]
  have hmod1 : flatIdx4D d ch.val r.val col.val % (d.h * d.w) = r.val * d.w + col.val := by
    rw [hflatEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hremLt]
  have hdiv2 : (r.val * d.w + col.val) / d.w = r.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hwPos, Nat.div_eq_of_lt col.isLt, Nat.zero_add]
  have hmod2 : (r.val * d.w + col.val) % d.w = col.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt col.isLt]
  simp only [unflatten, shapeProd, Nat.mul_one, hdiv0, hmod0, hdiv1, hmod1, hdiv2, hmod2,
    Nat.div_one]

theorem lookupShapeList_props {sEnv : List (ValueId × TensorDims)} {cEnv : Env UInt16}
    (htyped : CoreEnvTyped sEnv cEnv) :
    ∀ {vs : List ValueId} {ds : List TensorDims},
      lookupShapeList sEnv vs = some ds →
      (∀ v ∈ vs, (lookupShape sEnv v).isSome = true) ∧
      ∃ (vals : List (TensorVal UInt16)) (ts : List ((d : TensorDims) × Tensor UInt16 d)),
        lookupAll cEnv vs = some vals ∧
        CoreConcatInputs cEnv vs ds ts ∧
        (vals.length = ds.length ∧
         ∀ (i : Nat) (hi1 : i < vals.length) (hi2 : i < ds.length),
           vals[i].shape = [1, ds[i].c, ds[i].h, ds[i].w]) ∧
        ∀ (hOut wOut ch : Nat) (r : Fin hOut) (col : Fin wOut),
          (∀ d ∈ ds, d.h = hOut ∧ d.w = wOut) →
          ch < cConcatSumC ds →
          ∃ (srcT : TensorVal UInt16) (localAx : Nat) (hlt : flatIndex srcT.shape [0, localAx, r.val, col.val] < shapeProd srcT.shape),
            concatLookup 1 vals ch = some (srcT, localAx) ∧
            srcT.data ⟨flatIndex srcT.shape [0, localAx, r.val, col.val], hlt⟩ =
              evalConcatPixel hOut wOut ts ch r col
  | [], ds, hl => by
    cases hl
    refine ⟨(fun _ hm => by cases hm), [], [], rfl, trivial, ⟨rfl, fun _ h1 _ => by cases h1⟩, ?_⟩
    intro _ _ _ _ _ _ hch; simp [cConcatSumC] at hch
  | v :: vs, ds, hl => by
    unfold lookupShapeList at hl
    cases hv : lookupShape sEnv v with
    | none => simp [hv] at hl
    | some d0 =>
      cases hrest : lookupShapeList sEnv vs with
      | none => simp [hv, hrest] at hl
      | some dsRest =>
        simp only [hv, hrest, Option.some.injEq] at hl
        subst hl
        obtain ⟨tVal0, htEnv0, htSh0⟩ := htyped v d0 hv
        obtain ⟨hMemRest, valsRest, tsRest, hLuRest, hCciRest, ⟨hLenRest, hShRest⟩, hCatRest⟩ :=
          lookupShapeList_props htyped hrest
        refine ⟨?_, tVal0 :: valsRest, ⟨d0, tensorValToTensor d0 tVal0 htSh0⟩ :: tsRest,
          by simp [lookupAll, htEnv0, hLuRest],
          ⟨rfl, ⟨tVal0, htSh0, htEnv0, fun _ _ _ => rfl⟩, hCciRest⟩,
          ⟨by simp [hLenRest], fun i hi1 hi2 => by
            cases i with
            | zero => exact htSh0
            | succ k => exact hShRest k (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)⟩,
          ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · simp [hv]
          · exact hMemRest x hx'
        · intro hOut wOut ch r col hAllHW hch
          have ⟨hh0, hw0⟩ := hAllHW d0 (List.mem_cons_self ..)
          unfold concatLookup
          simp only [htSh0, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
          by_cases hlt0 : ch < d0.c
          · simp only [hlt0, ↓reduceIte]
            have hFlatEq : flatIndex [1, d0.c, d0.h, d0.w] [0, ch, r.val, col.val] =
                flatIdx4D d0 ch r.val col.val := flatIndex_4d d0 ch r.val col.val
            have hFlt : flatIndex tVal0.shape [0, ch, r.val, col.val] < shapeProd tVal0.shape := by
              rw [htSh0, hFlatEq]
              exact flatIdx4D_lt d0 ⟨ch, hlt0⟩ ⟨r.val, hh0.symm ▸ r.isLt⟩ ⟨col.val, hw0.symm ▸ col.isLt⟩
            refine ⟨tVal0, ch, hFlt, rfl, ?_⟩
            unfold evalConcatPixel
            have hc : ch < d0.c ∧ d0.h = hOut ∧ d0.w = wOut := ⟨hlt0, hh0, hw0⟩
            rw [dite_eq_left_of_eq_true (eq_true hc)]
            dsimp only [tensorValToTensor]
            congr 1; apply Fin.ext; dsimp only; rw [htSh0, hFlatEq]
          · simp only [hlt0, ↓reduceIte]
            have hch' : ch - d0.c < cConcatSumC dsRest := by simp [cConcatSumC] at hch; omega
            obtain ⟨srcT, localAx, hlt, hCL, hEq⟩ :=
              hCatRest hOut wOut (ch - d0.c) r col (fun d hd => hAllHW d (List.mem_cons_of_mem _ hd)) hch'
            refine ⟨srcT, localAx, hlt, hCL, ?_⟩
            rw [hEq]
            have hc : ¬(ch < d0.c ∧ d0.h = hOut ∧ d0.w = wOut) := fun h => hlt0 h.1
            change _ = if h : ch < d0.c ∧ d0.h = hOut ∧ d0.w = wOut then
              tensorValToTensor d0 tVal0 htSh0 ⟨ch, h.1⟩ ⟨r.val, h.2.1.symm ▸ r.isLt⟩ ⟨col.val, h.2.2.symm ▸ col.isLt⟩
              else evalConcatPixel hOut wOut tsRest (ch - d0.c) r col
            rw [dite_eq_right_of_eq_false (eq_false hc)]

theorem lookupShapeList_props_hw {sEnv : List (ValueId × TensorDims)} {cEnv : Env UInt16}
    (htyped : CoreEnvTyped sEnv cEnv) :
    ∀ {vs : List ValueId} {ds : List TensorDims},
      lookupShapeList sEnv vs = some ds →
      (∀ v ∈ vs, (lookupShape sEnv v).isSome = true) ∧
      ∃ (vals : List (TensorVal UInt16)) (ts : List ((d : TensorDims) × Tensor UInt16 d)),
        lookupAll cEnv vs = some vals ∧
        CoreConcatInputs cEnv vs ds ts ∧
        (vals.length = ds.length ∧
         ∀ (i : Nat) (hi1 : i < vals.length) (hi2 : i < ds.length),
           vals[i].shape = [1, ds[i].c, ds[i].h, ds[i].w]) ∧
        ∀ (axis : Nat) (outDims : TensorDims) (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w)
          (coord : Nat),
          (axis = 2 ∨ axis = 3) →
          (∀ d ∈ ds, d.c = outDims.c ∧ (axis = 2 → d.w = outDims.w) ∧ (axis = 3 → d.h = outDims.h)) →
          coord < hwConcatSumAxis axis ds →
          ∃ (srcT : TensorVal UInt16) (localAx : Nat)
            (hlt : flatIndex srcT.shape (if axis == 2 then [0, ch.val, localAx, col.val] else [0, ch.val, r.val, localAx]) < shapeProd srcT.shape),
            concatLookup axis vals coord = some (srcT, localAx) ∧
            srcT.data ⟨flatIndex srcT.shape (if axis == 2 then [0, ch.val, localAx, col.val] else [0, ch.val, r.val, localAx]), hlt⟩ =
              evalHwConcatPixel axis outDims ts ch r col coord
  | [], ds, hl => by
    cases hl
    refine ⟨(fun _ hm => by cases hm), [], [], rfl, trivial, ⟨rfl, fun _ h1 _ => by cases h1⟩, ?_⟩
    intro _ _ _ _ _ _ _ _ hcoord; simp [hwConcatSumAxis] at hcoord
  | v :: vs, ds, hl => by
    unfold lookupShapeList at hl
    cases hv : lookupShape sEnv v with
    | none => simp [hv] at hl
    | some d0 =>
      cases hrest : lookupShapeList sEnv vs with
      | none => simp [hv, hrest] at hl
      | some dsRest =>
        simp only [hv, hrest, Option.some.injEq] at hl
        subst hl
        obtain ⟨tVal0, htEnv0, htSh0⟩ := htyped v d0 hv
        obtain ⟨hMemRest, valsRest, tsRest, hLuRest, hCciRest, ⟨hLenRest, hShRest⟩, hCatRest⟩ :=
          lookupShapeList_props_hw htyped hrest
        refine ⟨?_, tVal0 :: valsRest, ⟨d0, tensorValToTensor d0 tVal0 htSh0⟩ :: tsRest,
          by simp [lookupAll, htEnv0, hLuRest],
          ⟨rfl, ⟨tVal0, htSh0, htEnv0, fun _ _ _ => rfl⟩, hCciRest⟩,
          ⟨by simp [hLenRest], fun i hi1 hi2 => by
            cases i with
            | zero => exact htSh0
            | succ k => exact hShRest k (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)⟩,
          ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · simp [hv]
          · exact hMemRest x hx'
        · intro axis outDims ch r col coord hAxis hAllD hcoord
          have ⟨hc0, hw2, hh3⟩ := hAllD d0 (List.mem_cons_self ..)
          rcases hAxis with rfl | rfl
          · have hw0 := hw2 rfl
            unfold concatLookup
            simp only [htSh0, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
              beq_self_eq_true, ↓reduceIte]
            by_cases hlt0 : coord < d0.h
            · simp only [hlt0, ↓reduceIte]
              have hFlatEq : flatIndex [1, d0.c, d0.h, d0.w] [0, ch.val, coord, col.val] =
                  flatIdx4D d0 ch.val coord col.val := flatIndex_4d d0 ch.val coord col.val
              have hFlt : flatIndex tVal0.shape [0, ch.val, coord, col.val] < shapeProd tVal0.shape := by
                rw [htSh0, hFlatEq]
                exact flatIdx4D_lt d0 ⟨ch.val, hc0.symm ▸ ch.isLt⟩ ⟨coord, hlt0⟩ ⟨col.val, hw0.symm ▸ col.isLt⟩
              refine ⟨tVal0, coord, hFlt, rfl, ?_⟩
              unfold evalHwConcatPixel
              have hc : coord < d0.h ∧ d0.c = outDims.c ∧ d0.w = outDims.w := ⟨hlt0, hc0, hw0⟩
              simp only [hc, and_self, ↓reduceDIte]
              dsimp only [tensorValToTensor]
              congr 1; apply Fin.ext; dsimp only; rw [htSh0, hFlatEq]
            · simp only [hlt0, ↓reduceIte]
              have hcoord' : coord - d0.h < hwConcatSumAxis 2 dsRest := by
                simp [hwConcatSumAxis] at hcoord; omega
              obtain ⟨srcT, localAx, hlt, hCL, hEq⟩ :=
                hCatRest 2 outDims ch r col (coord - d0.h) (Or.inl rfl)
                  (fun d hd => hAllD d (List.mem_cons_of_mem _ hd)) hcoord'
              simp only [beq_self_eq_true, ↓reduceIte] at hlt hEq
              refine ⟨srcT, localAx, hlt, hCL, ?_⟩
              rw [hEq]
              conv => rhs; unfold evalHwConcatPixel
              simp only [hlt0, false_and, ↓reduceDIte, ↓reduceIte]
          · have hh0 := hh3 rfl
            unfold concatLookup
            simp only [htSh0, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
              show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte]
            by_cases hlt0 : coord < d0.w
            · simp only [hlt0, ↓reduceIte]
              have hFlatEq : flatIndex [1, d0.c, d0.h, d0.w] [0, ch.val, r.val, coord] =
                  flatIdx4D d0 ch.val r.val coord := flatIndex_4d d0 ch.val r.val coord
              have hFlt : flatIndex tVal0.shape [0, ch.val, r.val, coord] < shapeProd tVal0.shape := by
                rw [htSh0, hFlatEq]
                exact flatIdx4D_lt d0 ⟨ch.val, hc0.symm ▸ ch.isLt⟩ ⟨r.val, hh0.symm ▸ r.isLt⟩ ⟨coord, hlt0⟩
              refine ⟨tVal0, coord, hFlt, rfl, ?_⟩
              unfold evalHwConcatPixel
              have hc : coord < d0.w ∧ d0.c = outDims.c ∧ d0.h = outDims.h := ⟨hlt0, hc0, hh0⟩
              simp only [hc, and_self, ↓reduceDIte]
              dsimp only [tensorValToTensor]
              congr 1; apply Fin.ext; dsimp only; rw [htSh0, hFlatEq]
            · simp only [hlt0, ↓reduceIte]
              have hcoord' : coord - d0.w < hwConcatSumAxis 3 dsRest := by
                simp [hwConcatSumAxis] at hcoord; omega
              obtain ⟨srcT, localAx, hlt, hCL, hEq⟩ :=
                hCatRest 3 outDims ch r col (coord - d0.w) (Or.inr rfl)
                  (fun d hd => hAllD d (List.mem_cons_of_mem _ hd)) hcoord'
              simp only [show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hlt hEq
              refine ⟨srcT, localAx, hlt, hCL, ?_⟩
              rw [hEq]
              conv => rhs; unfold evalHwConcatPixel
              simp only [show ((3 : Nat) = 2) = False by decide, hlt0, false_and, ↓reduceDIte, ↓reduceIte]

theorem coreConcatInputs_of_agree {cEnv1 cEnv2 : Env UInt16} :
    ∀ {vs : List ValueId} {ds : List TensorDims} {ts : List ((d : TensorDims) × Tensor UInt16 d)},
      CoreConcatInputs cEnv1 vs ds ts →
      (∀ v ∈ vs, cEnv2 v = cEnv1 v) →
      CoreConcatInputs cEnv2 vs ds ts
  | [], [], [], _, _ => trivial
  | v :: _, _ :: _, ⟨_, _⟩ :: _, ⟨hd, ⟨tVal, hsh, h1, hEq⟩, hRest⟩, hAgree =>
    ⟨hd, ⟨tVal, hsh, (hAgree v (List.mem_cons_self ..)).trans h1, hEq⟩,
      coreConcatInputs_of_agree hRest (fun x hx => hAgree x (List.mem_cons_of_mem _ hx))⟩
  | [], _ :: _, _, h, _ | [], [], _ :: _, h, _ | _ :: _, [], _, h, _ | _ :: _, _ :: _, [], h, _ => False.elim h

private theorem shapeProd_4d_eq (a b c d : Nat) :
    shapeProd [a, b, c, d] = a * (b * (c * d)) := by
  simp [shapeProd, Nat.mul_one]

theorem shapeProd_1d_eq (a : Nat) : shapeProd [a] = a := by
  simp [shapeProd, Nat.mul_one]

theorem conv_weight_idx_lt {cout cinW kh kw oc ci tp : Nat}
    (hoc : oc < cout) (hci : ci < cinW) (htp : tp < kh * kw) :
    (oc * cinW + ci) * (kh * kw) + tp < shapeProd [cout, cinW, kh, kw] := by
  rw [shapeProd_4d_eq]
  have h1 : (oc * cinW + ci) * (kh * kw) + tp < (oc * cinW + ci + 1) * (kh * kw) := by
    rw [Nat.add_mul (oc * cinW + ci) 1 (kh * kw), Nat.one_mul]; omega
  have h2 : oc * cinW + ci + 1 ≤ (oc + 1) * cinW := by
    rw [Nat.add_mul oc 1 cinW, Nat.one_mul]; omega
  have h3 : (oc + 1) * cinW ≤ cout * cinW := Nat.mul_le_mul_right cinW hoc
  have h4 : (oc * cinW + ci + 1) * (kh * kw) ≤ (cout * cinW) * (kh * kw) :=
    Nat.mul_le_mul_right (kh * kw) (Nat.le_trans h2 h3)
  rw [Nat.mul_assoc] at h4
  omega

theorem constPayloadToF16Words?_size {p : ConstPayload} {dt : DType} {nElems : Nat}
    {ws : Array UInt16} (h : constPayloadToF16Words? p dt nElems = some ws) :
    ws.size = nElems := by
  unfold constPayloadToF16Words? at h
  cases p with
  | fp16 bytes =>
    cases dt with
    | fp16 =>
      dsimp only at h
      split at h
      · rename_i hsz
        simp only [Option.some.injEq] at h; subst h
        have hsz' : bytes.size = 2 * nElems := beq_iff_eq.mp hsz
        simp only [f16BytesToWords, Array.size_ofFn, hsz']; omega
      · cases h
    | _ => simp at h
  | f32 vals =>
    cases dt with
    | f32 =>
      dsimp only at h
      split at h
      · cases h
      · split at h
        · split at h
          · rename_i bytes _ hsz
            simp only [Option.some.injEq] at h; subst h
            have hsz' : bytes.size = 2 * nElems := beq_iff_eq.mp hsz
            simp only [f16BytesToWords, Array.size_ofFn, hsz']; omega
          · cases h
        · cases h
    | _ => simp at h
  | _ => cases dt <;> simp at h

theorem tensorValToTensor_tensorToTensorVal (d : TensorDims) (t : Tensor UInt16 d) :
    tensorValToTensor d (tensorToTensorVal d t) rfl = t := by
  funext ch r col
  exact tensorToTensorVal_data_flatIdx4D d t ch r col

private theorem maxValIdList_ge : ∀ {vs : List ValueId} {v : ValueId}, v ∈ vs → v ≤ maxValIdList vs
  | [], _, h => by cases h
  | w :: ws, v, h => by
    unfold maxValIdList
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (maxValIdList_ge hm) (Nat.le_max_right _ _)

theorem maxGraphNodeValueId_ge_out {nd : IRNode CoreOp} {v : ValueId} {ty : TensorType}
    (h : (v, ty) ∈ nd.outputs.toList) : v ≤ maxGraphNodeValueId nd := by
  unfold maxGraphNodeValueId
  exact Nat.le_trans (maxValIdList_ge (List.mem_map.mpr ⟨(v, ty), h, rfl⟩)) (Nat.le_max_right _ _)

private theorem maxGraphNodesValueId_ge :
    ∀ {nds : List (IRNode CoreOp)} {nd : IRNode CoreOp}, nd ∈ nds → maxGraphNodeValueId nd ≤ maxGraphNodesValueId nds
  | [], _, h => by cases h
  | x :: xs, nd, h => by
    unfold maxGraphNodesValueId
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (maxGraphNodesValueId_ge hm) (Nat.le_max_right _ _)

theorem maxGraphValueId_ge_input {g : SSAGraph CoreOp} {v : ValueId} {nm : String} {ty : TensorType}
    (h : (v, nm, ty) ∈ g.inputs.toList) : v ≤ maxGraphValueId g := by
  unfold maxGraphValueId
  exact Nat.le_trans (maxValIdList_ge (List.mem_map.mpr ⟨(v, nm, ty), h, rfl⟩)) (Nat.le_max_left _ _)

theorem maxGraphValueId_ge_node {g : SSAGraph CoreOp} {nd : IRNode CoreOp}
    (h : nd ∈ g.nodes.toList) : maxGraphNodeValueId nd ≤ maxGraphValueId g := by
  unfold maxGraphValueId
  exact Nat.le_trans (maxGraphNodesValueId_ge h) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))

theorem maxGraphValueId_ge_output {g : SSAGraph CoreOp} {v : ValueId}
    (h : v ∈ g.outputs.toList) : v ≤ maxGraphValueId g := by
  unfold maxGraphValueId
  exact Nat.le_trans (maxValIdList_ge h) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

theorem lookupShape_mem_id :
    ∀ {env : List (ValueId × TensorDims)} {v : ValueId} {d : TensorDims},
      lookupShape env v = some d → ∃ p ∈ env, p.1 = v
  | [], _, _, h => by cases h
  | p :: rest, v, d, h => by
    unfold lookupShape at h
    by_cases heq : p.1 == v
    · exact ⟨p, List.mem_cons_self .., beq_iff_eq.mp heq⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨q, hq, hqid⟩ := lookupShape_mem_id h
      exact ⟨q, List.mem_cons_of_mem _ hq, hqid⟩

theorem extractDagInputs_mem_raw :
    ∀ {raw : List (ValueId × String × TensorType)} {inps : List DagAneInput},
      extractDagInputs raw = some inps →
      ∀ inp ∈ inps, ∃ nm ty, (inp.id, nm, ty) ∈ raw
  | [], _, h => by cases h; intro _ hm; cases hm
  | (id, nm, ty) :: rest, inps, h => by
    unfold extractDagInputs at h
    split at h
    · cases h
    · cases hd : parseDims4D? ty.shape with
      | none => simp [hd] at h
      | some d =>
        cases hr : extractDagInputs rest with
        | none => simp [hd, hr] at h
        | some inps' =>
          simp only [hd, hr] at h
          split at h
          · cases h
          · cases h
            intro inp hm
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact ⟨nm, ty, List.mem_cons_self ..⟩
            · obtain ⟨nm', ty', hm''⟩ := extractDagInputs_mem_raw hr inp hm'
              exact ⟨nm', ty', List.mem_cons_of_mem _ hm''⟩

theorem coreNodeSatisfied_of_agree {cEnv1 cEnv2 : Env UInt16} {cn : DagAneNode}
    (hsat : CoreNodeSatisfied cEnv1 cn)
    (hOut : cEnv2 cn.outId = cEnv1 cn.outId)
    (hIn : ∀ v ∈ cn.inIds, cEnv2 v = cEnv1 v) :
    CoreNodeSatisfied cEnv2 cn := by
  cases cn with
  | unary cIn cOut dims dagOp =>
    rcases hsat with ⟨txVal, tyVal, hx, hy, h1, h2, heq⟩
    simp only [DagAneNode.outId] at hOut
    refine ⟨txVal, tyVal, hx, hy, ?_, ?_, heq⟩
    · rw [hIn cIn (by simp [DagAneNode.inIds])]; exact h1
    · rw [hOut]; exact h2
  | binary cX cZ cOut xDims zDims outDims peBin rev =>
    rcases hsat with ⟨hrev, txVal, tzVal, tyVal, hx, hz, hy, hbx, hbz, h1, h2, h3, heq⟩
    simp only [DagAneNode.outId] at hOut
    refine ⟨hrev, txVal, tzVal, tyVal, hx, hz, hy, hbx, hbz, ?_, ?_, ?_, heq⟩
    · rw [hIn cX (by simp [DagAneNode.inIds])]; exact h1
    · rw [hIn cZ (by simp [DagAneNode.inIds])]; exact h2
    · rw [hOut]; exact h3
  | neConv cIn cOut inDims outDims kh kw sy sx pt pl isDw weights bias? act =>
    rcases hsat with ⟨effBias?, hEff, txVal, tyVal, hx, hy, h1, h2, heq⟩
    simp only [DagAneNode.outId] at hOut
    refine ⟨effBias?, hEff, txVal, tyVal, hx, hy, ?_, ?_, heq⟩
    · rw [hIn cIn (by simp [DagAneNode.inIds])]; exact h1
    · rw [hOut]; exact h2
  | pePool cIn cOut inDims outDims kh kw sy sx pt pl kind =>
    rcases hsat with ⟨txVal, tyVal, hx, hy, h1, h2, heq⟩
    simp only [DagAneNode.outId] at hOut
    refine ⟨txVal, tyVal, hx, hy, ?_, ?_, heq⟩
    · rw [hIn cIn (by simp [DagAneNode.inIds])]; exact h1
    · rw [hOut]; exact h2
  | nePool cIn cOut inDims outDims kh kw sy sx pt pl kind =>
    rcases hsat with ⟨txVal, tyVal, hx, hy, h1, h2, heq⟩
    simp only [DagAneNode.outId] at hOut
    refine ⟨txVal, tyVal, hx, hy, ?_, ?_, heq⟩
    · rw [hIn cIn (by simp [DagAneNode.inIds])]; exact h1
    · rw [hOut]; exact h2
  | cSlice cIn cOut inDims outDims cStart =>
    rcases hsat with ⟨hh, hw, hcb, txVal, tyVal, hx, hy, h1, h2, heq⟩
    simp only [DagAneNode.outId] at hOut
    refine ⟨hh, hw, hcb, txVal, tyVal, hx, hy, ?_, ?_, heq⟩
    · rw [hIn cIn (by simp [DagAneNode.inIds])]; exact h1
    · rw [hOut]; exact h2
  | cConcat cInIds cOut cInDims outDims =>
    rcases hsat with ⟨tyVal, hy, ts, hOut1, hCci, heq⟩
    simp only [DagAneNode.outId] at hOut
    refine ⟨tyVal, hy, ts, by rw [hOut]; exact hOut1, coreConcatInputs_of_agree hCci (fun v hv => hIn v hv), heq⟩
  | peReduce cIn cOut inDims outDims rc rh kind =>
    rcases hsat with ⟨txVal, tyVal, hx, hy, h1, h2, heq⟩
    simp only [DagAneNode.outId] at hOut
    refine ⟨txVal, tyVal, hx, hy, ?_, ?_, heq⟩
    · rw [hIn cIn (by simp [DagAneNode.inIds])]; exact h1
    · rw [hOut]; exact h2
  | neChannelReduce cIn cOut inDims outDims kind =>
    rcases hsat with ⟨txVal, tyVal, hx, hy, h1, h2, heq⟩
    simp only [DagAneNode.outId] at hOut
    refine ⟨txVal, tyVal, hx, hy, ?_, ?_, heq⟩
    · rw [hIn cIn (by simp [DagAneNode.inIds])]; exact h1
    · rw [hOut]; exact h2
  | reshape cIn cOut inDims outDims applyNorm =>
    exact matmulSubNodeSatisfied_of_agree (cn := .reshape cIn cOut inDims outDims applyNorm) hsat hOut hIn
  | transpose cIn cOut inDims outDims perm =>
    rcases hsat with ⟨txVal, tyVal, hx, hy, h1, h2, heq⟩
    simp only [DagAneNode.outId] at hOut
    exact ⟨txVal, tyVal, hx, hy,
      by rw [hIn cIn (by simp [DagAneNode.inIds])]; exact h1, by rw [hOut]; exact h2, heq⟩
  | matmulTr cIn cOut heads rows cols =>
    exact matmulSubNodeSatisfied_of_agree (cn := .matmulTr cIn cOut heads rows cols) hsat hOut hIn
  | neMatmul cA cB cOut heads m k n m0 totalM scaleBits =>
    exact matmulSubNodeSatisfied_of_agree (cn := .neMatmul cA cB cOut heads m k n m0 totalM scaleBits) hsat hOut hIn
  | matmulJoin cIns cOut heads totalM n sliceMs =>
    exact matmulSubNodeSatisfied_of_agree (cn := .matmulJoin cIns cOut heads totalM n sliceMs) hsat hOut hIn
  | constAnchor cIn cOut inDims =>
    rcases hsat with ⟨hc, hh, hw, txVal, tyVal, hx, hy, h1, h2, heq⟩
    simp only [DagAneNode.outId] at hOut
    refine ⟨hc, hh, hw, txVal, tyVal, hx, hy, ?_, ?_, heq⟩
    · rw [hIn cIn (by simp [DagAneNode.inIds])]; exact h1
    · rw [hOut]; exact h2
  | slice4D cIn cOut inDims outDims c0 h0 w0 cStep hStep =>
    rcases hsat with ⟨hcb, hhb, hwb, txVal, tyVal, hx, hy, h1, h2, heq⟩
    simp only [DagAneNode.outId] at hOut
    refine ⟨hcb, hhb, hwb, txVal, tyVal, hx, hy, ?_, ?_, heq⟩
    · rw [hIn cIn (by simp [DagAneNode.inIds])]; exact h1
    · rw [hOut]; exact h2
  | hwConcat cInIds cOut cInDims outDims axis =>
    rcases hsat with ⟨tyVal, hy, ts, hOut1, hCci, heq⟩
    simp only [DagAneNode.outId] at hOut
    refine ⟨tyVal, hy, ts, by rw [hOut]; exact hOut1, coreConcatInputs_of_agree hCci (fun v hv => hIn v hv), heq⟩


end Vane.Proofs.V2
