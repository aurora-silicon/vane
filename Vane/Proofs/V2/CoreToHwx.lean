import Vane.Spec.FrozenCoreToHwx
import Vane.Proofs.CoreIR
import Vane.Proofs.ViewSimplify
import Vane.Proofs.V2.BackendDag
import Vane.Proofs.V2.CoreToHwx.MatmulView

/-!
# Target 4 Soundness Proof — End-to-End CoreIR → LayoutSelect → compileAneProgram → HWX

Proves:
1. `coreFp16Sem_viewLaw : CoreViewLawful coreFp16Sem`.
2. `validateCoreToAne_sound` & `lowerCoreToAne_sound : Vane.Spec.S_lowerCoreToAne`.
3. `e2e_core_to_hwx_sound : Vane.Spec.S_e2e_core_to_hwx` and `s_e2e_core_to_hwx_unfolded`
   (composing `evalGraph_dce`, `evalGraph_viewSimplify`,
   `lowerCoreToAne_sound`, and `backend_dag_sound`).

Zero proofs of `Vane.Backend.LayoutSelect.lowerCoreToAneRaw` body; zero float reasoning.
-/

namespace Vane.Proofs.V2

open Vane.Float16
open Vane.Pe
open Vane.Lut
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.ValidateCoreToAne
open Vane.Backend.SyncAndEmit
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

private theorem except_bind_ok_c2a {α β : Type} {x : Except String α} {f : α → Except String β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

private theorem parseDims4D_props {sh : Array Nat} {d : TensorDims}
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

private theorem parseDims4DList_of_pos {d : TensorDims} (hp : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w) :
    parseDims4DList? [1, d.c, d.h, d.w] = some d := by
  unfold parseDims4DList?
  have hc : (d.c > 0 && d.h > 0 && d.w > 0) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩
  simp [hc]

private theorem tensorDims_eq_of_not_bne_c2a {a b : TensorDims} (h : ¬((a != b) = true)) : a = b := by
  apply tensorDims_eq_of_beq
  cases hb : (a == b)
  · exfalso; apply h; simp [bne, hb]
  · rfl

private theorem bcastCompatible_props {dx dz outD : TensorDims}
    (hxp : 0 < dx.c ∧ 0 < dx.h ∧ 0 < dx.w)
    (hzp : 0 < dz.c ∧ 0 < dz.h ∧ 0 < dz.w)
    (hbc : bcastCompatible dx dz outD = true) :
    outD = bcastDims dx dz ∧ BcastValid dx outD ∧ BcastValid dz outD := by
  unfold bcastCompatible at hbc
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hbc
  rcases hbc with ⟨⟨⟨⟨⟨⟨⟨⟨hoc, hoh⟩, how⟩, hxc⟩, hxh⟩, hxw⟩, hzc⟩, hzh⟩, hzw⟩
  refine ⟨?_, ⟨hxp.1, hxp.2.1, hxp.2.2, hxc, hxh, hxw⟩, ⟨hzp.1, hzp.2.1, hzp.2.2, hzc, hzh, hzw⟩⟩
  cases outD; simp [bcastDims] at hoc hoh how ⊢; exact ⟨hoc, hoh, how⟩

private theorem lookupShape_pos {env : List (ValueId × TensorDims)}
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

private theorem list_eq_of_beq {α : Type} [DecidableEq α] {a b : List α} (h : (a == b) = true) :
    a = b := by
  exact beq_iff_eq.mp h

private theorem extractDagInputs_props_c2a :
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

private theorem dagInputShapeEnv_pos_c2a {inps : List DagAneInput}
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

private def CoreEnvTyped (sEnv : List (ValueId × TensorDims)) (cEnv : Env UInt16) : Prop :=
  ∀ v d, lookupShape sEnv v = some d → ∃ t, cEnv v = some t ∧ t.shape = [1, d.c, d.h, d.w]

private def CoreConstEnvTyped (constEnv : CoreConstEnv) (cEnv : Env UInt16) : Prop :=
  ∀ v sh ws, lookupCoreConst constEnv v = some (sh, ws) →
    ws.size = shapeProd sh ∧
    ∃ t, cEnv v = some t ∧ t.shape = sh ∧
      ∀ (idx : Fin (shapeProd t.shape)), t.data idx = ws.getD idx.val 0x0000

private def CoreConcatInputs (cEnv : Env UInt16) :
    List ValueId → List TensorDims → List ((d : TensorDims) × Tensor UInt16 d) → Prop
  | [], [], [] => True
  | v :: vs, d :: ds, ⟨d', t⟩ :: ts =>
    d' = d ∧
    (∃ (tVal : TensorVal UInt16) (hsh : tVal.shape = [1, d'.c, d'.h, d'.w]),
      cEnv v = some tVal ∧ ∀ ch r col, t ch r col = tensorValToTensor d' tVal hsh ch r col) ∧
    CoreConcatInputs cEnv vs ds ts
  | _, _, _ => False

private def CoreNodeSatisfied (cEnvFinal : Env UInt16) : DagAneNode → Prop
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

private theorem flatIndex_4d (d : TensorDims) (ch r col : Nat) :
    flatIndex [1, d.c, d.h, d.w] [0, ch, r, col] = flatIdx4D d ch r col := by
  simp only [flatIndex, shapeProd, flatIdx4D, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  rw [Nat.add_assoc]

private theorem unflatten_flatIdx4D (d : TensorDims) (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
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

private theorem lookupShapeList_props {sEnv : List (ValueId × TensorDims)} {cEnv : Env UInt16}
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

private theorem coreConcatInputs_of_agree {cEnv1 cEnv2 : Env UInt16} :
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

private theorem shapeProd_1d_eq (a : Nat) : shapeProd [a] = a := by
  simp [shapeProd, Nat.mul_one]

private theorem conv_weight_idx_lt {cout cinW kh kw oc ci tp : Nat}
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

private theorem constPayloadToF16Words?_size {p : ConstPayload} {dt : DType} {nElems : Nat}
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

private theorem tensorValToTensor_tensorToTensorVal (d : TensorDims) (t : Tensor UInt16 d) :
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

private theorem maxGraphNodeValueId_ge_out {nd : IRNode CoreOp} {v : ValueId} {ty : TensorType}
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

private theorem maxGraphValueId_ge_input {g : SSAGraph CoreOp} {v : ValueId} {nm : String} {ty : TensorType}
    (h : (v, nm, ty) ∈ g.inputs.toList) : v ≤ maxGraphValueId g := by
  unfold maxGraphValueId
  exact Nat.le_trans (maxValIdList_ge (List.mem_map.mpr ⟨(v, nm, ty), h, rfl⟩)) (Nat.le_max_left _ _)

private theorem maxGraphValueId_ge_node {g : SSAGraph CoreOp} {nd : IRNode CoreOp}
    (h : nd ∈ g.nodes.toList) : maxGraphNodeValueId nd ≤ maxGraphValueId g := by
  unfold maxGraphValueId
  exact Nat.le_trans (maxGraphNodesValueId_ge h) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))

private theorem maxGraphValueId_ge_output {g : SSAGraph CoreOp} {v : ValueId}
    (h : v ∈ g.outputs.toList) : v ≤ maxGraphValueId g := by
  unfold maxGraphValueId
  exact Nat.le_trans (maxValIdList_ge h) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

private theorem lookupShape_mem_id :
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

private theorem extractDagInputs_mem_raw :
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

private theorem coreNodeSatisfied_of_agree {cEnv1 cEnv2 : Env UInt16} {cn : DagAneNode}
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

private theorem extractCoreDagNode_step
    {synthBase nextSynthId nextSynthId' : ValueId}
    {sEnv sEnv' : List (ValueId × TensorDims)} {constEnv constEnv' : CoreConstEnv}
    {nd : IRNode CoreOp} {cNodes1 : List DagAneNode}
    {cEnv cEnv' cEnvExt : Env UInt16}
    (hBaseLe : synthBase ≤ nextSynthId)
    (hNdLt : maxGraphNodeValueId nd < synthBase)
    (hShapeLt : ∀ p ∈ sEnv, p.1 < synthBase)
    (hall : ∀ p ∈ sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w)
    (htyped : CoreEnvTyped sEnv cEnv)
    (hctyped : CoreConstEnvTyped constEnv cEnv)
    (hExtAgree : ∀ v < synthBase, cEnvExt v = cEnv v)
    (hext : extractCoreDagNode sEnv constEnv nextSynthId nd = some (cNodes1, sEnv', constEnv', nextSynthId'))
    (hev : evalNode coreFp16Sem cEnv nd = some cEnv') :
    ∃ cEnvExt' : Env UInt16,
      nextSynthId ≤ nextSynthId' ∧
      (∀ p ∈ sEnv', p.1 < synthBase) ∧
      (∀ p ∈ sEnv', 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w) ∧
      CoreEnvTyped sEnv' cEnv' ∧
      CoreConstEnvTyped constEnv' cEnv' ∧
      (∀ v < synthBase, cEnvExt' v = cEnv' v) ∧
      (∀ v d, lookupShape sEnv v = some d → cEnv' v = cEnv v) ∧
      (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
      (∀ v d, lookupShape sEnv v = some d → lookupShape sEnv' v = some d) ∧
      (∀ cn ∈ cNodes1,
        CoreNodeSatisfied cEnvExt' cn ∧
        cn.outId < nextSynthId' ∧
        (cn.outId < synthBase → (lookupShape sEnv' cn.outId).isSome = true) ∧
        (∀ v ∈ cn.inIds, v < nextSynthId' ∧ (v < synthBase → (lookupShape sEnv' v).isSome = true))) := by
  unfold extractCoreDagNode at hext
  cases houtList : nd.outputs.toList with
  | nil => simp [houtList] at hext
  | cons o0 orest =>
    cases orest with
    | cons _ _ => simp [houtList] at hext
    | nil =>
      rcases o0 with ⟨outId, outTy⟩
      simp only [houtList] at hext
      have hOutLt : outId < synthBase :=
        Nat.lt_of_le_of_lt (maxGraphNodeValueId_ge_out (by rw [houtList]; exact List.mem_cons_self ..)) hNdLt
      by_cases hfresh : ((lookupShape sEnv outId).isSome || (lookupCoreConst constEnv outId).isSome) = true
      · rw [ite_eq_left_of_eq_true (h := eq_true hfresh)] at hext; cases hext
      · rw [ite_eq_right_of_eq_false (h := eq_false hfresh)] at hext
        simp only [Bool.or_eq_true, not_or] at hfresh
        have hfreshS : lookupShape sEnv outId = none := by
          cases hl : lookupShape sEnv outId with | none => rfl | some _ => simp [hl] at hfresh
        have hfreshC : lookupCoreConst constEnv outId = none := by
          cases hl : lookupCoreConst constEnv outId with | none => rfl | some _ => simp [hl] at hfresh
        -- Common unpacking of `evalNode`
        unfold evalNode at hev
        cases hlu : lookupAll cEnv nd.inputs.toList with
        | none => simp [hlu] at hev
        | some inVals =>
          simp only [hlu, houtList, List.map_cons, List.map_nil] at hev
          cases hopEval : coreFp16Sem.evalOp nd.op inVals [outTy] with
          | none => simp [hopEval] at hev
          | some outVals =>
            simp only [hopEval] at hev
            split at hev
            · rename_i hsm
              cases hev
              have houtValsLen := coreFp16Sem.evalOp_len nd.op inVals [outTy] outVals hopEval
              cases outVals with
              | nil => simp at houtValsLen
              | cons tyVal restOut =>
                cases restOut with
                | cons _ _ => simp at houtValsLen
                | nil =>
                  simp only [shapesMatch, Bool.and_true] at hsm
                  have htyShRaw : tyVal.shape = outTy.shape.toList := list_eq_of_beq hsm
                  have hcEnv'Eq : bindOutputs cEnv [(outId, outTy)] [tyVal] = Env.set cEnv outId tyVal := rfl
                  have hPresS : ∀ v d, lookupShape sEnv v = some d →
                      Env.set cEnv outId tyVal v = cEnv v := by
                    intro v d hlv; unfold Env.set
                    have hne : (v == outId) = false := by
                      cases hbv : (v == outId) with
                      | false => rfl
                      | true => have heq := beq_iff_eq.mp hbv; subst heq; rw [hfreshS] at hlv; cases hlv
                    simp [hne]
                  have hPresC : ∀ v sh ws, lookupCoreConst constEnv v = some (sh, ws) →
                      Env.set cEnv outId tyVal v = cEnv v := by
                    intro v sh ws hlv; unfold Env.set
                    have hne : (v == outId) = false := by
                      cases hbv : (v == outId) with
                      | false => rfl
                      | true => have heq := beq_iff_eq.mp hbv; subst heq; rw [hfreshC] at hlv; cases hlv
                    simp [hne]
                  have hLookupLt : ∀ v d, lookupShape sEnv v = some d → v < synthBase := by
                    intro v d hlv
                    obtain ⟨p, hp, hpid⟩ := lookupShape_mem_id hlv
                    rw [← hpid]; exact hShapeLt p hp
                  have hPresShape : ∀ (outDims : TensorDims) v d, lookupShape sEnv v = some d →
                      lookupShape ((outId, outDims) :: sEnv) v = some d := by
                    intro outDims v d hlv
                    have hne : (outId == v) = false := by
                      cases hb : (outId == v) with
                      | false => rfl
                      | true => have heq := beq_iff_eq.mp hb; subst heq; rw [hfreshS] at hlv; cases hlv
                    unfold lookupShape; simp [hne, hlv]
                  have hExtAgree1 : ∀ v < synthBase,
                      Env.set cEnvExt outId tyVal v = Env.set cEnv outId tyVal v := by
                    intro v hv; unfold Env.set
                    by_cases heq : v == outId
                    · simp [heq]
                    · simp [heq, hExtAgree v hv]
                  have hPresSynth1 : ∀ v, synthBase ≤ v → v < nextSynthId →
                      Env.set cEnvExt outId tyVal v = cEnvExt v := by
                    intro v hlo _; unfold Env.set
                    have hne : (v == outId) = false :=
                      beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hlo))
                    simp [hne]
                  have finishSingle :
                      ∀ (outDims : TensorDims) (cn : DagAneNode),
                        (0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) →
                        tyVal.shape = [1, outDims.c, outDims.h, outDims.w] →
                        cn.outId = outId →
                        CoreNodeSatisfied (Env.set cEnv outId tyVal) cn →
                        (∀ v ∈ cn.inIds, (lookupShape sEnv v).isSome = true) →
                        ∃ cEnvExt' : Env UInt16,
                          nextSynthId ≤ nextSynthId ∧
                          (∀ p ∈ (outId, outDims) :: sEnv, p.1 < synthBase) ∧
                          (∀ p ∈ (outId, outDims) :: sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w) ∧
                          CoreEnvTyped ((outId, outDims) :: sEnv) (Env.set cEnv outId tyVal) ∧
                          CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) ∧
                          (∀ v < synthBase, cEnvExt' v = Env.set cEnv outId tyVal v) ∧
                          (∀ v d, lookupShape sEnv v = some d → Env.set cEnv outId tyVal v = cEnv v) ∧
                          (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
                          (∀ v d, lookupShape sEnv v = some d → lookupShape ((outId, outDims) :: sEnv) v = some d) ∧
                          (∀ cn0 ∈ [cn],
                            CoreNodeSatisfied cEnvExt' cn0 ∧
                            cn0.outId < nextSynthId ∧
                            (cn0.outId < synthBase → (lookupShape ((outId, outDims) :: sEnv) cn0.outId).isSome = true) ∧
                            (∀ v ∈ cn0.inIds, v < nextSynthId ∧
                              (v < synthBase → (lookupShape ((outId, outDims) :: sEnv) v).isSome = true))) := by
                    intro outDims cn houtPos htySh hCnOut hSat hInSome
                    have hShapeLt' : ∀ p ∈ (outId, outDims) :: sEnv, p.1 < synthBase := by
                      intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                      · exact hOutLt
                      · exact hShapeLt p hm'
                    have hall' : ∀ p ∈ (outId, outDims) :: sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w := by
                      intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                      · exact houtPos
                      · exact hall p hm'
                    have hTyped' : CoreEnvTyped ((outId, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                      intro v d hlv; unfold lookupShape at hlv
                      by_cases heq : outId == v
                      · simp only [heq, ↓reduceIte, Option.some.injEq] at hlv; subst hlv
                        have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                        exact ⟨tyVal, by simp [Env.set], htySh⟩
                      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                        rw [hPresS v d hlv]; exact htyped v d hlv
                    have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                      rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                    refine ⟨Env.set cEnvExt outId tyVal, Nat.le_refl _, hShapeLt', hall', hTyped', hCTyped',
                      hExtAgree1, hPresS, hPresSynth1, hPresShape outDims, ?_⟩
                    intro cn0 hmem; simp only [List.mem_singleton] at hmem; subst hmem
                    refine ⟨coreNodeSatisfied_of_agree hSat (hExtAgree1 _ (hCnOut ▸ hOutLt)) (fun v hv => by
                        have hs := hInSome v hv
                        cases hlv : lookupShape sEnv v with
                        | none => simp [hlv] at hs
                        | some dv => exact hExtAgree1 v (hLookupLt v dv hlv)),
                      Nat.lt_of_lt_of_le (hCnOut ▸ hOutLt) hBaseLe,
                      fun _ => by rw [hCnOut]; simp [lookupShape], fun v hv => ?_⟩
                    have hs := hInSome v hv
                    cases hlv : lookupShape sEnv v with
                    | none => simp [hlv] at hs
                    | some dv =>
                      have hvLt := hLookupLt v dv hlv
                      exact ⟨Nat.lt_of_lt_of_le hvLt hBaseLe, fun _ => by rw [hPresShape outDims v dv hlv]; rfl⟩
                  cases hOp : nd.op with
                  | const payload =>
                    simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · rename_i hci
                      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hci
                      rcases hci with ⟨hInEmpty, hPosDims⟩
                      have hInNil : nd.inputs.toList = [] := by
                        cases hl : nd.inputs.toList with
                        | nil => rfl
                        | cons a t =>
                          have : nd.inputs.size = (a :: t).length := by rw [← Array.length_toList, hl]
                          have hsz0 : nd.inputs.size = 0 := by simpa [Array.isEmpty] using hInEmpty
                          simp [hsz0] at this
                      simp only [hInNil, lookupAll, Option.some.injEq] at hlu
                      subst hlu
                      cases hcw : constPayloadToF16Words? payload outTy.dtype (shapeProd outTy.shape.toList) with
                      | none => simp [hcw] at hext
                      | some words =>
                        simp only [hcw, Option.some.injEq, Prod.mk.injEq] at hext
                        rcases hext with ⟨rfl, rfl, rfl, rfl⟩
                        change coreFp16EvalCompute (.const payload) [] [outTy] = some [tyVal] at hopEval
                        simp only [coreFp16EvalCompute, hPosDims, Bool.not_true, Bool.false_eq_true,
                          ↓reduceIte, hcw, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                        have hTyped' : CoreEnvTyped sEnv (Env.set cEnv outId tyVal) := fun v d hlv => by
                          rw [hPresS v d hlv]; exact htyped v d hlv
                        have hCTyped' : CoreConstEnvTyped ((outId, outTy.shape.toList, words) :: constEnv)
                            (Env.set cEnv outId tyVal) := by
                          intro v sh ws hlv
                          unfold lookupCoreConst at hlv
                          by_cases heq : outId == v
                          · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlv
                            rcases hlv with ⟨rfl, rfl⟩
                            have hvEq : v = outId := (beq_iff_eq.mp heq).symm; subst hvEq
                            refine ⟨constPayloadToF16Words?_size hcw, tyVal, by simp [Env.set], htyShRaw, fun idx => ?_⟩
                            subst hopEval; rfl
                          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                            rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                        exact ⟨Env.set cEnvExt outId tyVal, Nat.le_refl _, hShapeLt, hall, hTyped', hCTyped',
                          hExtAgree1, hPresS, hPresSynth1, fun _ _ h => h, fun _ hm => by cases hm⟩
                  | elemUnary uop =>
                    simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · rename_i hdtype
                      have hfp16 : outTy.dtype = .fp16 := by
                        cases hd0 : outTy.dtype <;> first | rfl | (rw [hd0] at hdtype; simp [bne, BEq.beq, instBEqDType.beq] at hdtype)
                      have hBneFp16 : (outTy.dtype != .fp16) = false := by rw [hfp16]; rfl
                      cases hdims : parseDims4D? outTy.shape with
                      | none => simp [hdims] at hext
                      | some outDims =>
                        simp only [hdims] at hext
                        have ⟨houtSh, houtPos⟩ := parseDims4D_props hdims
                        have htySh : tyVal.shape = [1, outDims.c, outDims.h, outDims.w] := htyShRaw.trans houtSh
                        have hTyped' : CoreEnvTyped ((outId, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                          intro v d hlv; unfold lookupShape at hlv
                          by_cases heq : outId == v
                          · simp only [heq, ↓reduceIte, Option.some.injEq] at hlv; subst hlv
                            have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                            exact ⟨tyVal, by simp [Env.set], htySh⟩
                          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                            rw [hPresS v d hlv]; exact htyped v d hlv
                        have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                          rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                        have hall' : ∀ p ∈ (outId, outDims) :: sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w := by
                          intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                          · exact houtPos
                          · exact hall p hm'
                        cases hInList : nd.inputs.toList with
                        | nil => simp [hInList] at hext
                        | cons inId inRest =>
                          cases inRest with
                          | cons _ _ => simp [hInList] at hext
                          | nil =>
                            simp only [hInList] at hext hlu
                            cases hinSh : lookupShape sEnv inId with
                            | none => simp [hinSh] at hext
                            | some inDims =>
                              cases hdu : coreUnaryToDagOp? uop with
                              | none => simp [hinSh, hdu] at hext
                              | some dagOp =>
                                simp only [hinSh, hdu] at hext
                                split at hext
                                · cases hext
                                · rename_i hdeq
                                  have hdeq' : inDims = outDims := tensorDims_eq_of_not_bne_c2a hdeq
                                  subst hdeq'
                                  cases hext
                                  obtain ⟨txVal, htxEnv, htxSh⟩ := htyped inId inDims hinSh
                                  simp only [lookupAll, htxEnv] at hlu
                                  cases hlu
                                  change coreFp16EvalCompute (.elemUnary uop) [txVal] [outTy] = some [tyVal] at hopEval
                                  simp only [coreFp16EvalCompute, hBneFp16,
                                    Bool.false_eq_true, ↓reduceIte, hdu, hdims, htxSh, ↓reduceDIte,
                                    Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                  refine finishSingle inDims (.unary inId outId inDims dagOp) houtPos htySh rfl ?_ ?_
                                  · refine ⟨txVal, tyVal, htxSh, htySh, ?_, ?_, fun ch r col => ?_⟩
                                    · rw [hPresS inId inDims hinSh]; exact htxEnv
                                    · simp [Env.set]
                                    · subst hopEval
                                      exact tensorToTensorVal_data_flatIdx4D inDims _ ch r col
                                  · intro v hv
                                    simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                    subst hv; simp [hinSh]
                  | lut act =>
                    simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · rename_i hdtype
                      have hfp16 : outTy.dtype = .fp16 := by
                        cases hd0 : outTy.dtype <;> first | rfl | (rw [hd0] at hdtype; simp [bne, BEq.beq, instBEqDType.beq] at hdtype)
                      have hBneFp16 : (outTy.dtype != .fp16) = false := by rw [hfp16]; rfl
                      cases hdims : parseDims4D? outTy.shape with
                      | none => simp [hdims] at hext
                      | some outDims =>
                        simp only [hdims] at hext
                        have ⟨houtSh, houtPos⟩ := parseDims4D_props hdims
                        have htySh : tyVal.shape = [1, outDims.c, outDims.h, outDims.w] := htyShRaw.trans houtSh
                        have hTyped' : CoreEnvTyped ((outId, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                          intro v d hlv; unfold lookupShape at hlv
                          by_cases heq : outId == v
                          · simp only [heq, ↓reduceIte, Option.some.injEq] at hlv; subst hlv
                            have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                            exact ⟨tyVal, by simp [Env.set], htySh⟩
                          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                            rw [hPresS v d hlv]; exact htyped v d hlv
                        have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                          rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                        have hall' : ∀ p ∈ (outId, outDims) :: sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w := by
                          intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                          · exact houtPos
                          · exact hall p hm'
                        cases hInList : nd.inputs.toList with
                        | nil => simp [hInList] at hext
                        | cons inId inRest =>
                          cases inRest with
                          | cons _ _ => simp [hInList] at hext
                          | nil =>
                            simp only [hInList] at hext hlu
                            cases hinSh : lookupShape sEnv inId with
                            | none => simp [hinSh] at hext
                            | some inDims =>
                              cases hact : extractNeActOp? act with
                              | none => simp [hinSh, hact] at hext
                              | some actOp =>
                                simp only [hinSh, hact] at hext
                                split at hext
                                · cases hext
                                · rename_i hdeq
                                  have hdeq' : inDims = outDims := tensorDims_eq_of_not_bne_c2a hdeq
                                  subst hdeq'
                                  cases hext
                                  obtain ⟨txVal, htxEnv, htxSh⟩ := htyped inId inDims hinSh
                                  simp only [lookupAll, htxEnv] at hlu
                                  cases hlu
                                  change coreFp16EvalCompute (.lut act) [txVal] [outTy] = some [tyVal] at hopEval
                                  simp only [coreFp16EvalCompute, hBneFp16,
                                    Bool.false_eq_true, ↓reduceIte, hact, hdims, htxSh, ↓reduceDIte,
                                    Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                  refine finishSingle inDims (.unary inId outId inDims (.neAct actOp)) houtPos htySh rfl ?_ ?_
                                  · refine ⟨txVal, tyVal, htxSh, htySh, ?_, ?_, fun ch r col => ?_⟩
                                    · rw [hPresS inId inDims hinSh]; exact htxEnv
                                    · simp [Env.set]
                                    · subst hopEval
                                      exact tensorToTensorVal_data_flatIdx4D inDims _ ch r col
                                  · intro v hv
                                    simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                    subst hv; simp [hinSh]
                  | elemBinary bop =>
                    simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · rename_i hdtype
                      have hfp16 : outTy.dtype = .fp16 := by
                        cases hd0 : outTy.dtype <;> first | rfl | (rw [hd0] at hdtype; simp [bne, BEq.beq, instBEqDType.beq] at hdtype)
                      have hBneFp16 : (outTy.dtype != .fp16) = false := by rw [hfp16]; rfl
                      cases hdims : parseDims4D? outTy.shape with
                      | none => simp [hdims] at hext
                      | some outDims =>
                        simp only [hdims] at hext
                        have ⟨houtSh, houtPos⟩ := parseDims4D_props hdims
                        have htySh : tyVal.shape = [1, outDims.c, outDims.h, outDims.w] := htyShRaw.trans houtSh
                        have hTyped' : CoreEnvTyped ((outId, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                          intro v d hlv; unfold lookupShape at hlv
                          by_cases heq : outId == v
                          · simp only [heq, ↓reduceIte, Option.some.injEq] at hlv; subst hlv
                            have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                            exact ⟨tyVal, by simp [Env.set], htySh⟩
                          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                            rw [hPresS v d hlv]; exact htyped v d hlv
                        have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                          rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                        have hall' : ∀ p ∈ (outId, outDims) :: sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w := by
                          intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                          · exact houtPos
                          · exact hall p hm'
                        cases hInList : nd.inputs.toList with
                        | nil => simp [hInList] at hext
                        | cons xId r1 =>
                          cases r1 with
                          | nil => simp [hInList] at hext
                          | cons zId r2 =>
                            cases r2 with
                            | cons _ _ => simp [hInList] at hext
                            | nil =>
                              simp only [hInList] at hext hlu
                              cases hxSh : lookupShape sEnv xId with
                              | none => simp [hxSh] at hext
                              | some xDims =>
                                cases hzSh : lookupShape sEnv zId with
                                | none => simp [hxSh, hzSh] at hext
                                | some zDims =>
                                  cases hbin : coreBinaryToPeBinOp? bop with
                                  | none => simp [hxSh, hzSh, hbin] at hext
                                  | some peBin =>
                                    simp only [hxSh, hzSh, hbin] at hext
                                    split at hext
                                    · rename_i hbc
                                      cases hext
                                      obtain ⟨txVal, htxEnv, htxSh⟩ := htyped xId xDims hxSh
                                      obtain ⟨tzVal, htzEnv, htzSh⟩ := htyped zId zDims hzSh
                                      simp only [lookupAll, htxEnv, htzEnv] at hlu
                                      cases hlu
                                      have hxp := lookupShape_pos hall hxSh
                                      have hzp := lookupShape_pos hall hzSh
                                      have ⟨houtEq, hbx, hbz⟩ := bcastCompatible_props hxp hzp hbc
                                      have hpX : parseDims4DList? txVal.shape = some xDims := by
                                        rw [htxSh]; exact parseDims4DList_of_pos hxp
                                      have hpZ : parseDims4DList? tzVal.shape = some zDims := by
                                        rw [htzSh]; exact parseDims4DList_of_pos hzp
                                      have hcond : txVal.shape = [1, xDims.c, xDims.h, xDims.w] ∧
                                          tzVal.shape = [1, zDims.c, zDims.h, zDims.w] ∧
                                          outDims = bcastDims xDims zDims := ⟨htxSh, htzSh, houtEq⟩
                                      have hb : BcastValid xDims outDims ∧ BcastValid zDims outDims := ⟨hbx, hbz⟩
                                      change coreFp16EvalCompute (.elemBinary bop) [txVal, tzVal] [outTy] = some [tyVal] at hopEval
                                      simp only [coreFp16EvalCompute, hBneFp16,
                                        Bool.false_eq_true, ↓reduceIte, hbin, hpX, hpZ, hdims] at hopEval
                                      rw [dite_eq_left_of_eq_true (eq_true hcond),
                                        dite_eq_left_of_eq_true (eq_true hb)] at hopEval
                                      simp only [Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                      refine finishSingle outDims (.binary xId zId outId xDims zDims outDims peBin false) houtPos htySh rfl ?_ ?_
                                      · refine ⟨rfl, txVal, tzVal, tyVal, htxSh, htzSh, htySh, hbx, hbz,
                                          ?_, ?_, ?_, fun ch r col => ?_⟩
                                        · rw [hPresS xId xDims hxSh]; exact htxEnv
                                        · rw [hPresS zId zDims hzSh]; exact htzEnv
                                        · simp [Env.set]
                                        · subst hopEval
                                          exact tensorToTensorVal_data_flatIdx4D outDims _ ch r col
                                      · intro v hv
                                        simp only [DagAneNode.inIds, List.mem_cons, List.not_mem_nil,
                                          or_false] at hv
                                        rcases hv with rfl | rfl
                                        · simp [hxSh]
                                        · simp [hzSh]
                                    · cases hext
                  | conv kh kw sh sw pads groups hasBias act =>
                    simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · rename_i hdtype
                      have hfp16 : outTy.dtype = .fp16 := by
                        cases hd0 : outTy.dtype <;> first | rfl | (rw [hd0] at hdtype; simp [bne, BEq.beq, instBEqDType.beq] at hdtype)
                      have hBneFp16 : (outTy.dtype != .fp16) = false := by rw [hfp16]; rfl
                      cases hdims : parseDims4D? outTy.shape with
                      | none => simp [hdims] at hext
                      | some outDims =>
                        simp only [hdims] at hext
                        have ⟨houtSh, houtPos⟩ := parseDims4D_props hdims
                        have htySh : tyVal.shape = [1, outDims.c, outDims.h, outDims.w] := htyShRaw.trans houtSh
                        have hTyped' : CoreEnvTyped ((outId, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                          intro v d hlv; unfold lookupShape at hlv
                          by_cases heq : outId == v
                          · simp only [heq, ↓reduceIte, Option.some.injEq] at hlv; subst hlv
                            have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                            exact ⟨tyVal, by simp [Env.set], htySh⟩
                          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                            rw [hPresS v d hlv]; exact htyped v d hlv
                        have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                          rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                        have hall' : ∀ p ∈ (outId, outDims) :: sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w := by
                          intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                          · exact houtPos
                          · exact hall p hm'
                        cases hact : extractConvAct? act with
                        | none => simp [hact] at hext
                        | some actDesc =>
                          simp only [hact] at hext
                          cases hInList : nd.inputs.toList with
                          | nil => simp [hInList] at hext
                          | cons xId r1 =>
                            cases r1 with
                            | nil => simp [hInList] at hext
                            | cons wId r2 =>
                              cases r2 with
                              | nil =>
                                cases hasBias with
                                | true => simp [hInList] at hext
                                | false =>
                                  simp only [hInList, Bool.not_false, ↓reduceIte] at hext hlu
                                  cases hxSh : lookupShape sEnv xId with
                                  | none => simp [hxSh] at hext
                                  | some inDims =>
                                    cases hwLu : lookupCoreConst constEnv wId with
                                    | none => simp [hxSh, hwLu] at hext
                                    | some wPair =>
                                      rcases wPair with ⟨wShape, wWords⟩
                                      simp only [hxSh, hwLu] at hext
                                      cases hGeom : checkCoreConvGeom? inDims outDims kh kw sh sw pads groups with
                                      | none => simp [hGeom] at hext
                                      | some gTriple =>
                                        rcases gTriple with ⟨pt, pl, isDw⟩
                                        simp only [hGeom] at hext
                                        by_cases hwShEq : wShape = [outDims.c, if isDw then 1 else inDims.c, kh, kw]
                                        · have hwBneF : (wShape != [outDims.c, if isDw then 1 else inDims.c, kh, kw]) = false := by
                                            simp [bne, hwShEq]
                                          simp only [hwBneF, Bool.false_eq_true, ↓reduceIte] at hext
                                          cases hEff : effectiveConvBias? outDims.c none actDesc with
                                          | none => simp [hEff] at hext
                                          | some effBias? =>
                                            simp only [hEff, Option.isSome_some, ↓reduceIte,
                                              Option.some.injEq, Prod.mk.injEq] at hext
                                            rcases hext with ⟨rfl, rfl, rfl, rfl⟩
                                            obtain ⟨txVal, htxEnv, htxSh⟩ := htyped xId inDims hxSh
                                            obtain ⟨_, twVal, htwEnv, htwSh, htwData⟩ := hctyped wId wShape wWords hwLu
                                            simp only [lookupAll, htxEnv, htwEnv] at hlu
                                            cases hlu
                                            have hinPos := lookupShape_pos hall hxSh
                                            have hpX : parseDims4DList? [1, inDims.c, inDims.h, inDims.w] = some inDims :=
                                              parseDims4DList_of_pos hinPos
                                            have htwSh' : twVal.shape = [outDims.c, if isDw then 1 else inDims.c, kh, kw] :=
                                              htwSh.trans hwShEq
                                            change coreFp16EvalCompute (.conv kh kw sh sw pads groups false act)
                                              [txVal, twVal] [outTy] = some [tyVal] at hopEval
                                            simp only [coreFp16EvalCompute, Bool.false_eq_true, ↓reduceIte,
                                              evalCoreConvVal, coreConvWBShapeOk, hBneFp16, htxSh, hpX, hdims, hact, hGeom,
                                              htwSh', beq_self_eq_true, Bool.and_self, ↓reduceDIte, Option.map_none,
                                              hEff, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                            refine finishSingle outDims (.neConv xId outId inDims outDims kh kw sh sw pt pl isDw wWords none actDesc) houtPos htySh rfl ?_ ?_
                                            · refine ⟨effBias?, hEff, txVal, tyVal, htxSh, htySh, ?_, ?_, fun ch r col => ?_⟩
                                              · rw [hPresS xId inDims hxSh]; exact htxEnv
                                              · simp [Env.set]
                                              · subst hopEval
                                                dsimp only [tensorValToTensor]
                                                rw [tensorToTensorVal_data_flatIdx4D]
                                                exact congrArg actDesc.eval (evalNeConvPixel_congr rfl
                                                  (fun ci hci tp htp _ => by
                                                    have hlt : (ch.val * (if isDw then 1 else inDims.c) + ci) * (kh * kw) + tp <
                                                        shapeProd [outDims.c, if isDw then 1 else inDims.c, kh, kw] :=
                                                      conv_weight_idx_lt ch.isLt hci htp
                                                    simp only [hlt, ↓reduceDIte, htwData])
                                                  (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ _ _ _ _ => rfl))
                                            · intro v hv
                                              simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                              subst hv; simp [hxSh]
                                        · have hwBneT : (wShape != [outDims.c, if isDw then 1 else inDims.c, kh, kw]) = true := by
                                            simp [bne, hwShEq]
                                          simp [hwBneT] at hext
                              | cons bId r3 =>
                                cases r3 with
                                | cons _ _ => simp [hInList] at hext
                                | nil =>
                                  cases hasBias with
                                  | false => simp [hInList] at hext
                                  | true =>
                                    simp only [hInList, ↓reduceIte] at hext hlu
                                    cases hxSh : lookupShape sEnv xId with
                                    | none => simp [hxSh] at hext
                                    | some inDims =>
                                      cases hwLu : lookupCoreConst constEnv wId with
                                      | none => simp [hxSh, hwLu] at hext
                                      | some wPair =>
                                        rcases wPair with ⟨wShape, wWords⟩
                                        simp only [hxSh, hwLu] at hext
                                        cases hGeom : checkCoreConvGeom? inDims outDims kh kw sh sw pads groups with
                                        | none => simp [hGeom] at hext
                                        | some gTriple =>
                                          rcases gTriple with ⟨pt, pl, isDw⟩
                                          simp only [hGeom] at hext
                                          by_cases hwShEq : wShape = [outDims.c, if isDw then 1 else inDims.c, kh, kw]
                                          · have hwBneF : (wShape != [outDims.c, if isDw then 1 else inDims.c, kh, kw]) = false := by
                                              simp [bne, hwShEq]
                                            simp only [hwBneF, Bool.false_eq_true, ↓reduceIte] at hext
                                            cases hbLu : lookupCoreConst constEnv bId with
                                            | none => simp [hbLu] at hext
                                            | some bPair =>
                                              rcases bPair with ⟨bShape, bWords⟩
                                              simp only [hbLu] at hext
                                              by_cases hbShEq : bShape = [outDims.c]
                                              · have hbBneF : (bShape != [outDims.c]) = false := by simp [bne, hbShEq]
                                                simp only [hbBneF, Bool.false_eq_true, ↓reduceIte] at hext
                                                cases hEff : effectiveConvBias? outDims.c (some bWords) actDesc with
                                                | none => simp [hEff] at hext
                                                | some effBias? =>
                                                  simp only [hEff, Option.isSome_some, ↓reduceIte,
                                                    Option.some.injEq, Prod.mk.injEq] at hext
                                                  rcases hext with ⟨rfl, rfl, rfl, rfl⟩
                                                  obtain ⟨txVal, htxEnv, htxSh⟩ := htyped xId inDims hxSh
                                                  obtain ⟨_, twVal, htwEnv, htwSh, htwData⟩ := hctyped wId wShape wWords hwLu
                                                  obtain ⟨hbSz, tbVal, htbEnv, htbSh, htbData⟩ := hctyped bId bShape bWords hbLu
                                                  simp only [lookupAll, htxEnv, htwEnv, htbEnv] at hlu
                                                  cases hlu
                                                  have hinPos := lookupShape_pos hall hxSh
                                                  have hpX : parseDims4DList? [1, inDims.c, inDims.h, inDims.w] = some inDims :=
                                                    parseDims4DList_of_pos hinPos
                                                  have htwSh' : twVal.shape = [outDims.c, if isDw then 1 else inDims.c, kh, kw] :=
                                                    htwSh.trans hwShEq
                                                  cases tbVal with | mk tbSh tbData =>
                                                  dsimp only at htbSh htbData
                                                  have htbSh' : tbSh = [outDims.c] := htbSh.trans hbShEq
                                                  subst htbSh'
                                                  have hbSz' : bWords.size = outDims.c := by
                                                    rw [hbSz, hbShEq, shapeProd_1d_eq]
                                                  change coreFp16EvalCompute (.conv kh kw sh sw pads groups true act)
                                                    [txVal, twVal, ⟨[outDims.c], tbData⟩] [outTy] = some [tyVal] at hopEval
                                                  simp only [coreFp16EvalCompute, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                                    evalCoreConvVal, coreConvWBShapeOk, hBneFp16, htxSh, hpX, hdims, hact, hGeom,
                                                    htwSh', beq_self_eq_true, Bool.and_self, ↓reduceDIte, Option.map_some] at hopEval
                                                  rw [show (Array.ofFn (n := outDims.c) fun i =>
                                                      if hi : i.val < shapeProd [outDims.c] then
                                                        tbData ⟨i.val, hi⟩
                                                      else 0x0000) = bWords by
                                                    apply Array.ext
                                                    · simp [hbSz']
                                                    · intro i hi1 hi2
                                                      have hiLt : i < outDims.c := by simpa using hi1
                                                      have hiSh : i < shapeProd [outDims.c] := by
                                                        rw [shapeProd_1d_eq]; exact hiLt
                                                      simp only [Array.getElem_ofFn, hiSh, ↓reduceDIte]
                                                      rw [htbData ⟨i, hiSh⟩]
                                                      simp [Array.getD_eq_getD_getElem?, hi2]] at hopEval
                                                  simp only [hEff, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                                  refine finishSingle outDims (.neConv xId outId inDims outDims kh kw sh sw pt pl isDw wWords (some bWords) actDesc) houtPos htySh rfl ?_ ?_
                                                  · refine ⟨effBias?, hEff, txVal, tyVal, htxSh, htySh, ?_, ?_, fun ch r col => ?_⟩
                                                    · rw [hPresS xId inDims hxSh]; exact htxEnv
                                                    · simp [Env.set]
                                                    · subst hopEval
                                                      dsimp only [tensorValToTensor]
                                                      rw [tensorToTensorVal_data_flatIdx4D]
                                                      exact congrArg actDesc.eval (evalNeConvPixel_congr rfl
                                                        (fun ci hci tp htp _ => by
                                                          have hlt : (ch.val * (if isDw then 1 else inDims.c) + ci) * (kh * kw) + tp <
                                                              shapeProd [outDims.c, if isDw then 1 else inDims.c, kh, kw] :=
                                                            conv_weight_idx_lt ch.isLt hci htp
                                                          simp only [hlt, ↓reduceDIte, htwData])
                                                        (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ _ _ _ _ => rfl))
                                                  · intro v hv
                                                    simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                                    subst hv; simp [hxSh]
                                              · have hbBneT : (bShape != [outDims.c]) = true := by simp [bne, hbShEq]
                                                simp [hbBneT] at hext
                                          · have hwBneT : (wShape != [outDims.c, if isDw then 1 else inDims.c, kh, kw]) = true := by
                                              simp [bne, hwShEq]
                                            simp [hwBneT] at hext
                  | pool kind kh kw sh sw pad excl =>
                    simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · rename_i hdtype
                      have hfp16 : outTy.dtype = .fp16 := by
                        cases hd0 : outTy.dtype <;> first | rfl | (rw [hd0] at hdtype; simp [bne, BEq.beq, instBEqDType.beq] at hdtype)
                      have hBneFp16 : (outTy.dtype != .fp16) = false := by rw [hfp16]; rfl
                      cases hdims : parseDims4D? outTy.shape with
                      | none => simp [hdims] at hext
                      | some outDims =>
                        simp only [hdims] at hext
                        have ⟨houtSh, houtPos⟩ := parseDims4D_props hdims
                        have htySh : tyVal.shape = [1, outDims.c, outDims.h, outDims.w] := htyShRaw.trans houtSh
                        have hTyped' : CoreEnvTyped ((outId, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                          intro v d hlv; unfold lookupShape at hlv
                          by_cases heq : outId == v
                          · simp only [heq, ↓reduceIte, Option.some.injEq] at hlv; subst hlv
                            have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                            exact ⟨tyVal, by simp [Env.set], htySh⟩
                          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                            rw [hPresS v d hlv]; exact htyped v d hlv
                        have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                          rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                        have hall' : ∀ p ∈ (outId, outDims) :: sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w := by
                          intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                          · exact houtPos
                          · exact hall p hm'
                        cases hInList : nd.inputs.toList with
                        | nil => simp [hInList] at hext
                        | cons inId inRest =>
                          cases inRest with
                          | cons _ _ => simp [hInList] at hext
                          | nil =>
                            simp only [hInList] at hext hlu
                            cases hinSh : lookupShape sEnv inId with
                            | none => simp [hinSh] at hext
                            | some inDims =>
                              simp only [hinSh] at hext
                              obtain ⟨txVal, htxEnv, htxSh⟩ := htyped inId inDims hinSh
                              simp only [lookupAll, htxEnv] at hlu; cases hlu
                              have hinPos := lookupShape_pos hall hinSh
                              have hpX : parseDims4DList? [1, inDims.c, inDims.h, inDims.w] = some inDims :=
                                parseDims4DList_of_pos hinPos
                              cases hRes : Vane.Pool.resolvePoolBackend
                                { target := .h16, op := kind, dims := inDims,
                                  kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl } with
                              | error _ => rw [hRes] at hext; cases hext
                              | ok triple =>
                                rcases triple with ⟨backend, gh, gw⟩
                                rw [hRes] at hext; dsimp only at hext
                                split at hext
                                · rename_i hOutOk
                                  change coreFp16EvalCompute (.pool kind kh kw sh sw pad excl) [txVal] [outTy] = some [tyVal] at hopEval
                                  simp only [coreFp16EvalCompute, evalCorePoolVal, hBneFp16,
                                    Bool.false_eq_true, ↓reduceIte, htxSh, hpX, hdims, ↓reduceDIte,
                                    hRes, hOutOk] at hopEval
                                  cases backend with
                                  | peReduceGlobal =>
                                    cases kind <;> dsimp only at hext hopEval
                                    all_goals
                                      split at hext
                                      · rename_i hRedOk
                                        simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                        rcases hext with ⟨rfl, rfl, rfl, rfl⟩
                                        simp only [hRedOk, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                        refine finishSingle outDims _ houtPos htySh rfl ?_ ?_
                                        · refine ⟨txVal, tyVal, htxSh, htySh, ?_, ?_, fun ch r col => ?_⟩
                                          · rw [hPresS inId inDims hinSh]; exact htxEnv
                                          · simp [Env.set]
                                          · subst hopEval; exact tensorToTensorVal_data_flatIdx4D outDims _ ch r col
                                        · intro v hv; simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                          subst hv; simp [hinSh]
                                      · cases hext
                                  | pePool =>
                                    cases kind <;> dsimp only at hext hopEval
                                    all_goals
                                      split at hext
                                      · rename_i hPeOk
                                        simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                        rcases hext with ⟨rfl, rfl, rfl, rfl⟩
                                        simp only [hPeOk, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                        refine finishSingle outDims _ houtPos htySh rfl ?_ ?_
                                        · refine ⟨txVal, tyVal, htxSh, htySh, ?_, ?_, fun ch r col => ?_⟩
                                          · rw [hPresS inId inDims hinSh]; exact htxEnv
                                          · simp [Env.set]
                                          · subst hopEval; exact tensorToTensorVal_data_flatIdx4D outDims _ ch r col
                                        · intro v hv; simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                          subst hv; simp [hinSh]
                                      · cases hext
                                  | nePool =>
                                    cases kind <;> dsimp only at hext hopEval
                                    all_goals
                                      split at hext
                                      · rename_i hNeOk
                                        simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                        rcases hext with ⟨rfl, rfl, rfl, rfl⟩
                                        simp only [hNeOk, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                        refine finishSingle outDims _ houtPos htySh rfl ?_ ?_
                                        · refine ⟨txVal, tyVal, htxSh, htySh, ?_, ?_, fun ch r col => ?_⟩
                                          · rw [hPresS inId inDims hinSh]; exact htxEnv
                                          · simp [Env.set]
                                          · subst hopEval; exact tensorToTensorVal_data_flatIdx4D outDims _ ch r col
                                        · intro v hv; simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                          subst hv; simp [hinSh]
                                      · cases hext
                                · cases hext
                  | slice beg en st =>
                    simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · cases hdims : parseDims4D? outTy.shape with
                      | none => simp [hdims] at hext
                      | some outDims =>
                        simp only [hdims] at hext
                        have ⟨houtSh, houtPos⟩ := parseDims4D_props hdims
                        have htySh : tyVal.shape = [1, outDims.c, outDims.h, outDims.w] := htyShRaw.trans houtSh
                        have hTyped' : CoreEnvTyped ((outId, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                          intro v d hlv; unfold lookupShape at hlv
                          by_cases heq : outId == v
                          · simp only [heq, ↓reduceIte, Option.some.injEq] at hlv; subst hlv
                            have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                            exact ⟨tyVal, by simp [Env.set], htySh⟩
                          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                            rw [hPresS v d hlv]; exact htyped v d hlv
                        have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                          rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                        have hall' : ∀ p ∈ (outId, outDims) :: sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w := by
                          intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                          · exact houtPos
                          · exact hall p hm'
                        cases hInList : nd.inputs.toList with
                        | nil => simp [hInList] at hext
                        | cons inId inRest =>
                          cases inRest with
                          | cons _ _ => simp [hInList] at hext
                          | nil =>
                            simp only [hInList] at hext hlu
                            cases hinSh : lookupShape sEnv inId with
                            | none => simp [hinSh] at hext
                            | some inDims =>
                              simp only [hinSh] at hext
                              cases hBeg : beg.toList with
                              | nil => simp [hBeg] at hext
                              | cons b0 br1 =>
                                cases b0 with
                                | succ _ => simp [hBeg] at hext
                                | zero =>
                                  cases br1 with
                                  | nil => simp [hBeg] at hext
                                  | cons c0 br2 =>
                                    cases br2 with
                                    | nil => simp [hBeg] at hext
                                    | cons b2 br3 =>
                                      cases b2 with
                                      | succ _ => simp [hBeg] at hext
                                      | zero =>
                                        cases br3 with
                                        | nil => simp [hBeg] at hext
                                        | cons b3 br4 =>
                                          cases b3 with
                                          | succ _ => simp [hBeg] at hext
                                          | zero =>
                                            cases br4 with
                                            | cons _ _ => simp [hBeg] at hext
                                            | nil =>
                                              cases hEn : en.toList with
                                              | nil => simp [hBeg, hEn] at hext
                                              | cons e0 er1 =>
                                                cases e0 with
                                                | zero => simp [hBeg, hEn] at hext
                                                | succ e0' =>
                                                  cases e0' with
                                                  | succ _ => simp [hBeg, hEn] at hext
                                                  | zero =>
                                                    cases er1 with
                                                    | nil => simp [hBeg, hEn] at hext
                                                    | cons c1 er2 =>
                                                      cases er2 with
                                                      | nil => simp [hBeg, hEn] at hext
                                                      | cons h1 er3 =>
                                                        cases er3 with
                                                        | nil => simp [hBeg, hEn] at hext
                                                        | cons w1 er4 =>
                                                          cases er4 with
                                                          | cons _ _ => simp [hBeg, hEn] at hext
                                                          | nil =>
                                                            cases hSt : st.toList with
                                                            | nil => simp [hBeg, hEn, hSt] at hext
                                                            | cons s0 sr1 =>
                                                              cases s0 with
                                                              | zero => simp [hBeg, hEn, hSt] at hext
                                                              | succ s0' =>
                                                                cases s0' with
                                                                | succ _ => simp [hBeg, hEn, hSt] at hext
                                                                | zero =>
                                                                  cases sr1 with
                                                                  | nil => simp [hBeg, hEn, hSt] at hext
                                                                  | cons s1 sr2 =>
                                                                    cases s1 with
                                                                    | zero => simp [hBeg, hEn, hSt] at hext
                                                                    | succ s1' =>
                                                                      cases s1' with
                                                                      | succ _ => simp [hBeg, hEn, hSt] at hext
                                                                      | zero =>
                                                                        cases sr2 with
                                                                        | nil => simp [hBeg, hEn, hSt] at hext
                                                                        | cons s2 sr3 =>
                                                                          cases s2 with
                                                                          | zero => simp [hBeg, hEn, hSt] at hext
                                                                          | succ s2' =>
                                                                            cases s2' with
                                                                            | succ _ => simp [hBeg, hEn, hSt] at hext
                                                                            | zero =>
                                                                              cases sr3 with
                                                                              | nil => simp [hBeg, hEn, hSt] at hext
                                                                              | cons s3 sr4 =>
                                                                                cases s3 with
                                                                                | zero => simp [hBeg, hEn, hSt] at hext
                                                                                | succ s3' =>
                                                                                  cases s3' with
                                                                                  | succ _ => simp [hBeg, hEn, hSt] at hext
                                                                                  | zero =>
                                                                                    cases sr4 with
                                                                                    | cons _ _ => simp [hBeg, hEn, hSt] at hext
                                                                                    | nil =>
                                                                                      simp only [hBeg, hEn, hSt] at hext
                                                                                      split at hext
                                                                                      · rename_i hSlCond
                                                                                        simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                                                                        rcases hext with ⟨rfl, rfl, rfl, rfl⟩
                                                                                        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hSlCond
                                                                                        rcases hSlCond with ⟨⟨⟨⟨⟨⟨hh1, hw1⟩, hc01⟩, hc1Le⟩, hoc⟩, hoh⟩, how⟩
                                                                                        obtain ⟨txVal, htxEnv, htxSh⟩ := htyped inId inDims hinSh
                                                                                        simp only [lookupAll, htxEnv] at hlu; cases hlu
                                                                                        have hSlLaw := coreFp16Sem_viewLaw.slice_law (.slice beg en st) beg en st txVal outTy rfl
                                                                                        rw [hSlLaw] at hopEval
                                                                                        cases hEvSl : evalSlice beg en st txVal with
                                                                                        | none => simp [hEvSl] at hopEval
                                                                                        | some slVal =>
                                                                                          simp only [hEvSl, Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                                                                          subst hopEval
                                                                                          have hBegArr : beg = #[0, c0, 0, 0] := Array.toList_inj.mp hBeg
                                                                                          have hStArr : st = #[1, 1, 1, 1] := Array.toList_inj.mp hSt
                                                                                          unfold evalSlice at hEvSl
                                                                                          split at hEvSl
                                                                                          · dsimp only at hEvSl
                                                                                            split at hEvSl
                                                                                            · simp only [Option.some.injEq] at hEvSl
                                                                                              refine finishSingle outDims (.cSlice inId outId inDims outDims c0) houtPos htySh rfl ?_ ?_
                                                                                              · refine ⟨hoh, how, by omega, txVal, slVal, htxSh, htySh, ?_, ?_, fun ch r col => ?_⟩
                                                                                                · rw [hPresS inId inDims hinSh]; exact htxEnv
                                                                                                · simp [Env.set]
                                                                                                · subst hEvSl
                                                                                                  have hOutShSl : sliceShape txVal.shape beg en st = [1, outDims.c, outDims.h, outDims.w] := htySh
                                                                                                  dsimp only [tensorValToTensor]
                                                                                                  have hUnf : unflatten (sliceShape txVal.shape beg en st)
                                                                                                      (flatIdx4D outDims ch.val r.val col.val) = [0, ch.val, r.val, col.val] := by
                                                                                                    rw [hOutShSl]; exact unflatten_flatIdx4D outDims ch r col
                                                                                                  have hInCoords : (List.range txVal.shape.length).map
                                                                                                      (fun i => beg.getD i 0 + (unflatten (sliceShape txVal.shape beg en st)
                                                                                                        (flatIdx4D outDims ch.val r.val col.val)).getD i 0 * st.getD i 0) =
                                                                                                      [0, c0 + ch.val, r.val, col.val] := by
                                                                                                    rw [hUnf, htxSh, hBegArr, hStArr]
                                                                                                    simp [List.range, List.range.loop]
                                                                                                  have hFlat : flatIndex txVal.shape [0, c0 + ch.val, r.val, col.val] =
                                                                                                      flatIdx4D inDims (c0 + ch.val) r.val col.val := by
                                                                                                    rw [htxSh]; exact flatIndex_4d inDims (c0 + ch.val) r.val col.val
                                                                                                  have hFlt : flatIndex txVal.shape [0, c0 + ch.val, r.val, col.val] < shapeProd txVal.shape := by
                                                                                                    rw [hFlat, htxSh]
                                                                                                    exact flatIdx4D_lt inDims ⟨c0 + ch.val, by omega⟩ ⟨r.val, by omega⟩ ⟨col.val, by omega⟩
                                                                                                  simp only [hInCoords, hFlt, ↓reduceDIte]
                                                                                                  congr 1; apply Fin.ext; exact hFlat
                                                                                              · intro v hv; simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                                                                                subst hv; simp [hinSh]
                                                                                            · cases hEvSl
                                                                                          · cases hEvSl
                                                                                      · cases hext
                  | concat axis =>
                    simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · cases hdims : parseDims4D? outTy.shape with
                      | none => simp [hdims] at hext
                      | some outDims =>
                        simp only [hdims] at hext
                        have ⟨houtSh, houtPos⟩ := parseDims4D_props hdims
                        have htySh : tyVal.shape = [1, outDims.c, outDims.h, outDims.w] := htyShRaw.trans houtSh
                        have hTyped' : CoreEnvTyped ((outId, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                          intro v d hlv; unfold lookupShape at hlv
                          by_cases heq : outId == v
                          · simp only [heq, ↓reduceIte, Option.some.injEq] at hlv; subst hlv
                            have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                            exact ⟨tyVal, by simp [Env.set], htySh⟩
                          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                            rw [hPresS v d hlv]; exact htyped v d hlv
                        have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                          rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                        have hall' : ∀ p ∈ (outId, outDims) :: sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w := by
                          intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                          · exact houtPos
                          · exact hall p hm'
                        split at hext
                        · rename_i hAxSz
                          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hAxSz
                          rcases hAxSz with ⟨rfl, hSzGe2⟩
                          cases hInDs : lookupShapeList sEnv nd.inputs.toList with
                          | none => simp [hInDs] at hext
                          | some inDims =>
                            simp only [hInDs] at hext
                            split at hext
                            · rename_i hCatCond
                              simp only [Option.some.injEq, Prod.mk.injEq] at hext
                              rcases hext with ⟨rfl, rfl, rfl, rfl⟩
                              simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hCatCond
                              rcases hCatCond with ⟨hAllHW, hSumC⟩
                              obtain ⟨hMemIn, vals, ts, hLuVals, hCci, ⟨hLenV, hShV⟩, hCatLookup⟩ :=
                                lookupShapeList_props htyped hInDs
                              have hValsEq : inVals = vals := Option.some.inj (hlu.symm.trans hLuVals)
                              subst hValsEq
                              have hCatLaw := coreFp16Sem_viewLaw.concat_law (.concat 1) 1 inVals outTy rfl
                              rw [hCatLaw] at hopEval
                              cases hEvCat : evalConcat 1 inVals with
                              | none => simp [hEvCat] at hopEval
                              | some catVal =>
                                simp only [hEvCat, Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                subst hopEval
                                unfold evalConcat at hEvCat
                                cases hInValsCons : inVals with
                                | nil => simp [hInValsCons] at hEvCat
                                | cons v0 vsRest =>
                                  simp only [hInValsCons] at hEvCat
                                  split at hEvCat
                                  · cases hEvCat
                                  · split at hEvCat
                                    · cases hEvCat
                                    · split at hEvCat
                                      · simp only [Option.some.injEq] at hEvCat
                                        have hv0ShLen : v0.shape.length = 4 := by
                                          have h0 : 0 < inVals.length := by rw [hInValsCons]; simp
                                          have := hShV 0 h0 (by omega)
                                          simp only [hInValsCons, List.getElem_cons_zero] at this
                                          rw [this]; rfl
                                        refine finishSingle outDims (.cConcat nd.inputs.toList outId inDims outDims) houtPos htySh rfl ?_ ?_
                                        · refine ⟨catVal, htySh, ts, by simp [Env.set], ?_, fun ch r col => ?_⟩
                                          · exact coreConcatInputs_of_agree hCci fun v hv => by
                                              have hsome := hMemIn v hv
                                              cases hlv : lookupShape sEnv v with
                                              | none => simp [hlv] at hsome
                                              | some dv => exact hPresS v dv hlv
                                          · subst hEvCat
                                            have hOutShCat : ((List.range v0.shape.length).map fun i =>
                                                if i == 1 then (v0 :: vsRest).foldl (fun acc t => acc + t.shape.getD 1 0) 0
                                                else v0.shape.getD i 0) = [1, outDims.c, outDims.h, outDims.w] := by
                                              simpa [hInValsCons] using htySh
                                            dsimp only [tensorValToTensor]
                                            have hUnf : unflatten ((List.range v0.shape.length).map fun i =>
                                                if i == 1 then (v0 :: vsRest).foldl (fun acc t => acc + t.shape.getD 1 0) 0
                                                else v0.shape.getD i 0)
                                                (flatIdx4D outDims ch.val r.val col.val) = [0, ch.val, r.val, col.val] := by
                                              rw [hOutShCat]; exact unflatten_flatIdx4D outDims ch r col
                                            obtain ⟨srcT, localAx, hFlt, hCL, hEqPix⟩ :=
                                              hCatLookup outDims.h outDims.w ch.val r col hAllHW (by rw [hSumC]; exact ch.isLt)
                                            rw [hInValsCons] at hCL
                                            have hInCoords : (List.range v0.shape.length).map
                                                (fun i => if i == 1 then localAx
                                                  else (unflatten ((List.range v0.shape.length).map fun i =>
                                                    if i == 1 then (v0 :: vsRest).foldl (fun acc t => acc + t.shape.getD 1 0) 0
                                                    else v0.shape.getD i 0)
                                                    (flatIdx4D outDims ch.val r.val col.val)).getD i 0) =
                                                [0, localAx, r.val, col.val] := by
                                              rw [hUnf, hv0ShLen]; rfl
                                            have hAxCoord : (unflatten ((List.range v0.shape.length).map fun i =>
                                                if i == 1 then (v0 :: vsRest).foldl (fun acc t => acc + t.shape.getD 1 0) 0
                                                else v0.shape.getD i 0)
                                                (flatIdx4D outDims ch.val r.val col.val)).getD 1 0 = ch.val := by
                                              rw [hUnf]; rfl
                                            simp only [hAxCoord, hCL, hInCoords, hFlt, ↓reduceDIte]
                                            exact hEqPix
                                        · intro v hv; exact hMemIn v hv
                                      · cases hEvCat
                            · cases hext
                        · cases hext
                  | reduce op axes keepDims eps =>
                    simp only [hOp] at hext hopEval
                    by_cases hdtype : (outTy.dtype != .fp16) = true
                    · rw [ite_eq_left_of_eq_true (h := eq_true hdtype)] at hext; cases hext
                    · rw [ite_eq_right_of_eq_false (h := eq_false hdtype)] at hext
                      have hfp16 : outTy.dtype = .fp16 := by
                        cases hd0 : outTy.dtype <;> first | rfl | (rw [hd0] at hdtype; simp [bne, BEq.beq, instBEqDType.beq] at hdtype)
                      have hBneFp16 : (outTy.dtype != .fp16) = false := by rw [hfp16]; rfl
                      cases hdims : parseDims4D? outTy.shape with
                      | none => simp [hdims] at hext
                      | some outDims =>
                        simp only [hdims] at hext
                        have ⟨houtSh, houtPos⟩ := parseDims4D_props hdims
                        have htySh : tyVal.shape = [1, outDims.c, outDims.h, outDims.w] := htyShRaw.trans houtSh
                        have hShapeLt' : ∀ p ∈ (outId, outDims) :: sEnv, p.1 < synthBase := by
                          intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                          · exact hOutLt
                          · exact hShapeLt p hm'
                        have hall' : ∀ p ∈ (outId, outDims) :: sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w := by
                          intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                          · exact houtPos
                          · exact hall p hm'
                        have hTyped' : CoreEnvTyped ((outId, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                          intro v d hlv; unfold lookupShape at hlv
                          by_cases heq : outId == v
                          · simp only [heq, ↓reduceIte, Option.some.injEq] at hlv; subst hlv
                            have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                            exact ⟨tyVal, by simp [Env.set], htySh⟩
                          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                            rw [hPresS v d hlv]; exact htyped v d hlv
                        have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                          rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                        cases hKeep : keepDims with
                        | false => simp [hKeep] at hext
                        | true =>
                          simp only [hKeep, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hext hopEval
                          cases hInList : nd.inputs.toList with
                          | nil => simp [hInList] at hext
                          | cons inId inRest =>
                            cases inRest with
                            | cons _ _ => simp [hInList] at hext
                            | nil =>
                              cases hAx : parseCoreReduceAxes? axes with
                              | none => simp [hInList, hAx] at hext
                              | some axTriple =>
                                rcases axTriple with ⟨rc, rh, rw⟩
                                simp only [hInList, hAx] at hext hlu
                                cases hinSh : lookupShape sEnv inId with
                                | none => simp [hinSh] at hext
                                | some inDims =>
                                  simp only [hinSh] at hext
                                  obtain ⟨txVal, htxEnv, htxSh⟩ := htyped inId inDims hinSh
                                  simp only [lookupAll, htxEnv] at hlu; cases hlu
                                  have hinPos := lookupShape_pos hall hinSh
                                  have hInLt : inId < synthBase := hLookupLt inId inDims hinSh
                                  have hpX : parseDims4DList? txVal.shape = some inDims := by
                                    rw [htxSh]; exact parseDims4DList_of_pos hinPos
                                  change coreFp16EvalCompute (.reduce op axes true eps) [txVal] [outTy] = some [tyVal] at hopEval
                                  simp only [coreFp16EvalCompute, evalCoreReduceVal, Bool.not_true, hBneFp16,
                                    Bool.or_self, Bool.false_eq_true, ↓reduceIte, hpX, hdims, hAx] at hopEval
                                  rw [dite_eq_left_of_eq_true (eq_true htxSh)] at hopEval
                                  unfold evalCoreReduceTensor? at hopEval
                                  by_cases hBadOut : (outDims.c != (if rc then 1 else inDims.c) ||
                                      outDims.h != (if rh then 1 else inDims.h) ||
                                      outDims.w != (if rw then 1 else inDims.w)) = true
                                  · simp [hBadOut] at hext
                                  · simp only [hBadOut, Bool.false_eq_true, ↓reduceIte] at hext hopEval
                                    by_cases hPePath : (rw || inDims.w == 1) = true
                                    · simp only [hPePath, ↓reduceIte] at hext hopEval
                                      by_cases hPeOk : (decide (inDims.c ≤ 65535) && decide (inDims.h ≤ 65535) &&
                                          decide (inDims.w ≤ 65535) && (!op.usesEps ||
                                            (f16IsFinite eps && !((eps &&& 0x8000) != 0 && (eps &&& 0x7fff) != 0)))) = true
                                      · simp only [hPeOk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hext
                                        rcases hext with ⟨rfl, rfl, rfl, rfl⟩
                                        simp only [hPeOk, ↓reduceIte, Option.map_some, Option.some.injEq,
                                          List.cons.injEq, and_true] at hopEval
                                        refine finishSingle outDims _ houtPos htySh rfl ?_ ?_
                                        · refine ⟨txVal, tyVal, htxSh, htySh, ?_, ?_, fun ch r col => ?_⟩
                                          · rw [hPresS inId inDims hinSh]; exact htxEnv
                                          · simp [Env.set]
                                          · subst hopEval; exact tensorToTensorVal_data_flatIdx4D outDims _ ch r col
                                        · intro v hv; simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                          rw [hv]; simp [hinSh]
                                      · rw [ite_eq_right_of_eq_false (h := eq_false hPeOk)] at hext; cases hext
                                    · simp only [hPePath, Bool.false_eq_true, ↓reduceIte] at hext hopEval
                                      by_cases hNeC : (rc && !rh && !rw && decide (inDims.w > 1)) = true
                                      · simp only [hNeC, ↓reduceIte] at hext hopEval
                                        by_cases hSup : op.isNeChannelSupported = true
                                        · simp only [hSup, ↓reduceIte] at hext hopEval
                                          have finishNeChan : ∀ (nKind : NeChannelReduceKind),
                                              (if inDims.c ≤ 65535 then
                                                some ([DagAneNode.neChannelReduce inId outId inDims outDims nKind],
                                                  (outId, outDims) :: sEnv, constEnv, nextSynthId)
                                               else none) = some (cNodes1, sEnv', constEnv', nextSynthId') →
                                              Option.map (fun outT => [tensorToTensorVal outDims outT])
                                                (if inDims.c ≤ 65535 then
                                                  some (fun _ r col =>
                                                    evalNeChannelReducePixel inDims.c nKind
                                                      (fun ch y x =>
                                                        if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
                                                          tensorValToTensor inDims txVal htxSh ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
                                                        else 0x0000)
                                                      r.val col.val)
                                                 else none) = some [tyVal] →
                                              ∃ cEnvExt' : Env UInt16,
                                                nextSynthId ≤ nextSynthId' ∧
                                                (∀ p ∈ sEnv', p.1 < synthBase) ∧
                                                (∀ p ∈ sEnv', 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w) ∧
                                                CoreEnvTyped sEnv' (bindOutputs cEnv [(outId, outTy)] [tyVal]) ∧
                                                CoreConstEnvTyped constEnv' (bindOutputs cEnv [(outId, outTy)] [tyVal]) ∧
                                                (∀ v < synthBase, cEnvExt' v = bindOutputs cEnv [(outId, outTy)] [tyVal] v) ∧
                                                (∀ v d, lookupShape sEnv v = some d → bindOutputs cEnv [(outId, outTy)] [tyVal] v = cEnv v) ∧
                                                (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
                                                (∀ v d, lookupShape sEnv v = some d → lookupShape sEnv' v = some d) ∧
                                                (∀ cn ∈ cNodes1,
                                                  CoreNodeSatisfied cEnvExt' cn ∧
                                                  cn.outId < nextSynthId' ∧
                                                  (cn.outId < synthBase → (lookupShape sEnv' cn.outId).isSome = true) ∧
                                                  (∀ v ∈ cn.inIds, v < nextSynthId' ∧ (v < synthBase → (lookupShape sEnv' v).isSome = true))) := by
                                            intro nKind hextN hopN
                                            by_cases hcLim : inDims.c ≤ 65535
                                            · simp only [hcLim, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hextN
                                              rcases hextN with ⟨rfl, rfl, rfl, rfl⟩
                                              simp only [hcLim, ↓reduceIte, Option.map_some, Option.some.injEq,
                                                List.cons.injEq, and_true] at hopN
                                              refine finishSingle outDims (.neChannelReduce inId outId inDims outDims nKind) houtPos htySh rfl ?_ ?_
                                              · refine ⟨txVal, tyVal, htxSh, htySh, ?_, ?_, fun ch r col => ?_⟩
                                                · rw [hPresS inId inDims hinSh]; exact htxEnv
                                                · simp [Env.set]
                                                · subst hopN; exact tensorToTensorVal_data_flatIdx4D outDims _ ch r col
                                              · intro v hv; simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                                rw [hv]; simp [hinSh]
                                            · simp [hcLim] at hextN
                                          cases op with
                                          | max => exact finishNeChan .max hext hopEval
                                          | min => exact finishNeChan .min hext hopEval
                                          | sum => exact finishNeChan (.sum 0x3c00) hext hopEval
                                          | mean =>
                                            by_cases hcMean : inDims.c ≤ 16384
                                            · simp only [hcMean, ↓reduceIte] at hext hopEval
                                              exact finishNeChan (.sum (invF16 inDims.c)) hext hopEval
                                            · simp [hcMean] at hext
                                          | l1 | sumSquare | l2 | invSum | rsqrtSumSquare | rsqrtMeanSquare =>
                                            simp [Pool.ReduceOp.isNeChannelSupported] at hSup
                                        · simp only [hSup, Bool.false_eq_true, ↓reduceIte] at hext hopEval
                                          by_cases hcLim : inDims.c ≤ 65535
                                          · simp only [hcLim, ↓reduceIte] at hext hopEval
                                            have hTxExt1 : Env.set cEnvExt outId tyVal inId = some txVal := by
                                              rw [hExtAgree1 inId hInLt, hPresS inId inDims hinSh]; exact htxEnv
                                            have hNeLt : ∀ {a b : ValueId}, a < b → (a == b) = false :=
                                              fun h => beq_false_of_ne (Nat.ne_of_lt h)
                                            have hBaseLt1 : synthBase < nextSynthId + 1 :=
                                              Nat.lt_succ_of_le hBaseLe
                                            have hBaseLt2 : synthBase < nextSynthId + 2 :=
                                              Nat.lt_trans hBaseLt1 (Nat.lt_succ_self _)
                                            have hBaseLt3 : synthBase < nextSynthId + 3 :=
                                              Nat.lt_trans hBaseLt2 (Nat.lt_succ_self _)
                                            have hInLt0 : inId < nextSynthId := Nat.lt_of_lt_of_le hInLt hBaseLe
                                            have hInLt1 : inId < nextSynthId + 1 := Nat.lt_trans hInLt0 (Nat.lt_succ_self _)
                                            have hInLt2 : inId < nextSynthId + 2 := Nat.lt_trans hInLt1 (Nat.lt_succ_self _)
                                            have hInLt3 : inId < nextSynthId + 3 := Nat.lt_trans hInLt2 (Nat.lt_succ_self _)
                                            have hOutLt0 : outId < nextSynthId := Nat.lt_of_lt_of_le hOutLt hBaseLe
                                            have hOutLt1 : outId < nextSynthId + 1 := Nat.lt_trans hOutLt0 (Nat.lt_succ_self _)
                                            have hOutLt2 : outId < nextSynthId + 2 := Nat.lt_trans hOutLt1 (Nat.lt_succ_self _)
                                            have hOutLt3 : outId < nextSynthId + 3 := Nat.lt_trans hOutLt2 (Nat.lt_succ_self _)
                                            have hLt01 : nextSynthId < nextSynthId + 1 := Nat.lt_succ_self _
                                            have hLt12 : nextSynthId + 1 < nextSynthId + 2 := Nat.lt_succ_self _
                                            have hLt23 : nextSynthId + 2 < nextSynthId + 3 := Nat.lt_succ_self _
                                            have hLt02 : nextSynthId < nextSynthId + 2 := Nat.lt_trans hLt01 hLt12
                                            have hLt03 : nextSynthId < nextSynthId + 3 := Nat.lt_trans hLt02 hLt23
                                            have hLt13 : nextSynthId + 1 < nextSynthId + 3 := Nat.lt_trans hLt12 hLt23
                                            have hGe0 : synthBase ≤ nextSynthId := hBaseLe
                                            have hGe1 : synthBase ≤ nextSynthId + 1 := Nat.le_trans hBaseLe (Nat.le_succ _)
                                            have hGe2 : synthBase ≤ nextSynthId + 2 := Nat.le_trans hGe1 (Nat.le_succ _)
                                            let tx := tensorValToTensor inDims txVal htxSh
                                            let tSq : Tensor UInt16 inDims := fun ch r col => evalDagUnaryOp .peSquare (tx ch r col)
                                            let tvSq := tensorToTensorVal inDims tSq
                                            let envBase := Env.set cEnvExt outId tyVal
                                            have finishRsqrt : ∀ (rKind : NeChannelReduceKind),
                                                (match extractNeActOp? (.lut (.rsqrt 0.0)) with
                                                 | none => none
                                                 | some actOp =>
                                                   let vSq := nextSynthId
                                                   let vRd := nextSynthId + 1
                                                   if (eps &&& 0x7fff) == 0 then
                                                     some ([.unary inId vSq inDims .peSquare,
                                                            .neChannelReduce vSq vRd inDims outDims rKind,
                                                            .unary vRd outId outDims (.neAct actOp)],
                                                           (outId, outDims) :: sEnv, constEnv, nextSynthId + 2)
                                                   else
                                                     let vPre := nextSynthId + 2
                                                     some ([.unary inId vSq inDims .peSquare,
                                                            .neChannelReduce vSq vRd inDims outDims rKind,
                                                            .unary vRd vPre outDims (.peChain none (some eps) none),
                                                            .unary vPre outId outDims (.neAct actOp)],
                                                           (outId, outDims) :: sEnv, constEnv, nextSynthId + 3)) =
                                                  some (cNodes1, sEnv', constEnv', nextSynthId') →
                                                Option.map (fun outT => [tensorToTensorVal outDims outT])
                                                  (match extractNeActOp? (.lut (.rsqrt 0.0)) with
                                                   | none => none
                                                   | some actOp =>
                                                     let readSq (ch y x : Nat) : UInt16 :=
                                                       if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
                                                         tSq ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
                                                       else 0x0000
                                                     let tRd : Tensor UInt16 outDims := fun _ r col =>
                                                       evalNeChannelReducePixel inDims.c rKind readSq r.val col.val
                                                     let tPre : Tensor UInt16 outDims :=
                                                       if (eps &&& 0x7fff) == 0 then tRd
                                                       else fun ch r col => evalDagUnaryOp (.peChain none (some eps) none) (tRd ch r col)
                                                     some (fun ch r col => evalDagUnaryOp (.neAct actOp) (tPre ch r col))) =
                                                  some [tyVal] →
                                                ∃ cEnvExt' : Env UInt16,
                                                  nextSynthId ≤ nextSynthId' ∧
                                                  (∀ p ∈ sEnv', p.1 < synthBase) ∧
                                                  (∀ p ∈ sEnv', 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w) ∧
                                                  CoreEnvTyped sEnv' (bindOutputs cEnv [(outId, outTy)] [tyVal]) ∧
                                                  CoreConstEnvTyped constEnv' (bindOutputs cEnv [(outId, outTy)] [tyVal]) ∧
                                                  (∀ v < synthBase, cEnvExt' v = bindOutputs cEnv [(outId, outTy)] [tyVal] v) ∧
                                                  (∀ v d, lookupShape sEnv v = some d → bindOutputs cEnv [(outId, outTy)] [tyVal] v = cEnv v) ∧
                                                  (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
                                                  (∀ v d, lookupShape sEnv v = some d → lookupShape sEnv' v = some d) ∧
                                                  (∀ cn ∈ cNodes1,
                                                    CoreNodeSatisfied cEnvExt' cn ∧
                                                    cn.outId < nextSynthId' ∧
                                                    (cn.outId < synthBase → (lookupShape sEnv' cn.outId).isSome = true) ∧
                                                    (∀ v ∈ cn.inIds, v < nextSynthId' ∧ (v < synthBase → (lookupShape sEnv' v).isSome = true))) := by
                                              intro rKind hextR hopR
                                              cases hAct : extractNeActOp? (.lut (.rsqrt 0.0)) with
                                              | none => simp [hAct] at hextR
                                              | some actOp =>
                                                simp only [hAct] at hextR hopR
                                                let readSq (ch y x : Nat) : UInt16 :=
                                                  if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
                                                    tSq ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
                                                  else 0x0000
                                                let tRd : Tensor UInt16 outDims := fun _ r col =>
                                                  evalNeChannelReducePixel inDims.c rKind readSq r.val col.val
                                                let tvRd := tensorToTensorVal outDims tRd
                                                by_cases hEps0 : ((eps &&& 0x7fff) == 0) = true
                                                · simp only [hEps0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hextR
                                                  rcases hextR with ⟨rfl, rfl, rfl, rfl⟩
                                                  simp only [hEps0, ↓reduceIte, Option.map_some, Option.some.injEq,
                                                    List.cons.injEq, and_true] at hopR
                                                  let cEnvExt' := Env.set (Env.set envBase nextSynthId tvSq) (nextSynthId + 1) tvRd
                                                  refine ⟨cEnvExt', Nat.le_add_right _ _, hShapeLt', hall', hTyped', hCTyped',
                                                    (fun v hv => by
                                                      simp only [cEnvExt', Env.set,
                                                        hNeLt (Nat.lt_of_lt_of_le hv hGe1),
                                                        hNeLt (Nat.lt_of_lt_of_le hv hGe0), Bool.false_eq_true, ↓reduceIte]
                                                      exact hExtAgree1 v hv),
                                                    hPresS,
                                                    (fun v hlo hhi => by
                                                      simp only [cEnvExt', Env.set,
                                                        hNeLt (Nat.lt_trans hhi hLt01), hNeLt hhi, Bool.false_eq_true, ↓reduceIte]
                                                      exact hPresSynth1 v hlo hhi),
                                                    hPresShape outDims, ?_⟩
                                                  intro cn0 hm
                                                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                                                  rcases hm with rfl | rfl | rfl
                                                  · refine ⟨⟨txVal, tvSq, htxSh, rfl, ?_, ?_, fun ch r col => by
                                                        rw [tensorValToTensor_tensorToTensorVal]⟩,
                                                      hLt02, fun hc => absurd hc (Nat.not_lt_of_ge hGe0), fun v hv => by
                                                        simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                        exact ⟨hInLt2, fun _ => by rw [hPresShape outDims inId inDims hinSh]; rfl⟩⟩
                                                    · simp only [cEnvExt', Env.set, hNeLt hInLt1, hNeLt hInLt0, Bool.false_eq_true, ↓reduceIte]; exact hTxExt1
                                                    · simp only [cEnvExt', Env.set, hNeLt hLt01, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                                  · refine ⟨⟨tvSq, tvRd, rfl, rfl, ?_, ?_, fun ch r col => by
                                                        dsimp only [tvSq, tvRd]
                                                        simp only [tensorValToTensor_tensorToTensorVal, tRd, readSq]⟩,
                                                      hLt12, fun hc => absurd hc (Nat.not_lt_of_ge hGe1), fun v hv => by
                                                        simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                        exact ⟨hLt02, fun hc => absurd hc (Nat.not_lt_of_ge hGe0)⟩⟩
                                                    · simp only [cEnvExt', Env.set, hNeLt hLt01, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                                    · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                                  · refine ⟨⟨tvRd, tyVal, rfl, htySh, ?_, ?_, fun ch r col => by
                                                        subst hopR
                                                        rw [tensorValToTensor_tensorToTensorVal, tensorValToTensor_tensorToTensorVal]⟩,
                                                      hOutLt2, fun _ => by simp [DagAneNode.outId, lookupShape], fun v hv => by
                                                        simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                        exact ⟨hLt12, fun hc => absurd hc (Nat.not_lt_of_ge hGe1)⟩⟩
                                                    · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                                    · simp only [cEnvExt', envBase, Env.set, hNeLt hOutLt1, hNeLt hOutLt0, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                                · simp only [hEps0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hextR
                                                  rcases hextR with ⟨rfl, rfl, rfl, rfl⟩
                                                  simp only [hEps0, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq,
                                                    List.cons.injEq, and_true] at hopR
                                                  let tPre : Tensor UInt16 outDims := fun ch r col =>
                                                    evalDagUnaryOp (.peChain none (some eps) none) (tRd ch r col)
                                                  let tvPre := tensorToTensorVal outDims tPre
                                                  let cEnvExt' := Env.set (Env.set (Env.set envBase nextSynthId tvSq) (nextSynthId + 1) tvRd) (nextSynthId + 2) tvPre
                                                  refine ⟨cEnvExt', Nat.le_add_right _ _, hShapeLt', hall', hTyped', hCTyped',
                                                    (fun v hv => by
                                                      simp only [cEnvExt', Env.set,
                                                        hNeLt (Nat.lt_of_lt_of_le hv hGe2),
                                                        hNeLt (Nat.lt_of_lt_of_le hv hGe1),
                                                        hNeLt (Nat.lt_of_lt_of_le hv hGe0), Bool.false_eq_true, ↓reduceIte]
                                                      exact hExtAgree1 v hv),
                                                    hPresS,
                                                    (fun v hlo hhi => by
                                                      simp only [cEnvExt', Env.set,
                                                        hNeLt (Nat.lt_trans hhi hLt02),
                                                        hNeLt (Nat.lt_trans hhi hLt01), hNeLt hhi, Bool.false_eq_true, ↓reduceIte]
                                                      exact hPresSynth1 v hlo hhi),
                                                    hPresShape outDims, ?_⟩
                                                  intro cn0 hm
                                                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                                                  rcases hm with rfl | rfl | rfl | rfl
                                                  · refine ⟨⟨txVal, tvSq, htxSh, rfl, ?_, ?_, fun ch r col => by
                                                        rw [tensorValToTensor_tensorToTensorVal]⟩,
                                                      hLt03, fun hc => absurd hc (Nat.not_lt_of_ge hGe0), fun v hv => by
                                                        simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                        exact ⟨hInLt3, fun _ => by rw [hPresShape outDims inId inDims hinSh]; rfl⟩⟩
                                                    · simp only [cEnvExt', Env.set, hNeLt hInLt2, hNeLt hInLt1, hNeLt hInLt0, Bool.false_eq_true, ↓reduceIte]; exact hTxExt1
                                                    · simp only [cEnvExt', Env.set, hNeLt hLt02, hNeLt hLt01, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                                  · refine ⟨⟨tvSq, tvRd, rfl, rfl, ?_, ?_, fun ch r col => by
                                                        dsimp only [tvSq, tvRd]
                                                        simp only [tensorValToTensor_tensorToTensorVal, tRd, readSq]⟩,
                                                      hLt13, fun hc => absurd hc (Nat.not_lt_of_ge hGe1), fun v hv => by
                                                        simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                        exact ⟨hLt03, fun hc => absurd hc (Nat.not_lt_of_ge hGe0)⟩⟩
                                                    · simp only [cEnvExt', Env.set, hNeLt hLt02, hNeLt hLt01, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                                    · simp only [cEnvExt', Env.set, hNeLt hLt12, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                                  · refine ⟨⟨tvRd, tvPre, rfl, rfl, ?_, ?_, fun ch r col => by
                                                        rw [tensorValToTensor_tensorToTensorVal, tensorValToTensor_tensorToTensorVal]⟩,
                                                      hLt23, fun hc => absurd hc (Nat.not_lt_of_ge hGe2), fun v hv => by
                                                        simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                        exact ⟨hLt13, fun hc => absurd hc (Nat.not_lt_of_ge hGe1)⟩⟩
                                                    · simp only [cEnvExt', Env.set, hNeLt hLt12, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                                    · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                                  · refine ⟨⟨tvPre, tyVal, rfl, htySh, ?_, ?_, fun ch r col => by
                                                        subst hopR
                                                        rw [tensorValToTensor_tensorToTensorVal, tensorValToTensor_tensorToTensorVal]⟩,
                                                      hOutLt3, fun _ => by simp [DagAneNode.outId, lookupShape], fun v hv => by
                                                        simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                        exact ⟨hLt23, fun hc => absurd hc (Nat.not_lt_of_ge hGe2)⟩⟩
                                                    · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                                    · simp only [cEnvExt', envBase, Env.set, hNeLt hOutLt2, hNeLt hOutLt1, hNeLt hOutLt0, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                            cases op with
                                            | rsqrtMeanSquare =>
                                              have hEqRM : (Pool.ReduceOp.rsqrtMeanSquare == Pool.ReduceOp.rsqrtMeanSquare) = true := rfl
                                              simp only [hEqRM, ↓reduceIte] at hext hopEval
                                              by_cases hBadR : (!(f16IsFinite eps && !((eps &&& 0x8000) != 0 && (eps &&& 0x7fff) != 0)) ||
                                                  (true && decide (inDims.c > 16384))) = true
                                              · rw [ite_eq_left_of_eq_true (h := eq_true hBadR)] at hext; cases hext
                                              · rw [ite_eq_right_of_eq_false (h := eq_false hBadR)] at hext hopEval
                                                exact finishRsqrt (.sum (invF16 inDims.c)) hext hopEval
                                            | rsqrtSumSquare =>
                                              have hNeRS : (Pool.ReduceOp.rsqrtSumSquare == Pool.ReduceOp.rsqrtMeanSquare) = false := rfl
                                              simp only [hNeRS, Bool.false_eq_true, ↓reduceIte] at hext hopEval
                                              by_cases hBadR : (!(f16IsFinite eps && !((eps &&& 0x8000) != 0 && (eps &&& 0x7fff) != 0)) ||
                                                  (false && decide (inDims.c > 16384))) = true
                                              · rw [ite_eq_left_of_eq_true (h := eq_true hBadR)] at hext; cases hext
                                              · rw [ite_eq_right_of_eq_false (h := eq_false hBadR)] at hext hopEval
                                                exact finishRsqrt (.sum 0x3c00) hext hopEval
                                            | sumSquare =>
                                              simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                              rcases hext with ⟨rfl, rfl, rfl, rfl⟩
                                              simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                              let cEnvExt' := Env.set envBase nextSynthId tvSq
                                              refine ⟨cEnvExt', Nat.le_succ _, hShapeLt', hall', hTyped', hCTyped',
                                                (fun v hv => by
                                                  simp only [cEnvExt', Env.set,
                                                    hNeLt (Nat.lt_of_lt_of_le hv hBaseLe), Bool.false_eq_true, ↓reduceIte]
                                                  exact hExtAgree1 v hv),
                                                hPresS,
                                                (fun v hlo hhi => by
                                                  simp only [cEnvExt', Env.set, hNeLt hhi, Bool.false_eq_true, ↓reduceIte]
                                                  exact hPresSynth1 v hlo hhi),
                                                hPresShape outDims, ?_⟩
                                              intro cn0 hm
                                              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                                              rcases hm with rfl | rfl
                                              · refine ⟨⟨txVal, tvSq, htxSh, rfl, ?_, ?_, fun ch r col => by
                                                    rw [tensorValToTensor_tensorToTensorVal]⟩,
                                                  hLt01, fun hc => absurd hc (Nat.not_lt_of_ge hGe0), fun v hv => by
                                                    simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                    exact ⟨hInLt1, fun _ => by rw [hPresShape outDims inId inDims hinSh]; rfl⟩⟩
                                                · simp only [cEnvExt', Env.set, hNeLt hInLt0, Bool.false_eq_true, ↓reduceIte]; exact hTxExt1
                                                · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                              · refine ⟨⟨tvSq, tyVal, rfl, htySh, ?_, ?_, fun ch r col => by
                                                    subst hopEval
                                                    dsimp only [tvSq]
                                                    simp only [tensorValToTensor_tensorToTensorVal]
                                                    rfl⟩,
                                                  hOutLt1, fun _ => by simp [DagAneNode.outId, lookupShape], fun v hv => by
                                                    simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                    exact ⟨hLt01, fun hc => absurd hc (Nat.not_lt_of_ge hGe0)⟩⟩
                                                · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                                · simp only [cEnvExt', envBase, Env.set, hNeLt hOutLt0, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                            | l2 =>
                                              cases hAct : extractNeActOp? (.lut .sqrt) with
                                              | none => simp [hAct] at hext
                                              | some actOp =>
                                                simp only [hAct, Option.some.injEq, Prod.mk.injEq] at hext
                                                rcases hext with ⟨rfl, rfl, rfl, rfl⟩
                                                simp only [hAct, Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                                let readSq (ch y x : Nat) : UInt16 :=
                                                  if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
                                                    tSq ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
                                                  else 0x0000
                                                let tRd : Tensor UInt16 outDims := fun _ r col =>
                                                  evalNeChannelReducePixel inDims.c (.sum 0x3c00) readSq r.val col.val
                                                let tvRd := tensorToTensorVal outDims tRd
                                                let cEnvExt' := Env.set (Env.set envBase nextSynthId tvSq) (nextSynthId + 1) tvRd
                                                refine ⟨cEnvExt', Nat.le_add_right _ _, hShapeLt', hall', hTyped', hCTyped',
                                                  (fun v hv => by
                                                    simp only [cEnvExt', Env.set,
                                                      hNeLt (Nat.lt_of_lt_of_le hv hGe1),
                                                      hNeLt (Nat.lt_of_lt_of_le hv hGe0), Bool.false_eq_true, ↓reduceIte]
                                                    exact hExtAgree1 v hv),
                                                  hPresS,
                                                  (fun v hlo hhi => by
                                                    simp only [cEnvExt', Env.set,
                                                      hNeLt (Nat.lt_trans hhi hLt01), hNeLt hhi, Bool.false_eq_true, ↓reduceIte]
                                                    exact hPresSynth1 v hlo hhi),
                                                  hPresShape outDims, ?_⟩
                                                intro cn0 hm
                                                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                                                rcases hm with rfl | rfl | rfl
                                                · refine ⟨⟨txVal, tvSq, htxSh, rfl, ?_, ?_, fun ch r col => by
                                                      rw [tensorValToTensor_tensorToTensorVal]⟩,
                                                    hLt02, fun hc => absurd hc (Nat.not_lt_of_ge hGe0), fun v hv => by
                                                      simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                      exact ⟨hInLt2, fun _ => by rw [hPresShape outDims inId inDims hinSh]; rfl⟩⟩
                                                  · simp only [cEnvExt', Env.set, hNeLt hInLt1, hNeLt hInLt0, Bool.false_eq_true, ↓reduceIte]; exact hTxExt1
                                                  · simp only [cEnvExt', Env.set, hNeLt hLt01, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                                · refine ⟨⟨tvSq, tvRd, rfl, rfl, ?_, ?_, fun ch r col => by
                                                      dsimp only [tvSq, tvRd]
                                                      simp only [tensorValToTensor_tensorToTensorVal, tRd, readSq]⟩,
                                                    hLt12, fun hc => absurd hc (Nat.not_lt_of_ge hGe1), fun v hv => by
                                                      simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                      exact ⟨hLt02, fun hc => absurd hc (Nat.not_lt_of_ge hGe0)⟩⟩
                                                  · simp only [cEnvExt', Env.set, hNeLt hLt01, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                                  · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                                · refine ⟨⟨tvRd, tyVal, rfl, htySh, ?_, ?_, fun ch r col => by
                                                      subst hopEval
                                                      rw [tensorValToTensor_tensorToTensorVal, tensorValToTensor_tensorToTensorVal]⟩,
                                                    hOutLt2, fun _ => by simp [DagAneNode.outId, lookupShape], fun v hv => by
                                                      simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                      exact ⟨hLt12, fun hc => absurd hc (Nat.not_lt_of_ge hGe1)⟩⟩
                                                  · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                                  · simp only [cEnvExt', envBase, Env.set, hNeLt hOutLt1, hNeLt hOutLt0, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                            | invSum =>
                                              cases hAct : extractNeActOp? (.lut .inverse) with
                                              | none => simp [hAct] at hext
                                              | some actOp =>
                                                simp only [hAct, Option.some.injEq, Prod.mk.injEq] at hext
                                                rcases hext with ⟨rfl, rfl, rfl, rfl⟩
                                                simp only [hAct, Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                                let readIn (ch y x : Nat) : UInt16 :=
                                                  if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
                                                    tx ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
                                                  else 0x0000
                                                let tRd : Tensor UInt16 outDims := fun _ r col =>
                                                  evalNeChannelReducePixel inDims.c (.sum 0x3c00) readIn r.val col.val
                                                let tvRd := tensorToTensorVal outDims tRd
                                                let cEnvExt' := Env.set envBase nextSynthId tvRd
                                                refine ⟨cEnvExt', Nat.le_succ _, hShapeLt', hall', hTyped', hCTyped',
                                                  (fun v hv => by
                                                    simp only [cEnvExt', Env.set,
                                                      hNeLt (Nat.lt_of_lt_of_le hv hGe0), Bool.false_eq_true, ↓reduceIte]
                                                    exact hExtAgree1 v hv),
                                                  hPresS,
                                                  (fun v hlo hhi => by
                                                    simp only [cEnvExt', Env.set, hNeLt hhi, Bool.false_eq_true, ↓reduceIte]
                                                    exact hPresSynth1 v hlo hhi),
                                                  hPresShape outDims, ?_⟩
                                                intro cn0 hm
                                                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                                                rcases hm with rfl | rfl
                                                · refine ⟨⟨txVal, tvRd, htxSh, rfl, ?_, ?_, fun ch r col =>
                                                      tensorToTensorVal_data_flatIdx4D outDims tRd ch r col⟩,
                                                    hLt01, fun hc => absurd hc (Nat.not_lt_of_ge hGe0), fun v hv => by
                                                      simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                      exact ⟨hInLt1, fun _ => by rw [hPresShape outDims inId inDims hinSh]; rfl⟩⟩
                                                  · simp only [cEnvExt', Env.set, hNeLt hInLt0, Bool.false_eq_true, ↓reduceIte]; exact hTxExt1
                                                  · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                                · refine ⟨⟨tvRd, tyVal, rfl, htySh, ?_, ?_, fun ch r col => by
                                                      subst hopEval
                                                      rw [tensorValToTensor_tensorToTensorVal, tensorValToTensor_tensorToTensorVal]⟩,
                                                    hOutLt1, fun _ => by simp [DagAneNode.outId, lookupShape], fun v hv => by
                                                      simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                      exact ⟨hLt01, fun hc => absurd hc (Nat.not_lt_of_ge hGe0)⟩⟩
                                                  · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                                  · simp only [cEnvExt', envBase, Env.set, hNeLt hOutLt0, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                            | sum | mean | max | min | l1 => simp at hext
                                          · simp [hcLim] at hext
                                      · simp [hNeC] at hext
                  | reshape targetShape =>
                    simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · cases hOutD : parseDims4D? outTy.shape with
                      | none => simp [hOutD] at hext
                      | some outDims =>
                        simp only [hOutD] at hext
                        cases hInL : nd.inputs.toList with
                        | nil => simp [hInL] at hext
                        | cons inId rIn =>
                          cases rIn with
                          | cons _ _ => simp [hInL] at hext
                          | nil =>
                            simp only [hInL] at hext hlu
                            cases hlsIn : lookupShape sEnv inId with
                            | none => simp [hlsIn] at hext
                            | some inDims =>
                              cases hTd : parseDims4D? targetShape with
                              | none => simp [hlsIn, hTd] at hext
                              | some targetD =>
                                simp only [hlsIn, hTd] at hext
                                split at hext
                                · rename_i hCond
                                  simp only [Bool.and_eq_true, beq_iff_eq] at hCond
                                  have hTdEq : targetD = outDims := tensorDims_eq_of_beq hCond.1
                                  have hCntEq : inDims.c * inDims.h * inDims.w = outDims.c * outDims.h * outDims.w := hCond.2
                                  simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                  rcases hext with ⟨rfl, rfl, rfl, rfl⟩
                                  obtain ⟨houtSh, houtPos⟩ := parseDims4D_props hOutD
                                  have htySh : tyVal.shape = [1, outDims.c, outDims.h, outDims.w] := htyShRaw.trans houtSh
                                  obtain ⟨txVal, hTxEnv, hTxSh⟩ := htyped inId inDims hlsIn
                                  have hinPos := lookupShape_pos hall hlsIn
                                  simp only [lookupAll, hTxEnv] at hlu
                                  cases hlu
                                  have hEvalResh : evalReshape targetShape txVal = some tyVal := by
                                    simp only [coreFp16Sem, mkCoreSemantics] at hopEval
                                    cases hr : evalReshape targetShape txVal with
                                    | none => simp [hr] at hopEval
                                    | some t => simp [hr] at hopEval; exact congrArg some hopEval
                                  have hPix := evalReshape_pixel_eq hinPos hCntEq hTxSh htySh hEvalResh
                                  exact finishSingle outDims (.reshape inId outId inDims outDims false) houtPos htySh rfl
                                    ⟨hinPos, hCntEq, txVal, tyVal, hTxSh, htySh,
                                      by rw [hPresS inId inDims hlsIn]; exact hTxEnv,
                                      by simp [Env.set], fun ch r col => by
                                        simp only [Bool.false_eq_true, ↓reduceIte]
                                        exact hPix ch r col⟩
                                    (fun v hv => by simp only [DagAneNode.inIds, List.mem_singleton] at hv; subst hv; simp [hlsIn])
                                · cases hext
                  | transpose perm =>
                    simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · cases hOutD : parseDims4D? outTy.shape with
                      | none => simp [hOutD] at hext
                      | some outDims =>
                        simp only [hOutD] at hext
                        cases hInL : nd.inputs.toList with
                        | nil => simp [hInL] at hext
                        | cons inId rIn =>
                          cases rIn with
                          | cons _ _ => simp [hInL] at hext
                          | nil =>
                            simp only [hInL] at hext hlu
                            cases hlsIn : lookupShape sEnv inId with
                            | none => simp [hlsIn] at hext
                            | some inDims =>
                              simp only [hlsIn] at hext
                              split at hext
                              · rename_i hCond
                                simp only [Bool.and_eq_true, beq_iff_eq] at hCond
                                rcases hCond with ⟨⟨⟨⟨⟨hSz, h0⟩, hV⟩, hOc⟩, hOh⟩, hOw⟩
                                simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                rcases hext with ⟨rfl, rfl, rfl, rfl⟩
                                obtain ⟨houtSh, houtPos⟩ := parseDims4D_props hOutD
                                have htySh : tyVal.shape = [1, outDims.c, outDims.h, outDims.w] := htyShRaw.trans houtSh
                                obtain ⟨txVal, hTxEnv, hTxSh⟩ := htyped inId inDims hlsIn
                                simp only [lookupAll, hTxEnv] at hlu
                                cases hlu
                                have hEvalTr : evalTranspose perm txVal = some tyVal := by
                                  simp only [coreFp16Sem, mkCoreSemantics] at hopEval
                                  cases ht : evalTranspose perm txVal with
                                  | none => simp [ht] at hopEval
                                  | some t => simp [ht] at hopEval; exact congrArg some hopEval
                                have hPix := evalTranspose_pixel_eq hTxSh htySh hSz h0 hV hOc hOh hOw hEvalTr
                                exact finishSingle outDims (.transpose inId outId inDims outDims perm) houtPos htySh rfl
                                  ⟨txVal, tyVal, hTxSh, htySh,
                                    by rw [hPresS inId inDims hlsIn]; exact hTxEnv,
                                    by simp [Env.set], hPix⟩
                                  (fun v hv => by simp only [DagAneNode.inIds, List.mem_singleton] at hv; subst hv; simp [hlsIn])
                              · cases hext
                  | matmul trA trB scaleBits =>
                    simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · rename_i hNotFp16
                      have hFp16 : outTy.dtype = DType.fp16 := by
                        cases hd : outTy.dtype with
                        | fp16 => rfl
                        | _ => rw [hd] at hNotFp16; exact absurd rfl hNotFp16
                      cases hOutD : parseDims4D? outTy.shape with
                      | none => simp [hOutD] at hext
                      | some outDims =>
                        simp only [hOutD] at hext
                        cases hInL : nd.inputs.toList with
                        | nil => simp [hInL] at hext
                        | cons aId r1 =>
                          cases r1 with
                          | nil => simp [hInL] at hext
                          | cons bId r2 =>
                            cases r2 with
                            | cons _ _ => simp [hInL] at hext
                            | nil =>
                              simp only [hInL] at hext hlu
                              cases hlsA : lookupShape sEnv aId with
                              | none => simp [hlsA] at hext
                              | some aDims =>
                                cases hlsB : lookupShape sEnv bId with
                                | none => simp [hlsA, hlsB] at hext
                                | some bDims =>
                                  simp only [hlsA, hlsB] at hext
                                  cases hMode : parseCoreMatmulMode? trA trB scaleBits aDims bDims outDims with
                                  | none => simp [hMode] at hext
                                  | some tup =>
                                    rcases tup with ⟨is4D, heads, m, k, n⟩
                                    simp only [hMode, Option.some.injEq, Prod.mk.injEq] at hext
                                    rcases hext with ⟨hNodesEq, rfl, rfl, hNextEq⟩
                                    obtain ⟨houtSh, houtPos⟩ := parseDims4D_props hOutD
                                    have htySh : tyVal.shape = [1, outDims.c, outDims.h, outDims.w] := htyShRaw.trans houtSh
                                    obtain ⟨taVal, hAEnv, hASh⟩ := htyped aId aDims hlsA
                                    obtain ⟨tbVal, hBEnv, hBSh⟩ := htyped bId bDims hlsB
                                    have haPos := lookupShape_pos hall hlsA
                                    have hbPos := lookupShape_pos hall hlsB
                                    have hALt : aId < synthBase := hLookupLt aId aDims hlsA
                                    have hBLt : bId < synthBase := hLookupLt bId bDims hlsB
                                    simp only [lookupAll, hAEnv, hBEnv] at hlu
                                    cases hlu
                                    have hEvalMm : evalCoreMatmulVal trA trB scaleBits taVal tbVal outTy = some [tyVal] := by
                                      simpa [coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute] using hopEval
                                    let envBase := Env.set cEnvExt outId tyVal
                                    have hAEnvBase : envBase aId = some taVal := by
                                      dsimp only [envBase]; rw [hExtAgree1 aId hALt, hPresS aId aDims hlsA]; exact hAEnv
                                    have hBEnvBase : envBase bId = some tbVal := by
                                      dsimp only [envBase]; rw [hExtAgree1 bId hBLt, hPresS bId bDims hlsB]; exact hBEnv
                                    have hOutEnvBase : envBase outId = some tyVal := by simp [envBase, Env.set]
                                    obtain ⟨cEnvExt', hNextLe, hPresBase, hMmSat⟩ :=
                                      buildCoreMatmulDagNodes_sound haPos hbPos hASh hBSh htySh ⟨hFp16, hOutD⟩
                                        hMode hEvalMm hBaseLe hALt hBLt hOutLt hAEnvBase hBEnvBase hOutEnvBase
                                    have hShapeLt' : ∀ p ∈ (outId, outDims) :: sEnv, p.1 < synthBase := fun p hm => by
                                      rcases List.mem_cons.mp hm with rfl | hm'
                                      · exact hOutLt
                                      · exact hShapeLt p hm'
                                    have hall' : ∀ p ∈ (outId, outDims) :: sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w := fun p hm => by
                                      rcases List.mem_cons.mp hm with rfl | hm'
                                      · exact houtPos
                                      · exact hall p hm'
                                    have hTyped' : CoreEnvTyped ((outId, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                                      intro v d hlv; unfold lookupShape at hlv
                                      by_cases heq : outId == v
                                      · simp only [heq, ↓reduceIte, Option.some.injEq] at hlv; subst hlv
                                        have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                                        exact ⟨tyVal, by simp [Env.set], htySh⟩
                                      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                                        rw [hPresS v d hlv]; exact htyped v d hlv
                                    have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                                      rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                                    have hAgree' : ∀ v < synthBase, cEnvExt' v = Env.set cEnv outId tyVal v := fun v hv => by
                                      rw [hPresBase v (Nat.lt_of_lt_of_le hv hBaseLe)]; exact hExtAgree1 v hv
                                    have hPresSynth' : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v := fun v hlo hhi => by
                                      rw [hPresBase v hhi]; exact hPresSynth1 v hlo hhi
                                    refine ⟨cEnvExt', hNextEq ▸ hNextLe, hShapeLt', hall', hTyped', hCTyped',
                                      hAgree', hPresS, hPresSynth', hPresShape outDims, fun cn hcn => ?_⟩
                                    have ⟨hSubSat, hOutLt', hOutBase, hInsProps⟩ := hMmSat cn (hNodesEq ▸ hcn)
                                    have hCoreSat : CoreNodeSatisfied cEnvExt' cn := by
                                      cases cn with
                                      | reshape _ _ _ _ _ => exact hSubSat
                                      | matmulTr _ _ _ _ _ => exact hSubSat
                                      | neMatmul _ _ _ _ _ _ _ _ _ _ => exact hSubSat
                                      | matmulJoin _ _ _ _ _ _ => exact hSubSat
                                      | _ => exact False.elim hSubSat
                                    refine ⟨hCoreSat, hNextEq ▸ hOutLt', fun hlt => by
                                        rw [hOutBase hlt]; simp [lookupShape],
                                      fun v hv => let ⟨hvLt, hvBase⟩ := hInsProps v hv
                                        ⟨hNextEq ▸ hvLt, fun hlt => by
                                          rcases hvBase hlt with hEqA | hEqB
                                          · rw [hEqA, hPresShape outDims aId aDims hlsA]; rfl
                                          · rw [hEqB, hPresShape outDims bId bDims hlsB]; rfl⟩⟩
                  | dequantize _ =>
                    simp only [hOp] at hext
                    split at hext
                    · cases hext
                    · split at hext <;> cases hext
            · cases hev

private theorem evalCoreNodes_satisfies :
    ∀ {synthBase nextSynthId nextSynthIdFinal : ValueId}
      {sEnv sEnvFinal : List (ValueId × TensorDims)} {constEnv constEnvFinal : CoreConstEnv}
      {rawNodes : List (IRNode CoreOp)}
      {cNodes : List DagAneNode} {cEnv cEnvFinal cEnvExt : Env UInt16},
      synthBase ≤ nextSynthId →
      (∀ nd ∈ rawNodes, maxGraphNodeValueId nd < synthBase) →
      (∀ p ∈ sEnv, p.1 < synthBase) →
      (∀ p ∈ sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w) →
      CoreEnvTyped sEnv cEnv →
      CoreConstEnvTyped constEnv cEnv →
      (∀ v < synthBase, cEnvExt v = cEnv v) →
      extractCoreDagNodes sEnv constEnv nextSynthId rawNodes =
        some (cNodes, sEnvFinal, constEnvFinal, nextSynthIdFinal) →
      evalNodes coreFp16Sem cEnv rawNodes = some cEnvFinal →
      ∃ cEnvExtFinal : Env UInt16,
        (∀ v < synthBase, cEnvExtFinal v = cEnvFinal v) ∧
        (∀ v d, lookupShape sEnv v = some d → cEnvFinal v = cEnv v) ∧
        (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExtFinal v = cEnvExt v) ∧
        (∀ cn ∈ cNodes, CoreNodeSatisfied cEnvExtFinal cn)
  | _, _, _, _, _, _, _, [], _, _, _, cEnvExt, _, _, _, _, _, _, hExtAgree, hext, hev => by
    cases hext; cases hev
    exact ⟨cEnvExt, hExtAgree, (fun _ _ _ => rfl), (fun _ _ _ => rfl), (fun _ hm => by cases hm)⟩
  | synthBase, nextSynthId, nextSynthIdFinal, sEnv, sEnvFinal, constEnv, constEnvFinal,
    nd :: rest, cNodes, cEnv, cEnvFinal, cEnvExt, hBaseLe, hNdsLt, hShapeLt, hall, htyped, hctyped, hExtAgree, hext, hev => by
    unfold extractCoreDagNodes at hext
    cases h1 : extractCoreDagNode sEnv constEnv nextSynthId nd with
    | none => simp [h1] at hext
    | some quad1 =>
      rcases quad1 with ⟨cNodes1, sEnv', constEnv', nextSynthId'⟩
      simp only [h1] at hext
      cases h2 : extractCoreDagNodes sEnv' constEnv' nextSynthId' rest with
      | none => simp [h2] at hext
      | some quad2 =>
        rcases quad2 with ⟨cRest, sEnvF, constEnvF, nextSynthF⟩
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at hext
        rcases hext with ⟨rfl, rfl, rfl, rfl⟩
        unfold evalNodes at hev
        cases hev1 : evalNode coreFp16Sem cEnv nd with
        | none => simp [hev1] at hev
        | some cEnv' =>
          simp only [hev1] at hev
          obtain ⟨cEnvExt', hNextLe, hShapeLt', hall', htyped', hctyped', hAgree', hPresS1, hPresSynth1,
            hPresShape1, hSat1⟩ :=
            extractCoreDagNode_step hBaseLe (hNdsLt nd (List.mem_cons_self ..)) hShapeLt hall htyped hctyped
              hExtAgree h1 hev1
          obtain ⟨cEnvExtFinal, hAgreeFinal, hPresS2, hPresSynth2, hSatRest⟩ :=
            evalCoreNodes_satisfies (Nat.le_trans hBaseLe hNextLe)
              (fun m hm => hNdsLt m (List.mem_cons_of_mem _ hm))
              hShapeLt' hall' htyped' hctyped' hAgree' h2 hev
          have hPresAll : ∀ v d, lookupShape sEnv v = some d → cEnvFinal v = cEnv v := fun v d hlv =>
            (hPresS2 v d (hPresShape1 v d hlv)).trans (hPresS1 v d hlv)
          have hPresSynthAll : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExtFinal v = cEnvExt v := fun v hlo hhi =>
            (hPresSynth2 v hlo (Nat.lt_of_lt_of_le hhi hNextLe)).trans (hPresSynth1 v hlo hhi)
          refine ⟨cEnvExtFinal, hAgreeFinal, hPresAll, hPresSynthAll, ?_⟩
          intro cn0 hm
          rcases List.mem_append.mp hm with hm1 | hm2
          · obtain ⟨hsat0, houtLt, houtShape, hinProps⟩ := hSat1 cn0 hm1
            have hAgreeVal : ∀ v, v < nextSynthId' → (v < synthBase → (lookupShape sEnv' v).isSome = true) →
                cEnvExtFinal v = cEnvExt' v := by
              intro v hvLt hvSh
              by_cases hlt : v < synthBase
              · rw [hAgreeFinal v hlt, hAgree' v hlt]
                have hs := hvSh hlt
                cases hlv : lookupShape sEnv' v with
                | none => simp [hlv] at hs
                | some dv => exact hPresS2 v dv hlv
              · exact hPresSynth2 v (Nat.le_of_not_lt hlt) hvLt
            exact coreNodeSatisfied_of_agree hsat0
              (hAgreeVal cn0.outId houtLt houtShape)
              (fun v hv => let ⟨h1, h2⟩ := hinProps v hv; hAgreeVal v h1 h2)
          · exact hSatRest cn0 hm2

-- ============================================================================
-- 4. Option A Validator Soundness (`validateCoreToAne_sound`)
-- ============================================================================

private theorem isRelated_iff {rel : List (ValueId × ValueId)} {a c : ValueId} :
    isRelated rel a c = true ↔ (a, c) ∈ rel := by
  unfold isRelated
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨a', c'⟩, hmem, hp⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    rcases hp with ⟨rfl, rfl⟩
    exact hmem
  · intro hmem
    exact ⟨(a, c), hmem, by simp⟩

private def RelMatchesCore (rel : List (ValueId × ValueId)) (vEnv : DagEnv) (cEnvFinal : Env UInt16) :
    Prop :=
  ∀ aVid cVid, isRelated rel aVid cVid = true →
    ∀ d t, lookupDagVal vEnv aVid = some ⟨d, t⟩ →
      ∃ (cVal : TensorVal UInt16) (hsh : cVal.shape = [1, d.c, d.h, d.w]),
        cEnvFinal cVid = some cVal ∧
        ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w),
          t ch r col = tensorValToTensor d cVal hsh ch r col

private def RelDomainIn (sEnv : List (ValueId × TensorDims)) (rel : List (ValueId × ValueId)) :
    Prop :=
  ∀ p ∈ rel, (lookupShape sEnv p.1).isSome = true

private theorem matchInputs_props :
    ∀ {aInps cInps : List DagAneInput} {m0 : List (ValueId × ValueId)},
      matchInputs aInps cInps = .ok m0 →
      aInps.length = cInps.length ∧
      (∀ (i : Nat) (hi : i < aInps.length) (hc : i < cInps.length),
        aInps[i].dims = cInps[i].dims) ∧
      m0 = (aInps.zip cInps).map (fun p => (p.1.id, p.2.id))
  | [], [], m0, h => by
    cases h
    exact ⟨rfl, (fun _ hi _ => by cases hi), rfl⟩
  | [], _ :: _, _, h => by simp [matchInputs] at h
  | _ :: _, [], _, h => by simp [matchInputs] at h
  | a :: as, c :: cs, m0, h => by
    unfold matchInputs at h
    split at h
    · cases h
    · rename_i hdim
      have hdimEq : a.dims = c.dims := tensorDims_eq_of_not_bne_c2a hdim
      obtain ⟨mRest, hmRest, hOk⟩ := except_bind_ok_c2a h
      cases hOk
      have ⟨hlen, hdims, hzip⟩ := matchInputs_props hmRest
      refine ⟨by simp [hlen], ?_, by simp [hzip]⟩
      intro i hi hc
      cases i with
      | zero => exact hdimEq
      | succ k => exact hdims k (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hc)

private theorem peBinOp_eq_of_beq {a b : PeBinOp} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem neActOpDesc_eq_of_beq {a b : NeActOpDesc} (h : (a == b) = true) : a = b := by
  cases a with
  | generalLut t1 p1 s1 =>
    cases b with
    | generalLut t2 p2 s2 =>
      change (t1 == t2 && (p1 == p2 && s1 == s2)) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      rfl
    | _ => cases h
  | _ =>
    cases b <;>
      simp only [BEq.beq, instBEqNeActOpDesc.beq] at h <;>
      first
      | rfl
      | cases h
      | (split at h
         · rename_i hct
           first
           | (cases hct; done)
           | (simp only [Bool.and_eq_true, decide_eq_true_eq] at h
              first | (rcases h with ⟨rfl, rfl⟩; rfl) | (subst h; rfl))
         · cases h)

private theorem dagNodeOp_eq_of_beq {a b : DagNodeOp} (h : (a == b) = true) : a = b := by
  cases a with
  | peAbs => cases b <;> first | rfl | cases h
  | peSquare => cases b <;> first | rfl | cases h
  | peChain i1 b1 s1 =>
    cases b with
    | peChain i2 b2 s2 =>
      simp only [BEq.beq, instBEqDagNodeOp.beq, Bool.and_eq_true] at h
      have hi : i1 = i2 := beq_iff_eq.mp (show (i1 == i2) = true from h.1)
      have hb : b1 = b2 := beq_iff_eq.mp (show (b1 == b2) = true from h.2.1)
      have hs : s1 = s2 := beq_iff_eq.mp (show (s1 == s2) = true from h.2.2)
      subst hi; subst hb; subst hs; rfl
    | _ => cases h
  | neAct op1 =>
    cases b with
    | neAct op2 =>
      exact congrArg DagNodeOp.neAct (neActOpDesc_eq_of_beq (show (op1 == op2) = true from h))
    | _ => cases h

private theorem surfaceOf_tensorValToTensor_eq {d1 d2 : TensorDims} (hd : d1 = d2)
    (t : TensorVal UInt16) (h1 : t.shape = [1, d1.c, d1.h, d1.w])
    (h2 : t.shape = [1, d2.c, d2.h, d2.w]) :
    surfaceOf d1 (tensorValToTensor d1 t h1) = surfaceOf d2 (tensorValToTensor d2 t h2) := by
  subst hd; rfl

private theorem convActDesc_eq_of_beq {a b : ConvActDesc} (h : (a == b) = true) : a = b := by
  cases a with
  | none => cases b <;> first | rfl | cases h
  | relu => cases b <;> first | rfl | cases h
  | lut op1 =>
    cases b with
    | lut op2 => exact congrArg ConvActDesc.lut (neActOpDesc_eq_of_beq (show (op1 == op2) = true from h))
    | _ => cases h

private theorem pePoolKind_eq_of_beq_c2a {a b : PePoolKind} (h : (a == b) = true) : a = b := by
  cases a with
  | max => cases b <;> first | rfl | cases h
  | avg e1 =>
    cases b with
    | avg e2 => simp only [BEq.beq, instBEqPePoolKind.beq] at h; rw [beq_iff_eq.mp (show (e1 == e2) = true from h)]
    | _ => cases h

private theorem nePoolKind_eq_of_beq_c2a {a b : NePoolKind} (h : (a == b) = true) : a = b := by
  cases a with
  | max => cases b <;> first | rfl | cases h
  | avg s1 =>
    cases b with
    | avg s2 => simp only [BEq.beq, instBEqNePoolKind.beq] at h; rw [beq_iff_eq.mp (show (s1 == s2) = true from h)]
    | _ => cases h

private theorem peReduceKind_eq_of_beq_c2a {a b : PeReduceKind} (h : (a == b) = true) : a = b := by
  cases a with | mk r1 p1 po1 sc1 ep1 =>
  cases b with | mk r2 p2 po2 sc2 ep2 =>
  change instBEqPeReduceKind.beq ⟨r1, p1, po1, sc1, ep1⟩ ⟨r2, p2, po2, sc2, ep2⟩ = true at h
  unfold instBEqPeReduceKind.beq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
  rfl

private theorem neChannelReduceKind_eq_of_beq_c2a {a b : NeChannelReduceKind} (h : (a == b) = true) : a = b := by
  cases a with
  | max => cases b <;> first | rfl | cases h
  | min => cases b <;> first | rfl | cases h
  | sum s1 =>
    cases b with
    | sum s2 => simp only [BEq.beq, instBEqNeChannelReduceKind.beq] at h; rw [beq_iff_eq.mp (show (s1 == s2) = true from h)]
    | _ => cases h

private theorem list_tensorDims_eq_of_beq : ∀ {a b : List TensorDims}, (a == b) = true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    have h1 : (x == y) = true ∧ (xs == ys) = true := by
      simpa [BEq.beq, List.beq, Bool.and_eq_true] using h
    rw [tensorDims_eq_of_beq h1.1, list_tensorDims_eq_of_beq h1.2]
  | [], _ :: _, h | _ :: _, [], h => by cases h

private theorem matchesCoreUnary_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aDims : TensorDims} {aOp : DagNodeOp} {cn : DagAneNode}
    (h : matchesCoreUnary rel aIn aDims aOp cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧ cn = .unary cIn cn.outId aDims aOp := by
  cases cn with
  | unary cIn' cOut cDims cOp =>
    simp only [matchesCoreUnary, Bool.and_eq_true] at h
    have h2 : cDims = aDims := tensorDims_eq_of_beq h.1.2
    have h3 : cOp = aOp := dagNodeOp_eq_of_beq h.2
    subst h2; subst h3
    exact ⟨cIn', h.1.1, rfl⟩
  | _ => simp [matchesCoreUnary] at h

private theorem matchesCoreBinary_spec {rel : List (ValueId × ValueId)} {aX aZ : ValueId}
    {aXDims aZDims aOutDims : TensorDims} {aOp : PeBinOp} {cn : DagAneNode}
    (h : matchesCoreBinary rel aX aZ aXDims aZDims aOutDims aOp cn = true) :
    ∃ cX cZ, isRelated rel aX cX = true ∧ isRelated rel aZ cZ = true ∧
      cn = .binary cX cZ cn.outId aXDims aZDims aOutDims aOp false := by
  cases cn with
  | binary cX' cZ' cOut cXDims cZDims cOutDims cOp cRev =>
    simp only [matchesCoreBinary, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨⟨⟨⟨hrev, hx⟩, hz⟩, hxd⟩, hzd⟩, hod⟩, hop⟩
    have h3 : cXDims = aXDims := tensorDims_eq_of_beq hxd
    have h4 : cZDims = aZDims := tensorDims_eq_of_beq hzd
    have h5 : cOutDims = aOutDims := tensorDims_eq_of_beq hod
    have h6 : cOp = aOp := peBinOp_eq_of_beq hop
    subst hrev; subst h3; subst h4; subst h5; subst h6
    exact ⟨cX', cZ', hx, hz, rfl⟩
  | _ => simp [matchesCoreBinary] at h

private theorem matchesCoreNeConv_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aInDims aOutDims : TensorDims} {aKh aKw aSy aSx aPt aPl : Nat} {aIsDw : Bool}
    {aWeights : Array UInt16} {aBias? : Option (Array UInt16)} {aAct : ConvActDesc}
    {cn : DagAneNode}
    (h : matchesCoreNeConv rel aIn aInDims aOutDims aKh aKw aSy aSx aPt aPl aIsDw
      aWeights aBias? aAct cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧
      cn = .neConv cIn cn.outId aInDims aOutDims aKh aKw aSy aSx aPt aPl aIsDw
        aWeights aBias? aAct := by
  cases cn with
  | neConv cIn' cOut cInDims cOutDims cKh cKw cSy cSx cPt cPl cIsDw cWeights cBias? cAct =>
    simp only [matchesCoreNeConv, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hInRel, hid⟩, hod⟩, hkh⟩, hkw⟩, hsy⟩, hsx⟩, hpt⟩, hpl⟩, hdw⟩, hw⟩, hb⟩, hact⟩
    have h1 := tensorDims_eq_of_beq hid
    have h2 := tensorDims_eq_of_beq hod
    have h3 := beq_iff_eq.mp hkh
    have h4 := beq_iff_eq.mp hkw
    have h5 := beq_iff_eq.mp hsy
    have h6 := beq_iff_eq.mp hsx
    have h7 := beq_iff_eq.mp hpt
    have h8 := beq_iff_eq.mp hpl
    have h9 := beq_iff_eq.mp hdw
    have h10 := beq_iff_eq.mp hw
    have h11 := beq_iff_eq.mp hb
    have h12 := convActDesc_eq_of_beq hact
    subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    exact ⟨cIn', hInRel, rfl⟩
  | _ => simp [matchesCoreNeConv] at h

private theorem matchesCorePePool_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aInDims aOutDims : TensorDims} {aKh aKw aSy aSx aPt aPl : Nat} {aKind : PePoolKind}
    {cn : DagAneNode}
    (h : matchesCorePePool rel aIn aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧
      cn = .pePool cIn cn.outId aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind := by
  cases cn with
  | pePool cIn' cOut cInDims cOutDims cKh cKw cSy cSx cPt cPl cKind =>
    simp only [matchesCorePePool, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hInRel, hid⟩, hod⟩, hkh⟩, hkw⟩, hsy⟩, hsx⟩, hpt⟩, hpl⟩, hk⟩
    have h1 := tensorDims_eq_of_beq hid; have h2 := tensorDims_eq_of_beq hod
    have h3 := beq_iff_eq.mp hkh; have h4 := beq_iff_eq.mp hkw
    have h5 := beq_iff_eq.mp hsy; have h6 := beq_iff_eq.mp hsx
    have h7 := beq_iff_eq.mp hpt; have h8 := beq_iff_eq.mp hpl
    have h9 := pePoolKind_eq_of_beq_c2a hk
    subst h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨cIn', hInRel, rfl⟩
  | _ => simp [matchesCorePePool] at h

private theorem matchesCoreNePool_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aInDims aOutDims : TensorDims} {aKh aKw aSy aSx aPt aPl : Nat} {aKind : NePoolKind}
    {cn : DagAneNode}
    (h : matchesCoreNePool rel aIn aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧
      cn = .nePool cIn cn.outId aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind := by
  cases cn with
  | nePool cIn' cOut cInDims cOutDims cKh cKw cSy cSx cPt cPl cKind =>
    simp only [matchesCoreNePool, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hInRel, hid⟩, hod⟩, hkh⟩, hkw⟩, hsy⟩, hsx⟩, hpt⟩, hpl⟩, hk⟩
    have h1 := tensorDims_eq_of_beq hid; have h2 := tensorDims_eq_of_beq hod
    have h3 := beq_iff_eq.mp hkh; have h4 := beq_iff_eq.mp hkw
    have h5 := beq_iff_eq.mp hsy; have h6 := beq_iff_eq.mp hsx
    have h7 := beq_iff_eq.mp hpt; have h8 := beq_iff_eq.mp hpl
    have h9 := nePoolKind_eq_of_beq_c2a hk
    subst h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨cIn', hInRel, rfl⟩
  | _ => simp [matchesCoreNePool] at h

private theorem matchesCoreCSlice_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aInDims aOutDims : TensorDims} {aCStart : Nat} {cn : DagAneNode}
    (h : matchesCoreCSlice rel aIn aInDims aOutDims aCStart cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧
      cn = .cSlice cIn cn.outId aInDims aOutDims aCStart := by
  cases cn with
  | cSlice cIn' cOut cInDims cOutDims cCStart =>
    simp only [matchesCoreCSlice, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hInRel, hid⟩, hod⟩, hcs⟩
    have h1 := tensorDims_eq_of_beq hid; have h2 := tensorDims_eq_of_beq hod
    have h3 := beq_iff_eq.mp hcs
    subst h1 h2 h3
    exact ⟨cIn', hInRel, rfl⟩
  | _ => simp [matchesCoreCSlice] at h

private theorem matchesCoreCConcat_spec {rel : List (ValueId × ValueId)} {aInIds : List ValueId}
    {aInDims : List TensorDims} {aOutDims : TensorDims} {cn : DagAneNode}
    (h : matchesCoreCConcat rel aInIds aInDims aOutDims cn = true) :
    ∃ cInIds, allRelated rel aInIds cInIds = true ∧
      cn = .cConcat cInIds cn.outId aInDims aOutDims := by
  cases cn with
  | cConcat cInIds cOut cInDims cOutDims =>
    simp only [matchesCoreCConcat, Bool.and_eq_true] at h
    rcases h with ⟨⟨hRel, hds⟩, hod⟩
    have h1 := list_tensorDims_eq_of_beq hds
    have h2 := tensorDims_eq_of_beq hod
    subst h1 h2
    exact ⟨cInIds, hRel, rfl⟩
  | _ => simp [matchesCoreCConcat] at h

private theorem matchesCorePeReduce_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aInDims aOutDims : TensorDims} {aRc aRh : Bool} {aKind : PeReduceKind} {cn : DagAneNode}
    (h : matchesCorePeReduce rel aIn aInDims aOutDims aRc aRh aKind cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧
      cn = .peReduce cIn cn.outId aInDims aOutDims aRc aRh aKind := by
  cases cn with
  | peReduce cIn' cOut cInDims cOutDims cRc cRh cKind =>
    simp only [matchesCorePeReduce, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨hInRel, hid⟩, hod⟩, hrc⟩, hrh⟩, hk⟩
    have h1 := tensorDims_eq_of_beq hid; have h2 := tensorDims_eq_of_beq hod
    have h3 := beq_iff_eq.mp hrc; have h4 := beq_iff_eq.mp hrh
    have h5 := peReduceKind_eq_of_beq_c2a hk
    subst h1 h2 h3 h4 h5
    exact ⟨cIn', hInRel, rfl⟩
  | _ => simp [matchesCorePeReduce] at h

private theorem matchesCoreNeChannelReduce_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aInDims aOutDims : TensorDims} {aKind : NeChannelReduceKind} {cn : DagAneNode}
    (h : matchesCoreNeChannelReduce rel aIn aInDims aOutDims aKind cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧
      cn = .neChannelReduce cIn cn.outId aInDims aOutDims aKind := by
  cases cn with
  | neChannelReduce cIn' cOut cInDims cOutDims cKind =>
    simp only [matchesCoreNeChannelReduce, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hInRel, hid⟩, hod⟩, hk⟩
    have h1 := tensorDims_eq_of_beq hid; have h2 := tensorDims_eq_of_beq hod
    have h3 := neChannelReduceKind_eq_of_beq_c2a hk
    subst h1 h2 h3
    exact ⟨cIn', hInRel, rfl⟩
  | _ => simp [matchesCoreNeChannelReduce] at h

private theorem closeIdentitySlices_sound
    {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv} {cEnvFinal : Env UInt16} :
    ∀ {cnodes : List DagAneNode} {rel : List (ValueId × ValueId)},
      (∀ cn ∈ cnodes, CoreNodeSatisfied cEnvFinal cn) →
      RelDomainIn sEnv rel →
      RelMatchesCore rel vEnv cEnvFinal →
      RelDomainIn sEnv (closeIdentitySlices cnodes rel) ∧
      RelMatchesCore (closeIdentitySlices cnodes rel) vEnv cEnvFinal
  | [], rel, _, hDom, hRel => ⟨hDom, hRel⟩
  | cn :: rest, rel, hSat, hDom, hRel => by
    have hSatRest : ∀ x ∈ rest, CoreNodeSatisfied cEnvFinal x := fun x hx => hSat x (List.mem_cons_of_mem _ hx)
    cases cn with
    | cSlice cIn cOut cInD cOutD cStart =>
      unfold closeIdentitySlices
      dsimp only
      by_cases hId : (cStart == 0 && cOutD == cInD) = true
      · simp only [hId, ↓reduceIte]
        simp only [Bool.and_eq_true] at hId
        have hc0 : cStart = 0 := beq_iff_eq.mp hId.1
        have hdEq : cOutD = cInD := tensorDims_eq_of_beq hId.2
        have hCnSat := hSat (.cSlice cIn cOut cInD cOutD cStart) (List.mem_cons_self ..)
        rcases hCnSat with ⟨_, _, _, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hPix⟩
        apply closeIdentitySlices_sound hSatRest
        · intro p hp
          rcases List.mem_append.mp hp with hpNew | hpOld
          · rw [List.mem_map] at hpNew
            rcases hpNew with ⟨q, hqFilt, rfl⟩
            exact hDom q (List.mem_filter.mp hqFilt).1
          · exact hDom p hpOld
        · intro aVid cVid hIsRel d t hlv
          rw [isRelated_iff] at hIsRel
          rcases List.mem_append.mp hIsRel with hNew | hOld
          · rw [List.mem_map] at hNew
            rcases hNew with ⟨q, hqFilt, hPair⟩
            rcases q with ⟨qa, qc⟩
            dsimp only at hPair
            injection hPair with hA hC
            subst hA; subst hC
            have ⟨hqMem, hqEq⟩ := List.mem_filter.mp hqFilt
            have hqCIn : qc = cIn := beq_iff_eq.mp hqEq
            have hRelQ := hRel qa cIn (isRelated_iff.mpr (hqCIn ▸ hqMem)) d t hlv
            rcases hRelQ with ⟨cValIn, hInSh, hInEnv, hInEq⟩
            have hTxEq : cValIn = txVal := Option.some.inj (hInEnv.symm.trans hTxEnv)
            subst hTxEq
            have hDInEq : d = cInD := by
              have hShEq := hInSh.symm.trans hxSh
              cases d; cases cInD; simp only [List.cons.injEq] at hShEq
              rcases hShEq with ⟨_, hc, hh, hw, _⟩; subst hc hh hw; rfl
            subst hDInEq; subst hdEq; subst hc0
            refine ⟨tyVal, hySh, hTyEnv, fun ch r col => ?_⟩
            rw [hInEq ch r col, hPix ch r col]
            congr 1; apply Fin.ext; simp
          · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
      · simp only [hId, Bool.false_eq_true, ↓reduceIte]
        exact closeIdentitySlices_sound hSatRest hDom hRel
    | unary _ _ _ _ => unfold closeIdentitySlices; exact closeIdentitySlices_sound hSatRest hDom hRel
    | binary _ _ _ _ _ _ _ _ => unfold closeIdentitySlices; exact closeIdentitySlices_sound hSatRest hDom hRel
    | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ => unfold closeIdentitySlices; exact closeIdentitySlices_sound hSatRest hDom hRel
    | pePool _ _ _ _ _ _ _ _ _ _ _ => unfold closeIdentitySlices; exact closeIdentitySlices_sound hSatRest hDom hRel
    | nePool _ _ _ _ _ _ _ _ _ _ _ => unfold closeIdentitySlices; exact closeIdentitySlices_sound hSatRest hDom hRel
    | cConcat _ _ _ _ => unfold closeIdentitySlices; exact closeIdentitySlices_sound hSatRest hDom hRel
    | peReduce _ _ _ _ _ _ _ => unfold closeIdentitySlices; exact closeIdentitySlices_sound hSatRest hDom hRel
    | neChannelReduce _ _ _ _ _ => unfold closeIdentitySlices; exact closeIdentitySlices_sound hSatRest hDom hRel
    | reshape cIn cOut cInD cOutD applyNorm =>
      cases applyNorm with
      | true => unfold closeIdentitySlices; exact closeIdentitySlices_sound hSatRest hDom hRel
      | false =>
        unfold closeIdentitySlices
        dsimp only
        by_cases hId : (cOutD == cInD) = true
        · simp only [hId, ↓reduceIte]
          have hdEq : cOutD = cInD := tensorDims_eq_of_beq hId
          have hCnSat := hSat (.reshape cIn cOut cInD cOutD false) (List.mem_cons_self ..)
          rcases hCnSat with ⟨hinPos, _, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hPix⟩
          apply closeIdentitySlices_sound hSatRest
          · intro p hp
            rcases List.mem_append.mp hp with hpNew | hpOld
            · rw [List.mem_map] at hpNew
              rcases hpNew with ⟨q, hqFilt, rfl⟩
              exact hDom q (List.mem_filter.mp hqFilt).1
            · exact hDom p hpOld
          · intro aVid cVid hIsRel d t hlv
            rw [isRelated_iff] at hIsRel
            rcases List.mem_append.mp hIsRel with hNew | hOld
            · rw [List.mem_map] at hNew
              rcases hNew with ⟨q, hqFilt, hPair⟩
              rcases q with ⟨qa, qc⟩
              dsimp only at hPair
              injection hPair with hA hC
              subst hA; subst hC
              have ⟨hqMem, hqEq⟩ := List.mem_filter.mp hqFilt
              have hqCIn : qc = cIn := beq_iff_eq.mp hqEq
              have hRelQ := hRel qa cIn (isRelated_iff.mpr (hqCIn ▸ hqMem)) d t hlv
              rcases hRelQ with ⟨cValIn, hInSh, hInEnv, hInEq⟩
              have hTxEq : cValIn = txVal := Option.some.inj (hInEnv.symm.trans hTxEnv)
              subst hTxEq
              have hDInEq : d = cInD := by
                have hShEq := hInSh.symm.trans hxSh
                cases d; cases cInD; simp only [List.cons.injEq] at hShEq
                rcases hShEq with ⟨_, hc, hh, hw, _⟩; subst hc hh hw; rfl
              subst hDInEq; subst hdEq
              refine ⟨tyVal, hySh, hTyEnv, fun ch r col => ?_⟩
              rw [hInEq ch r col, hPix ch r col]
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hhwPos : 0 < cOutD.h * cOutD.w := Nat.mul_pos hinPos.2.1 hinPos.2.2
              have hremLt : r.val * cOutD.w + col.val < cOutD.h * cOutD.w := by
                have h2 : (r.val + 1) * cOutD.w ≤ cOutD.h * cOutD.w := Nat.mul_le_mul_right _ r.isLt
                rw [Nat.add_mul, Nat.one_mul] at h2; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left col.isLt _) h2
              have hflatEq : (ch.val * cOutD.h + r.val) * cOutD.w + col.val = (r.val * cOutD.w + col.val) + ch.val * (cOutD.h * cOutD.w) := by
                rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, Nat.add_comm]
              have hDiv1 : ((ch.val * cOutD.h + r.val) * cOutD.w + col.val) / (cOutD.h * cOutD.w) = ch.val := by
                rw [hflatEq, Nat.add_mul_div_right _ _ hhwPos, Nat.div_eq_of_lt hremLt, Nat.zero_add]
              have hMod1 : ((ch.val * cOutD.h + r.val) * cOutD.w + col.val) % (cOutD.h * cOutD.w) = r.val * cOutD.w + col.val := by
                rw [hflatEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hremLt]
              have hDiv2 : (r.val * cOutD.w + col.val) / cOutD.w = r.val := by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ hinPos.2.2, Nat.div_eq_of_lt col.isLt, Nat.zero_add]
              have hMod2 : (r.val * cOutD.w + col.val) % cOutD.w = col.val := by
                rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt col.isLt]
              dsimp only [tensorValToTensor]; congr 1; apply Fin.ext
              simp only [flatIdx4D, hDiv1, hMod1, hDiv2, hMod2]
            · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
        · simp only [hId, Bool.false_eq_true, ↓reduceIte]
          exact closeIdentitySlices_sound hSatRest hDom hRel
    | transpose cIn cOut cInD cOutD perm =>
      unfold closeIdentitySlices
      dsimp only
      by_cases hId : (perm == #[0, 1, 2, 3] && cOutD == cInD) = true
      · simp only [hId, ↓reduceIte]
        simp only [Bool.and_eq_true] at hId
        have hPermEq : perm = #[0, 1, 2, 3] := beq_iff_eq.mp hId.1
        have hdEq : cOutD = cInD := tensorDims_eq_of_beq hId.2
        have hCnSat := hSat (.transpose cIn cOut cInD cOutD perm) (List.mem_cons_self ..)
        rcases hCnSat with ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hPix⟩
        apply closeIdentitySlices_sound hSatRest
        · intro p hp
          rcases List.mem_append.mp hp with hpNew | hpOld
          · rw [List.mem_map] at hpNew
            rcases hpNew with ⟨q, hqFilt, rfl⟩
            exact hDom q (List.mem_filter.mp hqFilt).1
          · exact hDom p hpOld
        · intro aVid cVid hIsRel d t hlv
          rw [isRelated_iff] at hIsRel
          rcases List.mem_append.mp hIsRel with hNew | hOld
          · rw [List.mem_map] at hNew
            rcases hNew with ⟨q, hqFilt, hPair⟩
            rcases q with ⟨qa, qc⟩
            dsimp only at hPair
            injection hPair with hA hC
            subst hA; subst hC
            have ⟨hqMem, hqEq⟩ := List.mem_filter.mp hqFilt
            have hqCIn : qc = cIn := beq_iff_eq.mp hqEq
            have hRelQ := hRel qa cIn (isRelated_iff.mpr (hqCIn ▸ hqMem)) d t hlv
            rcases hRelQ with ⟨cValIn, hInSh, hInEnv, hInEq⟩
            have hTxEq : cValIn = txVal := Option.some.inj (hInEnv.symm.trans hTxEnv)
            subst hTxEq
            have hDInEq : d = cInD := by
              have hShEq := hInSh.symm.trans hxSh
              cases d; cases cInD; simp only [List.cons.injEq] at hShEq
              rcases hShEq with ⟨_, hc, hh, hw, _⟩; subst hc hh hw; rfl
            subst hDInEq; subst hdEq; subst hPermEq
            refine ⟨tyVal, hySh, hTyEnv, fun ch r col => ?_⟩
            rw [hInEq ch r col, hPix ch r col]
            have hBnd : ch.val < cOutD.c ∧ r.val < cOutD.h ∧ col.val < cOutD.w := ⟨ch.isLt, r.isLt, col.isLt⟩
            have h1 : transposeReadCoord #[0, 1, 2, 3] ch.val r.val col.val 1 = ch.val := rfl
            have h2 : transposeReadCoord #[0, 1, 2, 3] ch.val r.val col.val 2 = r.val := rfl
            have h3 : transposeReadCoord #[0, 1, 2, 3] ch.val r.val col.val 3 = col.val := rfl
            simp only [h1, h2, h3, hBnd, and_self, ↓reduceDIte]
          · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
      · simp only [hId, Bool.false_eq_true, ↓reduceIte]
        exact closeIdentitySlices_sound hSatRest hDom hRel
    | matmulTr _ _ _ _ _ => unfold closeIdentitySlices; exact closeIdentitySlices_sound hSatRest hDom hRel
    | neMatmul _ _ _ _ _ _ _ _ _ _ => unfold closeIdentitySlices; exact closeIdentitySlices_sound hSatRest hDom hRel
    | matmulJoin _ _ _ _ _ _ => unfold closeIdentitySlices; exact closeIdentitySlices_sound hSatRest hDom hRel

private theorem evalConcatPixel_of_allRelated
    {rel : List (ValueId × ValueId)} {vEnv : DagEnv} {cEnvFinal : Env UInt16}
    (hRel : RelMatchesCore rel vEnv cEnvFinal) :
    ∀ {hOut wOut : Nat} {aInIds cInIds : List ValueId} {inDims : List TensorDims}
      {tsA tsC : List ((d : TensorDims) × Tensor UInt16 d)},
      allRelated rel aInIds cInIds = true →
      lookupDagConcatInputs vEnv hOut wOut aInIds inDims = some tsA →
      CoreConcatInputs cEnvFinal cInIds inDims tsC →
      ∀ ch (r : Fin hOut) (col : Fin wOut),
        evalConcatPixel hOut wOut tsA ch r col = evalConcatPixel hOut wOut tsC ch r col
  | _, _, [], [], [], [], [], _, _, _, _, _, _ => rfl
  | hOut, wOut, a :: as, c :: cs, d :: ds, tsA, tsC, hAllR, hLuA, hCci, ch, r, col => by
    simp only [allRelated, Bool.and_eq_true] at hAllR
    unfold lookupDagConcatInputs at hLuA
    cases hLu0 : lookupDagVal vEnv a with
    | none => simp [hLu0] at hLuA
    | some val0 =>
      rcases val0 with ⟨dA0, tA0⟩
      cases hLuRest : lookupDagConcatInputs vEnv hOut wOut as ds with
      | none => simp [hLu0, hLuRest] at hLuA
      | some tsARest =>
        simp only [hLu0, hLuRest] at hLuA
        split at hLuA
        · rename_i hCond0
          rcases hCond0 with ⟨rfl, hh0, hw0⟩
          cases hLuA
          cases tsC with
          | nil => exact False.elim hCci
          | cons elemC tsCRest =>
            rcases elemC with ⟨dC0, tC0⟩
            rcases hCci with ⟨rfl, ⟨cVal0, hsh0, hcEnv0, htC0Eq⟩, hCciRest⟩
            obtain ⟨cVal0', hsh0', hcEnv0', htA0Eq⟩ := hRel a c hAllR.1 dC0 tA0 hLu0
            have hValEq : cVal0' = cVal0 := Option.some.inj (hcEnv0'.symm.trans hcEnv0)
            subst hValEq
            unfold evalConcatPixel
            by_cases hc : ch < dC0.c ∧ dC0.h = hOut ∧ dC0.w = wOut
            · rw [dite_eq_left_of_eq_true (eq_true hc), dite_eq_left_of_eq_true (eq_true hc)]
              dsimp only
              rw [htA0Eq ⟨ch, hc.1⟩ ⟨r.val, hc.2.1.symm ▸ r.isLt⟩ ⟨col.val, hc.2.2.symm ▸ col.isLt⟩,
                htC0Eq ⟨ch, hc.1⟩ ⟨r.val, hc.2.1.symm ▸ r.isLt⟩ ⟨col.val, hc.2.2.symm ▸ col.isLt⟩]
            · rw [dite_eq_right_of_eq_false (eq_false hc), dite_eq_right_of_eq_false (eq_false hc)]
              exact evalConcatPixel_of_allRelated hRel hAllR.2 hLuRest hCciRest (ch - dC0.c) r col
        · cases hLuA
  | _, _, [], _ :: _, _, _, _, hAllR, _, _, _, _, _ | _, _, _ :: _, [], _, _, _, hAllR, _, _, _, _, _ => by
    cases hAllR
  | _, _, _ :: _, _ :: _, [], _, _, _, hLuA, _, _, _, _ => by cases hLuA
  | _, _, [], [], _ :: _, _, _, _, hLuA, _, _, _, _ => by cases hLuA
  | _, _, [], [], [], _ :: _, _, _, hLuA, _, _, _, _ => by cases hLuA
  | _, _, [], [], [], [], _ :: _, _, _, hCci, _, _, _ => False.elim hCci

private theorem validateDagNodes_sound :
    ∀ {cnodes : List DagAneNode} {anodes : List DagAneNode}
      {sEnv sEnvOut : List (ValueId × TensorDims)}
      {rel relFinal : List (ValueId × ValueId)} {vEnv vEnvFinal : DagEnv} {cEnvFinal : Env UInt16},
      (∀ cn ∈ cnodes, CoreNodeSatisfied cEnvFinal cn) →
      DagNodesValid sEnv anodes sEnvOut →
      RelDomainIn sEnv rel →
      RelMatchesCore rel vEnv cEnvFinal →
      validateDagNodes cnodes rel anodes = .ok relFinal →
      evalDagNodes vEnv anodes = some vEnvFinal →
      RelMatchesCore relFinal vEnvFinal cEnvFinal
  | _, [], _, _, rel, relFinal, vEnv, vEnvFinal, _, _, _, _, hRel, hVal, hEv => by
    cases hVal; cases hEv; exact hRel
  | cnodes, an :: rest, sEnv, sEnvOut, rel, relFinal, vEnv, vEnvFinal, cEnvFinal,
    hSat, ⟨hndV, hrestV⟩, hDom, hRel, hVal, hEv => by
    unfold validateDagNodes at hVal
    obtain ⟨cOutIds, hFind, hValRest⟩ := except_bind_ok_c2a hVal
    unfold evalDagNodes at hEv
    cases hEv1 : evalDagNode vEnv an with
    | none => simp [hEv1] at hEv
    | some vEnv' =>
      simp only [hEv1] at hEv
      have hFreshOut : lookupShape sEnv an.outId = none := by
        cases an with
        | unary _ _ _ _ => exact hndV.2.2.2.1
        | binary _ _ _ _ _ _ _ _ => exact hndV.2.2.2.1
        | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hndV.2.2.2.1
        | pePool _ _ _ _ _ _ _ _ _ _ _ => exact hndV.2.2.2.1
        | nePool _ _ _ _ _ _ _ _ _ _ _ => exact hndV.2.2.2.1
        | cSlice _ _ _ _ _ => exact hndV.2.2.2.1
        | cConcat _ _ _ _ => exact hndV.2.2.2.1
        | peReduce _ _ _ _ _ _ _ => exact hndV.2.2.2.1
        | neChannelReduce _ _ _ _ _ => exact hndV.2.2.2.1
        | reshape _ _ _ _ _ => exact hndV.2.2.2.1
        | transpose _ _ _ _ _ => exact hndV.2.2.2.1
        | matmulTr _ _ _ _ _ => exact hndV.2.2.2.1
        | neMatmul _ _ _ _ _ _ _ _ _ _ => exact hndV.2.2.2.2.2.2.2.1
        | matmulJoin _ _ _ _ _ _ => exact hndV.2.2.2.1
      have hNotInRel : ∀ cVid, (an.outId, cVid) ∉ rel := by
        intro cVid hmem
        have hsome := hDom (an.outId, cVid) hmem
        simp [hFreshOut] at hsome
      have hDom' : RelDomainIn ((an.outId, an.outDims) :: sEnv)
          ((cOutIds.map fun cOut => (an.outId, cOut)) ++ rel) := by
        intro p hp
        rcases List.mem_append.mp hp with hpNew | hpOld
        · rw [List.mem_map] at hpNew
          rcases hpNew with ⟨cOut, _, rfl⟩
          simp [lookupShape]
        · have hne : (an.outId == p.1) = false := by
            cases hb : (an.outId == p.1)
            · rfl
            · exfalso
              have heq : an.outId = p.1 := beq_iff_eq.mp hb
              have hsome := hDom p hpOld
              rw [← heq, hFreshOut] at hsome
              simp at hsome
          unfold lookupShape
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          exact hDom p hpOld
      have hRel' : RelMatchesCore ((cOutIds.map fun cOut => (an.outId, cOut)) ++ rel) vEnv' cEnvFinal := by
        cases an with
        | unary aIn aOut aDims aOp =>
          unfold findMatchingCoreNodes at hFind
          dsimp only at hFind
          split at hFind
          · cases hFind
          · cases hFind
            unfold evalDagNode at hEv1
            cases hluV : lookupDagVal vEnv aIn with
            | none => simp [hluV] at hEv1
            | some val =>
              rcases val with ⟨dIn, tIn⟩
              simp only [hluV] at hEv1
              split at hEv1
              · rename_i hdEq
                subst hdEq
                cases hEv1
                intro aVid cVid hIsRel d t hlv
                rw [isRelated_iff] at hIsRel
                unfold lookupDagVal at hlv
                by_cases heq : aOut == aVid
                · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm
                  subst hAVidEq
                  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv
                  cases hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew
                    rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                    injection hPair with _ hCOutEq
                    subst hCOutEq
                    rw [List.mem_map] at hcOutMem
                    rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                    rw [List.mem_filter] at hcnFilt
                    rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                    obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCoreUnary_spec hcnPred
                    have hCnSat := hSat cn hcnMem
                    rw [hCnEq] at hCnSat
                    rcases hCnSat with ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
                    obtain ⟨cValIn, hInSh, hInEnv, hInEq⟩ := hRel aIn cIn hInRel dIn tIn hluV
                    have hTxEq : cValIn = txVal := Option.some.inj (hInEnv.symm.trans hTxEnv)
                    subst hTxEq
                    refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                    rw [hCoreEq ch r col, ← hInEq ch r col]
                  · exact absurd hOld (hNotInRel cVid)
                · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew
                    rcases hNew with ⟨_, _, hPair⟩
                    injection hPair with hAOutEq _
                    dsimp only [DagAneNode.outId] at hAOutEq
                    subst hAOutEq; simp at heq
                  · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
              · cases hEv1
        | binary aX aZ aOut aXDims aZDims aOutDims aOp rev =>
          unfold findMatchingCoreNodes at hFind
          cases rev with
          | true => simp at hFind
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hFind
            split at hFind
            · cases hFind
            · cases hFind
              unfold evalDagNode at hEv1
              cases hluVX : lookupDagVal vEnv aX with
              | none => simp [hluVX] at hEv1
              | some valX =>
                cases hluVZ : lookupDagVal vEnv aZ with
                | none => simp [hluVX, hluVZ] at hEv1
                | some valZ =>
                  rcases valX with ⟨dx, tx⟩
                  rcases valZ with ⟨dz, tz⟩
                  simp only [hluVX, hluVZ] at hEv1
                  split at hEv1
                  · rename_i hdEqs
                    rcases hdEqs with ⟨rfl, rfl, houtEq⟩
                    split at hEv1
                    · rename_i hbA
                      cases hEv1
                      intro aVid cVid hIsRel d t hlv
                      rw [isRelated_iff] at hIsRel
                      unfold lookupDagVal at hlv
                      by_cases heq : aOut == aVid
                      · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm
                        subst hAVidEq
                        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv
                        cases hlv
                        rcases List.mem_append.mp hIsRel with hNew | hOld
                        · rw [List.mem_map] at hNew
                          rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                          injection hPair with _ hCOutEq
                          subst hCOutEq
                          rw [List.mem_map] at hcOutMem
                          rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                          rw [List.mem_filter] at hcnFilt
                          rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                          obtain ⟨cX, cZ, hXRel, hZRel, hCnEq⟩ := matchesCoreBinary_spec hcnPred
                          have hCnSat := hSat cn hcnMem
                          rw [hCnEq] at hCnSat
                          rcases hCnSat with ⟨_, txVal, tzVal, tyVal, hxSh, hzSh, hySh, hbxC, hbzC,
                            hTxEnv, hTzEnv, hTyEnv, hCoreEq⟩
                          obtain ⟨cValX, hxSh', hXEnv, hXEq⟩ := hRel aX cX hXRel dx tx hluVX
                          obtain ⟨cValZ, hzSh', hZEnv, hZEq⟩ := hRel aZ cZ hZRel dz tz hluVZ
                          have hTxEq : cValX = txVal := Option.some.inj (hXEnv.symm.trans hTxEnv)
                          have hTzEq : cValZ = tzVal := Option.some.inj (hZEnv.symm.trans hTzEnv)
                          subst hTxEq; subst hTzEq
                          refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                          simp only [Bool.false_eq_true, ↓reduceIte]
                          rw [hCoreEq ch r col]
                          have hEqX : tx.bget hbA.1 ch r col =
                              (tensorValToTensor dx cValX hxSh).bget hbxC ch r col := by
                            unfold Tensor.bget; exact hXEq _ _ _
                          have hEqZ : tz.bget hbA.2 ch r col =
                              (tensorValToTensor dz cValZ hzSh).bget hbzC ch r col := by
                            unfold Tensor.bget; exact hZEq _ _ _
                          rw [hEqX, hEqZ]
                        · exact absurd hOld (hNotInRel cVid)
                      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                        rcases List.mem_append.mp hIsRel with hNew | hOld
                        · rw [List.mem_map] at hNew
                          rcases hNew with ⟨_, _, hPair⟩
                          injection hPair with hAOutEq _
                          dsimp only [DagAneNode.outId] at hAOutEq
                          subst hAOutEq; simp at heq
                        · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
                    · cases hEv1
                  · cases hEv1
        | neConv aIn aOut aInDims aOutDims aKh aKw aSy aSx aPt aPl aIsDw aWeights aBias? aAct =>
          unfold findMatchingCoreNodes at hFind
          dsimp only at hFind
          split at hFind
          · cases hFind
          · cases hFind
            unfold evalDagNode at hEv1
            cases hluV : lookupDagVal vEnv aIn with
            | none => simp [hluV] at hEv1
            | some val =>
              rcases val with ⟨dIn, tIn⟩
              simp only [hluV] at hEv1
              cases hEff : effectiveConvBias? aOutDims.c aBias? aAct with
              | none => simp [hEff] at hEv1
              | some effBias? =>
                simp only [hEff] at hEv1
                split at hEv1
                · rename_i hdEq
                  subst hdEq
                  cases hEv1
                  intro aVid cVid hIsRel d t hlv
                  rw [isRelated_iff] at hIsRel
                  unfold lookupDagVal at hlv
                  by_cases heq : aOut == aVid
                  · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm
                    subst hAVidEq
                    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv
                    cases hlv
                    rcases List.mem_append.mp hIsRel with hNew | hOld
                    · rw [List.mem_map] at hNew
                      rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                      injection hPair with _ hCOutEq
                      subst hCOutEq
                      rw [List.mem_map] at hcOutMem
                      rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                      rw [List.mem_filter] at hcnFilt
                      rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                      obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCoreNeConv_spec hcnPred
                      have hCnSat := hSat cn hcnMem
                      rw [hCnEq] at hCnSat
                      rcases hCnSat with ⟨effBias?', hEff', txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
                      have hEffEq : effBias?' = effBias? := Option.some.inj (hEff'.symm.trans hEff)
                      subst hEffEq
                      obtain ⟨cValIn, hInSh, hInEnv, hInEq⟩ := hRel aIn cIn hInRel dIn tIn hluV
                      have hTxEq : cValIn = txVal := Option.some.inj (hInEnv.symm.trans hTxEnv)
                      subst hTxEq
                      refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                      rw [hCoreEq ch r col]
                      exact congrArg aAct.eval (evalNeConvPixel_congr rfl (fun _ _ _ _ _ => rfl)
                        (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) fun ci _ y hy x hx => by
                          by_cases hch : (if aIsDw then ch.val else ci) < dIn.c
                          · simp only [hch, hy, hx, and_self, ↓reduceDIte]
                            exact hInEq ⟨_, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩
                          · simp [hch])
                    · exact absurd hOld (hNotInRel cVid)
                  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                    rcases List.mem_append.mp hIsRel with hNew | hOld
                    · rw [List.mem_map] at hNew
                      rcases hNew with ⟨_, _, hPair⟩
                      injection hPair with hAOutEq _
                      dsimp only [DagAneNode.outId] at hAOutEq
                      subst hAOutEq; simp at heq
                    · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
                · cases hEv1
        | pePool aIn aOut aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind =>
          unfold findMatchingCoreNodes at hFind; dsimp only at hFind
          split at hFind
          · cases hFind
          · cases hFind
            unfold evalDagNode at hEv1
            cases hluV : lookupDagVal vEnv aIn with
            | none => simp [hluV] at hEv1
            | some val =>
              rcases val with ⟨dIn, tIn⟩
              simp only [hluV] at hEv1
              split at hEv1
              · rename_i hdEq; subst hdEq; cases hEv1
                intro aVid cVid hIsRel d t hlv
                rw [isRelated_iff] at hIsRel; unfold lookupDagVal at hlv
                by_cases heq : aOut == aVid
                · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm; subst hAVidEq
                  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv; cases hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                    injection hPair with _ hCOutEq; subst hCOutEq
                    rw [List.mem_map] at hcOutMem; rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                    rw [List.mem_filter] at hcnFilt; rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                    obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCorePePool_spec hcnPred
                    have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
                    rcases hCnSat with ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
                    obtain ⟨cValIn, hInSh, hInEnv, hInEq⟩ := hRel aIn cIn hInRel dIn tIn hluV
                    have hTxEq : cValIn = txVal := Option.some.inj (hInEnv.symm.trans hTxEnv); subst hTxEq
                    refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                    rw [hCoreEq ch r col]
                    exact evalPePoolPixel_congr (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) fun y hy x hx => by
                      by_cases hch : ch.val < dIn.c
                      · simp only [hch, hy, hx, and_self, ↓reduceDIte]; exact hInEq ⟨ch.val, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩
                      · simp [hch]
                  · exact absurd hOld (hNotInRel cVid)
                · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨_, _, hPair⟩
                    injection hPair with hAOutEq _; dsimp only [DagAneNode.outId] at hAOutEq
                    subst hAOutEq; simp at heq
                  · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
              · cases hEv1
        | nePool aIn aOut aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind =>
          unfold findMatchingCoreNodes at hFind; dsimp only at hFind
          split at hFind
          · cases hFind
          · cases hFind
            unfold evalDagNode at hEv1
            cases hluV : lookupDagVal vEnv aIn with
            | none => simp [hluV] at hEv1
            | some val =>
              rcases val with ⟨dIn, tIn⟩
              simp only [hluV] at hEv1
              split at hEv1
              · rename_i hdEq; subst hdEq; cases hEv1
                intro aVid cVid hIsRel d t hlv
                rw [isRelated_iff] at hIsRel; unfold lookupDagVal at hlv
                by_cases heq : aOut == aVid
                · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm; subst hAVidEq
                  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv; cases hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                    injection hPair with _ hCOutEq; subst hCOutEq
                    rw [List.mem_map] at hcOutMem; rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                    rw [List.mem_filter] at hcnFilt; rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                    obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCoreNePool_spec hcnPred
                    have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
                    rcases hCnSat with ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
                    obtain ⟨cValIn, hInSh, hInEnv, hInEq⟩ := hRel aIn cIn hInRel dIn tIn hluV
                    have hTxEq : cValIn = txVal := Option.some.inj (hInEnv.symm.trans hTxEnv); subst hTxEq
                    refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                    rw [hCoreEq ch r col]
                    exact evalNePoolPixel_congr (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) fun y hy x hx => by
                      by_cases hch : ch.val < dIn.c
                      · simp only [hch, hy, hx, and_self, ↓reduceDIte]; exact hInEq ⟨ch.val, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩
                      · simp [hch]
                  · exact absurd hOld (hNotInRel cVid)
                · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨_, _, hPair⟩
                    injection hPair with hAOutEq _; dsimp only [DagAneNode.outId] at hAOutEq
                    subst hAOutEq; simp at heq
                  · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
              · cases hEv1
        | cSlice aIn aOut aInDims aOutDims aCStart =>
          unfold findMatchingCoreNodes at hFind; dsimp only at hFind
          split at hFind
          · cases hFind
          · cases hFind
            unfold evalDagNode at hEv1
            cases hluV : lookupDagVal vEnv aIn with
            | none => simp [hluV] at hEv1
            | some val =>
              rcases val with ⟨dIn, tIn⟩
              simp only [hluV] at hEv1
              split at hEv1
              · rename_i hCond; rcases hCond with ⟨rfl, hh, hw, hcb⟩; cases hEv1
                intro aVid cVid hIsRel d t hlv
                rw [isRelated_iff] at hIsRel; unfold lookupDagVal at hlv
                by_cases heq : aOut == aVid
                · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm; subst hAVidEq
                  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv; cases hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                    injection hPair with _ hCOutEq; subst hCOutEq
                    rw [List.mem_map] at hcOutMem; rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                    rw [List.mem_filter] at hcnFilt; rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                    obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCoreCSlice_spec hcnPred
                    have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
                    rcases hCnSat with ⟨_, _, _, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
                    obtain ⟨cValIn, hInSh, hInEnv, hInEq⟩ := hRel aIn cIn hInRel dIn tIn hluV
                    have hTxEq : cValIn = txVal := Option.some.inj (hInEnv.symm.trans hTxEnv); subst hTxEq
                    refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                    rw [hCoreEq ch r col]
                    exact hInEq ⟨aCStart + ch.val, by omega⟩ ⟨r.val, by omega⟩ ⟨col.val, by omega⟩
                  · exact absurd hOld (hNotInRel cVid)
                · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨_, _, hPair⟩
                    injection hPair with hAOutEq _; dsimp only [DagAneNode.outId] at hAOutEq
                    subst hAOutEq; simp at heq
                  · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
              · cases hEv1
        | cConcat aInIds aOut aInDims aOutDims =>
          unfold findMatchingCoreNodes at hFind; dsimp only at hFind
          split at hFind
          · cases hFind
          · cases hFind
            unfold evalDagNode at hEv1
            cases hluC : lookupDagConcatInputs vEnv aOutDims.h aOutDims.w aInIds aInDims with
            | none => simp [hluC] at hEv1
            | some tsA =>
              simp only [hluC, Option.some.injEq] at hEv1
              subst hEv1
              intro aVid cVid hIsRel d t hlv
              rw [isRelated_iff] at hIsRel; unfold lookupDagVal at hlv
              by_cases heq : aOut == aVid
              · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm; subst hAVidEq
                simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv; cases hlv
                rcases List.mem_append.mp hIsRel with hNew | hOld
                · rw [List.mem_map] at hNew; rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                  injection hPair with _ hCOutEq; subst hCOutEq
                  rw [List.mem_map] at hcOutMem; rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                  rw [List.mem_filter] at hcnFilt; rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                  obtain ⟨cInIds, hAllR, hCnEq⟩ := matchesCoreCConcat_spec hcnPred
                  have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
                  rcases hCnSat with ⟨tyVal, hySh, tsC, hTyEnv, hCci, hCoreEq⟩
                  refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                  rw [hCoreEq ch r col]
                  exact evalConcatPixel_of_allRelated hRel hAllR hluC hCci ch.val r col
                · exact absurd hOld (hNotInRel cVid)
              · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                rcases List.mem_append.mp hIsRel with hNew | hOld
                · rw [List.mem_map] at hNew; rcases hNew with ⟨_, _, hPair⟩
                  injection hPair with hAOutEq _; dsimp only [DagAneNode.outId] at hAOutEq
                  subst hAOutEq; simp at heq
                · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
        | peReduce aIn aOut aInDims aOutDims aRc aRh aKind =>
          unfold findMatchingCoreNodes at hFind; dsimp only at hFind
          split at hFind
          · cases hFind
          · cases hFind
            unfold evalDagNode at hEv1
            cases hluV : lookupDagVal vEnv aIn with
            | none => simp [hluV] at hEv1
            | some val =>
              rcases val with ⟨dIn, tIn⟩
              simp only [hluV] at hEv1
              split at hEv1
              · rename_i hdEq; subst hdEq; cases hEv1
                intro aVid cVid hIsRel d t hlv
                rw [isRelated_iff] at hIsRel; unfold lookupDagVal at hlv
                by_cases heq : aOut == aVid
                · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm; subst hAVidEq
                  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv; cases hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                    injection hPair with _ hCOutEq; subst hCOutEq
                    rw [List.mem_map] at hcOutMem; rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                    rw [List.mem_filter] at hcnFilt; rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                    obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCorePeReduce_spec hcnPred
                    have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
                    rcases hCnSat with ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
                    obtain ⟨cValIn, hInSh, hInEnv, hInEq⟩ := hRel aIn cIn hInRel dIn tIn hluV
                    have hTxEq : cValIn = txVal := Option.some.inj (hInEnv.symm.trans hTxEnv); subst hTxEq
                    refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                    have htEq : tIn = tensorValToTensor dIn cValIn hxSh := by
                      funext c0 r0 col0; exact hInEq c0 r0 col0
                    rw [htEq, hCoreEq ch r col]
                  · exact absurd hOld (hNotInRel cVid)
                · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨_, _, hPair⟩
                    injection hPair with hAOutEq _; dsimp only [DagAneNode.outId] at hAOutEq
                    subst hAOutEq; simp at heq
                  · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
              · cases hEv1
        | neChannelReduce aIn aOut aInDims aOutDims aKind =>
          unfold findMatchingCoreNodes at hFind; dsimp only at hFind
          split at hFind
          · cases hFind
          · cases hFind
            unfold evalDagNode at hEv1
            cases hluV : lookupDagVal vEnv aIn with
            | none => simp [hluV] at hEv1
            | some val =>
              rcases val with ⟨dIn, tIn⟩
              simp only [hluV] at hEv1
              split at hEv1
              · rename_i hdEq; subst hdEq; cases hEv1
                intro aVid cVid hIsRel d t hlv
                rw [isRelated_iff] at hIsRel; unfold lookupDagVal at hlv
                by_cases heq : aOut == aVid
                · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm; subst hAVidEq
                  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv; cases hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                    injection hPair with _ hCOutEq; subst hCOutEq
                    rw [List.mem_map] at hcOutMem; rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                    rw [List.mem_filter] at hcnFilt; rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                    obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCoreNeChannelReduce_spec hcnPred
                    have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
                    rcases hCnSat with ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
                    obtain ⟨cValIn, hInSh, hInEnv, hInEq⟩ := hRel aIn cIn hInRel dIn tIn hluV
                    have hTxEq : cValIn = txVal := Option.some.inj (hInEnv.symm.trans hTxEnv); subst hTxEq
                    refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                    have htEq : tIn = tensorValToTensor dIn cValIn hxSh := by
                      funext c0 r0 col0; exact hInEq c0 r0 col0
                    rw [htEq, hCoreEq ch r col]
                  · exact absurd hOld (hNotInRel cVid)
                · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨_, _, hPair⟩
                    injection hPair with hAOutEq _; dsimp only [DagAneNode.outId] at hAOutEq
                    subst hAOutEq; simp at heq
                  · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
              · cases hEv1
        | reshape aIn aOut aInDims aOutDims aApplyNorm =>
          unfold findMatchingCoreNodes at hFind
          dsimp only at hFind
          split at hFind
          · cases hFind
          · cases hFind
            unfold evalDagNode at hEv1
            cases hluV : lookupDagVal vEnv aIn with
            | none => simp [hluV] at hEv1
            | some val =>
              rcases val with ⟨dIn, tIn⟩
              simp only [hluV] at hEv1
              split at hEv1
              · rename_i hCond
                rcases hCond with ⟨rfl, hinC, hinH, hinW, hCnt⟩
                cases hEv1
                intro aVid cVid hIsRel d t hlv
                rw [isRelated_iff] at hIsRel; unfold lookupDagVal at hlv
                by_cases heq : aOut == aVid
                · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm; subst hAVidEq
                  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv; cases hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                    injection hPair with _ hCOutEq; subst hCOutEq
                    rw [List.mem_map] at hcOutMem; rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                    rw [List.mem_filter] at hcnFilt; rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                    obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCoreReshape_spec hcnPred
                    have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
                    rcases hCnSat with ⟨_, _, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
                    obtain ⟨cValIn, hInSh, hInEnv, hInEq⟩ := hRel aIn cIn hInRel dIn tIn hluV
                    have hTxEq : cValIn = txVal := Option.some.inj (hInEnv.symm.trans hTxEnv); subst hTxEq
                    refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                    have htEq : tIn = tensorValToTensor dIn cValIn hxSh := by
                      funext c0 r0 col0; exact hInEq c0 r0 col0
                    rw [htEq, hCoreEq ch r col]
                  · exact absurd hOld (hNotInRel cVid)
                · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨_, _, hPair⟩
                    injection hPair with hAOutEq _; dsimp only [DagAneNode.outId] at hAOutEq
                    subst hAOutEq; simp at heq
                  · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
              · cases hEv1
        | transpose aIn aOut aInDims aOutDims aPerm =>
          unfold findMatchingCoreNodes at hFind
          dsimp only at hFind
          split at hFind
          · cases hFind
          · cases hFind
            unfold evalDagNode at hEv1
            cases hluV : lookupDagVal vEnv aIn with
            | none => simp [hluV] at hEv1
            | some val =>
              rcases val with ⟨dIn, tIn⟩
              simp only [hluV] at hEv1
              split at hEv1
              · rename_i hdEq; subst hdEq; cases hEv1
                have hAOutC : aOutDims.c = dimAt dIn aPerm[1]! := hndV.2.2.2.2.2.2.2.2.2.2.2.1
                have hAOutH : aOutDims.h = dimAt dIn aPerm[2]! := hndV.2.2.2.2.2.2.2.2.2.2.2.2.1
                have hAOutW : aOutDims.w = dimAt dIn aPerm[3]! := hndV.2.2.2.2.2.2.2.2.2.2.2.2.2
                intro aVid cVid hIsRel d t hlv
                rw [isRelated_iff] at hIsRel; unfold lookupDagVal at hlv
                by_cases heq : aOut == aVid
                · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm; subst hAVidEq
                  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv; cases hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                    injection hPair with _ hCOutEq; subst hCOutEq
                    rw [List.mem_map] at hcOutMem; rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                    rw [List.mem_filter] at hcnFilt; rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                    obtain ⟨cIn, cPerm, hInRel, hPermEqv, hCnEq⟩ := matchesCoreTranspose_spec hcnPred
                    have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
                    rcases hCnSat with ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
                    obtain ⟨cValIn, hInSh, hInEnv, hInEq⟩ := hRel aIn cIn hInRel dIn tIn hluV
                    have hTxEq : cValIn = txVal := Option.some.inj (hInEnv.symm.trans hTxEnv); subst hTxEq
                    refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                    have htEq : tIn = tensorValToTensor dIn cValIn hxSh := by
                      funext c0 r0 col0; exact hInEq c0 r0 col0
                    have ⟨hC1, hC2, hC3⟩ := permsEquivOnDims_transposeReadCoord hPermEqv hAOutC hAOutH hAOutW ch r col
                    rw [htEq, hCoreEq ch r col]
                    dsimp only
                    by_cases hB1 : transposeReadCoord aPerm ch.val r.val col.val 1 < dIn.c ∧
                        transposeReadCoord aPerm ch.val r.val col.val 2 < dIn.h ∧
                        transposeReadCoord aPerm ch.val r.val col.val 3 < dIn.w
                    · have hB2 : transposeReadCoord cPerm ch.val r.val col.val 1 < dIn.c ∧
                          transposeReadCoord cPerm ch.val r.val col.val 2 < dIn.h ∧
                          transposeReadCoord cPerm ch.val r.val col.val 3 < dIn.w := by
                        rw [← hC1, ← hC2, ← hC3]; exact hB1
                      rw [dite_eq_left hB1, dite_eq_left hB2]
                      congr 1 <;> (apply Fin.ext; first | exact hC1 | exact hC2 | exact hC3)
                    · have hB2 : ¬(transposeReadCoord cPerm ch.val r.val col.val 1 < dIn.c ∧
                          transposeReadCoord cPerm ch.val r.val col.val 2 < dIn.h ∧
                          transposeReadCoord cPerm ch.val r.val col.val 3 < dIn.w) := by
                        intro h; apply hB1; rw [hC1, hC2, hC3]; exact h
                      rw [dite_eq_right hB1, dite_eq_right hB2]
                  · exact absurd hOld (hNotInRel cVid)
                · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨_, _, hPair⟩
                    injection hPair with hAOutEq _; dsimp only [DagAneNode.outId] at hAOutEq
                    subst hAOutEq; simp at heq
                  · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
              · cases hEv1
        | matmulTr aIn aOut aHeads aRows aCols =>
          unfold findMatchingCoreNodes at hFind
          dsimp only at hFind
          split at hFind
          · cases hFind
          · cases hFind
            unfold evalDagNode at hEv1
            cases hluV : lookupDagVal vEnv aIn with
            | none => simp [hluV] at hEv1
            | some val =>
              rcases val with ⟨dIn, tIn⟩
              simp only [hluV] at hEv1
              split at hEv1
              · rename_i hCond
                rcases hCond with ⟨rfl, _, _, _⟩
                cases hEv1
                intro aVid cVid hIsRel d t hlv
                rw [isRelated_iff] at hIsRel; unfold lookupDagVal at hlv
                by_cases heq : aOut == aVid
                · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm; subst hAVidEq
                  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv; cases hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                    injection hPair with _ hCOutEq; subst hCOutEq
                    rw [List.mem_map] at hcOutMem; rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                    rw [List.mem_filter] at hcnFilt; rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                    obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCoreMatmulTr_spec hcnPred
                    have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
                    rcases hCnSat with ⟨_, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
                    obtain ⟨cValIn, hInSh, hInEnv, hInEq⟩ := hRel aIn cIn hInRel _ tIn hluV
                    have hTxEq : cValIn = txVal := Option.some.inj (hInEnv.symm.trans hTxEnv); subst hTxEq
                    refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                    have htEq : tIn = tensorValToTensor _ cValIn hxSh := by
                      funext c0 r0 col0; exact hInEq c0 r0 col0
                    rw [htEq, hCoreEq ch r col]
                  · exact absurd hOld (hNotInRel cVid)
                · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨_, _, hPair⟩
                    injection hPair with hAOutEq _; dsimp only [DagAneNode.outId] at hAOutEq
                    subst hAOutEq; simp at heq
                  · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
              · cases hEv1
        | neMatmul aA aB aOut aHeads aM aK aN aM0 aTotalM aScaleBits =>
          unfold findMatchingCoreNodes at hFind
          dsimp only at hFind
          split at hFind
          · cases hFind
          · cases hFind
            unfold evalDagNode at hEv1
            cases hluA : lookupDagVal vEnv aA with
            | none => simp [hluA] at hEv1
            | some valA =>
              cases hluB : lookupDagVal vEnv aB with
              | none => simp [hluA, hluB] at hEv1
              | some valB =>
                rcases valA with ⟨da, ta⟩
                rcases valB with ⟨db, tb⟩
                simp only [hluA, hluB] at hEv1
                split at hEv1
                · rename_i hCond
                  rcases hCond with ⟨rfl, rfl, _, _, _⟩
                  cases hEv1
                  intro aVid cVid hIsRel d t hlv
                  rw [isRelated_iff] at hIsRel; unfold lookupDagVal at hlv
                  by_cases heq : aOut == aVid
                  · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm; subst hAVidEq
                    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv; cases hlv
                    rcases List.mem_append.mp hIsRel with hNew | hOld
                    · rw [List.mem_map] at hNew; rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                      injection hPair with _ hCOutEq; subst hCOutEq
                      rw [List.mem_map] at hcOutMem; rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                      rw [List.mem_filter] at hcnFilt; rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                      obtain ⟨cA, cB, hARel, hBRel, hCnEq⟩ := matchesCoreNeMatmul_spec hcnPred
                      have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
                      rcases hCnSat with ⟨_, taVal, tbVal, tyVal, haSh, hbSh, hySh, hAEnv, hBEnv, hTyEnv, hCoreEq⟩
                      obtain ⟨cValA, hASh', hAEnv', hAEq⟩ := hRel aA cA hARel _ ta hluA
                      obtain ⟨cValB, hBSh', hBEnv', hBEq⟩ := hRel aB cB hBRel _ tb hluB
                      have hTaEq : cValA = taVal := Option.some.inj (hAEnv'.symm.trans hAEnv); subst hTaEq
                      have hTbEq : cValB = tbVal := Option.some.inj (hBEnv'.symm.trans hBEnv); subst hTbEq
                      refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                      have htaEq : ta = tensorValToTensor _ cValA haSh := by funext c0 r0 col0; exact hAEq c0 r0 col0
                      have htbEq : tb = tensorValToTensor _ cValB hbSh := by funext c0 r0 col0; exact hBEq c0 r0 col0
                      rw [htaEq, htbEq, hCoreEq ch r col]
                    · exact absurd hOld (hNotInRel cVid)
                  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                    rcases List.mem_append.mp hIsRel with hNew | hOld
                    · rw [List.mem_map] at hNew; rcases hNew with ⟨_, _, hPair⟩
                      injection hPair with hAOutEq _; dsimp only [DagAneNode.outId] at hAOutEq
                      subst hAOutEq; simp at heq
                    · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
                · cases hEv1
        | matmulJoin aInIds aOut aHeads aTotalM aN aSliceMs =>
          unfold findMatchingCoreNodes at hFind
          dsimp only at hFind
          split at hFind
          · cases hFind
          · cases hFind
            unfold evalDagNode at hEv1
            cases hluJ : lookupDagMatmulJoinInputs vEnv aHeads aN aInIds aSliceMs with
            | none => simp [hluJ] at hEv1
            | some tsA =>
              simp only [hluJ] at hEv1
              split at hEv1
              · rename_i hTotPos
                cases hEv1
                intro aVid cVid hIsRel d t hlv
                rw [isRelated_iff] at hIsRel; unfold lookupDagVal at hlv
                by_cases heq : aOut == aVid
                · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm; subst hAVidEq
                  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv; cases hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                    injection hPair with _ hCOutEq; subst hCOutEq
                    rw [List.mem_map] at hcOutMem; rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                    rw [List.mem_filter] at hcnFilt; rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                    obtain ⟨cInIds, hAllRel, hCnEq⟩ := matchesCoreMatmulJoin_spec hcnPred
                    have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
                    rcases hCnSat with ⟨_, tyVal, hySh, tsC, hTyEnv, hJoinC, hCoreEq⟩
                    refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                    rw [hCoreEq ch r col]
                    exact evalMatmulJoinPixel_of_allRelated hRel hAllRel hluJ hJoinC
                      (ch.val / aTotalM) (ch.val % aTotalM) col
                  · exact absurd hOld (hNotInRel cVid)
                · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew; rcases hNew with ⟨_, _, hPair⟩
                    injection hPair with hAOutEq _; dsimp only [DagAneNode.outId] at hAOutEq
                    subst hAOutEq; simp at heq
                  · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
              · cases hEv1
      have ⟨hDom'', hRel''⟩ := closeIdentitySlices_sound hSat hDom' hRel'
      exact validateDagNodes_sound hSat hrestV hDom'' hRel'' hValRest hEv

private theorem relMatchesCore_init_aux :
    ∀ {n : Nat} (fA fC : Fin n → DagAneInput)
      (xs : (i : Fin n) → Tensor UInt16 (fA i).dims)
      (cEnvFinal : Env UInt16),
      (List.ofFn fun i : Fin n => (fA i).id).Nodup →
      (∀ i : Fin n,
        ∃ (cVal : TensorVal UInt16) (hsh : cVal.shape = [1, (fA i).dims.c, (fA i).dims.h, (fA i).dims.w]),
          cEnvFinal (fC i).id = some cVal ∧
          ∀ ch r col, xs i ch r col = tensorValToTensor (fA i).dims cVal hsh ch r col) →
      RelMatchesCore
        (List.ofFn fun i : Fin n => ((fA i).id, (fC i).id))
        (List.ofFn fun i : Fin n => ((fA i).id, (⟨(fA i).dims, xs i⟩ : DagVal)))
        cEnvFinal
  | 0, _, _, _, _, _, _ => by
    intro aVid cVid hRel; simp [List.ofFn, isRelated] at hRel
  | k + 1, fA, fC, xs, cEnvFinal, hNd, hAll => by
    rw [List.ofFn_succ, List.nodup_cons] at hNd
    intro aVid cVid hRel d t hlv
    rw [isRelated_iff, List.ofFn_succ, List.mem_cons] at hRel
    rw [List.ofFn_succ, lookupDagVal] at hlv
    by_cases heq : (fA 0).id == aVid
    · have hAEq : aVid = (fA 0).id := (beq_iff_eq.mp heq).symm
      subst hAEq
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv
      cases hlv
      rcases hRel with hHead | hTail
      · injection hHead with _ hCEq
        subst hCEq
        exact hAll 0
      · exfalso
        rw [List.mem_ofFn] at hTail
        rcases hTail with ⟨j, hj⟩
        injection hj with hIdEq _
        apply hNd.1
        rw [List.mem_ofFn]
        exact ⟨j, hIdEq⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
      rcases hRel with hHead | hTail
      · injection hHead with hIdEq _
        simp [hIdEq] at heq
      · exact relMatchesCore_init_aux (fun i => fA i.succ) (fun i => fC i.succ)
          (fun i => xs i.succ) cEnvFinal hNd.2 (fun i => hAll i.succ)
          aVid cVid (isRelated_iff.mpr hTail) d t hlv

private theorem coreInputSurfacesList_ofFn :
    ∀ {n : Nat} (fC : Fin n → DagAneInput) (fS : Fin n → Machine.Surface UInt16) (env : Env UInt16),
      (∀ i : Fin n, coreInputSurface? (fC i) env = some (fS i)) →
      coreInputSurfacesList (List.ofFn fC) env = some (List.ofFn fS)
  | 0, _, _, _, _ => by simp [List.ofFn, coreInputSurfacesList]
  | k + 1, fC, fS, env, hAll => by
    rw [List.ofFn_succ, List.ofFn_succ, coreInputSurfacesList, hAll 0,
      coreInputSurfacesList_ofFn (fun i => fC i.succ) (fun i => fS i.succ) env (fun i => hAll i.succ)]

private theorem lookupShape_dagInputShapeEnv_of_nodup :
    ∀ {inps : List DagAneInput}, (inps.map (·.id)).Nodup →
      ∀ (i : Nat) (hi : i < inps.length),
        lookupShape (dagInputShapeEnv inps) inps[i].id = some inps[i].dims
  | [], _, _, hi => by cases hi
  | inp :: rest, hnd, i, hi => by
    rw [List.map_cons, List.nodup_cons] at hnd
    cases i with
    | zero => simp [dagInputShapeEnv, lookupShape]
    | succ k =>
      have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
      have hne : (inp.id == rest[k].id) = false := by
        cases hb : (inp.id == rest[k].id)
        · rfl
        · exfalso; apply hnd.1
          have heq : inp.id = rest[k].id := beq_iff_eq.mp hb
          rw [heq]; exact List.mem_map.mpr ⟨rest[k], List.getElem_mem hk, rfl⟩
      simp only [dagInputShapeEnv, lookupShape, List.getElem_cons_succ, hne, Bool.false_eq_true, ↓reduceIte]
      exact lookupShape_dagInputShapeEnv_of_nodup hnd.2 k hk

private theorem checkOutputsRelated_props {rel : List (ValueId × ValueId)} :
    ∀ {oi : Nat} {as cs : List DagAneOutput},
      checkOutputsRelated rel oi as cs = .ok () →
      as.length = cs.length ∧
      ∀ (k : Nat) (hk1 : k < as.length) (hk2 : k < cs.length),
        isRelated rel as[k].id cs[k].id = true ∧ as[k].dims = cs[k].dims
  | _, [], [], _ => ⟨rfl, fun _ hk1 _ => by cases hk1⟩
  | _, [], _ :: _, h => by cases h
  | _, _ :: _, [], h => by cases h
  | oi, a :: as, c :: cs, h => by
    unfold checkOutputsRelated at h
    split at h
    · cases h
    · rename_i hNotRel
      split at h
      · cases h
      · rename_i hNotDimNe
        have hRel : isRelated rel a.id c.id = true := by
          cases hr : isRelated rel a.id c.id with
          | true => rfl
          | false => simp [hr] at hNotRel
        have hDim : a.dims = c.dims := tensorDims_eq_of_not_bne_c2a hNotDimNe
        have ⟨hlen, hrest⟩ := checkOutputsRelated_props h
        refine ⟨by simp [hlen], fun k hk1 hk2 => ?_⟩
        cases k with
        | zero => exact ⟨hRel, hDim⟩
        | succ k' => exact hrest k' (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)

private theorem lookupAll_props {α : Type} {env : Env α} :
    ∀ {vs : List ValueId} {vals : List (TensorVal α)},
      lookupAll env vs = some vals →
      vals.length = vs.length ∧
      ∀ (k : Nat) (hk1 : k < vals.length) (hk2 : k < vs.length),
        env vs[k] = some vals[k]
  | [], vals, h => by cases h; exact ⟨rfl, fun _ hk1 _ => by cases hk1⟩
  | v :: vs, vals, h => by
    unfold lookupAll at h
    cases hv : env v with
    | none => simp [hv] at h
    | some tv =>
      cases hr : lookupAll env vs with
      | none => simp [hv, hr] at h
      | some rest =>
        simp only [hv, hr, Option.some.injEq] at h
        subst h
        have ⟨hlen, hrest⟩ := lookupAll_props hr
        refine ⟨by simp [hlen], fun k hk1 hk2 => ?_⟩
        cases k with
        | zero => exact hv
        | succ k' => exact hrest k' (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)

private theorem extractDagOutputs_ids :
    ∀ {env0 envFinal : List (ValueId × TensorDims)} {raw : List ValueId} {outs : List DagAneOutput},
      extractDagOutputs env0 envFinal raw = some outs →
      outs.length = raw.length ∧
      ∀ (k : Nat) (hk1 : k < outs.length) (hk2 : k < raw.length),
        outs[k].id = raw[k] ∧ lookupShape envFinal raw[k] = some outs[k].dims
  | _, _, [], outs, h => by cases h; exact ⟨rfl, fun _ hk1 _ => by cases hk1⟩
  | env0, envFinal, id :: rest, outs, h => by
    unfold extractDagOutputs at h
    split at h
    · cases h
    · cases ho : lookupShape envFinal id with
      | none => simp [ho] at h
      | some d =>
        cases hr : extractDagOutputs env0 envFinal rest with
        | none => simp [ho, hr] at h
        | some outs' =>
          simp only [ho, hr, Option.some.injEq] at h
          subst h
          have ⟨hlen, hrest⟩ := extractDagOutputs_ids hr
          refine ⟨by simp [hlen], fun k hk1 hk2 => ?_⟩
          cases k with
          | zero => exact ⟨rfl, ho⟩
          | succ k' => exact hrest k' (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)

private theorem initMultiDagEnv_shapesMatch_c2a (desc : MultiDagAneDesc) (xs : desc.Inputs) :
    EnvShapesMatch (dagInputShapeEnv desc.inputs.toList) (initMultiDagEnv desc xs) := by
  have hAux : ∀ {n : Nat} (f : Fin n → DagAneInput)
      (g : (i : Fin n) → Tensor UInt16 (f i).dims) (v : ValueId) (d : TensorDims),
      lookupShape (dagInputShapeEnv (List.ofFn f)) v = some d →
      ∃ t : Tensor UInt16 d,
        lookupDagVal (List.ofFn fun i : Fin n => ((f i).id, (⟨(f i).dims, g i⟩ : DagVal))) v =
          some ⟨d, t⟩ := by
    intro n; induction n with
    | zero => intro _ _ _ _ hl; simp [List.ofFn, dagInputShapeEnv, lookupShape] at hl
    | succ k ih =>
      intro f g v d hl
      rw [List.ofFn_succ, dagInputShapeEnv, lookupShape] at hl
      rw [List.ofFn_succ, lookupDagVal]
      by_cases hEq : (f 0).id == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
        subst hl; exact ⟨g 0, rfl⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
        exact ih (fun i => f i.succ) (fun i => g i.succ) v d hl
  intro v d hl
  have hToList : desc.inputs.toList = List.ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) := by
    apply List.ext_getElem <;> simp
  rw [hToList] at hl
  exact hAux (fun i => desc.inputs[i]) xs v d hl

private theorem validateCoreToAne_multi_inputs_aux
    {inps : List DagAneInput} {adesc : MultiDagAneDesc} {cdesc : MultiCoreDagDesc}
    {env cEnvFinal : Env UInt16} {rel0 : List (ValueId × ValueId)}
    (hCdescInps : cdesc.inputs.toList = inps)
    (hInNodup : (inps.map (·.id)).Nodup)
    (hInTyped : CoreEnvTyped (dagInputShapeEnv inps) env)
    (hPres0 : ∀ v d, lookupShape (dagInputShapeEnv inps) v = some d → cEnvFinal v = env v)
    (hAInNd : (adesc.inputs.toList.map (·.id)).Nodup)
    (hMatchIn : matchInputs adesc.inputs.toList cdesc.inputs.toList = .ok rel0) :
    ∃ (xs : adesc.Inputs),
      (coreInputSurfacesList cdesc.inputs.toList env).map List.toArray = some (adesc.inputSurfaces xs) ∧
      RelDomainIn (dagInputShapeEnv adesc.inputs.toList) rel0 ∧
      RelMatchesCore rel0 (initMultiDagEnv adesc xs) cEnvFinal ∧
      (EnvNonNaN env → ∀ (ii : Fin adesc.inputs.size)
        (ch : Fin adesc.inputs[ii].dims.c) (r : Fin adesc.inputs[ii].dims.h)
        (col : Fin adesc.inputs[ii].dims.w), isF16NaN (xs ii ch r col) = false) := by
  have ⟨hInLen, hInDims, hm0Zip⟩ := matchInputs_props hMatchIn
  have hInSz : adesc.inputs.size = cdesc.inputs.size := by
    simpa [Array.length_toList] using hInLen
  have hInDimsFin : ∀ i : Fin adesc.inputs.size,
      adesc.inputs[i].dims = (cdesc.inputs[i.val]'(by omega)).dims := fun i =>
    hInDims i.val (by simp) (by simp [← hInSz])
  let xs0 : adesc.Inputs := fun i =>
    let cInp := cdesc.inputs[i.val]'(by omega)
    match env cInp.id with
    | some t =>
      if hsh : t.shape = [1, adesc.inputs[i].dims.c, adesc.inputs[i].dims.h, adesc.inputs[i].dims.w] then
        tensorValToTensor adesc.inputs[i].dims t hsh
      else fun _ _ _ => 0
    | none => fun _ _ _ => 0
  have hEachIn : ∀ i : Fin adesc.inputs.size,
      ∃ (cVal : TensorVal UInt16)
        (hsh : cVal.shape = [1, adesc.inputs[i].dims.c, adesc.inputs[i].dims.h, adesc.inputs[i].dims.w]),
        env (cdesc.inputs[i.val]'(by omega)).id = some cVal ∧
        cEnvFinal (cdesc.inputs[i.val]'(by omega)).id = some cVal ∧
        xs0 i = tensorValToTensor adesc.inputs[i].dims cVal hsh ∧
        coreInputSurface? (cdesc.inputs[i.val]'(by omega)) env =
          some (surfaceOf adesc.inputs[i].dims (xs0 i)) := by
    intro i
    have hcLt : i.val < inps.length := by rw [← hCdescInps]; simp [← hInSz]
    have hInpEq : cdesc.inputs[i.val]'(by omega) = inps[i.val] := by
      rw [← Array.getElem_toList]; simp [hCdescInps]
    have hluS : lookupShape (dagInputShapeEnv inps) inps[i.val].id = some inps[i.val].dims :=
      lookupShape_dagInputShapeEnv_of_nodup hInNodup i.val hcLt
    obtain ⟨cVal, hcEnv, hcSh⟩ := hInTyped inps[i.val].id inps[i.val].dims hluS
    have hPresI : cEnvFinal inps[i.val].id = some cVal := by
      rw [hPres0 _ _ hluS]; exact hcEnv
    have hDimEqI : inps[i.val].dims = adesc.inputs[i].dims := by
      rw [← hInpEq]; exact (hInDimsFin i).symm
    have hcShA : cVal.shape = [1, adesc.inputs[i].dims.c, adesc.inputs[i].dims.h, adesc.inputs[i].dims.w] := by
      rw [← hDimEqI]; exact hcSh
    have hxsEq : xs0 i = tensorValToTensor adesc.inputs[i].dims cVal hcShA := by
      dsimp only [xs0]; rw [hInpEq, hcEnv]; simp only [hcShA, ↓reduceDIte]
    have hSurfEq : coreInputSurface? (cdesc.inputs[i.val]'(by omega)) env =
        some (surfaceOf adesc.inputs[i].dims (xs0 i)) := by
      rw [hInpEq]; unfold coreInputSurface?; rw [hcEnv]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hcSh), hxsEq]
      exact congrArg some (surfaceOf_tensorValToTensor_eq hDimEqI cVal hcSh hcShA)
    exact ⟨cVal, hcShA, hInpEq ▸ hcEnv, hInpEq ▸ hPresI, hxsEq, hSurfEq⟩
  have hrel0OfFn : rel0 = List.ofFn fun i : Fin adesc.inputs.size =>
      (adesc.inputs[i].id, (cdesc.inputs[i.val]'(by omega)).id) := by
    rw [hm0Zip]
    apply List.ext_getElem
    · simp [hInSz]
    · intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_zip, Array.getElem_toList,
        List.getElem_ofFn, Fin.getElem_fin]
  have hAInNdOfFn : (List.ofFn fun i : Fin adesc.inputs.size => adesc.inputs[i].id).Nodup := by
    have hEqList : (List.ofFn fun i : Fin adesc.inputs.size => adesc.inputs[i].id) =
        adesc.inputs.toList.map (·.id) := by
      apply List.ext_getElem <;> simp
    rw [hEqList]; exact hAInNd
  have hRel0 : RelMatchesCore rel0 (initMultiDagEnv adesc xs0) cEnvFinal := by
    rw [hrel0OfFn]; unfold initMultiDagEnv
    exact relMatchesCore_init_aux
      (fun i : Fin adesc.inputs.size => adesc.inputs[i])
      (fun i : Fin adesc.inputs.size => cdesc.inputs[i.val]'(by omega))
      xs0 cEnvFinal hAInNdOfFn
      (fun i => by
        obtain ⟨cVal, hsh, _, hFinal, hxsEq, _⟩ := hEachIn i
        exact ⟨cVal, hsh, hFinal, fun ch r col => by rw [hxsEq]⟩)
  have hDom0 : RelDomainIn (dagInputShapeEnv adesc.inputs.toList) rel0 := by
    rw [hrel0OfFn]; intro p hp; rw [List.mem_ofFn] at hp; rcases hp with ⟨i, rfl⟩
    have hlu := lookupShape_dagInputShapeEnv_of_nodup hAInNd i.val (by simp)
    simp only [Array.getElem_toList] at hlu; simp [hlu]
  have hSurfsList : coreInputSurfacesList cdesc.inputs.toList env =
      some (List.ofFn fun i : Fin adesc.inputs.size =>
        surfaceOf adesc.inputs[i].dims (xs0 i)) := by
    have hListEq : cdesc.inputs.toList =
        List.ofFn (fun i : Fin adesc.inputs.size => cdesc.inputs[i.val]'(by omega)) := by
      apply List.ext_getElem
      · simp [hInSz]
      · intro j hj1 hj2; simp
    rw [hListEq]
    exact coreInputSurfacesList_ofFn
      (fun i : Fin adesc.inputs.size => cdesc.inputs[i.val]'(by omega))
      (fun i : Fin adesc.inputs.size => surfaceOf adesc.inputs[i].dims (xs0 i))
      env (fun i => by obtain ⟨_, _, _, _, _, hSurf⟩ := hEachIn i; exact hSurf)
  have hSurfsEq : (coreInputSurfacesList cdesc.inputs.toList env).map List.toArray =
      some (adesc.inputSurfaces xs0) := by
    rw [hSurfsList]
    simp only [Option.map_some, Option.some.injEq, MultiDagAneDesc.inputSurfaces]
    apply Array.ext <;> simp
  refine ⟨xs0, hSurfsEq, hDom0, hRel0, fun hNonNaN ii ch r col => ?_⟩
  obtain ⟨cVal, hsh, hcEnv, _, hxsEq, _⟩ := hEachIn ii
  rw [hxsEq]
  exact hNonNaN _ cVal hcEnv _

private theorem validateCoreToAne_multi_sound_desc
    (g : SSAGraph CoreOp) (aneProg : AneProgram)
    (cdesc : MultiCoreDagDesc) (adesc : MultiDagAneDesc)
    (hExtCore : extractMultiCoreDag? g = some cdesc)
    (hExtAne : extractMultiDagAne? aneProg = some adesc)
    {strict : Bool}
    (hVal : validateCoreToAne g aneProg strict = .ok ()) :
    ∃ (hOutSz : adesc.outputs.size = cdesc.outputs.size)
      (hDims : ∀ oi : Fin cdesc.outputs.size,
        (adesc.outputs[oi.val]'(hOutSz.symm ▸ oi.isLt)).dims = cdesc.outputs[oi].dims),
      ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
        evalGraphOutputs coreFp16Sem g env = some ysCore →
        ∃ (xs : adesc.Inputs)
          (hLen : ysCore.length = cdesc.outputs.size),
          (coreInputSurfacesList cdesc.inputs.toList env).map List.toArray = some (adesc.inputSurfaces xs) ∧
          (EnvNonNaN env →
            ∀ (ii : Fin adesc.inputs.size)
              (ch : Fin adesc.inputs[ii].dims.c)
              (r : Fin adesc.inputs[ii].dims.h)
              (col : Fin adesc.inputs[ii].dims.w),
              isF16NaN (xs ii ch r col) = false) ∧
          ∀ (oi : Fin cdesc.outputs.size),
            let outSpec := cdesc.outputs[oi]
            let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
            ∃ (hsh : yCore.shape = [1, outSpec.dims.c, outSpec.dims.h, outSpec.dims.w]),
              ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                adesc.eval (extractMultiDagAne_valid hExtAne) xs
                  ⟨oi.val, hOutSz.symm ▸ oi.isLt⟩
                  ⟨ch.val, (hDims oi).symm ▸ ch.isLt⟩
                  ⟨r.val, (hDims oi).symm ▸ r.isLt⟩
                  ⟨col.val, (hDims oi).symm ▸ col.isLt⟩ =
                  yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                    hsh ▸ flatIdx4D_lt outSpec.dims ch r col⟩ := by
  unfold validateCoreToAne at hVal
  rw [hExtCore, hExtAne] at hVal
  dsimp only at hVal
  obtain ⟨rel0, hMatchIn, hRest1⟩ := except_bind_ok_c2a hVal
  obtain ⟨relFinal, hValNodes, hOutCheck⟩ := except_bind_ok_c2a hRest1
  have ⟨hOutLenList, hOutEach⟩ := checkOutputsRelated_props hOutCheck
  have hOutSz : adesc.outputs.size = cdesc.outputs.size := by
    simpa [Array.length_toList] using hOutLenList
  have hDims : ∀ oi : Fin cdesc.outputs.size,
      (adesc.outputs[oi.val]'(hOutSz.symm ▸ oi.isLt)).dims = cdesc.outputs[oi].dims := fun oi => by
    exact (hOutEach oi.val (by simp [hOutSz]) (by simp)).2
  refine ⟨hOutSz, hDims, ?_⟩
  intro env ysCore hEvalOut
  have hExtCore' := hExtCore
  unfold extractMultiCoreDag? at hExtCore'
  split at hExtCore'
  · cases hExtCore'
  · cases hInExt : extractDagInputs g.inputs.toList with
    | none => simp [hInExt] at hExtCore'
    | some inps =>
      simp only [hInExt] at hExtCore'
      cases hNdExt : extractCoreDagNodes (dagInputShapeEnv inps) [] (maxGraphValueId g + 1) g.nodes.toList with
      | none => simp [hNdExt] at hExtCore'
      | some quad =>
        rcases quad with ⟨cNodes, sEnvFinal, constEnvFinal, nextSynthFinal⟩
        simp only [hNdExt] at hExtCore'
        split at hExtCore'
        · cases hExtCore'
        · cases hOutsExt : extractDagOutputs (dagInputShapeEnv inps) sEnvFinal g.outputs.toList with
          | none => simp [hOutsExt] at hExtCore'
          | some cOuts =>
            simp only [hOutsExt, Option.some.injEq] at hExtCore'
            have hCdescEq : cdesc = {
                inputs := inps.toArray, nodes := cNodes.toArray, outputs := cOuts.toArray } :=
              hExtCore'.symm
            have hCdescInps : cdesc.inputs.toList = inps := by rw [hCdescEq]
            have hCdescNodes : cdesc.nodes.toList = cNodes := by rw [hCdescEq]
            have hCdescOuts : cdesc.outputs.toList = cOuts := by rw [hCdescEq]
            unfold evalGraphOutputs evalGraph at hEvalOut
            cases hInMatch : inputShapesMatch env g.inputs.toList with
            | false => simp [hInMatch] at hEvalOut
            | true =>
              simp only [hInMatch, ↓reduceIte] at hEvalOut
              cases hEvNodes : evalNodes coreFp16Sem env g.nodes.toList with
              | none => simp [hEvNodes] at hEvalOut
              | some cEnvFinal =>
                simp only [hEvNodes] at hEvalOut
                have ⟨hYsLen, hYsEach⟩ := lookupAll_props hEvalOut
                have ⟨hOutIdsLen, hOutIdsEach⟩ := extractDagOutputs_ids hOutsExt
                have hLen : ysCore.length = cdesc.outputs.size := by
                  rw [← Array.length_toList, hCdescOuts, hOutIdsLen, hYsLen]
                have ⟨_, hInNodup, hInPos, hInTyped⟩ := extractDagInputs_props_c2a hInExt
                have hCEmpty : CoreConstEnvTyped [] env := fun _ _ _ hl => by cases hl
                have hInShapeLt : ∀ p ∈ dagInputShapeEnv inps, p.1 < maxGraphValueId g + 1 := by
                  have hMem : ∀ (xs : List DagAneInput) (p : ValueId × TensorDims),
                      p ∈ dagInputShapeEnv xs → ∃ inp ∈ xs, p = (inp.id, inp.dims) := by
                    intro xs
                    induction xs with
                    | nil => intro _ h; cases h
                    | cons x xs ih =>
                      intro p h
                      simp only [dagInputShapeEnv, List.mem_cons] at h
                      rcases h with rfl | hrest
                      · exact ⟨x, List.mem_cons_self .., rfl⟩
                      · obtain ⟨inp', hm', heq⟩ := ih p hrest
                        exact ⟨inp', List.mem_cons_of_mem _ hm', heq⟩
                  intro p hm
                  obtain ⟨inp, hinp, rfl⟩ := hMem inps p hm
                  obtain ⟨nm, ty, hraw⟩ := extractDagInputs_mem_raw hInExt inp hinp
                  exact Nat.lt_succ_of_le (maxGraphValueId_ge_input hraw)
                obtain ⟨cEnvExtFinal, hExtAgreeFinal, hPres0, _, hSatCore⟩ := evalCoreNodes_satisfies
                  (Nat.le_refl _) (fun nd hnd => Nat.lt_succ_of_le (maxGraphValueId_ge_node hnd))
                  hInShapeLt (dagInputShapeEnv_pos_c2a hInPos) (hInTyped hInMatch) hCEmpty
                  (fun _ _ => rfl) hNdExt hEvNodes
                have hPres0Ext : ∀ v d, lookupShape (dagInputShapeEnv inps) v = some d → cEnvExtFinal v = env v := by
                  intro v d hlv
                  obtain ⟨p, hp, hpid⟩ := lookupShape_mem_id hlv
                  rw [hExtAgreeFinal v (hpid ▸ hInShapeLt p hp)]
                  exact hPres0 v d hlv
                have hAdescValid : adesc.Valid := extractMultiDagAne_valid hExtAne
                rcases hAdescValid with ⟨_, _, _, _, hAInNd, _, sEnvAne, hNodesV, hOutsAne⟩
                obtain ⟨xs, hSurfsEq, hDom0, hRel0, hNonNaNxs⟩ :=
                  validateCoreToAne_multi_inputs_aux hCdescInps hInNodup (hInTyped hInMatch)
                    hPres0Ext hAInNd hMatchIn
                obtain ⟨vEnvFinal, hEvDag, hShapesOut⟩ :=
                  evalDagNodes_valid (initMultiDagEnv_shapesMatch_c2a adesc xs) hNodesV
                have ⟨hDom0', hRel0'⟩ := closeIdentitySlices_sound
                  (fun cn hm => hSatCore cn (hCdescNodes ▸ hm)) hDom0 hRel0
                have hRelFinal : RelMatchesCore relFinal vEnvFinal cEnvExtFinal :=
                  validateDagNodes_sound
                    (fun cn hm => hSatCore cn (hCdescNodes ▸ hm))
                    hNodesV hDom0' hRel0' hValNodes hEvDag
                refine ⟨xs, hLen, hSurfsEq, hNonNaNxs, ?_⟩
                · intro oi
                  let oiA : Fin adesc.outputs.size := ⟨oi.val, hOutSz.symm ▸ oi.isLt⟩
                  have hOutMemA : adesc.outputs[oiA] ∈ adesc.outputs.toList :=
                    Array.getElem_mem_toList oiA.isLt
                  have hOutShapeA := (hOutsAne _ hOutMemA).2
                  obtain ⟨tOut, htOut⟩ := hShapesOut _ _ hOutShapeA
                  have hOutRelI : isRelated relFinal adesc.outputs[oiA].id cdesc.outputs[oi].id = true :=
                    (hOutEach oi.val (by simp [hOutSz]) (by simp)).1
                  obtain ⟨cOutVal, hOutSh, hOutEnvExt, hOutEq⟩ :=
                    hRelFinal _ _ hOutRelI _ tOut htOut
                  have hCOutId : cdesc.outputs[oi].id =
                      g.outputs.toList[oi.val]'(by rw [← hOutIdsLen, ← hCdescOuts]; simp) := by
                    have h1 := (hOutIdsEach oi.val (by rw [← hCdescOuts]; simp)
                      (by rw [← hOutIdsLen, ← hCdescOuts]; simp)).1
                    have h2 : cOuts[oi.val]'(by rw [← hCdescOuts]; simp) = cdesc.outputs[oi] := by
                      simp only [Fin.getElem_fin, ← Array.getElem_toList, hCdescOuts]
                    rw [← h2]; exact h1
                  have hOutEnv : cEnvFinal cdesc.outputs[oi].id = some cOutVal := by
                    have hOutLt : cdesc.outputs[oi].id < maxGraphValueId g + 1 := by
                      rw [hCOutId]
                      exact Nat.lt_succ_of_le (maxGraphValueId_ge_output (List.getElem_mem _))
                    rw [← hExtAgreeFinal _ hOutLt]; exact hOutEnvExt
                  have hYLookupI : cEnvFinal cdesc.outputs[oi].id =
                      some (ysCore[oi.val]'(hLen.symm ▸ oi.isLt)) := by
                    rw [hCOutId]
                    exact hYsEach oi.val (hLen.symm ▸ oi.isLt)
                      (by rw [← hOutIdsLen, ← hCdescOuts]; simp)
                  have hYEq : ysCore[oi.val]'(hLen.symm ▸ oi.isLt) = cOutVal :=
                    Option.some.inj (hYLookupI.symm.trans hOutEnv)
                  have hOutShCore : (ysCore[oi.val]'(hLen.symm ▸ oi.isLt)).shape =
                      [1, cdesc.outputs[oi].dims.c, cdesc.outputs[oi].dims.h, cdesc.outputs[oi].dims.w] := by
                    rw [hYEq, ← hDims oi]; exact hOutSh
                  have hEvalTensor : adesc.evalTensor xs oiA = some tOut := by
                    unfold MultiDagAneDesc.evalTensor
                    rw [hEvDag]; dsimp only; rw [htOut]; simp
                  have hEvalGet : adesc.eval (extractMultiDagAne_valid hExtAne) xs oiA = tOut := by
                    unfold MultiDagAneDesc.eval; simp [hEvalTensor]
                  refine ⟨hOutShCore, fun ch r col => ?_⟩
                  dsimp only [oiA] at hEvalGet
                  rw [hEvalGet, hOutEq]
                  dsimp only [tensorValToTensor]
                  have hValEq : cOutVal = ysCore[oi.val]'(hLen.symm ▸ oi.isLt) := hYEq.symm
                  cases hValEq
                  congr 1
                  apply Fin.ext
                  dsimp only [flatIdx4D, oiA]
                  simp only [Fin.getElem_fin]
                  rw [hDims oi]
                  simp only [Fin.getElem_fin]

/-- Multi-output soundness theorem for the Option A `CoreOp` → `AneProgram` translation validator
    (`validateCoreToAne`), supporting `outputs.size ≥ 1` and preserving `EnvNonNaN` on inputs. -/
theorem validateCoreToAne_multi_sound
    (g : SSAGraph CoreOp) (aneProg : AneProgram)
    (hCore : MultiCoreDagGraph g)
    {strict : Bool}
    (hVal : validateCoreToAne g aneProg strict = .ok ()) :
    ∃ (hDag : MultiDagAneProgram aneProg)
      (hOutSz : (multiDagAneDesc aneProg hDag).outputs.size = (multiCoreDagOuts g hCore).size)
      (hDims : ∀ oi : Fin (multiCoreDagOuts g hCore).size,
        ((multiDagAneDesc aneProg hDag).outputs[oi.val]'(hOutSz.symm ▸ oi.isLt)).dims =
          (multiCoreDagOuts g hCore)[oi].dims),
      ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
        evalGraphOutputs coreFp16Sem g env = some ysCore →
        ∃ (xs : (multiDagAneDesc aneProg hDag).Inputs)
          (hLen : ysCore.length = (multiCoreDagOuts g hCore).size),
          multiCoreInputSurfaces g hCore env = some ((multiDagAneDesc aneProg hDag).inputSurfaces xs) ∧
          (EnvNonNaN env →
            ∀ (ii : Fin (multiDagAneDesc aneProg hDag).inputs.size)
              (ch : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.c)
              (r : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.h)
              (col : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.w),
              isF16NaN (xs ii ch r col) = false) ∧
          ∀ (oi : Fin (multiCoreDagOuts g hCore).size),
            let outSpec := (multiCoreDagOuts g hCore)[oi]
            let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
            ∃ (hsh : yCore.shape = [1, outSpec.dims.c, outSpec.dims.h, outSpec.dims.w]),
              ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                (multiDagAneDesc aneProg hDag).eval (multiDagAneDesc_valid aneProg hDag) xs
                  ⟨oi.val, hOutSz.symm ▸ oi.isLt⟩
                  ⟨ch.val, (hDims oi).symm ▸ ch.isLt⟩
                  ⟨r.val, (hDims oi).symm ▸ r.isLt⟩
                  ⟨col.val, (hDims oi).symm ▸ col.isLt⟩ =
                  yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                    hsh ▸ flatIdx4D_lt outSpec.dims ch r col⟩ := by
  have hExtCore : extractMultiCoreDag? g = some (multiCoreDagDesc g hCore) := (Option.some_get hCore).symm
  have hVal' := hVal
  unfold validateCoreToAne at hVal'
  rw [hExtCore] at hVal'
  dsimp only at hVal'
  cases hExtAne : extractMultiDagAne? aneProg with
  | none => simp [hExtAne] at hVal'
  | some adesc =>
    have hDag : MultiDagAneProgram aneProg := by simp [MultiDagAneProgram, hExtAne]
    have hExtAne' : extractMultiDagAne? aneProg = some (multiDagAneDesc aneProg hDag) :=
      (Option.some_get hDag).symm
    obtain ⟨hOutSz, hDims, hRun⟩ :=
      validateCoreToAne_multi_sound_desc g aneProg (multiCoreDagDesc g hCore)
        (multiDagAneDesc aneProg hDag) hExtCore hExtAne' hVal
    exact ⟨hDag, hOutSz, hDims, hRun⟩

theorem extractCoreDag_to_multi {g : SSAGraph CoreOp} {cdesc : CoreDagDesc}
    (h : extractCoreDag? g = some cdesc) :
    extractMultiCoreDag? g = some {
      inputs := cdesc.inputs
      nodes := cdesc.nodes
      outputs := #[{ id := cdesc.outId, dims := cdesc.outDims }]
    } := by
  unfold extractCoreDag? at h
  unfold extractMultiCoreDag?
  split at h
  · cases h
  · rename_i hsz
    cases hOuts : g.outputs.toList with
    | nil => simp [hOuts] at h
    | cons outId rest =>
      cases rest with
      | cons _ _ => simp [hOuts] at h
      | nil =>
        have hOutSz1 : g.outputs.size = 1 := by rw [← Array.length_toList, hOuts]; rfl
        have hSzMulti : (g.nodes.size < 1 || g.inputs.size < 1 || g.inputs.size > 3 || g.outputs.size < 1) = false := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hsz
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
          exact ⟨⟨⟨hsz.1.1, hsz.1.2⟩, hsz.2⟩, by omega⟩
        simp only [hSzMulti, Bool.false_eq_true, ↓reduceIte]
        simp only [hOuts] at h
        cases hi : extractDagInputs g.inputs.toList with
        | none => simp [hi] at h
        | some inps =>
          simp only [hi] at h ⊢
          cases hn : extractCoreDagNodes (dagInputShapeEnv inps) [] (maxGraphValueId g + 1) g.nodes.toList with
          | none => simp [hn] at h
          | some quad =>
            rcases quad with ⟨cNodes, envFinal, cEnvFinal, nextSynthF⟩
            simp only [hn] at h ⊢
            split at h
            · cases h
            · rename_i hne
              simp only [Bool.or_eq_true, not_or] at hne
              have hNotEmpty : cNodes.isEmpty = false := by
                cases hc : cNodes.isEmpty with | false => rfl | true => exact absurd hc hne.1.1
              have hNormOk : (!dagNodesNormOk [] cNodes) = false := by
                cases hc : (!dagNodesNormOk [] cNodes) with | false => rfl | true => exact absurd hc hne.1.2
              have hNotIn0 : (lookupShape (dagInputShapeEnv inps) outId).isSome = false := by
                cases hc : (lookupShape (dagInputShapeEnv inps) outId).isSome with
                | false => rfl | true => exact absurd hc hne.2
              simp only [hNotEmpty, hNormOk, Bool.or_self, Bool.false_eq_true, ↓reduceIte, extractDagOutputs, hNotIn0]
              cases ho : lookupShape envFinal outId with
              | none => simp [ho] at h
              | some outDims =>
                simp only [ho, Option.some.injEq] at h ⊢
                subst h; rfl

private theorem extractMultiDagAne_to_single {ane : AneProgram} {adesc : MultiDagAneDesc}
    (h : extractMultiDagAne? ane = some adesc)
    (hNoDon : ane.donations.isEmpty = true)
    (hSz1 : adesc.outputs.size = 1) :
    extractDagAne? ane = some {
      inputs := adesc.inputs
      nodes := adesc.nodes
      outId := (adesc.outputs[0]'(by omega)).id
      outDims := (adesc.outputs[0]'(by omega)).dims
    } := by
  unfold extractMultiDagAne? at h
  unfold extractDagAne?
  simp only [hNoDon, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split at h
  · cases h
  · rename_i hsz
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hsz
    have hSzSingle : (ane.graph.nodes.size < 1 || ane.graph.inputs.size < 1 || ane.graph.inputs.size > 3) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨⟨hsz.1.1.1, hsz.1.1.2⟩, hsz.1.2⟩
    simp only [hSzSingle, Bool.false_eq_true, ↓reduceIte]
    cases hi : extractDagInputs ane.graph.inputs.toList with
    | none => simp [hi] at h
    | some inps =>
      simp only [hi] at h
      cases hn : extractDagNodes (dagInputShapeEnv inps) ane.graph.nodes.toList with
      | none => simp [hn] at h
      | some pair =>
        rcases pair with ⟨dNodes, envFinal⟩
        simp only [hn] at h
        cases hNorm : dagNodesNormOk [] dNodes with
        | false => simp [hNorm] at h
        | true =>
          simp only [hNorm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases ho : extractDagOutputs (dagInputShapeEnv inps) envFinal ane.graph.outputs.toList with
          | none => simp [ho] at h
          | some outs =>
            simp only [ho, Option.some.injEq] at h
            subst h
            have hOutsLen1 : outs.length = 1 := by simpa using hSz1
            have ⟨hRawLen, _⟩ := extractDagOutputs_ids ho
            have hRawLen1 : ane.graph.outputs.toList.length = 1 := by omega
            cases hRaw : ane.graph.outputs.toList with
            | nil => simp [hRaw] at hRawLen1
            | cons outId rest =>
              cases rest with
              | cons _ _ => simp [hRaw] at hRawLen1
              | nil =>
                rw [hRaw] at ho
                unfold extractDagOutputs at ho
                split at ho
                · cases ho
                · rename_i hNotIn0
                  cases hLu : lookupShape envFinal outId with
                  | none => simp [hLu] at ho
                  | some outDims =>
                    simp only [hLu, extractDagOutputs, Option.some.injEq] at ho
                    subst ho
                    simp [hn, hNorm, hNotIn0, hLu]

private theorem surfaceOf_eq_cast {d1 d2 : TensorDims} (h : d1 = d2) (t : Tensor UInt16 d1) :
    surfaceOf d2 (h ▸ t) = surfaceOf d1 t := by
  cases h; rfl

private theorem sigma_mk_cast {d1 d2 : TensorDims} (h : d1 = d2) (t : Tensor UInt16 d1) :
    (⟨d2, h ▸ t⟩ : DagVal) = ⟨d1, t⟩ := by
  cases h; rfl

private theorem tensor_cast_apply {d1 d2 : TensorDims} (h : d1 = d2) (t : Tensor UInt16 d1)
    (ch : Fin d2.c) (r : Fin d2.h) (col : Fin d2.w) :
    (h ▸ t) ch r col = t ⟨ch.val, h ▸ ch.isLt⟩ ⟨r.val, h ▸ r.isLt⟩ ⟨col.val, h ▸ col.isLt⟩ := by
  cases h; rfl

/-- Reusable soundness theorem for the Option A `CoreOp` → `AneProgram` translation validator. -/
theorem validateCoreToAne_sound
    (g : SSAGraph CoreOp) (aneProg : AneProgram)
    (hCore : CoreDagGraph g)
    {strict : Bool}
    (hVal : validateCoreToAne g aneProg strict = .ok ())
    (hNoDon : aneProg.donations.isEmpty = true) :
    ∃ (hDag : DagAneProgram aneProg)
      (hDim : dagAneOutDims aneProg hDag = coreDagOutDims g hCore),
      ∀ (env : Env UInt16) (yCore : TensorVal UInt16),
        evalGraphOutputs coreFp16Sem g env = some [yCore] →
        ∃ (xs : DagAneInputs aneProg hDag)
          (hsh : yCore.shape = [1, (coreDagOutDims g hCore).c, (coreDagOutDims g hCore).h, (coreDagOutDims g hCore).w]),
          coreInputSurfaces g hCore env = some (dagAneInputSurfaces aneProg hDag xs) ∧
          ∀ (ch : Fin (dagAneOutDims aneProg hDag).c)
            (r : Fin (dagAneOutDims aneProg hDag).h)
            (col : Fin (dagAneOutDims aneProg hDag).w),
            dagAneSem aneProg hDag xs ch r col =
              yCore.data ⟨flatIdx4D (coreDagOutDims g hCore) ch.val r.val col.val,
                hsh ▸ hDim ▸ flatIdx4D_lt (dagAneOutDims aneProg hDag) ch r col⟩ := by
  have hExtCore : extractCoreDag? g = some (coreDagDesc g hCore) := (Option.some_get hCore).symm
  have hExtMultiCore := extractCoreDag_to_multi hExtCore
  have hMultiCore : MultiCoreDagGraph g := by simp [MultiCoreDagGraph, hExtMultiCore]
  obtain ⟨hMultiDag, hOutSz, hDims, hRun⟩ := validateCoreToAne_multi_sound g aneProg hMultiCore hVal
  have hMultiCoreDesc : multiCoreDagDesc g hMultiCore = {
      inputs := (coreDagDesc g hCore).inputs
      nodes := (coreDagDesc g hCore).nodes
      outputs := #[{ id := (coreDagDesc g hCore).outId, dims := (coreDagDesc g hCore).outDims }]
    } := by
    unfold multiCoreDagDesc; simp [hExtMultiCore]
  have hOutSz1 : (multiDagAneDesc aneProg hMultiDag).outputs.size = 1 := by
    rw [hOutSz]; simp [multiCoreDagOuts, hMultiCoreDesc]
  have hExtMultiAne : extractMultiDagAne? aneProg = some (multiDagAneDesc aneProg hMultiDag) :=
    (Option.some_get hMultiDag).symm
  have hExtSingleAne := extractMultiDagAne_to_single hExtMultiAne hNoDon hOutSz1
  have hDag : DagAneProgram aneProg := by simp [DagAneProgram, hExtSingleAne]
  have hSingleAneDesc : dagAneDesc aneProg hDag = {
      inputs := (multiDagAneDesc aneProg hMultiDag).inputs
      nodes := (multiDagAneDesc aneProg hMultiDag).nodes
      outId := ((multiDagAneDesc aneProg hMultiDag).outputs[0]'(by omega)).id
      outDims := ((multiDagAneDesc aneProg hMultiDag).outputs[0]'(by omega)).dims
    } := by
    unfold dagAneDesc; simp [hExtSingleAne]
  have h0Lt : 0 < (multiCoreDagOuts g hMultiCore).size := by
    simp [multiCoreDagOuts, hMultiCoreDesc]
  have hDim : dagAneOutDims aneProg hDag = coreDagOutDims g hCore := by
    unfold dagAneOutDims coreDagOutDims
    rw [hSingleAneDesc]
    have hD0 := hDims ⟨0, h0Lt⟩
    simpa [multiCoreDagOuts, hMultiCoreDesc] using hD0
  refine ⟨hDag, hDim, ?_⟩
  intro env yCore hEval
  obtain ⟨xsM, hLen, hSurfs, _, hOutAll⟩ := hRun env [yCore] hEval
  have hInEq : (dagAneDesc aneProg hDag).inputs = (multiDagAneDesc aneProg hMultiDag).inputs := by
    rw [hSingleAneDesc]
  have hInSzEq : (dagAneDesc aneProg hDag).inputs.size = (multiDagAneDesc aneProg hMultiDag).inputs.size :=
    congrArg Array.size hInEq
  have hInElemEq : ∀ (j : Nat) (hj1 : j < (dagAneDesc aneProg hDag).inputs.size)
      (hj2 : j < (multiDagAneDesc aneProg hMultiDag).inputs.size),
      (multiDagAneDesc aneProg hMultiDag).inputs[j]'hj2 = (dagAneDesc aneProg hDag).inputs[j]'hj1 := by
    intro j hj1 hj2
    have hL : (multiDagAneDesc aneProg hMultiDag).inputs.toList = (dagAneDesc aneProg hDag).inputs.toList :=
      congrArg Array.toList hInEq.symm
    have hG := congrArg (fun l : List DagAneInput => l[j]?) hL
    simp only [Array.getElem?_toList, getElem?_pos, hj1, hj2, Option.some.injEq] at hG
    exact hG
  let xs : DagAneInputs aneProg hDag := fun i =>
    (congrArg DagAneInput.dims (hInElemEq i.val i.isLt (hInSzEq ▸ i.isLt))) ▸ xsM ⟨i.val, hInSzEq ▸ i.isLt⟩
  have hSurfsEq : coreInputSurfaces g hCore env = some (dagAneInputSurfaces aneProg hDag xs) := by
    have hMC : multiCoreInputSurfaces g hMultiCore env = coreInputSurfaces g hCore env := by
      unfold multiCoreInputSurfaces coreInputSurfaces; rw [hMultiCoreDesc]
    rw [← hMC, hSurfs]
    congr 1
    unfold dagAneInputSurfaces DagAneDesc.inputSurfaces MultiDagAneDesc.inputSurfaces
    apply Array.ext
    · simp [hInSzEq]
    · intro j hj1 hj2
      simp only [Array.getElem_ofFn, xs]
      exact (surfaceOf_eq_cast _ _).symm
  obtain ⟨hsh0, hElem0⟩ := hOutAll ⟨0, h0Lt⟩
  have hOutSpec0 : (multiCoreDagOuts g hMultiCore)[0]'h0Lt =
      { id := (coreDagDesc g hCore).outId, dims := (coreDagDesc g hCore).outDims } := by
    simp [multiCoreDagOuts, hMultiCoreDesc]
  have hsh : yCore.shape =
      [1, (coreDagOutDims g hCore).c, (coreDagOutDims g hCore).h, (coreDagOutDims g hCore).w] := by
    simpa [coreDagOutDims, hOutSpec0] using hsh0
  refine ⟨xs, hsh, hSurfsEq, ?_⟩
  intro ch r col
  have hE := hElem0 ⟨ch.val, by simpa [hOutSpec0, coreDagOutDims, hDim] using ch.isLt⟩
    ⟨r.val, by simpa [hOutSpec0, coreDagOutDims, hDim] using r.isLt⟩
    ⟨col.val, by simpa [hOutSpec0, coreDagOutDims, hDim] using col.isLt⟩
  have hInitEq : initDagEnv (dagAneDesc aneProg hDag) xs =
      initMultiDagEnv (multiDagAneDesc aneProg hMultiDag) xsM := by
    unfold initDagEnv initMultiDagEnv
    apply List.ext_getElem
    · simp [hInSzEq]
    · intro j hj1 hj2
      simp only [List.getElem_ofFn, xs]
      exact Prod.ext (congrArg DagAneInput.id (hInElemEq j _ _)).symm (sigma_mk_cast _ _)
  have hNodesEq : (dagAneDesc aneProg hDag).nodes = (multiDagAneDesc aneProg hMultiDag).nodes := by
    rw [hSingleAneDesc]
  have hIdEq : (dagAneDesc aneProg hDag).outId =
      ((multiDagAneDesc aneProg hMultiDag).outputs[0]'(by omega)).id := by
    rw [hSingleAneDesc]
  have hDEq : (dagAneDesc aneProg hDag).outDims =
      ((multiDagAneDesc aneProg hMultiDag).outputs[0]'(by omega)).dims := by
    rw [hSingleAneDesc]
  have hSemEq : dagAneSem aneProg hDag xs ch r col =
      (multiDagAneDesc aneProg hMultiDag).eval (multiDagAneDesc_valid aneProg hMultiDag) xsM
        ⟨0, hOutSz.symm ▸ h0Lt⟩
        ⟨ch.val, hDEq ▸ ch.isLt⟩
        ⟨r.val, hDEq ▸ r.isLt⟩
        ⟨col.val, hDEq ▸ col.isLt⟩ := by
    unfold dagAneSem DagAneDesc.eval MultiDagAneDesc.eval
    obtain ⟨t1, hEv1⟩ := Option.isSome_iff_exists.mp
      ((dagAneDesc aneProg hDag).evalTensor_isSome (dagAneDesc_valid aneProg hDag) xs)
    have hEv2 : (multiDagAneDesc aneProg hMultiDag).evalTensor xsM ⟨0, hOutSz.symm ▸ h0Lt⟩ =
        some (hDEq ▸ t1) := by
      unfold DagAneDesc.evalTensor at hEv1
      unfold MultiDagAneDesc.evalTensor
      rw [← hInitEq, ← hNodesEq]
      cases hRunN : evalDagNodes (initDagEnv (dagAneDesc aneProg hDag) xs)
          (dagAneDesc aneProg hDag).nodes.toList with
      | none => simp [hRunN] at hEv1
      | some envF =>
        simp only [hRunN, Fin.getElem_fin] at hEv1 ⊢
        rw [← hIdEq]
        cases hLu : lookupDagVal envF (dagAneDesc aneProg hDag).outId with
        | none => simp [hLu] at hEv1
        | some dv =>
          rcases dv with ⟨d, t⟩
          simp only [hLu] at hEv1 ⊢
          split at hEv1
          · rename_i hd1
            cases hEv1
            have hd2 : d = ((multiDagAneDesc aneProg hMultiDag).outputs[0]'(hOutSz.symm ▸ h0Lt)).dims :=
              hd1.trans hDEq
            rw [dite_eq_left_of_eq_true (eq_true hd2)]
            have hCast : ∀ {d1 d2 d3 : TensorDims} (h1 : d1 = d2) (h2 : d2 = d3) (tv : Tensor UInt16 d1),
                (h1.trans h2) ▸ tv = h2 ▸ (h1 ▸ tv) := by
              intro _ _ _ h1 h2 tv; subst h1; subst h2; rfl
            exact congrArg some (hCast hd1 hDEq t)
          · cases hEv1
    have hGet1 : ((dagAneDesc aneProg hDag).evalTensor xs).get
        ((dagAneDesc aneProg hDag).evalTensor_isSome (dagAneDesc_valid aneProg hDag) xs) = t1 := by
      simp [hEv1]
    have hGet2 : ((multiDagAneDesc aneProg hMultiDag).evalTensor xsM ⟨0, hOutSz.symm ▸ h0Lt⟩).get
        ((multiDagAneDesc aneProg hMultiDag).evalTensor_isSome (multiDagAneDesc_valid aneProg hMultiDag)
          xsM ⟨0, hOutSz.symm ▸ h0Lt⟩) = hDEq ▸ t1 := by
      simp [hEv2]
    change (((dagAneDesc aneProg hDag).evalTensor xs).get _ ch r col) =
      (((multiDagAneDesc aneProg hMultiDag).evalTensor xsM ⟨0, hOutSz.symm ▸ h0Lt⟩).get _
        ⟨ch.val, hDEq ▸ ch.isLt⟩ ⟨r.val, hDEq ▸ r.isLt⟩ ⟨col.val, hDEq ▸ col.isLt⟩)
    rw [hGet1, hGet2, tensor_cast_apply hDEq t1]
    rfl
  rw [hSemEq, hE]
  congr 1
  apply Fin.ext
  simp [flatIdx4D, hOutSpec0, coreDagOutDims]

-- ============================================================================
-- 5. `lowerCoreToAne` Gate & End-to-End `S_e2e_core_to_hwx`
-- ============================================================================

/-- Every `.ok prog` returned by `lowerCoreToAne g opts` has passed `validateCoreToAne g prog opts.strictVerified`. -/
theorem lowerCoreToAne_validated (g : SSAGraph CoreOp) (opts : LayoutSelectOptions)
    (prog : AneProgram) (h : lowerCoreToAne g opts = .ok prog) :
    validateCoreToAne g prog opts.strictVerified = .ok () := by
  unfold lowerCoreToAne at h
  obtain ⟨p, _, hFin⟩ := except_bind_ok_c2a h
  unfold finalizeLowerCoreToAne at hFin
  obtain ⟨_, hVal, hPure⟩ := except_bind_ok_c2a hFin
  cases hPure
  exact hVal

/-- Fail-closed gate: whenever `lowerCoreToAne g opts = .ok prog` with `opts.strictVerified = true`,
    `g` is guaranteed to lie inside the modelled `MultiCoreDagGraph` subset. -/
theorem lowerCoreToAne_strict_multiCoreDag (g : SSAGraph CoreOp) (opts : LayoutSelectOptions)
    (prog : AneProgram) (hStrict : opts.strictVerified = true)
    (h : lowerCoreToAne g opts = .ok prog) :
    MultiCoreDagGraph g := by
  have hVal := lowerCoreToAne_validated g opts prog h
  rw [hStrict] at hVal
  unfold validateCoreToAne at hVal
  unfold MultiCoreDagGraph
  cases hext : extractMultiCoreDag? g with
  | none => simp [hext] at hVal
  | some _ => rfl

/-- Multi-output soundness of `Vane.Backend.LayoutSelect.lowerCoreToAne`. -/
theorem lowerCoreToAne_multi_sound (g : SSAGraph CoreOp) (opts : LayoutSelectOptions)
    (aneProg : AneProgram) (hCore : MultiCoreDagGraph g)
    (hLower : lowerCoreToAne g opts = .ok aneProg) :
    ∃ (hDag : MultiDagAneProgram aneProg)
      (hOutSz : (multiDagAneDesc aneProg hDag).outputs.size = (multiCoreDagOuts g hCore).size)
      (hDims : ∀ oi : Fin (multiCoreDagOuts g hCore).size,
        ((multiDagAneDesc aneProg hDag).outputs[oi.val]'(hOutSz.symm ▸ oi.isLt)).dims =
          (multiCoreDagOuts g hCore)[oi].dims),
      ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
        evalGraphOutputs coreFp16Sem g env = some ysCore →
        ∃ (xs : (multiDagAneDesc aneProg hDag).Inputs)
          (hLen : ysCore.length = (multiCoreDagOuts g hCore).size),
          multiCoreInputSurfaces g hCore env = some ((multiDagAneDesc aneProg hDag).inputSurfaces xs) ∧
          (EnvNonNaN env →
            ∀ (ii : Fin (multiDagAneDesc aneProg hDag).inputs.size)
              (ch : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.c)
              (r : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.h)
              (col : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.w),
              isF16NaN (xs ii ch r col) = false) ∧
          ∀ (oi : Fin (multiCoreDagOuts g hCore).size),
            let outSpec := (multiCoreDagOuts g hCore)[oi]
            let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
            ∃ (hsh : yCore.shape = [1, outSpec.dims.c, outSpec.dims.h, outSpec.dims.w]),
              ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                (multiDagAneDesc aneProg hDag).eval (multiDagAneDesc_valid aneProg hDag) xs
                  ⟨oi.val, hOutSz.symm ▸ oi.isLt⟩
                  ⟨ch.val, (hDims oi).symm ▸ ch.isLt⟩
                  ⟨r.val, (hDims oi).symm ▸ r.isLt⟩
                  ⟨col.val, (hDims oi).symm ▸ col.isLt⟩ =
                  yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                    hsh ▸ flatIdx4D_lt outSpec.dims ch r col⟩ :=
  validateCoreToAne_multi_sound g aneProg hCore (lowerCoreToAne_validated g opts aneProg hLower)

/-- Single-stage soundness of `Vane.Backend.LayoutSelect.lowerCoreToAne`. -/
theorem lowerCoreToAne_sound : Vane.Spec.S_lowerCoreToAne := by
  intro g opts aneProg hCore hLower hNoDon
  exact validateCoreToAne_sound g aneProg hCore (lowerCoreToAne_validated g opts aneProg hLower) hNoDon

private theorem e2e_core_to_hwx_donated_aux
    (g2 : SSAGraph CoreOp) (opts : LayoutSelectOptions)
    (stripMode : StripMode) (allowW : Bool)
    (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram)
    (hCore : CoreDagGraph g2)
    (hLower : lowerCoreToAne g2 opts = .ok aneProg)
    (hComp : compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm))
    (hTot : cm.verifySummary.total = aneProg.graph.nodes.size)
    (hDon : aneProg.donations.isEmpty = false)
    (env : Env UInt16) (yCore : TensorVal UInt16)
    (hev2 : evalGraphOutputs coreFp16Sem g2 env = some [yCore]) :
    ∃ (inSurfs : Array (Machine.Surface UInt16)) (yHwx : Machine.Surface UInt16),
      coreInputSurfaces g2 hCore env = some inSurfs ∧
      Machine.runProgram cm.hwx cm.info inSurfs = .ok #[yHwx] ∧
      ∃ (hsh : yCore.shape = [1, (coreDagOutDims g2 hCore).c, (coreDagOutDims g2 hCore).h, (coreDagOutDims g2 hCore).w]),
        ∀ (ch : Fin (coreDagOutDims g2 hCore).c)
          (r : Fin (coreDagOutDims g2 hCore).h)
          (col : Fin (coreDagOutDims g2 hCore).w),
          elem (coreDagOutDims g2 hCore) yHwx ch r col =
            some (yCore.data ⟨flatIdx4D (coreDagOutDims g2 hCore) ch.val r.val col.val,
              hsh ▸ flatIdx4D_lt (coreDagOutDims g2 hCore) ch r col⟩) := by
  have hExtCore : extractCoreDag? g2 = some (coreDagDesc g2 hCore) := (Option.some_get hCore).symm
  have hExtMultiCore := extractCoreDag_to_multi hExtCore
  have hMultiCore : MultiCoreDagGraph g2 := by simp [MultiCoreDagGraph, hExtMultiCore]
  have hMultiCoreDesc : multiCoreDagDesc g2 hMultiCore = {
      inputs := (coreDagDesc g2 hCore).inputs
      nodes := (coreDagDesc g2 hCore).nodes
      outputs := #[{ id := (coreDagDesc g2 hCore).outId, dims := (coreDagDesc g2 hCore).outDims }]
    } := by
    unfold multiCoreDagDesc; simp [hExtMultiCore]
  obtain ⟨hMultiDag, hOutSz, hDims, hLow⟩ := lowerCoreToAne_multi_sound g2 opts aneProg hMultiCore hLower
  obtain ⟨xs, _, hSurfs, _, hOutAll⟩ := hLow env [yCore] hev2
  have hExtMultiAne : extractMultiDagAne? aneProg = some (multiDagAneDesc aneProg hMultiDag) :=
    (Option.some_get hMultiDag).symm
  have hVal := compileAneProgram_multi_dag_nonStrict_validated aneProg stripMode allowW aneOut cm hComp hDon hTot
  obtain ⟨yHwx, hRun, hHwxEq⟩ :=
    validateMultiDagHwx_sound aneProg cm.hwx cm.info false (multiDagAneDesc aneProg hMultiDag) hExtMultiAne hVal xs
  have h0Lt : 0 < (multiCoreDagOuts g2 hMultiCore).size := by
    simp [multiCoreDagOuts, hMultiCoreDesc]
  have hOutSpec0 : (multiCoreDagOuts g2 hMultiCore)[0]'h0Lt =
      { id := (coreDagDesc g2 hCore).outId, dims := (coreDagDesc g2 hCore).outDims } := by
    simp [multiCoreDagOuts, hMultiCoreDesc]
  have hDim0 : ((multiDagAneDesc aneProg hMultiDag).outputs[0]'(hOutSz.symm ▸ h0Lt)).dims =
      coreDagOutDims g2 hCore := by
    have hD0 := hDims ⟨0, h0Lt⟩
    simpa [coreDagOutDims, hOutSpec0] using hD0
  have hMC : multiCoreInputSurfaces g2 hMultiCore env = coreInputSurfaces g2 hCore env := by
    unfold multiCoreInputSurfaces coreInputSurfaces; rw [hMultiCoreDesc]
  rw [hMC] at hSurfs
  obtain ⟨hsh0, hElem0⟩ := hOutAll ⟨0, h0Lt⟩
  have hsh : yCore.shape =
      [1, (coreDagOutDims g2 hCore).c, (coreDagOutDims g2 hCore).h, (coreDagOutDims g2 hCore).w] := by
    simpa [coreDagOutDims, hOutSpec0] using hsh0
  refine ⟨(multiDagAneDesc aneProg hMultiDag).inputSurfaces xs, yHwx, hSurfs, hRun, hsh, ?_⟩
  intro ch r col
  let oiA : Fin (multiDagAneDesc aneProg hMultiDag).outputs.size := ⟨0, hOutSz.symm ▸ h0Lt⟩
  have hDimOi : (multiDagAneDesc aneProg hMultiDag).outputs[oiA].dims = coreDagOutDims g2 hCore := by
    simpa [oiA] using hDim0
  have h1 := hHwxEq oiA ⟨ch.val, by rw [hDimOi]; exact ch.isLt⟩
    ⟨r.val, by rw [hDimOi]; exact r.isLt⟩ ⟨col.val, by rw [hDimOi]; exact col.isLt⟩
  rw [packedOutOffset_zero, elemAt_zero_eq_elem] at h1
  have h2 := hElem0 ⟨ch.val, by simpa [hOutSpec0, coreDagOutDims] using ch.isLt⟩
    ⟨r.val, by simpa [hOutSpec0, coreDagOutDims] using r.isLt⟩
    ⟨col.val, by simpa [hOutSpec0, coreDagOutDims] using col.isLt⟩
  have hEvalEq : (multiDagAneDesc aneProg hMultiDag).eval (extractMultiDagAne_valid hExtMultiAne) xs oiA
      ⟨ch.val, by rw [hDimOi]; exact ch.isLt⟩ ⟨r.val, by rw [hDimOi]; exact r.isLt⟩
      ⟨col.val, by rw [hDimOi]; exact col.isLt⟩ =
      yCore.data ⟨flatIdx4D (coreDagOutDims g2 hCore) ch.val r.val col.val,
        hsh ▸ flatIdx4D_lt (coreDagOutDims g2 hCore) ch r col⟩ := by
    simpa [oiA, hOutSpec0, coreDagOutDims] using h2
  rw [hEvalEq] at h1
  have hElemEq : elem (coreDagOutDims g2 hCore) yHwx ch r col =
      elem (multiDagAneDesc aneProg hMultiDag).outputs[oiA].dims yHwx
        ⟨ch.val, by rw [hDimOi]; exact ch.isLt⟩ ⟨r.val, by rw [hDimOi]; exact r.isLt⟩
        ⟨col.val, by rw [hDimOi]; exact col.isLt⟩ := by
    unfold elem; dsimp only [oiA]
    let cv := ch.val; let rv := r.val; let colv := col.val
    change yHwx.getD (surfOffset (coreDagOutDims g2 hCore) cv rv colv / 2) none =
      yHwx.getD (surfOffset (multiDagAneDesc aneProg hMultiDag).outputs[oiA].dims cv rv colv / 2) none
    rw [hDimOi]
  rw [hElemEq, h1]

/-- Unbroken end-to-end compilation soundness from `WellFormed` L1b `SSAGraph CoreOp`,
    through `dce → viewSimplify → lowerCoreToAne → compileAneProgram`,
    to decoded ANE `.hwx` execution under `Vane.Spec.Machine.runProgram`. -/
theorem e2e_core_to_hwx_sound : Vane.Spec.S_e2e_core_to_hwx := by
  intro g0 fuel opts stripMode allowW aneProg aneOut cm hwf0 g2 hCore hLower hComp hTot env yCore hEval0
  let g_dce := dce g0
  have hwf_dce : WellFormed g_dce := wellFormed_dce g0 hwf0
  have hev_dce : evalGraphOutputs coreFp16Sem g_dce env = some [yCore] :=
    evalGraph_dce coreFp16Sem g0 hwf0 env [yCore] hEval0
  have hvs := evalGraph_viewSimplify coreFp16Sem coreFp16Sem_viewLaw fuel
  have hev2 : evalGraphOutputs coreFp16Sem g2 env = some [yCore] :=
    hvs.2 g_dce hwf_dce env [yCore] hev_dce
  cases hDon : aneProg.donations.isEmpty with
  | true =>
    obtain ⟨hDag, hDim, hLow⟩ := lowerCoreToAne_sound g2 opts aneProg hCore hLower hDon
    obtain ⟨xs, hsh, hSurfs, hDagEq⟩ := hLow env yCore hev2
    obtain ⟨yHwx, hRun, hHwxEq⟩ := backend_dag_sound aneProg stripMode allowW aneOut cm hComp hTot hDag xs
    refine ⟨dagAneInputSurfaces aneProg hDag xs, yHwx, hSurfs, hRun, hsh, ?_⟩
    intro ch r col
    have h1 := hHwxEq ⟨ch.val, hDim.symm ▸ ch.isLt⟩ ⟨r.val, hDim.symm ▸ r.isLt⟩
      ⟨col.val, hDim.symm ▸ col.isLt⟩
    have h2 := hDagEq ⟨ch.val, hDim.symm ▸ ch.isLt⟩ ⟨r.val, hDim.symm ▸ r.isLt⟩
      ⟨col.val, hDim.symm ▸ col.isLt⟩
    rw [h2] at h1
    have hElemEq : elem (coreDagOutDims g2 hCore) yHwx ch r col =
        elem (dagAneOutDims aneProg hDag) yHwx ⟨ch.val, hDim.symm ▸ ch.isLt⟩
          ⟨r.val, hDim.symm ▸ r.isLt⟩ ⟨col.val, hDim.symm ▸ col.isLt⟩ := by
      unfold elem; dsimp only; rw [hDim]
    rw [hElemEq, h1]
  | false =>
    exact e2e_core_to_hwx_donated_aux g2 opts stripMode allowW aneProg aneOut cm
      hCore hLower hComp hTot hDon env yCore hev2

/-- Unfolded form of `e2e_core_to_hwx_sound` (registered in `Test/Audit.lean`). -/
theorem s_e2e_core_to_hwx_unfolded :
    ∀ (g0 : SSAGraph CoreOp) (fuel : Nat) (opts : LayoutSelectOptions)
      (stripMode : StripMode) (allowW : Bool)
      (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram),
      WellFormed g0 →
      let g2 := viewSimplify (dce g0) fuel
      (hCore : CoreDagGraph g2) →
      lowerCoreToAne g2 opts = .ok aneProg →
      compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm) →
      cm.verifySummary.total = aneProg.graph.nodes.size →
      ∀ (env : Env UInt16) (yCore : TensorVal UInt16),
        evalGraphOutputs coreFp16Sem g0 env = some [yCore] →
        ∃ (inSurfs : Array (Machine.Surface UInt16)) (yHwx : Machine.Surface UInt16),
          coreInputSurfaces g2 hCore env = some inSurfs ∧
          Machine.runProgram cm.hwx cm.info inSurfs = .ok #[yHwx] ∧
          ∃ (hsh : yCore.shape = [1, (coreDagOutDims g2 hCore).c, (coreDagOutDims g2 hCore).h, (coreDagOutDims g2 hCore).w]),
            ∀ (ch : Fin (coreDagOutDims g2 hCore).c)
              (r : Fin (coreDagOutDims g2 hCore).h)
              (col : Fin (coreDagOutDims g2 hCore).w),
              elem (coreDagOutDims g2 hCore) yHwx ch r col =
                some (yCore.data ⟨flatIdx4D (coreDagOutDims g2 hCore) ch.val r.val col.val,
                  hsh ▸ flatIdx4D_lt (coreDagOutDims g2 hCore) ch r col⟩) :=
  e2e_core_to_hwx_sound

end Vane.Proofs.V2
