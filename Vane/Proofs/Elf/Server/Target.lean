module

public import Vane.Frontend.Lower

import Vane.Proofs.E2E.OnnxCoreSem
import Vane.Proofs.ProofHelpers
import Vane.Proofs.WeightTemplate
import all Vane.Frontend.Lower
import all Vane.UnifiedChain
import all Vane.VerifyChain
import all Vane.VerifyTileView
import all Vane.Backend.LayoutSelect
import Vane.IR.Passes.LayoutLift
import all Vane.IR.Passes.CoreFuse

public section

/-!
# Target Preservation Through `compileOnnxBytes` (`Vane.Proofs.Elf.ServerTarget`)

Isolated helper module proving `compileOnnxBytes_dag_target`: for any `.dag vc` chain compiled by
`compileOnnxBytes rawOnnx opts = .ok chain`, both `vc.prog.graph.target` and `vc.part.target`
equal `opts.target`. Kept separate from `ServerE2E.lean` so `import all` of CoreIR passes does not
slow down `whnf` in E2E frame proofs.
-/

namespace Vane.Proofs.Elf.ServerTarget

open Vane.IR
open Vane.Ane
open Vane.Spec
open Vane.Backend.Partition
open Vane.VerifyChain
open Vane.VerifyTileView
open Vane.UnifiedChain
open Vane.Frontend.Lower
open Vane.Proofs.ProofHelpers
open Vane.Proofs.E2E

private theorem findFirstNodeMatch_some_aux {Op : Type} {f : Nat → IRNode Op → Option (SSAGraph Op)} {k : Nat}
    {xs : List (IRNode Op)} {res : SSAGraph Op} (h : findFirstNodeMatch f k xs = some res) :
    ∃ (i : Nat) (hi : i < xs.length), f (k + i) (xs[i]'hi) = some res := by
  induction xs generalizing k with
  | nil => cases h
  | cons x rest ih =>
    unfold findFirstNodeMatch at h
    cases hf : f k x with
    | some v =>
      rw [hf] at h; cases h
      exact ⟨0, by simp, by simpa using hf⟩
    | none =>
      rw [hf] at h
      obtain ⟨i, hi, heq⟩ := ih h
      exact ⟨i + 1, by simp; omega, by simpa [show k + (i + 1) = k + 1 + i by omega] using heq⟩

private theorem viewSimplifyRule_preserves_target {Op : Type} [HasCoreOps Op]
    {r : RewriteRule Op} (hr : r ∈ viewSimplifyRules) {g g' : SSAGraph Op}
    (happ : r.apply g = some g') :
    g'.target = g.target := by
  simp only [viewSimplifyRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · unfold ruleTransposeId at happ
    obtain ⟨_, _, hmatch⟩ := findFirstNodeMatch_some_aux happ
    split at hmatch
    · split at hmatch
      · split at hmatch
        · cases hmatch; rfl
        · cases hmatch
      · cases hmatch
    · cases hmatch
  · unfold ruleTransposeCompose at happ
    obtain ⟨_, _, hmatch⟩ := findFirstNodeMatch_some_aux happ
    split at hmatch
    · split at hmatch
      · split at hmatch
        · split at hmatch
          · cases hmatch; rfl
          · cases hmatch
        · cases hmatch
      · cases hmatch
    · cases hmatch
  · unfold ruleReshapeId at happ
    obtain ⟨_, _, hmatch⟩ := findFirstNodeMatch_some_aux happ
    split at hmatch
    · split at hmatch
      · split at hmatch
        · cases hmatch; rfl
        · cases hmatch
      · cases hmatch
    · cases hmatch
  · unfold ruleReshapeCompose at happ
    obtain ⟨_, _, hmatch⟩ := findFirstNodeMatch_some_aux happ
    split at hmatch
    · split at hmatch
      · split at hmatch
        · cases hmatch; rfl
        · cases hmatch
      · cases hmatch
    · cases hmatch
  · unfold ruleSliceId at happ
    obtain ⟨_, _, hmatch⟩ := findFirstNodeMatch_some_aux happ
    split at hmatch
    · split at hmatch
      · dsimp only at hmatch
        split at hmatch
        · cases hmatch; rfl
        · cases hmatch
      · cases hmatch
    · cases hmatch

private theorem applyFirstRule_target {Op : Type} {rules : List (RewriteRule Op)}
    (hPres : ∀ r ∈ rules, ∀ g g', r.apply g = some g' → g'.target = g.target)
    {g g' : SSAGraph Op} (h : applyFirstRule rules g = some g') :
    g'.target = g.target := by
  induction rules with
  | nil => cases h
  | cons r rs ih =>
    unfold applyFirstRule at h
    cases ha : r.apply g with
    | some g1 =>
      rw [ha] at h; cases h
      exact hPres r List.mem_cons_self g g' ha
    | none =>
      rw [ha] at h
      exact ih (fun r' hr' => hPres r' (List.mem_cons_of_mem _ hr')) h

private theorem applyRewrites_target {Op : Type} {rules : List (RewriteRule Op)}
    (hPres : ∀ r ∈ rules, ∀ g g', r.apply g = some g' → g'.target = g.target)
    (fuel : Nat) (g : SSAGraph Op) :
    (applyRewrites fuel rules g).target = g.target := by
  induction fuel generalizing g with
  | zero => rfl
  | succ k ih =>
    unfold applyRewrites
    cases h : applyFirstRule rules g with
    | none => rfl
    | some g1 => exact (ih g1).trans (applyFirstRule_target hPres h)

private theorem viewSimplify_target {Op : Type} [HasCoreOps Op] (g : SSAGraph Op) (fuel : Nat) :
    (viewSimplify g fuel).target = g.target := by
  unfold viewSimplify
  dsimp only [dce]
  exact applyRewrites_target (fun _ hr _ _ happ => viewSimplifyRule_preserves_target hr happ) _ g

private theorem fuseConvActBitExactCore_target (g : SSAGraph CoreOp) :
    (fuseConvActBitExactCore g).1.target = g.target := by
  rw [fuseConvActBitExactCore_fst]
  dsimp only [dce]
  refine applyRewrites_target (fun r hr g0 g1 happ => ?_) _ g
  rcases List.mem_singleton.mp hr with rfl
  exact ruleFuseConvActBitExact_apply_some happ fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hg1 => by
    rw [hg1]; rfl

private theorem fuseMatmulTransposeBitExactLoop_target (fuel : Nat) (g : SSAGraph CoreOp) (acc : Nat) :
    (fuseMatmulTransposeBitExactLoop fuel g acc).1.target = g.target := by
  induction fuel generalizing g acc with
  | zero => rfl
  | succ f ih =>
    unfold fuseMatmulTransposeBitExactLoop
    cases hs : fuseMatmulTransposeBitExactStep g with
    | none => rfl
    | some g' =>
      have hStep : g'.target = g.target := by
        unfold fuseMatmulTransposeBitExactStep at hs
        obtain ⟨_, _, hmatch⟩ := findFirstNodeMatch_some_aux hs
        split at hmatch
        · split at hmatch
          · split at hmatch
            · cases hmatch; rfl
            · split at hmatch
              · cases hmatch; rfl
              · cases hmatch
          · cases hmatch
        · cases hmatch
      exact (ih g' (acc + 1)).trans hStep

private theorem stateT_bind_ok {σ ε α β : Type} {m : StateT σ (Except ε) α}
    {f : α → StateT σ (Except ε) β} {s s' : σ} {b : β}
    (h : (m >>= f).run s = .ok (b, s')) :
    ∃ a s1, m.run s = .ok (a, s1) ∧ (f a).run s1 = .ok (b, s') := by
  change (m.run s).bind (fun p => (f p.1).run p.2) = .ok (b, s') at h
  cases hm : m.run s with
  | error e => rw [hm] at h; cases h
  | ok p => rw [hm] at h; exact ⟨p.1, p.2, rfl, h⟩

private theorem lowerCoreToAne_target {g : SSAGraph CoreOp}
    {opts : Vane.Backend.LayoutSelect.LayoutSelectOptions} {aneProg : AneProgram}
    (h : Vane.Backend.LayoutSelect.lowerCoreToAne g opts = .ok aneProg) :
    aneProg.graph.target = g.target := by
  unfold Vane.Backend.LayoutSelect.lowerCoreToAne Vane.Backend.LayoutSelect.finalizeLowerCoreToAne at h
  obtain ⟨prog, hRaw, hFin⟩ := except_bind_ok h
  obtain ⟨_, _, hPure⟩ := except_bind_ok hFin
  cases hPure
  unfold Vane.Backend.LayoutSelect.lowerCoreToAneRaw at hRaw
  obtain ⟨_, _, h1⟩ := except_bind_ok hRaw
  obtain ⟨_, h2⟩ := except_ite_throw_ok h1
  obtain ⟨_, h3⟩ := except_ite_throw_ok h2
  obtain ⟨⟨p, stEnd⟩, hRun, hPure2⟩ := except_bind_ok h3
  cases hPure2
  obtain ⟨_, _, _, hR1⟩ := stateT_bind_ok hRun
  obtain ⟨_, _, _, hR2⟩ := stateT_bind_ok hR1
  obtain ⟨_, _, _, hR3⟩ := stateT_bind_ok hR2
  obtain ⟨_, _, _, hR4⟩ := stateT_bind_ok hR3
  obtain ⟨_, _, _, hR5⟩ := stateT_bind_ok hR4
  obtain ⟨_, _, _, hR6⟩ := stateT_bind_ok hR5
  cases hR6
  rfl

private theorem sealUnifiedPartitioned_prog {prog : AneProgram} {part : PartitionedProgram}
    {chain : VerifiedUnifiedChain} {vc : VerifiedChain}
    (h : sealUnifiedPartitioned prog part = .ok chain) (hKind : chain.kind = .dag vc) :
    vc.prog = prog := by
  unfold sealUnifiedPartitioned at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i vc' hVc
      split at h
      · cases h
      · cases h
        simp only [UnifiedChainKind.dag.injEq] at hKind
        subst hKind
        unfold verifyAndSealChain at hVc
        split at hVc
        · cases hVc; rfl
        · cases hVc

/-- Target preservation through `compileOnnxBytes` for `.dag vc` chains:
    both `vc.prog.graph.target` and `vc.part.target` equal `opts.target`. -/
theorem compileOnnxBytes_dag_target
    {rawOnnx : ByteArray} {opts : CompileOnnxOpts}
    {chain : VerifiedUnifiedChain} {vc : VerifiedChain}
    (hComp : compileOnnxBytes rawOnnx opts = .ok chain)
    (hKind : chain.kind = .dag vc) :
    vc.prog.graph.target = opts.target ∧ vc.part.target = opts.target := by
  unfold compileOnnxBytes at hComp
  obtain ⟨model, _, hModel⟩ := except_bind_ok hComp
  unfold compileOnnxModel at hModel
  obtain ⟨⟨⟩, _, h1⟩ := except_bind_ok hModel
  obtain ⟨g0, hLowerOnnx, h3⟩ := except_bind_ok h1
  obtain ⟨aneProg, hLowerAne, h4⟩ := except_bind_ok h3
  have hG0Tgt : g0.target = opts.target := by
    unfold lowerOnnxToCore at hLowerOnnx
    obtain ⟨_, _, hL00⟩ := except_bind_ok hLowerOnnx
    obtain ⟨_, _, hL0⟩ := except_bind_ok hL00
    obtain ⟨_, _, hL1⟩ := except_bind_ok hL0
    obtain ⟨_, hL2⟩ := except_ite_throw_ok hL1
    obtain ⟨_, _, hL3⟩ := except_bind_ok hL2
    obtain ⟨_, _, hL4⟩ := except_bind_ok hL3
    obtain ⟨_, _, hPureG0⟩ := except_bind_ok hL4
    cases hPureG0; rfl
  have hAneTgt : aneProg.graph.target = opts.target := by
    rw [lowerCoreToAne_target hLowerAne,
        fuseMatmulTransposeBitExactLoop_target,
        viewSimplify_target,
        show (dce (fuseConvActBitExactCore (layoutLiftCore g0)).1).target =
          (fuseConvActBitExactCore (layoutLiftCore g0)).1.target from rfl,
        fuseConvActBitExactCore_target,
        show (layoutLiftCore g0).target = g0.target from rfl,
        hG0Tgt]
  have hVcProg : vc.prog = aneProg := by
    by_cases hSp : (opts.spatialTileMode != .off) = true
    · simp only [hSp, ↓reduceIte] at h4
      obtain ⟨_, _, hSealSp⟩ := except_bind_ok h4
      unfold sealUnifiedSpatialTiled at hSealSp
      split at hSealSp
      · cases hSealSp
      · split at hSealSp
        · cases hSealSp
        · split at hSealSp
          · cases hSealSp
          · cases hSealSp; cases hKind
    · have hSpF : (opts.spatialTileMode != .off) = false := Bool.eq_false_iff.mpr hSp
      simp only [hSpF, Bool.false_eq_true, ↓reduceIte] at h4
      by_cases hPt : (opts.partitionMode == .off) = true
      · simp only [hPt, ↓reduceIte] at h4
        obtain ⟨_, _, hSealS⟩ := Vane.Proofs.compileSingle_sealed h4
        unfold sealUnifiedSingle at hSealS
        obtain ⟨part, _, hSP⟩ := except_bind_ok hSealS
        exact sealUnifiedPartitioned_prog hSP hKind
      · have hPtF : (opts.partitionMode == .off) = false := Bool.eq_false_iff.mpr hPt
        simp only [hPtF, Bool.false_eq_true, ↓reduceIte] at h4
        obtain ⟨_, _, hSealP⟩ := except_bind_ok h4
        exact sealUnifiedPartitioned_prog hSealP hKind
  have hProgTgt : vc.prog.graph.target = opts.target := by rw [hVcProg]; exact hAneTgt
  have hPartEq : vc.part.target = vc.prog.graph.target := by
    have hv := vc.valid
    unfold validatePartitionedChain at hv
    obtain ⟨_, hG, _⟩ := except_bind_ok hv
    unfold guardChain at hG
    split at hG
    · rename_i heq
      cases ht1 : vc.part.target <;> cases ht2 : vc.prog.graph.target <;> simp [ht1, ht2] at heq ⊢ <;>
        exact absurd heq (by decide)
    · cases hG
  exact ⟨hProgTgt, hPartEq.trans hProgTgt⟩

/-- Target preservation through `compileOnnxBytes` for `.spatialTile vt` chains:
    both `vt.prog.graph.target` and `vt.tiled.target` equal `opts.target`. -/
theorem compileOnnxBytes_spatialTile_target
    {rawOnnx : ByteArray} {opts : CompileOnnxOpts}
    {chain : VerifiedUnifiedChain} {vt : VerifiedTiledWithViews}
    (hComp : compileOnnxBytes rawOnnx opts = .ok chain)
    (hKind : chain.kind = .spatialTile vt) :
    vt.prog.graph.target = opts.target ∧ vt.tiled.target = opts.target := by
  unfold compileOnnxBytes at hComp
  obtain ⟨model, _, hModel⟩ := except_bind_ok hComp
  unfold compileOnnxModel at hModel
  obtain ⟨⟨⟩, _, h1⟩ := except_bind_ok hModel
  obtain ⟨g0, hLowerOnnx, h3⟩ := except_bind_ok h1
  obtain ⟨aneProg, hLowerAne, h4⟩ := except_bind_ok h3
  have hG0Tgt : g0.target = opts.target := by
    unfold lowerOnnxToCore at hLowerOnnx
    obtain ⟨_, _, hL00⟩ := except_bind_ok hLowerOnnx
    obtain ⟨_, _, hL0⟩ := except_bind_ok hL00
    obtain ⟨_, _, hL1⟩ := except_bind_ok hL0
    obtain ⟨_, hL2⟩ := except_ite_throw_ok hL1
    obtain ⟨_, _, hL3⟩ := except_bind_ok hL2
    obtain ⟨_, _, hL4⟩ := except_bind_ok hL3
    obtain ⟨_, _, hPureG0⟩ := except_bind_ok hL4
    cases hPureG0; rfl
  have hAneTgt : aneProg.graph.target = opts.target := by
    rw [lowerCoreToAne_target hLowerAne,
        fuseMatmulTransposeBitExactLoop_target,
        viewSimplify_target,
        show (dce (fuseConvActBitExactCore (layoutLiftCore g0)).1).target =
          (fuseConvActBitExactCore (layoutLiftCore g0)).1.target from rfl,
        fuseConvActBitExactCore_target,
        show (layoutLiftCore g0).target = g0.target from rfl,
        hG0Tgt]
  have hVtProg : vt.prog = aneProg := by
    by_cases hSp : (opts.spatialTileMode != .off) = true
    · simp only [hSp, ↓reduceIte] at h4
      obtain ⟨_, _, hSealSp⟩ := except_bind_ok h4
      unfold sealUnifiedSpatialTiled at hSealSp
      split at hSealSp
      · cases hSealSp
      · rename_i vt' hVt
        split at hSealSp
        · cases hSealSp
        · split at hSealSp
          · cases hSealSp
          · cases hSealSp
            simp only [UnifiedChainKind.spatialTile.injEq] at hKind
            subst hKind
            unfold verifyAndSealTiledWithViews at hVt
            split at hVt
            · cases hVt; rfl
            · cases hVt
    · have hSpF : (opts.spatialTileMode != .off) = false := Bool.eq_false_iff.mpr hSp
      simp only [hSpF, Bool.false_eq_true, ↓reduceIte] at h4
      by_cases hPt : (opts.partitionMode == .off) = true
      · simp only [hPt, ↓reduceIte] at h4
        obtain ⟨_, _, hSealS⟩ := Vane.Proofs.compileSingle_sealed h4
        unfold sealUnifiedSingle at hSealS
        obtain ⟨part, _, hSP⟩ := except_bind_ok hSealS
        unfold sealUnifiedPartitioned at hSP
        split at hSP
        · cases hSP
        · split at hSP
          · cases hSP
          · split at hSP
            · cases hSP
            · cases hSP; cases hKind
      · have hPtF : (opts.partitionMode == .off) = false := Bool.eq_false_iff.mpr hPt
        simp only [hPtF, Bool.false_eq_true, ↓reduceIte] at h4
        obtain ⟨_, _, hSealP⟩ := except_bind_ok h4
        unfold sealUnifiedPartitioned at hSealP
        split at hSealP
        · cases hSealP
        · split at hSealP
          · cases hSealP
          · split at hSealP
            · cases hSealP
            · cases hSealP; cases hKind
  have hProgTgt : vt.prog.graph.target = opts.target := by rw [hVtProg]; exact hAneTgt
  have hTiledEq : vt.tiled.target = vt.prog.graph.target := by
    have hv := vt.valid
    unfold validateSpatialTiledWithViews at hv
    obtain ⟨hNe, _⟩ := except_ite_throw_ok hv
    cases ht1 : vt.tiled.target <;> cases ht2 : vt.prog.graph.target <;> simp [ht1, ht2] at hNe ⊢ <;>
      exact absurd hNe (by decide)
  exact ⟨hProgTgt, hTiledEq.trans hProgTgt⟩

end Vane.Proofs.Elf.ServerTarget
