module

public import Vane.Spec.VaneMachine

import Vane.Proofs.Elf.Core.VaneSep.Model
import all Vane.Proofs.Elf.Core.VaneSep.Frame
import ProofLib.IPM.Dsl
import ProofLib.Solvers.BoundSolve

/-!
# Composable `VaneSpec` Hoare Triples & Slice Helpers (`Vane.Proofs.Elf.Core.VaneSep.Hoare`)

Provides:
1. Composable CPS separation-logic Hoare triple `VaneSpec` over `VaneServerStepReachesTrace`
   with built-in frame quantification and combinators `VaneSpec.conseq`, `VaneSpec.frame`,
   `VaneSpec.seq`, and `VaneSpec.natLoop`.
2. Reusable 8-byte slice splitting / merging helpers (`ptsTo_split_head8`, `rawPtsTo_split_head8`,
   `rawUninit_split_head8`, `rawObs_merge_head8`) for ELF bulk-copy and bulk-zero loops.
-/

namespace Vane.Proofs.Elf.Core.VaneSep

open AsmCore
open Arm64
open Vane.Spec
open Vane.Spec.VaneMachine
open AtomSep
open AtomSep.IPM

-- ============================================================================
-- 1. 8-Byte Slice Splitting & Merging Helpers
-- ============================================================================

private theorem ptsTo_split_head8 {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hlen : 8 ≤ bs.length) :
    IpmLogic.Entails (Prop_ := VaneSepProp) (IpmLogic.ptsTo addr dq bs)
      (IpmLogic.sepConj (IpmLogic.ptsTo addr dq (bs.take 8))
        (IpmLogic.ptsTo (addr + 8#64) dq (bs.drop 8))) := by
  ipm enter as h
  ipm have pure hle borrowing h by ptsTo_len_bound (L := instIpmLogicVaneSepProp)
  have hTake : (bs.take 8).length = 8 := by list_solve
  have hSum : (bs.take 8).length + (bs.drop 8).length ≤ 2 ^ 64 := by
    rw [List.length_take, List.length_drop]; bound_solve
  have hEq : IpmLogic.ptsTo (Prop_ := VaneSepProp) addr dq bs =
      IpmLogic.sepConj (IpmLogic.ptsTo addr dq (bs.take 8))
        (IpmLogic.ptsTo (addr + 8#64) dq (bs.drop 8)) := by
    have h1 := IpmLogic.ptsTo_append (self := instIpmLogicVaneSepProp) (addr := addr) (dq := dq) hSum
    rw [List.take_append_drop, hTake] at h1
    exact h1
  ipm exit
  exact IpmLogic.entails_trans (IpmLogic.sepConj_elim_right _ _) (IpmLogic.entails_of_eq hEq)

private theorem rawPtsTo_split_head8 {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hlen : 8 ≤ bs.length) (hmax : bs.length ≤ 2 ^ 64) :
    IpmLogic.Entails (Prop_ := VaneSepProp) (rawPtsTo addr dq bs)
      (IpmLogic.sepConj (rawPtsTo addr dq (bs.take 8))
        (rawPtsTo (addr + 8#64) dq (bs.drop 8))) := by
  have hTake : (bs.take 8).length = 8 := by list_solve
  have hSum : (bs.take 8).length + (bs.drop 8).length ≤ 2 ^ 64 := by
    rw [List.length_take, List.length_drop]; omega
  have h1 := rawPtsTo_append (addr := addr) (dq := dq) hSum
  rw [List.take_append_drop, hTake] at h1
  exact IpmLogic.entails_of_eq h1

private theorem rawUninit_split_head8 {addr : BitVec 64} {q' : Nat}
    (hmax : 8 * (q' + 1) ≤ 2 ^ 64) :
    IpmLogic.Entails (Prop_ := VaneSepProp) (rawUninit addr (8 * (q' + 1)))
      (IpmLogic.sepConj (rawUninit addr 8) (rawUninit (addr + 8#64) (8 * q'))) := by
  have h1 := rawUninit_add (addr := addr) (n := 8) (m := 8 * q') (by omega)
  rw [show 8 + 8 * q' = 8 * (q' + 1) by omega] at h1
  exact IpmLogic.entails_of_eq h1

private theorem rawObs_merge_head8 {addr : BitVec 64} {bs1 bs2 : List (BitVec 8)}
    (h1len : bs1.length = 8) (hmax : bs1.length + bs2.length ≤ 2 ^ 64) :
    IpmLogic.Entails (Prop_ := VaneSepProp)
      (IpmLogic.sepConj (rawObs addr bs1) (rawObs (addr + 8#64) bs2))
      (rawObs addr (bs1 ++ bs2)) := by
  have h := rawObs_append (addr := addr) (bs1 := bs1) (bs2 := bs2) hmax
  rw [h1len] at h
  exact IpmLogic.entails_of_eq h.symm

-- ============================================================================
-- 2. Composable `VaneSpec` Hoare Triple Layer over `VaneServerStepReachesTrace`
-- ============================================================================

/-- CPS separation-logic Hoare triple over `VaneServerStepReachesTrace`.
    Universally quantifies over continuation `done`, trace `tr`, and spatial frame `R`,
    making `VaneSpec.frame`, `VaneSpec.conseq`, `VaneSpec.seq`, and `VaneSpec.natLoop`
    first-class composable combinators. -/
private def VaneSpec (target : TaskStream.Target)
    (Pre : VaneState → Prop) (P : VaneSepProp)
    (Post : VaneState → VaneState → Prop) (Q : VaneSepProp) : Prop :=
  ∀ (done : VaneState → List VaneEffect → Prop) (s : VaneState) (tr : List VaneEffect) (R : VaneSepProp),
    Pre s →
    (IpmLogic.sepConj P R).holds s →
    (∀ s', Post s s' → (IpmLogic.sepConj Q R).holds s' → VaneServerStepReachesTrace target done s' tr) →
    VaneServerStepReachesTrace target done s tr

private theorem VaneSpec.frame {target : TaskStream.Target}
    {Pre : VaneState → Prop} {P Q : VaneSepProp} {Post : VaneState → VaneState → Prop}
    (F : VaneSepProp)
    (h : VaneSpec target Pre P Post Q) :
    VaneSpec target Pre (IpmLogic.sepConj P F) Post (IpmLogic.sepConj Q F) := by
  intro done s tr R hpre hhold hcont
  have h1 : (IpmLogic.sepConj P (IpmLogic.sepConj F R)).holds s :=
    holds_entails hhold (by ipm enter as [[hP, hF], hR]; ipm frame)
  refine h done s tr (IpmLogic.sepConj F R) hpre h1 fun s' hpost hhold' => ?_
  exact hcont s' hpost (holds_entails hhold' (by ipm enter as [hQ, [hF, hR]]; ipm frame))

private theorem VaneSpec.conseq {target : TaskStream.Target}
    {Pre Pre' : VaneState → Prop} {P P' Q Q' : VaneSepProp}
    {Post Post' : VaneState → VaneState → Prop}
    (h : VaneSpec target Pre P Post Q)
    (hPre : ∀ s, Pre' s → Pre s)
    (hEntP : ∀ s, Pre' s → IpmLogic.Entails P' P)
    (hPost : ∀ s s', Pre' s → Post s s' → Post' s s')
    (hEntQ : ∀ s, Pre' s → IpmLogic.Entails Q Q') :
    VaneSpec target Pre' P' Post' Q' := by
  intro done s tr R hpre' hhold' hcont
  refine h done s tr R (hPre s hpre')
    (holds_entails hhold' (IpmLogic.sepConj_mono_left R (hEntP s hpre')))
    fun s' hpost hhold => ?_
  exact hcont s' (hPost s s' hpre' hpost)
    (holds_entails hhold (IpmLogic.sepConj_mono_left R (hEntQ s hpre')))

private theorem VaneSpec.seq {target : TaskStream.Target}
    {Pre1 Pre2 : VaneState → Prop} {P1 P2 P3 : VaneSepProp}
    {Post1 Post2 Post12 : VaneState → VaneState → Prop}
    (h1 : VaneSpec target Pre1 P1 Post1 P2)
    (h2 : VaneSpec target Pre2 P2 Post2 P3)
    (hMid : ∀ s s1, Pre1 s → Post1 s s1 → Pre2 s1)
    (hTrans : ∀ s s1 s2, Pre1 s → Post1 s s1 → Post2 s1 s2 → Post12 s s2) :
    VaneSpec target Pre1 P1 Post12 P3 := by
  intro done s tr R hpre1 hhold1 hcont
  refine h1 done s tr R hpre1 hhold1 fun s1 hpost1 hhold2 => ?_
  exact h2 done s1 tr R (hMid s s1 hpre1 hpost1) hhold2 fun s2 hpost2 hhold3 =>
    hcont s2 (hTrans s s1 s2 hpre1 hpost1 hpost2) hhold3

/-- Counted `Nat`-loop combinator built directly from `VaneSpec.seq`, `VaneSpec.frame`, and
    `VaneSpec.conseq`: decomposes an `n`-iteration ELF loop into a base exit spec and a single
    iteration step spec with spatial frame `StepFrame k x`. -/
private theorem VaneSpec.natLoop {target : TaskStream.Target} {α : Type}
    (Pre : Nat → α → VaneState → Prop)
    (P Q : Nat → α → VaneSepProp)
    (Post : Nat → α → VaneState → VaneState → Prop)
    (next : α → α)
    (StepPost : Nat → α → VaneState → VaneState → Prop)
    (StepFrame : Nat → α → VaneSepProp)
    (hBase : ∀ x, VaneSpec target (Pre 0 x) (P 0 x) (Post 0 x) (Q 0 x))
    (hStep : ∀ k x,
      VaneSpec target (Pre (k + 1) x) (P (k + 1) x) (StepPost k x)
        (IpmLogic.sepConj (P k (next x)) (StepFrame k x)))
    (hStepPre : ∀ k x s s1, Pre (k + 1) x s → StepPost k x s s1 → Pre k (next x) s1)
    (hPostTrans : ∀ k x s s1 s2, Pre (k + 1) x s → StepPost k x s s1 →
      Post k (next x) s1 s2 → Post (k + 1) x s s2)
    (hMergeQ : ∀ k x s, Pre (k + 1) x s →
      IpmLogic.Entails (IpmLogic.sepConj (Q k (next x)) (StepFrame k x)) (Q (k + 1) x)) :
    ∀ n x, VaneSpec target (Pre n x) (P n x) (Post n x) (Q n x) := by
  intro n
  induction n with
  | zero => exact hBase
  | succ k ih =>
    intro x
    have hRest := (ih (next x)).frame (StepFrame k x)
    have hSeq := VaneSpec.seq (hStep k x) hRest
      (fun s s1 hpre hsp => hStepPre k x s s1 hpre hsp)
      (fun s s1 s2 hpre hsp hpost => hPostTrans k x s s1 s2 hpre hsp hpost)
    exact VaneSpec.conseq hSeq (fun _ h => h) (fun _ _ => IpmLogic.entails_refl _)
      (fun _ _ _ h => h) (fun s hpre => hMergeQ k x s hpre)

-- ============================================================================
-- 3. Reusable 8-Byte Bulk Copy & Zero `VaneSpec` Loop Combinators
-- ============================================================================

/-- Generic 8-byte copy loop over user-VA `ptsTo` buffers: lifts ANY single-iteration
    `write64 dst (read64 src)` step witness into a full `q`-word `VaneSpec` using
    `VaneSpec.natLoop`, `ptsTo_split_head8`, `holds_write64_frame`, and `ipm` (`combine` + `frame`). -/
private theorem VaneSpec.copy8_ptsTo_loop {target : TaskStream.Target} (dq : Dfrac)
    (LoopPre : Nat → BitVec 64 → BitVec 64 → VaneState → Prop)
    (LoopPost : VaneState → VaneState → Prop)
    (StepPost : Nat → BitVec 64 → BitVec 64 → VaneState → VaneState → Prop)
    (hBase : ∀ done s tr dst src,
      LoopPre 0 dst src s →
      (∀ s', LoopPost s s' → s'.cpu.mem = s.cpu.mem → s'.dev = s.dev →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr)
    (hStep : ∀ done s tr k dst src,
      8 * (k + 1) < 2 ^ 64 →
      LoopPre (k + 1) dst src s →
      s.cpu.mem.canRead src 8 = true →
      s.cpu.mem.canWrite dst 8 = true →
      (∀ s1, StepPost k dst src s s1 →
        s1.cpu.mem = s.cpu.mem.write64 dst (s.cpu.mem.read64 src) →
        s1.dev = s.dev →
        VaneServerStepReachesTrace target done s1 tr) →
      VaneServerStepReachesTrace target done s tr)
    (hStepPre : ∀ k dst src s s1,
      LoopPre (k + 1) dst src s → StepPost k dst src s s1 → LoopPre k (dst + 8#64) (src + 8#64) s1)
    (hPostTrans : ∀ k dst src s s1 s2,
      LoopPre (k + 1) dst src s → StepPost k dst src s s1 → LoopPost s1 s2 → LoopPost s s2) :
    ∀ (q : Nat) (dst src : BitVec 64) (dstBs srcBs : List (BitVec 8)),
      VaneSpec target
        (fun s => 8 * q < 2 ^ 64 ∧ dstBs.length = 8 * q ∧ srcBs.length = 8 * q ∧ LoopPre q dst src s)
        (IpmLogic.sepConj (IpmLogic.ptsTo dst .full dstBs) (IpmLogic.ptsTo src dq srcBs))
        LoopPost
        (IpmLogic.sepConj (IpmLogic.ptsTo dst .full srcBs) (IpmLogic.ptsTo src dq srcBs)) := by
  have hloop : ∀ (q : Nat) (x : BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 8)),
      VaneSpec target
        (fun s => 8 * q < 2 ^ 64 ∧ x.2.2.1.length = 8 * q ∧ x.2.2.2.length = 8 * q ∧ LoopPre q x.1 x.2.1 s)
        (IpmLogic.sepConj (IpmLogic.ptsTo x.1 .full x.2.2.1) (IpmLogic.ptsTo x.2.1 dq x.2.2.2))
        LoopPost
        (IpmLogic.sepConj (IpmLogic.ptsTo x.1 .full x.2.2.2) (IpmLogic.ptsTo x.2.1 dq x.2.2.2)) := by
    refine VaneSpec.natLoop
      (Pre := fun k x s => 8 * k < 2 ^ 64 ∧ x.2.2.1.length = 8 * k ∧ x.2.2.2.length = 8 * k ∧ LoopPre k x.1 x.2.1 s)
      (P := fun _ x => IpmLogic.sepConj (IpmLogic.ptsTo x.1 .full x.2.2.1) (IpmLogic.ptsTo x.2.1 dq x.2.2.2))
      (Q := fun _ x => IpmLogic.sepConj (IpmLogic.ptsTo x.1 .full x.2.2.2) (IpmLogic.ptsTo x.2.1 dq x.2.2.2))
      (Post := fun _ _ => LoopPost)
      (next := fun x => (x.1 + 8#64, x.2.1 + 8#64, x.2.2.1.drop 8, x.2.2.2.drop 8))
      (StepPost := fun k x s s1 => 8 * k < 2 ^ 64 ∧ (x.2.2.1.drop 8).length = 8 * k ∧
        (x.2.2.2.drop 8).length = 8 * k ∧ StepPost k x.1 x.2.1 s s1)
      (StepFrame := fun _ x =>
        IpmLogic.sepConj (IpmLogic.ptsTo x.1 .full (x.2.2.2.take 8))
          (IpmLogic.ptsTo x.2.1 dq (x.2.2.2.take 8)))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨dst, src, dstBs, srcBs⟩ done s tr R ⟨_, hdLen, hsLen, hpre⟩ hhold hcont
      dsimp only at hdLen hsLen
      have hdn : dstBs = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hsn : srcBs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hdn; subst hsn
      exact hBase done s tr dst src hpre fun s' hpost hmem hdev =>
        hcont s' hpost (holds_same_mem_dev hhold hmem hdev)
    · rintro k ⟨dst, src, dstBs, srcBs⟩ done s tr R ⟨hqLt, hdLen, hsLen, hpre⟩ hhold hcont
      dsimp only at hdLen hsLen
      have hsplit : (IpmLogic.sepConj (IpmLogic.ptsTo dst .full (dstBs.take 8))
          (IpmLogic.sepConj (IpmLogic.ptsTo src dq (srcBs.take 8))
            (IpmLogic.sepConj (IpmLogic.ptsTo (dst + 8#64) .full (dstBs.drop 8))
              (IpmLogic.sepConj (IpmLogic.ptsTo (src + 8#64) dq (srcBs.drop 8)) R)))).holds s :=
        holds_entails hhold (by
          ipm enter as [[hDst, hSrc], hR]
          ipm have [hd0, hdTail] consuming hDst by ptsTo_split_head8 (bs := dstBs) (by omega)
          ipm have [hs0, hsTail] consuming hSrc by ptsTo_split_head8 (bs := srcBs) (by omega)
          ipm frame)
      have hcw8 : s.cpu.mem.canWrite dst 8 = true := by
        have hw := holds_ptsTo_canWrite hsplit
        rwa [show (dstBs.take 8).length = 8 by rw [List.length_take]; omega] at hw
      have hSrcRead : s.cpu.mem.readBytes src 8 = srcBs.take 8 ∧ s.cpu.mem.canRead src 8 = true := by
        have hr := holds_ptsTo_readBytes (addr := src) (dq := dq) (bs := srcBs.take 8) (R := R)
          (holds_entails hsplit (by ipm enter as [_, [hs0, [_, [_, hR]]]]; ipm frame))
        rwa [show (srcBs.take 8).length = 8 by rw [List.length_take]; omega] at hr
      refine hStep done s tr k dst src hqLt hpre hSrcRead.2 hcw8 fun s1 hsp hmem1 hdev1 => ?_
      have hwrite := holds_write64_frame (v := s.cpu.mem.read64 src) hsplit
        (by rw [List.length_take]; omega)
      rw [read64_leBytes64_of_readBytes s.cpu.mem src (srcBs.take 8) hSrcRead.1] at hwrite
      have hhold1 : (IpmLogic.sepConj
          (IpmLogic.sepConj
            (IpmLogic.sepConj (IpmLogic.ptsTo (dst + 8#64) .full (dstBs.drop 8))
              (IpmLogic.ptsTo (src + 8#64) dq (srcBs.drop 8)))
            (IpmLogic.sepConj (IpmLogic.ptsTo dst .full (srcBs.take 8))
              (IpmLogic.ptsTo src dq (srcBs.take 8))))
          R).holds s1 :=
        holds_entails (holds_same_mem_dev hwrite hmem1 hdev1) (by
          ipm enter as [hd0, [hs0, [hdTail, [hsTail, hR]]]]
          ipm frame)
      exact hcont s1 ⟨by omega, by dsimp only; rw [List.length_drop]; omega,
        by dsimp only; rw [List.length_drop]; omega, hsp⟩ hhold1
    · intro k x s s1 hpre hsp
      exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hStepPre k x.1 x.2.1 s s1 hpre.2.2.2 hsp.2.2.2⟩
    · intro k x s s1 s2 hpre hsp hpost
      exact hPostTrans k x.1 x.2.1 s s1 s2 hpre.2.2.2 hsp.2.2.2 hpost
    · rintro k ⟨dst, src, _, srcBs⟩ _ ⟨_, _, hsLen, _⟩
      dsimp only at hsLen ⊢
      have hsTake : (srcBs.take 8).length = 8 := by rw [List.length_take]; omega
      have hsRe : srcBs.take 8 ++ srcBs.drop 8 = srcBs := List.take_append_drop 8 srcBs
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 (srcBs.take 8).length by rw [hsTake]]
      ipm enter as [[hdTail, hsTail], [hd0, hs0]]
      ipm have hdAll := combine [hd0, hdTail]
      ipm have hsAll := combine [hs0, hsTail]
      rw [hsRe]
      ipm frame
  intro q dst src dstBs srcBs
  exact hloop q (dst, src, dstBs, srcBs)

/-- Generic 8-byte copy loop over arbitrary 64-bit `rawUninit` / `rawPtsTo` buffers (no `USER_VA_LIMIT`
    bound): lifts any single-iteration `write64 dst (read64 src)` step into a `q`-word `VaneSpec`. -/
private theorem VaneSpec.copy8_raw_loop {target : TaskStream.Target}
    (LoopPre : Nat → BitVec 64 → BitVec 64 → VaneState → Prop)
    (LoopPost : VaneState → VaneState → Prop)
    (StepPost : Nat → BitVec 64 → BitVec 64 → VaneState → VaneState → Prop)
    (hBase : ∀ done s tr dst src,
      LoopPre 0 dst src s →
      (∀ s', LoopPost s s' → s'.cpu.mem = s.cpu.mem → s'.dev = s.dev →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr)
    (hStep : ∀ done s tr k dst src,
      8 * (k + 1) < 2 ^ 64 →
      LoopPre (k + 1) dst src s →
      s.cpu.mem.canRead src 8 = true →
      s.cpu.mem.canWrite dst 8 = true →
      (∀ s1, StepPost k dst src s s1 →
        s1.cpu.mem = s.cpu.mem.write64 dst (s.cpu.mem.read64 src) →
        s1.dev = s.dev →
        VaneServerStepReachesTrace target done s1 tr) →
      VaneServerStepReachesTrace target done s tr)
    (hStepPre : ∀ k dst src s s1,
      LoopPre (k + 1) dst src s → StepPost k dst src s s1 → LoopPre k (dst + 8#64) (src + 8#64) s1)
    (hPostTrans : ∀ k dst src s s1 s2,
      LoopPre (k + 1) dst src s → StepPost k dst src s s1 → LoopPost s1 s2 → LoopPost s s2) :
    ∀ (q : Nat) (dst src : BitVec 64) (srcBs : List (BitVec 8)),
      VaneSpec target
        (fun s => 8 * q < 2 ^ 64 ∧ srcBs.length = 8 * q ∧ LoopPre q dst src s)
        (IpmLogic.sepConj (rawUninit dst (8 * q)) (rawPtsTo src .discarded srcBs))
        LoopPost
        (IpmLogic.sepConj (rawObs dst srcBs) (rawPtsTo src .discarded srcBs)) := by
  have hloop : ∀ (q : Nat) (x : BitVec 64 × BitVec 64 × List (BitVec 8)),
      VaneSpec target
        (fun s => 8 * q < 2 ^ 64 ∧ x.2.2.length = 8 * q ∧ LoopPre q x.1 x.2.1 s)
        (IpmLogic.sepConj (rawUninit x.1 (8 * q)) (rawPtsTo x.2.1 .discarded x.2.2))
        LoopPost
        (IpmLogic.sepConj (rawObs x.1 x.2.2) (rawPtsTo x.2.1 .discarded x.2.2)) := by
    refine VaneSpec.natLoop
      (Pre := fun k x s => 8 * k < 2 ^ 64 ∧ x.2.2.length = 8 * k ∧ LoopPre k x.1 x.2.1 s)
      (P := fun k x => IpmLogic.sepConj (rawUninit x.1 (8 * k)) (rawPtsTo x.2.1 .discarded x.2.2))
      (Q := fun _ x => IpmLogic.sepConj (rawObs x.1 x.2.2) (rawPtsTo x.2.1 .discarded x.2.2))
      (Post := fun _ _ => LoopPost)
      (next := fun x => (x.1 + 8#64, x.2.1 + 8#64, x.2.2.drop 8))
      (StepPost := fun k x s s1 => 8 * k < 2 ^ 64 ∧ (x.2.2.drop 8).length = 8 * k ∧
        StepPost k x.1 x.2.1 s s1)
      (StepFrame := fun _ x =>
        IpmLogic.sepConj (rawObs x.1 (x.2.2.take 8)) (rawPtsTo x.2.1 .discarded (x.2.2.take 8)))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨dst, src, srcBs⟩ done s tr R ⟨_, hlen, hpre⟩ hhold hcont
      dsimp only at hlen
      have hsn : srcBs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hsn
      refine hBase done s tr dst src hpre fun s' hpost hmem hdev => ?_
      have hhold' : (IpmLogic.sepConj (IpmLogic.sepConj (rawObs dst []) (rawPtsTo src .discarded [])) R).holds s' := by
        refine holds_entails (holds_same_mem_dev hhold hmem hdev) ?_
        rw [Nat.mul_zero, rawUninit_zero, rawObs_nil]
        exact IpmLogic.entails_refl _
      exact hcont s' hpost hhold'
    · rintro k ⟨dst, src, srcBs⟩ done s tr R ⟨hqLt, hlen, hpre⟩ hhold hcont
      dsimp only at hlen
      have hsplit : (IpmLogic.sepConj (rawUninit dst 8)
          (IpmLogic.sepConj (rawPtsTo src .discarded (srcBs.take 8))
            (IpmLogic.sepConj (rawUninit (dst + 8#64) (8 * k))
              (IpmLogic.sepConj (rawPtsTo (src + 8#64) .discarded (srcBs.drop 8)) R)))).holds s :=
        holds_entails hhold (by
          ipm enter as [[hDst, hSrc], hR]
          ipm have [hd0, hdTail] consuming hDst by rawUninit_split_head8 (q' := k) (by omega)
          ipm have [hs0, hsTail] consuming hSrc by rawPtsTo_split_head8 (bs := srcBs) (by omega) (by omega)
          ipm frame)
      have hcw8 : s.cpu.mem.canWrite dst 8 = true := holds_rawUninit_canWrite hsplit
      have hSrcRead : s.cpu.mem.readBytes src 8 = srcBs.take 8 ∧ s.cpu.mem.canRead src 8 = true := by
        have hr := holds_rawPtsTo_readBytes (addr := src) (dq := .discarded) (bs := srcBs.take 8) (R := R)
          (holds_entails hsplit (by ipm enter as [_, [hs0, [_, [_, hR]]]]; ipm frame))
        rwa [show (srcBs.take 8).length = 8 by rw [List.length_take]; omega] at hr
      refine hStep done s tr k dst src hqLt hpre hSrcRead.2 hcw8 fun s1 hsp hmem1 hdev1 => ?_
      have hwrite := holds_write64_rawUninit_frame (v := s.cpu.mem.read64 src) hsplit
      rw [read64_leBytes64_of_readBytes s.cpu.mem src (srcBs.take 8) hSrcRead.1] at hwrite
      have hhold1 : (IpmLogic.sepConj
          (IpmLogic.sepConj
            (IpmLogic.sepConj (rawUninit (dst + 8#64) (8 * k)) (rawPtsTo (src + 8#64) .discarded (srcBs.drop 8)))
            (IpmLogic.sepConj (rawObs dst (srcBs.take 8)) (rawPtsTo src .discarded (srcBs.take 8))))
          R).holds s1 :=
        holds_entails (holds_same_mem_dev hwrite hmem1 hdev1) (by
          ipm enter as [hd0, [hs0, [hdTail, [hsTail, hR]]]]
          ipm frame)
      exact hcont s1 ⟨by omega, by dsimp only; rw [List.length_drop]; omega, hsp⟩ hhold1
    · intro k x s s1 hpre hsp
      exact ⟨hsp.1, hsp.2.1, hStepPre k x.1 x.2.1 s s1 hpre.2.2 hsp.2.2⟩
    · intro k x s s1 s2 hpre hsp hpost
      exact hPostTrans k x.1 x.2.1 s s1 s2 hpre.2.2 hsp.2.2 hpost
    · rintro k ⟨dst, src, srcBs⟩ _ ⟨hqLt, hlen, _⟩
      dsimp only at hlen
      have htakeLen : (srcBs.take 8).length = 8 := by rw [List.length_take]; omega
      have hsum : (srcBs.take 8).length + (srcBs.drop 8).length ≤ 2 ^ 64 := by
        rw [List.length_take, List.length_drop]; omega
      have hDstMerge : IpmLogic.Entails (Prop_ := VaneSepProp)
          (IpmLogic.sepConj (rawObs dst (srcBs.take 8)) (rawObs (dst + 8#64) (srcBs.drop 8)))
          (rawObs dst srcBs) := by
        have h := rawObs_merge_head8 (addr := dst) (bs1 := srcBs.take 8) (bs2 := srcBs.drop 8) htakeLen hsum
        rwa [List.take_append_drop] at h
      have hSrcMerge : IpmLogic.Entails (Prop_ := VaneSepProp)
          (IpmLogic.sepConj (rawPtsTo src .discarded (srcBs.take 8))
            (rawPtsTo (src + 8#64) .discarded (srcBs.drop 8)))
          (rawPtsTo src .discarded srcBs) := by
        have h := rawPtsTo_append (addr := src) (dq := .discarded) (bs1 := srcBs.take 8) (bs2 := srcBs.drop 8) hsum
        rw [List.take_append_drop, htakeLen] at h
        exact IpmLogic.entails_of_eq h.symm
      exact IpmLogic.entails_trans
        (by ipm enter as [[hdTail, hsTail], [hd0, hs0]]; ipm frame)
        (IpmLogic.sepConj_mono hDstMerge hSrcMerge)
  intro q dst src srcBs
  exact hloop q (dst, src, srcBs)

/-- Generic 8-byte zeroing loop over `rawUninit dst (8 * q)` producing
    `rawObs dst (List.replicate (8 * q) 0#8)`. -/
private theorem VaneSpec.memzero8_raw_loop {target : TaskStream.Target}
    (LoopPre : Nat → BitVec 64 → VaneState → Prop)
    (LoopPost : VaneState → VaneState → Prop)
    (StepPost : Nat → BitVec 64 → VaneState → VaneState → Prop)
    (hBase : ∀ done s tr dst,
      LoopPre 0 dst s →
      (∀ s', LoopPost s s' → s'.cpu.mem = s.cpu.mem → s'.dev = s.dev →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr)
    (hStep : ∀ done s tr k dst,
      8 * (k + 1) < 2 ^ 64 →
      LoopPre (k + 1) dst s →
      s.cpu.mem.canWrite dst 8 = true →
      (∀ s1, StepPost k dst s s1 →
        s1.cpu.mem = s.cpu.mem.write64 dst 0#64 →
        s1.dev = s.dev →
        VaneServerStepReachesTrace target done s1 tr) →
      VaneServerStepReachesTrace target done s tr)
    (hStepPre : ∀ k dst s s1,
      LoopPre (k + 1) dst s → StepPost k dst s s1 → LoopPre k (dst + 8#64) s1)
    (hPostTrans : ∀ k dst s s1 s2,
      LoopPre (k + 1) dst s → StepPost k dst s s1 → LoopPost s1 s2 → LoopPost s s2) :
    ∀ (q : Nat) (dst : BitVec 64),
      VaneSpec target
        (fun s => 8 * q < 2 ^ 64 ∧ LoopPre q dst s)
        (rawUninit dst (8 * q))
        LoopPost
        (rawObs dst (List.replicate (8 * q) 0#8)) := by
  refine VaneSpec.natLoop
    (Pre := fun k dst s => 8 * k < 2 ^ 64 ∧ LoopPre k dst s)
    (P := fun k dst => rawUninit dst (8 * k))
    (Q := fun k dst => rawObs dst (List.replicate (8 * k) 0#8))
    (Post := fun _ _ => LoopPost)
    (next := fun dst => dst + 8#64)
    (StepPost := fun k dst s s1 => 8 * k < 2 ^ 64 ∧ StepPost k dst s s1)
    (StepFrame := fun _ dst => rawObs dst (List.replicate 8 0#8))
    ?_ ?_ ?_ ?_ ?_
  · intro dst done s tr R ⟨_, hpre⟩ hhold hcont
    refine hBase done s tr dst hpre fun s' hpost hmem hdev => ?_
    have hhold' : (IpmLogic.sepConj (rawObs dst (List.replicate 0 0#8)) R).holds s' := by
      refine holds_entails (holds_same_mem_dev hhold hmem hdev) ?_
      rw [Nat.mul_zero, rawUninit_zero, List.replicate_zero, rawObs_nil]
      exact IpmLogic.entails_refl _
    exact hcont s' hpost hhold'
  · intro k dst done s tr R ⟨hqLt, hpre⟩ hhold hcont
    have hsplit : (IpmLogic.sepConj (rawUninit dst 8)
        (IpmLogic.sepConj (rawUninit (dst + 8#64) (8 * k)) R)).holds s :=
      holds_entails hhold (by
        ipm enter as [hDst, hR]
        ipm have [hHead, hTail] consuming hDst by rawUninit_split_head8 (q' := k) (by omega)
        ipm frame)
    have hcw8 : s.cpu.mem.canWrite dst 8 = true := holds_rawUninit_canWrite hsplit
    refine hStep done s tr k dst hqLt hpre hcw8 fun s1 hsp hmem1 hdev1 => ?_
    have hwrite := holds_write64_rawUninit_frame (v := 0#64) hsplit
    rw [leBytes64_zero] at hwrite
    have hhold1 : (IpmLogic.sepConj
        (IpmLogic.sepConj (rawUninit (dst + 8#64) (8 * k)) (rawObs dst (List.replicate 8 0#8)))
        R).holds s1 :=
      holds_entails (holds_same_mem_dev hwrite hmem1 hdev1) (by
        ipm enter as [hHead, [hTail, hR]]
        ipm frame)
    exact hcont s1 ⟨by omega, hsp⟩ hhold1
  · intro k dst s s1 hpre hsp
    exact ⟨hsp.1, hStepPre k dst s s1 hpre.2 hsp.2⟩
  · intro k dst s s1 s2 hpre hsp hpost
    exact hPostTrans k dst s s1 s2 hpre.2 hsp.2 hpost
  · intro k dst _ hpre
    have hqLt := hpre.1
    have hrep : List.replicate 8 (0#8 : BitVec 8) ++ List.replicate (8 * k) 0#8 =
        List.replicate (8 * (k + 1)) 0#8 := by
      rw [show 8 * (k + 1) = 8 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]; rfl
    rw [← hrep]
    have hmerge := rawObs_merge_head8 (addr := dst) (bs1 := List.replicate 8 0#8)
      (bs2 := List.replicate (8 * k) 0#8) (List.length_replicate) (by rw [List.length_replicate, List.length_replicate]; omega)
    exact IpmLogic.entails_trans
      (by ipm enter as [hTail, hHead]; ipm frame) hmerge

/-- Focus active slot `slotIdx < 2`'s output window `[outOff, outOff + outLen)` out of a 2-slot
    ping-pong buffer `ptsTo base .full shmBs`, automatically framing the disjoint other slot
    `1 - slotIdx`. -/
private theorem ptsTo_pingpong_focus {base : BitVec 64} {shmBs : List (BitVec 8)}
    {slotStride outOff outLen slotIdx : Nat}
    (hslot : slotIdx < 2)
    (htwo : 2 * slotStride ≤ shmBs.length)
    (hout : outOff + outLen ≤ slotStride) :
    let activeSlotBs := if slotIdx = 0 then shmBs.take slotStride else (shmBs.drop slotStride).take slotStride
    let otherSlotBs := if slotIdx = 0 then (shmBs.drop slotStride).take slotStride else shmBs.take slotStride
    IpmLogic.Entails (Prop_ := VaneSepProp)
      (IpmLogic.ptsTo base .full shmBs)
      (IpmLogic.sepConj
        (IpmLogic.ptsTo (base + BitVec.ofNat 64 (slotIdx * slotStride + outOff)) .full
          ((activeSlotBs.drop outOff).take outLen))
        (IpmLogic.ptsTo (base + BitVec.ofNat 64 ((1 - slotIdx) * slotStride)) .full otherSlotBs)) := by
  intro activeSlotBs otherSlotBs
  have hS0Len : (shmBs.take slotStride).length = slotStride := by rw [List.length_take]; omega
  have hS1Len : ((shmBs.drop slotStride).take slotStride).length = slotStride := by
    rw [List.length_take, List.length_drop]; omega
  have hTwo : IpmLogic.Entails (Prop_ := VaneSepProp)
      (IpmLogic.ptsTo base .full shmBs)
      (IpmLogic.sepConj (IpmLogic.ptsTo base .full (shmBs.take slotStride))
        (IpmLogic.ptsTo (base + BitVec.ofNat 64 slotStride) .full ((shmBs.drop slotStride).take slotStride))) := by
    ipm enter as hShm
    ipm have pure hle borrowing hShm by ptsTo_len_bound (L := instIpmLogicVaneSepProp)
    have hsum : (shmBs.take slotStride).length + (shmBs.drop slotStride).length ≤ 2 ^ 64 := by
      rw [List.length_take, List.length_drop]; omega
    have hSplit : IpmLogic.Entails (Prop_ := VaneSepProp)
        (IpmLogic.ptsTo base .full shmBs)
        (IpmLogic.sepConj (IpmLogic.ptsTo base .full (shmBs.take slotStride))
          (IpmLogic.ptsTo (base + BitVec.ofNat 64 slotStride) .full (shmBs.drop slotStride))) := by
      have h := IpmLogic.ptsTo_append (self := instIpmLogicVaneSepProp) (addr := base) (dq := .full) hsum
      rw [List.take_append_drop, hS0Len] at h
      exact IpmLogic.entails_of_eq h
    ipm have [hS0, hRest] consuming hShm by hSplit
    ipm have [hS1, _] consuming hRest by ptsTo_slice0 (L := instIpmLogicVaneSepProp) slotStride
    ipm frame
  have hAdd : base + BitVec.ofNat 64 (slotIdx * slotStride + outOff) =
      base + BitVec.ofNat 64 (slotIdx * slotStride) + BitVec.ofNat 64 outOff := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hAdd]
  have h01 : slotIdx = 0 ∨ slotIdx = 1 := by omega
  rcases h01 with rfl | rfl
  · simp only [activeSlotBs, otherSlotBs, Nat.zero_mul, Nat.sub_zero, Nat.one_mul, ↓reduceIte]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    refine IpmLogic.entails_trans hTwo ?_
    ipm enter as [hS0, hS1]
    ipm have [hWin, _] consuming hS0 by ptsTo_slice (L := instIpmLogicVaneSepProp) outOff outLen
    ipm frame
  · simp only [activeSlotBs, otherSlotBs, Nat.one_mul, Nat.sub_self, Nat.zero_mul,
      show ¬ (1 = 0) by decide, ↓reduceIte]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    refine IpmLogic.entails_trans hTwo ?_
    ipm enter as [hS0, hS1]
    ipm have [hWin, _] consuming hS1 by ptsTo_slice (L := instIpmLogicVaneSepProp) outOff outLen
    ipm frame

-- ============================================================================
-- 4. Pure-Vane Public Separation-Logic Combinators (Zero `ProofLib` Types)
-- ============================================================================

private theorem readBytes_len_local (m : Arm64.Memory) (a : BitVec 64) (n : Nat) :
    (m.readBytes a n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ (ih (a + 1#64))

public theorem vaneSep_canRead_split_add {m : Arm64.Memory} {a : BitVec 64} {n1 n2 : Nat}
    (h : m.canRead a (n1 + n2) = true) :
    m.canRead a n1 = true ∧ m.canRead (a + BitVec.ofNat 64 n1) n2 = true :=
  ⟨canRead_of_pointwise fun i hi => canRead_at_1 h (by omega),
   canRead_of_pointwise fun i hi => by
     have h1 := canRead_at_1 h (i := n1 + i) (by omega)
     rwa [BitVec.add_assoc, ← BitVec.ofNat_add]⟩

/-- Pure-Vane public entry to `VaneSpec.copy8_raw_loop` + `holds_rawCopy_with_obsOutside` + `ipm`.
    Keeps all `ProofLib` imports strictly private so downstream `import all` consumers never see
    `ProofLib` simp sets. -/
public theorem vaneSep_copy8_raw_loop {target : TaskStream.Target}
    (LoopPre : Nat → BitVec 64 → BitVec 64 → VaneState → Prop)
    (LoopPost : VaneState → VaneState → Prop)
    (StepPost : Nat → BitVec 64 → BitVec 64 → VaneState → VaneState → Prop)
    (hBase : ∀ done s tr dst src, LoopPre 0 dst src s →
      (∀ s', LoopPost s s' → s'.cpu.mem = s.cpu.mem → s'.dev = s.dev →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr)
    (hStep : ∀ done s tr k dst src, 8 * (k + 1) < 2 ^ 64 → LoopPre (k + 1) dst src s →
      s.cpu.mem.canRead src 8 = true → s.cpu.mem.canWrite dst 8 = true →
      (∀ s1, StepPost k dst src s s1 →
        s1.cpu.mem = s.cpu.mem.write64 dst (s.cpu.mem.read64 src) → s1.dev = s.dev →
        VaneServerStepReachesTrace target done s1 tr) →
      VaneServerStepReachesTrace target done s tr)
    (hStepPre : ∀ k dst src s s1,
      LoopPre (k + 1) dst src s → StepPost k dst src s s1 → LoopPre k (dst + 8#64) (src + 8#64) s1)
    (hPostTrans : ∀ k dst src s s1 s2,
      LoopPre (k + 1) dst src s → StepPost k dst src s s1 → LoopPost s1 s2 → LoopPost s s2)
    {done : VaneState → List VaneEffect → Prop} {s : VaneState} {tr : List VaneEffect}
    {q : Nat} {dst src : BitVec 64}
    (hqlt : 8 * q < 2 ^ 64)
    (hpre : LoopPre q dst src s)
    (hwrite : s.cpu.mem.canWrite dst (8 * q) = true)
    (hread : s.cpu.mem.canRead src (8 * q) = true)
    (hdisj : ∀ i < 8 * q, ∀ j < 8 * q, dst + BitVec.ofNat 64 i ≠ src + BitVec.ofNat 64 j)
    (hcont : ∀ s', LoopPost s s' → s'.dev = s.dev →
      (∀ k < 8 * q, s'.cpu.mem.read8 (dst + BitVec.ofNat 64 k) = s.cpu.mem.read8 (src + BitVec.ofNat 64 k)) →
      (∀ a, (∀ k < 8 * q, a ≠ dst + BitVec.ofNat 64 k) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  let srcBs := s.cpu.mem.readBytes src (8 * q)
  have hsrcLen : srcBs.length = 8 * q := readBytes_len_local s.cpu.mem src (8 * q)
  have hinit : (IpmLogic.sepConj
      (IpmLogic.sepConj (rawUninit dst (8 * q)) (rawPtsTo src .discarded srcBs))
      (IpmLogic.sepConj (obsOutside dst (8 * q) s.cpu.mem) (devOwn s.dev))).holds s :=
    holds_entails (holds_rawCopy_with_obsOutside (by omega) hwrite hread hdisj) (by
      ipm enter as [hDst, [hSrc, [hOut, hDev]]]
      ipm frame)
  refine VaneSpec.copy8_raw_loop LoopPre LoopPost StepPost hBase hStep hStepPre hPostTrans q dst src srcBs done s tr
    (IpmLogic.sepConj (obsOutside dst (8 * q) s.cpu.mem) (devOwn s.dev))
    ⟨hqlt, hsrcLen, hpre⟩ hinit fun s' hpost' hholds' => ?_
  have hcopied : ∀ k < 8 * q, s'.cpu.mem.read8 (dst + BitVec.ofNat 64 k) = s.cpu.mem.read8 (src + BitVec.ofNat 64 k) :=
    fun k hk => by
      have h1 := holds_rawObs_read8_at (addr := dst) (bs := srcBs) (R := IpmLogic.emp)
        (holds_entails hholds' (by ipm enter as [[hDst, _], _]; ipm frame)) k (by rw [hsrcLen]; exact hk)
      rw [h1, readBytes_getElem_eq_read8]
  have hout : ∀ a, (∀ k < 8 * q, a ≠ dst + BitVec.ofNat 64 k) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a :=
    holds_obsOutside (dst := dst) (n := 8 * q) (m0 := s.cpu.mem) (R := IpmLogic.emp)
      (holds_entails hholds' (by ipm enter as [_, [hOut, _]]; ipm frame))
  have hdevEq : s'.dev = s.dev :=
    holds_devOwn (R := IpmLogic.emp) (holds_entails hholds' (by ipm enter as [_, [_, hDev]]; ipm frame))
  exact hcont s' hpost' hdevEq hcopied hout

/-- Pure-Vane public entry to `VaneSpec.memzero8_raw_loop` + `holds_rawUninit_with_obsOutside` + `ipm`.
    Keeps all `ProofLib` imports strictly private so downstream consumers never see `ProofLib` types. -/
public theorem vaneSep_memzero8_raw_loop {target : TaskStream.Target}
    (LoopPre : Nat → BitVec 64 → VaneState → Prop)
    (LoopPost : VaneState → VaneState → Prop)
    (StepPost : Nat → BitVec 64 → VaneState → VaneState → Prop)
    (hBase : ∀ done s tr dst, LoopPre 0 dst s →
      (∀ s', LoopPost s s' → s'.cpu.mem = s.cpu.mem → s'.dev = s.dev →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr)
    (hStep : ∀ done s tr k dst, 8 * (k + 1) < 2 ^ 64 → LoopPre (k + 1) dst s →
      s.cpu.mem.canWrite dst 8 = true →
      (∀ s1, StepPost k dst s s1 →
        s1.cpu.mem = s.cpu.mem.write64 dst 0#64 → s1.dev = s.dev →
        VaneServerStepReachesTrace target done s1 tr) →
      VaneServerStepReachesTrace target done s tr)
    (hStepPre : ∀ k dst s s1,
      LoopPre (k + 1) dst s → StepPost k dst s s1 → LoopPre k (dst + 8#64) s1)
    (hPostTrans : ∀ k dst s s1 s2,
      LoopPre (k + 1) dst s → StepPost k dst s s1 → LoopPost s1 s2 → LoopPost s s2)
    {done : VaneState → List VaneEffect → Prop} {s : VaneState} {tr : List VaneEffect}
    {q : Nat} {dst : BitVec 64}
    (hqlt : 8 * q < 2 ^ 64)
    (hpre : LoopPre q dst s)
    (hwrite : s.cpu.mem.canWrite dst (8 * q) = true)
    (hcont : ∀ s', LoopPost s s' → s'.dev = s.dev →
      (∀ k < 8 * q, s'.cpu.mem.read8 (dst + BitVec.ofNat 64 k) = 0#8) →
      (∀ a, (∀ k < 8 * q, a ≠ dst + BitVec.ofNat 64 k) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  refine VaneSpec.memzero8_raw_loop LoopPre LoopPost StepPost hBase hStep hStepPre hPostTrans q dst done s tr
    (IpmLogic.sepConj (obsOutside dst (8 * q) s.cpu.mem) (devOwn s.dev))
    ⟨hqlt, hpre⟩ (holds_rawUninit_with_obsOutside (by omega) hwrite) fun s' hpost' hholds' => ?_
  have hzero : ∀ k < 8 * q, s'.cpu.mem.read8 (dst + BitVec.ofNat 64 k) = 0#8 := fun k hk => by
    have h1 := holds_rawObs_read8_at hholds' k (by simp [hk])
    simpa using h1
  have hout : ∀ a, (∀ k < 8 * q, a ≠ dst + BitVec.ofNat 64 k) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a :=
    holds_obsOutside (dst := dst) (n := 8 * q) (m0 := s.cpu.mem) (R := IpmLogic.emp)
      (holds_entails hholds' (by ipm enter as [_, [hOut, _]]; ipm frame))
  have hdevEq : s'.dev = s.dev :=
    holds_devOwn (R := IpmLogic.emp) (holds_entails hholds' (by ipm enter as [_, [_, hDev]]; ipm frame))
  exact hcont s' hpost' hdevEq hzero hout

/-- Pure-Vane public entry for copying an `8 * q`-byte slice from disjoint region `(base2, n2)`
    at `srcOff` into region `(base1, n1)` at `dstOff`, backed by `holds_two_ptsTo_dev`,
    `ptsTo_slice`, `ptsTo_slice_ro`, `VaneSpec.copy8_ptsTo_loop`, and `ipm`. -/
public theorem vaneSep_copy8_twoBuf_slice {target : TaskStream.Target}
    (LoopPre : Nat → BitVec 64 → BitVec 64 → VaneState → Prop)
    (LoopPost : VaneState → VaneState → Prop)
    (StepPost : Nat → BitVec 64 → BitVec 64 → VaneState → VaneState → Prop)
    (hBase : ∀ done s tr dst src, LoopPre 0 dst src s →
      (∀ s', LoopPost s s' → s'.cpu.mem = s.cpu.mem → s'.dev = s.dev →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr)
    (hStep : ∀ done s tr k dst src, 8 * (k + 1) < 2 ^ 64 → LoopPre (k + 1) dst src s →
      s.cpu.mem.canRead src 8 = true → s.cpu.mem.canWrite dst 8 = true →
      (∀ s1, StepPost k dst src s s1 →
        s1.cpu.mem = s.cpu.mem.write64 dst (s.cpu.mem.read64 src) → s1.dev = s.dev →
        VaneServerStepReachesTrace target done s1 tr) →
      VaneServerStepReachesTrace target done s tr)
    (hStepPre : ∀ k dst src s s1,
      LoopPre (k + 1) dst src s → StepPost k dst src s s1 → LoopPre k (dst + 8#64) (src + 8#64) s1)
    (hPostTrans : ∀ k dst src s s1 s2,
      LoopPre (k + 1) dst src s → StepPost k dst src s s1 → LoopPost s1 s2 → LoopPost s s2)
    {done : VaneState → List VaneEffect → Prop} {s : VaneState} {tr : List VaneEffect}
    {base1 base2 : BitVec 64} {n1 n2 dstOff srcOff q : Nat}
    (hva1 : base1.toNat + n1 ≤ USER_VA_LIMIT) (hva2 : base2.toNat + n2 ≤ USER_VA_LIMIT)
    (hr1 : s.cpu.mem.canRead base1 n1 = true) (hw1 : s.cpu.mem.canWrite base1 n1 = true)
    (hr2 : s.cpu.mem.canRead base2 n2 = true) (hw2 : s.cpu.mem.canWrite base2 n2 = true)
    (hdisj : base1.toNat + n1 ≤ base2.toNat ∨ base2.toNat + n2 ≤ base1.toNat)
    (hdstFit : dstOff + 8 * q ≤ n1) (hsrcFit : srcOff + 8 * q ≤ n2)
    (hpre : LoopPre q (base1 + BitVec.ofNat 64 dstOff) (base2 + BitVec.ofNat 64 srcOff) s)
    (hcont : ∀ s', LoopPost s s' → s'.dev = s.dev →
      s'.cpu.mem.readBytes (base1 + BitVec.ofNat 64 dstOff) (8 * q) =
        s.cpu.mem.readBytes (base2 + BitVec.ofNat 64 srcOff) (8 * q) →
      (∀ off < n1, (off < dstOff ∨ dstOff + 8 * q ≤ off) →
        s'.cpu.mem.read8 (base1 + BitVec.ofNat 64 off) = s.cpu.mem.read8 (base1 + BitVec.ofNat 64 off)) →
      (∀ off < n2, s'.cpu.mem.read8 (base2 + BitVec.ofNat 64 off) = s.cpu.mem.read8 (base2 + BitVec.ofNat 64 off)) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  let bs1 := s.cpu.mem.readBytes base1 n1
  let bs2 := s.cpu.mem.readBytes base2 n2
  have hlen1 : bs1.length = n1 := readBytes_len_local s.cpu.mem base1 n1
  have hlen2 : bs2.length = n2 := readBytes_len_local s.cpu.mem base2 n2
  have hLayout := holds_two_ptsTo_dev (s := s) (a1 := base1) (a2 := base2) (n1 := n1) (n2 := n2)
    hva1 hva2 hr1 hw1 hr2 hw2 hdisj
  let dstWin := (bs1.drop dstOff).take (8 * q)
  let srcWin := (bs2.drop srcOff).take (8 * q)
  have hDstLen : dstWin.length = 8 * q := by dsimp only [dstWin]; rw [List.length_take, List.length_drop, hlen1]; omega
  have hSrcLen : srcWin.length = 8 * q := by dsimp only [srcWin]; rw [List.length_take, List.length_drop, hlen2]; omega
  let wand1 : VaneSepProp := IpmLogic.sepForallT fun bs' : List (BitVec 8) =>
    IpmLogic.sepImp (IpmLogic.pure (bs'.length = 8 * q))
      (IpmLogic.sepImp (IpmLogic.ptsTo (base1 + BitVec.ofNat 64 dstOff) .full bs')
        (IpmLogic.ptsTo base1 .full (bs1.take dstOff ++ bs' ++ bs1.drop (dstOff + 8 * q))))
  let wand2 : VaneSepProp :=
    IpmLogic.sepImp (IpmLogic.ptsTo (base2 + BitVec.ofNat 64 srcOff) .full srcWin)
      (IpmLogic.ptsTo base2 .full bs2)
  have hFocus : (IpmLogic.sepConj
      (IpmLogic.sepConj (IpmLogic.ptsTo (base1 + BitVec.ofNat 64 dstOff) .full dstWin)
        (IpmLogic.ptsTo (base2 + BitVec.ofNat 64 srcOff) .full srcWin))
      (IpmLogic.sepConj wand1 (IpmLogic.sepConj wand2 (devOwn s.dev)))).holds s :=
    holds_entails hLayout (by
      ipm enter as [h1, [h2, hDev]]
      ipm have [hDst, hW1] consuming h1 by ptsTo_slice (L := instIpmLogicVaneSepProp) (bs := bs1) dstOff (8 * q) (by omega)
      ipm have [hSrc, hW2] consuming h2 by ptsTo_slice_ro (L := instIpmLogicVaneSepProp) (bs := bs2) srcOff (8 * q) (by omega)
      ipm frame)
  have hSrcEq : srcWin = s.cpu.mem.readBytes (base2 + BitVec.ofNat 64 srcOff) (8 * q) := by
    have h := (holds_ptsTo_readBytes (addr := base2 + BitVec.ofNat 64 srcOff) (dq := .full) (bs := srcWin) (R := IpmLogic.emp)
      (holds_entails hFocus (by ipm enter as [[_, hSrc], _]; ipm frame))).1
    rw [hSrcLen] at h; exact h.symm
  refine VaneSpec.copy8_ptsTo_loop .full LoopPre LoopPost StepPost hBase hStep hStepPre hPostTrans q
    (base1 + BitVec.ofNat 64 dstOff) (base2 + BitVec.ofNat 64 srcOff) dstWin srcWin done s tr
    (IpmLogic.sepConj wand1 (IpmLogic.sepConj wand2 (devOwn s.dev)))
    ⟨by omega, hDstLen, hSrcLen, hpre⟩ hFocus fun s' hpost' hholds' => ?_
  have hDstRead : s'.cpu.mem.readBytes (base1 + BitVec.ofNat 64 dstOff) (8 * q) =
      s.cpu.mem.readBytes (base2 + BitVec.ofNat 64 srcOff) (8 * q) := by
    have h := (holds_ptsTo_readBytes (addr := base1 + BitVec.ofNat 64 dstOff) (dq := .full) (bs := srcWin) (R := IpmLogic.emp)
      (holds_entails hholds' (by ipm enter as [[hDst, _], _]; ipm frame))).1
    rw [hSrcLen] at h; rw [h, hSrcEq]
  have hClosed : (IpmLogic.sepConj
      (IpmLogic.ptsTo base1 .full (bs1.take dstOff ++ srcWin ++ bs1.drop (dstOff + 8 * q)))
      (IpmLogic.sepConj (IpmLogic.ptsTo base2 .full bs2) (devOwn s.dev))).holds s' := by
    dsimp only [wand1, wand2] at hholds'
    exact holds_entails hholds' (by
      ipm enter as [[hDst, hSrc], [hW1, [hW2, hDev]]]
      ipm have hFull1 from hyp hW1 with [val srcWin, proof hSrcLen, hyp hDst]
      ipm have hFull2 from hyp hW2 with [hyp hSrc]
      ipm frame)
  have h1Out : ∀ off < n1, (off < dstOff ∨ dstOff + 8 * q ≤ off) →
      s'.cpu.mem.read8 (base1 + BitVec.ofNat 64 off) = s.cpu.mem.read8 (base1 + BitVec.ofNat 64 off) := fun off hoff hout => by
    rw [holds_ptsTo_splice_read8_outside (by omega) hSrcLen hClosed off (by omega) hout, readBytes_getElem_eq_read8]
  have h2Same : ∀ off < n2, s'.cpu.mem.read8 (base2 + BitVec.ofNat 64 off) = s.cpu.mem.read8 (base2 + BitVec.ofNat 64 off) := fun off hoff => by
    rw [holds_ptsTo_read8_at (addr := base2) (dq := .full) (bs := bs2) (R := IpmLogic.emp)
      (holds_entails hClosed (by ipm enter as [_, [h2, _]]; ipm frame)) off (by omega), readBytes_getElem_eq_read8]
  have hDevEq : s'.dev = s.dev :=
    holds_devOwn (R := IpmLogic.emp) (holds_entails hClosed (by ipm enter as [_, [_, hDev]]; ipm frame))
  exact hcont s' hpost' hDevEq hDstRead h1Out h2Same

/-- Pure-Vane public entry for copying an `8 * q`-byte output buffer from `(bssBase, bssLen)` at
    `srcOff` into active ping-pong slot `slotIdx < 2`'s output window at `outOff` inside
    `(shmBase, shmLen)`, automatically framing all of `(bssBase, bssLen)`, the other ping-pong slot
    `1 - slotIdx`, and `devOwn s.dev` via `ptsTo_pingpong_focus` + `VaneSpec.copy8_ptsTo_loop` + `ipm`. -/
public theorem vaneSep_copy8_pingpong_out {target : TaskStream.Target}
    (LoopPre : Nat → BitVec 64 → BitVec 64 → VaneState → Prop)
    (LoopPost : VaneState → VaneState → Prop)
    (StepPost : Nat → BitVec 64 → BitVec 64 → VaneState → VaneState → Prop)
    (hBase : ∀ done s tr dst src, LoopPre 0 dst src s →
      (∀ s', LoopPost s s' → s'.cpu.mem = s.cpu.mem → s'.dev = s.dev →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr)
    (hStep : ∀ done s tr k dst src, 8 * (k + 1) < 2 ^ 64 → LoopPre (k + 1) dst src s →
      s.cpu.mem.canRead src 8 = true → s.cpu.mem.canWrite dst 8 = true →
      (∀ s1, StepPost k dst src s s1 →
        s1.cpu.mem = s.cpu.mem.write64 dst (s.cpu.mem.read64 src) → s1.dev = s.dev →
        VaneServerStepReachesTrace target done s1 tr) →
      VaneServerStepReachesTrace target done s tr)
    (hStepPre : ∀ k dst src s s1,
      LoopPre (k + 1) dst src s → StepPost k dst src s s1 → LoopPre k (dst + 8#64) (src + 8#64) s1)
    (hPostTrans : ∀ k dst src s s1 s2,
      LoopPre (k + 1) dst src s → StepPost k dst src s s1 → LoopPost s1 s2 → LoopPost s s2)
    {done : VaneState → List VaneEffect → Prop} {s : VaneState} {tr : List VaneEffect}
    {bssBase shmBase : BitVec 64} {bssLen shmLen slotStride srcOff outOff slotIdx q : Nat}
    (hvaBss : bssBase.toNat + bssLen ≤ USER_VA_LIMIT) (hvaShm : shmBase.toNat + shmLen ≤ USER_VA_LIMIT)
    (hrBss : s.cpu.mem.canRead bssBase bssLen = true) (hwBss : s.cpu.mem.canWrite bssBase bssLen = true)
    (hrShm : s.cpu.mem.canRead shmBase shmLen = true) (hwShm : s.cpu.mem.canWrite shmBase shmLen = true)
    (hdisj : bssBase.toNat + bssLen ≤ shmBase.toNat ∨ shmBase.toNat + shmLen ≤ bssBase.toNat)
    (hslot : slotIdx < 2) (htwo : 2 * slotStride ≤ shmLen)
    (hsrcFit : srcOff + 8 * q ≤ bssLen) (houtFit : outOff + 8 * q ≤ slotStride)
    (hpre : LoopPre q (shmBase + BitVec.ofNat 64 (slotIdx * slotStride + outOff)) (bssBase + BitVec.ofNat 64 srcOff) s)
    (hcont : ∀ s', LoopPost s s' → s'.dev = s.dev →
      (∀ off < bssLen, s'.cpu.mem.read8 (bssBase + BitVec.ofNat 64 off) = s.cpu.mem.read8 (bssBase + BitVec.ofNat 64 off)) →
      s'.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 (slotIdx * slotStride + outOff)) (8 * q) =
        s.cpu.mem.readBytes (bssBase + BitVec.ofNat 64 srcOff) (8 * q) →
      s'.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 ((1 - slotIdx) * slotStride)) slotStride =
        s.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 ((1 - slotIdx) * slotStride)) slotStride →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  let bssBs := s.cpu.mem.readBytes bssBase bssLen
  let shmBs := s.cpu.mem.readBytes shmBase shmLen
  have hlenBss : bssBs.length = bssLen := readBytes_len_local s.cpu.mem bssBase bssLen
  have hlenShm : shmBs.length = shmLen := readBytes_len_local s.cpu.mem shmBase shmLen
  have hLayout := holds_two_ptsTo_dev (s := s) (a1 := bssBase) (a2 := shmBase) (n1 := bssLen) (n2 := shmLen)
    hvaBss hvaShm hrBss hwBss hrShm hwShm hdisj
  let outSrcWin := (bssBs.drop srcOff).take (8 * q)
  let activeSlotBs := if slotIdx = 0 then shmBs.take slotStride else (shmBs.drop slotStride).take slotStride
  let otherSlotBs := if slotIdx = 0 then (shmBs.drop slotStride).take slotStride else shmBs.take slotStride
  let activeOutWin := (activeSlotBs.drop outOff).take (8 * q)
  have hOutSrcLen : outSrcWin.length = 8 * q := by dsimp only [outSrcWin]; rw [List.length_take, List.length_drop, hlenBss]; omega
  have hActiveSlotLen : activeSlotBs.length = slotStride := by
    dsimp only [activeSlotBs]; split
    · rw [List.length_take]; omega
    · rw [List.length_take, List.length_drop]; omega
  have hOtherSlotLen : otherSlotBs.length = slotStride := by
    dsimp only [otherSlotBs]; split
    · rw [List.length_take, List.length_drop]; omega
    · rw [List.length_take]; omega
  have hActiveOutLen : activeOutWin.length = 8 * q := by
    dsimp only [activeOutWin]; rw [List.length_take, List.length_drop, hActiveSlotLen]; omega
  let bssWand : VaneSepProp :=
    IpmLogic.sepImp (IpmLogic.ptsTo (bssBase + BitVec.ofNat 64 srcOff) .full outSrcWin)
      (IpmLogic.ptsTo bssBase .full bssBs)
  have hFocus : (IpmLogic.sepConj
      (IpmLogic.sepConj (IpmLogic.ptsTo (shmBase + BitVec.ofNat 64 (slotIdx * slotStride + outOff)) .full activeOutWin)
        (IpmLogic.ptsTo (bssBase + BitVec.ofNat 64 srcOff) .full outSrcWin))
      (IpmLogic.sepConj bssWand
        (IpmLogic.sepConj (IpmLogic.ptsTo (shmBase + BitVec.ofNat 64 ((1 - slotIdx) * slotStride)) .full otherSlotBs)
          (devOwn s.dev)))).holds s :=
    holds_entails hLayout (by
      ipm enter as [hBss, [hShm, hDev]]
      ipm have [hOutSrc, hBssBack] consuming hBss by
        ptsTo_slice_ro (L := instIpmLogicVaneSepProp) (bs := bssBs) srcOff (8 * q) (by omega)
      ipm have [hActiveOut, hOtherSlot] consuming hShm by
        ptsTo_pingpong_focus (shmBs := shmBs) (slotStride := slotStride) (outOff := outOff) (outLen := 8 * q)
          hslot (by omega) (by omega)
      ipm frame)
  have hOutSrcEq : outSrcWin = s.cpu.mem.readBytes (bssBase + BitVec.ofNat 64 srcOff) (8 * q) := by
    have h := (holds_ptsTo_readBytes (addr := bssBase + BitVec.ofNat 64 srcOff) (dq := .full) (bs := outSrcWin) (R := IpmLogic.emp)
      (holds_entails hFocus (by ipm enter as [[_, hOutSrc], _]; ipm frame))).1
    rw [hOutSrcLen] at h; exact h.symm
  have hOtherSlotEq : otherSlotBs =
      s.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 ((1 - slotIdx) * slotStride)) slotStride := by
    have h := (holds_ptsTo_readBytes (addr := shmBase + BitVec.ofNat 64 ((1 - slotIdx) * slotStride)) (dq := .full)
      (bs := otherSlotBs) (R := IpmLogic.emp)
      (holds_entails hFocus (by ipm enter as [_, [_, [hOther, _]]]; ipm frame))).1
    rw [hOtherSlotLen] at h; exact h.symm
  refine VaneSpec.copy8_ptsTo_loop .full LoopPre LoopPost StepPost hBase hStep hStepPre hPostTrans q
    (shmBase + BitVec.ofNat 64 (slotIdx * slotStride + outOff)) (bssBase + BitVec.ofNat 64 srcOff)
    activeOutWin outSrcWin done s tr
    (IpmLogic.sepConj bssWand
      (IpmLogic.sepConj (IpmLogic.ptsTo (shmBase + BitVec.ofNat 64 ((1 - slotIdx) * slotStride)) .full otherSlotBs)
        (devOwn s.dev)))
    ⟨by omega, hActiveOutLen, hOutSrcLen, hpre⟩ hFocus fun s' hpost' hholds' => ?_
  have hClosed : (IpmLogic.sepConj
      (IpmLogic.ptsTo (shmBase + BitVec.ofNat 64 (slotIdx * slotStride + outOff)) .full outSrcWin)
      (IpmLogic.sepConj (IpmLogic.ptsTo bssBase .full bssBs)
        (IpmLogic.sepConj (IpmLogic.ptsTo (shmBase + BitVec.ofNat 64 ((1 - slotIdx) * slotStride)) .full otherSlotBs)
          (devOwn s.dev)))).holds s' := by
    dsimp only [bssWand] at hholds'
    exact holds_entails hholds' (by
      ipm enter as [[hActiveOut, hOutSrc], [hBssBack, [hOther, hDev]]]
      ipm have hBssFull from hyp hBssBack with [hyp hOutSrc]
      ipm frame)
  have hBssSame : ∀ off < bssLen, s'.cpu.mem.read8 (bssBase + BitVec.ofNat 64 off) = s.cpu.mem.read8 (bssBase + BitVec.ofNat 64 off) := fun off hoff => by
    rw [holds_ptsTo_read8_at (addr := bssBase) (dq := .full) (bs := bssBs) (R := IpmLogic.emp)
      (holds_entails hClosed (by ipm enter as [_, [hBss, _]]; ipm frame)) off (by omega), readBytes_getElem_eq_read8]
  have hOutSlice : s'.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 (slotIdx * slotStride + outOff)) (8 * q) =
      s.cpu.mem.readBytes (bssBase + BitVec.ofNat 64 srcOff) (8 * q) := by
    have h := (holds_ptsTo_readBytes (addr := shmBase + BitVec.ofNat 64 (slotIdx * slotStride + outOff))
      (dq := .full) (bs := outSrcWin) (R := IpmLogic.emp)
      (holds_entails hClosed (by ipm enter as [hOut, _]; ipm frame))).1
    rw [hOutSrcLen] at h; rw [h, hOutSrcEq]
  have hOtherSame : s'.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 ((1 - slotIdx) * slotStride)) slotStride =
      s.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 ((1 - slotIdx) * slotStride)) slotStride := by
    have h := (holds_ptsTo_readBytes (addr := shmBase + BitVec.ofNat 64 ((1 - slotIdx) * slotStride))
      (dq := .full) (bs := otherSlotBs) (R := IpmLogic.emp)
      (holds_entails hClosed (by ipm enter as [_, [_, [hOther, _]]]; ipm frame))).1
    rw [hOtherSlotLen, hOtherSlotEq] at h; exact h
  have hDevEq : s'.dev = s.dev :=
    holds_devOwn (R := IpmLogic.emp) (holds_entails hClosed (by ipm enter as [_, [_, [_, hDev]]]; ipm frame))
  exact hcont s' hpost' hDevEq hBssSame hOutSlice hOtherSame

-- ============================================================================
-- 5. Pure-Vane Contiguous Struct-Packing Combinator (`vaneSep_packFields`)
-- ============================================================================

/-- One contiguous little-endian field write inside a packed struct or packet buffer. -/
public inductive VaneFieldWrite where
  | u16 (v : BitVec 16) | u32 (v : BitVec 32) | u64 (v : BitVec 64) | bytes (bs : List (BitVec 8))

@[expose] public def VaneFieldWrite.bytesOf : VaneFieldWrite → List (BitVec 8)
  | .u16 v => AsmCore.leBytes16 v | .u32 v => AsmCore.leBytes32 v
  | .u64 v => AsmCore.leBytes64 v | .bytes bs => bs

@[expose] public def VaneFieldWrite.byteLen : VaneFieldWrite → Nat
  | .u16 _ => 2 | .u32 _ => 4 | .u64 _ => 8 | .bytes bs => bs.length

@[expose] public def VaneFieldWrite.apply (m : Arm64.Memory) (addr : BitVec 64) : VaneFieldWrite → Arm64.Memory
  | .u16 v => m.write16 addr v | .u32 v => m.write32 addr v
  | .u64 v => m.write64 addr v | .bytes bs => m.writeBytes addr bs

@[expose] public def applyFieldWritesAt (m : Arm64.Memory) (base : BitVec 64) (off : Nat) :
    List VaneFieldWrite → Arm64.Memory
  | [] => m
  | f :: fs => applyFieldWritesAt (f.apply m (base + BitVec.ofNat 64 off)) base (off + f.byteLen) fs

@[expose] public def fieldWritesBytes (fs : List VaneFieldWrite) : List (BitVec 8) :=
  fs.flatMap VaneFieldWrite.bytesOf

private theorem holds_applyFieldWritesAt_rawUninit (fs : List VaneFieldWrite) :
    ∀ {s : VaneState} {base : BitVec 64} {off : Nat} {R : VaneSepProp},
      (fieldWritesBytes fs).length ≤ 2 ^ 64 →
      (IpmLogic.sepConj (rawUninit (base + BitVec.ofNat 64 off) (fieldWritesBytes fs).length) R).holds s →
      (IpmLogic.sepConj (rawObs (base + BitVec.ofNat 64 off) (fieldWritesBytes fs)) R).holds
        { s with cpu := s.cpu.setMem (applyFieldWritesAt s.cpu.mem base off fs) } := by
  induction fs with
  | nil =>
    intro s base off R _ h
    simp only [fieldWritesBytes, List.flatMap_nil, List.length_nil, applyFieldWritesAt] at h ⊢
    exact holds_entails (holds_same_mem_dev h rfl rfl) (by rw [rawUninit_zero, rawObs_nil]; exact IpmLogic.entails_refl _)
  | cons f rest ih =>
    intro s base off R hlen h
    have hbl : f.bytesOf.length = f.byteLen := by cases f <;> rfl
    have happ : f.apply s.cpu.mem (base + BitVec.ofNat 64 off) = s.cpu.mem.writeBytes (base + BitVec.ofNat 64 off) f.bytesOf := by
      cases f with
      | u16 v => exact write16_eq_writeBytes_leBytes16 _ _ v
      | u32 v => exact write32_eq_writeBytes_leBytes32 _ _ v
      | u64 v => exact write64_eq_writeBytes_leBytes64 _ _ v
      | bytes _ => rfl
    have hcons : fieldWritesBytes (f :: rest) = f.bytesOf ++ fieldWritesBytes rest := by simp [fieldWritesBytes]
    rw [hcons] at hlen h ⊢; rw [List.length_append, hbl] at hlen h
    have hsplit : (IpmLogic.sepConj (rawUninit (base + BitVec.ofNat 64 off) f.byteLen)
        (IpmLogic.sepConj (rawUninit (base + BitVec.ofNat 64 (off + f.byteLen)) (fieldWritesBytes rest).length) R)).holds s :=
      holds_entails h (by rw [rawUninit_add hlen, BitVec.add_assoc, ← BitVec.ofNat_add]; ipm enter as [[h1, h2], hR]; ipm frame)
    have hwr := holds_writeBytes_rawUninit_frame (newBytes := f.bytesOf) hsplit hbl
    rw [← happ] at hwr
    have hnext : (IpmLogic.sepConj (rawUninit (base + BitVec.ofNat 64 (off + f.byteLen)) (fieldWritesBytes rest).length)
        (IpmLogic.sepConj (rawObs (base + BitVec.ofNat 64 off) f.bytesOf) R)).holds
          { s with cpu := s.cpu.setMem (f.apply s.cpu.mem (base + BitVec.ofNat 64 off)) } :=
      holds_entails hwr (by ipm enter as [hObs, [hRest, hR]]; ipm frame)
    have hfin := ih (base := base) (off := off + f.byteLen) (by omega) hnext
    refine holds_entails (holds_same_mem_dev hfin rfl rfl) ?_
    have hmerge := rawObs_append (addr := base + BitVec.ofNat 64 off) (bs1 := f.bytesOf) (bs2 := fieldWritesBytes rest) (by rw [hbl]; exact hlen)
    rw [hbl, BitVec.add_assoc, ← BitVec.ofNat_add] at hmerge; rw [hmerge]
    ipm enter as [hRest, [hObs, hR]]; ipm frame

/-- Pure-Vane separation-logic struct/packet packer backed by `VaneSep`'s
    `holds_writeBytes_rawUninit_frame` + `obsOutside` + `ipm`. -/
public theorem vaneSep_packFields (m : Arm64.Memory) (base : BitVec 64) (fs : List VaneFieldWrite)
    (hlen : (fieldWritesBytes fs).length ≤ 2 ^ 64)
    (hcw : m.canWrite base (fieldWritesBytes fs).length = true) :
    let m' := applyFieldWritesAt m base 0 fs
    m'.readBytes base (fieldWritesBytes fs).length = fieldWritesBytes fs ∧
    ∀ a : BitVec 64, (∀ j < (fieldWritesBytes fs).length, a ≠ base + BitVec.ofNat 64 j) →
      m'.read8 a = m.read8 a := by
  let s0 : VaneState := { cpu := (default : Arm64.State).setMem m, dev := Vane.Spec.Drivers.AneH17.VaneDeviceState.empty }
  have h0 : base + BitVec.ofNat 64 0 = base := BitVec.add_zero base
  have hinit := holds_rawUninit_with_obsOutside (s := s0) (dst := base) (n := (fieldWritesBytes fs).length) hlen hcw
  rw [← h0] at hinit
  have hfin := holds_applyFieldWritesAt_rawUninit fs (s := s0) (base := base) (off := 0) hlen hinit
  rw [h0] at hfin
  refine ⟨readBytes_eq_of_pointwise fun i hi => holds_rawObs_read8_at hfin i hi, fun a ha => ?_⟩
  exact holds_obsOutside (dst := base) (n := (fieldWritesBytes fs).length) (m0 := s0.cpu.mem) (R := IpmLogic.emp)
    (holds_entails hfin (by ipm enter as [_, [hOut, _]]; ipm frame)) a ha

end Vane.Proofs.Elf.Core.VaneSep
