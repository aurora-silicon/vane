module

public import Test.SpecMutation.Onnx

@[expose] public section

/-!
# Multi-Task `ConcTrace` Non-Vacuity Witnesses (`Test.SpecMutation.ConcNonVacuity`)

Kernel-checked multi-task wait-bit `ConcTrace` non-vacuity upgrades closing Audit 1 F5
(0 `sorry`, `[propext, Classical.choice, Quot.sound]` only, 0 `Vane.Proofs.*` imports,
0 pinned files touched):

- `nonvac_concTrace_ne_to_pe_waitNe5`: 2-task NE → PE (`src1WaitNe5 = true`) schedule
  proving the wait-bit genuinely gates Task 1 until `r 0` drains and then completes `allDone 2`.
- `nonvac_concTrace_two_task_waitNe5`: 100% unconditional 2-task `src1WaitNe5 = true` witness.
-/

namespace SpecMutationConcNonVacuityTests

open Vane.Verify Vane.Spec.ConcurrentMachine SpecMutationOnnxTests

def neToPeTask0 : VerifiedTaskFootprint :=
  { taskIndex := 0, kind := .neAct, engine := .ne, isMultiBatch := false,
    l2Accesses := #[{ role := .resStage, isWrite := true, lo := 0, hi := 0x400 }],
    dramAccesses := #[mkScratchDramWrite 0 64],
    sync := default, extProducerTask := none }

def neToPeTask1 : VerifiedTaskFootprint :=
  { taskIndex := 1, kind := .peOp, engine := .pe, isMultiBatch := false,
    l2Accesses := #[{ role := .src1Stage, isWrite := false, lo := 0, hi := 0x400 }],
    dramAccesses := #[mkScratchDramRead 0 64],
    sync := { hasSrc1Dma := true, src1WaitNe5 := true, src1DepKind := 1, src1DepDist := 0 },
    extProducerTask := none }

def neToPeWaitFps : Array VerifiedTaskFootprint := #[neToPeTask0, neToPeTask1]

/-- L2-resident Task 0 producer (`.resL2` with matching `liveL2Mask`) for `neToNeWaitFps`. -/
def neToNeL2Task0 : VerifiedTaskFootprint :=
  { taskIndex := 0, kind := .neAct, engine := .ne, isMultiBatch := false,
    l2Accesses := #[{ role := .resL2, isWrite := true, lo := 0, hi := 0x400 }],
    dramAccesses := #[],
    liveL2Mask := Vane.Register.l2BlockMask 0 0x400,
    sync := default, extProducerTask := none }

/-- Unconditional 2-task L2-resident NE→NE `src1WaitNe5 = true` footprint pair. -/
def neToNeL2Task1 : VerifiedTaskFootprint :=
  { taskIndex := 1, kind := .neAct, engine := .ne, isMultiBatch := false,
    l2Accesses := #[{ role := .src1L2, isWrite := false, lo := 0, hi := 0x400 }],
    dramAccesses := #[],
    sync := { hasSrc1Dma := false, src1WaitNe5 := true },
    extProducerTask := none }

def neToNeWaitFps : Array VerifiedTaskFootprint := #[neToNeL2Task0, neToNeL2Task1]

/-- Upgraded multi-task `ConcTrace` non-vacuity witness (`fps.size = 2`, Task 0 = `.ne`,
    Task 1 = `.pe` with `src1WaitNe5 = true`):
    1. Proves the wait-bit genuinely gates Task 1 (`¬ canStartOp ... stMid (.s1 1)` before `r 0`);
    2. Completes `ConcTrace neToPeWaitFps initConcState (seqTrace 2) stEnd ∧ allDone 2 stEnd`. -/
theorem nonvac_concTrace_ne_to_pe_waitNe5
    (hNoPriorPe1 : vLatestEngBefore neToPeWaitFps .pe 1 = none) :
    neToPeWaitFps.size = 2 ∧
    neToPeWaitFps[0]!.engine = .ne ∧
    neToPeWaitFps[1]!.engine = .pe ∧
    neToPeWaitFps[1]!.sync.src1WaitNe5 = true ∧
    (∃ stMid,
      ConcTrace neToPeWaitFps initConcState [.s1 0, .s2 0, .c 0] stMid ∧
      ¬ canStartOp neToPeWaitFps stMid (.s1 1)) ∧
    (∃ stEnd,
      ConcTrace neToPeWaitFps initConcState (seqTrace 2) stEnd ∧
      allDone 2 stEnd) := by
  have hS1_0 : canStartOp neToPeWaitFps initConcState (.s1 0) :=
    ⟨by decide, rfl, fun _ => ⟨fun _ j hj _ => by omega, (fun h => by cases h)⟩,
     (fun h => by cases h),
     (fun h => by simp [neToPeWaitFps, neToPeTask0] at h),
     (fun h => by simp [neToPeWaitFps, neToPeTask0] at h),
     (fun h => by simp [neToPeWaitFps, neToPeTask0] at h),
     (fun _ h => by simp [neToPeWaitFps, neToPeTask0] at h)⟩
  let st1 := setMicroOpDone initConcState (.s1 0)
  have hS2_0 : canStartOp neToPeWaitFps st1 (.s2 0) :=
    ⟨by decide, rfl, ⟨fun _ j hj _ => by omega, (fun h => by cases h)⟩,
     (fun h => by simp [neToPeWaitFps, neToPeTask0] at h), fun _ => rfl⟩
  let st2 := setMicroOpDone st1 (.s2 0)
  have hC_0 : canStartOp neToPeWaitFps st2 (.c 0) :=
    ⟨by decide, rfl, rfl, rfl, (fun h => by simp [neToPeWaitFps, neToPeTask0] at h),
     ⟨fun _ j hj _ => by omega, (fun h => by cases h)⟩⟩
  let stMid := setMicroOpDone st2 (.c 0)
  have hBlocked : ¬ canStartOp neToPeWaitFps stMid (.s1 1) := by
    intro hStart
    have hW := (hStart.2.2.1 (fun h => by simp [neToPeWaitFps, neToPeTask1] at h)).1 rfl
    have hR0 := hW 0 Nat.zero_lt_one rfl
    simp [stMid, st2, st1, setMicroOpDone, initConcState] at hR0
  have hR_0 : canStartOp neToPeWaitFps stMid (.r 0) := ⟨by decide, rfl, rfl⟩
  let st4 := setMicroOpDone stMid (.r 0)
  have hAllNe4 : allPriorNeRDone neToPeWaitFps st4 1 := fun j hj _ => by
    have hj0 : j = 0 := (by omega)
    subst hj0; rfl
  have hS1_1 : canStartOp neToPeWaitFps st4 (.s1 1) :=
    ⟨by decide, rfl,
     fun _ => ⟨fun _ => hAllNe4, (fun h => by simp [neToPeWaitFps, neToPeTask1] at h)⟩,
     (fun h => by simp [neToPeWaitFps, neToPeTask1] at h),
     (fun h => by simp [neToPeWaitFps, neToPeTask1] at h),
     (fun _ => rfl),
     (fun _ => by simp [latestPeCDone, hNoPriorPe1]),
     (fun _ h => by simp [neToPeWaitFps, neToPeTask1] at h)⟩
  let st5 := setMicroOpDone st4 (.s1 1)
  have hS2_1 : canStartOp neToPeWaitFps st5 (.s2 1) :=
    ⟨by decide, rfl,
     ⟨(fun h => by simp [neToPeWaitFps, neToPeTask1] at h),
      (fun h => by simp [neToPeWaitFps, neToPeTask1] at h)⟩,
     (fun h => by simp [neToPeWaitFps, neToPeTask1] at h),
     (fun h => by simp [neToPeWaitFps, neToPeTask1] at h)⟩
  let st6 := setMicroOpDone st5 (.s2 1)
  have hC_1 : canStartOp neToPeWaitFps st6 (.c 1) :=
    ⟨by decide, rfl, rfl, rfl,
     (fun _ => by simp [latestPeCDone, hNoPriorPe1]),
     ⟨fun _ j hj _ => by have hj0 : j = 0 := (by omega); subst hj0; simp [st6, st5, st4, setMicroOpDone],
      (fun h => by simp [neToPeWaitFps, neToPeTask1] at h)⟩⟩
  let st7 := setMicroOpDone st6 (.c 1)
  have hR_1 : canStartOp neToPeWaitFps st7 (.r 1) := ⟨by decide, rfl, rfl⟩
  let stEnd := setMicroOpDone st7 (.r 1)
  have hTrMid : ConcTrace neToPeWaitFps initConcState [.s1 0, .s2 0, .c 0] stMid :=
    .cons (.step hS1_0) (.cons (.step hS2_0) (.cons (.step hC_0) (.nil _)))
  have hTrEnd : ConcTrace neToPeWaitFps initConcState (seqTrace 2) stEnd :=
    .cons (.step hS1_0) (.cons (.step hS2_0) (.cons (.step hC_0) (.cons (.step hR_0)
      (.cons (.step hS1_1) (.cons (.step hS2_1) (.cons (.step hC_1) (.cons (.step hR_1) (.nil _))))))))
  have hDone : allDone 2 stEnd := fun i hi => by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp [stEnd, st7, st6, st5, st4, stMid, st2, st1, setMicroOpDone]
  exact ⟨rfl, rfl, rfl, rfl, ⟨stMid, hTrMid, hBlocked⟩, ⟨stEnd, hTrEnd, hDone⟩⟩

/-- Unconditional 2-task `ConcTrace` non-vacuity witness with `src1WaitNe5 = true` (zero hypotheses). -/
theorem nonvac_concTrace_two_task_waitNe5 :
    neToNeWaitFps.size = 2 ∧
    neToNeWaitFps[0]!.engine = .ne ∧
    neToNeWaitFps[1]!.engine = .ne ∧
    neToNeWaitFps[1]!.sync.src1WaitNe5 = true ∧
    (∃ stMid,
      ConcTrace neToNeWaitFps initConcState [.s1 0, .s2 0, .c 0] stMid ∧
      ¬ canStartOp neToNeWaitFps stMid (.s1 1)) ∧
    (∃ stEnd,
      ConcTrace neToNeWaitFps initConcState (seqTrace 2) stEnd ∧
      allDone 2 stEnd) := by
  have hS1_0 : canStartOp neToNeWaitFps initConcState (.s1 0) :=
    ⟨by decide, rfl, fun _ => ⟨fun _ j hj _ => by omega, (fun h => by cases h)⟩,
     (fun h => by cases h),
     (fun h => by simp [neToNeWaitFps, neToNeL2Task0] at h),
     (fun h => by simp [neToNeWaitFps, neToNeL2Task0] at h),
     (fun h => by simp [neToNeWaitFps, neToNeL2Task0] at h),
     (fun _ h => by simp [neToNeWaitFps, neToNeL2Task0] at h)⟩
  let st1 := setMicroOpDone initConcState (.s1 0)
  have hS2_0 : canStartOp neToNeWaitFps st1 (.s2 0) :=
    ⟨by decide, rfl, ⟨fun _ j hj _ => by omega, (fun h => by cases h)⟩,
     (fun h => by simp [neToNeWaitFps, neToNeL2Task0] at h), fun _ => rfl⟩
  let st2 := setMicroOpDone st1 (.s2 0)
  have hC_0 : canStartOp neToNeWaitFps st2 (.c 0) :=
    ⟨by decide, rfl, rfl, rfl, (fun h => by simp [neToNeWaitFps, neToNeL2Task0] at h),
     ⟨fun _ j hj _ => by omega, (fun h => by cases h)⟩⟩
  let stMid := setMicroOpDone st2 (.c 0)
  have hBlocked : ¬ canStartOp neToNeWaitFps stMid (.s1 1) := by
    intro hStart
    have hW := (hStart.2.2.1 (fun h => by simp [neToNeWaitFps, neToNeL2Task1] at h)).1 rfl
    have hR0 := hW 0 Nat.zero_lt_one rfl
    simp [stMid, st2, st1, setMicroOpDone, initConcState] at hR0
  have hR_0 : canStartOp neToNeWaitFps stMid (.r 0) := ⟨by decide, rfl, rfl⟩
  let st4 := setMicroOpDone stMid (.r 0)
  have hS1_1 : canStartOp neToNeWaitFps st4 (.s1 1) :=
    ⟨by decide, rfl,
     fun _ => ⟨fun _ j hj _ => by have hj0 : j = 0 := (by omega); subst hj0; rfl,
               (fun h => by simp [neToNeWaitFps, neToNeL2Task1] at h)⟩,
     (fun h => by simp [neToNeWaitFps, neToNeL2Task1] at h),
     (fun h => by simp [neToNeWaitFps, neToNeL2Task1] at h),
     (fun h => by simp [neToNeWaitFps, neToNeL2Task1] at h),
     (fun h => by simp [neToNeWaitFps, neToNeL2Task1] at h),
     (fun _ h => by simp [neToNeWaitFps, neToNeL2Task1] at h)⟩
  let st5 := setMicroOpDone st4 (.s1 1)
  have hS2_1 : canStartOp neToNeWaitFps st5 (.s2 1) :=
    ⟨by decide, rfl,
     ⟨(fun h => by simp [neToNeWaitFps, neToNeL2Task1] at h),
      (fun h => by simp [neToNeWaitFps, neToNeL2Task1] at h)⟩,
     (fun h => by simp [neToNeWaitFps, neToNeL2Task1] at h),
     fun _ => rfl⟩
  let st6 := setMicroOpDone st5 (.s2 1)
  have hC_1 : canStartOp neToNeWaitFps st6 (.c 1) :=
    ⟨by decide, rfl, rfl, rfl,
     (fun h => by simp [neToNeWaitFps, neToNeL2Task1] at h),
     ⟨fun _ j hj _ => by have hj0 : j = 0 := (by omega); subst hj0; simp [st6, st5, st4, setMicroOpDone],
      (fun h => by simp [neToNeWaitFps, neToNeL2Task1] at h)⟩⟩
  let st7 := setMicroOpDone st6 (.c 1)
  have hR_1 : canStartOp neToNeWaitFps st7 (.r 1) := ⟨by decide, rfl, rfl⟩
  let stEnd := setMicroOpDone st7 (.r 1)
  have hTrMid : ConcTrace neToNeWaitFps initConcState [.s1 0, .s2 0, .c 0] stMid :=
    .cons (.step hS1_0) (.cons (.step hS2_0) (.cons (.step hC_0) (.nil _)))
  have hTrEnd : ConcTrace neToNeWaitFps initConcState (seqTrace 2) stEnd :=
    .cons (.step hS1_0) (.cons (.step hS2_0) (.cons (.step hC_0) (.cons (.step hR_0)
      (.cons (.step hS1_1) (.cons (.step hS2_1) (.cons (.step hC_1) (.cons (.step hR_1) (.nil _))))))))
  have hDone : allDone 2 stEnd := fun i hi => by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp [stEnd, st7, st6, st5, st4, stMid, st2, st1, setMicroOpDone]
  exact ⟨rfl, rfl, rfl, rfl, ⟨stMid, hTrMid, hBlocked⟩, ⟨stEnd, hTrEnd, hDone⟩⟩

end SpecMutationConcNonVacuityTests
