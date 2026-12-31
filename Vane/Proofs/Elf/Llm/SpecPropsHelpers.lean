module

public import Vane.Elf.LlmServerEmit
import Vane.Proofs.Elf.Llm.TopK.Props
import Vane.Proofs.E2E.Surface
import all Vane.Elf.LlmServerEmit
import Vane.Elf.Common
import all Vane.Proofs.E2E.Surface


public section

/-!
# Pure Spec Helper Lemmas (`Vane.Proofs.Elf.LlmSpecPropsHelpers`)

Internal helper lemmas for `Vane.Proofs.Elf.LlmSpecProps`, in the same namespace:
slot accessors, decode-batch item properties, and small `Except`/`ite`
auxiliary facts. The top-level specifications remain in `LlmSpecProps`.
-/

namespace Vane.Proofs.Elf.LlmSpecProps

open Vane.Float16
open Vane.Pe
open Vane.Ane
open Vane.Hwx
open Vane.IR
open Vane.Verify
open Vane.Backend.Partition
open Vane.VerifyChain
open Vane.Elf
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Spec.Drivers.AneH17
open Vane.Proofs
open Vane.Proofs.E2E
open Vane.Proofs.Elf.LlmTopKProps

theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

-- ============================================================================
-- 1. `llmShmSlotLayout_wellFormed`
-- ============================================================================

theorem setSlot_slots_size (σ : LlmServerState) (slot : Nat) (st : LlmKvSlotState) :
    (σ.setSlot slot st).slots.size = σ.slots.size := by
  unfold LlmServerState.setSlot
  split <;> simp

theorem getSlot_setSlot_self (σ : LlmServerState) {slot : Nat} (hlt : slot < σ.slots.size)
    (st : LlmKvSlotState) :
    (σ.setSlot slot st).getSlot? slot = some st := by
  unfold LlmServerState.setSlot LlmServerState.getSlot?
  simp [hlt]

theorem getSlot_setSlot_ne (σ : LlmServerState) {slot other : Nat} (hne : other ≠ slot)
    (st : LlmKvSlotState) :
    (σ.setSlot slot st).getSlot? other = σ.getSlot? other := by
  unfold LlmServerState.setSlot LlmServerState.getSlot?
  split
  · rename_i hlt
    by_cases ho : other < σ.slots.size
    · have ho' : other < (σ.slots.set slot st hlt).size := by simpa using ho
      rw [Array.getElem?_eq_getElem ho', Array.getElem?_eq_getElem ho]
      exact congrArg some (Array.getElem_set_ne hlt ho (Ne.symm hne))
    · have ho' : ¬ (other < (σ.slots.set slot st hlt).size) := by simpa using ho
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt ho'), Array.getElem?_eq_none (Nat.le_of_not_lt ho)]
  · rfl

theorem runDecodeBatchItemsAux_props (spec : LlmModelSpec) (counts : LlmExecPlanCounts)
    (items : List DecodeBatchItem) :
    ∀ (σ σ' : LlmServerState) (toksRev toks : List UInt32) (execs execs' : Nat),
      (items.map (·.kvSlot)).Pairwise (· ≠ ·) →
      runDecodeBatchItemsAux spec counts σ toksRev execs items = some (σ', toks, execs') →
      toks.length = toksRev.length + items.length ∧
      σ'.slots.size = σ.slots.size ∧
      (∀ slot : UInt32, slot ∉ items.map (·.kvSlot) → σ'.getSlot? slot.toNat = σ.getSlot? slot.toNat) ∧
      (∀ i : Fin items.length,
        let item := items[i]'i.isLt
        let noLogits := (item.flags &&& DECODE_FLAG_NO_LOGITS) != 0
        ∃ slot slot' outTok stepExecs,
          σ.getSlot? item.kvSlot.toNat = some slot ∧
          runDecodeOneToken spec counts slot item.pos.toNat item.token.toNat noLogits =
            some (slot', outTok, stepExecs) ∧
          toks.getD (toksRev.length + i.val) 0 = outTok ∧
          σ'.getSlot? item.kvSlot.toNat = some slot') := by
  induction items with
  | nil =>
    intro σ σ' toksRev toks execs execs' _ hrun
    simp only [runDecodeBatchItemsAux, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl, rfl⟩
    exact ⟨by simp, rfl, fun _ _ => rfl, fun i => absurd i.isLt (Nat.not_lt_zero _)⟩
  | cons item rest ih =>
    intro σ σ' toksRev toks execs execs' hpw hrun
    simp only [List.map_cons, List.pairwise_cons] at hpw
    rcases hpw with ⟨hNotMem, hpwRest⟩
    unfold runDecodeBatchItemsAux at hrun
    cases hget : σ.getSlot? item.kvSlot.toNat with
    | none => rw [hget] at hrun; cases hrun
    | some slot =>
      rw [hget] at hrun
      dsimp only at hrun
      cases hstep : runDecodeOneToken spec counts slot item.pos.toNat item.token.toNat
          ((item.flags &&& DECODE_FLAG_NO_LOGITS) != 0) with
      | none => rw [hstep] at hrun; cases hrun
      | some res =>
        rcases res with ⟨slot', outTok, stepExecs⟩
        rw [hstep] at hrun
        have hltSlot : item.kvSlot.toNat < σ.slots.size := by
          unfold LlmServerState.getSlot? at hget
          exact (Array.getElem?_eq_some_iff.mp hget).1
        obtain ⟨hlen, hsz, hpres, hitems⟩ :=
          ih (σ.setSlot item.kvSlot.toNat slot') σ' (outTok :: toksRev) toks (execs + stepExecs) execs'
            hpwRest hrun
        have hNotInRest : item.kvSlot ∉ rest.map (·.kvSlot) := fun hm => hNotMem item.kvSlot hm rfl
        have htok0 : toks.getD toksRev.length 0 = outTok := by
          have hpref : ∀ (xs : List DecodeBatchItem) (st0 st1 : LlmServerState) (rev acc : List UInt32) (e0 e1 : Nat),
              runDecodeBatchItemsAux spec counts st0 rev e0 xs = some (st1, acc, e1) →
              ∃ tail, acc = rev.reverse ++ tail := by
            intro xs
            induction xs with
            | nil =>
              intro st0 st1 rev acc e0 e1 h
              simp only [runDecodeBatchItemsAux, Option.some.injEq, Prod.mk.injEq] at h
              exact ⟨[], by rw [← h.2.1]; simp⟩
            | cons x xr ihx =>
              intro st0 st1 rev acc e0 e1 h
              unfold runDecodeBatchItemsAux at h
              cases hg : st0.getSlot? x.kvSlot.toNat with
              | none => rw [hg] at h; cases h
              | some sl =>
                rw [hg] at h; dsimp only at h
                cases hs : runDecodeOneToken spec counts sl x.pos.toNat x.token.toNat _ with
                | none => rw [hs] at h; cases h
                | some r =>
                  rcases r with ⟨sl', ot, se⟩
                  rw [hs] at h
                  obtain ⟨tail, hacc⟩ := ihx _ _ (ot :: rev) acc _ _ h
                  exact ⟨ot :: tail, by simpa [List.reverse_cons, List.append_assoc] using hacc⟩
          obtain ⟨tail, hacc⟩ := hpref rest (σ.setSlot item.kvSlot.toNat slot') σ' (outTok :: toksRev) toks _ _ hrun
          rw [hacc, List.reverse_cons, List.append_assoc, List.singleton_append]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
          simp
        refine ⟨by simp at hlen ⊢; omega, hsz.trans (setSlot_slots_size _ _ _), ?_, ?_⟩
        · intro s hs
          simp only [List.map_cons, List.mem_cons, not_or] at hs
          have hneNat : s.toNat ≠ item.kvSlot.toNat := fun heq => hs.1 (u32_eq_of_toNat heq)
          rw [hpres s hs.2, getSlot_setSlot_ne σ hneNat slot']
        · intro ⟨idx, hidx⟩
          cases idx with
          | zero =>
            dsimp only [List.getElem_cons_zero]
            refine ⟨slot, slot', outTok, stepExecs, hget, hstep, by simpa using htok0, ?_⟩
            change σ'.getSlot? item.kvSlot.toNat = some slot'
            rw [hpres item.kvSlot hNotInRest, getSlot_setSlot_self σ hltSlot slot']
          | succ idx' =>
            have hidx' : idx' < rest.length := Nat.lt_of_succ_lt_succ hidx
            obtain ⟨sl, sl', ot, se, hget', hstep', htok', hfin'⟩ := hitems ⟨idx', hidx'⟩
            have hneSlot : (rest[idx']'hidx').kvSlot ≠ item.kvSlot :=
              fun heq => hNotMem (rest[idx']'hidx').kvSlot (List.mem_map.mpr ⟨rest[idx']'hidx', List.getElem_mem hidx', rfl⟩) heq.symm
            have hneNat : (rest[idx']'hidx').kvSlot.toNat ≠ item.kvSlot.toNat :=
              fun heq => hneSlot (u32_eq_of_toNat heq)
            change (σ.setSlot item.kvSlot.toNat slot').getSlot? (rest[idx']'hidx').kvSlot.toNat = some sl at hget'
            rw [getSlot_setSlot_ne σ hneNat slot'] at hget'
            refine ⟨sl, sl', ot, se, hget', hstep', ?_, hfin'⟩
            simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htok'

theorem decodeBatchItemsPosOk_forall (spec : LlmModelSpec) (σ : LlmServerState)
    (items : List DecodeBatchItem) :
    decodeBatchItemsPosOk spec σ items = true ↔
      ∀ item ∈ items,
        ∃ slot, σ.getSlot? item.kvSlot.toNat = some slot ∧
          item.pos.toNat = slot.pos ∧
          item.pos.toNat < spec.ctxLen ∧
          item.token.toNat < spec.vocabSize ∧
          (item.flags &&& ~~~DECODE_FLAG_NO_LOGITS) = 0 := by
  induction items with
  | nil => simp [decodeBatchItemsPosOk]
  | cons item rest ih =>
    unfold decodeBatchItemsPosOk
    cases hg : σ.getSlot? item.kvSlot.toNat with
    | none =>
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      rcases hall item (by simp) with ⟨_, hs, _⟩
      rw [hg] at hs; cases hs
    | some slot =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, ih]
      constructor
      · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hrest⟩ it hit
        simp only [List.mem_cons] at hit
        rcases hit with rfl | hit'
        · exact ⟨slot, hg, h1, h2, h3, h4⟩
        · exact hrest it hit'
      · intro hall
        rcases hall item (by simp) with ⟨sl, hsl, h1, h2, h3, h4⟩
        rw [hg, Option.some.injEq] at hsl; subst hsl
        exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, fun it hit => hall it (by simp [hit])⟩

theorem fp16TableCleanBoolAux_sound (ba : ByteArray) (idx : Nat)
    (h : fp16TableCleanBoolAux ba idx = true) :
    ∀ i, idx ≤ i → i < ba.size / 2 →
      let u := Vane.Spec.readU16LE ba (2 * i)
      isF16NaN u = false ∧ neNorm u = u := by
  induction hrem : ba.size / 2 - idx generalizing idx with
  | zero => intro i h1 h2; omega
  | succ r ih =>
    have hlt : idx < ba.size / 2 := by omega
    unfold fp16TableCleanBoolAux at h
    simp only [hlt, ↓reduceIte, Bool.and_eq_true] at h
    intro i hi1 hi2
    by_cases heq : i = idx
    · subst heq
      have h0 := h.1
      unfold isCleanFp16Word at h0
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h0
      exact h0
    · exact ih (idx + 1) h.2 (by omega) i (by omega) hi2

theorem ite_err_ok {α : Type} {c : Bool} {e : String} {k : Except String α} {v : α}
    (h : (if c = true then .error e else k) = .ok v) : c = false ∧ k = .ok v := by
  cases hc : c with
  | true => simp [hc] at h
  | false => simp [hc] at h; exact ⟨rfl, h⟩

theorem ite_prop_jp_ok {α : Type} {P : Prop} [Decidable P] {e : String}
    {k : Unit → Except String α} {v : α}
    (h : (if P then (Except.error e >>= k) else k ()) = .ok v) : ¬ P ∧ k () = .ok v := by
  by_cases hp : P
  · simp [hp, bind, Except.bind] at h
  · simp [hp] at h; exact ⟨hp, h⟩

theorem shape4D_beq_eq {a b : Vane.View.Shape4D} (h : (a == b) = true) : a = b := by
  cases a with
  | mk n1 c1 h1 w1 =>
    cases b with
    | mk n2 c2 h2 w2 =>
      change ((n1 == n2) && ((c1 == c2) && ((h1 == h2) && (w1 == w2)))) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

theorem dimsTriple_to_tensorDims_eq (d : TensorDims) (t : Nat × Nat × Nat)
    (h : (d.c, d.h, d.w) = t) : d = { c := t.1, h := t.2.1, w := t.2.2 } := by
  rcases d with ⟨c, h_, w⟩; rcases t with ⟨tc, th, tw⟩
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩; rfl

theorem assembleLlmServerRaw_fields
    {spec : LlmModelSpec} {prePlans decPlans lmPlans : Array CompiledChunkPlan}
    {fnPlan : Option CompiledChunkPlan} {buf : ByteArray} {srv : CompiledLlmServer}
    (hRaw : assembleLlmServerRaw spec prePlans decPlans fnPlan lmPlans = .ok (buf, srv)) :
    ∃ bundle,
      assembleLlmBundle spec prePlans decPlans fnPlan lmPlans = .ok bundle ∧
      srv.bundleBytes = bundle.bundleBytes ∧
      srv.shmSlotLayout = bundle.shmLayout ∧
      srv.maxSlots = spec.maxSlots ∧
      srv.topK = spec.topK ∧
      srv.numProgs = bundle.numProgs ∧
      srv.execCounts = bundle.execCounts := by
  unfold assembleLlmServerRaw at hRaw
  obtain ⟨bundle, hBun, hRaw1⟩ := except_bind_ok hRaw
  obtain ⟨_, hRaw1⟩ := ite_err_ok hRaw1
  obtain ⟨startInsns, _, hRaw2⟩ := except_bind_ok hRaw1
  obtain ⟨_, hRaw2⟩ := ite_prop_jp_ok hRaw2
  obtain ⟨_, hRaw2⟩ := ite_prop_jp_ok hRaw2
  obtain ⟨_, hRaw2⟩ := ite_err_ok hRaw2
  have hEq := (Prod.mk.inj (Except.ok.inj hRaw2)).2
  rw [← hEq]
  exact ⟨bundle, hBun, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Vane.Proofs.Elf.LlmSpecProps
