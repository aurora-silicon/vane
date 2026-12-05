module

public import Vane.Proofs.V2.MachineFootprint.VerifyCommon
import Vane.Proofs.V2.BackendDag
import Vane.Proofs.V2.ConcurrentSync.Core
import Vane.Proofs.V2.MachineFootprint.Refinement
public import Vane.Backend.ValidateDag

public section

/-!
# Aliased-BO Buffer Donation Concurrent Soundness (`DonatedConcurrent`)

Proves formal simulation soundness connecting:
- `Vane.Backend.ValidateDag.validateDonationsHwxRaw` (static buffer-donation safety and
  all-pairs happens-before validator over verified footprints),
- `Vane.Verify.verifyHwxTasksWithFootprints` (5-module TCB static safety verifier),
- `Vane.Spec.Machine.runProgram` (sequential fp16 HWX semantics),
- `Vane.Spec.MachineMicroOp.runProgramConcurrent` (4-micro-op concurrent semantics), and
- `Vane.Spec.MachineMicroOp.runProgramConcurrentDonated` (aliased-BO buffer-donation
  4-micro-op concurrent semantics where every donated `(inIdx, outIdx)` shares a single
  mutable `Surface UInt16` initialized to `inputs[inIdx]`).

Key theorems:
1. `runProgramConcurrentDonated_nil`: with `donations = []`, `runProgramConcurrentDonated`
   equals `runProgramConcurrent` identically.
2. `runProgramConcurrentDonated_defined_cells_agree`: unconditionally, for any HWX program
   passing `validateDonationsHwxRaw` and `verifyHwxTasksWithFootprints`, every complete
   concurrent trace produces a surface `yDon` of the exact same size as `yHwx` that agrees
   with `yHwx` on every defined (`isSome`) cell.
3. `runProgramConcurrentDonated_eq_runProgram`: whenever every donated input surface has
   `none` at every cell where `yHwx` is `none`, `runProgramConcurrentDonated` evaluates to
   the exact same `.ok #[yHwx]` as `runProgramConcurrent` and `Machine.runProgram`.
4. `runProgramConcurrentDonated_eq_runProgram_multiDag`: for any multi-output DAG passing
   `validateMultiDagHwx` and `validateDonationsHwxRaw` on `desc.inputSurfaces xs`, the
   cell-none condition is discharged automatically from `surfaceOf` + `validateMultiDagHwx_sound`,
   yielding exact equality `runProgramConcurrentDonated ... = .ok #[yHwx]`.
-/

namespace Vane.Proofs.V2

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Reach
open Vane.Verify
open Vane.Pe
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Backend.ValidatePe
open Vane.Backend.ValidateDag
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs

-- ============================================================================
-- 1. Small `Except` / `forIn` / `List` Helpers
-- ============================================================================

private theorem ex_bind_dc {α β : Type} {x : Except String α} {f : α → Except String β} {r : β}
    (h : (x >>= f) = .ok r) : ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

private theorem guardOk_dc {c : Bool} {msg : String} (h : guardOk c msg = .ok ()) : c = true := by
  unfold guardOk at h
  cases c with
  | true => rfl
  | false => cases h

private theorem requireSome_dc {α : Type} {o : Option α} {msg : String} {a : α}
    (h : requireSome o msg = .ok a) : o = some a := by
  unfold requireSome at h
  cases o with
  | none => cases h
  | some v => cases h; rfl

private theorem forIn_list_except_yield {α : Type} {f : α → Except String (ForInStep Unit)}
    (hYield : ∀ x s, f x = .ok s → s = .yield ()) :
    ∀ (l : List α),
      forIn (m := Except String) l () (fun x _ => f x) = .ok () →
      ∀ x ∈ l, f x = .ok (.yield ())
  | [], _, _, hm => nomatch hm
  | a :: rest, h, x, hm => by
    rw [List.forIn_cons] at h
    obtain ⟨step, hFa, hRest⟩ := ex_bind_dc h
    have hY : step = .yield () := hYield a step hFa
    subst hY
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hFa
    · exact forIn_list_except_yield hYield rest hRest x hm'

private theorem forIn_range_except_yield {n : Nat} {f : Nat → Except String (ForInStep Unit)}
    (hYield : ∀ k s, f k = .ok s → s = .yield ())
    (h : forIn (m := Except String) [:n] () (fun k _ => f k) = .ok ()) :
    ∀ k < n, f k = .ok (.yield ()) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  have hRng : List.range' [:n].start [:n].size [:n].step = List.range' 0 n 1 := by
    simp [Std.Legacy.Range.size]
  rw [hRng] at h
  intro k hk
  apply forIn_list_except_yield hYield (List.range' 0 n 1) h k
  rw [List.mem_range']
  exact ⟨k, hk, by omega⟩

private theorem nodup_all_zero_length_le_one {l : List Nat}
    (hNd : l.Nodup) (hZ : ∀ x ∈ l, x = 0) : l.length ≤ 1 := by
  cases l with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b tail =>
      exfalso
      have ha : a = 0 := hZ a (by simp)
      have hb : b = 0 := hZ b (by simp)
      rw [List.nodup_cons] at hNd
      exact hNd.1 (by simp [ha, hb])

-- ============================================================================
-- 2. Surface Index Equivalence (`myFindSurfaceIndex` = `surfaceIndexOf`)
-- ============================================================================

private theorem forIn_id_range_first (p : Nat → Bool) :
    ∀ (len start : Nat),
      (forIn (m := Id) (List.range' start len 1) ((none : Option Nat), ()) (fun i _ =>
          if p i = true then ForInStep.done (some i, ())
          else ForInStep.yield (none, ()))).1 =
      (List.range' start len 1).find? p
  | 0, _ => rfl
  | len + 1, start => by
    simp only [List.range', List.find?_cons]
    rw [List.forIn_cons]
    cases hp : p start with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact forIn_id_range_first p len (start + 1)

private theorem list_find?_range'_eq_findIdx? {α : Type} (p : α → Bool) :
    ∀ (l : List α) (start : Nat) (f : Nat → α),
      (∀ k (hk : k < l.length), f (start + k) = l[k]) →
      (List.range' start l.length 1).find? (fun i => p (f i)) =
        (l.findIdx? p).map (· + start)
  | [], start, _, _ => by simp [List.findIdx?, List.findIdx?.go]
  | a :: rest, start, f, hf => by
    simp only [List.length_cons, List.range', List.find?_cons]
    have h0 : f start = a := by
      have h' := hf 0 (by simp)
      simpa using h'
    rw [h0]
    cases hp : p a with
    | true =>
      simp [List.findIdx?, List.findIdx?.go, hp]
    | false =>
      have ih := list_find?_range'_eq_findIdx? p rest (start + 1) f (fun k hk => by
        have h' := hf (k + 1) (by simp; omega)
        have hAdd : start + 1 + k = start + (k + 1) := by omega
        rw [hAdd]; simpa using h')
      rw [ih]
      have hGo : ∀ (xs : List α) (k : Nat),
          List.findIdx?.go p xs (k + 1) = (List.findIdx?.go p xs k).map (· + 1) := by
        intro xs
        induction xs with
        | nil => intro k; simp [List.findIdx?.go]
        | cons x xs ihx =>
          intro k
          simp only [List.findIdx?.go]
          cases p x with
          | true => simp
          | false => exact ihx (k + 1)
      simp only [List.findIdx?, List.findIdx?.go, hp, Bool.false_eq_true, ↓reduceIte]
      rw [hGo rest 0, Option.map_map]
      cases List.findIdx?.go p rest 0 with
      | none => rfl
      | some idx => simp [Function.comp]; omega

private theorem array_findIdx?_eq_toList {α : Type} (a : Array α) (p : α → Bool) :
    a.findIdx? p = a.toList.findIdx? p := by
  have hAux : ∀ (k : Nat) (hk : k ≤ a.size),
      Array.findIdx?.loop p a k = List.findIdx?.go p (a.toList.drop k) k := by
    intro k hk
    induction hRem : a.size - k generalizing k with
    | zero =>
      have hkEq : k = a.size := by omega
      subst hkEq
      unfold Array.findIdx?.loop
      have hDrop : a.toList.drop a.size = [] := by rw [List.drop_eq_nil_iff]; simp
      simp [hDrop, List.findIdx?.go]
    | succ r ih =>
      have hkLt : k < a.size := by omega
      unfold Array.findIdx?.loop
      have hDrop : a.toList.drop k = a[k] :: a.toList.drop (k + 1) :=
        List.drop_eq_getElem_cons (by simp [hkLt])
      rw [hDrop, List.findIdx?.go]
      simp only [hkLt, ↓reduceDIte]
      cases p a[k] with
      | true => rfl
      | false => exact ih (k + 1) (by omega) (by omega)
  unfold Array.findIdx? List.findIdx?
  simpa using hAux 0 (Nat.zero_le _)

/-- `myFindSurfaceIndex` (definitional mirror of `Vane.Verify.findSurfaceIndex`) equals
    `ValidateDag.surfaceIndexOf`. -/
theorem myFindSurfaceIndex_eq_surfaceIndexOf (info : HwxInfo) (surf : ValidatedSurface) :
    myFindSurfaceIndex info surf = surfaceIndexOf info surf := by
  unfold myFindSurfaceIndex surfaceIndexOf
  -- Normalize the `Id.run do` loop to `List.range' 0 info.surfaces.size 1`
  have hLoop :
      (Id.run do
        for i in [:info.surfaces.size] do
          if info.surfaces[i]!.sect.addr == surf.sect.addr then
            return i
        return 0) =
      ((List.range' 0 info.surfaces.size 1).find?
        (fun i => info.surfaces[i]!.sect.addr == surf.sect.addr)).getD 0 := by
    dsimp only [Id.run, bind, pure]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hRng : List.range' [:info.surfaces.size].start [:info.surfaces.size].size [:info.surfaces.size].step =
        List.range' 0 info.surfaces.size 1 := by
      simp [Std.Legacy.Range.size]
    rw [hRng]
    rw [forIn_id_range_first (fun i => info.surfaces[i]!.sect.addr == surf.sect.addr) info.surfaces.size 0]
    cases (List.range' 0 info.surfaces.size 1).find?
        (fun i => info.surfaces[i]!.sect.addr == surf.sect.addr) <;> rfl
  rw [hLoop]
  have hFind := list_find?_range'_eq_findIdx? (fun s : ValidatedSurface => s.sect.addr == surf.sect.addr)
    info.surfaces.toList 0 (fun i => info.surfaces[i]!) (fun k hk => by
      have hk' : k < info.surfaces.size := by simpa using hk
      simp [getElem!_pos, hk'])
  have hLen : info.surfaces.toList.length = info.surfaces.size := Array.length_toList
  rw [← hLen, hFind, array_findIdx?_eq_toList]
  cases info.surfaces.toList.findIdx? (fun s => s.sect.addr == surf.sect.addr) with
  | none => rfl
  | some idx => simp

/-- `surfaceIndexOf` depends only on the surface's section VM address. -/
theorem surfaceIndexOf_eq_of_addr_eq {info : HwxInfo} {s1 s2 : ValidatedSurface}
    (h : s1.sect.addr = s2.sect.addr) :
    surfaceIndexOf info s1 = surfaceIndexOf info s2 := by
  unfold surfaceIndexOf
  rw [h]

-- ============================================================================
-- 3. Unpacking `validateDonationsHwxRaw`
-- ============================================================================

/-- Structural and all-pairs happens-before consequences of `validateDonationsHwxRaw`.
    Either both donation arrays are empty, or there is a unique single-output donation
    `(inIdx, 0)` with matching surface span and dims where every reader task `k` of
    `ins[inIdx]` strictly happens-before every writer task `i` of `outs[0]`. -/
theorem validateDonationsHwxRaw_elim
    {aneIn : AneProgram} {hwx : ByteArray} {info : HwxInfo}
    {machineDonations : Array (Nat × Nat)}
    {summary : TaskVerifySummary} {fps : Array VerifiedTaskFootprint}
    (hDon : validateDonationsHwxRaw aneIn hwx info machineDonations = .ok ())
    (hVer : verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps)) :
    (aneIn.donations = #[] ∧ machineDonations = #[]) ∨
    (∃ (desc : MultiDagAneDesc) (inIdx : Nat),
      extractMultiDagAne? aneIn = some desc ∧
      machineDonations = aneIn.donations ∧
      aneIn.donations.toList = [(inIdx, 0)] ∧
      let ins := info.surfaces.filter (·.direction == .input)
      let outs := info.surfaces.filter (·.direction == .output)
      desc.outputs.size = 1 ∧
      ins.size = desc.inputs.size ∧
      outs.size = 1 ∧
      ∃ (hin : inIdx < ins.size) (hinD : inIdx < desc.inputs.size)
        (hout : 0 < outs.size) (houtD : 0 < desc.outputs.size),
        ins[inIdx].span = outs[0].span ∧
        desc.inputs[inIdx].dims = desc.outputs[0].dims ∧
        (∀ k i (hk : k < fps.size) (hi : i < fps.size),
          (∃ a ∈ fps[k].dramAccesses.toList, ∃ nm,
            a.resource = .surface (surfaceIndexOf info ins[inIdx]) nm ∧ a.isWrite = false) →
          (∃ b ∈ fps[i].dramAccesses.toList, ∃ nm',
            b.resource = .surface (surfaceIndexOf info outs[0]) nm' ∧ b.isWrite = true) →
          k < i ∧ reachB (buildHBReachTables fps).1 k i = true)) := by
  unfold validateDonationsHwxRaw at hDon
  by_cases hEmpty : (aneIn.donations.isEmpty && machineDonations.isEmpty) = true
  · left
    simp only [Bool.and_eq_true, Array.isEmpty_iff] at hEmpty
    exact hEmpty
  · right
    simp only [hEmpty] at hDon
    obtain ⟨⟨⟩, hEqDon, hDon⟩ := ex_bind_dc hDon
    have hEqDon : machineDonations = aneIn.donations := by
      simpa using guardOk_dc hEqDon
    obtain ⟨desc, hDesc, hDon⟩ := ex_bind_dc hDon
    have hDesc := requireSome_dc hDesc
    obtain ⟨⟨⟩, hOut1, hDon⟩ := ex_bind_dc hDon
    have hOut1 : desc.outputs.size = 1 := by simpa using guardOk_dc hOut1
    obtain ⟨⟨⟩, hSurfSz, hDon⟩ := ex_bind_dc hDon
    have hSurfSz := guardOk_dc hSurfSz
    simp only [Bool.and_eq_true, beq_iff_eq] at hSurfSz
    rcases hSurfSz with ⟨hInSz, hOutSz⟩
    obtain ⟨out0, hOut0, hDon⟩ := ex_bind_dc hDon
    have hOut0 := requireSome_dc hOut0
    obtain ⟨out0Desc, hOut0Desc, hDon⟩ := ex_bind_dc hDon
    have hOut0Desc := requireSome_dc hOut0Desc
    obtain ⟨⟨⟩, _, hDon⟩ := ex_bind_dc hDon
    obtain ⟨⟨⟩, hOutNd, hDon⟩ := ex_bind_dc hDon
    have hOutNd : (aneIn.donations.toList.map Prod.snd).Nodup := by
      simpa using guardOk_dc hOutNd
    obtain ⟨⟨⟩, hLoop1, hDon⟩ := ex_bind_dc hDon
    rw [← Array.forIn_toList] at hLoop1
    have hLoop1All := forIn_list_except_yield (fun x s h => by
      obtain ⟨_, _, h⟩ := ex_bind_dc h
      obtain ⟨_, _, h⟩ := ex_bind_dc h
      obtain ⟨_, _, h⟩ := ex_bind_dc h
      obtain ⟨_, _, h⟩ := ex_bind_dc h
      obtain ⟨_, _, h⟩ := ex_bind_dc h
      cases h; rfl) aneIn.donations.toList hLoop1
    obtain ⟨⟨summary', fps'⟩, hVer', hDon⟩ := ex_bind_dc hDon
    rw [hVer] at hVer'
    simp only [Except.ok.injEq, Prod.mk.injEq] at hVer'
    rcases hVer' with ⟨rfl, rfl⟩
    obtain ⟨⟨⟩, hDon, _⟩ := ex_bind_dc hDon
    rw [← Array.forIn_toList] at hDon
    have hLoop2All := forIn_list_except_yield (fun x s h => by
      obtain ⟨_, _, h⟩ := ex_bind_dc h
      obtain ⟨_, _, h⟩ := ex_bind_dc h
      obtain ⟨_, _, h⟩ := ex_bind_dc h
      cases h; rfl) aneIn.donations.toList hDon
    -- Show `aneIn.donations.toList` has length 1 with `outIdx = 0`
    have hNonEmpty : aneIn.donations.toList.length ≥ 1 := by
      cases hsz : aneIn.donations.size with
      | zero =>
        exfalso
        have hE1 : aneIn.donations.isEmpty = true := by simp [Array.isEmpty, hsz]
        have hE2 : machineDonations.isEmpty = true := by rw [hEqDon]; exact hE1
        exact hEmpty (by simp [hE1, hE2])
      | succ n => simp [Array.length_toList, hsz]
    have hAllOut0 : ∀ p ∈ aneIn.donations.toList, p.2 = 0 := by
      intro p hp
      have hStep := hLoop1All p hp
      obtain ⟨⟨⟩, hBnd, _⟩ := ex_bind_dc hStep
      have hBnd := guardOk_dc hBnd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hBnd
      omega
    have hLenLe1 : (aneIn.donations.toList.map Prod.snd).length ≤ 1 :=
      nodup_all_zero_length_le_one hOutNd (fun x hx => by
        rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
        exact hAllOut0 p hp)
    have hLen1 : aneIn.donations.toList.length = 1 := by
      simp only [List.length_map] at hLenLe1; omega
    obtain ⟨⟨inIdx, outIdx⟩, hListEq⟩ : ∃ p, aneIn.donations.toList = [p] := by
      cases hl : aneIn.donations.toList with
      | nil => simp [hl] at hLen1
      | cons p rest =>
        cases rest with
        | nil => exact ⟨p, rfl⟩
        | cons _ _ => simp [hl] at hLen1
    have hOutIdx0 : outIdx = 0 := hAllOut0 (inIdx, outIdx) (by simp [hListEq])
    subst hOutIdx0
    -- Extract span & dims equality from `hLoop1All`
    have hP1 := hLoop1All (inIdx, 0) (by simp [hListEq])
    obtain ⟨⟨⟩, hBnd, hP1⟩ := ex_bind_dc hP1
    have hBnd := guardOk_dc hBnd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hBnd
    have hInLt : inIdx < (info.surfaces.filter (·.direction == .input)).size := hBnd.1
    have hInDLt : inIdx < desc.inputs.size := by omega
    have hOutLt : 0 < (info.surfaces.filter (·.direction == .output)).size := by omega
    have hOutDLt : 0 < desc.outputs.size := by omega
    obtain ⟨inS, hInS, hP1⟩ := ex_bind_dc hP1
    have hInS := requireSome_dc hInS
    obtain ⟨inDesc, hInDesc, hP1⟩ := ex_bind_dc hP1
    have hInDesc := requireSome_dc hInDesc
    obtain ⟨⟨⟩, hSpanEq, hP1⟩ := ex_bind_dc hP1
    have hSpanEq : inS.span = out0.span := by simpa using guardOk_dc hSpanEq
    obtain ⟨⟨⟩, hDimsEq, _⟩ := ex_bind_dc hP1
    have hDimsEq : inDesc.dims = out0Desc.dims := by
      have hB := guardOk_dc hDimsEq
      cases h1 : inDesc.dims with
      | mk c1 h1' w1 =>
        cases h2 : out0Desc.dims with
        | mk c2 h2' w2 =>
          rw [h1, h2] at hB
          change (c1 == c2 && (h1' == h2' && w1 == w2)) = true at hB
          simp only [Bool.and_eq_true, beq_iff_eq] at hB
          rcases hB with ⟨rfl, rfl, rfl⟩; rfl
    have hInSEq : inS = (info.surfaces.filter (·.direction == .input))[inIdx] := by
      rw [Array.getElem?_eq_getElem hInLt] at hInS; exact (Option.some.inj hInS).symm
    have hOut0Eq : out0 = (info.surfaces.filter (·.direction == .output))[0] := by
      rw [Array.getElem?_eq_getElem hOutLt] at hOut0; exact (Option.some.inj hOut0).symm
    have hInDescEq : inDesc = desc.inputs[inIdx] := by
      rw [Array.getElem?_eq_getElem hInDLt] at hInDesc; exact (Option.some.inj hInDesc).symm
    have hOut0DescEq : out0Desc = desc.outputs[0] := by
      rw [Array.getElem?_eq_getElem hOutDLt] at hOut0Desc; exact (Option.some.inj hOut0Desc).symm
    -- Extract all-pairs HB from `hLoop2All`
    have hP2 := hLoop2All (inIdx, 0) (by simp [hListEq])
    obtain ⟨inS2, hInS2, hP2⟩ := ex_bind_dc hP2
    have hInS2 := requireSome_dc hInS2
    have hInS2Eq : inS2 = (info.surfaces.filter (·.direction == .input))[inIdx] := by
      rw [Array.getElem?_eq_getElem hInLt] at hInS2; exact (Option.some.inj hInS2).symm
    obtain ⟨outS2, hOutS2, hP2⟩ := ex_bind_dc hP2
    have hOutS2 := requireSome_dc hOutS2
    have hOutS2Eq : outS2 = (info.surfaces.filter (·.direction == .output))[0] := by
      rw [Array.getElem?_eq_getElem hOutLt] at hOutS2; exact (Option.some.inj hOutS2).symm
    obtain ⟨⟨⟩, hKLoopRaw, _⟩ := ex_bind_dc hP2
    have hKLoop := forIn_range_except_yield (fun k s h => by
      split at h
      · obtain ⟨_, _, h⟩ := ex_bind_dc h; cases h; rfl
      · cases h; rfl) hKLoopRaw
    refine ⟨desc, inIdx, hDesc, hEqDon, hListEq, hOut1, hInSz, hOutSz,
      hInLt, hInDLt, hOutLt, hOutDLt,
      hInSEq ▸ hOut0Eq ▸ hSpanEq, hInDescEq ▸ hOut0DescEq ▸ hDimsEq, ?_⟩
    intro k i hk hi hRead hWrite
    have hStepK := hKLoop k hk
    have hReadsIn : (fps[k]!.dramAccesses.any fun a =>
        match a.resource with
        | .surface idx _ => idx == surfaceIndexOf info inS2 && !a.isWrite
        | _ => false) = true := by
      rw [getElem!_pos _ k hk]
      rcases hRead with ⟨a, haMem, nm, haRes, haW⟩
      rw [Array.any_eq_true]
      obtain ⟨idx, hidx, haEq⟩ := List.getElem_of_mem haMem
      have hidx' : idx < fps[k].dramAccesses.size := by simpa using hidx
      refine ⟨idx, hidx', ?_⟩
      have hGet : fps[k].dramAccesses[idx]'hidx' = a := by simpa using haEq
      rw [hGet, haRes, haW, hInS2Eq]; simp
    split at hStepK
    · obtain ⟨⟨⟩, hILoopRaw, _⟩ := ex_bind_dc hStepK
      have hILoop := forIn_range_except_yield (fun i s h => by
        split at h
        · obtain ⟨_, _, h⟩ := ex_bind_dc h; cases h; rfl
        · cases h; rfl) hILoopRaw
      have hStepI := hILoop i hi
      have hWritesOut : (fps[i]!.dramAccesses.any fun b =>
          match b.resource with
          | .surface idx _ => idx == surfaceIndexOf info outS2 && b.isWrite
          | _ => false) = true := by
        rw [getElem!_pos _ i hi]
        rcases hWrite with ⟨b, hbMem, nm', hbRes, hbW⟩
        rw [Array.any_eq_true]
        obtain ⟨idx, hidx, hbEq⟩ := List.getElem_of_mem hbMem
        have hidx' : idx < fps[i].dramAccesses.size := by simpa using hidx
        refine ⟨idx, hidx', ?_⟩
        have hGet : fps[i].dramAccesses[idx]'hidx' = b := by simpa using hbEq
        rw [hGet, hbRes, hbW, hOutS2Eq]; simp
      split at hStepI
      · obtain ⟨⟨⟩, hOrdRaw, _⟩ := ex_bind_dc hStepI
        have hOrd := guardOk_dc hOrdRaw
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hOrd
        exact hOrd
      · rename_i hNotW
        exact False.elim (hNotW hWritesOut)
    · rename_i hNotR
      exact False.elim (hNotR hReadsIn)

-- ============================================================================
-- 4. Micro-Op Read/Write Classification & Trace Ordering
-- ============================================================================

private def opSrc1Target : DecodedTaskOp → MemTarget
  | .oneSrc _ _ _ src _ _ _ _ => src.target
  | .twoSrc _ _ _ _ _ _ _ _ _ src1 _ _ _ _ _ _ => src1.target
  | .neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ src _ _ _ => src.target
  | .pePool _ _ _ _ _ _ _ _ _ _ _ _ _ src _ _ _ => src.target
  | .nePool _ _ _ _ _ _ _ _ _ _ _ _ _ src _ _ _ => src.target
  | .peReduce _ _ _ _ _ _ src _ _ _ => src.target
  | .neChannelReduce _ _ _ _ src _ _ _ => src.target
  | .neView _ _ _ _ _ src _ _ _ => src.target
  | .neMatmul _ _ _ _ _ _ src _ _ _ => src.target

private def opKernTarget? : DecodedTaskOp → Option MemTarget
  | .neMatmul _ _ _ _ _ kern _ _ _ _ => some kern.target
  | _ => none

private def opSrc2Target? : DecodedTaskOp → Option MemTarget
  | .twoSrc _ _ _ _ _ _ _ _ _ _ src2 _ _ _ _ _ => some src2.target
  | _ => none

private def opDstTarget : DecodedTaskOp → MemTarget
  | .oneSrc _ _ _ _ dst _ _ _ => dst.target
  | .twoSrc _ _ _ _ _ _ _ _ _ _ _ dst _ _ _ _ => dst.target
  | .neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst _ _ => dst.target
  | .pePool _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst _ _ => dst.target
  | .nePool _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst _ _ => dst.target
  | .peReduce _ _ _ _ _ _ _ dst _ _ => dst.target
  | .neChannelReduce _ _ _ _ _ dst _ _ => dst.target
  | .neView _ _ _ _ _ _ dst _ _ => dst.target
  | .neMatmul _ _ _ _ _ _ _ dst _ _ => dst.target

/-- `m` is an `.s1` or `.s2` micro-op whose decoded task reads `.inputSurf inAddr _`. -/
private def microReadsInputAddr (ops : Array DecodedTaskOp) (inAddr : UInt64) (m : MicroOp) : Prop :=
  match ops[m.task]? with
  | none => False
  | some op =>
    match m with
    | .s1 _ => (∃ sp, opSrc1Target op = .inputSurf inAddr sp) ∨
               (∃ sp, opKernTarget? op = some (.inputSurf inAddr sp))
    | .s2 _ => ∃ sp, opSrc2Target? op = some (.inputSurf inAddr sp)
    | _ => False

/-- `m` is an `.r` micro-op whose decoded task writes `.outputSurf outAddr _`. -/
private def microWritesOutputAddr (ops : Array DecodedTaskOp) (outAddr : UInt64) (m : MicroOp) : Prop :=
  match ops[m.task]? with
  | none => False
  | some op =>
    match m with
    | .r _ => ∃ sp, opDstTarget op = .outputSurf outAddr sp
    | _ => False

/-- Trace-level property: no micro-op after any write to `outAddr` ever reads `inAddr`. -/
private def NoReadAfterWrite (ops : Array DecodedTaskOp) (inAddr outAddr : UInt64)
    (tr : List MicroOp) : Prop :=
  ∀ (trPre trSuf : List MicroOp) (mW : MicroOp),
    tr = trPre ++ mW :: trSuf →
    microWritesOutputAddr ops outAddr mW →
    ∀ mR ∈ trSuf, ¬ microReadsInputAddr ops inAddr mR

private theorem dramCovered_inputSurf_access
    {info : HwxInfo} {fp : VerifiedTaskFootprint} {k : Nat} {m : MicroOp}
    {inS : ValidatedSurface} {sp lo hi : Nat}
    (hCov : DramCovered info (mySurfRes info) fp k m false (.inputSurf inS.sect.addr sp) lo hi) :
    ∃ a ∈ fp.dramAccesses.toList, ∃ nm,
      a.resource = .surface (surfaceIndexOf info inS) nm ∧ a.isWrite = false := by
  rcases hCov with ⟨a, haMem, _, hRes, haW, _, _⟩
  rcases hRes with ⟨s, hsFind, haRes⟩
  have hsAddr : s.sect.addr = inS.sect.addr := by
    simpa using Array.find?_some hsFind
  refine ⟨a, haMem, s.shortName, ?_, haW⟩
  rw [haRes, mySurfRes, myFindSurfaceIndex_eq_surfaceIndexOf, surfaceIndexOf_eq_of_addr_eq hsAddr]

private theorem dramCovered_outputSurf_access
    {info : HwxInfo} {fp : VerifiedTaskFootprint} {i : Nat} {m : MicroOp}
    {out0 : ValidatedSurface} {sp lo hi : Nat}
    (hCov : DramCovered info (mySurfRes info) fp i m true (.outputSurf out0.sect.addr sp) lo hi) :
    ∃ b ∈ fp.dramAccesses.toList, ∃ nm,
      b.resource = .surface (surfaceIndexOf info out0) nm ∧ b.isWrite = true := by
  rcases hCov with ⟨b, hbMem, _, hRes, hbW, _, _⟩
  rcases hRes with ⟨s, hsFind, hbRes⟩
  have hsAddr : s.sect.addr = out0.sect.addr := by
    simpa using Array.find?_some hsFind
  refine ⟨b, hbMem, s.shortName, ?_, hbW⟩
  rw [hbRes, mySurfRes, myFindSurfaceIndex_eq_surfaceIndexOf, surfaceIndexOf_eq_of_addr_eq hsAddr]

private theorem taskOp_readInput_dramAccess
    {info : HwxInfo} {ops : Array DecodedTaskOp} {fps : Array VerifiedTaskFootprint}
    {inS : ValidatedSurface} {m : MicroOp}
    (hSz : ops.size = fps.size)
    (hWf : ∀ t (ht : t < ops.size), DecodedTaskOpWf ops[t])
    (hFp : ∀ t (ht : t < ops.size), TaskOpWithinFootprint info (mySurfRes info) t ops[t] (fps[t]'(hSz ▸ ht)))
    (hRead : microReadsInputAddr ops inS.sect.addr m) :
    ∃ (hk : m.task < fps.size),
      ∃ a ∈ fps[m.task].dramAccesses.toList, ∃ nm,
        a.resource = .surface (surfaceIndexOf info inS) nm ∧ a.isWrite = false := by
  unfold microReadsInputAddr at hRead
  cases hOp : ops[m.task]? with
  | none => simp [hOp] at hRead
  | some op =>
    simp only [hOp] at hRead
    have hLt : m.task < ops.size := by
      cases Nat.lt_or_ge m.task ops.size with
      | inl h => exact h
      | inr h =>
        rw [Array.getElem?_eq_none (by omega)] at hOp
        cases hOp
    have hOpEq : ops[m.task] = op := by
      rw [Array.getElem?_eq_getElem hLt] at hOp
      exact Option.some.inj hOp
    have hFpK := hFp m.task hLt
    have hWfK := hWf m.task hLt
    rw [hOpEq] at hFpK hWfK
    refine ⟨hSz ▸ hLt, ?_⟩
    cases m with
    | s1 t =>
      rcases hRead with ⟨sp, hSrc⟩ | ⟨sp, hKern⟩
      · cases op with
        | oneSrc _ _ _ src _ _ _ _ =>
          simp only [opSrc1Target] at hSrc
          have hCov := hFpK.2.1 (by rw [hSrc]; intro hc; cases hc)
          rw [hSrc] at hCov; exact dramCovered_inputSurf_access hCov
        | twoSrc _ _ _ _ _ _ _ _ _ src1 _ _ _ _ _ _ =>
          simp only [opSrc1Target] at hSrc
          have hCov := hFpK.2.1 (by rw [hSrc]; intro hc; cases hc)
          rw [hSrc] at hCov; exact dramCovered_inputSurf_access hCov
        | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ src _ _ _ =>
          simp only [opSrc1Target] at hSrc
          have hCov := hFpK.2.1 (by rw [hSrc]; intro hc; cases hc)
          rw [hSrc] at hCov; exact dramCovered_inputSurf_access hCov
        | pePool _ _ _ _ _ _ _ _ _ _ _ _ _ src _ _ _ =>
          simp only [opSrc1Target] at hSrc
          have hCov := hFpK.2.1 (by rw [hSrc]; intro hc; cases hc)
          rw [hSrc] at hCov; exact dramCovered_inputSurf_access hCov
        | nePool _ _ _ _ _ _ _ _ _ _ _ _ _ src _ _ _ =>
          simp only [opSrc1Target] at hSrc
          have hCov := hFpK.2.1 (by rw [hSrc]; intro hc; cases hc)
          rw [hSrc] at hCov; exact dramCovered_inputSurf_access hCov
        | peReduce _ _ _ _ _ _ src _ _ _ =>
          simp only [opSrc1Target] at hSrc
          have hCov := hFpK.2.1 (by rw [hSrc]; intro hc; cases hc)
          rw [hSrc] at hCov; exact dramCovered_inputSurf_access hCov
        | neChannelReduce _ _ _ _ src _ _ _ =>
          simp only [opSrc1Target] at hSrc
          have hCov := hFpK.2.1 (by rw [hSrc]; intro hc; cases hc)
          rw [hSrc] at hCov; exact dramCovered_inputSurf_access hCov
        | neView _ _ _ _ _ src _ _ _ =>
          simp only [opSrc1Target] at hSrc
          have hCov := hFpK.2.1 (by rw [hSrc]; intro hc; cases hc)
          rw [hSrc] at hCov; exact dramCovered_inputSurf_access hCov
        | neMatmul _ _ _ _ _ _ src _ _ _ =>
          simp only [opSrc1Target] at hSrc
          have hCov := hFpK.2.2.1 (by rw [hSrc]; intro hc; cases hc)
          rw [hSrc] at hCov; exact dramCovered_inputSurf_access hCov
      · cases op with
        | neMatmul b m k n _ kern _ _ _ _ =>
          simp only [opKernTarget?, Option.some.injEq] at hKern
          have hCov := hFpK.1 0 hWfK.1 0 hWfK.2.1 0 hWfK.2.2.1
          rw [hKern] at hCov; exact dramCovered_inputSurf_access hCov
        | _ =>
          simp [opKernTarget?] at hKern
    | s2 t =>
      rcases hRead with ⟨sp, hSrc2⟩
      cases op with
      | twoSrc _ _ _ _ _ _ _ _ _ _ src2 _ _ _ _ _ =>
        simp only [opSrc2Target?, Option.some.injEq] at hSrc2
        have hCov := hFpK.2.2.2.2.1 (by rw [hSrc2]; intro hc; cases hc)
        rw [hSrc2] at hCov; exact dramCovered_inputSurf_access hCov
      | _ =>
        simp [opSrc2Target?] at hSrc2
    | c _ => exact False.elim hRead
    | r _ => exact False.elim hRead

private theorem taskOp_writeOutput_dramAccess
    {info : HwxInfo} {ops : Array DecodedTaskOp} {fps : Array VerifiedTaskFootprint}
    {out0 : ValidatedSurface} {m : MicroOp}
    (hSz : ops.size = fps.size)
    (hWf : ∀ t (ht : t < ops.size), DecodedTaskOpWf ops[t])
    (hFp : ∀ t (ht : t < ops.size), TaskOpWithinFootprint info (mySurfRes info) t ops[t] (fps[t]'(hSz ▸ ht)))
    (hWrite : microWritesOutputAddr ops out0.sect.addr m) :
    ∃ (hi : m.task < fps.size), m = .r m.task ∧
      ∃ b ∈ fps[m.task].dramAccesses.toList, ∃ nm,
        b.resource = .surface (surfaceIndexOf info out0) nm ∧ b.isWrite = true := by
  unfold microWritesOutputAddr at hWrite
  cases hOp : ops[m.task]? with
  | none => simp [hOp] at hWrite
  | some op =>
    simp only [hOp] at hWrite
    have hLt : m.task < ops.size := by
      cases Nat.lt_or_ge m.task ops.size with
      | inl h => exact h
      | inr h =>
        rw [Array.getElem?_eq_none (by omega)] at hOp
        cases hOp
    have hOpEq : ops[m.task] = op := by
      rw [Array.getElem?_eq_getElem hLt] at hOp
      exact Option.some.inj hOp
    have hFpI := hFp m.task hLt
    have hWfI := hWf m.task hLt
    rw [hOpEq] at hFpI hWfI
    cases m with
    | r t =>
      rcases hWrite with ⟨sp, hDst⟩
      refine ⟨hSz ▸ hLt, rfl, ?_⟩
      cases op with
      | oneSrc _ _ _ _ dst _ _ _ =>
        simp only [opDstTarget] at hDst
        have hCov := hFpI.2.2.2.2.1 (by rw [hDst]; intro hc; cases hc)
        rw [hDst] at hCov; exact dramCovered_outputSurf_access hCov
      | twoSrc _ _ _ _ _ _ _ _ _ _ _ dst _ _ _ _ =>
        simp only [opDstTarget] at hDst
        have hCov := hFpI.2.2.2.2.2.2.2.1 (by rw [hDst]; intro hc; cases hc)
        rw [hDst] at hCov; exact dramCovered_outputSurf_access hCov
      | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst _ _ =>
        simp only [opDstTarget] at hDst
        have hCov := hFpI.2.2.2.2.1 (by rw [hDst]; intro hc; cases hc)
        rw [hDst] at hCov; exact dramCovered_outputSurf_access hCov
      | pePool _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst _ _ =>
        simp only [opDstTarget] at hDst
        have hCov := hFpI.2.2.2.2.1 (by rw [hDst]; intro hc; cases hc)
        rw [hDst] at hCov; exact dramCovered_outputSurf_access hCov
      | nePool _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst _ _ =>
        simp only [opDstTarget] at hDst
        have hCov := hFpI.2.2.2.2.1 (by rw [hDst]; intro hc; cases hc)
        rw [hDst] at hCov; exact dramCovered_outputSurf_access hCov
      | peReduce _ _ _ _ _ _ _ dst _ _ =>
        simp only [opDstTarget] at hDst
        have hCov := hFpI.2.2.2.2.1 (by rw [hDst]; intro hc; cases hc)
        rw [hDst] at hCov; exact dramCovered_outputSurf_access hCov
      | neChannelReduce _ _ _ _ _ dst _ _ =>
        simp only [opDstTarget] at hDst
        have hCov := hFpI.2.2.2.2.1 (by rw [hDst]; intro hc; cases hc)
        rw [hDst] at hCov; exact dramCovered_outputSurf_access hCov
      | neView _ _ _ _ _ _ dst _ _ =>
        simp only [opDstTarget] at hDst
        have hCov := hFpI.2.2.2.2.1 (by rw [hDst]; intro hc; cases hc)
        rw [hDst] at hCov; exact dramCovered_outputSurf_access hCov
      | neMatmul b m k n _ _ _ dst _ _ =>
        simp only [opDstTarget] at hDst
        have hNeL2 : dst.target ≠ .l2 := by rw [hDst]; intro hc; cases hc
        have hBase64 : dst.base % 64 = 0 := hWfI.2.2.2.2.2.2.1.1
        have hIsL2F : dst.isL2 = false := by
          have hRest := hWfI.2.2.2.2.2.2.1.2
          cases hl : dst.isL2 with
          | false => rfl
          | true => simp [hl] at hRest; exact absurd hRest.1 hNeL2
        have hTouch : neMatmulDstTouchesCell dst b m n (dst.base / 2) := by
          unfold neMatmulDstTouchesCell
          simp only [hIsL2F, Bool.false_eq_true, ↓reduceIte]
          have h2Base : 2 * (dst.base / 2) = dst.base := by omega
          rw [h2Base, Nat.sub_self, Nat.zero_div, Nat.zero_mod, Nat.zero_div, Nat.zero_mod]
          have hAlignPos : 0 < alignUp (2 * n) 64 := by
            have := alignUp64_ge_mf (2 * n); have := hWfI.2.2.2.1; omega
          exact ⟨Nat.le_refl _, hWfI.1, hWfI.2.1, hAlignPos⟩
        have hCov := hFpI.2.2.2.2.2.1 hNeL2 (dst.base / 2) hTouch
        rw [hDst] at hCov; exact dramCovered_outputSurf_access hCov
    | s1 _ | s2 _ | c _ => exact False.elim hWrite

/-- Every complete concurrent trace of a donation-validated HWX program executes every read of
    the donated input surface strictly before every write to the aliased output surface. -/
private theorem donated_no_read_after_write
    {info : HwxInfo} {ops : Array DecodedTaskOp} {fps : Array VerifiedTaskFootprint}
    {inS out0 : ValidatedSurface} {tr : List MicroOp} {stEnd : ConcState}
    (hSz : ops.size = fps.size)
    (hWf : ∀ t (ht : t < ops.size), DecodedTaskOpWf ops[t])
    (hFp : ∀ t (ht : t < ops.size), TaskOpWithinFootprint info (mySurfRes info) t ops[t] (fps[t]'(hSz ▸ ht)))
    (hAllHB : ∀ k i (hk : k < fps.size) (hi : i < fps.size),
      (∃ a ∈ fps[k].dramAccesses.toList, ∃ nm,
        a.resource = .surface (surfaceIndexOf info inS) nm ∧ a.isWrite = false) →
      (∃ b ∈ fps[i].dramAccesses.toList, ∃ nm',
        b.resource = .surface (surfaceIndexOf info out0) nm' ∧ b.isWrite = true) →
      k < i ∧ reachB (buildHBReachTables fps).1 k i = true)
    (hTr : ConcTrace fps initConcState tr stEnd) :
    NoReadAfterWrite ops inS.sect.addr out0.sect.addr tr := by
  intro trPre trSuf mW hEq hW mR hInSuf hR
  obtain ⟨hi, hMW, hWriteAcc⟩ := taskOp_writeOutput_dramAccess hSz hWf hFp hW
  obtain ⟨hk, hReadAcc⟩ := taskOp_readInput_dramAccess hSz hWf hFp hR
  have hReach := (hAllHB mR.task mW.task hk hi hReadAcc hWriteAcc).2
  have hHB : HappensBefore fps mR.task mW.task :=
    (Vane.Proofs.buildHBReachTables_hb_iff fps mR.task mW.task hi).mp hReach
  rw [hMW] at hEq
  exact concTrace_hb_all_before_r hTr hHB mR rfl trPre trSuf hEq hInSuf

-- ============================================================================
-- 5. Empty Donations Case (`donations = []`)
-- ============================================================================

theorem syncDonatedInputs_nil (prog : ProgState) :
    syncDonatedInputs [] prog = prog := by
  unfold syncDonatedInputs
  cases prog with
  | mk inputs outputs l2 scratch =>
    simp only [List.find?_nil, ProgState.mk.injEq, and_true]
    apply Array.ext
    · simp
    · intro i hi1 hi2
      simp

private theorem evalMicroTrace_donated_nil (ops : Array DecodedTaskOp) :
    ∀ (tr : List MicroOp) (s : MicroProgState),
      evalMicroTrace (donatedMicroStep ops) tr { base := s, donations := [] } =
        (evalMicroTrace (machineMicroStep ops) tr s).map (fun s' => { base := s', donations := [] })
  | [], s => rfl
  | m :: rest, s => by
    simp only [evalMicroTrace, donatedMicroStep, bind, Except.bind, pure, Except.pure]
    cases hStep : machineMicroStep ops m s with
    | error e => rfl
    | ok s' =>
      cases m <;>
        simpa [syncDonatedInputs_nil] using evalMicroTrace_donated_nil ops rest s'

/-- With an empty donation list, `runProgramConcurrentDonated` is identical to `runProgramConcurrent`. -/
theorem runProgramConcurrentDonated_nil
    (hwx : ByteArray) (info : HwxInfo) (inputs : Array (Machine.Surface UInt16))
    (tr : List MicroOp) :
    runProgramConcurrentDonated hwx info [] inputs tr =
      runProgramConcurrent hwx info inputs tr := by
  unfold runProgramConcurrentDonated runProgramConcurrent
  cases hText : readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat with
  | error e => rfl
  | ok text =>
    dsimp only [bind, Except.bind]
    cases hTasks : decodeTaskStream info.target text with
    | error e => rfl
    | ok tasks =>
      dsimp only [bind, Except.bind]
      split; · rfl
      split; · rfl
      split; · rfl
      split; · rfl
      split; · rfl
      cases hOps : decodeProgramOps hwx info tasks with
      | error e => rfl
      | ok ops =>
        dsimp only [bind, Except.bind, pure, Except.pure]
        simp only [List.find?_nil]
        have hInitOut :
            (Array.ofFn (n := (info.surfaces.filter (·.direction == .output)).size) fun oi =>
              ((info.surfaces.filter (·.direction == .output))[oi],
               Array.replicate ((info.surfaces.filter (·.direction == .output))[oi].span.toNat / 2) (none : Option UInt16))) =
            (info.surfaces.filter (·.direction == .output)).map
              (fun s => (s, Array.replicate (s.span.toNat / 2) none)) := by
          apply Array.ext
          · simp
          · intro i hi1 hi2; simp
        rw [hInitOut, evalMicroTrace_donated_nil]
        cases evalMicroTrace (machineMicroStep ops) tr _ <;> rfl

-- ============================================================================
-- 6. Lockstep Simulation for Single Donation `[(inIdx, 0)]`
-- ============================================================================

/-- Lockstep simulation relation between aliased-BO state `d` and non-donated state `m`
    for a single donation `(inIdx, 0)` where `ins[inIdx]` and `out0` share a mutable buffer
    initialized to `yInit = inputs[inIdx]`. -/
private structure DonSimRel
    (ins : Array ValidatedSurface) (inIdx : Nat) (out0 : ValidatedSurface)
    (yInit : Surface UInt16) (outWritten : Bool) (W : Nat → Prop)
    (d : DonatedMicroState) (m : MicroProgState) : Prop where
  donEq : d.donations = [(inIdx, 0)]
  l2Eq : d.base.prog.l2 = m.prog.l2
  scratchEq : d.base.prog.scratch = m.prog.scratch
  src1Eq : d.base.src1Buf = m.src1Buf
  src2Eq : d.base.src2Buf = m.src2Buf
  resEq : d.base.resBuf = m.resBuf
  inSzM : m.prog.inputs.size = ins.size
  inSzD : d.base.prog.inputs.size = ins.size
  inSurfM : ∀ j (hj : j < ins.size), (m.prog.inputs[j]'(inSzM ▸ hj)).1 = ins[j]
  inSurfD : ∀ j (hj : j < ins.size), (d.base.prog.inputs[j]'(inSzD ▸ hj)).1 = ins[j]
  inAgreeNe : ∀ j (hj : j < ins.size), j ≠ inIdx →
    d.base.prog.inputs[j]'(inSzD ▸ hj) = m.prog.inputs[j]'(inSzM ▸ hj)
  inAgreeBefore : outWritten = false → d.base.prog.inputs = m.prog.inputs
  inInitVal : ∀ (hin : inIdx < ins.size), (m.prog.inputs[inIdx]'(inSzM ▸ hin)).2 = yInit
  outShape : ∃ yD yM,
    d.base.prog.outputs = #[(out0, yD)] ∧
    m.prog.outputs = #[(out0, yM)] ∧
    yD.size = yM.size ∧
    yInit.size ≤ yM.size ∧
    (outWritten = false → yD = yInit) ∧
    (∀ idx, (W idx → yD.getD idx none = yM.getD idx none) ∧
            (¬ W idx → yM.getD idx none = none ∧ yD.getD idx none = yInit.getD idx none))

private theorem array_find?_eq_of_agree_except
    {ins : Array ValidatedSurface} {inIdx : Nat} {a b : Array (ValidatedSurface × Surface UInt16)}
    {addr : UInt64}
    (hin : inIdx < ins.size)
    (hNd : (ins.map (·.sect.addr)).toList.Nodup)
    (hNe : addr ≠ ins[inIdx].sect.addr)
    (haSz : a.size = ins.size) (hbSz : b.size = ins.size)
    (ha1 : ∀ j (hj : j < ins.size), (a[j]'(haSz ▸ hj)).1 = ins[j])
    (hb1 : ∀ j (hj : j < ins.size), (b[j]'(hbSz ▸ hj)).1 = ins[j])
    (hAgree : ∀ j (hj : j < ins.size), j ≠ inIdx → a[j]'(haSz ▸ hj) = b[j]'(hbSz ▸ hj)) :
    a.find? (fun p => p.1.sect.addr == addr) = b.find? (fun p => p.1.sect.addr == addr) := by
  have _ := hNd
  have hList : ∀ (k : Nat) (hk : k ≤ ins.size),
      (a.toList.drop k).find? (fun p => p.1.sect.addr == addr) =
      (b.toList.drop k).find? (fun p => p.1.sect.addr == addr) := by
    intro k hk
    induction hRem : ins.size - k generalizing k with
    | zero =>
      have hkEq : k = ins.size := by omega
      subst hkEq
      have haD : a.toList.drop ins.size = [] := by
        rw [List.drop_eq_nil_iff]; simp [haSz]
      have hbD : b.toList.drop ins.size = [] := by
        rw [List.drop_eq_nil_iff]; simp [hbSz]
      rw [haD, hbD]
    | succ r ih =>
      have hkLt : k < ins.size := by omega
      have haDrop : a.toList.drop k = a[k]'(haSz ▸ hkLt) :: a.toList.drop (k + 1) :=
        List.drop_eq_getElem_cons (by simp [haSz, hkLt])
      have hbDrop : b.toList.drop k = b[k]'(hbSz ▸ hkLt) :: b.toList.drop (k + 1) :=
        List.drop_eq_getElem_cons (by simp [hbSz, hkLt])
      rw [haDrop, hbDrop, List.find?_cons, List.find?_cons]
      have hPredA : ((a[k]'(haSz ▸ hkLt)).1.sect.addr == addr) = (ins[k].sect.addr == addr) := by
        rw [ha1 k hkLt]
      have hPredB : ((b[k]'(hbSz ▸ hkLt)).1.sect.addr == addr) = (ins[k].sect.addr == addr) := by
        rw [hb1 k hkLt]
      rw [hPredA, hPredB]
      by_cases hEq : k = inIdx
      · subst hEq
        have hF : (ins[k].sect.addr == addr) = false := by
          simp [beq_eq_false_iff_ne, Ne.symm hNe]
        rw [hF]
        exact ih (k + 1) (by omega) (by omega)
      · cases hP : (ins[k].sect.addr == addr) with
        | true => rw [hAgree k hkLt hEq]
        | false => exact ih (k + 1) (by omega) (by omega)
  have h0 := hList 0 (Nat.zero_le _)
  simp only [List.drop_zero] at h0
  rw [← Array.find?_toList, ← Array.find?_toList]
  exact h0

private theorem donSim_readBuf_eq
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit : Surface UInt16} {outWritten : Bool} {W : Nat → Prop}
    {d : DonatedMicroState} {m : MicroProgState} {tgt : MemTarget}
    (hin : inIdx < ins.size)
    (hNd : (ins.map (·.sect.addr)).toList.Nodup)
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W d m)
    (hNotOut : ∀ a sp, tgt ≠ .outputSurf a sp)
    (hGuard : outWritten = true → ∀ sp, tgt ≠ .inputSurf ins[inIdx].sect.addr sp) :
    d.base.prog.readBuf tgt = m.prog.readBuf tgt := by
  cases tgt with
  | l2 => simp [ProgState.readBuf, hSim.l2Eq]
  | scratch _ => simp [ProgState.readBuf, hSim.scratchEq]
  | outputSurf a sp => exact False.elim (hNotOut a sp rfl)
  | inputSurf addr sp =>
    simp only [ProgState.readBuf]
    cases hW : outWritten with
    | false => rw [hSim.inAgreeBefore hW]
    | true =>
      have hNe : addr ≠ ins[inIdx].sect.addr := fun hc => hGuard hW sp (by rw [hc])
      rw [array_find?_eq_of_agree_except hin hNd hNe hSim.inSzD hSim.inSzM
            hSim.inSurfD hSim.inSurfM hSim.inAgreeNe]

private theorem syncDonatedInputs_single_props
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yD : Surface UInt16} {prog : ProgState}
    (hin : inIdx < ins.size)
    (hSz : prog.inputs.size = ins.size)
    (hOut : prog.outputs = #[(out0, yD)]) :
    let prog' := syncDonatedInputs [(inIdx, 0)] prog
    prog'.outputs = prog.outputs ∧
    prog'.l2 = prog.l2 ∧
    prog'.scratch = prog.scratch ∧
    prog'.inputs.size = ins.size ∧
    (∀ j (hj : j < ins.size), (prog'.inputs[j]'(by simp [prog', syncDonatedInputs, hSz]; exact hj)).1 =
      (prog.inputs[j]'(hSz ▸ hj)).1) ∧
    (∀ j (hj : j < ins.size), j ≠ inIdx →
      prog'.inputs[j]'(by simp [prog', syncDonatedInputs, hSz]; exact hj) = prog.inputs[j]'(hSz ▸ hj)) ∧
    (prog'.inputs[inIdx]'(by simp [prog', syncDonatedInputs, hSz]; exact hin) =
      ((prog.inputs[inIdx]'(hSz ▸ hin)).1, yD)) := by
  have hOutSz : prog.outputs.size = 1 := by simp [hOut]
  refine ⟨rfl, rfl, rfl, by simp [syncDonatedInputs, hSz], ?_, ?_, ?_⟩
  · intro j hj
    simp only [syncDonatedInputs, Array.getElem_ofFn, List.find?_cons, List.find?_nil, hOutSz]
    by_cases hEq : inIdx == j
    · simp [hEq]
    · simp [hEq]
  · intro j hj hNe
    simp [syncDonatedInputs, hOutSz, Ne.symm hNe]
  · simp [syncDonatedInputs, hOut]

private theorem syncDonatedInputs_single_noop
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit : Surface UInt16} {prog : ProgState}
    (hin : inIdx < ins.size)
    (hSz : prog.inputs.size = ins.size)
    (hOut : prog.outputs = #[(out0, yInit)])
    (hInVal : (prog.inputs[inIdx]'(hSz ▸ hin)).2 = yInit) :
    syncDonatedInputs [(inIdx, 0)] prog = prog := by
  have hP := syncDonatedInputs_single_props hin hSz hOut
  cases prog with
  | mk inputs outputs l2 scratch =>
    unfold syncDonatedInputs
    dsimp only
    congr 1
    apply Array.ext
    · simp
    · intro j hj1 hj2
      have hj : j < ins.size := by simp [hSz] at hj1; exact hj1
      by_cases hEq : j = inIdx
      · subst hEq
        have hAt := hP.2.2.2.2.2.2
        dsimp only [syncDonatedInputs] at hAt
        exact hAt.trans (Prod.ext rfl hInVal.symm)
      · exact hP.2.2.2.2.2.1 j hj hEq

private theorem writeRegion_donSim_step
    {yD yM yInit : Surface UInt16} {p : MemPort} {c h w ext : Nat}
    {outVal : Nat → Nat → Nat → Option UInt16} {W : Nat → Prop}
    (hSzEq : yD.size = yM.size)
    (hInitLe : yInit.size ≤ yM.size)
    (hCells : ∀ idx, (W idx → yD.getD idx none = yM.getD idx none) ∧
                     (¬ W idx → yM.getD idx none = none ∧ yD.getD idx none = yInit.getD idx none)) :
    let yD' := writeRegion yD p c h w ext outVal
    let yM' := writeRegion yM p c h w ext outVal
    let W' : Nat → Prop := fun idx =>
      W idx ∨ (p.coordOf c h w (2 * idx)).isSome = true ∨ p.inWrittenRow c h w ext (2 * idx) = true
    yD'.size = yM'.size ∧
    yInit.size ≤ yM'.size ∧
    (∀ idx, (W' idx → yD'.getD idx none = yM'.getD idx none) ∧
            (¬ W' idx → yM'.getD idx none = none ∧ yD'.getD idx none = yInit.getD idx none)) := by
  dsimp only
  have hSz' : (writeRegion yD p c h w ext outVal).size = (writeRegion yM p c h w ext outVal).size := by
    simp [writeRegion, hSzEq]
  have hLe' : yInit.size ≤ (writeRegion yM p c h w ext outVal).size := by
    simp [writeRegion]; omega
  refine ⟨hSz', hLe', fun idx => ?_⟩
  have hDGet : (writeRegion yD p c h w ext outVal).getD idx none =
      if idx < max yM.size ((p.base + ext) / 2) then
        match p.coordOf c h w (2 * idx) with
        | some (ch, y, x) => outVal ch y x
        | none => if p.inWrittenRow c h w ext (2 * idx) then none else yD.getD idx none
      else none := by
    unfold writeRegion
    rw [hSzEq]
    by_cases hlt : idx < max yM.size ((p.base + ext) / 2)
    · simp [Array.getD, hlt]; rfl
    · simp [Array.getD, hlt]
  have hMGet : (writeRegion yM p c h w ext outVal).getD idx none =
      if idx < max yM.size ((p.base + ext) / 2) then
        match p.coordOf c h w (2 * idx) with
        | some (ch, y, x) => outVal ch y x
        | none => if p.inWrittenRow c h w ext (2 * idx) then none else yM.getD idx none
      else none := by
    unfold writeRegion
    by_cases hlt : idx < max yM.size ((p.base + ext) / 2)
    · simp [Array.getD, hlt]; rfl
    · simp [Array.getD, hlt]
  rw [hDGet, hMGet]
  constructor
  · intro hW'
    by_cases hlt : idx < max yM.size ((p.base + ext) / 2)
    · simp only [hlt, ↓reduceIte]
      cases hc : p.coordOf c h w (2 * idx) with
      | some coord => rfl
      | none =>
        cases hr : p.inWrittenRow c h w ext (2 * idx) with
        | true => rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rcases hW' with hW | hSome | hRow
          · exact (hCells idx).1 hW
          · simp [hc] at hSome
          · simp [hr] at hRow
    · simp [hlt]
  · intro hNotW'
    have hNotW : ¬ W idx := fun h => hNotW' (Or.inl h)
    have hCoordNone : p.coordOf c h w (2 * idx) = none := by
      cases hc : p.coordOf c h w (2 * idx) with
      | none => rfl
      | some _ => exact False.elim (hNotW' (Or.inr (Or.inl (by simp [hc]))))
    have hRowFalse : p.inWrittenRow c h w ext (2 * idx) = false := by
      cases hr : p.inWrittenRow c h w ext (2 * idx) with
      | false => rfl
      | true => exact False.elim (hNotW' (Or.inr (Or.inr hr)))
    by_cases hlt : idx < max yM.size ((p.base + ext) / 2)
    · simp only [hlt, ↓reduceIte, hCoordNone, hRowFalse, Bool.false_eq_true]
      exact (hCells idx).2 hNotW
    · simp only [hlt, ↓reduceIte]
      have hGeInit : yInit.size ≤ idx := by omega
      have hInitNone : yInit.getD idx none = none := by
        simp [Array.getD, show ¬(idx < yInit.size) by omega]
      exact ⟨trivial, hInitNone.symm⟩

/-- Helper for `.r t` step on non-L2 target `dst.target` (shared across all 5 `DecodedTaskOp` kinds). -/
private theorem donSim_r_step
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit : Surface UInt16} {outWritten : Bool} {W : Nat → Prop}
    {d : DonatedMicroState} {m : MicroProgState}
    {t c h w : Nat} {dst : MemRegion} {Q : Prop}
    (hin : inIdx < ins.size)
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W d m)
    (hQ : (∃ sp, dst.target = .outputSurf out0.sect.addr sp) → Q) :
    let stepM : Except String MicroProgState :=
      match dst.target with
      | .l2 => .ok m
      | tgt =>
        match m.resBuf t with
        | none => .error microOpErr
        | some outVal =>
          match m.prog.writeBuf tgt dst.port c h w outVal with
          | .error _ => .error microOpErr
          | .ok prog' => .ok { m with prog := prog' }
    let stepD : Except String DonatedMicroState :=
      (match dst.target with
        | .l2 => .ok d.base
        | tgt =>
          match d.base.resBuf t with
          | none => .error microOpErr
          | some outVal =>
            match d.base.prog.writeBuf tgt dst.port c h w outVal with
            | .error _ => .error microOpErr
            | .ok prog' => .ok { d.base with prog := prog' }) >>= fun base' =>
      pure { d with base := { base' with prog := syncDonatedInputs d.donations base'.prog } }
    match stepM with
    | .error e => stepD = .error e
    | .ok m' =>
      ∃ d' outWritten' W',
        stepD = .ok d' ∧
        DonSimRel ins inIdx out0 yInit outWritten' W' d' m' ∧
        (outWritten' = true → outWritten = true ∨ Q) := by
  dsimp only
  obtain ⟨yD, yM, hOutD, hOutM, hYSz, hYInitLe, hYBefore, hYCells⟩ := hSim.outShape
  cases hTgt : dst.target with
  | l2 =>
    simp only [bind, Except.bind, pure, Except.pure, hSim.donEq]
    refine ⟨_, outWritten, W, rfl, ?_, fun h => Or.inl h⟩
    have hSP := syncDonatedInputs_single_props hin hSim.inSzD hOutD
    refine
      { donEq := rfl
        l2Eq := hSP.2.1.trans hSim.l2Eq
        scratchEq := hSP.2.2.1.trans hSim.scratchEq
        src1Eq := hSim.src1Eq
        src2Eq := hSim.src2Eq
        resEq := hSim.resEq
        inSzM := hSim.inSzM
        inSzD := hSP.2.2.2.1
        inSurfM := hSim.inSurfM
        inSurfD := fun j hj => (hSP.2.2.2.2.1 j hj).trans (hSim.inSurfD j hj)
        inAgreeNe := fun j hj hne => (hSP.2.2.2.2.2.1 j hj hne).trans (hSim.inAgreeNe j hj hne)
        inAgreeBefore := fun hF => by
          have hYDInit : yD = yInit := hYBefore hF
          have hInEq : d.base.prog.inputs = m.prog.inputs := hSim.inAgreeBefore hF
          have hNoop : syncDonatedInputs [(inIdx, 0)] d.base.prog = d.base.prog :=
            syncDonatedInputs_single_noop hin hSim.inSzD (hYDInit ▸ hOutD)
              (by simp only [hInEq]; exact hSim.inInitVal hin)
          rw [hNoop]; exact hInEq
        inInitVal := hSim.inInitVal
        outShape := ⟨yD, yM, hSP.1.trans hOutD, hOutM, hYSz, hYInitLe, hYBefore, hYCells⟩ }
  | inputSurf _ _ =>
    rw [hSim.resEq]
    cases m.resBuf t with
    | none => rfl
    | some _ => simp [ProgState.writeBuf, bind, Except.bind]
  | scratch _ =>
    rw [hSim.resEq]
    cases m.resBuf t with
    | none => rfl
    | some outVal =>
      simp only [ProgState.writeBuf, bind, Except.bind, pure, Except.pure, hSim.donEq, hSim.scratchEq]
      refine ⟨_, outWritten, W, rfl, ?_, fun h => Or.inl h⟩
      let progD1 : ProgState := { d.base.prog with
        scratch := writeRegion m.prog.scratch dst.port c h w (dst.port.extent c h w) outVal }
      have hSP := syncDonatedInputs_single_props (prog := progD1) hin hSim.inSzD hOutD
      refine
        { donEq := rfl
          l2Eq := hSP.2.1.trans hSim.l2Eq
          scratchEq := hSP.2.2.1
          src1Eq := hSim.src1Eq
          src2Eq := hSim.src2Eq
          resEq := rfl
          inSzM := hSim.inSzM
          inSzD := hSP.2.2.2.1
          inSurfM := hSim.inSurfM
          inSurfD := fun j hj => (hSP.2.2.2.2.1 j hj).trans (hSim.inSurfD j hj)
          inAgreeNe := fun j hj hne => (hSP.2.2.2.2.2.1 j hj hne).trans (hSim.inAgreeNe j hj hne)
          inAgreeBefore := fun hF => by
            have hYDInit : yD = yInit := hYBefore hF
            have hInEq : d.base.prog.inputs = m.prog.inputs := hSim.inAgreeBefore hF
            have hNoop : syncDonatedInputs [(inIdx, 0)] progD1 = progD1 :=
              syncDonatedInputs_single_noop (prog := progD1) hin hSim.inSzD (hYDInit ▸ hOutD)
                (by simp only [progD1, hInEq]; exact hSim.inInitVal hin)
            rw [hNoop]; exact hInEq
          inInitVal := hSim.inInitVal
          outShape := ⟨yD, yM, hSP.1.trans hOutD, hOutM, hYSz, hYInitLe, hYBefore, hYCells⟩ }
  | outputSurf addr sp =>
    rw [hSim.resEq]
    cases m.resBuf t with
    | none => rfl
    | some outVal =>
      simp only [ProgState.writeBuf, hOutD, hOutM]
      have hAnyM : (#[(out0, yM)].any fun q => q.1.sect.addr == addr) = (out0.sect.addr == addr) := by
        simp
      have hAnyD : (#[(out0, yD)].any fun q => q.1.sect.addr == addr) = (out0.sect.addr == addr) := by
        simp
      rw [hAnyM, hAnyD]
      by_cases hAddr : (out0.sect.addr == addr) = true
      · simp only [hAddr, ↓reduceIte, bind, Except.bind, pure, Except.pure, hSim.donEq]
        have hAddrEq : addr = out0.sect.addr := (beq_iff_eq.mp hAddr).symm
        have hMapM : (#[(out0, yM)].map fun q =>
            if (q.1.sect.addr == addr) = true then
              (q.1, writeRegion q.2 dst.port c h w (dst.port.extent c h w) outVal)
            else q) = #[(out0, writeRegion yM dst.port c h w (dst.port.extent c h w) outVal)] := by
          apply Array.ext
          · simp
          · intro i hi1 hi2
            have hi0 : i = 0 := by simp at hi1; omega
            subst hi0; simp [hAddrEq]
        have hMapD : (#[(out0, yD)].map fun q =>
            if (q.1.sect.addr == addr) = true then
              (q.1, writeRegion q.2 dst.port c h w (dst.port.extent c h w) outVal)
            else q) = #[(out0, writeRegion yD dst.port c h w (dst.port.extent c h w) outVal)] := by
          apply Array.ext
          · simp
          · intro i hi1 hi2
            have hi0 : i = 0 := by simp at hi1; omega
            subst hi0; simp [hAddrEq]
        let yD' := writeRegion yD dst.port c h w (dst.port.extent c h w) outVal
        let yM' := writeRegion yM dst.port c h w (dst.port.extent c h w) outVal
        let W' : Nat → Prop := fun idx =>
          W idx ∨ (dst.port.coordOf c h w (2 * idx)).isSome = true ∨
            dst.port.inWrittenRow c h w (dst.port.extent c h w) (2 * idx) = true
        have hWR := writeRegion_donSim_step (p := dst.port) (c := c) (h := h) (w := w)
          (ext := dst.port.extent c h w) (outVal := outVal) hYSz hYInitLe hYCells
        let progD1 : ProgState := { d.base.prog with outputs := #[(out0, yD')] }
        have hSP := syncDonatedInputs_single_props (prog := progD1) hin hSim.inSzD rfl
        refine ⟨_, true, W', rfl, ?_, fun _ => Or.inr (hQ ⟨sp, hAddrEq ▸ hTgt⟩)⟩
        rw [hMapD, hMapM]
        refine
          { donEq := rfl
            l2Eq := hSP.2.1.trans hSim.l2Eq
            scratchEq := hSP.2.2.1.trans hSim.scratchEq
            src1Eq := hSim.src1Eq
            src2Eq := hSim.src2Eq
            resEq := rfl
            inSzM := hSim.inSzM
            inSzD := hSP.2.2.2.1
            inSurfM := hSim.inSurfM
            inSurfD := fun j hj => (hSP.2.2.2.2.1 j hj).trans (hSim.inSurfD j hj)
            inAgreeNe := fun j hj hne => (hSP.2.2.2.2.2.1 j hj hne).trans (hSim.inAgreeNe j hj hne)
            inAgreeBefore := fun hF => by cases hF
            inInitVal := hSim.inInitVal
            outShape := ⟨yD', yM', hSP.1, rfl, hWR.1, hWR.2.1, (fun hF => by cases hF), hWR.2.2⟩ }
      · simp only [hAddr, bind, Except.bind]; rfl

private theorem writePeRedDstRegion_donSim_step
    {yD yM yInit : Surface UInt16} {p : PeRedDstPort} {sN sC ext : Nat}
    {outVal : Nat → Nat → Option UInt16} {W : Nat → Prop}
    (hSzEq : yD.size = yM.size)
    (hInitLe : yInit.size ≤ yM.size)
    (hCells : ∀ idx, (W idx → yD.getD idx none = yM.getD idx none) ∧
                     (¬ W idx → yM.getD idx none = none ∧ yD.getD idx none = yInit.getD idx none)) :
    let yD' := writePeRedDstRegion yD p sN sC ext outVal
    let yM' := writePeRedDstRegion yM p sN sC ext outVal
    let W' : Nat → Prop := fun idx =>
      W idx ∨ (p.coordOf sN sC (2 * idx)).isSome = true ∨ p.inWrittenRow sN sC (2 * idx) = true
    yD'.size = yM'.size ∧
    yInit.size ≤ yM'.size ∧
    (∀ idx, (W' idx → yD'.getD idx none = yM'.getD idx none) ∧
            (¬ W' idx → yM'.getD idx none = none ∧ yD'.getD idx none = yInit.getD idx none)) := by
  dsimp only
  have hSz' : (writePeRedDstRegion yD p sN sC ext outVal).size = (writePeRedDstRegion yM p sN sC ext outVal).size := by
    simp [writePeRedDstRegion, hSzEq]
  have hLe' : yInit.size ≤ (writePeRedDstRegion yM p sN sC ext outVal).size := by
    simp [writePeRedDstRegion]; omega
  refine ⟨hSz', hLe', fun idx => ?_⟩
  have hDGet : (writePeRedDstRegion yD p sN sC ext outVal).getD idx none =
      if idx < max yM.size ((p.base + ext) / 2) then
        match p.coordOf sN sC (2 * idx) with
        | some (n, c) => outVal n c
        | none => if p.inWrittenRow sN sC (2 * idx) then none else yD.getD idx none
      else none := by
    unfold writePeRedDstRegion; rw [hSzEq]
    by_cases hlt : idx < max yM.size ((p.base + ext) / 2)
    · simp [Array.getD, hlt]; rfl
    · simp [Array.getD, hlt]
  have hMGet : (writePeRedDstRegion yM p sN sC ext outVal).getD idx none =
      if idx < max yM.size ((p.base + ext) / 2) then
        match p.coordOf sN sC (2 * idx) with
        | some (n, c) => outVal n c
        | none => if p.inWrittenRow sN sC (2 * idx) then none else yM.getD idx none
      else none := by
    unfold writePeRedDstRegion
    by_cases hlt : idx < max yM.size ((p.base + ext) / 2)
    · simp [Array.getD, hlt]; rfl
    · simp [Array.getD, hlt]
  rw [hDGet, hMGet]
  constructor
  · intro hW'
    by_cases hlt : idx < max yM.size ((p.base + ext) / 2)
    · simp only [hlt, ↓reduceIte]
      cases hc : p.coordOf sN sC (2 * idx) with
      | some coord => rfl
      | none =>
        cases hr : p.inWrittenRow sN sC (2 * idx) with
        | true => rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rcases hW' with hW | hSome | hRow
          · exact (hCells idx).1 hW
          · simp [hc] at hSome
          · simp [hr] at hRow
    · simp [hlt]
  · intro hNotW'
    have hNotW : ¬ W idx := fun h => hNotW' (Or.inl h)
    have hCoordNone : p.coordOf sN sC (2 * idx) = none := by
      cases hc : p.coordOf sN sC (2 * idx) with
      | none => rfl
      | some _ => exact False.elim (hNotW' (Or.inr (Or.inl (by simp [hc]))))
    have hRowFalse : p.inWrittenRow sN sC (2 * idx) = false := by
      cases hr : p.inWrittenRow sN sC (2 * idx) with
      | false => rfl
      | true => exact False.elim (hNotW' (Or.inr (Or.inr hr)))
    by_cases hlt : idx < max yM.size ((p.base + ext) / 2)
    · simp only [hlt, ↓reduceIte, hCoordNone, hRowFalse, Bool.false_eq_true]
      exact (hCells idx).2 hNotW
    · simp only [hlt, ↓reduceIte]
      have hInitNone : yInit.getD idx none = none := by
        simp [Array.getD, show ¬(idx < yInit.size) by omega]
      exact ⟨trivial, hInitNone.symm⟩

private theorem donSim_r_peRed_step
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit : Surface UInt16} {outWritten : Bool} {W : Nat → Prop}
    {d : DonatedMicroState} {m : MicroProgState}
    {t sN sC : Nat} {dst : PeRedDstPort} {Q : Prop}
    (hin : inIdx < ins.size)
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W d m)
    (hQ : (∃ sp, dst.target = .outputSurf out0.sect.addr sp) → Q) :
    let stepM : Except String MicroProgState :=
      match dst.target with
      | .l2 => .ok m
      | _ =>
        match m.resBuf t with
        | none => .error microOpErr
        | some outVal3 =>
          match m.prog.writePeRedBuf dst sN sC (fun n c => outVal3 n c 0) with
          | .error _ => .error microOpErr
          | .ok prog' => .ok { m with prog := prog' }
    let stepD : Except String DonatedMicroState :=
      (match dst.target with
        | .l2 => .ok d.base
        | _ =>
          match d.base.resBuf t with
          | none => .error microOpErr
          | some outVal3 =>
            match d.base.prog.writePeRedBuf dst sN sC (fun n c => outVal3 n c 0) with
            | .error _ => .error microOpErr
            | .ok prog' => .ok { d.base with prog := prog' }) >>= fun base' =>
      pure { d with base := { base' with prog := syncDonatedInputs d.donations base'.prog } }
    match stepM with
    | .error e => stepD = .error e
    | .ok m' =>
      ∃ d' outWritten' W',
        stepD = .ok d' ∧
        DonSimRel ins inIdx out0 yInit outWritten' W' d' m' ∧
        (outWritten' = true → outWritten = true ∨ Q) := by
  dsimp only
  obtain ⟨yD, yM, hOutD, hOutM, hYSz, hYInitLe, hYBefore, hYCells⟩ := hSim.outShape
  cases hTgt : dst.target with
  | l2 =>
    simp only [bind, Except.bind, pure, Except.pure, hSim.donEq]
    refine ⟨_, outWritten, W, rfl, ?_, fun h => Or.inl h⟩
    have hSP := syncDonatedInputs_single_props hin hSim.inSzD hOutD
    refine
      { donEq := rfl
        l2Eq := hSP.2.1.trans hSim.l2Eq
        scratchEq := hSP.2.2.1.trans hSim.scratchEq
        src1Eq := hSim.src1Eq
        src2Eq := hSim.src2Eq
        resEq := hSim.resEq
        inSzM := hSim.inSzM
        inSzD := hSP.2.2.2.1
        inSurfM := hSim.inSurfM
        inSurfD := fun j hj => (hSP.2.2.2.2.1 j hj).trans (hSim.inSurfD j hj)
        inAgreeNe := fun j hj hne => (hSP.2.2.2.2.2.1 j hj hne).trans (hSim.inAgreeNe j hj hne)
        inAgreeBefore := fun hF => by
          have hYDInit : yD = yInit := hYBefore hF
          have hInEq : d.base.prog.inputs = m.prog.inputs := hSim.inAgreeBefore hF
          have hNoop : syncDonatedInputs [(inIdx, 0)] d.base.prog = d.base.prog :=
            syncDonatedInputs_single_noop hin hSim.inSzD (hYDInit ▸ hOutD)
              (by simp only [hInEq]; exact hSim.inInitVal hin)
          rw [hNoop]; exact hInEq
        inInitVal := hSim.inInitVal
        outShape := ⟨yD, yM, hSP.1.trans hOutD, hOutM, hYSz, hYInitLe, hYBefore, hYCells⟩ }
  | inputSurf _ _ =>
    rw [hSim.resEq]
    cases m.resBuf t with
    | none => rfl
    | some _ => simp [ProgState.writePeRedBuf, hTgt, bind, Except.bind]
  | scratch _ =>
    rw [hSim.resEq]
    cases m.resBuf t with
    | none => rfl
    | some outVal3 =>
      simp only [ProgState.writePeRedBuf, hTgt, bind, Except.bind, pure, Except.pure, hSim.donEq, hSim.scratchEq]
      refine ⟨_, outWritten, W, rfl, ?_, fun h => Or.inl h⟩
      let progD1 : ProgState := { d.base.prog with
        scratch := writePeRedDstRegion m.prog.scratch dst sN sC (dst.extent sN sC) (fun n c => outVal3 n c 0) }
      have hSP := syncDonatedInputs_single_props (prog := progD1) hin hSim.inSzD hOutD
      refine
        { donEq := rfl
          l2Eq := hSP.2.1.trans hSim.l2Eq
          scratchEq := hSP.2.2.1
          src1Eq := hSim.src1Eq
          src2Eq := hSim.src2Eq
          resEq := rfl
          inSzM := hSim.inSzM
          inSzD := hSP.2.2.2.1
          inSurfM := hSim.inSurfM
          inSurfD := fun j hj => (hSP.2.2.2.2.1 j hj).trans (hSim.inSurfD j hj)
          inAgreeNe := fun j hj hne => (hSP.2.2.2.2.2.1 j hj hne).trans (hSim.inAgreeNe j hj hne)
          inAgreeBefore := fun hF => by
            have hYDInit : yD = yInit := hYBefore hF
            have hInEq : d.base.prog.inputs = m.prog.inputs := hSim.inAgreeBefore hF
            have hNoop : syncDonatedInputs [(inIdx, 0)] progD1 = progD1 :=
              syncDonatedInputs_single_noop (prog := progD1) hin hSim.inSzD (hYDInit ▸ hOutD)
                (by simp only [progD1, hInEq]; exact hSim.inInitVal hin)
            rw [hNoop]; exact hInEq
          inInitVal := hSim.inInitVal
          outShape := ⟨yD, yM, hSP.1.trans hOutD, hOutM, hYSz, hYInitLe, hYBefore, hYCells⟩ }
  | outputSurf addr sp =>
    rw [hSim.resEq]
    cases m.resBuf t with
    | none => rfl
    | some outVal3 =>
      simp only [ProgState.writePeRedBuf, hTgt, hOutD, hOutM]
      have hAnyM : (#[(out0, yM)].any fun q => q.1.sect.addr == addr) = (out0.sect.addr == addr) := by simp
      have hAnyD : (#[(out0, yD)].any fun q => q.1.sect.addr == addr) = (out0.sect.addr == addr) := by simp
      rw [hAnyM, hAnyD]
      by_cases hAddr : (out0.sect.addr == addr) = true
      · simp only [hAddr, ↓reduceIte, bind, Except.bind, pure, Except.pure, hSim.donEq]
        have hAddrEq : addr = out0.sect.addr := (beq_iff_eq.mp hAddr).symm
        have hMapM : (#[(out0, yM)].map fun q =>
            if (q.1.sect.addr == addr) = true then
              (q.1, writePeRedDstRegion q.2 dst sN sC (dst.extent sN sC) (fun n c => outVal3 n c 0))
            else q) = #[(out0, writePeRedDstRegion yM dst sN sC (dst.extent sN sC) (fun n c => outVal3 n c 0))] := by
          apply Array.ext
          · simp
          · intro i hi1 hi2
            have hi0 : i = 0 := by simp at hi1; omega
            subst hi0; simp [hAddrEq]
        have hMapD : (#[(out0, yD)].map fun q =>
            if (q.1.sect.addr == addr) = true then
              (q.1, writePeRedDstRegion q.2 dst sN sC (dst.extent sN sC) (fun n c => outVal3 n c 0))
            else q) = #[(out0, writePeRedDstRegion yD dst sN sC (dst.extent sN sC) (fun n c => outVal3 n c 0))] := by
          apply Array.ext
          · simp
          · intro i hi1 hi2
            have hi0 : i = 0 := by simp at hi1; omega
            subst hi0; simp [hAddrEq]
        let yD' := writePeRedDstRegion yD dst sN sC (dst.extent sN sC) (fun n c => outVal3 n c 0)
        let yM' := writePeRedDstRegion yM dst sN sC (dst.extent sN sC) (fun n c => outVal3 n c 0)
        let W' : Nat → Prop := fun idx =>
          W idx ∨ (dst.coordOf sN sC (2 * idx)).isSome = true ∨ dst.inWrittenRow sN sC (2 * idx) = true
        have hWR := writePeRedDstRegion_donSim_step (p := dst) (sN := sN) (sC := sC)
          (ext := dst.extent sN sC) (outVal := fun n c => outVal3 n c 0) hYSz hYInitLe hYCells
        let progD1 : ProgState := { d.base.prog with outputs := #[(out0, yD')] }
        have hSP := syncDonatedInputs_single_props (prog := progD1) hin hSim.inSzD rfl
        refine ⟨_, true, W', rfl, ?_, fun _ => Or.inr (hQ ⟨sp, hAddrEq ▸ hTgt⟩)⟩
        rw [hMapD, hMapM]
        refine
          { donEq := rfl
            l2Eq := hSP.2.1.trans hSim.l2Eq
            scratchEq := hSP.2.2.1.trans hSim.scratchEq
            src1Eq := hSim.src1Eq
            src2Eq := hSim.src2Eq
            resEq := rfl
            inSzM := hSim.inSzM
            inSzD := hSP.2.2.2.1
            inSurfM := hSim.inSurfM
            inSurfD := fun j hj => (hSP.2.2.2.2.1 j hj).trans (hSim.inSurfD j hj)
            inAgreeNe := fun j hj hne => (hSP.2.2.2.2.2.1 j hj hne).trans (hSim.inAgreeNe j hj hne)
            inAgreeBefore := fun hF => by cases hF
            inInitVal := hSim.inInitVal
            outShape := ⟨yD', yM', hSP.1, rfl, hWR.1, hWR.2.1, (fun hF => by cases hF), hWR.2.2⟩ }
      · simp only [hAddr, bind, Except.bind]; rfl

private theorem writeNeViewDstRegion_donSim_step
    {yD yM yInit : Surface UInt16} {p : NeViewDstPort} {batchN outC h outW ext : Nat}
    {outVal : Nat → Nat → Nat → Nat → Option UInt16} {W : Nat → Prop}
    (hSzEq : yD.size = yM.size)
    (hInitLe : yInit.size ≤ yM.size)
    (hCells : ∀ idx, (W idx → yD.getD idx none = yM.getD idx none) ∧
                     (¬ W idx → yM.getD idx none = none ∧ yD.getD idx none = yInit.getD idx none)) :
    let yD' := writeNeViewDstRegion yD p batchN outC h outW ext outVal
    let yM' := writeNeViewDstRegion yM p batchN outC h outW ext outVal
    let W' : Nat → Prop := fun idx =>
      W idx ∨ (p.coordOf batchN outC h outW (2 * idx)).isSome = true ∨
        p.inWrittenRow batchN outC h outW (2 * idx) = true
    yD'.size = yM'.size ∧
    yInit.size ≤ yM'.size ∧
    (∀ idx, (W' idx → yD'.getD idx none = yM'.getD idx none) ∧
            (¬ W' idx → yM'.getD idx none = none ∧ yD'.getD idx none = yInit.getD idx none)) := by
  dsimp only
  have hSz' : (writeNeViewDstRegion yD p batchN outC h outW ext outVal).size =
      (writeNeViewDstRegion yM p batchN outC h outW ext outVal).size := by
    simp [writeNeViewDstRegion, hSzEq]
  have hLe' : yInit.size ≤ (writeNeViewDstRegion yM p batchN outC h outW ext outVal).size := by
    simp [writeNeViewDstRegion]; omega
  refine ⟨hSz', hLe', fun idx => ?_⟩
  have hDGet : (writeNeViewDstRegion yD p batchN outC h outW ext outVal).getD idx none =
      if idx < max yM.size ((p.base + ext) / 2) then
        match p.coordOf batchN outC h outW (2 * idx) with
        | some (ni, oc, y, ox) => outVal ni oc y ox
        | none => if p.inWrittenRow batchN outC h outW (2 * idx) then none else yD.getD idx none
      else none := by
    unfold writeNeViewDstRegion; rw [hSzEq]
    by_cases hlt : idx < max yM.size ((p.base + ext) / 2)
    · simp [Array.getD, hlt]; rfl
    · simp [Array.getD, hlt]
  have hMGet : (writeNeViewDstRegion yM p batchN outC h outW ext outVal).getD idx none =
      if idx < max yM.size ((p.base + ext) / 2) then
        match p.coordOf batchN outC h outW (2 * idx) with
        | some (ni, oc, y, ox) => outVal ni oc y ox
        | none => if p.inWrittenRow batchN outC h outW (2 * idx) then none else yM.getD idx none
      else none := by
    unfold writeNeViewDstRegion
    by_cases hlt : idx < max yM.size ((p.base + ext) / 2)
    · simp [Array.getD, hlt]; rfl
    · simp [Array.getD, hlt]
  rw [hDGet, hMGet]
  constructor
  · intro hW'
    by_cases hlt : idx < max yM.size ((p.base + ext) / 2)
    · simp only [hlt, ↓reduceIte]
      cases hc : p.coordOf batchN outC h outW (2 * idx) with
      | some coord => rfl
      | none =>
        cases hr : p.inWrittenRow batchN outC h outW (2 * idx) with
        | true => rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rcases hW' with hW | hSome | hRow
          · exact (hCells idx).1 hW
          · simp [hc] at hSome
          · simp [hr] at hRow
    · simp [hlt]
  · intro hNotW'
    have hNotW : ¬ W idx := fun h => hNotW' (Or.inl h)
    have hCoordNone : p.coordOf batchN outC h outW (2 * idx) = none := by
      cases hc : p.coordOf batchN outC h outW (2 * idx) with
      | none => rfl
      | some _ => exact False.elim (hNotW' (Or.inr (Or.inl (by simp [hc]))))
    have hRowFalse : p.inWrittenRow batchN outC h outW (2 * idx) = false := by
      cases hr : p.inWrittenRow batchN outC h outW (2 * idx) with
      | false => rfl
      | true => exact False.elim (hNotW' (Or.inr (Or.inr hr)))
    by_cases hlt : idx < max yM.size ((p.base + ext) / 2)
    · simp only [hlt, ↓reduceIte, hCoordNone, hRowFalse, Bool.false_eq_true]
      exact (hCells idx).2 hNotW
    · simp only [hlt, ↓reduceIte]
      have hInitNone : yInit.getD idx none = none := by
        simp [Array.getD, show ¬(idx < yInit.size) by omega]
      exact ⟨trivial, hInitNone.symm⟩

private theorem donSim_r_neView_step
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit : Surface UInt16} {outWritten : Bool} {W : Nat → Prop}
    {d : DonatedMicroState} {m : MicroProgState}
    {t batchN outC h outW : Nat} {dst : NeViewDstPort} {Q : Prop}
    (hin : inIdx < ins.size)
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W d m)
    (hQ : (∃ sp, dst.target = .outputSurf out0.sect.addr sp) → Q) :
    let stepM : Except String MicroProgState :=
      match dst.target with
      | .l2 => .ok m
      | _ =>
        match m.resBuf t with
        | none => .error microOpErr
        | some outVal3 =>
          match m.prog.writeNeViewBuf dst batchN outC h outW (fun ni oc y ox => outVal3 (ni * outC + oc) y ox) with
          | .error _ => .error microOpErr
          | .ok prog' => .ok { m with prog := prog' }
    let stepD : Except String DonatedMicroState :=
      (match dst.target with
        | .l2 => .ok d.base
        | _ =>
          match d.base.resBuf t with
          | none => .error microOpErr
          | some outVal3 =>
            match d.base.prog.writeNeViewBuf dst batchN outC h outW (fun ni oc y ox => outVal3 (ni * outC + oc) y ox) with
            | .error _ => .error microOpErr
            | .ok prog' => .ok { d.base with prog := prog' }) >>= fun base' =>
      pure { d with base := { base' with prog := syncDonatedInputs d.donations base'.prog } }
    match stepM with
    | .error e => stepD = .error e
    | .ok m' =>
      ∃ d' outWritten' W',
        stepD = .ok d' ∧
        DonSimRel ins inIdx out0 yInit outWritten' W' d' m' ∧
        (outWritten' = true → outWritten = true ∨ Q) := by
  dsimp only
  obtain ⟨yD, yM, hOutD, hOutM, hYSz, hYInitLe, hYBefore, hYCells⟩ := hSim.outShape
  cases hTgt : dst.target with
  | l2 =>
    simp only [bind, Except.bind, pure, Except.pure, hSim.donEq]
    refine ⟨_, outWritten, W, rfl, ?_, fun h => Or.inl h⟩
    have hSP := syncDonatedInputs_single_props hin hSim.inSzD hOutD
    refine
      { donEq := rfl, l2Eq := hSP.2.1.trans hSim.l2Eq, scratchEq := hSP.2.2.1.trans hSim.scratchEq
        src1Eq := hSim.src1Eq, src2Eq := hSim.src2Eq, resEq := hSim.resEq
        inSzM := hSim.inSzM, inSzD := hSP.2.2.2.1, inSurfM := hSim.inSurfM
        inSurfD := fun j hj => (hSP.2.2.2.2.1 j hj).trans (hSim.inSurfD j hj)
        inAgreeNe := fun j hj hne => (hSP.2.2.2.2.2.1 j hj hne).trans (hSim.inAgreeNe j hj hne)
        inAgreeBefore := fun hF => by
          have hYDInit : yD = yInit := hYBefore hF
          have hInEq : d.base.prog.inputs = m.prog.inputs := hSim.inAgreeBefore hF
          have hNoop : syncDonatedInputs [(inIdx, 0)] d.base.prog = d.base.prog :=
            syncDonatedInputs_single_noop hin hSim.inSzD (hYDInit ▸ hOutD)
              (by simp only [hInEq]; exact hSim.inInitVal hin)
          rw [hNoop]; exact hInEq
        inInitVal := hSim.inInitVal
        outShape := ⟨yD, yM, hSP.1.trans hOutD, hOutM, hYSz, hYInitLe, hYBefore, hYCells⟩ }
  | inputSurf _ _ =>
    rw [hSim.resEq]
    cases m.resBuf t with
    | none => rfl
    | some _ => simp [ProgState.writeNeViewBuf, hTgt, bind, Except.bind]
  | scratch _ =>
    rw [hSim.resEq]
    cases m.resBuf t with
    | none => rfl
    | some outVal3 =>
      simp only [ProgState.writeNeViewBuf, hTgt, bind, Except.bind, pure, Except.pure, hSim.donEq, hSim.scratchEq]
      refine ⟨_, outWritten, W, rfl, ?_, fun h => Or.inl h⟩
      let progD1 : ProgState := { d.base.prog with
        scratch := writeNeViewDstRegion m.prog.scratch dst batchN outC h outW
          (dst.extent batchN outC h outW) (fun ni oc y ox => outVal3 (ni * outC + oc) y ox) }
      have hSP := syncDonatedInputs_single_props (prog := progD1) hin hSim.inSzD hOutD
      refine
        { donEq := rfl, l2Eq := hSP.2.1.trans hSim.l2Eq, scratchEq := hSP.2.2.1
          src1Eq := hSim.src1Eq, src2Eq := hSim.src2Eq, resEq := rfl
          inSzM := hSim.inSzM, inSzD := hSP.2.2.2.1, inSurfM := hSim.inSurfM
          inSurfD := fun j hj => (hSP.2.2.2.2.1 j hj).trans (hSim.inSurfD j hj)
          inAgreeNe := fun j hj hne => (hSP.2.2.2.2.2.1 j hj hne).trans (hSim.inAgreeNe j hj hne)
          inAgreeBefore := fun hF => by
            have hYDInit : yD = yInit := hYBefore hF
            have hInEq : d.base.prog.inputs = m.prog.inputs := hSim.inAgreeBefore hF
            have hNoop : syncDonatedInputs [(inIdx, 0)] progD1 = progD1 :=
              syncDonatedInputs_single_noop (prog := progD1) hin hSim.inSzD (hYDInit ▸ hOutD)
                (by simp only [progD1, hInEq]; exact hSim.inInitVal hin)
            rw [hNoop]; exact hInEq
          inInitVal := hSim.inInitVal
          outShape := ⟨yD, yM, hSP.1.trans hOutD, hOutM, hYSz, hYInitLe, hYBefore, hYCells⟩ }
  | outputSurf addr sp =>
    rw [hSim.resEq]
    cases m.resBuf t with
    | none => rfl
    | some outVal3 =>
      simp only [ProgState.writeNeViewBuf, hTgt, hOutD, hOutM]
      have hAnyM : (#[(out0, yM)].any fun q => q.1.sect.addr == addr) = (out0.sect.addr == addr) := by simp
      have hAnyD : (#[(out0, yD)].any fun q => q.1.sect.addr == addr) = (out0.sect.addr == addr) := by simp
      rw [hAnyM, hAnyD]
      by_cases hAddr : (out0.sect.addr == addr) = true
      · simp only [hAddr, ↓reduceIte, bind, Except.bind, pure, Except.pure, hSim.donEq]
        have hAddrEq : addr = out0.sect.addr := (beq_iff_eq.mp hAddr).symm
        let f := fun ni oc y ox => outVal3 (ni * outC + oc) y ox
        have hMapM : (#[(out0, yM)].map fun q =>
            if (q.1.sect.addr == addr) = true then
              (q.1, writeNeViewDstRegion q.2 dst batchN outC h outW (dst.extent batchN outC h outW) f)
            else q) = #[(out0, writeNeViewDstRegion yM dst batchN outC h outW (dst.extent batchN outC h outW) f)] := by
          apply Array.ext
          · simp
          · intro i hi1 _; have hi0 : i = 0 := by simp at hi1; omega
            subst hi0; simp [hAddrEq]
        have hMapD : (#[(out0, yD)].map fun q =>
            if (q.1.sect.addr == addr) = true then
              (q.1, writeNeViewDstRegion q.2 dst batchN outC h outW (dst.extent batchN outC h outW) f)
            else q) = #[(out0, writeNeViewDstRegion yD dst batchN outC h outW (dst.extent batchN outC h outW) f)] := by
          apply Array.ext
          · simp
          · intro i hi1 _; have hi0 : i = 0 := by simp at hi1; omega
            subst hi0; simp [hAddrEq]
        let yD' := writeNeViewDstRegion yD dst batchN outC h outW (dst.extent batchN outC h outW) f
        let yM' := writeNeViewDstRegion yM dst batchN outC h outW (dst.extent batchN outC h outW) f
        let W' : Nat → Prop := fun idx =>
          W idx ∨ (dst.coordOf batchN outC h outW (2 * idx)).isSome = true ∨
            dst.inWrittenRow batchN outC h outW (2 * idx) = true
        have hWR := writeNeViewDstRegion_donSim_step (p := dst) (batchN := batchN) (outC := outC)
          (h := h) (outW := outW) (ext := dst.extent batchN outC h outW) (outVal := f) hYSz hYInitLe hYCells
        let progD1 : ProgState := { d.base.prog with outputs := #[(out0, yD')] }
        have hSP := syncDonatedInputs_single_props (prog := progD1) hin hSim.inSzD rfl
        refine ⟨_, true, W', rfl, ?_, fun _ => Or.inr (hQ ⟨sp, hAddrEq ▸ hTgt⟩)⟩
        rw [hMapD, hMapM]
        refine
          { donEq := rfl, l2Eq := hSP.2.1.trans hSim.l2Eq, scratchEq := hSP.2.2.1.trans hSim.scratchEq
            src1Eq := hSim.src1Eq, src2Eq := hSim.src2Eq, resEq := rfl
            inSzM := hSim.inSzM, inSzD := hSP.2.2.2.1, inSurfM := hSim.inSurfM
            inSurfD := fun j hj => (hSP.2.2.2.2.1 j hj).trans (hSim.inSurfD j hj)
            inAgreeNe := fun j hj hne => (hSP.2.2.2.2.2.1 j hj hne).trans (hSim.inAgreeNe j hj hne)
            inAgreeBefore := fun hF => by cases hF
            inInitVal := hSim.inInitVal
            outShape := ⟨yD', yM', hSP.1, rfl, hWR.1, hWR.2.1, (fun hF => by cases hF), hWR.2.2⟩ }
      · simp only [hAddr, bind, Except.bind]; rfl

private theorem writeNeMatmulDstRegion_donSim_step
    {yD yM yInit : Surface UInt16} {p : NeMatmulDstPort} {b m n ext : Nat}
    {outVal : Nat → Nat → Nat → Option UInt16} {W : Nat → Prop}
    (hSzEq : yD.size = yM.size)
    (hInitLe : yInit.size ≤ yM.size)
    (hCells : ∀ idx, (W idx → yD.getD idx none = yM.getD idx none) ∧
                     (¬ W idx → yM.getD idx none = none ∧ yD.getD idx none = yInit.getD idx none)) :
    let yD' := writeNeMatmulDstRegion yD p b m n ext outVal
    let yM' := writeNeMatmulDstRegion yM p b m n ext outVal
    let W' : Nat → Prop := fun idx =>
      W idx ∨ (p.coordOf b m n (2 * idx)).isSome = true ∨
        p.inWrittenRow b m n (2 * idx) = true
    yD'.size = yM'.size ∧
    yInit.size ≤ yM'.size ∧
    (∀ idx, (W' idx → yD'.getD idx none = yM'.getD idx none) ∧
            (¬ W' idx → yM'.getD idx none = none ∧ yD'.getD idx none = yInit.getD idx none)) := by
  dsimp only
  have hSz' : (writeNeMatmulDstRegion yD p b m n ext outVal).size =
      (writeNeMatmulDstRegion yM p b m n ext outVal).size := by
    simp [writeNeMatmulDstRegion, hSzEq]
  have hLe' : yInit.size ≤ (writeNeMatmulDstRegion yM p b m n ext outVal).size := by
    simp [writeNeMatmulDstRegion]; omega
  refine ⟨hSz', hLe', fun idx => ?_⟩
  have hDGet : (writeNeMatmulDstRegion yD p b m n ext outVal).getD idx none =
      if idx < max yM.size ((p.base + ext) / 2) then
        match p.coordOf b m n (2 * idx) with
        | some (bi, mi, ni) => outVal bi mi ni
        | none => if p.inWrittenRow b m n (2 * idx) then none else yD.getD idx none
      else none := by
    unfold writeNeMatmulDstRegion; rw [hSzEq]
    by_cases hlt : idx < max yM.size ((p.base + ext) / 2)
    · simp [Array.getD, hlt]; rfl
    · simp [Array.getD, hlt]
  have hMGet : (writeNeMatmulDstRegion yM p b m n ext outVal).getD idx none =
      if idx < max yM.size ((p.base + ext) / 2) then
        match p.coordOf b m n (2 * idx) with
        | some (bi, mi, ni) => outVal bi mi ni
        | none => if p.inWrittenRow b m n (2 * idx) then none else yM.getD idx none
      else none := by
    unfold writeNeMatmulDstRegion
    by_cases hlt : idx < max yM.size ((p.base + ext) / 2)
    · simp [Array.getD, hlt]; rfl
    · simp [Array.getD, hlt]
  rw [hDGet, hMGet]
  constructor
  · intro hW'
    by_cases hlt : idx < max yM.size ((p.base + ext) / 2)
    · simp only [hlt, ↓reduceIte]
      cases hc : p.coordOf b m n (2 * idx) with
      | some coord => rfl
      | none =>
        cases hr : p.inWrittenRow b m n (2 * idx) with
        | true => rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rcases hW' with hW | hSome | hRow
          · exact (hCells idx).1 hW
          · simp [hc] at hSome
          · simp [hr] at hRow
    · simp [hlt]
  · intro hNotW'
    have hNotW : ¬ W idx := fun h => hNotW' (Or.inl h)
    have hCoordNone : p.coordOf b m n (2 * idx) = none := by
      cases hc : p.coordOf b m n (2 * idx) with
      | none => rfl
      | some _ => exact False.elim (hNotW' (Or.inr (Or.inl (by simp [hc]))))
    have hRowFalse : p.inWrittenRow b m n (2 * idx) = false := by
      cases hr : p.inWrittenRow b m n (2 * idx) with
      | false => rfl
      | true => exact False.elim (hNotW' (Or.inr (Or.inr hr)))
    by_cases hlt : idx < max yM.size ((p.base + ext) / 2)
    · simp only [hlt, ↓reduceIte, hCoordNone, hRowFalse, Bool.false_eq_true]
      exact (hCells idx).2 hNotW
    · simp only [hlt, ↓reduceIte]
      have hInitNone : yInit.getD idx none = none := by
        simp [Array.getD, show ¬(idx < yInit.size) by omega]
      exact ⟨trivial, hInitNone.symm⟩

private theorem donSim_r_neMatmul_step
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit : Surface UInt16} {outWritten : Bool} {W : Nat → Prop}
    {d : DonatedMicroState} {m : MicroProgState}
    {t b mm n : Nat} {dst : NeMatmulDstPort} {Q : Prop}
    (hin : inIdx < ins.size)
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W d m)
    (hQ : (∃ sp, dst.target = .outputSurf out0.sect.addr sp) → Q) :
    let stepM : Except String MicroProgState :=
      match dst.target with
      | .l2 => .ok m
      | _ =>
        match m.resBuf t with
        | none => .error microOpErr
        | some outVal =>
          match m.prog.writeNeMatmulBuf dst b mm n outVal with
          | .error _ => .error microOpErr
          | .ok prog' => .ok { m with prog := prog' }
    let stepD : Except String DonatedMicroState :=
      (match dst.target with
        | .l2 => .ok d.base
        | _ =>
          match d.base.resBuf t with
          | none => .error microOpErr
          | some outVal =>
            match d.base.prog.writeNeMatmulBuf dst b mm n outVal with
            | .error _ => .error microOpErr
            | .ok prog' => .ok { d.base with prog := prog' }) >>= fun base' =>
      pure { d with base := { base' with prog := syncDonatedInputs d.donations base'.prog } }
    match stepM with
    | .error e => stepD = .error e
    | .ok m' =>
      ∃ d' outWritten' W',
        stepD = .ok d' ∧
        DonSimRel ins inIdx out0 yInit outWritten' W' d' m' ∧
        (outWritten' = true → outWritten = true ∨ Q) := by
  dsimp only
  obtain ⟨yD, yM, hOutD, hOutM, hYSz, hYInitLe, hYBefore, hYCells⟩ := hSim.outShape
  cases hTgt : dst.target with
  | l2 =>
    simp only [bind, Except.bind, pure, Except.pure, hSim.donEq]
    refine ⟨_, outWritten, W, rfl, ?_, fun h => Or.inl h⟩
    have hSP := syncDonatedInputs_single_props hin hSim.inSzD hOutD
    refine
      { donEq := rfl, l2Eq := hSP.2.1.trans hSim.l2Eq, scratchEq := hSP.2.2.1.trans hSim.scratchEq
        src1Eq := hSim.src1Eq, src2Eq := hSim.src2Eq, resEq := hSim.resEq
        inSzM := hSim.inSzM, inSzD := hSP.2.2.2.1, inSurfM := hSim.inSurfM
        inSurfD := fun j hj => (hSP.2.2.2.2.1 j hj).trans (hSim.inSurfD j hj)
        inAgreeNe := fun j hj hne => (hSP.2.2.2.2.2.1 j hj hne).trans (hSim.inAgreeNe j hj hne)
        inAgreeBefore := fun hF => by
          have hYDInit : yD = yInit := hYBefore hF
          have hInEq : d.base.prog.inputs = m.prog.inputs := hSim.inAgreeBefore hF
          have hNoop : syncDonatedInputs [(inIdx, 0)] d.base.prog = d.base.prog :=
            syncDonatedInputs_single_noop hin hSim.inSzD (hYDInit ▸ hOutD)
              (by simp only [hInEq]; exact hSim.inInitVal hin)
          rw [hNoop]; exact hInEq
        inInitVal := hSim.inInitVal
        outShape := ⟨yD, yM, hSP.1.trans hOutD, hOutM, hYSz, hYInitLe, hYBefore, hYCells⟩ }
  | inputSurf _ _ =>
    rw [hSim.resEq]
    cases m.resBuf t with
    | none => rfl
    | some _ => simp [ProgState.writeNeMatmulBuf, hTgt, bind, Except.bind]
  | scratch _ =>
    rw [hSim.resEq]
    cases m.resBuf t with
    | none => rfl
    | some outVal =>
      simp only [ProgState.writeNeMatmulBuf, hTgt, bind, Except.bind, pure, Except.pure, hSim.donEq, hSim.scratchEq]
      refine ⟨_, outWritten, W, rfl, ?_, fun h => Or.inl h⟩
      let progD1 : ProgState := { d.base.prog with
        scratch := writeNeMatmulDstRegion m.prog.scratch dst b mm n (dst.extent b mm n) outVal }
      have hSP := syncDonatedInputs_single_props (prog := progD1) hin hSim.inSzD hOutD
      refine
        { donEq := rfl, l2Eq := hSP.2.1.trans hSim.l2Eq, scratchEq := hSP.2.2.1
          src1Eq := hSim.src1Eq, src2Eq := hSim.src2Eq, resEq := rfl
          inSzM := hSim.inSzM, inSzD := hSP.2.2.2.1, inSurfM := hSim.inSurfM
          inSurfD := fun j hj => (hSP.2.2.2.2.1 j hj).trans (hSim.inSurfD j hj)
          inAgreeNe := fun j hj hne => (hSP.2.2.2.2.2.1 j hj hne).trans (hSim.inAgreeNe j hj hne)
          inAgreeBefore := fun hF => by
            have hYDInit : yD = yInit := hYBefore hF
            have hInEq : d.base.prog.inputs = m.prog.inputs := hSim.inAgreeBefore hF
            have hNoop : syncDonatedInputs [(inIdx, 0)] progD1 = progD1 :=
              syncDonatedInputs_single_noop (prog := progD1) hin hSim.inSzD (hYDInit ▸ hOutD)
                (by simp only [progD1, hInEq]; exact hSim.inInitVal hin)
            rw [hNoop]; exact hInEq
          inInitVal := hSim.inInitVal
          outShape := ⟨yD, yM, hSP.1.trans hOutD, hOutM, hYSz, hYInitLe, hYBefore, hYCells⟩ }
  | outputSurf addr sp =>
    rw [hSim.resEq]
    cases m.resBuf t with
    | none => rfl
    | some outVal =>
      simp only [ProgState.writeNeMatmulBuf, hTgt, hOutD, hOutM]
      have hAnyM : (#[(out0, yM)].any fun q => q.1.sect.addr == addr) = (out0.sect.addr == addr) := by simp
      have hAnyD : (#[(out0, yD)].any fun q => q.1.sect.addr == addr) = (out0.sect.addr == addr) := by simp
      rw [hAnyM, hAnyD]
      by_cases hAddr : (out0.sect.addr == addr) = true
      · simp only [hAddr, ↓reduceIte, bind, Except.bind, pure, Except.pure, hSim.donEq]
        have hAddrEq : addr = out0.sect.addr := (beq_iff_eq.mp hAddr).symm
        have hMapM : (#[(out0, yM)].map fun q =>
            if (q.1.sect.addr == addr) = true then
              (q.1, writeNeMatmulDstRegion q.2 dst b mm n (dst.extent b mm n) outVal)
            else q) = #[(out0, writeNeMatmulDstRegion yM dst b mm n (dst.extent b mm n) outVal)] := by
          apply Array.ext
          · simp
          · intro i hi1 _; have hi0 : i = 0 := by simp at hi1; omega
            subst hi0; simp [hAddrEq]
        have hMapD : (#[(out0, yD)].map fun q =>
            if (q.1.sect.addr == addr) = true then
              (q.1, writeNeMatmulDstRegion q.2 dst b mm n (dst.extent b mm n) outVal)
            else q) = #[(out0, writeNeMatmulDstRegion yD dst b mm n (dst.extent b mm n) outVal)] := by
          apply Array.ext
          · simp
          · intro i hi1 _; have hi0 : i = 0 := by simp at hi1; omega
            subst hi0; simp [hAddrEq]
        let yD' := writeNeMatmulDstRegion yD dst b mm n (dst.extent b mm n) outVal
        let yM' := writeNeMatmulDstRegion yM dst b mm n (dst.extent b mm n) outVal
        let W' : Nat → Prop := fun idx =>
          W idx ∨ (dst.coordOf b mm n (2 * idx)).isSome = true ∨
            dst.inWrittenRow b mm n (2 * idx) = true
        have hWR := writeNeMatmulDstRegion_donSim_step (p := dst) (b := b) (m := mm) (n := n)
          (ext := dst.extent b mm n) (outVal := outVal) hYSz hYInitLe hYCells
        let progD1 : ProgState := { d.base.prog with outputs := #[(out0, yD')] }
        have hSP := syncDonatedInputs_single_props (prog := progD1) hin hSim.inSzD rfl
        refine ⟨_, true, W', rfl, ?_, fun _ => Or.inr (hQ ⟨sp, hAddrEq ▸ hTgt⟩)⟩
        rw [hMapD, hMapM]
        refine
          { donEq := rfl, l2Eq := hSP.2.1.trans hSim.l2Eq, scratchEq := hSP.2.2.1.trans hSim.scratchEq
            src1Eq := hSim.src1Eq, src2Eq := hSim.src2Eq, resEq := rfl
            inSzM := hSim.inSzM, inSzD := hSP.2.2.2.1, inSurfM := hSim.inSurfM
            inSurfD := fun j hj => (hSP.2.2.2.2.1 j hj).trans (hSim.inSurfD j hj)
            inAgreeNe := fun j hj hne => (hSP.2.2.2.2.2.1 j hj hne).trans (hSim.inAgreeNe j hj hne)
            inAgreeBefore := fun hF => by cases hF
            inInitVal := hSim.inInitVal
            outShape := ⟨yD', yM', hSP.1, rfl, hWR.1, hWR.2.1, (fun hF => by cases hF), hWR.2.2⟩ }
      · simp only [hAddr, bind, Except.bind]; rfl

/-- Helper for `.s1` / `.s2` / `.c` updates that only modify `l2`, `src1Buf`, `src2Buf`, `resBuf`. -/
private theorem donSim_preserve_nonIO
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit : Surface UInt16} {outWritten : Bool} {W : Nat → Prop}
    {d : DonatedMicroState} {m : MicroProgState}
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W d m)
    (l2' : Surface UInt16)
    (s1' s2' r' : Nat → Option (Nat → Nat → Nat → Option UInt16)) :
    DonSimRel ins inIdx out0 yInit outWritten W
      { d with base := { prog := { d.base.prog with l2 := l2' }, src1Buf := s1', src2Buf := s2', resBuf := r' } }
      { prog := { m.prog with l2 := l2' }, src1Buf := s1', src2Buf := s2', resBuf := r' } :=
  { donEq := hSim.donEq
    l2Eq := rfl
    scratchEq := hSim.scratchEq
    src1Eq := rfl
    src2Eq := rfl
    resEq := rfl
    inSzM := hSim.inSzM
    inSzD := hSim.inSzD
    inSurfM := hSim.inSurfM
    inSurfD := hSim.inSurfD
    inAgreeNe := hSim.inAgreeNe
    inAgreeBefore := hSim.inAgreeBefore
    inInitVal := hSim.inInitVal
    outShape := hSim.outShape }

/-- Single micro-op simulation step between `donatedMicroStep` and `machineMicroStep`. -/
private theorem donSim_step
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {ops : Array DecodedTaskOp} {yInit : Surface UInt16}
    {outWritten : Bool} {W : Nat → Prop}
    {d : DonatedMicroState} {m : MicroProgState} {opM : MicroOp}
    (hin : inIdx < ins.size)
    (hNd : (ins.map (·.sect.addr)).toList.Nodup)
    (hWf : ∀ t (ht : t < ops.size), DecodedTaskOpWf ops[t])
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W d m)
    (hNoRead : outWritten = true → ¬ microReadsInputAddr ops ins[inIdx].sect.addr opM) :
    match machineMicroStep ops opM m with
    | .error e => donatedMicroStep ops opM d = .error e
    | .ok m' =>
      ∃ d' outWritten' W',
        donatedMicroStep ops opM d = .ok d' ∧
        DonSimRel ins inIdx out0 yInit outWritten' W' d' m' ∧
        (outWritten' = true → outWritten = true ∨ microWritesOutputAddr ops out0.sect.addr opM) := by
  unfold donatedMicroStep machineMicroStep
  cases hOp : ops[opM.task]? with
  | none =>
    simp only [bind, Except.bind, pure, Except.pure]
    cases opM with
    | s1 _ | s2 _ | c _ =>
      exact ⟨d, outWritten, W, rfl, hSim, fun h => Or.inl h⟩
    | r _ =>
      obtain ⟨yD, yM, hOutD, hOutM, hYSz, hYInitLe, hYBefore, hYCells⟩ := hSim.outShape
      have hSP := syncDonatedInputs_single_props hin hSim.inSzD hOutD
      refine ⟨_, outWritten, W, rfl, ?_, fun h => Or.inl h⟩
      rw [hSim.donEq]
      refine
        { donEq := rfl
          l2Eq := hSP.2.1.trans hSim.l2Eq
          scratchEq := hSP.2.2.1.trans hSim.scratchEq
          src1Eq := hSim.src1Eq
          src2Eq := hSim.src2Eq
          resEq := hSim.resEq
          inSzM := hSim.inSzM
          inSzD := hSP.2.2.2.1
          inSurfM := hSim.inSurfM
          inSurfD := fun j hj => (hSP.2.2.2.2.1 j hj).trans (hSim.inSurfD j hj)
          inAgreeNe := fun j hj hne => (hSP.2.2.2.2.2.1 j hj hne).trans (hSim.inAgreeNe j hj hne)
          inAgreeBefore := fun hF => by
            have hYDInit : yD = yInit := hYBefore hF
            have hInEq : d.base.prog.inputs = m.prog.inputs := hSim.inAgreeBefore hF
            have hNoop : syncDonatedInputs [(inIdx, 0)] d.base.prog = d.base.prog :=
              syncDonatedInputs_single_noop hin hSim.inSzD (hYDInit ▸ hOutD)
                (by simp only [hInEq]; exact hSim.inInitVal hin)
            rw [hNoop]; exact hInEq
          inInitVal := hSim.inInitVal
          outShape := ⟨yD, yM, hSP.1.trans hOutD, hOutM, hYSz, hYInitLe, hYBefore, hYCells⟩ }
  | some op =>
    have hLt : opM.task < ops.size := by
      cases Nat.lt_or_ge opM.task ops.size with
      | inl h => exact h
      | inr h =>
        rw [Array.getElem?_eq_none (by omega)] at hOp
        cases hOp
    have hOpEq : ops[opM.task] = op := by
      rw [Array.getElem?_eq_getElem hLt] at hOp
      exact Option.some.inj hOp
    have hOpWf : DecodedTaskOpWf op := hOpEq ▸ hWf opM.task hLt
    cases op with
    | oneSrc c h w src dst srcStage? dstStage? f =>
      cases opM with
      | s1 t =>
        dsimp only
        have hReadEq := donSim_readBuf_eq hin hNd hSim hOpWf.2.2.2.2.2.2.2.2.2.2.2.1 (fun hW sp hEq =>
          hNoRead hW (by simp [microReadsInputAddr, hOp, opSrc1Target, hEq]))
        rw [hReadEq]
        cases m.prog.readBuf src.target with
        | error _ => rfl
        | ok srcBuf =>
          by_cases hAll : (!allCoords c h w fun ch y x =>
              (if ch < c ∧ y < h ∧ x < w then srcBuf.getD (src.port.offset ch y x / 2) none else none).isSome) = true
          · simp only [hAll, ↓reduceIte, bind, Except.bind]
          · simp only [hAll, bind, Except.bind, pure, Except.pure,
              hSim.l2Eq, hSim.src1Eq, hSim.src2Eq, hSim.resEq]
            exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => Or.inl h⟩
      | s2 t =>
        exact ⟨d, outWritten, W, rfl, hSim, fun h => Or.inl h⟩
      | c t =>
        dsimp only
        rw [hSim.src1Eq]
        cases m.src1Buf t with
        | none => rfl
        | some read =>
          cases dst.target with
          | l2 =>
            simp only [bind, Except.bind, pure, Except.pure, hSim.l2Eq, hSim.src2Eq, hSim.resEq]
            exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => Or.inl h⟩
          | inputSurf _ _ | outputSurf _ _ | scratch _ =>
            simp only [bind, Except.bind, pure, Except.pure, hSim.l2Eq, hSim.src2Eq, hSim.resEq]
            exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => Or.inl h⟩
      | r t =>
        dsimp only
        exact donSim_r_step (t := t) (c := c) (h := h) (w := w) (dst := dst)
          (Q := microWritesOutputAddr ops out0.sect.addr (.r t)) hin hSim
          (fun hEx => by simp [microWritesOutputAddr, hOp, opDstTarget, hEx])
    | twoSrc c h w c1 h1 w1 c2 h2 w2 src1 src2 dst src1Stage? src2Stage? dstStage? bop =>
      cases opM with
      | s1 t =>
        dsimp only
        have hReadEq := donSim_readBuf_eq hin hNd hSim hOpWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          (fun hW sp hEq => hNoRead hW (by simp [microReadsInputAddr, hOp, opSrc1Target, hEq]))
        rw [hReadEq]
        cases m.prog.readBuf src1.target with
        | error _ => rfl
        | ok buf1 =>
          by_cases hAll : (!allCoords c h w fun ch y x =>
              (if ch < c ∧ y < h ∧ x < w then buf1.getD (src1.port.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2) none else none).isSome) = true
          · simp only [hAll, ↓reduceIte, bind, Except.bind]
          · simp only [hAll, bind, Except.bind, pure, Except.pure,
              hSim.l2Eq, hSim.src1Eq, hSim.src2Eq, hSim.resEq]
            exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => Or.inl h⟩
      | s2 t =>
        dsimp only
        have hReadEq := donSim_readBuf_eq hin hNd hSim hOpWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          (fun hW sp hEq => hNoRead hW (by simp [microReadsInputAddr, hOp, opSrc2Target?, hEq]))
        rw [hReadEq]
        cases m.prog.readBuf src2.target with
        | error _ => rfl
        | ok buf2 =>
          by_cases hAll : (!allCoords c h w fun ch y x =>
              (if ch < c ∧ y < h ∧ x < w then buf2.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none else none).isSome) = true
          · simp only [hAll, ↓reduceIte, bind, Except.bind]
          · simp only [hAll, bind, Except.bind, pure, Except.pure,
              hSim.l2Eq, hSim.src1Eq, hSim.src2Eq, hSim.resEq]
            exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => Or.inl h⟩
      | c t =>
        dsimp only
        rw [hSim.src1Eq, hSim.src2Eq]
        cases m.src1Buf t with
        | none => rfl
        | some read1 =>
          cases m.src2Buf t with
          | none => rfl
          | some read2 =>
            cases dst.target with
            | l2 =>
              simp only [bind, Except.bind, pure, Except.pure, hSim.l2Eq, hSim.resEq]
              exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => Or.inl h⟩
            | inputSurf _ _ | outputSurf _ _ | scratch _ =>
              simp only [bind, Except.bind, pure, Except.pure, hSim.l2Eq, hSim.resEq]
              exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => Or.inl h⟩
      | r t =>
        dsimp only
        exact donSim_r_step (t := t) (c := c) (h := h) (w := w) (dst := dst)
          (Q := microWritesOutputAddr ops out0.sect.addr (.r t)) hin hSim
          (fun hEx => by simp [microWritesOutputAddr, hOp, opDstTarget, hEx])
    | neConv cin hin' win cout hout wout kh kw sy sx pt pl isDw kern src dst srcStage? dstStage? =>
      cases opM with
      | s1 t =>
        dsimp only
        have hReadEq := donSim_readBuf_eq hin hNd hSim hOpWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          (fun hW sp hEq => hNoRead hW (by simp [microReadsInputAddr, hOp, opSrc1Target, hEq]))
        rw [hReadEq]
        cases m.prog.readBuf src.target with
        | error _ => rfl
        | ok srcBuf =>
          by_cases hAll : (!allCoords cin hin' win fun ch y x =>
              (if ch < cin ∧ y < hin' ∧ x < win then srcBuf.getD (src.port.offset ch y x / 2) none else none).isSome) = true
          · simp only [hAll, ↓reduceIte, bind, Except.bind]
          · simp only [hAll, bind, Except.bind, pure, Except.pure,
              hSim.l2Eq, hSim.src1Eq, hSim.src2Eq, hSim.resEq]
            exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => Or.inl h⟩
      | s2 t =>
        exact ⟨d, outWritten, W, rfl, hSim, fun h => Or.inl h⟩
      | c t =>
        dsimp only
        rw [hSim.src1Eq]
        cases m.src1Buf t with
        | none => rfl
        | some readOpt =>
          cases dst.target with
          | l2 =>
            simp only [bind, Except.bind, pure, Except.pure, hSim.l2Eq, hSim.src2Eq, hSim.resEq]
            exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => Or.inl h⟩
          | inputSurf _ _ | outputSurf _ _ | scratch _ =>
            simp only [bind, Except.bind, pure, Except.pure, hSim.l2Eq, hSim.src2Eq, hSim.resEq]
            exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => Or.inl h⟩
      | r t =>
        dsimp only
        exact donSim_r_step (t := t) (c := cout) (h := hout) (w := wout) (dst := dst)
          (Q := microWritesOutputAddr ops out0.sect.addr (.r t)) hin hSim
          (fun hEx => by simp [microWritesOutputAddr, hOp, opDstTarget, hEx])
    | pePool cin hin' win cout hout wout kh kw sy sx pt pl kind src dst srcStage? dstStage? =>
      cases opM with
      | s1 t =>
        dsimp only
        have hReadEq := donSim_readBuf_eq hin hNd hSim hOpWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          (fun hW sp hEq => hNoRead hW (by simp [microReadsInputAddr, hOp, opSrc1Target, hEq]))
        rw [hReadEq]
        cases m.prog.readBuf src.target with
        | error _ => rfl
        | ok srcBuf =>
          by_cases hAll : (!allCoords cin hin' win fun ch y x =>
              (if ch < cin ∧ y < hin' ∧ x < win then srcBuf.getD (src.port.offset ch y x / 2) none else none).isSome) = true
          · simp only [hAll, ↓reduceIte, bind, Except.bind]
          · simp only [hAll, bind, Except.bind, pure, Except.pure,
              hSim.l2Eq, hSim.src1Eq, hSim.src2Eq, hSim.resEq]
            exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => Or.inl h⟩
      | s2 t =>
        exact ⟨d, outWritten, W, rfl, hSim, fun h => Or.inl h⟩
      | c t =>
        dsimp only
        rw [hSim.src1Eq]
        cases m.src1Buf t with
        | none => rfl
        | some readOpt =>
          cases dst.target with
          | l2 =>
            simp only [bind, Except.bind, pure, Except.pure, hSim.l2Eq, hSim.src2Eq, hSim.resEq]
            exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => Or.inl h⟩
          | inputSurf _ _ | outputSurf _ _ | scratch _ =>
            simp only [bind, Except.bind, pure, Except.pure, hSim.l2Eq, hSim.src2Eq, hSim.resEq]
            exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => Or.inl h⟩
      | r t =>
        dsimp only
        exact donSim_r_step (t := t) (c := cout) (h := hout) (w := wout) (dst := dst)
          (Q := microWritesOutputAddr ops out0.sect.addr (.r t)) hin hSim
          (fun hEx => by simp [microWritesOutputAddr, hOp, opDstTarget, hEx])
    | nePool cin hin' win cout hout wout kh kw sy sx pt pl kind src dst srcStage? dstStage? =>
      cases opM with
      | s1 t =>
        dsimp only
        have hReadEq := donSim_readBuf_eq hin hNd hSim hOpWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          (fun hW sp hEq => hNoRead hW (by simp [microReadsInputAddr, hOp, opSrc1Target, hEq]))
        rw [hReadEq]
        cases m.prog.readBuf src.target with
        | error _ => rfl
        | ok srcBuf =>
          by_cases hAll : (!allCoords cin hin' win fun ch y x =>
              (if ch < cin ∧ y < hin' ∧ x < win then srcBuf.getD (src.port.offset ch y x / 2) none else none).isSome) = true
          · simp only [hAll, ↓reduceIte, bind, Except.bind]
          · simp only [hAll, bind, Except.bind, pure, Except.pure,
              hSim.l2Eq, hSim.src1Eq, hSim.src2Eq, hSim.resEq]
            exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => Or.inl h⟩
      | s2 t =>
        exact ⟨d, outWritten, W, rfl, hSim, fun h => Or.inl h⟩
      | c t =>
        dsimp only
        rw [hSim.src1Eq]
        cases m.src1Buf t with
        | none => rfl
        | some readOpt =>
          cases dst.target with
          | l2 =>
            simp only [bind, Except.bind, pure, Except.pure, hSim.l2Eq, hSim.src2Eq, hSim.resEq]
            exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => Or.inl h⟩
          | inputSurf _ _ | outputSurf _ _ | scratch _ =>
            simp only [bind, Except.bind, pure, Except.pure, hSim.l2Eq, hSim.src2Eq, hSim.resEq]
            exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => Or.inl h⟩
      | r t =>
        dsimp only
        exact donSim_r_step (t := t) (c := cout) (h := hout) (w := wout) (dst := dst)
          (Q := microWritesOutputAddr ops out0.sect.addr (.r t)) hin hSim
          (fun hEx => by simp [microWritesOutputAddr, hOp, opDstTarget, hEx])
    | peReduce sN sC sH sD w kind src dst srcStage? dstStage? =>
      cases opM with
      | s1 t =>
        dsimp only
        have hReadEq := donSim_readBuf_eq hin hNd hSim hOpWf.2.2.2.2.2.2.2.2.2.2.2.1
          (fun hW sp hEq => hNoRead hW (by simp [microReadsInputAddr, hOp, opSrc1Target, hEq]))
        rw [hReadEq]
        cases m.prog.readBuf src.target with
        | error _ => rfl
        | ok srcBuf =>
          by_cases hAll : (!allCoords (sN * sC) (sH * sD) w fun nc hd x =>
              (if nc < sN * sC ∧ hd < sH * sD ∧ x < w then
                srcBuf.getD (src.offset (nc / sC) (nc % sC) (hd / sD) (hd % sD) x / 2) none
               else none).isSome) = true
          · simp only [hAll, ↓reduceIte, bind, Except.bind]
          · simp only [hAll, bind, Except.bind, pure, Except.pure,
              hSim.l2Eq, hSim.src1Eq, hSim.src2Eq, hSim.resEq]
            exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => Or.inl h⟩
      | s2 t =>
        exact ⟨d, outWritten, W, rfl, hSim, fun h => Or.inl h⟩
      | c t =>
        dsimp only
        rw [hSim.src1Eq]
        cases m.src1Buf t with
        | none => rfl
        | some readOpt =>
          cases dst.target with
          | l2 =>
            simp only [bind, Except.bind, pure, Except.pure, hSim.l2Eq, hSim.src2Eq, hSim.resEq]
            exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => Or.inl h⟩
          | inputSurf _ _ | outputSurf _ _ | scratch _ =>
            simp only [bind, Except.bind, pure, Except.pure, hSim.l2Eq, hSim.src2Eq, hSim.resEq]
            exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => Or.inl h⟩
      | r t =>
        dsimp only
        exact donSim_r_peRed_step (t := t) (sN := sN) (sC := sC) (dst := dst)
          (Q := microWritesOutputAddr ops out0.sect.addr (.r t)) hin hSim
          (fun hEx => by simp [microWritesOutputAddr, hOp, opDstTarget, hEx])
    | neChannelReduce cin h w kind src dst srcStage? dstStage? =>
      cases opM with
      | s1 t =>
        dsimp only
        have hReadEq := donSim_readBuf_eq hin hNd hSim hOpWf.2.2.2.2.2.2.2.2.2.1
          (fun hW sp hEq => hNoRead hW (by simp [microReadsInputAddr, hOp, opSrc1Target, hEq]))
        rw [hReadEq]
        cases m.prog.readBuf src.target with
        | error _ => rfl
        | ok srcBuf =>
          by_cases hAll : (!allCoords cin h w fun ch y x =>
              (if ch < cin ∧ y < h ∧ x < w then srcBuf.getD (src.port.offset ch y x / 2) none else none).isSome) = true
          · simp only [hAll, ↓reduceIte, bind, Except.bind]
          · simp only [hAll, bind, Except.bind, pure, Except.pure,
              hSim.l2Eq, hSim.src1Eq, hSim.src2Eq, hSim.resEq]
            exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => Or.inl h⟩
      | s2 t =>
        exact ⟨d, outWritten, W, rfl, hSim, fun h => Or.inl h⟩
      | c t =>
        dsimp only
        rw [hSim.src1Eq]
        cases m.src1Buf t with
        | none => rfl
        | some readOpt =>
          cases dst.target with
          | l2 =>
            simp only [bind, Except.bind, pure, Except.pure, hSim.l2Eq, hSim.src2Eq, hSim.resEq]
            exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => Or.inl h⟩
          | inputSurf _ _ | outputSurf _ _ | scratch _ =>
            simp only [bind, Except.bind, pure, Except.pure, hSim.l2Eq, hSim.src2Eq, hSim.resEq]
            exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => Or.inl h⟩
      | r t =>
        dsimp only
        exact donSim_r_step (t := t) (c := 1) (h := h) (w := w) (dst := dst)
          (Q := microWritesOutputAddr ops out0.sect.addr (.r t)) hin hSim
          (fun hEx => by simp [microWritesOutputAddr, hOp, opDstTarget, hEx])
    | neView batchN c h w transposeCW src dst srcStage? dstStage? =>
      cases opM with
      | s1 t =>
        dsimp only
        have hReadEq := donSim_readBuf_eq hin hNd hSim hOpWf.2.2.2.2.2.2.2.2.2.2.1
          (fun hW sp hEq => hNoRead hW (by simp [microReadsInputAddr, hOp, opSrc1Target, hEq]))
        rw [hReadEq]
        cases m.prog.readBuf src.target with
        | error _ => rfl
        | ok srcBuf =>
          by_cases hAll : (!allCoords (batchN * c) h w fun nc y x =>
              (if nc < batchN * c ∧ y < h ∧ x < w then
                srcBuf.getD (src.offset (nc / c) (nc % c) y x / 2) none
               else none).isSome) = true
          · simp only [hAll, ↓reduceIte, bind, Except.bind]
          · simp only [hAll, bind, Except.bind, pure, Except.pure,
              hSim.l2Eq, hSim.src1Eq, hSim.src2Eq, hSim.resEq]
            exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => Or.inl h⟩
      | s2 t =>
        exact ⟨d, outWritten, W, rfl, hSim, fun h => Or.inl h⟩
      | c t =>
        dsimp only
        rw [hSim.src1Eq]
        cases m.src1Buf t with
        | none => rfl
        | some readOpt =>
          cases dst.target with
          | l2 =>
            simp only [bind, Except.bind, pure, Except.pure, hSim.l2Eq, hSim.src2Eq, hSim.resEq]
            exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => Or.inl h⟩
          | inputSurf _ _ | outputSurf _ _ | scratch _ =>
            simp only [bind, Except.bind, pure, Except.pure, hSim.l2Eq, hSim.src2Eq, hSim.resEq]
            exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => Or.inl h⟩
      | r t =>
        dsimp only
        exact donSim_r_neView_step (t := t) (batchN := batchN)
          (outC := (if transposeCW = true then (w, c) else (c, w)).1) (h := h)
          (outW := (if transposeCW = true then (w, c) else (c, w)).2)
          (dst := dst) (Q := microWritesOutputAddr ops out0.sect.addr (.r t)) hin hSim
          (fun hEx => by simp [microWritesOutputAddr, hOp, opDstTarget, hEx])
    | neMatmul b mm k n scaleBits kern src dst srcStage? dstStage? =>
      cases opM with
      | s1 t =>
        dsimp only
        have hReadKernEq := donSim_readBuf_eq hin hNd hSim hOpWf.2.2.2.2.2.2.2.2.2.2.2.1
          (fun hW sp hEq => hNoRead hW (by simp [microReadsInputAddr, hOp, opKernTarget?, hEq]))
        have hReadSrcEq := donSim_readBuf_eq hin hNd hSim hOpWf.2.2.2.2.2.2.2.2.2.2.2.2.1
          (fun hW sp hEq => hNoRead hW (by simp [microReadsInputAddr, hOp, opSrc1Target, hEq]))
        rw [hReadKernEq, hReadSrcEq]
        cases m.prog.readBuf kern.target with
        | error _ => rfl
        | ok kernBuf =>
          by_cases hAllA : (!allCoords b mm k fun bi mi ki =>
              (if bi < b ∧ mi < mm ∧ ki < k then kernBuf.getD (kern.offset bi mi ki / 2) none else none).isSome) = true
          · simp only [hAllA, ↓reduceIte, bind, Except.bind]
          · simp only [hAllA]
            cases m.prog.readBuf src.target with
            | error _ => rfl
            | ok srcBuf =>
              by_cases hAllB : (!allCoords b k n fun bi ki ni =>
                  (if bi < b ∧ ki < k ∧ ni < n then srcBuf.getD (src.offset bi ki ni / 2) none else none).isSome) = true
              · simp only [hAllB, ↓reduceIte, Bool.false_eq_true, bind, Except.bind]
              · simp only [hAllB, bind, Except.bind, pure, Except.pure,
                  hSim.l2Eq, hSim.src1Eq, hSim.src2Eq, hSim.resEq]
                exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => Or.inl h⟩
      | s2 t =>
        exact ⟨d, outWritten, W, rfl, hSim, fun h => Or.inl h⟩
      | c t =>
        dsimp only
        rw [hSim.src1Eq, hSim.src2Eq]
        cases m.src1Buf t with
        | none => rfl
        | some readBOpt =>
          cases m.src2Buf t with
          | none => rfl
          | some readAOpt =>
            cases dst.target with
            | l2 =>
              simp only [bind, Except.bind, pure, Except.pure, hSim.l2Eq, hSim.resEq]
              exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => Or.inl h⟩
            | inputSurf _ _ | outputSurf _ _ | scratch _ =>
              simp only [bind, Except.bind, pure, Except.pure, hSim.l2Eq, hSim.resEq]
              exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => Or.inl h⟩
      | r t =>
        dsimp only
        exact donSim_r_neMatmul_step (t := t) (b := b) (mm := mm) (n := n) (dst := dst)
          (Q := microWritesOutputAddr ops out0.sect.addr (.r t)) hin hSim
          (fun hEx => by simp [microWritesOutputAddr, hOp, opDstTarget, hEx])

/-- Multi-step lockstep simulation along any trace `tr` satisfying `NoReadAfterWrite`. -/
private theorem donSim_trace
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {ops : Array DecodedTaskOp} {yInit : Surface UInt16}
    (hin : inIdx < ins.size)
    (hNd : (ins.map (·.sect.addr)).toList.Nodup)
    (hWf : ∀ t (ht : t < ops.size), DecodedTaskOpWf ops[t]) :
    ∀ (tr : List MicroOp) {outWritten : Bool} {W : Nat → Prop}
      {d : DonatedMicroState} {m mEnd : MicroProgState},
      DonSimRel ins inIdx out0 yInit outWritten W d m →
      NoReadAfterWrite ops ins[inIdx].sect.addr out0.sect.addr tr →
      (outWritten = true → ∀ mR ∈ tr, ¬ microReadsInputAddr ops ins[inIdx].sect.addr mR) →
      evalMicroTrace (machineMicroStep ops) tr m = .ok mEnd →
      ∃ dEnd outWrittenEnd WEnd,
        evalMicroTrace (donatedMicroStep ops) tr d = .ok dEnd ∧
        DonSimRel ins inIdx out0 yInit outWrittenEnd WEnd dEnd mEnd
  | [], outWritten, W, d, m, mEnd, hSim, _, _, hEval => by
    cases hEval
    exact ⟨d, outWritten, W, rfl, hSim⟩
  | opM :: rest, outWritten, W, d, m, mEnd, hSim, hNRAW, hNoRem, hEval => by
    simp only [evalMicroTrace, bind, Except.bind] at hEval ⊢
    have hStep := donSim_step hin hNd hWf hSim (fun hW => hNoRem hW opM (by simp))
    cases hM1 : machineMicroStep ops opM m with
    | error e => rw [hM1] at hEval; cases hEval
    | ok m1 =>
      rw [hM1] at hEval hStep
      rcases hStep with ⟨d1, outWritten1, W1, hD1, hSim1, hImp1⟩
      rw [hD1]
      have hNRAWRest : NoReadAfterWrite ops ins[inIdx].sect.addr out0.sect.addr rest := by
        intro trPre trSuf mW hEq hW mR hInSuf
        exact hNRAW (opM :: trPre) trSuf mW (by simp [hEq]) hW mR hInSuf
      have hNoRem1 : outWritten1 = true → ∀ mR ∈ rest, ¬ microReadsInputAddr ops ins[inIdx].sect.addr mR := by
        intro hW1 mR hInRest
        rcases hImp1 hW1 with hW0 | hWriteOp
        · exact hNoRem hW0 mR (by simp [hInRest])
        · exact hNRAW [] rest opM rfl hWriteOp mR hInRest
      exact donSim_trace hin hNd hWf rest hSim1 hNRAWRest hNoRem1 hEval

-- ============================================================================
-- 7. Helper: `surfaceOf` Is `none` Outside Valid Coordinates
-- ============================================================================

private theorem surfRow_even (d : TensorDims) : surfRow d % 2 = 0 := by
  have h64 := alignUp64_dvd (2 * d.w)
  unfold surfRow
  omega

private theorem surfPlane_even (d : TensorDims) : surfPlane d % 2 = 0 := by
  unfold surfPlane
  rw [Nat.mul_mod, surfRow_even d]
  simp

/-- If `yHwx` is defined (`isSome`) at every valid `(ch, r, col)` coordinate of `d`, then
    every cell where `yHwx` is `none` is also `none` in `surfaceOf d x`. -/
theorem surfaceOf_none_outside_defined {d : TensorDims} (x : Tensor UInt16 d)
    {yHwx : Surface UInt16}
    (hDef : ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w), (elem d yHwx ch r col).isSome = true) :
    ∀ idx, yHwx.getD idx none = none → (surfaceOf d x).getD idx none = none := by
  intro idx hNone
  unfold surfaceOf
  by_cases hlt : idx < surfSpan d / 2
  · have hGet : (Array.ofFn (n := surfSpan d / 2) fun i =>
        let b := 2 * i.val
        let ch := b / surfPlane d
        let r := b % surfPlane d / surfRow d
        let xb := b % surfPlane d % surfRow d
        if h : ch < d.c ∧ r < d.h ∧ xb / 2 < d.w then
          some (x ⟨ch, h.1⟩ ⟨r, h.2.1⟩ ⟨xb / 2, h.2.2⟩)
        else
          none).getD idx none =
        if h : 2 * idx / surfPlane d < d.c ∧ 2 * idx % surfPlane d / surfRow d < d.h ∧
            2 * idx % surfPlane d % surfRow d / 2 < d.w then
          some (x ⟨2 * idx / surfPlane d, h.1⟩ ⟨2 * idx % surfPlane d / surfRow d, h.2.1⟩
            ⟨2 * idx % surfPlane d % surfRow d / 2, h.2.2⟩)
        else none := by
      simp [Array.getD, hlt]
    rw [hGet]
    split
    · rename_i h
      exfalso
      have hDiv1 : 2 * idx = (2 * idx / surfPlane d) * surfPlane d + 2 * idx % surfPlane d := by
        have hdm := Nat.div_add_mod (2 * idx) (surfPlane d)
        rw [Nat.mul_comm] at hdm
        exact hdm.symm
      have hDiv2 : 2 * idx % surfPlane d =
          (2 * idx % surfPlane d / surfRow d) * surfRow d + 2 * idx % surfPlane d % surfRow d := by
        have hdm := Nat.div_add_mod (2 * idx % surfPlane d) (surfRow d)
        rw [Nat.mul_comm] at hdm
        exact hdm.symm
      have hEvenP := surfPlane_even d
      have hEvenR := surfRow_even d
      have hMulEven1 : ((2 * idx / surfPlane d) * surfPlane d) % 2 = 0 := by
        rw [Nat.mul_mod, hEvenP]; simp
      have hMulEven2 : ((2 * idx % surfPlane d / surfRow d) * surfRow d) % 2 = 0 := by
        rw [Nat.mul_mod, hEvenR]; simp
      have hEvenXb : (2 * idx % surfPlane d % surfRow d) % 2 = 0 := by omega
      have hOff : surfOffset d (2 * idx / surfPlane d) (2 * idx % surfPlane d / surfRow d)
          (2 * idx % surfPlane d % surfRow d / 2) = 2 * idx := by
        unfold surfOffset
        omega
      have hElem := hDef ⟨2 * idx / surfPlane d, h.1⟩
        ⟨2 * idx % surfPlane d / surfRow d, h.2.1⟩
        ⟨2 * idx % surfPlane d % surfRow d / 2, h.2.2⟩
      unfold elem at hElem
      rw [hOff, Nat.mul_div_right _ (by omega), hNone] at hElem
      cases hElem
    · rfl
  · simp [Array.getD, hlt]

-- ============================================================================
-- 8. Top-Level Aliased-BO Buffer Donation Concurrent Soundness Theorems
-- ============================================================================

/-- Core simulation theorem: for any HWX program passing `validateDonationsHwxRaw` and
    `verifyHwxTasksWithFootprints`, every complete concurrent trace evaluates under
    `runProgramConcurrent` to `.ok #[yHwx]` AND under `runProgramConcurrentDonated` to
    `.ok #[yDon]` with `yDon.size = yHwx.size`, agreeing on every defined cell of `yHwx`,
    and agreeing on every unwritten cell with `inputs[inIdx]` (when donated). -/
private theorem runProgramConcurrentDonated_core
    {aneIn : AneProgram} {hwx : ByteArray} {info : HwxInfo}
    {machineDonations : Array (Nat × Nat)}
    {summary : TaskVerifySummary} {fps : Array VerifiedTaskFootprint}
    {inputs : Array (Machine.Surface UInt16)} {yHwx : Machine.Surface UInt16}
    {tr : List MicroOp} {stEnd : ConcState}
    (hDon : validateDonationsHwxRaw aneIn hwx info machineDonations = .ok ())
    (hVer : verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps))
    (hRun : Machine.runProgram hwx info inputs = .ok #[yHwx])
    (hTr : ConcTrace fps initConcState tr stEnd)
    (hDone : allDone fps.size stEnd) :
    runProgramConcurrent hwx info inputs tr = .ok #[yHwx] ∧
    ∃ yDon,
      runProgramConcurrentDonated hwx info aneIn.donations.toList inputs tr = .ok #[yDon] ∧
      yDon.size = yHwx.size ∧
      (∀ idx, (yHwx.getD idx none).isSome = true → yDon.getD idx none = yHwx.getD idx none) ∧
      (∀ inIdx outIdx, (inIdx, outIdx) ∈ aneIn.donations.toList →
        ∀ idx, yHwx.getD idx none = none →
          yDon.getD idx none = none ∨ yDon.getD idx none = inputs[inIdx]!.getD idx none) := by
  have hConc : runProgramConcurrent hwx info inputs tr = .ok #[yHwx] :=
    runProgramConcurrent_eq_runProgram hwx info summary fps inputs #[yHwx] hVer hRun tr stEnd hTr hDone
  rcases validateDonationsHwxRaw_elim hDon hVer with ⟨hEmpty, _⟩ | hSingle
  · refine ⟨hConc, yHwx, ?_, rfl, fun _ _ => rfl, fun _ _ hm => by simp [hEmpty] at hm⟩
    rw [hEmpty]; simp [runProgramConcurrentDonated_nil, hConc]
  · rcases hSingle with ⟨desc, inIdx, _, _, hDonList, hOut1, hInSz, hOutSz,
      hin, hinD, hout, houtD, hSpanEq, _, hAllHB⟩
    obtain ⟨text, tasks, ops, hText, hTasks, hDecOps, hFpsSz, hOpsSz, _, _, hWf, hFp⟩ :=
      verifyHwxTasksWithFootprints_ops_footprint hVer hRun
    have hOpsFpsSz : ops.size = fps.size := by omega
    -- Extract the concrete `evalMicroTrace` from `hConc`
    have hConcUnf := hConc
    unfold runProgramConcurrent at hConcUnf
    rw [hText] at hConcUnf
    dsimp only [bind, Except.bind] at hConcUnf
    rw [hTasks] at hConcUnf
    dsimp only [bind, Except.bind] at hConcUnf
    split at hConcUnf; · cases hConcUnf
    rename_i hTasksPos
    split at hConcUnf; · cases hConcUnf
    rename_i hInNd
    have hInNd' : ((info.surfaces.filter (·.direction == .input)).map (·.sect.addr)).toList.Nodup := by
      simpa using hInNd
    split at hConcUnf; · cases hConcUnf
    rename_i hOutNd
    split at hConcUnf; · cases hConcUnf
    rename_i hInputsSz
    have hInputsSz' : inputs.size = (info.surfaces.filter (·.direction == .input)).size := by
      simpa using hInputsSz
    split at hConcUnf; · cases hConcUnf
    rename_i hSurfSizes
    have hSurfSizesAll : ((info.surfaces.filter (·.direction == .input)).zip inputs).all
        (fun p => p.2.size == p.1.span.toNat / 2) = true := by
      simpa using hSurfSizes
    rw [hDecOps] at hConcUnf
    dsimp only [bind, Except.bind, pure, Except.pure] at hConcUnf
    cases hEvalM : evalMicroTrace (machineMicroStep ops) tr _ with
    | error e => rw [hEvalM] at hConcUnf; cases hConcUnf
    | ok mEnd =>
      rw [hEvalM] at hConcUnf
      simp only [Except.ok.injEq] at hConcUnf
      -- Establish `NoReadAfterWrite` and initial `DonSimRel`
      let ins := info.surfaces.filter (·.direction == .input)
      let outs := info.surfaces.filter (·.direction == .output)
      let out0 := outs[0]
      have hOutsEq : outs = #[out0] := by
        apply Array.ext
        · simp [outs, hOutSz]
        · intro j hj1 hj2
          have hj0 : j = 0 := by simp [outs, hOutSz] at hj1; omega
          subst hj0; rfl
      have hInIdxLtInputs : inIdx < inputs.size := by omega
      let yInit := inputs[inIdx]
      have hYInitSz : yInit.size = out0.span.toNat / 2 := by
        have hAll := Array.all_eq_true.mp hSurfSizesAll
        have hZipLt : inIdx < (ins.zip inputs).size := by simp [ins, hInputsSz', hin]
        have hAt := hAll inIdx hZipLt
        have hEqZ : (ins.zip inputs)[inIdx] = (ins[inIdx], inputs[inIdx]) := by simp
        rw [hEqZ] at hAt
        have hSz1 : inputs[inIdx].size = ins[inIdx].span.toNat / 2 := by simpa using hAt
        rw [hSpanEq] at hSz1
        exact hSz1
      have hInitOutM : outs.map (fun s => (s, Array.replicate (s.span.toNat / 2) (none : Option UInt16))) =
          #[(out0, Array.replicate (out0.span.toNat / 2) none)] := by
        rw [hOutsEq]; simp
      have hInitOutD :
          (Array.ofFn (n := outs.size) fun oi =>
            let s := outs[oi]
            match [(inIdx, 0)].find? (fun d => d.2 == oi.val && d.1 < inputs.size) with
            | some (ii, _) =>
              if h : ii < inputs.size then (s, inputs[ii])
              else (s, Array.replicate (s.span.toNat / 2) none)
            | none => (s, Array.replicate (s.span.toNat / 2) none)) =
          #[(out0, yInit)] := by
        apply Array.ext
        · simp [outs, hOutSz]
        · intro j hj1 hj2
          have hj0 : j = 0 := by simp [outs, hOutSz] at hj1; omega
          subst hj0
          simp [out0, yInit, hInIdxLtInputs]
      let st0M : ProgState := {
        inputs := ins.zip inputs
        outputs := outs.map fun s => (s, Array.replicate (s.span.toNat / 2) none)
        l2 := #[]
        scratch := #[]
      }
      let st0D : ProgState := {
        inputs := ins.zip inputs
        outputs := #[(out0, yInit)]
        l2 := #[]
        scratch := #[]
      }
      have hSim0 : DonSimRel ins inIdx out0 yInit false (fun _ => False)
          { base := initMicroProgState st0D, donations := [(inIdx, 0)] }
          (initMicroProgState st0M) :=
        { donEq := rfl
          l2Eq := rfl
          scratchEq := rfl
          src1Eq := rfl
          src2Eq := rfl
          resEq := rfl
          inSzM := by simp [initMicroProgState, st0M, ins, hInputsSz']
          inSzD := by simp [initMicroProgState, st0D, ins, hInputsSz']
          inSurfM := fun j hj => by simp [initMicroProgState, st0M]
          inSurfD := fun j hj => by simp [initMicroProgState, st0D]
          inAgreeNe := fun j hj _ => rfl
          inAgreeBefore := fun _ => rfl
          inInitVal := fun _ => by simp [initMicroProgState, st0M, yInit]
          outShape := ⟨yInit, Array.replicate (out0.span.toNat / 2) none,
            rfl, hInitOutM, by simp [hYInitSz], by simp [hYInitSz], fun _ => rfl,
            fun idx => ⟨fun h => False.elim h, fun _ => ⟨by simp [Array.getD], rfl⟩⟩⟩ }
      have hNRAW := donated_no_read_after_write hOpsFpsSz hWf hFp hAllHB hTr
      obtain ⟨dEnd, _, WEnd, hEvalD, hSimEnd⟩ :=
        donSim_trace hin hInNd' hWf tr hSim0 hNRAW (fun hF => by cases hF) hEvalM
      obtain ⟨yD, yM, hOutD', hOutM', hYSz', _, _, hYCells'⟩ := hSimEnd.outShape
      have hYMEq : yM = yHwx := by
        rw [hOutM'] at hConcUnf
        have h0 := congrArg (fun a => a[0]?) hConcUnf
        simp at h0
        exact h0
      subst hYMEq
      -- Unfold `runProgramConcurrentDonated` and finish
      refine ⟨hConc, yD, ?_, hYSz', ?_, ?_⟩
      · unfold runProgramConcurrentDonated
        rw [hText]
        dsimp only [bind, Except.bind]
        rw [hTasks]
        simp only [hTasksPos, hInNd, hOutNd, hInputsSz, hSurfSizes, ↓reduceIte]
        rw [hDonList]
        have hOutEq : (Array.ofFn (n := outs.size) fun oi =>
            let s := outs[oi]
            match [(inIdx, 0)].find? (fun d => d.2 == oi.val && d.1 < inputs.size) with
            | some (ii, _) =>
              if h : ii < inputs.size then (s, inputs[ii])
              else (s, Array.replicate (s.span.toNat / 2) none)
            | none => (s, Array.replicate (s.span.toNat / 2) none)) = #[(out0, yInit)] := hInitOutD
        change (decodeProgramOps hwx info tasks >>= fun ops' =>
          evalMicroTrace (donatedMicroStep ops') tr
            { base := initMicroProgState {
                inputs := ins.zip inputs
                outputs := Array.ofFn (n := outs.size) fun oi =>
                  let s := outs[oi]
                  match [(inIdx, 0)].find? (fun d => d.2 == oi.val && d.1 < inputs.size) with
                  | some (ii, _) =>
                    if h : ii < inputs.size then (s, inputs[ii])
                    else (s, Array.replicate (s.span.toNat / 2) none)
                  | none => (s, Array.replicate (s.span.toNat / 2) none)
                l2 := #[]
                scratch := #[] }
              donations := [(inIdx, 0)] } >>= fun dEnd' =>
          pure (dEnd'.base.prog.outputs.map Prod.snd)) = .ok #[yD]
        rw [hOutEq, hDecOps]
        dsimp only [bind, Except.bind, pure, Except.pure]
        rw [hEvalD]
        dsimp only
        rw [hOutD']
        simp
      · intro idx hSome
        by_cases hW : WEnd idx
        · exact (hYCells' idx).1 hW
        · exfalso
          rw [((hYCells' idx).2 hW).1] at hSome
          cases hSome
      · intro inIdx' outIdx' hMem idx hNone
        rw [hDonList, List.mem_singleton, Prod.mk.injEq] at hMem
        rcases hMem with ⟨rfl, rfl⟩
        by_cases hW : WEnd idx
        · left; rw [(hYCells' idx).1 hW, hNone]
        · right
          rw [getElem!_pos inputs _ hInIdxLtInputs]
          exact ((hYCells' idx).2 hW).2

/-- Unconditional cell-agreement soundness for aliased-BO buffer donations:
    for any HWX program passing `validateDonationsHwxRaw` and `verifyHwxTasksWithFootprints`,
    every complete concurrent trace produces an output surface `yDon` of the exact same size
    as `yHwx` that agrees with `yHwx` on every defined (`isSome`) cell. -/
theorem runProgramConcurrentDonated_defined_cells_agree
    {aneIn : AneProgram} {hwx : ByteArray} {info : HwxInfo}
    {machineDonations : Array (Nat × Nat)}
    {summary : TaskVerifySummary} {fps : Array VerifiedTaskFootprint}
    {inputs : Array (Machine.Surface UInt16)} {yHwx : Machine.Surface UInt16}
    {tr : List MicroOp} {stEnd : ConcState}
    (hDon : validateDonationsHwxRaw aneIn hwx info machineDonations = .ok ())
    (hVer : verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps))
    (hRun : Machine.runProgram hwx info inputs = .ok #[yHwx])
    (hTr : ConcTrace fps initConcState tr stEnd)
    (hDone : allDone fps.size stEnd) :
    runProgramConcurrent hwx info inputs tr = .ok #[yHwx] ∧
    ∃ yDon,
      runProgramConcurrentDonated hwx info aneIn.donations.toList inputs tr = .ok #[yDon] ∧
      yDon.size = yHwx.size ∧
      ∀ idx, (yHwx.getD idx none).isSome = true → yDon.getD idx none = yHwx.getD idx none := by
  obtain ⟨hConc, yDon, hDonRun, hSz, hAgree, _⟩ :=
    runProgramConcurrentDonated_core hDon hVer hRun hTr hDone
  exact ⟨hConc, yDon, hDonRun, hSz, hAgree⟩

/-- Exact aliased-BO buffer donation concurrent soundness:
    whenever every donated input surface has `none` at every cell where `yHwx` is `none`,
    every complete concurrent trace evaluates under BOTH `runProgramConcurrent` AND
    `runProgramConcurrentDonated` to the exact same `.ok #[yHwx]`. -/
theorem runProgramConcurrentDonated_eq_runProgram
    {aneIn : AneProgram} {hwx : ByteArray} {info : HwxInfo}
    {machineDonations : Array (Nat × Nat)}
    {summary : TaskVerifySummary} {fps : Array VerifiedTaskFootprint}
    {inputs : Array (Machine.Surface UInt16)} {yHwx : Machine.Surface UInt16}
    {tr : List MicroOp} {stEnd : ConcState}
    (hDon : validateDonationsHwxRaw aneIn hwx info machineDonations = .ok ())
    (hVer : verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps))
    (hRun : Machine.runProgram hwx info inputs = .ok #[yHwx])
    (hCellNone : ∀ inIdx outIdx, (inIdx, outIdx) ∈ aneIn.donations.toList →
      ∀ idx, yHwx.getD idx none = none → inputs[inIdx]!.getD idx none = none)
    (hTr : ConcTrace fps initConcState tr stEnd)
    (hDone : allDone fps.size stEnd) :
    runProgramConcurrent hwx info inputs tr = .ok #[yHwx] ∧
    runProgramConcurrentDonated hwx info aneIn.donations.toList inputs tr = .ok #[yHwx] := by
  obtain ⟨hConc, yDon, hDonRun, hSz, hAgree, hUnwritten⟩ :=
    runProgramConcurrentDonated_core hDon hVer hRun hTr hDone
  have hEq : yDon = yHwx := by
    apply Array.ext
    · exact hSz
    · intro idx hi1 hi2
      have hGetEq : yDon.getD idx none = yHwx.getD idx none := by
        cases hy : yHwx.getD idx none with
        | some v => exact (hAgree idx (by simp [hy])).trans hy
        | none =>
          cases hList : aneIn.donations.toList with
          | nil =>
            have hEmpty : aneIn.donations = #[] := by
              cases hA : aneIn.donations with | mk l => simp [hA] at hList; subst hList; rfl
            rw [hEmpty] at hDonRun
            simp [runProgramConcurrentDonated_nil, hConc] at hDonRun
            rw [← hDonRun, hy]
          | cons p _ =>
            rcases hUnwritten p.1 p.2 (by simp [hList]) idx hy with hN | hIn
            · exact hN
            · rw [hIn, hCellNone p.1 p.2 (by simp [hList]) idx hy]
      simpa [Array.getD, hi1, hi2] using hGetEq
  rw [hEq] at hDonRun
  exact ⟨hConc, hDonRun⟩

/-- End-to-end multi-output DAG aliased-BO buffer donation concurrent soundness:
    combines `validateMultiDagHwx_sound`, `validateDonationsHwxRaw`, and
    `verifyHwxTasksWithFootprints`, automatically discharging the unwritten-cell condition
    for `desc.inputSurfaces xs` via `surfaceOf_none_outside_defined`. -/
theorem runProgramConcurrentDonated_eq_runProgram_multiDag
    {aneIn : AneProgram} {desc : MultiDagAneDesc}
    {hwx : ByteArray} {info : HwxInfo}
    {machineDonations : Array (Nat × Nat)}
    {summary : TaskVerifySummary} {fps : Array VerifiedTaskFootprint}
    (hDesc : extractMultiDagAne? aneIn = some desc)
    (hMulti : validateMultiDagHwx aneIn hwx info true = .ok ())
    (hDon : validateDonationsHwxRaw aneIn hwx info machineDonations = .ok ())
    (hVer : verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps))
    (xs : desc.Inputs)
    {tr : List MicroOp} {stEnd : ConcState}
    (hTr : ConcTrace fps initConcState tr stEnd)
    (hDone : allDone fps.size stEnd) :
    ∃ yHwx,
      Machine.runProgram hwx info (desc.inputSurfaces xs) = .ok #[yHwx] ∧
      runProgramConcurrent hwx info (desc.inputSurfaces xs) tr = .ok #[yHwx] ∧
      runProgramConcurrentDonated hwx info aneIn.donations.toList (desc.inputSurfaces xs) tr = .ok #[yHwx] ∧
      ∀ (oi : Fin desc.outputs.size)
        (ch : Fin desc.outputs[oi].dims.c) (r : Fin desc.outputs[oi].dims.h) (col : Fin desc.outputs[oi].dims.w),
        elemAt desc.outputs[oi].dims (packedOutOffset desc.outputs oi.val) yHwx ch r col =
          some (desc.eval (extractMultiDagAne_valid hDesc) xs oi ch r col) := by
  obtain ⟨yHwx, hRun, hElems⟩ := validateMultiDagHwx_sound aneIn hwx info true desc hDesc hMulti xs
  have hCellNone : ∀ inIdx outIdx, (inIdx, outIdx) ∈ aneIn.donations.toList →
      ∀ idx, yHwx.getD idx none = none →
        (desc.inputSurfaces xs)[inIdx]!.getD idx none = none := by
    intro inIdx outIdx hMem idx hNone
    rcases validateDonationsHwxRaw_elim hDon hVer with ⟨hEmpty, _⟩ | hSingle
    · simp [hEmpty] at hMem
    · rcases hSingle with ⟨desc', inIdx', hDesc', _, hDonList, _, _, _,
        _, hinD', _, houtD', _, hDimsEq, _⟩
      rw [hDesc] at hDesc'; cases hDesc'
      rw [hDonList, List.mem_singleton, Prod.mk.injEq] at hMem
      rcases hMem with ⟨rfl, rfl⟩
      have hSurfAt : (desc.inputSurfaces xs)[inIdx]! = surfaceOf desc.inputs[inIdx].dims (xs ⟨inIdx, hinD'⟩) := by
        simp [MultiDagAneDesc.inputSurfaces, getElem!_pos, hinD']
      rw [hSurfAt]
      have hDef : ∀ (ch : Fin desc.outputs[0].dims.c) (r : Fin desc.outputs[0].dims.h)
          (col : Fin desc.outputs[0].dims.w), (elem desc.outputs[0].dims yHwx ch r col).isSome = true := by
        intro ch r col
        have hE := hElems ⟨0, houtD'⟩ ch r col
        rw [packedOutOffset_zero, elemAt_zero_eq_elem] at hE
        exact Option.isSome_iff_exists.mpr ⟨_, hE⟩
      have hDefIn : ∀ (ch : Fin desc.inputs[inIdx].dims.c) (r : Fin desc.inputs[inIdx].dims.h)
          (col : Fin desc.inputs[inIdx].dims.w),
          (elem desc.inputs[inIdx].dims yHwx ch r col).isSome = true := by
        rw [hDimsEq]; exact hDef
      exact surfaceOf_none_outside_defined (xs ⟨inIdx, hinD'⟩) hDefIn idx hNone
  obtain ⟨hConc, hDonRun⟩ :=
    runProgramConcurrentDonated_eq_runProgram hDon hVer hRun hCellNone hTr hDone
  exact ⟨yHwx, hRun, hConc, hDonRun, hElems⟩

end Vane.Proofs.V2
