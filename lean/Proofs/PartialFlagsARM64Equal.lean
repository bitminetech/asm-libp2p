import Requirements.PartialFlagsARM64Equal
import Proofs.PartialFlagsARM64Path
import Proofs.PartialFlagsARM64Schedule

namespace Libp2p.PartialFlags.ARM64
open Arm64 Libp2p.VarintLength.ARM64

private theorem contains_add (base : Word) (extent offset width : Nat) (j : Fin width)
    (fits : offset + width ≤ extent) :
    Contains base extent (base + BitVec.ofNat 64 offset + BitVec.ofNat 64 j.val) :=
  ⟨⟨offset + j.val, by have := j.isLt; omega⟩, by simp [PartialFlags.offset, BitVec.ofNat_add, BitVec.add_assoc]⟩

set_option linter.unusedSimpArgs false

private theorem activeRead (i : Input) (site : Nat) (inside : site ∈ path i) (bound : 2 ≤ site)
    (notTail : site < 20) : i.enabled ≠ 0#64 := by
  intro disabled
  simp [path, disabled] at inside
  omega

private theorem topicRead (i : Input) (site : Nat) (inside : site ∈ path i)
    (above : 10 ≤ site) (below : site < 20) :
    i.enabled ≠ 0#64 ∧ negotiated i.capability = true := by
  have enabled := activeRead i site inside (by omega) below
  refine ⟨enabled, ?_⟩
  cases matchBit : negotiated i.capability
  · simp [path, enabled, matchBit] at inside
    omega
  · rfl

private theorem read_bounded {base : Word} {s : State} {bytes : Nat}
    (entry : CallBoundary base s bytes) {event : Observation}
    (seen : event ∈ trace base (input s)) {p : Word} {n : Nat}
    (read : Access.read p n ∈ event.2) (j : Fin n) :
    Contains (s.readReg64 .x0) bytes (p + BitVec.ofNat 64 j.val) ∨
      Contains (s.readReg64 .x1) 16 (p + BitVec.ofNat 64 j.val) := by
  obtain ⟨site, inPath, rfl⟩ := List.mem_map.mp seen
  have bounded : site < 24 := by
    unfold path at inPath
    split at inPath
    · simp at inPath
      omega
    · split at inPath <;> simp at inPath <;> omega
  have header := entry.layout.header
  have peerBounds : 7 ∈ path (input s) →
      let i := input s
      i.peerTable.toNat + i.peer.toNat * peerRecordBytes + peerFlagsOffset + 8 ≤ bytes := by
    intro member
    have active := activeRead (input s) 7 member (by decide) (by decide)
    exact peer_read_fits (entry.layout.activeTables active) (entry.layout.activePeer active)
  have subBounds : 17 ∈ path (input s) →
      let i := input s
      i.subscriptionTable.toNat + (i.peer.toNat * i.topicCount.toNat + i.topic.toNat) *
        subscriptionRecordBytes + 8 ≤ bytes := by
    intro member
    obtain ⟨enabled, supported⟩ := topicRead (input s) 17 member (by decide) (by decide)
    exact subscription_read_fits (entry.layout.activeTables enabled) (entry.layout.activePeer enabled)
      (entry.layout.activeTopic enabled supported)
  have sites : site = 0 ∨ site = 1 ∨ site = 2 ∨ site = 3 ∨ site = 4 ∨ site = 5 ∨ site = 6 ∨ site = 7 ∨ site = 8 ∨ site = 9 ∨ site = 10 ∨ site = 11 ∨ site = 12 ∨ site = 13 ∨ site = 14 ∨ site = 15 ∨ site = 16 ∨ site = 17 ∨ site = 18 ∨ site = 19 ∨ site = 20 ∨ site = 21 ∨ site = 22 ∨ site = 23 := by omega
  rcases sites with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [projected, Access.read.injEq] at read
  · obtain ⟨rfl, rfl⟩ := read
    exact Or.inl (contains_add _ _ stateConfigOffset 8 j (by
      unfold stateConfigOffset stateSubscriptionTableOffset at *; omega))
  · obtain ⟨rfl, rfl⟩ := read
    exact Or.inr ⟨⟨j.val, by have := j.isLt; omega⟩, rfl⟩
  · obtain ⟨rfl, rfl⟩ := read
    exact Or.inl (contains_add _ _ statePeerTableOffset 8 j (by
      unfold statePeerTableOffset stateSubscriptionTableOffset at *; omega))
  · obtain ⟨rfl, rfl⟩ := read
    exact Or.inl (contains_add _ _ _ 8 j (peerBounds inPath))
  · obtain ⟨rfl, rfl⟩ := read
    exact Or.inl (contains_add _ _ stateTopicCountOffset 8 j (by
      unfold stateTopicCountOffset stateSubscriptionTableOffset at *; omega))
  · obtain ⟨rfl, rfl⟩ := read
    exact Or.inr (contains_add _ _ topicQueryOffset 8 j (by decide))
  · obtain ⟨rfl, rfl⟩ := read
    exact Or.inl (contains_add _ _ stateSubscriptionTableOffset 8 j header)
  · obtain ⟨rfl, rfl⟩ := read
    exact Or.inl (contains_add _ _ _ 8 j (subBounds inPath))

private theorem traceLength (s : State) (base : Word) : (trace base (input s)).length ≤ 23 := by
  simp only [trace, List.length_map, path]
  split <;> try decide
  split <;> decide

private theorem traceWrite (base : Word) (s : State) :
    ∃ event ∈ trace base (input s), Access.write (input s).output 8 ∈ event.2 := by
  refine ⟨projected base (input s) 21, List.mem_map.mpr ⟨21, ?_, rfl⟩, by simp [projected]⟩
  unfold path
  split <;> try decide
  split <;> decide

private theorem observed_sites {base : Word} {s : State} {path : List Nat}
    (located : Located base s path) {event : Observation} (seen : event ∈ observePath s path) :
    ∃ i : Fin 24, event.1 = base + BitVec.ofNat 64 (4 * i.val) := by
  induction path generalizing s with
  | nil => cases seen
  | cons i rest ih =>
    obtain ⟨bound, pc, grant, image, running, next⟩ := located
    simp only [observePath, List.mem_cons] at seen
    rcases seen with rfl | later
    · exact ⟨⟨i, bound⟩, pc⟩
    · exact ih next later

private theorem observe_length (s : State) (path : List Nat) :
    (observePath s path).length = path.length := by
  induction path generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [observePath, List.length_cons, ih]

private theorem write_cells (s : State) (writes : List Write) (address : Word)
    (separate : ∀ w ∈ writes, address ≠ w.1) :
    (applyStateWrites s writes).mem.cells address = s.mem.cells address := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (applyStateWrites (patchState s w.1 w.2) rest).mem.cells address = _
    rw [ih (patchState s w.1 w.2) (fun z member => separate z (List.mem_cons_of_mem _ member))]
    change (s.mem.write8 w.1 w.2).cells address = _
    simp [Memory.write8, separate w (List.mem_cons_self)]


private theorem run_exact {base : Word} {s : State} {bytes : Nat}
    (entry : CallBoundary base s bytes) : Run base s (roll s (path (input s))) := by
  obtain ⟨location, observations, _⟩ := referenceExecution base s bytes entry
  rw [Run, ← observations]
  exact location.observed

private theorem actual_steps {base : Word} {s : State} {bytes : Nat}
    (entry : CallBoundary base s bytes) :
    StepsN (program base) (trace base (input s)).length s (roll s (path (input s))) := by
  obtain ⟨location, observations, _⟩ := referenceExecution base s bytes entry
  rw [← observations, observe_length]
  exact location.retirement

set_option linter.unusedSimpArgs false in
private theorem step_deterministic (base : BitVec 64) {s left right : State}
    (a : Step (program base) s left) (b : Step (program base) s right) : left = right := by
  have noHooks (pc : BitVec 64) : (program base).externAt? pc = none := rfl
  cases a <;> cases b <;> simp_all [noHooks]

private theorem steps_deterministic (base : BitVec 64) {n : Nat} {s left right : State}
    (a : StepsN (program base) n s left) (b : StepsN (program base) n s right) :
    left = right := by
  induction a generalizing right with
  | refl => cases b; rfl
  | step one rest ih =>
    cases b with
    | step other tail =>
      have same := step_deterministic base one other
      subst same
      exact ih tail

set_option maxHeartbeats 8000000 in
theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s bytes entry
    obtain ⟨_, _, frame, _, status⟩ := referenceExecution base s bytes entry
    exact ⟨_, run_exact entry, status, by
      rw [frame]
      exact read64_after_write64 _ _ _⟩
  · intro base s bytes entry
    obtain ⟨_, _, _, pc, _⟩ := referenceExecution base s bytes entry
    obtain ⟨same, registers⟩ := rollFrame s (path (input s))
      (by
        intro i member
        unfold path at member
        split at member
        · simp at member; omega
        · split at member <;> simp at member <;> omega)
    have sp := congrArg State.sp same
    have live := congrArg State.status same
    exact ⟨_, run_exact entry, pc, sp, live, registers⟩
  · intro base s bytes entry
    obtain ⟨_, _, frame, _, _⟩ := referenceExecution base s bytes entry
    refine ⟨_, run_exact entry, ?_, ?_, fun _ seen _ _ rd j => read_bounded entry seen rd j⟩
    · intro a outside
      rw [frame]
      exact write64_outside _ _ _ _ (fun j eq => outside ⟨j, eq⟩)
    · intro a
      rw [frame]
      simp only [Memory.write64, write8_perm]
  · intro base s bytes entry
    obtain ⟨location, observations, _, pc, _⟩ := referenceExecution base s bytes entry
    have steps := actual_steps entry
    refine ⟨_, run_exact entry, traceLength s base, steps, pc, fun _ other => steps_deterministic base other steps, ?_⟩
    intro event seen
    rw [← observations] at seen
    obtain ⟨i, site⟩ := observed_sites location seen
    rw [site]
    exact (entry.returnOutsideLeaf i).symm
  · intro base s bytes entry slots size apart allowed
    refine ⟨_, run_exact entry, schedule (run_exact entry) slots size apart
      (fun w member => (allowed w member).1), ?_⟩
    intro j
    apply write_cells
    intro w member
    obtain ⟨event, seen, write⟩ := traceWrite base s
    exact (apart w member event seen).2 _ _ (Or.inr write) j
  · intro base s t bytes es et state query output enabled supported cap sub
    refine ⟨_, _, run_exact es, run_exact et, ?_⟩
    unfold trace path
    rw [enabled, supported]
    apply List.map_congr_left
    intro site _
    unfold projected
    change (offset base (4 * site), _) = _
    have sameState : (input s).state = (input t).state := state
    have sameQuery : (input s).query = (input t).query := query
    have sameOutput : (input s).output = (input t).output := output
    simp [sameState, sameQuery, sameOutput, cap, sub]
  · intro base s bytes entry
    obtain ⟨_, _, frame, _, status⟩ := referenceExecution base s bytes entry
    exact ⟨_, run_exact entry, status, frame, (frameFor s).1⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s bytes entry
    exact ⟨_, run_exact entry, actual_steps entry⟩
  · intro base s bytes entry
    have same := (frameFor s).1
    have events := congrArg State.trace same
    exact ⟨_, run_exact entry, events, same⟩

end Libp2p.PartialFlags.ARM64
