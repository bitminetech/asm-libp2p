import Requirements.IpCountARM64Equal
import Proofs.IpCountARM64Trace

namespace Libp2p.IpCount.ARM64
open Arm64 Libp2p.VarintLength.ARM64

private theorem contains_add (base : Word) (extent offset width : Nat) (j : Fin width)
    (fits : offset + width ≤ extent) :
    Contains base extent (base + BitVec.ofNat 64 offset + BitVec.ofNat 64 j.val) :=
  ⟨⟨offset + j.val, by have := j.isLt; omega⟩, by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩

private theorem scan_read_bounded (base state : Word) (key : Key) (cursor extent : Nat) (entries : List Entry)
    (bound : cursor + entries.length * stride ≤ extent)
    {event : Observation} (eventSeen : event ∈ referenceTrace base state key cursor entries)
    {p : Word} {n : Nat} (read : Access.read p n ∈ event.2) (j : Fin n) :
    Contains state extent (p + BitVec.ofNat 64 j.val) := by
  induction entries generalizing cursor with
  | nil =>
    simp only [referenceTrace, List.mem_cons, List.not_mem_nil, or_false] at eventSeen
    subst event
    simp [scanEvent] at read
  | cons entry rest ih =>
    have region : cursor + stride + rest.length * stride ≤ extent := by
      simpa [Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using bound
    have current (seen : event ∈ (segmentSites key entry).map
        (scanEvent base state (BitVec.ofNat 64 cursor))) :
        Contains state extent (p + BitVec.ofNat 64 j.val) := by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp seen
      simp only [scanEvent] at read
      split at read
      · simp only [List.mem_singleton, Access.read.injEq] at read
        obtain ⟨rfl, rfl⟩ := read
        rw [BitVec.add_assoc state, ← BitVec.ofNat_add]
        exact contains_add state extent (cursor + 4) 4 j (by change cursor + 184 + rest.length * 184 ≤ extent at region; omega)
      split at read
      · simp only [List.mem_singleton, Access.read.injEq] at read
        obtain ⟨rfl, rfl⟩ := read
        rw [BitVec.add_assoc state, ← BitVec.ofNat_add]
        exact contains_add state extent (cursor + 96) 8 j (by change cursor + 184 + rest.length * 184 ≤ extent at region; omega)
      split at read
      · simp only [List.mem_singleton, Access.read.injEq] at read
        obtain ⟨rfl, rfl⟩ := read
        rw [BitVec.add_assoc state, ← BitVec.ofNat_add]
        exact contains_add state extent (cursor + 104) 8 j (by change cursor + 184 + rest.length * 184 ≤ extent at region; omega)
      split at read
      · simp only [List.mem_singleton, Access.read.injEq] at read
        obtain ⟨rfl, rfl⟩ := read
        rw [BitVec.add_assoc state, ← BitVec.ofNat_add]
        exact contains_add state extent (cursor + 112) 8 j (by change cursor + 184 + rest.length * 184 ≤ extent at region; omega)
      contradiction
    simp only [referenceTrace] at eventSeen
    rcases List.mem_append.mp eventSeen with here | later
    · exact current here
    · exact ih (cursor + stride) region later

private theorem read_bounded {base : Word} {s : State} {extent table : Nat} {entries : List Entry}
    (entry : CallBoundary base s extent table entries) {event : Observation}
    (seen : event ∈ events base s table entries) {p : Word} {n : Nat}
    (read : Access.read p n ∈ event.2) (j : Fin n) :
    Contains (s.readReg64 .x0) extent (p + BitVec.ofNat 64 j.val) ∨
    Contains (s.readReg64 .x1) 24 (p + BitVec.ofNat 64 j.val) := by
  have tableFits := entry.layout.tableFits
  have header := entry.layout.headerFits
  change 2008 ≤ table at header
  simp only [events, publicObservations, List.mem_append] at seen
  rcases seen with (setup | scan) | tail
  · simp only [setupObservations, List.mem_cons, List.not_mem_nil, or_false] at setup
    rcases setup with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [List.mem_singleton, Access.read.injEq] at read
      obtain ⟨rfl, rfl⟩ := read
      exact Or.inl (contains_add _ _ 1328 8 j (by omega))
    · simp only [List.mem_singleton, Access.read.injEq] at read
      obtain ⟨rfl, rfl⟩ := read
      exact Or.inl (contains_add _ _ 1336 8 j (by omega))
    · simp only [List.mem_singleton, Access.read.injEq] at read
      obtain ⟨rfl, rfl⟩ := read
      exact Or.inr ⟨⟨j.val, by omega⟩, rfl⟩
    · simp only [List.mem_singleton, Access.read.injEq] at read
      obtain ⟨rfl, rfl⟩ := read
      exact Or.inr (contains_add _ _ 8 8 j (by decide))
    · simp only [List.mem_singleton, Access.read.injEq] at read
      obtain ⟨rfl, rfl⟩ := read
      exact Or.inr (contains_add _ _ 16 8 j (by decide))
    · simp at read
  · exact Or.inl (scan_read_bounded _ _ _ _ _ _ tableFits scan read j)
  · simp only [returnObservations, List.mem_cons, List.not_mem_nil, or_false] at tail
    rcases tail with rfl | rfl | rfl <;> simp at read

private theorem observed_sites {base : Word} {s : State} {path : List Nat}
    (located : Located base s path) {event : Observation} (seen : event ∈ observePath s path) :
    ∃ i : Fin 27, event.1 = base + BitVec.ofNat 64 (4 * i.val) := by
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

private theorem run_exact {base : Word} {s : State} {extent table : Nat} {entries : List Entry}
    (entry : CallBoundary base s extent table entries) :
    Run base s (roll s (callSites s entries)) table entries := by
  rw [Run, events, ← public_observations entry]
  exact observed_call entry

private theorem actual_steps {base : Word} {s : State} {extent table : Nat} {entries : List Entry}
    (entry : CallBoundary base s extent table entries) :
    StepsN (program base) (events base s table entries).length s
      (roll s (callSites s entries)) := by
  have length : (events base s table entries).length = (callSites s entries).length := by
    rw [events, ← public_observations entry, observe_length]
  rw [length]
  exact (call_execution entry).1.retirement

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
  · intro base s extent table entries entry
    have execution := call_execution entry
    refine ⟨_, run_exact entry, execution.2.2.1, ?_⟩
    rw [execution.2.2.2.1, read64_after_write64]
    rfl
  · intro base s extent table entries entry
    have execution := call_execution entry
    have same := execution.2.2.2.2.1
    have sp := congrArg (fun (s : State) => s.sp) same
    have live := congrArg (fun (s : State) => s.status) same
    exact ⟨_, run_exact entry, execution.2.1, sp, live,
      execution.2.2.2.2.2⟩
  · intro base s extent table entries entry
    have execution := call_execution entry
    refine ⟨_, run_exact entry, ?_, ?_, fun _ seen _ _ rd j => read_bounded entry seen rd j⟩
    · intro a outside
      exact call_frame entry a (fun j hit => outside ⟨j, hit⟩)
    · intro a
      rw [execution.2.2.2.1]
      simp only [Memory.write64, write8_perm]
  · intro base s extent table entries entry
    have execution := call_execution entry
    have steps := actual_steps entry
    refine ⟨_, run_exact entry, ?_, steps, execution.2.1,
      fun _ other => steps_deterministic base other steps, ?_⟩
    · rw [events, ← public_observations entry, observe_length]
      exact call_size s entries
    · intro event seen
      rw [events, ← public_observations entry] at seen
      obtain ⟨i, pc⟩ := observed_sites execution.1 seen
      rw [pc]
      exact (entry.returnOutsideLeaf i).symm
  · intro base s extent table entries entry slots size apart allowed
    refine ⟨_, run_exact entry, schedule (run_exact entry) slots size apart
      (fun w member => (allowed w member).1), ?_⟩
    intro j
    apply write_cells
    intro w member
    let event : Observation := (base + 96#64, [.write (s.readReg64 .x2) 8])
    have seen : event ∈ events base s table entries := by
      simp [event, events, publicObservations, returnObservations]
    exact (apart w member event seen).2 _ _ (Or.inr (by simp [event])) j
  · intro base s t extent table entries es et state query output key
    refine ⟨_, _, run_exact es, run_exact et, ?_⟩
    rw [events, events, key, state, query, output]
  · intro base s extent table entries entry
    have execution := call_execution entry
    exact ⟨_, run_exact entry, execution.2.2.1, execution.2.2.2.1, execution.2.2.2.2.1⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s extent table entries entry
    exact ⟨_, run_exact entry, actual_steps entry⟩
  · intro base s extent table entries entry
    have same := (call_execution entry).2.2.2.2.1
    have trace := congrArg (fun (s : State) => s.trace) same
    exact ⟨_, run_exact entry, trace, same⟩

end Libp2p.IpCount.ARM64
