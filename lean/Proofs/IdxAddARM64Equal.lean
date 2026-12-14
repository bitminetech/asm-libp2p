import Requirements.IdxAddARM64Equal
import Proofs.IdxAddARM64Call
import Proofs.IdxAddARM64Schedule

namespace Libp2p.IdxAdd.ARM64
open Arm64 Libp2p.VarintLength.ARM64

private theorem contains_add (base : Word) (extent offset width : Nat) (j : Fin width)
    (fits : offset + width ≤ extent) :
    Contains base extent (base + BitVec.ofNat 64 offset + BitVec.ofNat 64 j.val) :=
  ⟨⟨offset + j.val, by have := j.isLt; omega⟩, by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩

private theorem rounds_quiet {base : Word} {event : Observation} {n : Nat}
    (mem : event ∈ roundsTrace base n) : event.2 = [] := by
  induction n with
  | zero => simp [roundsTrace] at mem
  | succ n ih =>
    rcases List.mem_append.mp mem with now | later
    · simp [roundTrace] at now
      rcases now with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · exact ih later

private theorem probe_bounded {base index : Word} {event : Observation} {slots i found : Nat}
    {cells : Cells} {path : List Nat} (search : Search slots cells i path found)
    (seen : event ∈ probeTrace base index path) {p : Word} {n : Nat}
    (read : Access.read p n ∈ event.2) (j : Fin n) :
    Contains index (slots * 4) (p + BitVec.ofNat 64 j.val) := by
  induction search with
  | @vacant i bound empty =>
    simp [probeTrace] at seen
    rcases seen with rfl | rfl <;> simp at read
    obtain ⟨rfl,rfl⟩ := read
    exact contains_add _ _ (i*4) 4 j (by omega)
  | @occupied i rest found bound busy tail ih =>
    have ne : rest.isEmpty = false := by cases tail <;> rfl
    rw [probeTrace] at seen
    rcases List.mem_append.mp seen with first | later
    · simp [ne] at first
      rcases first with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at read
      obtain ⟨rfl,rfl⟩ := read
      exact contains_add _ _ (i*4) 4 j (by omega)
    · exact ih later

private theorem read_bounded {base : Word} {s : State} {q : Request} {cells : Cells}
    (entry : CallBoundary base s q cells) {event : Observation} (seen : event ∈ events base s q cells)
    {p : Word} {n : Nat} (read : Access.read p n ∈ event.2) (j : Fin n) :
    Contains (s.readReg64 .x0) (q.slots*4) (p + BitVec.ofNat 64 j.val) ∨
    Contains (s.readReg64 .x1) 24 (p + BitVec.ofNat 64 j.val) := by
  rcases List.mem_append.mp seen with before | ending
  · rcases List.mem_append.mp before with setup | probing
    · rcases List.mem_append.mp setup with init | last
      · rcases List.mem_append.mp init with first | rounds
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at first
          rcases first with rfl | rfl | rfl | rfl | rfl <;> simp at read
          · obtain ⟨rfl,rfl⟩ := read
            exact .inr (contains_add _ 24 8 8 j (by decide))
          · obtain ⟨rfl,rfl⟩ := read
            exact .inr (contains_add _ 24 16 8 j (by decide))
          · obtain ⟨rfl,rfl⟩ := read
            exact .inr ⟨⟨j.val, by have := j.isLt; omega⟩, rfl⟩
        · rw [rounds_quiet rounds] at read
          contradiction
      · simp at last
        subst event
        simp at read
    · exact .inl (probe_bounded entry.valid.search probing read j)
  · simp [exitTrace] at ending
    rcases ending with rfl | rfl | rfl <;> simp at read

private theorem observed_sites {base : Word} {s : State} {path : List Nat}
    (located : Located base s path) {event : Observation} (seen : event ∈ observePath s path) :
    ∃ i : Fin 22, event.1 = base + BitVec.ofNat 64 (4 * i.val) := by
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

private theorem run_exact {base : Word} {s : State} {q : Request} {cells : Cells}
    (entry : CallBoundary base s q cells) :
    Run base s (roll s (callSites q cells)) q cells := by
  rw [Run, ← public_observations entry]
  exact (call_execution entry).1.observed

private theorem actual_steps {base : Word} {s : State} {q : Request} {cells : Cells}
    (entry : CallBoundary base s q cells) :
    StepsN (program base) (events base s q cells).length s
      (roll s (callSites q cells)) := by
  have length : (events base s q cells).length = (callSites q cells).length := by
    rw [← public_observations entry, observe_length]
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
  · intro base s q cells entry
    have execution := call_execution entry
    exact ⟨_, run_exact entry, execution.2.2.1, execution.2.2.2.1⟩
  · intro base s q cells entry
    have execution := call_execution entry
    have same := execution.2.2.2.2.1
    have sp := congrArg (fun (s : State) => s.sp) same
    have live := congrArg (fun (s : State) => s.status) same
    exact ⟨_, run_exact entry, execution.2.1, sp, live,
      execution.2.2.2.2.2⟩
  · intro base s q cells entry
    have execution := call_execution entry
    refine ⟨_, run_exact entry, ?_, ?_, fun _ seen _ _ rd j => read_bounded entry seen rd j⟩
    · intro a outside
      rw [execution.2.2.2.1, expected_eq]
      exact write32_outside _ _ _ _ (fun j hit => outside ⟨j, hit⟩)
    · intro a
      rw [execution.2.2.2.1]
      simp only [expected, Memory.write32, write8_perm]
  · intro base s q cells entry
    have execution := call_execution entry
    have steps := actual_steps entry
    refine ⟨_, run_exact entry, ?_, steps, execution.2.1,
      fun _ other => steps_deterministic base other steps, ?_⟩
    · rw [← public_observations entry, observe_length]
      exact call_size q cells
    · intro event seen
      rw [← public_observations entry] at seen
      obtain ⟨i, pc⟩ := observed_sites execution.1 seen
      rw [pc]
      exact (entry.returnOutsideLeaf i).symm
  · intro base s q cells entry slots size apart allowed
    refine ⟨_, run_exact entry, schedule (run_exact entry) slots size apart
      (fun w member => (allowed w member).1), ?_⟩
    intro j
    apply write_cells
    intro w member
    let event : Observation := (base + 76, [.write (output s q cells) 4])
    have seen : event ∈ events base s q cells := by
      exact List.mem_append_right _ List.mem_cons_self
    exact (apart w member event seen).2 _ _ (Or.inr (by simp [event])) j
  · intro base s t q cells es et state query
    refine ⟨_, _, run_exact es, run_exact et, ?_⟩
    rw [events, events, state, query]
  · intro base s q cells entry
    have execution := call_execution entry
    exact ⟨_, run_exact entry, execution.2.2.1, execution.2.2.2.1, execution.2.2.2.2.1⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s q cells entry
    exact ⟨_, run_exact entry, actual_steps entry⟩
  · intro base s q cells entry
    have same := (call_execution entry).2.2.2.2.1
    have trace := congrArg (fun (s : State) => s.trace) same
    exact ⟨_, run_exact entry, trace, same⟩

end Libp2p.IdxAdd.ARM64
