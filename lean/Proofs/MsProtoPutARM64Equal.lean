import Requirements.MsProtoPutARM64Equal
import Proofs.MsProtoPutARM64Call
import Proofs.MsProtoPutARM64Schedule

namespace Libp2p.MsProtoPut.ARM64
open Arm64 Libp2p.VarintLength.ARM64

private theorem contains_add (base : Word) (extent offset width : Nat) (j : Fin width)
    (fits : offset + width ≤ extent) :
    Contains base extent (base + BitVec.ofNat 64 offset + BitVec.ofNat 64 j.val) :=
  ⟨⟨offset + j.val, by have := j.isLt; omega⟩, by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩

private theorem read_bounded {base : Word} {s : State} {q : Request}
    (_entry : CallBoundary base s q) {event : Observation} (seen : event ∈ events base s q)
    {p : Word} {n : Nat} (read : Access.read p n ∈ event.2) (j : Fin n) :
    Contains (s.readReg64 .x0) 16 (p + BitVec.ofNat 64 j.val) ∨
    Contains (s.readReg64 .x1) q.span (p + BitVec.ofNat 64 j.val) := by
  have loop (d : Word) (i k : Nat) (endAt : i+k = q.count)
      (inside : event ∈ loopTrace base (source (s.readReg64 .x1) q) d i k) :
      Contains (s.readReg64 .x1) q.span (p + BitVec.ofNat 64 j.val) := by
    induction k generalizing i with
    | zero =>
      simp [loopTrace] at inside
      rcases inside with rfl|rfl|rfl|rfl|rfl|rfl <;> simp at read
    | succ k ih =>
      rcases List.mem_append.mp inside with now|later
      · simp at now
        rcases now with rfl|rfl|rfl|rfl|rfl|rfl <;> simp at read
        obtain ⟨rfl,rfl⟩ := read
        have zero : j.val = 0 := by omega
        simpa [zero] using input_inside (s.readReg64 .x1) (by omega : i < q.count)
      · exact ih (i+1) (by omega) later
  rcases List.mem_append.mp seen with pre|body
  · left
    unfold headerTrace at pre
    by_cases h : q.short
    · simp [h] at pre
      rcases pre with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at read
      all_goals obtain ⟨rfl,rfl⟩ := read
      · exact ⟨⟨j.val,by omega⟩,rfl⟩
      · exact contains_add _ _ 8 8 j (by decide)
    · simp [h] at pre
      rcases pre with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at read
      all_goals obtain ⟨rfl,rfl⟩ := read
      · exact ⟨⟨j.val,by omega⟩,rfl⟩
      · exact contains_add _ _ 8 8 j (by decide)
  · exact .inr (loop _ _ _ (Nat.zero_add _) body)

private theorem observed_sites {base : Word} {s : State} {path : List Nat}
    (located : Located base s path) {event : Observation} (seen : event ∈ observePath s path) :
    ∃ i : Fin 25, event.1 = base + BitVec.ofNat 64 (4 * i.val) := by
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

private theorem run_exact {base : Word} {s : State} {q : Request}
    (entry : CallBoundary base s q) :
    Run base s (roll s (callSites q)) q := by
  rw [Run, ← (call_execution entry).2.2.2.2.2]
  exact (call_execution entry).1.observed

private theorem actual_steps {base : Word} {s : State} {q : Request}
    (entry : CallBoundary base s q) :
    StepsN (program base) (events base s q).length s
      (roll s (callSites q)) := by
  have length : (events base s q).length = (callSites q).length := by
    rw [← (call_execution entry).2.2.2.2.2, observe_length]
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
  · intro base s q entry
    have execution := call_execution entry
    exact ⟨_, run_exact entry, execution.2.2.1, execution.2.2.2.1, bounds entry.valid⟩
  · intro base s q entry
    have execution := call_execution entry
    have same := (abi_roll s (callSites q)).1
    have sp := congrArg (fun (s : State) => s.sp) same
    have live := congrArg (fun (s : State) => s.status) same
    exact ⟨_, run_exact entry, execution.2.1, sp, live, (abi_roll s _).2⟩
  · intro base s q entry
    have execution := call_execution entry
    have ready := execution.2.2.2.2.1
    exact ⟨_, run_exact entry, ready.outside, ready.perms, fun _ seen _ _ rd j =>
      read_bounded entry seen rd j⟩
  · intro base s q entry
    have execution := call_execution entry
    have steps := actual_steps entry
    refine ⟨_, run_exact entry, ?_, steps, execution.2.1,
      fun _ other => steps_deterministic base other steps, ?_⟩
    · rw [← (call_execution entry).2.2.2.2.2, observe_length]
      exact call_size q
    · intro event seen
      rw [← (call_execution entry).2.2.2.2.2] at seen
      obtain ⟨i, pc⟩ := observed_sites execution.1 seen
      rw [pc]
      exact (entry.returnOutsideLeaf i).symm
  · intro base s q entry slots size apart allowed
    refine ⟨_, run_exact entry, schedule (run_exact entry) slots size apart
      (fun w member => (allowed w member).1), ?_⟩
    intro a inside
    apply write_cells
    intro w member eq
    exact (allowed w member).2.2 (eq ▸ inside)
  · intro base s t q r es et layout job query output
    refine ⟨_, _, run_exact es, run_exact et, ?_⟩
    obtain ⟨o,c⟩ := layout
    simp only [events, headerTrace, dest, source, Request.width, Request.short, Request.length,
      job, query, output, o, c]
    split <;> simp_all only
  · intro base s q entry
    have execution := call_execution entry
    exact ⟨_, run_exact entry, execution.2.2.1, execution.2.2.2.1, (abi_roll s _).1⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s q entry
    exact ⟨_, run_exact entry, actual_steps entry⟩
  · intro base s q entry
    have same := (abi_roll s (callSites q)).1
    have trace := congrArg (fun (s : State) => s.trace) same
    exact ⟨_, run_exact entry, trace, same⟩

end Libp2p.MsProtoPut.ARM64
