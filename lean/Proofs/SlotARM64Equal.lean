import Requirements.SlotARM64Equal
import Proofs.SlotARM64Concurrency

namespace Libp2p.Slot.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (read64_after_write64 write64_outside write8_perm)


private theorem trace_site {base : Val} {s : State} {table : Table} {event : Access}
    (member : event ∈ trace base s table) :
    ∃ site : Nat, site < 19 ∧ site ∈ path s table ∧ event =
      eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 x2) (s.readReg64 x3) (offsetWord table (handle s)) site := by
  obtain ⟨site, active, rfl⟩ := List.mem_map.mp member
  refine ⟨site, ?_, active, rfl⟩
  by_cases h : low32 (handle s) < countWord table <;>
    by_cases g : low32 (header s table) = high32 (handle s) <;>
    by_cases l : high32 (header s table) = 0#64 <;>
    simp [path, beforeRange, inRange, generationMatches, epilogue, h, g, l] at active <;> omega

private theorem footprint {base : Val} {s : State} {extent : Nat} {table : Table}
    (valid : ValidTable extent table) {event : Access} (member : event ∈ trace base s table)
    (address : Val) (n : Nat) (write : Bool)
    (atEvent : event.2 = some (address, n, write)) :
    n = 8 ∧ (if write then address = (s.readReg64 x3) else
      address = (s.readReg64 x2) ∨ address = (s.readReg64 .x1) ∨ address = (s.readReg64 .x1) + 8 ∨
        address = (s.readReg64 .x1) + 16 ∨
        ∃ offset : Nat, offset + 8 ≤ extent ∧ offset % 8 = 0 ∧
          address = (s.readReg64 .x0) + BitVec.ofNat 64 offset) := by
  obtain ⟨site, bound, active, rfl⟩ := trace_site member
  have casesAt : site = 0 ∨ site = 1 ∨ site = 2 ∨ site = 3 ∨ site = 4 ∨ site = 5 ∨ site = 6 ∨ site = 7 ∨ site = 8 ∨ site = 9 ∨ site = 10 ∨ site = 11 ∨ site = 12 ∨ site = 13 ∨ site = 14 ∨ site = 15 ∨ site = 16 ∨ site = 17 ∨ site = 18 := by omega
  have inside : site = 9 → low32 (handle s) < countWord table := by
    intro equal
    subst site
    by_cases h : low32 (handle s) < countWord table
    · exact h
    · exfalso
      simp [path, beforeRange, epilogue, h] at active
  rcases casesAt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [eventAt] at atEvent <;>
    rcases atEvent with ⟨rfl, rfl, rfl⟩
  all_goals try simp
  obtain ⟨offset, fits, aligned, eq⟩ := indexed_offset table valid (handle s) (inside rfl)
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨offset, fits, aligned, by rw [eq]⟩)))

private theorem same_step {base : Val} {s t u : State} {a b : Access}
    (first : ObservedStep base s t a) (second : ObservedStep base s u b) : t = u := by
  cases first with
  | exec i _ fetched grant =>
    cases second with
    | exec j _ other grant' =>
      rw [fetched] at other
      rw [Option.some.inj other]

private theorem deterministic {base : Val} {s t u : State} {events : List Access}
    (first : Retires base events s t) (second : Retires base events s u) : u = t := by
  induction first generalizing u with
  | done => cases second; rfl
  | next a _ ih =>
    cases second with
    | next b rest =>
      have same := same_step a b
      cases same
      exact ih rest

set_option linter.unusedSimpArgs false in
private theorem register_frame {base : Val} {s t : State} {events : List Access}
    (run : Retires base events s t) (r : BitVec 5) (kept : 9 ≤ r.toNat) :
    t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  induction run with
  | done => rfl
  | next a _ ih =>
    rw [ih]
    cases a with
    | exec i _ _ grant =>
      rw [instruction_effect base i _ grant]
      obtain ⟨j, bound⟩ := i
      change j < 19 at bound
      have casesAt : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 := by omega
      have n0 : 0#5 ≠ r := by intro eq; subst r; exact (by decide : ¬ 9 ≤ (0#5).toNat) kept
      have n4 : 4#5 ≠ r := by intro eq; subst r; exact (by decide : ¬ 9 ≤ (4#5).toNat) kept
      have n5 : 5#5 ≠ r := by intro eq; subst r; exact (by decide : ¬ 9 ≤ (5#5).toNat) kept
      have n6 : 6#5 ≠ r := by intro eq; subst r; exact (by decide : ¬ 9 ≤ (6#5).toNat) kept
      have n7 : 7#5 ≠ r := by intro eq; subst r; exact (by decide : ¬ 9 ≤ (7#5).toNat) kept
      have n8 : 8#5 ≠ r := by intro eq; subst r; exact (by decide : ¬ 9 ≤ (8#5).toNat) kept
      rcases casesAt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [effect, load, store, write, State.readReg64, State.writeReg64, State.advancePC,
          State.setPState, State.setMem, State.setPC, RegFile.read, RegFile.write,
          n0, n4, n5, n6, n7, n8, Ne.symm n0, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7, Ne.symm n8]
      all_goals first
        | split <;> rfl
        | split <;> simp [Ne.symm n0, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7, Ne.symm n8]
        | split <;> first | rfl | split <;> rfl

set_option linter.unusedSimpArgs false in
set_option linter.unnecessarySimpa false in
theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s extent table entry
    obtain ⟨run, zero, _, _, _, _, mem, _⟩ := refinement entry
    refine ⟨finalState s table, run, zero, mem, ?_⟩
    rw [mem, referenceMemory, read64_after_write64]
  · intro base s extent table entry
    obtain ⟨run, _, returned, sp, live, _, _, _⟩ := refinement entry
    exact ⟨finalState s table, run, returned, sp, live, register_frame run⟩
  · intro base s extent table entry
    obtain ⟨run, _, _, _, _, _, mem, _⟩ := refinement entry
    refine ⟨finalState s table, run, ?_, ?_, fun _ member p n write seen => footprint entry.valid member p n write seen⟩
    · intro a apart
      rw [mem, referenceMemory]
      exact write64_outside _ _ _ _ (fun i hit => apart ⟨i, hit⟩)
    · intro a
      rw [mem, referenceMemory]
      simp only [Memory.write64, write8_perm]
  · intro base s extent table entry
    obtain ⟨run, _, returned, _⟩ := refinement entry
    refine ⟨finalState s table, run, returned, ?_, fun _ other => deterministic run other⟩
    intro event member
    obtain ⟨site, bound, _, rfl⟩ := trace_site member
    exact (entry.returnOutside ⟨site, bound⟩).symm
  · intro base s extent table entry slots size code data
    obtain ⟨run, _, _, _, _, _, mem, _⟩ := refinement entry
    exact ⟨finalState s table, run, mem, retires_schedule run slots size
      (fun w member => (code w member).2)
      data⟩
  · intro base s t extent table es et state descriptor input output handleEq headerEq
    exact ⟨finalState s table, finalState t table, (refinement es).1, (refinement et).1,
      by
        have tracePath : path s table = path t table := by
          by_cases inside : low32 (handle s) < countWord table
          · simp [path, ← handleEq, inside, headerEq inside]
          · simp [path, ← handleEq, inside]
        simp [trace, tracePath, state, descriptor, input, output, handleEq]⟩
  · intro base s extent table entry
    obtain ⟨run, zero, _, _, _, _, mem, effects⟩ := refinement entry
    exact ⟨finalState s table, run, zero, mem, effects⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s extent table entry
    refine ⟨finalState s table, (refinement entry).1, ?_⟩
    by_cases h : low32 (handle s) < countWord table <;>
      by_cases g : low32 (header s table) = high32 (handle s) <;>
      by_cases l : high32 (header s table) = 0#64 <;>
      simp [trace, path, beforeRange, inRange, generationMatches, epilogue, h, g, l]
  · intro base s extent table entry
    obtain ⟨run, _, _, _, _, traceEq, _, effects⟩ := refinement entry
    exact ⟨finalState s table, run, traceEq, effects⟩

end Libp2p.Slot.ARM64
