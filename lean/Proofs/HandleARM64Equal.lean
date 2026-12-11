import Requirements.HandleARM64Equal
import Proofs.HandleARM64Concurrency

namespace Libp2p.Handle.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (read64_after_write64 write64_outside write8_perm)


open Libp2p.Slot (record_range)

private theorem trace_site {base : Val} {s : State} {pick : Selection extent} {event : Access}
    (member : event ∈ trace base s pick) :
    ∃ site : Nat, site < 11 ∧ event =
      eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 x2) (offset pick) site := by
  obtain ⟨site, active, rfl⟩ := List.mem_map.mp member
  exact ⟨site, List.mem_range.mp active, rfl⟩

private theorem footprint {base : Val} {s : State} {pick : Selection extent}
    {event : Access} (member : event ∈ trace base s pick)
    (address : Val) (n : Nat) (write : Bool)
    (atEvent : event.2 = some (address, n, write)) :
    n = 8 ∧ (if write then address = s.readReg64 x2 else
      address = s.readReg64 .x1 ∨ address = s.readReg64 .x1 + 8 ∨
        address = s.readReg64 .x1 + 16 ∨
        ∃ pos : Nat, pos + 8 ≤ extent ∧ pos % 8 = 0 ∧
          address = s.readReg64 .x0 + BitVec.ofNat 64 pos) := by
  obtain ⟨site, bound, rfl⟩ := trace_site member
  have casesAt : site = 0 ∨ site = 1 ∨ site = 2 ∨ site = 3 ∨ site = 4 ∨ site = 5 ∨
      site = 6 ∨ site = 7 ∨ site = 8 ∨ site = 9 ∨ site = 10 := by omega
  rcases casesAt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [eventAt] at atEvent <;> rcases atEvent with ⟨rfl, rfl, rfl⟩
  all_goals try simp
  let range := record_range pick.table pick.valid pick.inside
  exact Or.inr (Or.inr (Or.inr ⟨_, range.2.2.1, range.2.1, rfl⟩))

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
    (run : Retires base events s t) (r : BitVec 5) (kept : 5 ≤ r.toNat) :
    t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  induction run with
  | done => rfl
  | next a _ ih =>
    rw [ih]
    cases a with
    | exec i _ _ grant =>
      rw [instruction_effect base i _ grant]
      obtain ⟨j, bound⟩ := i
      change j < 11 at bound
      have casesAt : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
        j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
      have n0 : 0#5 ≠ r := by intro eq; subst r; exact (by decide : ¬ 5 ≤ (0#5).toNat) kept
      have n1 : 1#5 ≠ r := by intro eq; subst r; exact (by decide : ¬ 5 ≤ (1#5).toNat) kept
      have n3 : 3#5 ≠ r := by intro eq; subst r; exact (by decide : ¬ 5 ≤ (3#5).toNat) kept
      have n4 : 4#5 ≠ r := by intro eq; subst r; exact (by decide : ¬ 5 ≤ (4#5).toNat) kept
      rcases casesAt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [effect, load, store, write, State.readReg64, State.writeReg64, State.advancePC,
          State.setMem, State.setPC, RegFile.read, RegFile.write, Reg.x0, Reg.x1, x3, x4,
          n0, n1, n3, n4, Ne.symm n0, Ne.symm n1, Ne.symm n3, Ne.symm n4]

set_option linter.unusedSimpArgs false in
set_option linter.unnecessarySimpa false in
theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s extent table entry
    obtain ⟨run, zero, _, _, _, _, mem, _⟩ := refinement entry
    refine ⟨finalState s, run, zero, mem, ?_⟩
    rw [mem, referenceMemory, read64_after_write64]
  · intro base s extent table entry
    obtain ⟨run, _, returned, sp, live, _, _, _⟩ := refinement entry
    exact ⟨finalState s, run, returned, sp, live, register_frame run⟩
  · intro base s extent table entry
    obtain ⟨run, _, _, _, _, _, mem, _⟩ := refinement entry
    refine ⟨finalState s, run, ?_, ?_, fun _ member p n write seen => footprint member p n write seen⟩
    · intro a apart
      rw [mem, referenceMemory]
      exact write64_outside _ _ _ _ (fun i hit => apart ⟨i, hit⟩)
    · intro a
      rw [mem, referenceMemory]
      simp only [Memory.write64, write8_perm]
  · intro base s extent table entry
    obtain ⟨run, _, returned, _⟩ := refinement entry
    refine ⟨finalState s, run, returned, ?_, fun _ other => deterministic run other⟩
    intro event member
    obtain ⟨site, bound, rfl⟩ := trace_site member
    exact (entry.returnOutside ⟨site, bound⟩).symm
  · intro base s extent table entry slots size code data
    obtain ⟨run, _, _, _, _, _, mem, _⟩ := refinement entry
    exact ⟨finalState s, run, mem, retires_schedule run slots size
      (fun w member => (code w member).2)
      data⟩
  · intro base s t extent pick es et state descriptor output
    exact ⟨finalState s, finalState t, (refinement es).1, (refinement et).1,
      by simp [trace, state, descriptor, output]⟩
  · intro base s extent table entry
    obtain ⟨run, zero, _, _, _, _, mem, effects⟩ := refinement entry
    exact ⟨finalState s, run, zero, mem, effects⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s extent table entry
    refine ⟨finalState s, (refinement entry).1, ?_⟩
    simp [trace]
  · intro base s extent table entry
    obtain ⟨run, _, _, _, _, traceEq, _, effects⟩ := refinement entry
    exact ⟨finalState s, run, traceEq, effects⟩

end Libp2p.Handle.ARM64
