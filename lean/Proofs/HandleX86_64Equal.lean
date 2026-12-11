import X86.Effects
import Requirements.HandleX86_64Equal
import Proofs.HandleX86_64Concurrency
import Proofs.HandleX86_64

namespace Libp2p.Handle.X86_64
open X86
open Libp2p.VarintLength.X86_64 (writeN_outside)

open Libp2p.Slot (record_range)

private theorem trace_site {base : Val} {s : Cpu} {pick : Selection extent} {event : Event}
    (member : event ∈ trace base s pick) :
    ∃ site : Nat, site < 12 ∧ event = expect base s pick site := by
  obtain ⟨site, active, rfl⟩ := List.mem_map.mp member
  exact ⟨site, List.mem_range.mp active, rfl⟩

private theorem footprint {base : Val} {s : Cpu} {pick : Selection extent} {event : Event}
    (member : event ∈ trace base s pick) (address : Val) (n : Nat) (write : Bool)
    (atEvent : (write, address, n) ∈ event.2) :
    if write then n = 8 ∧ address = s.regs.rdx
    else (n = 8 ∧ (address = s.regs.rsi ∨ address = s.regs.rsi + 8 ∨
      address = s.regs.rsi + 16 ∨ address = s.regs.rsp)) ∨
      (n = 4 ∧ ∃ off : Nat, off + 8 ≤ extent ∧ off % 8 = 0 ∧
        address = s.regs.rdi + BitVec.ofNat 64 off) := by
  obtain ⟨site, bound, rfl⟩ := trace_site member
  have casesAt : site = 0 ∨ site = 1 ∨ site = 2 ∨ site = 3 ∨ site = 4 ∨ site = 5 ∨
      site = 6 ∨ site = 7 ∨ site = 8 ∨ site = 9 ∨ site = 10 ∨ site = 11 := by omega
  rcases casesAt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [expect] at atEvent <;>
    rcases atEvent with ⟨rfl, rfl, rfl⟩
  all_goals try simp
  have span := record_range pick.table pick.valid pick.inside
  exact ⟨_, span.2.2.1, span.2.1, rfl⟩

private theorem same_step {base : Val} {s t u : Cpu} {a b : Event}
    (first : ObservedStep base s t a) (second : ObservedStep base s u b) : t = u := by
  cases first with
  | exec i _ fetched  =>
    cases second with
    | exec j _ other  =>
      rw [fetched] at other
      rw [Option.some.inj other]

private theorem deterministic {base : Val} {s t u : Cpu} {events : List Event}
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
set_option linter.unnecessarySimpa false in
theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s extent table entry
    obtain ⟨run, zero, _, _, _, mem, _, _, _⟩ := refinement entry
    refine ⟨finalState s, run, zero, mem, ?_⟩
    rw [mem, referenceMemory, readSize_writeSize_q]
  · intro base s extent table entry
    obtain ⟨run, _, returned, sp, live, _, _, _, regs⟩ := refinement entry
    exact ⟨finalState s, run, returned, sp, live, regs⟩
  · intro base s extent table entry
    obtain ⟨run, _, _, _, _, mem, _, _, _⟩ := refinement entry
    refine ⟨finalState s, run, ?_, fun _ member p n write seen => footprint member p n write seen⟩
    · intro a apart
      rw [mem, referenceMemory]
      exact writeN_outside _ _ _ _ 8 (fun i inside hit => apart ⟨⟨i, inside⟩, hit⟩)
  · intro base s extent table entry
    obtain ⟨run, _, returned, _⟩ := refinement entry
    refine ⟨finalState s, run, returned, ?_, fun _ other => deterministic run other⟩
    intro event member
    obtain ⟨site, bound, rfl⟩ := trace_site member
    have offset : offsets[site]! ∈ offsets := by
      have fit : site < offsets.length := bound
      simpa [getElem!_pos, fit] using (List.getElem_mem fit : offsets[site] ∈ offsets)
    exact (entry.returnOutside _ offset).symm
  · intro base s extent table entry slots size code data
    obtain ⟨run, _, _, _, _, mem, _, _, _⟩ := refinement entry
    exact ⟨finalState s, run, mem, retires_schedule run slots size
      (fun w member => (code w member).2)
      (fun w wm event em write p n seen i bound => data w wm event em p n write seen ⟨i, bound⟩)⟩
  · intro base s t extent pick es et state descriptor output stack
    exact ⟨finalState s, finalState t, (refinement es).1, (refinement et).1,
      by
        unfold trace
        apply congrArg (fun f => (List.range 12).map f)
        funext site
        unfold expect
        split <;> simp [state, descriptor, output, stack]⟩
  · intro base s extent table entry
    obtain ⟨run, zero, _, _, _, mem, effects, _, _⟩ := refinement entry
    exact ⟨finalState s, run, zero, mem, effects⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s extent table entry
    refine ⟨finalState s, (refinement entry).1, ?_⟩
    simp [trace]
  · intro base s extent table entry
    obtain ⟨run, _, _, _, _, _, effects, traceEq, _⟩ := refinement entry
    exact ⟨finalState s, run, traceEq, effects⟩

end Libp2p.Handle.X86_64
