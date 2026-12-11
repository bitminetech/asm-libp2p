import X86.Effects
import Requirements.SlotX86_64Equal
import Proofs.SlotX86_64Concurrency

namespace Libp2p.Slot.X86_64
open X86
open Libp2p.VarintLength.X86_64 (writeN_outside)

private theorem trace_site {base : Val} {s : Cpu} {table : Table} {event : Event}
    (member : event ∈ trace base s table) :
    ∃ site : Nat, site < 17 ∧ site ∈ path s table ∧ event =
      expect base s table site := by
  obtain ⟨site, active, rfl⟩ := List.mem_map.mp member
  refine ⟨site, ?_, active, rfl⟩
  by_cases h : low32 (handle s) < countWord table <;>
    by_cases g : low32 (header s table) = high32 (handle s) <;>
    by_cases l : high32 (header s table) = 0#64 <;>
    simp [path, beforeRange, indexed, matched, epilogue, h, g, l] at active <;> omega

private theorem footprint {base : Val} {s : Cpu} {extent : Nat} {table : Table}
    (valid : ValidTable extent table) {event : Event} (member : event ∈ trace base s table)
    (address : Val) (n : Nat) (write : Bool)
    (atEvent : (write, address, n) ∈ event.2) :
    n = 8 ∧ (if write then address = s.regs.rcx else
      address = s.regs.rdx ∨ address = s.regs.rsi ∨ address = s.regs.rsi + 8 ∨
        address = s.regs.rsi + 16 ∨ address = s.regs.rsp ∨
        ∃ offset : Nat, offset + 8 ≤ extent ∧ offset % 8 = 0 ∧
          address = s.regs.rdi + BitVec.ofNat 64 offset) := by
  obtain ⟨site, bound, active, rfl⟩ := trace_site member
  have casesAt : site = 0 ∨ site = 1 ∨ site = 2 ∨ site = 3 ∨ site = 4 ∨ site = 5 ∨ site = 6 ∨ site = 7 ∨ site = 8 ∨ site = 9 ∨ site = 10 ∨ site = 11 ∨ site = 12 ∨ site = 13 ∨ site = 14 ∨ site = 15 ∨ site = 16 := by omega
  have inside : site = 7 → low32 (handle s) < countWord table := by
    intro equal
    subst site
    by_cases h : low32 (handle s) < countWord table
    · exact h
    · exfalso
      simp [path, beforeRange, epilogue, h] at active
  rcases casesAt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [expect] at atEvent <;>
    rcases atEvent with ⟨rfl, rfl, rfl⟩
  all_goals try simp
  obtain ⟨offset, fits, aligned, eq⟩ := indexed_offset table valid (handle s) (inside rfl)
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨offset, fits, aligned, by rw [eq]⟩))))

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
    refine ⟨finalState s table, run, zero, mem, ?_⟩
    rw [mem, referenceMemory, readSize_writeSize_q]
  · intro base s extent table entry
    obtain ⟨run, _, returned, sp, live, _, _, _, regs⟩ := refinement entry
    exact ⟨finalState s table, run, returned, sp, live, regs⟩
  · intro base s extent table entry
    obtain ⟨run, _, _, _, _, mem, _, _, _⟩ := refinement entry
    refine ⟨finalState s table, run, ?_, fun _ member p n write seen => footprint entry.valid member p n write seen⟩
    · intro a apart
      rw [mem, referenceMemory]
      exact writeN_outside _ _ _ _ 8 (fun i inside hit => apart ⟨⟨i, inside⟩, hit⟩)
  · intro base s extent table entry
    obtain ⟨run, _, returned, _⟩ := refinement entry
    refine ⟨finalState s table, run, returned, ?_, fun _ other => deterministic run other⟩
    intro event member
    obtain ⟨site, bound, _, rfl⟩ := trace_site member
    have offset : offsets[site]! ∈ offsets := by
      have fit : site < offsets.length := bound
      simpa [getElem!_pos, fit] using (List.getElem_mem fit : offsets[site] ∈ offsets)
    exact (entry.returnOutside _ offset).symm
  · intro base s extent table entry slots size code data
    obtain ⟨run, _, _, _, _, mem, _, _, _⟩ := refinement entry
    exact ⟨finalState s table, run, mem, retires_schedule run slots size
      (fun w member => (code w member).2)
      (fun w wm event em write p n seen i bound => data w wm event em p n write seen ⟨i, bound⟩)⟩
  · intro base s t extent table es et state descriptor input output stack handleEq headerEq
    exact ⟨finalState s table, finalState t table, (refinement es).1, (refinement et).1,
      by
        have tracePath : path s table = path t table := by
          by_cases inside : low32 (handle s) < countWord table
          · simp [path, ← handleEq, inside, headerEq inside]
          · simp [path, ← handleEq, inside]
        rw [trace, trace, tracePath]
        apply congrArg (fun f => (path t table).map f)
        funext site
        unfold expect
        split <;> simp [state, descriptor, input, output, stack, handleEq]⟩
  · intro base s extent table entry
    obtain ⟨run, zero, _, _, _, mem, effects, _, _⟩ := refinement entry
    exact ⟨finalState s table, run, zero, mem, effects⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s extent table entry
    refine ⟨finalState s table, (refinement entry).1, ?_⟩
    by_cases h : low32 (handle s) < countWord table <;>
      by_cases g : low32 (header s table) = high32 (handle s) <;>
      by_cases l : high32 (header s table) = 0#64 <;>
      simp [trace, path, beforeRange, indexed, matched, epilogue, h, g, l]
  · intro base s extent table entry
    obtain ⟨run, _, _, _, _, _, effects, traceEq, _⟩ := refinement entry
    exact ⟨finalState s table, run, traceEq, effects⟩

end Libp2p.Slot.X86_64
