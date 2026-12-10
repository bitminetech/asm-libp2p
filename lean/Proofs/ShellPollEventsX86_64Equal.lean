import X86.Effects
import Requirements.ShellPollEventsX86_64Equal
import Proofs.ShellPollEventsX86_64Concurrency
import Proofs.ShellPollEventsReference

namespace Libp2p.ShellPollEvents.X86_64

open X86
open Libp2p.VarintLength.X86_64 (applyStateWrites ambient StateEq writeN_outside)

private theorem trace_member {layout : Layout} {base : Val} {s : Cpu} {event}
    (member : event ∈ callTrace layout base s) :
    ∃ i : Fin (offsets layout).length, event =
      eventAt layout base s.regs.rdi (readAddress layout s) s.regs.rdx s.regs.rsp i.val := by
  obtain ⟨i, belongs, equal⟩ := List.mem_map.mp member
  refine ⟨⟨i, ?_⟩, equal.symm⟩
  cases layout <;> simp_all [path, offsets] <;> omega

private theorem accesses (layout : Layout) (base : Val) (s : Cpu) (event)
    (member : event ∈ callTrace layout base s) (access : Access) (known : access ∈ event.2) :
    access ∈ [(false, s.regs.rdi, 8), (false, readAddress layout s, 2),
      (true, s.regs.rdx, 8), (false, s.regs.rsp, 8)] := by
  obtain ⟨i, rfl⟩ := trace_member member
  dsimp [eventAt] at known
  split at known <;> simp_all

private theorem writes_frame (s : Cpu) (writes : List (Val × BitVec 8)) :
    let final := applyStateWrites s writes
    final.regs = s.regs ∧ final.rip = s.rip ∧ final.ms = s.ms := by
  induction writes generalizing s with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons w rest ih => exact ih {s with mem := s.mem.write w.1 w.2}

private theorem writes_cell (s : Cpu) (writes : List (Val × BitVec 8)) (address : Val)
    (separate : ∀ w ∈ writes, address ≠ w.1) :
    (applyStateWrites s writes).mem.read address = s.mem.read address := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (applyStateWrites {s with mem := s.mem.write w.1 w.2} rest).mem.read address = _
    rw [ih _ (fun w member => separate w (List.mem_cons_of_mem _ member))]
    exact Mem.read_write_ne _ _ _ _ (separate w List.mem_cons_self)

private theorem concurrency (layout : Layout) : ConcurrencyClaim layout := by
  intro base s entry slots size code input field output stack
  have data (w) (member : w ∈ slots.flatten) (event) (observed : event ∈ callTrace layout base s)
      (write : Bool) (p : Val) (n : Nat) (present : (write,p,n) ∈ event.2)
      (i : Nat) (inside : i < n) : p + BitVec.ofNat 64 i ≠ w.1 := by
    have access := accesses layout base s event observed _ present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at access
    rcases access with h | h | h | h
    · cases h; exact input w member i inside
    · cases h; exact field w member i inside
    · cases h; exact output w member i inside
    · cases h; exact stack w member i inside
  obtain ⟨zero, mem, dest, sp, running, _, _, _⟩ := refinement layout base s entry
  obtain ⟨final, scheduled, same⟩ := retires_schedule (observed_steps layout base s entry) slots size code data
  have frame := writes_frame (finalState layout s) slots.flatten
  have regs := (congrArg Cpu.regs same.1).trans frame.1
  have rip := (congrArg Cpu.rip same.1).trans frame.2.1
  have status := (congrArg Cpu.ms same.1).trans frame.2.2
  refine ⟨final, scheduled, by rw [regs, zero], rip.trans dest,
    by rw [regs, sp], status.trans running, ?_⟩
  intro i inside
  rw [same.2, writes_cell _ _ _ (fun w member => output w member i inside), mem]

theorem equal (layout : Layout) : Discv5.Baseline.Equal (requirements layout) := by
  constructor
  · intro base s entry
    obtain ⟨zero, mem, _, _, _, _, _, _⟩ := refinement layout base s entry
    refine ⟨finalState layout s, observed_steps layout base s entry, zero, mem, ?_, ?_⟩
    · rw [mem, referenceMemory]
      exact readSize_writeSize_q _ _ _
    · exact output_high_zero _
  · intro base s entry
    obtain ⟨_, _, dest, sp, running, regs, _, _⟩ := refinement layout base s entry
    exact ⟨finalState layout s, observed_steps layout base s entry, dest, sp, running, regs⟩
  · intro base s entry
    have extent := entry.arrayBorrow.extent
    refine ⟨finalState layout s, observed_steps layout base s entry, ?_,
      address_exact extent, address_even extent, accesses layout base s⟩
    intro a apart
    rw [(refinement layout base s entry).2.1]
    unfold referenceMemory
    exact writeN_outside _ _ _ _ 8 apart
  · intro base s entry
    have run := actual_steps layout base s entry
    refine ⟨finalState layout s, observed_steps layout base s entry, run, ?_,
      (refinement layout base s entry).2.2.1, fun _ steps => runs_deterministic steps run, ?_⟩
    · cases layout <;> rfl
    · intro event member
      obtain ⟨i, rfl⟩ := trace_member member
      have offset : (offsets layout)[i.val] ∈ offsets layout := List.getElem_mem i.isLt
      simpa only [eventAt, getElem!_pos (offsets layout) i.val i.isLt] using (entry.returnOutside _ offset).symm
  · exact concurrency layout
  · intro base s t es et input array output stack _ idx
    refine ⟨finalState layout s, finalState layout t, observed_steps layout base s es,
      observed_steps layout base t et, ?_⟩
    unfold callTrace readAddress
    rw [input, array, output, stack, idx]
  · intro base s entry
    obtain ⟨zero, mem, _, _, _, _, frame, bits⟩ := refinement layout base s entry
    exact ⟨finalState layout s, observed_steps layout base s entry, mem, zero, frame, bits⟩
  · refine ⟨?_, fun base s entry =>
      ⟨finalState layout s, observed_steps layout base s entry, actual_steps layout base s entry⟩⟩
    cases layout <;> decide +kernel
  · intro base s entry
    obtain ⟨_, _, _, _, running, _, frame, _⟩ := refinement layout base s entry
    exact ⟨finalState layout s, observed_steps layout base s entry, running, frame⟩

theorem POSIX.equal : Discv5.Baseline.Equal POSIX.requirements := Libp2p.ShellPollEvents.X86_64.equal .posix
theorem Windows.equal : Discv5.Baseline.Equal Windows.requirements := Libp2p.ShellPollEvents.X86_64.equal .windows

end Libp2p.ShellPollEvents.X86_64
