import X86.Effects
import Requirements.ShellPollSetX86_64Equal
import Proofs.ShellPollSetX86_64Concurrency
import Proofs.ShellPollSetReference

namespace Libp2p.ShellPollSet.X86_64

open X86
open Libp2p.VarintLength.X86_64 (applyStateWrites ambient StateEq writeN_outside)

private theorem trace_member {layout : Layout} {base : Val} {s : Cpu} {event}
    (member : event ∈ callTrace layout base s) :
    ∃ i : Fin (offsets layout).length, event =
      eventAt layout base s.regs.rdi s.regs.rsi s.regs.rdx (record layout s) s.regs.rsp i.val := by
  obtain ⟨i, belongs, equal⟩ := List.mem_map.mp member
  refine ⟨⟨i, ?_⟩, equal.symm⟩
  cases layout <;> simp_all [path, offsets] <;> omega

set_option maxHeartbeats 1500000 in
private theorem accesses (layout : Layout) (base : Val) (s : Cpu) (event)
    (member : event ∈ callTrace layout base s) (access : Access) (known : access ∈ event.2)
    (i : Fin access.2.2) : Protected layout base s (access.2.1 + BitVec.ofNat 64 i.val) := by
  obtain ⟨k, rfl⟩ := trace_member member
  dsimp [eventAt] at known
  split at known
  all_goals try simp only [List.mem_singleton] at known
  all_goals try subst access
  all_goals try simp only [socketWidth] at i ⊢
  all_goals first
    | exact .inr (.inr (.inr (.inl ⟨i, rfl⟩)))
    | exact .inr (.inl ⟨⟨i.val, by have hi := i.isLt; omega⟩, rfl⟩)
    | exact .inr (.inr (.inl ⟨⟨i.val, by have hi := i.isLt; omega⟩, rfl⟩))
    | exact .inr (.inr (.inr (.inr (.inr ⟨i, rfl⟩))))
    | exact .inr (.inr (.inr (.inr (.inl (record_contains (.inl ⟨i, rfl⟩))))))
    | exact .inr (.inr (.inr (.inr (.inl (record_contains (.inr (.inl ⟨i, rfl⟩)))))))
    | exact .inr (.inr (.inr (.inr (.inl (record_contains (.inr (.inr ⟨i, rfl⟩)))))))
    | contradiction


private theorem padding_frame (s : Cpu) (i : Fin 4) :
    let p := record .windows s
    (referenceMemory .windows s).read (p + BitVec.ofNat 64 (12 + i.val)) =
      s.mem.read (p + BitVec.ofNat 64 (12 + i.val)) := by
  let p := record .windows s
  let a := p + BitVec.ofNat 64 (12 + i.val)
  have absent (delta n : Nat) (bound : delta + n ≤ 12) :
      ¬ InBytes a (p + BitVec.ofNat 64 delta) n := by
    rintro ⟨j, eq⟩
    have e : BitVec.ofNat 64 (12 + i.val) = BitVec.ofNat 64 (delta + j.val) := by
      apply (BitVec.add_right_inj p).mp
      simpa [a, BitVec.ofNat_add, BitVec.add_assoc] using eq
    have ismall := i.isLt
    have jsmall := j.isLt
    have d := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at d
    omega
  exact (outside_store _ .w _ _ _ (absent 10 2 (by decide))).trans
    ((outside_store _ .w _ _ _ (absent 8 2 (by decide))).trans
      (outside_store _ .q _ _ _ (by simpa using absent 0 8 (by decide))))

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
  intro base s entry slots size peers
  have code (w) (member : w ∈ slots.flatten) (i : Nat) (inside : i < (image layout).length) :
      base + BitVec.ofNat 64 i ≠ w.1 :=
    fun eq => (peers w member).2 (Or.inl ⟨⟨i, inside⟩, eq.symm⟩)
  have data (w) (member : w ∈ slots.flatten) (event) (observed : event ∈ callTrace layout base s)
      (write : Bool) (p : Val) (n : Nat) (present : (write,p,n) ∈ event.2)
      (i : Nat) (inside : i < n) : p + BitVec.ofNat 64 i ≠ w.1 := by
    intro eq
    exact (peers w member).2 (eq ▸ accesses layout base s event observed _ present ⟨i, inside⟩)
  obtain ⟨zero, mem, dest, sp, running, _, _, _⟩ := refinement layout base s entry
  obtain ⟨final, scheduled, same⟩ := retires_schedule (observed_steps layout base s entry) slots size code data
  have frame := writes_frame (finalState layout s) slots.flatten
  have regs := (congrArg Cpu.regs same.1).trans frame.1
  have rip := (congrArg Cpu.rip same.1).trans frame.2.1
  have status := (congrArg Cpu.ms same.1).trans frame.2.2
  refine ⟨final, scheduled, by rw [regs, zero], rip.trans dest,
    by rw [regs, sp], status.trans running, ?_⟩
  intro i
  rw [same.2, writes_cell _ _ _ (fun w member eq =>
    (peers w member).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, eq.symm⟩)))))), mem]

theorem equal (layout : Layout) : Discv5.Baseline.Equal (requirements layout) := by
  constructor
  · intro base s entry
    obtain ⟨zero, mem, _, _, _, _, _, _⟩ := refinement layout base s entry
    exact ⟨finalState layout s, observed_steps layout base s entry, zero, mem⟩
  · intro base s entry
    obtain ⟨_, _, dest, sp, running, regs, _, _⟩ := refinement layout base s entry
    exact ⟨finalState layout s, observed_steps layout base s entry, dest, sp, running, regs⟩
  · intro base s entry
    refine ⟨finalState layout s, observed_steps layout base s entry, ?_, ?_,
      record_bounds entry.arrayBorrow, accesses layout base s⟩
    · intro a apart
      rw [(refinement layout base s entry).2.1]
      exact outside_referenceMemory layout s a apart
    · intro i windows
      subst layout
      rw [(refinement .windows base s entry).2.1]
      exact padding_frame s i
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
  · intro base s t es et socket events index array stack _ idx
    refine ⟨finalState layout s, finalState layout t, observed_steps layout base s es,
      observed_steps layout base t et, ?_⟩
    unfold callTrace record
    rw [socket, events, index, array, stack, idx]
  · intro base s entry
    obtain ⟨zero, mem, _, _, _, _, frame, bits⟩ := refinement layout base s entry
    exact ⟨finalState layout s, observed_steps layout base s entry, mem, zero, frame, bits⟩
  · refine ⟨?_, fun base s entry =>
      ⟨finalState layout s, observed_steps layout base s entry, actual_steps layout base s entry⟩⟩
    cases layout <;> decide +kernel
  · intro base s entry
    obtain ⟨_, _, _, _, running, _, frame, _⟩ := refinement layout base s entry
    exact ⟨finalState layout s, observed_steps layout base s entry, running, frame⟩

theorem POSIX.equal : Discv5.Baseline.Equal POSIX.requirements := Libp2p.ShellPollSet.X86_64.equal .posix
theorem Windows.equal : Discv5.Baseline.Equal Windows.requirements := Libp2p.ShellPollSet.X86_64.equal .windows

end Libp2p.ShellPollSet.X86_64
