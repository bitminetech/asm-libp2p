import X86.Effects
import Requirements.CheckAddrX86_64Equal
import Proofs.CheckAddrX86_64
import Proofs.CheckAddrX86_64Concurrency

namespace Libp2p.CheckAddr.X86_64

open X86
open Libp2p.VarintLength.X86_64 (applyStateWrites ambient StateEq writeN_outside)

private theorem trace_member {base : Val} {s : Cpu} {event}
    (member : event ∈ callTrace base s) :
    ∃ i : Fin (offsets).length, event =
      eventAt base s.regs.rdi s.regs.rsp i.val := by
  obtain ⟨i, belongs, equal⟩ := List.mem_map.mp member
  refine ⟨⟨i, ?_⟩, equal.symm⟩
  simp [path, offsets] at belongs ⊢
  omega

private theorem field_access (s : Cpu) (offset : Nat) (fits : offset + 8 ≤ addressBytes)
    (i : Fin 8) : InAddress s (field s offset + BitVec.ofNat 64 i.val) := by
  refine ⟨offset + i.val, by omega, ?_⟩
  simp only [field, BitVec.ofNat_add, BitVec.add_assoc]

private theorem accesses (base : Val) (s : Cpu) (event)
    (member : event ∈ callTrace base s) (access : Access) (known : access ∈ event.2)
    (i : Fin access.2.2) : Protected base s (access.2.1 + BitVec.ofNat 64 i.val) := by
  obtain ⟨k, rfl⟩ := trace_member member
  dsimp [eventAt] at known
  split at known
  all_goals simp only [List.mem_singleton, List.not_mem_nil] at known
  all_goals subst access
  · change Fin 8 at i
    exact .inr (.inr ⟨i.val, by have bound := i.isLt; unfold addressBytes; omega, rfl⟩)
  · exact .inr (.inr (field_access s portOffset (by decide) i))
  · exact .inr (.inl ⟨i, rfl⟩)

private theorem writes_frame (s : Cpu) (writes : List (Val × BitVec 8)) :
    let final := applyStateWrites s writes
    final.regs = s.regs ∧ final.rip = s.rip ∧ final.ms = s.ms := by
  induction writes generalizing s with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons w rest ih => exact ih {s with mem := s.mem.write w.1 w.2}

private theorem concurrency : ConcurrencyClaim := by
  intro base s entry slots size peers
  have code (w) (member : w ∈ slots.flatten) (i : Nat) (inside : i < (image).length) :
      base + BitVec.ofNat 64 i ≠ w.1 :=
    fun eq => (peers w member).2 (Or.inl ⟨⟨i, inside⟩, eq.symm⟩)
  have data (w) (member : w ∈ slots.flatten) (event) (observed : event ∈ callTrace base s)
      (write : Bool) (p : Val) (n : Nat) (present : (write,p,n) ∈ event.2)
      (i : Nat) (inside : i < n) : p + BitVec.ofNat 64 i ≠ w.1 := by
    intro eq
    exact (peers w member).2 (eq ▸ accesses base s event observed _ present ⟨i, inside⟩)
  obtain ⟨serial, _, run, zero, dest, sp, running, _, _, _, _⟩ := executes base s entry
  obtain ⟨final, scheduled, same⟩ := retires_schedule run slots size code data
  have frame := writes_frame (serial) slots.flatten
  have regs := (congrArg Cpu.regs same.1).trans frame.1
  have rip := (congrArg Cpu.rip same.1).trans frame.2.1
  have status := (congrArg Cpu.ms same.1).trans frame.2.2
  exact ⟨final, scheduled, congrArg Regs.rax regs |>.trans zero, rip.trans dest,
    (congrArg Regs.rsp regs).trans sp, status.trans running⟩

private theorem runs_deterministic {base : Val} {n : Nat} {s left right : Cpu}
    (a : Runs base n s left) (b : Runs base n s right) : left = right := by
  induction a generalizing right with
  | refl => cases b; rfl
  | step _ fetched next ih =>
    cases b with
    | step _ other suffix =>
      rw [fetched] at other
      cases other
      exact ih suffix

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s entry
    obtain ⟨serial, _, run, status, _⟩ := executes base s entry
    exact ⟨serial, run, status⟩
  · intro base s entry
    obtain ⟨serial, _, run, _, dest, sp, running, _, regs, _, _⟩ := executes base s entry
    exact ⟨serial, run, dest, sp, running, regs⟩
  · intro base s entry
    obtain ⟨serial, _, run, _, _, _, _, mem, _, _, _⟩ := executes base s entry
    exact ⟨serial, run, mem, accesses base s⟩
  · intro base s entry
    obtain ⟨serial, actual, run, _, dest, _, _, _, _, _, _⟩ := executes base s entry
    refine ⟨serial, run, actual, dest, fun _ steps => runs_deterministic steps actual, ?_⟩
    intro event member
    obtain ⟨i, rfl⟩ := trace_member member
    have offset : (offsets)[i.val] ∈ offsets := List.getElem_mem i.isLt
    simpa only [eventAt, getElem!_pos (offsets) i.val i.isLt] using (entry.returnOutside _ offset).symm
  · exact concurrency
  · intro base s t es et state stack _
    obtain ⟨sf, _, sr, _⟩ := executes base s es
    obtain ⟨tf, _, tr, _⟩ := executes base t et
    exact ⟨sf, tf, sr, tr, by simp [callTrace, stack, state]⟩
  · intro base s entry
    obtain ⟨serial, _, run, zero, _, _, _, mem, _, frame, bits⟩ := executes base s entry
    exact ⟨serial, run, mem, zero, frame, bits⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s entry
    obtain ⟨serial, actual, run, _, _, _, _, _, _, _, _⟩ := executes base s entry
    exact ⟨serial, run, actual, rfl⟩
  · intro base s entry
    obtain ⟨serial, _, run, _, _, _, running, _, _, frame, _⟩ := executes base s entry
    exact ⟨serial, run, running, frame⟩

end Libp2p.CheckAddr.X86_64
