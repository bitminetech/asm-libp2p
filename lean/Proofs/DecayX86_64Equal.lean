import X86.Effects
import Requirements.DecayX86_64Equal
import Proofs.DecayX86_64Concurrency

namespace Libp2p.Decay.X86_64

open X86
open Libp2p.VarintLength.X86_64 (applyStateWrites writeN_outside)

private theorem trace_member {base s event} (member : event ∈ callTrace base s) :
    ∃ i : Fin 14, event = eventAt base s i.val := by
  obtain ⟨i, belongs, equal⟩ := List.mem_map.mp member
  refine ⟨⟨i, ?_⟩, equal.symm⟩
  cases h : below (x86Product (counter s) (factor s)) (threshold s) <;>
    simp [path, h] at belongs <;> omega

private theorem accesses (base : Val) (s : Cpu) (event : Event)
    (member : event ∈ callTrace base s) (write : Bool) (p : Val) (n : Nat)
    (known : event.2 = some (write, p, n)) (i : Fin n) :
    Authorized s (p + BitVec.ofNat 64 i.val) := by
  obtain ⟨k, rfl⟩ := trace_member member
  dsimp [eventAt] at known
  split at known
  · cases known
    exact .inl ⟨i, rfl⟩
  · cases known
    exact .inr (.inl ⟨i, rfl⟩)
  · cases known
    exact .inr (.inr (.inl ⟨i, rfl⟩))
  · cases known
    exact .inl ⟨i, rfl⟩
  · cases known
    exact .inr (.inr (.inr ⟨i, rfl⟩))
  · contradiction

private theorem writes_frame (s : Cpu) (writes : List (Val × BitVec 8)) :
    let final := applyStateWrites s writes
    final.regs = s.regs ∧ final.rip = s.rip ∧ final.ms = s.ms ∧ final.mxcsr = s.mxcsr := by
  induction writes generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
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

private theorem concurrency : ConcurrencyClaim := by
  intro base s entry slots size peers
  have code (w) (member : w ∈ slots.flatten) (i : Nat) (inside : i < image.length) :
      base + BitVec.ofNat 64 i ≠ w.1 :=
    fun eq => (peers w member).2 (Or.inl ⟨⟨i, inside⟩, eq.symm⟩)
  have data (w) (member : w ∈ slots.flatten) (event) (observed : event ∈ callTrace base s)
      (write : Bool) (p : Val) (n : Nat) (present : event.2 = some (write, p, n))
      (i : Nat) (inside : i < n) : p + BitVec.ofNat 64 i ≠ w.1 := by
    intro eq
    exact (peers w member).2 (.inr (eq ▸ accesses base s event observed write p n present ⟨i, inside⟩))
  obtain ⟨serial, run, dest, mem, zero, sp, running, _, flags, _⟩ := executes base s entry
  obtain ⟨final, scheduled, same⟩ := retires_schedule run slots size code data
  have frame := writes_frame serial slots.flatten
  have regs := (congrArg Cpu.regs same.1).trans frame.1
  have rip := (congrArg Cpu.rip same.1).trans frame.2.1
  have status := (congrArg Cpu.ms same.1).trans frame.2.2.1
  have csr := (congrArg Cpu.mxcsr same.1).trans frame.2.2.2
  refine ⟨final, scheduled, (congrArg Regs.rax regs).trans zero, rip.trans dest,
    (congrArg Regs.rsp regs).trans sp, status.trans (running.trans entry.running), csr.trans flags, ?_⟩
  intro i
  rw [same.2, writes_cell _ _ _ (fun w member eq =>
    (peers w member).2 (.inr (.inl ⟨i, eq.symm⟩))), mem]
  rfl

private theorem observed_deterministic {base s l r e f}
    (a : ObservedStep base s l e) (b : ObservedStep base s r f) : l = r := by
  cases a with
  | exec _ _ _ fa =>
    cases b with
    | exec _ _ _ fb =>
      rw [Option.some.inj (fa.symm.trans fb)]

private theorem retires_deterministic {base s l r events}
    (a : Retires base events s l) (b : Retires base events s r) : l = r := by
  induction a generalizing r with
  | done => cases b; rfl
  | next step tail ih =>
    cases b with
    | next other rest =>
      have eq := observed_deterministic step other
      cases eq
      exact ih rest

private theorem length_trace (base : Val) (s : Cpu) :
    (callTrace base s).length = if below (product s) (threshold s) then 14 else 13 := by
  unfold callTrace path product
  cases below (x86Product (counter s) (factor s)) (threshold s) <;> simp

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s entry
    obtain ⟨final, run, _, mem, zero, _, _, _, _, _⟩ := executes base s entry
    exact ⟨final, run, zero, mem, by rw [mem, readSize_writeSize_q]⟩
  · intro base s entry
    obtain ⟨final, run, dest, _, _, sp, running, gprs, _, xmm⟩ := executes base s entry
    exact ⟨final, run, dest, sp, running.trans entry.running, gprs, xmm⟩
  · intro base s entry
    obtain ⟨final, run, _, mem, _, _, _, _, _, _⟩ := executes base s entry
    refine ⟨final, run, ?_, accesses base s⟩
    intro a apart
    rw [mem]
    exact writeN_outside _ _ _ _ 8 (fun i inside hit => apart ⟨⟨i, inside⟩, hit⟩)
  · intro base s entry
    obtain ⟨final, run, dest, _, _, _, _, _, _, _⟩ := executes base s entry
    refine ⟨final, run, dest, fun other actual => retires_deterministic actual run, ?_, ?_⟩
    · intro event member
      obtain ⟨i, rfl⟩ := trace_member member
      have member : offsets[i.val] ∈ offsets := List.getElem_mem i.isLt
      simpa only [eventAt, getElem!_pos offsets i.val i.isLt] using (entry.returnOutside _ member).symm
    · rw [length_trace]
      split <;> decide
  · exact concurrency
  · intro base s t es et di si dx sp _ c f m
    obtain ⟨sf, sr, _⟩ := executes base s es
    obtain ⟨tf, tr, _⟩ := executes base t et
    have same : path s = path t := by unfold path; rw [c, f, m]
    refine ⟨sf, tf, sr, tr, ?_⟩
    unfold callTrace
    rw [same]
    apply List.map_congr_left
    intro i _
    unfold eventAt
    rw [di, si, dx, sp]
  · intro base s entry
    obtain ⟨final, run, _, mem, zero, _, _, _, flags, _⟩ := executes base s entry
    exact ⟨final, run, mem, zero, flags⟩
  · intro base s entry
    obtain ⟨final, run, _⟩ := executes base s entry
    exact ⟨final, run, length_trace base s⟩
  · intro base s entry
    obtain ⟨final, run, _, _, _, _, running, _, flags, _⟩ := executes base s entry
    exact ⟨final, run, running.trans entry.running, flags⟩

end Libp2p.Decay.X86_64
