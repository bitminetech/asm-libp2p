import X86.Effects
import Requirements.EventRoomX86_64Equal
import Proofs.EventRoomX86_64Concurrency
import Proofs.EventRoomX86_64Serial

namespace Libp2p.EventRoom.X86_64

open X86
open Libp2p.VarintLength.X86_64 (applyStateWrites ambient StateEq writeN_outside)

set_option linter.unusedSimpArgs false

private theorem pathFacts (tag : Val) :
    (path tag).length = stepsFor tag ∧ (∀ i ∈ path tag, i < 37) ∧
    (∀ i ∈ path tag, i = 5 ∨ i = 7 → tag = 24) ∧ (15 ∈ path tag → tag = 4) := by
  by_cases a : tag = 24#64
  · simp [path, stepsFor, a]
  by_cases b : tag = 4#64
  · simp [path, stepsFor, a, b] <;> decide
  by_cases c : tag = 21#64
  · simp [path, stepsFor, a, b, c] <;> decide
  by_cases d : tag = 6#64
  · simp [path, stepsFor, a, b, c, d] <;> decide
  by_cases e : tag = 3#64
  · simp [path, stepsFor, a, b, c, d, e] <;> decide
  by_cases f : tag = 8#64
  · simp [path, stepsFor, a, b, c, d, e, f] <;> decide
  · simp [path, stepsFor, a, b, c, d, e, f] <;> decide

private theorem lengthTrace (base : Val) (s : Cpu) :
    (callTrace base s).length = stepsFor (kind s) := by
  simpa [callTrace] using (pathFacts (kind s)).1

private theorem trace_member {base : Val} {s : Cpu} {event}
    (member : event ∈ callTrace base s) :
    ∃ i : Fin offsets.length, i.val ∈ path (kind s) ∧
      event = eventAt base s.regs.rdi s.regs.rsi (quicAddress s) s.regs.rdx s.regs.rsp i.val := by
  obtain ⟨i, belongs, equal⟩ := List.mem_map.mp member
  exact ⟨⟨i, (pathFacts (kind s)).2.1 i belongs⟩, belongs, equal.symm⟩


private theorem accesses (base : Val) (s : Cpu) (entry : Entry base s) (event)
    (member : event ∈ callTrace base s) (access : Access) (known : access ∈ event.2)
    (i : Fin access.2.2) : Protected base s (access.2.1 + BitVec.ofNat 64 i.val) := by
  obtain ⟨k, belongs, rfl⟩ := trace_member member
  obtain ⟨available, valid, _⟩ := entry.inputSpan
  have header : 16 ≤ (size s).toNat := valid.event.header
  have fixed : 2008 ≤ (stateSize s).toNat := valid.fixed
  have withinEvent (offset : Nat) (fit : offset + 8 ≤ (size s).toNat) (i : Fin 8) :
      Protected base s (s.regs.rsi + BitVec.ofNat 64 offset + BitVec.ofNat 64 i.val) :=
    .inr (.inr (.inl ⟨⟨offset + i.val, by omega⟩, by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩))
  have withinState (offset : Nat) (fit : offset + 8 ≤ (stateSize s).toNat) (i : Fin 8) :
      Protected base s (s.regs.rdi + BitVec.ofNat 64 offset + BitVec.ofNat 64 i.val) :=
    .inr (.inl ⟨⟨offset + i.val, by omega⟩, by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩)
  have withinQueue (tag : kind s = 24) (offset : Nat) (bound : offset + 8 ≤ 24) (i : Fin 8) :
      Protected base s (quicAddress s + BitVec.ofNat 64 offset + BitVec.ofNat 64 i.val) := by
    have layout := valid.quic (show (input s).kind = 24 by simp [input, tag])
    have fit := layout.reads_fit.2
    change (quicOffset s).toNat + 24 ≤ (stateSize s).toNat at fit
    simpa [quicAddress, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.add_assoc] using
      withinState ((quicOffset s).toNat + offset) (by omega) i
  dsimp [eventAt] at known
  split at known <;> simp only [List.mem_singleton, List.not_mem_nil] at known
  · subst access
    exact withinEvent 8 header i
  · subst access
    exact withinState 1504 (by omega) i
  · subst access
    rename_i atFive
    have tag := (pathFacts (kind s)).2.2.1 _ belongs (.inl atFive)
    simpa using withinQueue tag 0 (by decide) i
  · subst access
    rename_i atSeven
    have tag := (pathFacts (kind s)).2.2.1 _ belongs (.inr atSeven)
    exact withinQueue tag 16 (by decide) i
  · subst access
    simpa using withinEvent 0 (by omega) i
  · subst access
    rename_i atFifteen
    have tag := (pathFacts (kind s)).2.2.2 (atFifteen ▸ belongs)
    have fits := (valid.event.received (show (input s).kind = 4 by simp [input, tag])).1
    change 32 + (count s).toNat ≤ (size s).toNat at fits
    exact withinEvent 24 (by omega) i
  · subst access
    exact withinState 1336 (by omega) i
  · subst access
    exact .inr (.inr (.inr (.inl ⟨i, rfl⟩)))
  · subst access
    exact .inr (.inr (.inr (.inr ⟨i, rfl⟩)))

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

private theorem concurrency : ConcurrencyClaim := by
  intro base s entry slots size peers
  have code (w) (member : w ∈ slots.flatten) (i : Nat) (inside : i < (image).length) :
      base + BitVec.ofNat 64 i ≠ w.1 :=
    fun eq => (peers w member).2 (Or.inl ⟨⟨i, inside⟩, eq.symm⟩)
  have data (w) (member : w ∈ slots.flatten) (event) (observed : event ∈ callTrace base s)
      (write : Bool) (p : Val) (n : Nat) (present : (write,p,n) ∈ event.2)
      (i : Nat) (inside : i < n) : p + BitVec.ofNat 64 i ≠ w.1 := by
    intro eq
    exact (peers w member).2 (eq ▸ accesses base s entry event observed _ present ⟨i, inside⟩)
  obtain ⟨serial, run, zero, dest, sp, running, mem, _⟩ := executes base s entry
  obtain ⟨final, scheduled, same⟩ := retires_schedule run slots size code data
  have frame := writes_frame serial slots.flatten
  have regs := (congrArg Cpu.regs same.1).trans frame.1
  have rip := (congrArg Cpu.rip same.1).trans frame.2.1
  have status := (congrArg Cpu.ms same.1).trans frame.2.2
  refine ⟨final, scheduled, by rw [regs, zero] <;> rfl, rip.trans dest,
    by rw [regs, sp] <;> rfl, status.trans running, ?_⟩
  intro i
  rw [same.2, writes_cell _ _ _ (fun w member eq =>
    (peers w member).2 (.inr (.inr (.inr (.inl ⟨i, eq.symm⟩))))), mem]

private theorem actual_steps {base : Val} {s t : Cpu} {trace : List Event}
    (run : Retires base trace s t) : Runs base trace.length s t := by
  induction run with
  | done => exact .refl _
  | next one _ ih =>
    cases one with
    | exec _ running fetched => exact .step running fetched ih

private theorem runs_deterministic {base : Val} {n : Nat} {s t u : Cpu}
    (a : Runs base n s t) (b : Runs base n s u) : t = u := by
  induction a generalizing u with
  | refl => cases b; rfl
  | step _ fetchA _ ih =>
    cases b with
    | step _ fetchB tail =>
      have instructionsEqual := Option.some.inj (fetchA.symm.trans fetchB)
      cases instructionsEqual
      exact ih tail

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s entry
    obtain ⟨final, run, zero, _, _, _, mem, _⟩ := executes base s entry
    refine ⟨final, run, zero, mem, ?_⟩
    · rw [mem, referenceMemory, readSize_writeSize_q]
  · intro base s entry
    obtain ⟨final, run, _, dest, sp, running, _, regs, _, _⟩ := executes base s entry
    exact ⟨final, run, dest, sp, running, regs⟩
  · intro base s entry
    obtain ⟨final, run, _, _, _, _, mem, _⟩ := executes base s entry
    refine ⟨final, run, ?_, accesses base s entry⟩
    intro a apart
    rw [mem]
    change (s.mem.writeN s.regs.rdx (result s) 8).read a = s.mem.read a
    exact writeN_outside _ _ _ _ 8 (fun i hi hit => apart ⟨⟨i, hi⟩, hit⟩)
  · intro base s entry
    obtain ⟨final, run, _, dest, _, _, _⟩ := executes base s entry
    have actual : Runs base (stepsFor (kind s)) s final := lengthTrace base s ▸ actual_steps run
    refine ⟨final, run, actual, lengthTrace base s, dest, fun _ steps => runs_deterministic steps actual, ?_⟩
    intro event member
    obtain ⟨i, _, rfl⟩ := trace_member member
    have offset : offsets[i.val] ∈ offsets := List.getElem_mem i.isLt
    simpa only [eventAt, getElem!_pos offsets i.val i.isLt] using (entry.returnOutside _ offset).symm
  · exact concurrency
  · intro base s t es et state event output stack _ tag queue
    obtain ⟨sf, sr, _⟩ := executes base s es
    obtain ⟨tf, tr, _⟩ := executes base t et
    refine ⟨sf, tf, sr, tr, ?_⟩
    have same : ∀ i ∈ path (kind s), eventAt base s.regs.rdi s.regs.rsi
        (quicAddress s) s.regs.rdx s.regs.rsp i = eventAt base t.regs.rdi t.regs.rsi
        (quicAddress t) t.regs.rdx t.regs.rsp i := by
      intro i member
      have queues := (pathFacts (kind s)).2.2.1 i member
      simp only [eventAt, state, event, output, stack]
      split <;> try rfl
      · rw [queue (queues (.inl rfl))]
      · rw [queue (queues (.inr rfl))]
    unfold callTrace
    rw [← tag]
    exact List.map_congr_left same
  · intro base s entry
    obtain ⟨final, run, zero, _, _, _, mem, _, frame, bits⟩ := executes base s entry
    exact ⟨final, run, mem, zero, frame, bits⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s entry
    obtain ⟨final, run, _⟩ := executes base s entry
    exact ⟨final, run, lengthTrace base s ▸ actual_steps run⟩
  · intro base s entry
    obtain ⟨final, run, _, _, _, running, _, _, frame, _⟩ := executes base s entry
    exact ⟨final, run, running, frame⟩

end Libp2p.EventRoom.X86_64
