import X86.Effects
import Requirements.BehaviourPenaltyX86_64Equal
import Proofs.BehaviourPenaltyX86_64Concurrency
import Proofs.BehaviourPenaltyX86_64Numeric

namespace Libp2p.BehaviourPenalty.X86_64

open X86
open Libp2p.VarintLength.X86_64 (applyStateWrites StateEq writeN_outside)

private theorem trace_member {base : Val} {s : Cpu} {event}
    (member : event ∈ callTrace base s) :
    ∃ i : Fin (offsets).length, event =
      eventAt base s.regs.rsi s.regs.rdi s.regs.rsp i.val := by
  obtain ⟨i, belongs, equal⟩ := List.mem_map.mp member
  refine ⟨⟨i, ?_⟩, equal.symm⟩
  cases high : (inputWord s).msb <;> simp [path, offsets, high] at belongs ⊢ <;> omega

private theorem accesses (base : Val) (s : Cpu) (event)
    (member : event ∈ callTrace base s) (access : Access) (known : access ∈ event.2)
    (i : Fin access.2.2) : Protected base s (access.2.1 + BitVec.ofNat 64 i.val) := by
  obtain ⟨k, rfl⟩ := trace_member member
  dsimp [eventAt] at known
  split at known
  · simp only [List.mem_singleton] at known
    subst access
    exact .inr (.inr (.inl ⟨i, rfl⟩))
  · simp only [List.mem_singleton] at known
    subst access
    exact .inr (.inl ⟨i, rfl⟩)
  · simp only [List.mem_singleton] at known
    subst access
    exact .inr (.inl ⟨i, rfl⟩)
  · simp only [List.mem_singleton] at known
    subst access
    exact .inr (.inr (.inr ⟨i, rfl⟩))
  · simp at known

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

private theorem executes (base : Val) (s : Cpu) (entry : Entry base s) :
    ∃ out, Run base s out ∧ out.regs.rax = 0 ∧ out.rip = s.mem.readSize .q s.regs.rsp ∧
      out.regs.rsp = s.regs.rsp + 8 ∧ out.ms = none ∧ out.mem = referenceMemory s ∧
      Preserved s out ∧ out.mxcsr = s.mxcsr ||| stickyBits (result s).2 := by
  let count := inputWord s
  let branchState := branch (Libp2p.ShellSize.X86_64.testZero
    ((s.setReg .q .rax count).setRip (s.rip + 3)) .rax 3) count
  obtain ⟨_, _, loaded, memory, _, control, _, pointer, _, _⟩ := branchEntry base s entry
  have pointerAfter : (converted branchState count).regs.rdi = s.regs.rdi := by
    unfold converted
    split <;> exact pointer
  have memoryAfter : (converted branchState count).mem = s.mem := by
    unfold converted
    split <;> exact memory
  have mode : mxcsrRC branchState.mxcsr = 0 := by
    rw [show branchState.mxcsr = s.mxcsr from control]
    exact entry.rounding
  have numeric := converted_reference branchState (counterWord s) count loaded mode (by
    unfold counterWord
    rw [pointerAfter, memoryAfter])
  obtain ⟨out, run, mem, zero, sp, pc, live, flags, frame⟩ := retiresComplete base s entry
  have stored : out.mem = referenceMemory s := by
    change out.mem = s.mem.writeSize .q s.regs.rdi (result s).1
    exact mem.trans (congrArg (s.mem.writeSize .q s.regs.rdi) numeric.1)
  have accrued : out.mxcsr = s.mxcsr ||| stickyBits (result s).2 := by
    exact flags.trans (numeric.2.trans (congrArg (fun c => c ||| stickyBits (result s).2) control))
  exact ⟨out, run, zero, pc, sp, live, stored, frame, accrued⟩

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
    (peers w member).2 (Or.inr (Or.inl ⟨i, eq.symm⟩))), mem]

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

private theorem traceLength (base : Val) (s : Cpu) :
    (callTrace base s).length = stepCount s := by
  cases high : (inputWord s).msb <;> simp [callTrace, path, stepCount, high]

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s entry
    obtain ⟨final, run, zero, _, _, _, mem, _, flags⟩ := executes base s entry
    refine ⟨final, run, zero, mem, ?_, flags⟩
    rw [mem, referenceMemory, readSize_writeSize_q]
  · intro base s entry
    obtain ⟨final, run, _, dest, sp, running, _, regs, _⟩ := executes base s entry
    exact ⟨final, run, dest, sp, running, regs⟩
  · intro base s entry
    obtain ⟨final, run, _, _, _, _, mem, _⟩ := executes base s entry
    refine ⟨final, run, ?_, accesses base s⟩
    intro a apart
    rw [mem]
    change (s.mem.writeN s.regs.rdi (result s).1 8).read a = s.mem.read a
    exact writeN_outside _ _ _ _ 8 (fun i hi hit => apart ⟨⟨i, hi⟩, hit⟩)
  · intro base s entry
    obtain ⟨final, run, _, dest, _, _, _⟩ := executes base s entry
    have actual : Runs base (stepCount s) s final := traceLength base s ▸ actual_steps run
    refine ⟨final, run, actual, traceLength base s, dest, fun _ steps => runs_deterministic steps actual, ?_⟩
    intro event member
    obtain ⟨i, rfl⟩ := trace_member member
    have offset : offsets[i.val] ∈ offsets := List.getElem_mem i.isLt
    simpa only [eventAt, getElem!_pos offsets i.val i.isLt] using (entry.returnOutside _ offset).symm
  · exact concurrency
  · intro base s t es et output input stack _ high
    obtain ⟨sf, sr, _⟩ := executes base s es
    obtain ⟨tf, tr, _⟩ := executes base t et
    exact ⟨sf, tf, sr, tr, by simp only [callTrace, path, input, output, stack, high]⟩
  · intro base s entry
    obtain ⟨final, run, zero, _, _, _, mem, frame, _⟩ := executes base s entry
    exact ⟨final, run, mem, zero, frame⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s entry
    obtain ⟨final, run, _⟩ := executes base s entry
    exact ⟨final, run, traceLength base s ▸ actual_steps run⟩
  · intro base s entry
    obtain ⟨final, run, _, _, _, running, _, frame, _⟩ := executes base s entry
    exact ⟨final, run, running, frame⟩

end Libp2p.BehaviourPenalty.X86_64

#print axioms Libp2p.BehaviourPenalty.X86_64.equal
