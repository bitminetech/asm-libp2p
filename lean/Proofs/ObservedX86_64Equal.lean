import Requirements.ObservedX86_64Equal

namespace Libp2p.Observed.X86_64

open X86
open Libp2p.VarintLength.X86_64 (ambient)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 5000000 in
private theorem ambient_step (s : Cpu) (inst : Instr) (member : inst ∈ instructions)
    (running : s.ms = none) : ambient (step inst s) = ambient s := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try rfl
  all_goals
    simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setRipChecked,
      Cpu.setFlags, Cpu.undefBit, Cpu.halt, ambient]
  all_goals split <;> (try simp) <;> (try split) <;> simp

private theorem ambient_run {base : Val} {scope : Access → Prop} {sites : List Nat} {s t : Cpu}
    (trace : FetchTrace base scope sites s t) : ambient t = ambient s := by
  induction trace with
  | done => rfl
  | @next i rest s t bound running _ _ _ _ ih =>
    have mem : instructions[i]! ∈ instructions := by
      rw [getElem!_pos instructions i (show i < instructions.length from bound)]
      exact List.getElem_mem _
    exact ih.trans (ambient_step s _ mem running)

private theorem serial (base : Val) (s : Cpu) (entry : Entry base s) :
    ∃ final, Run base s final ∧ Output s final ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
      final.ms = none ∧ final.regs.rsp = s.regs.rsp + 8 ∧ savedRegs final.regs = savedRegs s.regs ∧
      (∀ a, Outside s.regs.rdx 32 a → final.mem.read a = s.mem.read a) ∧
      ambient final = ambient s ∧
      FirstReturn base (s.mem.readSize .q s.regs.rsp) (path (ipv6 s) (quic s)).length s final := by
  have trace := fetched_path base s entry.pc entry.code entry.running entry.codeOutside entry.canBranch
  obtain ⟨pc, status, sp, mem, active, saved⟩ :=
    decoded_return s entry.running entry.canBranch entry.returnCanonical entry.stack
  refine ⟨_, trace, ⟨status, ?_⟩, pc, active, sp, saved, ?_, ambient_run trace,
    trace.firstReturn entry.returnOutside pc⟩
  · rw [mem]
    exact body_bytes s
  · intro a away
    rw [mem]
    exact body_frame s a (fun i hi => (away i hi).symm)

private theorem termination : TerminationClaim := by
  intro base s entry
  obtain ⟨final, run, _, _, _, _, _, _, _, first⟩ := serial base s entry
  exact ⟨final, run, first, path_bound _ _⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · refine ⟨wire_eq_toBytes, ?_⟩
    intro base s entry
    obtain ⟨final, run, output, _⟩ := serial base s entry
    exact ⟨final, run, output⟩
  · intro base s entry
    obtain ⟨final, run, _, pc, active, sp, regs, _⟩ := serial base s entry
    exact ⟨final, run, pc, active, sp, regs⟩
  · intro base s entry
    obtain ⟨final, run, _, _, _, _, _, frame, _⟩ := serial base s entry
    exact ⟨final, run, frame⟩
  · exact termination
  · intro base s entry slots count allowed
    obtain ⟨serial, final, run, schedule, same, pc, status, sp, active, saved, bytes⟩ :=
      scheduled_baseline base s entry.pc entry.code entry.running entry.codeOutside entry.canBranch
        entry.returnCanonical entry.stack entry.returnOutside slots count allowed
    exact ⟨serial, final, run, schedule, same, pc, sp, active, saved, ⟨status, bytes⟩⟩
  · intro base s t es et family transport input selector output stack _
    obtain ⟨sf, hs, _⟩ := serial base s es
    obtain ⟨tf, ht, _⟩ := serial base t et
    refine ⟨sf, tf, hs, ht, by rw [family, transport], ?_⟩
    rw [memoryTrace_public base s es.pc es.running es.canBranch,
      memoryTrace_public base t et.pc et.running et.canBranch]
    exact publicMemoryTrace_eq s t family transport input selector output stack
  · intro base s entry
    obtain ⟨final, run, output, _, _, _, _, _, context, _⟩ := serial base s entry
    exact ⟨final, run, output, context⟩
  · exact ⟨by decide +kernel, termination⟩
  · intro base s entry
    obtain ⟨final, run, _, _, _, _, _, _, context, _⟩ := serial base s entry
    exact ⟨final, run, context⟩

end Libp2p.Observed.X86_64
