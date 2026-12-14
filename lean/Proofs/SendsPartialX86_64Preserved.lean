import Proofs.SendsPartialX86_64Calls
import Proofs.PartialFlagsX86_64Steps

namespace Libp2p.SendsPartial.X86_64

open X86
open VarintLength.X86_64 (ambient)
open PartialFlags.X86_64 (Preserved)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 8000000

private theorem preserved_trans {s t u : Cpu} (a : Preserved s t) (b : Preserved t u) :
    Preserved s u := by
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11⟩ := a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11⟩ := b
  exact ⟨b1.trans a1,b2.trans a2,b3.trans a3,b4.trans a4,b5.trans a5,b6.trans a6,
    b7.trans a7,b8.trans a8,b9.trans a9,b10.trans a10,b11.trans a11⟩

private theorem wrapper_kept (s : Cpu) (i : Fin 24) (live : s.ms = none) :
    Preserved s (step instructions[i.val]! s) := by
  obtain ⟨i,bound⟩ := i
  have which : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by omega
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [instructions, sites, stack, Preserved, step, Cpu.stopped, live, Op.lockIllegal,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.readMem, Cpu.writeOperand,
      Cpu.writeMem, Cpu.setReg, Cpu.setRip, Cpu.setRipChecked, Cpu.setFlags, Cpu.undefBit, Cpu.halt, Cpu.push,
      Ea.addr, Ea.offset, Value.writeView, Regs.get, Regs.set, Flags.shiftCount]
  all_goals (try split) <;> (try split) <;> (try simp [Cpu.setReg, Cpu.setRip, Cpu.push, Cpu.halt, Regs.set, live]) <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem flags_kept (s : Cpu) (i : Fin 20) (live : s.ms = none) :
    Preserved s (step PartialFlags.X86_64.instructions[i.val]! s) := by
  have bound : i.val < PartialFlags.X86_64.instructions.length := i.isLt
  rw [getElem!_pos PartialFlags.X86_64.instructions i.val bound, PartialFlags.X86_64.instruction_effect i s live]
  obtain ⟨i,bound⟩ := i
  have which : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [PartialFlags.X86_64.stepEffect, Preserved, SeenDelivered.X86_64.load, SeenDelivered.X86_64.cmp,
      SeenDelivered.X86_64.branch, SeenDelivered.X86_64.zero, ShellSize.X86_64.multiplied,
      PartialFlags.X86_64.add, PartialFlags.X86_64.test, PartialFlags.X86_64.shr, PartialFlags.X86_64.mask,
      Cpu.setReg, Cpu.setRip, Cpu.setRipChecked, Cpu.setFlags, Cpu.undefBit, Cpu.halt, Cpu.push, Regs.set]
  all_goals (try split) <;> (try split) <;> (try simp [Cpu.setReg, Cpu.setRip, Cpu.push, Cpu.halt, Regs.set, live]) <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem topic_kept {base : Addr} {s t : Cpu} {event : Event}
    (r : TopicAt.X86_64.ObservedStep base s t event) : Preserved s t := by
  cases r with
  | exec i live _ =>
    obtain ⟨i,bound⟩ := i
    change i < 5 at bound
    have which : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases which with rfl | rfl | rfl | rfl | rfl
    all_goals
      simp [TopicAt.X86_64.instructions, TopicAt.X86_64.sites, Preserved, step, Cpu.stopped, live, Op.lockIllegal,
        wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.readMem, Cpu.writeOperand,
        Cpu.writeMem, Cpu.setReg, Cpu.setRip, Cpu.setRipChecked, Cpu.setFlags, Cpu.undefBit, Cpu.halt, Cpu.push,
        Ea.addr, Ea.offset, Value.writeView, Regs.get, Regs.set]
    all_goals (try split) <;> (try split) <;> (try simp [Cpu.setReg, Cpu.setRip, Cpu.push, Cpu.halt, Regs.set, live]) <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Retires.kept {rights : Rights} {base : Addr} {s t : Cpu} {events : List Event}
    (r : Retires rights base events s t) : Preserved s t := by
  induction r with
  | done => simp [Preserved]
  | next head _ later =>
    apply preserved_trans _ later
    cases head with
    | wrapper i live _ _ _ _ => exact wrapper_kept _ i live
    | flags i live _ _ _ _ => exact flags_kept _ i live
    | topic _ _ _ run => exact topic_kept run

theorem Preserved.ambient {s t : Cpu} (h : Preserved s t) : ambient t = ambient s := by
  obtain ⟨_,_,_,_,_,_,fs,gs,xmm,mxcsr,mmx⟩ := h
  exact congrArg (fun a => (a, t.gsBase, t.xmm, t.mxcsr, t.mmx)) fs |>.trans (by
    change (s.fsBase,t.gsBase,t.xmm,t.mxcsr,t.mmx) = (s.fsBase,s.gsBase,s.xmm,s.mxcsr,s.mmx)
    rw [gs,xmm,mxcsr,mmx])

theorem Preserved.register {s t : Cpu} (h : Preserved s t) (r : GPR)
    (keep : r ∈ ([.rbx,.rbp,.r12,.r13,.r14,.r15] : List GPR)) : t.regs.get r = s.regs.get r := by
  obtain ⟨b,p,two,three,four,five,_⟩ := h
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at keep
  rcases keep with rfl | rfl | rfl | rfl | rfl | rfl
  · exact b
  · exact p
  · exact two
  · exact three
  · exact four
  · exact five

end Libp2p.SendsPartial.X86_64
