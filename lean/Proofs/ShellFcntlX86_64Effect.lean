import Models.ShellFcntlX86_64

namespace Libp2p.ShellFcntl.X86_64
open X86
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

def effect (s : Cpu) : Nat → Cpu
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 8 s.flags)).setReg .q .rsp (s.regs.rsp-8)).setRip (s.rip+4)
  | 1 => ({s with mem := s.mem.writeSize .q s.regs.rsp s.regs.rcx} : Cpu).setRip (s.rip+4)
  | 2 => (s.setReg .q .rdi (s.mem.readSize .q s.regs.rdi)).setRip (s.rip+3)
  | 3 => (s.setReg .q .rsi (s.mem.readSize .q s.regs.rsi)).setRip (s.rip+3)
  | 4 => (s.setReg .q .rdx (s.mem.readSize .q s.regs.rdx)).setRip (s.rip+3)
  | 5 | 10 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip+2)
  | 6 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+16)
  | 7 => (s.setReg .d .rax (s.regs.rax &&& 4294967295)).setRip (s.rip+2)
  | 8 => (s.setReg .q .rcx (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+4)
  | 9 => ({s with mem := s.mem.writeSize .q s.regs.rcx s.regs.rax} : Cpu).setRip (s.rip+3)
  | 11 => ((s.setFlags (Flags.add .q s.regs.rsp 8 s.flags)).setReg .q .rsp (s.regs.rsp+8)).setRip (s.rip+4)
  | 12 => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)
  | _ => s

theorem retire (i : Fin 13) (s : Cpu) (running : s.ms = none)
    (target : i.val = 6 → canonical (s.rip+5+16) = true)
    (returning : i.val = 12 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect s i.val := by
  obtain ⟨i,hi⟩ := i
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [BitVec.add_assoc] at target returning
    simp [instructions,sites,X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
      Regs.get, effect, Cpu.push, Cpu.setRip, Cpu.writeMem, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, Value.trunc, Size.mask, BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq,
      Scale.toVal, BitVec.mul_comm, BitVec.add_assoc, target, returning]
  all_goals try simp only [BitVec.and_assoc,show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]

end Libp2p.ShellFcntl.X86_64
