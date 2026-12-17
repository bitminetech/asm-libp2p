import Models.ShellNoConnresetX86_64

namespace Libp2p.ShellNoConnreset.X86_64
open X86
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

def effect (s : Cpu) : Nat → Cpu
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 88 s.flags)).setReg .q .rsp (s.regs.rsp-88)).setRip (s.rip+4)
  | 1 => (s.setReg .q .rcx (s.mem.readSize .q s.regs.rdi)).setRip (s.rip+3)
  | 2 => (s.setReg .d .rdx 0x9800000c).setRip (s.rip+5)
  | 3 => (s.setReg .q .r8 (s.regs.rsp+72)).setRip (s.rip+5)
  | 4 => (s.setReg .d .r9 4).setRip (s.rip+6)
  | 5 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip+2)
  | 6 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.rax} : Cpu).setRip (s.rip+5)
  | 7 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+40) s.regs.rax} : Cpu).setRip (s.rip+5)
  | 8 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+56) s.regs.rax} : Cpu).setRip (s.rip+5)
  | 9 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+64) s.regs.rax} : Cpu).setRip (s.rip+5)
  | 10 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+72) s.regs.rax} : Cpu).setRip (s.rip+5)
  | 11 => (s.setReg .q .rax (s.regs.rsp+76)).setRip (s.rip+5)
  | 12 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.rax} : Cpu).setRip (s.rip+5)
  | 13 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+0x3a2df)
  | 14 => (s.undefBit.2.setFlags (Flags.logic .d (s.regs.rax &&& 4294967295) s.undefBit.1 s.flags)).setRip (s.rip+2)
  | 15 => (s.setReg .d .rax 8).setRip (s.rip+5)
  | 16 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+2) else s.setRip (s.rip+2)
  | 17 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip+2)
  | 18 => ((s.setFlags (Flags.add .q s.regs.rsp 88 s.flags)).setReg .q .rsp (s.regs.rsp+88)).setRip (s.rip+4)
  | 19 => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)
  | _ => s

theorem retire (i : Fin 20) (s : Cpu) (running : s.ms = none)
    (target : i.val = 13 → canonical (s.rip+5+0x3a2df) = true)
    (returning : i.val = 19 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect s i.val := by
  obtain ⟨i,hi⟩ := i
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Libp2p.ShellNoConnreset.X86_64
