import Models.ShellUdpSocketX86_64Windows

namespace Libp2p.ShellUdpSocket.X86_64.Windows
open X86
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5200000
set_option maxRecDepth 16000

def effect (s : Cpu) : Nat → Cpu
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 40 s.flags)).setReg .q .rsp (s.regs.rsp-40)).setRip (s.rip+4)
  | 1 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.rdi} : Cpu).setRip (s.rip+5)
  | 2 => (s.setReg .q .rcx (s.mem.readSize .q (s.regs.rdi))).setRip (s.rip+3)
  | 3 => (s.setReg .d .rdx 2).setRip (s.rip+5)
  | 4 => (s.setReg .d .r8 17).setRip (s.rip+6)
  | 5 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+238324)
  | 6 => (s.setReg .q .rdi (s.mem.readSize .q (s.regs.rsp+32))).setRip (s.rip+5)
  | 7 => ({s with mem := s.mem.writeSize .q (s.regs.rdi) s.regs.rax} : Cpu).setRip (s.rip+3)
  | 8 => (s.setFlags (Flags.sub .q s.regs.rax 18446744073709551615 s.flags)).setRip (s.rip+4)
  | 9 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+22) else s.setRip (s.rip+2)
  | 10 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+18446744073709551105)
  | 11 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 12 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+12) else s.setRip (s.rip+2)
  | 13 => (s.setReg .q .rdi (s.mem.readSize .q (s.regs.rsp+32))).setRip (s.rip+5)
  | 14 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+18446744073709551458)
  | 15 => s.setRipChecked (s.rip+2+32)
  | 16 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+238187)
  | 17 => (s.setReg .d .rax (s.regs.rax &&& 4294967295)).setRip (s.rip+2)
  | 18 => ((s.setFlags (Flags.neg .q s.regs.rax s.flags)).setReg .q .rax (-s.regs.rax)).setRip (s.rip+3)
  | 19 => (s.setReg .q .rdx (s.mem.readSize .q (s.regs.rsp+32))).setRip (s.rip+5)
  | 20 => (s.setReg .q .rcx (s.mem.readSize .q (s.regs.rdx))).setRip (s.rip+3)
  | 21 => ({s with mem := s.mem.writeSize .q (s.regs.rdx) s.regs.rax} : Cpu).setRip (s.rip+3)
  | 22 => (s.setFlags (Flags.sub .q s.regs.rcx 18446744073709551615 s.flags)).setRip (s.rip+4)
  | 23 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+5) else s.setRip (s.rip+2)
  | 24 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+238224)
  | 25 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip+2)
  | 26 => ((s.setFlags (Flags.add .q s.regs.rsp 40 s.flags)).setReg .q .rsp (s.regs.rsp+40)).setRip (s.rip+4)
  | 27 => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)
  | _ => s

theorem retire (i : Fin 28) (s : Cpu) (running : s.ms = none)
    (c5 : i.val = 5 → canonical (s.rip+5+238324) = true)
    (c10 : i.val = 10 → canonical (s.rip+5+18446744073709551105) = true)
    (c14 : i.val = 14 → canonical (s.rip+5+18446744073709551458) = true)
    (c16 : i.val = 16 → canonical (s.rip+5+238187) = true)
    (c24 : i.val = 24 → canonical (s.rip+5+238224) = true)
    (returning : i.val = 27 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect s i.val := by
  obtain ⟨i,hi⟩ := i
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [BitVec.add_assoc] at c5 c10 c14 c16 c24 returning
    simp [instructions,sites,X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
      Regs.get, effect, Cpu.push, Cpu.setRip, Cpu.writeMem, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, Value.trunc, Size.mask, BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq,
      Scale.toVal, BitVec.mul_comm, BitVec.add_assoc, c5, c10, c14, c16, c24, returning]
  all_goals try simp only [BitVec.and_assoc,show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]

end Libp2p.ShellUdpSocket.X86_64.Windows
