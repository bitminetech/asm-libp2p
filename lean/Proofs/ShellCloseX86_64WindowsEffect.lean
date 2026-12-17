import Models.ShellCloseX86_64Windows

namespace Libp2p.ShellClose.X86_64.Windows
open X86
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5200000
set_option maxRecDepth 16000

def effect (s : Cpu) : Nat → Cpu
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 72 s.flags)).setReg .q .rsp (s.regs.rsp-72)).setRip (s.rip+4)
  | 1 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.rdi} : Cpu).setRip (s.rip+5)
  | 2 => ({s with mem := s.mem.writeSize .q (s.regs.rdi+32) 0} : Cpu).setRip (s.rip+8)
  | 3 => ({s with mem := s.mem.writeSize .q (s.regs.rdi+96) 0} : Cpu).setRip (s.rip+8)
  | 4 => (s.setReg .q .rsi (s.regs.rdi+40)).setRip (s.rip+4)
  | 5 => (s.setReg .d .rcx 24).setRip (s.rip+5)
  | 6 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rdx 0).setRip (s.rip+2)
  | 7 => (s.setReg .q .rdi (s.mem.readSize .q (s.regs.rsi))).setRip (s.rip+3)
  | 8 => ({s with mem := s.mem.writeSize .q (s.regs.rsi) 18446744073709551615} : Cpu).setRip (s.rip+7)
  | 9 => (s.setFlags (Flags.sub .q s.regs.rdx 0 s.flags)).setRip (s.rip+4)
  | 10 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+16) else s.setRip (s.rip+2)
  | 11 => ((s.setFlags (Flags.add .q s.regs.rsi 8 s.flags)).setReg .q .rsi (s.regs.rsi+8)).setRip (s.rip+4)
  | 12 => (s.setFlags (Flags.sub .q s.regs.rcx 21 s.flags)).setRip (s.rip+4)
  | 13 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+17) else s.setRip (s.rip+2)
  | 14 => ((s.setFlags (Flags.add .q s.regs.rsi 32 s.flags)).setReg .q .rsi (s.regs.rsi+32)).setRip (s.rip+4)
  | 15 => if s.ms = none then s.setRipChecked (s.rip+2+11) else s
  | 16 => ({s with mem := s.mem.writeSize .q (s.regs.rsi+16) 0} : Cpu).setRip (s.rip+8)
  | 17 => ((s.setFlags (Flags.add .q s.regs.rsi s.regs.rdx s.flags)).setReg .q .rsi (s.regs.rsi+s.regs.rdx)).setRip (s.rip+3)
  | 18 => (s.setFlags (Flags.sub .q s.regs.rdi 18446744073709551615 s.flags)).setRip (s.rip+4)
  | 19 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+38) else s.setRip (s.rip+2)
  | 20 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+40) s.regs.rsi} : Cpu).setRip (s.rip+5)
  | 21 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.rcx} : Cpu).setRip (s.rip+5)
  | 22 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+56) s.regs.rdx} : Cpu).setRip (s.rip+5)
  | 23 => (s.setReg .q .rcx s.regs.rdi).setRip (s.rip+3)
  | 24 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+232228)
  | 25 => (s.setReg .q .rsi (s.mem.readSize .q (s.regs.rsp+40))).setRip (s.rip+5)
  | 26 => (s.setReg .q .rcx (s.mem.readSize .q (s.regs.rsp+48))).setRip (s.rip+5)
  | 27 => (s.setReg .q .rdx (s.mem.readSize .q (s.regs.rsp+56))).setRip (s.rip+5)
  | 28 => ((s.setFlags (Flags.sub .q s.regs.rcx 1 s.flags)).setReg .q .rcx (s.regs.rcx-1)).setRip (s.rip+4)
  | 29 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+18446744073709551523) else s.setRip (s.rip+2)
  | 30 => (s.setReg .q .rdi (s.mem.readSize .q (s.regs.rsp+32))).setRip (s.rip+5)
  | 31 => (s.setFlags (Flags.sub .q s.regs.rdx 0 s.flags)).setRip (s.rip+4)
  | 32 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+17) else s.setRip (s.rip+2)
  | 33 => (s.setReg .q .rsi (s.mem.readSize .q (s.regs.rdi+88))).setRip (s.rip+4)
  | 34 => ((s.setFlags (Flags.add .q s.regs.rsi s.regs.rdi s.flags)).setReg .q .rsi (s.regs.rsi+s.regs.rdi)).setRip (s.rip+3)
  | 35 => (s.setReg .q .rcx (s.mem.readSize .q (s.regs.rdi+8))).setRip (s.rip+4)
  | 36 => (s.setReg .q .rdx (s.mem.readSize .q (s.regs.rdi+24))).setRip (s.rip+4)
  | 37 => if s.ms = none then s.setRipChecked (s.rip+2+18446744073709551495) else s
  | 38 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+18446744073709544942)
  | 39 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip+2)
  | 40 => ((s.setFlags (Flags.add .q s.regs.rsp 72 s.flags)).setReg .q .rsp (s.regs.rsp+72)).setRip (s.rip+4)
  | 41 => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)
  | _ => s

theorem retire (i : Fin 42) (s : Cpu) (running : s.ms = none)
    (c24 : i.val = 24 → canonical (s.rip+5+232228) = true)
    (c38 : i.val = 38 → canonical (s.rip+5+18446744073709544942) = true)
    (returning : i.val = 41 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect s i.val := by
  obtain ⟨i,hi⟩ := i
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [BitVec.add_assoc] at c24 c38 returning
    simp [instructions,sites,X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
      Regs.get, effect, Cpu.push, Cpu.setRip, Cpu.writeMem, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, Value.trunc, Size.mask, BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq,
      Scale.toVal, BitVec.mul_comm, BitVec.add_assoc, c24, c38, returning]
  all_goals try simp only [BitVec.and_assoc,show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]
  all_goals try rfl

end Libp2p.ShellClose.X86_64.Windows
