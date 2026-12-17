import Models.ShellInitX86_64Windows

namespace Libp2p.ShellInit.X86_64.Windows
open X86
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5200000
set_option maxRecDepth 16000

def effect (s : Cpu) : Nat → Cpu
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 56 s.flags)).setReg .q .rsp (s.regs.rsp-56)).setRip (s.rip+4)
  | 1 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.rsi} : Cpu).setRip (s.rip+5)
  | 2 => (s.setReg .q .rsi s.regs.rsp).setRip (s.rip+3)
  | 3 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+18446744073709551391)
  | 4 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 5 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+6+140) else s.setRip (s.rip+6)
  | 6 => (s.setReg .d .rax 1).setRip (s.rip+5)
  | 7 => (s.setReg .q .rdi (s.mem.readSize .q (s.regs.rsp+48))).setRip (s.rip+5)
  | 8 => (s.setReg .q .rcx (s.mem.readSize .q (s.regs.rdi))).setRip (s.rip+3)
  | 9 => (s.setFlags (Flags.sub .q s.regs.rcx (s.mem.readSize .q (s.regs.rsp)) s.flags)).setRip (s.rip+4)
  | 10 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+2+121) else s.setRip (s.rip+2)
  | 11 => (s.setReg .q .rdx 18446744073709551615).setRip (s.rip+7)
  | 12 => (s.setReg .q .rsi (s.regs.rdi+40)).setRip (s.rip+4)
  | 13 => (s.setReg .d .rcx 28).setRip (s.rip+5)
  | 14 => ({s with mem := s.mem.writeSize .q (s.regs.rsi) s.regs.rdx} : Cpu).setRip (s.rip+3)
  | 15 => ((s.setFlags (Flags.add .q s.regs.rsi 8 s.flags)).setReg .q .rsi (s.regs.rsi+8)).setRip (s.rip+4)
  | 16 => ((s.setFlags (Flags.sub .q s.regs.rcx 1 s.flags)).setReg .q .rcx (s.regs.rcx-1)).setRip (s.rip+4)
  | 17 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+18446744073709551603) else s.setRip (s.rip+2)
  | 18 => (s.setReg .q .rcx (s.mem.readSize .q (s.regs.rsp+8))).setRip (s.rip+5)
  | 19 => (s.setReg .q .r8 (s.mem.readSize .q (s.regs.rsp+16))).setRip (s.rip+5)
  | 20 => (s.setReg .q .r9 (s.mem.readSize .q (s.regs.rsp+24))).setRip (s.rip+5)
  | 21 => (s.setReg .q .r10 (s.mem.readSize .q (s.regs.rsp+32))).setRip (s.rip+5)
  | 22 => (s.setReg .q .rsi (s.mem.readSize .q (s.regs.rsp+40))).setRip (s.rip+5)
  | 23 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip+2)
  | 24 => ({s with mem := s.mem.writeSize .q (s.regs.rdi+8) s.regs.rcx} : Cpu).setRip (s.rip+4)
  | 25 => ({s with mem := s.mem.writeSize .q (s.regs.rdi+16) s.regs.r8} : Cpu).setRip (s.rip+4)
  | 26 => ({s with mem := s.mem.writeSize .q (s.regs.rdi+24) s.regs.r9} : Cpu).setRip (s.rip+4)
  | 27 => ({s with mem := s.mem.writeSize .q (s.regs.rdi+32) s.regs.rax} : Cpu).setRip (s.rip+4)
  | 28 => ({s with mem := s.mem.writeSize .q (s.regs.rdi+80) s.regs.r10} : Cpu).setRip (s.rip+4)
  | 29 => ({s with mem := s.mem.writeSize .q (s.regs.rdi+88) s.regs.rsi} : Cpu).setRip (s.rip+4)
  | 30 => ({s with mem := s.mem.writeSize .q (s.regs.rdi+96) s.regs.rax} : Cpu).setRip (s.rip+4)
  | 31 => ((s.setFlags (Flags.add .q s.regs.rsi s.regs.rdi s.flags)).setReg .q .rsi (s.regs.rsi+s.regs.rdi)).setRip (s.rip+3)
  | 32 => ({s with mem := s.mem.writeSize .q (s.regs.rsi) s.regs.rdx} : Cpu).setRip (s.rip+3)
  | 33 => ({s with mem := s.mem.writeSize .q (s.regs.rsi+16) s.regs.rax} : Cpu).setRip (s.rip+4)
  | 34 => ({s with mem := s.mem.writeSize .q (s.regs.rsi+24) s.regs.rax} : Cpu).setRip (s.rip+4)
  | 35 => ((s.setFlags (Flags.add .q s.regs.rsi s.regs.r9 s.flags)).setReg .q .rsi (s.regs.rsi+s.regs.r9)).setRip (s.rip+3)
  | 36 => ((s.setFlags (Flags.sub .q s.regs.rcx 1 s.flags)).setReg .q .rcx (s.regs.rcx-1)).setRip (s.rip+4)
  | 37 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+18446744073709551596) else s.setRip (s.rip+2)
  | 38 => ({s with mem := s.mem.writeSize .q (s.regs.rdi+72) s.regs.rax} : Cpu).setRip (s.rip+4)
  | 39 => (s.setReg .q .rdi (s.mem.readSize .q (s.regs.rsp+48))).setRip (s.rip+5)
  | 40 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+18446744073709550314)
  | 41 => ((s.setFlags (Flags.add .q s.regs.rsp 56 s.flags)).setReg .q .rsp (s.regs.rsp+56)).setRip (s.rip+4)
  | 42 => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)
  | _ => s

theorem retire (i : Fin 43) (s : Cpu) (running : s.ms = none)
    (c3 : i.val = 3 → canonical (s.rip+5+18446744073709551391) = true)
    (c40 : i.val = 40 → canonical (s.rip+5+18446744073709550314) = true)
    (returning : i.val = 42 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect s i.val := by
  obtain ⟨i,hi⟩ := i
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [BitVec.add_assoc] at c3 c40 returning
    simp [instructions,sites,X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
      Regs.get, effect, Cpu.push, Cpu.setRip, Cpu.writeMem, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, Value.trunc, Size.mask, BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq,
      Scale.toVal, BitVec.mul_comm, BitVec.add_assoc, c3, c40, returning]
  all_goals try simp only [BitVec.and_assoc,show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]
  all_goals try rfl

end Libp2p.ShellInit.X86_64.Windows
