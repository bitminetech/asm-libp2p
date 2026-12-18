import Models.ShellFlushX86_64Linux

namespace Libp2p.ShellFlush.X86_64.Linux
open X86
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5200000
set_option maxRecDepth 16000

def effect (s : Cpu) : Nat → Cpu
  | 0 => ({s.setReg .q .rsp (s.regs.rsp-8) with mem := s.mem.writeSize .q (s.regs.rsp-8) s.regs.rbx} : Cpu).setRip (s.rip+1)
  | 1 => ({s.setReg .q .rsp (s.regs.rsp-8) with mem := s.mem.writeSize .q (s.regs.rsp-8) s.regs.rbp} : Cpu).setRip (s.rip+1)
  | 2 => ({s.setReg .q .rsp (s.regs.rsp-8) with mem := s.mem.writeSize .q (s.regs.rsp-8) s.regs.r12} : Cpu).setRip (s.rip+2)
  | 3 => ({s.setReg .q .rsp (s.regs.rsp-8) with mem := s.mem.writeSize .q (s.regs.rsp-8) s.regs.r13} : Cpu).setRip (s.rip+2)
  | 4 => ({s.setReg .q .rsp (s.regs.rsp-8) with mem := s.mem.writeSize .q (s.regs.rsp-8) s.regs.r14} : Cpu).setRip (s.rip+2)
  | 5 => ({s.setReg .q .rsp (s.regs.rsp-8) with mem := s.mem.writeSize .q (s.regs.rsp-8) s.regs.r15} : Cpu).setRip (s.rip+2)
  | 6 => ((s.setFlags (Flags.sub .q s.regs.rsp 104 s.flags)).setReg .q .rsp (s.regs.rsp-104)).setRip (s.rip+4)
  | 7 => (s.setReg .q .rbx s.regs.rdi).setRip (s.rip+3)
  | 8 => (s.setReg .q .rbp s.regs.rsi).setRip (s.rip+3)
  | 9 => (s.setReg .q .r13 (s.mem.readSize .q (s.regs.rbx+24))).setRip (s.rip+4)
  | 10 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.r13 s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 11 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+236) else s.setRip (s.rip+6)
  | 12 => (s.setReg .q .rcx (s.mem.readSize .q (s.regs.rsi))).setRip (s.rip+3)
  | 13 => ((s.setFlags (Flags.sub .q s.regs.rcx (s.mem.readSize .q (s.regs.rsi+8)) s.flags)).setReg .q .rcx (s.regs.rcx-(s.mem.readSize .q (s.regs.rsi+8)))).setRip (s.rip+4)
  | 14 => ((s.setFlags (Flags.sub .q s.regs.rcx (s.mem.readSize .q (s.regs.rsi+16)) s.flags)).setReg .q .rcx (s.regs.rcx-(s.mem.readSize .q (s.regs.rsi+16)))).setRip (s.rip+4)
  | 15 => (s.setReg .d .rax 1).setRip (s.rip+5)
  | 16 => (s.setFlags (Flags.sub .q s.regs.rcx 64 s.flags)).setRip (s.rip+4)
  | 17 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+6+212) else s.setRip (s.rip+6)
  | 18 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .r12 0).setRip (s.rip+3)
  | 19 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .r14 0).setRip (s.rip+3)
  | 20 => (s.setReg .q .rdi (s.mem.readSize .q (s.regs.rbx))).setRip (s.rip+3)
  | 21 => (s.setReg .q .rsi (s.regs.rbx+s.regs.r12+32)).setRip (s.rip+5)
  | 22 => (s.setReg .q .rdx s.regs.r13).setRip (s.rip+3)
  | 23 => ((s.setFlags (Flags.sub .q s.regs.rdx s.regs.r12 s.flags)).setReg .q .rdx (s.regs.rdx-s.regs.r12)).setRip (s.rip+3)
  | 24 => (s.setReg .d .r10 16448).setRip (s.rip+6)
  | 25 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .r8 0).setRip (s.rip+3)
  | 26 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .r9 0).setRip (s.rip+3)
  | 27 => (s.setReg .d .rax 44).setRip (s.rip+5)
  | 28 => (s.setFlags (Flags.sub .q s.regs.rax 18446744073709551605 s.flags)).setRip (s.rip+4)
  | 29 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+15) else s.setRip (s.rip+2)
  | 30 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 31 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+10) else s.setRip (s.rip+2)
  | 32 => if Cc.eval .s s.flags then s.setRipChecked (s.rip+2+123) else s.setRip (s.rip+2)
  | 33 => ((s.setFlags (Flags.add .q s.regs.r12 s.regs.rax s.flags)).setReg .q .r12 (s.regs.r12+s.regs.rax)).setRip (s.rip+3)
  | 34 => (s.setFlags (Flags.sub .q s.regs.r12 s.regs.r13 s.flags)).setRip (s.rip+3)
  | 35 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+18446744073709551562) else s.setRip (s.rip+2)
  | 36 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.r12 s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 37 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+141) else s.setRip (s.rip+6)
  | 38 => (s.setReg .q .rdi (s.regs.rsp+48)).setRip (s.rip+5)
  | 39 => ({s with mem := s.mem.writeSize .q (s.regs.rdi) 1} : Cpu).setRip (s.rip+7)
  | 40 => ({s with mem := s.mem.writeSize .q (s.regs.rdi+8) 0} : Cpu).setRip (s.rip+8)
  | 41 => ({s with mem := s.mem.writeSize .q (s.regs.rdi+16) s.regs.r13} : Cpu).setRip (s.rip+4)
  | 42 => ({s with mem := s.mem.writeSize .q (s.regs.rdi+24) s.regs.r12} : Cpu).setRip (s.rip+4)
  | 43 => ({s with mem := s.mem.writeSize .q (s.regs.rdi+32) 0} : Cpu).setRip (s.rip+8)
  | 44 => ((s.setFlags (Flags.sub .q s.regs.r13 s.regs.r12 s.flags)).setReg .q .r13 (s.regs.r13-s.regs.r12)).setRip (s.rip+3)
  | 45 => ({s with mem := s.mem.writeSize .q (s.regs.rdi+40) s.regs.r13} : Cpu).setRip (s.rip+4)
  | 46 => (s.setReg .q .rsi s.regs.rdi).setRip (s.rip+3)
  | 47 => (s.setReg .q .rdx (s.regs.rbx+32)).setRip (s.rip+4)
  | 48 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+105)
  | 49 => ({s with mem := s.mem.writeSize .q (s.regs.rbx+24) s.regs.r13} : Cpu).setRip (s.rip+4)
  | 50 => (s.setReg .q .rdi s.regs.rbp).setRip (s.rip+3)
  | 51 => (s.setReg .d .rsi 5).setRip (s.rip+5)
  | 52 => (s.setReg .q .rdx (s.mem.readSize .q (s.regs.rbx+8))).setRip (s.rip+4)
  | 53 => (s.setReg .q .rcx s.regs.r12).setRip (s.rip+3)
  | 54 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.rsi} : Cpu).setRip (s.rip+5)
  | 55 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+56) s.regs.rdx} : Cpu).setRip (s.rip+5)
  | 56 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+64) s.regs.rcx} : Cpu).setRip (s.rip+5)
  | 57 => (s.setReg .q .rsi (s.regs.rsp+48)).setRip (s.rip+5)
  | 58 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+18446744073709551197)
  | 59 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.r14 s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 60 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+37) else s.setRip (s.rip+2)
  | 61 => if s.ms = none then s.setRipChecked (s.rip+2+11) else s
  | 62 => ((s.setFlags (Flags.neg .q s.regs.rax s.flags)).setReg .q .rax (-s.regs.rax)).setRip (s.rip+3)
  | 63 => (s.setReg .q .r14 s.regs.rax).setRip (s.rip+3)
  | 64 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.r12 s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 65 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+18446744073709551558) else s.setRip (s.rip+2)
  | 66 => (s.setReg .q .rdi s.regs.rbx).setRip (s.rip+3)
  | 67 => (s.setReg .q .rsi s.regs.rbp).setRip (s.rip+3)
  | 68 => (s.setReg .q .rdx s.regs.r14).setRip (s.rip+3)
  | 69 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.rdx} : Cpu).setRip (s.rip+5)
  | 70 => (s.setReg .q .rdx (s.regs.rsp+48)).setRip (s.rip+5)
  | 71 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+18446744073709551235)
  | 72 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip+2)
  | 73 => ((s.setFlags (Flags.add .q s.regs.rsp 104 s.flags)).setReg .q .rsp (s.regs.rsp+104)).setRip (s.rip+4)
  | 74 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r15 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 75 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r14 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 76 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r13 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 77 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r12 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 78 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .rbp (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+1)
  | 79 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .rbx (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+1)
  | 80 => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)
  | _ => s

theorem retire (i : Fin 81) (s : Cpu) (running : s.ms = none)
    (c48 : i.val = 48 → canonical (s.rip+5+105) = true)
    (c58 : i.val = 58 → canonical (s.rip+5+18446744073709551197) = true)
    (c71 : i.val = 71 → canonical (s.rip+5+18446744073709551235) = true)
    (returning : i.val = 80 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect s i.val := by
  obtain ⟨i,hi⟩ := i
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [BitVec.add_assoc] at c48 c58 c71 returning
    simp [instructions,sites,X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
      Regs.get, effect, Cpu.push,Cpu.popValue, Cpu.setRip, Cpu.writeMem, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, Value.trunc, Size.mask, BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq,
      Scale.toVal, BitVec.mul_comm, BitVec.add_assoc, c48, c58, c71, returning]
  all_goals try simp only [BitVec.and_assoc,show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]
  all_goals try rfl

end Libp2p.ShellFlush.X86_64.Linux
