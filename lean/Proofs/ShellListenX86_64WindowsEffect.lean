import Models.ShellListenX86_64Windows

namespace Libp2p.ShellListen.X86_64.Windows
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
  | 6 => ((s.setFlags (Flags.sub .q s.regs.rsp 248 s.flags)).setReg .q .rsp (s.regs.rsp-248)).setRip (s.rip+7)
  | 7 => (s.setReg .q .rbx s.regs.rdi).setRip (s.rip+3)
  | 8 => (s.setReg .q .rbp s.regs.rsi).setRip (s.rip+3)
  | 9 => (s.setReg .q .r12 s.regs.rdx).setRip (s.rip+3)
  | 10 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip+2)
  | 11 => ({s with mem := s.mem.writeSize .q (s.regs.r12) s.regs.rax} : Cpu).setRip (s.rip+4)
  | 12 => ({s with mem := s.mem.writeSize .q (s.regs.r12+8) s.regs.rax} : Cpu).setRip (s.rip+5)
  | 13 => ({s with mem := s.mem.writeSize .q (s.regs.r12+16) s.regs.rax} : Cpu).setRip (s.rip+5)
  | 14 => ({s with mem := s.mem.writeSize .q (s.regs.r12+24) s.regs.rax} : Cpu).setRip (s.rip+5)
  | 15 => ({s with mem := s.mem.writeSize .q (s.regs.r12+32) s.regs.rax} : Cpu).setRip (s.rip+5)
  | 16 => (s.setReg .d .r15 10022).setRip (s.rip+6)
  | 17 => (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.rbx+32)) 4 s.flags)).setRip (s.rip+5)
  | 18 => if Cc.eval .ae s.flags then s.setRipChecked (s.rip+6+316) else s.setRip (s.rip+6)
  | 19 => (s.setReg .d .rdi 2).setRip (s.rip+5)
  | 20 => (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.rbp)) 6 s.flags)).setRip (s.rip+5)
  | 21 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+5) else s.setRip (s.rip+2)
  | 22 => (s.setReg .d .rdi 23).setRip (s.rip+5)
  | 23 => (s.setReg .q .r13 s.regs.rdi).setRip (s.rip+3)
  | 24 => ({s with mem := s.mem.writeSize .q (s.regs.rsp) s.regs.rdi} : Cpu).setRip (s.rip+4)
  | 25 => (s.setReg .q .rdi s.regs.rsp).setRip (s.rip+3)
  | 26 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+18446744073709549307)
  | 27 => (s.setReg .q .rax (s.mem.readSize .q (s.regs.rsp))).setRip (s.rip+4)
  | 28 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 29 => if Cc.eval .s s.flags then s.setRipChecked (s.rip+6+247) else s.setRip (s.rip+6)
  | 30 => (s.setReg .q .r14 s.regs.rax).setRip (s.rip+3)
  | 31 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+200) 1} : Cpu).setRip (s.rip+12)
  | 32 => (s.setReg .q .rcx s.regs.r14).setRip (s.rip+3)
  | 33 => (s.setReg .d .rdx 65535).setRip (s.rip+5)
  | 34 => (s.setReg .d .r8 4294967291).setRip (s.rip+6)
  | 35 => (s.setReg .q .r9 (s.regs.rsp+200)).setRip (s.rip+8)
  | 36 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+32) 4} : Cpu).setRip (s.rip+9)
  | 37 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+236571)
  | 38 => (s.setFlags (Flags.sub .q s.regs.r13 23 s.flags)).setRip (s.rip+4)
  | 39 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+48) else s.setRip (s.rip+2)
  | 40 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+200) 1} : Cpu).setRip (s.rip+12)
  | 41 => (s.setReg .q .rcx s.regs.r14).setRip (s.rip+3)
  | 42 => (s.setReg .d .rdx 41).setRip (s.rip+5)
  | 43 => (s.setReg .d .r8 27).setRip (s.rip+6)
  | 44 => (s.setReg .q .r9 (s.regs.rsp+200)).setRip (s.rip+8)
  | 45 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+32) 4} : Cpu).setRip (s.rip+9)
  | 46 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+236517)
  | 47 => (s.setReg .q .rdi s.regs.rbp).setRip (s.rip+3)
  | 48 => (s.setReg .q .rsi (s.regs.rsp+48)).setRip (s.rip+5)
  | 49 => (s.setReg .q .rdx (s.regs.rsp+176)).setRip (s.rip+8)
  | 50 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+18446744073709549696)
  | 51 => (s.setReg .q .rcx s.regs.r14).setRip (s.rip+3)
  | 52 => (s.setReg .q .rdx (s.regs.rsp+48)).setRip (s.rip+5)
  | 53 => (s.setReg .q .r8 (s.mem.readSize .q (s.regs.rsp+176))).setRip (s.rip+8)
  | 54 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+236331)
  | 55 => (s.undefBit.2.setFlags (Flags.logic .d (s.regs.rax &&& 4294967295) s.undefBit.1 s.flags)).setRip (s.rip+2)
  | 56 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+104) else s.setRip (s.rip+2)
  | 57 => (s.setReg .q .rcx s.regs.r14).setRip (s.rip+3)
  | 58 => (s.setReg .d .rdx 1024).setRip (s.rip+5)
  | 59 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+236378)
  | 60 => (s.undefBit.2.setFlags (Flags.logic .d (s.regs.rax &&& 4294967295) s.undefBit.1 s.flags)).setRip (s.rip+2)
  | 61 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+87) else s.setRip (s.rip+2)
  | 62 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+176) 128} : Cpu).setRip (s.rip+12)
  | 63 => (s.setReg .q .rcx s.regs.r14).setRip (s.rip+3)
  | 64 => (s.setReg .q .rdx (s.regs.rsp+48)).setRip (s.rip+5)
  | 65 => (s.setReg .q .r8 (s.regs.rsp+176)).setRip (s.rip+8)
  | 66 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+236309)
  | 67 => (s.undefBit.2.setFlags (Flags.logic .d (s.regs.rax &&& 4294967295) s.undefBit.1 s.flags)).setRip (s.rip+2)
  | 68 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+50) else s.setRip (s.rip+2)
  | 69 => (s.setReg .q .rdi (s.regs.rsp+48)).setRip (s.rip+5)
  | 70 => (s.setReg .q .rsi (s.regs.rsp+176)).setRip (s.rip+8)
  | 71 => (s.setReg .q .rdx (s.regs.r12+8)).setRip (s.rip+5)
  | 72 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+18446744073709549706)
  | 73 => (s.setReg .q .rax (s.mem.readSize .q (s.regs.rbx+32))).setRip (s.rip+4)
  | 74 => ({s with mem := s.mem.writeSize .q (s.regs.rbx+s.regs.rax*8+40) s.regs.r14} : Cpu).setRip (s.rip+5)
  | 75 => ((s.setFlags (Flags.add .q s.regs.rax 1 s.flags)).setReg .q .rax (s.regs.rax+1)).setRip (s.rip+4)
  | 76 => ({s with mem := s.mem.writeSize .q (s.regs.rbx+32) s.regs.rax} : Cpu).setRip (s.rip+4)
  | 77 => if s.ms = none then s.setRipChecked (s.rip+2+28) else s
  | 78 => ((s.setFlags (Flags.neg .q s.regs.rax s.flags)).setReg .q .rax (-s.regs.rax)).setRip (s.rip+3)
  | 79 => (s.setReg .q .r15 s.regs.rax).setRip (s.rip+3)
  | 80 => if s.ms = none then s.setRipChecked (s.rip+2+16) else s
  | 81 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+236090)
  | 82 => (s.setReg .d .r15 (s.regs.rax &&& 4294967295)).setRip (s.rip+3)
  | 83 => (s.setReg .q .rcx s.regs.r14).setRip (s.rip+3)
  | 84 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+236143)
  | 85 => ({s with mem := s.mem.writeSize .q (s.regs.r12) s.regs.r15} : Cpu).setRip (s.rip+4)
  | 86 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip+2)
  | 87 => ((s.setFlags (Flags.add .q s.regs.rsp 248 s.flags)).setReg .q .rsp (s.regs.rsp+248)).setRip (s.rip+7)
  | 88 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r15 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 89 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r14 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 90 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r13 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 91 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r12 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 92 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .rbp (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+1)
  | 93 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .rbx (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+1)
  | 94 => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)
  | _ => s

theorem retire (i : Fin 95) (s : Cpu) (running : s.ms = none)
    (c26 : i.val = 26 → canonical (s.rip+5+18446744073709549307) = true)
    (c37 : i.val = 37 → canonical (s.rip+5+236571) = true)
    (c46 : i.val = 46 → canonical (s.rip+5+236517) = true)
    (c50 : i.val = 50 → canonical (s.rip+5+18446744073709549696) = true)
    (c54 : i.val = 54 → canonical (s.rip+5+236331) = true)
    (c59 : i.val = 59 → canonical (s.rip+5+236378) = true)
    (c66 : i.val = 66 → canonical (s.rip+5+236309) = true)
    (c72 : i.val = 72 → canonical (s.rip+5+18446744073709549706) = true)
    (c81 : i.val = 81 → canonical (s.rip+5+236090) = true)
    (c84 : i.val = 84 → canonical (s.rip+5+236143) = true)
    (returning : i.val = 94 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect s i.val := by
  obtain ⟨i,hi⟩ := i
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 ∨ i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93 ∨ i = 94 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [BitVec.add_assoc] at c26 c37 c46 c50 c54 c59 c66 c72 c81 c84 returning
    simp [instructions,sites,X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
      Regs.get, effect, Cpu.push,Cpu.popValue, Cpu.setRip, Cpu.writeMem, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, Value.trunc, Size.mask, BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq,
      Scale.toVal, BitVec.mul_comm, BitVec.add_assoc, c26, c37, c46, c50, c54, c59, c66, c72, c81, c84, returning]
  all_goals try simp only [BitVec.and_assoc,show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]
  all_goals try rfl

end Libp2p.ShellListen.X86_64.Windows
