import Models.ShellListenX86_64Linux

namespace Libp2p.ShellListen.X86_64.Linux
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
  | 16 => (s.setReg .d .r15 22).setRip (s.rip+6)
  | 17 => (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.rbx+32)) 4 s.flags)).setRip (s.rip+5)
  | 18 => if Cc.eval .ae s.flags then s.setRipChecked (s.rip+6+319) else s.setRip (s.rip+6)
  | 19 => (s.setReg .d .rdi 2).setRip (s.rip+5)
  | 20 => (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.rbp)) 6 s.flags)).setRip (s.rip+5)
  | 21 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+5) else s.setRip (s.rip+2)
  | 22 => (s.setReg .d .rdi 10).setRip (s.rip+5)
  | 23 => (s.setReg .q .r13 s.regs.rdi).setRip (s.rip+3)
  | 24 => (s.setReg .d .rsi 526337).setRip (s.rip+5)
  | 25 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rdx 0).setRip (s.rip+2)
  | 26 => (s.setReg .d .rax 41).setRip (s.rip+5)
  | 27 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 28 => if Cc.eval .s s.flags then s.setRipChecked (s.rip+6+252) else s.setRip (s.rip+6)
  | 29 => (s.setReg .q .r14 s.regs.rax).setRip (s.rip+3)
  | 30 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+200) 1} : Cpu).setRip (s.rip+12)
  | 31 => (s.setReg .q .rdi s.regs.r14).setRip (s.rip+3)
  | 32 => (s.setReg .d .rsi 1).setRip (s.rip+5)
  | 33 => (s.setReg .d .rdx 2).setRip (s.rip+5)
  | 34 => (s.setReg .q .r10 (s.regs.rsp+200)).setRip (s.rip+8)
  | 35 => (s.setReg .d .r8 4).setRip (s.rip+6)
  | 36 => (s.setReg .d .rax 54).setRip (s.rip+5)
  | 37 => (s.setFlags (Flags.sub .q s.regs.r13 10 s.flags)).setRip (s.rip+4)
  | 38 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+46) else s.setRip (s.rip+2)
  | 39 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+200) 1} : Cpu).setRip (s.rip+12)
  | 40 => (s.setReg .q .rdi s.regs.r14).setRip (s.rip+3)
  | 41 => (s.setReg .d .rsi 41).setRip (s.rip+5)
  | 42 => (s.setReg .d .rdx 26).setRip (s.rip+5)
  | 43 => (s.setReg .q .r10 (s.regs.rsp+200)).setRip (s.rip+8)
  | 44 => (s.setReg .d .r8 4).setRip (s.rip+6)
  | 45 => (s.setReg .d .rax 54).setRip (s.rip+5)
  | 46 => (s.setReg .q .rdi s.regs.rbp).setRip (s.rip+3)
  | 47 => (s.setReg .q .rsi (s.regs.rsp+48)).setRip (s.rip+5)
  | 48 => (s.setReg .q .rdx (s.regs.rsp+176)).setRip (s.rip+8)
  | 49 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+18446744073709549814)
  | 50 => (s.setReg .q .rdi s.regs.r14).setRip (s.rip+3)
  | 51 => (s.setReg .q .rsi (s.regs.rsp+48)).setRip (s.rip+5)
  | 52 => (s.setReg .q .rdx (s.mem.readSize .q (s.regs.rsp+176))).setRip (s.rip+8)
  | 53 => (s.setReg .d .rax 49).setRip (s.rip+5)
  | 54 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 55 => if Cc.eval .s s.flags then s.setRipChecked (s.rip+2+110) else s.setRip (s.rip+2)
  | 56 => (s.setReg .q .rdi s.regs.r14).setRip (s.rip+3)
  | 57 => (s.setReg .d .rsi 1024).setRip (s.rip+5)
  | 58 => (s.setReg .d .rax 50).setRip (s.rip+5)
  | 59 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 60 => if Cc.eval .s s.flags then s.setRipChecked (s.rip+2+90) else s.setRip (s.rip+2)
  | 61 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+176) 128} : Cpu).setRip (s.rip+12)
  | 62 => (s.setReg .q .rdi s.regs.r14).setRip (s.rip+3)
  | 63 => (s.setReg .q .rsi (s.regs.rsp+48)).setRip (s.rip+5)
  | 64 => (s.setReg .q .rdx (s.regs.rsp+176)).setRip (s.rip+8)
  | 65 => (s.setReg .d .rax 51).setRip (s.rip+5)
  | 66 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 67 => if Cc.eval .s s.flags then s.setRipChecked (s.rip+2+50) else s.setRip (s.rip+2)
  | 68 => (s.setReg .q .rdi (s.regs.rsp+48)).setRip (s.rip+5)
  | 69 => (s.setReg .q .rsi (s.regs.rsp+176)).setRip (s.rip+8)
  | 70 => (s.setReg .q .rdx (s.regs.r12+8)).setRip (s.rip+5)
  | 71 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+18446744073709549815)
  | 72 => (s.setReg .q .rax (s.mem.readSize .q (s.regs.rbx+32))).setRip (s.rip+4)
  | 73 => ({s with mem := s.mem.writeSize .q (s.regs.rbx+s.regs.rax*8+40) s.regs.r14} : Cpu).setRip (s.rip+5)
  | 74 => ((s.setFlags (Flags.add .q s.regs.rax 1 s.flags)).setReg .q .rax (s.regs.rax+1)).setRip (s.rip+4)
  | 75 => ({s with mem := s.mem.writeSize .q (s.regs.rbx+32) s.regs.rax} : Cpu).setRip (s.rip+4)
  | 76 => if s.ms = none then s.setRipChecked (s.rip+2+28) else s
  | 77 => ((s.setFlags (Flags.neg .q s.regs.rax s.flags)).setReg .q .rax (-s.regs.rax)).setRip (s.rip+3)
  | 78 => (s.setReg .q .r15 s.regs.rax).setRip (s.rip+3)
  | 79 => if s.ms = none then s.setRipChecked (s.rip+2+16) else s
  | 80 => ((s.setFlags (Flags.neg .q s.regs.rax s.flags)).setReg .q .rax (-s.regs.rax)).setRip (s.rip+3)
  | 81 => (s.setReg .q .r15 s.regs.rax).setRip (s.rip+3)
  | 82 => (s.setReg .q .rdi s.regs.r14).setRip (s.rip+3)
  | 83 => (s.setReg .d .rax 3).setRip (s.rip+5)
  | 84 => ({s with mem := s.mem.writeSize .q (s.regs.r12) s.regs.r15} : Cpu).setRip (s.rip+4)
  | 85 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip+2)
  | 86 => ((s.setFlags (Flags.add .q s.regs.rsp 248 s.flags)).setReg .q .rsp (s.regs.rsp+248)).setRip (s.rip+7)
  | 87 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r15 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 88 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r14 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 89 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r13 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 90 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r12 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 91 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .rbp (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+1)
  | 92 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .rbx (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+1)
  | 93 => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)
  | _ => s

theorem retire (i : Fin 94) (s : Cpu) (running : s.ms = none)
    (c49 : i.val = 49 → canonical (s.rip+5+18446744073709549814) = true)
    (c71 : i.val = 71 → canonical (s.rip+5+18446744073709549815) = true)
    (returning : i.val = 93 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect s i.val := by
  obtain ⟨i,hi⟩ := i
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 ∨ i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [BitVec.add_assoc] at c49 c71 returning
    simp [instructions,sites,X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
      Regs.get, effect, Cpu.push,Cpu.popValue, Cpu.setRip, Cpu.writeMem, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, Value.trunc, Size.mask, BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq,
      Scale.toVal, BitVec.mul_comm, BitVec.add_assoc, c49, c71, returning]
  all_goals try simp only [BitVec.and_assoc,show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]
  all_goals try rfl

end Libp2p.ShellListen.X86_64.Linux
