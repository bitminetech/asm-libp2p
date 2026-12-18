import Models.ShellFlushX86_64Windows

namespace Libp2p.ShellFlush.X86_64.Windows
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
  | 11 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+246) else s.setRip (s.rip+6)
  | 12 => (s.setReg .q .rcx (s.mem.readSize .q (s.regs.rsi))).setRip (s.rip+3)
  | 13 => ((s.setFlags (Flags.sub .q s.regs.rcx (s.mem.readSize .q (s.regs.rsi+8)) s.flags)).setReg .q .rcx (s.regs.rcx-(s.mem.readSize .q (s.regs.rsi+8)))).setRip (s.rip+4)
  | 14 => ((s.setFlags (Flags.sub .q s.regs.rcx (s.mem.readSize .q (s.regs.rsi+16)) s.flags)).setReg .q .rcx (s.regs.rcx-(s.mem.readSize .q (s.regs.rsi+16)))).setRip (s.rip+4)
  | 15 => (s.setReg .d .rax 1).setRip (s.rip+5)
  | 16 => (s.setFlags (Flags.sub .q s.regs.rcx 64 s.flags)).setRip (s.rip+4)
  | 17 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+6+222) else s.setRip (s.rip+6)
  | 18 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .r12 0).setRip (s.rip+3)
  | 19 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .r14 0).setRip (s.rip+3)
  | 20 => (s.setReg .q .rcx (s.mem.readSize .q (s.regs.rbx))).setRip (s.rip+3)
  | 21 => (s.setReg .q .rdx (s.regs.rbx+s.regs.r12+32)).setRip (s.rip+5)
  | 22 => (s.setReg .q .r8 s.regs.r13).setRip (s.rip+3)
  | 23 => ((s.setFlags (Flags.sub .q s.regs.r8 s.regs.r12 s.flags)).setReg .q .r8 (s.regs.r8-s.regs.r12)).setRip (s.rip+3)
  | 24 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .r9 0).setRip (s.rip+3)
  | 25 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+237241)
  | 26 => (s.setReg .q .rax (Value.sext .d (s.regs.rax &&& 4294967295))).setRip (s.rip+3)
  | 27 => (s.setFlags (Flags.sub .q s.regs.rax 18446744073709551615 s.flags)).setRip (s.rip+4)
  | 28 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+10) else s.setRip (s.rip+2)
  | 29 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+236987)
  | 30 => (s.setReg .d .rax (s.regs.rax &&& 4294967295)).setRip (s.rip+2)
  | 31 => ((s.setFlags (Flags.neg .q s.regs.rax s.flags)).setReg .q .rax (-s.regs.rax)).setRip (s.rip+3)
  | 32 => (s.setFlags (Flags.sub .q s.regs.rax 18446744073709541581 s.flags)).setRip (s.rip+6)
  | 33 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+15) else s.setRip (s.rip+2)
  | 34 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 35 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+10) else s.setRip (s.rip+2)
  | 36 => if Cc.eval .s s.flags then s.setRipChecked (s.rip+2+123) else s.setRip (s.rip+2)
  | 37 => ((s.setFlags (Flags.add .q s.regs.r12 s.regs.rax s.flags)).setReg .q .r12 (s.regs.r12+s.regs.rax)).setRip (s.rip+3)
  | 38 => (s.setFlags (Flags.sub .q s.regs.r12 s.regs.r13 s.flags)).setRip (s.rip+3)
  | 39 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+18446744073709551552) else s.setRip (s.rip+2)
  | 40 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.r12 s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 41 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+141) else s.setRip (s.rip+6)
  | 42 => (s.setReg .q .rdi (s.regs.rsp+48)).setRip (s.rip+5)
  | 43 => ({s with mem := s.mem.writeSize .q (s.regs.rdi) 1} : Cpu).setRip (s.rip+7)
  | 44 => ({s with mem := s.mem.writeSize .q (s.regs.rdi+8) 0} : Cpu).setRip (s.rip+8)
  | 45 => ({s with mem := s.mem.writeSize .q (s.regs.rdi+16) s.regs.r13} : Cpu).setRip (s.rip+4)
  | 46 => ({s with mem := s.mem.writeSize .q (s.regs.rdi+24) s.regs.r12} : Cpu).setRip (s.rip+4)
  | 47 => ({s with mem := s.mem.writeSize .q (s.regs.rdi+32) 0} : Cpu).setRip (s.rip+8)
  | 48 => ((s.setFlags (Flags.sub .q s.regs.r13 s.regs.r12 s.flags)).setReg .q .r13 (s.regs.r13-s.regs.r12)).setRip (s.rip+3)
  | 49 => ({s with mem := s.mem.writeSize .q (s.regs.rdi+40) s.regs.r13} : Cpu).setRip (s.rip+4)
  | 50 => (s.setReg .q .rsi s.regs.rdi).setRip (s.rip+3)
  | 51 => (s.setReg .q .rdx (s.regs.rbx+32)).setRip (s.rip+4)
  | 52 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+111)
  | 53 => ({s with mem := s.mem.writeSize .q (s.regs.rbx+24) s.regs.r13} : Cpu).setRip (s.rip+4)
  | 54 => (s.setReg .q .rdi s.regs.rbp).setRip (s.rip+3)
  | 55 => (s.setReg .d .rsi 5).setRip (s.rip+5)
  | 56 => (s.setReg .q .rdx (s.mem.readSize .q (s.regs.rbx+8))).setRip (s.rip+4)
  | 57 => (s.setReg .q .rcx s.regs.r12).setRip (s.rip+3)
  | 58 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.rsi} : Cpu).setRip (s.rip+5)
  | 59 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+56) s.regs.rdx} : Cpu).setRip (s.rip+5)
  | 60 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+64) s.regs.rcx} : Cpu).setRip (s.rip+5)
  | 61 => (s.setReg .q .rsi (s.regs.rsp+48)).setRip (s.rip+5)
  | 62 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+18446744073709551187)
  | 63 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.r14 s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 64 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+37) else s.setRip (s.rip+2)
  | 65 => if s.ms = none then s.setRipChecked (s.rip+2+11) else s
  | 66 => ((s.setFlags (Flags.neg .q s.regs.rax s.flags)).setReg .q .rax (-s.regs.rax)).setRip (s.rip+3)
  | 67 => (s.setReg .q .r14 s.regs.rax).setRip (s.rip+3)
  | 68 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.r12 s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 69 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+18446744073709551558) else s.setRip (s.rip+2)
  | 70 => (s.setReg .q .rdi s.regs.rbx).setRip (s.rip+3)
  | 71 => (s.setReg .q .rsi s.regs.rbp).setRip (s.rip+3)
  | 72 => (s.setReg .q .rdx s.regs.r14).setRip (s.rip+3)
  | 73 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.rdx} : Cpu).setRip (s.rip+5)
  | 74 => (s.setReg .q .rdx (s.regs.rsp+48)).setRip (s.rip+5)
  | 75 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+18446744073709551225)
  | 76 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip+2)
  | 77 => ((s.setFlags (Flags.add .q s.regs.rsp 104 s.flags)).setReg .q .rsp (s.regs.rsp+104)).setRip (s.rip+4)
  | 78 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r15 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 79 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r14 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 80 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r13 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 81 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r12 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 82 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .rbp (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+1)
  | 83 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .rbx (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+1)
  | 84 => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)
  | _ => s

theorem retire (i : Fin 85) (s : Cpu) (running : s.ms = none)
    (c25 : i.val = 25 → canonical (s.rip+5+237241) = true)
    (c29 : i.val = 29 → canonical (s.rip+5+236987) = true)
    (c52 : i.val = 52 → canonical (s.rip+5+111) = true)
    (c62 : i.val = 62 → canonical (s.rip+5+18446744073709551187) = true)
    (c75 : i.val = 75 → canonical (s.rip+5+18446744073709551225) = true)
    (returning : i.val = 84 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect s i.val := by
  obtain ⟨i,hi⟩ := i
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [BitVec.add_assoc] at c25 c29 c52 c62 c75 returning
    simp [instructions,sites,X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
      Regs.get, effect, Cpu.push,Cpu.popValue, Cpu.setRip, Cpu.writeMem, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, Value.trunc, Size.mask, BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq,
      Scale.toVal, BitVec.mul_comm, BitVec.add_assoc, c25, c29, c52, c62, c75, returning]
  all_goals try simp only [BitVec.and_assoc,show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]
  all_goals try rfl

end Libp2p.ShellFlush.X86_64.Windows
