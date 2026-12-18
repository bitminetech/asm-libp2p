import Models.ShellAcceptPendingX86_64Windows

namespace Libp2p.ShellAcceptPending.X86_64.Windows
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
  | 9 => (s.setReg .q .r12 (s.mem.readSize .q (s.regs.rdx))).setRip (s.rip+3)
  | 10 => (s.setReg .q .rax (s.mem.readSize .q (s.regs.rbp))).setRip (s.rip+4)
  | 11 => ((s.setFlags (Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.rbp+8)) s.flags)).setReg .q .rax (s.regs.rax-(s.mem.readSize .q (s.regs.rbp+8)))).setRip (s.rip+4)
  | 12 => ((s.setFlags (Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.rbp+16)) s.flags)).setReg .q .rax (s.regs.rax-(s.mem.readSize .q (s.regs.rbp+16)))).setRip (s.rip+4)
  | 13 => (s.setFlags (Flags.sub .q s.regs.rax 56 s.flags)).setRip (s.rip+4)
  | 14 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+6+227) else s.setRip (s.rip+6)
  | 15 => (s.setReg .q .r14 (s.mem.readSize .q (s.regs.rbp+8))).setRip (s.rip+4)
  | 16 => ((s.setFlags (Flags.add .q s.regs.r14 (s.mem.readSize .q (s.regs.rbp+16)) s.flags)).setReg .q .r14 (s.regs.r14+(s.mem.readSize .q (s.regs.rbp+16)))).setRip (s.rip+4)
  | 17 => ((s.setFlags (Flags.add .q s.regs.r14 s.regs.rbp s.flags)).setReg .q .r14 (s.regs.r14+s.regs.rbp)).setRip (s.rip+3)
  | 18 => (s.setReg .q .r13 (s.regs.rbx+136)).setRip (s.rip+7)
  | 19 => (s.setReg .d .r15 16).setRip (s.rip+6)
  | 20 => (s.setReg .q .rax (s.mem.readSize .q (s.regs.r13))).setRip (s.rip+4)
  | 21 => (s.setFlags (Flags.sub .q s.regs.rax 18446744073709551615 s.flags)).setRip (s.rip+4)
  | 22 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+15) else s.setRip (s.rip+2)
  | 23 => ((s.setFlags (Flags.add .q s.regs.r13 8 s.flags)).setReg .q .r13 (s.regs.r13+8)).setRip (s.rip+4)
  | 24 => ((s.setFlags (Flags.sub .q s.regs.r15 1 s.flags)).setReg .q .r15 (s.regs.r15-1)).setRip (s.rip+4)
  | 25 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+18446744073709551596) else s.setRip (s.rip+2)
  | 26 => if s.ms = none then s.setRipChecked (s.rip+5+178) else s
  | 27 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+176) 128} : Cpu).setRip (s.rip+12)
  | 28 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+184) s.regs.r12} : Cpu).setRip (s.rip+8)
  | 29 => (s.setReg .q .rdi (s.regs.rsp+184)).setRip (s.rip+8)
  | 30 => (s.setReg .q .rsi (s.regs.rsp+48)).setRip (s.rip+5)
  | 31 => (s.setReg .q .rdx (s.regs.rsp+176)).setRip (s.rip+8)
  | 32 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+18446744073709545521)
  | 33 => (s.setReg .q .rax (s.mem.readSize .q (s.regs.rsp+184))).setRip (s.rip+8)
  | 34 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 35 => if Cc.eval .s s.flags then s.setRipChecked (s.rip+2+119) else s.setRip (s.rip+2)
  | 36 => (s.setReg .q .r15 s.regs.rax).setRip (s.rip+3)
  | 37 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+200) 1} : Cpu).setRip (s.rip+12)
  | 38 => (s.setReg .q .rcx s.regs.r15).setRip (s.rip+3)
  | 39 => (s.setReg .d .rdx 6).setRip (s.rip+5)
  | 40 => (s.setReg .d .r8 1).setRip (s.rip+6)
  | 41 => (s.setReg .q .r9 (s.regs.rsp+200)).setRip (s.rip+8)
  | 42 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+32) 4} : Cpu).setRip (s.rip+9)
  | 43 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+232657)
  | 44 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip+2)
  | 45 => ({s with mem := s.mem.writeSize .q (s.regs.r14+24) s.regs.rax} : Cpu).setRip (s.rip+4)
  | 46 => ({s with mem := s.mem.writeSize .q (s.regs.r14+32) s.regs.rax} : Cpu).setRip (s.rip+4)
  | 47 => ({s with mem := s.mem.writeSize .q (s.regs.r14+40) s.regs.rax} : Cpu).setRip (s.rip+4)
  | 48 => ({s with mem := s.mem.writeSize .q (s.regs.r14+48) s.regs.rax} : Cpu).setRip (s.rip+4)
  | 49 => (s.setReg .q .rdi (s.regs.rsp+48)).setRip (s.rip+5)
  | 50 => (s.setReg .q .rsi (s.regs.rsp+176)).setRip (s.rip+8)
  | 51 => (s.setReg .q .rdx (s.regs.r14+24)).setRip (s.rip+4)
  | 52 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+18446744073709545929)
  | 53 => ({s with mem := s.mem.writeSize .q (s.regs.r13) s.regs.r15} : Cpu).setRip (s.rip+4)
  | 54 => ({s with mem := s.mem.writeSize .q (s.regs.r14) 56} : Cpu).setRip (s.rip+7)
  | 55 => ({s with mem := s.mem.writeSize .q (s.regs.r14+8) 1} : Cpu).setRip (s.rip+8)
  | 56 => ({s with mem := s.mem.writeSize .q (s.regs.r14+16) s.regs.r15} : Cpu).setRip (s.rip+4)
  | 57 => ({s.setFlags (Flags.add .q (s.mem.readSize .q (s.regs.rbp+16)) 56 s.flags) with mem := s.mem.writeSize .q (s.regs.rbp+16) ((s.mem.readSize .q (s.regs.rbp+16))+56)} : Cpu).setRip (s.rip+5)
  | 58 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip+2)
  | 59 => ((s.setFlags (Flags.add .q s.regs.rsp 248 s.flags)).setReg .q .rsp (s.regs.rsp+248)).setRip (s.rip+7)
  | 60 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r15 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 61 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r14 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 62 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r13 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 63 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r12 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 64 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .rbp (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+1)
  | 65 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .rbx (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+1)
  | 66 => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)
  | _ => s

theorem retire (i : Fin 67) (s : Cpu) (running : s.ms = none)
    (c32 : i.val = 32 → canonical (s.rip+5+18446744073709545521) = true)
    (c43 : i.val = 43 → canonical (s.rip+5+232657) = true)
    (c52 : i.val = 52 → canonical (s.rip+5+18446744073709545929) = true)
    (returning : i.val = 66 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect s i.val := by
  obtain ⟨i,hi⟩ := i
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [BitVec.add_assoc] at c32 c43 c52 returning
    simp [instructions,sites,X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
      Regs.get, effect, Cpu.push,Cpu.popValue, Cpu.setRip, Cpu.writeMem, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, Value.trunc, Size.mask, BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq,
      Scale.toVal, BitVec.mul_comm, BitVec.add_assoc, c32, c43, c52, returning]
  all_goals try simp only [BitVec.and_assoc,show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]
  all_goals try rfl

end Libp2p.ShellAcceptPending.X86_64.Windows
