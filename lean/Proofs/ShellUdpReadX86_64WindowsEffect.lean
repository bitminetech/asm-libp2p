import Models.ShellUdpReadX86_64Windows

namespace Libp2p.ShellUdpRead.X86_64.Windows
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
  | 10 => (s.setReg .q .r13 (s.mem.readSize .q (s.regs.rbx+s.regs.r12*8+104))).setRip (s.rip+5)
  | 11 => (s.setReg .q .rax (s.mem.readSize .q (s.regs.rbp))).setRip (s.rip+4)
  | 12 => ((s.setFlags (Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.rbp+8)) s.flags)).setReg .q .rax (s.regs.rax-(s.mem.readSize .q (s.regs.rbp+8)))).setRip (s.rip+4)
  | 13 => ((s.setFlags (Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.rbp+16)) s.flags)).setReg .q .rax (s.regs.rax-(s.mem.readSize .q (s.regs.rbp+16)))).setRip (s.rip+4)
  | 14 => (s.setFlags (Flags.sub .q s.regs.rax 2112 s.flags)).setRip (s.rip+6)
  | 15 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+6+144) else s.setRip (s.rip+6)
  | 16 => (s.setReg .q .r14 (s.mem.readSize .q (s.regs.rbp+8))).setRip (s.rip+4)
  | 17 => ((s.setFlags (Flags.add .q s.regs.r14 (s.mem.readSize .q (s.regs.rbp+16)) s.flags)).setReg .q .r14 (s.regs.r14+(s.mem.readSize .q (s.regs.rbp+16)))).setRip (s.rip+4)
  | 18 => ((s.setFlags (Flags.add .q s.regs.r14 s.regs.rbp s.flags)).setReg .q .r14 (s.regs.r14+s.regs.rbp)).setRip (s.rip+3)
  | 19 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+176) 128} : Cpu).setRip (s.rip+12)
  | 20 => (s.setReg .q .rcx s.regs.r13).setRip (s.rip+3)
  | 21 => (s.setReg .q .rdx (s.regs.r14+64)).setRip (s.rip+4)
  | 22 => (s.setReg .d .r8 2048).setRip (s.rip+6)
  | 23 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .r9 0).setRip (s.rip+3)
  | 24 => (s.setReg .q .rax (s.regs.rsp+48)).setRip (s.rip+5)
  | 25 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.rax} : Cpu).setRip (s.rip+5)
  | 26 => (s.setReg .q .rax (s.regs.rsp+176)).setRip (s.rip+8)
  | 27 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+40) s.regs.rax} : Cpu).setRip (s.rip+5)
  | 28 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+235350)
  | 29 => (s.setReg .q .rax (Value.sext .d (s.regs.rax &&& 4294967295))).setRip (s.rip+3)
  | 30 => (s.setFlags (Flags.sub .q s.regs.rax 2048 s.flags)).setRip (s.rip+6)
  | 31 => if Cc.eval .a s.flags then s.setRipChecked (s.rip+2+66) else s.setRip (s.rip+2)
  | 32 => (s.setReg .q .r15 s.regs.rax).setRip (s.rip+3)
  | 33 => (s.setReg .q .rdi (s.regs.rsp+48)).setRip (s.rip+5)
  | 34 => (s.setReg .q .rsi (s.regs.rsp+176)).setRip (s.rip+8)
  | 35 => (s.setReg .q .rdx (s.regs.r14+24)).setRip (s.rip+4)
  | 36 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+18446744073709548674)
  | 37 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 38 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+36) else s.setRip (s.rip+2)
  | 39 => (s.setReg .q .rax (s.regs.r15+71)).setRip (s.rip+4)
  | 40 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 0xfffffffffffffff8) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.rax &&& 0xfffffffffffffff8)).setRip (s.rip+4)
  | 41 => ({s with mem := s.mem.writeSize .q (s.regs.r14) s.regs.rax} : Cpu).setRip (s.rip+3)
  | 42 => ({s with mem := s.mem.writeSize .q (s.regs.r14+8) 24} : Cpu).setRip (s.rip+8)
  | 43 => ({s with mem := s.mem.writeSize .q (s.regs.r14+16) s.regs.r12} : Cpu).setRip (s.rip+4)
  | 44 => ({s with mem := s.mem.writeSize .q (s.regs.r14+56) s.regs.r15} : Cpu).setRip (s.rip+4)
  | 45 => ({s.setFlags (Flags.add .q (s.mem.readSize .q (s.regs.rbp+16)) s.regs.rax s.flags) with mem := s.mem.writeSize .q (s.regs.rbp+16) ((s.mem.readSize .q (s.regs.rbp+16))+s.regs.rax)} : Cpu).setRip (s.rip+4)
  | 46 => if s.ms = none then s.setRipChecked (s.rip+5+18446744073709551448) else s
  | 47 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip+2)
  | 48 => ((s.setFlags (Flags.add .q s.regs.rsp 248 s.flags)).setReg .q .rsp (s.regs.rsp+248)).setRip (s.rip+7)
  | 49 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r15 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 50 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r14 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 51 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r13 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 52 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r12 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 53 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .rbp (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+1)
  | 54 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .rbx (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+1)
  | 55 => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)
  | _ => s

theorem retire (i : Fin 56) (s : Cpu) (running : s.ms = none)
    (c28 : i.val = 28 → canonical (s.rip+5+235350) = true)
    (c36 : i.val = 36 → canonical (s.rip+5+18446744073709548674) = true)
    (returning : i.val = 55 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect s i.val := by
  obtain ⟨i,hi⟩ := i
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [BitVec.add_assoc] at c28 c36 returning
    simp [instructions,sites,X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
      Regs.get, effect, Cpu.push,Cpu.popValue, Cpu.setRip, Cpu.writeMem, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, Value.trunc, Size.mask, BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq,
      Scale.toVal, BitVec.mul_comm, BitVec.add_assoc, c28, c36, returning]
  all_goals try simp only [BitVec.and_assoc,show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]
  all_goals try rfl

end Libp2p.ShellUdpRead.X86_64.Windows
