import Models.ShellBindX86_64MacOS

namespace Libp2p.ShellBind.X86_64.MacOS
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
  | 16 => ({s with mem := s.mem.writeSize .q (s.regs.r12+40) s.regs.rax} : Cpu).setRip (s.rip+5)
  | 17 => (s.setReg .d .r15 22).setRip (s.rip+6)
  | 18 => (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.rbx+96)) 4 s.flags)).setRip (s.rip+5)
  | 19 => if Cc.eval .ae s.flags then s.setRipChecked (s.rip+6+380) else s.setRip (s.rip+6)
  | 20 => (s.setReg .d .rdi 2).setRip (s.rip+5)
  | 21 => (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.rbp)) 6 s.flags)).setRip (s.rip+5)
  | 22 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+5) else s.setRip (s.rip+2)
  | 23 => (s.setReg .d .rdi 30).setRip (s.rip+5)
  | 24 => (s.setReg .q .r13 s.regs.rdi).setRip (s.rip+3)
  | 25 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.rdi} : Cpu).setRip (s.rip+5)
  | 26 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+56) 4} : Cpu).setRip (s.rip+9)
  | 27 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+64) 4} : Cpu).setRip (s.rip+9)
  | 28 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+72) 2} : Cpu).setRip (s.rip+9)
  | 29 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+80) 1} : Cpu).setRip (s.rip+9)
  | 30 => (s.setReg .q .rdi (s.regs.rsp+48)).setRip (s.rip+5)
  | 31 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+18446744073709549151)
  | 32 => (s.setReg .q .rax (s.mem.readSize .q (s.regs.rsp+48))).setRip (s.rip+5)
  | 33 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 34 => if Cc.eval .s s.flags then s.setRipChecked (s.rip+6+271) else s.setRip (s.rip+6)
  | 35 => (s.setReg .q .r14 s.regs.rax).setRip (s.rip+3)
  | 36 => (s.setFlags (Flags.sub .q s.regs.r13 30 s.flags)).setRip (s.rip+4)
  | 37 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+44) else s.setRip (s.rip+2)
  | 38 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+200) 1} : Cpu).setRip (s.rip+12)
  | 39 => (s.setReg .q .rdi s.regs.r14).setRip (s.rip+3)
  | 40 => (s.setReg .d .rsi 41).setRip (s.rip+5)
  | 41 => (s.setReg .d .rdx 27).setRip (s.rip+5)
  | 42 => (s.setReg .q .rcx (s.regs.rsp+200)).setRip (s.rip+8)
  | 43 => (s.setReg .d .r8 4).setRip (s.rip+6)
  | 44 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+266)
  | 45 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+200) 4194304} : Cpu).setRip (s.rip+12)
  | 46 => (s.setReg .q .rdi s.regs.r14).setRip (s.rip+3)
  | 47 => (s.setReg .d .rsi 65535).setRip (s.rip+5)
  | 48 => (s.setReg .d .rdx 4098).setRip (s.rip+5)
  | 49 => (s.setReg .q .rcx (s.regs.rsp+200)).setRip (s.rip+8)
  | 50 => (s.setReg .d .r8 4).setRip (s.rip+6)
  | 51 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+222)
  | 52 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+200) 4194304} : Cpu).setRip (s.rip+12)
  | 53 => (s.setReg .q .rdi s.regs.r14).setRip (s.rip+3)
  | 54 => (s.setReg .d .rsi 65535).setRip (s.rip+5)
  | 55 => (s.setReg .d .rdx 4097).setRip (s.rip+5)
  | 56 => (s.setReg .q .rcx (s.regs.rsp+200)).setRip (s.rip+8)
  | 57 => (s.setReg .d .r8 4).setRip (s.rip+6)
  | 58 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+178)
  | 59 => (s.setReg .q .rdi s.regs.rbp).setRip (s.rip+3)
  | 60 => (s.setReg .q .rsi (s.regs.rsp+48)).setRip (s.rip+5)
  | 61 => (s.setReg .q .rdx (s.regs.rsp+176)).setRip (s.rip+8)
  | 62 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+18446744073709549103)
  | 63 => (s.setReg .q .rdi s.regs.r14).setRip (s.rip+3)
  | 64 => (s.setReg .q .rsi (s.regs.rsp+48)).setRip (s.rip+5)
  | 65 => (s.setReg .q .rdx (s.mem.readSize .q (s.regs.rsp+176))).setRip (s.rip+8)
  | 66 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+141)
  | 67 => (s.undefBit.2.setFlags (Flags.logic .d (s.regs.rax &&& 4294967295) s.undefBit.1 s.flags)).setRip (s.rip+2)
  | 68 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+92) else s.setRip (s.rip+2)
  | 69 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+176) 128} : Cpu).setRip (s.rip+12)
  | 70 => (s.setReg .q .rdi s.regs.r14).setRip (s.rip+3)
  | 71 => (s.setReg .q .rsi (s.regs.rsp+48)).setRip (s.rip+5)
  | 72 => (s.setReg .q .rdx (s.regs.rsp+176)).setRip (s.rip+8)
  | 73 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+109)
  | 74 => (s.undefBit.2.setFlags (Flags.logic .d (s.regs.rax &&& 4294967295) s.undefBit.1 s.flags)).setRip (s.rip+2)
  | 75 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+55) else s.setRip (s.rip+2)
  | 76 => (s.setReg .q .rdi (s.regs.rsp+48)).setRip (s.rip+5)
  | 77 => (s.setReg .q .rsi (s.regs.rsp+176)).setRip (s.rip+8)
  | 78 => (s.setReg .q .rdx (s.regs.r12+16)).setRip (s.rip+5)
  | 79 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+18446744073709549130)
  | 80 => (s.setReg .q .rax (s.mem.readSize .q (s.regs.rbx+96))).setRip (s.rip+4)
  | 81 => ({s with mem := s.mem.writeSize .q (s.regs.r12+8) s.regs.rax} : Cpu).setRip (s.rip+5)
  | 82 => ({s with mem := s.mem.writeSize .q (s.regs.rbx+s.regs.rax*8+104) s.regs.r14} : Cpu).setRip (s.rip+5)
  | 83 => ((s.setFlags (Flags.add .q s.regs.rax 1 s.flags)).setReg .q .rax (s.regs.rax+1)).setRip (s.rip+4)
  | 84 => ({s with mem := s.mem.writeSize .q (s.regs.rbx+96) s.regs.rax} : Cpu).setRip (s.rip+4)
  | 85 => if s.ms = none then s.setRipChecked (s.rip+2+28) else s
  | 86 => ((s.setFlags (Flags.neg .q s.regs.rax s.flags)).setReg .q .rax (-s.regs.rax)).setRip (s.rip+3)
  | 87 => (s.setReg .q .r15 s.regs.rax).setRip (s.rip+3)
  | 88 => if s.ms = none then s.setRipChecked (s.rip+2+16) else s
  | 89 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+50)
  | 90 => (s.setReg .d .r15 (s.mem.readSize .d (s.regs.rax))).setRip (s.rip+3)
  | 91 => (s.setReg .q .rdi s.regs.r14).setRip (s.rip+3)
  | 92 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+44)
  | 93 => ({s with mem := s.mem.writeSize .q (s.regs.r12) s.regs.r15} : Cpu).setRip (s.rip+4)
  | 94 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip+2)
  | 95 => ((s.setFlags (Flags.add .q s.regs.rsp 248 s.flags)).setReg .q .rsp (s.regs.rsp+248)).setRip (s.rip+7)
  | 96 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r15 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 97 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r14 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 98 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r13 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 99 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .r12 (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+2)
  | 100 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .rbp (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+1)
  | 101 => ((s.setReg .q .rsp (s.regs.rsp+8)).setReg .q .rbx (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+1)
  | 102 => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)
  | _ => s

theorem retire (i : Fin 103) (s : Cpu) (running : s.ms = none)
    (c31 : i.val = 31 → canonical (s.rip+5+18446744073709549151) = true)
    (c44 : i.val = 44 → canonical (s.rip+5+266) = true)
    (c51 : i.val = 51 → canonical (s.rip+5+222) = true)
    (c58 : i.val = 58 → canonical (s.rip+5+178) = true)
    (c62 : i.val = 62 → canonical (s.rip+5+18446744073709549103) = true)
    (c66 : i.val = 66 → canonical (s.rip+5+141) = true)
    (c73 : i.val = 73 → canonical (s.rip+5+109) = true)
    (c79 : i.val = 79 → canonical (s.rip+5+18446744073709549130) = true)
    (c89 : i.val = 89 → canonical (s.rip+5+50) = true)
    (c92 : i.val = 92 → canonical (s.rip+5+44) = true)
    (returning : i.val = 102 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect s i.val := by
  obtain ⟨i,hi⟩ := i
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 ∨ i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93 ∨ i = 94 ∨ i = 95 ∨ i = 96 ∨ i = 97 ∨ i = 98 ∨ i = 99 ∨ i = 100 ∨ i = 101 ∨ i = 102 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [BitVec.add_assoc] at c31 c44 c51 c58 c62 c66 c73 c79 c89 c92 returning
    simp [instructions,sites,X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
      Regs.get, effect, Cpu.push,Cpu.popValue, Cpu.setRip, Cpu.writeMem, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, Value.trunc, Size.mask, BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq,
      Scale.toVal, BitVec.mul_comm, BitVec.add_assoc, c31, c44, c51, c58, c62, c66, c73, c79, c89, c92, returning]
  all_goals try simp only [BitVec.and_assoc,show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]
  all_goals try rfl

end Libp2p.ShellBind.X86_64.MacOS
