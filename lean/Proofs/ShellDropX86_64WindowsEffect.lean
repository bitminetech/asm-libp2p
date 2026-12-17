import Models.ShellDropX86_64Windows

namespace Libp2p.ShellDrop.X86_64.Windows
open X86
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5200000
set_option maxRecDepth 16000

def effect (s : Cpu) : Nat → Cpu
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 40 s.flags)).setReg .q .rsp (s.regs.rsp-40)).setRip (s.rip+4)
  | 1 => (s.setReg .q .rax (s.mem.readSize .q (s.regs.rsi))).setRip (s.rip+3)
  | 2 => (s.setReg .q .r8 (s.mem.readSize .q (s.regs.rsi+8))).setRip (s.rip+4)
  | 3 => (s.setReg .q .r9 (s.mem.readSize .q (s.regs.rsi+16))).setRip (s.rip+4)
  | 4 => (s.setReg .d .rcx 32).setRip (s.rip+5)
  | 5 => ((s.setFlags (Flags.add .q s.regs.r8 s.regs.r9 s.flags)).setReg .q .r8 (s.regs.r8+s.regs.r9)).setRip (s.rip+3)
  | 6 => ((s.setFlags (Flags.sub .q s.regs.rax s.regs.r8 s.flags)).setReg .q .rax (s.regs.rax-s.regs.r8)).setRip (s.rip+3)
  | 7 => (s.setFlags (Flags.sub .q s.regs.rax s.regs.rcx s.flags)).setRip (s.rip+3)
  | 8 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+2+69) else s.setRip (s.rip+2)
  | 9 => (s.setReg .q .r10 (s.mem.readSize .q (s.regs.rdi+8))).setRip (s.rip+4)
  | 10 => (s.setReg .q .rdx (s.mem.readSize .q (s.regs.rdx))).setRip (s.rip+3)
  | 11 => (s.setReg .q .r11 (s.mem.readSize .q (s.regs.rdi))).setRip (s.rip+3)
  | 12 => ((s.setFlags (Flags.add .q s.regs.r8 s.regs.rsi s.flags)).setReg .q .r8 (s.regs.r8+s.regs.rsi)).setRip (s.rip+3)
  | 13 => ((s.setFlags (Flags.add .q s.regs.r9 s.regs.rcx s.flags)).setReg .q .r9 (s.regs.r9+s.regs.rcx)).setRip (s.rip+3)
  | 14 => ({s with mem := s.mem.writeSize .q (s.regs.rsi+16) s.regs.r9} : Cpu).setRip (s.rip+4)
  | 15 => ({s with mem := s.mem.writeSize .q (s.regs.r8) s.regs.rcx} : Cpu).setRip (s.rip+3)
  | 16 => (s.setReg .d .rcx 6).setRip (s.rip+5)
  | 17 => ({s with mem := s.mem.writeSize .q (s.regs.r8+8) s.regs.rcx} : Cpu).setRip (s.rip+4)
  | 18 => ({s with mem := s.mem.writeSize .q (s.regs.r8+16) s.regs.r10} : Cpu).setRip (s.rip+4)
  | 19 => ({s with mem := s.mem.writeSize .q (s.regs.r8+24) s.regs.rdx} : Cpu).setRip (s.rip+4)
  | 20 => ({s with mem := s.mem.writeSize .q (s.regs.rdi) 18446744073709551615} : Cpu).setRip (s.rip+7)
  | 21 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip+2)
  | 22 => ({s with mem := s.mem.writeSize .q (s.regs.rdi+16) s.regs.rax} : Cpu).setRip (s.rip+4)
  | 23 => ({s with mem := s.mem.writeSize .q (s.regs.rdi+24) s.regs.rax} : Cpu).setRip (s.rip+4)
  | 24 => (s.setReg .q .rcx s.regs.r11).setRip (s.rip+3)
  | 25 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+237168)
  | 26 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip+2)
  | 27 => s.setRipChecked (s.rip+2+5)
  | 28 => (s.setReg .d .rax 1).setRip (s.rip+5)
  | 29 => ((s.setFlags (Flags.add .q s.regs.rsp 40 s.flags)).setReg .q .rsp (s.regs.rsp+40)).setRip (s.rip+4)
  | 30 => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)
  | _ => s

theorem retire (i : Fin 31) (s : Cpu) (running : s.ms = none)
    (c25 : i.val = 25 → canonical (s.rip+5+237168) = true)
    (returning : i.val = 30 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect s i.val := by
  obtain ⟨i,hi⟩ := i
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [BitVec.add_assoc] at c25 returning
    simp [instructions,sites,X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
      Regs.get, effect, Cpu.push, Cpu.setRip, Cpu.writeMem, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, Value.trunc, Size.mask, BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq,
      Scale.toVal, BitVec.mul_comm, BitVec.add_assoc, c25, returning]
  all_goals try simp only [BitVec.and_assoc,show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]

end Libp2p.ShellDrop.X86_64.Windows
