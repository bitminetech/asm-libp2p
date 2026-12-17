import Models.ShellPrepareX86_64

namespace Libp2p.ShellPrepare.X86_64
open X86
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5200000
set_option maxRecDepth 16000

def effect (s : Cpu) : Nat → Cpu
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 24 s.flags)).setReg .q .rsp (s.regs.rsp-24)).setRip (s.rip+4)
  | 1 => ({s with mem := s.mem.writeSize .q s.regs.rsp s.regs.rdi} : Cpu).setRip (s.rip+4)
  | 2 => ({s with mem := s.mem.writeSize .q (s.regs.rsp+8) s.regs.rsi} : Cpu).setRip (s.rip+5)
  | 3 => (s.setReg .q .rcx s.regs.rsi).setRip (s.rip+3)
  | 4 => (s.setReg .q .rsi (s.regs.rdi+8)).setRip (s.rip+4)
  | 5 => (s.setReg .q .rdx (s.regs.rdi+16)).setRip (s.rip+4)
  | 6 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+18446744073709551539)
  | 7 | 15 => (s.setReg .q .rdi (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+4)
  | 8 | 16 | 27 => (s.setReg .q .rcx (s.mem.readSize .q (s.regs.rsp+8))).setRip (s.rip+5)
  | 9 | 17 => (s.setReg .q .rax (s.mem.readSize .q s.regs.rcx)).setRip (s.rip+3)
  | 10 | 18 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 11 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+68) else s.setRip (s.rip+2)
  | 12 => (s.setReg .q .rsi (s.regs.rdi+24)).setRip (s.rip+4)
  | 13 => (s.setReg .q .rdx (s.regs.rdi+32)).setRip (s.rip+4)
  | 14 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+18446744073709551509)
  | 19 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+38) else s.setRip (s.rip+2)
  | 20 => (s.setReg .q .rcx (s.regs.rdi+32)).setRip (s.rip+4)
  | 21 => (s.setReg .q .rdi (s.mem.readSize .q s.regs.rdi)).setRip (s.rip+3)
  | 22 => (s.setReg .d .rsi 65535).setRip (s.rip+5)
  | 23 => (s.setReg .d .rdx 4130).setRip (s.rip+5)
  | 24 => (s.setReg .d .r8 4).setRip (s.rip+6)
  | 25 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+17)
  | 26 => (s.setReg .d .rax (s.regs.rax &&& 4294967295)).setRip (s.rip+2)
  | 28 => ({s with mem := s.mem.writeSize .q s.regs.rcx s.regs.rax} : Cpu).setRip (s.rip+3)
  | 29 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip+2)
  | 30 => ((s.setFlags (Flags.add .q s.regs.rsp 24 s.flags)).setReg .q .rsp (s.regs.rsp+24)).setRip (s.rip+4)
  | 31 => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)
  | _ => s

theorem retire (i : Fin 32) (s : Cpu) (running : s.ms = none)
    (target : i.val = 6 → canonical (s.rip+5+18446744073709551539) = true)
    (second : i.val = 14 → canonical (s.rip+5+18446744073709551509) = true)
    (option : i.val = 25 → canonical (s.rip+5+17) = true)
    (returning : i.val = 31 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect s i.val := by
  obtain ⟨i,hi⟩ := i
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [BitVec.add_assoc] at target second option returning
    simp [instructions,sites,X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
      Regs.get, effect, Cpu.push, Cpu.setRip, Cpu.writeMem, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, Value.trunc, Size.mask, BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq,
      Scale.toVal, BitVec.mul_comm, BitVec.add_assoc, target, second, option, returning]
  all_goals try simp only [BitVec.and_assoc,show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]

end Libp2p.ShellPrepare.X86_64
