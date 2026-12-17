import Models.ShellUdpSocketX86_64MacOS

namespace Libp2p.ShellUdpSocket.X86_64.MacOS
open X86
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5200000
set_option maxRecDepth 16000

def effect (s : Cpu) : Nat → Cpu
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 8 s.flags)).setReg .q .rsp (s.regs.rsp-8)).setRip (s.rip+4)
  | 1 => ({s with mem := s.mem.writeSize .q (s.regs.rsp) s.regs.rdi} : Cpu).setRip (s.rip+4)
  | 2 => (s.setReg .q .rdi (s.mem.readSize .q (s.regs.rdi))).setRip (s.rip+3)
  | 3 => (s.setReg .d .rsi 2).setRip (s.rip+5)
  | 4 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rdx 0).setRip (s.rip+2)
  | 5 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+76)
  | 6 => (s.setReg .q .rax ((s.regs.rax.setWidth 32).signExtend 64)).setRip (s.rip+3)
  | 7 => (s.setReg .q .rdi (s.mem.readSize .q (s.regs.rsp))).setRip (s.rip+4)
  | 8 => ({s with mem := s.mem.writeSize .q (s.regs.rdi) s.regs.rax} : Cpu).setRip (s.rip+3)
  | 9 => (s.setFlags (Flags.sub .q s.regs.rax 18446744073709551615 s.flags)).setRip (s.rip+4)
  | 10 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+22) else s.setRip (s.rip+2)
  | 11 => (s.setReg .q .rsi (s.regs.rdi+40)).setRip (s.rip+4)
  | 12 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+18446744073709551120)
  | 13 => (s.setReg .q .rdi (s.mem.readSize .q (s.regs.rsp))).setRip (s.rip+4)
  | 14 => (s.setReg .q .rax (s.mem.readSize .q (s.regs.rdi+40))).setRip (s.rip+4)
  | 15 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 16 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+31) else s.setRip (s.rip+2)
  | 17 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+38)
  | 18 => (s.setReg .d .rax (s.mem.readSize .d (s.regs.rax))).setRip (s.rip+2)
  | 19 => ((s.setFlags (Flags.neg .q s.regs.rax s.flags)).setReg .q .rax (-s.regs.rax)).setRip (s.rip+3)
  | 20 => (s.setReg .q .rdx (s.mem.readSize .q (s.regs.rsp))).setRip (s.rip+4)
  | 21 => (s.setReg .q .rdi (s.mem.readSize .q (s.regs.rdx))).setRip (s.rip+3)
  | 22 => ({s with mem := s.mem.writeSize .q (s.regs.rdx) s.regs.rax} : Cpu).setRip (s.rip+3)
  | 23 => (s.setFlags (Flags.sub .q s.regs.rdi 18446744073709551615 s.flags)).setRip (s.rip+4)
  | 24 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+5) else s.setRip (s.rip+2)
  | 25 => ({s.setReg .q .rsp (s.regs.rsp-8) with
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5)} : Cpu).setRip (s.rip+5+17)
  | 26 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip+2)
  | 27 => ((s.setFlags (Flags.add .q s.regs.rsp 8 s.flags)).setReg .q .rsp (s.regs.rsp+8)).setRip (s.rip+4)
  | 28 => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)
  | _ => s

theorem retire (i : Fin 29) (s : Cpu) (running : s.ms = none)
    (c5 : i.val = 5 → canonical (s.rip+5+76) = true)
    (c12 : i.val = 12 → canonical (s.rip+5+18446744073709551120) = true)
    (c17 : i.val = 17 → canonical (s.rip+5+38) = true)
    (c25 : i.val = 25 → canonical (s.rip+5+17) = true)
    (returning : i.val = 28 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect s i.val := by
  obtain ⟨i,hi⟩ := i
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [BitVec.add_assoc] at c5 c12 c17 c25 returning
    simp [instructions,sites,X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
      Regs.get, effect, Cpu.push, Cpu.setRip, Cpu.writeMem, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, Value.trunc, Size.mask, BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq,
      Scale.toVal, BitVec.mul_comm, BitVec.add_assoc, c5, c12, c17, c25, returning]
  all_goals try simp only [BitVec.and_assoc,show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]
  apply congrArg (s.regs.set .rax)
  unfold Value.sext Value.trunc
  have msb : Value.msb .d (s.regs.rax &&& 4294967295#64) = (s.regs.rax)[31] := by
    simp [Value.msb,Size.signBit,BitVec.getLsbD_eq_getElem]
  rw [msb]
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have mask : (4294967295#64)[j] = decide (j < 32) :=
    (show ∀ k : Fin 64, (4294967295#64)[k.val]'k.isLt = decide (k.val < 32) by decide +kernel) ⟨j,hj⟩
  have sz : Size.mask .d = 4294967295#64 := rfl
  rw [sz,BitVec.getElem_signExtend]
  split <;> simp only [BitVec.getElem_or,BitVec.getElem_and,BitVec.getElem_not,mask]
  all_goals by_cases lo : j < 32 <;> simp_all [BitVec.msb_setWidth,BitVec.getLsbD_eq_getElem]
  all_goals cases z : decide (j < 32) <;> simp [z]

end Libp2p.ShellUdpSocket.X86_64.MacOS
