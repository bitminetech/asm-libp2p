import Requirements.QEventX86_64
import Proofs.ShellSizeX86_64Steps
import X86.Theorems

namespace Libp2p.QEvent.X86_64
open X86

set_option linter.unusedSimpArgs false

def cleared (s : Cpu) : Cpu :=
  ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip + 2)

def load (s : Cpu) (d : GPR) (p : Val) (n : Val) : Cpu :=
  (s.setReg .q d (s.mem.readSize .q p)).setRip (s.rip + n)

def store (s : Cpu) (p v n : Val) : Cpu :=
  ({s with mem := s.mem.writeSize .q p v} : Cpu).setRip (s.rip + n)

def subtract (s : Cpu) (operand : Val) (n : Val) : Cpu :=
  ((s.setFlags (Flags.sub .q s.regs.rcx operand s.flags)).setReg .q .rcx
    (s.regs.rcx - operand)).setRip (s.rip + n)

def effect (i : Fin 20) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => load s .r10 s.regs.rsi 3
  | 1 => load s .rsi (s.regs.rsi + 8) 4
  | 2 => load s .rcx s.regs.rdi 3
  | 3 => load s .r8 (s.regs.rdi + 16) 4
  | 4 => subtract s 24 4
  | 5 => subtract s s.regs.r8 3
  | 6 => (s.setFlags (Flags.sub .q s.regs.rcx s.regs.rsi s.flags)).setRip (s.rip + 3)
  | 7 => if Cc.eval .b s.flags then s.setRipChecked (s.rip + 2 + 37) else s.setRip (s.rip + 2)
  | 8 => (s.setReg .q .r9 (s.regs.r8 + 24)).setRip (s.rip + 4)
  | 9 => (s.setReg .q .rax (s.regs.rdi + s.regs.r9)).setRip (s.rip + 4)
  | 10 => ((s.setFlags (Flags.add .q s.regs.r8 s.regs.rsi s.flags)).setReg .q .r8
      (s.regs.r8 + s.regs.rsi)).setRip (s.rip + 3)
  | 11 => store s (s.regs.rdi + 16) s.regs.r8 4
  | 12 => store s (s.regs.rax + s.regs.rsi + (-8)) 0 9
  | 13 => store s s.regs.rax s.regs.rsi 3
  | 14 => store s (s.regs.rax + 8) s.regs.r10 4
  | 15 => store s s.regs.rdx s.regs.r9 3
  | 16 => cleared s
  | 18 => (s.setReg .d .rax 1).setRip (s.rip + 5)
  | _ => (s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)

private theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

set_option maxHeartbeats 6000000 in
theorem instruction_effect (i : Fin 20) (s : Cpu) (running : s.ms = none)
    (returning : i.val = 17 ∨ i.val = 19 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step instructions[i.val] s = effect i s := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨
      i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try
    simp [instructions, sites, step, Cpu.stopped, running, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect, load, store, subtract, cleared, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, BitVec.mul_comm, BitVec.add_assoc]
  · simp [returning (.inl rfl), Cpu.setRip, Cpu.setReg, running]
  · simp [returning (.inr rfl), Cpu.setRip, Cpu.setReg, running]

end Libp2p.QEvent.X86_64
