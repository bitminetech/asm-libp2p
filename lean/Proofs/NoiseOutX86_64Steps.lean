import X86.Theorems
import Requirements.NoiseOutX86_64
import Proofs.ShellSizeX86_64Steps

namespace Libp2p.NoiseOut.X86_64
open X86
open Libp2p.ShellSize.X86_64 (conditional_branch checked_branch
  mov_load mov_store mov_imm add_reg zero_reg32 return_step)

def testFlags (s : Cpu) : Cpu :=
  (s.undefBit.2.setFlags (Flags.logic .q (flags s &&& 64) s.undefBit.1 s.flags)).setRip (s.rip + 8)

def subtract (s : Cpu) : Cpu :=
  ((s.setFlags (Flags.sub .q s.regs.rax s.regs.r8 s.flags)).setReg .q .rax
    (s.regs.rax - s.regs.r8)).setRip (s.rip + 3)

def compare (s : Cpu) : Cpu :=
  (s.setFlags (Flags.sub .q s.regs.rcx s.regs.rax s.flags)).setRip (s.rip + 3)

def branch (s : Cpu) (condition : Cc) (disp : Val) : Cpu :=
  s.setRip (s.rip + 2 + if condition.eval s.flags then disp else 0#64)

def effect (i : Nat) (s : Cpu) : Cpu :=
  match i with
  | 0 => (s.setReg .q .r8 (used s)).setRip (s.rip + 7)
  | 1 => (s.setReg .q .rcx (wanted s)).setRip (s.rip + 3)
  | 2 => (s.setReg .d .rax 768).setRip (s.rip + 5)
  | 3 => subtract s
  | 4 => compare s
  | 5 => branch s .a 33
  | 6 => ((s.setFlags (Flags.add .q s.regs.rcx s.regs.r8 s.flags)).setReg .q .rcx
      (s.regs.rcx + s.regs.r8)).setRip (s.rip + 3)
  | 7 => ({s with mem := s.mem.writeSize .q (s.regs.rdi + 152) s.regs.rcx} : Cpu).setRip (s.rip + 7)
  | 8 => testFlags s
  | 9 => branch s .ne 7
  | 10 => ({s with mem := s.mem.writeSize .q (s.regs.rdi + 1624) s.regs.rcx} : Cpu).setRip (s.rip + 7)
  | 11 => ({s with mem := s.mem.writeSize .q s.regs.rdx s.regs.r8} : Cpu).setRip (s.rip + 3)
  | 12 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0)
      |>.setRip (s.rip + 2)
  | 14 => (s.setReg .d .rax 1).setRip (s.rip + 5)
  | _ => (s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)

private theorem branch_effect (s : Cpu) (c : Cc) (d : Val) (running : s.ms = none)
    (valid : canonical (s.rip + 2#64 + d) = true) :
    step ⟨.jcc c d, 2⟩ s = branch s c d := by
  rw [conditional_branch _ _ _ _ running, checked_branch _ _ valid]
  unfold branch
  split
  · rfl
  · rw [BitVec.add_zero]
    rfl

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
theorem instruction_effect (i : Fin 16) (s : Cpu) (running : s.ms = none)
    (capacityBranch : i.val = 5 → canonical (s.rip + 2 + 33) = true)
    (transportBranch : i.val = 9 → canonical (s.rip + 2 + 7) = true)
    (returning : i.val = 13 ∨ i.val = 15 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step instructions[i.val] s = effect i.val s := by
  obtain ⟨i, bound⟩ := i
  have choice : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases choice with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mov_load s .r8 .rdi 152 7 running
  · simpa [effect, wanted, Regs.get] using mov_load s .rcx .rsi 0 3 running
  · exact mov_imm s .d .rax 768 5 running
  · change step ⟨.bin .sub .q (.reg .rax) (.reg .r8), 3⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Regs.get, Flags.subResult, Value.trunc_q, subtract, effect]
  · change step ⟨.bin .cmp .q (.reg .rcx) (.reg .rax), 3⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.getReg, Regs.get, compare, effect]
  · exact branch_effect _ _ _ running (capacityBranch rfl)
  · exact add_reg s .rcx .r8 3 running
  · exact mov_store s .rcx .rdi 152 7 running
  · change step ⟨.bin .test .q (.mem {base := some .rdi, disp := 8}) (.imm 64), 8⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.readMem, Ea.addr, Ea.offset, Regs.get, testFlags, flags, effect]
  · exact branch_effect _ _ _ running (transportBranch rfl)
  · exact mov_store s .rcx .rdi 1624 7 running
  · simpa [effect, Regs.get] using mov_store s .r8 .rdx 0 3 running
  · exact zero_reg32 s .rax 2 running
  · exact return_step s running (returning (.inl rfl))
  · exact mov_imm s .d .rax 1 5 running
  · exact return_step s running (returning (.inr rfl))

end Libp2p.NoiseOut.X86_64
