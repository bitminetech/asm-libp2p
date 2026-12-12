import X86.Theorems
import Models.QReasonX86_64
import Proofs.ShellSizeX86_64Steps

namespace Libp2p.QReason.X86_64

open X86
open Libp2p.ShellSize.X86_64 (multiplied imul_low mov_load mov_store mov_reg mov_imm add_reg zero_reg32 return_step)

def zeroStatus (s : Cpu) : Cpu :=
  ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0)
    |>.setRip (s.rip + 2)

def effect (i : Fin 14) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => (s.setReg .q .rdi (s.mem.readSize .q s.regs.rdi)).setRip (s.rip + 3)
  | 1 => (s.setReg .d .rax 2).setRip (s.rip + 5)
  | 2 => (s.setReg .d .rdx 3).setRip (s.rip + 5)
  | 3 => (s.setFlags (Flags.sub .q s.regs.rdi 6 s.flags)).setRip (s.rip + 4)
  | 4 | 7 | 10 => (s.setReg .q .rax (if s.flags.zf then s.regs.rdx else s.regs.rax)).setRip (s.rip + 4)
  | 5 => (s.setReg .d .rdx 4).setRip (s.rip + 5)
  | 6 => (s.setFlags (Flags.sub .q s.regs.rdi 8 s.flags)).setRip (s.rip + 4)
  | 8 => (s.setReg .d .rdx 1).setRip (s.rip + 5)
  | 9 => (s.setFlags (Flags.sub .q s.regs.rdi 4 s.flags)).setRip (s.rip + 4)
  | 11 => ({ s with mem := s.mem.writeSize .q s.regs.rsi s.regs.rax } : Cpu).setRip (s.rip + 3)
  | 12 => zeroStatus s
  | _ => (s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)

private theorem compare_effect (s : Cpu) (n : Val) (running : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rdi) (.imm n), 4⟩ s =
      (s.setFlags (Flags.sub .q s.regs.rdi n s.flags)).setRip (s.rip + 4) := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Regs.get]

private theorem select_effect (s : Cpu) (running : s.ms = none) :
    step ⟨.cmov .e .q .rax (.reg .rdx), 4⟩ s =
      (s.setReg .q .rax (if s.flags.zf then s.regs.rdx else s.regs.rax)).setRip (s.rip + 4) := by
  cases flag : s.flags.zf <;>
    simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.readOperand, Cpu.getReg, Regs.get, Cc.eval, flag]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3000000 in
theorem instruction_effect (i : Fin 14) (s : Cpu) (running : s.ms = none)
    (returning : i.val = 13 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step instructions[i.val] s = effect i s := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change step ⟨.mov .q (.reg .rdi) (.mem {base := some .rdi}), 3⟩ s =
      (s.setReg .q .rdi (s.mem.readSize .q s.regs.rdi)).setRip (s.rip + 3)
    rw [mov_load _ _ _ _ _ running]
    have addr : s.regs.get .rdi + (0 : Val) = s.regs.rdi := BitVec.add_zero _
    rw [addr]
    rfl
  · exact mov_imm s .d .rax 2 5 running
  · exact mov_imm s .d .rdx 3 5 running
  · exact compare_effect s 6 running
  · exact select_effect s running
  · exact mov_imm s .d .rdx 4 5 running
  · exact compare_effect s 8 running
  · exact select_effect s running
  · exact mov_imm s .d .rdx 1 5 running
  · exact compare_effect s 4 running
  · exact select_effect s running
  · change step ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩ s =
      ({ s with mem := s.mem.writeSize .q s.regs.rsi s.regs.rax } : Cpu).setRip (s.rip + 3)
    rw [mov_store _ _ _ _ _ running]
    have addr : s.regs.get .rsi + (0 : Val) = s.regs.rsi := BitVec.add_zero _
    rw [addr]
    rfl
  · exact zero_reg32 s .rax 2 running
  · exact return_step s running (returning rfl)

end Libp2p.QReason.X86_64
