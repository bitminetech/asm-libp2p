import X86.Theorems
import Requirements.EventRoomX86_64
import Proofs.ShellSizeX86_64Steps

namespace Libp2p.EventRoom.X86_64
open X86
open Libp2p.ShellSize.X86_64 (compare compare_immediate conditional_branch checked_branch
  mov_load mov_store mov_imm add_imm zero_reg32 return_step)

def shifted (s : Cpu) : Cpu :=
  { s with regs := s.regs.set .r8 (s.regs.get .r8 <<< (4 : Nat))
           flags := Flags.shiftFlags .shl .q (s.regs.get .r8) (s.regs.get .r8 <<< (4 : Nat)) 4
             (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
             (s.oracle.bits (s.oracle.cursor + 2)) s.flags
           oracle := { s.oracle with cursor := s.oracle.cursor + 3 }
           rip := s.rip + 4 }

def zero32 (s : Cpu) (r : GPR) (n : Val) : Cpu :=
  ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d r 0)
    |>.setRip (s.rip + n)

def branch (s : Cpu) (condition : Cc) (disp : Val) : Cpu :=
  s.setRip (s.rip + 2 + if condition.eval s.flags then disp else 0#64)

def effect (i : Fin 37) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => (s.setReg .q .rcx (s.mem.readSize .q (s.regs.rsi + 8))).setRip (s.rip + 4)
  | 1 => compare s .rcx 24 4
  | 2 => branch s .ne 40
  | 3 => (s.setReg .q .r9 (s.mem.readSize .q (s.regs.rdi + 1504))).setRip (s.rip + 7)
  | 4 => ((s.setFlags (Flags.add .q s.regs.r9 s.regs.rdi s.flags)).setReg .q .r9 (s.regs.r9 + s.regs.rdi)).setRip (s.rip + 3)
  | 5 => (s.setReg .q .r10 (s.mem.readSize .q (s.regs.r9 + 0))).setRip (s.rip + 3)
  | 6 => ((s.setFlags (Flags.sub .q s.regs.r10 24 s.flags)).setReg .q .r10 (s.regs.r10 - 24)).setRip (s.rip + 4)
  | 7 => ((s.setFlags (Flags.sub .q s.regs.r10 (s.mem.readSize .q (s.regs.r9 + 16)) s.flags)).setReg .q .r10 (s.regs.r10 - (s.mem.readSize .q (s.regs.r9 + 16)))).setRip (s.rip + 4)
  | 8 => zero32 s .r8 3
  | 9 => (s.setReg .q .rcx (-1)).setRip (s.rip + 7)
  | 10 => (s.setFlags (Flags.sub .q s.regs.r10 (s.mem.readSize .q (s.regs.rsi + 0)) s.flags)).setRip (s.rip + 3)
  | 11 => (s.setReg .q .r8 (if s.flags.cf then s.regs.rcx else s.regs.r8)).setRip (s.rip + 4)
  | 12 => s.setRip (s.rip + 80)
  | 13 => compare s .rcx 4 4
  | 14 => branch s .ne 14
  | 15 => (s.setReg .q .r8 (s.mem.readSize .q (s.regs.rsi + 24))).setRip (s.rip + 4)
  | 16 => shifted s
  | 17 => ((s.setFlags (Flags.add .q s.regs.r8 64 s.flags)).setReg .q .r8 (s.regs.r8 + 64)).setRip (s.rip + 4)
  | 18 => s.setRip (s.rip + 60)
  | 19 => compare s .rcx 21 4
  | 20 => branch s .ne 20
  | 21 => (s.setReg .q .r8 (s.mem.readSize .q (s.regs.rdi + 1336))).setRip (s.rip + 7)
  | 22 => shifted s
  | 23 => ((s.setFlags (Flags.add .q s.regs.r8 288 s.flags)).setReg .q .r8 (s.regs.r8 + 288)).setRip (s.rip + 7)
  | 24 => s.setRip (s.rip + 34)
  | 25 => compare s .rcx 6 4
  | 26 => branch s .e 20
  | 27 => compare s .rcx 3 4
  | 28 => branch s .e 14
  | 29 => compare s .rcx 8 4
  | 30 => branch s .e 8
  | 31 => (s.setReg .d .r8 1024).setRip (s.rip + 6)
  | 32 => s.setRip (s.rip + 8)
  | 33 => (s.setReg .d .r8 16384).setRip (s.rip + 6)
  | 34 => ({ s with mem := s.mem.writeSize .q (s.regs.rdx + 0) s.regs.r8 } : Cpu).setRip (s.rip + 3)
  | 35 => zero32 s .rax 2
  | _ => (s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)

def branchDest (i : Nat) : Option (Val) :=
  match i with
  | 2 => some 42
  | 12 => some 80
  | 14 => some 16
  | 18 => some 60
  | 20 => some 22
  | 24 => some 34
  | 26 => some 22
  | 28 => some 16
  | 30 => some 10
  | 32 => some 8
  | _ => none

private theorem branch_effect (s : Cpu) (c : Cc) (d : Val) (running : s.ms = none)
    (valid : canonical (s.rip + 2#64 + d) = true) :
    step ⟨.jcc c d, 2⟩ s = branch s c d := by
  rw [conditional_branch _ _ _ _ running, checked_branch _ _ valid]
  unfold branch
  split
  · rfl
  · rw [BitVec.add_zero]
    rfl

private theorem jump_effect (s : Cpu) (d : Val) (running : s.ms = none)
    (valid : canonical (s.rip + 2#64 + d) = true) :
    step ⟨.jmp (.rel d), 2⟩ s = s.setRip (s.rip + (2#64 + d)) := by
  rw [BitVec.add_assoc] at valid
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setRipChecked, valid, BitVec.add_assoc, Cpu.setRip]

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
theorem instruction_effect (i : Fin 37) (s : Cpu) (running : s.ms = none)
    (target : ∀ d, branchDest i.val = some d → canonical (s.rip + d) = true)
    (returning : i.val = 36 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step instructions[i.val] s = effect i s := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 := by omega
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mov_load s .rcx .rsi 8 4 running
  · exact compare_immediate s .rcx 24 4 running
  · apply branch_effect s .ne 40 running
    rw [BitVec.add_assoc]
    exact target 42 rfl
  · exact mov_load s .r9 .rdi 1504 7 running
  · simp [instructions, sites, effect, step, Cpu.stopped, Op.lockIllegal, running, Cpu.getReg, Cpu.readMem, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, Flags.addResult, Flags.subResult, Regs.get, Value.trunc, Size.mask, Cpu.setRip, BitVec.and_allOnes, mask]
  · exact mov_load s .r10 .r9 0 3 running
  · simp [instructions, sites, effect, step, Cpu.stopped, Op.lockIllegal, running, Cpu.getReg, Cpu.readMem, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, Flags.addResult, Flags.subResult, Regs.get, Value.trunc, Size.mask, Cpu.setRip, BitVec.and_allOnes, mask]
  · simp [instructions, sites, effect, step, Cpu.stopped, Op.lockIllegal, running, Cpu.getReg, Cpu.readMem, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, Flags.addResult, Flags.subResult, Regs.get, Value.trunc, Size.mask, Cpu.setRip, BitVec.and_allOnes, mask]
  · exact zero_reg32 s .r8 3 running
  · exact mov_imm s .q .rcx (-1) 7 running
  · simp [instructions, sites, effect, step, Cpu.stopped, Op.lockIllegal, running, Cpu.getReg, Cpu.readMem, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, Flags.addResult, Flags.subResult, Regs.get, Value.trunc, Size.mask, Cpu.setRip, BitVec.and_allOnes, mask]
  · by_cases cf : s.flags.cf = true <;> simp [instructions, sites, effect, step, Cpu.stopped, Op.lockIllegal, running, cf, Cc.eval, Cpu.readOperand, Cpu.getReg, Regs.get, Value.trunc, Size.mask, BitVec.and_allOnes, mask, Cpu.setRip]
  · apply jump_effect s 78 running
    rw [BitVec.add_assoc]
    exact target 80 rfl
  · exact compare_immediate s .rcx 4 4 running
  · apply branch_effect s .ne 14 running
    rw [BitVec.add_assoc]
    exact target 16 rfl
  · exact mov_load s .r8 .rsi 24 4 running
  · change step ⟨.shift .shl .q (.reg .r8) (.imm8 4), 4⟩ s = shifted s
    rw [X86.step_shift_reg_nonzero .shl .q .r8 4 (by exact running) (by decide)]
    simp [shifted, Cpu.getReg, Value.writeView, Value.trunc, Size.mask, Flags.shiftCount,
      Regs.get, Regs.set, mask]
  · exact add_imm s .r8 64 4 running
  · apply jump_effect s 58 running
    rw [BitVec.add_assoc]
    exact target 60 rfl
  · exact compare_immediate s .rcx 21 4 running
  · apply branch_effect s .ne 20 running
    rw [BitVec.add_assoc]
    exact target 22 rfl
  · exact mov_load s .r8 .rdi 1336 7 running
  · change step ⟨.shift .shl .q (.reg .r8) (.imm8 4), 4⟩ s = shifted s
    rw [X86.step_shift_reg_nonzero .shl .q .r8 4 (by exact running) (by decide)]
    simp [shifted, Cpu.getReg, Value.writeView, Value.trunc, Size.mask, Flags.shiftCount,
      Regs.get, Regs.set, mask]
  · exact add_imm s .r8 288 7 running
  · apply jump_effect s 32 running
    rw [BitVec.add_assoc]
    exact target 34 rfl
  · exact compare_immediate s .rcx 6 4 running
  · apply branch_effect s .e 20 running
    rw [BitVec.add_assoc]
    exact target 22 rfl
  · exact compare_immediate s .rcx 3 4 running
  · apply branch_effect s .e 14 running
    rw [BitVec.add_assoc]
    exact target 16 rfl
  · exact compare_immediate s .rcx 8 4 running
  · apply branch_effect s .e 8 running
    rw [BitVec.add_assoc]
    exact target 10 rfl
  · exact mov_imm s .d .r8 1024 6 running
  · apply jump_effect s 6 running
    rw [BitVec.add_assoc]
    exact target 8 rfl
  · exact mov_imm s .d .r8 16384 6 running
  · exact mov_store s .r8 .rdx 0 3 running
  · exact zero_reg32 s .rax 2 running
  · exact return_step s running (returning rfl)

end Libp2p.EventRoom.X86_64
