import X86.Theorems
import Requirements.QuicNeedX86_64
import Proofs.ShellSizeX86_64Steps

namespace Libp2p.QuicNeed.X86_64
open X86
open Libp2p.ShellSize.X86_64 (compare compare_immediate conditional_branch checked_branch
  mov_load mov_store mov_imm add_imm zero_reg32 return_step)

def shifted (s : Cpu) : Cpu :=
  { s with regs := s.regs.set .rax (s.regs.get .rax <<< (4 : Nat))
           flags := Flags.shiftFlags .shl .q (s.regs.get .rax) (s.regs.get .rax <<< (4 : Nat)) 4
             (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
             (s.oracle.bits (s.oracle.cursor + 2)) s.flags
           oracle := { s.oracle with cursor := s.oracle.cursor + 3 }
           rip := s.rip + 4 }

def zeroStatus (s : Cpu) : Cpu :=
  ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0)
    |>.setRip (s.rip + 2)

def branch (s : Cpu) (condition : Cc) (disp : Val) : Cpu :=
  s.setRip (s.rip + 2 + if condition.eval s.flags then disp else 0#64)

def effect (i : Fin 27) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => (s.setReg .q .rcx (kind s)).setRip (s.rip + 4)
  | 1 => compare s .rcx 1 4
  | 2 => branch s .ne 5
  | 3 => (s.setReg .q .rax (size s)).setRip (s.rip + 3)
  | 4 => s.setRip (s.rip + 62)
  | 5 => compare s .rcx 7 4
  | 6 => branch s .ne 14
  | 7 => (s.setReg .q .rax (s.mem.readSize .q (s.regs.rdi + 24))).setRip (s.rip + 4)
  | 8 => shifted s
  | 9 => ((s.setFlags (Flags.add .q s.regs.rax 64 s.flags)).setReg .q .rax (s.regs.rax + 64)).setRip (s.rip + 4)
  | 10 => s.setRip (s.rip + 42)
  | 11 => compare s .rcx 2 4
  | 12 => branch s .ne 4
  | 13 => zeroStatus s
  | 14 => s.setRip (s.rip + 32)
  | 15 => compare s .rcx 3 4
  | 16 => branch s .e 19
  | 17 => compare s .rcx 4 4
  | 18 => branch s .e 13
  | 19 => compare s .rcx 5 4
  | 20 => branch s .e 7
  | 21 => (s.setReg .d .rax 1024).setRip (s.rip + 5)
  | 22 => s.setRip (s.rip + 7)
  | 23 => (s.setReg .d .rax 16384).setRip (s.rip + 5)
  | 24 => ({ s with mem := s.mem.writeSize .q s.regs.rsi s.regs.rax } : Cpu).setRip (s.rip + 3)
  | 25 => zeroStatus s
  | _ => (s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)

def branchDest (i : Nat) : Option (Val) :=
  match i with
  | 2 => some 7
  | 4 => some 62
  | 6 => some 16
  | 10 => some 42
  | 12 => some 6
  | 14 => some 32
  | 16 => some 21
  | 18 => some 15
  | 20 => some 9
  | 22 => some 7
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
set_option maxHeartbeats 2500000 in
theorem instruction_effect (i : Fin 27) (s : Cpu) (running : s.ms = none)
    (target : ∀ d, branchDest i.val = some d → canonical (s.rip + d) = true)
    (returning : i.val = 26 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step instructions[i.val] s = effect i s := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mov_load s .rcx .rdi 8 4 running
  · exact compare_immediate s .rcx 1 4 running
  · apply branch_effect s .ne 5 running
    rw [BitVec.add_assoc]
    exact target 7 rfl
  · have loaded := mov_load s .rax .rdi 0#64 3 running
    rw [BitVec.add_zero] at loaded
    exact loaded
  · apply jump_effect s 60 running
    rw [BitVec.add_assoc]
    exact target 62 rfl
  · exact compare_immediate s .rcx 7 4 running
  · apply branch_effect s .ne 14 running
    rw [BitVec.add_assoc]
    exact target 16 rfl
  · exact mov_load s .rax .rdi 24 4 running
  · change step ⟨.shift .shl .q (.reg .rax) (.imm8 4), 4⟩ s = shifted s
    rw [X86.step_shift_reg_nonzero .shl .q .rax 4 (by exact running) (by decide)]
    have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
    simp [shifted, Cpu.getReg, Value.writeView, Value.trunc, Size.mask, Flags.shiftCount,
      Regs.get, Regs.set, mask]
  · exact add_imm s .rax 64 4 running
  · apply jump_effect s 40 running
    rw [BitVec.add_assoc]
    exact target 42 rfl
  · exact compare_immediate s .rcx 2 4 running
  · apply branch_effect s .ne 4 running
    rw [BitVec.add_assoc]
    exact target 6 rfl
  · exact zero_reg32 s .rax 2 running
  · apply jump_effect s 30 running
    rw [BitVec.add_assoc]
    exact target 32 rfl
  · exact compare_immediate s .rcx 3 4 running
  · apply branch_effect s .e 19 running
    rw [BitVec.add_assoc]
    exact target 21 rfl
  · exact compare_immediate s .rcx 4 4 running
  · apply branch_effect s .e 13 running
    rw [BitVec.add_assoc]
    exact target 15 rfl
  · exact compare_immediate s .rcx 5 4 running
  · apply branch_effect s .e 7 running
    rw [BitVec.add_assoc]
    exact target 9 rfl
  · exact mov_imm s .d .rax 1024 5 running
  · apply jump_effect s 5 running
    rw [BitVec.add_assoc]
    exact target 7 rfl
  · exact mov_imm s .d .rax 16384 5 running
  · have stored := mov_store s .rax .rsi 0#64 3 running
    rw [BitVec.add_zero] at stored
    exact stored
  · exact zero_reg32 s .rax 2 running
  · exact return_step s running (returning rfl)

end Libp2p.QuicNeed.X86_64
