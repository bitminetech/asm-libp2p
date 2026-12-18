import Proofs.RandomBelowX86_64Fetch
import Proofs.RandomBelowNumber
import X86.Theorems

namespace Libp2p.RandomBelow.X86_64
open X86
open Crypto.X86_64 (platformState savedReg)
set_option maxRecDepth 30000
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

def shifted (s : Cpu) (r : GPR) (n : Nat) : Cpu :=
  let v := s.regs.get r
  let next := v >>> n
  { s with regs := s.regs.set r next
           flags := Flags.shiftFlags .shr .q v next n
             (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
             (s.oracle.bits (s.oracle.cursor + 2)) s.flags
           oracle := { s.oracle with cursor := s.oracle.cursor + 3 }
           rip := s.rip + 4 }

private theorem mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

def execute (d : Relocation) (j : Nat) (s : Cpu) := step (instructions d)[j]! s

theorem effect9 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 9 s = (s.setReg .q .r10 s.regs.rdx).setRip (s.rip + 3) := by
  change step ⟨.mov .q (.reg .r10) (.reg .rdx), 3⟩ s = _
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Regs.get, Value.trunc, Size.mask, mask,
    Flags.addResult, Flags.subResult]

theorem effect10 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 10 s = shifted s .r10 63 := by
  change step ⟨.shift .shr .q (.reg .r10) (.imm8 63), 4⟩ s = _
  rw [X86.step_shift_reg_nonzero .shr .q .r10 _ live (by decide)]
  simp [shifted, Cpu.getReg, Value.writeView, Value.trunc, Size.mask, Flags.shiftCount, mask]

theorem effect11 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 11 s = ((s.setFlags (Flags.add .q s.regs.rdx s.regs.rdx s.flags)).setReg .q .rdx (s.regs.rdx + s.regs.rdx)).setRip (s.rip + 3) := by
  change step ⟨.bin .add .q (.reg .rdx) (.reg .rdx), 3⟩ s = _
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Regs.get, Value.trunc, Size.mask, mask,
    Flags.addResult, Flags.subResult]

theorem effect12 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 12 s = ((s.setFlags (Flags.add .q s.regs.r8 s.regs.r8 s.flags)).setReg .q .r8 (s.regs.r8 + s.regs.r8)).setRip (s.rip + 3) := by
  change step ⟨.bin .add .q (.reg .r8) (.reg .r8), 3⟩ s = _
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Regs.get, Value.trunc, Size.mask, mask,
    Flags.addResult, Flags.subResult]

theorem effect13 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 13 s = ((s.setFlags (Flags.add .q s.regs.r8 s.regs.r10 s.flags)).setReg .q .r8 (s.regs.r8 + s.regs.r10)).setRip (s.rip + 3) := by
  change step ⟨.bin .add .q (.reg .r8) (.reg .r10), 3⟩ s = _
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Regs.get, Value.trunc, Size.mask, mask,
    Flags.addResult, Flags.subResult]

theorem effect14 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 14 s = (s.setReg .q .r10 s.regs.r8).setRip (s.rip + 3) := by
  change step ⟨.mov .q (.reg .r10) (.reg .r8), 3⟩ s = _
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Regs.get, Value.trunc, Size.mask, mask,
    Flags.addResult, Flags.subResult]

theorem effect15 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 15 s = ((s.setFlags (Flags.sub .q s.regs.r10 s.regs.rcx s.flags)).setReg .q .r10 (s.regs.r10 - s.regs.rcx)).setRip (s.rip + 3) := by
  change step ⟨.bin .sub .q (.reg .r10) (.reg .rcx), 3⟩ s = _
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Regs.get, Value.trunc, Size.mask, mask,
    Flags.addResult, Flags.subResult]

theorem effect16 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 16 s = (s.setReg .q .r8 (if Cc.eval .ae s.flags then s.regs.r10 else s.regs.r8)).setRip (s.rip + 4) := by
  change step ⟨.cmov .ae .q .r8 (.reg .r10), 4⟩ s = _
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Regs.get, Value.trunc, Size.mask, mask,
    Flags.addResult, Flags.subResult]

theorem effect17 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 17 s = ((s.setFlags (Flags.sub .q s.regs.r9 1 s.flags)).setReg .q .r9 (s.regs.r9 - 1)).setRip (s.rip + 4) := by
  change step ⟨.bin .sub .q (.reg .r9) (.imm 1), 4⟩ s = _
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Regs.get, Value.trunc, Size.mask, mask,
    Flags.addResult, Flags.subResult]

theorem effect18 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 18 s = if Cc.eval .ne s.flags then s.setRipChecked (s.rip + 2 + (-32)) else s.setRip (s.rip + 2) := by
  change step ⟨.jcc .ne (-32), 2⟩ s = _
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Regs.get, Value.trunc, Size.mask, mask,
    Flags.addResult, Flags.subResult]


end Libp2p.RandomBelow.X86_64
