import Requirements.HashX86_64
import Proofs.ShellSizeX86_64Steps
import X86.Theorems

namespace Libp2p.Hash.X86_64
open X86

set_option linter.unusedSimpArgs false

def cleared (s : Cpu) : Cpu :=
  ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip + 2)

def branch (s : Cpu) (cc : Cc) (delta : Val) : Cpu :=
  if Cc.eval cc s.flags then s.setRipChecked (s.rip + 2 + delta) else s.setRip (s.rip + 2)

private def increment (s : Cpu) (r : GPR) : Cpu :=
  ((s.setFlags (Flags.inc .q (s.regs.get r) s.flags)).setReg .q r (s.regs.get r + 1)).setRip (s.rip + 3)

def effect (i : Fin 14) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => (s.setReg .q .rsi (s.mem.readSize .q s.regs.rsi)).setRip (s.rip + 3)
  | 1 => (s.setReg .q .rax offsetBasis).setRip (s.rip + 10)
  | 2 => (s.setReg .q .r8 prime).setRip (s.rip + 10)
  | 3 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rsi s.undefBit.1 s.flags)).setRip (s.rip + 3)
  | 4 => branch s .e 18
  | 5 => (s.setReg .d .rcx (Value.zext .b (s.mem.readSize .b s.regs.rdi))).setRip (s.rip + 3)
  | 6 =>
    let value := s.regs.rax ^^^ s.regs.rcx
    let flags := Flags.logic .q value s.undefBit.1 s.flags
    ((s.undefBit.2.setFlags flags).setReg .q .rax value).setRip (s.rip + 3)
  | 7 => ShellSize.X86_64.multiplied s .rax s.regs.rax s.regs.r8 4
  | 8 => increment s .rdi
  | 9 => ((s.setFlags (Flags.dec .q s.regs.rsi s.flags)).setReg .q .rsi (s.regs.rsi - 1)).setRip (s.rip + 3)
  | 10 => step backInstr s
  | 11 => ({s with mem := s.mem.writeSize .q s.regs.rdx s.regs.rax} : Cpu).setRip (s.rip + 3)
  | 12 => cleared s
  | _ => (s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)

private theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

set_option maxRecDepth 12000

macro "discharge_instruction" : tactic =>
  `(tactic| simp [instructions, sites, step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect, branch, increment, cleared, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec, ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied])

private theorem instruction_0 (s : Cpu) (running : s.ms = none) :
    step instructions[0] s = effect ⟨0, by decide⟩ s := by
  discharge_instruction

private theorem instruction_1 (s : Cpu) (running : s.ms = none) :
    step instructions[1] s = effect ⟨1, by decide⟩ s := by
  discharge_instruction

private theorem instruction_2 (s : Cpu) (running : s.ms = none) :
    step instructions[2] s = effect ⟨2, by decide⟩ s := by
  discharge_instruction

private theorem instruction_3 (s : Cpu) (running : s.ms = none) :
    step instructions[3] s = effect ⟨3, by decide⟩ s := by
  discharge_instruction

private theorem instruction_4 (s : Cpu) (running : s.ms = none) :
    step instructions[4] s = effect ⟨4, by decide⟩ s := by
  discharge_instruction

private theorem instruction_5 (s : Cpu) (running : s.ms = none) :
    step instructions[5] s = effect ⟨5, by decide⟩ s := by
  discharge_instruction

private theorem instruction_6 (s : Cpu) (running : s.ms = none) :
    step instructions[6] s = effect ⟨6, by decide⟩ s := by
  discharge_instruction

private theorem instruction_7 (s : Cpu) (running : s.ms = none) :
    step instructions[7] s = effect ⟨7, by decide⟩ s := by
  discharge_instruction

private theorem instruction_8 (s : Cpu) (running : s.ms = none) :
    step instructions[8] s = effect ⟨8, by decide⟩ s := by
  discharge_instruction

private theorem instruction_9 (s : Cpu) (running : s.ms = none) :
    step instructions[9] s = effect ⟨9, by decide⟩ s := by
  discharge_instruction

private theorem relative_jump (s : Cpu) (running : s.ms = none) (delta : Val) :
    step ⟨.jmp (.rel delta), 2⟩ s = s.setRipChecked (s.rip + 2 + delta) := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, Op.anyLocked]

theorem back_effect (s : Cpu) (running : s.ms = none) :
    effect 10 s = s.setRipChecked (s.rip + 2 + backJump) :=
  relative_jump s running backJump

private theorem instruction_10 (s : Cpu) :
    step instructions[10] s = effect ⟨10, by decide⟩ s := rfl

private theorem instruction_11 (s : Cpu) (running : s.ms = none) :
    step instructions[11] s = effect ⟨11, by decide⟩ s := by
  discharge_instruction

private theorem instruction_12 (s : Cpu) (running : s.ms = none) :
    step instructions[12] s = effect ⟨12, by decide⟩ s := by
  discharge_instruction

private theorem instruction_13 (s : Cpu) (running : s.ms = none)
    (returning : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step instructions[13] s = effect ⟨13, by decide⟩ s := by
  discharge_instruction
  simp [returning, Cpu.setRip, Cpu.setReg, running]

theorem instruction_effect (i : Fin 14) (s : Cpu) (running : s.ms = none)
    (returning : i.val = 13 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step instructions[i.val] s = effect i s := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact instruction_0 s running
  · exact instruction_1 s running
  · exact instruction_2 s running
  · exact instruction_3 s running
  · exact instruction_4 s running
  · exact instruction_5 s running
  · exact instruction_6 s running
  · exact instruction_7 s running
  · exact instruction_8 s running
  · exact instruction_9 s running
  · exact instruction_10 s
  · exact instruction_11 s running
  · exact instruction_12 s running
  · exact instruction_13 s running (returning rfl)

end Libp2p.Hash.X86_64
