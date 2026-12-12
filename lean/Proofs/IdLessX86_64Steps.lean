import Requirements.IdLessX86_64
import Proofs.ShellSizeX86_64Steps
import X86.Theorems

namespace Libp2p.IdLess.X86_64
open X86

set_option linter.unusedSimpArgs false

def cleared (s : Cpu) : Cpu :=
  ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip + 2)

def branch (s : Cpu) (cc : Cc) (delta : Val) : Cpu :=
  if Cc.eval cc s.flags then s.setRipChecked (s.rip + 2 + delta) else s.setRip (s.rip + 2)

private def increment (s : Cpu) (r : GPR) : Cpu :=
  ((s.setFlags (Flags.inc .q (s.regs.get r) s.flags)).setReg .q r (s.regs.get r + 1)).setRip (s.rip + 3)

def effect (i : Fin 25) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => (s.setReg .q .rsi (s.mem.readSize .q s.regs.rsi)).setRip (s.rip + 3)
  | 1 => (s.setReg .q .rcx (s.mem.readSize .q s.regs.rcx)).setRip (s.rip + 3)
  | 2 => (s.setReg .q .r10 s.regs.r8).setRip (s.rip + 3)
  | 3 => (s.setReg .q .r8 s.regs.rsi).setRip (s.rip + 3)
  | 4 => (s.setFlags (Flags.sub .q s.regs.r8 s.regs.rcx s.flags)).setRip (s.rip + 3)
  | 5 => (s.setReg .q .r8 (if Cc.eval .a s.flags then s.regs.rcx else s.regs.r8)).setRip (s.rip + 4)
  | 6 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.r8 s.undefBit.1 s.flags)).setRip (s.rip + 3)
  | 7 => branch s .e 25
  | 8 => (s.setReg .d .rax (Value.zext .b (s.mem.readSize .b s.regs.rdi))).setRip (s.rip + 3)
  | 9 => (s.setReg .d .r9 (Value.zext .b (s.mem.readSize .b s.regs.rdx))).setRip (s.rip + 4)
  | 10 => increment s .rdi
  | 11 => increment s .rdx
  | 12 => (s.setFlags (Flags.sub .d (Value.trunc .d s.regs.rax) (Value.trunc .d s.regs.r9) s.flags)).setRip (s.rip + 3)
  | 13 => branch s .b 16
  | 14 => branch s .a 10
  | 15 => ((s.setFlags (Flags.dec .q s.regs.r8 s.flags)).setReg .q .r8 (s.regs.r8 - 1)).setRip (s.rip + 3)
  | 16 => step backInstr s
  | 17 => (s.setFlags (Flags.sub .q s.regs.rsi s.regs.rcx s.flags)).setRip (s.rip + 3)
  | 18 => branch s .b 4
  | 19 | 23 => cleared s
  | 20 => s.setRipChecked (s.rip + 2 + 5)
  | 21 => (s.setReg .d .rax 1).setRip (s.rip + 5)
  | 22 => ({s with mem := s.mem.writeSize .q s.regs.r10 s.regs.rax} : Cpu).setRip (s.rip + 3)
  | _ => (s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)

private theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

set_option maxRecDepth 12000

macro "discharge_instruction" : tactic =>
  `(tactic| simp [instructions, sites, step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect, branch, increment, cleared, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec])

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

private theorem instruction_10 (s : Cpu) (running : s.ms = none) :
    step instructions[10] s = effect ⟨10, by decide⟩ s := by
  discharge_instruction

private theorem instruction_11 (s : Cpu) (running : s.ms = none) :
    step instructions[11] s = effect ⟨11, by decide⟩ s := by
  discharge_instruction

private theorem instruction_12 (s : Cpu) (running : s.ms = none) :
    step instructions[12] s = effect ⟨12, by decide⟩ s := by
  discharge_instruction

private theorem instruction_13 (s : Cpu) (running : s.ms = none) :
    step instructions[13] s = effect ⟨13, by decide⟩ s := by
  discharge_instruction

private theorem instruction_14 (s : Cpu) (running : s.ms = none) :
    step instructions[14] s = effect ⟨14, by decide⟩ s := by
  discharge_instruction

private theorem instruction_15 (s : Cpu) (running : s.ms = none) :
    step instructions[15] s = effect ⟨15, by decide⟩ s := by
  discharge_instruction

private theorem relative_jump (s : Cpu) (running : s.ms = none) (delta : Val) :
    step ⟨.jmp (.rel delta), 2⟩ s = s.setRipChecked (s.rip + 2 + delta) := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, Op.anyLocked]

theorem back_effect (s : Cpu) (running : s.ms = none) :
    effect 16 s = s.setRipChecked (s.rip + 2 + backJump) :=
  relative_jump s running backJump

private theorem instruction_16 (s : Cpu) :
    step instructions[16] s = effect ⟨16, by decide⟩ s := rfl

private theorem instruction_17 (s : Cpu) (running : s.ms = none) :
    step instructions[17] s = effect ⟨17, by decide⟩ s := by
  discharge_instruction

private theorem instruction_18 (s : Cpu) (running : s.ms = none) :
    step instructions[18] s = effect ⟨18, by decide⟩ s := by
  discharge_instruction

private theorem instruction_19 (s : Cpu) (running : s.ms = none) :
    step instructions[19] s = effect ⟨19, by decide⟩ s := by
  discharge_instruction

private theorem instruction_20 (s : Cpu) (running : s.ms = none) :
    step instructions[20] s = effect ⟨20, by decide⟩ s := by
  discharge_instruction

private theorem instruction_21 (s : Cpu) (running : s.ms = none) :
    step instructions[21] s = effect ⟨21, by decide⟩ s := by
  discharge_instruction

private theorem instruction_22 (s : Cpu) (running : s.ms = none) :
    step instructions[22] s = effect ⟨22, by decide⟩ s := by
  discharge_instruction

private theorem instruction_23 (s : Cpu) (running : s.ms = none) :
    step instructions[23] s = effect ⟨23, by decide⟩ s := by
  discharge_instruction

private theorem instruction_24 (s : Cpu) (running : s.ms = none)
    (returning : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step instructions[24] s = effect ⟨24, by decide⟩ s := by
  discharge_instruction
  simp [returning, Cpu.setRip, Cpu.setReg, running]

theorem instruction_effect (i : Fin 25) (s : Cpu) (running : s.ms = none)
    (returning : i.val = 24 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step instructions[i.val] s = effect i s := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact instruction_10 s running
  · exact instruction_11 s running
  · exact instruction_12 s running
  · exact instruction_13 s running
  · exact instruction_14 s running
  · exact instruction_15 s running
  · exact instruction_16 s
  · exact instruction_17 s running
  · exact instruction_18 s running
  · exact instruction_19 s running
  · exact instruction_20 s running
  · exact instruction_21 s running
  · exact instruction_22 s running
  · exact instruction_23 s running
  · exact instruction_24 s running (returning rfl)

end Libp2p.IdLess.X86_64
