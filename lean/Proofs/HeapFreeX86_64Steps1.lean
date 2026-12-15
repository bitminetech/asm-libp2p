import Proofs.HeapFreeX86_64Effect

namespace Libp2p.HeapFree.X86_64
open X86
open McSent.X86_64 (shiftLeft shiftFromCL)
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false
private theorem widthMask : 18446744073709551615#64 = BitVec.allOnes 64 := by decide

local macro "solveStep " run:term : tactic => `(tactic| (have live := $run; simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, effectWith, cmp, load, store, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc, shiftLeft, shiftFromCL, Flags.shiftCount]
    <;> try simp only [widthMask, BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self, and_self, true_and]))


theorem instructionEffect17 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[17]! s = effect 17 s := by
  have instr : instructions[17]! = ⟨.mov .q (.reg .r11) (.reg .rdx), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect18 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[18]! s = effect 18 s := by
  have instr : instructions[18]! = ⟨.bin .xor .q (.reg .r11) (.reg .r10), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect19 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[19]! s = effect 19 s := by
  have instr : instructions[19]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, index := some .r11}), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect20 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[20]! s = effect 20 s := by
  have instr : instructions[20]! = ⟨.bin .cmp .q (.reg .rax) (.reg .r9), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect21 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[21]! s = effect 21 s := by
  have instr : instructions[21]! = ⟨.jcc .ne 64, 2⟩ := rfl
  rw [instr]
  exact ShellSize.X86_64.conditional_branch _ _ _ _ running

theorem instructionEffect22 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[22]! s = effect 22 s := by
  have instr : instructions[22]! = ⟨.mov .d (.reg .rax) (.reg .r9), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect23 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[23]! s = effect 23 s := by
  have instr : instructions[23]! = ⟨.mov .q (.mem {base := some .rsi, index := some .r11}) (.reg .rax), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect24 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[24]! s = effect 24 s := by
  have instr : instructions[24]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, index := some .r11, disp := 8}), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect25 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[25]! s = effect 25 s := by
  have instr : instructions[25]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, index := some .r11, disp := 16}), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect26 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[26]! s = effect 26 s := by
  have instr : instructions[26]! = ⟨.bin .cmp .q (.reg .rcx) (.imm (-1)), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect27 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[27]! s = effect 27 s := by
  have instr : instructions[27]! = ⟨.jcc .e 7, 2⟩ := rfl
  rw [instr]
  exact ShellSize.X86_64.conditional_branch _ _ _ _ running

theorem instructionEffect28 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[28]! s = effect 28 s := by
  have instr : instructions[28]! = ⟨.mov .q (.mem {base := some .rsi, index := some .rcx, disp := 8}) (.reg .rax), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect29 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[29]! s = effect 29 s := by
  have instr : instructions[29]! = ⟨.jmp (.rel 3), 2⟩ := rfl
  rw [instr]
  exact ShellAddress.X86_64.jump _ _ _ running

theorem instructionEffect30 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[30]! s = effect 30 s := by
  have instr : instructions[30]! = ⟨.mov .q (.mem {base := some .r8}) (.reg .rax), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect31 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[31]! s = effect 31 s := by
  have instr : instructions[31]! = ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect32 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[32]! s = effect 32 s := by
  have instr : instructions[32]! = ⟨.jcc .e 5, 2⟩ := rfl
  rw [instr]
  exact ShellSize.X86_64.conditional_branch _ _ _ _ running

theorem instructionEffect33 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[33]! s = effect 33 s := by
  have instr : instructions[33]! = ⟨.mov .q (.mem {base := some .rsi, index := some .rax, disp := 16}) (.reg .rcx), 5⟩ := rfl
  rw [instr]
  solveStep running

end Libp2p.HeapFree.X86_64
