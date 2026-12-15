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


theorem instructionEffect0 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[0]! s = effect 0 s := by
  have instr : instructions[0]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi}), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect1 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[1]! s = effect 1 s := by
  have instr : instructions[1]! = ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect2 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[2]! s = effect 2 s := by
  have instr : instructions[2]! = ⟨.jcc .e 186, 6⟩ := rfl
  rw [instr]
  exact ShellSize.X86_64.conditional_branch _ _ _ _ running

theorem instructionEffect3 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[3]! s = effect 3 s := by
  have instr : instructions[3]! = ⟨.mov .q (.reg .rsi) (.mem {base := some .rdi, disp := 1464}), 7⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect4 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[4]! s = effect 4 s := by
  have instr : instructions[4]! = ⟨.bin .sub .q (.reg .rdx) (.reg .rsi), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect5 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[5]! s = effect 5 s := by
  have instr : instructions[5]! = ⟨.bin .sub .q (.reg .rdx) (.imm 16), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect6 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[6]! s = effect 6 s := by
  have instr : instructions[6]! = ⟨.bin .add .q (.reg .rsi) (.reg .rdi), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect7 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[7]! s = effect 7 s := by
  have instr : instructions[7]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, index := some .rdx}), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect8 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[8]! s = effect 8 s := by
  have instr : instructions[8]! = ⟨.mov .d (.reg .r10) (.imm 1), 6⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect9 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[9]! s = effect 9 s := by
  have instr : instructions[9]! = ⟨.shift .shl .q (.reg .r10) .cl, 3⟩ := rfl
  rw [instr]
  solveStep running

  all_goals split <;> simp_all [Cpu.setReg]

theorem instructionEffect10 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[10]! s = effect 10 s := by
  have instr : instructions[10]! = ⟨.bin .sub .q (.mem {base := some .rdi, disp := 1976}) (.reg .r10), 7⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect11 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[11]! s = effect 11 s := by
  have instr : instructions[11]! = ⟨.lea .q .r8 {base := some .rdi, index := some .rcx, scale := .s8, disp := 1592}, 8⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect12 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[12]! s = effect 12 s := by
  have instr : instructions[12]! = ⟨.mov .q (.reg .r9) (.imm 4294967296), 10⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect13 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[13]! s = effect 13 s := by
  have instr : instructions[13]! = ⟨.bin .add .q (.reg .r9) (.reg .rcx), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect14 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[14]! s = effect 14 s := by
  have instr : instructions[14]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rdi, disp := 1472}), 7⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect15 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[15]! s = effect 15 s := by
  have instr : instructions[15]! = ⟨.bin .cmp .q (.reg .r10) (.reg .rdi), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect16 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[16]! s = effect 16 s := by
  have instr : instructions[16]! = ⟨.jcc .e 79, 2⟩ := rfl
  rw [instr]
  exact ShellSize.X86_64.conditional_branch _ _ _ _ running

end Libp2p.HeapFree.X86_64
