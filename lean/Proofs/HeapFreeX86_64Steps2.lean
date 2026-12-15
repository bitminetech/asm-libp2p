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


theorem instructionEffect34 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[34]! s = effect 34 s := by
  have instr : instructions[34]! = ⟨.bin .cmp .q (.reg .r11) (.reg .rdx), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect35 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[35]! s = effect 35 s := by
  have instr : instructions[35]! = ⟨.cmov .b .q .rdx (.reg .r11), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect36 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[36]! s = effect 36 s := by
  have instr : instructions[36]! = ⟨.bin .add .q (.reg .r10) (.reg .r10), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect37 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[37]! s = effect 37 s := by
  have instr : instructions[37]! = ⟨.bin .add .q (.reg .r9) (.imm 1), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect38 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[38]! s = effect 38 s := by
  have instr : instructions[38]! = ⟨.bin .add .q (.reg .r8) (.imm 8), 4⟩ := rfl
  rw [instr]
  solveStep running

private theorem jump39 (s : Cpu) (delta : Val) (running : s.ms = none) :
    step ⟨.jmp (.rel delta), 2⟩ s = effectWith delta 39 s :=
  ShellAddress.X86_64.jump s delta 2 running

theorem instructionEffect39 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[39]! s = effect 39 s := by
  have op : instructions[39]! = ⟨.jmp (.rel (-84)), 2⟩ := rfl
  exact (congrArg (fun op => step op s) op).trans (jump39 s (-84) running)

theorem instructionEffect40 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[40]! s = effect 40 s := by
  have instr : instructions[40]! = ⟨.mov .q (.reg .rax) (.mem {base := some .r8}), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect41 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[41]! s = effect 41 s := by
  have instr : instructions[41]! = ⟨.mov .q (.mem {base := some .rsi, index := some .rdx}) (.reg .r9), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect42 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[42]! s = effect 42 s := by
  have instr : instructions[42]! = ⟨.mov .q (.mem {base := some .rsi, index := some .rdx, disp := 8}) (.reg .rax), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect43 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[43]! s = effect 43 s := by
  have instr : instructions[43]! = ⟨.mov .q (.reg .rcx) (.imm (-1)), 7⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect44 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[44]! s = effect 44 s := by
  have instr : instructions[44]! = ⟨.mov .q (.mem {base := some .rsi, index := some .rdx, disp := 16}) (.reg .rcx), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect45 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[45]! s = effect 45 s := by
  have instr : instructions[45]! = ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect46 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[46]! s = effect 46 s := by
  have instr : instructions[46]! = ⟨.jcc .e 5, 2⟩ := rfl
  rw [instr]
  exact ShellSize.X86_64.conditional_branch _ _ _ _ running

theorem instructionEffect47 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[47]! s = effect 47 s := by
  have instr : instructions[47]! = ⟨.mov .q (.mem {base := some .rsi, index := some .rax, disp := 16}) (.reg .rdx), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect48 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[48]! s = effect 48 s := by
  have instr : instructions[48]! = ⟨.mov .q (.mem {base := some .r8}) (.reg .rdx), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect49 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[49]! s = effect 49 s := by
  have instr : instructions[49]! = ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect50 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[50]! s = effect 50 s := by
  have instr : instructions[50]! = ⟨.ret, 1⟩ := rfl
  rw [instr]
  solveStep running
  all_goals simp [passed,Cpu.setReg]

end Libp2p.HeapFree.X86_64
