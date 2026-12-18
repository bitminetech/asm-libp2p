import Proofs.MplexEmitX86_64Effects

namespace Libp2p.MplexEmit.X86_64
open X86
open ShellSize.X86_64 (imul_low multiplied)
open Handle.X86_64 (shift)
open Slot.X86_64 (advanced)
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)


set_option maxRecDepth 100000
set_option maxHeartbeats 3500000
private theorem widthMask : 18446744073709551615#64 = BitVec.allOnes 64 := by decide

local macro "solveStep " run:term : tactic => `(tactic| (have live := $run; simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, effectWith, load, store,  zero, cmp, Cpu.push, Cpu.popValue, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc]
    <;> try simp only [widthMask, BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self, and_self, true_and]))


theorem instructionEffect32 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[32]! s = effect 32 s := by
  change step ⟨.jcc .e (69), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect33 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[33]! s = effect 33 s := by
  change step ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩ s = _
  solveStep running

theorem instructionEffect34 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[34]! s = effect 34 s := by
  change step ⟨.bin .sub .q (.reg .rcx) (.reg .r12), 3⟩ s = _
  solveStep running

theorem instructionEffect35 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[35]! s = effect 35 s := by
  change step ⟨.bin .cmp .q (.reg .rcx) (.imm 48), 4⟩ s = _
  solveStep running

theorem instructionEffect36 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[36]! s = effect 36 s := by
  change step ⟨.jcc .b (478), 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect37 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[37]! s = effect 37 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 0), 9⟩ s = _
  solveStep running

theorem instructionEffect38 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[38]! s = effect 38 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩ s = _
  solveStep running

theorem instructionEffect39 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[39]! s = effect 39 s := by
  change step ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩ s = _
  solveStep running

theorem instructionEffect40 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[40]! s = effect 40 s := by
  change step ⟨.mov .d (.reg .rcx) (.imm 10), 5⟩ s = _
  solveStep running

theorem instructionEffect41 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[41]! s = effect 41 s := by
  change step ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ s = _
  solveStep running

theorem instructionEffect42 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[42]! s = effect 42 s := by
  change step ⟨.muldiv .div .q (.reg .rcx), 3⟩ s = _
  solveStep running
  simp [ShellClock.X86_64.Linux.divStep, Cpu.setRip, Cpu.mdHi, Cpu.getReg, Regs.get, Value.trunc, Size.mask]
  simp only [widthMask,BitVec.and_allOnes]
  cases h : Value.divPairU .q s.regs.rdx s.regs.rax s.regs.rcx with
  | none => rfl
  | some pair => cases pair; rfl

theorem instructionEffect43 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[43]! s = effect 43 s := by
  change step ⟨.bin .add .d (.reg .rdx) (.imm 48), 3⟩ s = _
  solveStep running

theorem instructionEffect44 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[44]! s = effect 44 s := by
  change step ⟨.mov .b (.mem {base := some .rsp, index := some .r8, disp := 32}) (.reg .rdx), 5⟩ s = _
  solveStep running

theorem instructionEffect45 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[45]! s = effect 45 s := by
  change step ⟨.un .inc .q (.reg .r8), 3⟩ s = _
  solveStep running

theorem instructionEffect46 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[46]! s = effect 46 s := by
  change step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect47 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[47]! s = effect 47 s := by
  change step ⟨.jcc .ne (-21), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl


end Libp2p.MplexEmit.X86_64
