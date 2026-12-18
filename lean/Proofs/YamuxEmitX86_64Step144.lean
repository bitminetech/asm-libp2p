import Proofs.YamuxEmitX86_64Effects

namespace Libp2p.YamuxEmit.X86_64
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


theorem instructionEffect144 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[144]! s = effect 144 s := by
  change step ⟨.mov .q (.reg .rdx) (.reg .rsi), 3⟩ s = _
  solveStep running

theorem instructionEffect145 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[145]! s = effect 145 s := by
  change step ⟨.bin .and .q (.reg .rsi) (.imm 7), 4⟩ s = _
  solveStep running

theorem instructionEffect146 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[146]! s = effect 146 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rsi), 5⟩ s = _
  solveStep running

theorem instructionEffect147 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[147]! s = effect 147 s := by
  change step ⟨.bin .and .q (.reg .rdx) (.imm (-8)), 4⟩ s = _
  solveStep running

theorem instructionEffect148 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[148]! s = effect 148 s := by
  change step ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩ s = _
  solveStep running

theorem instructionEffect149 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[149]! s = effect 149 s := by
  change step ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ s = _
  solveStep running

theorem instructionEffect150 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + 18446744073709550818#64) = true) :
    X86.step instructions[150]! s = effect 150 s := by
  have instr : instructions[150]! = ⟨.call (.rel (-803#64)), 5⟩ := rfl
  rw [instr]
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, effectWith,  load, store, callEffect, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc, passed]
  all_goals try simp only [show (18446741173709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]

theorem instructionEffect151 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[151]! s = effect 151 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ s = _
  solveStep running

theorem instructionEffect152 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[152]! s = effect 152 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rax), 5⟩ s = _
  solveStep running

theorem instructionEffect153 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[153]! s = effect 153 s := by
  change step ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect154 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[154]! s = effect 154 s := by
  change step ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩ s = _
  solveStep running

theorem instructionEffect155 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[155]! s = effect 155 s := by
  change step ⟨.mov .d (.reg .rsi) (.imm 0), 5⟩ s = _
  solveStep running

theorem instructionEffect156 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[156]! s = effect 156 s := by
  change step ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ s = _
  solveStep running

theorem instructionEffect157 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[157]! s = effect 157 s := by
  change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}), 5⟩ s = _
  solveStep running

theorem instructionEffect158 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[158]! s = effect 158 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩ s = _
  solveStep running

theorem instructionEffect159 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[159]! s = effect 159 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩ s = _
  solveStep running


end Libp2p.YamuxEmit.X86_64
