import Proofs.VarintGetX86_64Terminal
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


theorem instructionEffect144 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[144]! s = effect 144 s := by
  change step ⟨.bin .and .q (.reg .rdx) (.imm (-8)), 4⟩ s = _
  solveStep running

theorem instructionEffect145 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[145]! s = effect 145 s := by
  change step ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩ s = _
  solveStep running

theorem instructionEffect146 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[146]! s = effect 146 s := by
  change step ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩ s = _
  solveStep running

theorem instructionEffect147 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + 18446744073709549875#64) = true) :
    X86.step instructions[147]! s = effect 147 s := by
  have instr : instructions[147]! = ⟨.call (.rel (-1746#64)), 5⟩ := rfl
  rw [instr]
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, effectWith,  load, store, callEffect, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc, passed]
  all_goals try simp only [show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]

theorem instructionEffect148 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[148]! s = effect 148 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 72}), 5⟩ s = _
  solveStep running

theorem instructionEffect149 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[149]! s = effect 149 s := by
  change step ⟨.bin .add .q (.reg .r12) (.reg .rax), 3⟩ s = _
  solveStep running

private theorem backOp150 : instructions[150]! = ⟨.jmp (.rel (-415)), 5⟩ := by decide +kernel

private theorem backEffect150 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 150 s = back (-415) s := rfl

private theorem jumpBack150 (s : Cpu) (running : s.ms = none) :
    X86.step ⟨.jmp (.rel (-415)), 5⟩ s = again (-415) s :=
  VarintGet.X86_64.jump_relative s (-415) 5 running

theorem instructionEffect150 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[150]! s = effect 150 s := by
  rw [backOp150,effect,backEffect150]
  exact jumpBack150 s running

theorem instructionEffect151 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[151]! s = effect 151 s := by
  change step ⟨.bin .or .q (.mem {base := some .rsp}) (.imm 16), 5⟩ s = _
  solveStep running

private theorem backOp152 : instructions[152]! = ⟨.jmp (.rel (-293)), 5⟩ := by decide +kernel

private theorem backEffect152 (back : Val → Cpu → Cpu) (s : Cpu) :
    effectWith back 152 s = back (-293) s := rfl

private theorem jumpBack152 (s : Cpu) (running : s.ms = none) :
    X86.step ⟨.jmp (.rel (-293)), 5⟩ s = again (-293) s :=
  VarintGet.X86_64.jump_relative s (-293) 5 running

theorem instructionEffect152 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[152]! s = effect 152 s := by
  rw [backOp152,effect,backEffect152]
  exact jumpBack152 s running

theorem instructionEffect153 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[153]! s = effect 153 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩ s = _
  solveStep running

theorem instructionEffect154 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[154]! s = effect 154 s := by
  change step ⟨.mov .q (.mem {base := some .rbp, disp := 24}) (.reg .rax), 4⟩ s = _
  solveStep running

theorem instructionEffect155 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[155]! s = effect 155 s := by
  change step ⟨.bin .sub .q (.reg .r12) (.reg .rbx), 3⟩ s = _
  solveStep running

theorem instructionEffect156 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[156]! s = effect 156 s := by
  change step ⟨.mov .q (.mem {base := some .r14}) (.reg .r12), 3⟩ s = _
  solveStep running

theorem instructionEffect157 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[157]! s = effect 157 s := by
  change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = _
  solveStep running

theorem instructionEffect158 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[158]! s = effect 158 s := by
  change step ⟨.bin .add .q (.reg .rsp) (.imm 152), 7⟩ s = _
  solveStep running

theorem instructionEffect159 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[159]! s = effect 159 s := by
  change step ⟨.pop .q (.reg .r15), 2⟩ s = _
  solveStep running


end Libp2p.MplexEmit.X86_64
