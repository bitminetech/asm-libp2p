import Proofs.QOpenedX86_64Effects

namespace Libp2p.QOpened.X86_64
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
    Regs.get, effect, load, store,  zero, cmp, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc]
    <;> try simp only [widthMask, BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self, and_self, true_and]))


theorem instructionEffect80 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + 18446744073709549276#64) = true) :
    X86.step instructions[80]! s = effect 80 s := by
  have instr : instructions[80]! = ⟨.call (.rel (-2345#64)), 5⟩ := rfl
  rw [instr]
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect,  load, store, callEffect, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc, passed]
  all_goals try simp only [show (18446741173709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]

theorem instructionEffect81 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[81]! s = effect 81 s := by
  change step ⟨.jmp (.rel (15)), 2⟩ s = _
  solveStep running

theorem instructionEffect82 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[82]! s = effect 82 s := by
  change step ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩ s = _
  solveStep running

theorem instructionEffect83 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[83]! s = effect 83 s := by
  change step ⟨.lea .q .rsi {base := some .rsp, disp := 56}, 5⟩ s = _
  solveStep running

theorem instructionEffect84 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + 18446744073709549787#64) = true) :
    X86.step instructions[84]! s = effect 84 s := by
  have instr : instructions[84]! = ⟨.call (.rel (-1834#64)), 5⟩ := rfl
  rw [instr]
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect,  load, store, callEffect, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc, passed]
  all_goals try simp only [show (18446741173709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]

theorem instructionEffect85 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[85]! s = effect 85 s := by
  change step ⟨.mov .q (.reg .rax) (.imm 0), 7⟩ s = _
  solveStep running

theorem instructionEffect86 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[86]! s = effect 86 s := by
  change step ⟨.bin .add .q (.reg .rsp) (.imm 152), 7⟩ s = _
  solveStep running

theorem instructionEffect87 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[87]! s = effect 87 s := by
  have instr : instructions[87]! = ⟨.ret, 1⟩ := rfl
  rw [instr]
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, load, store,  Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc, passed]
  all_goals try simp only [show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]

end Libp2p.QOpened.X86_64
