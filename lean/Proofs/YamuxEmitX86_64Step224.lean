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


theorem instructionEffect224 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[224]! s = effect 224 s := by
  change step ⟨.pop .q (.reg .r15), 2⟩ s = _
  solveStep running

theorem instructionEffect225 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[225]! s = effect 225 s := by
  change step ⟨.pop .q (.reg .r14), 2⟩ s = _
  solveStep running

theorem instructionEffect226 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[226]! s = effect 226 s := by
  change step ⟨.pop .q (.reg .r13), 2⟩ s = _
  solveStep running

theorem instructionEffect227 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[227]! s = effect 227 s := by
  change step ⟨.pop .q (.reg .r12), 2⟩ s = _
  solveStep running

theorem instructionEffect228 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[228]! s = effect 228 s := by
  change step ⟨.pop .q (.reg .rbp), 1⟩ s = _
  solveStep running

theorem instructionEffect229 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[229]! s = effect 229 s := by
  change step ⟨.pop .q (.reg .rbx), 1⟩ s = _
  solveStep running

theorem instructionEffect230 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[230]! s = effect 230 s := by
  have instr : instructions[230]! = ⟨.ret, 1⟩ := rfl
  rw [instr]
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, effectWith, load, store,  Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc, passed]
  all_goals try simp only [show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]


end Libp2p.YamuxEmit.X86_64
