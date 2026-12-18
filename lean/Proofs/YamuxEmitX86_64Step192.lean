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


theorem instructionEffect192 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[192]! s = effect 192 s := by
  change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}), 5⟩ s = _
  solveStep running

theorem instructionEffect193 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[193]! s = effect 193 s := by
  change step ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩ s = _
  solveStep running

theorem instructionEffect194 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[194]! s = effect 194 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩ s = _
  solveStep running

theorem instructionEffect195 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[195]! s = effect 195 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩ s = _
  solveStep running

theorem instructionEffect196 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[196]! s = effect 196 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rcx), 5⟩ s = _
  solveStep running

theorem instructionEffect197 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[197]! s = effect 197 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .r8), 5⟩ s = _
  solveStep running

theorem instructionEffect198 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[198]! s = effect 198 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rdi), 5⟩ s = _
  solveStep running

theorem instructionEffect199 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[199]! s = effect 199 s := by
  change step ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩ s = _
  solveStep running

theorem instructionEffect200 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[200]! s = effect 200 s := by
  change step ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩ s = _
  solveStep running

theorem instructionEffect201 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[201]! s = effect 201 s := by
  change step ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ s = _
  solveStep running

theorem instructionEffect202 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[202]! s = effect 202 s := by
  change step ⟨.lea .q .rcx {base := some .rsp, disp := 56}, 5⟩ s = _
  solveStep running

theorem instructionEffect203 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[203]! s = effect 203 s := by
  change step ⟨.lea .q .r8 {base := some .rsp, disp := 64}, 5⟩ s = _
  solveStep running

theorem instructionEffect204 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + 18446744073709550475#64) = true) :
    X86.step instructions[204]! s = effect 204 s := by
  have instr : instructions[204]! = ⟨.call (.rel (-1146#64)), 5⟩ := rfl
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

theorem instructionEffect205 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[205]! s = effect 205 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 80}), 5⟩ s = _
  solveStep running

theorem instructionEffect206 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[206]! s = effect 206 s := by
  change step ⟨.mov .q (.reg .r10) (.mem {base := some .rsp, disp := 64}), 5⟩ s = _
  solveStep running

theorem instructionEffect207 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[207]! s = effect 207 s := by
  change step ⟨.mov .q (.mem {base := some .rax}) (.reg .r10), 3⟩ s = _
  solveStep running


end Libp2p.YamuxEmit.X86_64
