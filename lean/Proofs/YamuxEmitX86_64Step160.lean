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


theorem instructionEffect160 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[160]! s = effect 160 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rcx), 5⟩ s = _
  solveStep running

theorem instructionEffect161 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[161]! s = effect 161 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .r8), 5⟩ s = _
  solveStep running

theorem instructionEffect162 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[162]! s = effect 162 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rdi), 5⟩ s = _
  solveStep running

theorem instructionEffect163 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[163]! s = effect 163 s := by
  change step ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩ s = _
  solveStep running

theorem instructionEffect164 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[164]! s = effect 164 s := by
  change step ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩ s = _
  solveStep running

theorem instructionEffect165 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[165]! s = effect 165 s := by
  change step ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ s = _
  solveStep running

theorem instructionEffect166 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[166]! s = effect 166 s := by
  change step ⟨.lea .q .rcx {base := some .rsp, disp := 56}, 5⟩ s = _
  solveStep running

theorem instructionEffect167 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[167]! s = effect 167 s := by
  change step ⟨.lea .q .r8 {base := some .rsp, disp := 64}, 5⟩ s = _
  solveStep running

theorem instructionEffect168 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + 18446744073709550639#64) = true) :
    X86.step instructions[168]! s = effect 168 s := by
  have instr : instructions[168]! = ⟨.call (.rel (-982#64)), 5⟩ := rfl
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

theorem instructionEffect169 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[169]! s = effect 169 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 80}), 5⟩ s = _
  solveStep running

theorem instructionEffect170 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[170]! s = effect 170 s := by
  change step ⟨.mov .q (.reg .r10) (.mem {base := some .rsp, disp := 64}), 5⟩ s = _
  solveStep running

theorem instructionEffect171 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[171]! s = effect 171 s := by
  change step ⟨.mov .q (.mem {base := some .rax}) (.reg .r10), 3⟩ s = _
  solveStep running

theorem instructionEffect172 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[172]! s = effect 172 s := by
  change step ⟨.mov .d (.reg .r10) (.mem {base := some .rsp, disp := 72}), 5⟩ s = _
  solveStep running

theorem instructionEffect173 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[173]! s = effect 173 s := by
  change step ⟨.mov .d (.mem {base := some .rax, disp := 8}) (.reg .r10), 4⟩ s = _
  solveStep running

theorem instructionEffect174 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[174]! s = effect 174 s := by
  change step ⟨.bin .add .q (.reg .rax) (.imm 12), 4⟩ s = _
  solveStep running

theorem instructionEffect175 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[175]! s = effect 175 s := by
  change step ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp, disp := 16}), 5⟩ s = _
  solveStep running


end Libp2p.YamuxEmit.X86_64
