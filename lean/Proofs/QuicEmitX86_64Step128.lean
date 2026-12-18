import Proofs.QuicEmitX86_64Effects
import Proofs.VarintGetX86_64Terminal

namespace Libp2p.QuicEmit.X86_64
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


theorem instructionEffect128 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[128]! s = effect 128 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 16}), 5⟩ s = _
  solveStep running

theorem instructionEffect129 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[129]! s = effect 129 s := by
  change step ⟨.bin .add .q (.mem {base := some .rbp, disp := 360}) (.reg .rax), 7⟩ s = _
  solveStep running

private theorem backOp : instructions[130]! = ⟨.jmp (.rel (-314)), 5⟩ := by decide +kernel

private theorem backEffect (back : Cpu → Cpu) (s : Cpu) : effectWith back 130 s = back s := rfl

private theorem jumpBack (s : Cpu) (running : s.ms = none) :
    X86.step ⟨.jmp (.rel (-314)), 5⟩ s = again s :=
  VarintGet.X86_64.jump_relative s (-314) 5 running

theorem instructionEffect130 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[130]! s = effect 130 s := by
  rw [backOp,effect,backEffect]
  exact jumpBack s running

theorem instructionEffect131 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[131]! s = effect 131 s := by
  change step ⟨.bin .test .q (.mem {base := some .rsp}) (.imm 8), 8⟩ s = _
  solveStep running

theorem instructionEffect132 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[132]! s = effect 132 s := by
  change step ⟨.jcc .e 98, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect133 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[133]! s = effect 133 s := by
  change step ⟨.bin .test .q (.mem {base := some .rsp}) (.imm 16), 8⟩ s = _
  solveStep running

theorem instructionEffect134 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[134]! s = effect 134 s := by
  change step ⟨.jcc .ne 88, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect135 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[135]! s = effect 135 s := by
  change step ⟨.mov .d (.reg .rdi) (.imm 5), 5⟩ s = _
  solveStep running

theorem instructionEffect136 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[136]! s = effect 136 s := by
  change step ⟨.mov .d (.reg .rsi) (.imm 24), 5⟩ s = _
  solveStep running

theorem instructionEffect137 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[137]! s = effect 137 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩ s = _
  solveStep running

theorem instructionEffect138 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[138]! s = effect 138 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rsi), 5⟩ s = _
  solveStep running

theorem instructionEffect139 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[139]! s = effect 139 s := by
  change step ⟨.mov .q (.reg .rdi) (.mem {base := some .r15, disp := 1504}), 7⟩ s = _
  solveStep running

theorem instructionEffect140 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[140]! s = effect 140 s := by
  change step ⟨.bin .add .q (.reg .rdi) (.reg .r15), 3⟩ s = _
  solveStep running

theorem instructionEffect141 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[141]! s = effect 141 s := by
  change step ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ s = _
  solveStep running

theorem instructionEffect142 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[142]! s = effect 142 s := by
  change step ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ s = _
  solveStep running

theorem instructionEffect143 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + 18446744073709518787#64) = true) :
    X86.step instructions[143]! s = effect 143 s := by
  have instr : instructions[143]! = ⟨.call (.rel (-32834#64)), 5⟩ := rfl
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


end Libp2p.QuicEmit.X86_64
