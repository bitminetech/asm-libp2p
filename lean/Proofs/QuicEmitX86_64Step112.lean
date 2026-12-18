import Proofs.QuicEmitX86_64Effects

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


theorem instructionEffect112 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[112]! s = effect 112 s := by
  change step ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ s = _
  solveStep running

theorem instructionEffect113 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[113]! s = effect 113 s := by
  change step ⟨.lea .q .rsi {base := some .r12, disp := 32}, 5⟩ s = _
  solveStep running

theorem instructionEffect114 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[114]! s = effect 114 s := by
  change step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩ s = _
  solveStep running

theorem instructionEffect115 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[115]! s = effect 115 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 88}), 4⟩ s = _
  solveStep running

theorem instructionEffect116 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[116]! s = effect 116 s := by
  change step ⟨.bin .sub .q (.reg .rdi) (.reg .r15), 3⟩ s = _
  solveStep running

theorem instructionEffect117 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[117]! s = effect 117 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩ s = _
  solveStep running

theorem instructionEffect118 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[118]! s = effect 118 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩ s = _
  solveStep running

theorem instructionEffect119 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[119]! s = effect 119 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩ s = _
  solveStep running

theorem instructionEffect120 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[120]! s = effect 120 s := by
  change step ⟨.mov .q (.reg .rdx) (.reg .rsi), 3⟩ s = _
  solveStep running

theorem instructionEffect121 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[121]! s = effect 121 s := by
  change step ⟨.bin .and .q (.reg .rsi) (.imm 7), 4⟩ s = _
  solveStep running

theorem instructionEffect122 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[122]! s = effect 122 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rsi), 5⟩ s = _
  solveStep running

theorem instructionEffect123 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[123]! s = effect 123 s := by
  change step ⟨.bin .and .q (.reg .rdx) (.imm (-8)), 4⟩ s = _
  solveStep running

theorem instructionEffect124 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[124]! s = effect 124 s := by
  change step ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩ s = _
  solveStep running

theorem instructionEffect125 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[125]! s = effect 125 s := by
  change step ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ s = _
  solveStep running

theorem instructionEffect126 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + 18446744073709480890#64) = true) :
    X86.step instructions[126]! s = effect 126 s := by
  have instr : instructions[126]! = ⟨.call (.rel (-70731#64)), 5⟩ := rfl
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

theorem instructionEffect127 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[127]! s = effect 127 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ s = _
  solveStep running


end Libp2p.QuicEmit.X86_64
