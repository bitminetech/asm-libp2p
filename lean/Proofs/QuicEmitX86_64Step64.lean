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


theorem instructionEffect64 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[64]! s = effect 64 s := by
  change step ⟨.jcc .e 300, 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect65 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[65]! s = effect 65 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 1288}), 7⟩ s = _
  solveStep running

theorem instructionEffect66 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[66]! s = effect 66 s := by
  change step ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rbp, disp := 360}), 7⟩ s = _
  solveStep running

theorem instructionEffect67 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[67]! s = effect 67 s := by
  change step ⟨.jcc .be 408, 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect68 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[68]! s = effect 68 s := by
  change step ⟨.mov .q (.reg .rdx) (.mem {base := some .r15, index := some .rcx, disp := 8}), 5⟩ s = _
  solveStep running

theorem instructionEffect69 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[69]! s = effect 69 s := by
  change step ⟨.bin .sub .q (.reg .rdx) (.mem {base := some .r15, index := some .rcx, disp := 16}), 5⟩ s = _
  solveStep running

theorem instructionEffect70 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[70]! s = effect 70 s := by
  change step ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩ s = _
  solveStep running

theorem instructionEffect71 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[71]! s = effect 71 s := by
  change step ⟨.cmov .a .q .rax (.reg .rdx), 4⟩ s = _
  solveStep running

theorem instructionEffect72 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[72]! s = effect 72 s := by
  change step ⟨.mov .d (.reg .rdx) (.imm 16384), 5⟩ s = _
  solveStep running

theorem instructionEffect73 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[73]! s = effect 73 s := by
  change step ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩ s = _
  solveStep running

theorem instructionEffect74 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[74]! s = effect 74 s := by
  change step ⟨.cmov .a .q .rax (.reg .rdx), 4⟩ s = _
  solveStep running

theorem instructionEffect75 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[75]! s = effect 75 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rax), 5⟩ s = _
  solveStep running

theorem instructionEffect76 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[76]! s = effect 76 s := by
  change step ⟨.mov .q (.reg .rdi) (.mem {base := some .r15, disp := 1504}), 7⟩ s = _
  solveStep running

theorem instructionEffect77 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[77]! s = effect 77 s := by
  change step ⟨.bin .add .q (.reg .rdi) (.reg .r15), 3⟩ s = _
  solveStep running

theorem instructionEffect78 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[78]! s = effect 78 s := by
  change step ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ s = _
  solveStep running

theorem instructionEffect79 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + 18446744073709519046#64) = true) :
    X86.step instructions[79]! s = effect 79 s := by
  have instr : instructions[79]! = ⟨.call (.rel (-32575#64)), 5⟩ := rfl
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
