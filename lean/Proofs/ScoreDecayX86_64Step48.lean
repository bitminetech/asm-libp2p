import Proofs.ScoreDecayX86_64Effects

namespace Libp2p.ScoreDecay.X86_64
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
    Regs.get, effect, load, store,  zero, cmp, Cpu.push, Cpu.popValue, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc]
    <;> try simp only [widthMask, BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self, and_self, true_and]))


theorem instructionEffect48 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[48]! s = effect 48 s := by
  change step ⟨.bin .sub .q (.reg .rbx) (.imm 1), 4⟩ s = _
  solveStep running

private theorem jump49 : instructions[49]! = ⟨.jmp (.rel 18446744073709551462#64), 5⟩ := by
  simp only [instructions,sites,List.map_cons,List.map_nil]
  rfl

theorem backward49 (s : Cpu) (h : s.ms = none) :
    X86.step instructions[49]! s = s.setRipChecked (s.rip+5+18446744073709551462#64) := by
  rw [jump49]
  exact ShellAddress.X86_64.jump s 18446744073709551462#64 5 h

theorem instructionEffect49 (s : Cpu) (_running : s.ms = none) :
    X86.step instructions[49]! s = effect 49 s := by
  simp only [effect,fin49]

theorem instructionEffect50 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[50]! s = effect 50 s := by
  change step ⟨.lea .q .rdi {base := some .r9, disp := 128}, 7⟩ s = _
  solveStep running

theorem instructionEffect51 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[51]! s = effect 51 s := by
  change step ⟨.lea .q .rsi {base := some .r8, disp := 1032}, 7⟩ s = _
  solveStep running

theorem instructionEffect52 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[52]! s = effect 52 s := by
  change step ⟨.lea .q .rdx {base := some .r8, disp := 976}, 7⟩ s = _
  solveStep running

theorem instructionEffect53 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + 18446744073709551299#64) = true) :
    X86.step instructions[53]! s = effect 53 s := by
  have instr : instructions[53]! = ⟨.call (.rel (-322#64)), 5⟩ := rfl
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

theorem instructionEffect54 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[54]! s = effect 54 s := by
  change step ⟨.jmp (.rel (14)), 2⟩ s = _
  solveStep running

theorem instructionEffect55 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[55]! s = effect 55 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .r8, disp := 1352}), 7⟩ s = _
  solveStep running

theorem instructionEffect56 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[56]! s = effect 56 s := by
  change step ⟨.shift .shl .q (.reg .rax) (.imm8 6), 4⟩ s = _
  simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Regs.get, Flags.shiftCount, shift, effect, advanced]

theorem instructionEffect57 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[57]! s = effect 57 s := by
  change step ⟨.bin .add .q (.reg .rbp) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect58 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[58]! s = effect 58 s := by
  change step ⟨.bin .add .q (.reg .r9) (.imm 184), 7⟩ s = _
  solveStep running

theorem instructionEffect59 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[59]! s = effect 59 s := by
  change step ⟨.bin .sub .q (.reg .r10) (.imm 1), 4⟩ s = _
  solveStep running

private theorem jump60 : instructions[60]! = ⟨.jmp (.rel 18446744073709551362#64), 5⟩ := by
  simp only [instructions,sites,List.map_cons,List.map_nil]
  rfl

theorem backward60 (s : Cpu) (h : s.ms = none) :
    X86.step instructions[60]! s = s.setRipChecked (s.rip+5+18446744073709551362#64) := by
  rw [jump60]
  exact ShellAddress.X86_64.jump s 18446744073709551362#64 5 h

theorem instructionEffect60 (s : Cpu) (_running : s.ms = none) :
    X86.step instructions[60]! s = effect 60 s := by
  simp only [effect,fin60]

theorem instructionEffect61 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[61]! s = effect 61 s := by
  change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = _
  solveStep running

theorem instructionEffect62 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[62]! s = effect 62 s := by
  change step ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩ s = _
  solveStep running

theorem instructionEffect63 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[63]! s = effect 63 s := by
  change step ⟨.pop .q (.reg .rbp), 1⟩ s = _
  solveStep running

end Libp2p.ScoreDecay.X86_64
