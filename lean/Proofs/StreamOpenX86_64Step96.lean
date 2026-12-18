import Proofs.StreamOpenX86_64Effects

namespace Libp2p.StreamOpen.X86_64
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


theorem instructionEffect96 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[96]! s = effect 96 s := by
  change step ⟨.imulr .q .r9 (.reg .r10) none, 4⟩ s = _
  simp [step, Cpu.stopped, running, Op.lockIllegal, Operand.locked,
    show imulrEncodable .q = true by decide, Cpu.readOperand, Cpu.getReg,
    Regs.get, imul_low, multiplied, effect]

theorem instructionEffect97 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[97]! s = effect 97 s := by
  change step ⟨.bin .add .q (.reg .r11) (.reg .r9), 3⟩ s = _
  solveStep running

theorem instructionEffect98 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[98]! s = effect 98 s := by
  change step ⟨.bin .add .q (.reg .r11) (.imm 120), 4⟩ s = _
  solveStep running

theorem instructionEffect99 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[99]! s = effect 99 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.reg .r11), 5⟩ s = _
  solveStep running

theorem instructionEffect100 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[100]! s = effect 100 s := by
  change step ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩ s = _
  solveStep running

theorem instructionEffect101 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + 18446744073709550159#64) = true) :
    X86.step instructions[101]! s = effect 101 s := by
  have instr : instructions[101]! = ⟨.call (.rel (-1462#64)), 5⟩ := rfl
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

theorem instructionEffect102 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[102]! s = effect 102 s := by
  change step ⟨.jmp (.rel (19)), 2⟩ s = _
  solveStep running

theorem instructionEffect103 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[103]! s = effect 103 s := by
  change step ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩ s = _
  solveStep running

theorem instructionEffect104 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[104]! s = effect 104 s := by
  change step ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 40}), 5⟩ s = _
  solveStep running

theorem instructionEffect105 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[105]! s = effect 105 s := by
  change step ⟨.bin .add .q (.reg .rsi) (.imm 24), 4⟩ s = _
  solveStep running

theorem instructionEffect106 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + 18446744073709439834#64) = true) :
    X86.step instructions[106]! s = effect 106 s := by
  have instr : instructions[106]! = ⟨.call (.rel (-111787#64)), 5⟩ := rfl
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

theorem instructionEffect107 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[107]! s = effect 107 s := by
  change step ⟨.mov .q (.reg .rcx) (.imm 0), 7⟩ s = _
  solveStep running

theorem instructionEffect108 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[108]! s = effect 108 s := by
  change step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 48}), 5⟩ s = _
  solveStep running

theorem instructionEffect109 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[109]! s = effect 109 s := by
  change step ⟨.mov .q (.mem {base := some .rdx}) (.reg .rcx), 3⟩ s = _
  solveStep running

theorem instructionEffect110 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[110]! s = effect 110 s := by
  change step ⟨.mov .q (.reg .rax) (.imm 0), 7⟩ s = _
  solveStep running

theorem instructionEffect111 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[111]! s = effect 111 s := by
  change step ⟨.bin .add .q (.reg .rsp) (.imm 232), 7⟩ s = _
  solveStep running

end Libp2p.StreamOpen.X86_64
