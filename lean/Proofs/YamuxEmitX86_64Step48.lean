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


theorem instructionEffect48 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[48]! s = effect 48 s := by
  change step ⟨.mov .d (.mem {base := some .rax, disp := 8}) (.reg .r10), 4⟩ s = _
  solveStep running

theorem instructionEffect49 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[49]! s = effect 49 s := by
  change step ⟨.bin .add .q (.reg .rax) (.imm 12), 4⟩ s = _
  solveStep running

theorem instructionEffect50 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[50]! s = effect 50 s := by
  change step ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect51 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[51]! s = effect 51 s := by
  change step ⟨.bin .or .q (.mem {base := some .rsp}) (.imm 256), 8⟩ s = _
  solveStep running

theorem instructionEffect52 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[52]! s = effect 52 s := by
  change step ⟨.jmp (.rel (745)), 5⟩ s = _
  solveStep running

theorem instructionEffect53 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[53]! s = effect 53 s := by
  change step ⟨.bin .test .q (.mem {base := some .rsp}) (.imm 6), 8⟩ s = _
  solveStep running

theorem instructionEffect54 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[54]! s = effect 54 s := by
  change step ⟨.jcc .e 167, 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect55 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[55]! s = effect 55 s := by
  change step ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩ s = _
  solveStep running

theorem instructionEffect56 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[56]! s = effect 56 s := by
  change step ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩ s = _
  solveStep running

theorem instructionEffect57 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[57]! s = effect 57 s := by
  change step ⟨.bin .cmp .q (.reg .rax) (.imm 12), 4⟩ s = _
  solveStep running

theorem instructionEffect58 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[58]! s = effect 58 s := by
  change step ⟨.jcc .b 715, 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect59 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[59]! s = effect 59 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩ s = _
  solveStep running

theorem instructionEffect60 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[60]! s = effect 60 s := by
  change step ⟨.mov .q (.reg .rdx) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect61 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[61]! s = effect 61 s := by
  change step ⟨.bin .and .q (.reg .rdx) (.imm 2), 4⟩ s = _
  solveStep running

theorem instructionEffect62 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[62]! s = effect 62 s := by
  change step ⟨.shift .shr .q (.reg .rdx) (.imm8 1), 3⟩ s = _
  solveStep running
  simp [shift,advanced,Cpu.setRip,Regs.get,running,show Flags.shiftCount .q 1#8 = 1 by decide]

theorem instructionEffect63 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[63]! s = effect 63 s := by
  change step ⟨.mov .d (.reg .rcx) (.imm 2), 5⟩ s = _
  solveStep running


end Libp2p.YamuxEmit.X86_64
