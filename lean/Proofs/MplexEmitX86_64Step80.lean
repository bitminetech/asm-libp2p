import Proofs.MplexEmitX86_64Effects

namespace Libp2p.MplexEmit.X86_64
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


theorem instructionEffect80 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[80]! s = effect 80 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rax), 5⟩ s = _
  solveStep running

theorem instructionEffect81 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[81]! s = effect 81 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.imm 0), 9⟩ s = _
  solveStep running

theorem instructionEffect82 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[82]! s = effect 82 s := by
  change step ⟨.jmp (.rel (41)), 2⟩ s = _
  solveStep running

theorem instructionEffect83 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[83]! s = effect 83 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩ s = _
  solveStep running

theorem instructionEffect84 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[84]! s = effect 84 s := by
  change step ⟨.bin .test .q (.reg .rax) (.imm 64), 6⟩ s = _
  solveStep running

theorem instructionEffect85 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[85]! s = effect 85 s := by
  change step ⟨.jcc .e (277), 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect86 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[86]! s = effect 86 s := by
  change step ⟨.bin .test .q (.reg .rax) (.imm 16), 6⟩ s = _
  solveStep running

theorem instructionEffect87 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[87]! s = effect 87 s := by
  change step ⟨.jcc .e (265), 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect88 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[88]! s = effect 88 s := by
  change step ⟨.bin .or .q (.mem {base := some .rsp}) (.imm 256), 8⟩ s = _
  solveStep running

theorem instructionEffect89 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[89]! s = effect 89 s := by
  change step ⟨.jmp (.rel (252)), 5⟩ s = _
  solveStep running

theorem instructionEffect90 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[90]! s = effect 90 s := by
  change step ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩ s = _
  solveStep running

theorem instructionEffect91 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[91]! s = effect 91 s := by
  change step ⟨.shift .shl .q (.reg .rsi) (.imm8 3), 4⟩ s = _
  solveStep running
  simp [shift,advanced,Cpu.setRip,Regs.get,running,show Flags.shiftCount .q 3#8 = 3 by decide]

theorem instructionEffect92 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[92]! s = effect 92 s := by
  change step ⟨.bin .or .q (.reg .rsi) (.mem {base := some .rsp, disp := 16}), 5⟩ s = _
  solveStep running

theorem instructionEffect93 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[93]! s = effect 93 s := by
  change step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 24}), 5⟩ s = _
  solveStep running

theorem instructionEffect94 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[94]! s = effect 94 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rsi), 5⟩ s = _
  solveStep running

theorem instructionEffect95 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[95]! s = effect 95 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rdx), 5⟩ s = _
  solveStep running


end Libp2p.MplexEmit.X86_64
