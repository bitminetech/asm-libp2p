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


theorem instructionEffect208 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[208]! s = effect 208 s := by
  change step ⟨.mov .d (.reg .r10) (.mem {base := some .rsp, disp := 72}), 5⟩ s = _
  solveStep running

theorem instructionEffect209 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[209]! s = effect 209 s := by
  change step ⟨.mov .d (.mem {base := some .rax, disp := 8}) (.reg .r10), 4⟩ s = _
  solveStep running

theorem instructionEffect210 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[210]! s = effect 210 s := by
  change step ⟨.bin .add .q (.reg .rax) (.imm 12), 4⟩ s = _
  solveStep running

theorem instructionEffect211 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[211]! s = effect 211 s := by
  change step ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect212 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[212]! s = effect 212 s := by
  change step ⟨.bin .or .q (.mem {base := some .rsp}) (.imm 16), 5⟩ s = _
  solveStep running

theorem instructionEffect213 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[213]! s = effect 213 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩ s = _
  solveStep running

theorem instructionEffect214 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[214]! s = effect 214 s := by
  change step ⟨.bin .and .q (.reg .rax) (.imm 80), 4⟩ s = _
  solveStep running

theorem instructionEffect215 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[215]! s = effect 215 s := by
  change step ⟨.bin .cmp .q (.reg .rax) (.imm 80), 4⟩ s = _
  solveStep running

theorem instructionEffect216 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[216]! s = effect 216 s := by
  change step ⟨.jcc .ne 8, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect217 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[217]! s = effect 217 s := by
  change step ⟨.bin .or .q (.mem {base := some .rsp}) (.imm 256), 8⟩ s = _
  solveStep running

theorem instructionEffect218 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[218]! s = effect 218 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩ s = _
  solveStep running

theorem instructionEffect219 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[219]! s = effect 219 s := by
  change step ⟨.mov .q (.mem {base := some .rbp, disp := 24}) (.reg .rax), 4⟩ s = _
  solveStep running

theorem instructionEffect220 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[220]! s = effect 220 s := by
  change step ⟨.bin .sub .q (.reg .r12) (.mem {base := some .rsp, disp := 24}), 5⟩ s = _
  solveStep running

theorem instructionEffect221 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[221]! s = effect 221 s := by
  change step ⟨.mov .q (.mem {base := some .r14}) (.reg .r12), 3⟩ s = _
  solveStep running

theorem instructionEffect222 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[222]! s = effect 222 s := by
  change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = _
  solveStep running

theorem instructionEffect223 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[223]! s = effect 223 s := by
  change step ⟨.bin .add .q (.reg .rsp) (.imm 104), 4⟩ s = _
  solveStep running


end Libp2p.YamuxEmit.X86_64
