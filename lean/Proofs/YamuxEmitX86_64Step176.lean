import Proofs.YamuxEmitX86_64Effects
import Proofs.VarintGetX86_64Terminal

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


theorem instructionEffect176 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[176]! s = effect 176 s := by
  change step ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect177 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[177]! s = effect 177 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 16}), 5⟩ s = _
  solveStep running

theorem instructionEffect178 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[178]! s = effect 178 s := by
  change step ⟨.bin .sub .q (.mem {base := some .rbp, disp := 64}) (.reg .rax), 4⟩ s = _
  solveStep running

private theorem backOp : instructions[179]! = ⟨.jmp (.rel (-244)), 5⟩ := by decide +kernel

private theorem backEffect (back : Cpu → Cpu) (s : Cpu) : effectWith back 179 s = back s := rfl

private theorem jumpBack (s : Cpu) (running : s.ms = none) :
    X86.step ⟨.jmp (.rel (-244)), 5⟩ s = again s :=
  VarintGet.X86_64.jump_relative s (-244) 5 running

theorem instructionEffect179 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[179]! s = effect 179 s := by
  rw [backOp,effect,backEffect]
  exact jumpBack s running

theorem instructionEffect180 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[180]! s = effect 180 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩ s = _
  solveStep running

theorem instructionEffect181 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[181]! s = effect 181 s := by
  change step ⟨.bin .test .q (.reg .rax) (.imm 8), 6⟩ s = _
  solveStep running

theorem instructionEffect182 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[182]! s = effect 182 s := by
  change step ⟨.jcc .e 134, 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect183 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[183]! s = effect 183 s := by
  change step ⟨.bin .test .q (.reg .rax) (.imm 16), 6⟩ s = _
  solveStep running

theorem instructionEffect184 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[184]! s = effect 184 s := by
  change step ⟨.jcc .ne 126, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect185 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[185]! s = effect 185 s := by
  change step ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩ s = _
  solveStep running

theorem instructionEffect186 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[186]! s = effect 186 s := by
  change step ⟨.bin .sub .q (.reg .rcx) (.reg .r12), 3⟩ s = _
  solveStep running

theorem instructionEffect187 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[187]! s = effect 187 s := by
  change step ⟨.bin .cmp .q (.reg .rcx) (.imm 12), 4⟩ s = _
  solveStep running

theorem instructionEffect188 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[188]! s = effect 188 s := by
  change step ⟨.jcc .b 132, 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect189 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[189]! s = effect 189 s := by
  change step ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩ s = _
  solveStep running

theorem instructionEffect190 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[190]! s = effect 190 s := by
  change step ⟨.mov .d (.reg .rsi) (.imm 1), 5⟩ s = _
  solveStep running

theorem instructionEffect191 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[191]! s = effect 191 s := by
  change step ⟨.mov .d (.reg .rdx) (.imm 4), 5⟩ s = _
  solveStep running


end Libp2p.YamuxEmit.X86_64
