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


theorem instructionEffect128 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[128]! s = effect 128 s := by
  change step ⟨.jcc .e 392, 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect129 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[129]! s = effect 129 s := by
  change step ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩ s = _
  solveStep running

theorem instructionEffect130 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[130]! s = effect 130 s := by
  change step ⟨.bin .sub .q (.reg .rcx) (.reg .r12), 3⟩ s = _
  solveStep running

theorem instructionEffect131 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[131]! s = effect 131 s := by
  change step ⟨.bin .cmp .q (.reg .rcx) (.imm 13), 4⟩ s = _
  solveStep running

theorem instructionEffect132 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[132]! s = effect 132 s := by
  change step ⟨.jcc .b 376, 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect133 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[133]! s = effect 133 s := by
  change step ⟨.bin .sub .q (.reg .rcx) (.imm 12), 4⟩ s = _
  solveStep running

theorem instructionEffect134 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[134]! s = effect 134 s := by
  change step ⟨.mov .q (.reg .rdx) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect135 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[135]! s = effect 135 s := by
  change step ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩ s = _
  solveStep running

theorem instructionEffect136 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[136]! s = effect 136 s := by
  change step ⟨.cmov .a .q .rdx (.reg .rcx), 4⟩ s = _
  solveStep running
  split <;> simp [Cpu.setReg,Regs.set]

theorem instructionEffect137 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[137]! s = effect 137 s := by
  change step ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ s = _
  solveStep running

theorem instructionEffect138 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[138]! s = effect 138 s := by
  change step ⟨.lea .q .rsi {base := some .r12, disp := 12}, 5⟩ s = _
  solveStep running

theorem instructionEffect139 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[139]! s = effect 139 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 88}), 4⟩ s = _
  solveStep running

theorem instructionEffect140 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[140]! s = effect 140 s := by
  change step ⟨.bin .sub .q (.reg .rdi) (.reg .r15), 3⟩ s = _
  solveStep running

theorem instructionEffect141 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[141]! s = effect 141 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩ s = _
  solveStep running

theorem instructionEffect142 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[142]! s = effect 142 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩ s = _
  solveStep running

theorem instructionEffect143 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[143]! s = effect 143 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩ s = _
  solveStep running


end Libp2p.YamuxEmit.X86_64
