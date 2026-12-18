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


theorem instructionEffect112 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[112]! s = effect 112 s := by
  change step ⟨.un .inc .q (.reg .r12), 3⟩ s = _
  solveStep running

theorem instructionEffect113 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[113]! s = effect 113 s := by
  change step ⟨.un .dec .q (.reg .rcx), 3⟩ s = _
  solveStep running

theorem instructionEffect114 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[114]! s = effect 114 s := by
  change step ⟨.jcc .ne (-18), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect115 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[115]! s = effect 115 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 16}), 5⟩ s = _
  solveStep running

theorem instructionEffect116 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[116]! s = effect 116 s := by
  change step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect117 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[117]! s = effect 117 s := by
  change step ⟨.jcc .e (22), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect118 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[118]! s = effect 118 s := by
  change step ⟨.bin .cmp .q (.reg .rax) (.imm 3), 4⟩ s = _
  solveStep running

theorem instructionEffect119 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[119]! s = effect 119 s := by
  change step ⟨.jcc .b (51), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect120 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[120]! s = effect 120 s := by
  change step ⟨.bin .cmp .q (.reg .rax) (.imm 5), 4⟩ s = _
  solveStep running

theorem instructionEffect121 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[121]! s = effect 121 s := by
  change step ⟨.jcc .b (120), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect122 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[122]! s = effect 122 s := by
  change step ⟨.bin .or .q (.mem {base := some .rsp}) (.imm 256), 8⟩ s = _
  solveStep running

theorem instructionEffect123 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[123]! s = effect 123 s := by
  change step ⟨.jmp (.rel (120)), 2⟩ s = _
  solveStep running

theorem instructionEffect124 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[124]! s = effect 124 s := by
  change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 24}), 5⟩ s = _
  solveStep running

theorem instructionEffect125 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[125]! s = effect 125 s := by
  change step ⟨.un .dec .q (.reg .rcx), 3⟩ s = _
  solveStep running

theorem instructionEffect126 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[126]! s = effect 126 s := by
  change step ⟨.movx .zero .d .b .rdx (.mem {base := some .rsp, index := some .rcx, disp := 32}), 5⟩ s = _
  solveStep running

theorem instructionEffect127 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[127]! s = effect 127 s := by
  change step ⟨.mov .b (.mem {base := some .r12}) (.reg .rdx), 4⟩ s = _
  solveStep running


end Libp2p.MplexEmit.X86_64
