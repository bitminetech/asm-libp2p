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


theorem instructionEffect80 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[80]! s = effect 80 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 136}) (.reg .r9), 8⟩ s = _
  solveStep running

theorem instructionEffect81 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[81]! s = effect 81 s := by
  change step ⟨.mov .q (.reg .r9) (.mem {base := some .rcx, disp := 104}), 4⟩ s = _
  solveStep running

theorem instructionEffect82 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[82]! s = effect 82 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 144}) (.reg .r9), 8⟩ s = _
  solveStep running

theorem instructionEffect83 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[83]! s = effect 83 s := by
  change step ⟨.mov .q (.reg .r9) (.mem {base := some .rcx}), 3⟩ s = _
  solveStep running

theorem instructionEffect84 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[84]! s = effect 84 s := by
  change step ⟨.shift .shl .q (.reg .r9) (.imm8 32), 4⟩ s = _
  simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Regs.get, Flags.shiftCount, shift, effect, advanced]

theorem instructionEffect85 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[85]! s = effect 85 s := by
  change step ⟨.shift .shr .q (.reg .r9) (.imm8 32), 4⟩ s = _
  simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Regs.get, Flags.shiftCount, shift, effect, advanced]

theorem instructionEffect86 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[86]! s = effect 86 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 152}) (.reg .r9), 8⟩ s = _
  solveStep running

theorem instructionEffect87 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[87]! s = effect 87 s := by
  change step ⟨.mov .q (.reg .r9) (.mem {base := some .rcx, disp := 112}), 4⟩ s = _
  solveStep running

theorem instructionEffect88 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[88]! s = effect 88 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 160}) (.reg .r9), 8⟩ s = _
  solveStep running

theorem instructionEffect89 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[89]! s = effect 89 s := by
  change step ⟨.mov .q (.reg .r10) (.imm (-1)), 7⟩ s = _
  solveStep running

theorem instructionEffect90 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[90]! s = effect 90 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 168}) (.reg .r10), 8⟩ s = _
  solveStep running

theorem instructionEffect91 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[91]! s = effect 91 s := by
  change step ⟨.mov .q (.reg .r11) (.imm 0), 7⟩ s = _
  solveStep running

theorem instructionEffect92 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[92]! s = effect 92 s := by
  change step ⟨.bin .cmp .q (.reg .r9) (.reg .r10), 3⟩ s = _
  solveStep running

theorem instructionEffect93 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[93]! s = effect 93 s := by
  change step ⟨.jcc .e 25, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect94 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[94]! s = effect 94 s := by
  change step ⟨.mov .q (.reg .r11) (.mem {base := some .rdi, disp := 1312}), 7⟩ s = _
  solveStep running

theorem instructionEffect95 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[95]! s = effect 95 s := by
  change step ⟨.mov .q (.reg .r10) (.imm 368), 7⟩ s = _
  solveStep running

end Libp2p.StreamOpen.X86_64
