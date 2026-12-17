import Proofs.OnDialX86_64Effects

namespace Libp2p.OnDial.X86_64
open X86
open ShellSize.X86_64 (imul_low multiplied)
open Handle.X86_64 (shift)
open Slot.X86_64 (advanced)
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 20000

private theorem widthMask : 18446744073709551615#64 = BitVec.allOnes 64 := by decide

local macro "solveStep " run:term : tactic => `(tactic| (have live := $run; simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, load, store,  zero, cmp, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc]
    <;> try simp only [widthMask, BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self, and_self, true_and]))

theorem instructionEffect49 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[49]! s = effect 49 s := by
  change step ⟨.movx .zero .d .b .r11 (.mem {base := some .rsi, index := some .rax, disp := 64}), 6⟩ s = _
  have trunc : ∀ x : BitVec 8, Value.trunc .b (x.setWidth 64) = x.setWidth 64 := by decide +kernel
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult,
    effect, Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte, Mem.readSize, Mem.readN, Size.bytes, trunc]

theorem instructionEffect50 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[50]! s = effect 50 s := by
  change step ⟨.mov .b (.mem {base := some .rcx, index := some .rax, disp := 80}) (.reg .r11), 5⟩ s = _
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult,
    effect, Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem shortJump (s : Cpu) (running : s.ms = none) :
    X86.step ⟨.jmp (.rel (-22)), 2⟩ s = s.setRipChecked (s.rip+2+(-22)) := by
  solveStep running

private theorem jumpOp : instructions[51]! = ⟨.jmp (.rel (-22)), 2⟩ := by decide +kernel

private theorem jumpEffect (s : Cpu) : effect 51 s = jump22 s := by
  simp only [effect]

theorem instructionEffect51 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[51]! s = effect 51 s := by
  rw [jumpOp,jumpEffect]
  rw [shortJump s running,jump22,show s.rip+2+(-22) = s.rip-20 by bv_omega]


end Libp2p.OnDial.X86_64
