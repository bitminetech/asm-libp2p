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

theorem instructionEffect70 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[70]! s = effect 70 s := by
  change step ⟨.mov .q (.mem {base := some .r9}) (.imm 56), 7⟩ s = _
  solveStep running

theorem instructionEffect71 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[71]! s = effect 71 s := by
  change step ⟨.mov .q (.mem {base := some .r9, disp := 8}) (.imm 1), 8⟩ s = _
  solveStep running

theorem instructionEffect72 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[72]! s = effect 72 s := by
  change step ⟨.mov .q (.mem {base := some .r9, disp := 16}) (.reg .rcx), 4⟩ s = _
  solveStep running

theorem instructionEffect73 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[73]! s = effect 73 s := by
  change step ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩ s = _
  solveStep running

theorem instructionEffect74 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[74]! s = effect 74 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 24}), 4⟩ s = _
  solveStep running

theorem instructionEffect75 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[75]! s = effect 75 s := by
  change step ⟨.mov .q (.mem {base := some .r9, disp := 24}) (.reg .rax), 4⟩ s = _
  solveStep running

theorem instructionEffect76 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[76]! s = effect 76 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 32}), 4⟩ s = _
  solveStep running

theorem instructionEffect77 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[77]! s = effect 77 s := by
  change step ⟨.mov .q (.mem {base := some .r9, disp := 32}) (.reg .rax), 4⟩ s = _
  solveStep running

theorem instructionEffect78 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[78]! s = effect 78 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 40}), 4⟩ s = _
  solveStep running

theorem instructionEffect79 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[79]! s = effect 79 s := by
  change step ⟨.mov .q (.mem {base := some .r9, disp := 40}) (.reg .rax), 4⟩ s = _
  solveStep running

theorem instructionEffect80 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[80]! s = effect 80 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 48}), 4⟩ s = _
  solveStep running

theorem instructionEffect81 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[81]! s = effect 81 s := by
  change step ⟨.mov .q (.mem {base := some .r9, disp := 48}) (.reg .rax), 4⟩ s = _
  solveStep running


end Libp2p.OnDial.X86_64
