import Proofs.CandidatesX86_64Effect

namespace Libp2p.Candidates.X86_64
open X86
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)

@[local simp] private theorem num80 : (80 : Fin 86).val = 80 := rfl
@[local simp] private theorem num81 : (81 : Fin 86).val = 81 := rfl
@[local simp] private theorem num82 : (82 : Fin 86).val = 82 := rfl
@[local simp] private theorem num83 : (83 : Fin 86).val = 83 := rfl
@[local simp] private theorem num84 : (84 : Fin 86).val = 84 := rfl
@[local simp] private theorem num85 : (85 : Fin 86).val = 85 := rfl

theorem instructionEffect80 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[80]! s = effect 80 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 8}), 4⟩ s = _
  solveCandidatesStep running

theorem instructionEffect81 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[81]! s = effect 81 s := by
  change step ⟨.bin .add .q (.reg .rsi) (.reg .rax), 3⟩ s = _
  solveCandidatesStep running

private theorem op82 : instructions[82]! = ⟨.jmp (.rel (-371)), 5⟩ := by decide +kernel
private theorem eff82 (s : Cpu) : effect 82 s = restart s := by simp [effect]

private theorem run82 (s : Cpu) (running : s.ms = none) :
    X86.step ⟨.jmp (.rel (-371)), 5⟩ s = restart s := by
  exact VarintGet.X86_64.jump_relative s (-371) 5 running

theorem instructionEffect82 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[82]! s = effect 82 s := by
  rw [op82,eff82]
  exact run82 s running

theorem instructionEffect83 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[83]! s = effect 83 s := by
  change step ⟨.mov .q (.mem {base := some .rdx}) (.reg .r9), 3⟩ s = _
  solveCandidatesStep running

theorem instructionEffect84 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[84]! s = effect 84 s := by
  change step ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ s = _
  solveCandidatesStep running

theorem instructionEffect85 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[85]! s = effect 85 s := by
  have instr : instructions[85]! = ⟨.ret, 1⟩ := rfl
  rw [instr]
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, load, store,  Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc, passed]
  all_goals try simp only [show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]


end Libp2p.Candidates.X86_64
