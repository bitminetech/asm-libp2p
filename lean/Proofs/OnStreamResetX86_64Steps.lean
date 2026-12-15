import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.OnStreamResetX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.OnStreamReset.X86_64
open X86
set_option linter.unusedSimpArgs false

def resetDelta : Val := 313

def load (s : Cpu) (d : GPR) (p n : Val) : Cpu :=
  (s.setReg .q d (s.mem.readSize .q p)).setRip (s.rip + n)

def store (s : Cpu) (p v n : Val) : Cpu :=
  ({s with mem := s.mem.writeSize .q p v} : Cpu).setRip (s.rip + n)

def callEffect (callDelta : Val) (s : Cpu) : Cpu :=
  ({ s.setReg .q .rsp (s.regs.rsp - 8) with
    mem := s.mem.writeSize .q (s.regs.rsp - 8) (s.rip + 5) } : Cpu).setRip
    (s.rip + 5 + callDelta)

def effect (i : Fin 24) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q p 8 s.flags)).setReg .q .rsp (p - 8)).setRip (s.rip + 4)
  | 4 => OnStreamClose.X86_64.branch s .ae 67
  | 10 => OnStreamClose.X86_64.branch s .ne 40
  | 12 => OnStreamClose.X86_64.branch s .e 34
  | 14 => OnStreamClose.X86_64.branch s .ne 26
  | 17 => OnStreamClose.X86_64.branch s .e 12
  | 18 => store s p s.regs.r9 4
  | 19 => (s.setReg .q .rsi p).setRip (s.rip+3)
  | 20 => callEffect resetDelta s
  | 21 => OnStreamClose.X86_64.zero s .rax 2
  | 22 => ((s.setFlags (Flags.add .q p 8 s.flags)).setReg .q .rsp (p + 8)).setRip (s.rip+4)
  | 23 => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)
  | _ => OnStreamClose.X86_64.stepEffect s (i.val-1)

set_option maxRecDepth 1000000
set_option maxHeartbeats 1500000

private theorem widthMask : 18446744073709551615#64 = BitVec.allOnes 64 := by decide

local macro "solveStep " run:term : tactic => `(tactic| (have live := $run; simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, load, store, callEffect, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc]
    <;> try simp only [widthMask, BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self, and_self, true_and]))

theorem instructionEffect0 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[0]! s = effect 0 s := by
  have instr : instructions[0]! = ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect18 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[18]! s = effect 18 s := by
  have instr : instructions[18]! = ⟨.mov .q (.mem {base := some .rsp}) (.reg .r9), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect19 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[19]! s = effect 19 s := by
  have instr : instructions[19]! = ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect20 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + (5#64 + resetDelta)) = true) :
    X86.step instructions[20]! s = effect 20 s := by
  have instr : instructions[20]! = ⟨.call (.rel resetDelta), 5⟩ := rfl
  rw [instr]
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, load, store, callEffect, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc, passed]
  all_goals try simp only [show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]

theorem instructionEffect22 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[22]! s = effect 22 s := by
  have instr : instructions[22]! = ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect23 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[23]! s = effect 23 s := by
  have instr : instructions[23]! = ⟨.ret, 1⟩ := rfl
  rw [instr]
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, load, store, callEffect, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc, passed]
  all_goals try simp only [show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]

theorem instructionEffect (i : Fin 24) (s : Cpu) (running : s.ms = none)
    (call : i.val = 20 → canonical (s.rip + 5 + resetDelta) = true)
    (returning : i.val = 23 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  have alternatives : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact instructionEffect0 s running
  · exact OnStreamClose.X86_64.instruction_effect 0 s running
  · exact OnStreamClose.X86_64.instruction_effect 1 s running
  · exact OnStreamClose.X86_64.instruction_effect 2 s running
  · change step ⟨.jcc .ae 67, 2⟩ s = _
    rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl
  · exact OnStreamClose.X86_64.instruction_effect 4 s running
  · exact OnStreamClose.X86_64.instruction_effect 5 s running
  · exact OnStreamClose.X86_64.instruction_effect 6 s running
  · exact OnStreamClose.X86_64.instruction_effect 7 s running
  · exact OnStreamClose.X86_64.instruction_effect 8 s running
  · change step ⟨.jcc .ne 40, 2⟩ s = _
    rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl
  · exact OnStreamClose.X86_64.instruction_effect 10 s running
  · change step ⟨.jcc .e 34, 2⟩ s = _
    rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl
  · exact OnStreamClose.X86_64.instruction_effect 12 s running
  · change step ⟨.jcc .ne 26, 2⟩ s = _
    rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl
  · exact OnStreamClose.X86_64.instruction_effect 14 s running
  · exact OnStreamClose.X86_64.instruction_effect 15 s running
  · change step ⟨.jcc .e 12, 2⟩ s = _
    rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl
  · exact instructionEffect18 s running
  · exact instructionEffect19 s running
  · exact instructionEffect20 s running (by rw [← BitVec.add_assoc]; exact call rfl)
  · exact OnStreamClose.X86_64.instruction_effect 19 s running
  · exact instructionEffect22 s running
  · exact instructionEffect23 s running (returning rfl)

end Libp2p.OnStreamReset.X86_64
