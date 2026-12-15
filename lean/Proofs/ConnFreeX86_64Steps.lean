import Proofs.VarintPutX86_64
import Models.ConnFreeX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.ConnFree.X86_64
open X86
set_option linter.unusedSimpArgs false

def heapDelta : Val := -26513

def load (s : Cpu) (d : GPR) (p n : Val) : Cpu :=
  (s.setReg .q d (s.mem.readSize .q p)).setRip (s.rip + n)

def store (s : Cpu) (p v n : Val) : Cpu :=
  ({s with mem := s.mem.writeSize .q p v} : Cpu).setRip (s.rip + n)

def callEffect (callDelta : Val) (s : Cpu) : Cpu :=
  ({ s.setReg .q .rsp (s.regs.rsp - 8) with
    mem := s.mem.writeSize .q (s.regs.rsp - 8) (s.rip + 5) } : Cpu).setRip
    (s.rip + 5 + callDelta)

def effect (i : Fin 14) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q p 8 s.flags)).setReg .q .rsp (p - 8)).setRip (s.rip + 4)
  | 1 => load s .rdx s.regs.rsi 3
  | 2 => ((s.setFlags (Flags.add .q s.regs.rdx s.regs.rdi s.flags)).setReg .q .rdx
      (s.regs.rdx+s.regs.rdi)).setRip (s.rip+3)
  | 3 => load s .rax (s.regs.rdx+128) 7
  | 4 => store s (s.regs.rdx+128) 0 11
  | 5 => ({s with mem := s.mem.writeSize .d (s.regs.rdx+4) 0} : Cpu).setRip (s.rip+7)
  | 6 => load s .rcx (s.regs.rdi+1584) 7
  | 7 => ((s.setFlags (Flags.sub .q s.regs.rcx 1 s.flags)).setReg .q .rcx
      (s.regs.rcx-1)).setRip (s.rip+4)
  | 8 => store s (s.regs.rdi+1584) s.regs.rcx 7
  | 9 => store s p s.regs.rax 4
  | 10 => (s.setReg .q .rsi p).setRip (s.rip+3)
  | 11 => callEffect heapDelta s
  | 12 => ((s.setFlags (Flags.add .q p 8 s.flags)).setReg .q .rsp (p + 8)).setRip (s.rip + 4)
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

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

theorem instructionEffect1 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[1]! s = effect 1 s := by
  have instr : instructions[1]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi}), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect2 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[2]! s = effect 2 s := by
  have instr : instructions[2]! = ⟨.bin .add .q (.reg .rdx) (.reg .rdi), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect3 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[3]! s = effect 3 s := by
  have instr : instructions[3]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 128}), 7⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect4 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[4]! s = effect 4 s := by
  have instr : instructions[4]! = ⟨.mov .q (.mem {base := some .rdx, disp := 128}) (.imm 0), 11⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect5 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[5]! s = effect 5 s := by
  have instr : instructions[5]! = ⟨.mov .d (.mem {base := some .rdx, disp := 4}) (.imm 0), 7⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect6 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[6]! s = effect 6 s := by
  have instr : instructions[6]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 1584}), 7⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect7 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[7]! s = effect 7 s := by
  have instr : instructions[7]! = ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect8 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[8]! s = effect 8 s := by
  have instr : instructions[8]! = ⟨.mov .q (.mem {base := some .rdi, disp := 1584}) (.reg .rcx), 7⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect9 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[9]! s = effect 9 s := by
  have instr : instructions[9]! = ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect10 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[10]! s = effect 10 s := by
  have instr : instructions[10]! = ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect11 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + (5#64 + heapDelta)) = true) :
    X86.step instructions[11]! s = effect 11 s := by
  have instr : instructions[11]! = ⟨.call (.rel heapDelta), 5⟩ := rfl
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

theorem instructionEffect12 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[12]! s = effect 12 s := by
  have instr : instructions[12]! = ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect13 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[13]! s = effect 13 s := by
  have instr : instructions[13]! = ⟨.ret, 1⟩ := rfl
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

theorem instructionEffect (i : Fin 14) (s : Cpu) (running : s.ms = none)
    (call : i.val = 11 → canonical (s.rip + 5 + heapDelta) = true)
    (returning : i.val = 13 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  have alternatives : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact instructionEffect0 s running
  · exact instructionEffect1 s running
  · exact instructionEffect2 s running
  · exact instructionEffect3 s running
  · exact instructionEffect4 s running
  · exact instructionEffect5 s running
  · exact instructionEffect6 s running
  · exact instructionEffect7 s running
  · exact instructionEffect8 s running
  · exact instructionEffect9 s running
  · exact instructionEffect10 s running
  · exact instructionEffect11 s running (by rw [← BitVec.add_assoc]; exact call rfl)
  · exact instructionEffect12 s running
  · exact instructionEffect13 s running (returning rfl)

end Libp2p.ConnFree.X86_64
