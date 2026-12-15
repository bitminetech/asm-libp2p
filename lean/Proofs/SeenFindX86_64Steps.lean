import Models.SeenFindX86_64
import Proofs.ShellSizeX86_64Steps

namespace Libp2p.SeenFind.X86_64
open X86
set_option linter.unusedSimpArgs false

def callDelta : Val := -130

def load (s : Cpu) (d : GPR) (p n : Val) : Cpu :=
  (s.setReg .q d (s.mem.readSize .q p)).setRip (s.rip + n)

def store (s : Cpu) (p v n : Val) : Cpu :=
  ({s with mem := s.mem.writeSize .q p v} : Cpu).setRip (s.rip + n)

def callEffect (s : Cpu) : Cpu :=
  ({ s.setReg .q .rsp (s.regs.rsp - 8) with
    mem := s.mem.writeSize .q (s.regs.rsp - 8) (s.rip + 5) } : Cpu).setRip
    (s.rip + 5 + callDelta)

def effect (i : Fin 15) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q p 24 s.flags)).setReg .q .rsp (p - 24)).setRip (s.rip + 4)
  | 1 => store s p s.regs.rsi 4
  | 2 => store s (p + 8) s.regs.rdx 5
  | 3 => callEffect s
  | 4 => load s .rsi p 4
  | 5 => load s .rdx (p + 8) 5
  | 6 => load s .rcx s.regs.rdx 3
  | 7 => load s .r8 (s.regs.rsi + 24) 4
  | 8 => ShellSize.X86_64.multiplied s .r8 s.regs.r8 s.regs.rcx 4
  | 9 => ((s.setFlags (Flags.add .q s.regs.r8 (s.mem.readSize .q (s.regs.rsi + 16)) s.flags)).setReg .q .r8 (s.regs.r8 + s.mem.readSize .q (s.regs.rsi + 16))).setRip (s.rip + 4)
  | 10 => (s.setFlags (Flags.sub .q s.regs.rcx (-1) s.flags)).setRip (s.rip + 4)
  | 11 => (s.setReg .q .r8 (if Cc.eval .e s.flags then s.regs.rax else s.regs.r8)).setRip (s.rip + 4)
  | 12 => store s s.regs.rdx s.regs.r8 3
  | 13 => ((s.setFlags (Flags.add .q p 24 s.flags)).setReg .q .rsp (p + 24)).setRip (s.rip + 4)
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
    <;> simp only [widthMask, BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self, and_self, true_and]))

theorem instructionEffect0 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[0]! s = effect 0 s := by
  have instr : instructions[0]! = ⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect1 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[1]! s = effect 1 s := by
  have instr : instructions[1]! = ⟨.mov .q (.mem {base := some .rsp}) (.reg .rsi), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect2 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[2]! s = effect 2 s := by
  have instr : instructions[2]! = ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rdx), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect3 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + (5#64 + callDelta)) = true) :
    X86.step instructions[3]! s = effect 3 s := by
  have instr : instructions[3]! = ⟨.call (.rel callDelta), 5⟩ := rfl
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

theorem instructionEffect4 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[4]! s = effect 4 s := by
  have instr : instructions[4]! = ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp}), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect5 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[5]! s = effect 5 s := by
  have instr : instructions[5]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 8}), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect6 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[6]! s = effect 6 s := by
  have instr : instructions[6]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rdx}), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect7 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[7]! s = effect 7 s := by
  have instr : instructions[7]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 24}), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect8 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[8]! s = effect 8 s := by
  have instr : instructions[8]! = ⟨.imulr .q .r8 (.reg .rcx) none, 4⟩ := rfl
  rw [instr]
  change _ = (ShellSize.X86_64.multiplied s .r8 s.regs.r8 s.regs.rcx 4)
  simp [step, Cpu.stopped, running, Op.lockIllegal, Operand.locked,
    show imulrEncodable .q = true by decide, Cpu.readOperand, Cpu.readMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied]

theorem instructionEffect9 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[9]! s = effect 9 s := by
  have instr : instructions[9]! = ⟨.bin .add .q (.reg .r8) (.mem {base := some .rsi, disp := 16}), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect10 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[10]! s = effect 10 s := by
  have instr : instructions[10]! = ⟨.bin .cmp .q (.reg .rcx) (.imm (-1)), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect11 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[11]! s = effect 11 s := by
  have instr : instructions[11]! = ⟨.cmov .e .q .r8 (.reg .rax), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect12 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[12]! s = effect 12 s := by
  have instr : instructions[12]! = ⟨.mov .q (.mem {base := some .rdx}) (.reg .r8), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect13 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[13]! s = effect 13 s := by
  have instr : instructions[13]! = ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect14 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[14]! s = effect 14 s := by
  have instr : instructions[14]! = ⟨.ret, 1⟩ := rfl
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

theorem instructionEffect (i : Fin 15) (s : Cpu) (running : s.ms = none)
    (callable : i.val = 3 → canonical (s.rip + 5 + callDelta) = true)
    (returning : i.val = 14 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  have alternatives : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact instructionEffect0 s running
  · exact instructionEffect1 s running
  · exact instructionEffect2 s running
  · exact instructionEffect3 s running (by rw [← BitVec.add_assoc]; exact callable rfl)
  · exact instructionEffect4 s running
  · exact instructionEffect5 s running
  · exact instructionEffect6 s running
  · exact instructionEffect7 s running
  · exact instructionEffect8 s running
  · exact instructionEffect9 s running
  · exact instructionEffect10 s running
  · exact instructionEffect11 s running
  · exact instructionEffect12 s running
  · exact instructionEffect13 s running
  · exact instructionEffect14 s running (returning rfl)

end Libp2p.SeenFind.X86_64
