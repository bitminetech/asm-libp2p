import Requirements.OutDropX86_64

namespace Libp2p.OutDrop.X86_64

open X86


set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def load (s : Cpu) (d : GPR) (p n : Val) : Cpu :=
  (s.setReg .q d (s.mem.readSize .q p)).setRip (s.rip + n)

def store (s : Cpu) (p v n : Val) : Cpu :=
  ({s with mem := s.mem.writeSize .q p v} : Cpu).setRip (s.rip + n)

def callEffect (s : Cpu) : Cpu :=
  ({ s.setReg .q .rsp (s.regs.rsp - 8) with
    mem := s.mem.writeSize .q (s.regs.rsp - 8) (s.rip + 5) } : Cpu).setRip
    (s.rip + 5 + (-47987))

def logic (size : Size) (s : Cpu) (word : Val) : Cpu :=
  s.undefBit.2.setFlags (Flags.logic size word s.undefBit.1 s.flags)

def branch (s : Cpu) (cc : Cc) (delta : Val) : Cpu :=
  if Cc.eval cc s.flags then s.setRipChecked (s.rip + 2 + delta) else s.setRip (s.rip + 2)

def effect (i : Fin 29) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  let l := s.regs.r9
  let n := s.regs.r8
  match i.val with
  | 0 => load s .r8 s.regs.rdi 3
  | 1 => load s .r9 s.regs.rsi 3
  | 2 => (s.setFlags (Flags.sub .q l 768 s.flags)).setRip (s.rip + 7)
  | 3 => branch s .a 107
  | 4 => (s.setFlags (Flags.sub .q n l s.flags)).setRip (s.rip + 3)
  | 5 => branch s .a 102
  | 6 => ((s.setFlags (Flags.sub .q p 72 s.flags)).setReg .q .rsp (p - 72)).setRip (s.rip + 4)
  | 7 => ((s.setFlags (Flags.sub .q l n s.flags)).setReg .q .r9 (l - n)).setRip (s.rip + 3)
  | 8 => store s (p + 56) s.regs.rsi 5
  | 9 => store s (p + 64) l 5
  | 10 => store s p 1 8
  | 11 => store s (p + 8) 0 9
  | 12 => store s (p + 16) 768 9
  | 13 => store s (p + 24) n 5
  | 14 => store s (p + 32) 0 9
  | 15 => store s (p + 40) l 5
  | 16 => (s.setReg .q .rdx (s.regs.rsi + 8)).setRip (s.rip + 4)
  | 17 => (s.setReg .q .rsi (p + 48)).setRip (s.rip + 5)
  | 18 => (s.setReg .q .rdi p).setRip (s.rip + 3)
  | 19 => callEffect s
  | 20 => (logic .q s s.regs.rax).setRip (s.rip + 3)
  | 21 => branch s .ne 13
  | 22 => load s .r8 (p + 56) 5
  | 23 => load s .r9 (p + 64) 5
  | 24 => store s n l 3
  | 25 => ((s.setFlags (Flags.add .q p 72 s.flags)).setReg .q .rsp (p + 72)).setRip (s.rip + 4)
  | 27 => (s.setReg .d .rax 1).setRip (s.rip + 5)
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

set_option maxRecDepth 1000000
set_option maxHeartbeats 1500000

private theorem widthMask : 18446744073709551615#64 = BitVec.allOnes 64 := by decide

local macro "solveStep " run:term : tactic => `(tactic| (have live := $run; simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, load, store, logic, branch, callEffect, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc]
    <;> try simp only [widthMask, BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self, and_self, true_and]))

theorem instructionEffect0 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[0]! s = effect 0 s := by
  have instr : instructions[0]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rdi}), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect1 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[1]! s = effect 1 s := by
  have instr : instructions[1]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rsi}), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect2 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[2]! s = effect 2 s := by
  have instr : instructions[2]! = ⟨.bin .cmp .q (.reg .r9) (.imm 768), 7⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect3 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[3]! s = effect 3 s := by
  have instr : instructions[3]! = ⟨.jcc .a 107, 2⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect4 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[4]! s = effect 4 s := by
  have instr : instructions[4]! = ⟨.bin .cmp .q (.reg .r8) (.reg .r9), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect5 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[5]! s = effect 5 s := by
  have instr : instructions[5]! = ⟨.jcc .a 102, 2⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect6 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[6]! s = effect 6 s := by
  have instr : instructions[6]! = ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect7 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[7]! s = effect 7 s := by
  have instr : instructions[7]! = ⟨.bin .sub .q (.reg .r9) (.reg .r8), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect8 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[8]! s = effect 8 s := by
  have instr : instructions[8]! = ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rsi), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect9 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[9]! s = effect 9 s := by
  have instr : instructions[9]! = ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .r9), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect10 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[10]! s = effect 10 s := by
  have instr : instructions[10]! = ⟨.mov .q (.mem {base := some .rsp}) (.imm 1), 8⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect11 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[11]! s = effect 11 s := by
  have instr : instructions[11]! = ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 0), 9⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect12 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[12]! s = effect 12 s := by
  have instr : instructions[12]! = ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 768), 9⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect13 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[13]! s = effect 13 s := by
  have instr : instructions[13]! = ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .r8), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect14 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[14]! s = effect 14 s := by
  have instr : instructions[14]! = ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 0), 9⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect15 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[15]! s = effect 15 s := by
  have instr : instructions[15]! = ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .r9), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect16 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[16]! s = effect 16 s := by
  have instr : instructions[16]! = ⟨.lea .q .rdx {base := some .rsi, disp := 8}, 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect17 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[17]! s = effect 17 s := by
  have instr : instructions[17]! = ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect18 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[18]! s = effect 18 s := by
  have instr : instructions[18]! = ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect19 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + 5#64 + (-47987#64)) = true) :
    X86.step instructions[19]! s = effect 19 s := by
  have instr : instructions[19]! = ⟨.call (.rel (-47987)), 5⟩ := rfl
  rw [instr]
  try simp only [show (-47987#64) = 18446744073709503629#64 from rfl] at passed
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, load, store, logic, branch, callEffect, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    passed, Cpu.setReg, Value.writeView, Regs.set]
    <;> try simp only [widthMask, BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self, and_self, true_and]

theorem instructionEffect20 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[20]! s = effect 20 s := by
  have instr : instructions[20]! = ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect21 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[21]! s = effect 21 s := by
  have instr : instructions[21]! = ⟨.jcc .ne 13, 2⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect22 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[22]! s = effect 22 s := by
  have instr : instructions[22]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 56}), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect23 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[23]! s = effect 23 s := by
  have instr : instructions[23]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 64}), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect24 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[24]! s = effect 24 s := by
  have instr : instructions[24]! = ⟨.mov .q (.mem {base := some .r8}) (.reg .r9), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect25 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[25]! s = effect 25 s := by
  have instr : instructions[25]! = ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect26 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[26]! s = effect 26 s := by
  have instr : instructions[26]! = ⟨.ret, 1⟩ := rfl
  rw [instr]
  try simp only [show (-47987#64) = 18446744073709503629#64 from rfl] at passed
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, load, store, logic, branch, callEffect, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    passed, Cpu.setReg, Value.writeView, Regs.set]
    <;> try simp only [widthMask, BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self, and_self, true_and]

theorem instructionEffect27 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[27]! s = effect 27 s := by
  have instr : instructions[27]! = ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect28 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[28]! s = effect 28 s := by
  have instr : instructions[28]! = ⟨.ret, 1⟩ := rfl
  rw [instr]
  try simp only [show (-47987#64) = 18446744073709503629#64 from rfl] at passed
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, load, store, logic, branch, callEffect, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    passed, Cpu.setReg, Value.writeView, Regs.set]
    <;> try simp only [widthMask, BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self, and_self, true_and]

end Libp2p.OutDrop.X86_64
