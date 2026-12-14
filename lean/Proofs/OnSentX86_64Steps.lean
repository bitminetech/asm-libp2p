import Requirements.OnSentX86_64

namespace Libp2p.OnSent.X86_64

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
    (s.rip + 5 + (-27596))

def logic (size : Size) (s : Cpu) (word : Val) : Cpu :=
  s.undefBit.2.setFlags (Flags.logic size word s.undefBit.1 s.flags)

def branch (s : Cpu) (cc : Cc) (delta : Val) : Cpu :=
  if Cc.eval cc s.flags then s.setRipChecked (s.rip + 2 + delta) else s.setRip (s.rip + 2)

def effect (i : Fin 22) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  let a := s.regs.rax

  let old := s.regs.rcx
  let count := s.regs.rdx
  let root := s.mem.readSize .q (p + 32)
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q p 56 s.flags)).setReg .q .rsp (p - 56)).setRip (s.rip + 4)
  | 1 => store s (p + 32) s.regs.rdi 5
  | 2 => store s (p + 40) s.regs.rsi 5
  | 3 => (s.setReg .q .rsi (s.regs.rsi + 16)).setRip (s.rip + 4)
  | 4 => (s.setReg .q .rdx (p + 48)).setRip (s.rip + 5)
  | 5 => callEffect s
  | 6 => load s .rax (p + 48) 5
  | 7 => (logic .q s a).setRip (s.rip + 3)
  | 8 => branch s .e 42
  | 9 => ((s.setFlags (Flags.add .q a root s.flags)).setReg .q .rax (a + root)).setRip (s.rip + 5)
  | 10 => load s .rsi (p + 40) 5
  | 11 => load s .rcx (a + 144) 7
  | 12 => load s .rdx (s.regs.rsi + 24) 4
  | 13 => (s.setFlags (Flags.sub .q count old s.flags)).setRip (s.rip + 3)
  | 14 => (s.setReg .q .rdx (if Cc.a.eval s.flags then old else count)).setRip (s.rip + 4)
  | 15 => ((s.setFlags (Flags.sub .q old count s.flags)).setReg .q .rcx (old - count)).setRip (s.rip + 3)
  | 16 => store s (a + 144) old 7
  | 17 => ((logic .d s 0).setReg .d .rax 0).setRip (s.rip + 2)
  | 18 => s.setRipChecked (s.rip + 2 + 5)
  | 19 => (s.setReg .d .rax 2).setRip (s.rip + 5)
  | 20 => ((s.setFlags (Flags.add .q p 56 s.flags)).setReg .q .rsp (p + 56)).setRip (s.rip + 4)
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
    <;> simp only [widthMask, BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self, and_self, true_and]))

theorem instructionEffect0 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[0]! s = effect 0 s := by
  have instr : instructions[0]! = ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect1 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[1]! s = effect 1 s := by
  have instr : instructions[1]! = ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect2 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[2]! s = effect 2 s := by
  have instr : instructions[2]! = ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rsi), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect3 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[3]! s = effect 3 s := by
  have instr : instructions[3]! = ⟨.lea .q .rsi {base := some .rsi, disp := 16}, 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect4 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[4]! s = effect 4 s := by
  have instr : instructions[4]! = ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect6 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[6]! s = effect 6 s := by
  have instr : instructions[6]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 48}), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect7 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[7]! s = effect 7 s := by
  have instr : instructions[7]! = ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect8 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[8]! s = effect 8 s := by
  have instr : instructions[8]! = ⟨.jcc .e 42, 2⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect9 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[9]! s = effect 9 s := by
  have instr : instructions[9]! = ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect10 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[10]! s = effect 10 s := by
  have instr : instructions[10]! = ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 40}), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect11 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[11]! s = effect 11 s := by
  have instr : instructions[11]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 144}), 7⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect12 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[12]! s = effect 12 s := by
  have instr : instructions[12]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 24}), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect13 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[13]! s = effect 13 s := by
  have instr : instructions[13]! = ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect14 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[14]! s = effect 14 s := by
  have instr : instructions[14]! = ⟨.cmov .a .q .rdx (.reg .rcx), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect15 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[15]! s = effect 15 s := by
  have instr : instructions[15]! = ⟨.bin .sub .q (.reg .rcx) (.reg .rdx), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect16 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[16]! s = effect 16 s := by
  have instr : instructions[16]! = ⟨.mov .q (.mem {base := some .rax, disp := 144}) (.reg .rcx), 7⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect17 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[17]! s = effect 17 s := by
  have instr : instructions[17]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect18 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[18]! s = effect 18 s := by
  have instr : instructions[18]! = ⟨.jmp (.rel 5), 2⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect19 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[19]! s = effect 19 s := by
  have instr : instructions[19]! = ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect20 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[20]! s = effect 20 s := by
  have instr : instructions[20]! = ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect21 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[21]! s = effect 21 s := by
  have instr : instructions[21]! = ⟨.ret, 1⟩ := rfl
  rw [instr]
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, load, store, logic, branch, callEffect, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc, passed]
  all_goals try simp only [show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]

end Libp2p.OnSent.X86_64
