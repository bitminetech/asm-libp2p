import Requirements.AppStreamX86_64

namespace Libp2p.AppStream.X86_64

open X86

variable [Placement] [Stream.X86_64.Placement]

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def load (s : Cpu) (d : GPR) (p n : Val) : Cpu :=
  (s.setReg .q d (s.mem.readSize .q p)).setRip (s.rip + n)

def store (s : Cpu) (p v n : Val) : Cpu :=
  ({s with mem := s.mem.writeSize .q p v} : Cpu).setRip (s.rip + n)

def callEffect (s : Cpu) : Cpu :=
  ({ s.setReg .q .rsp (s.regs.rsp - 8) with
    mem := s.mem.writeSize .q (s.regs.rsp - 8) (s.rip + 5) } : Cpu).setRip
    (s.rip + 5 + callDelta)

def logic (size : Size) (s : Cpu) (word : Val) : Cpu :=
  s.undefBit.2.setFlags (Flags.logic size word s.undefBit.1 s.flags)

def branch (s : Cpu) (cc : Cc) (delta : Val) : Cpu :=
  if Cc.eval cc s.flags then s.setRipChecked (s.rip + 2 + delta) else s.setRip (s.rip + 2)

def effect (i : Fin 19) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  let a := s.regs.rax
  let address := s.regs.rdi + a
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q p 56 s.flags)).setReg .q .rsp (p - 56)).setRip (s.rip + 4)
  | 1 => store s (p + 32) s.regs.rdi 5
  | 2 => store s (p + 40) s.regs.rdx 5
  | 3 => (s.setReg .q .rdx (p + 48)).setRip (s.rip + 5)
  | 4 => callEffect s
  | 5 => load s .rdi (p + 32) 5
  | 6 => load s .rdx (p + 40) 5
  | 7 => load s .rax (p + 48) 5
  | 8 => (logic .q s a).setRip (s.rip + 3)
  | 9 => branch s .e 21
  | 10 => (s.setFlags (Flags.sub .q (s.mem.readSize .q (address + 32)) 3 s.flags)).setRip (s.rip + 6)
  | 11 => branch s .ne 11
  | 12 => (logic .q s ((s.mem.readSize .q (address + 24)) &&& 128)).setRip (s.rip + 9)
  | 13 => branch s .ne 2
  | 14 => ((logic .d s 0).setReg .d .rax 0).setRip (s.rip + 2)
  | 15 => store s s.regs.rdx a 3
  | 16 => ((logic .d s 0).setReg .d .rax 0).setRip (s.rip + 2)
  | 17 => ((s.setFlags (Flags.add .q p 56 s.flags)).setReg .q .rsp (p + 56)).setRip (s.rip + 4)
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
  have instr : instructions[2]! = ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect3 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[3]! s = effect 3 s := by
  have instr : instructions[3]! = ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect4 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + (5#64 + callDelta)) = true) :
    X86.step instructions[4]! s = effect 4 s := by
  have instr : instructions[4]! = ⟨.call (.rel callDelta), 5⟩ := rfl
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

theorem instructionEffect5 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[5]! s = effect 5 s := by
  have instr : instructions[5]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect6 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[6]! s = effect 6 s := by
  have instr : instructions[6]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 40}), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect7 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[7]! s = effect 7 s := by
  have instr : instructions[7]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 48}), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect8 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[8]! s = effect 8 s := by
  have instr : instructions[8]! = ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect9 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[9]! s = effect 9 s := by
  have instr : instructions[9]! = ⟨.jcc .e 21, 2⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect10 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[10]! s = effect 10 s := by
  have instr : instructions[10]! = ⟨.bin .cmp .q (.mem {base := some .rdi, index := some .rax, disp := 32}) (.imm 3), 6⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect11 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[11]! s = effect 11 s := by
  have instr : instructions[11]! = ⟨.jcc .ne 11, 2⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect12 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[12]! s = effect 12 s := by
  have instr : instructions[12]! = ⟨.bin .test .q (.mem {base := some .rdi, index := some .rax, disp := 24}) (.imm 128), 9⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect13 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[13]! s = effect 13 s := by
  have instr : instructions[13]! = ⟨.jcc .ne 2, 2⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect14 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[14]! s = effect 14 s := by
  have instr : instructions[14]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect15 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[15]! s = effect 15 s := by
  have instr : instructions[15]! = ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect16 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[16]! s = effect 16 s := by
  have instr : instructions[16]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect17 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[17]! s = effect 17 s := by
  have instr : instructions[17]! = ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect18 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[18]! s = effect 18 s := by
  have instr : instructions[18]! = ⟨.ret, 1⟩ := rfl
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


theorem instructionEffect (i : Fin 19) (s : Cpu) (running : s.ms = none)
    (callable : i.val = 4 → canonical (s.rip + 5 + callDelta) = true)
    (returning : i.val = 18 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  have alternatives : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
      i = 16 ∨ i = 17 ∨ i = 18 := by
    have h := i.isLt
    omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact instructionEffect0 s running
  · exact instructionEffect1 s running
  · exact instructionEffect2 s running
  · exact instructionEffect3 s running
  · exact instructionEffect4 s running (by rw [← BitVec.add_assoc]; exact callable rfl)
  · exact instructionEffect5 s running
  · exact instructionEffect6 s running
  · exact instructionEffect7 s running
  · exact instructionEffect8 s running
  · exact instructionEffect9 s running
  · exact instructionEffect10 s running
  · exact instructionEffect11 s running
  · exact instructionEffect12 s running
  · exact instructionEffect13 s running
  · exact instructionEffect14 s running
  · exact instructionEffect15 s running
  · exact instructionEffect16 s running
  · exact instructionEffect17 s running
  · exact instructionEffect18 s running (returning rfl)

theorem retireAt {base : Val} {s t : Cpu} {event : Access} (i : Fin 19) (image : HasImage base s.mem)
    (running : s.ms = none) (pc : s.rip = site base i)
    (actual : X86.step instructions[i.val]! s = t)
    (observed : observation s instructions[i.val]! = event) : Step base s t event := by
  subst t event
  exact .app i running pc (fetch_site base s i image pc)

end Libp2p.AppStream.X86_64
