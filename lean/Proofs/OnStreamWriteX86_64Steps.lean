import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.OnStreamWriteX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.OnStreamWrite.X86_64
open X86
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)

def load (s : Cpu) (d : GPR) (p n : Val) : Cpu :=
  (s.setReg .q d (s.mem.readSize .q p)).setRip (s.rip + n)

def store (s : Cpu) (p v n : Val) : Cpu :=
  ({s with mem := s.mem.writeSize .q p v} : Cpu).setRip (s.rip + n)

def callEffect (callDelta : Val) (s : Cpu) : Cpu :=
  ({ s.setReg .q .rsp (s.regs.rsp - 8) with
    mem := s.mem.writeSize .q (s.regs.rsp - 8) (s.rip + 5) } : Cpu).setRip
    (s.rip + 5 + callDelta)

def effect (i : Fin 37) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 72 s.flags)).setReg .q .rsp (s.regs.rsp-72)).setRip (s.rip+4)
  | 1 => store s s.regs.rsp s.regs.rdi 4
  | 2 => store s (s.regs.rsp+8) s.regs.rsi 5
  | 3 => store s (s.regs.rsp+16) s.regs.rdx 5
  | 4 => (s.setReg .q .rsi (s.regs.rsi+16)).setRip (s.rip+4)
  | 5 => (s.setReg .q .rdx (s.regs.rsp+40)).setRip (s.rip+5)
  | 6 => callEffect 176 s
  | 7 => load s .rax (s.regs.rsp+40) 5
  | 8 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 9 => branch s .e 112
  | 10 => load s .rdi s.regs.rsp 4
  | 11 => load s .rsi (s.regs.rsp+8) 5
  | 12 => ((s.setFlags (Flags.add .q s.regs.rax s.regs.rdi s.flags)).setReg .q .rax (s.regs.rax+s.regs.rdi)).setRip (s.rip+3)
  | 13 => (s.undefBit.2.setFlags (Flags.logic .q (s.mem.readSize .q (s.regs.rax+24) &&& 40) s.undefBit.1 s.flags)).setRip (s.rip+8)
  | 14 => branch s .ne 90
  | 15 => load s .rcx (s.regs.rsi+16) 4
  | 16 => store s (s.regs.rsp+48) s.regs.rcx 5
  | 17 => load s .rcx (s.regs.rsi+24) 4
  | 18 => load s .rax (s.regs.rax+104) 4
  | 19 => ((s.setFlags (Flags.add .q s.regs.rax s.regs.rcx s.flags)).setReg .q .rax (s.regs.rax+s.regs.rcx)).setRip (s.rip+3)
  | 20 => cmp s .q s.regs.rax (s.mem.readSize .q (s.regs.rdi+720)) 7
  | 21 => branch s .a 33
  | 22 => store s (s.regs.rsp+24) 0 9
  | 23 => store s (s.regs.rsp+32) s.regs.rcx 5
  | 24 => (s.setReg .q .rdx (s.regs.rsi+32)).setRip (s.rip+4)
  | 25 => (s.setReg .q .rsi (s.regs.rsp+24)).setRip (s.rip+5)
  | 26 => callEffect 69543 s
  | 27 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 28 => branch s .e 28
  | 29 => store s (s.regs.rsp+56) 4 9
  | 30 => load s .rdi s.regs.rsp 4
  | 31 => (s.setReg .q .rsi (s.regs.rsp+40)).setRip (s.rip+5)
  | 32 => load s .rdx (s.regs.rsp+16) 5
  | 33 => callEffect (-2250) s
  | 34 => zero s .rax 2
  | 35 => ((s.setFlags (Flags.add .q s.regs.rsp 72 s.flags)).setReg .q .rsp (s.regs.rsp+72)).setRip (s.rip+4)
  | _ => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)

set_option maxRecDepth 1000000
set_option maxHeartbeats 1500000

private theorem widthMask : 18446744073709551615#64 = BitVec.allOnes 64 := by decide

local macro "solveStep " run:term : tactic => `(tactic| (have live := $run; simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, load, store,  zero, cmp, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc]
    <;> try simp only [widthMask, BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self, and_self, true_and]))

theorem instructionEffect0 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[0]! s = effect 0 s := by
  change step ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩ s = _
  solveStep running

theorem instructionEffect1 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[1]! s = effect 1 s := by
  change step ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩ s = _
  solveStep running

theorem instructionEffect2 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[2]! s = effect 2 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩ s = _
  solveStep running

theorem instructionEffect3 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[3]! s = effect 3 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩ s = _
  solveStep running

theorem instructionEffect4 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[4]! s = effect 4 s := by
  change step ⟨.lea .q .rsi {base := some .rsi, disp := 16}, 4⟩ s = _
  solveStep running

theorem instructionEffect5 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[5]! s = effect 5 s := by
  change step ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩ s = _
  solveStep running

theorem instructionEffect6 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + (181#64)) = true) :
    X86.step instructions[6]! s = effect 6 s := by
  have instr : instructions[6]! = ⟨.call (.rel (176#64)), 5⟩ := rfl
  rw [instr]
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect,  load, store, callEffect, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc, passed]
  all_goals try simp only [show (1844674673709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]

theorem instructionEffect7 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[7]! s = effect 7 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ s = _
  solveStep running

theorem instructionEffect8 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[8]! s = effect 8 s := by
  change step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect9 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[9]! s = effect 9 s := by
  change step ⟨.jcc .e 112, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect10 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[10]! s = effect 10 s := by
  change step ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩ s = _
  solveStep running

theorem instructionEffect11 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[11]! s = effect 11 s := by
  change step ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩ s = _
  solveStep running

theorem instructionEffect12 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[12]! s = effect 12 s := by
  change step ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩ s = _
  solveStep running

theorem instructionEffect13 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[13]! s = effect 13 s := by
  change step ⟨.bin .test .q (.mem {base := some .rax, disp := 24}) (.imm 40), 8⟩ s = _
  solveStep running

theorem instructionEffect14 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[14]! s = effect 14 s := by
  change step ⟨.jcc .ne 90, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect15 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[15]! s = effect 15 s := by
  change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 16}), 4⟩ s = _
  solveStep running

theorem instructionEffect16 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[16]! s = effect 16 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rcx), 5⟩ s = _
  solveStep running

theorem instructionEffect17 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[17]! s = effect 17 s := by
  change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 24}), 4⟩ s = _
  solveStep running

theorem instructionEffect18 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[18]! s = effect 18 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rax, disp := 104}), 4⟩ s = _
  solveStep running

theorem instructionEffect19 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[19]! s = effect 19 s := by
  change step ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩ s = _
  solveStep running

theorem instructionEffect20 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[20]! s = effect 20 s := by
  change step ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rdi, disp := 720}), 7⟩ s = _
  solveStep running

theorem instructionEffect21 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[21]! s = effect 21 s := by
  change step ⟨.jcc .a 33, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect22 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[22]! s = effect 22 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.imm 0), 9⟩ s = _
  solveStep running

theorem instructionEffect23 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[23]! s = effect 23 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rcx), 5⟩ s = _
  solveStep running

theorem instructionEffect24 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[24]! s = effect 24 s := by
  change step ⟨.lea .q .rdx {base := some .rsi, disp := 32}, 4⟩ s = _
  solveStep running

theorem instructionEffect25 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[25]! s = effect 25 s := by
  change step ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩ s = _
  solveStep running

theorem instructionEffect26 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + (69548#64)) = true) :
    X86.step instructions[26]! s = effect 26 s := by
  have instr : instructions[26]! = ⟨.call (.rel (69543#64)), 5⟩ := rfl
  rw [instr]
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect,  load, store, callEffect, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc, passed]
  all_goals try simp only [show (18446742673709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]

theorem instructionEffect27 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[27]! s = effect 27 s := by
  change step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect28 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[28]! s = effect 28 s := by
  change step ⟨.jcc .e 28, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect29 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[29]! s = effect 29 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.imm 4), 9⟩ s = _
  solveStep running

theorem instructionEffect30 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[30]! s = effect 30 s := by
  change step ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩ s = _
  solveStep running

theorem instructionEffect31 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[31]! s = effect 31 s := by
  change step ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩ s = _
  solveStep running

theorem instructionEffect32 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[32]! s = effect 32 s := by
  change step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩ s = _
  solveStep running

theorem instructionEffect33 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + 18446744073709549371#64) = true) :
    X86.step instructions[33]! s = effect 33 s := by
  have instr : instructions[33]! = ⟨.call (.rel (-2250#64)), 5⟩ := rfl
  rw [instr]
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect,  load, store, callEffect, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc, passed]
  all_goals try simp only [show (18446743373709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]

theorem instructionEffect34 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[34]! s = effect 34 s := by
  change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = _
  solveStep running

theorem instructionEffect35 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[35]! s = effect 35 s := by
  change step ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩ s = _
  solveStep running

theorem instructionEffect36 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[36]! s = effect 36 s := by
  have instr : instructions[36]! = ⟨.ret, 1⟩ := rfl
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

theorem instructionEffect (i : Fin 37) (s : Cpu) (running : s.ms = none)
    (call6 : i.val = 6 → canonical (s.rip + (181#64)) = true)
    (call26 : i.val = 26 → canonical (s.rip + (69548#64)) = true)
    (call33 : i.val = 33 → canonical (s.rip + 18446744073709549371#64) = true)
    (returning : i.val = 36 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  have alternatives : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact instructionEffect0 s running
  · exact instructionEffect1 s running
  · exact instructionEffect2 s running
  · exact instructionEffect3 s running
  · exact instructionEffect4 s running
  · exact instructionEffect5 s running
  · exact instructionEffect6 s running (call6 (by decide))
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
  · exact instructionEffect18 s running
  · exact instructionEffect19 s running
  · exact instructionEffect20 s running
  · exact instructionEffect21 s running
  · exact instructionEffect22 s running
  · exact instructionEffect23 s running
  · exact instructionEffect24 s running
  · exact instructionEffect25 s running
  · exact instructionEffect26 s running (call26 (by decide))
  · exact instructionEffect27 s running
  · exact instructionEffect28 s running
  · exact instructionEffect29 s running
  · exact instructionEffect30 s running
  · exact instructionEffect31 s running
  · exact instructionEffect32 s running
  · exact instructionEffect33 s running (call33 (by decide))
  · exact instructionEffect34 s running
  · exact instructionEffect35 s running
  · exact instructionEffect36 s running (returning (by decide))

end Libp2p.OnStreamWrite.X86_64
