import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.MuxEndFrameX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.MuxEndFrame.X86_64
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

def effect (i : Fin 25) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 8 s.flags)).setReg .q .rsp (s.regs.rsp-8)).setRip (s.rip+4)
  | 1 => load s .r8 (s.regs.rsi+176) 7
  | 2 => ((s.setFlags (Flags.add .q s.regs.r8 s.regs.rdi s.flags)).setReg .q .r8 (s.regs.r8+s.regs.rdi)).setRip (s.rip+3)
  | 3 => (s.setReg .q .r9 (-1)).setRip (s.rip+7)
  | 4 => store s (s.regs.r8+1464) s.regs.r9 7
  | 5 => load s .r9 (s.regs.rsi+184) 7
  | 6 => (s.setFlags (Flags.sub .q s.regs.r9 0 s.flags)).setRip (s.rip+4)
  | 7 => branch s .e 59
  | 8 => load s .r9 (s.regs.r8+1480) 7
  | 9 => (s.undefBit.2.setFlags (Flags.logic .q (s.regs.r9 &&& 8) s.undefBit.1 s.flags)).setRip (s.rip+7)
  | 10 => branch s .ne 38
  | 11 => (s.undefBit.2.setFlags (Flags.logic .q (s.regs.r9 &&& 4) s.undefBit.1 s.flags)).setRip (s.rip+7)
  | 12 => branch s .e 34
  | 13 => load s .r8 (s.regs.rsi) 3
  | 14 => ((s.setFlags (Flags.add .q s.regs.rdi s.regs.r8 s.flags)).setReg .q .rdi (s.regs.rdi+s.regs.r8)).setRip (s.rip+3)
  | 15 => (s.setReg .q .r8 s.regs.rsi).setRip (s.rip+3)
  | 16 => ((s.setFlags (Flags.add .q s.regs.r8 160 s.flags)).setReg .q .r8 (s.regs.r8+160)).setRip (s.rip+7)
  | 17 => (s.setReg .q .rsi s.regs.rdx).setRip (s.rip+3)
  | 18 => (s.setReg .q .rdx s.regs.r8).setRip (s.rip+3)
  | 19 => callEffect (-77261) s
  | 20 => s.setRipChecked (s.rip+2+5)
  | 21 => callEffect (-4756) s
  | 22 => zero s .rax 2
  | 23 => ((s.setFlags (Flags.add .q s.regs.rsp 8 s.flags)).setReg .q .rsp (s.regs.rsp+8)).setRip (s.rip+4)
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
  change step ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩ s = _
  solveStep running

theorem instructionEffect1 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[1]! s = effect 1 s := by
  change step ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 176}), 7⟩ s = _
  solveStep running

theorem instructionEffect2 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[2]! s = effect 2 s := by
  change step ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩ s = _
  solveStep running

theorem instructionEffect3 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[3]! s = effect 3 s := by
  change step ⟨.mov .q (.reg .r9) (.imm (-1)), 7⟩ s = _
  solveStep running

theorem instructionEffect4 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[4]! s = effect 4 s := by
  change step ⟨.mov .q (.mem {base := some .r8, disp := 1464}) (.reg .r9), 7⟩ s = _
  solveStep running

theorem instructionEffect5 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[5]! s = effect 5 s := by
  change step ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 184}), 7⟩ s = _
  solveStep running

theorem instructionEffect6 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[6]! s = effect 6 s := by
  change step ⟨.bin .cmp .q (.reg .r9) (.imm 0), 4⟩ s = _
  solveStep running

theorem instructionEffect7 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[7]! s = effect 7 s := by
  change step ⟨.jcc .e (59), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect8 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[8]! s = effect 8 s := by
  change step ⟨.mov .q (.reg .r9) (.mem {base := some .r8, disp := 1480}), 7⟩ s = _
  solveStep running

theorem instructionEffect9 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[9]! s = effect 9 s := by
  change step ⟨.bin .test .q (.reg .r9) (.imm 8), 7⟩ s = _
  solveStep running

theorem instructionEffect10 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[10]! s = effect 10 s := by
  change step ⟨.jcc .ne (38), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect11 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[11]! s = effect 11 s := by
  change step ⟨.bin .test .q (.reg .r9) (.imm 4), 7⟩ s = _
  solveStep running

theorem instructionEffect12 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[12]! s = effect 12 s := by
  change step ⟨.jcc .e (34), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect13 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[13]! s = effect 13 s := by
  change step ⟨.mov .q (.reg .r8) (.mem {base := some .rsi}), 3⟩ s = _
  solveStep running

theorem instructionEffect14 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[14]! s = effect 14 s := by
  change step ⟨.bin .add .q (.reg .rdi) (.reg .r8), 3⟩ s = _
  solveStep running

theorem instructionEffect15 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[15]! s = effect 15 s := by
  change step ⟨.mov .q (.reg .r8) (.reg .rsi), 3⟩ s = _
  solveStep running

theorem instructionEffect16 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[16]! s = effect 16 s := by
  change step ⟨.bin .add .q (.reg .r8) (.imm 160), 7⟩ s = _
  solveStep running

theorem instructionEffect17 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[17]! s = effect 17 s := by
  change step ⟨.mov .q (.reg .rsi) (.reg .rdx), 3⟩ s = _
  solveStep running

theorem instructionEffect18 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[18]! s = effect 18 s := by
  change step ⟨.mov .q (.reg .rdx) (.reg .r8), 3⟩ s = _
  solveStep running

theorem instructionEffect19 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + (18446744073709474360#64)) = true) :
    X86.step instructions[19]! s = effect 19 s := by
  have instr : instructions[19]! = ⟨.call (.rel (-77261)), 5⟩ := rfl
  rw [instr]
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect,  load, store, callEffect, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc, passed]
  all_goals try simp only [show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]

theorem instructionEffect20 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[20]! s = effect 20 s := by
  change step ⟨.jmp (.rel (5)), 2⟩ s = _
  solveStep running

theorem instructionEffect21 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + (18446744073709546865#64)) = true) :
    X86.step instructions[21]! s = effect 21 s := by
  have instr : instructions[21]! = ⟨.call (.rel (-4756)), 5⟩ := rfl
  rw [instr]
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect,  load, store, callEffect, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc, passed]
  all_goals try simp only [show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]

theorem instructionEffect22 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[22]! s = effect 22 s := by
  change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = _
  solveStep running

theorem instructionEffect23 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[23]! s = effect 23 s := by
  change step ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩ s = _
  solveStep running

theorem instructionEffect24 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[24]! s = effect 24 s := by
  have instr : instructions[24]! = ⟨.ret, 1⟩ := rfl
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

theorem instructionEffect (i : Fin 25) (s : Cpu) (running : s.ms = none)
    (calling19 : i.val = 19 → canonical (s.rip + (18446744073709474360#64)) = true)
    (calling21 : i.val = 21 → canonical (s.rip + (18446744073709546865#64)) = true)
    (returning : i.val = 24 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  have alternatives : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact instructionEffect11 s running
  · exact instructionEffect12 s running
  · exact instructionEffect13 s running
  · exact instructionEffect14 s running
  · exact instructionEffect15 s running
  · exact instructionEffect16 s running
  · exact instructionEffect17 s running
  · exact instructionEffect18 s running
  · exact instructionEffect19 s running (calling19 rfl)
  · exact instructionEffect20 s running
  · exact instructionEffect21 s running (calling21 rfl)
  · exact instructionEffect22 s running
  · exact instructionEffect23 s running
  · exact instructionEffect24 s running (returning rfl)

end Libp2p.MuxEndFrame.X86_64
