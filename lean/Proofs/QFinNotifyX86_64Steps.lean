import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.QFinNotifyX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.QFinNotify.X86_64
open Libp2p.StreamRemoteFin
open X86
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)

def load (s : Cpu) (d : GPR) (p n : Val) : Cpu :=
  (s.setReg .q d (s.mem.readSize .q p)).setRip (s.rip + n)

def store (s : Cpu) (p v n : Val) : Cpu :=
  ({s with mem := s.mem.writeSize .q p v} : Cpu).setRip (s.rip + n)

def test (s : Cpu) (x : Val) : Cpu :=
  (s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& x) s.undefBit.1 s.flags)).setRip (s.rip+6)

def mark (s : Cpu) (x : Val) (n : Val) : Cpu :=
  let v := s.regs.rax ||| x
  ((s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)).setReg .q .rax v).setRip (s.rip + n)

def effect (i : Fin 35) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => load s .rax (s.regs.rdi+24) 4
  | 1 => test s 64
  | 2 => branch s .ne 108
  | 3 => mark s 64 4
  | 4 => test s 16
  | 5 => branch s .e 6
  | 6 => mark s 256 6
  | 7 => load s .rcx (s.regs.rdi+32) 4
  | 8 => cmp s .q s.regs.rcx 3 4
  | 9 => branch s .e 12
  | 10 => cmp s .q s.regs.rcx 1 4
  | 11 => branch s .a 70
  | 12 => mark s 8 4
  | 13 => s.setRipChecked (s.rip+2+64)
  | 14 => test s 128
  | 15 => branch s .e 56
  | 16 => load s .r8 s.regs.rsi 3
  | 17 => load s .r9 (s.regs.rsi+8) 4
  | 18 => load s .rcx (s.regs.rsi+16) 4
  | 19 => ((s.setFlags (Flags.add .q s.regs.r9 s.regs.rcx s.flags)).setReg .q .r9 (s.regs.r9+s.regs.rcx)).setRip (s.rip+3)
  | 20 => ((s.setFlags (Flags.sub .q s.regs.r8 s.regs.r9 s.flags)).setReg .q .r8 (s.regs.r8-s.regs.r9)).setRip (s.rip+3)
  | 21 => cmp s .q s.regs.r8 24 4
  | 22 => branch s .b 40
  | 23 => ((s.setFlags (Flags.add .q s.regs.r9 s.regs.rsi s.flags)).setReg .q .r9 (s.regs.r9+s.regs.rsi)).setRip (s.rip+3)
  | 24 => ((s.setFlags (Flags.add .q s.regs.rcx 24 s.flags)).setReg .q .rcx (s.regs.rcx+24)).setRip (s.rip+4)
  | 25 => (s.setReg .q .rdx s.regs.r10).setRip (s.rip+3)
  | 26 => store s (s.regs.rsi+16) s.regs.rcx 4
  | 27 => store s s.regs.r9 24 7
  | 28 => store s (s.regs.r9+8) 14 8
  | 29 => store s (s.regs.r9+16) s.regs.rdx 4
  | 30 => store s (s.regs.rdi+24) s.regs.rax 4
  | 31 => zero s .rax 2
  | 33 => (s.setReg .d .rax 1).setRip (s.rip+5)
  | _ => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)

set_option maxRecDepth 1000000
set_option maxHeartbeats 1500000

private theorem widthMask : 18446744073709551615#64 = BitVec.allOnes 64 := by decide

local macro "solveStep " run:term : tactic => `(tactic| (have live := $run; simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, load, store, test, mark, zero, cmp, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc]
    <;> try simp only [widthMask, BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self, and_self, true_and]))

theorem instructionEffect0 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[0]! s = effect 0 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 24}), 4⟩ s = _
  solveStep running

theorem instructionEffect1 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[1]! s = effect 1 s := by
  change step ⟨.bin .test .q (.reg .rax) (.imm 64), 6⟩ s = _
  solveStep running

theorem instructionEffect2 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[2]! s = effect 2 s := by
  change step ⟨.jcc .ne 108, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect3 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[3]! s = effect 3 s := by
  change step ⟨.bin .or .q (.reg .rax) (.imm 64), 4⟩ s = _
  solveStep running

theorem instructionEffect4 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[4]! s = effect 4 s := by
  change step ⟨.bin .test .q (.reg .rax) (.imm 16), 6⟩ s = _
  solveStep running

theorem instructionEffect5 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[5]! s = effect 5 s := by
  change step ⟨.jcc .e 6, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect6 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[6]! s = effect 6 s := by
  change step ⟨.bin .or .q (.reg .rax) (.imm 256), 6⟩ s = _
  solveStep running

theorem instructionEffect7 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[7]! s = effect 7 s := by
  change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 32}), 4⟩ s = _
  solveStep running

theorem instructionEffect8 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[8]! s = effect 8 s := by
  change step ⟨.bin .cmp .q (.reg .rcx) (.imm 3), 4⟩ s = _
  solveStep running

theorem instructionEffect9 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[9]! s = effect 9 s := by
  change step ⟨.jcc .e 12, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect10 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[10]! s = effect 10 s := by
  change step ⟨.bin .cmp .q (.reg .rcx) (.imm 1), 4⟩ s = _
  solveStep running

theorem instructionEffect11 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[11]! s = effect 11 s := by
  change step ⟨.jcc .a 70, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect12 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[12]! s = effect 12 s := by
  change step ⟨.bin .or .q (.reg .rax) (.imm 8), 4⟩ s = _
  solveStep running

theorem instructionEffect13 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[13]! s = effect 13 s := by
  change step ⟨.jmp (.rel 64), 2⟩ s = _
  solveStep running

theorem instructionEffect14 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[14]! s = effect 14 s := by
  change step ⟨.bin .test .q (.reg .rax) (.imm 128), 6⟩ s = _
  solveStep running

theorem instructionEffect15 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[15]! s = effect 15 s := by
  change step ⟨.jcc .e 56, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect16 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[16]! s = effect 16 s := by
  change step ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 0}), 3⟩ s = _
  solveStep running

theorem instructionEffect17 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[17]! s = effect 17 s := by
  change step ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 8}), 4⟩ s = _
  solveStep running

theorem instructionEffect18 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[18]! s = effect 18 s := by
  change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 16}), 4⟩ s = _
  solveStep running

theorem instructionEffect19 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[19]! s = effect 19 s := by
  change step ⟨.bin .add .q (.reg .r9) (.reg .rcx), 3⟩ s = _
  solveStep running

theorem instructionEffect20 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[20]! s = effect 20 s := by
  change step ⟨.bin .sub .q (.reg .r8) (.reg .r9), 3⟩ s = _
  solveStep running

theorem instructionEffect21 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[21]! s = effect 21 s := by
  change step ⟨.bin .cmp .q (.reg .r8) (.imm 24), 4⟩ s = _
  solveStep running

theorem instructionEffect22 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[22]! s = effect 22 s := by
  change step ⟨.jcc .b 40, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect23 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[23]! s = effect 23 s := by
  change step ⟨.bin .add .q (.reg .r9) (.reg .rsi), 3⟩ s = _
  solveStep running

theorem instructionEffect24 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[24]! s = effect 24 s := by
  change step ⟨.bin .add .q (.reg .rcx) (.imm 24), 4⟩ s = _
  solveStep running

theorem instructionEffect25 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[25]! s = effect 25 s := by
  change step ⟨.mov .q (.reg .rdx) (.reg .r10), 3⟩ s = _
  solveStep running

theorem instructionEffect26 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[26]! s = effect 26 s := by
  change step ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .rcx), 4⟩ s = _
  solveStep running

theorem instructionEffect27 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[27]! s = effect 27 s := by
  change step ⟨.mov .q (.mem {base := some .r9, disp := 0}) (.imm 24), 7⟩ s = _
  solveStep running

theorem instructionEffect28 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[28]! s = effect 28 s := by
  change step ⟨.mov .q (.mem {base := some .r9, disp := 8}) (.imm 14), 8⟩ s = _
  solveStep running

theorem instructionEffect29 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[29]! s = effect 29 s := by
  change step ⟨.mov .q (.mem {base := some .r9, disp := 16}) (.reg .rdx), 4⟩ s = _
  solveStep running

theorem instructionEffect30 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[30]! s = effect 30 s := by
  change step ⟨.mov .q (.mem {base := some .rdi, disp := 24}) (.reg .rax), 4⟩ s = _
  solveStep running

theorem instructionEffect31 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[31]! s = effect 31 s := by
  change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = _
  solveStep running

theorem instructionEffect32 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[32]! s = effect 32 s := by
  have instr : instructions[32]! = ⟨.ret, 1⟩ := rfl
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

theorem instructionEffect33 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[33]! s = effect 33 s := by
  change step ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ s = _
  solveStep running

theorem instructionEffect34 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[34]! s = effect 34 s := by
  have instr : instructions[34]! = ⟨.ret, 1⟩ := rfl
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

theorem instructionEffect (i : Fin 35) (s : Cpu) (running : s.ms = none)
    (returning : i.val = 32 ∨ i.val = 34 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  have alternatives : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact instructionEffect19 s running
  · exact instructionEffect20 s running
  · exact instructionEffect21 s running
  · exact instructionEffect22 s running
  · exact instructionEffect23 s running
  · exact instructionEffect24 s running
  · exact instructionEffect25 s running
  · exact instructionEffect26 s running
  · exact instructionEffect27 s running
  · exact instructionEffect28 s running
  · exact instructionEffect29 s running
  · exact instructionEffect30 s running
  · exact instructionEffect31 s running
  · exact instructionEffect32 s running (returning (by decide))
  · exact instructionEffect33 s running
  · exact instructionEffect34 s running (returning (by decide))

end Libp2p.QFinNotify.X86_64
