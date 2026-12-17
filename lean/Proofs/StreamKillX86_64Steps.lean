import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.StreamKillX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.StreamKill.X86_64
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

def effect (i : Fin 46) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 8 s.flags)).setReg .q .rsp (s.regs.rsp-8)).setRip (s.rip+4)
  | 1 => load s .rcx (s.regs.rsi) 3
  | 2 => ((s.setFlags (Flags.add .q s.regs.rcx s.regs.rdi s.flags)).setReg .q .rcx (s.regs.rcx+s.regs.rdi)).setRip (s.rip+3)
  | 3 => load s .rax (s.regs.rcx+24) 4
  | 4 => load s .r11 (s.regs.rcx+32) 4
  | 5 => load s .r8 (s.regs.rdx) 3
  | 6 => load s .r9 (s.regs.rdx+8) 4
  | 7 => load s .r10 (s.regs.rdx+16) 4
  | 8 => ((s.setFlags (Flags.add .q s.regs.r9 s.regs.r10 s.flags)).setReg .q .r9 (s.regs.r9+s.regs.r10)).setRip (s.rip+3)
  | 9 => ((s.setFlags (Flags.sub .q s.regs.r8 s.regs.r9 s.flags)).setReg .q .r8 (s.regs.r8-s.regs.r9)).setRip (s.rip+3)
  | 10 => ((s.setFlags (Flags.add .q s.regs.r9 s.regs.rdx s.flags)).setReg .q .r9 (s.regs.r9+s.regs.rdx)).setRip (s.rip+3)
  | 11 => cmp s .q s.regs.r11 3 4
  | 12 => branch s .ne 44
  | 13 => (s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 128) s.undefBit.1 s.flags)).setRip (s.rip+6)
  | 14 => branch s .e 112
  | 15 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 80) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.rax &&& 80)).setRip (s.rip+4)
  | 16 => cmp s .q s.regs.rax 80 4
  | 17 => branch s .e 102
  | 18 => cmp s .q s.regs.r8 24 4
  | 19 => branch s .b 96
  | 20 => load s .rcx (s.regs.rsi+160) 7
  | 21 => (s.setReg .d .rax 24).setRip (s.rip+5)
  | 22 => (s.setReg .d .r11 15).setRip (s.rip+6)
  | 23 => s.setRipChecked (s.rip+2+58)
  | 24 => (s.undefBit.2.setFlags (Flags.logic .q (s.regs.r11 &&& s.regs.r11) s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 25 => branch s .ne 71
  | 26 => (s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 1) s.undefBit.1 s.flags)).setRip (s.rip+6)
  | 27 => branch s .e 63
  | 28 => load s .r11 (s.regs.rcx+352) 7
  | 29 => cmp s .q s.regs.r11 3 4
  | 30 => branch s .ne 50
  | 31 => cmp s .q s.regs.r8 32 4
  | 32 => branch s .b 44
  | 33 => load s .rax (s.regs.rsi+168) 7
  | 34 => load s .rcx (s.regs.rcx+48) 4
  | 35 => store s (s.regs.r9+24) s.regs.rax 4
  | 36 => (s.setReg .d .rax 32).setRip (s.rip+5)
  | 37 => (s.setReg .d .r11 12).setRip (s.rip+6)
  | 38 => ((s.setFlags (Flags.add .q s.regs.r10 s.regs.rax s.flags)).setReg .q .r10 (s.regs.r10+s.regs.rax)).setRip (s.rip+3)
  | 39 => store s (s.regs.rdx+16) s.regs.r10 4
  | 40 => store s (s.regs.r9) s.regs.rax 3
  | 41 => store s (s.regs.r9+8) s.regs.r11 4
  | 42 => store s (s.regs.r9+16) s.regs.rcx 4
  | 43 => callEffect (-457) s
  | 44 => ((s.setFlags (Flags.add .q s.regs.rsp 8 s.flags)).setReg .q .rsp (s.regs.rsp+8)).setRip (s.rip+4)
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
  change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩ s = _
  solveStep running

theorem instructionEffect2 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[2]! s = effect 2 s := by
  change step ⟨.bin .add .q (.reg .rcx) (.reg .rdi), 3⟩ s = _
  solveStep running

theorem instructionEffect3 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[3]! s = effect 3 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 24}), 4⟩ s = _
  solveStep running

theorem instructionEffect4 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[4]! s = effect 4 s := by
  change step ⟨.mov .q (.reg .r11) (.mem {base := some .rcx, disp := 32}), 4⟩ s = _
  solveStep running

theorem instructionEffect5 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[5]! s = effect 5 s := by
  change step ⟨.mov .q (.reg .r8) (.mem {base := some .rdx}), 3⟩ s = _
  solveStep running

theorem instructionEffect6 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[6]! s = effect 6 s := by
  change step ⟨.mov .q (.reg .r9) (.mem {base := some .rdx, disp := 8}), 4⟩ s = _
  solveStep running

theorem instructionEffect7 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[7]! s = effect 7 s := by
  change step ⟨.mov .q (.reg .r10) (.mem {base := some .rdx, disp := 16}), 4⟩ s = _
  solveStep running

theorem instructionEffect8 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[8]! s = effect 8 s := by
  change step ⟨.bin .add .q (.reg .r9) (.reg .r10), 3⟩ s = _
  solveStep running

theorem instructionEffect9 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[9]! s = effect 9 s := by
  change step ⟨.bin .sub .q (.reg .r8) (.reg .r9), 3⟩ s = _
  solveStep running

theorem instructionEffect10 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[10]! s = effect 10 s := by
  change step ⟨.bin .add .q (.reg .r9) (.reg .rdx), 3⟩ s = _
  solveStep running

theorem instructionEffect11 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[11]! s = effect 11 s := by
  change step ⟨.bin .cmp .q (.reg .r11) (.imm 3), 4⟩ s = _
  solveStep running

theorem instructionEffect12 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[12]! s = effect 12 s := by
  change step ⟨.jcc .ne 44, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect13 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[13]! s = effect 13 s := by
  change step ⟨.bin .test .q (.reg .rax) (.imm 128), 6⟩ s = _
  solveStep running

theorem instructionEffect14 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[14]! s = effect 14 s := by
  change step ⟨.jcc .e 112, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect15 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[15]! s = effect 15 s := by
  change step ⟨.bin .and .q (.reg .rax) (.imm 80), 4⟩ s = _
  solveStep running

theorem instructionEffect16 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[16]! s = effect 16 s := by
  change step ⟨.bin .cmp .q (.reg .rax) (.imm 80), 4⟩ s = _
  solveStep running

theorem instructionEffect17 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[17]! s = effect 17 s := by
  change step ⟨.jcc .e 102, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect18 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[18]! s = effect 18 s := by
  change step ⟨.bin .cmp .q (.reg .r8) (.imm 24), 4⟩ s = _
  solveStep running

theorem instructionEffect19 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[19]! s = effect 19 s := by
  change step ⟨.jcc .b 96, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect20 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[20]! s = effect 20 s := by
  change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 160}), 7⟩ s = _
  solveStep running

theorem instructionEffect21 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[21]! s = effect 21 s := by
  change step ⟨.mov .d (.reg .rax) (.imm 24), 5⟩ s = _
  solveStep running

theorem instructionEffect22 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[22]! s = effect 22 s := by
  change step ⟨.mov .d (.reg .r11) (.imm 15), 6⟩ s = _
  solveStep running

theorem instructionEffect23 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[23]! s = effect 23 s := by
  change step ⟨.jmp (.rel (58)), 2⟩ s = _
  solveStep running

theorem instructionEffect24 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[24]! s = effect 24 s := by
  change step ⟨.bin .test .q (.reg .r11) (.reg .r11), 3⟩ s = _
  solveStep running

theorem instructionEffect25 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[25]! s = effect 25 s := by
  change step ⟨.jcc .ne 71, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect26 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[26]! s = effect 26 s := by
  change step ⟨.bin .test .q (.reg .rax) (.imm 1), 6⟩ s = _
  solveStep running

theorem instructionEffect27 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[27]! s = effect 27 s := by
  change step ⟨.jcc .e 63, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect28 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[28]! s = effect 28 s := by
  change step ⟨.mov .q (.reg .r11) (.mem {base := some .rcx, disp := 352}), 7⟩ s = _
  solveStep running

theorem instructionEffect29 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[29]! s = effect 29 s := by
  change step ⟨.bin .cmp .q (.reg .r11) (.imm 3), 4⟩ s = _
  solveStep running

theorem instructionEffect30 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[30]! s = effect 30 s := by
  change step ⟨.jcc .ne 50, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect31 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[31]! s = effect 31 s := by
  change step ⟨.bin .cmp .q (.reg .r8) (.imm 32), 4⟩ s = _
  solveStep running

theorem instructionEffect32 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[32]! s = effect 32 s := by
  change step ⟨.jcc .b 44, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect33 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[33]! s = effect 33 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 168}), 7⟩ s = _
  solveStep running

theorem instructionEffect34 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[34]! s = effect 34 s := by
  change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx, disp := 48}), 4⟩ s = _
  solveStep running

theorem instructionEffect35 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[35]! s = effect 35 s := by
  change step ⟨.mov .q (.mem {base := some .r9, disp := 24}) (.reg .rax), 4⟩ s = _
  solveStep running

theorem instructionEffect36 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[36]! s = effect 36 s := by
  change step ⟨.mov .d (.reg .rax) (.imm 32), 5⟩ s = _
  solveStep running

theorem instructionEffect37 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[37]! s = effect 37 s := by
  change step ⟨.mov .d (.reg .r11) (.imm 12), 6⟩ s = _
  solveStep running

theorem instructionEffect38 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[38]! s = effect 38 s := by
  change step ⟨.bin .add .q (.reg .r10) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect39 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[39]! s = effect 39 s := by
  change step ⟨.mov .q (.mem {base := some .rdx, disp := 16}) (.reg .r10), 4⟩ s = _
  solveStep running

theorem instructionEffect40 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[40]! s = effect 40 s := by
  change step ⟨.mov .q (.mem {base := some .r9}) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect41 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[41]! s = effect 41 s := by
  change step ⟨.mov .q (.mem {base := some .r9, disp := 8}) (.reg .r11), 4⟩ s = _
  solveStep running

theorem instructionEffect42 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[42]! s = effect 42 s := by
  change step ⟨.mov .q (.mem {base := some .r9, disp := 16}) (.reg .rcx), 4⟩ s = _
  solveStep running

theorem instructionEffect43 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + (18446744073709551164#64)) = true) :
    X86.step instructions[43]! s = effect 43 s := by
  have instr : instructions[43]! = ⟨.call (.rel (-457)), 5⟩ := rfl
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

theorem instructionEffect44 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[44]! s = effect 44 s := by
  change step ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩ s = _
  solveStep running

theorem instructionEffect45 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[45]! s = effect 45 s := by
  have instr : instructions[45]! = ⟨.ret, 1⟩ := rfl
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

theorem instructionEffect (i : Fin 46) (s : Cpu) (running : s.ms = none)
    (calling : i.val = 43 → canonical (s.rip + (18446744073709551164#64)) = true)
    (returning : i.val = 45 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  have alternatives : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact instructionEffect32 s running
  · exact instructionEffect33 s running
  · exact instructionEffect34 s running
  · exact instructionEffect35 s running
  · exact instructionEffect36 s running
  · exact instructionEffect37 s running
  · exact instructionEffect38 s running
  · exact instructionEffect39 s running
  · exact instructionEffect40 s running
  · exact instructionEffect41 s running
  · exact instructionEffect42 s running
  · exact instructionEffect43 s running (calling rfl)
  · exact instructionEffect44 s running
  · exact instructionEffect45 s running (returning rfl)

end Libp2p.StreamKill.X86_64
